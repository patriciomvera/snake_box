import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2562095 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 548894) (lf 155655) (lf 155655)) (lf 15637749927) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 43432789811215) (lf 119860592590926) (lf 43432789811215) (lf 43432789811215)) (lf 63225610018867) (lf 1745045) (lf 3375389)) (node (lf 10330428900450345598996) (lf 8120639513) (lf 14832803997) (lf 3342667)) (node (lf 2214846481) (lf 1876181) (lf 9150634525732254580904) (lf 3187075))) (node (node (node (lf 4765048839) (lf 13825064995) (lf 4765048839) (lf 4765048839)) (lf 90068884532266470469812234) (lf 1712209) (lf 1693423836756607032)) (node (node (lf 7674566190327676371080) (lf 136354072559706) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133602945163411) (lf 2039961) (lf 3211559)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 15101305041) (lf 3440993)) (node (lf 88521156264080) (lf 7047028807) (lf 62129722712141) (lf 102264245534736))) (node (node (node (lf 900803498022609030) (lf 16644333688) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906218155) (lf 114912858284177) (lf 134156258083004)) (node (node (lf 12013723795) (lf 16643981413) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 121510733439179) (lf 3424567)) (node (lf 981886983818403978) (lf 33539064504349) (lf 1892455) (lf 3441003)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 1925351) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 123157785346106) (lf 13624270987) (lf 13624270987)) (lf 401453) (lf 14698586323) (lf 3293443)) (node (lf 30238247673875) (lf 101167352135846) (lf 53332555702301) (lf 3506497)) (node (lf 8117414157133615890572) (lf 1441184869865881632) (lf 1908841) (lf 3359091)) (node (lf 100616656707719) (lf 5436448843) (lf 1085497268139327664) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 827422) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 52232104534087) (lf 13724904574675183108148)) (node (node (lf 5301723147) (lf 126457662455886) (lf 5301723147) (lf 5301723147)) (lf 63225878470707) (lf 1728663) (lf 3408159)) (node (lf 10268893321) (lf 136901614297257) (lf 6510338127) (lf 3490127)) (node (lf 53328528777241) (lf 56630151012359) (lf 59930564976683) (lf 3383707))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 837764100167843978) (lf 62127843434569) (lf 136905641238713)) (node (node (lf 7674638256168252833928) (lf 128657893703776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929061900174174208146) (lf 16711950537) (lf 3309867)) (node (lf 50031738707987) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 352291) (lf 1646791) (lf 16175177963) (lf 9664503824))) (node (node (node (lf 5033271307) (lf 119858981978166) (lf 5033271307) (lf 5033271307)) (lf 12684992653) (lf 132506252353741) (lf 8658034801)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 16443154581) (lf 120960977617098) (lf 3359035)) (node (lf 85837127537679366701088780) (lf 11658617006051033448476) (lf 56631493189671) (lf 3178861)) (node (lf 1876141) (lf 129206509478091) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 7453250302387237781643) (lf 128655343566906) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 401425) (lf 16309182611) (lf 3449251)) (node (lf 30238650327047) (lf 100617260679318) (lf 15101305051) (lf 3195205)) (node (lf 10551960966121102983190) (lf 1441222253261226016) (lf 66527500755017) (lf 3506547)) (node (lf 1035927981128999074) (lf 7315529805) (lf 64329148424243) (lf 123155772080156)))) (node (node (node (node (lf 89070240874630) (lf 16107044894) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 12322848423588720590862) (lf 16443662517)) (node (node (lf 5301854223) (lf 136353267253326) (lf 5301854223) (lf 5301854223)) (lf 92487031301390908245950482) (lf 1843413) (lf 3522847)) (node (lf 6789122479188201341064) (lf 1116994424494424216) (lf 6375989279) (lf 3391835)) (node (lf 2214797329) (lf 15503794375) (lf 1630361895557480490) (lf 3506559))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 62128917192781) (lf 16443613405)) (node (node (lf 3422740499) (lf 15435874405) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 1117015867118911640) (lf 3457327)) (node (lf 102814874558603) (lf 103366643826842) (lf 827491) (lf 3424615)) (node (lf 1400995) (lf 1908937) (lf 130307900154029) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 126456051843126) (lf 2885902347) (lf 2885902347)) (lf 3288686607) (lf 123709085524113) (lf 1056881)) (node (node (lf 46732801187861) (lf 136355146301546) (lf 46732801187861) (lf 46732801187861)) (lf 31339772698647) (lf 120410617757850) (lf 3522875)) (node (lf 121506840682651) (lf 12685107373) (lf 1612345298024710182) (lf 3285391)) (node (lf 3691323431) (lf 129206375243915) (lf 13577380161132188991536) (lf 128653061865496))) (node (node (node (lf 112709673787531) (lf 13825065027) (lf 112709673787531) (lf 112709673787531)) (lf 3288670225) (lf 6241820755) (lf 3383707)) (node (lf 100615582834823) (lf 3825655833) (lf 14832853197) (lf 3162439)) (node (lf 1318945) (lf 811075) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 3825541159) (lf 15906480331) (lf 1666395641519685682) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 3959775243) (lf 14027448463) (lf 2039929)) (node (node (lf 113259295359110) (lf 126458467762266) (lf 113259295359110) (lf 113259295359110)) (lf 133602945179827) (lf 2040033) (lf 3260709)) (node (lf 32437673631771) (lf 33539064422427) (lf 12987084341976450695200) (lf 3244381)) (node (lf 88521223381137) (lf 15503777927) (lf 130307900137643) (lf 9663922192))) (node (node (node (lf 84122371432583) (lf 16107462768) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 101553901283135817486237712) (lf 16376496348)) (node (node (lf 82814444134824463330082835) (lf 16107044965) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852236853) (lf 12765570287955625001034) (lf 3277107)) (node (lf 120409073868939) (lf 1548349) (lf 1876195) (lf 3309929)) (node (lf 434221) (lf 58829174317131) (lf 8855504637150434525356) (lf 10200793112))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 166029477363726) (lf 1728595) (lf 3195139)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 53332555816989) (lf 3375425)) (node (lf 8117288054694580748428) (lf 851282596235411612) (lf 15504007335) (lf 3457393)) (node (lf 6912663591) (lf 981897982156300426) (lf 16175177937) (lf 10469228572))) (node (node (node (lf 918828891648401546) (lf 15704342595) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030800529) (lf 14832804051) (lf 3211543)) (node (lf 12282159239) (lf 3825639449) (lf 123709890928797) (lf 3162443)) (node (lf 53328528793629) (lf 1745097) (lf 136905372803273) (lf 3449251)) (node (lf 7046897705) (lf 14027432077) (lf 134156727894226) (lf 286750))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825064990) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 1695823) (lf 66528306159701)) (node (node (lf 5301739535) (lf 123159127523406) (lf 5301739535) (lf 5301739535)) (lf 63225878454323) (lf 16443482325) (lf 3391773)) (node (lf 10330428900450345598984) (lf 101717107974297) (lf 14832738461) (lf 3359055)) (node (lf 53328528793617) (lf 125358554317000) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 9597689991) (lf 13825761358) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 53331750412365) (lf 1693419988130267192)) (node (node (lf 7674638247921714299016) (lf 15033213024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213598867) (lf 16711950549) (lf 3309863)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 123709823778976) (lf 3473761)) (node (lf 123156108116120) (lf 7047094345) (lf 62129722712109) (lf 113259361976336))) (node (node (node (lf 900812294652502150) (lf 102266795671606) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 132506252353743) (lf 134156258083004)) (node (node (lf 14161207443) (lf 16644874360) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 121510733439131) (lf 3473719)) (node (lf 981886983751221386) (lf 33539064438813) (lf 57731273482311) (lf 3457387)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 1925327) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 12483076154) (lf 11476885643) (lf 11476885643)) (lf 7583703085) (lf 16309199059) (lf 3326211)) (node (lf 17044108140551) (lf 101167352135830) (lf 12839352759550854397980) (lf 3522881)) (node (lf 18144022421519) (lf 1441222253529727024) (lf 66528037642343) (lf 3391859)) (node (lf 127005875314855) (lf 6241755211) (lf 1990771) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 1875998) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 43435743043599) (lf 13724918087123332661300)) (node (node (lf 2080497671) (lf 128656685744206) (lf 2080497671) (lf 2080497671)) (lf 63225610002451) (lf 1630359) (lf 3440927)) (node (lf 10805780629) (lf 136901614297241) (lf 6510338079) (lf 3539279)) (node (lf 2214830097) (lf 12027628456416746422278) (lf 1630362445917470794) (lf 3408255))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 1053936882281627786) (lf 62128917192783) (lf 16712114361)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 15101141145) (lf 3359023)) (node (lf 50031738707979) (lf 102816351084699) (lf 1053968771944571042) (lf 3162467)) (node (lf 417827) (lf 1712329) (lf 132507057873101) (lf 15369109520))) (node (node (node (lf 1812062219) (lf 123157516910646) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 123709085556881) (lf 8658034785)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 990912328639266970) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 1612345848116297798) (lf 3244397)) (node (lf 1876149) (lf 113813212455051) (lf 62129722695729) (lf 10201374744))) (node (node (node (lf 1155085) (lf 131953878499386) (lf 1155085) (lf 1155085)) (lf 925745) (lf 133605361344659) (lf 3482023)) (node (lf 10256632912558071889926) (lf 1515577) (lf 123709890977949) (lf 3227973)) (node (lf 10551960966121102983182) (lf 581699) (lf 66527500754985) (lf 3539315)) (node (lf 1035920284480454790) (lf 7315628109) (lf 63228563054643) (lf 10469810204)))) (node (node (node (node (lf 1105927) (lf 16241279006) (lf 1105927) (lf 1105927)) (lf 3959791659) (lf 12322848423038629232654) (lf 16712114389)) (node (node (lf 113809185431691) (lf 123159932829786) (lf 113809185431691) (lf 113809185431691)) (lf 92487031319405306755432466) (lf 2040021) (lf 3178789)) (node (lf 1269787) (lf 1531963) (lf 1843297) (lf 3473755)) (node (lf 53328528744465) (lf 13490512007) (lf 15906726091) (lf 3539327))) (node (node (node (lf 13355901063) (lf 15704342563) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 62128917192777) (lf 16443613373)) (node (node (lf 5570224147) (lf 15436914790) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 1794139) (lf 3506479)) (node (lf 120407060603019) (lf 103366643761306) (lf 860261) (lf 3457383)) (node (lf 1466531) (lf 1646729) (lf 16175177933) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 128655075131446) (lf 5033385995) (lf 5033385995)) (lf 3288653839) (lf 132505178546321) (lf 1056865)) (node (node (lf 86321931657363) (lf 133057014022256) (lf 86321931657363) (lf 86321931657363)) (lf 30239992635415) (lf 1810525) (lf 3277117)) (node (lf 86322065875085) (lf 12685107357) (lf 15638257891) (lf 3375473)) (node (lf 6912548903) (lf 129207314800843) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 14630469699) (lf 95118293082253) (lf 95118293082253)) (lf 7583703081) (lf 7852433491) (lf 3178765)) (node (lf 10268893319) (lf 8120639543) (lf 121510733389981) (lf 3211591)) (node (lf 18144022470681) (lf 827477) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 3825606697) (lf 13758980237) (lf 1666395090623021106) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 7181131819) (lf 13893198023) (lf 66528306077753)) (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 133603213615283) (lf 1843353) (lf 3309861)) (node (lf 50029859676187) (lf 32439015923739) (lf 106390194929471084095471648) (lf 3342685)) (node (lf 123705863938201) (lf 1035941177416278150) (lf 15772442795) (lf 9663963152))) (node (node (node (lf 110510650499207) (lf 16241279011) (lf 110510650499207) (lf 110510650499207)) (lf 11879686315) (lf 123709085573325) (lf 16376496316)) (node (node (lf 10403094675) (lf 16108003440) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 12765570287955625000986) (lf 3309875)) (node (lf 837755303000948874) (lf 4094124085) (lf 1908965) (lf 3342697)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 1974507) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 12482797626) (lf 13624254603) (lf 13624254603)) (lf 166029477330958) (lf 63228026200147) (lf 3227907)) (node (lf 954862087250813074) (lf 1396146124410372118) (lf 51133398294557) (lf 3408193)) (node (lf 8117414157133615939732) (lf 4094107697) (lf 127008828350631) (lf 3482023)) (node (lf 6912532487) (lf 1053955576194228362) (lf 16175177905) (lf 10469269532))) (node (node (node (lf 918828892453707914) (lf 16107044931) (lf 918828892453707914) (lf 918828892453707914)) (lf 131953275011240) (lf 16443416787) (lf 3277079)) (node (lf 819738705199775878) (lf 8120639541) (lf 15101305037) (lf 3195211)) (node (lf 18144022437905) (lf 1876169) (lf 136905372803241) (lf 3473785)) (node (lf 11879653543) (lf 15906611405) (lf 134156727894194) (lf 1335326))))) (node (node (node (node (node (lf 1138823) (lf 14630469662) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 44535523139655) (lf 66528306159669)) (node (node (lf 2080497675) (lf 13825253454) (lf 2080497675) (lf 2080497675)) (lf 63225475784723) (lf 16443416725) (lf 3490077)) (node (lf 84122774184073) (lf 136901614297269) (lf 8265136760400524181660) (lf 3408207)) (node (lf 6509830175) (lf 1630279) (lf 1925227) (lf 3416479))) (node (node (node (lf 10134560903) (lf 14630469667) (lf 10134560903) (lf 10134560903)) (lf 129205167038635) (lf 62127843434573) (lf 1693423836756508728)) (node (node (lf 7674638256168252850316) (lf 15369764960) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 15101239449) (lf 3162411)) (node (lf 50029859659787) (lf 103916399648939) (lf 1859683) (lf 3490145)) (node (lf 1335331) (lf 12101532530700077023240) (lf 13429720636300764741676) (lf 119856431841296))) (node (node (node (lf 900812294652559497) (lf 12214362166) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686285) (lf 123709085573265) (lf 1056863)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 121510733373595) (lf 3506487)) (node (lf 1286173) (lf 4094074909) (lf 57731273482279) (lf 3506539)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 1892559) (lf 113259898847256))) (node (node (node (lf 13624369291) (lf 15369453626) (lf 13624369291) (lf 13624369291)) (lf 401449) (lf 16309248211) (lf 3350935)) (node (lf 30238650343447) (lf 828762948696850582) (lf 123709890978005) (lf 3547567)) (node (lf 17044242358287) (lf 1441222253529727008) (lf 62129454243913) (lf 3424627)) (node (lf 127004935774343) (lf 7315497035) (lf 64329148555347) (lf 113260167282716)))) (node (node (node (node (lf 1335435) (lf 15435874334) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 12322848423588720623686) (lf 16712114419)) (node (node (lf 43432789794823) (lf 131955220676686) (lf 43432789794823) (lf 43432789794823)) (lf 63225878437907) (lf 14161600663) (lf 3473695)) (node (lf 10268876937) (lf 833265998702641304) (lf 6376087631) (lf 3178833)) (node (lf 53328528777233) (lf 12027736542807803314182) (lf 1630362445917470762) (lf 3441023))) (node (node (node (lf 11208351879) (lf 1335397) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 53331750412305) (lf 16712016057)) (node (node (lf 1812111379) (lf 133055940280416) (lf 1812111379) (lf 1812111379)) (lf 3825639475) (lf 16711950489) (lf 3408175)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1089997568963535010) (lf 3359079)) (node (lf 811043) (lf 15638077641) (lf 15906726093) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 12214640694) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 132505178579089) (lf 1056889)) (node (node (lf 29139004497941) (lf 131957099724906) (lf 29139004497941) (lf 29139004497941)) (lf 31339772796967) (lf 120960977617050) (lf 3473723)) (node (lf 85837127663781805736230924) (lf 12685107381) (lf 1612345848116297766) (lf 3309933)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 62129454063665) (lf 15369175064))) (node (node (node (lf 9887797121270329483274) (lf 133053390143546) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7583703057) (lf 1089990970819895442) (lf 3514795)) (node (lf 100615582834835) (lf 3825655861) (lf 14832853205) (lf 3293509)) (node (lf 10551960966121102950414) (lf 614467) (lf 66528037642281) (lf 3277173)) (node (lf 1384489) (lf 14027432139) (lf 1666395641519816786) (lf 15369207836)))) (node (node (node (node (lf 1006706695) (lf 16643981342) (lf 1006706695) (lf 1006706695)) (lf 7181017131) (lf 114912858300615) (lf 16712114357)) (node (node (lf 113809185431687) (lf 14630559834) (lf 113809185431687) (lf 113809185431687)) (lf 102816619602099) (lf 1745049) (lf 3195173)) (node (lf 17044376608787) (lf 33539064487979) (lf 53332555735073) (lf 3490139)) (node (lf 6509830169) (lf 15503843527) (lf 15906726059) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 15704809578) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 53331750363153) (lf 16443482301)) (node (node (lf 3422773267) (lf 15704342629) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 51133398278219) (lf 3522863)) (node (lf 120409073885339) (lf 846779546229620890) (lf 893029) (lf 3539303)) (node (lf 1859747) (lf 15638012041) (lf 16175177901) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (lf 2886000655) (lf 132506252353681) (lf 3162371)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501828646) (lf 53332555817045) (lf 3309885)) (node (lf 121506572230797) (lf 12685058205) (lf 15638257831) (lf 3408241)) (node (lf 56628540153895) (lf 120410416439435) (lf 13577380161131920359472) (lf 133051108442136))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 7852499029) (lf 3522833)) (node (lf 12282175639) (lf 66524279136297) (lf 14832853149) (lf 3342663)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 136904835915977) (lf 3375481)) (node (lf 3288670217) (lf 14832771277) (lf 134706483716307) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 7181000715) (lf 13893197967) (lf 1693423836756607080)) (node (node (lf 82209907429036952849072140) (lf 131956025983066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102816619585683) (lf 2040009) (lf 3326245)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 12987084341976450596896) (lf 3318163)) (node (lf 123705863938193) (lf 1646665) (lf 1062978719843958954) (lf 10939924496))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 114912858316945) (lf 16376365244)) (node (node (lf 14161191059) (lf 16241279077) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 12765570287955624935450) (lf 3359031)) (node (lf 981870491076804746) (lf 4094124077) (lf 1941733) (lf 3359083)) (node (lf 1384611) (lf 58829174300683) (lf 1974503) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 113262180548666) (lf 10403045515) (lf 10403045515)) (lf 166029074677774) (lf 63227623530515) (lf 3260675)) (node (lf 1237015) (lf 101717107957911) (lf 51133398229021) (lf 3440961)) (node (lf 8117414157133615939724) (lf 4094107681) (lf 15503777959) (lf 3506545)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 16175145137) (lf 10940022812))) (node (node (node (lf 1171471) (lf 16241279043) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 1810645) (lf 3424537)) (node (lf 1253401) (lf 3825541145) (lf 123709890863261) (lf 3244363)) (node (lf 2214846489) (lf 1745101) (lf 9150666052579048063176) (lf 3506553)) (node (lf 12416524455) (lf 14832738445) (lf 134156727763122) (lf 12214255646))))) (node (node (node (node (node (lf 1204359) (lf 15033171998) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 44535523139599) (lf 66528305913909)) (node (node (lf 43432789794827) (lf 15369617486) (lf 43432789794827) (lf 43432789794827)) (lf 32439284424723) (lf 1728711) (lf 3359007)) (node (lf 10268893333) (lf 101717107875993) (lf 6510338139) (lf 3457359)) (node (lf 2214830105) (lf 56630151028807) (lf 59930565173291) (lf 3359103))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 53331750412361) (lf 16712114409)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929043885775664726162) (lf 16711852185) (lf 3244331)) (node (lf 50031738740763) (lf 103916399648923) (lf 63229100089443) (lf 3514795)) (node (lf 319523) (lf 14027399367) (lf 13429734148748914294828) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 132505178595473) (lf 25636634718)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 120410684874907) (lf 3522871)) (node (lf 51131384569877) (lf 4094009373) (lf 57731273252903) (lf 3539307)) (node (lf 1482925) (lf 120410416455883) (lf 131957100691662) (lf 119856968712216))) (node (node (node (lf 13624500363) (lf 126456320278586) (lf 13624500363) (lf 13624500363)) (lf 7583703081) (lf 14698569875) (lf 3416479)) (node (lf 30238650327059) (lf 101167352037526) (lf 123709890977997) (lf 3178821)) (node (lf 10551681742394114621454) (lf 1441222253529661472) (lf 62129454243881) (lf 3473779)) (node (lf 127005875298439) (lf 6241787981) (lf 64329148555315) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 15704342558) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 16443662549)) (node (node (lf 5301723143) (lf 133054732320846) (lf 5301723143) (lf 5301723143)) (lf 92484965266054652776169490) (lf 14094483606) (lf 3490079)) (node (lf 12416393353) (lf 1116994424628740264) (lf 6376087583) (lf 3359067)) (node (lf 6509830173) (lf 13893181639) (lf 1630362445917274154) (lf 3473791))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 62127843434513) (lf 136905574121656)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 16711753881) (lf 3440943)) (node (lf 120407060603027) (lf 103366643826858) (lf 1089999767986790562) (lf 3408231)) (node (lf 1368227) (lf 14027399305) (lf 15906726061) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 15369420854) (lf 5033287691) (lf 5033287691)) (lf 3288686631) (lf 132506252353737) (lf 8657969249)) (node (node (lf 46731190542357) (lf 133056611369066) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796951) (lf 120960977551514) (lf 3506491)) (node (lf 103914654638235) (lf 103916399599773) (lf 1612345848116068390) (lf 3342701)) (node (lf 1368103) (lf 120410282221707) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 136351925076026) (lf 86321394720907) (lf 86321394720907)) (lf 7583703085) (lf 1744981) (lf 3547567)) (node (lf 10268893331) (lf 3825655849) (lf 121510733455517) (lf 3342661)) (node (lf 10551960965571011592206) (lf 680003) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 3288670247) (lf 14832738507) (lf 1666395641519816754) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 14027448523) (lf 9150688575524852891828)) (node (node (lf 79174434898054) (lf 15369715802) (lf 79174434898054) (lf 79174434898054)) (lf 100617462112403) (lf 1843401) (lf 3227941)) (node (lf 17044376608779) (lf 33539064487963) (lf 12987084341976450695248) (lf 3539291)) (node (lf 6509830161) (lf 13893165191) (lf 130307900334283) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 16107044899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 62128917192721) (lf 15906611389)) (node (node (lf 5570453523) (lf 15705350250) (lf 5570453523) (lf 5570453523)) (lf 4094074901) (lf 51133398212635) (lf 3162419)) (node (lf 120409073868947) (lf 102816283967642) (lf 958565) (lf 3211625)) (node (lf 368681) (lf 1663051) (lf 15906480301) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 133053121708086) (lf 10403029131) (lf 10403029131)) (lf 166029477363750) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 99516339658901) (lf 136355683172466) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 53332555817037) (lf 3350935)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 15504007367) (lf 3441009)) (node (lf 3691307015) (lf 129207314768011) (lf 16175177961) (lf 136349643374616))) (node (node (node (lf 112711552868493) (lf 15435874371) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 1745107) (lf 3490067)) (node (lf 12282159251) (lf 66524279136281) (lf 15101305045) (lf 3375433)) (node (lf 2214846493) (lf 1679561) (lf 136904835915945) (lf 3424633)) (node (lf 7046832169) (lf 15906513101) (lf 134706483585203) (lf 136349911810076)))) (node (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 936862535504150670) (lf 13872528070710125199416)) (node (node (lf 6493974569610265067656) (lf 133055537627226) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213631667) (lf 1646745) (lf 3162407)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 12987084341976316379168) (lf 3375457)) (node (lf 123705863905425) (lf 5436416071) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 123709085573321) (lf 15839494332)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 12765570287405265141786) (lf 3408183)) (node (lf 981886983818403986) (lf 4094124061) (lf 2007269) (lf 3391851)) (node (lf 1482915) (lf 58829979607051) (lf 1974479) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 119859250413626) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 63228026183699) (lf 3285391)) (node (lf 17044108140563) (lf 100617327796375) (lf 53332555767837) (lf 3473729)) (node (lf 8117414155484147122316) (lf 3825606689) (lf 1044962122311188646) (lf 3539313)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 2080514063) (lf 16643981379) (lf 2080514063) (lf 2080514063)) (lf 32439284441139) (lf 2007253) (lf 3522841)) (node (lf 31337759285257) (lf 8120639529) (lf 15101304989) (lf 3293515)) (node (lf 53328528793625) (lf 1876173) (lf 8855486620552901755048) (lf 3539321)) (node (lf 11342766217) (lf 15906480269) (lf 133605831098546) (lf 12482723870))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x169246cc26d0f4d 0x142420648db8a6a 0x6b42a648dd8856 0xeac1c148df834e) (w 0x238e3c4872c91c3 0x1b64343c7890d0d 0x22ba473c16911cb 0x1b62474c8a70ac6)) (q (w 0x49c0b448eb8f12 0x21bc283818511db 0x1b8a477c8a1102a 0x23c61b486e38cde) (w 0x1a3c1b4866d0dc1 0x23d63bc877691e7 0x1de43ab48f78dba 0x49c43048f98eee))) (q (q (w 0x23f61d584b091f7 0x1aaa47fc49f0705 0x240e3ba89018f12 0x1dde3bb87790e41) (w 0x24160c2850b0a39 0x1c7a483c5630c39 0x1e1c32349098d0e 0x1e243ba490b8ce2)) (q (w 0x243e3c4871e921b 0x1c7c488c7890f0d 0x245628e89138c8e 0x1b2248bc8e30ee9) (w 0x10dc3d646c98f12 0x10dc3cc4919918e 0x1c7434d491b9022 0x24761ba81bb0dda)))) (q (q (q (w 0x154448fc66b0e65 0x248e0fe82e29243 0x191c488c9110ee9 0x1aae47586aa924b) (w 0xb8a486c90d0d79 0x1194264492785d6 0x23861f688e09253 0x1e1c495c7890ea5)) (q (w 0x10f42208382925b 0x24c606285fe925f 0x1d2a348c66f0d21 0x16962d286970ee6) (w 0x1d4a499c1d904ad 0x9ac1b449359202 0x227426c87f2926f 0x1e463c886469273))) (q (q (w 0x1a3249dc68f0cda 0x1fca49ec6b10eb6 0x73c174493f867e 0x49c0b549418aa2) (w 0x20124a2c1851287 0x201a4a3c5070a16 0x251e4a388930a1e 0x1ffc4a4c21b04b1)) (q (w 0x6140c087a69297 0x253e38f851c929b 0x25460d982a30021 0xa4434987810d6d) (w 0xbcc16a46b78376 0x2556013804292a7 0x1742396c92b0e59 0x5aa4abc62511f2))))) (q (q (q (q (w 0x3940b64959927a 0xaec152495b82fe 0x257e36486d892bb 0x17f24b0c6af04b5) (w 0x23940b649638c1a 0xd4c198496586ce 0x25a6393872492cf 0x25b628d896b8dc2)) (q (w 0x201a383c75b0e0d 0x1c9c384496f8ca6 0x1b024b8c6b30e13 0x242428d49738cd2) (w 0x1c3e3c4870e92eb 0x19b436749778e3e 0x25ee3c286ca92f3 0x25e438a497d8d12))) (q (q (w 0x25fe329886092f3 0x424c0c6531125 0x25b41b34827904e 0x260e415801092db) (w 0x191a40ec81d0021 0x2616334878d8f1a 0x261e27d84f70705 0x262627883c7099d)) (q (w 0x1ac247fc49511fd 0x263612d898b8cd6 0xd6431d498f8dbe 0x7240e5853d0a7e) (w 0x504005813e9323 0x50621d8382827f 0xb624c9c7890d79 0x23dc310490d921a)))) (q (q (q (w 0x265e4c986d8932b 0x19b4362499985b2 0x18e24cdc68f05b2 0x23844cec53d0a7e) (w 0x267e27485230992 0x18e24d0c9730d15 0x268e1c1861707ee 0x1e3a40cc8190021)) (q (w 0x1ac632386b10eb6 0x19bc35a49a584b6 0x269e27883828d6b 0x22ba336c66d0d1d) (w 0x1ae2347c84b05e6 0x197e34c82930cbe 0x18ea4d4c6e706e9 0x1a724d5c53d0a7e))) (q (q (w 0x133a332c1bb0cca 0x14fc2fd469d87aa 0x96c480871e935b 0x26c64b58366935f) (w 0x26ce0d781b305d1 0x17ea2d2c5a50375 0x263c1b349b58c1a 0x26e63c48702936f)) (q (w 0x1e1438849bb8e3e 0x26fe4d08166937b 0x1a324e0c64d1029 0x192c40a49c38e0e) (w 0x193445749c5900e 0xfbc29149c78ca6 0x272e1ea84c89393 0x191c1b388eb0f0d)))))) (q (q (q (q (q (w 0x219c19f87ee91d7 0x1fd419f886c939b 0x205428788a0939f 0x2054288889093a3) (w 0x23ce479816c93a7 0x42396c72d0ba9 0x208c00849b39366 0x229c285880c9047)) (q (w 0x275e293880e93ab 0x149c45449d99026 0x276428588ad13b7 0x202c28588a493bb) (w 0x20ac28587fa93bf 0x278627981589057 0x278e3f4811b1125 0x279629c853f0bf1))) (q (q (w 0x1fba0f5c1af03d5 0x279e433880d0232 0x18ba4f4c93b02d9 0xb8a4f5c53b0a7e) (w 0x1d624f6c0ed053a 0x1e2439e49ef8cd6 0x27c610d83208e7b 0xda24f9c26906d1)) (q (w 0x27d63228269131e 0x1d9249ac9350ba1 0x1e243b049f78ef2 0x1e261cb80368ec3) (w 0x27e642481d91131 0x18924fac1d913e9 0xb0c19849fb8eea 0x1b641b249fd8576)))) (q (q (q (w 0x28063c0865493ff 0x280e0dd80030d26 0x1882502c215043a 0x1e143b14a078c06) (w 0x282e3b087749413 0x2342506c21b04b9 0x1aac1b34a0f85e6 0x19540014a1184b2)) (q (w 0x1e1435646558cae 0x1f5a509c6cb0caf 0xc8250ac2f105e6 0x6bc0f44a1792be) (w 0x1e241d7804483d3 0x86c43741e983d2 0x286e14483229433 0x1b4250ec1d904b9))) (q (q (w 0xbdc310466f8cde 0x287e0ec85508da3 0x14b60da85390a59 0xda2510c33710c1) (w 0x9b42ea4a2385e6 0x1914513c437144b 0x28ae2b186249453 0x1b7a381c92b0e05)) (q (w 0x142c401492b8cd6 0x14444034a2d8a12 0xf4c516ca2d1106 0x180431c4a2f928e) (w 0x1d6649587589463 0xce431e492b86d2 0x16a431c4a338c02 0x1ee428587c8946b))))) (q (q (q (q (w 0x212c28587fc946f 0x28ee48186249473 0x13244d3c4ed134d 0x236449a8258947b) (w 0x20ac00849358c8a 0x28fe23f86169057 0xb5a4cbc99705ad 0x26fe17b80e5137e)) (q (w 0x28c23b1c6570ec5 0x290e2f68a418b3e 0x2916403807f0f4d 0x203a523c1370999) (w 0x1d0a524c8a90a16 0x1d6e36687438eb6 0x292e31f82c70c71 0x163a526c289063d))) (q (q (w 0x1e1439f4a4f8436 0x1632529c6bf14a3 0x16423adc3210eb6 0x1b2c1904a558a4e) (w 0x18fa333c6670672 0x1de43a046cb8b3e 0x17b42c587658eca 0x2966337831c94af)) (q (w 0x1cfa52dc9ef1451 0x195e2c882590cae 0x18fa39fc1d905a9 0x1e0437c4a5d8906) (w 0x9ac13487b08df3 0x29863228a2a94bf 0x123c1c784910705 0x299623284d094c7)))) (q (q (q (w 0x7aa398c7790e61 0x139c1c149239246 0x29a6486861e94cf 0x29ae0188035091d) (w 0xeac536c47d0705 0xd420f4a6f87ea 0x161c2e84a71805a 0xe0a2c3c2570a9a)) (q (w 0xecc1c14a7388fe 0x125c1c14a7588fe 0x90c1ac4a778922 0x29ee1cb848e94f3) (w 0xba253ec4a90705 0x7041884a7f84fa 0x2a0e23c83829503 0xcda272c4e514cd))) (q (q (w 0xf1c20f4a6784fa 0x2a1e521858a950b 0x1d4c35787330b0d 0x1b0c33886690cd6) (w 0x158c16c86bd0d82 0x161e0ec864505ee 0x502334c7430b1d 0x7f40f54141887e)) (q (w 0x19ae49182e8887f 0x1b9a338c7bd0021 0x1af61ba80031402 0x9fe13f82871405) (w 0x158c0ec872d0a99 0x6f400842878c8a 0x1b9e2278382837b 0xba2396c5250bf5))))))) (q (q (q (q (q (q (w 0x105c4e44733853e 0x18ba20bc5c307ba 0xcda3dec2eb0ac2 0x97c2f049c9853e) (w 0x2a261d585229403 0x18e2545c3390c7d 0x17641c18a8d88fe 0x14e42954a8f8892)) (q (w 0x26c64d885188a57 0x1332548c4370a39 0x1c9c3ae4a9388ca 0x13c41e684ce8ebb) (w 0x2a5e24185f8952b 0x123a54cc4e90c79 0x197c0dd4a9b8752 0x5a448485188cbf))) (q (q (w 0x13441f784cc953b 0x2a8614f85fe953f 0x2352551c7850d11 0x194c32688ab0932) (w 0x191c4888620954b 0x2a9e48985189223 0x12e4554c9bd0f15 0x92c31c4aab8c8e)) (q (w 0x132403283da955b 0x26840b64aaf899a 0x17dc30b4ab185ae 0x26541b24ab38582) (w 0xc6c2f949958c9a 0x2a8c3884ab58b22 0x12ac25283828e23 0x128e2518a7c9547)))) (q (q (q (w 0x12f2373c4490dcd 0x147253ec3bb0236 0x8c02149099212 0x123a011c0a9014a) (w 0x25dc28c4ab7872a 0x1b5c3804ab98976 0x2aee00183c30cc6 0x17ea392c75d0e49)) (q (w 0x9f42fe475d853e 0xb5c4c286c0957b 0x14744dd840c8d83 0x2af63008abc930b) (w 0xcca49dc93b02d1 0x24240b44abf8672 0x2b0621585ce9213 0x1472561c2271391))) (q (q (w 0x1e2c3234ac5884e 0x2b1e18382e68f17 0x442377c6ef06e9 0x243c28b4ac98072) (w 0x19bc3c947878f0e 0x2b2e3238323121f 0x2a9a363c6e50d8d 0x1b1c16d4acd832a)) (q (w 0x2b4621585d2959f 0x7aa492c925120d 0x2b4e17082e30062 0x152a496c92d0c8d) (w 0x1bac1ba4ad58ac6 0x2b5e30686388dd7 0x132256cc1270645 0x15fa56dc3cd09ce))))) (q (q (q (q (w 0x49c25e4add8402 0x1bb6376837495bf 0x1c523c3c7870c8d 0x243c32347158e4e) (w 0x13dc31c490f863e 0x146a571c60f15c3 0x2aa425d49139226 0x18e2554c11d0c8e)) (q (w 0xbc41b44ae5930e 0x7fe0ff895495cf 0xaa2295c1b50a55 0x14fc30b42a98366) (w 0x14be0da852e8c2f 0x8a2153c1b3054d 0x6c411542298362 0xa960d982a48457))) (q (q (w 0x15f22dcc53d0b71 0x14ec2bf457d8a76 0x160e29d85828aff 0x25722c0c53b0b01) (w 0x14fc53a49558366 0x28fe29f8a3e92bb 0x2a9253ac53f1565 0x19244834aa58ca2)) (q (w 0x15be299856e920f 0x2412304c5370c11 0xdac1c649058ca6 0xf161b683c4871b) (w 0xf021e1c36d0785 0x6a411043c186da 0x15c629985708443 0x182a2b9c5330ae5)))) (q (q (q (w 0x6ac149460b8a6e 0xa460d582908527 0x169a147c1ab051d 0x69c0ef45a78a6a) (w 0xe2e1b5838a83bf 0x256a294c1ad0a51 0x192c368495b8a16 0x23b628788ec8da3)) (q (w 0x2512548c64f1521 0x6ac35b49458a16 0x2ace1b68aba8d6f 0x2a3a502c1a91409) (w 0x194c4d84a8f8a42 0x261628489849363 0x2ae2484c50b1211 0x19344a74ab98a0e))) (q (q (w 0x268e4ce89a2929f 0xa330c6610005 0x196400146638cc6 0x196e32d80028cb3) (w 0x2e2001c65d0005 0x1a4c0dd40b98cee 0x19de34a81ba8cbb 0x6ea349c6970375)) (q (w 0x1a6c0dd46958d32 0xdd637483748377 0x191a1d2c6f70749 0x1e3c32346978f26) (w 0x1a0e3c286828c8f 0x1a1233ec7790cf9 0x1c9c05c46858e4e 0x19d637286748173)))))) (q (q (q (q (q (w 0x1caa33fc6e50cfd 0x1e0437846998f02 0x1a7e3c0869e8d37 0x1bea352c7810d49) (w 0x1e0c32c46e58f06 0x19de3c186768cb3 0x196a1bac78306e9 0x1dcc349465b8ee6)) (q (w 0x1ba63b986ea8d27 0x1a52001c7510005 0x1c7437f46958ea2 0x198638e86608dd7) (w 0x198a376c71d0dd9 0x6bc00846638dae 0x6fe0df8010835f 0x420dac1b50021))) (q (q (w 0x6c400841a5834a 0x6ce0d980108363 0x4236bc81f0021 0x1fec00846f1905a) (w 0x1bee41880108def 0x4237fc83d0021 0x1f74008471d9072 0x1cae42080108e4f)) (q (w 0x423a8c8350021 0x240e640118f3a 0x3600681cc8013 0x14a2007c00f0399) (w 0x14ba0e6c53106e2 0x11ec53a45298a72 0x113e2278a8e8a5f 0x6ca3b9c35b0c3d)))) (q (q (q (w 0xd923bcc00d0012 0x26f43c54781867e 0x1e161dd8aaa8f07 0x24723c7c5b315c9) (w 0x8aa3c9c5690ad6 0x30c335479d80c6 0x8f411547dd800e 0x31c3fdc3370662)) (q (w 0x242c36c481f8016 0x20c63718366905b 0x1aea41ac48905c5 0x73c17348398cc2) (w 0x210636382d6907b 0x17fa53ac479152d 0x5aa547c5fb08f6 0x2aae2098a979386))) (q (q (w 0x16e255dc2750ba5 0x2b84574c63d0496 0x2bae29285fe95c3 0x112c576c19d0a45) (w 0x7dc3324aef89fa 0x2bce416836895e3 0x2bd61b488f70c49 0x2bde13e84590bf9)) (q (w 0xcc419785b70f39 0x2a5c2074af98c7e 0x2baa040c081085e 0x1cb254bc27d08b2) (w 0x9f4493472d84fa 0x25e02e809695d7 0x132257dc1fb05c1 0x11a42474afd87da))))) (q (q (q (q (w 0x2c061cc848e95ff 0x18f2581c82d06c9 0x18042f64b0586a6 0x2c263768738960f) (w 0x2c2e33b87370add 0x18e2586c59f0c85 0x2c3e3098ae995d2 0x1752588c6130c71)) (q (w 0x1f72589c3690eb2 0xb1c30b47dd8192 0x57405d80da962b 0xbc2474b1782c2) (w 0x18e458a863e9633 0xe36379838c962b 0x2c6e2c582330b4d 0x1e1a58ec18f1361))) (q (q (w 0x7e42b747878856 0x14042818382963f 0x2c8e332874e9643 0x2a32563c1e3158d) (w 0x2c9658a8a8d88fa 0x1822593c19506c9 0x17e2304c625056a 0x1872594c47f08c6)) (q (w 0x108450046098c12 0x184630885fa9657 0x6ea596c5bb155d 0xfc41ed4b2f85fe) (w 0x2cce21386ec9663 0x2c7e30e8b1f0c41 0x138a59ac2cf051d 0x28238cc6e90e32)))) (q (q (q (w 0x3e45804b3787e6 0xfac1f1858a9603 0x2cee332873a9673 0xcc259ec96b0a31) (w 0xcfc58e4b3f826a 0xccc15e82a6963b 0xc9c31f4b41866e 0x2d164ba81689687)) (q (w 0xcca5a3c27d05ad 0xda25a4c2270262 0x1b9c2914b4b8db2 0x207e064881e969b) (w 0x133a5a7c4911699 0x125c4c34b51876e 0x28962178a2496a7 0xd925aac29f05c1))) (q (q (w 0x1dc2519c9111466 0x13bc1c14b578cca 0x10ac48944ef89e6 0x2d6e14685f096b3) (w 0x2a1a5aec5b30c71 0x13342678459076e 0xb9c15d82a8950f 0x134c5534b5f85d2)) (q (w 0x1274249838296c3 0x2d96031822896c7 0x129e25784a70705 0x18ba257c12f0999) (w 0x18fa5b3c615060a 0x18f25b4c5af06a2 0x16725b5c615069a 0x2a542d6863f0652)))))))) (q (q (q (q (q (q (q (w 0x3141534b6d879a 0x14b25b7c32f0666 0x2dce5b68b718b82 0x2dd63c689f70bd9) (w 0x3dc5bbc29d05d1 0x2dee1ab863e96f3 0x11ac2ff4b7d8b5e 0x2e0613b85e096ff)) (q (w 0x5a25c1c59f0c75 0xfc42644b8581ca 0x13c456b4b8787f6 0x11945c38b629713) (w 0x2e361fa83829717 0x2e225c7c29f0661 0x14125c4cb631716 0x183456b863b06a6))) (q (q (w 0x2e462da863a9717 0x2e4e1c185b315ad 0x2b4a5cac92d0ba9 0x81c2bf4b97853e) (w 0x17362e683689733 0x1be64d486f90785 0x17b42f982b10c15 0x2c3e58783829737)) (q (w 0x2c464d38b110705 0x2c525cec4ef099d 0x19025cfc3830b5a 0x3dc55b4ba18a5e) (w 0x105620a84c89747 0x1bca3bbc7770a31 0xde42824ba586ea 0x9bc1398664974f)))) (q (q (q (w 0x15ac0ea854c9753 0x2eb615686b69757 0x1cca5d7c3ef14d9 0x1ca2491c29f1246) (w 0xfbc54148f191e2 0x2ec635c828e9507 0x16425d9c6ed0edd 0x11ac2574bb5843e)) (q (w 0x2ede23b846c895f 0x2ada5dcc3f10c7d 0x2c525ddc0c7017e 0x2e6a5dec37d0b66) (w 0xbec3324b9b9766 0x2f061be85b8977f 0x1b6428e85cd0c49 0x1e34485896911ea))) (q (q (w 0x1c942ea45cd8f22 0x2f1621b8a911787 0x2e7a4bcc9790641 0x16cc5b14b9f930e) (w 0x2f265378638978f 0x148c254c4a9130d 0x2f362d98a769797 0xc823a2c7090e89)) (q (w 0x2f0c28e4bcf8cde 0xec4103858297a3 0x2f4e08e84ba840f 0x2f5626c83530fbd) (w 0x9625ebc30110b1 0x99432e4bd98d56 0x4943304bdb84c2 0x13e41c14bdd8242))))) (q (q (q (q (w 0x136458e4bdf89fa 0xcec17c836497c3 0x98413281ba97c7 0xccc15e833697cb) (w 0x3c006881897cf 0x4d41994be9909e 0x2fb61f88a7697d7 0x1ada5f4c00917d1)) (q (w 0x31c2644bef816e 0x25dc25c4bf1899e 0x26ec20749778a32 0x2ece5d9860897e7) (w 0x56a5f4c84f17d1 0x2bd206ac0d5025a 0x153a57ac26b0ac6 0x58248bc625122e))) (q (q (w 0x8a05dc15d0176 0x836054820d076a 0x20621dac8f5120d 0x2dfa5fac0950126) (w 0xcba5fbc81912a2 0x5aa5fcc333018a 0x1f225fdc11b0a1e 0xbc43478bfd8942)) (q (w 0x30062df881097ff 0x162c3a088f514c2 0x178c2938b250b3e 0x28bc52484c5076e) (w 0x28dc5b1881505ee 0x251c51683c711fe 0x2102601c50b13be 0x1b4453d877f01ba)))) (q (q (q (w 0x9f406286011056 0x300c40985ff0bf2 0xf5451785410a56 0x2d8c40a82f7098e) (w 0x28b41e388ff146e 0x1b4628589df128e 0x1b443bfc5c51019 0x28e2368c50b145a)) (q (w 0x286c191884194fe 0x28b42e18a490436 0x43c10480449807 0x43e19c8366808b) (w 0x70c1538c05865e 0x205410884a103d2 0x28e40ec828704ae 0x1f640c6804505ce))) (q (q (w 0x1e2460187ff026a 0x204c00388070c8a 0x29ec23285c313ba 0x10842e289d5128e) (w 0x1e6413681130832 0x1b8c51685bf1022 0x3012022c66f0d6a 0x4d43ec818d1686)) (q (w 0x95c108821b0ffe 0x1b8c35a8045039e 0x170c52488070c8a 0x9b44ef8a6f128e) (w 0x28b42df88110f32 0x1dac51885ec808b 0xfdc267804503d3 0x11644ef8a6f087a)))))) (q (q (q (q (q (w 0x11942e189dd1026 0x17144ea894714f6 0x1f62022c377145a 0x252c04e8135031a) (w 0x1ac0f486b50cea 0x28e2035c4370802 0x764420409d85d2 0x1ad43b0825b0be6)) (q (w 0x2622143c75f0ea6 0x174c2cf89a700d6 0x1e6421b826d050e 0x107c538807d012a) (w 0x277c3228377008a 0x204c22c8397100e 0x277452485bf1022 0x251c53d84650b86))) (q (q (w 0x11651685c513aa 0x1e6413682871451 0x107c538807d012a 0x23fc40a88fd0ac6) (w 0x27544ee804516c6 0x16fc2e285c31022 0x11641cb880713be 0x29ec232881308c2)) (q (w 0xc82022c947145a 0x7a431f866f0672 0x123c537841480d7 0xe0c2308a3c83d3) (w 0x28e220ac9df128e 0x2fc368882b01f2 0xf5453784cd0833 0x201c51681e9082a)))) (q (q (q (w 0x251c4ef838308c2 0x7a6516843d0882 0x107a20ac0bf1055 0x19d61cb8a7b0056) (w 0x21064a389df1479 0x107c049841509a1 0x19d4420838f091e 0x10560f48947145a)) (q (w 0x1d0431e89f7160d 0x86c3ad858d0672 0x4e420087ff0b3e 0x1d6e22c81130986) (w 0x29244ee80711312 0x107c1c785c30706 0x17144ea89df0126 0x204c23081e9145a))) (q (q (w 0x21064a3841508ca 0x23f61cb8095083d 0x10564a384670829 0x23f420a88411055) (w 0x13320f4c1e9145a 0x16fc5164415934e 0x300e0e7825a9083 0x27540ec890d14c1)) (q (w 0x243617b8a2d0b8a 0x123c06e88411022 0x7a41e38b63102a 0x30164ef8947145a) (w 0x301e07b80f91055 0x28dc6038c051471 0x7a41ea848f093e 0x3016516838f128e))))) (q (q (q (q (w 0x30265288a09150d 0x302e2b18b631029 0x7643c48c071471 0x1cbc605854d039e) (w 0x17144ea89dd1812 0x20ac40980950076 0x119c26384650982 0xf541e389df180a)) (q (w 0x28bc5248a2d128e 0xee420881103d2 0x251c1ea8419091d 0x249c5304419945a) (w 0x158c2a588e30eea 0x15042958b2913ba 0x249c1ca880c924f 0x124c36888151472))) (q (q (w 0xe5c41580bf018a 0x11842668419070a 0x277c01d8383134e 0xf541e38a2f100e) (w 0x2044516894703d2 0x1cc42a6403b9082 0x19d404b41e98e82 0x13242688a6f083e)) (q (w 0xe562cf858c812f 0x28b2601c6b51805 0x25a428f4c058b86 0x10dc322894b0d66) (w 0x1a4c37e46b384da 0x168c1e082b1181b 0x17b42f981d30b42 0x1d8412b858d0b22)))) (q (q (q (w 0x1d7c3a986b50e7a 0x1d7e1d5841e8b43 0x1ace0c686b300fa 0x1d841088a670be5) (w 0x302c51487530b42 0x9b440988090ff2 0x167c2d085d29453 0x1f6451486b28b43)) (q (w 0x130c4d384f109ea 0x1164259840309a6 0x168403546b388ca 0x44c09c87ff0436) (w 0x191402386b3099e 0x20243fc84b30806 0x10dc232881308b2 0x122402245a184da))) (q (q (w 0x16fc40885a11056 0x1e644038a2d13be 0x27742338a490076 0x116602894708ca) (w 0x11643ad83f700d5 0x1ffc10d80570226 0x204c52484cf0272 0x20ac602846513ba)) (q (w 0xe0c4d38467072e 0x11845168045071e 0x18fa022c9df128e 0x9b42e9859f021e) (w 0x1d546008645086e 0x28dc0c98c090db6 0xf1c26384c111fe 0x119440989dd008a))))))) (q (q (q (q (q (q (w 0x1e644038a2d13be 0x301452489470076 0x132436884cc808b 0x249c40a406b928e) (w 0x20ac5878383018a 0xe141cb838f180e 0x1ac1e384191472 0x277c4e584c9099a)) (q (w 0x30144a38807145a 0x1c8a022c811008a 0x63428f8c0b14b6 0x134c27884f50fb2) (w 0x21044088437008a 0x201c4a389df0c8a 0x28b43bf803b0f32 0xe3c20d8a3c8077))) (q (q (w 0x28b44a389df091e 0x22bc4868a36808b 0x28e45b188ff00d7 0x2a7c26883d5180e) (w 0x16fc455894713be 0x37401d850b145a 0x24c415410f808a 0x25c20f86750833)) (q (w 0x28b44ef848b14de 0x251c2628045017e 0x2d8c0354097821e 0x20ac1e38a3901e6) (w 0x25c4e584c9180e 0x11406e810f017e 0x28b44ef85bf1156 0x11601d850b128e)))) (q (q (q (w 0x17b2035c59f1649 0x174204bc9071416 0x23f403e88d9050e 0x16e41fb841f14e2) (w 0x180458a863d0496 0x22bc474806b012e 0x22b423084590c8a 0x1224243803b0a16)) (q (w 0x170c4ee84c70b92 0x27544a3804508ca 0x28e204bca2d0b8a 0xb0c004830913ea) (w 0x17442b0862f05d6 0x1e9c46c817b050e 0x107c53888fd00fa 0x18f42cf83f70b6e))) (q (q (w 0x22b422c86450c72 0x27742638489090e 0x251c02284650b86 0x2d8c51685c513aa) (w 0x28dc01d850b13be 0x2e2087c0970942 0x196c06780df050a 0x1bf43f486e90d26)) (q (w 0x85443083c1026a 0x162c2c6821b043a 0x228c43a84b30806 0x142c45684591052) (w 0x277452481130076 0x251c02284650b86 0x1da451685c513aa 0xd9a05cc7670e86))))) (q (q (q (q (w 0x191409a87e902e6 0xce401d850b128e 0xa1c4f88860850f 0x167c2e5863f0672) (w 0x142c2b385650172 0x17144ea81130076 0x1b8c51685c31492 0x28e205cc76b0cde)) (q (w 0x15340e781d905ce 0x17b43b3891f0172 0x116408786010c56 0x170c4ee8489115a) (w 0x27544a3804508ca 0xf7c0098a2d0b8a 0xec28589df16c6 0x25e04b84a1146e))) (q (q (w 0x27540e781d90139 0x18fa04eca2d0b8a 0x1fc12c86ad0cce 0xfdc21e87a711b2) (w 0x21841d5821b0706 0x20ac02e8139083e 0x277c2e18a49012e 0x119c01d850b145a)) (q (w 0x131c089848708c2 0x133a04bc947008a 0x28b205cc947145e 0x1074267410f8b8a) (w 0xa1e04b8947145a 0xdc2c581cf03d1 0x20ac1d988e900d6 0xf1c1ea838316c6)))) (q (q (q (w 0x277414384cf076e 0x2e4524810f13aa 0x142c51689df012e 0x118423284670076) (w 0x1142448487128e 0x25c2df88aa812f 0x25e01d850b145a 0x142c10d8b4110c1)) (q (w 0x130c23284670076 0x8444a38045012e 0x43e5b188e88173 0x287435787310a9a) (w 0x269c1c7841f00fa 0x22ac26189df1312 0x76401d850b0b7e 0x130451685c513aa))) (q (q (w 0x2e44a38045012e 0x170c45440b98596 0xec2858a2d0172 0x130c4c4810e8173) (w 0x25c4ef8947008a 0xec28588ab145a 0x86c13e8a20821f 0x282412e85f30422)) (q (w 0x153439a872f0d6a 0x25c26188ad08b2 0x142c60289dd1492 0x251c02284650076) (w 0x252443041e993aa 0x17c049833711b2 0x17cc13e809d180e 0x1cd439786b51412)))))) (q (q (q (q (q (w 0x25c26188ad08b2 0x119460289dd1492 0x1f44ea8947008a 0xec28585bf1156) (w 0x5dc418409d945a 0xa1419c85f30ed6 0x218433286590666 0x86c10a821d049e)) (q (w 0x228c43a86450422 0x130c45684591052 0x119460289dd1492 0x251c27a87e9008a) (w 0x74c01d850b012e 0x1062143c9d503b6 0x1142338a2d012a 0x3440a44419928e))) (q (q (w 0x199434180530092 0x168c35683c106ea 0x5d412c865707ca 0x10643d388d9126a) (w 0x1bcc37a86e5050e 0x76c04e854b0716 0x22ac08781e903a6 0x1fa420f85bf00fa)) (q (w 0x269c27a839d071e 0x21d4259840313be 0x292426988291146 0x30144ee80b91472) (w 0x2754232803b0a16 0x25c2608a2d0b8a 0x25c5378947008a 0xfb422b403b93be)))) (q (q (q (w 0x123c1d48414808b 0x25e50b83668093 0x29ea04ec99906d1 0x3040d940b9976e) (w 0x133c23c8b8c821f 0xb04152414989a2 0x24c20f4c5ff0bf2 0xea41cd428788d2)) (q (w 0x10662338375891e 0x17fa20dc4650bfd 0x107623285f90582 0x17fa28fc2311405) (w 0x1686232841d054a 0x1f1a04ec2f10139 0x2ffc4254657832a 0x19d623b8a7a8ccf))) (q (q (w 0xb8a341c5250b21 0x7ac0e181fd0552 0x9ac12b46b396be 0x76c0e98a028da3) (w 0x18ec1fd85048db7 0x149c2f646e58c7a 0x1cbe13687a08dfb 0x230a39ac3b7083d)) (q (w 0x1a9432e475593d6 0xdac5d2838a8d4b 0x1da650485f08eb7 0xb523bfc6b504ad) (w 0x9ac573482b8512 0x1aae35582569063 0x21061b885311405 0x23662de85bb0a55))))) (q (q (q (q (w 0x243615e82c10c79 0x249e359802d16bd 0x1052498c6350665 0x133a49ac48f0722) (w 0x764453494789ea 0x27562db863e9333 0x226a4eec1cf14fd 0x1a840ef49df8a4e)) (q (w 0x149c2f749f18cb2 0x282e306875c93eb 0xaf42ce83250549 0x16b431c863b07de) (w 0x1304192859c942f 0x2d8a260c6390c76 0x17ec2fc80c9142e 0x126c1864a1d8c1a))) (q (q (w 0x1d5415284c11716 0x28740e581c50a7a 0x32450b86191652 0x130630685fb0bf2) (w 0x1d5604180910f31 0x1d54401807f0f45 0x285e24c803a8eab 0x97250ec42f0ba9)) (q (w 0x2444f446b18d62 0x26960ec89a49443 0x14724ccc9991095 0x28a6327842b17e6) (w 0x28b61e684e7099d 0x1f92517c4650bf1 0x28de42e88030232 0x21ac40881190fe5)))) (q (q (q (w 0x292608c87e89473 0x18ba52dc0e511e5 0x10ac2074a678406 0x2b063278ac094ff) (w 0x1bfa52cca590d2d 0x1bfe45f800d0012 0x2b9e261847908d9 0x202c004800d0ded)) (q (w 0x18825c5c80b001e 0xb0c19747778eee 0x2dbe1a88b6e974b 0x133252eca5d0c2d) (w 0x2ffe2698bf388ce 0x22325d2c2bb1749 0x18ea600c42d086e 0xeec2064c0594ba))) (q (q (w 0x30261dd840e980f 0xf6a605c46906e9 0x18ea607c4d1153e 0x149c4284c118c1a) (w 0x18f41fd85b89827 0x11441c14c158c76 0x120c5c6444b8896 0x18bc1d88adc88a3)) (q (w 0x2e361be845695bb 0x174260bc42b0a35 0x306e1358c198ac6 0x307613b82791715) (w 0x2cd25f5c35317d5 0x197259ac2ad0162 0x114431f469b8d36 0x16ec40744518c76))))))))) (q (q (q (q (q (q (q (q (w 0x194c60fca110436 0xd443ff8339100e 0x1d541ab87d90316 0xeac228879904d2) (w 0x307a610c80b0b6a 0x1b9c31c86131382 0x1d541348c21130e 0x62c1a887ff0672)) (q (w 0x11441ab87d90f32 0x307e40585b50756 0x307a610c4d9154d 0x63c6104c1f8b7e) (w 0x19409d4c238ca6 0x18e423d8b2c984b 0xe0c611880509da 0x111c226803b100e))) (q (q (w 0xd5c3ec8c1f08aa 0x16d440583ab08a2 0x17842de8580888f 0x18541a6863a89db) (w 0x12cc23e8504983f 0x27f2611c1450a26 0x309e3178ba50f3a 0x1f646118987100d)) (q (w 0x15e44d38b21100a 0xfec30a880b184e 0x308e60f85a916d6 0xec566c6531599) (w 0x80c2f04c278a26 0x12a640584a89853 0x80c615cbc70bc1 0x30b64058a6f0af6)))) (q (q (q (w 0x10b4617c6531229 0x30744018799032e 0x18bc31885e10b7e 0x15ec4058a6f185a) (w 0x12a625488070076 0x30b64058bc70c71 0x20b2618c80b178d 0x2452619c5130076)) (q (w 0xd9c12f85e10842 0xce41a987d9031e 0x194c289803b0c7e 0x12a43298c311866) (w 0x6845e54c338af6 0x178431f8c1d06a6 0x128c25684490b66 0x15ec4058c33100e))) (q (q (w 0x308e6118b8b0952 0x1e3e405878f0945 0x194c619c18f154d 0x30de3138c2c986b) (w 0x134c5908c350fb1 0x1e3c01d8807186e 0x1e3e40585790c4e 0x185461ac2c30c5d)) (q (w 0x30dc618863a986f 0x12a45c54c318c2a 0x30aa254c78f1862 0xb843fe4c319016) (w 0x25ec18e827d0512 0x1d5419c82590d5a 0x176c60e81fb0c7e 0x16fc10d8c3104be))))) (q (q (q (q (w 0x18ac3ff85bb101e 0x30b6616860d1026 0x12843dc8193185d 0x201c1c1844d0f32) (w 0x113c2ec8a8d142e 0x2e2c61684210756 0x12a43c78c231016 0x185461a86428bb3)) (q (w 0x1e3c25485d9178e 0xeec40244a99016 0x1e3e4ec880c8bb3 0xe0a611c3bb0979) (w 0x4d42664c2d88a6 0x82c1d88582985f 0x86c2c645838c5a 0x30d623485fe9863))) (q (q (w 0x65432982f115e5 0x149c4908646986f 0x17dc06482a89243 0x30415442c18582) (w 0x190a61cc2e705c2 0x190e1be84f70b72 0x2a8a61dc0f505cd 0x11543aa4c3d86ee)) (q (w 0x5cc5c24c3f8886 0x1e640cb8806970b 0x10ac423494d929a 0x139c53b4c4190aa) (w 0x311604888469887 0xffc03a83590c7d 0x2b9e0638ae6988f 0x35256fc50f15bd)))) (q (q (q (w 0x3c3bc40d58696 0x29f62868a7c8ef3 0x21024a1c50f1285 0x193c60b4841835a) (w 0x306e3248c1a982f 0x1be2593c653164d 0x27ac56e46f986da 0x2496324892495bb)) (q (w 0x2023c3c64f0f0d 0x69c36d40818a22 0x1e4e29987928db7 0x29fa03bc077188d) (w 0x142460b4a7f8a12 0x2db62788b6c982f 0x28a25f0c50717c1 0x19444184a298a12))) (q (q (w 0x1e1e28487869063 0x2dca3c2c50d0f09 0x194457a4b7389e2 0x1de1fe807695eb) (w 0x16e2623c33f11d5 0x13141ee4c498482 0xac58c4c4b80ca 0x14003813a9633)) (q (w 0x313e293854c989b 0x7aa628c2bd05c5 0xb9a154c2a9000e 0x12242fc4c538056) (w 0x17962f2854a98ab 0x15c262bc42b114d 0x15642fd4c599676 0x1e9c217888298b7)))))) (q (q (q (q (q (w 0x317e07a87b898bb 0x24006800f0e55 0xeec2c84c619186 0x319605f833098c7) (w 0x18fa633c0f505c5 0x29745c84c698b6a 0x13f453b4a5d8b6a 0x2e5c0fd8b5489fb)) (q (w 0x3400781b4972f 0x1de2635c5390012 0x3c0d74c6d852a 0x1b4a638c00d18df) (w 0xf1c53b46d38d2a 0xccc032813c98e7 0x158c30f4bf997f2 0x45c08a866298eb))) (q (q (w 0x31e6071866298ef 0x167263dc135099d 0x3e41734b7196e2 0x1b6036814c98fb) (w 0xb8a0a6c29f065d 0xc41714c7f81ee 0xb8a640c29f16aa 0x320e01881e118da)) (q (w 0x18f2642cba90ddd 0x29b2573c52f15ce 0x185a536c48f0752 0x2f0660a8c051782) (w 0x13145fc4c87858a 0x1e3e3c785ee898b 0x31fa5fcc02d18a5 0x2fc1714c53853a)))) (q (q (q (w 0x1e62196c29d065a 0xedc2684c7f84da 0xb9c0f18c6c9913 0x17044074c8b85c6) (w 0xc141848c6a991b 0x32461a68330991f 0x324e3c887090825 0x3256031806714c9)) (q (w 0x1f34006800f0ce1 0x18f264bc7cd0012 0x240d84aad955a 0x244114c99801e) (w 0x326e443800f001a 0x327644481d9108d 0x250c64fc1190fcd 0x1d942f74ca182d6))) (q (q (w 0xa243b2c5271862 0x17bc3b182569947 0x3296306862e8ec7 0x329e44183bb1125) (w 0xb5264fc127193d 0x149c0ec8c3114a6 0x11cc5844a538512 0xe840fb857307ca)) (q (w 0x15442c885f30bde 0x86c52982570a9a 0x1d0c48f898b0a4e 0xb5435f8a090d86) (w 0x214a35fc1d90512 0x244a361c8430436 0x192c5534a538c96 0x32a601d88611613))))) (q (q (q (q (w 0x2c2601d8b091159 0x1c9c4c184d9104d 0x3c00489829957 0x6243ca4cad801a) (w 0x15c03c418d831a 0x245203cc16102b6 0x49c3ec4caf8c96 0x143c4014cb1823a)) (q (w 0x3943e74cb38a1a 0x30244234cb583b2 0x26f453e4c0990a6 0x5ec0bf87a6996f) (w 0x96449e89429973 0x4600680109977 0x1bea656c8a51959 0x22cc006800f0012))) (q (q (w 0x1bfe00786fe997b 0x25c612c8971081d 0x1a5a65fc07f1975 0x764465477f8efe) (w 0x11940244cc190b2 0x29941d88bae8093 0x2aaa5d7c465099a 0x13428f4aab8a22)) (q (w 0x1742661c25b04ae 0x24ac60d4cc591b6 0x1804396492b84d6 0x1cc430f89530a9a) (w 0x1842396c8f512e6 0x8940a64cc78536 0x332e13583669993 0x3336178817d06c9)))) (q (q (q (w 0x23ca667c0911105 0x2312668c26900fe 0x96c4a4885303b2 0x3356101827a99a7) (w 0x335e328864d11a9 0x294050820504f5 0x2bce1798af299b3 0x2d962ce8b6d16c9)) (q (w 0x8aa66dc29f0bf9 0x71c5404cdd8b36 0x25e64bc84bc9503 0x5aa66fc4d302b9) (w 0x32fa670c12700fe 0x1b8c5934cbf8436 0x33961808b2699c7 0x95c12d804d0441))) (q (q (w 0x79c07882e699cf 0x33ae2f18c3899d3 0x95c12c801903bd 0x1a7e32e869f19db) (w 0x1952677c7430b19 0x2f3c34b4cf18246 0x142c0c28b02979f 0x33d65778aa299e7)) (q (w 0x2a8a67bc0e90ca9 0x10c46424cf98876 0x33ee239860a990b 0x112a67ec48102c1) (w 0x18f267fc523094a 0xe842b94d018c1a 0x1782681c54d0aa2 0x59416d4d05841a))))))) (q (q (q (q (q (q (w 0x7444204d0784ba 0x47c6784d0983ae 0x33da685c65d19e3 0x86c52c4cf781ce) (w 0x17bc67d85f294b3 0x1a643b881cd19f7 0x19820e6c65d0cca 0x95a34cc08b010a)) (q (w 0xe8c2b84d0d8426 0x8d411c85d30ba2 0x2bb622a8aec8ae3 0x343e2e085290abd) (w 0x30b249ec93d04b1 0x86c18e4c2d889a 0xc7405a8bac9a23 0x109c2064bad8642))) (q (q (w 0x1c0437783c5070e 0xb14161863a878b 0x32941d88b988e03 0x34041d88b209733) (w 0xec42bf4d13994a 0x73c172457f96ce 0x345614c861085cb 0x169a591cb230b4d)) (q (w 0x1d3c2d34d1787ca 0x1dc467d4d1987ca 0x1cec6814d1b851a 0xb8268fc6651a3b) (w 0x250a690c2bd0586 0x1a645f24d238122 0x158c3b98c189a4b 0xeec52747738c9a)))) (q (q (q (w 0x349e30a8c38949f 0x33fa694c0911975 0xbcc3ef419f833e 0xa4e41c829299ff) (w 0x2f9241cc2691445 0x2d41494d2b8cc2 0x9c41b442938356 0x1b4e369834884e3)) (q (w 0xbb432e4d2d855e 0x1e8c21587b09a5f 0x46c54e4c019802 0x34c60458bdc953b) (w 0x1efa622cc450ff9 0x5b25ebca1517ae 0x9ac4754d338122 0x32660068c989a6b))) (q (q (w 0xe0c69bc5b30c7d 0xd346564d399642 0x196433c4d3b86a2 0xd1c0dd4d3d81d6) (w 0x24dc1b382ff05f6 0x9e43bc4d3f84d6 0x30843f84d4184ee 0x2a7626c8a9c9a87)) (q (w 0x31a237fc8bf0dfd 0xbcc3cf4c6986a2 0x16645984d458f6a 0x9ac568459980ce) (w 0x2cc60d782e095a3 0x1c965688725182d 0x2f0e2158bc3182d 0x27ca6a3c4d302bd))))) (q (q (q (q (w 0x46c44e49f3905a 0x25ac49b4d498fe6 0x19543a44d4b982e 0x138426f86ee9a9b) (w 0x21cc3c2887889c3 0xbcc5814d4f86de 0xb9a6a8c7fd102a 0x1a445fd4c039806)) (q (w 0x3556093893a9aa7 0x27a434b80dd1805 0x220408e87e49807 0x14dc299861c9aaf) (w 0x13845df83649ab3 0x242c55384270db2 0xbac1734bbf922a 0x96c1b481cf1ab7))) (q (q (w 0xd9c12883209abb 0x1af2367c6e10d9e 0x78c5aa4d5f8242 0x358e3368bfa9ac3) (w 0x244c4de83e10979 0x24da6b2c4d70f16 0x1cc0ae482d905a 0x14003813c9acf)) (q (w 0x346368c909ad3 0x2400780109923 0x35ae09388428023 0x5626b3c3571acd) (w 0x35c0884d6d81b2 0x32fe1348cbe9adf 0x2342598c1b31661 0x21ec6954d719432)))) (q (q (q (w 0x3322695c26b1172 0x19e40754cc986a2 0xc0c14c8c668cf3 0xdac1b68aaa9ae7) (w 0x19341358af29aeb 0x35e611c86d29aef 0x243a69ac6511a69 0x65c3cb4d7b8512)) (q (w 0x1b2c2c74d7d831e 0x35fe02686608b1f 0x224267fccff0fed 0x31826c0c84705e6) (w 0x18fa6c1cbe905e6 0x3c38e4d8589ea 0x1f926c3c00d0012 0x63c6234d89831e))) (q (q (w 0x13543774c478ca6 0x4a409586609b17 0x198c6b286ee8253 0x214045816302ca) (w 0x2b6610d8ad88257 0x32626c6c4d914f9 0x36343f04d8f8476 0x7646274d9190d2)) (q (w 0x5e46a987169b27 0x36560488d539b1a 0x2061dd811b0101 0x21a44078ce10f5d) (w 0x2440bc8ca099c3 0x365e44088050fce 0x25d626c897517f5 0x17ea63fcc7f1021)))))) (q (q (q (q (q (w 0x86c4664d99858e 0x2443ff4d9b90d6 0x1cbc4354d9d90ba 0x367e21589748e5f) (w 0x1f4a670cce11135 0x6543dc4da1832a 0x348c3dc4da3830a 0x36963e287c70f82)) (q (w 0x3c0068009104d 0x361e45d8d869b4f 0x24526cfc0911b3d 0x69c4f84da98856) (w 0x9b42ea825b0ada 0x21ac691889c8adb 0x369e44b8da693e3 0x1e5a008c7ab0021))) (q (q (w 0x6360c687b70326 0x1ee26d5c11b0fc9 0x1e520c9c1830326 0x64e0c9879902fe) (w 0x1c460b587111845 0x1cca5d9c4751765 0xd41ba4dad8056 0x123a6d7c2e7091e)) (q (w 0x156c2474db18aba 0x36ce1be84b08ab7 0x36d607b80f90369 0x19aa6dbc0911451) (w 0x31ba6dcc7790012 0x27ea637c00d0012 0x49c44049fb9216 0x5b40b480911b3a)))) (q (q (q (w 0x31563068c549b77 0x36f63f78a9d1131 0x23544508d9f0fed 0xea42584d9f9122) (w 0x183456e4dbf891e 0x370e2b189fa9b83 0x185c2db847b155d 0x2eca6e2c63d0c7e)) (q (w 0x24943ba84310866 0x158c4858caf154e 0x371e08d885e9767 0x742b64dc98fc2) (w 0x9b44968a1c8adb 0x289e2b18a26925b 0x30e25cac5631729 0x15b2154cad30552))) (q (q (w 0x5ac12d8123023e 0x1fc136843713d2 0x289c3c8866d0306 0x242c34b87530d6a) (w 0x289e36d877e8adb 0x2a1a6e5c26d1789 0x308444e4a878a4e 0x1fc6014dcd8fe6)) (q (w 0x25664ac82589807 0x21ba6e7c3d51661 0x119458c4dd19952 0x2941d780429ba7) (w 0x20c44843af813e 0xfbc6254dd58f6a 0x2ebe29d8bae9897 0x2892603c50d180d))))) (q (q (q (q (w 0x3046324a258ca2 0x24de328893698cb 0x3062562c5091589 0x13dc5704c198c92) (w 0x31461618c5095c3 0x297262cc53318b1 0x6046684a5d838e 0x2060ba808099a3)) (q (w 0x2d12591c5351645 0x1944495450b8a16 0x2d163278bc49257 0x15c25e2c65319e5) (w 0x6ac13f41b7836e 0x15c63298d4a84ff 0x288254ec5071539 0x141c4ba4a218a22))) (q (q (w 0x1316262833292eb 0x34fa649c50d1925 0x141c6104cf38ca2 0x30f61bd8c3c8a0f) (w 0x308a562c64b1589 0x183c570450d8a1a 0x2f0e3278bc295c3 0x20e2568c65115a1)) (q (w 0x193457948398c9a 0x1c96328872495e7 0x25d254ec1791539 0x16b45b2497582f2) (w 0xf1628483c496cb 0x2e32283c1790a0d 0xfd42f0450986f2 0x2edc58c4b8d87f6)))) (q (q (q (w 0x34fe1208c989847 0x24725a2c5631689 0x373c2674d4b8c06 0x8ee11d822a9baf) (w 0x17822a1c5430c39 0x17ac2c84dd98ac2 0x13241508c248bd7 0x1eba6edc5ff099a)) (q (w 0x377610d8d9b04da 0x1fca27cc4f919f9 0x2d320b9c81102e6 0x268c2914cfd894a) (w 0x47444c49a3930e 0x13a42914ddf8fde 0x306447c89069bc3 0x378e14e81b291f3))) (q (q (w 0x1f4a5d8c0031761 0xc9c267417382e6 0x30e40fd82a89bcb 0x1d6e301875a9873) (w 0x24726f3c6f50715 0x24726f4c5670aca 0x2bdc5e9491d83a6 0x2bde364870f063e)) (q (w 0x11945e9cadb14ed 0x37b608c831e9bd7 0x1adc350800103bd 0x30c2000c1ab0cee) (w 0x7bc00085310a6a 0xc8412e8235055e 0x262c10d894915b2 0x1a24346897b14a2)))))))) (q (q (q (q (q (q (q (w 0x11a45d14001824e 0x2054492880c9747 0x252c4074def9022 0x376e2748dda9297) (w 0x376a57dcafb15a5 0x2e0c60c4ddb88ca 0x201c5a287989707 0x167c47c4b45902a)) (q (w 0x32c464f88049be3 0x37d608e850c9be7 0x604880011a45 0x348a0c1c1831521) (w 0x11fc6df497d92fa 0x11a415080f70bfa 0x37e61808af49bef 0x37ee37d871d0ce2))) (q (q (w 0x29c051806f0345 0x37fe0ca87c09bfb 0x380614e80f70cd5 0x3b44f6843f16ed) (w 0x2dde0c28810887f 0x2d7a701c0f51365 0x3242702c2e90192 0x133a703c33306a2)) (q (w 0x107a704c06716c2 0x133c24689a70882 0x382e04983d509a2 0x135c219808b1abd) (w 0x32bc4f4893b0c06 0x23fa6afc925154e 0x88c6484e0d9312 0x88c5e04c919c0e)))) (q (q (q (w 0xa5414f81b31692 0xd4c1998331053a 0x372c18087949c0f 0x33426e5c56315ea) (w 0x1f3c3d6880d0602 0x1a1c0b64cd19b96 0x372e2158091129e 0x1eec3e58d5f0fa9)) (q (w 0x1eda6afc7c70f86 0x357c54e829f12ce 0x372c3e28e0b0f8e 0x2bd418087cd0f72) (w 0x351a707c0dd008e 0x14641a9806f0196 0x19f44b48dbd0202 0x222436e86e11c16))) (q (q (w 0x20341808dcb126e 0x334470788b30f9e 0x2c3460d40cb81ba 0xccc108877e961b) (w 0xb9c0e78d350672 0x351e1358af505d6 0x351c3e783011059 0x38046fd40cb8196)) (q (w 0x1f1a065c0cb105b 0x351e3dc87b70a0e 0x20343f785071131 0x351c1808af51b7b) (w 0x32c41681310272 0xe3c4c483828197 0x32e6d180ca905b 0x20f43bf4d4781ea))))) (q (q (q (q (w 0x306a41ec3330422 0x23d44f789071482 0x26c436e86df09a6 0xbac41e833906ce) (w 0x20f2520c26b15ea 0x324418388eb0672 0x351c1358a411166 0xa744d94a418196)) (q (w 0x10fc6554d478662 0x351c19c83531362 0x32ae07a826b0a26 0xccc198829d0361) (w 0xbac21f8b309a8f 0xf4c444443f95ea 0x147437d842b103e 0x25a426684cf087e))) (q (q (w 0xd9c4d886e109a6 0x29046558d470672 0x2c32520c0cb04d6 0x2a9c3a9860109a6) (w 0xb8a586c90b124a 0x2bd458682eb064e 0x4c409c80f51b7a 0x36f2655ca410196)) (q (w 0x10fe21f86fb025a 0x33cc28c84750dd9 0x23d436c871f120e 0x1a2c34384310866) (w 0x2c32484c1691212 0x3744d94b0d8672 0x1b5c37b87271212 0x4d437d86f1034a)))) (q (q (q (w 0x44c655843f026e 0x24da065c0cb1482 0x1f6221fc1cf1ab6 0x32c0c2818f1c0e) (w 0x242609887d88e4f 0x24243ec812d0ded 0x32c0c781850e4e 0x294425b8a548197)) (q (w 0x1e2c566893b11a6 0xcc44668211053e 0x1fcc1a98b490666 0x1bba393c89d153a) (w 0x198c26b84d50ad2 0x37c0718acd13f6 0x21ec41b889d0e4e 0x1c9e18080471172))) (q (q (w 0x19c26784d31599 0xccc19c8bc49483 0xc0440887271482 0x1c9e06588c70fa6) (w 0x297c01e8199013d 0x20f402c805f04be 0xc1c6e683530666 0x2efa41ec8bb1922)) (q (w 0x223404889b704c2 0x2fac19c87f31c1a 0x21ec41b8e090666 0xb9c0e781ed1172) (w 0x20f445d8c91060e 0x32c39380f51022 0x1aae35583668e4f 0x32c3938e010e39)))))) (q (q (q (q (q (w 0x4c409c8dcc8e4f 0x4dc0968dcc907b 0x32c393883d0e3a 0x2eca065c0cb16ee) (w 0x2bd418087cb0f86 0x178c6af87b88e4f 0x20f657a87270602 0x219c4068d551131)) (q (w 0x1f1241ec83d1483 0x1f343dc8e0b1b96 0x3746688af50602 0x382c6e5888894ab) (w 0x334452a88b3101a 0x37402380cb107a 0x2c365868d3494ab 0x253a52ac0f514a9))) (q (q (w 0x10cc6c5494f9216 0x37c28e85190cc6 0x1bc6b38cd8977f 0x178c3594cab8332) (w 0x2efa393c72719a3 0x1b844b489050862 0x226418080e3126e 0x21dc45887cf101a)) (q (w 0x2c41e8727105e 0x24c6554727808e 0x1eb426984211112 0x15b45538caf1b52) (w 0x2c846b3456d90ee 0x20f60508cd9007e 0x9ac5f0856d0fdd 0x2c34433880d1132)))) (q (q (q (w 0x32c52a82cb0e4e 0x13d44e689b08adb 0x36dc444472789a6 0x1c9c26783b707aa) (w 0x10ac4a74a5584d6 0x2c3452a880c929f 0xe0a2b6c0cb0ada 0x110421e8b211ada)) (q (w 0x11060378093107a 0x200c2158b951019 0x25343ec880b0882 0x9ac0c781851b46) (w 0x15b6289856d02e2 0x22c0428bbf1a79 0x359438f866d1286 0x49c6aa890b0f22))) (q (q (w 0x34c0cc8110907b 0xb2c41e880c8223 0x219c4588877105e 0x34d241ec8990156) (w 0x6643e74a55939a 0x246449b815b0602 0x32bc36c8339139a 0x133405e890b1a6a)) (q (w 0x1bec41e826b0e4e 0x1c9e2b680cb161a 0x359c0ad8355001d 0x34c01e803f1642) (w 0x202c3ec80ed0222 0xbac37b8da3129a 0x158c0b8851313f6 0x1c9c0c78185101a))))) (q (q (q (q (w 0x2c84320456d8ada 0x28466c8243007e 0x3064210859f014a 0x1c9e4858753172a) (w 0x10cc3768b2f126d 0x1b6419e833b09aa 0x34d45538caf1aca 0x20bc08988991216)) (q (w 0x2c3443388b110ee 0x295241ec0cb0ada 0x15b4586883d0266 0x2fc335483d8196) (w 0x2c3437d8919818a 0x1c9a41ec83d0ada 0x20344058def0c02 0x144c6d1894d027e))) (q (q (w 0x20f40c2817104d6 0x15b402e80570196 0x1c9c09987d88e4f 0x15b441e8185031e) (w 0x12ec23986f88e4f 0x4bc4024473897a 0x86c23986f70fb2 0x10cc38a8bcf0432)) (q (w 0xd7428a842b0862 0x37bc6e18b950f22 0x1c9c40687ff1012 0x6140c7826b0226) (w 0x866065856d107a 0x2c419e8d2b144d 0x366c56c8321055e 0x22e443d8837119a)))) (q (q (q (w 0x21ac09386970cde 0x11060cc844086bb 0x223404585c306b9 0x27c46aa894508e7) (w 0x19b4023886b113a 0x1524209456d8f22 0x22342c8809104ba 0xf5c1ea88cd1b36)) (q (w 0x9445e746f9876e 0x1fcc0b5833f188e 0x133c27a8a390e4f 0x2944408856d0df2) (w 0x1e2c33687090d6a 0x32c43587910d2e 0x11ca2b6c219118e 0x204449d816b13e2))) (q (q (w 0x19b40898047113a 0x2042239c8c70f22 0x19b423981330e4e 0x15b4089886b0f22) (w 0x1792239c0cb0432 0x32bc30e8609073e 0x12fc26a812b0ad2 0x1dbc2c28ab315be)) (q (w 0x21434c8d6506ba 0x35544a281270116 0x20dc44e881113e2 0x2ac43588b910f6) (w 0x1c54336890b0eea 0x4ae3c687310f22 0x1c740958bff154d 0x27ec18080ea8257))))))) (q (q (q (q (q (q (w 0x1c3433d84390ad2 0x22c04286550006 0x24ec0b5807f0122 0x2a9c33683e71022) (w 0x21ec41b8791195e 0x1c7409581130156 0x231c06582cb08e6 0x32e10c8b770432)) (q (w 0x3ae06e893b18bd 0x319a095c4630bf9 0x380c3384219860e 0x6fc07e831086bb) (w 0x3f61ae8b31037a 0xd760c781850fb1 0x133221cc1851005 0x614406447389ea))) (q (q (w 0x15b60c286f68ad3 0x1e4a2f2c35d025a 0x33945f189fb067a 0x182648586d90602) (w 0x28233dc0b10ca9 0xbac62946f9807e 0x6ec00b8d7e8e1b 0x33ec2d18b568e4f)) (q (w 0x235c46885270b1a 0x9f414f8211044e 0x24dc19883330566 0x1b645288a090672) (w 0x20fc485878b1a6a 0x230c64881ed1182 0x1caa41ec8d51196 0x2a4241ec83d1c02)))) (q (q (q (w 0x330a4a2c90b0e3e 0x1f5c06f82fd0db6 0x24404588910882 0x20fc40a88ef1286) (w 0x9ac46188c110fe 0xcec19e804711aa 0x25143da88a110de 0x1a5c35a87910cda)) (q (w 0x21bc62387f71a6a 0x242c36c893704d6 0x15243bf444191aa 0x23446b888dd0b22) (w 0xedc1ea83d71122 0x1fdc22084f5099e 0x1e2c623870914a2 0x21bc46a826b0f22))) (q (q (w 0x1106065883d1196 0x95c2b38a191989 0x1a6436d874d0376 0x49c4a18d65010a) (w 0x230443f883f102a 0x19b448587530156 0xcf434b86b50f22 0x9ac4378d350676)) (q (w 0x228427a8bf28a93 0x9ac62387f70a92 0x20f4220872b10de 0x110606588cb11aa) (w 0x175419e833b1bd1 0x19922a4c9ef06ce 0x1524346474d867a 0x1fda2a4c6870db2))))) (q (q (q (q (w 0xa845bf483d89ea 0x1fdc61088a0928b 0x110406581310272 0xcf419d891c93e3) (w 0x262c367843304ae 0x9ac346866d0a92 0x1b6421f8256923b 0x2b6436686c91316)) (q (w 0x374135866b04fa 0x9ac65d891d11de 0x230443f883f1ae2 0x135443781131196) (w 0x2a9c468881509ae 0x235422089f11142 0x1524691443f8196 0x9ac2e188910856))) (q (q (w 0x21bc460887f107e 0x135c21f88151142 0x232c4508aa709aa 0x10fe06588d513e2) (w 0x2f1448780dd15d5 0x1fdc19f88151276 0x27c421f813310de 0x10fe22081130196)) (q (w 0x32c21f89190e55 0x61440a443f8882 0x32e065843f0883 0x16421fc48502bd) (w 0x10fc30b44858c2e 0x18f40e18484887f 0x1f641a98c910666 0x202c55384d309b2)))) (q (q (q (w 0x33943dc4485900a 0x242c49186d901ea 0x121414f83310672 0x6ac0d685f2890b) (w 0x301410883948a93 0x32441a983330386 0xeec035858a872b 0x1fd429385bf0fca)) (q (w 0x294455384d309b2 0x16ec3c58dbd1a86 0xbac601406b8196 0xe52366c26913e6) (w 0x1e2c5288527133a 0x70c21f863c872b 0x10fe648835300de 0x23be26988b70f5e))) (q (q (w 0x247645f843f0f65 0xe54459843f0f59 0x134c36688ef123a 0x1ae0358485154e) (w 0x1aa1cac03d0145 0x24ea035c0cb0b76 0x16fc06e8a211b56 0xa7c19883531246)) (q (w 0x1ae24280cb00d6 0x37421fcbb706e9 0x32c2df88811442 0x1b36242806b0016) (w 0x248c18080f50f8d 0xa7c1988339178a 0x1ae242806b0d9a 0x1ae0358e0101f9)))))) (q (q (q (q (q (w 0x1fe440086090ffd 0x1e443368dbb1b4a 0x135406e80f50b7e 0x2902242caa709ae) (w 0xbfc138460981ba 0xce425b858e84e3 0x134c10d8a591596 0x23ac17d8be4896f)) (q (w 0x18f437683391606 0xdd442e852f158a 0x206c24285bf0cd6 0x1e444b480cb10b6) (w 0x134c3c688f51ab2 0x163e55384d709aa 0x12dc4458d23101d 0x12142df866b04fa))) (q (q (w 0x19b40658aa70b1e 0x1ac3c58a510f22 0x19ac13e84b6890b 0x121443388c50c12) (w 0x1ac3c58a51154e 0x12de2dd80ca890b 0x1f742ff4485890a 0x1b64519458f8542)) (q (w 0xd6c3bf46099216 0xb9c13e81cf14b2 0x3d4175821b18ce 0x226c30483010f8e) (w 0x217c55384d30b76 0x1ae03584850196 0x1f52242c1b30ff5 0x352a1cac7b3072a)))) (q (q (q (w 0x17cc2f881ad06e2 0x11841c1839d072a 0x23ac12f826104d2 0xccc19b833904fa) (w 0x3244030806700b6 0xbec17f8301090a 0x18246ac8459103e 0x13342678bbd133a)) (q (w 0xf9c210877513ee 0x2454485878d09a6 0x16ec065806b154e 0x2a1c3e843958196) (w 0x1aca1cec7cf0faa 0xe7407a84858fba 0x134c26686090602 0x1e344fb806b154e))) (q (q (w 0x32c2dd878b14a2 0x2d840358a93072a 0xe562df843e80d7 0x134c304830101d6) (w 0x1ac0658113154e 0x134c3868608873b 0x3f21cec39d154e 0x1ac1ce81370272)) (q (w 0x3ac1808608873b 0x246408986b301d7 0xe740358aa709a6 0x2a84244866a873b) (w 0x1b36295839d053e 0xc042d988ff1b49 0xdd429786090c72 0x26742df80eb0cd6))))) (q (q (q (q (w 0x1a5c553869109a6 0x1ac36680cb0226 0x1945b084c881d7 0xa1c232841b0366) (w 0x1ac1ce852b01d6 0x3d41ca406b896e 0x16fc40140eb9b46 0x1ffc10d85910776)) (q (w 0x294440289d9101e 0x38042dd81850f16 0x1ac065856901d6 0xd7409885e481d7) (w 0xd7414f8966872b 0x10343008542873b 0x167c26985150c72 0xeec52787850b22))) (q (q (w 0x16fc1ba880308b2 0x242c3ba880f0436 0x191c383878b14a2 0x6143ff85bb100a) (w 0x15a46d180cb01ea 0x1ac1ce806b096f 0xe5425b40eb81d6 0x203a075c0eb00d6)) (q (w 0x204c27a85bb150e 0x1e343c589f714a2 0x15a41ae80cb030a 0x11ca1cac06b01d6) (w 0x3ac1ca835d08ca 0x4bc2b6439580d6 0x3ac1ae83950266 0x149c631406b80d6)))) (q (q (q (w 0xe560c2880a81d7 0x2342172c2eb05c9 0x9f42f985270b76 0x3741ba866b08b2) (w 0x235c2df88911a66 0x1e344fb87910cda 0x20540c280cb1196 0x36543fb439d80d6)) (q (w 0xcc42df83531122 0x1cac561829f11a2 0x9941578bee896f 0xc8456c84bf046a) (w 0x23446b883bb1292 0x24443781271182 0x25ec4de898b0b76 0x224469186890d1a))) (q (q (w 0x228425b886f0b7e 0x20540c280cb0596 0x12de1ce85e300d6 0x224469980dd0091) (w 0x230c3c8866d0b7e 0x32c1ce84b7030a 0x38041cec06b102a 0x348c2df8890896f)) (q (w 0x1e4433684b710de 0x20540c280cb1142 0x37420c44b780d6 0x32c2df88911442) (w 0x1ac1ce8815030a 0x3dc024439d896e 0x20142888880896f 0x18046f845439966)))))))))) (q (q (q (q (w 0x31322f2c63d0c7e 0x2e1c31f899f029e 0x125c53b84e5181e 0x29ec55089e50922) (w 0x3e4002803b08ca 0xf1c493841e8d9b 0xe5c33a81410706 0x267407c8007092e)) (q (w 0xea386c03b09d2 0x1c342e348ef94ee 0x221a386c52b0d9a 0x1ee248cc80b0a22) (w 0x222248ec8111bf2 0x682493c80d0a22 0x133c09a85c711fa 0xfdc1f8849b0a46))) (q (q (w 0x2674477837d162a 0x1b3450b803b09d2 0x2232386c70d0a56 0x1f124cfc8110a22) (w 0x2ef24f8c7b90a22 0x139c50b852b0d9a 0x16fc01d891911de 0x160c17346cd8e1a)) (q (w 0x1194294855f0b7a 0x1b340f38b010732 0x2794477458381f2 0x1b3601d846515b6) (w 0x246411483d30b39 0x96a114c1c90a7a 0x27c452f83011476 0x73c24d85630eaa)))) (q (q (q (w 0x2bbc493899f13a6 0x28b462685c316be 0xec322822911de 0x14b450b8007000a) (w 0x8a607c85830d9a 0x1c3647785c31231 0xcac2d8c5b116e1 0xdfc07c82e31906)) (q (w 0x16c611285b09433 0xbac5b8859f12ad 0x191417482e70656 0x189448182568657) (w 0x36e41758ba50422 0xcac0e781e11432 0x274c2b185b104d6 0xf342e18927133e))) (w 0x8a4386837f145a 0x1b3450b803b0c8a 0x160c2dd80f90b06 0x114c5830b82))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663563120083932020767),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(17,515043509127709532471063355532),(29,1835103),(34,8265082710607321956496),(36,1094500068474699926),(53,614087779472288341232139903070),(54,386605299826214757733571640212996262854666),(59,923340190273118349),(60,544755279439118145865691332752),(64,34156102417216046910119953),(75,38687840102695747849551898),(78,38687655585709916623675414),(92,8929206030203710750855),(93,8117414157133615882380),(101,614090803521052000414520320094),(106,8117409665079062012051),(117,109412029908202684592807978),(126,1116993322700849286),(135,98416425255046),(136,55616380669045303061651592),(148,122407096840672632358789126),(149,134156727787698),(159,119859250954395),(160,1026944424327389391),(164,8412701700842472407194),(166,1094478076094898346),(185,1080949682677350433),(193,12987016787982039638033),(198,702645114417979425),(201,83572548182049),(207,1026944424863801489),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,911232676960712175905661231149),(221,14905419600110310195234),(222,92918531571846),(223,99515601338502),(230,503637843795665278203456558679590902759458),(239,10847144912192706764806),(244,8966135548799832473746),(245,126455112851590),(255,109962371203209),(259,136355549880497),(262,70427603630808318149271692),(268,100617260703897),(272,10994736881380184383498),(276,120408805269599),(277,128654404575370),(285,128654740119690),(312,11806492734449621663761),(319,2028404386284037923462673126735878),(323,133605830647955),(327,11289668611578937106450),(328,11289920813158069854226),(329,282270278373146871828672757766),(338,837769598330101906),(339,1089971177462849682),(340,73148498426729669506531496),(352,134704335896755),(370,824256598410469415),(406,6936818046012461760659),(430,10469777441),(442,1035943376841785478),(453,1468216364308684806),(454,1765467133854670854),(458,15368724513),(462,614087779472378416523691958366),(466,15200585535083281694728),(471,435805674616520401644369838214),(474,1896081971362013287),(480,12175256455500821782538),(481,12175328513094859710474),(482,4549806655356813774617112663118893514687528970),(522,1026941125658214554),(523,8302016731701142880394),(524,8486488675484553076870),(525,133605831172274),(526,133605831172277),(540,113256207859745),(543,73148498570856949995421830),(544,136347495702561),(547,132505178316830),(549,1026944424327389329),(551,132506453811409),(552,1062974870412394684),(569,120410617389210),(578,73148498539320759702175878),(593,136904500322508),(595,136904500150425),(596,136905372303390),(599,1094495670428213395),(603,8966144560946687983763),(608,1121529913650462902),(610,8154375214670621786268),(624,123314123386407213708361757),(626,1026944424931451080),(630,74962293209714411527602344),(631,1026942225773822109),(636,8301994203254759858316),(638,125359426871453),(643,576514084724531229),(644,1008923428546789520),(645,316941969902744220258676195350),(646,12765628834750780792858),(655,16616688737389691836617105506075492358),(660,16242262243),(661,15705358563),(662,16242229475),(663,136355885244595),(673,14631419999),(676,203417369329699),(685,1040456322586566806),(692,126450683093025),(694,657601420891791393),(695,13282160193960348811304),(696,4169401060405050540064),(697,13282196226605859799080),(702,1117024664621465800),(703,9187559539074045223080),(704,1117020816129196200),(707,2454451368833296749082463590096918),(711,1094501168456327315),(716,130305953980587),(720,8966135553747634798738),(722,269902968788123804504984715298),(723,1639371844329504812),(732,1080994218401956012),(742,38690090848694061817593888),(748,981843547941068830),(754,8117414135690185990192),(757,109412029908191688335450154),(772,8117143919711268306976),(773,1675405039931916340),(776,133605830860978),(779,1117027414004367540),(801,73753330487613782400401580),(803,28455207006),(810,14351864145614343323654),(811,981868288160776225),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,123157516910649),(820,1914089222441615402),(821,1035928531555762310),(822,3514655),(823,3547451),(824,684627416971264024),(826,117111881121927),(827,14499591230488700059682),(828,14462490561363849658374),(829,117570471157442691138142214),(830,3449113),(831,3547417),(833,1630427866859126826),(834,3514653),(835,3383583),(839,1117015865104793657),(840,3547423),(841,14647165183078376472610),(842,14794739135668052885538),(843,28992077918),(844,14942159955973921456143),(845,12064621012759039246370),(846,990912328437547147),(847,50180425894264476946820392258879422498),(850,11031603344631304355874),(853,4722636725238385393696),(856,576512432168812558),(857,73148498426729117535846534),(858,3547439),(859,282280554095039643588122443794),(862,2028448957264014187361744988487686),(863,19940752691209069401735408180678557751),(864,4722789852024635015190),(865,1053944579600334891),(867,3547447),(868,3383611),(869,14765490285),(870,133606435151967),(871,129359785335496606721720335),(872,166033839439910),(873,247606446115881701997610811420),(875,80273610948675),(877,255045873673483131460744527882),(881,3547457),(882,9003020034147788226716),(883,1085492869623087313),(884,14647165200672710262850),(885,3318091),(886,14942313105852063088706),(887,15052993570294320398402),(888,80273610948709),(891,80273610948638),(892,62871558931738411075223692),(893,1035908187906162790),(894,13651113095330943262802),(895,1089970077414260850),(896,15839207605),(897,3023183),(899,3481935),(900,3514703),(903,3383643),(904,2170450588126765901213887908495374),(906,3514715),(908,247616118703174372530829410332),(910,1080944184179867760),(914,4169450602750603288608),(915,16616688715104353277841031299877453839),(917,1116972981198831736),(918,8539496120686536751460354921783334),(919,1080966174814453809),(920,3449191),(921,1094477526070509718),(922,936862535235256395),(926,3383659),(927,1396172513092231218),(929,3481963),(930,2974031),(934,123616354679162591376637986),(936,1053922586415644778),(938,13825605647),(940,3023169),(941,2454461274771351914339831692976134),(942,1099011914909311159),(943,932356187030601870),(944,3383667),(945,35063091961341453757923366),(946,35063092006408789804146738),(948,1878064824006098994),(953,931042135182645058132356423741),(955,316949224343182218854402555936),(956,1026919683100868776),(959,576512432571498534),(960,11806492700365767835677),(961,23287824478),(962,4722848418613416312911),(963,62128917282895),(964,7637699726526800527495),(965,27918336094),(966,28186771550),(967,916148777717380206680179359774),(968,28723642462),(969,2454431560583041301546289728946210),(974,128654404575387),(990,136905573081145),(1006,126457998663827),(1021,1053945129088532618),(1036,819735405792378934),(1038,837749804301860922),(1039,128657021952147),(1041,927821796849270862),(1043,981864992377716826),(1045,11437499272096421175334),(1046,8412701702492075384986),(1048,1441214006856777753),(1050,116010826260658),(1052,1441218404903288849),(1054,1117014218320576540),(1056,29922832695026112912244742),(1132,1974499),(1133,1639370194860736556),(1134,12322934001327489499206),(1135,196819561537571),(1136,125358554357963),(1137,3383655),(1138,2629919),(1139,11843233051280771596310),(1140,9150621011627119288416),(1141,576512433376854048),(1142,10551947470165694996502),(1143,15302492255),(1144,1589841040964452384),(1145,316941061880069820791631560718),(1146,3449209),(1147,3088705),(1148,4464634545524142039088),(1149,8264979067335235330075),(1150,936862535503716487),(1151,15302492313),(1152,3383599),(1154,193520556703775),(1155,1693419988130340967),(1156,842258351797813276),(1157,27717009502),(1158,14765433011),(1159,4722789854223926706202),(1160,576527280542302264),(1161,4722803383716721328160),(1162,576514084926259232),(1163,38690090808164962095530022),(1164,15369617503),(1165,1080943081916342302),(1166,8855121769051311046686),(1167,3481959),(1168,38689869460746878073749542),(1169,8966153550553756647558),(1170,544999334170386526),(1171,126457662455903),(1172,133605428519114),(1173,4464621031976144928800),(1174,4722875446808451604497),(1175,1026937277300465809),(1176,1103503417291391130),(1177,1360143716006101034),(1178,8523422703179470684310),(1179,175929444204576),(1180,8855419025868775497821),(1181,4722789838828884672534),(1182,157783140155406),(1183,1080949679992578107),(1184,108205613165563492789141574),(1185,10551947470165694996494),(1186,1094498968963309715),(1187,120410080518298),(1188,1360145915297792014),(1189,11142887365091176726542),(1190,15033565217),(1191,38690090848694061817782304),(1192,1094477525801844870),(1193,1396182408629731366),(1194,837771247731761298),(1195,38690090848700109802635312),(1196,28411527837543640338743310),(1197,10551974489564368805902),(1198,16443342985),(1199,2629947),(1200,230900663369742),(1201,136905506832562),(1202,316941062027643773381307973646),(1203,102816283861146),(1204,3514721),(1205,2892097),(1206,316941969976585266139268251680),(1207,15033442334),(1208,28412708595820634847920142),(1209,3449143),(1210,38689205305889981880049678),(1211,316941969976585272188058812448),(1212,232760536037143348928926007322),(1213,3416379),(1214,11621858637437777215519),(1215,123157785616442),(1216,123159933100122),(1217,1008886590141939808),(1218,38689205256349839109177376),(1219,125359426871496),(1220,120410416455834),(1221,3481903),(1222,233649442439182),(1223,176474837794830),(1224,15369453724),(1225,3383607),(1226,544999330613231648),(1227,1445686270402904086),(1228,1035951071812124711),(1229,1292563883072208918),(1230,1876188),(1231,131955220676703),(1232,2547999),(1233,614091407910364025504405029024),(1234,4722830405312002261006),(1235,125359158419656),(1236,14315123807345938333762),(1237,1876156),(1238,133606032556210),(1239,194067023839246),(1240,3579091739246187642912),(1241,824241204979908742),(1242,136905506963634),(1243,4722636725238116909070),(1244,3383631),(1245,2892111),(1246,3416411),(1247,299598114081900267279946555406),(1248,16644055070),(1249,2744607),(1250,136354475286558),(1251,16644833409),(1252,1094477526070542490),(1253,990912328639307915),(1254,1035930179346415677),(1255,1089973374874959933),(1256,136354072559711),(1257,136353267253343),(1258,120960037912749),(1259,1053905541636317214),(1260,1089999759597133854),(1261,8634085096041432768608),(1262,100615380688935),(1263,8634058074443668545626),(1264,66196252509633430609363084),(1265,8265123215508995563547),(1266,16309330130),(1267,1035930179346415643),(1268,4722789838828884639758),(1269,16711983288),(1270,842274297670213779),(1271,3481969),(1272,113259898986520),(1273,576512433108287505),(1274,13651113095330943262770),(1275,3449203),(1276,1035947773277192231),(1277,576527279736995896),(1278,102816753819802),(1279,1855553419247812640),(1280,1085497268139327537),(1281,2028404384168011861222355525255174),(1282,264949393987766173110248816646),(1283,13872528070710057934904),(1284,3416435),(1285,1121529913046163639),(1286,1360145915297710094),(1287,1117021357562339383),(1288,4722636725238385344526),(1289,2580783),(1290,136349642858551),(1291,2039903),(1293,11585073224686030372890),(1294,111225898279992691517685777),(1295,1612345298024710199),(1296,576504185160458262),(1297,11806492734450561318944),(1298,1657386792259280913),(1300,4169401053257889218574),(1301,13872528070709923864632),(1303,134156727894235),(1304,15839494261),(1306,134156593750236),(1307,927843788289327131),(1308,1080966175620202523),(1310,1026941125658230984),(1311,136355885498548),(1313,13651581469692323971154),(1314,123154966773775),(1315,990912328639144083),(1316,8264843959344266731547),(1317,15839494325),(1318,11585073225236054728730),(1319,13355929156955451023419),(1320,3416427),(1321,4464548966684787605536),(1323,35063092006408789468790858),(1324,4722848419710847377458),(1325,2596381178921790298400222076936206),(1326,1117025764669620397),(1327,16107307057),(1328,13872496541113814605880),(1329,8412728722990328021142),(1330,133605361270938),(1331,1121530463204548777),(1332,316949224343213723158590046230),(1333,14094229639),(1334,1026942225169875094),(1335,15302631633),(1336,936862535503896711),(1337,134705476894920),(1338,133605831188693),(1339,15302664396),(1340,851282596235452572),(1341,115462613680263),(1342,104576031414278396255133725),(1343,12322934001327489499150),(1344,136351858401432),(1345,1026942225236975816),(1346,8080610766820489085070),(1348,123709823721632),(1349,15839494205),(1350,1933525),(1351,133605831123122),(1352,12987016787982039646225),(1354,129207314784410),(1355,133597307232307),(1356,134155519877308),(1357,14094508182),(1358,4722803382063359827990),(1359,120410617782426),(1360,1094498968359362743),(1361,125359426732185),(1362,1966209),(1363,576514084926357536),(1364,38689094629935189986861085),(1365,23879015370781403396653070),(1366,16376365229),(1367,8634067138824709456076),(1368,232749654376493142173167042574),(1370,7505387856700126030729720984199195),(1371,127007687565462),(1372,38689205310399632243949594),(1373,13577380161132188794897),(1374,133604756594739),(1375,102815746965565),(1376,13577312604388730871887),(1377,8966176068551893532811),(1378,12987052816778052313120),(1379,1040432130579177622),(1380,55616491349509745386070151),(1381,4722789853673566847002),(1382,53332622934041),(1383,1950088878576943126),(1384,1657386792527863887),(1385,1035929081647349928),(1386,13208413754460270772294),(1387,136905507045596),(1388,11585037213481465954335),(1389,1058469622188753101),(1390,9187577558973266985127),(1391,12765561280205473407007),(1392,8966198612391372693708),(1393,133606502310101),(1394,1099008066753142984),(1395,9150675047680855924891),(1396,1099010266179010764),(1398,1085491220019650705),(1399,123708816728209),(1400,123616539322239865447612450),(1401,544987235649716256),(1402,544997684231471136),(1403,68626344792006845190309010120823250970),(1404,8634067131126651510962),(1405,1035929081647349937),(1406,990912328639324365),(1407,133603951558803),(1408,127007687368839),(1410,134155184070813),(1411,1666466560019808338),(1412,8929233004520058617888),(1413,2271889873848535090615370251567138),(1415,75264487762133718606119112),(1416,9187541523578440220872),(1417,38689795660247137419395104),(1418,1117025764334338260),(1419,544757697290793403921059741836),(1420,14094033031),(1421,901329760518984575619112189995),(1422,3579091739246120534045),(1423,931039717589282765553613455432),(1424,125359158263965),(1425,33853944681719847509622818),(1426,136355684122844),(1427,1441205211099496473),(1428,16309305557),(1429,1085497268138287153),(1430,8892321555856643178700),(1432,828762946549137542),(1433,1002761658545695085601533558850),(1434,1378133375638200343),(1435,62871706699349633019265160),(1436,1630361895557636173),(1437,13318999609771288756258),(1438,11843386209406458495008),(1439,986391685037965469),(1440,8929066404872709161106),(1441,1062970470889316507),(1442,5030592222368713049711823661826078),(1443,1396214294534086678),(1444,1058449279075721355),(1445,1855553418979311648),(1446,8892357587952868163744),(1447,1085492869623152800),(1448,120960977158219),(1449,15302664413),(1450,1094477526137757862),(1452,38689795628729639025369120),(1453,13651113095329265180691),(1454,134156593627341),(1455,8929061901822569136274),(1457,16711975116),(1458,71032730817081812624703643),(1459,136904768413877),(1460,129207381745837),(1461,136903963140277),(1462,1058470171944526011),(1463,8929066404873380405418),(1464,1090000867967975594),(1465,1090000317138444475),(1466,4722888963654916227154),(1467,131948912320545),(1468,102816619479187),(1469,129757137445021),(1470,129207381631133),(1472,8892393620597372199057),(1473,111230178262397112317435952),(1474,86441664338046867269173273),(1475,130306826453197),(1476,136905506980059),(1477,98967590600734),(1478,1085495068377850032),(1479,1094478076094898330),(1480,134156593365165),(1481,75264598474123358255087816),(1482,38690090848697360352673840),(1483,8966153550553824026801),(1484,9187573055373639614641),(1485,61479228978961233119319965065135325250),(1486,8412701696994047139994),(1487,74962330098709956113629384),(1488,9150648031032437604531),(1489,1094501716937072787),(1490,102816753819818),(1491,8265136760399987286172),(1492,15089945614031377539106),(1493,13208413748962376736809),(1494,52174511276858908223245567086349860904),(1495,133606300934298),(1496,1338782651207984607975840436797446),(1497,21270102386405180730532719012604297248),(1498,13355924648406880313355),(1499,133055538421906),(1500,120960038035644),(1501,127007485812883),(1502,1117025764669882573),(1504,74962330121231250302075052),(1505,34155991763780352463994912),(1506,53330340937759),(1507,136905372836068),(1508,134156258148561),(1509,1121521666642018464),(1510,132507057815777),(1511,4722789854223926640666),(1512,316946806048821131826218532896),(1513,1058471271858921682),(1514,57128644878783260614418486),(1515,136351656902713),(1516,176474837827598),(1517,1747451634491203618),(1518,122407096840658888262115334),(1519,1026944424931295389),(1520,436899195593818141),(1521,11806492700365566509081),(1522,1819509228529131554),(1523,102816485294234),(1524,819754099772031030),(1525,120409073991837),(1526,130307430555851),(1528,120960977551507),(1530,7637771781922016583734),(1531,601707171482019217629267410998),(1532,101167351849095),(1533,10551947455322220896270),(1534,136904230830104),(1536,1080977169931051089),(1538,1117025764334076084),(1539,12322906976431257542726),(1540,6774904225824438227951665614864398),(1541,8966153560996902494342),(1542,12212194965348715659298),(1543,8634062630277010899082),(1544,136905507045564),(1545,8486321992267675230262),(1546,1099010266178748588),(1547,12987016787981905813536),(1548,13577348635934797389872),(1549,1657391190910009447),(1550,1085466478122246174),(1551,136905036882101),(1553,1089990966390153351),(1554,914332989407846546),(1555,6510313497),(1556,8892393620597372297385),(1557,9187564043776204341424),(1558,1085492868750647441),(1559,990912328639144093),(1560,1630362445917470779),(1561,576514084926357533),(1562,133605830836371),(1563,436900844592824345),(1564,73148498426729669506531505),(1565,101167352037529),(1566,15101141145),(1567,132506252353551),(1568,8855364996965891448886),(1569,125359426871515),(1570,113261911916559),(1571,436900844861259805),(1572,1080994218401956011),(1573,128657693171867),(1575,13208386729564038815782),(1576,103916131229846),(1578,136905506963607),(1579,8486511142352177471567),(1580,297137347494716228791800496162),(1581,1099011915244781735),(1582,8265069165717538734161),(1584,1116991675178483832),(1585,13355924648408021327914),(1586,103366643605651),(1587,101167352135833),(1588,132505916629165),(1589,124806650757288),(1590,8412557571359201657000),(1591,1026919682631073959),(1592,8412526040113757872262),(1593,1026944424797135051),(1594,113643749955257346237980728),(1595,123615100178952994481725446),(1596,1012654900665982928595003260938),(1597,990912328102273181),(1598,101167352037511),(1599,131951059410974),(1600,1094477526137757831),(1601,68915671629080378624761991),(1602,18777373921608059924081185396179214370),(1603,614092315121305136628386701484),(1604,120410617364555),(1605,69823878640316744065187990),(1606,15503015966),(1607,1121521114201645228),(1608,8412557571358463312011),(1609,4722776353871411855374),(1610,133605361016971),(1611,810742502202212376),(1612,1026919682631098536),(1613,927840490828922958),(1614,1035941176207327271),(1615,981870484633411611),(1616,708167594684214036332414230542),(1617,35063092006408789804146743),(1618,136905507012792),(1619,8265123242997524987979),(1620,8264979081079198007328),(1622,1008905284121591904),(1623,544988887534665760),(1624,85768014356507),(1626,8486186851288941322263),(1627,126034464712438064106168349),(1628,1008885483583037465),(1629,27505239328229385457360910),(1630,1035926881885814886),(1631,3948013091777675517969),(1632,1117019163639873575),(1633,411077715929231053555777610326019267510278),(1635,133605830910133),(1636,1094503914618151085),(1637,1441222257086529568),(1638,11806492700915456532505),(1639,1008919572671356943),(1640,69520097640877802478682227),(1641,91282533493058972573630478),(1642,131953811923116),(1643,16644964481),(1644,72543223797119520225738892),(1645,1099011913835569335),(1646,124806113878154),(1647,6936696433977169379421),(1648,708172432675303137889026293792),(1649,1950111968992362521),(1650,1441218407722090521),(1651,91284894117785883143143462),(1652,1040432681274515591),(1653,6863017558368784269427),(1654,91284746525816695933976616),(1655,1914089222441812010),(1656,117570471193471488694116358),(1657,1000352270272777460025936576541),(1658,1026944420635943057),(1659,117570471175457090184601610),(1660,1026944424126046361),(1661,112443752355270242096021554),(1662,8892357587952867737753),(1663,1116992773615460380),(1664,136905506914492),(1665,891425031574052344718489354278),(1666,596758433233548811791408177292),(1667,767614100285683726121861111835),(1668,29922943411521552621125642),(1669,16616688732437931716369072554770653190),(1670,1360119526280503334),(1671,1089998668676251814),(1672,1414189110893436978),(1673,9187573048773751275677),(1674,133605830877365),(1675,1639371844329496620),(1676,1837530227933798444),(1677,1010270902122921203043815292947),(1678,1010267275345448851108805279782),(1679,487304290122605574901487157182466651111458),(1680,103916131229862),(1681,10551947481162623221791),(1682,247607957051781775102520213519),(1683,75264672265580160560324774),(1684,27505977247535228946481183),(1686,247606446115877198397983440924),(1687,117269494108169190139822114),(1688,122407096840658888262115343),(1689,10551960991959693385750),(1690,62128715694112),(1691,132505916776636),(1692,8892357580804700209309),(1693,1008910232930549856),(1695,1067478468093370536),(1696,8892357563211104788625),(1698,1116992772810154000),(1700,8855419025868774957083),(1702,13466420430076284846086),(1703,8634058081589755764803),(1704,74960116007462272485294110),(1705,32342344752912628957028366),(1706,38689094625413994817773590),(1707,8043708243427744768027),(1708,206716776947813),(1709,100616455241785),(1710,792372905794208221731896950798),(1712,8966158054153451397289),(1713,15827716260403152658446),(1714,38689205319406831163146266),(1715,8117346603139205382289),(1716,119857237680263),(1717,6863008500583537827867),(1719,55617266144289887205113992),(1720,1117021362931564587),(1721,133602945179801),(1722,2914887322415409610766),(1723,544997683627483168),(1724,269901153960467280018316476444),(1725,38689869402176441069002778),(1726,85771571437601),(1728,1117005969499996217),(1729,9150404814659709632569),(1730,129757070459037),(1731,1080962878159519856),(1732,927827291655487521),(1734,104576031436796394391986205),(1735,1026919682966642856),(1736,7018293135022669957784852675117087),(1737,13208386729564038815799),(1739,708167596529167687775148523579),(1740,1094498966950027442),(1741,1080992565912535083),(1742,113262180384783),(1743,337599989247519875276934325816577061290015),(1744,1080947480969617441),(1745,10201341985),(1747,981883686357368922),(1748,4722875442960160907296),(1750,8965959893569615552647),(1751,8486448143090188738710),(1752,127007687237782),(1753,1117015866649149592),(1754,124806851911818),(1757,708167596529302794110540963862),(1759,9150593983438795243670),(1760,9187573055373639614631),(1761,4722911480553876996152),(1762,5030636815414906390441789127819437),(1763,8043618117555973234715),(1764,8043618171433854951451),(1767,66196326490279354777616518),(1768,9150593969137224466464),(1769,133605360787591),(1770,1117005966950203407),(1771,544759813611972031365770264710),(1772,1085497266528452713),(1773,73450582483340364246081692),(1774,72544183090852946040463403),(1775,8486484144393913065499),(1776,123709756670112),(1777,842273747645841542),(1778,8117553791813956362419),(1779,1837511533753065478),(1781,1094503917369958619),(1782,11584825526706189361181),(1785,119857236893723),(1786,104576031414278396255363101),(1787,9150679558426973110419),(1788,544997684231274521),(1789,594280737700078172957720911904),(1790,554660008236408864685138469000),(1791,837753100084658209),(1792,1035930730914537606),(1794,8929174493463661822102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2562095,get4 s2562095 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2562095 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcae44c850f1019 0x5c44958d9b1421 0x3054291859f0672 0xec322898715ca) (w 0x1e2403e809514be 0xbac54083110412 0xba417382990a5e 0x29ec50b822913a2)) (q (w 0xddc01d849b0876 0x1f1a14cc0f911de 0x2474287889d1bf2 0xa64538841702e2) (w 0xcac50b89d1000a 0x126c477843b0452 0x78418842998076 0x320414f87330c22))) (q (q (w 0x126c2958a170532 0xec0038a7b08da 0x3e411485430cea 0x202c28788968533) (w 0xa661148299082f 0x308a05cc0070171 0x16b45724583800e 0x5c46fc45b186ee)) (q (w 0x170c11485428c23 0x16fc2a142998532 0x150a14cc2990452 0xa64114870d8b8a) (w 0x373c27484c88453 0x2514114803b05ba 0x272a14cc4650bfe 0xa6453181b309ce)))) (q (q (q (w 0x25144f282290076 0x208a14cc4650bfe 0x1332477c6f70a22 0x119401d890389d2) (w 0x24740998dda923b 0x2514550829911de 0xa6623282290076 0xec14c8bd30a55)) (q (w 0x209a48ec46513ca 0x17fa413c6f70a1e 0x204250cc52b0912 0x83a513c89d0a1e) (w 0x16dc47c800d04be 0x24c20080410b3e 0x17e420f860100aa 0x29dc244857d0796))) (q (q (w 0x26740a084970916 0x15662a8b290076 0x13ec53b848913c9 0xb7462a89d100aa) (w 0x14ac50c8d1505be 0x150c19580f50b86 0x289c11480f7104e 0x4aa02ac03b123a)) (q (w 0x143c3dc412b8c1e 0x1844291457d8f8e 0x289c01d89870c1f 0x126c4e8857d082e) (w 0xcac01d84970932 0x118c5314611923a 0x105c308843b0282 0x15601d891d00aa))))) (q (q (q (q (w 0x14aa308c2a11869 0x1542a148f98b86 0xa743fd4055923a 0x3d41888b30923b) (w 0x26cc11481bd037e 0x6fe01d84990452 0x2fc41ba83c714c5 0x26740df80f708ce)) (q (w 0x6fe01d822909d2 0x167c18081711255 0x1244592857d1346 0x8a433582970936) (w 0x3dc24b89870656 0x1544e8803b082e 0x6fc4138499144e 0x13220dfc2290076))) (q (q (w 0x143c40742978912 0x4e435948279136 0x8a41ea8297099e 0xa5e01d84e90016) (w 0x122453b8b871649 0x24ae01d84e9133a 0x16e40e3824b1b89 0x13a45578461162a)) (q (w 0x285c49549a38076 0x8a424249b380aa 0x268c1e784cf0272 0x26cc1ba803b09d2) (w 0x1540df82970452 0xf3c2644485942e 0xec2448a771347 0x2866288888e9367)))) (q (q (q (w 0x28b640785111115 0xa5a50cca191025 0x16b453b429780aa 0x13a4267806316e2) (w 0x24641eb80550076 0x1560df8485052e 0x183a0dfc27b0145 0x126c248857d0282)) (q (w 0x150c20b8a270656 0x261c02a89d10076 0xec02a8497082e 0x227c287881280ab) (w 0xec24c8054852f 0x92c51f8a9880ab 0x12162748b25038e 0x1062307c5bf00a9))) (q (q (w 0x4e4267441981ee 0x29dc3598a33879e 0x23bc48c803b1366 0x236414c82290832) (w 0x13a4307854300aa 0x15630785430076 0xa6649b826b131d 0x14a40da8db515fd)) (q (w 0x183e2e280548833 0x23bc359c467148d 0x78c00649b39466 0x119470288ef18a2) (w 0x2e1c2db8bf10912 0x15431c8a9907e2 0x246401d8a771366 0x188430082290c1e)))))) (q (q (q (q (q (w 0xc041b486dd11ea 0x126c0b889f104d6 0x267c01d86450a46 0xea114c60f13a6) (w 0x14443ff48ef89d2 0x268c5574a3b90ba 0x126447782289347 0x8a630785430076)) (q (w 0x152520cb530075 0x29da02ac2290b7a 0xfdc5924229977a 0xec523c49914ee) (w 0x298e48c805514ab 0x119426483ed14ed 0x246402a803b14c6 0xec2a184e90a86))) (q (q (w 0x144442340558c1e 0x20c2288c0550ffa 0x86c50d86c90db2 0x183e4cf81710a22) (w 0x7940168027037d 0x9ac4ab85610abe 0x28ec4d981350342 0x133c24381130c1e)) (q (w 0x167c1f88b8707fe 0x16f44cf8485162a 0x28643228a2d0a52 0x246453b84910a46) (w 0x274c24d89f105ee 0x2e7c288803b0932 0x126448c84970922 0x246411441bf8076)))) (q (q (q (w 0x1d6a114c03b0932 0x1bf4204839f0a6e 0x167c22c858b0b9e 0x844958b15091e) (w 0x27bc56a854d070a 0x1dec471873d0ec2 0x267c2b18a610eea 0x191451685270452)) (q (w 0x29dc1ef84911432 0x126c4f882f71232 0x144401d849913a6 0x267a010c1bf124e) (w 0x249c01085bb15ea 0x5c44f882f7037e 0x274c28885230936 0x2952010c03b0932))) (q (q (w 0x2bf455741bf9232 0x860df80208453 0x1f3a0dfc2f30a21 0x161a204c80d137e) (w 0x1f0443580e504d6 0x1ffc433886910de 0x2632242c0551086 0x59c3da868d04da)) (q (w 0x1cac66080e511fa 0x216446a88150fae 0x328c42a416780aa 0x9b646388cd11a6) (w 0x214446482890811 0x180413680550bca 0x2bbc0a78a9914be 0xec02a83130276))))) (q (q (q (q (w 0x68209dc11302e2 0x23f46fd41a1826a 0x59c09d84850342 0x44c20f807d00ba) (w 0x2fc426484cf090e 0x31cc53b859f02e2 0x17144ce8b250a46 0x16fc01d849b0932)) (q (w 0x8601085c30042 0xec010899d148d 0x1ff428788488043 0x4ee179805580aa) (w 0x1dd447181d90a99 0x16fc5138a610ac6 0x4ec2e2832b0a4e 0x209c02a8543052e))) (q (q (w 0xec24c802113a2 0x8601085430b86 0x6fc30083391329 0x148c31c863f02e2) (w 0x274c5578229170e 0x31cc01084650076 0x844ce84650992 0x2b840a040558076)) (q (w 0x15209dc4430876 0x1b340104055942e 0x59e386805580aa 0x289c0b38df90655) (w 0x150c29181710b7e 0x12644e8849b0afa 0xec09d80550076 0x8402a84170a86)))) (q (q (q (w 0x8602a85430b86 0x230c1c1403b91de 0x29da02ac499092e 0x820b3c46513ca) (w 0x8601d84171482 0x2e7a01dc1d912a5 0x686248899d1bd6 0x6fe42a803b118d)) (q (w 0x1ea114cd570641 0x29e05080a7048a 0x72c0e2830d13d5 0x1e7c5128854848b) (w 0x22ec1c1426d908e 0xc36010890a852f 0x1eda195c7830a19 0x846a844098316))) (q (q (w 0x6040bb8796882f 0x8409384ba8877 0x121622c87848887 0x64c3e48cb9100d) (w 0x10e621c88828327 0x1ada287c1851151 0x61440245118162 0x143e287880e8a87)) (q (w 0x239a2bec17d0f6d 0x161e0108ccd01ca 0x34442c88a970971 0x1c3c36483bb0436) (w 0x1ac22e7c0210e7a 0x224a2f2c02103b2 0xcac454460f8a86 0x1462195c0211106))))))) (q (q (q (q (q (q (w 0x220c40187c502fe 0xc2c63346458042 0x1ac601089128617 0x22722bec1770af9) (w 0x201a35bc8810856 0x18ea364c8931a46 0x2242366c5e114f2 0x193445046fd8c9a)) (q (w 0x8455388928e1b 0x1cae56687c48e1f 0x844498acd0f8d 0x1d6e6fa87e88e7b) (w 0x86c08e833f12f1 0x8445487e9194e 0x195e32b870e8ec3 0xd743f48177100d))) (q (q (w 0x329c56f880686bb 0x10ac529470f9152 0x843c1870e8ef7 0x1e0e1bb8ba68e1f) (w 0x209e401842b1021 0x23260108aa90fd1 0x2c4a01bc1cf006d 0x238e455865118ba)) (q (w 0x19bc670821b0645 0x32c425d87170d22 0x2a9a25dc0210626 0x2d4c3b089c706ba) (w 0x8426983131322 0x224c61987e691cf 0x2d4c4e385bb11ce 0x8418984d31322)))) (q (q (q (w 0x17e410d868291cf 0x244452884590c02 0x329c441878b0f0a 0x1f2418080211152) (w 0x134c45288af11fe 0x239c27f89c70a06 0x23be61387c48d07 0x221c4f28485116d)) (q (w 0x23fc6d18aa6890b 0x271c28184d3090a 0x239c341802109fe 0x225c47f873c8d07) (w 0x13fc28185bb0d06 0x220a341c4d311ce 0x2d4c4de88a90eb6 0x8426984850f16))) (q (q (w 0x1d6e4c88b528e7b 0x36243c3818f0fe5 0x2f82473c021154e 0x242e3f888cd04d6) (w 0x335c26988e70e79 0x2af4487473d8d06 0x47419f8459124a 0x1fa445588c9114e)) (q (w 0x239c0108cd7115e 0x335c269873d0b82 0x1cf6189875b0d06 0x1f9c44e826b1639) (w 0x134c3ad873d1126 0x1cf601086830626 0x229a387c4d30e1d 0xc0438785c11b86))))) (q (q (q (q (w 0x22bc45588ff0f92 0x13fc3418cd7114a 0x1c3e010873d0a06 0x1cae6d087870e55) (w 0x842428aa711fe 0x335c3958aa69193 0x1e1c45d472b8042 0x1c3c39588ff110e)) (q (w 0x1cf4281868309a6 0x224c47f86568e1f 0x13fc281870f112e 0x134c3418cd70e7a) (w 0x1a0e5eb83688caf 0x329c08e821b12f1 0x8424c88a90fd2 0x68c05484ba8e1f))) (q (q (w 0x90c17381ff06ba 0x1b341ac82a50c5a 0xaf422c848908d2 0x14ac4da85f904fa) (w 0x128418984d30b7a 0xfd430686e5093a 0x11f428283fd07f6 0x8a20ffc6570932)) (q (w 0x1ca438f866f0b9e 0x10ac6d042298436 0x194c28c85171b12 0x8a448544bb8042) (w 0x1c3c25081ff0976 0x183423e86e50672 0x7fe26986570932 0x365a114c11d15ed)))) (q (q (q (w 0x260428c87290d22 0x224c26987e70312 0x195c25087c70932 0x7fe0ff85178042) (w 0xce425c8ce30e2d 0x26ac22c82eb0776 0x27944f588b70f9a 0x2c844528897110e)) (q (w 0x128424c84d303fe 0x7fe0108657093a 0x10a41c385650749 0xd945d480ff0dde) (w 0x16ec4558aa506ce 0x1a040a580cd019e 0x4740c38af70db2 0x220c3e487e9114e))) (q (q (w 0x126445188751052 0x8419c84a10c1a 0x33e0108228819b 0x3fe13581951361) (w 0x1c7c06787b70fe6 0x183406685bb0976 0x145c01083390942 0x11f4372850507be)) (q (w 0x134c0ff85c10c1a 0x3fa066c6570932 0x1f344d582970672 0x140c59085bb114a) (w 0x128424e81ff019a 0x134c23e86570932 0x8447540cd8042 0x3fe65b878a819f)))))) (q (q (q (q (q (w 0x15f43dc81870fb1 0x216408d8b848297 0x843eb87f7102a 0x8a604885e483ff) (w 0x1c421d2c8ef1105 0x1cc11544bb8042 0x3e4399451780de 0x4b40d8457d83ce)) (q (w 0x173e0a68b8f00c6 0x238a316c42b1199 0x2cf441846578cce 0x223442387c5032a) (w 0x18b2340c0211106 0x8420984110776 0x323c0f182e08c5b 0x15f42e746cd853e))) (q (q (w 0x1c461358bc28e1f 0x296a395c02112d9 0x201c3e4826b0122 0x8442588ab0cce) (w 0x1cf640387c902fa 0x1e1e4308dff1951 0x2032396c2f30e59 0x336a471c1d9196a)) (q (w 0x2152475c4790906 0x15c2477c8c703b2 0x2042485c19505e2 0x8a646388550452) (w 0x2466066886516a5 0x249e430818f1ba1 0x249c3f0850311fd 0x2194269886f0f0e)))) (q (q (q (w 0xce41788ce2924f 0x146437287c10e52 0x63c269847d0942 0x210c01088610fc2) (w 0x2d8a495c60d12fe 0x249c49589578a06 0x2466066891910ca 0x9ac2ea872d0ead)) (q (w 0xae436947578ac6 0x230c3268484924f 0x843c64485912e 0x844cd8d32912f) (w 0x134c2428b529257 0x25b64278b52890b 0x17fc36380dd168d 0x1e1422c869714da))) (q (q (w 0x20524bcc02109a6 0x843fb88d101fe 0x26460108af2931b 0x220c4cac021154d) (w 0x239e47388aa9337 0x1fa445480ff100d 0x29f43f940ff8042 0x244c4de842b104e)) (q (w 0x1972489c0210f16 0xd941378273068a 0x21c3718cf706d2 0x305c28589750e52) (w 0x203c466811b0856 0x244c41988b50fe2 0xd744c682f301fe 0x15c2285c9c71a9e))))) (q (q (q (q (w 0x228444e889305e6 0xd744cd850b06ba 0x12144e384d30b7a 0x16f43bd88548a17) (w 0x21643ef884b031e 0x1214269850b108e 0x3764396450b8042 0x3624579878d04be)) (q (w 0x22444238889193a 0x1dee01089c71106 0x841798b3d06d1 0x244e26989948f1b) (w 0x1f7c425818f1329 0x3fe4ca80fe92eb 0xd9412e83451409 0x158439686dd0d5e))) (q (q (w 0x99407480e70bc2 0x7643c6892b04be 0x226444982f30122 0x1f9c44d88a1100a) (w 0x25d41ae80ff112a 0x134c4e3877b1a9e 0x2ca428283fb07ea 0x3fe242850b0a56)) (q (w 0x229c3478dc31155 0x265401089c7115e 0x142c07f835d138e 0x1b7207fc4d3090a) (w 0x327449b84858e5a 0x142e4448563108e 0x7642b1848506d1 0x22cc461826b1b06)))) (q (q (q (w 0xa5c0e581c50392 0x121627b84fb130e 0x121227bc5630e59 0x17042dd8cd7092e) (w 0x202a242c96d01fe 0x1e62357c7ed02ee 0x1e363ec877b8316 0x121624286af16a5)) (q (w 0x22446c0850b1119 0x271c26988e68a17 0x1b740ec872c8d5f 0x15c449b88a711d2) (w 0x367c40a48b385e6 0x134c35788b3115e 0x1abe01089c70a16 0x214442a85630e21))) (q (q (w 0x1abc42c87119096 0x170426985bb0a16 0xd7424289c701fe 0x16f444640ff890a) (w 0x121601088911aee 0x844578d771155 0x15c4464889c8d5f 0x2d6446a457185e6)) (q (w 0x12142de86af0ae2 0x13fc4e3850309a6 0x2152242c02101fe 0x216442585bd129e) (w 0x13fc4e38485108e 0x22a2242c02101fe 0xe922b8c89312f2 0x2a9c2b843a591fe)))))))) (q (q (q (q (q (q (q (w 0x14ac4e384d3142a 0x134c1d288ff0042 0xd4c4d584ff0a06 0xe9624280ff1232) (w 0x134c1d28aa71095 0x8407f84ff138e 0x39424f87d2874b 0x231c40881d91256)) (q (w 0x121626982f31166 0x9ac60b8091135d 0x23544578cc1102a 0x22cc24287109167) (w 0xe942dd85c10a16 0x2c8427f89c709a6 0x3fc48c83531356 0x121624f873c874b))) (q (q (w 0x10e4242849f1b45 0x110622088ae890b 0x142e42581850ff9 0x2c844e385bd0909) (w 0xe9448c83531356 0x203a242c0ff09fe 0x15c40c2854312f2 0x271c28184850a56)) (q (w 0x142c17984391356 0xe9448c83530882 0x2582242c0ff09fe 0x764135809109ee) (w 0x13de45388ab100e 0x209c40881d90ead 0x170427b81850ad2 0x110428584850b76)))) (q (q (q (w 0x13fc4e383a50872 0xc3438f40ff81fe 0x12162ec880e874b 0x201a27bc2031731) (w 0x22a445587a70102 0x1a02040c8930fd2 0x26c22a1c8830ca6 0x8452f818d831a)) (q (w 0x15ec6148ca48ae3 0x16f429589b50ef2 0x2a42b880808bb3 0x329466a82090a86) (w 0x325a2a1c1a30aee 0x2fa46c38c9b1216 0x15c61a8834d1a76 0x17642b885430b8d))) (q (q (w 0xd341a883f507fa 0x1b9428283390c6e 0x2464269824508fa 0x128407f84990c1a) (w 0x126407f424581fe 0x6340c986568a87 0x26da0c6c02114be 0x229c0ec8aa50326)) (q (w 0x6322b8ca5f1096 0x15c20c6c561041a 0x2a452f87551362 0x13dc0c68ca50412) (w 0x12841ae81a30b76 0xd441fa83fd18d6 0x1b942828339069a 0x2464269854308fa))))) (q (q (q (q (w 0x91426085c10c1a 0x2d8a0c6c02101fe 0x63428183531356 0x265207fc91901fe) (w 0x134c0c7886f0c9a 0x3343f0875b10c2 0x21bc24f8786831b 0x21940c684ff1642)) (q (w 0x2d4a0c6c0cd09a6 0x2d4a122c75d0a7e 0x63407f82450a72 0x534031813c848b) (w 0x18443ae8635171e 0xc0447844c191b2 0x22343e2864504d6 0x53227bc9c71122))) (q (q (w 0x1caa031cb8f00c6 0x2a40408c0114be 0xd744e381a309ee 0x2d541018209060e) (w 0xd341a88c5b001a 0x3f403183390c6a 0xdfc14f84d30afa 0x23ac28283fd07ea)) (q (w 0x3fc0c682450982 0x3fc0c684c10b8e 0x10642ab83748103 0x37dc23480ed0c22) (w 0x91404080070016 0x23fc540408181fe 0x26ac0318c810456 0x140c1a985cf029a)))) (q (q (q (w 0x20607f818d0102 0x5a4076c8e51995 0x3f60108803111a 0x319c18380091245) (w 0xdfc25880f51ae6 0x9143c185c10a0a 0x20466488eb053e 0x2042104c0ff031a)) (q (w 0x297c4ac880d168a 0xb404f894d0eaa 0x8443998cd5004e 0x5440aa80f91902) (w 0x2e3c2e7814d0226 0x82427f83530e1e 0x2040c68cc90b76 0x332a040c02101fe))) (q (q (w 0x21ac39483390dc6 0x11f42de85190dca 0x25fc040860d09a6 0x33443087e1031e) (w 0x11644bb41518042 0x63c0a8852b0bf2 0xeec30684d30fc2 0x218442e885f10d2)) (q (w 0x334040849912fe 0x219404089570042 0x9ac4d84151819a 0x1b9419c85bb10d6) (w 0x1d6c430818f08fa 0x33430684d30fc2 0x546010808102a2 0x3340a8886512ad)))))) (q (q (q (q (q (w 0x1b3463540cd8102 0x6d4031834d06a2 0x336c2348a0b0afa 0x323c41a41518c1a) (w 0x336c0a8852b1992 0x3343068a0b053e 0x1e32040c0ff0102 0x843bb40cd8876)) (q (w 0x546010816881ff 0x14720aac02102d9 0x8428c41698042 0x5ae010816a82db) (w 0x12f20b7c02102dd 0x8425c418d8042 0x916010851a8413 0x103a1fec021097d))) (q (q (w 0x84208440f8042 0x1036010840c8823 0x2592209c0210825 0x844f444198042) (w 0x11f601088f28877 0x26c225cc0211561 0x8454844bd8042 0x130601086c0897f)) (q (w 0x1a5a27bc0211221 0x843c545198042 0x147601087908a37 0x2b2a29cc0210c8d) (w 0x8449d45438042 0x15f601089148ae3 0x2dd22e7c0211241 0x8461b45d98042)))) (q (q (q (w 0x18de01089248c23 0x3022322c0211709 0x844b846478042 0x1a060108ca08caf) (w 0x32ba34bc021121d 0x8452c46c18042 0x1c3e010877e8d9b 0x3592388c0211349)) (q (w 0x845e7472b8042 0x1d5e0108c468e7b 0x34d23adc0211aed 0x846bd47778042) (w 0x1e1e0108bb28eff 0x370a3c5c02112b1 0x84496478d8042 0x22ce01089fa8f23))) (q (q (w 0x2f42464c0211b75 0x8403548e78042 0x23ae01089f280d7 0x36a2065c0210195) (w 0x842e648f18042 0x23ce0108b948b9b 0x34ca485c0211aa9 0x840c1490f8042)) (q (w 0x182601086088307 0x1472010c0210739 0x113c5e5439d9ac6 0x24464ce8b92889f) (w 0x24564a48a131a21 0x1d4c12283eb0ba5 0x9121f5c4310e3e 0x5aa48cc42309ae))))) (q (q (q (q (w 0x25a40b449218232 0x24ae49e8154924b 0x24b6343871f02d1 0x147a49dc1f104ad) (w 0x2bc028801d03e2 0x5540b5825b04b2 0x147e15986910d6a 0xdd249ec9bb0489)) (q (w 0x236a3eec0070fba 0x7e462c48db8436 0x134c19c86ca929f 0x256649d869e8d97) (w 0x1b8c1b4851f06cd 0x40405681508a3f 0x1ad46ae40ad81be 0x61440949618dc6))) (q (q (w 0x25b6537815892cb 0x14624b8ca6f0151 0x5be0b789758d22 0x22fc4bbc4ab130d) (w 0x2a24bcc965115a 0x263603a8159021a 0x259445688bf033d 0x604409496592f2)) (q (w 0x204a4b2c9650f66 0x25964b287d502fa 0x36a4bcc5ad16e1 0x57424082bf0216) (w 0xccc198805902be 0x150a085c1310016 0xf244bc415f8436 0x136413584bc92f3)))) (q (q (q (w 0xa7405f83369337 0x1c0e381840e853b 0x267e20f85c31895 0x269612182490151) (w 0x23424d7c4a91029 0x35342d349b18a4e 0xf661f783d89367 0x26f6385869102d5)) (q (w 0x22aa4dfc6531959 0x212a4e8c6530ca2 0x229c45488ad0d7e 0x1afe32988a310ea) (w 0x72c0e281c9137d 0x279632988a893a7 0x307c31d8351137d 0x12642df89d093d3))) (q (q (w 0x27c42df8cd693e3 0x27ce326886e93e3 0x229a4fdc57b13d1 0x194c4254a138ca6) (w 0x286632988ac942f 0x318250dc64d11a1 0x5ac4b74a278c9a 0xc144df4a2d929a)) (q (w 0x270235fc6bf0612 0x126466b4a3b824e 0x140c32987609483 0x274c4e389f116c6) (w 0x220a3b0c4d31302 0x169a529c9f10ca6 0x85c4d94a558e92 0x194c45149b3843e))))))) (q (q (q (q (q (q (w 0x26fc184895494b3 0x26d42fc82bb0192 0x18bc17586bf138e 0x16f42e489c70c32) (w 0x25fc4e888d90b76 0x271c53389e88d7f 0x27a612186be92ab 0x1afa52dc49d138d)) (q (w 0x269c31c8aad0bae 0x2d7235fc9d313a2 0x271c35f8b630ec2 0x25fc4e885bb13a6) (w 0x9f457d8a168d7f 0x16cc65187650bc2 0x189c31583831432 0x1afc30086130c1a))) (q (q (w 0x284c4e989c712fe 0x27442dd89e50b7a 0xe1c35e46bf94b6 0x96c2a8821d011e) (w 0x116c35a873104ae 0x162c52b87470e82 0x28123a0c5270776 0x6f43aa878b0026)) (q (w 0x7b413c896f06ba 0xd4c69d8113026e 0x269c519863f0ff6 0x194c43a87411302) (w 0x27c40d5828b0502 0x279452c8a5313a6 0x97c2d983df0b76 0x27442de8a1303b2)))) (q (q (q (w 0x1544205858a837b 0x1ad448f874304b6 0x6f42f7876b0ece 0x294c57d8a1703b2) (w 0x27942de8a130a4e 0x6f612f89d10b76 0x26044d38de50c7d 0x1d0c2c583b70776)) (q (w 0x6f413e85ef0ece 0x28642d985270bc2 0x1834313862b0706 0x274c4e386010c26) (w 0x27942de8a1314a6 0x1afc52d89d10b76 0x17742ed8954837b 0x27ec2f0440b93a2))) (q (q (w 0x2f1c2edc9d1138e 0x271c35f81bd0816 0x25fa0dec9d113a6 0x176c1c184f10ec2) (w 0x178431383b10c72 0x27442dd89d3138e 0x176e0de859f151a 0x177420589e90c75)) (q (w 0xa243b1440b93a2 0x30e450b45dd83b2 0x97c4bf821b0bba 0x17765098a190a4e) (w 0x1afe04186530f4d 0x17bc3b586b504b2 0x274c4e8827d1a82 0x28f23a0c25f14a6))))) (q (q (q (q (w 0xedc4c08459093a 0x28242c88c630bda 0x76412b86ad14a2 0x274c3a08afb142e) (w 0x1854300825f14a6 0x183450c85270c56 0x6f42cf85db0816 0x27942de8a13138e)) (q (w 0x2d8a356c9d10b76 0x17bc1408b2307be 0x286429385c913a6 0x285c10a81a91426) (w 0x8445b789bf03da 0x183431585dd0d5a 0x16f42dd89e50c02 0x176c205861513a2))) (q (q (w 0x1d064e381bd0b3e 0x1dac35a86bf04b5 0x7644df82790e82 0x284c5298a1716de) (w 0x183431585dd04be 0x102c30089c70c2a 0x27942ed81bd0b3e 0x8444e885bd0b76)) (q (w 0x1afc52945dd8d5a 0x25bc4a6890e8d5b 0x96c0e782e701ba 0x1dac35a86910d5a) (w 0x2bec13e8d410bde 0x18ac50c85270bba 0x102c30086150c1a 0x6f42cf85db04be)))) (q (q (q (w 0x16f42dd8a1313ca 0x294c4e989d1138e 0x102e2498c2c837b 0x6f44e889d3138e) (w 0x1dac3488a2c8bb7 0x44c30085270bda 0x52431c89e508b2 0x1144e985bb0992)) (q (w 0x244450c845707ee 0x271c4e889f10a12 0x103c3a28590808b 0x279429383bb0436) (w 0x294c4e8897f0b76 0xcdc0898a2c8293 0x16442f7821104fa 0x1c143488a511412))) (q (q (w 0x149c1dd840f0e16 0x18e430085bb13ca 0x284c02289810292 0x24441fb8a190b7a) (w 0x27c42ed850908ae 0x108452989d1138e 0x6f41d589d314de 0x11420586ac808b)) (q (w 0x274c0de89d1138e 0x1520a4c491008b 0x524022864d0892 0x8e4119832080ab) (w 0x102e53b8044837b 0x72c0e281c9144d 0x142627d8bbc88af 0x102a2edc64d10b1)))))) (q (q (q (q (q (w 0x102e02284570a12 0xbc40ec898f06c1 0x11424c840a86c3 0xc844be89c08817) (w 0x1bf44f98a3b0436 0xce4291817113e2 0x1dd431181fe8bbb 0x18e4300873f1326)) (q (w 0x11424c85db17ae 0x164033840083ff 0xff408987fb066e 0x7fc13e85ff08b2) (w 0xe0c2b0866d0e2a 0x27c437e83bb0a56 0xd4c100820b16aa 0x160422b81490bba))) (q (q (w 0x126450d83b10a82 0x102c31f804500aa 0x1f5c07289c080b3 0x1df4362862305b2) (w 0x2f5c2ed81d900b2 0x180450d85dd16aa 0x82c2b0863f0c72 0x1542a085810402)) (q (w 0x11420584990762 0xc9c0a7835880b3 0x164386841b175e 0x18fc52580550a46) (w 0x15042c081c10a56 0xec4022840b0932 0x232a02cc0450936 0x1642de81498c9a)))) (q (q (q (w 0x27ca02cc0450932 0x2bec5cb827d122a 0x126c3eb414f84be 0x37540a785db06c2) (w 0x289c13c82030c9a 0x16f412f82430292 0x18fc19c80590bc2 0x148c0b889f11496)) (q (w 0x102c24c8a1b00aa 0x126422b8bcd008a 0x115c5a985bb008a 0x11452080450932) (w 0x1564de840e808b 0x10541db81131555 0x16d45bd40598992 0x53e1868b4a8293))) (q (q (w 0x334c43387111085 0xd864d3863c83ff 0x1fa2205c045029d 0x115e02288610f02) (w 0x1142edc30d13fd 0xd92311c3390bbb 0x27dc44b46ad808a 0x134c12246bf8bde)) (q (w 0x3940be809c848b 0x21467b8150813b 0x5f42c346c582ee 0x1bf64f785388b0f) (w 0x1342382c7690a35 0x19a429c43d387a6 0x30f45ef8cfc8cd3 0x1cfe47281508e1b))))) (q (q (q (q (w 0x2a23a0c51f0a31 0x5623a2c075089a 0x71c13d474781a6 0x1d0c29c47618386) (w 0x24dc0488bd88ec7 0x9ac04e476584d6 0x1d9e4bb819e813b 0x5a232fc2af0cbd)) (q (w 0x185460a47698856 0x167c3b94615838e 0x1c04602476b8c02 0x1dce0fb8b0a8e03) (w 0x340a386c19b0e19 0xeec334477d859a 0xcc43ce832e8cd3 0x244661685e08f3b))) (q (q (w 0x16ec46c8d990f39 0xff214dc29b038e 0x5c406749158776 0x9746ee872e92ab) (w 0x85c501472f84b6 0x5ac190804d002e 0x25ec28e866d0ae2 0x2d4c592496f8a36)) (q (w 0x1924515885092ef 0x1094377497d90b2 0x114067497f8852 0x280a4c7c33f1303) (w 0x7d400a8235056e 0x40c1b480ad0202 0x125c0d0401582aa 0x132461284cc815b)))) (q (q (q (w 0x6860bb87808207 0xd340fac3511b0d 0x4b4098871c856f 0x26fe12f814e937b) (w 0x270618183071b0d 0x1c7200ac01506c9 0x146a4e3c0f701f2 0x274e50489d1808a)) (q (w 0x1d8c2c849e58bde 0x27a6179886e8ec7 0x27c644e812710d5 0x150a4f9cacf0a31) (w 0x1d6456849fb8512 0x233c10d870e8eb3 0x342c0b549ff90da 0x3a417682ef067a))) (q (q (w 0x10ec0a780cf0d22 0x1972501c0450a32 0x59467b831f0676 0x13046788d2e9427) (w 0x19bc13f8a130ae2 0x23413fc0450a32 0x280c19e82ef010e 0xc3436c836706d2)) (q (w 0xc541b24a03808a 0x1140f781f305aa 0x1c0e38185d29427 0x332a1f6c3ed166d) (w 0xddc47f47598eb2 0xbc4072847c942f 0x13fc0cd85229433 0x289e09681569437))))))))) (q (q (q (q (q (q (q (q (w 0x129625284ab173d 0x1a5a515c0910825 0x343a516c2e304fa 0x149c35f4a3b8916) (w 0x15c4504878e8d7f 0x1e623c7c04513a2 0x201a50ec811143a 0x29066d187c902fa)) (q (w 0x128a4edc9db114d 0x8fc1154a5395de 0x13ec1ee423f8146 0xd444ea4a5789d2) (w 0x3e46f14a5989f6 0x1e3c13b877a94b7 0x15c3008b71049a 0x18ec08980651212))) (q (q (w 0xd441118c910b7a 0x204c25481c10b6a 0x296c06e829f04fa 0x52a126c2dd13d6) (w 0x1e3e1ae877b895a 0x44c09880450ae2 0x24264f581c11922 0x2f2a21dc0450875)) (q (w 0x29860b8894d0dce 0x1ebc3d986bf0f59 0x9e4530843b00fe 0x11342f046bf808a) (w 0x4244ae80410b66 0x180435f820f0766 0x1de42bd862f08fe 0xa5414f827d1212)))) (q (q (q (w 0x296c00282df01ba 0x16f412682dd13d6 0x27d444d40418b76 0x9364fa87f0841f) (w 0x234a35fc0450a39 0x33a3bcc9650eee 0x11b2484c0450672 0xffc624447b88f6)) (q (w 0x4c431f815d0666 0x296c3bd8b4909fe 0x29023bdc1710082 0x42a3bdc77b01ea) (w 0x42e4f58b630a06 0x343c2e3822716e1 0xfbc1fd86e50c4e 0x171a4aec37d09e2))) (q (q (w 0x18fc31385ad1a1e 0x2d8c245895d0c7a 0x296c16f829f0216 0x42e02082dd13d6) (w 0x42a16fc26b1119 0x15dc648410b8932 0xfbc1fd8b710b8e 0x27ac31a862f16c6)) (q (w 0x27ac5198b6287df 0x1fcc54e889c92bb 0x3b448749f59156 0x2a7444040ed808a) (w 0x27d407687e51106 0x266c40240ed808a 0x3b440888070fb2 0x257419c80dd06ba))))) (q (q (q (q (w 0x42c193832507de 0xa7c16e8a5b0082 0xfbe0228a2081db 0x1264085835301d9) (w 0x243c4e18a2a81db 0x2576048880c8217 0x22aa1cac3951149 0x25324cdcc0118ba)) (q (w 0x33a4e1c171013e 0x298604989f594be 0x1dee3bd83530f1d 0x204c40689d913c9) (w 0x1409c8dd68f1f 0x107c1fb845093b3 0x2d8c1bb83cb0916 0xb7452d80ed13d6))) (q (q (w 0x1a41fc841e88a3 0x27ac5b183cb0916 0x3b42288325064e 0x2982034c2dd14b6) (w 0x17402f83330672 0x3b40208a5b00d2 0x53a020c0450ef6 0xeec02a406984d6)) (q (w 0x25d44a140ed9152 0x114606e8a2c85bb 0x10423bdc3091ac1 0xe8c4a749e5885e) (w 0x7f44fe8c98929f 0x1146228857093fb 0x2e3c2c784e90279 0x88c12087010c7e)))) (q (q (q (w 0x163e02082e6827b 0x18a4540819b0279 0x5341208d8f0bc2 0xa7c0e08ad30bf6) (w 0x18cc2f0413d86a2 0x17ec101820b0e03 0x2bec10087008417 0x1e7464d820b16aa)) (q (w 0x16f414d85bb027a 0x236454786e70bf6 0x4f62df8887053e 0x2a8a105c6350f39) (w 0x2b4c3158a8114b2 0x4f45a6820b0382 0x236444385fb151e 0xa7c2dd85bd0b7e))) (q (q (w 0x2e3c2618080827b 0x2a841a885b50c7e 0x20d2105c8d90b7e 0xc3436c836505d6) (w 0x16ec3ce8339008a 0xa7c46c8aa10416 0x4f42df8883032a 0x4f410c87c4827b)) (q (w 0x16fc14d820b1936 0xb46d6413d853e 0xa7411e8c648417 0x32545ee88808433) (w 0x2084438880302a2 0x31ac4d644c381ba 0xa7c4e4823d13fa 0x6c231ac2c303fa)))))) (q (q (q (q (q (w 0x2a82380c14d18ca 0xa74061821919ba 0x18d45c740c38016 0x86614f82e305d2) (w 0x86414385591245 0xa7c00380c305d2 0x2e946648c6a8187 0x7f42ac852b0b36)) (q (w 0xa7614f82e905c6 0xb1429f83510011 0xba417181fd0bf6 0x140c6b4459b853e) (w 0x18ac18888ff0c7e 0x166c0a68d3f08ca 0x2a8417481fd0432 0xb8c2fd82c50a7e))) (q (q (w 0xd44031414d853e 0x30c0a681af18e2 0xb1429f82e903fa 0xa7c171829d0bf6) (w 0x348462d81ea829b 0x332a14ec1c3058e 0x170c07e42c58e7e 0x106207ec0450a56)) (q (w 0x297c3d3880700fe 0x171c20f892f0282 0x14fc31980cb0b3a 0x2a842fd8a0b091a) (w 0x1740a5812b01fa 0x374022813100ca 0x44c14f813d0672 0x3f60a680f50652)))) (q (q (q (w 0x1bdc338817d0589 0x44c07a80fd0e3a 0x374061813d008a 0x291207ec339029a) (w 0x73c5aa83090196 0x297c0c98a110d56 0x123420f892f0282 0x14fc64c80f5008a)) (q (w 0x171c55085fb151e 0x17c0338ac30a56 0x3f44e482110362 0x5341a883390186) (w 0x3f614f829d027a 0x84426186a319d9 0x54404581131392 0x5f434389010832))) (q (q (w 0xc1c1b187c50db2 0x7b40f18b5505d6 0x326c401882304d6 0x3f42a085c5111a) (w 0xa7c02282cb053a 0xd4419c80dd0186 0x53407c813d029a 0x18c07c87008187)) (q (w 0x2dba061c14d0186 0x68c05440fd838e 0x4f609b891c8257 0x19c574852f066d) (w 0x13a426684cf1466 0x28ec64540678272 0xc240e0857703c6 0xde43098360829b))))) (q (q (q (q (w 0xb162c782e0853b 0x9a446689110f5d 0x2764598431184d6 0x4f6005813c8653) (w 0xd861bc84610829 0xde60f083090589 0x106c232855b0a55 0x130e1358d9a8833)) (q (w 0x2cfa297c47306b9 0x18342fc455b86a6 0x166e0038e008b1f 0x332a2cec4f11779) (w 0x18c38045fb8ca2 0xa761c0829c8c57 0x1aa31ac64f0ed1 0xdfc2d8406b8c96))) (q (q (w 0x19c64e589a28b63 0x24721f5c64f07d5 0x5f450c46a38016 0x9c632682708d57) (w 0x2d921b0c38106c1 0x193c4734381879a 0x3fe32580fe8def 0x1d62380c5330ee5)) (q (w 0x194404e473f8ca6 0x129625684a4813b 0x23ca328c6511625 0x6644c647598c92) (w 0x173632985cc8ed3 0x236a329c1a91365 0x1dec0a642338466 0xc4612f8310829b)))) (q (q (q (w 0x1822396c64d0e59 0x1141b346098c9a 0x55434386d90c9b 0xb9c245855e8ee7) (w 0x78e2bb81e30612 0x285a035c61900d5 0x19243c6437b86f6 0x15de32788f08917)) (q (w 0x1f72056c4990159 0x1484523464f81ee 0xc4645b83108a43 0x5aa283c64b0a0d) (w 0xfc41ee464b8d8a 0x1dee17987fc8d8b 0x133a3c6c5330a99 0x1f76274897717da))) (q (q (w 0x1fa241ac99d14ed 0x11dc5964887823a 0x37844ce8b4d0892 0x137426d86ec8893) (w 0x22fc040863889b7 0x341226ec53f0a7a 0x337a124c2490496 0x236e1fe82090226)) (q (w 0xb12473cc9f1b8d 0xb0456e48f1839e 0x23ce33686be8583 0x244640389c502d9) (w 0x50c09f805702c1 0x1f04180886e827f 0x2204093885c923b 0x49c48a49779006))))))) (q (q (q (q (q (q (w 0x1a046e4816a922b 0x11a415185fe8d03 0x268e02e8142931b 0xd724bac97502d5) (w 0x20524d6c17102ba 0x27a442149b38ef6 0x215417988d4938b 0x203463a88149397)) (q (w 0x224c076888293b3 0x1d9445540ed900e 0x23524f4c8071106 0x27f644888af0aee) (w 0x285e3aa8a5f0f15 0x2866680824b15ad 0x442496c92d02d5 0x333c403411181de))) (q (q (w 0x1f146fc8890945b 0x2232519c889111a 0x56a51dc8110122 0x1e4c380413f827e) (w 0x26745ae8a76948b 0x1fa40c587a6948f 0x10ac435418b9afa 0x1ee4180881494b7)) (q (w 0x298e1758c6714c3 0x52a533cc811245 0x34c5134a7d86a6 0x13fc5448a72944f) (w 0x2a065778a7694e7 0x11a45d1852b0bfd 0x202c4c34a878542 0x214c51188d09017)))) (q (q (q (w 0x2a261dd840e9447 0x2a3627f87ed130d 0x1f92547cc9f1b91 0x86c39e4a91867e) (w 0x2a5e6b588489527 0x297c3d881810a3d 0x20dc45c887b008a 0x20440bb87f2953b)) (q (w 0x2a962178aba9547 0x29da553c26b0ba5 0x5b2554ca590392 0x1cf2558c6870e3e) (w 0x302a559c11d067e 0x343432e4abb800e 0x2af617682ef17b6 0xf861f083e90b15))) (q (q (w 0x2b0e0fc81f10a99 0x2b2e3db818f0f91 0x2b2c0ca81870fd1 0x21a429388669597) (w 0x2b3e6098852959b 0x15ca56fc21b1265 0x16fc1ed4ae18e76 0x18e455683f10b72)) (q (w 0x2bae35482208b73 0x1af2579c4ab09c9 0x116c63180510712 0x104c1f0839f08be) (w 0x2a243c285270a1a 0x14e43a187070776 0x20421f0c51d0e2a 0x1c32286c7b10302))))) (q (q (q (q (w 0xff235ec7950f56 0x1bf42ea4785824e 0x8e460683c08dfb 0x147a1e0c53507ca) (w 0x204c3d98a8980fe 0x9a45444af790fa 0x8ee11d823e9513 0x1dda11fca7105cd)) (q (w 0x8fa538c23b157e 0x16e255fc41f0066 0x29c0d18a57147e 0xb840788025052a) (w 0x2ba2012c00505ce 0x29c40fa42e1947e 0x5c4170899f098a 0x2b4c11d80a7052a))) (q (q (w 0x1401281e1004e 0xf1c2e284030186 0x9604a85bf157e 0x9e55f802b047d) (w 0xae3d8807f1021 0x1462053ca5f029d 0x2b5c5db41f59512 0x8ee54183c707e2)) (q (w 0x16fc07c8dc105cd 0x10dc3d5423f8b8a 0x2e41e38383052e 0x19d42108027047e) (w 0x15f42df849d01f2 0xbac0534027808a 0x9e2df8045004e 0x9ac2108a85052d)))) (q (q (q (w 0x2e424e814f0afa 0x11407c83970cea 0x8fe01380950b7e 0x23f437084211249) (w 0xdfc45d83dd126e 0x2a0c50c4297800a 0xa5c004892f11fa 0x19d424e84650b86)) (q (w 0xc2411f80f914f6 0x16fc02282eb060a 0xb041714027804e 0x171407c8a7b05ce) (w 0x9c4f5423f8b7e 0xd44278863e852f 0x2e46418b630b6e 0x8fc64082c501f2))) (q (q (w 0x23f2013c027052e 0x29ec003892f0476 0x2d8c24e80f90cea 0x8ee24c8027114a) (w 0x201a11fc0450a31 0x11411d87a703ea 0x9c41488a310ea 0x128452040278932)) (q (w 0x9e24c80270477 0x1bda14bc3031add 0x3e453d42c184d6 0x18f4556835885c3) (w 0xdfe24d814a8607 0x25ac31a43dd86ba 0x33e429143f1926e 0x7a44988a2e898b)))))) (q (q (q (q (q (w 0x20ca2dcc465099a 0x6b60d481ad18c6 0x1140c08275029d 0xc8c4ee825c8ceb) (w 0x1a24346897b1316 0x1cc321432382d6 0x2bbc2258a7309f2 0x342a27cc4ff0a46)) (q (w 0xe1401b464397c6 0x1a260228068806f 0xe9237bc301032a 0xe8c52243a5808a) (w 0x22cc15c823508ea 0xf9c2ed814f09ee 0x20ec1d2816d02d2 0xc040ca804510fa))) (q (q (w 0x108c52243a58dee 0xae411a84750746 0x53c27b88b30afa 0x21f441d85db1612) (w 0xc040ca8513008a 0xe943ea46f78faa 0x1eae072890e874b 0x2652492c4f518f5)) (q (w 0x309c3ea4931808a 0x27761ad8bac92d7 0x1142ed83391a6d 0x27ac17889dc93d7) (w 0x19bc45e826104ca 0x233c10d80450a32 0xce469c89ce93bb 0x2d8c24e89dd06ce)))) (q (q (q (w 0x146437188bf0926 0x18f24e7c313008a 0xce417581cf1a4e 0xd9c1b489ff10ae) (w 0x146437181950c22 0x235a4eec313008a 0x30aa4e7c195139e 0x2dac63486ff0af6)) (q (w 0x21b446b88bf04be 0x1142be8421139e 0x204a4f5c4d3032a 0x73c447825b0122) (w 0x215c17582c50b7e 0x21b44f5861106d2 0x6544b584d3139e 0x1b8c1d288d70faa))) (q (q (w 0x16ec02285190d6a 0x8441968328939f 0x73c447870f004e 0x134c36582c515a2) (w 0x14e44f7833904d6 0x170c447432d808a 0xcb443689dd0aee 0x1ddc30882eb10ae)) (q (w 0x273c469826b00d2 0x235c3ea8195008a 0xcb64b584d3074a 0xb54447824f0cd1) (w 0x99436982af0b7e 0x1b1c30885db04c2 0x167c2d488cf0a32 0x20ec18983530c7e))))) (q (q (q (q (w 0x13643fa84d3117a 0x654178806911a6 0x109c2be43a5808a 0x176c19d8be50dda) (w 0x16a617881950c22 0x1a4334c5bf11a5 0x223c02282f10d97 0x135c1d2886d0b52)) (q (w 0x22f443e883b09aa 0x227c6138045032a 0x1b421d2c32d0faa 0xcf4118886d11e2) (w 0x10cc46b86ef0cca 0xbe426a84d71316 0x15f417582fd0602 0x1a43bb89950a72))) (q (q (w 0x21f441d85bf11a6 0x227c0ca8045117a 0xe9442b832d0faa 0x17843148b908b53) (w 0x10842be46298b6a 0x1bfc12f83390c52 0xc141848369164e 0xc3436c819505d6)) (q (w 0x34dc5b146ff808a 0x11445f899509a6 0x172437b833911ae 0x1f542d4888f032a) (w 0x15f426a8b3292d7 0xd9417c8be5132a 0x22f443e883b12d6 0x25a448c830d0db2)))) (q (q (q (w 0x227c3ea81950a3a 0x1142d4888f065a 0x21b4478825686cb 0x1bba478c33d0462) (w 0x26542be84d5084e 0x25ae28e89691232 0x262c13088f1019d 0xda2478c0450a72)) (q (w 0x20ec33282f906ca 0x22f44b5830d0db2 0x11437f88f110fa 0x172437b88d7113e) (w 0xe9442b85a9111e 0xcb63ea8195065a 0x53e13282fd029d 0x53c196857711a5))) (q (q (w 0x65402285a9111e 0x114475432d8faa 0xbe41a285da86cb 0x1fd408b865517b6) (w 0x5ac06f80e31502 0x22fc0488a210a3e 0x204c54487b30d22 0x146441d887d117a)) (q (w 0xcb44568965008a 0x16fc3bc43a58faa 0x1fd22d4c3a5111e 0x37c2b8811514a6) (w 0x214045865d0caa 0x215c46b851f11e2 0xbc418082f906b6 0x1ecc0a788bf05d6)))))))) (q (q (q (q (q (q (w 0x21f445e88131512 0x259402285191076 0x16a419688ad0faa 0x25941d2888f0d96) (w 0x1d9c3d9432d808a 0xe9619688bf04d2 0x22f441d876715ed 0xe941968045117e)) (q (w 0xe964b280450a32 0x4d40ae85170665 0x145e2e189130332 0x197432581150ca9) (w 0x244c45645a985de 0x192e1d28965008a 0xca401383970049 0x235a012c5c3027a))) (q (q (w 0x108449786c1053a 0x16a442b864b004a 0x22fc28b87f5068e 0x147433688ad065a) (w 0x1ddc159833905d6 0x223c045808500d2 0x21f428c851f0122 0x20ec1d2896504d6)) (q (w 0x57a012c045117a 0x197467885710cf6 0x170c46789ff03e2 0xacc012886d067a) (w 0x22c04280690eee 0x146428f8091111e 0x20ec4b2826b10fa 0x1442012c045117a)))) (q (q (q (w 0x27fc56c81f105a2 0x21b448588bd119e 0xcf42e1804512ca 0xacc28d897b10da) (w 0x24444780690eee 0x9ac43e85190a3e 0x11445e883b12ca 0x15c405983fc853b)) (q (w 0x171425080ca8653 0x37407388570172 0x22b402281210ae2 0x227c19683a512ca) (w 0x17442c4818c868f 0x7e426c811b04ae 0x233c0dd834903e2 0x147438a88ad0b86))) (q (q (w 0xacc29c898b13de 0x24444780690eee 0x9ac43e85190a3e 0x22f441d83a512ca) (w 0xa7418986d5008a 0x1bbc26a899480d3 0x21f411c8aa70866 0x14e44f78777117a)) (q (w 0x22b4135830d07d6 0x1a402283a512ca 0x22c0428663113e 0x223c01283470d32) (w 0x146428f85c90122 0x22f44b2826b10fa 0xca2012c83b008a 0x1a628e87150242))))) (q (q (q (q (w 0x23fa012c0250cd1 0x147c12f88bf0ed2 0x22f441d851910fa 0x19b4048816b0226) (w 0x223c2be8421065a 0x22b40b684d3004a 0x2594022851d12d2 0xd14036429d874a)) (q (w 0x13845f2867301a2 0x31dc33086550dde 0x103c1cf801f0846 0x2bc13080911456) (w 0x244c267406d822e 0x46c44f806d076e 0x5ac089829d0fea 0x223c0488a210a3e))) (q (q (w 0x1a143368709004a 0x21f441d851d0a32 0x25944568045117a 0x103a012c09b074a) (w 0x13341db84d3127a 0x914264406d89a2 0x15434383b70e3e 0x1b6036811302d6)) (q (w 0x22f443e883b03e9 0x943d98965008a 0xfa42d240259026 0x3462cc863e8137) (w 0x3942b8831705ad 0x15c2122c5190d8e 0x11439e429d808a 0xcb602285428653)))) (q (q (q (w 0x1c1c1a3c0450a71 0x13021d2cc070693 0x1142b885db062e 0x11430d85da87d3) (w 0x133c1db8ab48a2f 0x147623984f508b2 0x11742f945438226 0x1d2c32a86e9050a)) (q (w 0x172c2d38b230e92 0x13c00d823703ee 0x313c12e870f0742 0x14e448f85190d6a) (w 0x1d8c1f2851b1412 0x178c5cf42858a4e 0x167c13585d088bb 0xc34300875315ca))) (q (q (w 0x158c32484970c6e 0x1f343e285bf0fa6 0x17143e784990fae 0x1d4c60d451b8f8a) (w 0x1f5c324859f061a 0x1ee40c087948ae3 0xd9c0b885230896 0x9ac28c86e31516)) (q (w 0x192424887cd0ae2 0x100c04084990fae 0x1f3c3e68deb0a36 0x14643e68b9e8a33) (w 0x146624c8491092e 0x170428c85bb0fa5 0xd4c20483668a33 0x1c2c31f86e30672)))))) (q (q (q (q (q (w 0x20c381840f0b3e 0x33ca1b3c26b085e 0x1a1c21484db0db2 0x46c5fd80550976) (w 0x1edc3dc814b0122 0xeec1b3879515de 0x19243e587c30f76 0x52c048874086cf)) (q (w 0x1f2c3e187bb0f72 0x8ac5f5826b0c92 0x29641b387c700ce 0x1f4c3e887d7130e) (w 0x29dc28d85190b7a 0x19e24c84970f9a 0x18243008a7d0c79 0x119420a422b89ee))) (q (q (w 0xd9e24b84990fba 0x2a043e98aa50f29 0x18fc3db859f0b66 0x1d4c5498339067e) (w 0x146c3e88a77061a 0x139428c80670f82 0x1f341b38113092e 0x10262de87d286cf)) (q (w 0x12643eb83670c92 0x195c041879486cf 0x10a63e684210896 0x148c0b88d290f71) (w 0x124410d826b0852 0x1f1c1dd80670f82 0x14643e8851b06ce 0x102424b87cd130e)))) (q (q (q (w 0x1e54577830280cf 0x1804512875d1a2a 0x22cc31b875317ae 0x29dc24b8987061a) (w 0x1464295851b0f9a 0x1f5c3e985630c92 0xc0e03387cf0932 0xce42918ba912a9)) (q (w 0x296460a85210dde 0x180c56a8387130e 0x18dc39882b50c02 0x1f0c3dd88971166) (w 0x29dc1ef84970f96 0x158c324851b0f9a 0x149c24c87d70fa6 0x19c3e78303004a))) (q (q (w 0x16321b3c5190fa2 0x1bbc33285a3042e 0x180c3a18ad5070e 0x14e439882b51586) (w 0x1f0444b88b30c6e 0xc0c012852706ce 0x1eec3e986490ac6 0x29dc1ef87cb0f86)) (q (w 0x146c28c87d10f9a 0x12643eb80670f9e 0xd9e4c38bbc8607 0xb8c5eb43878f9a) (w 0x9f417585ff0912 0x11419c86cd09ee 0x16cc523863f0c02 0x125c3e08387130e))))) (q (q (q (q (w 0x146429587d114ee 0xc0c24c87d700ce 0x122453343878f9a 0x13dc5eb82eb1542) (w 0xd9c5238601008a 0x14ac53b8497130e 0x12643eb80670a32 0x19e1c387cd0606)) (q (w 0xc0e19c835b1705 0x632186c0450619 0x26a21c3c40d0a2a 0x1f22204c4d509ae) (w 0x106c012440d9b46 0x10a603387c88837 0x201a225cc871829 0x2d3a248c8150d82))) (q (q (w 0x13a422444bb96a6 0x39403344498b7e 0x326c6318da689b7 0x14662ff80248a2b) (w 0xc7e1a08283063d 0x139604083b109c9 0x2b5a28dc9630049 0xe0454a45218102)) (q (w 0x14e655d80248703 0x21ac49f8aa3019d 0x202c0cf40cf808a 0x2444ba4571987a) (w 0x11437e45a5808a 0x1e640be87948b53 0x6440c087b88b97 0x9544f941818b96)))) (q (q (q (w 0x172e02289fb0512 0x92232c4650049 0x17f401245db8bf2 0x17f62f186168bf3) (w 0x14a22ffc9510049 0x17d401245298bc6 0xda602283688beb 0xa9a1b1c04506c5)) (q (w 0x178c23642a78bc6 0x5a6022816888db 0x920b6c04502d9 0x114310460d8c1a) (w 0x188602286248c2f 0x187a30ec0450c39 0x118c012461f808a 0x11ae235802488c7))) (w 0x92234c4690049 0x1142e945f78bee 0x174602285d08ba7 0x14fc29f0049)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083932020767),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,29233222134318968870970959371553380270423580786698),(16,74961887142624318423302241),(17,515043509127709532471063355532),(18,1982578),(19,136903090692231),(21,131951059927055),(27,5534662808035803062311),(29,1396182411850997810),(32,1121499123834839191),(34,129),(36,1094500068474699926),(42,24181431311140196295327758),(44,37887460552264118936831550390198853646),(49,1094478076094898315),(51,15100739608),(52,4722776351119813894163),(53,1035928528602734689),(54,4442367676705420938909741954097166),(59,923340190273118349),(60,544755279439118145865691332752),(64,133605495619790),(75,38687840102695747849551898),(77,269902968788146322503121567778),(78,508936997013020697),(83,1080943083996512288),(86,129207717560539),(92,1089990970483851399),(93,8117414157133615882380),(97,133603213631566),(101,74962256289190918019350625),(102,10470162465),(103,1080966175620202544),(104,990905181343809707),(106,8117409665079062012051),(117,109412029908202684592807978),(118,4746638510286148389512016805707790),(126,1089973926376087722),(127,4464634536726974890016),(129,8117553796211801292946),(133,2914918868503589281814),(135,98416425255046),(136,6789108968389117878408),(148,122407096840672632358789126),(149,554660008236426882932139982984),(157,8966171587495073554639),(158,1053962721878794387),(159,544759510679549847462585991314),(160,1026944424327389391),(164,132505916514461),(165,10470228001),(166,9187519005578155712681),(167,70371495903257),(168,1288047087694594070),(170,1288047087694561294),(175,576519580135342106),(179,133605764063436),(180,193520556703776),(181,1288047087694594062),(182,193520556802080),(183,576477796478664718),(185,1080949682677350433),(192,10201727009),(193,1585329197751197713),(197,123155772473377),(198,1558296054712582170),(201,123155504037921),(207,1026944424863801489),(208,11806492700365767827485),(210,80273610948643),(214,1630431714076123171),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,911232676960712175905661231149),(221,14905419600110310195234),(222,1414190210337841178),(223,93700606493217119598936114),(230,503637843795665278203456558679590902759458),(239,10847144912192706764806),(241,1121523315976364201),(244,8966135548799832473746),(245,126455112851590),(250,38689315873739144752783377),(255,747786514375157185347024453646),(259,136355549880497),(260,1558296054712647754),(261,1094477526070321287),(262,70427603630808318149271692),(263,916146359274931756155043266610),(268,1094477526070411414),(272,10994736881380184383498),(276,72544035498877165318561834),(277,8117409649133995630648),(281,1639370192847331371),(285,16711942177),(287,432),(290,316931088352774505984667410457),(292,596749970051835241733584781457),(294,916146356987535491015058538524),(310,111230030769542853118722102),(312,1441218403963764753),(319,1115127104275570395223909618900013957127421958),(322,174243681727007498558889462503939061891106),(323,133605830647955),(327,11289668611578937106450),(328,11289920813158069854226),(329,282270278373146871828672757766),(331,55315034689386229911437448),(332,508937546768842766),(333,133606837543093),(334,17594266632214),(335,102816619585650),(338,837769598330101906),(339,819754100241612915),(340,73148498426729669506531496),(347,1080967826968477808),(352,508963939007725600),(354,1121499123901980838),(366,4722776342873476685838),(367,131955220398129),(368,115462613950599),(370,824256598410469415),(385,111230177960651538565668921),(389,136901480038553),(390,413),(392,8707917172661289828401),(399,11585073224685896048666),(401,453131391273589698683474231310),(404,32989308600346),(405,579423645832091459789945266202),(406,32438948806682),(419,424),(420,335),(430,15033663521),(432,14698586266),(433,175925887434800),(434,3758358545),(435,74962330125731553877795016),(436,175925618933792),(442,1035943376841785478),(444,1121499123834757255),(445,1646745),(447,15100772385),(448,1058470171944525996),(451,7018540696129529389610611375349786),(453,1468216364308684806),(454,1765467133854670854),(458,15369764897),(462,4722776328030002585614),(466,481935193277063238),(471,435805674616520401644369838214),(474,1896081971362013287),(480,2211005499581924213504224828604426),(481,12175328513094859710474),(482,4549806655356813774617112663118893514687528970),(489,1058466323049865370),(492,995415378242396298),(494,1277985),(496,174243681686432774924282416076835116040206),(500,2176968032515577339926),(501,15200626076826045120544),(502,7564079388915934544008),(503,43432857034774),(504,508960089508872224),(510,1558295504352788506),(516,117269494288334069109948482),(517,3758489632),(518,123155503128600),(519,1504246261309063182),(520,1504246261309030414),(521,1504245711217672206),(522,1026941125658214554),(523,9150404786064890003486),(524,8966171582544116768918),(525,124259512238194),(526,133605831172277),(532,10201333784),(540,123159127375905),(541,17594266599438),(543,73148498570856949995421830),(544,136354475212833),(545,12765561280206010277919),(547,132505178316830),(548,132506252435616),(549,74962330121231250302116012),(551,1121528813669064864),(552,455617247535904041732648722458),(555,96722330548270654896406560),(558,74962071812766076648358003),(561,14295916658),(562,14698569842),(564,14161174642),(565,120410684416114),(566,981901281160478835),(569,120410617389210),(573,1103514964244193426),(574,38687692479194765440761870),(578,1053962164874338334),(581,66528037625912),(584,1117015858259165214),(593,136904500322508),(594,1090000317742588057),(595,136904500150425),(596,136905372303390),(599,1094495670428213395),(603,8966144560946687983763),(604,16926990841650492131688462),(605,132506453811360),(606,436899745416740896),(607,1585329197751205905),(608,576491542320398358),(609,1080992565912018987),(610,8412728728487885799577),(621,1013393482733314071),(622,125908712800370),(624,123314123386407213708361757),(626,8966167083895446282446),(630,74962293209714411527602344),(631,1026942225773822109),(635,70376865300536),(636,594281949430158698650845552785),(638,125359426871453),(643,544988887332937757),(644,1117025764669923533),(645,123157516566561),(646,131951059927073),(647,128657893703713),(648,282280554095039643588122443799),(650,7342772080645354432000200985559082),(651,544999883388977184),(652,124258908258418),(653,136903291977842),(654,61484137579594074254026127533993844763),(655,8782600301256811027694468970307598),(656,1121529913717506254),(660,15705333875),(661,15705358563),(662,16242229475),(663,1008926727148355617),(668,1035941174060408946),(673,7505387888134042091692389652979739),(676,203417369329699),(685,120409074057373),(692,126450683093025),(694,657601420891791393),(695,13282160193960348811304),(696,1026944420367441950),(697,13282196226605859799080),(699,62128917176352),(702,70375254392864),(703,9187559539074045223080),(704,1117020816129196200),(705,133055537864839),(707,4722636729085937795097),(711,136905506963666),(716,130305953980587),(717,126456388051091),(718,1117025764669874381),(720,8966135553747634798738),(722,43432857034778),(723,1639371844329504812),(724,62129386946608),(728,134156191015117),(732,73450582456298424442765458),(741,4243016879569526505487),(742,544997683828817952),(743,4722884455657577693222),(744,1657386792527921200),(745,1657386792527724592),(748,576524531696156754),(749,134155586912370),(750,4026990624),(754,576517380843585550),(757,109412029908191688335450154),(762,134705409843314),(763,134704335839346),(764,134154512908402),(765,175929444237344),(766,1117027411990839411),(767,842271545871089778),(772,120954399686688),(773,1675405039931916340),(774,16712114290),(775,123159932780577),(776,53330005327897),(778,1121528264315601077),(779,206716307144760),(782,206716307144808),(783,1693419988130267192),(784,206716307046456),(785,12684034080),(788,75264524538506283131994285),(789,8965964399369407094918),(790,827016490425324027076103684110),(794,1585329197751590944),(795,66528239034471),(801,29231460130434678420066483311014796621824894640134),(802,10551785325185745502233),(803,827014676003959742973000204302),(806,175925887369248),(807,126457663119507),(808,4169432579003828797472),(809,2271899778879121177442568313651206),(810,14351864145614343323654),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442301262406305528384630046738),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,123157516910649),(821,1035928531555762310),(822,3514655),(823,3547451),(824,1053963273782313099),(826,62126165319697),(827,14499591230488700059682),(828,14462490561363849658374),(830,3449113),(831,3547417),(832,86446239720617418101612558),(833,96723215973969597569564704),(835,3383583),(836,7583760416),(839,1117015865104793657),(840,3547423),(841,14647165183078376472610),(842,14794739135668052885538),(843,576493741612089370),(844,14942159955973921456143),(845,12064621012759039246370),(846,990912328437547147),(847,50180425894264476946820392258879422498),(849,1053945129424076947),(850,11031603344631304355874),(853,4722614207239510237198),(854,175925887434784),(855,9150666047622251733024),(856,576514084792041504),(857,120960977428627),(858,3547439),(859,8855419053355559501905),(862,8892344039765488893968),(863,428),(864,66526963695648),(865,1053944579600334891),(866,1067481769178652810),(867,3547447),(868,86446461225628508497600544),(870,576519580202524722),(871,129359785335496606721720335),(872,166033839439910),(873,247606446115881701997610811420),(875,80273610948675),(877,255045873673483131460744527882),(881,3547457),(882,9003020034147788226716),(883,1085492869623087313),(885,3318091),(886,14942313105852063088706),(887,15052993570294320398402),(888,80273610948709),(892,62871558931738411075223692),(893,1035908187906162790),(896,277330306866150144393750085666),(898,576524531696025650),(899,3481935),(900,3514703),(902,1085492869622636697),(903,70371965747238),(904,576517380843634702),(906,3514715),(908,247616118703174372530829410332),(910,1080944184179867760),(914,4169450602750603288608),(915,16616688715104353277841031299877453839),(917,4722803382066446860314),(918,127248408177052279909048358),(919,91282754872004460325158926),(920,3449191),(921,1094477526070509718),(922,936862535235256395),(927,4169450602749730717728),(929,3481963),(930,72845344589573134576918664),(931,66496823744058005826723980),(934,123616354679162591376637986),(936,1053922586415644778),(938,13825605647),(939,53330273763357),(940,544997684231667760),(941,66528037232672),(943,932356187030601870),(944,16107610289),(945,576519582752784426),(946,4169319975818065346591),(947,125359426314385),(948,544756488992145071750031548561),(949,931042139757982528365619109949),(953,2213825479221526577166),(955,7583793184),(957,100063678767134),(958,59822521210098784730594229708680224808),(959,4722884429816101527578),(960,11806492700365767835677),(961,1008927827197239452),(962,12765556771658043711519),(963,2596448045215476163395107301113888),(964,7637699726526800527495),(965,1771076599854733148174),(966,1612345298226266150),(967,8929278100439849910302),(968,576522881690361873),(969,2454431560583041301546289728946210),(974,1053945679448522924),(981,10551893424771143295001),(990,136905573081145),(1021,1053945129088532618),(1029,123709890822174),(1036,819735405792378934),(1038,837749804301860922),(1039,128657021952147),(1041,927821796849270862),(1043,1080977166776803358),(1045,11437499272096421175334),(1046,8412701702492075384986),(1048,1441214006856777753),(1050,15101296844),(1052,1441218404903288849),(1054,1117014218320576540),(1056,29922832695026112912244742),(1091,8264843959346414444571),(1099,3440768),(1113,70376865202232),(1124,86446239810705903323439126),(1132,1974499),(1133,856711332602670283501880361034),(1134,12322934001327489499206),(1135,196819561537571),(1136,125358554357963),(1137,1035911480870232087),(1138,2629919),(1139,8043618171432042995739),(1140,9150621011627119288416),(1142,10551947470165694996502),(1143,1080990366620844071),(1145,287),(1146,3449209),(1147,3088705),(1148,15436898511),(1149,8264979067335235330075),(1150,936862535503716487),(1151,15302492313),(1152,3383599),(1153,123709756686490),(1154,193520556703775),(1155,1693419988130340967),(1156,12683968544),(1157,4722776342873476685846),(1158,14765433011),(1159,1288072926284996630),(1160,12987624843750588809246),(1162,104576031409769848825667615),(1163,38690090808164962095530022),(1164,106390194929469433955590176),(1165,1080943081916342302),(1166,1116994972370288697),(1167,3481959),(1168,10551803340134145040398),(1169,8966153550553756647558),(1170,120410080764061),(1171,289708194589033360018655952924),(1172,133605428519114),(1173,1771076599854733115406),(1174,38689205256323997699883022),(1175,1026937277300465809),(1176,6510313504),(1177,1360143716006101034),(1178,8523422703179470684310),(1179,175929444204576),(1180,8855419025868775497821),(1181,1360118426768850985),(1183,1080949679992578107),(1184,108205613165563492789141574),(1185,10551947470165694996494),(1186,1094498968963309715),(1187,120410080518298),(1188,1360145915297792014),(1189,11142887365091176726542),(1190,15033565217),(1191,297137347494756763937762803746),(1193,1396182408629731366),(1195,136904500289693),(1196,50180425894265383714990096123265630242),(1197,10551974489564368805902),(1198,126450682945551),(1199,2629947),(1200,130872972157224901929074702),(1203,102816283861146),(1204,3514721),(1205,1010197761372883686390122430496),(1206,68916483177718935928864908),(1207,11693206324639258850398830625206598190873434079250),(1208,68916925971635947659427976),(1209,3449143),(1211,981897980947316763),(1212,1090000316333138090),(1213,3416379),(1214,113648177664763679797084214),(1215,123314603015258981840576578),(1216,4026925088),(1217,1008886590141939808),(1218,38689205256349839109177376),(1219,125359426871496),(1220,120410416455834),(1221,3481903),(1222,133605830910099),(1223,32438814507037),(1224,66524144861216),(1225,3383607),(1227,1445686270402904086),(1228,1035951071812124711),(1229,1080987069696835665),(1230,1876188),(1231,8154397743114857177230),(1232,2547999),(1233,981886983751221391),(1234,7674696810111240904840),(1235,125359158419656),(1236,14315123807345938333762),(1237,1876156),(1238,8265132240304329556001),(1239,132502694854686),(1240,9150638968851158327395),(1241,136351656124446),(1242,136905506963634),(1243,4722636725238116909070),(1244,3383631),(1245,2892111),(1246,8855279414832968810608),(1247,97315369451552),(1248,8855270421928506237040),(1249,8264934056631018258465),(1250,1116994974383554617),(1251,1080964526017429616),(1252,1094477526070542490),(1253,1117024661197946937),(1254,1035930179346415677),(1256,416),(1257,371),(1258,120960037912749),(1259,1053905541636317214),(1260,931005871429500872170928537630),(1261,8634112177563386011744),(1263,8634058074443668545626),(1264,66196252509633430609363084),(1265,8265123215508995563547),(1266,12322933991431280402446),(1267,1035930179346415643),(1268,72543814246017075916390432),(1270,842274297670213779),(1271,3481969),(1272,8855419042361449373723),(1274,1080943083996545056),(1275,3449203),(1276,1035947773277192231),(1277,4722884429266077171738),(1278,9150666047629634240544),(1280,1085497268139327537),(1281,2028436574840827119644608366379039),(1282,264949393987766173110248816646),(1283,13872528070710057934904),(1284,3416435),(1285,1121529913046163639),(1286,1360145915297710094),(1287,1117021357562339383),(1288,4722636725238385344526),(1289,792375319070627035314632597536),(1290,136349642858551),(1291,72543149883977557050908698),(1292,136905506914477),(1293,123709018054809),(1294,911196409776455571236798726174),(1295,1612345298024710199),(1297,792356587177355434948380983328),(1299,56826413324833400894414988),(1300,4169401053257889218574),(1301,1504245711217672223),(1302,123159127523343),(1303,134156727894235),(1304,15839494261),(1305,74962256289203563610619936),(1306,134156593750236),(1307,927843788289327131),(1308,1080966175620202523),(1309,131955220676623),(1310,1026941125658230984),(1311,136355885498548),(1312,15033630753),(1313,13651581469692323971154),(1316,8264843959344266731547),(1317,15839494325),(1318,11585073225236054728730),(1319,13355929156955451023419),(1320,3416427),(1321,1121521666641600657),(1322,1747458235386396716),(1324,123708816973997),(1325,8855274878243026100282),(1326,1117025764669620397),(1327,16107307057),(1328,136349642858526),(1329,1116993324847669278),(1330,133605361270938),(1331,8966153550553824026774),(1332,316949224343213723158590046230),(1333,14094229639),(1334,1026942225169875094),(1335,15302631633),(1338,133605831188693),(1339,15302664396),(1340,851282596235452572),(1341,115462613680263),(1342,103916399427617),(1343,12322934001327489499150),(1344,125359426347153),(1347,1094503366204514451),(1349,15839494205),(1350,123709890822172),(1351,981886983817388059),(1352,927827290380279867),(1353,576519580202524698),(1354,129207314784410),(1355,8043618185727237677083),(1356,134155519877308),(1357,14094508182),(1358,15975961310915394265102),(1359,120410617782426),(1360,1094498968359362743),(1361,131951865233441),(1362,13577380161132188786705),(1363,1657395039200706640),(1364,15101026477),(1365,23879015370781403396653070),(1366,16376365229),(1367,8634067138824709456076),(1368,1292603468309823520),(1369,576510784042254365),(1370,7505387856700126030729720984199195),(1371,127007687565462),(1372,38689205310399632243949594),(1374,960732748074450556284108587042),(1376,13577312604388730871887),(1377,1612345298024603689),(1378,12987052816778052313120),(1379,1040432130579177622),(1380,55616491349509745386070151),(1381,123155772538913),(1382,8634112156672665083962),(1383,8634112154473641828406),(1384,1657386792527863887),(1385,1035929081647349928),(1386,13208413754460270772294),(1387,136905507045596),(1388,11585037213481465954335),(1389,1058469622188753101),(1390,9187577558973266985127),(1391,11142315362309506523184),(1392,15053083657681976754216),(1393,133606502310101),(1395,9150675047680855924891),(1396,1099010266179010764),(1397,14905446625006609326090),(1398,1085491220019650705),(1399,123708816728209),(1400,123616539322239865447612450),(1401,1026944424931451033),(1402,544997684231471136),(1404,8634067131126651510962),(1408,127007687368839),(1410,134155184070813),(1411,1666466560019808338),(1415,75264487762133718606119112),(1416,9187541523578440220872),(1418,1117025764334338260),(1419,544757697290793403921059741836),(1420,14094033031),(1421,901329760518984575619112189995),(1423,931039717589282765553613455432),(1424,125359158263965),(1425,33853944681719847509622818),(1426,136355684122844),(1428,16309305557),(1429,1085497268138287153),(1432,828762946549137542),(1434,1378133375638200343),(1436,1630361895557636173),(1437,13318999609771288756258),(1440,8929066404872709161106),(1441,1062970470889316507),(1448,120960977158219),(1449,15302664413),(1450,1094477526137757862),(1453,13651113095329265180691),(1454,134156593627341),(1455,8929061901822569136274),(1457,16711975116),(1459,136904768413877),(1460,129207381745837),(1461,136903963140277),(1462,1058470171944526011),(1464,1090000867967975594),(1465,1090000317138444475),(1467,131948912320545),(1468,102816619479187),(1470,129207381631133),(1472,8892393620597372199057),(1475,130306826453197),(1476,136905506980059),(1477,98967590600734),(1478,1085495068377850032),(1480,134156593365165),(1485,61479228978961233119319965065135325250),(1486,8412701696994047139994),(1488,9150648031032437604531),(1492,15089945614031377539106),(1493,13208413748962376736809),(1494,52174511276858908223245567086349860904),(1495,133606300934298),(1496,1338782651207984607975840436797446),(1498,13355924648406880313355),(1499,133055538421906),(1500,120960038035644),(1501,127007485812883),(1502,1117025764669882573),(1504,74962330121231250302075052),(1506,53330340937759),(1508,134156258148561),(1514,57128644878783260614418486),(1515,136351656902713),(1517,1747451634491203618),(1518,122407096840658888262115334),(1519,1026944424931295389),(1520,436899195593818141),(1521,11806492700365566509081),(1522,1819509228529131554),(1523,102816485294234),(1524,819754099772031030),(1525,120409073991837),(1530,7637771781922016583734),(1531,601707171482019217629267410998),(1532,101167351849095),(1534,136904230830104),(1538,1117025764334076084),(1543,8634062630277010899082),(1544,136905507045564),(1547,12987016787981905813536),(1548,13577348635934797389872),(1549,1657391190910009447),(1550,1085466478122246174),(1551,136905036882101),(1555,6510313497),(1558,1085492868750647441),(1559,990912328639144093),(1560,1630362445917470779),(1565,101167352037529),(1567,132506252353551),(1568,8855364996965891448886),(1569,125359426871515),(1570,113261911916559),(1575,13208386729564038815782),(1579,8486511142352177471567),(1585,13355924648408021327914),(1586,103366643605651),(1587,101167352135833),(1588,132505916629165),(1590,8412557571359201657000),(1591,1026919682631073959),(1595,123615100178952994481725446),(1596,1012654900665982928595003260938),(1598,101167352037511),(1599,131951059410974),(1600,1094477526137757831),(1601,68915671629080378624761991),(1602,18777373921608059924081185396179214370),(1604,120410617364555),(1605,69823878640316744065187990),(1606,15503015966),(1608,8412557571358463312011),(1609,4722776353871411855374),(1610,133605361016971),(1611,810742502202212376),(1613,927840490828922958),(1614,1035941176207327271),(1618,136905507012792),(1619,8265123242997524987979),(1622,1008905284121591904),(1626,8486186851288941322263),(1629,27505239328229385457360910),(1630,1035926881885814886),(1631,3948013091777675517969),(1632,1117019163639873575),(1633,411077715929231053555777610326019267510278),(1635,133605830910133),(1636,1094503914618151085),(1640,69520097640877802478682227),(1644,72543223797119520225738892),(1650,1441218407722090521),(1651,91284894117785883143143462),(1652,1040432681274515591),(1653,6863017558368784269427),(1655,1914089222441812010),(1656,117570471193471488694116358),(1658,1026944420635943057),(1659,117570471175457090184601610),(1661,112443752355270242096021554),(1663,1116992773615460380),(1664,136905506914492),(1667,767614100285683726121861111835),(1668,29922943411521552621125642),(1671,1089998668676251814),(1672,1414189110893436978),(1673,9187573048773751275677),(1674,133605830877365),(1675,1639371844329496620),(1676,1837530227933798444),(1677,1010270902122921203043815292947),(1678,1010267275345448851108805279782),(1679,487304290122605574901487157182466651111458),(1681,10551947481162623221791),(1682,247607957051781775102520213519),(1686,247606446115877198397983440924),(1688,122407096840658888262115343),(1691,132505916776636),(1692,8892357580804700209309),(1696,8892357563211104788625),(1698,1116992772810154000),(1700,8855419025868774957083),(1705,32342344752912628957028366),(1708,206716776947813),(1709,100616455241785),(1715,8117346603139205382289),(1720,1117021362931564587),(1721,133602945179801),(1722,2914887322415409610766),(1724,269901153960467280018316476444),(1728,1117005969499996217),(1730,129757070459037),(1731,1080962878159519856),(1734,104576031436796394391986205),(1736,7018293135022669957784852675117087),(1737,13208386729564038815799),(1741,1080992565912535083),(1742,113262180384783),(1751,8486448143090188738710),(1752,127007687237782),(1753,1117015866649149592),(1759,9150593983438795243670),(1769,133605360787591),(1775,8486484144393913065499),(1777,842273747645841542),(1779,1837511533753065478),(1781,1094503917369958619),(1782,11584825526706189361181),(1785,119857236893723),(1788,544997684231274521),(1790,554660008236408864685138469000),(1794,8929174493463661822102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2562095 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92151c2a30049 0x1142ea42a18542 0x11f6022847c8bab 0x14b2312ca650049) (w 0x178c51f452d8bc6 0x192e0228a068c93 0x261232bcaa10049 0x1142604669808a)) (q (w 0x19ce56b80248983 0x9233dc7330049 0x11455c468595c6 0x1b562f18b148d97) (w 0x13da374cb290049 0x11458f44f7808a 0x1bf602288968def 0x9237fca750049))) (q (q (w 0x178c5b947039712 0x1cce2f18b248e17 0x2f8a39ec5e31779 0x12bc0124741808a) (w 0x1d760228a10895f 0x922d0c5a10049 0x178c5af441d883a 0x1e5650580248ef3)) (q (w 0x922bec0450af9 0x1142e747b397ee 0x176602285d88b9f 0x923dbc9b50049) (w 0x11435847c3945e 0x1f1e2f18a5c8d63 0x923eacc810049 0x304401247dd96aa)))) (q (q (q (w 0x204e2f18c048feb 0x2b9a41dc5e31781 0x329401248578bc6 0x7a60f4802490db) (w 0x1a5a43ecc950049 0x2ebc0124697808a 0x1260248024911f 0x324a44bccc70049)) (q (w 0x178c5b8489f808a 0x1b3602286cc915b 0x9245ecd010049 0x345401248bf9a26) (w 0x6de02281b6919f 0x92387c0450e1d 0x11420b48d39ae6 0x1b3e02286ce882f))) (q (q (w 0x1c4246bc0451ab1 0x1143954711808a 0x23ae02289b68e57 0x1dfa478c045122d) (w 0x1143c3477f808a 0xaa62f182a88f0f 0x923c8c0450f21 0x11445949139bd6)) (q (w 0x245e49180249167 0x92065c0450195 0x59c0124923928a 0x242e022890a82cf) (w 0x160a2cec5e30b39 0x178c70245838bc6 0x2e62f180b8927b 0x8221fc5e3087d))))) (q (q (q (q (w 0x12dc0124021808a 0xa1e1438024896f 0x922c3c0450b0d 0x1142f240818102) (w 0x1a0e02286828bcb 0x92494c9290049 0x3324012406380c6 0x1cb63968024928b)) (q (w 0x1422114c0450451 0x11448c45098bc6 0x147e022851e9233 0x343a4a8c5e312f1) (w 0x272401249558bc6 0x2586022896092c7 0x920ffc04503fd 0x1140d0458f8b1e))) (q (q (w 0x259602289fa8343 0x1aaa4b7c04512dd 0x1143c046ab808a 0x5602280148f03) (w 0x29a21cec0450739 0x1143b14975808a 0xa6e14d80248ec7 0x920b7c04502dd)) (q (w 0x178c5db40c38186 0x1146022845092f3 0x9210cc2190049 0x11450e462b8c56) (w 0x26562f18b40930b 0x129220cc4190049 0x178c3c744a58bc6 0x1c1602287048f1f)))) (q (q (q (w 0x11ea105c20b0049 0x178c07e447b8bc6 0x24b6022892c81fb 0x27d24daca190049) (w 0x11455949b7808a 0x273e0228aa49393 0x27620afc04502bd 0x11416e49d9808a)) (q (w 0x2776543802485bb 0x924c6c98d0049 0x11455849eb94ce 0x27d60228a2293e7) (w 0x53a4dfc045137d 0x1140fa414f808a 0x27ee0228a9283eb 0x29a195c0450655))) (q (q (w 0x1141f040a7808a 0x25ae022896a87c3 0x190a4ffc045154d 0x4ec0124643808a) (w 0x16e62dc80248277 0x92122c0450489 0x1140364a079ba6 0x1a6022806880db)) (q (w 0xa1204bc045012d 0x1141154285808a 0x8ae2f18366808b 0x921b3c5e30895) (w 0x1484012444b89ca 0x1396135825a804b 0x21aa290caf3033d 0x6644f045e3927e)))))) (q (q (q (q (q (w 0xcae1958892927f 0x26024f0c2f10bb9 0x149c6774a0b84be 0x22244458a11868e) (w 0x287635a823e9433 0x203440789d71861 0x344415c87049443 0x288e11f866f0506)) (q (w 0x1742512c563189d 0x15fa4a7c5d3129e 0x364c42141c38386 0x32122bfc86910ce) (w 0x134c4984a2f8866 0x6560ca840c947f 0x2172206c76d19f5 0xa240af4a458aee))) (q (q (w 0x2d4c51f884a948f 0x212c0c78a57909e 0x29763ef884f16a6 0x2be2532cbd70c11) (w 0x1c2c5b586b3054e 0x2152153c84f16c6 0x1ace19c85b30eee 0x26042108a0110a9)) (q (w 0x18e4313857d0eee 0x212c15383390d66 0xa9e4278b630932 0xa9c42484d91261) (w 0x1264425818914ba 0x6263ef84a10f7e 0x15dc359c5c5108d 0x1c2c2de88548e17)))) (q (q (q (w 0x28063ef818f0e17 0x126c033818714c9 0x29743ef8a011096 0x2152500c18910b2) (w 0x62442c8df90456 0x61c24b8a0110a2 0x213c53b849b00ce 0x23fc532422b8fbe)) (q (w 0xc0a533c859109e 0x18dc3bb87530c02 0x1cf442a8af5061a 0x8ac425818f14ce) (w 0x62442c8a0110a2 0x21220c4c7df14ba 0x1ddc4e488550b3a 0x2c8a115c843067e))) (q (q (w 0x53c50882f904c2 0x16f442885dd0eae 0x210c19f88170b92 0x1b0c0c7885307be) (w 0x262431a88468607 0x1b84424811312d2 0x9ac2fd8be1012e 0x12843df830310aa)) (q (w 0x1f7c19f818f0456 0xc0e0c486c31086 0x126c03381870455 0x1b0c181884b0932) (w 0x1172115c1890fbe 0xc0e1be83770932 0x21244b4811d0d9d 0xf3442a86351452))))) (q (q (q (q (w 0x22b42dd8847076e 0x18fc1ac823d12a2 0xcfc0c785ad1496 0x63c51f88430fbe) (w 0x213c11583031096 0x1772115c1890fbe 0x23fc4258bd7031e 0xcfc4278a7716c6)) (q (w 0x8ac0c488430fbe 0x8ae1bb8db28313 0x8f610883b71159 0x126442c84ff14c9) (w 0x213c540879f02f6 0x126c3df87fd0312 0xafe15f833082f7 0x4d40ad80bd01b6))) (q (q (w 0x30bc1a984770312 0x1efc0bf8a3f0312 0x57205ec17b1096 0x13cc5ce83f306a6) (w 0x4d442788ff093e 0x212a05ec0bd0312 0x28206dc17b030a 0x5845fa810d821a)) (q (w 0x211c3cf80750176 0x1cf442a86350306 0x24c421084d317aa 0x1afc4b480db0d82) (w 0x213c47f84a110b2 0x1ff40bd884b0312 0x2dac58b40db9092 0xd4c1be822b00ea)))) (q (q (q (w 0xeac58c80a08307 0x120440c83830766 0x2ec0b0813112f2 0x60c1a9884f02ba) (w 0xafa05dc18902f6 0x36fa0a9c35302a6 0x56c089829d01ba 0xd4c06a897902a6)) (q (w 0x1efc0bf80bd0176 0x19240c4817b1096 0x6241a9863d08fe 0x60c5b140bb89a6) (w 0x62442784d30176 0x1efc0bf893102f6 0x2c5a05dc17b1096 0x140c31f8b6b07fe))) (q (q (w 0x3561a98b630926 0x192416481c700f1 0x3541158a570c7a 0x62442783530176) (w 0x5ec42587bf02fe 0x1e63fe80bd01b6 0x134c0bd89311095 0x1ff40bd884b030a)) (q (w 0x18d435988508177 0xc3438f88550c6e 0x216430d817b1096 0x1bbc3a6864c817b) (w 0x212206ac433145e 0xc7409385e70a86 0x36e10b833d0652 0x109c0a9c5bf108d))))))) (q (q (q (q (q (q (w 0x214c06d86650dde 0x180c06a8855146a 0x187417d82ff0c02 0x211440b884d0c42) (w 0x1b6442c88430312 0x19bc37e89f70eea 0xf9c1a38743047e 0xc3438f89051262)) (q (w 0x5ec42587fd030a 0xcf4578840a81ab 0x181428b861b0dde 0x16ec56740db8c06) (w 0x1bdc23885410bb2 0x19dc33287370dde 0x1dd44228817109a 0x19320adc5c9061a))) (q (q (w 0x2f40ad833d04c2 0x36c27b82fb05fe 0x24c41f380d50746 0x1b6438f8185120a) (w 0x205c4268859061a 0x1ff40bd884b108a 0x1e605d80791086 0x152c36184050b21)) (q (w 0x21444298acf0ac2 0x21542de85bb0bc2 0x1d0c37e87310aee 0x212c2be8421068e) (w 0x1d9c28540bb82f6 0x5f43fe40bd909e 0x1efa05ec0bd0f7e 0x65c0c8884b0936)))) (q (q (q (w 0xc3a05ec0bd0f3e 0x5c429140d58586 0x60e13e85f882b7 0x216427f80bd0c11) (w 0x64624c849b17ae 0x18fa0cbc5bb10a9 0x265c34142bf87ee 0x9dc0c5837b142a)) (q (w 0x3742f0827d04be 0x29b41d883ab0836 0xb2c4d388d908ca 0x13a427a85b50392) (w 0xa1c26642c389e2 0x31a446c846503d2 0x17820f4c2c30596 0x90c58885791792))) (q (q (w 0x26d430687f509e2 0x7a62da81c903d2 0x17843e482f1137d 0x13c453784a702da) (w 0x134c27489a70af2 0xc3438f81c90b6a 0xb262298b808587 0x15e4164818b0585)) (q (w 0x13a42da81c9134e 0x116420a42c389ea 0xa243bf85f10226 0xb2c2b085790afe) (w 0x27dc39886010392 0x2ab42de85bb0dfa 0x31a42da863f0672 0xc42181c1e90586))))) (q (q (q (q (w 0xc3e144864d0d9a 0xc3c3d082691301 0x178461686e70316 0x16ec11f86e30606) (w 0x2ab419c82430c26 0xb0c31f814918d2 0xb0e0f485b50392 0x5c40c7844910c1)) (q (w 0xc0e3f089c50bba 0x1b346b8803b1189 0x19bc1818289063a 0xb2c2dd823f0d8e) (w 0x1f1c1ab83510672 0xee2de81e90586 0x7a60e383511025 0x13b2161c07d0e21))) (q (q (w 0x70412489a5007e 0x23fc56542498486 0x7240c58249089a 0x12ec1ab81710b6a) (w 0x2020c5c1710392 0x1f1c124c63f0b7e 0x62e01d818b0b6a 0xb22181c171089d)) (q (w 0x2c840a442c98af2 0xb262da81c90592 0x64c0a48503094d 0x62c0e4835d0592) (w 0x62e0e4818b0606 0x64e0e489570291 0x64e0c983570f8d 0x64c124c03b0491)))) (q (q (q (w 0x1dfa0c9c5b506ae 0x1df467d42c9867e 0x1a54332876d0e76 0xf82181c2ed05de) (w 0x16fc42e8c6304a2 0x177419c863f09a6 0x21a442f83030816 0x1724431885b1036)) (q (w 0x1cc40c585b5045a 0xd1c3a186fd13ee 0x99468f430f8076 0x7643c681d90663) (w 0x1cc411685c90816 0xb343c643ff8dfa 0x6ac14083ff0606 0xd4431d86010bde))) (q (q (w 0x16d411685c9061e 0x1bf44fb87310316 0xc3e2df888a859b 0x84438786270621) (w 0x18ec30981d901fa 0xb342938acd06a2 0x16ec30c85b50596 0x7a44e2862281fb)) (q (w 0x17820f4c5b50f8e 0xd943d68c2d0c4e 0x18ec30981c9137e 0x2222166c3510b6a) (w 0x12843e743118b7e 0x219c16682f107ff 0x62c16581e901fa 0x377c16487ee81fb)))))) (q (q (q (q (q (w 0x16ec4ef830283d3 0xbcc08e81a9112a 0xcfc3c08a4d063a 0xa240c5822d0b92) (w 0x1cc411f866f0dc6 0x3f40f486fd13ee 0x1fc2166c03b0326 0x16ec126431d8a4e)) (q (w 0x9362da863b0c02 0x16ec179831d0605 0x1fac12683390bba 0x27dc0f482cd0fb6) (w 0x3f414486fd0e62 0x64c0c5822d0b92 0x1a3c22b40fd8076 0x93617985dc83d3))) (q (q (w 0x2282166c8871125 0x16f407e411d823a 0x187c47b86ac81fb 0x4743fb431d85e6) (w 0x101651f89b4823b 0xb34202824d0239 0x3f40c9818b0076 0x27ec50785dc823b)) (q (w 0x93608e818b0b76 0x16ec49889fb1151 0x47412689b509a6 0x2e3208ec0fd0316) (w 0x1bfc2c085051416 0x27142ee424d8f06 0x16f446c824d18d2 0x62c01d81c10596)))) (q (q (q (w 0xee08e80fd0326 0x1fd41a8840510c1 0x62c2da811d0076 0x16fc225403b81fa) (w 0x1a140e486e70bc2 0x47607e803b0b6a 0x47412f818b1301 0x13b41d885e0823b)) (q (w 0x47431f82430dce 0x16d434281c90382 0xee07e803b0932 0x16d401d83390491) (w 0x46c2d2403b81fa 0xb743fe40fd82ee 0x2a208dc8431092 0x290208ec27700e6))) (q (q (w 0x172c0b7418b893e 0x92627f8a408327 0x29dc3e681870fd9 0x61e1248acb09f6) (w 0x61c25581771519 0x61e0c384ab1016 0x19740e8826704b5 0xd72124c16319ee)) (q (w 0x240c2974187830e 0x1b7c4f785d0849b 0x25f2133c5fb04d6 0x21542e088ff17ae) (w 0x23d442784f10b76 0x2f4269816d0e42 0xa1c0608048859b 0x3fa143c5a10836))))) (q (q (q (q (w 0x29dc42c884b17ae 0x180405e88ff16c6 0x2a7c295884f0f86 0x101623284cd09a6) (w 0x21543cf8d410145 0x28e427842b085a 0x139c5c38b43153d 0x112e20d846514ee)) (q (w 0x16fc34583b510a9 0x18fc2c98aaf02a2 0x12c41d8855f10a2 0x2f42c788590456) (w 0x112c37480dd0c02 0xc9c08987c31252 0x3cc01887fd0836 0xa1c26681390f66))) (q (q (w 0xc6232848f109e 0x213c2328a9f16c5 0x1a4406e81508763 0x5b4278872914da) (w 0x2f43fe844b1096 0x134c427828708ca 0x157c1668404876b 0x1244478a6b0066)) (q (w 0xec4274884b109e 0x21f42dc403388ca 0x106c15180331032 0xed2019c84f050e) (w 0x19a2019c0330226 0x211c42583f30146 0x1ba422588e10706 0x281c1c983970052)))) (q (q (q (w 0xedc09c83850f66 0xcc49484cd0062 0x2f420d841d050e 0x65a014c465109e) (w 0x244c42586690856 0xe141cc88470a56 0x213c05e848f14f6 0x24a41db802908ca)) (q (w 0x2f414e87fc8063 0x1334089803101ba 0x155c1cd403188ca 0xea423f8383078e) (w 0x2fc062848f0bf2 0x133403280311032 0xa4232884f1252 0xc630081828053))) (q (q (w 0x212c26980bd1261 0xa642780291886 0x212a019c84f16c5 0x28e05e817b0e16) (w 0x8d41d180db124d 0x339445984f703ee 0x23fc3df8bd70d06 0xcc26b86d910b2)) (q (w 0x2124498830d0afa 0x2f44228817109a 0x212c0c48145109e 0xe8c38c40db82f6) (w 0x21345eb864b1166 0x23d40c48145108a 0x24c42be83e70dfa 0x216405e817b1096)))))))) (q (q (q (q (q (q (q (w 0x36c259884f11fe 0xacc36940338066 0x17ec160823903f2 0x1b8c2158ad1126e) (w 0x18d439189ef0e52 0x60e0518ace81b7 0x14940c18b7d0701 0x1c6423a84710bda)) (q (w 0xf7c0a28845109a 0x12cc01981890a06 0x2f40bd884b1262 0x21520c1c6fd13ee) (w 0x60c219842702a6 0x5ec42580bd0afa 0x6240cc80788307 0x1e6019817b0456))) (q (q (w 0x1e7c21b873d10a9 0x212c05e857d00f2 0xcc0c4850302f6 0x27dc25a8b9a8457) (w 0x1bf43b1843509aa 0x2134567857d1262 0xa8e42980bd108a 0x20c0b489bb0c8d)) (q (w 0xa8c2e28847085a 0x65a151c0bd0d86 0x19343708969097e 0x16b431f833904d2) (w 0xf7c1518503017a 0x9e405d41978c32 0x16cc31f835517d2 0x2f421588550292)))) (q (q (q (w 0x624281817b1096 0x2b3c3b140bb8066 0xf2442986c30146 0x2842051c033076e) (w 0x167c2d688530d86 0x28c2e2840110a2 0x1d421080bb108e 0x212411581970f3e)) (q (w 0xcc0c485030306 0x2f42be817b1096 0x36a051c17b1096 0xc4c05e8817109a) (w 0x176425a858a8177 0x212449889d114a2 0x167c30080bd054e 0x211c2e28acf10a6))) (q (q (w 0x34e442a8b050176 0x212c427837706fa 0x18fc2d6814502f6 0x62428180a306a6) (w 0x1e43cf40bb8066 0x215405d857d086e 0x2f405183531a72 0x5ec4258189109e)) (q (w 0xce019837d06ee 0x1ab203cc0dd12c1 0x1b8c1b140a385e6 0x9ac49940bb847e) (w 0x178422a801081b7 0x7140e5825f04d2 0x22ec29e853b0392 0x126c3e6401184d6))))) (q (q (q (q (w 0x7145c5817d0293 0x5220bdc1cb0392 0x440bd83690602 0x1264461823f0dc6) (w 0x5262758c2e8023 0x13d44e88a510a29 0x267465e83590a4e 0x72c2de85bf1356)) (q (w 0x26020bdc1c9038a 0x5ea0c1c011072a 0xc4c2dd88b70436 0x13d42df84dc82f7) (w 0x5ec31c89ab06b2 0x72429f81cb0626 0x2cac358417b8a7a 0xce429e853b1302))) (q (q (w 0x1fb40c7899d09a6 0x5ec43289ab06a6 0x305a008c011114a 0x3e405c417b89a6) (w 0x60a0c4c0cb0173 0xce400888bb04d6 0x60e3b380119356 0x24c0c7c56d1305)) (q (w 0x24bc20f4197929a 0x1a2443541c58126 0x16c03281588393 0x71600881c48397) (w 0x72e0b881cb06b9 0xf2c02d86f90705 0x444978093038a 0x20444d9868880b7)))) (q (q (q (w 0xa8e10d85e48457 0x2a02153c46d0101 0x445b142cd8022 0xdf427982a686b3) (w 0xd8e0088382854f 0x23fa1c1c011130d 0x444d343938022 0x5060088140872b)) (q (w 0x128a1cbc01114ed 0x4400743a38022 0x36008800c801f 0x2c3a004c0110011) (w 0x4438143a98022 0xed60088a6e8763 0x2c821e4c01109dd 0x4451e43cb8022))) (q (q (w 0xfce008841487cf 0x31b2202c0111269 0x4464144158022 0x107e0088a6c883b) (w 0x12221ac0111915 0x4445f40498022 0x67e008819e886f 0x244a226c01119e9)) (q (w 0x445ce444f8022 0x11560088c9088a7 0x20b222bc011096d 0x4427e445d8022) (w 0x12060088bde88e3 0x25c2249c0111859 0x4402c44a38022 0x129e008896c80b3)))))) (q (q (q (q (q (w 0x24ba258c0110e19 0x440a644b58022 0x12de0088c6e829b 0x294a252c0110949) (w 0x4426244bf8022 0x135e00884f8898b 0x12ea09dc0110275 0x4429044bb8022)) (q (w 0x139e008857089bb 0x112a143c011050d 0x44621444b8022 0x1fd41fd83588023) (w 0x107416243fb917a 0x102a182c1c7060a 0xce43bb441d85a2 0xdb410d876289db))) (q (q (w 0x28aa277c85b06e2 0xdb43c243498692 0xdac1a444f386de 0x247c1a3434986da) (w 0xdac0ec855109f3 0x37402444fd86e2 0x21c41a488008a07 0x21dc285c5c50a0b)) (q (w 0x170c43c44fd89fa 0x145e4e985f28a2b 0x4bc04883dd1ae9 0xf1c36b880110e2) (w 0x2a7c49486710226 0x11941cb801115b6 0x13f442284651602 0x86c19f8096878f)))) (q (q (q (w 0x4cc1ee885b0fc6 0x148643c81130272 0x2b52297c49910fd 0x21dc1b8836b09f2) (w 0x21ea29dc3c70a5e 0x13ba29dc53b0b76 0x13f442284650cae 0xf1c29d852b10f2)) (q (w 0x10ac4828800878f 0x21d446e89b90e3e 0x21ec1b5836d078e 0x14ec2e188708a77) (w 0x189413585208a7b 0x277417086d707aa 0x119429d88710a7a 0x16fc27e884510f6))) (q (q (w 0x44c0488aaa8a43 0x20040c2836d06d6 0x42a29dc3c710ea 0x61429d804901ba) (w 0x21d41b6836b1002 0xf1e2908871078e 0x148627785bb10f1 0x1f8c290829f12cd)) (q (w 0x8241fe84d90226 0xdbc1b686bf0e2a 0x13f442283c710e6 0x18345ae83588413) (w 0x82610488748a77 0x122430482eb13d5 0x2043db865710fe 0xf1c14f85bf11b2))))) (q (q (q (q (w 0x211410484bb02e2 0x82629085bd09fa 0x21d421581950cd1 0xdb41b5830b0932) (w 0x30c14f820910f6 0x42a0cac4fd108a 0x3e4315880114fa 0x21141b6836b01ea)) (q (w 0x2112085c0dd09fa 0x42e08584fd0186 0x18a25dc5590cf5 0x233c36b84b706a2) (w 0x7f40f384bb131a 0x42c33d829f05c6 0x23c2031c4fd108a 0xdac03188770ac6))) (q (q (w 0x19ec0e7819510fe 0xa7c08582e305d6 0x82443d84fd108a 0x21c428a84ef00c7) (w 0x1c4c3838a2a8217 0x216c1e3887309e6 0xdb41b5810b00c6 0x42e56a852e80c7)) (q (w 0x145a031c0631001 0x18e031836f06e2 0x25020cac33f1bd9 0x18c37e827d0e62) (w 0xbac162885a83fb 0x6144c0840b062e 0x73c03188751002 0x211437e87310aa2)))) (q (q (q (w 0x21dc1b5837109fa 0x3e4035887f04a6 0x10ec14e87310aa2 0x6141b8836b0dfa) (w 0x21d427e88451002 0x21dc0fe80dd10ee 0x13f4422837106d6 0xd2443840638b8a)) (q (w 0x21ea031c80100c6 0x1bf439885bf0216 0x21dc031837106d6 0x5aa031c5050a16) (w 0x31e2085c087024a 0x14ea0fec06301be 0x90c13d42098102 0x140432040238046))) (q (q (w 0x39414e427b88fe 0x221a4c7c9100e 0x23941b4436b86f2 0x1814380436d82d6) (w 0x10121b7c6210c2e 0xdc6327846701ee 0x32721bcc46106c5 0xb340c043c792ba)) (q (w 0x2904277c14b08ff 0x9ac1328b2289e7 0x136435b44fd846e 0x177226cc9310afa) (w 0xc3436c85fb1396 0x22346c086888a03 0x1074426851e8a0b 0xfbc048825b034e))))))) (q (q (q (q (q (q (w 0x18c1a3898b047e 0x67c27d8362883b 0x9b423789990956 0x1d642b1897f0856) (w 0x264442688510cca 0x69c0f88cc10462 0x262c4f7825b04b2 0x9ac28082b3068e)) (q (w 0x18c3448bd70a0a 0x10ac0c1884a833f 0x9ac42c88510eb2 0x60c5eb41f197ae) (w 0x35140f8875b13fa 0x1414344819f0106 0x23c0448654833f 0xcbc435408980c6))) (q (q (w 0x22412e8211062a 0x9f405882af17b6 0x272c16c82d51322 0x20dc42a88ef11aa) (w 0x25cc282819f1172 0xce41a3898b0dfa 0x1440b540898a02 0x8ac67b869904ba)) (q (w 0x2c41578bdb17ca 0x262c33681bf05b2 0x1afc280899112e6 0x22e447786fd068e) (w 0x272c46a8855106e 0x542047c5c500c6 0x67e03181551a62 0xa1a0dfc4a10fa5)))) (q (q (q (w 0xc141b541f18a56 0xc161a8833284db 0x109c0858cf70811 0x1afc2be89310cda) (w 0x109c1c6436b80c6 0x3a420784130cb2 0x18c35f843b0e12 0xb5c4d08150871b)) (q (w 0x6141b5843a85af 0x22e441b88111476 0x22ac44e840310aa 0x61422688aa8827) (w 0x1c72226c8110a1a 0x1772237c1370272 0x944490450b8bc6 0x33c194866d0a1b))) (q (q (w 0x1fcc43588110d7e 0x19aa28acaa30bc6 0x145e06280bf000e 0x8bc0f987271241) (w 0x142c067866d0506 0x1afc14e86970652 0x21ac40888b9106e 0x18c55185e30fe6)) (q (w 0xbd425088d4819f 0x195432e81d51056 0xa7449080e9009a 0xd0432287d31546) (w 0x259433689730686 0xa2435f86fd0d2e 0x44c45c88370156 0x1fcc09b886b1022))))) (q (q (q (q (w 0x145c42a88c7025e 0x23e429c413780c6 0x2fe06280bf0836 0x13743d840c5826e) (w 0x5cc0bc81751156 0x223209bc7f31022 0x204408985a51776 0x3160978137018a)) (q (w 0xa7428582cf0d2d 0x115a0b9c5e310d6 0x7cc5d64175818a 0x1b8c337864d0d5a) (w 0xbdc0bf80fe82f3 0x127400888d51156 0x1804241836309a6 0x30440887d30bf2))) (q (q (w 0x133454f804901de 0x5d442a846b018a 0x3fe20283748183 0x43c54f841f0999) (w 0x32406280070016 0xbd60be87d282eb 0x4dc0c281491155 0x28e406742f79022)) (q (w 0x366c3b140cf88e6 0xf4c46688c70a4e 0x1a8c2e280c1018a 0x3141e984d1076e) (w 0xd0e50e89488683 0x1c3a20fc0cb1155 0xd1c4c58a0d1a4a 0x119c1a0445780c6)))) (q (q (q (w 0x291c2398a388683 0x2334060834110aa 0x21ac062846707a6 0xbd622682f48683) (w 0xf4c00581750ff5 0x5d623380c50682 0x1c005810f01fd 0x84411440c98192)) (q (w 0x3142028371066e 0xfbc06e8175111a 0xbdc0ba888d1022 0x5d406280c908ce) (w 0x3fe29388cc8193 0x119c06280ab019d 0x1202060c0c90182 0x161a062c4c50956))) (q (q (w 0x66c06240c98672 0x33e03181f4818b 0x21ac4f8828905ad 0x5d624d84da821f) (w 0x66e1cb84fb0a45 0x7d61dd8b1b18c5 0x5b426980c91179 0x3940a886870e3e)) (q (w 0x2812064c1bf02fe 0x18c32d417f80c6 0xe03180028453 0x198a17bc0630cc1) (w 0x18c376434180c6 0xf4e03189a886e3 0x1952202c0630ddd 0x18c32c444d80c6)))))) (q (q (q (q (q (w 0x12060318bdc88d7 0x1e4a241c0630db5 0x18c63b44ab80c6 0x142e0318cc2898b) (w 0x1a621e2c0630789 0x18c67b451780c6 0x14be0318cf08a43 0xa4a270c06309c1)) (q (w 0x18c094429380c6 0x14ee03187868253 0x194a28fc0630a3d 0x18c4b7453d80c6) (w 0x9fe031827e8a7f 0x280a00ac0630029 0x18c1f0454380c6 0x155e031896a87c3))) (q (q (w 0x2ec22acc0630c85 0x18c142456d80c6 0x10260318408850b 0x6fa031c0630491) (w 0x1f7442a824985e2 0x1ab4175862f0402 0x24e40b687290dc6 0x183419c8353056e)) (q (w 0x80451f88bc8403 0x1b1c16c42018966 0x21544778571847e 0x160623780488af3) (w 0x544ad804b02a1 0x1ca437186910cfe 0x21543e9816d142a 0x3e407984d306b2)))) (q (q (q (w 0x1242668a9f01ba 0x61423288371172 0x4040a3816c802b 0x1a2c343867d0e3e) (w 0xbc407285870c8a 0x3e41744101830a 0x28ec02c4147853e 0x123c446838509e2)) (q (w 0xdec079839314f6 0x4d43f981010fa6 0x22ac0c280150226 0x1194535814710aa) (w 0xe4c07d40159022 0x1c7454f887d12c6 0x119400a846f0b02 0x119448180158182))) (q (q (w 0x164089829c80b3 0x540a487f302ee 0x16640880dd08ca 0x112c1cc844f0a55) (w 0x5402c8581091e 0xc04022401588ca 0x126c3e9849911aa 0x22aa022c39709f6)) (q (w 0x101c0b5405996ee 0x42c226812100d2 0x109c33684091022 0x4c36086bf1262) (w 0x80446a88371172 0x1644558015113a 0x104a07dc88d008a 0x13643f989bd0432))))) (q (q (q (q (w 0x11402c88ab002a 0x23a07dc0fb111a 0x80407d84030186 0x1644558015113a) (w 0x6fc4e54045808a 0x11406e857905e2 0x171420180c310aa 0x13dc01884c080b3)) (q (w 0x23544e580dd0912 0x11400a84130932 0x5642a8059111a 0x204451d817d0875) (w 0x16400a80f50fa6 0x239a00ac04501ba 0x440564031828a 0x128424d841e808b))) (q (q (w 0x193418c825880b3 0x1b8c35a816b015b 0x3ee35f823f0cda 0x59a080c3d50c49) (w 0x57c430414786ee 0x51c2c780cb1152 0x1714295851904fa 0x44c00285c30b7e)) (q (w 0x100c061810108ca 0x40623283d507ce 0x33420a3c1190651 0x1426881498912) (w 0x59e08083d50016 0x5de03e80930e5d 0x201c41488a3019d 0x7141ac80cb0f4e)))) (q (q (q (w 0x11742e284e90b7e 0x26241b084cf030e 0xf540028139124a 0x5f42e2816682fb) (w 0xe3c1d5899e82cf 0x5242644187872a 0x2c00285c5030e 0x1740be810107aa)) (q (w 0x268416d410182ce 0x11e422e875e8293 0x133c1ca84cf09a2 0x140cb416787aa) (w 0x3320bec1670016 0x11840a041bf89d6 0x5f40df84cb0a46 0x59c04983d502e2))) (q (q (w 0x5f6008869c8283 0x26540bb89311331 0x1ad402f800b0b7e 0x134c2e285c3047e) (w 0x5f41ea8625099e 0x50608081670282 0x50409c85c303e1 0x61c31f41678202)) (q (w 0x30c4190859f0672 0x2b3c42986c31086 0x8fc337805d0226 0x50409c89d114a2) (w 0x173a0bbc5c30202 0x7641a085651bce 0x21ac433881b0afe 0xb243f8417d948e))))))))) (q (q (q (q (q (q (q (q (w 0x5dc073817d10d2 0x19b4398816b002e 0x59c35f86fd053a 0x4cc08980470806) (w 0x50409c85c30b7e 0x291c14341778202 0x14ac3fe880f0ffe 0x6fe14582da830f)) (q (w 0x21a404581d902fa 0x1b1c0c9816f10ce 0x5be37e8731047e 0x1fc4131831f00c5) (w 0x7fc41988b510d2 0x39c074816302fa 0x1ad4337873102de 0x4dc0b3823f0dfa))) (q (q (w 0x16fc0c38177017a 0x40402384030b86 0x50409c81330226 0x3740aa40478b8a) (w 0x40623284cc80c7 0x96209bc03907d9 0x313a0a0c2690106 0x18ac171416389f2)) (q (w 0x1dca0b3c29f0faa 0x28e428a416f81ba 0x5f61de8bb482ef 0x13f42c685450c41) (w 0xd1c3a1833b06b6 0x15142d38c30830f 0xf4c17d86070c3e 0x2d422684830e92)))) (q (q (q (w 0xd1c3a186cd13f6 0x204417a8aa28327 0x1a5c167829c838b 0x247c4fb83028403) (w 0x1bf42058527067a 0x23344c88981068e 0x9fa131c8371172 0x1b64363821f1426)) (q (w 0xc3411f896505ba 0x22e446382630593 0x150a131c8cd106e 0x98c2e2888d0592) (w 0x98e46688371172 0x2274131833d0bb9 0x21ac4f8810f01d2 0x98e226865c821f))) (q (q (w 0x28420c2c1850ffd 0x4941a04285850a 0xb3e07a8a608593 0x28a17ac71f0c69) (w 0x1dca18cca4d12be 0x182218fc0dd0672 0x4841a0432989a6 0x7f421d829d011a)) (q (w 0x42c40b884d0aae 0x1ac21bbc6bf0cda 0x1c24211840f07c6 0xabc356438f8d7e) (w 0x1ab2147c28f05f2 0xae630582f90572 0x10421dec0df05ed 0x19e21eac62d0d6e))))) (q (q (q (q (w 0x147c11f43e388d6 0x104607283ee87db 0x1bca209c5170375 0x3cc564441f88d6) (w 0x113e1e784528897 0xd0e454834310c1 0x11761ee849b08fd 0x29044a681370725)) (q (w 0x281c0b8892908ba 0x11c40c583c8826f 0xf2209bc3dd026e 0x44520835d06f6) (w 0x315a0adc15b0023 0x10042cf85d31832 0xb458c8955098e 0xa5c004418b805e))) (q (q (w 0x7142dd827903fe 0xb407989550316 0x91c1868753005e 0x1ad458c84c70802) (w 0x110404a8439047e 0x97c09a81370942 0x2a400880a100fa 0x5c41ae839300ea)) (q (w 0x56c4a68a410072 0x4dc2ef8206826f 0x4458c84c70802 0x1d405080a90942) (w 0xe40b8835d0726 0x4de0ad894d1482 0x2dda0c5c35306b9 0x114c1a183b714fe)))) (q (q (q (w 0x62c35f8a950e12 0x35c121800904f2 0x10e409b893f02ba 0x2a403e809504be) (w 0x127c1c980750142 0xe41ae801102e2 0x460ad8a41129a 0x57410182430011)) (q (w 0x15a445341378152 0x112c06a816082b7 0x9e400480d7052e 0x2a425080f3023a) (w 0xe4c03a81710072 0x35624d894d06ba 0x82c0a1813717f1 0x2a43b08007000a))) (q (q (w 0xd7403a81710142 0x614430411d929a 0x1ad44a48b05026f 0x157c287823f0bea) (w 0x2f4161815b0b82 0xa9c06a8207023a 0x440038b190b06 0xbc016807d0942)) (q (w 0x28404a80a904be 0xe4c03a81710072 0x13cc24d894d06ba 0xb624d894c8023) (w 0xd7c2d4402f8302 0xfdc1da8638812b 0x11740088a410726 0xc343ba861c81ab)))))) (q (q (q (q (q (w 0x11040f2855f0ac2 0x17d422e8a410942 0x18dc0ad8399091e 0xb1c2fe83570012) (w 0x3cc1ae80d50c02 0x124c0e284a10882 0x11744a68a41092a 0xe4c1da82bf0022)) (q (w 0x2622e8a410022 0xd74233812f0499 0x63c09989468023 0x3561ae80090022) (w 0xe9c0fd89550b8d 0x28404f8493075a 0x359c1b1800d007e 0xf3c08080d701b2))) (q (q (w 0x11c09983d700c2 0x63c27a806f0396 0x290400481710022 0x4606a894d06ba) (w 0xfe008847f0936 0xfc0a584dd0199 0x126c03340118022 0x2941028042807f)) (q (w 0x2a6c1b1409f8142 0x356166814a814b 0xfd41fc874708d9 0xd54006411d86fa) (w 0x31c236412f86ae 0x1704287411d823a 0x10e42108385074a 0xe9c004839b0c1e)))) (q (q (q (w 0x13da0a1c01108ba 0x2520a5c2f31462 0x32c02c848b11d2 0x1284220800902b6) (w 0x2b1c09740599482 0x52c05e80590c7e 0x123c08e8469031e 0xd74210800902e2)) (q (w 0x124c1da84a10882 0xe4c1fb8495129a 0x97c4e140599482 0xbcc19c89a30176) (w 0x41c05e813f02b2 0x16408480f501de 0x50c1ae801102e2 0xfe41da84a10882))) (q (q (w 0x16622e8a410726 0xe4a04ac2730cb9 0x164520894d087a 0x60406280cc820f) (w 0x16602c8107088a 0x289405e81cf1875 0xbac30085db1b26 0x1cc42b1848b120e)) (q (w 0x143c29581c50eea 0x170c2df830d0dfa 0x31624d844102b6 0x34c06383cb02b1) (w 0x314243805b031e 0x127c1ae836300ea 0x240b8849b092a 0x354520405b805e))))) (q (q (q (q (w 0x3aa017c02f00b6 0x183c09b850f0436 0x16b436a405b8872 0x127c1c983cb00b6) (w 0x56c4e88a51092a 0xbc008845d06ba 0x3bc29c405b89e6 0x122c1af8c18818b)) (q (w 0x10042cf85ab038a 0x1104186875307a2 0x26cc12f80ba819b 0xce4089806b0ed2) (w 0x245446d83fd100e 0xe4c066850f0776 0x1afc38a800902e2 0x2534037844102b6))) (q (q (w 0x20402c837508b2 0x10e4008860f026e 0xbc27980c5031e 0x2ee02d83dd0012) (w 0x2a4050825f0585 0x4ba054c06f020a 0x268c066c0a1007a 0x2f4054815902c2)) (q (w 0x63c03780bb01ea 0x240b8894d02b6 0x4404083dd00b2 0xbc279805b018a) (w 0x8ea017c4f30936 0x3362017c02f0932 0x5c412580990b66 0xe1c516405b8012)))) (q (q (q (w 0x1afc44f87090e2a 0xe1402d8401076e 0x2eec307848f0872 0x58424d8113018e) (w 0xd8c1e5807502b2 0x1640088171093e 0xbc24a80ef0016 0x2e1ee802d01a6)) (q (w 0x26b40b089a30219 0xf2c4a6835d02e2 0x1bc008849f00b2 0xd74004800b031e) (w 0xd72016c49b129a 0x293c287402f8796 0xbc200859f0b5a 0x1bc09b89d114a2))) (q (q (w 0x18421c894d06ba 0x443078059032e 0x63c24a849f06c6 0x33424d80090016) (w 0x25340c7806f005a 0x5c4005849b06ba 0x2e27980590012 0x55a008c3531359)) (q (w 0xc12016c0d70696 0x289c0c781310446 0x240b88073069e 0x25341ae8a410016) (w 0xd4c199800a805f 0x166005835d0262 0xeac1b183f50021 0x17c05084a701b2))))))) (q (q (q (q (q (q (w 0xb4006803d00b2 0x290400581710262 0x46017894d06ba 0xf408882030945) (w 0x34c0168159001e 0x5c4008818f025a 0xd74520800b0012 0xe4a004c02f129a)) (q (w 0xd744a6800900ea 0x15c2004c45d1482 0xbc416c400b85e2 0x1f142bb87d2801f) (w 0x4600484a10cce 0x3b2016c5ad0ce5 0x914408402f945a 0xbc44f088310392))) (q (q (w 0xfb201ec30d0db2 0x3cc53d405984d6 0x17e1b5890a80b7 0x173a030c1210539) (w 0x1d8a00cc0190036 0x24ea00dc05100a6 0x4e422a405383e6 0x1d6194893080e7)) (q (w 0x224a04cc33d12b1 0x30438e40a191f6 0x8fc52f851e8153 0x6a40d3825c8177) (w 0x213429d8858818b 0x130c12d40cd90a2 0x235c46040d384ba 0x1ac4203818c81ab)))) (q (q (q (w 0x218c1b5884281af 0x23041b5885881b3 0x14c40fa88b481db 0xc740ef40ef8e92) (w 0x1a842b786030676 0x11ac39d840517b6 0x99400e8341089a 0x36606c8860803b)) (q (w 0xf4c1dd80690899 0x19b4085884d10a6 0x148407740f38d7e 0x135456280f300be) (w 0x25a448c80d701da 0x23414e810b035a 0x35e35f866d02d6 0x3b6146830107c5))) (q (q (w 0x102a077c2cd0f49 0x60c3d040f385fe 0x7bc10f827e820b 0x259441580e9067a) (w 0x242c16e83191322 0x224444588471b02 0x2214410885d12ee 0x1aea083c23f0d8e)) (q (w 0x1a2084c2910a2e 0x1692086c21b0786 0x15dc4494111824e 0x4b6290865c823b) (w 0x35e2097cd810b99 0x19d413889cf05f6 0x135a098c30d0ea6 0x1e8409bc19d0b82))))) (q (q (q (q (w 0x218c54780310262 0xc619c886b1036 0x18fc2cf89cf01dd 0x169419c8a8f09fe) (w 0x8fc371889d0bf6 0x3be440830d0ea6 0x21bc4e285cd10c1 0x27c42d2888c8263)) (q (w 0xdc209fc5bd0273 0x21ba0a1c1bb09aa 0x21820a5c8910222 0x56608881578aee) (w 0x1a7c375810d0a2d 0xbec17f833d0376 0x1a243bb826b010a 0xb7411f872b0d6a))) (q (q (w 0x208442e89771106 0x15040a58159110a 0x1b04450410d8596 0x43608688930d6e) (w 0x148419e833b0129 0x1a3c42585dd0816 0x21c2bb88291146 0x4340ab82dd1216)) (q (w 0x220a04ac5bd027e 0x43404a8891025e 0x220204ac5bd027e 0x25609f8095023a) (w 0x169409380310bf5 0x1d52018c23f0dc6 0xb7419c8a91026e 0x1b8c018885d0bf6)))) (q (q (q (w 0x16f409f823f0296 0x2542de80ef012a 0x14d42e840318b8a 0x86c4ac40958a66) (w 0xc6004803081df 0xa74059860316b5 0x1994297844d080a 0x21419e8a090cba)) (q (w 0xbfc21884330116 0x1643bb89d105f6 0x1b02086c6890d82 0x23413f411d8856) (w 0x10ec1378273010e 0x113c1bc412f8a86 0x24f2099c133099a 0xa240ca4137891a))) (q (q (w 0x4fe43788590fee 0x9ac17a890104b1 0x22bc46a8d710122 0x474435414b9122) (w 0x28320abc85d10c2 0x9ac45c88cd003a 0x3141c78123023e 0x16941f78ac501f6)) (q (w 0x8fc35a85410122 0x223200ec30d0e3e 0x5664428821021a 0x28b402c401d803a) (w 0x20a445188ab02b7 0x52c0ab801d02bb 0x2b0200ec5bd0b82 0x720b0c5330a6a)))))) (q (q (q (q (q (w 0x57a00ec5c50012 0xf9c08983b70bd6 0x60622c821b07e6 0x170422085bd0295) (w 0xcfc10081a08297 0x61618686d90232 0xa7426981130201 0x119455b80dd1262)) (q (w 0x22bc0a580310317 0x1b20a5c01d0882 0x10ac42e84651b3a 0x217443085bd10d6) (w 0x27ca0c6c031003a 0x1fcc081892109a6 0x244036842b0182 0x86c1358096831f))) (q (q (w 0x222c51b8a91111a 0x6d420d418f831e 0x13d425786710366 0x2c040c7819588ca) (w 0x742e0803108ca 0x1220c7c5bd031a 0x24ac3c580dd0226 0x22ac516821b04d6)) (q (w 0x6342de818f1152 0x2400e85c10062 0x65e0748154831f 0x5ca098c13110d5) (w 0x44c1cc85cd032a 0xfa406e8049091e 0x63401482f308ca 0x63c0a5801d0062)))) (q (q (q (w 0x5f20a5c5c10b7a 0x6ec14382f70a4a 0x3a40738a510676 0x27442ee826f04e6) (w 0x1a3c4558543025e 0x20a445188831096 0x16f40a588a910c2 0x63c00e85c10062)) (q (w 0x1b4441b401d8012 0x171400e412f834e 0x52e0488058803b 0x230441f889111aa) (w 0x21ac6ce805882e7 0x19a0c6c8631036 0x13a424d86090602 0x3142978bda831f))) (q (q (w 0x5ca056c16b015a 0xc400e85bd031e 0x218200ec5c50012 0xc642f885d1b22) (w 0x63e2d28a9113f5 0x1a4009844d0e91 0xeec085806b03ea 0x21a44218acd1232)) (q (w 0x206c42e886f10c2 0x19b4186871f10be 0x348c44541958d7e 0x68635f866d1136) (w 0xdd401080c7087d 0x25e453587788043 0x14f2003c021000e 0x318c034858b011a))))) (q (q (q (q (w 0x220c1958b3905ba 0x276c44980a1194e 0x68446480dd000e 0x16ec35f866d0b92) (w 0x1e00e89d114a2 0x212c4238a9701ad 0x29440ca80071092 0x16ec35f89d10e2a)) (q (w 0x51a003c5c9003a 0x28fc2674021867e 0x141ed85a50226 0x21bc430884300d6) (w 0x76c0c940c790ba 0x86c5068ac5030e 0x1fc43fb87eb04c2 0x48c1c780c501f6))) (q (q (w 0x169404889e70232 0xc343ba871f003a 0x63a0a3c23f0d6a 0x29220c3c88b146e) (w 0x51e0c385a5028e 0x16742dd80c70b92 0x2f6a0c3c01d000e 0x113446088d11446)) (q (w 0x28ac002801f00d6 0x3ec26783b707b6 0x2440898123023e 0x1afc38483ef0b4a) (w 0x63e37e89f70a92 0x86c2938a431421 0x27dc0c7888b1112 0x63e55784590dfa)))) (q (q (q (w 0x288c50681db0159 0x22a445188a7145a 0x13d45578459031e 0x19b418686d9030e) (w 0x31c11f86b50d7e 0x74003859d0b76 0xbfc18d853e830f 0xce42cf8bc51422)) (q (w 0xa0c300863d0c72 0x11642f985ed051a 0x2b3c0a384f5155e 0x213442c881710a6) (w 0x31c0c388511096 0x16742dd86fd13ee 0x1e2e4801d000e 0x6a43f387eb00bd))) (q (q (w 0x29344b281851522 0xb2c547803103d2 0x1afc38a830d0db2 0x34b2018c23f0cde) (w 0x3ac5d584c1045e 0x2b3406c89910146 0x21bc43489c510ce 0x217c431881b10ba)) (q (w 0x1cc418686d90596 0x744e88a510dfa 0x35a018c031028a 0x17e35f8715024e) (w 0xa8a063c1071101 0x17c44c889b0122 0xc406386c90596 0x294435f866d0596)))))))) (q (q (q (q (q (q (w 0x1d2018c01d13a2 0xb2c4378861138a 0x5f4073826280bf 0xcec19e81d503ba) (w 0x28c4a9852707d2 0x1fc43ed87eb19fe 0x1b64165813f0fde 0x19bc37e8973061a)) (q (w 0x31e0c28289047e 0x28c50785271195 0x180431e83390bba 0x2abc22c85f30be2) (w 0x1bf44fb830d0db2 0x13d406387e481af 0x17c144818501ae 0x274452880310b3a))) (q (q (w 0x172400e80070b76 0x20f426740078b7e 0x1fa2018c1130232 0x17e08981190a3a) (w 0x31e4bb811d13e1 0x31e06385a502b1 0x5ca06bc2eb0915 0x291443541078b86)) (q (w 0x4fe2e18007023b 0x48c08f874107c5 0xfbc51d85a5015a 0x1b64165806b0026) (w 0x1ad435f866d061a 0x22e441b888d047e 0x51e00e8089028b 0x10ac44288210219)))) (q (q (q (w 0x41c0a3810d8d82 0x4fe2e1813f000e 0x51e451882902b5 0x170c09f800702b9) (w 0x5cc0638156827f 0x1c0c440c7800e 0x291a063c0c7003a 0x22844688859024e)) (q (w 0x272c087885482b3 0x2b6404280ec821f 0x46c48580190d12 0x214c42888171092) (w 0x564087823f0cde 0x7409f80c70262 0xbcc2e640ed800e 0x56408780ed0237))) (q (q (w 0x1c09f80c70262 0xcec1468482818f 0x1ddc56c80850b46 0x22ac16e8a251836) (w 0x218445188af114e 0x1d4c06388931152 0x19bc37e8731061a 0x74003813f047e)) (q (w 0x3b60ab886e818f 0x5cc0868173028a 0x224003801d01da 0x1d8a076c01d000e) (w 0xbfc04282550782 0x306c512877705f6 0x219c56681c900b2 0x206c437886910d6))))) (q (q (q (q (w 0x1cc4186875310c6 0xf02086c01d0dfa 0x1634042833b1586 0x149c3bb86890ec6) (w 0x234446a8d7100b2 0x1cc4460883f1196 0x3cc591410f8dfa 0x44c51181bd09fa)) (q (w 0xf9426484cf08b2 0x13d43b1858d076e 0x23340bb8d9b0a4e 0x8fc3378837118e) (w 0x3ba079c9d114a2 0x3be46288b1105e 0x1134119828d0659 0x199432e874f0a5e))) (q (q (w 0x158c60d88df0a6a 0xfac17f808501de 0x1a2419d833d01f6 0x43c079877704d6) (w 0xb2c0658013021a 0x1bf4398830d0ea6 0x2744528823f0d6a 0x3ce20184b3003a)) (q (w 0x43a086c69b0715 0x2142087c4030966 0xf020a2c8c70eb6 0x74c3b1833b010a) (w 0x140402c8c1b02af 0x21345678a250d86 0xc34201875310a6 0x1cc40a2856311be)))) (q (q (q (w 0x23c08d801d0dfa 0x3b40798131021e 0x1c09f89d114a2 0x3b606384b3003a) (w 0x306c10d81570eed 0x51c201830d0ea6 0x22ac02f8a2502d6 0x218441488af114e)) (q (w 0x12cc07689db1152 0x1cc44fb8a51018e 0x1afc37e89d10cda 0x1e00e8007027e) (w 0xa0c063c48308ad 0x27ec3668123023e 0x234441f88c11ae2 0x163468b876281db))) (q (q (w 0x1d3c3b88cfb062a 0x27dc19d833d0cca 0x240c45040f38dfa 0xa0c29f8113024e) (w 0x17642f78459051a 0x1bf44fb883f1182 0x85c11b858c821f 0x3cc4c080ed0237)) (q (w 0x172441f88c11586 0x1cc446588d10a4e 0x3b643785bb0dfa 0x3cc0fb81ef02c5) (w 0x4c629385dd0816 0x23444e88a5101da 0x20fc46085c90b76 0x3b6437801d1196)))))) (q (q (q (q (q (w 0x13fc31f85ad072d 0x21bc19c833f0fee 0x13c17b413f8eee 0xa740b58763002e) (w 0x33ec1468317062a 0xcf433281bb0ee2 0x27dc35f866d0676 0xc4450404f8dfa)) (q (w 0x14fc55a8443076e 0xae414685e908ea 0x60c3b887d719f6 0x9d415a87b51752) (w 0x2b0c0278981021e 0xc3436c883f1182 0x27dc39886bf0e2a 0x13a018c5270dfa))) (q (q (w 0xc42ee840b04e6 0x294409f88d10a4e 0x21bc07688d513a2 0x74460883f1196) (w 0x13a441a4031800e 0x367434080ed8b3a 0x33c3d085bf059a 0x206c43186bf0cda)) (q (w 0x16fc3e2410f800e 0x286c0c18796827f 0x24461f807f027e 0x1c180835b01f6) (w 0x34643b1407f867e 0x149c10d86651862 0x1fbc3ed87eb027f 0x1ea409f41578fe2)))) (q (q (q (w 0x2bb43d787ad0f36 0x9a4132815709fe 0xcec19e807f0816 0x17240188007067e) (w 0x744e88a510b76 0x1434010407f821e 0x19b42e4826102ae 0xbfc17d89810d7e)) (q (w 0x9a435e40218bba 0xc0401084ff15da 0x43c03f85dd1302 0x1c00e89d114a2) (w 0x26a010c5bb0062 0xd6c60c85d50472 0x1fe2b182fb05fe 0x260448e82750209))) (q (q (w 0x1fc3e7409b8bba 0xc043e987cb0f76 0x178a082c585094a 0x13fc304410f926e) (w 0x41418686d9021e 0x1f4a082c30d0ea6 0x260424d830104d6 0xc4082813f8bba)) (q (w 0x416003801d0042 0x135a01fc301007d 0x1b640878a5f033a 0xfc2058339061a) (w 0xc40038105027e 0xa0c29f40078042 0x8614e86970162 0x1ac00983410aad))))) (q (q (w 0xc406c88c88063 0x21bc40d886310ba 0x19b442f8121024a 0x16fc289801d0d7e) (w 0xc429d89f08063 0x1c433886f10c6 0x24743044031803a 0xfe27f886f0962)) (q (w 0xce431f876b0c79 0xfc4f8809b01b3 0x1dd4018886109fe 0x21bc433830d0ea6) (w 0x5e2018ca8f003a 0x24405681b90676 0xb2c03580130436 0x3f8d6a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663563120083932020767),(1,1805962143481282566),(3,1116994969887047711),(4,33),(5,30239120105494),(6,98967590600843),(7,1396146123604959254),(8,75264487717085625153167384),(10,131953945624688),(12,517972787932028935),(13,58830448975883),(14,136354945515551),(16,19109822904841900322993826641530314778),(17,4868293348386008226625727820341388),(18,1121526064218751090),(19,136903090692231),(20,120408737988662),(21,131951059927055),(22,1121525514597146738),(23,579423646275164598329103613978),(24,74961444434224564872142875),(25,12214755382),(27,5534662808035803062311),(29,16174653495),(30,1080966168841551897),(31,324038300211778124988439416421181280936573130984652831),(32,1121499123834839191),(34,15772426459),(35,14698537099),(36,120406859235442),(39,163354645944955315847611964280853858877471),(41,166030081343529),(42,24181431311140196295327758),(44,4169414539314941124622),(45,115462613704839),(47,503678055153600197084789846350991359991835),(48,409845160357314579),(49,1288112508703596558),(51,15100739608),(52,409868250168680467),(53,1035928528602734689),(54,542281209391555010140188172302),(57,986391135013634187),(58,66526963499040),(59,923340190273118349),(60,15975704552954707238926),(63,7464226349789387355821755966365730),(64,121510666289266),(68,9150666050928169631776),(71,9150666038282174726176),(74,202317723639856),(75,2213875027614258954266),(76,411078048925831928424854919469011013287970),(77,74961702688671835254898720),(78,508936997013020697),(79,515043508537341656271311437958),(80,8265123232001669980187),(81,1441218405239021600),(82,116562327077014),(83,131951059468320),(84,1080984316354281584),(86,53175245827228865514298202925385760774),(92,981898530502271091),(93,72540862289549635415695374),(94,12214255649),(95,1035948321221533810),(96,131956093378672),(97,102816619053134),(98,20267163662),(99,145657968880994446161649843402404968677386),(100,616566679319658359944294686746),(101,9150666050926625734753),(102,614087779435304772844225216544),(103,450378656582459409),(104,990905181343809707),(105,11142914413086481104910),(106,25234964581),(107,101712946667623),(108,113652604838271838711504957),(109,1360149216785522730),(117,109412029908202684592807978),(118,1117025213840318579),(119,50183103494211076549645555246727299116),(121,492748808054210104164257477494990757494818),(125,265738768441663502),(126,50033080918045),(127,8855491060922825105507),(128,120960977158258),(129,8117553796211801292946),(131,9150666053671176110111),(132,282266651374322586111426314255),(133,10551947481160811274251),(134,2028434100774579986650773856731142),(136,409871000759697439),(141,13355924648405873598509),(142,8855364999164914516000),(148,14942272559708702466054),(149,554660008236426882932139982984),(150,2028377149487147582856308617043978),(151,166042362265635),(152,492748808054210104164368166965532556541984),(153,990912327967809675),(155,7785422317698141175923),(156,72543592885137673183035423),(157,1053966021890269298),(158,1053962721878794387),(160,166031557738513),(161,16617317571327355797035062049118683170),(162,8855473083358559125536),(163,8265069148673967128607),(164,1292563332980850710),(165,4169414564054086975519),(166,1121523313359118505),(167,2751725593),(168,1288047087694594070),(169,132503365599286),(170,1288047087694561294),(175,58827831918618),(176,1657386792058101839),(177,517972787999858726),(179,846779546632380530),(180,193520556703776),(181,1288047087694594062),(182,193520556802080),(183,5571186952628353622030),(185,9150666037728257507359),(186,123698749366295),(187,131953878859888),(189,12987503185538090393632),(191,32342455257716895141478406),(192,109415867249811379668541499),(193,15100747921),(194,265742616732360733),(197,69823546688956921161187359),(198,8855364999162297057311),(200,123707273224246),(203,10551785325735635435527),(205,15101198496),(207,122414291183437625738649622),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,111234457600773039487164461),(221,14905419600110310195234),(223,11437499269896189689875),(225,1121528264047124661),(228,1080966169043075104),(230,503637843795665278203456558679590902759458),(241,1121523315976364201),(245,126455112851590),(248,8634112174819372351602),(250,901329760518984575620118863948),(254,15089589791725851959306),(260,1121528812997820530),(262,70427603630808318149271692),(263,916146359274931756155043266610),(268,842273745968218226),(272,10994736881380184383498),(276,1787947744971800582),(277,1117024661197291550),(281,1639370192847331371),(286,1062978712393834539),(287,432),(292,1121528256127246391),(305,247603725516224686323537100806),(307,508966138500579360),(310,1121499123834781831),(317,129756667805853),(319,136122750940485778154724214206602305159174),(322,284758551601791832739608313890),(323,1017933924792713330),(327,792374110107909430037184716818),(329,34456525915544701768908806),(331,55315034689386229911437448),(332,508937546768842766),(333,132503701987442),(334,17594266632214),(335,102816619585650),(336,100617327632498),(338,837769598330101906),(340,69520097645399546329890931),(347,1080967826968477808),(352,508963939007725600),(354,1121499123901980838),(356,123616022516156679825014790),(358,15100780689),(359,1116993323035729950),(363,16926990841650492131721238),(366,409860003831472142),(367,131955220398129),(368,115462613950599),(370,824256598410469415),(378,1855545175393820704),(379,1823976541990764550),(385,4126125166018348756271647798104106132606124066),(386,102815948423322),(389,136901480038553),(390,413),(391,132506855489614),(392,132506587021390),(399,6973549329796370259982),(401,453131391273589698683474231310),(406,32438948806682),(408,487304290122605574901487157185215698616354),(416,1841990940500246534),(419,424),(420,8264825944945488822298),(428,2040012),(430,15033663521),(432,14698586266),(433,14228750536),(434,3758358545),(435,74962256307208068730814579),(436,175925618933792),(437,2028481148238765635681188743208983),(438,2066251526631850197006),(439,62476170258213150600646983293805625378),(440,1824012830304206920),(442,1035943376841785478),(443,450639494108667310295430193177),(445,1646745),(447,15100772385),(448,1058470171944525996),(449,15101305032),(453,1468216364308684806),(454,138851324195685375636296540695680367312906),(455,436892599731879950),(457,1671321),(458,14832853192),(459,1843404),(462,409845160357371918),(465,16711950540),(468,9187559541275551695048),(471,435805674616520401644369838214),(472,16711901298),(478,122404993754203550075928582),(482,555396320233986056471815510634630555992074),(483,8486430115492035616783),(485,14832697501),(489,1747451636638908488),(490,6774919089568719059797132448415758),(492,995415378242396298),(496,2332742054721878788405404268511246),(497,16321753051493542756696070),(499,120410617757896),(502,3689565006217869516814),(503,43432857034774),(504,508960089508872224),(509,16711647346),(511,136904633532440),(514,1837523629186318408),(516,14315123814493904920648),(517,3758489632),(518,120906233092572646318964786),(519,1504246261309063182),(520,355814609279770649),(521,247603725516224686324409581583),(522,842273747646120104),(523,1116992767172804638),(524,8634062612682207576178),(525,124259512238194),(526,819698566112215071),(527,1472695771055865862),(532,10201333784),(538,8523238036351483216022),(539,1121499673657581682),(541,17594266599438),(543,69521278336081311319507059),(547,132505178316830),(548,132506252435616),(550,1751918947952836614),(552,55617339480852335115362330),(561,14295916658),(562,14698569842),(564,14161174642),(565,1769933346462318598),(569,120410617389210),(573,1103501769634365555),(574,2066251526631850164238),(576,14942272545964605792262),(577,31133529438102815655477258),(578,1053962164874338334),(581,66528037625912),(584,1117015858259165214),(585,132505379938449),(596,136905372303390),(597,299613227610234533879222730786),(600,132506251927705),(602,116562259992721),(603,98967590600871),(604,16926990841650492131688462),(605,8523418181985845297266),(606,436899745416740896),(607,136904298438801),(608,30790016974870),(610,15089589791726120427526),(621,1013393482733314071),(624,15052993577442286829597),(626,166033839407118),(627,123705326968862),(630,12684501024),(631,15100739617),(635,8121122872),(638,490934144315301922),(640,1117024661197520928),(641,120406858940439),(642,9150666037732418633760),(643,544988887332937757),(644,1117025213840203891),(645,50180385232885341968700090921890496518),(648,282280554095039643588122443799),(651,1823976542863245327),(653,136903291977842),(655,130869909538289826031460366),(656,14351814606019314769930),(660,15705333875),(661,15705358563),(662,15436898419),(663,14351832620417824284678),(669,36574212409954727766007840),(673,247611886318976968973818789919),(683,15052993577442152669216),(684,435578046205519662110949182453532078579718),(685,120409074057373),(694,143617366974359995321851920390),(697,13282196226605859799080),(699,62128917176352),(700,8855473083357954768918),(702,6510215200),(703,886435798775119776134854410298),(707,270246216292581401),(711,136904365981810),(716,130305953980587),(717,126456388051091),(718,1117025213437550707),(722,43432857034778),(724,62129386946608),(728,134156191015117),(743,517972787932479526),(744,1657386792527921200),(748,63779392733266),(750,4026990624),(754,56628540162062),(763,134704335839346),(765,175929444237344),(767,842271545871089778),(772,120954399686688),(774,16712114290),(776,53330005327897),(778,1121528264315601077),(784,206716307046456),(785,12684034080),(788,75264524538506283131994285),(794,1585329197751590944),(805,1693419988063002680),(806,175925887369248),(808,4169432579003828797472),(811,1017928977057505394),(814,14315123789751604543522),(815,2312442301262406305528384630046738),(818,15089887040847405711394),(822,3514655),(823,3547451),(825,136905037152370),(829,842273746773524594),(835,3383583),(836,7583760416),(839,1117015865104793657),(840,3547423),(841,14647165183078376472610),(842,14794739135668052885538),(843,32989308665882),(849,1053945129424076947),(850,11031603344631304355874),(853,247724369865023502),(854,175925887434784),(855,9150666047622251733024),(856,53332488618016),(858,3547439),(859,8855419053355559501905),(863,428),(864,66526963695648),(865,1053944579600334891),(866,1067481769178652810),(867,3547447),(869,3579082731498653351962),(870,58827899101234),(872,166033839439910),(873,247606446115881701997610811420),(881,3547457),(882,9003020034147788226716),(884,15168348274),(888,80273610948709),(893,1035908187906162790),(894,420),(898,63779392602162),(899,3481935),(900,3514703),(903,3221569574),(904,56628540211214),(910,1080944184179867760),(914,4169450602750603288608),(918,127243907139973097386860582),(920,3449191),(921,136355281338483),(922,936862535235256395),(927,4169450602749730717728),(928,1441184319908610073),(930,72845344589573134576918664),(936,1053922586415644778),(938,13825605647),(940,544997684231667760),(941,66528037232672),(942,270242368740130830),(945,58830449360938),(946,4169319975818065346591),(955,7583793184),(956,6863013045421294633075),(957,100063678767134),(960,1441184320109936669),(964,7637699726526800527495),(965,1771076599854733148174),(967,8634112118189757710366),(968,62129386938385),(970,1121520564580049010),(974,1053945679448522924),(981,10551893424771143295001),(987,136904365719666),(990,136905573081145),(993,134155586986098),(995,1117025211356913779),(1002,842274297670066290),(1018,136905036890226),(1021,1053945129088532618),(1033,1117022462577901683),(1038,837749804301860922),(1039,128657021952147),(1041,927821796849270862),(1043,1080977166776803358),(1045,11437499272096421175334),(1048,1441214006856777753),(1052,1441218404903288849),(1053,74962256307208068395270259),(1056,29922832695026112912244742),(1067,9150535423447419543667),(1078,136904768422002),(1099,124257364779122),(1110,1062978718233084019),(1113,8121024568),(1118,136903963148402),(1124,86446239810705903323439126),(1129,100617461899378),(1132,1974499),(1137,1035911480870232087),(1141,270242368471695374),(1142,10551947470165694996502),(1143,1080990366620844071),(1145,287),(1146,3449209),(1150,936862535503716487),(1153,123709756686490),(1154,193520556703775),(1156,12683968544),(1157,409860003831472150),(1158,14765433011),(1159,1288072926284996630),(1160,12987624843750588809246),(1163,8486344547652093395058),(1164,12986944727088460570656),(1165,1080943081916342302),(1167,3481959),(1169,1017933924591100018),(1170,120410080764061),(1172,120960977551474),(1173,1771076599854733115406),(1174,3579028655864109285390),(1176,6510313504),(1177,1360143716006101034),(1179,175929444204576),(1185,10551947470165694996494),(1186,1058448729051603058),(1188,1360145915297792014),(1189,11142887365091176726542),(1191,61146921975065661993044060364001869858),(1193,1396182408629731366),(1194,1044962120431878259),(1196,50180425894265383714990096123265630242),(1200,15975704609030874071054),(1201,842273747041992818),(1203,102816283861146),(1204,3514721),(1209,3449143),(1210,36574286156372784414244886),(1211,981897980947316763),(1212,119860928594035),(1213,3416379),(1214,113648177664763679797084214),(1216,4026925088),(1217,1008886590141939808),(1218,111230030490276790905733150),(1221,3481903),(1223,32438814507037),(1224,66524144861216),(1225,3383607),(1227,1445686270402904086),(1228,1035951071812124711),(1229,1080987069696835665),(1239,132502694854686),(1240,9150638968851158327395),(1241,136351656124446),(1243,131951059501088),(1248,8855270421928506237040),(1250,1116994974383554617),(1251,1080964526017429616),(1252,50031738830877),(1254,1035930179346415677),(1255,1657386792527716369),(1256,416),(1258,120960037912749),(1259,1053905541636317214),(1260,113648177664727395913367582),(1261,8634112177563386011744),(1264,32989040082969),(1265,8265123215508995563547),(1266,12322933991431280402446),(1268,72543814246017075916390432),(1269,8486344548204063932530),(1270,842274297670213779),(1271,3481969),(1272,8855419042361449373723),(1273,157786428899360),(1274,96723216208173269390852128),(1275,3449203),(1276,1035947773277192231),(1277,58827899101210),(1278,9150666047629634240544),(1279,202317723697232),(1284,3416435),(1288,517973337956999210),(1291,72543149883977557050908698),(1292,70730646877534465519370282),(1293,123709018054809),(1295,1612345298024710199),(1296,109416420787241579843117086),(1298,108203325485551235583762470),(1301,1504245711217672223),(1302,123159127523343),(1305,74962256289203563610619936),(1308,1080966175620202523),(1309,131955220676623),(1311,14831853600),(1312,15033630753),(1315,517972784979566618),(1320,3416427),(1322,1747458235386396716),(1324,123708816973997),(1325,8855274878243026100282),(1327,16107307057),(1328,136349642858526),(1329,1116993324847669278),(1340,851282596235452572),(1349,15839494205),(1351,981886983817388059),(1352,927827290380279867),(1354,129207314784410),(1355,8043618185727237677083),(1356,134155519877308),(1357,14094508182),(1358,15975961310915394265102),(1364,15101026477),(1367,8634067138824709456076),(1374,960732748074450556284108587042),(1377,1612345298024603689),(1378,12987052816778052313120),(1382,8634112156672665083962),(1383,8634112154473641828406),(1385,1035929081647349928),(1386,13208413754460270772294),(1390,9187577558973266985127),(1391,11142315362309506523184),(1392,15053083657681976754216),(1396,1099010266179010764),(1397,14905446625006609326090),(1398,1085491220019650705),(1399,123708816728209),(1408,127007687368839),(1411,1666466560019808338),(1425,33853944681719847509622818),(1432,828762946549137542),(1434,1378133375638200343),(1437,13318999609771288756258),(1448,120960977158219),(1454,134156593627341),(1459,136904768413877),(1460,129207381745837),(1461,136903963140277),(1462,1058470171944526011),(1468,102816619479187),(1470,129207381631133),(1475,130306826453197),(1477,98967590600734),(1480,134156593365165),(1488,9150648031032437604531),(1500,120960038035644),(1515,136351656902713),(1517,1747451634491203618),(1522,1819509228529131554),(1523,102816485294234),(1525,120409073991837),(1534,136904230830104),(1543,8634062630277010899082),(1550,1085466478122246174),(1551,136905036882101),(1555,6510313497),(1560,1630362445917470779),(1568,8855364996965891448886),(1570,113261911916559),(1575,13208386729564038815782),(1586,103366643605651),(1587,101167352135833),(1588,132505916629165),(1598,101167352037511),(1599,131951059410974),(1604,120410617364555),(1606,15503015966),(1611,810742502202212376),(1613,927840490828922958),(1614,1035941176207327271),(1622,1008905284121591904),(1626,8486186851288941322263),(1629,27505239328229385457360910),(1630,1035926881885814886),(1631,3948013091777675517969),(1632,1117019163639873575),(1651,91284894117785883143143462),(1652,1040432681274515591),(1653,6863017558368784269427),(1661,112443752355270242096021554),(1667,767614100285683726121861111835),(1668,29922943411521552621125642),(1672,1414189110893436978),(1677,1010270902122921203043815292947),(1678,1010267275345448851108805279782),(1691,132505916776636),(1700,8855419025868774957083),(1705,32342344752912628957028366),(1709,100616455241785),(1720,1117021362931564587),(1728,1117005969499996217),(1730,129757070459037),(1731,1080962878159519856),(1734,104576031436796394391986205),(1737,13208386729564038815799),(1741,1080992565912535083),(1742,113262180384783),(1751,8486448143090188738710),(1752,127007687237782),(1777,842273747645841542),(1785,119857236893723),(1790,554660008236408864685138469000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2562095 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc54b82f300e9 0xc3436c823f112a 0x16ec44d86bf0cda 0x16fc4bb403f824e) (w 0xfe09388a1007e 0x225401f853b1139 0xfe09388a11132 0x28416680cf0f49)) (q (w 0x49c4128895007e 0x1c00e8a8f0062 0x5b426981008063 0x416186871f007f) (w 0x412087c5bb03e1 0x11944814105800e 0x416003810510c2 0xc3438f8113007d))) (q (q (w 0x240c23987e8807f 0x44c003803f08ca 0xc408981050232 0x5ac2df8d9c8063) (w 0x48635f866d007f 0x26c24b838301b1 0x219c431853b10c2 0x21ac18687750ea6)) (q (w 0xc4003886f0242 0x1694448409b803a 0x1b1431f41218b7e 0x1ed419c84b511fa) (w 0x23446b88cbf012e 0x1b2c269826b0b86 0x14170845908c6 0x49646a88a10196)))) (q (q (q (w 0x1fda083c121020d 0x66c3da833f033a 0x35c409d8cbf012e 0x22bc135810711a2) (w 0x23544508173024a 0x9bc13f41078242 0x21e2a1808704e6 0x22442e18d7101b5)) (q (w 0x3a409088d5010e 0x8fc14e82dd0d6a 0x232c450810710b2 0x1c00e88c1107e) (w 0x31a043c09b0062 0x21419d833d0162 0x5ac10d89fb02be 0x222444588851042))) (q (q (w 0x1afc14e85a50cda 0x1eb206dc5bb018f 0x41e45387cf0306 0x36e00e85bf01b5) (w 0x2224442882100fd 0x28ec2d285fb126e 0x48618687530db2 0x4962c288f302d6)) (q (w 0x74092801d018d 0xc404d808701b6 0x21540ba88aa818f 0xce42fb863c824b) (w 0xbac269845105c6 0x37417080751262 0x21c063806b053a 0xc400e80070136))))) (q (q (q (q (w 0x5dc577802a8277 0xae455849706c6 0xcf409fc2ff0a21 0x1ddc344815f0676) (w 0x55e16588a91146 0xcec19e80d901dd 0xe0c3bb868904d6 0x1ba40158157092e)) (q (w 0x1d4c16585c30a56 0x8fc35a830d0eea 0xa74336816b0276 0x36c003801d0d7e) (w 0x31c018809b010e 0xcf409f832c8057 0x1b0c344884d0676 0x170c047875b0a02))) (q (q (w 0x26c04380db000e 0xc4015829d018e 0x119406b8dae8057 0x21ac06e886710de) (w 0x2fc170881c810f 0xfc043804708ca 0x41435f829d0cda 0x1c0158031003a)) (q (w 0xd46ad8608807f 0x2a6c1ba848f072a 0x169406e889108ca 0x6cc20d4035853a) (w 0x248c023846505c2 0xd62df8034810f 0x5ac2c2812102e5 0x1a5a04dc6bf0cda)))) (q (q (q (w 0x106c5c3827d1516 0xe5404d852b07b6 0x119454d83e700ca 0x26e14e80dd0092) (w 0x26c17081b5010d 0x2a6c05f83e700ca 0xa7406e84650092 0x1c00e803f006a)) (q (w 0x21aa01ac02b0062 0x219c4e2810f0916 0xfe003801d10de 0x24a405283cd0a55) (w 0x13d424a8465050e 0x61407287f70fae 0x292032c0dd10b2 0x40c1e6859704f6))) (q (q (w 0x14ac1ca83e70672 0x12454d80bf0146 0x1942328029050e 0x1b64003802b007e) (w 0xd414e80dd061a 0x5aa003c031003a 0x60c3e0402b93e6 0x2400340318f42)) (q (w 0x15f40508348800f 0x147a01ac0330942 0x8ca01fc6b5018a 0xbe44a786930e96) (w 0xdb44f7821305fa 0x1094135868d0f16 0x28445584291286 0x20a445188831126)))))) (q (q (q (q (q (w 0x5b2024ca2d10c2 0x23b406f844d0812 0x214045868712d2 0x1f141b686d90dc2) (w 0x221442e882112ee 0x10ac219826b126e 0x12f4109814280cb 0x13543654087812e)) (q (w 0xcf4332840508b6 0x19417e82f9010e 0x217441089770f8a 0x10c4219826b110a) (w 0x12435b81390856 0x12842de85410c32 0x28ec4964049800e 0x1d3c119408793e2))) (q (q (w 0x20843e281fd12b2 0xfc6ce8091010a 0x27fc29982b30472 0x9ac16089370bf6) (w 0x23241ac83df010e 0x1b8c35a869113de 0x128448287290e46 0x32ec2d6823c810f)) (q (w 0xd64017805504d6 0x224c05088ab145a 0x150404388611106 0x16f402480350596) (w 0x9cc1b4402f800e 0x12652d885c806b 0xd64000802d1199 0x223416585410102)))) (q (q (q (w 0x99c3de806480ab 0x22f42cf84a10672 0x1543068081004a 0x22a2012c6b70092) (w 0x220c44980010b82 0x6165854110c2 0xb2c0008025010d 0x161c3e240018a82)) (q (w 0x20445e84a10672 0x12409380c90856 0x2ff2012cc410d6e 0x212c1fd83390b0e) (w 0x942be40558142 0xd2000c00100aa 0x2340cb402585de 0x16f40178000806b))) (q (q (w 0xe245154001800e 0x7d43a4844d005f 0x1c2452889190216 0x2744034871f0cda) (w 0x21a418686bf0776 0x206c433885d159a 0x2b0c079802080ab 0x149c3988a510262)) (q (w 0x208444586fd13a2 0x1c30c8889110a 0x16ec02a81270b4a 0x1c00082090b92) (w 0xa0c1c78b228043 0x19bc0488d111862 0x3cc4c0811b047e 0x226c29381311586))))) (q (q (q (q (w 0x217c2e486190b76 0x1cc44408895104a 0x274452888990dfa 0x60108001000e) (w 0x86091811f0905 0x600380010411 0x104a02ac1110319 0x1d0406f814f067a)) (q (w 0x1b6425087c50bf6 0x2084186890b05ba 0x63402a8885111a 0x15f202ac001000e) (w 0x600080550d6e 0x220a016c02d06b1 0x600080a10b4a 0x9ac28f87291209))) (q (q (w 0x21ac40d88631b3a 0x832024c5bd0092 0x4cc038825f0346 0x1de406e89c71256) (w 0x10ac0608d9b0aaa 0x24425084211336 0x1c2ba83950752 0x15c1d78a1680ab)) (q (w 0x133c51c81a300ba 0x366c38e83cf0266 0x1554244877880af 0x24402a806d08ce) (w 0x1562de85c10002 0x134c27a8a390055 0xd5c0d180228057 0xea403b85b70c7e)))) (q (q (q (w 0x10844cd842b1b0e 0x15c07c83228047 0x18fc1ab8a791472 0x78c6cd8d870b6e) (w 0x12741ca83a916ce 0x157409b4057800e 0x23ac2db8a8a80bb 0x1742af81cf096e)) (q (w 0x1b4233805704d6 0x12741ca83a90046 0x14a40f1805516ce 0x425080910b82) (w 0x8e2de8049000e 0x185431f85b71935 0xe541d484ed0093 0x127429481e3111a))) (q (q (w 0x1c2de80230b82 0xec400340238002 0x8e000802300ab 0x2c8a02bc49d0729) (w 0x17b42f9858b0562 0x13342678459076e 0x16ec4348acd00ae 0x1bf44fb881b0b92)) (q (w 0xe3c089826504c2 0x36742d2851f00bb 0x294411f881b10c6 0x1a032c00713a2) (w 0xdcc271406980ae 0xf8c38d8559184e 0xedc515801f0682 0x99413080c5099e))))))) (q (q (q (q (q (q (w 0x44c08c8123023e 0xe3c36c87090d6a 0x8fc2d283ef01f6 0x12cc034830d0d7e) (w 0x8c04880650596 0x38c2ac40658002 0x99413088b90fa6 0xfbc06280fb04d6)) (q (w 0x1ad425080910b4a 0x1c186823f0db2 0x2c1a032c065023a 0xe545ae85270302) (w 0x16ec24e83591116 0x27dc034c88910ba 0x1c4e88a510dfa 0xef414e406d8002))) (q (q (w 0xcec19e85590376 0x1f14045808505fa 0x128402c86890eee 0x1b644108885000e) (w 0x1b4446885d061a 0x402a802300ca 0x47c07182628047 0xbe417e833d0246)) (q (w 0x27a43ae878b1256 0x1f242e088a90436 0x20a42508a2d04d6 0x1c2de88ab1146) (w 0x17a02ac02310c2 0x16ec2d288a913b6 0x220c37e89f710c2 0x17c0a588aa80bf)))) (q (q (q (w 0x228c00089d114a2 0x8c44180551052 0x8e00080070762 0x15630884a10f81) (w 0x1546ce805d0b49 0x344202ac85d1086 0xa243d587d10672 0xcc25083591a6e)) (q (w 0x19bc35f866d00ae 0x1542dd8069047e 0x274452886fd13ee 0x1c00080230b7a) (w 0x215202bc18d00ab 0x211c42688170296 0x3145a8838c80bb 0x44c091811f0056))) (q (q (w 0x10742d2809104d6 0xae11f86b50a82 0x48c045833d04fd 0x9452380590eee) (w 0x222c02fc30d0db2 0xac4428821111a 0x8c02b805d0b82 0x42015c00100aa)) (q (w 0x25cc0d3882b05e2 0x2af4415405d8dfa 0x9ac29788b911de 0x1bf44b9841d0b4a) (w 0x19b401a823f0d6a 0xe041ac40358d7e 0x6143f284f516fa 0x2ba45c3863880cb))))) (q (q (q (q (w 0x17bc2f9860108b2 0x194445852700d3 0xd444487e509ea 0x15c0c2828900ba) (w 0x1bf44fb80550066 0xac29680230002 0xec4000402b800e 0x2d4201ac0070056)) (q (w 0xe141c88a2b072a 0x1edc23482a480ab 0x4240b540578b1e 0xa7433680b1055e) (w 0x17635f815f13f6 0xe2a032c3a10715 0x1b607480e7083e 0x22c145828102fd))) (q (q (w 0x1bf44b9843b05b6 0xb64156829280e3 0x12c0ec808b05b6 0x8bc17b8aea8097) (w 0x5942f2871100a2 0x552028c0e701d2 0x1a4436381510096 0x200c2bb88108097)) (q (w 0x1164644876280ef 0x21e37e89f70be6 0x23663f87551295 0x170c00482cb0111) (w 0xec404040978b76 0x10dc372402d805a 0x1ddc344833905d6 0x14c42f7409b8c1a)))) (q (q (q (w 0xb2c00840a18a6e 0xc3436c88310d12 0x23bc124882a8023 0x1b1c165801110d6) (w 0x25c2e1802d047e 0x33c01840118012 0x206c43187ff007a 0x4424c80968063)) (q (w 0xf605882d88023 0x462e085bb0021 0x201a04bc26b0ba1 0x15dc44540bf80ee) (w 0x231a060c8a9119a 0xa2c20640c781fe 0x64064c17f0d2a 0xbb406986d10462))) (q (q (w 0x7642b185670bf6 0x15fc434886b0392 0x206c4318867159a 0x1ad418686d90596) (w 0x1bf44fb8731047e 0x12843e840d38022 0x20c4468801101af 0xc3436c88cd0eb6)) (q (w 0xd6c41540db8022 0xa2436681d915be 0x4a46c289f881ff 0x253c0dd81d70b3e) (w 0x9ac34480250da2 0x3fc4638145139a 0x4bc19c833b067a 0x36c10d8a470d9a)))))) (q (q (q (q (q (w 0xb2c06982890142 0x1ad418687530db2 0x1bf44fb823f0d8e 0x7411540d38012) (w 0x36e2e280d2803b 0x200a081c02b028d 0x36c081880705ea 0x171401540db861a)) (q (w 0x34c06d88ab1022 0x4ba081c03101b7 0x12b43dc41058352 0xbb419e81cd00be) (w 0x9449b87771062 0x28430c830d0db2 0x17e37e89f70512 0xcec19e8d0900d1))) (q (q (w 0x341c091811f13e2 0x204452386cd09fe 0x17c46681771b36 0x1b1c2a081030512) (w 0x34c00e86fd13ee 0x1ad408280db0596 0x27d200ec011047e 0x7202fc8cd04d6)) (q (w 0xaf430a401d8012 0xb2c034c7b700ae 0x21ba069c01d0022 0x36e435826b1322) (w 0x167c4b4817b0ce5 0x40e2fd873f0dc2 0x1fd4269859f0e49 0x40e0818339117a)))) (q (q (q (w 0x34c29585c510ba 0x21ac008801d01b6 0x103a018c03110c2 0x273c041842f0b12) (w 0x2401840838282 0x36e23a84aa8063 0x42600382cb0455 0x171401a410b8012)) (q (w 0x42c06980110a56 0x22a410d89e8806b 0x154c43682eb006a 0x14ac018801d0b8a) (w 0xc6008810b01a6 0x42c06985c50a55 0x40c40140358022 0xd4069c8071022))) (q (q (w 0x24085801d0062 0x7600481090932 0x205416589b300e9 0x1c4038009000e) (w 0x1f6427f8aec8063 0x20e43c080358f32 0x27240a080348213 0x11242df88051006)) (q (w 0x1ad4018810902e2 0x86c186823f0db2 0x1ffc4d98815101e 0x7400380110596) (w 0xd627089308063 0x15ca084c2810da5 0x994084410b9676 0x177420582d5046a))))) (q (q (q (q (w 0x24ca084c23f0d8e 0xcc2087c21504c2 0x17742058109068a 0x742e48acd0606) (w 0x764431881b0c32 0x43c37e89f70e62 0x219c018823f0d6a 0x2432088c01110d2)) (q (w 0x4443db8057147e 0xc400882cb0a56 0x4661d882088223 0x7443085bd0221) (w 0x94c05684a88223 0x177420581d70676 0xc3436c803b1056 0x8fc36386910d6a))) (q (q (w 0x1bf44fb82890142 0x2b60188111003a 0x1b1c35a80ff01ad 0x210407940ff847e) (w 0x341c19e81d7105e 0x57c366811f0246 0x186407f88c50436 0x294411f86c70d6a)) (q (w 0x27dc14480a113a2 0xbc417784a90dfa 0x172400880ad05da 0xc400e81110076) (w 0x1fd42eb886c815b 0x1edc02b82bd0576 0x44165852b015a 0x742de8031003a)))) (q (q (q (w 0x4600480310932 0x1a24186875300fd 0x1ff200ec8510a02 0x1e22018c0070022) (w 0x32c48d803901e2 0x252450d807d100e 0x1ad421087d9039e 0x1d644c78a610e1e)) (q (w 0x9ac344821b047e 0x20543ff880f101a 0xc42e180071022 0x1a2417286d08063) (w 0x16fc004803080af 0x1ad419d80988063 0x9ac11f87770d12 0xc62e280308133))) (q (q (w 0x1a2402786b500a5 0x205c567823f0eee 0x1a442980bd109a 0x210c01886190a56) (w 0x171400886c310aa 0x16fc00887fd0b86 0x15b43b78cfa80d3 0x2b604580850a2e)) (q (w 0x1ddc02c8a090566 0x72440e80ab13a2 0x4440d8863159a 0x9c05485c30c32) (w 0x2f602380690062 0x180442083150bdd 0x73c56e81ed0e1e 0x2cc467582a90156)))))))) (q (q (q (q (q (q (q (w 0xcf4175808b010a 0x1a2407d8a090676 0x2a413589d10eee 0x1a40e18047004e) (w 0x1f62055c0bd0062 0x288419f859f1b0a 0x2ac52883390ffe 0x2a42e189d10eee)) (q (w 0x11c0348031004e 0x117c05885f28157 0x282415980ad00c2 0x217c4e8877700b2) (w 0x21ac3ff8acd0392 0x1864008881b10c6 0xe2a05ec5c30062 0x159c2a785a9073e))) (q (q (w 0x1bf439884830376 0x22c28b846b0de6 0xc343a98095010a 0xa7406f80d681ff) (w 0xc4146811f02be 0xcf407f80ee81af 0x1ddc34480fb0566 0x1ad4201801104d6)) (q (w 0x13c19040ef847e 0x31c4f8813100a6 0x22e44638d9b119a 0x1ad408280d701de) (w 0x274411f897b14a2 0x2f42e180310c32 0x346c241404f8156 0x74c50483bf0cca)))) (q (q (q (w 0x27443b182b3067a 0x86c20589810e1e 0x275c402880f04d6 0x1fe44048811101a) (w 0xc430c80bd009e 0x82027c0ab0b86 0x174387833b067a 0x1bc413587770436)) (q (w 0x1d4440e86fb034a 0x4402389230152 0x862958031004e 0x21ac2c784770135) (w 0xcb2029c52b0062 0x1ba404d8d9b13e2 0x14c29587b704fa 0x170c03480310042))) (q (q (w 0x11c04d4021809e 0x1edc37482a10366 0x14ac02780211022 0x170c0188069004e) (w 0x13e02380a88043 0xc2010c5c50041 0x16fc00480210932 0x1ff401480008043)) (q (w 0x1ff4015884a8063 0xc2029c0210022 0x200a018c0210022 0x8c05f405d8aee) (w 0x172029c0530042 0x17640388110042 0x14c01880210045 0x14e24c803180ba))))) (q (q (q (q (w 0x1ddc4f788f501b1 0x20441a386fd09d2 0xc40038815101a 0x2df41c083a280bb) (w 0x1ffa034c03109d6 0x232054c021031a 0x1d5405480fb00d2 0x14b401884bf14be)) (q (w 0x8402e83471316 0xcfc0a587d880d3 0x9ac3bb80951522 0x5dc08280a9011b) (w 0xd1c4f7898b00d2 0xce421b40698042 0x12fc05389b705d6 0x2340bb40a78062))) (q (q (w 0x262c08280a9014e 0x8402e834713de 0x139c3cc405d80d2 0x1a243c88a6100d3) (w 0x203440188110ac6 0xc40108007102a 0x297c3aa80fa811b 0x1dda053c0a90042)) (q (w 0x37cc0bb85a51522 0x2a401880a7097e 0x17602e808d0042 0x2614272854713c9) (w 0x1f6425f87550f32 0x20441358777067e 0x2a402e880d1006 0xd1c4f7898b0e0e)))) (q (q (q (w 0xc60108031011a 0x150404c821b1919 0x443ff88090ff2 0x1c4088031000e) (w 0xe4a018c00900a6 0x3c414b8c1d0e8a 0x12c4403806b0072 0x1c3fe88150062)) (q (w 0x16f401840538022 0x36a029c05300bb 0x22cc130833b0846 0x1774248893109ee) (w 0x201c3fc88150816 0x1ffc40682cd011b 0x14c53080211006 0x14e01885bd000e))) (q (q (w 0x200c3ff808d1019 0x1c0ce8a610042 0x14e02e80530332 0x200c403842d0921) (w 0x23600380210f32 0x2342588a6106c9 0x1c02987990062 0x201c562803480a7)) (q (w 0x9843cc866509ce 0x25a417d82ff04d2 0x205435f85dd1302 0x1ffc19f88090ff2) (w 0x298401080071006 0x14c3ec833f0bba 0x1382003c0070ffe 0x2400340358cca)))))) (q (q (q (q (q (w 0x212c0158028800f 0x8400880230002 0x2c8a000c0070932 0x3cc1dc86cd055a) (w 0x86c0988ac30b22 0x8b440789d71442 0xc42e484a90b76 0x20243fc87ff0c32)) (q (w 0x2744528880d1006 0x4640108347123e 0xc400380010042 0x13f2000c00900ba) (w 0xdc45f2400785f6 0x8618980008023 0x2e8200ac0150001 0x156c27a84730b32))) (q (q (w 0x409a8353124a 0xae14a80008047 0x2018c34d0001 0x89c0004053844a) (w 0x2362ff800080bb 0x204cc3270001 0xccc00040a7865e 0x2ae19a80008153)) (q (w 0x205ec3530001 0x8411040bf866e 0x36614f800081af 0x206dc3250001) (w 0xd4400040ef8446 0x3ee4f6800081e7 0x207fc6570001 0x207c00041118cf6)))) (q (q (q (w 0x4765b680008237 0x208fcb690001 0x1e54000412196d6 0x49e3fd80008247) (w 0x2094c0211669 0x2fac000412f983e 0x4ce20a80008263 0x209ac02119cd)) (q (w 0x225c0004137886a 0x4ee01086d28273 0x209fc9170001 0x2de400041418b36) (w 0x5164b180008287 0x20a8c6a30001 0x319400041558f3a 0x56614d800082af))) (q (q (w 0x20adca590001 0x53400040c38186 0x5761628000829b 0x2020c0410001) (w 0x4f4000415f8432 0x5c65548000827b 0x20b9c9eb0001 0x2f9c000417598d2)) (q (w 0x5e64a2800082ef 0x20bdc7d50001 0x378c000417d8976 0x61613680008303) (w 0x20c3c9250001 0xadc0004189860a 0x59e0b38000831b 0xa3a0c7c9670001))))) (q (q (q (q (w 0x1cc00041938042 0x14601080508003 0x12a039c0210cbd 0x84084404b8042) (w 0x8601080ac8213 0x2f40c384f501a1 0x2cc56785f2815b 0xf9a068c0e70162)) (q (w 0x2a6c05283951772 0x6564d888ca830f 0x1ff20b0c1611109 0x8c432641979322) (w 0x3941bb88468333 0xa7408980be8337 0x4c20d0c0dd0082 0x84405441a3815a))) (q (q (w 0x69e19c80a8834b 0x19b40b580170539 0x63c1bf40178d7e 0xb5447184c0831f) (w 0xd720d6c6fd12e6 0x36c05e8501031e 0x165440940db8672 0x3304179801c831f)) (q (w 0x1b440828689012a 0x262c186875304d6 0x36c0c7401d868e 0x204c120883a831f) (w 0xf1a06dc18f01b6 0x9ac36882591266 0x146028816a831f 0x76044801d011d)))) (q (q (q (w 0x1402028c0510875 0x36e00480db034e 0x63a0d3c27d0155 0x1ddc19c81a50b86) (w 0x211a0c7c3471316 0x10740c781b38b86 0x1a9409a418f84d6 0x24cc01281358462)) (q (w 0x63c40687fd03b2 0x262c08286d90b0a 0x1ddc34482b3068e 0xc343a9826b012a) (w 0x84449983fe831f 0x20c413583471316 0x36c054830d0db2 0x21a0dac7770672))) (q (q (w 0xa744248211016a 0x8406880610152 0x147c0da8acf10a6 0x282411f80db0c32) (w 0xd1c4c5810513a2 0x1ddc34482b30672 0xc343a9826b012a 0x6944994061831e)) (q (w 0xce4030880d0ffa 0xd1c4c5877704d6 0x1442e18a3a80c3 0x204441b86bf0cda) (w 0x161403088c710aa 0x3a41a2817e810f 0x15e42ee826501a2 0x43c18181090816))))))) (q (q (q (q (q (q (w 0x28244c5891f050a 0x23344e883470b9e 0x231c4778087018e 0x20dc45c881110aa) (w 0x18606d861900c2 0x21e14082ed05a9 0x16ec030c00900c1 0x39403a8106816b)) (q (w 0x20e44c882530876 0x1b6466081d905e6 0xa2c28b40db861a 0x234445a8be512a6) (w 0x16fc41041079066 0x58c084c533050a 0x24cc04881070b9e 0x21c1a3898b0bca))) (q (q (w 0x5fa083c6fd12e6 0x3a413281630a66 0x10ec388805101a2 0x21c4fb86bf0cda) (w 0x63e0d486fd12e6 0x8c446081950605 0x94420589811322 0x172408381a9031e)) (q (w 0x1bf44fb8347123e 0x5fc28b825c820f 0xb641458be501d2 0xbcc4a9899103da) (w 0x22c446588c5197a 0x36c0438107105e 0x25cc1a3898b0076 0x1c35640db8dfa)))) (q (q (q (w 0xf9440983391302 0x1b6450887630b3e 0x93c01f4007861a 0x64c2f7419584aa) (w 0xc1f186050d72 0x10ec068801f02fe 0x27dc18686d904a2 0x214c10e88170dfa)) (q (w 0x6542a6856b0aa2 0x247c567823f109a 0x54a001c851068e 0x214c0038003083a) (w 0x205c4288acf10b2 0x8440d3400381b6 0x76400382d50672 0x203c3bd841713ae))) (q (q (w 0x1fe440687fd102a 0x2d437e89730006 0x4242e7400380c2 0x1794048830f1b26) (w 0x14cc18140b583b2 0x102c2938d93021e 0x63c0488251061e 0x17240ec80b50352)) (q (w 0xd1c48f898b0c32 0xffa05ac6fd13ee 0x2d42df88890822 0xf942268a54816b) (w 0x974508876303b6 0xca06dc3471316 0xec4d740b5816a 0x18642dd80b50ffa))))) (q (q (q (q (w 0x142001c0610006 0x262c35f866d018a 0xd0468e4051868e 0x34407481f7043a) (w 0x27dc21d87110bca 0x247c0ec854d0dfa 0x1942a64061868e 0x182032c1d9143e)) (q (w 0x262c06280510a4e 0x8540854061868e 0x2d638885e503ee 0xe840fb834115c1) (w 0x173c0b1825b003e 0xe00480028213 0x762c282510039 0x74387821102ed))) (q (q (w 0x161402881d90006 0x231c3ad88ca803b 0x16b41ac401d803a 0x76001801d025e) (w 0x24dc17781350da1 0x764028c26b0eee 0x1fe4404880d1022 0x1b6400182ab003a)) (q (w 0x16141a3898b061a 0xe84036401d8066 0x364c2e7821d0217 0xd6c201809500e2) (w 0x414177805f0da2 0x1404044808f126e 0x1d4c36c80310c2a 0xd1c48f898b061a)))) (q (q (q (w 0x1854465407183b2 0x1ddc49b82f30672 0xc3436c8071118e 0xb6c05985f280e3) (w 0x1c4400c817f0516 0x364c2b3826b0da2 0x204440789d703b2 0xaac0388809101a)) (q (w 0x25cc1a3891f1316 0x1d8a038c6fd13ee 0x9541c284210e6a 0x247c5128ad50eb2) (w 0x2162047c07d068e 0xce4622808f0c2a 0x214c3bb805904d6 0x21443fe8855159e))) (q (q (w 0x740388817109a 0x764387401d8006 0xd1c4c5825880e3 0x54e2dd801c826b) (w 0x4b20b1c0e7037d 0x10ec10a821d03a2 0xd1c4c5813504b6 0x10ec07283fe82ef)) (q (w 0x94c0b18516831f 0x5dc04883108327 0x5de458882f0556 0x232c08b813b0145) (w 0x10ec0b5818f0a42 0x2f6c13282610326 0x2034462817717ca 0xc155882f1162)))))) (q (q (q (q (q (w 0x1b6435f866d003a 0x54c37e8973061a 0x149c0cc80d682ef 0xd0435386f500ca) (w 0x58c04580910452 0x12a402681a903b2 0x41c4d9404d838e 0x2ac13e82d5009a)) (q (w 0x1b6403887110422 0x25cc1a3891f061a 0x13601881d90dfa 0x167c12885bf1431) (w 0x12a409780610122 0x1862e481c70c32 0xa14145801f02fd 0x26cc2e7895305b2))) (q (q (w 0x1fe4404880f135e 0x1340308265020e 0xaac0e3817703b2 0x1bf44b9801d0006) (w 0x344241404d82a6 0x96c21d821d042a 0x27dc1a3898b026a 0x16fc62240618dfa)) (q (w 0x214442682ab00c2 0x1542030c8530ffa 0x6c17b8483003e 0x19b421d816b01a2) (w 0x27dc1a3891f0d7e 0xa142a840658dfa 0x2f94032825304a2 0x2b3c429806104c2)))) (q (q (q (w 0x205c42688510ffa 0x54c1a3891f009a 0x2400182ab003a 0xbb4168850a8007) (w 0x17ec135801d804a 0x20bc45888c7126e 0x17ec11880d6809b 0x208428b86a90da2)) (q (w 0x2142e18c9d1476 0x1b644c580e702d6 0xc341a3829d0cda 0x44c2d285bb0d7e) (w 0x2042030c5850006 0x25cc04380510b76 0xd1c37e86d91316 0x20243fc8585061a))) (q (q (w 0x186030880d03b2 0x1ff408985a50365 0x1b2030c0610006 0x1966c985cf0aca) (w 0x31c50f810b0a99 0x7641a3891f106e 0x364c08585ce80db 0x132038c88b1042)) (q (w 0x173a026c8890b7e 0x76403840ab850a 0x1960ec806480e3 0x19445a808700a1) (w 0x1c42df806d020a 0x344042804d03b2 0xa742d2801702d6 0x1ad418686d90226))))) (q (q (q (q (w 0x1cc411f86c70d22 0x32200bc6fd13ee 0x9444c8840b03f2 0x1cc46c989f70032) (w 0x21c05582150dfa 0x13611f86c703b2 0xb64145801f05ed 0x2f9405a82f312a6)) (q (w 0x21c026825b04d6 0x87411f86c70d6a 0x1cc46c983a10156 0x275c0ec85cf0dfa) (w 0x20343fc8809101e 0x5e0308003002e 0x4a4159808f19f5 0x1b6449b877704d6))) (q (q (w 0x13637e89f7061a 0x2b3c02685bf10a9 0x1694423885310a2 0x34428b876f0d76) (w 0x5ac37e89f7053a 0x8fc34880030226 0x5c3fe881700c2 0x24dc00e87768007)) (q (w 0x1714442888d05be 0x244045829d01ce 0x1ad4082830d0db2 0x6dc0dd4017847e) (w 0x2b43f2401d8e72 0x67c08a88810152 0xbb419c801d0a2e 0x24dc3ad8777004a)))) (q (q (q (w 0x1b640488885111a 0x414348830d0ea6 0x594089823f0d6a 0x146240801c809b) (w 0x150400b85c50099 0x13600185bd0006 0x9ac04388b917c9 0x97412d821d05ee)) (q (w 0x10ec07480e70d8e 0x18611f86b5018a 0x1561c2805507a9 0x158425088b313f9) (w 0x1f4c289805512aa 0xfc49b82df024a 0x73c16982d10142 0x1c2418686d900c2))) (q (q (w 0x39437e89f70d7e 0x8fc348816b0226 0x16201fc43b0b8a 0x31401f88cd116a) (w 0x1342de823f0d6a 0xbd4403403f8006 0x20c3dc87990306 0xc343a986d91062)) (q (w 0x1afc384823f0d6a 0x13601f8811101e 0xc02685c51005 0x16f4001403f807e) (w 0x9f40aa403f807e 0x170401f8032809b 0x8c09840038006 0x8fc03c83ee8047))))))))) (q (q (q (q (q (q (q (w 0x15dc41140338122 0x4741ac403f9306 0x22b2032c52d00c3 0x14c08f85af07b2) (w 0xfe0a0803f030a 0x1402e81a1087d 0xfe0a08065007e 0x227402ec2c90aad)) (q (w 0x169406f80e300c2 0x223445587d30876 0xfc45c88371476 0xc2e084a10a5a) (w 0x222403f8890807f 0xcc0828061812a 0x1ddc13586b50ea6 0x161411f830d0d12))) (q (q (w 0x1962e0803f0006 0xeac1d9837b0255 0xd8454a836300f6 0x172036c0050046) (w 0x14c0c4405d815e 0x4c02e889d00da 0x2ec065825f0226 0x22ac21d83ed0b4a)) (q (w 0x22e441b8a3b111a 0x170401f800300ca 0x9ac0198060807f 0x8fc37185fb126e) (w 0x3522029c30d0ea6 0x28ec54e816b059a 0x19b435a810500a6 0x161402286bf047e)))) (q (q (q (w 0x1704001803f0932 0xbec1a286ac807f 0x14e01f8076808b 0x1d4c03f84991029) (w 0x161418686890eee 0x203440888090ff2 0xfc02988070b82 0x14e4ea8358807f)) (q (w 0x122030c26b0065 0x208c1ac818501e6 0x162032c001072a 0x192036c821110a) (w 0x90c0064065827a 0x10c6fe81210092 0x2c0421084d31046 0xd644bc816902da))) (q (q (w 0x127403288830942 0xc01f85c7029a 0x46c6d88142801b 0x37c0cf404381ee) (w 0xacc17e801d05ee 0x1a444f785fb126e 0x3439487230dc6 0x22c03288810086)) (q (w 0x1b403e8755010a 0x18444288210f8a 0x53430c84a1093a 0xfc00185c70a82) (w 0x4ec2838880801b 0x22140e0822d0002 0x3d409b401d9042 0x33a407d8823003a))))) (q (q (q (q (w 0xc0417d82eb0f8a 0x2244344877705fe 0x152a00ec0611106 0x158c0788039006e) (w 0x1f43aa8527144a 0x16444488911466 0x58406581050296 0x51c35a87530e62)) (q (w 0x30411f830d0dfa 0xfc001800d003a 0x361c1ca8052801b 0x14a00ec18d0c2a) (w 0x1c5c6c687f30796 0xde44e88cd111a 0x44c31f82410151 0x1a443f9816b0796))) (q (q (w 0x7444e80371aa6 0x361c466888d093a 0x171c0a6818d0c2a 0x22ac51d803f0006) (w 0xd43f9401d801a 0x24c41b781a305f6 0x1c2402a848f12f2 0x994130830d0eea)) (q (w 0x37441b88b907da 0x2b142d281130876 0x150444686bf12d2 0x44c0a888d51156) (w 0x192a01ac88d0b4a 0x113432e83d305f6 0x31c065801b0026 0x9940578ac5006a)))) (q (q (q (w 0x16944b4877504c2 0xc341f6838f0876 0x233400e88d50d7e 0x20dc51d888d1156) (w 0xfc001800d1172 0x2440b782e8801b 0xc464d84b704d6 0x5c409981550672)) (q (w 0x1a440318960803b 0xfc0a6801c806b 0xfc2e38003001a 0xc040c187c4803b) (w 0x224406786890f46 0xc03088851042 0x361a00ec01d001a 0x5340b8818d0c2a))) (q (q (w 0xbac3118366806f 0x10ec06e8171026e 0x7451d85c7006e 0x3601f8003001a) (w 0x123a00ec7290c69 0x4053847b0082 0x15740d780ef0c5e 0x5745c581e70aaa)) (q (w 0x24dc19c82eb0c2a 0x10c00e86e30bf6 0x2054001814d1022 0x200c40388270d82) (w 0x1852000c00d007e 0x5340b88b8b0062 0x4001800d007e 0x29840418068803b)))))) (q (q (q (q (q (w 0x1a2435a87090ea6 0x7411f86bf061a 0xfc40788030002 0xfc2e3800d1022) (w 0x24c2006c5bd0003 0x45c26283c509be 0x17444d81a30fe2 0x1f44462838f01c6)) (q (w 0x1afc38488b51152 0x24c421384e0803b 0x68c3f784c50afa 0x1f3c071805d1132) (w 0x93c0844031914e 0x2bc293801b01b6 0xde11f86b5018a 0x7401b88b10061))) (q (q (w 0x169430c85c90942 0x8fc35a80c507de 0xcc13080910b76 0x760018001001a) (w 0x1804319804d0bdd 0x15ec13c862f0bc2 0x5d40908c9b0612 0x24c43d1842109a6)) (q (w 0x149c06789f70afa 0x2084441888b0dfa 0x16ec00e8889110a 0x126400680010006) (w 0xc62dd8000803b 0xe605880b30e09 0x4630286030021 0x232c28f8261006d)))) (q (q (q (w 0x16941f788c111a2 0x8fc35a8091018a 0x1c140088032807f 0x303c13e84590142) (w 0xe3c5628005024e 0x27dc35f896900d6 0x1ad404880c50dfa 0xce2d28113047e)) (q (w 0x120c0bf83890b9d 0x114130826501b6 0x276c3f4851f0036 0xcc45188a9114e) (w 0x24406286e30046 0x1694057823f0d6a 0x2262011c03f07de 0x147c008805d041e))) (q (q (w 0x4c093827d0142 0x1ac1c78ac5000a 0x1bf44fb86bf12d2 0x1ad404880c507de) (w 0x4e2d28113047e 0x224c05e81a501d5 0x4c45488a713c6 0x44c4e88a510046)) (q (w 0xe5a009c03f0b4a 0x4e2e480130a12 0x7c2f7860502fd 0x93c05f85cf04fa) (w 0x98413280db0422 0x147c08980af0036 0x19b411f843b02d6 0x149c37e89f70d7e))))) (q (q (q (q (w 0x94412980aa8037 0x186c0ca8c4e803f 0x9f401585ef000e 0x102c19c87c702aa) (w 0x149c00d801f1302 0x221441088911116 0x1cc44fb80131112 0xc018823f0dfa)) (q (w 0x7400680010b92 0x2b4c13b86288027 0x1e3c216827d0f32 0x201c26986010d62) (w 0x5c40ba80f31722 0x16ec25481c1088e 0x3440180030002 0x13a4488401b8026))) (q (q (w 0x176422c8aaf09a6 0x203435f896913ae 0x2b141c78010803b 0x4407688068023) (w 0x25a440a88090ff2 0x167400e88030d7e 0x3400d80310002 0x24c440340118026)) (q (w 0xce431e8a9909a6 0x7430080111302 0x4c00d800d0b3a 0x1cca008c0010062) (w 0xf842c584d30b3e 0x1fe40088805090a 0x275c407801b1012 0x200c01889d114a2)))) (q (q (q (w 0x46009800d101a 0x1c30d8255189d 0x55413e802b0f1e 0x260420583390f8e) (w 0x1fe40008011003e 0x6c40a80031012 0x1bf439889d7101e 0x4c006880d0062)) (q (w 0x2332003c5c30003 0x98413588c7006e 0x186421d816b006a 0x3635f866d047e) (w 0x4ec08a80390539 0x18040f682310a16 0x73c56e81eb0da2 0x9ac17582b302ba))) (q (q (w 0x1ad408286890eee 0x25c45c4011847e 0x1762009c5330a6a 0x180401085ef016e) (w 0xbac0ae8add0566 0x31c00f89810816 0x4c00888c7119a 0x1714082800d0116)) (q (w 0x9c30c82cb0b7e 0x1d4c11f86b5000e 0x437e89f7061a 0x1714000400d8006) (w 0x6c40ab80568023 0x1ddc19c80a70422 0x6e023804f0302 0x276c02c826b011d))))))) (q (q (q (q (q (q (w 0x229c45588a9115e 0x7618687530026 0x5c40aa802b1075 0x1bc24d809e8043) (w 0x82011c445033a 0x32c00e87770672 0x8fc35a85c3020a 0x8400f8908804f)) (q (w 0x24c01187f3073a 0x233444e87b10e3a 0x7424b8027118e 0x1d4c0a08013019e) (w 0x6c0658105061a 0x4411f86b50b86 0x6e0018001001a 0x95c10888570151))) (q (q (w 0xce463e82e3039e 0x1a243bb826b05d6 0xb8407c823f0d6a 0x9f42638126803b) (w 0x31c25a85f311fa 0x354067801d0f62 0xb8405c845908ee 0x4142e1801b000a)) (q (w 0x1bf435a877513ee 0x4008823f061a 0x42df800d0006 0x85400c810c800b) (w 0x1544368825b0aca 0xb9a006c26b0a9a 0x340e7815d059e 0x2b0c17588090ff2)))) (q (q (q (w 0x204434487770566 0x8fc35a89d70806 0x4440686fd0e62 0x40028007101e) (w 0x2400085bf0006 0x1a242bb868e8003 0x3c3e240038a0a 0x40164005993a)) (q (w 0x1c2e08088800f 0x272006c5bb1482 0x18044ec87ab193a 0x17041cb897d0b62) (w 0x1b7447a86d90d0e 0x340338009126e 0x52006c00717ae 0x36000800d0b76))) (q (q (w 0x264c62280910009 0x24dc13586d908fa 0x3e1f88806800b 0xdb410881130289) (w 0x30c00780910eca 0xc7a008c26b0002 0x29840b981670122 0x9ac008801985d6)) (q (w 0x290400a80010186 0x44c0af40118002 0x30c487816b01ba 0x406180910002) (w 0x20542b186208037 0x1a1c47a801b101a 0x13bc49b86d90dba 0x30c00a826b0032))))) (q (q (q (q (w 0x16ec2e0801109de 0x1e003800d0002 0x363e282f1108d 0xa43ef80fd1091) (w 0x12c11f40118322 0x1f24355884a8033 0x46400a826b0206 0x5200ec0910002)) (q (w 0x742de80010006 0x46403a8890803f 0x220c0068689111a 0x7e5208001003e) (w 0x160028cb50531 0x17940d682af02fd 0x1f4464b81ed0bba 0x39407487cb0f9e))) (q (q (w 0x5401d83ef01ce 0x7c2958139000a 0x2f5c0488001000e 0x10ea002ca41003a) (w 0x212c01488490336 0x404880050f7e 0x39400c40059482 0x143e288471112)) (q (w 0x1600f8a410002 0x42de800f0029 0x1ff417888031482 0x1ee2007c0050f72) (w 0x984039400b8016 0x53c4f08611035a 0x20340ec800b01c2 0x1fe45208001001e)))) (q (q (q (w 0x1ff417888071012 0x34a002c0050f72 0xfba005c0010232 0x3e000801109b6) (w 0x542de80191111 0x211c00684db0d12 0x240028001001e 0x1cc07082d8800b)) (q (w 0x16f440681ad03b2 0x2784363881104c2 0x8fc0a786890816 0xbc440487f90002) (w 0x1400487fd0f72 0x298c03a8814800b 0x201c00080d90016 0x290435f866d0036))) (q (q (w 0x12240be400b800a 0x364091851b0a56 0x23cc00d400d8002 0x4fc0f084b6801f) (w 0xe5c244815b0222 0x16f446c815901fe 0x18406140118002 0x298c344401b8002)) (q (w 0x5400d80d9001a 0x1400480010022 0x292002c00b000e 0x9f42fb84c101ba) (w 0x18fc31e81550b66 0xce4000803b0dd2 0x2e2e18004800f 0x26a006c5c50009)))))) (q (q (q (q (q (w 0x5430687c30932 0x2c006852b0dd2 0x2f5c344400b8002 0x100c06180150016) (w 0x142df8001000a 0x12c44440058012 0x2e000823f07de 0x12006c0010031)) (q (w 0x170c00140118942 0x400a40198022 0xc2c00240198032 0x1aa00ec00101b2) (w 0x235445589c102f6 0x194200fc0050002 0x32c2b1817b05d6 0x203440a882704d6))) (q (q (w 0x170400f801b100e 0x30c2018179003a 0x1ca00cc0010032 0x1cb44a985330356) (w 0x16ec00c401b83b2 0x7624d80048033 0xbcc66040198032 0x660048018803f)) (q (w 0xa010c99706d1 0x1abc00080150316 0x22c02880168007 0x16401288a105da) (w 0x14042a0875b0d12 0xc343a980130db2 0x541a3898b020a 0xe00880030002)))) (q (q (q (w 0x216436085c51881 0x16f400880031096 0x5e0a4890e8007 0x3742818099030d) (w 0x5c00f84b88047 0x18c42f040178122 0x97c2b084930202 0x844ba87550226)) (q (w 0x327444884b905ae 0x180437480171b02 0x420d827d0f86 0x119401180190a56) (w 0x14ac000841b0dd2 0xc00880890032 0x11c02d808c802f 0x4232841b002e))) (q (q (w 0x64001852b000a 0x224200bc0010052 0x230441f88a106d6 0xbcc00380a2803f) (w 0x20418686d9003e 0x7b403940078002 0x32b408789530146 0x22a44538999115e)) (q (w 0xec00388a31052 0x1b64005808901ce 0x262c37e8973061a 0x14ac0008139068e) (w 0x34087812c800f 0x9446582ed010a 0x4143ad868900b2 0x16fc00a805f0026))))) (q (q (q (w 0x1d4c36c8001000e 0x641a3898b061a 0x1e00b80110006 0x10ec1dd802f00b9) (w 0x205c622884702d6 0x2e1a38707109a 0x2c2df80cd0029 0x214442488530002)) (q (w 0x1c42586bf0cda 0x5c00880030032 0x25cc000801a8007 0x1c01e8952800f) (w 0x25cc2de880d03b2 0x105c37e826104ca 0x26cc40a822b032e 0xe00880030ffa))) (q (q (w 0x10640884007801e 0x406c800501ea 0x20440ba8b8a8017 0x319c0408577060e) (w 0x100c06c800511a6 0x201c00580010186 0x2400c8003000e 0x3a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h61 h79 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2562095 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3967 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1000 82),Z1955,Z2965⟩,⟨⟨Z309,Z4104,Z309,Z309⟩,Z1239,(R u108 (R u98 Z2158 98) 108),Z3451⟩,⟨(R Z588 u44 44),(R u32 Z1413 32),(R u126 Z2374 126),Z3670⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),Z2697,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3993,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1048,Z2011,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,Z1277,(R u108 (R u107 Z2259 107) 108),Z3500⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),(R u108 Z2472 108),Z3760⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1802 34),Z2756,Z3902⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4014,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1109 82),Z2044,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),Z2307,Z3575⟩,⟨(R Z668 u79 79),Z1506,Z2594,Z3805⟩,⟨(R u82 Z906 82),Z1874,(R u127 (R u119 Z2843 119) 127),Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 (R u23 Z1184 23) 32),(R u107 Z2091 107),Z3325⟩,⟨Z515,(R (R Z1389 u95 95) u123 123),Z2344,Z3618⟩,⟨Z723,(R u32 (R Z1627 u31 31) 32),Z2647,Z3833⟩,⟨Z951,(R u34 Z1906 34),(R Z2911 u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3973 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),Z1969,(R Z2990 u62 62)⟩,⟨⟨(R u23 Z316 23),Z4108,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1248,(R u108 (R u107 Z2200 107) 108),Z3462⟩,⟨(R u108 Z600 108),Z1429,(R u63 Z2390 63),Z3686⟩,⟨Z790,Z1765,Z2710,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1070 u87 87),Z2017,Z3112⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,Z1286,(R u108 Z2266 108),Z3524⟩,⟨Z637,Z1481,Z2511,Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 (R u98 Z1827 98) 108),(R u126 Z2781 126),Z3910⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4040,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1119 82),Z2051,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1334 82),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z693,(R Z1525 u62 62),Z2610,Z3810⟩,⟨(R u82 Z912 82),Z1881,Z2859,Z3931⟩⟩,⟨⟨⟨Z244,Z4060,Z244,Z244⟩,(R u32 (R u23 Z1190 23) 32),(R u107 Z2106 107),Z3333⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),(R u126 Z2358 126),Z3633⟩,⟨(R Z747 u31 31),(R u32 (R Z1631 u31 31) 32),Z2655,Z3840⟩,⟨(R Z965 u87 87),(R u34 Z1917 34),Z2922,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3977 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,(R Z1983 u55 55),(R u126 Z2998 126)⟩,⟨⟨(R u23 Z320 23),Z4112,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1259,(R u108 (R u107 Z2250 107) 108),Z3467⟩,⟨Z612,(R Z1446 u96 96),(R u63 Z2402 63),Z3735⟩,⟨(R u32 Z794 32),(R u107 Z1780 107),(R (R Z2726 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2025,(R u126 Z3220 126)⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),(R u108 Z2275 108),Z3540⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R u98 Z1839 98) 108),Z2789,Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4044,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1132 23),Z2055,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,Z1349,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z701,(R u126 Z1535 126),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u23 Z922 23),Z1888,(R Z2881 u55 55),Z3935⟩⟩,⟨⟨⟨Z277,Z4079,Z277,Z277⟩,(R u32 Z1199 32),(R u34 Z2122 34),Z3341⟩,⟨Z546,(R u32 Z1400 32),(R u126 Z2363 126),Z3642⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),Z2671,Z3849⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z1037 23),(R u119 Z1994 119),Z3071⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4127,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,Z1265,(R u108 (R u107 Z2255 107) 108),Z3493⟩,⟨Z621,Z1455,(R Z2458 u44 44),Z3745⟩,⟨Z814,(R u107 Z1792 107),Z2736,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z172,Z4010,Z172,Z172⟩,(R u18 Z1094 18),Z2034,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z429,Z4145,Z429,Z429⟩,(R u18 Z1306 18),(R Z2297 u61 61),Z3559⟩,⟨Z664,Z1500,(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R u18 Z894 18),Z1855,Z2802,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2064,Z3319⟩,⟨Z498,(R (R Z1366 u31 31) u59 59),Z2333,Z3614⟩,⟨Z719,(R Z1547 u96 96),(R u119 Z2633 119),Z3829⟩,⟨(R u23 Z935 23),(R Z1900 u97 97),(R u119 Z2888 119),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4093,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1227,(R u98 Z2148 98),Z3424⟩,⟨(R u107 Z558 107),(R u32 Z1406 32),Z2368,Z3661⟩,⟨Z781,(R u98 Z1736 98),Z2690,Z3861⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3969 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),Z1958,Z2968⟩,⟨⟨(R u23 Z310 23),Z4105,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1242,(R u98 Z2160 98),Z3452⟩,⟨(R Z590 u44 44),Z1423,(R u126 Z2375 126),Z3680⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2699,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,Z2013,(R (R Z3095 u44 44) u59 59)⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,Z1280,(R u108 Z2261 108),Z3505⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3761⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1811 34),Z2757,Z3906⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4034,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),Z2045,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),Z2309,Z3577⟩,⟨(R Z670 u79 79),Z1508,Z2597,Z3806⟩,⟨(R u82 Z907 82),Z1875,(R u127 (R u119 Z2846 119) 127),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4057,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1186 23),(R u107 Z2093 107),Z3327⟩,⟨Z517,(R (R Z1390 u95 95) u123 123),(R Z2354 u62 62),Z3619⟩,⟨Z729,(R u32 (R Z1628 u31 31) 32),Z2652,Z3835⟩,⟨Z952,(R u34 Z1910 34),Z2912,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3974 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),Z1971,(R Z2991 u62 62)⟩,⟨⟨(R u23 Z317 23),Z4109,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1251,(R u108 (R u107 Z2205 107) 108),Z3463⟩,⟨(R u108 Z604 108),Z1430,(R u63 Z2392 63),Z3688⟩,⟨(R u32 Z791 32),(R Z1768 u43 43),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u87 87),Z2019,(R u108 Z3113 108)⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,Z1288,(R u108 Z2267 108),Z3536⟩,⟨Z638,Z1490,(R Z2537 u97 97),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 (R u98 Z1836 98) 108),Z2782,Z3911⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4041,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),Z2052,(R u63 Z3270 63)⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,Z1341,(R Z2324 u111 111),Z3591⟩,⟨Z694,Z1532,(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R u82 Z914 82),Z1882,Z2872,Z3932⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,(R u32 (R u23 Z1191 23) 32),Z2109,Z3335⟩,⟨(R Z536 u43 43),Z1394,Z2359,Z3635⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1663 1) 34),Z2656,Z3841⟩,⟨(R Z966 u87 87),(R u34 Z1922 34),Z2932,Z3953⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3978 u79 79),Z88,Z88⟩,(R u23 Z1025 23),(R Z1984 u55 55),(R u126 Z3003 126)⟩,⟨⟨Z330,Z4124,Z330,Z330⟩,Z1260,(R u108 (R u107 Z2252 107) 108),Z3488⟩,⟨Z618,Z1447,Z2435,Z3738⟩,⟨Z795,(R u107 Z1781 107),(R u119 Z2729 119),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),Z2028,(R u126 Z3221 126)⟩,⟨⟨(R u1 Z421 1),Z4142,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2276,Z3542⟩,⟨Z653,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R u98 Z1840 98) 108),(R u126 Z2793 126),Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4045,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1135 23),Z2056,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,Z1355,Z2329,Z3602⟩,⟨Z702,(R u126 Z1536 126),(R u119 Z2621 119),Z3826⟩,⟨(R u23 Z924 23),Z1892,(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,(R u32 Z1200 32),(R u34 Z2125 34),Z3372⟩,⟨(R u107 Z547 107),(R u32 Z1401 32),Z2364,Z3644⟩,⟨Z778,(R u34 Z1726 34),Z2673,Z3854⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1038 23),(R u119 Z1996 119),Z3086⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,Z1268,(R u108 (R u107 Z2256 107) 108),Z3495⟩,⟨Z622,Z1464,Z2459,Z3749⟩,⟨Z816,(R Z1795 u97 97),(R u119 Z2739 119),Z3898⟩⟩,⟨⟨⟨Z174,Z4011,Z174,Z174⟩,(R u82 Z1103 82),Z2039,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),(R Z2299 u61 61),Z3560⟩,⟨(R Z665 u79 79),(R u32 Z1501 32),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R u127 (R u119 Z2834 119) 127),Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4051,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2070,Z3321⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u59 59),Z2336,Z3615⟩,⟨Z720,(R u32 Z1617 32),Z2636,Z3830⟩,⟨(R u23 Z936 23),(R Z1901 u97 97),(R u119 Z2889 119),Z3941⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4095,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1230 u87 87) u96 96),(R u98 Z2151 98),Z3427⟩,⟨(R Z559 u79 79),(R u32 Z1407 32),(R u126 Z2369 126),Z3663⟩,⟨Z782,(R u98 Z1737 98),Z2691,Z3862⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3971 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),Z1959,Z2969⟩,⟨⟨(R u23 Z314 23),Z4106,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1245,(R u98 Z2163 98),Z3456⟩,⟨Z593,Z1424,Z2377,Z3682⟩,⟨(R u32 Z787 32),Z1746,Z2700,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1058,Z2014,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,Z1282,(R u108 Z2262 108),Z3517⟩,⟨Z633,Z1478,Z2488,Z3762⟩,⟨Z830,(R Z1824 u44 44),(R Z2778 u62 62),Z3908⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4036,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1114 82),Z2046,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),Z2311,Z3578⟩,⟨Z671,(R u32 Z1512 32),Z2598,Z3808⟩,⟨(R u82 Z909 82),Z1877,(R u127 (R u119 Z2849 119) 127),Z3928⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4058,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 (R u23 Z1187 23) 32),(R u107 Z2102 107),Z3328⟩,⟨Z518,(R Z1391 u123 123),Z2356,Z3620⟩,⟨Z735,(R u32 (R Z1629 u31 31) 32),Z2653,Z3837⟩,⟨Z953,(R u34 Z1911 34),Z2920,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3975 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R Z1979 u55 55),(R u126 Z2992 126)⟩,⟨⟨Z318,Z4110,Z318,Z318⟩,Z1254,(R u107 Z2211 107),Z3464⟩,⟨(R u108 Z606 108),(R Z1441 u96 96),(R u63 Z2396 63),Z3689⟩,⟨Z792,(R Z1770 u43 43),(R (R Z2722 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2020,(R u108 Z3117 108)⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1290 18),(R u108 Z2268 108),Z3538⟩,⟨Z650,(R Z1494 u95 95),(R Z2538 u97 97),Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u126 Z2787 126),Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4042,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,Z2053,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,Z1343,(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z697,(R u126 Z1533 126),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,Z2878,Z3933⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4062,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u23 Z1192 23),(R Z2115 u97 97),Z3337⟩,⟨Z541,(R u32 Z1395 32),(R u126 Z2361 126),Z3639⟩,⟨(R Z749 u31 31),(R u34 (R u1 Z1666 1) 34),Z2665,Z3847⟩,⟨Z970,(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3979 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1027 23),Z1985,(R u126 Z3004 126)⟩,⟨⟨Z333,Z4125,Z333,Z333⟩,Z1262,(R u108 (R u107 Z2253 107) 108),Z3489⟩,⟨Z619,Z1452,Z2450,Z3739⟩,⟨(R u32 Z796 32),(R u107 Z1789 107),(R u119 Z2730 119),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z2029,(R u126 Z3222 126)⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2281,Z3543⟩,⟨Z654,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R u126 Z2794 126),Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1141 23),Z2057,Z3317⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,(R (R Z1363 u31 31) u59 59),Z2330,Z3603⟩,⟨Z706,(R u126 Z1545 126),(R u119 Z2627 119),Z3827⟩,⟨Z926,Z1893,(R Z2884 u55 55),Z3937⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,(R u32 Z1202 32),(R u34 Z2134 34),Z3399⟩,⟨(R u107 Z548 107),Z1403,(R u126 Z2365 126),Z3651⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),Z2681,Z3858⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),Z2946,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z1039 23),(R u119 Z2000 119),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z377,Z4129,Z377,Z377⟩,Z1273,(R u108 (R u107 Z2257 107) 108),Z3496⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),(R Z2460 u44 44),Z3756⟩,⟨Z818,Z1799,(R Z2751 u125 125),Z3899⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,(R u82 Z1107 82),Z2041,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),(R Z2300 u61 61),Z3572⟩,⟨(R Z666 u79 79),(R u32 Z1502 32),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u82 Z901 82),Z1868,(R u127 (R u119 Z2837 119) 127),Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4053,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2074,Z3323⟩,⟨Z512,Z1370,Z2338,Z3616⟩,⟨Z721,(R u32 Z1618 32),(R u119 Z2639 119),Z3831⟩,⟨Z937,(R Z1903 u97 97),(R u119 Z2892 119),Z3942⟩⟩,⟨⟨⟨Z300,Z4097,Z300,Z300⟩,Z1235,(R u108 (R u98 Z2154 98) 108),Z3434⟩,⟨Z565,(R u32 Z1411 32),Z2370,Z3665⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),Z2694,Z3863⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3972 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),Z1962,Z2981⟩,⟨⟨Z315,Z4107,Z315,Z315⟩,Z1247,(R u108 (R u107 Z2198 107) 108),Z3460⟩,⟨(R u108 Z595 108),Z1428,(R u63 Z2385 63),Z3684⟩,⟨(R u32 Z789 32),Z1752,Z2707,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,Z2016,(R u108 Z3111 108)⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,Z1285,(R u108 Z2265 108),Z3521⟩,⟨Z634,Z1479,Z2499,Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R Z2779 u62 62),Z3909⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,(R u82 Z1115 82),Z2047,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),Z2320,Z3579⟩,⟨Z690,(R u32 Z1514 32),Z2604,Z3809⟩,⟨(R u82 Z910 82),Z1880,(R u119 (R Z2855 u87 87) 119),Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4059,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1189 23),(R u107 Z2103 107),Z3331⟩,⟨Z524,(R (R Z1392 u95 95) u123 123),Z2357,Z3632⟩,⟨(R Z745 u31 31),(R u32 (R Z1630 u31 31) 32),Z2654,Z3839⟩,⟨Z963,(R u34 Z1916 34),Z2921,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3976 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R Z1982 u55 55),(R u126 Z2997 126)⟩,⟨⟨(R u23 Z319 23),Z4111,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1256,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3465⟩,⟨(R u108 Z611 108),(R Z1442 u96 96),(R u63 Z2398 63),Z3733⟩,⟨(R u32 Z793 32),(R u107 Z1777 107),(R (R Z2724 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z2021,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R u108 Z2269 108),Z3539⟩,⟨Z651,(R (R Z1495 u95 95) u125 125),(R Z2539 u97 97),Z3786⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R u126 Z2788 126),Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4043,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1130 23),Z2054,(R u63 Z3272 63)⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,Z1344,(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z700,Z1534,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z917,Z1887,(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨Z275,Z4063,Z275,Z275⟩,(R u32 Z1197 32),Z2117,Z3339⟩,⟨(R u107 Z542 107),(R u32 Z1399 32),Z2362,Z3641⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1668 1) 34),Z2670,Z3848⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,(R u119 Z1987 119),Z3015⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4126,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1264,(R u108 (R u107 Z2254 107) 108),Z3491⟩,⟨Z620,Z1453,(R Z2456 u44 44),Z3741⟩,⟨(R u32 Z797 32),(R u107 Z1790 107),Z2732,Z3896⟩⟩,⟨⟨⟨Z139,Z4009,Z139,Z139⟩,(R u18 Z1089 18),Z2031,(R u126 Z3223 126)⟩,⟨⟨(R u1 Z426 1),Z4144,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1305 18),Z2285,Z3553⟩,⟨Z663,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R u18 Z890 18),Z1852,(R u126 Z2799 126),Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4047,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2059,Z3318⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),Z2331,Z3613⟩,⟨Z718,(R u126 Z1546 126),(R u119 Z2632 119),Z3828⟩,⟨(R u23 Z934 23),Z1898,(R u119 Z2886 119),Z3938⟩⟩,⟨⟨⟨Z289,Z4091,Z289,Z289⟩,Z1224,(R u108 (R u98 Z2145 98) 108),Z3408⟩,⟨(R u107 Z554 107),Z1404,(R u126 Z2367 126),Z3652⟩,⟨(R u32 Z780 32),(R u98 Z1735 98),Z2682,Z3860⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2948,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R Z2006 u111 111),(R Z3093 u59 59)⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,Z1274,(R u108 (R u107 Z2258 107) 108),Z3498⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),(R Z2461 u44 44),Z3758⟩,⟨Z821,(R u34 Z1800 34),Z2753,Z3901⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,(R u82 Z1108 82),Z2042,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),(R Z2302 u61 61),Z3574⟩,⟨(R Z667 u79 79),(R u32 Z1503 32),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u82 Z903 82),Z1872,(R u127 (R u119 Z2840 119) 127),Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,Z2083,Z3324⟩,⟨Z513,Z1381,Z2342,Z3617⟩,⟨Z722,(R u32 Z1623 32),(R Z2644 u123 123),Z3832⟩,⟨Z941,Z1905,Z2898,Z3944⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4099,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1236,(R u108 (R u98 Z2157 98) 108),Z3439⟩,⟨Z579,(R u32 Z1412 32),(R u126 Z2371 126),Z3668⟩,⟨Z784,(R u98 Z1740 98),Z2696,Z3864⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),(R Z3965 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
