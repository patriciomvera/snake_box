import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1982578) (lf 141838208024582) (lf 141838208024582)) (lf 11879702695) (lf 63227757764691) (lf 1135043461982863572)) (node (lf 11745222791) (lf 16443187381) (lf 123709622509781) (lf 3408153)) (node (lf 14698111123) (lf 103366643761306) (lf 6376087639) (lf 3359067)) (node (lf 3825541159) (lf 127008023060679) (lf 15772246187) (lf 102264245534736))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 1744981) (lf 136905574121656)) (node (lf 10134659219) (lf 100617327796375) (lf 12765570287955624935450) (lf 3244331)) (node (lf 990895282651873420) (lf 95509714830349899516968988) (lf 194620672491619) (lf 3424615)) (node (lf 32438747504683) (lf 14564335817) (lf 138554371571884) (lf 119857237147676))) (node (node (lf 1812062219) (lf 32439150206995) (lf 52232775721043) (lf 139104060407996)) (node (lf 1237015) (lf 66524816023605) (lf 68725718605909) (lf 3359035)) (node (lf 6509830161) (lf 7084401006900703232156) (lf 128108608643239) (lf 3539313)) (node (lf 129205167055019) (lf 128656552321162) (lf 1666395641519816786) (lf 1490998))) (node (node (lf 24740957921293) (lf 1089971177462849682) (lf 972895731106496662) (lf 3195139)) (node (lf 10330573028833030750228) (lf 1116998273120764072) (lf 139103053766813) (lf 3178821)) (node (lf 10846928735012546469894) (lf 106115490054320) (lf 136904835915945) (lf 3219847)) (node (lf 12685025453) (lf 14832738445) (lf 66528306159669) (lf 136351925076026)))) (node (node (node (node (lf 9799024774) (lf 123159664394326) (lf 9799024774) (lf 9799024774)) (lf 11745452175) (lf 12470404365078758055954) (lf 1135043461982617780)) (node (lf 792713258540826760) (lf 9002857885867424759956) (lf 136903762043081) (lf 3391773)) (node (lf 120409073868947) (lf 35738222026805) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 11879653543) (lf 126457260597382) (lf 8389501035) (lf 119856431841296))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 97318524526737) (lf 6241853525) (lf 68727329366109)) (node (lf 10403111059) (lf 101167352037526) (lf 121510733373595) (lf 3440943)) (node (lf 10335993998) (lf 139101174472891) (lf 15705358563) (lf 3359083)) (node (lf 32438747488267) (lf 14564270217) (lf 15705358510) (lf 133051376877596))) (node (node (lf 5033385995) (lf 11289920813158069854226) (lf 48934106488855) (lf 8658067577)) (node (lf 47832446984211) (lf 8120639529) (lf 68725987057741) (lf 3506491)) (node (lf 434217) (lf 9298010295745849426076) (lf 15504007335) (lf 3277173)) (node (lf 1053937981860438154) (lf 7315497035) (lf 134706483716307) (lf 128655075131446))) (node (node (lf 918820095555379338) (lf 3825639475) (lf 53332287348821) (lf 3326211)) (node (lf 32437539397643) (lf 32439015923739) (lf 123709890863261) (lf 3342661)) (node (lf 96218610196615) (lf 12953518256) (lf 1925227) (lf 3506557)) (node (lf 15906349229) (lf 5436448785) (lf 68727597867061) (lf 119859653066816)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 35737416622125) (lf 133605361361107) (lf 13872528070710125199448)) (node (lf 936845489248239752) (lf 30239992635415) (lf 1117015867454570708) (lf 3260709)) (node (lf 33537319477275) (lf 68723570860085) (lf 123709890961617) (lf 3473761)) (node (lf 12416589993) (lf 5973286983) (lf 8389501005) (lf 133050571571216))) (node (node (node (lf 1140924423) (lf 138553901154406) (lf 1140924423) (lf 1140924423)) (lf 106114751766673) (lf 14832804051) (lf 14020102025498824769596)) (node (lf 14161240211) (lf 66524279136309) (lf 120960977617050) (lf 3277107)) (node (lf 10335993998) (lf 139100906021037) (lf 57731273482279) (lf 3342701)) (node (lf 10994520702001000833034) (lf 58829979623499) (lf 7047094321) (lf 105564793733166))) (node (node (lf 13624254603) (lf 133602945179827) (lf 12617996333166656897094) (lf 1056889)) (node (lf 118209782145171) (lf 136902151184567) (lf 123709890978005) (lf 3350935)) (node (lf 1482925) (lf 35738222010401) (lf 1908841) (lf 3375481)) (node (lf 4094009387) (lf 14027432139) (lf 134156727894226) (lf 105565599039546))) (node (node (lf 25839664226315) (lf 7852204085) (lf 6510288983) (lf 3482023)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3162443)) (node (lf 127005875364007) (lf 1745097) (lf 1630362445917274154) (lf 3408255)) (node (lf 26941189349415) (lf 123709085556881) (lf 13724936103172250435636) (lf 133053792796736)))) (node (node (node (node (lf 79187223900077411688054791) (lf 128657491050586) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 35737416622097) (lf 133605361344659) (lf 136905641238745)) (node (lf 5570224147) (lf 1396146124410372118) (lf 51133398278219) (lf 3211559)) (node (lf 121508719730843) (lf 68723839311925) (lf 15101264080) (lf 3162467)) (node (lf 15637881001) (lf 14027399367) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 92918464454791) (lf 136355683172466) (lf 92918464454791) (lf 92918464454791)) (lf 864788446912512144) (lf 14564368533) (lf 139104127525053)) (node (lf 3557007381) (lf 3825655849) (lf 53332555817045) (lf 3408183)) (node (lf 35736342732817) (lf 106115557073053) (lf 1612345848116068390) (lf 3441009)) (node (lf 102815948431499) (lf 129207314784459) (lf 1657395038596497456) (lf 136351119769646))) (node (node (lf 11476885643) (lf 133602945163411) (lf 119311441649815) (lf 1056833)) (node (lf 118209782145159) (lf 864792845495992488) (lf 139103053766869) (lf 3473729)) (node (lf 56628540153895) (lf 11806492703664571351072) (lf 8121032777) (lf 3473785)) (node (lf 7315365933) (lf 14832771277) (lf 1099011914909499570) (lf 123157785346106))) (node (node (lf 9731956871) (lf 12685058227) (lf 8120901717) (lf 3490055)) (node (lf 14698127515) (lf 102816351084699) (lf 9298154428528259072156) (lf 3359063)) (node (lf 1035923583082487942) (lf 56629748359175) (lf 15906726059) (lf 3539327)) (node (lf 1360113478899384334) (lf 123159329734800) (lf 139104664576213) (lf 1785946))))) (node (node (node (node (node (lf 1138823) (lf 2031736) (lf 1138823) (lf 1138823)) (lf 11879702671) (lf 63228026216531) (lf 1135043461982863540)) (node (lf 783705509597364358) (lf 12685058197) (lf 136903762043093) (lf 3424537)) (node (lf 12550627467) (lf 846779546229620890) (lf 1843297) (lf 3391835)) (node (lf 7046766631) (lf 118210990497927) (lf 129207851638955) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 128657893703776) (lf 10134610055) (lf 10134610055)) (lf 4362477609) (lf 5973385299) (lf 136905573990584)) (node (lf 10403094675) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3309867)) (node (lf 990895282651824268) (lf 106115557187765) (lf 194621209362531) (lf 3457383)) (node (lf 58827026571307) (lf 15638077641) (lf 1925351) (lf 123155772080156))) (node (node (lf 2885804043) (lf 32439284424723) (lf 48934106587159) (lf 1139544861982818492)) (node (lf 3691175955) (lf 4362543145) (lf 68725718605853) (lf 3391803)) (node (lf 6510092321) (lf 9298023808194401697964) (lf 15638257863) (lf 3359091)) (node (lf 129205167022219) (lf 1679437) (lf 1666395641519816754) (lf 119858981978166))) (node (node (lf 112709673787531) (lf 1089973376486105234) (lf 118761685827734) (lf 3285391)) (node (lf 10330573028833030750216) (lf 1531963) (lf 139103322218709) (lf 3195205)) (node (lf 10847144907794660253702) (lf 106115490054320) (lf 136904835670185) (lf 3375485)) (node (lf 11879686285) (lf 15906480269) (lf 68727329415253) (lf 138550948364346)))) (node (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 120410953392339) (lf 2039929)) (node (lf 936828446616682632) (lf 1499191) (lf 136904298930389) (lf 3178789)) (node (lf 120409073868939) (lf 35738222026797) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 12416524455) (lf 126458200121478) (lf 7315742797) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 7852466261) (lf 68727329235005)) (node (lf 12013723795) (lf 100617260679318) (lf 120410684874907) (lf 3457327)) (node (lf 1261718) (lf 103916399665309) (lf 16242229475) (lf 3391851)) (node (lf 58827831894059) (lf 15638012041) (lf 7315726417) (lf 136349911810076))) (node (node (lf 5033517067) (lf 11289920815357093109778) (lf 52232641470487) (lf 1056893)) (node (lf 47832446984199) (lf 106115288719541) (lf 68725987057693) (lf 3522875)) (node (lf 160532187676712) (lf 9298023808193998979228) (lf 127008828350631) (lf 3309941)) (node (lf 1053944578930204810) (lf 6241787981) (lf 134706483716275) (lf 133053121708086))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 66526426882133) (lf 3350935)) (node (lf 50029725442059) (lf 1414163272303001642) (lf 139103322218653) (lf 3162439)) (node (lf 100616656707719) (lf 630857) (lf 59930564976683) (lf 3539325)) (node (lf 15906218125) (lf 6510223433) (lf 66528305913909) (lf 123158187999296)))) (node (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 3288719405) (lf 133605361377491) (lf 13872528070710125199416)) (node (lf 1204243) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3309861)) (node (lf 51131384602653) (lf 33539064438813) (lf 123709823844560) (lf 3490145)) (node (lf 11879653513) (lf 5973352521) (lf 8389500973) (lf 136349106503696))) (node (node (node (lf 2751602697) (lf 133056611369066) (lf 2751602697) (lf 2751602697)) (lf 106114751733905) (lf 16443416787) (lf 14020102025498287898684)) (node (lf 14161436819) (lf 35737953558569) (lf 120960977551514) (lf 3309875)) (node (lf 2214830097) (lf 139100906021021) (lf 57731273252903) (lf 3285391)) (node (lf 10994736874783114616842) (lf 58829979607051) (lf 1657395038865129552) (lf 1425454))) (node (node (lf 10403045515) (lf 133603213615283) (lf 12617996333166656897046) (lf 8658034785)) (node (lf 12282159239) (lf 136901614297257) (lf 123709890977997) (lf 3375425)) (node (lf 12081004712) (lf 35738221944865) (lf 8121032807) (lf 3408249)) (node (lf 7315234859) (lf 14832738507) (lf 134156727894194) (lf 1523770))) (node (node (lf 25839664226311) (lf 7852236853) (lf 66526426882121) (lf 3514795)) (node (lf 10537361555) (lf 103916399648939) (lf 8265136760400524181660) (lf 3244363)) (node (lf 127005875298439) (lf 1745101) (lf 1630361895557480490) (lf 3441023)) (node (lf 25841409253391) (lf 123709085524113) (lf 139104933028083) (lf 136352327729216)))) (node (node (node (node (lf 9597689991) (lf 133055537627226) (lf 9597689991) (lf 9597689991)) (lf 4362477615) (lf 981902380739747986) (lf 136905641107641)) (node (lf 3422773267) (lf 101717107957927) (lf 51133398278171) (lf 3309863)) (node (lf 846763051944411276) (lf 68723839311917) (lf 123709823844560) (lf 3309923)) (node (lf 15637749897) (lf 14564270279) (lf 139104127393965) (lf 105563585773596))) (node (node (node (lf 110512261177481) (lf 138554706460786) (lf 110512261177481) (lf 110512261177481)) (lf 1466419) (lf 16443482325) (lf 139104597410012)) (node (lf 5704491029) (lf 66524279136297) (lf 53332555817037) (lf 3424567)) (node (lf 53328528777233) (lf 139101174472877) (lf 1612345298024710182) (lf 3457393)) (node (lf 129205167038635) (lf 120410282221707) (lf 1990771) (lf 138550143057966))) (node (node (lf 13624369291) (lf 133603213598867) (lf 118761685926086) (lf 8657838145)) (node (lf 963870385950048390) (lf 1116998273120780468) (lf 121510733455517) (lf 3506497)) (node (lf 30239724199943) (lf 11806492703664571285536) (lf 8121032745) (lf 3506553)) (node (lf 11879686315) (lf 15906513101) (lf 133605831098546) (lf 126456320278586))) (node (node (lf 96216999387271) (lf 16443154611) (lf 66526963769417) (lf 3162383)) (node (lf 102814874558611) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3408215)) (node (lf 1035927981128999046) (lf 56630687883271) (lf 130307900334251) (lf 85771570872336)) (node (lf 1360112928808026126) (lf 123159329702032) (lf 139104664576181) (lf 1835104))))) (node (node (node (node (node (lf 1204359) (lf 2064508) (lf 1204359) (lf 1204359)) (lf 96218744414351) (lf 50033618214931) (lf 1117027414004367540)) (node (lf 114908697059469) (lf 16443220149) (lf 123709622509769) (lf 3490073)) (node (lf 14698111115) (lf 102816283967642) (lf 53332555800657) (lf 3440987)) (node (lf 3825606697) (lf 127008023044231) (lf 1062978719843958954) (lf 1179664))) (node (node (node (lf 11208351879) (lf 133055940280416) (lf 11208351879) (lf 11208351879)) (lf 4362477585) (lf 6241820755) (lf 136904768684216)) (node (lf 12013707411) (lf 101167352135846) (lf 121510733439179) (lf 3359023)) (node (lf 10403111055) (lf 106115557187757) (lf 194621209395299) (lf 3309929)) (node (lf 32438613270539) (lf 14027399305) (lf 1925295) (lf 126454307012636))) (node (node (lf 5033287691) (lf 63225878470707) (lf 52232775721031) (lf 1056863)) (node (lf 3691175943) (lf 66524816023593) (lf 68725987057749) (lf 3440955)) (node (lf 53330676293649) (lf 9298023808194401697948) (lf 15638257831) (lf 3391859)) (node (lf 837765199746654346) (lf 5436448843) (lf 1666395641519685682) (lf 123157516910646))) (node (node (lf 95118293049483) (lf 1089973376620322962) (lf 118211594469526) (lf 3293443)) (node (lf 1269787) (lf 33539064487979) (lf 123709890928797) (lf 3227973)) (node (lf 10847144912192706764806) (lf 12953551032) (lf 128108541313192) (lf 3391869)) (node (lf 15906250925) (lf 1712209) (lf 68727329415221) (lf 1572928)))) (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 133605092925651) (lf 66528306077753)) (node (lf 936845489248256140) (lf 31339772796967) (lf 136904298930377) (lf 3195173)) (node (lf 8043618171440365453450) (lf 35738222026781) (lf 106390194929471084095471648) (lf 3408225)) (node (lf 11342766217) (lf 1646665) (lf 7315742765) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 133056342933606) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 7852499029) (lf 14020102025498824900700)) (node (lf 14161207443) (lf 1515577) (lf 120960977617098) (lf 3522863)) (node (lf 1261710) (lf 139100906021045) (lf 16242262243) (lf 3457387)) (node (lf 58827026554891) (lf 8560262142083443769480) (lf 7315726385) (lf 138548935098396))) (node (node (lf 9597722763) (lf 102816619602099) (lf 47834326425623) (lf 8658067553)) (node (lf 12282159251) (lf 136901614297269) (lf 68725718556701) (lf 3309885)) (node (lf 1417385) (lf 1581121) (lf 15503777959) (lf 3342709)) (node (lf 1417261) (lf 7315529805) (lf 134706483585203) (lf 136351656640566))) (node (node (lf 918828892453707914) (lf 7852171315) (lf 53332287348809) (lf 3416479)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 139103053717661) (lf 3211591)) (node (lf 127005875314855) (lf 178126521466952) (lf 1630362445917470794) (lf 3359103)) (node (lf 8707709976289488486540) (lf 5436416017) (lf 13724918087124272185396) (lf 126456722931776)))) (node (node (node (node (lf 4764917767) (lf 123159932829786) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 120410953375891) (lf 13872528070710125068344)) (node (lf 1812127763) (lf 1396146674501828630) (lf 1117015867454570696) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 15101296856) (lf 3514795)) (node (lf 15637815465) (lf 7047094345) (lf 13429788191944845393964) (lf 138548129792016))) (node (node (node (lf 4899086345) (lf 136355146301546) (lf 4899086345) (lf 4899086345)) (lf 797232803100295312) (lf 14832836821) (lf 139104664527069)) (node (lf 1946329107) (lf 4362543159) (lf 120410617757850) (lf 3391797)) (node (lf 4362346525) (lf 106115557138589) (lf 1612345848116297798) (lf 3375473)) (node (lf 10994736881380184383498) (lf 1486237360156401674) (lf 1657395038865129520) (lf 119858445107246))) (node (node (lf 11476787339) (lf 102816619585683) (lf 119311441748167) (lf 8658034753)) (node (lf 14429642887) (lf 136902151184565) (lf 139103322218715) (lf 3408193)) (node (lf 1368103) (lf 35737953509409) (lf 7047274569) (lf 3424633)) (node (lf 4094042157) (lf 15906480331) (lf 134156727763122) (lf 117660227125306))) (node (node (lf 1215980696489771014) (lf 93091568025198314593337364) (lf 8120901719) (lf 3547567)) (node (lf 10537361547) (lf 103916399648923) (lf 9298167940976811344028) (lf 3342667)) (node (lf 819750800968704134) (lf 14228750536) (lf 15906726115) (lf 3473791)) (node (lf 1360113478899417126) (lf 123159329734856) (lf 136905641320661) (lf 138551351017536)))) (node (node (node (node (lf 10134560903) (lf 136354072559706) (lf 10134560903) (lf 10134560903)) (lf 3288719377) (lf 1089988771796639890) (lf 136904835801273)) (node (lf 5570256915) (lf 101717107957911) (lf 12765570287955625001034) (lf 3326247)) (node (lf 990878240020267148) (lf 68723839311901) (lf 1859683) (lf 3342691)) (node (lf 8560118009301034123400) (lf 15638012103) (lf 138554371817676) (lf 1277980))) (node (node (node (lf 109962438189190) (lf 138555109113976) (lf 109962438189190) (lf 109962438189190)) (lf 32439284441139) (lf 14832803989) (lf 139104597409980)) (node (lf 116558702747794) (lf 8120639543) (lf 68725987057755) (lf 3506487)) (node (lf 53330676293661) (lf 139101174472861) (lf 15638257891) (lf 3482023)) (node (lf 129204227498123) (lf 129207314768011) (lf 64329148555315) (lf 102266795671606))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 972895731106496662) (lf 3162371)) (node (lf 5972959255) (lf 1116994424628740264) (lf 139103053766861) (lf 3522881)) (node (lf 56628540203047) (lf 11806492703664302850080) (lf 13282196222757367775272) (lf 3539321)) (node (lf 12684992683) (lf 14027432077) (lf 2007157) (lf 128655343566906))) (node (node (lf 11745239183) (lf 12685090997) (lf 8120967257) (lf 3211535)) (node (lf 102814874558603) (lf 103366643826858) (lf 6510338139) (lf 3424599)) (node (lf 1384489) (lf 1468220762355195910) (lf 15772442827) (lf 95667175669776)) (node (lf 97318524510375) (lf 1728595) (lf 139104933028053) (lf 1884262))))) (node (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 11745452199) (lf 63227757748243) (lf 1135041812513849524)) (node (lf 114910844559503) (lf 16443154581) (lf 136904298930391) (lf 3375389)) (node (lf 14698373275) (lf 1548349) (lf 53332555735073) (lf 3490139)) (node (lf 7046897705) (lf 117661167575174) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 106114751783085) (lf 7852433491) (lf 2072701)) (node (lf 14161191059) (lf 101167352135830) (lf 121510733439131) (lf 3408175)) (node (lf 10335993998) (lf 106115557187741) (lf 133606435250403) (lf 3342697)) (node (lf 58827831877675) (lf 15638143177) (lf 1892527) (lf 128653330300956))) (node (node (lf 2885902347) (lf 63225610002451) (lf 52232775720983) (lf 25636634718)) (node (lf 5838921751) (lf 8120705081) (lf 53332555767837) (lf 3473723)) (node (lf 368681) (lf 9298023808194401632412) (lf 15504007367) (lf 3424627)) (node (lf 1053944579064430763) (lf 6241755211) (lf 1666395090623021106) (lf 126456051843126))) (node (node (lf 112710479093899) (lf 1482805) (lf 1777753) (lf 3318163)) (node (lf 50029725442067) (lf 33539064487963) (lf 139103322218701) (lf 3293509)) (node (lf 100617059377319) (lf 12953551024) (lf 136355079848104) (lf 3416479)) (node (lf 12684992653) (lf 6510223437) (lf 68727597867093) (lf 117660629778496)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 118211795902611) (lf 66527500640313)) (node (lf 936845489248256136) (lf 31339772796951) (lf 1008925627905638600) (lf 3227941)) (node (lf 1286173) (lf 68723839311931) (lf 106390194929471083827036192) (lf 3440993)) (node (lf 15637749927) (lf 5436416071) (lf 68726792478765) (lf 128652524994576))) (node (node (node (lf 7305658333200028598407) (lf 136354877866086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 14564368595) (lf 14020102025498824900668)) (node (lf 12013756563) (lf 35737953558581) (lf 990912328639266970) (lf 3162419)) (node (lf 1228942) (lf 103916399599773) (lf 1892455) (lf 3244397)) (node (lf 58827831861259) (lf 1663051) (lf 7315529777) (lf 100067235512366))) (node (node (lf 10403029131) (lf 100617462112403) (lf 52232641372183) (lf 8658067521)) (node (lf 14429642899) (lf 106115288719529) (lf 68725718491165) (lf 3326269)) (node (lf 1482921) (lf 35738222010417) (lf 1044962122311188646) (lf 3252619)) (node (lf 3288703019) (lf 7315628109) (lf 133605898215603) (lf 138550679928886))) (node (node (lf 1171471) (lf 4094107701) (lf 66526963769431) (lf 3449251)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 139103053652125) (lf 3342663)) (node (lf 100617059360903) (lf 1679561) (lf 1630362445917470762) (lf 3383707)) (node (lf 1433647) (lf 6510223377) (lf 13724936101522781667380) (lf 128655746220096)))) (node (node (node (node (lf 4765048839) (lf 126458467762266) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 133605092909203) (lf 13872528070709319761976)) (node (lf 3422740499) (lf 1396146674501730326) (lf 1117015867454554312) (lf 3162407)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 15101296848) (lf 3539297)) (node (lf 12416524425) (lf 7047028745) (lf 139104127639757) (lf 100066027552796))) (node (node (node (lf 4899282953) (lf 138554169589866) (lf 4899282953) (lf 4899282953)) (lf 864788446912544912) (lf 16443449557) (lf 139104664395965)) (node (lf 46732801122323) (lf 66524816023607) (lf 1810525) (lf 3359031)) (node (lf 6509830173) (lf 139101174472885) (lf 1612345848116297766) (lf 3408241)) (node (lf 102816082665643) (lf 1486246156249423882) (lf 1657395038864932912) (lf 123156980039726))) (node (node (lf 13624270987) (lf 133603213631667) (lf 119311441748119) (lf 1056865)) (node (lf 14429905047) (lf 136902151184553) (lf 123709890977949) (lf 3440961)) (node (lf 30239724216359) (lf 11806492703664571351088) (lf 7047274537) (lf 3449251)) (node (lf 7315267629) (lf 13758980237) (lf 1099011914909499570) (lf 119859250413626))) (node (node (lf 9731956875) (lf 12416622771) (lf 66526963769429) (lf 3383707)) (node (lf 12550643867) (lf 103916399583387) (lf 9298167940976811278492) (lf 3162451)) (node (lf 1035927981531660455) (lf 1630279) (lf 15906726091) (lf 3506559)) (node (lf 1360113478899417102) (lf 114912656949392) (lf 136905641320629) (lf 1753174)))) (node (node (node (node (lf 11208302727) (lf 138553095848026) (lf 11208302727) (lf 11208302727)) (lf 4362477613) (lf 1089990970819895442) (lf 136905574121688)) (node (lf 5570453523) (lf 101717107859607) (lf 12765570287955625000986) (lf 3162411)) (node (lf 990895282651873428) (lf 95507501207548606221221916) (lf 63229100089443) (lf 3359079)) (node (lf 1400875) (lf 13490512009) (lf 130307833036972) (lf 117658213859356))) (node (node (lf 1138699) (lf 63225610018867) (lf 1761367) (lf 139104597278908)) (node (lf 116560313360530) (lf 4362543157) (lf 53332555816989) (lf 3522871)) (node (lf 4362346513) (lf 139100905906333) (lf 128108608643271) (lf 3506545)) (node (lf 102816082649227) (lf 119860459298954) (lf 64329148424243) (lf 105565330604086))) (node (node (lf 15944059559947) (lf 1089973376620331187) (lf 118761685926038) (lf 3187075)) (node (lf 5973155873) (lf 1116998273120780456) (lf 121510733389981) (lf 3547567)) (node (lf 56628540137479) (lf 106115557171377) (lf 136904835915977) (lf 3187075)) (node (lf 15906218155) (lf 15906611405) (lf 68727597867123) (lf 133053390143546))) (node (node (lf 11745222795) (lf 12416622741) (lf 8120901705) (lf 3375385)) (node (lf 12550627475) (lf 103366643826842) (lf 6510338135) (lf 3490135)) (node (lf 3288670247) (lf 1468229558448218118) (lf 15772442795) (lf 100065222246416)) (node (lf 11879702699) (lf 50033618231379) (lf 139104933028021) (lf 1917034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eda41fc41308b5 0x1ec23dbc78b043a 0x1e0a420c21d044a 0x1df6420877d0436) (w 0x1c7a420c3a106e9 0x1d5c35448438ede 0x20842a98826908b 0x21263b786d2908f)) (q (w 0x208236ec6750db9 0x1d52425c82f08fa 0x213e36b884d8eae 0x21463aa87570e71) (w 0x1a92429c22506b9 0x154c30848558ede 0x19dc3b6864690af 0x216e3b7875090b3))) (q (q (w 0x1c2c42ec76f0ed9 0x2186287885f8c8e 0x1e32431c76f0d81 0x19c4391486587de) (w 0xa9a433c53b0e47 0x21743a848698316 0x215c435c64710bb 0x21be42486a490db)) (q (w 0xa9a42dc85b0d6d 0xf444204871855a 0x21d63b7873490e7 0x191c2dc88778eda) (w 0x1cbe3a7872e90f3 0x21ee0a585950d1e 0xdb42ca872f0dc9 0x1cbe0ae81f48dcb)))) (q (q (q (w 0xbf243ec8550e69 0x86c1ae487f84ae 0x1dde3bb86469103 0x220e1f781410a1d) (w 0x22442c1ab03ed 0x1d7c357488784b6 0x1abe0a582490d16 0xa4a444c0d70261)) (q (w 0xc3c1ab488b856e 0x223e1408608911b 0x19242f483110c5d 0x85c2ad85b49123) (w 0x225600f803c9127 0x225e1cc83a108c5 0x118a38fc8750e3d 0x9dc12e48758a9a))) (q (q (w 0x7740ef863c9133 0x227643186d29137 0x145428b842f10e5 0x2244fc4b30962) (w 0x1c5438948a180fe 0x1aea452c6db1147 0x1d9c36a48a78cde 0x1dbc38048a98eca)) (q (w 0x22ae3b386c28e03 0x22456c64f1051 0x2207dc0fb01fa 0xd2207ec0f301ea) (w 0xd941b488af83c2 0x22ce33586e89163 0x191a45ac69506da 0x138c1ba47738ee6))))) (q (q (q (q (w 0x7941b348b789ce 0x22ee19d86411173 0x1aaa45ec4d5113d 0x23060fc88bf8ce2) (w 0x13fc3fb48c38db2 0x21543b148c58ff6 0x23260828008918f 0x1dbc35b48cb8202)) (q (w 0x233e4278614919b 0xa5c468c8cd0da5 0x235611d82ec91a7 0x12b235ec6730d79) (w 0x235e26a851710e6 0x1be237ec7570df9 0x18ea37cc7510ede 0x23661ba860507b6))) (q (q (w 0x191c355873d0ee9 0x1ab246dc1f90d57 0x23760fc86ad8cea 0xcec46fc22706cd) (w 0x238e26e837491c3 0x209a472c7670ec9 0x239e3e287eb056e 0x1ac2474c22702a5)) (q (w 0x92e348824b0cc6 0xd9a331c6e106d9 0x19ac34a46b18676 0x1fc096466b8296) (w 0x23ae2f986228d2b 0xbf2474c22b11d1 0x23b6192836303b6 0xc12477c32905fd)))) (q (q (q (w 0x22941ad48f180aa 0x23d6083813091e7 0x2247bc07f0f65 0x23ee08188f981fe) (w 0x40c47ec07f0261 0x14c057800891ff 0x35c097812b054e 0x240e45586b89203)) (q (w 0x174a482c29905da 0x33c45049078be6 0x4aa450c12b025a 0x242e06689098202) (w 0x1bec486c7670e05 0x193c32487f28df7 0x24463908538921f 0x1fca489c5f30c3d))) (q (q (w 0x244248ac6510cb2 0x195c41349118cde 0x194c3f949178ca2 0x195441349198fd6) (w 0x1ac248cc9190cb6 0x1aea358c15311d2 0x188a422c1f9108a 0x100c40b491b855a)) (q (w 0x1eb248fc82d123b 0x1db2490c30f061a 0x1db6323835b1092 0xc343d24849863a) (w 0xc7441b49238fb6 0x154c29c49258f4e 0x1c7e38f85b8924f 0x117a494c51f1045)))))) (q (q (q (q (q (w 0x93417e440f881e 0x19c439d492b8646 0x20a42618814925b 0xf6c2d0492f8f46) (w 0x1ca63b787289263 0x21462d988510c2d 0x24ce33b86c105dd 0x24d618b81ab05dd)) (q (w 0xb6e16f814f05b5 0xb7e0a6815105b9 0xd7249bc21906b9 0x86632282191186) (w 0x1b143a3c7570e8d 0x1b4c3b787428d8b 0x12d41e983c08edf 0x95417f49398962))) (q (q (w 0x5de0c581769277 0x18c449ec8a906b1 0x1f0c0ae8816927f 0x15b439487629283) (w 0x25163b386b89287 0x185a4a3c27d0691 0x218c3a849498ea2 0x253606780089297)) (q (w 0x154c428494f81aa 0xbfa428c6450b12 0x1d8a4a8c27704fa 0x227417648cd919a) (w 0x54a4aac35912a7 0x7740e449578322 0x19724acc2ff060a 0x4345895b8ebe)))) (q (q (q (w 0x68c0d6895d8296 0x257e3b387448347 0x1ae430a84470529 0x1d1433b866d0ea2) (w 0x1852223c6450e86 0x112c220829510b6 0x110632284470b8a 0x1fba223c1ab03f5)) (q (w 0x2225c835056e 0x4b23a1c65f0cba 0x239439b474581f2 0x258e2db863312c3) (w 0x9142ef82bd0881 0x259e2ef85c492cb 0x216c30b4969848a 0x1d9c353485b852e))) (q (q (w 0x2274177496b8d86 0x2276322830f06b2 0x1ee24b6c34906c5 0x12c23dcc7e10356) (w 0x13f43fc496f820e 0x91417849718ff6 0x19d633a86ca92e7 0x18c2365c76b12e6)) (q (w 0x57429d49758bbe 0x25e618787e492ef 0xbb44bdc8630ec5 0x25fe2c3862e92fb) (w 0x110612285df0881 0x25224c0c2b706b9 0x8742dc49498aa6 0x154c30b498387de))))) (q (q (q (q (w 0x261e18382ea930b 0x18ea338c6710db1 0xc344aa49898bba 0x19c439d49558c8a) (w 0x1774183863e8ce3 0x262e12289548e77 0x1644c6c0550259 0x136626c88e2931f)) (q (w 0x1812471c0ad0255 0x234414a4991886e 0x129c180499386b2 0x1cb639e872c932b) (w 0xa1431d473d8d8e 0x91417649978c82 0x1cae3b3872a9333 0x1cf6177873d0add))) (q (q (w 0x7da4cdc67505d5 0x41c182487d90fa 0x267e0ae8292933b 0x1bda4d0c43b0c81) (w 0x1d7c37846f78ebe 0x268e2ef88048de3 0x214a4d2c3a90121 0xca431f48538c8a)) (q (w 0x26163228984934f 0x1fca4d4c5890c65 0xe6c1c449ab857a 0x26be232845f135b) (w 0x12d24d8c8730a2d 0x16242db49b38826 0x26de3ab8720936b 0xdd2434c86902f1)))) (q (q (q (w 0x134c25649b989a6 0x26f618b879a9377 0x225c22f843506e9 0xb423149bf87b2) (w 0x270e1e984b09383 0xf024e2c1010261 0x12141ba49c780b6 0x16242b849c98902)) (q (w 0x273624683749397 0xb824a2c9450e05 0x168c29549cf829a 0x272423149d18b0a) (w 0x2756218837493a7 0x187c31282810c0d 0x276626889b893af 0x4aa46ec8dd0eb9))) (q (q (w 0x11d430a49db8162 0x8da4efc5df13bb 0x1fba11bc239029a 0xa5211cc7ed0a3e) (w 0x9dc16c49e19206 0x188c0cc856493c7 0x65431249e58c3e 0x19144a1863293cf)) (q (w 0x27a629885b49287 0x16240fb88c70c65 0x22e2463c6450356 0x261245cc93103d2) (w 0xaaa46ec15d11ba 0x4ac057893190d2 0x83c1b449eb819a 0x27be218845a93db))))))) (q (q (q (q (q (q (w 0xa1412e85db11b1 0x2144402863b0c82 0x16943fe85290ffe 0xdd41ed83e50b4e) (w 0x9144f048519006 0xc1c49949e192e6 0x182430a86410ea2 0x191412e85d50bba)) (q (w 0xda413e83669267 0x53c0a8823513e3 0x154c39c85b893e7 0x168c3aa87fd0cde) (w 0x6ac2ee87ff0c2a 0x1f4c32289330baa 0x18c2499c25d1006 0x130c18b85df119a))) (q (q (w 0x23641228805052a 0x8744f989331002 0x1e7415e88510f66 0x1f4c3e087851006) (w 0x39447d80f50ff2 0xdd41ed83e50c8a 0x24cc4f0880090a3 0x1f043e980ed0356)) (q (w 0x19dc3b18632919b 0x201435b85890986 0x8ec1838329052a 0x1ffc46683050602) (w 0xaf446e87fd0b46 0x1e14401879d043a 0x19143fc88f70f82 0x2fc08e805500de)))) (q (q (q (w 0xf7409688a113e6 0x14441ed83f110a2 0x33c06b80c107ca 0x12041ba848708ce) (w 0x22a428c485129a 0x1dc0468233007a 0x44ad86e0919b 0xd401886e186da)) (q (w 0x38407180bb016a 0x175440040318266 0x8ec2ee85df1267 0x1adc3ad82950c2a) (w 0x19fc34286770ce6 0x1e7440282bd0062 0x23343e087851006 0x145c45b84e907c2))) (q (q (w 0x12141ba83c310a2 0x191423384870902 0x253401f80d70182 0xaf40d589e090a3) (w 0x1ffc3d988010fa6 0x23ec4adc7c11006 0x187c03b812d01ca 0x150c21d83f70ba2)) (q (w 0xdd42d185a70a8e 0x116c1cc83d90712 0x30442885190a2a 0xd92428c94d01ae) (w 0x278644c825d04f2 0x169c4fac5a50a51 0x8f4121895c93ef 0x60c2c6815b13f3))))) (q (q (q (q (w 0x16e42db8297052a 0x19dc33787350d76 0x6ac0fb86a50d52 0x1c7c29b458d8c8a) (w 0x182238fc55302ba 0x255a4fdc637050a 0xd9c1b282df0502 0xce408d495793f6)) (q (w 0x2fc0a980f500ca 0x17cc2fb82d709f2 0x174a032c61f0c4a 0x8d413b89fd93ee) (w 0xd940c882df05ba 0x9e44fe49ff86ce 0x27842e94a0193e6 0x228645089f711f6))) (q (q (w 0x280e194832709f1 0x1b8238fc6450e3d 0xc408a8479016a 0x4cc33b867f0d0e) (w 0x1cf43ce86c10b16 0x4b407280f505de 0x6ac2c6806f00e6 0x1c7c3fe85a30ffe)) (q (w 0xaf43d9821d0fa6 0x147401f87c10f0a 0x228450189e10ba6 0x200c4ab89ff060e) (w 0xe341f983a300ca 0x10c41ec841f06ea 0x146428a83e5096e 0x33c4a6885108ae)))) (q (q (q (w 0x1452032c0c101ae 0xdd4343c45f0862 0x2c400448519392 0x169c1c484651407) (w 0x225c42883f10106 0x228420f4a0580a6 0xda4232888f0162 0x4ac2d382030712)) (q (w 0xc5c36586309143 0x1e743e985df0356 0x20043d987ff100a 0x17541c485a30f82) (w 0x3fc057895708ca 0x13a445080090162 0x19144018851116e 0x10d425b805301ca))) (q (q (w 0x281428c84850a2e 0x1b2e032812f0256 0xaac2a6820b02f1 0x2c405782cf08ca) (w 0x4ac02980091202 0x280c22f4851825e 0x14c42886cb090e 0x196032812f0256)) (q (w 0xd94365c19105b9 0x7841b4485186ce 0x2286428834905be 0x1544f98261060a) (w 0x4b4004807f00ee 0x275c1d183749203 0x135c26a84d31202 0x35c22b85190a2a)))))) (q (q (q (q (q (w 0x102c20a88cb0256 0x4b2480c0650826 0xe641ba4a0380ee 0x134c268851908b6) (w 0x19448084d31392 0xe842408374940b 0x12b428b851507a2 0x1960328901140a)) (q (w 0x236445082630555 0x104c253851713e6 0x10bc095810701f2 0x48a46cc485090e) (w 0x95c0a9810d0672 0x240615482ab059e 0x1ffc2c481ab0e79 0x87446e87fd0b46))) (q (q (w 0x1e143d987d3100a 0x281628e85d28e7b 0xcf44f086090e7a 0x27cc40180e501ee) (w 0x68a39ec7c1060e 0x6b42f480310186 0x1d9434181f70c5e 0x19dc336866f0d4a)) (q (w 0x16dc39a87370e72 0x20643d0881f0b12 0x87446e88170b46 0xaf432287b50f12) (w 0x1ffc2c48962835b 0x130c46e87fd0b46 0x1ecc3ce8805043a 0x54c0be81ad0f0a)))) (q (q (q (w 0x1cf408683250652 0x214418387c1057a 0xf744f980bf1202 0xc322851707ca) (w 0x119c037812b0016 0x10bc20f84871006 0x119446c89c90786 0x14040802500f2)) (q (w 0x354097802708c6 0x17a40d141ad80ca 0x7dc01886150186 0x19b435286810ea6) (w 0x1d8c3b283b30cee 0x1ffc2c486331286 0x87446e87fd0b46 0x1e143d9879d100a))) (q (q (w 0x147415e86450ff2 0xbd40a985d302fa 0x27cc4ff8307064a 0xa2c4ab828b1006) (w 0x95c1554681896e 0x43434087c10d4b 0xf0c0d688b709d2 0x121446c841f1392)) (q (w 0x118c233842f090e 0x9403c802708ca 0x4bc095806f0102 0xc002800b01aa) (w 0xf6428a406580ca 0xdcc24981ad8a32 0x14043fb468186de 0x25ac4b9473d8ff2))))) (q (q (q (q (w 0x4b4054812e8f6b 0x2406032873c91b3 0x23724a1c3f306e9 0x1f043fe8803057a) (w 0x1b4048820f0f66 0x12341d488a102a2 0x250c28c846706ea 0x16942c08083060a)) (q (w 0x135c26a83c10b46 0x12d425883d309a2 0x2b406680ab00de 0x1c080812b025a) (w 0x145246ec901000a 0x258e1b8851710e6 0x4ac4b9c0230011 0x15c4b184a913ff))) (q (q (w 0xc24b1c8dd1202 0x1ce434285b907d2 0x1d543ad866f0ce6 0xc12339c6450c2e) (w 0x22bc1b2475584ae 0xd923adc29d04a2 0x54c1a48a07859e 0xb2c0bc82a49413)) (q (w 0xab43394a0b829e 0x28240f083650aa6 0x83c3ce852f1416 0x168c46387fe941b) (w 0x83c3ad8a0d0ffa 0x1e743e983170182 0x168c3fe475b900a 0x19cc3ff8553141b)))) (q (q (q (w 0xda4156821d118e 0x1d543e983170eb6 0x119c24680db1006 0xfc402879d0182) (w 0x154c339475b8012 0x187c156880308ea 0x5e42e785c9054a 0x1ffc2d185850ffa)) (q (w 0x282418b814d118e 0x30406d87550fa6 0x2401f88050f3a 0xc941804673843a) (w 0xe8c45c8672918f 0x1e143ad851913e6 0x1fc03b805511ee 0x4ac011806f0012))) (q (q (w 0x227c26a84d7096e 0x24044b184b5083a 0x19ce03288dd06e2 0xd923adc8b50295) (w 0x1fda45ac36903c2 0x1fda339c0650ce6 0x155c29b496380ca 0x1a2c38d814b0a4a)) (q (w 0x1974332865f0cce 0x8f412282430002 0x168c3e087fd02ba 0x68411d87ff0556) (w 0xbbc17681ab0352 0x19b433786c30e42 0x261232ec6a70d52 0x200c17684751296)))))))) (q (q (q (q (q (q (q (w 0xaac15682d10476 0x1ff40ae87c10552 0x7e40d587ff0b46 0x1bc10e865d03ee) (w 0x41c3e9812501ca 0x2043d980250016 0x237400480790f0a 0x1f4c18b8901020a)) (q (w 0x41c4b1879d100a 0x2404339865d81f2 0x145c1d085148cbf 0x240432f84d50ccf) (w 0x19b618386408cbf 0x1a02339c4370c75 0x235c31d841d0be6 0x1e41fb837307b6))) (q (q (w 0x145444f81050012 0x237448084d50a2e 0x712390c65f00ca 0x172430d8585116a) (w 0x22d40ca82349297 0x28261b4862112c7 0x1c84480865d113d 0x1976480865f13b2)) (q (w 0x16dc17788630e69 0x197e32285890356 0x1aa4018807103f1 0x1aec33b866f0cfe) (w 0x57415682970d6e 0x168c4a587fd1412 0x1f04450865f0ffe 0x1e7440280d3062e)))) (q (q (q (w 0x119c06080090fa6 0x1e14072821d13e6 0x23a41b4465f83de 0x174c2fb861b0cdf) (w 0x34c4fb89e10d02 0x41c082812f0012 0x237420e865d025a 0xe84480842f06ea)) (q (w 0x19fe03285170a2a 0x197c35dc5f30c75 0x12b420e867f0f66 0xfc41ed83d10d02) (w 0x41c46e83730786 0x145c28a83e501f2 0x4b40978901020a 0x1f0232fc0650cba))) (q (q (w 0x200c40080d312ca 0x243fb87d3100a 0x15f42bb85d10c76 0x10bc21b84ad0782) (w 0xe8432f83750916 0x4bc46e85170a2a 0x19740968107020a 0x275a032c0651202)) (q (w 0x168c4ad848d0abe 0x914482815d0ffa 0x34c1ba83170f82 0x1f4c3ce88051002) (w 0x41407288dd0012 0x30409680f9020e 0x1354268865d025e 0x7bc480806509a6))))) (q (q (q (q (w 0x1ffc0ae8a0c8cbf 0xbbc15681ab052e 0xe8c35b86c10c4a 0x12343b185190cee) (w 0x17542ee89570c62 0xdd418b87c113c2 0x1f4c3ce880501a6 0x2374322865f0012)) (q (w 0x3e4083810501ca 0x134425b812f0182 0x19425384d309aa 0x197e32e812d1202) (w 0x34c4fb89e10bb5 0x9144be46778012 0xc5c2c487c10c66 0x1e74402880101a6))) (q (q (w 0x1ffc33b80090fa6 0x129c32f87b30b4a 0x3e403284b709aa 0x4bc0728105020e) (w 0x240446e865d025a 0xa141a540658c8a 0xec1ba465d8c6e 0x193432d87f48077)) (q (w 0x19de1cd83868cbf 0x13da33fc8f30a15 0x143a27ac4f506e6 0x1c5439f44f787de) (w 0x1b06209845e8d6f 0x1374390c3b90965 0x237621d85d08e7f 0x18fa479c95306b5)))) (q (q (q (w 0x122430f490189aa 0x66431149058ac6 0x23441ae494b8c3e 0x92c0a548d1852a) (w 0x255e4e184b48497 0x145a4adc2570bb5 0x217430a496587e2 0x25f62ef885d8c8e)) (q (w 0x1dc24e1c85f0a15 0x251414a4a09921a 0x25162018245093e 0x12b2506c48708bd) (w 0xd624e3c4b1138e 0x1812507c64f063a 0xd62508c27b0b9a 0xbfa467c655119e))) (q (q (w 0xba42e34a13820e 0x160c1824a158ae6 0x15b250bc107096a 0xe7c01e4a198b12) (w 0xffc370439f8042 0x122c4e643ff880a 0x9ec14282fc939b 0x23400d803c9437)) (q (w 0x1b4437a401b8122 0x1bd600083b70cd2 0x174a35bc6b70e25 0xfac2d9471384ae) (w 0x1af437f4a1d8aaa 0x70c3aa46bd852a 0x49e03b8126943f 0xd92510c18902f1)))))) (q (q (q (q (q (w 0x1dc43234a23867a 0x289e26589c2944b 0x270a230c38908c1 0x1d9c3b84a29897a) (w 0x28ae32387658eca 0x1ba41b64a2d8c5a 0x28be1f285128dd3 0x1bfa518c8a90c65)) (q (w 0x1d9431946ff8e2a 0x70c44347658c8e 0xbc433a87789467 0x1b745074a358c8e) (w 0x1afe36f86be946f 0x1b7e32382950ef2 0x1b7a51cc0570259 0x117a51dc0c7057a))) (q (q (w 0x270a51ec45b0056 0xc5c1764a3f8286 0x1dd63ba86469483 0x290e51e838908b5) (w 0x2792522c2d30c49 0x121c2894a47890e 0xa9c01481789493 0x10cc4f24a4b854a)) (q (w 0xf7c1ed8512949b 0x21de43b8646949f 0x114a528c5530a69 0xa92529c70f0dfa) (w 0x2b41534a55859e 0x17dc12885d294af 0x1b0c3b38a2494b3 0xbfa52dc2ef0d87)))) (q (q (q (w 0x6541b44a5d850a 0x298642f850894bf 0xa9a531c4871485 0xee44dd4a658c36) (w 0x299e0c785649377 0x2794534c5dd0c61 0x29b6233851494d7 0xdb2537c51d0a69)) (q (w 0x9ec30446e78dce 0x1a72538c5d10bb6 0x185a34ec36d1166 0x29ce15e88b390d6) (w 0x1c1a372c1d70dc9 0x42c25a47078e2a 0x29de2408a4294eb 0x4aa53cc13512a9))) (q (q (w 0x1b0c1764a7b815e 0x29f6271863a8d87 0x217c2864a7f8bf2 0x2a0e1f285b89503) (w 0x28263238a09093d 0x10d428c4a8581da 0xc9c17f4a878a2e 0x22dc31d4a8981ee)) (q (w 0x276e05689da9517 0x127c546c0e50255 0x191c3b887670e06 0x1dc60aa85368e07) (w 0x2a3e0958053025d 0xd72548c1ad06e9 0x16c1df4a93856a 0x2a5e1688622952b))))) (q (q (q (q (w 0x1df244ac18d1129 0x10ec4fd4a99869a 0x215e328885693f7 0x224a441c6571105) (w 0x195c27b48938ca2 0x19fe32d867e89ef 0x2122514c4fd1451 0x199400048498c9e)) (q (w 0x19a633480008ccb 0x62000c6610001 0x1a2c0a540198cf2 0x19e6346814a8cc3) (w 0x52a345c68f0295 0x1a4c0a5468d8d22 0x9d635a82748297 0x191a1b6c6e306d9))) (q (q (w 0x1d9c34446478ef2 0x9d63b382748d13 0x1a12341c7570d05 0x1c5400c46858e2a) (w 0x1a3e3af87188033 0x19ea348c75f0dd5 0x1d7c34b467b8ebe 0x1a5e3af869e8d27)) (q (w 0x19e2000c7610001 0x1d841b646798ec2 0x1a2e3a7868a86db 0x1992346c7330d19) (w 0x1c2437346658e12 0x1ad636886ce8d3f 0x2842334c6d10cd1 0xf6c2cf46cf8866)))) (q (q (q (w 0x1b8e327888c8da3 0x2512373c64d1451 0xa1450046eb8a02 0x11cc235869e8e13) (w 0x11ce0768a4088d7 0x184a38ac29d1131 0x1d442da862f069e 0x289442c892d11ca)) (q (w 0x7c0bc47198eea 0x1cce05985d2803f 0x106a3a7c0250555 0x2522399c5d10e66) (w 0xc341ac475790b2 0x1d861c9875a8ebf 0x4b4095802301b5 0xa940698a208ecf))) (q (q (w 0x1640e44779854e 0x140568930911b 0x1c0588958928b 0x280642c86d29293) (w 0x2372508c8770b6d 0x10cc2ed48dd8862 0x3940964a218ba6 0x29060f4859e9453)) (q (w 0x29f653e8a9b8c7e 0x47254ec31b0cd5 0x2a7e07a812d009a 0x34c550c0cd0011) (w 0x2a9619c83669547 0xd72553c8770b65 0x2b420d4aa99402 0x28414180be9557))))))) (q (q (q (q (q (q (w 0x286095811d0242 0x2592141c6690e39 0x1540e4466989d2 0xd744278616955b) (w 0x2ac61fe85d4955f 0x35c2314ab38476 0x2ade002810c956b 0x145a55cc06f025d)) (q (w 0x69c3ad4abb89ce 0x281611d8a04957b 0xa9a3b2c5890ec9 0x21c255fc259019a) (w 0x162450848718476 0x177418388ce9423 0x2b0e12b89589583 0x104c562c3d10959))) (q (q (w 0x1192563c4d31492 0xc1c1b34ac9870a 0x3fc1304acb841e 0x2792566c30105fa) (w 0xd62567c43b086a 0x16fc24f4ad19402 0x114a569c63108e6 0xddc55a4ad5818e)) (q (w 0x2b5e03c812e956b 0x1d6a56cc0d3025d 0x16e256dc5930b22 0xab43068369041e) (w 0xd940f0823495bb 0x2b7430b4adf86d2 0x1d4430887350ea2 0x2b86060812a95bb)))) (q (q (q (w 0xc1c1b24ae381ca 0xb1c18788ce95cb 0x2a6e54d863a95cf 0x2b4a574c30f0ed9) (w 0x16e2569c4c301da 0x8d2575c35d0ce2 0x2cc4a24aed859e 0x2bbe1428604928b)) (q (w 0x2fa382c7470e09 0x28e09181210146 0x1192578c37708c9 0x2bbc3204af3804e) (w 0x4f433f4aef8c76 0x13b4277837495eb 0x19ce21a867295ef 0x50c1ac4af995de))) (q (q (w 0x2bf62c4862c95f7 0x118c22d80ad083d 0x2c061fe849e95ff 0x2c0e30b82710bdd) (w 0x2c162fc840d0ba1 0x174a581cb030c21 0x27c2044b078bf6 0x2b2204fc5c30b82)) (q (w 0xe6c24b4ac981b2 0x175423284371613 0xf3c3724b0b81a2 0x1b962a985b30b72) (w 0x15b2586c37708c5 0x1c9a1e3c3cf078e 0xe0422d43cf8cd6 0x2296452850a8e4f))))) (q (q (q (q (w 0xaaa57ec5df15f9 0x41c0954b0f82e6 0x2c4e1de84b29623 0x2c5618283310391) (w 0x142a58bc3290601 0xc3457a4a5394a6 0x2c661c2846295eb 0xc0458dc27904c1)) (q (w 0xdd258fc305163b 0x221c1824b218706 0x2c96369835c9647 0x2c9e25980b10839) (w 0xdcc26983b91376 0x2cae05782a69653 0x12c42ea80e511a9 0x88c16286e2965b))) (q (q (w 0x25260598948965f 0x2cc617f81db1119 0x2b6c162822306ad 0x18cc31885e90bce) (w 0xc940dd83009667 0x2cde2c885b2966b 0x2ce61b8839915fd 0x2cee1b8838115fd)) (q (w 0x12ca59ec3fd0b89 0x95c15243c18782 0x217439d8358967f 0x137c26d83748e77) (w 0x1a2c35081b289b7 0x137e06a8b188367 0xd8a350c38308c5 0x1bc0964b4185a2)))) (q (q (q (w 0xaa413b82629687 0x34c0b98b458556 0x2d262338622968f 0x120c1ba4b4b855a) (w 0x36458c44838912 0x2d3e21d89d6969b 0x210621a83d91081 0xd62593cb270959)) (q (w 0xc3c1ad4b51861e 0x62c14f817496a7 0x5d6231854f0052 0x188214fc33d0c81) (w 0x19025aac5ff059a 0x16125abc5990662 0x1cfc2cb864105ee 0xe8c4eb473f8772))) (q (q (w 0x16bc3194b5986e2 0x198434b81b096b7 0x1dcc3a385c08363 0x26c64d88b268b83) (w 0x2d762cc833f0c81 0x181a522c5611489 0x28ba5afc565029e 0x22dc28a4a2f896e)) (q (w 0x299653285d296c3 0x2d8e12b81bb05f9 0x18fa5b2c4190bb5 0xf542564b6783d2) (w 0x137435d43d587be 0x2dae0f1812296d3 0x2db620983d50905 0x17525b7c25705fd)))))) (q (q (q (q (q (w 0x2da25b8c5f704a6 0x13ca5b4c48316da 0x17cc35d863d0666 0x2dce192836296db) (w 0x14625bac2571495 0x123428c4b778732 0x2b4e18b8ad296f3 0xeda5bdc1950ac9)) (q (w 0x18f2378c6630de2 0x11c456a4b7d8b32 0x2dfe1d1861e95ab 0x136c2594b818c6a) (w 0x114400a837e89b7 0x165c577401588a6 0xdb43764b8386ea 0x2e1e1b884f2970b))) (q (q (w 0x2e2610f82230cd5 0xd925c5c2690d5d 0x1d2c2f64b8d85a2 0x34422f4b8f8d3e) (w 0x17d42e84b91882e 0x2e5614e85d69727 0x4b25cbc41708bd 0x9e412e405b80b6)) (q (w 0x2e6e12d83049733 0x1d2a5cec3d313a9 0x10bc20f4b9f8d3e 0x2e8e3a886109743) (w 0x18fc31d83db1481 0x2e961b9859e9483 0x143c30b85b106b9 0x2164451884d0da6)))) (q (q (q (w 0x16e22d8c7770ee6 0x1ade1f784f70d6e 0x11425d3c40308a5 0x177c4674ba98806) (w 0x2eb6066812a9757 0x273424384d3164d 0x123445b8516975f 0x2e0e45b8b829763)) (q (w 0x145a5d9c23b0549 0x10ec1ba4bb589aa 0x18ec420861e976f 0x2eee24688b69773) (w 0x18fa5d8cbb10a31 0x31c3754bbd8bf6 0x2efe26885148dd7 0xd925e0c2d70c49))) (q (q (w 0x79431e4bc38502 0x2f1e21b8606978b 0xa143104bc98c42 0xaa406682629797) (w 0x179c56d4bcd854a 0x3b424f4bcf8bd2 0x2f4e473861297a3 0x6d25eac0d50261)) (q (w 0xc0234bc6610d2e 0xb1c3e64bd7837e 0x2f6e02c800897b3 0x1f3a5eeca010dc5) (w 0xc5c3194bdf863a 0x15642ad8ada97c3 0x2f960e1830497c7 0x1aba5f3c6711369))))) (q (q (q (q (w 0x8543304be98136 0x13941ba42118422 0x12fc57a4beb89d2 0xc2415f835895eb) (w 0x2fb608384b4857f 0x2fbe18082790609 0x13a42738bdf0f2d 0x10dc21785d097bf)) (q (w 0x2fce217841a97e3 0x26e25fac2790c7d 0x3dc09649b9886a 0x2aae2178aaa97ef) (w 0xbf25fcc6670925 0x10dc2494bfb84a6 0x12441b8849497fb 0x12565cf8b028923))) (q (q (w 0xd92581c2311549 0x64c1cf4b9f866a 0x54a1cfc08b011a 0x300619c8bff866a) (w 0x2abe10d8553155d 0x300e0f081e50c81 0x301612985f70ba5 0x301e097802708c5)) (q (w 0x3026192832302a5 0x302e18080af05f9 0x1aa606c00701b5 0x1ae08e811f03ce) (w 0x187a49ac0ed1269 0x2d7c4f24b4f969e 0x9ec13049d793ae 0x1a2e34586f296bf)))) (q (q (q (w 0x25ca379c5870b6d 0x10d42584c0f8156 0x26d40d5887c9823 0x255c608837490fb) (w 0x3046232845f0736 0x264a4e2c0cf1389 0x264e1868645056a 0x2342609c2a10609)) (q (w 0x234c1ae48d1856a 0x305e5d08462982b 0x2260cc0d50011 0x9ec12e4c1b8156) (w 0x18ba60ec5db0ba2 0x234c1ac4c1f8b1e 0x191418688d3856a 0x4b406a88c89843))) (q (q (w 0x23144b889c5025e 0x24260678908938b 0x1fc0408c238012 0x30964628971138a) (w 0x176a613c415135d 0x9ec2ed4c298826 0x176a615c4130ba2 0x30b62098c2b04ba)) (q (w 0x2342617c1bf163d 0x232c4b848d18c8a 0x8945f38b529863 0x234e32288d297cf) (w 0x4ba619c2b51829 0x4d46104c3581aa 0xc3409c835a9843 0x30e609f8852986f))))))))) (q (q (q (q (q (q (q (q (w 0x8ec12282ab0f81 0x2004369886305da 0xc1419182609877 0xf7c2d04c3d8602) (w 0xaa41658262987f 0x1ed40fb4c418556 0x310e0c883648f6b 0x201445d8367046a)) (q (w 0x31166128307062e 0xab4455898706c9 0xfbc0fb858d0d4e 0x30943d981ab043a) (w 0x211414c458d8ff6 0x168c3fe821d02ba 0x1f4c122858d0ffe 0x1dc02a8785187a))) (q (q (w 0x1ecc0048801007e 0x23144d980d70f82 0x1bc61284b5015a 0x4ac01180c112e2) (w 0x15c4a687f68b1b 0x13fc09580230b1a 0x2304363458d8ff6 0x1ff4176821d02ba)) (q (w 0x30943d985a3188a 0x8743da48458f0a 0x91442287ff0356 0x104c62088010f82) (w 0x9c3c28465094e 0x1f4c3ce8079004a 0x30943fb87b31862 0x39403787fb09fe)))) (q (q (q (w 0x25c408080f9020e 0x4aa2c6c58d024a 0xc143e947b5819e 0x2344400823b048a) (w 0x1540a18a991366 0x243e0807700ae 0x4ac060802301ae 0x24242c687e5184a)) (q (w 0x25c43fd84ff0fee 0xd6c2098c3a908b 0x4f41868a9908ca 0x1e7403c8025004e) (w 0x3e40928c310fa6 0x1fdc42280e5020e 0x3094322858d0fca 0x16363fd84ff12e2))) (q (q (w 0x4b2422c5650c41 0xe041ba48c1820a 0x16362c689c4918b 0x62c4b8c263054d) (w 0x261e5a28179029e 0x18fc31e83df09e5 0x30962e982f5138b 0x1712618c21d0f01)) (q (w 0x2e141be4c3b848a 0x31064af85c4970b 0xa4a622c6ad03e9 0x86c5494c47848a) (w 0x21be43781f49527 0x31261d3839d08c5 0x119422f80271359 0x12cc1ef8584935b))))) (q (q (q (q (w 0x945a24c4b8772 0x119c5864987930e 0x313620e84b4961b 0x313e08080ad0261) (w 0x12ca628c5f30ba1 0x3032629c0f909c2 0x2c5417f4c0d8006 0x107421884b2962b)) (q (w 0x2a8c0984c5594ea 0x316623a885698af 0x7d417581551765 0x306a62dc6ad0cea) (w 0x317615482a501a6 0x25b262fc15d1041 0x53c4b6c14d0312 0xa9c15280d302f2))) (q (q (w 0x8f418882ea98c3 0x196032858c98c7 0x31960668a7b054d 0x15ba633c59b0c81) (w 0x264a634c1ab0a3e 0x16243174c6b848a 0x31be07a812c98db 0x11d41ae884f1309)) (q (w 0x2572427c645058e 0x170a02fc05f00c2 0x17cc38940618a3e 0x1614179825c98e3) (w 0x18ec31e83d304f2 0xbcc2c24c738b2e 0xbce31d863d094a 0x12ca31cc6391329)))) (q (q (q (w 0x15e431c863f05ea 0x188444c82f30aee 0xdd424183a70e66 0x174c2e880b318e6) (w 0x18f2179cbf10be6 0x9dc0a985990662 0xbcc311894b1132 0x17cc2e985d10166)) (q (w 0x15de1f7878485e7 0x7ea31cc65f0b72 0x134c24746ab8d56 0xdd406a8aab0966) (w 0x17445f8812b074e 0x97417c8a330b02 0x2cc1d38565029e 0xd2a4cac5d30ba2))) (q (q (w 0x236a639c11d06d2 0xf8c63948db82ba 0x317c3e243e387be 0xf4c1eb8c7298bf) (w 0xc0405f83e30b0a 0x6540a6861d05e6 0x2cc2b2814f04ba 0x2fc41d383750ba6)) (q (w 0x145c24743d78ba2 0x12f424f43e3894e 0x205c410883118e7 0x1ab438081f902ba) (w 0x1f3a3a0c7410e6a 0x1c043e187c518e6 0x1d0607287350e82 0x2a643a086390ff5)))))) (q (q (q (q (q (w 0x2403780790fca 0x121c22b812f00a6 0x2fc41fe82f30e66 0x1ecc2e985d10166) (w 0x18e420983e28c73 0xf5c17a83630aa2 0x174c059814f04ba 0x169430e8565032a)) (q (w 0x17445f883a7132a 0x121c083873287c7 0x26541eb83e30b1a 0xe9c2b2814f04ba) (w 0x2fc42e985d10166 0x26e439089cc87af 0x12342438733020e 0x12ca1f1cbf10b1a))) (q (q (w 0x41c31cc3b909a6 0xf5c3108899139a 0x1c862e885d30166 0x1fec06386bd15a9) (w 0x1eca35ec7c10fee 0x1c8435e4741933e 0xab41fe823b0826 0xf5c310889907c6)) (q (w 0x1af62e985d10166 0x1dca390c0f70255 0x1dca4cac8290c96 0x1d0445389950cae) (w 0x265616b81528e83 0x1ff24cfc277166a 0x121c2d287c10e82 0x22641f186bd0e66)))) (q (q (q (w 0xbcc1eb8621055a 0x174c2e880b30476 0xe8424743d797e2 0x9740a881c487c7) (w 0x12cc2c2805905f2 0x14444e6887307b6 0x1744059841307c6 0xf5c2d28bf10ba6)) (q (w 0x1e401743e38b46 0xba0bbc177005f 0xe40bb862114ce 0x301451981bb02a6) (w 0x115422b85a50ba6 0xf442c283fb0ba2 0x1ccc24383f507b6 0xf5c1d08bf107c6))) (q (q (w 0x53c422402f8b46 0xe84017825d1132 0x174405985a307ae 0x40c60c402f8ba6) (w 0x5de44c81e90602 0x5dc0f6832505b1 0x6ec2d189e51892 0x188c13b81531132)) (q (w 0x174c2e880b31296 0xc020bbc02f0c3e 0x7940f08585152a 0x1441df43d78376) (w 0xf5c0bb81eb0b0a 0x168c4f2836f0826 0x9dc0a988990376 0x1744059894b0c46))))) (q (q (q (q (w 0xb62028c02f0ba6 0x226413b84ab133e 0x41c18041778166 0x5dc2c281e907af) (w 0x27941b880510e66 0x9dc0a981bb0b46 0xbc311894b1132 0xbe2e985d10166)) (q (w 0xc3c028c99b0c8d 0xf8e040812e82ef 0x5ee10685a702f5 0x107a1fac1030601) (w 0x181222ac4a70862 0x190435ec63d0876 0x211634785248e83 0x223a4cdc1b702a5))) (q (q (w 0x224cfc5d31442 0x2254ac07f0102 0x9f417e4c198206 0x166435e8b5698e7) (w 0xcc456646bd8662 0x31de218841a98eb 0x167a4d0c9a10c09 0x18fc31e8c7987be)) (q (w 0x31f60ef859e98f7 0xaaa5b3cb670c75 0x9dc6394c7f815e 0x6440c5820c98e7) (w 0x180e4d086029903 0x268625e84bf0f59 0x26b2641c8fb0fb1 0x104c0864c859592)))) (q (q (q (w 0x322609b8798990f 0x148a645c47d0f55 0x1ed2646c66b0e3a 0xf740914c8f81e6) (w 0x72a648c4e90a2e 0x324e0968c8100b2 0x5ea64ac417135d 0x3fc3da417b9902)) (q (w 0x81610283048f6b 0x325e06a80810261 0x265264cc16f0555 0x1e4004499585aa) (w 0x305c6424c9b80ee 0x40c0838009004e 0x327e06b812e993b 0xbfa650c0d70255))) (q (q (w 0x306c0984ca384c2 0x328e4a88ca2994b 0x26843d084cb103d 0x32a64d18800994f) (w 0x1e42655c5df1065 0xc02656c7950bbe 0x32be081812d00aa 0x1454658c1ad09f1)) (q (w 0x116c2a38a429967 0x32de13b82fa996b 0x303e0968c0f05fd 0x146265cc5f30c79) (w 0xf740364a839506 0x1e465dc089011e 0x32fe0a88234997b 0x15462585a10b09))))))) (q (q (q (q (q (q (w 0x32bc6074c4b80ae 0x33061918364981f 0x18fc31e81c118f1 0x330e1408c7318f3) (w 0x4b2662c32d05f9 0x119c28c4cc78206 0x2ac62ee8ab09993 0x238e00388e31271)) (q (w 0x332e1b7837109f1 0x199a497cca7125d 0xfdc5434ca79996 0x333e16b8368999b) (w 0x29b2668c28118f5 0xf946644cd3896e 0xc8c66183649993 0x1ee03d820c9987))) (q (q (w 0x250a0b4c22d02d2 0x1364279494387e2 0x10ec57b83d9116e 0x188c1d38a6689e7) (w 0x299c3124cd58c42 0x3354303843706e2 0x9bc1e587608c0f 0x18b42d981d5030a)) (q (w 0x1d8632585b50c5e 0xfea533c3e50a31 0x16d21fcc3f906de 0x172c29543fb8aa6) (w 0x3366194836299af 0x13ce31e84f30c81 0x163451fc65b147d 0xb5c66c4cdb8a06)))) (q (q (q (w 0x192c2c48aa699bb 0x6641d38566954f 0x52412441998c3a 0x199434d86b302ca) (w 0xbac177800f0136 0x215443181f503ee 0x5260d583570da6 0x218c0fb804105dd)) (q (w 0x524369824990aa 0x9220a4c1ab06ae 0x6ac2b742498356 0x18762af83748acf) (w 0xce01a80330eb5 0xd61a28151068d 0xd1632f88ad0fd5 0x2aa21a3c2d10549))) (q (q (w 0x197e0a1865b056a 0x1a6e28f88670ee9 0x1892359c4750fc1 0x11c4413486785a2) (w 0x11f440448ad88ea 0x3386167836899bf 0x31fe0668c7f1759 0x6b428a83a3176d)) (q (w 0x2cc1314bb78a32 0xfda671c27b0b9a 0x2042672c37106e6 0x1fda673c8ad19be) (w 0x9ec1524ce988e2 0x134c1dd84ae99d7 0x116c1ce8a428777 0x12be2388822873b))))) (q (q (q (q (w 0x33b6113833b06c5 0xa921dbc68b076d 0x23ec4444cef8402 0x33ce16a815299e3) (w 0x33412a82050261 0x119c3128ce6840b 0xc040df8c1a99eb 0x12c44974cf785fe)) (q (w 0x8cc0a94cf9896e 0x33f626b889e99f7 0x8d267fc9c90a31 0x12144dc4d019286) (w 0x1b460f286d09373 0x1152555c4571555 0x11d466f44558162 0x2d4e3278b5299bf))) (q (q (w 0x25d24dac64b1369 0x192c4d449758c92 0x2e9e2808ba69a07 0x2ce264cc0d91931) (w 0x54435e4b398742 0x2bee32d8afa8d7b 0x2f9a5a3c005168d 0x4d46354be78cb2)) (q (w 0x264e09a899298d7 0x3212661c1511985 0x4044714c858046 0x34162d289c691c7) (w 0x2332436c65110d9 0x19244be48cd8006 0x24fe327893e92fb 0x2eba625c0531895)))) (q (q (q (w 0x194456e4baf8916 0x1c66324871895bb 0x2b5250ec6571439 0x14045d444ff89fe) (w 0x2b563288afc8a03 0x2bd226ec4dd0e7d 0x1c617473f89fa 0x2a4e32c8a9295eb)) (q (w 0x5da574c64f15d1 0x196455741778c9e 0x21f6325887c955f 0x1db2372c6510dc9) (w 0xb7c5b94afd861a 0x288430485d29753 0x2bce0118af2985f 0x24fa683c16f1689))) (q (q (w 0x12dc2584d09863a 0x343628f85369a17 0x4c455bc003156d 0x344616583629a1f) (w 0xefa689c9cd152d 0xb2c0a94d1587a2 0x5e268cc2cf1a2f 0xa9a68dc263000a)) (q (w 0xe242314d1d84f2 0x348601182a89a3f 0x3352691c0f31759 0xb441b44d2582e2) (w 0x34a669282a89a4f 0x20f2695c1370f35 0x31ba696c8310aa6 0x14c0044d2f80fe)))))) (q (q (q (q (q (w 0x34ce095812f1a63 0xdcc21883f70a25 0xab45724d3586e2 0xf3e1e7855c95cb) (w 0x22a69bc5490ba5 0x1dc69cca03009e 0x34f60c48bcc9a77 0x5e400280d312e1)) (q (w 0x224b8cbcd0312 0x5bc0044d3f81a6 0x1f40974d4198ba 0x351618b89749a87) (w 0x20e2677c25119dd 0x20d26a3c82d0aa6 0x18fa6a4c82b0aa6 0xb2c4744d4b8682))) (q (q (w 0x2caa6a7c7ed1a9b 0x1fc4604b2b819a 0x20545d388089aa3 0x18c45e786329aa7) (w 0x203c2ef88129aab 0xeae1d5803c9aaf 0xbfa14dc29b05f9 0x223417f4d598152)) (q (w 0xc8c0a8892b111b 0x267e12b899e9ab7 0x3576617816d0a51 0x2b6a6afc4e91391) (w 0x62459f4d6187da 0xa6c1064d6396ea 0x359612681528537 0x359e3d584c31039)))) (q (q (q (w 0xc8c49581fd06c5 0x24ae0e881b083fb 0x184a6b4c43b13ad 0x2e402f4d6b8aa6) (w 0x17e08b8115016a 0x28f205ac4130ba1 0x177405a41158826 0x29d61de8a74822f)) (q (w 0x258668189611369 0xc126b6c92d1369 0xa41534d6f8152 0xa9a6b8c257167e) (w 0x35ce014816b1aca 0x33426bacb890dd1 0x21fc35e4cd182a2 0x2e9a35ec3250376))) (q (q (w 0x2e943024d7788ea 0x34825d2cc7b0e82 0xe843124d21804a 0x7943a04d798746) (w 0xff46854d7b974a 0xaa40b68d649a17 0x28ac4ba4d7d854e 0x2ac431849758c92)) (q (w 0x1c1c3b18ab1893e 0x219a6bfc77710b2 0x1d8c6aa4bc99792 0x18845e386249b03) (w 0x11d4063885a978f 0xb5c310485b857a 0x361612282949b07 0x33ce3108d8319e5))))) (q (q (q (q (w 0x360e16682d302a5 0x1c4a6c3c32d05fd 0x1744d94a5d94ba 0x14642c64d8980b2) (w 0x363624385189b17 0x30526c7c2d90c45 0x230c1ab4c158c8a 0x364616781529187)) (q (w 0x364e3fe815d0f81 0xbf26cac5f30c41 0xca431e4d978652 0x27564ea8a3c9b33) (w 0x366e3c581330f45 0xd926cec65310c1 0xaf441a4d9f866e 0x161c1d785709b43))) (q (q (w 0x31166228646875f 0x368e3e6815d105d 0x20fa608c4131821 0x1dd26d2c3990742) (w 0x17745024da78c96 0x26dc309888b0a6e 0x2c1a445c84d114e 0x10dc4474a0584a6)) (q (w 0x36a6011812a911f 0xa626d5c21b06b5 0x15845e04dad8486 0x30ee2018c3a9783) (w 0x20aa5a4c5dd1691 0x1b8c3f74daf82ba 0x19641ab4db1906e 0x1b8c3278a309b67)))) (q (q (q (w 0x36d62c485669463 0xd9a554c2b71551 0x6e443f4db7845e 0x95c2ea4db9864a) (w 0x27dc2bf81c89b77 0x36fe11883669b7b 0x1c3a4e7c151139d 0x21ac3094dc18d06)) (q (w 0x370e262869e90d7 0x4aa54ec3191539 0x371607b8c0f981e 0x1d3259bc3e7166d) (w 0x2d6c5404dc79712 0x132426286e896b7 0x9c46e385ec9b93 0x370e2648dc29b8f))) (q (q (w 0x5926e5c5bb1799 0x5960fa81f7001e 0x19aa009c01302c5 0x21720b1c2bb0562) (w 0x1a4c0b24dcd99ce 0x1f40964dcf8cc2 0x374e396856e9ba3 0x1a926eac0f51405)) (q (w 0xc9c6e24dd7804a 0x17642c184b49bb3 0x374c6d345838832 0x10bc2494ddb8b12) (w 0x377e27289429bbb 0x378e28c8de18a2a 0x37962ed8a210835 0x15ae319856b0941)))))))) (q (q (q (q (q (q (q (w 0x2ac6472890d1561 0x188a6f3c33902a5 0x2a026f4c5f705aa 0x163440483ef0996) (w 0xb545cf4deb8c96 0x37be4a185189bdb 0x29ea6f8c08101b5 0x37ce13c825d0156)) (q (w 0x35d26fac1e30235 0x24345804df787ce 0x37e617386de9603 0x17c26fdc4bf17a1) (w 0x1a4c33045f1884e 0x2cf62ee8b3c8d27 0x14526e6c58d1b99 0x10e40914bf997f2))) (q (q (w 0x37f62f9863e8247 0x4326ffc2450d85 0x2bf2700c0a9181a 0x19446b54e03844a) (w 0x381e1f78a809c0b 0x54a704c4bf1501 0xb541b24e0b8676 0x383e10d8ae89c1b)) (q (w 0x1b8a708c21b0dc5 0x148c2b3486f90de 0x1994330871b0b1e 0x318c12282430e86) (w 0x218c394824905d6 0x21bc369815b02ae 0x90e0d5830f0dc6 0x90a124c2b510dd)))) (q (q (q (w 0x86c124815d056a 0x134c4e642438356 0x1ca629285368493 0x6a40ad815713f1) (w 0x238c06d486f8342 0x14270ac0231c27 0x85c5e740518356 0xb7e16f89469c2f)) (q (w 0x273270cc9cd0a31 0x386e28b851909d2 0x7d270ec21b06ad 0x17c42e34e1f8436) (w 0x1d3429085f18b86 0x3886330866b0d1e 0x382a711c52705e5 0x17842e14e25866e))) (q (q (w 0x389e38d814b0a42 0x33ca714c2ad1445 0x38b67128e2b8ac2 0x7d2717c4d90c7d) (w 0x2cc12e4e318342 0x38d62fc863e9c67 0x16dc2da83950ab9 0x14522aec1d503b2)) (q (w 0x14b42a74e378c36 0x6ac6e74e398b46 0x38f60d582ea9c77 0x2e2a71fc2511495) (w 0x2e2e17782eb0136 0x181a6edc51f1bb5 0x18f266accd504f6 0x171a720c28104fa))))) (q (q (q (q (w 0xe9c5bd4e438a3e 0x2bda5bdc8eb1b2a 0x23ac6ca8dfd074e 0x15941d386229c8b) (w 0x31ea5aacb550bfe 0x391e0a885ff04f2 0x2c1a724ca011101 0x10ac2f74e4b84a2)) (q (w 0x1db2726c6130c2e 0x1d342f84e4f8436 0x21e62a988789ca3 0x394e13c827d0549) (w 0x271a72ac1671799 0x27346f04e578866 0x145272cc6691c36 0x39761f88e5b939a))) (q (q (w 0x92628b82490a31 0xfc44a189cd177d 0x397428b4bbf8492 0x39741f988b69cbb) (w 0x3e444f4e5f9762 0x35b66b686d89cc3 0x398e5518ad70011 0x3004732cdbf02a5)) (q (w 0x54c7128dbe9ccf 0x142c23788029cd3 0xc140ee834a9cd7 0x8841ae4e6d85fe) (w 0x39be18e879c8443 0x39c63ce84cb1009 0x76c4634e6b9cd6 0x15840a94b7396e6)))) (q (q (q (w 0x10d41d3848e9ce7 0x2f6273ac6230c42 0xad44d54bd9856a 0x1cce2f987329357) (w 0x1e22446c88d05f9 0x258273bc795097a 0x8ec3614e798436 0x1fe4076879c9cf7)) (q (w 0x39fe0b68bcc9cfb 0xd740aa82ad0551 0xf142504e8183f2 0x12ec5128a81121a) (w 0x54c6b28d868943 0x1eac18e883c9b0f 0x3a162fe86229d07 0xe223dcc7b91069))) (q (q (w 0xc343bd4e878006 0x166419f8cb89d13 0x3a2e1ca8b8e867f 0x3a3632a821b1551) (w 0x393a747cbe30b71 0x11bc30b4e4f8cb2 0xbfa748c65b056e 0x16243ff4e9384a6)) (q (w 0x3a5e420811c9d2b 0x1e7274cc2b71005 0x100c2e34e9b827a 0x4f457e4e9d848a) (w 0x63400f4e9f8cb6 0x174c0598898803f 0x3c4332418d8ba2 0x17dc3104ea181de)))))) (q (q (q (q (q (w 0x3a962e586209d47 0x3432753c1db02a5 0xca45d24ea982ba 0x1f840d588349d57) (w 0x54419b8c7a9d5b 0x1eac49a881c9d5f 0x24d63f08835107a 0x1f4c758c8850ffd)) (q (w 0x1e3c43e87949d67 0x8743ca4eb58f02 0x32fe0a78cbe9d6f 0x36fa75cc21d0f09) (w 0x8cc68b4ebb864a 0x3af61b383650462 0x142c75fc47d1005 0x3b0e2bb88609d83))) (q (q (w 0x3b1609b81410ef5 0x20f2763c33b1b7d 0x132c3d54ec988fa 0x3b3623888129d97) (w 0x333a765cecb1079 0x2cfc5e44ecf8466 0xb3c0a78189032a 0x3b4e42f8ec09da3)) (q (w 0x1e7276ace951009 0x50473b4ed7826e 0x339c2bb8a611db3 0x394c5e64edb8a06) (w 0x201474a86329dbb 0x20446ab86309dbf 0x10f405f4d579026 0xd82090c11b0242)))) (q (q (q (w 0x2a940a9443d8462 0x123a770c7a7154b 0x36544758bf10ac6 0x39d47128dfc8ac7) (w 0x10b424a4ee38be6 0x21b41f583cb109a 0x36744e187730aa6 0x3b961928b62892b)) (q (w 0xaa4232802d135d 0xd1c2a485da9dcf 0x3a9629e8ea49dd3 0x3bae4338543107d) (w 0x153a776c54d08c9 0x3bac30c82a108b2 0x104c7748ea5016a 0x37d619c8df48c33))) (q (q (w 0x175a21ec3390879 0x338c3104ea5886e 0xa9c1548ee7031e 0x3ba65ff836499c7) (w 0x357452a443d887a 0x15242944d5d829e 0xa9c35282d1133e 0x39c42854eeb84ae)) (q (w 0x20044be88049ddf 0x1f8c0d588369de3 0x20d43dc8dda9de7 0x376e41e8839105e) (w 0x31a273fc14f1cfd 0x1e443ca87810b12 0x9346ad4c698f1e 0x3bc677888029deb))))) (q (q (q (q (w 0x1e4c4328cad10ad 0x217e42f8eee90cb 0xaa42e886191555 0x15842a2853d1dc6) (w 0x18662f98d9511d6 0xe6c2a38b05092d 0x31ea1cdc45f08ca 0x2aac2e84bc5978a)) (q (w 0x2df2771c5f311d6 0x2c242324b7d8676 0x21d41544b0988be 0x18142cd8e5690eb) (w 0x2df22cdc63f0c82 0x180e19d85990c06 0x25141678d710011 0x15fc725895b02a6))) (q (q (w 0xbfc02c85a91dca 0x395e194887f04ae 0xa9c15481891ac9 0x14a44cf4eef99b2) (w 0x116433b4ef796c6 0x18842e5854f0056 0x2f042b082a9068e 0x79411a445982da)) (q (w 0x3a3e74785b69df3 0x2d0665f82851681 0x381e7658e070f25 0x292a77dc6071799) (w 0x154c4c14efd84f2 0x3bfe01681789307 0x22d41198e3f0691 0x2f3271fc36506d2)))) (q (q (q (w 0x1e3a68dca4b1a36 0x54a780c78100a2 0x14441a4f0384a2 0x16246554f058fc2) (w 0x20ac2ef8c6c9957 0x1ada416c831105a 0x3bd40a946b7843a 0x5b412b85a311da)) (q (w 0x162451648ed967e 0x3bd42a48c2e98db 0x3c1e2d18257167e 0x3c260048db902a5) (w 0x95c2d18d5d1ab6 0x1c2c73587f69ab7 0xfbc4324e6b90b2 0x219642c875110c2))) (q (q (w 0x1e1c3cf8deb1025 0x182c281886508de 0xc8c1928cfa9bd7 0x315a67dc36506d2) (w 0x5e40018d21021a 0x35c77382a90826 0x132c6454c57957e 0x3b1442f8ec11d92)) (q (w 0x3b0a785c8590e16 0x83c2d18eb50282 0x140c15480d719ce 0x3d4096806f0aee) (w 0x5b422c836918ba 0x2b7a75ac1ef15be 0x340a22cc1ef08b2 0x12bc4064f0d862e))))))) (q (q (q (q (q (q (w 0x339c06b8874895f 0x116442f887588ce 0x116675a8ec50a06 0x2a7c0968c4b09e1) (w 0x2fc1b78c5d01ea 0x219c2fa8cd7091e 0xce45cf8abf0c42 0x123e15480d706ca)) (q (w 0x219e2bb8edb10c1 0x3d4096805709b6 0x123c24883ad18ba 0x64c22c83f90716) (w 0x35c67a80d314aa 0x65428181890552 0x16a40f78adf06d2 0x217a1c5c1ef08b2))) (q (q (w 0xfe61c583ad9d8a 0x123e06b8ce318ad 0xe2c2478ce907f1 0xaa21fcc1ef08b2) (w 0x94406b8c5712da 0xfe4785445998c2 0x7bc2d4438b8716 0x123e513879c87f3)) (q (w 0x39aa248c4710f3d 0x263c0e244db9d8a 0xda469e8ade838b 0x217e1c581ef173e) (w 0x318465f827906c5 0x11f4703496d9df6 0x7bc2d1896d10ca 0x263e42f8ec50716)))) (q (q (q (w 0x312e5e48b410c41 0x1e5262bc6b70ef5 0x1ade62b8a270d6e 0x188c5a085451799) (w 0x312c2a886b708ce 0xe2c42f8ec503de 0x123e762848e8d6f 0x1e5441e83ef1b39)) (q (w 0x1adc43a8ec5091e 0x31a21f7c85f0a06 0x212c496872d1306 0x25b44328ddb0eea) (w 0x217c762898f07de 0xe2e28181ef0716 0x3d41f7cd210011 0x2afc69f812b025e))) (q (q (w 0x34dc630448f9baa 0xd241288e53050a 0x7bc1b283690462 0x230235bc38b091e) (w 0x5cc62e485f80ee 0x1dc02d48658012 0x21d60698ad680b7 0x24bc4b6ced71385)) (q (w 0x2d066ea8008931f 0x31766918c5790ea 0xe2a634c5df10d9 0x15143104cd798ba) (w 0x9e4729828518c2 0x2e341b482310692 0x1ea44ba87aa8a8b 0x339c4e181370f5a))))) (q (q (q (q (w 0x2442f8503125e 0x8c41a48d1d01ae 0x21d41b28369060e 0x1adc66b854518ca) (w 0x327a1c5c1ef0716 0x348c00445459936 0x48419c8d188d6f 0xb2c07a812d009a)) (q (w 0x339c4334c619a46 0x4ac07c82d10a06 0xe2c63086b701a6 0xce45b58366993f) (w 0x2fc1b784f102a6 0x118c579840d092e 0xb441658503193e 0x4ac07c8d23059e))) (q (q (w 0x1adc069812f004e 0xeb435bc38b18c2 0xe2c168850319ce 0x2c242a58ea496d7) (w 0x4146084b0988ca 0x327e2e7854e98c3 0x2b2266bc0530105 0x14c66b8005190e)) (q (w 0x2dac06b812b025e 0x31fa5b5c6b703de 0x432671c00502f2 0x4ac0978d1d80a6) (w 0x242098af29a7f 0x4ac0978053021a 0x2dac67184db01ae 0xb3c16881ef0d6e)))) (q (q (q (w 0x348c5a046b78716 0x217c485800896d7 0x263a752c8751c0f 0x3174752850319ce) (w 0x3ad61c582d10d6e 0x22404683a50079 0x2e445848c7e9db7 0x35c2a28259082e)) (q (w 0xe2c16885031d6a 0x8c40a94b098d6e 0x4b40278edb1d6b 0x338c787c00900ee) (w 0x7bc35b88751612 0x1ade1c582cf0596 0x2c260958cd7025d 0x379c0904f1181ae))) (q (q (w 0x2407a812d009a 0x339c1d68f139a46 0x140c0f78b471e22 0xe2c16782d10596) (w 0x261c09743ad8d6e 0x3c5e06b8ce31e2b 0x34c09580f910cd 0x3c5c67384db1e26)) (q (w 0xb2c28181ef075a 0x1adc1c582cf05a2 0x219e43a8f12875b 0x219c5d68101131d) (w 0x339c16582cf075a 0x3c3c1c582d10a06 0xb2c16783ad10ea 0x119c77848678716)))))) (q (q (q (q (q (w 0x151409580b108be 0x1adc1d6886701ae 0xe2e1c582ad05a2 0x1df20cdc19b0755) (w 0x9f466843ab83de 0x13f627e8dfa875b 0x3562301c1510c05 0x93452e46b78156)) (q (w 0x219e32c88808efb 0xfea440c64b166d 0x19444c143fb8ca2 0x263e2718a7c9307) (w 0x81252ec42f1a69 0x51c2ae420581fe 0x29f61688bc88abb 0x3a3a59bc14d1925))) (q (q (w 0x4cc02f4bc98c92 0x2cce32c8b3280bf 0x263a649c5270ba1 0xe845ac498f8bf2) (w 0x28c61878a308743 0x2aa20fec2cb03f9 0x192c5084aa98caa 0x2d6602b8c549423)) (q (w 0x1ed40958c9d025d 0x1ff46548856993b 0x10c41b983c099a3 0x2ab21e0c939083a) (w 0x4b41b0830103b6 0xda21b0c0f7064e 0x2a824b1cc4b12c6 0x21d4096812b00ee)))) (q (q (q (w 0x312e43a88fb1543 0x34d61918ed102a5 0x2eb40118b590011 0x3566083812d0256) (w 0x7bc76289631cd5 0xe2c625838b1bb2 0x40c50f8d5c92c7 0x95c6ad800916ea)) (q (w 0xda25bacabf1ae2 0x7bc4b188ed1ac6 0x78c11a48ed8716 0xc9c691812106ce) (w 0x258e16582cf01ee 0x23b416881ef09b6 0x312c1c544db8716 0x9c60b44db89b6))) (q (q (w 0x32741c548ed95e6 0x23e260bc4db01ae 0x36e477b82ff02e6 0xa9c68c82d1064a) (w 0x35c60b82570d4a 0x3aaa1c5c38b09b6 0xca477a874103ca 0x23e60ef815289b7)) (q (w 0xb3c16586bd02a5 0xd941b38b8d09b6 0x136e1c581ef0652 0x34f260bccbf1af5) (w 0x8cc7614c4b997e 0xcec19b815306d2 0x3b1264ec38b06ca 0x54c1b48a230466))))) (q (q (q (q (w 0xcdc19d8ce7193a 0x32761c5850306ca 0x12dc6adc8bb02a5 0x36e62818ce71386) (w 0x3b1419e8c1706cd 0xb3c1658db91cd2 0x305e1c581ef193a 0x180c64ecd3d02a5)) (q (w 0xcdc1b484db182e 0xa8a69ec38b06ca 0x346469e4db982aa 0x305e1c58c170c06) (w 0x2d0e0728b431109 0x34f619b8cbf1a21 0xda419b833b1939 0x136c60b82d1171a))) (q (q (w 0x13dc78044db8716 0x305e2ba852889ef 0xd9c65781db0391 0x13da6fdc32910fe) (w 0xda418381891766 0x1c2c6ad82cf06ca 0x34f44e18859096e 0x7bc1c584db1bf6)) (q (w 0x2ece1198ce089ef 0x3b12670c2cb1b3d 0x15dc5304d3d9446 0xd9c11a88bb096e) (w 0x34f41678ec5067a 0xe2c2818ce709ee 0x2ecc0a944f783de 0x338427b8a619d8e)))) (q (q (q (w 0x185440144f78716 0x1774284870f109a 0x8d45ae8b7d096e 0xb3c762833d06ce) (w 0x15dc7618d3d055a 0x140c1c584f719ce 0xe2c6708a6103de 0xda430c8b7a89ef)) (q (w 0x140c26d84f705a2 0x364477744db8716 0x343c4d744f78d7a 0x3b43d34619935a) (w 0x1c3e02886c30d7b 0xd9c0f28c9b15d9 0xca43a087b506ca 0xb3c6324aed99c2))) (q (q (w 0x35c0978f17130e 0x2d1c5308cd6930f 0x4bc6708aed130e 0x37ea530c0d70256) (w 0x13de67080d709ee 0x4bc0298c6507dd 0xd9a1f7c0d70256 0x173419e863d1df2)) (q (w 0x9420982ab021a 0x14c64d800915e6 0xb3c06b812b025e 0xe6c6714aed87de) (w 0x298427b8aed082e 0xb441f782cf01ae 0x140c1c584db07de 0x1624411438b83de)))))))))) (q (q (q (q (q (w 0x179c1648d6089b7 0x185c2da85b90bd2 0x1c5ac42c98c22 0x162443b83fa89ef) (w 0x29861c587fa90ef 0x2b7a5aecc6510c9 0xb2c6604d0f9cfe 0x1a0466683749a7b)) (q (w 0x35646adcca7199b 0x35865308365064e 0x25f217dc23b05f5 0xc940a94d9f88ea) (w 0x274465783be9bf7 0x76c77c83f91cd7 0x35646fd8367046a 0xb2c1678a610d02))) (q (q (w 0xe1a6b0c1ef1ac2 0x329c6be854f01a6 0xd84192816d032a 0x35641b2836915be) (w 0x124a1b0c5a30a5a 0xfdc543c519150e 0x35841b08963194e 0x29840f786811ab2)) (q (w 0x202c43b880c86c3 0x312c56f48779026 0x258e0f7836106d2 0x12dc28a846712f9) (w 0x83c1b3830712ea 0x34b423a88b29897 0x3d41df89d09ac3 0x3be40f181db0242)))) (q (q (q (w 0x348c6008367046a 0x298434083f91ab6 0x258c16582cf03de 0x177c23a885c9ab7) (w 0x3ada43bc8771ac2 0x7bc6ed88771896 0x4ac5d6897290ef 0x274425483bd025a)) (q (w 0x25ce11a8ef903b6 0x4b2625c6b30fa9 0x12a41de8ce313fe 0x251c0ee81e90b0a) (w 0x199c26b897306ce 0x29846ad8877199a 0xab4295836103de 0x22ca254c963059e))) (q (q (w 0x203c41c84751a8e 0x12a64b182ad0952 0x20c1b880571899 0x242c464812d199a) (w 0x329a43bc1ef168e 0x2d1c43b8ccd1e26 0x7bc68782cb059e 0x359c2018a0890ef)) (q (w 0x130c4ba4963903a 0x258e6cf896292e7 0x201c60089730f3d 0x201e18388131022) (w 0x29841b088770951 0x2ecc68b8cfa86c3 0x282a254c3611d76 0x3b43d6487784f2))))) (q (q (q (q (w 0x7bc43b8d1a92e7 0xd942548bb310ea 0x37545ae487786c2 0x24b45e449ff8692) (w 0x258441a4a0b9b4e 0x296a626ca0b1ace 0x313662687e31de6 0x359c3f084031509)) (q (w 0x168c6264cfb903a 0x3941ba8421060e 0x2a1c1f28087025a 0x27fc1338b9f194e) (w 0xd84254868110ee 0xd941b481e1041e 0xd8443a8e0714c2 0x3944b1880490ef))) (q (q (w 0x3b6c03b8009175a 0x21d40a98b0303ce 0xb2c732880706be 0xd845d98877055a) (w 0x258e0f38eda900f 0x1d8c2f48be317c1 0x108442c885d1166 0x1ea41ba84750986)) (q (w 0x20e43ef883b1036 0x3a946538807101e 0xab416581531606 0x2ecc34084a910ee) (w 0x20f21b0ca6106c2 0x4ba210c7ab19f6 0x34b2254c0d31a42 0x14523d4c8b312fa)))) (q (q (q (w 0x2ffa091c4e50246 0x78469a48079606 0x9e42d18a4a901f 0x3bea43bc349029e) (w 0x21dc19a8a7d1ce6 0x191c62d81ab1046 0xe2c0f7880f0fb2 0xda40f0820f060e)) (q (w 0x21de1b08b8d05a2 0x27fe0a7819514f9 0x233221ec43d0691 0x24689894300c6) (w 0x298616886230916 0x19f6000867d00e9 0x5cc43b8c6514c1 0xa143108e530abe))) (w 0x2b7c21e82791496 0x27fc5c681e1101e 0xd840f782d106d2 0x6c3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(9,10847144907794660253719),(10,846849518089057878094811643976),(12,129659876868988179732037639),(13,7674746351356946292876),(15,126455515504777),(23,9187577560622870315190),(24,693273021172001792512732831754),(25,3099395306545140080649),(26,1135012671898730652),(29,954875282531164297),(40,38689574254271261716135983),(45,13624287371),(47,703177749821736581388625387526),(48,13651113095330943262770),(50,1581151),(53,66498447057536491931697290),(61,6494042137350181625991),(79,916177787583101432530488442964),(80,990908476791406732),(81,8117522258919379148940),(90,1099011914909573335),(125,102814874558598),(126,10537361542),(138,1094495120471548039),(139,1094498968963571829),(144,6936786505969716838540),(145,1013427026764472460),(147,84672462856331),(164,174243515532930815350438074963846827999279),(165,222104838832168),(177,1842038771873669164),(178,747804643539490373091471999016),(180,788223404620783751),(186,574474002033400409435051335854),(187,4612109392530448465962),(189,55919534564749182701256838),(198,9003105606937009922230),(204,15638143161),(205,15637487750),(209,32340684347767820887670790),(214,15101264077),(216,17531343052985563827470346),(217,32038452888361113923944458),(226,102266259734699),(254,7121285486199667286183),(258,842273747377643667),(264,1747432393037717551),(268,235228254575038016285747322894),(272,96718788228417968478093329),(283,105564995960976),(284,8634112159971199967296),(289,4612167939325604323375),(292,136904298946768),(293,34456525915544702910005266),(314,126034796609696959604080660),(321,195164521971718),(333,465521978879489530049099808910),(335,1139540462862344349),(351,11806492703664504217632),(356,7627097173532180577965788639920145),(365,136352328261814),(367,76171477072064794515128476),(377,9335174031210683580598),(381,846779545692618803),(415,9335174031210683146397),(418,138553499058305),(419,1121502422369714342),(432,623994927707994102503903576111),(438,216059672625224),(453,7121267441558950232111),(461,626472622245376600604285747350),(462,1049465171511795922),(463,936858133631975564),(464,1135044011537080521),(469,105562780344367),(470,139103925903541),(471,1630433370859986986),(475,32039338462685439289786378),(477,8302021236950171861131),(480,73148646149317537614151818),(483,1630361895557636173),(487,36271648864101102147436584),(490,130306826453197),(491,120409141239978),(497,11745280135),(503,14429913271),(506,103366643761291),(508,15705358383),(509,1657391190574424112),(511,27506272503542194532073478),(519,972895731307430035),(528,41875712444604633545733619157891268695),(544,309521584070567438007828676663),(547,11142315338119445266446),(549,9150639008432972570679),(554,133055739748507),(556,41875611062275942307743137502560895132),(560,69521204589670402100478086),(565,1824024375511933004),(569,11585118278274758623261),(577,136903762043084),(583,1094475876802994321),(584,963856088674541596),(586,2596455474971368953488855702110240),(592,38689205319406831163146266),(596,12349530247),(599,1053965472469172313),(620,139103053766856),(621,1053965466496508000),(622,9335110971468977643707),(623,127008090284167),(633,1139540462124204220),(634,1135030266232520860),(635,73148092724462484783751307),(638,12765583798204147130397),(639,1540284404713799735),(640,12618090910408166268998),(674,118209782104209),(686,111234457636805684796825645),(689,626472924476808986263375249577),(691,13355929156955920621615),(693,517286689427102108695301729244003095109658),(699,9664471121),(705,604188190085763263703031169171),(710,1835103),(717,5132063721132004319698892843548845),(728,316949223642192429954210660384),(736,4722888963654916227154),(760,921139219441970303187357696050),(769,9335169527061300125869),(771,76171514204267911373553831),(780,69521278376646695999209622),(782,1121524415823773900),(796,1058469622188712090),(803,28992077918),(814,9039899997201130422428),(815,436900845263970352),(816,213308745809960),(817,213310893555784),(818,222652312666118),(819,15101296841),(820,123708816728209),(821,224853617901608),(822,139104060407869),(823,106115221586095),(824,3023169),(825,139104060383445),(826,3547451),(827,119311374540934),(828,216057524879400),(829,3186959),(830,81073590392406022),(831,240188780772721979183956623392),(832,136354543091917),(833,3449113),(834,3514649),(835,1013428677844312214),(836,3416349),(837,181972664418344),(838,220455571390504),(839,3187043),(840,3187015),(841,162181455118376),(842,11745312907),(843,32038674276311596202786826),(845,38689869460746878073749542),(846,162183602864200),(847,222656742391880),(848,972895730502123655),(850,1094477526070509718),(853,4722789847075960176654),(854,3547439),(855,34456378341592113233592338),(856,1139516820677845160),(857,1116994968142667834),(858,3350845),(859,103366643605651),(861,1139547611231781084),(862,8633778846318163615771),(863,3547447),(864,1094495120471548054),(865,4722789854223926706202),(866,3039547),(869,1116994424628740273),(871,136355885244595),(872,130307833077937),(878,3547457),(879,4722789852024635015190),(880,3099395317538511470598),(881,11806479192865622130736),(882,7464233779847474707328816963518536),(883,563003285842886688),(884,224306009833544),(885,284754017687187866719888007194),(888,3911088087781599674378),(889,1657454963590823984),(890,3911052058430999183366),(891,3187027),(892,3088727),(893,2842967),(894,3449175),(895,3514711),(896,3383643),(897,5534599734548390174802),(898,3039579),(899,3514715),(900,1094480825008169104),(903,4746470123235842543263971713368111),(905,1099011914909311159),(906,837771247530205330),(908,37783396497499936804028481),(911,299612622962906827622665551919),(912,12550643862),(913,3481959),(915,1040450275608510665),(916,108211921663782136115421222),(917,3416427),(918,3481963),(919,11142297321521979711530),(921,76473745663672971553325268),(925,53174251825758666165099982740552876064),(926,14631485535),(927,29319808829428677921341469),(928,9335169527061367193780),(929,213856219643910),(930,14698127502),(931,3449203),(935,824256598411174023),(938,1094477526070542490),(939,4722911475055714828344),(941,3099395317540793450536),(943,96718788228419618752167965),(944,7708226811039760795010483903692857),(946,4722929491653247598652),(947,117659959246994),(950,4722789856972772868128),(951,3039553),(952,1612380482799722594),(953,28186771550),(954,28455207006),(955,28723642462),(956,8486331036855090684078),(958,8966135536155247419546),(980,5111781307897664034773887619891256),(986,14429937811),(987,1008901983707070513),(988,9150639005139001606187),(1027,869298643206906001),(1031,76171513983568989845381297),(1046,7707939644316080791568356947574844),(1055,1094495120471548102),(1056,14832836817),(1057,3383655),(1058,213862662881379),(1059,1117019166458323040),(1060,4612109392529710120989),(1061,1117019166458298457),(1062,3449209),(1063,36573806500511514420969504),(1064,1116998823077920948),(1065,11806344084876599492625),(1066,3383599),(1067,1693419988130259032),(1068,27717009502),(1069,4722911475605000609830),(1070,4722911482202540408888),(1071,14698029195),(1072,4722803383716452892704),(1073,3383611),(1074,1040432681274458250),(1075,1441187618644942880),(1076,69519986937908557633470598),(1077,4722911482203211546680),(1078,544999333499224152),(1079,2176963526717933445159),(1080,100615380738099),(1081,119311240405195),(1082,12282110087),(1084,4722911475055714762800),(1085,37480722275684918531293224),(1086,37782879826509344557883406),(1087,1094478076094898346),(1088,1657393389329195085),(1089,1585320401457315857),(1090,11142315338119512449038),(1091,1094477525801844870),(1092,118209782169742),(1093,69955552220664109067963232467118645286),(1094,8633923006042299809964),(1095,1135043461982658745),(1096,14020088512500382261301),(1097,1657391190573965353),(1098,13423141001),(1099,118211527385238),(1100,837771247731761298),(1101,139104596893867),(1102,309513724207903388917081309210),(1103,123709823869082),(1104,76171477090079192823267484),(1105,3514721),(1106,97021019827457707991564320),(1107,3449143),(1108,3121473),(1109,3416379),(1110,136354474958935),(1111,9298010295745849467036),(1112,9298028310144627409052),(1113,4722911475605470642232),(1114,12953518253),(1115,139103322218696),(1116,138554371612865),(1117,139102986444973),(1118,139103322202266),(1119,3481903),(1120,14698004619),(1121,316932297315487604913977212942),(1122,1040449725651321031),(1123,869297544030929050),(1124,120406926311558),(1125,14698111110),(1126,7674746360701251584139),(1127,36574286084320138514333728),(1128,28714386540302495658541078),(1129,28714386562823241903374358),(1130,1414228693312036890),(1131,9335065931624279081170),(1132,1204366),(1133,38689426680315922522431502),(1134,133605831188693),(1135,106115489980589),(1136,139101174358189),(1137,15705268371),(1138,3416445),(1139,9150593972441799458873),(1140,106114953126063),(1141,1139547611231617208),(1142,73148055835457595490033799),(1143,1139516821147631770),(1144,842270997189091467),(1145,316932297315501116812438011930),(1146,120409073827982),(1147,9597706286),(1148,130304208887976),(1149,12550627462),(1150,96217603424395),(1151,102816082477195),(1152,1139544861244612796),(1153,2580791),(1154,1121530462063894697),(1155,1139547611231699122),(1156,14698602643),(1157,14698340499),(1158,3416411),(1159,136352327803005),(1160,1896072624640409638),(1161,1139547611231748312),(1162,16644571265),(1163,16644833409),(1164,136354475802753),(1165,136905573990457),(1166,8486484121853924925523),(1167,8929260079443331440723),(1168,1134992872366907451),(1169,8486340029205837258813),(1170,9298212941231439749181),(1171,1612355193964904486),(1172,8634085096041432768608),(1173,18438258805648117498970122),(1174,3481969),(1175,1135030266030686301),(1176,8486326530506415587462),(1177,134154512908402),(1178,6369300612288459218998474782474287),(1179,96718788228417968880746513),(1180,1053962723422060682),(1181,846779546565034131),(1182,14056995480657136648224),(1183,37783211921949166198521888),(1184,8486484158686758821927),(1185,123709286916241),(1186,1035943925054292115),(1187,9298010295746184970396),(1188,1053958323832209555),(1189,136905573990569),(1190,118207634555014),(1191,14429642890),(1192,102816753819802),(1193,1445688469694595098),(1194,235228254685759019721720832026),(1195,120410617782426),(1196,8633918497494601515146),(1197,1094498968359362743),(1198,1918659564040838266886),(1199,3416435),(1200,4612167954170420625456),(1201,57128239009920278510813318),(1202,123709823754385),(1203,13651153631026661179442),(1204,111830250545370408382062647),(1205,2580783),(1206,5755960665082306461784),(1207,120960977617083),(1208,599232499111769452597506089134),(1209,9297861642867312123931),(1210,4612231017210527318076),(1211,13208332681418425950255),(1212,105561505374267),(1213,3121467),(1214,4612231017210527285304),(1215,14020592919508079771708),(1216,96718788480624496352821280),(1217,13577348630436500594705),(1218,13872496535615719538744),(1219,73148498557339006703952046),(1220,139104060407925),(1221,2332712332674627857776404397793306),(1222,11476877451),(1223,9335147004664445837516),(1224,1117027414004408500),(1225,28714386558319643081285654),(1226,136902151184556),(1227,139104060407989),(1228,11585073225236054728730),(1229,842272098110234792),(1230,120409074057386),(1231,76171477315281164759933111),(1232,1134992874514653275),(1233,138546586230899),(1234,8006823787225169404044),(1235,1139544860908855483),(1236,14020102025498220789820),(1237,136352327213111),(1238,1035946125889290383),(1239,1035946125889290374),(1240,73148314112430563477078228),(1241,1094495120404332698),(1242,1657393389530382384),(1243,3449191),(1244,1013431426891849943),(1245,1058469622188753101),(1246,7084252354570109820987),(1247,995413729243439254),(1248,972895728220422279),(1249,4722803383716721393696),(1250,76473561110659443088392348),(1251,1053963273782313164),(1252,123709622509772),(1253,1630371791766110250),(1254,136904298930380),(1255,136352328261805),(1256,1090000867967975594),(1257,1013428127350177942),(1258,8154433776310325674119),(1259,76171514204267913521299656),(1260,123709890977992),(1261,1728659),(1262,13872528070710125060152),(1263,113643749973274493660618808),(1264,869296994879168658),(1265,864792845495984296),(1266,1121530463070650568),(1267,1121515066820534441),(1268,111225898257474144967196711),(1269,1035928531287302278),(1270,12953518129),(1271,995414279334830278),(1272,12953493680),(1273,106115020210320),(1274,15436898479),(1275,1859759),(1276,17833685210871661313736710),(1277,136355885326525),(1278,134156727500975),(1280,21542994014),(1281,10335953035),(1282,1139544311555645621),(1283,106115490046121),(1284,4722789871818260496410),(1285,37783396398407549251387440),(1286,1121520016703504534),(1287,11806479192865420607517),(1288,563008783602286640),(1289,120409141239986),(1290,7505387856700126030729720984199195),(1291,8670992152169519997106),(1292,1630371791766306890),(1293,134702725243050),(1294,1657384043413250121),(1295,8966176068551893532811),(1296,133605831123122),(1297,139101174431901),(1298,27918336094),(1299,38690238350587407785787421),(1300,1163291),(1301,25569525854),(1302,4722929496601989464156),(1303,123709554401361),(1304,37782916774043986778587184),(1305,8966176068551625236614),(1306,4722789853673566847002),(1307,15975443353523779272733),(1308,13624361099),(1309,4722911470107442470962),(1310,118761685926023),(1311,436900847076180033),(1312,1139544861848600785),(1313,1035946675981140168),(1314,1121523315305275561),(1315,9187577553475373555912),(1316,1121520017039089872),(1317,8486331036855090659496),(1318,9187514495383203635400),(1319,130307229155533),(1320,1612355193965133894),(1321,2596388618048186536256528225402902),(1322,869295345343209638),(1323,950360688727310483),(1324,1121529913046130869),(1325,4722789854223926640666),(1326,123709354041488),(1327,128106058154153),(1329,9187514500331140169928),(1330,75264598406563314047271062),(1331,15101263953),(1332,14020628948305098539068),(1333,7707932213048403402548177932091452),(1334,15101296729),(1335,1612413468148555846),(1336,9298276039463033012434),(1337,4722911475605470642231),(1338,1058466323049701515),(1339,8486515702034347999432),(1340,28714386558320192837099546),(1341,12013715603),(1343,1139544312227045589),(1344,4722803383716721328160),(1345,13577817066922234937392),(1346,38689094629935189986861085),(1347,1117016417009008840),(1348,106115422896285),(1349,1139544861982859464),(1350,1228827),(1351,1228939),(1352,123709555376328),(1353,1441187618577834016),(1354,11745247375),(1355,1121530462130938039),(1356,95667175825457),(1357,1139544861848600780),(1358,1842040971433844776),(1359,120956816359563),(1360,12282183825),(1361,12282159242),(1362,869293695941542045),(1363,563008784273490000),(1364,4464535439940503601184),(1365,119861331779735),(1366,1053937981860438159),(1367,36573806468974221797482528),(1368,69290938346567771454956415572857290778),(1369,134156726722611),(1370,118761685704775),(1371,981886983818403975),(1372,1228815),(1373,139103322112205),(1374,264944558653512676857186967592),(1375,133603012305043),(1376,74053679865639836947251232),(1377,73450877460088965743984778),(1378,990912328639324365),(1379,9187573047126564462797),(1380,1040449725516931207),(1381,12952510513),(1382,8929070911221921120426),(1383,1121522765885251784),(1384,4722789856972772933664),(1385,63145348290971402350547985950191345693),(1386,14020088512500852416604),(1387,10067517575),(1388,12282085511),(1389,4612176956971091918888),(1390,15200986377992186560592),(1391,869295894830579856),(1392,1261591),(1393,221207),(1394,12952510521),(1395,37783396497488939070218272),(1396,4612109392530448449568),(1397,38689463510759173253365792),(1398,626471110054913256511373688978),(1399,9335169527061367455956),(1400,118211594076231),(1401,118211594018951),(1402,8929066404873044705419),(1403,139103053611165),(1404,9335169527061367455961),(1405,1441205211435073592),(1406,38689094508320405579890717),(1407,8929206035155875692742),(1408,15385534868678362488858),(1409,106114483200145),(1410,1139544311555875029),(1411,1139544311555596466),(1412,95667579125894),(1413,5030639288272559713689123910205587),(1414,118207567044679),(1415,1040432131183132807),(1416,14698373270),(1417,1058466873409224843),(1418,76473192009122789901680778),(1419,1139516821147566234),(1420,1040450275608019079),(1421,1089975025887764626),(1422,73146911988722182323912850),(1423,8929066404872709161106),(1424,968390481809039495),(1425,8965959886421984624774),(1426,15200693613226860347424),(1427,8929215044004330766538),(1428,8929282601297611768013),(1429,101167351947411),(1430,777500098112323837167787278395),(1431,11806479223652350386217),(1432,70729097265498520244568235),(1433,940931148534689183821977886780),(1434,1058452027854921882),(1435,8633913997743332073614),(1436,1089990971021205705),(1437,8929264583050610270409),(1438,1666466566462398514),(1439,1094477526137757862),(1440,86321461862534),(1441,11142315338119512449051),(1442,8929061901822569136274),(1443,1089998115900416135),(1444,136901546647641),(1445,136905572950073),(1446,1040450275608289415),(1447,9298280542513307295960),(1448,96718788498638895130804256),(1449,11806479192865622065184),(1450,76473745605103084304244904),(1451,1139539913106481325),(1452,599229175598796675348692066443),(1453,7707632599820202773146737561706528),(1454,127005942538378),(1455,1103514961828012178),(1456,139103322177736),(1457,8966176069101918019757),(1458,1094498968963268755),(1459,139104597278893),(1460,9335174031209609765079),(1461,100615851221126),(1462,5132066197314388150353245138157755),(1463,1094478076094898330),(1464,1121529911972421813),(1465,869297544769151130),(1466,623996742166634682925601710254),(1467,123709555286215),(1468,136904298856649),(1469,9335174031210347692209),(1470,1139544861915488429),(1471,1121530462131069129),(1472,76473745636648624875774153),(1473,76473708765686172778922184),(1474,3173218324833016274950),(1475,8265136760399987286172),(1476,224854490382385),(1477,6368958884011645846577117779017768),(1478,136902151209143),(1479,36272091640008665385730100),(1480,1094493471136735379),(1481,1121529913046376658),(1482,73753441132041179422449815),(1483,1094493471136465043),(1484,851282596369686674),(1485,1094477525197996179),(1486,121510196502728),(1487,106115221594269),(1488,1089990971155439762),(1489,15200693644017212915800),(1490,76473708765685620539818156),(1491,12618090910408166268950),(1492,9150454358104572559533),(1493,309521584070535900715876286496),(1494,12282183827),(1495,9187568543526937108682),(1496,139104932864208),(1497,106115154387089),(1498,139103322202320),(1499,134705812611288),(1500,9335174031760506552529),(1501,1139547610023698649),(1502,1139544311153000629),(1503,136904298946705),(1504,1121523315305357481),(1505,134703127953589),(1506,1139544861848338609),(1507,9298280542513306992820),(1508,111225787635546051230203952),(1509,1121523863249158325),(1510,8929061902373466046630),(1511,4612231018311045414952),(1512,104575551798932480008347677),(1513,62478746394127924395127306217507848288),(1514,118207835914375),(1515,846779546028163211),(1516,136351656190009),(1517,94018647244934),(1518,38690238337060664039112752),(1519,68010231737541454230691894),(1520,114852675792881974466011165),(1521,4612231013912730566708),(1522,1058448728715903115),(1523,37782879826512643830841361),(1524,34456378341592113233592347),(1525,123709890822301),(1526,120410617757883),(1527,102816485294234),(1528,133605831155925),(1529,981904030141407378),(1530,1139544860908757171),(1531,12550643854),(1532,1117016417411711188),(1533,1094478076094881962),(1534,1117027412326662344),(1535,869298643475431581),(1536,106115557032093),(1537,139102986313901),(1538,1121529913046163637),(1539,118761685434503),(1540,106115557187752),(1541,103366643761299),(1542,117659959222411),(1543,12617998490),(1544,1094495120403939478),(1545,6899906535768877908119),(1546,235228254575074050580727201814),(1547,15906685155),(1548,102814740267142),(1549,98416425255046),(1550,8966135548799832473746),(1551,114852675792886373519163437),(1552,28714386558319642275979286),(1553,120410952777862),(1554,42041784876348427154792627861454028955),(1555,8486488680432355401862),(1556,1094498968963571890),(1557,1094498968963571893),(1558,73450582456316567458594962),(1559,9298276039463032750258),(1560,837748699420827695),(1561,38688024552122086167150614),(1562,14429569159),(1563,96718788228419618215272465),(1564,1441204111923413009),(1565,111829918476942290041921591),(1566,73147133372170714242826386),(1567,138554371711148),(1568,1878064824006098994),(1569,106115489996969),(1570,4722789847626051567654),(1571,11437499272096421175334),(1572,128107534688406),(1573,1117010367815032890),(1575,120410684416142),(1576,1139547611231699154),(1577,139102919409821),(1578,599229175598864247485581377675),(1579,100615851229329),(1580,1693419988130259031),(1581,1072111691360620170398830813226),(1582,12282208401),(1583,8486511180284925698087),(1584,1094495120403906699),(1585,11585118260682304167978),(1586,12349530259),(1587,1139531665762648237),(1588,4612231017211131314264),(1589,34760122488061008650936342),(1590,4722929496601922355292),(1591,10537255051),(1592,9335174031210079281335),(1593,102816753819818),(1594,76473487157030168680571050),(1595,995415378779332754),(1596,76473560948512811589664939),(1597,1139544861848338604),(1598,130307833036971),(1599,12282282131),(1600,833262149740863630),(1601,1008891537675518010),(1602,968389380887666823),(1603,601703846640862854327546560650),(1604,837755299107913761),(1605,1116978476005138460),(1606,4206317070397085155368),(1607,14429692051),(1608,1013422628717961364),(1609,1099011915513651410),(1610,8966153565944704819334),(1611,118209245298823),(1612,968374537145409671),(1613,9799082127),(1614,73146875104243433854083244),(1615,73450803871286449283686566),(1616,14429905050),(1617,73146948904731627220058258),(1618,806229005225246854),(1619,1135030815786868892),(1620,138554706436213),(1621,8929278042715825545325),(1622,9298248963432396005392),(1623,12617998475),(1624,76170628665970186218274972),(1625,9298172442927037055132),(1626,1022435877099028680),(1627,6936818046562083356826),(1628,1139547611231781052),(1629,53199082445646305766228104),(1630,53199082445646305497776263),(1631,99517682008208),(1632,106115422945461),(1633,1139516821147656367),(1634,1139513522210095274),(1635,12550520971),(1636,15100223569),(1637,1135028616763613340),(1638,1117016417008943248),(1639,136902151110825),(1640,13873086583592023171160),(1641,15100256345),(1642,76171514204267911373545639),(1643,783711556978466950),(1644,1139516821147680944),(1645,53332488683585),(1646,9335174003719671251113),(1647,123159664599129),(1648,139101174423733),(1649,1035928531287474323),(1650,14295900304),(1651,136354475982937),(1652,14362091609),(1653,1103483076057931942),(1654,1139516820946280621),(1655,8965946382771740352687),(1656,968376736503939206),(1657,1121530463204679852),(1658,1044958273215070297),(1659,6936818041062713122950),(1660,9298167934925336166493),(1662,123709756252314),(1663,123709488234700),(1664,68009899714159784504950952),(1665,1711436585058926652),(1666,990912328639283375),(1667,73146875099735434166681735),(1668,37783211921949165929889821),(1669,120406858768467),(1670,13208386729564038815782),(1672,869298094457921712),(1673,9187577550725185020087),(1674,119860794843274),(1675,869296445190406312),(1676,106115288719532),(1677,599232499111769452597506064552),(1678,8043618171440365453455),(1679,8486475169636828758150),(1680,101167351849095),(1681,12282208403),(1682,9187577528183787217063),(1683,136902151168176),(1684,9187577528183787217046),(1685,864776896872185889),(1686,1135043460975263849),(1687,11745337483),(1688,85221950218374),(1689,10067525766),(1691,1099011915244781735),(1692,936828446616674440),(1693,114358941212808),(1694,106115422937269),(1695,981886983818363026),(1696,828762948495360138),(1697,11745280145),(1698,114852565094406981989916701),(1699,1117025763930816617),(1700,1117021365884239977),(1701,626471412470831097305934168220),(1702,869296445190447279),(1703,69520060747404500412448832),(1704,14698274955),(1705,846818694760842776950768074774),(1706,940873120095347681621591949352),(1707,7707939646129764596837884078243900),(1708,1089991520709730487),(1710,623996742166819333808791634089),(1711,1013431426757615773),(1713,73450729886136926427553966),(1714,842273747646120104),(1715,9150566931049000927325),(1716,623997044472097262901458043080),(1717,13872528070710125191224),(1718,1445724207043969072),(1719,842270998262898835),(1720,1094477526137757831),(1721,6899911046515666509959),(1722,3099395317541665931313),(1723,12618117945200271351830),(1724,136903225057464),(1725,76473708765685620539818161),(1727,4929066279031579845472555744329754),(1728,1020101282609612019215135899688),(1729,136901614297260),(1730,11437499272096421175318),(1731,9334894775044209442970),(1732,1094495120404078731),(1733,14497218655),(1734,136904298914000),(1735,75264635255001721230229672),(1736,869296445190471852),(1737,126456051392551),(1738,1139547611231748280),(1739,1139516821147631786),(1740,1139544861982597307),(1741,1008892088102420513),(1742,4464548966684519170080),(1744,1117021357562339383),(1745,9150620988537844391975),(1746,1094495120404390089),(1747,28455182430),(1748,10335936647),(1749,11806492703664571277344),(1750,11437247068317056942099),(1751,8634112112688173015079),(1752,792357796103220073476047437872),(1753,1441187618913452080),(1754,13356005718149585920047),(1755,106115489980561),(1756,828762948696719399),(1757,1099011913835569335),(1758,124806113878154),(1759,106115489964177),(1760,2892057),(1761,1824026575072108616),(1762,12617998493),(1763,36272091640008664647409713),(1764,1837537373954220104),(1765,6863017558368784269427),(1766,74961665921292727833493560),(1767,6125540256393235927987932551790632),(1768,11745312913),(1769,1914089222441812010),(1770,10537279627),(1771,8965959893568541810823),(1772,12953542813),(1774,1117012018962522312),(1775,1013431426220269713),(1776,1013428677441200273),(1777,123709554925713),(1778,8966135553199758000274),(1779,869298644012302493),(1780,1121529912375124149),(1781,343044839668662559206355488511365890162720),(1782,136902151151773),(1783,123709555376273),(1784,7896026214897271586959),(1785,103916332564659),(1786,7121240444704224657556),(1787,29319550543490297289408561),(1788,316941062064586814320378339350),(1790,1139547611231649980),(1791,38689869402176441069002778),(1792,65894353213230434428870807),(1793,38689094508320404506124305),(1794,1693419988130259000),(1796,38689205319406831364472861),(1797,1139516821281865896),(1798,136902151209141),(1799,4612109392530448441376),(1800,11806479192865622130735),(1801,8634062632474423517318),(1802,8634062632474423517327),(1803,37783396502004084039360559),(1804,136904298856652),(1805,136904298856605),(1806,11806492703664571351087),(1807,1360122824748253222),(1808,61479310120983581885907971940762877992),(1809,9335174031210683621558),(1810,139101174472872),(1811,8195009592078595304595239553302568),(1812,139101174210617),(1813,9187577554022981533865),(1814,76473745668179318281838764),(1815,1139544860841803964),(1816,11142099159290017587238),(1817,950361788171845811),(1818,1139544311153205436),(1819,1121531012490952889),(1820,1089998668676251814),(1821,50180527311265766593393544273907253288),(1822,11585037196439035723823),(1823,41875611062269292957471832260551606417),(1824,139104060121269),(1825,13651108587333000773682),(1826,9335174031207529119901),(1827,1139547610627350707),(1828,4722789856972504424480),(1829,1139544311555612853),(1830,7627107077052457967525339045756980),(1831,423374103127646240),(1832,1010270902270517682980094640178),(1833,103916131229862),(1834,73146875104243433854066857),(1835,76473524244179147860402350),(1836,136904298438801),(1837,136904298954956),(1838,136904298954897),(1839,139104932864145),(1840,123709823869085),(1841,100615113023626),(1843,869293695404581009),(1844,1139516820677787793),(1845,599234314308432927697543848106),(1846,76169411027718040785748122),(1847,85770296107069),(1848,138548934877277),(1850,9187577550176570228920),(1851,9298140877039728304144),(1852,37782879880564086099378223),(1853,6604510890821396422682),(1854,119857236893723),(1855,8929264565456276480169),(1856,53175245572228331539964286925090848782),(1857,9298275991627162460221),(1858,1139547609419653304),(1859,126457260597387),(1860,5756032705081943482384),(1861,297140974715045566830726447156),(1862,4464535439940503592992),(1864,113643491624268673533354039),(1865,1094478076094881946),(1866,15704498285),(1867,8006828266634064593036),(1868,136343804387383),(1869,85768417058849),(1870,111829881506892948957519927),(1871,3579091724402713559069),(1872,1824007880823758854),(1873,1121529913448792245),(1874,14698340497),(1875,98967926169768),(1876,108203104088588605979025455),(1878,9150639005135377129515),(1879,1139544861848379573),(1880,11142887295272188502030),(1881,11142887365091176865806),(1882,869293696008650897),(1884,9664077871),(1885,106115422855313),(1886,106115490046097),(1887,16643792985),(1888,106394622287662012238102560),(1890,85771571437601),(1891,139101174341777),(1892,1135043453861503065),(1893,9298275991627162722397),(1894,1135024762163830873),(1895,136902151053457),(1897,9150161574644863959072),(1898,16913350765),(1899,10469777441),(1900,9298140877039728304161),(1901,6494010598407284031622),(1902,8929075414271926919334),(1903,14020660531776807731260),(1904,70729281701412959832326172),(1905,76473745663672971553079447),(1906,8966176071850697089197),(1907,8486470663287348846742),(1908,869295894696362141),(1909,76171292807289889076207766),(1910,1040449725516800150),(1913,9298212957725321977899),(1914,8633945524040772264110),(1916,1067450430144184464),(1918,69520208325863988654358696),(1919,1035937327380496551),(1921,1094475326778867880),(1922,5030616993863773342154333736026159),(1923,5111781311830473302099378235170990),(1924,601697196663397760725157036166),(1925,76171476923422913241817182),(1926,14020088504802727125021),(1928,968374536876720262),(1930,73148498426729119146492050),(1931,73148498557335158211854504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca419d8c9d06d1 0xd846708365087b 0x23e46b28d9690ef 0x27fe3a08d7b0b32) (w 0x22fc2ad85531c75 0x1dd445988230bc2 0x339c0e686031b9a 0x209c41287d902a6)) (q (w 0x14544c8863e94c3 0x54c3018bc494fb 0x298453e84e30c0a 0xb3c1b3820f13fe) (w 0xa2c1c58877055a 0xb3c712836119c2 0x2e32301c36110ee 0x338430182d1087a))) (q (q (w 0x76c68c436186c2 0xf1434e443d90fe 0x6ac4da857102ca 0xfa43ad41658b12) (w 0x17a42f3855b0ab2 0x1f744ee82c91422 0x1f843f186b30f02 0x21643a887350faa)) (q (w 0x15642f381648593 0x2174696855b0aa6 0x1cac42c87351166 0x180e3ba88bf144a) (w 0x27a46da460588ea 0x181441e882f0b12 0x216439a81ab188a 0x1d5a302ca250e56)))) (q (q (q (w 0x181441a882b08ea 0x20342c483fa8c0b 0x181440988111016 0x3232302c8590e6a) (w 0x16246da88931122 0x1d8c39a88050d3b 0x14bc512872b10b2 0xfa434f48779006)) (q (w 0x156c2ac814b1792 0x277445985e90bce 0x20dc406878f08ea 0xa2c3028877106a) (w 0xb2442c87510e6a 0x22cc2a987fc8593 0xfa423a87f687d3 0xb242d183e99006))) (q (q (w 0x16ec68b81cd0462 0xd94156843d041e 0x21de1b08a0706ce 0x358a4f4c69d1045) (w 0x1443ec4a079e0e 0x360441b4a619046 0x12dc3e9805110b2 0x5f4666838d0cce)) (q (w 0x8ec5308bb31e0a 0xd7c503818914aa 0x21dc18381ef06c2 0x34dc5254a7d8716) (w 0x54c12882851ca6 0xd8443b835f03c2 0x34dc7294c4d83de 0x32761288285191b))))) (q (q (q (q (w 0x355253eca7d1899 0x31361c68667096e 0x21643b18ccd1006 0xc1c4028bb302fa) (w 0x33ee43b838b0ff6 0x33ec56f848f1c7d 0xd7c5038a7d0b46 0x281e43b836103de)) (q (w 0x1f4c53ec3251a31 0x33ee43b8a0706d2 0x6a4f4c9e9104d 0x282c2ad83e5189a) (w 0x11d42f485e71166 0x1cd434e880d13ba 0x1cac42c87630ea2 0x3a9449a4a0b944a))) (q (q (w 0x14bc50589e8926b 0x21643b187350c0a 0xbba302ca250e56 0x27a641b8ef31686) (w 0xa2c16486051269 0x73415685bb0716 0x345c19c89e903ce 0x22ac3ba88bf059e)) (q (w 0xd8453e8cfb144a 0x21dc1838a0706d2 0xbbc4488be88593 0x18162c480510356) (w 0x2f8c34f84cf17c1 0x179c459814b0ab2 0x3b844ee84750bd2 0x1d8c3a88605101a)))) (q (q (q (w 0x181651288ab10b2 0x54c3c983391269 0x2fa2448ca7d059e 0x277402882ef04da) (w 0x181440988371de6 0x87410b82131122 0x27c418385bb0516 0x21643a882cf055a)) (q (w 0xda453e8a251156 0x33ec164836110ee 0x211c45942c9940e 0x269400d460599be) (w 0xab41f4401b8a32 0xb242d18a0706d2 0x52c267869e8593 0x203243bcbe107d3))) (q (q (w 0xca43e9480d88ea 0x224616482cf06ca 0x1c3e028870f1031 0x339454585cd11ad) (w 0x145c28a86670da2 0x2ecc448870f09aa 0x295411d8a61067a 0xca41b083690312)) (q (w 0xb241678365060e 0x3a9c1b3470f8716 0x2246670832910fe 0xb241b0870f0fa6) (w 0x9ac20286ae926b 0x28d452d849f0fee 0x184c096818301ca 0x311403788030ff2)))))) (q (q (q (q (q (w 0x21643a881ab110a 0x1dd445f8a25121a 0x20d4406885c880b 0x22ec25b84d5080a) (w 0x1fec49a8153039a 0x33842dd838b0516 0x83c1b282ad0e1e 0xd841b38bc50bba)) (q (w 0x33843878e0b0592 0x3b440b44058592 0x39f436146af8f4a 0xc1c666866709aa) (w 0x295411d87fb0fa6 0xd941b4833d0312 0x395c1c582cf1766 0xb241b084050b46))) (q (q (w 0x31643fe436183de 0x35ac405470f9006 0x21643a8870f1022 0x7bc11a8b7d0bba) (w 0xd941b382ad1d6a 0xb2420285a319c2 0x33841b08e0b06c2 0x95400442c98592)) (q (w 0x2094634882086c3 0x1ea46a344059052 0x11d4405470f9166 0x20c418b882c8f53) (w 0x24d623a88129177 0x204c3cf83171aad 0xf9428984b708ea 0x216439a87630b72)))) (q (q (q (w 0x1f52289c4670aa6 0x1e7e23a879f062e 0x200c2028ec51bd5 0x10162d38ce7045e) (w 0x20f441a8ecb1351 0x21643b1870f104e 0x169c67383070b4a 0x10141b38369055a)) (q (w 0x10146a68ee8880b 0x36423eac2270456 0x27c41b383690672 0xb243d984050faa) (w 0x1f5616487b2880b 0x8ac6048d4d06c9 0x169c3d947d58faa 0xd9c53e83689027))) (q (q (w 0x1d4466847d58faa 0xb243d985a710b2 0x144c3598d56934b 0x28ac2338515096e) (w 0x83c20289a50f52 0x169c6a68365060e 0x144e16487d50f66 0x12a40048a951181)) (q (w 0x20e440884211216 0x1f543d98d4d0a26 0x35341b28c010592 0x144e16487b30456) (w 0x12dc51584751aad 0xc1c38784670a2a 0x124c2178d048d67 0x12dc34085150cce))))) (q (q (q (q (w 0x1d8c2d288351a06 0x204441e842110b2 0x364419c86b31072 0xb243ea87b3080a) (w 0xab41b3830713e2 0x1ecc2d3851306d2 0x10f41b344058592 0x29f45ba442186ca)) (q (w 0x7f459f44218842 0x27dc4cf81fd985e 0x1eca210c2570842 0x10143d98cef11d2) (w 0x28bc681443d8592 0x24d4233879f154e 0x144e3ab8553101a 0x1e9221ec43d06d1))) (q (q (w 0xab43ab8605144e 0x270a21ecce7087a 0x339c21e88271d96 0x8ac1138bfe887b) (w 0x52a359c36906ca 0x270c6e18153039a 0x18142f4855b0ab2 0xb2c1678dcd0c2e)) (q (w 0x21643a886b3055a 0x1ecc21e880319ce 0x1254418443d8592 0x16ec21e883d1052) (w 0x54a21ecce7080a 0x1f443a89f112c6 0x3b141178bb306ce 0x209c15686048f3f)))) (q (q (q (w 0x16242da820f06d2 0x216439a8823108e 0x1d5c6a78aa48c0b 0x1acc15682cb059e) (w 0x201a3eacce7069a 0x220c3c98ebd1766 0x1ecc302879f0faa 0x339c42c870b0592)) (q (w 0x1e5424787ac8c0b 0x1d5c4418137055a 0x181441e88291062 0x1ecc42c870b0b4a) (w 0x10f467384050592 0x89c3848348887b 0x1ecc1b48365045e 0x123e20282c90842))) (q (q (w 0x54c5f081cd07d1 0x179c3ed87a5179e 0x1d5c2ad85590bd2 0xb2c16786170c2a) (w 0x1d8c3a8848f055a 0xfa6202842110b2 0x14543338ddd1659 0x18bc25b8d670bba)) (q (w 0x1eac2c4831717c2 0x1ea2302c7e1106a 0x123c1f482ad0a26 0x21643b185a50c0a) (w 0x10843d98a251156 0xfa621e84050592 0x20c424782ad0a25 0x1d8c2d283e9107a))))))) (q (q (q (q (q (q (w 0xb2421087b310b2 0x2a921f4c43d080a 0x1acc16582cf1a9a 0xfa616487b307d2) (w 0xfa2202c33911bd 0xfa616487b30b4e 0xfa2210c7710549 0x2ce41ba443d87de)) (q (w 0x146428a84e509ae 0x5c5c2448f835a 0x211c43540178a6e 0x209441388290bbe) (w 0x41c52e841e8a27 0x4ac3da8c9b135a 0xfa406b8513025e 0xe2c21e8605855a))) (q (q (w 0x3bd461747098f66 0x2dd23b8c2570a52 0x1c243b88ee51a32 0x3dc78586048e13) (w 0xfbc3da812b0a8a 0x7f2302c3e901ae 0x14a4302899f04ae 0x3bf20fec7090b4a)) (q (w 0xda41b28971029e 0x1f6c45d87a48c0b 0x35c1008b448e13 0x7f447483e9049e) (w 0x1dc606b82a6849f 0x7f41f48605049e 0x2cc5788538849f 0x2f3413181550542)))) (q (q (q (w 0x154c3b8860584f2 0x1d8c4168773136e 0x10823cfc30710b2 0x147c3b989b70c0a) (w 0x20ec41b88311a5a 0x155c2aa875a8843 0x69c76e81550a6e 0x15bc2f285e3078e)) (q (w 0x1c8c396862f0c66 0x369c2c4851f0ec6 0x20bc3f0883510b2 0xc1c210879f1072) (w 0x93c1f481fd06c6 0xf9428c8512849f 0x1cd465585b308fa 0x1d44309870f08ce))) (q (q (w 0x2ad452843c790b2 0xf1c41d88370a3e 0x1dcc4db83e90aa6 0x93c156870f08ce) (w 0x212c2478708878f 0xf1c23388590ec6 0xab40fe83e90e1e 0x205a127c803049e)) (q (w 0x2f84261862f022e 0x6ac62d43c7862e 0x20a2247c7b30843 0xf9428c84db89b6) (w 0x1d5c1fd85b908ce 0x144e42c87350aa6 0x11fc23c814702c9 0x1f6c41586030d3a))))) (q (q (q (q (w 0x1d8c39585131062 0x216451286ad0e6a 0x23a43d9838b0c8e 0x93c2dd81fd0516) (w 0x10f410782cb055a 0x5965ca845e828f 0x24ba289cc8b0f45 0x14641838d031bce)) (q (w 0x184c2ee80b506ce 0x1d443b1846707ca 0xfa442c8757154e 0xb2c156824f0a52) (w 0x154c0a3843d059e 0x11cc11d85d68aab 0xce427c87a7081a 0x20641b381ad0a2a))) (q (q (w 0x184c41185dd016a 0x19d43a8846708fa 0x54c32388590eae 0x14a41f485550fba) (w 0xb2c156824f03fa 0x154c0a3843d059e 0x13e420681648aab 0xd9c0d685150672)) (q (w 0x184c41485dd016a 0x1d5c3a884671d92 0x154c2aa815310b2 0xab4127852907d2) (w 0x51c21e82cf0596 0xf1c55287a482cb 0x20ac2c488590ec6 0xfa40b288310fb6)))) (q (q (q (w 0xb2c12781fd0a52 0x51e0a3843d059e 0x2f8431781171acd 0x123a08bc7ab062e) (w 0xda43598307041e 0x5963f0864706ca 0x1ee46da85311889 0x83c11385b50f66)) (q (w 0xb3c0a9833906ce 0x1d8c08b81650596 0x369c42c892d0e5a 0x20d42c487e107d2) (w 0x93c0a3882f107a 0x1eca08bc1fd0a52 0x169452541478b4a 0x7840c4834904f2))) (q (q (w 0x45c1b283691dba 0x27cc1a4416583fa 0x16941b28e3f116a 0x5942d28458849f) (w 0x59608b81fd07d2 0x184c2dc8e170b65 0x169478b43c78aa6 0xb3c08b81fd07d2)) (q (w 0xf941e3443d82ca 0x11fc39a87510a32 0xf1e3ab885908ce 0x116615687db0fb2) (w 0x179c2f48bcf10ed 0x22cc42e855b0ab2 0x2f22247c8590ec6 0x2f842f48bcf042e)))))) (q (q (q (q (q (w 0x14541f284b70c62 0x119c23f84790a32 0x54c18b81cd091e 0x24b43b183c70f4a) (w 0x2f4210bcda710b2 0x218c38082ed1566 0x123e2068a42878f 0x12146538da50a31)) (q (w 0x26ec4e48a428a63 0x85c3fd45558826 0xb3c16582ad08b2 0x16943d9838b02ca) (w 0x32ca10bc1fd022e 0x15543ab8467091e 0x85c41888290a62 0x10f42d287b30716))) (q (q (w 0x45c1f48165055a 0x85e0a78e5482cb 0x274a21ecadb0ec1 0x2c2405f80271922) (w 0x48c06b8d23025e 0xce4581836703c6 0x48e16782cb02a6 0xfbc3fd83e90b4a)) (q (w 0x1ecc1c583e902ca 0xfba0b2c1170b4a 0x16944c341238246 0x11660fe811707d2) (w 0x155406b8ce31a7d 0xfa41278531059e 0x16943d9838b104e 0x5940fe811708b2)))) (q (q (q (w 0x1ecc1c588270246 0xfa408b81650b4a 0x48e1678e7e822f 0x3bd406c80d11e11) (w 0x95c2d38eeb1aba 0x104c25641658b46 0x32145d08b1883fb 0x4bc2a2810719ae)) (q (w 0x45c06b87b50256 0x2c4776424f87d2 0x4ac788854518fe 0x1a1a22ccb4701ae) (w 0x123e1f889431392 0x93c1f48459022d 0x78464e8348849f 0x2bca2f1c36506d2))) (q (q (w 0x180e0298005190e 0x11942a5888f0bad 0x105c63f8b9104b2 0x4bc02986030012) (w 0x178c2a5c0d70256 0x45c1f4824f02ca 0xaaa0b2c1170b4e 0xe142ebc199193e)) (q (w 0x245798b1902e6 0x348c09580f5025e 0xdd22f1c0d707de 0x178c12746038e4e) (w 0x169c0b2811707d2 0x2d1c7884117822e 0xfbc2f1854a82cb 0xfa61658b9e849f))))) (q (q (q (q (w 0x29c22a5c4c31a89 0xb3c4ff45e391ba 0xca41b38d3d06ca 0x181608b8e57022e) (w 0xca41b38d3d1af5 0x1a1e08b86050b4a 0x81c0db8a5502a5 0x95c43f8529160e)) (q (w 0xca430286870b4a 0x261c1644207822e 0x54a302c2070f66 0xfbc164468796fa) (w 0x338c57646b38f66 0x1ecc16486b3059e 0x81e08b8605040e 0x81c08b8ce10cdd))) (q (q (w 0xb2c16786b08c0b 0x81e10381170c0a 0xd946bd82cf1121 0xb2e670832906ce) (w 0xb246708e6902c9 0x81c09181170f66 0x45c10385a30596 0x105c7768c7e8247)) (q (w 0x19020b2c0d715da 0xcf428b83670da2 0x594091460589d6 0x168c16587b30592) (w 0x81c2d38117040e 0x2e4412c8b0a8247 0xb1c5574165882e 0xb260a08782840f)))) (q (q (q (w 0x95406682050545 0xa8e0a187d0840b 0x287c294877d185d 0x21a435242cb84ae) (w 0x40c165466f84ae 0x4bc03e8ec48d63 0x2cc5a246b39a46 0xcc46c346d18556)) (q (w 0x6e46c347098602 0x48c3f247098e12 0x1ecc1638e488e4f 0xccc6e247618e4e) (w 0x1c9c0a187608efb 0x1d861b082fe8e4f 0x12cc1fe84b714a5 0x3d4695479f896a))) (q (q (w 0x1db40ec83fa8f53 0x10b43748b890cd6 0x1d5c43682c50582 0xf9c1f588590e6a) (w 0x17523dccd9d1386 0x11f43dc47d5881a 0x1ee609187fd0fca 0x22403c4e10961)) (q (w 0x20963938bad0d2a 0x1aca3d4c1430f51 0x20943d480090152 0x200c09187270f72) (w 0x108c1348d748d67 0x270c25086c307d6 0x3b470484fd06b2 0x1b4c18684bf1d3e)))))))) (q (q (q (q (q (q (q (w 0x9a63bb870710b2 0x2ba418784bd16b5 0x2d92211c8590ec6 0x280449b44a184b2) (w 0xdc42178d1e8e4f 0x100c72147a9883e 0x1ea63d489ae8f73 0x1cea110c2c50441)) (q (w 0x315239dc8590da6 0xf5c3b0805d000e 0x1d865eb8760904b 0x2fd2416c0b314ad) (w 0xb2c004484b84f6 0x2bc05885da8597 0x21ae1568db890d3 0x20941eb80551111))) (q (q (w 0xd6443882ec904b 0x2d32364c6db0d92 0x1b6e39e858d090e 0x8ec3ce8a790fa5) (w 0xab416882ab0fca 0x41c43280d301f2 0x1400181730db6 0x191447946db81ca)) (q (w 0x248426a8dfc90e3 0x21c62c68871060e 0x17cc26a8b671a95 0x1b6c0028f1490ef) (w 0x25fc2c2488f81a6 0x176c2e984ab0bba 0xf0c01848918c8a 0x7b4222844f00d2)))) (q (q (q (w 0x224428e85750a76 0xd440287ff046e 0x21dc0cf81ab0352 0xab416682ef02a6) (w 0x210c472815502d6 0x1a1415582a710c6 0x1b2411d86d30daa 0x2a6409c8871186e)) (q (w 0x1e743e9830d0f0a 0x1943f287f70ffa 0xc32287b3111e 0x34c36d80e50b1a) (w 0x34c1f1887501f2 0x293c279444f820e 0x14ee2c6837513ae 0xaaa342c0051689))) (q (q (w 0x292429d868505ea 0x129c205802d0706 0x121c22f811508c6 0x1b6c2c6844f01b2) (w 0x121c60343838e7a 0xe0e2c6838301b2 0xe0e1c180d30255 0x4e43fe8225109d)) (q (w 0x1f943fb88030f3a 0x21d43c2838300ca 0x1f4c09c8954889f 0xab411d87e50f3a) (w 0x113c0b988650556 0x1400180e501f2 0x19443a878501a6 0x34c58880d30256))))) (q (q (q (q (w 0x14ee4cf8d70889f 0x2d424088d70c11 0x163420981151856 0x2c8205ac44f0706) (w 0x272451e84630816 0x41c44446858b1a 0x140b78081168a 0x113c2d486c981b2)) (q (w 0xaa205ac529016a 0x104c296854f0332 0x5cc5648b4d070a 0x2d622780d9016a) (w 0x163420989bb0d09 0x18e40838f148333 0x142c686c90d0a 0x113c06c80b50332))) (q (q (w 0x1cf405ac0b50b46 0x118c2068b208333 0x113e2c689c9147a 0x1a160cc80d9025d) (w 0x66406c83e30b51 0x1b6e00288ec8d93 0x21c61b785971515 0x4fc09a8c910ef5)) (q (w 0x21c405f8aaf0686 0x1b3c12889cf08ce 0xab435282ab08c6 0x3484012802715e6) (w 0x142c687b30d0a 0x21d41c1880306e6 0x36422780650fca 0x20434240258332)))) (q (q (q (w 0x9636487fd004a 0x2d401286db025d 0x259a012c19901b2 0x175c43243438ede) (w 0xe140b980d90006 0x16345a68481083e 0x945648005016a 0x248471e40258332)) (q (w 0x16a46a88aa2816b 0x2408288fc8333 0x14a425081990b52 0x11145374199804a) (w 0xab414e80310ba6 0x164430f86230aa2 0x1a0c31886330bba 0x1b5c4e6884311ca))) (q (q (w 0x2d4c40186d30daa 0x20143ce884f1242 0x89409f87fd0fa6 0x12dc26a84d70fee) (w 0x18e42598a1f0f0a 0xfc1de81051406 0x163432280c11546 0x24c21c1c0650fca)) (q (w 0x111601282590b4a 0x111400481050255 0x66601281990706 0x104c01280d7135d) (w 0x17e43ea41998332 0x12045558a708707 0xb1c5754445890e 0x35c39e45d78aa6)))))) (q (q (q (q (q (w 0x19142eb45f98332 0x1a162fa8a468baf 0x1b2612c84170bb5 0xd644298e890f01) (w 0x26bc20b8d328d9f 0x66401285f90e7a 0x17e612a8b148333 0x1dbe003810b18a9)) (q (w 0x12d425984d10839 0x7a42cd47d58b1a 0x102c577859f02a2 0x166e2c684d5138e) (w 0x210e06b88cb0255 0x213e3fe884f1005 0x9448588c10011 0x214c02b87d490a7))) (q (q (w 0x1f564858009020a 0x944218199004a 0x214e1d083f69087 0x1b3a219c43313ad) (w 0x82c44446cf8c8a 0x2cc4a280b10556 0x1cf406b89af0f52 0x66601281991086)) (q (w 0x309a105c5170b19 0x130c5f040d181a2 0x210e3fc879d0fa6 0x20141638e951461) (w 0x21de3f288030fa6 0x6e41a5865d1919 0x95c561875505fe 0xd2e08385a30b4e)))) (q (q (q (w 0x1f9410d88771ab2 0x169c2d180650f66 0x135c26a84b70332 0x2de4105873d0b1a) (w 0x82c26984d106ea 0x12ca32ec73d0b1a 0x242c00481051472 0x86c2da4877804a)) (q (w 0x210e74a8842911f 0x33c412b810311e1 0x1ed40b884589123 0x4bc029800918fe) (w 0x197406b80250256 0x1ed412744598332 0x121402988b70012 0x1464095812f090e))) (q (q (w 0x35c012858d08b2 0x116610581990cba 0x4ac09780b11a61 0x27241ed8af88cbb) (w 0x230628a88bb890e 0x14c0b88c7f0011 0x250c095812f1e22 0x1164012858d0902)) (q (w 0x19720b8c19901ae 0x35c0b8845f004a 0x943ea873c82e3 0x1514788402582e2) (w 0x1f4c09f8be68cbb 0x1ffc4a18785100a 0x134426b85a30696 0xf942c6887709aa))))) (q (q (q (q (w 0x9403287e508b2 0x5c439e40258332 0x5542a74025804a 0x191449e862e82e3) (w 0xd2e56289c68333 0x16345778a4f0b35 0x3041568d8488b3 0x9141a186e28b37)) (q (w 0x171a1a1c225056e 0x2b2c3f246c58d8a 0x21de6b489e48fab 0x1f8c46bc107181d) (w 0x237e1838921063a 0x26ea476c0d515ad 0x12045c189c90826 0x23ce09f877a91e3))) (q (q (w 0x1f92485c0250f81 0x179c5f1493580ca 0x239431988cf0bd2 0x185c18e84b70daa) (w 0x4d450786d7109a 0x1f944e484e90f3a 0x119c45b880500ca 0x163440182bd0c8a)) (q (w 0x2f62105c20b1216 0x82c6c548cf804a 0x1b7409a8a0e8417 0x24de18e8d030ed6) (w 0x24f61b98411138d 0x145a4a2c225109d 0x82c39e858d13b2 0x23ce09a88f28417)))) (q (q (q (w 0x1dea4aac0cf172d 0x258e65687951a12 0x4c24b8c9550011 0x354227497f981a) (w 0x39f4177444f86de 0x1cf42428518930f 0x25824cfc20b0b1a 0x258c3c94961844a)) (q (w 0x269611285d692c7 0x1b24d4c1051625 0x78e045808f03c6 0x202a2c1c5831735) (w 0x26143ff85a3109e 0x18cc30b85ad1a06 0x1b5436b88e5109a 0x201409a88df141e))) (q (q (w 0x135426b88030f3a 0x199c2338485096e 0x1943f28bd90a32 0x82c012858d0c8a) (w 0x36c095420b933e 0x20fe462883e9017 0xca427c5dd127d 0xce07080e30172)) (q (w 0x188c4a589e30ba5 0x31c63587d28173 0x1cf2462c90b0fee 0x82c2c68519090e) (w 0x1634124820a930b 0x39e43d9420b930a 0x10c418e8a430b4e 0x2fac1ba88050f3a))))))) (q (q (q (q (q (q (w 0x12dc39e83e5116e 0x82c1ec858d0a22 0x1b82124c0650fca 0x17c018809b08f2) (w 0x18f40ad879d060e 0x162c2e487b309d6 0x153c2d388050b0e 0x1ff42ad89b50b6e)) (q (w 0x1a24341892d02aa 0x30542eb88d115d6 0x4fc36a86d70db2 0x894004803f1872) (w 0x25543c2845b0182 0xe8c1cc844f112e 0x9241c68b3907e6 0x191403287e5056e))) (q (q (w 0x1f043ff873d07ca 0x82c2c68511004a 0x269201fc803096e 0x1f4a02fc20b07ca) (w 0x1cdc4728f0d198e 0xfdc74a80770b66 0x187c06785510012 0x1e74218843b137e)) (q (w 0x2fac1ba89d5100a 0x1ffc1f28645116e 0xf642c68511096e 0x26e39e803f0416) (w 0x1f9431688a91871 0x17cc40280651d2a 0x1e1430f82ad0bba 0x2ce41f983a31af2)))) (q (q (q (w 0x12dc288803f0136 0x1cf4105858d0c8a 0x8946b68c38807f 0x87c2ac875a8137) (w 0x24b44da85b30446 0x1b6426784cd0bd2 0xc7450789370332 0x82c1f28645026a)) (q (w 0x66601287c1057a 0x26e10583e50135 0x1e74124c8ed1681 0x1e1439e89550332) (w 0x943e082bd0136 0x26c3c289430902 0xaf439e820b0b1a 0x200c49a80250f82))) (q (q (w 0x66640287ff1d2a 0x26d2227c5150b19 0x24b404d862f0faa 0x1d4c3ac878511ca) (w 0x119c24086151286 0x163432282bd089e 0x1f0439e820b07ca 0x3a540cc8ca9004a)) (q (w 0x1ffc01f8803100a 0x2a2c09f8ac08333 0x250c1ed878509e6 0x145423384811392) (w 0x1cf410580650fca 0x943e082bd0b1a 0x6660cc803f1006 0x1452266c94f0e79))))) (q (q (q (q (w 0x16340cc84cf890e 0x199a0ccc03f0e7a 0xfe2c68199007e 0x26c41a805f1055) (w 0x19141128aeb1a5a 0x945ec820b07ca 0x36c0974199827e 0x27641a544f391b2)) (q (w 0x82c2c68da50826 0x35460345d7807e 0x1cde1cc845a8d13 0x1d6e3c8809b1065) (w 0x26d418782250f01 0x1d64472892d0c5e 0x19142ef86150ea6 0x1d4e2c4820b07ca))) (q (q (w 0x342404d85df1069 0x23cc3ce875b12c6 0x134426b894317b2 0x82c012858d096e) (w 0x1d6a3acc5d7007e 0x943e58839056e 0x163453687528eb7 0x1e3c1a187dc8ea7)) (q (w 0x233c3a980250f92 0xfc44f858c8687 0x1eac09c8be68ea7 0xd0c41a87930fc2) (w 0x1d6c3a9810701f2 0xd2c1fe840b1286 0x82c1f2858d0eb2 0xd0e49a85d7007e)))) (q (q (q (w 0x30446981710331 0x225c3ca813911be 0x250c3d683a30732 0x163426884d713b2) (w 0x943e7803f0416 0x1eec07c80b482e3 0x30443185a70256 0x66409f88d10da6)) (q (w 0x250c3ca82251872 0x82c2c685150902 0x20f415b8837007e 0x943e7824502e2) (w 0xd0c296883b0fc6 0x41c3a940b58bae 0x14b401f8171016a 0x2d649a83430bae))) (q (q (w 0x5c61b482df06cd 0x104c20588bb08b1 0x163405a84d50696 0xe8205ac03f0416) (w 0x82c26a89d91b4a 0x150c23141998b1a 0x121c0cc851485bf 0x2d601f858d016a)) (q (w 0x1e1449a831d12c1 0x1e743ff88051286 0x135410584b707ca 0xfc2c684d709a2) (w 0xd0e22087d28333 0xd2c3338ddd0a29 0x2d401f820b0b1a 0x19c41ab41998332)))))) (q (q (q (q (q (w 0x250c268893c8883 0x82c2c6809b0f0a 0x242c15a87ff007e 0x3e426b87528137) (w 0x26c40088c50f3a 0x2d401f858d100a 0x3854095409b926a 0x41c05a8025025a)) (q (w 0x1aea04dc09b007e 0x12ac4e68baf07b6 0x82c1a5889f0a2a 0x163404d84d50332) (w 0x324c521403f807e 0x329c27c84310876 0xf642c68511007e 0x1ff204dc73d0416))) (q (q (w 0x1e142d1813f00be 0x26c5f583f300bf 0x2d601f820b0b1a 0x4fc3ce8ddf0f09) (w 0x2d4654893f026a 0x12dc105858d061e 0x1f0415e87d3100a 0x6664018935004a)) (q (w 0x23cc3fb85a31289 0x27644a18da50f0a 0x135c268803f0416 0x7d43d7434b8b1a) (w 0x8dc0ce81551866 0xa2434a81bd02a6 0x99405e819f0012 0x105406080d513a2)))) (q (q (q (w 0x116c44b84a7094a 0xfc28880250c8a 0xe941cc83a3069a 0x13444a188f313b2) (w 0x2f62c684d70416 0x6f63ce88c51001 0x215449686f30179 0x258c36986d9044a)) (q (w 0x19144a188f30d9e 0x2f6425b820b07ca 0xd3401a802505b6 0x1634268860109ae) (w 0x66426b834b037a 0xaf41a140358b1a 0x20143fb88031002 0xd449a40bd9216))) (q (q (w 0x187c09f884e806b 0xe8c15a830f0f0a 0x1945f587e507e6 0x82c28884b70136) (w 0x943e088050b1a 0x22ac07282ec8333 0xa5403b86b9025a 0x26fc06084cd07ee)) (q (w 0x246c3ce8431062e 0x9145db8beb06ea 0x6644008b4f1672 0x201439e87c10fa6) (w 0xf642c68511004a 0x177468441998416 0x35e430f87e5055a 0x6f610583a300ca))))) (q (q (q (q (w 0x27644a187850266 0x134426b88050f3a 0x12dc28880350332 0x17a01ac20b0b1a) (w 0x82c2c684811286 0x1cf403287e5007e 0x200c02fc58d0a2a 0x163439e84cf006a)) (q (w 0x4544b84199806a 0x7f41dc83bd1392 0x176208ac03f0b1a 0xdd420884ad0afa) (w 0xfc2c686810cce 0x264c573823b0bba 0x11d448580c7026a 0x39842c642379006))) (q (q (w 0xa2611787b284cb 0x176428e83f70e3e 0x1ff4080841113c2 0x199c2498437041e) (w 0x5c42d18681113e 0x163411b87e5089e 0x242c01f820b07ca 0x2014132879d1006)) (q (w 0x66408a87f70fa6 0x2eaa08ac025006a 0x1f843cc87df11be 0x262c41d4237913a) (w 0x8dc3e787ad0fc6 0xf6c4e888f3033e 0x12044e488731286 0x145407280f908ce)))) (q (q (q (w 0xfc105858d113e 0x45405e80350332 0x2f649a802517b2 0xca08ac4cf0b19) (w 0x2ec3c28031034a 0x3844a183c3113a 0x119c24589cd01ca 0x1b5c3418515113e)) (q (w 0x31c15a8135141e 0x1943f2858d0416 0x1f4c132879d1216 0xd408a88050fee) (w 0x1f92018c0bd0332 0x200c02f8065016a 0x36942098a428067 0x221c2c140358416))) (q (q (w 0x8c01a8c0d01b6 0x4ac09685a313f6 0x942c6851111ae 0xd601f81070416) (w 0x12cc2088873089d 0xcc08380350962 0x290a019c0310416 0x2ce41ba85a30862)) (q (w 0x1634288873d007e 0x2ae201ac20b07b2 0x1ab410e81f7099a 0x1e143d9819f0386) (w 0xf6c2d289d10eba 0x272443986151286 0x163432284670902 0x32a439e803f0416))))))))) (q (q (q (q (q (q (q (q (w 0x200c15e8035089e 0xcc01880250f82 0x17e0e18008806b 0xfc0128b1b060a) (w 0x250c0e08082816b 0x2d400380ab060a 0x235c095812d0046 0x41c105858d09a2)) (q (w 0x2d6083889f007e 0xc42c68033006a 0x1bc18388c28067 0x26c07b8bf7181e) (w 0x86c0ae85150c8a 0x1ff43d98487056a 0x168c012873d0f82 0xc42d280650fca))) (q (q (w 0xd601f858d0066 0x250c3ce88f30379 0x12dc26884d713b2 0x1943f2858d0416) (w 0xc142e6802e8137 0x12c425985810afa 0x18e44e688050136 0xcc0128035020e)) (q (w 0xd601f80310b1a 0xe844f2843314c5 0x168c105873d090e 0xd405a803f0b1a) (w 0xc62c680310066 0x1e7409f8dd50f09 0x3042668c211866 0x1943f2821b0c8a)))) (q (q (q (w 0x1f042d287b302ba 0xfc2d187fd004a 0x1e1409f82188067 0x82c097848f00de) (w 0x57403287e5056a 0x1f0439e85a50f66 0x16342d187fd004a 0x280c3c24035807e)) (q (w 0x30cc3e9813f0206 0xd406084cd0066 0x1ff43d9821b02ba 0x1942d185a50fca) (w 0x943e0803f0c8a 0x1634460820a8067 0x36942aa40358062 0x163401f80330416))) (q (q (w 0x1ecc6c98c208137 0x9403285a50fca 0x31c3e9890b007e 0x1e7444f81070fee) (w 0x168c04d890b04ca 0xc401f803309aa 0x135401a40258b1a 0x942c680310066)) (q (w 0x36144818998806b 0x31c18387d300cb 0x200c3fb8901057a 0x27340728107086e) (w 0x199c28a889f06ea 0xd448588011652 0xc401f803309aa 0x1e62012c0250b1a))))) (q (q (q (q (w 0x192452d4031826a 0x2162019c3170356 0x26ac3df4035804a 0x26e4b9881e807f) (w 0x118a05acd031031 0x210a013c0270046 0x943258a2b0c96 0x118c01383888177)) (q (w 0x21f205ec0d71112 0x15dc3d9806f1d72 0x3d46ea869518de 0x3863fd87ff0012) (w 0x2ba208acacb1a05 0x28045a84199804a 0x6f609a879c834b 0x1fec3f2848517d6))) (q (q (w 0x86609a87a68417 0xca11bc1350f41 0x2014401879d1cfa 0x1e5a019c0250ffe) (w 0x99601287ab14e6 0x1da445181430a15 0xb6e3f2830f1dbe 0xd0e3f4830f0169)) (q (w 0xd2e01286571385 0x296a08ac1151369 0x39ec6bf43898356 0x235455843a5804a) (w 0xdbc1b884f0882b 0x50c09f878a8867 0x940ae86aa889f 0x1b54431841488b3)))) (q (q (q (w 0x2ac23044158da6 0x2a5c3118899000a 0x1186218843b0baa 0x23943f2830f1dbd) (w 0x12dc325848f944a 0xe3459944a5804a 0x12dc24744ab97d6 0xff4173849e891f)) (q (w 0x30422d860d0dbe 0xf9444b8399154e 0x1f045f58a2d0a32 0x1ffc4018edf0176) (w 0x243409184b71d2a 0xb8c3258a2511ca 0x3b41d240bb804a 0x2ec25242e7862e))) (q (q (w 0x255434480e08177 0x1fe405d84f501c3 0x2394255879c8177 0x191c51282e70dba) (w 0x200c012830f096e 0x2b6a252c64b0fca 0x1462255cbeb071a 0x9420a44cd87e6)) (q (w 0xff41db849c882b 0x164c2f480f11486 0x1f921dbc0250b22 0x18cc31883b7165e) (w 0x243432386dd074a 0x25e40128a2511ca 0x50c21143a58c96 0xe9441387f3004a)))))) (q (q (q (q (q (w 0x12dc25284330b46 0xe9605d85690c96 0x168c52184311961 0x12aa211c0bb1996) (w 0x54c2f485e702fa 0xc1c19c86330c62 0x16944a189f310a2 0x13943258123096e)) (q (w 0x972252c0250a32 0x239425244ab882e 0xe9405d8423144a 0x236a252c0250c96) (w 0x1bc2d287b3043a 0xff424f80e5025a 0xfcc1cc879308b6 0x2fac41787cd0a32))) (q (q (w 0x289421184a5121a 0x192c25b81230b46 0x108e01283a50176 0xdc1bc815f0031) (w 0x1ff437886f50f82 0x18cc31883b70bce 0x1ddc51288e5121a 0x9406080ef01e2)) (q (w 0x246ea89f28033 0xc1c0908a95006f 0x4ac03780230032 0x3940918569025a) (w 0x290c1fe849d093e 0x943258a25121a 0x10c427883c307c2 0xe9425b8a43082e)))) (q (q (q (w 0x108c2d1843309ea 0x663fc88030176 0x1394274861d0c3d 0x168c012848e8177) (w 0x291c5bf8e1a81df 0x27941878a6881e3 0xe9625b8ccb0f36 0xff43df8df9093d)) (q (w 0x116c06080d7061e 0xe6444b8631055a 0x3c428c85dd1af2 0x9451288e5121a) (w 0x12dc17383a517d6 0xe960128a2511ca 0x9451288e514d5 0x27942fb8120876f))) (q (q (w 0x3941f083b7060e 0xff4218849f09e2 0x243425b89551486 0xe9421984f5144a) (w 0x3be012801901de 0x172431285a702e9 0x2fac301855f0702 0x2ac38a43a58176)) (q (w 0x108e0ee81c4876f 0x187a077c64b01dd 0x123e21d88dd0a7a 0xe046bc85c902e9) (w 0xdd430180bb0abe 0x2ee2d3848f09f2 0x5d666584611965 0xe062d484051329))))) (q (q (q (q (w 0x340400480f51be9 0xc1c1b383810b4a 0x2fc01a87630c62 0x225c2ee82d701aa) (w 0x37b45f580f11af2 0x146405d817509ca 0x255417184b7035a 0x38205dc01901de)) (q (w 0x1612070c4f50b46 0xd9c16b83811d4e 0x1d8c318830706ca 0x17245ce83df006a) (w 0x118452185dd09e2 0x10cc6f680e113ca 0xb8c25b80bb09ea 0x174200cc01901de))) (q (q (w 0x12aa05dc61f0a7e 0x188c2e885d305aa 0x279c66740e1952e 0x192c00c40ef85ae) (w 0x10ec05d845a8033 0x643fc41758862 0x10c45484019900a 0x194441e43819486)) (q (w 0x123e0128a8088c3 0x28c420a85890d79 0xc3c10d8bd91b66 0x169c3d987e5049e) (w 0x168c243890f096e 0xd0a127c2e30032 0x4d450786d511ca 0x20743f487a1058e)))) (q (q (q (w 0x121c25b85a3049e 0x93e00c8d5f0032 0x29c41a1c4171a7d 0x121c1718529088a) (w 0x2f6410d8bdc882b 0x18642d280d70f66 0xd0a252c02505c6 0xd0e17184a51556)) (q (w 0x129648782e70f35 0x129448783430829 0x4d40d24343890e 0x20743f487a1058e) (w 0x243c21a84b70686 0x941278019090e 0xca0d2c0191abe 0x169c3d984870b46))) (q (q (w 0x154c13240338032 0x48c17387ab0f4a 0x1d5a127c64b004a 0x48c3e18265857a) (w 0x93c40e88170c92 0x121c0d28d5f0066 0x9400c8467096e 0x10d421984968067)) (q (w 0x1fea0d2c0330032 0x93e012834505b6 0x6423384b70b46 0x12dc12742db8066) (w 0x93e00c803308ce 0xa9c0cf85cf0b09 0x1f045c580d71dce 0xab415a82c303ae))))))) (q (q (q (q (q (q (w 0x19d44728afb0c66 0x19fc38b870d0dba 0x1f9418781430a16 0x75e01285bb0ff6) (w 0x75a161cd230a89 0x93c25b8467068a 0x13c41ef83d305b6 0x75e00c84350066)) (q (w 0x54c127c22b199d 0x28945808af285b7 0x399a1a1c0250012 0x5043c284159d9e) (w 0x119c25b8ded0696 0xcc0d287fb09ea 0x105200cc1d70032 0x6440240339bda))) (q (q (w 0x1e7470187848033 0x1e7409a80250fca 0x138c28c89430fca 0x69648a801909d6) (w 0x35c0868e8708c5 0x3afc51f40bd817a 0x75e25b87fb0fca 0x1fec3fc84fd0f39)) (q (w 0x75e01281d6894b 0x9476041a5834a 0x13f61b78b86899f 0x1e8a2a1c0d90d41) (w 0x1fea2c1c025150a 0x1c1c252458d89d6 0x175e01285030eee 0x14a42e9829d0171)))) (q (q (q (w 0x23ac45b855f1892 0xb7a2ecc5f30c3e 0x9f416c42df81ae 0xb7c44c8383138a) (w 0x17cc4a5861f11d6 0x22642e942df92aa 0x255416f8529017a 0xb8c27e88eb0be6)) (q (w 0x2f600c81a50bb2 0xe742e984170e29 0x2bdc2af8c490a52 0x187c47582e3017a) (w 0x2f600c81a50be6 0xbcc16c85751c81 0x22dc16ccc4901ae 0x23ac2f9894b0c3e))) (q (q (w 0xb7c27e89e485bf 0x1faa16fc5a30be6 0x2bda1c1c44f0592 0x23ac05e82df05b2) (w 0x6942f9861f1296 0xe243ff40bd8032 0x200a0d2c0251cfa 0x194441a42df8ca2)) (q (w 0x1806328881c8713 0xc1c3d982df0349 0x35c12e885113fa 0x3abc17189551a7e) (w 0x27f425585d0834b 0x62255c5a70a52 0xd9a0d2c0bd034a 0x69419e8639978a))))) (q (q (q (q (w 0x21420d2c019017a 0xb8c4aa8d3f01ae 0x6942fd89fb017a 0x214405e46458032) (w 0x69400c85fb13f6 0x69448b8122834b 0x6405e864509d6 0x87443c41a5804a)) (q (w 0x2f4435787ab0ef6 0x943bb8707093e 0x116c1fe87f905be 0x14641f289430732) (w 0x12dc2d185a50f66 0x640d288b709c6 0x19c6328882e8c8b 0x1fe448b85d70b05))) (q (q (w 0x13f42d18a4307fa 0x160e0d284b70c8a 0xcf44aa803710a1 0x2f42d28583147a) (w 0x2c1a01bc1a50032 0x21444f08e410aea 0xdc20b833d1446 0x6405e81a50b06)) (q (w 0x2e44576403785c6 0xb8c0d285a5006e 0xdd201bc019017a 0xf7c2af853f13de) (w 0x38945be8cb90a52 0x252c07082d502a6 0xdc2f988eb0c3e 0xde00c82e3017a)))) (q (q (q (w 0x1f9205ec485116d 0x13f424b40e19d36 0x6401b80bd086a 0x14fe66d87e4834b) (w 0x1fbc3d3821b0e7d 0x642c681a48b07 0x119c51f87e48b1b 0x163401b84b7004a)) (q (w 0x175e5ec835c8b1b 0x6401b80bd0ff5 0x21442fd8bc48c8b 0x245c091833d06ce) (w 0x140c00c858d034a 0x174a341c0250c8a 0x17ec72082770aea 0x48c19e8a2310a2))) (q (q (w 0x6940128503122e 0x163400c86450d06 0x163624387fa834b 0x6ac38b8675130d) (w 0x195c070850a8c8b 0x19142c14683804a 0x17441fe84a48b07 0x160c3d985a70a52)) (q (w 0x119c341870b0e02 0x10d44e283070b1a 0xdc0d284870be6 0x142a252c4b70032) (w 0x943ff8ed70c8a 0xf1e07683c68b07 0x34a22c1c6570b05 0x169c16885291dc6)))))) (q (q (q (q (q (w 0x1ecc2f98eaf0956 0x12dc2c684a50b06 0x2714183846705c6 0x121c00c85f3086a) (w 0x2bdc3fc8037034a 0xdc0d284890032 0xf1e01283c6894b 0x1e6c10d81430cfd)) (q (w 0x1c2c2d287b3078e 0x17cc233858d0d06 0xda21e3c025060e 0x2df40a982d716f6) (w 0x195c28544ab8be6 0xcdc2554583804a 0x168c4e287f9078e 0x17cc2438435096e))) (q (q (w 0x129401b81a50032 0xdc0d2848915ee 0x19543fa40198032 0x13d201bc90f107a) (w 0x2f6456841a59966 0x1d943f743c7804a 0x9401b83c70fea 0x2f7c7468e82878f)) (q (w 0xf1c3f284a5804a 0x35c58743c7896e 0xf1c12b87b50cba 0x1f4c2d387b309f2) (w 0x23ca1e3c4f50032 0x12ae00481031406 0x354097807911e5 0xf1a255c7b50956)))) (q (q (q (w 0x13d428181a50416 0x4bc0728342834b 0x32cc22288ff0256 0x82e2d48a71082e) (w 0xdc27a81a50a52 0x69625b80190fa6 0x3b7a1a1ce6f1009 0x32d21e3c0251456)) (q (w 0x69421888dd0902 0x28da0d2c4f51996 0x1f443de8647056e 0x105c68e4445804a) (w 0x35c09786190256 0x1f8c0188799088a 0x29da222c0190fa2 0x11143f0458d8862))) (q (q (w 0x6942d180370032 0x1a944e0866e888b 0x12945ec83588c33 0x191601f8756894b) (w 0x1b7425287f30fda 0x129601280370c8e 0x1ac40978dd70011 0x32cc23384a501ae)) (q (w 0x13e42d287b30f6a 0x168c2c6844509ea 0x129666584f5034a 0x4cc3c185450c89) (w 0x12ac3f9879b0fda 0xdc3da8cb308ce 0x163422284a5004a 0x13d466581a50b46))))) (q (q (q (q (w 0x12dc51580b4834b 0x207c3d0831d006e 0xde01281a50fd2 0x16943d981351c9d) (w 0x1e843f4831d006e 0xde01281a5103e 0x1c0a05ac0190fa5 0x151c2f141a5804a)) (q (w 0xc1c1e3444588b6 0x119406a8009195e 0x1ed425b8a710a8e 0xff455581a4878f) (w 0x13d425b8cb3078e 0x10c42408444834b 0x11820d2c4f5034a 0x6960d283c78c96))) (q (q (w 0x694294858d0415 0x2d466584b7078e 0x1f020d2c7f909ea 0x9440187fd04ca) (w 0x941e3811708ce 0x168c2c680371966 0xde66584f5034a 0x1a1208bc8910011)) (q (w 0x18b20bac48702ea 0x32ca0d2ce950c96 0xdc2438ccb02ea 0x5743bf403789ea) (w 0x3afc29f41758f1a 0x221c4ac420b8ff6 0x5cc06c86a484cb 0xa8e15187d8888b)))) (q (q (q (w 0x2842230caab14c9 0x1f943ff821b14ce 0x1ecc6af8025100a 0xdc25b820b0b4e) (w 0x13a424383a48417 0x3a542b743a589ca 0x2a4a252c8050ffe 0x1f943e08143114a)) (q (w 0x36aa255c0250ff6 0x3b7c3b586dd0286 0xd143fd87e50f66 0x360c0b682a489eb) (w 0x119c255453f84ae 0x371418384f48a8f 0x13d63e983a5096e 0x118612b846112b5))) (q (q (w 0x6410585a709e9 0x37643e9420b806e 0xdc10584f58032 0x163607b8bd48417) (w 0x1a5404082091645 0x1f4c2d480f717ee 0x6601b820b0032 0x62105c1bf0011)) (q (w 0x10d452145e38b4a 0xadc44546458862 0xc1c1d583568cbb 0x357c6e284cd17b2) (w 0xf1c42c86d317d6 0x2d43d987e5004a 0x1b2a33fc0370bc6 0x1a0e1b3836513e6)))))))) (q (q (q (q (q (w 0x2fac33f8327099a 0xdc2f180b51abe 0x150c07d82ca8cff 0x168c6af8beb1722) (w 0x2d400c80370cfe 0xb2e013858c81f7 0xc14195857f185d 0xb2c519432b85fe)) (q (w 0x290c19585cf0b0a 0xf4c32280f7092e 0xdc32284f107be 0x642d18433016a) (w 0x125c30c40fb81f6 0x10c421d8dba8657 0x70c2e68304892f 0x8c1cc808308b6))) (q (q (w 0x3c470d84cd0256 0x2fac1d280f717ee 0x3ec05a85e3090e 0x22078c0370032) (w 0x17242c281c30596 0x151c52189e5082e 0xb2e3d98345096e 0xd1652185c913c9)) (q (w 0xf7c07d82cb006d 0x13c405a85a507a6 0x3c421985a30c8a 0x192c41442cb8032) (w 0x13d416543a58cae 0x252c6c742cb806e 0x10ee218843b16e2 0x2e4406c805f0b09)))) (q (q (q (w 0x1d5202fc619068a 0x11842bf887f0232 0xf7c219803700be 0x125c27885a507a6) (w 0x3ec07885a30596 0x187a00cc0b50032 0xde475890505b2 0x86c24f811106ad)) (q (w 0x180c3d983fd1d1a 0x1b8202fc0250b4e 0x127407580e70762 0x10ac2e883fd093e) (w 0x1974309815f0bba 0x14a43fe87570aa6 0x1b74426890d00be 0xe343238773144a))) (q (q (w 0x2f643e088b7017a 0x200c3ce87ff122a 0x139c25b87f90fca 0x17e012801909c6) (w 0x2aa2073c0250ee5 0x9474640eb804a 0x17e02f81d681e3 0x364c433865d0dad)) (q (w 0x3ee3fe85530f82 0x364c32e87391505 0x1ff405e85530436 0x24543f288030f82) (w 0x17c2d285a30f66 0x2f6407d41198032 0x168c2d287b31006 0x17e08c891900be))))) (q (q (q (q (w 0x3ee0a181350f45 0x17e3f2811900be 0x2d402f877d0031 0x4660128ed280bf) (w 0x75e502832910a1 0xca463d8bc51751 0xb6601a870a8597 0xca416585fb10a1)) (q (w 0xb2e00c80b500be 0x15d46cb85cb1b31 0x9450443458afe 0xb2c1a281d68763) (w 0x17e00c805f016a 0x2dea0ebc4870bb1 0x2aac09542cb8322 0x174461289e5068b))) (q (q (w 0x2d42d38529160a 0x17c0eb84fd0be6 0xd1405c442b8032 0x10ea1a2c5d1184a) (w 0x195c2554433886a 0x187c21ac4670ff6 0x16a43d985f30a7a 0x17cc21584b7068a)) (q (w 0x17c0eb80b50866 0xdc45b41d78032 0x17c0eb85f3090e 0x10d43d940378032) (w 0x54c4a585a5096e 0x19144e2832d0662 0x2d401b85a309fa 0x17c00c85f303ae)))) (q (q (w 0xb543438638806f 0x120c475894b03af 0xdc1948d9907be 0x6402f85f3016a) (w 0x157c29480b8806f 0x2e62f984830c3e 0x16642bd8c7302a5 0x391448280b905e6)) (q (w 0xccc57b85f309de 0x2bdc722890503ae 0x13b4275833316da 0x17c2f9803709de) (w 0x1bc019016a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(9,10847144907794660253719),(10,846849518089057878094811643976),(11,7261360160768925175141195842125895),(12,1135040711592984791),(13,8301971678660090011788),(15,126455515504777),(18,95),(19,118761685377159),(23,9187577560622870315190),(24,837755296960430113),(25,136902150955153),(26,3383424),(27,1094496220117393590),(29,954875282531164297),(31,1116998272918487097),(40,38689574254271261716135983),(45,13624287371),(48,13651113095330943262770),(50,34758831188952601950634006),(53,66498447057536491931697290),(61,6494042137350181625991),(77,9298140883638609731611),(79,916177787583101432530488442964),(80,990908476791406732),(81,8117522258919379148940),(90,1094496220117393594),(93,75264635376620353927921863),(94,1139534415615697111),(104,8486488680434569994374),(112,105563586043937),(115,3440768),(117,544971292731113504),(119,136903694753961),(120,544971292731105312),(125,123155771826209),(126,10537361542),(138,114861530536291476567720016),(139,8966085996559346057350),(140,1116963082842374176),(144,6936786505969716838540),(145,1116998822741934174),(147,84672462856331),(163,1925166),(164,174243515532930815350438074963846827999279),(165,222104838832168),(177,1842038771873669164),(178,9150679558429120848019),(180,788223404620783751),(184,76171477090079192823234716),(186,8486322008206566809616),(187,4612109392530448465962),(189,55919534564749182701256838),(198,9003105606937009922230),(204,562985691509030944),(205,15637487750),(209,32340684347767820887670790),(210,1711496509650796636),(214,15101264077),(216,17531343052985563827470346),(217,32038452888361113923944458),(222,10469515297),(226,102266259734699),(241,62871669594184056575180936),(254,1094495670428688586),(258,842274297670394003),(259,4464575984982204735520),(261,842269349062525062),(264,1747432393037717551),(267,8929061902373466005673),(268,1053928081825734689),(272,96718788480624495413166097),(283,981870486714064929),(284,8634112159971199967296),(289,4612167939325604323375),(292,118208037273745),(293,34456525915544702910005266),(295,136902151102633),(306,73450877460084016599351430),(308,316941969976580754293236432925),(314,126034796609696959604080660),(321,195164521971718),(324,106114751537198),(333,465521978879489530049099808910),(335,1139540462862344349),(337,1008911882129981473),(351,11806492703664504217632),(353,118209782194321),(356,864770299802419233),(357,9335174031210347634857),(364,2891904),(365,1121502422168363180),(367,2031745),(371,73446966471072129072193565),(377,9335174031210683580598),(381,846779545692618803),(405,337600487951451793540376236179105768652950),(415,9335174031210683146397),(417,138548934615101),(419,1121502422369714342),(421,53332488683552),(432,842273747645841542),(438,216059672625224),(448,8486515705333084250312),(449,123158188392481),(452,136355146375274),(453,7121267441558950232111),(461,626472622245376600604285747350),(462,1049465171511795922),(463,936858133631975564),(464,1135044011537080521),(466,16913268865),(469,105562780344367),(470,139103925903541),(471,1630433370859986986),(472,576511335945879578),(475,102266997989527),(477,8302021236950171861131),(480,73148646149317537614151818),(483,16913465473),(487,36271648864101102147436584),(490,130306826453197),(491,120409141239978),(497,11745280135),(500,106115154485405),(503,14429913271),(506,103366643761291),(508,15705358383),(509,1657391190574424112),(511,27506272503542194532073478),(514,106114617548957),(519,972895731307430035),(522,1121502422168215697),(528,1072111691360831840131811246127),(529,103916332499115),(542,517290344743221004575411198405677370736680),(544,13614273622888107409456),(546,8966158069546815512711),(547,11142315338119445266446),(549,9150639008432972570679),(551,123154966519841),(554,133055739748507),(556,4722830383870988599310),(565,1824024375511933004),(569,11585118278274758623261),(577,136903762043084),(583,576514084792041504),(584,963856088674541596),(586,2596455474971368953488855702110240),(587,1094496219781619895),(592,1094498968963309715),(594,1630441619277496362),(596,12349530247),(599,1053965472469172313),(614,123709555286161),(615,12987624790974366711840),(620,139103053766856),(621,1135035763991093344),(622,9335110971468977643707),(623,127008090284167),(633,117659959148678),(635,73148092724462484783751307),(638,1008927827197239452),(639,1540284404713799735),(640,12618090910408166268998),(649,1117015863359905820),(664,9298253511568553222300),(669,76171477315281164759916679),(671,75264598429064819509657769),(673,972895730502393991),(674,118209782104209),(677,114852565094406981922807837),(682,73450914547254989904601288),(686,111234457636805684796825645),(689,626472924476808986263375249577),(691,13355929156955920621615),(693,517286689427102108695301729244003095109658),(699,9664471121),(705,1585320401323098144),(717,11437814574651831443511),(728,316949223642192429954210660384),(736,4722888963654916227154),(747,96723215973956399202172960),(760,921139219441970303187357696050),(764,626468388938756412872705859722),(768,136354072633434),(770,1139539363686260893),(771,76171514204267911373553831),(782,1121524415823773900),(803,28992077918),(815,436900845263970352),(816,213308745809960),(817,213310893555784),(818,222652312666118),(819,15101296841),(820,123708816728209),(821,224853617901608),(822,139104060407869),(823,73450729886136376067539078),(824,136354877939814),(825,139104060383445),(826,3547451),(827,119311374540934),(828,216057524879400),(829,3186959),(830,81073590392406022),(832,136354543091917),(833,9150454358654328357008),(837,181972664418344),(838,220455571390504),(839,3187043),(840,3187015),(841,162181455118376),(842,11745312907),(843,32038674276311596202786826),(845,38689869460746878073749542),(846,517290349550174368700421399891267817955372),(847,222656742391880),(850,1094477526070509718),(854,3547439),(857,74961887142613322904117342),(858,3350845),(859,103366643605651),(861,1139547611231781084),(863,3547447),(864,1094495120471548054),(865,4722789854223926706202),(866,1418697111117643826),(868,1094498968694874259),(872,8929174493463661822102),(877,8929206034601757237383),(878,3547457),(879,4722789852024635015190),(880,3099395317538511470598),(881,11806479192865622130736),(882,7464233779847474707328816963518536),(883,563003285842886688),(884,224306009833544),(885,284754017687187866719888007194),(891,3187027),(892,3088727),(893,2842967),(894,3449175),(895,3514711),(896,3383643),(898,3039579),(899,3514715),(900,9334894775043940892811),(903,5111781311528204660937307819016248),(905,1099011914909311159),(908,37783396497499936804028481),(912,12550643862),(913,3481959),(915,38689094508318756245340177),(916,108211921663782136115421222),(917,3416427),(918,3481963),(919,11142297321521979711530),(921,76473745663672971553325268),(923,972895731106586825),(925,5131994362031248947700329339093024),(928,9335169527061367193780),(929,213856219643910),(930,14698127502),(931,3449203),(935,824256598411174023),(938,1094477526070542490),(939,4722911475055714828344),(943,96718788228419618752167965),(944,6936818045462168944774),(947,117659959246994),(950,4722789856972772868128),(951,8929210537655118815371),(952,118209849516210),(954,28455207006),(955,28723642462),(956,8486331036855090684078),(958,16980074653),(975,36391713812676230963383885471431262230),(980,73148498570861897797746822),(986,14429937811),(987,1008901983707070513),(988,111829881547431942942285874),(1027,1139531116342124698),(1029,963870386151374982),(1030,1053959968669909081),(1031,76171513983568989845381297),(1033,1892398),(1042,599229174639565999459250823302),(1046,116010826260627),(1055,73450766923757856256327884),(1056,14832836817),(1058,213862662881379),(1059,1117019166458323040),(1060,4612109392529710120989),(1061,139102986346675),(1062,3449209),(1064,1116998823077920948),(1065,9298280542511763652752),(1067,1693419988130259032),(1069,4722911475605000609830),(1070,4722911482202540408888),(1071,14698029195),(1072,4722803383716452892704),(1074,1040432681274458250),(1075,1441187618644942880),(1076,133605830647955),(1077,824256598410469415),(1078,544999333499224152),(1079,2176963526717933445159),(1080,1139544861915750605),(1081,119311240405195),(1082,12282110087),(1083,76171514204267913856876744),(1085,37480722275684918531293224),(1086,37782879826509344557883406),(1087,1094478076094898346),(1088,1657393389329195085),(1089,1585320401457315857),(1090,11142315338119512449038),(1091,1094477525801844870),(1092,118209782169742),(1094,8633923006042299809964),(1095,13577380158383141167151),(1097,1657391190573965353),(1098,13423141001),(1099,118211527385238),(1100,837771247731761298),(1101,139104596893867),(1103,123709823869082),(1104,76171477090079192823267484),(1105,3514721),(1107,3449143),(1108,3121473),(1109,3416379),(1110,136354474958935),(1111,9298010295745849467036),(1112,9298028310144627409052),(1113,4722911475605470642232),(1114,12953518253),(1115,139103322218696),(1116,138554371612865),(1117,76473487328187847724949713),(1118,139103322202266),(1119,3481903),(1123,869297544030929050),(1124,120406926311558),(1125,14698111110),(1126,7674746360701251584139),(1132,1204366),(1133,38689426680315922522431502),(1136,139101174358189),(1137,15705268371),(1138,3416445),(1139,9150593972441799458873),(1140,106114953126063),(1141,1139547611231617208),(1142,14429593735),(1143,1139516821147631770),(1144,626472621950201671078523887816),(1145,85771571175457),(1146,120409073827982),(1147,9597706286),(1148,130304208887976),(1149,12550627462),(1150,96217603424395),(1155,1139547611231699122),(1156,14698602643),(1158,3416411),(1160,1896072624640409638),(1161,1139547611231748312),(1163,16644833409),(1166,8486484121853924925523),(1167,8929260079443331440723),(1168,1134992872366907451),(1169,8486340029205837258813),(1170,9298212941231439749181),(1171,1612355193964904486),(1172,8634085096041432768608),(1173,18438258805648117498970122),(1174,3481969),(1175,1135030266030686301),(1176,8486326530506415587462),(1177,134154512908402),(1180,1053962723422060682),(1181,846779546565034131),(1182,1094503367077224661),(1184,8486484158686758821927),(1185,123709286916241),(1187,9298010295746184970396),(1188,1053958323832209555),(1189,136905573990569),(1190,118207634555014),(1191,14429642890),(1192,102816753819802),(1193,1445688469694595098),(1194,133605160050835),(1195,120410617782426),(1196,8633918497494601515146),(1197,1094498968359362743),(1198,1918659564040838266886),(1199,3416435),(1202,123709823754385),(1203,13651153631026661179442),(1204,111830250545370408382062647),(1205,2580783),(1206,5755960665082306461784),(1207,120960977617083),(1210,4612231017210527318076),(1211,13208332681418425950255),(1213,3121467),(1214,4612231017210527285304),(1215,963870386151342219),(1216,96718788480624496352821280),(1217,13577348630436500594705),(1220,139104060407925),(1222,11476877451),(1223,9335147004664445837516),(1224,1117027414004408500),(1226,136902151184556),(1227,139104060407989),(1228,11585073225236054728730),(1229,842272098110234792),(1230,120409074057386),(1232,1134992874514653275),(1233,138546586230899),(1235,1139544860908855483),(1236,129207382007947),(1238,1035946125889290383),(1239,1035946125889290374),(1240,73148314112430563477078228),(1241,1094495120404332698),(1242,1657393389530382384),(1243,3449191),(1244,1013431426891849943),(1245,1058469622188753101),(1246,7084252354570109820987),(1249,4722803383716721393696),(1251,1053963273782313164),(1252,123709622509772),(1253,1630371791766110250),(1254,136904298930380),(1255,136352328261805),(1256,1090000867967975594),(1260,123709890977992),(1261,1728659),(1262,13872528070710125060152),(1263,113643749973274493660618808),(1264,869296994879168658),(1266,1121530463070650568),(1269,1035928531287302278),(1270,12953518129),(1272,12953493680),(1273,106115020210320),(1274,15436898479),(1275,1859759),(1276,17833685210871661313736710),(1277,136355885326525),(1278,134156727500975),(1281,10335953035),(1286,1121520016703504534),(1288,563008783602286640),(1289,120409141239986),(1290,7505387856700126030729720984199195),(1291,8670992152169519997106),(1292,1630371791766306890),(1293,134702725243050),(1294,1657384043413250121),(1296,133605831123122),(1297,139101174431901),(1298,27918336094),(1299,38690238350587407785787421),(1300,1163291),(1302,4722929496601989464156),(1306,4722789853673566847002),(1309,4722911470107442470962),(1310,118761685926023),(1312,1139544861848600785),(1313,1035946675981140168),(1314,1121523315305275561),(1318,9187514495383203635400),(1320,1612355193965133894),(1324,1121529913046130869),(1325,4722789854223926640666),(1327,128106058154153),(1334,15101296729),(1338,1058466323049701515),(1341,12013715603),(1343,1139544312227045589),(1347,1117016417009008840),(1348,106115422896285),(1349,1139544861982859464),(1350,1228827),(1351,1228939),(1353,1441187618577834016),(1354,11745247375),(1355,1121530462130938039),(1356,95667175825457),(1357,1139544861848600780),(1358,1842040971433844776),(1359,120956816359563),(1360,12282183825),(1361,12282159242),(1365,119861331779735),(1366,1053937981860438159),(1368,69290938346567771454956415572857290778),(1371,981886983818403975),(1373,139103322112205),(1374,264944558653512676857186967592),(1375,133603012305043),(1379,9187573047126564462797),(1382,8929070911221921120426),(1383,1121522765885251784),(1385,63145348290971402350547985950191345693),(1386,14020088512500852416604),(1388,12282085511),(1389,4612176956971091918888),(1390,15200986377992186560592),(1391,869295894830579856),(1392,1261591),(1393,221207),(1394,12952510521),(1401,118211594018951),(1402,8929066404873044705419),(1404,9335169527061367455961),(1406,38689094508320405579890717),(1407,8929206035155875692742),(1409,106114483200145),(1414,118207567044679),(1418,76473192009122789901680778),(1419,1139516821147566234),(1422,73146911988722182323912850),(1423,8929066404872709161106),(1426,15200693613226860347424),(1427,8929215044004330766538),(1428,8929282601297611768013),(1429,101167351947411),(1432,70729097265498520244568235),(1433,940931148534689183821977886780),(1434,1058452027854921882),(1435,8633913997743332073614),(1436,1089990971021205705),(1437,8929264583050610270409),(1438,1666466566462398514),(1440,86321461862534),(1442,8929061901822569136274),(1443,1089998115900416135),(1444,136901546647641),(1445,136905572950073),(1448,96718788498638895130804256),(1449,11806479192865622065184),(1450,76473745605103084304244904),(1451,1139539913106481325),(1452,599229175598796675348692066443),(1454,127005942538378),(1455,1103514961828012178),(1456,139103322177736),(1457,8966176069101918019757),(1459,139104597278893),(1460,9335174031209609765079),(1461,100615851221126),(1463,1094478076094898330),(1465,869297544769151130),(1467,123709555286215),(1470,1139544861915488429),(1472,76473745636648624875774153),(1473,76473708765686172778922184),(1476,224854490382385),(1478,136902151209143),(1479,36272091640008665385730100),(1480,1094493471136735379),(1481,1121529913046376658),(1484,851282596369686674),(1485,1094477525197996179),(1488,1089990971155439762),(1489,15200693644017212915800),(1490,76473708765685620539818156),(1491,12618090910408166268950),(1494,12282183827),(1496,139104932864208),(1497,106115154387089),(1498,139103322202320),(1500,9335174031760506552529),(1501,1139547610023698649),(1502,1139544311153000629),(1503,136904298946705),(1504,1121523315305357481),(1505,134703127953589),(1506,1139544861848338609),(1507,9298280542513306992820),(1508,111225787635546051230203952),(1509,1121523863249158325),(1510,8929061902373466046630),(1511,4612231018311045414952),(1512,104575551798932480008347677),(1513,62478746394127924395127306217507848288),(1516,136351656190009),(1517,94018647244934),(1520,114852675792881974466011165),(1521,4612231013912730566708),(1522,1058448728715903115),(1525,123709890822301),(1526,120410617757883),(1527,102816485294234),(1528,133605831155925),(1529,981904030141407378),(1531,12550643854),(1532,1117016417411711188),(1533,1094478076094881962),(1534,1117027412326662344),(1537,139102986313901),(1538,1121529913046163637),(1541,103366643761299),(1542,117659959222411),(1543,12617998490),(1544,1094495120403939478),(1545,6899906535768877908119),(1547,15906685155),(1548,102814740267142),(1549,98416425255046),(1550,8966135548799832473746),(1551,114852675792886373519163437),(1553,120410952777862),(1556,1094498968963571890),(1558,73450582456316567458594962),(1560,837748699420827695),(1562,14429569159),(1565,111829918476942290041921591),(1566,73147133372170714242826386),(1567,138554371711148),(1568,1878064824006098994),(1569,106115489996969),(1570,4722789847626051567654),(1571,11437499272096421175334),(1572,128107534688406),(1573,1117010367815032890),(1575,120410684416142),(1576,1139547611231699154),(1577,139102919409821),(1579,100615851229329),(1582,12282208401),(1583,8486511180284925698087),(1584,1094495120403906699),(1585,11585118260682304167978),(1586,12349530259),(1587,1139531665762648237),(1590,4722929496601922355292),(1591,10537255051),(1592,9335174031210079281335),(1593,102816753819818),(1594,76473487157030168680571050),(1595,995415378779332754),(1596,76473560948512811589664939),(1597,1139544861848338604),(1598,130307833036971),(1599,12282282131),(1600,833262149740863630),(1601,1008891537675518010),(1604,837755299107913761),(1605,1116978476005138460),(1607,14429692051),(1608,1013422628717961364),(1610,8966153565944704819334),(1611,118209245298823),(1612,968374537145409671),(1616,14429905050),(1617,73146948904731627220058258),(1618,806229005225246854),(1619,1135030815786868892),(1620,138554706436213),(1622,9298248963432396005392),(1627,6936818046562083356826),(1628,1139547611231781052),(1629,53199082445646305766228104),(1630,53199082445646305497776263),(1631,99517682008208),(1632,106115422945461),(1633,1139516821147656367),(1634,1139513522210095274),(1636,15100223569),(1637,1135028616763613340),(1638,1117016417008943248),(1639,136902151110825),(1641,15100256345),(1642,76171514204267911373545639),(1644,1139516821147680944),(1646,9335174003719671251113),(1648,139101174423733),(1650,14295900304),(1651,136354475982937),(1652,14362091609),(1653,1103483076057931942),(1654,1139516820946280621),(1657,1121530463204679852),(1658,1044958273215070297),(1659,6936818041062713122950),(1660,9298167934925336166493),(1662,123709756252314),(1663,123709488234700),(1664,68009899714159784504950952),(1665,1711436585058926652),(1667,73146875099735434166681735),(1669,120406858768467),(1670,13208386729564038815782),(1672,869298094457921712),(1673,9187577550725185020087),(1674,119860794843274),(1677,599232499111769452597506064552),(1680,101167351849095),(1681,12282208403),(1682,9187577528183787217063),(1683,136902151168176),(1684,9187577528183787217046),(1685,864776896872185889),(1686,1135043460975263849),(1687,11745337483),(1692,936828446616674440),(1693,114358941212808),(1695,981886983818363026),(1696,828762948495360138),(1697,11745280145),(1700,1117021365884239977),(1704,14698274955),(1705,846818694760842776950768074774),(1711,1013431426757615773),(1714,842273747646120104),(1717,13872528070710125191224),(1719,842270998262898835),(1720,1094477526137757831),(1721,6899911046515666509959),(1723,12618117945200271351830),(1724,136903225057464),(1727,4929066279031579845472555744329754),(1729,136901614297260),(1730,11437499272096421175318),(1732,1094495120404078731),(1734,136904298914000),(1737,126456051392551),(1738,1139547611231748280),(1739,1139516821147631786),(1741,1008892088102420513),(1744,1117021357562339383),(1745,9150620988537844391975),(1746,1094495120404390089),(1747,28455182430),(1748,10335936647),(1749,11806492703664571277344),(1750,11437247068317056942099),(1751,8634112112688173015079),(1752,792357796103220073476047437872),(1753,1441187618913452080),(1755,106115489980561),(1757,1099011913835569335),(1758,124806113878154),(1759,106115489964177),(1760,2892057),(1761,1824026575072108616),(1762,12617998493),(1763,36272091640008664647409713),(1764,1837537373954220104),(1765,6863017558368784269427),(1767,6125540256393235927987932551790632),(1768,11745312913),(1769,1914089222441812010),(1770,10537279627),(1772,12953542813),(1776,1013428677441200273),(1777,123709554925713),(1778,8966135553199758000274),(1780,1121529912375124149),(1782,136902151151773),(1783,123709555376273),(1784,7896026214897271586959),(1785,103916332564659),(1787,29319550543490297289408561),(1790,1139547611231649980),(1791,38689869402176441069002778),(1792,65894353213230434428870807),(1794,1693419988130259000),(1797,1139516821281865896),(1798,136902151209141),(1799,4612109392530448441376),(1800,11806479192865622130735),(1801,8634062632474423517318),(1804,136904298856652),(1805,136904298856605),(1806,11806492703664571351087),(1807,1360122824748253222),(1808,61479310120983581885907971940762877992),(1809,9335174031210683621558),(1810,139101174472872),(1811,8195009592078595304595239553302568),(1812,139101174210617),(1813,9187577554022981533865),(1814,76473745668179318281838764),(1815,1139544860841803964),(1816,11142099159290017587238),(1817,950361788171845811),(1818,1139544311153205436),(1819,1121531012490952889),(1820,1089998668676251814),(1822,11585037196439035723823),(1824,139104060121269),(1826,9335174031207529119901),(1827,1139547610627350707),(1829,1139544311555612853),(1830,7627107077052457967525339045756980),(1831,423374103127646240),(1832,1010270902270517682980094640178),(1833,103916131229862),(1836,136904298438801),(1837,136904298954956),(1838,136904298954897),(1839,139104932864145),(1841,100615113023626),(1843,869293695404581009),(1845,599234314308432927697543848106),(1846,76169411027718040785748122),(1848,138548934877277),(1850,9187577550176570228920),(1851,9298140877039728304144),(1854,119857236893723),(1856,53175245572228331539964286925090848782),(1858,1139547609419653304),(1861,297140974715045566830726447156),(1864,113643491624268673533354039),(1865,1094478076094881946),(1866,15704498285),(1867,8006828266634064593036),(1868,136343804387383),(1870,111829881506892948957519927),(1872,1824007880823758854),(1873,1121529913448792245),(1874,14698340497),(1875,98967926169768),(1876,108203104088588605979025455),(1878,9150639005135377129515),(1879,1139544861848379573),(1880,11142887295272188502030),(1881,11142887365091176865806),(1884,9664077871),(1885,106115422855313),(1887,16643792985),(1890,85771571437601),(1891,139101174341777),(1892,1135043453861503065),(1894,1135024762163830873),(1895,136902151053457),(1898,16913350765),(1899,10469777441),(1900,9298140877039728304161),(1901,6494010598407284031622),(1902,8929075414271926919334),(1903,14020660531776807731260),(1907,8486470663287348846742),(1913,9298212957725321977899),(1916,1067450430144184464),(1919,1035937327380496551),(1921,1094475326778867880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dbc43f854317b5 0x1c4c4fd88b7017a 0x2e4408b405f8d92 0x17c29480bd088a) (w 0x17e05a80370032 0x21fa05cc9cf1ae1 0x45a0ebcb6f00b2 0xd1601b80b5088a)) (q (w 0x32644fd81d70011 0xd1429485a90e26 0x59401b80b504ae 0x45a02fc03700be) (w 0x22dc05e8b910a86 0x45e01b80b50032 0x2d8a0b2c0d70655 0x16940b2432b8662))) (q (q (w 0x125c08b84fd0b46 0x17e01b80b500be 0x17c19980f716dd 0x17e00c8037016a) (w 0xcb4198853f02a5 0x105c222800903ae 0xa9a08bc5f31b76 0xcac6c188eb1556)) (q (w 0x95c6dd81170a52 0x17c05a85f318e2 0x200a00cc019006e 0x25ec23940379952) (w 0x94228405f8a96 0x45e012850e816b 0x220a0b2c0250a15 0x9424f432d804a)))) (q (q (q (w 0xf7e012850c868b 0x114a215c0250a11 0x942514433804a 0x10ee0128848886b) (w 0x25f2222c0251385 0x9436f4451804a 0x11860128a3a88a7 0x1c62239c02510b9)) (q (w 0x943234497804a 0x127e0128a24893b 0x1dd2251c0250eed 0x9451a44ab804a) (w 0x13c60128ad289df 0x218200ac0250029 0x940bb44f5804a 0x13f60128bd082ef))) (q (q (w 0x1702284c0250d35 0x9432f450b804a 0x143e0128afc8a1b 0x28b229fc02510d9) (w 0x944ba4543804a 0x152e01286c28a8f 0x369a2c6c0251afd 0x942b545c1804a)) (q (w 0x14601280508ad7 0x383a2e4c0251421 0x943b645cb804a 0x17660128ab08b9f) (w 0x236a2f1c0251889 0x9452d4603804a 0x18e60128e4e8c33 0x1252322c0251bfd))))) (q (q (q (q (w 0x941c54495804a 0x191e012870e8717 0x31b232ec0250ead 0x94459465f804a) (w 0x1a160128a268cff 0x48a343c02512d9 0x943594123804a 0x1a6e01287268d13)) (q (w 0x1e7a2d8c0250b61 0x9413446a1804a 0x96012873a84d3 0x336419482d51599) (w 0x1aac16a899a8d57 0x1592355ccd919ba 0x8c36d46af8b4e 0x1ace26a8b388d63))) (q (q (w 0x1ae61668ceb0c45 0x158452286770a9d 0x19de62485648a9f 0x1096212809d0dc1) (w 0x165235ec18103e9 0xf3a2cac1ab16a6 0x1af46e743cf830e 0x1b743568e808d7b)) (q (w 0x11bc16c842a8d87 0x37b416d42d98ca6 0x40c5f242db880a 0x194e1ed89d0880b) (w 0xd436e87631665 0x1b2e327830f093a 0x1272367c8e5093d 0x6ac27746d78dba)))) (q (q (q (w 0x9632a80248db3 0x1e0a36dc74f1261 0x2e9c3f446df90ea 0x1bc612a8d6e8dc3) (w 0x35dc2ef86f913b9 0x1bd60b6854e8de7 0x10d237cc4030761 0x9f431f44358806)) (q (w 0x7840f380908e07 0xefe1e983be83cf 0x13f21e9cc731599 0xc02382cc3b0e0a) (w 0x1743b7470f8662 0x31c3df405d8392 0xfe5ec803e8e27 0x14a238ac9430a2d))) (q (q (w 0x19643f247178a7a 0x1c7e27585148e33 0x187a393c4cd16c1 0x1740e34739873a) (w 0x71e01a8b2480bb 0xd12384c1030e11 0x1d7c3d1473b8806 0x1cf638c87eb0fb2)) (q (w 0x1a6a36bc6d706b1 0x31cc311473f827e 0xd439a474f8bfe 0xb9a3abc5b90ea7) (w 0x192c40242e78986 0x176626185d88eb3 0x319a3adc6cf0c5d 0x86c0e3475d8662)))))) (q (q (q (q (q (w 0x1da6620849e8ecb 0x36a45fb476b8806 0x3394050476d81ee 0x1dce25e81648edf) (w 0x2f2a042c0851d2d 0xb54751477584fa 0x1dfe39684aa8eef 0x1d6e2c4864b0eb5)) (q (w 0x22f23c5c6bf0939 0x86c2864791820e 0x1ebe05982608f3f 0xd9a3b2c6590ec9) (w 0x32e41e947bb8652 0xa5a3e5c1db03ca 0x199c1ba478b8f16 0x1d023eac965127a))) (q (q (w 0xaf423947df9c82 0x20e601a87509067 0x10c425380b10835 0x20ee25e848e8863) (w 0x3a9a367c6cf0c65 0x210e1b383650322 0x212632684cb091d 0x213e076830d0c31)) (q (w 0x66242ac2250b9d 0xf7408e4859844a 0x21860408c3490bb 0x150a367c30f0d9d) (w 0xffc05a45438bbe 0xffe24288f0816b 0x1e9a1d6c3ad1749 0x15ca431c8370986)))) (q (q (q (w 0xadc3e8477f8efe 0xb1c413486d8fc2 0x10140e18b1c90f3 0x222e12284ee9107) (w 0xda2448c2bd0f25 0x203e1688b8d101e 0x22764f88cc3197d 0x1f7c1e9819111f1)) (q (w 0xca41b38365113a 0x18bc21685ec8fbf 0xd43b1830f0d9e 0x244026806c8bdb) (w 0x252449c462f811e 0x210a084c0070212 0xccc1808a2312a2 0x70c1fa433381ee))) (q (q (w 0x20a409b87ac87eb 0x1ff43dc87f6913b 0x1ee63fc88010ffe 0x10ca452c9291041) (w 0x39c37e84451a16 0x230610d89b49167 0x1fc4370c6e10fcd 0x1d76273875c9187)) (q (w 0xd821e8c3d10ca5 0x18440c465381a6 0x1c64251481b9036 0x1fac26d888e918b) (w 0x2dcc0a9488f8e32 0x194c081829d049a 0xca467b85a8919f 0x233c37a8103101e))))) (q (q (q (q (w 0x95c29686530006 0x100c40d46f581ae 0x1d1c3dc481b8b8a 0x1bd406b871901ce) (w 0x18e2467c23b04ae 0x1ecc3f28785027e 0x54c0dc8301060e 0xc467854f0b4e)) (q (w 0x1bd40818a030a5a 0x934150865301ae 0x2ec45e342a184ae 0x16d42db855107ca) (w 0x4b402b89d10b0e 0x18e401a844f0e6a 0xc1c0e181030436 0x1ecc501871907ea))) (q (q (w 0x2d242e2452d8206 0x39c37f87471186 0x1f9c3f48403118a 0x14b638c852d0fe2) (w 0x16942968b17101d 0x95c11d82a10386 0x35c14e80c1049a 0x4b2150c6530206)) (q (w 0x35c08182a116b2 0xa86329825504ae 0x3a12296c1b903d9 0x15dc3fd454f8916) (w 0x1bd618e877a8ca7 0x54a1e7c395079d 0xda23f8c18b12a2 0xca440748c3845e)))) (q (q (q (w 0x2734312480f971a 0xb441138368919f 0x80468848d18246 0x59c6928153050a) (w 0x2346468812305a2 0x9ec31083a70d5d 0xb4411588e90d72 0x23441b48123068e)) (q (w 0x54a1d3c12305a2 0x2ecc1b486af83c2 0x2e347818edc8d73 0xb441b482330462) (w 0x17cc5e248d1868e 0x23564978d0291a7 0x2ecc7638ce102a5 0xda40c48ade91af))) (q (q (w 0x2ecc13c86ae8313 0x1abe1688b8d06d2 0xf742a580e50239 0x2fc1a48beb1c36) (w 0x3654245848d139a 0x7840ca80ef04b2 0x2b7c0c483071dba 0x1fec3e982d1171a)) (q (w 0x48c1d387b30716 0x48c6938cbf0476 0x6241a3411d874e 0xe9c09182d1023a) (w 0x1fe473e86f8823b 0x20043fb84b709a6 0x150452c848712ca 0xa143ba8a971a26))))))) (q (q (q (q (q (q (w 0x7843bc815307d2 0xda44688bb30d5e 0x1f4c3fd811d171a 0xb441d387b30716) (w 0x1ae45c6411d8246 0xb44325880519c2 0x235c1e34259823a 0x62212cc11d04b2)) (q (w 0x626167825902ce 0x6245e68a5f1b29 0x4743ac82cf029e 0x4720c4c11d05be) (w 0x96456f42cf85be 0x96616782d10312 0x54c1a3c5ff1d5d 0x16941688ced0693))) (q (q (w 0x1d64167818904b2 0xb7c091411d823a 0x62615082a88247 0x47608e880f0245) (w 0xae016802b0d49 0xb637881dd0d6d 0x48e3aa81dd0fe1 0x2b40168dbd12b5)) (q (w 0x2dba016c0070de2 0x95c15382ab0246 0x27dc2a4866e8247 0xb4155812310d2) (w 0x1fe2016c257000a 0x20143ce85d9020e 0xd5c195832f0daa 0x31cc10d830702a6)))) (q (q (q (w 0x14a42bf87e510fe 0x1c644fb85490f66 0xa9c0c582ad023a 0x48c07282570556) (w 0x118c0838de484b3 0xb4198853b0c36 0xa040a9802b0246 0xaac153818b0ba6)) (q (w 0x2d8c2d4402b84ae 0x62c0b981530056 0xa9c2e982810556 0x48c0168c1904ae) (w 0x5bc60c402b84b2 0x95c15581230056 0x26343aa402b805a 0xb40698c190012))) (q (q (w 0x4d40e3402b8056 0x62e0a88c748247 0x167a12bc46f10ad 0x38ba12ccc7d0316) (w 0x592167c3710bfa 0x624152416588de 0x20406981308313 0xb4c0c442d1820e)) (q (w 0x22ec4d8432b82d6 0xcbe28a8bb5086e 0x221c5c6b70261 0xdcc4c743a790be) (w 0x34600280d087d3 0x36aa29dc64f16a1 0x265438c45418cb2 0x15fe27585168a93))))) (q (q (q (q (w 0x277a2ffc64d0ee5 0x1c2fc46598c92 0x88632a82208bf3 0x1bca32ac00513d5) (w 0x7843e5466f8c92 0x96612c859c8d5f 0x197a2cec7591dbd 0x1934342464b8c96)) (q (w 0x1a1608188248cbf 0x16c235cc0071105 0x74c2ca45b18cb6 0x1656328864683a7) (w 0xd6a134c13d04d1 0xf1a1adc34d0e32 0x194432e45498a92 0x150e32485428c8f))) (q (q (w 0x2d52324c64f0d9d 0x42c27b464f859a 0xffe24383fe8217 0x165227bc5111175) (w 0x196c13445958c16 0x15862b0852884d3 0x221bfc53306fd 0x30442328101070a)) (q (w 0x307a299c41318c2 0xcdc5de465b862a 0x48602681208cbb 0x100c25b890d09f9) (w 0x19443d546cf893e 0x1bc632887e08dab 0x13d476688490921 0x111673884448923)))) (q (q (q (w 0x1da44af881b123d 0x1d5623881168de7 0x1f8205dc5f50175 0x7a40a94773858e) (w 0x2f4a3bacdfd0d76 0x1f2e48b8827108e 0x18223f8c86d0f79 0x7a435d4437886e)) (q (w 0xadc29d46099bfa 0x200c75f8206901f 0x12f440242078ffa 0x143628687c09037) (w 0x24843cc831d0fc5 0x206e40d87f8863b 0xba412c3fd0865 0x222fbc5f714b2))) (q (q (w 0xef422f84b10152 0xef60fe8413147a 0x6ca424ca990b9d 0xbb41758047039e) (w 0x1dc61568770839f 0x19a467f89c91bc1 0x17e122805e8cd3 0x1592321ce370c85)) (q (w 0x260441a48578746 0x1872436c7ef0f92 0x300c30ec4e709c6 0x220c42b85189107) (w 0x100c3824857829a 0x1fe43e9879d0f82 0x220e65c88008e0b 0x1c1245dc1e103ca)))))) (q (q (q (q (q (w 0x12dc171861f0bba 0x215c60184d509d6 0x71a30fc8bb023a 0x83c3cd872711e6) (w 0xab438c8c0309d6 0x1fa2468c8570c4a 0xab446886cf0246 0x83c30f87190c4a)) (q (w 0x300c26a88bb10ae 0x300c26a87f88247 0x39418087d28c3f 0x100c08e87190762) (w 0x300c25b81db0c3e 0x76c0c543b183c2 0x76e0f081e51972 0x177426a84b70e09))) (q (q (w 0x13ac0f281db0c7a 0x48c1d881e11806 0x22da091c7f71176 0x32e40918aff16ee) (w 0x135427181e103ca 0xd9c42881239806 0x76e08e81510676 0xee119803b0c5d)) (q (w 0x1f921d8c5f31295 0x186230fc79d061a 0xcf4428462f8356 0xad43f446cf823a) (w 0x215e1d881528e0b 0x1fdc3fc876b1001 0x110622085b68ed7 0x16da45dc75d1cb5)))) (q (q (q (w 0x264428a48d18436 0x22ee5b381511176 0x1d742cc81bb1cd5 0x235e45d84d50662) (w 0x13c4e681230a59 0x622296c3310eba 0x7b409182010c36 0xa842968d4300d2)) (q (w 0x16a40db82fd0602 0x1d740a887410c7a 0x235c45d84eb0662 0x34a454a829a80d3) (w 0x302c17e82a10b52 0x350408e89ce83db 0x1c2460581ed0b52 0x1a431a81e503be))) (q (q (w 0x235c45d8331029a 0x7964e48b3a80d3 0x226c11d85dd0ed5 0x1be4072830105fe) (w 0x200445b81e50fee 0x12dc198875d0ff2 0x1c6445d806909aa 0x32e405c4069823a)) (q (w 0x75c01681df0012 0x474198806910fe 0x5e00b8534805b 0xb1c3cb811d0f35) (w 0xa043814069857a 0x2e9c37d84fc8173 0x26cc00c41df8806 0x8060028c9483db))))) (q (q (q (q (w 0xbfc18082531085 0xb5616a8cc08663 0xacc1088e310cc1 0x3246d64211855e) (w 0xf141e6856c89fb 0x61c0c08536878b 0xec413e81528303 0x38d20c3cdfd11d6)) (q (w 0xa34371427d89da 0xd402885e30da6 0x188a1d8c30f0356 0x31c41a0418d831a) (w 0xd0672586091bfa 0x14b63ee851f0fb5 0x1cba29ac46f09e9 0x2fac28b456d8356))) (q (q (w 0x61e30481868df7 0x58c33f8449052d 0x1c8c29b85250e3a 0x112624e86bf0956) (w 0x2fea304c3231d25 0x21bc30c47038646 0xb2c66e47418a96 0x30ea3aec70302a6)) (q (w 0x12f416c476b8bbe 0x3e46d48744897b 0x76434583b490ff 0x1bcc24f43b58792) (w 0x1a2e54c81c68793 0x1bce3ec85cb1051 0x341a44dc6ff0865 0x16bc32448bb800a)))) (q (q (q (w 0x18b22d7c199091e 0x1ba42f384730852 0x1d8c3698357153a 0x1cd42da8559006a) (w 0x183c21e4357806a 0x150a214c2c1058a 0xd4385842b0b56 0x4740b18796887b)) (q (w 0x1e6418e83150f36 0x11443d545ab8c4e 0xa5404c84088c1f 0x474135879712ce) (w 0x2a740ea879b0cd6 0x27c290875b0b92 0x127407386bf0e8e 0x1d443098d6b0ab6))) (q (q (w 0x198c38d86f7006a 0x11ec2828dc91b86 0x1324034860f08de 0x189c32889a1098a) (w 0x2663d187ab0bbe 0x156c5f1826b1c4d 0x177c32886131ad6 0xb8c18f409f8b26)) (q (w 0x27c214826f0b56 0x1644374869f0d6a 0x1cd43b187470b26 0xd407385470a86) (w 0x27e2ef864b0ca2 0x144c01a843d1745 0x177c32887a30132 0x1a430a40998f56)))))))) (q (q (q (q (q (q (q (w 0x194441c85df0ca2 0x11e404f431f8f56 0xc7c01a875108fe 0x114204fc7ab0ca2) (w 0x2643d5806914da 0x196204cc09f096e 0x38b4294406980d2 0x1ccc438863f16ce)) (q (w 0x273424585f309ce 0x2e644fd85d4813f 0x49e07a8126863f 0x10263c782250fdd) (w 0x2322214c7371485 0x14cc4ab80d5019e 0x2ec22d443d8826 0x36a05dc48306ea))) (q (q (w 0x11e646c812f023a 0x11fe3e2885b104d 0x17b2264c64d1075 0x2e242de85058e9a) (w 0x1624631856f02ee 0x127433a85c10e5a 0x1412299c30f0eb6 0x3a2c2da45059712)) (q (w 0x15bc0bb85330b7a 0x1704396892d18c6 0x1d6c216849d0cea 0x162432483cb061e) (w 0x14cc1ca8abc8a67 0x17242da82b30796 0x1b742e0892d0dc6 0xc3c3ad842d093a)))) (q (q (q (w 0x2f22299c5890c92 0x9dc1b245438ea6 0x16ae70688428b23 0x114a08dc27f0235) (w 0x7e4437874115ca 0x9fe24e86ad03ee 0xc1c1568741052d 0x83c2dec36706d2)) (q (w 0x9fe24e86bf04fe 0x16f624e86bf0b79 0x21ea2e0c0f919f9 0xd9c38c45c9879a) (w 0x6dc016818a8bab 0x183e08e82dc8bdb 0x3282309c6671999 0x169c3d8462d91f6))) (q (q (w 0x4840964649823a 0x192e076879a8243 0x1c8c68685ad0bc5 0xc5c2a3464d8956) (w 0x61c30e89128cb3 0x1ad66d289d88c3b 0x1d3c0a946e98032 0xca42d580ef03b6)) (q (w 0x214c35983f68def 0x2df429443d987b2 0x18742f98857031a 0x1da20c6cde9023a) (w 0x9142a386450936 0xd4c2f1449b8bbe 0x12ec33146b38c32 0xbcc40047378972))))) (q (q (q (q (w 0x311c0f882ea8e9f 0x30a440041f1848a 0x1c0c2fd8c788ea7 0x1eec115822702a6) (w 0x169463d47b18652 0x7fc50d47bb8652 0x7fe11581530f76 0x1aac1e981c10759)) (q (w 0x1ec40ff8363023a 0x6dc0c541c18652 0x62e08e87b10382 0x21420e0c6570f89) (w 0x4741b283670d5e 0x1d720ffc1510652 0x31ec71182f30af6 0xca408e85f31972))) (q (q (w 0x16ac17e43ad83fe 0x210c566457b8652 0x15ec2c88329023a 0x1a0a1d6c3ad0652) (w 0xaf46d1457b823a 0x31cc2bc8c7a8b23 0xd9442882811c82 0xeb40ff8329023a)) (q (w 0x20842a9847e875b 0x11fe48b882718be 0x4b460680230105 0x1f4a2bcc11d0256) (w 0x54a341c7ff0356 0xf4c129819103fe 0xca46cb836506ce 0x67c38c811d0d06)))) (q (q (q (w 0x19443e641ff8eb2 0x2262129c719023a 0xf4e08e83b714f6 0xf4a328c11d10a1) (w 0x1d6438c8365075a 0x2fac42e83748d57 0xea357ce1b1af2 0x1c644a1851709ce)) (q (w 0x1ec61948df28ebb 0xe1a3ddc719023a 0xf4a010c19d0042 0x333c1b48153064a) (w 0x1aac1e382790e32 0x1aac38c811d0f62 0xe1e3dd86aa833b 0x2943578373119d))) (q (q (w 0x4745cc88b1015e 0x15e2052c2790e32 0x7bc38c80ef090e 0x65405282f5078e) (w 0xe1c1e381530466 0x1c640ce835f03c2 0x12c2052c6ab04f2 0x38ac0a9419d89aa)) (q (w 0x17cc628835f8a52 0xcec5cc825f0166 0x47448b83a50652 0x1aac05282790e32) (w 0x5c608e8170814b 0x223212fc5db1001 0x43409642798652 0xf1e5988d96870f)))))) (q (q (q (q (q (w 0x1e8a1e9c6570fb1 0xc4c4ae46ab8cae 0x9bc51186ab01d2 0xa540ab815b055a) (w 0x70435488a70532 0xbac1788719023a 0x7fc0fb86a71156 0xbc42e2809d15c6)) (q (w 0x234c40083d3048a 0x177408e89170382 0x1a9c4af88ab178a 0xf1c0ff820f03ee) (w 0x1c640f780a50baa 0x3a64698800813b 0xf1e0c8860f0e31 0x186c28c81231a01))) (q (q (w 0x64414083c70bfa 0x17545e2809d06ca 0x2763ac81ef0e32 0x36521e3c9f905d5) (w 0x7da2e2c9070e2e 0xbac36388bf13da 0xb5c2e28801048a 0x4740e083d302a6)) (q (w 0xca418380a503fe 0x2743ac83370676 0x8471c41c18e32 0x7ec0fb8155041e) (w 0x3b419787c28043 0x9143cb8719023a 0x1c6408e82ef05d6 0x1a9c45587d31002)))) (q (q (q (w 0x121c24686370042 0xb5c5e085c50c42 0xca418380a503fe 0x1c6404e8759067a) (w 0xcdc19d81530382 0x16a438c809d0eb2 0xb5c52f402183de 0x1d6419b833b02a6)) (q (w 0x860108719013a 0x39407688bd0c01 0x8416f409d922e 0x175462187188043) (w 0x18dc197810c8383 0x1c6430285c50652 0x4b40978c0d0eb2 0x3bc310848711b2))) (q (q (w 0x1bc052811d032a 0xb7c38c82d70042 0x1c6416b81c106d2 0x276455b40a585be) (w 0x188c243848d09e6 0x37b414283231cba 0x15240a9836515be 0xd2438c812d023a)) (q (w 0x1bc0f78719014a 0x2f12010c2df0042 0xcec0ed83670c36 0x1c6445a87590e32) (w 0xd9a010c02105be 0xe9438c8ccf1c16 0x65632b87fa814b 0x2eec09140218042))))) (q (q (q (q (w 0x64477c82350c86 0x241c2f9835e8247 0x17ec75741919002 0x76e71287188383) (w 0x15920ffc8d9070d 0x37a42fb848d0a4e 0xd2638c814f0eee 0x18ec5d8851110ad)) (q (w 0x17cc1a4857516fa 0xbce38c811d05e6 0x27341d681c507a1 0x1c6401082f303de) (w 0x54a010c7591762 0x397c4f9802101de 0x8638c81ef0eb2 0xcec45a812306cd))) (q (q (w 0x1d6472f81ef0042 0xab403240218e32 0x94c38c8369013a 0x65401082de80cb) (w 0x16945e18bc48043 0x1754113822b02a6 0x48e38c80210f66 0x119c2438ba70fed)) (q (w 0xb7e47087b2832b 0x76a179c021028d 0x48c01087b30456 0x389409141db8e32) (w 0x76c66743498e32 0xda21afc7190692 0x34fa1c3c71903b6 0x199c6668c2908ae)))) (q (q (q (w 0x22644fe89fb0a2a 0x169c2948329023a 0xcf401087b305e6 0x1d744ed87190246) (w 0xcf419d838707d2 0xd7c1a482f30246 0x80430943878e32 0x30743ae89fb076e)) (q (w 0x4741f485d10bb6 0x48c194833d0676 0x843d985a70a52 0xe1c1b482f30e32) (w 0x76c38c835f0692 0x1fdc4d68b36870f 0x169c03280c1018e 0xcf418383690daa))) (q (q (w 0xd2417981230652 0x1c6401087b306be 0x1961c3880103b6 0x19c44cc851f0d89) (w 0x1b541c485a7013a 0xcf418380210f66 0xd7c17987190246 0xff41c38801048a)) (q (w 0x29448b806580ca 0x1c64091833700ca 0x333c129406583b6 0x1ecc03281530456) (w 0x48c19b833b0042 0xd7c37840218e32 0x1c6409183290042 0x31c22940218eb2))))))) (q (q (q (q (q (q (w 0x4743e040658042 0x296010849c813b 0x2002091cb9b1001 0x8470e41db8402) (w 0x8ae01084a28403 0x73a129c0210ead 0x6160c28245055e 0x73e01080c108a5)) (q (w 0x1bc17e823b025e 0x2747538365055a 0x1b62179c153064a 0x178c0ab89f91452) (w 0x1ffc03787d30356 0x843c2807100e6 0x7340a6820f05e6 0xbce0a8809d0462))) (q (q (w 0xd9406082ad0f15 0x1bc2d18d93025e 0x47404e82f303c2 0x37b476b41e18042) (w 0xd26209880085e7 0x2002131c5bb04c5 0x17ec400425184a2 0xe1e2e9880086bf)) (q (w 0x20021c4c5d11001 0x841ae43a5910e 0x9862dd826086bb 0x45a1dbc5bb083d) (w 0x17cc40041178042 0x104e010861487a7 0x184220fc0210c2d 0x1034400449d8042)))) (q (q (q (w 0x10462088800881b 0x200220ec5bb0839 0x105c40044198832 0x128e2e68800882f) (w 0x16ca279c0210b6d 0x8431945278042 0x16ce01085b48a93 0x10aa1efc02107bd)) (q (w 0x84318442b8042 0x16de2fa88008b6b 0xd6212dc25b1001 0x842dc43598042) (w 0x17164d988008b73 0x114a295c5bb0a55 0x1aec40044538042 0x174635288008b9b))) (q (q (w 0x2002230c02108c1 0xfa440045d394fe 0x1756563880087d3 0x11ca01ac0210069) (w 0x8407344738042 0x127e010849e81cf 0x2002255c0210955 0x8427745db957e)) (q (w 0x17ce510880089df 0x2d1a278c02109e1 0x2da440045f58b76 0x17ee2dd8b268bef) (w 0x2ce21d0c5bb0741 0x16ec59445fd8b76 0x183e2dd8b828c03 0x2002308c5bb15f1))))) (q (q (q (q (w 0x8415f461397e2 0x18566168800857f 0x200230bc5bb1689 0x8427a402f805e) (w 0x18c6602880089eb 0x2bd2319c5bb1879 0x16ec22a46378b76 0x1426010850888ab)) (q (w 0x328a303c5bb0c0d 0x8428546438b76 0x195e48388008a17 0x20020a4c0210291) (w 0x16ec656467193fa 0x143e010850e8d4b 0x216a247c021091d 0x16ec5d246a78042))) (q (q (w 0x1aae01089dc8d53 0x2002357cd951001 0x362440046bb983a 0x152e010854a8d8b) (w 0x1636010858d1001 0x2742363cc111001 0x842b546d58b76 0x14601080508ad7)) (q (w 0x20022e7c0210b9d 0x391440046f19bfa 0x1c6672588008e2f 0x39323abcde51001) (w 0x16ec66a47598042 0x1576010855c8ebb 0x180a2f1c0210bc5 0x8430c46038042)))) (q (q (q (w 0x133e01084ce8c33 0x1252322c0210c89 0x16ec2ca44958042 0x1e2e2dd8d1a8b2b) (w 0x20022aac5551001 0x158c40045318a62 0x19fe010867e8ac7 0x2f821cdc39b1001)) (q (w 0x8434347978042 0x85e2dd82168d0f 0x1a6a085c5bb0215 0x84344469b8042) (w 0x1b2636488008d13 0x1a82250c4a11001 0x16ec35846a18042 0x1b462dd86d08d63))) (q (q (w 0x13da3d4c5bb0f51 0x16ec34244f78b76 0x1ec643488008d0b 0x116200cc0191001) (w 0x842eb44598042 0x7f60fe88008baf 0x20020ebc1d71001 0x20fc400433f867e)) (q (w 0x1f164aa88008f77 0xb9e400802105cd 0x20023e6c5bb10ed 0x16ec01b426584ca) (w 0xb2e1658800806f 0x17237cc0210df1 0x16ec1e0405d8b76 0x71e01081c68783)))))) (q (q (q (q (q (w 0x2002361c0210d85 0x314440047338e66 0x20ee48988009073 0x1cfa41fcde91001) (w 0x16ec5af473f8042 0x1f563ea880090a3 0x222a3efc5bb0fbd 0x843af48538042)) (q (w 0x1dde3bb88008ebf 0x1ae23bfc0210efd 0x840b246b98b76 0x215e01088b282cb) (w 0x1d5212cc5bb04b1 0xac40047558042 0x1ee62dd87b88057 0x1762248c0210921))) (q (q (w 0xf422ecc8010042 0x16ec58f43d18b76 0x21762dd8ba090b7 0x1112197c5bb065d) (w 0x843b444458042 0x196e010865a8ed3 0x462434cb931001 0xef440041198042)) (q (w 0x7b60f68800877b 0x20020f2c5bb03c9 0x1dd4400465d8cba 0xcc619888008eeb) (w 0x213a424c0211091 0x8442a484f8042 0x1b5e01086d690ab 0x20ca36cc0210db1)))) (q (q (q (w 0x8422048338042 0x21b6010886c8883 0x200213ec27d1001 0x1c0c40046098c12) (w 0x16f601085bc8e07 0x1d02317c0210c5d 0xc7c40047418042 0x1a2e010868a863f)) (q (w 0x20022d7c0210b5d 0x8429940bb8176 0x150e01085428a67 0xf262dd80210791) (w 0x2002437c5bb1175 0x1b044004187830e 0x21de01088d08d83 0x9fa1abc02106ad))) (q (q (w 0x16ec3d7427f8042 0xec601083b08f5f 0x14121a0c3411001 0x10f440045058042) (w 0x27e04f8800887b 0x17b2224c0210891 0x8429a45ed8b76 0x1936010864c8a6b)) (q (w 0x200235ac6b51001 0x1ba4400461d8c3a 0xf662dd83d88dd3 0x126a0c6c18d1001) (w 0x84359449b8042 0x7060e088008043 0xb222ddc6f30fd5 0x8940e342c98286))))) (q (q (q (q (w 0x1bce3da80088d67 0x1fe430812d00fe 0x1fa400c0350ec5 0x2203fc86111f6) (w 0xd2449c487b90c2 0x222e15a86d6910f 0x130c18b856b05dd 0x8a40a942ef81da)) (q (w 0x23f4004422d845a 0x147c6e9456b992e 0x1ff43ff88998956 0x22d601a86d29167) (w 0x22ee3d385090f49 0x22f63ee85090fb5 0x16ca467c5531a19 0x39421e7c4f3079e))) (q (q (w 0x53c32748d19712 0x1f6c75487bc8c9f 0xfac6fb48d38fba 0x2366476800891af) (w 0x17c246dcea90f7d 0x236c3f748dd8e92 0x91436c48db8fda 0x23a62ee847291bf)) (q (w 0x4ba32fc1370cbd 0x17ea358c0d50d62 0x1eca217c4ad085e 0x12b600480818102) (w 0x2822fdca8d0df1 0x1aa475c37507ba 0x120421c8c0d010a 0x4b409588eb06e6)))) (q (q (q (w 0x3e426b86670a2e 0x2e9c37e80e680d7 0x23b46478b40810b 0x23c605789328873) (w 0x24ca47cc23b1265 0x39432248fd87fa 0x1fcc09a87aa91ff 0x240e20187689203)) (q (w 0x24163f0856d105d 0x241e29b87230955 0x1cf2485c6d70fa1 0x192c3f448e791ce) (w 0x1eac076881c8c97 0x25c136824a921f 0xa4a125c293052e 0x2082009c2950026))) (q (q (w 0x11bc32349138286 0x21412287d6922b 0xcb43c4491788a6 0x1bfc4518d53174e) (w 0x361423887d8865b 0x29435f8e29122e 0x4741d687c1018e 0x246627584e10fee)) (q (w 0x1fea48dc0df0109 0x1f9248fc7f708e2 0x13ac48c87fb0286 0xe7c1d4845a9233) (w 0x10e4164439f8116 0xb2648c84eb0fd6 0x2222dcc350011 0x323c1db845b15e6))))))))) (q (q (q (q (q (q (q (q (w 0x116e48c84e109da 0x31bc026811b0241 0x323c511845b01ea 0x49a08dc33d1232) (w 0xd4c0f84127839e 0x49c64788d886a7 0x1f02093c2b5048a 0x1df415181270586)) (q (w 0x246408d82c9089e 0x34ac3f5411b89d6 0x31c04240fb81f6 0x1fdc07d851908ce) (w 0xb2607286f8824f 0x116e03b8aa30bf5 0x1f0422d8d3903c5 0xea44a187f7024e))) (q (q (w 0x272447980fb0e4e 0x23cc45b82370e4e 0x138c26a84e70fca 0x49e08d84b701f6) (w 0x1fdc37c8ae30109 0x12dc39384671392 0x37c0ef445b89ce 0x37e07680c70dd6)) (q (w 0xeb415e80c7122d 0x119c4e4881d0fee 0x1f0422d87271cbe 0x139c26a8127023a) (w 0x1e2409987a083bf 0xeb406f878088b7 0x4cc08e87c10fee 0x191c06e845281bf)))) (q (q (q (w 0x1f7c3c080dd848a 0xf643c688910f26 0x22dc06f8cff03ca 0x4743e084b70266) (w 0x135422d84e7024e 0x3743cc40df8236 0x1e943d587df057a 0x1f0467f81e507b2)) (q (w 0x13542738127023a 0x37606f88b70236 0x914063891b08a5 0x3743fb83ad0f32) (w 0x49c08e87c101be 0x46c26a81df08b6 0xd94156845281bb 0x46e08d8ed681bf))) (q (q (w 0x77e476885f1845 0x37606e811b0ff5 0x366a08dcce70d0d 0x4f43d241e59d8a) (w 0x1b1a09ec8210fda 0x18543a987b10156 0x13b62ee88f889c7 0x1006200842d0a15)) (q (w 0x11422fdc4030029 0x207c40e8615857a 0x18da375c0c7010a 0xb1c34d47538206) (w 0x100c27f87ea8f63 0x13fa382c705056a 0xadc1ac47df8806 0x22d645a8db286b3))))) (q (q (q (q (w 0xa161b282851161 0x236618e89bd0fe9 0x1da247cc4c30e75 0x100c32286f90c56) (w 0x2004681462b848a 0x245e2c488989003 0x16c615b846f0b61 0x1f4206cc0d910dd)) (q (w 0xc743e8486f8eca 0x3bc56f431d91b2 0x24661e989e491b3 0x2aac20d83711499) (w 0x212c12e441b815a 0xede1db801884bb 0x1f0248dcd930bc5 0x39431749218dd6))) (q (q (w 0x10b46e34929860e 0x1d6c40086d70b9e 0xb346b98188885b 0x6145a9493182a2) (w 0x1a5a0c2c30f0a76 0x1bc3a2469783a2 0x20a41d687ea926b 0x24c41958152926f)) (q (w 0x2142ee8b4a8657 0x1ea3b4c76908a6 0x1e4098407b8452 0x78a498c0d50453) (w 0x158435741e38752 0x25944e445618ac6 0xef44dd89c88ac7 0x4d43af43bd8692)))) (q (q (q (w 0xd2c25f87f88d5f 0xd3401f8764927b 0x9ac1398902927f 0x9ce27b851484d7) (w 0xfa43ba84d50e65 0x25162a9841e9207 0x252611d85dd070d 0x331229ac5351005)) (q (w 0xd4a4a5c1531aca 0x20c096435386aa 0x255615a86ae92a3 0x114a4adcabb19fd) (w 0x354095495f8476 0x11cc276845292c3 0x304233845709db 0x259608e89e092c7))) (q (q (w 0x18ca1dbc3b718ed 0x4741a04633823a 0x75e34281d68683 0xea342c11d1141) (w 0x1c090403b829a 0x1f4432287be8243 0x22864da883c829b 0x249a4b6c3490961)) (q (w 0x1b5a4b8c647161a 0x16fc44d4973860e 0x31c41984530456 0x16fc14a489b857a) (w 0xc72209c2b70826 0x76a2dfc10301ea 0xb1c41e41db819a 0x2dc120827492eb)))))) (q (q (q (q (q (w 0x19e418482c10bd6 0x58434c800106da 0xbac02382ec8003 0x5860a0878c816f) (w 0xbaa120c2bd1005 0x229c33a8d8506a2 0x9d612280e7014a 0x71a1b6c64d1131)) (q (w 0x119c27a45eb855a 0x1a6625b80248c9b 0x1a1a44cc4770695 0x25e62818c8b125e) (w 0x323c21582490aed 0x323c1248e7692f7 0x11f421c87928493 0x5044bc824912f6))) (q (q (w 0x92601a870b026e 0x12d44bcc0570011 0xd2407c874510fe 0x23b41d3497b9212) (w 0x924484897b1d8a 0x1ecc07285bc8493 0x1dc33880c1025a 0x1e6400489651a7e)) (q (w 0x32ec1cd89ac874f 0xe9c00380cf082e 0x8cc1948369032e 0x20cc0a986510bba) (w 0x3b1c0ef80190cba 0x3b1464587ab11da 0x4743e081370a06 0x25ec1db41df8492)))) (q (q (q (w 0x9f41af80b91266 0xccc19e86cf12ca 0x9240ef8c8f1446 0x2e605c86ce83bf) (w 0xcce06e82499446 0x1e4c352847d1065 0x4743e083330872 0x2572199c1df0282)) (q (w 0x214c0e8839b8352 0x1f407287b30c8a 0x30c0c1812f0256 0x361462380c1018a) (w 0x178406e89a70f32 0x19fc3d686bf0bba 0xaf422880a508e6 0xccc7628c8b0f56))) (q (q (w 0x4743e0813703be 0x31646187b28187 0x9143228ae508a5 0x77e6f68e668307) (w 0x1e1476b80330185 0x9dc49940c38282 0x30c3fd41418502 0x320c50180088187)) (q (w 0x9de47682e30f6a 0x2f639380bd0ac5 0x1f8a140c1a10735 0x55c14087e10c2a) (w 0x1ab40fb81f902b6 0x294133801908ce 0x21c0a985170a32 0x5c410782330462))))) (q (q (q (q (w 0x24c0588a0d017a 0x7fc086806f024a 0x4743e088cb0cd2 0x4aa043c8ed0186) (w 0x21e4768087129a 0x21e04388ed0de5 0x145400c81830fa5 0x30446683f11392)) (q (w 0x394081804f194e 0x217c50180bd025e 0x1f0404380771baa 0x1e62043c0c3023a) (w 0x13b2092c7810266 0x115c24387931122 0x3040c1851508ce 0x1e74099801903ff))) (q (q (w 0x4bc06081250306 0x39407a8053020a 0x30c043811d0f82 0x116c07681fe84cf) (w 0x4743e085c503da 0x4b402b80c30256 0x43c092813304ce 0x121c46c40ed810e)) (q (w 0x114c156889103ff 0x4cc09280ed048a 0x7bc08e87c1021e 0x99c09580c1010e) (w 0xaf44b140ed8186 0x120424388eb0f56 0x7b428a86670a2e 0x4b402b80ed0256)))) (q (q (q (w 0x4743e080c304ce 0xaf40ff87aa821f 0x4941228453055a 0x7fe08e87c103de) (w 0xa062408d5f0141 0x135c199c5fd17d5 0x7fc14085150a32 0x30404380ed021e)) (q (w 0x4b402680c30256 0xaf432340ed84ce 0x2a2c2ee8832821f 0x1e5432c879283ff) (w 0x12dc37480dd07b2 0x22ba133c5150a32 0xe6e2bd8171197e 0xe6c4ad83db03fd))) (q (q (w 0x121424389c90f26 0x1e74099826708ce 0x30c0f7811d0f82 0x2f220ffc087024a) (w 0x1f8c133c5e90bce 0x30d403781f90e82 0x1cd41b4820f0012 0xe6e05286ad006a)) (q (w 0x18640d081a913f1 0xe9e052867505da 0xe9c3f18c3104cd 0xb740be80090016) (w 0xc1c08e88330736 0xd439a81ef0af6 0x2c0be83a684cf 0x243f081530017))))))) (q (q (q (q (q (q (w 0xcf419a833904ce 0x23ac2bd80e5060e 0x121c6af86fb07ca 0x7bc2338481090a) (w 0x253c22e4267991e 0x2fac26b83b70732 0x99c28a851909ca 0x1f0407681ff191e)) (q (w 0x3b604380c3023a 0x7fe3ca81330f59 0x182c2a384c30131 0x20cc2f4854284cf) (w 0x14543bd8467043a 0xcd625b84c10986 0xcf63bd821d1791 0x5f42d181750495))) (q (q (w 0xcf409981530f1e 0x16d42c985e90bce 0xaf419a85491002 0x1afc01a87630e6a) (w 0x99c08e87c1014a 0x92e00c851682fb 0x116c133817d07ca 0xc8c192830705c6)) (q (w 0x15ec193832903fe 0x3b40f7860b0186 0x2584004417d810e 0x18cc0f64267820e) (w 0x227c133805500ae 0x7b63da8107025a 0x5f2133c96112a1 0x5f606180ed03da)))) (q (q (q (w 0xb8e3d581330f25 0x146437b8ccb07ed 0xb8c2438515035a 0x30c07681ed010e) (w 0x32dc090417d82fa 0x1db41b2808300aa 0x5f45fb80f7064e 0x21e076808703de)) (q (w 0x3b66978c8f10f5 0xf6417186590131 0x49437480dd03fe 0x21c3d9807f01da) (w 0x30c28a84b70a32 0x116c02f809882fb 0x145c0ff89b90032 0xb8c03f812512b6))) (q (q (w 0x4743e080ed090e 0x30c04387b302fa 0x3040c1896280bf 0x494096812f01ca) (w 0x121c17182bd00fe 0x1ecc08e87c101da 0x496061817d010e 0x7b623389891065)) (q (w 0x4940f6820302e1 0xb8c02f884107b6 0x3b40be84871392 0x1fc061811d0f82) (w 0x5ea02fc0870f66 0x19a405e894703ba 0x230c6db822f00fa 0x1ecc03f805f11da))))) (q (q (q (q (w 0x17e08e80c3010e 0x397426685a70701 0x19a41178171090e 0x30e2b18514810f) (w 0x178a04cc0990f59 0x370c0a5412598be 0x5f620b88f082f7 0x1192117c4231085)) (q (w 0x1e12193c46310ba 0x17c47687e5027e 0xcf622a812a866b 0x23cc3c181330f35) (w 0xa4c17287808733 0x7cc09f82b51b66 0x4fc3f641f38fca 0x7cc0fc860302ea))) (q (q (w 0xd436987c11236 0x7ce05286bf0d5a 0x1ae26b806b0a29 0xf640ff854705c5) (w 0x12dc26886b51286 0x220ffc5150a32 0xcd40ff89c90776 0x35c035819d1212)) (q (w 0x35c035831d0256 0x232c02f819d0256 0xcd4465419d866a 0xb8e19a800883ff) (w 0x217c479439b9212 0x217c3c143bb8736 0xeec3cd80090266 0x4ce484833500be)))) (q (q (q (w 0x135c33388eb0df5 0x67420581ff0266 0x67642f83828267 0xe6a0ffc3a90115) (w 0x4ce099805f033a 0x3ea0cec31d0c89 0xf21cdc43900be 0x236045808d0326)) (q (w 0x64e02f839b0705 0x272428a83330031 0xe6e02f83990667 0x1f421ddc05f0731) (w 0xa02205c781027e 0x24033c0f500ce 0xcd42748c8f0a36 0xb8a140c3bb19fe))) (q (q (w 0x13a41cd42e3991e 0x3d4637804d0ede 0x4cc1dd828105c6 0xcf422f42818326) (w 0x1fcc32c87f485c7 0x1eb219ec7d10f36 0xcf409a87ab0a8e 0x145c25b8d5f063a)) (q (w 0x92c243805f12b6 0x33c207424b8a32 0x272419a89430012 0x64c099824b07e2) (w 0xe0428a424b8502 0xfc44e483f30b4e 0x1eb412187a6867b 0x90e3f281350062)))))) (q (q (q (q (q (w 0xe6e15a821b1169 0x53420685a31485 0x90c1cd87d10c96 0x250c1f987c10266) (w 0x1c2a28dd5063a 0xfc44e4872700be 0xa04125833d0f66 0x18c04641338326)) (q (w 0xcd428c84851392 0xa04125813300ee 0x8343d940638326 0x114c18382fa8267) (w 0x35c3e080c1116a 0x1f0415a80630256 0x1543f2812b01ae 0x40c501812d0756))) (q (q (w 0x18c03f87b300be 0xcd4379806280bf 0xccc67f405f80be 0x5362cb85cc80c7) (w 0x39a0c9c39f0119 0x1522106c4491222 0x16cc0a5850703aa 0x22045e7869f0a4e)) (q (w 0x18a429341d58bce 0x12740ea83eb05b2 0x1cd43a882bb0562 0x127c01a867f11ca) (w 0xdc43dd41d588de 0x114a121c4830176 0x1a7c3a585ef04da 0x45c6e080e28497)))) (q (q (q (w 0x19fc1258395072e 0x3c008850881c7 0x11c024877e822f 0x6de0db87b2808f) (w 0x61c41d855f09b1 0xa06187888a8497 0xd2a17dcba71039 0xc2c35e43338d32)) (q (w 0xcf627087a2866b 0x229c37e84130865 0x10444344395909a 0x17ec3488736872f) (w 0x13d437f8501071e 0xd2a1c7c22b0696 0x2143fc439b925e 0xeee3e080c7073f))) (q (q (w 0x3a619d80e906cd 0xbea19dc30711fd 0x1bf437086fd072a 0xe561f584f485f7) (w 0x22ac01a86d30309 0xc3c2164185893e 0x1036414882307e3 0x1f220eac55303a9)) (q (w 0x103e3bf81c70896 0x1efc3de83f10f91 0x104e28285328823 0x4a0b2c1651005) (w 0xa0c29240138d26 0x105e10d81f88507 0x200c3e0880f1009 0x1a8a211c7e50fa6))))) (q (q (q (q (w 0x88c009442d8cca 0x16d2224c30b0612 0x11241ac444b9152 0x15bc28e83868893) (w 0x69c32d858f0bba 0x116e2e5880488a3 0x134426989b90f75 0xcbc5208bb488bf)) (q (w 0xab44b8432f89aa 0x1ea4368882d02aa 0x1122242c0d9135e 0x91407582b701e2) (w 0x229c01a86d30f8e 0x163c2b7444981ce 0xb1c20f41a7834e 0x16e40ec85c8883f))) (q (q (w 0xb04162834f07f6 0x35242dc42c18aa6 0xf142c58526893b 0x250c3338a868983) (w 0xcf2268c4eb0cd2 0x1d343ac433d89aa 0x119c01244d98cd6 0x13962338646804b)) (q (w 0xdae1b583cb0dc9 0xd76159822306b9 0x13a60a68483030d 0xb4c0b384570551) (w 0x59e0c387751072 0x1eea125c5f70495 0xdbe1b783710912 0x20e210bc2d3042d)))) (q (q (q (w 0x17dc39c437193ea 0x187a22bc34907a6 0x18e415683070e2e 0x61441b44898eca) (w 0x14060bb8830830b 0xff454d83d50c75 0xf562e185c70bba 0x133628a84cd13b1)) (q (w 0x141e3ff82ef0f39 0x90e1a485d50485 0x200a284c5ff0ff1 0x22ac283451b88ea) (w 0xfda283c8e5121a 0xa7a293c5170cce 0xebc259429f89c2 0x123a14fc4e1053e))) (q (q (w 0xe521b5c3e706d6 0x7543fb439588f6 0xc445c741d580be 0xdb41bd81a28623) (w 0x22f42ab8247047e 0x1f6c0ae88d30532 0x26dc45387dd0f7a 0x1cd41b5436d81ce)) (q (w 0x146c4a2436b806a 0xebe3fe88030482 0x78e26981e313b1 0x43e3ed810f0fc1) (w 0x11ee3fc85071009 0x52c33280491395 0x12dc247404998c6 0x4ac2cd83648967)))))))) (q (q (q (q (q (q (q (w 0x237c71e80e5060e 0xcec0954507848a 0xa6415680c106ca 0x25922a1c245188e) (w 0x151632b88390166 0x83c096892906cd 0x1ab422385e300de 0x1eca223c1ab014a)) (q (w 0x1f4c2a185a51b26 0x152608e80a50d7e 0x9a2afc15d0a85 0x354097844508ce) (w 0x12ca2b1c00910fe 0x12ce42f89a90ca6 0x26ba2b1c9090ac5 0x24067812b0162))) (q (q (w 0x5440e2456f8d62 0x25042a141c5845e 0x29435f811d0fae 0x164e40d81648b1f) (w 0x21ea2a4c5a30a91 0x141c2cdc7b31aa2 0x29433a86bf0fa6 0x4ba2d3c5490ffe)) (q (w 0xc1c06083670406 0xf0407286450306 0x169c3e985a91aa2 0x5a101c54911c6) (w 0x154c25d84b9072a 0x1ff43fc88030a3e 0x46400bc0e7136e 0x1ee225cc7ff087e)))) (q (q (q (w 0x12e425dc7d3048a 0x152407387470406 0x200c4d180608407 0x11c21240618ffa) (w 0xd2c1e1818307d6 0x119c24180c109ea 0x17741fe8739135e 0x57c2e185c710c2)) (q (w 0x141c2a1851f0f66 0x1afc3e987fd048a 0x39c3a380a50cea 0x80e2a487ff0406) (w 0x31ec471833b0781 0x257219dcd5111c2 0x12940d385e5035e 0x1774203833b100a))) (q (q (w 0x1ee43d985c30b8e 0x150c28f815902be 0x1f4c3fe82450a0e 0x1d1c05286750d7e) (w 0x1fdc24f872b01ce 0x15243ff820302b3 0x141c40941af8ff6 0x29433a86bf0407)) (q (w 0x1afc10187fe8677 0x15243e980a50cea 0xdac33141af835e 0xdae1ca849508ee) (w 0x22046e188990d3d 0x149438d868f06d6 0x16943d9815d0a6e 0x1ff440183950aa6))))) (q (q (q (q (w 0xd439a8569035e 0xdae3fd80e7136e 0x24cc18f835f0ca1 0x24242be896503fa) (w 0x7f608e84e30692 0x220c71282cb199d 0x215a165c545182e 0xd2c0638e7101f2)) (q (w 0x12cc2b187f719d2 0x20fc0778e66863f 0xb9c23386530f3a 0xc7c3fc85090992) (w 0x8ac45187d3100a 0x1fec0d7836b0596 0x12dc26740ef8b46 0xd24294843d138e))) (q (q (w 0x31c071431f89c6 0x1e7412084c71066 0x14d423783e70492 0x59425b86271006) (w 0xc7c3fb822b1146 0x38e08e822b1146 0x259407180e90321 0x6bc07781c111c6)) (q (w 0x1e7475f893c81c7 0x90600c81918492 0x1fdc0b284b70321 0x59611588a30482) (w 0xb2c29e80e919e5 0x592074c54507a6 0x6bc07780e901c6 0xe601c8cbc81c7)))) (q (q (q (w 0x1e72071c0e30ff5 0x5964028e710f2e 0x217c47b8eb91109 0x1d1443f806f0012) (w 0x1f4c4028e9502ca 0xd43b180a50d5a 0x21fc07c880a82cb 0x1ffa120c11d0323)) (q (w 0x3bc07188e302ca 0xd7e21c8652863f 0x20143fc847b0992 0x1fdc1b5c49f0fa6) (w 0xe5611588a30b26 0x11b423483e70621 0x13242ce81a50fee 0x1fe440d836b0dce))) (q (q (w 0xd43b187d3100a 0x6bc18f83950c16 0x38e3fd80e301de 0x1f4a077c4e10491) (w 0x38c3e041a588f6 0x14842e340e3823a 0x195c7198838835f 0xc7e3ef881e8623)) (q (w 0x1eaa1b5c91f0889 0xbbc3c4406980d2 0x133a1cac7950ef6 0x11143ce8ec90996) (w 0x13541ff85148787 0x288c27580b887ff 0x14542fe83808173 0xaf432384670a32)))))) (q (q (q (q (q (w 0xb8c28a438187fe 0x256c0c184f70182 0x60e1ff87e1121e 0x30467288970c1d) (w 0x1f6c6c280bd12b6 0x1afc0c182bd0702 0xeba05cc0b9014a 0x226a0c1c0350ea2)) (q (w 0x60c3fb42e388ea 0x200a05cc0b90703 0x272443885dd1066 0x7f400c851508ce) (w 0x154c35340b98172 0x38c05c838083fb 0x141c6d785428173 0x109605286750d7e))) (q (q (w 0x17f445b443d8fa6 0x256a234c95b065e 0x234a139c46904e6 0x10943ed87e10aa6) (w 0x109607389b7023a 0x9cc234c3af0fed 0x2fe2139c0350ea2 0x47429484d509c6)) (q (w 0x7b4401446d87d2 0x145428b89c907b6 0x7b6139846d0032 0x43a139c4470ffd) (w 0x7b4234446d9896 0x38c05c80350ea2 0x27e04f818c8173 0xffc29386010299)))) (q (q (q (w 0x6320a6cbbf09aa 0x121c05e851507b2 0x1694117418d9b1a 0x149c2cb83d1132e) (w 0x15e4164858e83db 0x7b425b85a50f66 0x2ec40c687f7029a 0x6340a6809f1cbe)) (q (w 0x53612283d4813f 0x14540f6c4670775 0xe8c5dc422f823a 0x8bc27388b70b3e) (w 0x177421e87b311c2 0x1fdc3e982450792 0x2ec40c680e9065e 0x38c05c809f813e))) (q (q (w 0x155426b85308173 0x10a467f418d877a 0x259c1fe89bb1392 0x1ecc0ae8da31062) (w 0x1f4c12285430b4a 0x1d1c05286bf023a 0x11846d1422f81ce 0x1ecc3e982450a86)) (q (w 0x47411787f70b4a 0xe02117c0a50d7e 0x246a117c22f031a 0xdec75c82830352) (w 0x26dc2a98927120e 0x1afc0ae84fd01ce 0x8ba141c803014a 0x19fa117c0e30172))))) (q (q (q (q (w 0x154c15e85b91992 0x2072164c0350e6a 0xef63f0883d09e2 0x13c0c988b90b09) (w 0x280c03b805b08aa 0x1f820c9c0030186 0xf262a18297057a 0x368c3ed849b1061)) (q (w 0x15ec18383c902ba 0x163c54780c10326 0x16943d9856f038a 0x14ac05286bf023a) (w 0x24744b488308327 0x1f4a0e2c7db105e 0x16943d983c98abe 0x64c3fb81c507ab))) (q (q (w 0x39c3a380a50d7e 0x54c00580088327 0x5f419c806701ca 0x1a14183810f0142) (w 0x119c24083dd086e 0x27cc3d9857b0a4e 0x169406185150a2e 0x1d4423481930032)) (q (w 0x2e411780e3006a 0x5f60ae82728017 0x138c48484250b35 0x1d44234811d0a52) (w 0x1dac40c4193806a 0x5643ee8835106e 0xfdc28c41598fee 0x165423381ad835a)))) (q (q (q (w 0x329c04c83bd057a 0x8ac383808701da 0xd43b180a50cea 0x1d1c21287b302b2) (w 0x2282043c19301ce 0x5c4107849d0592 0xf9401a873501da 0x64c04380190a2e)) (q (w 0x3b40be87b281db 0x6428a8467021e 0x11a43fe8193010e 0x38c00580350ea2) (w 0x150c3e9400b8172 0x29435f83d4810f 0xab4063829681db 0x1fdc3d988b102ba))) (q (q (w 0x6342e085a513e6 0x2efc05286bf01da 0xf6428a410f8ffa 0x6a0acc4871b1a) (w 0x1ddc1f081530462 0x2b3c2b2894309f2 0x396472e8ecf194e 0x121c00c85148037)) (q (w 0x1cc15c89f8831b 0xa5c14c81a10352 0x3ae4063891b0c06 0x1f4c0c687f70f0a) (w 0x16943d9815d0036 0x29435f811d01da 0x1aa039c7fd021e 0x21cc217406b823a))))))) (q (q (q (q (q (q (w 0x3b628a85170916 0x276426983a11c31 0x3b65df815901da 0x10c40958df10259) (w 0xe1c142861b0a2a 0x16a447189650d76 0x3b4294811d09c6 0x11e2076c07300d6)) (q (w 0x692087c12d156e 0x1f4c0be87b305b6 0x1ff40768073093e 0x38c05c800b01db) (w 0x2e641284ec8017 0x1fdc625889b0fc1 0x5be0b787b282fb 0x722041c1ef0105))) (q (q (w 0x6fc3d9419383de 0x1f603e87b2837f 0x1eca0e2c2090f65 0x7bc11a41c9844e) (w 0x5e60f781788413 0x1eca113c1ef13e5 0x18dc3d9422f93ee 0x8d60f78b148463)) (q (w 0x1eca142cb370f65 0x2a543d9416982d2 0xaf664087b28573 0x1eca164cc990f65) (w 0x34a43d942db9a82 0xef66a187b28673 0x1e2a1eac1ef197d 0xa6c3d943d983de)))) (q (q (q (w 0xf860f78aac8537 0x19521ffc1ef0ef1 0x1a543d9442583de 0x10be3b087b28853) (w 0x1eca00fc1ef003d 0x36dc3d94205840a 0x10de0f789588863 0x1eca132c1ef04c9)) (q (w 0x7bc77f443d9ba2 0x1760f7805c88ab 0x17e2234c1ef0db5 0x7bc446447783de) (w 0x4260f7810888f3 0x2122168c2d10f65 0x7bc345447b83de 0x126e69787b28903))) (q (q (w 0x1eca24ec1ef0af5 0x7bc2bc44a58bda 0x9e60f782788967 0x1eca105c20b0f65) (w 0x8b43d944b98ad6 0x1fe03f87b2845b 0x1eca263c7530f65 0x1ec3d9418b8316)) (q (w 0x13260f787b680f7 0x99a1f1c3e30f65 0x21843d941ef83de 0x85e10b87b284cf) (w 0x1eca0b3c1670f65 0xdc43d94485890a 0x36606c87b286e3 0x1eca265cd510f65))))) (q (q (q (q (w 0x17c3fb424f849e 0x139e0b0882089a7 0x134a276c0ef03c9 0x13de07181838306) (w 0x3be09b80ef0f49 0x29435f80870595 0x1e92043c4f702ba 0x21c4108033026e)) (q (w 0xce27b80e3028e 0x21e12782f302a5 0x58405286bf0791 0xcc0a387fb0596) (w 0x3b5a019c4f701c6 0x3b3c3fd82f31cce 0x1e720b0c4f701c6 0x3ae409d8603126a))) (q (q (w 0x38c0a387fb0f0a 0x38c0b084e702c2 0x58620187688277 0x20c438d8ea10c55) (w 0x3a740ae815b0a42 0x1afc2c787d30a86 0xb2e0738747014a 0x201417381df0f39)) (q (w 0xb9c3d241df8ff2 0xb2c0ef87d285cf 0x10aa0efcecf0ad2 0x1c2c40d82cb923e) (w 0x1fec0ef8653006a 0x13dc019813b028e 0xce07184d300be 0x11b406e851f0299)))) (q (q (q (w 0x39c3a3805f01de 0x31415e82dc81df 0x704276811d00fa 0x1ffc16f81cb01de) (w 0x38c26580330ff6 0x27c414282dc81df 0x474144807d018a 0x3bc47181648277)) (q (w 0x3be01987fb0ffe 0x93c1a382df02a5 0x774014807a83bf 0x3e409789470012) (w 0x1f421880c50202 0x3b12080c4cb087a 0x77c08088e30482 0x38c3fd805f01de))) (q (q (w 0xa140a940ef8066 0x10c403e80c5066e 0x924762410185be 0x40432982d9096e) (w 0x38c3fd84d31006 0x1fec16f80870066 0x75440b408781c6 0x4ec4028653097a)) (q (w 0x134c07787fb1006 0x4060718033010e 0x30340868b031329 0x1f4062812f0152) (w 0x31602f811d087a 0x20143298ed90229 0x1fec3ff8101018a 0x3bc01a87630e6a)))))) (q (q (q (q (q (w 0x21e04380e30066 0x19d435f850702f9 0xfe404340c5814a 0x21e2d180338066) (w 0x142077c8130065 0x142080c6d90222 0x44618a84510476 0x4ee34e83151a05)) (q (w 0x25e20efc4710dd5 0x906629874510fe 0x21c3ff805f0189 0x3222062c0e301de) (w 0xa7a120c7d90482 0xe4004424981f2 0x217c76381530466 0x127c39581ab0492))) (q (q (w 0x1ffc471824109da 0x21c0e080e301de 0x7844424039818a 0x243c14880b883c3) (w 0xc1c156862f00a2 0x8cc673865106d2 0x39c37e8ec702a6 0x1f4c36781e5088e)) (q (w 0x134c02f81c10072 0x38c07780870ffe 0x17c0c84039818a 0x47404380e311c6) (w 0x238c01c81648173 0x1a720b2c0870ffe 0x209c41481118222 0x31429787d302ca)))) (q (q (q (w 0xd43b187350066 0x1ffc01c849f0e56 0x1d9a019c0ef010e 0x504328416580be) (w 0x394317830706ca 0x1220c8c11d02ca 0x3ac4402827f0426 0x24c079812d00de)) (q (w 0x31c27f83fd0322 0x29433a86ad018a 0x127c39580e70dfa 0x111c0ab815b0356) (w 0x1ffc01c84d30fa6 0x1fec07780e3010e 0x21c0d2849e8093 0xce01980390092))) (q (q (w 0xc1c1b28dbf1329 0x4740b280e50c5e 0x1f4c47187fb1d8a 0x21c01987ff0172) (w 0x1f4a01cc0e301de 0x1afc3ff80e90a0e 0x21c01980a50cea 0x3b64165404981de)) (q (w 0x1243fd84150ca6 0xd4385805f1bda 0x12601c80e30066 0x1f4c28380e90349) (w 0x1afc33a80390092 0x1ffc01980a5093e 0x4743e080ef010e 0x2e0c1800a8067))))) (q (q (w 0x27c03940398b46 0xe601c85a30066 0x54a024c8130015 0x3b1c4a186810076) (w 0x19b43a0403b817a 0x149c13980e507b6 0x2ed440987d5113e 0xe4005832f09aa)) (w 0x39c7d30066 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,38091735721478972322813673483535752210114934816774),(5,1117019164378611767),(9,6287799533827022899667315317899304),(10,103375185313602399407587400),(11,5030607100014385942138107818852384),(12,121510666362994),(13,623997043918618372897556799602),(15,126455045496879),(16,19647221496230696597069850),(18,76472675635365371458289696),(19,118761685377159),(21,12550856818),(22,1139534413333717165),(23,9187577556224219463794),(24,837755296960430113),(25,15033966778),(26,413),(27,138555109056627),(28,129205569798199),(29,626472621581208228513042366609),(31,136352328237113),(35,58830448975883),(36,1116998822942662702),(40,481918149437308975),(45,13624287371),(46,70730241085224981237751855),(47,1761313),(48,111834936590385507417808946),(49,1013429777355866269),(50,47832514355250),(51,8302012232499696214155),(52,113648177331465971424747548),(53,123709756547229),(57,9335169514414097776695),(61,6383339152709354840110),(62,9731956782),(63,14429937710),(64,9597673518),(65,648596970684858415),(66,517963990832963606),(70,7674746334312771190918),(76,1135043456009134108),(77,9298140883638609731611),(78,1581110),(79,76473745605125624963743799),(80,990908476791406732),(81,8117522258919379148940),(82,432),(90,6936809416135599331503817682403334),(91,1414163272303001611),(93,75264155635162102235725938),(94,139103322169489),(97,123709823836305),(104,1035948325248360595),(108,7932937721840172687406),(110,139103052914721),(111,869298085866913814),(112,105563586043937),(115,420),(116,9335174026260062355570),(117,544971292731113504),(118,76171514150221967670067255),(120,544971292731105312),(125,123158188490785),(126,10537361542),(128,3947868971642803986461),(132,1053962721878499375),(133,8080637777418975797363),(135,8043744292572977397902),(136,63145794622824019616750659166414528559),(138,114861530536291476567720016),(139,517972787932028935),(140,136345952157728),(141,9150593984534682542172),(142,1581239),(144,846775696529506443),(145,842266599142613106),(146,69521499588894111385903146),(147,1139532214645448737),(153,792727004046802990),(157,517290349550174368700421399891270032646191),(158,8486511185786510819361),(160,115461137539186),(163,1925166),(164,18943669410322057190275958781503733807),(165,222104838832168),(166,7505118021741274460479367745593399),(172,1121520016702963827),(176,75259875432023017860251670),(177,1842038771873669164),(178,100065894088737),(179,5132066192175863080629072191963182),(180,765704855117422638),(183,100616522227758),(184,9298276011972557668508),(186,8486322008206566809616),(187,562985691509047338),(188,1035920284480225327),(189,37782510950181812616658984),(190,9150548933142494265399),(192,1612345298024603689),(194,5111746610819134821233990375424032),(195,1139547609688113266),(196,1121499123901980838),(197,139101174456366),(198,1121520016904872050),(201,1053936882281431087),(202,103372345069028722682322966),(204,562985691509030944),(205,15637487750),(206,623979815102064580937245974554),(209,32340684347767820887670790),(210,15385719593237355118748),(211,13356005718149585920045),(214,123709555277968),(215,111838699127129623132520498),(216,17531343052985563827470346),(217,32038452888361113923944458),(219,102815948431406),(222,10469515297),(223,102815813951534),(224,1139539361538678898),(226,11476787246),(227,35737886392352),(228,106114751766574),(231,83016886444082),(233,60486364449180741304786930597185806368),(234,4612231010613658574881),(235,8080520683831348519046),(237,1035946124077326450),(239,76171477202630145139728439),(240,747774120930092675553298874415),(241,4564089396515685431133068344803466),(242,123155772473377),(243,936852637952909448),(246,981904027993137239),(247,968358591944802351),(248,6369444173129812637842476311650351),(249,569510453373624958374176481313),(254,544992185599582246),(255,8006823787223089004684),(256,1441187618913452079),(257,777520044945503966408684822583),(258,842274297670164526),(259,9150620941804909223968),(260,797231703320035375),(261,842267148361449518),(262,2454453844411180794473893188698150),(264,960732746783178471124440047654),(267,9187316318854703898670),(268,1053928081825734689),(272,11806461178465904492561),(275,106115019964463),(276,84672462856327),(277,428),(278,98967925956654),(279,1859630),(280,6899902023371278147630),(282,76473192009122788559372335),(283,981870486714064929),(284,8634112159971199967296),(289,9187519003931036016754),(293,9335174024612539981938),(295,136902151053358),(296,100617462112370),(297,6979977264),(299,13872496542763082063959),(300,8744810645413869043827),(301,102816350888050),(302,9335043395481851289746),(303,124258908258418),(304,819754100241612915),(305,837768498751094899),(306,70729060223369592003510319),(307,14429511726),(308,436899195996561437),(309,517963990765641781),(313,1053948419636584486),(314,34759015656392788417978390),(315,1008924526581522528),(316,76473192036149335736811567),(318,1139527816330846322),(320,562985691509088288),(321,337598326982204881141228834382020046413871),(333,465521978879489530048764035118),(336,1121499123834839191),(337,1008911882129981473),(348,9799065646),(350,833259400894464046),(351,1441187618846318624),(352,911161350079037439857595490361),(353,118209782194321),(356,968374537145081902),(359,1139547609620979900),(360,986391135013363758),(362,136902151200949),(365,828762946549137454),(369,66528171712567),(371,69518990575004807355654203),(375,940939013525403961419945697309),(381,69955653855569445169670854628402978838),(392,76473745587089785239273586),(398,1135012671697158205),(399,846827157241174755388594774071),(403,8043748798918967836787),(405,1121499123834781831),(406,8701708382998519486278937485172758),(407,1139539363686473843),(408,869298094726135922),(409,76469022639588679740751904),(410,411078048215947592297046454630857218318378),(412,9187577528183787012142),(413,8523265020010995081271),(414,1139532216457232412),(415,9335174026808475754610),(416,76473745587108477003858034),(417,138548934615101),(418,1558296054712647706),(420,120410953375858),(421,53332488683552),(425,6369444173129997105282663248683041),(427,309521583812227440488145616936),(428,11806461178467179749408),(429,1441187618913386528),(430,1441187618577784864),(431,123159732002897),(432,842273747645841542),(437,9298167937124358955040),(438,4746653355894327899014987094810646),(439,9187519000632232583282),(440,9335174024062179360814),(447,12027750053606685204486),(448,136354878636087),(449,123158188392481),(451,134155586650226),(452,134155586912370),(453,846779544618819726),(455,34760380886610823061626912),(458,63145348291008882482235112238170464272),(459,1121520566727778418),(460,105563586428961),(461,76170591758937147069628448),(462,1049465171511795922),(463,981847946591658006),(464,1135044009322422387),(466,842271545871089778),(467,18136064257743956060880902),(469,105562780344367),(470,16980123835),(471,1693489814768902199),(472,37782879758955350617096239),(474,32946549336235423377457162),(475,995415378645115026),(477,981884782043136087),(478,10067517486),(479,121510666264714),(480,70730241085215083955568755),(481,12987642871347533324320),(482,1630361895557537869),(483,6368825186185023938097789209231366),(487,911160140673584439623822999596),(488,1058460825155879027),(489,139104933027954),(490,99517681762351),(491,120409141239978),(492,569508639911113083534466506799),(495,1585320401323032608),(496,1053936882281472047),(497,10067435566),(500,1139539363686424690),(503,14429913271),(504,37783359595004037756837920),(506,129205234262155),(508,15705358383),(509,1657391190574424112),(511,8486331036855090683951),(512,517967839459205205),(514,129205167079563),(516,1053947875585507377),(517,864793392700669985),(518,5111746643762880135263422631075872),(519,41210814428603631377170854271051448352),(520,4746559272451342255168236735086624),(521,2535598340524258131917133159260212),(523,1360122824748220430),(524,120410684416114),(525,9187514496482782371991),(526,963886882650996851),(527,1693419987324829761),(528,1072111691360831840131811246127),(529,96723363845181756778397728),(530,126456119320623),(532,10335903790),(534,164378196393990),(535,6936818045460759494702),(537,1540279456911474710),(538,12765664862997775466522),(539,8633918497493259206703),(540,14429692049),(541,562985690770702365),(542,10335952942),(544,3984857043629607682096),(546,1134992874514612256),(548,569507428660697427955360948256),(549,1445724207648047164),(551,123154966519841),(553,30790016974870),(554,1035937326977835055),(555,9335174024062784168050),(556,463901001343385614),(557,1134942844185075744),(559,8523409193480704680050),(560,66526292402226),(564,8486326530504804917295),(565,1824024375511933004),(569,66528238829624),(571,76473192009125537338515503),(572,8633923006042299793455),(573,648554084496171040),(575,74961887327287293757808687),(576,648554084227735584),(577,136903762043084),(578,487322569157760360045658084251689139626030),(580,626472922594736600165158084640),(583,53332488618016),(584,9298122869238288482336),(586,37481165033586331006730272),(587,4612231017761222754369),(589,10537230382),(590,1116998823077609519),(591,416),(592,1017933924591100018),(593,134704335839346),(594,9335065914029139451950),(596,12349530247),(597,424),(598,80273946525742),(599,1053965472469172313),(601,963876433465311279),(604,968358592347521070),(605,916146359718113035517460111415),(608,13578434000146190319693),(611,842273195205484590),(612,1008885487811043375),(613,14697979950),(614,123709756735633),(615,1585403414786572320),(616,9335169517713907490961),(617,704545),(620,7626493056676983223108830841110568),(621,1135035763991093344),(622,9335110971468977643707),(623,127008090284167),(625,8338914727845095194738),(626,119305132630072),(628,9335174026811630346354),(631,32438948806682),(632,940939013525403965817992208413),(633,202317387923504),(634,53332220182560),(638,11437373171306787553299),(640,76170812597398444479758378),(642,309521281802277580903643775025),(643,777520043543200131634556231727),(644,12987489681336278122528),(645,63779392733266),(646,100062068219952),(647,292766414593589277),(649,1117015863359905820),(653,16643727447),(659,123709823746192),(661,15436898419),(662,8634112156672665083962),(665,309521281543829505788929802288),(669,11806479192865622130720),(671,66528238952536),(672,1441187618913378336),(675,563016481593065532),(677,32989308665882),(679,1139547610023633080),(686,13578425000093626638381),(688,626472924144758580237777051762),(691,13355929156955920621615),(694,91277847448039477437923375),(699,9664471121),(703,139103322112157),(705,1585320401323098144),(710,53801811172330366824841242),(712,74961887138067387179720743),(713,106394770402113077853741088),(718,1711506412570116156),(725,136902151209131),(727,4612122918173140279328),(728,4464548962834684764192),(729,202317388120112),(731,136905641074802),(732,202317119488048),(733,76170591641860049364967456),(735,1135012669616644157),(736,15101288605),(741,562985691509022752),(743,35738154827808),(744,842273746773524594),(745,1139540463198052466),(747,11807033199941621514272),(748,1032495794575179479080858001434),(749,101167351881842),(753,26391433527334),(757,101709188038688),(760,921139219441970303187357696050),(761,124259109585010),(762,1040433780785995891),(769,463901001410535438),(770,1139539363686260893),(771,76171514150199426809127027),(772,869297544567668850),(776,9335169523761758806131),(777,124259378307186),(779,6863013045421294633075),(780,32989308600346),(782,9335174024612942643314),(783,105563585749051),(789,37783175023969513712836634),(790,118210050842758),(791,481918149437284378),(792,1121520564580032626),(793,7121285479051029528691),(796,35738154819616),(801,56826413437437135541125235),(802,517946946456313882),(803,66527366414392),(804,127005874454574),(806,119303521828896),(807,1139547610358931637),(808,136352395395252),(809,15033565265),(811,1139547610090455154),(814,1139531664957284466),(815,68725987016733),(816,213308745809960),(819,15101296841),(820,123709487816849),(821,224853617901608),(823,37783396492986990186659862),(825,139104060383445),(826,3547451),(827,1049465171444301974),(828,216057524879400),(829,3186959),(830,81073590392406022),(831,66527433523256),(832,136354543091917),(833,128655343083563),(834,9298276011972557701276),(835,85768417280088),(836,1117019163707097185),(838,220455571390504),(839,3187043),(840,3187015),(843,32038784983802034270830602),(845,292764765259038737),(847,222656742391880),(848,542278793642921171429886263318),(852,76473708729631534216478835),(853,1693419988130127928),(854,3547439),(855,1441187618846343197),(856,119861196939379),(857,35737886261265),(859,103366643605651),(860,8670811987839701573747),(862,6125540257300004097690147737665578),(863,3547447),(864,986407080079573106),(865,1072111387911702669827462397966),(866,986406527370879090),(867,986406526230118514),(868,1017931725567844466),(869,4612231004564666982459),(872,7785363769252576936051),(874,1062978718233084019),(875,35738154893344),(876,481917599077490714),(878,3547457),(879,864791742829297680),(880,846816881224440323224990384150),(881,11806479192865622130736),(884,1013431426623348850),(888,1139547609687883890),(890,5756032738067560767504),(892,517964540790104090),(895,3514711),(896,3383643),(897,869297544567799922),(898,846818694760743697758361690167),(899,3514715),(900,1139513522344231051),(903,1139513521673158810),(905,864791189852258327),(906,123709823811729),(908,1139534962821079154),(911,139103322177693),(912,12550643862),(913,3481959),(915,139103322177681),(916,108211921663782136115421222),(917,3416427),(918,3481963),(919,11142297321521979711530),(921,76473745587107379573063794),(924,9187577553474769576146),(925,12765664863547799822362),(926,792349332072929274772731658272),(927,35737886384145),(928,2213875031462885253146),(929,213856219643910),(930,14698127502),(931,3449203),(935,9335174026812032729202),(938,1585320400987488288),(939,8338910223695174844530),(940,931043344219167655751412285492),(941,68727262240828),(942,76171514150199426742018163),(943,11806208973589243494429),(946,35737886384160),(951,8117508731076321869964),(952,118209782366265),(953,1116994966531817529),(954,9335174018562608398450),(958,16980074653),(959,58830449360938),(968,139103322202299),(971,14020088505352482938909),(975,53330676473903),(980,69521278376613707965841523),(983,950359589014364275),(984,544971292194111505),(986,14429937811),(988,111834272426527470155358258),(994,118761685409906),(997,931005871429933259521228963936),(998,76171514150219770190430323),(1002,8634089657373205602418),(1016,9150449853955188408377),(1027,1139531116342124698),(1030,1053959968669909081),(1033,1892398),(1037,138553095626845),(1046,116010826260627),(1049,66528238829623),(1052,1139547610090717298),(1053,1139547610493419634),(1058,213862662881379),(1059,1117019166458323040),(1061,139102986346675),(1062,3449209),(1063,409863304178384925),(1064,1103481976277581939),(1066,35738154696721),(1067,66194370657973198062354454),(1068,562985691508899857),(1069,6899902032168378056819),(1071,14698029195),(1073,9298212941231439978587),(1074,1040432681274458250),(1075,1441187618644942880),(1077,824256598410469415),(1078,792356587177400500631468638240),(1079,7084387425724754419744),(1080,1139544861915750605),(1082,12282110087),(1083,1657384041869484079),(1084,1117015859333177401),(1086,37782879826509344557883406),(1087,14698127495),(1089,1139547610761625714),(1090,11142315338119512449038),(1091,8634062633022300176498),(1092,118209782169742),(1093,35738154885152),(1095,911200039874760742336459440175),(1097,1657391190573965353),(1098,13423141001),(1102,1135030261869674529),(1105,3514721),(1106,8634112177563386011744),(1107,3449143),(1109,3416379),(1110,136354474958935),(1112,9298028310144627409052),(1113,1053968764360294442),(1114,35738154893360),(1117,70730646652354481600380956),(1118,70730646787462470421659686),(1119,3481903),(1120,13577366647032892629039),(1122,3506368),(1123,869297544030929050),(1124,120406926311558),(1125,14698111110),(1127,13208413755560050876454),(1128,7504798598752878612132987496972337),(1129,7261682063565781206096727329161263),(1130,940910600448647946072283242556),(1131,3579046697202935562289),(1133,7261682063566002567025611843829807),(1134,990463861641951598581708652594),(1135,4243233054552609906714),(1137,15705268371),(1138,3416445),(1139,6490985159134950370192605347315744),(1140,134698295296056),(1141,8117522270465593417882),(1142,14429593735),(1143,1139516821147631770),(1145,85771571175457),(1146,120409073827982),(1147,9597706286),(1148,104576695600647841765367834),(1149,12550627462),(1150,134152364900435),(1152,1116998271174115361),(1153,5132066194593936125840253760372850),(1154,6125901788082387373775800200724527),(1157,7084387426824400338976),(1161,1035951066443161633),(1162,544992186270933048),(1163,563013182521401386),(1164,9335174024062582718578),(1165,1035927973074952234),(1167,15034138713),(1168,76171477202666979987226711),(1169,8486340029205837258813),(1170,9298212941231439749181),(1171,1612355193964904486),(1173,18438258805648117498970122),(1174,3481969),(1175,1135030266030686301),(1176,118207835938951),(1177,134154512908402),(1179,1008909129190473792),(1180,1053962723422060682),(1181,846779546565034131),(1182,981838050986557469),(1183,1116992767508471840),(1185,123709286916241),(1187,9298010295746184970396),(1188,124252666609715),(1189,9334894775044209459368),(1191,14429642890),(1193,1445688469694595098),(1194,1441187618846335005),(1195,120410617782426),(1198,1918659564040838266886),(1199,98410049232918),(1203,13651153631026661179442),(1205,2580783),(1206,990912328974418034),(1207,120960977617083),(1209,103908211359776),(1210,1135043453861240889),(1211,13208332681418425950255),(1215,963870386151342219),(1217,13577348630436500594705),(1222,11476877451),(1230,120409074057386),(1239,1035946125889290374),(1242,1657393389530382384),(1243,3449191),(1254,136904298930380),(1255,136352328261805),(1260,123709890977992),(1276,17833685210871661313736710),(1281,10335953035),(1289,120409141239986),(1290,7505387856700126030729720984199195),(1291,8670992152169519997106),(1292,1630371791766306890),(1294,1657384043413250121),(1320,1612355193965133894),(1338,1058466323049701515),(1348,106115422896285),(1349,1139544861982859464),(1351,1228939),(1353,1441187618577834016),(1357,1139544861848600780),(1359,120956816359563),(1360,12282183825),(1361,12282159242),(1386,14020088512500852416604),(1388,12282085511),(1389,4612176956971091918888),(1390,15200986377992186560592),(1392,1261591),(1393,221207),(1429,101167351947411),(1434,1058452027854921882),(1438,1666466566462398514),(1451,1139539913106481325),(1454,127005942538378),(1461,100615851221126),(1472,76473745636648624875774153),(1476,224854490382385),(1491,12618090910408166268950),(1494,12282183827),(1496,139104932864208),(1498,139103322202320),(1503,136904298946705),(1504,1121523315305357481),(1506,1139544861848338609),(1511,4612231018311045414952),(1525,123709890822301),(1526,120410617757883),(1527,102816485294234),(1529,981904030141407378),(1531,12550643854),(1534,1117027412326662344),(1541,103366643761299),(1542,117659959222411),(1543,12617998490),(1545,6899906535768877908119),(1549,98416425255046),(1567,138554371711148),(1571,11437499272096421175334),(1575,120410684416142),(1579,100615851229329),(1582,12282208401),(1583,8486511180284925698087),(1586,12349530259),(1591,10537255051),(1595,995415378779332754),(1597,1139544861848338604),(1599,12282282131),(1608,1013422628717961364),(1618,806229005225246854),(1619,1135030815786868892),(1629,53199082445646305766228104),(1637,1135028616763613340),(1638,1117016417008943248),(1641,15100256345),(1650,14295900304),(1651,136354475982937),(1652,14362091609),(1657,1121530463204679852),(1658,1044958273215070297),(1660,9298167934925336166493),(1665,1711436585058926652),(1674,119860794843274),(1680,101167351849095),(1681,12282208403),(1686,1135043460975263849),(1693,114358941212808),(1705,846818694760842776950768074774),(1714,842273747646120104),(1723,12618117945200271351830),(1724,136903225057464),(1730,11437499272096421175318),(1734,136904298914000),(1737,126456051392551),(1744,1117021357562339383),(1745,9150620988537844391975),(1752,792357796103220073476047437872),(1753,1441187618913452080),(1762,12617998493),(1765,6863017558368784269427),(1767,6125540256393235927987932551790632),(1770,10537279627),(1772,12953542813),(1777,123709554925713),(1783,123709555376273),(1792,65894353213230434428870807),(1794,1693419988130259000),(1800,11806479192865622130735),(1801,8634062632474423517318),(1805,136904298856605),(1807,1360122824748253222),(1808,61479310120983581885907971940762877992),(1822,11585037196439035723823),(1827,1139547610627350707),(1833,103916131229862),(1836,136904298438801),(1838,136904298954897),(1839,139104932864145),(1841,100615113023626),(1846,76169411027718040785748122),(1848,138548934877277),(1850,9187577550176570228920),(1854,119857236893723),(1864,113643491624268673533354039),(1866,15704498285),(1868,136343804387383),(1872,1824007880823758854),(1874,14698340497),(1878,9150639005135377129515),(1879,1139544861848379573),(1880,11142887295272188502030),(1881,11142887365091176865806),(1884,9664077871),(1885,106115422855313),(1890,85771571437601),(1895,136902151053457),(1898,16913350765),(1901,6494010598407284031622),(1907,8486470663287348846742),(1913,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc02485070ffd 0x1f4c01c80a50cea 0xc4c03889f8810f 0x1ffc3a08eb30db2) (w 0x39f475c879d0f0a 0x55c0ad80a50d5a 0xfa4302803b04e6 0x1cc04388130382)) (q (w 0x2c01980390fa6 0x1c601c87fe8077 0x217c037851103c5 0x89c0fb84cd0faa) (w 0x6ac0b88685041e 0x1ab42e0881300e2 0xe4005803b014a 0x1ce04387d30066))) (q (q (w 0x8ec2ee88fd0865 0x203423086ab018e 0x1bfc01a87510fee 0x3943a040b98456) (w 0x9cc24e876f060e 0x1f4c031866907ba 0x2e400c85170092 0x1cc04388351b42)) (q (w 0x1e5a062c0330072 0x156c3d38863179e 0x19fc41980c50ab2 0x2e400c851508ce) (w 0x20d440c88371b42 0xec01980350ec6 0x1cc04387d30072 0x15c424c84328173)))) (q (q (q (w 0x201474a80c70276 0x1d8c39a87f91006 0x1cac11586ff006a 0x1fdc23381ab093e) (w 0x1452062c6691bc6 0x7bc00c806300ce 0xc1c31780e50966 0x2e40d280c5093a)) (q (w 0x1f4c04380730092 0x14bc0198039093e 0x582005c03b0016 0x9141018819018e) (w 0x1fdc35f86750fa6 0x3a41978159014a 0xcc01c8e5f013e 0x12cc409403b8016))) (q (q (w 0x1260ac864501ca 0x12cc072874104e5 0xc5c02488130486 0x3b401c88370f4e) (w 0x2efc03587d30076 0x82201cc0330016 0xd9c107804983c2 0x186405283070d5a)) (q (w 0x12cc45880e505ae 0x204c12182270356 0x2efc03580390676 0xcc005803b01da) (w 0x19d428340398fa6 0x26a031c0a50d7e 0x79c31783e5022a 0xd9c1b48307128e))))) (q (q (q (q (w 0x1d8c3568885041e 0xd4052803d0e6a 0x634087806f00f2 0x3b3c25b8ccb00c6) (w 0x3b472e8e591026 0x1f4c019800b0076 0x12201ec0710072 0xd9c1b2820f05ae)) (q (w 0x12cc0728619060e 0x29435688130356 0x1c401e833b031a 0xec07687d30072) (w 0x2e04e800b0066 0x24fc0a340338fca 0x31c26940398516 0x91415b84530072))) (q (q (w 0xe640180330fa6 0x1ab40d0821303e9 0x5742a980a5041a 0x87c18484d88077) (w 0x3ac36b87510446 0x211c01ec2b7006a 0x17bc21380148093 0x1a3433c87490dda)) (q (w 0x156c100830b0612 0x5623789150ab2 0x3ea031c03b1041 0x24fc01940678e8a) (w 0x1fb2035c1470516 0x50c00587d10076 0xe40a3806b09a6 0x18c3ec40718ad2)))) (q (q (q (w 0x15a403584d300e2 0x24fa01cc1470072 0x50c00587f30516 0x51c01c87f3104e) (w 0x7543fa40398016 0x18e00587ed0fd6 0x1162035c52512ed 0x394174812900de)) (q (w 0x32c10a83a700e3 0xa5c45a82930182 0x92039c0a50d7e 0xa4a012c71f09d6) (w 0x1d447028c471292 0x147405286bf006a 0x26dc2a9815d0a6e 0x1fb401f808781ce))) (q (q (w 0x2204ec28b0137 0x11d43f382670f8a 0x11743f3409f88ce 0xff4060844d08ce) (w 0x177c4b382990a7e 0x1d1c05286bf048a 0x39c4db892706ee 0x3c404d87d08173)) (q (w 0x26e0a3828b0016 0x1f42062c7130fed 0x5f204ec00b013a 0x139439340e3848a) (w 0x38c14587d30506 0x17c2b4815d0526 0x29435f809b09a6 0xe40a3809d056e)))))) (q (q (q (q (q (w 0x18fc23388e881c7 0x1e94183871f09d6 0xadc07181350402 0x26c01a86d3013a) (w 0x2e204ec1470072 0x1fb43fa803b02ba 0x80201dc00b0fa2 0x1f4c038802105ca)) (q (w 0x57414982970182 0x29435f80350da6 0x51c2b4803b056e 0x8604d84d3013a) (w 0x843ed8e111061 0xd4369803b056e 0x27404d84d30ad2 0x250c3c94021828e))) (q (q (w 0xc1c112857f04fa 0x1d7c36b81c70f56 0xa0a01dc0350da6 0x161c339861109a2) (w 0x15fc27583e510ee 0x175c26989010e3e 0x15a414581470436 0x2c3f987e10072)) (q (w 0xd439a86d3105e 0x91429240398042 0x32c008829912ee 0x84427e868f0e86) (w 0x8040fc81a909a6 0x368c10d8e1f0b96 0xe441e830f028e 0x1b4c35686bf136e)))) (q (q (q (w 0xa2c01a80a501ce 0x2c3f987e10ad2 0xe72010c021105e 0xe63128623167a) (w 0x1c627484570031 0x180c39780430d2d 0x1b4c549409b8fb6 0x2e6019809d806a)) (q (w 0x51a071c0cb0e85 0x25c21640e98172 0x10c00681d1036a 0x1cbc6238293052e) (w 0x388204bc15d0c06 0xc2c623830902ae 0x80404b87db048a 0x68471040ed8436))) (q (q (w 0x25c10040ef85d6 0x38c33040978436 0x91427e81a10532 0x25c15982af0fa6) (w 0x574301872f0086 0x3ba071c21b0ad2 0x3b41a882b3055e 0x15a407187db048a)) (q (w 0x134c31380210c16 0x1ab401a86d30066 0x1d1c05286750d7e 0x38e074814701ce) (w 0x10c27e81450cf9 0x1cbc3e987fb06f6 0x1ab40ae89770c06 0x39c4db80a50d7e))))) (q (q (q (q (w 0x86c489804389a6 0xa2c3a7851d0066 0x51c07480e30042 0xd74157809a81df) (w 0x1f44437821b0c72 0x1ab401a86d30016 0x121c01c409b814a 0x311c14c82ad018a)) (q (w 0x1d0a01cc7ed02ba 0x180c27e8299001a 0x684710866102ba 0xacc15780b705d6) (w 0x134c10d80ed06a2 0xe8c5d8400d848a 0x21c44e689191076 0x8407780e307a6))) (q (q (w 0x38e04e87e4818b 0x113a076c00b0545 0xc3c32280e5087a 0x3b401981431052) (w 0x3a2077c0e9018a 0x1b4c00640f381da 0x19d435f86ad006a 0x43e0738747014a)) (q (w 0x1d0c38e8407035d 0x5740ad866b0cc2 0x114c14c82b3055e 0x2dc0d080e515c2) (w 0x43c18781770c8a 0x1d1c01980f3048a 0x29407386bf0cea 0x15a407484d301de)))) (q (q (q (w 0x1f32074c0210c16 0x121c6c685150742 0x32c05b874281df 0x3ce108829909fa) (w 0x26c122809d0071 0x3a42b4828b0016 0x39c3a380a50d7e 0x25a01cc021028e)) (q (w 0x2c3ed87d1056a 0x1afc35680350da6 0xad422940e9814a 0xc3c32280e515c2) (w 0x3a41228033021e 0x182c2b481470072 0x172c01940398042 0x51c04d80c5100a))) (q (q (w 0x2114021409b8ad2 0x57403983550422 0xc3c05286ad0ad2 0x51c3e988050066) (w 0x31401c809b09a6 0x4403540438ffa 0x6a4108867d0d1e 0x1cc1aa872f0c06)) (q (w 0x1ab4269815d09fa 0x39c4db80a50d7e 0x4e43ce40118ad2 0x4d43d240118022) (w 0x51c2e0801100d7 0x39641d581f280e7 0x10c14581470016 0x205a010c0210136))))))) (q (q (q (q (q (q (w 0x1cc010801105ce 0x51c3e98805061e 0x26c01c80c50066 0xc7444540118086) (w 0xe6237838e8043 0x4a008c5a30021 0x311c185830902fe 0x29435f86d7038e)) (q (w 0x39421e4013848a 0xef4700843c8087 0x1182039c05f11e6 0x7c4371409b848a) (w 0xc3c36e86bf0cea 0x32c0ad8298818b 0x43e10d85b281d3 0x53208aca1d02f5))) (q (q (w 0x20ba094c0e70e8e 0x46447341398892 0x147c09484b709c2 0x1b4c14587ff0272) (w 0x443e987e5006a 0x9c46c2413b8016 0x1d2c3fb85f10886 0xe4c233869f0e72)) (q (w 0x12dc247834b078a 0x4a41fe84270bba 0x29435f85c70b86 0x1d1c122849f0e56) (w 0x536305862701ce 0x147c009c2b50025 0xabc468414d829a 0x138419e873d0a1e)))) (q (q (q (w 0x1ffc0a688a50252 0x2c3f2813b0c16 0x1d1c12280350da6 0x1f4c313801101ce) (w 0x5c2d888028253 0x5e3ff87fb0232 0x119c3ce835f09e9 0x1ee43fc873904d2)) (q (w 0xff42ee80e70e8e 0x91428f85c70b86 0x1ffc3fe80e70e8e 0x4a43f280170ff6) (w 0x5e3e980110016 0x2c07280f90339 0x16bc2f281148233 0x170c40281a70b12))) (q (q (w 0x127c39587350a3e 0xd740738747048a 0x6143fe80350da6 0x4400b800b0fca) (w 0x19a00bc7fb0fa6 0x1ee2033c8e30572 0x91402f80e70e8e 0x2c00b80ed00ce)) (q (w 0x4419740178022 0xc644954067802e 0xabc10f81b0822b 0x12c08a890b0b9e) (w 0x19c3f189171432 0x14b43ee87d106ba 0xd4369800b0fb6 0x12e008849f0e56))))) (q (q (q (q (w 0x1e3208ac9550f4d 0x182094c83110b2 0x18612280e70e8e 0x2c3f282811009) (w 0x1ce2025c04b00ce 0x443ff4067890e 0x57c1c8837c8277 0xadc4678a510c8e)) (q (w 0x1a3434887490be2 0x1b4c1ae89b70cc2 0x39c3a3851f006a 0x5361858309048a) (w 0xd436983591005 0x53421f87b882c3 0x1d1c145813902c2 0x4e6122801101ce))) (q (q (w 0xff42ee80670f71 0x1d1c28f85c70b86 0x4c033c24501ce 0x1f94313813b0272) (w 0x4400b804b0fa6 0x10c31540138016 0x1fdc41888170252 0x5c03080ef00ce)) (q (w 0x2c02587e5030a 0x4e3e980110026 0x39c3a3832f0975 0x4c02f80170022) (w 0x361408c8ae0802f 0x1f9405286bf1d32 0x10e00580170fa6 0xabc3ff85331009)))) (q (q (q (w 0x4ac0608d8506aa 0x1afc021860b0232 0x5c3e987e5014a 0x1ee400580110026) (w 0x4c02f87d3048a 0x4e00880e70e8e 0x68c346824711b9 0x105c70f81d1022e)) (q (w 0x154c2ab8541055e 0x1f743e8886f02ba 0x2c3ed852d11a6 0x1ab401a86d30516) (w 0x39c3a389b7014a 0x159a00bc0130022 0x8e446d856d0b5a 0x10e14587ed0fde))) (q (q (w 0x1cac0098017013a 0x1ab407389b7093e 0x5e0058011014a 0x5742b6834f188d) (w 0x5a025c24500a2 0x10c3e840178c4e 0x26dc05286ad0016 0x4424f872b01ce)) (q (w 0x9b428540438026 0x387c22681a30b8e 0x25dc2ab80cb0192 0x234c3ee836d02ba) (w 0x1ab414587db0a5a 0x39c3a389b7014a 0x18602180130022 0x20ac00682b7012d)))))) (q (q (q (q (q (w 0x1afc35680350da6 0x39c3a380a50cea 0x189c02180130022 0x3600b84d300c2) (w 0x6ac46f8ae304e9 0x5c2698061001a 0x4a006c0430026 0x140200bc043013a)) (q (w 0x12e12281ab0096 0xc3c0ae80f309a5 0x20dc4158017018a 0x343e982450096) (w 0x1afc33a80130086 0x3600880a50d5a 0x1f41c140139026 0x162418d83ce802f))) (q (q (w 0x12e10d886c8087 0x186167841d100d 0xc82033c0b90025 0x9ac36687250aba) (w 0x29c08f40979d42 0x1fa4270880700c2 0x39431387f3012e 0x3a404d879b060e)) (q (w 0x91446f80510202 0x14bc00587d10fde 0x1afc01a8735001a 0x17c0088013014a) (w 0x2572006c06709a6 0xc2418580c902ae 0x14402082751c3e 0x1ffc75881ab11be)))) (q (q (q (w 0x1afc12280e90d5a 0x1462698011014a 0x4c00687d30436 0x3b4033400d80ce) (w 0x26e70d8030812f 0x2b5444983cb06ad 0x25c04d87e10fe2 0x86c460858907ca)) (q (w 0xa2c00587dd0fc6 0x19c01a87630e6a 0x4c0088033001a 0xcc0288066801b) (w 0x341a98013001a 0x1afc33a80670066 0xc42006c013014a 0x4414586571c8e))) (q (q (w 0x1461178013801a 0x1252033c5530079 0x1fb43f587f308fa 0x1e3204bc6270016) (w 0x26e075822500ce 0x1e943d185130929 0xadc3af809b0872 0x1fdc40180350da6)) (q (w 0x343e98627012e 0x200c2d880488137 0x189c3e980970136 0x95c3e54049801a) (w 0xe1c3a285dd027a 0xadc229823b0eae 0xd43a88529001a 0x4401984d300be))))) (q (q (q (q (w 0x4b409780a90182 0x200c005828b002e 0x109c21940978092 0x1d3436c85ef051e) (w 0xdec4ae81630082 0x13f415d82b10426 0x15b422c846f124e 0x1fcc0ae808704ae)) (q (w 0x1d4431387ed0fd6 0x29435f86ad006a 0x39c4db822b0dfe 0x5423940418356) (w 0x2414748846f056e 0xa2c020821b024a 0x1d443698627001a 0x1bfc05286ad006a))) (q (q (w 0x6ac269800b0456 0x1243ff87d3012e 0x10640980158022 0x103c0238ea10769) (w 0x56c14685230db2 0x387c1e7814b0e3a 0x3ab4157830b0cd6 0x1d9431c804b06ba)) (q (w 0x1ab4019821b01e2 0xd405286d30e6a 0x34008828b0082 0x54297800b0fa6) (w 0x11ac05a83b4808f 0x15641bf858b008a 0x148c3ac85670ae6 0x52c38e86ef0e9a)))) (q (q (q (w 0x8ac37f87510cd6 0x86c442849f0e56 0x6ac70f815b02ae 0xc2c18480a50d5a) (w 0xd436982b70402 0x14bc31387e50093 0x1d2025c7ff09a6 0x19ec2918573008a)) (q (w 0xc2c33586610e3a 0xa3471e40758612 0x55c0ad80750402 0x86c70f8145110a) (w 0x6ac02587f3104e 0x1ab433a872b0082 0xd4052849f0da6 0x54297800b0fa6))) (q (q (w 0x4402387ff001a 0x178a020c051002b 0x1f9410d8db3051a 0x161c44183071c7a) (w 0x1b4c33a872b0ace 0x6ac01a80a5093e 0x4c28e80410ffe 0x34008800b002a)) (q (w 0x34b401e40158fa6 0x3474c88030a76 0xf63e980350da6 0xa2c01a86d30845) (w 0x1fca020c00b002a 0x3ea023c7f50222 0xa5411d875701f2 0x4bc09680c10152)))))))) (q (q (q (q (q (q (q (w 0x14a40198e99002e 0x29435f805f001a 0x204c008800b0082 0x2c03187f28097) (w 0x20c2031c041002a 0x200c48a821b0762 0x223a03ace990fa6 0x134c0318075108e)) (q (w 0xd439a80410ffe 0x2c00880150096 0x86c1d8804880c7 0x14bc02384d31006) (w 0x1d8c24f872b00c6 0x1ffc02580350e6a 0x343e980150022 0x14e2020c0410016))) (q (q (w 0x16b4415815f06f2 0x13140d983c715b6 0x16bc10f850507e2 0x39c4db80a50cea) (w 0xacc157830f0332 0x11e01a86d30a76 0x1ca2024c0151009 0x16b438e882b051a)) (q (w 0x14145c483f1016e 0x26dc0528675008e 0xabc187819901ce 0x12401a86d30a76) (w 0x182c00887d3001a 0x103440980330082 0x4400a87d3001a 0x11e01980410c16)))) (q (q (q (w 0x16ec023879f0065 0x11e00a800b008e 0x104c157823d00c9 0x1ffc0a184db1052) (w 0x104305803309a6 0x4400a800d0fa6 0x6412e4015808e 0x1fdc27187c5070e)) (q (w 0x191c2ee846708ea 0x14a43f6803f1c0a 0x3414587f31026 0x2c00880350ea2) (w 0x27a023c0510083 0x1fa4177879b0936 0x191c23a87f709c6 0x3429487ed007e))) (q (q (w 0x1fcc3fa87ef0fa6 0x29433a80350ec6 0x44145822b0e0e 0x11e02388130016) (w 0xec01280671245 0x2c409803f0dae 0x3431380330fa6 0x9602880150516)) (q (w 0xcc01288130079 0xad435987948077 0x2c14080211cb2 0x9401980150fa6) (w 0x86019809d0076 0x13444a18bb500e5 0x33342758666804b 0x9401dc05f11e6))))) (q (q (q (q (w 0x54028804107d2 0xa2c0108011001a 0x1d5c2538714804b 0x8ec11785f304be) (w 0x10f406080a908a6 0x17c00a800d077a 0x4fc3ca403d8042 0xe3425b86ca8083)) (q (w 0x1043408ccd0a4e 0x3a6402f8015007a 0x8402388030fa6 0xad401e4047804a) (w 0x10246d8403d8066 0x162411e85048093 0x1b4c02486e308a6 0x10406382b5006a))) (q (q (w 0x182c3e9800b007a 0x134c019800d008e 0x9600880250042 0x1bc2ee8bc5011d) (w 0xea44428473060e 0x240408a84670402 0x250c393803f0926 0x1b4c02f828b09a2)) (q (w 0x86c05286ad006a 0xf6c320403d87d2 0x187c275857f0a4e 0x200c15b8201060e) (w 0x2c00687d3007a 0x8400a80350da6 0x8601280330022 0x21dc24685871515)))) (q (q (q (w 0x2ec429483e50c3a 0x34010801307a6 0x5401a87350066 0x13ba009c011004a) (w 0x27e43a18453012a 0x1c74291877f008a 0x3c0ab866b0cc2 0x3bcc2b688851c3e)) (q (w 0x1b8c6d883090616 0x34005821b0402 0x1ab401a86d30fa6 0x940088013014a) (w 0x3601982b50066 0xc42007c46f0665 0x4fc3c740119096 0x1c1c50a84348027))) (q (q (w 0x1cac07387470456 0x66200ac403093e 0x1aca010c8370812 0x1f44012c7810ee6) (w 0x1b7c344403d8016 0x1fb43f987eb1306 0x21ac70f40458016 0x3f401840478eca)) (q (w 0x94c1e681d28093 0x14842e1860d021e 0x19ac172871d0e62 0x1cd435687471b9e) (w 0xc2418582c50da6 0x1d9401a80a501ce 0xcd2025c21b0c72 0x18e43b286ad0612)))))) (q (q (q (q (q (w 0x10a028c21b014a 0x31dc0c3404384de 0x11c4370406397e6 0x19e00687c080cb) (w 0x140b780d30c2d 0x19c409868900e7 0xd4385875480eb 0x206c3a28e70810f)) (q (w 0x194c40285af00fa 0xb0c3c240958fa6 0x22f418682251176 0xab41bb86d7038e) (w 0x13d4233862508c6 0x232c25c409781ae 0x25a04dc0d701a2 0x2c4444807d0ca6))) (q (q (w 0x1b440aa809b0f52 0x85c01989af0cee 0x35c06c814700ea 0x13d204bc81300ce) (w 0x6040a5409b99d2 0x100446b869f038e 0x73448f834b057e 0xf9c04a864f02a6)) (q (w 0x1ff428f809b07d6 0x85c01987d30ffe 0xd436980671026 0x25c3fb80e7136e) (w 0x107a03ac075028e 0x25e4138847115a 0xb0203ac0750ff5 0x200c3fe8967119e)))) (q (q (q (w 0x26dc31c8ee707fa 0x1dc411d80e70e8e 0xaa40aa80350e6a 0x26e06b8765055a) (w 0x17d4465854d064d 0x1bc4448b2b0136 0x29415686c30552 0x86c03380d70eca)) (q (w 0xc7204dc0750066 0x1154327832701f2 0x2760a780d70016 0x21943e980f50c3d) (w 0x22240578263013a 0xab403782a9054e 0x86c3b286390d86 0x1d400580a50066))) (q (q (w 0x26e04d806701ae 0x276019820700e9 0x200c02881ab0095 0x274297800d0fa6) (w 0xcb2025c03300ea 0x3d46ea8cf500c2 0x63c0b580090182 0x98c1ec8dcb054e)) (q (w 0x116c30f864f1a46 0xab400588c50fa6 0x1d431c83070eca 0x1a0c35e40618fee) (w 0x184185852f0b46 0x18e4356826f0fa6 0x86c02580a50eca 0x1d4006809b0066))))) (q (q (q (q (w 0xaf2025c7fb00ce 0x9444e782e10396 0x2040a382c905b6 0x2c0ed86890006) (w 0x25432640619026 0x35c01984570d82 0x1d6025806700c2 0x51c327852902cd)) (q (w 0x25440d848e8137 0xcc03a80190136 0x204c025806700c2 0x3e007880280c3) (w 0x1c2c18e80f90b25 0xab401a86d7001e 0x34c04082db0262 0x2c3448003000a))) (q (q (w 0x19c03087f70066 0x1d61638802801f 0x204c007409b838e 0x1dd4253812a801f) (w 0x2761e9833905a6 0xa742b08e750ee9 0xe1c0598063013a 0xf4c32783710a52)) (q (w 0x254043409d828e 0x3c04e87f70066 0x204c025806100ce 0xd439a8044801f) (w 0x18610d809a808b 0x3c0338045001e 0x1f4c244845a808b 0x114019804b0016)))) (q (q (q (w 0x1a0c0284045801e 0x12e2d187d3001a 0x3c01980450a5e 0x3a5424b400f8ff6) (w 0xde2a98037100a 0xdc3c988591079 0x940a3832f0252 0x2322012c00f0066)) (q (w 0xef421e80d3019a 0x1fca012c067004a 0xde00587ed090a 0x71c35782250ef5) (w 0x348c156803d006e 0x26bc1de87a9105a 0x1c8c03380d901ae 0x9405286dd0956))) (q (q (w 0xecc1bd8000806f 0x294426081d907da 0xfec2e785b9002a 0x894110851f119e) (w 0x343c287ff0ff2 0x1b74396892d093e 0x12ac3918553014a 0x61de8803028e)) (q (w 0x1e3411282c7038d 0xef43e98001105e 0x1fe428d8ba68003 0x4022c0c1002b) (w 0x1bfc01b87f70066 0x23aa000c0250456 0x149c333851706e6 0x2012012c4d701f2))))))) (q (q (q (q (q (q (w 0x83c11681990c9e 0xcc004804f1db6 0x1f406980cd0fa6 0x410b83bd087a) (w 0x348c24d80088003 0x1e1430f8854806f 0x1cc01b80518016 0x19c00087d30066)) (q (w 0x1ce26a83408003 0x2322043c3e90e65 0x2561de843d01a6 0x51c29484a1007a) (w 0x2201ec00100ce 0xf204dc4cb10fe 0x26c04a803300a2 0x19c0a385290942))) (q (q (w 0x1354008403d8002 0x2c20887cf0cae 0x46007860b001a 0x10243c083f10f29) (w 0xab416d8105087a 0xcc2e786d7044a 0x2c2e08073063a 0x8bc25081470c16)) (q (w 0xf40a3822f0022 0x22008c001001e 0x348c24d82b915b2 0x1ce06983e2807b) (w 0xdd411683a9011d 0xfa438c87271286 0x8ec3ab408f80fa 0x23c18e854b012b)))) (q (q (q (w 0x33406b80e50d02 0x51c00583bd087a 0x1f4a04dc00f007a 0xe5204ec03300a2) (w 0xc74010835b044a 0x29433a86dd0016 0x8ac38380350ec6 0x14a404d809c8043)) (q (w 0x40a387d3007a 0xeda04dc0670022 0xfa41a080870d92 0x2760a3852906e2) (w 0x329c04488950265 0x23dc21e804f00b2 0x8940108780813f 0xab42ed82db013e))) (q (q (w 0xc742e786d7041e 0x2c01e809d0fca 0x44000800f028e 0x184000c09b00ce) (w 0x153c4a140118066 0x1d9418e82ad1762 0xcc72c800b0c72 0x860088001001e)) (q (w 0xf7405182870c41 0xdd45f585511922 0xf946728d7904a6 0x3c3e980511c36) (w 0x1204156800b0756 0x84019847b060e 0x204c000c0010022 0x14bc0258032801f))))) (q (q (q (q (w 0x1fea000c00f0002 0xe0a007c8750d12 0x3c008c0010016 0x52007c00d0f82) (w 0x2012010c4d3065e 0x1f4c04c823709e2 0x22ac47280210066 0x8ac24f86ff0e0e)) (q (w 0x51c752803d0182 0x3400087c1077a 0x1a040474021801e 0xc7404a82ec8097) (w 0x127c02488ab0096 0xf475280210066 0x33407281470a52 0x17c00583bd087a))) (q (q (w 0x43e08875001e 0xf9443b4021801a 0x49c30885170b0e 0x13c411b404b8e4e) (w 0x20146ea80690fa6 0x12c2128ea50012 0x1c1c42688ab11ca 0x8ac073849f125a)) (q (w 0x21d4269800b0956 0xcc00680010f82 0x1c52025c021001e 0xe242c286130c6a) (w 0x7fc24940518e4e 0x1442ba85d31286 0x16c752872717e6 0x1dc5018059009e)))) (q (q (q (w 0x222028c8750012 0x8ec1ff82a5003e 0x16fc100854b055a 0x12401a86d300a2) (w 0x1dc501804f01ca 0x2c02584250012 0x43e0887500be 0x3c0108033001a)) (q (w 0x20d41638db0803f 0x8400f83f88093 0xcc01b88f2803f 0x3400087c100e6) (w 0xb1c3714021803e 0x1b4c3e988030082 0xeac000803b006a 0x84019800b003e))) (q (q (w 0x2c07d400f801e 0x43e0887516d6 0x168c007401f801a 0x199c5fe8a9a8043) (w 0x17c39380dd0d02 0x2640d5884e806f 0xc411b80370092 0xd436980330436)) (q (w 0x204c43a8b6b0016 0x3c00f8ea50042 0xde00680010f82 0x273c0a0816d02a5) (w 0x2d7463f8bad0162 0x124c1d48d3b0012 0x21d439383e91286 0xab421080488097)))))) (q (q (q (q (q (w 0xd405288b50da6 0xc4025831d0093 0x8401b80330436 0x21d45b5801f1026) (w 0x1f04007805f0016 0x4400fc00d0002 0x192401e88f28023 0x1f4c18780488043)) (q (w 0xec02085a30016 0x4401083ab0066 0x1f04005800f003e 0x3ea007c00d0002) (w 0x2c008c38318ba 0x1be200fc00d0f82 0x8dc010c08519a6 0x4bc07280c10fca))) (q (q (w 0x319400480771406 0x39645df84d30016 0x1f040078875003e 0xc201bc001001a) (w 0x2c01982010c3e 0x3b6a024c0350da6 0x334086804f045a 0x1241de843d00fa)) (q (w 0xdc15682d3059a 0x21d400f8e59177e 0x400687c1001e 0x122c4a1808a806f) (w 0x12631086230336 0xf4c4a18ca70119 0x280c02780490b6e 0x2efc632800900ee)))) (q (q (q (w 0x37ba024c8751cb2 0x24ca025c5b70c36 0x432027c41b053a 0x4ac0978053084a) (w 0x124025804f077a 0x1f045df805f006e 0x3c00f8e59001a 0x30401040378002)) (q (w 0x1dc501812f01ca 0x80411b82ad16ba 0x134c01a86d30066 0x343e08813177e) (w 0x7c72c8e5f063a 0x52410c40218016 0x1f9415680310436 0xc7401085a30092))) (q (q (w 0xdc29788131cbe 0x343e0800b1cb2 0x86000800f003e 0x28407a84a90011) (w 0x35e41fb8beb07ba 0xc670d8ce51a46 0xde006803d0f81 0x324402081270a4d)) (q (w 0x36cc3e98307061e 0xab400583ab0066 0x348c01882cd017e 0x386c672800d0f82) (w 0xd43698021003e 0xde01b800f0002 0xcc100844b0081 0x12dc02783070bba))))) (q (q (q (q (w 0x3d454f8a8f0242 0x17c0a9833f0012 0xb3405f82d3055a 0x386c6728d230062) (w 0x840128037007a 0x43e0800f003e 0x16242204025801a 0x1f4c0208013061e)) (q (w 0x17c29489030066 0xb4c1568e1b07ca 0xf41d58031059a 0x1f04007801f006e) (w 0x2c010800d0002 0x12e005840a8093 0x10418789530dc5 0x39423487e50476))) (q (q (w 0x34c19f812b025e 0xf401283ab02a6 0x12c00580370092 0xc416682d3055a) (w 0x1f04007801f0042 0x102012c00d0002 0x2a7c03784eb10fa 0x25ac178403798de)) (q (w 0x394037823b110a 0x5cc095812f0556 0x6ac01b800901a6 0x204c1d580330026) (w 0xb3405f80250b46 0x386c1f28ce50062 0x7c025800b1a46 0x8400687c1001e)))) (q (q (q (w 0x2c01083990002 0x2b8442b40018002 0x3662b83828017 0x20e2007c4450ff5) (w 0x214463d401380c6 0x8c43d78938803f 0x860008bef060a 0x2012c24d0001)) (q (w 0x6ec00040338646 0xf60e18000806f 0x2020c3a50001 0x40c0004049820e) (w 0x13e17c80008097 0x2028c2f50001 0x3fc000405381ee 0x16e17e800080b3))) (q (q (w 0x2030c3010001 0xbfc00040638606 0x1a6182800080cf 0x2044c1b70001) (w 0xca4000408b837e 0x23e1928000811b 0x204ac25b0001 0x6e4000409b84aa)) (q (w 0x27e17b8000813b 0x2051c8fb0001 0x174400040a7942e 0x2be54480008153) (w 0x2058c4dd0001 0x2d5c00040b3966a 0x2de5fb8000816b 0x205cc8f50001))))))))) (q (q (q (q (q (q (q (q (w 0x302c00040bf8246 0x3263188000818b 0x2065c6330001 0xf5c00040d1846a) (w 0x3a649d800081b3 0x2075cc0f0001 0x231c00040ed8c86 0x3c63da800081df)) (q (w 0x2079cd650001 0xa6c00040f594ea 0x3e675d800081ef 0x207ec10b0001) (w 0x81400040ff885e 0x40e6e280008203 0x2082ce6d0001 0x10dc00041079bb2))) (q (q (w 0x43613280008217 0x2087c7210001 0x25bc0004111880a 0x45e23b8000822b) (w 0x208cc7090001 0x11e4000411f8f22 0x42608480008243 0x2091c6b70001)) (q (w 0x96400041258d72 0x4a61fa8000824f 0x2099cbed0001 0xb44000402b8056) (w 0x4ee0c480008273 0x209ec2a10001 0x216c000413f8716 0x51650980008283)))) (q (q (q (w 0x2016c02d0001 0x182400041498662 0x53638180008297 0x20afc8ef0001) (w 0x12940004161875a 0x59e316800082c7 0x20b8c2d50001 0x267400041738efa)) (q (w 0x5ee0eb800082ef 0x20bec2790001 0x1fc000417f8416 0x606263800080ff) (w 0x20c1c18b0001 0x24dc000418586c2 0x6261958000830f 0x20c5cc130001))) (q (q (w 0x252c000418f8e1e 0x613b80008323 0x16a0ccc75d0275 0x7c02d419b860e) (w 0x24f43ce401f818a 0x67676a88b2818b 0x686044818902fd 0x6040a388e30781)) (q (w 0x1be20d2c07f0092 0x16c43f241a7897e 0x1fdc0c188030f82 0x1c2c3fb859300fe) (w 0x1fec03f81a9806a 0x5cc07041ab834a 0x77c3e040e18306 0x6ac070807f0fee))))) (q (q (q (q (w 0xae2070c7fb034a 0x1240a3812d11c6 0x1fec03f81a9034b 0x60c0b980fa8353) (w 0x1040578ec48307 0x4b42148081002e 0x2be0d480e1087a 0x14c497807f0235)) (q (w 0x6a40c181a5015e 0x1d4404b40af8ff6 0x4743f5807f1012 0x2bc09c8689006a) (w 0x34c0408130812f 0x1e7209cc68901c3 0x2a43fb87f9034e 0x16400480d302de))) (q (q (w 0x4e407280530096 0x2bc04b87fb00fe 0x3600680fa812f 0x5fc49c81c5189d) (w 0x51c02480210302 0x1fc70980b88043 0x10640bf81768153 0x2a447b89390082)) (q (w 0x860a380490042 0x3043fb8ce910ad 0x1fc01080810172 0xeea010c7fb0092) (w 0x1fdc01080a988e2 0x10f432940af80fe 0x1fdc01a870b0eaa 0x33a41a540b980fe)))) (q (q (q (w 0x14a40578013125e 0x8403f8097028e 0x1fec05c805900a6 0x1fdc05487fa8027) (w 0x93c0a9402180fe 0x5c04780c9015f 0x51c09680eb0a52 0x25c00981a50042)) (q (w 0xa403d8152802f 0x1d5c027804102d2 0x4bc0a385290192 0x8403f8ec500fa) (w 0x14c04b8013034a 0x1fec00b80590096 0x6840c581308027 0xab4080813b0572))) (q (q (w 0x2240c440178dae 0x5c183806101fe 0x4c04b811d0fca 0x8608082da802f) (w 0xc1c10784ad01ed 0x4743f286d7038e 0x68415680590096 0x5c02580590042)) (q (w 0x47400880970026 0x5c405740138026 0x67c03040178112 0xebc3e04021860e) (w 0x1fc01a87510fee 0x4b404080da8053 0x54a027c07f0256 0x5c4127801701de)))))) (q (q (q (q (q (w 0xc1c44587c0802f 0x8ec3dc407b80ce 0x1d1c00b87e500f6 0xa40a381a501ce) (w 0xad40e7407b80fe 0x71405b407d8fca 0x13c04a80bf020a 0x1ec0648087002e)) (q (w 0x14a40d2807f0026 0x222a00bc029028e 0x7241b3404f8686 0x5c41278153011e) (w 0x1be43fc407b8052 0xe7c2338515096e 0x124072812f0182 0x4c03f87f7002e))) (q (q (w 0x7c183888a8113 0x5fc0408088803f 0x1f0402c8163003e 0x5c0a3807b0fca) (w 0x1f043f2804f0026 0x7e00b807b00a6 0x7c043804f0fc9 0xa4294807b0026)) (q (w 0x51c00b804900a6 0x67200bc7c100fe 0x12dc06e859d0042 0x1fdc1cf84670a2a) (w 0x97c06080350ec6 0x4ac0b280ab015a 0x69400b801300fe 0x145200fc1470a52)))) (q (q (q (w 0xef425b80c1032a 0x1f9411b88f30df2 0x14c072807f0fee 0x10403e83e2809f) (w 0x1ec02787570476 0x4c00f804b00b2 0x8ac37f80170f82 0x51c0148529034a)) (q (w 0x144354401380fe 0x25cc0744017804a 0x4043f288f3055a 0x22c551817f021e) (w 0x4c070843d023a 0x10a40c2401f80d2 0x7e00980e1003e 0x4c00f80730145))) (q (q (w 0x7e4ec84b08027 0x257a009c8130025 0x23543ff4029855a 0x317c72c87a48083) (w 0x13e009815d02ea 0x5440be827b1d5d 0x12ac45f81f680e7 0x3b3c07c815280f7)) (q (w 0x1fe037807a80fb 0x20f203ec17100f9 0x4ea040c81f1aee 0x1b52043c2d302da) (w 0xdc05a8599077e 0xdc0c740898312 0x5e40a786068117 0x4c3b282ad0276))))) (q (q (q (q (w 0x240918046812f 0x18e4183805b033e 0x1aa2023c1850026 0x960168121004a) (w 0x20a02ec09d00b9 0x2be096812b0046 0x1f0405aca930fc9 0x29436e8013016f)) (q (w 0x46405780128173 0x1dc4bf40bf810e 0x1f9206ec0090193 0x3292070c30708f6) (w 0x8a2074c0130106 0x45c0688009027a 0xab443340d18026 0x34402c87e510ca))) (q (q (w 0x21c08c85a30026 0x1f942f5886481a3 0x3441d580bf00b2 0x1b7405c80870232) (w 0x1fa05fc013014a 0xc1c030813f033e 0x5040cf891a80ff 0x1dc09e813081a3)) (q (w 0x11c3f240f78222 0x8a207fc0a50d5a 0xfe407b80ff01a6 0x3de00980bf0172) (w 0x12c02480890145 0x3fc07081288113 0x62207fc01307f2 0x22407b80ff0116)))) (q (q (q (w 0x4c05f80b907f2 0x1f941a185408113 0x22405286dd0026 0x2492045c7f70872) (w 0x15043b288050086 0x2ac08787e50436 0x1cd436e810b0012 0x182c00980a5006a)) (q (w 0x3242d1852f0112 0x64a021c08b087e 0x42c0a0826102a2 0x3240218005017f) (w 0x4c045843f0b46 0x1cd476a84f28087 0x22432983ab006a 0x10e2d180430026))) (q (q (w 0x1f9410d807f0c71 0x22e03c812c80ff 0x4c092807f0012 0x3261fc801280ff) (w 0x142203fc04300fe 0x1bfc3e0831f19d2 0x3a207bc7f71146 0x67c0a08069000e)) (q (w 0x1fc1d580431236 0xeac06840e98026 0x10c03f80e9000a 0xd0c31c40438026) (w 0x10c03fc0530fca 0x1b0a021c0890026 0x1f9403780d70436 0x1f92068c0a51112))))))) (q (q (q (q (q (q (w 0x67c72981551c3e 0x4f40348067020a 0x1de6ea80770262 0x184033809d01e5) (w 0xeac3f2835b060e 0x29435686dd00ee 0x10c04480870012 0x219c3f240618026)) (q (w 0x26c06682a7055a 0x1bc36187e480cf 0x34c11481310756 0x1b74033806100ef) (w 0x1860218013014a 0x10c03080970fc9 0x4c05280770112 0x4c044807f0086))) (q (q (w 0x5dc2c081328087 0x2460d80ad0212 0x8c02f801301fa 0x502030c12b025a) (w 0x1f9410d807b033e 0x1faa033c12d00de 0x196269805f00ca 0x1ec2d181a3095d)) (q (w 0x50c10d88211aa6 0x56c0ae823f00ca 0x1c1414b845302ae 0x1bfc35f80670126) (w 0x134c02f822b014a 0x1bc09580c10f82 0x1860098061025a 0x14c07d40658086)))) (q (q (q (w 0x19c008806480cf 0x24fc3f240118086 0x4a021c0130022 0x5ec0234065927e) (w 0x29431c86ad060e 0x11e02187e50026 0x200c3fc80390fed 0x1d9443c86890a5e)) (q (w 0x10c008801301a2 0x1ea01cc0470fca 0xeac037847b0042 0x34c09887e50452) (w 0x8602180130072 0x31201cc5eb07dd 0x86c01c87fb19ce 0x14c3f280430026))) (q (q (w 0x4600880210092 0x86008806700c1 0x19c0108bad0019 0x2634004400d8022) (w 0x8609280088023 0xe63fb8ce71241 0x36c00380ab0215 0x42407e83c08087)) (q (w 0x18602a8140808f 0x19e08e80f10041 0x584083836b0ff5 0x34033800d00ef) (w 0x1fe26489b480cf 0x4600680110195 0x194c497848f0ff5 0x4607880108113))))) (q (q (q (q (w 0x22049c11d01b9 0x17600980cb00ba 0x194c07b807f030d 0x8ac0b0834d0126) (w 0x1ffc08e80350e6a 0x19c009801100ba 0x3dc3fd405d801a 0x584115805d0212)) (q (w 0x47400980670022 0x132403d4011801a 0x119c24180b1088a 0x9e009806f004e) (w 0x3b41b183d504c1 0x17608e808d02be 0x22445180270785 0x17403d822b0992))) (q (q (w 0x5040cf81071262 0x4c42d1852b00de 0x1400180bf01aa 0x3408e80110026) (w 0x194c24887fa800b 0x22c002810702c2 0x28c002c00d0022 0x2240b0800c8023)) (q (w 0x23b4002804900a6 0x2a440a40118022 0x5843fb892f0df2 0x39402480530022) (w 0x16006811d000a 0x151c413865f0f55 0x54c7678ce7113a 0x2b4183803319f2)))) (q (q (q (w 0x8408380eb015e 0x47400981250166 0x4b4011805f02c2 0x46002800d0256) (w 0x303401c807d015d 0x4ac02f8161023a 0xe603080be804f 0x4c0088047004d)) (q (w 0x14006812d00be 0x1be409b87a08023 0x1be440a402789a6 0x24bc07284d3004e) (w 0x440b0804900a6 0x39a002c00d000a 0x1c9c23387c105f6 0x4ac06087f71cbe))) (q (q (w 0x168c6c9400d800a 0x67c05286ad03f6 0x4b460d806f00d2 0x4609280130256) (w 0x1f92013c3ab1235 0x2409483070b9e 0x17655080130756 0x1c06680830261)) (q (w 0x4c0088aa100ba 0x1fa433787f2800f 0x4601f87f50e26 0x2943e086dd0169) (w 0x1b5c37a879480bb 0x19e15680618d36 0x1fe009808707f1 0x1e1a012c0e10049)))))) (q (q (q (q (q (w 0x92043c8110f62 0x280c009811900fe 0x4f40314025800a 0x178c037819f0262) (w 0xab409d815503f2 0x11ec0e386ad060e 0x4c1d587e5014a 0x264022810e80ff)) (q (w 0xc1c0bd88050876 0xeac3f2847b010e 0x59c11586ff1406 0x24501802500fe) (w 0x2eb400980070172 0xc05740078172 0xe00980070116 0x1e3e182e31039))) (q (q (w 0x7c003851b0109 0x65c036809107e6 0x8cc76783690d02 0x2b408381250182) (w 0x2cc075803302a6 0x8c01080f10fee 0x474002812b025a 0x4c01080f10966)) (q (w 0x4ac0968023023a 0x4c0678038803f 0x7c095812d023a 0x474009801f0086) (w 0x7e095812d0046 0x168c22c806b0fd9 0x1f0403780131cb2 0x306c034819f1542)))) (q (q (q (w 0x4b401180051406 0x8600f80030256 0x2a8402f811f0019 0x3600f8003000a) (w 0x306c03485810969 0x2a840b280ad1406 0xc095812d0046 0x86c03d4025803e)) (q (w 0x8400680250022 0x4c5508069033e 0x280c60d806f09a6 0xc095812d0046) (w 0x280c60d810b003e 0x4ac09680230026 0x16841b980a0801b 0x1f9401d88f3187e))) (q (q (w 0x15c36a813d03d2 0x49401e8111009a 0x8c00280130106 0x3ac006812b025a) (w 0xc2010c01f0006 0x1f944798201055a 0xc1c05286dd000a 0x17c606813d00c6)) (q (w 0x4ac011808300aa 0xc096800d0026 0x11c0608015003e 0x1bfc096812b00be) (w 0x134c0108013118a 0x28c001c01f0006 0x119c3e68514801b 0x4bc3fb80c1073e))))) (q (q (q (q (w 0x329c006807911da 0x12402985a31cbe 0x1a00ac0050006 0x1243938467010a) (w 0x21d447687f70006 0x1403c812f0182 0x7c3b28010803f 0x21d4476803f0fee)) (q (w 0xc0248013001a 0x44c6d94021802a 0x29437c821b0dba 0x4411b84d30132) (w 0x28c43a801f007e 0x4c00a802109a6 0xc024805301ca 0xfdc5c085268023))) (q (q (w 0x34541e886d5139a 0x12c02480051762 0x62401340158006 0x4c00a819f006e) (w 0xe6405b40158b46 0x7e00980a50dba 0x86008800300a6 0x4bc3f280671a41)) (q (w 0x3400a802101a6 0x4400180530732 0x66415340158026 0xeac0e387e48043) (w 0x4c01f80530732 0x1f9403a8480804b 0xc02983990026 0x25d2008c0150022)))) (q (q (q (w 0x2643f280610876 0x5602983990756 0x1cec3ce84c31009 0x1c1c02e84d3046e) (w 0x12407287e5118a 0x397c731802780a6 0x16402580050026 0x14c00f80318006)) (q (w 0x624051401f8006 0x7c0018005005a 0x12c43280208067 0x1f94033800300b2) (w 0xc02980a301a6 0xe6400f80330026 0x7e00180530062 0x1be425b81270c21))) (q (q (w 0x8634087f7000e 0x1c9c01088750145 0xc02480e5017a 0x86002801f0022) (w 0x8401388750019 0x92010c0030026 0x960018021003e 0x5ac01680170555)) (q (w 0x64c00680d30322 0x12c0028025005a 0xc00f80130022 0x4c00f8021002a) (w 0x560b080118006 0x1fda00bc07d0021 0x4740ac81ad03da 0x14c0248017194e)))))))) (q (q (q (q (q (w 0x1400880150006 0x1c1c47c8080802f 0x26411580070dfe 0x23b409787f70182) (w 0x474072800d00f2 0x14c0248011002a 0x3332003c0170006 0x1c00680490d62)) (q (w 0x1240028015194e 0xe00b800300a6 0x1f02002c09f0b55 0xc1254007856a) (w 0x4628687fa801b 0xd2436380f5129d 0x86c00840158092 0x221a008c0130fca))) (q (q (w 0x5e02480d90d8a 0x1cfc09a804f052d 0x1afc2698013018e 0x2e40038503014a) (w 0x1f0400885a30fca 0x1c03287e4800f 0xc1c08181bc803f 0x4c01a86d30402)) (q (w 0x1c00f803f0fca 0xc22f896c800f 0x8660680ae803f 0xe62012c0e30025) (w 0x22d2013ce5f02e6 0x396410d8343056a 0x9400880270fca 0x8408740278026)))) (q (q (q (w 0x17c013839900a6 0x863e08013004a 0x18f45e281eb0121 0x22d42ee830718f6) (w 0x119c1d4821b08e6 0x250c393890106ea 0xfa401d81730d02 0x1c00887e50006)) (q (w 0x2e402f803f0026 0x40c1a140078042 0xd43698201060e 0xfc3f280070026) (w 0xf8409640078042 0xc015401183ba 0x440a24007800e 0x7f2008c04902ee))) (q (q (w 0x2540b2402182ba 0x4600980490022 0xc378800d0031 0x6e5df801a801b) (w 0xdbc1a489570175 0x128c08a40258006 0xe5c01784fb02ee 0x9e2be83b90b02)) (q (w 0x1fec063891f0d41 0xc0838049004e 0x1c08e87f702c2 0x6432e8650804f) (w 0xc00a8007011a 0xb600a818c8057 0x54017c07d0111 0x1c2d1810700e2))))) (q (q (q (w 0x9c01740318006 0x1c083803102c2 0x133c0008088804f 0xac01a870b125e) (w 0x1c0018107002a 0x844134001804e 0x2c3fb40219042 0x168c010839b0092)) (q (w 0x40b087f719ce 0x1c0838013004e 0x2e046800c8003 0x3ba006c0490049) (w 0x137c0868153013a 0xc0a580131782 0xc1c02088048043 0x160c38688e50292))) (w 0x34497802108ce 0x860058003020e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,129207649099808),(1,115),(2,136902151069851),(3,192),(5,1139547610426302657),(6,136904701599959),(7,1135030261869379616),(8,1053962721542684705),(9,46),(10,129207314866290),(11,1053962723757883506),(12,121510666362994),(13,76171514150221967669731442),(15,1040455223679312026),(16,5050899417071382686001408171057184),(20,101716838506518),(21,139104865837271),(22,1121525514932772978),(26,413),(36,1794203),(37,1269899),(40,12685041819),(44,1269907),(45,12617924778),(47,1761313),(57,1139539361538678831),(59,123159665188896),(62,16711688337),(70,16980123837),(71,12953559213),(74,12013690994),(81,1269894),(83,1058470721700380850),(97,123709823836305),(100,1917158),(111,869298085866913814),(115,420),(124,12953428113),(131,1581213),(134,8633769856713981050927),(136,15772041355),(141,9150593984534682542172),(142,1581239),(166,106115020177522),(176,2072769),(178,100065894088737),(198,1121520016904872050),(201,1053936882281431087),(205,11946770493),(242,123155772473377),(247,968358591944802351),(303,124258908258418),(418,1558296054712647706),(420,120410953375858),(448,136354878636087),(495,1585320401323032608),(508,15705358383),(553,30790016974870),(575,74961887327287293757808687),(590,1116998823077609519),(591,416),(601,963876433465311279),(615,1585403414786572320),(617,704545),(633,202317387923504),(699,9664471121),(710,53801811172330366824841242),(712,74961887138067387179720743),(748,1032495794575179479080858001434),(808,136352395395252),(809,15033565265),(835,85768417280088),(884,1013431426623348850),(896,3383643),(939,8338910223695174844530),(941,68727262240828),(1107,3449143),(1142,14429593735),(1174,3481969),(1175,1135030266030686301),(1242,1657393389530382384),(1390,15200986377992186560592),(1503,136904298946705),(1542,117659959222411),(1619,1135030815786868892),(1629,53199082445646305766228104),(1638,1117016417008943248),(1651,136354475982937),(1657,1121530463204679852),(1660,9298167934925336166493),(1665,1711436585058926652),(1686,1135043460975263849),(1734,136904298914000),(1884,9664077871),(1898,16913350765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xf7c00488ed0aed 0x8741a28788804b 0x194c23289b507fa 0x2447680d5070a) (w 0x1c44380892d100a 0x12c02c80250e16 0x1ffc009802101ca 0x2c083800d125e)) (q (w 0x1c00080770ff6 0x26000801307f2 0x33e468184cf1051 0x5c1a48307011a) (w 0x1fea005c7ff0092 0x1cc3284017899e 0x2c00b892f011a 0xd43b1870b020e))) (q (q (w 0x240018013000e 0x41c00740018002 0x4673800702c2 0x66c2c640018012) (w 0x8ec02880de8013 0x1fe440284c30012 0x39402480050f3a 0x1fdc00d84b3018e)) (q (w 0x4c2d1802d02c2 0x260018007020e 0x2e001800d0319 0x4c0248bbf0965) (w 0x432006c0070016 0x4ac0968c0d0046 0x1c08e80030026 0x5e3ad8804801f)))) (q (q (q (w 0x6e1b2802900b5 0x23c67985dd002d 0x1d5c29e801b060e 0x1ffc063801b00a2) (w 0x340078059000a 0x1c00581610fee 0x1452005c0090006 0xc2438d8d0dd2)) (q (w 0x144063801a801b 0x12402c80050eae 0x14a400687f7001e 0x1c00180090016) (w 0x26024801e800b 0x23476a8eb909e5 0x30c28b849d07ca 0x4c2d180090032))) (q (q (w 0x1c00180350e6a 0x16442294009800a 0x304088823b0532 0x229c08e812b03de) (w 0x34b456e400b81ce 0x39402885d9107a 0x1fe41f283070016 0x145c233849d0f3a)) (q (w 0xac00c85150186 0xd40838013002a 0x140038003093e 0x2600480c90012) (w 0x740a982331975 0x1e40c9812f029a 0x28c6538ccd01f2 0x168c007804b0092))))) (q (q (q (w 0x58400181070026 0x140048381000e 0x4743e08001000b 0x29c12f4001800e) (w 0x5940958095015a 0x1f40f240098092 0x2e0038001020e 0x11fc02f892f0235)) (q (w 0x41c0b084d30026 0x1c08e80010012 0x1400585a30006 0x26003811d0f82) (w 0x1c08e80030021 0x1a1a001c0090002 0x41c49787fb08e2 0x4269800302c2))) (w 0x4743e08005000e 0xe 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h39 h55 h56 h59 h61 h76 h79 h80 h95 h97 h103 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3928 u39 39) u76 76) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4111 u39 39) u103 103),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u119 Z1162 119),Z2067,(R Z3012 u114 114)⟩,⟨(R u79 Z343 79),(R u82 Z1329 82),Z2250,Z3433⟩,⟨(R u79 Z657 79),(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3733⟩,⟨(R u18 Z972 18),Z1780,(R u119 Z2742 119),Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1381,(R Z2300 u61 61),Z3521⟩,⟨(R Z721 u80 80),Z1526,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3787⟩,⟨Z1025,(R u98 Z1836 98),(R (R Z2805 u114 114) u120 120),Z3951⟩⟩,⟨⟨(R u1 Z205 1),Z1241,Z2171,(R (R Z3227 u125 125) u128 128)⟩,⟨Z512,Z1407,Z2335,Z3589⟩,⟨(R u12 Z795 12),Z1547,Z2624,Z3832⟩,⟨Z1064,(R (R Z1901 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),(R (R Z4038 u39 39) u103 103)⟩⟩,⟨⟨Z261,(R Z1285 u81 81),(R Z2220 u123 123),Z3319⟩,⟨(R u12 Z588 12),(R Z1446 u76 76),Z2365,Z3632⟩,⟨(R Z938 u17 17),(R (R Z1653 u80 80) u95 95),Z2682,Z3868⟩,⟨(R u82 Z1113 82),(R u98 Z1949 98),Z2969,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4115,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u119 Z1171 119),(R Z2086 u33 33),(R Z3017 u114 114)⟩,⟨(R Z400 u80 80),Z1337,Z2257,Z3452⟩,⟨Z663,Z1501,Z2456,Z3756⟩,⟨(R u82 Z997 82),(R (R Z1795 u97 97) u103 103),(R u56 Z2755 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1211,(R u34 Z2128 34),Z3194⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2311,Z3539⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1530,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3801⟩,⟨Z1037,(R u98 Z1840 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3958⟩⟩,⟨⟨(R u1 Z212 1),(R Z1259 u17 17),Z2179,(R u63 Z3265 63)⟩,⟨Z528,(R u12 Z1414 12),Z2343,Z3595⟩,⟨(R u18 Z891 18),Z1551,(R u119 Z2633 119),Z3847⟩,⟨(R Z1072 u81 81),(R u34 Z1911 34),Z2946,Z4045⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1290 18),Z2224,Z3327⟩,⟨Z626,Z1464,Z2370,Z3641⟩,⟨Z949,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2700,Z3878⟩,⟨(R u82 Z1120 82),(R u56 Z2027 56),Z2978,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1184,Z2096,(R Z3092 u59 59)⟩,⟨(R Z405 u80 80),Z1355,(R Z2272 u76 76),Z3493⟩,⟨Z674,Z1507,Z2472,Z3761⟩,⟨(R u82 Z1007 82),(R u34 Z1801 34),(R u56 Z2767 56),Z3915⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4157,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1222,(R u98 Z2148 98),(R Z3200 u61 61)⟩,⟨(R u65 Z450 65),Z1398,(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1535,Z2598,Z3817⟩,⟨(R Z1044 u17 17),Z1860,(R u56 Z2878 56),Z4019⟩⟩,⟨⟨(R u65 Z227 65),Z1265,(R Z2191 u59 59),(R u63 (R u56 Z3269 56) 63)⟩,⟨Z554,Z1427,Z2356,Z3613⟩,⟨(R u82 Z910 82),Z1618,Z2647,Z3858⟩,⟨(R u18 Z1081 18),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4050⟩⟩,⟨⟨Z303,(R u18 Z1303 18),(R u12 Z2230 12),Z3335⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),Z2376,Z3661⟩,⟨Z961,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z1130,Z2052,(R Z2991 u50 50),Z4076⟩⟩⟩,⟨⟨⟨⟨Z113,Z4128,Z113,Z113⟩,Z1190,Z2109,Z3111⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2281,Z3500⟩,⟨Z707,Z1513,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3765⟩,⟨(R u82 Z1011 82),(R u98 Z1826 98),Z2788,Z3945⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R Z1233 u120 120),(R u98 Z2158 98),Z3223⟩,⟨(R u12 Z471 12),(R u12 Z1402 12),Z2330,Z3574⟩,⟨Z791,Z1540,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z1057,Z1886,(R u56 (R Z2884 u55 55) 56),Z4032⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2205,(R u63 (R u56 Z3273 56) 63)⟩,⟨Z558,(R Z1441 u76 76),Z2361,Z3617⟩,⟨Z926,(R Z1629 u31 31),(R u56 Z2664 56),Z3862⟩,⟨(R u18 Z1094 18),(R u98 Z1942 98),(R Z2963 u125 125),Z4056⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1319 82),(R u12 Z2239 12),Z3347⟩,⟨(R u79 Z648 79),Z1490,Z2380,Z3716⟩,⟨(R Z966 u81 81),Z1756,(R u119 Z2730 119),Z3886⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2061 u103 103) u120 120),Z2997,(R (R Z4104 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4112 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u119 Z1165 119),Z2076,(R Z3013 u114 114)⟩,⟨(R Z349 u103 103),(R u82 Z1331 82),Z2252,Z3434⟩,⟨(R u79 Z658 79),(R Z1498 u125 125),Z2435,Z3735⟩,⟨(R u18 Z974 18),Z1781,Z2745,Z3903⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1200 56),(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z437 65),(R Z1388 u95 95),(R Z2302 u61 61),Z3524⟩,⟨(R Z723 u80 80),Z1527,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3789⟩,⟨Z1027,(R u98 Z1837 98),(R u127 (R u119 Z2843 119) 127),Z3952⟩⟩,⟨⟨(R u1 Z206 1),Z1247,Z2174,(R Z3229 u128 128)⟩,⟨(R u12 Z515 12),(R u12 Z1411 12),Z2339,Z3591⟩,⟨(R u12 Z796 12),Z1548,(R u119 Z2626 119),Z3833⟩,⟨Z1069,Z1905,(R (R Z2934 u59 59) u61 61),Z4040⟩⟩,⟨⟨Z277,(R Z1286 u81 81),(R (R Z2221 u111 111) u123 123),Z3324⟩,⟨(R u12 Z590 12),Z1447,Z2367,Z3633⟩,⟨(R Z940 u17 17),(R (R Z1654 u95 95) u128 128),Z2693,Z3873⟩,⟨(R u82 Z1114 82),(R u98 Z1950 98),Z2971,Z4064⟩⟩⟩,⟨⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R u119 Z1174 119),Z2091,Z3071⟩,⟨(R Z401 u80 80),Z1341,Z2261,Z3488⟩,⟨Z664,Z1502,Z2458,Z3758⟩,⟨(R u82 Z998 82),(R (R Z1798 u97 97) u103 103),(R u56 Z2756 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,(R u34 Z2131 34),Z3196⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),Z2320,Z3540⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1532,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3803⟩,⟨Z1038,(R u98 Z1841 98),(R u56 Z2871 56),Z3959⟩⟩,⟨⟨(R u1 Z213 1),(R Z1260 u17 17),Z2183,(R u63 (R u56 Z3266 56) 63)⟩,⟨Z532,Z1421,Z2345,Z3596⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1552,Z2636,Z3848⟩,⟨(R Z1074 u81 81),(R u34 Z1916 34),Z2947,Z4047⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),Z2226,Z3328⟩,⟨Z627,(R (R Z1469 u31 31) u61 61),Z2371,Z3642⟩,⟨Z951,(R u34 Z1719 34),Z2710,Z3879⟩,⟨(R u82 Z1121 82),(R u56 Z2028 56),Z2981,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1186 56),Z2102,(R Z3093 u59 59)⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),(R Z2273 u76 76),Z3495⟩,⟨Z687,Z1508,(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨(R u82 Z1008 82),(R u34 Z1810 34),(R u56 Z2768 56),Z3916⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4159,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1225,(R u98 Z2151 98),(R Z3201 u61 61)⟩,⟨(R u65 Z452 65),Z1399,(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨(R u12 Z788 12),Z1536,Z2604,Z3823⟩,⟨(R Z1046 u17 17),Z1872,(R u56 (R Z2880 u55 55) 56),(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R Z2193 u59 59),(R u63 Z3270 63)⟩,⟨(R u79 Z555 79),Z1429,Z2357,Z3614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1620,(R u56 Z2652 56),Z3859⟩,⟨(R u18 Z1083 18),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨Z306,(R u18 Z1306 18),Z2231,Z3337⟩,⟨(R u79 Z645 79),Z1478,Z2377,Z3665⟩,⟨Z963,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z1141,Z2055,Z2992,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1191 56),(R Z2112 u97 97),Z3113⟩,⟨(R u1 Z423 1),Z1369,Z2283,Z3505⟩,⟨(R Z718 u80 80),Z1515,(R (R Z2487 u80 80) u128 128),Z3773⟩,⟨(R u82 Z1012 82),(R u98 Z1827 98),Z2799,Z3946⟩⟩,⟨⟨⟨Z186,Z4166,Z186,Z186⟩,Z1235,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u12 Z472 12),Z1403,Z2331,Z3575⟩,⟨Z792,Z1541,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z1058,Z1887,Z2912,Z4033⟩⟩,⟨⟨(R u65 Z238 65),Z1280,(R (R Z2217 u111 111) u123 123),(R u63 Z3274 63)⟩,⟨(R Z562 u76 76),(R Z1443 u76 76),Z2362,Z3618⟩,⟨Z934,(R Z1630 u31 31),(R u56 Z2665 56),Z3863⟩,⟨(R u82 Z1103 82),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z4059⟩⟩,⟨⟨Z332,(R u82 Z1323 82),Z2240,Z3382⟩,⟨Z650,(R Z1494 u95 95),Z2381,Z3718⟩,⟨(R Z967 u81 81),Z1766,Z2733,Z3896⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2062 u103 103) u120 120),Z2998,(R (R Z4105 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4113 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1167,Z2077,(R Z3015 u114 114)⟩,⟨Z383,(R u82 Z1332 82),Z2254,Z3437⟩,⟨(R u79 Z659 79),(R (R Z1499 u95 95) u125 125),Z2446,Z3737⟩,⟨(R u18 Z981 18),Z1792,(R Z2751 u125 125),(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1202 56),(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),Z2307,Z3536⟩,⟨(R u79 Z761 79),Z1528,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3799⟩,⟨Z1031,(R u98 Z1838 98),(R u127 (R u119 Z2847 119) 127),Z3955⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2175,(R u63 Z3235 63)⟩,⟨(R u12 Z520 12),Z1412,Z2341,Z3593⟩,⟨Z797,Z1549,(R u119 Z2627 119),Z3835⟩,⟨(R Z1070 u81 81),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z4041⟩⟩,⟨⟨Z281,(R Z1287 u81 81),(R (R Z2222 u111 111) u123 123),Z3325⟩,⟨Z618,Z1452,Z2368,Z3635⟩,⟨(R Z941 u17 17),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2696 u114 114) u120 120),Z3874⟩,⟨(R u82 Z1115 82),Z2011,Z2972,(R (R Z4067 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2093,Z3086⟩,⟨(R Z403 u80 80),Z1343,Z2266,Z3489⟩,⟨Z669,Z1503,Z2459,Z3759⟩,⟨(R u82 Z999 82),Z1799,(R u56 Z2757 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,(R u34 Z2134 34),(R Z3198 u61 61)⟩,⟨(R u65 Z447 65),Z1394,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1533,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3806⟩,⟨Z1039,Z1850,(R u56 Z2872 56),Z3960⟩⟩,⟨⟨(R u65 Z221 65),Z1262,Z2185,(R u63 Z3267 63)⟩,⟨(R u79 Z550 79),Z1424,Z2348,Z3603⟩,⟨(R u82 Z906 82),Z1606,(R u119 Z2639 119),Z3849⟩,⟨Z1076,(R u34 Z1917 34),Z2948,Z4048⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1297 18),Z2228,Z3331⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),Z2374,Z3644⟩,⟨Z952,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z1126,(R u56 Z2030 56),(R Z2989 u50 50),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,Z2103,(R Z3094 u59 59)⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R Z2274 u76 76),Z3496⟩,⟨Z694,Z1509,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3763⟩,⟨(R u82 Z1009 82),(R u34 Z1811 34),(R Z2778 u50 50),Z3917⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4160,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1231 u120 120),(R u98 Z2154 98),Z3220⟩,⟨(R u12 Z460 12),(R u12 Z1400 12),(R (R Z2328 u111 111) u125 125),Z3564⟩,⟨(R u12 Z789 12),Z1538,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R Z1048 u17 17),(R (R Z1874 u33 33) u39 39),(R u56 (R Z2881 u55 55) 56),Z4024⟩⟩,⟨⟨(R u65 Z232 65),Z1273,Z2198,(R u63 Z3271 63)⟩,⟨(R u79 Z556 79),Z1433,Z2358,Z3615⟩,⟨Z917,Z1623,(R u56 Z2653 56),Z3860⟩,⟨(R u18 Z1087 18),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4054⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z1311,(R u12 Z2233 12),Z3339⟩,⟨(R u79 Z646 79),Z1479,Z2378,Z3670⟩,⟨(R Z964 u81 81),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2727 119),Z3884⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2058 u103 103) u120 120),Z2994,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1192 56),(R Z2114 u97 97),Z3117⟩,⟨(R u1 Z424 1),Z1370,(R Z2297 u61 61),Z3506⟩,⟨(R Z719 u80 80),Z1516,Z2488,Z3774⟩,⟨Z1021,(R u98 Z1828 98),(R (R Z2800 u114 114) u120 120),(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4167,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1236,(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R (R Z507 u66 66) u76 76),(R u12 Z1404 12),Z2332,Z3578⟩,⟨Z793,Z1542,(R u119 Z2621 119),Z3830⟩,⟨Z1059,Z1898,Z2921,Z4034⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),(R Z2218 u111 111),Z3317⟩,⟨(R u12 Z572 12),(R Z1444 u76 76),Z2363,Z3619⟩,⟨Z935,(R Z1631 u31 31),(R Z2671 u50 50),Z3864⟩,⟨(R u82 Z1107 82),(R u98 Z1944 98),Z2965,Z4060⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1325 82),(R u12 Z2242 12),Z3384⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),(R u63 Z2385 63),Z3719⟩,⟨Z970,(R (R Z1768 u33 33) u39 39),(R u119 Z2738 119),Z3900⟩,⟨Z1156,Z2064,Z3003,(R (R Z4108 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1168 119),Z2080,(R Z3016 u114 114)⟩,⟨Z389,(R u82 Z1334 82),Z2255,Z3451⟩,⟨(R u79 Z660 79),Z1500,Z2450,Z3739⟩,⟨(R u18 Z985 18),(R (R Z1794 u97 97) u103 103),Z2753,Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1210,(R u34 Z2125 34),Z3177⟩,⟨(R u65 Z441 65),(R (R Z1390 u95 95) u123 123),Z2309,Z3538⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1529,Z2525,Z3800⟩,⟨Z1032,(R u98 Z1839 98),(R u127 (R u119 Z2850 119) 127),Z3956⟩⟩,⟨⟨(R u1 Z211 1),Z1251,Z2177,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u12 Z522 12),(R u12 Z1413 12),Z2342,Z3594⟩,⟨(R u18 Z890 18),Z1550,(R u119 Z2632 119),Z3837⟩,⟨(R Z1071 u81 81),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z4044⟩⟩,⟨⟨Z282,Z1288,Z2223,Z3326⟩,⟨Z625,Z1453,Z2369,Z3639⟩,⟨Z948,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2699 u114 114) u120 120),Z3875⟩,⟨(R u82 Z1119 82),(R u56 Z2025 56),Z2977,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,Z2094,Z3091⟩,⟨(R Z404 u80 80),Z1344,(R Z2271 u76 76),Z3491⟩,⟨Z671,Z1504,Z2460,Z3760⟩,⟨(R u82 Z1000 82),(R u34 Z1800 34),Z2762,Z3913⟩⟩,⟨⟨⟨Z139,Z4156,Z139,Z139⟩,Z1216,(R u98 Z2145 98),(R Z3199 u61 61)⟩,⟨(R u65 Z449 65),Z1395,(R Z2324 u111 111),Z3553⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1534,Z2594,Z3813⟩,⟨Z1043,Z1852,(R u56 Z2875 56),Z4017⟩⟩,⟨⟨(R u65 Z225 65),Z1264,Z2188,(R u63 Z3268 63)⟩,⟨(R u79 Z551 79),Z1425,Z2349,Z3604⟩,⟨(R u82 Z907 82),Z1617,(R Z2644 u123 123),Z3854⟩,⟨(R u18 Z1077 18),(R u34 Z1922 34),Z2958,Z4049⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2229,Z3333⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),Z2375,Z3651⟩,⟨Z960,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z1129,(R u56 Z2031 56),(R Z2990 u50 50),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1189 56),Z2106,(R Z3096 u59 59)⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R Z2275 u76 76),Z3498⟩,⟨Z695,Z1510,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3764⟩,⟨(R u82 Z1010 82),(R u34 Z1815 34),Z2787,Z3944⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4161,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1232 u120 120),(R u98 Z2157 98),Z3222⟩,⟨Z469,Z1401,Z2329,Z3572⟩,⟨(R u12 Z790 12),Z1539,(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨Z1051,(R (R Z1875 u33 33) u39 39),(R u56 (R Z2883 u55 55) 56),Z4025⟩⟩,⟨⟨(R u65 Z233 65),Z1274,Z2200,(R u63 (R u56 Z3272 56) 63)⟩,⟨(R u79 Z557 79),Z1438,Z2359,Z3616⟩,⟨Z922,(R Z1628 u31 31),(R u56 Z2654 56),Z3861⟩,⟨(R u18 Z1089 18),(R u98 Z1938 98),(R Z2962 u123 123),Z4055⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1316 82),Z2235,Z3341⟩,⟨(R u79 Z647 79),Z1481,Z2379,Z3697⟩,⟨(R Z965 u81 81),Z1746,(R u119 Z2729 119),Z3885⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2060 u103 103) u120 120),Z2995,(R (R Z4103 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1197 56),(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z426 1),Z1375,(R Z2299 u61 61),Z3517⟩,⟨(R Z720 u80 80),Z1521,Z2499,Z3784⟩,⟨Z1023,(R u98 Z1829 98),(R (R Z2802 u114 114) u120 120),Z3950⟩⟩,⟨⟨Z194,Z1239,Z2170,(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R Z509 u66 66) u76 76),(R u12 Z1406 12),Z2333,Z3579⟩,⟨(R u12 Z794 12),Z1546,Z2623,Z3831⟩,⟨Z1063,(R (R Z1900 u97 97) u103 103),Z2922,Z4035⟩⟩,⟨⟨Z249,(R Z1283 u81 81),(R (R Z2219 u111 111) u123 123),Z3318⟩,⟨(R u12 Z584 12),(R Z1445 u76 76),Z2364,Z3620⟩,⟨Z937,Z1643,Z2681,Z3866⟩,⟨(R u82 Z1109 82),(R u98 Z1948 98),Z2966,Z4062⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1328 82),(R u12 Z2243 12),Z3432⟩,⟨(R u79 Z656 79),(R (R Z1496 u95 95) u125 125),(R u63 Z2388 63),Z3722⟩,⟨(R u18 Z971 18),(R (R Z1769 u33 33) u39 39),(R u119 Z2739 119),Z3901⟩,⟨(R u119 Z1159 119),Z2065,Z3004,(R (R Z4109 u39 39) u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
