import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1968181 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 126457260597382) (lf 9298240007368016167084)) (node (node (lf 17043571204103) (lf 16107044931) (lf 17043571204103) (lf 17043571204103)) (lf 96218677297294) (lf 62127843434513) (lf 66528238960728)) (node (lf 12282159251) (lf 101167352135830) (lf 51133398278219) (lf 3178821)) (node (lf 18144022421519) (lf 68723839311925) (lf 1044962122311188646) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 1876142) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 14564270217) (lf 16175136976)) (node (node (lf 720655664502898824) (lf 15704342618) (lf 720655664502898824) (lf 720655664502898824)) (lf 92487031301390908245950482) (lf 12470404363979179180050) (lf 68727262249052)) (node (lf 119307280490633) (lf 66524816023577) (lf 6241755165) (lf 3342675)) (node (lf 35736342732825) (lf 106115557073053) (lf 132506789404841) (lf 100066027552796))) (node (node (node (lf 900812294652502150) (lf 131953610063926) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 1679437) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 16913309820) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 16443416787) (lf 3227907)) (node (lf 50029859659795) (lf 136901614182553) (lf 5906235424) (lf 3277173)) (node (lf 105563922038928) (lf 35738154827808) (lf 59380809154602) (lf 1425438))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 3288702989) (lf 14832738445) (lf 139104664576213)) (node (lf 810733705035423890) (lf 16443220149) (lf 118761350283414) (lf 3162407)) (node (lf 3394471143134332141580) (lf 32438948806682) (lf 1908965) (lf 9664413712)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 68726792478765) (lf 1425571)))) (node (node (node (node (lf 1204363) (lf 16241680498) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 7047028807) (lf 1974385)) (node (node (lf 43432789794823) (lf 737358) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 5436416017) (lf 136905641238745)) (node (lf 48932092846103) (lf 35737953558581) (lf 50583642456138) (lf 3293509)) (node (lf 17594266599438) (lf 95509714816837451367415836) (lf 66528037642343) (lf 10201374744))) (node (node (node (lf 13355835527) (lf 16241770610) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 50033081294923) (lf 64329148555315)) (node (node (lf 936836693155233928) (lf 16912449626) (lf 936836693155233928) (lf 936836693155233928)) (lf 133602945179827) (lf 16309182611) (lf 139104664527069)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 139103053652125) (lf 3318163)) (node (lf 4362346525) (lf 139100905906333) (lf 136905372803273) (lf 10469621788))) (node (node (node (lf 5033287691) (lf 105565599039546) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 6241787981) (lf 66528306159701)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 14564368533) (lf 3326211)) (node (lf 50031738707987) (lf 9150418326558640242840) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 811043) (lf 12953551032) (lf 130307900137643) (lf 548894))) (node (node (node (lf 95118293049483) (lf 15369502784) (lf 95118293049483) (lf 95118293049483)) (lf 11611234445) (lf 44535523139599) (lf 139104933028021)) (node (lf 1237015) (lf 31339772796951) (lf 8120901705) (lf 3244331)) (node (lf 121508719730843) (lf 103366643826842) (lf 57731273482311) (lf 128652524994576)) (node (lf 1417385) (lf 1745101) (lf 110016824868412175078228012) (lf 12483584058)))) (node (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 14027399367) (lf 62129655578704)) (node (node (lf 79174434898054) (lf 15704342606) (lf 79174434898054) (lf 79174434898054)) (lf 1466419) (lf 132505178546321) (lf 136905574121656)) (node (lf 84122774184073) (lf 35737953558553) (lf 1810525) (lf 3342663)) (node (lf 18144022470673) (lf 139101174472891) (lf 66527500754985) (lf 131951596797976))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 1044936279962468488) (lf 58829174300683) (lf 63228495937586)) (node (node (lf 1812127763) (lf 15705350250) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 6241820755) (lf 139104597410012)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 138553297830044) (lf 3211625)) (node (lf 4362346513) (lf 9298023808194401632412) (lf 9150666052579048063176) (lf 126454307012636))) (node (node (node (lf 9597722763) (lf 12483076154) (lf 9597722763) (lf 9597722763)) (lf 6862972516324592599178) (lf 14027432139) (lf 68727597867093)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622771) (lf 9003002018649834406036) (lf 3211543)) (node (lf 102814874558611) (lf 33539064487979) (lf 1089997568963535010) (lf 9663922192)) (node (lf 1859747) (lf 106115490054304) (lf 129758144315562) (lf 1875998))) (node (node (node (lf 112711552868493) (lf 133053792796736) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 43985767284750) (lf 9150688575524852891828)) (node (lf 30238650327059) (lf 30790016974870) (lf 16711885013) (lf 3211569)) (node (lf 121508719730837) (lf 35738222026805) (lf 57181517430822) (lf 138548129792016)) (node (lf 1876141) (lf 1630279) (lf 132507057873069) (lf 639011)))) (node (node (node (node (lf 2617434119) (lf 1425475) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 14564335817) (lf 132507057856721)) (node (node (lf 88520417992841) (lf 16912449614) (lf 88520417992841) (lf 88520417992841)) (lf 32439284424723) (lf 131955422724240) (lf 2072701)) (node (lf 101715094462601) (lf 35737953542169) (lf 6241869853) (lf 3211601)) (node (lf 2214846489) (lf 139100906021037) (lf 108807751456828358694338600) (lf 10469228572))) (node (node (node (lf 92919001391241) (lf 12214640694) (lf 92919001391241) (lf 92919001391241)) (lf 10994520700901422022666) (lf 129206375243915) (lf 133605898215603)) (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 6863008549520194945170) (lf 5973385237) (lf 1139544861982818492)) (node (lf 32437673631771) (lf 136901614280857) (lf 5973352481) (lf 3244397)) (node (lf 106113677861009) (lf 35738222010417) (lf 9150666052578913616040) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 131953878499386) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 14832771277) (lf 112434676557187076642734132)) (node (node (lf 117108525670547) (lf 138554572243056) (lf 117108525670547) (lf 117108525670547)) (lf 12685090997) (lf 1777815) (lf 3227941)) (node (lf 102265051635850) (lf 270248416591036442) (lf 860261) (lf 100065222246416)) (node (lf 827433) (lf 811075) (lf 68727060930667) (lf 16241279006))) (node (node (node (lf 918828892453707914) (lf 737347) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745444006) (lf 5436465225) (lf 66528306077785)) (node (lf 10268893331) (lf 101717107957911) (lf 16711884953) (lf 3277107)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 128108608413863) (lf 10939990040)) (node (lf 56628540153895) (lf 12027736542807803314182) (lf 139104396091597) (lf 827427))))) (node (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 1646665) (lf 8855504637150434525356)) (node (node (lf 43431850270727) (lf 16241279043) (lf 43431850270727) (lf 43431850270727)) (lf 35737416605713) (lf 7583965261) (lf 66528238960696)) (node (lf 12282159239) (lf 101167352037526) (lf 51133398278171) (lf 3195205)) (node (lf 17044242358287) (lf 35738221912093) (lf 127558852591782) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 15436464230) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 15638012041) (lf 132506990739664)) (node (node (lf 7674566190327676371080) (lf 16107044954) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031319405306755432466) (lf 12470512450370236071954) (lf 68727262249020)) (node (lf 119309428007061) (lf 106115288719541) (lf 8389369885) (lf 3178841)) (node (lf 2214830105) (lf 139101174472877) (lf 136904835915977) (lf 102265050841116))) (node (node (node (lf 1138699) (lf 133053121708086) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 5436448843) (lf 133605831098546)) (node (node (lf 14161191059) (lf 128658296356966) (lf 14161191059) (lf 14161191059)) (lf 4094074931) (lf 14295916693) (lf 3260675)) (node (lf 32437673615371) (lf 7084382990303170461848) (lf 1859683) (lf 3309941)) (node (lf 319523) (lf 35737886392352) (lf 58830449360938) (lf 12214255646))) (node (node (node (lf 7453250302387237781643) (lf 12885540928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315267629) (lf 15906480269) (lf 139104664576181)) (node (lf 954862087250813074) (lf 16443154581) (lf 1777753) (lf 3211559)) (node (lf 88521223397525) (lf 103916399648939) (lf 1941733) (lf 9664503824)) (node (lf 1384611) (lf 1679561) (lf 68727060930637) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 5973352521) (lf 62129722695729)) (node (node (lf 9961593089371192508422) (lf 827470) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 62126769446929) (lf 7583965201) (lf 136905641238713)) (node (lf 2066179465188917542920) (lf 31339772813337) (lf 50583642456090) (lf 3342661)) (node (lf 17044175241230) (lf 106115557187765) (lf 62129454243913) (lf 15369175064))) (node (node (node (lf 11208417415) (lf 16644423800) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 58829174317131) (lf 63779392733266)) (node (node (lf 936836693155217544) (lf 15435874405) (lf 936836693155217544) (lf 936836693155217544)) (lf 102816485367955) (lf 133055135768722) (lf 139104664527037)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 138553297895628) (lf 3162467)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 136905372803241) (lf 10469720092))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 7315529805) (lf 66528306159669)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 16443482325) (lf 3350935)) (node (lf 50031738707979) (lf 9150449853405433495704) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 1368227) (lf 106115490054304) (lf 129207851638955) (lf 639006))) (node (node (node (lf 112711552835723) (lf 126456722931776) (lf 112711552835723) (lf 112711552835723)) (lf 15906218155) (lf 44535523106831) (lf 136905641074869)) (node (lf 17044108140563) (lf 31339772698647) (lf 5973286937) (lf 3309867)) (node (lf 103914654638229) (lf 103366643761306) (lf 57731273482279) (lf 131951059927056)) (node (lf 1482921) (lf 1876173) (lf 110016824881924623227781164) (lf 12885426211)))) (node (node (node (node (lf 1543626759) (lf 12215238710) (lf 1543626759) (lf 1543626759)) (lf 8486322024707362447522) (lf 14564270279) (lf 62129655578672)) (node (node (lf 95667109314694) (lf 16107044942) (lf 95667109314694) (lf 95667109314694)) (lf 32439284441139) (lf 131955422757064) (lf 136905573990584)) (node (lf 101715094462613) (lf 66524816023607) (lf 6241869909) (lf 3162443)) (node (lf 35736342749213) (lf 103916399665309) (lf 66528037642313) (lf 133051108442136))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 58829979607051) (lf 134706483716307)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 133603213631667) (lf 7852433491) (lf 139104597409980)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 6241853521) (lf 3309929)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 9150666052579048063144) (lf 128653330300956))) (node (node (node (lf 10403029131) (lf 15369453626) (lf 10403029131) (lf 10403029131)) (lf 8633859947400709554314) (lf 14832738507) (lf 68727597867061)) (node (node (lf 10182981059645553156114) (lf 138554169589866) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058227) (lf 1777875) (lf 3244315)) (node (lf 102814874558603) (lf 33539064487963) (lf 1089999767986790562) (lf 9663963152)) (node (lf 335907) (lf 581699) (lf 1062978719843958954) (lf 15435874334))) (node (node (node (lf 112711552966797) (lf 136352327729216) (lf 112711552966797) (lf 112711552966797)) (lf 1062952877763674252) (lf 43435675926542) (lf 9298262528114529304756)) (node (lf 30238650327047) (lf 30790016876566) (lf 14564368537) (lf 3244337)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 56631426072614) (lf 85772107743256)) (node (lf 1876149) (lf 56630151028807) (lf 139104127639757) (lf 1335374)))) (node (node (node (node (lf 4764917767) (lf 1425486) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 15638077641) (lf 132506990739664)) (node (node (lf 114908697059465) (lf 827482) (lf 114908697059465) (lf 114908697059465)) (lf 63225878470707) (lf 1728595) (lf 68727329366109)) (node (lf 101715631349909) (lf 66524816023605) (lf 68725718605853) (lf 3244369)) (node (lf 35736342749201) (lf 139100906021021) (lf 108807751488355205353373736) (lf 10469269532))) (node (node (node (lf 110511187435657) (lf 15369420854) (lf 110511187435657) (lf 110511187435657)) (lf 10994736873683535806474) (lf 13691871370) (lf 134156727894226)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 7852499029) (lf 3162371)) (node (lf 50029859676187) (lf 106115288604825) (lf 6174736464) (lf 3309933)) (node (lf 88521156264080) (lf 35738221944865) (lf 1925227) (lf 138548935098396))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 15906513101) (lf 139104933028083)) (node (node (lf 99516339658901) (lf 136355683172466) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 1728711) (lf 3260709)) (node (lf 102264984453258) (lf 32989308665898) (lf 893029) (lf 102264245534736)) (node (lf 434221) (lf 630857) (lf 62129722712141) (lf 16643981342))) (node (node (node (lf 1171471) (lf 1876035) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 62127843434569) (lf 66528306077753)) (node (lf 100615582834823) (lf 101717107859607) (lf 136903762026649) (lf 3309875)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 127008828350631) (lf 11678187544)) (node (lf 10846928731713944436742) (lf 15503794375) (lf 139104396091565) (lf 1876003))))) (node (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 5436416071) (lf 9298226494919463764140)) (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 5436448785) (lf 66528238829624)) (node (lf 819738705199775878) (lf 100617260679318) (lf 51133398212635) (lf 3227973)) (node (lf 17594266632214) (lf 68723839311917) (lf 127008761233574) (lf 10201186328))) (node (node (node (lf 10134610055) (lf 15704899690) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 8560262142083443769480) (lf 1990771)) (node (node (lf 936828446616682632) (lf 16241279066) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816619602099) (lf 16309199059) (lf 68727262117948)) (node (lf 119309428072601) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3211609)) (node (lf 35736342732817) (lf 139101174472861) (lf 136904835915945) (lf 105563585773596))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 129205167038635) (lf 6241755211) (lf 2007157)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 14832836821) (lf 3285391)) (node (lf 50029859659787) (lf 9150449853405433594024) (lf 63229100089443) (lf 3342709)) (node (lf 352291) (lf 106115557171361) (lf 130307900334283) (lf 12482723870))) (node (node (node (lf 86321394720907) (lf 12885639232) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 8707854109071898132620) (lf 134706483601589)) (node (lf 954862087519248530) (lf 1499191) (lf 8120901717) (lf 3309863)) (node (lf 121506840682651) (lf 102816351084699) (lf 2007269) (lf 15369109520)) (node (lf 1417379) (lf 1745097) (lf 68727060930605) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 7047094345) (lf 62129722499121)) (node (node (lf 96216999387275) (lf 1876046) (lf 96216999387275) (lf 96216999387275)) (lf 11215908654132547092496) (lf 101553901283135817486237712) (lf 136905641107641)) (node (lf 3246879176145877778452) (lf 66524279136309) (lf 50583642390554) (lf 3162439)) (node (lf 1318945) (lf 106115557187757) (lf 62129454243881) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 16912859260) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 58829979639883) (lf 63779392733234)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 1744981) (lf 139104664395965)) (node (lf 7969822190145161576596) (lf 136902151184567) (lf 121510263619740) (lf 3309923)) (node (lf 2214797329) (lf 9298023808194401697964) (lf 132506789159081) (lf 10469810204))) (node (node (node (lf 5033385995) (lf 12482887738) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 5436448781) (lf 68727329415253)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 14832803989) (lf 3244303)) (node (lf 85231410240267290920763402) (lf 9150449853405299277976) (lf 133606435250403) (lf 83572547584016)) (node (lf 1400995) (lf 12953551008) (lf 129758144512202) (lf 737310))) (node (node (node (lf 95118293082253) (lf 128655746220096) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 43985767317574) (lf 139104664330421)) (node (lf 17044108140551) (lf 252231819058266134) (lf 8120901657) (lf 3326251)) (node (lf 121508719763613) (lf 102816283967642) (lf 57181517660230) (lf 133050571571216)) (node (lf 1876137) (lf 1876181) (lf 139104396091627) (lf 12886237248)))) (node (node (node (node (lf 2617368583) (lf 12483674170) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 15638012103) (lf 62129655382064)) (node (node (lf 79724190736521) (lf 16241279054) (lf 79724190736521) (lf 79724190736521)) (lf 63225610018867) (lf 114912656949392) (lf 136904768684216)) (node (lf 88520954929289) (lf 66524279136297) (lf 6241869901) (lf 3293515)) (node (lf 2214846493) (lf 139100906021045) (lf 66528037642281) (lf 136349643374616))) (node (node (node (lf 92919001325703) (lf 12214452278) (lf 92919001325703) (lf 92919001325703)) (lf 58827831877675) (lf 99740291179273090748661770) (lf 134706483716275)) (node (node (lf 5570224147) (lf 16108003440) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 6241853525) (lf 139104597278908)) (node (lf 1269787) (lf 106115288703129) (lf 6241853473) (lf 3342697)) (node (lf 106113677893785) (lf 9298023808193998979228) (lf 8855486620552901755048) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 126456320278586) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 15906480331) (lf 112434528969722038816768052)) (node (node (lf 86321931657363) (lf 133057014022256) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 14564352151) (lf 3178789)) (node (lf 85772310036618) (lf 33539064422427) (lf 1876069) (lf 10939924496)) (node (lf 368675) (lf 614467) (lf 129207784521898) (lf 15704342558))) (node (node (node (lf 774704907479523466) (lf 138551351017536) (lf 774704907479523466) (lf 774704907479523466)) (lf 96218744414351) (lf 1712209) (lf 9298276040562678857908)) (node (lf 10256632912558071889926) (lf 30239925518358) (lf 16711885001) (lf 3309873)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 128108608643271) (lf 10200793112)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 139104127639725) (lf 737315)))) (node (node (node (node (lf 4765048839) (lf 1425498) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 14027399305) (lf 16175169768)) (node (node (lf 114909770817679) (lf 1876058) (lf 114909770817679) (lf 114909770817679)) (lf 63225610002451) (lf 63228026200147) (lf 68727329366077)) (node (lf 119307817394325) (lf 35737953443865) (lf 8389369941) (lf 3162451)) (node (lf 2214846481) (lf 106115557138589) (lf 136905372803303) (lf 10940022812))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 128656552321162) (lf 134156727894194)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 8929061900174174208146) (lf 14564368595) (lf 3187075)) (node (lf 50031738724379) (lf 136902151184553) (lf 6174736416) (lf 3342701)) (node (lf 105563922071704) (lf 35738154893360) (lf 59380809351242) (lf 286750))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 14027432077) (lf 136905641320661)) (node (node (lf 117108525703317) (lf 138554706460786) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 1728663) (lf 3309861)) (node (lf 1286173) (lf 32989308665882) (lf 958565) (lf 105562780467216)) (node (lf 827437) (lf 827465) (lf 62129722712109) (lf 16912449566))) (node (node (node (lf 17043571204107) (lf 15435874371) (lf 17043571204107) (lf 17043571204107)) (lf 11745443982) (lf 7583965263) (lf 66528305946681)) (node (lf 10268893319) (lf 100617327796375) (lf 136903761928345) (lf 3277117)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 127558852821190) (lf 100065759117336)) (node (lf 10847144904496058220550) (lf 13490512007) (lf 132507057627309) (lf 15435874339))))) (node (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 5973286983) (lf 9298240007367613317292)) (node (node (lf 43432789794827) (lf 16912449603) (lf 43432789794827) (lf 43432789794827)) (lf 35737416572945) (lf 7583965257) (lf 66527433523256)) (node (lf 1253401) (lf 1515577) (lf 50033349713947) (lf 3260741)) (node (lf 17594266632206) (lf 68723839311901) (lf 1908841) (lf 10201284632))) (node (node (node (lf 11208351879) (lf 16107552880) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 1663051) (lf 64329148555347)) (node (node (lf 936836693155233932) (lf 16643981402) (lf 936836693155233932) (lf 936836693155233932)) (lf 100617462112403) (lf 14295916691) (lf 68726725247036)) (node (lf 119309428007049) (lf 136901614297269) (lf 139103053717661) (lf 3244381)) (node (lf 2214830097) (lf 139100905971869) (lf 128108608430249) (lf 10469531676))) (node (node (node (lf 2885804043) (lf 138550679928886) (lf 2885804043) (lf 2885804043)) (lf 129204227498123) (lf 7315497035) (lf 68727597867123)) (node (node (lf 12013723795) (lf 133056342933606) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 16443449557) (lf 3293443)) (node (lf 50031738740763) (lf 9150449853405433594008) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 417827) (lf 106115490054304) (lf 130307900334251) (lf 12885426206))) (node (node (node (lf 95117487743115) (lf 12885729344) (lf 95117487743115) (lf 95117487743115)) (lf 12684992683) (lf 44535523139655) (lf 139104933028053)) (node (lf 954862087519273109) (lf 31339772796967) (lf 5973385241) (lf 3162411)) (node (lf 86322065875085) (lf 103366643826858) (lf 1892455) (lf 126453501706256)) (node (lf 1482915) (lf 1876169) (lf 110016382146554406048989228) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 16912449571) (lf 89070240874630) (lf 89070240874630)) (lf 127005875298439) (lf 7047159881) (lf 62129454063665)) (node (node (lf 96216999387271) (lf 15435874382) (lf 96216999387271) (lf 96216999387271)) (lf 11216124826914660876304) (lf 132505178579089) (lf 136905574121688)) (node (lf 3246879176145877778440) (lf 35737953558569) (lf 50033282596890) (lf 3211591)) (node (lf 18144022470681) (lf 106115557187741) (lf 66527500755017) (lf 128653061865496))) (node (node (node (lf 7305658333200028598407) (lf 102266795671606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 50033081278475) (lf 63779392602162)) (node (node (lf 1812111379) (lf 15704342629) (lf 1812111379) (lf 1812111379)) (lf 133602810945683) (lf 5973385299) (lf 139104127525053)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 138553297895580) (lf 3342691)) (node (lf 4362346521) (lf 9298023808194401697948) (lf 136904835670185) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 12482986042) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 7315628109) (lf 68727329415221)) (node (node (lf 14161436819) (lf 133056611369066) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 16443416725) (lf 3178773)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 1053968771944571042) (lf 85771570872336)) (node (lf 1466531) (lf 12953518240) (lf 129758144512170) (lf 827422))) (node (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 43985767317518) (lf 9298276040563618513076)) (node (lf 30238650343447) (lf 30790016974886) (lf 12691900403601361141784) (lf 3178801)) (node (lf 121506572181645) (lf 1548349) (lf 57181517660198) (lf 136349106503696)) (node (lf 1482925) (lf 125358554317000) (lf 132507057873101) (lf 1335363)))) (node (node (node (node (lf 4764852231) (lf 12886327360) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 13490512009) (lf 62129386946608)) (node (node (lf 88520417992845) (lf 16643981390) (lf 88520417992845) (lf 88520417992845)) (lf 63225878454323) (lf 131955422757008) (lf 1121530463204868280)) (node (lf 101715631349911) (lf 66524279136281) (lf 8389369947) (lf 3342667)) (node (lf 35736342749209) (lf 103916399599773) (lf 108807456308923179341512744) (lf 138548666662936))) (node (node (node (lf 110511187370119) (lf 12214550582) (lf 110511187370119) (lf 110511187370119)) (lf 58827831861259) (lf 99740291233316286277107722) (lf 134706483585203)) (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 133603213598867) (lf 7852466261) (lf 139104060407996)) (node (lf 17044376608787) (lf 136902151184565) (lf 6241787937) (lf 3178861)) (node (lf 106113677893777) (lf 1581121) (lf 9150634525732254580904) (lf 133051376877596))) (node (node (node (lf 10403045515) (lf 128655343566906) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 13758980237) (lf 112434676543674628493180980)) (node (node (lf 117108257235091) (lf 136355548954736) (lf 117108257235091) (lf 117108257235091)) (lf 16443154611) (lf 1777863) (lf 3195173)) (node (lf 102265051635858) (lf 32439015923739) (lf 827491) (lf 11678122000)) (node (lf 434211) (lf 680003) (lf 1941613) (lf 16107044894))) (node (node (node (lf 918828891648401546) (lf 639043) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218677297294) (lf 5436465229) (lf 2039929)) (node (lf 100615582834835) (lf 101717107957927) (lf 14564270233) (lf 3326257)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 128108608643239) (lf 10200834072)) (node (lf 1368103) (lf 12027628456416746422278) (lf 130307900154029) (lf 1335386)))) (node (node (node (node (lf 9597689991) (lf 1425509) (lf 9597689991) (lf 9597689991)) (lf 3288670217) (lf 15638143177) (lf 16175169744)) (node (node (lf 114909770817673) (lf 15435874394) (lf 114909770817673) (lf 114909770817673)) (lf 92484965266054652776169490) (lf 63228026183699) (lf 68727329235005)) (node (lf 101715094446217) (lf 66524816023593) (lf 8389369933) (lf 3277139)) (node (lf 4362346527) (lf 139101174472885) (lf 132506789404873) (lf 11678220316))) (node (node (node (lf 900812294115631238) (lf 128655075131446) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 15705137290) (lf 134156727763122)) (node (node (lf 10403094675) (lf 16912449637) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 14832804051) (lf 3195139)) (node (lf 32437673615379) (lf 136902151184537) (lf 6174670880) (lf 3285391)) (node (lf 105563922071696) (lf 35738154893344) (lf 59380809351210) (lf 1335326))) (node (node (node (lf 13624369291) (lf 138550948364346) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 15906611405) (lf 136905641320629)) (node (node (lf 117110136316053) (lf 138555109113976) (lf 117110136316053) (lf 117110136316053)) (lf 12685058197) (lf 1630359) (lf 3326245)) (node (lf 3394471143134332141588) (lf 32989308600346) (lf 1876195) (lf 9664315408)) (node (lf 827445) (lf 827469) (lf 68726792478797) (lf 1425443))) (node (node (node (lf 43431850270731) (lf 15704342595) (lf 43431850270731) (lf 43431850270731)) (lf 11745411214) (lf 5436465169) (lf 66527500640313)) (node (lf 12282175639) (lf 101167352135846) (lf 1117012018828214424) (lf 3350935)) (node (lf 18144022454287) (lf 35738221977629) (lf 127558852821158) (lf 102264782405656)) (node (lf 100617059377319) (lf 15503777927) (lf 139104127393965) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205a470c55b0bd1 0x11b2471c7570516 0xf642b648e588fa 0x10641f748e787a6) (w 0x23ae276878c91d3 0x13b43c848ed8b12 0x51c0c248ef91ae 0x23ae47588c891e3)) (q (w 0x15f2479c41909fd 0x13dc1f748f58a9a 0x23e60cf854091ef 0x1b7247dc5890d01) (w 0x23f60f087090e52 0x89418048ff87c2 0x240e11485b89203 0x1ce2482c46507dd))) (q (q (w 0xf842f487050e8e 0x3ec10483028bd3 0x242631985cc920f 0x1ed2485c2b306cd) (w 0x1f12486c8a30a32 0xc02487c7c10496 0x51c0c3491181ee 0x185a48ac19f1227)) (q (w 0xf0c2a089178cfe 0x73c15b800e9233 0x247618982ee9237 0x19d248fc3770779) (w 0x116c30e492185ba 0x8402049238c42 0x249e2088400924b 0x175c2ec861d1145)))) (q (q (q (w 0x9f402d85d09253 0x24b612085f11257 0x664497c0ef0311 0x24ce16882b89263) (w 0x24d6133826b0d65 0x67c49bc377077d 0x24ee2f6861a9273 0x15fa49ec59d0c39)) (q (w 0x13e434a493f8416 0x250e32d863e9283 0x251643a838f10bd 0x21224a3c33503e9) (w 0x25164a283a50736 0x25263e383a50fb9 0x3a3fbc7f7001d 0x1fb4007494b9022))) (q (q (w 0x1fa63f4800e8fdb 0x251a4a6c3a30799 0x13cc47b49478676 0x253e105827891ef) (w 0x55e0ac800902ad 0x1ac20acc29106b9 0x3a4a8c5630aca 0x8fc13e47e58fca)) (q (w 0x2556105830492a7 0x7d24abc4f90d25 0x20444a349598452 0x256e1c683911182) (w 0x1b6c15186c50df1 0x257638083e08d8b 0x257e0e681cf06cd 0x25862b185650d65))))) (q (q (q (q (w 0x7d24afc95f128e 0x257c408c8c11022 0x1b7a4b1c3350676 0x23f2365c1e10d96) (w 0xa02164c3e10592 0xbdc00786df80ae 0x8f41b583670196 0x259632d869291fb)) (q (w 0x25624b3c38d0791 0x1a4c34a85650cbe 0x159431e49598396 0xd9a4b5c55f12d3) (w 0x25be1b4896d80ba 0x17424b8c24b04f1 0x196c31e49738496 0x25de2a685ce92eb))) (q (q (w 0x1a3a4bcc20b04fd 0x16842c1497b8cb6 0x82c2c1497d8406 0xddc1ba87ba92ff) (w 0x260e12482809303 0x1b7e12486df06d5 0x3a4c2c7e1001d 0x15143ea47f38fe6)) (q (w 0xb5407249878fb2 0x157c2b2863a9313 0x2636124827c9317 0x5ea493c9270c41) (w 0x8524c7c5290752 0x8a431042158396 0x187420d85b69323 0x7fc13f49938c3e)))) (q (q (q (w 0x15842b28690932b 0x3dc1588300932f 0x106420f86209333 0x99c13785d09337) (w 0x158c22d8606933b 0xd2c0f58346933f 0x7a40f78348868f 0x26861c683cc8697)) (q (w 0xd124d1c5d70c39 0x23524d2c1e903de 0x158c30249a78c3e 0xb4416c83689353) (w 0x26b63a486ba9357 0x26be0f080010daa 0x1a124d8c6490d09 0x191c3ed49b389da))) (q (q (w 0x132626480e4936b 0x24dac9b50fb9 0x1e5235dc6bd0d76 0x84a35ec3110626) (w 0xecc1e442138396 0x205a1d9c1e903d6 0x1dd24dbc8130626 0x17643eb49b9862e)) (q (w 0x26f632386a49377 0x15424dfc3171365 0x218a2a8c1d10abe 0x17c2ea49c186ee) (w 0x15ac17749c380ba 0x16402d85d4938b 0x272618983c2938f 0x1ac24e5c5ed0b9d)))))) (q (q (q (q (q (w 0xb413f49cd8c8a 0x2746125827c939f 0x274e322836f0d69 0x1f1a4eac5ed0d61) (w 0xa6c31849d78626 0x276e263867093b3 0x1ad24eec1f704f1 0x278628889df8c8a)) (q (w 0x9f24f1c26b04f9 0xac13f49e584ce 0x27a61cf86b493cf 0xf224f5c29b06b9) (w 0x175c35b49ed8652 0x27c6210823093df 0x1ada4f9c5d70c35 0x1d2438e49f58996))) (q (q (w 0x1d24389471d8e02 0x27de32388988e27 0x8c24fcc3910d69 0x209a4fdc417082a) (w 0x176435349fd91c6 0x280618b887293ff 0x1e92501c5d90c29 0x13141f74a0586fa)) (q (w 0x28262eb861e940f 0xfba505c1e90699 0xb743394a0d897e 0x21b2507c68f0d2a) (w 0xd0a508c86b0a8a 0x8b42da4a1385a2 0x85250ac68f0d26 0xc1450bc301044a)))) (q (q (q (w 0x1de63bc800e9433 0x286e1e782d90799 0xf8400089ad0e01 0xae416983ca8e03) (w 0xa644d749ad9266 0xb8433a4a1d8526 0x78c0074a1f8d5a 0x28862a1863c83c7)) (q (w 0xdb2511c2b30609 0xdbc35b4a258566 0x28a626386b0944f 0xfba2a7c55f0a9d) (w 0x14c201ec1ed007a 0x1502297c52f07d2 0x8940fa45318916 0xc0418282d9048a))) (q (q (w 0x28ae159836906da 0x1a3a516c4cb0c75 0x1a4a517c5af09ea 0x20b2518c68f045a) (w 0x1b140f04a338d6a 0x404081800e8d8b 0x28de1598642946b 0x1a1251cc2a70601)) (q (w 0x145c2844a3b8c8e 0x10a42178700947b 0x29062a6863a947f 0x1812521c387077d) (w 0xd5c318460588be 0x11f42374a458b86 0x29262ec85bc948f 0xf2a525c59d0c41))))) (q (q (q (q (w 0x51c2864a4d836a 0x29462c38620949f 0x1432529c3210d0e 0x170a52ac42d0276) (w 0x8fc0fa4a57885a 0x29661068203001e 0x266c30e85fd07dd 0xb5c170836694b7)) (q (w 0x297e042818694bb 0x1a1a530c1390309 0x102531c58909da 0x299605580a7003e) (w 0x1c5a533c5170a19 0x421a86c90dfe 0x29a6159863c8e2f 0x29ae2c584870c21))) (q (q (w 0x7d4536c5f10b71 0x29b2537c6650cba 0xaa417b81f50d26 0x29bc31d863d097a) (w 0x1842536c22907de 0x167c4138a6f88fa 0x161c114821114da 0x20843f0857d0b0a)) (q (w 0xefa536c5d70a9a 0x145c3504a71831a 0x1914330882d14e7 0xfec31d83ef14eb) (w 0x206c40e8a6d09b6 0x17542e784390bae 0xae2536c54d1042 0x18ec321824f0cca)))) (q (q (q (w 0x243f0854d14da 0x1384279877a94ef 0x43a53cc0e901de 0x29e43bd84ed062e) (w 0x7d253dc8130f82 0x171c332806300ce 0xbc253ec6430c7e 0x26dc53e8a7f8522)) (q (w 0x2143ab8039079e 0x204c41087e100f6 0x13cc27081150312 0x29e4018881b14f6) (w 0x204c53b84010f82 0x67c1e788168063 0xc63e08031031a 0x4564a3899d0799))) (q (q (w 0x131c53dca7f0c7d 0x1f0408280ef09c2 0x204c3bd83170012 0x29fe09d818494fb) (w 0x2a0e06e8a818f3e 0x65409980dd0f3d 0x6cc5404a85831a 0x2a0e5428a830266)) (q (w 0x1940ba84cb14f5 0x45440b819f1502 0x2a0c1838113022e 0x29ee40988210fc2) (w 0x13cc27081190061 0xc653b840114fa 0x1d5c042819d0311 0x138453c803114f6))))))) (q (q (q (q (q (q (w 0x29f440984f30f82 0x206c53b8401103a 0x46604281888063 0x285416885f103e9) (w 0x18fc27886931462 0x20843f08a7b8cba 0x29f4018882a94fb 0xdb440a403194ee)) (q (w 0x1dec08a83ce94fb 0x6340cf8199102e 0x1f843e08a79030a 0x6643e04a819042) (w 0x4d454088129507 0xc653b84010062 0x29de32e8a4114f5 0x1ec3cf806500c5))) (q (q (w 0x297c0c385190eae 0x18ec0a385c70a7a 0x138451584c7102a 0x20743e088210fc2) (w 0x93c5124a2b9036 0x13842718a2a94f7 0x20540a3818501d2 0x28ae40e8a7b0f82)) (q (w 0x1dec07f84f309c1 0x1004515819914f7 0x15fa515c7c10062 0x7d430382070b42) (w 0x18ec12386650cc2 0x20843f0854d14da 0x11e42a04a6d87d2 0x145438583e11503)))) (q (q (q (w 0x4364853d0dfe 0x13cc3bd80ed01d6 0x206407484e109c6 0x1f04256881f0fbe) (w 0x14f2543c81d1036 0x2a1c0c24a8989da 0x29ea543c1350f82 0x10045158a871506)) (q (w 0xc60188a6d0086 0x17b42a0847d104d 0x28ae29e8517105a 0x146c1b7817b0f3d) (w 0x132c41686a10d46 0x18ec3228661099e 0x15402f85c5103a 0x29da018c5d70062))) (q (q (w 0xdb2536c7e11042 0x29de48d86430b8e 0x29ee27980f909c1 0x61440a813514ed) (w 0x29ec3bd819911e2 0x1f04200881d14f2 0x29de3f08031001e 0x175448d826b04a1)) (q (w 0x10042704a798c86 0x18fc2638a3514f7 0x153453b8813056a 0x1f84018800f14f2) (w 0xc61f480310876 0x20b453bc39b0f3d 0x28cc53cc5170a32 0xcbc1814a338a2e))))) (q (q (q (q (w 0x145c29e4a87840a 0x2a3619583ce9517 0x2932519c5111465 0x2a3440b4a8f871e) (w 0x6340cc819f0ef6 0x28ac40e4a918f82 0x124c05287569527 0x61c2f88271010a)) (q (w 0x2054154814703ea 0xa45438a23060a 0x13843bd8023005a 0x2a4454984e309da) (w 0xfa441087e1146a 0x1f0440d80310006 0x4545424a35903a 0x1d5c40b84f30066))) (q (q (w 0x6640ce819f0ef6 0x1f0441087e1031a 0x2a40d98078822b 0x209c3ab85f1014a) (w 0x14fc23a847d08fe 0x37c0974a859466 0x18fc54282b91266 0x1384011802914ea)) (q (w 0x138c276877b01fa 0x207451a81151456 0xc1f485d70fc2 0x8e40d8031000a) (w 0x1dea018c70b07c1 0xe9452640df825a 0x29b4011882a822b 0x18ec53a881c8047)))) (q (q (q (w 0x8e2eb80230b8a 0x209c515c5890ad9 0x29b607f877a946b 0xddc53ac1af077d) (w 0x2a1e127891a950b 0x2a4615c800904a1 0x205a4a3c947079d 0x6bc29e4a9394a6)) (q (w 0x2a5e1838682952b 0xf3a54cc37d06b9 0x67c3e04a9b845a 0x2a7e32286a0953b) (w 0x14ea550c82d0c76 0x2a8e4108a1509c6 0x2a9641585890c21 0x18d440d847d1546))) (q (q (w 0x145c41188271542 0x17cc2f785d7105a 0x2a86410802307de 0x145c5508a9f0c7d) (w 0xfbc2f9882d0bae 0x2a8640e88210046 0xb41038a871521 0x19d42d2857d0afe)) (q (w 0x190c2ea82d703ea 0x17dc550854d0c76 0x8c1f784550be6 0x1f02011c8210fc2) (w 0x2a92548c757033a 0x145c3508645142a 0xfbc23e85f3105a 0x1294269881b103a)))))) (q (q (q (q (q (w 0x208c01185d71042 0x191450a4aa1904e 0x2a961e688169547 0x1d0a553c18d033e) (w 0xf8432b87090e52 0x1a0434384830596 0x2aa62c48a6b0c22 0x66440b89470ef5)) (q (w 0x20843f0818d033e 0x17bc25283ee928f 0x8c4108aa11557 0x32606483009543) (w 0x15fc556c2250d29 0x161c5374aaf8b4a 0x136c2be881b1563 0x2ad6103857e9567))) (q (q (w 0x1c141f04ab78b4a 0x15342eb8ab28e0b 0x2a8601188271542 0x240e2be89030b09) (w 0x1a3a559c2e106d1 0x2aac5504ab98b3a 0x1ac2011c0231042 0xfc42704aa18cb6)) (q (w 0x2aee19f83ce9557 0x6640cf877b102e 0x2af628b853f031a 0x1e7c27181950a79) (w 0x2a842948a150a22 0x11f455e882d0cb6 0x8c3e0881b103a 0x2afe413882107de)))) (q (q (q (w 0x16d2051c0330145 0x2b0e34a8ac18452 0x2b1632f82a90c7d 0x14ea563c70907c1) (w 0x150c31d4ac988fa 0x190c16b86749597 0x14444e64acd8c76 0xa324e6c53b11f6)) (q (w 0x67c0ce85e50436 0x14fc30886170ade 0x1c2439486f5159f 0x150c27484e507c2) (w 0x1a6428b8acd1592 0x1624410881f1032 0x1c2623e87c11056 0x1394568c2630bd1))) (q (q (w 0x2734308861709d2 0x20b42c4881f1032 0x1104413847d139b 0x207438485bb1046) (w 0x209c41584411036 0xfbc0118abf1046 0x123c30f47099042 0x2b4e23a861e957f)) (q (w 0x2142374ad5957a 0x2b6628b853e95af 0x51c09d8a771029 0x20b435b818714ef) (w 0x1f040ce808515b2 0x1164247881b0eae 0xfbc011861f08ea 0xf82384c7091042))))) (q (q (q (q (w 0x1c2440e471d8e3a 0x28540118ad48e13 0x197427887c11042 0x109c5274ad58e12) (w 0x14441cc899d102a 0x1f040118aa10d66 0x18fc34982d103ea 0x1c2432e84f11462)) (q (w 0x20b256dc8210fc2 0x2b5640e8adb15aa 0x208a56dc8fb104d 0x2b6c4114a35946a) (w 0x2b762f1861095b7 0x10ea56fc0dd09a1 0x173c2e68ae180c2 0x2b9623e8adc95c7))) (q (q (w 0x205c4db832114d9 0x2b9e358882c94db 0xf82574c5110a2e 0x1bfc308870b0bc6) (w 0x2b2456784070dee 0x207c40c8517146a 0x209c23e88230b12 0xfc407484e08def)) (q (w 0x2b3e0ca853e8e17 0x1ac429385110f3e 0x209c23e86f7105a 0x7a44c94aeb895a) (w 0x2bbe410894715db 0x20b435885110a7d 0x187c23a8aef15b2 0x2bae3e0882b15d6)))) (q (q (q (w 0x2b6237bc6f70f81 0x1bdc30f8aef08ea 0x150c5758661105a 0x1f0440d881d15c6) (w 0xfa42568ad51056 0xd6a37bc0230e12 0xe3c1b447098522 0x2bae11683c895ab)) (q (w 0x2bbe1b1826704a1 0x17344bb83e915c1 0x2b8637b80230a9a 0x205c578c37706b5) (w 0x7d412283c9102a 0x20843f085a50d16 0x2bce16b82910466 0x3c55782b50421))) (q (q (w 0x15f42bf802d09ae 0x1adc4168acd15e6 0x190c0308aef0c76 0xfbc22987e112ee) (w 0x15342e6882115c2 0x186a37bc6f70046 0xac17f47e18b3a 0x17c21d4ae18602)) (q (w 0x2bce196869295df 0x2622492c2271249 0x7442a749898182 0xaf60e782bc8a9f) (w 0x19c2108c1cb0421 0x159433946718aca 0x154e0e885528ce7 0x94215dc1cf0575)))))))) (q (q (q (q (q (q (q (w 0x73412a4251839a 0x94e0e6825284ab 0x19ba10bc1cb042d 0x73c15c466f8aca) (w 0x24862b289208573 0x180a33ac5650ce9 0x15842d946038ac6 0x16c62b085b08b67)) (q (w 0x16e22dac5610b69 0x158c30345b98ac2 0x18062b186008c0f 0x24ca2dbc5610b6d) (w 0xedc4fe4933839e 0x276e2b289da93fb 0x8ea50fc4cb143d 0x15642cb423b838a))) (q (q (w 0x195e2ae86568b2f 0x10da1fcc3d307f1 0xf5421a443787aa 0x16662ac8598886b) (w 0x19622cdc5590b35 0x157432a46598aba 0xa8e0e382a28cab 0xa7a150c1c70541)) (q (w 0x70c0fd429f838e 0x17ae2ad85ea83f7 0x12822f3c55b0bcd 0xf5c25144a187ae) (w 0x8e60e282388947 0xfda0fec1c303f9 0x7242a443f787a6 0x151e0e485468a93)))) (q (q (q (w 0x263a2a5c1c90a95 0x256c4b1498f80e6 0x258e0e789ac92b7 0x1c5a4d6c1cd14b1) (w 0xf5451f471787aa 0x23f60f288fc947f 0x2363c6c70001 0x1afc00046c98d92)) (q (w 0x1b0636080008d7f 0x782000c6c30001 0x1b5c0f046c38daa 0x1b5e36c81e08dab) (w 0x78236cc6db03c1 0x1c0c1f041e18dba 0xf8638383e08db7 0x1c3236ec7490e55))) (q (q (w 0x1d2437047038e92 0x1b9e3a486e68dc3 0x1b5235fc74b0d7d 0x1d2c36d46d58e96) (w 0x1b063a386c08db7 0x1c1236bc7470dad 0x1cfc00047058e8e 0x1b6639f86d88003)) (q (w 0x1c521f0c73f07c1 0x1ca436347078e52 0x1c363948ac68d8f 0x1b22376c6ff0dd9) (w 0x72c00746c98dfe 0x79e0f3800e8397 0x3a0e8c1d1001d 0x73c00741cd839a))))) (q (q (q (q (w 0x7960f2800e839f 0x3a37fc7ef001d 0x202400747158f7e 0x1cae402800e8e53) (w 0x3a39fc79d001d 0x20040074747901a 0x3e3aa800e8e93 0x7d2003c00703e9)) (q (w 0x340fa400b8016 0x7d61ec8548801b 0x152a2a3c3d90a8d 0x155c0fa454987b2) (w 0x151e2ab854683eb 0x154a2a4c5570a91 0x159450f454b8abe 0x1d2e1c8895e8aa7))) (q (q (w 0x18823aac19d14bd 0x187c4d481e90b6e 0x1efe09e8a988f3b 0x18ea3f7c2f91265) (w 0xee434148018a9e 0x73a309c6130d46 0xefa402c00b000e 0x4f43cf480986ea)) (q (w 0x257e2168508901b 0x187a50fc45f0c3d 0x164447f4a598bf2 0x1741294a998b1e) (w 0xda402e8154958f 0xda4133825295eb 0x1b1c37d425386da 0x28b625f8a2c95ef)))) (q (q (q (w 0x2be631e84c10c85 0x2bee4128a49104d 0x1ad457ec26f0c05 0x2c061c286ca95ff) (w 0x2c0e1be851b0d4d 0x2ae2582c3f11205 0xe841e64b078cba 0x2c2e28d8a549613)) (q (w 0x16f2565c49b1595 0x19d431f4b0d8a86 0x2c4611086ca961f 0x2c00680071309) (w 0x2c5624d863e9627 0x288c18082070699 0x214240846e962f 0x28861488a209633))) (q (q (w 0xf324c2c3ff1309 0xfd42384b1b86de 0x127c51f40838106 0x2c7e285850d163b) (w 0x1a82590c3f108d9 0xcf45894b238bae 0x187a592c821066e 0x133c0bb4b278be2)) (q (w 0x29dc09d86b50f3e 0xe6c35a4b29826a 0x2cb613586069657 0xc8406f4b2f8baa) (w 0x37e40b830714da 0x1cca598c0270395 0x1c3439d47338e1a 0x2cd61328b338bce)))))) (q (q (q (q (q (w 0x2cde36a87310b2d 0x23fa59cc1850f81 0x184259dc5e50bc6 0xb645894b3d8bb2) (w 0x1a4c35886b50bea 0x2cfe41086671462 0x199c57fcaff0d61 0xc1c32286929683)) (q (w 0xddc1e04b438d4a 0x4ec28d850a968b 0x19143238ae6968f 0x2d2617086b695cf) (w 0x1ac435b82e10ce1 0x1ad40118afc9697 0xfbc330851115d2 0x20a429d8afd9042))) (q (q (w 0xfe25a6c82708fa 0x5c36d8b4f8e1e 0x1a04472846f0b26 0x207c2898b5188fa) (w 0x159c22088271032 0x2074216882b15b6 0x2d34413847d0a76 0x10e44c24b53903a)) (q (w 0x153425485cd1206 0x2d4c41280230dee 0x20a4415882115b6 0x261640d881d169a) (w 0x10b4053807b08dd 0x1854412881713fa 0x118c2f9845b074a 0x2ba435a879f0bae)))) (q (q (q (w 0x11f429d85110a32 0x261432289fd904e 0x261640e881b169a 0x173a5a6c4750c35) (w 0x18cc53c83a904a2 0x146457486b70f3e 0x109c2844b538a22 0x16f412e85ea96ab)) (q (w 0x18725acc5c316af 0x175c5864b5b8bf2 0x19842528ae90c76 0x20845ad8b5d87de) (w 0x150c330863a96bf 0x175c2fc85bd07de 0x14ec24d84750c36 0x1a042c38b5f0a12))) (q (q (w 0x2c4a5afc42d1042 0x168430e4b139042 0x198c1d48b1316c3 0x14442fc8ae90d6e) (w 0x2d745b1c5190f3e 0x116430f4b5d9042 0x2d9e2fc86b116cb 0x128a5b4cad30a75)) (q (w 0x175c2de471d8e3a 0x2d7e5af882896d7 0x2d4c31984390b99 0x11644ea4b5395d2) (w 0x17325b6c6330c3e 0x2d4c5b68b5596aa 0x1bdc24d84a507de 0x20845af88250046))))) (q (q (q (q (w 0x20025afc8291056 0xfbc21684a516ba 0x2ba44ea85f9104a 0x2da2400c8210a22) (w 0x20942a1842d16d6 0xfbc25286f70c76 0x2d7c322880116ce 0x207440d8821130a)) (q (w 0x1ada400c829105a 0xfe24c2c51114f2 0x11bc47283f9802e 0x9641af4a7988fa) (w 0x1ad40f0881506de 0x207c322864b1466 0x18aa519c5110fbe 0x14142a38a330a02))) (q (q (w 0x1c3c3968a79085a 0x16542c986db0e1a 0x207c30886150b12 0x11f428985151032) (w 0x1a141d280de9467 0x2d2c57386b7099e 0x28cc2eb8ae795d2 0x1e7c288882b0c4a)) (q (w 0x7dc2bf4b5f8a32 0x11c044870096d7 0xfc4236847308f2 0x189c34085870afa) (w 0x1f04594850f093e 0x17041f785451046 0x20842eb85f90b7a 0x10b43ef8819103e)))) (q (q (q (w 0x2db631285bb0a96 0x1444415862515cd 0x2092573c5190f3e 0x2b9c5b6c5ed16da) (w 0x144c28a85111056 0x2b9e40d8b5f104e 0x1a1434082230b2d 0x1ce45ac85450c4e)) (q (w 0x127436d87050e62 0x187a2cbc42d12be 0x165c41286278bda 0x14ec23a847908ee) (w 0x209c4168819103e 0x2b9c398c82b1592 0x16f2573c82d1036 0x17b4412842d0a8a))) (q (q (w 0x2b9c4004b5f8bae 0xefc40b4801903a 0xdbc1d280df15cf 0x2ba45a586b7099e) (w 0x14643cf85111056 0x11b42a283f881bf 0x209421685bd08de 0x175c51988270bda)) (q (w 0x1c3c415862501be 0x145429a85330db6 0x13942748819103e 0x1b243884b6f9056) (w 0x127c0258b71802e 0x1434472846f14f2 0x11f4216895f0b82 0x127c0228b7096e7))))))) (q (q (q (q (q (q (w 0x1434472846f14f2 0x62a5b8c47d0a12 0x1f0404484710036 0x18ac24f8507147e) (w 0x10a4386872d0a8e 0x19e42c48b7316e2 0x1f7c40c881f0c22 0x6e23e84e509d2)) (q (w 0x62e293852907dd 0x205c1d28b738d6e 0x20840ca819f0f3e 0x6c2eb8b758f82) (w 0x1e7a5bbc47d0a7e 0x1f0452a8b290a4e 0xfbc412842d0a1a 0x2ca641085f90bda))) (q (q (w 0x2dd45bccad30a7d 0x206c5bb88271652 0x29dc5b9879e9653 0x14343e088210276) (w 0x206c5b78b2896e7 0x1f02594c82b103a 0x11bc29f8b7782fe 0x20945bdc42d0a1a)) (q (w 0x14fa5bec47d0046 0x126c5aa4b7f96ea 0x2dfa5c0c6f70a9a 0x2e0e40e847d16fa) (w 0x1294586cb0d0c75 0x20941f7842d0cc2 0x20842eb80230bf2 0x2dfc29c8b78970b)))) (q (q (q (w 0x2e0c413881b170a 0x2ca4414881d1036 0x15a43084b83905a 0x2e162de8a7911ca) (w 0x175c0118825085a 0x2d4c37b4b8789d2 0x2e264148afd16a7 0x17741df831b03c1)) (q (w 0x2e24412842d170a 0xea458988170432 0x1adc331836f074a 0x1f7c4138b8715d2) (w 0x14cc29a85111052 0x1b6c38785190f3e 0x206440f85150e1a 0x2b7a5c4c4e909ca))) (q (q (w 0x2d4a5c5c661094a 0x8bc0984b538bf2 0xefc1838b5b14da 0x2ba43318b1306de) (w 0x1adc1d288170752 0x14643cf85110bf2 0x1e7c5c48b8b07de 0x2e0c28885350a32)) (q (w 0x13b43bd8b291052 0x206c41588211002 0x2b22400c82d103a 0x1cf2594c82709c6) (w 0x28cc415473d8d96 0x2d2a519c81b104e 0x28cc2eb8ae9098e 0x2d42519c5110c4a))))) (q (q (q (q (w 0x207c4fe8aa90c8a 0x10b4413882d1032 0x20ac2eb8023104a 0x8cc4bb4aa99052) (w 0x10b4282882506be 0x145440c881f16a2 0xdbc56d85670a26 0x2ba435b88150c8a)) (q (w 0x20a457e8aa9130a 0x144428a85131466 0x206c41588271652 0x1cc2519c4e3105a) (w 0x1314514473189c6 0x12f42168b0c9453 0x17e441283ef0cc2 0x2aa641085d70046))) (q (q (w 0x2aa42718b750a79 0x20b440d87311052 0x1cc640e88011466 0x18945b68a291695) (w 0x206a56dc4e31056 0x20b4414881d1552 0xc0411a87089553 0x1a042c7870d03c2)) (q (w 0xc1c4db831b14da 0x86441188250d0a 0x2c4c5b18b53102e 0xfbc1b783a9074a) (w 0x1adc40a86450cc6 0x2aa44c28ae91452 0x14643cf8adb1052 0x1cc428885150a26)))) (q (q (q (w 0x208440084e31466 0x20ac3ef8819103e 0x163e416881d1036 0xfe2384ca450a1d) (w 0x1b6c237846d0e1e 0x1dea398c4e90a66 0x11dc2cb4801835e 0x1a822cbc53b08f2)) (q (w 0x8c4148a338c8e 0x8743414a458bae 0x151a554c5950c2e 0xb1c31686830b12) (w 0x1cb455481e10586 0x1a942f285e30e1a 0x2b2427484e50d42 0xbc256dc47d0c8e))) (q (q (w 0x78405880b7061a 0xfd410d81fb147e 0x185c51a856f0bca 0x1cb42c485490c22) (w 0x1b6c38688230dc6 0x13942148b810a16 0x11f45648a3d09d2 0x20a437b849b148a)) (q (w 0x1f7c28b882715b6 0x2916412881f1032 0x20aa57ec4db1205 0x17643504a45948a) (w 0x145c3238adb161b 0x1a14280873095b7 0x151c325831b0c56 0xa14386872d03c2)))))) (q (q (q (q (q (w 0x18542c485950b26 0x144c28a847d0c22 0x20ac56d858e9653 0x2d4640f88190fbe) (w 0x6cc40b88e31231 0x13b43cf877b036a 0x63429f85410a32 0x1acc19a867091c7)) (q (w 0x67c40b83a5149a 0x2d4e5a5852d0f82 0xf941f1882d0c4a 0x175c41584ed0ef6) (w 0x207c40c87df15b6 0x11f429f88e316a2 0x6e4158ac90036 0x1f7c56d8b6f1059))) (q (q (w 0x11f4471881f1032 0x2d6e271801b1056 0x205c5b6c3a50799 0x18945a585d71652) (w 0x11f44718b5107ca 0x6c28c879f0a22 0x1f7c4158adb105a 0x78256dc81f1032)) (q (w 0x15bc30b864b0436 0x17742c4854511f6 0x10b423e8b8514f2 0x1c343878b5b15b6) (w 0x6c28a85130db6 0x11f44718b510806 0x20ac3ef8819103e 0xf8c1f28b528037)))) (q (q (q (w 0x1dec416858f0bda 0x2a5a2eec82b09da 0x205c30e83d10b0e 0x2a745524a79833e) (w 0xdbc53c87c0952f 0x191c35086a50bae 0x177641586250bba 0x179a53cc5ed16f1)) (q (w 0x99635086a504ca 0x1ce453c882d0c8e 0x177429f84770e0a 0x13a44138819103e) (w 0x1776412882b09ca 0x179e0c38013163d 0x1e7c3e0813b030a 0x14fc23f87570366))) (q (q (w 0x2a963ef881f031a 0x2b6e1fd859f0af9 0x2b6c411854516b1 0x16ec2a588270b1e) (w 0x2243644b1f8c4a 0x191c50486a09653 0x20ac2168827163e 0x11d423b87050e72)) (q (w 0x1dec55285dd16f6 0x207c27484e509da 0x1776415801b1032 0x1ce641685ed16d1) (w 0x1a04350858713e5 0x14ec23a87390c8e 0x88c2f081e08e73 0x1a0435086a5058e))))) (q (q (q (q (w 0x12743238a3b0e1a 0x1ce4412895f0b2e 0x177429d847908ee 0x20ac3ef8819103e) (w 0x1f02111c01b104e 0x179c4784597928e 0x2db43cf45dd828e 0x6340d781a3102e)) (q (w 0x209421687308bc3 0x206440f85ed16be 0x145c41685130a2a 0x205c04289148bcf) (w 0x6d440a87570f82 0x20b406f89850366 0x138c28c879f0a2e 0x20ac276877b0a6a))) (q (q (w 0x88c41586250bce 0x1dea06fc01b104e 0x1d5c0d981b71526 0x6342a0847508fe) (w 0x152c4118adb0b1e 0x20b431285ed16be 0xe9440b45e79056 0x20b40c68a97153a)) (q (w 0x163c1f28b4a8e73 0x150423f87570366 0x150239cc82d0e72 0x1ce43bd85e115a6) (w 0x144441686250bce 0x88c28b85190f3e 0x6e06f801b104e 0x153406fc3fb0af9)))) (q (q (q (w 0x161c2c488230447 0x11f45bd88250c22 0x1ce62eb8b7d0bcf 0x2a9c2148a770a19) (w 0x153441187c1139a 0x14fc5bd8825105a 0xf8c571882708fa 0x2dec47188250b1e)) (q (w 0x20a4413873908fa 0x1a0a39cc82b0036 0x7ec0f08653061a 0xfd42b786170436) (w 0x207c4118a350b12 0x2b8a0fdc8270fbe 0x1cb42a481fb0a9a 0x178c36d870d0dc6))) (q (q (w 0xf8c2f385d70bca 0x207c5bd8825148a 0x20a427284e91032 0x209c23e882b0036) (w 0xf8c57141fb8e72 0x1b8e21688248bcf 0x1f040a0871f0945 0x2dec23b850d07c2)) (q (w 0x206440f842d12be 0x27362a68ada8e73 0x299c251c0b90945 0x15242b68467147a) (w 0xf84386871f0e5a 0x19e42cb853f08ee 0x175c40c881f0d42 0x208c2f6882d0be2))))))))) (q (q (q (q (q (q (q (q (w 0x1ce44128023139a 0x165e41484e909ca 0x12941f7848f1521 0x28d641086f70c3e) (w 0x291630f841b0c39 0x20944148b79146a 0x165c27484e50e72 0x7ee415801b03f6)) (q (w 0x14222cbc9cd0045 0x11b2251ca670946 0x2e021fcc46f07f2 0x2b2239cc54d0bce) (w 0x29442b649cd83f6 0x1cb4251854908ce 0x11dc1f0870d0e3e 0x1a8429d865108ea))) (q (q (w 0x8c41688230806 0x207c2dd85ed0b2e 0x128e2eb88291032 0xfbc35085f91059) (w 0x175c41084ad0966 0x15a45bb84728e3f 0x1c7c3408adb1046 0x11e423b871d0966)) (q (w 0x16f429d80b90a86 0x10b44af853d0a1a 0x207c2eb84a3104a 0x20ac0fd8b691032) (w 0x7ee4e688270036 0x2092251c54d1599 0x1cc41fd842d11ea 0x18442c385891046)))) (q (q (q (w 0x1b6c3878533170e 0x145440c881f09d2 0x2ce238fc5d70a26 0x1f02396c503016a) (w 0x1b24396850f0282 0x11b423783f5008e 0x209421685c10e62 0x175c38f88270bda)) (q (w 0x14d428b882d0fbe 0x207c27480310a66 0x1c7e28985151032 0xa82396c54d0b99) (w 0x9641af835b0292 0xf0418d831303c2 0x205c5898219077e 0xea41d283a7102a))) (q (q (w 0x1c7c35b898506de 0x14643cf85110fbe 0x20a429a8517105a 0xf8437c870d0036) (w 0x206440f882b09d2 0x1c7e0fd85130a2a 0x10b441282230045 0x164c36d870f07f2)) (q (w 0x207c2eb86110b0e 0x2392111c8231032 0x2b8c21383e3160a 0xfe4371854d0b9a) (w 0x20ac41088230446 0x1b6c387882708fa 0x195a111c819103e 0x23ec371c6870596))))) (q (q (q (q (w 0xf843a082230b12 0x11f4471858f0806 0x20ac40c881f104e 0x7ec28b85130a2a) (w 0x88e38f801b1052 0x131c398c4a50c75 0x150c56d8b5c91c7 0x165c412842d0b7a)) (q (w 0x165e28b882d0bae 0x26dc1fd82070b05 0x2c4c34283ef0b42 0xe941d386450cc2) (w 0x165c35b8ae90752 0x14643cf85111042 0x20ac28b882d16c6 0x88c38f801b1052))) (q (q (w 0x1984398459783f6 0x1b8e3718680936f 0x1ad416783a515cd 0x20b434286450cae) (w 0x6cc01d81308caf 0x29b4190877b09ee 0xf424e6c307102e 0xc1c4e681b7074a)) (q (w 0x11fc29b87570cae 0x1d04371856908da 0x26dc1f7840307c2 0x20942a7842d0b7a) (w 0x20842eb85ed0bf2 0x14444148819103e 0x14643cf85130a2a 0xf864118517105a)))) (q (q (q (w 0x6c42c789cd0ead 0x14de40b882b031a 0x161c29b8b4d0a81 0xe9432286850d02) (w 0x165c1f086b715d2 0x1e7c288882b0446 0x7ec28b882d0a32 0x18f200dc71f0036)) (q (w 0x115421e41fb8cc6 0xf860db83cc8447 0x10f630a825f0d45 0x149229bc3a71625) (w 0x18ea292c7050e4e 0xe7400545698936 0x165e0db83ce8b1f 0x11c42368049086d))) (q (q (w 0x185c2278ad0886f 0x1b8e2c486578c22 0x1c7e22784450b79 0x20721e8c3d1102d) (w 0x1cec132401b8036 0x191c58642658e1a 0x1cee4c4812e8e4f 0x1d062c284150afd)) (q (w 0xda2415c39106d5 0x27524e6c6b50c6e 0x2b8a484c5ed1212 0x28d62a6872d08a6) (w 0xdb41b582d30575 0x106420f893a94db 0x2a460a9836a94ef 0x2a4e144831f123d)))))) (q (q (q (q (q (w 0xef254bc67d0d49 0x194459d831f0512 0x2a9635386a50ca6 0x2a9e1c6824506d5) (w 0xbfa568c5f91695 0x2f40724ae78566 0xefa582c1310266 0x2cb258fc68513a6)) (q (w 0x2cb62e685d508be 0x292c59cc4750a7d 0x1b5c374823a9697 0x2d4623e853e8daf) (w 0xf222ccc7330b31 0xb41084733865a 0x2d662fc86b096a7 0x2d4e2bf8b530af9))) (q (q (w 0xc1418182d10579 0x205c19f877a96b7 0x138c0d481a30d2a 0x11f400d8ac90a7e) (w 0x2d7e2d483ee96bb 0x2da627a84f107dd 0xfba06fc5a301bd 0x283a5b7c4fd09f6)) (q (w 0x2dd62ce8ab90996 0x23a6262845911d1 0x283e1f285a9141d 0x2c4a5bbc5ed1279) (w 0x267435b4b7985b2 0xcfc1e54b7b8bea 0x1e7c3bd8817074a 0x2df60ca8199033e)))) (q (q (q (w 0x1adc5c0c5f307dd 0x1dec1d284fd09f6 0x205c0ca81990f3e 0x208423e88f90a82) (w 0x1a5227ec4e30036 0x8842cc48f9867e 0x193c14b862c8b33 0x207c37686cb0472)) (q (w 0x19343504b838fbe 0x2e0c018851d170b 0x184430a82590b1a 0x10c42158a6b0b7e) (w 0x209c57d847d0bb2 0x20942a28819103e 0x163651383be8863 0x1a42513c3a50d6d))) (q (q (w 0x1ad257dc669064e 0xaea5c1c669072a 0x2e1e1b3836b0196 0x161c2d48611104d) (w 0x1914591861c9713 0x2c8e416859d1572 0x2e2e413847d1579 0x2c8a5c6c2b10609)) (q (w 0x6c40e882d0a2e 0x2e3e19386929647 0xda25c8c49b09c1 0x19ca5c9c393054a) (w 0x2c8c5c54b9585c2 0x6c40e882d0f82 0x2e2e09a81849647 0xb44409836901de))))) (q (q (q (q (w 0x13bc1b78b13064e 0x205435386931462 0x175c2f886450e4a 0x2b8c13286db0bba) (w 0x206440f83e9095a 0x16ec00d86770fbe 0x9964138829103a 0xfbc2eec5ef0c3d)) (q (w 0x145c4108a8b04ca 0x209c23b847908ea 0x207400d8abd08fa 0x994593894684cb) (w 0x11d423e8827141e 0x1f045918551157a 0x2074416801b1042 0x251e5578b1284cb))) (q (q (w 0x1ada507cabd0f81 0x2c8e2fa8abd8752 0x14da5cbcb770035 0x163229bc6b51462) (w 0x6bc1fd83ef0be6 0x89440b877b0b06 0x1a541838b250682 0x14dc3348b130b4a)) (q (w 0x146459f879f1646 0x1f022c6c8210a22 0x11f429f818d16fa 0x2e5c413858d167f) (w 0x163600d881d04ca 0x1a5457d83311625 0x175c2fa86110b0e 0x2e5e2d5861c96fb)))) (q (q (q (w 0x27143164b998bda 0xa141df81e10586 0xcf43bd8817035e 0x161c34a83070682) (w 0x185430888130e1a 0x207c2eb8b7d14d6 0x209c10c87df1032 0x8ec1af49c59732)) (q (w 0x1cdc21785050dce 0x18441f988e111ca 0xa1434a85870cae 0x207c1df83c1060e) (w 0x11f428985151032 0x1b9e01c81308caf 0xe9440b8a9d0cad 0x261435b881506de))) (q (q (w 0x2e64413847d138a 0x14dc32286691626 0x144c28c879f1646 0x1a642dd85110a2a) (w 0x20a440e82650036 0x187a29bc58d1046 0x195e2e68ae308a2 0xd0440048e18bda)) (q (w 0x2c9458989c5902e 0x1a3c34a8669153b 0x175c2fa86110b0e 0x6c2d78b7e96fb) (w 0x200440b45af88fa 0x1a5459289c49003 0x11f429f8b130b5e 0x16d22d7c01b0cd2))))))) (q (q (q (q (q (q (w 0x2b8a2f3c5510bce 0x2d743cf8b230a52 0x2df42d781e90bce 0x2384413847d0a7e) (w 0x9942c685370aa2 0x28c42f345af8036 0x14fc5be85af0d1e 0x14dc470882708fa)) (q (w 0x6c132858d0aa2 0x14de23e8b3c84cb 0x1c022c6c825104e 0xfd41f9804b0bbe) (w 0x15142b685c30b7a 0x299c2c6859d1046 0x207c4af849d093e 0x20a400d87df1032))) (q (q (w 0x207428b8825085a 0x1874413458d8b0e 0x191435085d70bb2 0x145c412801b0d1e) (w 0x994416858d103a 0xe9c1d48b128b5f 0x14643cf86b70bcf 0x101c5b849c58a22)) (q (w 0x18442eb89c51592 0x1694413847d11ca 0x1f7c40c85670b3a 0x161c2d7842d0036) (w 0x20a440e8265104a 0x8dc24f86c896bb 0x261401888150e12 0x206440f85150a26)))) (q (q (q (w 0x16f42eb85c30fbe 0x1f040a38238846f 0x127c02586c70dd6 0x97411b895f0a1a) (w 0x170c2de83f507e6 0x2d7441185450ada 0x10b441487df1032 0x16bc40e8265104a)) (q (w 0x17ec4a3425d8b0e 0x184420485988e13 0x209c23e88e50c2a 0x206440f85d70e12) (w 0x2c822ccc5670cee 0x1c2630d857d08ea 0xfc44e282250b01 0x1664384882711ca))) (q (q (w 0x145434786950cd2 0x29d440b45818a26 0x204c199832d0ef6 0xc1c31683510536) (w 0x205434786950c8a 0x16f42e185d7130a 0x20a42c088230a8a 0x994412842d0a96)) (q (w 0x97400d85af103a 0x11042cc8b728b03 0x257c24e80df07de 0x10b42a588291042) (w 0x160440e8265104a 0x97434786690cce 0x29f22ccc5af0036 0x1914316829106ae))))) (q (q (q (q (w 0x170c09a82330d1e 0x166441185450a1a 0x20a400d825d0b02 0x20741328825085a) (w 0x99624e8b1c84bb 0x6b43ab848f0c41 0x2da427c877b1516 0x208456488270b3a)) (q (w 0x145c12e84e30036 0x179c35c4357903a 0x144428c85d70f3e 0x209c23e8ac90c22) (w 0x161c344859d0b4a 0x20b412e84e3103a 0x13f22c0c01b06ae 0x9742718ac90a22))) (q (q (w 0x13f45bb882689fb 0xd5e1ab882d0036 0x11d423e893b104d 0xd5e1ab87c089fb) (w 0x152c2ccc4d70af9 0xd5e12e858106ae 0x209c23a85dd16d1 0x208428b8ac90a76)) (q (w 0x207412e84e30036 0x16be2f0853c8b03 0x13e42f9877b15d2 0x2074271882116d2) (w 0x9742c0882d0d12 0x8dc2d745dd8036 0x20b42b683f507e6 0x20942c6842d0a8a)))) (q (q (q (w 0x13e43bd85870bba 0x207427183571046 0x163612e801b1052 0x144440b8a270f3d) (w 0x150429d81af0346 0x160441685f309fa 0x13e43bd882116d2 0x163412e801b09c6)) (q (w 0x10c45a6853a89fb 0x163412e84e30a2e 0x20a42a285bd0bae 0x209421683571046) (w 0x1dea218c81d09fa 0x97427184f90b5e 0x97600d8431105a 0x10b41fa83f3046d))) (q (q (w 0x5411b45818a8a 0x11b4239857308f2 0x10c4416825d0b02 0x13f4412842d0a8a) (w 0x20a440e83571046 0x1bdc20a84e0802b 0x97632f8b8e846f 0xd5e159824506cd)) (q (w 0x1a941b78377102a 0xcb419888171626 0x13f65578b528863 0x146435a85e70f3d) (w 0x9bc35a45818a22 0xe8c0d488168b1b 0xb642f38b130f3e 0x177607781848b5f)))))) (q (q (q (q (q (w 0x2a2a2f0c2b306d1 0x6c27c877b1506 0x18fa2f3c81d09c6 0x20b2384c65f055a) (w 0x68c29e45e78bce 0x2a8428885290f3e 0x2da427c85f30ef6 0x179c00d84e31042)) (q (w 0x16045644757802a 0x138c2ce85a5104e 0x542f3801b0cb6 0x2b245b388268ef7) (w 0x179c00d865b09c6 0x29c440b479f802a 0x1ad419e89fd06de 0x1e7c288858116c6))) (q (q (w 0x138c3bd8691060e 0x542f3801b0cb6 0x1dee269863a8b03 0x20845b485810a9e) (w 0x542f3801b0cb6 0x27ca2c0c81d0eae 0x145c29d86a108ea 0x209c2ce8ab90c8a)) (q (w 0x145c2c0801b1592 0x20942eb87388bcf 0x209c23e85370c22 0x5400d85870b3a) (w 0x101c23647578a2e 0x12bc05c871d08f2 0x10b44af85df14ce 0x1a842eb8739104a)))) (q (q (q (w 0x206440f868f0c8a 0x160400d80150c4a 0x179e3ab85e70a2e 0x14ec00a802315a5) (w 0x153c2b4895e8e73 0x1ce43abc8250ad3 0x2b2441385e7002a 0x175c56947398a2e)) (q (w 0x1ce432286a10f3f 0x2b2429d88270b52 0x204a39cc5170036 0xa4407482f905e2) (w 0xc1c2c0863f046e 0xce44004237802a 0x20323efcb13164a 0x914134881502f2))) (q (q (w 0x200609a85d1133a 0x142c28484270fbe 0x175c0c682370936 0x2e2429f88250a56) (w 0x11f429b83e307ca 0x179c28b88270b6a 0x28c43498587105a 0x200211bc01b0b02)) (q (w 0x14fc0c687df16ca 0x17342a1856d08ce 0x142c28483ef084e 0x1bdc011849b094a) (w 0x8dc2d487571042 0x6c00a86931462 0x179c41185170b02 0xf42011c587105a))))) (q (q (q (q (w 0x185c29f83bb031a 0x2d5211bc36f08fa 0x1bdc1e8c49b0c66 0x1c7423c8a0e8bcf) (w 0x257c53384af0172 0x11042f38825085a 0x8dc41385a907de 0x1a2c35086a50bae)) (q (w 0x208401186450cba 0x543128819103e 0x1ce42c385170036 0x175c1e84023905a) (w 0x191435085d9104a 0xbc211bc0150a2e 0x12bc38e80bb016a 0x109c4008a9c87a3))) (q (q (w 0x14ac1e8850b0a12 0x8dc37b83e30806 0x20940c684311026 0x2b242ec85e30a7e) (w 0x189440c881f08fa 0x1a54183865f0cba 0x1a3c32286a10bae 0x6c00a85810046)) (q (w 0x179a11bc82d0a2e 0xf4600a8517148a 0x11b425784070e39 0x299c05c8b4d0a76) (w 0x2094216895f0bbe 0x175c11b882707a2 0x8c34786450d42 0x543128819103e)))) (q (q (q (w 0x20b428b85810036 0x1b40504023903a 0x1acc1cd852c846f 0x8a1e8c65b1542) (w 0x1aca218c01b167e 0x1f7c2d785098bf6 0x209c2ce87568b5f 0x160432d868f0862)) (q (w 0x178e00d8023002a 0x20722f3c5ed15a5 0x16bc29f85e70bc6 0x1a4c5188431104e) (w 0x542c080230cb6 0x9bc5bc44318036 0x10c42888aa10d6a 0x8c32d8a310d26))) (q (q (w 0x5600d80150b02 0x94200dc5ef07dd 0x86c47f402384d6 0xa3c36a86f08863) (w 0xf943338a148b03 0x178e26083ee8b5f 0x10d64ae87130869 0x18ac31882c50cb1)) (q (w 0x179e2fa86b2858b 0xf3a36acb4107dd 0x1b6c38746f78376 0x1c4e1f2852c8e1f) (w 0x1b2a39cc1b9079d 0x15ba3abc2850512 0xd9a3efc59103f2 0x1d0c32a48018722)))))))) (q (q (q (q (q (q (q (w 0x114c50346558e1a 0x205624d8a3c901b 0x207e16784b70ca9 0x208e252865d0c75) (w 0x207e353881f0d41 0x17b453b8a2907dd 0x209e15b836c904b 0x2832416c2af0c7d)) (q (w 0x1be414f493b88a6 0x5600a881a853f 0x15b237cc5a30d1d 0x12f42554947881a) (w 0x15f420f8902897b 0x27161f48ad0930b 0x27ce2d283410d29 0x1504343860f0785))) (q (q (w 0x27f648d83688c1f 0x1ad2506c6690d25 0x17e45b44a0f8cd2 0x28a619e8694944f) (w 0x1a44538c4c70ce5 0x29f626c830094eb 0x2a0e32986511675 0x240a54ec13d0a15)) (q (w 0xe6c3d04ad18a9a 0x2b4e28b8519108e 0xb22574c24906d5 0x874130844d0972) (w 0x21120afc16102be 0x92c1b641618642 0xb262768a8a84c3 0x2cea226c9d11025)))) (q (q (q (w 0xefa25cc5930b2a 0x50c36448138642 0xe041df4b1d827e 0xb2c3524b218636) (w 0x1b1a59fc381077e 0xefa5a0c141028a 0xdb25a6c3710632 0xf025aac36b05a6)) (q (w 0x2c3f24b5d86ea 0x2d8e003883b001a 0x9fa5b3c39b0d6d 0x92c1b54b71811e) (w 0x2dde2a688e296e7 0x9fa5bcc1bf0251 0x278c30e4b7d8aee 0x2dfe0ce87c293c7))) (q (q (w 0x1ad25c4c25504f1 0x80c2bf4b8f874e 0x173c22a843a9737 0x2d8a5cfc5d5173b) (w 0x67c3e14b639076 0x2e8e19d83ce9743 0xf2a5d2c1950f85 0x2ea61ce8ba7866a)) (q (w 0xf2a5d5c2b706d1 0xe745b14bad873a 0x2fc0be4baf8742 0x108c53240bf82f2) (w 0x85a532c0ab045e 0x15345974bb18452 0x197c31e4b2f8e5a 0x19e43504bb3855a))))) (q (q (q (q (w 0x2b2e5658a48976b 0xd9a5dbc20304f1 0x1da5dcc36b0196 0x2eee0ba817704da) (w 0x1e625dec13b030d 0x175c2df4bbf834e 0xaee16b82ba9783 0x73a5e1c4510929)) (q (w 0xb5c15c4bc5818e 0x29b25e3c6430c76 0xa2c5a24bc98492 0x2f3610583029797) (w 0x2f3e0e681cb0501 0x15f42c282290421 0x17325e9c3fb17a3 0xfba011c5d50046))) (q (q (w 0x117c2964bd587f6 0x22f25ebc6b50d66 0x1c3c1fb4bd9932e 0xa6c17743f787a6) (w 0x2e563568b948e1f 0x16125edc26f0c0d 0x1ada5eec0270052 0x266c00d4bdf8bfe)) (q (w 0x2f862a2862c8037 0xae25f1c65b14d1 0x114c16985d306c6 0x174e2f986b10d66) (w 0x18f431d80cf16d2 0xf4415c4be58cb6 0x238c5f281f30ac6 0x18f431d80cf0ba6)))) (q (q (q (w 0xe6435945d38cb6 0xb442b088050bea 0x1a4c518868f1266 0x18f431d80cf0ba6) (w 0x11542ea45d38cb6 0x11f42a04be58b9e 0x1f1c0ce875c97cf 0x2fae2f885ce97d3)) (q (w 0x634055819f17d1 0x9bc577836a97db 0x9145f285d50b9e 0x1a4c16888051266) (w 0x1dec34785611462 0x1dee31e863b019e 0x2f942e78bdb06d5 0x8e436386ea95df))) (q (q (w 0x2c003872897b7 0x1f440064bef9172 0x1c0e6827897e3 0x2c00381cb0016) (w 0x2c00387e897e7 0x1c38a4bf590a6 0x2fc65f887d10016 0x1c525fbc42d148d)) (q (w 0x9e401380571772 0x2fe611e836b04fa 0x9f413c80571661 0x8f45dc823d1663) (w 0xe345fdc23d06d6 0x2fd60068bf497fb 0x2cc25ffc2490399 0x345f94c019772)))))) (q (q (q (q (q (w 0x3006600836a97e7 0x300e3e88bfb17e5 0x1adc35984cb0ce1 0x2c00687ec980b) (w 0x2482603c869000e 0x26a2490c63d15f2 0x302630e862108b6 0xda2605c42d10c9)) (q (w 0xd12606c36d04ce 0x303e11282d105ee 0xd9a608c54d0afd 0x89413c4c1385b2) (w 0x305e1cc8b86982b 0x1ac24fac9f50ce1 0x17ec576458d8b1a 0x9042fa85ce9833))) (q (q (w 0x8f44f2836a9837 0x304e1688c12983b 0x19ba60fc22504ed 0x122c449466f93ea) (w 0x14643dd49f588fe 0x13b43b94c218a2e 0x13b43c34c238f72 0x14643d14c25914e)) (q (w 0x30a62f6861c984f 0x9fa615c42d08d9 0x8241824c2d844a 0xcdc19e8006985f) (w 0x1eac29188a89863 0x27dc44a4c219842 0x30ce32d86b293ef 0x284054845d00f1)))) (q (q (q (w 0x4c4264812888bb 0x30d622f86028993 0x175261bc24b173d 0x191458a4c398496) (w 0x27c620f89f0962b 0x18fa61dc33d079d 0x33431f4c3d8952 0x17643ea4bab9756)) (q (w 0x1acc61a86b4987f 0x2f74106827e986b 0x310e1008b709883 0x8f412481cd17e2) (w 0x23c04681ca988b 0x3116622827d04f2 0x311e047808d0e29 0x279a624c08f04ed))) (q (q (w 0x312e5e289e7804a 0x14b2626c30305fe 0x313e265818b08b2 0x99c13586b7126a) (w 0x2fe61378bf898a3 0x2b02629c24117d5 0x31563488693083e 0x19cc26383e51585)) (q (w 0xf8c24c467398aa 0x196c2554497892e 0xf9456c87dd09c2 0x24400280250f9a) (w 0x3054112827f00b2 0x1f1224cc68d0f82 0x9bc3ee8c03126e 0x104424c8bf10bf6))))) (q (q (q (q (w 0x1a2c30e845b092a 0xb743e0849708ea 0x10b409a850e8933 0x1f3424d89cd1587) (w 0x954048802509c2 0x3054112827f00b2 0x17ec35587d517e2 0x291461487c10d52)) (q (w 0xf9433886750f96 0x12524e6c67705ba 0x2b643ee4c5787d2 0x316e23a8c598f9a) (w 0x2fc41058c5104f1 0x187411683450b6e 0x1f4424b84950bf2 0x106420d89cc98a3))) (q (q (w 0xedc24b87c118a2 0x273662d867705ba 0x10441db8c510f81 0xb7433b8c5b139a) (w 0x273424c87da939b 0x297402e83688933 0x9e24e6c2d705c2 0x16412a4c5184d6)) (q (w 0x7a460a8c5b84fe 0xec0954c5d844a 0x31861c883c898bf 0x2d262f68b4913a9) (w 0x313e3598c4f0d6d 0x9e2631c5fb1489 0x10b42374c658aee 0x31a603d827c98cf)))) (q (q (q (w 0x6a4635c5190a7d 0x1e643e387cd18db 0x318c62783a90746 0x318e2fd87d108ea) (w 0x31be33483950d65 0x16f412f84430861 0xf0c1df853f0ade 0x1dd40d4853d09d6)) (q (w 0xc1c19b83390f8e 0x1ef45d98693130e 0x1f5415f87cf0f92 0x1f4c2a786210b0e) (w 0x14b425684c51572 0x62c3cc815d0a22 0x19a43e886210b52 0x17b42eb8b8308be))) (q (q (w 0x23a4347443198de 0x31bc21887d10c32 0x1882218c6691706 0x1f4451346198b56) (w 0x31c62d58c6f8c3a 0x17e41f784910931 0x1dd40d7861d0c42 0xc1c19e83410f8e)) (q (w 0x31c451886950cce 0x1f442188bf10b56 0xa6c4c3862c8863 0xcc42bf87c30fa6) (w 0x2e6434a854b044a 0x196c3ec86450b56 0x1a5224cc4310f8a 0x126451849878662))))))) (q (q (q (q (q (w 0x31c6334868e8933 0x1ad40c588090f31 0xce43e38775035e 0x1f4418382d9066e) (w 0x31c434985a90cd2 0x1f1424c8bf10cd2 0x289c35844318862 0xf2224cc6890fa2)) (q (w 0x29641f74c71873e 0x126447484c514b3 0x126621887d10b52 0x10c624c8c6f0861) (w 0xf2224cc18d0799 0x10b43e64c6f85a2 0x31d6216850c98e7 0x1f0263bc49107dd))) (q (q (w 0x107c2dc4c798482 0x31f628b87cc98f7 0x17cc396842711c9 0x15345bb87d1159a) (w 0xae4004802296ef 0x2fc4011c2070406 0x18ec321865f150e 0x80c3e04c7f8a9a)) (q (w 0x16942bf4c818afe 0x321612687c09907 0x8c2bf4c878baa 0x9ac5438bf10b42) (w 0x153439685d5165e 0x9bc0bd87988047 0x175c3038b0304e2 0x26e43414c898fba)))) (q (q (q (w 0xfc421d8b77025e 0x153431d86450f96 0x8b411787d70fb6 0x80c2bf85870b42) (w 0x1842a68bf104a2 0x1adc1f48acc9373 0x26e41338a350876 0xad406080c70f86)) (q (w 0x15343e880cf055e 0x2fc24dcc0610b92 0xffc38a4b7798f2 0x243a4dcc0611372) (w 0x1c52487c9b9069e 0x31e61ff89b98952 0x1534030890f0c86 0x2fe41598b52921f))) (q (q (w 0x2fac2dc8c890f8a 0x2be451685cf17e2 0x15343e88be507de 0x181c2d08c809913) (w 0x19942678c8903d2 0x17c25289b70c76 0xfec1f787cd0876 0x1f4448785cf17ca)) (q (w 0x1994011490f8a9a 0x2be425289b70c76 0x321a011c54d07d2 0x2b32640c54d121e) (w 0xffc63c80231702 0x243c396854d0fa2 0x31fa011c3fb1902 0x2fc42d2857f005a))))) (q (q (q (w 0x8c2a6872d04d6 0x1f2c1f888e4921f 0x114422a87e10fae 0xfbc5f2890f084e) (w 0x8c32f865d0fa2 0x115663c83fb0a9a 0x153422a8c790c75 0x17d449a897688ab)) (q (w 0x18f41548ab717e2 0x243e2a6865b0ba6 0x91c4e3827d0f81 0x2adc5f8854d08aa) (w 0x2ade2a680230552 0x2abc27e8bf917e1 0x2f941f784130b46 0x197c15c8a870b9e))) (q (q (w 0xc2a687d10cba 0x2adc01184550012 0x8c2a68ab70ef6 0x1f445f28bd48047) (w 0x32142a6802315f2 0x167c1f7402388aa 0xf8c59744558bde 0x197c33184550b72)) (q (w 0x2fc4154863d15f2 0x934123872d17a2 0x8a43e8800300c2 0x8c47a854d0b0a) (w 0x48f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,174),(13,8892398125847609549012),(17,1094503917571072030),(24,15052993570294320398402),(30,954875282531164297),(65,463914747386011655),(81,62870046267194771252543623),(95,8117414157133615882380),(100,950360688727310483),(111,136904701657289),(138,1139516820946133145),(140,355801964828868625),(171,12483526811),(172,98410317701146),(175,9135411188751258165245873797788206449078548275226),(176,9150404751430072582169),(197,1139536064882999453),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194621209362531),(253,1139544311555596466),(254,1324114368224616454),(264,819750800968704134),(265,1035927981531660455),(266,1035923583082487942),(267,1035927981128999046),(273,130307833028746),(283,6383294111765278867592),(284,1342104577746755594),(285,1342130966025822218),(291,8966176092740343914526),(296,837765199746654346),(297,8633918497494601515146),(298,1053944578930204810),(302,1121529912375042229),(304,1058448728716075162),(306,2332724719933924086383570313297926),(335,14757656497436332810258),(336,11289920813158069854226),(337,11289920815357093109778),(348,837769598330101906),(349,1103514961828012178),(350,1089973376486105234),(354,112434676557185976996888658),(356,563016479981961241),(419,1116998273120780440),(421,1116994424628682904),(427,8966176069101918019757),(473,9298028310144627318940),(488,76473745663678468708729019),(496,106115489833105),(507,30226244894692669781499910),(508,12027736547206386761800),(536,1139547611097038878),(538,2150183031385254387290908018622474),(539,99740291233318485568880710),(542,4612208498113818263597),(550,1058448728984240182),(554,72846525446946367144231124),(558,51989713904173907562283144),(587,16107839632),(588,12953550881),(592,1522266157712302098),(593,623996742166823858302160109778),(604,20771641885508748347590385332159676450),(606,133055471313042),(612,455616342022563348727372857480),(644,1139544862318100653),(658,2515266406971510306941989988876316),(663,16913244316),(664,62128312811537),(667,563012083009781839),(675,194620672491619),(676,194621209395299),(677,16242262243),(679,15705358563),(680,16242229475),(681,136355885326525),(692,604188190048919276113548238927),(704,277328793864097631546246447120),(710,139104597278893),(711,68915893012521213693763723),(715,106115221397649),(716,127558852821209),(717,13282196226605859799080),(727,76473745650164372365574357),(728,1117024664621465800),(729,1117024664621465768),(730,1080992019110232232),(731,1117020816129196200),(732,1117024664621220008),(745,9335174031210683580598),(750,247715573772009497),(752,1094478076094898330),(753,1103507267192979656),(755,1139544861915447469),(756,2515288693821595292415957181939756),(757,13429788193594314162220),(768,1135039063399415980),(769,1080994218401956012),(770,9298226494919463903404),(771,1135039063399170220),(775,4464621020978478514208),(777,37783396497502685851615297),(780,136905372598441),(787,139104396075216),(810,2434178864865468816033824912195636),(811,132506990764258),(812,13724936103172250435636),(823,9150688575525389566132),(824,1117027414004367540),(825,5111783787408652626005323712725159),(826,1135043461982617780),(861,14351864145614343323654),(862,1116976274834137143),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(874,626472924366164552817562976456),(875,262473513392650549699564290058),(876,14794739135668052885538),(877,14499591248083033849922),(878,3187043),(879,846779546028261515),(880,3186983),(881,168800160858396484364908356664655144878146),(883,65288783422205408773849233),(886,3350827),(891,869295893622489232),(892,1121530463137759433),(895,80273610948675),(896,2028448957264014187361744988487686),(897,3187015),(898,14647165200672710262850),(899,3318091),(900,1121529911972421813),(901,118761349242903),(902,14942313105852063088706),(903,517946396499173414),(905,121509726724252),(906,80273610948638),(907,262466865186225991416331452422),(910,282280555201983913344918634514),(911,58830449516621),(915,4612231017211802509404),(916,1089951383434608754),(917,1080944184179867760),(918,1094504467595583690),(920,134156727894229),(921,136902151209143),(924,106115221364881),(925,534854176828931903333271257224),(926,13466573562360965169186),(927,702641815480746012),(928,127008761258150),(931,1116972981198831736),(932,1053922586415644778),(933,9334921798841869369497),(938,43432789884945),(939,123616834470152191827386402),(956,684627416971264024),(957,9187577560622870315190),(974,623996742093032377856596476104),(975,16174129233),(991,562999985160208413),(1007,544992186337779753),(1008,1121528814205984976),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1015,837771247530205330),(1017,80273610948686),(1019,80273610948698),(1024,1139516821147631786),(1026,8412526043962317013138),(1028,292766415130460189),(1030,1026942225639629000),(1032,1135006073687965820),(1033,544971293066526745),(1034,116006866083914),(1039,20771621605574722358532351492748804162),(1041,136905506963669),(1042,9335137998015148269772),(1043,1094477525197996179),(1045,1139516821147566234),(1046,1099011913835520147),(1136,139104396075234),(1137,133605831155925),(1138,62127709175878),(1139,6980165699),(1140,125359158403281),(1141,1117019161626460249),(1142,8486186887577791701081),(1143,1117024659184681049),(1144,409860003831472150),(1145,1117012018828288152),(1146,1094503917638443206),(1147,125358889861273),(1148,1121523865061171353),(1149,544999334170386520),(1150,56826413437437686706446470),(1151,2028448957264014187371642338213922),(1152,824256599686439062),(1153,74962256293719262832951494),(1154,584376615431939793531317059724),(1155,828762948495417479),(1156,76473524293741835720483018),(1157,1094478076094898346),(1158,131951865233501),(1159,9335174031210683621406),(1160,828762948696744083),(1161,409860003831472142),(1162,409863304178294798),(1163,4464621021529240969264),(1164,4464621016580431937568),(1165,1094477525801844870),(1166,544971292731129894),(1167,562985691509096496),(1168,9298276039463032791218),(1169,16175136973),(1170,109962371203209),(1171,1085495068981780614),(1172,1044903840342433882),(1173,1062978716421144715),(1174,1085496714558021771),(1175,247715573772001294),(1176,30238650343438),(1177,837771247731761298),(1178,139104596893867),(1179,562985691509096480),(1180,562985691509096479),(1181,1026942225236975816),(1182,136905372827879),(1183,1044962122311065775),(1184,136904768422041),(1185,1139547611231568050),(1186,851266649557827642),(1187,463924643125338182),(1188,851266649557827614),(1189,1134987379708313724),(1190,139101174341792),(1191,127005875364010),(1192,16980418780),(1193,96218878427275),(1194,1040432131183337622),(1195,136905573728409),(1196,9187573042176412975271),(1197,7121285487298574753916),(1198,14315123807345938333762),(1199,481935743771099215),(1200,16980418748),(1201,7121280982050149761170),(1202,1139547611231617208),(1203,106115422945453),(1204,133606032556210),(1205,16309330098),(1206,846779546229497995),(1207,103366643826827),(1208,129205167055014),(1209,1062978718233223343),(1210,1139547611231699122),(1211,1094504467595583658),(1212,127005875363982),(1213,1139547611231748312),(1214,1085494517078286505),(1215,1044962120432017583),(1216,1134992872366907451),(1217,842269348726947979),(1218,74962256293719262833090758),(1219,1121523865061089449),(1220,116560246309013),(1221,16309330130),(1222,102816082411659),(1223,9334975834338937225364),(1224,132505111175335),(1225,9150670557827942875304),(1226,100617059377294),(1227,16711983288),(1228,842274297670213779),(1229,16175014089),(1230,129206173802669),(1231,1135039063399211180),(1232,106115422855328),(1233,16175136877),(1234,1116998273120780461),(1235,1090000866155315312),(1236,1135037413930401964),(1237,102816753819802),(1238,69823878608786598065922194),(1239,2028404384168011861222355525255174),(1240,544998782736703544),(1241,66528238567449),(1242,1135043453391888414),(1243,139104530219221),(1244,1094490717189881886),(1245,1080932637361397790),(1246,563016481593065532),(1247,66528238559257),(1248,864759853166862395),(1249,129207784136843),(1250,9335169527061703000269),(1251,129207784038539),(1252,544971292731113504),(1253,1139543212648317098),(1254,134702725243019),(1255,109413152178311),(1256,129205167054990),(1257,139102985822269),(1258,1139544862318485724),(1259,864757652734271518),(1260,517967838720778295),(1261,1117027414004408500),(1262,11745443879),(1263,139102986403957),(1264,139100838338653),(1265,1085495065290580110),(1266,103915594293390),(1267,11745288327),(1268,1139544860908855477),(1269,517946946456313882),(1270,106115490046121),(1271,139102986403949),(1272,977391632407404710),(1273,1121523315305160857),(1274,16106790929),(1275,1135040155125456974),(1276,1139544860908855483),(1277,905332938857848998),(1278,8965964399367460831366),(1279,563012083009683516),(1280,9150449786876590481433),(1281,563012083009585200),(1282,7084252354570109820987),(1283,1026942225639637192),(1284,16174940269),(1285,9150449853405299318936),(1286,1139547609419415733),(1287,1139547609687883957),(1288,8634112159971199967296),(1289,7084382990303103352984),(1290,75264635363109006095352008),(1291,69519986937908557633470598),(1292,8486326530506415587462),(1293,12953493664),(1294,16616688732438838669006218255830958086),(1295,132505983910093),(1296,134156726853683),(1297,1094477526070509718),(1298,1094477526070542490),(1299,9335174030111306186969),(1300,1121523865061171369),(1301,544997684231815238),(1302,133605831188693),(1303,136905573867689),(1304,136905573990569),(1305,563016481593196636),(1306,1094504467595583709),(1307,1094498968359362743),(1308,828762948898046099),(1309,563016481593032760),(1310,68725584314442),(1311,2028466290842674116885172300431366),(1312,1099011915513651410),(1313,562985691307573277),(1314,16175169737),(1315,62127709175822),(1316,563012083009732682),(1317,136905372786896),(1318,869298094524833945),(1319,414381198463688735),(1320,16174940265),(1321,8892267458776856535065),(1322,3948017612972643049501),(1323,481939042305957930),(1324,9335137994165783757000),(1325,8892375604000443760813),(1326,134702725243050),(1327,355801964828901393),(1328,265729972281516054),(1329,544997684231471129),(1330,8597119575042276073612),(1331,68725584248858),(1332,1099011914909311159),(1333,62129655570505),(1334,8929066404872709161106),(1335,62129655578703),(1336,1135041812513890484),(1337,68727262249051),(1338,76171514204269013099806900),(1339,1139543212648243401),(1340,1139543212647219232),(1341,8486475166888049688710),(1342,119309361143986),(1343,409845160357371926),(1344,48383813820448),(1345,20771641895413477735266988153133924386),(1346,562985691509096473),(1347,8966176068551625236614),(1348,66526627758105),(1349,68725584363552),(1350,106115154313369),(1351,869297544769020057),(1352,846779545692643467),(1353,4612231016109069262889),(1354,50583440990233),(1355,4612231004565807792185),(1356,20106703344301110340738612848971055138),(1357,128106058031264),(1358,414381199000559645),(1359,134698563895388),(1360,1139547611231781084),(1361,75264487744119319828168821),(1362,20771641885506027784754795814830178338),(1363,1058452027854921882),(1364,544999334170198057),(1365,118761349890119),(1366,1121523865060974759),(1367,1121523315976634537),(1368,128100688822351),(1369,1103484725191131290),(1370,1044962122311065769),(1372,1121530463808970968),(1373,136902150979737),(1374,1139540462862180509),(1375,132506990518417),(1376,8855486620552901755047),(1377,698116772222091343),(1378,1121529911972389045),(1379,1053937981860438171),(1380,62128581705807),(1381,73753440677124285508771914),(1382,76171477315282266889027794),(1383,50582903840797),(1384,614091710584585833374241325254),(1385,6973711533054328791094),(1386,869297544366366874),(1387,360331405865246737),(1388,68725584298016),(1389,132506655146185),(1390,563012082808258637),(1391,73752592536779443454320793),(1392,101167352135815),(1393,129758144512204),(1394,563012082808250445),(1395,1094477526137757862),(1396,846779546028163211),(1397,128106058186921),(1398,9150670557827942875309),(1399,76171182131347188388020378),(1400,562985691509047338),(1401,1121530462130938039),(1402,6936818042713121456274),(1403,11326598117525976858630),(1404,133605831123122),(1405,1139547610493149365),(1406,74962256293719262833041608),(1407,9335151511563212128460),(1408,1012672734756945604285477224482),(1409,563009333156601885),(1410,534854176828936409132123234440),(1411,9187573055923462799573),(1412,106114483224733),(1413,4612167953620597465117),(1414,563013732679901276),(1415,76171477315273469722001586),(1416,123616539322239865447612450),(1417,98967724851368),(1418,133602609111123),(1419,41210997066852412905024768521708699798),(1420,508950193568473105),(1421,12953321533),(1422,123615100291544634567647238),(1423,76472675203001665288863776),(1424,563016478237302816),(1425,1139539913106366621),(1426,1121502422503899308),(1427,132506923434157),(1428,1012658830855501810954313785354),(1429,1139544860908806301),(1430,9298240006267967611082),(1432,96218677207186),(1433,2271899778577775247328590166507564),(1434,2271899778577775247328590166507581),(1435,2271889873848535090615370251567138),(1436,14026506272),(1437,20771479616325677961960456857401491490),(1438,563012083009781840),(1439,563000535318700064),(1440,122407096840658888262115334),(1441,9187451394952519974969),(1442,562985691509030944),(1443,562999986703556637),(1444,1139543212648267957),(1445,1121528813869301792),(1446,292766414929133593),(1447,1765467133854670854),(1448,62128581632032),(1449,8560329705972183711912),(1450,102816485294234),(1451,901257829432717505183217172523),(1452,1139544862318362829),(1453,8929061901822569136274),(1454,292766414593589277),(1455,9187564044325960188108),(1456,132506990731433),(1457,819754099772031030),(1458,132506990649549),(1459,1139540462862295197),(1460,136904500256972),(1461,127558852821031),(1462,139101174235293),(1463,1121521666105114777),(1464,96218408689799),(1465,1058449279075868826),(1466,623997044361412295409798979800),(1467,1058444879955558430),(1468,475424591429361582716973351048),(1469,1139539913106604205),(1470,1049465722005479566),(1471,100059182276625),(1472,9335119983616638746824),(1473,1139547609687875765),(1474,563013182588420181),(1475,8929070911221921120426),(1476,8633913992245572583562),(1477,85214298890262),(1478,842273746773524627),(1479,1139544860908757149),(1480,118760544583763),(1481,842273747780214938),(1482,1103514964445528253),(1483,136905372827817),(1484,1139547611097555113),(1485,1044962122311000233),(1486,1058470170870497418),(1487,129207784259722),(1488,100059920646177),(1489,106114214789273),(1490,100059182276637),(1491,869298094323531929),(1492,869294244623523993),(1493,9003105586046356045971),(1494,869295895300276381),(1495,7121294492848293650486),(1496,1049465169229701254),(1497,1121529913046163637),(1498,4612231013362974818393),(1499,127005338452137),(1500,103366643761299),(1501,544755278406032920444406988938),(1502,409845160357371918),(1503,85764121804817),(1504,130299309342762),(1505,114912589840528),(1506,98416425255046),(1507,8966135548799832473746),(1508,73146911988719982226849931),(1509,4612194960923368357905),(1510,1040432681274695830),(1511,788210208669253766),(1512,8523413684433464967302),(1513,8523413686082732408966),(1515,1139544860371943580),(1516,15369437304),(1517,163425616233561760373040824326),(1518,127008760782983),(1519,1139531665762648237),(1520,522480785875066930),(1521,9335174031210079281335),(1522,129207784546474),(1523,62128313196576),(1524,105562780467233),(1525,1085496717980573866),(1526,7674710302766569627679),(1527,8929034874177625145458),(1528,98967590600734),(1529,1026919682832433320),(1530,8412553066109837049914),(1531,508965587872505870),(1532,1067455927769473054),(1533,103366643802285),(1534,106115422871725),(1535,842269349062525062),(1536,103366643802282),(1537,6936818043812901617694),(1538,9335169527061367193780),(1539,864790096045736000),(1540,1135039612953886892),(1541,864749957629435968),(1542,102816283992218),(1543,1116998273120755879),(1544,1094503917638443174),(1545,102816753819818),(1546,101716571013289),(1547,76473487157030168680571050),(1548,9335169526511209054381),(1549,1139539913509036205),(1550,842269349196808334),(1551,833262149740863630),(1552,16912711773),(1553,1116978479696125980),(1554,136349643128921),(1555,837755298839748666),(1556,139104396075240),(1557,481935193277063238),(1558,101716571005070),(1559,824256600088952967),(1560,9187505475537685807239),(1561,1139547611231781052),(1562,9335151511563211866284),(1563,1058470169796796554),(1564,1058470170803527855),(1565,136902151053472),(1566,134156727500947),(1567,1053911039865626654),(1568,127008761045127),(1569,96218610016391),(1570,6899893027717365506078),(1571,788210208870621214),(1572,788223404419457159),(1573,98418035974282),(1574,828762948495523978),(1575,9335115476167445512380),(1576,130303873360038),(1577,1085496717980590253),(1578,75264635363109006095089831),(1579,117112015749264),(1580,138543834071070),(1581,8633913992245572624550),(1582,1053944579802652841),(1583,65289410570967669760229521),(1584,139101174456504),(1585,1139543210903052318),(1586,1049465722005479594),(1587,481935193277063182),(1588,11745443855),(1589,50033148035101),(1590,50033148305437),(1591,106115490029747),(1592,139101174431925),(1593,58829174300702),(1594,481935743771074586),(1595,8892357580805304320145),(1597,1117024664621359272),(1598,8389369886),(1601,1121523315976249510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968181,get4 s1968181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x944067820d0e29 0x197c5d9863b0c7a 0x1c54106825089fb 0x18ec31e80cf055a) (w 0x1f0410689b8956f 0x2adc3328663159a 0x16143e881ef09fa 0x91e12380230a9a)) (q (w 0x2dda27ecc630c3d 0x15342c28229048e 0x1d42123c02311ea 0x1f2c3088481014a) (w 0x83438a89c700aa 0x16e420d84230f82 0x161c48785ed0fae 0x8c47a85850452))) (q (q (w 0x91c2e785d70baa 0x2fe415c40558a9a 0x12063e081ef0416 0x16e41f286750c7a) (w 0x8c47a85850452 0x1545f2860703de 0x1f062a682470b9e 0x168c1f7848115f1)) (q (w 0x23d43e886070f82 0x2f942e780230b0a 0x15602a854d048e 0x11545f886650e61) (w 0x8a43e8805517d6 0x173c01188f50b0a 0x2be202ac54d048e 0x2fac22a8bf1055e)))) (q (q (q (w 0x23d42c282290fa2 0x153412385cf0046 0x1974568448180aa 0x168c1f7473187ca) (w 0x2fc42fa8731159a 0x1f4406782af0c76 0x8c47a85850452 0x15341238be50b9e)) (q (w 0x19d202ac48100aa 0x181a398cbf10bea 0x168c39881ef0cc6 0x15431e8af907de) (w 0x91c2e78be50902 0x8c47a85850452 0x9f2011c7d10a9a 0x1a543ed4055938e))) (q (q (w 0xebc0f783b0848f 0xec60c683ce875f 0x12060c583a90d71 0xf0a398c32d05fd) (w 0x1dd23e0c1af0622 0xca41e7490f89da 0x18dc06782bc9373 0x10b44694ab785ae)) (q (w 0x2cbe16b82fe95a3 0x9e25bbc3a30791 0x31c15e4bd580b2 0x9da5f5c30305fe) (w 0x2fc25fcc23300f6 0x4c2631c3a1073a 0x24aa63cc03501fa 0x2f5413f492b849a))))) (q (q (q (q (w 0xcf419b8bf097ab 0x1a44263801a98ff 0x9fa00dc6951812 0x16ac6044c818452) (w 0x321e0c785dc990b 0x157c2a7820317e5 0x67c0d887509913 0x322e1258a5c8363)) (q (w 0xfba646c0db0265 0x132c5ca466d8cda 0x18162b18604972b 0x2fa2560c5611581) (w 0x6d45d44be98362 0x323e0dc8ba29753 0x3062402c00d1009 0x90413e4c1983e2))) (q (q (w 0x30be0818c2e9923 0x2b3222ac56308a9 0xf5c38e4acd9316 0x16be1f685ae8e3b) (w 0x10d232ac55d0ca9 0x7145ed443587aa 0x31564cb8c5497b7 0x3212240c1f10901)) (q (w 0x7c452d4c8583d2 0x2cee2ad8b3a94b7 0x2a0a25cc5590971 0x156454c4a838ab6) (w 0x2eae15b8baa9533 0x2f22576c1f115d9 0xb4c6374bc98012 0x324e0d7881298df)))) (q (q (q (w 0x9fa64ac26b0c05 0x1b340454c978402 0x6543dd408b8d82 0x2fd64298bf48d9b) (w 0x326657c86750c79 0x1a9264dc20916b5 0x15142b74c9d870e 0xb42bc8bb0993f)) (q (w 0x328e5f98b129943 0x1dc2652c32318e1 0x952653c89908fe 0x32a613c8bd504d6) (w 0x32ae194832317e5 0x9fa4d4c3e31351 0x32be03d8cad83ee 0x1872658c4510875))) (q (q (w 0xb4c1804cb39952 0x158c5714cb58792 0x157c65cc3eb196f 0xca41918b129977) (w 0x15842b1861c997b 0x82c0ff8992997f 0x26a64d485b69983 0x792661c20b18a9)) (q (w 0xaa415a8c07047e 0x331e6618302998b 0x16e2664c05d1661 0x237a665c57f0e82) (w 0x2fc2666c8cb0b12 0x1841284ccf873e 0x72a668c5cf0b9a 0x318c1e54cd38412)))))) (q (q (q (q (q (w 0x173c5f2860699ab 0x231c2c488da99af 0x33660068bce918f 0x1c005800d0e8d) (w 0x10b42874cdb917a 0x337e28b887499bb 0x3002670c24b1801 0x17ec27e4ce38492)) (q (w 0x3396062815489fb 0x2fca673c2291811 0xda2674c38d0716 0x2b1c1b44ceb818a) (w 0x33b607f8300958f 0x1872677c0ff0ee9 0xacc4904cf18b8e 0x33d62fd86b699e7))) (q (q (w 0x32aa67bc26b06cd 0xf321e2c3c517f6 0x32aa1e2c3c519d2 0x191c4604cab8abe) (w 0x2fba67cc8bd1172 0x343a3894b0c8e 0x1d1e67c80070016 0x74267dc24b0b9d)) (q (w 0x157c003800b001a 0x16fc119836699fb 0x34061058cca99ff 0x72a681c2a51009) (w 0x191c46a4d05801a 0x1b6437e4d0791b2 0x1bf619e83c88db3 0x1b22684c5890d05)))) (q (q (q (w 0xec43e34d0b81da 0xac1804d0d8352 0xc02687c2b315ce 0x344601582051a06) (w 0x9e2689c7570061 0x32543594d15847a 0x16e41a483e305ba 0xffc2c14d17845a)) (q (w 0x7fc13c4d198a9e 0xdb402b89e49a37 0x347e17e82789a3b 0xdb268ecd1d06cd) (w 0x26a46044d21818a 0x348e08083009353 0x340a692c20b05fd 0x349e1808303040e))) (q (q (w 0x2c562858b150d49 0x68c686833b0ee9 0xe2c5f8838f0f32 0x148c59c4d0d871a) (w 0xe3c3cc83910fba 0x175c3534d299a1a 0xdbc6948d2b8c3e 0x1e641c887dd0a46)) (q (w 0x2d443e54d29871e 0xe443ee85231a1a 0x34a43eb838f0f32 0x8e01187d49a1b) (w 0x29c63488a710d29 0x1a42694c33d0b4a 0xa6c1784d2d867a 0x304c60a8cfc9a5f))))) (q (q (q (q (w 0x34b419b8cfc9a63 0xcc467e4d2d8d22 0xd0c3494d33864e 0x2c00687789a6b) (w 0x34de3c580070f16 0x3400580070e91 0x7fc1814d399162 0x2144894d3b865e)) (q (w 0x34fe11e8bb89a7b 0x350600680070399 0xca46a1ccfd1931 0x1c3f94d45865a) (w 0x351e446800d0016 0x1eaa6a4c20104f1 0x61c4898d4b8272 0x19dc5ec8ca29a9b))) (q (q (w 0x328e1e4839f0746 0x1a426a7c6ab0c39 0x151444f4d518cb6 0x16ac6a783c89aa7) (w 0x328c2d586911946 0x352e0a38d4a9947 0x72c0e682791649 0x17ec005800d000e)) (q (w 0x328c19e83370ac6 0x353e2168a4e964b 0x2fca6aac3910d65 0xcdc5898d57997e) (w 0x2f52589cca3067a 0x356e0f28d59842e 0x35760fb823304f1 0x14226afcbd50fd1)))) (q (q (q (w 0xe8c651861d0d16 0x1dfa589cb251626 0x2a243c94b259512 0x5dc02980769947) (w 0x95413e4d6182fa 0x1e626b1c003004e 0x1e8a6b2c13d028e 0x2c0074d678276)) (q (w 0x35a61cf83ca801f 0x28825f7c00d17dd 0x1a0c48e856f0c8a 0x35ae15681fa9443) (w 0x35b61888197077d 0xd6c1ae804b0475 0x35c623186069adf 0x35ce07c80fd0399))) (q (q (w 0x72a6bac5a51451 0xac17089cd19d6 0xb5c16e82ff0602 0x107404d803e8057) (w 0x15942b0868e8137 0x35de00482b899d7 0x35e61b382f704f1 0x35ee19c83411a8d)) (q (w 0x282a6bec2b30c7d 0x82c6284a0b83de 0x2c061c08b009aff 0x246a56ec48315b9) (w 0x36065ea827f011e 0xc26c1c2330b81 0x2a026c2c51f0a3a 0x18945f54a8189d2))))))) (q (q (q (q (q (q (w 0x362615583689b0f 0x14ea6c5c01903f9 0xdec3654bb5976a 0xc5418686ca9b1b) (w 0x34761248d1c9b1f 0x17a26c8c74107dd 0x93413e4d93889e 0x26326cbc9c71b2b)) (q (w 0x13a459d498d811a 0x363c0184d9989ca 0x36760a186ba9b37 0x320a348c59d0d21) (w 0x17642df4c838406 0x36860cf83be9b3f 0xfba4d1c5871345 0x11fc29f4da38076))) (q (q (w 0x369e119827c9b4b 0x2eda6d4c07b04fd 0x102c21a4c5b98b6 0x197c19b8692886b) (w 0x36b620886209b57 0xd726d7c0f30d75 0x142a6d8c37d0272 0x29140c54db38e3a)) (q (w 0x18826dac5fb0d6e 0x344a6dbc423083a 0x9c5d84d138906 0x36ee28c8a9c9b73) (w 0x1ad2259c4b30cb1 0x1c3a32cc2d305ae 0x196c35a49dd93ba 0x36fe2eb8a6e9b7b)))) (q (q (q (w 0x37061168c2918b9 0x15bc2b984090b35 0x266c22f83ee8813 0x4fc6ce459b8c3e) (w 0x36ba6e1c6c31b3b 0x13a429d4daf81e2 0x371e19b83ca9b8b 0x12ce31684b30c61)) (q (w 0x36426e4c0cf0571 0x166a6c8c54d0cc2 0x51c58a459b898a 0x372e0a381590a2e) (w 0x1c9636d872509dd 0x187c31085fd16bd 0x123e2478c768bfb 0x2f546254b5f8bfa))) (q (q (w 0x312e1058bcd05fe 0x315662a82d70ce5 0x31de16e82d90d65 0x7fc626cbd51899) (w 0x373e2a286309b9b 0x7fc5c4cbd51711 0x7ac1d58c4e9ba3 0x36f420f818a9ba7)) (q (w 0x1a4a6eac9651aa2 0x2bec33485b5083e 0x2ad61168ab495f7 0x36426ebc2a903f5) (w 0x1cf42f54d918be6 0x167c24886208bd7 0xb4c16c82fe8e7b 0x376e1f9856c9bb3))))) (q (q (q (q (w 0x10ea6eec22d0c39 0x6c30e4ddf80b6 0xa8e57b82a28037 0x2bde46f8517114d) (w 0x2a426f0c2091899 0x72c1824a918492 0x340c00680070016 0xdb413383b49bc7)) (q (w 0x1b4c0a74de586d2 0x9ac1b5414f8d82 0x16ac4204de784de 0x9fc00a4de996c6) (w 0x37b603d81f71bd7 0x2de0e380b70545 0x1a92151c6d90711 0x16ac00d43898a2e))) (q (q (w 0x37be18486c28db3 0x53e0438089029d 0x24f2624c24b1891 0x11f43b54df184de) (w 0x30224fac9f50ebe 0x27340054df38b3a 0x37de2d285829beb 0x37e60b6816506d1)) (q (w 0x150428b847f1111 0x8f413e4dfb8a7a 0x37fe046827c9bfb 0x58635e81610ef9) (w 0x1af635e8a010f01 0x1a4a500c00b1a81 0x4ba6a0c6690672 0x33f2700c0390682)))) (q (q (q (w 0x196c4ba8e039462 0x3400581549c0b 0x25bc1cc800a9c0f 0x382e6d7895c9c13) (w 0x38363b585ed0ed1 0x378e19783251bc5 0x1aca67bc39919ed 0xc02015c3950056)) (q (w 0x262c45c4de39bc6 0x2b1e56383669c1f 0x173a5f7c8b917dd 0x33d2708ccfd1402) (w 0xc4c3ac4cf58732 0x16b43104e138ede 0x1842e482229c2b 0x17260e582fe8447))) (q (q (w 0x254270bc0070016 0x38661f583ed0a5a 0x386e3b885170ec1 0x1f7270ec4cf1311) (w 0xe1c46c4c7d98fa 0x28041b64e1f8f6a 0x11fc56c4e21900a 0x389644d85249c47)) (q (w 0x389e5008e0706d9 0xf5c43c895f10fd 0xcbc4c883029c53 0x38ae6818de29323) (w 0x1a02716cca70a7d 0x2f0a717c55d0ab2 0x17b42e88627148a 0x38164028e049787)))))) (q (q (q (q (q (w 0x1f0c718c313077d 0x112c59a4e338fb6 0x143259ac6a10d4a 0x38d628a853f0886) (w 0x552121c24306d5 0x389a71bc003000a 0x9a40b94e27900a 0x90a71cc39706d6)) (q (w 0x340074243872e 0xb5c402400f800e 0xc002815a9c77 0x38fe2d586949c7b) (w 0x14aa488c0cb1221 0x14a45ef4e418996 0x8a45f54bdf8752 0x385a721c69512ca))) (q (q (w 0x73c2e44e17900a 0x138400184008b93 0xcbc3734e458876 0x3d636880f48dcf) (w 0x30ca368c2b31bc5 0x33b26f1c5f50752 0x732723c3250552 0x39261b3896f15c2)) (q (w 0x392e11682250afd 0x53636086d30299 0x3712360c3570da1 0x99428546d188f2) (w 0xd0471f42658a1a 0x37162f78abe8da7 0x4aa71fc5171195 0x1b1a726c4c5099a)))) (q (q (q (w 0xe4c5f84e4f808e 0x17644494e51872e 0xe4c6a34e539122 0xc4c44b4e558f52) (w 0x3439f4e57906a 0x1caa72cc00b000e 0x396e0058007001a 0x2d7272ec1a90f51)) (q (w 0x21e447f4b5d8352 0x23fa72fc89b0fea 0x398640188b31102 0x398e46985171141) (w 0x39961d6826d02e9 0x399e2e7826719a1 0x18ec31e80cf1265 0x18ec6e4863c9cd3))) (q (q (w 0xd9c31a86b29cd7 0x39be13785ce9cdb 0x2f92738c9450f49 0x6543d24a87950e) (w 0x39d628c87a49ce7 0x295273bc5fb0c39 0x10cc2874e798a32 0x54c3f64e7b828a)) (q (w 0x39fe0ca87a29cfb 0x2342283c5070c61 0x230e46188cd1a12 0x215442c8d0910b9) (w 0xe8c1cf8cfc9d03 0x3a1625484e09d07 0x6743a74e8781f2 0xe7c66d4e89832a))))) (q (q (q (q (w 0xe7c61a4e8b8746 0x6e41e64e8d83de 0x1374269812c9d1f 0x1b3636687dc9d23) (w 0x3a4e42f89130fb9 0x2e9a6a1c8051a85 0xe7c5d34e958716 0x385e0068e16974f)) (q (w 0x1cee07f873b19d9 0x2efe7448bbf0ea1 0xe3c744c1b50799 0x2e7c65c8a009d2f) (w 0x198c61a4cb999fa 0x25bc0aa4e9983de 0x6bc4374e9b86d2 0x6643c04e9d8f22))) (q (q (w 0x6bc3ba4e9f833e 0x16645574ea1833e 0x2c00387f68b33 0x6543b94ea3801a) (w 0x68c3cc4ea58332 0x396a0d1cea50eea 0x13b444b4e5b916a 0x22747514ea58f0a)) (q (w 0x3a9e276885c9d47 0x11fc3b784ed0e99 0x3aa629e853f1d4a 0x3a755c3271419) (w 0x13b446f400f8eca 0x3a9c3bf4ead8f2e 0x14f428b8ca69d4f 0x145c7564eaf8a82)))) (q (q (q (w 0x30ea757ceaf1d52 0x11f44774eb1836e 0x14f429f8eb39d4a 0x6740d687749d6b) (w 0x1d440cc874c835b 0x298c44741ad835a 0x3ade3c288971126 0x3ae644c8e530d4d)) (q (w 0x5cc0bc84cd01c5 0x3af65ec88049d77 0x3afe1d0839d1d45 0xf22760c38d06ad) (w 0x30946fd4ec38742 0x3aa47578e1b1152 0x3b1674988a89d5f 0x351619188051a89))) (q (q (w 0x3b1e42f81471151 0x2c22764c4590a55 0x40c0e84ecb836e 0xe842c74ecd8202) (w 0x225423f876c8b1f 0x237c6d887b89d9f 0x28ec46a4ed190ba 0x15842be4ed391b2)) (q (w 0x3b4e76988d69dab 0x286640280071431 0x341600580071a09 0x18ea76bc3a31009) (w 0x3b6632d896509aa 0x1a1a2f3c3a30bcd 0x309c4274edb8b12 0x28661948a189dbb)))))))) (q (q (q (q (q (q (q (w 0x165c1e6832918c5 0x2b2434d86109dbf 0x1a6e23e858911f6 0x3b860f485a11811) (w 0x1e8c771c13b109d 0x3de07b8a389dcb 0x23544668d0717c1 0x298447887aa9473)) (q (w 0x39663d78e589dcf 0x102774c9ff1145 0x10605080a7083a 0x35c204dc01f0135) (w 0x54c121441d84e2 0x35c62b28df48487 0x34a22ccc5a50b31 0x32fc4c94d2983d6))) (q (q (w 0x2cce2ad8b329327 0x36426c9c55b1b25 0xcc47214d918aca 0x389643c8e249beb) (w 0x28722f5c55b0bd5 0x7c42fe4a1d838e 0x2d7e0f88b5e8bfb 0x356a339c9970ce5)) (q (w 0x265c62a4d5b83d2 0x36d60f88db498ab 0x6a36ccb130db1 0x7ac6fa401b997e) (w 0x166e65f859a9beb 0x2ef253fc19514fd 0xea46da4e43832a 0x1b660f686d89b6b)))) (q (q (q (w 0x315a775c47f08dd 0x9ac5004c5787ca 0x3bbe2fd861e9ddb 0x31826b4c3231ad1) (w 0x28661c889611432 0x33363438a3b1999 0x3bc63d8813d113d 0x73a779c1ff12e1)) (q (w 0x414f4ef58562 0x1a1c66688c68003 0x231e4d48992853f 0x3b4a4d4cdb7007d) (w 0x286c6ab429f853e 0x2e22666c9b9002a 0x741fb4b898452 0x191c5f0401d8ade))) (q (q (w 0x355e1948c4a87ef 0x2b325d6c3231759 0x16245374db7945a 0x14c629887509da7) (w 0x201277bc32917e5 0x14645a84ef996ee 0x35946a587cc9df7 0x40417d8d5e9dfb)) (q (w 0xac46914d5f8206 0x3c0649588569dff 0x348a781c1ff17a9 0x2346ca4f05856a) (w 0x9f413480409b2b 0x3a7c75087c69e0f 0x21240d7877e9d3f 0xacc50b8a22835f))))) (q (q (q (q (w 0x2bbe4e18aee942f 0xc2784c19f0fad 0x33cc2e44f0b9602 0x33c5ad4f0d83a2) (w 0x307c5734f0f860a 0xe6402b8e0703fe 0x924485836d072a 0x54473e4c1f8566)) (q (w 0x381e3e381950f4a 0xdac1b482b10399 0x213447888889cfb 0x3540d981289e23) (w 0x39ce73987c69e27 0x18fa78ac0390015 0x6cc0b94f17894a 0x92c158836c9e33))) (q (q (w 0x39d673a88649e37 0x39cc0d4819f0f31 0x3c760cf87149ce7 0x3c7e431819f0f95) (w 0x3c86435819f0fa5 0x39f2791cf1d0fd9 0x33744314f258736 0x3c72793c86d10ca)) (q (w 0x381e7398e0702a2 0x61c0f080131c9d 0xd7c18d831f04b2 0xdd40c28b5d1b42) (w 0x2d7605a871c863f 0x2f02727c19f0fb5 0x6fc0954bc18466 0x71c1b087e69e3b)))) (q (q (q (w 0x257c3ea4f29838a 0x17c45764f2b8f96 0x2ba65748e7c9e5b 0x322797c1b30259) (w 0x4e429240c9819e 0x104c20b812e9e63 0x16b401e84248827 0x35860e08d60807b)) (q (w 0x190a71fce3f113d 0x1f2a799c0cb019a 0x31f479ac7d518ea 0x54c7034f378f9a) (w 0x28b42954e079ce6 0x299c2218a989e73 0x1a1c32986510a76 0x21a279dc5170d0a))) (q (q (w 0x372a79ec7d1033e 0x33cc6874f3f86ee 0x3d0e1c387a29e83 0x198478b4f4586ee) (w 0x3d1e4a9800a9e2f 0x190a7a4c0e302f5 0x3d3615a8f4b8952 0x186a39dc3330e75)) (q (w 0x187a7a7c5610ac6 0x10542004f518c0a 0x261676a89849ea7 0x28b4566893b1659) (w 0x114c22f85cc965b 0x6840d5874e9dab 0x28c4509863c8357 0x7dc3874a138d26)))))) (q (q (q (q (q (w 0x3d5e45a83ee9eab 0x20c2618cc310795 0x31d445446bd8d7a 0x31d27acc8d31132) (w 0x21b44318f5b827a 0x3d7642488650f4a 0x187a774cee91141 0x17645814f5f9952)) (q (w 0x1e94432886d10ea 0x64c3a74b0390de 0x1ec6f54f618336 0x62404287609ec7) (w 0x3cac3e64f6591e2 0x3d967b28f109e57 0x257a7b3c1470a15 0xddc6494f698936))) (q (q (w 0x3db662b8ec89ed7 0x1dd27a8cb091ea1 0x3dbe3e387db1ed6 0x3dc63e383771c65) (w 0x21927b9c19f10d9 0x1f527bac7cd033e 0x67c3ee4f779ee6 0x371e1ce8dc69ef3)) (q (w 0x1e943c0818f0f8d 0x3dee0cb8772831f 0x170463a835513fd 0x3ba21aac42d0bb2) (w 0x1f5a7bec86506ee 0x3dfe1bb819f13fe 0x3ddc7bf8ac910dd 0x353c3eb4f778a7a)))) (q (q (q (w 0x2144984f7f9146 0x20c03f814c9f03 0x2c5203fc47f1dd6 0x157c65b408382b2) (w 0xf8c1f2852a829b 0x51c1bb808282b3 0x218c6d2875c962b 0x3e0e1058f5e996f)) (q (w 0x3dc47c2c1470105 0xddc2888a4b1f0f 0x14ac5838f869f13 0xddc2888f8908b2) (w 0x287e22c8a1e9f0f 0x3e262a78a2d0a56 0x3e0c00a4f879f0e 0xa40e64f83869e))) (q (q (w 0x9fc13c8bd509c2 0x54625820b05f2 0x12fc265863f056a 0x3e247c184590a56) (w 0x2a5c6d04f839f0e 0x2d2c7c44a978a7a 0x3e0c3e68a97114e 0x21b27c1c51106ee)) (q (w 0x219443187c71a9e 0x34aa7c1c5111f06 0x177c38e4f878a22 0x3cac0a485bd0da2) (w 0x2c1c2a187db0106 0x116429584ad145a 0x1f3c31285111f0e 0x7322efc7d5085a))))) (q (q (q (q (w 0xc147c5c08f056a 0x3e0c2ef8f1e9f1b 0x353c7b945df86ee 0x177c7c44f8f8a22) (w 0x177e7c18f1f1f1e 0x21b478f8d4f0f8d 0x3dd47c185df0a22 0x117c79c45df9f06)) (q (w 0x1d4279cca350a9a 0x3db47c34f839b4a 0x391c6a14f8786ee 0x6cc07f86e71e5a) (w 0x3dbe3e88f6f1ee2 0x11dc23c8b3f0ca9 0xe24545853f096e 0x20140478c909ee3))) (q (q (w 0x18fc51882b5039e 0x365429584bf0996 0x2fc27c7c25d1b8a 0x188430f85ab0be2) (w 0x3dbc33b8f709f23 0x189428887c90f96 0x3e147c383770a5e 0xddc2ef8f390a22)) (q (w 0x98c10d89ae9edf 0x15b41de856f07ea 0x2b8c33c867d0a86 0x187c23a84590a76) (w 0x52432986a70bae 0x1f6c04183890296 0x1f243e783770a22 0x9ea1dec7d30f7a)))) (q (q (q (w 0x9040fb85d11bbe 0x187c5f8856f08b2 0x175c19c85870a86 0x1a4c3478a310ef6) (w 0x3e3c1c486450d4e 0x3ce43e987d10a22 0x3ce474f83bd002a 0x3c7c5f483770bbe)) (q (w 0x14441bb8f851ede 0x377e2348a4e877b 0x3e1656c8f6f9226 0xef43e388630a22) (w 0x1bb411d83609f0f 0x8ee38e80310176 0x10a46e2852b095a 0x293c7b386d1085e))) (q (q (w 0x1894288808306f6 0x1c727c9c1470b76 0x24cc2b680ad07e6 0x1a3c31f85430b0e) (w 0x12b42658a2d0d26 0x547c78dc50a56 0x293c7b384290936 0x21cc1a786250a22)) (q (w 0x21ac7c38be91f26 0x219c43188610f8e 0x177c79c83bd10d2 0x177e5a18da0877b) (w 0x3dd41bb8a97114e 0x14441de87cd10ca 0x15b433d891e877b 0x28fc59983f504c6))))))) (q (q (q (q (q (q (w 0x52432886a70da2 0x1f4c0418389147a 0x1f243de87cb0fb6 0x28fe1bb8f670f9e) (w 0x11dc79b81490e39 0x2a2c29f84af09d2 0x14443e587cf1e56 0x36da599c7db0c4a)) (q (w 0x318c1e64db78a86 0x6342978ee11f0f 0x28b424d8acc9f1f 0x2ccc7c7854f1e56) (w 0x2c1c7644b338a22 0x3e3e7c48ec99496 0x3d9a599c3bd1666 0x3c420584e50e3a))) (q (q (w 0x23c456c8a8b1c6a 0x2745844f93828e 0x9fc2958d4518ae 0x82c50f8c4b1ebe) (w 0x225c7c98835002a 0x14bc312888b111a 0x3e14288834f1dc2 0x2c6c0414d458a22)) (q (w 0x51c6a2818d0a22 0x2b3424d8f669a8b 0x14446a2854f145a 0x2cce1de8b331f1e) (w 0x1a9c3e187df1b19 0x6d42eb8edf0a92 0x187c3a886dd0ca6 0xc44ae8b350eea)))) (q (q (q (w 0x13b423a847708fe 0x1824545853f09ca 0x1ef43e487cf0b76 0x35163ed86d10fa6) (w 0x175c54dca9b0c39 0x12641b78c630d4e 0x18942888d45031a 0x2ccc79c83bd0a5e)) (q (w 0x3b2c62b4c638f96 0x1a4c19b8c7f1f22 0x318c50f852b0996 0x318e59983bd0a5e) (w 0x2b645458e350869 0xa441b0804f0932 0x12fc2658a4f0c7e 0x20c295836f095a))) (q (q (w 0x16ec288888b143e 0xef45998c63028e 0x28b465583c8809f 0x287c666852b02da) (w 0x10d629780151e5a 0x20c599c18d1635 0xef4288804f1f0a 0x29ea027cc63028e)) (q (w 0x3d42631c005018e 0x14f423a8c25036a 0x126429785110a7e 0x3e242978ee11d7e) (w 0x188c55d8a649957 0x118422f8459036e 0x2aee0ce853e8c47 0x188c3b08d4588fe))))) (q (q (q (q (w 0x3b242a78a2d0a56 0x1f3429785111956 0x6347544cab9112 0xae44b185971752) (w 0x132c31f8c631266 0x10d450f852b097e 0x3ce40ac852f0a22 0xd3c1de804f1956)) (q (w 0x2826504881e92c7 0x14f423a847708f2 0x32ae44d88790a7e 0xcfc3118e410d25) (w 0x6640ce87870ec2 0x22244b186771956 0x14441de804f0f9a 0x3b12027c52f0c4a))) (q (q (w 0x22a41a7853f1bbe 0x16ac4c343bd8fba 0x21d40cf83bc92c7 0x13c3ee88990a22) (w 0x36362888f589957 0x1ce4499cc631265 0x67431f87970ee2 0xef425f84cb0332)) (q (w 0x3ce421a8a1f0a56 0x22640ac85111b1a 0x13c45487dd028e 0x1dc21dec34f1956) (w 0x377e0a3889914be 0x18fc57989330d25 0x377a499c4bf0996 0x188c6efc771033a)))) (q (q (q (w 0x363479c89330a56 0x1f740a38cab077a 0x14bc0ac804f1152 0xddc75c404f869e) (w 0xddc43643bd90c6 0x21b2311c08318ea 0x2702655c86f06aa 0x2a92311c0830c46)) (q (w 0x1ffc46688d10da2 0x1a9c4dd86a70ab6 0xef47148cab06ee 0x3df42888623028e) (w 0x20a4ddc04f0a22 0x3caa09ec37d027a 0x12647c949c19ece 0x8cc4a7888b106a))) (q (q (w 0x150c2a78d9f002a 0x1f2c7b3849b0c76 0x3ae4350836f0c8a 0x394c4498891112e) (w 0xd547bf4cab8c4a 0x10a41bd823a86ab 0x3d9c6e584e5085e 0x2b243688147149e)) (q (w 0x22bc46688d10faa 0x18946558e2906aa 0x8ee4dd804f0a22 0x2b2458686791679) (w 0x229c450867988fa 0x8ec44489bb9146 0x2a0a11dc04f0a22 0x1f2c3e487bd0da2)))))) (q (q (q (q (q (w 0x2a4c3e34cab828e 0x1a940a387d71956 0x2aa2655c0830d4e 0x29bc2728b3b0d3a) (w 0x162423e8ac90da2 0x218c430886f10d6 0x32ac1bb83790fd6 0x21cc79f87da8d3b)) (q (w 0x144479c869d1957 0xae234ec23b009e 0x7e41794d8d8952 0x2ccc6e541f9862a) (w 0xc5644987d71f0a 0x6340db81b51d5d 0x1444041836f079a 0xfd43644b338a5e))) (q (q (w 0x2b742a180311456 0x1b442c48b2d09ca 0x1f243de87d10d36 0x5243e787d30f96) (w 0x28ae288814b028e 0x1f2c3c281991d69 0xc545158b3295bb 0x3ce40ac869d0a22)) (q (w 0x372a18ac04f0476 0x2d440c687db1636 0x144418a889711ae 0x10da18ac04f0d3a) (w 0x78444f870707e6 0x175c2f28653146a 0x1a9c35283db08f6 0x16ec2888a93154a)))) (q (q (q (w 0x22243fa889b10f2 0xf6e45388a306ee 0x2cec35282c70d05 0x15242b7821b1506) (w 0x185c272895d0dba 0x11f434d8a6f0da2 0x16ec312851115ca 0x22243fa889b10f2)) (q (w 0x8ec79c889f0b12 0xc54453804f1146 0xef41aa87d48477 0x13c2888623028e) (w 0x1f2a18acf39058f 0x376a1aac863162a 0x2a8c1c443bd881e 0x3d9c3e387d106ee))) (q (q (w 0x10de0ac85110936 0x12bc05d83bd0e39 0x51c7b38ac906c2 0x1f1c43585430466) (w 0x114c2e685d110de 0x175c2ad83770882 0x132c35086a50a56 0x10dc4c58a150c8a)) (q (w 0xc54163815906aa 0x8ec02786250a22 0xb1e06387ee8177 0x285218ac33319d9) (w 0x1184532435599d6 0x15d431d43bd88b2 0x27d429f44378d1e 0x33f476581ad08f7))))) (q (q (q (q (w 0x1a4c19b833f1cd2 0x188e6ba834f15e6 0x1f5a329ce530d41 0x6dc23d469d987e) (w 0x2c245f84707831a 0x2c2463a8d388fdf 0x1c1c3f7c7ef028e 0x188c322865f0ca6)) (q (w 0x14446ba852f1e72 0x188e11d80bb009e 0x18ec31e83371b19 0x1fba50acaf30d26) (w 0x191432987071876 0x2c246a347ef86aa 0x14fa383c7071876 0x3e1a515c511031a))) (q (q (w 0x1f5c23e8a2b1876 0x14440c68f8494cb 0x30ec5848e109507 0x1fbc3838a651506) (w 0x24cc1f7865f08be 0x188c297815906aa 0x33ac027834f0a22 0x14fa05dc23b0176)) (q (w 0x222423e85111eea 0x188e02780bb1146 0x35d475f849916a1 0x14bc11d86230a22) (w 0x13c05d88a31112 0x222423e8a2a8e0f 0x2c2475147ef9146 0xd5432f87ef1876)))) (q (q (q (w 0x188c29781590e0e 0x2ee027823b0176 0x11f411dc19f0a7d 0x21d4383c7dd0c47) (w 0x226402788d90a22 0x2ea440847ef8176 0x1e5c5848a2b991e 0x6740c681990ee2)) (q (w 0x14bc3ee847d0a7e 0x2ec44c88d90fde 0x3dea027c511009e 0x3cfc3e540bb8326) (w 0x1f1c38e8a3e8fdf 0x5242ae86510da2 0x18940418389028e 0x20c417385728107))) (q (q (w 0x293c29d8ced08ce 0x3cec1b083070522 0x21843e3886b028e 0x20c1bb837b0fd6) (w 0x17342e885430466 0x20e65585bb0c12 0x1a6c4378f3f0fad 0x32ac0418a8b1e42)) (q (w 0x22243f788628107 0x222423e88a285cf 0x19460cc853c88cf 0x1f5a34dc7850f96) (w 0x14f456487910332 0xb9c2cd8f768fdf 0x262c47484e30a22 0x33f251fc04f09a6))))))))) (q (q (q (q (q (q (q (q (w 0x6d45d48b091746 0x20c1ed886494cb 0xb9c51f8f39143e 0x144427f8acd14ca) (w 0x262c406852f09c6 0x117c220815909a6 0x20e02784c50a56 0x2922173cf7f1199)) (q (w 0x23a42cd43db885a 0x1a6a541c98b147f 0x20c27c859b0fde 0x1444269898b11d2) (w 0x2b32041c04f09c6 0x234c2a7859b9ed2 0x2b2430f88d88d37 0x23a444c84e30a22))) (q (q (w 0x1314295845f1182 0x1e3a027c083009e 0x20e4af88d11512 0x1e12549cc250a79) (w 0x31c3214aa3952a 0x2d45304aa5978e 0x222c3d487cb0e3a 0x11a46a687d494c3)) (q (w 0x102c2578a6118ea 0x143429f853d1c6a 0x144458acd651382 0x24d413c4b1b8c4a) (w 0x340467e83050c6a 0x391c07f8d3b0416 0x2d744e04b33802a 0x3c4429e8e3509ca)))) (q (q (q (w 0x1f2c0c581470806 0x1444445888d112e 0x2c6c1a7804f0c4a 0x62c2cf862096bb) (w 0x11d423e82e71e9e 0x2d7458d804f0a7e 0x1aa45224c3f8a22 0x126c7a7863b0316)) (q (w 0x11d423e89c105ce 0x2d7461f854f0a7e 0x2d7658d804f0a22 0x15844c584db0af9) (w 0x2340504c3f8abe 0x3e407e8f2300ca 0xfec4e0849b09c2 0xec00a8e73031a))) (q (q (w 0x4aa655cbe91d3e 0x7926bac0d501f2 0x201460783fd17aa 0x3fc373813109c2) (w 0x190c3318d75178e 0x153c4e0849b0c76 0x62c00a803b1956 0x13c2888f3d1d3e)) (q (w 0x39cc5f4818d069e 0x2cc1ae46e796ba 0x352c1ba831f030a 0x226c43c87ab063f) (w 0x27063e688a70fea 0x2ac6b180650fed 0x6cc6ba8db51ebe 0x228c3b080150076))))) (q (q (q (q (w 0x11d423e847f184a 0x62c1a7853f0a7a 0x22244328f751382 0x13c28886e7113a) (w 0x27062f68a448dcf 0x153422f89b70a59 0xf8c3894b5d946a 0x1f2c23e87d68e27)) (q (w 0x29e62888a789957 0x11a423e8d4d0fad 0x142c28684af14c2 0x14f429f8e350816) (w 0x18942888d6514f2 0x374c4c94a61809e 0x29e62f68f2d0c3e 0x21943d5831f0f99))) (q (q (w 0x21e444d87f5114e 0x3d9a6b1ca61063f 0x363647880e91722 0x4c05a84690e2d) (w 0x293c7948e350092 0x51c47889131ece 0xd3c4e0853f1956 0x149c1f785110b76)) (q (w 0x1b9c6b18529029a 0x27044514d9f809e 0x367c444853f08fa 0x14a4293814d07de) (w 0x1b9c02785111ac6 0x374e0468f229b3f 0x293c13184290bd1 0x16242728a6f0c2e)))) (q (q (q (w 0x21cc437847d1592 0x10a643388610f8e 0xff404781f7005d 0x9340e6856f1ae6) (w 0xec57185d10a86 0x39a46468e6a8bd3 0x28d42a68b330d52 0x17a46ca843a946b)) (q (w 0x1f5c2c48a6f0bae 0x3c84214819f0fb6 0xec6ba89c1146a 0x100c7ba8e9f002a) (w 0x14a4293814d07de 0x63478f8be91ce6 0x144437385bb1b3e 0x10a60278699069e))) (q (q (w 0xb1e26e82c71285 0x24d42f4c2790029 0x2f5c16c83ab0dcf 0x15dc2ba84e1097e) (w 0x10dc2704a359cd2 0x14b41de847a886f 0xccc0de8437097e 0x1a3c288859d146a)) (q (w 0xd3c4b282c70cb6 0x287c29643bd9ce6 0x153c1aa89b7191b 0xef632d8713077a) (w 0xbdc16886e71009 0x168c2a7863d1cd2 0x33ac1a783bd0316 0x196c34789651462)))))) (q (q (q (q (q (w 0x39121dec04f0852 0x38444ce84531276 0xd542f68c3318ee 0x33ac4b2871316ba) (w 0x14fa373c65b1462 0x36366c6893b9956 0x22246cfcb511145 0x38146a08e9f1b1a)) (q (w 0x62c2d484151bc6 0x28c416383bd0dce 0x196c4b28ceb0d1e 0x13c1a785110852) (w 0x15d42bd8cb2877b 0x31bc15c80c709c2 0x287c2968a2d1e2e 0x32ce0d18b148853))) (q (q (w 0x10a61a784290029 0x2f1c6c6cc630c85 0x1c4c1a784290a9e 0x10a425f8c8c8853) (w 0xae2214c04f077a 0x3c5c1cf8ddb98c6 0x38162968c4f097e 0x2d742f68a1f0c3e)) (q (w 0x38641de834f0852 0x2fca214c713009e 0x2efc5d3894d191e 0x32cc58a8e11831a) (w 0x11f45674b159c32 0x22243d588a30f9a 0x2b3c58a8014959f 0x32ce0d18a60962b)))) (q (q (q (w 0x13c70c8e1114c1 0x25346478e5894c3 0x32ca5d3c195174e 0x14443128b1514c2) (w 0x542888acf009e 0x10a61de842914c3 0x6340db81b51d51 0x10a41d28511079a)) (q (w 0x3ad2214c04f077a 0x313c7af4acf8932 0x82c741880518a2 0x28b478b854f1aae) (w 0x38646528a1f0a5a 0x13c1a780150e26 0x8a46268014962b 0x313c7418c290652))) (q (q (w 0x287c2f6861f15c6 0x1c4c0278e19162a 0x34ec77c8300962b 0x32ce07f832b1c8e) (w 0x144465981a31d69 0x10a458a80151c32 0x2fca58ac04f077a 0x27b46528cbf1b6a)) (q (w 0x27040c54e11874a 0x52720c529029a 0x10a41de804f1c22 0xf8423d4429962a) (w 0x13c1d285110932 0x10a41de8b151c23 0x12fc16384e08853 0x117c2d1857507de))))) (q (q (q (q (w 0x3a0c2f38c330a9e 0x28c450a833719fa 0x196c4b28ceb0d1e 0x13c1a783bd0852) (w 0x10a672e8862877b 0x22c22f3caa310c5 0x2856446898b1ed2 0x1ed2551c14d1049)) (q (w 0x10a4564886f0352 0x2b242f34b158a7a 0x14f447b8e459d3a 0x14f272ec4e3142a) (w 0x22d2722c4e31c8a 0x358c58d4e699592 0xc7e739831f1ce6 0x397258dc1610785))) (q (q (w 0x134c18f85291506 0x2a0e288804f077a 0x14445418a771c89 0xc7c29488f70316) (w 0xef4269898b009e 0x29dc7ba8a9294ef 0x262c18f852911ee 0xef4027851109a6)) (q (w 0xef42628c8c863f 0x209650f882494ef 0x6543d48ac90f69 0x29dc29e8d651e6a) (w 0x29de1de84e30a22 0x2584541c99b0315 0x29dc027831f074a 0x1fbc56e4c8d877a)))) (q (q (q (w 0xe944b088f7191a 0x138c2888a770a52 0x29de027831f077a 0x13142968a1f14c1) (w 0x3842530c31f077a 0x29dc53085291546 0xc7e18f83bd009e 0x23dc3c386510f99)) (q (w 0x138c2888a610a52 0xc7c02783bd113a 0x10a423e8e9c863f 0x153c3f0853d0a76) (w 0x13e427184d30c76 0x1314296845f08b2 0x13c1de831f0cb6 0x169469647e18a22))) (q (q (w 0x250c31d88050a9e 0x2c4c74683a309a6 0x2f5c29683eb0fc2 0xc7c027865b098a) (w 0x144429e47e1877a 0x227253bc4e314c3 0x1f840c58a15942a 0xc7c27a804f0a22)) (q (w 0x134c31f47e1877a 0x32360d1853c9547 0xc7c28884f909c6 0x5340c54d2d877a) (w 0x13d43f08d2d0a52 0x13e02783bd063e 0x1f1a18fc13b14bd 0x218c43687a514aa))))))) (q (q (q (q (q (q (w 0x21bc4ff886c877b 0x6843cc47e190ea 0x2ee0c780bb0eea 0x2c344af86451595) (w 0x1f5c3e5818f885a 0x29543ee4acb8faa 0x34b644c87bb11a6 0x2114643c13b190d)) (q (w 0x358e3ca87b90fb6 0x38463d48bbd0f95 0x3916156823d1009 0x5940b68df906d6) (w 0x397623f8ad682db 0x3a363ad8e83885a 0x5b442688570f8a 0x3db47a786210b42))) (q (q (w 0x27f654889fc9d3b 0x31d22f3cea50bcd 0x13a423b871d0282 0x2a2c29f895f09ca) (w 0x2f546af8f8c9dbf 0x82c625827904fe 0x3b2450f8b689abf 0x14443e28edf10ba)) (q (w 0x217c42888530c4a 0x67c3e24ec990ae 0x21344248ec91df3 0x121447f4ec9809e) (w 0xe1414384e509d2 0x2724545853f0702 0x1f2c41a875f152e 0x222c43b87f1112e)))) (q (q (q (w 0x1dbc3b18ede850f 0xa1c7c18e230ed2 0x7c13f4287996e 0xdac7228368996f) (w 0x189428882869c8b 0x282c1248d309dbf 0x40407f8cf31e1a 0x82c617830515ce)) (q (w 0x3b7c7164f0d8566 0x292c76485111e1a 0x310c7224edf9eda 0x2a5c7b84f1193fa) (w 0x2dc61068b709e53 0x54c0a881cd1661 0xd8c61e81cc9e77 0x30f61018bb717aa))) (q (q (w 0x336c7288a97180d 0x14442a98c3d1022 0x27f41cb839306de 0x181449e8e519e76) (w 0x2dc479d89fd072e 0x3b7e2978ec91dbe 0x154c61e8f3d17e5 0xe4c1cb8605127a)) (q (w 0x2fa45b88f3b13fa 0x18162978ec91dbe 0x22242888da50ec1 0x2dc45a58e509b4b) (w 0x18144278f751b4a 0x1816297804f0a22 0x52143c2871c59 0x246c12946058c0a))))) (q (q (q (q (w 0x11cc24d8aaa84a7 0x1c72555c42d12be 0x40c5114da589ca 0x5440e6420f841e) (w 0x38b648585e100ba 0x2c22302c6051f11 0x3b846a18ecb1d3a 0x18fc2a78b0718de)) (q (w 0x12fc2658a2d098a 0x13c65f8a1f0a56 0x20d449787849ca3 0x394400a492f8f96) (w 0xf32728c6050a5e 0x3b8400a8e9d82da 0x213c44e8f89071e 0x14bc302804f1ca2))) (q (q (w 0x126c6db83da8c0b 0x215c42f885912be 0x7426dbc511109a 0x2a444fe8e5182a2) (w 0xa1e5f482869d93 0xe5c2a98c3d1a85 0x30fc5b88ec90726 0x18946db8f0d050e)) (q (w 0x2bf45664c3d8a22 0x5461f8c3d145a 0x13c297860502b2 0x30f626e8a2295fb) (w 0x23326dbcd7d040e 0x1d5c5014edf88fa 0xe0452481f50e5e 0x216421689ff08fa)))) (q (q (q (w 0x215c428885f1092 0x3c362b387e7109a 0x1694140823d19f9 0x8342708583004a) (w 0x3440e84f4f87fe 0x18d460a84df0492 0x169451886950b06 0x5c41cb8cfd0406)) (q (w 0x1c247a78ec902d2 0x3d3e09a850a82e3 0xe5c67e4f5186d2 0x18cc5188f510726) (w 0x14440b8849b0c72 0x33f411e827282e3 0x3b241068d190b4a 0x37de1018df69d93))) (q (q (w 0x37dc67e83971d91 0x135c22f84610e12 0x157c0b88b6909a6 0x5c628886251e1a) (w 0x246c0a881cd06cd 0x38824feca9113fa 0x27f40b483971906 0x2ecc29583eb1882)) (q (w 0x14447868171145a 0x2bf4302804f0c4a 0x54c72841698a5e 0x11c42168ede82e3) (w 0x81c17f4afd88e6 0x1fca5d9c2b31a66 0x38b2641c15302a2 0x90c0054e21841e)))))) (q (q (q (q (q (w 0x5a60b480149ca3 0xffc1068ab10b05 0xdbc7744ab193fa 0x228c45085d91562) (w 0x2224454884f103a 0x14bc027851102d2 0x10c11c41698c0a 0x1cbc25486ed0fd2)) (q (w 0x96c5168acd1882 0x29242e0854303ea 0x216421685d913fe 0x1444426885710be) (w 0x16e20fac5670c4a 0xffc106858315d6 0x540fa838f13fa 0x5a4027860502b2))) (q (q (w 0x8cc60041f58a5e 0x27f462085430b7e 0x228c2ec881d071e 0x7d4454884f1142) (w 0x5a4302852f009e 0xf8472e875a83eb 0x27fc1b7825b8f8a 0x215c42f8859085a)) (q (w 0x2c2461845b9909a 0x27f461f8e4502ca 0x54376c38f0dfa 0x20722dcc5110b72) (w 0x7d42dc884f0dda 0x1814297804f02d2 0x21344af885682d3 0x23c05141f58a22)))) (q (q (q (w 0x20a051c2870366 0x3d0405185e71d3e 0x3ca2051c54f0c4a 0x3ae434d8e29033e) (w 0x27f41b78f2b0fc2 0x7d431285110146 0x14bc3028acd0936 0x14ac2308459009e)) (q (w 0x540b4854f145a 0xa1e19d8a8e8147 0x3aec56e818d0105 0xda472282ad050e) (w 0x541c7850b026a 0x14ac1f584610146 0x14bc027851103ea 0x2b34254849b0c0a))) (q (q (w 0x20e0b4854f145a 0x20c44489bb1151 0x63a041c6050a22 0x216442688570a22) (w 0x3c7c29e40a390be 0x224c4478a6b103e 0x222c43b88991ca6 0x118623e8ad883eb)) (q (w 0x3c443b545b99ee6 0x299c72e836f026a 0x63c565886f0bbe 0x16e43ea418f885a) (w 0x23620c7c18f119a 0x1fba2dcc8750e0e 0x16e40c784e309f2 0x14ac22081f507d6))))) (q (q (q (q (w 0x13c051854f145a 0x18140b480830cee 0x5428886250a5e 0xe3c37e8e9c831f) (w 0x14ac1f5818f002a 0x1814297804f0146 0x20c0b4854f145a 0x2cf42c5881e8147)) (q (w 0x176444d88791592 0x1444295844108fa 0x222433b8a2d0c4a 0x181445188a11152) (w 0x153c04180a3113e 0x86c2b7408382d2 0x1b7458083c30a92 0x2cd44ae80310cfa))) (q (q (w 0x11dc1c284e51532 0x2a0454b853d1642 0x21543e2819f0a7e 0x189428888491e72) (w 0x21343f380830b76 0x217c42e884b10a2 0x376a051c609009e 0x131421a863f18de)) (q (w 0x56479c84bf0996 0x20c0518a1f0a56 0x11f411d87c48147 0x28c42c85111092) (w 0xa320b4c04f109a 0x63e36d85e50de2 0x2b9430886170fbe 0x2b240ce84e509d2)))) (q (q (q (w 0x214441787c515b2 0x11f41db885f1096 0x17220fac8590b12 0x24ac1838f051bc2) (w 0x1dfc30885d714c6 0x150c2c481f514ca 0x3ce4596885508fa 0x28c42c816902b2)) (q (w 0x214c041852f0a22 0x28e027885d109a 0x1dfa0b4c1af1649 0x28c00a41af9262) (w 0x7d61b78c008147 0xa36189823b877e 0x10d622f845312e5 0x2ec40468f6d0c41))) (q (q (w 0x9e413e82010396 0xa322a4cf2d100a 0x21bc42087d7033e 0x3c7c14645b991ae) (w 0x31145f445df906a 0x177e2ef8b51033e 0x2b94537818f0c2d 0x2d442c487df033a)) (q (w 0x20c43e386d108fa 0x219c431886110d6 0x1f6a0c7c5df10ea 0x63c44b88730c46) (w 0xe3c600418f8b72 0xab415b8549031e 0x28b46be863f0a86 0x53425684bf0996)))))))) (q (q (q (q (q (q (q (w 0x92c79c84350a56 0x28c041852f0a22 0x63e1898a208147 0x14aa051c0a30029) (w 0x35f22dcc3eb07da 0x21622efc4bf0996 0x11d423b84791412 0x67c29e853f16a2)) (q (w 0x212c42f88490f8a 0x38e22f2c84d10a2 0xadc0b68cfd1662 0x28b4384863f1462) (w 0x2da425f84cd0996 0x16e412584350a56 0x1c245188d3482db 0x52302c4bf0996))) (q (q (w 0x19dc2f2852f02da 0x189402780830146 0x132c1aa45e58a22 0x16e40ac852b16d2) (w 0x188c21a80148c47 0x14ac5b489328c47 0x20c79c81590146 0x23e234dc5e50b72)) (q (w 0x66461d877f0b6a 0x2b245a884e3031a 0x1f1434d8a1f10b2 0x28c0278511109a) (w 0x17940418f3902b2 0x2a9c0b28b0882b3 0x28b43848e0282cb 0x287c29584bf0996)))) (q (q (q (w 0x188c2dc8165147e 0x28c29785e502b2 0x2072051c0831e72 0x15220acc52b086a) (w 0xab415b881d0496 0x14ac25f84cb0c7e 0x367c79c889d143e 0x222404185111eea)) (q (w 0x596051804f109e 0x59440e838f19c1 0x13c42780830a5e 0x5b440e41658146) (w 0x213c041852f02ca 0x5620b2c04f0146 0x28c42781650bbe 0x3692041c04f0106))) (q (q (w 0x67c29f853d08ee 0x1b4463a80b90f8a 0x2144288885d12be 0x28e424884d10ae) (w 0x14f20acc56910ad 0x6a453b416589c6 0xb1c51a416d8f46 0x21240b689650d1e)) (q (w 0x2da437c416d8cb6 0x5640b685290316 0x189428880a30cb6 0x213442788530106) (w 0x39e43e240a3809e 0x213442b884f0f46 0xf843ad416d809e 0x5b41d2825a858f))))) (q (q (q (q (w 0x21344278857085a 0x28e04180a3009e 0x62c5b486f902b1 0x21620acc16d0a52) (w 0x144450f825b96a2 0x13c3d181a9109a 0x1acc2f6825a8a93 0x131463182b905a6)) (q (w 0x14b425f84cb1e2e 0x1e8c5ae81a90a92 0x213404185110e26 0x6a602788490146) (w 0x96a2a4c2cf0545 0x62c3e2819f1382 0x20c28888490352 0x13c051884d10a6))) (q (q (w 0x187c4128e048353 0x1c4c42985ed143e 0x28c0d4808316ba 0x1f140ca825b009e) (w 0x13c42685110f46 0x11f455d82c68ad3 0xe9472087c510b2 0x20c28881a90ad2)) (q (w 0x28e051804f109a 0x1e920d4c36f077d 0x29543ed42c7977a 0x36ca2b4c7b911a2) (w 0x102c2dcc4e501e2 0x14fc29e81851c6a 0x168468c891a8bcb 0x30047768249135a)))) (q (q (q (w 0xadc1df836f0d66 0x132c5168f17055a 0x395c40d8a1f0a5a 0x39cc2888a1510c6) (w 0x1b22311c0a30106 0xc4043808901e2 0x640228bda8d37 0x2aac52b8c750706)) (q (w 0x3a405a83bf123a 0x66189895f05e2 0x142469c82190b01 0xefc1b7838306fe) (w 0x1f5409d8a5f0786 0xab400c87ff115e 0x3c5c26285430522 0x287c29684cb145a))) (q (q (w 0xc4c2888e290c12 0x11dc23c8da48033 0x179429f853d0282 0x1eb43d9879912be) (w 0x15a431285110032 0x144402783bd0a22 0x188c05180831ce6 0xdfe5ea891a8033)) (q (w 0x16841c1cb390c41 0xefc1b785091d46 0x14b42658f17055a 0x229c4328313143e) (w 0x20c2888e730032 0x4ec2f240198146 0x222444b87a90f96 0x29543da43bd9116)))))) (q (q (q (q (q (w 0x15a629f847d1956 0x15a4311cb511199 0x39cc6cf45699ce6 0x39cc1de85698ad2) (w 0x6631285110032 0x20dc3d08e790f85 0x6600c8835107e 0x144450a871314b1)) (q (w 0x153c4db852d08b2 0xef200cc0830032 0x642b488350852 0x20a00cc5110c4a) (w 0x6943a843bd96ba 0x92c14641a58f32 0x1f6c6348e42851b 0x92c14688a70f72))) (q (q (w 0x1ec226428d802a 0x20dc3d087c31c86 0x39cc00c80a3051a 0x1ec4e88816851b) (w 0x1e9443287c71c86 0x6600c80a3051a 0x1c11e8c511cd9 0x34642cf85a71d32)) (q (w 0x25844fe820d1882 0x113600a828d8736 0x391478885ad13e9 0xdc23a8135084a) (w 0x179c29f85e509ee 0x222444b88350f96 0x27f41fe86251116 0x1c2d683828ad3)))) (q (q (q (w 0x153c6b585111832 0x126c4af86228707 0x3ad427b80fd09c2 0x27f41c18d9f07fa) (w 0x25840c5844d0ad2 0x28c00c80830736 0x1a1c1c0150a22 0x153c6fe8d6b192e)) (q (w 0x25844fe828d011e 0xe0c5f480150736 0x28c1cd89610316 0x3382146c0830032) (w 0x28c14680150736 0x200200cc0830032 0x18dc146c39115ea 0x31cc3ea43838952))) (q (q (w 0x188404e8dea87fb 0xab440285a1044a 0x6ec50f852d1e2e 0xe441e4834b12c2) (w 0x14445678391079a 0x20c05180190722 0x63452c8eb48697 0x26dc29683cd08b2)) (q (w 0x2584288834b0a9e 0x20c05180190722 0x2fec3a5434b8e26 0xe441a580150792) (w 0xd2e04180a30032 0xf340c681b71d51 0x641c8834b0a22 0x1d2a226c0830146))))) (q (q (q (q (w 0x11340da8a8f1612 0x20c00c80a30696 0x11361c88ce08697 0x15a64db8ed50a59) (w 0x28c00c844d0029 0x31da00cc34b0106 0xf321a5cd6b0b8e 0x18122d3c3911bf2)) (q (w 0x37dc00a45e5898a 0x134c26b863b0a9e 0xe541cc8e271462 0x386432d85e517ae) (w 0x179e1cc8bfa8bcb 0x350400a8a311c4e 0x28c70c85e509f2 0x179604180190cb6))) (q (q (w 0x28c4302c4d31285 0x114c2e88e2706c6 0x14b435783950732 0x1422311c65b17ae) (w 0x28c41aa8e270732 0x188c25f84c50e12 0xef42e9855f0e26 0x6432d80a30bca)) (q (w 0x38dc08243bd8106 0x2f5c1aa84bf086e 0x3bb44158bb90e26 0x25945188337067e) (w 0x35544b0845f16d2 0x28c1de8b130722 0xef604180190cb6 0x16a464a8c010029)))) (q (q (q (w 0xe6c4b08b690d1e 0x34c400a44378cb6 0x10dc2e985f50b8e 0x25840c585291baa) (w 0x14a429383d10736 0x20c0518019077a 0x28e6af80148033 0x3fc4c88c1917e9)) (q (w 0x28c2a781691bae 0x1f1472e875b0922 0x1f140cf825b10ba 0x62c42b842d1092) (w 0x214c427884d02da 0x64041804f0a22 0x178402e890a8147 0x137c766890282d3))) (q (q (w 0x5b61058c1f1446 0x25bc70486ad1b6d 0xacc58b43bd8566 0xf44080815487a3) (w 0x5b401583bd04a6 0x1c4c70c820f1666 0x5b62ef852d08be 0x154c2f0816902a9)) (q (w 0x5b42a78f4d14d2 0x177c041852d143e 0x520b6c0190146 0x5b41cd8e2d185e) (w 0x6404180a30566 0x96c4298a788147 0x20c288871316ba 0x1f140cf884d0146))))))) (q (q (q (q (q (w 0x20a0b6c04f1092 0x5b40c5825b1382 0x213442487c5033e 0x20c027851110a6) (w 0xe641ab416d8146 0x288c1028a1684a7 0xac1278e271d9a 0x117c22984350ba2)) (q (w 0x38642b48b5d0a5a 0x20c00c82530bbe 0x8141a5834c8057 0x40c6878a230d82) (w 0xe6c0a68e2d1216 0x28c0b6802b0a52 0xf82051c0190106 0x3a9c328414d874a))) (q (q (w 0x214c00a8cb30efe 0x6405180830f8a 0x13820b6c511009e 0xcac2a7857b09fe) (w 0x3bfc0808f4d171a 0x2f5c389828d0706 0x169c1c885df0566 0x5b415980830146)) (q (w 0x40c50c425b8032 0x37e47108e2d1ad2 0x96c760824b0056 0x5b415983911002) (w 0xae00c80830146 0xac32d851102b1 0x213442788530106 0x9745fa40a3809e)))) (q (q (q (w 0x378c0c58b69145e 0x566429865b0a52 0x24ac4748ecd0dcd 0x15a401580190c4e) (w 0x214c00a80830bda 0x20c00c802b02b2 0x2b141d5416d809e 0x20342698bd7133a)) (q (w 0x2d740b68355098a 0x214c05181590e26 0xac32d8019009e 0x2ecc67e40a38106) (w 0x7440b483950732 0x35f42548be3041e 0x135418041598cb6 0x153c1298d3312ca))) (q (q (w 0x2f8c1598d7d02b2 0x24ac2a741598cb6 0x331c6ab8ed91d9a 0xe7c1d1801517ea) (w 0x2bcc5b4845f1866 0x214c051832d1626 0x64015865b02b2 0x69200cc04f0106)) (q (w 0x27dc44b402b9ec2 0x30bc08081cc809f 0x3b443ed4083860a 0x56613e80148147) (w 0x16ac514416980f6 0x16ac19e8a7502db 0x2da0d2cb1303d6 0x304070420f8112))))) (q (q (q (w 0x28c2070c4d10c82 0x9ec00a42538cba 0x213c5de87a284b7 0x9f4013821684f7) (w 0x2f54048827e8697 0xcdc5f94357842e 0x36e413e4383867a 0x23c46b343bd84f2)) (q (w 0x7dc20443d1830a 0x10d603281748813 0xc221bc5c71829 0xd0a25fc4e709d6) (w 0x144c6c944d585ba 0x15a662580148aa7 0x1a4a2d3c3bf060e 0x348a2efc327165e))) (q (w 0x16a42f142a7854e 0x14fa2f1c6950d26 0x61a2f2c4770a2a 0x3ac36446238272) (w 0x361402686c88c83 0x6a357c53f08de 0xcc44b1861d144e 0x360c1e90b56)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(10,174),(12,1990877),(13,9298280541963551178924),(14,2109625644654627942976574546575431),(17,133606165790750),(21,85771571175457),(24,15052993570294320398402),(30,4888595568657767060404891605606545),(32,50780788066544879878111366),(39,1135043461780512846),(42,1058470168991449227),(63,140209462798946759277243443057511129825297),(65,6752310067930112245898),(69,193138594659002634868287946758),(77,114910240563337),(81,9298276008122253246514),(91,282270278373146871828672757766),(93,105563586494497),(95,8117414157133615882380),(100,116010826260627),(111,136904701657289),(112,40546383056589018126502645403584004248),(122,14462490561363849658374),(123,828762948898070675),(138,1139516820946133145),(140,355801964828868625),(158,8965680620359905665053),(166,139101174210705),(167,14955417426364607916704153666395979791),(171,12483526811),(172,1392782),(175,9135411188751258165245873797788206449078548275226),(176,1116992773347090489),(178,14563377184),(180,1392655),(182,1121528812863496361),(184,1022419930287661190),(197,1139536064882999453),(199,73446708122085550532780070),(209,10470228001),(210,1121529364297031849),(212,103908211359776),(213,702640711069343769),(214,10201727009),(215,6862873374452841963534),(216,9664208929),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,102816082640957),(252,544992183451983894),(253,1139544311555596466),(254,1324114368224616454),(263,18943101413719356199588435142595698698),(264,819750800968704134),(265,1035927981531660455),(266,1035923583082487942),(267,1035927981128999046),(273,15906463915),(283,6383294111765278867592),(284,1342104577746755594),(285,6899870506965013037088),(289,102815948316811),(291,1044953873154768926),(296,837765199746654346),(297,1121529912375287977),(298,1053944578930204810),(301,11409866894),(302,1121529912375042229),(304,1058448728716075162),(306,2332724720236450689190755142156294),(317,6862891388849807941646),(323,869297543762387097),(326,9334921798841399476370),(335,623996742129952887595940380728),(336,11289920813158069854226),(337,2515266397298923014271456770277404),(339,101167352160403),(348,837769598330101906),(349,1103514961828012178),(350,1089973376486105234),(354,112434676557185976996888658),(355,58034195135515950376542222),(356,563016479981961241),(371,8855491059272215289915),(394,136901480038553),(399,3357663223379967320081),(419,1116998273120780440),(421,8486322025257252487335),(426,9187577558973267247304),(427,8486322025257118072966),(447,8965959891371196465286),(449,9187505475537685831852),(452,68727262109756),(471,1135012671898730652),(472,12953518113),(473,9298028310144627318940),(478,1049465169229766826),(482,68915893003521162271383720),(488,6862891406991749799958),(493,4612194984015730270287),(496,106115489833105),(507,4612231017211399823410),(508,12027736547206386761800),(510,128648162664478),(516,108809485518330779562426408),(521,7416487435122425118868),(526,138554573168781),(532,105563585888289),(536,1139547611097038878),(538,66496823744058005491163275),(539,8744815161657745858729),(542,4612208498113818263597),(550,1139539911294541999),(554,8892398125847945208020),(558,51989713904173907562283144),(560,563012081935835168),(563,16106864721),(573,131951059763232),(576,9335151509361906786461),(583,1085492868750647441),(587,16107839632),(588,12953550881),(592,1522266157712302098),(593,623996742166823858302160109778),(601,112434676557185976996626482),(604,2535600816102142132265419658395682),(606,133055471313042),(607,15052993573043099418649),(612,455616342022563348727372857480),(618,9039769388963176186008),(638,139104395567134),(643,4243192539749491818523),(644,1139544862318100653),(658,2515266406971510306941989988876316),(663,16913244316),(664,648580474654162974),(667,563012083009781839),(675,194620672491619),(676,2515308499047396165929477815418908),(677,16242262243),(679,15705358563),(680,16242229475),(681,307042076882487435244375392300),(692,15503655095),(704,277328793864097631546246447120),(710,139104597278893),(711,8412584596254762442891),(715,106115221397649),(716,136904701657257),(717,5111781311830288920183047419813967),(723,1040432123599093792),(727,9335174029561080512725),(728,1117024664621465800),(729,1117024664621465768),(730,1080992019110232232),(731,1117020816129196200),(732,1349350269887634802329223172947830304489553943),(740,828762946549137542),(745,9335174031210683580598),(750,247715573772009497),(751,1121515066753458342),(752,1094478076094898330),(753,75264524628593670587252920),(754,50033081294880),(755,139100771705005),(756,1392806),(757,307042983687456028022492430370),(766,1121528812595183789),(768,1135039063399415980),(769,1080994218401956012),(770,1139547611231625394),(771,1135039063399170220),(775,4464621020978478514208),(777,37783396497502685851615297),(780,136905372598441),(785,265729972281516046),(787,139104396075216),(800,1012654900665982928595003195398),(808,50583440711705),(809,8855491066420651589710),(810,297140974714950986839901093940),(811,132506990764258),(812,139102986346675),(822,9335156008563756302517),(823,9150688575525389566132),(824,1117027414004367540),(825,623997044361407791257462669479),(826,1135043461982617780),(828,4612231016111888105551),(840,1121530463808970936),(845,136126905264829674339568645238185835814927),(846,1080992561818869790),(855,1393932701148814768222529140526185748860354566),(861,14351864145614343323654),(862,9150449851754151936057),(863,14499438098204019736582),(864,1121528813668720809),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,138548935098401),(873,1121528812863299737),(874,626472924366164552817562976456),(875,262473513392650549699564290058),(876,9187564022332774514857),(877,14499591248083033849922),(879,846779546028261515),(880,3186983),(881,168800160858396484364908356664655144878146),(891,869295893622489232),(894,136902151209129),(895,80273610948675),(896,2028448957264014187361744988487686),(897,3187015),(898,14647165200672710262850),(900,1121529911972421813),(901,118761349242903),(902,14942313105852063088706),(903,517946396499173414),(905,14832705692),(906,80273610948638),(907,262466865186225991416331452422),(910,34458075586179676921987090),(911,58830449516621),(914,297135835857880420980431011864),(915,4612231017211802509404),(916,1089951383434608754),(917,1080944184179867760),(918,1094504467595583690),(920,1121502422369714342),(921,136902151209143),(924,106115221364881),(925,75263602219314245438480520),(926,132506654941329),(927,702641815480746012),(928,127008761258150),(931,76171477310752275358351477),(932,1053922586415644778),(938,43432789884945),(939,123616834470152191827386402),(956,684627416971264024),(957,9187577560622870315190),(974,623996742093032377856596476104),(975,16174129233),(991,562999985160208413),(992,35737819283481),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1017,80273610948686),(1019,80273610948698),(1026,1026919683100868776),(1028,292766415130460189),(1032,1135006073687965820),(1033,544971293066526745),(1034,116006866083914),(1039,20771621605574722358532351492748804162),(1041,136905506963669),(1043,1094477525197996179),(1046,1099011913835520147),(1121,74962256307231153843945528),(1123,76171477306278366437277864),(1136,139104396075234),(1137,133605831155925),(1138,62127709175878),(1139,6980165699),(1140,125359158403281),(1141,1117019161626460249),(1142,8486186887577791701081),(1143,1117024659184681049),(1144,409860003831472150),(1145,1117012018828288152),(1146,1094503917638443206),(1147,125358889861273),(1148,1121523865061171353),(1149,544999334170386520),(1150,56826413437437686706446470),(1151,2028448957264014187371642338213922),(1152,824256599686439062),(1153,74962256293719262832951494),(1154,584376615431939793531317059724),(1155,828762948495417479),(1156,76473524293741835720483018),(1158,131951865233501),(1159,83571004612638),(1160,828762947153240211),(1161,409860003831472142),(1162,409863304178294798),(1163,4464621021529240969264),(1164,4464621016580431937568),(1165,1094477525801844870),(1166,544971292731129894),(1167,562985691509096496),(1168,9298276039463032791218),(1169,16175136973),(1170,109962371203209),(1171,1085495068981780614),(1172,1044903840342433882),(1173,129758144094347),(1174,1085496714558021771),(1175,819738700299894798),(1176,30238650343438),(1178,139104596893867),(1179,562985691509096480),(1180,562985691509096479),(1181,131947569610782),(1182,136905372827879),(1183,1044962122311065775),(1184,136904768422041),(1186,851266649557827642),(1187,463924643125338182),(1188,851266649557827614),(1189,1134987379708313724),(1190,139101174341792),(1191,127005875364010),(1192,16980418780),(1193,96218878427275),(1194,1040432131183337622),(1195,136905573728409),(1196,9187573042176412975271),(1197,7121285487298574753916),(1198,14315123807345938333762),(1199,481935743771099215),(1200,16980418748),(1201,1121528812863414441),(1202,1139547611231617208),(1203,106115422945453),(1204,133606032556210),(1205,16309330098),(1206,846779546229497995),(1207,103366643826827),(1208,129205167055014),(1209,1062978718233223343),(1210,1139547611231699122),(1211,1094504467595583658),(1212,127005875363982),(1213,1139547611231748312),(1214,1085494517078286505),(1215,1044962120432017583),(1216,1134992872366907451),(1217,842269348726947979),(1218,9150666051479267909830),(1219,1121523865061089449),(1220,116560246309013),(1221,16309330130),(1222,102816082436235),(1223,9334975834338937225364),(1225,1117025214578606248),(1226,100617059377294),(1227,16711983288),(1228,842274297670213779),(1229,16175014089),(1230,129206173802669),(1231,1135039063399211180),(1232,106115422855328),(1233,16174129257),(1234,1116998273120780461),(1235,1090000866155315312),(1236,1085459878837821574),(1237,102816753819802),(1238,69823878608786598065922194),(1239,2028404384168011861222355525255174),(1240,544998782736703544),(1241,66528238567449),(1242,1135043453391888414),(1243,139104530219221),(1244,106115154387104),(1246,563016481593065532),(1247,66528238559257),(1248,139104396075209),(1249,129207784136843),(1250,9335169527061703000269),(1251,129207784038539),(1252,544971292731113504),(1253,1139543212648317098),(1254,134702725243019),(1255,109413152178311),(1256,129205167054990),(1257,139102985822269),(1258,1139544862318485724),(1259,864757652734271518),(1260,517967838720778295),(1261,1117027414004408500),(1262,6457126100960874528823),(1263,139102986403957),(1264,139100838338653),(1265,1085495065290580110),(1266,103915594293390),(1267,11745288327),(1268,1139544860908855477),(1269,517946946456313882),(1270,106115490046121),(1271,139102986403949),(1272,977391632407404710),(1273,1121523315305160857),(1274,16107307089),(1276,1139544860908855483),(1277,905332938857848998),(1278,8965964399368870273158),(1279,563012083009683516),(1280,1026919682631098536),(1281,563012083009585200),(1282,7084252354570109820987),(1283,1026942225639637192),(1285,1116998273120706712),(1286,1139547609419415733),(1287,1139547609687883957),(1288,8634112159971199967296),(1289,616567893005251421378190950552),(1293,12953493664),(1294,2028404386284037923462673126735878),(1295,16175046861),(1297,1094477526070509718),(1298,1094477526070542490),(1301,76169447853639547732762748),(1303,136905573867689),(1304,136905573990569),(1305,563016481593196636),(1307,1094498968359362743),(1308,623994928667409407835588321330),(1309,563016481593032760),(1310,68725584314442),(1311,132506453778649),(1312,1099011915513651410),(1313,562985691307573277),(1314,16175169737),(1315,62127709175822),(1317,136905372786896),(1318,869298094524833945),(1319,414381198463688735),(1320,16174940265),(1321,8892267458776856535065),(1322,3948017612972643049501),(1323,481939042305957930),(1325,1085495068109471917),(1326,134702725243050),(1327,355801964828901393),(1328,14831779872),(1329,544997684231471129),(1330,124807523049625),(1331,68725584248858),(1332,1099011914909311159),(1333,62129655570505),(1334,8929066404872709161106),(1335,62129655578703),(1336,9298280542513306992820),(1337,68727262249051),(1341,8486475166888049688710),(1342,119309361143986),(1343,50029859676182),(1344,66525755678752),(1345,9335137994166387810461),(1346,562985691509096473),(1347,73450914529229594131062918),(1348,66526627758105),(1349,68725584363552),(1350,106115154313369),(1351,869297544769020057),(1352,846779546028187787),(1353,1116976276646346784),(1354,50583440990233),(1355,37783396389389903293841439),(1356,2454431560583041301546289728946210),(1357,1085497265521762464),(1358,414381199000559645),(1359,134698563895388),(1360,1139547611231781084),(1361,134156727820466),(1362,8966135548799832473751),(1364,544999334170198057),(1366,1121523865060974759),(1367,1121523315976634537),(1369,1103484725191131290),(1370,1040455771153162409),(1371,134704335896755),(1372,1121530463808970968),(1374,1139540462862180509),(1375,132506990518417),(1376,1080992019110232231),(1377,698116772222091343),(1378,1121529911972389045),(1379,8633923006042299809964),(1380,62128581705807),(1382,9298276039463033012434),(1384,9298212923638247186507),(1385,6973711533054328791094),(1386,869297544366366874),(1387,360331405865246737),(1388,68725584298016),(1389,132506655146185),(1391,73752592536779443454320793),(1392,101167352135815),(1393,129758144512204),(1395,1094477526137757862),(1396,6936818045462168944774),(1398,1117025214578606253),(1399,76171182131347188388020363),(1400,562985691509047338),(1401,1121530462130938039),(1403,138555109081181),(1404,133605831123122),(1405,626472924366146514227314466984),(1406,8855491047726470709262),(1407,9335151511563212128460),(1408,123617277192009961460531234),(1409,76171182126824894981734459),(1410,534854176828936409132123234440),(1411,9187573055923462799573),(1412,106114483224733),(1413,4612167953620597465117),(1414,563013732679901276),(1415,76171477315273469722001586),(1416,123616539322239865447612450),(1417,139104932995265),(1418,1080969474154922072),(1420,508950193568473105),(1421,9150404799259365212192),(1422,123615100291544634567647238),(1423,76472675203001665288863776),(1425,1139539913106366621),(1427,132506923434157),(1428,1012658830855501810954313785354),(1429,1139544860908806301),(1432,96218677207186),(1434,20771540470983943131799324541116284994),(1435,2271889873848535090615370251567138),(1437,2535581007851665260734022372622370),(1438,563012083009781840),(1439,563000535318700064),(1440,122407096840658888262115334),(1441,9187451394952519974969),(1442,562985691509030944),(1443,562999986703556637),(1444,1139543212648267957),(1445,1121528813869301792),(1446,292766414929133593),(1447,1765467133854670854),(1448,62128581632032),(1449,8560329705972183711912),(1450,102816485294234),(1451,901257829432717505183217172523),(1452,1139544862318362829),(1453,8929061901822569136274),(1455,1121528812594897041),(1456,132506990731433),(1457,819754099772031030),(1458,132506990649549),(1459,1139540462862295197),(1460,136904500256972),(1461,127558852821031),(1462,139101174235293),(1463,1121521666105114777),(1464,127005338247303),(1465,1058449279075868826),(1466,623997044361412295409798979800),(1467,139101174431917),(1468,475424591429361582716973351048),(1469,1139539913106604205),(1470,1049465722005479566),(1471,100059182276625),(1472,9335119983616638746824),(1473,1139547609687875765),(1474,563013182588420181),(1475,8929070911221921120426),(1476,8634125667475574325417),(1477,85214298890262),(1479,1139544860908757149),(1480,118760544583763),(1481,842273747780214938),(1482,134706416558269),(1483,136905372827817),(1484,1139547611097555113),(1485,1044962122311000233),(1486,1058470170870497418),(1487,129207784259722),(1488,100059920646177),(1489,106114214789273),(1490,100059182276637),(1491,626455996452859574207933325343),(1492,106115020071065),(1493,1099011912359174291),(1494,869295345544462493),(1495,7121294492848293650486),(1498,4612231013362974818384),(1499,127005338452137),(1500,103366643761299),(1501,544755278406032920444406988938),(1502,409845160357371918),(1503,10470162465),(1504,130303604383842),(1505,1139543212647858320),(1506,98416425255046),(1507,8966135548799832473746),(1508,8929066404873044705419),(1509,4612194960923368357905),(1510,1040432681274695830),(1511,788210208669253766),(1512,8523413684433464967302),(1513,8523413686082732408966),(1514,11745411211),(1516,15369437304),(1517,19949416044135956002979846),(1518,127008760782983),(1519,139101979648157),(1520,522480785875066930),(1522,129207784546474),(1523,62128313196576),(1524,12886081569),(1525,8929061902373466046630),(1526,7674710302766569627679),(1527,1089970077414260850),(1528,98967590600734),(1529,1026919682832433320),(1530,837768498281513018),(1531,508965587872505870),(1532,96218407854095),(1533,103366643802285),(1534,106115422871725),(1535,842269349062525062),(1536,103366643802282),(1537,6936818043812901617694),(1538,9335169527061367193780),(1539,864790096045736000),(1540,1135039612953886892),(1541,864749957629435968),(1542,102816283992218),(1543,1116998273120755879),(1544,1094503917638443174),(1545,102816753819818),(1546,101716571013289),(1547,76473487157030168680571050),(1548,1139547061341700269),(1549,1139539913509036205),(1550,842269349196808334),(1552,16912711773),(1553,1116978479696125980),(1554,136349643128921),(1555,837755298839748666),(1556,139104396075240),(1557,481935193277063238),(1558,101716571005070),(1559,100617260753031),(1561,1139547611231781052),(1562,9335151511563211866284),(1563,1058470169796796554),(1564,1058470170803527855),(1565,136902151053472),(1566,1094490720478617766),(1567,16309346533),(1568,127008761045127),(1569,96218610016391),(1570,6899893027717365506078),(1571,788210208870621214),(1572,8670811983992216232071),(1573,127005942538415),(1574,101167352111270),(1575,9335115476167445512380),(1576,130303873360038),(1577,1085496717980590253),(1578,623997044361407791257462661287),(1579,14295900304),(1580,138543834071070),(1581,70730683680983610035609766),(1582,1053944579802652841),(1583,65289410570967669760229521),(1584,139101174456504),(1585,8486475166888049926291),(1586,1049465722005479594),(1587,481935193277063182),(1588,11745443855),(1589,50033148035101),(1590,50033148305437),(1592,139101174431925),(1594,481935743771074586),(1595,139104060121269),(1596,7969822195093433688199),(1597,1117024664621359272),(1598,16912195614),(1599,1121502422503882782),(1600,128104850071694),(1601,842259452384034894),(1602,1135044011470176425),(1603,409857804741091353),(1604,8634098642579275219111),(1605,1103511113872875695),(1606,85772108267608),(1607,106114214731921),(1608,129204361732238),(1609,66524816048153),(1611,96218609991815),(1612,9298276039463032750258),(1613,73146875099735434166681735),(1614,563013731270271005),(1615,517972787999858726),(1616,128106460790951),(1617,8928908745346887942176),(1618,139101174423733),(1619,138548129792081),(1620,1067481767030939814),(1621,16106790942),(1622,11745214503),(1623,11744370703),(1624,14027415690),(1626,869295895434666134),(1627,96218408624263),(1628,1058444880022667402),(1629,1925349),(1630,869296445190422700),(1631,1974501),(1632,74962293209725405503021223),(1633,75264635363083714307678375),(1634,4929100957977402469016370397888576),(1636,96217670500491),(1637,9150666051479267508390),(1638,1085473625350701216),(1639,9334921799940508549150),(1640,8707921672960638042284),(1641,824254950284607626),(1642,7121271967153038532638),(1643,9298240006267967209642),(1644,564555066033151200969620537478),(1645,1116991675178483832),(1646,481935193411280922),(1647,1135012665455501376),(1648,129205234262191),(1649,103366643802251),(1650,85772310077578),(1651,9298244509314214863015),(1652,8412584596256037658792),(1653,16711983320),(1654,101167352135833),(1655,100615447625752),(1656,1085496718383669419),(1657,76171477315281164759933111),(1658,1139543211641364653),(1659,1139541010403442861),(1660,1135043461781430389),(1661,1062978719843836079),(1662,124806650757288),(1663,6936818042708893196386),(1664,74962256293718160435437736),(1665,8412557571359201657000),(1666,1026919682631073959),(1667,9298249016208954138736),(1668,544999334170386488),(1669,1012654900665982928595003260938),(1670,106115557187614),(1672,68915671629080378624761991),(1673,18777373889420711876228171802628988962),(1674,102816082665638),(1675,42041865998561619709307541753622257816),(1676,1053969871388590215),(1677,100617059385513),(1678,842270998598623371),(1679,824257149844930711),(1680,842270998262898835),(1682,1040432681274720431),(1683,69823878640316744065187990),(1684,9298280542513239957673),(1685,1085481867794939964),(1686,9298212941232647929947),(1687,517946396499173398),(1689,1121521114201645228),(1691,810742502202212376),(1692,1053941280395296874),(1693,824254950418882710),(1694,3357663238223441420305),(1695,846779546028318867),(1696,1139547609419391129),(1697,76171477315282263801692328),(1698,50582836731921),(1699,98967590600782),(1700,96218677321863),(1701,85765866643483),(1702,702593979610554382),(1703,3948017612972643278879),(1704,1139547611231748280),(1705,1035891143395270746),(1706,1139544861982597307),(1708,8486322025257118032006),(1709,8486322025257453633670),(1710,11744403495),(1712,4462635250374772020399927075176592),(1713,9150404801464227528795),(1714,85768014356507),(1718,292766964819157017),(1719,10994736882480702701612),(1720,1103484724587069579),(1721,94018513068170),(1722,7969714102104837218440),(1723,837769598330101899),(1724,6936818046562217615530),(1725,1121498023584800846),(1727,1067480117562171565),(1728,8965959891371196465297),(1729,94015492808778),(1730,15053106169082238533698),(1731,6863017558368784269427),(1732,846779546430816403),(1733,1324114368224616471),(1734,73450730061794905893175443),(1735,123617129618052973334986786),(1736,76473598089726430331855014),(1737,307042076882487431396084695084),(1738,129204361502859),(1739,129207784300683),(1740,2535600816102142060197929076195362),(1741,20106601885204116591857456178595725346),(1742,117570471193471488694116358),(1744,35738154893343),(1745,8412670172893012959369),(1747,11745214507),(1748,11745411087),(1749,1121529912375124149),(1750,132506722050247),(1751,117570471175457090184601610),(1752,562982392370028573),(1754,139104395567261),(1757,50033282474013),(1758,1139547611231649980),(1759,130299712045135),(1760,9335137971074227364009),(1761,16616688732437931716369072554770653190),(1762,132506923409553),(1763,1121502422235349149),(1764,950361788171845811),(1765,8965680619808069476383),(1766,101167352111273),(1767,517972787932577842),(1768,8633913996643820470441),(1769,58034896359533268515733537),(1772,103916131229862),(1774,132506990354601),(1775,9297807599671783677983),(1776,101167352111239),(1778,76169411027718040785748122),(1779,130304678666394),(1780,75264229273503114548084790),(1781,1360014),(1782,319503),(1783,960671696029278924051612762146),(1784,1121528813870096557),(1785,9298280541963685781676),(1786,9335174016363987919017),(1787,1121523314097250473),(1789,68725382578193),(1790,102816082665614),(1791,96218677125259),(1792,75263602025642968384438417),(1795,864793943195303969),(1797,16617053857906804222961999335368351754),(1798,9335119933581074186256),(1799,15369650290),(1800,702611574883614734),(1801,9150404794861318774800),(1802,132505111437481),(1803,8412544060560386654376),(1804,16980418716),(1805,138548129538064),(1806,134702188167317),(1807,9298239962829606625341),(1809,562999986502238225),(1810,37480131907821365445066780),(1811,8412557569709464420508),(1813,68915671624570731414888598),(1815,8121000024),(1816,544971293066715168),(1817,9150404751430273728542),(1818,50032946708506),(1819,10470252679),(1820,6899861494274374975636),(1821,1103507265045233832),(1822,12483518599),(1823,138553900974173),(1825,50029859676174),(1827,133602945179801),(1828,6936818046012461826194),(1829,127008761127081),(1830,8154420235271450837128),(1831,136347495440417),(1832,8412557569709195894923),(1833,1080992561818869838),(1834,6973711527561803710492),(1835,1116992768381034553),(1836,810742502202245148),(1837,1080962878159519856),(1838,43435675607057),(1839,27203930336646697224339496),(1840,594245071879327059109264850984),(1841,138554169442397),(1842,41875144472763757057525538908229812372),(1843,8707921672960839467182),(1844,1080989810825035855),(1845,9003105606937009897652),(1847,1058470169930997930),(1848,7084400972808057208860),(1849,12886179873),(1850,105563586011200),(1851,139104396050605),(1852,481935193209561117),(1853,481935193410887691),(1854,6936818045460759527558),(1855,837755296490463263),(1856,74962256289192566078259256),(1857,481935193209561105),(1858,1094493469995614355),(1859,1094493469995638931),(1860,106115489833113),(1861,9335169500120178032760),(1862,56220363756308678184484895),(1863,106115489800337),(1864,950360687183601812),(1865,9297996750856133017614),(1866,869297544567718041),(1867,106115422724249),(1869,846779546229506194),(1871,12886147105),(1872,10201079841),(1873,98967590600794),(1874,136349643120718),(1875,1116994972370542650),(1876,1116976280136024096),(1877,1139547609419407541),(1878,1135043455740772441),(1879,1135043455740936224),(1880,1121502421430018193),(1881,1117024659184492625),(1882,1117024659184517152),(1883,9150666050924544901176),(1884,9298240005709218037820),(1885,465519862336850895076083253388),(1886,6789212565475876470904),(1887,869298643206905946),(1889,106115221528733),(1890,1135009369000509454),(1891,1135009369000501275),(1893,106114483200145),(1894,124806851911818),(1895,133050571571281),(1897,544997684567400527),(1899,76472970675221550868095144),(1901,544997684231733304),(1902,102265051127866),(1904,1135039612953878697),(1905,837701418608730139),(1906,837755296490446875),(1907,702593979610554390),(1909,43435675492366),(1910,1067478468093370536),(1911,139104395853997),(1912,1035913683047768091),(1913,1058448729051619497),(1914,842273747645841542),(1915,68915892994512863303688364),(1916,102258943934497),(1917,508956790973792285),(1918,10469466139),(1919,102816686727315),(1920,8707700968538195705914),(1921,100617059377291),(1922,133603012305043),(1923,433331305990408097205903802502),(1924,131948912058401),(1925,20771215883096574528309364107185029154),(1927,8929174493463661822102),(1929,55616380669045303061651592),(1930,68915413320603656676008073),(1931,139104530112690),(1932,56825306493165181198278796),(1933,8670811988390866796691),(1934,534848131166699065170480726152),(1935,12885540897),(1936,126456722931745),(1937,864771402066083873),(1938,76471457997153916479946886),(1939,1053947871424413722),(1941,128649035137054),(1942,1117025214511497389),(1943,65288783368158364753363089),(1944,168796671229219737063168262052864283893787),(1945,133605830647955),(1946,1053892896446726170),(1947,138554168819738),(1949,842269348123074694),(1950,15369502753),(1951,8965680619808405020703),(1953,6862891425685662310458),(1954,837755300987019325),(1955,8412526041763025109131),(1956,4462655056206179551408873255616652),(1957,133605830836371),(1958,133605830877331),(1959,85218325913682),(1961,128108541304966),(1962,752164363649351735),(1963,1080980472493310064),(1965,3948017612972643278877),(1966,8633941019889576411200),(1967,8892384600202501546150),(1969,1359887),(1970,6862837346204035309590),(1971,414381199000559647),(1973,563016478237351961),(1975,27808651523392890642628639),(1977,1053947873034772511),(1978,12885639201),(1980,138546787131425),(1982,72544183117864100659150907),(1984,355814609212612625),(1985,648568929178091550),(1989,601694174053664785226502627466),(1992,9187564045424129376286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac08680af0309 0xcec19a8bee815f 0x1edc58486d1879e 0x4ac47480aa8dbb) (w 0x1bb60048cc88dcf 0x4860ba81210155 0x1c32378c32517dd 0x279237cc4870906)) (q (w 0x2346fe47078122 0x1f7e1588d208e97 0x72a3f0c2491a3d 0xc0c18082090562) (w 0x200610585848fdf 0x1b4a406c3250601 0x4ec738481d96de 0xb6435a4825828e))) (q (q (w 0x242e33486931057 0x1f6a136c26d0155 0x114c21d49338862 0x2c0038cd888a7) (w 0x26465ea80149287 0xb6451882671401 0xce450049bb8d26 0x305400a49f78682)) (q (w 0xd2e1a582789413 0x5a235ec1610d79 0x4d40c34a158466 0x28662fd8abc942f) (w 0x25ec5578b990a95 0x17ec49e4a218b56 0x19a45108d47144f 0x1ec0c44a219572)))) (q (q (q (w 0x213a516c27f1453 0x39d251acee707a2 0x17b46274a49877e 0x17342288ae294b3) (w 0x6840d4850888a3 0xccc24087850f52 0x1a3c34985a9060e 0x258c7558d470bf6)) (q (w 0x1ea40d588088353 0x206a0d5cb5f1b6a 0x2134404c39917f6 0x351c0d486670356) (w 0x1ada0d5c9631d56 0x17ec4e58a1f04ce 0x206c2048c4c94eb 0xfbc53a88910a8a))) (q (q (w 0x1a5436585a90e6a 0x6ac183831d0632 0x1fc444586090cee 0x199c12b888f111a) (w 0x6a432d8551112a 0x258c7558d4710c6 0x7dc5f541ab9442 0x202444a85450ade)) (q (w 0x16a41f78a751122 0x1e1419986950b0e 0x351c447888d0356 0x154433389631d56) (w 0x288443181a90cb6 0x15b438582f08353 0x1a3c3498587060e 0x18b431886450936))))) (q (q (q (q (w 0x6a441a888f0536 0x6843c241ab9442 0x1a5c1838d7b077e 0xe6c6a387a90b56) (w 0x1ad45c1836f0732 0x10265cb8d468343 0x33fa333c6b70732 0x213433385d70d56)) (q (w 0x18b414886690356 0x1022333c8950c8a 0x1ab4354866917f6 0x22540d5884d1036) (w 0x2f0435944098cce 0x206c1df836f0476 0x16a4183818b0852 0x10240d0868f0d26))) (q (q (w 0x223444a81ab109a 0xe6415c41a190c6 0x35046bd80cf0a12 0x196c509863b0c7a) (w 0x6820d4c1a912ca 0x153c0d488950a8a 0x686510888f0b76 0x1734030845313a9)) (q (w 0x68444889cb0bda 0x99c5cc8d468353 0x6a433484530d6e 0x17b44e585cd00c2) (w 0x10a2030c1a11122 0xdbc1df8cfd0902 0x30cc1838c770b52 0x2e644b2897b0cb6)))) (q (q (q (w 0x22442f680610aa2 0x18651088630342 0x8ea0d0c3311b99 0x395c43141a98496) (w 0x10261b783c08357 0x2132214c9170785 0x4f2229c8891ece 0xe6c1b3413d8a36)) (q (w 0x199e14d88348a13 0x19a617082d30c7d 0xf2234bc2411cdd 0x7242e146a98716) (w 0xe3c1f046ad838a 0x23c01980a88d97 0x1cd65d18ce88e17 0x59c404c0250255))) (q (q (w 0x206e01980ab0152 0x1f3248bc5a10c41 0x1e643e587d71df6 0x1a3c26a869492cb) (w 0x284e6f88bfa89ab 0xbca510c5d90d45 0x9bc6704a759bda 0x29e6245853e94ef)) (q (w 0xe04362c0b30d89 0xa141df82ef05e6 0x1b12553c3c30512 0xefc17782f30586) (w 0x1b161e18289050a 0x1aca555c5891679 0x2cda557c39514ba 0x10b42e04ab18442)))))) (q (q (q (q (q (w 0x2af624786209577 0x2fca565c1890f99 0x1c02567c3970726 0x293c05a84af0092) (w 0x61c0098e35153a 0x14f42058139030a 0x8d44d74a9d8a7e 0x61c1af80470026)) (q (w 0xa2c1e04235830a 0x97c16689ae95bb 0x2bc086821f0022 0x2be0c4810f0786) (w 0x2572086c3770d4d 0x2e7a166c4850912 0x1b2c43749af8a9a 0x6540cf876b0f6a))) (q (q (w 0x10b456b4ae5833a 0x1dac466889313ea 0x1cac16e8efe95d7 0x8f45008249186a) (w 0x7fc45a8c010496 0xe6472d4af58412 0x2bd60ff8af5072a 0x340c72d82d90601)) (q (w 0x228a58bc1ff116a 0x64c4f2807b177a 0xe5c3da838d10de 0x2ba20c9cb170fae) (w 0x1caa58bc1930412 0x2fea590c15102a6 0x341c64e4b258326 0xc9c4378bab11ae)))) (q (q (q (w 0x1ed446c832305ba 0x1cac451851b0602 0x2c946818e5b12da 0x2bd446c81ff116a) (w 0x2c5c59087b50326 0x25b613c81938412 0x2ff477b4af58492 0x22d40c982a5189a)) (q (w 0x1fbe57a87ee962f 0x18b416784470bd5 0xefc2df85c30d32 0x23141418a390a8a) (w 0x340c5ee82190786 0x92c11e88cd0a96 0x1f5c0cd896d0466 0x200c13f808f0ed6))) (q (q (w 0x1cac14888d5116a 0x2c5c4378af50562 0x288c46b87ef060e 0x8f44b642838326) (w 0x1fbc14183311cb6 0xcbc72d4283854a 0xa0c18242b1864a 0x2bc1df41938326)) (q (w 0x9dc1248082815f 0x1f5c0cb818900f6 0x64c17c82fb01d2 0x396c3c8832910de) (w 0x65c0c442778562 0x21bc3c880e90fae 0x65e191819300f6 0x65c5ea80830501))))) (q (q (q (q (w 0x64c17c82fb04ee 0x64c17d8d150562 0x9de598836c832f 0x64c68f81930fbe) (w 0xa0e77f872a8503 0x92417f81031789 0x64e1408193032e 0x9240c982090505)) (q (w 0x21220c9c281032e 0x21620cbc85d0626 0x52140c8a3028e 0xa6c1b042838696) (w 0x111e19186a88563 0x259c11e838d1af1 0xf642de887e8bd7 0xdc40f046a987aa))) (q (q (w 0x21c50e86c706ba 0x6140c380f101e6 0xdcc6e181868fbf 0xf040798309061e) (w 0x1b0a3f7c1890786 0x60c6d7835d06e2 0xbc46ce8dee92db 0x25b650e896d030a)) (q (w 0xdcc18780870112 0x1fbe1e083c30fde 0x1f7c0ed825f0469 0x76e0c280f10fde) (w 0x8741778351077d 0x4e43db43518436 0x14602880788fbf 0x4ba50ec0ef11e1)))) (q (q (q (w 0x6cc62f4037806e 0x1ad452e8b869473 0x2edc2a88c3695eb 0x2c5e4e8824b011a) (w 0x4a40968421140d 0x4bc04c812c8843 0x2c9602d8cb0940f 0x2aa596c15102e5)) (q (w 0x291c44c4b2f8372 0x2cde23e8a029667 0x114259cc1031de9 0x1f8459c499f933e) (w 0x130626084aa8fc3 0x16123f0c7e10029 0x13043494b3989be 0x54c21a44bd897a))) (q (q (w 0x54e0c68e7317d2 0x10d60c680a117d1 0x102260c24f15dd 0x29c2033c00300ce) (w 0x3152538c3310b56 0xcc453883031a4e 0x1f8415282b3100a 0x17ae2f5801494e3)) (q (w 0xe444b089ed1009 0x33a2577c5eb054a 0xd8c00a8d1b197e 0x22b41fb8d3896bb) (w 0x33f475e8d0119ae 0xa44402881117de 0x5415282b31a36 0x17ac1e4836316ba))))))) (q (q (q (q (q (q (w 0x26cc69b43f795de 0xcac1948cdb0e8e 0xa9415983f7060e 0x29c21fbcaef0bd6) (w 0xfdc33b832d17b2 0x385a1fbc5eb15de 0x259c00a844703fe 0x1cc433b8bd9088f)) (q (w 0xbfa2f5c32d07ee 0x22d2223c3f7088e 0x3c6c4638d39161a 0x29a44608747018a) (w 0x7b40f985650abe 0x924376836c8e63 0x1ebc29187310396 0x2b8418082ff071e))) (q (q (w 0x158c6aa88c112ce 0xf244108d250aca 0xdb62f583f7088e 0x22b465f8edb1169) (w 0x1e2c2768cbd127e 0x157c0f88561117a 0xdb419583070bd6 0x5419483c487ef)) (q (w 0x19ba1b6c36d07ee 0x1adc65283c58032 0xca462643f78d66 0x38645f9432983fe) (w 0xe8c1d2839f0652 0xca45f943f787ee 0x111e2b183a3073e 0x27b42b18ca517e5)))) (q (q (q (w 0x1dd2223c3f7088e 0x13b47538c251226 0x3b4c42645eb8a82 0x3cc2398c85510b2) (w 0x244c0c3840d0976 0x32ac3548e2f0d0a 0x3acc343853d0892 0x9f403d87310bd6)) (q (w 0x9ac183832b031a 0x25342fd8d7f0bea 0xfdc2eb844716ee 0x1ee21fbc69906da) (w 0x111e03d8ecb0c46 0x1504612842d1631 0x111c3b788970916 0x235c468827d0fb6))) (q (q (w 0x21742fd85f504d6 0xcac4a6818d06da 0x1aca223c3f716ee 0x111c35b81ef078a) (w 0xca474543c58746 0x27b46528cda888f 0xf161fb83c5088e 0x2eb44dc8b0919b5)) (q (w 0x51c52f889687ef 0x6340db876f0fb6 0xdb442e88a707ee 0x22ec54e87da87ef) (w 0x237c28b880b110a 0x111e1b6885d0f72 0x1ee422381950fb5 0xfde1e288a707ee))))) (q (q (q (q (w 0x111e0d1818d1519 0x34da224c19917e1 0x2eb45848449151a 0x1126223818d1372) (w 0x122e29f847d1a8d 0x204466685171cb6 0x11244dc8bad1612 0x351c65f8e688977)) (q (w 0x17ae69b84ed17e6 0x385c65f848b1169 0x204428b85eb0656 0xb4c1e4448b8652) (w 0x20322f5c32319da 0x2a743b9473185a6 0x297c3a68a1b036e 0x1dd43c481471d4a))) (q (q (w 0x14f427687830eee 0x112424585eb07ee 0x1d1e00a83c507ee 0x12ec0db8ddf0fb9) (w 0xf143a385171842 0x2a2c42f44bb802a 0x541e284490976 0x17ac753474786da)) (q (w 0x112424584bb0e8e 0xdb400a83c507ee 0x2447418f008917 0x6e413789e50eb6) (w 0x241c1e783c90f8a 0xdb4753884d0656 0x122c42f85170a7a 0xdb400a83c50892)))) (q (q (q (w 0x9042a789208977 0x9fc13e820b05ee 0x1e4c393878e8bd7 0x3ab427688ef0a2e) (w 0xcac2f58cc1053e 0x82c1358241060e 0x279413f827d0792 0xa7e0f883c507ee)) (q (w 0x1ec29f89131955 0x9bc19583c88bd7 0x11d4489861f0eea 0x17ac29e853f09da) (w 0x17ae14f807b07ee 0xdb42f585171d89 0x12ec14f807b078a 0xa7e00a84490916))) (q (q (w 0x99c1e6818d0a79 0x82c1958279184a 0x309476d44499896 0x264c183832b1146) (w 0x122e44f8c51189a 0x153c51989211149 0x228c6608f2d0bae 0xcac17b8c251db6)) (q (w 0x227c45481f1060e 0x1ec6a644bb8892 0xf2422389e50f9a 0x112424584bb1d86) (w 0x111a224c329109e 0xfda223c18d1612 0xfde1b683c50892 0x112623a861f13e9)))))) (q (q (q (q (q (w 0x122e44c847d11b1 0x217c3dd86230fb9 0x11d430f8caa8977 0x9bc311853f0bd7) (w 0x148e29189e500f6 0x148c3e28bbd109d 0x3b0c4f2807b0976 0x35343cc44bb96ee)) (q (w 0x279403d84bb0f46 0xcb439984471d86 0x3b0c610436d86da 0x30847658eae8977) (w 0xfdc25d832b088e 0xcae1b6829f078a 0x188a1b6ca630efd 0xc8c65a43c580f6))) (q (q (w 0x2bcc14f8a9287ef 0xb8426c80ff1842 0xc8c65283c9073a 0xc8c1e7818d07ee) (w 0x2f641948e168647 0x3a8a196c677065a 0xcac196829f0652 0x286a14fc0150646)) (q (w 0x8f400a4323831a 0x1a4427d83428653 0x7bc5af865d160e 0x26ac500432b83d2) (w 0xe0c1e4432d844a 0xe0e13e8ce9047a 0x390a1fbcdd117e5 0x2b02223c7a900f6)))) (q (q (q (w 0x1f8418144bb8af2 0x148e104801489f7 0x99c1968cfd12d1 0xb6411282b3144a) (w 0xacc18083050bc2 0x17860f78c16865b 0x2d4227dc4fb05fd 0x13ea348c47d0dc6)) (q (w 0x3bb2102c2050662 0x148c0e546e38ac6 0x1f1c0c8875c8a47 0x18ea015c02b0f4a) (w 0x2c4c03041918cb6 0x3de19280f680c3 0x2072393c51b1eb5 0x29dc67d473383da))) (q (q (w 0x1f8665f8a3e8e8f 0x313a033c1e900cd 0xcf436c481d92c2 0x1cee27c873a8db3) (w 0x318a36bc1c50dad 0x156455840cf819e 0x206e0d9881a9043 0x1b0201ec3e50079)) (q (w 0x7a478346c183da 0x1b660f486d89183 0x2bea490cceb1375 0x124401e4969864e) (w 0x124628b89fe807b 0x1a194c32906cd 0x33f24dcc33b066a 0x4ca4ddc399072a))))) (q (q (q (q (w 0x275c3e149ed837e 0x26ee4dd86b493af 0x282512c6e30d6d 0x23dc0954a3f8366) (w 0x28fc0b38a7180de 0x1d840d9803306d2 0x3f40c38a5f00f6 0x13942158e2482cf)) (q (w 0xfdc00a4a779502 0x1dbc18f88a687ef 0x324400a431f8f72 0x643584a8d80f6) (w 0x2ac62b285631172 0x2a570c9e50799 0x1e62577ccb91976 0x3b8a09ec7c5027a))) (q (q (w 0x105425d4af39a96 0x2bee24780908977 0x79258cc1c11775 0x1f125aec1030202) (w 0xb1c4324b6f84f6 0x9ee6a6827a9707 0xa7c7398b8d92ca 0x2e660d1827a972f)) (q (w 0x1f543e28d6518e9 0x30845cc87cb0f9a 0x2ec654487da975b 0x1f5c55085fb0861) (w 0x14643e58b511762 0x1f6a5d9c7cd0f32 0x2a2c3e642c98592 0x129432e80e09783)))) (q (q (q (w 0x2c9c5af80e18a9e 0x2d2c4b1875117e2 0x14fc3eb847508fe 0x2f04271825d16a2) (w 0x1f7416485190f96 0x1e640d180191766 0xefa4b1c7750f9a 0x1f0c1c38bd78622)) (q (w 0x3e4407085fc97b3 0x11d40b68a4b17e2 0x36ac5a8853f0fae 0x14644b18bd90f8e) (w 0x2ecc3ee82c90f96 0x1f343cc81a30032 0x1f7454584e30eea 0x1dd43e681a31766))) (q (q (w 0x271c4e840e18032 0x258e32c880482db 0x18f46208d97039d 0x2906520854d0952) (w 0x335a0b6c16d186d 0x23d4126897708aa 0x128c25484db03ce 0x32ec0f786650cc6)) (q (w 0x2e6a251c54d1882 0x314c57788f58b42 0x26bc6bb8c989767 0x340412087471836) (w 0x2f662a68bb315de 0x174221bc4370c39 0x904496861f1962 0x2c243d945d18be2)))))))) (q (q (q (q (q (q (q (w 0x24b60c68f73032a 0x17e448d8f1707dd 0xfec1ff8ca917aa 0x25f4101861d1dc2) (w 0xe5c223497d8b42 0x111e11e8bfb04fa 0x2b8a260c4c1186d 0x17bc32b4bdd8c0e)) (q (w 0x2ece5d980148caf 0x181c0f48bd90029 0x2b8c4db88231766 0x271c0ac4bb387d2) (w 0x26dc303826b173e 0x1382303c3e915c6 0x73417c89c78052 0x7fc781827f189a))) (q (q (w 0x33c25280151a36 0x238c1f28af91766 0x2b8c30385f115de 0x5dc05d460787d2) (w 0xb243ee40bb831a 0x20da164c7750f9a 0x211a5f1c78701de 0xdaa5f5c79701de)) (q (w 0x5260bcb9f1386 0x181c5e38c1f82da 0x238c1f28bb3019e 0x211a303c4a515f2) (w 0x2ece46f8797137e 0x1e1c45389bf106d 0x2ecc3508c318a2e 0x273e01489ce9867)))) (q (q (q (w 0xbc2627c0fd09c2 0x237c42389450626 0x31566f682f498a7 0x314c1c488371596) (w 0xdbc1a7838f02a6 0x1a9469688a882a7 0x3a41b781531842 0x10040e784e119c6)) (q (w 0x33c1488015189e 0xdbc61886a482a7 0x30c45d94c539766 0x3ad423a879c9767) (w 0xf3474f479d8a7e 0x314c5d9879d031a 0xfa400c8bc702a6 0x18ec26786451046))) (q (q (w 0x33c4db8607094a 0x54e47183e515f2 0x2194618c3210d09 0x21d2629c787184a) (w 0x145c3cb8ead1862 0x3a7c3ce8af718a6 0x13844e784008f3b 0xa7c3ce801501fe)) (q (w 0x238c1f483e502a6 0x129431d86451046 0x73a0a9c9b70c0e 0x3d343cec20b17aa) (w 0x54c00a8c4115f2 0x281c11683449863 0x314e2bf827f0122 0x22fc42f8a9d0f75))))) (q (q (q (q (w 0x317e4548887101e 0x317c54b89811e85 0x3d74310896518c7 0x6cc04f8c210146) (w 0x4bc096803f031a 0x314c1018579181e 0x2f1c00480c709c2 0xf9400a8c411862)) (q (w 0x208c57c829111c6 0x181c252863b099e 0x14fa04fc153136e 0x2ecc74f8c330f3e) (w 0x19144118bb31d6a 0x3a7c4db84a50c76 0x14c0be409f813e 0x5da029c15b02ae))) (q (q (w 0xc8442e4c319cca 0x31043ce4c338efe 0x2be404f8f4d002a 0x328413f409f82a6) (w 0x315c0488eb50c42 0xf223cec29f035a 0x80c12a82670692 0x314e14f827f04fa)) (q (w 0xf3a5cccb9901c1 0x3b2c0db8d4318ba 0x1e74629807b1732 0x208c5d9801507da) (w 0x54c303863b0c8a 0x13840048005136e 0x27c14f8bc7018e 0x1e7647184a515f2)))) (q (q (q (w 0x187c5c686a50d99 0xdbc137809b00f6 0x6e41e6812b15c2 0x187423d4bb383d2) (w 0x9f42bc86e318a7 0x2ecc5df809104fe 0x2c225d9c1e9002a 0x30845d94c6f836a)) (q (w 0x9545db4bb398de 0x1e7400a8bb31a86 0x1400480c709c2 0xfb404f829f178e) (w 0x2be441189b711c6 0x129431d84cf0c8a 0xe2204fc1530c0e 0x7d648d824903ea))) (q (q (w 0x25143cec3131b41 0x39e43dd89fd06de 0x1f7446988df108e 0xacc1a781f51132) (w 0x30844be8e5083eb 0xdbc51086a51146 0x7d445088a919c6 0x208c1f68c411236)) (q (w 0x181c252863b0c8a 0x26dc57c809f02a6 0x1e1c0cc8a92813f 0xe3c1e641538f9a) (w 0x7d60c68e9f0346 0x1e5c3ca8a970f01 0x27e04f8014894b 0x1ec2528c93058d)))))) (q (q (q (q (q (w 0x37fc13e836f063e 0x54c5fe8bfb088e 0x350c7288c2101c2 0x16145e88203135a) (w 0x27c566891b09b6 0xacc0fa82b7187e 0x201467a8eb4858f 0x80c1bf431f83ea)) (q (w 0x201218fc31f06ff 0x111e67a85f916c2 0x2f441fd83ef1d6a 0x30fc04f8019063e) (w 0xc7e16382b303ea 0x2a1c1f7816d17a5 0x12961598c3f013e 0x18dc1fd898509c1))) (q (q (w 0x30fc00c8aff07de 0x208e18b86848c0f 0x1e143c8842d11c9 0x2102471c7870f1e) (w 0x208c4c2c83517ce 0xe6c4fe49b789da 0x229c28c87b9150f 0x19144718015136e)) (q (w 0x240c1f884db0c76 0x41461f860707c6 0xfba471c2b70566 0x12944718adb088e) (w 0x7d461f809f0032 0x1382163c31f058e 0x1a4a18fc63b0d12 0xd0c18f84d30c6e)))) (q (q (q (w 0x20142be8bd117fa 0xacc0828c3f0b32 0x15e44c84447856e 0x2d4c5fe84d4894b) (w 0x246c22384d7094a 0x30fc1638599100a 0xfc78e42c78566 0x394470e874b088f)) (q (w 0x15f447c891b09be 0x201427c80df002a 0x27b2252cc3f0b32 0x39443a58e1d007e) (w 0x238e402801512ce 0x1fcc4a585370e55 0x161c34588e30e92 0xadc31d8191094a))) (q (q (w 0x284c3a384f901be 0x5461f8599100a 0x262422344a5858e 0x246c5fe8e510e96) (w 0x13e440284a509ba 0x30fc04f859901be 0x2b32223c2c7002a 0x6fc6078e910bce)) (q (w 0x2f543a58bfd1312 0x201400a809f1ca2 0x111c1638c3f1236 0x52163c01506fe) (w 0x8a163c2c71882 0xdfe3e587cd19ba 0x228a223cac31819 0x161c22388a90a6e))))) (q (q (q (q (w 0x2284731850a888f 0x111e6068135088e 0x222444c85170a15 0xe6467b86b6894b) (w 0x4d422384a48bcf 0x15f42ce849b181a 0x642f3864309b6 0x270c12289ae888f)) (q (w 0x30342f38675088e 0x15f42c282291a0a 0xb1c321863d09b6 0xb1e61f809f0032) (w 0x56c5e8823f1661 0x2d143b844479c7a 0x1f1a471c75b0eba 0x259e3e287dd168a))) (q (q (w 0x213202dc05b04f9 0x26de3e58889028e 0x257a4f6c6110501 0x27b43e6802318fa) (w 0xdfa4f6c9f5136e 0xf245f489ed030e 0x125c23285d704de 0x16c031807b011a)) (q (w 0x161c001806b17a2 0x16142be82291a0a 0x126c62089ad03ca 0x1a2c180844712ea) (w 0x37c1f784dd0c7a 0x8a4682859d013e 0x136c2c28c3f0afa 0x6416386430952)))) (q (q (q (w 0x255400a405b802a 0x1ae0a38cdc80c7 0xc3427285db1cbd 0x1a0423e8aa914de) (w 0x229c41b88a30d06 0x154c537437f80d6 0x21fc45088cd1ece 0x144c6cd444786fe)) (q (w 0x114c2a9c6830a2a 0x222c3f88835112e 0x176e22388771112 0x1f0c3ed85531e55) (w 0x1f243de87cf0f9a 0xfe46c787108aa7 0x2164216868308fa 0x214442b885d105e))) (q (q (w 0x176c426884f0fce 0x159c201859f0aa6 0x1af452445538b0e 0x39cc0df853f1d22) (w 0xe8c23a848f068a 0x39435b836f1dde 0xfbc4818bdf0bfe 0x341434c82570aa6)) (q (w 0x136c2c2857d0452 0x18e26e80630936 0x2f642fa8e670d6d 0x341402d8c9900c6) (w 0x19142be85850452 0x190c31e84a909b6 0xb1c61f809f0032 0x1614105801480b7))))))) (q (q (q (q (q (q (w 0x16c26d84a90572 0xbf43034063858e 0x17ec2ff85f51996 0x253c00a455383d2) (w 0x196c2a986b704ce 0x137c18145538032 0x167e2bf85850d16 0x176e26b85790d29)) (q (w 0x176c2bec31f0af9 0x18ec2cf82fd05ee 0x81c59c83028b3f 0x19d42a988051c96) (w 0x16c61f809f0b3e 0x522a9c0630c76 0x2f9a2cfc255176e 0xd6c42688591d4e))) (q (q (w 0x8cc04880ab031a 0x1cb44bb8c8108ae 0x1adc1b78cd108a2 0x167c6c885a1045e) (w 0xa44402822f025e 0x17a2228c57f0cb6 0x17fc35b872d84ce 0x11463a083ef08a2)) (q (w 0xd142ff83a30d6d 0x135c228822d100a 0x1d042bf858507de 0x1461f809f0032) (w 0x2f1c06380c10012 0x196c02d82c70aa6 0x303a1a2c0630c76 0x2792228ce4b1dae)))) (q (q (q (w 0x20141088eef15f6 0xfbc2fc86b716c2 0x26bc2cf458595b6 0x9460f4820304a2) (w 0x2e0c5038161077d 0x39cc03d809112ca 0xdbc22883a313ca 0x17fc48186b709ae)) (q (w 0x306c30383e3131e 0x161412888050422 0x27c00c865b068a 0x24002863b187e) (w 0x2f1c06380c11e66 0x16c16380630aa6 0x94603d8b9882c3 0x9ca1a2c9e50742))) (q (q (w 0x25e0488275012e 0x217c42b849110b1 0x1e8a228c35b109e 0x2134427885714aa) (w 0x16146a583608b0b 0x9a40bd8c2101c2 0x6404b827d0466 0x9f40bd8250812f)) (q (w 0xf3404b86e304e2 0x84400c8343068a 0x2c0c4c083be812f 0x308473989650b0a) (w 0x5ec0d9870684a3 0x23e412880731862 0xc1c1088019012e 0x94612089ae812f))))) (q (q (q (q (w 0x176c1288923012d 0x25e26b82110af2 0x11445b789811705 0xf340ba80bb01c2) (w 0x9e404e823304ce 0x2440388a0708ca 0x64628827f00f6 0x52038c015087e)) (q (w 0x1674345807104a2 0x15f426b80970afe 0x166406f880507de 0x3040638161159a) (w 0x2f1c00280091e66 0xa44031863b0aa6 0x27c61f82c700b6 0x63461d8e9e80b7))) (q (q (w 0x1bc20e8ae280c7 0x109c6df85cc80e3 0x1e4204bc47d08de 0x21044518859143a) (w 0x25e63e809702c3 0x2d44108c1610fad 0xd2a04bc92f012e 0x18c128caef0482)) (q (w 0x25e2608097058f 0xd0e70e8f4b01c9 0x107628b8d3d10bd 0x213c432828b0fdd) (w 0x1fd443c889b106e 0x11465a88e1b083a 0x228c42c891510dd 0x222456c88988aa7)))) (q (q (q (w 0x11464fa855308a2 0x1f2c63e8b510fad 0x6cc0da84510af3 0x4bc098818d0686) (w 0x16c04f80971ae6 0x2f5403d84c10ef6 0x8a41178c8119ae 0x1a2c00a825103d2)) (q (w 0x1dec02d85870d12 0x11464fa8540812f 0x115e23184570b99 0x1ec16380a508a1) (w 0x2f94120899f08ae 0x1a544a084e316d2 0x30b4128457d9976 0x13d4492827e8b0b))) (q (q (w 0x161434a89410afa 0x11f40b0457d80f6 0x24bc2a085859956 0x1a544a084e3058e) (w 0x12a46c645998982 0x167e610853e8b3b 0x1674071815b02f6 0x16145ee83e308ae)) (q (w 0xcf416383ad125e 0x9342cc868d0682 0x15f412881e919ae 0x16c04f80190982) (w 0x25e04b80150ef6 0x19d473584c10029 0x2bba04bc09f012e 0x9ec03d89951922)))))) (q (q (q (q (q (w 0x54260809701c2 0x15f64e1815a88af 0x5ea2ccc6970759 0x1c661881c100e2) (w 0x38c03880bb08ad 0x3d342be809f0032 0xa7c00a84c10b32 0x1545cf4071812e)) (q (w 0x34ec57780558482 0x25c00a807101fe 0x12a415b864280e3 0x38f475d859e812f) (w 0x24403b81c1000a 0x11d4247824d04fe 0xb1c2cc8c15044a 0x1ccc36c86950c32))) (q (q (w 0xfbc33a85ad1336 0x5b402d809f1cd6 0x2b8c2f88aef002a 0x1de0388cbb0cae) (w 0x23c05dc1ad1d5d 0x1b0462681cd065e 0x9fc7818d1b1e9a 0x2bbc00a807703fe)) (q (w 0x1c432b8ae30be2 0x7a457383f680e3 0xfda03bc07103da 0x7b40f4833119e6) (w 0x115e0ff8014858f 0x1da260cc3d146d 0x115c26e864305f2 0x1dc163830280ef)))) (q (q (q (w 0x79203bc07108ae 0x545ea827f0052 0x2b34402868d09c2 0x3d3404f898b0c76) (w 0xb1e181830500ee 0x1ec0478b19172d 0x2f5413f81e502b6 0x201400a829f0032)) (q (w 0xccc67583e301c6 0x3d3402d809f06aa 0x2adc269830300ee 0xbe618284c1058e) (w 0x7c41aac4251209 0x954134801f092e 0x32a421f81cf011e 0x545ea827f04f2))) (q (q (w 0x134c26d82f90b66 0x16c04f8019058e 0x130403b8f4d00e2 0x32a400a42c7860a) (w 0x5ec5d642f99326 0x56c03d826704d2 0x545ea827f04f2 0x201417c833301c6)) (q (w 0x27c00c82c7197e 0x1dc7a6807100b6 0xb1e18183050982 0x96c02bc05702b5) (w 0x1760bd815b00ba 0x1cc0e0815b1775 0x172034c06d00d2 0xa7c00c80690e5a))))) (q (q (q (q (w 0x20147a680e30982 0x137432180771316 0x17616380ff013e 0x17400a8da91759) (w 0x1c426082c701fe 0xbf426e864280bb 0x8244a981ca80e7 0x3d344b58d05002a)) (q (w 0x2eb403d805d00ee 0x2304754425b80e2 0x351c2168a3c858f 0xb1c69c88111d46) (w 0x2adc34980150412 0x39cc610849b09a6 0x2eb403d829f037a 0x1c9c3f442c785ee))) (q (q (w 0x252c3fb87f30e92 0x82413e823f0e7e 0xb1c4c58805002a 0x1c45d6807b04b6) (w 0x96e02e80771e9a 0x2504211863714f5 0xccc39d831509f2 0x1cc02d809f0cea)) (q (w 0xb1e02e80150412 0x34e4751895f1a8d 0x4b40df8dff047e 0x72c17b849b09a6) (w 0x824163863d0c76 0x3084072825b002a 0x3d3414f8071013e 0x96e02e807300ee)))) (q (q (q (w 0x33144088af117e9 0xa4414f8233047e 0x227c55588a2858f 0x114c3e542f98a2e) (w 0x1a8a17ec51712be 0x15041df84578cfa 0x2194494847f06ee 0x2224453884f0ec2)) (q (w 0x245443644c185fa 0x15f63ea88a110ae 0x15041df85d708ad 0x16cc23f837715da) (w 0x213c751876110ca 0xbf42608889114e 0x2345f48ec50afa 0x255c163827d00f6))) (q (q (w 0x18ec0e582f70936 0x3d34038805b0c7a 0x541048077053e 0x3d4c27042c780ba) (w 0xc5427c89410c6e 0x82416386750666 0x1cc02d809f002a 0x15c4f242c780ba)) (q (w 0x56a17ec17d1862 0x279413e817b047e 0x1fb448a87e888af 0x1ec04687f70e2a) (w 0x166603484568983 0x167667584d31315 0xbf40e084c10b31 0x5414f80690412))))))))) (q (q (q (q (q (q (q (q (w 0x642ce8d0500d3 0x38c12d805d00ee 0xbf67a6809f058e 0x2fd46038f6b19b5) (w 0xbf403488111a6e 0x6412d82c701c6 0x1dc14f8f4d013e 0x3944291406980ba)) (q (w 0x38dc68e821484b7 0x1594682825b02aa 0x1a453482b3065a 0x3d3403b805d00e6) (w 0x28fc2cf405d80b6 0x10d41aa8475092e 0x7a41a5826b04d2 0x1a60f484d503e2))) (q (q (w 0x6340348ecb0b3d 0xd5423a84970142 0x278c1a5826b04d2 0x1a60f881e90032) (w 0x38c22b89f50b3d 0x1a2c1e484350032 0xd2c13480a513ca 0x134c0348ac10836)) (q (w 0x39ac33a8005178e 0xb4001843f1bfa 0x9c04f80710426 0x16c02e82170042) (w 0x226c392407383d2 0x3b1420e851f10f2 0x129203bc4b5010a 0x1de2a08077136e)))) (q (q (q (w 0x27d429f8c7d1c36 0x10d40528073020e 0xf2433b834b04d2 0x106c20189e50d16) (w 0x126c26980691582 0x39ac33a8005178e 0xb4001843f1bfa 0x84c10b8021004e)) (q (w 0x16c038805d03d2 0x1dc4b34073813e 0x41c4fa88e30a7e 0x19dc0028bc70936) (w 0x27c02e8e6b0cea 0x167a03bcbe90806 0x2fa400c80e308ae 0x1a434583c916be))) (q (q (w 0x27940028bc709a6 0x17f423a827d04d2 0x37f4735867500e6 0x9c0168003087e) (w 0x7a410982170042 0x27c02e805b00e2 0x101c2ab87248143 0x85647385710ade)) (q (w 0x14fc2a084b51c7e 0x284083825b8b0e 0x17f45f4844108ea 0xf240398b5f0bc6) (w 0x134c33b80690d16 0x37f47358bc70cea 0x9c016843f13ca 0x85c00180050042))))) (q (q (q (q (w 0x16c04f81f70426 0x7c40f4805d00e2 0x1a633b825a805b 0x2192039c02d1321) (w 0x386c28b85530516 0x3b0c03b853f18fa 0x24407e80370686 0x9fc03d8ec500e6)) (q (w 0x1a2c344802d002a 0x27c02e8e6b0cea 0xde02d81e90b6a 0x8443cb8b3d0f1d) (w 0x35cc254831e80e7 0x234047834b1ab6 0x1cc00a803704fe 0x1c402d85b5082a))) (q (q (w 0x39ac33a802d03d2 0xde2c3809f00ba 0x213c43282eb126d 0x3b140c48517106e) (w 0x7a475f83c880e7 0x1104039806880ef 0x3d8c762851700ee 0xfbc29f8c7d1842)) (q (w 0x7c402d80370b52 0x39ac33a868b005a 0x2b2a01bc09f00ba 0x31f428b806997c6) (w 0x41c7b1853f1d8a 0xde02e802d006e 0x9ea039cf3300ad 0x1de73989651ec6)))) (q (q (q (w 0x3d7c30e8475006d 0x39cc03b801518a2 0xf2203bc02d00e2 0x5419f827904ce) (w 0x2847b18b988143 0x39ac33a802d00ee 0x3d2203bc09f00ba 0xd5c0398269000a)) (q (w 0xe8400a827f04f2 0x16c00c80a11d96 0x39ac33a802d03d2 0x84e03b809f00ba) (w 0x96e00280090121 0xb1e0e08c3101c6 0x12a40bd80c10c85 0x23c13c84c104ce))) (q (q (w 0xbf6039801900da 0xdc23a8f5f13e9 0x5e40bd811b1282 0xb1c13c826704d2) (w 0x9fc03982fd17d2 0x19d401680710032 0x1dc04f805d1cd6 0x3047a5402d8426)) (q (w 0xb400a403781c6 0x1de56888a8805b 0x38e3c885dd1081 0xb400a823d0695) (w 0xb602e805b03d2 0xd0c0b5816306d1 0x28c463c812f0c6e 0x13e45f989f709c2)))))) (q (q (q (q (q (w 0x3f400a809f0b3a 0xb1e03b8b328427 0x19e217ec89911b2 0x10b445388a305f2) (w 0x67456c431f88de 0xcb63e588890ebe 0xd567318d450ed1 0xbf4196831f0faa)) (q (w 0x7c014821313ea 0x9e45ea807b0122 0xb4038805b04fe 0xd54448401f802a) (w 0xfd435742138faa 0x1fd443c889b113e 0x2b6423880b1080e 0x21452f81191bf6))) (q (q (w 0x5fc237431f833a 0x1d8429f8c75085a 0x1fa0bfc31f1c36 0x10b44af80b9034e) (w 0x31f462c8f370ea2 0x1f243de87cd0fa6 0x1dc203fc21302fe 0x5fe3ee80771cba)) (q (w 0x386c3b086190b35 0x1fc23a847f001e 0x382a007c21302fe 0x61c0c484e5028a) (w 0x9fc642807b112e 0xcb424484851516 0x351c44c875f033a 0x222444587f1106a)))) (q (q (q (w 0x3e00787cb10ee 0x1c402d809f003e 0x541a7802d00ba 0x2f5404781e2803f) (w 0x190a0bfc01504fe 0x28f424d898b100a 0x20447518d47085a 0x1c400f817f1a72)) (q (w 0x250a00fc097005a 0x5424d807b1316 0x10b40cc8a3d0312 0x2fc46a38d3701de) (w 0x2d8c69c88111d46 0x1de449887e482ff 0x2f54622807b011e 0xb0405b41a784fe))) (q (q (w 0x52109c2f505e6 0x17400f8097034e 0x211c7118758834f 0x1e5a160c835106e) (w 0x6b4160807f1f02 0xc7c1968898863f 0x27d429f8c591c36 0x69c0d68015001e)) (q (w 0x174038805b013e 0x3e00f834f005a 0x2d44647895911dd 0x14f44fa84e31d72) (w 0xdbc1148c090a7e 0xe3c61082250792 0x1c9200fc2250792 0x2a9c17c81a78622))))) (q (q (q (q (w 0x2f9c23e85370b16 0x222444f883710ca 0x147c35487f51136 0xbe62ec85170a3a) (w 0x1b141f98313034d 0x11f42f28c2b0a26 0x22fc423887517ce 0x232c4548887101e)) (q (w 0x69e73182f91132 0x120c24384b71e15 0x22643298eb910c6 0x14f443b888b0fe2) (w 0x69e0d38b510a7e 0x102c05c84af0e39 0x2a2c56c8a3d0a1a 0x228c21685e50a2e))) (q (q (w 0x224c46688d91166 0x8a4604801f034e 0x7dc1a786250432 0x11f43108f56803f) (w 0xf9c1f5856108ea 0x3a8c6a38d0515b2 0x341200fc01f1022 0x1f5a05ccce7197e)) (q (w 0x311400a41a795ca 0x1f2c3ee8cab00fe 0x21ca03fc0b9069e 0x21d44a085170cf2) (w 0x3a7c78f8f731eea 0x6341148225079e 0x3a5c72c42f9833e 0x65417c817f180e)))) (q (q (q (w 0x2e40d3807f033e 0x27c04b800f003e 0xb402e807100b6 0x8944a08062801f) (w 0x130200fcd050452 0x13e413f8d7518f2 0x39cc00a80390682 0x63461d806317d2)) (q (w 0x1fe28b8b0c80c7 0x34e44088ea31cb6 0x7e00f80628173 0x227a031cb510ca5) (w 0xdec1bc8e5f14d6 0x147c2ec8a21109e 0x18c73185170a3a 0x386c647887480c7))) (q (q (w 0x2b5c0ed853f0f2e 0x3b1c03b847d143a 0x22fc42f884711a6 0x1f744548887101e) (w 0x18e10c80631132 0x5fe0a3842d14cd 0x224c46688d91146 0x7c03188590fae)) (q (w 0x20545e3401f8172 0x344088d47085a 0x39ac2b28c851a72 0x19d400f8c851d46) (w 0x3c73586450aca 0x27c038805d005a 0x126c035400f80b6 0x2fc46a38bf5178e))))))) (q (q (q (q (q (q (w 0x7e69c800d1d46 0x30ac23780170d75 0x1a14207853312ba 0x317408a89d70d06) (w 0x1f0c4df8775002a 0x52c3e487cf1266 0x144c0a38d650292 0xb621686ad0a2a)) (q (w 0x14cc35d808908dd 0xc4c5408b1f12ba 0x317408a8849033e 0x5044df877f002a) (w 0x20bc42e8edd1cf6 0xb43e2884b10a2 0x144c28a850f0d5a 0x96a016c42d12be))) (q (q (w 0x17613e83bd157a 0x2f1c0048255002a 0x218a016c02d0936 0x9e41e481f7123a) (w 0xd841ae823306de 0xdcc009896c80c7 0x218c4788913046a 0x39ec3d481151e3e)) (q (w 0xa64321849b1b76 0x317403182910526 0x225c4df8785002a 0x1fc441a89b7109a) (w 0xb43e588771116 0x2a04705402d8432 0x1ecc08a8f7311e2 0x36ec2898515085e)))) (q (q (q (w 0x22bc43f8f670a1e 0x172031c1470ffe 0x2f1c038c00904aa 0x5462e80630936) (w 0x215c46889bf0f1e 0xb43ea8891107e 0x36bc215895c805b 0x1704031ca81096a)) (q (w 0x63429f85411eca 0x4c423a848f0bae 0x8a411386210c3a 0x8cc12a804317aa) (w 0x18c23740b998ba 0x6347b2853f0a82 0x4c4021808d08ea 0x8040e5807b0c42))) (q (q (w 0x9e413e83bd044e 0x2f1c26984dd0172 0x1e1c00a8c5d00e2 0x20dc42788a7137e) (w 0x226c45088890f9a 0x6401687f510f2 0x27c00f86251562 0x39ac32d86251562)) (q (w 0x196c60c805b001e 0xb6007805b1cd6 0x7a42fd8aa11325 0xfdc007805b0032) (w 0x18e00786251562 0x1c61f7848f1c29 0x2e614f834d1c2d 0xc12016c0630059))))) (q (q (q (q (w 0x341440280b901fe 0x19140318e6a8173 0x7a41fb402d805a 0x5407f8d3a80c7) (w 0x52e51a80e08293 0x18940078ab100c5 0x69e2698df480c7 0x36f4550826f1009)) (q (w 0x1ec13d423592ea 0x544b2827d0533 0xa7c1d482671ce6 0x2d4453b8be685f3) (w 0x222445188a7148e 0xc7e48986231142 0x1f54196ccab18cd 0x21621aac7cb0f9a))) (q (q (w 0x215c426837997ee 0x5e4739437b909e 0xdec18f83e7831a 0xa7c03d807306aa) (w 0xa2c214407382b2 0x1b8c1388072863f 0x8d405c82f90d6e 0xb43128ab100c6)) (q (w 0x18e00c800f0d32 0x1a0a039c4dd1549 0x1e5205cc68511da 0x21143ed88a7143a) (w 0x84674082110172 0x191417cc6bd1d3e 0x3c735865b00b6 0x21ca1aac063005a)))) (q (q (q (w 0x14d4173437b9c9e 0x106e74086851a12 0x10b447d8535149d 0x67c7b9886f1092) (w 0x3dd41bd841b13ae 0x2f1a20dcf1f1e42 0x126c20ec71d015a 0x98c2278d9306fe)) (q (w 0x11f453786170ab6 0x111a1bfc62516a2 0x29bc131837f07ae 0x852215c47d0c2e) (w 0x2a0423888c91bda 0x29bc227842b080e 0x2d445f384b508fa 0x229c2f28724842b))) (q (q (w 0x19fc207842b910a 0x275c3ed442f8ab2 0x65e0cb882e887f 0x2f9c10a84b5085d) (w 0xc4c46b442f96a2 0x10bc220c84110de 0x111e0d5843f032e 0xa04341859103b5)) (q (w 0x200c440886f11ae 0x224c46288411166 0x76a22bce810fae 0x20f44358483828e) (w 0x165444f887d0ffa 0x103c21585591a12 0x3a0446182150ab2 0x10ae5a88be7096a)))))) (q (q (q (q (q (w 0x12163e98d090fb5 0x12264478d09112d 0x230c22b84850856 0xd54083841b088e) (w 0x196c02d86450d32 0xb400780631cd6 0x244c34d88f086ab 0x21f43fe883d0bca)) (q (w 0x14d463a441b913e 0x156444f841b028e 0x1a0c68484e909ca 0x145420e442b8d0a) (w 0x31d424d84b107e6 0x229c0a3806b1856 0x11f421588c91176 0x1ae31284850912))) (q (q (w 0xb9c486814d15d5 0x1ac3eb88931146 0x1e42035c8c31d02 0xb9c4df890d022a) (w 0x2164449884111ae 0x6342178964829b 0x4545bb801f1746 0xc1c0a68699020e)) (q (w 0x39ac322865b00d6 0x19fc1d88540803f 0xb9e23e830714de 0x2d444b282151db9) (w 0xf3c340818d09da 0x6543d842158c16 0x19fc2c485410fa6 0xe9417382150c2e)))) (q (q (q (w 0xc1c34c847d0792 0x196c0358307029a 0xe946b1414d8c8a 0x2174453801f0792) (w 0xc1c3128ab1029a 0x196c02d835500d6 0xb40318e6b0c8a 0x65454e401f801e)) (q (w 0x1e1408a87a90a32 0x20d44268897137e 0x21dc444888b0fe2 0x1ac183801f0f96) (w 0x39ac322865b06aa 0x3c02d802d00c6 0xb628c8a9c803f 0x4545d187a9031a))) (q (q (w 0x306c18381ab15de 0x23ec75280150912 0x223c4268893112e 0x21dc444888b0fe2) (w 0x35941af40638f96 0x1f3456b876080d7 0x1734119842700d6 0xf241b786ab0b9e)) (q (w 0x306c5778c8f13ea 0x2f8c0c2406b802a 0x31ac6118540822b 0x3842c28d4b022a) (w 0x1914031806b0346 0x16c007801f1cd6 0x3a9c0dc812c80d7 0x6542a0875b09c6))))) (q (q (q (q (w 0x309c3d1847d1a8a 0x1ac3e2884f10b2 0x18c039809f0686 0x3c00f8e6b0c8a) (w 0xe941e4406b80b6 0x2bba035c00f00d6 0x45600a833b1836 0x8420a6c1a30421)) (q (w 0x5341d283cd031a 0x19140358307022a 0x16c007801f1cd6 0x1f5c21f848480d7) (w 0x227c68488a6822b 0x2a04455841a829b 0xa144b642159a12 0x22ec43983c305cf))) (q (q (w 0x854422880b110a 0x5344898089010e 0x12d460d8aef0432 0x3a045f3853f002a) (w 0x53608a806308fa 0x13a42728e350d35 0xa0448988f10d0a 0x200c451888111ae)) (q (w 0x53442c88411166 0xdfa0a6c11500c6 0x2f9c2c484e909ca 0x1a4210ac86110d6) (w 0x20e45f384e909ca 0x854189883d1066 0x1fba10ac441032e 0x244c044808705ce)))) (q (q (q (w 0x221445d88a710e6 0x110410a88451016 0x5460d8aef0432 0x16ec34c814d032e) (w 0x39ac322811500c6 0x138c183813080c7 0x2bbc47d80391a12 0x3c840cf8b2310de)) (q (w 0x2fa47398e9f06f6 0x1ac08a8063031a 0x1cc00f800f0032 0x18e735864500b6) (w 0x244c00a807b1329 0x222476988a280d7 0x30cc7538eda80e7 0x1cc03588591092))) (q (q (w 0x23ac5f34073853e 0x298a0a6c88f118a 0x1f1c3ba82158642 0x3a7c0a680730fae) (w 0x1ac4534073853e 0x3a7c03987db10ba 0x175c2fa8aef0292 0x1ae14f88e115c6)) (q (w 0x13fc31b89c71329 0x78c0a48c2f0206 0x399c133843915de 0x17cc35b86b10b9a) (w 0x3d3403583e317ca 0x16c04f801900c6 0x18e007801f11c2 0x6442e981a70469)))))))) (q (q (q (q (q (w 0x2ac400c801f00c6 0x28c200fc625001e 0x196c0c8823509a6 0x18940078ab10032) (w 0x1ae60f801e80c7 0x21944318e7512bd 0x1af40708da110da 0x4b401c81be80e7)) (q (w 0x1cc00a8c15025e 0xe6c1b180e500d6 0x29a435a89f906de 0x3c04f80190c7a) (w 0x126c031801f012e 0x23c0df406b89ba 0x80401a802f0256 0xd0c13b824903c6))) (q (q (w 0x137400f8097013e 0x54035863709b6 0x1f3455d87d480e7 0x6c40a6c1870f96) (w 0xbc793807b011e 0x80401a81350466 0x27f41b483670bae 0x64039839b0d6e)) (q (w 0x136c26e849b001e 0x18dc00f801502da 0xa1c146407380d6 0x7c04b800f00e6) (w 0x1e02039c06b0c6e 0xefc4188873137e 0x9240aa836906de 0x5473986bd04ee)))) (q (q (q (w 0x7c04b800f051a 0x21ba0c8c0630c8a 0x21ac439878114c6 0x225c66e88d0834f) (w 0x61407180b917c6 0x2e635e801502da 0x17e41f7803d1ac1 0x13b45f3403d83d2)) (q (w 0x1f6c3ba87d701c7 0xf40fa80b90f96 0xe6c1b481350d6e 0x2e618b8a62807b) (w 0x1f0c3ed87750fae 0x342447541b18fa6 0x297c3b742358d0a 0x1a120d8c1b1046a))) (q (q (w 0x3adc0d888d711de 0x6c4614814c8363 0x8b4115802f00f6 0x6dc1e48307044a) (w 0x8cc01e83cd031a 0xd9c2eb813503c6 0xe6c35b836912de 0x6403980370322)) (q (w 0x3c558805b013e 0x18c00f80970c4a 0x191426d84dd0936 0x288a01bc06b0c6e) (w 0x1ac31b80371202 0x125201bc01f09ba 0x18842fc848f0822 0xd8c504403d8c3a))))) (q (q (q (q (w 0x93c60b406b8d6e 0xc20083e30c06 0x246c0148dea8007 0x16c04f803d0006) (w 0x7c32186251562 0x1ce31d800f0d56 0x13840a6c9e70029 0xbc43f2419180e6)) (q (w 0x190c14880970322 0x3a4183801f146e 0x52039c07309c2 0x1ac35580730dbe) (w 0x3c00c8225045a 0xdc31d864303d2 0x246c00f4073803e 0x2340df41918c86))) (q (q (w 0xe6c1c8827d160a 0x9244c88ce3044e 0x27c00a80fd0322 0x1cc00f8037001e) (w 0x6c40a681048363 0x7c04b8037146e 0x246c0148c96820b 0x53635b81e90006)) (q (w 0x17e41f785ad0079 0x53635b814d007b 0x368443989b30f01 0xe6c1c880e10d7a) (w 0x2ac400c814d06de 0x19143218625001e 0x18c00f8a370c76 0xdc08284e100b6)))) (q (q (q (w 0x9fa0a6c015013e 0x273c48d41b18052 0x6435b803d0006 0x138400a805b03d2) (w 0x7c01b8643020a 0x27c312800f1562 0x104c62784008007 0x54001839b0686)) (q (w 0x1cc08284e1029a 0x16c04f80370c76 0x2de2001c01f001e 0x9e413e8227011a) (w 0xdc1008190806f 0xd0c1c884d904f2 0x1ac1b1809f0736 0x134c321863b0d56))) (w 0x64007801f0006 0x6f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,1094498968761958569),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,138554774405300),(10,174),(12,1990877),(13,9298280541963551178924),(14,2109625644654627942976574546575431),(15,133605830901940),(17,133606165790750),(21,105563586428961),(22,247615513354708236595070492701),(24,15052993570294320398402),(27,73450582321189336445690009),(32,50780788066544879878111366),(39,1135043461780512846),(40,918828892453724301),(41,66497856892333821424468114),(42,129207784300717),(43,102264984453263),(45,133606166773940),(46,596756620582851294478785134739),(48,1139547611097399374),(49,136905506963636),(51,6383294109016499798155),(52,6715299439453808091150),(56,8892357580804968489105),(59,1135035757279961163),(63,563013732679901275),(65,6752310067930112245898),(69,193138594659002634868287946758),(75,133605830910099),(77,114910240563337),(79,133605831123124),(80,1121502421698527385),(81,9298276008122253246514),(87,136127569615129002432285129600678718783498),(91,282270278373146871828672757766),(92,544997684231462937),(93,138555109343376),(95,8117414157133615882380),(100,116010826260627),(103,1035946674974253203),(111,136904701657289),(112,133601133002782),(113,544997682620661785),(122,14462490561363849658374),(123,100617461899411),(134,563009333223759931),(138,74962256289195869042802718),(140,355801964828868625),(144,4462667441650463633521819805425804),(158,8965955375123829317662),(164,12282306713),(165,8965955375125640773654),(167,14955417426364607916704153666395979791),(169,136349643145306),(171,12483526811),(172,1392782),(175,9135411188751258165245873797788206449078548275226),(176,72542412185411873017167903),(178,14563377184),(179,2542540876046730643000873596484587731315580954),(180,1392655),(182,129207784399023),(184,1022419930287661190),(191,4612167953620597694495),(197,1139536064882999453),(199,73446708122085550532780070),(200,8966135548799429460102),(201,1080966727188471920),(203,9150449853955188408377),(208,136901480013993),(209,10470228001),(210,1121529364297031849),(211,74962256289195867029110840),(212,8670811983985437507616),(213,1116998272918601785),(214,10201727009),(215,6862873374452841963534),(216,109413152374919),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(237,1193225994195621971817470324863497590911787034),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,12550602785),(252,544992183451983894),(253,1139544311555596466),(254,1324114368224616454),(258,1121499123834757255),(263,18943101413719356199588435142595698698),(264,5030631862444568884046170247594016),(265,2312358120432929795938135138451462),(266,544997684231544857),(267,1035927981128999046),(273,15906463915),(283,6383294111765278867592),(284,1342104577746755594),(285,6899870506965013037088),(289,102815948316811),(291,1044953873154768926),(296,8671005642625423630504),(297,1121529912375287977),(298,1053944578930204810),(301,9866182799),(302,1121529912375042229),(304,1058448728716075162),(306,2332724720236450689190755142156294),(310,7674696810111240904840),(315,842270998598598802),(317,837755294745616398),(320,1080966172666748955),(321,126456052400296),(332,837755302194708511),(335,1581239),(336,11289920813158069854226),(337,2515266397298923014271456770277404),(339,101167352160403),(344,517946396431958042),(348,837769598330101906),(349,1103514961828012178),(350,1089973376486105234),(352,1135007171319611424),(354,112434676557185976996888658),(355,9298212923639723581454),(356,1135043455740018718),(358,14315123807346273828881),(380,614090803521092561402093305972),(382,1135039063197188110),(394,136901480038553),(399,36574175408367542556950545),(401,12953493537),(404,103366643826861),(405,616567590700032046229385224337),(406,8854919090573794328590),(417,74055672586945935891988629),(418,73449364836083770150199448),(419,1116998273120780440),(421,1035927981598785704),(424,19647221532263342242340896),(427,8486322025257118072966),(438,56220658967276348559015992),(444,72542411847608363645353998),(445,136352327729185),(449,75264044855605821846126734),(452,68727262109756),(471,1135012671898730652),(473,9298028310144627318940),(478,1049465169229766826),(482,644047184454737949),(488,6862891406991749799958),(493,4612194984015730270287),(496,106115489833105),(499,8117432186925086769185),(507,8634103149477974409388),(508,12027736547206386761800),(510,128648162664478),(516,103908211294240),(521,7416487435122425118868),(528,564567458592767445992035500180),(532,36574175408367542557081632),(536,1139547611097038878),(538,864769203177062433),(539,72846451646455971801587881),(542,4612208498113818263597),(543,1116998272918429726),(544,9150666030035837517881),(548,15838871633),(550,1139539911294541999),(552,131951059730464),(553,837720113729355807),(554,8892398125847945208020),(558,51989713904173907562283144),(560,563012081935835168),(563,16106864721),(573,131951059763232),(576,9335151509361906786461),(577,1193225996189727639297385220876411871915409439),(581,138554572243025),(583,1085492868750647441),(584,563012083009675324),(587,16107839632),(588,12953550881),(592,1522266157712302098),(593,74962440815207044082999471),(601,112434676557185976996626482),(604,2535600816102142132265419658395682),(605,131957033328807),(606,1121529362283692178),(607,15052993573043099418649),(608,58035302318507829209718918),(612,455616342022563348727372857480),(637,102816686727334),(638,139104395567134),(643,4243192539749491818523),(644,1139513522008703133),(658,2515266406971510306941989988876316),(663,16913244316),(664,648580474654162974),(667,563012083009781839),(675,194620672491619),(676,2515308499047396165929477815418908),(677,16242262243),(679,15705358563),(680,16242229475),(681,8855301948771137740814),(692,15503655095),(700,138554571489310),(702,1053947878404079630),(704,277328793864097631546246447120),(710,139104597278893),(711,8412584596254762442891),(715,106115221397649),(719,138548934737952),(723,1040432123599093792),(727,9335174029561080512725),(728,1117024664621465800),(731,1117020816129196200),(732,1349350269887634802329223172947830304489553943),(740,828762946549137542),(744,132506923163821),(750,247715573772009497),(751,1121515066753458342),(752,9335142475223409205418),(754,50033081294880),(755,1139531664554606765),(756,1392806),(757,15838355486),(768,1135039063399415980),(769,1080994218401956012),(770,1139547611231625394),(775,4464621020978478514208),(777,37783396497502685851615297),(780,136905372598441),(787,139104396075216),(800,1012654900665982928595003195398),(808,50583440711705),(809,8855491066420651589710),(810,297140974714950986839901093940),(812,139102986346675),(819,819718359335002163),(820,133604757184693),(822,9335156008563756302517),(823,9150688575525389566132),(824,1117027414004367540),(825,623997044361407791257462669479),(826,1135043461982617780),(846,1080992561818869790),(861,14351864145614343323654),(862,1116998272919207993),(863,14499438098204019736582),(865,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,106115422724241),(870,138548935098401),(872,8929093420972244148338),(873,1121528812863299737),(874,626472924366164552817562976456),(875,32040223802813787805122570),(876,136905372475561),(877,14499591248083033849922),(878,8929093414374704300060),(880,3186983),(881,130304208887976),(883,4624936607492623158634518515122312),(886,11745321099),(888,73146838206245638688153714),(891,869295893622489232),(892,14942371661443848872002),(894,136902151209129),(895,80273610948675),(896,2028448957264014187361744988487686),(897,3187015),(898,14647165200672710262850),(900,1121529911972421813),(901,7674633752569162375303),(902,14942313105852063088706),(903,517946396499173414),(905,14832705692),(906,80273610948638),(907,262466865186225991416331452422),(910,34458075586179676921987090),(911,58830449516621),(914,297135835857880420980431011864),(916,1089951383434608754),(917,1080944184179867760),(920,851280947034923158),(922,68915893012529460500758681),(924,106115221364881),(926,132506654941329),(927,702641815480746012),(931,1058470169796796589),(933,842269349196734603),(938,43432789884945),(939,123616834470152191827386402),(974,544971293066715167),(975,16174129233),(991,562999985160208413),(992,35737819283481),(1007,8928926755893415239707),(1008,16175046873),(1014,864771402066083904),(1017,80273610948686),(1024,1040455772025577647),(1026,1026919683100868776),(1028,65287897906425678936473735),(1030,824258249557745814),(1032,1135006073687965820),(1033,544971293066526745),(1037,65289668811875002524770439),(1038,1139540462124204220),(1039,20771621605574722358532351492748804162),(1040,277330306866150144393750085666),(1041,544999332492271641),(1042,58035412769258448464633883),(1043,1094477525197996179),(1045,1139544860908789941),(1046,1099011913835520147),(1120,52896887902249042893193350),(1123,76171477306278366437277864),(1136,139104396075234),(1138,62127709175878),(1140,125359158403281),(1143,1117024659184681049),(1144,409860003831472150),(1145,1117012018828288152),(1146,1085494518957334697),(1147,125358889861273),(1150,56826413437437686706446470),(1151,2028448957264014187371642338213922),(1153,74962256293719262832951494),(1155,828762948495417479),(1156,76473524293741835720483018),(1157,1139547609688113333),(1158,131951865233501),(1159,83571004612638),(1160,828762947153240211),(1161,409860003831472142),(1162,409863304178294798),(1163,132506654998697),(1164,4464621016580431937568),(1165,1094477525801844870),(1166,544971292731129894),(1167,562985691509096496),(1168,1121530462130905259),(1170,109962371203209),(1171,1085495068981780614),(1172,1044903840342433882),(1173,129758144094347),(1174,1053937427674308639),(1176,30238650343438),(1177,1139543208419590174),(1178,139104596893867),(1179,562985691509096480),(1180,562985691509096479),(1181,131947569610782),(1182,136905372827879),(1183,1044962122311065775),(1184,136904768422041),(1185,8412526041763293757582),(1186,851266649557827642),(1187,463924643125338182),(1188,851266649557827614),(1190,139101174341792),(1191,127005875364010),(1192,16980418780),(1194,1040432131183337622),(1195,136905573728409),(1196,9187573042176412975271),(1197,7121285487298574753916),(1198,14315123807345938333762),(1199,481935743771099215),(1200,16980418748),(1201,9335079442970366541992),(1202,131951864578078),(1203,9298023806535872020510),(1204,76473745650164369345388712),(1205,16309330098),(1206,9135121246392914320891094153031535434934031302662),(1207,103366643826827),(1208,129205167055014),(1209,1062978718233223343),(1212,127005875363982),(1213,1139547611231748312),(1214,73451135926201572067238057),(1215,1044962120432017583),(1216,1134992872366907451),(1217,842269348726947979),(1218,1080963972033069088),(1219,1121523865061089449),(1220,116560246309013),(1222,102816082436235),(1224,1360011),(1225,1117025214578606248),(1226,100617059377294),(1227,16711983288),(1228,842274297670213779),(1229,16175014089),(1230,129206173802669),(1232,106115422855328),(1233,16174129257),(1234,1116998273120780461),(1235,1090000866155315312),(1236,1085459878837821574),(1237,102816753819802),(1240,544998782736703544),(1242,1135043453391888414),(1243,12482887707),(1244,8412584594056007590023),(1245,9335151504415446753448),(1246,563016481593065532),(1247,66528238559257),(1248,139104396075209),(1249,129207784136843),(1250,9335169527061703000269),(1252,544971292731113504),(1253,1139543212648317098),(1254,134702725243019),(1256,129205167054990),(1257,139102985822269),(1258,1139544862318485724),(1259,864791192133902366),(1260,517967838720778295),(1261,1117027414004408500),(1262,6457126100960874528823),(1263,139102986403957),(1264,139100838338653),(1265,1085495065290580110),(1266,103915594293390),(1267,11745288327),(1268,1139544860908855477),(1269,517946946456313882),(1271,139102986403949),(1272,977391632407404710),(1273,1121523315305160857),(1274,16107307089),(1275,9187505471138766872729),(1276,1139544860908855483),(1277,905332938857848998),(1278,8965964399368870273158),(1279,563012083009683516),(1280,1026919682631098536),(1281,563012083009585200),(1282,7084252354570109820987),(1283,65288783350142316842197135),(1284,12416532649),(1285,1116998273120706712),(1286,1139547609419415733),(1287,1139547609687883957),(1288,8634112159971199967296),(1289,9187564043223696793773),(1290,352271),(1291,85214298890254),(1292,1139543211641249949),(1293,12953493664),(1294,3357573164031870754841),(1295,16175046861),(1296,563013732679901244),(1297,1094477526070509718),(1298,9335043396581228634280),(1299,1139547611097522349),(1300,78617229123606),(1301,76169447853639547732762748),(1302,788221196402679830),(1303,136905573867689),(1304,136905573990569),(1305,563016481593196636),(1306,837755294745616406),(1307,1094498968359362743),(1308,65289410557456870878118033),(1309,563016481593032760),(1312,1099011915513651375),(1313,562985691307573277),(1314,16175169737),(1317,136905372786896),(1318,869298094524833945),(1319,414381198463688735),(1320,16174940265),(1321,8892267458776856535065),(1323,481939042305957930),(1324,76473450479740094089068732),(1325,1085495068109471917),(1326,134702725243050),(1327,355801964828901393),(1328,14831779872),(1330,124807523049625),(1331,68725584248858),(1334,8929066404872709161106),(1335,62129655578703),(1336,4624785577901135977530008940945544),(1337,68727262249051),(1338,30790016745487),(1340,62128581246993),(1341,8486475166888049688710),(1342,119309361143986),(1343,50029859676182),(1344,66525755678752),(1345,9335137994166387810461),(1346,562985691509096473),(1347,9335146978822566682758),(1348,66526627758105),(1349,68725584363552),(1350,15772000271),(1351,869297544769020057),(1352,846779546028187787),(1353,1116976276646346784),(1354,50583440990233),(1355,37783396389389903293841439),(1356,2454431560583041301546289728946210),(1357,1085497265521762464),(1359,134698563895388),(1360,1139547611231781084),(1361,134156727820466),(1364,544999334170198057),(1366,1121523865060974759),(1367,1139540460647653546),(1368,16980418674),(1369,1103484725191131290),(1370,1040455771153162409),(1372,1121530463808970968),(1373,486447589735653418),(1375,132506990518417),(1378,1121529911972389045),(1379,8633923006042299809964),(1380,62128581705807),(1383,8412566580757211185309),(1385,6973711533054328791094),(1386,869297544366366874),(1387,360331405865246737),(1388,68725584298016),(1389,132506655146185),(1390,508942496047562769),(1391,73752592536779443454320793),(1392,869290946961080462),(1396,6936818045462168944774),(1399,129204697268392),(1401,837755294678491163),(1402,76473487305652255388516522),(1403,138555109081181),(1406,8855491047726470709262),(1408,123617277192009961460531234),(1411,9187573055923462799573),(1412,106114483224733),(1413,4612167953620597465117),(1414,563013732679901276),(1415,76171477315273469722001586),(1416,123616539322239865447612450),(1417,139104932995265),(1418,1080969474154922072),(1419,8929282580403937681553),(1421,9150404799259365212192),(1422,123615100291544634567647238),(1423,76472675203001665288863776),(1424,8855279414832968810608),(1425,1139539913106366621),(1426,14027415695),(1427,132506923434157),(1428,1012658830855501810954313785354),(1429,1139544860908806301),(1430,56826413324833400558870668),(1431,7674714813513627435144),(1432,96218677207186),(1434,20771540470983943131799324541116284994),(1435,563012083009577008),(1436,127008760971415),(1437,2535581007851665260734022372622370),(1439,563000535318700064),(1440,122407096840658888262115334),(1441,9187451394952519974969),(1442,562985691509030944),(1443,562999986703556637),(1444,1139543212648267957),(1445,1121528813869301792),(1446,292766414929133593),(1447,1765467133854670854),(1448,62128581632032),(1450,102816485294234),(1451,901257829432717505183217172523),(1452,1139544862318362829),(1453,8929061901822569136274),(1454,100616925012106),(1455,1121528812594897041),(1457,819754099772031030),(1458,132506990649549),(1459,1139540462862295197),(1460,136904500256972),(1461,127558852821031),(1462,139101174235293),(1464,127005338247303),(1465,1058449279075868826),(1466,623997044361412295409798979800),(1469,1139539913106604205),(1470,1049465722005479566),(1471,100059182276625),(1472,9335119983616638746824),(1473,7084252321032857444366),(1474,563013182588420181),(1475,8929070911221921120426),(1476,8634125667475574325417),(1477,85214298890262),(1478,1080966175619547150),(1479,1139544860908757149),(1480,118760544583763),(1481,842273747780214938),(1482,134706416558269),(1484,1094476974502641678),(1485,1044962122311000233),(1486,1058470170870497418),(1488,100059920646177),(1489,106114214789273),(1490,100059182276637),(1491,626455996452859574207933325343),(1492,106115020071065),(1493,1099011912359174291),(1494,9298212957727470321678),(1495,7121294492848293650486),(1496,1116943287270490137),(1498,4612231013362974818384),(1499,127005338452137),(1500,103366643761299),(1502,409845160357371918),(1503,10470162465),(1504,68725382578206),(1505,1139543212647858320),(1506,98416425255046),(1508,8929066404873044705419),(1509,4612194960923368357905),(1510,1040432681274695830),(1511,788210208669253766),(1514,11745411211),(1515,292766964819165209),(1517,19949416044135956002979846),(1519,139101979648157),(1520,522480785875066930),(1521,819738701105192983),(1523,62128313196576),(1524,12886081569),(1525,9297978751853000908823),(1526,7674710302766569627679),(1527,1089970077414260850),(1528,98967590600734),(1529,1026919682832433320),(1532,96218407854095),(1533,103366643802285),(1534,106115422871725),(1535,842269349062525062),(1536,103366643802282),(1537,6936818043812901617694),(1538,9335169527061367193780),(1539,864790096045736000),(1540,1135039612953886892),(1541,864749957629435968),(1542,102816283992218),(1544,1094503917638443174),(1545,102816753819818),(1546,101716571013289),(1548,1139547061341700269),(1549,1139539913509036205),(1550,842269349196808334),(1552,16912711773),(1553,1116978479696125980),(1554,136349643128921),(1556,139104396075240),(1557,481935193277063238),(1559,100617260753031),(1560,5111711971772808855189187672096916),(1561,9150422813657874776121),(1562,9335151511563211866284),(1563,1058470169796796554),(1564,1058470170803527855),(1568,127008761045127),(1569,96218610016391),(1570,6899893027717365506078),(1571,788210208870621214),(1572,8670811983992216232071),(1573,127005942538415),(1574,101167352111270),(1576,130303873360038),(1577,1062977065072689184),(1578,30239925387279),(1579,14295900304),(1580,138543834071070),(1581,70730683680983610035609766),(1582,1053944579802652841),(1583,76169189527146775724687391),(1584,139101174456504),(1585,623978000606372875939971596319),(1586,1049465722005479594),(1587,481935193277063182),(1588,11745443855),(1590,50033148305437),(1591,106114483200153),(1592,139101174431925),(1594,481935743771074586),(1596,7969822195093433688199),(1597,1117024664621359272),(1598,16912195614),(1599,1121502422503882782),(1600,128104850071694),(1601,842259452384034894),(1602,1135044011470176425),(1603,409857804741091353),(1604,8634098642579275219111),(1605,1103511113872875695),(1606,85772108267608),(1607,106114214731921),(1609,66524816048153),(1613,73146875099735434166681735),(1615,517972787999858726),(1616,128106460790951),(1617,8928908745346887942176),(1619,138548129792081),(1621,16106790942),(1622,11745214503),(1623,11744370703),(1627,96218408624263),(1628,1058444880022667402),(1631,1974501),(1632,74962293209725405503021223),(1633,75264635363083714307678375),(1634,4929100957977402469016370397888576),(1637,9150666051479267508390),(1639,9334921799940508549150),(1641,824254950284607626),(1642,7121271967153038532638),(1647,1135012665455501376),(1648,129205234262191),(1649,103366643802251),(1650,85772310077578),(1653,16711983320),(1654,101167352135833),(1655,100615447625752),(1656,1085496718383669419),(1658,1139543211641364653),(1660,1135043461781430389),(1661,1062978719843836079),(1662,124806650757288),(1665,8412557571359201657000),(1666,1026919682631073959),(1668,544999334170386488),(1669,1012654900665982928595003260938),(1670,106115557187614),(1672,68915671629080378624761991),(1673,18777373889420711876228171802628988962),(1675,42041865998561619709307541753622257816),(1676,1053969871388590215),(1677,100617059385513),(1678,842270998598623371),(1682,1040432681274720431),(1684,9298280542513239957673),(1685,1085481867794939964),(1687,517946396499173398),(1689,1121521114201645228),(1691,810742502202212376),(1693,824254950418882710),(1694,3357663238223441420305),(1695,846779546028318867),(1696,1139547609419391129),(1698,50582836731921),(1699,98967590600782),(1700,96218677321863),(1701,85765866643483),(1703,3948017612972643278879),(1704,1139547611231748280),(1705,1035891143395270746),(1708,8486322025257118032006),(1710,11744403495),(1713,9150404801464227528795),(1714,85768014356507),(1718,292766964819157017),(1719,10994736882480702701612),(1720,1103484724587069579),(1721,94018513068170),(1722,7969714102104837218440),(1725,1121498023584800846),(1727,1067480117562171565),(1728,8965959891371196465297),(1729,94015492808778),(1730,15053106169082238533698),(1731,6863017558368784269427),(1732,846779546430816403),(1733,1324114368224616471),(1735,123617129618052973334986786),(1738,129204361502859),(1739,129207784300683),(1740,2535600816102142060197929076195362),(1742,117570471193471488694116358),(1744,35738154893343),(1745,8412670172893012959369),(1747,11745214507),(1748,11745411087),(1749,1121529912375124149),(1750,132506722050247),(1751,117570471175457090184601610),(1752,562982392370028573),(1754,139104395567261),(1758,1139547611231649980),(1759,130299712045135),(1760,9335137971074227364009),(1761,16616688732437931716369072554770653190),(1762,132506923409553),(1763,1121502422235349149),(1764,950361788171845811),(1765,8965680619808069476383),(1766,101167352111273),(1767,517972787932577842),(1769,58034896359533268515733537),(1772,103916131229862),(1774,132506990354601),(1776,101167352111239),(1778,76169411027718040785748122),(1779,130304678666394),(1780,75264229273503114548084790),(1782,319503),(1785,9298280541963685781676),(1786,9335174016363987919017),(1787,1121523314097250473),(1790,102816082665614),(1792,75263602025642968384438417),(1795,864793943195303969),(1798,9335119933581074186256),(1799,15369650290),(1800,702611574883614734),(1801,9150404794861318774800),(1803,8412544060560386654376),(1805,138548129538064),(1807,9298239962829606625341),(1810,37480131907821365445066780),(1811,8412557569709464420508),(1813,68915671624570731414888598),(1815,8121000024),(1816,544971293066715168),(1817,9150404751430273728542),(1818,50032946708506),(1819,10470252679),(1820,6899861494274374975636),(1821,1103507265045233832),(1825,50029859676174),(1827,133602945179801),(1828,6936818046012461826194),(1829,127008761127081),(1830,8154420235271450837128),(1832,8412557569709195894923),(1833,1080992561818869838),(1834,6973711527561803710492),(1837,1080962878159519856),(1839,27203930336646697224339496),(1840,594245071879327059109264850984),(1841,138554169442397),(1849,12886179873),(1850,105563586011200),(1851,139104396050605),(1852,481935193209561117),(1854,6936818045460759527558),(1855,837755296490463263),(1857,481935193209561105),(1858,1094493469995614355),(1859,1094493469995638931),(1860,106115489833113),(1861,9335169500120178032760),(1862,56220363756308678184484895),(1863,106115489800337),(1864,950360687183601812),(1865,9297996750856133017614),(1866,869297544567718041),(1867,106115422724249),(1869,846779546229506194),(1871,12886147105),(1872,10201079841),(1873,98967590600794),(1874,136349643120718),(1875,1116994972370542650),(1877,1139547609419407541),(1878,1135043455740772441),(1879,1135043455740936224),(1880,1121502421430018193),(1882,1117024659184517152),(1885,465519862336850895076083253388),(1890,1135009369000509454),(1891,1135009369000501275),(1893,106114483200145),(1894,124806851911818),(1895,133050571571281),(1902,102265051127866),(1906,837755296490446875),(1909,43435675492366),(1911,139104395853997),(1912,1035913683047768091),(1913,1058448729051619497),(1914,842273747645841542),(1916,102258943934497),(1918,10469466139),(1922,133603012305043),(1924,131948912058401),(1927,8929174493463661822102),(1929,55616380669045303061651592),(1930,68915413320603656676008073),(1931,139104530112690),(1932,56825306493165181198278796),(1935,12885540897),(1937,864771402066083873),(1938,76471457997153916479946886),(1941,128649035137054),(1943,65288783368158364753363089),(1946,1053892896446726170),(1949,842269348123074694),(1950,15369502753),(1951,8965680619808405020703),(1954,837755300987019325),(1955,8412526041763025109131),(1959,85218325913682),(1961,128108541304966),(1962,752164363649351735),(1966,8633941019889576411200),(1970,6862837346204035309590),(1971,414381199000559647),(1975,27808651523392890642628639),(1978,12885639201),(1980,138546787131425),(1982,72544183117864100659150907),(1984,355814609212612625),(1985,648568929178091550),(1989,601694174053664785226502627466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107c30d8da1034d 0x13fc47980e10d7a 0xf401b8014807b 0xdbc1cd83910d56) (w 0x18c007805b013e 0x134c00f8a370c76 0x338c0aa40378006 0x1ae2698190807b)) (q (w 0x1a1444b8be711ad 0x17e40df8129060e 0x80401788f7011e 0x2ac4739806b006a) (w 0x135c26c84e30c4a 0x3c35b80630c8a 0x27c31d83430032 0x134c01e836b0492))) (q (q (w 0x7c01b80970006 0x7a44ad83c8805f 0xd94091817a807b 0x118c2d88c010462) (w 0xd410088f70bf2 0xf40178a9100d6 0x2ac434c805b09ee 0x134c32180630c4a)) (q (w 0x3c01b86b70006 0x180a017c01f0032 0xbc27f83e31336 0x18c00f809f02da) (w 0xdc35b800303d2 0xe00a8019001e 0x201450085091c4d 0x8f4159834a805f)))) (q (q (q (w 0xc00a802f0bce 0x16c0078ab1003e 0x33f2001c0190c4a 0x3e00a800317f6) (w 0x14fc63e8ad71c35 0x17743c2401f885a 0xde3e58835005f 0xf62a08ad91849)) (q (w 0x9c0e8874b08f5 0xadc00a89e504f2 0x18d44dd8c2106c6 0xe341cb8e730032) (w 0x16e0018cfd001e 0x16c30e8c650029 0x3c13783630a9e 0x52007c00319fa))) (q (q (w 0x3c2a6805b84a2 0x16a007c0030566 0x19d4270868d0602 0xf8c1f4863f0802) (w 0x74421d8ce50952 0xe5c4ce8e3700be 0x179c122854d06ce 0x33f40078c0d0032)) (q (w 0x61c070405b8006 0x15ec27084f900bf 0x2794254827900f6 0x34741b381d119ca) (w 0x153c09a8015047a 0x3c6068e3700b6 0xca2031c00319fa 0x33f40078063072e))))) (q (q (q (q (w 0x1a3455140638006 0x540478dfc80d7 0x6344d08e0717d2 0x131c33a4073981a) (w 0x12a42bd863f09c2 0xe5c0aa8ce504f2 0xc11e8d1d06ce 0x5460680190bce)) (q (w 0x33f4007807300c6 0x3e001805b0a9e 0x12a427080e91469 0x3d1c5b8857b0396) (w 0xd2403581bb04fe 0x2e641e483cd00f6 0xa7c2af834501c2 0xc2a78cfd001e))) (q (q (w 0xcfc2bb869480b7 0x314a031c4f90142 0xf241e7826f0372 0x45c742406b9842) (w 0x157c5708f47179e 0x1ac14c800319fa 0x3c2bb857b041a 0x1ae0018cfd0a9e)) (q (w 0x2c3a039c29904fd 0x1ca04fc4d309e6 0x1f72035c00f00d6 0x27c03587cd027a) (w 0x3c67e805b00c6 0x3e0a02dc0030a9e 0x1d6a031c7cb18fa 0x215a035c7691a9e)))) (q (q (q (w 0x1ac3aa8e83028e 0x10b46538ad680d7 0x1ac73185171c36 0x20d44db802e80d7) (w 0x3e043c3402f80d6 0xbc44488370ec2 0xe841f08c6f00c6 0x33f414f800f00b6)) (q (w 0x1534128402f8006 0xa7c001802f00b7 0x244c0d7882e805f 0xbe017801480d7) (w 0x72a039c18d1611 0x9c046857b1d0e 0x27c4f2834b04f2 0xf3c14f833f002a))) (q (q (w 0x1cc5df83cd04ce 0xc67e802f031a 0x33f401780730346 0xcb401140278006) (w 0x1ed2017c7cb0f9a 0x65449687ab0922 0x1ec2bb861d005e 0x2b8402d834b04f2)) (q (w 0xdbc133826f002a 0x63403986cd079a 0xbe14f800319fa 0x138427181251919) (w 0x279413f83c90af6 0x16c2a7829915c2 0x31c001863919fa 0x9c14f800f0572)))))) (q (q (q (q (q (w 0xbe00a8c21005e 0x1f743e287bf0f31 0xa44007802f0f9a 0x9a40ac402f804e) (w 0xe84765817b04b6 0xae406580c1005e 0xc67e8019004e 0x1382013c29f001e)) (q (w 0xd2409283fb022e 0x19842a783c907de 0x36f42fa85ff0c66 0xe8c4a686b70d6a) (w 0x157c00c829f004e 0x2a82013c00319fa 0x2e32017cdbd04de 0x9e403d85770c3a))) (q (q (w 0x99c13789e51ce6 0x2592050c54f0752 0x1094088817b0312 0x2cc404683e7092e) (w 0x1ec07480f903a2 0x15dc2bd820d09c2 0x198447b83ef04fa 0x1b8c1388c510c66)) (q (w 0x1adc35a85fb0bfe 0x54013855f0142 0xc67e854f001e 0x7c46940a18032) (w 0x1e74453401f9152 0xddc451893d018f 0x213c43287611796 0x3cfc4314105906e)))) (q (q (q (w 0x2b640824111909a 0x41400f8898820b 0x4160318449003f 0x2fc0bc86ed03a1) (w 0x1ed2092c1b300da 0x44423e88cd1616 0x187c233848b029b 0x556610853f08ea)) (q (w 0x1f1c19583871c65 0x5544b287990fba 0x153c0828b71024a 0x39cc5b8812482ab) (w 0x44444c415997d2 0x13cc52d8b8c8223 0x49425480f909c2 0x8342bd85770982))) (q (q (w 0x640ac815518a2 0x49603d80150a9e 0x6464898e8d10ad 0x229c0d7c313126d) (w 0x64441b884f10ca 0x1a547628187136e 0x5ec0bc811b023a 0x18c12d8b3104f6)) (q (w 0x9f42bb807b024a 0x554371827118a2 0x2842a7801902b2 0x33f40078027002a) (w 0x3dd40d7411d8006 0x20dc4278865114e 0x49617e86a70a2e 0x45c0898b311861))))) (q (q (q (q (w 0x1a3c31984e101f2 0xc00c84f91282 0x44e00a8027001e 0x15f42a983db1251) (w 0x49417e8e530d3a 0x15dc2bd861d0226 0x27941d7827900f6 0x4741b7826704de)) (q (w 0x33f42a1854f0142 0x54013800f0006 0x44e2a987d68143 0xc00a805b0141) (w 0x9ec5988eba8143 0x9c413e807b04b6 0x414031826f0dc6 0x6b467e805b0a9e))) (q (q (w 0x3c00180150382 0xda082c0270142 0x4765f38117936e 0x2f4270812589c6) (w 0xda05ec5530952 0x31427084e317ce 0x154c05e817b026a 0x9ec05f809d0c42)) (q (w 0x9c413780a10032 0x12a4628857b0aee 0x9c371827d0982 0x16c2a78b71001e) (w 0xde082800319fa 0x1dd405ec3111509 0x1f0c3ee87c50f8e 0x9c007803702ab)))) (q (q (q (w 0x27405f40378142 0x2df45ea8267039a 0x187c036857718ca 0x153c5b88bad0c3a) (w 0x5661638898813b 0x2d44426891510c5 0x5540ac80690a2e 0x6401b809d0226)) (q (w 0x16c0508027001e 0xde001810519fa 0x218c3c283771ad9 0x1e1a04ec835109a) (w 0x20fa082c78f0922 0x41405e88370922 0x118442740bd86ee 0x219450e8780820b))) (q (q (w 0x27408280bd1062 0x22a452b88d2817b 0x5fc46641139132 0x27405e88591146) (w 0x8cc4f181550226 0x1ec13f827d0aee 0x2840138543006e 0x33f402d854f001e)) (q (w 0x28474f80150006 0x30641084037804e 0x153c2fa86b10c8a 0x2c7a02dc019005e) (w 0x1dd43ed809d89da 0x2f635e8e9f0f8e 0x2f9c2c38e7710dd 0x44e2768687163e))))))) (q (q (q (q (q (q (w 0x21744538a1d1089 0xd442e141138226 0x10b44e4814703b6 0x1ddc3c1877f0f2a) (w 0x1e243c087870efa 0x16c2a681130f1e 0x3a7c08b86bd0a86 0xc67e802f017a)) (q (w 0x3c01380a1006e 0x15a42a740378032 0xea40a5405b8bea 0x3a474f805b0d6e) (w 0x282c2c686350602 0x2452017c019005e 0x1e043c3877f151a 0x11d4593885880b7))) (q (q (w 0x61a050c53f16a2 0xa846b74113951a 0x3b436386eb0df6 0x16ec12b8a8d0312) (w 0xddc5a6813f0286 0x22a442788650226 0x244a089c7f510f2 0x145c050414b951a)) (q (w 0x444050c14b10be 0xb94312805b0226 0x16e2a7802f1d3e 0x14fc089c5d70bd5) (w 0x1f1c0acc10d0297 0x5fe3ee8c7d0f8a 0x16e0178e9f00b6 0x324c3eb8b4b0fb5)))) (q (q (q (w 0x1dd401183770922 0x1f7463e87c50f8e 0x229a0c8ce9f0f9a 0x6be1bb8b4b1b96) (w 0x245403d89790029 0x61a0d7c1af1efa 0x540a3820b1b52 0x24e20d7c1af10ca)) (q (w 0x7061058c4d060e 0x76e5af84f1160d 0x145c43281c10029 0x76c3ad41af835e) (w 0x21740828e8310b2 0x6bc427884d10ae 0x1ec17e41058a9a 0x35fc105827f127a))) (q (q (w 0x153408288df002a 0x19dc5058568820b 0x16c0c88e9f020a 0x5ec13d402f805e) (w 0xf9c27080630246 0x9a413383ff011e 0x1ac45ea8279039e 0x18e415a807b00ae)) (q (w 0x25545e6827f0c6a 0x5400c8d7f0416 0xf9453d405781fe 0x18fc18a8675013e) (w 0x15c07f84a9056a 0x3c0138037005e 0xefa02dc00319fa 0x3fc1808063860e))))) (q (q (q (q (w 0x244c2388888813f 0x18e427083f113ea 0x24ac2fb88f7013e 0x1ec02d81d10982) (w 0x157c13c827d0412 0x153c12085d101fe 0xdc017801500ae 0x3c0018cfd004e)) (q (w 0x284431409f86ee 0x284426410590ca 0x153c082809f109e 0x3c013802f00ae) (w 0x27e001803719fa 0x1f1c3eb828b0ea1 0x22a2091c967020b 0x48c04f88990142))) (q (q (w 0x15c2a785d117d2 0x9c01b802f002a 0x27e0018cfd001e 0x27c6ca8cd304f1) (w 0x15c2a78241056a 0x33f4013802f002a 0x2860078003006e 0x16c0e88d95013d)) (q (w 0x153c00a80a1185e 0x9c01b802f00ae 0x16e0018cfd001e 0x34408f811b04d9) (w 0x24ac59281cb0122 0xc04617830513ca 0x18d431981570d6e 0x16345bd8b230bea)))) (q (q (q (w 0x3fc02b854f00b6 0x9c01b802f002a 0xc00c8cfd001e 0xc147c58278801f) (w 0xc0ff89951d9a 0x27ec2004027801e 0x13844f884fe805f 0xdea017c347005e)) (q (w 0x4d408a81870d0a 0x3441838dc109c6 0x6cc06a8f131aea 0x1ec621802f0072) (w 0xbe358864504fe 0x3e474f81890179 0x18d4330802f01d2 0x1adc55086b10756))) (q (q (w 0x9fc12585c700f6 0x15340f4801904f2 0x310c0f184a9004e 0xbe0078d950006) (w 0x9ea01bc0f91e25 0x368202bc0371ce6 0x69c32286b506de 0x9f202dc6bd05f2)) (q (w 0xeac03d86b70b8e 0x15e02d803700ae 0x1f6c3eb8589031d 0x15c3e187c70fa6) (w 0x310c0f181e90032 0x3544614822703ee 0x15340178229044a 0x3c6ca80270006)))))) (q (q (q (q (q (w 0x1f2c5f387d680af 0x100427084e3030e 0x1aac4b9843b07c6 0x18fc739813519ca) (w 0x246c03d839b104e 0x15c4e88ce10496 0x153401782291852 0xc62181e30952)) (q (w 0x9ea017c00f1b2a 0x15e1da8e7319c2 0x16e1258171104d 0x213a034c91300d1) (w 0x1a674f806900d6 0x2fc6ba806f11ed 0xeb403480390366 0x157c00c805700b6))) (q (q (w 0x310c0f1802703d2 0xbc0078d950006 0x309479f8ea680af 0x1af408e81a71d5a) (w 0xdc74f812512b2 0x3c113822503d2 0x13842718b1480d3 0x27e61083e30802)) (q (w 0x29427084110925 0x3e404f807911ee 0x89c034845d037a 0x15c03d89d104fe) (w 0x9c2a681e90abe 0xc62181e30952 0x15e017800f1b2a 0x387c6708dcb10b1)))) (q (q (q (w 0x1a643788d9076a 0xe404fc1b31ae9 0x138c034805b02c2 0x21bc28b819f0a7a) (w 0x7a402b88d91146 0xc62181e3004e 0x15e017800f1b2a 0x187c31085c70779)) (q (w 0x1384074818480b7 0x150456c84e31d8e 0x28647b8d7480d3 0x4560c68e9f0072) (w 0x24dc07c865d0d79 0x213c43284e109a2 0x150403484e31152 0xc2af8019022a))) (q (q (w 0x100406c84a9001e 0xc2af807107ca 0x94a034c00f1886 0x1a42cf40d989e2) (w 0x3e40628e9f04c2 0x78c25480cf09c2 0x310c1f28401005e 0x3714038805b08ea)) (q (w 0xc2a680570abe 0x1a60078d95004e 0x138c2798e9f0a81 0x1c402d847500d2) (w 0x15342af80571b8a 0x3c6ca8003004e 0x316408a8e7280af 0x157c6e2805b08ea))))) (q (q (q (q (w 0x1a66ca8c4303c6 0x3a7c27180391ae9 0x316429d818d1ce6 0x15c63e80691956) (w 0x9c62181e3005e 0xc2a6800f1b2a 0x1f1c21f83c2804f 0x3645178b80805f)) (q (w 0xbc02bc65b1542 0x32ac3eb828b18b2 0x157c00c87c70ea2 0xbe5f48003001e) (w 0xc2af801900ad 0x384c1df4057801e 0x1c61e0828b00d3 0x1c603884411b41))) (q (q (w 0x218c3ae882514bd 0x1ad41b7807110ca 0x34f442440c58d32 0x33e43288630eba) (w 0x21640cb828b0785 0x1fc44b6883481b3 0x21403e88771116 0x4567b289130026)) (q (w 0x228c453828b1391 0x3641b98115106e 0x384c68440d9819e 0x3643b787670ed6) (w 0x1aac1b380cf00e2 0x18d4322854d0b8e 0x24341cd885880e3 0x228c0428d451226)))) (q (q (q (w 0xdbc0348add1126 0x35141cd8e7480d3 0x1a4431875d019e 0x15c06280710d6e) (w 0xc00782190032 0x1a6013802f17d2 0x1c643a8ad910c9 0x1024062ca1716e5)) (q (w 0x214145891310be 0x2b6444c88d90ee2 0x31206cc02717d2 0x2d144278add06de) (w 0x228c3b080850516 0x1c406c88891152 0x9c0178be900d2 0x15c7528540805f))) (q (q (w 0xa2c5a28d3d1132 0x1e1c10a88a680d3 0x8543a640c5913e 0x14c206cc76f0ece) (w 0x36403487db063e 0x2fa4001854d018a 0x31606787c680d3 0x2fa403488ef0a81)) (q (w 0xdb442c406993ea 0x1a442e8c3310aa 0x52477981a1018a 0x153400789f5005e) (w 0xbe0138be90006 0x346c62685c71bb9 0x24dc427406983fe 0x2bdc762831315b2)))))))) (q (q (q (q (q (q (q (w 0x138c27089090582 0x2fa400c85410a7e 0x279c014824b019f 0x172c048807b018a) (w 0x9e45ea827f0496 0x3a417a40c597d2 0x366148863909c2 0x98431f84dd019d)) (q (w 0x1ec20c82c101b2 0x17413e84951662 0x19d42e385c50bde 0x30a430e892700e2) (w 0x3140fb82290402 0x16c62b8be90abe 0x1534007802f00d2 0x6a013c0270006))) (q (q (w 0xc2d58057086e 0x9a00dc00f03d2 0x1a402d801b08ea 0xc2a6800f005e) (w 0x150401e8eac8037 0x2f8c56c8bea804f 0x6e00d8014805f 0x7a42af8a2307ed)) (q (w 0xc00d854f040e 0x2644766403d801e 0x153c0078207007a 0x212201ec0030036) (w 0x20c44328781143a 0x1a5202bce9f0f8e 0x1762d28df709ae 0x61417883531d4d)))) (q (q (q (w 0xc4407785411b42 0x1e0c241878e80d3 0x1dfc3c487870eee 0x31423e8068818b) (w 0x2f605e815480d3 0x1a44518a1d10b1 0x38c4204069818a 0x15c03488450efa)) (q (w 0x45c05e8e9f0432 0x3a7c00a8c5d00ba 0x6c2a7800f0032 0x244a02bc03d0006) (w 0x222442680699b52 0x1c7c71240bd8f96 0x368425a84e906ee 0x229c29f831317ce))) (q (q (w 0x20dc45088a308ce 0xde442b40c59226 0x9ec0ae80c5109e 0x23fa062c0bd1b52) (w 0xdc428a851309d2 0x38cc29f8be706e6 0x32ac3eb87c50fb6 0x1f243de87cf0f9a)) (q (w 0x2f605e8219018a 0x1f1c43280691091 0xdc0e64069817a 0x2dc401c8bd5176e) (w 0x1a45f48e73017b 0x5462e820300ba 0x153c007854300ae 0x15e01e80030036))))) (q (q (q (q (w 0x2fa473980bd1d3d 0x2f9c48640698406 0x1a1444b40bd962a 0x191427180bd0356) (w 0xdc2ba863f09c2 0x36040e682310952 0x15c01e8b710072 0x2f545db8d7300d2)) (q (w 0x6c2a7800f0406 0x6fc26440bd8006 0x18e40b58368818b 0x31e4270812f02c6) (w 0xd4062845109c6 0x2f4048825b07fe 0x2f545db827f1ae6 0x153c034820300ae))) (q (q (w 0xd6001800f0036 0x3846118e431849 0x2f45958026817b 0x279c270863308a2) (w 0x9fc03d809107fe 0x15c00c89f517aa 0x6c2a780690406 0x2f601a8003001e)) (q (w 0x62441880ef0f01 0x2a1c1b782c91b42 0xda2062c6bd13fa 0x33e6d0836f142e) (w 0x31407080e39706 0x2dc46c0827f00f6 0x153c034820300ae 0x1af4001800f0036)))) (q (q (q (w 0x114201ac03d006a 0x1a401a80bd09c6 0xc00d854f001e 0x1f3452b8022806b) (w 0x39cc07140238f96 0x744048809f0046 0x8cc03d84d71236 0x9fc5ea85831a32)) (q (w 0x8b41158347182a 0xf42a18035060e 0x153c007820300ae 0x379201ac0030036) (w 0x16944bd80e1142e 0x9fc03d83411d3e 0x18d402b820300ba 0x153c6fb84d71462))) (q (q (w 0xc01a800f0036 0x21bc2488944807b 0xdbc1df886510da 0xc1c1a7803d13fa) (w 0x15c02e83411d3e 0x80c01a85a51a32 0xc00d854f001e 0xf628b8898806b)) (q (w 0x2b1a01ac0350029 0x25f400a40578c6a 0x6c2a7803500d3 0x6e00780030abe) (w 0xd64fc839100ad 0x3c2af80690a9d 0xe9452c40578006 0xf3a034c6271382)))))) (q (q (q (q (q (w 0x6c007818d1412 0x27e02b80030b8e 0x165c23a822d0c41 0x2a6a05eceaf004e) (w 0x1b6405e818d013e 0x3ab204fc00f0036 0x9c29e84751a56 0xdbc04f81a31842)) (q (w 0x27e007801b0db2 0x8b430e85c70bd1 0x15c04f83c9044a 0x27e00d8003001e) (w 0x1984116848f0ded 0x189c4ea8c2900d2 0xc2af8019013e 0x1a602b801b001e))) (q (q (w 0x138404fc4e30a81 0x32046b980910052 0x30a45e1892b0c66 0x2efc00c85ed13aa) (w 0x16c23a8a65191e 0x15c2a6829f002a 0x6c00780690006 0x23dc06c82c08053)) (q (w 0x9dc0fb89270bde 0xef413c8d4912e6 0x27441258b2504b6 0x16c5df80290766) (w 0x54647833b14ca 0x157c02b854d00d2 0x6c14f800f0006 0x27d45df853e8053)))) (q (q (q (w 0x29940148c8f1842 0x15e001800f0036 0x7a42a78c8918b5 0x15cc778835e80d3) (w 0x27ec0fb853f1dba 0x23dc27083ef07e2 0x1ac423286330cc2 0x171c2e58d7300ea)) (q (w 0x150c00c8233049a 0x29945df81e90abe 0xdbc64789f5092e 0x1a42a680290792) (w 0x5419d805718c2 0x1d600d8003001e 0x18fc21284dd0825 0x1aac1f780e511ee))) (q (q (w 0xae44958f170be6 0x89c100825b0122 0x1d413c827d0452 0xf2402b8c6100d2) (w 0x323c19d8a65092e 0x3c001855f002a 0x15e014801b053e 0x28d407380e901a1)) (q (w 0x171c35886350cc2 0x12a413d807b04fa 0x55c6ca8c4303c6 0xe940c681bb01c2) (w 0x15c00c83c9079e 0x3c00d8003089a 0x1adc1d28b9880eb 0x305413f85c700f6))))) (q (q (q (q (w 0x642268075044a 0x6c0018057001e 0x27f402f4075802a 0x345c09a807b1a32) (w 0x2edc1b483c904fe 0x18d432d84991912 0x644fc8391006a 0x6c14f800f03d2)) (q (w 0x1d42a780570052 0x1a400a40358006 0xc03a803500bf 0x17c0074035801e) (w 0x17400a405f8006 0x3c00d854f067a 0x308475a405d8006 0x6dc4fa802680d3))) (q (q (w 0x7d4034838f079a 0x6c02b802900ba 0x1f6a02ec05f006a 0x6b47588ac909da) (w 0x3843ba8c5918fa 0xa43e58cab0fae 0x3c01a801b00ae 0x1a66e5877e80bf)) (q (w 0x6641e681f506de 0x17c00d8057031a 0x2f61b7838880eb 0x138c51883c90c8a) (w 0x1d475a833d1516 0x6c02b80290a2e 0x256413f4075801e 0x62400a84e300f6)))) (q (q (q (w 0xa7c5f181e917ce 0x31619e87870332 0x1e1c06280b9114d 0x222441b889f1146) (w 0x251437e40c5853e 0x2e446f8a7f0f76 0x232c0778199143a 0x1d442388d90f2e)) (q (w 0x15c01483b7018a 0x3c01a801b053e 0x17c001805d0a9a 0x5f40198a708007) (w 0x7cc00c839313fa 0x6cc00180db002a 0xb7426e863e801f 0xc1548d2512aa))) (q (q (w 0x1814485401b802a 0xa600180190cb2 0xbc40c48145041d 0xd60778a1d030a) (w 0x15e46f8e8b0d69 0x17632f866311bd 0x29fc3b881b70f75 0xf2c76380ef0eaa)) (q (w 0x13e433487090f2e 0x22a4423889909a6 0xa46d583370fba 0xc5c01a405f8006) (w 0x1f7415f86250332 0x286a03ac8871152 0x30846a287710372 0x226403a87971752))))))) (q (q (q (q (q (q (w 0x15c4f487dd108e 0xc0f5801900be 0x30846a2877080af 0x208a02fcba90372) (w 0xf2c02f87971d5a 0x1743ee88471132 0x197c16e866305c2 0x15e00180570c8a)) (q (w 0xc16e82e10791 0x1e540cc8eae80bf 0x6dc64387b880eb 0xe7451a40b9879a) (w 0x3bc03a80b90716 0x229c42287950332 0x54a03ac6990fb6 0x308205cc39d1842))) (q (q (w 0x2a2c05c865107c2 0x2e634c819909da 0x1dcc31f849b168d 0xf341e481b705a2) (w 0xdbc1c58068818b 0x1d405c8787018a 0xb22034c6990176 0x1a634c80690646)) (q (w 0xf2c0c684e31781 0xcdc6d584d30cd2 0xc02b805f00d2 0x30840db8f6480eb) (w 0x2a2c29e8be3109e 0x1c241e5818d00ea 0xcdc27184d30cd2 0x1a6400180691b56)))) (q (q (q (w 0x213a034c05f00ae 0x1d614882ad1b62 0x2bcc3aa87390ec1 0x3a6a05cc7ab1112) (w 0x18fc25480b90716 0xcd43e687ab00ea 0x3a6a03ac0031752 0xab41c580b99756)) (q (w 0x11a4445871c8177 0x142c53384af016a 0x28d413d81831c6a 0x316545853f0816) (w 0x30843128075027a 0xc5d480bb0d32 0xc8c02f806900ae 0xb7c74840578006))) (q (q (w 0x196435a863f05b2 0x4ba02fc0030032 0x4ca034c4d309ba 0x4c203ac12909b2) (w 0xb5431f84d309ba 0x1d6001807505c6 0x12a474882df1d35 0x4b427b803e8177)) (q (w 0x297474d8d73000a 0xb8c16b81eb139a 0xb6405c40d185c2 0x2ea05cc2ad05ba) (w 0x2ee00180b9055a 0x1d405d80d10c7d 0x2e600182ad0172 0x279c05dc9a908f5))))) (q (q (q (q (w 0xb8c29e84e3025a 0x54739800303d6 0x15c0df80751842 0xc0f580ba81a3) (w 0x860108cb68177 0x27d44b28601003d 0x841ab89a91482 0x7bc0f5807501a2)) (q (w 0x2e400a8e730006 0x2ea00fc057037e 0x134c26e812b0042 0xb7416882db0c7e) (w 0x39cc0018c21003e 0x7e02b81bf002a 0x6fc00f866300bd 0x215a00fc0570006))) (q (q (w 0x119c7b3884d14ae 0x352c1af40218a7e 0x2d644b280211dba 0xfbc0f38233049a) (w 0x281c01d803304fa 0x134c26e84a900d2 0xb6416f85430936 0x3c5c31f836f072a)) (q (w 0x6432c86b503f6 0x15c739800303e6 0x119a010c01f002a 0x8c29f8c5f029a) (w 0x9f460482330492 0x79c5ea808d0aee 0x39cc0f7854f16e2 0x31462f405f9842)))) (q (q (q (w 0x264c29f857908ce 0x29041a5824b0b8e 0x39cc00181eb0c4a 0x84610801500ae) (w 0xc254882c8173 0xc05c805e8177 0x8400f801500ae 0x3d1454b405f8176)) (q (w 0x8c6ca8c5f1eba 0xcc11981e7042e 0x281c034827d04fe 0xb4426984dd0146) (w 0x18ec14882ad05aa 0xc0f5805f0c7a 0x7c00a80571ce6 0x8e05d80211842))) (q (q (w 0x36547ae8c631e55 0x28c034803303ce 0xab416a82d10936 0x150c31e863b0522) (w 0x15c73980030046 0x84610801f002a 0xce44ab40218176 0x1f12010c0030042)) (q (w 0x229a011c7dd02b2 0x8c62f8c63018a 0x15ec13f405f9eba 0x3e42a784e1140e) (w 0x17c74d84a9012e 0xb7416b801f0c4a 0x14f427182e105c6 0x198c00a865f1842)))))) (q (q (q (q (q (w 0x15c73980030042 0xcc10b827e80bf 0xd2c6b9812f140e 0x138c02f84a31b2a) (w 0xb8c3318c210a7a 0x7c010865f05ba 0x39cc00181eb002a 0x13b43c0401f80ae)) (q (w 0x3ab46118a431ac6 0x39cc54986bd0a7a 0x86610801f00ae 0x2a4c6d088250a15) (w 0x39d202fc36f0d7a 0xdbc24d805f1b42 0x198c32c86b50c7e 0x6435e80210d32))) (q (q (w 0x38402b8e730006 0x18c3494021803e 0x15c739863f09a6 0x17e01080030cbe) (w 0x17c16881650d25 0xc32f80571ce6 0x17e01080291842 0x26043d1838710bd)) (q (w 0x18c1568e9a80c7 0x2ec014805f06de 0x8600180210cbe 0x21943c08c870f49) (w 0x7c07080211062 0x198c5c7401f80ae 0x2f8c18882ec8043 0xa641b88650f0e)))) (q (q (q (w 0xa41bb8957018d 0x20dc43288a9109e 0x211c79f882e8053 0x145c7b7405f923a) (w 0x1a643a884900e2 0x17c46f8f3f10b9 0x17743cb405f80d2 0x138c54588471d8e)) (q (w 0xa402f89570d26 0x6400f802100ae 0xb4415682d70522 0x37b403540298006) (w 0x27245a2885c80bf 0x35cc503875a80d7 0x9e45ea827f122a 0x11fc271805f1bda))) (q (q (w 0xb4416a8ad91516 0x1a401481f7002a 0xc00f8021055a 0x3b1202fc0570032) (w 0xab4014805f1bda 0x64001801f0042 0x17e06388368053 0x17c4ab8d6d0f0d)) (q (w 0x2194454884f06ee 0x8402b8029106e 0xab416b8019003e 0x2222014c00305a2) (w 0x7c01080570222 0x1a600182ad0032 0x1a2029c05302ed 0xabc029818d0052))))) (q (q (q (q (w 0xc15682d505a6 0x8a014c019003e 0xa40bf402398fa 0xb4c1578053031a) (w 0x8402b82ad05aa 0xa600c8003003e 0x4d400a824b1e69 0x8c1c9836906ce)) (q (w 0x8e3e687c718fa 0x11a4533816717c5 0x38d42dc4069830e 0x22244458835112e) (w 0x14f429f840b030a 0x1a428688a880e3 0x61429f807108d2 0x294c46c4069830e))) (q (q (w 0x11d4299847d0f2e 0x3c5f180270a2e 0x6140748a5f1c36 0x25bc0f3806915ee) (w 0xe4c1b4813502a2 0x7cc02b80290046 0xc00f80210c4a 0xf444440278032)) (q (w 0x9c66f8864807b 0x7cc3128069007a 0x79c09a80570046 0x5444b780190042) (w 0xa4001839306d2 0x11a401e4027803e 0xbc28781870a16 0x1a4c19c818517c6)))) (q (q (q (w 0x197c384849b09a6 0xe4c1b48135004e 0x6401080290046 0x9e0018057003e) (w 0xdbc02e80bb00a5 0x8cc4ae835f1502 0x9f46d780db0366 0x21c3cb8e1b002a)) (q (w 0x28740c28a5f00f6 0x22fc763885f1d8a 0x14544238887101e 0xa401185170a26) (w 0x8401e8057004e 0xbe00c8003003e 0xc1c32f89570f0d 0xddc49b805f1ada))) (q (q (w 0x20dc43288a9109e 0x6401080290046 0x9c0018057003e 0xa042a6805a80bb) (w 0x142c4af8b5110ae 0x18fc24d8f6708a6 0x16e29f84750c7a 0x1a0c1318a991041)) (q (w 0x2d44350806b09ca 0x217c0cb885d0bca 0x21243f3882f1096 0x11a4038405f909a) (w 0x17c0a38913149e 0xafc31286450cbe 0x17e29e853f0816 0xbc02f805b0029))))))))) (q (q (q (q (q (q (q (q (w 0x84014802300ba 0xc02b801f0032 0x368c03a4021804e 0x5f433282dd00de) (w 0xa40f986690c7e 0x3a7c06d8be9031a 0xc00f80570042 0xb6402940238032)) (q (w 0x13742548e91001e 0x2fa474f80db0046 0x15c00f8021031a 0x79a007c0030032) (w 0x12a400a8c2f1b2a 0xc0416e863d0a9e 0x3c00182a909ba 0x8674f82c8803f))) (q (q (w 0x3aba00dc01b001d 0xb6435a801b003e 0x137412e830105ba 0x3a7c154801909a6) (w 0x3c14f80031c8e 0x7e74f8eae8037 0x28d40328b8b02f5 0x3a47668021003e)) (q (w 0x198c78283011c92 0x2b1432182dd05c6 0x3a7c00d86690c7e 0x3c14f82a91c8e) (w 0x2efa001c0190006 0x1752007c1ad1752 0x255200dc5cd0dc6 0x150c2a886310522)))) (q (q (q (w 0x241c2e4401f8c4a 0x31c2010c32501ee 0x11e46c24023866e 0x1b0a013c53d0a82) (w 0x8743538b3f04c6 0x3612014c3c1077e 0x96436b402f881e 0x15e1ae835b0096)) (q (w 0x16e3ba83210fb5 0x57a02ec30719da 0xcc11b405f8816 0x27244684069811e) (w 0x4aa035c86d107e 0x3b92038c13105b6 0x14405440759a96 0x220c01a879280a3))) (q (q (w 0x219201ac843114a 0x21c204bc7870622 0x320400a40a39ada 0x233205cc18900f6) (w 0x1d8205dc8a31576 0x15b2062c7691576 0xb74415401d803a 0x27943988942818f)) (q (w 0x36669d8e2a81a3 0x386221844b0b79 0x38e49e845b1495 0x39642b854510a9) (w 0x39e07c80fd0fd9 0x295c02583f50e01 0x384202849f093a 0x257c2a28c7508e6))))) (q (q (q (q (w 0x258a025c42d18ce 0x1464d411192a2 0x14fc306810c822b 0x13945644117968a) (w 0x8b4665411b8a3a 0x3ec08a411d8afe 0x12e421e8d8e81f7 0x11f4564811b1b0a)) (q (w 0x47e3408593061a 0x1ffa091c23306c1 0x4960e281c914ae 0x1502094c7350799) (w 0x2292095c60d1b32 0x2d346e1413d9cf2 0x144c23c8030829b 0x179425f853d0a82))) (q (q (w 0x61405a850e82a7 0x6cc09040b58282 0x441a980b68243 0x43c1788045059e) (w 0xc5c49889bf030a 0x46276888301de 0x1db444a81190fb1 0xd7a05bc829131a)) (q (w 0xdf4414827d0466 0x23743db87d90272 0x6343ec83c510b6 0xd7a087c85b0f6e) (w 0x297c3b6413986ee 0xf3408781b70fb2 0xdbc44a8699069e 0x43e09c887106be)))) (q (q (q (w 0x187a09cc9c114b1 0x22920aaca45103a 0x17b446788951576 0xd7c1b781550bae) (w 0x2e220abc10f11ba 0x103c6df415983d2 0x5865a8889482bf 0x1b2435b815f0061)) (q (w 0x12d400980870a22 0xdbc71a89130a7e 0x229423e8be70166 0x22540c2836106be) (w 0x43c0ab88dd11aa 0x22dc441880710b6 0x175c5b388dc821f 0x2aec3db85110a2e))) (q (q (w 0x2254452813d18ea 0x8cc087824b119e 0x5a40c3410f9052 0x1b74438410f821e) (w 0x6640cf81950f26 0x29840ba413d831a 0x3c4c503809509c6 0x4f4087813501d2)) (q (w 0x23439480d50366 0x1ec0c48829011e 0x25609e882904fa 0x22920abc13d1451) (w 0x43c0afc85b028e 0x32143394163827a 0xe6c1c98acf0406 0x236c0b1824b06d2)))))) (q (q (q (q (q (w 0xbcc17a83130522 0x9fc0fb81351172 0x21c404a81571052 0x4f408781b30da2) (w 0x2fbc5c9815e82c7 0x55c0b18843132a 0x4f408781351052 0x58e2eb89a682af)) (q (w 0x319c55d847508fa 0x244c42d824b119e 0x55c0c18895114a 0x43c41480950466) (w 0x11f41474095827a 0x233c5f78c670432 0x216c37a8ce11356 0x225445289131682))) (q (q (w 0x20a4441880701e6 0x4f40878183026a 0x210c69d86f082af 0xf0c1b7825f02ae) (w 0x4f441480e9077e 0xc1c0d986d110e2 0x1bc20abc76d012a 0x26ac0af4167865e)) (q (w 0x894516416b826a 0x2540ab816b17de 0x1db409e810f1052 0x1edc09d88a4812b) (w 0x4f4087809502af 0x9fc0fb8212812b 0x62403d80450102 0x3512022c8291106)))) (q (q (q (w 0x22544528eeb0a0a 0x4f408780450306 0x172407480b6808b 0x59c4cc80d91bc2) (w 0x22e41a780451086 0x57c04a813d1052 0x14fa022c13d021e 0x25a2040c13d1d9e)) (q (w 0x312c7558a0f0fc2 0xc1c190884311b6 0x7ac41483c30f82 0x138c75588da812b) (w 0x236a05bc53d1946 0x18204eca0f013a 0x138c46d88d5006a 0x14f46518161016e))) (q (q (w 0x2541dc809d0a22 0xafc0228793027a 0x4446d403586de 0x21c414f80231086) (w 0x1143c9813d006a 0xd628b88a48023 0x58c40f40818102 0x102c44a847716a2)) (q (w 0x14fc29e8ca308ea 0x220c00888dd006a 0x46022813d116e 0x102c273844b0ca9) (w 0x14f465186a50d4e 0xd43c988830a7e 0x11446e8035827a 0x216a04ac011057e))))) (q (q (q (q (w 0xe541d3809d8fbe 0xf24649887082c3 0x58e50780c711b6 0x236c42180230145) (w 0x58c2888ca3016e 0x43c008809502c2 0x460228793027a 0x894011cda91261)) (q (w 0x20a414f83c91086 0x13b42888b1e812b 0x28e3c98ca30642 0x3bc498831114e9) (w 0x28c46d81a11086 0x4f4414809510e2 0x445f780450f26 0x6845eb8842816f))) (q (q (w 0x1143c9813d1052 0x236a0b0c01117de 0x11409e81610146 0x272051c0b706de) (w 0x28c4388391074a 0x27609e810f016e 0xd4149830b05e1 0x3bc04e88dd10b6)) (q (w 0x55a051c0450f26 0x43c1b780a3071e 0x25414f8843027a 0x445f780450f26) (w 0x3bc18882f0812b 0xda457482911086 0x2d3401a40a39052 0x310c051885b06ee)))) (q (q (q (w 0x43c09a88290102 0x2fbc0228793027a 0x21c404e88dd0022 0x204c46d4011812a) (w 0x21c4008836f02c2 0x4f40228793012a 0x1edc567885a8023 0x20a445c813b028e)) (q (w 0x7a409e810f114a 0x2fec0af40358022 0x43c01a88290022 0xb444aa4011827a) (w 0x4600887d8806b 0xefa022c641097d 0x1d5c5808a210596 0x2560da8ba28103))) (q (q (w 0x102c27282cf11fd 0xefc343868304be 0x28e09c8626813b 0xefa05bc20d1891) (w 0x92c4a7410f8cf6 0x253c12680828273 0x8b4662413d8416 0xa7c62582791882)) (q (w 0x82c608854d0416 0x141c2394157827a 0x25fc1f8886506c2 0x2ad411688630a86) (w 0x8cc120807b100a 0x312c13c827f05a2 0x4f414881570022 0x82c43481391092))))))) (q (q (q (q (q (q (w 0x11ca09cc29f102e 0x4e443688631816 0xa7c40b880107e2 0x9fc09c854b00f6) (w 0xc14f88170416 0x4f63238a208273 0x55e1bb8b43126d 0x27ac0afc5030c5d)) (q (w 0x586323829b137a 0x58e3878d5d06b5 0x59e289851512b9 0x2ed20b5c18d16d9) (w 0x14e429a84e50972 0x5c63238a3b0d06 0x3ac47658dc71a6d 0x5f62b28e3a82f7))) (q (q (w 0x5fe3e68d651e69 0x2832001c0030021 0x251c615418f96d2 0x2f6c37483f50e0a) (w 0x64621685c30472 0x21d4436813d10dd 0x6866fe8e2a832f 0x5ec0cc8c7f19a9)) (q (w 0x68c0d680731d62 0x247c3e2417b831a 0x15a0d3c7c70fba 0x15e10e829b0612) (w 0x13b441189e10a79 0x6ee48787da835f 0x19c20dfc6250579 0x18942a541c18c4a)))) (q (q (q (w 0x73e31284aa838b 0x276a0e8c6250aa1 0x18945ba41db8c4a 0x7d631289c483c7) (w 0x2f220fdc62516b5 0x18945ca42018c4a 0x836312866e840f 0x33e2107c6250ce5)) (q (w 0x189460242118c4a 0x8563128d288427 0x3c3a10ec625170d 0x6400842278c4a) (w 0x13e312804e8033 0xaea0d2c6250349 0x189458b422b8c4a 0x8d63128af48463))) (q (q (w 0x29b211bc6250979 0x25ac00842398c4a 0x91631285e08023 0x3ea08ac6250229) (w 0x9641e040fb8c4a 0xba4361837306b2 0x36b2127c30f0612 0x94627084011ea6)) (q (w 0x7bc12a865906d1 0x1ad42fc866c84a7 0x20d212cc1f30d6e 0x15142df425d9576) (w 0x9b6447889104c7 0x2aec138cd530b7d 0x97612e883e84ef 0x56e05f815b02f1))))) (q (q (q (q (w 0x25a20bcc589193d 0x121c689428783d6 0x14f41b88513051b 0xa4e1e183bf0a82) (w 0x20da14cc3370791 0x2e9429e42a18a32 0xa863d084e30542 0xf2c18389df0d09)) (q (w 0xf0a154c4e3074a 0x19ec01883731622 0x43e324864b021e 0x1f0a156cba50f41) (w 0x2dfc3ac42af8332 0x268474a8e268567 0xf3c41842b5991e 0x3a3a15bc18d1742))) (q (q (w 0x2e84418833b175e 0xace15982ad056e 0x2ea45848ba316c5 0x1df2156c2ad031a) (w 0xaa157c2b3055e 0x7041f78481157e 0x25342fd81f103de 0xe64109402b831a)) (q (w 0xea4739421383de 0x2fc02942b38746 0x133c62b8e7300da 0x39ca05fc18d0d72) (w 0x291401580bf0a4e 0x17ec00182131dde 0xae0c682b3129a 0x2fe1788d8b05dd)))) (q (q (q (w 0x282007c00f17d1 0x2fa479e818b0076 0x84e2948e9f031a 0x108419a833b0019) (w 0x6345b682128567 0x1f440ca87ae8427 0xfbc01d8b2e856f 0x35c15942b9891e)) (q (w 0x2403c82b901f2 0xace2fc8b6481af 0xacc15b80d70345 0x2c4c015818d177e) (w 0x4ca06bc2131ce6 0x2a109c9b90066 0x3c52005c3350676 0x2c1e38133073e))) (q (q (w 0x131426682130e2a 0xae401d80508267 0x68c099848f07de 0x2efc15982b701ae) (w 0x39cc589802b031a 0x2e00583ce80a3 0x1172099c1950e7d 0xcc15c8e4d004a)) (q (w 0x68c00580790266 0x2c4c159802b00a2 0x6347398bbf056e 0xae0b5800b81ae) (w 0x3c8c01284f71471 0x2fb4054816f00ca 0xec00580d7031a 0x2fa42478be91d3e)))))) (q (q (q (q (q (w 0x2c293852907de 0x2a0c00540258056 0x311c404809280a3 0x2ac054816f00ca) (w 0x3a7c247803b00a2 0xfbc06b818d17d2 0x2c2938529004a 0xe944b040258056)) (q (w 0x2e00580251e7a 0x960d1816b1d3d 0x333a015c18d174d 0xac1e6894d1746) (w 0x2efc012818d1ce6 0x14641d8b688057 0x6dc3ac847f1069 0x14442a082a10552))) (q (q (w 0x211c02888450a7a 0xabc27188371516 0x103408785488127 0x1a1c342822104be) (w 0x1df435e8b1b1926 0x2114049883111ee 0x15040288a8b0a2a 0x20e427188370a7a)) (q (w 0x20ec15788330fc6 0x2a2a028c2a102ba 0x972049c837055e 0x8d42eb85f30466) (w 0x211c294839b0d6e 0xa8427188370126 0x21c41a409380a2 0x22a054c2af1226)))) (q (q (q (w 0x1b2435d8153059a 0x144c07680eb0152 0x14f42a0891311e2 0xabc41987e31072) (w 0x24c41787c309c6 0x24e41b84f90efa 0x211c15781f51309 0x14f428888371516)) (q (w 0x14415784e30126 0x29c03281ca80a3 0x250a049c27f0e16 0xa6c0b140a99902) (w 0x2edc12581c481af 0xcc098410f9c96 0x1e41f189248263 0x9fc460804108ba))) (q (q (w 0x146c4de404196e2 0x1e643a88650f4a 0x4ce0318a0510e9 0x7cc0088dc91c1d) (w 0x58e146853e8023 0x351c4a8851116a1 0x22d40f881ed03e6 0x45a0b5cf3d197e)) (q (w 0x5ac40885171e7a 0x7b40f88853180e 0x227465f88b503e6 0xa24040802e82df) (w 0x2cdc5f38b510a6e 0x301c43d87fb0aaa 0x22d40f881f303da 0x5ac408888d197e))))) (q (q (q (q (w 0x158c2af8cfb1162 0x5bc0f881f303da 0x14b2017c0151e7a 0xbc4a88961074a) (w 0x1f42040c3eb07da 0x2d44446416b8332 0xbc36582b682df 0x204408851702de)) (q (w 0x6de0f981f103da 0x6dc3b2819d0fa1 0x204408851702de 0x22740f981f103da) (w 0xbc19f899682df 0x5be0b788b4836f 0x1e2c45a816b17cd 0x351c67584e3036e))) (q (q (w 0x5ae0f881ed03e6 0x1fec2aa811f1475 0x7c4408883b10f6 0x84445e81ed03e6) (w 0x5bc008808102d6 0x22d4446802f053e 0x19fc59d8a6e823f 0x20ec43d87fb061a)) (q (w 0x7cc0f888110236 0x2041088aa903da 0xbc14f816f0022 0x13a445a888d08fa) (w 0x46e0b588bd023e 0x34243878b6b1159 0x5ac45e82110236 0x22d40b788530022)))) (q (q (q (w 0xa7c41d85610abe 0x4665f8081005e 0x52017c5870c2d 0x18c4244081979e) (w 0x386c29f40638266 0x308403a850a8237 0x1f340cc8786823f 0x5ae0a389ea8267)) (q (w 0x620b7c0110b1d 0x31bc5f94019839e 0x441f741b78022 0x7c600888f683db) (w 0x320f9c0111205 0x44003400d8022 0x78e00881e2800f 0x1b520fac01116d1))) (q (q (w 0x4447442118022 0x62e008818a8427 0x2fca146c0111009 0x4468142a18022) (w 0xace0088cc08553 0x38aa15bc0111a21 0x4450042b98022 0xaf60088e168577)) (q (w 0x3942160c0111e8d 0x444fb42c78022 0xb2e00886e68593 0x1082166c011159d) (w 0x441c142db8022 0xb9e0088d0485bf 0x34206cc01101b1 0x4409440d18022)))))))) (q (q (q (q (q (w 0x68600881a08253 0x63a051c0110145 0x4415a418f8022 0x28600880a0856b) (w 0x300a008c0110151 0x1f1468686fd0532 0xc9c15b84fa8153 0x31a4239429983de)) (q (w 0xf541e985c30466 0xade43b801507b2 0x25604a8ba9036d 0x16845db8cf11735) (w 0x21e40a38a66836f 0x21fc051888707aa 0x338442542ed856e 0xbb615b887f05da))) (q (q (w 0xe4c17ccbb715dd 0x212a182c5d10496 0x21fc001830502d6 0x21e4176836f056e) (w 0x146409d850a82d7 0xf5c0b587a710f2 0xdbc051416b9032 0xf644ec40a39c62)) (q (w 0x5ac3e442b787ae 0xade15b800282d7 0x212c12583bd0c41 0xade0b582e5056e) (w 0x21da0cdc19b0785 0x11d41ea83d308da 0x11ca15bc819056e 0xf541e98573195e)))) (q (q (q (w 0x268c2de42ed87b2 0xf641ea83d30ada 0x5ac43e82b710fe 0xf4c472887682d7) (w 0x5ae0b5888107aa 0x206443e82ed10ed 0xf641488630856f 0x1bfa176c00307ae)) (q (w 0x2554617810117aa 0x5ac419820b05da 0x61a080c2b71032 0x342a0b5c087028a) (w 0x2ca2075c10101d6 0x3ac0c281890282 0x1e0474f815302d6 0x4043e387eb10ce))) (q (q (w 0xbb61c98d88856f 0x1a182c20304fd 0xa2c0cd4205840a 0x9463f082508337) (w 0x1dd2040c07b0101 0x26fc3e1428b9762 0x1f1c012829f136a 0x1dd40dd8a950a7a)) (q (w 0x9fa012c5110fb6 0x191c03f430b955a 0x21cc432887510da 0x1ac0cf87d480ff) (w 0x4aa035c647161a 0xe2435083bb0702 0x22843ff806b0512 0x404323807f161a))))) (q (q (q (q (w 0x13a42ca8e5e80d7 0x28ec1c283810c26 0x20dc09e85d90626 0x147428f85171cc6) (w 0x1ae03f864700d6 0xa24187837b0785 0x4041dd81628257 0x4f437c8a02827b)) (q (w 0xe04326812b03c2 0x23444ff8b0d070a 0x22ec4058af7108a 0x1ae080807f00d6) (w 0x237c4238f791391 0x4f428a870c8257 0xdc427484e503c2 0x203c7bc83bf0c1e))) (q (q (w 0xa141448313117e 0x146409e41638202 0x4f614282890546 0xbf414a8ded05dd) (w 0xefc30784e5027a 0xc4c45f880f0c12 0x1fc46f88a902c6 0x1ac423812b1ef2)) (q (w 0x192c730406b80fe 0xa64102407f8c92 0x213c1b78bfa8257 0x59a09ec937077e) (w 0x14f423c816b1b5e 0x8020b1c1010a82 0x30aa102cc371386 0x4042998167080e)))) (q (w 0xa8e11484fa8533 0x2d3a17ec331130e 0x11bc23986bf08f2 0xc36080818901e6) (w 0x32e20a2c1450282 0xdac1008b55072e 0x92c05b8b210462 0xb78326))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,114),(3,98967590600839),(5,139104395960353),(6,98967590600851),(7,12147884065),(8,1049437680969285774),(10,174),(12,121510263677074),(13,1058470170803470504),(14,257522661701004387570382635080),(15,8375646064413279936594),(16,824258249356419210),(17,788221197946183705),(18,1117014213824241694),(19,123315045737118949758746656),(20,960679253107081232129213087776),(21,16979820577),(22,247615513354708236595070492701),(23,128100688592944),(24,15052993570294320398402),(26,8523229028602338467990),(27,6789108968389117878408),(30,16912195662),(32,4685669948238073835591156620181642),(34,16617155269953007911884985071055224838),(37,19109822912281631034617071769791774734),(39,1135043453391888462),(40,119309226369078),(41,66497856892333821558685842),(42,129207784300717),(43,2332739577933814436715941182496817),(45,1116976274834137118),(46,9150409317152643817502),(47,1115162498626862554142646482961081441754259482),(48,1139547611097399374),(49,1135012671697158205),(51,6383294109016499798155),(52,52896887902251792209158279),(53,76171477274730076079808625),(56,7969808679346279465096),(57,106114483200033),(58,102265050619931),(59,1135035757279961163),(60,76169410888074012515631164),(63,4868077921731231443083666993283112),(64,80273610948623),(65,6752310067930112245898),(69,193138594659002634868287946758),(73,515035952750991587235421364366),(74,106114617417881),(75,864774697379110967),(77,114910240563337),(78,1349336658592734821139891561664246735689760800),(79,14563278880),(80,7526992244335807979656),(81,76473450479681260552118304),(84,1121502421831860254),(87,136127569615129002432285129600678718783498),(90,409868250168680467),(91,4868360206517230983721201292959856),(92,1049431624057610262),(93,8855491059273289031722),(94,103912238383195),(95,10847144913293225115688),(98,8633724804221341351952),(99,139102986379445),(100,116010826260627),(103,56523849400638918770286606),(104,57128497273344510236213390),(107,6456878372744799387703),(108,6899906538517992513686),(111,136904701657289),(112,58830449418317),(113,136905372786893),(114,8634112156672665083962),(115,864775251229229120),(117,15089589791725851959306),(122,14462490561363849658374),(123,100617461899411),(125,6863013050369298194547),(128,67),(130,1080969473349263390),(134,563009333223759931),(135,8523238036900702134387),(136,1139531664017686696),(137,7315529758),(138,6863013050369096867955),(139,4612194975767178207264),(140,355801964828868625),(141,1134986276303536144),(142,9150666051479267647654),(143,9297996768448319471647),(144,544759209185834099065677291660),(145,94012204007450),(146,128648968003619),(148,869297544165064857),(149,1121499123834781831),(152,65288783381669163635449991),(153,10201284641),(156,15503646784),(158,52896887744588965705351200),(162,16949502841148503045580061381883027470),(164,12282306713),(165,59929557991454),(166,1115127105272572521701011130259565042148253702),(167,14955417426364607916704153666395979791),(169,123314123359377918959812633),(170,139104396083388),(171,75263601827451043970506784),(172,1053970418393014441),(173,66497856892333821558620298),(175,4280162590191161589787),(176,37783396492986988374745143),(177,2028466292051599846406918072688663),(178,14563377184),(179,14315123812294747291714),(180,1392655),(181,409870998947749899),(182,129207784399023),(183,869298643206905995),(184,2535600816706752440369544352251937),(188,4464630041924447559718),(189,136902150914081),(190,134702188298408),(191,1053928080886161438),(197,139103053611165),(199,1139547608614109365),(200,9774940824157369249809953751065190916739494461450),(203,623994323982949520452337795132),(205,508942495779119121),(208,56524034363537195648860302),(209,10470228001),(210,1121528811319795827),(211,9298023806536409022494),(212,8670811983985437507616),(213,1116998272918601785),(214,10201727009),(215,9334899244551123501081),(216,109413152374919),(219,1085496718316134569),(221,136349643120670),(223,837768498751094899),(224,1117027411990839411),(226,15705333875),(229,91819019944070),(230,94018043199622),(231,116562393710707),(232,15436898419),(237,1117027412326383731),(240,14905419600110310195234),(241,76171514199764863985320051),(242,95117554827398),(243,99515601338502),(246,14228750536),(248,14564294809),(249,9150666051479267770566),(250,16711885004),(252,544992183451983894),(253,6863013045421294633075),(254,1324114368224616454),(256,6899902034917157068915),(258,8670987630975827435635),(259,134705007009907),(262,9150688572223633391731),(263,623997044287575753677314777203),(264,76473745650166570851860680),(265,14832836817),(266,9298280536463375671411),(267,1035927981128999046),(270,6936818044912748806259),(273,15906463915),(275,7785363769252576936051),(277,1103481976277581939),(282,76472675504797274000932979),(283,1121512318041210995),(284,6899902032168378056819),(285,6899870506965013037088),(289,102815948316811),(290,9334894774494520754291),(291,1044953873154768926),(295,64469586197478823868992329742178009111),(296,8892366592952428052614),(297,626468390156264043585104724106),(298,1053944578930204810),(300,9335137989766931775669),(301,9866182799),(302,8633895941007986835498),(304,1058448728716075162),(305,517973337956999210),(306,2332724720236450689190755142156294),(310,8634112117639532363818),(312,8486020247244350636074),(315,8486020247244350545962),(317,837755294745616398),(320,1080966172666748955),(321,126456052400296),(323,9335174029561080242357),(325,1116976276645871646),(326,98968060395688),(329,18777373906753987825042385469863903264),(332,117269752556261899925921871),(335,1581239),(336,98967791960232),(337,1049441529864052905),(339,101167352160403),(340,842273747646120104),(342,869294793908731937),(343,12214255649),(344,517946396431958042),(345,9150670557824788324519),(346,7121285473553605664913),(347,864774697446400064),(348,6899906536868456636566),(349,98967590625448),(350,828762948831117480),(352,810744151469572235),(354,112434676557185976996888658),(355,842272097640358027),(356,1121498023584948377),(357,547217860042301974545221910664),(358,851283145655648413),(365,66800678634040638034854036),(367,9187347846251521835150),(371,98967590600871),(374,842272646657949843),(380,8671010145125203804330),(382,1121515067021910185),(386,127005338443918),(389,9187523502579907895438),(390,16949259439848115660265742931612254218),(394,136901480038553),(421,1035927981598785704),(445,136352327729185),(452,68727262109756),(478,1049465169229766826),(488,6862891406991749799958),(499,8117432186925086769185),(508,12027736547206386761800),(510,128648162664478),(521,7416487435122425118868),(532,36574175408367542557081632),(536,1139547611097038878),(538,864769203177062433),(543,1116998272918429726),(544,9150666030035837517881),(554,8892398125847945208020),(560,563012081935835168),(563,16106864721),(588,12953550881),(592,1522266157712302098),(601,112434676557185976996626482),(605,131957033328807),(607,15052993573043099418649),(637,102816686727334),(638,139104395567134),(658,2515266406971510306941989988876316),(663,16913244316),(675,194620672491619),(704,277328793864097631546246447120),(710,139104597278893),(715,106115221397649),(723,1040432123599093792),(727,9335174029561080512725),(731,1117020816129196200),(740,828762946549137542),(744,132506923163821),(751,1121515066753458342),(754,50033081294880),(757,15838355486),(769,1080994218401956012),(775,4464621020978478514208),(780,136905372598441),(787,139104396075216),(809,8855491066420651589710),(812,139102986346675),(819,819718359335002163),(861,14351864145614343323654),(863,14499438098204019736582),(865,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,106115422724241),(870,138548935098401),(873,1121528812863299737),(877,14499591248083033849922),(880,3186983),(881,130304208887976),(886,11745321099),(897,3187015),(898,14647165200672710262850),(901,7674633752569162375303),(902,14942313105852063088706),(903,517946396499173414),(905,14832705692),(906,80273610948638),(907,262466865186225991416331452422),(914,297135835857880420980431011864),(917,1080944184179867760),(924,106115221364881),(926,132506654941329),(931,1058470169796796589),(938,43432789884945),(939,123616834470152191827386402),(975,16174129233),(992,35737819283481),(1008,16175046873),(1017,80273610948686),(1024,1040455772025577647),(1030,824258249557745814),(1037,65289668811875002524770439),(1041,544999332492271641),(1123,76171477306278366437277864),(1136,139104396075234),(1144,409860003831472150),(1146,1085494518957334697),(1150,56826413437437686706446470),(1155,828762948495417479),(1157,1139547609688113333),(1158,131951865233501),(1160,828762947153240211),(1161,409860003831472142),(1163,132506654998697),(1164,4464621016580431937568),(1166,544971292731129894),(1168,1121530462130905259),(1176,30238650343438),(1177,1139543208419590174),(1178,139104596893867),(1179,562985691509096480),(1181,131947569610782),(1183,1044962122311065775),(1184,136904768422041),(1188,851266649557827614),(1191,127005875364010),(1194,1040432131183337622),(1195,136905573728409),(1198,14315123807345938333762),(1208,129205167055014),(1215,1044962120432017583),(1217,842269348726947979),(1220,116560246309013),(1222,102816082436235),(1226,100617059377294),(1229,16175014089),(1234,1116998273120780461),(1237,102816753819802),(1240,544998782736703544),(1242,1135043453391888414),(1243,12482887707),(1246,563016481593065532),(1252,544971292731113504),(1253,1139543212648317098),(1257,139102985822269),(1259,864791192133902366),(1262,6457126100960874528823),(1266,103915594293390),(1269,517946946456313882),(1271,139102986403949),(1273,1121523315305160857),(1274,16107307089),(1283,65288783350142316842197135),(1287,1139547609687883957),(1288,8634112159971199967296),(1289,9187564043223696793773),(1290,352271),(1292,1139543211641249949),(1293,12953493664),(1294,3357573164031870754841),(1295,16175046861),(1298,9335043396581228634280),(1299,1139547611097522349),(1301,76169447853639547732762748),(1302,788221196402679830),(1304,136905573990569),(1305,563016481593196636),(1306,837755294745616406),(1308,65289410557456870878118033),(1309,563016481593032760),(1317,136905372786896),(1318,869298094524833945),(1320,16174940265),(1321,8892267458776856535065),(1323,481939042305957930),(1327,355801964828901393),(1331,68725584248858),(1335,62129655578703),(1337,68727262249051),(1338,30790016745487),(1340,62128581246993),(1342,119309361143986),(1344,66525755678752),(1348,66526627758105),(1349,68725584363552),(1351,869297544769020057),(1352,846779546028187787),(1359,134698563895388),(1367,1139540460647653546),(1369,1103484725191131290),(1372,1121530463808970968),(1373,486447589735653418),(1380,62128581705807),(1385,6973711533054328791094),(1386,869297544366366874),(1388,68725584298016),(1389,132506655146185),(1391,73752592536779443454320793),(1396,6936818045462168944774),(1399,129204697268392),(1401,837755294678491163),(1406,8855491047726470709262),(1422,123615100291544634567647238),(1423,76472675203001665288863776),(1425,1139539913106366621),(1427,132506923434157),(1430,56826413324833400558870668),(1434,20771540470983943131799324541116284994),(1436,127008760971415),(1440,122407096840658888262115334),(1444,1139543212648267957),(1445,1121528813869301792),(1446,292766414929133593),(1448,62128581632032),(1451,901257829432717505183217172523),(1454,100616925012106),(1455,1121528812594897041),(1457,819754099772031030),(1464,127005338247303),(1465,1058449279075868826),(1473,7084252321032857444366),(1474,563013182588420181),(1480,118760544583763),(1481,842273747780214938),(1486,1058470170870497418),(1489,106114214789273),(1492,106115020071065),(1496,1116943287270490137),(1499,127005338452137),(1500,103366643761299),(1502,409845160357371918),(1503,10470162465),(1506,98416425255046),(1510,1040432681274695830),(1514,11745411211),(1519,139101979648157),(1520,522480785875066930),(1521,819738701105192983),(1523,62128313196576),(1524,12886081569),(1528,98967590600734),(1532,96218407854095),(1533,103366643802285),(1534,106115422871725),(1535,842269349062525062),(1536,103366643802282),(1540,1135039612953886892),(1542,102816283992218),(1545,102816753819818),(1549,1139539913509036205),(1550,842269349196808334),(1552,16912711773),(1554,136349643128921),(1559,100617260753031),(1562,9335151511563211866284),(1563,1058470169796796554),(1564,1058470170803527855),(1568,127008761045127),(1569,96218610016391),(1570,6899893027717365506078),(1573,127005942538415),(1576,130303873360038),(1578,30239925387279),(1584,139101174456504),(1590,50033148305437),(1597,1117024664621359272),(1598,16912195614),(1599,1121502422503882782),(1600,128104850071694),(1601,842259452384034894),(1603,409857804741091353),(1605,1103511113872875695),(1607,106114214731921),(1615,517972787999858726),(1616,128106460790951),(1621,16106790942),(1622,11745214503),(1623,11744370703),(1633,75264635363083714307678375),(1654,101167352135833),(1655,100615447625752),(1658,1139543211641364653),(1668,544999334170386488),(1687,517946396499173398),(1689,1121521114201645228),(1691,810742502202212376),(1695,846779546028318867),(1696,1139547609419391129),(1698,50582836731921),(1699,98967590600782),(1708,8486322025257118032006),(1710,11744403495),(1720,1103484724587069579),(1721,94018513068170),(1725,1121498023584800846),(1727,1067480117562171565),(1729,94015492808778),(1730,15053106169082238533698),(1731,6863017558368784269427),(1738,129204361502859),(1739,129207784300683),(1742,117570471193471488694116358),(1744,35738154893343),(1747,11745214507),(1751,117570471175457090184601610),(1754,139104395567261),(1760,9335137971074227364009),(1766,101167352111273),(1767,517972787932577842),(1769,58034896359533268515733537),(1772,103916131229862),(1779,130304678666394),(1780,75264229273503114548084790),(1782,319503),(1785,9298280541963685781676),(1786,9335174016363987919017),(1790,102816082665614),(1792,75263602025642968384438417),(1795,864793943195303969),(1798,9335119933581074186256),(1800,702611574883614734),(1805,138548129538064),(1810,37480131907821365445066780),(1815,8121000024),(1816,544971293066715168),(1817,9150404751430273728542),(1818,50032946708506),(1820,6899861494274374975636),(1825,50029859676174),(1829,127008761127081),(1834,6973711527561803710492),(1837,1080962878159519856),(1840,594245071879327059109264850984),(1841,138554169442397),(1849,12886179873),(1852,481935193209561117),(1854,6936818045460759527558),(1855,837755296490463263),(1860,106115489833113),(1865,9297996750856133017614),(1866,869297544567718041),(1867,106115422724249),(1871,12886147105),(1872,10201079841),(1873,98967590600794),(1874,136349643120718),(1877,1139547609419407541),(1893,106114483200145),(1902,102265051127866),(1909,43435675492366),(1914,842273747645841542),(1916,102258943934497),(1918,10469466139),(1924,131948912058401),(1929,55616380669045303061651592),(1932,56825306493165181198278796),(1935,12885540897),(1937,864771402066083873),(1938,76471457997153916479946886),(1943,65288783368158364753363089),(1949,842269348123074694),(1959,85218325913682),(1961,128108541304966),(1962,752164363649351735),(1978,12885639201),(1984,355814609212612625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1968181 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2400281511e49 0x64e697885882a3 0x8c62168b5714ad 0x1c6c0b5807d0919) (w 0x144c0b387051b5e 0x404363430f8202 0xc8e08086c8863f 0x1c12194c1010a49)) (q (w 0x404386432b8202 0xcbe080895c865b 0x1b6a018c1010061 0x40435d433b8202) (w 0xd0e08086be867b 0x2c721a2c1011681 0x4046c243478202 0xd3e0808dae8693))) (q (q (w 0x2cd21a8c1011b39 0x4040a743558202 0xd5e08084be829f 0x1c92057c101015d) (w 0x40401643598202 0x22e080808a805b 0x9a02fc10100bd 0x40402540278202)) (q (w 0x54e08081528097 0x20a6c1010299 0x40404e40018202 0x6460808190813b) (w 0x1120b3c10102cd 0x4040b840458202 0x406080829282e3 0x2bca149cf0910dd)))) (q (q (q (w 0x654016435b82ba 0x6560be8ab2805b 0x1e5c43a80731455 0x6640cf86cd0ee2) (w 0xcba039c7dd033a 0xd3c3eb419d867a 0x22cc42c83710d86 0x21c246435f9006)) (q (w 0xcec19e871900fa 0x1f6289851502ce 0x212219dc08f1ba5 0x67c43a43619df2) (w 0xccc09643638fba 0xdec15784f901fe 0xc0c689bd13d6 0x145c7398e9f01ba))) (q (q (w 0x11c21b2c36106c6 0x4e41578d2f0302 0x4b41f88401060e 0x3e427984a709c2) (w 0xd941bb87c70006 0x3741f2818d06c2 0xd8c23e8e731d3e 0x35741774181800a)) (q (w 0x4e4157829b0562 0x4b42008307002a 0x13cc25384e10006 0x1f1c0a3800501f2) (w 0x3741f2818d1eea 0x3c8a1b1ce731d3e 0x634053870b00ca 0x2fa419d8e731d3e))))) (q (q (q (q (w 0xd9e04182ae86cb 0xdae28886b718f9 0x521b6c7c10f85 0xa2c4eb8cef01b2) (w 0x32ac49984311762 0xdd43e28c6d0786 0x1f343cc85190782 0x64270428b876e)) (q (w 0x62c29384f70826 0x17407f80db0222 0xc1c15381eb00b6 0x283c294818e8033) (w 0x6421f405d874e 0xf0c1db830700ba 0xa8c6fa40198516 0xcc4655809f0d2a))) (q (q (w 0x9458f409f8862 0x27c3ed805b0376 0xba02dc0030292 0xc1c4a087d71956) (w 0xf0c3ba87db1266 0x16c3e1836d1392 0x91a00cc01917e2 0x246418384e30b0e)) (q (w 0xbe1e18be70c2e 0x27e0e280df0421 0x13f43eb8cab005d 0x27ba00cc7cb0032) (w 0x14643cc86151292 0x1f5c655853f0a22 0x25400a402f8d32 0x150428c81bb0f32)))) (q (q (q (w 0x6bc3ba40df8a7e 0x2fc450d839f0372 0x16f42a287d3122e 0x1d442eb87d507fa) (w 0x11d423f85eb0c4e 0x1f0c3e587cd01be 0x10c44998003053e 0x1f1c01780df89fa)) (q (w 0x314200cc7cd0032 0x5463f80a91eaa 0xf240da83070376 0x1e644a486b7079a) (w 0x2f9c29f85110a32 0x1f0c06f87d71956 0x1f3400187c7053e 0x18b2017c6990f96))) (q (q (w 0xc2417780bf0ad6 0x54462240a9852a 0xa5c0af835c817f 0x1f0c05f87c506e2) (w 0x1b843ab82bf0152 0x184420781670062 0xdac35a85d70c8a 0x1e6428885130a2a)) (q (w 0x1f345f38c6d0a7e 0x5414487bd0f9e 0x1a542dd8158817f 0x16c3e18e3300ae) (w 0xefc5f887c5060e 0xdbc1d4839b074e 0x31b405f84e30f32 0x32ac082801517ce)))))) (q (q (q (q (q (w 0x1f2c3e680030fae 0x6401783b70f9e 0x1a14272832a80af 0x160414782cf0de6) (w 0x38cc12f85e51502 0xedc4eb87bd0f9e 0x175c31485bc817f 0x55448e87d507fa)) (q (w 0x88410d80a30d06 0x1f3471980bf06de 0xc21886090f96 0xbc1db89d70f86) (w 0x3baa05fc4fd1266 0x8cc13e80bf00f6 0xff42eb8abb002a 0xdbc05181550faa))) (q (q (w 0x1f2c3e687c31c66 0x13f44998431005e 0x15144a787d28147 0x2fe55d85bd0466) (w 0x37e1598dd902a9 0x17b43ea83fd017d 0x10c43e680df0bae 0x16c5f8801509fa)) (q (w 0xc27e802f0f96 0x6600c80570146 0x934017c2d10105 0x15e4a7820b1896) (w 0x36540868c370f89 0x11fc2f587510bae 0xc02b81d115b2 0x1f7463e87cb0f9a)))) (q (q (q (w 0x15e14f87c70032 0x12e64f8ded0095 0x82c6258bd5005d 0x161c02587d3129e) (w 0xc02b87d51812 0x1ef43e787cb0f9a 0x1a1202bc01918fa 0xc1c3ed89b50376)) (q (w 0xc6e683310292 0x44c05f405b8032 0x1f541fe87cb15b2 0x28e3e587cd0ba2) (w 0x16c051805717e1 0x5400c87dd0006 0x15e00c8c7d1276 0x1c3c3ea8c390f89))) (q (q (w 0xc1c10d804b0446 0x16043e981d1077a 0x193c12f8a4b0d26 0x1a8435387db0c8a) (w 0x18842eb85871466 0x11fc65585eb09c6 0x2b6429e847508fa 0x1f0c3de87cf0f96)) (q (w 0x7d455c404b802a 0x12c001405b81c6 0x643ee8c7d0f9a 0x8743e2404b80ae) (w 0x9ac593826f02fe 0x31fc19b87511d96 0x11d423f85eb053e 0x1f341e18ad90f8e))))) (q (q (q (q (w 0x31f400183070f96 0x12e02580190fba 0x24ea02bc14b1465 0x1f7402b87db0096) (w 0x12e001801918fa 0x138c2eb8a9f0d25 0x12c56c853d0bd6 0x1f3400180570fb6)) (q (w 0x6600c87dd18fa 0x12e102857712e1 0x15e0db81d102d9 0x2f32051cd73140d) (w 0x82c59c8035806a 0x37e1d28e88817f 0x39543d48c8306d1 0x41611d886281c7))) (q (q (w 0x43611e8bfd0356 0x8f412482a90105 0xa82089c94f0416 0x9b456d825911ea) (w 0x175c0a5cc010466 0x33d43d4839b0d6e 0x2224288803d0a32 0x52a0a8c003038a)) (q (w 0x175c67a8003038a 0x17c1e0414b8d6e 0x4ec29e853f1b42 0xe441cd88630f52) (w 0x222400c814b06de 0x17e0a887f11116 0x127c01884330645 0x142c71a850d0026)))) (q (q (q (w 0x52e09d8bbd030a 0x15140708a510039 0x1ea40c58adb111e 0x13a427284750296) (w 0xc44b853d0a7e 0x1fc444588890032 0x52c0b280608297 0x224400181c500be)) (q (w 0x284c6f9405f82a2 0x1a84326801c82ab 0x187c31085d70b0e 0x14f423a840b01c2) (w 0x554447854515b2 0x544448888b0006 0x76444805f1132 0x38656c879f1465))) (q (q (w 0x17c44c801d112e 0x76444800302a2 0xdbc24e8f4f16e5 0x17e2dd838906aa) (w 0x18643498c1315dd 0x102c02f8645009e 0x2b64545847509c6 0x18244458899007a)) (q (w 0xbe2027c5d10496 0x272c2f681d1155e 0x13c02fc5d10496 0x764448003003a) (w 0x13e41a8da70561 0x1ec4db8003006a 0x222447880e91226 0x54600e884d0032))))))) (q (q (q (q (q (q (w 0x142c024849f0e2d 0x1fc444c803d14ce 0xc140a88aee82ab 0x4c0aa88e103a2) (w 0x244c4788e3500f6 0x6400185bb0ba2 0x744db884d1112 0xe9c0c5825882a3)) (q (w 0xc04333862c82ab 0x1ad408880c70c8a 0x13d403041119a8e 0x151408885110296) (w 0xe9c0aa8adb111e 0x224400181c51a8e 0x222c01687a902a2 0x222447880e90fe2))) (q (q (w 0x18600e884d0032 0x672027c995009d 0x102c219849d093e 0x2b645458a670a16) (w 0x1fc44458899007a 0x36d403041119c6a 0x1ec009804f0222 0xb448988f10f52)) (q (w 0x222c44480190006 0x744db884d0fe2 0x253a00ec1511122 0x9044a7404f926a) (w 0x7446998c4a80c3 0x312c0e841118006 0x524150414b8006 0xc1c3078ea5064a)))) (q (q (q (w 0x18408888970296 0x224c00181d1038a 0x18614f8863003a 0xf4088c1171099) (w 0x351c02788fd1132 0x2f34725811d0d16 0x24fc1b780bf1672 0x224c10585a71882)) (q (w 0x18414f8863003a 0x1e1418a820c809f 0xd5c17b826b126a 0x1ec3ab827f04fa) (w 0x244c1b88e351132 0x21344db8101126e 0xf0c1df836f17f6 0x222400c8003060e))) (q (q (w 0x7444987f11116 0x2fe0f7829f10c6 0x161c1488a7d0d29 0x22442a28c9f0c5a) (w 0x330c10786451836 0x7bc447800303ee 0x40427d8d868203 0x2d72080c1ef0006)) (q (w 0x224208bc30317aa 0x45c0fb817900aa 0xc05f8101112e 0x223c030801d1126) (w 0x365c4484055809e 0x35c408840bf82f2 0xa1c6618899007a 0xa9c3f980bf112e))))) (q (q (q (q (w 0x7dc0ff820905ce 0x218c00e88930006 0x13c4478061053e 0x260c4db404f80aa) (w 0x2f140c4818500f6 0xc0c17f80e90206 0x2132027c019009e 0x23c0418ef51226)) (q (w 0x9fc13c8bd500f6 0x224c0cd875f1112 0x7402783070032 0x183a030c29f10c6) (w 0x203419388971d4a 0x7fc17d82e705ee 0x154027830700c2 0x74449829f10c6))) (q (q (w 0x92c61a806a809f 0xb7416c8c13066a 0x894449810d05ce 0xcfc11e810480ab) (w 0x3bc3c280551af6 0xc1c38782f3109a 0x226202ac1f7106a 0x8f4122821d017a)) (q (w 0x2e44317406183de 0x2134478829b01d2 0x13e425d864500c2 0x20d4444894112ae) (w 0x6400e804f00aa 0x4d4606406b8006 0x2874077884d030a 0x222400c806b0f0a)))) (q (q (q (w 0x218a041c04f106a 0x1ea409a831115aa 0x3bc643818505e6 0x226401e8652817b) (w 0x19141738d411916 0x25044ab84f90452 0x20d444480bd0f0a 0x74027805503ee)) (q (w 0xf604180030032 0xcf4526824f10c5 0x3c43c2836f008e 0x27ac15880130f52) (w 0x244c01688f1143a 0x222c42689b70e1e 0x1d5c01840138fe2 0x247416184e909ca))) (q (q (w 0x6ac718860f1392 0x20d43f8888b10c6 0x124045402d912e 0x1464023ca790a1a) (w 0x38d40168e970f52 0xf444987f1030e 0x15400980bd0f0a 0x222400e81f70006)) (q (w 0x20d400c80f101e6 0x38c40cb402d809e 0x1ea41b7839b151e 0x4d409d826106d2) (w 0x12401681848093 0x2f401e8785112e 0x20d40fb80550026 0x64444801d009e)))))) (q (q (q (q (q (w 0x4ec023402d8006 0x1fc43d48e110a32 0x1ac114817c807b 0x2a3c0d5894112ae) (w 0x3c40778785007a 0xa4417a82ef01e6 0x7dc02a8013005a 0x224c44480190006)) (q (w 0x4e0278835003a 0x4412d822f006d 0xb5c11580611a8e 0x6ac4a089570c8a) (w 0x3a5c4448003060e 0x7f41678be0805b 0x61c1a286e503c2 0x37b414482851122))) (q (q (w 0xbbc1e183bf0352 0x222c0018291005a 0xf474b88630fe2 0x13c41a80f301e2) (w 0x64444801d1126 0x37b417580ce805b 0xda40478c82808f 0xefc3af836f04fe)) (q (w 0x27cc07140498336 0x224464f888f1882 0x1843168543040a 0x255c27c85870c8a) (w 0xc1c17481ab1282 0x218c01680470092 0x3c401e815d1d2e 0x222400c800301e6)))) (q (q (q (w 0x13c41a801d1126 0x4c00c8a2d0026 0x740118784803b 0x4c02788350032) (w 0x244c5fc82b0803b 0x4c00e884d136e 0x64001804f106a 0x2e4c16340139112)) (q (w 0x4e0098014803b 0xc8a011c32302a5 0x6240c280890282 0x1f8c41c815301d6) (w 0x1d4c011402d82d6 0xadc0a085970ec6 0x24c418881850112 0x5ac01680ef1f02))) (q (q (w 0x1d8201ec307020e 0x20dc08c80970b2e 0xc1c083803d17c6 0x8540d2820e807b) (w 0xb7c630827f03d6 0x25c00a807b114e 0x20dc0c48a35062e 0x11e183810717c6)) (q (w 0x1eb43cd81410045 0x24c464381850112 0x11c0b5802d01de 0x32bc1794023807a) (w 0xb400a80ef1262 0x20dc53a8188805b 0x41c011802d17c6 0x87c069810a8047))))) (q (q (q (q (w 0x4fc1a8814d0d9e 0x2ba4427835b169a 0x139c1b7825f0412 0x2bc1e183bf145a) (w 0xa7c43287f51136 0x13ac1a4402d826a 0xdcc4548029004e 0x226c3d5814f00ba)) (q (w 0x1fd40438323067a 0xa600c80130112 0xa41ad824902d1 0x95c15e82a70396) (w 0x1fd444d831f03c2 0xc64183807b132a 0xb419088a7063a 0x6140c480870112))) (q (q (w 0x54104829f10ca 0xc00c80130046 0x1eac00e884e8053 0x2b409b813f0396) (w 0x61409a82090052 0x540c4807b132a 0xc00c80130046 0x361c26c85de803b)) (q (w 0x7427d83030053 0xb41838321114e 0x61400a80870112 0x8c14f88650312) (w 0x7600180190026 0x2a044d884771c49 0xd6c1bb8a890a82 0xefc4538c25109e)))) (q (q (q (w 0x41c18383271356 0xb609a829f10ca 0x28ec4d884770651 0xc8454485411502) (w 0x226c08388a7184a 0x138c01388a8807b 0xd1c01e869300ba 0x5f4427807506b6)) (q (w 0x7bc0168301054a 0x21943fa889b03d6 0xc0098023053e 0x6400e80ed01d2) (w 0x11bc222853e805b 0x379c095403d88ee 0x39f423a84670c3e 0xefc427846f06de))) (q (q (w 0x4240218143009a 0x226c0838c25008a 0x3b414f88650fea 0x9a021c183026a) (w 0x379c454884f068e 0x18842d58ea30bf6 0x11d452988a70c3e 0x10c5f385411146)) (q (w 0x4d40c1802d007a 0xa7c43287f51136 0x3b400180130046 0x2282016c019003a) (w 0x82c11985d704e2 0x9fc13e861f0c4e 0x9c45184751152 0x9e44d8be70a82)))))))) (q (q (q (q (q (q (q (w 0x5a44548eab1449 0x14fc1b785110a3e 0x1140848477077e 0x3ac01384e3184a) (w 0x1ec0438015132a 0x74076802d030e 0x41c44d87f510ca 0x640098023053e)) (q (w 0x50419e401d8006 0x3ac0c481850112 0x2c9c577402782d6 0x2d4423a83271cc2) (w 0x145c56c8a310d26 0x49431684b30c8a 0x7540e981d71016 0x1d0c01381c70392))) (q (q (w 0x17940a9832d065e 0x13ac27384ed09c6 0x23c40448000805b 0xa3a021c16b0312) (w 0xf0c377814714be 0x3b4084833d0002 0x18b4315849f0086 0x7640ef87f914de)) (q (w 0x15642ab855b03ba 0x5ac172802d0aba 0x61c235856c8003 0x22ec52585031156) (w 0x155c71788b30c56 0xb623a855d0ab2 0x49440786271005 0xb40a9832f004e)))) (q (q (q (w 0x1504289847508f2 0x4545853d17ce 0xa7c00e85e5056e 0x4c00c80030046) (w 0x71456d4001820e 0x760018b4902aa 0xc5918bdf013d 0x9e04482648047)) (q (w 0x61a016c13b177a 0x13ec0144027804e 0xa6001820b179a 0xccc0144043802a) (w 0x289c69b4029802a 0x40218331064e 0x25fc00a40458052 0x8c0c583fb0b46))) (q (q (w 0x10c19883271a6e 0x8e0148001008a 0x543a680670081 0x4ec721875500f6) (w 0x6401181bd0ee6 0x34dc3c3829f0026 0x40218331064e 0x2d2c3c840238052)) (q (w 0x8c3cb851708c2 0x400980290f0e 0x2d7c5c98d368047 0x12b43b981350efe) (w 0x1864016802702ae 0x138c1ac874d0f22 0x35145a8847508f2 0x19dc28b8ad91516))))) (q (q (q (q (w 0x1ddc3c4829f0f02 0xfd423940298bca 0x2d439b833d0112 0x1e3c21685450462) (w 0x5ac3bb879111c2 0x37d2020c7970f0e 0x2f7c69b404385fa 0x16bc021840303da)) (q (w 0x144c271877306b2 0x2d445f3828718da 0x1e5c020860908fa 0x1e243c685e50052) (w 0x19dc14f87870f02 0x32411b402983a2 0x250427c8f5309c2 0x5407f8333120e))) (q (q (w 0x6400180230052 0x392011c0010026 0x9f46ca80750246 0xfc04c81b30342) (w 0xf94261812d025e 0x32431881cf0b92 0x6fa014c9070936 0x262416a85c9058e)) (q (w 0x10041f284130182 0x241c148802909c2 0x3fc00a800319da 0x119c23840298292) (w 0x5a46cb803f95fa 0xb9c0e5823f0c42 0x2e0a021c3f103f6 0x90c068823b00f6)))) (q (q (q (w 0xae447e823d03ca 0xc94183829f0086 0x18840b4803e8087 0x27d408d404587e2) (w 0xfc03d8085014a 0x11413489350c42 0x24006843b0036 0x104420b81c10086)) (q (w 0x3d4c20083e307ca 0xfc419281d1002a 0xfc10481b0807f 0x2844318403f802a) (w 0xa443a3823d0476 0xa7c6178115000e 0x7440a480ff002a 0x1e443940438006))) (q (q (w 0x8ec1b78399059a 0xa7c15c823d11fa 0x51c4244045860e 0x19240c8404790ca) (w 0x39442b885d0c56 0x5ac0a3885110aa 0x22841a98dce8093 0xefc024889f109e)) (q (w 0xf40c380b1008e 0x4f445440478312 0x386c285404f90ca 0x179408f80491e32) (w 0x2b406680c3009e 0x8fc10686b30102 0x5a406886e304d2 0x126c023807b010a)))))) (q (q (q (q (q (w 0xc11382e704ae 0x2e72023c29f002a 0x11c00d82411b2e 0x10c022822705ce) (w 0xc9401f84e10936 0xc0e88029060e 0x5401180130032 0x3c6200dc14901fe)) (q (w 0x24403180d50196 0x1acc13480fb03f6 0x44c13f8bd5041a 0xc1df836f129e) (w 0xc1c1058139053e 0x25541468d7f179a 0x5407f80350292 0x71200dc0230036))) (q (q (w 0x20041468c7b0ba2 0xa64aa803512fe 0x23409389110e55 0x2ac090870b0c42) (w 0x386c0d9806d014e 0x144400a858d1842 0x3417381fa806b 0x540ed803501b2)) (q (w 0x386c0d98052806b 0xb4c16a86591842 0xd407b880d054a 0x14f423a847f0a22) (w 0xa42db854117ce 0x6c27184d709ee 0xc00a80ff0292 0x10200dc0230026)))) (q (q (q (w 0x7443c38be71516 0x145c07040298f1a 0x1e542f287910082 0xd63c681d10f0e) (w 0x1d5c325831b1a11 0xc401a847d0852 0x1e243c6802909ca 0x1e1c54085e50eee)) (q (w 0x140400f40358f2a 0x312c1fc80e9023a 0x2d440b38703145a 0x159c540860908fa) (w 0x43c6e0401f8416 0x286400e8d371b9a 0x31b428887970ee6 0x7c3c8853f15b2))) (q (q (w 0x1e043c48795006a 0x4c0118787053e 0x6c00080030032 0x2f54017834c803b) (w 0x11d46258917129e 0x82c00f8791003a 0x4c00c8003006a 0x1e2414f87810f0e)) (q (w 0x4011801b0f2a 0x86c04e401b802a 0x1884148858705de 0x38c44e4836f06d2) (w 0x2e1200ec4750626 0x175c02083590a66 0x187c0e8878d0052 0x1e1c2f287891496))))) (q (q (q (q (w 0x11f43c8847908ea 0x1b2c3c0801d0f2a 0x51c09d877f0ee6 0x17943bb8789026a) (w 0x11f43c887870efa 0x9a00fc47f0e9a 0x614011c187061e 0x11f423c801f004f)) (q (w 0x1df42f287770f12 0x44185401f8f0e 0x1e54591890b1a6e 0xcbc14c8a810f1e) (w 0x61c1a7801500f6 0x17943bb8789030a 0x138c25a851102d6 0x59a014c5190ee6))) (q (q (w 0x11bc00b8407067a 0x5e0a0850508da 0x14fc2a087970052 0x1ddc0b5801f15b2) (w 0x7e3be87870f12 0xbca00bc16b002d 0x9fc43281f70626 0x148445487ab01be)) (q (w 0x1c8c19784ef0a3e 0x35cc0984029896a 0x8045ff83070366 0x213c11c82f10f56) (w 0xd44056829d026e 0x60c3b08029067a 0x1ec04280870112 0x400d801f002a)))) (q (q (q (w 0x138c00180190026 0x1341914029826a 0x11bc07980f10062 0x12d40148189007a) (w 0x4c29f8541002e 0xa6c62a40298032 0x32040ca8010805f 0x5a4164894112ae)) (q (w 0x60c017884f183a 0x101c453847100f6 0x4d400b80291502 0x400d801f002a) (w 0x14fc00180190026 0x6cc61040298a82 0x441718d41025a 0xbe00a894112ae))) (q (q (w 0xbc18382c90475 0xfe2017c0151bfa 0x113c11988a104c6 0xc411d81a9088a) (w 0xbc4538a810626 0x400d801f002a 0x12d400180190026 0x1c442a084e30a7e)) (q (w 0x3a5c0dc82b4805f 0x6c00f802f10ca 0xc00c80130002 0x191435a88a8805f) (w 0x27ac317836f0d3e 0x1284017884f0536 0x12d428880030ec2 0x4c52f85410a7e))))))) (q (q (q (q (q (q (w 0x1ec0c280f101d2 0xbe3908019030e 0xb142a38cad0ae1 0x101c207846d0a02) (w 0x2b640b382991502 0xcf43978745005e 0x3c403d80870646 0xa40c2818701e6)) (q (w 0xc00c8013002a 0xa62a0853f096a 0x8cc12585d704b9 0x144456982350d6e) (w 0xd61a180f4805f 0x127c1ae89d30c5d 0xbc41780350166 0x211c0c281870112))) (q (q (w 0x20dc56c816b002e 0x400d80150052 0x150400180190026 0x202a00bc53f0a22) (w 0xc1c33e864512ae 0x7243f182ef0c5a 0xa600181c70386 0x16f4428805f115d)) (q (w 0x140414d8e61117e 0x18ac3168a6f15b2 0x77c1ee88391136 0x156c1ef81dd03b2) (w 0x5c2ae85590aae 0x14fc2a084b50052 0x400d801f002a 0x5e00180190026)))) (q (q (q (w 0x255c423864514e5 0x20dc6f483391a82 0x175c310800300a2 0x28ca014c8410c3e) (w 0x5545b1402f8a2e 0x1e841de8bb70e7a 0x20fc12e8e790466 0x211401788470c4e)) (q (w 0x175c31088370052 0x400f80150c3e 0x11fc3ac80030032 0x5c23e884108ea) (w 0x20ba014c01b0026 0x9bc10e81691226 0x187c01481ef04d6 0x6400d88371082))) (q (q (w 0x5c23e84750006 0x174403b40298026 0x21640a28db5005e 0x61c13d87e710ba) (w 0xa0c0b485671226 0x7a4135826f043a 0xd62eb801503de 0xd7a01ec9170541)) (q (w 0x28b405d825f0496 0x21bc1198e311392 0x8646478bb70406 0xf446b89f51cb6) (w 0x2a201fc475002a 0x27403f86ef0dc2 0x272412f8581051e 0x323c43784411c62))))) (q (q (q (q (w 0x22cc4018e5b0432 0x1e92020c8d713ea 0x1ee43cd87ad003a 0x310c0e68f130f46) (w 0x1884117822d191e 0x15c3ad404388ea 0x61c09a8043018a 0x3a41198bbd1226)) (q (w 0x2e41de807b00b2 0x11dc23a86210022 0xfc02082a108fe 0x11fc23b8479002a) (w 0x11f401a85d702d6 0x33438982528023 0x13841ca81b3039e 0x8146b988c700e2))) (q (q (w 0xd2c00181d1131a 0x544cd83e503d6 0x47c063812e807f 0x126c0e780c30e26) (w 0xc03884e10366 0x35646b9404187ca 0x108c01f804101fa 0xd2c2db899b082a)) (q (w 0x24a01fc01503d6 0x6241e8807b0366 0x7c00a80e901f2 0x6400980010036) (w 0x106001801708ea 0x6cc0f3808d0125 0x3a4c017885c8087 0x129c27040459226)))) (q (q (q (w 0x3284037845503e2 0x5a413f80a704aa 0x10c004804500f6 0x1cf42eb81b302aa) (w 0x11d4310803f16e2 0x5c23e80350022 0x6c00f80150052 0xc00c80130002)) (q (w 0xac476e40438082 0x11a40b4850d0466 0x10c022c07504f6 0xc0098029002e) (w 0xbb43d940438032 0x61c1868135085a 0x2b4092816b177a 0x126272853c808f))) (q (q (w 0x2344457807d065e 0x5a419e82331576 0x79c05680470112 0x10c025898d024a) (w 0x188401f856716e2 0x11dc23c8475002a 0x11f401a85d702d6 0x7c00b80290022)) (q (w 0x64009801b0002 0x2b6c3b3403f8006 0x16f43a7854502aa 0x38340e2842d1cf2) (w 0x1dbc01787710bda 0x175c23f847d007e 0x7c00b80290022 0x64009801b0002)))))) (q (q (q (q (q (w 0x135c096403f8006 0x31c0d980db09be 0xf8c22f87b503e6 0x71446686031cf2) (w 0x7c0148011006a 0x27d400c801b0002 0x175c46b802f11b2 0x4c00b847d0006)) (q (w 0x8c0c9402f807e 0x2ea405b84410502 0x4423b8479002a 0x6c000801f0052) (w 0x22cc4fa80030032 0x5c23e803f1006 0xb2011c02f0026 0x200c45987b5121a))) (q (q (w 0x58c272832e805b 0x16040fc802f869e 0x231471889c904be 0xb45d4802310de) (w 0xfc46b88b31006 0x6c00f8011057e 0x11dc23c847d0002 0x4c0b5801708fe)) (q (w 0x4600180290032 0xc2011c16b005d 0x504191807d0092 0x8c0c481850112) (w 0x11f446b88b31006 0x187c0b5847708f2 0x5c23a80190022 0x7b2008c0290026)))) (q (q (q (w 0x8e2eb80c50bde 0xb8c0208f2f0089 0xce44ab866b0046 0x8cc27c86d30dc6) (w 0x7c00a8a4b077a 0x16a400c80010036 0x11d430f80110c42 0x5c23f80030052)) (q (w 0x206c79d40238026 0x234c73186a0805f 0x255c3228023040a 0x1b8c13b83391a82) (w 0x175c0e883bd0466 0x1b4c30f86211496 0x13e400b8475002a 0x400d801f0022))) (q (q (w 0x8e00180190026 0xbb47008e391cb5 0xbc39580f901aa 0x6cc38584f9131a) (w 0x11f4013402f802a 0xa02013c47708f2 0x200c0168027005e 0x4401189f51166)) (q (w 0x64000801b003e 0x5c23c847d08ea 0x4600180290026 0x81411982771141) (w 0x8e2eb81d1077a 0x26ac00e873910c9 0x1fd444d8de7007a 0x1d8452588a70c3e))))) (q (q (q (q (w 0x360c0b4401d88ea 0x7409a818708d2 0x11dc011804b1142 0x11fc30f85d70c42) (w 0xac200ec46708ea 0x1602011c187142a 0x24741b883730436 0x28a013ce311392)) (q (w 0xb2413f8bd501b6 0xef410b86e304d6 0x229c27c86d31496 0x6cc43280270e16) (w 0xa6c0118efd012a 0x187c310801d109e 0x226c3fa84670ec2 0x11f423f80290022))) (q (q (w 0x7c00a801708ea 0x6400180010036 0x381c1b440018026 0x140c68e950556) (w 0x2cb403780a08023 0x39cc5f4803901aa 0x34fc00883cd0576 0x54000818d1772)) (q (w 0x310c03480068023 0x6347398be91e46 0x6341e68007802a 0x7c403784348027) (w 0x3c8c07e803300e2 0x3c74a833b1ce6 0x54000818d0026 0xad45df400f8022)))) (q (q (q (w 0x6340078a911ce6 0x1c2007c0150002 0x4b2008c0fd0066 0x1cc03780c703e2) (w 0x634288851702b6 0x36c5f48f75001e 0x424c80e71ce6 0xb7456f81ec8027)) (q (w 0x3340f8812d1472 0x14c0bb806f002f 0x2fa4007818d02b6 0x12640738e7301b6) (w 0xd8c1b040198002 0x287c0b882928037 0xdec039801b03da 0x3c8c18383390316))) (q (q (w 0x634008812d1472 0x39cc06d82bf17d2 0x126400180e70fd6 0x40cf8019001e) (w 0x7656482928037 0x6400d84e30fc2 0x126478f819f0026 0x26f41bd40138002)) (q (w 0x132c07c825100b6 0x14ac1bb8715094e 0x1f8450f80730022 0x2fa40c680030016) (w 0x4c3e3800f06c2 0x2e28880010932 0x62c06b83bb034d 0x3e40968a39060e))))))))) (q (q (q (q (q (w 0x2b2427180110e2a 0x634288800b0526 0x3c1b08be91e3e 0x12643e38e7301b6) (w 0x540108001055e 0x5a005c0030026 0x14c0bb806f01f2 0x63406d800b02b6)) (q (w 0x12645f48e73001e 0xe4050400b8002 0x634036806f0542 0x2c0038be91ce6) (w 0x4600080150932 0xa4c4aa81e31349 0xb6c27081810802 0x3dd400181f10a56))) (q (q (w 0x33409a80051e3e 0xe40068f190196 0x3e4165803b0316 0x440ad8be901aa) (w 0x2c003818d001e 0x400a84991ce6 0x9d41588366800b 0x116413980a70466)) (q (w 0xe4006800508be 0x56c16581350196 0x3e406a80111e32 0x634001800b000e) (w 0x12641b08be91ce6 0x16000800f002a 0x116401d80dd03d9 0xd9421a817307ce)))) (q (q (q (w 0x24032808d0dda 0x12647398be9000a 0x1600a8001031a 0x62c1bd89bd00e5) (w 0x10d413e803b1242 0x14103851106de 0x23473980650006 0x2e00a800117d2)) (q (w 0x5ba006c02b0a5d 0x84c049400f9746 0x3c5f4800b011a 0x54000818d001a) (w 0xaea004c009000a 0x9f40ba803901b6 0x2340c686ed086a 0x27947398be900ca))) (q (q (w 0x540008be9011a 0xb02004c009000a 0x3c5df808d1436 0x40c680091746) (w 0x1f12004c005002a 0x3bf44f5400b9cfe 0x286c15083a10016 0x6345d1836f0252)) (q (w 0x2e00a829f055a 0xdec006c5171379 0xb841d3895700e6 0x2c7398f7506de) (w 0x3e0008003000a 0x26c28b861f0039 0x2f7c4f2826f00e6 0xe427181f10542))))) (q (q (q (w 0x3e406a8037025a 0x540c6800f000e 0x39cc78f8f750012 0xc002800b17d2) (w 0x52415740078002 0xea41b082a101ae 0x39cc1b780150736 0xc1c00080030016)) (q (w 0x26002800705b2 0xdbc004800d00e5 0xc002800b1eea 0x99c4ee40098002) (w 0xabc16682a106c2 0x241bd83330682 0x39cc003830705b2 0xc00a80050016))) (q (q (w 0x6643ed40058002 0x58403940078f2a 0x1b2c1b783a50efe 0x4cc0d180030932) (w 0x1c14f82af035a 0x40028e9f02f6 0x1ad2004c0010332 0x9432289b51292)) (q (w 0x6ec18b88231476 0xabc00380090eea 0x68c0bd8ea1053e 0xc00080051d3e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h31 h48 h55 h59 h61 h64 h79 h88 h95 h97 h107 h112 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1968181 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,(R (R Z1795 u97 97) u103 103),Z2801⟩,⟨⟨Z305,Z4095,Z305,Z305⟩,(R (R Z1181 u95 95) u119 119),Z2021,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u107 Z554 107),(R (R Z1390 u95 95) u123 123),Z2281,Z3632⟩,⟨Z729,Z1513,(R Z2644 u123 123),Z3925⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4027 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R u98 Z1840 98),(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨(R Z400 u88 88),(R Z4128 u109 109),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1259,(R Z2086 u43 43),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z606,Z1413,(R u48 Z2344 48),Z3706⟩,⟨Z789,Z1540,Z2680,Z3944⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4046,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,Z1905,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3321⟩,⟨Z631,Z1440,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3847⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2724 u55 55) u61 61) u181 181),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1088 18),(R u98 Z1949 98),Z2997⟩,⟨(R Z506 u66 66),(R u82 Z1332 82),(R (R u107 Z2220 107) u123 123),Z3498⟩,⟨(R Z695 u142 142),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u98 (R u82 Z2583 82) 98),(R Z3908 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),Z2762,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,(R u34 Z1802 34),Z2859⟩,⟨⟨Z318,(R (R Z4104 u103 103) u109 109),Z318,Z318⟩,Z1200,(R u48 Z2029 48),Z3111⟩,⟨Z575,Z1395,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3639⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z1525,Z2652,Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z1854,Z2921⟩,⟨⟨(R Z404 u88 88),(R Z4132 u109 109),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1265,(R u107 Z2106 107),Z3220⟩,⟨Z612,Z1425,Z2375,Z3756⟩,⟨(R u48 Z793 48),Z1546,Z2690,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4050,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,(R u34 Z1916 34),Z2968⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),(R u98 Z2158 98),Z3327⟩,⟨Z637,Z1444,Z2512,Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2736,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z281,Z4072,Z281,Z281⟩,(R u82 Z1108 82),Z1962,Z3004⟩,⟨Z512,Z1344,(R u48 Z2240 48),Z3521⟩,⟨Z707,(R (R Z1496 u95 95) u125 125),Z2597,Z3913⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2778,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4016,(R u1 Z89 1),(R u1 Z89 1)⟩,Z964,(R u98 Z1826 98),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4109 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1235,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨Z593,Z1400,Z2329,Z3651⟩,⟨Z779,Z1530,Z2656,Z3936⟩⟩,⟨⟨⟨Z141,Z4035,Z141,Z141⟩,(R Z1021 u88 88),Z1868,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z616,Z1429,(R (R Z2379 u109 109) u112 112),Z3794⟩,⟨(R u48 Z797 48),Z1550,Z2694,Z3955⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4057,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1070,(R u98 Z1932 98),Z2977⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R u82 Z1316 82),Z2166,Z3424⟩,⟨Z650,Z1452,(R Z2538 u97 97),(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1658 u88 88) u128 128),(R (R Z2750 u119 119) u125 125),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z289,Z4076,Z289,Z289⟩,(R u82 Z1121 82),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3015⟩,⟨Z524,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u107 Z2252 107),Z3546⟩,⟨Z716,Z1501,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3917⟩,⟨(R u82 Z912 82),Z1746,Z2783,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4020 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u98 Z1836 98),Z2897⟩,⟨⟨Z384,(R Z4113 u103 103),Z384,Z384⟩,Z1247,(R (R Z2062 u103 103) u112 112),Z3177⟩,⟨Z599,Z1406,(R u48 Z2333 48),Z3690⟩,⟨(R u48 Z784 48),Z1535,Z2671,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R Z1044 u23 23),Z1888,Z2958⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1282,(R u34 Z2132 34),(R Z3229 u128 128)⟩,⟨Z621,Z1436,(R u48 Z2453 48),Z3813⟩,⟨Z820,Z1617,Z2699,Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4061,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u98 Z1942 98),Z2991⟩,⟨⟨Z492,Z4164,Z492,Z492⟩,(R u82 Z1325 82),(R u111 (R u107 Z2203 107) 111),Z3491⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1468 u31 31) u157 157),(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R u18 Z893 18),(R u34 (R u1 Z1669 1) 34),Z2755,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4083 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u48 Z2016 48),Z3085⟩,⟨(R u107 Z542 107),Z1370,(R u107 Z2259 107),Z3559⟩,⟨Z721,Z1507,Z2630,Z3921⟩,⟨Z926,(R Z1770 u43 43),Z2793,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4009,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,Z1799,Z2802⟩,⟨⟨Z307,Z4097,Z307,Z307⟩,Z1196,(R u48 Z2025 48),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u107 Z558 107),(R (R Z1392 u95 95) u123 123),Z2283,Z3633⟩,⟨Z735,Z1514,(R (R Z2645 u119 119) u123 123),Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),(R u98 Z1841 98),(R (R Z2911 u88 88) u128 128)⟩,⟨⟨Z401,(R Z4129 u109 109),Z401,Z401⟩,Z1260,(R Z2088 u43 43),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z607,Z1421,(R u48 Z2345 48),Z3725⟩,⟨(R u48 Z790 48),Z1541,Z2681,Z3945⟩⟩,⟨⟨⟨Z194,Z4047,Z194,Z194⟩,Z1057,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1293 18),(R u98 Z2152 98),Z3323⟩,⟨Z632,Z1441,Z2488,Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z244,(R Z4067 u103 103),Z244,Z244⟩,(R u18 Z1089 18),(R u98 Z1950 98),Z2998⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),Z2223,Z3500⟩,⟨Z698,Z1478,(R u98 (R u82 Z2586 82) 98),Z3910⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),Z2767,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,(R u34 Z1810 34),Z2872⟩,⟨⟨(R Z323 u23 23),(R Z4106 u103 103),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1202,(R u48 Z2031 48),Z3112⟩,⟨(R Z586 u140 140),Z1397,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3641⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1527,Z2653,Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),Z1855,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨(R Z405 u88 88),Z4141,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1267,(R (R Z2115 u97 97) u109 109),Z3221⟩,⟨Z613,Z1426,(R (R Z2376 u109 109) u112 112),Z3765⟩,⟨Z794,Z1547,Z2691,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,(R u34 Z1917 34),Z2969⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3328⟩,⟨Z638,Z1445,Z2513,Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1655 u95 95) u128 128),Z2745,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z283,Z4073,Z283,Z283⟩,(R u82 Z1109 82),Z1965,Z3007⟩,⟨Z513,Z1349,(R u48 Z2241 48),Z3524⟩,⟨Z709,(R (R Z1497 u95 95) u125 125),Z2598,Z3914⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),Z2779,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4017 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z965,(R u98 Z1827 98),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4110 u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1236,(R (R Z2058 u103 103) u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨Z594,Z1401,(R u48 Z2330 48),Z3661⟩,⟨Z780,Z1532,Z2664,Z3937⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,Z1023,Z1872,Z2946⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1274,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z617,Z1430,(R u48 Z2446 48),Z3799⟩,⟨Z814,Z1551,Z2695,Z3956⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4058,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1072,(R u98 Z1936 98),Z2978⟩,⟨⟨(R Z484 u2 2),Z4161,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1319 82),(R u111 (R u107 Z2197 107) 111),Z3445⟩,⟨Z652,Z1453,(R Z2539 u97 97),Z3898⟩,⟨(R u18 Z885 18),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z293,Z4077,Z293,Z293⟩,(R Z1126 u88 88),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3016⟩,⟨Z529,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u107 Z2253 107),Z3547⟩,⟨Z718,Z1502,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3918⟩,⟨(R u82 Z914 82),Z1752,Z2787,(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4022 u23 23) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z386,(R Z4125 u109 109),Z386,Z386⟩,Z1248,Z2064,Z3194⟩,⟨Z603,Z1407,Z2339,Z3691⟩,⟨Z785,Z1536,Z2673,Z3941⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R Z1046 u23 23),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,(R u34 Z2134 34),Z3317⟩,⟨Z622,Z1437,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3816⟩,⟨(R (R Z825 u79 79) u112 112),Z1620,Z2700,Z3960⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u98 Z1943 98),Z2992⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,(R u82 Z1328 82),(R u111 (R u107 Z2207 107) 111),Z3493⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R u18 Z894 18),(R u34 Z1719 34),Z2756,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,(R (R Z1178 u88 88) u119 119),Z2017,Z3086⟩,⟨Z546,Z1375,Z2265,Z3560⟩,⟨Z722,Z1509,Z2636,(R Z3922 u23 23)⟩,⟨(R Z938 u23 23),(R u107 Z1780 107),Z2794,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u34 Z1800 34),Z2804⟩,⟨⟨Z309,Z4099,Z309,Z309⟩,Z1197,(R u48 Z2026 48),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R Z559 u79 79),(R (R Z1393 u95 95) u123 123),Z2285,Z3635⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1515,(R (R Z2646 u119 119) u123 123),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4029 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z1850,Z2912⟩,⟨⟨(R Z402 u88 88),(R Z4130 u109 109),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1262,(R u107 Z2093 107),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z610,Z1423,Z2354,Z3726⟩,⟨Z791,Z1542,Z2682,Z3946⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1058,(R u34 Z1910 34),Z2965⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R u98 Z2154 98),Z3324⟩,⟨Z633,Z1442,Z2499,Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),Z1644,Z2732,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z275,(R Z4069 u109 109),Z275,Z275⟩,(R u18 Z1094 18),Z1955,Z3001⟩,⟨(R Z510 u66 66),Z1341,(R u48 Z2235 48),Z3505⟩,⟨Z701,Z1490,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),Z2768,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u34 Z1811 34),Z2875⟩,⟨⟨Z329,(R Z4107 u103 103),Z329,Z329⟩,(R Z1203 u23 23),Z2034,Z3113⟩,⟨(R Z588 u140 140),Z1398,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3642⟩,⟨Z777,Z1528,Z2654,Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4033 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),Z1866,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1268,Z2117,Z3222⟩,⟨Z614,Z1427,(R (R Z2377 u109 109) u112 112),Z3773⟩,⟨(R u48 Z795 48),Z1548,Z2692,Z3953⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4053 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,(R u34 Z1918 34),Z2971⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),(R u98 Z2161 98),Z3385⟩,⟨Z639,Z1446,Z2525,Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,(R u82 Z1119 82),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3010⟩,⟨Z517,(R (R Z1362 u31 31) u155 155),(R u48 Z2242 48),Z3525⟩,⟨Z713,(R (R Z1499 u95 95) u125 125),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3915⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),Z2781,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4018 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,(R u98 Z1828 98),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z380,(R Z4111 u103 103),Z380,Z380⟩,Z1239,(R (R Z2059 u103 103) u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨Z596,Z1403,(R u48 Z2331 48),Z3668⟩,⟨(R u48 Z781 48),Z1533,Z2665,Z3938⟩⟩,⟨⟨⟨Z175,(R Z4038 u103 103),Z175,Z175⟩,Z1032,Z1875,Z2947⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z618,Z1432,(R u48 Z2448 48),Z3800⟩,⟨Z815,Z1552,Z2696,Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4059,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,(R u98 Z1937 98),Z2989⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,(R u82 Z1322 82),(R u107 Z2200 107),Z3488⟩,⟨(R (R Z666 u79 79) u109 109),Z1455,Z2541,Z3899⟩,⟨(R u18 Z886 18),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4078,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1167,Z2011,Z3017⟩,⟨(R Z536 u43 43),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u107 Z2257 107),Z3550⟩,⟨Z719,Z1503,Z2623,(R Z3919 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,Z2788,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4024 u23 23) u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u98 Z1838 98),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z388,(R Z4126 u109 109),Z388,Z388⟩,Z1251,Z2070,Z3195⟩,⟨Z604,Z1411,(R u48 Z2341 48),Z3697⟩,⟨(R u48 Z786 48),Z1538,Z2678,Z3942⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z1051,(R (R Z1901 u97 97) u103 103),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1286,(R u98 Z2145 98),Z3318⟩,⟨Z628,Z1438,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3817⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u98 Z1944 98),Z2994⟩,⟨⟨Z498,Z4166,Z498,Z498⟩,(R u82 Z1329 82),(R u111 (R u107 Z2209 107) 111),Z3495⟩,⟨Z671,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨(R u18 Z896 18),(R u34 Z1721 34),Z2757,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z302,Z4091,Z302,Z302⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u48 Z2019 48),Z3087⟩,⟨(R u107 Z547 107),Z1381,Z2269,Z3602⟩,⟨Z723,Z1510,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R Z940 u23 23),(R u107 Z1781 107),Z2795,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u34 Z1801 34),Z2805⟩,⟨⟨Z315,Z4101,Z315,Z315⟩,Z1199,(R u48 Z2028 48),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z565,Z1394,Z2294,Z3637⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1516,Z2647,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),Z1852,Z2920⟩,⟨⟨(R Z403 u88 88),(R Z4131 u109 109),(R Z403 u88 88),(R Z403 u88 88)⟩,Z1264,(R u107 Z2094 107),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z611,Z1424,Z2374,Z3745⟩,⟨(R u48 Z792 48),Z1545,Z2683,Z3947⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4049,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1059,(R u34 Z1911 34),Z2966⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z3325⟩,⟨Z634,Z1443,Z2511,Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1653 u88 88) u95 95),Z2733,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z276,Z4071,Z276,Z276⟩,(R u82 Z1107 82),Z1959,Z3003⟩,⟨(R Z511 u66 66),Z1343,(R u48 Z2236 48),Z3517⟩,⟨Z702,(R (R Z1495 u95 95) u125 125),Z2594,Z3912⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),Z2776,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4015,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z963,(R u34 Z1813 34),Z2878⟩,⟨⟨Z332,(R Z4108 u103 103),Z332,Z332⟩,(R Z1205 u23 23),Z2053,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z590 u140 140),Z1399,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3644⟩,⟨Z778,Z1529,Z2655,Z3935⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,(R u82 Z1012 82),Z1867,(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨(R u1 Z411 1),Z4143,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1271,(R u34 Z2119 34),Z3223⟩,⟨Z615,Z1428,(R (R Z2378 u109 109) u112 112),Z3774⟩,⟨(R u48 Z796 48),Z1549,Z2693,Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4055 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,(R u34 Z1922 34),Z2972⟩,⟨⟨(R u65 Z452 65),Z4159,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),(R u98 Z2163 98),Z3412⟩,⟨Z643,Z1447,(R Z2537 u97 97),Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z288,Z4075,Z288,Z288⟩,(R u82 Z1120 82),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3013⟩,⟨Z518,(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2247 u43 43),Z3545⟩,⟨Z715,Z1500,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3916⟩,⟨(R u82 Z910 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4019 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R u98 Z1829 98),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z381,(R Z4112 u103 103),Z381,Z381⟩,Z1242,(R (R Z2061 u103 103) u112 112),(R Z3123 u128 128)⟩,⟨Z597,Z1404,(R u48 Z2332 48),Z3670⟩,⟨Z783,Z1534,Z2670,Z3939⟩⟩,⟨⟨⟨Z176,(R Z4040 u109 109),Z176,Z176⟩,Z1043,Z1877,Z2948⟩,⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1280,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z619,Z1433,(R u48 Z2450 48),Z3810⟩,⟨Z817,Z1606,Z2697,Z3958⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4060,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u98 Z1938 98),Z2990⟩,⟨⟨Z489,Z4163,Z489,Z489⟩,(R u82 Z1323 82),(R u111 (R u107 Z2201 107) 111),Z3489⟩,⟨(R (R Z667 u79 79) u109 109),Z1464,(R u34 (R u18 Z2551 18) 34),(R Z3900 u23 23)⟩,⟨(R u18 Z887 18),(R u34 (R u1 Z1668 1) 34),Z2753,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4079 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1176 u88 88) u95 95),(R u48 Z2013 48),Z3071⟩,⟨Z541,Z1369,(R u107 Z2258 107),Z3551⟩,⟨Z720,Z1504,Z2624,Z3920⟩,⟨Z917,(R Z1768 u43 43),Z2789,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4026 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z982 18),(R u98 Z1839 98),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨Z397,(R Z4127 u109 109),Z397,Z397⟩,Z1256,Z2083,Z3196⟩,⟨Z605,Z1412,(R u48 Z2343 48),Z3703⟩,⟨(R u48 Z787 48),Z1539,Z2679,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4045,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u98 Z2148 98),Z3319⟩,⟨Z630,Z1439,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3823⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4064,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u98 Z1948 98),Z2995⟩,⟨⟨Z501,Z4167,Z501,Z501⟩,(R u82 Z1331 82),(R u111 (R u107 Z2214 107) 111),Z3496⟩,⟨(R Z694 u142 142),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u98 (R u82 Z2577 82) 98),(R Z3906 u103 103)⟩,⟨(R u18 Z898 18),(R u34 Z1724 34),Z2761,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z304,Z4093,Z304,Z304⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u48 Z2020 48),Z3091⟩,⟨(R u107 Z548 107),(R (R Z1389 u95 95) u123 123),(R Z2275 u112 112),Z3613⟩,⟨Z726,Z1512,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z948,(R u107 Z1792 107),Z2799,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
