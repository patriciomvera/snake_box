import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2577395 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 14027399305) (lf 131957302001868)) (node (node (lf 5301985297) (lf 1876074) (lf 5301985297) (lf 5301985297)) (lf 97318524526737) (lf 132505178595529) (lf 136905573990584)) (node (lf 118207768879251) (lf 101717107859607) (lf 118761685827734) (lf 3244363)) (node (lf 213014) (lf 4094107697) (lf 63229100089443) (lf 10469269532))) (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 96218878664843) (lf 120410416455883) (lf 1085497268139327664)) (node (node (lf 936845490254913672) (lf 136355683172466) (lf 936845490254913672) (lf 936845490254913672)) (lf 32439284424723) (lf 102158438002440724053245970) (lf 3162371)) (node (lf 101715631349911) (lf 3825541145) (lf 103972048106303450790821912) (lf 3211625)) (node (lf 10773348927599370633250) (lf 696397) (lf 57181517660230) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 16107724912) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 14832771277) (lf 16309313747)) (node (lf 12013756563) (lf 8929043885775664726162) (lf 5973385299) (lf 3227941)) (node (lf 1946378251) (lf 33539064487963) (lf 50583642456090) (lf 100065222246416)) (node (lf 56628540203047) (lf 56630687948871) (lf 66528037642313) (lf 1876003))) (node (node (node (lf 112709673787531) (lf 15369683030) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688294) (lf 13960339658) (lf 1103514964915290292)) (node (lf 1237015) (lf 12416622741) (lf 9003002018649834406036) (lf 3326259)) (node (lf 120409073868947) (lf 4094124077) (lf 761941) (lf 10939990040)) (node (lf 8486322021408760414342) (lf 8486430125394151096454) (lf 9150666052578913616040) (lf 117659421818926)))) (node (node (node (node (lf 1597575) (lf 133053121708086) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 62129722695761)) (node (node (lf 647175) (lf 16242221170) (lf 647175) (lf 647175)) (lf 132503030849681) (lf 132505178546321) (lf 1990875)) (node (lf 118209782145171) (lf 101167352135830) (lf 66526426882133) (lf 3260753)) (node (lf 10805772432) (lf 458800) (lf 1035953273856082082) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 783720904639398026) (lf 981896882577490058) (lf 1990771)) (node (lf 3422740499) (lf 92484965266054652776169490) (lf 118211795902611) (lf 3260675)) (node (lf 119307817394325) (lf 101717107974297) (lf 119311441666201) (lf 3309933)) (node (lf 1417385) (lf 1745091) (lf 128108608643239) (lf 12215148598))) (node (node (node (lf 2885902347) (lf 16644595832) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 15906480269) (lf 2007157)) (node (lf 86321931657363) (lf 3825639475) (lf 7852466261) (lf 3162407)) (node (lf 3959644179) (lf 32989308665882) (lf 14832853195) (lf 113259361976336)) (node (lf 88859811084653856798556166) (lf 98530627489893313900199942) (lf 108807751488355205353373736) (lf 1335402))) (node (node (node (lf 95118293082253) (lf 133055269191766) (lf 95118293082253) (lf 95118293082253)) (lf 11745444006) (lf 5436465229) (lf 66528306077753)) (node (lf 3691192343) (lf 16443154581) (lf 48934106488855) (lf 3178821)) (node (lf 981886983818403978) (lf 4094124077) (lf 761885) (lf 10201096216)) (node (lf 3825541159) (lf 5973286983) (lf 59380809154602) (lf 126455514972206)))) (node (node (node (node (lf 1335443) (lf 113262180548666) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 58829979623499) (lf 62129655578704)) (node (node (lf 114910844559501) (lf 131956831289446) (lf 114910844559501) (lf 114910844559501)) (lf 1080961229026328744) (lf 50033618231379) (lf 7852630109)) (node (lf 963870386017198226) (lf 1515577) (lf 66526426882121) (lf 3342675)) (node (lf 417827) (lf 680003) (lf 860261) (lf 117658213859356))) (node (node (node (lf 891803995751907463) (lf 1876035) (lf 891803995751907463) (lf 891803995751907463)) (lf 3288703019) (lf 6241755211) (lf 63228563054643)) (node (lf 5570453523) (lf 100617462112403) (lf 120410953375891) (lf 3350935)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 1117012018962530504) (lf 3252619)) (node (lf 1876141) (lf 1745101) (lf 127558852591782) (lf 1335363))) (node (node (node (lf 11476770955) (lf 15369617486) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 5436465227) (lf 7852679253)) (node (lf 117108525670547) (lf 7852204085) (lf 16443416787) (lf 3244331)) (node (lf 6107389979) (lf 12685107371) (lf 1810525) (lf 15369109520)) (node (lf 100616656707719) (lf 127007486189767) (lf 136904835915977) (lf 16241680498))) (node (node (node (lf 918828891648401546) (lf 126458467762266) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719377) (lf 7583965261) (lf 66528238960696)) (node (lf 5838659603) (lf 31339772796951) (lf 47834259308566) (lf 3293509)) (node (lf 103914386186389) (lf 499757) (lf 121510666338460) (lf 119856968712216)) (node (lf 3288670217) (lf 7047159881) (lf 62129722712141) (lf 136351119769646)))) (node (node (node (node (lf 73735) (lf 15369453626) (lf 73735) (lf 73735)) (lf 90067113590792198824411146) (lf 58829979607051) (lf 132507057856689)) (node (node (lf 792721505079361672) (lf 16241279082) (lf 792721505079361672) (lf 792721505079361672)) (lf 1466419) (lf 50033618214931) (lf 7785513052)) (node (lf 48932092846103) (lf 8120639543) (lf 8120901705) (lf 3162467)) (node (lf 1466531) (lf 1728707) (lf 1908965) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 14027432139) (lf 63228495937586)) (node (lf 14161191059) (lf 133603213631667) (lf 8929188018558074372242) (lf 3244315)) (node (lf 7969822190145161576584) (lf 1116994424628740264) (lf 51133398278219) (lf 85771570872336)) (node (lf 30239724216359) (lf 47834058006599) (lf 62129454243913) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 3154468903) (lf 114912858300615) (lf 136905641320661)) (node (lf 117110136316053) (lf 12685058227) (lf 14564368533) (lf 3211569)) (node (lf 120407060603027) (lf 12550758555) (lf 6241869853) (lf 133050571571216)) (node (lf 127005338427527) (lf 118211393151111) (lf 136904835670185) (lf 102266258800686))) (node (node (node (lf 139271) (lf 136354072559706) (lf 139271) (lf 139271)) (lf 3288670225) (lf 7583965201) (lf 136905641107641)) (node (lf 5838921751) (lf 30790016876566) (lf 118211661586583) (lf 3293511)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 753752) (lf 10201415704)) (node (lf 12416524455) (lf 15638012103) (lf 7584194637) (lf 113261912113206))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 15638143177) (lf 131957302001836)) (node (node (lf 385035) (lf 16107044965) (lf 385035) (lf 385035)) (lf 132503030849709) (lf 114912858284177) (lf 1121530463204868280)) (node (lf 100615582834823) (lf 100617327796375) (lf 118211594469526) (lf 3342667)) (node (lf 88521223381137) (lf 4026990640) (lf 106993846205060452603936802) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 113813212455051) (lf 132506990543024)) (node (lf 7674638256168252833928) (lf 63225878470707) (lf 102158438020455122562727954) (lf 3187075)) (node (lf 119307817394327) (lf 8120639529) (lf 136903762043093) (lf 3309929)) (node (lf 1384611) (lf 11953940565911115726914) (lf 57181517660198) (lf 11677319203))) (node (node (node (lf 221195) (lf 16241279043) (lf 221195) (lf 221195)) (lf 12685025453) (lf 15906513101) (lf 16309313715)) (node (lf 14161240211) (lf 8929061900174174208146) (lf 6241820755) (lf 3260709)) (node (lf 3959660571) (lf 33539064422427) (lf 50583642390554) (lf 102264245534736)) (node (lf 56628003266567) (lf 47834057990151) (lf 66528037642281) (lf 15435874339))) (node (node (node (lf 95118293049483) (lf 126458199326806) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688294) (lf 13960339654) (lf 1117027413064843444)) (node (lf 1677910035) (lf 16443187381) (lf 1761367) (lf 3211577)) (node (lf 120409073868939) (lf 4094124061) (lf 6241820701) (lf 95667712540696)) (node (lf 8486322024707295297670) (lf 8486466154191170060422) (lf 59930565173323) (lf 119858445107246)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 1663051) (lf 62129722695729)) (node (node (lf 647215) (lf 16643981413) (lf 647215) (lf 647215)) (lf 132503030833297) (lf 941365585509941392) (lf 1990843)) (node (lf 118209782145159) (lf 828762948696850582) (lf 5973401673) (lf 3162451)) (node (lf 1335331) (lf 1597507) (lf 1089996469384528034) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 837764100167843978) (lf 981897982089117834) (lf 64329148555347)) (node (lf 5570224147) (lf 92487031301390908245950482) (lf 133605361361107) (lf 3285391)) (node (lf 119307280490633) (lf 136901614297269) (lf 136903762043033) (lf 3285391)) (node (lf 1482921) (lf 1679561) (lf 128108608413863) (lf 12482723875))) (node (node (node (lf 5033385995) (lf 117661569302606) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 8707854109071898132620) (lf 8121131123)) (node (lf 99516071190675) (lf 4094074931) (lf 7852499029) (lf 3260711)) (node (lf 6107127827) (lf 32989308600346) (lf 14698569931) (lf 117657408552976)) (node (lf 88859811120682653817520134) (lf 98531217785703672605851654) (lf 136905372803303) (lf 16107044899))) (node (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 5436465225) (lf 66528305946681)) (node (lf 5838675991) (lf 9002857885867424759956) (lf 48384350765126) (lf 3195205)) (node (lf 981886983751221386) (lf 4094124061) (lf 121510733455517) (lf 13087473688)) (node (lf 2751782921) (lf 7047028807) (lf 58830449360938) (lf 11677810734)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 58829979639883) (lf 62129655578672)) (node (node (lf 114909770817673) (lf 133056342933606) (lf 114909770817673) (lf 114909770817673)) (lf 1080961229026328720) (lf 63227757764691) (lf 7852630077)) (node (lf 963870386017198214) (lf 3825655861) (lf 66526426882073) (lf 3178841)) (node (lf 811043) (lf 811075) (lf 893029) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 1597541) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 6241787981) (lf 63779392733266)) (node (lf 10134659219) (lf 133602945179827) (lf 133605092909203) (lf 3162383)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 977398781112287384) (lf 3187075)) (node (lf 1876149) (lf 1876181) (lf 127008761233574) (lf 1597603))) (node (node (node (lf 13624254603) (lf 126457662455886) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 5436465223) (lf 7852679221)) (node (lf 117110136283283) (lf 4094074901) (lf 14295916693) (lf 3309867)) (node (lf 50031738707979) (lf 102816351084699) (lf 6241869909) (lf 126453501706256)) (node (lf 127005875314855) (lf 113812943986823) (lf 136904835915945) (lf 16643981347))) (node (node (node (lf 918828892453707914) (lf 14630600794) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703087) (lf 5436448785) (lf 66528238829624)) (node (lf 47832446984211) (lf 31339772698647) (lf 119311441748167) (lf 3342661)) (node (lf 6936696433977169445004) (lf 499741) (lf 121510666272924) (lf 10201374744)) (node (lf 7046832169) (lf 3837319128084159971336) (lf 62129722712109) (lf 102266795671606)))) (node (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (lf 90068884478223274941366282) (lf 99739700883462732043010058) (lf 132506789224625)) (node (node (lf 936836693155217544) (lf 16643981418) (lf 936836693155217544) (lf 936836693155217544)) (lf 32439284441139) (lf 63227757748243) (lf 7785513020)) (node (lf 396347555212083220) (lf 66524279136297) (lf 5973286937) (lf 3309923)) (node (lf 1859747) (lf 1859779) (lf 1941733) (lf 10469851164))) (node (node (node (lf 110511187435657) (lf 868419) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 14832738507) (lf 16443662563)) (node (lf 10403111059) (lf 133602945163411) (lf 8929206032956583854226) (lf 3326235)) (node (lf 7969822190145161560200) (lf 1116994424494424216) (lf 51133398278171) (lf 9663963152)) (node (lf 56628003282983) (lf 56630151028807) (lf 62129454243881) (lf 14362632278))) (node (node (node (lf 909820593553113227) (lf 136353267253326) (lf 909820593553113227) (lf 909820593553113227)) (lf 26391433527334) (lf 114363102478534) (lf 136905641320629)) (node (lf 117110136348821) (lf 12148170901) (lf 16443482325) (lf 3162419)) (node (lf 102814874558603) (lf 846779546229620890) (lf 6241869909) (lf 136349106503696)) (node (lf 127005875298439) (lf 127007486173319) (lf 9150666052579048063176) (lf 11677491246))) (node (node (node (lf 5301739527) (lf 15435874405) (lf 5301739527) (lf 5301739527)) (lf 7583703081) (lf 101553901283135817486237712) (lf 136904835801273)) (node (lf 47832446984199) (lf 30239925518358) (lf 118761685926086) (lf 3342663)) (node (lf 8117414155484147122316) (lf 103916332548252) (lf 753744) (lf 131951596797976)) (node (lf 11342766217) (lf 13490512009) (lf 7584194605) (lf 117659958689846))))) (node (node (node (node (node (lf 1204359) (lf 12214681654) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 14564270217) (lf 130307430383788)) (node (node (lf 647179) (lf 16108003440) (lf 647179) (lf 647179)) (lf 97318524493969) (lf 132505178595473) (lf 136904768684216)) (node (lf 118207768879239) (lf 828762948696850582) (lf 1777753) (lf 3178833)) (node (lf 10805805208) (lf 491576) (lf 106994141352965631956762658) (lf 95667980976156))) (node (node (node (lf 4765048839) (lf 13825065027) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 120410416439435) (lf 132506722107568)) (node (lf 1204243) (lf 63225610002451) (lf 120410953392339) (lf 3195139)) (node (lf 101715094462601) (lf 8120639513) (lf 119311441764505) (lf 3342697)) (node (lf 1417379) (lf 1646787) (lf 57181517430822) (lf 11678277678))) (node (node (node (lf 352267) (lf 16241942642) (lf 352267) (lf 352267)) (lf 11879686285) (lf 15906611405) (lf 133605898215603)) (node (lf 14161436819) (lf 8929061901273685835922) (lf 7852433491) (lf 3309861)) (node (lf 6107144219) (lf 32439015923739) (lf 50033282596890) (lf 9664225296)) (node (lf 56628540137479) (lf 56630151012359) (lf 108807456308923179341512744) (lf 15436374118))) (node (node (node (lf 112710479093899) (lf 14362165334) (lf 112710479093899) (lf 112710479093899)) (lf 11812593834) (lf 13893189830) (lf 2039929)) (node (lf 47830433718291) (lf 12685058197) (lf 48934106587207) (lf 3277113)) (node (lf 981870491076804746) (lf 499771) (lf 761933) (lf 100065759117336)) (node (lf 1384489) (lf 1646665) (lf 59380809351242) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 12482797626) (lf 1335435) (lf 1335435)) (lf 32438747504683) (lf 50033081294923) (lf 62129722499121)) (node (node (lf 9961593105863934033926) (lf 16644874360) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 132503030800529) (lf 1080978823225868432) (lf 1794235)) (node (lf 819738705199775878) (lf 101167352037526) (lf 8120901719) (lf 3277139)) (node (lf 319523) (lf 581699) (lf 1876069) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 14630469699) (lf 13355901063) (lf 13355901063)) (lf 837765199679471754) (lf 1679437) (lf 64329148555315)) (node (lf 3422773267) (lf 92487031319405306755432466) (lf 120410819158163) (lf 3293443)) (node (lf 119309428007061) (lf 101717107875993) (lf 136903762026649) (lf 3309941)) (node (lf 1876137) (lf 1745097) (lf 127558852821190) (lf 12483584058))) (node (node (node (lf 5033517067) (lf 119860592590926) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 1695823) (lf 66528306159701)) (node (lf 117108257235091) (lf 7852171315) (lf 14564368595) (lf 3309863)) (node (lf 3959644171) (lf 32438948806682) (lf 14698504347) (lf 119856431841296)) (node (lf 100617059377319) (lf 98531217821732469624815622) (lf 132506789404873) (lf 16107462768))) (node (node (node (lf 112711552868493) (lf 14630559834) (lf 112711552868493) (lf 112711552868493)) (lf 3288719405) (lf 7583965263) (lf 66527500640313)) (node (lf 47832447000599) (lf 1499191) (lf 48384350765078) (lf 3227973)) (node (lf 1286173) (lf 499765) (lf 121510733389981) (lf 113259898847256)) (node (lf 7046766631) (lf 5973352521) (lf 1941613) (lf 131953073193006)))) (node (node (node (node (lf 873787397950750854) (lf 119859250413626) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026554891) (lf 50033081278475) (lf 62129655382064)) (node (node (lf 114910844559497) (lf 136354877866086) (lf 114910844559497) (lf 114910844559497)) (lf 1080961229026295952) (lf 63228026200147) (lf 7852499005)) (node (lf 963870385950048390) (lf 3825655849) (lf 8120901717) (lf 3211609)) (node (lf 1368227) (lf 1630403) (lf 958565) (lf 10469810204))) (node (node (node (lf 92919001325703) (lf 1876163) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 7315529805) (lf 63779392733234)) (node (lf 10403094675) (lf 102816485367955) (lf 8929206034056162730178) (lf 3244303)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 1117012018828214424) (lf 3219847)) (node (lf 1026919682631073954) (lf 1026937276964864194) (lf 1908841) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 13825294414) (lf 11476885643) (lf 11476885643)) (lf 3288719403) (lf 5302214727) (lf 8121131061)) (node (lf 99516339658901) (lf 7852236853) (lf 14832836821) (lf 3326251)) (node (lf 85232590957988797898440714) (lf 12550824107) (lf 6241869901) (lf 9664544784)) (node (lf 100617059360903) (lf 127008023060679) (lf 136905372803273) (lf 16644333688))) (node (node (node (lf 918828892453732493) (lf 131956025983066) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288702993) (lf 7583965257) (lf 66527433523256)) (node (lf 3691175943) (lf 30790016974886) (lf 119311441748119) (lf 3162439)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 6241853521) (lf 15369175064)) (node (lf 7046897705) (lf 14027399367) (lf 7315742797) (lf 12214362166)))) (node (node (node (node (lf 319495) (lf 12483117114) (lf 319495) (lf 319495)) (lf 90068884532266470469812234) (lf 99740291179273090748661770) (lf 132506990739664)) (node (node (lf 936845489248239752) (lf 133057014022256) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225610018867) (lf 63228026183699) (lf 7785381948)) (node (lf 396347555212083208) (lf 3825639449) (lf 8120901657) (lf 3342691)) (node (lf 335907) (lf 630857) (lf 2007269) (lf 131951865233436))) (node (node (node (lf 900812294115631238) (lf 1597546) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 15906480331) (lf 134706483716307)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 8929206034056095482002) (lf 3178789)) (node (lf 1269787) (lf 1531963) (lf 51133398212635) (lf 10939924496)) (node (lf 56628540153895) (lf 56630687899719) (lf 66527500755017) (lf 14630469667))) (node (node (node (lf 86321394720907) (lf 119861129461846) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 114363102478534) (lf 136905641074869)) (node (lf 954862087250813074) (lf 16443154611) (lf 14832803989) (lf 3277107)) (node (lf 120407060603019) (lf 1548349) (lf 6241869901) (lf 85772107743256)) (node (lf 6715398561535624495238) (lf 127008023044231) (lf 8855486620552901755048) (lf 13087653934))) (node (node (node (lf 385041) (lf 15436914790) (lf 385041) (lf 385041)) (lf 7583703057) (lf 132505178595533) (lf 136905574121688)) (node (lf 84023517546404981246148614) (lf 101717107957927) (lf 118761685926038) (lf 3162443)) (node (lf 8117414157133615890572) (lf 103916332482716) (lf 720976) (lf 133051108442136)) (node (lf 15637749927) (lf 14564335817) (lf 110016382146554406048989228) (lf 119858981978166))))) (node (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 15638012041) (lf 1974385)) (node (node (lf 385031) (lf 16241279077) (lf 385031) (lf 385031)) (lf 132503030849705) (lf 132505178579089) (lf 1121530463204868280)) (node (lf 118209782161559) (lf 101167352135846) (lf 5973401685) (lf 3244369)) (node (lf 10805805200) (lf 491568) (lf 106994141370980030466244642) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 13826023502) (lf 11208302727) (lf 11208302727)) (lf 837765199746654370) (lf 927853687049044106) (lf 1085497268139327664)) (node (lf 1812111379) (lf 63225878437907) (lf 133605092925651) (lf 3227907)) (node (lf 119307280507017) (lf 94300641405253634983526424) (lf 136903762043081) (lf 3244397)) (node (lf 1482915) (lf 1679555) (lf 56631426072614) (lf 12214255651))) (node (node (node (lf 614411) (lf 16643981379) (lf 614411) (lf 614411)) (lf 15906250925) (lf 14832738445) (lf 1099011914909499570)) (node (lf 7748434236364146507923) (lf 1482805) (lf 6241853525) (lf 3326245)) (node (lf 50031738724379) (lf 32989308665898) (lf 14832853203) (lf 13087408144)) (node (lf 88858040197222780681601030) (lf 56630687883271) (lf 108807751456828358694338600) (lf 868387))) (node (node (node (lf 112711552835723) (lf 131955757547606) (lf 112711552835723) (lf 112711552835723)) (lf 11812593830) (lf 1712209) (lf 66528306077785)) (node (lf 1677910023) (lf 16443220149) (lf 48934106587159) (lf 3350935)) (node (lf 981886983818403986) (lf 4094124085) (lf 6241755165) (lf 102264782405656)) (node (lf 3288670247) (lf 5436416071) (lf 59380809351210) (lf 15369355310)))) (node (node (node (node (lf 1597579) (lf 13087752250) (lf 1597579) (lf 1597579)) (lf 58827026571307) (lf 58829174317131) (lf 62129454063665)) (node (node (lf 1187857) (lf 15435907174) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 1728595) (lf 16242131130)) (node (lf 963853893275631750) (lf 100617260679318) (lf 5973401625) (lf 3293523)) (node (lf 352291) (lf 614467) (lf 827491) (lf 113260167282716))) (node (node (node (lf 13356032135) (lf 14631329882) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 5436448843) (lf 64329148424243)) (node (lf 5570256915) (lf 102816619602099) (lf 133605361377491) (lf 3326211)) (node (lf 119307817394313) (lf 136901614297257) (lf 136903761928345) (lf 3342709)) (node (lf 1482925) (lf 1876169) (lf 127558852821158) (lf 1597475))) (node (node (node (lf 10403029131) (lf 13825253454) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 44535523139655) (lf 66528306159669)) (node (lf 99516339626131) (lf 4094107701) (lf 14832804051) (lf 3162411)) (node (lf 6107127819) (lf 12685107379) (lf 990912328639266970) (lf 9664503824)) (node (lf 127005338443943) (lf 118211393167559) (lf 132506789404841) (lf 16241279011))) (node (node (node (lf 112711552966797) (lf 15369715802) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 5436465169) (lf 66528238960728)) (node (lf 3691175955) (lf 31339772796967) (lf 48384350666774) (lf 3260741)) (node (lf 86322065875085) (lf 4094009373) (lf 121510666338508) (lf 117657945423896)) (node (lf 3825606697) (lf 7047094345) (lf 7584194667) (lf 133052584837166)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 58829174300683) (lf 62129386946608)) (node (node (lf 114910844690577) (lf 16107044970) (lf 114910844690577) (lf 114910844690577)) (lf 1080961228892078224) (lf 63228026216531) (lf 7315628093)) (node (lf 1253401) (lf 3825655833) (lf 5973385241) (lf 3318163)) (node (lf 1400995) (lf 1663171) (lf 1876195) (lf 15369207836))) (node (node (node (lf 110511187370119) (lf 15435874371) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 7315628109) (lf 63779392602162)) (node (lf 12013707411) (lf 102816619585683) (lf 8043744303020015894674) (lf 3211543)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 1794139) (lf 83572547584016)) (node (lf 1368103) (lf 1630279) (lf 66528037642343) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 3288719399) (lf 43985767317574) (lf 112434528969722038816768052)) (node (lf 117108525703317) (lf 12416622771) (lf 16443449557) (lf 3178801)) (node (lf 102814874558611) (lf 12550824091) (lf 761947) (lf 131951059927056)) (node (lf 127005875364007) (lf 127008023109831) (lf 136905372803241) (lf 100067235512366))) (node (node (node (lf 139275) (lf 133055537627226) (lf 139275) (lf 139275)) (lf 7583703085) (lf 5436416017) (lf 136905641238745)) (node (lf 5838659591) (lf 30790016974870) (lf 119311441649815) (lf 3211591)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 6174736464) (lf 126454038577176)) (node (lf 11879653543) (lf 14564270279) (lf 7315742765) (lf 13087719478)))) (node (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 99740291233316286277107722) (lf 132506990739632)) (node (node (lf 936845490254913676) (lf 136355548954736) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225878454323) (lf 102157552558725185994768402) (lf 7248511036)) (node (lf 101715094462613) (lf 8120639541) (lf 66526426767385) (lf 3178857)) (node (lf 368681) (lf 696393) (lf 1892455) (lf 133051376877596))) (node (node (node (lf 900812294652502150) (lf 16107044931) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 13758980237) (lf 134706483585203)) (node (lf 14161207443) (lf 8929061901273753084066) (lf 1744981) (lf 3195173)) (node (lf 1946378259) (lf 33539064487979) (lf 50583642456138) (lf 95667175669776)) (node (lf 30239724199943) (lf 56629748359175) (lf 66527500754985) (lf 14631067738))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688294) (lf 114363102478534) (lf 1117027414004498644)) (node (lf 954862087519248530) (lf 12685090997) (lf 16443416725) (lf 3309875)) (node (lf 120409073885339) (lf 4094124085) (lf 6241869853) (lf 10200834072)) (node (lf 8486285992611741450374) (lf 7896134315035445444742) (lf 9150634525732254580904) (lf 113261375242286))) (node (node (node (lf 647185) (lf 868453) (lf 647185) (lf 647185)) (lf 91882494582086001678942224) (lf 114912858316945) (lf 136905574121656)) (node (lf 100615582834835) (lf 101717107957911) (lf 972895731106496662) (lf 3195211)) (node (lf 221207) (lf 103915929829532) (lf 1859683) (lf 136349643374616)) (node (lf 12416589993) (lf 15638077641) (lf 132507057627309) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e13e82730e7d 0x216c452c46d08ad 0xe4c2d048a7913e 0x64c2d148a9871a) (w 0xff41da48ab831a 0x11941fa8460915b 0x22c628e8776915f 0x14743bd48b38b6e)) (q (w 0x5440c048b5913e 0x22e643c8823116f 0x225245dc47f08c1 0xffc23148b19162) (w 0x22fe29483b4917b 0x206a460c5b70cdd 0x1d4a461c87102a2 0x1b12462c89108f2))) (q (q (w 0xe8c0d086f10e2e 0x23261db8464918f 0x1782465c3110611 0x10e445648cd83fa) (w 0x118a468c463119f 0x120c1da48d38872 0xaec18448d588fe 0x70412d48d781fe)) (q (w 0x236e233846291b3 0x1e7246ec2730711 0xedc23148df86c6 0xe141b1879291c3) (w 0x2346468846491c7 0x15f2472c42508c9 0x204c41188e78a1a 0x15f4336861691d3)))) (q (q (q (w 0xf5c3a948eb8712 0xf5c43848ed8e96 0x1ccc36d48ef90ba 0x68415586bd0db7) (w 0x23ce18c82f491e3 0x23d61fc85ab0bbd 0x198a1c1c3650705 0x9c01f48f785c6)) (q (w 0xfd41fe850091f3 0xf8423e83b491f7 0xa0c13248fd87ea 0x240616b82bc91ff) (w 0x1a12481c1d70b5d 0x1eec00a49058a56 0xcb409849079056 0x5640ae80149213))) (q (q (w 0x242e40787ad102a 0x1efe41787bf0029 0x242c0af815702b6 0x203c3d680149217) (w 0x24361eb845a8f5b 0x59a45fc525117d 0x520b3c1690016 0x9920b4c7f70f52)) (q (w 0xc6443547a98442 0x75c187490f8ff6 0x1fec286880a9223 0x245629586809227) (w 0x68437187350d7d 0x24661988308922f 0x1b0c15686ab0db9 0x21843dd81b48d57))))) (q (q (q (q (w 0x246e37483a28f77 0x1ac60d086b10d8d 0x13f2363c22504d1 0x664187491d8962) (w 0xe64281491f832a 0x75c1334921872a 0x24961eb84629247 0x218a493c6310b4d)) (q (w 0xf8a494c8670b96 0x75c134492b872a 0x11841f18059125b 0xdcc1c343e388c6) (w 0x24c61b9879a925f 0x24ce1ca839b0b65 0xc9a49ac5b70b49 0x5248bc88b122e))) (q (q (w 0x523d2c7a50fba 0x5248fc921123e 0x37a3dbc8270f6e 0x89413240df85b6) (w 0x24e647e8624926f 0x149449dc4a909f9 0x77e0ca81de927b 0x188c30f83ff0bbd)) (q (w 0x16642ce867e927f 0x3fc15b83089283 0xff420186249287 0xff421c848c928b) (w 0x1fc24a3c46308ca 0x12324a4c7e10a1a 0xd2a4a5c3ad0762 0x253e1b5894d8426)))) (q (q (q (w 0x99a4a8c2710711 0xf64231495384d6 0x255e0ff828e92ab 0x18124acc3730d39) (w 0x87c132495b8b36 0x257e39986a092bb 0x25860d080010d7a 0x226a4b1c20f042a)) (q (w 0x1a8400049658632 0xfd449546a18d46 0x259e01684628d47 0x11824b4c64b0c6d) (w 0x8aa351c4650d46 0xc643bf496b847a 0x84c3f8496d862e 0x12041da496f9046))) (q (q (w 0x25ce325869c92e3 0xe224bac1c10b4d 0x90c13249778632 0x7dc1324979847e) (w 0x25f6151834892f7 0x12e24bfc2130bd1 0x1204231498189a2 0x26162c085ea9307)) (q (w 0x1c2a4c3c5ed0c39 0x2626374870b8e66 0x1ba437ec7330df9 0x1d5a4c5c3a30836) (w 0x9cc4c6c7ed04e2 0x228c4c6498f84a2 0x26362f7869e9147 0x11924c8c5ef0c29)))))) (q (q (q (q (q (w 0xbc281499387ae 0x13541da49958056 0x2666017845c932f 0x9924cdc3cf08b5) (w 0x6bc14b499d80aa 0x188c10185de933f 0xf6428149a18c3a 0x269614c830e9347)) (q (w 0x19f434282e30cc1 0x26a614b8266934f 0xa4e14a81a90525 0x118214ac45909f5) (w 0x16d434249ab80ae 0x1a0410285dc935b 0x7e40ef49af8cfa 0x26ce18783091363))) (q (q (w 0x1d863b587610029 0xe8c000895f0dd1 0xa6c15089608dd3 0x68e0d180148ed7) (w 0x257e33e859d134d 0xc3a4dac3ff0769 0x165c2c449b78572 0x26e61fb83de8b13)) (q (w 0x15c62b883b10ae5 0x11922b9c4790af9 0x81434049bb80ae 0x1f43a049bd8cfa) (w 0x6824e0c7d7137f 0x3ac0c046ab8d56 0x271615883089387 0x14fa4e3c64b0ce5)))) (q (q (q (w 0x105437449c98aae 0xfd42d8440d881a 0xdcc1c2441587fe 0x181622286049397) (w 0x27362f583450c71 0xfa4e7c5ef0bc9 0x18924e8c02907f6 0x124437449d38b96)) (q (w 0x16d431249d58932 0xe2433a826b13af 0x5142a149d9864a 0x91c30249db8826) (w 0x6d24eec6250c3a 0x7640e780150442 0x187c2ff83b493bf 0x50c0c049e1928a))) (q (q (w 0x27961eb850293c7 0x9a24f3c5570a85 0x102c230497b92f6 0x1abc373870293d3) (w 0x184220ec001083a 0x18424f5c5b908ea 0x17402d49ed88da 0x74c2e785ae93df)) (q (w 0x27ce235857c93e3 0xc324fac5690af1 0x15e24fbc1d1065a 0x1bcc1d149f98aae) (w 0x27ee07c84ee8de7 0x1fb44fec5b70b41 0x2806233857a93ff 0x13f2501c46708ad))))) (q (q (q (q (w 0x116a502c4fb005a 0x1a0a503c3b708ce 0xcc43404a098662 0x283623087de9417) (w 0x283e50283e109f5 0x2846017802d0619 0x77a509c32f0d09 0x285618383090056)) (q (w 0xc2250bc0f90301 0x7e43424a19817e 0x16ba50dc5d30b5e 0x287e2e98a1d83a6) (w 0xf7a376c6ed0745 0x28862d685af005e 0x16ca511c3db0b65 0x19f2466c5ad119a))) (q (q (w 0x119c4f44a258b96 0x28a62ab857a944f 0x1a14515c1fd0bb9 0x28be324869c945b) (w 0x14d222fc3b708bd 0x14d627d8503020e 0x1722378c6f10745 0x28c62d085a703da)) (q (w 0x147427e81010ec5 0x26241d14a338a0a 0x28d629686809313 0x1fb251bc0f905ed) (w 0x27fc3f44a399182 0x28e651c87e893ff 0x138251dc8db0aed 0x15442bd4a3d81ae)))) (q (q (q (w 0x29062338576947f 0x2292521c3c108ad 0x16d43374a458782 0x29261eb84fa948f) (w 0x23e2525c5cb0c39 0x2dc06f41fb83f6 0x16260cd858881bf 0x772161c1990585)) (q (w 0x6540f141dd832a 0x197e2ce865e83c7 0x198225bc399096d 0x66c2c546618b3a) (w 0xf7e1ca83de8b17 0x12ea160c1990581 0x65c11344bb8732 0x8ae0cb822a844f))) (q (q (w 0x12d2114c1970451 0xe6425c44b58732 0x12f61cc84bc8973 0xb120f0c19503c1) (w 0x166447a42c58332 0xf861ca83e091eb 0xaf215fc199057d 0x167447b42bd8332)) (q (w 0x198e2ce866291ef 0x10a2116c1970459 0xe5c2134429872e 0x10ae1cb842a884f) (w 0x176a467c397119d 0x16642ee45db8b32 0x17862cc85e08bbb 0x180a300c59b0c01))))))) (q (q (q (q (q (q (w 0x16642ef46038b36 0x23e60cc89008bbf 0x25aa480c3991301 0xe544dc496b832e) (w 0x86e0c7821a9303 0xf322e2c5910b89 0xe3c20f43cd871a 0x106e1c7841a883f)) (q (w 0x171a10ec18f0439 0x16442e445c78b22 0x195e2ca86568b93 0xaaa156c1910559) (w 0x64415442ab8322 0x71e0c681c68553 0x128a2fec5930bf9 0xe4424f44a38722))) (q (q (w 0x12861c884a0893f 0x72a10cc18f0431 0x6340e441cb831a 0xf2e1c683ca8393) (w 0x16121e4c38d0791 0x64c2c145858326 0x161e0c985868b07 0x27da49ec1011279)) (q (w 0xe5447e49b98206 0x23c60c888f091fb 0x277a48bc7d3122d 0xe3c20e49df832e) (w 0xf8e00783e2883b 0x10324b1c18f12c5 0xe444ea440d871e 0x24e61ca893893ab)))) (q (q (q (w 0x2356c6ad0001 0x1a9400046af8d5e 0x1a9e35380008d4b 0x682000c6a90001) (w 0x1afc0d046a98d7a 0x1afe36081a08d7b 0x682360c6c30341 0x1bac1d141a18d8a)) (q (w 0xe8e37783a28d87 0x1bd2362c7330e31 0x1ccc35946eb8e66 0x1b2639986c88d67) (w 0x1bfa367c7330d9d 0x1cd435246ef8e6a 0x1af639a86bc8d4b 0x1a9a361c7350d85))) (q (q (w 0x1cc435f46a78e62 0x1bb639886ec8d7f 0x1c22365c72b0d95 0x1cac00046f58e56) (w 0x1b0639586c08003 0x1be21d1c72b0745 0x1c5c38746f98e2e 0x1ab638b86ac8dff)) (q (w 0x1aea378c7170de1 0x1b9c36a46bb8dce 0x1b8637386e08dab 0x52357c6e70d5d) (w 0x69c00a4195832a 0x66e0cd8014834f 0x520c5c18b0029 0x66400a4197832e))))) (q (q (q (q (w 0x6960d280148333 0x52373c7b10029 0x1f4400a47098f8a 0x1c5e3e680148e1f) (w 0x5238cc7830029 0x1f2400a472b8faa 0x5639e80148e63 0x6d2003c0070369)) (q (w 0x440da400d801a 0x6d63d981b48023 0x160a2c2c3930b09 0xe4c2c345838726) (w 0x16162c785848b0f 0x161a2c1c58f0b05 0xe6c2c445878b1e 0x162e2cb858a8e67))) (q (q (w 0x66a39ac1fd11e9 0x1ebc0c5419b8736 0x1b9e1c586e68317 0x1c220dac8350369) (w 0x211438747099072 0x1c5e42087168e1f 0x1caa38cc78d0e31 0x20f4398472b9092)) (q (w 0x563a380148e63 0x1bc21f1c00307c5 0x13c2284c5110a12 0x290a288c54502fe) (w 0x17bc308473d8826 0x6a42ef86248f07 0x19c23c6c95b048e 0x1ec6309869b0702)))) (q (q (q (w 0x1ece00680070331 0xe123e2c42308c1 0x104c29f47c986c6 0x1f4622286228f9b) (w 0x231a3eac3ed118d 0x26ca41ac5bd0b7e 0x17a247ac005017e 0x1ab436f49f78686)) (q (w 0x293621084609487 0x1874312824712b5 0x1fac4e787ec949f 0x294e07886ae94a3) (w 0xdc43584a5581ee 0x296632c8a2494af 0x276a52dc98d0fd9 0x2fc25b49db8abe))) (q (q (w 0x297e0f986b094bb 0x1e92530c6af0e21 0x298e0068011000e 0x1faa532c211118d) (w 0x172c4ee4a5b94b6 0x232e14c88ca93bb 0x1894533c26b070d 0x1fb2535c5cb14d3)) (q (w 0x13420d4a6d8bde 0x29c634487e294df 0x1faa539c49d0819 0x1fb434c8a758bde) (w 0x178c34c4a778c96 0x118a53cc53f0c66 0x1a7253dc0031256 0x157c4ac4a7d8c5e)))))) (q (q (q (q (q (w 0x1bc43914a7f8c96 0x2a0e078840c9503 0x2a162fe86f10e51 0x1c842e24a878476) (w 0x1fc13f4a898d7a 0x231a545c6bd0db2 0xf2a546c5fb0bf2 0x13f2547c6af0df6)) (q (w 0x19243404a91891e 0x13f2549c69d0622 0xd941c34a958602 0x5142af8540952f) (w 0x23d606288f49533 0x5f40bc80b501b9 0x298e3f38a62816b 0xf324c4c9890941))) (q (q (w 0x22437443cd803e 0x2a7623685769537 0x19cc33781f50b89 0x2a862c085e4953f) (w 0xf32551c28b14c5 0x15d436184570dee 0x119c4d04aa58a32 0x185c0f78670954f)) (q (w 0x16dc2c14aa98b86 0xb2c16786350ce2 0x1bc438d8aa90342 0x1a6434e85fb0bf2) (w 0x192c54e85190a2a 0x17bc34c4aa988da 0x155c3258aa91557 0x1f943ed87a30fe2)))) (q (q (q (w 0x13ec05f84ba9553 0x8ec2fe4aad8a02 0x1c9c32586990d3a 0x1f942bd84690dda) (w 0x1fc428a85190fb6 0x1c9e39385fc955f 0xf54558c5cd0b59 0x2ad604486ae9567)) (q (w 0x150c3d187db029e 0x1bcc3e6849d0826 0x1454557857b08d2 0x2aa43ed87e50a32) (w 0x16d44c34aaf8fe2 0x119c325866f0d32 0x1fb43f88aaf0aee 0x41c0ee4aa99552))) (q (q (w 0x2aa62ab8aa8955f 0x128255bc3d50b59 0x150c1d1814b0e1a 0x104c3e6857b08d2) (w 0x14543f587db0fca 0x187255cc5190a1a 0x2ae255dc3f907ea 0x115a554c7f11552)) (q (w 0x2aa42bc43cd879a 0xf0c00d84ee9553 0x2aa62ab8aa89573 0x1aba55ec1070a01) (w 0x11ac23486f3010a 0x6417981c6957f 0xfcc2d2867503d6 0x1b2c1d1846b0b7a))))) (q (q (q (q (w 0x6820f5c7db0fca 0x16f416786f106e2 0x271c337869b03ea 0x7ac38684a30c96) (w 0x1f6c3f285ed0aca 0x13bc05584c30f46 0x115a1f9c3c109d6 0x1aba365c4330862)) (q (w 0x115c39f804700f6 0x1f6c30e84670912 0x1f9c553407b8f46 0x6c3574aa78b3e) (w 0x2a9a560c457008e 0x13ac0558ac100f6 0x1f841e0894909de 0x16f437987db0f46))) (q (q (w 0x128c325866f0b6a 0xfcc36581eb0e1a 0x13ac27784c30156 0x1fc43ed87e50782) (w 0x1ee4a487e11552 0x13ac27780ab0945 0xfce53887ee83d7 0x2a7a553c43d084d)) (q (w 0x27cc561c6c30e42 0x1f941f985650c96 0x252455487f10fb6 0x1ee2b0807b0c0e) (w 0x1fb41f9c46d0af9 0x127a03dc94900f6 0x2b1631a86330162 0xe1a563c15d0f49)))) (q (q (q (w 0xdc434d8ac98472 0x1e8c3f2831f0342 0x115c023841e9597 0x16f43788aca959b) (w 0x271c325866f0b7e 0x15842b287db0fca 0x1f94235846d1586 0x192c2b085650fb6)) (q (w 0x1fc434487ef0afa 0x1e92565caa90fc6 0xd9434d4acf8962 0x2a94569c5e315a3) (w 0x1a343f587d90b02 0x145427187db0fca 0x2b143f1864b0aca 0x1594325891b0e16))) (q (q (w 0x146427187db0fca 0x1ec3f88acb0a2a 0xedc280407b9552 0x1792565c5a1154b) (w 0x1fba218c4370862 0x2aa43f1868900f6 0x2b56358872480f7 0x1a7434683650fb1)) (q (w 0x1a243f7864b0fc6 0x1fc455487e300f6 0x2b140588a6080f7 0x199c0e286330c6a) (w 0x1f5c2d085a70082 0x281408383b70f4a 0x1f6c51984fd09f6 0x145428685050f46)))))))) (q (q (q (q (q (q (q (w 0x2aaa519c51d0ec6 0xfe42d74aa98c96 0x9ac0504ad78b66 0x2b6e1ee850095b3) (w 0x2b7608281010f49 0x150a56fc0f709e1 0x17b431349f793ee 0x2b8e1e084ea95c3)) (q (w 0x1842572c66b0d39 0xf545564ae78bf2 0x16d45704ae9875a 0xeac2e68a4e95c3) (w 0x2bb615c830695d7 0x2bbe2b6856b0769 0x86a535ca0114d5 0x246a578c6bf0da2))) (q (q (w 0x18da579cacd0dfa 0x2a042e34af5854e 0x7cc1f885610aca 0x184430a857b0afa) (w 0x2bde34885e49503 0x269c57cc4f30a9d 0x293c51083b1087a 0x172c2d68aeb0c3a)) (q (w 0x15a42bd4afb8b16 0x16b401781dc95fb 0xb5c1614aff8b5e 0x1fb2580c30f061a) (w 0x1f9c233846d13ba 0xc4428286809607 0xe22582c3850af2 0x13344674b078622)))) (q (q (q (w 0x7fc551848a919f 0x19fa245c61f0c3a 0x3c42784b098622 0x17541da4b0b8936) (w 0x115c2498abe961b 0xf0455c8b0b09d6 0x149c29183b49573 0x2c3e2e885ac957f)) (q (w 0x2b6a55bc5d1156d 0xfdc5104b118216 0x14b41da4b138b5a 0xb74330452f8a5e) (w 0x1f5c198867f0612 0x38407580f90ec6 0x141c0428a9a962b 0x11ac1e08b0b1572))) (q (q (w 0x136c4d34a9b88d2 0x22b255cc5cb144a 0x269a456c4d50882 0x2a5258bc3ad0baa) (w 0x1a142d78aff094a 0x2c5c50d89a71442 0x1f945404a958b96 0x2c662cf86650fb6)) (q (w 0xe12567cacf09f5 0x11b458c4b1b86ca 0x1f9c2268a950fda 0x1fb42f7807b0fba) (w 0x11343f387dd152a 0x5645634b1d80f6 0x15f43c2846715f6 0x11343f385790ad2))))) (q (q (q (q (w 0x162c2e585ad07ba 0x172c589807b0fba 0x2c74282807b089a 0x1e163f587dd0b16) (w 0x1fb423685ef1501 0x1f6c3f2859f0f0a 0x1e163f5807b0cca 0x60405680850d41)) (q (w 0x179c19f869a958f 0x192424586350bda 0x19f434283b10cba 0x1f9c58b87ef134e) (w 0x60422a89cc95f7 0x140424780e10b02 0xedc1e087e109f6 0x1f6457d85b50b42))) (q (q (w 0x160403d844d0d1a 0x1fac3f787850fd2 0x194c14f8634939b 0x1f9436a86b10432) (w 0x194434c4afb8f46 0x16ec57d86f30ac2 0x179c30886150462 0x17bc20b840f13d6)) (q (w 0x1f943f68a5108da 0x2bee3f585810fb6 0xf042278af71589 0x1c8c3858af79462) (w 0x11a42b086f11236 0x16042be857908d6 0x2bec30389cd0a0a 0x1f6c3f287850fd2)))) (q (q (q (w 0x1f8c3f7807b0cca 0x2a6c22b47858fd6 0x1ab436649cd8782 0x105c0f68021038e) (w 0x169c58589fb09de 0x1f941e089cd0b42 0x71e2c087a30fb6 0x2a543f685ef1631)) (q (w 0x1ec22687e71606 0x7b63f587dd0b16 0x141c37887231461 0x27340e3840f0a16) (w 0x1e8c3ed87e50782 0x38456341c78b02 0x246c1db83c50a02 0x16d4216846b0b42))) (q (q (w 0x269c1da857b0ca2 0x123c26786330c72 0x71c3f08b17141e 0x1fa42c08afb0c0e) (w 0x1f943f387dd03da 0x199422687a30fb6 0x15443f587ef00f6 0x7b62828578838f)) (q (w 0x1f8c3c28551038e 0x2243578702838f 0xf045858acd010a 0x1aa43678218881f) (w 0x27362c086328f0b 0x42454ac2b7061d 0x2b1e2da85a49537 0xcac3404afb8cfa)))))) (q (q (q (q (q (w 0x13fe24784fe9607 0x1fb458cc46d1451 0x2c7e01c8138963b 0x2c862ee81ab0cc1) (w 0x1e0a591c40b0a89 0x1fac3f68b2588da 0x1242fa86e8964f 0x17ac2f283c50776)) (q (w 0x172c3f485810b42 0x125424e89e7164e 0x1e8c3ed87e50f9a 0x1fac20987ef00f6) (w 0x2ca62da81c70aae 0x17b42f7848b0fd9 0xec4324865d0d32 0x269c33e8685075a))) (q (q (w 0x1fac03d844d0fce 0x122e59481c70aae 0x27e2539c49514e5 0x71c2458b298a0a) (w 0x122e24b8ae2838f 0x2c0a595c4670c45 0x286c57f4b038cb6 0x29ae1b28a6a9437)) (q (w 0x298a596c3fd15d5 0x143c2be4a638bfe 0x2cc61988763165f 0x2cce0e38b2914e1) (w 0x15dc34c8467130d 0x289432489878aae 0x1ec54e87ed0b96 0x2c9a54ec5571666)))) (q (q (q (w 0x2c9e03d85b50b96 0x262423583e908ad 0x17d44f384c1015e 0x1a643f584130f9a) (w 0x1f6c3f2867d0c92 0x2ccc03d81c70c52 0x2a765938a9d0aae 0x1fac3e6848f141d)) (q (w 0x11343ee8b1d0baa 0x1f842ab8b3300f6 0xfa44c44a9d953a 0x2c762bb84570982) (w 0x189c39f81ff1545 0x2bc58e846708de 0x104c3e685f513ce 0x17b458c87ed0fd6))) (q (q (w 0x1a14324865b0d32 0x1f6c3f28a9d0cfa 0x2ccc03d81c70c52 0x7437446278aae) (w 0x126423584690086 0x1f3439e89e70922 0x16943f585570826 0x16d459387e90782)) (q (w 0x12463d187db0fca 0x1ee599867d00f5 0x261c30e84e51405 0x1fb42ab86990bda) (w 0x1fac20987cd0bde 0x155c03d86490d32 0x71c53886270922 0x71e2ea8a4e80f7))))) (q (q (q (q (w 0x283222fc40b08bd 0xf5c2d6449180f6 0x1cf6026898a8c4f 0xedc3f485810b41) (w 0x261e22d890d0e7f 0x123c524873f09f5 0x261c20589c90e7f 0x16d403d87df0fd6)) (q (w 0x1974340498b8fde 0x9fc35e86d893cf 0x187453a87ec8db3 0x19f432486990bda) (w 0x1cfc29f498b9316 0x119239fc9870816 0x119c5144a038816 0x262e0f6898b141b))) (q (q (w 0x29c62eb85cb03bd 0x16d42e587830fd9 0x1a145988a1a94eb 0xf1c2d04a7594ea) (w 0x2b433e86a10b6a 0x160431986390c92 0x2a7453a87e8953b 0x104448d849108ce)) (q (w 0x1f943ee87eb0b16 0x141c28587a30fb6 0x1504025840b13f2 0x2a8e3f784970a7e) (w 0x1f8258ec06902e5 0x262e0f6898b1546 0x16d42108a01130d 0x162c55b8627076a)))) (q (q (q (w 0x1f8452484a50fd6 0x1f7c3f787e70fba 0xd9452d4aa380f6 0xcc450d4b278b96) (w 0x9ec3584a1b8d0a 0x1bcc11b86531663 0x17bc23886130d32 0x16d42e587ed14b6)) (q (w 0x141c28787631436 0x1e8c3ed87e50a16 0x162c2bc87eb14ea 0x7b43f787dd1546) (w 0x29b24c5c98b0fc6 0x19241d88699149e 0x1fac3f3867d134e 0x10941db8ace94db))) (q (q (w 0x25542c089870b42 0x16d447085a09547 0x1ec3ef8a6d159f 0x1fa43f787eb0b02) (w 0x262e0f6898b1402 0x29b632483110d05 0x4da343c6490d0d 0xa6495802d0052)) (q (w 0x2cce03d89250fbd 0x13b427580230795 0xeb41e78aac966b 0x140456e8762966f) (w 0x19ba56ec5050a3a 0x29045994b398c96 0x1d8c0018aae9667 0x141428e8add0a02))))))) (q (q (q (q (q (q (w 0x16cc0fe8b33155f 0x262c3f883d70c4e 0x1ec3ef87dd0b16 0x125c205853e95bb) (w 0x1f8c03d87df08c2 0x192c5234b339482 0x3340634b3b949e 0x108459d8a76967b)) (q (w 0x2ccc03d87df0922 0x252452087ef0fc2 0x29064c587f115ba 0x1b0c01286f70791) (w 0x11d4238864d0b46 0x1fb44ff8a390b6e 0x1fa403d87db0fca 0x29de247850293ff))) (q (q (w 0x26842f689e90bc9 0x2b763f38463079e 0x1ec3ef857713fe 0x138c3f887e90b02) (w 0x1fb42db873e93ff 0x1fbc3f4807b0fbe 0x27fc56e85050fc6 0x1fa42c0807b0fbe)) (q (w 0x2a8a39fc7ef0fe2 0x28cc24786330cce 0x1cfc29b85790a0a 0x1fa42c0807b0fbe) (w 0x1cfe50087ef0fe2 0x17cc30982310bcd 0x168c37881e90342 0x11c4326864f0cea)))) (q (q (q (w 0x1fb451c85b708ea 0x16043d187db0fca 0x13437445f38fd2 0x17b42f285e7085e) (w 0x842da85bd0c3a 0x13bc2d084930936 0x28ec1db85a709d6 0x25242bb84670be6)) (q (w 0x1f6c3f2873f0fc2 0x160403d87df0f46 0x1fbc3f587f10fd2 0x1cfe36186f68be7) (w 0x17ce4c58a410be5 0x168a4c5c2771661 0x23c22dfc5bf037a 0x1cb432b48f18592))) (q (q (w 0xf3c46d49ff8de2 0x28e600f83ca9467 0x249251dc43b132d 0x18ec50d4a419402) (w 0x143c3b18b270cfa 0x1a2c3ec8a410fc2 0x1fc403d87df0a0a 0x132420889fe8ec7)) (q (w 0xd9c4f5869913ee 0x1f8c3f585ef14b6 0x1f9434586890fb2 0x1fa43f686290fb6) (w 0x13244ff47638ec6 0xfe422d4a4185aa 0x12cc08484fc9547 0x1a7c520869895bb))))) (q (q (q (q (w 0x17cc3b185789483 0x1a6433386108ec7 0x119c3f687eb0bde 0x252403d87df124a) (w 0x7c1e44b278cca 0x68437b81e70b4a 0x8dc32a86f10d86 0x1844309869908e2)) (q (w 0x1f943f585ef14b6 0x143428c87a30fb6 0x1fa42db807b0a2a 0x1d8c3f68579164e) (w 0x1d8e21e861c8cab 0x296e23e85cb121a 0x25c2593c43d08c1 0x18f4313497188fa))) (q (q (w 0x2cc62e58a251492 0x13f434082ff0c8d 0x71a599c4a70cb2 0x266a0e3c3b50902) (w 0x7fc531499b8902 0x18743128a4f0cb6 0x298e2e58a250d0a 0x118453d86890851)) (q (w 0x71a59dc1c7075a 0x2b7459987a50f8a 0x2cc43ee85890fce 0x1f7c28289550fe2) (w 0x13044c44b3f80f6 0x1f8c3d2853f014a 0x118420584210846 0x1f6c3f2857b07da)))) (q (q (q (w 0x1f7c4aa84e30c52 0x23e25a0c42d00f6 0x1a04323868b017a 0x129c32c88f989fa) (w 0x1f9c59f8b41038e 0x141459887dd0b12 0x2cfe03d87df0fe2 0x129c32c8b3311f1)) (q (w 0x162459f847d038e 0x1f7c3f387dd1662 0x162628287f100f6 0x1f640a9801d0d5d) (w 0x16943d187db0d16 0x187424c84e50b6a 0x102c21e853f0a86 0x293423086f30fc6))) (q (q (w 0x142c3ed87e5085a 0x2cec3f487e10a0e 0x16243f387dd14c6 0x1ec3ef87f10a0a) (w 0x19542f985791402 0x16260ff862482a7 0x23e61d583b10a61 0x292449284a712e1)) (q (w 0x1242531c7e70fba 0x17b434f89f70816 0x1f9c2bd84671342 0x1fac2bd8a330cca) (w 0x1a2c34487d90fc6 0x124603d87df14c6 0x15e221ec43d0f19 0x293a3c6c6651292)))))) (q (q (q (q (q (w 0x10f44d047638ec6 0x118c1fc8a4e887b 0x1e324fbc4810756 0x19542f981ed0922) (w 0x1214231415382a6 0x17ce36e82a88923 0x16d449284670c21 0x27ac39e46558c4e)) (q (w 0x1f942c08a510bce 0x1fb42f7807b0fb6 0x152c232473d8fd6 0x1ec32a87de8f1b) (w 0x249651c84ee8cab 0x28ce10b80470bd1 0x246c3758a551249 0x15842ba84750de6))) (q (q (w 0x239c54049258aca 0x19543f08a33124a 0x1fb42f7873d0fd2 0x1ec3d187db0fca) (w 0x1a343ec85650ac2 0x54c2ab87e30fd6 0x1cf62e586268cab 0x10842d085b5149d)) (q (w 0x24962318461076e 0x29463f48a398b02 0x1fac2be84670e7a 0x155c3f1858b0caa) (w 0x1f7c3f787dd02a6 0x106c2f24a5580f6 0x17b437e85811466 0x119c30e891b1586)))) (q (q (q (w 0x19bc2be85b507de 0x28ce3f8864b0c0e 0x15843ed87e514aa 0x1fac34687d90aca) (w 0x155c3f1858b0caa 0x1ec3f787dd02a6 0x129414a854e94ab 0x4f4492847d038e)) (q (w 0x16d44c342958302 0x152c1ec89a711fa 0x38427e8501094a 0x1cf43f48581052a) (w 0x1f742c587eb0fce 0xa5603d87df0fde 0x189c2d985cf155d 0x1604562473d87ae))) (q (q (w 0x246c385873d0fd2 0xa543f8864b0a32 0x1f943f08a550a0a 0x15942b085510fb6) (w 0x19543f5807b0fbe 0x54c2ab87e30b16 0x13ba14ac7ef0fba 0x16b41d883b7162a)) (q (w 0x1f742c585cb149e 0x1f9e1f785a08e7b 0x15f4233873d14a1 0x1fbc3f5807b0fbe) (w 0x15843ed87e51466 0x1a343ec807b0aca 0x1f8c2c586550fd6 0xa543ee81530aae))))) (q (q (q (q (w 0x53454e407b8fde 0x28c427284e90302 0x1f9453a87e90b02 0x143428287a30fb6) (w 0x1c8c28584e31292 0x15d4285891b0de2 0x1954303829500f6 0x1a343ec87eb0b16)) (q (w 0x15843ed87e50fba 0x54c2ab87e30aca 0x85c2f5407b8fde 0x1f8c344807a852b) (w 0x288a03dc1530aae 0xf6c2d8415383b6 0xf6c231465583b6 0x1e8e26684ba8e7b))) (q (q (w 0xf5c28080bf1491 0x30c05d89e48fb3 0x1f9618086808fbf 0x1fa62d684031199) (w 0xe223f5c3d1161d 0x25262be86750c1e 0x13b24c3c54b08c1 0x125c2754a33892e)) (q (w 0xaa437086f294a3 0x298e2e585ac94ab 0x19fa53ac4d70cc1 0x51c2a04a8185ce) (w 0x2abe2da8616953b 0x2c3e01580bf0329 0x202a58ac3d90a01 0xb3c0d04b31864a)))) (q (q (q (w 0x10a2599c23b0646 0x99259dc46508fe 0x2d061a58b3f8416 0xf6428084cd11a1) (w 0x170c5464b439346 0x22c3fc4b458b82 0x5240a686ae968f 0xc7c1b683849693)) (q (w 0xe14168869c9697 0x9bc3544b4d86da 0x21c3504b4f84da 0x52c0a786ac96a3) (w 0xd7c18e838496a7 0x9b413781a096ab 0x2d661b1838696af 0x2004008800d02d1))) (q (q (w 0x1fc3fc4b5b800e 0x2d7e144826496bb 0x9a25b0c4cd096d 0x10725b1c97b03c2) (w 0xbc134441d808e 0x99c4b5826896cb 0x2da6214846096cf 0x16ba5b5c28904cd)) (q (w 0x133452e4b6d839e 0x10e621c842894bb 0x7825adc80116b5 0x73c1304b6f83fa) (w 0x5dc124807096e3 0xf441da407182ea 0x2dd60db826896e7 0x269e4d38b21135d))))))))) (q (q (q (q (q (q (q (q (w 0x116a590c4f311a1 0xb7416044818902 0x1c0635f870096ef 0x2de627d8b0f0a01) (w 0x11925bdc61b04c9 0x1e8c2804b7d879e 0x2e0605e819896ff 0x140221cc43908c5)) (q (w 0x1a6a467c463119e 0xfdc1f04b838bee 0x12c45c2c50309fa 0x2e261198960970f) (w 0x153a5c5c27d152d 0x7545b34b8d884e 0x2e460eb830c971f 0x2e4e0cb819504d1))) (q (q (w 0x11841eb805916c5 0xc5c1c44b9588c6 0x16cc0fe81dc972f 0x13342804b998b5a) (w 0x16ca5cdc3d91346 0xf5c5cc4b9d87ae 0x7e41618308973f 0x2e8658081df0356)) (q (w 0x25825bfcb7f0a05 0xf220ddc1c30376 0x12320e1c38d0e7e 0xa8c17a448d8882) (w 0x1664313887c8e7f 0x233c4f24ba38b2e 0x2c82467c3d71326 0x163c4b04b21899a)))) (q (q (q (w 0x102c2f54ba58726 0x100c1fc8500974f 0x2eae32586709753 0x16a5d6c271152d) (w 0x119c30a4baf8416 0x260e1e989829763 0xd1a5d9c5cb0b5d 0x269214dc29b06ce)) (q (w 0xfe449549a5836e 0xfde1fb892a976b 0x1d5a5dbc5810c69 0x2eee42b8bb980fe) (w 0x2ef6408807f0e85 0x2efe045807d0e91 0x1e725e0c0f909d9 0xd1a5e1c81f0286))) (q (q (w 0x1ab43694bc586ca 0x1c3874bc78432 0x8aa5e4c889001a 0x1c3d64bcb847e) (w 0x9825e6c819001a 0x340038197032a 0x445e64bcf836a 0xd6c34582c0979b)) (q (w 0x2f3e0088bce97a3 0xc3a5e9c1d504d1 0x256a5eac1d50206 0x187c3128bd78886) (w 0x2f6e1ed803097b3 0x12da5eecad707bd 0x140425b4bdf899e 0x7fc0fc826697c3))))) (q (q (q (q (w 0x11bc23c885697c7 0x1e8428e875c97cb 0x21e428e877097cf 0x2ea65d485de97d3) (w 0xc3a5f5c41308ad 0x15a43c94bed83aa 0x192c42c4bef8aae 0x2fce325889897e3)) (q (w 0x2dfa5fac64b0eb1 0x2f45e84b7f8d16 0x16044014bf786b6 0x2fee1ac826897f3) (w 0x99a5fec1d904d1 0x162c2d74bff83b2 0xac1334c018d16 0x1a042018a2a9807))) (q (q (w 0xeb45164c058cfe 0x28b6602866109ae 0x7bc16784330fa9 0x1a6c34c8611046e) (w 0x97418347d58c26 0x3026236857a980f 0x9cc605c5b70c25 0x303e2e5861e981b)) (q (w 0xed2608c4130a85 0x141f04c138912 0x178260ac4bb155a 0x305e33d82050806) (w 0x16ba60cc2130bcd 0x1425b4c1b8ba6 0x6bc1be4c1d87be 0x16042d3437b86f6)))) (q (q (q (w 0x307e24b853e86fb 0x1dfa610c3ff0bc1 0x1dba611c50d0a1e 0x3141614c258a3a) (w 0x18fe16e863f184f 0x2dee1ff8b7b0bb9 0x30966118c2510d5 0x241a614c2dd060d)) (q (w 0xfe4507491f923e 0x143c3bc4c2b89f6 0x30be287877c985b 0xc3418380bd0585) (w 0x30ce105825e9863 0x30d6618834f060d 0x80c61bc1fd04cd 0xeac21488ae9873))) (q (q (w 0x30f62eb8bd89877 0xecc2cc85330cf9 0x1fe261fc3af0b3a 0x1ca620c80708da) (w 0x35409d4c4380a6 0x1bcc04186ae988b 0x2d765ae8740988f 0x311629783331889)) (q (w 0x31261d583b10a65 0x2c3a2c5c39b0b15 0x13d452e4b0f8732 0x18162cd860494bb) (w 0x28ea515c5991455 0x443d94a3b872e 0x2fb60858bec8f67 0x2c5a625c52715d1)))))) (q (q (q (q (q (w 0x64c5d243af875e 0x26261c88988962f 0x2e524ffc59513fd 0x63c5e34b958006) (w 0x2c861cc8b20974b 0x30f25e3c9411809 0x6cc6224c058352 0x27860d889e0987b)) (q (w 0x2d12546c5931519 0x245a14b458b22 0x6ee0c681ba9687 0x44a41ac5911069) (w 0x1eca088c111000a 0x149c59b4113836a 0x2cde3468b7e8f67 0x2dfe35386b50119))) (q (q (w 0x2c025e6c8191799 0x16042d14c4583aa 0xbc2d58b6e989b 0x1ce4237878e96df) (w 0x313e1d5895a8e73 0x314613381cd179d 0x99a629c22b04c9 0x16d45ec4c55836e)) (q (w 0x16642cd861e98af 0x313e62785de98b3 0x24aa62dc1d7178d 0x316c1864c5d9876) (w 0x16bc56b85e098bf 0x2b5656a85c698c3 0xc22631c5cb0cfd 0x2282632c67f05ba)))) (q (q (q (w 0x226a633c8930b6e 0x2e4a634c88f0b6e 0x1caa635c00d0022 0x2234003800d0022) (w 0x2f765ee85b298db 0x17aa637c64b10d1 0x11245274c718826 0x87c47f4c738c3a)) (q (w 0x31de203803e98eb 0xd6a039c44900e5 0x31e600580bb0452 0x18ca63dc1070611) (w 0x192c4444c7d892e 0x192c5e44c7f911a 0x1c00680110e56 0x440cd4c7f98fe))) (q (q (w 0x32062cb8007001a 0x44a641c1d718c1 0x440ca4c85855e 0x32262688660990f) (w 0x1e12645c64b1139 0x63c0268c8d8466 0x323e325880a809b 0x2a8a648c0eb1465)) (q (w 0x19c2551c5dd07fe 0x4fc3574c938b6e 0x39c357413f8282 0x32561b9898c8283) (w 0x325e1ba82af06b5 0xae4576802b0611 0x744642830895db 0x262c3794c998056))))) (q (q (q (q (w 0x32760ea82669937 0xff61ff83fd0d09 0x327e15c82af0cc1 0xc22650c15b192d) (w 0x328e15b835b0176 0x2f62652c1cd04cd 0x4241844c4f989e 0x32a60eb8306994f)) (q (w 0x1a12655c05908c1 0x32b633f8a7594ea 0x2812657c2a305ed 0x1d82502caad09a2) (w 0x1c3ba800d0022 0x1c3984cb18eea 0x32ce4408011001a 0x32d60088007032d))) (q (q (w 0x4400680070f6d 0x7043fc4cb790a2 0xac41834cb990a6 0x32f60a187929977) (w 0x21c257fc5cb15fd 0x54465e4cbf8b02 0x33060f08266997b 0x330e07c80e90edd)) (q (w 0x33163f982131009 0x1d9c663c51d0af1 0x331e663877c9993 0x1e22629c00318a5) (w 0x3ac4094ccb828a 0x3ac3fd4ccd8ece 0x52661ccc30eca 0x1c3844ccf801a)))) (q (q (q (w 0x334643e800d0022 0x1d0a5e4c0111791 0xa6450a4cd380fa 0x335e03e875899ab) (w 0xbe266cc07d0eb5 0x1145c44cdb81f2 0x135c47b4b8984b6 0x3376139838691ef)) (q (w 0x86a66fc2a105f5 0x86e1a383490092 0x16540f482d10341 0x404082819699c3) (w 0xccc195810c820b 0x15ba671c00b0006 0x15be0bb817300d6 0x33962ce85990cf9))) (q (q (w 0x27c04d82010521 0x934123809e8403 0x33a62a8817899cf 0x1f84675c07d0e95) (w 0x33be2b086f099db 0x295a678c3250709 0x11c45734a5786da 0x33ce022821c95cf)) (q (w 0x1cba67ac8e10b49 0x33cc12d4cf79316 0x15942b086f299e7 0xb4467b865699f3) (w 0x33ee52b869a99ef 0x33ba67ec51913e5 0x40c1864cef8aca 0x340613987e099ff))))))) (q (q (q (q (q (q (w 0x288a681c6291861 0xfbc3374a2383b2 0x96c00e81ca9a0b 0x8601081c89a0f) (w 0x34262d78c3918c1 0x341a685c157120d 0x2e9a683c6a90d92 0x14645464ba78416)) (q (w 0x2b942bc4d0d8a2a 0x33f43588cf915cb 0xe12687cb4b070a 0x10945874ae595ca) (w 0x344e0c180a09a23 0x128268ac42508c1 0x5343504d178982 0x346e1358a969a33))) (q (q (w 0x1c9a60dc1cf1835 0x9045ec47278d7e 0x17bc2f34d1d981e 0xa1c14187ba9a3f) (w 0xe0c13582649a43 0x349639786569a47 0x1b04328870d093d 0x5240a886350c72)) (q (w 0xd945e283490422 0x34a600e82fa9a4f 0x8440a48b1701ea 0x2f141a48d27042e) (w 0xa8c1b287b910be 0xd2c1058d229a4f 0x602691c15106ca 0x348c695c34905e2)))) (q (q (q (w 0x1fec344885d02a2 0x349c4324d2386ca 0x21a458d83150626 0x348e40987fb1a46) (w 0x682693c1cf04cd 0x11e45144d2d99de 0x34c607a86a09a5f 0x5240a680890d41)) (q (w 0x34d6344885c9a67 0x2a7269bc4711935 0x1b243544a9d8ab2 0x34ee23c86149a73) (w 0x1236457848d08c1 0x2d4269ec5590af5 0x34ac5a78149029a 0x28925a8c385070e))) (q (q (w 0xe1269fc6490a0a 0x350e1b28d418622 0x2d465a883130709 0x2f6434284d713c1) (w 0x20ac433892918c6 0x22c42549e190c6 0x351e1398a969a8b 0x1ee442f882916a1)) (q (w 0x204c1b287e10ff6 0xfac2e44b519a46 0xbea2e4c5a30b4e 0x52468c4d2382fe) (w 0x6e46a4c6a91a33 0xa6c6918369037e 0x34c20dcc34d068e 0x14642bb41bf81de))))) (q (q (q (q (w 0x34c610983469a47 0x6842c1864f0c69 0x20c3564d4b8e36 0x83412d4d4d810e) (w 0x184c1f785c6841b 0x353e11b823b0c2a 0x1d2a6a8cd4d0341 0x2c6c40940818102)) (q (w 0x2b942ab8d349aa7 0x3556409836510d6 0x15f26abccef16ad 0x1ac467c85191a0a) (w 0x25cc54b869b0472 0x1ee442f882906ca 0x31bc434886b1026 0x354c191831f1aaa))) (q (q (w 0x9ac5a04d5390d6 0x21740a88b41952e 0x355640983650d12 0x1c5636187150a41) (w 0x121431185ed0d3d 0x2a5c5d6826b0e96 0x1f8469a83650aae 0x219a69ac8131aaa)) (q (w 0x1f844098d351a8e 0x17fc5864d359aaa 0x304a586c6230c4a 0x35665868c13890e) (w 0x35543f08d351a89 0xa3414587ba9a6b 0xd1c05688f09aab 0x346c40948f18696)))) (q (q (q (w 0x28be5178b049ab7 0x107c1dd846b08ad 0x1c8a20fc7030de6 0x168c2e483eb19de) (w 0x28bc62a858106fa 0x2a5c18881ef13c2 0x20a44328d5b070a 0x1994409836510be)) (q (w 0x1f8469a88691aa6 0x350c4094a2f8c0e 0x262c14f821a960b 0x2a5c409421b8daa) (w 0x35762c08d1e9ab7 0x9940eb820b10c6 0x21946ad826b04ce 0x2d443f08a2f10ce))) (q (q (w 0x34c2517cd3510d2 0x30144f0859f19aa 0x219c5828a9704d6 0x9445a88d5306ca) (w 0x351c517881310ca 0x28b24f0ca2f1026 0x18e2517cbc705ba 0x3fc4834b058b02)) (q (w 0x28761028a1c99ab 0x12262e684890c49 0x185a69ac18302f1 0x1c942e44d538b6e) (w 0x9ac4914d5b8d62 0x16841f4866e9abf 0x358e6a68b569ac3 0x17a26b2c1cd1861)))))) (q (q (q (q (q (w 0x192c3cf49e993d2 0x35a618c87869acf 0xab26b5c49712d1 0x155c43c4d6d9486) (w 0x35c6140895c9adf 0x1ae635386b902a9 0x35ce5ad85d7100d 0x35d61c6839109e1)) (q (w 0x95c6bbc26700f5 0x35b26bcc26b036e 0xe226b6c191015a 0x35f618a8d7b84f2) (w 0x1e3a6bfc05102f5 0xc4c3544d8186e6 0x21404486b89b07 0x92c1218c0e9b0b))) (q (q (w 0xee428584ee9b0f 0x362e03e87569b13 0x363640185cb100d 0x1d5a6c7c4070079) (w 0x1d265f2874908da 0x216a6c8c08b10b1 0x136c64f4d938116 0x365e237884c9b2b)) (q (w 0x36662bc857d0aae 0x18926cdc5570d39 0x367624285d7051a 0x25b64b68b310ec9) (w 0x32d2598c2851949 0x1a0265ac1b5001a 0x139c2a04d9f8666 0x44006816489cf)))) (q (q (q (w 0x10bc0438c4682cb 0x15042a1849d0982 0x15642bd857907da 0xa340894c47828a) (w 0x311c4504da18516 0x211c44587d30f42 0x20ec3e38c469b47 0x369644c879b10fe)) (q (w 0x139e2bc84e70301 0x15e40c0853b09d9 0x36a623886e89b4f 0x1d025e4c8891791) (w 0x9c46d5c75b0632 0x2a9a138c387070a 0x6541834aa780b2 0x36be2ab874c9b5b))) (q (q (w 0x1e726d8c4df01bd 0x51443a4db386e6 0x158c3794db58f3a 0xdcc4b945638ace) (w 0x36de0a884e68acf 0x1ea6dcc08b1021 0x1b8c1934dbb8116 0x36f60e98c308dc7)) (q (w 0x7aa6dfc4670af9 0x9541a54dc187ce 0x5441b28a971b87 0x16542c8866e9b8b) (w 0x37262e586849b8f 0x372e42e80f90ff9 0x2a1a6e6c14b0dd1 0x2a1e34c869d086a))))) (q (q (q (q (w 0x373e1cd83950b59 0x139c2bd814b1b51 0x15f26d4c5070a16 0x374e2858dd188ea) (w 0x150a6eac3e90795 0x375e2aa857b085e 0x1ee442e8c470f21 0x3766434882910be)) (q (w 0xcc08181db17b5 0x342e0ad8d0a97b7 0x333a6edca5719f1 0x1fca667c0070022) (w 0x1ac0ba4ddd82a2 0x36b60cc8dac9bbf 0x3786376870708f5 0x21e46f1c5571b6d))) (q (q (w 0x25be4b7889a9bcb 0x2c7a6f3cb4919f1 0x1adc07e4b1f865a 0x1ade164891681fb) (w 0x25da6f4c3ef13fd 0x1b240e54deb84e6 0xb4434d4ded969e 0x37c664f86809bdf)) (q (w 0x348a6f9c1b704b5 0x29cc2a04d2388d6 0x196c3404a738a86 0xf042d34df58666) (w 0x37e632e8d9e9bef 0x215a6fdc0450d59 0x1eea6fec8550bde 0x35a43d04dff86ea)))) (q (q (q (w 0x1fe418c885a9ad3 0x2d6c18c8c6c9c03 0x1c008871896b7 0x35c09a4e03801a) (w 0x142c4f94e058a5a 0x1c008871693e7 0x20b44634e07801a 0x231a704c86d0f7a)) (q (w 0x382e3e58883107e 0x5d2706c55710e5 0x262124c3790492 0x49e093852f00c2) (w 0x262707c65b18c5 0x36a42bc4e11848e 0x124e24986e89b53 0x384e0a784190a89))) (q (q (w 0x313211ec23d1969 0x22c42b4e158382 0x225c649889a9c2f 0x50c4a74e19911e) (w 0x204270dc8230f42 0x84c44b4e1d9b76 0x3ac6d34e1f903e 0x1c3df4da78a1e)) (q (w 0x381a710c011001a 0x147442d4e07910a 0x21bc7104e238eda 0x389628e88229c43) (w 0x15e2667c751199d 0x38943b34e2797de 0x38a62b487a09c4b 0x1e72715c5690f1d)))))))) (q (q (q (q (q (q (q (w 0x22c7154e2d8ad2 0x38be045884c9c57 0x15ec711846d1169 0x37f434f4e318af2) (w 0x21ac637869c9c67 0x38de04588529c6b 0xc34281802f1709 0x38ee3f485009c73)) (q (w 0x1f43a681510e85 0x108c02d4e3d8302 0x424085819a9c7f 0x390e2318bbe9c83) (w 0x153a722ce1b1135 0x11bc3ac4e4782ba 0x13344b84e4990b2 0xf5c5d184630a02))) (q (q (w 0x392e490859f13ca 0x38ea726c9c71139 0x1e6271dc3d71746 0x24326b3cd671182) (w 0x30845248ae91a22 0x2e8c31387e9119a 0x1fa6630859f07ae 0x11c423a85170de5)) (q (w 0x38ee2cf8e3a9a23 0x227a6dec1ab1b79 0x230443e4e4d9c9a 0x381c6368c8518fe) (w 0x2fd44604c7f855e 0x23163ad88c50eae 0x321a5fac3d70a01 0x321e00681b5000e)))) (q (q (q (w 0x2342727c5b70ce9 0x173c5ec48d1872e 0xb427b89809ca3 0x37ce6f983069303) (w 0x2712468c8d108c9 0x134c06f49c581fe 0x41c63d84fd026a 0x25045168c3081bf)) (q (w 0x394e01781de9863 0x227444b8c8b176d 0x2fce2f78bf29cab 0x1d6a72bc4791321) (w 0x1e4a72cc85b00fe 0x16ba72dc9e3116e 0x380a72ec1d30406 0x34ec44f47978f2e))) (q (q (w 0x15a439c4d3b8eb6 0x219a701c5790afa 0x219272fc77b0a1e 0x143c4094c2d985a) (w 0x143c3c84e618ece 0x192c4604e638eba 0x399e02b86a29ccb 0x26404f8401007d)) (q (w 0x31de1038c768803 0x3382039c24d00e5 0xcac6324ce1831a 0x31e605e8c7898cb) (w 0x2b5249fcc59127d 0x63c3c24ad58b22 0x32360c78c8c8f0b 0x1c9a542c5931509))))) (q (q (q (q (w 0x316449c47278b26 0x67e0cf8d4e9273 0x2c323b5c1910ed5 0x6c46ac4b0d8362) (w 0x28b64a08a2c9a9f 0x49a517c941145d 0xa2c6a74127801e 0x48e09181269a9f)) (q (w 0x215c4298bf11181 0x227c72a8890824f 0x231623c88c49ab3 0x395630985ef0ea9) (w 0x38e2734c2411969 0x153a613c309184e 0x35d44144e39899a 0x204e28688129cd7))) (q (q (w 0x319a2f9c0010be5 0x24fa736c675138e 0x39b47264c4f989e 0x39be4fa87889cdb) (w 0x39c64fc868910e9 0x30de5ec8c37189d 0x962d180250385 0x14d61ca83a90a69)) (q (w 0xf2212fc1cd04bd 0x16e44634e738df6 0x11e46d748c78b76 0x35960d58d649ceb) (w 0x1fa273bca8d0fa9 0x189c5ce8e3b03fa 0x1fa670b87ec83fb 0x1fb642d808b0fe1)))) (q (q (q (w 0x1192548c5051521 0x112a71dc395072e 0x14346364e7980ce 0x14344334e7b8f76) (w 0x204c4114e7d913e 0x39fe32788349027 0x278c2c080e11595 0x14145f3877d0ef2)) (q (w 0x26964d285a69597 0x140424783b70c72 0xadc6534e8189fa 0x3a161db89fc9d07) (w 0x14d2743c21f1969 0x34ea29ac3a50732 0x34ee44f889b0bde 0x3a02462c8c50af9))) (q (q (w 0x39944104e898b02 0x329a745c81f1036 0x16dc5d54e8d8576 0x147445888b50efa) (w 0x42448e4e8f9cda 0x3a4619288dc923b 0x28404e805d0309 0x3a56139825a9d27)) (q (w 0x1dec3bb8e650ef9 0x1a2440a4e97864a 0x1dec1b28cf09d33 0x3a5c7474e9b903e) (w 0x3a7608489b29d2f 0x17bc3ea4e9f856e 0x22a445587730ef2 0x147428a88b1116a)))))) (q (q (q (q (q (w 0x3a3c74b866d0cd6 0x393a747c68b0fab 0x155c4388771064a 0x1f542bc8e9b0d12) (w 0x2d2c4c547d59d1e 0x1da457386f3152e 0x22d445987730ebe 0x147428a85191c4a)) (q (w 0x1c223eace8f0faa 0x2a52459c70f1cca 0x34d245ac9431362 0x359c48589b180ba) (w 0x15e42a889f513f2 0xcf466e88c506ba 0x3fc45a4d3580f6 0x22d469a88b2916b))) (q (q (w 0x1a3443a4d358faa 0x34d4727c9f91acf 0x295c5ab83869a6b 0x39962bc8cf919de) (w 0xe1c747c35d06b5 0x35c41358c7f1d2f 0x49c49b89ab12f6 0x15f446283f308ce)) (q (w 0xc447364127844a 0x34d409388b31286 0x2a32093ce4f0faa 0x247a459c7c71076) (w 0x326c60548c5820e 0x2b9c3e788431126 0x1654333864b17e6 0x1ec24a1c5190a2a)))) (q (q (q (w 0x21942db87b18bde 0x1ec444c4bf390c6 0x33e455447b198ce 0xc441c48e191316) (w 0xe4c2c7829918f6 0x1ec431986370326 0x2fcc08384fd091e 0x14342828b4b1286)) (q (w 0x41c74447b18a32 0x225c24789cc9287 0x227473e810709fa 0x14143d888911916) (w 0x49e34587d5024e 0x2a5c325860d0d35 0xe1a5f9c89306ca 0x6844c58c0b86c2))) (q (q (w 0x230426586f10de6 0x2fcc2db88a91156 0xc7c23884751b8e 0x39b42be85790646) (w 0x20d25f9c1271d16 0x1584337869b1592 0x39b44b9831f0aca 0x322c448883f0f96)) (q (w 0x3a2c5f98365113a 0xd944104ac9824e 0x19ac325838517e7 0xc3c0628b0098cf) (w 0x2b243d887d498ff 0x22741be88968f63 0x31fc0db87b11122 0x41c27e8501076e))))) (q (q (q (q (w 0x2b24282850d13c2 0x3a623d8c1270faa 0x1a247044ac993f2 0x11d413d82771696) (w 0x27e454b85650ac2 0x1ec456485790afa 0x17404f4ac9824e 0x2b247384d358306)) (q (w 0x262c5834ac98f62 0x163c0db86f3061a 0x22ac2d0893515ce 0x22ae5a585b71152) (w 0xd9449ac5571319 0x22ac40d8871111e 0x14041db85190a2a 0x14344f081070a0a))) (q (q (w 0x278408384fd095e 0x1ec456485050a1a 0x1682455c7d5024e 0x366c333869f0bc6) (w 0xd942ab88971392 0x22ac448881f10ea 0x140424784af076e 0x14344f0810709fa)) (q (w 0x49c3d88ac90a0a 0x311c3be41278faa 0x1d7c3b4875d0ee2 0x311c44945e38ee6) (w 0x20dc43d879910e2 0x41c66a47b18f86 0x143427e89e08fab 0x1f543b048ab8a0a)))) (q (q (q (w 0x1acc48d4ac98176 0x389445b8be88d67 0x232573c0e1020e 0x602359c4750d66) (w 0x23143b04c4781c2 0x23160c181728ec3 0x68c0d381170675 0x138c29a87611b5a)) (q (w 0x68400d8dfa99ab 0x179c2058bae9bf7 0x1742f78581139e 0x24bc3d08d3b1136) (w 0x9cc44a868b1142 0x37ca5d7c7f1113e 0x23741ad83110416 0x1cac15b8cdd06ba))) (q (q (w 0x227c3f88273175e 0x227c6a387f0975f 0x2ebe0938baf1046 0x24dc69dc26b125d) (w 0x35c46364df3975e 0x894697875b12f6 0x227c6f987a11942 0x37ce5d78225024e)) (q (w 0x37cc70cc68d10f1 0x9ec5464df3824e 0x130449783730d3e 0x31b420582c70a7e) (w 0x1d6c6b88b3108c2 0x119c23c847510b6 0x15642bc857b1812 0x31a546c8470fa6))))))) (q (q (q (q (q (q (w 0x125c247886b0212 0x102c45080cf0a7e 0x2cc4230868b18da 0x1d6c233885b1ae2) (w 0x155c697857b1812 0xadc44f8a8d0f42 0x49c6f98e190e56 0xb2464d4a8d975e)) (q (w 0x375c1a484750982 0x34f454e83850af2 0xd8c2ac8b59028e 0x2a762dd8916828f) (w 0x11e42b986170232 0x326e05585448233 0x1ad402d86a70816 0x4643ad808d00ba))) (q (q (w 0xc2414c834d0416 0x22e40a880e10036 0x2ebc12882ed089a 0x21e40a387a10082) (w 0xd843e988471116 0xe24188838706be 0x2a34411889f112a 0x154c4634119824e)) (q (w 0x11b460486170aaa 0xd841af811910b6 0x222c42387d3070e 0x2a34411889f112a) (w 0x31b208cc12710f2 0x1ad411086bf058e 0x11340468b3104ca 0x104128888b0fa6)))) (q (q (q (w 0x2a0c52246bf8eb6 0x231e604855313e6 0xf8447d83fb0139 0x141446389e10a02) (w 0x6c35f885b07e6 0x1d6c02e88b901c2 0x9ac13e827704f6 0x21e40a387a10232)) (q (w 0x2ebc44588470fa6 0x227c44a8a8d1046 0x13e42a74119824e 0x160428285511d02) (w 0x228444d857d0af6 0x1184232868908ce 0x49c44a84250d46 0x37bc1c246bf8232))) (q (q (w 0xd942f7898b118f 0x1b2c3798af3152e 0x131c23689f30782 0x379a47dc3f31812) (w 0x6043bf80890a36 0x211c3e980e1020e 0xb6c0bd4a839116 0x1a241848c2705b2)) (q (w 0xd941c283111506 0x1742a8885b1046 0x278454b827d0eb6 0xfcc6048e2911f6) (w 0x46429b86bf10b6 0x225444588470fa6 0x49c5468823113e 0x10060c284008233))))) (q (q (q (q (w 0x311c27e848f0a81 0x54435fc5790a0a 0x1aca541c8791046 0xd8435846b388f2) (w 0x31c15d88a095e7 0x102c2a2848f092e 0x3843bf80c90d46 0x1cac45c8da702a2)) (q (w 0x51c3d0886b0232 0x227c546882310f2 0x49c3e988471116 0x309e56f840c828f) (w 0x291460485070a72 0x216c1f989f30782 0x222c3e98879028e 0x21ac08c872b014a))) (q (q (w 0x51e093889f112a 0x6dc1be86891141 0x118c44d8b67076e 0x22542bd853988ce) (w 0xd24164898a9a5f 0x2d640a18563070a 0x2f2c0bb4d3d86c6 0x9f43ad818304ca)) (q (w 0x1e8454b80c904d6 0x15f4612850b1a7a 0x1f4c69785510a72 0x1cac5d7888b108e) (w 0x2a34411886b0232 0x51c093889f112a 0x14e447d885a8a73 0x1f4c43581470a6e)))) (q (q (q (w 0x227c44a888b108e 0x51e0938a8d1046 0x14e62bc8a910a81 0x18c435885bb0b41) (w 0xd34250836106be 0x11438585450696 0x1bcc48d81c3008e 0x10720e1c4750d66)) (q (w 0x123c74085450b02 0x141456e84fd1142 0x14e42a981c30afa 0x1f4c45b8dd70036) (w 0x138c052888b108e 0xcea0e1c1510212 0x31c0e682e1025a 0x12cc7468add061e))) (q (q (w 0x2a82096c1090576 0x2a5c44d840b0c1a 0x15e42be85510a9e 0x21e425884fd0a0a) (w 0x424128844d0386 0xcee44f812d1142 0x229c1f280890819 0x21e455683b707c2)) (q (w 0x12c42548505098e 0x216c5c283f31812 0x51c084812d0676 0x208c08c872b014a) (w 0x222c3e98baf151a 0x466093889f112a 0x21ac0c080f71b51 0x1afc44588470fa6)))))) (q (q (q (q (q (w 0x58c3d088790ab2 0x4f4093889f02b6 0x1ba20a3c1190082 0x36dc07b80f10aa6) (w 0x1f4c43c8dd71172 0x10409e888b108e 0x1ada19dc8231ba6 0xd241c2827704f6)) (q (w 0x1e844e1836316b2 0x4f4435833b02ba 0x4f435f433b9046 0x227c08c81470676) (w 0x155c093887905da 0x232a19dc12710f2 0x6041c2834901c2 0x208c3d08363081b))) (q (q (w 0x51c19d815d06c7 0x51e08c813d024e 0x1afc19dc4e710d5 0x5843d088790ab2) (w 0x51c395813d02ae 0xaaa20ec119024e 0xd2c1a6849706be 0x1abc02380450a8a)) (q (w 0x154c37886f30dbe 0x374c45c833b01ee 0x211c3e9886b1bae 0x208c052813d1116) (w 0x3044d944e790f2 0x49c0a3872b0176 0x23dc32346b38232 0x1acc12881c28d6f)))) (q (q (q (w 0x21e42738b85089a 0x2ec44a889f05da 0x4640a3872b0186 0x70e093841d1046) (w 0x10740e1815906c5 0x4f409381470e56 0x137c0bd41198232 0x6440c98638824f)) (q (w 0x127421a8a54828f 0xdb453c86990c6a 0x217c4148e3518de 0x155c51481c390d2) (w 0x218c43488650b02 0x27e428685150a32 0x107619e82ed06c7 0x2c452a44e78d16))) (q (q (w 0x19bc31a86330b7a 0x10c45a585610c96 0xbb443985810af2 0x21c4436882d067a) (w 0x139c43b885d0a1a 0x250c3cf44e78d16 0x141428e81450bc6 0x36945f785790d7e)) (q (w 0x1d22f1c07b0f62 0x250c3cd407588fa 0x5143ae87990f3e 0x15e435f85050a3a) (w 0x10f2359c4e717de 0x12142318461079e 0x1dd439b8e230ebb 0x160474081070116))))) (q (q (q (q (w 0x2a1a3d8c07d0a0a 0x20ec706857b0c96 0x147430387b110fe 0x5ea3d8c5190a2a) (w 0x12ec2698377099e 0x26cc27e8b1f190a 0x229e02e81070306 0x2c44487590efa)) (q (w 0x22c445387529173 0x1f445c87b110fa 0x1ec4fc85050a3a 0x1acc273800b0232) (w 0x21f6141800c8f63 0x1dd41348265039a 0x25ec43e48a7820e 0x13f425d83b3126e))) (q (q (w 0x27e4282851d114e 0x3284273800b0232 0x1a2c35987b1044a 0x4643ae8e2e8767) (w 0xecc03e874d10de 0x2fbc2b346b389ce 0x158424f45678f26 0xd7436f89730dfe)) (q (w 0xa64058835b0552 0x192c19e86350c66 0x1ec42c088728f63 0x1f8c11282ed1696) (w 0x139c27188770d66 0xece34583b310e2 0x218c43285810385 0x15ec28685150a32)))) (q (q (q (w 0x33520e1cbef0af2 0x125c58244e79d3e 0xecc273841c8d67 0xe2413589388f63) (w 0x141427e85010952 0x3a0c188810913f2 0x42454a81cd1752 0x4643d8841d19aa)) (q (w 0x399220ec68b0766 0x2d2c33783230b7a 0x29523d8c64b138e 0x158433786350b7a) (w 0x15e4218864b1696 0x21b4416833d05da 0x1f8e4388581014a 0x2fa442e87d51d01))) (q (q (w 0x16043f185050a1a 0x1efc438887710e6 0xece345841d0766 0x1eaa20ec3231af5) (w 0x1f8e0c78191069a 0x14e243ec50d13f1 0x118440848a782a2 0x123c4e487cd0816)) (q (w 0x204c083846709fa 0x27e4664857b0a0a 0x229a45cc81d0aae 0x27844fc855715ce) (w 0x229e1d988b910fa 0x278245cc2871949 0x102c35148cb90fa 0x4b60968cd491ef)))))))))) (q (q (q (q (w 0x19bc34d82391069 0x192c1b28a971696 0x15f42bc84330ac2 0x97e143825e91f7) (w 0x2d2c4b985191aad 0x250e1b287b1152e 0x14642b283231c11 0xe1434d82390a2a)) (q (w 0x2a5c47d8b4b12e6 0x1ef4416864b06ca 0x229c40a887710e2 0x1bfc6e049b38766) (w 0x2d2c1378b571cca 0x15f42bc8a970ac2 0x1ef4436882d0a1a 0x169237fc629102a))) (q (q (w 0x20b441a8e0907ce 0x34d43a64a558f7a 0x99c0db8a5504ea 0x1efa546c26b08ce) (w 0xc8c3b88a8d11ae 0x2d2c1c28cf10622 0x2a5c5f785650ac2 0x235e1b285790afa)) (q (w 0x278428686ff00f6 0x295237fc81510e2 0x9b413788f104a6 0x2a5c5a58561070a) (w 0x15f4219886d06ca 0x21c431482ed0af2 0x19ac677869c94ab 0x2a5c5a5838516ae)))) (q (q (w 0x2954546c51906ca 0x1ef4436882d00f6 0x23f43104a55902a 0x14045d485ed094e) (w 0x19ac573869b1156 0x2a5c1c2850504d6 0x295445c836511ae 0x21c440a89b30dfe)) (w 0x4641d988a710de 0x767 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,10847144907794660253719),(18,17282053281010712182678097677928431687),(20,569517707961641409315949715604),(38,247610677466957843638193053736),(56,544755278406032920444406988938),(57,130302598029450),(58,72845492303143909704466573),(61,1425454),(64,963849490866495535),(90,544757697290793403921059741836),(111,65289927187904618030137497),(126,118477903405421912725274630),(130,7932973744041330139274),(136,117659959230615),(137,1026919683100868776),(140,1117024664419754118),(145,616563056342517056409858875531),(147,74054823978158554413744268),(150,614091709662014411716848337030),(159,15089733908563463725062),(160,123615100178949695544115210),(163,7718191139),(169,1040455772629557383),(178,68916815309192502525001883),(179,119859250954395),(180,819735405792378934),(197,80273610948643),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(207,13282196227155414196269),(208,14905419600110310195234),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(218,107214464712872),(220,247607957310063222529385119778),(221,2089335797133173826439968242941962),(223,14351864157160289263626),(225,337600321797937464841122852576052524826678),(227,75264524628591471295561922),(228,10847144907794660253702),(229,10847144912192706764806),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(245,102158438020457321854566470),(246,1777756),(253,109962371203209),(254,74962330121229603585056975),(256,72543223806133317556904076),(262,265738769448411174),(268,10994520702001000833034),(269,556721062227269493118080473903075984506914),(270,10994736881380184383498),(275,102266259734699),(276,95669055742090),(277,102266125508746),(278,102266259726474),(286,1026919682966642856),(292,544750745893543643508466991252),(303,1085468127255675049),(312,1116992772810178607),(329,131953275027600),(330,481939041164943371),(333,32439284441130),(340,11289668611578937106450),(341,11289920813158069854226),(342,11289920815357093109778),(350,837769598330101906),(351,1089973376620331187),(352,1089971177462849682),(353,1089973376486105234),(354,1089973376620322962),(413,9150548896857067315226),(433,614091407984101412168247230518),(445,12685099164),(446,517972787932479526),(449,3959881776),(465,14794739153262386675778),(471,1121529364297220297),(473,74961887300266249642098809),(484,12027664488512367419398),(485,12027736546106405347334),(486,98531217821736868208263240),(495,963883583378350214),(496,1035941177416278150),(497,64685206127272410331078795),(505,7584022607),(507,1035947225669755014),(510,136903225057464),(512,53198934871697564581855366),(518,100609340956698),(519,19109802629869004883880630917278482466),(522,127007620407462),(525,12175256455500821782538),(526,8120508433),(527,67792777975494571154230079913749659658),(531,113263389532298),(532,119860459298954),(533,119860593516682),(536,58830449516621),(540,981898531844964490),(542,74962293182703809416749256),(559,114363101438023),(576,1085481323207401670),(580,1085494517279621265),(581,4243215057748501389391),(582,1080985420496978064),(584,132505044304017),(585,156546505898354161178027518096747805097990),(591,12470404365078758055954),(592,12470512451469814947858),(593,12470512453668838203410),(602,1089990970954121427),(603,981902380739747986),(604,1089988771796639890),(605,1089990970819895442),(606,1089990970954113170),(627,614087780653118682969928712326),(639,972895730300797011),(644,122408203798455938494070850),(648,409875400350056518),(663,9187505488733100589209),(666,136353871847607),(668,968356389431500826),(689,15052993575241854238749),(691,981870488794849370),(695,539805937133561809179447034001),(696,14832844956),(697,7584022545),(705,194620672491619),(706,194621209362531),(707,194621209395299),(708,1085495067505270953),(709,1982691),(735,544992186337779753),(738,13282160193960348811304),(739,13282196222757367775272),(740,108807751488354105707266086),(749,1117024664621465800),(750,1080992019110232232),(751,1117020816129196200),(752,1117024664621220008),(753,4908912642396165610725073327431771),(761,1338782651207984607975840436797446),(766,13429734148749316948012),(768,16108069068),(769,16108069036),(770,15906611372),(787,1044962122311327951),(799,134704335896755),(810,1044962121035997319),(811,13724918087124272185396),(815,136355885498580),(816,134706416484532),(817,136355885252788),(835,1121523865061097589),(848,14351864145614343323654),(849,1035945575932575878),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,4243233078744281964594),(859,74962366951659658565591218),(860,1825580289944514897476308764278790),(861,3350811),(862,14499591230488700059682),(863,118203674746906),(864,14794739135668052885538),(865,14499591248083033849922),(866,3187043),(867,102816082608267),(868,3186983),(869,51132592922694),(871,3186987),(874,3350827),(876,2271877479334687806636249575604240),(877,3186995),(880,3350835),(881,118479157797546218477649944),(883,80273610948675),(884,2028448957264014187361744988487686),(885,3187015),(886,14647165200672710262850),(887,3219787),(888,14942313105852063088706),(889,15052993570294320398402),(890,3285329),(892,3318087),(894,3187019),(895,4929195051999780401176618367656026),(896,12212194965348715659298),(900,1035908187906162790),(901,3187027),(903,1089951383434608754),(906,2434136767347830231678982132613144),(907,1080944184179867760),(908,702641815480746012),(915,277331515939561726010775109666),(917,1116972981198831736),(920,80273610948714),(921,1884387),(922,136355079839911),(924,927827294809628700),(926,127007553347719),(927,517946396499173414),(932,131955220938833),(942,74962293182703809886544017),(944,64986514970218716728049688),(945,132506722107595),(949,2028404386284037923462673126735878),(961,62129588469840),(962,247605539200129040543652315146),(966,120410684907718),(971,810742502202245148),(977,1089990971155439762),(978,783706608773414958),(980,96768768712843),(982,837749804301860922),(984,299616249924855634644206739490),(985,9187568539678377894089),(987,927821796849270862),(989,963869287847886934),(991,981864992377716826),(994,114363102503051),(996,3959881757),(998,481935743771099215),(1000,1085489020191482032),(1002,6752197464743073595478),(1004,1040450275608486035),(1007,1040449725315375251),(1009,12482535450),(1010,9187577545775973195927),(1011,463924643125338182),(1012,131955221184624),(1013,1121523315976560841),(1014,136353267695736),(1033,1117010367815032890),(1050,2454431560583041301546289728946210),(1086,8120918103),(1105,131953073455153),(1106,62127709175878),(1108,6980165699),(1109,945858186396508249),(1110,1026942225639678146),(1111,13893189833),(1112,1117019161626460249),(1113,34156176271749087689605160),(1114,69520134534379144507187334),(1115,6107389974),(1116,132503433502889),(1117,113813212446865),(1118,128106997817542),(1119,8412692696941886718105),(1120,544999334170386520),(1121,1035947773545725979),(1122,56825306493165181198278796),(1123,7248248885),(1124,13893189703),(1125,117660227412059),(1126,74962256293719262832951494),(1127,1040456872678252694),(1128,1026940026280861894),(1129,113813212455110),(1130,8412670175645416308881),(1132,463901001410535466),(1133,13893156945),(1134,7583760431),(1135,1080949679992578107),(1136,13960339527),(1137,981870486714015800),(1138,120410416398475),(1139,8120885328),(1140,1117010367814959162),(1141,66528037437488),(1142,7637848342013284106256),(1143,8043712770668483002454),(1144,2312442300960211771139970346336296),(1145,66524144877606),(1146,1035943925054292115),(1147,1035945575932018763),(1148,136354006221005),(1149,36574249258398630292185122),(1151,132502896615594),(1152,1103514963975757970),(1153,1044962122311065775),(1154,1121523864993988761),(1155,963850593868234838),(1156,55314591967526261657600136),(1157,707150362641645626),(1158,1040449725382910154),(1159,1117010367546572857),(1160,1040432131183337622),(1161,1117010367546597430),(1162,1121530462063755417),(1163,614054529363309102598229131288),(1164,1121496924475826326),(1165,14315123807345938333762),(1166,986407080079843475),(1167,6752183951195412414550),(1168,14430003350),(1169,127005875372207),(1170,8892317046209499684962),(1171,4243215053349246623782),(1172,9187528005075795230806),(1173,1035945575462789254),(1174,127005875364010),(1175,393245),(1176,10469851197),(1177,15503745190),(1178,62129588363324),(1179,102816149790859),(1180,72846340956976084891861126),(1181,972895731307430035),(1182,118211795427475),(1183,9150670557827942449320),(1184,16711983288),(1185,299616249924855622549109071906),(1186,132505715417264),(1187,1080983221473689744),(1188,66528037503032),(1189,131955691233424),(1190,481918149437284378),(1191,481917598876016666),(1192,3758481425),(1193,11745411121),(1194,118211460325511),(1195,833263249520951440),(1196,7785381917),(1197,15906472108),(1198,102816149790893),(1199,1121529363693240532),(1200,2028404384168011861222355525255174),(1201,2170465435547780508135207559380998),(1202,136346555850807),(1203,114363102060679),(1204,66528171671602),(1205,102266461053066),(1206,136351656902713),(1207,1116994973847191595),(1208,8892357580805304344770),(1209,66528171753532),(1210,463924642386993199),(1211,8120623152),(1212,12685009069),(1213,11745444009),(1214,517946946456313882),(1215,486447588594638895),(1216,119310837670039),(1217,132505044328583),(1218,517972787932512298),(1219,120410684915919),(1220,282280555275775397087943393298),(1221,15089945614031377539106),(1222,62129588371516),(1223,131951059410991),(1224,62129588273200),(1225,127008023109834),(1226,118211594215559),(1227,8412710712439907877058),(1228,936862535503896711),(1229,1085485721589465289),(1230,96768768565387),(1231,1080963428250878096),(1232,74962293209726508034818248),(1233,968389382498336903),(1234,6752183927553227538483),(1235,616567288431679170618536394952),(1236,8855225379884650250384),(1237,114363102093451),(1238,136903694680169),(1239,75264635363109006095352008),(1240,66497856761726133561598091),(1242,8597209675625951494338),(1243,1094477526070509718),(1244,100616656593031),(1245,113812742299787),(1246,136905573990569),(1247,100065222246447),(1248,100067236249654),(1249,5838684185),(1250,828762948898070675),(1251,66528171720760),(1252,6107578442),(1253,458781),(1254,522480785875066962),(1255,62129588420682),(1256,109412682498185),(1257,1121528813870252208),(1258,2028466291749516060052333485178886),(1259,132505111232617),(1260,1085481867526471705),(1261,58829979639837),(1262,9187564043226448634064),(1263,571997214079711165617330774162),(1264,14362820694),(1265,3959660566),(1266,1040449725517127830),(1267,1121515068766748853),(1268,936862529195171882),(1269,62129655570505),(1270,62129655578703),(1271,7453250304037310570635),(1272,1085494518957400233),(1273,5839118409),(1274,720925),(1275,16174932169),(1276,745560),(1277,48384350666807),(1278,544997684231815238),(1279,297140974714950986839901093940),(1280,1712220),(1281,13893156939),(1282,74055635657431192826331271),(1283,113813010128967),(1284,9187577554574280941721),(1285,1121530462130856089),(1286,1712219),(1287,69521204589670402503540930),(1288,109413756493959),(1289,1121523865061089449),(1290,8486331036855090659496),(1291,5838921754),(1292,950360688727310483),(1293,75264192600716640590872729),(1294,1040455771153162409),(1295,1121523315976364201),(1296,70126220951341723301773506),(1297,1040455772629491847),(1298,1121530463808970968),(1299,13892198475),(1300,745552),(1301,1080992019110232231),(1302,75264561576132708304060583),(1303,75264561576132708304052391),(1304,891353100192596835057327996998),(1305,517963990832963606),(1306,1121530461929537689),(1307,47832514355250),(1308,72845861242548222224588903),(1309,1026942225639629000),(1310,73752592536779443454320793),(1311,1810512),(1312,2434171435411844410366175868420162),(1313,11326598117525976858630),(1314,508963388580814922),(1315,128101225758808),(1316,1040450275608510671),(1317,1121528814205984976),(1318,120410483581133),(1319,132506722107596),(1320,517963990832963654),(1321,123615875086320927223398406),(1322,601708380370940841063567269978),(1323,1842027227269890082),(1324,9187573055923462799573),(1325,9187564043225576104141),(1326,119861331779735),(1327,123616539322239865447612450),(1328,12507189738243388162054),(1329,1121528813870399686),(1330,145657470096019569166547312004427082432546),(1331,1450044),(1332,132506722107452),(1333,1121528813869301819),(1334,1121523865060548665),(1335,12175256455500821782571),(1336,9187564044322335940742),(1337,2332724720236450689190755142156294),(1338,9187582063672540201140),(1339,118210788769875),(1340,4280162597887810429010),(1341,8486466158589753491595),(1342,517964540253012019),(1343,66528171745309),(1344,1121523863249158325),(1345,9150566963488687587420),(1346,277331515939597768003812868140),(1347,2353036844632617677339224235900994),(1348,2271889873848535090615370251567138),(1349,2271877487495047783011337424404514),(1350,36573695793013929124683810),(1351,2068998919981883390543564107759622),(1353,1121515060645560377),(1354,842273746773524627),(1355,483376),(1356,6107578397),(1357,968376736504135827),(1358,41208502038291017242015732735114838040),(1359,108807788399861599707005000),(1361,8855486620551492485288),(1362,118761685434439),(1363,130305953980587),(1364,544998784414605404),(1365,63779258589276),(1366,8929206035155875692742),(1367,128100688592944),(1368,1085494518957547718),(1369,1085494518957662409),(1370,15089792472951141056522),(1371,1121523315976626377),(1372,75264561580636860640370904),(1373,132506990485703),(1374,972895730301067417),(1375,9187505488733838868674),(1376,1012659133566734209357168435218),(1377,20106926473090276269509791982956380226),(1378,102158511920029105136517204),(1379,128100017422374),(1380,55314075418151553732362264),(1381,41210976744817846372217732247711080472),(1382,99740291233318485568880710),(1383,1049453076278992994),(1384,7785513019),(1385,522476387291455547),(1386,297137347494716228791800496162),(1387,127008761258150),(1388,936836693155184689),(1389,1040450275608019079),(1390,1094493471136735379),(1391,47834259308551),(1392,1085481871217631337),(1393,463919145969926223),(1394,8120926268),(1395,74961444564899332944486489),(1396,8929264583050610270409),(1397,132506654998729),(1398,1094477526137757831),(1399,8412710713539151020189),(1400,2150183021712667094620374800023562),(1401,123616354679162591376637986),(1402,522480784196984851),(1403,2207046511436774618066400667696992010143156437898893058120),(1404,66499000730108219589451930),(1405,9187577545770603692070),(1406,655389),(1407,75264524642109965081100456),(1408,8929061901822569136274),(1409,1121529912375042229),(1411,1515568),(1412,136905574121529),(1413,63227757641747),(1414,75264524556531677361733805),(1415,116009685147786),(1416,1040450275608289415),(1417,70126220951343373106135234),(1418,972895730904776839),(1419,29922832695026112912244742),(1420,7584047183),(1421,483384),(1422,56825896815999337094086801),(1423,65288746528717261354746001),(1424,1026940026482221263),(1425,111606537797658),(1426,62129588469839),(1427,130306088231117),(1428,1777755),(1429,132506990280785),(1430,132506655072457),(1431,5839126553),(1432,100617059377297),(1433,122105972384090723415695394),(1434,98531217830747915955060808),(1435,968382784086392978),(1436,66528171851864),(1437,8043721782272227156106),(1438,64383048328715367900954771),(1439,11812593707),(1440,96211294445594),(1441,1026938926433222791),(1442,299615645683329272013247643682),(1443,113261911916591),(1444,15089733922307694616582),(1445,991285),(1446,753717),(1447,14315123789751940145186),(1448,117660227911766),(1449,14942272563556993163270),(1450,3959857177),(1451,14905419600110645796898),(1453,9150404814659709632569),(1454,113261912653878),(1455,132502896590993),(1456,981904030141407378),(1457,1035927981598785670),(1458,109413152407687),(1459,102266326794378),(1460,981899081869262986),(1461,132502896558225),(1462,1044962122311000233),(1463,128106460790951),(1464,1040428282691272873),(1465,69823878752919380542677186),(1466,11745443879),(1467,1103514961828012178),(1468,7969961822627082592394),(1469,8597218681173656813736),(1470,118211393175753),(1471,193138595101796551330933850118),(1472,873796744135131270),(1473,63778855551021),(1474,8486470663288824971398),(1475,69521315270132641979064454),(1476,136123914136696357036982884273683326713862),(1477,7583784977),(1478,66499000698578074529382538),(1479,837770147750035591),(1480,1040432681274695830),(1481,873794544776331398),(1482,7933036814229268979851),(1483,3691380761),(1484,8523413684433464967302),(1485,968391031765778567),(1486,1040455773166624934),(1487,69823804979453883109982342),(1488,599232499111764944048062873734),(1489,125908511481958),(1490,163425616307353245215308726278),(1491,111611906711650),(1493,66528171851832),(1494,3959808017),(1496,114906549289008),(1497,1121528813870399654),(1498,1049465171377447046),(1499,522480785875066930),(1500,131951059927119),(1501,131955220938864),(1502,113262181089338),(1503,13825605679),(1504,48384350765111),(1505,1080966175620202523),(1506,3959832618),(1507,9187577558973266985127),(1508,1089970077414260850),(1510,837768498281513018),(1511,8412526042313250930856),(1512,56826413423925238221193362),(1513,100617059385479),(1514,824256600088977543),(1515,15906513068),(1516,132506721845420),(1517,8523328107792261324935),(1518,8523413693231168536710),(1519,995415378779332754),(1520,65894427117316265315844242),(1521,12416573609),(1522,131955220422673),(1523,1116978479696125980),(1524,1117012564556595289),(1525,481935193277063238),(1526,968374537145409671),(1527,14631010397),(1528,1089984367642452046),(1529,133053390143549),(1530,1040450275608486038),(1531,56826413423925238221193367),(1532,8486321992267675230262),(1533,102816082608283),(1534,127005338452103),(1535,127005405601927),(1536,1044962120163614886),(1537,96768768532615),(1538,136905372336297),(1539,6789226075725338370219),(1540,7584055375),(1541,3959816237),(1542,544997684567400495),(1543,1121528814205984944),(1544,481935743771074586),(1545,8892357580805304238225),(1546,4908912642396202648349303235002568),(1547,131957033476281),(1548,486447590205251631),(1549,1121523315976298665),(1550,65894353330339971014918343),(1551,517964540790104138),(1552,1117024664621293736),(1553,136349643120727),(1554,136353804386393),(1555,136128068501605073033593620020715248173074),(1556,1103483076057931942),(1557,70428415467721786926940354),(1558,117657945587801),(1559,1089954680358510679),(1560,616567288431679147526644490420),(1561,96768768655403),(1562,8929075413172348158118),(1563,9150670554525783679148),(1564,15637799081),(1565,119860660609162),(1566,616555801939071663091001532552),(1567,136904567341208),(1568,1080977172481056822),(1569,918845935957803149),(1570,73146875099735434166681735),(1571,1237018),(1572,119311374590104),(1573,9187568546825404866761),(1574,517972787999858726),(1575,9150670554525783654568),(1576,8412539555311223431340),(1577,837766299459616903),(1578,11812593703),(1579,132502963716201),(1580,16175112368),(1581,75264635363083714307678375),(1582,69521278372141447976665222),(1583,75264635363083714307678358),(1584,9150666051479267508390),(1585,1121530463808970936),(1586,1121523862846480534),(1587,1089973372526174297),(1588,1117019159009247337),(1589,68915929865478614002499718),(1590,1116991675178483832),(1591,1089988765688963158),(1592,481939042305957930),(1593,132506722107533),(1594,132503701938349),(1595,128103306305670),(1596,6936818040514165268627),(1597,968375087236792473),(1598,522480785270988887),(1599,8929174493463661822102),(1600,124806650757288),(1601,74962256293718160435437736),(1602,8412557571359201657000),(1603,1026919682631073959),(1604,134706416476340),(1605,1090003059340124272),(1606,247606446115881703097323814922),(1607,1116992770998689846),(1608,517963990832963609),(1609,544999334170386488),(1610,62129588371485),(1611,6899906541816393212058),(1612,68915671629080378624761991),(1613,409868249765961747),(1614,100617126535303),(1615,1103498469489172659),(1616,6899906541816393212043),(1617,6936818046012461760659),(1619,968375087236792467),(1620,1040432681274720431),(1621,114363102224523),(1622,1121529363692978356),(1623,517946396499173398),(1624,810742502202212376),(1625,98967590600810),(1626,1026919682631098536),(1627,927840490828922958),(1628,8486430115490425069607),(1629,828762948898177171),(1630,119857236893723),(1631,8486484121854260568154),(1632,8486322025807343845510),(1633,117659959230487),(1634,837769589873303595),(1635,1089954680828477532),(1636,837753101695549498),(1637,837755298705260571),(1638,963872585039691799),(1639,810742502202146832),(1640,1035926881885814886),(1641,102264245534767),(1642,9150553435094935224454),(1643,133050571571247),(1644,136349106503727),(1645,47832514355238),(1646,7583793199),(1647,265742617134940179),(1648,1819518574713471015),(1649,1121498024188764299),(1650,16711983320),(1651,1067467472507240593),(1652,6936696433977169379421),(1653,117657408553007),(1654,117659422294102),(1655,1824012830908153922),(1656,8120664089),(1657,90068884532268669761585190),(1658,936862528926703654),(1659,2434178864865948503441732438204450),(1660,1837523629790265410),(1661,15089959129231527313442),(1662,8120819785),(1663,828762947891437703),(1664,963865985352908849),(1665,6863017558368784269427),(1666,544999332492484681),(1667,16949685320931284596141119062757670946),(1668,9150666051479267565734),(1669,7896048723000072126550),(1670,299615645683257204522665443362),(1671,299611715567435226464773275682),(1672,123314603015261730619539481),(1673,7674638254519522304136),(1674,120410483581067),(1675,12470512453119216607250),(1676,14351864159359312551942),(1677,1450043),(1678,9187564043776405405867),(1679,62129588420650),(1680,8892294512816187367510),(1681,66526628143177),(1682,15053083660431359901748),(1683,127005405601961),(1684,30239925387271),(1685,270248417060904986),(1686,247616118039010507887974088738),(1688,481918149437308975),(1689,14351922710004436844571),(1691,2292159898610926742703633380810786),(1692,10884029392041627942946),(1693,1450013),(1695,1121528813869506649),(1696,1515580),(1697,1515579),(1698,117661569302575),(1699,7583785007),(1700,2028404386283927211470834052063238),(1701,67128468243458542767206983551720685602),(1702,1823994136123162642),(1703,9187564032778806075537),(1704,247607957051772773401427722258),(1705,544997684231667760),(1706,8892294512816187121750),(1707,247616118039010507888309690402),(1708,9150675063626592550962),(1709,19940691821695221934719340174572306466),(1710,517976086736068650),(1711,127005875363889),(1712,4464634540576004128841),(1713,30225580694797580841009170),(1714,8929061902373466005673),(1715,131953945608282),(1716,1116992773615460380),(1717,544998782938046514),(1718,282270278373146871828672757766),(1719,136354072559709),(1720,102816082665617),(1721,75264229273503114548084790),(1722,5839020054),(1723,11812519982),(1724,401447),(1726,3691323409),(1727,66497856824778177679360139),(1728,113260167282749),(1729,117269494108169190139822114),(1730,222853085791537283609668050962),(1731,1121528813870096557),(1732,47834058006550),(1733,131951059927087),(1734,9187527987483609186358),(1735,1049431081818857606),(1736,133054732320815),(1737,136353267253295),(1738,1103503417291497651),(1739,981897974504890385),(1740,119860592574481),(1741,7785373756),(1742,1121528812259319953),(1743,1121530462130839705),(1744,8892357563211104788625),(1745,9150675017439722037295),(1747,6107619353),(1749,1116992772810154000),(1750,7158165463545855164550),(1751,119856431865872),(1752,134702188167317),(1753,131951865233469),(1754,1080983767806246939),(1755,50583642497083),(1756,113262180384815),(1757,1425487),(1758,8929264565456276480169),(1759,1712216),(1760,836881924263586380632608612425),(1761,270248416523968538),(1762,6107389999),(1763,8121000024),(1764,1121528813870317752),(1765,981902378725490711),(1766,16617195854582279560451134473835200518),(1767,15571148995),(1768,7584022601),(1770,12027736552154121953286),(1771,6107537434),(1772,8929206034052403609647),(1773,30226576909058900492615714),(1774,837769592356388891),(1775,66498483964537087903039633),(1776,2271877489007275099306782794203152),(1777,6107619387),(1778,1117012562409087035),(1779,247616118039010511735593590790),(1780,2434178864865653283477311055216692),(1781,66528037232687),(1782,16949685320931284633034605010952142854),(1784,75263602219316446341030067),(1786,1121529912375025817),(1787,463924643528040486),(1788,1121515068766724249),(1789,2028404384168011874736454016098322),(1790,131955220652110),(1791,64684505060910222651138134),(1792,1117005969499996217),(1793,113260167823448),(1794,75263491412736369298186390),(1795,1080962878159519856),(1796,539769061058762446553242501160),(1797,594245071879327059109264850984),(1798,14630600797),(1799,9187573055923462537397),(1800,8744535901644524716168),(1801,58829979664395),(1802,4243233079294842822703),(1803,131955220676655),(1805,9150422815860589420591),(1806,113262181335098),(1807,1080966172666880043),(1808,981883686357368922),(1810,1116994972370542650),(1811,14631010392),(1812,136349911810141),(1813,113260167405615),(1814,131951865233501),(1816,1117024662808887388),(1817,1080977166441234492),(1819,126457662455855),(1820,8117553800061904306330),(1821,1695939),(1822,981886983012212758),(1823,7637875377908189593739),(1824,1022435325195247754),(1825,114362498023471),(1826,1116994972639232047),(1827,8117553796212875042955),(1828,1089984369185931345),(1829,1085494518219399318),(1830,9150675063618673508408),(1832,1085494515601866921),(1833,1035937327380496551),(1834,648580475728035856),(1835,62129588011025),(1836,136353267449976),(1837,119857236893718),(1838,1040455771018895529),(1839,1080981568514555993),(1840,963872585039945786),(1841,963856092365529116),(1842,247614606881735989601707032610),(1843,8486466158036507517062),(1844,1067478468093370536),(1845,14361845782),(1847,102265051086906),(1849,15052930516600733884422),(1850,981863891188031569),(1851,1293597046426616812937545711566062309217730594),(1852,71334740861516989502693515),(1853,9150548929847785488473),(1854,1117024663345430617),(1855,20106946762928426961919654196513439778),(1856,65289927183382873440575586),(1857,968376736571383955),(1858,896282853884354658),(1859,8412557569709665771688),(1862,1094492919300546707),(1863,842270998262923325),(1864,66528037167129),(1865,7674638251770206314632),(1866,62125561430054),(1867,842270998262923312),(1870,69521167552049472674619526),(1871,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577395,get4 s2577395 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577395 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c3dc87b110d1 0x343a310c4ed1cd6 0x192c5f888430f9e 0x210c3e78e64914f) (w 0x19bc570869a91af 0x26ce34683b291fb 0xc9467886950ce5 0x1d7c4a146958af2)) (q (w 0x1ddc548c77d0ed2 0x371c08386950ece 0x2a5c5a58d568d2b 0x2072550c7c31036) (w 0xd9440d8821139a 0x20724e6cc670d3a 0xe4c2c785811286 0x250e4b486330322))) (q (q (w 0x221c42187cf1519 0x163c5504a8d9042 0x2a3431989430726 0x250e28c8c67139a) (w 0x2e8407086950c41 0x1ec2a7848f11ea 0x18862bc85511b8e 0xc8c32583e511ad)) (q (w 0x166433a866f087a 0x18845a587630b6a 0x4642be8dc708ce 0x18864d9807b0766) (w 0x389445887731521 0x278448e8ba1020e 0x1884282850d0a3a 0x18864d983b300f6)))) (q (q (q (w 0x187467c85ed19f5 0x6442da83ef0726 0x25a433786330646 0x371c233864b138e) (w 0x1cd422d88a68d2b 0x189447e822f04ce 0xe141358323186e 0x1a544108365152e)) (q (w 0x15e42a8854f091e 0x1a566e3857d08ce 0x33e42f482110d61 0x208442187cf1132) (w 0xc8c348864b07ca 0x166433a866f087a 0x1a5420587630b6a 0x15f42338b4b1b8e))) (q (q (w 0x12944b8443d8af2 0x1a561cc86a308c2 0x188239ac0c51431 0x4641d989b3087a) (w 0x9ac54b8bbc887b 0x1642128b5f04ca 0x22ac0838e24914f 0x273434e848f06ca)) (q (w 0x235e633850d13c2 0x1a5449c8d1b1031 0x12944cd84650bbe 0x2b340838aa491fb) (w 0xf3249cc77910aa 0x160440d885315a6 0x246c37586fd1272 0x24e631983930b1e))))) (q (q (q (q (w 0x1a6c13585ed127d 0x24e44108365152e 0x15942a7848f11fa 0x229c46b85510aea) (w 0x145428e853718ce 0x247466a88b90a32 0x10f428689e10a0a 0x4641d989b30c42)) (q (w 0x188647a8ba0887b 0x2b2c2c086670c65 0x3894458877d0ef2 0x25c423146678a3a) (w 0xecc344843c914f 0x376462384fc8767 0x1ec2bc85050a1a 0x10f609e815b17de))) (q (q (w 0x389a458c9f90f7d 0x22c645888d782ae 0x342c42e81c310d1 0xbb427388b10a1a) (w 0x21da0e1c33d0766 0x12f42f184e78ace 0x70c005815b087a 0x2b9c4f041c38766)) (q (w 0x21da21ec50d1156 0x371c41688710f62 0x2b9c31045e393f2 0x178c286843d13c2) (w 0x4f40e1807b0fc6 0x56c71341c38766 0x242c2b3443d8766 0xd8e19e836310ee)))) (q (q (q (w 0x10f41b188d719a9 0x1e4221ec3b305da 0x2f9a2b3c50d125e 0x41c3b8877d14fe) (w 0x994135856709fa 0x70c1d9805502b6 0x70e21e851d0a0a 0x70c1b18ac909f9)) (q (w 0x143428283b305da 0x139a0e1c43d0a3a 0x1d840ad8bef0d7e 0x14740e180c3097a) (w 0xecc09e843d0a1a 0x15a44b941c38d1e 0x1c64387837306c7 0x10f60af816102c6))) (q (q (w 0xd2c10989f50f35 0x26aa273ce6f06ca 0x2d7c2be8e0308ce 0x1540ae84e700f6) (w 0x62c47d4567827a 0x1eb438786e70e12 0x39bc1b28b408bc7 0x178c0ac84e700f6)) (q (w 0x139e21e813d0ace 0x61c1358b0701bd 0x250c03d8b5f04ca 0x311c455848f0cce) (w 0x14344f08505027a 0xc2a06fc15d00aa 0x6640ca87ad1a86 0x14d448e80df1592)))))) (q (q (q (q (q (w 0x1414286851d13c2 0x4640e1843d09ce 0x365c3a640df8766 0x70e34580de830f) (w 0x70c06f88cb0dfd 0x70c4fc8a54887b 0x155c29c44e781be 0xecc09e8ae70a6b)) (q (w 0x70c06f8a55087a 0x26ac6cc44e789ce 0x15f42bc84671b5e 0x14d454b88148a73) (w 0x994135853915ce 0x4f466a805516be 0x464273843d0766 0x1adc65341c38386))) (q (q (w 0x3040618add09cf 0x37c1d9843d0386 0x37e06f86890e66 0x23820e1c58118e1) (w 0x126c24943b3890a 0x13c41d9885a887b 0xfec53d44938116 0x364c24284630136)) (q (w 0x21ac6d3877f0306 0x364a1fdcda300ba 0x1f43ad83fb0eba 0x1cac43c888d0232) (w 0x371441143fb81be 0x37c1fd87f08a73 0x159e2428d1487f7 0x1fc22f1c75b1b26)))) (q (q (q (w 0x1cac08c85e300fa 0xfee1fd80df0fe2 0xfec3f8868b0a71 0xfec34480df10f2) (w 0xe1c6428e8e87f7 0x223449b826b0506 0x2c8a2f1c2251172 0x199e43586a3092e)) (q (w 0x6dc28183b706f9 0x199c7408b011642 0x226c2c088b701c2 0x5444508895111a) (w 0x70c44d46b79046 0x1fc3ad8b5f0416 0x21e42f186b710b6 0x4641fd872b112a))) (q (q (w 0x153a2f1c0df1142 0x1a5423386b7947e 0x1c7a34ac42508c2 0xdf42e483c51a32) (w 0x9ac0f78267036e 0xd9454b8385081a 0x1a34411869510b6 0x22842f1889b0b02)) (q (w 0x223442387d30c0e 0xfec06f872b112a 0x2a0c19d43fb8232 0x208c43c81510aae) (w 0xfec345868901be 0x124c0bf833a87f7 0x21ac3ad84970aae 0xfec08c8e9f00fa))))) (q (q (q (q (w 0x14e406f87f11142 0xcee06f87f110f2 0x23dc4c244938d1a 0x228444a889b12de) (w 0x153c5778e1a8a73 0x17ac281840b079e 0x14e42c081090962 0x2124446889b12de)) (q (w 0x364c44a87f11142 0x37c3f883fb0926 0x369c3bf433b8676 0xf3e74f88b510d6) (w 0x3a74249cde510d5 0x21e41e788230576 0x1a2406f83fb0676 0xf1c56f433b8676))) (q (q (w 0xb3415486dd0002 0x16043198e130c72 0x1f4c176833d1136 0x199a1e3c497108e) (w 0x21ac1e3882302a2 0x22841fd80a5112a 0x14021e3c0df10f2 0xdf41db85031642)) (q (w 0x223454a889b036e 0x42429a43cf8212 0xf1c1e7882302a2 0x21e444a83fb1142) (w 0x309c28843c781be 0x122c4f983c10a0e 0x87c62743cf892e 0xd94411453586b6)))) (q (q (q (w 0xe241ae826b0a6a 0xc3c18881cd070a 0x4245c280c50e6a 0xf1c42d83cf10d6) (w 0x222c3e981191142 0xcec1fd80a5112a 0x208a1e3c0df10f2 0xf1c345812d0926)) (q (w 0xcec1fd800b01be 0xcee0ff8296825b 0x99c13481ff1d0d 0xf3e2c585b2878f) (w 0x268a1fdc10b1685 0x124e0028b9b0976 0x19142d88c170615 0xe5c22d430b973a))) (q (q (w 0xe5427d4535872a 0x166c30e45398732 0x4245c345b18b32 0x2de40cd8b9c8bc7) (w 0x184a322c3d70fb2 0x1542a7466784e6 0x28746de469596ce 0x2c05d8b8c8dff)) (q (w 0x1cd62f788b28e33 0x1d760ca81a318c1 0x20143c3894f0fe5 0x1ec62e58b128ec3) (w 0x219a3ecc5b1038d 0x1f8e3c88865192a 0x16bc3f8c1f71809 0x2d8a458caff0b96))))))) (q (q (q (q (q (q (w 0x10a423248b3844a 0x221442083b4916b 0x235e12282969197 0x2892470cd4f1799) (w 0xa2c71048f58cb6 0x11043e848f7851a 0x1f462eb8a128883 0xc6e18d81bd05f1)) (q (w 0x26ba47dc33118f5 0xc5c1c248fd99ca 0x24fe18b88f09273 0x250e426846d10e9) (w 0x12224a7c413139d 0x25b41c444898512 0x26ce1b987a0935f 0x1a624e6ca990f1d))) (q (q (w 0x7043a049f39bfa 0x6a47284a138ea6 0xa2c1468bcc9433 0x295628a8988943b) (w 0x29ee02e80690451 0x16ca53fc00718d5 0x65a1eec3dd03b2 0x7044034a83844a)) (q (w 0x136c47e4a8d9122 0x297652e83089523 0x65a54acbf110b5 0x2a661878bed0212) (w 0x29d2550cd411721 0x9a253acc630b96 0x1f43f74aa58606 0x99403d4ac98eb2)))) (q (q (q (w 0x297652e86469597 0x1ec653183950f61 0x1182569ca1108c5 0x84c4394adf8ec6) (w 0x2b9e045882695c3 0x212c42684971399 0x60445b8cca939b 0x2c160db85c895ff)) (q (w 0x1ea486c4211219 0x87c1274b2384c6 0x37241718c889683 0x1740ba4b59944a) (w 0x145c28d86f2970b 0x2e361718336970f 0x1fc62e587f11801 0x9ac5d0c92300f5))) (q (q (w 0x1a025d4c38719ba 0x2f725d7c32b1852 0x2ef61408bff0b16 0xf3e0ed83db079d) (w 0x24ea5e5c2b1194d 0x1a40c2493b8212 0x10943874185813a 0x18525f3c4610e7a)) (q (w 0x2fc6238857b086e 0x21da58ac10b1629 0x26b43094c278d1a 0x319e2ff8e78935b) (w 0x31ae23485550af5 0x31ee1bb80691681 0x1a12652c091052d 0x7fc6b24ccb89ee))))) (q (q (q (q (w 0xcac6148c6299ab 0xc005810e9853 0x345622e88589a1f 0x1ba626180af0dd1) (w 0x2792697c1e904b5 0x295c4634d358962 0x282463ccf90d62 0x91c4e94185830a)) (q (w 0x7d456a4d3d9496 0x341e6978d069aaf 0x38c08d80a70301 0xfe4515830c814f) (w 0x14ac19885010d0a 0x5d409580a29a5f 0x84c1a6412b80d6 0x365e11b86b09af7))) (q (q (w 0xe241c281e714ad 0x368e21c84649b33 0x16a552c2251549 0x65203ac46100ea) (w 0xc3418481d5056e 0x36a60eb85b29b4b 0x2fec6dec02f1b45 0x374e24b854097f7)) (q (w 0x226a6ecc4970a89 0x82c5654de58b02 0x27402980729bdf 0x8fc65a407388c2) (w 0x8fe34082df137a 0x26f619a83331969 0x16a6f9c2a3103d 0xedc6d14e039956)))) (q (q (q (w 0x386e1458bbe9c33 0x240a711c5cb1b9d 0x22444038b910cf6 0x29ce0448a729c5f) (w 0x19f271ac5391055 0x12d2615ca251856 0x373c5104c15982a 0x52728c5cb1c9f)) (q (w 0x2022732c00f0026 0x16942d081c10b02 0x39be24b84f09cdb 0x2052738c13d0301) (w 0x22d257fce5b15fe 0x29c40178e5b8006 0x28841fa85ac9cf3 0x3a1e6bc85a29443))) (q (q (w 0x3732744c27d0c29 0x15742ad85451c26 0x14443e683c30772 0x163c31943b98826) (w 0x64c2f543c38b2a 0xe341dc455d831e 0x157424b85110786 0x115427843b98826)) (q (w 0x121431143c38a8a 0x3a2e01980a09b9b 0xb5c0b98a7b06b5 0x2c7463c4a7b85c2) (w 0xd40818908963b 0x311c6a081309213 0xdd40b887bb006a 0x342c09e835d06ee)))))) (q (q (q (q (q (w 0x31e609e8c4682e3 0x21403d8bfb1095 0x1aa40d081bf1a9a 0x217c1c28b4b06e2) (w 0x21ac07788290f72 0x7943fd8311066a 0x4e25fdc13d0302 0xd40ad8bfb1652)) (q (w 0x57c42e8c791a16 0x38443dd403593c2 0x21725fdc0d502de 0x31e64f0815f1652) (w 0x6040708bfb0265 0x34044334bfb827a 0xd463c8bfa9a03 0x2fee4f08d0b0066))) (q (q (w 0x4f46238b070271 0x21745948d0b0066 0x34020afc9e102be 0x1eec0518b411826) (w 0x20ac06b80d502de 0x9ac685803310c2 0x31e462381328147 0x4f45fd815f0146)) (q (w 0x342c019803502e2 0xddc6ff403593c2 0x57e0c180348147 0x25220b7c5cf0c49) (w 0x1ac297886b121e 0x20ac2be84670136 0x5c601c818310c2 0x5c446e8685121d)))) (q (q (q (w 0xa140ff82030fc2 0x2d066df80a082e3 0x5c601c818302e2 0x5c44338d551681) (w 0x5c601c81ab0306 0xe141ae8a3f02ed 0xc440ff80a108ce 0x57c01c81830276)) (q (w 0xc20afc1710a0a 0x1ac0d183b507ea 0x7fc0fc809900ba 0x35c01c8183023e) (w 0x1ac4da411f8192 0x351204cc0990412 0x26414287e111aa 0x47c09c81150056))) (q (q (w 0xe40c188611056 0x32406b81710a0a 0xb4204409982be 0x1ac09c81a3076a) (w 0x26c0ff820300ba 0x35c06480990142 0x20ac0b8850502be 0xe601c818310c2)) (q (w 0x300c04cc26b12ed 0x135461e813310d6 0x5dc0b9856f088e 0x1a346b887bb01aa) (w 0x28c3fd882b0066 0x60c01a8b510072 0xe242338ad8823f 0xbac18881251452))))) (q (q (q (q (w 0x133c48382b5018e 0x5cc2b7805d09b6 0x21743dd80d502ee 0xe4051868d1ae2) (w 0x47c0c1803516a2 0x219c604884a823f 0x26c2a88c1311aa 0x3543dd806902f2)) (q (w 0x60c430882b01ae 0x1a453d87ba824b 0x28c0c18173026a 0xcc11189068267) (w 0x3540928bd10f76 0xe405181330192 0x47c2bc8505006a 0x1a3442e85570306))) (q (q (w 0x32458e412596a2 0x212c231802d022a 0x28a423381250116 0x1f8401a868d10ba) (w 0xe40518183023e 0xb7c540403596a2 0x28e01a876e8073 0x47e33e8b8d0d09)) (q (w 0x15ea092c5ef0d35 0x1a3442e41339a22 0x1e4418b80a282bf 0x28e3fd892f0712) (w 0x1184231842116e5 0x314160417191aa 0x111e23c857a8413 0x26b22b7c2cb0d55)))) (q (q (q (w 0x1a04324869b0702 0x243c18888650bde 0x14144fc815e935b 0x330a0afcb51135a) (w 0x1e443a582f9006a 0x57c1c489cb04fa 0x15a43f1415f8ff6 0x4cc2bc47e38f22)) (q (w 0x11d428d857c8267 0x26d613e8e56935b 0x9dc09989ad118d 0xc5c5cb8d9904f6) (w 0x26d43a580350ede 0x1ee442f87e30bde 0x57c30387fb1052 0x3484693413390ca))) (q (q (w 0x18642d7415f8f76 0x7cc54447bb84ce 0x2f641358b968fc7 0x25740af48c7835e) (w 0x231c3b7415f9a42 0x172c33f815f0666 0xb8c0af48c790d6 0x135c4b88ade82bf)) (q (w 0x231c0af8dc91626 0x21843fd882b16a2 0x4cc433886b0b96 0x231e04c87fa82bf) (w 0x243c33849ad84ca 0x2f642da890f8cca 0x26b410f88c714f7 0x219c5a8815f18de)))))))) (q (q (q (q (q (q (q (w 0x87c53d415f8266 0x994099886716a2 0x172204cc7fb0132 0x295c31a872505de) (w 0x16041c48387062a 0x218c3dc885f10ca 0x3a1a4d6c26b118f 0x2f6446385810b6a)) (q (w 0x26b4132821f10ca 0x219c5a888690ff6 0x2640af88630266 0x231e50086228133) (w 0x16042f385ed0d22 0x219c132820b10ca 0x179a4d6c8630266 0xc5434985e5009a))) (q (q (w 0x21942c08389070e 0x26432989ad04d6 0x1fec42f815f10c6 0x9444348b51067a) (w 0xc641c2404d8b16 0x57e52b83848133 0xd43b78317170e 0x217c2b285690f22)) (q (w 0x9bc3fd88290f72 0x15f42bd80a30fc2 0x212c040804d08ce 0x33b201ac04d0fc2) (w 0x219c01a8485009a 0x31bc48740358266 0x1f8405180808f73 0x24a44354081809a)))) (q (q (q (w 0x1fec2da87b91c2a 0x1343f088690266 0x189413580808147 0x219c42588650146) (w 0xd423080350266 0xd409988670ec6 0x21ac2da87b8806b 0x4cc43380350b96)) (q (w 0x21a470a88648103 0xd42da808110c6 0x1a2c02687e10ff6 0x104c2f4403596a2) (w 0x2065338264809b 0x2f3a051c0ad02a9 0x1512099c37706ea 0x1fe440284970826))) (q (q (w 0x8444b041558ffa 0x6041a580450036 0x141c28586f28f73 0x1fee13e83868fc3) (w 0x2582487c3c109dd 0x7c400c823705a6 0x4741c480a70236 0x29e1b2869e8033)) (q (w 0x246a08dc64b0d31 0x356208ec47308ee 0xc2414c81f1945e 0x1a2c1ae83850622) (w 0x3a0443342d383ae 0x39343bd85050a26 0xcac1888329113e 0x22146428e070612))))) (q (q (q (q (w 0xbf40f84961913a 0x258410f835b0532 0x1a2c44e88970b02 0xb4c0eb8891039a) (w 0xedc53b886683e3 0xb4e1be8dd30a82 0x25860ab815b0e2d 0x87c3ce8d3b04c9)) (q (w 0x26b60ea81f112c2 0x157c44e82d3112d 0x22440b188750d16 0x322c4ac42d3827a) (w 0x1e74195868b113e 0x58443a855f1b4a 0x26b470382d30e2e 0x7340eb81b71082))) (q (q (w 0x7540f889610f3a 0xf1a169c30d03e3 0x221416982af03e2 0xca41968e0685a7) (w 0x7c4169830e865b 0x6600c838483e3 0x1f2c41f81810086 0x219c28982d39106)) (q (w 0x227c36382691532 0xc0418880e11082 0xcb43bd81f105fe 0xcac1978e0692b3) (w 0x22141e3495992b2 0x25640d781f10602 0xc0c738835a878f 0x25660f880e104d2)))) (q (q (q (w 0x22140998db50301 0x25ca4b0c1f101c2 0x381c1ba879d0abe 0xc1c0e689610486) (w 0x21d44ac835d069e 0xf1c345868d113a 0xc941694961913e 0xb4e3bd88670a26)) (q (w 0xc1c5c081030216 0x2104112889f01c2 0x144e4b081f1078e 0x1c5c07f8e8305a5) (w 0x227c070851303aa 0x25840f883c7044a 0xabc61c8cac85a7 0xac10f8307190a))) (q (q (w 0xf1c0f8888517a6 0x125c6b3451385a6 0x224432485810c66 0x2e0418381d718b6) (w 0xf1c0f888410a26 0x225c345889d05a6 0x42408587168a27 0x2584289886692c3)) (q (w 0xb9c62d41f183e2 0x144e36381f085cf 0x381a363c93703e1 0xf1c363824305ce) (w 0x256428981cd05a6 0x1e6a0f8c1f1044a 0x372c27742d38abe 0xc6441142e794a2)))))) (q (q (q (q (q (w 0x6940d18290878f 0x1b1e47188148a27 0x238e43a8151103d 0xd324acc0470d41) (w 0x179441d49ad8546 0x195a53bc38f0726 0xd94053869b0996 0x3e4467886894f7)) (q (w 0x1aa2540c88901c2 0x5fc0df834906be 0xbdc68c8d829513 0x2a263b58a890302) (w 0xd8418a80850112 0xe1256cc3870712 0x79c0f782f5067e 0x1f5608187d4963b))) (q (q (w 0x4c409a8405132d 0xeb42018df0880b 0xabc15c8cad0bba 0x265e14181128807) (w 0x97e157825f04c2 0xadc0cc83a9193d 0x14146df845c9683 0x2d040458681104e)) (q (w 0x1e941cb839505fe 0x26423d2c2b70332 0xd541344b4188da 0x1e9618187a516a3) (w 0x215442986b31095 0x26425b9c84d10b2 0x368c5b94b8d84e6 0x2f4e2c585b30116)))) (q (q (q (w 0x310a5fdc3c11cdd 0x2f4c03d4c3d887e 0xc0c14c868d16a2 0xae43d2802d0216) (w 0x97e112825e8f4b 0x2f4e55f852f021d 0x21dc621cbb710e5 0x1e7c5db879a988f)) (q (w 0x21c25dbcc47028a 0x6045db8799028a 0x1a04623c649176f 0xabc53a80e10532) (w 0x316e34682ff0572 0x186c6338423177d 0x17fc2b88d4f049e 0x316c5e983b100ce))) (q (q (w 0x88c0078003056e 0x1ec65685d70226 0x1a343d2894104be 0xc0c17f82b9186a) (w 0x38fc5df4067855e 0x1a045e983b11a9e 0x316e4a0800f0006 0x49e6ca8127193d)) (q (w 0x30d4033806318b6 0x44c111807b06ae 0xadc15c8cad0bae 0xbfc4a0825f055e) (w 0x49a033c3030f4a 0xe1a12fc37700c6 0x319e30b8c5b9b66 0x24a44328c950f21))))) (q (q (q (q (w 0x1e92494c4ef0f23 0x134425d4aa5954a 0x31e6552807a98df 0x1a02111c223049d) (w 0x15446ca824f83da 0x136406e4c9585fe 0x5ec0bc86810252 0x37615782b7024e)) (q (w 0x56c06e805d177d 0xbfc3d28c9518f2 0x2fbc623824e824f 0xa642e981270d1a) (w 0xabc17f8cad01c2 0x22c4f941278572 0x1a04346864917de 0x4a62c585b31302))) (q (q (w 0x4a40ad806301b9 0x325409381130806 0x1e9418182af0572 0x31e417f894100ce) (w 0x376139885680c7 0x49e3d18c6f0d01 0x2272031c34f00c5 0x168412b85810c2e)) (q (w 0x155c47741298b4a 0x4a61db8e0d0252 0x3a4a127c58b1739 0x3c0018bd308fe) (w 0x119c094857a88ff 0x41c23f84fb1d26 0x32b42da894109c6 0x60c5db4129824e)))) (q (q (q (w 0x269c32484df0276 0x4a408781230d02 0x48e4a0800301c2 0x263c03e8e550ead) (w 0x1764103868d0246 0xadc14c84030406 0xbfc65685b50f4a 0x18c15c807b055e)) (q (w 0x1d32091c067154a 0x13c403e8759092e 0x674193412999d6 0xe8c3f086e50d5e) (w 0x184c5f880af0b26 0x21c1678e6b09e2 0xe1c1c48db307da 0x24a43c88c670302))) (q (q (w 0x12fc135825f17de 0x2f4c1da82230d02 0x17c02d84230c02 0x30d41db81170252) (w 0x44c087835506ae 0x1744127868d0b66 0x162c091859f0ba6 0x38415b866505da)) (q (w 0x10400780030606 0x250403180670f4a 0xbfc15c8cad0b6a 0x17e552807b055e) (w 0x30fa031c26b0711 0x185a033c9410662 0x14b419b412384e6 0x353c32c8a5918c6))))))) (q (q (q (q (q (q (w 0x355a094c1a9035e 0xec445a419d87de 0x97e1958e0e8447 0xacc32d8a5d1605) (w 0x19dc52e42b98656 0xcde7118840864f 0x372426b89450a65 0x220c6a8440398c6)) (q (w 0x138c03d82730806 0xc440c8826b022e 0x60223fc2c903de 0x36fc23145d99a66) (w 0x143c27783b70c03 0x1b7415485d90ff2 0x248c3ff86c10d52 0x7bc0c8826b08fe))) (q (q (w 0x3ac18b8d750592 0x6846a6807a88ff 0x11fc405888b1246 0xb240f7819104d6) (w 0xc5c19280eb1aea 0x202c201880688ff 0x9dc136807b1246 0x138c192831708fe)) (q (w 0x100e188826b022e 0x399a23fc9990619 0x11922ecc055125a 0x1b961da86c191a6) (w 0x28ac55183ab0851 0x1e9672984628f23 0xc3245ac5ab1455 0x42428148d380be)))) (q (q (q (w 0x349a477c3d70966 0x10842324929850e 0x14342bc494587b2 0x234e46983069333) (w 0x234a4f9c5d70c49 0x39a252ec1d1065e 0xca44e24aa38b36 0x178e00285e2938b)) (q (w 0x2682552c53916f1 0x14e450749a18b62 0x2c4e6e78b12941f 0x288238cc0bf0e31) (w 0x6d453f4a219b9e 0x29fe0c78af0836b 0x1f8a578c0c509f9 0x388c09447e38b22))) (q (q (w 0x1ba61c886e88253 0xb9a095c1830255 0xe4421e42e789c6 0x269e67289a6887b) (w 0xc9a185c30b13c9 0x199406f43278cf6 0x19ee71187f081bf 0x8fa3f8c1af14e9)) (q (w 0x2f4578423f99ca 0x176600185d894eb 0x34ba185c3d70615 0x10c35c4af1820e) (w 0x2ede1e983b496f3 0x303c4e9812917ad 0x2f4e07782ac8253 0x13ea5ebc8d512a9))))) (q (q (q (q (w 0xda45c1463d8c7a 0x21e44ed889a86d3 0x4f46744b838f42 0x234a61ac5450a7e) (w 0xfe445a4c3f836e 0x22d631f8bc687f3 0x2f1e2be8afd1cc5 0x15ec28785570ee1)) (q (w 0x3a43fe4c478afa 0x13c0be4c678ee2 0x5da027c16b02ce 0xc9441141678492) (w 0x7dc50c416b8ece 0x80c5b8417d83ba 0x54440841dd96da 0x37144264203909a))) (q (q (w 0x1c52124c08b1b72 0x16942d183e90b1e 0x11bc2bd48a99152 0x2db626089889433) (w 0x227a1e3c3c70fe5 0x262a5b8c8070632 0xc6458d4c798626 0x31a64fc879192b)) (q (w 0xdcc3c44ce98202 0xd94572437386ca 0x13e027817699db 0x1f8a680c5571099) (w 0xa1c4cb4d0b906a 0x34461908388932f 0x1bc437981a11316 0x11b46fe4d218e2a)))) (q (q (q (w 0x1c7a693c6170c26 0x60c4e84d2f8dd6 0x200a4e8c09f013a 0x13545484d3381f2) (w 0x34ee236881e9523 0xe1a4f9c28713e5 0x11ac67c4d459146 0x1aa26a8c5790afa)) (q (w 0x7bc34f8b4d0472 0x29fa6aac387070a 0xd241a380490462 0x360e2af898c9acf) (w 0x191a6cac36b12f9 0x2b7415d8e8d0cf2 0x12cc477873309ce 0x118a15dcadd0576))) (q (q (w 0x25dc44d44b396de 0x334c03d44e7900a 0xf042c089fc8cf3 0x5140a8878891df) (w 0xe8a56eccbd102a 0xc5c3b84cd3885a 0x36966ee87fc9b33 0x36ce1c28cdd16e1)) (q (w 0x21d444b86b31121 0x18526e7c867113a 0x23bc4384ddd84e6 0x23be43c887310ba) (w 0xa4a3eec08b0fb9 0x168204dc2450136 0x142c2b14025804a 0x61a149c57b0afa)))))) (q (q (q (q (q (w 0x15e42be87390ab2 0xebe31483ae830f 0xc545a7820d0d51 0x3cc66f420d8626) (w 0x10bc21a85e481e7 0x7d40f485a2885f 0x303c22189d28e73 0x129c29284fc99bf)) (q (w 0x20742c0881a9be3 0x2fe65fc88049bff 0x363a707c21311b1 0xcc467f4d8f840e) (w 0x3846237857c99ff 0x1512288c4970a21 0x394e24b8e3f82a2 0x294e0c0808314a5))) (q (q (w 0x11fa72ace7d0af9 0x1ca23fc45d005a 0x1ce2d889a11b42 0xf3a731c64b0c69) (w 0xf4c45e43cf8d16 0x1202733c5dd117b 0xc1d583d30852 0x188c2ff84288903)) (q (w 0x1d2a734c00308c2 0x1d2e2338951188e 0x1d2c623cc9d00f5 0xcac00380631cd2) (w 0x1a3424085df0662 0xf3c10283110b32 0x12061e782051cce 0xc52e879111a5)))) (q (q (q (w 0x1e4445e85da8f23 0xbc3608e788bb7 0x15e23c8c8d303aa 0x309445ec07d1b5e) (w 0x31f442f49b99372 0x16542c7886d110e 0x31f628684ea90bf 0x177c61c89b900f5)) (q (w 0xf3c2ed87911876 0x120634684810006 0x1d643a68d6b0eb5 0xe222edcceb00fa) (w 0xcea2efc311131e 0x7541348267043e 0x368a19dc5df00f6 0x177e34680031422))) (q (q (w 0xb46d1433b8676 0x22523c8c68d0006 0x33624dcc86311ce 0x33666758dbf0a1a) (w 0x32b418883310e95 0x1a343458cd918ca 0x176a3a5c7910902 0x7dc18282990d16)) (q (w 0x91c4ab828f14ba 0x1e443a586250c3a 0xcec240868d00f6 0xb45a8830e848f) (w 0xc12381d51b46 0x81464242478d1a 0x8162cc830d061e 0xa3e18888a30711))))) (q (q (q (q (w 0xc3e2338c250af9 0x1f2c11b84cb1cfd 0xe24339889d107e 0xc9433a8e9119e2) (w 0xcee2be85790866 0x12064358da710f1 0x2cca19dc68d0676 0x30344a484750de2)) (q (w 0x1da43bd855319ba 0xcec3b8877f0ebe 0x217c2be85790866 0x252219dcc250d1a) (w 0x22544488777064a 0x1dfa19dcc250676 0x21ac45088791922 0x1a2c19d807a8bb7))) (q (q (w 0x10cc2a98de08677 0x29442be8579077a 0x1ddc3b4877d184a 0x11343b8876f0ee6) (w 0x181c3468247011e 0x9bc3278e088e97 0x132c1f78433046e 0xe141c486730cea)) (q (w 0x1dbe43b85790afa 0x12043a58c2513b1 0x1a34187833b0e96 0x144443c433b8d16) (w 0x21f4240c86b1142 0x121423183b70816 0x1a34123848508c2 0x1cc47b8d128a23)))) (q (q (q (w 0x1dbc1888305055e 0xcc08185110a1a 0x102c240802f1306 0x121423183b708c2) (w 0x46a039c68d048e 0x26842f685118aae 0x1204039886910ba 0x118c23083b70816)) (q (w 0x1a2c03d868d1306 0x1ce12384850676 0xc447c84d9176d 0x6b40fb8909163e) (w 0x40c050809b0522 0x1b0204dc0090066 0x11fc00184291422 0x1a3413583890622))) (q (q (w 0xa4661e846083ef 0x274148806d16d1 0xc04d818303ee 0x91c01980730d1a) (w 0xb3c54e409b8676 0x337446e8d530c2e 0xbb44dc8e5504e6 0x337411d8ddc83ef)) (q (w 0x26c2338e5503ee 0x1ec19d811700e6 0x1cc5ed830e80e7 0x1ce039873d048e) (w 0x176c15783251961 0x30941c48311060e 0x2cc4133826b1ae2 0x1a34123807303aa))))))))) (q (q (q (q (q (q (q (q (w 0xca4182409b8d16 0x29420fbc23d190a 0x2184444886f1cf6 0xc41db81f70366) (w 0x26c0818033136e 0x9a459882671ae2 0x91c346807303aa 0x60c6d8868080e7)) (q (w 0x234204dc139026e 0x91c019809b0a5a 0xcc450881030612 0x1cc198894100e6) (w 0x12146d08e688067 0x285464c82af145e 0x91c3468aed11a6 0x39a204dc07314ba))) (q (q (w 0x60209cc4850516 0x1b6c15480ad01ca 0xbb46e782cb169e 0x1f2c433885f070a) (w 0x9cc3bd838904e6 0x1c09c868b0712 0xcf404d83110656 0xcc03d8a5d0d1a)) (q (w 0x162a003c24700e6 0xf3c003409b8d16 0x33942828c90800f 0x21bc3ba868b1792) (w 0x1c0d981b110c2 0xcc0398a5d0d1a 0xce1358b06800f 0x1c0ea826711a6)))) (q (q (q (w 0x2440b9400780e6 0x1c5b34073812e 0xed2048c00303aa 0x4dc1fe868109be) (w 0x1e9436080670a5e 0x24419881030012 0x9c01781d103b6 0x34644e1402799fe)) (q (w 0x207c033cb55169e 0x1dec41f88830f96 0x1ec00b838904e6 0x2b4a09cc31101cb) (w 0x39840e8c57d08ce 0x1bca0fbc007004e 0x1dcc3af876914a6 0x142c72f850f17e2))) (q (q (w 0x2d243f042478a0e 0x2fc43b9875f0ed2 0x74472f850f048e 0x1c4f080170702) (w 0x746013809100f6 0x20fc44187cb00cd 0x74466e83870ef6 0x278400b81f701ca)) (q (w 0x1c048807b004e 0x24401389e10272 0x172c32a4067800e 0x3334041801881cb) (w 0x1d9c40687ab1cc2 0x9c1888b1b102e 0x4e6003809100f6 0x162a0e8c9c30ef5))))) (q (q (q (q (w 0x124a0fbc1530d12 0xc7208adb0616 0x48a123c15303b6 0x1ec32a81238b6a) (w 0x3940fb82470122 0xa4447181d08523 0x91c013800713c2 0x1cf2072c0e503ee)) (q (w 0x3112072c0e508ce 0xc5c741d1800a 0x1e944b3830c83ef 0x39423087630bae) (w 0x21c209cc1390122 0xfec09c42479b8a 0x14142be41398b62 0x4e42338b150523))) (q (q (w 0x143c5d68736855f 0x15f424289e11cc2 0x1c048802700f6 0x4e609c8467055e) (w 0x42c4d184af1179 0x4e40338b150a0a 0x232c23c8750855f 0xabc2498421076a)) (q (w 0x2e6c004846708fe 0x19c58a85270216 0x2c54282857d0272 0x944147813900ce) (w 0x4e4033428f8272 0x2f5c46e8884855f 0xc44157810b1736 0xa3e14781390012)))) (q (q (q (w 0x268c18688b50611 0x19c09c80e50216 0x19e09c828f0bbe 0x251c018809508c5) (w 0x24458a810b07b2 0x24609c81d504ce 0x19e048806700f5 0x9e013852b1629)) (q (w 0xde1e980370811 0x982048c0031165 0x3960ea821f0506 0x26ac21180611c05) (w 0x15ec30680a680c3 0x6ac4cf4139952e 0xa3e13988ea84c3 0x1782157c1d91a11))) (q (q (w 0x39da103c407040e 0xc1618f83230cda 0x46a185c10303a1 0x33ea187c5770c12) (w 0x7d43c087950c12 0x18541678d968653 0xb246a5433b8d36 0xcec2f785fb168a)) (q (w 0x170467c8cef0652 0x1e54460866f03ea 0x1584325878b0f02 0xca428c83048653) (w 0x192c3c587810f2a 0x271c3d043298ac2 0x160c52b81248677 0x19c464985c3158a)))))) (q (q (q (q (q (w 0x33bc48d871b0e16 0xcec286851919f2 0x155c2b085650652 0x192c3c587810f2a) (w 0xb2c6a543298f42 0x19c464985c3168a 0x1bc418285fb0c96 0x1e544b9811b0bf2)) (q (w 0x192c555878b0f02 0xca43d085150a32 0xcec187866e8677 0xc3e3d0864b0652) (w 0xbc43ff87f50f71 0x9e4164818f0152 0xe141a583490302 0x1d5213cc365152e))) (q (q (w 0x18f455942f184fa 0x289452783b507ea 0x316466f8abf14b2 0x2eca194c5cb1c46) (w 0x118a19dcc871902 0xf3e1eb86270c36 0x2e745cf802b1685 0x175c2c4868487a7)) (q (w 0x148c2538a0e87eb 0x351c38b43fb875a 0xf5c5d186e487fb 0x102652484a7080f) (w 0x1f1a211c981023d 0x11fe0c7819318e2 0x18b4240c72f14f5 0xa6c2f38bc51316)))) (q (q (q (w 0x12be1b281250bde 0x2c6a240c98b0901 0x37a4309450f8626 0x179c5e284af0c5a) (w 0xd9409284cb0536 0x160e2f780a70866 0x10cc2c183ef14c9 0xe0c4c88613062a)) (q (w 0x29c1b281250996 0x37bc25745838bde 0x1f4c2c1826b04e6 0x208c44d888b108e) (w 0x3462257c8230a1e 0x179a287c18100f2 0x15f22c1c18f0326 0x20822c4c60d1a1a))) (q (q (w 0x2d546a445b18d1a 0x170e34088a08b83 0x132c1f784691a15 0x19d42be82d5046e) (w 0xe1466383890ce6 0x147419288430f9e 0xe0447845db8efa 0xd9449f8b1a8bbf)) (q (w 0x84c54b826d04de 0x16c43f78899110e 0xb2c17a45e18efa 0x1bcc44986b10382) (w 0x9ac136826f13a6 0x145c28d846708d2 0x15ec5cb83851142 0x210c3e785db0af2))))) (q (q (q (q (w 0xc5c46e889d110e 0x34922fdc77d0fde 0x17b452b869906da 0x145c135826f1b9a) (w 0x331c2bc8b97070a 0x237444e88870f9e 0x17ec42c87ef062e 0x17843be88770aae)) (q (w 0x18264fc88768bf7 0x8cc4108c3f1d29 0xc745f88d2106c2 0x9cc46e8cdd0622) (w 0x1fbc44388430f9e 0x1474450851b0a2e 0xb7446982c28a2f 0x285434081df14ea))) (q (q (w 0x1a404e42c39b92 0xe244e5826b0f3e 0xb0c188832b1792 0x227424283f5007e) (w 0x22843d98b150a2e 0x1414617851d10d2 0x20242f0877d0c12 0x295c5c340698bf6)) (q (w 0xe241c2826f13f2 0x221c42187cf0622 0x30fc12d46098fde 0x1fbc1b082331042) (w 0x154c23586f28c7b 0x31ac5c385790afa 0x9b431e83868cdb 0xc740af463d8fde)))) (q (q (q (w 0x221c33687cf0d62 0x31ac304863d1086 0x181c2ed88a110ee 0x17ec404806910b2) (w 0x34420afc77d0bc2 0x30bc28b45db84de 0x176c0af889d07e6 0x17ec404806910b2)) (q (w 0x1a6564877d0fde 0x1fbc66e868d17e5 0x145e64d818082bf 0x124c4678af10231) (w 0x3bc078880910d2 0x22240a5818101c2 0x144a2f0c87700d2 0x4ec05080370192))) (q (q (w 0xed42bc803b0a0a 0x1ac02e84bf0aa6 0x11d42da82010de6 0x1e7c6ee86130306) (w 0x210c117836f0476 0x1a44228889110e 0x9cc5f88cdd0c0e 0xde3f788dd0622)) (q (w 0x1f8469084c91555 0x155c5148cf307da 0x7a419189f91b8a 0xb3c5f880370342) (w 0x1abc43b88dd19ba 0x353436980870106 0x22c42c815f0bc2 0x221c13988430c0e))))))) (q (q (q (q (q (q (w 0x246a01bc7cf0fde 0x185c2be84bf07e2 0x1a8401b846711aa 0x21c42c815f0bc2) (w 0x9cc5f8808b0106 0x221c42187cf0c0e 0xde3f788451112 0x170a050c14b0a2d)) (q (w 0x21a4014850d09be 0x1c3c4c18955076a 0x21dc2b3842117ce 0x211444480a50142) (w 0x1214230840b08c6 0xc440348037113a 0x2262014c5050712 0x21dc346882112fe))) (q (q (w 0x210c48d8555086e 0x22a20afc7ef110e 0x372444983710376 0x14641f8850b1142) (w 0xa4350815f073a 0x15ec2be8505098e 0x1214230840b022e 0xc440348037113a)) (q (w 0x20c1c48387059e 0x221c3e78843010e 0x37c404415f8fde 0x14841eb83d90632) (w 0x806034811710d2 0x8044cc86570d31 0x15d423d83a1086a 0x7aa100c44d07da)))) (q (q (q (w 0x17a21b7c5790aae 0x9640dd85870476 0xf5c44985a50b42 0xe7c1f7836f10d2) (w 0x8042bc843308f6 0x1cb438287130e1a 0x353435080010e36 0x1184205844d011e)) (q (w 0x22742428463076e 0xe241c382cf006e 0x1f3c42180870106 0x57e0af87ef110e) (w 0x255443480f109dd 0xa443b85670e1e 0x102c0af80a50142 0x121423183b708c2))) (q (q (w 0x2014c037113a 0x1f3c251870d0106 0x130c2ab87ef1086 0x13bc27580f101ee) (w 0x57e2bc8463076e 0x80648e89d71cd9 0x10843878899117e 0x224c2ab88770ace)) (q (w 0x57c43483d707b2 0x1fbc42288890af2 0x1a423183b708c2 0x9ac01b889d090a) (w 0x804387415f8052 0x1fbc1eb83d91126 0x9c7364201876e 0x27dc449892b0b6a))))) (q (q (q (q (w 0x143445089d30ec6 0x159c44c820110d2 0x118c1db84610fde 0x9e282848500d2) (w 0x27c035805d0851 0x150c0a2879f0306 0x57c01388770aae 0x1184205802904d6)) (q (w 0xdc44e848500d2 0x1fbc66b87ef1b22 0x22742338aae804f 0x2441e78b950c4e) (w 0x994135858b022a 0xc0058027044a 0xa41818e968053 0x894132826b04d2))) (q (q (w 0xa60708e71004e 0x11b430a8697070d 0x24dc44e826b1812 0x216403f875916be) (w 0xa601382250052 0x9ac0158b811d2d 0x60409e826504d2 0xde0708027108a)) (q (w 0x1d62034c25d17b1 0x30bc4ea818300f2 0x10fc260898902ea 0x10a42fa89c90876) (w 0x1f3c23089e90816 0x119c0218899110e 0x1e7c4fc8a2907da 0x27e0c08877028a)))) (q (q (q (w 0x31ac3e689d516d9 0xfb404f88590112 0x21dc51489f90aae 0x10c44c88870f9e) (w 0xdc105868d0302 0x1c3c05980bb014a 0x227204fc0e10052 0x21647248c090512)) (q (w 0x9c2bd846712ce 0x11ac1dd8bea82bf 0x1c6c2f5891b0b0a 0x154c29e88590d42) (w 0x368c0a5855516a6 0x221c42187cf10ee 0x57c021868d1132 0x5c0168c030302))) (q (q (w 0x82c0708027013e 0x2022014c029006e 0xe1413583191246 0x20841b28027152e) (w 0xab40428a42806f 0x2a0417a88590596 0x60407a80ef1af2 0x309a04fc8430f9e)) (q (w 0xcf44218d6d029e 0x8062368afc82bf 0xf0a156c3650695 0x24421b7c49901e2) (w 0x1646d1439d85ae 0xb441c2439f88ca 0xb464c58a57024a 0x15f41d0c3f119f2)))))) (q (q (q (q (q (w 0x1e0c0f988430af6 0x1f3c44388991322 0xf0e2e58d1c8777 0x16941f4801f1bcd) (w 0x1f3c120861f0b6a 0x99c0db88871086 0x2084132820b055a 0x155c43b80270d1a)) (q (w 0xda40f785de886b 0xfa44ff8b1b152e 0xb1c0f085a505da 0x2f645e48c530b6a) (w 0x6dc1e18893086a 0x210c13282670416 0x20843328899110e 0x131c2b28c050d1a))) (q (q (w 0xeec44e80270afa 0xeee2bd855710ee 0x26201bc68d006d 0x41c186443594ae) (w 0xe144048311039a 0x1f3c0f28a57086a 0x7964348027110e 0x7445ea895d1909)) (q (w 0xbd221bc0df020e 0xc6c0de8b1b17a6 0x1f3c5a584350632 0x79421b8809110e) (w 0x33e436f80371126 0x1464434877d19de 0xeec450850d0a3a 0x221c421855710ee)))) (q (q (q (w 0x15ec2be80271112 0xc3401780de806f 0x21da0f2c5011722 0x9ac2ab8a970b62) (w 0x281201bc57b006e 0x1f846c7886907b2 0xc543be8a57026e 0xba41848809172e)) (q (w 0x1a14346847305ba 0x1d647248bc90d02 0x1f3c1448283050e 0xdc01388871086) (w 0xa41c48311070e 0xeee2828a971042 0x2fc452085ef1131 0xfb44438843113a))) (q (q (w 0x1a6221ac0370aea 0x1a0431186490bda 0xe2418884670776 0x10d401b85750a0a) (w 0x79440443bb8cca 0x2284286897710d2 0xc4401385050776 0x2a5c41080290712)) (q (w 0xa44fc8c268053 0x3452014ca971042 0x102c23383b7089e 0xeee6bc85a483cb) (w 0xa41358c55004d 0x16d44e9889319ea 0x9ac01b84670c4a 0x114c42c44358052))))) (q (q (q (q (w 0x16d41dd8037086a 0x119c4e986251126 0xeee014826b006e 0x33bc37885150af1) (w 0x9d423b84730342 0x37a21acb4b083a 0x224a21bc1d503ae 0x3d42d2815f013e)) (q (w 0x208411b86d903e6 0x23cc58d838505f2 0x6dc21b88090632 0x181c135825104ce) (w 0x228421a8b4b004e 0x221c01b80290776 0x2e9204fc7cf1086 0x3bc34985e9008a))) (q (q (w 0x79c33882f901ea 0xe1411b86d903e6 0x1f3c18c88991636 0x9c12888871086) (w 0x10dc133415f9696 0x7940af880903e7 0xeec4508435013e 0x221c42187cf0c0e)) (q (w 0xa41358037004e 0x82c2f48898813f 0x216423082650816 0x27c44e846d0c1a) (w 0x119c013802904d6 0x12cc1334027806e 0xd945d440298c4a 0xe141a082f6806f)))) (q (q (q (w 0x19a41c2409f8302 0x248c159899682bf 0x361c1bc41e59952 0xeee5bc8180846f) (w 0x492227c689004d 0x1a2c01344998c96 0xd945498b1a8967 0x144e2c0894e89bf)) (q (w 0x145e282811f1845 0x246a28ec0ad0c71 0xd1a290c5530aaa 0x1556151873f04a6) (w 0x6e22c3c2a31789 0x3b440341b98426 0x18a434740ed8ef6 0x170e38f85c88b63))) (q (q (w 0xd1a2efc63f09f9 0x26ec39545e18ed6 0x368a2fdc7df07ae 0xf6423280030a9a) (w 0x9a4112872a8c13 0xdf444d461f9536 0x140c31fc3b70c7b 0x18fc23246898186)) (q (w 0x6dc344872b00ae 0x225434580270c3e 0x368c61d892b0bf6 0x2ec005800516c6) (w 0x202a30fc59f02c2 0x244431fc86b142e 0x30430f88950fbe 0x18fa05dc13d0176)))))))) (q (q (q (q (q (q (w 0x2ff439585fb0bb2 0x18f401340c1827a 0x119434581b7076e 0x176644a805704d2) (w 0x2022fdc13d142d 0x280c2f5408186ba 0x16041db8739191a 0x1cac020889b06fa)) (q (w 0xe1c18882cf1946 0x6dc0ea88950712 0x994134892d04d6 0x9c128833d1116) (w 0xbea0eac0810d16 0x202c134861f836e 0x2041ad829903aa 0x18f66de82688103))) (q (q (w 0x21ac0ea85fb1015 0x3045b180810c12 0x20604080bb03aa 0x167c0028ca316c5) (w 0x31b45e5892a83ab 0x25e45b18da31876 0x144bd859f03aa 0x2020eac68d0016)) (q (w 0x17ee435808181f2 0x202c3468da307ae 0x2254005834f1952 0x27942fd434f83aa) (w 0xd6c4058b81018a 0x75444a834f1946 0x2ec00580051092 0xadc15a833883ab)))) (q (q (q (w 0xb7c4bc8c6c856f 0x25ec0ea82b706b6 0x18f439540bb8176 0x75406085d883ab) (w 0x242060c0bb0d1a 0x308215bc003025a 0xce62d684630c36 0x21ac0eb80811015)) (q (w 0x162c132833907ae 0x9a406082b712f6 0x1a3434580bb03aa 0x1f3434886328103) (w 0x2faa05dc4130bca 0x1b441e286ed0fce 0x104c2f58219174a 0x2ec24e8495008a))) (q (q (w 0x17ac2f285f50bee 0x1a342c088790826 0x225434580271136 0x94419e888b108e) (w 0xe1a05dc08110b6 0x1502060c81f11be 0xcea0eac34914fa 0x1c9a15bcd3d11ea)) (q (w 0x31a444b43398472 0x5441b28348869f 0xdbe0a5836e8bb3 0x7bc15183131acd) (w 0x10945778e468bf7 0xace15980268c13 0x9a31ec65b004d 0x18a432f463f8c8e))))) (q (q (q (q (w 0x196e31486608c8f 0x9a2c5c6290b15 0x190c01346418c82 0x18ee31d80268c87) (w 0x12ea160c6290581 0x129c01344bb8c52 0x12ae2558026894f 0x12e225ac6290969)) (q (w 0x18a425e44b98c52 0xb1631482c4897b 0x9a15fc629057d 0x18a448046598cb2) (w 0x1986314895e8cbf 0x2ae2344c6291559 0x18a4574468b8c52 0x1a4658180268d1f))) (q (q (w 0x1eca369c6291895 0x18a458046e58c52 0x1c3e31489a68e0b 0x322a389c6291459) (w 0x18a472647278c52 0x1d2e3148c308e5b 0x35620fec62903f9 0x18a46b247518c52)) (q (w 0x188631486208eb3 0x124a3afc62918fd 0x18a437f44938c52 0x1dae3148a948dff) (w 0x1fc23b7c62916b1 0x18a466a47738c52 0x1df63148c148eeb 0x2dda3bfc6291779)))) (q (q (q (w 0x18a464447918c52 0x97e12f80268f2b 0x32b2094c129004d 0x18a4093479f8c52) (w 0x1e963148b72824f 0x93a3d1c6290f45 0x18a4637424f8c52 0xae615c80268f67)) (q (w 0x9a193c327004d 0x18a442f42bb8576 0x74631481d08f9f 0x9a185c6290615) (w 0x18a416144098812 0x1f9e6f880268587 0x9a104c6290411 0xfec01343298652))) (q (q (w 0x7960f2802687f7 0x9a15bc2b7004d 0x237c40f40279bea 0x41c29585de8c53) (w 0x177e198891511f6 0x19c23f7c55f1821 0xa0400647f198ae 0x1546bf4285850a)) (q (w 0x208602687f89013 0x2154421c5810bcd 0x32fc2f3484590a6 0x143443c4859809a) (w 0x82c2f6885890bf 0xd94316869a90c3 0x1a342f38dff178a 0x211410585ed10c2)))))) (q (q (q (q (q (w 0x283a316c5ed0416 0x21cc594877d8efa 0xec41d5862d0d1a 0x1a02430c24112b6) (w 0x1a6444d8649137a 0x14146168e0d0a1a 0x21cc43088650916 0x2114120859b0d1a)) (q (w 0x18b444785ed0416 0x153c1d884b88917 0x2c120860512b6 0x2ad420f486180aa) (w 0x2f1405382a70ac2 0x21fc29b895b085a 0x8ac02087c71076 0x223c245881d0482))) (q (q (w 0x18b42f6820b108a 0x320a153c48b0b62 0x13dc5518619175e 0x36a437f82670e0a) (w 0x2c2c581d71206 0x5ea20fc241044e 0x9741e1448b819e 0x161c405462d9766)) (q (w 0x2b441e345879046 0x1a603485ae90d3 0x161c32588690ce1 0x107c31680690b6a) (w 0x17b42d8860310c2 0xa9c2c58aa70416 0x5ea20fc241044e 0x13440a458781b6)))) (q (q (q (w 0x14ac08648619022 0x21de4e88bbe90d3 0x2fbc08d89b30d3d 0x1ec346887710fb) (w 0x2e642d785cf0c32 0x162c2f688b102fa 0x8940288003054e 0x107c301895b0886)) (q (w 0x17b443e48778482 0x2604632487d8d1a 0x298c728832b0586 0x2a8c43e89f10b96) (w 0x256c1d5887713e2 0x107c11282410c06 0x21f62c582a70006 0x2f6404e85ab1c85))) (q (q (w 0x1ec0db825b04d6 0x354170803f060e 0x27c4551887d02f6 0x180c1d5844310ee) (w 0xd54112860512b6 0x154028841f06a2 0x162c120820b0006 0x2e0c3b54355854e)) (q (w 0x17b45f786990236 0x65c245862d0d1a 0x2a8c1d3861917fe 0x162c11480690b9e) (w 0x256c2248603054e 0x8ac1ac83510c0a 0x21e2114c24106aa 0x218440e42a7809a))))) (q (q (q (q (w 0xb4c026878e86ab 0x20241b9869f0abe 0x2a8c16f860505c2 0x904115822717c6) (w 0x17b410582290966 0xdac65e834a85a7 0x202416988150f26 0x2f8c55182df05c2)) (q (w 0x8ac30282270416 0x8a4259844f0482 0x313c1598c0685a7 0x166c45c81e51546) (w 0x90430184b3044e 0xdae1358c3685bf 0x27821d3c8150706 0x142428280e10a02))) (q (q (w 0x2dbc38d867505f2 0x1eec2c285b5036e 0x15fc1d3859f00d2 0x21b443987fd0bce) (w 0x89c10585ed105a 0x9044ad842d0c06 0xb4c16f84b3089e 0x208440243a78452)) (q (w 0x3845f0863e883f 0x107c17a82f90532 0x19c433a86490a0a 0x2dbc2d4800b089e) (w 0x16d430c8267036e 0x180c113820b0bda 0x256c1d884b30456 0x8a416982df0482)))) (q (q (w 0xe0c1aa42d3874e 0xb4c5ec826b06ab 0x12cc227820b0bda 0xb4e11482410c06) (w 0x17b4169836b06a9 0x90430182270416 0xb4e11484b3089e 0x82c2f68319083d)) (w 0x8a4169831105be 0xdac18c87fc86d7 0x113c169831105be 0x2d38452)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,963884132261617799),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,247614606660330014823837515786),(16,10847144907794660253719),(18,2109625644654627951987072470450248),(19,1121515066619011186),(20,8892267506062165672111),(25,1515697),(26,14362787926),(27,127005874855995),(28,136904768463029),(38,486447589735653418),(39,544759510679549847462585991314),(47,1121499123834839191),(48,936862535705043083),(49,1450040),(51,136903090692231),(52,72846340961487379489980587),(56,544755278406032920444406988938),(57,63173310847859545213141137),(58,4888573282713417055802934101672075),(61,1425454),(64,9150517408498885935224),(72,1035930730847658123),(76,8120664119),(77,1859771),(79,32439351566358),(80,6107512851),(81,85232590958001442349342730),(83,7248511035),(90,544757697290793403921059741836),(93,9150620991290315456632),(96,1080966175620202544),(110,1080977165501472815),(111,126456119214201),(114,8892172917275381571719),(118,8855256894083166822423),(121,391845606865551379),(126,118477903405421912725274630),(130,7932973744041330139274),(136,117659959230615),(137,1026919683100868776),(140,1117024664419754118),(141,66528171884636),(142,14315123807346273828881),(143,9187523502580377649304),(145,128100688592943),(146,63779258589244),(147,9187460449436949430387),(148,75264524642085775422398578),(149,4462667441652123926058495919726737),(150,9150621008333282427014),(153,68915745429563624255717533),(156,7584055355),(159,15089733908563463725062),(160,123615100178949695544115210),(163,7718191139),(169,1040455772629557383),(170,65894058047274018295693338),(175,66528306077756),(178,68916815309192502525001883),(179,66497783078335928956305556),(180,819735405792378934),(181,1116994972370288697),(183,1085494517749383337),(184,69823878784447326914625681),(190,8892371075109162901638),(194,7674638263315548217480),(195,981897978934591576),(197,80273610948643),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,297137347494756763937762803746),(207,13282196227155414196269),(208,14905419600110310195234),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(218,1026919682832433320),(220,264949393987797704905381503010),(221,2089335797133173826439968242941962),(223,14351864157160289263626),(225,4243233078744281899050),(227,75264524628591471295561922),(228,10847144907794660253702),(229,10847144912192706764806),(232,6863013050369096867955),(234,4243165518150721036314),(238,1040455770481967273),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(242,72846304054465343981478002),(245,102158438020457321854566470),(246,1777756),(248,1080966727188471920),(249,100617126535289),(251,102266863739015),(253,109962371203209),(254,74962256293718162583183475),(256,7583948829),(257,981897980947316763),(258,8597025012095827361942),(259,136355549880457),(260,950359589014364275),(262,960671695807917995167299452962),(268,10994520702001000833034),(269,556721062227269493118080473903075984506914),(270,10994736881380184383498),(273,981901830648283274),(275,102266259734699),(276,130305953718387),(277,102266125508746),(278,102266259726474),(283,9187564043223831101620),(286,1026919682966642856),(287,1121530462130905259),(291,1035947767908229167),(292,119860593377327),(295,1040449725315465331),(303,9187564043223428407410),(304,131953543487632),(312,1116992772810178607),(316,819713960013152273),(322,8412526042863006523531),(327,66528037437487),(328,1777744),(329,15052993571943856226333),(330,481939041164943371),(333,32439284441130),(339,74961444137014482289942570),(340,11289668611578937106450),(341,11289920813158069854226),(342,3959767066),(343,9150666051479267565703),(345,100617462112370),(347,616566985868173859837609050226),(348,9187496482082192269426),(349,968387731620257906),(350,837769598330101906),(351,837769598330101875),(352,819754100241612915),(353,41377109964375070120017804639058575475),(354,837769598262722675),(360,123616834501696630471065634),(361,1117023013541601401),(371,8043600134497370824774),(376,79172421369905),(386,20106926475565551479324354600306679842),(389,6863013050369298194547),(391,1116978477213294620),(397,544992183451983894),(403,616564567832022154393968590962),(404,9187564043225575850098),(406,8855270421928506237040),(411,136904701403248),(412,277331515939561726011110653986),(413,75264524642111064458494120),(423,1117024664419123305),(426,65894058065284566434054186),(433,66528171491357),(436,63778855542829),(439,50033618182163),(441,12483526717),(445,12685099164),(446,517972787932479526),(449,3959881776),(462,8523229028602338467990),(463,119860660584619),(464,18777515918287162260417114904516165666),(465,14794739153262386675778),(471,1121528812863561843),(473,132505043869767),(476,517972787127312463),(477,222849156487367541195502927878),(481,1121528813869990059),(483,1116994974383554617),(484,12027664488512367419398),(485,12027736546106405347334),(486,98531217821736868208263240),(487,8892371099301170503857),(489,69823878815974173573562542),(494,1040455773166362759),(495,963883583378350214),(496,1035941177416278150),(497,64685206127272410331078795),(505,7584022607),(506,1121528812863619241),(507,1035947225669755014),(508,131957033328807),(509,9187514494833447780466),(510,8855094756801476255791),(512,53198934871697564581855366),(513,69818676072946879896428562),(514,4624936620792319960538468557439124),(515,69823399137573463825858662),(516,571993588077137183760985243750),(518,100609340956698),(519,19109802629869004883880630917278482466),(522,127007620407462),(525,12175256455500821782538),(526,8120508433),(529,616564264862611900152912478359),(531,113263389532298),(532,119860459298954),(533,119860593516682),(535,58830449418317),(536,58830449516621),(538,36573695756985131434524689),(539,100617059360889),(540,981898531844964490),(542,2332724718724998253256490438705158),(544,132505983885488),(547,7584055313),(551,1794162),(559,114363101438023),(575,6107553827),(576,2434171436923296868801944423374882),(580,1085494517279613073),(581,66497856869814173953056908),(582,1080985420496978064),(584,132505044304017),(585,8043748803866770071667),(588,544998784414605372),(591,12470404365078758055954),(592,12470512451469814947858),(593,12470512453668838203410),(595,118211795902578),(597,120410819158130),(599,1116994970223255607),(601,1532018),(602,981902380739747955),(603,981902380739747986),(604,963886882650996851),(605,981901281160478835),(606,981902380672106611),(623,136903693926459),(627,136351656525872),(639,972895730300797011),(647,14351864159359312510993),(648,66528171884635),(649,4243260102541874782287),(651,8560108997702591389783),(654,517967838720516115),(656,14315123812294747291714),(663,9187505488733100589209),(666,13960339651),(668,14497276099),(682,34758831188952601950822447),(686,7181254691),(689,15052993575241854238749),(691,1085487920612253835),(695,2312442301262406305528384630046738),(696,14832844956),(697,7584022545),(705,7248633891),(706,194621209362531),(707,66498779238556251163148428),(708,299615645683153614034453200930),(709,1859699),(728,14631256179),(735,544992186337779753),(736,2028404386283632045547957185093638),(737,117270232225656509930209318),(738,13282160193960348811304),(739,13282196222757367775272),(740,108807751488354105707266086),(748,6107390002),(749,3154452505),(750,1080992019110232232),(751,1121514517198987417),(752,16616688734915927820970547124394606598),(753,8486488680436113793171),(761,1338782651207984607975840436797446),(765,2332739577933629964770504813715502),(766,13429734148749316948012),(768,13893156952),(769,16108069036),(772,564566854351322172346376364171),(783,91812912316438),(784,569516195771272647961903939699),(787,1044962122311327951),(788,1080966175620202557),(790,9187564043226314039467),(797,16443531378),(798,136905640812658),(799,1099002567986659442),(800,15235440754),(801,15235178610),(802,69823436044572409723961478),(803,136355885252723),(810,1044962121035997319),(811,13724918087124272185396),(812,136905641074802),(813,134704402956403),(815,1103499570611110003),(816,1121523865061326963),(817,136355885252788),(819,62129655578671),(822,15052993574142812373017),(828,102266259505210),(829,1121528813870080169),(835,1121523865061097589),(836,8043753311868605218931),(837,75264524642111067210317939),(839,8523377665534265466995),(840,1121515066753458290),(842,544759813722733562251997175974),(848,14351864145614343323654),(849,1035945575932575878),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,4243233078744281964594),(859,986403780672307280),(860,1825580289944514897476308764278790),(861,3350811),(862,14499591230488700059682),(863,118203674746906),(864,13893214406),(865,14499591248083033849922),(866,3187043),(867,981886983817871416),(868,3186983),(869,51132592922694),(871,3186987),(873,9187519000082476769395),(874,3350827),(876,2271877479334687806636249575604240),(877,3186995),(880,3350835),(881,118479157797546218477649944),(882,9187460451637516640371),(883,80273610948675),(884,2028471242300489109506482273075206),(885,3187015),(886,14647165200672710262850),(887,3219787),(888,14942313105852063088706),(889,15052993570294320398402),(890,3285329),(892,3318087),(894,3187019),(895,8523413677836462268531),(896,12212194965348715659298),(898,6863013045421294633075),(900,1035908187906162790),(901,3187027),(903,75264487744112722489966707),(905,75264487744095128156168307),(906,2434136767347830231678982132613144),(907,1080944184179867760),(908,8117553794013985955987),(915,1080930438875078768),(917,1116972981198831736),(918,9150665987699942031416),(920,80273610948714),(921,1884387),(922,4169455099202062680104),(924,56631425966121),(926,127007553347719),(927,517946396499173414),(932,131955220938833),(933,616566683599636299254683041907),(936,9150666050922062151730),(940,6863017558368448749683),(942,614090803558139176332473483398),(943,7785363769252576936051),(944,6863008536317665861658),(945,132506722107595),(949,1117005965138223182),(951,9187564043225643245683),(953,9187564043223495450739),(954,6863013051470286495859),(958,569518312498405754068088193139),(959,571992983282041853086264336499),(961,62129588469840),(962,247605539200129040543652315146),(966,120410684907718),(968,1103481976277581939),(970,134704335847539),(971,810742502202245148),(975,1121523862913581171),(977,981904029939548275),(978,69521278372140892583215154),(980,96768768712843),(982,837749804301860922),(984,75264524642109967430238414),(985,1103501769634365555),(987,927821796849270862),(988,17780452848009836217045239751548026898),(991,981864992377716826),(994,114363102503051),(996,3959881757),(998,481935743771099215),(999,119861129666661),(1000,1121528812863414441),(1002,824242854582894678),(1004,75264524556531678234378434),(1006,13087653967),(1007,1040449725315375251),(1008,15052993573043837698114),(1009,277330306866150144393750085666),(1010,9187577545775973195927),(1011,968391028141899890),(1012,131955221184624),(1013,1121523315976560841),(1014,136353267695736),(1015,481935193209544730),(1016,8892123371628542197816),(1021,7583793169),(1033,1117010367815032890),(1050,2454431560583041301546289728946210),(1057,517973337956999210),(1058,8486430078658799058986),(1068,69521277926230652866912298),(1071,1117012560395837527),(1076,75263639126312641648279686),(1106,62127709175878),(1107,8892357580805170053314),(1109,945858186396508249),(1110,1026942225639678146),(1111,13893189833),(1112,9187564043226314096814),(1115,6107389974),(1116,132503433502889),(1117,113813212446865),(1119,8412692696941886718105),(1120,544999334170386520),(1121,1035947773545725979),(1122,56825306493165181198278796),(1123,132506990280796),(1124,13893189703),(1126,74962256293719262832951494),(1127,1040456872678252694),(1128,1026940026280861894),(1129,1121499123901980838),(1130,8412670175645416308881),(1131,1080961228623446157),(1132,463901001410535466),(1133,13893156945),(1134,7583760431),(1136,5050916742488428102899810526437434),(1137,1080983769819512859),(1138,120410416398475),(1139,8120885328),(1140,1117010367814959162),(1141,66528037437488),(1142,7637848342013284106256),(1143,614087780763920707214635647055),(1144,2312442300960211771139970346336296),(1145,66524144877606),(1150,9187577558973267247304),(1151,132502896615594),(1153,1044962122311065775),(1154,1121523864993988761),(1155,963850593868234838),(1157,707150362641645626),(1158,8523382168583667310797),(1159,463919145969901590),(1160,1040432131183337622),(1161,1117010367546597430),(1162,1121530462063755417),(1163,614054529363309102598229131288),(1164,1121496924475826326),(1165,14315123807345938333762),(1166,986407080079843475),(1167,6752183951195412414550),(1168,14430003350),(1169,127005875372207),(1170,8892317046209499684962),(1171,4243215053349246623782),(1172,132506654728361),(1173,1035945575462789254),(1174,127005875364010),(1175,393245),(1176,10469851197),(1177,15503745190),(1178,62129588363324),(1179,102816149790859),(1180,4026982425),(1181,972895731307700371),(1182,118211795427475),(1185,1080983771161509969),(1186,986406529787338887),(1187,1080983221473689744),(1188,66528037503032),(1189,131955691233424),(1190,481918149437284378),(1191,508965588342366287),(1192,3758481425),(1193,11745411121),(1194,118211460325511),(1196,14351904695604249509894),(1197,15906472108),(1200,8855405529915917942896),(1201,2170465435547780508135207559380998),(1202,136346555850807),(1204,66528171671602),(1205,102266461053066),(1206,136351656902713),(1207,1116994973847191595),(1208,8892357580805304344770),(1209,66528171753532),(1210,463924642386993199),(1211,8120623152),(1212,12685009069),(1213,11745444009),(1214,517946946456313882),(1216,119310837670039),(1218,517972787932512298),(1219,120410684915919),(1221,15089945614031377539106),(1222,62129588371516),(1223,131951059410991),(1224,62129588273200),(1225,127008023109834),(1226,118211594215559),(1228,8120926295),(1229,1085485721589465289),(1230,96768768565387),(1234,6752183927553227538483),(1236,8855225379884650250384),(1238,517946396431958042),(1239,136351656902704),(1240,66497856761726133561598091),(1242,7584178193),(1245,113812742299787),(1246,9187505471138766872729),(1247,100065222246447),(1248,100067236249654),(1249,5838684185),(1250,100617461899411),(1251,66528171720760),(1252,6107578442),(1254,8043744299717789376590),(1255,62129588420682),(1257,1121528813870252208),(1261,58829979639837),(1262,9187564043226448634064),(1263,571997214079711165617330774162),(1264,14362820694),(1265,3959660566),(1266,1040449725517127830),(1267,1121515068766748853),(1269,62129655570505),(1270,62129655578703),(1271,7453250304037310570635),(1272,1085494518957400233),(1273,1121528812326477993),(1274,720925),(1275,16174932169),(1276,745560),(1277,48384350666807),(1278,544997684231815238),(1280,1712220),(1283,113813010128967),(1284,9187577554574280941721),(1285,1121530462130856089),(1286,1712219),(1287,8486475169637500305608),(1288,109413756493959),(1289,8486322008206566809616),(1291,5838921754),(1292,6174662673),(1293,75264192600716640590872729),(1294,8892168412026620747834),(1295,1121523315976364201),(1296,8560329705974331482318),(1297,1040455772629491847),(1298,1121530463808970968),(1299,13892198475),(1300,745552),(1301,1080992019110232231),(1304,891353100192596835057327996998),(1305,517963990832963606),(1306,1121530461929537689),(1307,47832514355250),(1308,72845861242548222224588903),(1309,1026942225639629000),(1310,73752592536779443454320793),(1311,1810512),(1312,2434171435411844410366175868420162),(1314,508963388580814922),(1315,128101225758808),(1316,1040450275608510671),(1317,1121528814205984976),(1318,120410483581133),(1319,132506722107596),(1320,517963990832963654),(1322,2454453842597238586166346861051922),(1323,1842027227269890082),(1325,9187564043225576104141),(1326,1121499123834757255),(1327,123616539322239865447612450),(1328,12507189738243388162054),(1329,1121528813870399686),(1331,1450044),(1332,132506722107452),(1333,1121528813869301819),(1334,1121523865060548665),(1335,12175256455500821782571),(1336,9187564044322335940742),(1337,284756435575738609520355852314),(1339,884803),(1340,4280162597887810429010),(1343,262473513392659557448776220682),(1345,7158178969948368552070),(1346,277331515939597768003812868140),(1347,2353036844632617677339224235900994),(1348,2028404386284037891935276309233670),(1349,2271877487495047783011337424404514),(1350,8855473083357954695207),(1351,2068998919981883390543564107759622),(1352,9187559539076595622088),(1355,483376),(1356,532372856547274895651708911754),(1359,108807788399861599707005000),(1360,1040432130981806140),(1361,130304208887976),(1362,972895730300936330),(1364,544998784414605404),(1365,63779258589276),(1368,1085494518957547718),(1369,1085494518957662409),(1371,1121523315976626377),(1373,132506990485703),(1374,972895730301067417),(1375,9187505488733838868674),(1376,1012659133566734209357168435218),(1377,20106926473090276269509791982956380226),(1379,128100017422374),(1381,11812552750),(1382,99740291233318485568880710),(1383,1049453076278992994),(1386,297137347494716228791800496162),(1387,127008761258150),(1388,30226060373199390167662626),(1390,119859250954267),(1391,132506722107599),(1392,981834200749826091),(1393,463919145969926223),(1394,8120926268),(1395,13826023471),(1397,132506654998729),(1399,8412710713539151020189),(1400,9187559539076192723097),(1401,123616354679162591376637986),(1402,522480784196984851),(1403,2207046511436774618066400667696992010143156437898893058120),(1404,66499000730108219589451930),(1405,9187577545770603692070),(1406,655389),(1407,119859250954262),(1410,108809485518330779562426408),(1411,1515568),(1412,136905574121529),(1413,63227757641747),(1414,75264524556531677361733805),(1415,116009685147786),(1416,1040450275608289415),(1417,8560329705974532849870),(1418,972895730905047175),(1419,29922832695026112912244742),(1420,7584047183),(1421,483384),(1422,265742617873309737),(1424,1026940026482221263),(1425,96768433111086),(1426,62129588469839),(1427,130306088231117),(1428,1777755),(1429,132506990280785),(1430,132506655072457),(1431,5839126553),(1434,98531217830747915955060808),(1435,968382784086392978),(1436,66528171851864),(1437,8043721782272227156106),(1438,64383048328715367900954771),(1439,11812593707),(1440,62129588265008),(1441,1026938926433222791),(1443,113261911916591),(1444,15089733922307694616582),(1445,991285),(1446,753717),(1447,14315123789751940145186),(1449,14942272563556993163270),(1450,3959857177),(1451,14905419600110645796898),(1453,9150404814659709632569),(1454,113261912653878),(1455,132502896590993),(1456,981904030141407378),(1457,1035927981598785670),(1458,109413152407687),(1459,102266326794378),(1461,132502896558225),(1463,128106460790951),(1464,1117024661197946937),(1466,11745443879),(1469,8597218681173656813736),(1470,118211393175753),(1471,193138595101796551330933850118),(1472,873796744135131270),(1474,66496823744058005491163275),(1475,15052993573043099418649),(1476,136123914136696357036982884273683326713862),(1477,7583784977),(1478,62129588273199),(1480,1040432681274695830),(1481,873794544776331398),(1483,3691380761),(1484,8523413684433464967302),(1486,1040455773166624934),(1487,69823804979453883109982342),(1488,127005875372078),(1489,125908511481958),(1490,163425616307353245215308726278),(1491,111611906711650),(1492,127005874855996),(1493,66528171851832),(1494,3959808017),(1496,114906549289008),(1497,1121528813870399654),(1498,1049465171377447046),(1500,131951059927119),(1501,131955220938864),(1504,48384350765111),(1505,1080966175620202523),(1506,3959832618),(1507,117658214400080),(1509,968375087236817043),(1510,837768498281513018),(1511,8412526042313250930856),(1512,56826413423925238221193362),(1516,132506721845420),(1518,8523413693231168536710),(1519,995415378779332754),(1522,131955220422673),(1524,1117012564556595289),(1525,481935193277063238),(1526,968374537145409671),(1527,14631010397),(1528,7583932464),(1530,1040450275608486038),(1531,56826413423925238221193367),(1532,1035927977571672118),(1533,4243215057748434214934),(1534,127005338452103),(1535,127005405601927),(1536,1044962120163614886),(1540,7584055375),(1541,3959816237),(1543,1121528814205984944),(1544,481935743771074586),(1545,8892357580805304238225),(1547,131957033476281),(1548,486447590205251631),(1549,1121523315976298665),(1550,65894353330339971014918343),(1551,517964540790104138),(1552,1117024664621293736),(1553,136349643120727),(1554,136353804386393),(1556,9187564043223428407462),(1557,616567892931419408538531381442),(1561,96768768655403),(1562,56825417187133271686398026),(1564,15637799081),(1568,1080977172481056822),(1569,8043302896922971029554),(1571,100617126207534),(1572,119311374590104),(1574,517972787999858726),(1575,9150670554525783654568),(1576,8412539555311223431340),(1578,11812593703),(1579,132502963716201),(1580,16175112368),(1581,131951865233456),(1582,69521278372141447976665222),(1583,75264635363083714307678358),(1584,9150666051479267508390),(1585,1121530463808970936),(1586,1121523862846480534),(1587,981884784526180375),(1589,6107553869),(1592,481939042305957930),(1593,132506722107533),(1594,132503701938349),(1595,128103306305670),(1596,123616834470147793982201890),(1597,71333523232276441975726225),(1598,66526292623430),(1601,74962256293718160435437736),(1602,8412557571359201657000),(1603,1026919682631073959),(1606,247606446115881703097323814922),(1607,1116992770998689846),(1610,8120655927),(1611,6899906541816393212058),(1612,68915671629080378624761991),(1614,100617126535303),(1615,1117012560395591735),(1616,6899906541816393212043),(1618,8855378505021028368525),(1619,968375087236792467),(1620,1040432681274720431),(1621,114363102224523),(1623,517946396499173398),(1625,98967590600810),(1626,1026919682631098536),(1627,927840490828922958),(1628,8486430115490425069607),(1629,828762948898177171),(1632,8486322025807343845510),(1633,117659959230487),(1634,837769589873303595),(1636,837753101695549498),(1637,9187523502031762817175),(1639,810742502202146832),(1640,1035926881885814886),(1641,14795212040019890470978),(1645,47832514355238),(1646,7583793199),(1647,1121528813870227632),(1648,1819518574713471015),(1649,1121498024188764299),(1650,16711983320),(1651,1067467472507240593),(1652,64987511238522682488291475),(1654,8120926267),(1655,1824012830908153922),(1656,8120664089),(1659,2434178864865948503441732438204450),(1660,1837523629790265410),(1662,8120819785),(1664,119860592615502),(1665,6863017558368784269427),(1666,544999332492484681),(1667,16949685328359529442341665865445228578),(1668,9150666051479267565734),(1671,117657945956491),(1675,12470512453119216607250),(1676,14351864159359312551942),(1677,1450043),(1679,62129588420650),(1680,1338198536158840947394878955173489568173621282),(1681,66526628143177),(1683,1080977167850733616),(1684,30239925387271),(1685,270248417060904986),(1686,247616118039010507887974088738),(1687,2957639),(1688,481918149437308975),(1689,1035927976699158551),(1690,8523382168583599734931),(1691,2292159898610926742703633380810786),(1692,10884029392041627942946),(1693,1080966170586767418),(1694,1121528813870252205),(1695,1121528813869506649),(1696,1515580),(1697,1515579),(1698,131953073455164),(1699,7583785007),(1702,1823994136123162642),(1703,9187564032778806075537),(1704,1837523629454778434),(1706,1747451637175648290),(1707,297137347494716231541116469282),(1709,19940691821695221934719340174572306466),(1710,517976086736068650),(1711,127005875363889),(1712,4464634540576004128841),(1713,30225580694797580841009170),(1716,1116992773615460380),(1718,282270278373146871828672757766),(1719,136354072559709),(1720,102816082665617),(1721,75264229273503114548084790),(1722,5839020054),(1723,11812519982),(1724,401447),(1725,481917599077490714),(1726,3691323409),(1728,113260167282749),(1729,508965587872350237),(1730,222853085791537283609668050962),(1732,47834058006550),(1733,131951059927087),(1734,9187527987483609186358),(1735,128102769434758),(1737,136353267253295),(1738,517946396431851546),(1740,981868287690743863),(1741,7785373756),(1742,1121528812259319953),(1743,1121530462130839705),(1745,119860660584586),(1746,981886985562406939),(1747,6107619353),(1748,1040455772025577647),(1749,1116992772810154000),(1750,7158165463545855164550),(1751,119856431865872),(1753,1117024661197520943),(1754,1080983767806246939),(1755,50583642497083),(1756,113262180384815),(1757,1425487),(1758,981898529428553863),(1759,1712216),(1760,836881924263586380632608612425),(1761,270248416523968538),(1762,6107389999),(1763,8121000024),(1764,1121528813870317752),(1765,981902378725490711),(1766,1085497266461343889),(1768,7584022601),(1769,517964540790104090),(1770,12027736552154121953286),(1771,6107537434),(1772,517963990765748250),(1773,30226576909058900492615714),(1775,66498483964537087903039633),(1777,6107619387),(1778,1116958686003912803),(1781,66528037232687),(1782,16949685320931284633034605010952142854),(1783,11811536939),(1785,8855274888140710928435),(1787,463924643528040486),(1788,1121515068766724249),(1789,2028404384168011874736454016098322),(1790,131955220652110),(1791,1035930176594927674),(1792,1117005969499996217),(1794,75263491412736369298186390),(1795,1080962878159519856),(1797,594245071879327059109264850984),(1798,14630600797),(1799,3948067134974747607087),(1800,5906227217),(1801,58829979664395),(1802,4243233079294842822703),(1803,131955220676655),(1804,119860660092999),(1805,1085480771773636655),(1806,113262181335098),(1807,1080966172666880043),(1808,981883686357368922),(1809,136905372786883),(1810,1116994972370542650),(1811,14631010392),(1812,136349911810141),(1813,113260167405615),(1814,131951865233501),(1815,5050914270840438401461761145094198),(1816,1117024662808887388),(1817,1080977166441234492),(1818,14497112150),(1819,126457662455855),(1820,8117553800061904306330),(1821,1695939),(1822,981886983012212758),(1823,50033282596923),(1826,1116994972639232047),(1829,1085494518219399318),(1831,8560329705974331457736),(1832,75264524642109967228846280),(1833,517963990765748283),(1835,62129588011025),(1836,136353267449976),(1837,981898531912073351),(1838,1040455771018895529),(1839,1080981568514555993),(1840,963872585039945786),(1841,66528171802674),(1842,107212048482320),(1849,15052930516600733884422),(1850,981863891188031569),(1853,9150548929847785488473),(1854,1117024663345430617),(1858,896282853884354658),(1860,62129655382033),(1861,7674638256168789745799),(1865,7674638251770206314632),(1866,62125561430054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577395 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c42d82a71135 0x8a4227820b0bda 0x97c39982b8854f 0x9ac188835484bf) (w 0x2a8c31e83c318c6 0x256c221822713e6 0x113c1208603054e 0x17b410582290966)) (q (w 0x1864584835485a7 0xb4c0f0826704d6 0x8ac001820b0bda 0x27cc551825f0c7a) (w 0x256c22184b3044e 0x113c1208603054e 0x24446e542278452 0x11f4593422981c2))) (q (q (w 0x89e113824112b6 0xa9e3cd837d0f31 0xb4e40e837d1035 0x89e12082270c05) (w 0x184a120c5b71899 0x1c320cec615033a 0x278424f8abf19a6 0xd563af84fc85bf)) (q (w 0x207440d8e150fe5 0xe9e23a8d3686d7 0xf0e40f83f31021 0x32ba20fc3f30ff1) (w 0x110e3bd8807062e 0x27d2224c2a31af5 0x201a284c7870a0a 0x330c48745a987e6)))) (q (q (q (w 0x21421e45cf9006 0x18160238dd88c07 0xf9c29086a1029e 0x3c407b857d0af2) (w 0x2ca43fe46199466 0x7f44f0469f8d1a 0x130c3198b350afe 0x1af435886f70de6)) (q (w 0x200c3fc838706c2 0x201c46083f30c1e 0x1fcc3fa87a70ffe 0xfbc28285790866) (w 0x202c3348323063e 0x141459c880a8987 0xd8452f83888aff 0x193c0af86690de6))) (q (q (w 0x1ffc696415f8c9a 0x29a2307c7f50f4e 0xc8c261860f06c2 0xfbc0af8673063e) (w 0x119c219857f0b6a 0x1ffc405857d0af2 0x1fcc28287f50f4e 0x90c1bc415f8d3e)) (q (w 0xde622787fc8487 0x2ac2261cb1b0fe5 0x383c44a457f9576 0x9bc6ad460f9046) (w 0xbdc01082f48c9f 0x19a623e8a4c8043 0x102c4c2868d1989 0x1c6e402880308c2))))) (q (q (q (q (w 0x2b0a3ddc723153d 0x10cc2b0866f07de 0x202c64785790afa 0x1fd43ff859f1162) (w 0x20262c588070a0a 0x14144048dbf0e35 0x14146df471b84a2 0x270c1a181249043)) (q (w 0x102c4e785e90c56 0x2cd40b481590a9e 0x20842f7859f0e7a 0x11d448d86eb100a) (w 0x1ffc2be84330ac2 0x1d9455f80350fea 0x1a343f986090a5e 0x1fdc40083b5099a))) (q (q (w 0x14142bc85510a12 0x85c20d4861889a 0x200c5fc88430bca 0x14dc34687f310c2) (w 0x246c37e88050bde 0x15e4219856108ea 0x1ffc22685050afa 0x29bc2f248618fea)) (q (w 0x20144018bf91086 0x246c40386fd0bde 0xeb41f287eb0fb2 0x1fe43fb87f50ffe) (w 0x249237ec58b100a 0x293c2e58d8d17f2 0x1fe437e8861100e 0x15842be84331042)))) (q (q (q (w 0x14144fc87fd0af2 0x14142e780348dfb 0x274c0198c628fb3 0x20841da84d70fb2) (w 0x1fdc400852f157e 0x15f437e846d100e 0x176c6ed44d78a0a 0x122413587d7070e)) (q (w 0x1fd43d387ff13a6 0x201c3a084d70b9e 0x1bf4236846f08d6 0x14142be85791042) (w 0x14bc3b28abf006a 0x2cd2244c7f71002 0x323c3dd44d7892e 0x202c3fa87ff19de))) (q (q (w 0x1226244815e8b9f 0x1ff42448a4d083d 0x14142be846713f2 0x107c4048bf8883f) (w 0x202457b88028dfb 0x1bf40af8665100a 0xe8c3868cef0e46 0x107c38d87f908d6)) (q (w 0x15f44fc87fd0fae 0x14142bc85610ffe 0xe8e3fa8489085a 0x201c3a0828919bd) (w 0x107e3fc846d08de 0x1bf60ac815d02d1 0xa240c1812b1d16 0xfcc23788070e82)))))) (q (q (q (q (q (w 0x15f423385790aa2 0x29343fc412b8a0a 0x14cc1d185090256 0x119c24483b10756) (w 0x3762095c5050afa 0x8c078891b12b2 0x28cc2a9815107ce 0x15f409587fd05ce)) (q (w 0x1ffc28280350af2 0x122421687f50f4e 0x2012011c69f0fe6 0xd342a286310bd6) (w 0x4ae0a88045008e 0x1a84336811d16fd 0x39c071812b0d5e 0x15e42be88b70aa6))) (q (q (w 0x1d943fa87a70ffe 0x1a7c3f980230a56 0x4761d1850504a2 0x4ae233890d083d) (w 0x1fe404286af1aa1 0x60400b894501c6 0x1e9c3ff813d0dfa 0x1d9424485090fea)) (q (w 0x4743fe80230a56 0x7ec04e441f8a0a 0xa246a7822b04c6 0xfcc3a0880700d6) (w 0xc4a287f91c22 0x119c1d883ab0fee 0xa2466042638afa 0x108445d453393e6)))) (q (q (q (w 0x14cc40383f30ff2 0x108457c845a8a67 0x14cc3a0846f0ff2 0x119c095841f04c6) (w 0x4743fe856d0afa 0x142428280230a56 0x57c34f83a30912 0x47661c81b48047)) (q (w 0xafa095c4cd0969 0x16a43fc415f85b2 0xb6626784b484c7 0x14c47118cdf0769) (w 0x119c4e987488747 0x2894171833a883f 0x122614382831b92 0xeba229c4530af9))) (q (q (w 0x872284ce510f62 0x283430e4531846a 0x1a34437859b0b32 0x206468d8c588a67) (w 0x14344a445338a66 0x42c0e8459b8632 0x16a61d3857a83a3 0x33e2249c10b0925)) (q (w 0x16342f782d113d6 0x221413d88310f82 0x2a5c440861d8a66 0x14cc44288190272) (w 0x6cc0d881ad19a2 0x22146a3807a8cdb 0x2d6a34fc8190a66 0x167417a83110cfe))))) (q (q (q (q (w 0x6dc0d981b1035a 0x20042cb85990b5e 0x1a7c48188010546 0x19b440c85990b2e) (w 0x155c227886e8b2f 0xd942998885131a 0x165e44085971032 0x3024592827b0741)) (q (w 0x1f042c68b4107e6 0xe8629988851062 0xe2430981f514ad 0x163430e8cf9070e) (w 0x17bc4f588310f82 0x34822ccc533110a 0x2d341b884c908e2 0x263455585790af6))) (q (q (w 0x21445d189eb0b32 0x1f042c685ef0742 0x221444084e31062 0x2aa22c6c6650a66) (w 0x21445d184b30b32 0x22042c6888d0742 0xe862cb8533110a 0x21ba299c4791d11)) (q (w 0x16362cb85570d1a 0x6cc2828ce51cf5 0x15e41d081b1035a 0x1a3425e41ad8b1a) (w 0x1f9412741b18966 0xc741c441b391fa 0x17ac043896304aa 0x12cc2c085db0142)))) (q (q (q (w 0x10943a68e3d0eaa 0x1d1439b80150ea6 0xe8603e840b0e9e 0x167c12784150811) (w 0x49c678875a8813 0x38f4259835b06ba 0xc0c03e83010e6e 0x109402c80570812)) (q (w 0x118c1cc83a10c8a 0x13d458a810708ca 0x1d0a1d0c0e1017e 0xe1c1ae835b116e) (w 0x62461a44158e9a 0x1636247854515ba 0x60419080790b81 0x1dc440a83610712))) (q (q (w 0x163441687bd10da 0x14c1c3835d06b6 0x9ac1348303082a 0x109402c805704ca) (w 0x13d458a83991726 0x41c1d0807b017e 0xe8607084650816 0x121403d88dd12c1)) (q (w 0xe6418884631726 0xe8405f84f5162a 0x163646e881e882b 0x102426888fd0259) (w 0x118c46a84850906 0xc0427a8b150732 0x105402b84250742 0x238a20ac1ad08ca))))))) (q (q (q (q (q (q (w 0x46402f86830246 0x1024183807b0302 0x2c541cc80e104d2 0x17e268846709ea) (w 0x28ac204c6830259 0x165c0d981fc8b2f 0x134427a8b1500be 0x121424184a70b16)) (q (w 0x10541cc846311aa 0x15c02c84250742 0x10546d681ad08ca 0x2fc1cc84f5162a) (w 0x278461284ec80bf 0x43c03380070367 0x17c05f848f01c2 0x13442ee8a08821f))) (q (q (w 0x235424284831cf6 0x1f400a846309da 0x69c0d281a3091e 0x23420d1c1ad0732) (w 0x2e4c03d81a3099a 0x38408781030faa 0x6b402f80bf0732 0x19c24781b2821f)) (q (w 0x40c2d9819b000e 0x38408785b30336 0x40e587805f017e 0x43e029805702e9) (w 0x25ec5bd83010811 0xc1f1892d04d2 0x12dc26883ad16c2 0x15c02c80bf00be)))) (q (q (q (w 0x60c71e41758206 0x5d403d8aff021e 0x134c5ef8d0f01c2 0x17c08181b1096e) (w 0x40c4728465017e 0xedc24784f080bf 0x2fc07081b113c2 0x2e1202fc05f09f2)) (q (w 0x362c03d41038306 0x454016878c82eb 0x1d520d1c05f017e 0x6963a087531c2a) (w 0x6020d8c27100f5 0xb472d41b39786 0x12dc1d8805f022a 0x15ea0d1c0bf0346))) (q (q (w 0x13e423242719b5e 0x368a1d0c54b0346 0x10561d0840989f2 0x992241c39f04d1) (w 0x162c5cf83cf073e 0x165e1cf8b6289a3 0x78a268c4d103c6 0x338c48a4599973e)) (q (w 0x73c6b881fd001a 0x6b401585990122 0x119402b810315fe 0x43423184d11296) (w 0x17c0708aa50056 0x134c2c580bf0f66 0x13d427c8689099e 0x2bfa015c3a10346))))) (q (q (q (q (w 0x119202bce3d0206 0x26ec02b410f821e 0xc086848300f6 0x133c26980bf01c2) (w 0xe8427a84f90d12 0x15e02f81a30056 0xe8402b84090345 0x13e4111868880af)) (q (w 0x88e1d081a309ea 0x10265f788db0af5 0xbe42da86831b55 0x270450981a50242) (w 0x1f42048103021e 0x43403d8181027a 0x15c11180030122 0x134c267802b173a))) (q (q (w 0x38434487b30b16 0x13e427a805f017e 0x12cc015c1a30742 0x38f42cb807a80af) (w 0x1904313410f8006 0x43c2cf840707fe 0x6b4253839911aa 0xe84070805708c6)) (q (w 0x17c0d184f90056 0x113a015c1a3082a 0x234202bc4b70972 0x17e0d684f70a4a) (w 0x2412087c7330c7d 0x6b41da41218bae 0x6960d688be8347 0x2332111c1ad13bd)))) (q (q (q (w 0x6b446843a1835a 0xffe0d689dc876b 0x32008c1ad0021 0x6b40e3400d835a) (w 0x10260d6868a838f 0x22b220ac1ad157d 0x6b45774483835a 0x133e0d6852e896f)) (q (w 0x233a268c1ad1685 0x6b408944f5835a 0x13de0d68b208227 0x28ea292c1ad12e1) (w 0x6b45e7452f835a 0x16660d68c848b2f 0x5922cec1ad1931 0x6b465a4165835a))) (q (q (w 0x17760d689bc8bb7 0x6d230ec1ad1825 0x6b409941b5835a 0x8f60d6823c8267) (w 0x2352202c1ad0809 0x6b46284641835a 0x19b60d68c868c8b 0xf4a0b8c1ad02e1)) (q (w 0x6b419d43d3835a 0x1a0e0d688a68677 0xada0f2c1ad03c9 0x6b430442b7835a) (w 0xa160d682848c13 0x47216fc1ad05bd 0x6b41d1411d835a 0x6b60d684888747)))))) (q (q (q (q (q (w 0x13040578a610945 0x2241e0890f09e2 0x31ea244c1810086 0x132c67b42818502) (w 0x4944c68385070e 0xcac2ce88d28947 0x13cc1fb44cb835e 0xe3c59f85ea87ef)) (q (w 0xac5fa459d8726 0x292c423468b9492 0x29dc23385ed12ee 0x9ac1c7838d08ae) (w 0x16764128dbb0b3a 0x1a7e52d84150d15 0x20b41c8838f1391 0x35d23a4c68d0e37))) (q (q (w 0x1b040d2476581f2 0x69634583d70716 0x4f40a180710f15 0x136424281810312) (w 0x1b0423188e509aa 0x20b434583d7076a 0x6943b480e9116e 0x1d2440687651052)) (q (w 0x5640bb41a58b3a 0x17ec54b438b896e 0x20ea26ac3651636 0x22c41241a5834a) (w 0xe441c78e3e89b3 0x82c5ba85a68b3b 0xe4c1c7838d0bd6 0x17ee0d288371076)))) (q (q (q (w 0x20dc2fd89750fb5 0x6961c9838d034a 0x17ee1c8838d18f9 0x1a2c1eb86c10829) (w 0xe3c4e7883a8d83 0x6960d2883f0726 0x2034227859d1059 0x15442bb459d8966)) (q (w 0x1d2628284de8aef 0x16741c883930c71 0x1d923c5c2990ecb 0x234c406478d934a) (w 0xe1c1c483410622 0x1fd42d381b70eca 0x20dc1c68393034a 0x95c13387da8683))) (q (q (w 0x37c423834104d6 0x20a42d3810b036e 0xe4c1c6818109e2 0x20dc0d287f50722) (w 0xe3441b878d01c2 0xd060d287f50726 0xf5c37388e50e35 0x3846ba88290212)) (q (w 0xd040d287f502a6 0xd021c8c59d0b16 0x2464423439389ea 0x3ac14c87690bf6) (w 0xe4c4148d750eca 0x13640d287f50722 0xe4e4a983888723 0x11bc41f8b6b0e89))))) (q (q (q (q (w 0xe3c1c68457114a 0xe443ed834103ae 0x24421c6c1a50fea 0xd041c887db0f16) (w 0x20a21c7c1a50fea 0xe3c0708d75049e 0x1f6c0eb838d104a 0x6943fa859d0722)) (q (w 0x29742ed41a58682 0x13cc60e424f8996 0x69407181408683 0xe3630e86228283) (w 0x13fa1c7c27d0711 0xe462d08639076e 0x132e3db8b931b75 0x1a12018c2070061))) (q (q (w 0x12a459e4207882a 0x13fe242895489b3 0x16a22cec6e909d9 0x27ec01a45a9834a) (w 0x34d22fdc3b707ae 0x325440f41098212 0x2372373c807113e 0x1aa238dc8571c02)) (q (w 0xbe417a81bf0596 0x9b413782570106 0x1f2c4418db312ee 0x6945b8889f100e) (w 0x1d9607084f48e8b 0x10c0a5801f151d 0x28cc0c084f10a16 0x35823b4c1a5092e)))) (q (q (q (w 0x163c2d045bd8b7a 0xa0c586478b8b22 0x64c6fb87c28f1b 0xfa45f547b1831a) (w 0x1ece0d285750a42 0x264a3ddccbb1a05 0x14ac0fe44398872 0x2d543dc47c18d16)) (q (w 0x18a406087c903de 0x1e7440f88830f96 0x18a41c247c9834a 0x207c6e180c08faf) (w 0x7bc6fd47d98c52 0x1f5c060829f0462 0x1f2c0c083490696 0x694314881f1106))) (q (q (w 0x4f4052844f0183 0x23c20acc15902c2 0x1f5e1c3838503de 0x23123edc7250b89) (w 0x114c277406b80d6 0x1dec0758e5f08a7 0xd223fac8670fcb 0x18a640f86291786)) (q (w 0xcc4196877f0231 0x59c2b6840505fa 0x2e0405b844f0306 0xac4002800b0026) (w 0xa643148bb902b2 0x1e720b3c7e910ae 0xcb60c182b193c6 0x4c401d838b0561)))))))) (q (q (q (q (q (q (q (w 0x4c5c080b7065a 0x3e401dc0050016 0x57c403881f1776 0x59c22782bf05ae) (w 0x3b4221413190ce 0x4c4433844f103e 0x317c17e8b6681db 0x4c5c08973113e)) (q (w 0x207c1b280050016 0x312447e875082cf 0x109c1d583df1b52 0x162c0b385510a9e) (w 0x14005829902b2 0x3b4098844f018a 0x320a076c8571b76 0x2f1470f807b1c5e))) (q (q (w 0x24742cf858b0dfe 0xa6422782ed0bc6 0x2c0098b81103e 0x2dc43964167800a) (w 0x14ac49c877a8563 0x13f428283650562 0x3b40b3844f100e 0x1400580131702)) (q (w 0x153a076c81f018a 0x168421083ef0aee 0x141416f83b7082a 0x29427e85030ea2) (w 0x131427185371106 0x22442c086350c72 0x3b414c88971a6a 0x4c5c080c502b2)))) (q (q (q (w 0x69422780050016 0x33840e286ac81db 0x69407c8a3705f6 0xbf60eb8b6685bf) (w 0x350462f432d8016 0x1ec227832d0ea2 0x207c44b83651a62 0x2c0098b810532)) (q (w 0xec3bd438b800a 0x9941358297172e 0x6ac0d782d70456 0x201c0af82bf01f2) (w 0xd94698807b0716 0x207c0058299089e 0xee0768867112e 0x2d9a060cbc30181))) (q (q (w 0x3e434680ed8c3e 0x244440f88070546 0x142a586a30d1a 0x219c062844f0016) (w 0x2fe0ba80bf0962 0x57e0d28d6304b5 0x12b405f8641130d 0x2940af40bf8026)) (q (w 0x2f1414f88830f96 0x350c1834175889e 0x2f1414c8175036e 0x5d603d8e1f103e) (w 0x207c44187cb0371 0x5d440382a3034a 0x207c44b844f00f6 0x1aa46948d1882eb))))) (q (q (q (q (w 0x220c3e583150626 0xa8c65781a5103e 0xd1c40f88970422 0x113c15180e10692) (w 0x32ba12dc81f06ca 0xb7415f430781d2 0xc1a01dc44f0076 0x3243bd82bf862e)) (q (w 0x207c227825b018e 0x56405f82ed0076 0x2f0c3e48896817f 0xd341058b6284b7) (w 0x219c07c89e2860f 0xbb42c583070f82 0x1dec3ce881f0546 0x1405f8bc304b6))) (q (q (w 0x2fe0ba844f014a 0xedc1328ba708c9 0x9ac13381b706fa 0x207c2c08365070e) (w 0x201c19688971122 0x1a342278175017e 0x59c09887f4817f 0x1a3405f88570076)) (q (w 0x4c62c088968077 0x59e43387e510ad 0x11a41e086cb0af5 0x1abc36687e10392) (w 0x53404484530d5a 0x7a40d2808b0302 0x1f2c05282f705f6 0xa8c05f88571106)))) (q (q (q (w 0x3e4227868d103e 0x246408c417590ce 0x201c07f87e91222 0x2fc002816702ea) (w 0x350c65341678076 0x1a3440f81670076 0x1dec074844282eb 0x324060425b900e)) (q (w 0x2940ba825b19d2 0x113c346881f02b2 0xee0b384b10076 0x207a038c0d100e1) (w 0x285c40340d1995e 0x21403b847a82b3 0x148437681bf0e0e 0x13f20b3c1a50aa6))) (q (q (w 0x6944b141758202 0xc1e0d286a684b7 0x1ab2000c1a50001 0x694357432d834a) (w 0xe2e0d286ec869b 0x246a1d5c1a50de1 0x6943794405834a 0x110e0d286c28843)) (q (w 0x1a92256c1a50d41 0x694560454b834a 0x15de0d28a408adb 0x2d4a207c1a5081d) (w 0x6945a4461f834a 0x1a860d28ba48c53 0x20d20ddc1a50375 0x69409f46a5834a)))))) (q (q (q (q (q (w 0x1a9e0d28a84827f 0x2e22356c1a519dd 0x69467c46af834a 0x1bb60d28d4c8d87) (w 0x34620dfc1a5037d 0x6942b146f1834a 0x1ae60d286b88ac7 0x35b2379c1a5150d)) (q (w 0x6946c2472d834a 0x1dfe0d28b868ef7 0x2a223dcc1a50f71 0x69400c47c9834a) (w 0x1f960d28ad88033 0x1f8238ac1a50e29 0x6945bf47e1834a 0xe9e0d283a68fd3))) (q (q (w 0xa4a3fac1a51aa1 0x6941824293834a 0x17060d285c0860b 0x17ca2c4c1a50b11) (w 0x69428745f3834a 0x10d60d284348a1f 0x376a1ddc1a50775 0x6942f04801834a)) (q (w 0x14860d285208bc3 0x18620dcc1a50371 0x6942444619834a 0x12261b886a4834b) (w 0x27920bec17d03c5 0x25320f1c68b0f46 0x75c1b2807b02fe 0x202640f8705112e)))) (q (q (q (w 0x109440488c909dd 0x20263468867017e 0xf6c32a80670061 0x2fc404871703b6) (w 0x60c1988e048063 0x2c2c72f8e7d0182 0x1d5c0b88465076e 0x219c420803100fa)) (q (w 0x6ca018c4250d1a 0x109442088af0c12 0xc401580e10d1a 0x6c078834c8063) (w 0x99c30d84608183 0x19e20d9c1d71206 0x113c2c581b30ace 0x2eb403d41db884a))) (q (q (w 0x113c2c584250366 0x142c356465583b6 0xe1c2bd857d16ae 0x119423088ed08ce) (w 0x1d541b28d31053e 0x159c32a873b0e9e 0x162c0d9807b0b3e 0x1a340ed8425089e)) (q (w 0xc27186a28367 0x267416141db884a 0xe143e8826b0622 0x1544714854f070e) (w 0xa4400180df0af6 0x12943048373094a 0x3c23084670a4a 0x76c4f0899b089e))))) (q (q (q (q (w 0x6ce34684250366 0x1f620edca671339 0x1ec09e81b319ba 0x26a20edc37303b6) (w 0x75c6848a1f0442 0x1dd414b42c3925a 0x31941958cca8cab 0xb4c0a1834a8cf3)) (q (w 0x195413381b7054e 0xa9e1db820b0442 0x16c4bd88d704c9 0x109423282c3054e) (w 0x6cc6a2844f0b16 0xc2153c1db06e6 0x113c212899319ba 0xc60d9807b06e6))) (q (q (w 0xb0e21280030d45 0x12942a78a910231 0x22bc23086410eaf 0x109400180310586) (w 0xa9c00781db0366 0xc3ab82c28063 0x1d5e00781a3084a 0x1d5c0eb8a6704cd)) (q (w 0xa9c01888bb115e 0x6cc212837303b6 0x129438781188063 0x1d7c0eb82c307ee) (w 0x119445786090056 0x113c212800f0006 0x18220edc0310366 0xa9e212800f16fa)))) (q (q (q (w 0xc153802b0c41 0x16b2153c2c3089e 0xf443f5845b1842 0x252c0818c2288b7) (w 0xedc2d584eb0cfa 0x134c266846508c2 0xac25c865f0ebe 0x116c30484b7091e)) (q (w 0x3c4f0858b0dfe 0x57422784250016 0x6cc01881db054e 0xc40ed82a71326) (w 0x782018c68d084a 0x1545b141a98352 0xc421289930006 0x137458382ea8367))) (q (q (w 0x18242a7837b09b6 0x149414384a50bb6 0x2c1628461115e 0x2d8c1108091089e) (w 0x264c018800f0366 0x76e1358003084a 0x12dc153c373070d 0x3c1358425115e)) (q (w 0x139a162c0310122 0xfdc38786e71322 0x76c162854f094a 0x119c45784650006) (w 0x264c048844f08c2 0x9ac21281b30062 0x119c25286b683b7 0x6ce21281b308c2))))))) (q (q (q (q (q (q (w 0xe1c1c2827d1b55 0x190416986e706ca 0x6ac5ec87130366 0x6dc0f08b6f03f2) (w 0x2d8c11081db04ce 0xedc0078003089e 0x264c048846108ca 0x1d020d9c031084a)) (q (w 0x76e40387f31716 0xa9a0f0cafd0f0d 0x2674135816302ba 0x123402b854e83f3) (w 0x1094230800b1296 0xb160fc81b300af 0xdee1338b6f17b1 0xe24188813712d9))) (q (q (w 0x36c01584cd0ede 0x186c03480750c12 0x1194006837b04d6 0x1494227858b0062) (w 0x1a8c494803d08c2 0x159c00188af0366 0xf6007842503f2 0xf601e82830f51)) (q (w 0x1a6110824500b5 0x1a402d897b1949 0x1d62418e3880b7 0x1a041708173054d) (w 0x25c32e8075047e 0x174c08e82970c82 0x14412e85af1a12 0x1184135806900b6)))) (q (q (q (w 0x6cc34680030d46 0x7e4212844f0b16 0x13ba02dc03d001e 0x36c0818cc30a2e) (w 0x1a601a800f096e 0x36409b80930269 0xe1418881150802 0x190403a806906e6)) (q (w 0x1a3423083b7115e 0x73c232803116de 0x1a8c00582670446 0x99402880030366) (w 0x3c21281f900b6 0x16e07c84f080a3 0xf601e80510589 0x139a028c4e300ad))) (q (q (w 0x13dc4bb870f0c1e 0x252c346854f03b6 0x113c4578461091a 0x109402880351326) (w 0xf403d898f0062 0x11842338a3e80a3 0x226a034c42500af 0x24e402881d192a)) (q (w 0xc444a88bab0eb5 0xdcc0bb8189026e 0x16d46c781b106ba 0x129416185af0ede) (w 0x1a42a7802b09a6 0x113c03a817d0b16 0x14423085250d1a 0x1ec01884250006))))) (q (q (q (q (w 0x153a028c00f007a 0x286a02bc42500ae 0x239c7168e290246 0x40c2c5807b0af6) (w 0xd416184f11986 0x190403a84d3094a 0x119423083b708ce 0x1442b38031084a)) (q (w 0x15c247800f007a 0x14622780570a8e 0x1d4a02bc5e9111d 0x1f43aa8a1306fa) (w 0x159c23283b7089e 0xf403d8031084a 0x1c0c2f8841a80d3 0x1fcc1a68c190bd6))) (q (q (w 0x2fe44028807198a 0x1d607c80f10f4e 0x58c0ae813d0ec1 0xf403d803100a2) (w 0x16e4739837c81b7 0x1eac1b581c1069a 0x456224881f1036 0x45440e8d950f35)) (q (w 0x6c03a80db01de 0x14dc226844f0302 0x1ec0ae813d0082 0x1440b18069007a) (w 0xa9417d40698062 0x285c3b0807a80eb 0x58c0ae813d007a 0x10940348993006a)))) (q (q (q (w 0xe4a018c03100a2 0x2141a6403d83ae 0x179411a86a080a3 0x1ea034c41318e2) (w 0x75c61440db96ce 0x47636587e0822b 0x1ba2091c3ab0e45 0xbda09ac3e70866)) (q (w 0x5de18c86730c5e 0xe241b883230d51 0x1dea0becb4b070e 0x6c65fd83c11616) (w 0xa520d9c10b09a1 0x1241a441db882e 0x13d44f041f9868e 0x34450b80e10447))) (q (q (w 0x12b435440d191c6 0x4ae09580c6846b 0x198c19b85ef0099 0x38ec15e87b70c7e) (w 0x8ac39887bf035e 0xe640cd820b089e 0x278211fc1970752 0xbec07080f91242)) (q (w 0x16cc0db87ad0546 0x9160cd8197072a 0x1fdc116cda90459 0x65c1ca819b048a) (w 0x914116823e848b 0x8b60cb83950336 0xe5c0458465104d 0x66c1ca8da900f6)))))) (q (q (q (q (q (w 0x1a34116423f832e 0x248407082fa848b 0x1f342f589070c62 0x1edc20984b30772) (w 0x16cc39881b71c76 0x65c1ca819b0416 0x155c11f8169045a 0x1eda116c2450f7e)) (q (w 0x8fe0cb8e3b0fba 0x9160cb8e3b104d 0x65c10581c31079 0x1efc1168709048a) (w 0x544259880e84cb 0xab43d64295832e 0x1efc10582950966 0x6a45b3426584ca))) (q (q (w 0x1a3413241a98456 0xa9e0db837c852b 0xf04227873116ce 0x91411f822d0e12) (w 0x612132c29504ca 0x1f542be81fb08ce 0x25ac5b381a90a0a 0xe9427d89210456)) (q (w 0x99448383950732 0x8fc122807f0e8e 0x61614a8197045a 0x6120cbcdf3100d) (w 0x6a654c8bed0026 0xfcc16783f11aad 0x28920fdc3870712 0x2f62116ccdf082a)))) (q (q (q (w 0x372211fc5cb0ee6 0x9167118cdf082a 0x91471182e30459 0x9961ce8b90848b) (w 0x5ba14ac7e30ce1 0x8ec0fd416f851a 0x2e8211dc6170c2a 0xcb2146c26b16ae)) (q (w 0xa246dd40e381c6 0x6040b38a72855b 0xfa4256852082cf 0x52c29e8457003e) (w 0x152c07e42bd810a 0x3f604288b70112 0x11a4235846d02cd 0xd840f386d882cf))) (q (q (w 0x2644bb88f306be 0xb162a586f68587 0x1a2a171c30f0f39 0x68a02fc4f500be) (w 0x7fc11e430f87aa 0x90a0ffc26704d2 0x174081817901aa 0x5e6282868a80bb)) (q (w 0x40a121cb5f00f5 0x192447e40d781ae 0x129c32c810e8207 0xdae3588420821f) (w 0x13f40d180c31bbd 0x30e08080c9127a 0xcc434283f90e09 0x1ea064c107157a))))) (q (q (q (q (w 0x123c4e441018512 0x1cf41ed8b3a86f7 0x3e445b43938006 0x13bc1f3857c872f) (w 0xe662b286c30fc2 0x17121cec0890c51 0x6021d4c3ab0e46 0x7c1be43f78296)) (q (w 0x12c2f543f9803a 0x3e417d40498092 0x100615182fa8097 0x15b2212c9f50f25) (w 0x1ea224c0f109d2 0x87c03d42838506 0x396072807a843f 0x6963de81a510e1))) (q (q (w 0x6222bc3651271 0xd84683445b8086 0xabe157807a8907 0x21e444d83b910b5) (w 0x5de0bb84ec891b 0x167225cc61914a1 0xf9c00f80430866 0x15f427781810af2)) (q (w 0x133651987bd10da 0x15f442787b50269 0x10c00f84530af2 0x4d627784ed0302) (w 0x1ff40c08d9908b5 0x1ea22dc7bd10da 0xd341cc43fd87fa 0x15e429d87bd10da)))) (q (q (q (w 0x60427680af0086 0x1fa226dc4ef003e 0x200449c44dd803e 0x135c375852089cf) (w 0x15e42be8a5107ce 0x119c13589d287cf 0x13ae385840489af 0x1b2c2b0846b03d6)) (q (w 0x1ea0f5c5790afa 0x27cc03d44ed91fe 0x11ac3018ae289ef 0x15e42be80f70d96) (w 0x7fa28bc3c1121e 0x9960eb8b9104ca 0x7260e4832d0d99 0x19d229dc6ff1905))) (q (q (w 0x3e4200453d8b6a 0xf04365840e8803 0x1c5a2a3cc0908da 0x204c4fc454b8076) (w 0xd322cec8150acf 0x3043f045b981ee 0x3061f387691bae 0x3e43d385170ff1)) (q (w 0x1da21f3c0f90ffe 0x17163e188711a66 0x22427886cb0879 0x1f4c4458c090782) (w 0x142c2868e7d10b6 0x22422e9c1810086 0x30222f4c85307e6 0x11b42748449023a))))))))) (q (q (q (q (q (q (q (q (w 0x174c42d87d31116 0x4d208ec50d1cfa 0x164420243e787ce 0x160404485a1095a) (w 0x151c3658b0b082e 0x1ec460483c1148a 0x151e5f8843c89d3 0x2d5a2e9c4ad0e3d)) (q (w 0xee43fe4603865a 0x351c26a4609900a 0x369430280c08c1f 0x1da2302c497028e) (w 0x1f3c0a3860501f2 0x552302c035092e 0xd942514155942e 0x1fcc40288070c33))) (q (q (w 0x216a310c7ff0f4e 0x8231fcc091332 0x11243f0465f9a72 0x19d613687d68cc7) (w 0x2d3a33eca970426 0x5fc20646b79696 0x1bfe1358aca8def 0x150a382cdc71115)) (q (w 0x9922a1c57b08a2 0x2dac72c475781c2 0x1d5c0c0476183ae 0x141408383548eaf) (w 0x16742ab89f91992 0x1d5c0eb81511046 0x20546af8a9686ab 0xa521aac3550ee7)))) (q (q (q (w 0xe2467e829586e2 0x208c04c864b1696 0x5446d287ab078e 0x150e2ab85428eeb) (w 0xd54303859f0eea 0xa8c03f82c28eeb 0x21b440a88790ffa 0x181c1aa87750f7a)) (q (w 0x1f32161cdbb04a2 0x20744cc8d2314aa 0x155c4fc88171046 0xd560a8814b18d6) (w 0xa32161c2c30a86 0x33f45a587fd0d5a 0x2a5c1b2809915ca 0x1ef4436881510f2))) (q (q (w 0x147c3f1428d8586 0xe244e3867106e2 0x1eac3b3816b070a 0x36ea161c8230c96) (w 0xd944be451f8ec2 0x2a823bac80b0ec3 0x1d7c455479381c2 0xd943c988b68fa3)) (q (w 0x926124807a8f27 0x1fe20bcc17913c1 0x1f56408885b192a 0x1f5e41183c7138d) (w 0x1ea3b2c765116d 0x1f666e287938f26 0xaae15586ed0dbd 0x1dc03c82cb0e59))))) (q (q (q (q (w 0x1e61c2818105ee 0xaae16580a90555 0xd943ec8e010709 0x24b2146c28d1022) (w 0x2ca434547dd873e 0x378c4f0428d851a 0xa3614685670fc7 0x1f722b3c6ed16ad)) (q (w 0xc4401e47dd87ae 0x1ea01ec5b103ca 0x16c4439803d0cfa 0x205443682ed06ca) (w 0x141429e403d851a 0x1ff229ec68b0c4e 0x205443c803d192a 0xaf43ab403d851a))) (q (q (w 0xfcc147857b00f6 0x2044411881f08da 0xa3640a88170f56 0x19f6045875700f5) (w 0x278408381d70fa1 0xa3c4738be900f6 0x21e443a846d07e6 0x22c3c947d1909a)) (q (w 0x215c68081388f27 0xa343ec87d08fef 0x2c6440f428d807a 0x134c02747d19022) (w 0x13f434780c30976 0x5442a1404f8306 0x30c3b087f88187 0xf414687d102a2)))) (q (q (q (w 0x3841ae804e8977 0x1b1c4f0874d0aa2 0x14145f482f7070a 0xc642cd827d0af6) (w 0x25dc23683f30546 0x205443c88750ffa 0xa3425d882f109a 0xdc40a404f807a)) (q (w 0x11e4475428d90ea 0x389400c427d84fa 0x278402f876702d6 0x205c226859f0ed2) (w 0x660a7817f0f56 0x20c27a80c113c1 0x6040b5c07b01c2 0x11342cf80190eae))) (q (q (w 0x204a00cc7ab102e 0x340a23cc5050d16 0xc440eb892304c2 0x1d0c03e838f00f6) (w 0x6440a438f903e 0x1d5c0b54019809e 0x544226859f116e 0x12ee3ec801882d7)) (q (w 0x6425d803710e9 0x2dc40684019807a 0x64027803d100e 0x208c1e3894881a3) (w 0x1a2c28287650977 0x13c226859f0c0a 0x12ea068c0d10032 0x5e44a444bb88f2)))))) (q (q (q (q (q (w 0x21d43fe859b0632 0x13c01e80d110f2 0x99403d40198032 0x238c33e86e6809f) (w 0x185a068c03d10ae 0x208a0bcc46d03f6 0x20520fdc85b0f26 0x21e43fe83191636)) (q (w 0x1b144c5817c84cb 0x273c5a585850e3a 0x54440b881d0826 0x134e2cf867d08fe) (w 0x7ec26987d91021 0x36ea0fdc01901a2 0x7ee0fd884d0ee6 0x253a257c4af1015))) (q (q (w 0x2841a6871d0b0a 0x11fc04480930826 0x7ec13244d3810a 0x99426987d484cb) (w 0x642cf80d103f6 0x3463ec881e8033 0x34401b847913f1 0x184a068c019007a)) (q (w 0xa320fdc5910b26 0x432068c03d01a2 0x13d402f84390016 0x12ec40f42658726) (w 0x10e64898948851b 0x34400c803d0519 0xf5c13289468977 0x5644f042658d16)))) (q (q (q (w 0x34400c803d04ca 0x88a01ec4bb02a2 0x202c45b80e101f2 0x252402f896c82b3) (w 0x1ee202fc68b0a0a 0x11d4078842115e6 0x239c45b8dd70aa6 0x1ffc3d388051b6e)) (q (w 0x54418c831f0646 0x88c1cb84388447 0xf40ac805f13c2 0xf625d80d10032) (w 0x27c07084f51b95 0x205443c87fd0632 0x6600c80d1007a 0xf623485650af5))) (q (q (w 0xc74358877f0fe9 0xa7c48b805f807a 0x1e241b98362813f 0x1bc435b8a9681a3) (w 0x22c043884f0f6a 0x141448e881282b3 0x9960df850e8447 0xe1428c836d0529)) (q (w 0x192c1e387ab0fae 0x193457a42959046 0x12b421081810156 0xd8435486b10de2) (w 0x11c423a80870106 0xa3c66e831f0646 0x1e9c182431d91ba 0xd8e18c866b0ffe))))) (q (q (q (q (w 0xd841af827b0cbd 0x18a401e87e0872f 0x114e22981810112 0x9ec04280890f91) (w 0x5e225dc7e504ee 0x370435641799816 0x15845a78b570e16 0xe1454b8ae5063e)) (q (w 0x134e286836511ce 0x208a0bbc0f902ed 0x25cc72240d181a2 0xe1c135892300f6) (w 0x166e2a883730a87 0x18164088c09103d 0x35a40a189730ee9 0x15440688373070a))) (q (q (w 0x266441140d18b36 0x1ec4cc8d928287 0x2acc2e689e11206 0x33b4424459b8b16) (w 0x204c3eb4617901e 0x202c07c84528c53 0x1f544cc888b0fa6 0x2acc2cd89e10c52)) (q (w 0x36a403d459b8b16 0x38c42948abc8c53 0x18fc44f43d587aa 0xf544f085299332) (w 0x1f5460486e687ab 0x185c25b859b07aa 0x3462a8801901a2 0x9ac4918e2b00f5)))) (q (q (q (w 0xf561b98543070e 0xd7458889b10f59 0x25cc28282230e86 0x19f409e85791432) (w 0x28c4b445439046 0x2c443d6848f0082 0x2a7c28282231156 0x1b0c35686bb0e46)) (q (w 0x14dc2cf81070a86 0x19f4325881702da 0x291c72740a39046 0x33f416180a31026) (w 0x2044411864b1696 0x28e2c586070b3e 0x216a0b6c4f90ebd 0x1645b342238a3e))) (q (q (w 0xb0e2a78059925a 0xd2a27cc13d02da 0x2154109836502b2 0x75c27c41598116) (w 0x56403d87571b52 0x64068858b0446 0x13e60bf84528447 0x222c3e9885b0cfa)) (q (w 0x36a450883de8a3f 0x5645d5807b0622 0x278472785b50a3e 0xf54051858b0446) (w 0x2baa051c01901a2 0x28c55985cd1442 0x84454540a38b16 0x34c45e281ef0626))))))) (q (q (q (q (q (q (w 0xa8c3f283651636 0x222c3e988231016 0x28c04987d50c0e 0x1fcc14a897681a3) (w 0x1e9c19186d882b3 0x2c6c5a583690ffe 0x1fc045864b192a 0x24c0688159152e)) (q (w 0x28c303859f0faa 0x207c236828e8147 0xc7442b40d19022 0x344045884f0f6a) (w 0x162c29d807b0fda 0x12ec44f40d18146 0x1f4c42d88231016 0x9ec40041599116))) (q (q (w 0x181467e89770132 0x1eac408881f0fe6 0x22c0104223902e 0xd7c0f386a90d92) (w 0x25dc04c873f06c2 0x220c4038b71032e 0x27b2010c8570f96 0x2c6a0cbc5910b26)) (q (w 0x30241f984c706c6 0xa3e2cf802119fa 0xe141c482a3072d 0x1ed470087f90e36) (w 0x167c010828f109e 0x28c06881590446 0x2a8407089e28043 0x8e435340a386ca)))) (q (q (q (w 0x108428a87f481a3 0x245a0acc03d19fa 0x34c4136829f0806 0x9ac0f7892300f6) (w 0x27841b28a971636 0x54c39580a50212 0x64018858b05da 0x1caa111c89b1046)) (q (w 0xbec51180e11a6a 0xc45ce81b707a6 0x8441a3428f9016 0x7418a87c906c2) (w 0x100450b8a37029a 0x202c151828f13c2 0x1f4c411889b0446 0x88e2c580191116))) (q (q (w 0x1bb435786cd0395 0xea20e5c387010e 0x1584337832307de 0x15f4219864b138e) (w 0x167c40b84790af2 0x4240ca428f8c0e 0x4260a98031173a 0x19bc34d83ef01a1)) (q (w 0xd943258a970ac2 0xc417e40d18866 0x72c6f6815e832b 0x72e1098323063e) (w 0x2c6c0e581911789 0xedc58584ef01ee 0x65403d84630426 0x2664382846701a2))))) (q (q (q (q (w 0x181c2cf850d11ce 0x2784111828f05da 0x162c0108e3b0212 0xc6429e40d18032) (w 0x173a0cac68b0046 0x14340bb864b1a0a 0x181c2cf88e71332 0x3442c5819513c2)) (q (w 0x120a068c0210446 0x222c3e9882312de 0x20020cac2cf00f6 0x1eac474814308ea) (w 0x65419189e1102e 0x167c176827319ba 0xc40a9854b11ba 0x1ec01081fd0032))) (q (q (w 0x351c2c580d10a76 0x54c29d854b00f6 0x8406880190062 0x12bc44f41438b16) (w 0x12fc1d38a9682a7 0x14d4286870502e2 0xc7c3a088e708ce 0x1e9c403843904fa)) (q (w 0xa340a9850d02ee 0x3440fe89e10286 0x86010858b0032 0x3460eb87bb1b59) (w 0x66010844f0031 0x860c68e950f95 0xd320a1c39d0301 0x54e0a180f501de)))) (q (q (q (w 0x21120bbcd471c2d 0x30cc03d419590b2 0x1bc443686a88397 0x2843f4422382a2) (w 0x368c23280410816 0x7ca13ec44d04a2 0x1a6a146c07b0512 0x5440ea428f8672)) (q (w 0x19c214ac8791ade 0x230428a8519060a 0x207c40d85b70c96 0xbf640b87ab1046) (w 0x15ec2fa843508f5 0x1ab40ac817d0236 0x1b7c37086db0dea 0x10bc2bd43058dba))) (q (q (w 0xdc440085150d4a 0x2642df87d70ce2 0xc1415482ed0632 0x2d2c2de86350162) (w 0xbf432586330c0e 0x208c40e881b1bfe 0x18d217ec8170f56 0x1f4c4458369013e)) (q (w 0x8442fb85e6813f 0x17c3298916860b 0x27e3e9888b013e 0x1ac44f080eb0731) (w 0xa6414f8ca7122e 0x1f4c44586350d3a 0x143a075c2ed0622 0x1b643dc86f101ce)))))) (q (q (q (q (q (w 0x3ac32989170d52 0x94464e872b014a 0x7bc13587d31116 0x6ec0af40e785da) (w 0x34c40a68149053e 0x222c03d896f129a 0x39a075c89b0fa6 0xbb404f885b0062)) (q (w 0x2a5c1b2838503de 0x1aa413286d8813f 0x202c3ba8313029a 0xc140758251013e) (w 0x2a5c14a838503de 0x1f4c44a889b0b02 0xbf41b286071116 0xc8c147409f8032))) (q (q (w 0x2b941c28565063e 0x39e3e38365152e 0x5340a481910469 0x7cc03d894d1a62) (w 0x1a6c2c9823901ce 0xe14135831f0646 0x181c06f8017152e 0x16f41b540eb86ca)) (q (w 0x2fe440187ff0f4e 0xc6418f832306d2 0xe1407385650ac2 0x3ac325836515ca) (w 0xbf4303809f0c96 0x27ac361409f8032 0x3ae16885ef01cf 0x225444d889f131a)))) (q (q (q (w 0x16220afc88b0fa6 0x16f20ddc8970f8e 0x12644488e0b0b02 0x15942b082390376) (w 0x192c5a58ae50d36 0x2a5c58d81ef02be 0x6417e809f06ca 0x84411c85e6813f)) (q (w 0x2a414f87b882bf 0x72a0ddc1810692 0x9a403d41cb84d6 0x15e41f686f283e7) (w 0x2c5406f42398af6 0x9a60de88f284cb 0x37a147c4370619 0x9dc3e4410b8216))) (q (q (w 0xa563f2808504f6 0xbf6250834d0e21 0x113a0fbc1f700f5 0x2ca4132430d813e) (w 0x37c2698c4684cb 0x1cb218eca9704d6 0x336c51b814f038a 0x20543f983c7142e)) (q (w 0xce604f80191036 0x80a1aac3551029 0x2054411835504ca 0x15142ad82fc8407) (w 0x2142098c110142 0x204217ec1810036 0x207410182fd04ca 0x643d58823102a))))) (q (q (q (q (w 0x1ea101c4e3013e 0x37c14780170c06 0xc7c1928771020e 0x21b454b83850622) (w 0x5340a488790f7a 0xd94206836502a2 0xc72083c0190406 0x54443c87bd10da)) (q (w 0x27842ce8365081a 0x41e04f8019020e 0x80e18d856f05ed 0x6fc39682690d51) (w 0x53c0a5820301ea 0x9962ab86be8407 0x2d2c04c83710406 0x206c40a87f3078e))) (q (q (w 0x6440b87ab1046 0x327a04fc09f020e 0x1ff2101cda502a2 0x11400d87e901fa) (w 0x253469581910152 0x9e40c083490696 0x2c6c4b681170406 0x24c271809f06ca)) (q (w 0x2d2c19c4093820e 0x378c3fe409f9046 0x278404f8203142e 0x5f2049c1070126) (w 0x20c37684ad16ae 0xc34049409f9696 0x16542c9869a8127 0xbdc056877a81fb)))) (q (q (q (w 0x17c42198610820f 0xd9440a41178842 0x80e1fa82b682fb 0x9a631e8b070cfd) (w 0x9a411b80b51c4d 0x9ac63983ff0312 0x172c52783b113a6 0x19fa05ac2030a0a)) (q (w 0x394211bc63d0666 0xcec19a8c630c76 0x80c05a852b046e 0x24c2e58d3d15d6) (w 0xc440318328816b 0x18ec51042039b92 0x2d42e58a250406 0x119c14880930b62))) (q (q (w 0xcea05ac5b1016a 0x274c0b7826b04d2 0x24c2d885cb1a7a 0x248c124416f816a) (w 0x196433f80330252 0x16c405a816f0c3a 0xce04985cb1c46 0x59a05ac07f1a01)) (q (w 0x238c42b87cb1106 0x12ec3fe416f9286 0x1e4c40f42038f7a 0xdc408423788da) (w 0x250c11b824990ae 0x9a613d8388846f 0x238c5d48a2902f9 0x5f611b82490cfa)))))))) (q (q (q (q (q (q (w 0x11b440882a30bb1 0x5be620894302de 0x238c40f8761100d 0x9265148814846f) (w 0x9240cb8a290405 0x80c514884c8407 0x20420b7c16f046e 0x12ec43a42039a76)) (q (w 0x1ef4436884d0ffa 0xfc43c18acc851f 0xa46377844307d2 0x1fda0bec03302f9) (w 0x30e4a182030186 0x28a2134c31504d1 0xa3c40a40c38186 0xce0be80330186))) (q (q (w 0x2784228837b141d 0x27e42828a2917f6 0x141453983af02fe 0x155c51489f908d6) (w 0x205c3d5881b1022 0xade1958bca82fb 0x5441b2855703a9 0x165a0eac09302fa)) (q (w 0x188a17ec9f31a9e 0x1d0c34885ed143a 0x11a423585050aee 0x28a44fc8a1908ce) (w 0x199440b88110aae 0x333c3a3878c861b 0xc0c193431b93e6 0x18941338e351242)))) (q (q (q (w 0x278418d828905fa 0x1fc6dd82fd84be 0x27cc3c68cb68607 0x253403d431b904e) (w 0x54418188550636 0x1ccc500825f06ca 0x378c2ab89e107f6 0x24c01981d5061a)) (q (w 0x1d3430e82fc83ab 0x138c049807f105e 0x1ccc42683fb1b76 0x75404980330b62) (w 0x10842ba844885fb 0x142c283803d09be 0x6941e081eb0a0a 0x21342d882fd13c2))) (q (q (w 0x205443887bd10da 0x756049803303aa 0x1f440f5c15104c9 0x28404284ac85fb) (w 0x15ec20987b3078a 0x80c40e857d17d6 0x205c3d5881b1022 0xbf60ea82fc8607)) (q (w 0x1f842f483bd14a1 0x6c078834d0842 0x22dc6eb8553008e 0xc0c0a88db71ca6) (w 0x278424b87cf028e 0xbf60ea803305fa 0x49458d85b514d9 0x13a2181c3650f06))))) (q (q (q (q (w 0x21ca186c9e10a16 0x21d42be85050606 0x24c17e88151286 0x75406142fd83aa) (w 0x21d430c88728187 0x30c40a87bd10da 0x24c33281d505fa 0x75611386228187)) (q (w 0x9220bec17d1029 0x372c0d242fd8406 0x5f60be8092834b 0x5440aa826513c1) (w 0x116c3b8431b82fa 0x127c282852b01de 0x1ff441784e31856 0x126c16f431d891e))) (q (q (w 0x1314388831d13c2 0x310c31c81530c92 0xa8c2c081db02be 0x21343fe88730fca) (w 0xc6c43887bd10da 0xa520a9c09302fa 0x54c0b7415f832e 0x27220a9c0c30066)) (q (w 0x5be27189f91a2e 0xf0407c87e109dd 0xd34386816f13c2 0x31ac04280890002) (w 0x1fcc40e84130142 0x205c3d5881b1022 0x43f181eb0003 0x88c1178e2082df)))) (q (q (q (w 0xc4c29580270242 0x1dc41888d2b062a 0x1ef41b284571636 0x27820bec84d0112) (w 0x21343fe817d034a 0xbf20b7c16f102a 0xbf43f1816f03d6 0x5bc17e828f02de)) (q (w 0x30c019809302a6 0x10543ca84fc8067 0x3872061ccdf045a 0x24c2e5858b1206) (w 0x15442a74153889e 0x5b402a8c0902fb 0x36a4496805916ce 0x162c6dc807b03ae))) (q (q (w 0xcc0a9881f1022 0x3440c1805c80ab 0xcc4185892306e6 0x1544730807b1752) (w 0x15ec2be8db9027a 0x24c02a867d071e 0x80c40f8811101e 0xcc227803302a6)) (q (w 0x162c4818dba80ab 0x9ac188823e80bb 0x24c068ca971636 0x30220c1c05502a7) (w 0x12dc16141a58aa2 0x1c5c051879d02ba 0x28e0eb85d10076 0x69449680590d29)))))) (q (q (q (q (q (w 0x7446d4816d0146 0x36ec049858b03ae 0x16601980550306 0x3c0098da907f9) (w 0x17402c8009072a 0x1660c180550b16 0x19f43e5888309f1 0x60c02a803713c2)) (q (w 0x194c1d3405980b2 0xdc42b405d8ac2 0x113c02a818300b2 0x16d462640378066) (w 0x99c11081b717b2 0xa243d6881d16be 0x1fc3a18e1d03a2 0x1bca02ac81b0bc6))) (q (q (w 0x28c42c0840f0aea 0x110c50587210c92 0x14142838e610a16 0x1544f085170782) (w 0x205c3d5881b007a 0x24c30385370cca 0xa24113838c80ab 0x283a02cc75316be)) (q (w 0xeba051c4a50a46 0x1fc02c415d8a4e 0x3a4a02cc0930146 0x17a0b6c61d0512) (w 0x2a5c58d830503de 0x1d3c39d87370b02 0x22e401f816d0eaa 0x177c02c807f0996)))) (q (q (q (w 0x28c2f1805503a2 0x24c019803702ba 0x1d242bc403f9b76 0xd9437b845280b3) (w 0x145a02fc7b110f6 0xd343c5816d8fc2 0x17c1e086cb1616 0x1ec4044808500b2)) (q (w 0x15401f89e100b3 0xfe01b80930066 0x224374851d0699 0x10c43bf81410302) (w 0x10428d881d1bfe 0x74406487ad0ece 0x15ec3d588170bc6 0xc34101857d0a0a))) (q (q (w 0x15ec2be807b098e 0x206c40f82031b72 0x1d6202ac5370126 0x2b5408b4141865e) (w 0x2d5428d888f1316 0x9ec13b80c90eee 0x5e46048505098e 0x21ec3e188910bd2)) (q (w 0x103208bc5e30cca 0x220c1b28d550de2 0x1b5a0c1cc090f96 0x10340f7827f0de2) (w 0xd9454b8b1b060a 0x6963e588970b02 0x146c54b898b0d85 0xc0c3e3877916aa))))) (q (q (w 0xfcc0cb85050192 0x60c03f81a508da 0x45c2f182510112 0xcc01b803f00aa) (w 0x5b2064cdbb0126 0xd341b2803d01fa 0xf045858089010a 0x3244f087b100be)) (w 0xdc019803f00aa 0x7f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69520835524169139781066810),(3,963884132261617799),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,16644890810),(16,131944549793827),(17,119309226369078),(18,2109625644654627951987072470450248),(19,1121515066619011186),(20,8892267506062165672111),(21,14161666199),(24,14698537099),(25,14631420090),(26,14362787926),(27,127007418958007),(28,136904768463029),(29,131956093378672),(30,647245),(31,7600932358962908389455),(36,58830448975883),(37,47832447205414),(38,486447589735653418),(39,127005875159086),(40,1842015680585678854),(43,1035887294768824362),(44,75264118597506532085719099),(45,47834259308599),(46,289712729979507476668990496802),(48,936862535705043083),(49,1450040),(51,136903090692231),(52,2170460491344405912926764312641542),(53,61964384938171274156474513),(56,4462657536921223530864991035064458),(57,63173310847859545213141137),(58,517944196267687955),(60,4206118888374182002705),(61,1425454),(64,9150517408498885935224),(72,1035930730847658123),(73,2031802),(76,8120664119),(77,1859771),(79,4464562451641253642246),(80,6107512851),(81,75264118759691102709203144),(83,7248511035),(90,119860592615441),(93,9150620991290315456632),(95,1080984320984899696),(96,2332729674414459505973208641912842),(97,5050916748231600545349192463335539),(104,1121528813869490235),(107,66498779098929819039178891),(109,102265722585134),(110,1080977165501472815),(111,126456119214201),(113,14942015835837506338822),(114,8892172917275247042606),(115,15053052130285427916893),(117,279806791444650323735109500962),(118,6862977001224736751638),(121,391845606865551379),(126,827452),(128,132503030603822),(129,9187559539076259971189),(130,7932973744041330139274),(131,1825612476386348095703738262708246),(132,69823804997472681343860919),(133,1035946124077359225),(135,9187514494833447551090),(136,117659959230615),(137,98968060395688),(138,9187564043223428407471),(140,1117024664419754118),(141,66528171884636),(142,614090802930859762400205938775),(143,9187523502580377649304),(144,9187564034427402395801),(145,1625854446699905096),(146,63779258589244),(147,9187460449436949430387),(148,75264524642085775422398578),(149,4422102624257213091369524367876211),(150,9150621008333282427014),(152,1080927140004552803),(153,6973711529761297465501),(154,113255603953686),(156,7584055355),(159,1841990941238583302),(160,9187316318855106994291),(161,1842015682263531542),(163,7718191139),(169,1085494516272488507),(170,8043708257723879186458),(172,224308493058127),(174,1121528812796452979),(175,4169319977468205219846),(178,8043591158639566749851),(179,284756435538800085375522193434),(180,819735405792378934),(181,4685749181841602653745796440612898),(182,1010193832474663911887420882978),(183,616566985831235330194881822834),(184,8523382166934332653713),(186,972895731106128019),(187,131955220242479),(188,36271944012010130260754466),(190,986403780672307293),(194,94018043199622),(195,981897978934591576),(197,80273610948643),(202,69521278336062067315662890),(203,7584129103),(204,873796743799586950),(205,124804368777350),(206,2434168959531839468935591106019362),(207,13282196227155414196269),(208,14905419600110310195234),(209,116561924391106),(211,873797843311214726),(212,64986515114354248252702858),(214,9187564043225642967215),(216,2332732146365086310499865740926998),(217,118211393020039),(218,98967791960232),(220,32342455289248690274164770),(221,284758551490931217715052167194),(223,1751930493898776586),(225,4243233078744281899050),(227,9187564032779678744770),(228,252553672137058329290067755014),(229,91262753816619),(232,7932937721842857205875),(234,132505111232683),(238,1040455770481967273),(239,1035923583082487942),(240,100066027765814),(241,69823509831548701609443443),(242,8892371076209278574706),(246,1777756),(248,1080966727188471920),(249,11409866798),(251,102266863411246),(252,32989308665867),(253,7584129072),(254,74962256293718162583183475),(255,101716906598566),(256,7583948829),(257,1080977172749492282),(258,8597025012095827361942),(259,9187523502032098443448),(260,950359589014364275),(262,960671695807917995167299452962),(268,10994520702001000833034),(269,556721062227269493118080473903075984506914),(270,10994736881380184383498),(271,102815948431406),(275,1941675),(276,69823509827029160740732951),(277,102266125508746),(282,247603725516224686323537100806),(283,8855419042366147682416),(284,4280149086539709382740),(285,297139765346391501691716763682),(286,98967926169768),(287,9187564043223495475315),(288,4464630041924447559718),(289,132502560841774),(290,9187564043225575891120),(291,1035947767908229167),(292,119859250331706),(295,9187320822454533054599),(301,264949393471234821048244518918),(303,9187564036076602826866),(304,131953543487632),(305,1080977172481114166),(306,14429151258),(308,7583752233),(312,119856431759376),(316,819713960013152273),(318,539804426345289690069642379270),(320,8707705472140105195665),(321,132503030833198),(322,810745251450986635),(326,1085468125242007598),(328,7971266778910451277718945738121292),(329,1837523629387677725),(333,32439284441130),(339,752164366870962246),(340,11289668611578937106450),(341,34456636605016344623333399),(342,132503030603855),(343,9150666051479267237934),(344,9150666024533783085144),(345,100617462112370),(347,1121514516997644435),(348,9187496482082192269426),(349,968387731620257906),(350,247616118740090380875878121499),(351,63225878470681),(352,819754100241612915),(354,1472695771055865862),(360,123616834501696630471065634),(361,8486340006663701348390),(364,995415378779332723),(367,2373296965571504171608923126775818),(369,1117024659453141020),(371,8043600134497370824774),(376,79172421369905),(385,9187451388356457005115),(386,58830449238061),(387,1787947744971800582),(391,8523364152535621886146),(404,9187564043225575850098),(406,1823976541990764550),(411,136904701403248),(413,9187564043223227007144),(416,65894464010804413272228039),(422,1841990940500246534),(423,1117024664419123305),(439,50033618182163),(441,12483526717),(444,100063209275446),(446,517972787932479526),(449,3959881776),(453,1787984033285242952),(454,8892393609601316421777),(456,534855082268629758326092873778),(457,1040451374582734983),(460,1837523629790388246),(463,119860660584619),(464,9150666051479267770566),(465,72846304004942242701181104),(467,34155844131274918505881634),(469,1824012830304206920),(473,132505043869767),(474,119311240388806),(476,517972787127312463),(477,27202970916779488708804614),(481,1080977172749549626),(484,12027664488512367419398),(485,12027736546106405347334),(486,98531217821736868208263240),(487,8892371099301170503857),(489,8523413693780991590574),(494,1040455773166362759),(496,1035941177416278150),(497,64685206127272410331078795),(499,7600878276729348227159),(505,7584022607),(507,6107086867),(508,63229100089351),(512,517961789863288870),(514,1747451636638908488),(515,69823399137573463825858662),(516,9187564043225978830963),(518,100609340956698),(522,1121515618656944322),(525,12175256455500821782538),(526,8120508433),(527,9187518993482789290065),(528,1837523629186318408),(529,616564264862611900152912478359),(530,119857237147736),(531,113263389532298),(532,119860459298954),(533,119860593516682),(535,58830449418317),(538,4464562470333958078481),(542,2332724718724998253256490438705158),(544,132505983885488),(547,7584055313),(551,1794162),(553,3689740671344160555030),(555,3959873561),(559,114363101438023),(575,6107553827),(576,2434171436923296868801944423374882),(577,138851822291063284518041120235633787617314),(580,299613227610234533879826776098),(581,66497856869814173953056908),(582,9150566958536456036439),(584,132505044304017),(585,8043748803868984664179),(588,544998784414605372),(591,12470404365078758055954),(593,36271980955053269495283746),(595,118211795902578),(597,120410819158130),(598,1751918947952836614),(601,1532018),(602,981902380739747955),(603,995415927595483293),(604,4243201546949619277858),(606,981902380672106611),(609,102266795655222),(613,927848185665241222),(614,981847946591658006),(615,1121515617918664857),(616,118211392749703),(618,4243228573493239406638),(619,1121528813869211697),(620,64987621918987124745617555),(621,119852673720342),(622,23576673127328011427905546),(627,30226576909052851769327641),(629,1526775254897754184),(630,132502762373166),(634,127008023109782),(635,1121528812326428718),(639,1085485721588998279),(644,75264524642109967228846195),(648,66528171884635),(649,4243260102541874782287),(651,34760417793608120028225570),(656,1747451637243011144),(658,1085484072456282306),(660,1117024662808395863),(663,121510599155912),(664,10994750418568285085706),(665,7584186385),(668,14497276099),(675,19109944599307683367886607494817071110),(677,1080984316354281584),(682,34758831188952601950822447),(686,7181254691),(689,1837523629790265373),(691,3689583028863722864658),(694,123615616890470482393096210),(696,14832844956),(697,7584022545),(699,297140067799297413374777327688),(703,1085497268072366281),(705,7248633891),(706,194621209362531),(707,66498779238556251163148428),(709,1859699),(710,1080966169043075119),(716,842273747646120104),(724,34155844167305364792287266),(728,14631256179),(732,15089828484155235778570),(734,544999333499256905),(735,544992186337779753),(736,247605841136409011925196939270),(737,117270232225656509930209318),(738,69521278227975675855953998),(739,13282196222757367775272),(740,108807751488354105707266086),(745,1625818158386462726),(749,98967590625448),(750,1121498023584948377),(752,2028389531003566467373077434023942),(753,8486488680436113793171),(756,1080990368231374936),(761,143617366974359995321851920390),(765,8523328116590300037175),(766,13429734148749316948012),(768,13893156952),(772,8043600134497303650358),(775,4243260101991917379639),(780,36271980955053269495275554),(782,1085484072456175761),(783,1824007879146037254),(784,8855274924974887813174),(787,1044962122311327951),(788,1040455772025577518),(790,9187564043226314039467),(797,16443531378),(798,136905640812658),(800,954878033860771985),(801,15235178610),(802,824257699667894444),(803,136355885252723),(807,163354147403327258089220857231943164805154),(810,594267440659900176538755268723),(811,13724918087124272185396),(812,136905641074802),(813,134704402956403),(816,1121523865061326963),(817,247614909666656280710423527447),(819,62129655578671),(820,132505849684173),(822,98967590600871),(826,282280554316432099319631700010),(828,9187523502031762809013),(829,1121528813870080169),(833,1085484072321990850),(835,1121523865061097589),(836,8043753311868605218931),(837,127008090284239),(847,9187564043225576104130),(848,17531121683048928624328710),(849,1035945575932575878),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(855,16616587303057544092882480982233595910),(856,15089887040847405711394),(857,4243233078744281964594),(860,222846737750257574251306500102),(862,14499591230488700059682),(864,1121523315238363330),(865,224307083714632),(871,3186987),(873,9187519000082476769395),(874,3350827),(876,2271877479334687806636249575604240),(877,3186995),(881,118479157797546218477649944),(882,9187460451637516640371),(885,3187015),(886,222654259019794),(887,3219787),(888,1751932692922064902),(892,3318087),(894,8080493645739030790198),(895,11408908334),(896,12212194965348715659298),(900,1035908187906162790),(903,75264487744112722489966707),(905,75264487744095128156168307),(906,297135835857889432578000748568),(907,1080944184179867760),(908,8117553794013985955987),(915,1080930438875078768),(918,34456525915544701768908806),(920,80273610948714),(921,1884387),(922,4169455099202062680104),(924,56631425966121),(926,127007553347719),(927,517946396499173414),(930,1117024661197946927),(932,136895372402747),(933,616566683599636299254683041907),(936,9150666050922062151730),(942,614090803558139176332473483398),(945,132506722107595),(948,34760380859587025602625558),(949,1117005965138223182),(951,9187564043225643245683),(958,569518312498405754068088193139),(959,1837523629521862681),(961,62129588469840),(962,247605539200129040543652315146),(968,1103481976277581939),(970,134704335847539),(971,810742502202245148),(975,1121523862913581171),(977,981904029939548275),(978,69521278372140892583215154),(980,96768768712843),(982,837749804301860922),(984,126449676312611),(985,117269752556261899925921871),(987,927821796849270862),(989,6863017558367844589683),(991,981864992377716826),(992,72544072590571531473723507),(994,114363102503051),(996,247605841542255399244321079302),(998,481935743771099215),(999,119861129666661),(1005,15053047625036465766440),(1006,8523377664983972634799),(1007,1040449725315375251),(1008,1837523629521952844),(1010,3689704631551756992546),(1011,968391028141899890),(1012,23575750736072334194589702),(1013,1121523315976560841),(1015,481935193209544730),(1016,8892123371628542197816),(1018,224307083673679),(1021,7583793169),(1024,3689767689093768347682),(1057,517973337956999210),(1058,8486430078658799058986),(1071,1117012560395837527),(1076,75263639126312641648279686),(1112,9187564043226314096814),(1116,132503433502889),(1121,1035947773545725979),(1123,132506990280796),(1129,1121499123901980838),(1132,463901001410535466),(1134,7583760431),(1136,5050916742488428102899810526437434),(1137,1080983769819512859),(1139,8120885328),(1143,614087780763920707214635647055),(1145,66524144877606),(1153,1044962122311065775),(1154,1121523864993988761),(1157,707150362641645626),(1161,1117010367546597430),(1162,1121530462063755417),(1167,6752183951195412414550),(1168,14430003350),(1170,8892317046209499684962),(1171,4243215053349246623782),(1172,132506654728361),(1173,1035945575462789254),(1174,127005875364010),(1175,393245),(1176,10469851197),(1177,15503745190),(1178,62129588363324),(1179,102816149790859),(1181,972895731307700371),(1185,1080983771161509969),(1186,986406529787338887),(1188,66528037503032),(1190,481918149437284378),(1191,508965588342366287),(1202,136346555850807),(1204,66528171671602),(1209,66528171753532),(1210,463924642386993199),(1211,8120623152),(1212,12685009069),(1214,517946946456313882),(1216,119310837670039),(1218,517972787932512298),(1221,15089945614031377539106),(1222,62129588371516),(1224,62129588273200),(1226,118211594215559),(1238,517946396431958042),(1239,136351656902704),(1242,7584178193),(1247,100065222246447),(1250,100617461899411),(1252,6107578442),(1254,8043744299717789376590),(1255,62129588420682),(1257,1121528813870252208),(1261,58829979639837),(1264,14362820694),(1267,1121515068766748853),(1269,62129655570505),(1271,7453250304037310570635),(1272,1085494518957400233),(1273,1121528812326477993),(1275,16174932169),(1276,745560),(1278,544997684231815238),(1283,113813010128967),(1285,1121530462130856089),(1286,1712219),(1287,8486475169637500305608),(1291,5838921754),(1296,8560329705974331482318),(1297,1040455772629491847),(1298,1121530463808970968),(1299,13892198475),(1300,745552),(1304,891353100192596835057327996998),(1306,1121530461929537689),(1307,47832514355250),(1308,72845861242548222224588903),(1310,73752592536779443454320793),(1318,120410483581133),(1320,517963990832963654),(1323,1842027227269890082),(1329,1121528813870399686),(1331,1450044),(1333,1121528813869301819),(1336,9187564044322335940742),(1340,4280162597887810429010),(1343,262473513392659557448776220682),(1345,7158178969948368552070),(1350,8855473083357954695207),(1355,483376),(1361,130304208887976),(1362,972895730300936330),(1365,63779258589276),(1371,1121523315976626377),(1379,128100017422374),(1381,11812552750),(1382,99740291233318485568880710),(1383,1049453076278992994),(1387,127008761258150),(1391,132506722107599),(1392,981834200749826091),(1395,13826023471),(1400,9187559539076192723097),(1405,9187577545770603692070),(1406,655389),(1410,108809485518330779562426408),(1411,1515568),(1413,63227757641747),(1414,75264524556531677361733805),(1417,8560329705974532849870),(1419,29922832695026112912244742),(1420,7584047183),(1421,483384),(1422,265742617873309737),(1425,96768433111086),(1426,62129588469839),(1427,130306088231117),(1429,132506990280785),(1430,132506655072457),(1431,5839126553),(1435,968382784086392978),(1436,66528171851864),(1440,62129588265008),(1443,113261911916591),(1445,991285),(1446,753717),(1447,14315123789751940145186),(1451,14905419600110645796898),(1454,113261912653878),(1457,1035927981598785670),(1458,109413152407687),(1459,102266326794378),(1464,1117024661197946937),(1472,873796744135131270),(1477,7583784977),(1478,62129588273199),(1481,873794544776331398),(1483,3691380761),(1484,8523413684433464967302),(1486,1040455773166624934),(1488,127005875372078),(1492,127005874855996),(1493,66528171851832),(1494,3959808017),(1496,114906549289008),(1497,1121528813870399654),(1498,1049465171377447046),(1504,48384350765111),(1506,3959832618),(1507,117658214400080),(1510,837768498281513018),(1512,56826413423925238221193362),(1516,132506721845420),(1518,8523413693231168536710),(1522,131955220422673),(1525,481935193277063238),(1526,968374537145409671),(1527,14631010397),(1528,7583932464),(1531,56826413423925238221193367),(1532,1035927977571672118),(1533,4243215057748434214934),(1534,127005338452103),(1535,127005405601927),(1536,1044962120163614886),(1540,7584055375),(1543,1121528814205984944),(1547,131957033476281),(1549,1121523315976298665),(1551,517964540790104138),(1564,15637799081),(1568,1080977172481056822),(1569,8043302896922971029554),(1572,119311374590104),(1574,517972787999858726),(1575,9150670554525783654568),(1578,11812593703),(1579,132502963716201),(1581,131951865233456),(1582,69521278372141447976665222),(1584,9150666051479267508390),(1585,1121530463808970936),(1587,981884784526180375),(1589,6107553869),(1594,132503701938349),(1595,128103306305670),(1596,123616834470147793982201890),(1601,74962256293718160435437736),(1606,247606446115881703097323814922),(1607,1116992770998689846),(1611,6899906541816393212058),(1616,6899906541816393212043),(1620,1040432681274720431),(1621,114363102224523),(1623,517946396499173398),(1625,98967590600810),(1628,8486430115490425069607),(1633,117659959230487),(1634,837769589873303595),(1640,1035926881885814886),(1645,47832514355238),(1646,7583793199),(1647,1121528813870227632),(1651,1067467472507240593),(1662,8120819785),(1664,119860592615502),(1667,16949685328359529442341665865445228578),(1668,9150666051479267565734),(1671,117657945956491),(1677,1450043),(1679,62129588420650),(1683,1080977167850733616),(1685,270248417060904986),(1687,2957639),(1688,481918149437308975),(1695,1121528813869506649),(1697,1515579),(1699,7583785007),(1703,9187564032778806075537),(1706,1747451637175648290),(1707,297137347494716231541116469282),(1709,19940691821695221934719340174572306466),(1710,517976086736068650),(1719,136354072559709),(1720,102816082665617),(1721,75264229273503114548084790),(1723,11812519982),(1724,401447),(1725,481917599077490714),(1726,3691323409),(1728,113260167282749),(1729,508965587872350237),(1732,47834058006550),(1733,131951059927087),(1735,128102769434758),(1740,981868287690743863),(1741,7785373756),(1742,1121528812259319953),(1743,1121530462130839705),(1745,119860660584586),(1746,981886985562406939),(1747,6107619353),(1750,7158165463545855164550),(1753,1117024661197520943),(1754,1080983767806246939),(1757,1425487),(1758,981898529428553863),(1762,6107389999),(1764,1121528813870317752),(1765,981902378725490711),(1766,1085497266461343889),(1768,7584022601),(1769,517964540790104090),(1770,12027736552154121953286),(1771,6107537434),(1772,517963990765748250),(1777,6107619387),(1778,1116958686003912803),(1781,66528037232687),(1783,11811536939),(1788,1121515068766724249),(1790,131955220652110),(1791,1035930176594927674),(1792,1117005969499996217),(1795,1080962878159519856),(1798,14630600797),(1799,3948067134974747607087),(1801,58829979664395),(1802,4243233079294842822703),(1803,131955220676655),(1804,119860660092999),(1805,1085480771773636655),(1806,113262181335098),(1807,1080966172666880043),(1808,981883686357368922),(1809,136905372786883),(1811,14631010392),(1817,1080977166441234492),(1818,14497112150),(1819,126457662455855),(1821,1695939),(1829,1085494518219399318),(1831,8560329705974331457736),(1835,62129588011025),(1836,136353267449976),(1838,1040455771018895529),(1841,66528171802674),(1842,107212048482320),(1850,981863891188031569),(1858,896282853884354658),(1866,62125561430054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577395 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe46bc86f10b85 0x2c6c2c0840d0e72 0x1ed442a8365152e 0x214c04986650c0e) (w 0x5243f440559022 0xfe41b28b8b081a 0x7443db804110aa 0x1ed4408885304a2)) (q (w 0x602020c5e310ae 0xd842e081a101c6 0x21c041832106be 0x2bc446e8cdd0eda) (w 0xcc049804100f6 0x215c40887b5109e 0xfe410d404180aa 0x5240bf87e90732))) (q (q (w 0x4e42068277029a 0x9441b28a971716 0x204442987b5109e 0x1044f0805510ae) (w 0x1ea020c037007e 0x204402a804102ee 0x1fd201fc037007e 0x247c28280e10286)) (q (w 0x3c00480591c6a 0x203c41987af0026 0xdc049803f104e 0x60201bc033089e) (w 0x38457e803f820e 0x91406184670622 0xab471189d3047e 0x20443d5807f0e86)))) (q (q (q (w 0x162c28440418fe6 0x10604985370082 0x1560118d431b91 0xa4a020c1530081) (w 0x6c41a6843d08d2 0x142c58584f1010a 0xf0407c8a170112 0x206c40887f307ce)) (q (w 0xe1a02cc8170f56 0x6f464687850462 0x210c2f28c4d082e 0x2f342f685b5058e) (w 0x27cc1c68d4f0c4a 0x187440b82510512 0x20746ff8e1d101e 0x20443f9807f0e86))) (q (q (w 0x1b6202fc0a31036 0x1ce46a78d73058e 0x2fe43308a97060a 0x8c40284c30e82) (w 0x181c40187ff0f4e 0xc4c36c40c984a2 0x160418281ef01c7 0x1cec3aa8a971636)) (q (w 0x1352083c7530e9e 0x8c4071411790fe 0x2c6c5e280fd03de 0x45c2c18365152e) (w 0x41c144838d0bda 0x94430380c90546 0x248443485388193 0x36ea071c0090026))))) (q (q (q (q (w 0x38c02f807f0192 0x2452064c15d0146 0x18d43b683110c92 0x160415182bf1636) (w 0x32442a88530ff2 0x114a02fc15d00be 0x32607c836501fa 0x1f8458580f700a1)) (q (w 0xf9c1e0803d08a6 0x1ec406488030ffe 0x6dc65c81ca80a3 0xa8c2008a97178a) (w 0x278402c80510ff2 0xcc049804100be 0x8ec1c34041806e 0x1af43bf86e280bf))) (q (q (w 0x1f940bc8882820f 0x54e044815e8287 0x1c6408680d7084d 0x68c25284fd0a9e) (w 0x16d459240d7896e 0x1bf406b83b10cc2 0x2adc1ee880503c2 0x1d04045807b0b16)) (q (w 0x8c4038c4100fe 0x38c02080330ff2 0x171a06bc093006e 0x1c8440e878307e2) (w 0x9a460485610522 0xf0c40f8203007a 0x167c29b8665102e 0x35c04980330082)))) (q (q (q (w 0x8c40a4823482bf 0x25f40fc83150626 0x5e61b28b1b178a 0x2243e588830286) (w 0x347c3e341438546 0x54c0c1c18f0326 0x167c332815f0286 0x50e049804101ae)) (q (w 0xc4c29583a70605 0x2a5c58d85610eda 0x215c15f860f0272 0x50c42788110f6a) (w 0x35e049804101ae 0x3104229803d0cc5 0x1ffc3f987a704c6 0x31e43f041438ff2))) (q (q (w 0x80401e805f007e 0x205c3d5881f0406 0x634064403f81f2 0x3e409a803f0802) (w 0x1fec00e87e8807f 0x10040bb814906ca 0xfc40887b510ae 0x27840a18a170086)) (q (w 0x24c332859f01ae 0x10401b80330a6e 0x31041818804807f 0x17e3f98023100e) (w 0x32626384e70e29 0x3241f280a30e1d 0xf428282691812 0x205c3d583c3103e)))))) (q (q (q (q (q (w 0x28e02f84e30cca 0x1f2c44181790fc9 0x183a064c2a30112 0x65c1f985050606) (w 0x17c05180c908da 0x32616880e68147 0x4e454b826901d5 0x1ed442b860f01af)) (q (w 0x28c429884f1022 0x1fec3f4405f80be 0x32e4021814906ca 0x285c3da8857003a) (w 0x1640a180510802 0x10401f805f13c2 0xde01b80330126 0x72201fc44f0065))) (q (q (w 0x250a028c1e9031a 0x319a02cc57d13f2 0x17e282852b13f2 0x13f428084a5061d) (w 0x39e1a681588147 0x32bc0a4805105f5 0x10fc0bd40518546 0x4d62fd860081d7)) (q (w 0x167c3458523080d 0x113c6d241439c76 0x57e32c8a3482a7 0xe6c1d283950741) (w 0x5e6711869e82ef 0x18e44c6848f02f9 0x273c1a283430816 0x4f44018bf91aba)))) (q (q (q (w 0x11945b28b6282fb 0xb542dd8234831b 0x18e431a83910156 0x15da0d2c0e10692) (w 0x159427541bd88e2 0x131416f898d093e 0x310c31c83050686 0x53415185811aba)) (q (w 0x54443687bd0292 0x21c20a4c5ef13d6 0x35bc2bc41c984ca 0x141402f85bf0397) (w 0x165416a81a50d52 0x8cc10b8635037e 0x25f415189ad0b02 0x23202fc18101ea))) (q (q (w 0x1ad43618c09088e 0x3742046c307069a 0x315417d41a58a32 0xa6242802883a3) (w 0x76e14f83671a61 0x35ec4a682ab0301 0x111c1f5856283c3 0xd3435c82d3189a)) (q (w 0x2d9c15281b70fd2 0x205c29b803101da 0x37fc02482510f56 0x113440d881d07f2) (w 0x3bc16283c883d3 0x96a0f5c0f901ea 0xbec04382a5053a 0x80e164872c8403))))) (q (q (q (q (w 0x622780011029 0x21c17d820305f1 0x80e0c080430382 0x16210bca271451) (w 0x86e2948d6f0a1a 0xf320bac4b102e9 0x1ff2111c7b30dd6 0x123c507422d9452)) (q (w 0x91609e8dd28477 0x1ea0cdc19b0eb9 0x76403d41cd839a 0x98e143807a83b3) (w 0x1ea112c22500f5 0x73c03d41d783ae 0x97612e807a839f 0x1ea110c22100f5))) (q (q (w 0x9440ef4267926e 0x9ee1f1807a83bf 0x1ea13fc97900f5 0x2e4c03d428796c6) (w 0xa3e1288b988513 0x29c2148cbed00f5 0x24b403d429384a2 0xaae61c807a852b)) (q (w 0x1ea156c90300f5 0x320c03d42bf9ae2 0xb4645c807a8587 0x1ea169c2511161) (w 0xf7403d42fd9836 0xc365ff807a8617 0x1ea0d4c1a900f5 0x4cc03d41b5836a)))) (q (q (q (w 0x7c60f8807a8267 0x1ea187c92900f5 0x191403d431b97fa 0xc7e654807a863b) (w 0xf4a0eec1dd00f5 0x24403d425184a2 0x2ee05d807a8123 0x1ea040c08100f5)) (q (w 0x342403d41e583ca 0xc96541807a8643 0x1ea114c22900f5 0x288c03d41ad835a) (w 0xa16142807a864f 0x1ea199cc7500f5 0x18b403d43358f52 0xa06140807a8673))) (q (q (w 0x1ea1a1c65500f5 0x7fc03d4115822a 0x3b6076807a83ff 0x1ea0f4c1e900f5) (w 0x74403d40298052 0x5060a0807a83a3 0x1ea13ec27d00f5 0x1f7403d418d831a)) (q (w 0xd162ea81a280f7 0x1aba1a4c1b703e5 0xbec079818f01f6 0xcfe19f81c111b2) (w 0xd562ca858f0c69 0x169431b85b50d0d 0x140427e83b7091e 0x14ac1b0c2fb01c2))))))) (q (q (q (q (q (q (w 0x351c6e2887486c7 0x155c3a489f886cf 0xb3c18a833e86d3 0xcfe1c3838911b2) (w 0x133c0af83450d09 0xa60808028868b 0xdae1b285550705 0x1dc471084cf1bf1)) (q (w 0xe0e2678d9e86f7 0x274a1c6c3b709e1 0x27e42338505035a 0x29aa1c7c8150492) (w 0xfa456643978aae 0x285a1ccc7030842 0xd440f80f903d2 0xac20a84fa83d3))) (q (q (w 0xae26883d9128a 0x207c6ae820b050d 0xac176881b103a 0x62c06b87308737) (w 0x5d206bc7090e2e 0x3243bb418b8a56 0x17bc22b8a97014e 0xa8c1aa811704d2)) (q (w 0x35c05f818b0306 0xac1cd82a306aa 0xc404982ed01c6 0x29e17681e90057) (w 0x14420582111309 0x53400e86a30f92 0xd407c8a170802 0x2fe151835505da)))) (q (q (q (w 0x1443e485810609 0xd5407c8a17029a 0x60c13480c98546 0x2c7406440d7822e) (w 0x35c3e58a97178a 0x3b2064c2a3022e 0x29c15180c901f6 0xbb4018802b006a)) (q (w 0x289c4e7402b806e 0x37fc40e881f0492 0x52402f40a78056 0x72202fc18305da) (w 0x35a02fc05f1186 0x17c01a80bf002e 0x45c11b818304d2 0xcc053802b05da))) (q (q (w 0x4c4448402b8056 0x1ef40e187b48067 0xe0439f405f831e 0xa8c69881c11c1e) (w 0x119c22e8810814f 0x2e341db840b08aa 0x207440f8975139e 0x2fe015881b1bfe)) (q (w 0x2fc0158d47112d 0xa8c1098bc48193 0xac05f80c901af 0x53400e80508057) (w 0x14620080f9142e 0x2fe0158143006d 0x492064cab70285 0x13c43178aab1002))))) (q (q (q (q (w 0x1fa400e801f05f6 0x142c01887ad014a 0x1da409a8043102a 0x2fc01a80f9142e) (w 0x26d422687eb064e 0x167c2c582ed006e 0x9a440e88170f56 0x760158093103e)) (q (w 0xdc06480510069 0x642cf858b05da 0x37ba00ec02b003a 0x14654b8bc504d6) (w 0xc4c1b884751aad 0x237466e8b8d0cce 0x1eac40e881f0bde 0xac00c86650b3e))) (q (q (w 0x6e444b4019803a 0xa8c1aa8d470f96 0x8200cc01d0032 0xdc40ce401d831e) (w 0x195a015c5ef0043 0x2fe55585790992 0x11d42be83f10f05 0x295c39780bf1002)) (q (w 0x24c33284a306da 0x207400c88170f56 0x8205fc81f04d2 0x9cc46e8cdd0626) (w 0x12ac51e40219bd6 0x5c432c856b0a5a 0x7141df85a48193 0x178439a860b111e)))) (q (q (q (w 0x120430c856114fe 0x2a5c0c1813904ee 0xc54189836501fa 0x113c47140ed9636) (w 0x34ac0a680ed022f 0x2fc00c83651636 0x37f2076c0930cca 0x1d542be80c90732)) (q (w 0x20f4706879b0ef2 0x15842ab85650c1a 0x12044c586190ad2 0x19940c181390ff6) (w 0x3261b280fd152e 0xe1400c81171a55 0xc4c06480bf06ca 0x24c0768365070a))) (q (q (w 0x6605f84570032 0x2f145ab82a10dd9 0x220c70f8a970536 0x6405f801d1a8e) (w 0x2fe1e881a28033 0x326107826d11b1 0x3b62be84d70711 0xcfc256838103f1)) (q (w 0xd8c01a80fb01e6 0xbec3e38779041a 0xd5417681c1014e 0x29e18b83110546) (w 0xcb40df82a505ed 0x1aa439285c9038a 0xdb41b88a570342 0x9d449740f3870a)))))) (q (q (q (q (q (w 0x126c1fc83bb05be 0x245401a86b301f2 0xbb431a86390c92 0xfe42e940fb80ee) (w 0x3ec15282ef0b92 0x3cc18883170ece 0xa43a18d7d00ee 0x199430382ed0082)) (q (w 0x205c3d580190126 0x10640d8dff103a 0x210c2f68697118d 0xe241358acb0416) (w 0xa8c02840f3870a 0xdb432740418082 0x356a028c3850712 0x1441898117862a))) (q (q (w 0x37fc40d81c10192 0x181c3d58817103a 0x29c1b541318032 0x10409880d7111e) (w 0x992020c0930cca 0x113c0d088150c3e 0xbd407a803503ce 0x1eac17682f7146e)) (q (w 0xdb41c48041102e 0x1aaa053c38506e2 0x1e66be807901de 0x1e43a180290001) (w 0xe141b68371014e 0x205c3d5804105da 0xa0c58640798032 0x293407c84da814f)))) (q (q (q (w 0x9c48a8505006a 0x13dc0538bcd0c7a 0xd140af82ed0a4a 0xc4440783170ece) (w 0x24c00c804100f2 0x1e4227816e80f3 0x10400c82ed0126 0x35e0ea8aca80f3)) (q (w 0x1f9c295802711c1 0x3a46ce80350ece 0x1d0c070800101f2 0xbb4049807d0406) (w 0x206c40780410032 0x2b1c3b1400180f2 0x14943418461076e 0x11f45938622804f))) (q (q (w 0x113c6cc4079868a 0x6401f831100f2 0x54454b826b0082 0x458d83651a56) (w 0x1e4227882e80f3 0xd9458d8d2b02a2 0x600080930082 0x1f6a020c36910e5)) (q (w 0x34fc34d407994ae 0x303c23385ed0afa 0x116451040e993a6 0x274c66f80a30a9e) (w 0x3843b784091216 0xbe4282837304d6 0xcdc07683850712 0x6dc2e585ad0c0e))))) (q (q (q (q (w 0x400c858b1766 0x2002051c5370126 0x15e41c3874308ee 0x141413581010afa) (w 0xc4418a8dc9047e 0x1eac40b838f0146 0x642c58bb303b2 0x6406880010126)) (q (w 0x2002051c0930002 0x17b434c850b1afa 0x303c32480350e86 0x9ac51283290252) (w 0x3b41c283890a0a 0x24c000801905da 0x2f32076c8170f56 0x24141d1828304c6))) (q (q (w 0x1d9c59686590c7a 0xc4418b8dc918c6 0x404985cb01da 0x2c6c094c0a30032) (w 0x68c68d8cde8263 0x37246318b2d0cb2 0x4a409881358622 0x643038093066e)) (q (w 0x318a051c0a30002 0x162c07683110c76 0x400c80a305a6 0x2c6a076c09305da) (w 0x181c19b80ed026a 0x6405182d30b16 0x604982ed0002 0x201c3fe85570271)))) (q (q (q (w 0x6ea00cc0010fe6 0x130c1b2817d0e72 0x201c3ff87a70032 0x1fcc4018bf9100a) (w 0x9ac5d840198002 0x82c2058acb08c2 0x28e2f78d5d139e 0x207440f881b1bfe)) (q (w 0x225c706813881db 0x8ac0d7874a8253 0x2c6c13583111596 0x3b42d88031152e) (w 0x188200cc0930032 0x6404980ed8cca 0x27ac0de41318002 0x17bc2ab8a2913f2))) (q (q (w 0x207440f881b102a 0x395c3a14135902e 0xc720a1c26b050a 0x50c40f4149866a) (w 0x5241358a97103a 0xae471d82bb0512 0x643998067089e 0x3f20a1c1310126)) (q (w 0x5362ae861906ca 0x4a40a68de310e9 0x1a8c205813513c2 0x19c332844f0286) (w 0x6604980190262 0x4e4181805d0249 0x1e9c4028365152e 0x1fcc01188070ffe)))))))) (q (q (q (q (q (q (q (w 0x4ea02ec0930002 0x36404a80970a5a 0x8f41a186410662 0x35dc1108cab1a1e) (w 0x504027829501b6 0x75c2c58b9d1266 0x176049801900ba 0x256000809301da)) (q (w 0xacc089864305f9 0x8846878331063e 0x1ec027829501b6 0x6404a81d7089e) (w 0x368a00cc09300ba 0xa7c380404f98ba 0x17ac1a385f50836 0x5446f783051086))) (q (q (w 0xd9413c81ef04d6 0x2fe403b84c3152e 0x20143ff87a70fe6 0x9e202ec0011006) (w 0xa43a0805d02a6 0x20143f98019089a 0x154049405d8002 0x17400080190fe6)) (q (w 0x1de1cb837880ab 0x15402e87f30032 0x68a02ac0010126 0x1760ae841513ce) (w 0x57420a893b0345 0x363c066813680f7 0x271407f879f0cb6 0x25619884cf1416)))) (q (q (q (w 0x2540c48071178d 0x15342318467090a 0x1ec351892b0a92 0xc414489f7038e) (w 0x7dc00c80930b62 0x642d8866900aa 0xa0c0a440719c76 0x3600c82d1001a)) (q (w 0x38ec02782bb0511 0x19c227825f001a 0x15400c80710126 0x35dc30d827a801b) (w 0xab45ce8ad701b6 0x340eb80190b16 0x4540ff407180aa 0x75c03881e50126))) (q (q (w 0x3600c8055001a 0x43f98d47100d 0x119c22f4019801a 0x23741af848280ab) (w 0x3732038c27319ba 0x1f43a08a9704d6 0x25640188430bda 0x113c1b28da50695)) (q (w 0x3466287f3012a 0xb4a04ac001100a 0x3404a80770b16 0x6404980010fe6) (w 0x1de0b588748033 0x3574052808704b5 0x206c6ff87ad0e72 0x33741678817103a))))) (q (q (q (q (w 0x346a3800d11ba 0x6404980670a96 0x19441d540958062 0x1a644f584710342) (w 0xb3c39c8557041e 0x35742f78b8d19ba 0x206c6ff858d102a 0x7440b881d103e)) (q (w 0x25604a800d06ce 0xd9c04986650269 0x25604a800d089e 0x1da2015c2cf0055) (w 0x237204bc0c102fe 0x207c5d482730056 0x742cf8665103a 0x152a060c093001a))) (q (q (w 0x3403380311a8e 0x2b8403840cd8126 0x413981fb02d6 0x1da038c59f001a) (w 0x30406680711106 0x32038c00d003a 0xc42a540779a8e 0x1dc44b81e111c6)) (q (w 0x400e80710182 0x254006809300ce 0x18405f40718032 0x186007864108c6) (w 0x1f43a184851249 0x34038881b1bfe 0x36740ef87ba80ef 0x1f458d87550622)))) (q (q (q (w 0x1c400c80670e62 0x256049800d0062 0x19c23e807b0d45 0x2eb400a40bf9c76) (w 0x26145d68752802b 0x121400a80bf0816 0x373205fc21300ce 0x210c13580c18bda)) (q (w 0x84c3848015152e 0x76c2b38a96802b 0x29451c87c310f6 0x1dc04a80bf002a) (w 0x24c038801900ce 0x29e200ac031001a 0x1c1c1c584c10ca2 0x155c1f6842f08f6))) (q (q (w 0x205403e8a2913f2 0x113440b881d1bfe 0x3043a64077801a 0x37145d6884304d6) (w 0x1041098247152e 0x54038860700ee 0x2b7a00ac093001a 0x3403e8743090a)) (q (w 0x24c2e580d100ef 0x13f200ac071002a 0x1a0408784a705fe 0x353c2488659176a) (w 0x175c3a18505179a 0x19c03b807d13f2 0x38ec227881504be 0x24c00c8071001a)))))) (q (q (q (q (q (w 0x25623e87c48033 0x19d200cc0150031 0x84c1b28a9701fa 0x5422780010082) (w 0x600c8093001a 0x2a5c1b2826b01d1 0x1c400085cb00ee 0x3601b80018126)) (q (w 0x60068001007d 0x239a006c32b03fd 0x21543aa801588de 0xc040ff40199136) (w 0xfe19e8000806f 0x2252020c68d0001 0x25945d540719aba 0x1de402889b069e))) (q (q (w 0x14ca038c071113d 0x1d541c384470d2e 0xad4000409385e2 0x3061ba8000817f) (w 0x2066c3570001 0x58400040d182c6 0x36e1a9800081b3 0x2074c15b0001)) (q (w 0x55c00040ed86b2 0x3fe1ad800081fb 0xaa2087c03f0439 0xfc10c4113807e) (w 0x4962598000822b 0x2094c3510001 0x8940004131843e 0x4de1bb8000826b)))) (q (q (q (w 0x1a8209cc2670001 0x2cdc000413b807e 0x50e5fb80008283 0x20a4cbd10001) (w 0x1664000414d9802 0x54e64b800082a3 0x20abc03f0f09 0xafc000415b9942)) (q (w 0x58633d800082bf 0x2099c1330001 0x234c000416383e2 0x5be102800082d7) (w 0x17ca048c0910001 0x1c0004171807e 0x3960728000800f 0x20bec03f0775))) (q (q (w 0x20400040bb8176 0x60e19280008103 0x20c5c03f0a61 0xa0400041b98666) (w 0x6f612780008377 0x1a2000c09b0001 0xfc0d84069807e 0xfe01f80fa8137)) (q (w 0x8c407dc233070d 0x2ac5fc86388363 0x4ea0e3c0ef0152 0x102c0c6413b8362) (w 0x6c60d98006831b 0x6ce19781cd02d5 0x7365fc8c8f0c65 0x35da0eacde51129))))) (q (q (q (q (w 0x1e8c4ca41db9b7a 0x146bb802f154a 0x126404c8806805f 0x904479880283c3) (w 0x21c42f7851083cb 0x79e6bb81b70482 0x19c428a842f0911 0xac40198a29053a)) (q (w 0x201c3938b710ea2 0x7843e5889110ea 0x357440141e980ee 0x79c135897703df) (w 0x10403b807103d2 0x386417341e78416 0x17bc0f441f18a1a 0x65603b819500e2))) (q (q (w 0x3fc14c834903c9 0x2ec0f081e906ba 0x78602081e700ee 0x8b20cbc197109d) (w 0x78409241e59882 0x16047428da283c3 0x7c404880350392 0x3b40f041e78122)) (q (w 0x7de1db839e83e3 0x10403b81e703d1 0x7c404081e1027a 0x70c3fc41e7824a) (w 0x215a0f4c8030ffa 0x7c644888750386 0x3d402281c70275 0x1040f281950302)))) (q (q (q (w 0x4940f381e1027a 0x6046ec8dca81eb 0x151c43a4195806a 0x9ac27884970f7a) (w 0x368c00b81db076e 0x1334021850b009e 0x15ca0edc7cf01f2 0x1fa41a68dd70fc2)) (q (w 0x3c407b87a7100e 0x60450b80471b96 0x6563e78035032a 0xfcc604847f0579) (w 0x1a20f0c19708da 0x7e644b81e78112 0x35744e7820b0319 0x21d443888730b02))) (q (q (w 0x272449382fa831b 0x1184046840b038a 0x119c23a87c710fe 0xa1c1058a291aba) (w 0x5fc6d183b707b2 0x6340a7814b0122 0x1a642828102811b 0x223c2f789f90aae)) (q (w 0x2fe410b89ce8207 0x634081808d100a 0x1c7c518408d8dca 0x7160df81eb0207) (w 0x368c25683b70205 0x28a44fc83ed07f2 0x220c4488033112e 0x52c0a7808d0f96))))))) (q (q (q (q (q (q (w 0x9940c680910cca 0x1b6c202408d831a 0x141c16681130822 0x1acc4e786330a16) (w 0x201c4028bf913f2 0x171424b81db0296 0x23401a87cf032a 0x104048844d031a)) (q (w 0x1a2046c12501ea 0x1b3c08a40f58142 0x15844f58231080a 0x2146ae85ef1682) (w 0x21c4439803d1812 0x40e426886d10ea 0x225a089cdfd1089 0x636089846d03e2))) (q (q (w 0x19440ab85bb0049 0x1604012c23305aa 0x37f442a8e330d32 0x65c0f0847110a6) (w 0x6560a785571452 0x65401981f910ad 0x138c132814b029e 0x13c422884dc83b7)) (q (w 0x3e40a5814f0a7e 0x76c01a8155092e 0x2f941f6818d031e 0x1640818a290aae) (w 0x104046812503ca 0x23609e826480b3 0x295c2de86c30af5 0x1604325841d086a)))) (q (q (q (w 0x21cc3a689770132 0x21e43de886d10e2 0x2f641558c4e829f 0x6360dc897704d6) (w 0x17aa0abc5f702ad 0x226c1058a29144e 0x53c0c6808103aa 0x53e02080590052)) (q (w 0x10845a5841d0d61 0x11cc2fb85190a2a 0x1d0428889f91452 0x1ffc402880b0ffa) (w 0x164014814f0f4e 0xdf20a7c1250082 0x366401f82ef1c32 0x1d342c080f30622))) (q (q (w 0xa43de887110e6 0x164c34c403f8122 0x125438a41db8b2a 0x10a44e4842d092e) (w 0x2e5c0ed84610816 0x119c1f680d704d6 0x2444fc85571452 0x53c020803f0cca)) (q (w 0x295c083403f80b2 0x35c135838706e2 0x11cc39c8b4d08ce 0x3cc4fc85571452) (w 0x20143fe8bf90e82 0xfc3d387ff1006 0x53c33280410052 0x295a014c12500b2))))) (q (q (q (q (w 0x2642c081590b7e 0x1ef4436887110e6 0xfe3fe884d10f2 0x224042849d00d1) (w 0x216c44d81d50f9a 0x24601f818d1ade 0x366c11986d50229 0x323c0f4808502b2)) (q (w 0x1ffc402880b0ff2 0x10402c803f0122 0x1c9201fc1250052 0x362404d8a31027e) (w 0x372c04483c10b02 0x21343de887110e6 0x24601a81550f9e 0x24543be865d1c41))) (q (q (w 0x36640ae852b0242 0x21cc04880f30622 0x199430387fd10e2 0x1df2048c1b9024a) (w 0xd438a815d097e 0x141442781250cca 0x52c1fc834c8137 0x26c0aa87e10092)) (q (w 0x3cc1f6842f062e 0x21542c089f91452 0x24442987b5109e 0x1f342fe4049824a) (w 0x194424a83710d32 0x12b439484211aaa 0x59c0a5861f069a 0x155c51481db08d6)))) (q (q (q (w 0x11fc0428c6b0112 0x24409286070092 0x17945a681568093 0x104c04285570e72) (w 0x2fe43fc81e901e6 0x1243ff8803100a 0x10401f81250122 0x202014c02900b2)) (q (w 0xa9a01fc1b101be 0x368c02781a9076e 0x4d444a889b01b6 0x6c401f80df025a) (w 0xe4201fc0290082 0x42c14885050532 0x23bc1f985810b6e 0x58c426887910e2))) (q (q (w 0x1e8c28140498232 0x12e2027c10b0a02 0x4ea02cc84b023a 0x104c0e180850142) (w 0x27f41db804f00b2 0x58c0cb858100be 0x13e08c8017000a 0x3024236850d0445)) (q (w 0x13c42985e90826 0x13e0b18197034a 0x754209808501e9 0x46400b804f10b6) (w 0x383460440498092 0x58c024804f90aa 0x6600c88648093 0x21343a6801510b9)))))) (q (q (q (q (q (w 0x16628684b8802b 0x1f3202fc7b51096 0x12b42108521092a 0x21467e80a1069a) (w 0x17c209847f18d6 0x563e78019002a 0xa44017826302a1 0x54001c0e50006)) (q (w 0x5606f828d002e 0x5e07480fd034d 0x226c0e1820b0175 0x5444a887910b6) (w 0xfc01480410092 0x16040514015824a 0xe1a00cc87110e6 0x10841d385bb14ae))) (q (q (w 0x27240db84950b4a 0xcac20583b702d6 0x11d40da846108c6 0x2d340af846708e2) (w 0x21fc70680930af6 0x640d987c7111e 0x1e0413e402f82c6 0x6041db83f9028a)) (q (w 0x6dc070815b06fa 0x5ac1848dad0306 0x6d40a8832b056e 0x19c0d9808f02be) (w 0x104423a8024807f 0x35744c68aab0832 0x16042ab89cf1452 0x164c299874e804b)))) (q (q (q (w 0x1134271803f004a 0xd7409e80fe807f 0xa642a080498416 0x125c2ab8d5d131a) (w 0xfc3e780250d66 0xbc0b18019089a 0xe9c0ce8388804b 0x2aac5a683710ca2)) (q (w 0x155c51485ef131a 0xbc01287c310f6 0x660b186650032 0x168424a862b0471) (w 0x16d420583b70a7e 0x181c56f846108c6 0x962bd846710fe 0xadc49d80a70021))) (q (q (w 0x11f4053402f8366 0x25402e403f8762 0x7cc276866d0656 0x23e0c1805f8366) (w 0x223c4398e0d0049 0x10401480150032 0x2465678ade804b 0x23e033808f0f7d)) (q (w 0xadc03d803f1c41 0x24201fc1b3011e 0x17c384408f8b02 0x27e4282802f0306) (w 0xfc0338a0d011e 0x6e41bd403f8032 0x119c23e8525165e 0x17e42e808f0366))))) (q (q (q (q (w 0x17c5148467011d 0x374a00cc03f0032 0x17e2ab876902fe 0x643e1887110c6) (w 0x54012803f089a 0x60a00cc0410052 0x15b2012c131037a 0xf045fd816d06de)) (q (w 0x2154432846d18d6 0x65c3e3888f10e6 0x9944f58194807f 0x253c2718dfd0226) (w 0x13e02781030b02 0x13c42981e10391 0x1246e9404f8206 0x340408982991c66))) (q (q (w 0x12b2024c84b0f4a 0x1ecc050847f003e 0x104c5f580851812 0x65c024846d07e6) (w 0x58c027803f0206 0x7e01480190082 0x17fc03684410895 0xadc03d8011090e)) (q (w 0x40409c842b0f7e 0x6cc426807f0e9a 0x54c01b403f8006 0x14045078025024e) (w 0x514282878f005e 0x9944fc8467027a 0xc0ae83e11452 0xbc3984025807e)))) (q (q (q (w 0x40423385050272 0x38343aa857b0af2 0xde2c081e6805f 0x27e44e485050475) (w 0x9403f802f0826 0xe001815d007e 0x141c28581231461 0x160401e83c10a2e)) (q (w 0x1ef4438887310ba 0x282a012c7cf109a 0x1db431985050c92 0x16046d3849713f2) (w 0xbe42988551096 0x2fec1b785b902d9 0xf6042888f10ca 0x28401b83b910c5))) (q (q (w 0x214635803d0826 0x1f3c012802f08fe 0x7c30386650006 0x6401480150082) (w 0x15646e94003824a 0xbac26c8646802b 0x32c188835d017e 0xe241c385db020a)) (q (w 0x4c41358263135e 0x7bc4034019826a 0x285c01a401f900a 0x36d4555879a804b) (w 0xd7437f83868053 0x60201ec0ff006f 0x344384401b8036 0x125c02d403f81b2))))))))) (q (q (q (q (q (q (q (q (w 0xd4173885f1226 0x162c0fe81f70093 0x13e09280030082 0x162c00182af0305) (w 0x259449a887880b7 0x7941c2809916e2 0x1ee190800280db 0xb1c0c888010b51)) (q (w 0x6dc0e7866d11e6 0x6944a4851500f6 0x162c001819704d2 0x39a03dc9770632) (w 0x220c42b80850112 0x21e2049c07b0f96 0x24c44f885b1632 0x4c402081e500da))) (q (q (w 0x49402d80a5009e 0x4dc060866c809f 0x1b6027803c80b7 0x15e44fc8e7510e9) (w 0x122049c50d11ce 0x1841d683a1076e 0x66c160813904c2 0x2562c5800303fa)) (q (w 0x2fc008815f0125 0xd402081dd012a 0xc18d808103fa 0x24e2c5804f00da) (w 0x7942bd807b1add 0xe247008b7108da 0xb040d786ff070e 0xbd41f98e0080f7)))) (q (q (q (w 0x13f428280230562 0xa6403d80c5017a 0x162c0018c61036e 0x1ec10d803480f7) (w 0x24c027804100da 0x1b40e781f280db 0x13e092804f0006 0xe7a036c3d7073d)) (q (w 0x2f6403dcd770b56 0x217c21240938262 0x122c01a8bef183e 0x102c214843f0876) (w 0x9740a6861b08c2 0x104094806d0126 0x4c418785db026a 0x13c2c583270306))) (q (q (w 0x18243fc40958006 0x4c400c87f08137 0x162c001830b0306 0x28602783190c96) (w 0x6600c8b2b1451 0xc18581830ffa 0x6443c40a38b16 0x89c02080a30142)) (q (w 0xc1858183009e 0x276c3c340198b16 0x28640287f90ffa 0xd404d83191755) (w 0xd472785b5091a 0x104113857f0032 0x2542c5804f0006 0x16e02d81f28033))))) (q (q (q (q (w 0x392a01ec0190079 0xc2c1e781391702 0x18c56540958006 0x39641218b5d0632) (w 0xf400c80950486 0xd2027c04f0b16 0x1ff43ff87a700b2 0x7cc0db804b00b3)) (q (w 0x25604080350532 0x26c07c831905ed 0x13c01a8095091a 0x6401e82990082) (w 0xf60768019824a 0x3e411480150f0d 0x202a00ac0350302 0x13e01a8a1700b2))) (q (q (w 0xc6c0fe802502d1 0xc6c26540258b16 0xc06c80d1004a 0x16601e8019027a) (w 0x4f407e80e90049 0x17bc2af811a804b 0x285c40388050ffa 0x7f401a802505c6)) (q (w 0x6409e80030102 0x9602c858b007a 0xc07e80e90335 0x20449782e28103) (w 0xd41858acb04d6 0x6409e800302aa 0x9402c858b007a 0x16618d8288804b)))) (q (q (q (w 0x64040c0d901a2 0xa04ac003007a 0xf456540818102 0x28c1e7804e8147) (w 0x9400c813d0102 0x962c58003007a 0x21e442d87ef0f41 0x13e05089771136)) (q (w 0x13c07e80e900b1 0x9404a80a304d6 0xf400c813d0006 0x39745d04019824a) (w 0xc00c80010586 0x1040318092804b 0xc7c0d48bdd0622 0x18a40a8816f005a))) (q (q (w 0x4d42c589f10b5e 0x6401281d70262 0xc00c82950006 0x14141734019824a) (w 0xb601a80258d0a 0xb84088812b023d 0x368c1db802d0bba 0x176c05f813500f6)) (q (w 0x104036813105fa 0xb62c580030032 0xbac063865d0969 0x2e4175403d817e) (w 0x2fc28085030cee 0x68c6248680809f 0xf406980cb05d2 0x176c2d685d1009e)))))) (q (q (q (q (q (w 0x104098858b05fa 0x13e00180190252 0xba458984f3018d 0x13c2d5867f0d0a) (w 0x162c17e85db017e 0x13e09880030032 0x107c2bd80b504e1 0x9dc1c3405980d6)) (q (w 0xcb439281a1033e 0x36d44e68089069a 0xbe43e7831500b2 0x7440c081910086) (w 0x1a2401a81110136 0x16b42e886770346 0x29416386650b3e 0x38401681290082))) (q (q (w 0xbf42ed865d0166 0x6409880030b16 0x16ac4c086848087 0x13c05982eb0086) (w 0xbf42ed8129017e 0x6409880030b16 0x26a021c1b7005a 0x305c280404f99b6)) (q (w 0xd0433040598b5a 0x31c25480590b56 0x305c55240598da6 0x16ac21140638b5a) (w 0x13c01a805900c6 0x10c18885dd05c2 0x10405f8135036e 0xc2c582fd0bb6)))) (q (q (q (w 0x35dc01680190262 0x1ac130402d8306 0xbac088865d0346 0xf606780bf007a) (w 0x118416c80eb0851 0x9840888073018e 0x2fc067803d0bba 0x21ca01ec1290082)) (q (w 0x192401481451556 0x36d417385050d02 0x1045f78035002a 0x2fc09a803d160e) (w 0x4c417e85db0306 0x16cc1db8ad704d6 0x64360858b04ba 0xbda014c003005a))) (q (q (w 0x18c40d0817f062a 0x59c2ab861f0f9a 0x1345f585f70112 0x215c43a84130bd6) (w 0x349c3e58883112e 0x104135820b03ca 0x16cc2da83b70052 0xb1c016825d0b5e)) (q (w 0x642c582fd0bb6 0x184a014c1310006 0x125c43988750bde 0xedc04d80f909e2) (w 0x10401a826b0b6a 0xc2c18685af0b66 0x162c00181d9064e 0x432014c0ed0052))))) (q (q (q (q (w 0x1e5a016c1e30f82 0x381c6598e211b06 0x5241ae805b04fe 0x104014800103ba) (w 0x14bc2c3403d8006 0x16ac23283b500a6 0x1e4416b867f0d02 0x1fac0ee805b01fe)) (q (w 0x1382021c1f30002 0x1332026c2e503da 0x3fc16d84e10a0a 0xd42b88bef009a) (w 0x19741c18cc30cba 0x10c14b80610762 0xf40d781a70272 0x40ee802d097a))) (q (q (w 0x10401480030032 0xc3608018807b 0xe2418880248087 0x7cc6d183b70b56) (w 0x10c01a8acb04d6 0x10401480030032 0x4ca012c03d0016 0xf60a4835d14ce)) (q (w 0x5ec22281bb0311 0x14ac20a806f02e6 0x10e09b801909fa 0x6dc025c04b0135) (w 0x10c026c03517ba 0x50c14c8209016e 0xf4008813701fe 0xa4001858b03ba)))) (q (q (q (w 0xdfa008c0250082 0x7b427e403d84fe 0xf407f81430412 0x104014801117de) (w 0x4401e80fe8087 0xa6402540118052 0xd45ee81b70022 0x104001858b0086)) (q (w 0x27bc14b4011804a 0x5ec2d5852f1646 0x105408680650282 0x174407f8199122a) (w 0xc00c86810cfe 0xb6c16e82d7009a 0x30407f8299017e 0x6bc0d580410006))) (q (q (w 0x9401480110002 0x1a042828e26804b 0xdc07f82dd05ae 0x640208011004a) (w 0x3a414440118052 0xb2012c01101fa 0x33400a402d8fbe 0x162c0208025005a)) (q (w 0x56008813d0006 0x9607e80e90995 0x1fc2f7873b0339 0xe246c089310626) (w 0x57c1358c5b070e 0x594050822f1596 0x167c2c581dd004a 0x10400a80030cca))))))) (q (q (q (q (q (q (w 0x9600c80290022 0x2fbc2bd82651285 0x28450b8035027a 0x1040128017027a) (w 0xa418d8011002a 0xcea008c1250006 0x162c19c816109da 0x318a00ac003024a)) (q (w 0x1092012c2dd05ae 0x61c0bc803514a2 0x141401280ff002e 0xe45ec81ad0202) (w 0xedc0ec8015035e 0x104531814d0672 0x4409285cb0b16 0x5aa008c0030032))) (q (q (w 0x6400881d7001a 0x37ac3a240038006 0x3603b8071003e 0x199a008c20b0006) (w 0x342f7825b03ea 0x52404380a500ee 0x9cc1ae82cf03f6 0x440018db311ba)) (q (w 0x43a008c0030e8a 0xac44740158d9e 0x82c0528148802f 0x5c0e088d90d5e) (w 0x7ec1ae8313010e 0x337446e801d04d2 0x1545a3401984e6 0x2e344e7825906fa)))) (q (q (q (w 0x965fc801f100a 0x6633280191006 0xa614e831305e9 0x225c064811700a1) (w 0x2a34014802d8066 0x1f2c44188071122 0x4433280030032 0x6612b89768023)) (q (w 0x1f43a98d9d1c6d 0x2d3c0df82f8806f 0x213c3da802912ee 0xe6041808b1c02) (w 0x19c433983f100f1 0x19c201ec3190132 0x71c18c809f0b22 0xbd40c880870c96))) (q (q (w 0x10e0e0831905f2 0xedc045849110b5 0x75403e89750eb6 0x9bc01e40438086) (w 0x21ec44a864b12ee 0xc30380430f86 0x17dc0238234807b 0x11e42185eb07f2)) (q (w 0xd3416586c312e5 0x2c4043808302e2 0x202c64786350b7a 0x1ffc40181cd17f2) (w 0x44001803d0f4e 0xd420a83608097 0xbd417d831101f2 0x336a026c0030382))))) (q (q (q (q (w 0x17241f583c903ea 0x13e0e089750b46 0x14043ca83b715f5 0x3e401a841509fa) (w 0x14600181c101c2 0x14e233848504e1 0x13c42da82070069 0x18c43aa83b30b4a)) (q (w 0x1c8c37d804f0b02 0xa9418886ed069a 0x14402682f90322 0x199430380270762) (w 0x20c04580870382 0x11a013c00300fa 0x2b4164873904b6 0x7140c082f905f6))) (q (q (w 0x160470a837d07d6 0x9c42a884f0f6a 0x704043808b0106 0x9e00186650c0e) (w 0x4bc49581750851 0x274002800b18ee 0x2a8c1268ce70292 0x2b7c31183b10496)) (q (w 0xa2c6a7846108c6 0x1d4c66889f7090a 0x22c03e803710a6 0x440258003004e) (w 0x26fc242808e800b 0x2e4018805168e 0x160088003000a 0x7aa008c0150d51)))) (q (q (q (w 0x7ac100401587d6 0x8540c785bb0116 0xdf470a83eb0b22 0x343a280378382) (w 0x20c008400d80ee 0x3a540fd8233006e 0x337446e801d062a 0xb2008c1c104e6)) (q (w 0x199400887cb1106 0x3616381c1001a 0x337446e8319002d 0x343e1889104e6) (w 0x200c0128806801b 0x360028003001a 0x1d200bc05d0069 0x2c2c00b402581de))) (q (q (w 0x68406a86ed00d6 0x1e641ae83710eee 0xe1c1888317062a 0x118c1db8389125e) (w 0x1f44298753090a 0x1f0c16380030116 0x94376401790f6 0xf400b8b5704ae)) (q (w 0xc0068005058e 0x43a00bc87b0f86 0x1c94027858101f6 0xc1c1a686d10df6) (w 0x181c01280870116 0x1140c786650382 0xc00b802d91b2 0x168a01bc00d007a)))))) (q (q (q (q (q (w 0x9bc1368b1718ae 0x6bc01280870106 0xf613581c1058e 0x5c0068005006e) (w 0xc006800b0006 0xc4c17986ae800b 0x3374139800b84d2 0x1f0c43d889111ba)) (q (w 0x25d400a85a2801b 0x560e087cb0066 0x1d4c27f803f0391 0x6c0458853001a) (w 0x4f40c0800300fa 0x9c01e802c801b 0x285c01a800d0086 0xc09e8181038e))) (q (q (w 0xa40084017800a 0x340e08017002a 0x285c0e38083006a 0x1409e808b0302) (w 0x281c2d340058006 0x96412a86150816 0x201c00f85ef139e 0x36402880317f2)) (q (w 0x1fe400684850121 0x200c03e808b0e82 0x16001800517f2 0x37446e800b19b9) (w 0xd427a884f10ae 0x60450b80e101de 0x2e00e808b010e 0x682006c6c103f9)))) (q (q (q (w 0xe2008c723033e 0x56045885b0032 0x126c5858dd51781 0x7ec00886f90dda) (w 0x337418a8313003a 0x37ac043827311ba 0x5e5a380028023 0x385c3da8dfd0041)) (q (w 0xc002859f0116 0x6416980148033 0x56001858b000a 0x46001844d0021) (w 0x6dc57e802502f9 0xf6c39e85b308ce 0x14dc018803b0e2e 0xa3c24b838c8033))) (q (q (w 0x362c00c839310ea 0xd40bf801d0022 0x21c2c5800d0016 0x1400a859f0006) (w 0xf2c0a382c48017 0x217c1f484e507ee 0x113401a84cd0092 0x21c041803501f2)) (q (w 0x2c169859f0082 0x1400a858b04a2 0x3600b800b8006 0x167c020805f0ff9) (w 0x1a2c01a844d0f4e 0x2c002800d0046 0x2e0458002800b 0x3619781d302d5))))) (q (q (q (q (w 0x215446e802b19b9 0x167c04587b501ba 0x1082008c6650006 0x200452b8aab0ca2) (w 0x16045f884750e72 0x215446e8cdd1322 0x22c429884f0f6a 0x46001801104e6)) (q (w 0x69455583231001 0x1dac42a88dd19ba 0x22c42787b510b6 0xc70b80030022) (w 0xc0470d80c28023 0x142433c833b0f3e 0x172c5d9800d14c6 0xc00880050b16))) (q (q (w 0xfac69783c8801b 0x95c1be8c4d0b92 0x561378581010e 0x1af40b587211609) (w 0xdc41b683110e72 0x5e33283870712 0x17d420d86ef0e41 0x95c42185eb0b92)) (q (w 0x138c017808304aa 0x160400b826f002a 0x214c42787b510aa 0x3433286070116) (w 0x3600880050006 0x27c05780ad12d1 0x18da008c181010e 0x27a00cc0a90156)))) (q (q (q (w 0xc0088019010e 0x216c32587b5109e 0xe12005c00b001a 0x5ac42183110d26) (w 0x1c842e481b704a6 0x9b433286530d7a 0x21d2006c01704de 0x199c441401b812e)) (q (w 0x1f8200fc5910b26 0x1a5c0c585790daa 0x21940ce8d070bf2 0x9cc167802b06e2) (w 0x7c33288dd19ba 0x6c43340218006 0x20c36080410042 0xbb4001801d003e))) (q (q (w 0x2b7a00dc59f089a 0x172c020807d00a6 0x1400580030036 0x77c0d587128037) (w 0xc46e831102d6 0xef42fa843c8043 0x54319837d1086 0x5c006825704aa)) (q (w 0x8444b88910066 0x7400f8083010e 0x19c332844d0006 0x16942f68056801b) (w 0x9ac12b82550c46 0x102c0b583110712 0x11842da8293076e 0x1f40298adf08c6)))))))) (q (q (q (q (w 0xc00d800d0082 0x36002800b00ce 0x192c0088019013d 0x27a00ac08710d6) (w 0x4600880f101ee 0x72c34585051671 0x42431385050b6a 0x25a00bc58b0d16)) (q (w 0x21e424b8e130fa6 0x1f3c2cf889b10d6 0x4600880148033 0x560c881931cc5) (w 0x6400a87cf0021 0x113400180170082 0xe005800d000a 0x37c43c808d0259))) (q (q (w 0x3400180410926 0x4b2008c0050016 0x21ac6b78879048a 0x44020800701be) (w 0x3400580050006 0x160208da28007 0x24001c0030249 0x261ca8002800f)) (q (w 0xa005c00f0005 0x1ebc001400d8026 0x1c0068184801f 0x2b9c00140118016) (w 0x18a407181768027 0x600480010006 0xd3438e83b90b09 0xdbc042808900d2)))) (q (q (w 0x4c000883d1056 0x167c4138041105e 0x492000c00f0006 0x20f4020882f0a26) (w 0x441c8717104e 0x1c005800d0006 0x2b9c1218e648003 0x44000882700fe)) (w 0x2400280070006 0x16 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  intro h7 h15 h31 h32 h48 h55 h59 h61 h62 h79 h95 h96 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577395 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),(R u98 Z1838 98),(R (R Z2800 u117 117) u126 126)⟩,⟨⟨(R u7 Z310 7),(R Z4144 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1211,Z2043,(R (R Z3120 u123 123) u128 128)⟩,⟨Z542,Z1375,(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u32 Z1617 32),Z2499,Z3941⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1052,Z1880,(R Z2908 u119 119)⟩,⟨⟨(R Z404 u71 71),Z4165,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1247,Z2088,Z3317⟩,⟨Z597,(R u32 Z1411 32),Z2247,Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1723 34),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3959⟩⟩,⟨⟨⟨Z194,Z4096,Z194,Z194⟩,(R u82 Z1109 82),(R u98 Z1942 98),(R u125 Z2955 125)⟩,⟨(R u65 Z449 65),Z1285,(R u34 Z2119 34),Z3491⟩,⟨(R u15 Z620 15),Z1453,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3901⟩,⟨Z935,Z1763,Z2664,Z4002⟩⟩,⟨⟨⟨Z277,Z4117,Z277,Z277⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3016 u126 126)⟩,⟨Z512,(R u82 Z1328 82),Z2166,Z3561⟩,⟨Z663,(R u32 Z1502 32),(R u62 (R u48 Z2341 48) 62),Z3921⟩,⟨Z967,Z1795,Z2699,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,Z1850,Z2871⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z4148,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1218,Z2056,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z554,(R (R Z1390 u95 95) u123 123),Z2226,Z3692⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R Z2537 u117 117),Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1072 u117 117),(R Z1903 u117 117),Z2912⟩,⟨(R u1 Z420 1),Z1256,Z2094,Z3323⟩,⟨Z604,Z1423,Z2258,Z3816⟩,⟨(R u82 Z906 82),(R u98 Z1732 98),Z2624,Z3984⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4100,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R u98 Z1950 98),Z2965⟩,⟨Z486,(R u18 Z1290 18),(R u34 Z2131 34),Z3498⟩,⟨(R u15 Z630 15),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u125 Z2310 125),Z3906⟩,⟨Z940,Z1768,Z2673,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u48 Z2013 48),Z3086⟩,⟨(R u15 Z518 15),(R u82 Z1334 82),Z2179,Z3632⟩,⟨(R Z668 u79 79),(R u62 Z1509 62),(R u62 (R u48 Z2345 48) 62),Z3926⟩,⟨(R u18 Z972 18),(R u34 Z1801 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z1860,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨Z395,Z4154,Z395,Z395⟩,(R Z1230 u96 96),Z2065,(R u62 Z3194 62)⟩,⟨(R Z561 u79 79),Z1394,Z2231,Z3706⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3950⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4088,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1077 18),(R u34 Z1910 34),Z2932⟩,⟨(R u1 Z426 1),Z1264,Z2103,Z3328⟩,⟨Z612,Z1430,(R Z2270 u112 112),Z3854⟩,⟨(R u82 Z912 82),(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3991⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4107,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R u7 Z1962 7),(R u62 Z2971 62)⟩,⟨Z492,(R u18 Z1303 18),(R u98 Z2151 98),Z3521⟩,⟨(R u15 Z634 15),(R u125 Z1482 125),Z2329,Z3911⟩,⟨Z951,Z1778,Z2681,Z4012⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4127,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1190 32),(R u48 Z2025 48),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z525 15),Z1344,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3639⟩,⟨Z703,(R u62 (R u32 Z1515 32) 62),(R (R Z2378 u112 112) u126 126),Z3930⟩,⟨(R u18 Z982 18),(R u34 Z1813 34),Z2756,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1044,Z1872,Z2898⟩,⟨⟨(R Z400 u71 71),(R Z4159 u117 117),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1235,Z2077,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z575,(R u32 Z1401 32),(R u48 Z2240 48),Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2583 82) 98),Z3955⟩⟩,⟨⟨⟨Z184,Z4092,Z184,Z184⟩,(R u18 Z1089 18),(R u98 Z1932 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z441 65),Z1274,Z2114,Z3445⟩,⟨Z616,(R Z1442 u96 96),Z2281,Z3896⟩,⟨Z922,Z1751,Z2653,Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u7 Z1141 7),Z1985,Z2994⟩,⟨Z501,(R u82 Z1319 82),(R u98 Z2158 98),Z3546⟩,⟨Z651,(R u125 Z1493 125),(R u48 Z2333 48),Z3915⟩,⟨Z962,Z1790,Z2693,Z4018⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4131,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R u32 Z1199 32),(R u48 Z2031 48),Z3113⟩,⟨(R u15 Z531 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2211,Z3649⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),(R Z3935 u117 117)⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),(R u62 Z2767 62),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u98 Z1839 98),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z4145,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1212,Z2044,(R Z3121 u123 123)⟩,⟨Z546,Z1381,(R (R Z2222 u111 111) u123 123),Z3670⟩,⟨Z814,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2511,Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,Z1882,(R (R Z2909 u119 119) u128 128)⟩,⟨Z405,Z1248,Z2089,Z3318⟩,⟨Z598,(R u32 Z1412 32),Z2252,Z3799⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4097,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1113 82),(R u98 Z1943 98),(R u125 Z2956 125)⟩,⟨(R u65 Z450 65),Z1286,(R u34 Z2122 34),Z3493⟩,⟨(R u15 Z621 15),Z1455,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3902⟩,⟨Z936,Z1764,Z2665,Z4005⟩⟩,⟨⟨⟨Z281,Z4118,Z281,Z281⟩,(R (R Z1178 u71 71) u119 119),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3017 u126 126)⟩,⟨(R u15 Z513 15),(R u82 Z1329 82),Z2170,Z3582⟩,⟨Z664,(R u32 Z1503 32),(R u48 Z2342 48),Z3922⟩,⟨Z969,Z1796,Z2706,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z1852,Z2872⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z4149,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1224,(R Z2059 u112 112),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z558,(R Z1391 u123 123),(R u48 Z2228 48),Z3697⟩,⟨Z830,Z1659,(R Z2539 u117 117),Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1074 u117 117),(R Z1904 u117 117),Z2920⟩,⟨(R u1 Z421 1),Z1259,Z2096,Z3324⟩,⟨Z606,Z1424,Z2259,Z3823⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),Z2630,Z3985⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4103,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),Z1955,(R u62 Z2966 62)⟩,⟨Z488,(R u18 Z1293 18),(R u34 Z2134 34),Z3503⟩,⟨(R u15 Z631 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u125 Z2319 125),Z3907⟩,⟨Z941,Z1769,Z2678,Z4009⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,Z1182,(R u48 Z2016 48),Z3087⟩,⟨(R u15 Z519 15),Z1337,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3633⟩,⟨(R Z670 u79 79),(R u62 Z1510 62),Z2362,Z3927⟩,⟨(R u18 Z973 18),(R u34 Z1802 34),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,Z1866,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨Z397,Z4155,Z397,Z397⟩,(R Z1232 u96 96),Z2067,(R u62 Z3195 62)⟩,⟨(R Z563 u79 79),(R u32 Z1395 32),Z2233,Z3725⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3951⟩⟩,⟨⟨⟨Z172,Z4089,Z172,Z172⟩,(R u18 Z1081 18),(R u34 Z1916 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z434 65),Z1265,Z2106,Z3382⟩,⟨Z613,Z1436,(R Z2271 u112 112),Z3866⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3992⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,(R u7 Z1965 7),(R u62 Z2972 62)⟩,⟨Z495,(R u18 Z1305 18),(R u98 Z2152 98),Z3524⟩,⟨Z638,Z1490,(R u48 Z2330 48),Z3912⟩,⟨Z952,Z1779,Z2682,Z4013⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4128 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1191 32),(R u48 Z2026 48),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z528,Z1349,Z2198,Z3641⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),(R (R Z2379 u112 112) u126 126),Z3932⟩,⟨(R u18 Z983 18),(R Z1824 u164 164),Z2757,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1046,Z1874,Z2904⟩,⟨⟨(R Z401 u71 71),(R Z4160 u117 117),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1236,Z2080,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z588 u16 16) u140 140),Z1403,(R u48 Z2241 48),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2586 82) 98),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z185,(R Z4093 u117 117),Z185,Z185⟩,(R u18 Z1094 18),(R u98 Z1936 98),(R u125 Z2943 125)⟩,⟨(R u65 Z443 65),Z1277,Z2115,Z3449⟩,⟨Z617,(R Z1446 u96 96),Z2283,Z3898⟩,⟨Z924,Z1752,Z2654,Z3996⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4112,(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2005 u111 111) u119 119),Z2995⟩,⟨Z504,(R u82 Z1322 82),(R u98 Z2160 98),Z3553⟩,⟨Z652,(R Z1494 u95 95),(R u62 Z2335 62),Z3916⟩,⟨Z963,Z1791,Z2694,Z4020⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4141,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u32 Z1200 32),Z2034,Z3117⟩,⟨Z532,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨Z722,(R (R Z1549 u96 96) u126 126),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3936⟩,⟨(R u82 Z999 82),(R u98 Z1829 98),(R u62 Z2768 62),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4045 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R u98 Z1840 98),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z4146,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1214,Z2047,(R (R Z3122 u123 123) u128 128)⟩,⟨Z547,(R Z1388 u95 95),Z2223,Z3689⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2512,Z3943⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4079,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z1893,(R (R Z2910 u119 119) u128 128)⟩,⟨Z406,Z1251,Z2091,Z3319⟩,⟨Z599,(R u32 Z1413 32),Z2253,Z3800⟩,⟨(R u82 Z902 82),(R u98 Z1730 98),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1114 82),(R u98 Z1948 98),Z2958⟩,⟨(R u65 Z452 65),Z1287,(R u34 Z2125 34),Z3495⟩,⟨(R u15 Z622 15),Z1464,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3904⟩,⟨Z937,Z1765,Z2670,Z4006⟩⟩,⟨⟨⟨Z282,(R Z4119 u117 117),Z282,Z282⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3071⟩,⟨Z516,(R u82 Z1331 82),Z2172,Z3585⟩,⟨(R Z666 u79 79),(R u62 (R u32 Z1504 32) 62),(R u62 (R u48 Z2343 48) 62),Z3923⟩,⟨Z970,Z1799,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4051,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,Z1854,Z2875⟩,⟨⟨(R u7 Z323 7),Z4150,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1227,(R Z2063 u112 112),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z559 u79 79),(R (R Z1392 u95 95) u123 123),(R u48 Z2229 48),Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),Z2541,Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1075 u117 117),Z1905,Z2921⟩,⟨(R u1 Z423 1),Z1260,Z2097,Z3325⟩,⟨Z607,Z1428,Z2265,Z3848⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3986⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4104,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z1958,Z2968⟩,⟨Z489,(R u18 Z1297 18),(R u98 Z2145 98),Z3505⟩,⟨(R u15 Z632 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u125 Z2322 125),Z3908⟩,⟨Z948,Z1770,Z2679,Z4010⟩⟩,⟨⟨⟨Z289,Z4125,Z289,Z289⟩,(R u32 Z1184 32),(R u48 Z2019 48),Z3091⟩,⟨Z522,Z1341,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3635⟩,⟨Z671,(R u62 (R u32 Z1513 32) 62),Z2364,Z3928⟩,⟨(R u18 Z974 18),(R u34 Z1810 34),Z2753,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4055,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1039,Z1867,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z398,Z4156,Z398,Z398⟩,(R Z1233 u96 96),Z2070,(R u62 Z3196 62)⟩,⟨(R Z564 u79 79),(R u32 Z1399 32),(R u48 Z2235 48),Z3726⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2561 18) 34),Z3953⟩⟩,⟨⟨⟨Z175,Z4090,Z175,Z175⟩,(R u18 Z1083 18),(R u34 Z1917 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z437 65),Z1267,Z2111,Z3385⟩,⟨Z614,Z1440,(R Z2275 u112 112),Z3868⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R Z1745 u66 66) 98),Z2647,Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4109 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u7 Z1132 7),(R u7 Z1971 7),(R u62 Z2978 62)⟩,⟨Z497,(R u18 Z1306 18),(R u98 Z2154 98),Z3525⟩,⟨Z643,(R u125 Z1491 125),(R u48 Z2331 48),(R Z3913 u117 117)⟩,⟨Z960,Z1780,Z2690,Z4014⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4129,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1196 32),(R u48 Z2028 48),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z529 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2200,Z3642⟩,⟨Z719,Z1532,(R u48 Z2446 48),Z3933⟩,⟨(R u18 Z985 18),(R u98 Z1826 98),(R u62 Z2761 62),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,Z1875,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z402 u71 71),Z4162,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1239,Z2083,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z590 u16 16) u140 140),(R u32 Z1406 32),(R u48 Z2242 48),Z3774⟩,⟨(R u18 Z885 18),(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3957⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4094 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u98 Z1937 98),Z2946⟩,⟨(R u65 Z446 65),Z1282,Z2116,Z3488⟩,⟨Z618,Z1447,Z2285,Z3899⟩,⟨Z926,Z1754,Z2655,Z3997⟩⟩,⟨⟨⟨Z275,Z4114,Z275,Z275⟩,Z1156,(R (R Z2006 u71 71) u111 111),Z3007⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),(R u98 Z2161 98),Z3559⟩,⟨Z653,Z1500,(R u62 Z2337 62),Z3918⟩,⟨Z964,Z1792,Z2696,Z4021⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4142,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R u32 Z1202 32),Z2040,(R (R Z3118 u123 123) u128 128)⟩,⟨Z536,Z1369,(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨Z723,(R (R Z1550 u96 96) u126 126),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3937⟩,⟨(R u82 Z1000 82),(R u98 Z1836 98),Z2776,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),(R u98 Z1841 98),Z2859⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z4147,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1215,Z2053,(R Z3123 u128 128)⟩,⟨Z548,(R (R Z1389 u95 95) u123 123),(R u48 Z2224 48),Z3691⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2513,Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1071 u117 117),(R Z1901 u117 117),(R Z2911 u128 128)⟩,⟨(R u1 Z411 1),Z1254,Z2093,Z3321⟩,⟨Z600,Z1418,Z2257,Z3813⟩,⟨(R u82 Z903 82),(R u98 Z1731 98),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4099,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1115 82),(R u98 Z1949 98),(R Z2962 u123 123)⟩,⟨Z455,Z1288,(R u34 Z2128 34),Z3496⟩,⟨Z628,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u125 Z2308 125),Z3905⟩,⟨Z938,Z1766,Z2671,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z283,Z4120,Z283,Z283⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2011,Z3085⟩,⟨(R u15 Z517 15),(R u82 Z1332 82),Z2174,Z3613⟩,⟨(R Z667 u79 79),(R u62 Z1507 62),(R u48 Z2344 48),Z3924⟩,⟨(R u18 Z971 18),(R u34 Z1800 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1027,Z1855,Z2878⟩,⟨⟨Z353,(R Z4153 u117 117),Z353,Z353⟩,(R Z1229 u96 96),Z2064,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨(R Z560 u79 79),(R (R Z1393 u95 95) u123 123),(R u48 Z2230 48),Z3704⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3949⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u34 Z1906 34),Z2922⟩,⟨(R u1 Z424 1),Z1262,Z2102,Z3327⟩,⟨Z609,Z1429,Z2269,Z3849⟩,⟨(R u82 Z910 82),(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3990⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,Z1959,Z2969⟩,⟨Z491,(R u18 Z1299 18),(R u98 Z2148 98),Z3517⟩,⟨(R u15 Z633 15),(R u125 Z1480 125),(R Z2324 u111 111),Z3910⟩,⟨Z950,Z1777,Z2680,Z4011⟩⟩,⟨⟨⟨Z293,Z4126,Z293,Z293⟩,(R u32 Z1187 32),(R u48 Z2020 48),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z524 15),Z1343,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3637⟩,⟨Z702,(R u32 Z1514 32),(R (R Z2376 u112 112) u126 126),Z3929⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),(R u62 Z2755 62),Z4031⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1043,Z1868,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z399,(R Z4158 u117 117),Z399,Z399⟩,(R Z1234 u96 96),Z2076,(R u62 Z3197 62)⟩,⟨Z565,(R u32 Z1400 32),(R u48 Z2236 48),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2577 82) 98),Z3954⟩⟩,⟨⟨⟨Z176,Z4091,Z176,Z176⟩,(R u18 Z1087 18),(R u34 Z1922 34),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z440 65),Z1273,Z2112,Z3424⟩,⟨Z615,(R Z1441 u96 96),Z2276,Z3895⟩,⟨Z917,Z1746,Z2652,Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u7 Z1135 7),(R (R (R Z1979 u47 47) u55 55) u167 167),Z2989⟩,⟨Z498,(R u82 Z1316 82),(R u98 Z2157 98),Z3545⟩,⟨Z650,(R u125 Z1492 125),(R u62 (R u48 Z2332 48) 62),Z3914⟩,⟨Z961,Z1789,Z2691,Z4017⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4130,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,(R u32 Z1197 32),(R u48 Z2029 48),Z3111⟩,⟨(R u15 Z530 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2205,Z3644⟩,⟨Z720,Z1534,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3934⟩,⟨(R u82 Z997 82),(R u98 Z1827 98),(R u62 Z2762 62),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4061,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,Z1877,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z403 u71 71),Z4163,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1242,Z2086,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z594,(R u32 Z1407 32),Z2243,Z3793⟩,⟨(R u18 Z890 18),(R u34 Z1720 34),Z2594,Z3958⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4095,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R u98 Z1938 98),Z2948⟩,⟨(R u65 Z447 65),Z1283,Z2117,Z3489⟩,⟨(R u15 Z619 15),Z1452,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3900⟩,⟨Z934,Z1756,Z2656,Z3998⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,(R (R Z1176 u71 71) u95 95),(R (R Z2007 u71 71) u119 119),(R Z3012 u126 126)⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),(R u98 Z2163 98),Z3560⟩,⟨Z654,(R u32 Z1501 32),(R u62 Z2339 62),Z3920⟩,⟨Z966,Z1794,Z2697,Z4022⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),(R Z4143 u117 117),(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1205,Z2041,(R (R Z3119 u123 123) u128 128)⟩,⟨Z541,Z1370,(R Z2220 u123 123),Z3663⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R Z1552 u96 96) u126 126),Z2488,Z3938⟩,⟨(R u82 Z1007 82),(R u98 Z1837 98),Z2795,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
