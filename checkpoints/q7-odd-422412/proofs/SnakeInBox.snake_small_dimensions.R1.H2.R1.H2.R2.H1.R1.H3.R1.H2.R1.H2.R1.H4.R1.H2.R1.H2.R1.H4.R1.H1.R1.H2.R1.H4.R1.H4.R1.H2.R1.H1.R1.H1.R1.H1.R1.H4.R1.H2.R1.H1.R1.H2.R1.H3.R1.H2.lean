import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685090993) (lf 1630362445917470762) (lf 1597603)) (node (lf 10330573028832560971784) (lf 8634004080183119200394) (lf 7852630109) (lf 14630559834)) (node (lf 15637749927) (lf 133055135768770) (lf 3342661) (lf 15637749927)) (node (lf 11879653521) (lf 995415378645057692) (lf 3375485) (lf 11879653521))) (node (node (lf 22541666230281) (lf 11953940565911115726914) (lf 7584194605) (lf 102266258800686)) (node (lf 10478164998020239958028) (lf 1695823) (lf 3449251) (lf 16108003440)) (node (lf 129204361732267) (lf 1540282755513466950) (lf 3391835) (lf 129204361732267)) (node (lf 7852171315) (lf 123709890961617) (lf 10939924496) (lf 7852171315))) (node (node (lf 95118293082253) (lf 6912794631) (lf 132506789224625) (lf 123157785346106)) (node (lf 1400995) (lf 44535523123217) (lf 3244321) (lf 1400995)) (node (lf 11879686315) (lf 123709622395033) (lf 3457383) (lf 11879686315)) (node (lf 466985) (lf 860261) (lf 102264782405656) (lf 466985))) (node (node (lf 5436088337) (lf 14027399305) (lf 958579) (lf 15436636262)) (node (lf 6912548903) (lf 132506252353741) (lf 3424567) (lf 6912548903)) (node (lf 11745444006) (lf 53332555816989) (lf 3506545) (lf 11745444006)) (node (lf 1548349) (lf 1908841) (lf 13087506460) (lf 1548349)))) (node (node (node (lf 1335435) (lf 1540272) (lf 130307900334251) (lf 14631067738)) (node (lf 14564139161) (lf 7315497035) (lf 208914994790460) (lf 131956025983066)) (node (lf 12416524425) (lf 14564368595) (lf 3359055) (lf 12416524425)) (node (lf 1466419) (lf 6510338127) (lf 3473789) (lf 1466419))) (node (node (lf 84122371432583) (lf 1679561) (lf 132507057873069) (lf 119858445107246)) (node (lf 18143888220177) (lf 12322848423588720623686) (lf 3383707) (lf 131956831289446)) (node (lf 129204361715851) (lf 1777753) (lf 3318163) (lf 129204361715851)) (node (lf 12685090997) (lf 15101264080) (lf 113259361976336) (lf 12685090997))) (node (node (lf 3154255883) (lf 127007486173319) (lf 132506722107568) (lf 128655343566906)) (node (lf 1384611) (lf 62128917192781) (lf 3227941) (lf 1384611)) (node (lf 12685025453) (lf 1794139) (lf 3309929) (lf 12685025453)) (node (lf 12416524441) (lf 1908965) (lf 119856968712216) (lf 12416524441))) (node (node (lf 114361021636744) (lf 58829979639883) (lf 958517) (lf 16107724912)) (node (lf 88859811084653856798556166) (lf 132506252353681) (lf 3473723) (lf 88859811084653856798556166)) (node (lf 62125695688721) (lf 6510321749) (lf 3424627) (lf 62125695688721)) (node (lf 4094074909) (lf 7584161865) (lf 10469810204) (lf 4094074909)))) (node (node (node (lf 319495) (lf 581699) (lf 1062978719843958954) (lf 1876131)) (node (lf 1794205) (lf 14027432139) (lf 25636356158) (lf 126458870415456)) (node (lf 58827831877675) (lf 14564368533) (lf 3490127) (lf 58827831877675)) (node (lf 7718002739) (lf 1843297) (lf 3383707) (lf 7718002739))) (node (node (lf 614411) (lf 1876173) (lf 62129722695761) (lf 126455514972206)) (node (lf 1297089471455658000) (lf 114363102478534) (lf 3178773) (lf 133057014022256)) (node (lf 8633913990596238000266) (lf 729161) (lf 3490145) (lf 8633913990596238000266)) (node (lf 16443220149) (lf 106994141352965631956762658) (lf 126453501706256) (lf 16443220149))) (node (node (lf 5301985291) (lf 4899528713) (lf 1666395641519816754) (lf 13826023502)) (node (lf 1482921) (lf 132505178595533) (lf 3244331) (lf 1482921)) (node (lf 15906218125) (lf 1558297154224275530) (lf 3244397) (lf 15906218125)) (node (lf 1414164371881812018) (lf 57731273252903) (lf 128653061865496) (lf 1414164371881812018))) (node (node (lf 10182981059645553156114) (lf 120410416455883) (lf 1982694) (lf 123159127523406)) (node (lf 1384489) (lf 6107603027) (lf 3326269) (lf 1384489)) (node (lf 132503030849709) (lf 6241755165) (lf 3408249) (lf 132503030849709)) (node (lf 12685107373) (lf 132506789404873) (lf 131951865233436) (lf 12685107373)))) (node (node (node (lf 1368199) (lf 1630403) (lf 1941613) (lf 15704809578)) (node (lf 14698373259) (lf 15906513101) (lf 3293443) (lf 15435874405)) (node (lf 90067113590792198824411146) (lf 9003002018649834406036) (lf 3424599) (lf 90067113590792198824411146)) (node (lf 133052988022946) (lf 12986944728738600517664) (lf 3506559) (lf 133052988022946))) (node (node (lf 13624500363) (lf 5302198343) (lf 1657386792527724592) (lf 12482797626)) (node (lf 352291) (lf 1712209) (lf 3490073) (lf 352291)) (node (lf 7315234859) (lf 5973385241) (lf 3309923) (lf 7315234859)) (node (lf 170428463513638) (lf 8929260084949279064226) (lf 85772107743256) (lf 170428463513638))) (node (node (lf 5435957261) (lf 14564270279) (lf 16309313747) (lf 15033983072)) (node (lf 1876149) (lf 114912858284177) (lf 3522863) (lf 1876149)) (node (lf 96768768688294) (lf 120960977617098) (lf 3408241) (lf 96768768688294)) (node (lf 12685107379) (lf 1612345298024710182) (lf 10940022812) (lf 12685107379))) (node (node (lf 1253511) (lf 129207314800843) (lf 206715971502168) (lf 128656685744206)) (node (lf 7046766601) (lf 7718199315) (lf 3195205) (lf 7046766601)) (node (lf 16174686383) (lf 121510733455517) (lf 3506553) (lf 16174686383)) (node (lf 851282596235411612) (lf 59930565173323) (lf 12482723875) (lf 851282596235411612))))) (node (node (node (node (lf 1138823) (lf 12617973936) (lf 1630362445917274154) (lf 13825064995)) (node (lf 10330573028833030774792) (lf 8634058123378647646346) (lf 7852630077) (lf 15369715802)) (node (lf 12416589993) (lf 1744981) (lf 3211591) (lf 12416589993)) (node (lf 16174686377) (lf 1008927826794610844) (lf 3391869) (lf 16174686377))) (node (node (lf 40133852274697) (lf 1646787) (lf 7315497005) (lf 11677491246)) (node (lf 12684861581) (lf 5436465227) (lf 3482023) (lf 16241279077)) (node (lf 129205167038635) (lf 188022797303890) (lf 3440987) (lf 129205167038635)) (node (lf 4094107701) (lf 123709823844560) (lf 95667175669776) (lf 4094107701))) (node (node (lf 112710479126669) (lf 98531217785703672605851654) (lf 132506990739664) (lf 12483076154)) (node (lf 1466531) (lf 62128917192783) (lf 3293473) (lf 1466531)) (node (lf 12684992683) (lf 123159866671256) (lf 3506535) (lf 12684992683)) (node (lf 466969) (lf 893029) (lf 10201096216) (lf 466969))) (node (node (lf 96766755176584) (lf 15638143177) (lf 7852679221) (lf 15704342595)) (node (lf 3154436103) (lf 123709085556881) (lf 3522871) (lf 3154436103)) (node (lf 1450033) (lf 6241869909) (lf 3539313) (lf 1450033)) (node (lf 4094124085) (lf 7584161895) (lf 113260167282716) (lf 4094124085)))) (node (node (node (lf 1597579) (lf 1507504) (lf 129207851638955) (lf 15033172003)) (node (lf 972878684850651272) (lf 6241787981) (lf 208914994659388) (lf 133055537627226)) (node (lf 15637881001) (lf 14832804051) (lf 3408207) (lf 15637881001)) (node (lf 3959857203) (lf 778331) (lf 3506557) (lf 3959857203))) (node (node (lf 900812294115631238) (lf 1745097) (lf 1067481769849749676) (lf 123156980039726)) (node (lf 53328528777241) (lf 114912858300615) (lf 3211529) (lf 133056342933606)) (node (lf 129205167022219) (lf 729173) (lf 3375457) (lf 129205167022219)) (node (lf 12416622741) (lf 1859683) (lf 119856431841296) (lf 12416622741))) (node (node (lf 3154255879) (lf 1035937878814244998) (lf 1085497268139327664) (lf 131953878499386)) (node (lf 1417379) (lf 62128917192777) (lf 3309861) (lf 1417379)) (node (lf 15906250925) (lf 12765570287955625001034) (lf 3359083) (lf 15906250925)) (node (lf 101716906541208) (lf 1941733) (lf 123155503644696) (lf 101716906541208))) (node (node (lf 15944596496403) (lf 50033081278475) (lf 134706483601589) (lf 16241279043)) (node (lf 127005338443943) (lf 8855378520966094717072) (lf 3506491) (lf 127005338443943)) (node (lf 62125695639569) (lf 6510321741) (lf 3506547) (lf 62125695639569)) (node (lf 4094009373) (lf 7584161833) (lf 15369207836) (lf 4094009373)))) (node (node (node (lf 4765048839) (lf 614467) (lf 129758144315562) (lf 15435874339)) (node (lf 1532043) (lf 14832738507) (lf 3162371) (lf 128657893703776)) (node (lf 32438747488267) (lf 16443482325) (lf 3277139) (lf 32438747488267)) (node (lf 92487031319405306755432466) (lf 53332555800657) (lf 3408255) (lf 92487031319405306755432466))) (node (node (lf 1155211) (lf 1876181) (lf 62129722695729) (lf 128654538260526)) (node (lf 1297089471455625232) (lf 13960339658) (lf 3195157) (lf 1297089471455625232)) (node (lf 8633913991695749628042) (lf 5973286937) (lf 3514795) (lf 8633913991695749628042)) (node (lf 9002857885867424759956) (lf 106994141370980030466244642) (lf 128652524994576) (lf 9002857885867424759956))) (node (node (lf 5301985287) (lf 5973352521) (lf 1666395641519685682) (lf 14630469699)) (node (lf 1876137) (lf 114912858316945) (lf 3457325) (lf 1876137)) (node (lf 1433647) (lf 14832853203) (lf 3309933) (lf 1433647)) (node (lf 1414164371881812010) (lf 1612345848116297798) (lf 131951596797976) (lf 1414164371881812010))) (node (node (lf 99516339658901) (lf 129206509478091) (lf 7852597337) (lf 13825253454)) (node (lf 7046766631) (lf 7718215763) (lf 3350935) (lf 7046766631)) (node (lf 11879702697) (lf 123709890978005) (lf 3424633) (lf 11879702697)) (node (lf 12685107357) (lf 1049465172316979368) (lf 133051376877596) (lf 12685107357)))) (node (node (node (lf 1630343) (lf 1663171) (lf 7584194667) (lf 16107462768)) (node (lf 119859250954378) (lf 14027432077) (lf 3326211) (lf 15436914790)) (node (lf 90068884478223274941366282) (lf 6376071251) (lf 3473751) (lf 90068884478223274941366282)) (node (lf 1482805) (lf 12986944728738600452128) (lf 3539327) (lf 1482805))) (node (node (lf 15944059559947) (lf 6912811079) (lf 1657386792259289136) (lf 13087752250)) (node (lf 417827) (lf 62127843434573) (lf 3522841) (lf 417827)) (node (lf 4094042157) (lf 6510288969) (lf 3342691) (lf 4094042157)) (node (lf 170428463464486) (lf 8929278099347788546210) (lf 10200834072) (lf 170428463464486))) (node (node (lf 3288473609) (lf 15638012103) (lf 16309313715) (lf 1876035)) (node (lf 1026919682631073954) (lf 132506252353743) (lf 3309875) (lf 1026919682631073954)) (node (lf 96768768688294) (lf 1810525) (lf 3441009) (lf 96768768688294)) (node (lf 12685107371) (lf 15504007367) (lf 95667980976156) (lf 12685107371))) (node (node (lf 1245318) (lf 120410416439435) (lf 206715971502136) (lf 131955220676686)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 3227973) (lf 11879653543)) (node (lf 132503030849681) (lf 123709890928797) (lf 3539321) (lf 132503030849681)) (node (lf 516155) (lf 59930565173291) (lf 12483584058) (lf 516155))))) (node (node (node (node (lf 1335431) (lf 12617973936) (lf 1630361895557480490) (lf 13825761358)) (node (lf 12416393353) (lf 1679437) (lf 7852499005) (lf 126458467762266)) (node (lf 11879653513) (lf 5973385299) (lf 3424585) (lf 11879653513)) (node (lf 16174686353) (lf 6510338139) (lf 3416479) (lf 16174686353))) (node (node (lf 40134926016521) (lf 1679555) (lf 110016382146554406048989228) (lf 13087653934)) (node (lf 121508719730837) (lf 5436465223) (lf 3514795) (lf 16242221170)) (node (lf 102816082649227) (lf 188022797303878) (lf 3473755) (lf 102816082649227)) (node (lf 12416622771) (lf 15101296856) (lf 102264245534736) (lf 12416622771))) (node (node (lf 918828891648401546) (lf 127007486189767) (lf 132506990739632) (lf 15369453626)) (node (lf 1859747) (lf 53331750412305) (lf 3178789) (lf 1859747)) (node (lf 11611234445) (lf 119311240331416) (lf 3539303) (lf 11611234445)) (node (lf 3825541145) (lf 958565) (lf 13087473688) (lf 3825541145))) (node (node (lf 114358941221000) (lf 1663051) (lf 7852679221) (lf 15705071722)) (node (lf 6912598055) (lf 132506252353737) (lf 3359035) (lf 6912598055)) (node (lf 62125695688749) (lf 6241869901) (lf 3359091) (lf 62125695688749)) (node (lf 4094124077) (lf 7047274569) (lf 119857237147676) (lf 4094124077)))) (node (node (node (lf 106663500660870) (lf 12617973936) (lf 129758144512202) (lf 15033720928)) (node (lf 1286283) (lf 7315529805) (lf 208914457788476) (lf 15033213024)) (node (lf 1400875) (lf 14832836821) (lf 3440975) (lf 1400875)) (node (lf 7717953587) (lf 6376087631) (lf 3539325) (lf 7717953587))) (node (node (lf 900812294652502150) (lf 1876169) (lf 1080994217999302828) (lf 11677769774)) (node (lf 53328528777233) (lf 114363102478534) (lf 3227913) (lf 131957099724906)) (node (lf 6862972516324592599178) (lf 794713) (lf 3408225) (lf 6862972516324592599178)) (node (lf 16443187381) (lf 63229100089443) (lf 123154966773776) (lf 16443187381))) (node (node (lf 5301739527) (lf 1646665) (lf 1990771) (lf 133053390143546)) (node (lf 1482915) (lf 62128917192721) (lf 3326245) (lf 1482915)) (node (lf 12684992653) (lf 1558297154291458130) (lf 3391851) (lf 12684992653)) (node (lf 1531963) (lf 2007269) (lf 15369175064) (lf 1531963))) (node (node (lf 29139004497941) (lf 58829174300683) (lf 134705476960436) (lf 16241942642)) (node (lf 127005338427527) (lf 8855446076609772716176) (lf 3522875) (lf 127005338427527)) (node (lf 11879702701) (lf 6510321693) (lf 3252619) (lf 11879702701)) (node (lf 11658617006051033448476) (lf 7047028777) (lf 126454307012636) (lf 11658617006051033448476)))) (node (node (node (lf 1122439) (lf 680003) (lf 1062978719843958954) (lf 15436374118)) (node (lf 1794187) (lf 15906480331) (lf 3187075) (lf 131956428636256)) (node (lf 58827831894059) (lf 14832803989) (lf 3359063) (lf 58827831894059)) (node (lf 133603213615283) (lf 53332555735073) (lf 3441023) (lf 133603213615283))) (node (node (lf 1400971) (lf 1026937276964864194) (lf 1657386792527921232) (lf 131953073193006)) (node (lf 1335331) (lf 13960339654) (lf 3227925) (lf 1335331)) (node (lf 1417261) (lf 729113) (lf 3539297) (lf 1417261)) (node (lf 4228325415) (lf 133606435250403) (lf 131951059927056) (lf 4228325415))) (node (node (lf 1216014781417340934) (lf 99135754527527676485877768) (lf 1666395090623021106) (lf 14631329882)) (node (lf 1482925) (lf 123709085573321) (lf 3440943) (lf 1482925)) (node (lf 3154468903) (lf 14832853195) (lf 3285391) (lf 3154468903)) (node (lf 1414164371814629418) (lf 1612345848116297766) (lf 133051108442136) (lf 1414164371814629418))) (node (node (lf 117108525703317) (lf 113813212455051) (lf 7852597305) (lf 15369617486)) (node (lf 3825606697) (lf 7718264915) (lf 3547567) (lf 3825606697)) (node (lf 97318524493969) (lf 123709890977997) (lf 3449251) (lf 97318524493969)) (node (lf 12685058205) (lf 1080992018976014504) (lf 11677319203) (lf 12685058205)))) (node (node (node (lf 13356032135) (lf 1728707) (lf 7315742765) (lf 16241279011)) (node (lf 1286173) (lf 15906611405) (lf 3350935) (lf 15704342629)) (node (lf 102816082665643) (lf 5973368903) (lf 3490135) (lf 102816082665643)) (node (lf 3825639475) (lf 12986944728738332016672) (lf 83572547584016) (lf 3825639475))) (node (node (lf 24740957921293) (lf 6912860231) (lf 132507057856689) (lf 113262180548666)) (node (lf 811043) (lf 53331750412361) (lf 3375389) (lf 811043)) (node (lf 7315365933) (lf 6510288921) (lf 3359079) (lf 7315365933)) (node (lf 1515577) (lf 1876069) (lf 10939990040) (lf 1515577))) (node (node (lf 5435957257) (lf 14564335817) (lf 1099011914909499570) (lf 1876163)) (node (lf 1368103) (lf 123709085573265) (lf 3359031) (lf 1368103)) (node (lf 11812593834) (lf 53332555817037) (lf 3457393) (lf 11812593834)) (node (lf 12550824107) (lf 15503777959) (lf 102265050841116) (lf 12550824107))) (node (node (lf 1253401) (lf 129206509461643) (lf 206715971371064) (lf 133054732320846)) (node (lf 12416524455) (lf 133605361361107) (lf 3260741) (lf 12416524455)) (node (lf 11879686289) (lf 123709890863261) (lf 3187075) (lf 11879686289)) (node (lf 4228341807) (lf 59930564976683) (lf 1597475) (lf 4228341807))))) (node (node (node (node (lf 1597575) (lf 1540280) (lf 130307900334283) (lf 14630469667)) (node (lf 14563877001) (lf 5436448843) (lf 208914994790492) (lf 128657491050586)) (node (lf 15637815465) (lf 7852433491) (lf 3162443) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 794719) (lf 3441021) (lf 8855234388183685070992))) (node (node (lf 9740205152083120300038) (lf 1745091) (lf 132507057873101) (lf 113261375242286)) (node (lf 990895282651824268) (lf 5302214727) (lf 3547567) (lf 128658296356966)) (node (lf 129205167055019) (lf 188022797254726) (lf 3490139) (lf 129205167055019)) (node (lf 12685058227) (lf 15101296848) (lf 13087408144) (lf 12685058227))) (node (node (lf 918828892453707914) (lf 113812943986823) (lf 132506990543024) (lf 126456320278586)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 3195173) (lf 10773348927599370633250)) (node (lf 15906218155) (lf 123159866572952) (lf 3211625) (lf 15906218155)) (node (lf 12416622745) (lf 1876195) (lf 113259898847256) (lf 12416622745))) (node (node (lf 114361021636748) (lf 50033081294923) (lf 958549) (lf 16107044931)) (node (lf 6912532487) (lf 123709085524113) (lf 3391803) (lf 6912532487)) (node (lf 62125695688745) (lf 6241869853) (lf 3391859) (lf 62125695688745)) (node (lf 4094124061) (lf 7047274537) (lf 123155772080156) (lf 4094124061)))) (node (node (node (lf 1105927) (lf 1597507) (lf 129758144512170) (lf 1876003)) (node (lf 1532061) (lf 7315628109) (lf 778303) (lf 15369764960)) (node (lf 32438747504683) (lf 16443449557) (lf 3457359) (lf 32438747504683)) (node (lf 3959840787) (lf 778319) (lf 3359103) (lf 3959840787))) (node (node (lf 1138699) (lf 1745101) (lf 1974385) (lf 15369355310)) (node (lf 53328528744465) (lf 114363102478534) (lf 3211535) (lf 133056611369066)) (node (lf 8633859947400709554314) (lf 6510288921) (lf 3440993) (lf 8633859947400709554314)) (node (lf 12685058197) (lf 106993846205060452603936802) (lf 15369109520) (lf 12685058197))) (node (node (lf 5301985297) (lf 7047028807) (lf 1666395641519816786) (lf 13825065027)) (node (lf 1417385) (lf 123709085573325) (lf 3211559) (lf 1417385)) (node (lf 15906349229) (lf 1558297154291458122) (lf 3457387) (lf 15906349229)) (node (lf 11584834534455804051498) (lf 1892455) (lf 126454038577176) (lf 11584834534455804051498))) (node (node (lf 46731190542357) (lf 99740291179273090748661770) (lf 1990887) (lf 119860592590926)) (node (lf 1035920284480454790) (lf 1728595) (lf 3244349) (lf 1035920284480454790)) (node (lf 97318524526737) (lf 6241820701) (lf 3375481) (lf 97318524526737)) (node (lf 12685107381) (lf 108807456308923179341512744) (lf 128653330300956) (lf 12685107381)))) (node (node (node (lf 11208302727) (lf 811075) (lf 129207784521898) (lf 15704342563)) (node (lf 1794235) (lf 14832771277) (lf 3195139) (lf 133055940280416)) (node (lf 58827831861259) (lf 16443416725) (lf 3408215) (lf 58827831861259)) (node (lf 102266662445218) (lf 12986944728738600517712) (lf 3473791) (lf 102266662445218))) (node (node (lf 1663115) (lf 1630279) (lf 1657386792527921200) (lf 133052584837166)) (node (lf 319523) (lf 13893189830) (lf 3375385) (lf 319523)) (node (lf 3288703019) (lf 6510288981) (lf 3162467) (lf 3288703019)) (node (lf 170428463513650) (lf 8634112179769926238370) (lf 133050571571216) (lf 170428463513650))) (node (node (lf 1187857) (lf 14027399367) (lf 16443662563) (lf 15033172035)) (node (lf 1876141) (lf 132505178595529) (lf 3457327) (lf 1876141)) (node (lf 11142112670088899674150) (lf 14698569931) (lf 3375473) (lf 11142112670088899674150)) (node (lf 103916399648939) (lf 1612345848116068390) (lf 10469269532) (lf 103916399648939))) (node (node (lf 116560313417877) (lf 129207314784459) (lf 7852466233) (lf 126457662455886)) (node (lf 7046897705) (lf 6107586579) (lf 3178821) (lf 7046897705)) (node (lf 11879702673) (lf 123709890977949) (lf 3473785) (lf 11879702673)) (node (lf 12684992669) (lf 1925227) (lf 11678277678) (lf 12684992669)))) (node (node (node (lf 13745036271623) (lf 1859779) (lf 7584194637) (lf 16241680498)) (node (lf 10478164998020239958036) (lf 15906480269) (lf 3416479) (lf 15705350250)) (node (lf 96218878664843) (lf 6376071239) (lf 3359067) (lf 96218878664843)) (node (lf 4094074931) (lf 12986944727638820388896) (lf 85771570872336) (lf 4094074931))) (node (node (lf 86321394720907) (lf 5302181895) (lf 132507057660081) (lf 119859250413626)) (node (lf 1368227) (lf 62127843434569) (lf 3440925) (lf 1368227)) (node (lf 90673421238059478307651596) (lf 123709622493337) (lf 3424615) (lf 90673421238059478307651596)) (node (lf 466997) (lf 827491) (lf 95667712540696) (lf 466997))) (node (node (lf 3288604689) (lf 15638077641) (lf 2007157) (lf 15435874371)) (node (lf 3154452519) (lf 132505178595473) (lf 3408183) (lf 3154452519)) (node (lf 11812593830) (lf 6510321755) (lf 3482023) (lf 11812593830)) (node (lf 103366643826858) (lf 1044962122311188646) (lf 10469531676) (lf 103366643826858))) (node (node (lf 10330573028833030774804) (lf 8043708269824413548682) (lf 206715166064696) (lf 123159932829786)) (node (lf 11342766217) (lf 119860996235458) (lf 3293509) (lf 11342766217)) (node (lf 16174686381) (lf 1008927827197329612) (lf 3219847) (lf 16174686381)) (node (lf 516143) (lf 1630362445917470794) (lf 1335363) (lf 516143))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ace2d681690c55 0x1ad616183890551 0x1ade05b80bd07a9 0xaca35cc25d0469) (w 0x14f235dc2b704ae 0x15d426a46bd8b22 0x1b061f186908d7f 0x15ca361c2d30565)) (q (w 0x15d42ad46c58aea 0x10ec364c5730d8f 0x15cc2ba852e8d97 0x1b3e1f184788d9b) (w 0x1b46254858f0921 0x14aa369c5910add 0x16442c746d58b22 0x1b66248852b0daf))) (q (q (w 0x1af42b746db873a 0x1b7e2c884e48dbb 0x31c27f85290995 0x128c2a046e18442) (w 0x1b5e36b856e8dc7 0x1b9e36786e58922 0xd62369c6d309b9 0x8dc15b46e984f2)) (q (w 0x1bb614886b88dd7 0x155a377c2910569 0x1bce2c786f18b22 0xb6616982d90469) (w 0x58213ac2750469 0x3940ab46f5824e 0x1be615c82b48def 0x166a37dc5990921)))) (q (q (q (w 0x19fa37ec491094e 0x3237fc3870716 0x6b423647018186 0x11a40f184888e07) (w 0x59c1f584368e0b 0x5e00b802c82cf 0x10d4383c6f10a79 0x11fc36484368e13)) (q (w 0x572385c41b07c6 0x6940cb470d82e2 0x12d62b684b48e1f 0xea2388c1c701b5) (w 0x161429647138682 0xb6c1d447158b06 0x1c6629985308e2f 0xea238dc55f0a1d))) (q (q (w 0x14cc288471d85ca 0x1c7e25084e08a23 0x164428f47218372 0x13aa392c52b0e47) (w 0x161427344a5894a 0x1296252852689cf 0x182632a86090019 0x32393c7230b01)) (q (w 0x32394c60d0cb2 0x234395c63b0bf6 0x1cbe0a481f88e5b 0x8d2398c2070416) (w 0x1242399c37505aa 0x1bf427147358b2a 0x1cde0a582088dfb 0x135a388c1c90e21))))) (q (q (q (q (w 0xb3c11a44d78946 0x1cee1c586828e73 0x8d4308c6110019 0x1cfe04a800c8e7b) (w 0x1d0610d821d06b1 0x11f43a1c6d30371 0x1d1e2ba85188e8b 0x15bc3a4c5910a29)) (q (w 0x1d362af85968e97 0x143226cc4a709b1 0x5723a7c3250e8e 0x5b41044751823e) (w 0x1d563a4852a8ea7 0x18823abc5850b05 0x191438881ff02da 0x13dc11045fb8bf6))) (q (q (w 0x189404987008eb3 0x1274266475b83fe 0x24c304449d818e 0x24c00644cd812e) (w 0x1d7e0bc82048ebb 0x6ec0e884e709bd 0x1d8e2c285208ec3 0x15fc25947658a2e)) (q (w 0x138635f84e08967 0xb3c1598293074d 0x1d9e0bf82088d7f 0x6bc18a80a500ed) (w 0x29610c824a80ef 0x1a120d7c27b06b1 0xf8c1eb476985ea 0x1db6383843a8ed7)))) (q (q (q (w 0x1dbe2fb86250019 0x181632886050019 0xfca3b8c12502b9 0x1dce223844504be) (w 0x11223bac5330b31 0x15723bbc25d04c6 0xd9c33f455d8946 0xa6421647798bce)) (q (w 0x6c394477b8796 0x1bfc3388095056a 0x40c104477d8752 0x1e060d6877f8396) (w 0x1a5c2b9846108f9 0x1a442ad846f0942 0x1e0e20d870b0872 0x155c23786c10869))) (q (q (w 0x137423084a90d2e 0x57c06e81b90e8a 0x123c19a878302c6 0x1d161c3841b037a) (w 0x11fa3c1c5910a95 0x1cfa364c4350d92 0xcd42e5878580f2 0xe1c30686590dfe)) (q (w 0x1e2612482b48f0f 0x183432c87850dfd 0x3f400e80ee8f17 0x1a44385816302be) (w 0x1df23c6c60d037a 0xad43c68245068e 0x1e2c2e587450572 0xe3c1c386710f0e)))))) (q (q (q (q (q (w 0x5840b88130848b 0x25c03d801902be 0x91434a8785012a 0x1a4c30686590dfe) (w 0x4540e94245870e 0x19042f3874583ce 0x1df624780970122 0x1e1e06780d50395)) (q (w 0x11841d5845d0d2d 0xd5c23e840508be 0xadc2b7854f04ca 0x6c08a84a90946) (w 0x1c3c27284e9066a 0x1df42e5807b0c82 0x1bfc0de8785012e 0x18341c786710cb2))) (q (q (w 0xe1c122862b0d26 0x128e2ba8568848b 0x1592272c6f10a95 0xa6421544e98b22) (w 0x34c0858449088a 0x159607286848a97 0xe0a1cfc6cd073d 0x89411387410122)) (q (w 0x1b360d481f88ad3 0x100a378c56f08fd 0x15ba272c43909ca 0x12842c3477d8dbe) (w 0x10aa250c5730916 0xf8c364478b8796 0x4740ae46c98836 0x1e3e2be84928f1b)))) (q (q (q (w 0x1e460638001098a 0x159a3c9c33d08f9 0x137c0db47958b0a 0x127e2478567093e) (w 0xc6c0db86d308f9 0xc6e247849f08a6 0x124e24a84930001 0x1ea24ac2570149)) (q (w 0x70c0dc449f8006 0x5840b6813089bf 0x1d5c2ac456782be 0x81a3cbc48d0ab3) (w 0x6c15a479983c2 0x5840a481308f37 0x25c00c82070416 0x183437f80950e52))) (q (q (w 0xc6a3cec245070e 0x1a5c0c884610386 0x1184229479f88de 0xe1c3cf47a18322) (w 0x13540e187208f3f 0x1e7c34880e502ae 0x190408a8387091e 0x1e142e58163012e)) (q (w 0x135637f83870c1a 0x12a425b805b0105 0x70c19a81b909ba 0x1b4c23f405b891e) (w 0x135410544a98372 0xe1c349879d0c56 0x91637f8569048a 0x125615b84950565))))) (q (q (q (q (w 0x58225bc1410261 0x159c26ac0bf0182 0x60c0fc820489bb 0x13b22b3c0cf01a2) (w 0x118424544a7894e 0x18360e187928ad3 0xada1cfc33d073e 0x3941ec46d38036)) (q (w 0x3141e383b88e43 0x1e4e36f85808773 0xada3cec36d090d 0xdc20b479f84fa) (w 0x9e415b47a3806a 0x6c1c786710f4b 0x1bfc04a8729048a 0x118418d4245870e))) (q (q (w 0x1bfe1f1847e8637 0x11523d3c12702b9 0x157c2a747a98322 0x1eae07d815c8a9f) (w 0x58407d801901dd 0xd40b040fb82ba 0x13543b747ad89ba 0x45420147af801a)) (q (w 0x15362c2854c8f63 0xad23d9c18100c5 0x1e400647b585ae 0x5d60ba815e8f6f) (w 0x1cca283c57d0a0d 0xe941d4873386e6 0x1eee16d83a28f73 0x12323dec1630871)))) (q (q (q (w 0x1d242ab47bf8836 0x1f0e20d84388f83 0x8d23e2c5750a7d 0xd40ae47c786ea) (w 0x1f2e18682348f93 0x110c223810707e5 0x6e427081568f9b 0x16e24781c300b6)) (q (w 0x1f1a270c2590469 0x161428b47c786e6 0x1f4619a847c8f9f 0xf5a3e9c0370565) (w 0x582383c43b0e0e 0x153c20147d58252 0x1f6612c82b48faf 0xb5439c47db8752))) (q (q (w 0x1f7610c82b68e73 0x1dec39bc14f0e6d 0x1f7e16d82ac8ef7 0x323f0c38b0c11) (w 0x1f722dec5c50b7a 0x6a410447dd8436 0x61c3f2c20b0fc7 0x13da3f3c0d101aa)) (q (w 0x1e3e11080010f1e 0x1bc0358023003e 0x7e054807f0106 0x1c3c0cb81a7040d) (w 0x62c0c7879080df 0x3943b683d4834f 0x6c4236476d87c6 0x1fae0f983808fd3))))))) (q (q (q (q (q (q (w 0x72a064c0c90019 0x1fb610482070206 0xe923f7c2e50469 0xd143f8c3a9052e) (w 0x19ba3f9c229045e 0x19d23fac38f0716 0xe3c30247f7871e 0x82c0a482068ff3)) (q (w 0x1df63be86fe8ff7 0x1ff61d3825d0749 0x19e23ffc38f0ca1 0xe3c2d44801871e) (w 0x7e024801e9007 0x19ea402c38f0c4d 0x97c1d44807871e 0x202e1c5863e9013))) (q (q (w 0x18a2406c38b0d09 0xe2c2e4480f8716 0x204e1c586889023 0xe721dbc3c7076d) (w 0x14cc2b04815859a 0x206613c82ac902f 0x74a40dc17702b9 0xb8c1d3481d83ce)) (q (w 0x124436b847c903f 0xe62410c4610daf 0x1d8c2c948238db2 0x209e248834b104b) (w 0x71601081c50105 0x20a6133826b0f1d 0xa061ac80370501 0x1112215c29d0855)))) (q (q (q (w 0x106c1ff482b8306 0xbdc178878e905b 0xd0419f8234905f 0x1fbe17087ee9063) (w 0x1124221814b0855 0x3408f80da9067 0xd3a08fc0ed01d6 0x1eac0b0483586be)) (q (w 0x20de13282b28f57 0x20e61a687250731 0x6da40bc8170a61 0x1d42ed46fd8dfa) (w 0xaf615e839c80eb 0x147241dc1810415 0xc943bac4910eea 0x20fe2c98490907b))) (q (q (w 0x20fa420c36d1045 0x121c421c5830b0a 0x211e1af8822908b 0x164a424c1f3040d) (w 0x8822c9c5830b0a 0x1f3c19245018a02 0x145419247cf8b06 0x105a425c52b0b22)) (q (w 0x1d342a0484d8756 0x18d41f183d30922 0x213e04280628e9b 0x11fa426c1471099) (w 0x18d41f183d30dba 0xb6c15946dd8c62 0x1c2638483d290a3 0xd7c1cb8715090d))))) (q (q (q (q (w 0x92c15b485388be 0x1b541cb48558c4a 0xb0c38446d58b1e 0x14cc28e485787c6) (w 0x12442c9848c90b3 0x15d428c83248b27 0x8f41c6883c90b7 0x7ec3ae862090bb)) (q (w 0x17dc196885f90ba 0xd9c2ed48618c4a 0x10d415c83a890c7 0xf4c29e85910aae) (w 0xc6229ec32907c6 0x1d61ad836700ea 0xc6618783130749 0x219620b81470859))) (q (q (w 0xcfc433c77b0751 0xeac36e81c30b7e 0x1b76117862f10ca 0x21a61d482b90551) (w 0x217a435c23d1079 0x18a442a86270c4a 0x14f242fc5f70c62 0x18bc31a88650756)) (q (w 0x166a29ec22f0832 0x12440ea8865894e 0x21b617b882883ab 0xea421f87110415) (w 0xcd42df853d0852 0x2184315885f0652 0x18a442a8627047a 0x1cfc318862f0bee)))) (q (q (q (w 0x36a21fc6250bee 0x10a4224808b020a 0x18d40de83e10b7e 0x1b3c23e84790c1a) (w 0x121c2c185850ae2 0x17dc429835f0572 0x11ac22f84190c5e 0x18aa18bc317061e)) (q (w 0x1836196853d874a 0x1cfe20387a30edd 0x58c429c1bd0415 0x15bc21b847f10ab) (w 0x1cfc21f485f8aae 0x138e27a84e2887f 0x21a239fc1c30df9 0x1832430c627047a))) (q (q (w 0x1bac425460d8652 0x1bae15982b9072e 0xae415b82370e11 0x215a384c3e30566) (w 0x18d43848627047a 0x79c0e847098c56 0x21a6159862690af 0x203c314832d062d)) (q (w 0xc4c18786310a7a 0x16043ce85da862f 0x12442c785910122 0x106404b862103f6) (w 0xc942af851a8f3b 0x20143ce853c90df 0xc4c18b835904f2 0xe5a18bc45f061e)))))) (q (q (q (q (q (w 0x21c621a879d902e 0x21c415c82c310d1 0x106431a83e306be 0x4b2434c62b0c62) (w 0x822439c41703ba 0x6540eb80db0306 0x116c20b812d10eb 0x10a4001862f0bee)) (q (w 0x614023806690ef 0xb140ef85a303e6 0x7ec1cb86210572 0x1174204885d1096) (w 0x1bac313823d10ee 0xd7c21480030c62 0xc5c407832d10d2 0x18a4315822f087e))) (q (q (w 0x21de15c879a90d3 0x18d443b83e310e1 0x20d243cc6310832 0x21ee29585910a3e) (w 0x112443ec10b0415 0x1e42df487f8306 0xe5c15c887e9103 0x17dc0ca80db10f6)) (q (w 0xcb440786290c5e 0xd7c43c842900de 0x994203827f08ba 0x17dc315832d10d2) (w 0xc5c001822f0c4a 0x21a64078629087e 0x8f443dc2b70c4d 0x21a431886dd046e)))) (q (q (q (w 0x117443a84168dbb 0xc9243ac62f0bee 0x160c24648838a2e 0x176c44183670b0a) (w 0x10240ef81e1011e 0x10a420c887508b6 0x7ec42e4583847a 0x214431385830c42)) (q (w 0x18a418b86310dba 0x22022c1c869101e 0x160e21f8583066a 0x81236ec1bd040d) (w 0x15bc23f8851837a 0xd9c1a7851f0b22 0x52c0a7808f0bb6 0x2176314862f085a))) (q (q (w 0x21740cb80d50859 0x18bc2fb863507c6 0x21fc06d41978c62 0xb6c31785f7032a) (w 0x21d619f83a890bb 0x18840fd873f0b7e 0x217616d818910ba 0xd3c2b985750a45)) (q (w 0x10a442e488588fe 0x65e407822f032e 0x65c194871710cd 0x994203827f08ba) (w 0x8bc31288690b06 0x65e21f83170006 0x18bc384884d0859 0x21ca2c1c6310832))))) (q (q (q (q (w 0x77c310470988b6 0x1232426c1e103ce 0xe5c29885330b16 0xd641ad82b30572) (w 0x8f43e7848c90bb 0x1024426885d0c4e 0x160c214870908ba 0x176c3158245065a)) (q (w 0xd641ad837906e6 0x18c411784190bee 0x65c21f83170006 0x160e19483a4887f) (w 0x7ec39f87850b7d 0x18942fb80970c42 0x117440287098312 0x65c21f840704f2))) (q (q (w 0x6ea0cbc46f062e 0xb0c438431789c6 0x18aa203c35f065a 0x189c1f18407074e) (w 0xd6440782b30c52 0xa7414a84190c62 0x8d421386350532 0x11bc3178625032e)) (q (w 0x101e392839a832f 0x8f421a87c10641 0x148c1a6443f8586 0x8f419085190aea) (w 0x21e431347258c4e 0xe1431a83e3087e 0x18823c2c4190c62 0x1bcc24847c1812e)))) (q (q (q (w 0x14dc2be84f68de7 0xafc23383b30442 0x150c21a86cf07a6 0x164429985570ade) (w 0xf8c19085150a3a 0xf8c1e942bf847a 0x1464363843489ef 0x8f415f83210576)) (q (w 0x13ec11042bf87c6 0x14762ac848689f7 0xafa363c27d0565 0xacc31388050c1a) (w 0x188c14a829d0532 0x10641fb862d0bea 0x3215fc6350c62 0x105c13e835f0f0a))) (q (q (w 0x10b431285f7028e 0x18bc196843f0c4e 0x18c431a83e30832 0xc2c314880f0a7a) (w 0xafc11a82fd0612 0xbbc22686250c5e 0xafe237819708b2 0x92e125879f0019)) (q (w 0xe5c1a582b9106d 0x16442ba852b0a46 0xd7c19185150a32 0x18c4196835f0e4a) (w 0xc2c314880f0a7a 0x109c11a82fd0612 0x65c177846f057e 0x1f020cbc6250c5e)))))))) (q (q (q (q (q (q (q (w 0x9cc15942bf83f6 0x20bc193443f8e72 0x10fe21f82348a7b 0x183613b837506b1) (w 0xe1c392c84b072d 0xac23c2c2c3047a 0x13fc11042b1846e 0x1e7e2cb849089ff)) (q (w 0x1b5424847c18abe 0x1c9611e87248dab 0x1242293c5330a4d 0x1b9c31a47cf90ca) (w 0x1d363a68630906f 0xe5a41bc8370c61 0x21362c8852b0df2 0x1d3424882370b1e))) (q (q (w 0xb6c3e6485d86be 0x219e0fd862090cb 0x103c206803904fd 0x21c6291883490d3) (w 0x18d23e7c7cf03a1 0x18aa439c63109ee 0x203c1c386e906e6 0x1c961af872490f3)) (q (w 0x20ac222817f01b5 0x1b6636c839a910f 0x9943db80350825 0xca419a85bf10c2) (w 0x143419286250bee 0x14fc2af85750a36 0x21a41d588730a82 0x8f411786250692)))) (q (q (q (w 0x73a28dc6310c4e 0x1174276810d0312 0x166c1d584f5081e 0x18840f384910e9a) (w 0xafc04880970bb6 0x8f40cb851b0c52 0xd32276c6310c4e 0x9ac133804d105e)) (q (w 0x15d4292850d0552 0x1362a0853f0abe 0x36c38881ef0365 0xf84222882b02fe) (w 0xd6c18a804d07a6 0xcc419a85830b7e 0x18b42fb85f50c46 0x6ce313823d0c5e))) (q (q (w 0xf4c28dc86f0a81 0x21b41a64541847a 0x1341ec80e7069e 0x23c431404d847a) (w 0x14842a083e5009a 0x18840d988830b0a 0x18b42fa862303f6 0x136313823d0606)) (q (w 0x39c13582670a79 0xf4c1ec82a907ca 0x157c28c853f0a1e 0x12442ca85970aea) (w 0x21a41d5845b009a 0x18b42fa86230692 0x189c11e822f0c4a 0xaa43e0850e809b))))) (q (q (q (q (w 0xdcc1ac8265057e 0xae42d1804d0c52 0x8f427687cd05d2 0x65c318862f0c4e) (w 0x58c15c843a809b 0x16fc03c824a8367 0x13431285f7066a 0x13b628d88728497)) (q (w 0x143e20781dd08b9 0x7ec31084ed0756 0x92e0cb824b107a 0x146624888250699) (w 0x1e43ae862103f6 0xcd418e85bf00ea 0x1d631285f70652 0xadc0e182651109))) (q (q (w 0x17dc3ae80790b7e 0x28218ec35b0c4a 0x176c1b380a90076 0x82441781e103e6) (w 0x10d41918163083e 0x156c25f85150876 0x15cc2b785750b22 0xcfc2df81c308fe)) (q (w 0xb742d1831d074a 0x18b42fa86230572 0xe9c18683a8863b 0x7ec310831d097f) (w 0x82c0d984be863b 0x155c2b7847f037a 0xc74248858f0b22 0x8dc11d824100ea)))) (q (q (q (w 0x18d41f1804d0496 0xdcc37440758c62 0x18a443280748367 0x65c317804d0366) (w 0x189c1618724809b 0x20d4426851e80eb 0x13b411b82b704ca 0x7ec310850f0756)) (q (w 0x18c4196863500ea 0x134315835f032e 0x1dbc39f88808497 0x103422e80390312) (w 0x92c42e83ab081e 0x18ac196863500ea 0x1d60cb8631009a 0xf52125c7250c4d))) (q (q (w 0x150c2bc847f036a 0x77c20586ea836b 0x20ac0bf80db03de 0x116c0da83e1088a) (w 0xcb431785f70756 0x81218ec1fb0c42 0x36c41581830216 0x117409181d7032a)) (q (w 0x7ec310831d081e 0x1664248862f0bee 0xd7c1cb85310a66 0x18ac19682b90496) (w 0x65c3e68631009a 0x1d3203ac0750c5e 0x92e31881d7847a 0x92c1d5870908b9)))))) (q (q (q (q (q (w 0xae436a431d857e 0x9e41ad845b8566 0xafc18e86270dd2 0x18a4026862b065a) (w 0xafc435431d80ea 0x143e318832d0c52 0x13ac04b881d0c41 0x176c08685310a66)) (q (w 0xd6c1bc8413072e 0x143c31386e904f2 0xc743e682b9057e 0x18ac19680750c52) (w 0x1360cb862f009a 0xca42c182970751 0xa4c14883a680eb 0x13b41d5840d063b))) (q (q (w 0x189c11e807506f3 0x1fbc3e640758c62 0x8d40cb843f00ea 0x1d63178625009a) (w 0x14c429981b510b9 0x103415c83ab072e 0x1e1431382730566 0x18c431a83e306be)) (q (w 0xacc0eb8626836b 0xd6415f83ab052e 0x6d43148277081a 0x1c9431441b58c62) (w 0xa4414b862706b2 0x6d43e682b905a2 0x8d403a862b065a 0x65c312862f009a)))) (q (q (q (w 0x21e421f404d8c62 0x18943178245100a 0x6d611e82a880eb 0x18bc18c831d0469) (w 0x13422b840d0c4a 0x1ad20ebc19700ea 0x21c43144277847a 0x143413b862704f2)) (q (w 0x117c36785730aea 0xdb41cb42d184ca 0x1644048852b0bb6 0x9fc11e82a90a12) (w 0xc6613286250c4e 0x15cc23c83e1110d 0x9e431488710aea 0xa4411a846b0632))) (q (q (w 0xb4431a87cd0572 0x9940eb862b065a 0x115c207840d0072 0x18bc2fb804d08be) (w 0x1d431881970c4a 0x87c1dc404d88de 0x5e07f801680eb 0xbfa07fc0c5076d)) (q (w 0x3141dd41d7843a 0x666061819885a3 0x4c2096c0c10259 0x30409741318182) (w 0x9fe10d827e825f 0x3ba17fc21d0601 0xf3438140ef817e 0xc661e6846c8603))))) (q (q (q (q (w 0xa0a099c0c10265 0x86c37642838436 0xede1e483f4863b 0xfca1dcc3cb0859) (w 0x30c38743bb8792 0xfd606084b687e7 0xafa216c3130fd1 0x2e408d42bf83fe)) (q (w 0xfbe1e083ee8237 0x64a137c21304dd 0xf0c21241938176 0xbee10a82fa884b) (w 0x3a205cc0b90231 0x84412140e9816e 0x90e05e83b08233 0xeca1d7c0bd075d))) (q (q (w 0xe1441a43b1817a 0x3ee26a80fa8767 0x47a037c0c300dd 0x7ec3b040c38182) (w 0x115e1098828823f 0x20ba236c385108d 0xe1441c44b7842a 0x13ae247884a89ab)) (q (w 0x224cc4990001 0x125c000449b8936 0x125e26280c68003 0x31a262c4c7018d) (w 0x132c06344c78992 0x4fe269813e818f 0x882264c4f90441 0x141412a422189fa)))) (q (q (q (w 0x12462cd849084ab 0x4fa12ac57504a9 0x14cc25c413f8abe 0x12ee27a84ba8973) (w 0x2265c57d0a6d 0x15fc26240018afe 0x13262bf84c8898b 0x131a256c56d0959)) (q (w 0x15b427d44c78ada 0x8862aa822089a7 0x1262261c5290985 0x14a427f44998a52) (w 0x13c627984f089db 0x3224dc4f30935 0x33400640bf817e 0x316062800c819b))) (q (q (w 0x3205ac0b50019 0x32c00640c18182 0x13ce2ff800c8197 0x3227ac6150019) (w 0x186c00644f98c3e 0x13f62ec800c89f7 0x3227fc6190019 0x1406d400d8b42)) (q (w 0x2600480da800b 0x90a06dc60101b5 0x85c1d74243842e 0xec610b83b0875f) (w 0xeba121c3bf0485 0xefc1d843af877e 0x141632e86108763 0xb42284c21f01fd))))))) (q (q (q (q (q (q (w 0xf3421642d1878e 0x31610f80c4879b 0x13ca05ac5fd0169 0x197406d442d841e) (w 0x13ce33084f481b7 0x13ea27ac66d09f1 0x178427e44f98cd2 0x13f633284fe89f7)) (q (w 0x1d12006c5a70019 0xc241d244ff83fa 0x189411a850f8616 0x13b228ac04d0c5e) (w 0xec228dc3310656 0x160c1bc451f8a72 0xa44149823d0f9a 0x10fc20688050c4e))) (q (q (w 0x18c428a822f08b2 0x1340cb862f0c4a 0x9a40da437988de 0x10d228ac627036b) (w 0x18cc1f185218836 0x106c3cb452986f2 0x14c61bc86330a52 0x6d41a787630a15)) (q (w 0xb6c285c62704d2 0x18cc15c85310c6a 0x176c0f383a906f2 0x14c61ad830d06f6) (w 0x14ce15c82db0a29 0x52c06783bb0891 0x14a431a45378f16 0x14fe15c82e10a7b)))) (q (q (q (w 0x145615c82cf0a29 0x209a2a0c763107d 0x94c370454384d2 0xf941f386e08aab) (w 0x35401a812e8ab7 0x157e1e6831903be 0xc8a2b6c6f30871 0x142a2b9c47d0e96)) (q (w 0xde43198629101e 0xa0c369450b8572 0x12fc28580930eb6 0x1894317823506f2) (w 0xae4299853c8a17 0x203c31483790c66 0x1c6c2df88750a67 0x1b443cf873f0aae))) (q (q (w 0x14c40c486210a16 0xd6c185831308ba 0x18bc11a863101fe 0xde4314880f0c4a) (w 0x18a41b3850a8627 0x23c2ed81fb0c42 0x1884184830f08ba 0x3fc31881fb074a)) (q (w 0x1894317823506f2 0xc3c1d2450b8626 0x16fc0c4873e8a63 0xe8c184833f08ba) (w 0x155c38d85310a66 0xc4c28586d10f3e 0x18bc11a863101fe 0xc4e1bc880f0c4a))))) (q (q (q (q (w 0x6da285c6c508fd 0x70c0c4856309c6 0xc3c2df845d0a52 0xb6c31a87b9067e) (w 0x3fc318862f0572 0x12fc17e83790c4a 0xbf415f83790502 0x1894317823506e6)) (q (w 0x6f428543138626 0x7641a782070a46 0x7642af845c83b3 0x1fc4310832903ae) (w 0x203c11780ff03f6 0x1f3431a83e306b6 0x18a4134862f053a 0xacc31383790c66))) (q (q (w 0x189418982970526 0x149c1a741d98c62 0x9a40ec850b8df6 0xa4c14b82b30c4e) (w 0x18a4407831306b6 0x216a0ecc3790c66 0x1454313850d047a 0x1fc41d38329059e)) (q (w 0x203c189863103b2 0x7661bc86330c52 0xb3c40286f30a7d 0x7641ba83a7057e) (w 0x1e2a0ecc6310626 0xc4e22184490296 0x18d4416854f0f3d 0x8e43c743798c66)))) (q (q (q (w 0x7dc104450d847e 0x148e37984348a2b 0x207a294c2930565 0x143b7453186fa) (w 0x71c0bf85338012 0x18bc10382090392 0x14fe0e186d68a7b 0x18cc31a841b0b25)) (q (w 0x158e20d86348abf 0xd622b6c41b0ad9 0x11bc0ec45758522 0x15e60f0820883b3) (w 0x1c9c1a6457d82c6 0x16163b283228aff 0x149c1a6458f869a 0x21a41d5844f0ad6))) (q (q (w 0x6660cc81de8b23 0xb740c380d50282 0x82431081030b22 0x7840f38633040e) (w 0xd6c243848b0836 0x18d43bd82f50bb6 0xdec1b9862908c2 0x18dc312862f046a)) (q (w 0xbd41ad857f03b2 0x18bc11a83730c52 0x16460ec86370c4a 0x12fa2c9c8430915) (w 0x189431782350b22 0x16fc19a85728b23 0x14f6103853d037a 0x7842cac57f0915)))))) (q (q (q (q (q (w 0xd6c17a84610a7a 0x203c2c8880f0c52 0x1894317823506e6 0x158229ec1d90c6e) (w 0x79c2ca45618a4e 0x113c1fc84868b23 0x13a41fcc7570696 0x11842b785710e46)) (q (w 0x165620c840c89d3 0xee22cbc08f0c41 0x103420b8599828e 0x16860b188508b37) (w 0x1b822d3c53d0749 0x1c141f483eb0276 0x160421a84390912 0x70c2b945d98aae))) (q (q (w 0x16fc19484610ae7 0x8d42d382f5067e 0x76431b86250c5e 0x1286250847c8bef) (w 0x154e21284ed0aa5 0xafc31445fd827a 0x118429f45f78bee 0x18840c8873e8a7f)) (q (w 0xca429f45ff812e 0x17dc2d3833f0b7e 0x18dc312862f046a 0x41c43e45a783b2) (w 0x6423883df076e 0x7641d382db0556 0x6bc168876f100a 0x203c402835910f2)))) (q (q (q (w 0x7642d383a50612 0x14f4312862f046a 0x14f61b38590835f 0x1b822c8c7470645) (w 0x10ea2d3c421083e 0x6f423a820b02c6 0x11e42ab856f08fe 0x7c410445f78ade)) (q (w 0x9e42cd460182fe 0x18463f881ae8b37 0x30230ac08f10cd 0x1894209812b00f2) (w 0x20cc2b184868257 0x11e429383e10b16 0x18cc13484e90696 0xbd429e86210256))) (q (q (w 0x18dc230862f0fe6 0xa4c14e835b03b2 0x6bc1be85db052e 0x9a42c2834a89d3) (w 0x14f4310812b0c66 0xbd430a85db06ce 0xa4423083290fe6 0x18dc27483a70532)) (q (w 0x189c19481af03b2 0x122a095c6110c52 0x1b9423c44e98f32 0x1184213844307c2) (w 0x158e2c887348a7b 0xca40ec863705ea 0x4ae30886290256 0x1b52299c62f0a65))))) (q (q (q (q (w 0x3dc1f745858586 0x162e36b847907df 0xfac21d80f508f5 0x185620d84868b23) (w 0x822212c5510849 0x6142244551830a 0x186e11f83248c33 0x103230fc2690a15)) (q (w 0x11bc31843b5876a 0x11bc31b46b58c6e 0x1b560de87988d9f 0x162a375c32d10d5) (w 0x13242a387350d8a 0x151c11c83248a8f 0x18b435a836b08c2 0x1bac217832d0c46))) (q (q (w 0x151e1b487350e8e 0x189411a82fd0099 0xfbc23e458b8c5e 0x4ec24443ef88f2) (w 0x67406384210872 0x13b429c83af08a2 0x20842c8847907d2 0x1cd436284a308c2)) (q (w 0x1e7c2ae883f0eae 0x10d424084788dd7 0xfdc37586ce8ddb 0x18c42fa86230c5a) (w 0x68c09d81ec8d9f 0x118441084890bb2 0x31c38280b88bb3 0xde4200826d026e)))) (q (q (q (w 0x106c21c85d90486 0x188c31686cf0c66 0x1d5c2a686d10bea 0x18d43cf855d107e) (w 0x134427783e30a72 0xfac1f484d309da 0xdb41b583690dda 0x1cd436286230c5a)) (q (w 0x18d4161879f0aba 0x2205cc32d0a8e 0x614105426d83ea 0x7840c2820c86f3) (w 0x2084230848b037a 0x1c641cb82c50b46 0x18d441f86fb0eae 0x2e635a80b90b0a))) (q (q (w 0x1d1c05c823d0649 0x1c541cc40b98e6a 0x118430a420d8916 0x2e619680b889a7) (w 0x1832277c3e10c31 0x16fa2a3c22f05fe 0x1fbc1d183410bfe 0x1766115862f0c4a)) (q (w 0xb8430883290a79 0xb8605c862b035e 0x146229ec7ef074d 0x8bc29e45ff86b6) (w 0xd62306c62f0c4a 0x1856117861185fe 0x76230cc7bd0411 0x189429e46cf8ffa))))))))) (q (q (q (q (q (q (q (q (w 0xc92375c22b0c5e 0x1cd43a383a90652 0x1bb62378631047a 0x8ac31786250fde) (w 0x1bce05c862b03b2 0x18da381c269069d 0x18340d742e185c2 0x18a417a85428c1b)) (q (w 0x18cc306835b06ea 0x2e431581af05c2 0x176431542e18c6e 0x16fa2a1c6370172) (w 0xca41a0847d0386 0x121c2c386c50752 0xb941f884430832 0x18ac2a1835b08e2))) (q (q (w 0xb8431b84610172 0x2e4375862a85cb 0xb9431482f50bfe 0xb8637982e10c6e) (w 0xdd41d382910c21 0xa8409581af045e 0x16fa095c0b90c56 0xea419483410a7e)) (q (w 0x146c179832285cb 0x7a420f80c70b4e 0x122c24385db027a 0x16443fe835b06ee) (w 0x188c31682e50572 0x1b143a386350bea 0x157441f87570e6a 0x93431b84610f3e)))) (q (q (q (w 0x1ff41ad834c8a7f 0x4ac29f862905ea 0x20fc3b180b90c56 0x1b3c095c63705c2) (w 0x4aa29fc0b90c56 0x2e605c862b0dda 0x157c20d81e10c31 0x1e7c2ae86350c66)) (q (w 0x14e4144851a8a87 0xec415484350bee 0x18c4125823d07c6 0xae42a183f708de) (w 0x1b44311862d0172 0x1e7c2ae86fb0a22 0x4ac22682e10c6a 0xee205cc53f06b6))) (q (q (w 0x48e20b840d0246 0x1de10380770115 0xaec095c41f0869 0x8a41f883128497) (w 0xbfe17f828085c3 0x103420b829d0b31 0x131c268811a87e3 0x5360a680668237)) (q (w 0x1032268c0910bb5 0xa5c35c4427884e 0x128c227453f861a 0x8bc0d745438e6a) (w 0x14b41cb455f8456 0x161e1ad848c8a5b 0x18522ccc4cb092d 0xaca1f8c59b07e2))))) (q (q (q (q (w 0xc2437445d984f2 0x18360a3812c8bff 0x9be3ac850704dd 0xfc2283c32f0645) (w 0x205c21c43f184f2 0x17fe18685fe8c2b 0x13a2213c273084d 0x1b444108581037a)) (q (w 0x18ac196863708c2 0x18660b1843689d3 0x116a35cc2930f95 0x2e4313862904f2) (w 0x91c363876e88b7 0xd2c31446cf856a 0x1b0e13986c28dd3 0xada375c2950885))) (q (q (w 0xa5429b46ed806e 0x81a29bc7cd0566 0xc6618c83010362 0xc4a375c6eb0625) (w 0x217a189c2b504b6 0x1862379c41b0da2 0x6f40e0820b0b4e 0x155c2b7824d08fe)) (q (w 0x1b44178804d08d2 0x116c2b182ef106e 0x18d41f186f30c66 0x18c42fa86230c5a) (w 0x162c13286e888b7 0xbbc22c8427081a 0x14b2213c04d032e 0x109c3e687630572)))) (q (q (q (w 0xcb4237862f032e 0xe5c15c8536832f 0x18bc0cb86d10a56 0xcb422d80b90c4e) (w 0xb5c367419788de 0x116c05c8627032e 0x18ac274846f065a 0x65c11482d70626)) (q (w 0x11bc05c862708b6 0x65e274862b065a 0x134216bc32d0739 0xc4e1af862906da) (w 0x11e20cbc1970c56 0x91c15a44278ade 0x116e17a832288b3 0x11fa268c2f50641))) (q (q (w 0x1ce41d344e98dca 0x2e431381970abe 0x15ca296c6250c5e 0x1f6a29bc46105ea) (w 0x2e4313855f0e72 0xdf40d786250c5e 0x1342296c1970a5a 0x134615a82370eea)) (q (w 0x189c2af87390fb1 0x764312862f0172 0x14a629483808ac7 0x157c39c832909a1) (w 0x18bc05c8627032e 0x74a268c6290c4a 0x14a41d144a5894a 0x18bc2af873909a2)))))) (q (q (q (q (q (w 0x65c05c86270c4a 0xb940d743a38a5a 0x65c2af873906ea 0x189431780b90c4e) (w 0x157c39c83a70746 0x18bc05c8627032e 0x158c31b41af8c4a 0xea20d7c197035e)) (q (w 0x1894317855f0e72 0x2e43138197035e 0x11bc07f845c8173 0x6be25381d2832f) (w 0x812172c4e30371 0x1e7421d43a382c6 0xb3430a881489a3 0xdb4056820c8a5b))) (q (q (w 0x158e0f98866841b 0x60429981ef10cd 0x158c2ed820d0b46 0x5240f080b908c2) (w 0x168c16684d0841b 0x14cc2ed818106da 0x7ec31081ef03e6 0x18dc237863107c6)) (q (w 0x5240b180b9041a 0x1184250420d8416 0xf8c23086b48943 0x14bc362847f08fa) (w 0x98c08383b688ff 0x11a423385a689a3 0xcb410682068a5f 0x176a106c62b0c6a)))) (q (q (q (w 0x16fc05581fb0b2e 0x168c0be8533038e 0x11fc1cc8397059a 0x6f405c82090206) (w 0x7240a685328b17 0x2ac15c85a30b7e 0x11fc1cc8397015a 0x8040d485630bb6)) (q (w 0xc4c0de80b90b16 0x18ac106832d0c6a 0xc4e0948412841b 0xa0a23fc17702bd) (w 0x1232169c2b705a6 0x4340ae456383ce 0xfa41f585a68b17 0xdf41bd82348b2f))) (q (q (w 0x168e230844e86fb 0x135230ac17902b5 0x1c404044d586c2 0x186618481d68103) (w 0x18963d580ef02c1 0x57a317c17902bd 0x1174238417b82f6 0x1d2437840ff81fe)) (q (w 0xadc14882828c67 0x6540ef4635856a 0x103c14a827e8d6b 0x8ac1a346cf882e) (w 0xb741d343438686 0x1b960e4820a868f 0x71c10346e98302 0x1452379c1f50de3))))) (q (q (q (q (w 0xa4c270451582fa 0x138625f82b3056a 0x81a384c3a9068e 0x6c03d470f83ea) (w 0xca43a782a88e23 0x8f41d383a50572 0x13fc3c987be8e2b 0x1d0c37f472583ce)) (q (w 0x5c43b9472781ca 0x5e40ae4171819e 0x30405f81608e87 0x105c306840c8e8b) (w 0x1d361b687248c1b 0x104a3a7c19108a5 0x114a3acc2650832 0x13640ab44538f2a))) (q (q (w 0x1d6e0c8831a82af 0x1ed23aec0e50d21 0x78c0e74247848e 0x1ce23b0c1fb0316) (w 0x1dd61d283a906f6 0x1f823c2c0790c11 0x1e3e3fa82b50036 0x204a00fc371003d)) (q (w 0xca419987bb0b4e 0x1a043fa8245003e 0xd6c1c586530c0e 0x13841d4401f86de) (w 0xdbe16e87088667 0x9cc1dc44e1848a 0x1c26096840f0c1a 0x1db4345846f1019)))) (q (q (q (w 0x1c240e183ab0eb6 0x1c4440982b70506 0x1e3c15c82db059e 0x1e140f988111016) (w 0x58c0a987f5048a 0xe2c103820b0292 0xe9c25f85288e13 0x7e4068818705b6)) (q (w 0x1cec3fa84e1048a 0x143f045298292 0x54c294478f8e76 0x123c39345298caa) (w 0x15a400f84888e4f 0x15ec2b884bb0eae 0x118418d847d031a 0x1c9c406846f0d16))) (q (q (w 0x204c19a838b0386 0x7bc3c780f10306 0x17943c288110a52 0x82c0f081490e12) (w 0x195427085ab040e 0x14a61c5873b0fea 0xf8c383831f0e4d 0x165c21d431f81ca)) (q (w 0x15dc3ab855d090e 0x147421c47078ae2 0x634383847b0b2e 0x11bc345831b08c2) (w 0x181c340831f101a 0x5a428ec38b0ca6 0xb6c39c88130606 0x13842d582450572))))))) (q (q (q (q (q (q (w 0xe2c39d87f50caa 0x6f4122833306b6 0xe2c39d87f50caa 0x10e406f801e8667) (w 0x138c2ae85e50372 0x15ec2bb808f0976 0x1d6c0c6847d1016 0x11bc345831b08c2)) (q (w 0xc7c408851d101a 0x204c418830302d2 0xae416d82cf0e72 0xccc1d283a70652) (w 0x16ac0de8245091e 0x1cec3fa865509c2 0x29200fc5290716 0x91415982b705aa))) (q (q (w 0x2920c6c00304fa 0x1f424f425b84b6 0x96413a431b803e 0xea41d382b3061a) (w 0x9d612282db056a 0x74436f85810ad1 0x634237868b0322 0x202c0f387250d0e)) (q (w 0x123c1d2835b099a 0x20c413a88130006 0x1fd41228655059e 0x172401b82b30e76) (w 0x1fd400f838b0636 0x63404685e4831b 0x58200fc38b003e 0xd4052818d87ba)))) (q (q (q (w 0x203c3c280790dda 0x91416a838b003e 0x1df40e942758fea 0xf7c0e181e1101a) (w 0xca418884d1014e 0x26c022837b074a 0x49c090840b1016 0x57c15b8635021a)) (q (w 0x182400c801b02c2 0x123c13a8811093e 0xb3c16e801f101e 0x1cec1c586550e72) (w 0x1fd412282db1026 0x1f4c00d8608803f 0x1fd41c5801f056a 0xec01e8790803f))) (q (q (w 0x103c14a84168077 0x19ec02785b4807b 0xc6e163843a84eb 0xd3a18fc36d0731) (w 0xcce2478361080e 0x13d21eec1770b6d 0x101e3528009000a 0x13860b9816d0009)) (q (w 0x2400280c102b5 0x2400280bf01b6 0x24002872a8a3b 0x2fc0ad45298c8a) (w 0x36c28e45778182 0x19560fd863e8a3b 0x15da36fc1ff10cd 0x1e3403c877101b6))))) (q (q (q (q (w 0x14ca2bbc1c9038e 0x824383c1f103fe 0x15de0e481c70aee 0x50c0ae47098dbe) (w 0x14a4393c2090e4b 0x71c2bb870903f6 0x1c040ef45778392 0xcca384c0930182)) (q (w 0x1e4384477184d2 0x7240e3816d01b6 0x15dc0fd85fb0402 0x24c03c876e8403) (w 0x7ec2fd820103fe 0xa643c542018aee 0x57a2bbc4450892 0xcca2fdc10301fa))) (q (q (w 0x56a199c269058a 0x75a0adc10301fa 0x76c0ac430b8616 0xb14166867a82b3) (w 0x190404987288e13 0x176c05585be8efb 0x135619e84d48f1b 0x16fa3c7c33d0b91)) (q (w 0x135631485db09aa 0x14a23c8c04f0c79 0xd842ee479383f6 0x1f8c0e547978c82) (w 0x127429d82428f33 0xedc26888088f3b 0x72c0d4820902f2 0x17ec0e547ab8216)))) (q (q (q (w 0x56c01a81308f6b 0x5740ed820882b7 0x1dc616187708f6f 0xe7e162836d073d) (w 0x1eee2f583330d1d 0x1dba314c1ff0c51 0x7fc31547bd83fe 0xd7c1b685e48f83)) (q (w 0x16ac027866e8f97 0x1f86230868a8fb3 0xe0226ac78d09a9 0x14da3f1c3a50fe2) (w 0xe6229bc335091e 0x1f0411e878d09d6 0x8ac35d87e30c4e 0x11bc026840b0c62))) (q (q (w 0x176c1b3848f08ba 0x16fc29b8637066a 0x157c3e044eb8c52 0x13ac17781d709aa) (w 0x13ae247858e89ab 0xbd422e81ff0c6d 0x1c541a1458f85de 0x9341c0845709aa)) (q (w 0x18c431382290456 0x18dc1da82b7009a 0xbc417b84090816 0x123c177858f05ea) (w 0x1362fa862d0c52 0xcd4026836709d5 0x7fc31485bf0bb6 0x25c047849f025e)))))) (q (q (q (q (q (w 0x77c03d801b001e 0x80406a81a5035a 0xd9c19484ea809b 0xd2404785db0fc6) (w 0x13ac19787c10abe 0xd0e04785db06ce 0x13602682010efd 0x18c034829b008d)) (q (w 0x99422b887a876b 0xc941a78251046e 0x12ec3a487230106 0xbdc17885350a56) (w 0xcbc3c684eb0732 0x17d431681bd091e 0x18a404782010b7e 0x24c3b7800f057e))) (q (q (w 0x1fac026425183fe 0xafc0ec82290ffa 0x13aa026c1ff0abe 0x13431b82f5066a) (w 0x18a40ff82010b7e 0xd9c12887c1057e 0xafc04786290bb6 0x7bc383404d83fe)) (q (w 0x76417a863684a3 0x123c10685bf0686 0x1ff20ecc0970c52 0x7642af82290702) (w 0x25c047848f041a 0x82c0c1807903fe 0x94404987bd009a 0x822026c04d040e)))) (q (q (q (w 0x7bc103415982b2 0x174c35080050402 0x7660bc817302da 0x8361358267096d) (w 0xb1c1a785610871 0x171c128c2690836 0x58409386350ba2 0x58c0bb81d90b3a)) (q (w 0x6c00c836702b2 0x1e404b85c90b72 0x5660268003091e 0x1d120ecc0ed02c1) (w 0x5cc0b681ef01b6 0x134049820b040e 0x24c2de42bf8402 0x5660478159057e))) (q (q (w 0x105a15fc0190de9 0x86c3a24343824e 0x49c15f80c5082e 0x1abc17781968813) (w 0xcd41b3853709d6 0x199403e82070f02 0x5840ed81dd02b2 0x17bc27e86870032)) (q (w 0x24c047804d0812 0x1de41284409812e 0x123c33886950b5a 0xcce055833284a3) (w 0x1e0c19282a70805 0x106c21c85570e92 0x1a2433782c7066a 0xb1c27242a78b56))))) (q (q (q (q (w 0xb441ef44d584d2 0x1eac385867708de 0x123c29684d50ce2 0x58c1fb815900fa) (w 0x135610381bd009a 0x139616883df08e1 0xbaa26ac41b09a9 0x1fcc1d487e30456)) (q (w 0x139430c819689d7 0x56403e87ab09d6 0x81c026817902ee 0x19ec199869489cb) (w 0xcf426a43338be2 0xccc1288159015e 0x5e40bb816302b2 0x2ac3b84251809a))) (q (q (w 0x167c2d685a90b6a 0x43415384e504a2 0x6c00c863502c2 0x24c0478159091e) (w 0x1c20483f7012e 0x6940bc817702c6 0x13840f78207035a 0x1fac10341a5809a)) (q (w 0x6b61198231074a 0xbb43dd82b30ce9 0x9462d78231045a 0x1f40e583450359) (w 0x8b406c809702b2 0xa0c05482510466 0x8c42f585af0d06 0x5dc0bc8173034a)))) (q (q (q (w 0x25c049808f02b2 0x1edc026840907ee 0x1f403d404d809a 0xe02026c04d02b2) (w 0x1de20acc2290456 0x5643fe41a58f96 0x6b61ad858282b3 0x94622e83530615)) (q (w 0x8d2153c0ed02bd 0x57a171c2e305ce 0xa2c2aa430b8032 0x10d409d80f50346) (w 0x3d621b8489090e 0x10da145c2c30735 0x1fbc170433387c6 0x148a170c22b0446))) (q (q (w 0x45420043538836 0x135619a85728813 0x8601180210dc1 0x142a011c2dd0565) (w 0xcd42e041fd83fa 0x13ae12f83b689cb 0x1dca285c3350b79 0x172a291c0d7029e)) (q (w 0xbaa296c32d066a 0x10d229ac22b045e 0xcbc2e845558aae 0xcbc34b455f8d26) (w 0x98401545618baa 0x15ce090815c8057 0x1c722c7c12902b9 0x57a2dfc2291062)))))))) (q (q (q (q (q (q (q (w 0x1aea080c1070202 0x1812083c2290506 0xb4205fc0bf0fba 0xf2c21542d1843e) (w 0x176e10d86b88857 0x6d222dc38b08b5 0x1d0414041b5871a 0x9be109826e8beb)) (q (w 0x169a30dc38f0c35 0xf042cb45a78786 0x14be1e1852e8b2f 0xe7a2adc3c10ab5) (w 0x1d0417f439f8152 0x103c01c827e85ff 0xe1c2834627881a 0xa2e1c4828a8a0f))) (q (q (w 0x16120b8c0d702e1 0xd5414145858712 0x6403d4629806e 0x18b6105815f0402) (w 0x26a318c3ad07a9 0x1e1c10246b98006 0x167c16285e28d77 0x1c1e114878a8dc3)) (q (w 0xf5a385c13102b9 0x3740af43d7847a 0xf241e584448e2b 0xeee38383ba8e93) (w 0x41e31a81070149 0x8f41f186330649 0x176c1d34633891e 0x1dbe1b387be8e0f)))) (q (q (q (w 0x103c20680390259 0x1de611d84b68ee3 0x19c23bfc09103f1 0xee23c1c5ad058e) (w 0x1aaa01ec40f007a 0xf8c353478b87c6 0x1eae00487448f1b 0x5b40b980db09c2)) (q (w 0xc13e84948f6f 0x122c297848c8f77 0x1fa613484048f7b 0x11a3f5c1790f4d) (w 0xbd4227429f853e 0x20262308406889f 0x312405c127081d 0x20361e380050012))) (q (q (w 0x203e2f983670d15 0xea409c3e308f5 0x28404f806b00da 0x1ae2ac87c28077) (w 0x15a204fc33508b5 0xbd424783670afe 0xf40a5840e8143 0xeee1dd85768ab3)) (q (w 0x1da2bfc8430ad1 0x41610583a5020a 0x12a60e183350951 0x171a0dbc191036d) (w 0x204240ac38f056a 0xea412248178e66 0x207412c8814903b 0x17142e68373046a))))) (q (q (q (q (w 0x205c408824506ea 0x204612285c50b9a 0x204440ac38f0b8d 0x173400485bc9023) (w 0x13f22e6c5cd000a 0x205e34f8009000a 0x19da40fc0050181 0x13c302482581ca)) (q (w 0x20a643380b8904f 0x16923c8c7910b49 0x13c33e482b809e 0xd84304482f8b6e) (w 0x2400284fb0e52 0x2400287289067 0x13ec056800c906b 0x2b4055859c906f))) (q (q (w 0x29c01980449073 0x210e004800c907b 0x20d2423c33d072d 0x1427948358d1e) (w 0x124234dc69b0012 0xb7c224415782ae 0x212e0fd879e8893 0x19c23e7c1fb0f9d)) (q (w 0x63c0dd484d856e 0x21762ac815c90b7 0x1a9a3a7c2f50e9d 0x106c204485f81ca) (w 0x218e0bb820890c3 0x21960fd804d0c79 0x1162433c17d0411 0x12941a744598e72)))) (q (q (q (w 0x21a61b484ec894b 0x1402095c2c90255 0xaf2435c36b06d2 0xdac43442bd8676) (w 0x1184234879c86d7 0x30e061815c90d3 0x21b60e081bf0939 0x21be21b84750911)) (q (w 0x1092438c54f0801 0xba42234425898e 0x6be0d78490898f 0xea2439c16302b9) (w 0xdec171487585ba 0x20c443cc3a9074a 0x7431a45318a62 0x760b086250006))) (q (q (w 0xd3a439c10d10e5 0x20f21fec48d07fa 0x20c43dc487b8356 0x2206167883090fb) (w 0x29a441c3610699 0xcfc17148858622 0x1f3a443c3a5074e 0x17ec10548898322)) (q (w 0x1ddc14e82349117 0x6142244777888e 0x214e42981b88893 0x44c07180df034d) (w 0x1c1c159488d821e 0x122a447c8750e0f 0x1c8c1d948918342 0xebc23184508767)))))) (q (q (q (q (q (w 0xe9a231c539018e 0xca41d4489385d2 0x1dda44bc2b9112b 0xd420b430d861a) (w 0x22661d684548eef 0x1923d8c2690f61 0x11842f94087810e 0x227619683989137)) (q (w 0x1c8244fc16f02b9 0x1b8416b48a1847a 0x16d216bc89d06da 0x1b8638485a90586) (w 0xe741af82c50cdd 0xd7c2c947098732 0x36c004881e8b27 0x227616186da903f))) (q (q (w 0x11e22d5c35f0b55 0x17f21e0c3c50782 0x17f6243848b051a 0x1b643b18287069d) (w 0x210a1aec35d107e 0x165c21d4843800a 0xf5e07283d69147 0x19ea452c23d07b1)) (q (w 0x13ea453c6790836 0x13e2454c009000a 0x13f2455c009000a 0x53c2bb48ad811a) (w 0xd7c34348af888a 0xc8c3bc83249163 0x22ce0a0881e8ef3 0x16c245ac0e50c61)))) (q (q (q (w 0xf8c1eb48b7809e 0x34406a81869173 0x19ec0b485a89177 0x1340ff8828917b) (w 0x1dc61e58770917f 0x1822460c1f110cd 0x22aa461c009000a 0x8f435448ab8d42)) (q (w 0x231e19e85c6918b 0x1672461c6831185 0xe6c46382c5067a 0x16bc42148c78732) (w 0x16e4057859e9087 0x2ac45448399072 0xdb42f148c98b9a 0x23361b685f09197))) (q (q (w 0x22aa467c35f118d 0x178a455c17d030a 0x1722468c5c70156 0x16ac05788d386be) (w 0x174c05585f091ab 0x17aa468c8d10b0a 0x173646485cd0156 0x1c2220ac27f0829)) (q (w 0x231c46785ab0f1e 0x9b60fb826c8b57 0x1c2633e82c50b6d 0x15523c7c3e309d1) (w 0x1b9c2c286d10902 0x80a2aac2c307c6 0x228c21c420384da 0x228e13c860c84db))))) (q (q (q (q (w 0x2112463c1811151 0x17ac45448c98836 0x233e01980629153 0x82c0f781f1118d) (w 0x231e42485eb040e 0x235e2d8804f0ced 0x167e2cf82cd0be1 0x4b246cc32f0b81)) (q (w 0x2344411412d806a 0x125601b849491a3 0x18c03382610059 0xf8c0fd84e8805b) (w 0x236e279872b09f2 0x18a23b3c1f70ecd 0x54414f42938526 0xa7e0c088aa82a3))) (q (q (w 0x74a0e8c1fb03a1 0x7ec0e741d383f6 0x18a60fd8856839f 0x220a170c22d05c1) (w 0x88c2df4857870a 0x4160e481048b7f 0x1dca15ec3890579 0xf0c2a943898e92)) (q (w 0x1dce05e88688aa7 0x1092252c1fb0949 0x2ec44643c38786 0x7560fd81d4884b) (w 0x6ba0d3c0bb034d 0x33c0ad41af83f6 0x1166115845882b7 0x1de216bc38705ad)))) (q (q (q (w 0x2a401d43878716 0xe2e24788be8077 0x6da2dfc22d0b7d 0xe3438141b783f6) (w 0x1c0e1e28772871b 0x164a186c7490619 0x2ac2de4385870a 0x2bc2e0459389f6)) (q (w 0x50409745bd8b4a 0x1de620d86928ee7 0xfe63b1879507f1 0x21a61d484bf0689) (w 0x134a441c7f305d6 0xd9c2ee406b80d6 0x22141d244d38c7e 0xc74308437b86f6))) (q (q (w 0x22160fa8834863b 0xb8c446c8310751 0x22ae443837306ea 0x22fe1d2833f0a79) (w 0x59c38283bf0f39 0xf20b3c41b10c2 0xcb43204861829e 0x237e19a85ce91bb)) (q (w 0x20a40f781f10a65 0xeee1dd83888a67 0x123424483671135 0x22a3f0c4890fc2) (w 0x1d4a015c3a90056 0x1acc34a475383ee 0x1aa40b485b09053 0x15ce0b685729137))))))) (q (q (q (q (q (q (w 0x73a07ac5a701e9 0x20d20e7c1e1021a 0x5cc1054835865a 0xf6060803c91c3) (w 0x238e0ae81450059 0x1d1242ec12710b9 0x42403448e58fba 0x42604784fa80d3)) (q (w 0x5c244cc2f51131 0x9243d244298852 0x23a6027867491cf 0x1dc61e380d70ee1) (w 0x22282c0950a09 0xab23a8c7b70ea2 0x110a475c2190436 0x1cf2476c3c90796))) (q (q (w 0x15d414048ef812a 0x70c03b88108503 0x8d413083a1037a 0xdd6122837306ea) (w 0x20c423e81c31021 0x322bac2450652 0x1f1c1d34827904e 0x1fd412287f70ffe)) (q (w 0x23ce04885e291e3 0xea247ac3350b8d 0x32c01e47078e0e 0x91439d8706807b) (w 0xd54159470791e2 0x1c1c4788245074e 0x1c1c3ed82448e0f 0x31401e473b8fea)))) (q (q (q (w 0x1f6e1c785e2807b 0x15d2478c38f0cf9 0x15d611682290446 0x123441282e50b19) (w 0x110c0bc8419100a 0xd6c40e848f061a 0x3843ab87bc85cb 0xf8c37f84a90ae2)) (q (w 0x18f40f382e5100e 0xe3c32786030cee 0x88c247846f012e 0xd6c1318329049a) (w 0x207438988110386 0x1c1c3fe83770fb6 0x18f2131c73b048a 0x122c0f38097071e))) (q (q (w 0x11842ba85710eae 0xddc3ed826311e2 0x91440e87fd06b6 0xaba131c73b0e0e) (w 0x1ff4131873b06aa 0x1c1c12283a904b2 0x20c036802084c7 0xe94122402180fe)) (q (w 0xb9604984f880db 0x1912092c1250c49 0x1e1c3664575812e 0x19da2c6c20b0412) (w 0x20441c783350d92 0xdcc3f7880706ea 0x1ffc12282b91002 0x11bc00f82630fee))))) (q (q (q (q (w 0x94404b83f286eb 0x14241ba80770602 0x1f1c13083a108de 0x7c1b987ff0fee) (w 0x201203bc263048a 0x58c0b487e50186 0x23c423883df00d6 0x201c401807705a2)) (q (w 0x1fbc171825f04ae 0x1ffc40087f70f8e 0xdcc131835b0572 0x8d2035c01f048a) (w 0x15d203bc6a10cd2 0x1b32061c41b0ac6 0x58c1058209012e 0x30c2c4855d0f86))) (q (q (w 0x1ccc06b869f0bd6 0xb6c16a80770fba 0xa5c1b9837700d6 0x98c15c824506b6) (w 0x1d6c31e406b803e 0xc2403c83448187 0x2543fc806d0ffa 0x7c13182450502)) (q (w 0x3fa12bc7ff00d6 0xd14184830f00de 0x95c16a806d08de 0x7c3a08263048a) (w 0xb3c43e40ff80d6 0x97e122874104c6 0x97c00f80790a09 0x95c035801f01fe)))) (q (q (q (w 0x1ec00c83de81ff 0x244155858d09a2 0x11c41a2830906b2 0xb6c035801f00da) (w 0x98c122825705aa 0x23ba07fc0ff05a2 0x7c0368079067e 0x95c16a82cf00d6)) (q (w 0x1d0407f824504c6 0x7c04b806b003e 0x3fe3bf820880d7 0x19dc1f186cb0dfd) (w 0xe3c0e18335100e 0x1ffc23787f70fde 0x95e13182b9048a 0x23c41c781c30185))) (q (q (w 0x16340b182570187 0x9143fa837306ee 0x43c0d342579022 0x16c08f83e70226) (w 0x201405488250952 0x123c17481791006 0x193c3398263048a 0x201202dc38f0cee)) (q (w 0x201c175876d02ee 0x117400783ab00b6 0x25417e806f0ff2 0xd1418781630cee) (w 0x163423787f30ffa 0x98c15c824500da 0x18f404887db03ce 0x205412b87f5071e)))))) (q (q (q (q (q (w 0x1fd202dc8150186 0x6ca02dc05b012e 0x87c1e3843f05fa 0xb3c035801f0b36) (w 0x91402d82d505b6 0x239c01e406d84c6 0x166c10f8075012a 0xb3c035806d003e)) (q (w 0x98c122805b05b6 0x1b604a87f480b7 0x1812061c07900b5 0x1b61c780c300da) (w 0x254061c0790079 0x7c2cd821f023f 0x16c03682cf05b6 0x7e0358263048a))) (q (q (w 0x70c2e8405b8da2 0x1b62be87be80d7 0xe340d9c01f0a81 0x7c0f384a4848b) (w 0x7c0fd861e84af 0x1b603687c284bf 0xdfa130c71d06f9 0x1a4a115c2290456)) (q (w 0x98e00f86710c3e 0xa0614b829d0f99 0x6e214bc2e70751 0x4b2155c1c101c2) (w 0x7c36c42e78286 0xc063bc869485fb 0x1a22184c41b0f61 0x2382187c66f0586)))) (q (q (q (w 0x3942d843758392 0xf9e00287aa871f 0x10021dbc101076d 0x1aa21f9c679114e) (w 0x7c39a443f81ca 0x12963f387ec891f 0xc82268c01f0a31 0x7c1ce4321803e)) (q (w 0xe6600f8398873b 0xd321a7c01f069d 0x7c1a5434d803e 0xe6e00f839a8697) (w 0xc921cbc01f072d 0x7c1934325803e 0xc8e00f8322864f 0xaa21a8c01f06a1))) (q (q (w 0x7c41142a9803e 0x146600f88208a0b 0x1cfa2a0c01f0df9 0x7c36b457d803e) (w 0x124600f84908b13 0x1bea2cdc01f107d 0x7c3cf461f803e 0x135600f84d48d93)) (q (w 0x2e20eac01f03a9 0x7c36d40b9803e 0x7f600f81fc8d97 0x150a1a9c01f06a5) (w 0x7c3734543803e 0x1b4600f88448d9b 0x1f3a2bfc01f0afd 0x7c42346d7803e))))) (q (q (q (q (w 0x1b6e00f884a8db3 0x15b21fec01f07f9 0x7c0ab456d803e 0xd7600f835c82af) (w 0x22220d7c01f035d 0x7c3c746e7803e 0x1bf600f88c88df7 0x236a2aac01f0aa9)) (q (w 0x7c18f4707803e 0x16ae00f85aa863f 0x13a2299c01f0a65 0x7c42044e9803e) (w 0x1cce00f88d08e3b 0x22721fcc01f07f1 0x20bc31b401f803e 0x1cee42c83248e6b))) (q (q (w 0x2e212bc36704ad 0x10ac225473f82be 0x191a215c0cf0206 0x2e23adc5ed03ce) (w 0xb6c3b6c5af11d2 0x1d24476818502f2 0x17cc048868a8ef3 0xea23bfc36d06be)) (q (w 0x1c641cb478f861a 0x13d23cfc32d0c3e 0xecc29547ab80f2 0xae415b86d904ca) (w 0x70c37d86ab0f12 0x154435885850cfa 0x1584048868b0baa 0x23c32681fb0722)))) (q (w 0x28c3d984068767 0xecc2b0c1f703ea 0x13d400a801b0efe 0x1eac2ea80af0b6e) (w 0x213c1bc43b3811a 0xae43cf46ab830a 0x6d980ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(11,109962371203209),(14,8634112174271025766570),(15,4169401058206027333664),(16,25577393810344079191474197003519500691723604140049),(17,123708951314577),(21,557138306461838821665126088838),(22,6494010602255776055430),(29,386577386038278515699307387713842307014662),(30,1080993116205432966),(38,1531967),(45,3383358),(52,936850439131177105),(53,128653061865529),(54,14021182882811719942224),(55,1523891),(58,16242229475),(59,1080980472493310064),(64,46528578015425499835378630977015398408),(67,977395478617530508),(79,188024206614553),(80,517963989155020829),(82,126457260597382),(90,9262120995),(92,11677450286),(95,91818483040334),(96,106664104640646),(97,1080993116205555850),(98,15234842758),(99,14905419600110310195234),(100,106663970422918),(101,106664238858374),(102,106664775729286),(109,107214464712872),(116,10847144907794660253702),(119,126455112851590),(122,284383374390356128959444418741978210379772631227629602),(125,15436472490),(127,986390585056559276),(128,15637799081),(130,123709555024025),(131,8634112174271025463430),(132,102813599318044),(140,12027736546106405347334),(141,2150183021712667094620374800023562),(143,1080993117883613337),(145,8855495625551522644155),(146,1035930730377601158),(149,1657386792259428429),(150,102266259734699),(151,1053937981860438154),(152,1053944578930204810),(153,1053944579064422538),(159,128452353101016640017219596),(166,936852638154465425),(168,130302598029450),(171,279249568330498086),(172,123709689503900),(173,1053944579802652841),(179,517290349550147131601447205337291311906850),(184,1085497268004839597),(186,96218610188433),(189,132502896558225),(198,127006949105834),(201,11289920815357093109778),(203,9003105611336667119794),(204,1089974476467503274),(210,123159933321309),(211,247607957310045204831870730246),(214,15100256345),(215,4027015210),(217,2842686),(218,12322906983029065515087),(219,170432020308024),(226,10330573020586693566481),(231,1414234198319259698),(232,172627352576050),(233,172627352576042),(234,3959832618),(235,14631469267),(236,127005338452103),(254,414381198463688751),(256,12416393279),(257,8412544056711290527883),(262,247615513981987629636415406086),(272,14794739153262386675778),(277,123160135155913),(289,194621209362531),(290,481935743771074622),(291,132505044328583),(293,1657386792259280973),(296,1099011914909589682),(298,127243279833567804797796360),(299,409868251980709917),(301,128108541304966),(303,481935743771074619),(304,72846193360510446021918877),(305,70730425516595134570651710),(310,911158024167857324240708960290),(311,262473514573395310948597170186),(314,1080977169931173935),(315,12322934004627232383050),(319,981897982156300426),(320,8892366596801457397960),(321,1053962173263995018),(325,12987016787981905813536),(329,15705284811),(331,123709555286161),(335,98967925956720),(339,127005405601927),(340,1504246261309063238),(341,170431215026217),(344,114363102478407),(350,1585320400450560032),(351,129205167054983),(360,16242262243),(361,70730204169238078947467402),(363,12987435655186334097440),(364,8412670175645416308881),(368,1085496168560730313),(369,8412728724089973784721),(370,131953945788528),(371,103916332499115),(381,12470512453668838203410),(382,436899746759032864),(383,73148646153823889913397452),(384,1080992568462647392),(388,109411956121219791879364655),(389,11812593799),(390,8892326058356624605360),(391,8855419053355559501905),(393,1062978718233125003),(395,238048428572710),(396,2007252),(397,13577312602188029493265),(398,73148424792895005734371537),(399,1585320401054203933),(400,188022394601542),(401,22951952466),(402,22951952454),(403,22951903302),(409,1657386792527913008),(417,1058470170803527855),(419,123709823770769),(421,1558296054712647754),(422,190221686366290),(423,190221686366282),(424,190221619183690),(425,508965588744929342),(430,436899196801892384),(437,14942313113000029519938),(439,1026944423991722129),(442,11745435801),(444,16174743697),(445,1013427026764472460),(446,8412728729037172129949),(450,522470889196339260),(451,6936839130323467267472284597698566),(452,1085497268004847784),(453,1425471),(454,1558304301117038671),(455,1035907082286850064),(459,1585320401323098192),(460,1585320401323098144),(461,1585320401323032608),(462,1585320401054597152),(463,4280081517697126572049),(465,12617973809),(471,194620672491619),(472,194621209395299),(473,1089957429137645601),(474,6494028618853308776584),(475,131957033337007),(476,131957301805228),(477,8892384612296458338472),(480,25233760344),(481,277331515939561726010775109666),(486,16443482301),(491,1612345848116142127),(494,1089968428347703312),(499,8412589094907057373352),(503,113652309221987349571502152),(504,8929305124793776562383),(505,109416642166234889975349290),(506,1053944579265749130),(508,126034796857422979273547858),(510,114860718492224522377723947),(515,1089970077414260850),(516,13355929156955920621615),(522,584378731273512068515273982090),(530,30225580726323877744304167),(531,226507180802136),(532,1085496718249025709),(533,72846414752964527391187113),(534,9262121027),(543,1080990361922691111),(548,132506722099345),(551,1666395641519816795),(553,1878064824006098994),(555,2028466290842674116885172300431366),(556,8412728721340657844359),(557,188024206614616),(561,67133518563449852033142546417290903586),(566,436899197540089888),(575,11745411217),(583,3440702),(584,3539006),(585,14351864145614343323654),(586,126457729867910),(587,14315123789751604543522),(588,14942159955973048975366),(589,15089733908562725388294),(590,15089887040847405711394),(591,1245323),(592,517964540588556344),(593,3449203),(594,1080967276340117648),(595,3547451),(596,57178765705241),(598,3252489),(601,3219733),(602,3252501),(603,247615513981974117185715519494),(604,3514649),(605,3547417),(607,15101239504),(609,3318049),(610,14499591230488700059682),(611,1085497267669303441),(612,14499591248083033849922),(613,3187043),(614,12550455386),(616,50583642456126),(617,981886983817895994),(618,7785299993),(619,3481903),(620,3547439),(622,1053944579131490442),(623,170428463366169),(624,1026919682966675591),(625,3547447),(626,102264782659642),(627,3416379),(628,57180510732344),(629,131957033410728),(630,14942313105852063088706),(631,132505110978665),(632,3350845),(633,126453099315302),(634,133050169081970),(635,1612350795918622790),(636,131950657454192),(637,85771169087516),(638,128652122570858),(639,1414189110826229789),(640,15052993570294320398402),(642,436899747295903776),(643,188022998581273),(644,15705358563),(645,83572145832025),(646,2028448958170856148560897942634506),(647,15101239507),(648,3514703),(650,11611119761),(652,63227824685112),(653,1824012830639751234),(654,8412526042313250930856),(655,222109000089699),(656,1657386792460812368),(657,8892366575357960495272),(659,3514715),(660,837768498281513018),(662,15033630809),(663,35365249678820507950317602),(664,8412728714190879137937),(665,103915527143470),(666,1080981022584717456),(667,63228026019865),(670,8892357587952868163778),(671,1026942225639678146),(672,4161208370),(673,522480785270915134),(675,1090000317541212365),(677,8892384587557446713513),(678,3416427),(679,3481963),(680,16174776465),(681,277331515939597768003812868140),(682,4169428084752198000702),(684,1080993118353236138),(685,259998541189180248672323338274),(686,3481969),(687,1053965468308422745),(688,8929075398326390685810),(689,1711427238203187229),(690,1035947767102824487),(691,1085469777127088284),(692,208914927550524),(694,508965587134169136),(697,15772016813),(698,15369723962),(699,1085496168627437740),(700,1441853),(702,4161159193),(703,63228093120572),(705,15101296729),(706,4169401060405654708286),(707,208922041221180),(708,63777580499000),(709,11812593707),(710,102266393821336),(711,129204428857483),(712,13873608931871713525801),(713,5756068774016036118561),(714,129207784521837),(715,34156176267245487659581474),(716,13097638680886774136866),(717,3407934),(719,8855139796093801996316),(720,12616933425),(721,203417369460818),(723,279807395206457740615961870370),(725,106393515834328600525152288),(734,6862873421734660751393),(735,132506252288153),(742,54408008319310178454085665),(748,129207314809039),(749,1026942225639629000),(762,8634067138824709456076),(763,1855545175863656528),(765,12416573609),(766,63140682836628136580608174587552268354),(767,1058466323519676623),(768,16174768301),(770,113258959781966),(772,119856029548634),(774,8670987639222433071242),(776,1089992070801293514),(778,132502896591014),(780,14631510227),(781,188022394576903),(783,3506238),(786,126455582638214),(787,8707921672962785788108),(788,172627285393437),(790,11812593727),(791,16174669990),(792,13208386729564038815782),(793,4169428079803791564856),(794,1053962173465280650),(810,119859250413631),(845,1035926881885814886),(853,132501419991180),(857,8264925050529462878257),(858,1094478076094881962),(859,196819561537571),(860,119859250954375),(861,103365905588376),(862,3383655),(863,15101190349),(864,1035951067181686880),(865,129206509478033),(866,3449209),(867,129206576603275),(868,3473470),(869,436897547735777312),(870,522479686094880830),(871,8670987648019868237962),(872,63778922922046),(873,13893189767),(874,499769),(875,4027015218),(876,6493907012864055148606),(877,3473467),(878,1540153),(879,12483674175),(880,1080977169931051089),(881,3481959),(882,11812544665),(883,7718010939),(884,11342651537),(885,1085496168627699915),(886,13893157003),(887,113813212455110),(888,12617949337),(889,12147990681),(890,129205167055014),(891,11142297325370270408746),(892,13893156945),(893,508963388647784504),(894,522479686363349054),(895,1693415589211209784),(896,106664641511558),(897,526977238139502632),(898,208914457518133),(899,72544035516897062862651448),(900,8929151952371149709393),(901,8633913992795529773194),(902,132502896615594),(903,12349513885),(904,1630360),(905,123709018415257),(906,11812593703),(907,132506252411087),(908,3514721),(909,3481935),(910,436897546527571997),(911,3449143),(912,1612345298024710191),(913,3383643),(914,103915661418669),(915,11812593837),(916,123154564431968),(917,102263843504186),(918,102265118572602),(919,851282596235452572),(920,102266930888860),(921,594273484292761436827306098750),(922,1089984371199443058),(923,1941677),(924,8412728724089973891266),(925,28790423622),(926,7822338331541016494214),(927,96768163823662),(928,14765744323),(929,16174669994),(930,106664373076102),(931,3449175),(932,16175112368),(933,3088727),(934,4169446099148761063453),(935,1666395641519759419),(936,1026919682832400523),(937,11745468573),(938,2892119),(939,3416445),(940,129204025663563),(941,1035930179346415677),(942,1035951066040360999),(943,132503769120943),(944,172627285418026),(945,3416411),(946,2842967),(947,16174653597),(948,1035947768780996691),(949,1612350795918393382),(950,1031437576043626558),(951,14020034461607131578397),(952,129207985717422),(953,1053939631262097546),(954,8412728726288862822557),(955,129207784521867),(956,132506520920126),(957,16108069073),(958,123154295685178),(960,134702792384664),(961,8265069165717538734161),(962,119857036214362),(963,12416557208),(964,127007553347719),(965,1089997561312190569),(966,1053968764226060393),(967,8892344074954157342896),(968,927843787483856943),(969,837768498281513023),(970,3416435),(971,8264979100320718872634),(972,101716638105752),(973,13960339591),(974,282281160255261575416230772770),(975,53332488618046),(976,203417369329723),(977,15772434571),(978,129207314800838),(979,129205167063215),(980,1666395090623021115),(981,133051175747698),(982,128655344132262),(983,106661890015278),(984,109411771653779054783848495),(986,101716906598552),(987,125356406612143),(988,8412728727938734350530),(989,129208052998283),(990,940868585405818327221158608930),(991,1711429987989159996),(992,123156980039743),(993,1657386792460615728),(994,3449191),(995,8412728729038447247554),(996,11812593803),(997,119857237205085),(998,8892393619499203035336),(1000,206715971108889),(1001,13960339595),(1002,129204361674891),(1003,1914089222441615402),(1004,981897978128842799),(1006,1695939),(1007,1085491219147604166),(1008,14020615486986320183356),(1009,1013429777423040668),(1010,1482928),(1012,13355924648408021327914),(1013,132506923262127),(1014,12617941144),(1015,8892357587952331268290),(1016,15101264077),(1017,15101173912),(1021,1507501),(1022,15101296841),(1028,1089970077414260853),(1029,1062978719843836079),(1030,124806650757288),(1031,1089990967061004381),(1033,1693417239149862968),(1035,1053941280395296874),(1036,1058466322915647686),(1037,11745443985),(1039,1026919682631098536),(1042,1035941169227751463),(1043,927820697337643055),(1044,8855446057364291846193),(1045,837748700830187567),(1046,1630365194696540234),(1047,1089984369185931311),(1048,8412728726838417309849),(1049,564568365803622983227350941789),(1050,1008905284121591897),(1051,5756032745219017154593),(1052,702645114417979425),(1053,12349415569),(1054,66498447197157976588845200),(1057,810742502202146832),(1060,12550865053),(1062,1008917380493738062),(1064,12617908281),(1065,170436113973286),(1066,466993),(1067,1558298803491717149),(1068,3514711),(1069,1396149973305049107),(1070,1080993118353318063),(1071,1053968763755814951),(1072,8855504637700055998634),(1073,12617900177),(1074,13825065023),(1075,12617883793),(1076,123709018407064),(1077,15052993577442286829634),(1078,1842027227001487394),(1079,114861530175994157374840880),(1080,1914089222441812010),(1081,11744452651),(1082,123709555335313),(1083,13892640849),(1084,8412728726287990104209),(1085,544755279439176704206725947536),(1087,16174940329),(1088,68917073730263064254103705),(1089,8855450578559863816336),(1090,8264992619920727711840),(1091,8412728728487013326993),(1093,11812593833),(1094,8412728721890614984857),(1095,8412728721890816360593),(1096,1711418439962632243),(1097,132506252443793),(1098,15101198425),(1099,15100223569),(1100,13651108587333000847410),(1101,8855473062466562695215),(1103,96218878656657),(1104,1612345298024783919),(1105,71032730817082911062605962),(1106,1612345298024783910),(1107,1080992567254687822),(1108,810742502202245148),(1109,8412728727937257513105),(1110,128653397639274),(1111,1085496168627544240),(1112,1053962166686457949),(1113,1026919682966642856),(1114,13208386729564038815791),(1115,1035907085978165295),(1116,1612350795918467119),(1117,1080963428250927248),(1118,8855364976073895190575),(1119,8892357587952868016281),(1120,12550774929),(1121,981883686357368922),(1122,1080990361922953287),(1123,102816686415900),(1125,927827291655610446),(1126,1080949679992873053),(1127,96766755168392),(1129,981868288160800792),(1130,8043465042452072341537),(1131,1035941173657387055),(1132,837753100084912186),(1134,123157785288762),(1135,126454038577241),(1137,53199193202684586743701638),(1138,113811198656646),(1141,13960339651),(1142,16175112400),(1143,8080628779569395548294),(1145,120410348306460),(1146,113259898937422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c38c82b9072d 0x19f43a686af0c3e 0x122c23b81fb0b0a 0x1b5c0d784250372) (w 0x138c33586a303c2 0x7ec02d85810922 0x60431b84070de2 0x1ac436c817702fa)) (q (w 0xd8432681fb0d56 0x25434580930066 0x2b42ea85b70f56 0xece1d985f30156) (w 0x11de0e481c7080d 0x1454387883b080d 0x9c17880808db3 0x63c1f583e90646))) (q (q (w 0x150427484b910b2 0xcd4358819b0c3e 0x7ec2b085510fda 0x13d4326800f002a) (w 0x6f4048808f0d16 0x130425684b50db2 0x17541d980b1011a 0xd3a040c057013a)) (q (w 0x1344293809d841a 0x193400781fb0c3e 0x23433e808f09ea 0x1a2c30e86a3056a) (w 0x19b41be824d06ee 0x1a5c1d3835b0d4a 0xe9c1be82590766 0xecc34b866d0d4a)))) (q (q (q (w 0xc2c0fa87b68163 0x1ce4188807b107a 0x220c3a9853f059e 0x2041d9869704ba) (w 0x1a9433680b1085e 0x6842ab826c859f 0x70c2be805b0b12 0x187433583450606)) (q (w 0x97415c83290baa 0xb3c31b81690162 0x1932058c0810b6e 0x2c605881fb011e) (w 0x6bc27184250371 0x1cfc0fd857d0922 0x60c10581bd01fa 0x7840fa81fb080e))) (q (q (w 0xc44047883d0c9a 0x19b4352853d0fe6 0x1ac43b3866b0d46 0x2041d986970162) (w 0x60c18641a18baa 0x91c37684f4859f 0x1f940bc8637105e 0xdf412c82cf080e)) (q (w 0x1ac43b381a10742 0x1a5c33686a50162 0x1f42058c0810766 0x10e418d83eb0a5e) (w 0xdf4126861d0cd6 0x1ef20d0c66d0d4a 0x58c0b5820903c2 0x15bc2c081c30342))))) (q (q (q (q (w 0x1874335805b0aae 0xdf4126835b0b6e 0xecc34b866d0d4a 0x134326416b8cfa) (w 0x1ac40b581a183f6 0xdf413082b905aa 0x20405883a50752 0xecc34b866d0d4a)) (q (w 0x8fc04e40818baa 0xcd419283230472 0x2164345861d0d46 0xdcc0d0861f0a4e) (w 0xb8c33e83a506b6 0x17cc05485b70cda 0xecc34b85d50102 0x25c3f0409d8d4a))) (q (q (w 0x58c104858d03c2 0xfa423485a70872 0x16242ab858107d6 0x1874335805b09d2) (w 0x17540e181a10102 0xb8c181809d0652 0x1a5c33686a50572 0x17cc05485b70766)) (q (w 0x10e204ec5d50102 0x31c0b184ed0576 0x12340f081eb0412 0xfa423484670b4e) (w 0x16242ab858107d6 0x6840e1805b09d2 0xd6c30e866b0d46 0x2741d483a70652)))) (q (q (q (w 0x17542f983b30d2e 0x1a941b7867d0102 0x16dc1d986970cda 0x175404085f30152) (w 0x2c60a68406813b 0x15443f283a9059e 0x1ac40c282e91126 0x17cc05485b7013a)) (q (w 0x1a5c33685d50102 0xacc41740818766 0x111c0c281790c6e 0xe9c41885db053a) (w 0x16fc33686a50752 0x27604083b30d2e 0x1cd2015c0790055 0x5fc10481430e1a))) (q (q (w 0xc54082802b08ee 0x1fbc16d833f074a 0x19b4352809d05d2 0xae04083b30d2e) (w 0x37c0d380930c99 0x1abc3ea863701c6 0x16040dc80dd00da 0x124402d84e30aae)) (q (w 0xea41ad82b90a82 0x1eac044802f074a 0x19ac35181bd0402 0x1ac404083b30d2e) (w 0x2263fd81350056 0x2cc0e084c3018d 0x43c21280570372 0x19ac3518637030e)))))) (q (q (q (q (q (w 0x160204ec18b0c3a 0x4e424680b380b6 0x3740dc81c10236 0x62c04e815302c2) (w 0x138c25381d303a2 0x1f41d9861d0d46 0x1eac015802f0342 0xd9c24883f70102)) (q (w 0x17cc398868b01a2 0x19340468035012a 0x6840f0820b0126 0x1eac0448477040e) (w 0x161c1d3409d8102 0x106c02d82b90b02 0x58c04e86af0ada 0x11dc10381e10416))) (q (q (w 0x6841d986970112 0xae01586b10102 0x752040c341052d 0x96440c4089822a) (w 0x4ec24e409d84ba 0x11843a587d081a3 0x11843e8409f813e 0x46e17a84d0820b)) (q (w 0xd420a6c04f0171 0x45c25b416b85ea 0x7460c8864a830f 0x4e609e813903a5) (w 0xd32123c00b0019 0xbd4193425d85ea 0xa7602d855684c3 0x8ee1d8823b07a5)))) (q (q (q (w 0xc9a090c121113d 0x2cc24442bb90b2 0xb3e229859a8167 0x22fa16ac7d70d91) (w 0xe62171c5bf06fa 0x153c364430d86be 0x2ce20d80b28623 0xd3a18ac2c30739)) (q (w 0x724102433f86c2 0xd16288861e840b 0x15ba1b7c1c30b11 0x9a416a437380b6) (w 0xece07281568743 0x6d2229c35f05f9 0x40c45941b5868a 0xf7a1a2c209040e))) (q (q (w 0x116a23bc46f05a2 0x12b6197839d0eaa 0xf7c220810109d5 0x6360c686248883) (w 0x187a25ac1e7035d 0x123a260c23d0e76 0x118436844c38e8e 0xad412c85da8a7b)) (q (w 0xc4420242598566 0x101612c83a68623 0x158634a83010665 0xccc20188730f81) (w 0x1d8c2ae854f0b36 0x23c0d2834f0a4a 0xa543e686950602 0xdc14182290522))))) (q (q (q (q (w 0x11bc34882650d1e 0xb52148c6930cfe 0xc5c24842958602 0xa4604b829085ab) (w 0x5040a383890529 0x7ec23780cf021a 0x158434842958d26 0x4541d9431788de)) (q (w 0x52c18b81710c56 0x1a4402d855702c6 0x52e0fd869308de 0x57431580e50371) (w 0x7ec24884e30296 0x190436e8265052a 0x6ba0a5c46f0d22 0x5743158171822a))) (q (q (w 0xa540a581e10292 0xa4434982650c82 0x7c437386408297 0xa460a5869703c2) (w 0x6442a043178412 0x19040fd83b38dba 0xc5c0a086970332 0x52e06a814b0522)) (q (w 0x1e54148c46108a1 0x6260ef81890b36 0x1534204817f0601 0x5040c486410b36) (w 0x21320c4c6930292 0x1b8c1ec88a1046e 0x11bc34886c901ca 0x6260a581890d2e)))) (q (q (q (w 0x11340cc83b30c81 0x5fc34a431781aa 0x1a4437b83fb0666 0x135c18b869708de) (w 0x5240b186c90aba 0x18ac3e081890282 0x8240a0c16d0d26 0x6260f086e68293)) (q (w 0x7c40cc41498292 0x524320844d01aa 0x5240a182088293 0x19c35941498282) (w 0x3941a981570572 0x31a18bc62b0f82 0x138c28d87610556 0xd4c14386fb09ce))) (q (q (w 0xa5436e859b0922 0xc5c08e864103f6 0x4d40868143028a 0x504346860b0cae) (w 0x11bc36086930d22 0x19c208ec1490d2e 0xae41eb876b0562 0x39436483530dc6)) (q (w 0x4740ae862b0f82 0x1a4c34881410296 0x52434b846f0d82 0x138c36e81b8823b) (w 0x18ac3e080e50922 0xe240a7814702ba 0x11bc348811d0d2a 0x50406781490d2e))))))) (q (q (q (q (q (q (w 0x5060c881d4823b 0x19042e084ad0c99 0xffc33141458c7e 0x1c5a0a4c213042e) (w 0x9e43bb414b880a 0x98611e826083ab 0xa1e37087830d29 0x63214ac1770415)) (q (w 0x1f7400d8745006a 0xcbc192418d856e 0xc5e00c872a8563 0xc5a1c4c1fb04fa) (w 0x21ea1d9c1fb006e 0x9cc04d870f03ea 0x58401c83f504f2 0x19143db816d0766))) (q (q (w 0x191a139c1fb02ee 0x10ec1f083df07c6 0x157400d879b0572 0xd3c0b085250816) (w 0xa4c31f872b0712 0x9cc1ad8355006e 0x9940b181790c96 0x7ec18b427383f6)) (q (w 0x9cc0ae803902be 0xe6432818d009a 0x7fc01c804d0c41 0xc24a403983f6) (w 0x9ce0bb87c8831b 0x52a149c6ef056d 0x82a18bc2db11da 0xb6c476435582f2)))) (q (q (q (w 0xe6619683988713 0x8121d9c32d0739 0x25427e42058302 0x24c08443f580f2) (w 0xfee0ff86f68213 0xe21ffc8ed0f99 0x88c22c44058c66 0xa0611482808813)) (q (w 0xf9a215c10b0855 0x33c47140db81b6 0x86054802087cf 0xa02204c22d0811) (w 0x5bc1f342818462 0x7240e3800482df 0x65c10f845c87cf 0x11663798344832f))) (q (q (w 0x13ea24ac16d0e4d 0x1b2c32044ad863e 0xe6c19788d289af 0xee4313439b873a) (w 0x1a4c18083a08a4b 0x19ba1d0c67f0ce2 0xb74447456186be 0x231433d458782b2)) (q (w 0x1e404a80cc8bb7 0x8f41d684f68c43 0xa6421a80768c57 0x1aa203bc4190572) (w 0xa6634486ad1132 0x191a319c1c30b71 0x1b2a359c649075a 0x4541fd46d9865a))))) (q (q (q (q (w 0x17fc04e82348dc3 0x14ec43681b8813b 0x1b2437183d50762 0x1ad22ffc49109c6) (w 0x71c34d46b583de 0x10940d741038206 0x11843a746ef8dae 0x1c361af879e8def)) (q (w 0xefc340844f0d45 0x6c31a43c5878a 0xece1d98690889f 0x492189c27d0625) (w 0x8f43b541258006 0xe5c218853c8d03 0x1772393c05b0a56 0x68c24e88c703ca))) (q (q (w 0x17a42cf84310912 0x3dc0de842f0bae 0x10e40d180d08b3f 0x67423140d18912) (w 0x34420d84210b2e 0xfa4435836b0b3e 0x17a4366847901ee 0xda423085df0bae)) (q (w 0x16c2c0856f0aae 0x21b20cec48f0946 0x21ac2c880d10842 0x16040ce833b0726) (w 0x17a402d85570ade 0x34623085df0bae 0x17a42ee81e510d9 0xcb428c419d8bae)))) (q (q (q (w 0x118a068c5e701a2 0x204c1f58597033e 0xe4e210846108f6 0x68c0ce81cd03d9) (w 0x140427684f10726 0x14f42518421083e 0x175c2f4848f0afe 0x67623086fd0bbe)) (q (w 0xcdc19d805b0ade 0x109a0f6c0d10bce 0x3440f6805b0e4e 0x150a068c4610bce) (w 0x127429d83af05e6 0x14f40d184210b2e 0x177c2eb85e90afe 0x11e407b84610dfa))) (q (q (w 0xdcc23086cd08fa 0x68e2d0843a81ef 0x7841f4825308f6 0xf8c0d1881283db) (w 0x164424b84cb075e 0x175c2f483a90572 0xc141678543033e 0x78421081ed033a)) (q (w 0x15fc29e85570ade 0x1bf407b832900b6 0x179207bc0d108c2 0x165c2f783630a8e) (w 0x6762ef85d70836 0x122421c81e10745 0x11e40de81bf033a 0xca441882b90a32)))))) (q (q (q (q (q (w 0x17842f583a5074e 0x15bc2ab835b089a 0x344230805b0b02 0xcd42dc40d181ee) (w 0x34606886330a32 0xd3207bc861081d 0x138c155419d8eca 0x22041d2419f8922)) (q (w 0x1bc424f41a3874e 0x23405085dc83db 0x1f243db81ed03c2 0x7ec02686450e56) (w 0x7ec237864d0716 0x6f404f40a1809a 0x1ae403c870f0b82 0x1934050830b09c2))) (q (q (w 0xe2c026864508de 0x192a04fc1fb0692 0x5e427281bd080a 0xc2c27080790e1e) (w 0x3ec09480c10136 0x18ec322809f0c8e 0x7ec1a4838b009a 0x1c3c269834e813f)) (q (w 0xb1c3e185570e46 0x5b40bb85290b4a 0xd24105816302e6 0x27c32482690716) (w 0x192a04fc03903f6 0x7ec1c5809f06aa 0x17ec3f2851c813f 0x1932050c64502f2)))) (q (q (q (w 0x1014323853708de 0x6f43c380a10c96 0xe2c0fd85c109ca 0x13404fc09f0402) (w 0x1804085851c8143 0x3ee3a4820b0fca 0x114a085c4a90b95 0x215421b416d8142)) (q (w 0x1b242ae841b08ea 0xb2c43541ed8166 0x9b2100c5050d96 0xb6c0a5429d853a) (w 0x24c3d5414b8d4a 0x64c0f488908557 0xc424c84db0afa 0x1d5c1a6834f05ee))) (q (q (w 0x187430f859b0a4e 0x3c40781a10cd6 0x24c27a85f30d16 0x17540e6808f012e) (w 0x9641d441938556 0xaae0c2882e83d3 0x58c10481e102e1 0x6f437781b886ab)) (q (w 0x82410581e106c7 0xa3c1f484b686e7 0x10e421d834f06a2 0xadc358826502d2) (w 0x1e6c00d82b905b6 0x12c024808d09ea 0x1a2c351861d105e 0x157430f85270b6e))))) (q (q (q (q (w 0x5a631b81a10d92 0x19ac39881e706c5 0x138c32685f30d46 0x52c45d81a10922) (w 0x52e0c981690c6e 0x1934351866b06e5 0x52c0d0849109c6 0x18dc41786370326)) (q (w 0x124427183728297 0x69c0e081b882d3 0x6bc36b86ef021e 0x1a8c0d0849109c6) (w 0x1bc403d410f8cd6 0x5f4203810f03c2 0x14435c81690302 0x684351866b00a6))) (q (q (w 0x4255410f8c9a 0xfa41f582f7004e 0x6f427483230106 0x1c3c01583290baa) (w 0x1ac420388790de6 0x14c02881850302 0x1a8c335861d02d2 0x12e402b866d0d4a)) (q (w 0x68430f851510b2 0x9e345864d021e 0xb7443a8259068d 0x1a940a580270cfa) (w 0x11b2013c1930c6e 0x1a2c34b81a1065a 0x17ca013c02b004e 0xbf4013836d0122)))) (q (q (q (w 0x82a087c1a10056 0x1f94058818500d2 0x1c2435881850aa2 0xa8408782b90586) (w 0x16fc3e388be80d3 0xe9429a831c8163 0x19b405883a7110e 0x204417410f8d4a)) (q (w 0x19b4150810f0f8e 0x2442c640818d4a 0x119c14e8163021f 0xae4194836f08d2) (w 0x19ac30e83a7074a 0x1a5c04085d50342 0x18dc0c9802700d2 0x37c0dc414b8d62))) (q (q (w 0x79c2b1848b0a5e 0x1f1c1bb824d0be6 0x1874358814b06b6 0x1d5c24884e30cd6) (w 0x19b40d0864d0b36 0x2042ea81c30d4a 0x64c01380690d2e 0xaac2c6414b8c6e)) (q (w 0x224c417416986ee 0x1a5c040814b02d2 0x64c01382a100d2 0x75445140698c6e) (w 0x1d41ed87a48103 0x1a433e81930102 0x139c27f4069804e 0x684048859b0be6)))))))) (q (q (q (q (q (q (q (w 0x193431b80690d5e 0xe9a013c0270326 0xcb419240698f1e 0x23427a4075847a) (w 0x102c220414b80f2 0x3b40ec8789056e 0x13720b4c2a70492 0x69e01380030032)) (q (w 0x75608682a30805 0xb1c0ea83dd02b9 0x193436d854f004e 0x75633e841b0326) (w 0x7b40f382030be5 0x3ac06e81b9037a 0x14840b1878b02be 0x9c0d086a50f86))) (q (q (w 0x7b635786db0aba 0x68424884e303aa 0x13d40c9864d0d5e 0x1e720d3c193034e) (w 0x58c21b833307d6 0x20b4086811102ba 0x187415982650806 0x1b6c2a7855d0d46)) (q (w 0x16c2c0841b0e0a 0x1e720eac0270342 0x4340988401026a 0x58c1f583e302ba) (w 0xae43e1852103da 0x106c38281a703aa 0x9c351861d0d5e 0x160436d854f0aba)))) (q (q (q (w 0x193424884e300b6 0x214a0d3c1a10326 0x58c0eac15f01ba 0x7b601381a10872) (w 0xc2c0ae812909e9 0xda417e4203804e 0x165c18187390d2e 0x187415c81ed0876)) (q (w 0x138c33686a50cd6 0x13d20f6c1a10922 0x7b43cd82b304fa 0x80c0b187b70336) (w 0x1b6c2ae802b0d4a 0x9c0d381930c9a 0x69e19c836e8057 0x1a2c40782f109a1))) (q (q (w 0x69c2ea86210296 0xfac1f485970a5e 0xb1c18d819b0872 0x19ac30e83dd0f6e) (w 0x684013866d0d4a 0x138c36d855d03aa 0x6840c9864d0922 0x684429414b804e)) (q (w 0x52c0b1815f01ba 0x9c0d0849109c6 0xc92015c02b0cfa 0x15e40e9414b866a) (w 0x5e401586b08327 0x6860af80268057 0x6840758725080d 0xac01382090fca))))) (q (q (q (q (w 0x15fa013c471004e 0x1184059402b83ce 0x22bc35d85768167 0x13c2e341a182f2) (w 0x7560f386d6834f 0x3020f6c46f004d 0x86c1a14203811a 0xf8c0854259843e)) (q (w 0x42e3ae86910d2a 0x1942147c6b900f5 0xa7610c821b0fbe 0x1672151c44d08e1) (w 0xba403441a7834e 0x60c3724069830a 0x82407d88ae8557 0x24c15f844e81f7))) (q (q (w 0x25c0ac888300f6 0x8cc1c0431d82ee 0xcce2c383470462 0x195219cc4e30921) (w 0xa6c41e409f813e 0x6ae0d581a9014e 0x150a14dc78d0d59 0xd8e17a834388c2)) (q (w 0xdce1b2841f0da1 0xe4e309869908ad 0x5040c8815505a9 0x13c41242d583fe) (w 0x65401343a3871e 0xf6e2358026832b 0xb421eec45d004d 0x113417f42d1889a)))) (q (q (q (w 0x101e226861085ff 0xfc2213c44d0a8d 0x94401343f1889a 0x1106226880884a3) (w 0x9a0ccc44d0331 0x11340a24197832e 0x9e35a8026828b 0x19fa1e2c44d0789)) (q (w 0x5e442e444d8142 0x49c049815d018a 0x3ee0bc80fa88a7 0x912067c0cf0a95) (w 0x74a050c0a106ce 0x9161b381e707fa 0x4a600181290c49 0xff636483ad10e1))) (q (q (w 0x117632488b50c8d 0x192c320801f0c79 0x118e0c88088803f 0x65e0cb845f0b11) (w 0x11140f084190911 0x14aa235c1790ebe 0x130c22d446f80b6 0x3ae075817488e3)) (q (w 0x1f0a0bac52b072d 0x1b8c364447582ca 0x12a63708690893b 0xf52167c2f5059d) (w 0x108c24644ab893a 0x140c26484c503ca 0x3cc12780130232 0x3ce16483968027)))))) (q (q (q (q (q (w 0xa61f380290115 0x1902045c32d0df5 0x2a42f341198b7a 0x2a641c85ad0b96) (w 0x93e42180ad1151 0x67617a819d08b5 0x13f2164c54907dd 0x42426680bf0142)) (q (w 0x11341d040bf90ba 0x1704230839e87cf 0x177431e86410b4a 0xfbe23084d4873f) (w 0x123a211c1c30a31 0xae41cd444d8946 0x11c11480168737 0x57c0b7802d076a))) (q (q (w 0x9a43024017854e 0x6cc266816b09fa 0x5ae15d861e805b 0x5e409384eb08ed) (w 0x76412480ed02e6 0x24c47282a70f12 0x694296839682df 0x43418e83a1050e)) (q (w 0x16c0ec80790a56 0x5e40bb8093005a 0xb604b808f009a 0x5bc01682bf08a5) (w 0x57c07680be805b 0x3ec3d382d10126 0x2e2016c02d0f4e 0xb601680bf8716)))) (q (q (q (w 0xb140a28091073d 0xe415085a50232 0x5a08cc1fb0c82 0xa9c2c7815d0406) (w 0x121a00bc17701d6 0x12ec3ab8021083e 0xbcc2bd857103d6 0x11841f781050942)) (q (w 0x67432a80910bba 0x192c44187fd06b6 0xa842fc86390c86 0x17040e184e50072) (w 0x27a010c1fb0b4a 0x4640108179021e 0x5e0fd863b002e 0x1cc2010c0950e55))) (q (q (w 0x972075c2070362 0x6d434f410586ce 0x8c41e386750c4e 0x1e4a08cc6830796) (w 0x35c06980d9009a 0x17ac0158574828b 0x1a0a0b7c35b06ee 0x5be1ad816f0236)) (q (w 0x1a8414687170231 0x204c194832b0ab6 0x81c0de847d08f6 0x78432d860f03c6) (w 0x1b742c44119827a 0x4640478644827b 0x1a6c11982310702 0x123c362816f03da))))) (q (q (q (q (w 0x34c2cd8757090e 0x4661ad80d901ae 0xddc2f581e70ae9 0x5e43b641198232) (w 0x1a8414f8717033b 0xea410482b9086a 0xca4239855d01b2 0x6c624181e10d92)) (q (w 0x1a8414f83890339 0x81c10481bd0df6 0x36406980d70d36 0x78408c81b1033b) (w 0x14ca08cc16f03da 0x5e42d78675009e 0xffc3a482e90712 0x6c606983cb045a))) (q (q (w 0x21b42d3853b0475 0x106c2cb819f0842 0x6740d886a10df6 0x1a6c32d860f077a) (w 0x36406980d703da 0x11a4246848f0f8a 0x1d5c1ad848b08ce 0x67c297419d8b36)) (q (w 0x16ba0d8c65b0c1e 0xea41748179029a 0x1a841c486750e92 0x67419483310362) (w 0x1d5c08c848d0916 0x7b434d835b0b36 0x5bc06c80d301ae 0x1d3c01686448233)))) (q (q (q (w 0x76439e414d8546 0x9ec20d8403021a 0x8b41e383f10d3e 0x1534217865d0462) (w 0x8cc20382650b36 0x4340a0864482df 0x5bc17f840f1016 0xf1c0a9814d0d06)) (q (w 0x4641e582330462 0x36424784a30882 0x53615180d701a6 0x1dc40a081150d3d) (w 0x6620cec0b90c8a 0x1a7c09780b303c2 0x4f20ccc0d701b2 0x76c207413d8b06))) (q (q (w 0x101c0ce80370332 0x6661e58233078e 0xd9c3b881f30bd5 0x66405986830d3e) (w 0x53409e81e10ad2 0x166c3ab84410232 0x4f606b80d301b2 0xcac19881bf01e9)) (q (w 0x183c1de86cd1026 0x1d5c36283e30cb6 0x67c364855d0b36 0xae42fb40f5891e) (w 0x16c1f18583074e 0x34c09e81ed0d36 0x46608c80d901ae 0x51408c87790d41))))))) (q (q (q (q (q (q (w 0x100c09b886e8233 0x1d5c2ae848510da 0x22c28282010a9a 0x106c2cd86c901ea) (w 0x99434185d90d3e 0x1a6c41a82b308da 0x34c32d860f077a 0xb0c33a80d901ae)) (q (w 0x1a3c15c88ed0d42 0x5bc0ce408b8232 0x17ac0de86831092 0x1c742c4846d06b6) (w 0x7b422088350a0a 0x1a8416186750116 0x46434782b911da 0x22e06c80d701a6))) (q (q (w 0x22c08c86d90d1d 0x1a84235819c8117 0xda42f585971092 0x7842b4848906da) (w 0x6f40df86dd08f2 0x166c2c486c50eae 0x7b42208835091e 0x1a3c32d860f0792)) (q (w 0x36406b80d30232 0x4f60488682826f 0x61415c824f0e1a 0xf2c1e484430e92) (w 0x35c06981190d1e 0x12320a6c08b01b2 0x70436e85a703c2 0xb2c3ab846908ce)))) (q (q (q (w 0x1c342cd80f509d2 0x1a3c32d860f06be 0x1a841f18119106a 0x35c09b869b029a) (w 0x4f407ac0d901a6 0x173403c88ee826f 0x36407a8683026e 0x8c406b80d3045a)) (q (w 0x464347865d0466 0xc8a045c1450116 0xe40b540d38986 0x35e11b82ef0542) (w 0x22c10e850f0e71 0xe9c3e3861881b3 0x87403d87130752 0x36606c879b0116))) (q (q (w 0x3d6117827103ad 0xa8401c852d01a5 0x34a08cc0d905de 0x32c06480cd106a) (w 0x874150803904fa 0x46403c80d905de 0x3d401b828281a7 0xada01bc35701a6)) (q (w 0x55a01bc03701ae 0x22c11a40d38746 0x36604587b881af 0x2207ac08b1061) (w 0x22c00240098116 0x466045853e800b 0x147209bc08b09c1 0x22c3db413d8116))))) (q (q (q (q (w 0x5360458832828b 0x14c20b5c08b110d 0x22c40f416f8116 0x67604587508333) (w 0xdf20cfc08b0f8d 0x22c06d41b18116 0x6ce04582e281b7 0xb620ebc08b0689)) (q (w 0x22c22c41db8116 0x7a604581e883c7 0x2c20d1c08b0345 0x22c04e40b18116) (w 0x7ae04588be813b 0x22320f9c08b1155 0x22c3ba42018116 0xa604580288407))) (q (q (w 0x55c3ae846303d9 0x58c0bc80b9022a 0x22e32081fb0d26 0x2e434981150325) (w 0x2e60fd8491094e 0x1f9410585fb0279 0x4c20c9c767027b 0x2e408e815d0f92)) (q (w 0x4c2045c08b0c82 0x6e205cc15d092a 0x123c38f87ad01ba 0x98a08ec64103f6) (w 0x1df433f81a5089e 0x1340478093012e 0x21ba08ec11d039a 0x82c103816303c2)))) (q (q (q (w 0x155c2c08131837a 0x47434a830100b6 0x57607d808a823b 0x8a60fd804d0c81) (w 0x476114815d0239 0x82c10381731109 0x33c1dd415d8ea6 0x85410b85a282e7)) (q (w 0x85410b83428453 0x84c2c58310845b 0x1ea2117c1fb042e 0x8c62268215042e) (w 0xc8428b87950451 0x8ce10a82110652 0xd6c058834b0ca5 0xc841968657074a))) (q (q (w 0x15ac2e188590a4e 0x844119822907de 0x7b410a820f0426 0x39424e83d8841f) (w 0xf62119c6230453 0x84424787c50e2a 0x83c32f8179042e 0x197c10b82110466)) (q (w 0x1fac3114233841e 0x8cc0fd81ff0c72 0x18e211ac0fb0467 0x198c0bc8235045e) (w 0x7fc114422f8466 0x83c32f822f0c46 0x197a107c2170422 0x85c10881ed09ee)))))) (q (q (q (q (q (w 0x199c0ff8229893a 0x127427b422f841e 0x7fc116822e8467 0x84411941ff8c46) (w 0xe41078667042e 0x8c201cc65f0542 0x7ec114422d83f6 0x18e41078667045a)) (q (w 0x10c437a81488453 0xf4c1ec82a901ba 0x1b243e2871b0a9e 0x85c1098211091e) (w 0x83c333865f03fe 0x13411480390c9e 0x13431c40398452 0x84630f814983f6))) (q (q (w 0x10b41a880990ca5 0x854109812703b2 0x1b242a7882c8133 0x85c10980990cc6) (w 0xe40a4820f0cce 0x2660ff82110a4e 0x7b404c822d0c71 0xe0c2fa40398072)) (q (w 0x50e0a181988133 0xe402980510925 0x1f943da820a8293 0x5e431641d982f2) (w 0x40608081a083ff 0x68622f82ef07b9 0x1b7a0ffc1ff0715 0x13942028647002e)))) (q (q (q (w 0x17040e181ff0c96 0x3b43d6401783f6 0x5c36f81fb0042 0x13940e184050c8e) (w 0x170404f81ff0c96 0x1e4010401783f6 0x7ec04f801701db 0x27a00bc1ed009a)) (q (w 0x27e0fd804d0042 0x17040e184e50809 0x191c0ff864b00f2 0x13404f81fb002e) (w 0x184a026c339002f 0x27e05b80bd114a 0x12aa05bc01708dd 0x5c36c41fb802e))) (q (q (w 0x83e00b861e83ff 0x16a108c0170921 0xcbc1ce405b802e 0x85600b86ca8427) (w 0xe6210bc0390a19 0x5c2a040b7816e 0x8b600b857c8453 0x14120d8c3410361)) (q (w 0x5c08d422f802e 0x5c07284de8237 0x8ce3c083dc8463 0x6c610181b10345) (w 0x6ea0dcc0170371 0x5c28c41bb802e 0x8ee00b846c846b 0x1612127c0170b11))))) (q (q (q (q (w 0x5c247425d802e 0x99600b859a84c7 0x146a138c0170d91 0xe424c427b8072) (w 0xa3601c849a84fb 0x13b2110c0390441 0xe4249429f8072 0x601c8000854f)) (q (w 0x165a154c0390b4d 0xe429742b38072 0xb4601c855a8577 0xbf216cc01706a5) (w 0xe401d42e3802e 0xbce01c85528077 0x15fa17ec03906d5 0x5c2b642ff802e))) (q (q (w 0xc7601c84248603 0xe120abc01702ad 0xe42fe4321802e 0xd0e00b835c8673) (w 0x15521a2c0170df5 0xe4136434b802e 0xd4600b84e884db 0x1cca1a9c0170e39)) (q (w 0x5c2684357802e 0xda600b879e86bb 0x13021b5c0170a79 0x5c1884377802e) (w 0x6d600b81b48623 0xdba1bec01709ad 0x5c42d436f802e 0xe1601c86ee8707)))) (q (q (q (w 0x1c321c4c0170da1 0x5c068438b802e 0xe7e00b85fe81a3 0x42a1b9c01706e5) (w 0x5c1b1410b802e 0x2ce00b80b286c7 0xaa069c01701a5 0x5c238402b802e)) (q (w 0x7e00b801e8743 0x65a1d1c01707f9 0xe40094197802e 0xe600b84228027) (w 0xb3a1ddc01709bd 0x138c0dc4017802e 0xef621f82cf8422 0xb8a0d5c0d50355))) (q (q (w 0x33c2b343c78572 0x18c437182708793 0x79409c848c8797 0x16c405785ce87b3) (w 0x89c3cd80cc87df 0x8ae115837f05da 0x125a176c1c30b8d 0x24441c42a7854e)) (q (w 0xfc600c88e486ff 0xf7a1fec0190079 0x1340dd43b7876e 0x10321ffc19101ba) (w 0xf7c26e815f087a 0x86c10c8223076e 0x7b406080c507fe 0x183409943b78e56))))))))) (q (q (q (q (q (q (q (q (w 0x86c06283b70267 0xf7e04b83b78182 0x19921ffc3670211 0x1d5c1fc84870b2a) (w 0x145c22d43f98436 0x31419483ff07f2 0x1f8a1ffc2f508c2 0x182411383ff011e)) (q (w 0xd7c1fc826487ff 0xbd423083ff0e52 0xf7c0f68609018a 0x19a217ac3b70182) (w 0x55c1f08433088a 0x1dcc1d183cb028e 0x30408684fd025e 0x2fc17a84f301ca))) (q (q (w 0xd7c2bc848c8747 0xede0b1805b0b02 0x89c04783811125 0x1ca21e5c097044a) (w 0x25c30483cb076e 0x3940ab87dd104e 0x3142068419017e 0x89406281230436)) (q (w 0x13cc08683a30436 0x30410d813305ea 0x112c3344123818a 0x6d413b83e10572) (w 0x1824394826907ae 0x22e427c41b5812e 0x144437181b5098e 0x51c413820f04e2)))) (q (q (q (w 0x2fc27e812f0ee6 0x314060821b0266 0x51e15082f509e6 0x9f430482f7064d) (w 0x2d40288053012e 0x1dc1f184f8816b 0x23c0a8806705d2 0x155c1fd8163104e)) (q (w 0x88c2a286bd09b2 0x2d428f4077844e 0x1dc1fb823d1142 0x4cc1508147081a) (w 0x2fc09180c50436 0x43406082f509e6 0xf7203bc20f10b2 0xd7c1c4845f03ba))) (q (q (w 0x1dc39480970c12 0x8740a3840d0832 0x314060821b0266 0x1f7432840778246) (w 0x1de0608077016b 0xe3205ac0b50181 0x13f4091c377035a 0x83c293860904b2)) (q (w 0x13cc05a80c100ee 0x7840f1407785ea 0x52c2e2809b035e 0x83c42c810d047a) (w 0xbd427980b50182 0x1ca203bc0770e56 0x83c42c807700ea 0x1de17a84f3016a))))) (q (q (q (q (w 0x1cac04884b509f5 0x1de0868077012e 0x52a05ac10d0281 0x8ba099c5d30bb6) (w 0x6142c64141866e 0x54614a80be828f 0x64437386d50451 0x6d60e18344835f)) (q (w 0x12942c688bb0e5d 0x1c03b881a83bb 0x5dc2c641e38016 0x34606885f08447) (w 0x5d212cc2fd018d 0xb9c0eb417580b6 0x5ee0bd80be83af 0x31c1ca813b0919))) (q (q (w 0xaec14f8435086e 0x10d2063c4670256 0x31c16583690902 0x15bc0e081bf08f2) (w 0x16c1a887570aae 0x22b2063c32d04ca 0x924169413b80f2 0x205a001c0030f12)) (q (w 0x7060fa81f70dd2 0x81402086f3102d 0xa445640418382 0x46404340298ff6) (w 0x205c03980a70052 0x70410286650ff6 0x145440b40298082 0x7041028029038e)))) (q (q (q (w 0xae445883968053 0x23427e801500ca 0x157c048820f0e32 0x19e2020c0290722) (w 0xe5c12e82b9055e 0x157c1bc88b10d5a 0xac411b87190722 0x244141820f10b2)) (q (w 0x1744020803f0086 0x974009403f8052 0x1ab4458818b07a2 0x23c2a8864906a2) (w 0x6f411481b90146 0x24434382f1007e 0xe442af869d0c2e 0x84427182650eae))) (q (q (w 0x83c42c85070562 0x4e02080290ba2 0xb341cb80911161 0x7dc40b82ab0d5a) (w 0x83c38c820703ea 0x4c2d980af0ba2 0x11a412c4029865a 0xb341f483eb072e)) (q (w 0xd4409a87670d5a 0x71c40b832d08fa 0x15bc01481bd0392 0x83c02d85d10e32) (w 0x185c00985b3015e 0xb2c13740138d3a 0x1c64183839701e6 0x83c1ae81fd0642)))))) (q (q (q (q (q (w 0x1ab412e8273017e 0xfd434383610d3a 0x2ac2e881e7005e 0x4c2f780ad0b66) (w 0xcc04986490d56 0x2ac2e880ad0b66 0x1e427e80130bde 0x4c2f780ab0ba2)) (q (w 0xd841718013865a 0x24c27e40298d0e 0xbcc2b1403380f2 0xbc13782c307b2) (w 0xcc32483610d3a 0xc1427e83f50d0e 0x139c19f88570686 0x83c13285810a4e))) (q (q (w 0x4c014825300b6 0x17bc1fa868700f2 0x17bc1b0822f0276 0x4c1fa86870276) (w 0xcf4009823a8053 0x1a1a017c0290ba2 0xbe2f7802f0122 0xbc19e801306a5)) (q (w 0x2fa014c0290ba2 0x1d1c192402f809e 0xae410a403384c6 0x86c03b8416807f) (w 0x10e196823a8083 0x9943ca81d10531 0x1ce165821480cb 0x31a00fc8dd003d)))) (q (q (q (w 0xa3429d408787c6 0x237418640a78762 0xbf416440af8c82 0x4661cc864081e7) (w 0xce209ac1e502cd 0x5b411d82bd066e 0x18fc31e846106be 0x16c2c0852b0c86)) (q (w 0x44420e84008277 0x17b40d985ce8223 0x7060b080be82db 0x1aa20b6c16d0d21) (w 0x71e1968075062a 0x12320e4c27b0a3d 0xe20e8c34f0eb2 0x67a0f2c5c109ca))) (q (q (w 0x178a0fbc3a5052e 0xc3a102c679048a 0x2fa10ac39d061a 0x218c05f4249823a) (w 0x9661a0819e84a7 0x1d5c3b184e70409 0x9be19882f2840b 0x9ce31f88dd0741)) (q (w 0x9de213809d01b1 0x6c41ad802b01a1 0x4c411a402b8346 0x16c2ab85810836) (w 0x9dc06c86490652 0x7a213bc63b0c96 0x1a4a0f4c34705ba 0xa434940138026))))) (q (q (q (q (w 0x58c42881b88053 0x1a6a13ec6e101ca 0xa36379875306ea 0x1ca053c0bd014d) (w 0x21c33d40738676 0x21c32540bd8c06 0x6d60da85c0852f 0x19dc17688f50dfd)) (q (w 0x2c02042998cf6 0x18f2020c21f000e 0x986323863f04c2 0xabe07283bb0b81) (w 0x192a111c1f30445 0x19ba0dac647036a 0x6a40e54205840a 0x82c104842b0593))) (q (q (w 0x6cc17481851126 0x15400084ae8597 0x1560bb80b88003 0x1e9416f801b0079) (w 0x36a05cc0950bb2 0x4840a887e501fa 0x4860a9817702be 0x14a438787bb0135)) (q (w 0x6f4105818102fa 0x2fc32380e50372 0x9cc0f6415f8242 0x2e410884e302be) (w 0x1e141dd85c882bf 0x21dc27942cd8aca 0x203407b42d38766 0x81c38783790302)))) (q (q (q (w 0x3940dc81bd0416 0x26c28a812d05a6 0x57c0d781ed0f76 0x83c38c8121017e) (w 0x2e605c821109c6 0x6c46c86f906f9 0x57e320802100f2 0x81c13e81030f01)) (q (w 0x7841ee88670412 0x14240af846302e2 0xa410884e309b2 0xdc04a8055017e) (w 0x236401f410380de 0x190401080790f12 0x2fc08181ed08c6 0x2e4014809500aa))) (q (q (w 0x17ec0d4819c807f 0x2fc0a8805510c6 0x1c3c3cb87be80ab 0x5f40f0864b0a52) (w 0x82c10381850302 0x1f4c3cb83c68207 0x191c001872b0e5a 0x40c0de81b901ca)) (q (w 0x84427186410c7e 0x154014805b0b02 0x90c09c85988007 0xc41888403077e) (w 0x55c008800101be 0x784104827d02c6 0x5c405d818b031e 0xc23181150112))))))) (q (q (q (q (q (q (w 0x1364150803f00aa 0x153410884a709c6 0x2e4014805704ca 0x1c4403c88e48003) (w 0x1e92001c0bf056e 0x20406280790e22 0x25413c800302a6 0x461f887ac8007)) (q (w 0x6c2e086f90425 0x65a010c02100f2 0x81c0de8037065a 0x1c64010817103c2) (w 0xc00880bf041e 0x12a2010c06f012a 0xc6320808b1052 0x2fc014846302bd))) (q (q (w 0xfe04a80030022 0xfc00180210051 0x2fc01f81ed0062 0x25400180290022) (w 0x86000821109b2 0x6ea01fc1af04e5 0x1e142e440578322 0x8401f4081811a)) (q (w 0x8dc37582ac8113 0x1174323872107c2 0xe6c3cd40b98d66 0x40e094874500f2) (w 0x1f2a057c0af0c7d 0x1a141cc82310102 0x40c05f80818086 0x844271820f0e32)))) (q (q (q (w 0x6ac149822a8207 0x4dc00d815d02f2 0x1d1404d879b0616 0x23439441398252) (w 0xcac137415d80f2 0xbc40c582d082bf 0x158c3148289073e 0x179c1a7835d07b2)) (q (w 0x8c42e5815d034a 0x1a4409c80bf0eba 0x40c346860b0cfe 0x149c1fb81ed015e) (w 0x129c271820f0e32 0x402d85810422 0x42081c0890042 0xd40084139831a))) (q (q (w 0x1c64040401d803a 0x2fc10884e3041e 0xc40144035803a 0x7401a8031817e) (w 0x55a01ac21109b2 0xd2040c11506aa 0x84044810303da 0x16409f40018002)) (q (w 0xd609488e48043 0xc4a02cc1790279 0x5a447286c70ef6 0xd40bc830a8113) (w 0x74c08681d08207 0x4f634286470eb6 0x4fe27c80790ba5 0x15a0abc07909e5))))) (q (q (q (q (w 0x2442f6416981ca 0x3fe3f280fe82fb 0x3560eb80d50259 0xa1c0ff412d8d9e) (w 0x6bc00f419d88fe 0x7542f3401f8002 0x6a632081910122 0x237415e846101e5)) (q (w 0x1c64321863d0232 0x3ce02d856f041e 0x5e430a81cf0411 0xcb404884ac8233) (w 0x16320d5c20f0e32 0x24416b818500f2 0x83c38c81ab0377 0x7c0d5c001012a))) (q (q (w 0x1e8c09641a98352 0x73e1968214825b 0x5e0c88461002d 0xa420e9c6410cfe) (w 0x1e8c36741d78322 0xeac08c812c8427 0x64402b80dd03ae 0x4ec27184a70946)) (q (w 0x10bc1fb821104c6 0x74c00f81a90002 0x45c15341198352 0xbe41f9811108ca) (w 0x384073845108aa 0x180c0c88057075a 0x138c31e86770ce6 0x153413184a30422)))) (q (q (q (w 0x1d432340e184ca 0x22c10788590c7a 0x2fc06e862e80eb 0x1d406ec46300ae) (w 0x1d610884e30052 0x1d0c3f281430411 0x10bc07940e782f2 0x37403a808b079e)) (q (w 0x4014821109c6 0x67200fc01f0232 0x1d6094800107fa 0x4ac17e8141053d) (w 0x3941ea83b10a72 0x1cc1f18075017e 0x433b86730cf6 0x16c2ab83f7003e))) (q (q (w 0x71a039c2630f8a 0x1cc107871910b2 0x1d609480c280e7 0xf5c0a580bf0b96) (w 0x1a4433886c1047a 0x21643e280730d2a 0x7b4000820f04c6 0x2543024073803e)) (q (w 0x8f4196803281e7 0xcc04a84f28067 0x83c38c81bb01e6 0x400f807303da) (w 0x1e8c00787288067 0x22841c183ab014e 0x39c05f80e500a2 0x1f140a585cb0556)))))) (q (q (q (q (q (w 0x98c11e885909c6 0x1a44338820f0422 0x7b41fb80330c82 0xce000801f00e6) (w 0x84a079c5610731 0x2fc06a88a10756 0xaac1cd887e8223 0x4440218684822f)) (q (w 0x1c64079811701ce 0x10e13187c5041e 0x39c0a582ab0b95 0x1a443388111047a) (w 0x98c42c87c50086 0x1cc0f68033041e 0x39a00fc01f0002 0x2fc019c1791116))) (q (q (w 0x232c2b185e28087 0x431e88a70122 0xb0c04888cc80e7 0x1604039839903fe) (w 0x7c107805b0e32 0x83c38c81ce80e7 0x1ce000807301e7 0x8442f384a709fd)) (q (w 0x4541f386410122 0x1cc320811d017e 0x1ce00f80290002 0x2fc08bc0e50101) (w 0x18f441280808233 0x1cc0d5808a823b 0x81431e412b803e 0x20d411d88c2825b)))) (q (q (q (w 0x4ee3b382ab0de6 0x7840c98171017d 0x4ec2d58551030a 0xa41078719015e) (w 0x1f2c05b40af8116 0x4ac057c08b015e 0x6000801f00e6 0xa2c1ad835901e5)) (q (w 0x83c38c87dd0ca2 0x196410d821d0cd2 0x1f74000401f8002 0x2bc048809880e7) (w 0x1dc00f8073082e 0x89c005821b044a 0x410f8007043a 0x7e3a180be8003))) (q (q (w 0xe2039c10d022a 0x1ae401a4039866a 0x2be094809a8133 0x29a05bc76b0265) (w 0x39405b405380a6 0xa6411e80af017e 0x98c42c856f0f8a 0x15a057c20f00b6)) (q (w 0x844271846310be 0x191c1f1845c816f 0x98c3e280b70c96 0x3ce27281b4816f) (w 0x18f2095c14b0ba1 0x4ee32586471172 0x16720a0c11f01e5 0x4cc1f1831b0296))))) (q (q (q (q (w 0xa640b18143847a 0x244111811f0b1a 0x15bc2ab820f10b2 0x34a0cec00300b6) (w 0x90445e80a70226 0xf8c3b583d703f6 0x3941c182630f8a 0x29e13a821109c6)) (q (w 0x7dc14c832906ed 0x67405f80a703e6 0x50402d856f07ee 0xaea089c0030546) (w 0x58c1b78439038a 0x173c46f82c7049a 0x47c2d888830b1a 0x83c25c80910446))) (q (q (w 0x184c354805b0aae 0x408980030cee 0x119c152826c833b 0x8b40a5836f0316) (w 0x16342e788df02c6 0x67405f88b703e6 0x44c35486130cee 0x16c42c85570282)) (q (w 0x40018091041e 0xc640378250833b 0x67410f82270e82 0x7d41bd419d8546) (w 0xc2c09b804501ae 0x4a435f80990812 0x11609080350ae6 0x56405286ed0079)))) (q (q (q (w 0x174a052c0790362 0x3941ea823107c6 0x98c3e2821109c6 0x119c02e826c8243) (w 0xcd412780830316 0x1aa430981c3045a 0x16c444d80f30b9e 0x129407b83ab0242)) (q (w 0x12e42ab81e9014a 0x2fc06a820f00b6 0x1760ce8001008a 0x70c21d889706a1) (w 0x4de02d855707c6 0x9820d4c77b0821 0x5820d5c20f10b2 0x1e820b0c1ab016a))) (q (q (w 0x5820d5c6470ed2 0x3be1ba807901de 0x5861dc827f0825 0x3bc07987f3016a) (w 0x4ea077c5730252 0x6ac07780bf02d2 0x128c3e2821109c6 0xf8c09940ef84c6)) (q (w 0x133a099c23d07a6 0x95c07480710966 0x8fc178820d01f2 0x20c03f83510472) (w 0x52c3b08323031e 0x237c11681c30776 0x4cc2e786990d0a 0x27c1d58413021a)))))))) (q (q (q (q (q (q (w 0xa6429283b904fe 0x4a403a80f30fe6 0x216425c81530ae6 0x84425384e3041e) (w 0x98c3e2805b0ade 0x20e000819d00ba 0x1adc33983d9073d 0x129c3b583e3047a)) (q (w 0x1f1402d85810422 0x44433d40e984c6 0xd6c07482630f8a 0xfdc05380e502d6) (w 0x1f1405f813b01de 0xd6c09e40e984c6 0x83c293816b02de 0x16c2c08211094e))) (q (q (w 0x3a407cc677116e 0x40ce8083017e 0xee420a413d80ba 0x228428a849f0756) (w 0x4ec1fb80a7015e 0xa643f982630f8a 0x12c2053c05b0ade 0xe4c12b80710292)) (q (w 0xc7403f80e30472 0x52c17b82f108d2 0xdbc11681c30776 0x1a1446f85cf0646) (w 0xa6404f80a70d32 0x2fc06a813b027a 0x15bc3e280ef0106 0x98c25c885909c6)))) (q (q (q (w 0x174107821100b6 0xee202ec19d0002 0x89403b84110e6e 0x87c003800b0436) (w 0x9640d1405d80ba 0x1ab409b85d080e3 0x5c203fc0e50102 0x58c03f86a70eb6)) (q (w 0x2fc03880f30b1a 0x20e09c809101b2 0x29e0d8818d0135 0xe7a057c33303b9) (w 0x185c356829b02ca 0x38e072808100fe 0x4540b380210601 0x226c2d881e10836))) (q (q (w 0x129435486130d4e 0xf04141802301c6 0x23419480f30fe6 0x2dc05380af0406) (w 0x9c4041801d017e 0x16c2c0856f0aae 0xb62010c2650a9a 0x13f4011c3e3058e)) (q (w 0x1e409f800d0c0a 0x1c1a03ec07d012a 0xb6404a807908e6 0x106c24482c70262) (w 0x19dc353875b0b62 0x7cc048807d0d52 0x8402d85810aae 0x29e0bb80be8107))))) (q (q (q (q (w 0x16340b1814300fe 0x216407982990122 0x16c2b78557041e 0x1d6a03fc0830042) (w 0xc8a059c0b30122 0x237c037819705de 0x1a9c2e781c30166 0x2164041807f0d52)) (q (w 0x233c04d407f841e 0xa540b78177010a 0x192437b86868107 0x21431580e0810b) (w 0x72427b406580ca 0x92c163823d0bee 0x1ab414d85b30cf2 0xd12059c5570d3a))) (q (q (w 0xb6409882b9112a 0x155c070c3e30836 0x17c2071c05b0b02 0x1a2427c8245011a) (w 0x20c05980e30c96 0x129c107852700f2 0x1f1402d85810422 0xf5c33c408384c6)) (q (w 0x4ec07280810536 0x1f140328083017e 0x8403f82630946 0x17b414680be80cb) (w 0x19dc35382450612 0x19432386a90d0a 0x844253820f0a4e 0x9942a6805b0b02)))) (q (q (q (w 0xea2032c07f0042 0xb22041c7f105d6 0x2ce14a886302b6 0x58c3a9808d0e15) (w 0x2cc441814302b2 0x8414c807f0aae 0x2164032805b0ade 0x8f40958119041e)) (q (w 0xa64079820f10b2 0x16c2b7802100ca 0x186c11c81868167 0x52c19183650806) (w 0x237c12f82690836 0x1a6434286a70b9e 0xa6404f80b30d52 0x8403f806501e6))) (q (q (w 0x16c2b7820f10b2 0x9942a682630f8a 0x198407086648043 0x155c2c080210cd2) (w 0x176000805d00b6 0x1742032c6290bdd 0x8c40d3407f8462 0x76405f821109c6)) (q (w 0x171a059c0690162 0x38605f81110462 0x178c071c1e703a1 0xd6c3c881110cde) (w 0x1f1407081eb0366 0x98c29384e30b02 0x2cc107821100b6 0x2fc06a831700d2)))))) (q (q (q (q (q (w 0x2fc46b80b38066 0x403483170066 0x1cc2e0403380ba 0x5540dc806b0386) (w 0x16340a3816301a6 0x2c40ec8091017e 0x1ce18b821109c6 0x38631f838d0c91)) (q (w 0xf6413382f105e5 0x1a1c0fe834d0ac6 0xf9407080810bde 0x4b405f80e507ae) (w 0xaac0d9835b01ce 0x149c132842f03d6 0x160410884a7041e 0xc5c13187c500b6))) (q (q (w 0x20403f40ef80e6 0x84427180e5055e 0x2fc08080e680ff 0xba077c0ef00fe) (w 0xb2c3b385b100b2 0x1a9c34282450bda 0x1cc07786470cee 0x16c29384a70b02)) (q (w 0xcc18b820f0422 0x1992017c05d0002 0x1d0c05f8117082e 0x86c31d866100ee) (w 0xbc10f80070016 0x9ec22d402f80ba 0xd8c1b983af0a72 0x2164325863f08c2)))) (q (q (q (w 0x6242524033841e 0x128c1e280330056 0xc0f4808904c6 0x1660f683f7079e) (w 0x17604a80c303c9 0x34402e819103a9 0x1e1202ec1ed0122 0x75c1d580170f46)) (q (w 0x2260f682630946 0xeac3d180b50d9d 0x128c1e2803303ae 0x1641fb83cf04c6) (w 0x2fa019c1ed00ba 0x5e405f405d824e 0x4060a9812e816b 0x2fa088c625017d))) (q (q (w 0x51405f411982b6 0x4ae18580be824f 0x2fa097c429017d 0x49405f40db81b6) (w 0x4de15f80be824b 0x2fa09cc1530949 0x64c05f41298252 0x3ee07d80be827b)) (q (w 0x2fa09fc1d9017d 0x78c05f41438ae6 0x3560a980d4828b 0x2fa018c1530061) (w 0x4405f414788fe 0xd601a80be8023 0x2fa00ec01d017d 0x39c05f41038206))))) (q (q (w 0x26604c80be81cf 0x2fa022c045017d 0x54c074407580ea 0x2be0a980ae817f) (w 0x2e003800b00ed 0x1bc38782a30465 0xadc04c840b03ea 0x6c0e081270f4a)) (w 0xd403c80190256 0x35806e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033909280),(1,129207314800826),(2,98967590600839),(4,98967590600843),(5,1597611),(6,79174099320848),(8,1053956124741550126),(9,128657893703713),(11,7718264891),(14,8634112174271025856558),(15,16174628910),(16,8855491124152327749818),(17,508965588677812241),(19,102816485294194),(20,15705309290),(21,72543851144062705542783035),(22,127006143307822),(23,15436562464),(24,747786514375328324332961923119),(25,8855495628301710934202),(26,1058472370162319406),(27,1728719),(28,942105),(29,47189622319123981246824399612831473670),(30,1080993116205432966),(31,123159933567091),(32,1925315),(33,1974318),(34,581901340000773302080673103918),(38,311),(41,34458297014660354877308938),(42,128655343886382),(43,170432020308006),(44,72544220187047616845463738),(45,413),(46,129205167022126),(50,11585609206371424100402),(52,132506252230801),(53,128653061865529),(54,14021182882811719942224),(55,1523891),(56,8302021240798597103769),(57,72846414743959527897972922),(58,8855495627749874409518),(62,72544183239505824913162343),(63,1053944577587470383),(64,58827831894054),(65,8855450584057825001616),(66,13651644576717123510378),(67,4169428086402069053473),(68,1058472920656060475),(69,1085496168090648672),(78,8670956122272788218050),(79,196828017057827),(80,58829979639837),(82,594282251735400595098806272153),(83,11879456814),(84,1008892088639684641),(87,594279228978048618367938658351),(88,1085491219952844953),(89,8892389113148514713703),(90,16174686254),(91,8855491124149709856815),(92,59487841451514924659981229113779634223),(94,72543149699361862528385057),(95,326710122981988454580226892454716536315951),(96,106664104640646),(97,1080993116205555850),(98,15234842758),(99,4169432590001696423969),(100,106663970422918),(101,106664238858374),(102,106664775729286),(103,1085496165473321129),(104,131951865258012),(105,8486430094597690875946),(106,12483649583),(107,116561924391106),(108,1013430327178813634),(109,98967590600750),(110,1396248383354396731),(112,104580717454778899205054522),(113,940939010611021051510731005981),(115,16174612526),(117,134702658158748),(118,120409006743610),(119,72846414743959526220185703),(121,1080990366889607226),(122,1013429226861772953),(123,1080993118353334442),(124,39050737887529655387269320219053309999),(125,132506856153134),(127,120409006932140),(128,1053936882281431087),(129,1085496718249287726),(130,190223229870109),(131,8634112174271025463430),(132,12550455324),(133,8855473106450383634479),(135,120409006932120),(136,126455246798894),(137,594282251735400595647689605223),(139,58830784782383),(140,1053944579802603566),(141,7718273115),(142,8486430117691394736175),(143,1080993117883613337),(144,1080947480365645871),(145,12766160267753953124431),(146,126456387690542),(148,129208052441134),(150,126039150752949568481230926),(151,1085496718249009198),(152,1711570176124485689),(153,7261949461638204818857896872525903),(154,517290349550147131601447205338391628865570),(155,129205166727214),(156,1080967274863657007),(157,108207716328605868196577327),(158,132502963593262),(159,16174481454),(160,72544220182540717810729018),(161,15772000302),(162,13087416366),(163,11141259310),(165,22951804953),(166,67707889489577873350295645),(168,12349218862),(171,126454105981030),(172,123709689503900),(174,123155839656032),(175,4132561623150412529708),(176,594282251292593161237926592650),(179,517290349550147131601447205337291311906850),(182,72846267007809723415363608),(184,58827899101231),(185,8892384612297062351020),(186,53332488683600),(189,132502292406318),(190,126458534871068),(196,12684517435),(202,102816485367922),(204,98967590625448),(207,1013431426891710658),(208,1017911380173275219),(209,1013430876330541209),(210,123159933321309),(212,8855495625551858188458),(213,13651626562318614028390),(214,15100256345),(215,942139),(216,1013423728632242329),(217,1085491218274820249),(219,170432020308024),(220,20804206630),(231,12987588811662685904928),(237,954878033860771985),(242,102264782872634),(244,15101190289),(245,1085491220019953817),(246,1892466),(256,1013424279059447961),(257,1013428677307285661),(263,428),(264,432),(267,247613398214215838445227622410),(272,1805998431794724936),(276,458802),(278,409625),(279,53332488683552),(280,170431214903321),(282,7718240312),(290,114860719424477891580616733),(291,107212048482320),(292,128657893621806),(295,7785349176),(296,1099002568724856946),(297,12617654318),(298,127243279833567804797796360),(299,409868251980709917),(301,128108541304966),(302,508960090381549647),(305,420),(306,416),(310,111225344747052895085920290),(315,72543851198113050111402042),(319,981897982156300426),(320,132506587996365),(321,1053962173263995018),(323,1080987069696835665),(327,119859250954392),(331,594267437708074304685314687009),(332,13873032533797814599758),(334,132506252238926),(337,1884275),(340,34156176172663297475412002),(341,16174620825),(344,188022998482969),(345,4169455110747740078114),(358,11438017273470246404143),(359,458790),(362,7718002735),(368,1085496168560730313),(370,131953945788528),(377,33853944816845430664527916),(381,12470512453668838203410),(383,7718273084),(395,16175079631),(398,3689614555160626159655),(399,1585320401054203933),(400,63778184716348),(401,22951952466),(409,1013429776818602129),(421,508963389251977295),(422,190221686366290),(423,190221686366282),(424,6980042808),(427,72543149938081230081458264),(430,6174761042),(437,7718404188),(439,7785349145),(443,6912933967),(447,986371890942320673),(449,170428262039571),(450,450392952045690919),(451,6936839130323467267472284597698566),(453,6510305360),(455,1035907082286850064),(459,1585320401323098192),(464,7718264920),(474,6494028618853308776584),(476,131957301805228),(477,20804059161),(478,1080990361922764847),(480,25233760344),(481,277331515939561726010775109666),(484,8892384588107202502812),(486,16443482301),(492,1711540487900848173),(493,134704470073458),(494,1099002567986659442),(503,8486186900221437157409),(543,1080990361922691111),(548,132506722099345),(555,2028466290842674116885172300431366),(561,63229099728943),(570,13577312603837364035629),(593,3449203),(595,3547451),(607,15101239504),(614,12550455386),(617,981886983817895994),(620,3547439),(625,3547447),(631,132505110978665),(633,126453099315302),(636,131950657454192),(638,128652122570858),(644,15705358563),(645,83572145832025),(650,11611119761),(657,8892366575357960495272),(658,72544220164525770350887084),(659,3514715),(660,837768498281513018),(662,15033630809),(678,3416427),(680,16174776465),(684,1080993118353236138),(689,1711427238203187229),(713,5756068774016036118561),(742,54408008319310178454085665),(768,16174768301),(770,113258959781966),(772,119856029548634),(794,1053962173465280650),(832,1612350795918467110),(863,15101190349),(865,129206509478033),(866,3449209),(871,8670987648019868237962),(873,13893189767),(884,11342651537),(888,12617949337),(896,106664641511558),(897,526977238139502632),(899,72544035516897062862651448),(903,12349513885),(904,1630360),(907,132506252411087),(911,3449143),(916,123154564431968),(917,102263843504186),(931,3449175),(942,1035951066040360999),(944,172627285418026),(945,3416411),(951,14020034461607131578397),(958,123154295685178),(972,101716638105752),(973,13960339591),(983,106661890015278),(984,109411771653779054783848495),(989,129208052998283),(994,3449191),(1004,981897978128842799),(1006,1695939),(1010,1482928),(1012,13355924648408021327914),(1014,12617941144),(1017,15101173912),(1021,1507501),(1030,124806650757288),(1035,1053941280395296874),(1043,927820697337643055),(1045,837748700830187567),(1051,5756032745219017154593),(1052,702645114417979425),(1068,3514711),(1076,123709018407064),(1087,16174940329),(1089,8855450578559863816336),(1101,8855473062466562695215),(1104,1612345298024783919),(1108,810742502202245148),(1115,1035907085978165295),(1120,12550774929),(1121,981883686357368922),(1130,8043465042452072341537),(1131,1035941173657387055),(1135,126454038577241),(1141,13960339651),(1145,120410348306460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x82c38781810009 0xf404d81bd0ff6 0xf600187bb0372 0x15e02b80e50355) (w 0x48203bc7dd0185 0x1dc09c80f70756 0x1eec3ee80e5007a 0xd410884e301aa)) (q (w 0x4c400d8706806b 0x31c15c8431056a 0x1aa4342832d0716 0xd430986990d22) (w 0x1eec02d85570b02 0x190201ac0010006 0xf632185f9052e 0x1ebc1bb80790a59))) (q (q (w 0x16a405688f280ef 0x2b604a81568133 0x181427c832d0695 0x30e04a80790e52) (w 0x16c2b783770531 0x31e01a80c30a5a 0xcb412e836d02f9 0x31c34886a90cee)) (q (w 0x7d406d40c7806a 0x94c0a8809b01fa 0x26e0948143028e 0x228205ec6730179) (w 0x98c3e2805100a6 0x84427180e50706 0x14e05e867080a3 0x844271805700a1)))) (q (q (q (w 0x44202bc2630946 0x4a403b80070016 0xfdc01e805300ae 0x14e01a8001018e) (w 0x19dc03bc2c30715 0x14c34886a90d0a 0x7e201ac035018e 0x19c223814f0146)) (q (w 0xb7c0c285510fca 0x19e1c5860880a7 0x1e403380610019 0x184118859c801b) (w 0x3429688d5072e 0x16c29580530f76 0xc081821109c6 0x179a006c001006a))) (q (q (w 0x172c0ae81a501c6 0x34320867f0462 0x9942c084e30ec6 0x40c06a805b0422) (w 0xfba006c0350006 0x34348806782ae 0xd400087bb00a6 0x2d409780fe801b)) (q (w 0x28e0de82ce80a7 0x20aa05ec1850416 0x19c204cc09900a2 0x2f404c864100a2) (w 0x4151805301ca 0x146006803507ee 0x26c10580e50145 0x2660288035030a))))) (q (q (q (q (w 0x19bc030c0610715 0x15c41540a38b52 0x15c33840a38146 0x26402180a30c82) (w 0xd41fb800100a2 0x2b40874051801a 0xd402988b7030a 0x14e028800d0cee)) (q (w 0xe2c1a882b909dd 0xcb40c2820b037a 0x16c4162838a8133 0x19dc02986850132) (w 0xd400680510d22 0xac407685c0801b 0xd6320863d047a 0x7600e80950021))) (q (q (w 0xf2201ac0350c8d 0x14605a80e7027a 0x4640e580c30159 0x7405381510fca) (w 0x1f41bf405380a2 0x924028805300ce 0x404a800d003a 0x20e403c883680a7)) (q (w 0x1a14043868880fb 0x154143838b0c0e 0x15bc124832d0782 0x14400e805300b6) (w 0x93a00ec001001a 0x6f40dc875d065a 0x844271845f01d6 0xb7c05c4053803a)))) (q (q (q (w 0x14c1ee8463016e 0x1424048803700de 0xa400e82630f8a 0x11d40b34053801a) (w 0x45c3ae843f0586 0x155c01a80b70102 0x15343a3805b0b02 0x14c08e809f04ca)) (q (w 0xa400e82630f8a 0x33c2914035801a 0x6142a8820b02e6 0x34a01ac00d006a) (w 0x45c01e40539136 0x34014801d0002 0x15603c872a807b 0x19c04a807f022e))) (q (q (w 0x84426c8031012a 0xa400e8001006a 0x4d40b84035801a 0xf435486470c26) (w 0x16c2c08557016e 0xa400e82650a9a 0x1e6c12d4067801a 0x19c16f8449056a)) (q (w 0x1a4403b868480cf 0xf601a803d0d52 0x45c31f835f01c1 0x1c0a037c2650ec6) (w 0xc8406f87e9083a 0x1a1404081150f62 0x15440f0806f0c8e 0x19c08e803d0116)))))) (q (q (q (q (q (w 0x7401a82650a9a 0x169201ec00d0052 0x19e08b863f00c2 0x19c34280610b61) (w 0x84426c803d0062 0xa400e8001006a 0x1540f24001801a 0x6f40db400d812a)) (q (w 0x138c0068189040e 0x3600081ed0422 0x7607b85590411 0x40f6800d007d) (w 0x3629683568003 0x1c4014c06b0469 0xc633280d90652 0x1b415c86bf0401))) (q (q (w 0xd600081b109a6 0xf6008808d051d 0x4842e783850775 0x78419483ab0782) (w 0x2bc09c8203003a 0x7a418b80a501e6 0x844271805b0ade 0x4001804501aa)) (q (w 0xc18b80588007 0xa740d440038002 0x87c10d800b11d6 0xe15080010006) (w 0x7600083170041 0xfe000827703d9 0xd4022c1e503d9 0x155c324864b007e)))) (q (q (q (w 0xc00e805b0b02 0x442318030806b 0x74000809503da 0xac01e40118006) (w 0x98c251808508c6 0xd400880010006 0xc5c001801d03da 0x882001c7dd0002)) (q (w 0xaa4289856306e2 0xc1c11c83eb05f6 0x52c0c7818b06a2 0xc8c11681c306de) (w 0x17b408f88df0b9e 0x184c34c86770d52 0xa8c08981410122 0x160400080030692))) (q (q (w 0x46107885900b6 0x7609d807501e5 0x403a80bf01f1 0x10e2015c0030022) (w 0xbc41a882b300be 0x1d8419181c3058e 0x1aa446f85cf0b62 0x104c099810d0d0a)) (q (w 0x9fc29283b90756 0x155c09481430136 0x844253820f10b2 0xa6404f80010fe6) (w 0x1f1402d856f0006 0x582017c02f04c6 0x17b4029808d0a2a 0x8fc18e845704ae))))) (q (q (q (q (w 0xeec17b82f10472 0x173c191822d0296 0x15c34c868511be 0xa6404f802f01aa) (w 0x4400e802b0fe6 0x15bc42c84e30f8a 0x16c107821104c6 0x4600083f70006)) (q (w 0x10c059806911ad 0x4600080030022 0x2c409f82d503c9 0x4400081ed0066) (w 0x8240bf8528803b 0xaac17f81e10de2 0xcc0f5835b0112 0x74008800103da))) (q (q (w 0x740228010803b 0x10400881ed035e 0xcd4381836e8023 0x1fa406f816d083a) (w 0x45404082450f62 0x191c35386770d0a 0x8403980ef00a2 0x16c2c080030722)) (q (w 0x844253820f0a4e 0x400882650a9a 0x91c0118668803b 0x198408b8145003e) (w 0x2c31d86510cca 0x44001801d000e 0xdac0d682348017 0x160400ec13103da)))) (q (q (q (w 0x192c20d805b0aae 0x4008800b0c92 0x7b4005401f835e 0x2842ee401f803e) (w 0x18f405881b30c7e 0xc32480450002 0x860058011003e 0xfb4160802504a9)) (q (w 0xf0c10b82f302be 0xd3c178826b04ce 0x62c1a6856307b2 0x1942f785b3031e) (w 0x8e34e86170d0e 0x9610884e301b9 0xd6c011802b83da 0x6cc0f5812d00d2))) (q (q (w 0x99413180030162 0x83c293805b0b02 0x7c2178211094e 0x8400580110002) (w 0x9419480288007 0xb840cf81ed074a 0x2c0088001003e 0x7b2001c0030042)) (q (w 0x840018687002e 0x8401580110016 0x72001c00b003e 0x199401586690836) (w 0x160400580030c76 0x4008805b0aae 0xa0404e83808003 0xb6c38b83a7097e))))))) (q (q (q (q (q (q (w 0x2e0e680008007 0x2008c1950001 0x174000401783de 0x7e04b8000803b) (w 0x2010c0930001 0x77c0004023811e 0xa60f88000804b 0x2015c4cd0001)) (q (w 0x2c3be402f8c02 0xc646080008017 0x2019c1090001 0x9c000403585ca) (w 0xf60928000804f 0x201fc1370001 0x3ec000402d805a 0x18d400d81068003))) (q (q (w 0xfc088401b807a 0x6e00d801d803a 0x40e7403d803e 0x7401e805b0a56) (w 0xfe00e8249003e 0xcc01580a10c09 0x5ec00640438042 0x69402180790032)) (q (w 0x6c00e80130046 0x7c011802100fa 0x1e40054013807e 0x8f442c814b0b96) (w 0x1a4400d8671041e 0x1722009c01f0026 0x5c378401980f2 0x181409184f28037)))) (q (q (q (w 0x4c03c802b09fa 0x5403d403f8042 0x220c01880a7076a 0xddc279404582b2) (w 0xfc02240518a16 0x7c009820f0a4e 0x84011803d003a 0xf602886048027)) (q (w 0x600e80010025 0x46a009c11b0055 0xb40f6401d86ce 0x1dbc45440018002) (w 0x34a016c8171186 0x1e64105403f821a 0x6940094045830a 0xc7a009c01f0046))) (q (q (w 0x19fc2f285c9065e 0x1e402d811b0a56 0x7c01181a50026 0x842c9800a8027) (w 0x2ac00c400b8046 0x46c015867f0bca 0x4c00f8023034a 0x6601c85c88027)) (q (w 0x8406280c10d9d 0x10c27e4039803e 0xca41d040438042 0x6408d835b074a) (w 0xe2028c01f0026 0x10a01cc05100f2 0x14401c805380f2 0xe416d88688073))))) (q (q (q (q (w 0x8c00f801302b2 0x149c08280188027 0x8c00980d1041e 0x740194013803e) (w 0x4e00980790056 0x134118401983da 0x69200ec5cb0d22 0x6400e822f003e)) (q (w 0xae01180010a5a 0xef2019c1810769 0x5c10381bd04da 0x58c0c080050336) (w 0xc404f8015076a 0xae401188830532 0x1fcc06b830310d2 0x1f1402d856f0aae))) (q (q (w 0xe600c800104c6 0x8240138163007d 0xfe00980010fda 0x1a642f683670075) (w 0x2ec072838f0b9e 0x12f416682290372 0x3c131871f00b6 0x60c10581bd001f)) (q (w 0x78400b800501e2 0xe401782e9007e 0x640008021007a 0x8c00f815910d2) (w 0x16ec13685d28073 0x82c0b181c3037e 0x14078800f037a 0x5c014855700f6)))) (q (q (q (w 0xccc09c805b03c2 0xc0c01c87bb0006 0x56443480d70572 0x1fcc0118001003e) (w 0x32401640038032 0x1b4c00f8021006a 0x78400b8029001f 0xe418b83330272)) (q (w 0x7c02d82830b02 0xac3f980030042 0x32015c0230002 0x102c1ee400d834a) (w 0x1734008802707b6 0xadc0ed80630302 0x1c443cd8047002a 0x8401b86c30016))) (q (q (w 0x42c41c8031001a 0xac00f80230002 0x72006c0190026 0x11443f82b902ea) (w 0x7c0d280190002 0x36006852d0046 0x400688390039 0xc00c802b0046)) (q (w 0x1400a80328007 0x84080800b004e 0x8c05480030002 0x2a4018802b0026) (w 0x3a005c02b0046 0x78400b80290b02 0xc5c141813900b6 0xe43f980210666)))))) (q (q (q (w 0x8c001801f0016 0x2e02980038002 0xe3c2d486810b61 0x684190400d8b6a) (w 0x940a681e106ba 0x334394801f1186 0x32c06080c9018a 0x8c03c80210e02)) (q (w 0x2a007c0030026 0x240cc880d0d9e 0x6c19986e90062 0x7c0118003001e) (w 0x98c3e2800c8017 0x3600c800b0002 0x12433b8603070d 0x83c42c804f0096))) (q (q (w 0x98c36283290782 0x56404180f5050a 0x7c00c87d90046 0x4001800f0016) (w 0x14413400d801a 0x34155802f0012 0xc005801b0002 0x941e682508003)) (q (w 0x8438080c1018a 0x3c00081a300f2 0x1c000c0130006 0x1610c80008007) (w 0x2003c21b0001 0xadc00180430082 0x7000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h27 h43 h55 h59 h60 h61 h62 h79 h80 h91 h95 h96 h107 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u62 (R u60 Z3265 60) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1643 96),(R (R Z2722 u55 55) u61 61),Z3992⟩,⟨(R Z589 u11 11),Z1901,(R u62 Z3194 62),Z4125⟩,⟨(R u82 Z1000 82),(R (R Z2114 u73 73) u107 107),Z3641,(R u82 Z1000 82)⟩,⟨(R u96 Z1225 96),(R Z2380 u126 126),Z3873,(R u96 Z1225 96)⟩⟩,⟨⟨Z158,(R u34 (R Z1729 u2 2) 34),(R u62 Z2768 62),Z4018⟩,⟨(R Z695 u13 13),Z1958,Z3333,Z4146⟩,⟨Z1053,(R (R u43 Z2191 43) u59 59),Z3735,Z1053⟩,⟨(R u18 Z1297 18),Z2472,Z3899,(R u18 Z1297 18)⟩⟩,⟨⟨Z287,(R u43 Z1766 43),Z2904,Z4056⟩,⟨(R u82 (R u65 Z862 65) 82),Z2018,Z3471,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1103 82),Z2267,Z3789,(R u82 Z1103 82)⟩,⟨(R u60 (R u27 Z1403 27) 60),(R u34 (R u18 Z2557 18) 34),Z3924,(R u60 (R u27 Z1403 27) 60)⟩⟩,⟨⟨(R u7 Z362 7),(R u98 Z1838 98),(R u62 (R u60 Z2966 60) 62),Z4092⟩,⟨(R u27 Z926 27),Z2051,Z3575,(R u27 Z926 27)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2333,Z3831,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1500,Z2647,Z3948,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2733,Z3998⟩,⟨(R u75 Z601 75),(R u34 Z1911 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4129⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),Z3680,(R u82 Z1010 82)⟩,⟨Z1235,(R u63 Z2390 63),Z3877,Z1235⟩⟩,⟨⟨Z172,(R u98 Z1735 98),Z2783,Z4024⟩,⟨Z788,(R Z1979 u55 55),Z3341,Z4154⟩,⟨Z1065,Z2223,Z3756,Z1065⟩,⟨(R u82 Z1325 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3906,(R u82 Z1325 82)⟩⟩,⟨⟨(R u7 Z303 7),Z1791,(R (R Z2910 u119 119) u128 128),Z4060⟩,⟨(R u82 Z901 82),Z2025,Z3491,(R u82 Z901 82)⟩,⟨(R u82 Z1113 82),Z2276,Z3799,(R u82 Z1113 82)⟩,⟨(R u96 Z1437 96),(R u98 (R u82 Z2583 82) 98),Z3930,(R u96 Z1437 96)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z1866,(R u62 (R u60 Z2978 60) 62),Z4096⟩,⟨Z940,Z2057,Z3594,Z940⟩,⟨Z1192,(R u62 Z2341 62),Z3837,Z1192⟩,⟨(R u62 Z1519 62),(R u60 Z2664 60),Z3953,(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z4004⟩,⟨(R u79 (R u77 Z648 77) 79),(R u98 Z1932 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4135⟩,⟨Z1032,(R u98 Z2158 98),Z3686,Z1032⟩,⟨(R u27 Z1248 27),Z2435,Z3881,(R u27 Z1248 27)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u98 Z1740 98),Z2871,Z4028⟩,⟨(R (R Z801 u15 15) u32 32),(R (R Z2007 u71 71) u119 119),Z3412,Z4162⟩,⟨Z1074,(R u60 (R u43 Z2231 43) 60),Z3762,Z1074⟩,⟨(R u82 Z1332 82),Z2512,Z3912,(R u82 Z1332 82)⟩⟩,⟨⟨(R u7 Z316 7),(R u34 Z1803 34),(R (R Z2934 u59 59) u61 61),Z4080⟩,⟨(R u82 Z907 82),Z2040,Z3521,(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R (R Z2302 u13 13) u61 61),Z3813,(R u82 Z1121 82)⟩,⟨(R (R Z1470 u13 13) u61 61),Z2604,Z3935,(R (R Z1470 u13 13) u61 61)⟩⟩,⟨⟨(R Z484 u2 2),Z1880,(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),Z4105⟩,⟨Z970,(R u43 Z2065 43),Z3604,Z970⟩,⟨Z1212,(R u62 Z2349 62),Z3859,Z1212⟩,⟨(R u96 Z1528 96),Z2679,Z3957,(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R u98 (R u65 Z1689 65) 98),Z2753,Z4008⟩,⟨(R u77 Z664 77),(R u98 Z1943 98),Z3325,Z4141⟩,⟨Z1044,Z2166,Z3719,Z1044⟩,⟨(R (R Z1285 u73 73) u91 91),(R Z2458 u64 64),Z3885,(R (R Z1285 u73 73) u91 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z1751 43),(R (R Z2883 u55 55) u64 64),Z4051⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,Z3437,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1083 18),(R u60 Z2239 60),Z3773,(R u18 Z1083 18)⟩,⟨(R (R u27 (R Z1366 u11 11) 27) u59 59),Z2538,Z3918,(R (R u27 (R Z1366 u11 11) 27) u59 59)⟩⟩,⟨⟨(R u7 Z357 7),(R u98 Z1827 98),(R u123 Z2952 123),Z4086⟩,⟨(R u82 Z914 82),Z2044,Z3543,(R u82 Z914 82)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2323 u111 111) u125 125),Z3827,(R (R Z1176 u71 71) u95 95)⟩,⟨(R u77 Z1479 77),(R (R Z2620 u55 55) u59 59),Z3942,(R u77 Z1479 77)⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z1892,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4109⟩,⟨(R u18 Z986 18),(R u43 Z2080 43),Z3633,(R u18 Z986 18)⟩,⟨(R u96 Z1217 96),Z2362,Z3863,(R u96 Z1217 96)⟩,⟨(R Z1551 u126 126),Z2706,Z3985,(R Z1551 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2724 u55 55) u61 61),Z3993⟩,⟨(R Z590 u11 11),Z1903,(R u62 Z3195 62),Z4126⟩,⟨(R u82 Z1007 82),Z2117,Z3644,(R u82 Z1007 82)⟩,⟨(R u96 Z1226 96),(R Z2381 u126 126),Z3874,(R u96 Z1226 96)⟩⟩,⟨⟨Z159,(R u98 Z1730 98),(R u62 Z2773 62),Z4020⟩,⟨(R u77 Z705 77),(R u7 Z1962 7),Z3335,Z4147⟩,⟨Z1058,(R (R u43 (R Z2193 u11 11) 43) u59 59),Z3737,Z1058⟩,⟨(R u18 Z1299 18),(R (R Z2482 u111 111) u128 128),Z3900,(R u18 Z1299 18)⟩⟩,⟨⟨Z288,Z1769,(R (R Z2906 u119 119) u128 128),Z4057⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,Z3473,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1107 82),(R (R Z2272 u107 107) u124 124),Z3791,(R u82 Z1107 82)⟩,⟨(R u60 (R u27 Z1404 27) 60),(R u34 (R u18 Z2560 18) 34),Z3926,(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u98 Z1839 98),(R u60 Z2969 60),Z4093⟩,⟨(R u27 Z934 27),Z2052,Z3579,(R u27 Z934 27)⟩,⟨Z1182,(R u62 Z2335 62),Z3832,Z1182⟩,⟨(R u62 Z1507 62),(R u60 Z2652 60),Z3949,(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2745,Z3999⟩,⟨(R Z617 u80 80),(R u34 Z1916 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4130⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3682,(R u82 Z1011 82)⟩,⟨(R u27 Z1236 27),(R u63 (R u43 Z2394 43) 63),Z3878,(R u27 Z1236 27)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1736 98),(R Z2804 u126 126),Z4025⟩,⟨Z790,Z1985,Z3352,Z4155⟩,⟨Z1069,(R u60 (R u43 Z2226 43) 60),Z3758,Z1069⟩,⟨(R u82 Z1328 82),Z2488,Z3908,(R u82 Z1328 82)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1796 u107 107),(R Z2911 u128 128),Z4061⟩,⟨(R u82 Z902 82),Z2028,Z3495,(R u82 Z902 82)⟩,⟨(R u82 Z1115 82),(R Z2297 u61 61),Z3801,(R u82 Z1115 82)⟩,⟨(R (R Z1444 u91 91) u124 124),(R u98 (R u82 Z2586 82) 98),Z3931,(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨Z460,Z1867,Z3001,Z4097⟩,⟨Z950,Z2060,Z3595,Z950⟩,⟨Z1201,(R u62 Z2343 62),Z3840,Z1201⟩,⟨(R u62 Z1520 62),(R u60 Z2665 60),Z3954,(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z4005⟩,⟨(R u79 (R u77 Z658 77) 79),(R u98 Z1936 98),Z3317,Z4136⟩,⟨Z1037,(R u98 Z2160 98),Z3703,Z1037⟩,⟨Z1260,Z2446,Z3882,Z1260⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R u98 Z1742 98),Z2872,Z4029⟩,⟨(R (R Z802 u15 15) u32 32),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3413,(R (R Z802 u15 15) u32 32)⟩,⟨Z1075,(R u43 Z2232 43),Z3763,Z1075⟩,⟨Z1337,Z2513,Z3913,Z1337⟩⟩,⟨⟨(R u7 Z319 7),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z4083⟩,⟨(R u82 Z909 82),Z2041,Z3531,(R u82 Z909 82)⟩,⟨Z1129,(R u77 Z2309 77),Z3816,Z1129⟩,⟨(R (R Z1471 u13 13) u61 61),(R (R Z2615 u55 55) u59 59),Z3936,(R (R Z1471 u13 13) u61 61)⟩⟩,⟨⟨Z497,Z1881,(R u60 Z3085 60),Z4106⟩,⟨(R u18 Z974 18),(R u43 Z2067 43),Z3613,(R u18 Z974 18)⟩,⟨(R u96 Z1213 96),Z2356,Z3860,(R u96 Z1213 96)⟩,⟨(R u96 Z1529 96),(R Z2697 u124 124),Z3958,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u98 (R u65 Z1692 65) 98),(R u62 Z2755 62),Z4010⟩,⟨(R u77 (R Z669 u73 73) 77),(R u98 Z1944 98),Z3327,Z4142⟩,⟨Z1046,(R u43 Z2171 43),Z3721,Z1046⟩,⟨Z1288,(R Z2459 u64 64),Z3886,Z1288⟩⟩,⟨⟨Z249,(R u43 Z1754 43),(R (R Z2884 u55 55) u64 64),Z4052⟩,⟨(R u18 (R u1 Z838 1) 18),Z2014,Z3439,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1087 18),(R u60 Z2240 60),Z3774,(R u18 Z1087 18)⟩,⟨(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2539,Z3920,(R (R u27 (R Z1367 u11 11) 27) u59 59)⟩⟩,⟨⟨(R u7 Z359 7),(R u98 Z1828 98),(R u123 Z2953 123),Z4088⟩,⟨(R u82 (R Z916 u66 66) 82),Z2045,Z3560,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,Z3828,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u77 Z1481 77),(R u123 Z2634 123),Z3943,(R u77 Z1481 77)⟩⟩,⟨⟨(R (R (R u75 (R Z562 u73 73) 75) u91 91) u107 107),Z1893,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4110⟩,⟨(R u82 Z997 82),Z2089,Z3635,(R u82 Z997 82)⟩,⟨Z1218,Z2368,Z3864,Z1218⟩,⟨(R u63 (R u27 Z1566 27) 63),Z2707,Z3986,(R u63 (R u27 Z1566 27) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3994⟩,⟨(R u75 Z599 75),Z1905,(R u62 Z3196 62),Z4127⟩,⟨(R u82 Z1008 82),(R u34 Z2119 34),Z3654,(R u82 Z1008 82)⟩,⟨(R u96 Z1228 96),(R u63 Z2385 63),Z3875,(R u96 Z1228 96)⟩⟩,⟨⟨Z160,(R u98 Z1731 98),Z2776,Z4021⟩,⟨Z716,(R u7 Z1965 7),Z3337,Z4148⟩,⟨Z1063,(R (R u43 (R Z2195 u11 11) 43) u59 59),Z3738,Z1063⟩,⟨(R u82 Z1316 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3902,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1778,(R (R Z2907 u119 119) u128 128),Z4058⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,Z3488,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1108 82),(R (R Z2273 u107 107) u124 124),Z3792,(R u82 Z1108 82)⟩,⟨(R u60 Z1414 60),(R u34 (R u18 Z2561 18) 34),Z3927,(R u60 Z1414 60)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1852,(R u62 Z2972 62),Z4094⟩,⟨(R u27 Z935 27),Z2054,Z3589,(R u27 Z935 27)⟩,⟨Z1186,(R u62 Z2337 62),Z3833,Z1186⟩,⟨(R u62 Z1509 62),(R u60 Z2655 60),Z3951,(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2747 u119 119) u125 125),Z4000⟩,⟨(R u79 (R u77 Z646 77) 79),(R u34 Z1917 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4133⟩,⟨Z1023,(R u98 Z2154 98),Z3683,Z1023⟩,⟨(R u27 Z1239 27),(R u63 Z2396 63),Z3879,(R u27 Z1239 27)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1737 98),(R Z2805 u126 126),Z4026⟩,⟨Z792,(R (R Z2005 u111 111) u119 119),Z3353,Z4158⟩,⟨Z1070,(R u60 (R u43 Z2229 43) 60),Z3759,Z1070⟩,⟨(R u82 Z1329 82),Z2499,Z3909,(R u82 Z1329 82)⟩⟩,⟨⟨(R u7 Z307 7),Z1799,Z2912,Z4062⟩,⟨(R u82 Z903 82),Z2031,Z3496,(R u82 Z903 82)⟩,⟨(R u82 Z1119 82),(R (R Z2299 u13 13) u61 61),Z3803,(R u82 Z1119 82)⟩,⟨Z1447,(R u98 (R u82 Z2587 82) 98),Z3933,Z1447⟩⟩,⟨⟨Z471,Z1868,(R (R Z3017 u124 124) u126 126),Z4098⟩,⟨Z962,Z2063,Z3596,Z962⟩,⟨(R u96 Z1210 96),(R u62 Z2345 62),Z3854,(R u96 Z1210 96)⟩,⟨(R Z1521 u32 32),(R u60 Z2667 60),Z3955,(R Z1521 u32 32)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125),Z4006⟩,⟨(R u79 (R u77 Z659 77) 79),(R u98 Z1937 98),Z3318,Z4137⟩,⟨Z1038,(R u98 Z2161 98),Z3716,Z1038⟩,⟨Z1268,Z2450,Z3883,Z1268⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u98 (R Z1745 u66 66) 98),(R (R Z2880 u55 55) u64 64),Z4030⟩,⟨Z830,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3415,Z830⟩,⟨Z1076,(R u60 (R u43 Z2233 43) 60),Z3764,Z1076⟩,⟨(R u27 Z1346 27),Z2525,Z3914,(R u27 Z1346 27)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1824,(R (R Z2938 u59 59) u61 61),Z4084⟩,⟨(R u82 Z910 82),Z2042,Z3539,(R u82 Z910 82)⟩,⟨(R u7 Z1141 7),(R u77 Z2311 77),Z3823,(R u7 Z1141 7)⟩,⟨(R (R Z1473 u13 13) u61 61),(R (R Z2616 u55 55) u59 59),Z3937,(R (R Z1473 u13 13) u61 61)⟩⟩,⟨⟨Z498,Z1882,(R u60 Z3086 60),Z4107⟩,⟨(R u18 Z981 18),(R u43 Z2076 43),Z3620,(R u18 Z981 18)⟩,⟨Z1214,Z2357,Z3861,Z1214⟩,⟨(R u96 Z1538 96),(R Z2699 u124 124),Z3981,(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1694 65) 98),(R u62 Z2762 62),Z4011⟩,⟨Z671,(R u98 Z1948 98),Z3328,Z4143⟩,⟨Z1051,(R u43 Z2172 43),Z3722,Z1051⟩,⟨(R u18 Z1290 18),(R Z2460 u64 64),Z3895,(R u18 Z1290 18)⟩⟩,⟨⟨Z261,(R u43 Z1763 43),Z2898,Z4053⟩,⟨(R u18 (R u1 Z840 1) 18),Z2016,Z3451,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),(R u60 Z2242 60),Z3784,(R u18 Z1094 18)⟩,⟨Z1394,Z2541,Z3921,Z1394⟩⟩,⟨⟨(R u7 Z360 7),(R u98 Z1836 98),(R Z2963 u125 125),Z4090⟩,⟨Z917,Z2046,Z3572,Z917⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2331,Z3829,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u77 Z1490 77),(R u123 Z2640 123),Z3945,(R u77 Z1490 77)⟩⟩,⟨⟨Z565,Z1894,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4111⟩,⟨(R u82 Z998 82),Z2096,Z3637,(R u82 Z998 82)⟩,⟨(R u96 Z1222 96),Z2370,Z3866,(R u96 Z1222 96)⟩,⟨(R u63 Z1568 63),Z2710,Z3990,(R u63 Z1568 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2732,Z3997⟩,⟨(R u75 Z600 75),(R u34 Z1906 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4128⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3661,(R u82 Z1009 82)⟩,⟨Z1231,(R u63 (R u43 Z2388 43) 63),Z3876,Z1231⟩⟩,⟨⟨(R Z164 u2 2),(R u98 Z1732 98),Z2782,Z4022⟩,⟨(R Z723 u80 80),(R u7 Z1971 7),Z3339,Z4153⟩,⟨Z1064,(R (R u43 (R Z2196 u11 11) 43) u59 59),Z3739,Z1064⟩,⟨(R u82 Z1319 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3905,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1779,(R (R Z2909 u119 119) u128 128),Z4059⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,Z3489,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1109 82),(R (R Z2274 u107 107) u124 124),Z3794,(R u82 Z1109 82)⟩,⟨(R u96 Z1432 96),(R u98 (R u82 Z2577 82) 98),Z3928,(R u96 Z1432 96)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1854,(R u62 (R u60 Z2977 60) 62),Z4095⟩,⟨(R u27 Z937 27),Z2055,Z3591,(R u27 Z937 27)⟩,⟨Z1189,(R u62 Z2339 62),Z3835,Z1189⟩,⟨(R u62 Z1510 62),(R u60 Z2656 60),Z3952,(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨Z88,Z1659,(R (R Z2748 u119 119) u125 125),Z4002⟩,⟨(R u79 (R u77 Z647 77) 79),(R u34 Z1922 34),(R u63 Z3246 63),Z4134⟩,⟨Z1025,(R u98 Z2157 98),Z3684,Z1025⟩,⟨(R u27 Z1247 27),(R u63 (R u43 Z2399 43) 63),Z3880,(R u27 Z1247 27)⟩⟩,⟨⟨Z194,(R u98 Z1739 98),Z2859,Z4027⟩,⟨Z795,(R (R Z2006 u71 71) u111 111),Z3384,Z4159⟩,⟨Z1072,(R u43 Z2230 43),Z3760,Z1072⟩,⟨(R u82 Z1331 82),Z2511,Z3911,(R u82 Z1331 82)⟩⟩,⟨⟨(R u7 Z310 7),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z4079⟩,⟨(R u82 Z906 82),Z2039,Z3500,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),(R (R Z2300 u13 13) u61 61),Z3806,(R u82 Z1120 82)⟩,⟨(R Z1469 u61 61),Z2594,Z3934,(R Z1469 u61 61)⟩⟩,⟨⟨Z472,Z1875,(R u127 (R u123 Z3055 123) 127),Z4104⟩,⟨(R Z967 u91 91),Z2064,Z3601,(R Z967 u91 91)⟩,⟨Z1211,(R u62 Z2348 62),Z3858,Z1211⟩,⟨(R u96 Z1527 96),Z2670,Z3956,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z4007⟩,⟨(R u79 (R u77 Z660 77) 79),(R u98 Z1942 98),Z3319,Z4138⟩,⟨Z1043,(R u98 Z2163 98),Z3718,Z1043⟩,⟨(R (R Z1282 u73 73) u91 91),(R Z2456 u64 64),Z3884,(R (R Z1282 u73 73) u91 91)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1746,(R (R Z2881 u55 55) u64 64),Z4031⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3432,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1077 18),(R u60 Z2235 60),Z3765,(R u18 Z1077 18)⟩,⟨(R (R u27 (R Z1364 u11 11) 27) u59 59),Z2537,Z3915,(R (R u27 (R Z1364 u11 11) 27) u59 59)⟩⟩,⟨⟨Z353,(R u98 Z1826 98),(R u123 Z2940 123),Z4085⟩,⟨(R u82 Z912 82),Z2043,Z3540,(R u82 Z912 82)⟩,⟨(R Z1151 u55 55),(R u77 Z2320 77),Z3826,(R Z1151 u55 55)⟩,⟨Z1478,(R (R Z2619 u55 55) u59 59),Z3941,Z1478⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1886,(R u60 Z3087 60),Z4108⟩,⟨(R u18 Z985 18),(R u43 Z2077 43),Z3632,(R u18 Z985 18)⟩,⟨(R u96 Z1216 96),Z2359,Z3862,(R u96 Z1216 96)⟩,⟨(R u96 Z1540 96),Z2700,Z3982,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨Z146,(R u98 (R u65 Z1695 65) 98),(R u62 Z2767 62),Z4012⟩,⟨(R Z694 u13 13),(R u98 Z1950 98),Z3331,Z4144⟩,⟨Z1052,(R u43 Z2175 43),Z3733,Z1052⟩,⟨(R u18 Z1293 18),(R Z2461 u64 64),Z3896,(R u18 Z1293 18)⟩⟩,⟨⟨Z275,(R u43 Z1764 43),Z2901,Z4055⟩,⟨(R u82 (R u65 Z859 65) 82),Z2017,Z3454,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1100,Z2262,Z3787,Z1100⟩,⟨(R u60 (R u27 Z1398 27) 60),(R u34 (R u18 Z2551 18) 34),Z3922,(R u60 (R u27 Z1398 27) 60)⟩⟩,⟨⟨(R u7 Z361 7),(R u98 Z1837 98),Z2965,Z4091⟩,⟨(R u27 Z922 27),Z2047,Z3574,(R u27 Z922 27)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u62 Z2332 62),Z3830,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2643 u119 119),Z3947,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z588 u11 11),Z1900,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4124⟩,⟨(R u82 Z999 82),(R (R Z2112 u73 73) u107 107),Z3639,(R u82 Z999 82)⟩,⟨(R u96 Z1223 96),(R Z2376 u126 126),Z3868,(R u96 Z1223 96)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R Z2721 u55 55) u61 61),Z3991,(R u63 (R u27 Z1571 27) 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
