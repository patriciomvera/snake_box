import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32438747488267) (lf 120410953375891) (lf 3309941)) (node (lf 5301723147) (lf 3825639475) (lf 50583642456090) (lf 14631067738)) (node (lf 101715094462613) (lf 12550758555) (lf 132506789404841) (lf 15369617486)) (node (lf 2214830097) (lf 7047159881) (lf 66528238829624) (lf 2214830097))) (node (node (lf 4764917767) (lf 4094042157) (lf 16443482325) (lf 126453501706256)) (node (lf 720655664502898824) (lf 31339772796951) (lf 761885) (lf 119858445107246)) (node (lf 1946378251) (lf 1540280) (lf 893005) (lf 133055537627226)) (node (lf 10773348927599370633250) (lf 927853687049044106) (lf 7248511036) (lf 10773348927599370633250))) (node (node (lf 1138699) (lf 96218744414351) (lf 118761685926038) (lf 15369175064)) (node (lf 10403111059) (lf 1515577) (lf 827491) (lf 131953610063926)) (node (lf 981886983818403978) (lf 1679561) (lf 64329148555347) (lf 981886983818403978)) (node (lf 56628540203047) (lf 5302181903) (lf 3309867) (lf 56628540203047))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 136903762043093) (lf 131951865233436)) (node (lf 1677910023) (lf 16711622837) (lf 127558852821190) (lf 14362894422)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 66528306159701) (lf 8117414157133615890572)) (node (lf 1384489) (lf 598033) (lf 3211591) (lf 1384489)))) (node (node (node (lf 1597575) (lf 90067113590792198824411146) (lf 8929206032956583854226) (lf 83572547584016)) (node (lf 81605370723237347941498886) (lf 7852204085) (lf 14698569931) (lf 16107044899)) (node (lf 119307280490633) (lf 4094124077) (lf 136905372803241) (lf 136353267253326)) (node (lf 10805813393) (lf 15638143177) (lf 136905574121688) (lf 10805813393))) (node (node (lf 13355786375) (lf 12684992653) (lf 1761367) (lf 85772107743256)) (node (lf 87970662170760) (lf 30790016974870) (lf 121510666338460) (lf 131953073193006)) (node (lf 3959644179) (lf 1597507) (lf 132507057627309) (lf 16107044965)) (node (lf 1417385) (lf 6241755211) (lf 3227907) (lf 1417385))) (node (node (lf 2885902347) (lf 11745443982) (lf 5973401685) (lf 136349643374616)) (node (lf 14161240211) (lf 11511025036863824265240) (lf 1876195) (lf 113262180548666)) (node (lf 103914654638235) (lf 1026937276964864194) (lf 63779392733234) (lf 103914654638235)) (node (lf 88859811120682653817520134) (lf 13893189830) (lf 3309875) (lf 88859811120682653817520134))) (node (node (lf 95118293049483) (lf 92487031301390908245950482) (lf 136903762043033) (lf 11678277678)) (node (lf 5838659603) (lf 9150418326558640242840) (lf 1908841) (lf 1876163)) (node (lf 1812127759) (lf 118211393151111) (lf 8121131093) (lf 1812127759)) (node (lf 3825606697) (lf 63227757764691) (lf 3162451) (lf 3825606697)))) (node (node (node (lf 1335443) (lf 837765199746654370) (lf 7852466261) (lf 100065222246416)) (node (lf 113809185431687) (lf 12148170901) (lf 6241869901) (lf 16643981347)) (node (lf 6789122479188201341064) (lf 12685107357) (lf 7315480619) (lf 126458199326806)) (node (lf 352291) (lf 1663051) (lf 1990875) (lf 352291))) (node (node (lf 11208417415) (lf 26941189349415) (lf 48384350765078) (lf 100065759117336)) (node (lf 3422740499) (lf 101717107957911) (lf 761889) (lf 12214362166)) (node (lf 6107389979) (lf 811075) (lf 7584161841) (lf 16643981413)) (node (lf 1876141) (lf 15906480331) (lf 3244303) (lf 1876141))) (node (node (lf 10403029131) (lf 62125695688745) (lf 5973401625) (lf 100066027552796)) (node (lf 117108257235091) (lf 136901614297269) (lf 1892455) (lf 15369453626)) (node (lf 103914386137229) (lf 56630687899719) (lf 16443662547) (lf 103914386137229)) (node (lf 100617059360903) (lf 113813011087502) (lf 3350935) (lf 100617059360903))) (node (node (lf 112711552966797) (lf 102816485367955) (lf 977398781112287384) (lf 12483584058)) (node (lf 118207768879251) (lf 32439015923739) (lf 66527500755017) (lf 16107724912)) (node (lf 1745010702) (lf 8486430125394151096454) (lf 136905641074869) (lf 1745010702)) (node (lf 11342766217) (lf 63227757748243) (lf 3162467) (lf 11342766217)))) (node (node (node (lf 1543626759) (lf 1417261) (lf 14295916693) (lf 113259361976336)) (node (lf 783705509597364358) (lf 16443187381) (lf 6241869901) (lf 11677491246)) (node (lf 7969822190145161576584) (lf 12684992669) (lf 6577274922) (lf 14630559834)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 7852630109) (lf 1400995))) (node (node (lf 84122371432583) (lf 26391433527334) (lf 119311441748119) (lf 113259898847256)) (node (lf 5570453523) (lf 101167352135846) (lf 7718363235) (lf 119858981978166)) (node (lf 120407060603019) (lf 1859779) (lf 1974508) (lf 136354877866086)) (node (lf 30239724216359) (lf 1062970472097464460) (lf 3211559) (lf 30239724216359))) (node (node (lf 13624270987) (lf 32439284441139) (lf 5973385241) (lf 117658213859356)) (node (lf 954862087250813074) (lf 101717107875993) (lf 56631426072614) (lf 136351925076026)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 16309182643) (lf 8117288054694580748428)) (node (lf 6715398561535624495238) (lf 647185) (lf 3260741) (lf 6715398561535624495238))) (node (node (lf 1140973575) (lf 6863008549520194945170) (lf 1794139) (lf 13825761358)) (node (lf 118209782145159) (lf 32438948806682) (lf 108807456308923179341512744) (lf 16644595832)) (node (lf 270365) (lf 5973286983) (lf 2039929) (lf 270365)) (node (lf 1400875) (lf 102158438020455122562727954) (lf 3211625) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 3959808043) (lf 133605092909203) (lf 3252619)) (node (lf 3154239495) (lf 4094074931) (lf 50583642390554) (lf 1335397)) (node (lf 119307817394327) (lf 846779546229620890) (lf 136904835915977) (lf 126457662455886)) (node (lf 2214797329) (lf 14564270279) (lf 66527433523256) (lf 2214797329))) (node (node (lf 4765048839) (lf 7315267629) (lf 14832803989) (lf 131951059927056)) (node (lf 720655664502898824) (lf 31339772698647) (lf 121510733455517) (lf 11677769774)) (node (lf 3959660571) (lf 12617973920) (lf 892973) (lf 136354072559706)) (node (lf 1384611) (lf 981896882577490058) (lf 3162371) (lf 1384611))) (node (node (lf 1812062219) (lf 96218677297294) (lf 118761685827734) (lf 126454038577176)) (node (lf 12013723795) (lf 66524279136309) (lf 860261) (lf 133053121708086)) (node (lf 981886983751221386) (lf 1745097) (lf 64329148424243) (lf 981886983751221386)) (node (lf 56628003266567) (lf 43435743043599) (lf 3178801) (lf 56628003266567))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 119311441764505) (lf 133051376877596)) (node (lf 3691192343) (lf 12416524441) (lf 127558852821158) (lf 14630469699)) (node (lf 2214813719) (lf 127008023060679) (lf 66528306159669) (lf 2214813719)) (node (lf 3288670247) (lf 925713) (lf 3342663) (lf 3288670247)))) (node (node (node (lf 1204363) (lf 102816082665643) (lf 5973385299) (lf 85771570872336)) (node (lf 96216999387275) (lf 7852236853) (lf 990912328639266970) (lf 16107462768)) (node (lf 101715631349897) (lf 4094124061) (lf 8855486620552901755048) (lf 119861129461846)) (node (lf 10805780625) (lf 14564270217) (lf 136905574121656) (lf 10805780625))) (node (node (lf 10134610055) (lf 15906349229) (lf 48934106587207) (lf 10200834072)) (node (lf 87970662154376) (lf 30790016876566) (lf 121510666272924) (lf 133052584837166)) (node (lf 6107127827) (lf 581699) (lf 131957302001836) (lf 16108003440)) (node (lf 1482921) (lf 7315497035) (lf 3260675) (lf 1482921))) (node (node (lf 5033385995) (lf 11745411214) (lf 66526426882133) (lf 10469269532)) (node (lf 14161436819) (lf 11511308765289616048152) (lf 1908965) (lf 117660227125306)) (node (lf 103914386186389) (lf 1630279) (lf 63779392602162) (lf 103914386186389)) (node (lf 100617059377319) (lf 113813011087502) (lf 3178809) (lf 100617059377319))) (node (node (lf 112710479093899) (lf 92487031319405306755432466) (lf 136903762026649) (lf 12214255651)) (node (lf 3691175943) (lf 1531963) (lf 66528037642343) (lf 15435874371)) (node (lf 2147696662) (lf 127007486173319) (lf 8121131061) (lf 2147696662)) (node (lf 7046832169) (lf 63228026200147) (lf 3277139) (lf 7046832169)))) (node (node (node (lf 1597587) (lf 783720904639398026) (lf 7852499029) (lf 102264245534736)) (node (lf 113811198713999) (lf 16443154611) (lf 761947) (lf 16644333688)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 7248560202) (lf 131955757547606)) (node (lf 417827) (lf 6107537483) (lf 1990843) (lf 417827))) (node (node (lf 13355901063) (lf 26941189349391) (lf 48384350666774) (lf 102264782405656)) (node (lf 5570224147) (lf 101717107859607) (lf 729121) (lf 13087719478)) (node (lf 102814874558611) (lf 1630403) (lf 62129655578672) (lf 16644874360)) (node (lf 1876149) (lf 15906611405) (lf 3178789) (lf 1876149))) (node (node (lf 11476770955) (lf 62125695688721) (lf 66526426882121) (lf 102265050841116)) (node (lf 99516339626131) (lf 12416639145) (lf 57181517660230) (lf 126456320278586)) (node (lf 121508719730837) (lf 56630687948871) (lf 16443662515) (lf 121508719730837)) (node (lf 127005875364007) (lf 647245) (lf 3178821) (lf 127005875364007))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 1117012018962530456) (lf 1335363)) (node (lf 118207768879239) (lf 32989308665898) (lf 66527500754985) (lf 16241279043)) (node (lf 1318945) (lf 8486466154191170060422) (lf 1117027414004498612) (lf 1318945)) (node (lf 15637749927) (lf 63228026183699) (lf 3309923) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 3288703019) (lf 14832836821) (lf 117657408552976)) (node (lf 927820697673220230) (lf 12685058197) (lf 6241869853) (lf 13087653934)) (node (lf 7969822190145161560200) (lf 851282596235411612) (lf 1941613) (lf 15369715802)) (node (lf 1466531) (lf 120410416455883) (lf 7785513052) (lf 1466531))) (node (node (lf 92919001391241) (lf 26391433527310) (lf 119311441649815) (lf 117657945423896)) (node (lf 10134659219) (lf 101167352135830) (lf 106994141352965631956762658) (lf 12214640694)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 1974504) (lf 133057014022256)) (node (lf 56628003282983) (lf 1695823) (lf 3309863) (lf 56628003282983))) (node (node (lf 11476885643) (lf 63225610018867) (lf 8120901705) (lf 119857237147676)) (node (lf 954862087519248530) (lf 136901614297257) (lf 128108608643239) (lf 13825065027)) (node (lf 8117414157133615939732) (lf 98530627489893313900199942) (lf 1099011914909499570) (lf 8117414157133615939732)) (node (lf 8486322024707362447522) (lf 925773) (lf 3293509) (lf 8486322024707362447522))) (node (node (lf 3154255887) (lf 8929043885775664726162) (lf 51133398278171) (lf 14362001443)) (node (lf 819738705199775878) (lf 12685107379) (lf 108807751488355205353373736) (lf 117661569302606)) (node (lf 270361) (lf 7047028807) (lf 66528306077785) (lf 270361)) (node (lf 32438747504683) (lf 120410953392339) (lf 3309929) (lf 32438747504683))))) (node (node (node (node (lf 1204359) (lf 3154468875) (lf 8043744303020015894674) (lf 3187075)) (node (lf 5301723143) (lf 7852171315) (lf 50033282596890) (lf 15435874339)) (node (lf 101715094462601) (lf 1548349) (lf 136904835915945) (lf 131955220676686)) (node (lf 88521223381137) (lf 15638012103) (lf 136905641238745) (lf 88521223381137))) (node (node (lf 10134560903) (lf 12684992683) (lf 16443416725) (lf 133050571571216)) (node (lf 79724123619464) (lf 30239992635415) (lf 121510733389981) (lf 15369355310)) (node (lf 6107144219) (lf 1540256) (lf 7584194637) (lf 15435874405)) (node (lf 1417379) (lf 1679437) (lf 3187075) (lf 1417379))) (node (node (lf 2885804043) (lf 11745444006) (lf 118211594469526) (lf 131951596797976)) (node (lf 14161207443) (lf 66524279136297) (lf 893029) (lf 136351656640566)) (node (lf 1286173) (lf 1745101) (lf 63228563054643) (lf 1286173)) (node (lf 56628540137479) (lf 43435675926542) (lf 3162419) (lf 56628540137479))) (node (node (lf 95117487743115) (lf 63225878437907) (lf 136903762043081) (lf 136349911810076)) (node (lf 5838675991) (lf 16711622825) (lf 127558852591782) (lf 14631329882)) (node (lf 2214813711) (lf 118210990497927) (lf 7852679253) (lf 2214813711)) (node (lf 3825541159) (lf 1728595) (lf 3162443) (lf 3825541159)))) (node (node (node (lf 1335435) (lf 96218878664843) (lf 6241820755) (lf 10939924496)) (node (lf 113809185431691) (lf 12416622771) (lf 1810525) (lf 16241279011)) (node (lf 119307817394313) (lf 12685107381) (lf 9150634525732254580904) (lf 14362124374)) (node (lf 88521156264080) (lf 15638012041) (lf 136905573990584) (lf 88521156264080))) (node (node (lf 11208351879) (lf 15906218125) (lf 48934106587159) (lf 10939990040)) (node (lf 1204243) (lf 30239925518358) (lf 761945) (lf 136351119769646)) (node (lf 3959644171) (lf 614467) (lf 130307430383788) (lf 16241279077)) (node (lf 1876137) (lf 761933) (lf 3293443) (lf 1876137))) (node (node (lf 5033517067) (lf 96218677297294) (lf 5973401673) (lf 10940022812)) (node (lf 7748434236364146507923) (lf 12416639157) (lf 1941733) (lf 119859250413626)) (node (lf 103914386186381) (lf 47834058006599) (lf 63228495937586) (lf 103914386186381)) (node (lf 127005338443943) (lf 13893189774) (lf 3211577) (lf 127005338443943))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 136903761928345) (lf 12215148598)) (node (lf 5838659591) (lf 33539064487979) (lf 62129454243913) (lf 15436636262)) (node (lf 2147696654) (lf 127008023044231) (lf 112434528969722038816768052) (lf 2147696654)) (node (lf 7046897705) (lf 63228026216531) (lf 3342675) (lf 7046897705)))) (node (node (node (lf 873787397950750854) (lf 837764100167843978) (lf 14564368595) (lf 9664225296)) (node (lf 113811198697611) (lf 12685090997) (lf 6241869853) (lf 100067235512366)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 7248560170) (lf 133055269191766)) (node (lf 811043) (lf 6107553867) (lf 1794235) (lf 811043))) (node (node (lf 13356032135) (lf 26941189316623) (lf 47834259308566) (lf 10201096216)) (node (lf 3422773267) (lf 100617327796375) (lf 6174736416) (lf 113261912113206)) (node (lf 120407060603027) (lf 1663171) (lf 16175169768) (lf 131956831289446)) (node (lf 1026919682631073954) (lf 14832738445) (lf 3195173) (lf 1026919682631073954))) (node (node (lf 10403045515) (lf 11216124826914660876304) (lf 66526426882073) (lf 13087506460)) (node (lf 99516339658901) (lf 12416639129) (lf 57181517660198) (lf 131953878499386)) (node (lf 121508719730829) (lf 47834057990151) (lf 16309313747) (lf 121508719730829)) (node (lf 127005338427527) (lf 647241) (lf 3195205) (lf 127005338427527))) (node (node (lf 1171471) (lf 133603213631667) (lf 1117012018962432152) (lf 1597603)) (node (lf 118209782161559) (lf 32989308665882) (lf 66528037642313) (lf 16241942642)) (node (lf 2214830105) (lf 1646665) (lf 1103514964915290292) (lf 2214830105)) (node (lf 15637881001) (lf 102157552558725185994768402) (lf 3342691) (lf 15637881001)))) (node (node (node (lf 4764852231) (lf 4094009387) (lf 16443449557) (lf 119856431841296)) (node (lf 927837190347636870) (lf 16443220149) (lf 761941) (lf 113261375242286)) (node (lf 1269787) (lf 12685090977) (lf 925805) (lf 126458467762266)) (node (lf 1859747) (lf 113813212455051) (lf 7785513020) (lf 1859747))) (node (node (lf 900812294115631238) (lf 26391433494542) (lf 118211661586583) (lf 119856968712216)) (node (lf 10403094675) (lf 101167352037526) (lf 1035953273856082082) (lf 15369420854)) (node (lf 120409073868939) (lf 1679555) (lf 16175169768) (lf 136355548954736)) (node (lf 56628540153895) (lf 5302214727) (lf 3162411) (lf 56628540153895))) (node (node (lf 13624369291) (lf 63225878454323) (lf 5973286937) (lf 15369207836)) (node (lf 1237015) (lf 136901614297241) (lf 128108608413863) (lf 13826023502)) (node (lf 8117414157133615939724) (lf 98531217785703672605851654) (lf 2007157) (lf 8117414157133615939724)) (node (lf 8486285992611741450374) (lf 630801) (lf 3342661) (lf 8486285992611741450374))) (node (node (lf 5301739535) (lf 8929061900174174208146) (lf 50033349713947) (lf 14362632278)) (node (lf 963870385950048390) (lf 12685107371) (lf 136905372803303) (lf 119860592590926)) (node (lf 270353) (lf 729161) (lf 66528238960728) (lf 270353)) (node (lf 3154485291) (lf 133605092925651) (lf 3342697) (lf 3154485291))))) (node (node (node (node (lf 1335431) (lf 3959775243) (lf 8929188018558074372242) (lf 3219847)) (node (lf 5301985295) (lf 4094107701) (lf 14832853203) (lf 15436374118)) (node (lf 101715094446217) (lf 4094124085) (lf 136905372803273) (lf 133054732320846)) (node (lf 10805813401) (lf 13490512009) (lf 136904835801273) (lf 10805813401))) (node (node (lf 11208302727) (lf 15906218155) (lf 9003002018649834406036) (lf 136349106503696)) (node (lf 87970662170764) (lf 30790016974886) (lf 121510666338508) (lf 126455514972206)) (node (lf 50031738724379) (lf 1507488) (lf 7584194605) (lf 15436914790)) (node (lf 1482915) (lf 630859) (lf 3195139) (lf 1482915))) (node (node (lf 5033287691) (lf 96218677297294) (lf 1777753) (lf 133051108442136)) (node (lf 12013756563) (lf 66524279136281) (lf 958565) (lf 13087752250)) (node (lf 51131384569883) (lf 1876181) (lf 63779392733266) (lf 51131384569883)) (node (lf 88859811084653856798556166) (lf 113813078204559) (lf 3277107) (lf 88859811084653856798556166))) (node (node (lf 112709673787531) (lf 92484965266054652776169490) (lf 119311441666201) (lf 11677319203)) (node (lf 3691175955) (lf 16711622809) (lf 127008761233574) (lf 1597541)) (node (lf 2214780943) (lf 127008023109831) (lf 7852679221) (lf 2214780943)) (node (lf 7046766631) (lf 50033618231379) (lf 3342667) (lf 7046766631)))) (node (node (node (lf 1597579) (lf 102816082649227) (lf 7852433491) (lf 95667175669776)) (node (lf 96216999387271) (lf 12685058227) (lf 6241869909) (lf 16241680498)) (node (lf 119309428072601) (lf 12685107373) (lf 9150666052578913616040) (lf 15369683030)) (node (lf 319523) (lf 1044953874296258696) (lf 136904768684216) (lf 319523))) (node (node (lf 13355835527) (lf 1433647) (lf 48384350765126) (lf 95667712540696)) (node (lf 1812127763) (lf 101717107957927) (lf 6241853473) (lf 102266795671606)) (node (lf 6107127819) (lf 680003) (lf 1974385) (lf 16242221170)) (node (lf 1482925) (lf 7315628109) (lf 3326211) (lf 1482925))) (node (node (lf 9597722763) (lf 62125695688749) (lf 8120901719) (lf 95667980976156)) (node (lf 86321931657363) (lf 101717107974297) (lf 2007269) (lf 12483076154)) (node (lf 103914654638221) (lf 56630151028807) (lf 16443662563) (lf 103914654638221)) (node (lf 127005875314855) (lf 13893157006) (lf 3309881) (lf 127005875314855))) (node (node (lf 112710479126669) (lf 133602945179827) (lf 1117012018962530504) (lf 12482723875)) (node (lf 5838921751) (lf 33539064422427) (lf 62129454243881) (lf 16107044931)) (node (lf 2147663886) (lf 7896134315035445444742) (lf 136905641320629) (lf 2147663886)) (node (lf 12416524455) (lf 50033618214931) (lf 3318163) (lf 12416524455)))) (node (node (node (lf 1105927) (lf 837765199679471754) (lf 16443416787) (lf 13087408144)) (node (lf 113811198697607) (lf 12416622741) (lf 6241869909) (lf 102266258800686)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 7248363562) (lf 136353804124246)) (node (lf 1368227) (lf 6107521035) (lf 16242131130) (lf 1368227))) (node (node (lf 7305658333200028598407) (lf 25841409253391) (lf 119311441748167) (lf 13087473688)) (node (lf 5570256915) (lf 828762948696850582) (lf 1859683) (lf 117659958689846)) (node (lf 102814874558603) (lf 1728707) (lf 16175169768) (lf 133056342933606)) (node (lf 1368103) (lf 15906480269) (lf 3309861) (lf 1368103))) (node (node (lf 11476787339) (lf 1466419) (lf 8120901717) (lf 113260167282716)) (node (lf 117108525703317) (lf 16711622839) (lf 57181517430822) (lf 133053390143546)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 16309313715) (lf 6936696433977169445004)) (node (lf 127005875298439) (lf 925775) (lf 3227973) (lf 127005875298439))) (node (node (lf 1140973579) (lf 133602945163411) (lf 1117012018828214424) (lf 13825064995)) (node (lf 118209782145171) (lf 32989308600346) (lf 66528037642281) (lf 16643981379)) (node (lf 2214830097) (lf 598087) (lf 1117027413064843444) (lf 2214830097)) (node (lf 15637749897) (lf 102158438002440724053245970) (lf 3178857) (lf 15637749897)))) (node (node (node (lf 2617434119) (lf 7315234859) (lf 14564368533) (lf 15369109520)) (node (lf 1187857) (lf 16443154581) (lf 761933) (lf 117659421818926)) (node (lf 1946378259) (lf 12617973920) (lf 7584194605) (lf 131956025983066)) (node (lf 434221) (lf 120410416439435) (lf 7785381948) (lf 434221))) (node (node (lf 900812294652502150) (lf 25841342136334) (lf 118761685926086) (lf 10201374744)) (node (lf 12013707411) (lf 100617260679318) (lf 1089996469384528034) (lf 126456051843126)) (node (lf 981886983818403986) (lf 1745091) (lf 1990771) (lf 136355683172466)) (node (lf 30239724199943) (lf 5302214671) (lf 3244331) (lf 30239724199943))) (node (node (lf 13624500363) (lf 32439284424723) (lf 8120901657) (lf 126454307012636)) (node (lf 1677910035) (lf 12416622745) (lf 127008828350631) (lf 14362001475)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 8121131123) (lf 8117414155484147122316)) (node (lf 8486322021408760414342) (lf 925769) (lf 3162439) (lf 8486322021408760414342))) (node (node (lf 3154239499) (lf 1482805) (lf 50583642456138) (lf 14630469667)) (node (lf 1253401) (lf 12550824107) (lf 132506789404873) (lf 13825253454)) (node (lf 2214830105) (lf 860233) (lf 66528238960696) (lf 2214830105)) (node (lf 3959791659) (lf 120410819158163) (lf 3285391) (lf 3959791659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0639e83d70e11 0x190a3a1c07b0475 0x1d1e275874588be 0x1d2639e845f0c89) (w 0xf323a5c13102d5 0x1d1439c474d8126 0x1d3e01583ce8e8b 0x15f2233c4670691)) (q (w 0x4c4369475189d6 0xf8c31047538e3a 0x17bc2db47558e6a 0x1d5e19d81a10bb6) (w 0xf223acc43d0791 0xd9c1e4475b8696 0x1d7e0f9850e8ebb 0xd223b0c059079d))) (q (q (w 0x1541e6439d873a 0x1d960e082388ec7 0x1cf43b3c3e30c4d 0x1dae1a583ce8ed3) (w 0x37415d476d80ea 0x1dc6098816c8edf 0x1c723b9c2030475 0x17123bac70b06ce)) (q (w 0x137428645c58c0a 0xa642bb4777870a 0x15ac183859c8ef3 0x94427b85328ef7) (w 0x9e013803e8efb 0x1dfe01a836303b9 0x5ba3c0c4eb0b05 0x1e160bd878381c6)))) (q (q (q (w 0x523c3c4690b1d 0x523c4c6e10cfa 0x52340c6e50d02 0x119a338c6c70ce2) (w 0x74c122446788c6 0x504005813e8f17 0x1acc3368014827f 0x19b60e982be8283)) (q (w 0x1e3635b844f0d89 0x6d23c7c4690b19 0x19f40da479183e6 0x174c19d467d8e1e) (w 0x133c2b787908f27 0x1e460cb858d0b1e 0x1e560cb819b057d 0x1e5e19983370889))) (q (q (w 0x1c423ccc367079d 0x36a3cdc71309fa 0x54e14d842302a6 0xf3c1e480590131) (w 0xa6e19983728133 0x1c7205dc0bb02a5 0x139a211c73707da 0x135a3cec3330672)) (q (w 0x1a6c00a479f89d6 0x1e5400a47a18cd2 0x19e400a47958f2e 0xa4406d46798dba) (w 0x254107824881b7 0x7760cb81dc8f47 0x197a3d2c1cb0495 0x162a3d3c6d30246))))) (q (q (q (q (w 0x14ea3d4c4cb099e 0x113c35647ab8712 0x13fc1c747ad8d3e 0x1ebe1b583ce871f) (w 0x160c3d8c4e90a75 0x1ed610182f68f67 0x6bc17447b78616 0x146c29c47b98352)) (q (w 0x1ef628d85368f77 0xf3a3dfc1f50a75 0x25c1e747c186d2 0xde1b480368f87) (w 0xf223e2c3e30c39 0x1c4a3e3c333066a 0x133429647c987c6 0x1f3601983ce8f97))) (q (q (w 0x16cc3e7c6050b45 0x8143e8c1a10002 0x13a42bf47d383fa 0x1f5e101823e8fab) (w 0x168e2d285a30001 0x76a2d2c39f0799 0xc6c19041db832e 0x1ab23ecc1a90356)) (q (w 0x167a3edc6d90406 0x70426c47dd8abe 0x1f86250859a8fbf 0x19123f1c3e30e09) (w 0x1f2430d47e587c6 0x1f9e1f1861a8f93 0x9223f4c35f0791 0x98417a47eb844a)))) (q (q (q (w 0x1fbe16983208fdb 0x17a23f8c4b90a31 0x1fce2e985e98c0a 0x174c2f2c6050bc9) (w 0x16823fac33b0732 0xd9c1e847f78a3a 0xc401a84448ff3 0x1ff61b484448ff7)) (q (w 0x16242c782990ae9 0x1ffe22a85808533 0xe6c1e548018abe 0x16340fa850a9007) (w 0x7bc0ee48058b12 0x52403c2bf0576 0xc92316c6370c5a 0x174a404c327052a))) (q (q (w 0x174e19d80010f9e 0x1f3e12c825f0fa1 0x162a0d1c1a30029 0xaac26a82c109d2) (w 0x12f626484bc9017 0x12a625483450955 0x1602255c0e502d5 0x124c23f480d8abe)) (q (w 0x14b61d9852c901f 0x204628c82f10a99 0xfa409c51d0a25 0x14ea40ac029070e) (w 0x61c191481789fa 0x206e09884829033 0x20761f783e70ba5 0x207e1ca81250905)))))) (q (q (q (q (q (w 0x1eac29b85290691 0x208e091816a9043 0x120a412c3670889 0xb404c48278926) (w 0x1743b14829879e 0x1d8e1eb86a880bb 0x20ae2ee83d50675 0x12d2416c17b0c5d)) (q (w 0x124c25a482f8942 0x20ce18888189063 0x10ca2eec5dd0675 0x13ac269483581de) (w 0x110241cc6a9106f 0xf22019c43f0066 0xc9a41dc3cd005e 0xdc421f483d8582))) (q (q (w 0x20ec1b9483f8066 0xc40ee43738792 0x5aa420c2b90576 0xb4c15c484381de) (w 0x138c0f7858e908b 0x175c19d48478a0a 0x138c01a836e8baf 0xdac273484989c2)) (q (w 0x13843af84e686d7 0x212e27e85888ebf 0x19a400a80f11059 0x7cc28546698d36) (w 0x111407a8476909b 0x176c19d484f887e 0x13640f384fa8bb7 0x3c431741e789a6)))) (q (q (q (w 0x2146223845f0882 0xaa23f9c7f30675 0x1d44354485381de 0x20e641c86a690ab) (w 0x15f242ac8550d4d 0xd9c21f485789d2 0x216e16b858c90b3 0x36a013c1f1004d)) (q (w 0x67425e40db817e 0x9f60cd827c83e3 0x10120ecc19703b1 0x133c2ba4405866e) (w 0x12fe0ce84be897b 0x9ea1b7c33306dd 0xcdc204427b8336 0x8460cc82108813))) (q (q (w 0x84a10ac1990429 0xcdc20342138332 0x77e0cb81de880f 0xdc22bac4cb0eed) (w 0x133c2b943718666 0x9e60cd82788ae7 0x15da3bbc4cf0ef1 0x66410b4577899e)) (q (w 0xe8e19a83a2842f 0x142a1d0c3350741 0x132c287450b8996 0x14ae266852a8a1f) (w 0x1dfa286c4cb0a19 0x130c27c4779832e 0xe66196839889f3 0x15b227dc4c309f5))))) (q (q (q (q (w 0x64c135456d898e 0x9a60c9826884d7 0xfe2133c19304cd 0xcbc1fa43f9865e) (w 0xfde19783f687eb 0x722104c1910411 0x63c0e341c9831e 0xd76195835c838f)) (q (w 0x12ea1adc32b06b5 0xd841c744bb832a 0x1dfe0c887d2871f 0x23e9c32f1039) (w 0x16bc00045ad8b5a 0x169e2d380008b5f 0x22d4c5a90001 0x16cc0d040018b56))) (q (q (w 0x16ce2da81a08b57 0xcea0d0c5b70341 0x176419d45b58baa 0x16de30285f08677) (w 0x16f22eac6050bbd 0x181c2d345bd8c0a 0x16ce30385b28b4f 0x16a22dac6070b69)) (q (w 0x180c2eb45a98c06 0x62ff80008baf 0x16b219dc5ff0675 0x17bc2ed45ad8bde) (w 0x16be2e885ae8bb3 0x520cbc1970029 0x67400a41a7834e 0x6660cc8014833b)))) (q (q (q (w 0x520cdc19b0029 0x19cc00a41a5834a 0x176e34180148ba3 0x522efc6870029) (w 0x1a2c00a45ef8d1e 0x17fe32680148be3 0x52301c6930029 0x1c0da40158c1a)) (q (w 0x3600681b4800f 0x6d2008c0110369 0xcc425d41b58cea 0xce40f844bb8982) (w 0x12fe26484be83e3 0x6722bac1f30ae9 0xca42e8419d8672 0x174637385da8653))) (q (q (w 0x177a0dac6e90369 0x1bd42f745db8dda 0x17be37885f08bbf 0x180a2f8c6550bfd) (w 0x185c00a45ff8df2 0x114c22585d8802b 0x10d40b483c48897 0x143429d4603890a)) (q (w 0x181e3e581a90c0b 0x1c0cd460d8a72 0xe5423f4617801a 0x13c427987568c9b) (w 0x19ce17785168cab 0x172233ac4390575 0xe6c1b946838b5a 0x1a2e09288428d0f))))))) (q (q (q (q (q (q (w 0xf24347c0590745 0x204c3544693879e 0x3b407485ae8dcf 0xf32376c16f0dd3) (w 0xc64192481d8722 0x217e3fb86a890bb 0x101240fc49b103d 0x15c1094861818a)) (q (w 0xe543ae869c90c7 0x16bc2f648658722 0x21a62c886a090cf 0x1112435c04d0731) (w 0x146c2cd486d86da 0x21c6160832290df 0x166a439c7bb0b41 0x49c24048758a3a))) (q (q (w 0x21e6016819690ef 0x1e823b7c2570edd 0x1db4219487b80b2 0x149c29287568edb) (w 0x149e18283228a4b 0x5ba43ec30f0649 0x178c1ae487f81ca 0xf9422045e38b5e)) (q (w 0x49424d84809103 0x22161a584449107 0x11fa443c7f307ed 0x13e2444c42f077a) (w 0x222e2c0857d03da 0x1022446c3951035 0x223e221843f018a 0x22461b184ff09c1)))) (q (q (q (w 0x4bc1e280850b5d 0x199c34c843f0696 0xfcc1f283950906 0x115c1e985dd0c9a) (w 0x1a8c22387ad08b6 0x1ef2449c6ad0d32 0x15f42cd87bd89d2 0x1aa435688930abe)) (q (w 0x3d40ec489387ae 0x224e2498892912b 0xfda44bc36309c1 0x120c19d812b0bd6) (w 0x1a8c1ca864d07a6 0x116c22784570d32 0x166a44cc6ad1126 0xf4c443851b081e))) (q (q (w 0x193424180b707aa 0x10a434c86a3072a 0x224c1eb86a90a72 0x10cc00c83c49137) (w 0xd4c25d489d86aa 0x10c02483c50a32 0x1e4c2f9889d0b46 0x120c1ea83d30bb2)) (q (w 0x22241f783e7072a 0x1a8c44d88898d3e 0x226444986670d32 0x2cc1fc48938926) (w 0x222a1fcc42f0866 0xfe22fcc5b50bf2 0x62419243f98fe6 0x151c05c83f48fe7))))) (q (q (q (q (w 0xc5c00648998a92 0x22760c483269137 0x128432783d90c1e 0x1644355880d0582) (w 0x183e44986a10d5a 0x193e33480f31059 0x1e82334c0f910d9 0x3740b5486d8802)) (q (w 0xebc1d48512913f 0x183e256860e8753 0x157c450c7bb0b35 0xc92452c6ab1147) (w 0x164445248a782e6 0x1ab444986a10c1e 0x226405c88668c1f 0x15ec0e285470a92))) (q (q (w 0x1a5426984d90082 0xcc07a834b0f42 0x1a644288441087e 0x115c22784470cce) (w 0x168a019c45f0c5e 0x157c43a48518082 0x183e307876290cf 0x138a449c0db022d)) (q (w 0x110a452c4e7070a 0xa3c13d48a986da 0x3cc07887a09157 0x19ce3398482915b) (w 0x46a437c86f0a69 0x2ee19181190176 0x22be1a18363111d 0x220227fc4ff0a75)))) (q (q (q (w 0xf942a548b181ba 0x129425183489167 0x22de16b8320916b 0x122a45cc5990a25) (w 0xd40ec48bb886e 0x9f245ec4e309c2 0x22fe15f82bd051a 0x183c1eb88170d51)) (q (w 0xd8c23284429183 0x2316223858c9187 0xd22463c5070691 0x1382230c46508c2) (w 0x140c44b48c98a06 0x225e07c88a88a07 0x232e27083831091 0x11b6236846b0691))) (q (q (w 0x12d2466c2e7064d 0x141c14c48cf888e 0x12f42c648d18686 0x2356173832291a7) (w 0x10fa46bc2e70b1d 0xbb42ce486d90da 0x14d42a4851b0a2a 0xbb635585890aba)) (q (w 0x5bc0b583c31021 0x21443c943c38972 0x9941d283c30c9e 0x151c2a683490aca) (w 0x110c1f283fb01ba 0xd5c1a7869f087e 0x13a4269834b06a6 0x1654468869705da)))))) (q (q (q (q (q (w 0x1a6435186a50d36 0x1a9c25c860f0cce 0x2262132c6ab1182 0x79c1a983bd1172) (w 0x1e4c2fd85e905db 0xf541e9849d0bb2 0x18ba1dec4b9096a 0xef40b9817b119a)) (q (w 0x1d8c2978265088e 0x1a6435188c10d4e 0x1a84355860f0af2 0x16ac2de820884cb) (w 0xf0e13982be877b 0x12f22dec2d10b19 0x14842e94811853a 0x144c1ab834f0092))) (q (q (w 0x1a9c25c84d30a32 0xfcc413876309fa 0x1a64351864d07d6 0xe54355860f0cce) (w 0xd3e27482650926 0x214630784fd0ec5 0xd3c3b1c53d0ec5 0x1aac25c85130a36)) (q (w 0x9941ca88c10d4e 0xd3e2b785bc84cb 0x5aa2dec8471179 0x5ec418484781c6) (w 0x183c234862f1173 0x1a8c2498889088e 0x99429f86670d32 0x22261328869088e)))) (q (q (q (w 0x1574437c49310dd 0xf5c35484fd1096 0x20fa425c8890c1e 0xeec34d864d07ca) (w 0x124c425869f1112 0x183c1eb86a90a0e 0x166c28d8762907f 0x183c41f85890aba)) (q (w 0x174a3b1c4931112 0xf541e980430036 0x209c1e283e707de 0xd4c24983950c9a) (w 0x2144353835309ae 0x199c34c86a309d2 0x22242c4860e87cf 0x147443786a887df))) (q (q (w 0x124c1f7855d0b36 0x994434876307ce 0xf9e187832084cb 0x1a821f7c3910791) (w 0x111c234862f1172 0x10c40b184808c1f 0x1a7c3b1c3ed1062 0x1a8435584470c1e)) (q (w 0x18bc0bd84b48c1f 0x217a41fc44708d2 0xd2434384fd0a4e 0x1a9434d882d08d6) (w 0xe242c382650d3a 0x20fc22384b502e6 0xd9c270460f8c1e 0x162c4088322905b))))) (q (q (q (q (w 0x5ec317846b05ce 0x11ae22384b502e6 0x11aa3fac04d0fe9 0xe0c1b9446b8c1e) (w 0xe6c3ae43738792 0x204609888268c1f 0x1a9c41fc4b909a5 0xf243ae884b8696)) (q (w 0x2164425843e90a3 0xe44407884b87ca 0x1d43b8486990a2 0x99434e83cd10df) (w 0x994434869c9113 0x110a434c6ab09d2 0x1aa23a7c3690e9e 0x166c28d85350a3a))) (q (q (w 0x21a4460c5890aba 0xe44425847e90d3 0x11ac434484b90a2 0xd2c0b1843490d3) (w 0x13f40ee41638792 0x1d437648d18a12 0x199c34c83cd02c6 0xe4c2ee82650d3a)) (q (w 0x112422686990d46 0x120402583910ec6 0x58e35583ed08fe 0x1a7a3b1c2e70b19) (w 0xf220b1c86902c6 0xe6c4284869873e 0x140c416834909d2 0x1a7c42c83fb097e)))) (q (q (q (w 0x1a7435586a50d36 0xb742de450384ca 0x15743b142dd8b1e 0x13f4354851d0b36) (w 0x114416ec62f05ba 0x12d40bd82dc8b7b 0x1a6c28184bf0b7a 0x58e0b186a108d6)) (q (w 0x134c1cf834b10d9 0xb763a784b910a2 0xe4437387bb0a25 0x13a4269834b0792) (w 0x12e4132869d1182 0x11ac0b186a70d56 0x1d3c43d83ce82c7 0x1522235c3670eba))) (q (q (w 0xd72281c56704b6 0x16f6218842f0042 0xd9c23580c50885 0x193c221446b90b2) (w 0xd0c1af888e90db 0x23061b083c890f7 0x117c22188ad0c5d 0xf9423f48ad888e)) (q (w 0x7641a2884f11b3 0xe2402c802d0746 0x11ac3ae83cf10ca 0xd9c27381f302c6) (w 0x1a7434d84bf105a 0x2252427c6a104ca 0x22b4221862f0006 0x2092432c44708be)))))))) (q (q (q (q (q (q (q (w 0x1e840ec83fb01ee 0xe6c1cf802d0692 0x11ac3ae83cf0712 0x7cc1b386a50d36) (w 0x20b4273884f0f43 0x1a7434d84bf06ce 0xc142cf484f84ca 0x157c25a8173064a)) (q (w 0x157c42b48958d56 0x1eb444a48578a76 0x213e0b186ad109e 0x16d401185e106b5) (w 0xf7c1ed856109aa 0x1aa441c885509d6 0x1a9c13286990d46 0x193c1f284449073))) (q (q (w 0xf3c1c8805908fe 0x1ec4269464f8792 0x1a9c32788958696 0x1a7425a88390c9f) (w 0x1ab435384b904ca 0x13ac42548ad8852 0x1a9c132869d0d52 0x236e22386a10d56)) (q (w 0xf9423e889f0881 0x15ec28d85470a26 0x236c327884b0a72 0x1a7435088ad088e) (w 0x1ab435384b904ca 0x119c436464f8d56 0x1a6c1e4839b073e 0x22540bd862f0d4a)))) (q (q (q (w 0x99434e84b51072 0x10a435686a70972 0x151c2bd82dc9073 0x20e4223803307ca) (w 0x99434e864f08f2 0x1aac35686a70972 0x14cc10d85148067 0x17640f281a10a3e)) (q (w 0x15842b1858309aa 0x215427583df07b6 0x199c34c86a30d52 0x1eb442b86a70972) (w 0xce35586ad0066 0xca16ec5b50bc1 0x1352019c163109e 0x5ba0b1c4f3037a))) (q (q (w 0xb5c19141bd81de 0x1764300856c89e7 0x158e03a83ce8ac3 0x229a2b6c01d06b9) (w 0x217c2bdc831060a 0x180601985910d42 0x104614584110ac1 0xf7c2d0859b07b6)) (q (w 0x1684208859a8ac3 0x1a8c28e85608823 0x1aa4019853f0d32 0x11ac3d645618c02) (w 0x99434e84470af2 0x8400e816e88d7 0x17840f184d706b6 0x15ac2ec85b50342))))) (q (q (q (q (w 0x166c25983db0442 0x1a8c28e885f0a66 0x113c22d86670d32 0x1a9c275826508ae) (w 0x1584354860108d6 0x1d741d8853488d7 0x141c29d44b389fa 0x5f43b845618692)) (q (w 0x1d7434783ce8b6b 0xd14237460186ce 0xe44444464f8682 0x14e428d85a10ce6) (w 0x229c18288728ce7 0xd041af86928d1f 0x1a8434786728f5b 0x19ce2c985910d2e))) (q (q (w 0x9e2303c3b10c0d 0x14a429c468f851e 0x212e11583249073 0x4c4240484f8a72) (w 0x181e303853890ab 0x14ea42fc39107a1 0xd042c88693070a 0x11ac339803290db)) (q (w 0x11ae2e382668067 0xd9c41687a109cd 0x14541ef87f48b8f 0x1a6435184b90dce) (w 0x19ce354851d04ca 0x171e13285c70d39 0x15b6219856d02dd 0x4b428b804702d9)))) (q (q (q (w 0x1ba42b646e7840e 0xf7c2ee87930baa 0x1b9c24f849d095a 0x19cc35385c70d3e) (w 0x1a6435186a90a3a 0x127c24e82650cce 0x124c35085950d2e 0x13f4416456d8066)) (q (w 0x19ce44a83ce8b8f 0xf1e22283c70915 0x15342cc82f10a29 0x4741e383e50a8e) (w 0x1d40b7816d01ba 0x171c35384b90ce6 0x15b42ca8697091a 0xcc24986a1097e))) (q (q (w 0x99434e86ab0d36 0x1b9c1cc85128d53 0x17e428d85e50972 0x13a41bf85350f26) (w 0x1ab42af852f0afa 0x1a6435186a90dcf 0x165434b849f093a 0x124c35084bf0ada)) (q (w 0x994355869b0066 0x5bc03a86728d53 0xa6427488508dd3 0x37422083fb0912) (w 0x171c35384b90dd2 0x1aac34d84bf0d4a 0x219214cc2650d3a 0xd9c41684e70a02)))))) (q (q (q (q (q (w 0x1a9c25c88988d4b 0x116c3c985e90d4a 0x111c14c86ad0abe 0x1a64351869f0d52) (w 0x99434e849f093a 0x124c35084bf0ada 0xa66355869b0066 0xddc352c37f09a5)) (q (w 0x3a409685af0bba 0x1d40b7816d01da 0x205c35384b90ce6 0x1a7433386990d46) (w 0x1a8c37386ab04ca 0x99424f849d0d32 0x12fc2b685950d2e 0x1a6c01984930d42))) (q (q (w 0xcc25686ab0532 0xcc24986a10b22 0xa6620a840884cb 0xd9c22180c510b1) (w 0x13841c4875e8813 0x199e1b088c88adb 0xce01984b104c9 0x10ba132c3ed0861)) (q (w 0x3740b7469787da 0xd9c41484e68d33 0x1a7627e84e08d37 0x12f2350c2e50b1d) (w 0x1a9e2c586a3883a 0x1492354c29d0b15 0xae2356c56b0ad2 0x3140cb46e785f6)))) (q (q (q (w 0xf6435a46e98062 0x1fd61f186108f43 0x1842428c3d70d69 0xc2c2d047a18f42) (w 0x22260fc824890cb 0x1b0244ac8510d81 0x4b42d747f58fea 0x4bc2d6489f8252)) (q (w 0x340a048ad8256 0x151a464c6bd0022 0x1c46448db8abe 0x218620a88609193) (w 0x11ce239834308e9 0xc9a23ac6bd1191 0xb7c19148c985c6 0x4cc0ad48dd862e))) (q (q (w 0x238618b832291bf 0x238e18c831708e9 0x58246fc0d311bd 0x77a05ec15d017a) (w 0x73412248e583e6 0xb7c171847491cf 0x23ae092816c91d3 0x1522476c39b0791)) (q (w 0x1ba422148ef84c2 0xa6422148f1887e 0x23d6061819a91e7 0xdc247bc5230b39) (w 0x111422083718706 0x23ee0e982bc91f3 0x23f60cc81970499 0x138427381f303b1))))) (q (q (q (q (w 0x1ff420a844291ff 0x12dc28c490186d2 0x24161b384e69207 0x1112483c36711fd) (w 0x6ec3e848f391e6 0x94c30941bb8386 0x242e3d487329213 0xb7619582dd06b5)) (q (w 0x1c9a486c261054d 0x243e26484cb105a 0x1f42488c437079d 0x1caa3e8c3310982) (w 0xe1422145358a6a 0xbc1b849138712 0x139a1b8c4450882 0xf3a017c02d005e))) (q (q (w 0x15f248ac53b070a 0xc1c17949178f62 0x12e428a491984b2 0xa6a48ec2031237) (w 0x14742ce491f870a 0x248e1c1829a9243 0x1862492c4b90a91 0x5ba493c08700f6)) (q (w 0x70411e4929810e 0x24b641786609257 0x2aa497c0ef0861 0x48c32b493180de) (w 0x48c33049338d92 0xf5c37d49358daa 0x16b42e049378e26 0x1c2ef45c18412)))) (q (q (q (w 0x85249cc72f001a 0x24f6122893b844a 0x1b4400680070ce1 0x6640cb8244927f) (w 0x25060da800d000e 0x19e44a1c3d70bdd 0x1c041eb872a928b 0x91402a8878928f)) (q (w 0xf6430948798492 0x24fe008893e9293 0x252e181859304f5 0x9124a0c0111281) (w 0x89c29c494d85fa 0xdbe452836e929f 0x10124a8c1ef0489 0xf643f144058886))) (q (q (w 0x19841f1860a8fc7 0x25561eb871e92a7 0x117c31449578dfa 0x117c31e49598cca) (w 0x244c286495b8e46 0xe84245859692bb 0x257e24a86528743 0x188a4b0c5f50975)) (q (w 0xf6430e496387ae 0x259e1ec862692cb 0x25a624984a10cb5 0x1c1a4b5c3d90df9) (w 0x157c312496d8abe 0x23ce2c988f292df 0x252a4b8c3530d69 0x1afa4b9c3030186))))))) (q (q (q (q (q (q (w 0xf8c30449758972 0x25e6186832292ef 0x1ca4bdc3d90c71 0x258c30c4073876a) (w 0xb9419349638fc6 0x25fe2ca86b892fb 0x260601781d50495 0x260e2c984bf09c5)) (q (w 0x261601580310495 0x162c2c683891099 0xd0c426858e930f 0x26264c384bd083a) (w 0x254412580570429 0x14ea4c5c1ef0352 0xe54241498d8a12 0x7d41c4850e931f))) (q (q (w 0x80c28a45878b0e 0x264e28284e29323 0xae24cac2d707cd 0x12e426c499785ae) (w 0x1b6422a86329333 0x267601a88f09337 0x115631684550bfd 0x163a4cfc22b0a71)) (q (w 0x114432449a185ae 0x117c31d49a3889e 0x269e1698326934b 0x268e4d189a50e2d) (w 0x26a631c84510df5 0x25024d5c7950f11 0x9124d6c5390456 0x30c13e49af80ae)))) (q (q (q (w 0x92a4d8c2bd0572 0x1b9c4d849af935e 0x26ce0f9824a8dcf 0x26d61a083a30799) (w 0x18220bac175108d 0xc4419147e58fca 0xf24dbc2e7108f 0x110c08c8035070e)) (q (w 0x26ee04386b49373 0x26f62ee807f0b5d 0x1ba225fc339097d 0x10e443046e9866e) (w 0x14b6266852c90c3 0x23a2426c4cb1099 0x61c46e48e985aa 0x26fe0c588c891bb))) (q (q (w 0x26da4d2c44f1349 0xc4c46f49b7830e 0x185e008861691bf 0x221a3e8c1950fa1) (w 0x6442e04887865e 0x261e3d489868b83 0x1a1a410c1b11041 0x131429246878682)) (q (w 0x131626286ac8a4b 0x19520ddc18f0375 0x6d430b46558986 0x1ab6232887a8c2f) (w 0x222479c59511e5 0x24fa4e0c5a90b62 0x24ec121493f8da2 0x270e25c84d49277))))) (q (q (q (q (w 0x271601a84dd11c9 0x9144d782270429 0x27261668320938f 0x92a4e5c3410f95) (w 0x140ee49cd836e 0x133429b49cf84fa 0x271c29c49d18996 0x275601582bc93a7)) (q (w 0x261a4e5c9cb0a19 0x26d414d49d783a6 0x17e02f83cc93b3 0x21e24edc9d70579) (w 0x229428749dd80b6 0xf64384450f89c6 0x16cc2e682c8914b 0x173604983ce8b67))) (q (q (w 0x277e2c582930575 0x1cfa4f0c30b0fb9 0x17fa4f1c73709d6 0x1ccc003800d0022) (w 0xdbe1b784e693cb 0x1c524f3c3950909 0xe5428c49e98abe 0x27b6296853893d7)) (q (w 0xc824f7c1cb0571 0xe3401f49f1860a 0xc3c186894093e7 0x27de07a82ba93eb) (w 0x1cba4fcc3ed0a8d 0x24e24fdc7330abe 0x3400885ff0abe 0x6724fec9fb000e)))) (q (q (q (w 0x1324003800d0022 0x28060e9850e93ff 0x65a501c26d0c2d 0x6d40068a058022) (w 0x282620b84bc940f 0x1c8a505c55f0e75 0x1b12506c6650936 0xb941904a0f8abe)) (q (w 0xdcc19983c89423 0x284e275857e86e7 0x47e090811f0b5d 0xc0a090c0e10b5d) (w 0x275250ac3110266 0x9b425e49d5805a 0x1b9c45b44bd84ea 0xc0c06082ba942f))) (q (q (w 0x272c29d4a1984e6 0x286e07b82ba9397 0x17a50ec1d30571 0x73c5014a1f80ae) (w 0x2682510c2bb057a 0x288e28486a78d4e 0x163a512c5010a75 0x1414351c58b0d46)) (q (w 0x9841544a2785ca 0x34008862c9453 0x18b632080070c82 0x28ae00880070331) (w 0x4400680070cf1 0x48c32d47018e02 0x28be0b68771145b 0x1c72518c4fd1179)))))) (q (q (q (q (q (w 0x4c45164a338972 0x28d64e88940945b 0x28de07780e30c75 0x12d251cc2030d5d) (w 0x182251dc64708be 0x26720c0c18102fe 0x9224cec0030012 0x28f6001802d042a)) (q (w 0x1ada51fc1250ca5 0x28de51b863101ca 0x29060e080e30c85 0x176a521c00d0029) (w 0x29160068011000e 0x4449c4a478e4e 0x292621d88ca9273 0x5d22dac07b0b69))) (q (q (w 0xa240d04a4b8246 0x1a82144c4c703ca 0x157446246a18a0a 0x133c2658588918b) (w 0x162628e8990899f 0x5b2053c22d014d 0x293e0988a4d80f6 0x1952528c49d0bb1)) (q (w 0x12742ee4a53893e 0x127c5284a55893e 0x295e2f984ba94a3 0x15f21b5c1d506d5) (w 0x26cc2874a5986fe 0x29442cd4a5b89c6 0x1c544f488ee94bb 0x297e04887ae91df)))) (q (q (q (w 0x2952530c0751039 0x128432c4a638b5e 0x299618283110fee 0xfda374c39f0dd1) (w 0x4b42d143f78816 0x29a627e858a94cf 0x19624c9c1cd1325 0x147428a4a6b8246)) (q (w 0x29be3dd851494db 0x14ea538c65509a9 0x9240168a7391ca 0xf5c3894a75848a) (w 0x1684288848294ef 0x29e60c383248a23 0xc6433e4a7b946e 0x29ee53d874a94fb))) (q (q (w 0xbdc53fc0751111 0xb8c33e4a8182da 0xc9419383191507 0x912542c18711ba) (w 0x4c45404a87836e 0x1962540c5910e16 0x2a04182830b14f6 0x29ee36585910e16)) (q (w 0x1d4540c1b70485 0x18ec51b8785055a 0x19641798a8503f2 0x1c5413082f50246) (w 0xb041544a898d6e 0x29f618b8a7c9517 0xc82544ca890d95 0x19645428a371516))))) (q (q (q (q (w 0x98454483050616 0x1b2c35b8a7b0e2a 0x18ee542863a94f7 0x2a160bc817b0cb2) (w 0xb842c64a7b94f6 0x3ac2d14a898ade 0xc2c09182f49517 0x2a3e1468320951b)) (q (w 0xb44724a91851e 0x2a564d185809527 0x22ca54bc0750491 0xdec27d48b38aba) (w 0xd2254cc4d509b2 0xece29c87ab0766 0x264629184bb1321 0xbdc09885910e15))) (q (q (w 0xc9254ec2031537 0x97c17c4a9f860a 0x1e1431d4aa18252 0x2a7a31dc30b0cb2) (w 0x18ec03d861b0312 0x1adc54e830b0cb2 0x18ee3658a7b0d3e 0x2a7611f81690559)) (q (w 0x2a740df81b90fa1 0xbe4179812d0612 0x98410189191542 0x1c5c31d871511de) (w 0x1b2c53d869f0d6e 0x1f4615281708c77 0xc7c15582e7146d 0x186c2d5818903d2)))) (q (q (q (w 0x1fc041807b0b46 0x1c3436f8239047e 0xbe2477c6b70cf6 0x168c096807f0fa2) (w 0x23bc0df81b90b56 0xc1418583090cb2 0x1b7c55089191536 0x1a7c35b867b0e1a)) (q (w 0x299a3e8c6cb14f6 0x147429948ef8252 0x1b2c10187d094cf 0x16aa3e8ca7b0d3e) (w 0xc240df81b911de 0xbe41798919153a 0x984550c2031537 0x1c5436f870d0cf6))) (q (q (w 0x1a7c35b863b0fa2 0x2a2a31dc6cb14f6 0x6e43e747d181ce 0x29ee0fd8201037e) (w 0xbca545c4930b3d 0x17d44c84aa38406 0x20c03f85ac9323 0xece20d83b2954b)) (q (w 0x14e429d8529118d 0x26bc4c288f48a53 0x231e0e988fb0572 0x26224c2c4b914d9) (w 0x1532553c9870526 0x8541224aa98972 0x1dbc0b54aab935e 0x29ae53586ca8edf))))))))) (q (q (q (q (q (q (q (q (w 0xae254cc5fd1531 0x1dc2556c28f052a 0x298428b4aaf810e 0x6dc06e82bc94c3) (w 0xc92558c23f02de 0xc9c31d82d314fa 0x2ad62af86629567 0x1c8a135c68304d5)) (q (w 0x20c439146838926 0x2ae61258032956f 0x9ae0c980b504d5 0x5ba55dc05302bd) (w 0x25c1264abd80f6 0x1afc27e86c0957f 0xe361c6803c9583 0x2b0e38383d90c49))) (q (q (w 0x1392562c12502d5 0x20c45645058a0a 0x2b264948708958f 0x25ae25a849312d5) (w 0x12f2565c20b0491 0x13f4534858f083a 0x2b360728928897b 0x28ae0da800d1455)) (q (w 0x26f2216c42d0901 0xfcc20583a70106 0xdf4240848311d6 0x26f60928495096a) (w 0x10b625a842d02d5 0x1cbc49c4acf824a 0x2b46249871e9273 0x209a569c4930c39)))) (q (q (q (w 0x49438f4ad5877e 0x4c42164ad78cc2 0x24a4499816a885b 0x2b3e567865295b3) (w 0x2b6e37e81270cad 0x15f256ec1cf1361 0x163a56fc4c70986 0x3bc35c458f89fa)) (q (w 0x4ac2e94ae18e16 0xce419984e095c7 0x12441d3848295cb 0x1c2c4de865895cf) (w 0x1c5436f870d0cf6 0x1b7e50188408cf7 0x2aa574c3bb12c5 0x445214aeb820e))) (q (q (w 0x12843314a43800e 0x2bbe09886ae95db 0x35e25180d702b1 0x10b2251c1f31361) (w 0xf5452a4af18926 0x2bd61ca865695e7 0x135a57bc3d70da9 0xd4c26c4af98f62)) (q (w 0x2bf628e870495f7 0x3400380110be1 0x2c0657b86c895ff 0x3400380110bdd) (w 0x1ca437787569607 0x15bc5344b058d12 0x2c262b7858a960f 0x14da585c3e90ba5))))) (q (q (q (q (w 0xe5c2424b0d8456 0x5e43294b0f825e 0x2c4e0e089c29623 0x1e1a58ac12302d9) (w 0x5e4517478785ce 0x1b3437e865b010e 0x5e40be860a962f 0x2c6e0c583249633)) (q (w 0x199458ec1230f6d 0x23ac58b4b1f8db2 0x2c8e10186d49643 0x224e07a889313ed) (w 0x1b22592c18b064d 0x242436a4b27810e 0x2ca60bc88229213 0x28bc590cb210ca5))) (q (q (w 0x2b3e2168ace9657 0x257c24a8a4f0c15 0x5dc475495f959e 0x293e55e861a82ef) (w 0x4400680070d01 0x5ec0bc8628965b 0x2c0e3958b02965f 0x2cc631c845f0e11)) (q (w 0x2cd63a48b3387ae 0x1b6259bc18912c5 0x2cb259cc7230262 0x117c36c4b2d8e36) (w 0x189c22f86089677 0x2cf625a8b3107b2 0x182a59fc61f1485 0x6060c086290306)))) (q (q (q (w 0x12d2590cb271641 0x2cec3194b4192d2 0x2d0e493816e9677 0x195a5a2c4a10cc9) (w 0x12843304b478942 0x12d45a383d71693 0x2b4c1f18ad09697 0x2d362498b3c95a3)) (q (w 0x12d25a7ca4d0c35 0x2d4e4d48b51968e 0x12d25aac18912f9 0x5ec3044b57966a) (w 0xf5c3804b5982fa 0x20c45964b5b9606 0x14cc1eb8afc96bb 0x18e40bf865696bf))) (q (q (w 0x2d8e406893896c3 0x5fe322817f0cc1 0x26c25b0cb6107ae 0x2bf42d04b65955a) (w 0x7260f181c896cf 0x298a5b4c3170e01 0xf7c03f80830252 0x1bfc382816f02d6)) (q (w 0x2da236dc6db0cee 0x10a45a983210632 0x2d0a531cacd01fe 0x39418c83250312) (w 0x3fc2148b530e02 0x298e53182cd159a 0x24e2566c90b0c2d 0x1db40b74b43862e)))))) (q (q (q (q (q (w 0x298c5a9c0e50edb 0x232c4d04a6382f6 0xc6418b8b2c9197 0x2dae1f18ad296d3) (w 0x2db638f842d0da9 0x2dbe364874b0df9 0xc825b8c17b1579 0x13f43538b73853a)) (q (w 0x298a5bac2d714d2 0x24a437e4a6388a2 0x394228817b1062 0x2de64948b6e96ef) (w 0x1db40728b7b82f6 0x394228817b0b22 0x12d429d86da96fb 0x24a44d886c903e6))) (q (q (w 0x6ac072845102f6 0x11440bd876d05a6 0x1b6e5318b7d01ca 0x5ec3b6859516ed) (w 0x1b6e36d80e508a2 0x2a3419083190cb1 0x23e2531c67d0d96 0x2dde15e8445006a)) (q (w 0x1bea559c1891565 0x2abe38586cb155e 0x216c2c584650a15 0xc64190446585ae) (w 0x294114832096fb 0x2dfe5be818c8453 0x20465968811127d 0x5825c0c96916ad)))) (q (q (q (w 0xe544084b83966e 0x25aa408cb2d0e02 0x2cf45a68ad312b6 0x2c8442a8b1692d7) (w 0x215258bc17b12d2 0x2cb449f8b218926 0xc6418b8810967b 0x20464b58189063e)) (q (w 0x15442ac867510b5 0x162c26d855a8aa3 0x2d365bf83268ceb 0x138621f858509c1) (w 0x138421d84dd1341 0xaec4cb86750a9e 0x10ec27344e18aa2 0x1374222454f856a))) (q (q (w 0x216c2c5854f057a 0x154427085570aa6 0x2dbc0438b2a89c3 0x3fc15d881101ba) (w 0x3745bc454f82f6 0x2c34190455182f6 0xc640348b828b0b 0x185c2c28b810b17)) (q (w 0x11dc1a3841f0836 0x11043ca836309ba 0x19a42a882bd088a 0x153c13782770ab2) (w 0x164455780ff09c2 0x139a13bc17b0db6 0x14ea20fc2b3087a 0x11dc221854f89ba))))) (q (q (q (q (w 0x62405545519122 0x129c1a0802712c6 0x65c03485510b16 0x36420f82bf03ae) (w 0xff42aa8b17167a 0x3fc19b83e50806 0x5ec36d8591155e 0x36613b82d7059a)) (q (w 0x137c23b841d0ab5 0xafc222844106c6 0x1b6c55780ff01b2 0xb5c5bd80dd02f6) (w 0x25aa06cc59104ee 0xc64192841f8312 0x111c30b84df9682 0xabc27184410996))) (q (q (w 0x37406c85570ab2 0x9dc16682d716f6 0x1b6c2c88aaf01fe 0xc645a040d982f6) (w 0x2b3442d84470642 0xb5c420826f0aa6 0x5ec2c8822f0af2 0x3745bb427781b2)) (q (w 0x8bc420855916f6 0x5ec36d8591155e 0x2cdc192458b81b2 0x2cf423b83190f56) (w 0x1fec1f283fd162e 0x8bc15f8807133a 0x5ec36d8aaf01fe 0xb345bd80dd01b2)))) (q (q (q (w 0x162e2c882770b16 0x258c05481891701 0xd9423b83450c1a 0x110447c8371102a) (w 0x3742c58559088a 0x3fc06c827716f6 0x5ec36d8591155e 0x9de44e896a81b3)) (q (w 0x26344b143658fb2 0xdc616987d916aa 0xd922c5c89d0fb1 0x3fc06c82d306e2) (w 0x1d2a06cc59102f6 0x9bc531436582f6 0xd9406e82bb04ae 0x12d21b8c70b0d96))) (q (q (w 0x267c45b460d95a2 0x185c2a984650cd3 0x1ea4270884104de 0x1d9c3a44465845e) (w 0x3fc306867588be 0x24fa408c17b0f2b 0x256247ccb2d06ca 0x25a425a8b3b1652)) (q (w 0x20a2568c89d155f 0x8bc42082b906ce 0x36436d859106e2 0x21b42868584961b) (w 0x155c47c89051022 0x1194586826f056a 0x164406c86db06e2 0xec429c4b0d81ba))))))) (q (q (q (q (q (q (w 0x1806300875d162f 0xd9c2b1c56302dd 0x11945688b0c9653 0x16441b8817b01fe) (w 0x2b4a232c0dd0db6 0xd9c04c4ad180f6 0x19d607f8674961b 0x1ff2595c5591049)) (q (w 0xaf459581dd0ab2 0x15b422147fd8576 0xdc423287fc9657 0x3642c886db045e) (w 0x1c2c1b286ca86e3 0x2164300858688cb 0xd9c48284e50aaa 0x37423283710566))) (q (q (w 0x139636d859101b2 0x2aba2c3c22f0131 0x57a3fec17b01fe 0x69402e831900d2) (w 0x1ddc212842111f2 0x161c199843d0ab6 0x217202ec0dd08ca 0x17447c80698312)) (q (w 0x3dc27281f10ffa 0x374158846501f2 0xb5c16685910db6 0x20c202ec0d906e2) (w 0x3fc210c70b1346 0x257429d442582f6 0x17406c860109cb 0x16441b882d7084a)))) (q (q (q (w 0x15543af45878db6 0x20941b3890f0f5a 0x1644408455589a2 0x26744da84768ffb) (w 0x201c00189010122 0x1a45a04091857e 0x11dc1a386171023 0x1eb42ac8441088e)) (q (w 0x161c2aa87fd0122 0x3fc117805d084a 0x3642c886db02f6 0x1761b882d7059a) (w 0x1e44223898d0c19 0x24616981a9108a 0x1834223855310b5 0x1a02048c091131a))) (q (q (w 0x5ba1b2c67106ca 0x181c030837180ea 0x14ec0a781490a02 0x1f6443683270642) (w 0x8bc0d4821105a6 0x1874098861280c3 0x5260b7816b00f6 0x2441b280610f29)) (q (w 0x37423280f901ee 0x3642c886db02f6 0x18602e82d30b16 0x2464c68553130d) (w 0x7cc048853b0ff9 0x18415d82bd039e 0x17602e82d30b16 0x672030c34508ed))))) (q (q (q (q (w 0x172048c0f701f2 0xc5c4e4405d8b26 0x118206cc327031a 0x171c25989a10672) (w 0x13f4465414f89fa 0x268219cc6e1126e 0xd9627e869d0876 0x32212c9290cf1)) (q (w 0x2b62232c0d9169a 0x109423284b3913a 0x21043d483391436 0xc425f82d7045e) (w 0x1eda19cc0dd132e 0x186c559865914d6 0x1b2c5ba871307c6 0x266018809888cb))) (q (q (w 0x15563388b1d0be1 0x15541cf808d0ff1 0x286c1b38099113a 0xc42cb833908ca) (w 0x3fc11789971082 0xb5c02e86db02f6 0x9f414788b68133 0x17404c80c30673)) (q (w 0x161e5b189e48133 0x5ec07f89291661 0x17c640885868b8f 0x226a37dc9290df5) (w 0xc9c0c687918632 0x109425989d10642 0x5ec07f86fb01ee 0x186a212c0dd0db6)))) (q (q (q (w 0x8bc58686fb96e2 0x1e5601880dd0db6 0x137411588ed0f95 0x109429d85390642) (w 0x1096018805d0b2e 0x3740bd84b312c5 0x8bc5868a4e8967 0x2acc535816a8ff3)) (q (w 0x10fc244875c8ffb 0x1ff41b3890f0ada 0x109425985970ff2 0xae4420803109a2) (w 0x37436d817b045e 0xc602e84bf0132 0x109625f89050df5 0x1ec312880d0c4d))) (q (q (w 0x1bee0bd84b382de 0x1bec22f8abd0c4d 0x17404c80dd02f6 0x2b6237dc0310582) (w 0x171c3fcc58700d2 0x10fa2e3c0dd02f6 0x1fa41af87ab0912 0x165c3fe89050a1a)) (q (w 0x5ec37d85c70a76 0x12fc04c80dd0db6 0xacc16682c100ba 0x19d425945c78062) (w 0x1fe2259c0dd02f6 0x1bee0bd80ff166a 0x1941e588150149 0x1a42aa839f011a)))))) (q (q (q (q (q (w 0x26121e5c5870be2 0x1d243a2873f0fb6 0x1bec48283cb08be 0x12cc3fe80f701f2) (w 0xb0416682b30b8e 0x3fc11784bf0062 0x37402e86db02f6 0x4e424540318132)) (q (w 0x9f455689c88133 0x17401880c3056a 0x6345be8acc8063 0xaec2bc832701b2) (w 0x277c35340f985ae 0x1419c43cb85ae 0xee219cc22f11a2 0x26ac03381af0a56))) (q (q (w 0x1224243846104fa 0x1e5c22284430196 0x11942cb82d70576 0x2a9c07c81d709ba) (w 0xaec15e83cb0672 0x25aa07cc2d70f52 0x272219cc17b01fe 0x119615d83b9851e)) (q (w 0x11dc2c283470c2d 0x1114220889109ba 0x298c002840103ba 0x8bc19c846504fa) (w 0x95c07f86db01f2 0x12fc01882bd0576 0x20940ee433980ba 0x9f453180050802)))) (q (q (q (w 0xaf411785970772 0x14da243c2bb04ae 0x8ac0ee844509ba 0x298c18d80050196) (w 0x2274190828f04fa 0xaf412b84870672 0x174018822f0576 0x203438a43398db6)) (q (w 0xe82243c7171346 0xd1427284bf120a 0x11041c184770836 0x2c06380cb088a) (w 0x161a063c8bf057e 0x11121d0c9e508be 0x3fc2a883fb0a9e 0x3fc0638597097e))) (q (q (w 0x110c20a88208967 0x25741d080350ff6 0x31c3cb84b303ba 0xce416082cd090e) (w 0x17401880f9045e 0x1c2a19cc0ff0db6 0x8a430b44b39062 0x20543bc8477068e)) (q (w 0x32c04e84450882 0x27615d827d0016 0x2d1a114c80d0e75 0xc821a3c4b507ae) (w 0xb342324477851e 0xd1c1148b4488cb 0x119404e4347896a 0x8bc49b82bd03ae))))) (q (q (q (q (w 0x17401880f90672 0x2d1204ec0ff0db6 0x1a45ab834708be 0x27416082cd0742) (w 0x5ec36d803101f2 0x258c19c805d01fe 0x2acc32c409d8672 0xf8c25a861b0942)) (q (w 0x2caa0ebc9a30e26 0x274232c367121e 0xce40eb84bf09a2 0x1b6c02e803101f2) (w 0x273a04ec0ff02f6 0x36615d82bd01b2 0x8a42c083e312dd 0x19d406c82c10ed2))) (q (q (w 0x3fc36d803101f2 0x274117833900ba 0x16042508ab481b3 0x1423b827c83af) (w 0x8bc15d82bd03ba 0x12d40eb8b4483bb 0xce658e895883af 0xe8403481d71676)) (q (w 0x3640ee82c1059a 0x3fc01880f9013a 0xc602e86db02f6 0x216445786e90eb9) (w 0xd9c487856d0ebe 0x1cf204ec50f09a2 0x1cfc39c87db130a 0x3e6268846481b3)))) (q (q (q (w 0x14ea0eec1ab15b9 0x6ac16989b103e6 0x2472232c05d0062 0x188c31286130a3a) (w 0xf8c591823e88ef 0x162c3aa847700f6 0x26c40db81dd08ca 0xc4169805d0356)) (q (w 0xe0c1b284708063 0x1a7415d89a1083a 0xb5c25e84fd14d2 0xe0e44e8b4086cb) (w 0x16544b584658b2a 0x23aa23bc4bf06ca 0x137c1d044bd810e 0x5ec23b82c1059a))) (q (q (w 0x17425f83650b2a 0x109223bc0ff0062 0x37402e86db0f2a 0x11941608486884b) (w 0xc8226fc5950c02 0x153e15d853785f6 0x153c160869b090d 0x8bc23b84df084a)) (q (w 0x12fc1b286db02f6 0x109607f803100ba 0xb5c3d489950dbd 0xf9c1368b5c88ef) (w 0x2b440b744df9082 0x5ec06e85f1096a 0xb3424384e500ba 0x11dc2ca84df0582)))))))) (q (q (q (q (q (q (q (w 0x5ec07f822f084a 0x1096018805d0db6 0x2d02243c9951405 0x11944b144df8b2a) (w 0x121c15d454f85ae 0x24141c18828890f 0x153c2ca84b306ce 0xe0e11782d7097e)) (q (w 0x143a259c3e71405 0xe0c4b184650566 0x12fc212817b0db6 0x12ca232c05d0062) (w 0xd1a2a7c2bb128e 0xb341d0896300d2 0xe0c232854f0582 0x5ec36d805d0062))) (q (q (w 0x8a439e4347884a 0x165404e842088cb 0x3e4210454f897e 0xd1c2a784bf0b2a) (w 0x1b6c0bd80ff0706 0xd1e212803100ba 0x142c1a1838911a5 0xb5c420826d0d4e)) (q (w 0x27f43a887268707 0x9b458189e51406 0x188c4b787508843 0x12ca2a8c6270eaa) (w 0xe0c42084210362 0xe8403481d68843 0xe0c21082c1059a 0x10842ca860c8843)))) (q (q (q (w 0x5ec2128347045e 0x288a1a3c03100ba 0x137a210c2d30356 0x109616983210622) (w 0x285a259c82f0cc5 0x6b426fc1ab1312 0x10941a3455585a6 0xc7a1a3c17b0062)) (q (w 0x2412212c3110312 0x165413b456d897e 0xe84034896684ef 0x256413b82c1059a) (w 0x5ec598808711d6 0x117c07f859512b6 0x12fc1b289a30c02 0xd1c01880ff0b2a))) (q (q (w 0x12c2e9427780ba 0x110c1a583c5074e 0x37406f80e102da 0x5ec5988ac9010e) (w 0x268c22e8459088e 0x1cc434886f701fe 0x21ec302436588be 0x11dc4d183650b2a)) (q (w 0x17407f822f04ee 0x9de1a384470062 0x223a1d0ca771351 0x344cb857109ba) (w 0x16344d087a91406 0x3dc4a2899505ae 0x111c2ca83a1112e 0xe8616b87a9090e))))) (q (q (q (q (w 0x3fc1d08b330e79 0xd1c22f803100ba 0x166a1d0c2770db6 0x1c2c389851d0926) (w 0x216420b888e890f 0x15742ca848706ce 0x110a20bc2d70b1a 0x268c2a7848786ce)) (q (w 0x5ec07f83a1082e 0xd1c223803100ba 0xb721d0c2770db6 0x145411b84d907b6) (w 0x5bc04184b90a3a 0xeec39e873101ba 0x201c12b8aa8882f 0x110422183e506d2))) (q (q (w 0x1d1439f8365082e 0x9dc1d083831346 0x1740bd80ff045e 0x117422c84470062) (w 0x9de36d834708be 0xc141888b4510e5 0xc402e84210642 0x9dc169834708be)) (q (w 0xf5c2b687088063 0x73c35089a30e7a 0x6dc4cc43a1888e 0x105c22182bd0696) (w 0x268c3a2873f06ca 0xb4c01883a10aaa 0x116422e845f04ee 0x3fc02e8347088e)))) (q (q (q (w 0x2812018c6db02f6 0x17600681b5000e 0x1074238886d16e9 0x13f4534814f1342) (w 0x108423b414f85ae 0x184c58e860a84ef 0xc64581434787c6 0x1edc330436591ba)) (q (w 0xd9636a8365126a 0x1c0088197132d 0xc6400681b50c2e 0x5cc19343a191ba) (w 0x18242da863c882f 0x164431e44218b22 0x2d0223bc0311062 0x2da22a7c8190b22))) (q (q (w 0x11dc2a78b411062 0x2af430444778b22 0x73c15e80dd0b16 0x15b60c383268aab) (w 0x6a42aa854f0636 0x11de01884770356 0x2c6430f88dd1485 0x105c23b454f82fa)) (q (w 0x61c3c8831e88ef 0x15c61f1861e8aab 0x161636a8a8d0cc1 0x182a2c5ca6b169d) (w 0x49436645c7951a 0xf2a302c6530be3 0x13f40a789a11492 0x215c324414f8d3a)))))) (q (q (q (q (q (w 0x18dc3208647029e 0x40c279460b897e 0x268435383cb053a 0x12d21e5c4fd14d2) (w 0x2ad448b4675968a 0x15b433a84b50942 0x2c941e5856d1632 0x182e23b80310c16)) (q (w 0x2c74304889d0c51 0x1a6e319864507c6 0xe863d483a11031 0x15b4190834706c9) (w 0x1a6c59280310d36 0x11dc0ee80310c16 0xd9627e89a0868f 0x18044ac84bd1661))) (q (q (w 0x16d420b8609113a 0x11de319863d1346 0x29f430f861713ed 0x24fc249842d0b6a) (w 0x206418c8b690a9e 0x1564220442d91ba 0x1c8a25ec0f513ee 0x1b2a2acc44f12be)) (q (w 0x156430d870b0b6a 0x2c942168b19097a 0xc42c88a2508ee 0x10b61a3844706ca) (w 0x2ac223bc0f51371 0xce22acc17d00f6 0x80c2ac8609113a 0x111c1b280310c66)))) (q (q (q (w 0xfec4494339868e 0x225c4488441007a 0x113c2c545b581ea 0x15b458c85b5163e) (w 0x12fc2cb8339164a 0x111c1b2842d03ba 0x1dbc5464339868e 0xd9659786290246)) (q (w 0x258a216c29d116d 0x10b44d884dd1052 0x62c466442d845e 0xf414881168b17) (w 0x106406d45b584fa 0x3d44fb8441022a 0x2b3c3e28b6c81b7 0x1a6c1d0859112d2))) (q (q (w 0xce41a384470d42 0x1e6a1d0c031082e 0x268426883a10fce 0x162c1a3844709c2) (w 0xe8601883390d36 0x111c4d0842d0b19 0x162c1d08339068e 0xe8619c80310d36)) (q (w 0xd8c0c3803d1125 0x110c1fe81cf08ee 0x3d444b8441057a 0x1da422787e50f92) (w 0xce434d41cf888e 0x2c7436544198062 0x36c58f844f0cb2 0x73c592841881b7))))) (q (q (q (q (w 0xe8419c83470062 0xd8c06585b4839f 0x27dc44b84430882 0x1f9422787c901ea) (w 0x7760ee84470ed2 0x1a6c0c5856d01b5 0xce41d081cf03ba 0x36e0188347088e)) (q (w 0x73e3d489891361 0x77642089cf1361 0xd942ac889d0c11 0xce601886330406) (w 0x2a3432e43478ada 0xd9612b8617127e 0x9bc1b2899f0641 0x36c1a3822f1082))) (q (q (w 0xf8c2e3861286cb 0x210412b83650b0a 0x1f6406d8347045e 0xce619c8b25068e) (w 0xd9639d8a0b1249 0x1cdc1d0c55f1241 0xee40ee44198e6a 0x36c11787d91082)) (q (w 0x108206dc3470672 0xb34316863300d2 0xc406d82d505a6 0x8fc0db80c683bb) (w 0x2a540b7820301ba 0xc94304817300f6 0xc6431982c100d2 0x157c16982cd0c5a)))) (q (q (q (w 0xb5432481dd0c8e 0x31e06d82d70062 0xce60d0852514b9 0x13dc19c851d0ef5) (w 0x203422b845b0afe 0x191c2af80c70c8a 0x18ac31f82c103ba 0x86416b86490c6a)) (q (w 0x18cc16982cd0c5a 0x31e01880db05aa 0x18cc0638b1d0c51 0x31e01880db05aa) (w 0x196a06dc3d70e05 0x25da0eec8230e96 0xb5c18883230312 0x190425f814f0c8a))) (q (q (w 0xc406385930c6e 0x12d4462859a8673 0x147419c86290942 0x164c25f814f0c8a) (w 0xc43208637018e 0x12843fb414f85ae 0x22dc18283110c52 0x53c2c982770c8a)) (q (w 0x31c018822f0c92 0x189c06e8abc829f 0xf9c1e58b251442 0xce616a85931216) (w 0x1cec33089bd0e3d 0x21d437786890e52 0x12d4223858d0aba 0xb544db859512d2))))))) (q (q (q (q (q (q (w 0x62c2934347818e 0x20cc5a287690fee 0x164c19c83470e7a 0xce6063814f05aa) (w 0xe0a1a3c593018d 0x8bc3d4827709be 0x1c8a13bc0c705aa 0x1cfc33289bd0b2a)) (q (w 0x9dc37b86910e62 0xb540638833068e 0x13ca0a7c339029e 0x5cc59786490622) (w 0x2334419866484ef 0x5cc0bc827705aa 0x53e0638031029e 0x9de06383110641))) (q (q (w 0x164c32389f10fb9 0x31c13b86290942 0x25ea13bc14f0062 0x111c06e844306ce) (w 0x157c4068a9502de 0x182403d85930c8e 0x9dc160814f0af2 0x18f219cc031018e)) (q (w 0xd1c32389bd0b2a 0x31c19c80690c52 0x18b431a862b0c7e 0xc413b82cd05a6) (w 0x1d1c29d86448673 0x157c406857f09d2 0x31c19c85930c8e 0xc413b82c1029e)))) (q (q (q (w 0xb4c034862c84ef 0x211c0634339859a 0x5f459786090672 0xc6018827702e6) (w 0x113c33d853713ed 0x25a40a78593096a 0xc416a88330b2a 0x197457f40c7818e)) (q (w 0x15441f18b48829f 0x113c3e44277896a 0x31a13bc57904ee 0xc601882d5082e) (w 0x258a063c7f70e3d 0x1b2a19cc4dd079e 0x254a1a3c63308a2 0x114432c4383905e))) (q (q (w 0x117c4bb43b98c52 0x10865b084b48797 0x176c2ff87810bdd 0x116e0fb89f2885b) (w 0x1a1a144c18f0511 0x6ac5134477867a 0xef60c883bc89bb 0x1f3a26fc19314f5)) (q (w 0x6c429444e18326 0x14963d4898889e7 0xeca294c7a9154d 0xd9439a43b393a2) (w 0xf8c2a843658e7a 0x15661138a2a8aa3 0x18641ea835307f1 0xeb430d86150c42))))) (q (q (q (q (w 0xb4c25143f9896a 0x208a251c95d0356 0x13a4533458581ca 0x171e2ca870a8b6b) (w 0x19f22f7c99b0d95 0x18b44fe89e50ffe 0x10b622a842c8c03 0x180222ac2731429)) (q (w 0x2792300c2c105a6 0x2792305c3170632 0x279230ac30f061a 0x1c7230fc069062e) (w 0x18de219826506a6 0x1c00680110859 0x72c373442d8cfa 0xc840d580330cf7))) (q (q (w 0x8a2343c2d30062 0x8a64d182c10aa2 0x5cc114818903ad 0x75e16a89a30582) (w 0x12d45a281890aa1 0xb544d181d70e7a 0x12fc50081730642 0x75e01880330d0e)) (q (w 0x5ba114c44f0d95 0x4235455182e6 0x160c40689e288d7 0x1d442af84b28d37) (w 0x12ce20c89a3125a 0x5cc259818b04ed 0x18b45a98b5a84ef 0x29f418b83191346)))) (q (q (q (w 0xc140b98277030e 0x182c5a285a084ef 0xc1413b873d0a3a 0x74c55686e684ef) (w 0xc401982770967 0x75e0eb831d0d0e 0x9de4fe89211605 0x182e0e9879d118d)) (q (w 0x1922343c2d50641 0x1d43d9871710fe 0x27444a082270492 0xc8416082cd0a72) (w 0x268c3f781730066 0x1a7601881d70d0e 0xcc4e8867b13e9 0xc3418e81d70062))) (q (q (w 0x272c29c467b8d3a 0x20bc55a859c8d4f 0x14e433a81730a36 0x1a744d1830502e6) (w 0x72c555467583ae 0xc5c18c86cb9282 0x19ec01989d10cea 0x19d60eb869d0062)) (q (w 0x1f6429c822b0d4d 0x12cc33a81870db7 0x1a7418e867b0066 0x14ea0ebc1d70062) (w 0x161a259c3c9123e 0xc9c18782c105a6 0x161e4d18809064a 0x161c33ac2d5064d)))))) (q (q (q (q (q (w 0x19ee18883248b0f 0x1fda2c3c1d70b0d 0x119434d869d968a 0x8943c589a3060a) (w 0xc9c18d82c105aa 0x180236fc809064a 0xc94193831905aa 0xcc2c386df1012)) (q (w 0x11922c3c1d70062 0x202451a44658d36 0x213c300c9a70066 0x75e01881d70b0e) (w 0x1b6436a87810da5 0x1d540c4865e8b0f 0x5cc275869b905e 0x12d236fc9a30b06))) (q (q (w 0x15ac2b4821914a6 0x1a2437787351606 0x5cc2c185810dbe 0x62431346df9346) (w 0x1ba625a83e3168a 0x5cc4d186df0e7a 0x1b642c286648dbf 0x1b7a2c2c7170c92)) (q (w 0x272416082d505a6 0x2d4c5a546df8642 0x196237dc82f0c52 0x1bee0b986fb105e) (w 0xfe430d8b530c11 0x1bec0c4883107c6 0x2b7c0b987510ad2 0x164438f43f99346)))) (q (q (q (w 0x1d1e0b986fb9062 0x1ba234dc1730d35 0x268c3a3869b07f2 0xfe60eb81730a7e) (w 0x1f9a374c1730705 0x61c0c586e9089e 0x1c4c22783828dd3 0x61c0c581730dd2)) (q (w 0xe0c34e873c8707 0x1b7c18283f9030e 0x155c34c82be8707 0x1d446382d31402) (w 0xe0c0e9824b0f3a 0x75c018803302e6 0x10b410c81a08707 0x1bac39384b514a2))) (q (q (w 0x15ac27b84f50d0a 0xb4c54a85830f02 0x2b7c19382c1059a 0x164439143f99346) (w 0xe0c0eb83f91062 0x268c0eb86fb1346 0x1c9c42e842c87f3 0xb0416682d30f02)) (q (w 0x187a216c9a3064e 0xf8c3138325134e 0xfe41c18b2f085a 0x1a44048b02885b) (w 0x60c0bf8623134e 0xe0c1fc842d0c8a 0xc944d7893c82ff 0x19d40bf418383a6))))) (q (q (q (q (w 0x164c01983830306 0xc820bfc1d70062 0x28bc2f741838db6 0x1d40b985850f66) (w 0x14e411382491096 0xb0416682d31282 0x2aaa1c1c9d10306 0x14ec35383f983e6)) (q (w 0x2adc4d187b2885b 0x5cc19089a30582 0x10b41c1885d0632 0xc42c980330b22) (w 0x274a1c1c1d702fe 0xe0c2c9803303a6 0xe0e0eb817f0062 0xc840c183190859))) (q (q (w 0xca27ac5930066 0xb5427a856b8c16 0xc40eb817f0706 0x75e018803282ff) (w 0xe0e26a802305b9 0x161639a82530c41 0x25c12282b31355 0x72c13b45ef8f46)) (q (w 0xc84182830d0dce 0x291a13bc1d707ce 0x2c0c4fe857f09d6 0xc0c06488788c3f) (w 0xacc15787970882 0x1194223817f048a 0xb4c30f820b061e 0x75c13b82c1059a)))) (q (q (w 0x2bc07085a88193 0x1d42df816d02de 0x9240b9804d0412 0x82c19288130a2a) (w 0x185425c851d0432 0x1cf439c864913ca 0x32439f86910dee 0xbac13b82cd05a6)) (q (w 0x1362c981d7045e 0x1c9c064c4eb1385 0x279449c8b031406 0x9b40eb83e70396) (w 0x9d407a82bd036e 0x5fc02682d513ee 0x9de3a2869a809b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(19,109962371203209),(23,127008760782983),(24,1499183),(25,1425454),(27,64987400504012844940984455),(38,1117024664419786935),(46,1026919682631073959),(47,113810930253963),(48,1117012018358452376),(52,11611119761),(57,995390085313699978),(72,1022435325195247754),(76,8117553796212875042955),(78,5030636817228700979763500968902807),(83,1067448230181216398),(93,8154433759264942268552),(94,8117414157133615882380),(99,1080983763511099452),(100,544998784414572582),(107,66196547657538609962229900),(108,74962330121229051144552568),(109,126457662546022),(124,74962256293718162583183510),(143,15089733908563463725062),(144,123615100178949695544115210),(159,119859250954395),(160,819735405792378934),(164,8043618164836046995478),(167,810742502202245148),(169,121508719665298),(177,544992186337779753),(186,30238516133913),(187,50029725360142),(191,16644751543),(192,85772108693537),(193,9150670554526454841500),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(208,14905419600110310195234),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(218,107214464712872),(221,2089335797133173826439968242941962),(222,47832447057934),(227,10847144907794660253702),(228,10847144912193310744582),(231,616567288431679147526644490420),(235,1499310),(236,819750800968704134),(237,1035927981531660455),(238,981870484633419798),(239,1035927981128999046),(243,891353100192596835057327996998),(248,1884387),(260,10994520702001000833034),(264,102266259734699),(265,95669055742090),(266,102266125508746),(267,102266259726474),(276,963872582959571002),(306,517963990832963606),(307,11289668611578937106450),(308,11289920813158069854226),(309,282270278373146871828672757766),(315,9150666050925149487206),(316,837769598330101906),(317,1089971177462849682),(318,1089973376486105234),(324,1819518574713471015),(332,1089990971155439762),(333,1035945575462789254),(366,247614002861602096447494873094),(374,32887555829238513381268620384438596216240074252360),(404,80273610948675),(412,8855486621098563469454),(413,14794739153262386675778),(419,963872585039945786),(423,1121529912375042229),(429,12027664488512367419398),(430,12027736546106405347334),(434,9150675063626592550962),(437,1040455772629491847),(439,8523413693231168536710),(440,9596829718),(441,1035947225669820618),(449,17282053281010712182678097677928431687),(454,1049431081818857606),(455,8892371093803075444872),(460,12175256455500821782538),(462,68916594069877852527411339),(464,66528171925564),(465,119860459298954),(468,6577430605),(473,132505983983810),(476,963856092365529116),(478,247605539200129040543652315146),(481,842273746773524627),(483,544759813907237043329574289551),(485,684626316318613593),(499,12550865069),(503,13893156939),(506,12470404365078758055954),(507,12470512453119216607250),(508,1049440979504169129),(514,65894427117316265315844242),(515,1089988771796639890),(516,1040450275608486035),(520,2434171435411844410366175868420162),(523,1507361),(524,8929305122037950103612),(527,74961444524353190657982496),(528,8855364982675931365464),(529,8929260079443331440723),(530,102816686514321),(534,9150670554526454767788),(549,122408203798455938494070850),(554,842273747042017427),(557,128103306305670),(560,9187505488733838868674),(562,74962330121229046781771832),(563,8412692696941886718105),(565,1338782651207984607975840436797446),(566,9187505488733100589209),(569,136354006220952),(570,819754099772031030),(571,1035948325181448397),(579,1040450275608486038),(593,614091408094853985887965339798),(596,14832844956),(597,47830903504921),(601,8892366589103936454790),(605,194621209362531),(606,8966090515552203628697),(607,1982691),(610,299616854756740847033538379810),(615,16711983320),(622,136905439895721),(623,247607957310063223079140941863),(624,2028404386284037923462673126735878),(626,9150670554528400867478),(633,1121528812595069101),(634,9150679567775976325166),(636,13282160193960348811304),(637,13282196226605859799080),(639,16175128777),(641,63228495716405),(642,1121523314097201318),(645,1080992019110232232),(646,1117020816129196200),(647,9150666051479267508390),(648,414381197524033562),(658,75264561576132708304060583),(659,12349341757),(660,75264561576132708304052391),(661,16108069036),(662,15906611372),(666,129757943210096),(667,12550865075),(679,774711505153294369),(680,10804707342),(682,8412544052312505786507),(684,1067478468093370536),(688,9187564041576107311298),(689,113812741292054),(693,127005942538286),(694,12349317273),(696,15369109617),(697,136355885498548),(698,136355079839911),(699,136355885252788),(701,6107627581),(706,8855473062466562695215),(707,74962256289192564199211064),(708,62128984121391),(709,16711360657),(711,1121528813870317752),(721,14351864145614343323654),(722,120410415939723),(723,14499438098204019736582),(724,14647012050793696149510),(725,14315123789751604543522),(726,14942159955973048975366),(727,15089733908562725388294),(729,247605237042488134778759692312),(730,15637291056),(731,3187043),(734,98531217830747915955060808),(736,163425616307353245215308726278),(738,3186995),(739,117660294266966),(742,113812742463633),(744,80273610948709),(745,2028448957264014187361744988487686),(746,3187015),(747,14647165200672710262850),(748,14942313105852063088706),(749,1035908187906162790),(750,15052993570294320398402),(751,1089951383434608754),(753,2068998919981883390543564107759622),(754,3187019),(756,3187027),(759,4198921833450159963710873391980630),(760,981886977240703003),(764,20106926473090276269509791982956380226),(767,1116972981198831736),(768,1085468127054266414),(769,3357699279667998572614),(770,981886983817609243),(771,1117025214175731912),(773,127005942538415),(774,1080983767000743968),(775,1040451924875927757),(778,1116996623987441784),(779,1026919683100868776),(790,810742502202212376),(795,69521277926219656408457238),(797,117660227911766),(806,50583642456143),(807,136354006221005),(810,2454431560583041301546289728946210),(819,1121523315976560841),(820,136905372393645),(822,1040432131183337622),(824,837749804301860922),(825,1085481319180066914),(828,927821796849270862),(829,12550668445),(830,963869287847886934),(832,981864992377716826),(833,136354072559709),(835,12617965721),(837,409875398537773085),(839,851282596369686674),(841,119860660633798),(843,517963990832963654),(844,10133700622),(848,136904701575337),(849,1121529363692978356),(850,56631426097222),(851,1117025214175477928),(852,1121523863249158325),(854,9187568539678377894089),(869,8412553067759641419948),(886,123615875086320927827410954),(893,1094506658363277344),(896,927840490828922958),(928,136355549659256),(929,26391433527313),(930,1117019161626460249),(932,1117024659184681049),(933,50031738748950),(934,113813010899089),(935,118761685901447),(937,1035947773545725979),(939,2028448957264014187371642338213922),(940,968389932254576791),(941,13893189703),(942,127008023109834),(944,113813078196363),(945,136905573990553),(946,463901001410535466),(947,136349106503793),(948,136355549151352),(949,13892698183),(950,932293507216048150),(952,50031738748942),(953,32438814629902),(954,8043712770668483002454),(955,136355885252793),(958,544997684566941737),(959,247607957051772772851671777286),(960,544997684231733304),(961,30238717452302),(962,3691192334),(963,136904768675993),(964,963850593868234838),(966,1117010367546597430),(967,1121530462063755417),(969,14315123807345938333762),(971,14430003350),(972,127008023109774),(974,15503745190),(975,544997684231585830),(976,113261912653878),(977,113812004266123),(978,100617059377294),(979,1035930179346415643),(980,16711983288),(982,119861197529289),(983,127007485706375),(984,1974377),(986,32989308641306),(988,1116994424628682904),(989,1974381),(990,16174129257),(991,16174751913),(992,118211392684167),(993,113812742463623),(994,119856432029786),(995,1695939),(997,15906472108),(998,113809588076679),(1000,14351864157160289263626),(1001,2028466291749516060052333485178886),(1002,128101225758776),(1003,32438747447310),(1006,66528171753532),(1007,463924642386993199),(1008,7785512989),(1009,16107814929),(1011,117657408774230),(1012,118211393175753),(1013,103915594293390),(1014,517946946456313882),(1015,12617965737),(1016,63228831416362),(1017,12617752721),(1018,131953610326070),(1019,7584055356),(1024,544998782669357081),(1025,986402131606552718),(1026,75264635363109006095352008),(1028,1482912),(1029,75264634746043277766869014),(1030,66528171720760),(1031,6107578442),(1033,7584104522),(1034,109412682498185),(1035,16712081639),(1036,103366442328217),(1037,50583642390587),(1038,13892698187),(1039,6107553821),(1041,32437740740630),(1042,1040449725517127830),(1043,6107512858),(1045,15052993570294521757762),(1046,1044962122311327951),(1047,5905842205),(1048,6107627552),(1050,48384350666807),(1051,544997684231815238),(1052,16174915757),(1053,13893189767),(1054,1310777),(1055,63228898762822),(1057,47832447057946),(1060,70126220951341723301773506),(1062,1080992019110232231),(1063,16174653600),(1064,113261912399926),(1065,47832514355250),(1066,50583642456123),(1068,1040450275608510671),(1069,136905573990583),(1070,11611144349),(1071,113812742193227),(1072,119861331779735),(1073,95669055742095),(1074,59379802398749),(1075,66528171925596),(1076,120410416398475),(1077,12175256455500821782571),(1079,78621188775968),(1080,12617777209),(1082,7785554012),(1083,414381199000559645),(1086,12550774944),(1088,118761685434451),(1089,6107578397),(1090,118211594076231),(1091,282280555275775397087943393298),(1092,11745214507),(1093,108807788399861599707005000),(1094,50583642431547),(1095,8929206035155875692742),(1098,131955221250102),(1100,102158511920029105136517204),(1102,12349317265),(1103,15089733922307694616582),(1104,16174186588),(1105,132499272261724),(1106,136353267253265),(1107,1540129),(1108,1040450275608019079),(1109,1089975025887764626),(1110,14942272563556993163270),(1112,118761684885527),(1113,134704335314994),(1114,8412710713539151020189),(1115,16711647415),(1116,6107627545),(1117,66499000730108219589451930),(1118,8560329705972183711912),(1120,127007486197961),(1121,1121523315238314134),(1123,1040438178900009135),(1124,11342708889),(1127,14563377184),(1130,136901815435417),(1131,136904768684185),(1132,116004651491402),(1133,66528171802706),(1134,12147990681),(1135,8117409665079062012051),(1136,101167217770653),(1137,851280396406726710),(1138,1049465169229701254),(1139,127005338452137),(1140,101716369547318),(1141,50029926785038),(1143,14351864159359312551942),(1144,7969961822627082592394),(1145,968382784086392978),(1146,873796744135131270),(1147,7785119789),(1149,1040432681274695830),(1150,7158124910807975280774),(1151,8523413684433464967302),(1153,15234318378),(1154,1040455773166624934),(1155,69823804979453883109982342),(1156,8855274904080005603375),(1157,15369437304),(1158,517946396499173414),(1160,977399330801049742),(1161,128107534688406),(1162,132505044328590),(1163,132499272269912),(1164,32439284441130),(1165,63229167198250),(1168,7785553980),(1169,1035947225669755014),(1170,63779392774194),(1171,113259361722383),(1172,43433863675926),(1173,463901001410535438),(1175,48384350765111),(1176,923325895078453384),(1177,927843788289327131),(1180,1089970077414260850),(1181,6973707025611310088330),(1183,837768498281513018),(1184,1026919682832433320),(1185,1080944184179867727),(1188,102264245706810),(1189,56826413423925238221193362),(1190,103916399616166),(1191,16174653611),(1192,101716571013289),(1193,131951865495580),(1194,131956025802831),(1195,131956026753114),(1196,1116978479696125980),(1198,9150634525731381903510),(1200,224308023312483),(1201,16107815056),(1202,119856431841359),(1204,14631010397),(1205,9150566958538603757600),(1206,1089984367642452046),(1208,7600878270131204579382),(1209,56826413423925238221193367),(1210,1035927977571672118),(1212,102816686710944),(1214,16711491744),(1215,102816551747638),(1216,127008761045127),(1217,1044962120163614886),(1218,63229502742570),(1219,9187577558973266985127),(1221,102266997956777),(1222,16712081577),(1223,50583642431514),(1224,15053056630583567179821),(1225,1121523315976298665),(1227,136901480038566),(1228,63228831383590),(1231,16174784685),(1232,136904768684215),(1233,136353804386393),(1234,117657945710681),(1238,8892357568158974206120),(1239,11745411211),(1240,8929061902373466046630),(1241,128104850071694),(1245,927841582420713487),(1247,11342651537),(1248,1582191371073917348503010435743750),(1249,63228898762790),(1250,128106460790951),(1251,130304611573926),(1252,12617965749),(1254,11745214503),(1256,1974501),(1257,132503634829478),(1258,101167351849095),(1259,75264635363083714307678375),(1260,569518312424582741825109966982),(1261,75264635363083714307678358),(1262,873794545380376715),(1264,544998783004925981),(1266,1116991675178483832),(1267,50033282637850),(1268,1089988765688963158),(1269,53882177314858),(1270,16175046828),(1271,828762948696924329),(1272,1507389),(1274,1026924631440089256),(1276,522480785270988887),(1277,136355684065397),(1278,9150675030637351862389),(1279,124806650757288),(1280,74962256293718160435437736),(1283,8412526040113757872262),(1284,134706416476340),(1285,1090003059340124272),(1286,1117012564825276509),(1287,1116992770998689846),(1288,16711647401),(1289,544999334170386488),(1292,6936818046012461760659),(1294,1040432681274720431),(1295,13892935819),(1296,69823878640316744065187990),(1298,16175128745),(1300,517946396499173398),(1301,1026919682631098536),(1302,119857236893723),(1303,981870484633419790),(1304,75264524642109965081100456),(1305,1035947768780972122),(1307,117659959230487),(1308,837769589873303595),(1309,8928908745346887942176),(1310,837765749502435463),(1311,837755298705260571),(1312,8486186851289478258711),(1314,8486529193589024817254),(1315,1035926881885814886),(1317,32439284244505),(1318,25840670949393),(1320,1824012830908153922),(1322,1837523629790265410),(1323,222109000056931),(1324,66528238829641),(1325,74962256293718159898493070),(1327,127007485730951),(1328,113806701576207),(1330,963874236656394326),(1334,7584104490),(1335,16174039082),(1336,20106662767097666646072554816033570850),(1337,1085493966248665222),(1338,1085493966248730794),(1340,12617752729),(1343,11744403471),(1344,96218677100583),(1345,7896039728446342111318),(1346,14362001441),(1347,11745443879),(1348,136905506881717),(1349,7785373756),(1350,3959832605),(1351,12617949363),(1352,1482931),(1353,1049465169229701263),(1355,11745443855),(1356,123314861323729655803740198),(1357,247607957310063222529385119778),(1358,2029367053930761338907),(1359,1310781),(1360,30225580726326076968919074),(1361,32989308665903),(1362,14942159963120948363279),(1364,63228831481906),(1365,102266326843558),(1366,103916131229862),(1370,1089956879851757596),(1372,11141234734),(1373,66497856824778177679360139),(1375,932341341542989959),(1376,9187527987483609186358),(1377,133054732566642),(1378,50029926785046),(1379,122407096840666035289022479),(1381,102816082665614),(1382,6789212565475876470904),(1385,119856431865872),(1386,50033080877071),(1387,1080983767806246939),(1389,8043708243427744768027),(1391,8121000024),(1392,981902378725490711),(1393,16617195854582279560451134473835200518),(1394,15571148995),(1395,6107537434),(1396,16107307087),(1397,6826015967335553310860),(1398,133051376877661),(1399,837769592356388891),(1400,50033618018336),(1401,1837523629790322754),(1402,927827291252809756),(1403,131953878229050),(1404,132498063933478),(1405,463924643528040486),(1406,131955220652110),(1408,131955221282874),(1409,1080962878159519856),(1410,594245071879327059109264850984),(1411,9187573055923462537397),(1412,1121529913448792245),(1413,156546505898354161178027518096747805097990),(1415,6107578379),(1416,102265050841121),(1417,517971138664914991),(1418,32437740740622),(1419,16174915787),(1420,10470162465),(1421,12617719953),(1422,3959808029),(1424,6107578427),(1426,12349284497),(1427,927843781712404495),(1428,1040449725314367510),(1430,981883686357368922),(1431,10470228001),(1436,1117012566838542363),(1437,1116994972370542650),(1439,810742502202146832),(1441,8929075406574271570034),(1448,927827291051507744),(1450,136900540342417),(1451,9150666037730405482528),(1452,10201727009),(1455,1080977167850733616),(1458,8929075414271926919334),(1459,1080977166441234492),(1460,981888633891168346),(1461,119856432029789),(1463,8043708259920418963478),(1465,16443179189),(1468,8043708259918338588694),(1470,12349448349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad4065888509ad 0xa3c4d8827d036e 0xddc2b482dc84fb 0x1fdc2ce83ad0782) (w 0x5bc260801d0a3a 0x3740db84d509ae 0x13ac13e82bb0572 0x29c213ec3050852)) (q (w 0x151c15c840d036e 0x148c25c825704ba 0x1b543ee859d0a42 0x1a243778a0b06ca) (w 0xc1420c827d0e76 0x13bc276875684bb 0x7fc5b281b709aa 0x14542b385650752))) (q (q (w 0x147425c859d0b42 0x1cc439e87390db2 0x97439f86910dee 0xc9c1908173060a) (w 0x191a12ec17f009a 0x15fc232855f08be 0x97416082d509d6 0xb0423287450e92)) (q (w 0x1d5a13ec25d05aa 0x16741d484130ace 0x1d9a147c30b10ca 0xa3c33282b580d2) (w 0x1bdc34884ef09da 0x86425c851d0e62 0xa3c54384d4851f 0x147425c851503f2)))) (q (q (q (w 0x1ce436c80d913ca 0xb4c13e873f0e7a 0x366026825d059a 0x97618289690fed) (w 0x1fdc12e818916d5 0xc9c1908591060a 0x164438e427d81b2 0x1d22147c8650936)) (q (w 0x5fc4178447097a 0x1bea1d4c66102e6 0xea40c384198e92 0x36413e832702e6) (w 0xb0459d858684fb 0xea6026827d05aa 0x25621e5c1890795 0x14741e5896910ca))) (q (q (w 0xc1425687f68797 0x1e042c883cb064a 0xb5416080d90752 0xc6452243a984fa) (w 0xa3c32f8277064a 0xea439386d30a3a 0xb5416680d9009a 0xbda13bc27d05a6)) (q (w 0x126c093828f8a22 0xea618585910e3e 0xc6419281730831 0x1b5458183a90cc2) (w 0xb3416a82d304ee 0x9de06c804d04fa 0x199443285911419 0xc9c0c4876884fb))))) (q (q (q (q (w 0xb4c15a89e48753 0x1b6413e83a9059a 0x36413b873d0a3a 0x7cc04e404d809a) (w 0x276416890501f2 0x280206cc2d3118d 0x74c3ce80d9097e 0x24207cc1d7009a)) (q (w 0x3e42ab82bf135e 0x74c3ce80d91402 0x136026817f03ae 0x1b5a048c4471101) (w 0x228207cc663163a 0x9de0928665156a 0x9f639188a30e41 0xaea13bc96904ee))) (q (q (w 0x3d416a868705f6 0x257403a89b281eb 0x256406e853b11d6 0x9dc07a883102d6) (w 0x75c2ca896904fa 0x3d60b9804d02fe 0xc744fa82fb13dd 0x26c09b830284ef)) (q (w 0x11540e882af0bde 0x15640c482450492 0xc844e4853901ea 0x75c4e882770fde) (w 0x3d60bf8429009a 0x13407a887d0c01 0x14ea07ac1d7045e 0x9de4e382b30946)))) (q (q (q (w 0x1340eb85390306 0x2df20c1c0f502fe 0x60c216853904ee 0x1340eb817f01ea) (w 0x271c15984e481eb 0x164c27a82d30a72 0x75c117817f01ea 0x156429c40f5809a)) (q (w 0x1e7406c88c7059a 0x274407a81d3048a 0x1b62026c04d03ae 0x72c4d740d98452) (w 0x5fe4ec83ce81eb 0x60e06781850221 0x121207bc0f70785 0x2542d242298166))) (q (q (w 0x12d4048848084ef 0x1532048c16b01ba 0x5ba13ec193032a 0xfb455442af952e) (w 0x1a4c58b83c88567 0x3c00589dc856b 0xb3625087dc857f 0x2492169c4b913d5)) (q (w 0xfc458542d58abe 0xcdc199843e8753 0x23c40ce89048787 0x1b221e5c3670812) (w 0x143a204c657151a 0xbda20cc1970346 0x27442b0443f95b6 0x128e4c68a3088ab)))))) (q (q (q (q (q (w 0x7ee10081fb09c1 0x1d2c0b7807d0c39 0x1af407186408403 0x8061008b6e897b) (w 0x242272c85d13d9 0x13d637e8131091a 0x2594288c1310121 0x13940b9848d09ea)) (q (w 0x62427244f58952 0x13d625484f509cb 0x2232288c5110df9 0x14442abc955091a) (w 0xb8c05d4511891a 0x237403487010076 0x5ec0be86390c32 0x22344aa40bb82e6))) (q (q (w 0x12a424685110176 0x13944a440bb89ea 0x164c05d86c90952 0x164c05d86c915ee) (w 0x12d2272c3b30177 0x144622384f5891a 0x1c042b0c03b0155 0x186431c806911ba)) (q (w 0x14440b9817d02f6 0x106c25383b50952 0x2ee05d84e50aae 0x2ec36484e515ed) (w 0xcf425340bb8b26 0x8fa05dc0bb067e 0x1fcc30843b58382 0x133c402441b91c6)))) (q (q (q (w 0x13961018902894f 0x1b142abc12502e9 0x195a2c3c6490cca 0x21c1da45ef9106) (w 0x18840e086108c03 0x19d622b88868c3f 0x1452343c8d90881 0x734282469b95fa)) (q (w 0xdb40ea84e68a0b 0x1cd40e086c086db 0x1cd430086c08d3b 0x40608081568c03) (w 0x1c2236dc8610575 0x165439046df92da 0x1b6c2ad46e7824a 0x1ba61a984348db7))) (q (q (w 0x1bae32f830b0da5 0x2502016c02d03bd 0x92237dc2e505c2 0x28fa393c2451526) (w 0x17723a3c16b0e96 0x1b5a22cc45908ba 0x142a22ec7210b2a 0x2dc2e9450b9226)) (q (w 0x79411c40b7881a 0x1d462008824881b 0x2823aac1f51271 0x4142aa414d829a) (w 0x18c02a80a10076 0x28631286470e5e 0x41617182df1271 0x534051806d063e))))) (q (q (q (q (w 0x2842ef802b004a 0x198c31286470182 0x2860828326804b 0x1b418c81011139) (w 0x189433180250142 0x5ec0be81790c8e 0x2bac0ab402582e6 0x28e0368319113a)) (q (w 0x28c06a85611271 0x55c01d8b428183 0x28c08280c10222 0x3560a8831e8183) (w 0x238449c4101820a 0x4040a6c1110076 0x198c05181050182 0x5cc0be81790c4a))) (q (q (w 0x4140a640a3804a 0x3040a5831e8183 0x18943318069020a 0x940b9817d02f2) (w 0x5ec32340258146 0x4240554025804a 0x30603780a382b2 0xfa080c1f905ed)) (q (w 0x80c17c403f8716 0x53612987428213 0x139a1c5c241079d 0xfb4240456183a6) (w 0x1d0e1f684848bbf 0x84410a809500bd 0x84c431805e8eaf 0x1d7e13086d480bf)))) (q (q (q (w 0x21223b3c4fd15c9 0x1aba3b4c4fd15ca 0x1dbe3b986d31256 0x7760ee87470d99) (w 0x2b8a3a3c35109a5 0x126424b8485161e 0x180c3268355069a 0x26bc04d434d872a)) (q (w 0x151a1aac7a50396 0x146224bc4c70982 0xd3224cc191032a 0xfb430184970656) (w 0x5c2195c3950932 0xc443f9434d810e 0x23c01c80a8892f 0x1de646489f48c07))) (q (q (w 0x1aa23bdc4471061 0xb8458446a9852a 0xc34187867c8f17 0x1e5617083208f23) (w 0x5ba3cdc5930c75 0xb412247ab946e 0x28dc562402d8492 0xc9c212818b0cb2)) (q (w 0x1f9c2e38a850c76 0x32c13d44258c76 0x12fc0f788bc8b8f 0xb7c54141ef9306) (w 0xc940c587e68f67 0x2a1411a87aa8f6f 0x7ba11ac69f0f6e 0x1094370863b0b6a))))))) (q (q (q (q (q (q (w 0x704388879b046a 0xaaa0f7c69f0d6e 0x1adc3db81ef146e 0x20320f7c4250582) (w 0x1c5c3cd8715134a 0xc3c3c8897d0f66 0xb0431d81ef063a 0x151424241ef884a)) (q (w 0x186a11ac39513d6 0x28dc1f18a651636 0xc7635b863b0556 0xc741608a650641) (w 0x124c433431d8c76 0x1c2c38a8717084b 0x16d631d85930b2a 0xb8433e820b0489))) (q (q (w 0x7bc2da8a110642 0x16d618e81b70c76 0x16d418e81b71299 0x1c5a0f7c63b03de) (w 0xc760f78713102e 0x1e4419082c10afd 0x27a4512853b09d2 0x7bc389863b063a)) (q (w 0x16d63ea853a863b 0xc1418882cd0cb1 0x18ec2da82c10642 0xb3638a81ef0e26) (w 0x7bc389898d0059 0x1bec3c883208b6b 0x29d4387820b131a 0x1c4c31d82cd0e2e)))) (q (q (q (w 0x29ba166c31d03de 0x16d40fc861b8972 0x1c5c38881ef0e26 0x1c5418e82cd0abe) (w 0x7bc29d8712859b 0x1c44589871483df 0x1adc0f784e9063a 0x18ec2c982cd0d3e)) (q (w 0xb361ca851683df 0x5b40b780eb023d 0xc541898940863b 0x1ad41f689e68b6b) (w 0x80c484463b8d72 0x174a33ec23d047e 0x206c059840b008e 0x5b400c8ae710ee))) (q (q (w 0x12d41be812302d6 0xe9e1d383988ba7 0x1a7e224844d0bb9 0x166a35bc3530865) (w 0xf843c9470b8abe 0x1dc436a43dd87ba 0x126c3ee470f8b26 0x1c4e18689c88e23)) (q (w 0x1e4634b8ae10865 0x1e6e36180250379 0x1eae38f81310da9 0xbe23d9c0470b45) (w 0xcc428947b784c2 0x62c05547c9865a 0x1f5622d80a48f9f 0x190a158c2b10a6d))))) (q (q (q (q (w 0x2494390453782f6 0x1bf23ecc54b07da 0x21c0b646378c6e 0x10ee21d829a8fb7) (w 0x142616d85090d45 0x142415e8a210a51 0x9b413a861705b6 0x1d458a426d8562)) (q (w 0x14263e386dc84eb 0xd3a351c2d1160d 0xb44137856f0db6 0x15be3b386f0869f) (w 0x14ea36dc8170d81 0x154c2944767938a 0xaf415d89db11f6 0x1c7a294c04d05ae))) (q (q (w 0x1faa2a9c5910e1e 0x7c41a786cb06e2 0x182c06e87a90b22 0xb5c190832702e6) (w 0xa740e7470f809a 0xc843878b6513ae 0x14a402682d70c16 0xccc19a83d0839f)) (q (w 0x73e0e781d687a3 0x1e2c4cb83891099 0x26b2137c26f1512 0x22dc4e88597069e) (w 0x13416b860b03e2 0x13521c4c1cf03ae 0x12e40db85298f62 0x16443838b650b2f)))) (q (q (q (w 0x182c38188b70712 0x73c0eb804d05ae 0xe260e7804d131a 0x632387c2d70099) (w 0x216c081843b0b9a 0xc5c0e882bb0a0e 0x2ab454886a9053a 0x1c3c30583270642)) (q (w 0xc844e889ad009a 0x6a4365443b8e1e 0xe244e8843b0356 0x281a0d5c1cf03ae) (w 0xae40e581d10e26 0x1ea40eb83e704da 0x6ac0e7c04d05ae 0x9b615882bc8357))) (q (q (w 0x200a158c2d7132e 0x12d21b4c09706d2 0x9b415c4389889e 0x10ee266855884db) (w 0x62c283c2e3063d 0x2de19780b68ab3 0x1e42060c1850181 0xcbc1d446a98852)) (q (w 0xea62bc8464865f 0x1e17182df000d 0x2261eb83e30111 0x1e62232c0ef0dd1) (w 0x23da365c907005e 0x207c39146e98612 0x1fac192470f8cca 0x17c651685f08e27)))))) (q (q (q (q (q (w 0xae23c5c1cb0065 0x15e44858acd00ba 0x92a15cc04d05ae 0x23ec3ce88f513aa) (w 0x13416b81d3143a 0x275449d88b68f23 0x1340eb82b105ae 0x265c15e80c31286)) (q (w 0x30e02682d70356 0x5cc29283d70aa5 0x1d445b8327053a 0xb5c06189870356) (w 0xac602681d70f22 0x9bc15c87eb116d 0x1e4406181cb009a 0x1492137c2b103ae))) (q (q (w 0xb5c4c3826f16e6 0x75c061804d0f22 0x9be57481aa8187 0x1f544d0803f0149) (w 0x72c14e82b900ca 0x30c0458003130e 0xb5c193818b116e 0xc6a032c26f009a)) (q (w 0x1945568243041a 0x22c45b83270312 0x9bc061804d05ae 0x75a032c1d7039e) (w 0x19402682d70c16 0x194334804c80cb 0x1d42a8832680cb 0x13416b82bb01ba)))) (q (q (q (w 0x73c190831b1522 0x30e032804d05ae 0x227418b83550571 0x6ac1dd89d50186) (w 0xb5c01880330642 0x292061c065009a 0xfc0c6821500a6 0xa7415d885b0206)) (q (w 0x7445158a91062e 0x30c12582490f4a 0xc842bc890b00ca 0x73c0188033064e) (w 0x108a018c04d05ae 0x1ae201fc54b0fb2 0x582026c63d01c6 0x1460a1813f00a2))) (q (q (w 0x45c08a818b0079 0x1960c3885c807b 0x1b22061ca2503b1 0x279a08bc6fd0262) (w 0x5cc4be413f8262 0x1eac1eb811682c3 0x28bc302816c8357 0x14005809a8397)) (q (w 0x73e24a85d28137 0x60a0e8c41d0aed 0x21c382418381e2 0x146028815a83af) (w 0x1f020ecc4930df9 0x3bc35f420d812e 0xac601881ee84df 0x10bc497897104dd))))) (q (q (q (q (w 0x2bcc25a42b98862 0xd7c3b087e88577 0xb5e098828e857b 0x6d218dca2d0c09) (w 0x2bbc35c41b5937e 0x23ac0de865086ab 0xf3c02c83ca86bf 0x134a20ec74f0eba)) (q (w 0xc432843838706 0x164405d4423858e 0x108e21186288177 0x1352292c2e112f1) (w 0x11022a8c1ed03ca 0x1b4a231c3fd08c6 0x17f427d45538972 0x174e3b5899889f7))) (q (q (w 0x137e17a84df05ed 0xf320fbc1f70719 0x27e4386438d8c0e 0x131c26087190e5a) (w 0x1816227842e8bfb 0x1f32303c07b0c45 0x124c38546698056 0x1d3e2c984be8e1b)) (q (w 0x296a3b0c8ef0955 0x143a3b5c02f03aa 0x254a3c8c4e303ea 0x108c160852f164a) (w 0x12b440686648f3b 0x1992256c6650f3a 0x295a256c4ad10ce 0x80c3b98765154a)))) (q (q (q (w 0x2a941da84ba8ecb 0x9442d581a10b6e 0x80c2c48765049e 0x227c4c885aa8b13) (w 0x2464152817111de 0x8fc0df81b91536 0xc5c18c80108b6f 0x1de63bc83248ecb)) (q (w 0xe2e48283670715 0x202443e81f51281 0x1c9a3cec9d1064e 0x65428a47a5929e) (w 0xf541cc47c18322 0x179c249849f14aa 0x1f1e1228032893f 0x2c923e6c44f105d))) (q (q (w 0x1f560c5887d020a 0x1f5431280251499 0xc4453c47d58d56 0x1f6437386628fb3) (w 0x1e0c36146e78faa 0x9437386470062 0x155c33d86628fab 0x1b9c32380310d86)) (q (w 0x1c822abc5950e42 0x6243318595158a 0x38c31280250aae 0x1b0c35587d500f6) (w 0x155e37386470062 0x21c2373c07b0f05 0x137c1554721860a 0xc9419383050582)))))))) (q (q (q (q (q (q (q (w 0x1b0c37386aa89bf 0x1622373c0250062 0x38c0b581291232 0x1cb4379868d0e76) (w 0x80c01280310d86 0x1f56530816e8f07 0x14ec44e83170ea9 0x6240348783064a)) (q (w 0xc43618a4b0cc6 0x1b5c35586e70c4a 0x1a407c46e78aae 0x1aac0c58327020a) (w 0x3e637386470aae 0x1cdc101807b0769 0x1b5c01886c30d56 0x41607c86250aae))) (q (q (w 0x1bcc34682030b6d 0x1b0c355807b0e5a 0x18942ab86d70062 0x3e608284d101f2) (w 0x116425a848f1055 0x8a40b5410587a6 0x61405142298256 0x49458a845c8147)) (q (w 0x222428b445d8cc6 0x189404983cd0722 0x404124455781f2 0x198c091830b01f2) (w 0x198c0b982750dae 0x1d9c1e741018dae 0x1d40b642758496 0xfe60d483f88b6f)))) (q (q (q (w 0x12d2331c1871191 0x27d4080468d88ae 0x1bec4048321113a 0x14e439382270876) (w 0x1cbc29d898d102e 0x155a355c03101f2 0x1cec1eb87070a3a 0x4022abc6250d56)) (q (w 0x202419089f5062e 0x1c9c113843b0df6 0x14ec4c688170a72 0x1cbc2ab83e30e76) (w 0x28ea080c03101f2 0x940c5818915da 0x24e22abc1010e7e 0x155c40483250456))) (q (q (w 0xf5c39d85391586 0x1e1432345578e0e 0x7d403a8b250c8f 0x1cec29d85571366) (w 0x3e43838ac307ae 0x20d22abc0310d86 0x1cdc1b38715089e 0x15d429d873b0f3e)) (q (w 0x92c1e781b70696 0xc436180f90126 0x4062ab81010e7e 0x15d612589c5079d) (w 0xf241e583b108cd 0x11721e5c9c511ca 0x91411380a1030e 0x14e437a872f0796))))) (q (q (q (q (w 0x25401285b700ea 0xc429d8575012e 0x1e6c38a864701f2 0x1cec29d857500ea) (w 0x155c080862507c6 0x9607c80310d86 0x92050c7710c65 0x164c01240f98b22)) (q (w 0x123c24887928203 0x96412f85888797 0x250212ccaa104c2 0x18bc19388091316) (w 0x9431982611542 0x18ac2c8859500d2 0x5cc320863f0c6a 0x2cbc5ac80310c62))) (q (q (w 0xbdc0f081fa88bb 0xc14075862d05ea 0x217419284df1012 0xc4318863f0c6a) (w 0x2cbc22e863d0262 0x7e44a841e182e6 0x2024182862d05ee 0x4c40348327114e)) (q (w 0x5cc597845d0c7a 0x1ad20f0c1e10c5e 0x189a03ec61100fa 0xf8c30f41fb82fa) (w 0xd2c42f42f58d3a 0x14341c282b488cf 0xe1623384d8856b 0x5b2233c79d0a75)))) (q (q (q (w 0x1992248c11d152e 0x4cc248850d82f2 0x2afc01a87c28923 0x15d642f85188aaf) (w 0x26641a583ef1025 0x1ce429d873d0972 0x9140db81cd03e6 0xb20e6c593004a)) (q (w 0x7ce26881cd1432 0x189c0bb85b50cc9 0x1c8c39980750126 0x7cc12482458b2a) (w 0x3bc15741f3839a 0xd9c18987170a1a 0x7343f583cf13ca 0xbec50e86c5048a))) (q (q (w 0x7ce0f98739039a 0xc0c13883e713c9 0x7ce24881cd03e6 0xb441288530e2d) (w 0x9cc47a80cb0d8a 0x2c00286f904ae 0x9143f542af8582 0xabc181829513ca)) (q (w 0x73624881cd03e6 0x1ce20f9c5570bfd 0x203a122c0950ba6 0x1c5c1f683cd0722) (w 0x6dc12283cf06ce 0x940f98095049a 0x7342ca85930e46 0x19342cc8546839b)))))) (q (q (q (q (q (w 0x175a0f9c3950a26 0x17042df83570d4a 0x8261ca85190412 0xfac1048049104d) (w 0x148429181f307e6 0x1c8c1ca85190a26 0x164c01285950972 0xbac39886f70e72)) (q (w 0x7ce0e68709045e 0x22e047808b0bfd 0x1cf2104c17308cd 0x826384820907ae) (w 0x1e4c326840b0969 0x8409785a30796 0xf541e983c502da 0x1cc437b807502de))) (q (q (w 0x165439183950d22 0x189c04580ad0e12 0x28aa045c209114a 0x9cc15b82d9059e) (w 0x3bc07286c50c92 0xc72056c0dd0e66 0x33c2ee86650a1a 0x103c39e80cd09da)) (q (w 0x15342a4853d07ca 0x136426982a509d2 0x1cc437b80750696 0x25404b85ff0d22) (w 0xf24071864901ba 0xe4407b86c50602 0x146428a83ab0a36 0x241439c80250972)))) (q (q (q (w 0x25c2ff80ad0e2e 0x12fc120820b012a 0x22c0e681f90b26 0x25e04581cd05fe) (w 0x24c04b81fb02dd 0x237a045c0750116 0xc4c069815700e6 0x602039c1af0266)) (q (w 0x6cc0b980730ef2 0x5cc42e8b2e80e7 0x64c0c782ac812f 0xe7c45a8098815b) (w 0x33604386dc8133 0x12fa07bc55b0049 0x14fc13d41578a7e 0x8261fe80248303))) (q (q (w 0x92122c53f080d 0x14fc2b9424d8806 0x9ee29f888e84e7 0x27ea157c53f0d59) (w 0x14fc50542b78a7e 0xb6629f89fc859f 0xea21abc53f09b9 0x14fc04e43a98a7e)) (q (w 0xd9629f8364813b 0x1b7a1f5c53f1155 0x2a2401243ef8a7e 0x100e29f8a0887fb) (w 0xa62203c6a30049 0xd3c01242998a7e 0x2ee05d8024869f 0x17f201fc53f007d))))) (q (q (q (q (w 0x118c01244918a7e 0x118e29f85c6804b 0x49c24d830b051d 0x16e02d8aba824f) (w 0x1c0a147c2cd0d69 0x28cc28a44bf9236 0x113c39144dd859a 0x7e428d84dc8a1b)) (q (w 0xc453989ae8a43 0x844295853d8006 0x89c2908595042a 0x148628d81f9097e) (w 0x84402b81d30495 0x34c0af453f844e 0x155e16089f081a7 0x156e130890d05e6))) (q (q (w 0x155e2bf85570b39 0x156e2ad8a0f0d8a 0x156c36c855f0aad 0x14ec27489af036e) (w 0x146c295853f102e 0x89c108852103f2 0x1b2416686cc8a7f 0x156e07782ac8aaf)) (q (w 0x2944b5457384c2 0xc9416f8173102a 0x138c280843b0642 0x55c25180c311fe) (w 0x15c02980030a42 0x14ac10782fd0b2a 0x14e01882270a7e 0x166c385870f07dd)))) (q (q (q (w 0x205c2ca851b12d2 0xcf44c0819901a6 0x84c29d85010876 0xedc295852102ae) (w 0xc0417e852d0f96 0x14e1138053042a 0x195a02bc2cd0e45 0x11fa061c49b059a)) (q (w 0x3dc1f2887715ea 0x14ec06189af09b6 0x7e428d85570a7a 0xd143bb80f90a56) (w 0xa5c02d828d0f96 0x10ec14a82150a5a 0x40411382111316 0x28b417b40c380a6))) (q (q (w 0x1b3432d830b041f 0xa5414b805b0186 0x8440fc898b0876 0x3e411382150a5a) (w 0x1a9a02dc0530202 0x84410a80f50c16 0x30e113852b0202 0x111c06e84430561)) (q (w 0x17cc2c182ab0896 0x12ec27481b7138a 0x10b4268853b138e 0x1b8c38c86b90a2a) (w 0x14ac10881f90a36 0x3e411387cb074a 0x14c02d80c30202 0x37420280f681eb))))))) (q (q (q (q (q (q (w 0xa3c15382ab04ae 0x15fc2c1855d088e 0x271426d800b01f2 0x146c27489af036e) (w 0x40410a821103f2 0x30c11387cb068a 0x14ec07a805300b6 0x84421682270a56)) (q (w 0x14c08082270a56 0x155c166843e80b7 0x14ec1fc843b062e 0x14ac10881f90a36) (w 0x40407c8305044e 0x16c160832100a6 0x1554182820e81eb 0x18f429e8a250642))) (q (q (w 0x3d436686b9058e 0x133402d82c10186 0x84410a80f903f2 0x89c029852b0202) (w 0x16c02b870880b7 0x14c07c81f90a36 0x101c0f8834e80af 0x14ac40b805680b7)) (q (w 0x77c4e340c3844e 0x16c10a80030186 0x404108898d0876 0x3e4113852b00ae) (w 0x20fc3ba405380a6 0x23ac32f40578696 0x10ec0698073107e 0xd2c1db852d131a)))) (q (q (q (w 0xc040cc809300ea 0xa6c214805705fa 0x14ec27483411076 0x16540808213079a) (w 0xec41e48a1f042a 0x14c11387cb067a 0xad40fa832080af 0x85417e859500ae)) (q (w 0x89c0298a1f0a76 0x374336835e80af 0x16e475816f0cb2 0x5bc06e866d15c1) (w 0x10ec069807300b6 0x55c02b838b144a 0x165408082fd05fe 0x1d404981990602))) (q (q (w 0xf3441d82150426 0xcf41d883b7143e 0x14c113852d0f96 0x15e4cc86d280a7) (w 0x14e11380530a55 0x16e05e814302b9 0x1ce3698b130d5d 0x182061c2610211)) (q (w 0x12844f040618682 0x1afc51b86b681a7 0x111c0bc882e81eb 0x11c3a141438ca2) (w 0x7d633d814283e3 0x83e0bd88d50c61 0x554471803b0f9d 0x5f410786310c22))))) (q (q (q (q (w 0x5560a1851102f6 0x7b418483070b65 0x283c40687dd0afa 0x1b14223866b0d76) (w 0x12340aa84b502f6 0x5560fa86af088e 0x111c0fac83d1019 0x5ec318420f8d8a)) (q (w 0x84e0bc86508423 0x2a2113c17d0c21 0x5cc06a428f82e6 0x5cc05540d58426) (w 0xc7c4df8764852f 0xac10986bd0282 0xad614781730222 0x3f40ac81550175))) (q (q (w 0x2c031808d00aa 0x46c088802b056a 0x18e147821302e6 0x18c0b980d50155) (w 0x23a4036829680c7 0x23a2031c0630426 0x5cc471831f00d2 0x89c031803b0426)) (q (w 0x5cc40440638422 0x3742438a368157 0x35603d892a8177 0x46e0d4820b0059) (w 0x55635787710d71 0x3616f82e30019 0x1e0200ac17d0029 0x5e432d4159889e)))) (q (q (q (w 0x84e173856c8423 0x1afc3ae847108de 0xd0451c851d1236 0x50c2ca8695068a) (w 0x1d7432742278736 0x4d40a0428f8946 0x11dc21b80990916 0xf2441d8157051e)) (q (w 0x1acc1a084a50736 0x245a147c1430d7a 0x1acc23086c5141e 0x28e214bc4470d7a) (w 0xdcc1c887f10b2a 0x8bc14786bf052e 0xad62fd888a851f 0x12742be837f0bf1))) (q (q (w 0x1b1450784b5075a 0x1ac435d84d10946 0x55c360844700c6 0x8bc360828f05ff) (w 0x12ac1778920851f 0xe4440985170a82 0x16f40a081350916 0x184428e84d114be)) (q (w 0xf7c3c985d507c6 0x1ac435d83ad093a 0x11b4318846103de 0x10542ca86af0132) (w 0x50c35986bd0692 0x18c22384b5091a 0x81c1cc43098776 0x1afc4ba891b0a26)))))) (q (q (q (q (q (w 0x11e42ca86af0612 0xf7c3c985e50a3a 0x18c25a83ad093a 0x1ac435d83bb088e) (w 0x246c43585128613 0x179428e86bf12ea 0x199c22a87930d82 0x1ac435d834306ea)) (q (w 0xcf60ab86b50d66 0xd441ac87610f25 0x13f4560897509a6 0x1654357853b09d2) (w 0x1ad419e83090d82 0xeb4358866b0d76 0x11b4318846103de 0x12d424e86b30d7a))) (q (q (w 0x18c22388310d72 0x111c07a81ee8613 0x1af42368461102e 0xc241eb86c10d66) (w 0xfa4209854681eb 0xcf61bf87468613 0xfc432a86e904cd 0x151c2a4857d0502)) (q (w 0x1764507880d0b92 0x1afc4ba8309067a 0xeb4358866b0d76 0x1b142238063096a) (w 0xe8414382c88613 0x17642e785fb1116 0x20342be837f03da 0x1ac435d849d141e)))) (q (q (q (w 0x7b636283ad088e 0xad2164c3ed0b79 0x1ac435d8a51141e 0x3fc23942b58d8a) (w 0x13a40ab882d03da 0x1ad42688a0f0afa 0x1b142238063096a 0xa5c360433d81ea)) (q (w 0x83c0c4861107c6 0x83a14bc0f50286 0xcf4184434381ea 0xd0c0c2861107b2) (w 0x50c14b81ef08e6 0x61410740f581ea 0xa5e07a80610286 0x18407f84b903d9))) (q (q (w 0xdfc19d85eb1132 0xe9435d86c50afa 0x283c25a849d0d62 0x10a403184471062) (w 0x214207fc0f50c9e 0x20c435c80f5044e 0x25d20f6c44700c6 0x1afa113c1ed05fe)) (q (w 0x3fc2bc82ff05da 0x17ac52885fb044e 0xa3c35a83d50676 0x20c435c869503da) (w 0x111c25a849d0d76 0x1ac407a83a500c6 0x18c418897e81ff 0xf5c36d41ed888e))))) (q (q (q (q (w 0x4e40a042278d6a 0x3043018139826a 0x12341ec8611030a 0x3062238063096a) (w 0x5b42ee80ed113d 0x1d424e83e10866 0xf241e686110696 0x30435a839b0e9a)) (q (w 0x50c358866b0d76 0x7b435780ff074a 0x3d41a2834108e2 0x111c03181ef096a) (w 0x1e4c3d98742830b 0x4c41bb802101d2 0x1aa41328771091e 0x7bc25a81850d72))) (q (q (w 0x1ac433586bb088e 0x1abc07a83a500c6 0x151428c418583da 0x11402382f9090a) (w 0xa3e03187710262 0x168c08283dd1381 0x38406f828f0b5e 0x12d43b8874b091e)) (q (w 0x18c358866b0d76 0x1abc07f822f088e 0x614234863103da 0x416307822681c3) (w 0x1ad404085af0575 0x5ac00b836901be 0x1aec08e813902da 0x3d40a186b10cd6)))) (q (q (q (w 0x614234863101fe 0x111c03180e10d72 0x91c01380a485db 0x1bc04784f3042a) (w 0xf641eb86110d82 0x1acc00183690d6a 0x274a013c3450682 0x1d32037c98d03be)) (q (w 0x1b041eb86b50736 0x22ec1e4406f80de 0x18441ec86b50736 0x414176802700de) (w 0x11a407086b9094a 0x3fc07a8143030a 0x10dc1e3402783da 0xda41e483cd0272))) (q (q (w 0x83c35a81030736 0x193c07f81430182 0x12d424680f500c2 0x1862238063004e) (w 0x1d414b83cd00f9 0x1ae40f686af0ee2 0x1be031802700c2 0xe441ee82290b45)) (q (w 0x6414b806f0c22 0x1dc43a5828f091e 0x9c25a80610d72 0x1aec22381ed0d5e) (w 0x9e03186b10cd6 0x1c6c249857b0fed 0x29e4320406181f2 0x111c267873308be))))))))) (q (q (q (q (q (q (q (q (w 0x1b44093865d00c2 0x1c6c24987f7060a 0x2744395406181f2 0x2c942b8406180c2) (w 0xb0448582c70c82 0x12f2037c0310d7a 0x1bc51487a905ce 0x1b4401880610d7a)) (q (w 0x1ccc15b8a12811f 0x6dc2718a47011e 0x132c264806f121a 0x6c403086d10d7a) (w 0x14d40d681b30062 0x1902030c4cd0996 0x1ea417384471172 0x1cac43a82d9099e))) (q (q (w 0x40438d849313a2 0x6c40d680610b2a 0x94c06a40618366 0xaf41ce83c880df) (w 0x3742b1408f80c2 0x3560a480328183 0xc4062866901f9 0x38421e80c081c3)) (q (w 0x3d60bd86328183 0x3fe244875901c1 0xcdc21e84390839 0x9ec1a286928207) (w 0x3fc0708439087a 0x3fc104808e81ff 0x23e19b80e1087a 0x41630988550c39)))) (q (q (q (w 0x158c00a80f316b1 0x23c21e80c501ba 0x404338401581c2 0x38421e83ce824f) (w 0xed410181268273 0x4e403a802b0bb6 0x23c08180c50066 0x30403180e101fe)) (q (w 0x10f400a85cd0062 0x34193401581c2 0x3ec0c38a790632 0xae03080310006) (w 0x23e34e82310299 0x28a409880f90d01 0xc94188867109be 0xca40c382c10066))) (q (q (w 0x30601881410ba2 0x31603080651281 0xac06e80f30181 0x1a060c2df018a) (w 0xc406080fd10ba 0x24c2003c061030e 0x1841a440c18312 0x46030801081c3)) (q (w 0x22d207fc06108c1 0x18430b410380c2 0x4e60308940824f 0x28aa0a1c06113e9) (w 0x1842da414d80c2 0x176030805c830b 0x2620d6c0610ec9 0x184006409980c2))))) (q (q (q (q (w 0xc9c4c58138801b 0x205c0ef40619012 0x15fa0d8c031131a 0x1efc35341b38546) (w 0x8263dd87c883db 0x121a030c85d00c1 0x31200ac859002a 0x56a107c66311ba)) (q (w 0x204a09ac103026a 0x8243778331065a 0x204097816c82b7 0x56c06f81208413) (w 0x48605b843081bf 0xd2c1b3883503dd 0x94e3cc81ee848f 0x56c0b78ac702d5))) (q (q (w 0x4ac00e85e284f7 0x5ac21a844d0086 0x56c1f6826502de 0x3ac2a882a8851f) (w 0x144c10f85c1077a 0x12e42a1847d0a32 0xa5e0ad812b025e 0xade07581c51015)) (q (w 0x13c426983790af9 0x65457d8684858f 0x1f441e542d9831e 0x56c25a83d50412) (w 0xbe60fc82f885db 0xbfe00a84690139 0x10ca184c1790cc1 0x7142d643298782)))) (q (q (q (w 0x3bc42982ad0512 0x23240d6432d82b6 0x2c0a198c1871032 0x5c219dc2e305be) (w 0x3c4220433d83ae 0xd060ad877e81e3 0x21a1c15b0b51 0x56c2d6400182b6)) (q (w 0xd3e0ad85ae8693 0x17621a8c15b0dd9 0x56c3c9435982b6 0xda60ad85dc86bf) (w 0x169a1b9c15b0b45 0x56c208437582b6 0xe760ad88ac8717 0x227a1dbc15b0989))) (q (q (w 0x56c2e043c182b6 0x6ee0ad81ba878f 0x295208fc15b023d 0x56c55243dd82b6) (w 0xfc60ad87d087d3 0x23ba1fcc15b09c1 0x56c135440582b6 0x101e0ad845884d7)) (q (w 0x1a7a18ec15b0639 0x56c0e7441182b6 0x104e0ad89c0839f 0x127a15dc15b0575) (w 0x56c235441582b6 0x9660ad8258883b 0x2a821e5c15b0795 0xc4471415b82b6)))))) (q (q (q (q (q (w 0x5160a285f0885b 0x106a015c00b0055 0x198c062441b8062 0x10c651e8aaa818b) (w 0x8020e7c179039d 0xa64412420185d6 0x1542d24299802a 0x1d4046867c886f)) (q (w 0x6a60d481de8873 0x464173860503f5 0x3f40f7817316b2 0xe1c491834b0062) (w 0xc14d800b07ca 0xc920efc5a5011a 0x77c089848b02a6 0xa6c491838716b2))) (q (q (w 0x3f40b9808d073e 0x169401880030016 0x91407c40fd90d2 0x2304005800f0132) (w 0x3f45ac8b1901ae 0x1694027808d073e 0xc64006409982e6 0x40a006c15d064e)) (q (w 0x2d6458c800d057a 0x1694027808d001e 0x145a027c09902e6 0x7c1a785e70732) (w 0x2bc3eb818f0462 0x1dbc039816f02da 0x10e4047861e803f 0xe9400f408f811a)))) (q (q (q (w 0x14ec070851b09d2 0x1dbc04787e90a72 0xfec2ca8157120e 0x3c00184790776) (w 0x9dc01980310082 0x3e402785a500ea 0x1a64220401f873e 0x1d743b7808f0766)) (q (w 0x3c00f85950916 0x9dc0198031073e 0x7e02785a500ea 0xc3b784b3011d) (w 0x1d413b8033073e 0xc400f85950b4a 0x1d40de87f48007 0x1054385408d811a))) (q (q (w 0x28e436283510a2e 0x146c0de866b0d76 0xc04684a30a72 0x1042ca80f902ae) (w 0x169403a82770066 0xc400f81ef009e 0xc2c17b4003886e 0xcc51c86510d5e)) (q (w 0x13e1b9835e803f 0xf1a046c29f0805 0xe544f58513043e 0x266194816e811f) (w 0x18b206bc3730b55 0x23242a740fd9012 0x40e5ac817310ba 0x237442e88c9167d))))) (q (q (q (q (w 0x15bc28e82cc8227 0x9e433c80f70aee 0x1a0412081af07a2 0x3e447f84e7042a) (w 0xccc19b819d03f2 0xac20d7c199067e 0xab406e80ef0f2e 0x139c0db867104c2)) (q (w 0x77e0ce81990666 0x1acc0fdc561042d 0x664199819d03be 0x77c0fd81ae83bf) (w 0x6be0cc8333033a 0x37415641df8b2a 0x14643c485450f2e 0xe54080832b0c9a))) (q (q (w 0x6dc12083d10cf2 0x6740fc88ff09ce 0x5040d781990666 0x77c34084930062) (w 0x77e29c86f0835f 0x77a0fdc5090331 0x6a412541df930a 0xf4c02741a9842a)) (q (w 0x77a10ac449089a 0x6640fc80f900a6 0xf120ccc1af0bb6 0x12e408041df86a6) (w 0x176c1ca81f90a32 0x66434081fb035e 0x19c4249888c835f 0x7ec0cc8681035e)))) (q (q (q (w 0x6be3af86c08333 0xd3a0fdc965022d 0x641f98369072e 0x5ac2408ae70906) (w 0xd7a10bc12511d6 0x115c1af421f8d1a 0x8c610483f105da 0x3f2122c9690841)) (q (w 0x1a40bd817302c2 0x18ca07ecb2f16b2 0x4040bd8b5903c2 0x18cc09887ec82c3) (w 0x58445383050622 0xc4031845d0c7a 0x6820b0c17b165e 0xdd42f041e187d2))) (q (q (w 0x9e6256866084ef 0x6d646e80690369 0xae079802b0345 0x4640a981510145) (w 0x60c01581110296 0x6d42ac803b05c6 0x2a2015c17302c2 0x15418f8051020e)) (q (w 0x1b40ae805b017a 0x2da418f82df165a 0xac0b981610926 0x2c6c0b0403b891a) (w 0xb9c40689e480a3 0x3e425783270582 0xec02883170632 0xee015816102e6))))))) (q (q (q (q (q (q (w 0x3e42c587dd13c9 0x58418283170632 0x58458d803b0056 0x1e003832680ab) (w 0x3da02dc855127d 0x11a40e889e50fba 0x1c02d83e50882 0x6b45b4868f13fe)) (q (w 0x14418283170632 0xc40b9803b00aa 0x5cc33d802b02c2 0xae0bc814e800f) (w 0x1c01589bf02c1 0x9e201dc8a7133e 0x1c0b081790b16 0x26fc015403b8076))) (q (q (w 0x1fdc07c896880a3 0x1c0bc8661060a 0x8ac29c803b114e 0x1c0b08051114e) (w 0x40c58c40078156 0x382003c0070077 0xa40fb405186c6 0x412014c1190886)) (q (w 0x90c019405595a6 0x1b6049803280b7 0x28e22189110889 0x68425882210b41) (w 0xf6c1db83590a66 0xb0c2be83df0ad2 0x2a62278583058a 0x120205ec2e70b1d)))) (q (q (q (w 0x1254079c16b1162 0xb142bf40f7824a 0x14e02985388207 0xab2082c0850781) (w 0x5bc03a8107939a 0x4660c480608223 0x14ec39387a50ead 0x52e095816a824b)) (q (w 0x54600d801d1331 0x12e024804b0a31 0xca0a9c1e90819 0x1414019415d8416) (w 0x60e1ec841a82c3 0x4820d1c76b0065 0xddc00e8043075a 0x10cc0b5816f096a))) (q (q (w 0x486132867f0e32 0x104a0dac2650d99 0x17541e541d1803a 0x12d434b83770592) (w 0x7de132863683d3 0x6ba105c2490065 0xd242dd41af87ae 0x4b40b84243838e)) (q (w 0x71c2dc83750102 0x98451482ad058a 0xa7e1f1841284cb 0x104407480ed069d) (w 0x7a60f4828f15ce 0x1a1438e826f051d 0xaf61ed832e84df 0x6dc48d87bd1385))))) (q (q (q (q (w 0xcac35c42c983f2 0x6440c7823e859b 0x7a40f8877085db 0xfb413e86af06aa) (w 0x7a4077828e83d3 0x7bc1f6849104fa 0x7c6421863a83d3 0x2a209cc2250271)) (q (w 0xe2438440a989d6 0x2b7c398422587ae 0x19440e786b88617 0x73e35d866b0d5e) (w 0x1b6435783d50461 0x5b2118c3d30d9e 0x115c1b4431795aa 0xf5433a864c8633))) (q (q (w 0x20c436786d90712 0x4c409583d30926 0x9a41f485c8863f 0x65e0cb890484d3) (w 0xca614180b104d1 0x36219bc77b0029 0x1cf219fc447002a 0xaea112c389044a)) (q (w 0xf4c1ea836908ae 0xd6652c82b48577 0x5aa1b1c0eb02dd 0xd3a082c16f020a) (w 0xda608280eb01ce 0x1b521bbc2f10559 0x12fa1c3c6d90742 0x2a04019439789ba)))) (q (q (q (w 0xece040816c873f 0x145218bc131062d 0x14521dbc1ff0a46 0x10421e2c1ff0446) (w 0x24541c643f387b6 0x2462498090871b 0x1f4a206caf10d71 0x21404086b708a6)) (q (w 0x2a1424281df02ce 0x263c1ca83ad000e 0x59e0038a8505b2 0x2420efc08506c5) (w 0xfdc40742d98262 0x10ca1b1c4291062 0xac41a980ef0822 0x41a785eb06c6))) (q (q (w 0x8a41e9820903be 0x1b4c36486af072a 0x122a114c6cf0cde 0x11a407d4353891a) (w 0x2400987970786 0x6440ca8a6c86c7 0x7940c78242832b 0xf0e41889568487)) (q (w 0x18743f98b5516d1 0x2c020eec74b03ba 0x27c0ee43f7902e 0x162c02a42018402) (w 0xf9409f804d07b2 0x15606e80310882 0x111c23488310099 0xf9459086fc827f)))))) (q (q (q (q (q (w 0x37409f844100aa 0x15601883f70402 0x2640ef814b0429 0x10c367866f0d9a) (w 0x5bc0b58201022e 0x15602a82b101de 0x19fc082c1050575 0x1c8c37e874b0e32)) (q (w 0x5aa100c0550e96 0x80436686c9063e 0xf041d9420180aa 0x19fc38c82bb06d2) (w 0x3ac10ac3170e46 0x1bf408b8090863f 0xc7e1008055063e 0x19bc36682310d91))) (q (q (w 0x1540188201063e 0x143404c86fc8403 0x264364431f8e96 0xac4077831f01b2) (w 0x1aba04cc0550402 0x80635c86b5062e 0x99204cc0310132 0x45c094867f0036)) (q (w 0x1d2c5bc82ad1672 0x996130816f02d6 0xac416c82150df9 0x134413280ef01d6) (w 0x87a04cc0550132 0x8c40a583730796 0xf541e981df0412 0x19bc36c86cd0d92)))) (q (q (q (w 0xc402a80990d9e 0x266018820080ab 0x262100c031044d 0x29fc0b6405580aa) (w 0xd7a04cc0330f6e 0x101426383d50aca 0x11041f2827d0a96 0x192c107862a8413)) (q (w 0x8541e083dc842b 0x111c25a830b07aa 0x26409183d30412 0x38c07580dd0066) (w 0xf5c12a409984c2 0x1f5c3b981b90442 0x1f6c20285c31546 0x264104c08705da))) (q (q (w 0x266075826107b2 0x20418e820f0ca5 0x19bc36782bb069e 0x8fc27481b2843f) (w 0xd3c58080490a76 0x19bc36782bb0abe 0x87c0198b270fb6 0x18cc36c80eb01ce)) (q (w 0x38c07782b10132 0x110c1fd80508093 0x41c01940518882 0x9840b7892900ea) (w 0x98c1a782ba8133 0xcc12581b7055a 0x24a403a8081010a 0x1b6433786cf02de))))) (q (q (q (q (w 0x258a024c0490132 0x83c2044081964a 0x56a042c6c904c2 0x26613086770dfe) (w 0x38c31c80850066 0x71a042c0490d92 0x6c1ba85b90132 0xab40218129058a)) (q (w 0x2140b7816b0552 0x1c24364867704c2 0x15407c84d10092 0x1e3c45984408093) (w 0x44a042c2e708d2 0x26608c8609030e 0xf2083ca8d0c51 0x11a43c78441011a))) (q (q (w 0xdb404c810705ce 0xf6461835702ae 0x98401e82090065 0xf615883d903be) (w 0xb9c234858f1601 0x38c158803d0c66 0xf602480dd01de 0x28a409482430559)) (q (w 0x205c0d7408d84c2 0xcc12581b7055a 0xf40b7892900ea 0x18e201ec0490062) (w 0x3bc07182b1010a 0x216364826101ba 0x8dc0c4852705e5 0xb0400d808d124e)))) (q (q (q (w 0x28a415680431266 0x984042816f02d6 0x124268803d0d92 0x18c201ec05501f2) (w 0x37c0c484a5001a 0xafc06982bb0ca2 0x104018866b0d76 0x3440a404180ce)) (q (w 0x28940608189094a 0x2c5408e88950ca2 0x10401989bb0fb6 0x1844200814100ce) (w 0xf6402884430882 0x9c35a86b31152 0x3606e80310d8a 0x1e341c4852f0569))) (q (q (w 0x134400682b1112a 0x1ad41ea86af00aa 0x41401e80310d8a 0x1abc35d86b50d8a) (w 0x804018803d0cd6 0x10b43f9400d807a 0x15400680f8807b 0x1dc4107804c801b)) (q (w 0x1063cc80750062 0x4bc24783e1009d 0x24c02086cd0c26 0xf9413e80eb01ce) (w 0x72c25a83ad104a 0x3743cc807502da 0x3bc1588015088e 0x12dc46d4041801a)))))))) (q (q (q (q (q (q (w 0x5b459c80410d96 0xf9422380310616 0x1e6403a8015104a 0x3406e80ef0562) (w 0x1260ce81968083 0x1d440248157005d 0x1e5c3cc80410006 0x3406e80ef0562)) (q (w 0x126594800c8083 0xcfc027c2470ac5 0x34018811104c2 0x173c16540518082) (w 0x2a8c0a983e9050e 0x28a409482030d22 0x364227845104c2 0x5bc0b5804f0562))) (q (q (w 0x104024800d0062 0x132020c0510066 0x1e6423480750142 0x3bc07182b1002a) (w 0xf041f9871e8093 0x15cc160801b0b1e 0x1b3433f84471452 0xac424881e90242)) (q (w 0x5bc0b580750f32 0xeec26880310092 0x3fa028c041001a 0xac400a83630c1e) (w 0x104006803101de 0x1f84329405580a2 0xd1c2c683310aba 0xd1c28e82e7088e)))) (q (q (q (w 0x23f440b82610daa 0x1e64001836b0222 0x1d41e8804f02ae 0x10402a805102de) (w 0xb2a028c031001a 0x79414383730b96 0x4a42b98aa3031e 0x184a033c2611452)) (q (w 0x1ec03383470b16 0x114402880330106 0x10c3cc82b1009e 0x1540b7816b00ea) (w 0x3401880410af2 0xc40f486b88083 0x62c03b861080a3 0xb041bf8115065e))) (q (q (w 0x109c2ae85810afa 0x38421783ff01a2 0x5041cd834b06c2 0x1d43d783cd079e) (w 0x9c33586bb0d66 0x1f5a02ac0030062 0xca033c7730392 0xdd42dc8067041e)) (q (w 0x5b458a812d0ca2 0xe2424683ad00aa 0x3a405d80510f1a 0xeec26880dd01da) (w 0x5415886af0cd6 0xc4362800d004e 0x1e343b640518082 0x9c00a82b100a2))))) (q (q (q (q (w 0x1460188041001a 0x7a02ac42d1031 0x7e35786510246 0x7c2c583390495) (w 0x194458a80750062 0xb9c46b858f00aa 0x1a8400686af0176 0xc4020802700a2)) (q (w 0x1561738054803f 0x15431884510ed9 0x1a8400f88230ca2 0x9c00a82b100a2) (w 0x3401880410d5e 0xc420686ae803f 0x106158801f01f2 0x3e43cc886f0d71))) (q (q (w 0x1abc00f800d0082 0x3e41aa40418062 0x15600f80f880a3 0x34018844f009d) (w 0x1c8c020806781de 0xac407780550e96 0x19c15840778082 0x19e03b86d90082)) (q (w 0x83401784e50065 0xe4402c87710d02 0x20943ae8075049a 0xc402780dd0f32) (w 0x111c02a8041003e 0x1660068067002a 0x1b34006833700cd 0x258202cc05900aa)))) (q (q (q (w 0x80c24c8519069e 0x1c4c44e80d480cf 0x2cb403bc2e7030e 0x1dc49f40858c7a) (w 0x1a840428131068e 0x13c223845107fa 0x5bc0b580750636 0x3401882b101de)) (q (w 0x15402c8041003e 0x1d4024816e803f 0x10402a8367079e 0x3402c801f0062) (w 0x7e107831a801b 0x3bc0b9883d1451 0x18c0038a850083 0x2062024c031001a))) (q (q (w 0x203407a8b110582 0x1b6419f8387060a 0x18a027c00d0092 0x1c54280310082) (w 0x105c17380fc8083 0x13e006804f00ab 0x13c00680411601 0x33c0d68134809f)) (q (w 0xc5128a5f0ce2 0x7d202cc4ff0d8e 0x55c3b486d901b2 0x5f4309805909fe) (w 0x2c4407a800702e6 0x166006804f0092 0x1de22380bd01b1 0x18c07780590369)))))) (q (q (q (q (q (w 0x3d403b8a850062 0x34003804f0092 0x19a027c0f90093 0x16612f83cd0722) (w 0x2b403bc71904b1 0x2a1407781310f56 0xc40318085800e 0x20c03f80588127)) (q (w 0x24c0b8810900ea 0x2a1403180ef09a2 0x124019804f000e 0xb5a02cc00d0062) (w 0x8444b488a7060a 0x340bd817d0132 0x16602780590127 0xd340ca86ff04b1))) (q (q (w 0x2a140778085067a 0xc4031804f000e 0x2160198059001a 0x7e4155872105ed) (w 0x1d41258249036e 0x2a14077817302e2 0x2860188063000e 0x34050804f0355)) (q (w 0xf12027c08500b2 0x170c2fa82550976 0x78c0df84050782 0x1dcc3eb817d00b3) (w 0x2a140778165015a 0x2a7c3da4085800e 0x18c0b984d1010a 0x14bc024800d0062)))) (q (q (q (w 0x24a027c033009e 0x126024804f01f2 0x1a446e89bf127d 0x2c4407a817d0c26) (w 0x360068049009f 0x25d43608a3914d9 0x704392815a8093 0x9840618a9d031e)) (q (w 0xc41018049010b 0x1c9412c4049801a 0x94412783f88127 0xcc02480f88143) (w 0x2f604987348177 0x30610183b5015a 0x30e0e088710555 0x1ed40c98305017a))) (q (q (w 0x5cc06081650212 0x1ed205ec03100c6 0x5543a581090652 0xc41aa86b90cd6) (w 0x12605d80330092 0x4c43d5867f00ed 0x130c26084d480ef 0x8e40c980930142)) (q (w 0x24438f40938406 0xa9403f80930143 0x4240b682b101d6 0x12403b884302d6) (w 0x12605d8033001a 0x2a1403180ef0179 0xc40198049000e 0xf941a94049801a))))) (q (q (q (q (w 0xbbc1c8854d0fee 0x25d44c2881305e2 0x1b0407c811d0d7e 0x261203bc031001a) (w 0x1b0435f80491112 0x3e403a800d0062 0xac203bc07702da 0x2bc4249844701e6)) (q (w 0x1dc35c83551062 0x61c03040778062 0x34030c7a70c86 0x152420783f48127) (w 0x24c25c80bb8a9a 0x3ac07183c10bda 0x984094813101de 0x7fc48d4093832a))) (q (q (w 0x12e42a482890a3e 0xab400d8349011a 0x654049816f1452 0x984094812d045e) (w 0x17ac15b80008037 0xcb42ae840f07ea 0x12e41db854d0a92 0x6c39a868906ca)) (q (w 0x4b4098800d04c2 0x1dc02480f90252 0xbbc1d385168037 0x179c1ee80c707ae) (w 0x2ce2046c51d0e32 0x1e400e81dd0f3e 0xf0407581c502de 0x1eac33f83df011a)))) (q (q (w 0x4c4096801b0ea6 0x1e1a00dc00d00ee 0x40a046c7390a16 0x141c046855f09ee) (w 0x190c18381870b56 0xc1415887250dd6 0x17ac05d84b90e6a 0x64410383730002)) (w 0x1fb413087b7043a 0x46c47901f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,1761313),(6,1892538),(8,98967590600851),(10,127008090284239),(13,1080966169109987355),(15,981886985093455899),(18,968391028141899890),(19,119309226369078),(20,576945348234175100076168495248),(21,810742502202245153),(22,1035927981598785704),(23,127008760782983),(24,183),(25,1425454),(27,64987400504012844940984455),(29,1179681),(30,92369514012726),(31,8486484122404553154610),(32,7718002721),(36,131953879007291),(37,6576889867),(38,981884784526180375),(39,12482723873),(40,837769593899892763),(41,1974443),(42,2039841),(43,8486340006663701348390),(44,155187370576840801283163544713787890425872),(45,93469629595694),(46,98967590600871),(47,113811131826347),(48,8486340039651197411352),(49,12214255649),(50,11611119769),(51,282281159295850736847715123206),(52,11611119761),(54,113809185431598),(55,508963386433069073),(57,69520097636354958578630703),(59,1080966169110167584),(62,927841588460568591),(64,131955221266585),(66,8486020220302825742378),(68,9961750731850824892422),(69,1116995523670302840),(70,2676402519992631324577029596496523040873660422),(71,242663753677177564408425037830),(72,118203607154714),(75,11611078689),(76,837765748494630928),(77,113259563843727),(78,74962256293718162583183475),(80,8855419058304367984666),(81,968387732626915470),(83,1067448230181216398),(84,299615645461945826779125268513),(85,1482785),(86,3691274262),(91,2028471242300489109506482273075206),(93,102158474949975365736874002),(97,6936696404283710890006),(98,98967791837337),(100,544998784414572582),(102,113262784274447),(107,247603725516224686323537100806),(109,126457662546022),(111,1841990940970115082),(112,116561924391106),(120,972895731106128019),(121,7969961764346053001242),(123,972895723119181853),(124,1794162),(127,1121515618656944322),(128,1532018),(132,32438948847642),(136,788160174715306006),(139,981897980947316763),(141,1035930730847658157),(143,1841990941238583302),(144,8043298378478862467094),(146,8892366585254236307631),(147,98968060395688),(156,851279297364975784),(159,75263676028826132343422999),(161,103916399616168),(162,119859249913883),(164,8043618164836046995478),(165,50029926727699),(166,98967590625448),(167,810742502202245148),(168,63228830932999),(171,1859699),(172,544997684231725112),(174,102815948431406),(176,1121523314097201198),(177,544992186337779753),(179,569488991877797958166117621786),(186,30238516133913),(187,50029725360142),(191,69521278372141444151459974),(192,819754100241612915),(193,92369513472054),(194,851283145655648413),(202,925731),(204,94018043199622),(205,873796743799586950),(206,124804368777350),(208,14905419600110310195234),(209,9150666051479267237934),(210,873793445264703622),(211,873797843311214726),(212,569508639837290073493062369414),(216,136905372262534),(221,255045873156951779398740230154),(222,47832447057934),(230,9150517408498885935224),(231,981886985563242550),(232,193140106259071069617402273802),(235,1080977167783157775),(236,119860592615502),(237,1035927981531660455),(239,43434400546823),(240,247603725626923168463912583183),(243,891353100192596835057327996998),(246,1117025214175584428),(247,14362787926),(248,65894058047274018295513114),(249,9150620991290315456632),(251,69521278336062065973321750),(253,8043708259924848623643),(261,11409670190),(263,11745337497),(265,16711393433),(266,96209616470040),(267,2332724720236450711708753279057949),(274,9150666037726378909728),(276,569514684613993593086499307552),(282,4243161007953419780122),(290,8855419053359519432792),(297,1040445325591035990),(302,119859452280945),(307,11289668611578937106450),(308,282266651374322593258453221391),(309,34456525915544701768908806),(310,102816686727334),(311,569518311243576736611975151648),(313,136355884990579),(314,1085481321865011342),(315,1472695771055865862),(316,1117024659453141020),(317,14942272553111632740374),(318,7718191139),(327,284757040001736913736708653078),(331,159271257460774413756636255214173717643291),(332,69823509831548701609443443),(333,1035945575462789254),(335,279798024629232014461329555462),(343,9187460451637516640371),(344,1753174),(345,517970588104056882),(348,8486430115491096485970),(349,1837535175132176416),(350,2332756909095176192368969701736454),(355,544999333499256905),(356,1085461529648586855),(358,8043600134497303650358),(359,1080930438875078768),(361,517970588103991338),(362,66528171843634),(366,247614002861602096447494873094),(374,3154403342),(378,8855473083360102178855),(380,94012204007450),(383,72544072590571531473723507),(388,131951865233441),(389,16643825752),(396,15053088154683460649032),(397,119859250954267),(398,15089684368967763992590),(405,63228026216527),(413,1080965626938466416),(416,30225064163442219831934982),(417,1787947744971800582),(420,1823976541990764550),(422,43433863626774),(423,1841990940500246534),(424,15089828484155839725578),(426,981886985562406939),(427,136904701190259),(428,41209759567496809263121624232876507190),(429,12027664488512367419398),(430,12027736546106405347334),(431,1747451636638908488),(434,9150666050922062151730),(439,8523413693231168536710),(440,9596829718),(441,1751918947952836614),(442,1769933346462318598),(443,2176963522319282823190),(449,2109625644654627951987072470450248),(450,7637591614294267093030),(452,66526628208672),(453,297140067799297413374777327688),(454,1117025214175764622),(455,8892371093803075444872),(459,8486484171882576576554),(460,12175256455500821782538),(462,1824007879146037254),(463,93468018196519),(464,66528171925564),(465,119860459298954),(468,8855473049823051710520),(474,463901001343385614),(476,963856092365529116),(478,247605539200129040543652315146),(480,1842004685469474822),(481,1080983771161493536),(483,17531121683048928624328710),(499,12550865069),(501,851280397144834163),(503,1117005965138223182),(504,1751930493898776586),(506,12470404365078758055954),(513,134704335847539),(515,1837523629521862681),(520,1837523629521952844),(521,193132550029904561722414415878),(523,1507361),(524,614090803558139176332473483398),(526,143617366974359995321851920390),(527,74961444524353190657982496),(529,702645112874147868),(530,66528171925595),(536,102266326843527),(541,130304208887976),(557,128103306305670),(561,950359589014364275),(562,463918595878543415),(563,132503701938336),(570,819754099772031030),(584,119861129666661),(587,12550643857),(593,9187564043226314096814),(595,9187577558973267247304),(596,14832844956),(607,8486430078658799058986),(633,1121528812595069101),(634,14831779872),(636,13282160193960348811304),(637,15053083657681976754216),(641,63228495716405),(646,1117012560395837527),(647,9150666051479267508390),(658,136901748498592),(660,132498064162854),(667,126454038577185),(680,56631425966121),(681,1035930176594927674),(685,47832447205414),(693,127005942538286),(698,932353984047104042),(706,8855473062466562695215),(707,9150404801464227528795),(709,16711360657),(715,132502359269479),(725,14315123789751604543522),(731,9596829722),(738,3186995),(749,1035908187906162790),(751,517964540790104090),(756,3187027),(759,927827291252867150),(768,72544035498868367010684970),(771,1080943082922696719),(774,1080983767000743968),(778,1116996623987441784),(781,132498869510186),(790,810742502202212376),(825,1085481319180066914),(829,12550668445),(833,136354072559709),(835,7969961796231957798986),(837,409875398537773085),(845,1080977166843887658),(851,1117025214175477928),(852,8043600134497370824774),(869,8523413693780991590574),(896,927840490828922958),(901,66528171884636),(902,66528171884635),(904,544998782937825309),(928,136355549659256),(929,517963990765748250),(930,1117019161626460249),(932,1117024659184681049),(935,1859771),(939,113811937132715),(941,13893189703),(945,136905573990553),(958,544997684566941737),(963,136904768675993),(965,100616656707630),(966,1117010367546597430),(967,1121530462063755417),(968,9150666051479267647654),(970,16711647413),(975,544997684231585830),(976,113261912653878),(977,113812004266123),(982,119861197529289),(984,1974377),(986,32989308641306),(988,1116994424628682904),(992,884771),(994,119856432029786),(995,11409866798),(998,66526292213789),(1002,932304499312427030),(1003,32438747447310),(1004,12550643865),(1005,43433863675930),(1006,66528171753532),(1007,463924642386993199),(1008,7785512989),(1009,16107814929),(1013,103915594293390),(1017,12617752721),(1018,131953610326070),(1019,7584055356),(1024,544998782669357081),(1028,1482912),(1030,66528171720760),(1033,7584104522),(1035,16712081639),(1038,13892698187),(1039,6107553821),(1042,1040449725517127830),(1047,5905842205),(1048,6107627552),(1051,544997684231815238),(1052,16174915757),(1054,1310777),(1057,47832447057946),(1063,16174653600),(1070,11611144349),(1075,66528171925596),(1082,7785554012),(1086,12550774944),(1098,131955221250102),(1102,12349317265),(1107,1540129),(1118,8560329705972183711912),(1124,11342708889),(1127,14563377184),(1131,136904768684185),(1134,12147990681),(1137,851280396406726710),(1139,127005338452137),(1145,968382784086392978),(1162,132505044328590),(1165,63229167198250),(1171,113259361722383),(1172,43433863675926),(1173,463901001410535438),(1189,56826413423925238221193362),(1195,131956026753114),(1201,16107815056),(1204,14631010397),(1205,9150566958538603757600),(1209,56826413423925238221193367),(1210,1035927977571672118),(1214,16711491744),(1218,63229502742570),(1221,102266997956777),(1222,16712081577),(1225,1121523315976298665),(1228,63228831383590),(1233,136353804386393),(1241,128104850071694),(1245,927841582420713487),(1247,11342651537),(1249,63228898762790),(1257,132503634829478),(1287,1116992770998689846),(1288,16711647401),(1298,16175128745),(1312,8486186851289478258711),(1315,1035926881885814886),(1318,25840670949393),(1346,14362001441),(1349,7785373756),(1351,12617949363),(1352,1482931),(1356,123314861323729655803740198),(1372,11141234734),(1381,102816082665614),(1385,119856431865872),(1386,50033080877071),(1387,1080983767806246939),(1392,981902378725490711),(1395,6107537434),(1404,132498063933478),(1406,131955220652110),(1408,131955221282874),(1409,1080962878159519856),(1410,594245071879327059109264850984),(1415,6107578379),(1417,517971138664914991),(1418,32437740740622),(1420,10470162465),(1421,12617719953),(1426,12349284497),(1430,981883686357368922),(1431,10470228001),(1448,927827291051507744),(1450,136900540342417),(1451,9150666037730405482528),(1455,1080977167850733616),(1459,1080977166441234492),(1470,12349448349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x222049c0910e39 0x145a044c3430b62 0x14740448047008a 0xa446b404582da) (w 0xc409f82e70b16 0x654022402981ba 0x5ac07580e7045e 0x3ac071808d0142)) (q (w 0x5ac15880dd01ce 0x1dc024801b1086 0x2324523401b801a 0x197c46e8065030e) (w 0x1de1d5839880cb 0x18b2032c0650a6d 0xb9c17282e1012e 0x217419d4089882e))) (q (q (w 0x105c0b983090c8a 0x56404c8664811b 0x105c04482c1011a 0x5f40bc806502f6) (w 0x12400d8007150a 0x743cf401b801a 0x7607581c502de 0x5940e083770769)) (q (w 0x1260038a8501de 0x19600380a91509 0x17b405d84b900c1 0x3ac07182150782) (w 0x48c130800d01de 0x98408881290262 0x1d417c824880c3 0x186130806102da)))) (q (q (q (w 0xbc448d80770a31 0x37c2f385ed0176 0x4a4096813101ca 0x7e401a857480ef) (w 0x1d4124824b0352 0xeec001807702de 0x194410786310f42 0x19ac35f812306aa)) (q (w 0xe006803112ea 0x5b403a827500f9 0x6c01880610006 0xc07c81fa8007) (w 0x7c02640358262 0x1d5a00fc03101f2 0xaac16083210fd6 0x1d4124824b036e))) (q (q (w 0x4c400f803502de 0x14c12440038006 0xc01ac16d00ea 0xc402840038036) (w 0x340188124809b 0xc30883d90d6a 0xf2001c01b0062 0x92201ec89d1316)) (q (w 0x2c5403a824b0592 0x18435f803d0ca2 0x1992028c00d0062 0x1fac21184310362) (w 0xb04190889d164a 0x1d412581b70556 0x4c400f806182de 0x73a00fc0350246))))) (q (q (q (q (w 0x7c01e803101f2 0xe00d800300a2 0x7e00682030109 0x5a407c83b50e39) (w 0xd407c8148806b 0x7c00682030262 0xd2c57c403d8066 0xac403a80a300a3)) (q (w 0xa94310861901ba 0x29340b5884302da 0x3401e81090fb6 0x3e408b403d8066) (w 0x7c09880351252 0x1f5203bc00d0406 0xd403b85390a36 0x7c00682030262))) (q (q (w 0x135c1a580a2806b 0x7ac048871d0dfa 0x3e42e1822104aa 0x1d403f83f10472) (w 0x64c15280dd0562 0x1ed40b5884302da 0x27c01a81090fb6 0x34297801f007a)) (q (w 0x186a00fc0330406 0x7c35f80330406 0x13201ac031001a 0x5b201ec035003e) (w 0x5ac058828304d2 0xd401e81090f6a 0xc019801f0cd6 0x104001c01b0062)))) (q (q (q (w 0x262c09c802c803f 0xc420b83251012 0x1f5a01ac173001a 0x124056823b00b2) (w 0x18c54280ef02ca 0xf601880070406 0x30c033881d0e05 0xc1403a808300fe)) (q (w 0x1ed40b8834d04be 0xd4019803d0212 0x340b9801b0a5e 0x18c0038a8501de) (w 0x7c001817d0062 0x270c1bd835a8007 0x146200dc6d300ae 0xa5c23e819f078e))) (q (q (w 0xa942a4854d0176 0x178458083bb0036 0x39c00083750bd6 0x19bc36780ef01d6) (w 0x154c02586af0da6 0x6e0018b008003 0x19bc0888263053d 0x5442a9804b045e)) (q (w 0x6c1dd86d302de 0x3401886af0002 0x611780030daa 0x20c436c83df0631) (w 0x3bc15886cf0052 0xc435780e30c66 0x3841d280030d9a 0x4bc1a78b010f5a)))))) (q (q (q (q (q (w 0x1b3418d8025030e 0x3e407382b10c66 0x37407780eb01c6 0xc4357866f0d8e) (w 0x6e00080030daa 0x104c1ed801d0715 0xf8c418849307be 0x3e4366814b0a3a)) (q (w 0x5bc0218b010776 0x19bc36780010036 0x3401886af0da6 0x611780030daa) (w 0x5ac07580e70089 0x1abc337822f0002 0x600186d50062 0x3ac073827706b5))) (q (q (w 0x96c1a0401b81de 0x5bc156808304c6 0xac43c38632803b 0x261400e80ef01c6) (w 0x32427484ef0db2 0x1abc0e086cf00e6 0x7600686d30062 0xf7c298801b09ad)) (q (w 0x19bc0b4812f1256 0x3e436686d30382 0x7400680310d5e 0x2c041dd80910006) (w 0x3bc15880f90d9a 0xcc00e80310d5e 0x7e00186d50002 0x1fc014c28104d5)))) (q (q (q (w 0x5bc15682ab0106 0x7400f803d82d6 0x1b4c00080330382 0x1b5400680310d5e) (w 0x6001804f0006 0x13a41d8875b09ad 0x1eb429d853901c2 0x3e411486cc803b)) (q (w 0x3e4012801c803f 0x38c00f82b10c66 0x70436380dd01de 0x3436980310d5e) (w 0x70401e80030002 0xc400186af0da6 0x6dc4e9403d801a 0x18cc07c8025003a))) (q (q (w 0x3bc071801f0562 0x1abc36986c701ba 0xcc00680310006 0xaaa00ec001007a) (w 0x184c0db80790052 0x1d402180610496 0x5bc07c8111028a 0xf4019801d02d6)) (q (w 0x401880030d5e 0xc43d88072803b 0xc00e8001001a 0xcc2cb89d2803f) (w 0x7400086d3003e 0xaaa000c003001a 0x3bc01981c1107a 0x5cc0038a85006a))))) (q (q (q (q (w 0x1abc00686d30002 0xf0a000c0030062 0xe1128683089e 0x1c22006c40101e1) (w 0xf5c00ec70305aa 0x543a2401f86ca 0x1062012c9a3088e 0x8bc0ed4029833a)) (q (w 0xf60ea8032806b 0xca020c1d30065 0x25401940458482 0x1363d180328093) (w 0x22f2027c7eb0065 0x239c0194057845e 0x1864d9803280b3 0xca033c1430065))) (q (q (w 0x8bc25140739596 0x1e64c9803280ef 0xca02fc22f00bd 0xb4019407d830a) (w 0x21611786ca805b 0xca044c1f30065 0x734019408b8116 0x2560628032811b)) (q (w 0xca04bc11b0065 0x1c542403388ce 0x27e24d87f68133 0x28626384c10a91) (w 0x1cd2051c3d70dfd 0x14c01640a98972 0x1441e7402d931a 0x2b60ab807680a3)))) (q (q (q (w 0x205dc5231609 0x261439c40bd85d6 0x12e41eb869a8183 0xefc18e40c381b6) (w 0x1c1405482bb0a32 0x30c36086890e52 0x306060873c8187 0x31606481b70f8d)) (q (w 0xf1a063c5950001 0x5b40b780af0096 0x8c10d805b00ea 0x32441b8b5f036e) (w 0x36c05e84b909d6 0x115c05d40238186 0x20bc0b1825b0fc2 0xd9416783d307aa))) (q (q (w 0x1b0438287350152 0x9c400040238046 0x2ee1868000815f 0x2067c3130001) (w 0x4ec00040d1827a 0x35609b800081a7 0x206cc3010001 0x4cc00040db8622)) (q (w 0x396181800081bf 0x2078c0bd04cd 0xbf400040f58202 0x3f60ae800081f3) (w 0x2080c30f0001 0xc54000410385f6 0x1360268000820b 0x2083c3e70001))))))) (q (q (q (q (q (q (w 0x25cc000410991e6 0x44e4a580008223 0x208ac0bd0779 0x1d3c000406780ce) (w 0x1ce0398000822f 0x208cc6150001 0x1f4000411b90fa 0x48e24b800080fb)) (q (w 0x2092c26d0001 0x2f420e41298fb2 0x4c62928000825b 0x2044c0890001) (w 0x234000408b8116 0x25e04b8000811b 0x2099c67b0001 0x2f404740018066))) (q (q (w 0x2cc4ba854c8067 0xe7a047c0e70162 0x3bc0de82ad00ea 0xb6c3c581248163) (w 0x1ce423287088167 0x7bc15c878d089e 0x25d45078546817b 0x4de25c8738826b)) (q (w 0x9209cc5b70415 0x2b4c4334025930a 0xb7c171814c8277 0x960128748827b) (w 0x30416083a9027a 0x4fe07e832103f2 0x1afa0a0c4250e39 0x3e409f4143930a)))) (q (q (q (w 0x5160c3841e827f 0x9e4094812312d5 0x30e06080c30293 0x113c1f68ae103ed) (w 0x30c0038099017a 0x31c0fc813f0182 0x2f60628140800f 0x2a2c12b830501c9)) (q (w 0x2f438f82cf06ca 0x51419240c38112 0x2240118148818b 0x31c00380c28047) (w 0x22606c800781ea 0x20c4075840b05b9 0xb1c2a382a509b2 0x2a40b58ae71086))) (q (q (w 0x1c7c36082cf06ca 0x47405e87290e6a 0x1c044808d0776 0x9e2044c0f5018e) (w 0x3d40bc81730266 0x32438f40898112 0x7c04982a5046a 0xe5c0b581ef15fa)) (q (w 0x47406088950006 0x7e404480c7000e 0x1c7c16987048007 0xc011401f8e6a) (w 0xe07a80c70112 0x19438e8ad50e05 0x3bc0b8851d0f82 0x59c38240238132))))) (q (q (q (q (w 0xc2c01187350e3e 0x26408e8741089e 0x31c044800300c6 0x1d0c5704003800e) (w 0x1c7a003c1ef02d6 0x10d41f6867f057a 0x5fc1e780170696 0x48403a8043089a)) (q (w 0x5e24880ef037a 0x3b4335829f0d81 0x210c0b6804701d2 0x1e0f7800702d6) (w 0x7e4105806d0f89 0x8e38f871d130a 0x166c223855d094d 0x8c28e88310926))) (q (q (w 0x17dc0f34043855e 0x2261f8801b00cb 0xf3c1b9834b00c9 0x2240b7807502a2) (w 0x1b04054883106fa 0x10c34487290e6a 0xeec2bc812b025e 0x10e01180910046)) (q (w 0x3c41c985c506bd 0x151c2268449050a 0x25d441882b31026 0xfb400b812b0d82) (w 0x7bc248800704de 0x1341dd80230086 0x1e07a8003018e 0x7a00bcafd097d)))) (q (q (q (w 0xe0a00fc01707ae 0xa2c2b2811509de 0x2d9c2cd84b9043a 0xf5c1ed870315fa) (w 0x8e09784930146 0x2a438281df0065 0x244095812f0046 0xefc0e840238852)) (q (w 0x4ac097847f086a 0x7c41f680ef037a 0x7c0c8802303de 0x255c24987e306fa) (w 0x1c07a88950786 0xe0018055018e 0x36c04589690fb9 0x14ec1908061060a))) (q (q (w 0xc04b86a703da 0xc01680f5018e 0x1e03680728007 0x1140a682d10249) (w 0x19ca00fc0b301fa 0x5a41a840238972 0xb62ef8411161e 0x1c72001c0310005)) (q (w 0x602019c71f130a 0x1b02021c3eb151e 0xe8436040618286 0x21d456b40658d8a) (w 0x5b400c816a80db 0x34c06885da8033 0xfb4077843480e7 0x7bc354850d0f1a)))))) (q (q (q (q (q (w 0xf3c02284e68117 0x55c04e808b0696 0xc92022c003018e 0x3d2048c17301f2) (w 0x4f40404045808a 0x31c062896916ae 0x24402280fd01f2 0x2ec080805c808b)) (q (w 0x414067805c8103 0x164040850e80bb 0xc02280e5022e 0x25e227860c8123) (w 0x25a051c0430121 0x28c0578011000e 0x55c046809d03de 0x114063800300b2))) (q (q (w 0x2c6c4b1408d8122 0x2bc00881070f72 0x244081808d0086 0x229c022800300b2) (w 0x11607a80910206 0xb3435a408d80a6 0x1ae440f86508123 0x16403340978d6a)) (q (w 0xdc402d409d8006 0x176471805d01de 0x23404ec09d01c9 0xe3c41c80e08147) (w 0x43c254809b084e 0xba408580951636 0x32c05f812704e6 0x2a441058321018e)))) (q (q (q (w 0x164000804300ce 0x28c0468003008a 0x23606c804581ea 0xc06f80d50051) (w 0x25603a820a8053 0x11404dc11d0271 0x5e413c408d811a 0xc0d180288147)) (q (w 0x11404681570146 0x3d404681730002 0x1043c8856a8003 0x14c0018001022e) (w 0xc00080410f8e 0x53407c87948003 0xc00080fd00f2 0xbfc07d402982ae))) (q (q (w 0x1240d240458532 0x27c0a74049809e 0x1740248b03165a 0x7bc02c8113060a) (w 0x31c0148117008a 0x1340d340458006 0x118c4124045808a 0x4408280e50222)) (q (w 0x1fd2024c36702c2 0x95c003804d8162 0x7bc02c805d01ca 0x402480590022) (w 0x12602280290006 0x54027c969119d 0x95c02640538006 0x1c3e3808101ca))))) (q (q (q (q (w 0x164008805303de 0x31c02480030052 0x13c2c64007808a 0x33c14a829d0093) (w 0x11400380af01ca 0x1e06380290002 0x57a022c07d0225 0x111c038804d89ea)) (q (w 0x414000844101fe 0x14e2ad8090809f 0x1760f7836f036e 0x95c23180bf009e) (w 0x4408280e50222 0xc0ab8059008a 0x4600380c70052 0x44423188cf0881))) (q (q (w 0x444b4806701ca 0x31c014800300b2 0x116014809c8023 0x6dc022825700a5) (w 0x55c00881ef06de 0x4600380c70006 0x66c07f806b0099 0x42c6844701ca)) (q (w 0xa44149828d00ba 0x33c0728257015e 0x4408b80c70006 0x912022c0070052) (w 0x7ba026c4470f1e 0x1d4026804f837a 0xa5414e858d0416 0xa34024404d812e)))) (q (q (q (w 0x11402680e50526 0x406380070022 0x1e014809b0052 0xf402d8117005d) (w 0x4402a80068023 0x3d400180010052 0x1c40b8002800f 0x7c3e340078002)) (q (w 0x400380411572 0x161c39140018006 0x1e080805e8007 0x6244b480250969) (w 0x31c19281730316 0x181a003c1f9000e 0x30411f807b0276 0x400380c705ea))) (q (q (w 0x31c1cb400783f2 0x4600b86010a3a 0x1e00381f90002 0x3cc253855d00d9) (w 0x1a2c1dc4017855e 0x12d4223801703de 0x1840c5818912d2 0x161200bc1730066)) (q (w 0x8fc11c8607130a 0x3e4192801705ea 0x1c00081f9018e 0x1e00081f90022) (w 0x4639c806f0c4d 0x31c00189bf0231 0x1c4438f401781b6 0x36c13c80170742)))))))) (q (q (q (q (q (q (w 0x219a00bc0c7060a 0x1fcc58d800312d2 0x5c072825706ca 0xe840084003818e) (w 0x7e0bb8622802f 0x9e400b86070e3e 0x5e18280db00ca 0x7bc22084470c19)) (q (w 0x283a012c03f0132 0xd94012855f0022 0x394088825708c6 0x1c0638003002e) (w 0x36c12e40038002 0x5d42c586448023 0x443608ad70cc2 0x1a4093401781b6))) (q (q (w 0x2904154402596aa 0xf7c10b4029854e 0x147443a87c10aca 0xa435c86510d82) (w 0x46c160817312d2 0x945088127020e 0x39458d82570142 0x198200bc0c7002e)) (q (w 0x44303871f003e 0xa43fa401181b6 0x7e1098b7d0582 0x1fd419182c10051) (w 0xb9c0834025831a 0x2844093801f004a 0x5c00880e504ae 0x40038003018e)))) (q (q (q (w 0x96c16182a68007 0x58c26181a0800f 0x7f425c8b130692 0xed404780eb040a) (w 0x704003816f05da 0x88c33b81e08023 0x58c1a0891b0472 0x7437f84b904c6)) (q (w 0x1d4041808700a2 0x40e080070022 0x8141a78a98802f 0xed404780eb03d6) (w 0x70426a816f1256 0x5c09b8528803b 0xfd200bc0010382 0x17dc2fd85e9073a))) (q (q (w 0x152c205838109f2 0xa8c152880d0afe 0x7e075855f0372 0xd0416281eb0afd) (w 0x7c003823d047e 0x5b404780eb004b 0x1c94342816f037a 0xe3438140298abe)) (q (w 0x1ce40148075010e 0x5e2978001002e 0x544291804701ad 0xa61da891b0a32) (w 0x1f742ce83af016d 0xbe05c812d0506 0xbc0e180211331 0x15240b7816d0096))))) (q (q (q (q (w 0xe344dd402f858e 0x1b14507802f00ea 0x1aec35f813512ea 0xc00080170cd6) (w 0xbb425c801c807b 0xfe0e08050803b 0xa2020c00100ea 0xa042a880298682)) (q (w 0x5ac15582ad016a 0x2c4c4cc837b0112 0x10437f86770972 0x74041808700fe) (w 0x42bc852f0382 0x11042018762803b 0x38c0f7864308d2 0x740b781bd01ba))) (q (q (w 0xa6c00683a28083 0x14005845b021a 0x8b40538113014a 0x14e41a2822b0876) (w 0x13cc1e683cf0a76 0x1c0c3108a47122a 0x1d4043807b131a 0xf4000801d0082)) (q (w 0x31c35c40058006 0x151c141859f08f6 0x8640dd85670a92 0x263423a400b8d76) (w 0x7ac1a784fa801b 0x270c11e802106f6 0x2c006401d9332 0x5b4047804b003a)))) (q (q (q (w 0x19ac2bc852f02de 0x26ea005c9750d7e 0x2c006c0750046 0x401e80050d7e) (w 0xb0420b40058006 0x18c07781c10556 0x2002005c0010132 0xc9c32187390582)) (q (w 0x213c52388c912fa 0x2640b980030016 0x47c2034003800a 0x2bc021400587b6) (w 0x2ec4c281f901ca 0x98c04180288017 0x2a41b2801102c6 0x2c34487290e7a))) (q (q (w 0x1c34019400b84fe 0x4639a851d018e 0x31c1f8827b0e39 0x7f410281a10b56) (w 0x1ce428e877d0022 0x2c34287250e6a 0x2e05d879504fe 0x283a008c37b0035)) (q (w 0xa4c14685490b1a 0x1840fc80e504ae 0x2c4ba80270176 0x1e52005c0030002) (w 0xc00b801d8176 0x283c01740178016 0x3400e86c5026a 0x25d435f86bb0cd6)))))) (q (q (q (q (q (w 0xc000800b002e 0x2c05580028017 0x25f408d87008007 0x26fc01a80368017) (w 0x1cc049400d8072 0x1c0c3108643001a 0x38c06e8a4d0fb6 0x7bc0b6807502d6)) (q (w 0x3608e80011086 0x135200bc03f0001 0x1a2405487df0022 0x11a4315401d8382) (w 0x13b41a5801b0886 0x38c06e8b131332 0x13bc1a0401b8382 0x32406085030986))) (q (q (w 0x7400d84b91626 0x23c00c87db002e 0x5b403f807502d6 0x70408e884303de) (w 0x5e0008003001a 0x19dc58980111331 0x1f6c00681c1002e 0x4740b6807f02d6)) (q (w 0xe12006c0010006 0x1b040308813046e 0x19cc03a86bf12ea 0x1f6c0b686b500ea) (w 0x47400689750d7e 0x94a001c0010006 0x214000400d9086 0x2b5c10986448023)))) (q (q (q (w 0x38c0b680c707ae 0x17bc37e401782de 0x110410980c707ca 0x7bc00b863908d2) (w 0x5bc0de80dd01c6 0x2e098800a802f 0x195c5a8800502e9 0x2c0c581890c72)) (q (w 0x21c0eb86ff0cee 0x400b89270106 0x1cf41678024800b 0xbb426883d70e52) (w 0x6f40b780eb01ce 0x195a005c00102da 0x1c2c2ce81470252 0x2bf41f787090c72))) (q (q (w 0x5bc0b680e30016 0x1c2c06381d88017 0x2c043870915fa 0x160008003000a) (w 0xe5425a84470d0d 0xd02005c7230d06 0x1c16282a10142 0x157c00f857f047e)) (q (w 0x15c27480c70016 0x1dc29784d1144a 0x37400082ed02da 0x7bc0b780eb01ce) (w 0x1c22003c157037a 0x1c37f83ef004a 0x5b417680e701d6 0x14bc268816f037a))))) (q (q (q (q (w 0x1e000815700ee 0x15f437e844701ed 0x2e02b84e9018e 0x195c00587cd03dd) (w 0x48c1f78709144a 0x1dc0038927010e 0x40ab8003000a 0x55c008804e800b)) (q (w 0x2e147871e800f 0x52c1ae827d04ed 0x22c28683790856 0x1f5200bc1ef0242) (w 0x6628e85330466 0x31c00c86890015 0x13441ab805709d2 0x31c00b400b8776))) (q (q (w 0x20c03f83bb09a2 0x1d400681690016 0x1c0ab801103de 0x1e0008003000a) (w 0x7bc07783bb002d 0x5bc063808300fe 0x3bc003807709a2 0x140ab808503de)) (q (w 0x25a002c0010006 0x1ad451280c70306 0x1e0028003112a 0xfb414783db0059) (w 0x31c35c88310926 0xeec35d866b09a2 0x9c00a81ef0d82 0x2e0028003000e)))) (q (q (q (w 0x7bc3c683590711 0x14bc0568a0f0d8a 0x9c00380150016 0x400184d1000a) (w 0x46c01540018062 0x2cbc4df880902e6 0xea001c1731632 0x3d400080030246)) (q (w 0x2001c0090003 0x3c00040058666 0x260098000800f 0x662005c3350001) (w 0xe00380030012 0x2640b780dd0211 0x400280090dc2 0xe0018094800f))) (q (w 0x2600080cd000d 0x1b74006c32b01e9 0x2406386e50002 0xc00340098002) (w 0x3437240038012 0x436e8003018e 0x2800b0792 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h40 h48 h53 h55 h59 h61 h62 h79 h88 h95 h96 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1037,Z2103,Z3848⟩,⟨(R u15 Z315 15),(R u18 Z1290 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3998⟩,⟨Z594,(R u125 Z1493 125),Z2680,Z4107⟩,⟨(R u48 Z792 48),(R u34 Z1813 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u48 Z792 48)⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1087 18),(R u98 Z2160 98),Z3912⟩,⟨(R Z400 u88 88),Z1344,(R u62 (R u48 Z2345 48) 62),Z4024⟩,⟨(R u15 Z620 15),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R u62 (R u53 Z2761 53) 62),Z4130⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u117 117),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z194,Z1167,(R (R Z2219 u111 111) u123 123),Z3933⟩,⟨(R u65 Z443 65),Z1394,(R u34 (R u18 Z2551 18) 34),Z4046⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),Z2920,(R Z668 u79 79)⟩,⟨Z935,(R u40 Z1965 40),Z3524,Z935⟩⟩,⟨⟨Z244,Z1248,Z2252,Z3957⟩,⟨(R u15 Z517 15),(R u96 Z1433 96),(R (R Z2641 u119 119) u123 123),Z4082⟩,⟨Z723,Z1778,Z2968,Z723⟩,⟨Z970,(R u48 (R u40 Z2029 40) 48),Z3644,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1044,Z2115,Z3895⟩,⟨Z323,(R u18 Z1303 18),(R u125 Z2319 125),Z4009⟩,⟨Z606,(R u62 Z1509 62),Z2691,Z4112⟩,⟨(R u96 Z817 96),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R u96 Z817 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1119 82),Z2170,Z3918⟩,⟨(R (R Z404 u88 88) u104 104),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2378 u112 112) u126 126),Z4030⟩,⟨(R u15 Z630 15),Z1659,Z2795,Z4145⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3321,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u48 Z2224 48),Z3938⟩,⟨(R u65 Z450 65),(R Z1415 u32 32),(R u98 (R u82 Z2577 82) 98),Z4053⟩,⟨Z700,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z700⟩,⟨Z941,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3560,Z941⟩⟩,⟨⟨Z281,Z1259,Z2259,Z3982⟩,⟨(R u15 Z525 15),Z1444,Z2647,Z4090⟩,⟨(R u15 Z735 15),Z1790,(R u62 Z2977 62),(R u15 Z735 15)⟩,⟨(R u18 Z981 18),Z2067,Z3697,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1071 u117 117),(R u34 Z2131 34),Z3901⟩,⟨Z333,(R u82 Z1322 82),(R u48 Z2331 48),Z4013⟩,⟨Z612,(R u96 Z1529 96),(R u53 Z2710 53),Z4118⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R u127 (R u125 Z3162 125) 127),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1130,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3923⟩,⟨(R u1 Z420 1),Z1370,(R u48 (R u40 Z2450 40) 48),Z4036⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1669 1) 34),(R u40 Z2878 40),Z4149⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3385,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1189,(R u48 Z2230 48),Z3944⟩,⟨Z489,Z1424,Z2594,Z4058⟩,⟨Z714,Z1754,(R u125 Z2944 125),Z714⟩,⟨Z960,(R (R Z2010 u111 111) u119 119),Z3613,Z960⟩⟩,⟨⟨Z293,Z1267,(R Z2271 u112 112),Z3986⟩,⟨Z542,Z1464,Z2655,Z4096⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1795,Z3007,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z999 82),Z2080,Z3765,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1076,(R u98 Z2152 98),Z3906⟩,⟨(R Z347 u79 79),(R u82 Z1329 82),(R u62 Z2337 62),Z4020⟩,⟨Z616,(R u96 Z1540 96),(R (R (R (R u53 Z2726 53) u55 55) u61 61) u181 181),Z4125⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,(R u62 Z3194 62),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z172,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2200,Z3928⟩,⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),(R u53 Z2499 53),Z4040⟩,⟨Z653,(R u98 (R u65 Z1695 65) 98),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z4156⟩,⟨Z922,(R Z1955 u104 104),Z3500,Z922⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R u48 Z2236 48),Z3950⟩,⟨(R Z509 u66 66),Z1428,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4063⟩,⟨Z719,Z1766,(R u125 Z2957 125),Z719⟩,⟨Z964,(R u48 (R u40 Z2020 40) 48),Z3637,Z964⟩⟩,⟨⟨(R u15 Z305 15),Z1282,Z2276,Z3994⟩,⟨Z558,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2670,Z4100⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z1801 34),Z3071,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1023,Z2089,Z3794,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u53 Z1038 53),Z2106,Z3854⟩,⟨(R u15 Z317 15),(R u18 Z1293 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4003⟩,⟨Z598,(R Z1494 u95 95),Z2681,Z4108⟩,⟨(R u48 Z795 48),(R u98 Z1827 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u48 Z795 48)⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1089 18),(R u98 Z2161 98),Z3914⟩,⟨(R Z401 u104 104),Z1349,Z2362,Z4026⟩,⟨(R u15 Z621 15),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u62 (R u53 Z2762 53) 62),Z4131⟩,⟨(R u82 Z901 82),(R Z1903 u117 117),Z3317,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1176 u88 88) u95 95),(R (R Z2221 u111 111) u123 123),Z3934⟩,⟨(R u65 Z446 65),Z1398,(R u34 (R u18 Z2557 18) 34),Z4047⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),Z2922,(R Z670 u79 79)⟩,⟨Z936,Z1971,Z3545,Z936⟩⟩,⟨⟨Z275,Z1251,Z2253,Z3958⟩,⟨(R u15 Z518 15),(R u96 Z1437 96),(R (R Z2642 u119 119) u123 123),Z4083⟩,⟨(R u15 Z725 15),Z1780,Z2969,(R u15 Z725 15)⟩,⟨(R u18 Z971 18),(R u48 (R u40 Z2031 40) 48),Z3651,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1051,(R u34 Z2119 34),Z3896⟩,⟨Z329,(R u18 Z1306 18),(R Z2324 u111 111),Z4010⟩,⟨Z608,(R u62 Z1510 62),Z2696,Z4114⟩,⟨(R u96 Z820 96),(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),(R u96 Z820 96)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1120 82),Z2172,Z3920⟩,⟨(R (R Z405 u88 88) u104 104),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2379 u112 112) u126 126),Z4031⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2801 u117 117) u126 126),Z4146⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3323,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2226,Z3941⟩,⟨(R u65 Z452 65),(R Z1420 u32 32),(R u98 (R u82 Z2583 82) 98),Z4054⟩,⟨Z703,Z1746,(R (R (R Z2935 u59 59) u61 61) u185 185),Z703⟩,⟨Z948,(R (R Z2006 u104 104) u111 111),Z3581,Z948⟩⟩,⟨⟨Z282,Z1260,Z2265,Z3983⟩,⟨(R u15 Z529 15),Z1447,Z2652,Z4091⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1791,(R u62 Z2978 62),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z983 18),Z2070,Z3703,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1072 u117 117),(R u34 Z2134 34),Z3902⟩,⟨Z336,(R u82 Z1323 82),(R u62 (R u48 Z2332 48) 62),Z4014⟩,⟨Z613,Z1532,(R (R (R (R u53 Z2721 53) u55 55) u61 61) u181 181),Z4120⟩,⟨(R u18 (R u1 Z838 1) 18),(R u53 Z1860 53),(R u127 (R u125 Z3163 125) 127),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1132,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3924⟩,⟨(R u1 Z421 1),Z1375,(R u48 (R u40 Z2453 40) 48),Z4037⟩,⟨Z650,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4150⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3488,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1192,Z2231,Z3945⟩,⟨Z491,(R u96 Z1425 96),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4059⟩,⟨Z716,Z1763,(R u125 Z2945 125),Z716⟩,⟨Z961,(R u48 (R u40 Z2013 40) 48),Z3632,Z961⟩⟩,⟨⟨(R Z296 u66 66),Z1273,(R Z2272 u112 112),Z3991⟩,⟨Z547,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2656,Z4097⟩,⟨Z777,Z1796,(R Z3013 u126 126),Z777⟩,⟨(R u82 Z1000 82),Z2083,Z3773,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1077 18),(R u98 Z2154 98),Z3907⟩,⟨(R Z348 u79 79),(R u82 Z1331 82),(R u62 Z2339 62),Z4021⟩,⟨Z617,(R Z1551 u126 126),Z2753,Z4126⟩,⟨(R u82 (R u65 Z864 65) 82),Z1880,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z184,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2205,Z3929⟩,⟨(R u65 Z434 65),(R (R Z1390 u95 95) u123 123),Z2512,Z4042⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),Z4162⟩,⟨Z924,Z1958,Z3505,Z924⟩⟩,⟨⟨(R u65 Z237 65),Z1239,(R u48 Z2240 48),Z3951⟩,⟨(R Z510 u66 66),Z1429,Z2624,Z4079⟩,⟨Z720,Z1768,(R Z2962 u123 123),Z720⟩,⟨Z965,(R u48 (R u40 Z2025 40) 48),Z3639,Z965⟩⟩,⟨⟨(R u15 Z308 15),Z1285,Z2283,Z3995⟩,⟨(R Z559 u79 79),(R u125 Z1480 125),Z2673,Z4103⟩,⟨(R u48 (R u15 Z784 15) 48),(R u34 Z1802 34),Z3085,(R u48 (R u15 Z784 15) 48)⟩,⟨Z1025,Z2091,Z3799,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u53 Z1039 53),Z2112,Z3866⟩,⟨(R u15 Z318 15),(R u18 Z1297 18),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4005⟩,⟨Z599,Z1500,Z2682,Z4110⟩,⟨Z814,(R u98 Z1828 98),Z3111,Z814⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1107 82),(R u98 Z2163 98),Z3915⟩,⟨(R (R Z402 u88 88) u104 104),Z1355,Z2364,Z4027⟩,⟨(R u15 Z622 15),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R u62 Z2767 62),Z4141⟩,⟨(R u82 Z902 82),Z1905,Z3318,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3936⟩,⟨(R u65 Z447 65),Z1403,(R u34 (R u18 Z2560 18) 34),Z4048⟩,⟨Z671,(R u98 Z1739 98),Z2932,Z671⟩,⟨Z937,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3553,Z937⟩⟩,⟨⟨Z276,Z1254,Z2257,Z3959⟩,⟨(R u15 Z519 15),(R u96 Z1438 96),(R (R Z2645 u119 119) u123 123),Z4084⟩,⟨(R u15 Z726 15),Z1781,(R u62 Z2971 62),(R u15 Z726 15)⟩,⟨(R u18 Z972 18),Z2064,Z3661,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1052,(R u34 Z2122 34),Z3899⟩,⟨Z330,(R u82 Z1316 82),Z2329,Z4011⟩,⟨Z609,(R u96 Z1527 96),Z2697,Z4116⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1121 82),Z2174,Z3921⟩,⟨Z406,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 (R u40 Z2446 40) 48),Z4032⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2804 u117 117) u126 126),Z4147⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1916 34) 40),Z3325,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1181 u95 95) u119 119),(R u48 Z2228 48),Z3942⟩,⟨Z455,(R u96 Z1421 96),(R u98 (R u82 Z2586 82) 98),Z4055⟩,⟨Z705,Z1751,(R (R (R Z2938 u59 59) u61 61) u185 185),Z705⟩,⟨Z950,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3582,Z950⟩⟩,⟨⟨Z287,Z1262,Z2269,Z3984⟩,⟨(R u15 Z530 15),Z1452,Z2653,Z4092⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1792,Z2989,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z985 18),Z2076,Z3706,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1074 u117 117),(R u98 Z2145 98),Z3904⟩,⟨Z342,(R u82 Z1325 82),(R u48 Z2333 48),Z4017⟩,⟨Z614,Z1534,(R (R (R (R u53 Z2722 53) u55 55) u61 61) u181 181),Z4121⟩,⟨(R u18 (R u1 Z840 1) 18),(R u53 Z1866 53),(R u127 (R u125 Z3166 125) 127),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1135,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3926⟩,⟨(R u1 Z423 1),Z1381,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z4038⟩,⟨Z651,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4154⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),Z3489,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1208 u32 32),Z2233,Z3948⟩,⟨Z497,(R u96 Z1426 96),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4061⟩,⟨Z717,Z1764,(R u125 Z2955 125),Z717⟩,⟨Z962,(R u48 (R u40 Z2016 40) 48),Z3633,Z962⟩⟩,⟨⟨Z300,Z1274,(R Z2274 u112 112),Z3992⟩,⟨Z548,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2664,Z4098⟩,⟨(R u15 Z778 15),Z1799,(R Z3016 u126 126),(R u15 Z778 15)⟩,⟨(R u82 Z1011 82),Z2086,Z3774,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1081 18),(R u98 Z2157 98),Z3908⟩,⟨(R Z352 u79 79),(R u82 Z1332 82),(R u62 (R u48 Z2341 48) 62),Z4022⟩,⟨Z618,(R u96 Z1644 96),(R u62 (R u53 Z2755 53) 62),Z4127⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2211,Z3930⟩,⟨(R u65 Z437 65),(R (R Z1392 u95 95) u123 123),(R Z2537 u117 117),Z4043⟩,⟨Z664,(R u98 Z1731 98),(R (R (R Z2911 u88 88) u104 104) u128 128),Z4163⟩,⟨Z926,(R u40 Z1959 40),Z3517,Z926⟩⟩,⟨⟨(R u65 Z238 65),Z1242,(R u48 Z2241 48),Z3954⟩,⟨Z512,Z1430,Z2630,Z4080⟩,⟨Z721,Z1769,Z2965,Z721⟩,⟨Z966,(R u48 (R u40 Z2026 40) 48),Z3641,Z966⟩⟩,⟨⟨(R u15 Z309 15),Z1286,Z2294,Z3996⟩,⟨(R Z564 u79 79),(R u125 Z1482 125),Z2678,Z4104⟩,⟨(R u48 (R u15 Z786 15) 48),(R u40 (R u34 Z1810 34) 40),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u53 Z1027 53),Z2093,Z3800,(R u53 Z1027 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u53 Z1043 53),Z2114,Z3868⟩,⟨(R u15 Z320 15),(R u18 Z1299 18),(R u125 Z2308 125),Z4006⟩,⟨Z605,(R u62 Z1507 62),Z2690,Z4111⟩,⟨(R u96 Z815 96),(R u98 Z1829 98),Z3117,(R u96 Z815 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1109 82),Z2166,Z3916⟩,⟨(R (R Z403 u88 88) u104 104),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2376 u112 112) u126 126),Z4028⟩,⟨Z628,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R u62 Z2768 62),Z4142⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1906 34) 40),Z3319,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1178 u88 88) u119 119),Z2223,Z3937⟩,⟨(R u65 Z449 65),Z1404,(R u34 (R u18 Z2561 18) 34),Z4052⟩,⟨Z681,(R u98 Z1742 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z681⟩,⟨Z940,Z1997,Z3559,Z940⟩⟩,⟨⟨Z277,Z1256,Z2258,Z3981⟩,⟨(R u15 Z524 15),(R u96 Z1439 96),(R (R Z2646 u119 119) u123 123),Z4089⟩,⟨(R u15 Z729 15),Z1789,(R u62 Z2972 62),(R u15 Z729 15)⟩,⟨(R u18 Z974 18),Z2065,Z3670,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1063,(R u34 Z2125 34),Z3900⟩,⟨Z332,(R u82 Z1319 82),(R u48 Z2330 48),Z4012⟩,⟨Z610,(R u96 Z1528 96),Z2699,Z4117⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1850 u104 104),(R (R Z3122 u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1129,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3922⟩,⟨(R u1 Z417 1),Z1369,(R u48 Z2448 48),Z4034⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1668 1) 34),Z2859,Z4148⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3327,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1186,(R u48 Z2229 48),Z3943⟩,⟨Z486,Z1423,(R u98 (R u82 Z2587 82) 98),Z4057⟩,⟨Z711,Z1752,(R u125 Z2943 125),Z711⟩,⟨Z952,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3586,Z952⟩⟩,⟨⟨Z288,Z1265,(R Z2270 u112 112),Z3985⟩,⟨(R u15 Z531 15),Z1455,Z2654,Z4095⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1794,Z2995,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z998 82),Z2077,Z3756,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1075 u117 117),(R u98 Z2151 98),Z3905⟩,⟨Z345,(R u82 Z1328 82),(R u62 Z2335 62),Z4018⟩,⟨Z615,(R u96 Z1538 96),(R (R (R (R u53 Z2724 53) u55 55) u61 61) u181 181),Z4122⟩,⟨(R u82 (R u65 Z859 65) 82),(R u53 Z1872 53),(R (R u125 (R Z3175 u117 117) 125) u126 126),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z139,Z1141,Z2198,Z3927⟩,⟨(R u1 Z424 1),(R Z1388 u95 95),Z2488,Z4039⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4155⟩,⟨Z917,(R u98 Z1950 98),Z3495,Z917⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R u48 Z2235 48),Z3949⟩,⟨Z498,(R u96 Z1427 96),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4062⟩,⟨Z718,Z1765,(R u125 Z2956 125),Z718⟩,⟨Z963,(R u48 (R u40 Z2019 40) 48),Z3635,Z963⟩⟩,⟨⟨(R u15 Z302 15),Z1277,(R Z2275 u112 112),Z3993⟩,⟨Z554,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2665,Z4099⟩,⟨(R u15 Z779 15),(R u40 (R u34 Z1800 34) 40),(R Z3017 u126 126),(R u15 Z779 15)⟩,⟨(R u82 Z1012 82),Z2088,Z3793,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1083 18),(R u98 Z2158 98),Z3911⟩,⟨Z353,(R u82 Z1334 82),(R u62 (R u48 Z2343 48) 62),Z4023⟩,⟨(R u15 Z619 15),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u53 Z2757 53),Z4129⟩,⟨(R u18 Z894 18),Z1893,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u18 Z894 18)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2217 u111 111) u123 123),Z3932⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),(R Z2539 u117 117),Z4044⟩,⟨(R Z667 u79 79),(R u98 Z1732 98),Z2912,Z4165⟩,⟨Z934,(R u40 Z1962 40),Z3521,Z934⟩⟩,⟨⟨(R u65 Z239 65),Z1247,(R u48 Z2242 48),Z3955⟩,⟨(R u15 Z513 15),(R u96 Z1432 96),Z2636,Z4081⟩,⟨Z722,Z1777,(R u62 Z2966 62),Z722⟩,⟨Z967,(R u48 (R u40 Z2028 40) 48),Z3642,Z967⟩⟩,⟨⟨(R u15 Z314 15),Z1288,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3997⟩,⟨Z565,(R u125 Z1491 125),Z2679,Z4106⟩,⟨(R u48 Z790 48),(R u40 (R u34 Z1811 34) 40),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u48 Z790 48)⟩,⟨(R u53 Z1032 53),Z2097,Z3823,(R u53 Z1032 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
