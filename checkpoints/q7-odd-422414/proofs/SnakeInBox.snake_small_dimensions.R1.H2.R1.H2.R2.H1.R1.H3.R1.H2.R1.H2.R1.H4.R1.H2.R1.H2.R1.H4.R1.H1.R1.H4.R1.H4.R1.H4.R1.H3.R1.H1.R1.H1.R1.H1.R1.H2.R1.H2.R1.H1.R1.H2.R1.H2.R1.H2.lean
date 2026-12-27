import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456320278586) (lf 90119) (lf 90119)) (lf 97318524493969) (lf 6241820755) (lf 3375385)) (node (lf 1243039680132481045) (lf 3825655833) (lf 12765570287955625001034) (lf 3293509)) (node (lf 1288081172555055126) (lf 1876169) (lf 133056343867619) (lf 3375481)) (node (lf 12416589993) (lf 15906480331) (lf 1085497268139327664) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 15369617486) (lf 2885902347) (lf 2885902347)) (lf 12550840499) (lf 14832803989) (lf 3195173)) (node (lf 12282175639) (lf 1414163272303001642) (lf 53332555816989) (lf 3162451)) (node (lf 15100747921) (lf 117661570236615) (lf 1612345848116297766) (lf 3441023)) (node (lf 129205167038635) (lf 114912858267791) (lf 7852679253) (lf 128653464518686))) (node (node (node (lf 43433863536651) (lf 126458467762266) (lf 43433863536651) (lf 43433863536651)) (lf 7852236853) (lf 118761685926086) (lf 3506479)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 1008927827197329612) (lf 3375457)) (node (lf 1368103) (lf 15638012103) (lf 132506789159081) (lf 9664503824)) (node (lf 11611234445) (lf 123709085573321) (lf 7852499005) (lf 100067235512366))) (node (node (node (lf 10035389090457605750792) (lf 16241279077) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1396146674501730326) (lf 6510288969) (lf 3440955)) (node (lf 120409073885339) (lf 4094107697) (lf 12986944728738600517712) (lf 3309929)) (node (lf 126455515512999) (lf 129207314800843) (lf 129758144512170) (lf 15369175064)) (node (lf 97318524510375) (lf 63228026216531) (lf 3326211) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 13825065027) (lf 1543626759) (lf 1543626759)) (lf 132503030800529) (lf 7852466261) (lf 3293467)) (node (lf 954862087519273109) (lf 466985) (lf 121510733439179) (lf 3342663)) (node (lf 10671579279) (lf 47834058006599) (lf 860261) (lf 3539321)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 1666395641519816786) (lf 10603487262))) (node (node (node (lf 112161729937549) (lf 133054732320846) (lf 112161729937549) (lf 112161729937549)) (lf 133603213631667) (lf 48934106587207) (lf 3326245)) (node (lf 118209782161559) (lf 103916399648939) (lf 6510321749) (lf 3359063)) (node (lf 319523) (lf 5436416071) (lf 127008828350631) (lf 83572547584016)) (node (lf 128655344107691) (lf 114363102445710) (lf 958517) (lf 12214255651))) (node (node (node (lf 43433863667727) (lf 15033213024) (lf 43433863667727) (lf 43433863667727)) (lf 16443154611) (lf 118211594469526) (lf 3162419)) (node (lf 50029859676187) (lf 4094124085) (lf 6510338127) (lf 3514795)) (node (lf 30239724199943) (lf 15638143177) (lf 59930565173291) (lf 85772107743256)) (node (lf 12684992653) (lf 123709085573265) (lf 208914994659388) (lf 117659421818926))) (node (node (node (lf 14027202705) (lf 133056342933606) (lf 14027202705) (lf 14027202705)) (lf 100617327796375) (lf 123709622509781) (lf 3350935)) (node (lf 14698373275) (lf 21475295280) (lf 1585320401323098192) (lf 3441003)) (node (lf 3288670247) (lf 1679437) (lf 7315742797) (lf 133051108442136)) (node (lf 96768768688270) (lf 120410953392339) (lf 3482023) (lf 15369420854)))) (node (node (node (node (lf 4764917767) (lf 1876035) (lf 4764917767) (lf 4764917767)) (lf 63225878454323) (lf 7852433429) (lf 3522845)) (node (lf 47830836387863) (lf 101717040857240) (lf 990912328639266970) (lf 3293515)) (node (lf 10671595665) (lf 56630151012359) (lf 1908965) (lf 3391869)) (node (lf 58827831894059) (lf 44535523106831) (lf 134706483716307) (lf 10603749406))) (node (node (node (lf 25839664226315) (lf 15369683030) (lf 25839664226315) (lf 25839664226315)) (lf 1482805) (lf 47834326425623) (lf 3309863)) (node (lf 118209782210711) (lf 846779546229620890) (lf 6510321693) (lf 3359067)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 127558852591782) (lf 95667175669776)) (node (lf 3020251149) (lf 53331750412361) (lf 7852597305) (lf 14362001443))) (node (node (node (lf 113811198713999) (lf 16107962464) (lf 113811198713999) (lf 113811198713999)) (lf 12685058197) (lf 53332287348809) (lf 3359031)) (node (lf 50031738740763) (lf 4094074909) (lf 6376087583) (lf 3342691)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 1433647) (lf 132505178546321) (lf 1966304) (lf 15369355310))) (node (node (lf 1269911) (lf 101167352037526) (lf 119311441666201) (lf 3473729)) (node (lf 10478164998020038557708) (lf 811075) (lf 1843409) (lf 3309933)) (node (lf 3825606697) (lf 5167996941) (lf 132507057873069) (lf 102265050841116)) (node (lf 3288719405) (lf 14698586323) (lf 3293449) (lf 133053121708086)))) (node (node (node (node (lf 109962438312073) (lf 117661569302606) (lf 109962438312073) (lf 109962438312073)) (lf 11289920815357093109794) (lf 14832836821) (lf 3473695)) (node (lf 47832447049751) (lf 33539064487979) (lf 1810525) (lf 3490127)) (node (lf 15100797073) (lf 118211393167559) (lf 57731273482279) (lf 3539325)) (node (lf 90068884478223274941366282) (lf 12322848423588720590862) (lf 134156727763122) (lf 123155906297886))) (node (node (node (lf 43432789811215) (lf 133055269191766) (lf 43432789811215) (lf 43432789811215)) (lf 4094107701) (lf 12617996332616565440534) (lf 3326251)) (node (lf 10330573028832560988168) (lf 846779546229620890) (lf 123709890977997) (lf 3539291)) (node (lf 1482925) (lf 7047028745) (lf 7047274537) (lf 113259361976336)) (node (lf 7315365933) (lf 12396576851988690042896) (lf 206715971371064) (lf 15435874339))) (node (node (node (lf 113261375783055) (lf 15704342629) (lf 113261375783055) (lf 113261375783055)) (lf 31339772698647) (lf 5973401625) (lf 3506487)) (node (lf 102815008792731) (lf 499741) (lf 1843297) (lf 3457383)) (node (lf 127005338443943) (lf 99740291233316286277107722) (lf 130307900334251) (lf 117657945423896)) (node (lf 1360113478899417126) (lf 1728595) (lf 3227907) (lf 133052584837166))) (node (node (lf 1728667) (lf 3825655849) (lf 1008925627905638552) (lf 3178821)) (node (lf 121508719730837) (lf 827477) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 11879653543) (lf 7315628109) (lf 16175177905) (lf 119857237147676)) (node (lf 3288670225) (lf 16309215443) (lf 3178773) (lf 119859250413626))))) (node (node (node (node (node (lf 1161964990027087878) (lf 128655343566906) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 132503030849705) (lf 7852433491) (lf 3490073)) (node (lf 1243039680132513813) (lf 3825639449) (lf 12765570287955625000986) (lf 3342661)) (node (lf 1288081172555055118) (lf 1745101) (lf 133056612303075) (lf 3424633)) (node (lf 15637815465) (lf 14832771277) (lf 1990771) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 126457662455886) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 16443416725) (lf 3227941)) (node (lf 14429659287) (lf 1414163272303001626) (lf 6241869909) (lf 3277139)) (node (lf 123155906789520) (lf 126457663258823) (lf 1612345848116068390) (lf 3473791)) (node (lf 129205167055019) (lf 113813078204559) (lf 7852679221) (lf 16107421726))) (node (node (node (lf 25840603750407) (lf 128657491050586) (lf 25840603750407) (lf 25840603750407)) (lf 7852171285) (lf 972895731106496662) (lf 3522863)) (node (lf 1269787) (lf 4094124061) (lf 1008927826794610844) (lf 3408225)) (node (lf 30239724216359) (lf 13490512009) (lf 1049465172316979368) (lf 126453501706256)) (node (lf 15906218155) (lf 132505178595529) (lf 7315628093) (lf 102266258800686))) (node (node (node (lf 9731956873) (lf 16242221170) (lf 9731956873) (lf 9731956873)) (lf 1396146124410372118) (lf 53332287234073) (lf 3473723)) (node (lf 12550660251) (lf 175925887434800) (lf 1585320401457348696) (lf 3342697)) (node (lf 126456052383911) (lf 119860593524939) (lf 129758144315562) (lf 126454038577176)) (node (lf 97318524510351) (lf 12470404365078758056002) (lf 3350935) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 5973385237) (lf 3375389)) (node (lf 1237015) (lf 466969) (lf 121510733373595) (lf 3424585)) (node (lf 10671546511) (lf 56630687899719) (lf 893029) (lf 3187075)) (node (lf 1400875) (lf 1695823) (lf 1666395641519816754) (lf 95668115193886))) (node (node (node (lf 112161730035853) (lf 119861129461846) (lf 112161730035853) (lf 112161730035853)) (lf 16308953267) (lf 48934106587159) (lf 3162407)) (node (lf 12282224791) (lf 103916399648923) (lf 53332555767837) (lf 3424599)) (node (lf 352291) (lf 5973286983) (lf 127558852821190) (lf 85771570872336)) (node (lf 1417261) (lf 113813011087502) (lf 134706483601589) (lf 12482723875))) (node (node (node (lf 81605370723237347941498886) (lf 15369764960) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12685090997) (lf 1777753) (lf 3277107)) (node (lf 50031738724379) (lf 33539064438813) (lf 6510338079) (lf 3539297)) (node (lf 56628540203047) (lf 1663051) (lf 58830516477995) (lf 86871619387416)) (node (lf 15906349229) (lf 132505178595473) (lf 208914457788476) (lf 119858445107246))) (node (node (node (lf 7674638247921714299016) (lf 16108044394) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135846) (lf 119311441764505) (lf 3375425)) (node (lf 1286173) (lf 581699) (lf 15101305049) (lf 3457387)) (node (lf 3825541159) (lf 5436448843) (lf 7315742765) (lf 86871887822876)) (node (lf 96768768655502) (lf 133605092925651) (lf 3514795) (lf 126456051843126)))) (node (node (node (node (lf 9740205152083657170950) (lf 15704342595) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225878470707) (lf 14564368595) (lf 3359007)) (node (lf 47832447000599) (lf 101717040758936) (lf 120960977617050) (lf 3342667)) (node (lf 15100797085) (lf 56630687883271) (lf 1941733) (lf 3416479)) (node (lf 58827026554891) (lf 43435743043599) (lf 133605898215603) (lf 113260301500446))) (node (node (node (lf 17043571204103) (lf 126458199326806) (lf 17043571204103) (lf 17043571204103)) (lf 3825639475) (lf 12617996333166656897094) (lf 3162411)) (node (lf 1253401) (lf 103366643826858) (lf 6241755165) (lf 3391835)) (node (lf 1417385) (lf 5436416009) (lf 127008761233574) (lf 100065222246416)) (node (lf 4094042157) (lf 53331750412305) (lf 7852466233) (lf 14630469667))) (node (node (node (lf 113811198828687) (lf 133055940280416) (lf 113811198828687) (lf 113811198828687)) (lf 16443220149) (lf 6510288983) (lf 3408183)) (node (lf 10404368998033204142090) (lf 499765) (lf 6376054863) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 50033081278475) (lf 13355929156955920744490) (lf 102264782405656)) (node (lf 26941189349415) (lf 132506252353681) (lf 3162371) (lf 126455514972206))) (node (node (lf 1466519) (lf 100617260679318) (lf 123709622493337) (lf 3506497)) (node (lf 12684861595) (lf 598083) (lf 1859683) (lf 3285391)) (node (lf 3288670217) (lf 6241787981) (lf 1067481769849749676) (lf 10469531676)) (node (lf 3288719401) (lf 16309199059) (lf 3178765) (lf 12482797626)))) (node (node (node (node (lf 1812062219) (lf 119860592590926) (lf 1812062219) (lf 1812062219)) (lf 102816619602099) (lf 16443449557) (lf 3490079)) (node (lf 10256632915856673923078) (lf 33539064487963) (lf 53332555817045) (lf 3539279)) (node (lf 10537345169) (lf 127007486189767) (lf 57731273252903) (lf 3359103)) (node (lf 90068884532266470469812234) (lf 12322848423038629232654) (lf 133605831098546) (lf 10604027934))) (node (node (node (lf 43433863553039) (lf 123159932829786) (lf 43433863553039) (lf 43433863553039)) (lf 3825639445) (lf 119311441748167) (lf 3359023)) (node (lf 14563877013) (lf 102816283967642) (lf 123709890977949) (lf 3244381)) (node (lf 1876141) (lf 99135754527527676485877768) (lf 13282128667113555558440) (lf 117657408552976)) (node (lf 7315234829) (lf 123709085573325) (lf 206715166064696) (lf 15704342563))) (node (node (node (lf 927837191354318991) (lf 15705350250) (lf 927837191354318991) (lf 927837191354318991)) (lf 30239992635415) (lf 6510288981) (lf 3522871)) (node (lf 120407194837147) (lf 103916399665309) (lf 53332690051161) (lf 3506535)) (node (lf 127005875314855) (lf 120410416455883) (lf 130307900137643) (lf 119856968712216)) (node (lf 1360113478899417102) (lf 50033618231379) (lf 3260675) (lf 102266795671606))) (node (node (lf 1728691) (lf 3825655833) (lf 1008925627905540248) (lf 3195205)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 12416524455) (lf 7315496973) (lf 16175145169) (lf 123155772080156)) (node (lf 11215841098488869093392) (lf 16309248211) (lf 3277077) (lf 123157785346106))))) (node (node (node (node (node (lf 1006706695) (lf 16107651130) (lf 1006706695) (lf 1006706695)) (lf 132503030849681) (lf 5704933397) (lf 3522841)) (node (lf 10537345173) (lf 466997) (lf 12765570287955624935450) (lf 3162439)) (node (lf 1288081172555022350) (lf 125358554317000) (lf 1876069) (lf 3449251)) (node (lf 12416524425) (lf 15906513101) (lf 64329148555315) (lf 16107405340))) (node (node (node (lf 9887797121270329483274) (lf 128656685744206) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16308936883) (lf 1761367) (lf 3260709)) (node (lf 100615985504407) (lf 1414163272302936090) (lf 6241869901) (lf 3293523)) (node (lf 123155906756752) (lf 126458200129735) (lf 1612345298024710182) (lf 3506559)) (node (lf 102266259734699) (lf 114363102478534) (lf 7852679221) (lf 133051511095326))) (node (node (node (lf 43432789794823) (lf 16107913306) (lf 43432789794823) (lf 43432789794823)) (lf 12416622771) (lf 118761685926038) (lf 3211569)) (node (lf 17044376608779) (lf 499771) (lf 6510338139) (lf 3440993)) (node (lf 56628003282983) (lf 14564335817) (lf 1080992018976014504) (lf 16107307024)) (node (lf 12685025453) (lf 114912858284177) (lf 208914994790492) (lf 11677491246))) (node (node (node (lf 114908697059465) (lf 128658296356966) (lf 114908697059465) (lf 114908697059465)) (lf 101717107957911) (lf 6510288921) (lf 3506491)) (node (lf 14698143899) (lf 21475328056) (lf 1585320401457348688) (lf 3359083)) (node (lf 126456052433063) (lf 128656686547147) (lf 129207784521898) (lf 128653061865496)) (node (lf 96218744414351) (lf 12470512451469814947906) (lf 3416479) (lf 123157516910646)))) (node (node (node (node (lf 4764852231) (lf 14630469699) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 7852499029) (lf 3391773)) (node (lf 17044108140551) (lf 101717107974297) (lf 120410684874907) (lf 3162443)) (node (lf 87421510402190) (lf 56630687948871) (lf 958565) (lf 3219847)) (node (lf 58827026571307) (lf 44535523139655) (lf 1666395641519685682) (lf 100066161770526))) (node (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 16308986035) (lf 52232775720983) (lf 3211559)) (node (lf 14429708439) (lf 103916399583387) (lf 6510321741) (lf 3490135)) (node (lf 417827) (lf 7047028807) (lf 127558852821158) (lf 86871082516496)) (node (lf 3288703019) (lf 1712209) (lf 134705476960436) (lf 548899))) (node (node (node (lf 96217938927759) (lf 126458870415456) (lf 96217938927759) (lf 96217938927759)) (lf 12416622741) (lf 53332287348821) (lf 3309875)) (node (lf 32437673615371) (lf 4094124077) (lf 6376087639) (lf 3162467)) (node (lf 56628003266567) (lf 50033081294923) (lf 1630362445917470794) (lf 10200834072)) (node (lf 15906218125) (lf 132506252353741) (lf 3129438) (lf 123156980039726))) (node (node (node (lf 1466517) (lf 133056611369066) (lf 1466517) (lf 1466517)) (lf 101167352135830) (lf 123709622509769) (lf 3408193)) (node (lf 10478164998020038606868) (lf 614467) (lf 1843421) (lf 3539307)) (node (lf 2751782921) (lf 6241755211) (lf 13429720636300764741676) (lf 95667980976156)) (node (lf 96218677297294) (lf 14430150867) (lf 3547567) (lf 128655075131446)))) (node (node (node (node (lf 92919001391241) (lf 1966147) (lf 92919001391241) (lf 92919001391241)) (lf 11289668611578937106466) (lf 14832804051) (lf 3408159)) (node (lf 30238650327047) (lf 101716906541208) (lf 120960977551514) (lf 3359055)) (node (lf 10671562897) (lf 98531217785703672605851654) (lf 2007269) (lf 3441021)) (node (lf 58827831861259) (lf 12322848423588720623686) (lf 134156727894226) (lf 117658348077086))) (node (node (node (lf 25839664226311) (lf 128657222615126) (lf 25839664226311) (lf 25839664226311)) (lf 4094074931) (lf 12617996333166656897046) (lf 3244331)) (node (lf 48932092846101) (lf 103366643826842) (lf 105180088500219139439820828) (lf 3440987)) (node (lf 1482921) (lf 7047159881) (lf 1908841) (lf 102264245534736)) (node (lf 3288702989) (lf 53331750395921) (lf 206715971502168) (lf 15033172003))) (node (node (node (lf 95668115996815) (lf 15435874405) (lf 95668115996815) (lf 95668115996815)) (lf 1499191) (lf 53332287348761) (lf 3424567)) (node (lf 10404369013426366930954) (lf 4094009373) (lf 6376054815) (lf 3408231)) (node (lf 88859811120682653817520134) (lf 58829979607051) (lf 1630361895557480490) (lf 10201096216)) (node (lf 26941189349391) (lf 8265082710607389065360) (lf 3187075) (lf 128654538260526))) (node (node (lf 1728663) (lf 1515577) (lf 123709622395033) (lf 3522881)) (node (lf 12684861589) (lf 696393) (lf 63229100089443) (lf 3482023)) (node (lf 7046832169) (lf 7315529805) (lf 1080994217999302828) (lf 113260167282716)) (node (lf 3288719377) (lf 133605361377491) (lf 3244303) (lf 113262180548666)))) (node (node (node (node (lf 2885804043) (lf 123159127523406) (lf 2885804043) (lf 2885804043)) (lf 12282405043) (lf 14564368533) (lf 3522847)) (node (lf 10256777044238889312262) (lf 33539064422427) (lf 53332555817037) (lf 3211601)) (node (lf 15100780697) (lf 127008023060679) (lf 56631493189671) (lf 3383707)) (node (lf 102816082665643) (lf 114912858300615) (lf 2007157) (lf 15369224222))) (node (node (node (lf 25840603750411) (lf 14630559834) (lf 25840603750411) (lf 25840603750411)) (lf 7852204085) (lf 119311441649815) (lf 3408175)) (node (lf 119309428007061) (lf 1548349) (lf 121510733455517) (lf 3293533)) (node (lf 1876149) (lf 14027399367) (lf 132506789404873) (lf 119856431841296)) (node (lf 11879686315) (lf 132505178595533) (lf 7852630109) (lf 1966115))) (node (node (node (lf 1187857) (lf 1966181) (lf 1187857) (lf 1187857)) (lf 1396146674501828646) (lf 53332287332377) (lf 3359035)) (node (lf 12550643867) (lf 103916399599773) (lf 53332555800657) (lf 3539303)) (node (lf 127005875364007) (lf 129206509478091) (lf 129207851638955) (lf 123155503644696)) (node (lf 1360113478899384334) (lf 63227757764691) (lf 3285391) (lf 12214362166))) (node (node (lf 945853788618670228) (lf 466999) (lf 1008925627771322520) (lf 3227973)) (node (lf 1302559) (lf 1679561) (lf 133606435250403) (lf 3539315)) (node (lf 11342766217) (lf 14027432139) (lf 16175145137) (lf 10469810204)) (node (lf 97318524526737) (lf 1744981) (lf 3211543) (lf 12483076154))))) (node (node (node (node (node (lf 2617319431) (lf 133053390143546) (lf 2617319431) (lf 2617319431)) (lf 132503030833297) (lf 6241853525) (lf 3244315)) (node (lf 12147990677) (lf 3825541145) (lf 12765570287405265141786) (lf 3211591)) (node (lf 10671579287) (lf 1630279) (lf 827491) (lf 3506553)) (node (lf 15637881001) (lf 15906611405) (lf 64329148424243) (lf 133051376877596))) (node (node (node (lf 95118293082253) (lf 16107814990) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 52232775721043) (lf 3309861)) (node (lf 118208171548823) (lf 1414162721943142426) (lf 6241869853) (lf 3342675)) (node (lf 123155772539024) (lf 1646665) (lf 128108608413863) (lf 3539327)) (node (lf 128654538801323) (lf 114363102478478) (lf 958549) (lf 11677319203))) (node (node (node (lf 43433863536647) (lf 133055537627226) (lf 43433863536647) (lf 43433863536647)) (lf 12685058227) (lf 118761685827734) (lf 3244337)) (node (lf 32437673631771) (lf 33539064504349) (lf 6510338135) (lf 3490145)) (node (lf 56628540153895) (lf 15638077641) (lf 1925227) (lf 133050571571216)) (node (lf 15906250925) (lf 132506252353743) (lf 208914994790460) (lf 113261375242286))) (node (node (node (lf 14026940559) (lf 16108011622) (lf 14026940559) (lf 14026940559)) (lf 101717107859607) (lf 5973286937) (lf 3522875)) (node (lf 120409073901723) (lf 21475328048) (lf 1585320401457315920) (lf 3391851)) (node (lf 1384489) (lf 128657491853515) (lf 1941613) (lf 16107372568)) (node (lf 96768768688294) (lf 12470512453668838203458) (lf 3449251) (lf 12214640694)))) (node (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 63225610018867) (lf 6241820693) (lf 3490077)) (node (lf 30238650343447) (lf 101717107875993) (lf 120960977617098) (lf 3244363)) (node (lf 10671595673) (lf 47834057990151) (lf 1876195) (lf 3375485)) (node (lf 58827831877675) (lf 44535523139599) (lf 1666395090623021106) (lf 102265185058846))) (node (node (node (lf 17043571204107) (lf 14362124374) (lf 17043571204107) (lf 17043571204107)) (lf 1089973376620331187) (lf 52232641470487) (lf 3260711)) (node (lf 14429905047) (lf 102816351084699) (lf 53332555702301) (lf 3539287)) (node (lf 811043) (lf 5973352521) (lf 1044962122311188646) (lf 9663963152)) (node (lf 4094009387) (lf 53331750412365) (lf 7852597337) (lf 13825064995))) (node (node (node (lf 113810124972175) (lf 128657893703776) (lf 113810124972175) (lf 113810124972175)) (lf 16443187381) (lf 5973401685) (lf 3326259)) (node (lf 50029859659787) (lf 4094124061) (lf 6376087631) (lf 3309923)) (node (lf 56628540137479) (lf 58829174317131) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 8707709976289488486540) (lf 132505178579089) (lf 1974497) (lf 11677769774))) (node (node (node (lf 1728661) (lf 16242311282) (lf 1728661) (lf 1728661)) (lf 828762948696850582) (lf 123709622509721) (lf 3440961)) (node (lf 10478164998020038606860) (lf 680003) (lf 1843417) (lf 3244397)) (node (lf 7046766631) (lf 7315497035) (lf 132507057873101) (lf 100066027552796)) (node (lf 1450033) (lf 133605361361107) (lf 3383707) (lf 16107618358)))) (node (node (node (node (lf 109962438246537) (lf 16241279043) (lf 109962438246537) (lf 109962438246537)) (lf 11289920813158069854242) (lf 16443416787) (lf 3440927)) (node (lf 47830836371463) (lf 1531963) (lf 120410617757850) (lf 3457359)) (node (lf 15100797081) (lf 98531217821732469624815622) (lf 1892455) (lf 3506557)) (node (lf 90067113590792198824411146) (lf 12322848423588720623630) (lf 134156727894194) (lf 119857371365406))) (node (node (node (lf 25840603766799) (lf 16107880534) (lf 25840603766799) (lf 25840603766799)) (lf 7852171315) (lf 12617996333166656798742) (lf 3309867)) (node (lf 10330573028832560988180) (lf 103366643761306) (lf 123709890978005) (lf 3490139)) (node (lf 1876137) (lf 5973286921) (lf 7047274569) (lf 9664225296)) (node (lf 7315267629) (lf 53331750363153) (lf 206715971502136) (lf 1876003))) (node (node (node (lf 113260302041231) (lf 15436914790) (lf 113260302041231) (lf 113260302041231)) (lf 31339772796951) (lf 5973401673) (lf 3473719)) (node (lf 10671595675) (lf 499757) (lf 6375989279) (lf 3424615)) (node (lf 100617059377319) (lf 99740291179273090748661770) (lf 130307900334283) (lf 113259898847256)) (node (lf 26941189316623) (lf 8855446076609772716176) (lf 3195139) (lf 16107552814))) (node (node (lf 1466523) (lf 3825655861) (lf 1008925627905638600) (lf 3547567)) (node (lf 14832607389) (lf 696397) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 7046897705) (lf 5436448781) (lf 16175177937) (lf 117658213859356)) (node (lf 3288702993) (lf 14698602707) (lf 3490065) (lf 117660227125306)))) (node (node (node (node (lf 5033287691) (lf 13825253454) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 16443482325) (lf 3178789)) (node (lf 10671562903) (lf 32439015923739) (lf 6510321755) (lf 3260753)) (node (lf 15100780689) (lf 127008023109831) (lf 1612345848116297798) (lf 3408255)) (node (lf 129204361732267) (lf 114912858300559) (lf 958579) (lf 126454441230366))) (node (node (node (lf 43432789794827) (lf 15369715802) (lf 43432789794827) (lf 43432789794827)) (lf 4094074901) (lf 118211661586583) (lf 3457327)) (node (lf 14564139161) (lf 4094124085) (lf 121510733389981) (lf 3318163)) (node (lf 125356406571176) (lf 14564270279) (lf 132506789404841) (lf 123154966773776)) (node (lf 12684992683) (lf 114912858316945) (lf 7852630077) (lf 16241279011))) (node (node (node (lf 10035389090457605750796) (lf 1966309) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1396146674501828630) (lf 5973385241) (lf 3391803)) (node (lf 14698127515) (lf 103915929829532) (lf 12986944728738600517712) (lf 3211625)) (node (lf 100067236446375) (lf 129207314784459) (lf 129758144512202) (lf 10201374744)) (node (lf 1360112928808026126) (lf 63228026200147) (lf 3293443) (lf 113261912113206))) (node (node (lf 46732801187861) (lf 3825655849) (lf 1794139) (lf 3260741)) (node (lf 17044242358287) (lf 1745097) (lf 128658297356515) (lf 3252619)) (node (lf 15637749927) (lf 14832738507) (lf 16174948529) (lf 15369207836)) (node (lf 132503030849709) (lf 5973385299) (lf 3293463) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc12438c3f50881 0xcf41d34873868a 0x1c7436948758756 0x21de38e86128da7) (w 0x21ee08088798cd6 0x1d8a43ec0a30889 0x1c74335487f88ca 0x214423287669103)) (q (w 0x221606881009107 0x19d2443c0710569 0x21fc42646758bda 0xba42f5867290ff) (w 0x30c15a48898c36 0x223638287029117 0x22462db888f8cde 0x14aa449c0d10ff5))) (q (q (w 0x11c4182489589fa 0x226638e863a912f 0x226e38187050d89 0x227e2dc889d89ce) (w 0x1b02450c0730b35 0x1c942e648a390ee 0x229e30d85eb114b 0x1c6c2e648a9820a)) (q (w 0x22b638088ab8bde 0x1c6a457c71d0e01 0x22c62e686c10e3a 0x1c7432e48b389ce) (w 0x1a0435f8626916b 0x22e617d88b78262 0x1b6245dc8ad0b71 0x22fe29288bd8bd2)))) (q (q (q (w 0x57a460c17b04d9 0x220431d48c38456 0x220645786508c77 0x9b2457c361091d) (w 0x5fc2a248c584ea 0x23261fa848e918f 0xea4465c37d10e5 0xefc1e28304919b)) (q (w 0x284115826c877f 0x166c2948272878b 0x1dc2cd48cf8456 0x234e2f6861c91a3) (w 0x7b22fbc6c90bed 0x8a413648d58346 0x236611482b291af 0x236e42284a10f09))) (q (q (w 0x173246ec2c30f09 0x1c042f7871b098e 0xad246fc4530b72 0x1e3a470c22d01c6) (w 0x7aa471c78b0346 0x131c41548e580a6 0x39424948e7898a 0x20b4266883a91d3)) (q (w 0x34408148e791ce 0x233646683aa91d7 0x56c298818704d5 0x1314265879691db) (w 0x20ec268879891df 0x6440ed48ef91de 0x1926385864891e3 0x23ce09882170c3e))))) (q (q (q (q (w 0x97247ac0b10219 0x149c2a148f784fa 0xb1417148f98682 0x23f612785ac91f7) (w 0x23fe19e8345088d 0xcf419183bd0609 0x222e15e888a9203 0x19aa481c08f0209)) (q (w 0xb941508905916a 0x18fc0ee4907858a 0x1bfc33e49098bd2 0x19f625a82fb0d76) (w 0x41235dc15d0a59 0x1b0a485c2e710f2 0x1e62486c7110e26 0x14c3ef490f823a))) (q (q (w 0x17bc38749118f82 0x245636486c69227 0x1bd434b49178ce6 0x1a6636486989233) (w 0x184a32ac5e70ca9 0x1c4c33646139226 0x2476173891b8e22 0x1ac248fc4cd0f2d)) (q (w 0x248e36089218e3a 0x1854492c7130cbd 0x37406f87f8924f 0x24ae490870e9253) (w 0x4c42fd86f30c49 0xf04182492d8102 0x24c618f83a4925f 0x1732497c4b9125d)))) (q (q (q (w 0x11ac44b49338e42 0x24d62f4863e912f 0x20b2338c9090ce1 0x1f32484c4c909a6) (w 0x16da49bc81d00a6 0x14c3e449398a12 0x24de49b84c71032 0x24ee3e484c70f99)) (q (w 0x206249ec3bb0609 0x1e5249fc79309aa 0x24fe49f84d709a6 0x250642584c5107d) (w 0x982328c71d0ca1 0x223c2dc49439102 0x251e328866a928b 0x1c14355494984c2))) (q (q (w 0x1aa24a6c6171297 0x2546380894f8e3a 0x19aa4a9c6550c2d 0x255e17389559156) (w 0x173431f86f50e45 0x190a4acc1dd0c7f 0x9f43f046438bda 0x25760ae827292b7)) (q (w 0x257e3f284530fc1 0x1c424b0c94f0d81 0x17ac30d49638e26 0x17bc32e82a28bd7) (w 0x9f43f2461b8cd6 0x8642ee864a8cbb 0x20c409f45dd8c4a 0x259633c82fa8c4b)))))) (q (q (q (q (q (w 0x178e09885e30c51 0x18a617d823b116d 0x22de15b80770565 0x1a541cc4967833a) (w 0x1354263879892d3 0x25b628a859692d7 0x22c4272496f8a1e 0x25ce48b82e692e3)) (q (w 0x1fda4bac0e70219 0x11124bbc7fb098e 0x17bc4b4497987ee 0x14c08649698d82) (w 0x25f6492865292f7 0x15824bfc20b0569 0x1c7434a498189fa 0x1aca4c1c6c10d2b))) (q (q (w 0x13f42cd49858e26 0x262648c8618930f 0x262e0ac853f0a61 0x1e524c6c0550751) (w 0x1344415491f923e 0x7b248fc91f09aa 0xb644ab498f82ba 0x222644481049323)) (q (w 0x25ac41684cb0f29 0x2134265879e92d7 0x265627a87a09327 0x13d442749978f4a) (w 0x265c26588531333 0x1e74265884a932f 0x1dec064883a9337 0x143c28a8594933b)))) (q (q (q (w 0x26861f68444933f 0x1b2439249a388d6 0x2696113826c8e4b 0x114c3e449a78142) (w 0x1dec253883a9353 0x6fc0e585629357 0xbfc18183d6935b 0x1b9638e86e4935f)) (q (w 0xa4614981350521 0xba2149c1f505d1 0x1bea338c1f50ce2 0x1c7437b46fb8e0a) (w 0x26ce11382b49363 0xb924dac0f705bd 0x26e62e489b79236 0x26f625889bb85b2))) (q (q (w 0xc124dfc14b0ce1 0x1c4c32949c187d2 0x244c37b49c38df2 0x84c167858b0b92) (w 0x271645a87009227 0x1c0c2e485e70e29 0x15ce28985728bcf 0x1c56122824b0569)) (q (w 0xb924e3c2b50fed 0x6fc0d3461b8c36 0x272e15a89c98576 0x273640e84cf1075) (w 0x187c4e7c70b0ba5 0x64c4e8c1310006 0x14d42db49d3831a 0x275e2d085b893ab))))) (q (q (q (q (w 0xad24ecc4650b71 0x1c4c37c49db857a 0x16e4216825e93bb 0x17bc2f287010ca6) (w 0x16e2216c6f70df2 0x10bc213825f1102 0x77a213c42d0b1a 0x18ec173442d8322)) (q (w 0x7d4162842f83b6 0x17542e980028bcb 0x175619e83248ba7 0x98a31dc59f0b19) (w 0x214c10982a112fa 0x98444085ba8def 0xeac2ea83a68df3 0x25f60de81a88bab))) (q (q (w 0xa924efc4150985 0x278e17289e1920a 0x26f24f2c27d0f81 0x167c264877504fa) (w 0x214c264882893cf 0x1f9426487de93d3 0x27b6073849293d7 0x273426284c91035)) (q (w 0x27be1e18304939b 0x199a4f8c213054d 0x167c2e445ed8bda 0x12c416785c88ccf) (w 0x27d613d875893e7 0x27624fbc3610abd 0x52c29249d98502 0x1406287850093f3)))) (q (q (q (w 0xa8c4fdc8b50e1d 0x17a62f4865693fb 0x1dec16789fd0b91 0x1fec10980d71356) (w 0x195e06188ef01c6 0x2062213c59f084d 0xd844fec81d098e 0xba24ffc90911ce)) (q (w 0x9f43384a0184fa 0x132426587929407 0x207426b8798940b 0x23bc1b08a05940a) (w 0x2826161861a940f 0x1de2505c1a303d1 0x84c5044a0d821e 0x1d2c265875c9413))) (q (q (w 0x1f94265878c941f 0x284e07284969423 0x125a4fec90913f9 0x97a50ac0e907ee) (w 0x110a50bc2e5128e 0x187a221c8970146 0x286609886a10e16 0x286e3e684cb0f15)) (q (w 0x1e8250ec0e90925 0x1baa50fc84f0996 0x155433186eb8dea 0x214c3fd819113e2) (w 0x6fc0e281e89443 0x28960bc81e89447 0x149412e85e90db1 0x1b6610982a28bd3))))))) (q (q (q (q (q (q (w 0x7aa373c7130dcd 0x45439d42018402 0x289e14581f50eb2 0xaea514c5ed0541) (w 0x13143fd4a2b81ce 0x3940718a2d8ff2 0x21342628840945f 0x213c26288429463)) (q (w 0x1a8638586a09467 0x1c2c3464a358cf2 0x24be25b892e8d1b 0x1d1251bc361092d) (w 0x28ee3eb8a3983ea 0x98251ec4590b75 0x11a41824a3f8282 0x290622484450632))) (q (q (w 0x11b4521c319088d 0x291e1278294948b 0x1b5a524c3f5092d 0x13bc2224a4b8e0a) (w 0x23064608160949b 0x1252527c31f0755 0x12e41824a518972 0x295625c848e94a7)) (q (w 0xe9a52bc4190609 0xdfc2494a5980a6 0x2976072810c94b7 0x297e234846d0609) (w 0xc14530c4190925 0x1124222833f14c7 0x299e105827294cb 0x294a534c1330529)))) (q (q (q (w 0x11642dc4a6b896e 0x29be1ce844094db 0x24f2538c15f0a59 0x14c1d543c18782) (w 0x29ce1e383a4927b 0x9ca53ac17b02c1 0x1c3c2e54a779182 0x273c33c45ef8bde)) (q (w 0x27424e7c2fb0006 0x94c2d64a79841a 0x29f6279859694f7 0xaea53fc22904e5) (w 0x134c3e44a818452 0x134c4134a838f8e 0x13343e54a85906e 0x13344224a878f92))) (q (q (w 0x143c27f4a89906e 0x1f1c26487cc89ff 0x25ce4b984e29517 0x92c0d0817b027d) (w 0xad415d826d04e6 0xfd42224a8d8452 0x2a4620f8594951f 0xe92549c3ef0926)) (q (w 0xdc3994a9586c2 0x17762ee8130952f 0x1664222841b0b59 0xdec0dd88b89533) (w 0x172c14282890822 0xb9407680ef0b92 0x2a6e335860b0e1e 0x166a52dca5b092d))))) (q (q (q (q (w 0x14a42804a9d8452 0x2a8610e826c953f 0x22ea551c7130c29 0x22c42714aa58b3e) (w 0x2aa64c2871e954f 0x127c555c5cd0902 0xd4c4e74aad898a 0x32454d434d869a)) (q (w 0xcf4298435385b2 0x13f42ca4a9b868e 0x2ac61b2848e955f 0x2ace12f89530209) (w 0xb9255ac2d905c9 0x39c15a4ab7928a 0x12042f786b09573 0x6141a180188bdf))) (q (q (w 0x10dc4b084e6830b 0x1ace55186b28d63 0xc121edc3db139d 0x1212239c47508e6) (w 0xaca23ac3510192 0x139a4b0c24904a6 0xe41d981031146 0x2aee06381009547)) (q (w 0x121255ec31f0891 0x28940f64abf893e 0x15840de8580944b 0x248c2714ac18ae2) (w 0x19a434949238906 0x2b0e00183570bc2 0x1512562c2290b2d 0x2b1e2d5813f0ae2)))) (q (q (q (w 0x97a453c8a70201 0x14fc296495392a6 0xec42734ac982b6 0x2b3624f8aa69597) (w 0x229a567c499154d 0x1c943564ad181a2 0x2b4e21b87258b9a 0x1c4438986c309c5)) (q (w 0x2b5e24f85c515ab 0x2a9a56cc71f0b99 0x167456b4adb8962 0x1c44389871e95af) (w 0x2b762e2871f8b9a 0xbea56fc59d093e 0x26a456b46838d06 0x2bc2224ae18f9a))) (q (q (w 0x1f5a572c41b15c7 0x2a43a74ae78b9e 0x2b94115859895d3 0x2bae039844495cb) (w 0x131456f4aed8b32 0x2b9c3e64adf8ace 0x172a56fcadf15df 0x1f0c16282e51236)) (q (w 0xa042b3849f045a 0x16643e0846b0e9e 0x1c8c2e64af195be 0x16645788aea95e7) (w 0x2b963e58ae515be 0x2b943e680731481 0xc0c3e88adf0b32 0x19c1eb4adf8f96)))))) (q (q (q (q (q (w 0xf5e16287c280cf 0xc0c26c857700cd 0x19e19283a50756 0x19c3e68a730fad) (w 0x2b32033cadf064a 0x297c3e68adf899e 0xc0c3e884410896 0x1c7436084e495cb)) (q (w 0x1b243564af18e36 0x2b4e04c8ad28d5b 0x2b9457789a915bd 0x1f2c03387c70646) (w 0xa9c2f6872680cf 0x1dc2cc42a78b9a 0x19c24b848f083e 0x16542b38ad680cf))) (q (q (w 0x2b5e3e58aef0aae 0x129c38e870f0b89 0x3ec2e6876d0e36 0x15d403b81cb039a) (w 0x1f342b387d10b9e 0x1f2c5438ad71352 0x108c2ce859b0606 0x2b5e2ab8595083e)) (q (w 0x2bac56b80770925 0x16542cd841b083e 0x2ad2033c0670aae 0x1db456bc6cb0cea) (w 0x2b7e08784e313ca 0x1c9c32dc6770cb5 0x172a572c5cd04be 0x1c5e36386c90e2e)))) (q (q (q (w 0x1f02577c2cf0545 0x14b40a0815b04c6 0x1f5c2b8813f0a7e 0x171438887130ca6) (w 0x22c2b387d1093e 0x14b4134815e8e23 0x15d2134c4fd158e 0x1f3413481330b9e)) (q (w 0x1f4418184450e22 0x82c20d85ab0b3a 0x19c27e85950b36 0x2b1c461852c84d3) (w 0x98a388c4fd0266 0x173c57048c38cb6 0x9a454387110aea 0x1f4418185670f96))) (q (q (w 0x19c27e85950b36 0x1c4603b8a9284d3 0x19c27e859b04d2 0x9a6191844080cf) (w 0x1f5a543c3250749 0x1f4403383050ade 0x2b1e0b0826a80cf 0x586135813502c1)) (q (w 0x19e2570c0990201 0x19e617d86cd0e16 0x138a57ac07504d9 0xc842954af78d82) (w 0x14ac463853295f3 0x197c3898ad8918f 0xad257dc2a50cbf 0xfcc1824afd84a6))))) (q (q (q (q (w 0x19c3e887d70ade 0x2bfe2628acc80cf 0x11f252ac35f14a9 0x2c0622084490152) (w 0x1732340c68105f5 0x9242d64b0389a2 0xb92582c5950b36 0x28c3a74b078516)) (q (w 0x112c23284451613 0x1db40438a989617 0x324045822d00fa 0x40c08287c30186) (w 0x2c3626287d111d6 0x1f440718a8d15bd 0x6f42a18580951b 0x11f454681a50266))) (q (q (w 0x2c343c580ad088a 0x138c36586770c3a 0x2a1c1d3802d1616 0x19c1ae83bd0ac6) (w 0x13143eb87d1060a 0x2a9a30ec7cd093e 0x2a363e682690896 0x2a344d484c5154d)) (q (w 0x1f34262849f0c3a 0x139230ec7d70b9e 0xecc01c83971306 0x69409c8a98951b) (w 0x296c074807700e2 0xc141af80670ac6 0x2a6630e87cb0fa2 0xf9c51aca3505f5)))) (q (q (q (w 0x10cc29b840515bf 0x1844354851f01da 0x1b2433b871d0db6 0xc3436386cb0d82) (w 0x2a0c4d487c709c6 0xb6454c87c9150e 0xe0c25c876d0f9a 0x123c0618499097e)) (q (w 0x160c3e787c514b6 0xd7c2af84f306d2 0x1f44182861d0f96 0x139a202c7d300ce) (w 0x97c3e0461d92d2 0x1ade36486b68d53 0x1b1e15782a70f85 0x158c24b818b0186))) (q (q (w 0x26412f46db8416 0x197e32f82a292d3 0x2a2c541846904d1 0x2a2e56b84e29507) (w 0x2b9c3e689a91599 0x2b5e55387cc9533 0x138a586c3630abd 0x2792587c49f0d8a)) (q (w 0x1c1438185b90456 0x112c5664b11961e 0x2a6457387cd15da 0x27941458ae8959b) (w 0x1c0c3828b0e95d3 0x11145858ae90b72 0x1f34566859d0836 0x1c0e54c840515ce)))))))) (q (q (q (q (q (q (q (w 0x223e2dd888f05c9 0xe5429b83af15bd 0x1b5c34b84330a3e 0x1c8c38286f50d56) (w 0x1a5e2e6830d0e42 0x1f3c3e286db0696 0x1aae3e583fd0b06 0x1f1c36bc3610db5)) (q (w 0x2b9c3e689a90d56 0x19c2ca859909e6 0x1c0c3e587d3080a 0x1f1434b46ab8f92) (w 0x10141fe85830f9e 0xff638187d30696 0x1584105818b0d8d 0x26a41fe84f30b36))) (q (q (w 0x30c3e38ae70f9a 0x107c2478493115e 0x1f2c20280670d56 0x9a21fec7c90e06) (w 0x11a425b8697915e 0x3841eb82e488d3 0x12c438e876d0cd6 0xa2c2e68aa70e36)) (q (w 0x106444b84930e9e 0xc0c3e882690896 0x1f3403385990dae 0x1c0c3e583fd08d2) (w 0x107c34b4469880a 0x1f2c1fe84690836 0x284a1fec4050e06 0x286c26287cb06c2)))) (q (q (q (w 0xff45418ae70f9a 0x2bc458143fd880a 0x2aa42414405893e 0x151453844698b9a) (w 0x8b40d2822b0266 0x6fc0d246978b36 0x173c34b46ab8552 0xff44c084fd0fa2)) (q (w 0x1c442cd469780ce 0x2c42363c30306c6 0x16542ce859b1352 0xc7c22046d7898a) (w 0xd843e586d70db7 0x157c2ca841b0d8e 0x1f341fe806709fa 0x13f43e88b050d2e))) (q (q (w 0x9b43e043fd87fa 0x1b1e1458ab68d2f 0xe6236bc0390205 0x5f400c46f5860e) (w 0x5f628888f88033 0x16b2381c51511f9 0x14442a245ad8a2a 0x15d628985748a8b)) (q (w 0x29ea2a1c5110a85 0x4ac0cc4711883e 0x14ee284853a8333 0xd6218bc2eb062d) (w 0xbb41ab435985da 0x66e095819a86af 0x85a10cc12d0431 0x4b410a4217825a))))) (q (q (q (q (w 0x5460948150842b 0xf9a2b6c50b0ad9 0xbbc1f143e785de 0xf9617783e487c7) (w 0x5520cbc12b032d 0x4a40a941558252 0xc56175831482a7 0x13da27cc12f09f1)) (q (w 0x4bc27d44f7825e 0x1c6e265890289f7 0x268a38ec93712d5 0x134444247218146) (w 0x22162628abe8e47 0x2b0a479c12d11e5 0x4ac4e948f985da 0x1ac626386b091fb))) (q (q (w 0x2a8a1a6c2ed0699 0xbbc1ed490389ae 0x248e262892287b7 0xa202c4cb0809) (w 0x178400145df8bbe 0x175e2eb80028bc3 0xa2ecc5d90005 0x187c09840038bb6)) (q (w 0x187e31081308bb7 0x4c2310c6230261 0x19ec17d41318c4e 0xbee33f82fa8c47) (w 0x173219dc68b0675 0x1c4c30645cd8e4e 0xcee382833a8c1b 0x183a301c6c90c05)))) (q (q (q (w 0x19dc302460f8d92 0x184633b86108c0b 0x1a12313c70b0d99 0x1c2c31546778e16) (w 0x18ce38586328c57 0x187a2ebc70d0bad 0x1c34311461f8e1a 0x176637f85d88c47)) (q (w 0x18ba310c6ff0c41 0x1bcc34f462f8de6 0xe37980028cf7 0x17c217dc6f305f5) (w 0x1afc2ff45f18d7e 0x182635f86088bff 0x1a9233fc6bf0d21 0x1afc35e46858d7e))) (q (q (w 0x177e35f85de8d17 0x18e2340c6bf0d01 0x19a432746398cd2 0x178633485e08c9f) (w 0x13da27cc2f109f1 0xbc427d44f785e2 0x13e628384f889f7 0x13ea27bc50709ed)) (q (w 0x143c28144fb8a0e 0x5f60bf817c8a07 0x1c72334c5150e21 0x135457046919212) (w 0x1a9626a8ad28d3f 0x1af622b844f0d01 0x121c21c80ff0735 0x2bcc4c2894b1232)))))) (q (q (q (q (q (w 0x2bba35fcad91266 0xb0c17246c98196 0x1bce1a88aaa8d9b 0x22e237fc07b0b2d) (w 0x29da382c5370a72 0x1e44e5470b80ea 0x1c4635981028e1b 0x10d2389c5df0c99)) (q (w 0x2a4238ec5b912a2 0x105c2cd4727882a 0x262408149098b2e 0x40c3c549378736) (w 0x26261b383a492a3 0x268e08280970bc1 0x12124e9c2d70bc5 0x129c06585cb1256))) (q (q (w 0x129c23a4a7b859e 0x2a0e4aa82e888eb 0xd2c1a889310f8d 0x2a662f086a69523) (w 0x29f2551c3d90b31 0x27ec1524a7d8416 0x8ac055826c93f7 0x2aae10588c49553)) (q (w 0x2afe2ce82bd156d 0x1db416280e10f85 0x1e2a561cab505ca 0xf642494acd81b6) (w 0x112256fc0c315a7 0xd342424ae187f2 0x258c36a434d899e 0x2bb649584828dab)))) (q (q (q (w 0x1e2a38ec0930e39 0x25541724aef914e 0x32c57685c895e3 0x24742e44aed859e) (w 0x24762cf84a705b2 0x1594581c1c30ae9 0x2c460458446961f 0x1c72589c0930869)) (q (w 0x179c2dc471d8502 0x15b434086f08bcf 0x14ea58bc1b9162b 0x125258cc61f0dbe) (w 0x1c42224b1b86c2 0x2bba58fc493163b 0x2794136808b014a 0x22ac3358ac304ea))) (q (q (w 0x5c0604ac38186 0x2bbe1b788f8802f 0x2ada576c4a715d9 0x1a2418a4b21858a) (w 0x30c24a46898bc2 0x2c961ec84449647 0x120a593c2c512ad 0x1c2a594c0c9094e)) (q (w 0x30c4bf470b80f6 0x2cb63e8813e9657 0xc5a597ca3507c9 0x5042964317801a) (w 0x2cce0bb853a9663 0x111259ac8bb0b6a 0xf642404b37814e 0xe5434383169673))))) (q (q (q (q (w 0x118426e8623072e 0x2cee2cf8adc862f 0x111c59ec0750881 0x40c004834c967f) (w 0x1db43c580c9114e 0xecc398811b022a 0xd363d387cf09ca 0x14aa377c6ef0ad9)) (q (w 0x1d3a398c31d0a7a 0x118422d8465069a 0x229448a86b70bd6 0x1cc21a6c49f154e) (w 0xb5c0984b4189fa 0x2d1627e8b049687 0x111a5a3c4fd0abd 0x9640a84b498152))) (q (q (w 0x148c2dd816d000a 0xec429b833b0732 0x1f143e7862f05f6 0x2d0a0a8c88d1496) (w 0x5dc29b82390d02 0x167c55285b50b8e 0x12b40a886a307ce 0x1e9c3e287cf0ace)) (q (w 0x1a6456c8963111a 0x10cc21b8401114a 0x5b618689331296 0xcee1b9836d0729) (w 0xe5400f80090bc1 0x2d0c173462f8732 0xeb42c081ef050a 0x14dc34086830c5e)))) (q (q (q (w 0x2a942da81770a6a 0x54435183e70b3e 0x10dc200816d0676 0x252c44686990866) (w 0x173449988a50cea 0x1e9c3e287cf061a 0x5464d487c9069a 0x1a9a0b6c3e70865)) (q (w 0x10cc21b83e70c5e 0x19c29e88948c5f 0x19c2a687d480cf 0x13e40b68307071a) (w 0x1a044b286cf0d42 0x1f4c3e287cf0762 0x19e27387d90ace 0x139c09883b10d01))) (q (q (w 0x171c144828505ae 0x12a4033859f154a 0x1f143e78567095a 0x26a43e4834d0f4e) (w 0x1b9c499894b02a2 0x229448a8ad912c6 0xec4184862e80cf 0x124c4548acc8c5f)) (q (w 0x2cd2566c3d90862 0x2cb259ac933111a 0x9b429f81ab043e 0x9d44f285810262) (w 0xb9c17281ef02e2 0x22c59a85a90b82 0xeb41c88acd086a 0x19d424c87a70f9e))))))) (q (q (q (q (q (q (w 0x1f4c499894b0b9a 0x5b427384b10eda 0x1a044b286df0d42 0x1f6448a87cf0c46) (w 0x229434c862f0f96 0x1f143d389331296 0x18bc1b984e68c5f 0x2cd2317c8a5122a)) (q (w 0x2b2c4f2c6230dbe 0x1f3c31784ad0b3e 0x26a43e4834d0f8a 0x19c452891502a2) (w 0x2ccc2dc40678952 0x95c10a41518b6a 0x188c36f81508c5f 0x82c12b8696959b))) (q (q (w 0x1a5e13a808b0b1a 0x1622033c0670fad 0x225c58e4b2d87c6 0x1f44247849306be) (w 0x15bc1af855e9667 0x2d0e1fb848e966b 0xb5c2e381b705cd 0x1e9c3e782850262)) (q (w 0xe5400f83589697 0x1a045a54b4d8732 0x167c2da85390a6e 0x19d43e287cf154a) (w 0x258c499888d0b9a 0x2d2e25484ad15b2 0xfd45a7c0df0925 0x2d46258876d0932)))) (q (q (q (w 0x1f3c1d88b4b13c9 0x167c25484ad0f8a 0x1f2c5a887d909ce 0x229448a8067069a) (w 0xc5c1a58b4293cb 0x116c21287c50f9e 0xfdc59943178932 0x1d3c18b84f50faa)) (q (w 0x12b43e5849908ca 0x229437d8699165a 0x167c4b286a11266 0x10943e287cf095a) (w 0x19c4f2845b08c2 0xdb42a64317869a 0xfd458f4b3386f2 0x2d0c18b87d89687))) (q (q (w 0x126403389e50896 0x10d2033c34d0f96 0x19c55343178d2e 0x279656a85c88d2f) (w 0x2d2e172891709c5 0x82c56182b507ad 0x1d3c58583d90b1a 0x24cc37d859f08ca)) (q (w 0x2b644b185c9057a 0xf5e3ec859f0f96 0x2c2a561ca351659 0x26a403383d707ea) (w 0x19e34b834d0f96 0x14b200ac0150311 0x25ca1a6c5330682 0x94c2d643d78586))))) (q (q (q (q (w 0x2c2e25884e28d2f 0xba2448c89105c9 0x21403e4b518cd6 0x2d5603c849496a7) (w 0x17225abc07704d9 0x173c3e64b598e3e 0xc34219406780ce 0x2d762d985c896b7)) (q (w 0x1c321a9c4a706a5 0xaf42e44b5f80f6 0x19e03387d696c3 0x1252592c08b1649) (w 0x2ac6558807906ca 0x1a0a5b1c22904d5 0x12f41824b65895a 0xe1c5814b67897e))) (q (q (w 0x662581c55f0aca 0x15320ccc6210c6a 0xf641a585890b7a 0x1db406d8493092a) (w 0xb437a46358962 0x232a37ac10d088e 0x15bc2af4b698826 0x10641c1887296d7)) (q (w 0x2db65aa848e90e7 0xb9a5b7c2c505c9 0xac0354b71858a 0x24cc37d858896e7) (w 0x2dde113827296eb 0x2b5a5adc3e116b5 0x1c945ad4ad78896 0x8a40d082b28e4b)))) (q (q (q (w 0x2de61fd859a96b7 0x2dee1c38381091d 0x2c8a5bec3830609 0x8a415a4b238932) (w 0x2e0607382b696ff 0x13ea5c1c2d305c9 0x1bfc2ca4b858cf2 0x2b1e1148ac68dff)) (q (w 0x2e1e27d86270bb5 0x14aa5c4cb0316d9 0x104c4574b8b863e 0x2e3e1ad8b6c971b) (w 0x125c06180e512a1 0xc1c016843307b2 0x6924a8c3a5074e 0x2b43c54b918386))) (q (q (w 0x2e560b488b89727 0x19160fd861f0c89 0xd5a5cbc3ad12e1 0x2c4a1abc9650d1a) (w 0x8c1ab468d88aa 0x40c06289a286af 0x2e261b08b889627 0x2e4a5cccb670929)) (q (w 0xf64224808b020a 0x1b0446989210902 0xd2c01684e30d96 0x1f1c18f89310752) (w 0xc525c9c44b00ce 0x2e6e21a84330022 0x1b6c18f8075088d 0x2e7e4d48aa6973b)))))) (q (q (q (q (q (w 0x2e325d0c319167d 0xc6c1d24b8d8832 0x1f1c5c98b9c9747 0x2c242234b9380ce) (w 0x2e4a584c44b08ca 0xd745b54b93972e 0x2e96390830496d7 0x11945d0874f16d6)) (q (w 0x2e4c2808aa70896 0x1f1c3e887cb0fae 0x1b6a5c9c7cd00ce 0xf0c18283e9171a) (w 0x1f4449887d7077a 0x19c3e38b9306c2 0x70c50a81a49743 0x14041b0855f0aca))) (q (q (w 0x19c3e38b931742 0xd845aa88ae9727 0x1f345c98b9e96ab 0xfa40578abc9727) (w 0xd241ad830502be 0x5fc3e88b9d1262 0x2c044908b389743 0xd9c0af8af70606)) (q (w 0x2e744988a910692 0x2e2c0bf8b090faa 0x1f2c3e6831f0a66 0x15ec1a388c69523) (w 0x2c045d08a909603 0x1f4418f8b8b0a66 0x2c0644d84e29523 0x19c3e38a91173d)))) (q (q (q (w 0x2a465c985030f9a 0x167c2c483d910f9 0x2a9c22584650e9e 0x2bda59cc9330df6) (w 0x13d44558b391352 0x2e4c3ea8a910fa6 0x1482548c7d90f9a 0x41257bc539028e)) (q (w 0x8cc4794b398132 0x2e9e1a583a69727 0x295a1fec31907f9 0x14d42984ba986fe) (w 0x2b8e1fc8ae29757 0x125a1fec3fd0881 0x2d825d6c3fb01d2 0xd741d24b618b3a))) (q (q (w 0x27be1de89ee975f 0x11121fec3f907f9 0xd9c4984bb187f2 0xbf418184769767) (w 0x2ed604c872288ef 0x26225dbc5670b01 0x82c3544bb98632 0x166c04580a915d2)) (q (w 0x11943a783f9088a 0x24cc32a84ff09c6 0x2e741fe88ab0d82 0x17221fec0670f8e) (w 0x2d9c24946a9858a 0x2eee11682ba95d3 0x1f3456b83fd173d 0x192c10a43fd9522))))) (q (q (q (q (w 0x2b5e0c585549523 0x2d8615a8b610b31 0x22725cfc45309cd 0x2c2244ec5b5075a) (w 0x12645aa4b09863e 0xff424f87cb177b 0x2efe03387c70f9a 0x14d45d0859f1139)) (q (w 0x227618f8b8b0a66 0x16d459683311469 0x1c044ee84e70b3e 0x13d44558ad90d82) (w 0x1f143e7889d0fa6 0x127c3e584ad0952 0x1f243ea87cd07fa 0x2b0a44ec0670f8e))) (q (q (w 0x2b644ee859f08c2 0x227458487d309ea 0x12a43e287cf0f92 0x1f341fe849f095a) (w 0x22763ea80670f8e 0x28d62da83311599 0x2b0e360870109ce 0xc5c566c3d9169d)) (q (w 0xfc424943178b72 0xc1408180c31613 0x14ac1d4853d005a 0x2b3421947d18fa2) (w 0x25441ad87d1060e 0x1c1c48a84e7075a 0x12c43b68499062e 0x19c3e3849f0f96)))) (q (q (q (w 0x2b0c4d8894f10ee 0x12a425685170b3e 0x1f3c3e287cd07fa 0x1f5c5df8503113a) (w 0xcc44b243178fb2 0x10c400e851f0ba6 0x30c4538103012e 0x16f42c483d90926)) (q (w 0x25441a585550a9a 0x277452584e7075a 0x1b042f586ad0dce 0x22ac4528ad91266) (w 0x1f3c18b87d309ea 0x12a424c87a70f8a 0xff424f87cb095a 0x1f5403387c70f9a))) (q (q (w 0x1f645df8503113a 0x140c44e84251352 0xc5e3ec87cd177e 0x124a218c213142d) (w 0x1e2c06d87a787ee 0x1264258876d062e 0x1f341fe849f0f96 0xa2c59087c28fa3)) (q (w 0x82c087874f0e1a 0x167c56189b10b1a 0xf643e287cf0a2e 0x36c24a83610926) (w 0x19c3e387cb0932 0x1db43ec83170f16 0x127c25484ad0962 0x18d2386c7cd07fa))))))))) (q (q (q (q (q (q (q (q (w 0x13d456c86e713ba 0x36c24a83610faa 0x1f2c24c84b10eda 0x1f1c3e683fd093e) (w 0x26a4386406780ce 0x1e2c3e880670fa6 0x19e3e687d9062e 0x19c18bc3fb169d)) (q (w 0x127c3e584b10eda 0x19e1fe84990f9a 0x2af21fec0750db5 0x231a31ac07900e2) (w 0xc12386c52b0692 0xf8421a4385870a 0x1e2e1f084328edb 0xad23e1c59f156d))) (q (q (w 0x2b9c03347c5845a 0x854327868280cf 0x1f3e45685ba8f8f 0x11d23e8c08f1565) (w 0x196c13044758e22 0x179e2cf85e68e23 0x15d23e9c4fd118d 0x1f6a3eac5ad0272)) (q (w 0x24b244ec2bd056e 0x6d405a840b0476 0xb9c07780ed02e2 0x1b2c33a861105ca) (w 0x8dc4dc40b58586 0x192c1f082170466 0xffc59b82fb0fc2 0x1214241836b07b2)))) (q (q (q (w 0x1f7445a89210546 0x8ee197844b0fce 0x6d41bb840b0c51 0x102e07780ed02e2) (w 0x19ac30582e505ce 0x1ea43ee80cb0476 0x227211dc32f0fce 0x76a305c2e716e2)) (q (w 0x173c3f746298316 0x190c314860a913b 0x22743f2460b8cea 0x182e30585cc8c53) (w 0x1f9426381f5005a 0xb0c4ab48ad913a 0x38c3b787db125b 0x1f9426388ad01ae))) (q (q (w 0x2a2a456c1f5113a 0x1dbc14589518962 0x26a608a81110ea2 0x10942e787e512be) (w 0x1fbc02787df09a6 0x25ca456c8ad0e66 0x22ca545c2d90962 0x2ace26986290766)) (q (w 0x257c22c81170ea1 0x1ccc4888ab3084a 0x22b645687c1009a 0xaf416282b50fb5) (w 0x1f8c072860a9567 0x2b0e0fa802d15fe 0xfdc22483a3092d 0x1f8c573c0e5159b))))) (q (q (q (q (w 0x17402c8ac3098a 0x22b43f080ad03a2 0x13c4f589a89587 0x26a626c8ac30e66) (w 0xb439981f50c15 0x1e41fb87e3098a 0x1f84056844b088a 0x1d42305c9a9115a)) (q (w 0x26a4305811508ca 0x29c3a8460b8c52 0x112c183861c9353 0x187626484450892) (w 0x22c2561c1a30575 0x22c630589110992 0x1f8c458849f09c9 0x13241d9861d07ee))) (q (q (w 0x1343998911005a 0x1f8430587c1015a 0x26a2305c629115a 0x187626c895f08ca) (w 0x23ea456c4fd0ac9 0x62c0f448b192aa 0x26a63e08911854a 0x4543a88675160d)) (q (w 0x4443b787db0586 0x11942714b218e66 0x129c0718b210d96 0x1f9407287e3098a) (w 0x1dbc08a87510232 0x1f8a590c7330222 0x26a25d0c4c501ca 0x1b2c0f781f50bda)))) (q (q (q (w 0xf5e16184e307ae 0xf5c11d80b509c9 0x1f8c3ed84a70586 0x394071876f024e) (w 0x182c3f387a901ae 0x1364590805d0186 0x1f8205ac6291742 0x1f8a11dc4c7015a)) (q (w 0x1f9424c849f11d2 0x2d40868075113a 0x1aa43ed43d78c16 0x2d42cc8b610b3a) (w 0x26a605a8ab28d53 0x182c05a823b0219 0x1fc211dc89d0fca 0x258c14585e70d52))) (q (q (w 0xf5c4d484e30d86 0x1d4039861d0ea2 0x182c05a810d013e 0x2d611d889d0fca) (w 0x2d2a11dc465154d 0x17821ebc4650516 0xa145c145e7819a 0xb9411e85c88d53)) (q (w 0x7cc2ed423d85a6 0x27845b846c383e2 0x177a4f0c2c51353 0xa0c1724ab3819e) (w 0x7cc0984b21857e 0xaf41734b4b83e2 0xadc12382ba96c3 0x2e863f4813e9707)))))) (q (q (q (q (q (w 0x248a5dfc59f0b11 0x104c2ca4bc18942 0x68c15b4bc38836 0x2f1e27e8bc2978b) (w 0x4325e4c1ff03d1 0x7b25e5c0e5013e 0x2a7a5e6ca2502c6 0x2cd45814a9f8b06)) (q (w 0x294e20c8a52979f 0x25f60f5897d03d9 0xea25e8c1590a59 0xdf41b34bd380a6) (w 0x15841c0836297ab 0x11ea5ecc56517af 0x58a23cc47905fe 0x13f4587447b82fe))) (q (q (w 0x5640f34b0f968e 0x324268810297b7 0x2f7e18d830497bb 0xc140c583870ac5) (w 0x106c15288af140e 0x166c2cc88b509fe 0x282417288530cd6 0x18d403b80c31336)) (q (w 0x1c42248319088a 0xb0c4b58a0507ee 0x3a43fd80df0ef6 0x2826508865d11de) (w 0x27ee2e4818b13f5 0x2f8627f859d0ac6 0x5040a5897d1435 0x112418383a30bd2)))) (q (q (q (w 0x1234502896b00e2 0x281c50f84f511de 0x283c1408213052e 0x23bc502835b112e) (w 0x1e3a2f4c99b12d6 0x123424585e9143a 0x1e922f4c4cb11de 0x145c27f85e911a2)) (q (w 0x132c477848d140e 0x123431a879e891b 0x12362658a0512d6 0x17a6502863512d5) (w 0x23ba5f1c0710921 0x1c3c4f94be5891e 0x1664152859d116a 0x27ce2b185010316))) (q (q (w 0x167c13682751379 0x2f9e38089d8937b 0x28445f4c0af12d5 0x25ac2208449091a) (w 0x2fb616c876a97d7 0xaf416282b50f1d 0x2fac2cd87a50f86 0x25ac220844b09fe)) (q (w 0xa0403983a50f32 0x283c2248be91422 0x266c4b58441112e 0x2f8c4774bef940a) (w 0x2f8c5f5849297c7 0x1e644778bef10e6 0x25ac22084490a2e 0x21cc5f14bef9336))))) (q (q (q (q (w 0xd6c5f8c3a517c7 0x266c220844917de 0x2fbe4778a0512d6 0x244c3e188c51421) (w 0xb3c3d289970b3e 0x3a403b878f0b36 0x1dac24c851709fe 0x28145f7831916ce)) (q (w 0x125c4cd88ef12d6 0x23bc225843d17ca 0x125a489c96b17de 0x244c5f2c44500e2) (w 0x26ea489c96b11de 0x2fa4508859f0502 0x1c9c3b584450f4a 0x13fc24c8b670832))) (q (q (w 0xc143908a0f0a2e 0x244c4cd831906b6 0x28144b58bef11de 0x1e944de8a1097e7) (w 0x1dac2228909091a 0x124c06f807100ee 0x145c27f879917e6 0x266c18c835b060a)) (q (w 0x25ac5f788ef1226 0xf0c1d2448d940a 0x25ac1fb848c9227 0xfdc4b5448d91de) (w 0x21cc22049bd91de 0x157a5f7c8af152a 0xb3c1828b7b13e6 0x1dc222878f0832)))) (q (q (q (w 0x2d9c3b5807101d2 0x125c0618bef0632 0x123450389bd115e 0x23bc502896b1336) (w 0x1c32246c5170f32 0xd6c28183050e62 0x1e7c18f899b140e 0xfa41fa8a05091a)) (q (w 0x1c424f9c8ef12d6 0x16d450887090502 0x167c507808b17d2 0x112c4f98897157a) (w 0x14cc29a8141167e 0x266c3d285030a56 0x25ac246879f063e 0x2814477835b140e))) (q (q (w 0x19442ce8be68e23 0x50403982610b32 0xc1414083490a62 0x2fa450784191422) (w 0x2fac44b84930116 0x1c441fa8871157a 0x1e64477899b06b6 0x2814246879f063e)) (q (w 0xfdc248471192d6 0x23bc4cd8b3f10e6 0x28144b5831f1262 0x12343cf87110bd2) (w 0x14d40a086f8891b 0x16622f4c52b0a66 0x17a428186f980e6 0x11ac20d8a0f0502))))))) (q (q (q (q (q (q (w 0x2844225808b17de 0x23bc18f86db17d2 0x28144b58abd1336 0x16e40a089428bd3) (w 0xc141a485310502 0x29242cc835b0b3a 0x2fa4508844b0116 0x28c50780730c6a)) (q (w 0x23bc18f86db0bd2 0x28144b58abd1336 0xd6c5f189308e23 0x140c2958349060a) (w 0x1b6c5f785e90e22 0x25ac4cd831f157a 0x11222f4c8ef140a 0x28144b5844117e2))) (q (q (w 0x79c50d47119336 0x9842aa814b0316 0x1c24380865b0dca 0x150c0bf81830b76) (w 0x112c4c985350692 0x84c50e87fa8a87 0x2844140808b04be 0x225c507844917d2)) (q (w 0x23bc502871106b6 0x106424684cb1336 0x16e2439c96b0882 0x19444a1c7010b3e) (w 0xa04439844b13e7 0x283c2248be91422 0x1104388835b112e 0x23bc24684cb10a6)))) (q (q (q (w 0x21ce4cd896b140a 0x78c2b9858110a1 0x1fec15a82bb037e 0x97c0a582131436) (w 0x1c403989f304c2 0x150c43988cd1196 0x17a44c98853132e 0x22c2258bef143e)) (q (w 0x2fa450882810696 0xd6c44b8a0f0892 0x11044778a050e22 0x1234265899b12d6) (w 0x2fbc22484ff1142 0x23bc502896b1336 0xb3c5f041e38bd2 0x1dc3fd859b0b32))) (q (q (w 0x12645b3877b01d2 0x296c5bd848f0186 0x1234265899b06b6 0x28140f183190bd2) (w 0x2922220c8ef12d6 0x23bc5038b8d163a 0x78c18c8441060a 0x150e4cd896b140a)) (q (w 0x1c465e18aeb1211 0x1104182854309fe 0x78c18c85e91336 0x1112220c96b140a) (w 0x150e039807714c2 0x31c5108bcd1435 0x264c4cb8a1f0ff6 0xaec508848d0996))))) (q (q (q (q (w 0xad40f78b6090e7 0x31c4f848a183d6 0x52c50d88a10ff6 0x17b452585250282) (w 0x155437686e90cea 0xd2c1d188730316 0x1c45f484971422 0x106425e84450ef6)) (q (w 0x12342658853060e 0x264c2208997143e 0x28140f185430bd2 0x250a374c96b11de) (w 0x9d40a085250da6 0x112c369c26d04e6 0x1c450484450ddb 0x23bc2a186e90926))) (q (q (w 0x12342658853060e 0x17a44c98441132e 0x1dea2a1c96b03c6 0x126425e85c9059e) (w 0x281c5c68be48dd3 0x28144b588ef0a86 0xd6c5e788ae8a87 0x214c18386d290e7)) (q (w 0x11042808873132e 0x282403b85e91326 0x125c03884450896 0xc642a1830506b6) (w 0x1234265899b03c6 0x78e4b588ef140a 0x78a220c1d30a9d 0xf0c42841e3937a)))) (q (q (q (w 0x6442f2448d860a 0x17a652d8a628a87 0x1b4e2248445067e 0x273405683f701ca) (w 0x78c0e880530d22 0x2b452e46919096 0x22864e689fd10e7 0x7bc0c582c31351)) (q (w 0x2282465c1eb03da 0x285a450c1e30d22 0x91c16f48ef84f6 0x49c10288509287) (w 0x1d424980f712d7 0x1944130814103d6 0xb94105866b056a 0x1d74045827b11de))) (q (q (w 0x1fec073810d013e 0x2d24c9c1e30d22 0x39c08689930156 0x264e0f187fb0d22) (w 0x4324cbc0ad03c5 0x239c4cdc997145e 0x264e0f186911326 0x266e0f186911335)) (q (w 0x4344d4c0730569 0x266c47380e7137b 0x1a440f18993057a 0x252417449938ff6) (w 0x125420a8b7c9293 0x27c619e899b892e 0xea4034857f135d 0x166416786f680d3)))))) (q (q (q (q (q (w 0x124c5b3841f0ef6 0xbfc03481e90316 0x1d4039808b1096 0x50405587e500e2) (w 0xa5c05689ff12fa 0x78c34888a11326 0x58c09981a880d3 0x12322bfc97d179a)) (q (w 0xd6c42583a900d2 0x1ba2034c6911142 0x258c0f188e90b3e 0x214c10982630ca6) (w 0xc6c29483051526 0x25f40a0857f00d2 0x22c42589ff06b6 0x2ac3f28075015a))) (q (q (w 0x22844c9829700e2 0x1d424b869103c6 0x1a440f18a5d00e2 0x1236480885080d3) (w 0x43427f83f911a1 0x1a4403488e703c6 0x111418386ec8ca7 0x13d403b80790892)) (q (w 0x28c42bf865310a6 0x4344c982970c6a 0x1a4473884f03c6 0xea2329c6911142) (w 0x1bb649e86e997aa 0x9b422280bf12d5 0x35c03b8079179a 0x1a447388a10c6a)))) (q (q (q (w 0x1a440f181e9021a 0xea45b484468def 0x49c1e5885091a3 0x18d406b848d0e42) (w 0x43442580790892 0x239c450869103c6 0x1ac093448d80d2 0xd7444b802b0032)) (q (w 0x111418c848d074e 0x1e40f0819f0892 0x194c08686f701ae 0x1a44450806911ce) (w 0x1dea246c1e31096 0x30c24680d71196 0x264c34881e3021a 0x194e2b585c6891b))) (q (q (w 0x1234034899711cd 0x111419f832280d3 0x1a461fb848d8892 0x274237bc3f50b35) (w 0x21cc0f148a1835e 0x1a426384c91032 0x2ba44f3496b939a 0x132441089cd13d2)) (q (w 0xfdc2248445067e 0x78c4b581090216 0x1a426384c91032 0xfdc369496b939a) (w 0x296c0568a649327 0x27344b583f51042 0x1a426384c91032 0x3940f1496b83c6))))) (q (q (q (q (w 0x25ae4b58997939a 0x273441089971325 0x78c4b589eb0162 0x1a426384c91032) (w 0x264e0ae827092d7 0x14c4d7c0ab0219 0x27a60f1896b13cf 0x271e15e82c5138d)) (q (w 0x172441a85850aa9 0x12640c581a30696 0x258c50e82bb092e 0x19ac33687f70dca) (w 0x271c47782e50426 0x27a43f0808b13ea 0x27c3ac807500e6 0x78c4b58053021a))) (q (q (w 0x23be03484c71072 0x12644fa89c71371 0x23bc2cc84930b3a 0x1f840398075013e) (w 0x14c0868069098e 0x21cc4f481e312d6 0x3940f1896b00a6 0x81442248ef83c6)) (q (w 0x7a413680bf024e 0x111431a8077179a 0x131c41580d700f2 0x43403484c511de) (w 0x27a60f1896b00a6 0x49c181813916e5 0x2fc0c2847d052a 0x21120c2c26d02ae)))) (q (q (q (w 0x15fc23d855b0b02 0x232c4f481e1030a 0x1dc07187f90186 0xe7406b87790c6a) (w 0x1e422284490632 0x78c4b58053021a 0x131c26288ef1056 0xf2c422418580d2)) (q (w 0x35c0c28a59024e 0x78c4b58053021a 0x27a64778069098a 0x14042af85771089) (w 0x166420d85ac93d7 0x15fc0b1813513d6 0xc7c52c80e300a6 0x15fe03c8077127a))) (q (q (w 0x15fc13680bf13d1 0x1e43bc84451196 0x1fe406180d700ee 0x20ac029810d01c6) (w 0x23bc26381e3030a 0x6164b58069098a 0x6122bfc27b1291 0x23bc263882b015a)) (q (w 0x1a60f18069098a 0x14ac299817f02bd 0x232e1e5873e830b 0xc12477c1f510a2) (w 0x125c18d838707e2 0xd8454a8563092a 0x212c0c58191109e 0x25262798554927b)))))))) (q (q (q (q (q (q (q (w 0x25ae2b28b910abd 0x278a4f4c31f0a65 0x39c4bb81910586 0xe9a4f1c1e30186) (w 0x6124f5c3ab13e2 0xd842b249f1863e 0x27d62bb856293e7 0x28160a6814513a1)) (q (w 0x167429286d50b91 0x1b562cd859909e6 0x1b54429859f0cad 0x112418384a7059e) (w 0x52c41d81e3020e 0x1dec3f280690f9a 0x41c0348a771462 0x5dc45c465783c6))) (q (q (w 0x10441bb81bb0662 0x9742e485cb0486 0x148c07680ef09d2 0x183c48a86550e1e) (w 0x199433088b5117a 0x211c10982a30cc6 0x30c25882cf0daa 0x52c40687b3107a)) (q (w 0x1f8c03484c50f96 0x112c32b84c50ef2 0x29dc2248445060e 0x35c03b80791462) (w 0x1a40728635145e 0x78a076c1e3020e 0x1632076c0ed021a 0x190c0ec424393ba)))) (q (q (q (w 0x1cfc262873c86ef 0x1f3426287ca89d3 0x1986109825c8caf 0x143c2888b8b10ad) (w 0x1f9426287e28cc7 0x195e03486568ccb 0xc7c52788d11579 0x104c21d88cc8dab)) (q (w 0x214c26288468f9b 0xbc428389d091a3 0x282618f8530940f 0x3b60f180ad01d9) (w 0x283e41084c91095 0x28461a48341088d 0xa2c39f81150eb9 0x265c0864a1783ea))) (q (q (w 0x78c05680ed03c6 0x78c085869081db 0x15d24cbc9cd01da 0xc742f44a1b8396) (w 0xfdc2f4c449088a 0x283c0858109143f 0x78c07689cd132e 0x62c15e842e932f)) (q (w 0x283e1fc8502939b 0x195c016827d137d 0x3b44cb804f09d2 0x42c5734a2183c6) (w 0x28be0f180ed132e 0x111a527c1f50cad 0x28bc5104a5d8896 0x11241d1896a9443))))) (q (q (q (q (w 0x89c115807b0a02 0x28c4510860b14ee 0x78c4cb810b00d2 0x1742530c0ed145e) (w 0x28441828baf0af6 0x2af45ce85310826 0x78c0858a61063e 0x28bc0768941132e)) (q (w 0x2af450785328af7 0x150c5164941863e 0x28843058a77044e 0x15ec51989411462) (w 0x1a4517865709d2 0x265c027810b005a 0x11122a1c1e301da 0x23fc5dc457b88fa))) (q (q (w 0x7d45b8460b85fa 0x13c52784e891ff 0x25064cb81e301da 0x273615d89cd0569) (w 0x13cc2c78213145a 0x4240348255030a 0x234403d83d9063e 0x42c4cb8abd07f2)) (q (w 0x77431e89dd03c6 0x195c2a181411282 0x19c231ec0ed005a 0x18f4332826d04ea) (w 0x5040168abd00f6 0x13a432b810b0a86 0x78c0768997009e 0x13d44b58a328c7b)))) (q (q (q (w 0x89c51881410a4a 0xc1c11588d10a02 0x29dc03d84490746 0x150c034863d02ca) (w 0x3b44cb81e30216 0x190c52781dc82cb 0x195c27481650dba 0x150c0a0804f005a)) (q (w 0x2b340f180ed132e 0x3b4084810b132e 0x1a449d40ed83c6 0x1d4086410b81da) (w 0x27fc4f5416581ca 0x62c21744e993fa 0x3b427488e68a87 0x18f6039826a89d3))) (q (q (w 0x150c15d465784e2 0x199607389c88a87 0x3b441b84c710a1 0x78c039810c8ce3) (w 0x23460a5884c8dbb 0x2d9c093457f8afe 0x239c4fe83c30796 0x24ee425867101da)) (q (w 0x2d9c0fa831b0afd 0x239c4fe81270e7e 0x1d74425810b01da 0x1f0c2cc88528aff) (w 0x1dec26182d9083e 0x24ec1d4857f0222 0x1d7422c80750926 0xd6c0f1810d0116)))))) (q (q (q (q (q (w 0x239c42589eb0dba 0x27f4263865d0fca 0x2f2c0f1457f81da 0x15fa36ec0ed11ce) (w 0x78c08686dd0156 0xd8449e84fe8aff 0x125c2ca89771276 0x214c1fd8bbb062e)) (q (w 0x16e40c5859d0b3e 0x19bc44c888d03b6 0xa2c22c82e90cd6 0xb4473875d024e) (w 0x15fc027873f03ea 0x3b44fe84c703c6 0x197421346dd8216 0x82c11388530fca))) (q (q (w 0x10bc0c582bb1776 0x1b74087877b05b2 0x13c39f81f5005a 0x27f426381e30afe) (w 0x277a213c10b01da 0x158c24a8497070e 0x25dc0c8884f13fe 0xb64217818b084e)) (q (w 0x7d436e810f0ef6 0x15fc016804f0e7e 0x239c263810b03c6 0xe9a213c0ed13fa) (w 0x27f433889ff13ea 0x285c4f0457f81da 0x30c085819113c6 0x36c3bd80e712ee)))) (q (q (q (w 0x1b760f180ed11ce 0xe9c0c588ef13c1 0x1b7442789ff0afe 0x30c08480e712ee) (w 0x42c0f184c7084e 0x109e07689fd11ce 0xf2c4f081f50e75 0x27fc2bf83a70316)) (q (w 0x27f433884270216 0x39c4bb81090186 0x15fe07688e703c6 0x6444f18a2713c1) (w 0x25dc3bb857f106a 0x78c06180e701b6 0x3b421388e70216 0x15fe03a859881b7))) (q (q (w 0x1f0c039859d1072 0xa2c23284b11372 0x44408687590eee 0x176a338c04f022a) (w 0x1f842e98143041a 0xa842a889af0ad6 0x22d4372834b03b2 0xd433589eb1132)) (q (w 0x179447f802d0062 0x644338873b03ea 0x202c3d88831058a 0x199415a4031905e) (w 0x19ac328825f0416 0x22c3f0895b05d2 0x2eea01ac10d135e 0x226428181db0316))))) (q (q (q (q (w 0x504419866b0a66 0x256c50189bf05d2 0x150a2f2c1f50fc2 0xe8c2f28227138e) (w 0x150e0fa8035005a 0x1dda2f2cb5f092d 0x1996088867105b2 0x76c01684e90069)) (q (w 0xa2c174866b1132 0xadc087818b0eb2 0xb1416c87f70eee 0x7d44188069057a) (w 0x20b406d86650e76 0x27f421381e311ce 0x179201ac10b01da 0x27fc5d644e98a86))) (q (q (w 0x1cec085806909d2 0x239c41680db0cca 0x3b421381e313fa 0x27fc1fd849680d3) (w 0x1a44bb8031106a 0x42c47389fd03c6 0x36c0768427105a 0x43c14587588063)) (q (w 0x12c426d8777156e 0xc441c859f0cce 0xd4173866d12c6 0x36c332873b03ea) (w 0x42c0f18427105a 0x762018c0ed13fa 0x50453340358282 0xc42e78a8880d3)))) (q (q (q (w 0x3b62ce8ab681b7 0x1592085c4f50b15 0x1cb20f1c5610702 0x1ce2213c03b0092) (w 0x109e2138793006e 0x77a26dc30d0731 0x12445444e98c7e 0x17960a589588a87)) (q (w 0x10d2332c8d10fc9 0xb643bd46718132 0x20c61af8a508dbb 0x1fd43c980c70ee9) (w 0x1e8c0638784916b 0x15c42b048d1900a 0x219c186839a91cf 0x2ad43b548ef904e))) (q (q (w 0x158450d82b69277 0x28a42e6493d83c6 0x18da4acc2c51283 0x1e8a4bbc1970bbe) (w 0x1e7409f49978b9e 0x165c4848702937f 0x27c071810c938f 0x277e05f8b369393)) (q (w 0x125a4f0cb010b71 0xd3419049e380f6 0x27f627e853293eb 0xaca4ffc4fd0a59) (w 0x1e42cc4a038496 0x6040bd81e69423 0x286e1838532942f 0x125c52d805306c9))))))) (q (q (q (q (q (q (w 0x7b40cf897c9443 0x67451182b6944f 0x280e1228a029453 0x1fea516c3b3104d) (w 0x14dc5c24a2f81c6 0x28ce3ff813e9463 0x1d6a527c4650e91 0x173c4024a5188ca)) (q (w 0x2f02531c7fb14c3 0x12843b84a658196 0x1b4427c4a678ff6 0xfe42464a898bc6) (w 0x125c52d8364959b 0xfdc510887286cb 0x432439c1a301ce 0xfb41824a21815a))) (q (q (w 0x16364d8858c95cf 0x1de2574c0590219 0x20a2580c49f0962 0x167c3a34b378b3e) (w 0x2da618687de967f 0x2f625b9c4f50fd5 0x16745514b7b8346 0x26ae58089aa9547)) (q (w 0x26fa508ca110f89 0x239a5bec20303fe 0x1c0094b85833e 0x17c40984013866e) (w 0x17c03081b10026 0x17e18183d48027 0x18609981a9142d 0x7a20d8c2330c5d)))) (q (q (q (w 0xdac5ca4337805a 0x17c61a8848487ab 0x124a1e8c3d10609 0x127c3cb462f81c2) (w 0xd2419f88949723 0x2ee60ac896a972b 0x120c227845706ad 0x253c49084330902)) (q (w 0x1dac25385c50e1e 0x1e43cb891f01f6 0x1e543cd879107f6 0x16742d6825307b2) (w 0xe24582806f0dfe 0xd745a38567070e 0x151c3ce830306d2 0x14b21abc38b09fa))) (q (q (w 0x8b44df853f1772 0x2d1c2b28b0f0386 0x27142da438989fa 0x29c43b585350d92) (w 0x1aac09981c101f6 0x115e3c7820b034a 0x2df44df853f0b01 0x115e2ad8457170a)) (q (w 0x196c355c14111ed 0x171429f87190a5a 0x15844738567137e 0x1e6424f845308ae) (w 0x115e3c6820b0b9e 0x7340e580fb0ed5 0x7362b3857514f6 0x67c364c54514e1))))) (q (q (q (q (w 0x60c0f549c58266 0x26fc0d281590a5a 0x115c0e68981138a 0x8b411580770f1e) (w 0xe241a583a3073a 0x16ac2118797123e 0xfcc2ca88af0b3a 0xd5c18287271212)) (q (w 0x1e7418f831b0f2a 0x1e8a0e6c30709fa 0x6940ac852d0a7e 0x2c121abc4fd137e) (w 0xc842f483630606 0x4cc0cf8a710682 0x8ac03b807306ae 0x13f43ce807b044a))) (q (q (w 0x2c321abc22d039a 0xfe419082fd07f6 0x13f42ad83570b36 0xfec1b14357839a) (w 0x7343ce82ff160a 0xe7627e835703c6 0x1dc03985e90641 0xc1448481cd07de)) (q (w 0x1e741ab81e3073a 0xd5c0f1836309fa 0xe221abc1cd09fa 0x24241f585950b56) (w 0x9b21c4c4fd0606 0xe24582439d938e 0xd5c27e879d07f2 0x1e621abc1cd0642)))) (q (q (q (w 0x116438e43898b9e 0x1c74136878c8847 0x1bc060874b08b2 0x1c0c1ec807b00ea) (w 0x24fc37f859d160a 0xcfc18e83430f2a 0x13f43ce835705fe 0xc0c1b141cd839a)) (q (w 0x15bc29e83048687 0x151417e8b0e86af 0x26fc37f85ab06ae 0x5fc3ce81c30ab6) (w 0x73444a84fd0a66 0x1c7632485da88af 0x2c1403a826d0309 0x924127879d0b56))) (q (q (w 0x1c9e27e81cd0dfe 0x32c24f890f0ed5 0x16da240c4870902 0x120435a888d04fa) (w 0x1e5448f84230e96 0x238c1fd83f90f2e 0x9b43c6872703a2 0x93c58283d900ea)) (q (w 0x1bfc2ce85ab0492 0x225429a84fd0f3a 0x115c5a3834b039a 0x115c20b85ac88af) (w 0x105e27e807b0b2e 0x166a240c22b0309 0x26fc0cf8481082e 0x13f4299817f08ae)))))) (q (q (w 0x242220bc1cd112a 0x239c1ab89bf044a 0x2254299817f0f3a 0x13f420b8561039a) (w 0x2c1417f87d288af 0x13f40e6879d00f6 0x24243ea41cd88ae 0x78c22b81cd0b2e)) (w 0x73627e84170ac2 0x2a0a20bc361074d 0x22fc579445784f6 0x48189ea))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(9,24846642993039092099235815724867576662424989868046),(10,70124486732194071539032209),(11,534850550051423518200377278608),(12,109962371203209),(24,1835103),(26,1360178899908419626),(47,8265100726655300206736),(48,1053944579802652841),(51,11677712430),(52,100615380688935),(90,12215115830),(109,14631485535),(118,134696080474168),(133,13651113095330943262770),(152,14905419600110310195234),(168,13873572903073956429896),(169,10847144907794660253702),(170,10847144912192706764806),(176,8486331036855292018862),(178,120410684514446),(182,6937420966373282454330931436748870),(190,15637995687),(194,1040455772025569454),(203,10994520702001000833034),(204,2150183021712667094620374800023562),(205,10994736881380184383498),(216,1378133375638200343),(230,1094503917570736158),(241,129207784546474),(256,788222854663643278),(266,1378133375436881971),(267,1378164161762459699),(268,1378164162030895155),(285,53332622934041),(286,208928684867637),(289,1878064824006098994),(308,8486475169637500305608),(328,12416630936),(329,175925618925585),(339,423370803921633306),(381,14794739153262386675778),(394,12027736546106405347334),(395,133605428519069),(411,96768768688143),(413,12322848430735546228806),(417,119861063303371),(422,127008761258150),(425,1020092818874275429120720756765),(427,72846525446946367144231124),(428,12175328519691929477130),(434,1053962723422486682),(443,1950085030084952102),(450,1067478470241165512),(452,132501755133982),(462,1094498966547349654),(479,1026937277300465809),(480,1026944424327389391),(482,133603012305049),(488,8892357580805304320145),(490,136126905305392017666793401822978867781666),(491,436900847075950617),(493,2028466291749516060052333485178886),(497,1522266157846528083),(498,1522279351986061395),(499,1522279352254496851),(510,1040450275608486039),(514,53332421509151),(517,25942769225122153660684405521167855167062856146970),(523,1058466322915647630),(529,4280068011299847987225),(531,927828394320977935),(534,11142315338119445266446),(535,270242369075757070),(536,4243021385370190667798),(544,109411771653782901061181479),(545,8412683686993852940441),(555,51680737886233),(564,423388948615282714),(569,1026944424662892697),(570,264947581521495545444095442958),(571,123159866687693),(572,123159866687640),(573,128108541165735),(576,4243233078744483151910),(582,1035946125889749142),(621,100949106390486919353589774),(628,423364206314962958),(635,194620672491619),(636,194621209362531),(637,194621209395299),(639,15705358563),(640,16242229475),(641,16242262243),(669,1621353597059530792),(673,423381798836494358),(674,131957033337000),(694,1639370194860736556),(697,130307833036972),(698,131957301805228),(701,67707778953249512037220502),(703,134156727500951),(710,1860050425496617010),(726,16443408564),(742,3539038),(745,1751936541212622854),(746,1035945575932575886),(747,1769950939722104838),(748,1787965338231586822),(749,14315123789751604543522),(750,282280554242613596177798856738),(751,1823994135250550790),(752,1842008533760032774),(753,15089887040847405711394),(754,3800452647788931833870),(755,123615100291544634567647238),(756,69823878784448976383066262),(757,3514655),(758,3547451),(759,32644465531862044113453116),(760,104576031423286146071388186),(763,3514641),(767,3318039),(769,3514649),(770,3547417),(772,3318043),(773,8634058129426230091926),(774,3416349),(775,3514653),(776,3547421),(777,3121439),(781,270248416993755162),(782,6715330998190666883126),(783,14499591230488700059682),(784,14647165183078376472610),(785,14499591248083033849922),(786,963869287847886934),(787,3187043),(788,12214599734),(789,3186983),(791,990912328639144093),(793,3186987),(794,127008023109787),(796,3350827),(797,203417369329714),(798,101167352037527),(799,2482270),(801,3547439),(802,247603725700719154157431570448),(804,3186995),(807,3350835),(808,3383607),(809,1711431637256339501),(810,3449143),(811,12349530278),(813,3547447),(814,123157516910649),(815,423371354281492506),(816,11437499272096421175334),(817,125908511481958),(818,8486511180284925698087),(819,208914927550524),(820,16443482301),(824,103366625961301253300871199),(826,3547457),(827,3187015),(828,13097638698481107927106),(829,3285329),(830,2028478672963555933725056765018140),(831,3318091),(832,14942313105852063088706),(833,15052993570294320398402),(834,3318099),(836,252563344724350999822212349958),(837,3318109),(838,103366736668787293322403865),(840,1035948325248549014),(842,3383631),(843,16443408573),(844,3514703),(847,1288077325875011610),(848,3187027),(850,396364600662482975),(852,2621493),(853,170435509936178),(854,3514711),(856,3579064714900986707990),(857,2842911),(859,3514715),(861,1044962122311065775),(862,14942313108601580388418),(863,232760233658150531925342208031),(865,14315123789751940145186),(867,63777580482585),(868,72544072590563283458965672),(870,175925820325917),(873,8412701704141543784598),(874,8523422700980246069390),(875,10551960991959626235921),(876,11585073225236054728730),(877,1040450275608510671),(878,123155772080189),(882,3383659),(883,3416427),(884,8634058125027915120782),(885,3481963),(886,70730204160225930347012238),(887,1783485382936592428),(889,3948026620722459328591),(890,6774859662702258768415708425093199),(891,1094498968963571890),(892,134156727763095),(893,3449203),(895,16376553698),(897,16443408569),(898,2129908054257763068531062230843426),(901,126457998663854),(902,8855477612254001307846),(904,1094498968695120082),(905,1382641371768242182),(906,102816753819802),(907,194071050813500),(909,10551974489564368805902),(910,11326751249810657181730),(911,3121246),(912,14430150809),(913,1288079525166702614),(914,34760417766588171598618703),(920,1085494518957662409),(950,103367400751576146292432918),(965,103367400751576146292432966),(979,120960977658010),(993,63227824668728),(994,133603280773274),(995,2028448957264014187374941544284211),(998,8412692696942356586638),(999,57180913598520),(1000,28411823044005510452027406),(1002,1103513866007642316),(1048,1058469622188712090),(1080,1094495120471548102),(1081,8080642281020750913695),(1082,113813011112078),(1083,3383583),(1084,2629919),(1085,1445707159513022486),(1086,118761685926041),(1087,1035951069798907993),(1088,3088695),(1089,131956428963929),(1090,1558298803491651610),(1091,103366643826839),(1092,3468240113826888073230),(1093,102816283074587),(1094,3449209),(1095,57180510715960),(1096,63778654224440),(1097,8264979067335235330075),(1098,1094503917638443206),(1099,1026940026482163865),(1100,3383599),(1101,3088737),(1102,15100985398),(1103,4280081525947423653944),(1104,2028404386888390116774549011906566),(1105,2892063),(1106,3506270),(1107,51679127093270),(1108,51679127060494),(1109,3383390),(1110,1094503917571096746),(1111,1058466873409683663),(1112,51681006387248),(1113,53332622901328),(1114,7600896314770914394139),(1115,12617998506),(1116,2028448957264014187371642338213922),(1117,63777983365176),(1118,3481959),(1120,8486326530506415726742),(1121,1950088878576943126),(1122,100617260548153),(1123,8855477612254001168582),(1124,1094495670428688586),(1125,8892339564757392293904),(1126,8412692695292820635790),(1127,8966158066798841749654),(1128,1080966175754780699),(1129,3547423),(1130,1058448728514674830),(1131,1094477526137757846),(1132,1094478076094898346),(1133,1080983767806124125),(1134,131951864815675),(1135,63778184683576),(1136,133603280773279),(1138,932341891634348191),(1139,1085496717980573866),(1140,120960977617055),(1141,10551960998558575091726),(1142,1040440377856114857),(1143,827016490278240968495615000590),(1144,11142315338119512449038),(1145,34458075451054643992690728),(1146,968374535870169230),(1147,170427993702438),(1148,32039412254177977467748358),(1149,175925820325936),(1150,264949393987766175309473579014),(1151,175925820252177),(1152,8892366596800853450951),(1153,3579064710499651502097),(1154,2629947),(1155,32439351525418),(1156,133605831123122),(1157,3468258128225397555214),(1158,3121505),(1160,94907170881870340119027738),(1161,1085481323207401670),(1162,3514721),(1163,2892097),(1164,3481935),(1165,3121473),(1166,63228025896989),(1168,3383643),(1169,3579082731499056414746),(1170,3416379),(1171,2580767),(1172,86322065391674),(1173,3121499),(1174,51681006321693),(1175,8412728729038447321295),(1176,1040449725382910154),(1177,3440734),(1178,3481903),(1179,28412671679812289127727118),(1180,206715971477560),(1181,1441238752646594590),(1182,8855495625550381531290),(1184,423371354281492522),(1185,103915862720668),(1186,176479401607224),(1187,2629943),(1188,1630427866859126826),(1189,3449175),(1190,2810143),(1191,3383639),(1192,436900846807482397),(1193,1292563883072307222),(1194,2629726),(1195,6308724784),(1196,51681006338090),(1197,117659958689849),(1198,1040432131183337622),(1199,1008923976489705526),(1200,134702725243050),(1201,3416445),(1202,14315123807345938333762),(1203,103366643802285),(1204,11437373169657520209951),(1205,1058470170803519662),(1206,133606032556210),(1207,16309330098),(1208,53332622934096),(1209,3579091739248066789424),(1210,986391133402873998),(1211,163425616307353245216382468102),(1212,120411020517526),(1213,932341340804694166),(1214,1053944579131490446),(1215,103366643630131),(1216,1094504467595583658),(1217,2892111),(1218,3416411),(1219,1094503917571162290),(1220,8634058125577939419334),(1221,1085494517078286505),(1222,7674777888649368551568),(1223,1040432130981970062),(1224,6308626461),(1225,1040432681274695830),(1226,8633787858466026315806),(1227,15100788766),(1228,8634085096041432768608),(1229,8412701700842472407194),(1230,8265123215508995563547),(1231,16309330130),(1232,118761685950614),(1233,8296213658008971232580548327227402),(1234,102816686727318),(1235,102816686727321),(1236,103366643630231),(1237,123159933321309),(1238,129206173802669),(1239,100615985512590),(1240,3383667),(1241,103366643867802),(1242,121508719919276),(1243,25568968760),(1244,63777848918072),(1245,63777848885277),(1246,846779544954421390),(1247,810742502202261534),(1248,8412701704141611303112),(1249,3039543),(1250,594282251772298576948570202283),(1251,133605830893746),(1252,102815008759950),(1253,1053945129088696474),(1254,6899884008966661201934),(1255,247613398103517356855681695750),(1256,247607957051759260403119505414),(1257,15089887045795744907298),(1258,206723823337528),(1259,1693416687716180024),(1260,1693417238075727897),(1261,102816283836477),(1262,3416435),(1263,968389381022015641),(1264,4280081525947692154936),(1265,120410080698522),(1266,4280081525947692154940),(1267,932345739924988058),(1268,1040455773166624934),(1269,8412701699742960402574),(1270,990912328639144095),(1271,1085492868750647503),(1272,8523413693780991590574),(1273,1058470171944542378),(1274,8523413693231168807078),(1275,1062978719844098255),(1276,13208332681418425950255),(1277,6309308941347003523098),(1278,1094503917571063974),(1279,1094503917638443174),(1280,21475287088),(1281,102816753819818),(1282,2089335797133173826439968243073034),(1283,29922832695026113985986566),(1284,1044962121573064870),(1285,1058448728581857422),(1286,981872140209569820),(1287,128658095923411),(1288,1099011912359174322),(1289,120410617757855),(1290,120410953302203),(1291,101716571013289),(1292,12507342870528068485154),(1293,127008760971335),(1294,120960977617083),(1295,8523422703179806228630),(1296,118208171557006),(1297,103915594293390),(1298,96218677321870),(1299,837765749569536142),(1300,842269349196808334),(1301,986391134678106271),(1302,1080977166776803345),(1303,1008893738108059706),(1304,2312457169842722173525859465003074),(1305,837768498281513018),(1306,7626473243893440432978681079103554),(1307,1058466323049865370),(1308,131951059410991),(1309,131953073455153),(1310,1693410640334880793),(1311,1396207697464320022),(1312,68917073721256414755258518),(1313,972895730905194646),(1314,1013428127551529110),(1315,134702590918808),(1316,1094495120404332698),(1317,3449191),(1318,123709488251030),(1319,702645111263797276),(1320,981868288160776281),(1321,8412728729038447386824),(1322,1058469622188753101),(1323,1026942225639637192),(1324,936862535503962271),(1325,120410617782426),(1326,118210788769881),(1327,1026944424662982860),(1328,15101018170),(1329,12483035194),(1330,3579078226249758760989),(1331,8264979100320718872634),(1332,101716906582168),(1333,1026944424931451080),(1334,1693417237404647449),(1335,7969961829225159319755),(1336,8560329705972183711912),(1337,1085491219147604166),(1338,126456253759655),(1339,1035928531555958934),(1340,16616688732438838669006218255830958086),(1342,134156726853683),(1343,1094477526070509718),(1344,1094477526070542490),(1345,6308692016),(1346,131955758317663),(1347,8486466158589753508040),(1348,282281160255261575416230772770),(1349,436900846807416861),(1350,29319919527915216276021265),(1351,1094495120471548054),(1352,1801471740409708595),(1353,1094498968963555482),(1354,1058466322915647686),(1355,6715263390866586460175),(1356,1526756559844098054),(1357,127007620407462),(1358,1094498968359362743),(1359,124807925784691),(1360,101167352160406),(1361,133602609111123),(1362,63228227551288),(1363,53332622934104),(1364,133603012305055),(1365,100615380738099),(1366,53332421525578),(1367,1099011915513651410),(1368,1053963273782280396),(1369,122407096840658888262115334),(1370,21475295261),(1371,63777580482616),(1372,986391685037965471),(1373,10551960980964509982742),(1374,1040449725517127830),(1375,134702858698808),(1376,8892389116998953074861),(1377,1058448728716075162),(1378,1099011914909311159),(1379,73450729886136926427529384),(1380,1085494518957400233),(1381,12986944728738332008521),(1382,1094501167718318230),(1383,121502545199192),(1384,423388396711567382),(1385,120960977158227),(1386,1715924790651093080),(1387,1630397080533745738),(1388,3407966),(1389,53332622901277),(1390,63778922938460),(1391,120960976576539),(1392,133605092802710),(1393,133605160050871),(1394,423369154989801494),(1395,1026938926702100680),(1396,7600842272125008134288),(1397,118761685926067),(1398,4280068013498871275549),(1399,32947139645564276338409478),(1400,6308724792),(1401,3473502),(1402,116010826260658),(1403,1612345298024587305),(1404,8560329705974331457736),(1405,423371354281426970),(1406,1103484725191131290),(1407,6510305368),(1408,119857237205085),(1409,1080993118353596618),(1410,1094500068944937170),(1411,21475328025),(1412,120960977641626),(1413,1585320401457315869),(1414,8707921672962785788108),(1415,8966198612941531087050),(1416,118761685827607),(1417,8296213658008971232580548327350286),(1418,269902968788159846498022473772),(1419,269902968788159846498022473789),(1420,259998239548003133278107533346),(1421,1058466873409659034),(1422,118761685926043),(1423,990912329042026706),(1424,175925820301337),(1425,120410079993883),(1426,118761684885527),(1427,6308716592),(1428,12765570287405264789533),(1429,103366642786331),(1430,916177787583101432530488442964),(1431,282280555275775397087943393346),(1432,127558852821031),(1433,1630361895557636173),(1434,1085496717980950733),(1435,133054732345422),(1436,10551960996359283400718),(1437,63229167124572),(1438,118761685827735),(1439,133050571595792),(1440,8966203116541158547657),(1441,1094495670428696791),(1442,8966176092744169717970),(1443,1094504467595583690),(1444,972895730301067417),(1445,14905419600110645796898),(1446,6775141880085588885621298107613254),(1447,120960977617053),(1448,27649310768),(1449,7748434238013682426006),(1450,129207382008015),(1451,101167351947414),(1452,63777983397948),(1453,8966176069101918019757),(1454,1711418441908846649),(1455,128657021952174),(1456,21476384816),(1457,1094477526137757862),(1458,123314123386407214513717314),(1459,1026942225773822109),(1460,7600878270131204579382),(1461,1085496717980852429),(1462,14765744330),(1463,21475319864),(1464,21475319856),(1465,8486321992267675230262),(1466,522480785271013458),(1467,102816619479190),(1468,133605831172274),(1469,8670987648019868377263),(1471,1094478076094898330),(1472,986391685037899935),(1473,102816485294234),(1474,1085496717980590253),(1475,282282369181081190045405478946),(1476,1080993118353580239),(1477,1044962122311327951),(1478,1058466323519676623),(1479,120960977592525),(1480,981871586695684126),(1481,34458075464566542386429992),(1482,1094503917571219657),(1483,114905475432540),(1484,8412701696994047139994),(1485,6937391252185562137352696987500616),(1486,127008090284239),(1487,1585320401457307728),(1488,819754099772031030),(1489,1040445877025063113),(1490,1026938926232305817),(1491,114363101986891),(1492,1026942225639629000),(1493,127006881923177),(1494,133605361270971),(1495,1058460275534569670),(1496,133605160050838),(1497,70730683825120790760251596),(1498,10551947485560669921311),(1499,1085495067505197165),(1501,133603213525146),(1502,129207314800733),(1503,203417369460818),(1506,1058449279075868826),(1507,1094503917571219669),(1508,1085463729074946190),(1512,1044962122311000233),(1513,936862535235526815),(1515,8670987648019868508330),(1517,1040428282691272873),(1518,1288079523287638030),(1519,8523422699330979070151),(1526,86871888076830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4235ac4590ea5 0xd1c2a2472788b2 0x114c22c875c8fa7 0x20b42328758917f) (w 0x115442948bf917e 0x13fc2cd48e38ed2 0xf1c1e98426921f 0x247e0e687a487a7)) (q (w 0x60e0c1817f03d5 0x24fe17e836710e9 0x26aa53dc2210569 0x1f7a5bec4990926) (w 0x11b45294bb98092 0x2f0621280da94a7 0x1db2338c4d50ce1 0x1344594476d899a))) (q (q (w 0x1b5e26b86d69653 0x2ce2475c4d111d5 0x132c4524b3989aa 0x281e0978a069787) (w 0x2c121abc51306ad 0xbbc5974b05933e 0x1c962678724965f 0x28124bbc12b12ed)) (q (w 0x14243824a058252 0x268e26a89a28e0b 0x1a3235fc4d70d7d 0x13343c5468d898e) (w 0x1e2e1168a10899b 0x1bb2379c4cf0de5 0x17d402546ed80a6 0x16b42cb404b8bb2)))) (q (q (q (w 0x126424945f59212 0x2f2e19088949423 0x11ea5e6c4f50a41 0xecc3ba45278a4e) (w 0x5040f54bcf8e56 0x91c1364bd5805a 0x2ac115827297b3 0xc9649f832497c3)) (q (w 0xd342a246ed8dda 0x6942b0493f8a5a 0x15840f1857497c7 0x27d64fa853297cb) (w 0x2ac4bd80ab16ad 0x20ec3b6882c96af 0x167c41c4be790a6 0x2fae1a8855497d3))) (q (q (w 0x15ca5f7c19f03cd 0x24ac2e44bf18702 0x144035492b9652 0x7ac0be83a880d7) (w 0x2fd6054826c97e7 0x16625fbc229138d 0x56c27f4bf996be 0x2fee1148b630bea)) (q (w 0x218a5fec3e10b11 0x300609f8bff8b3e 0x4fa601c50f027d 0x167c4374c058436) (w 0x1c9e39387e0980f 0x278e07489e30569 0x166a604c1a3116d 0xfd42ca4c0b80f2))))) (q (q (q (q (w 0x303606285e08b2b 0xaea012c02501e1 0x178c5b24c0f80e2 0x112419f8a5696cb) (w 0x1c41394a57888a 0x71c2b04c1182ba 0xd2c24b4c1397ca 0x305e057826c982b)) (q (w 0x284260cc15d04d5 0x56c6024a1187b2 0x199a60dc26d04e2 0x2a8c2e44c1d8e3e) (w 0x1adc3878aa38906 0x199a60fc8a51156 0x1e4a486c4e3121a 0x7343d04c21861a))) (q (q (w 0x2c44c941cd8f4a 0x3096109825e9847 0x309e5018a171805 0xc257ecafd1589) (w 0x13b40184c298b9e 0x30b60ab82709857 0x1de2617c821027d 0x79a618c0d1018e)) (q (w 0x1d62619c1410316 0x1d4a61ac099011e 0x30de01887fb0476 0xc4429823b0ed1) (w 0x32c068876a8477 0x30ee06487709873 0x30d43a880910fc1 0x52c0478762986b)))) (q (q (q (w 0x30fe425813e987b 0x1732620c857027d 0xfd4369437786ee 0xd041a488708da7) (w 0xcf41a288708683 0xc1420f86f8867b 0x124c52d86d30682 0x135c49b434187ea)) (q (w 0x310e04c8260926f 0x7740ec801d1141 0x14842ce8a7c988b 0x195452585b711ee) (w 0x269c3ae4a7d911a 0xaec2ae8a9c988f 0x31260748bad07f6 0x312e15b818b03b1))) (q (q (w 0xb92626c3cb0b01 0x15e46094c4f84f6 0x15fc13645798ac2 0x1cc2bf4c518456) (w 0x314e024881c8aff 0x2f9a62ac0490209 0xdc4444be78d5a 0x9f45414c5783ea)) (q (w 0xb64253892a9507 0x316611485989257 0x29a2575c07b15d5 0x173c41b4a698272) (w 0x316c01888aa98b7 0x17d41188a0698bb 0x82c0f981f1003e 0x23dc0ec81df0012)))))) (q (q (q (q (q (w 0x1f844ad814b04c2 0x5842fa4c5f89e6 0x25643fb4161938e 0x317c0b0820b0452) (w 0xc42e686430cb6 0x7442a584f318b6 0x58627a88390a2e 0x317e2df85b315e1)) (q (w 0x2cea2b6c6f10ad9 0x189c34084fb06ea 0x1aa427285db0262 0x229448a85cd0cea) (w 0x1bc65b2846108b6 0x202c22d84610d52 0x173c41687b1105e 0x2cee61485cd0cea))) (q (q (w 0x173c4168c29154d 0x16d42cf84fa98c3 0x318e2ed87050c4e 0x318c14285a91175) (w 0x2cec63084ad0952 0x7cc0f88933111a 0x30a43d8882f1016 0x313259dc5cf105a)) (q (w 0x7a41d38bf30ab6 0x1fda5f9c3cb00a2 0xb142ce8be9158a 0x19d444682e50b6e) (w 0x313661485cd1266 0x82c2ce859717d1 0x196c44688f70b6e 0x318661485cd1266)))) (q (q (q (w 0xa246308c4d0fc1 0x2e1a632c53902d2 0x1fda5c3c59f0b52 0x319e15e82c51812) (w 0x17242e581b7170d 0x31ae0db85c698d3 0x1aa417281310b66 0x258c63484ad0d02)) (q (w 0x116c2e68ad90cea 0x20bc4058c6508c2 0x319c4168c290f62 0x13cc41a8b3b0f92) (w 0x223a632c8370b9e 0x223e63385390512 0x28c2636c4a90d01 0x19e2518c5bb154a))) (q (q (w 0x167c40c84fb0762 0x6dc39d85c717e6 0xa1463188b303ee 0x31a425684a91462) (w 0x2b644998963111a 0x1ec4417880b111e 0x319c2e7882d1852 0x20d40f78b3b0f92)) (q (w 0x255a27dc83718ca 0x20dc27d8c2918ce 0x23645f44679906a 0xb8c2db818b057a) (w 0x22343f087f703b2 0x318445889350cea 0x30a457985cd1266 0x13cc0a285390512))))) (q (q (q (q (w 0x19e43e484fb106e 0xb4c16b86f0828b 0x202c2e6867505ce 0x13ec61487b1105e) (w 0x20b4230845b028a 0x274a0ecc8370b9e 0x38462542e385a6 0x2bfc2da882b0a32)) (q (w 0xb1416b87f7170e 0x2a2c3bb82e7057a 0x24d433a888d03b2 0x51457985cd1266) (w 0x1ec441786790f92 0x20dc2e7882d1852 0x72c45b414589f6 0x7660d1856117ca))) (q (q (w 0x13ee2ce8ac517d1 0x1fda33cc25d0fc1 0xa2c3ac8b71134e 0x1bc6174827512b6) (w 0x15444b883d518c1 0x118462f85c10fc2 0x16ec2db8c4d08b6 0x20b43d8882f1016)) (q (w 0x223457986eb0b9e 0xb940d986a91266 0xf5661485cd0cea 0x159c2e18b970b01) (w 0x12b4382488f9852 0x22c6459897108b6 0x20642b982fd150d 0x22c41d683b30b02)))) (q (q (q (w 0x7ec44785510696 0x14d429c86210c8e 0x22dc0c5819d07aa 0x1aa417282bd0366) (w 0x1ec4417880b03a2 0x2bcc37585470a2e 0x19d45b787f703de 0x173c4168c290b9a)) (q (w 0x52c63043d5906e 0x22342db84fb0fc2 0x19e227dcc291266 0x62c15988d90416) (w 0xaf444781610aa2 0x13ec29a851905ca 0x2dbc3fb83d50f92 0x2bcc37585cf105a))) (q (q (w 0x19d437881ef0cb6 0x20e441b8c290b9a 0x586279814509ea 0x15240db88f312b1) (w 0x6441db81fa87ab 0x188409886470d02 0x139c1058959035a 0x169c2d984ad0b2e)) (q (w 0xf542e385cb0b3a 0x258c452891509e6 0xb84144827d15b2 0x1d454e41fb850a) (w 0x7ec3fb88d707ab 0x1bc40b0827512b6 0x30a441685cd0cea 0x20bc40588370b9e))))))) (q (q (q (q (q (q (w 0x13d441c84f30f62 0xc44aa4145828a 0x12b4254868282c3 0x13ee4e3826a83f7) (w 0x31b2323c4611595 0x5845b84679895a 0x19aa0b0c7f718b6 0x269c3ac46f198ba)) (q (w 0x9e414387e11163 0xb9c16982d70bc6 0x1ec441782e904ea 0x13dc36881610de2) (w 0x118429d46d1828a 0x18f44c948d78b6e 0x256c4e3c15d0c7b 0x20cc3e482e504ea))) (q (q (w 0x274e0a286f1058a 0x274c518c6a90d85 0x13dc31387b1105e 0x274e37886d1028a) (w 0x79c172815d12b5 0x1b0c3e481a318ce 0x1bc44e987f70d52 0x20d441987b1105e)) (q (w 0x7bc0a284f70c4e 0x8ac27d46d18da2 0x51441984f302ba 0x167c2d48a8889f7) (w 0x13ec4ad82e493a7 0x13e431386c30f92 0x20bc5f4859f0b52 0x256a27dc1450f62)))) (q (q (q (w 0x2a2617282751832 0x1cea565c3310b69 0x12c43bb81f50236 0x25641058a890f92) (w 0x20cc2e385c90a92 0x13ec61486d1028a 0x20b4583875916e2 0x1fdc16288370b9e)) (q (w 0x20dc614871f0de2 0x9d44d3895a89f7 0x1bc458382e50eb2 0xa2c45846d189f6) (w 0x13ec174827512b6 0x14fc5e846f18de2 0x22c606e8a7a8e3f 0x22dc0ce871f0c4a))) (q (q (w 0x29ee0a2883309e6 0x1c0445d86e311ad 0x7cc45589d30bc6 0x30a44168a7b0f92) (w 0x1bc417088370b9e 0xb4c16c82d70eee 0x20bc27d86d1057a 0x54a0a2c1450f62)) (q (w 0x60c49f4153801e 0x61c31e44fb8a5a 0x18f635d815d127e 0x2b0a368c0e11635) (w 0x1b443bb46f180e2 0x126424f84b11056 0x1c7638e82148da3 0x7ec40c832b1699))))) (q (q (q (q (w 0x139424f84ad0da2 0x20d4417880b09ce 0xfec50e46938d26 0x29ee0168ba691af) (w 0x25c24dbc9b70b8d 0x3743bb4a898942 0x2c6e15e82d9056a 0x1c7259dc6eb0a9d)) (q (w 0x1aa42c5828905ae 0x19ac4ee82e905ce 0x20bc4558ad91506 0x1c7661481450f62) (w 0x1f8417382291635 0x30a44558a830cd6 0x1c723f0c83702c2 0x2fa441c8161052e))) (q (q (w 0x1d620b0c8370fc2 0x2c1c13a895b078a 0x30a4455866b05ca 0x20dc3fb82c50e3b) (w 0x5c40db8a188eb3 0x1aa417285c7165a 0x1c3c4ee849f0952 0x22ac56c8c1d0cd6)) (q (w 0x20bc3ac883917d2 0x20b461481450f62 0x1fdc16281610b9e 0x2d745534759906e) (w 0x178c0fd88ab0e1e 0x1b0435482e50c8e 0x1f86455866b1156 0x22fa38ec71d106d)))) (q (q (q (w 0x30a43688aa70236 0xb643bb85cf105a 0x1f240fa873b0eb2 0x20dc0b0871d18ce) (w 0x1a0422d8aa68da3 0x206432383af0cf2 0x1b0448c86930da2 0x30a440588ab15e6)) (q (w 0x2d2c2e7882d0eb2 0x319c3e481f30bc6 0xb5c4178161106a 0x20dc38e82d30f62) (w 0x16fc4ea888e8d27 0x1b4661488ab0e02 0x1b442a7818b116d 0xb843498af30dd6))) (q (q (w 0x30a40a2871d057a 0x20b43ac816103de 0x1dda349c8370b9e 0x12c41ec882b0c5e) (w 0x2dd460e8499093e 0x20b43ac8c29028a 0x1a4c41c8be90b9e 0x5d40984145906e)) (q (w 0x1c0456e86790b6e 0x22ec45586d108c2 0x51416982d705c2 0x5840f7869317d2) (w 0x30a43d8882f1016 0x51641b85cf105a 0x2dda0b0c0e31585 0xa52349c15d0156)))))) (q (q (q (q (q (w 0xaea38eca171406 0x1d660c5873b844e 0x1bba3e4c0cd0ba5 0x132c57846218c42) (w 0x1bbe0f788fa8997 0x223e2b7835d0ac5 0x15be2b7835f0ac5 0x23ee4b189851545)) (q (w 0x4c24adc02d03d5 0x2542e949d58cf2 0x28663e485da9407 0x172226fc46109bd) (w 0x6444a04aa3893e 0x2c6e31384f69283 0x4c427b85a30b15 0xf42ef4b4d8d9e))) (q (q (w 0x30d43ca4b878086 0x2e9e33c8b4a972f 0x158a5f2c19f0ac5 0xf420e3c1bd038e) (w 0x64415043cf879e 0x2e4e5c982a087a3 0xb925f9c4f50b1d 0x1b9c2aa4c4b9726)) (q (w 0x9aa626c4f515b2 0x23aa123c2470496 0x2e1c5a5426b8092 0x2de61158b7898b7) (w 0x1e1a53dca7b0aa1 0x9f43b74c5d8b3e 0x31861f0863a98bf 0x862631caff0fc5)))) (q (q (q (w 0x17042dc4c658e26 0x19ac633c70105ca 0x28060fa8a0098d3 0xb7a636c45309c5) (w 0x31be15a82bb037e 0x181e2ec860701a9 0x31c617582ef0871 0x5040eb81eb00cd)) (q (w 0x3192639c1ef005a 0x7e41744c65825a 0x1a7a63bc27918eb 0x1dd24a9c09912a6) (w 0x9dc2ed4c7985b2 0xfc022860698f7 0xadc4a182ba98fb 0xec435849438346))) (q (q (w 0x2e7a358c30908a2 0x2e7e63684b1179e 0xa4a516ca2d0e89 0x206a636c8ab0cd6) (w 0x139c24f8c7f8766 0x127c5ac4c8189c6 0x7f60fe81e896b3 0x1d425dccbb90f19)) (q (w 0x181a641c27d0516 0x24c3a54c858f66 0x239a643c425186a 0x24462a48e78342) (w 0x1adc21584829913 0x323659c87ee9917 0x4fa647c36d11f1 0x229a648c2070412))))) (q (q (q (q (w 0x322e55388a51916 0x10ba649c99f10c5 0x1cca217c1f50076 0xb9c17281f504fa) (w 0x325e13e8af0992b 0x1e1264cc49f0e79 0x3244224c9b85b2 0x12ac3414c9d8f0a)) (q (w 0x325c3c64c9f895e 0x328616c8c1c992f 0x229a645c0d11915 0x195a45ac543116a) (w 0xca40b64ca382b6 0x17ac0ea88ea994b 0xb144528b2715f6 0x14242da4ca781a2))) (q (q (w 0x9d41384ca98a1a 0x32ae0ee82e90282 0x32b641580990fc5 0x17142e48375162d) (w 0x26141b584848b8b 0x2c5e24e8ad912e2 0x7ea657cc9b05c9 0x92409f4cb185c6)) (q (w 0x32ce15e81ce8493 0x27265ac0d10fb5 0x87c5fa409d8bfa 0x18ac0aa45fd851a) (w 0x15c40e74cb78d86 0x137a013c0270342 0x114c2dd41cf8762 0xc3429244df84fa)))) (q (q (q (w 0x32ee00e85de9973 0x2e8265ec27d0fbd 0x203445c4ba184fa 0x22e265fc83d0f66) (w 0x33063de885d102a 0x121a661c49f1085 0x4fa1aac0cf06aa 0x52c5e641bd837a)) (q (w 0x20140c8886a998b 0x1fd4024878e998f 0x332e42f813e9993 0x1d5a666c30d10cd) (w 0x20fc09f4ccf88ca 0xecc232872899a3 0x334e27184e5199e 0x335626c89ab154d))) (q (q (w 0x1dd266bc4650ea5 0x127c6694cd98962 0x136444184e299b7 0x337e5f485c899bb) (w 0x3202670c36112d5 0x334c66d8c9914a2 0x336e29484489903 0x11f2671c70d088d)) (q (w 0xecc3a34ce58606 0x198c6714ce79052 0x1c341fe4ce3863e 0xff628b831f0cc6) (w 0x111a386c51719c5 0x34440d4ce3863e 0x41408080491992 0x112419f847c99d3)))))))) (q (q (q (q (q (q (q (w 0x299c3fc4ceb888a 0x2a860508aa094cf 0x21bc4358c070215 0x2aec39187788217) (w 0x33be2588bce99db 0x33c63b38455106d 0x22c21a0c5110681 0x95464348b185b6)) (q (w 0x136e26984da990f 0x221a1aac4d106a9 0x86c57e488780e6 0x191e264864695fb) (w 0x9a624c22d1891 0x92c5ec4027840e 0x2c562858b14840f 0x2fe24e9c12f13a5))) (q (q (w 0x142c3104bd9845a 0x134e2698c888c43 0x29e25fcc80d1909 0x135c2a14a79825a) (w 0x2fee09a8bfa8a87 0x2e7a589c4d51625 0x4ac00944c7898e 0x73e26481ce8027)) (q (w 0x17c2013c2dd004d 0x14344e944c9899e 0x13162628b588be3 0x17a4e9c3b3072d) (w 0x42c433405f85fe 0x20dc6038a6c8217 0x70c09f4a6d8ece 0x2d66610879e8387)))) (q (q (q (w 0x2e7e42989ab1839 0x1fde3fb84530ff5 0x3172548c0031521 0x30862e585c70962) (w 0x32163fd8adb0ee1 0x1dea588c3071621 0xff43864c89949e 0xb3c06382a287fb)) (q (w 0x33d60c582a099e7 0x33de3128453187d 0x33e641b845310a1 0xc1c2c780690a49) (w 0x1a6222844707b2 0x4fa67dc227182d 0x8ac60b4cfd833a 0x3406057897899ff))) (q (q (w 0x29fa681cafd0be9 0x29da682c2291182 0x2dda683c227015e 0x29d605089a714ea) (w 0x19e41718b4b12ad 0x14dc684caa703f6 0x127c56a8aa29a17 0x343603d827295ab)) (q (w 0x2dda687c4d90ba1 0x132a460c2271182 0x1c2c2494d11857a 0x114c22281449a27) (w 0x4543b34d158896 0x335c3918a509a2f 0x346604580a90e96 0x1cea68dc0af16ed))))) (q (q (q (q (w 0x17b44884d1d8346 0x347e08d87669223 0x32ee09880091975 0xa52690c2bd1365) (w 0x1f40ab824d017a 0xfe467f8ae304e6 0x163a05ec0af0456 0x1f1a126c12d025e)) (q (w 0xb4c56e858b06ea 0x24cc37d8cdf17d2 0x20bc40588ab0e1e 0x26ac6504cdf9072) (w 0x337c4b84ca18ef2 0x20e441a849f09ea 0x114c22d84611066 0x33fe12a8cdf95fe))) (q (q (w 0x33fa5f9c3e117e5 0x25c267fcd07052e 0x2fa4691c49f0b8a 0x116c230880b105e) (w 0x22ac3878aff08a6 0x33fe6838cff0a8e 0x95414b8d1d19bd 0x34841724cff99fe)) (q (w 0x33fc67d827512aa 0x68c27f8d0292ab 0x2b5267fc2290576 0x15fc0a2859d08a6) (w 0xaf467f8d051a0e 0x25564aa8229056a 0x1aa42da82891a15 0x24cc446859f154a)))) (q (q (q (w 0x114c681c8ab0cd6 0x20343e58d071056 0x211c42087b3107a 0x14dc3e347cb92aa) (w 0x1aa425485b50b16 0x9545538b330b3e 0x13d441e880d052e 0x19ac49986fb111a)) (q (w 0x210456c86e71156 0x20ac05080688f8f 0x1f1c225845314a2 0x13d44998a4b0df6) (w 0x211c3e58d1d1086 0x132a034c9551082 0x2ac3ad87970516 0x1f144608a75057a))) (q (q (w 0x1a64aa806919fe 0x31d23e3c0b11a31 0xa9c3d547cb8512 0x23c2460c12b025a) (w 0x114c57f495583ea 0x1ca263ac14514eb 0x34523b2c76512aa 0x22942f587c70e16)) (q (w 0x2bfc2328a75028a 0x15c42c047c780d2 0xa344018a3303fe 0x201c66b89010902) (w 0x240618387ff1002 0x2556455870f1a45 0x9d4455866b16dd 0x5040ab817d1202)))))) (q (q (q (q (q (w 0xfb403d8d0d182e 0x2bfc2258d15088e 0x1f1c0348c75015e 0x2f463a43ed9a1e) (w 0x1c1205ec7c707da 0x1aa42da85c7036e 0x12a42cf82c5164e 0x22ac38787010cd6)) (q (w 0xfb64598aa706e6 0x1f1e101815703cd 0x11842568289197d 0xb942e381b708b6) (w 0x2c9c1f686a9183a 0x1ecc406859f058a 0x2104455870f0cd6 0x1a405e87f9108e))) (q (q (w 0x34243428ca49203 0x12a435481f31696 0x114c4598aa7164e 0x229435688ab0cd6) (w 0x31d619485229467 0x2c1c13a83c50eb5 0xb14455866b05ca 0x1a405e89010ff2)) (q (w 0x205c3df87e080d3 0x2eda05ec59f166e 0x1f862da85c70a6a 0x16f443687590aa1) (w 0x1b9c0f787e10b3e 0x255c1d687010e1e 0x2a9c45988ab15b2 0xaf468784950696)))) (q (q (q (w 0x1d6656780691366 0x167c4f284991a25 0x1f841b080bc9203 0x7bc0f881f3092a) (w 0x12641d687010e1e 0x2a9c45988ab12ae 0xaf4033890110c2 0x343c3ac8d1d1366)) (q (w 0x2e9c4ab40bd80d2 0x2fa435482bd0b92 0x26cc3d8880b105e 0x1c3c335846108a6) (w 0x2f40338d071156 0x12645698b748eb3 0x2fa441a8c1d09ea 0xaf468088331072))) (q (q (w 0x114c22580691366 0x34743ac40bd817a 0x4b468140bd817a 0x1aa45d347598c76) (w 0x1ec63dc880116e2 0x1d6440387bf1465 0x10cc17583290f62 0x19ac4598aa7028a)) (q (w 0x24cc37d88a50d5a 0xfdc45587011952 0x2a9c24c849307b2 0x1a405e806708fe) (w 0x114c68081448eb3 0x1a43ac87b18896 0x178c63589568eb3 0x4bc17881fb05c6))))) (q (q (q (q (w 0x124c19883d916ea 0xa1414485b51952 0x2a94380870f0932 0x167c4558aa71166) (w 0x50463a86789067 0x62c0c781e70262 0x16f42d8834b0aa2 0xb943f084950512)) (q (w 0x1b9c24c83ad0d52 0x19ac380870f1496 0x2b6455388b303de 0xb1459388ab1266) (w 0x218440b87bf10da 0x16c6419880710d2 0x1da41b0811b19cd 0x12643c38b07092a))) (q (q (w 0x2a9c4598adb0cd6 0x20cc40382c51156 0x1ec57a45b18b62 0x2f42d887588b7b) (w 0x1a43d88d0f00d2 0x2f41fd8492817b 0x1ec455340bd80d2 0x1a605e849900d2)) (q (w 0x2aa42cc841f0e05 0x27bc1d240bd8456 0x1d6606e8cd48b63 0x337c42389291941) (w 0x1a2419c29709b2 0x2c7441949018eb2 0x2404225806904aa 0x1fe2419c06900f2)))) (q (q (q (w 0x1ecc420884707da 0x20ce4198aff101a 0x240603880791a29 0x1f82419c0691066) (w 0x5c40d688f30b3e 0x2bec172823303de 0x32a4162865f12ae 0x19ac380870f075a)) (q (w 0x13644558c851166 0x3a4061825501be 0x1a468788330f62 0x11241d181e88fc3) (w 0x1c403c85790aca 0x15e668381a316f6 0x2fa4405882f12a9 0x114c22d84611056))) (q (q (w 0x1f842a385790eb2 0x1a407480690a02 0x211c1f689288af3 0x26ac57f880d1082) (w 0x30c26c88c1154e 0x1d660d688f287db 0x2404034857907d9 0x188461043ed80d2)) (q (w 0xb940d682330512 0xb1457d89570cbe 0x3214335870f06e6 0x23044558aa71166) (w 0x30c06f854709b2 0x1f842bc83ed0f62 0x31fc39e43ed80d2 0x1ec603b8c0a8af3))))))) (q (q (q (q (q (q (w 0x1c468a88c51175 0x1dc03c85990b3a 0x1602034c3ed00d2 0x13d45f543ed875a) (w 0x20ae05786d28fc3 0x20ce1b0899b1529 0x230601885cf1509 0x1e8a462c36113d5)) (q (w 0x24060a284d51852 0x13560a284d50f45 0x297a4aac22911d9 0x209a4cdc03110be) (w 0xc226bc7a309ae 0x13444224a3389de 0x133c41344d18f46 0xb141e844cf908a))) (q (q (w 0x10ee21d83a4959f 0xeec1e083eb1481 0x13c6278803095a7 0x29065228ae71481) (w 0x2902522ca6f091d 0x2db2537c35b10be 0x34042468a6f09d6 0x135401880af07ee)) (q (w 0x39458444eb89a2 0x2b9e1c08b6c94df 0x13ac07289e71a25 0x2c265428af59856) (w 0x2bd458480b10d21 0x2c2606d8af589d6 0x279c2778aeb14ed 0x1e45264b1d8162)))) (q (q (q (w 0x2c240588031163a 0x30a457a84cf09d6 0x1a46057869089d7 0x1d3a526c5cf09a9) (w 0x226444681dd147a 0xba429a866b0cde 0x9cc13a852b0282 0x16f401683a30a06)) (q (w 0x28ec1b083fb00f6 0x23a408681170232 0x2ac07289e716da 0x13ac4808031028a) (w 0x36c61580310b9e 0x36e01885cf150a 0x140c3a7c0af15c1 0x24042e788c69203))) (q (q (w 0x2e742368a5f175e 0x145c0188663063e 0x2872275c0db09d6 0x13bc68048c787ee) (w 0x13ac26780db0062 0x163206dc4f11852 0x16e452a870107b2 0x13ae018844b14be)) (q (w 0x11144d883d90c75 0x10c4172808b0cd6 0x167c10982c509d6 0x173c26b443184fa) (w 0xd6c52f44d78062 0x1636018885f09d7 0x163421dc43b091d 0x2c7a2c6c4d71852))))) (q (q (q (q (w 0xc4526858d07ee 0xfa442f83c08b1b 0xeec1e3899b148a 0xeee01884d70b1a) (w 0xc42c683c709a9 0x13421ddc3bb09ae 0x297a1ddc3bb1852 0x321c5cb44d186ba)) (q (w 0xc427683ba89ab 0x301c64d8ab68777 0x135e01883bb0226 0x36c01881171905) (w 0x21cc15d458d8776 0x1984072820b100a 0x10bc0b787d711ee 0x2cb427a85490a76))) (q (q (w 0x259434086a10dc2 0x199c2db89b706f2 0x21744358745180e 0xeec4378827102a) (w 0x258c446847f084a 0x19b433786511362 0x5be55a82d90cd6 0x5ba107c20f11ed)) (q (w 0x46426b845f08ce 0x26da0b7c0310776 0x5bc3b349018b3e 0x5be01883bb022e) (w 0x2a3c4cdc1070925 0x44c3c2816f07ea 0x36c01885cf016a 0x5be519858d0776)))) (q (q (q (w 0x26de16c8bff1371 0x143c28a877f0b2a 0x12e425b84bb060a 0x1634018816f0932) (w 0x20c44e0849282df 0x21bc218880501ce 0x10c61dd803110be 0x20c61dd899b0889)) (q (w 0x36c1dd84310169 0xfd40b780310b9e 0x1dfa218ca331062 0x9a24cdc305136e) (w 0x266c1fa899f168a 0x126425c84b70976 0x16340b780310862 0x173c267416f9466))) (q (q (w 0x23040b784318062 0x23dc0a5886682df 0x326c4dc44b78fde 0x2bac2cb44b9980e) (w 0x211425389b90b3a 0x44c2e787851936 0x36c1dd80b504fa 0xc42778b9d09fe)) (q (w 0xeec0568bb0899f 0x133e267816e8b1b 0x1e1442284a70971 0x9f426780310b9e) (w 0x36c1dd80b50226 0x2b452044b98062 0xc452c835d099f 0x24043ec48c18776)))))) (q (q (q (q (q (w 0x28ec15a89cd057a 0x13c2b38aeb01c6 0xe9c2af896b005a 0xc42e783bb06ba) (w 0xc2480cb9d0a02 0x2402267c3bb099e 0x2d446084cf04fa 0x133e1dd858d01b6)) (q (w 0x20fc4318a3b1239 0x133c4bd81190efe 0x2b422280790226 0xc42e783bb0b1a) (w 0xc40b784b909de 0x13be1fb88308973 0x163601884b914d6 0x29ac2c684eb0875))) (q (q (w 0xc425c85cf10be 0x4241d3443b82de 0xc12084c3bb092a 0x29ac084835b14de) (w 0x10ec0a28bc10062 0x23a2084c3bb02de 0x217c084416f87f6 0x2622084c0310b9e)) (q (w 0x5142368319099e 0x42418082fd0062 0x26e2218c4311782 0x13ba21dc2d90b3e) (w 0x424236843109da 0x13b40b741098062 0x10c61dd80310862 0x45c3b3845909ad)))) (q (q (q (w 0x51421880310776 0x45c64181090b9e 0xc606d80310776 0x26e206dc4b70fad) (w 0x13c401841098b3a 0xd9e1b383aa8063 0x13921ddc031192d 0xb141dd44318062)) (q (w 0x12de088873488db 0xc4627808f10f5 0x133e0188b268973 0x2a9c265896316b9) (w 0x13a226bc03115b2 0x21aa272c0310296 0x51c13044e986a2 0xc44b844ed84fe))) (q (q (w 0x13c60188aa689df 0x1d822c6c0311155 0x8140f547d7821e 0x21ee14285da9063) (w 0x138a455c4f110a1 0xc44ab44e38062 0x24060188af09183 0x21ac3d18c9d08e9)) (q (w 0x12427244758062 0x1d0c0a5873292af 0x88e1118cfc92e3 0x2a3231fc0310c7d) (w 0x88c15a49898062 0x116c5974223856e 0x267e11689ca9337 0xae24dbc0dd16fd))))) (q (q (q (q (w 0x3743e242b98316 0x273601d87449383 0x13a601884e90735 0x9a2034c03100d1) (w 0x22da134c4150832 0x29f24f3c2e5057a 0x30f43cf4a3384fa 0x52c3f74a3d8296)) (q (w 0x255c3d14a4190ce 0x24ca4abc8670fde 0xc454149338062 0x29362c686c0948b) (w 0x2622234c03108d1 0x343c428498986a2 0x278601889e094ab 0x186a52cc0af04e5))) (q (q (w 0x264c13982750416 0xc4080461b82ba 0x41601881048203 0x139a219c0310865) (w 0xc408144e78062 0x121601884848207 0x1382241c0310905 0xc421b44e18062)) (q (w 0x10e60188438886f 0x121a21ac0310869 0xc41cb44878062 0xe660188398872f) (w 0xe6a1cac0310729 0xc4485439b8062 0x22a601888a89217 0x2642444c0311111)))) (q (q (q (w 0xc42f749918062 0x25ce01889728bdf 0x2aea537c0311549 0xc45724a7d8062) (w 0x2a160188aec9507 0x173245dc0311175 0xc456c45cd8062 0x229601888a4951b)) (q (w 0x108a552c03115e5 0xc415344238062 0x5b6018816c854f 0xcea453c031114d) (w 0xc437a433b8062 0xf5e01883d68deb 0x2e6a033c03100cd 0xc44774aa78062))) (q (q (w 0x22ce01888b291df 0x2a2a4acc03112b1 0xc42404a8b8062 0x2aee0188b748903) (w 0x115a44fc031113d 0xc456e44578062 0x2b760188c1c95b3 0x307a32fc0310cbd)) (q (w 0xc44a04ae18062 0x23ee01888fa9283 0x3132544c0311511 0xc41bb4ae58062) (w 0x2bb60188c8a86ef 0x25422f2c0310bc9 0xc463949518062 0x2bce0188b1695e3))))))))) (q (q (q (q (q (q (q (q (w 0x31c257ac03115f5 0xc462b4afb8062 0x2c5e0188cd29613 0x24b258ec03119b9) (w 0xc4653492d8062 0x1f4601887d0963f 0x274a593c031173d 0xc467649d38062)) (q (w 0x2c2e0188b0a96bb 0x1f3a5bac0311901 0xc445a47cf8062 0x2e5e0188ce8916b) (w 0x243256dc03115b5 0xc4636490d8062 0x2b560188ad49737 0x2b424f2c03113c9))) (q (q (w 0xc462a4ad18062 0x2e7e35b88a48063 0x10da5d3c1e900cd 0x13543c64bb78d5a) (w 0x28c5d844d5986a 0x2f064a684389763 0x30ea23dc47b03cd 0x4125f4c1010e46)) (q (w 0xd6c4984bff8072 0x2c4658883989817 0x1a0a451c8a30861 0x1e1a60ec45d08c6) (w 0x46c3c34c1f8222 0x30a642984a11843 0x10c2615c0c91841 0x40a61ac3af093a)))) (q (q (q (w 0x10044e74c3b818e 0x103e20789ce987b 0x84007816b1141 0x41408181dd03b6) (w 0x8e611c88d30c86 0x52450c3f71579 0x560ad853f051e 0x12324c1c9830861)) (q (w 0x8e4173470b8e16 0x40211cc67505d2 0x190c6554c4d8bd6 0x24542704c4f8cea) (w 0x20a262ac453114a 0x234c2e643a5874a 0x31ae4b18a8c98af 0x2302636c6750b99))) (q (q (w 0x6441534c7183de 0x128460f874698e7 0xd1419f8a94983f 0x31d64d8858e868b) (w 0xeaa607c227181d 0x1d41b246e98dd2 0x31d43604c7f81d2 0x32060ae853298eb)) (q (w 0x14b40c1857d127d 0x15842b8893c990b 0x321e1f08468927b 0x121a645c6ad0999) (w 0x1acc2434c9787c2 0x4fc0cf8bc88d67 0x328615988049793 0x23aa652c1f70bc5))))) (q (q (q (q (w 0x2d42653c0d10d66 0xf842414b518b1a 0x32ae04c88a88907 0x334e3fd86cd0ef5) (w 0x2d765ae8be90ff1 0x310a5f4c6fb1265 0x68c4f34cd5928e 0x337e185851e99bb)) (q (w 0x339e22c80910869 0x1dd2674c6ad1149 0x313432c4ced823a 0x23ee25388fa989b) (w 0x10e20fec19f03f9 0x2644534cfd99d2 0x22942f5810299ff 0x2a32684c0491a07))) (q (q (w 0xd544e742438486 0xc244c284a50946 0x1afc54686f3061e 0x141c55d430986a2) (w 0x4bc2aa430f8a1a 0xbac18443558256 0xd541f086bf061e 0xc261a88a8d0dce)) (q (w 0x2a92187c49f09c5 0x58c0f346bf8dd6 0x273e13d8b9a82c7 0x2f7a685c0c51405) (w 0xefc1d383a906b6 0x344e09084d497bf 0x2c6268cc2350bb9 0x82c3554b1982ea)))) (q (q (q (w 0x348614088ba8d57 0x2402691c27d1201 0x31b455a4d25857a 0x34a624f84ee9a4f) (w 0x34ae1f08351090d 0x34b63f187df0fda 0x1e5c3d08d2b0f49 0x63c4e84d2b8f26)) (q (w 0x40c152801d0012 0x249445285eb114e 0x114434142a5951a 0x1cc561444d889a) (w 0x34c625884ee9a5f 0x34ce06582c315e9 0x2292542c59f1509 0x34d61868bb7976e))) (q (q (w 0x140d9823f13a1 0x2e417480b702e6 0x167c56c4173820a 0x7dc0fc887a847f) (w 0x219a4e8c2e705ca 0x92c1364ad989ea 0x55c42f8c051996 0x9b413a8d269a6f)) (q (w 0x34dc16e87850556 0x9b4105810a8557 0x1bec33a82e504ea 0x158415e89330b9a) (w 0x6fc1558a810a02 0x42e0ae8d370396 0xacc03b82ab9366 0x26ea693c10b033a)))))) (q (q (q (q (q (w 0x9d4127878b180e 0x211425389a50f0a 0x55c6938ccb01d2 0xaac06e87850216) (w 0x285c0e28cca8217 0x332a155c24b03ce 0x2dda50bc28d051e 0x5cc172410b8216)) (q (w 0x180c2f5866b02e7 0x22942c688a70036 0x1ef440a87a31152 0x2ac0854d2790ba) (w 0x116452c88369a6f 0x99c13a808b1a4e 0x1d9c69b810b04ca 0xaac1594d37942e))) (q (q (w 0x99c1328d37033a 0xa2c69342658216 0x33ec3b3883708b2 0x994055808b0142) (w 0x1afc2aa410b8216 0x10dc656879684cb 0x3444024267899a 0x311c32e42ab908a)) (q (w 0xaf417282750516 0x19d40398071056a 0xde431046bf8b9a 0x349e35f87fa988f) (w 0xa9a461c8c30b99 0x249c67942a78426 0x2f6e1018bda9a6f 0x251e612894716dd)))) (q (q (q (w 0x20e2612cc6d16dd 0x280c3f84c6d8daa 0x34ee62b88ea9a73 0x1f2436182bf1895) (w 0x40c0f881f3001e 0x64447888a903be 0x234c321858d0cd6 0x40a625c5cd0bda)) (q (w 0x9dc13c82c11432 0x2d4446088d3012a 0x31b250cc5cd1152 0x31b6431808b0132) (w 0x280c15182bf0bb5 0x1f2463d4d3d81fe 0x29e469e88a71506 0x311a53cc5cd0bda))) (q (q (w 0x11453c4c7b836e 0x28641608279007e 0x163433582e705d2 0x29e609087469433) (w 0x222613d808f1111 0x68c0f4817911a9 0x34f613d87d082f3 0x16a031c0630181)) (q (w 0x334202dc3cf13de 0xe6a060c28f051a 0xd2c59143cf8092 0xa3410d826c9647) (w 0x2645e08b389a7f 0x9b4105865e9783 0x350e0ff813e9a83 0x351610d87c703ce))))) (q (q (q (q (w 0x213223ac4751089 0x246c55149999332 0x284421a491b85ce 0x351e499894b09e2) (w 0x2302678ccf110a1 0x326c1734d499476 0x35365c887989a97 0x21426a7c08b114d)) (q (w 0x7bc5a84a2d945a 0x354e0d185609aa3 0x35024c4c49f1311 0x12423a4d418116) (w 0x11d641387850f46 0x16f2576c49f15d9 0x2b1454e89090e06 0x1c5409f4a9d8452))) (q (q (w 0x5744fa4d5582f6 0x356604984369aaf 0xea26adc15b16ed 0x29f21bec3ab06fa) (w 0x350445343ab9a6e 0x17d40748afc9a6f 0x92c5504afd8452 0x2fea6a0c0e916fe)) (q (w 0x6fc6a08c03051e 0x3a427e8a8116fe 0x2bf42e7881d00d2 0x1dd416e89b695fb) (w 0x9d414789511806 0x350622984f097f7 0x206c24f881d1032 0x2bf62e7881d15fa)))) (q (q (q (w 0xc1c6aec3d90865 0x1674476894f18b2 0x2c1c55b8c2f0cd6 0x26dc15e82dd05b6) (w 0x25443ba822900d2 0x114c57e87570516 0x23b62e7881d1032 0x127c40d83f50c5d)) (q (w 0x26dc15e83d70932 0x119414589510eea 0x2fec2948a5c87af 0x2fd405485f504e6) (w 0x1a41eb87570bfa 0x173c114881d11da 0x2b8c229814487af 0x16744f045fd8896))) (q (q (w 0x9b45808c5904ea 0x1c407480dd00f2 0x9d407648ed8452 0x5744ae8b630afe) (w 0x3b65bf82bd0452 0x272c52ec4fd1539 0x1122076c22901da 0xc7c3a74ae3815e)) (q (w 0x17f447680ec8e9f 0x42462c40ed80d2 0xaf407480791356 0x9d44b38ac305ba) (w 0x34fc27f817b027e 0xe74139826d1a0a 0x1d74050822912de 0x26ac4dd410981da))))))) (q (q (q (q (q (q (w 0x374074859d0ef6 0x13f413a89cb17b2 0x2844ae839d04da 0x8a4076875d0212) (w 0x29a41278c3e81db 0x9b46828c5902b6 0x8a4038807904e6 0x297435f8d048213)) (q (w 0x221a084c109133e 0x257445f857f157e 0xa2c05982290e9e 0x13fc0d1871c8bfb) (w 0x17f435f839d04da 0x3b405982290212 0x31446aa82728213 0x2adc2ce85fd8afe))) (q (q (w 0x2a045bf81bf057a 0x25bc232828b11da 0x8a42fe46bf8452 0x17f65bf8a81037e) (w 0x3b608486bf01d9 0x42662c80790bf9 0x3b62e780ed07ad 0xf5e60781bf110d)) (q (w 0x25b22fec0ed104d 0x2a040df8d551806 0x1afe125817b0452 0x34144c3852906cd) (w 0x93c60185911446 0x9cc35f80e902f6 0x143c08487030606 0x1daa1b3c22904da)))) (q (q (q (w 0x21dc081879711f6 0xb4172866b0cda 0x30c07480e306ce 0x9d415e86bf05ba) (w 0x143c084824f1806 0x8a4139826d02f6 0x17ac08187a286cf 0x1ba401681df0c82)) (q (w 0x62c0338d050a52 0x23845ad80c301d2 0xd9c5bf88d912ce 0x143c084824f1806) (w 0x9cc136817b0282 0x8a41368bf70452 0x2a1c1e4805486cf 0x69c27e855d0baa))) (q (q (w 0x16b42e882ff0216 0x303c05583d704a6 0xf5428780af0212 0x3b42fe8367110e) (w 0x9cc35f8b7e81db 0x138a084c22904da 0x114c27341a788a6 0x70e28981c286cf)) (q (w 0x1bdc1fa8cdb09fd 0xf561468aa08793 0x2b9a00ac2090029 0x3f45cb4209870e) (w 0x9a617f8268870f 0x2c620ccc12b0331 0x14c37643d78a12 0x17f61778c3c8b23))))) (q (q (q (q (w 0x1c2a133c42504cd 0x68c49e4641815e 0x1bb60e585728d7f 0x1e64385c45313c1) (w 0x23b613e878c8e3b 0x69a47dc1f107ad 0x1e64172893d922e 0x25b65788c4292cf)) (q (w 0xe9a4adc1ef12b5 0x194a1c2c875070a 0x7d439f42cd859a 0x21d608887428ca7) (w 0x267e4598cef09e1 0x1f8a511c27b1201 0x1d4a52ec75b011e 0x3443fa4a878516))) (q (q (w 0x166a550c7931036 0x13ba55fc3f9045a 0x8cc6324ae78766 0x2c1e1ff8b2e95fb) (w 0x1fba58cc27d0fb5 0x29143f74b5b84fa 0x2fee13e8b6e972f 0x1d5a607cc530f31)) (q (w 0x209a61ec7df08ae 0x1f2628c7a30092 0xb643b84c538146 0x127c40d4cdb858a) (w 0x357e38283d699df 0x10ca6a1c2031a85 0x70c2b24d61861a 0x80c0c441c38abe)))) (q (q (q (w 0x3334413418982b2 0x1fac04c879e999b 0x1fac04987629ac7 0xe6a6b2cd61086a) (w 0x2da46b14d67805a 0x2d6421a84330ce2 0xec40fd4b598866 0x176a5b4c4e309ce)) (q (w 0x5c42e5823d036e 0x6626b1c2e705ca 0xa840108199835a 0xa2c3a54d698546) (w 0x9b45fa80b11ad7 0xcbc2054d6d84ea 0x2040da80f08817 0xbec34185fb0bc6))) (q (q (w 0x26e000809a8103 0x19f2078c5f10a9d 0x1d3c48741b586f2 0x1322487c22b07f2) (w 0x30e43b84b9f973e 0x30c661887f90192 0x17ac3ef86d70e65 0x30e645388a50132)) (q (w 0x2bd26b7c1f51259 0x32d43f14d718322 0x205451c8238996b 0xb926b9c7bd10ba) (w 0x11643a54d7596b6 0x7240e088d89aef 0x2f3c25085788383 0x1d220e4c4f11166)))))) (q (q (q (q (q (w 0xdd42a645798516 0x5ac2904bcf86d6 0x8ac608416b82ee 0x304627e87b082ef) (w 0x35e61f5846b0889 0x30fa388c3eb0e21 0x20020e5c24b0396 0x1fb261fc80309ea)) (q (w 0x114c4594b7396e6 0x2e341a283049af7 0x35f6199840e868b 0x66a6bfc3bd175d) (w 0x8b45614d818c6e 0x36160168bc09b07 0x13ba461c1411185 0x2e541824d878762))) (q (q (w 0xecc4594b95978e 0x30c1058c72978f 0x2fa65f4858e9b13 0x1d1c6c5c0370471) (w 0x362a6c6c8170f4a 0xb643c04d8b83ea 0x36462cf858a9b1f 0x20f44308bfd105d)) (q (w 0x10ca417c50d0a0e 0x318439e4bfd88a6 0x1d1401b87a298c3 0x22944598be69b27) (w 0x9cc0c38c0497cf 0x2d42602c51104e2 0x7bc1bb4d959476 0xd744b54d978316)))) (q (q (q (w 0x362e6c585cc92d7 0x1c8a6ccc6ad0869 0x23fa6cdcb6f10f2 0x7bc6594d9d8cea) (w 0x1b1a659c2e905ca 0x3a439d46c7917e 0x356e6ad85008e77 0x367e03a8071146d)) (q (w 0x24026d0c09919f9 0x317c4804da399b6 0x13c42d984c49b4b 0xadc66d4da79202) (w 0xc1c6c24da9857a 0x15f62be852c9b0b 0x1ec41fd8a931609 0x237e46f877a9b57))) (q (q (w 0x36b613a85bd18bd 0x21dc08b8bb50ed5 0x1dc43a48b6f0cd6 0x1a5c3b782b50846) (w 0x36ac3bc87b1073a 0x1ddc1f9807507b2 0x1ec2cb859d07f2 0xfe43bb88df1b5a)) (q (w 0x36b403d85970b3a 0x8ac66d8da4873b 0xe761ce859b045a 0x61e2968187127d) (w 0x1dec1f9c5cf0f09 0xba44b68b388847 0x1d2633a88d30cb6 0x237e24c8b6d1355))))) (q (q (q (q (w 0x9d42bc83c518bd 0x293c5d88144878b 0x11224b6c44b08a6 0x1c2a467c3f9119e) (w 0x15fc5be87770b3a 0x25740bb8075015e 0x1dec03483c50456 0x368a5d8c7850b9e)) (q (w 0x2ec445d859d17b2 0x1a44b684fd078a 0x1e142e7877b073a 0x26ac46b8cda878b) (w 0x16744f08ab70932 0x1dec4b680790b32 0x1e141e28c5f0b9e 0x62c2a987829763))) (q (q (w 0x123c159834b0aba 0x26ac2e182bd0dca 0x278455b87010932 0x1dec1ce84f30b72) (w 0x1e141e28c5f0b9e 0x19c2247c5990b3a 0x248a2a9c7490d5e 0x170e3bd87791356)) (q (w 0xfd43b585530eed 0x1dbc2e785c301ce 0x30c3c283c518be 0x276c6d1455387b2) (w 0x2ec41e28c5f1202 0x173c03b8b7c8b87 0xe742e185930f0a 0x170c2c98d1509e2)))) (q (q (q (w 0x1e142e7877b073a 0x194463484f0873b 0x173c3bd820b04be 0x1e141e28c5f0ede) (w 0x319a2c9c39d0116 0x170e357894f0cea 0x336c15a8553091d 0x1dda247c593057a)) (q (w 0x26ac2e183f5086a 0xf641ce808b0b9e 0x123c55b859d0b32 0x164c3c283c518be) (w 0xb94339891509c6 0x317c2e7877b091e 0x1dec4b68785078a 0x336a1cec7850b9e))) (q (q (w 0x36b44dc82bd056a 0xfdc03c8c5d1356 0x345426c8aeb073a 0x114c52781450146) (w 0x1caa1e2c4230896 0x2df448644239736 0xf141ce878719b6 0x28413680770ef6)) (q (w 0x317c2bc82751b5a 0x269c2bc43f387e6 0x29bc62f827507e6 0xe761e2839d0f0e) (w 0x95c3f387dd0549 0x229c0fc82330256 0x133c4808af50cbe 0x13c36a43c5858a)))))))) (q (q (q (q (q (q (q (w 0x1b0434a839487e7 0x154e2e787fa891f 0x4ac0978beb0f75 0x213c5cf881c8b27) (w 0x1a562e7886e8b87 0x29ea372c4531615 0x1d2655288a90dd6 0x6cc20683311abd)) (q (w 0x2d4445d87cf0482 0x138c27383731202 0xa2c40b87bf149a 0xebc6af477788ca) (w 0x9040d9840d0662 0x2d4445d87cf1166 0x205c3df89010476 0x1da4232828b09b2))) (q (q (w 0x1da63bb87688477 0x22cc24d83b10d05 0x245461a8c1d09e2 0xa1c5a84777914a) (w 0x173c429428783e6 0x1da643787690f07 0x1da43ec81f514f1 0x48408b8d8c92db)) (q (w 0x1da43ec88610f7e 0x1da24b6c5cd12da 0x114c41c49db8236 0x1e1c3178806949b) (w 0xc01e8b131896 0x105c35186a710da 0x205c3df884707ce 0x127c1ec87d910c2)))) (q (q (q (w 0x10dc21980970802 0xc1c35685eb0d4a 0x214c27184990752 0x1a964b688a5122a) (w 0x293e3b4896d1851 0x293c423835b1749 0x138c35288390632 0x229448a885310c6)) (q (w 0x1da44b683a9074e 0x2e92352c86f0796 0x29343b488630632 0xea41d3885306b6) (w 0x1212526c3cb12da 0x29344238a4f1856 0x1da41d3834b0d4a 0x21bc1e588a50d6e))) (q (q (w 0x1da45ee8c208d4b 0x1a9401688a50bd6 0x26cc69c86c2949b 0x205c3df82bd05a2) (w 0x272a527c7d910c2 0x18c036806f146e 0x201c52784cb04ea 0x46c3c380c51876)) (q (w 0x1da44298a4d108e 0x17343ec88170472 0x22a404588610f7e 0x1a9401681030186) (w 0x18e45285eb12da 0x25b4429844b1615 0x24543b480631842 0xb440124063914a))))) (q (q (q (q (w 0x327c5a585f300fe 0x30342ef85d30d06 0xe5c1948011075e 0x3140f88049079e) (w 0x17242048080804b 0x361c1d7823d05b2 0x125424c84f109de 0x32442380250696)) (q (w 0x7cc06189db0f0e 0x1242a182390206 0x258c33580631052 0x173430785eb0d32) (w 0x1efc4528a8d0b1a 0x2cc3ec8861102e 0x1743b4896d10a6 0x12644c18396804b))) (q (q (w 0x18e24b84930696 0x218440b87bf1b15 0x963ec80250e8e 0x1da2036c10f0f0d) (w 0x1fe01287a5022a 0x1e943b482d900d9 0x7d44604025804a 0x943ec807f0e8e)) (q (w 0x2404307840a804b 0x12c44528adb1a62 0x229c14d825e80db 0x1fe2e6865b011e) (w 0x206012807302c1 0x2edc1d6830717a5 0x238c04580251166 0x136404f80ad1072)))) (q (q (q (w 0x2f1c60f8846818b 0x3144148c7f09e2 0x204056883911c6 0xac2040c4d9013e) (w 0x7a40f7807316c2 0x22a433580c3005a 0x22c012858d114e 0x46c0198746818b)) (q (w 0xffc59788e307b6 0x1d241a58569155a 0x136443087bf074e 0x22a400d802d10da) (w 0x2bfc202832f075a 0x229c42380c90f0e 0x1bcc1ed8b0682c3 0x5844148045186a))) (q (q (w 0x101457f849f065e 0x21b443087bf108e 0x22a400d858d0d82 0xcc1dc4161914e) (w 0x1a0c31185e10d3a 0x172419785690812 0xaf427884ef0aa2 0x27ac4d484990696)) (q (w 0x58463f8a1d0716 0x218c43088170f7e 0x1c4062818b10da 0x1bac2c6870f00ea) (w 0x22a400d802d154a 0x2043d2808b114e 0xcc03986f08067 0x1a544294033804a)))))) (q (q (q (q (q (w 0xa0413040338066 0x3161458b6e8103 0x9d413e89c70fe1 0x201c16280251202) (w 0x27c08287a482c3 0xfc38943db8116 0x97441482350432 0x2540168af118da)) (q (w 0x205c3df88a70206 0x10162e6865b11a6 0x102667989271875 0x25722f9c4591ab1) (w 0x2dbc4034623848a 0x1a5613e802519ba 0x114c41c80df0f4d 0x1a961718d228d3b))) (q (q (w 0x127c3c3869d108d 0x13bc24c88b31a62 0x1fc44c980688d3b 0x2d4413a8025148a) (w 0x19ac5b888070066 0xcc41eb40338b1a 0xc1c1c683a48de3 0x22e21d2c34b075a)) (q (w 0x6cc197845b0482 0x223417287cf0b6e 0x1c4e2c6866b1266 0x2ad45b783510c0d) (w 0x1a5413e809510da 0x1d2601188170f7e 0x1a40b0815d16ed 0x22a41ed87490fe2)))) (q (q (q (w 0x1e9411d839b0206 0x94028804d1052 0x2a9448c858d0cd6 0xf6e01688a50bd6) (w 0x19e4340845b09e1 0x7dc1db83b50262 0x163433586a90f96 0x1da60ae80688e93)) (q (w 0x148c595840510d1 0x44432287a502ea 0x1e1c40382bd0366 0x23dc55a8b6f05ca) (w 0x5043b487f104fa 0x19540e883db03d6 0x940f789331496 0x1d1c2c6866b0d52))) (q (q (w 0x218434e80330e92 0x25da1edc7bf102e 0x2cac2a88103003a 0x23dc13080950b7e) (w 0x5d40b487a50b6e 0xaf40d986450222 0x2dbc1728787100e 0x1a5413e886d156a)) (q (w 0x74443088170f7e 0x24cc32a888d004a 0x22942f58aa50dd6 0x1d1c2c6866b0d52) (w 0x2845bb8160880b 0x14441480690476 0x10143f8876903d6 0x1d243a383db074a))))) (q (q (q (q (w 0x9443088170f7e 0x9601981ef0d3a 0xce0f585270751 0x1e0a0b0c31b1225) (w 0x309a012c86f004a 0xa6c54141c5838a 0xaca11dc8a71202 0x5740f38c19038a)) (q (w 0x6a40508a68838b 0xe9622c8bb68353 0x2b721edca470b31 0x82c60c4405859e) (w 0x1a562e787668a4f 0x240234ec275138d 0x2c445ff47479906 0x30cc15047838072))) (q (q (w 0x84c32d85ed0cc2 0x1e964fe80248f0f 0x126e24d849d12c9 0x92247c48f09c1) (w 0x2b7c12144e18dee 0x2d0a37bc213054e 0xe43ef47a7972a 0x22cc3cc47bf8e66)) (q (w 0xe6634d83988fb3 0x1a6e3b380930fdd 0x9223f8c08f0d29 0x166c01242498a2a) (w 0x17d62fa80248b37 0x7a2403c5970049 0x106c34b481798e2 0x20e6026810c9053)))) (q (q (q (w 0x92423cbbb0049 0x1a5c3e24853959a 0x8b43d885971212 0x218668a84e28b2f) (w 0x218e40288dd1181 0x342440d8b1f0fe9 0x21b60db862090d3 0xf84437c59f1575)) (q (w 0x34416282a29173 0x244e16d8c0291c7 0x16ae5a285ab155d 0x5c410982771ad1) (w 0x25b60ff8bee924f 0x228e1d988a317fd 0x924c1c9cd104d 0xfd401249819302))) (q (q (w 0x87e10f802487eb 0x92112c2250049 0x13f401245998b32 0x8b6116802489fb) (w 0x92281c5830a05 0xfbc01243eb87d6 0xfee1fd802487df 0x921fcc3f90049)) (q (w 0x160c11742298452 0x8ae1158024845f 0x92470c8e10049 0x160c28049a99492) (w 0x273654980248a03 0x924edcb050049 0x2d1401249fd94fe 0x29265a08024948f))))))) (q (q (q (q (q (q (w 0x9244ac8950049 0x24240124a4d9552 0x293e5a380249213 0x92438c8710049) (w 0x2b1c01246ff8dfe 0x29ee5d6802494f3 0x9218bc3170049 0x1f140124a7f961e)) (q (w 0x1e2e3c580248f8b 0x92549c583167d 0x2f2c0124aa997ee 0x16562ca8024958f) (w 0x3002566c583180d 0x2b140124adf8b06 0x236646c8024958b 0x92582cb630049))) (q (q (w 0x2b840124b0798b2 0x2a3e547802495c3 0x921a0c3410049 0x1b4c012433d867a) (w 0x2c2e62480248da7 0x922bfc57f0049 0x235c01248ad915a 0x29b62c18a6c91af)) (q (w 0x92587c583164d 0x2f40124aaf955e 0x2c466828024817b 0x92589cb790049) (w 0x20ac0124ad395a6 0x1ec63d880249057 0x924e0c9c10049 0x26dc01248c99192)))) (q (q (q (w 0x88e1118024936f 0x2cda519ca330049 0x5bc0124b278b06 0x2a06540802482df) (w 0x924ffc9ff0049 0x160c6954b2b96fe 0x3b60768024965f 0x92084c1090049)) (q (w 0x25bc01243c98792 0x1d3e3a7802492df 0x924aac9550049 0x243c0124b379686) (w 0x2afe55f8024921f 0x920e0c1c10049 0x233c0124b3f9822 0x2d065ca8024919f))) (q (q (w 0x92417c583105d 0x160c6ad46f98df2 0x2d166c180249687 0x92388c7110049) (w 0x5dc0124b479af2 0x2a7654e802482ef 0x922c1c58317cd 0x2f840124b619b56)) (q (w 0xf6e1ed802496c7 0x924c3c9870049 0x165c01247a78f4e 0x962d580248b2f) (w 0x1b522d5c8dd1009 0xf642344b7980a6 0x31ac2e44b7f888a 0x129c5cf4b958b3a))))) (q (q (q (q (w 0x2e961fa8364973f 0x22dc5d6c2bd1a45 0x1c7c18384e89763 0x2094016848d0892) (w 0x4344bd88a50d32 0x210c28180e3015a 0x674110813f10e6 0x21ce5d881a310b6)) (q (w 0x1f412880f505bd 0x67443982b51777 0x21ce5d880e3015a 0x2eb603d8bad0569) (w 0x2eea439c0e310e6 0x8b43e283f9033a 0x38c0568873108e 0x3d4128808890e7))) (q (q (w 0x111403e80bb083a 0x3d613e843a8177 0x279a05dc0bb0569 0x23dc13e86510cd6) (w 0x140c296814103ca 0x123405d820b045a 0x21cc2a3897b175a 0x2ee07180ad021a)) (q (w 0x1f3a20ec0e31759 0x14d4222844b04fa 0x2ee05680bb083a 0x9d40f28d250561) (w 0x2d467d822716ee 0x38c05d80ad021a 0xac60728a1e8177 0x138c0f789110d95)))) (q (q (q (w 0x320c5a8441d92e6 0x2a9427a8b3a8877 0x2446229883a90e7 0x3ea4b9c2c50b8d) (w 0x9041214087810e 0x17342f6821107a2 0xf46686844481f7 0x287e3fd8a6709e1)) (q (w 0x1d9c3f7827b128d 0x2cee1098c7294cf 0x2eb63b7844b15b5 0x33925d8c18b04c9) (w 0x12c42024bbb85fa 0x1fbc1e685809797 0x26442e381ef0ace 0xf36239853505b2))) (q (q (w 0x11ce2258c8314dd 0x16d45d687e5079a 0x1634380870f0b3e 0xf3622587e90ede) (w 0x6d42e34bad823a 0x320a0dac59f0cce 0x2eb62258a6f175a 0x325a3b6cce90ed9)) (q (w 0x33c0818bd3803e 0x13c4194849b0ba6 0x17ac3b680971166 0x16625ecc8a50d6e) (w 0x82c2cc4bdd80ee 0x2f9e641817297c3 0x2e6a5f5cc8316dd 0x2fc42c04bef9906)))))) (q (q (q (q (q (w 0x1441e583a70066 0xe561f683948067 0x58a1f6c27d05c9 0x22420b1c133033a) (w 0x54c12e4bf184fa 0x1cc369415384be 0x1fa45fbc4e10f62 0x2ee44be87c09803)) (q (w 0x1f7c1e48937005a 0x106c182835b06be 0x2a3c2cc8307067e 0x1c403b878d0892) (w 0xd2c06188d701ca 0xfd43f488c90926 0xf262ce8be0867f 0x1f6c16789e50546))) (q (q (w 0x22c52b84bf0ede 0x30c05a878d0202 0x1b2c2f688d307ea 0x1fa452987e509c6) (w 0x106e19f84990896 0x2faa3e0c0b50f19 0x1f6c20d8a5b112e 0x138c365867507ea)) (q (w 0x112c3f48a530fca 0x2f9a20dc33f0932 0x1d4408081050036 0xdfc36988970116) (w 0x1f743d487e70916 0x1b2c30288d30cea 0x1fa452987e509c6 0x1e3419f84990896)))) (q (q (q (w 0xdfe20d8a7b016a 0xfd436d8d9f09fd 0x106e1bf8a8f1802 0x10c4271845d0b89) (w 0x1f9c2c686c10e1e 0x151c19f84990fba 0x21c427e8323064e 0x300405187510836)) (q (w 0x2a3c03985990b3a 0xc8e31483f506fe 0x234c53e861d0f19 0x12642e489e50e32) (w 0x29ac3f28a8f0116 0xc745b3876f059e 0xdfc4388c0109fe 0x1be2193c33f0fd2))) (q (q (w 0xfd43ed83270b3a 0x31fc191837f151e 0x106c1bf8a8f0646 0x5b44a681028647) (w 0x179c2f086a1007e 0xc9e04b868312ca 0x191c27383730952 0x1f743d487e7034e)) (q (w 0xcfe191814508fe 0x276c29a82ff158d 0xf64557859d0b6a 0x1b144a7888d0866) (w 0x13f44af833f0d82 0x13641c58323028a 0x191c1d78326867f 0x1ea43f3895f1af6))))) (w 0xc8c0a2847f0fba 0xc9e452891509b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(9,3033037474736217297269997036726999103628779534),(10,8892371075658583056529),(11,534850550051423518200377278608),(12,109962371203209),(18,8671010171515831754866),(19,8892389092256384262289),(24,1288072927291629590),(25,596757828733772546724802691217),(26,1360178899908419626),(37,193138595101796550231355113478),(45,72846193301957050977468559),(47,1008923428546789520),(48,1053944579802652841),(49,66196436950019579625201678),(51,1425454),(52,15436537953),(53,62871780364736984255660168),(54,247617326743442170384931332122),(63,2250768520160596975641),(64,1396146123604959254),(67,8117414168678488031372),(77,10256632915856673923083),(78,14462634693044667080710),(90,12215115830),(93,118210050777247),(94,995410978652020850),(96,8043613682685285965914),(98,21475319833),(109,11438062316066543353906),(118,102816619053134),(120,896303953507817708089764036648),(122,63228093063197),(125,4243233067197262110767),(128,157232243359766),(129,157232243359758),(130,157232243326990),(132,842273745968218226),(133,131953946189999),(152,14905419600110310195234),(162,1753174),(168,13873572903073956429896),(169,767611684168065468537604784168),(170,10847144912192706764806),(176,1085494517682487497),(177,8486344547104082747565),(178,120410684514446),(181,1612345298024603689),(182,846853145309220565352855535686),(183,120960977199218),(185,3568508561317665567577733999289327069268459530),(187,1040432130981847154),(188,1058448728514699406),(190,15637995687),(193,128104850071694),(194,1040455772025569454),(195,1080990919330046118),(196,72846340961464289745772680),(203,10994520702001000833034),(204,262473513392673069347169959946),(205,10994736881380184383498),(211,193520556802135),(212,8633913997743868960919),(216,1378133375638200343),(218,63140662524504949302568670600498741276),(222,1026919682966642856),(224,842273747243212914),(225,1058470170803470504),(226,69823841746828046554751146),(227,129206173704365),(228,8043708243432174264408),(229,8744765601171123798112),(230,1040418382992457758),(231,1585320401323024457),(236,1080993118353318063),(241,129207784546474),(253,15052993577442286829634),(254,1058442131310518414),(256,788222854663643278),(259,103916131229846),(260,15906595021),(263,1396179110094872614),(266,1378133375436881971),(267,1378164161762459699),(268,1378164162030895155),(271,100617462112370),(273,68915708536074926610923634),(274,12148170866),(276,102816619585650),(277,12282388594),(278,12550824050),(279,837769598330101875),(284,1072086299601816100144589037582),(285,265743168031678486),(286,208928684867637),(287,7718404188),(289,63779392602162),(291,103916131229862),(292,134702188298408),(294,203417369329699),(306,58830449360938),(307,846816880043695580120248672326),(308,1035949424760234190),(309,10551947481162623344671),(323,3154452505),(328,12416630936),(329,175925618925585),(338,17780452848009836217045239751548067866),(339,517946396431958042),(341,1080983769818849307),(344,8523422703179806269590),(348,846779546229489707),(358,1711431637256331309),(369,1842027227269890082),(381,14794739153262386675778),(388,4243233072146943696927),(391,193520556793944),(394,12027736546106405347334),(395,120960977182834),(401,986406528108871734),(402,70730646931632093518160014),(403,298117595672081081404293622579439318851607),(411,96768768688143),(413,1504253408134668358),(414,986406529921523826),(415,2620652018125691231710272003025531599417761815),(416,1049459124130234482),(417,119861063303371),(418,8670996655769617293516),(422,127008761258150),(425,1020092818874275429120720756765),(426,199018785882147),(427,8892398125847945208020),(428,12175328519691929477130),(434,1053962723422486682),(435,193520556761168),(443,26391433527334),(446,113813212414094),(450,8744783628215493673102),(451,86446239810705904330072086),(452,132501755133982),(458,827016792731173939707174797382),(459,1504246261309063182),(460,1945599024791339022),(461,1504245711217672206),(462,1277980),(466,47833453633558),(469,265739867886166038),(477,100066161819678),(479,1026937277300465809),(480,1026944424327389391),(482,6715096760428079038481),(484,115456573587507),(486,977381185167450166),(487,12322780866295170981919),(488,972895729294295190),(489,8892344068353730928655),(490,12282405017),(491,31738066224962816346259490),(493,7748465774756885626994),(497,1522266157846528083),(498,1522279351986061395),(499,1522279352254496851),(501,118211795902578),(502,21475328055),(503,120410819158130),(505,69823878766430176404488337),(506,120410953375858),(508,14430134386),(509,14698569842),(510,1080990919330291919),(514,63228093095965),(516,265739867886166030),(517,3166841946426044148030950735741819418986127386),(519,2028471240184721324206693374050310),(523,1058466322915647630),(526,433321934195562145398305284122),(529,702640710465478684),(531,927828394320977935),(534,11142315338119445266446),(535,355817359065563153),(536,193520556802128),(537,1540279456911474758),(538,1540279456911474710),(539,1540279456911376406),(540,1540278906820018198),(541,12215058480),(544,109411771653782901061181479),(545,8412683686993852940441),(550,123314123386405015691821122),(555,3691380761),(564,50583642456090),(566,100066161811486),(569,119309226672243),(570,72544183235002225621434415),(571,123159866687693),(572,123159866687640),(573,8597218666330316988586),(576,517972787932479526),(577,12765664863547799822362),(578,1558296054712582170),(579,1558295504352788506),(582,1035946125889749142),(583,29319845722925073020043334),(589,117269494288334069109948482),(603,837756952401887248),(604,270246216292581401),(610,63778184716348),(611,12987435655186334097495),(612,12765628834750780792858),(613,53330340937759),(614,12618090910408166268998),(615,483376),(616,71032804631086303169601739),(617,10551929466763308425241),(618,963870386419859479),(619,53332488454175),(621,12322888959833724805134),(623,1693410641006223415),(624,1017933926738837618),(625,193520556802136),(626,463901001343385614),(627,193520556769360),(628,100954161428869262558674958),(629,68917073739274662092333259),(630,1396172513025007638),(631,6510313552),(632,6510313560),(635,194620672491619),(636,194621209362531),(637,8855477611151066710158),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(659,1040432681274695731),(669,1621353597059530792),(673,43433863667734),(674,131957033337000),(681,132503634182202),(694,1819514179955556396),(695,1085496717511073962),(697,130307833036972),(698,131957301805228),(700,85772107980828),(701,67707778953249512037220502),(702,1085494518957351078),(703,16375799922),(705,67707889642668919230169110),(710,413),(712,70730646931632093517963423),(713,1630431714076123171),(714,1099002568590942322),(715,15168135282),(716,134154512908402),(717,124258908258418),(725,131953878859837),(726,16443408564),(728,8892357580805170086086),(734,14161477815),(737,70730425516595134570651674),(738,7707602883516972952303497768403010),(742,432),(745,1751936541212622854),(746,1035945575932575886),(747,1769950939722104838),(748,1787965338231586822),(749,14315123789751604543522),(750,282280554242613596177798856738),(751,1823994135250550790),(752,1842008533760032774),(753,15089887040847405711394),(754,463901001410535438),(755,123615100291544634567647238),(756,69823878784448976383066262),(757,3514655),(758,3547451),(759,3984911101120263831612),(760,526977238139502632),(761,1540278906014588953),(762,124256894992498),(763,3514641),(766,247616118444883924500302872582),(767,3318039),(769,3514649),(770,3547417),(771,222849156487367541195838406662),(772,3318043),(773,8634058129426230091926),(774,3416349),(775,3514653),(776,3547421),(777,3121439),(781,69822218379288214724108314),(783,14499591230488700059682),(784,32947139636544433371283490),(785,8523229028602338467990),(786,963869287847886934),(787,3187043),(788,12214599734),(789,3186983),(791,990912328639144093),(793,3186987),(794,127008023109787),(796,3350827),(797,203417369329714),(798,1080990919330029743),(799,303),(800,1035946125621125294),(801,3547439),(802,247603725700719154157431570448),(803,193520556695625),(804,3186995),(807,3350835),(808,3383607),(809,1008885487811043375),(810,3449143),(811,12349530278),(813,3547447),(814,123157516910649),(815,32989308665882),(816,11437499272096421175334),(817,125908511481958),(818,8486511180284925698087),(819,208914927550524),(820,16443482301),(824,12617969311018801094687),(826,3547457),(827,3187015),(828,14942313113000029519938),(829,3285329),(830,2028478672963555933725056765018140),(831,3318091),(832,14942313105852063088706),(833,15052993570294320398402),(834,3318099),(836,252563344724350999822212349958),(837,3318109),(838,12618009843415447429145),(840,1035948325248549047),(841,1040434330542137503),(842,15100739608),(843,16443408573),(844,3514703),(845,1080963976328306711),(846,127005875363897),(847,1288077325875011610),(848,3187027),(850,1842027226867236898),(852,2621493),(853,170436316160055),(854,3514711),(856,436896997912944662),(857,1292583126337929242),(858,837753099548024890),(859,3514715),(861,1044962122311065775),(862,14942313108601580388418),(863,8670987630975357657242),(865,14315123789751940145186),(867,8265105198912805240857),(868,72544072590563283458965672),(870,175925820325917),(872,8892123336992314859576),(873,8412701704137785655410),(874,8523422700980246069390),(875,1288072926217846801),(876,11585073225236054728730),(878,123155772080189),(882,193520556761117),(883,3416427),(884,1053962173465280654),(885,3481963),(886,130307833036989),(887,175933739196472),(888,31738066265495212992593954),(889,481935743771099215),(890,827009236169709322316370542671),(891,66499000275189672045895722),(893,3449203),(895,16376414322),(897,16443408569),(898,259998541189180248672323338274),(901,522470889263652920),(902,8855477611153751400598),(904,124259244089458),(905,17281992426349122688205223648863518754),(906,102816753819802),(907,194071050813500),(909,10551974489564368805902),(910,67705675592014666150641694),(911,1085494518957334697),(912,14430150809),(913,1288079525166702614),(914,4243215057748501389391),(915,963870386016690230),(920,1085494518957662409),(925,120409074098346),(931,12215058492),(932,30226724523543886010007569),(935,1040449725315604594),(940,282280554095039643588458012712),(946,747786511497275891038583717902),(948,100617059360865),(950,517963990832963606),(955,123314123386406114666496025),(961,827030392408698227366784393233),(963,1072109273214080734491128037431),(965,134153036587122),(978,1058472919313989746),(979,581901642342917683977958031474),(984,15167873138),(991,7600878292668978028559),(992,12214255646),(993,63227824668728),(994,103366643630194),(995,1085468127255675049),(996,117570471193471488694116358),(997,21475172369),(998,8412692696942356586638),(999,6980042808),(1000,2066283061724846432270),(1001,131957033410728),(1002,1103513866007642316),(1003,125904752975896),(1004,1008893183855820830),(1008,109412029908202684592807978),(1016,1013393482733314071),(1019,1008923976758140986),(1027,134155586650226),(1035,96218677100604),(1044,16443449533),(1045,8412701704139731845234),(1047,1666451723256750181),(1048,1085463728604979342),(1049,71032804604059206840533146),(1052,788217356300238993),(1059,102815746965618),(1065,1035946125620854898),(1072,1585382527622455388),(1073,131953878859824),(1076,8043708259918338580506),(1078,32947139636544433706827810),(1079,7718322258),(1081,517973337956999210),(1082,1035915336006549520),(1083,3383583),(1084,2629919),(1085,14315123792500383612962),(1086,118761685926041),(1087,1035951069798907993),(1088,3088695),(1089,131956428963929),(1090,1558298803491651610),(1091,12617998487),(1092,247724369865023502),(1093,102816283074587),(1094,3449209),(1095,1085496716705767594),(1096,63778654224440),(1097,8264979067335235330075),(1098,1058473471284658290),(1099,1026940026482163865),(1100,3383599),(1101,3088737),(1102,15100985398),(1103,522470888995160120),(1104,1040451924875927702),(1105,3579082724898160951313),(1106,428),(1107,2080587798),(1108,2080555022),(1109,131956428472408),(1110,1058472919582457970),(1111,1058466873409683663),(1112,12550840477),(1113,6510280784),(1114,62266542610603328636444694),(1115,12617998506),(1116,63228496011351),(1117,7785349176),(1118,3481959),(1119,123159664853081),(1120,491568),(1121,91812912316438),(1122,8670996655768945770638),(1123,120960977658043),(1124,990912328974811250),(1125,8892339564757392293904),(1126,8412692695292820635790),(1127,1040449723704721522),(1128,1080966175754780699),(1129,3547423),(1130,1058448728514674830),(1131,120960977428594),(1132,846779546565165170),(1133,1080983767806124125),(1134,131951864815675),(1135,123158859579485),(1136,103366643671154),(1137,1414180314733232159),(1138,932341891634348191),(1139,1085496717980688557),(1140,120960977617055),(1141,1288079525166702606),(1142,100066161795102),(1143,100954161410918086504693774),(1144,11142315338119512449038),(1145,34458075451054643992690728),(1146,968374535870169230),(1147,170427993702438),(1148,32039412254177977467748358),(1149,31738066224962816346284066),(1150,264949393987766175309473579014),(1151,175925820252177),(1152,491576),(1153,3579064710499651502097),(1154,2629947),(1155,32439351525418),(1156,124259109585010),(1157,270242368001851406),(1158,517967289636290620),(1159,1053960524197716082),(1160,1008926169338945623),(1161,8375673092609590755485),(1162,3514721),(1163,2892097),(1164,3481935),(1165,522470889196322864),(1166,63228025896989),(1167,1058472916629209118),(1168,3383643),(1169,3579082731499056414746),(1170,3416379),(1171,52174531574135881641439197620817240110),(1172,86322065391674),(1173,522467590057222173),(1174,3959816221),(1175,8412728729038447321295),(1176,1040449725382910154),(1177,420),(1178,3481903),(1180,206715971477560),(1181,1441238752646594590),(1182,176478126571607),(1183,1080990919329906854),(1184,481918149437308975),(1185,8670811983992618975386),(1186,176479401607224),(1187,517946396499173398),(1188,1630427866859126826),(1189,3449175),(1191,3383639),(1192,53332219985949),(1193,3209985700644520189978),(1194,8523287577596651708530),(1195,72544035498893655778123818),(1196,3959832618),(1197,96218407903247),(1198,1040432131183337622),(1199,1008923976489705526),(1200,134702725243050),(1201,3416445),(1202,14315123807345938333762),(1203,67705675483925524502741022),(1204,11437373169657520209951),(1205,8670987641972487307438),(1206,1085496714558021798),(1207,15369388146),(1208,8486322008206566809616),(1209,208914994790459),(1210,986391133402873998),(1211,19949416053143706691256326),(1212,120411020517526),(1213,932341340804694166),(1214,1053944579131490446),(1215,103366643630131),(1216,1062978720179241074),(1217,1080977169930641423),(1218,3416411),(1219,1058472920119394418),(1220,3948040130970779901969),(1221,1085494517078286505),(1222,7674777888649368551568),(1223,1040432130981970062),(1224,393245),(1225,1040432681274695830),(1226,8633787858466026315806),(1227,15100788766),(1228,8634112177563386011744),(1229,282280555681626286357427617864),(1230,8265123215508995563547),(1231,927827294809759832),(1232,118761685950614),(1233,1012721393541574235948121702410),(1234,102816686727318),(1235,102816686727321),(1236,986406529451376754),(1237,123159933321309),(1238,129206173802669),(1239,100615985512590),(1240,3383667),(1241,103366643867802),(1242,121508719919276),(1243,846779546565058674),(1244,63777848918072),(1245,63777848885277),(1246,846779544954421390),(1247,810742502202261534),(1248,103366643654770),(1249,3039543),(1250,594282251772298576948570202283),(1251,127005942538415),(1252,102815008759950),(1253,1053945129088696474),(1254,1017933926604423282),(1255,30239724085265),(1256,14316114608058978811921),(1257,12322861933837510909966),(1258,2028481148842970340620963707944994),(1259,1693416687716180024),(1260,1693417238075727897),(1261,124259042738290),(1262,3416435),(1263,968389381022015641),(1264,522470889263661112),(1265,120410080772283),(1266,522470889263661116),(1267,175934411194424),(1268,1040455773166624934),(1269,8412701699742960402574),(1270,990912328639144095),(1271,1085492868750647503),(1272,8523413693780991590574),(1273,1058470171944542378),(1274,1040455773099507878),(1275,1062978719844098255),(1276,13208332681418425950255),(1277,6309308941347003523098),(1278,842273746773524594),(1279,1058473471284396146),(1280,175925551816721),(1281,117570471175457090184601610),(1282,255045873673483133110347685898),(1283,3652689537967054733318),(1284,1044962121573064870),(1285,1058448728581857422),(1286,981872140209569820),(1287,128658095923411),(1288,120406858768467),(1289,120410617757855),(1290,120410953302203),(1291,1080965627676819609),(1292,247611886577249404253492232223),(1293,127008760971335),(1294,120960977617083),(1295,8265123232005696979002),(1296,118208171557006),(1297,4026982425),(1298,96218677321870),(1299,837765749569536142),(1300,842269349196808334),(1301,986391134678106271),(1302,1080987069696835665),(1303,1008893738108059706),(1304,14316114608058240720930),(1305,15532671977602480005158),(1306,7626473243893440432978681079103554),(1307,1058466323049865370),(1308,131951059410991),(1309,131953073455153),(1310,69519064483545852848431127),(1311,1396207697464320022),(1312,1080990366620311591),(1313,972895730905194646),(1314,450608),(1315,8671010171515966210162),(1316,8892389116448459006066),(1317,3449191),(1318,101167351980146),(1319,1062978720179503218),(1320,981868288160776281),(1321,8412728729038447386839),(1322,1966304),(1323,8412710711340798935190),(1324,118209782366374),(1325,120410617782426),(1326,8043600154838469697559),(1327,1026944424662982860),(1328,15101018170),(1329,12483035194),(1330,3579078226249758760989),(1331,8855256894083367919638),(1332,12416557208),(1333,1026944424931451080),(1334,13873032524998097395768),(1335,7718240312),(1336,8560329705972183711912),(1337,1085491219147604166),(1338,6510305367),(1339,1035928531555958934),(1340,69520134538887693346340978),(1341,120410080764018),(1343,8855495628300301713522),(1344,842273747041992818),(1345,30790016974870),(1346,517963990430081053),(1347,102264782405689),(1348,53332421509149),(1349,53332219920413),(1350,416),(1351,986407080079573106),(1352,163425616602537183590800769030),(1353,79172689879056),(1354,1058466322915647686),(1355,6715263390866586460175),(1356,1526756559844098054),(1357,127007620407462),(1358,124257364795506),(1359,124807925784691),(1360,8043708259925788049435),(1361,1711431636585504828),(1362,424),(1363,846849518089030855946956030024),(1364,1017916332539568242),(1365,100615380738099),(1366,53332421525578),(1367,1099007517198532722),(1368,1053963273782280396),(1369,122407096840658888262115334),(1370,21475295261),(1371,63777580482616),(1372,986391685037965471),(1373,63779392733266),(1374,1040449725517127830),(1375,124259243876466),(1376,8892389116998953074861),(1377,1058448728716075162),(1378,1099002566443196530),(1380,1085494518957400233),(1381,1693417237471961161),(1382,16107085939),(1383,1414189110826254383),(1384,50031738740758),(1385,68917073721255864999002226),(1386,522470889196552252),(1387,1630397080533745738),(1388,1080990362124509283),(1389,6510280733),(1390,7718273084),(1391,810742502201925747),(1392,6567554351181762887706),(1393,118211594469559),(1394,517972787932512298),(1395,53332488609809),(1396,7600842272125008134288),(1397,14497276083),(1398,436899197472956447),(1399,32947139645564276338409478),(1400,3288653839),(1401,53332421484570),(1402,32989308600346),(1403,1612345298024587305),(1404,8560329705974331457736),(1405,188022327369750),(1406,34456821090474779031453702),(1407,6510305368),(1408,119857237205085),(1409,1080993118353596618),(1410,842274297670320242),(1411,1098993770350174322),(1412,252227419736555537),(1413,1058466321506164850),(1414,8707921672962785788108),(1415,8265123215510271164476),(1416,8486344547653704138866),(1417,124259512279154),(1418,32947139672586426409041964),(1419,12987435652987310841948),(1420,102266795671609),(1421,213862125977699),(1422,1585399020431089756),(1423,50031738871839),(1424,175925820301337),(1425,120402764980251),(1426,118761684885527),(1427,113257550340174),(1428,1558295504352436253),(1429,846779546565034098),(1430,916177787583101432530488442964),(1431,7018293144695921463842028973703194),(1432,127558852821031),(1433,1630361895557636173),(1434,1085496717980950733),(1435,990912329042026610),(1436,1288077325875011598),(1437,4243233054552609906714),(1438,118761685827735),(1439,129208119681138),(1440,8671010171516301705330),(1441,8375664083211111284851),(1442,1058448728514576498),(1443,968391028141899890),(1444,972895730301067417),(1445,14905419600110645796898),(1446,67133518563449852033142546417290903586),(1447,120960977617053),(1448,458800),(1449,7748434238013682426006),(1450,129207382008015),(1451,932346290217803935),(1452,846820507706706249576388157522),(1453,16107618361),(1454,10552519497145680912406),(1455,128657021952174),(1456,15168397426),(1457,100616455315570),(1458,16617317571325240029249762260622311458),(1459,1026942225773822109),(1460,123323420558933362301591618),(1461,1085496717980852429),(1462,14765744330),(1463,21475319864),(1464,21475319856),(1465,8634112154473641828406),(1466,12987489725870190493793),(1467,102816619479190),(1468,69823878766430177478303894),(1469,8670987648019868377263),(1470,1008921775722152029),(1471,7969961796231957798938),(1472,986391685037899935),(1473,102816485294234),(1474,1085496717980590253),(1475,14942159963120948469775),(1476,1080993118353580239),(1477,1044962122311327951),(1478,1058466323519676623),(1479,120960977592525),(1480,981871586695684126),(1481,52174511276858908223245567086349860904),(1482,16442425404),(1483,16107618352),(1484,8412701696994047139994),(1485,3758481425),(1486,127008090284239),(1487,481935193209544730),(1488,819754099772031033),(1489,1040445877025063113),(1490,8634062633025789968498),(1491,96768432914478),(1492,1026942225639629000),(1493,127006881923177),(1494,1013429225384730678),(1495,1058460275534569670),(1496,94015425626186),(1497,70730683825120790760251596),(1498,10551947485560669921311),(1499,48384350666774),(1500,7600878300365559554063),(1501,123159866613912),(1502,129207314800733),(1503,203417369460818),(1504,3210102802481504575502),(1505,28723388447),(1506,1058449279075868826),(1507,53332220174353),(1508,72846451628415734097707150),(1509,63228428640285),(1510,13208386729564038815782),(1511,1630361895557537869),(1512,1044962122311000233),(1513,104576326557677773400432651),(1514,96768767614991),(1515,8670987648019868508330),(1516,19109680920556404770813436538367787039),(1517,1085494515534741673),(1518,134154512719986),(1519,69823878784447326914224270),(1521,8707921672960638042284),(1522,1062978718233125037),(1524,63228495937586),(1526,86871888076830),(1527,100065759059985),(1528,63778654224439),(1529,111829881547431942942285874),(1530,968375087236792473),(1531,1026944974553014386),(1532,65889777844154731103076358),(1533,21475319863),(1534,1540284404713799750),(1535,1288072926217814033),(1537,124806650757288),(1538,8597025012095827361942),(1540,129205234262191),(1541,8523382168583667310797),(1543,8265069173412978876431),(1545,1080993118353236138),(1546,120410617364555),(1547,118209849516210),(1548,1040432681274720431),(1549,69823878640316744065187990),(1550,123314123386405014953541657),(1553,8523364137141049614495),(1554,483384),(1555,8375664084311025746090),(1558,828762948495548566),(1559,927840490828922958),(1560,8043618172539943247899),(1562,1585320401255915597),(1563,1008908581313675322),(1564,7600878292671192621082),(1565,1288061931101593614),(1566,927841588997636144),(1567,8634112156672665083962),(1568,1035926881885814886),(1569,11437373169657520111647),(1570,411077715929231053555777641852316439298054),(1571,32947139713105627036581922),(1574,170976138706966),(1575,15975704609030874193934),(1576,1080977170870165519),(1577,7933045805483725889684),(1578,53332488675408),(1579,287),(1581,247607957051781782249547227151),(1584,111833681743350910123655184),(1585,981884780835176502),(1586,34456821090472030252384262),(1589,381),(1591,842272098311438490),(1592,1450044),(1594,1589833896957722674),(1595,175925551767569),(1596,113260167282749),(1597,32947139713105627372126242),(1598,1825612478804273427332050008104975),(1600,1040455772025577647),(1601,12215058489),(1602,8523413672888123048078),(1603,517964540790104090),(1604,1008892088639234076),(1605,15827824379233628250182),(1606,10552618574133829296142),(1607,32039965665507388009037830),(1608,1085492866602901649),(1609,15369650290),(1610,1441251945980854319),(1611,12765664862997775466522),(1612,981863890114289680),(1613,16107405373),(1614,1080983767805583387),(1615,123314123386407213708361757),(1616,1080967276608700474),(1617,127005942538409),(1618,123616354638624696366809105),(1619,3357676757270472679438),(1620,25233760344),(1621,47832447049742),(1622,8043744286519219970071),(1623,175937967849528),(1624,247617327739620402908436430882),(1625,11806979151805337927736),(1626,8043618185727237677083),(1627,16949685320931284633034605010952142854),(1628,13208332681419566997542),(1629,2028404384168011874736454016098319),(1630,113261912113209),(1631,539769061058762446553242501160),(1632,72538648572195291275821096),(1633,1053962166686457949),(1634,108203104088588605979025455),(1635,1080992565912002603),(1636,7600896314764337471503),(1637,131953476337832),(1638,1080990368231252039),(1639,927825092632322126),(1640,981883686357368922),(1641,11806925115755695177784),(1642,11843201539279130247199),(1643,837753100084912186),(1644,927827291655610446),(1645,12483526717),(1646,1441281085925613624),(1647,13208337187768711700553),(1648,8670987648569691291822),(1649,1040450275608486038),(1651,1540278906819698713),(1652,343),(1653,8265109735504090431638),(1654,1013423176124317724),(1655,981897974974750798),(1656,1080987070233772121),(1657,1414162721943052317),(1658,1414224295265525810),(1659,8265105214309727010905),(1660,131956429471833),(1661,118210050850999),(1662,47834259308566),(1663,47832447049754),(1664,120411020517559),(1665,2080587790),(1667,1035946124346056878),(1668,43433863667738),(1669,963137299869344482792659181591),(1670,116010759012502),(1671,1966177),(1672,103910358843423),(1673,8301998703555718029335),(1674,115458788040793),(1675,131952066830360),(1676,282280554353321082217820389410),(1677,118210050842790),(1678,1058448729051619482),(1679,131951932612632),(1680,63777580441625),(1681,491575),(1682,1548344),(1683,123155436535866),(1684,6510305360),(1686,7018293144695921571928420030791706),(1687,1058448728514576535),(1689,50031738830877),(1690,463919145969901590),(1691,6789226010846232305690),(1693,50031738740750),(1694,247725469376651278),(1695,842273747780182166),(1696,6510313559),(1697,1085492866602901679),(1698,596756014607177867081553363110),(1699,8080367511959618904086),(1700,131953073455164),(1701,175937967849520),(1702,1008926173902381086),(1703,10133692442),(1704,1450040),(1705,1062978719843836079),(1706,8412557572458243481754),(1707,8523413693231168676015),(1710,1540347076943732806),(1712,12618036865563303231567),(1713,117279825469321911720181794),(1714,846820506821127387566534443087),(1715,1504280895925338182),(1717,86871619608606),(1718,968374537144442910),(1719,32438747373585),(1720,481918149437284378),(1721,15975961310911032188942),(1722,175937968062524),(1723,711652309981650974),(1725,6510272592),(1726,16617236411973846406574649498386112518),(1727,1085496716705767622),(1728,14905446625006609326090),(1730,7342448203917374709791),(1732,806229552631603247),(1733,3689646078158121984017),(1735,126454307012669),(1736,203417369460786),(1737,1080950781651574799),(1738,131953073455160),(1739,97318255058982),(1740,1932092624492707862),(1741,409860005442084886),(1742,238048227221521),(1743,129207314800791),(1744,391858252256043039),(1745,12483526712),(1747,53332488708156),(1748,93468958605373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c0d384011ac1 0x1364191814512be 0xc9e45289150d5a 0x1faa1bfc27516dd) (w 0x18a43ed833f064e 0x9245c28184864f 0xc141f78909155e 0x5fc3f78b350a7a)) (q (w 0x1fac27e87a5112a 0x1fa41938307061a 0x11ca124c323028a 0x542193c7e9112e) (w 0x223451a433f8dc2 0x24cc45983730952 0x1f9c28b859f09e2 0x2eb43f2844b0fba))) (q (q (w 0xf742068aba87df 0x10361988cde87bb 0x8cc38282cd0429 0x29bc326858b0b6a) (w 0xf7420686810b3e 0x1ea43f387eb16e6 0x22cc27883730fba 0x22345d687e50896)) (q (w 0x258c49986fb1496 0x28d2206c7ed151a 0x1f743f384a90b3e 0xdcc5d687e50896) (w 0x11ce1f08aa68837 0x1f9c33c859f067d 0x112c631433f8fba 0x1032245cbad0fca)))) (q (q (q (w 0xecc3ef83ef068a 0x51423c811b0e66 0x122c1e687e9064e 0x2eb43f2844b1166) (w 0x2cb427a841a864f 0x16d419882fb0d46 0xda43f388b3111a 0x12a449986fb0fba)) (q (w 0x1f9457f859f09e2 0xc9c23b84250896 0x2cd43f743cd975a 0x2cb427983cd0fda) (w 0x16d419882fb0d46 0x1f8c254888d0df6 0x2bfc27889331166 0x112c23b859f084a))) (q (q (w 0x2eb43f287dd0fce 0x1cca193c32706d2 0x60c09f43698236 0xc042888af88307) (w 0xf361408a6e8603 0x167c53782570485 0x1d443ad83e10eda 0x19ac377878687df)) (q (w 0x1036162858d0b9a 0xc0220dc8d50a05 0x273c39f43018a1e 0x313a23cc75d0fca) (w 0x140c4fa448b8116 0x22dc0f289bc8c3b 0x38c5c1462981c6 0x14c64281ea8db7))))) (q (q (q (q (w 0x19ac1f646ef8a06 0x26f413082bd0ca2 0x320c3778141016a 0x434697808b1392) (w 0x1946349805301c6 0x1742349c1a30c39 0x2e0c4a18d430226 0xc044fa850301c6)) (q (w 0x194434981e70ca2 0xc0436d813e8d27 0x1944349815903ca 0x24044e48c828603) (w 0x18a446a4693857a 0x1bbe50d8bb68db7 0x140c0a289c9117e 0x41c15a46f98db6))) (q (q (w 0x1bbc3938a830416 0x1be408b81451906 0x34b2083c6db0a06 0x43406180e7148a) (w 0x41a377ca8d130a 0x1b6c0a286ef0116 0x1a4c31481eb03de 0x355a083c3010ca2)) (q (w 0xc04083815d0836 0xfb2083c0670ca2 0x14e42db441b927a 0x1946089839c8c53) (w 0x772349c5cf10bd 0x144428780491662 0x1bbe32d85cc8db7 0x18ba37cc2751a6d)))) (q (q (q (w 0x143c4fb47878976 0x1f5c3ce48718a26 0x1bbc12f89690126 0x2e8467b89510efe) (w 0x25bc10586931096 0x4f409d85950c4a 0x145456287e9026e 0x10dc31246ef8a1e)) (q (w 0x9b43b0808b0152 0x4dc53782750516 0x24cc4a5813b027a 0x112c6808cf68c4b) (w 0x4ec09b813d0c4a 0x14ac034479d8d26 0x1444287879d060e 0x1bbc11386931096))) (q (q (w 0xf5c36888728f3b 0x2d440c582d703de 0x16dc4f382e50d52 0x29bc446866b08c2) (w 0x212c3db89330b1a 0x354c42d86ef0d26 0x1bbc56f85130a1e 0x1e7409b813d1742)) (q (w 0xe5441046d18276 0x70c4388d970696 0xc1c240885b0ac2 0x33dc130808b088e) (w 0x52c32a89190896 0x31044998aa514de 0x2e84368806714e2 0x1a4c28985110a1e)))))) (q (q (q (q (q (w 0x4dc377879d0fd2 0x212a0e1c13d0276 0x16041d6869309de 0x20fc24f85111aa2) (w 0x144c349884b0386 0x4f409b82551742 0x1a442543958276 0xe543f486bb0d26)) (q (w 0x26fa1cac5110a1e 0x208408783d70db6 0x1d84331877f0b6e 0xb6416b82d3111a) (w 0x190c2328cf708c2 0x17345378add1266 0x4ec09e81370f6e 0x215c349884b093e))) (q (q (w 0xdd4277466380ce 0xb4c44685b70e0a 0x8fc499845b05ae 0x2b7c3318a6f15ba) (w 0x20fc24f88110f6e 0x4dc349884b0386 0x70e1ca813d0276 0x2e8414589a70ec1)) (q (w 0x9d409d813d026e 0x8b44b741c38386 0x1ec64941c38386 0x1a43f4439592de) (w 0x126428b86f70cc7 0xb14262883f15ba 0x198a368c6931096 0x216c27a858b0426)))) (q (q (q (w 0x1bec368818b0ac2 0x143c1ca8adf1266 0x1ffc349884b0a26 0x4f409d81370386) (w 0x11845b246638a2e 0x189456e821108b6 0x82c0f981f1100e 0x1454287894106ee)) (q (w 0x212c40887b70a0a 0x216c0c882c50d26 0x144c0338be314e2 0x4ec09b81c30ffe) (w 0x14ac183852d0282 0x143c288866310ae 0x2e8420683948a0b 0x215c28286bb0fd2))) (q (q (w 0x1ffc288850f0cc6 0x4f409d81370386 0x344359413790be 0x28ec173413b8e46) (w 0x70e46888a6827b 0xe5639f8c990861 0x4dc21e846b1199 0xf3463187e4881b)) (q (w 0x4dc18243cd87de 0xfbe09b8896860b 0xf0221ec1370885 0x4dc52f43c1826e) (w 0x141609b8a468887 0x2d9a09fc137027d 0x4dc36a450f826e 0x144e09b89ea8a23))))) (q (q (q (q (w 0x1f3228ac1370bd1 0x4dc497452b826e 0x189609b89ee8bd3 0x295a331c1371751) (w 0x4dc60d4693826e 0x1b4609b86d28d67 0x16c2369c1371731 0x4dc56945b1826e)) (q (w 0x1b6e09b882a8dab 0x13aa377c1371065 0x4dc26844eb826e 0x88e09b822289a3) (w 0x29aa37bc1371921 0x4dc5e44761826e 0x6f609b81bc8eff 0x35121dfc137077d))) (q (q (w 0x4dc6aa479d826e 0x16e09b805a8f6f 0x350a1c2c1370709 0x4dc5ef47cd826e) (w 0x1fa609b88c48faf 0xfca3ffc1371681 0x4dc1a243f3826e 0x1e9e09b87a6868b)) (q (w 0x2de2012c1370049 0x4dc1584811826e 0x208609b8bf68563 0x60a415c13714a5) (w 0x24c0404137826e 0x60e1fd83648103 0x33f41ff8a9907cd 0x6c022830d1a6a)))) (q (q (q (w 0x2e21ffc8a9114e 0x20ce1b980b71afa 0x146c29a85310f3d 0x17cc3e78141060e) (w 0x196c3a582810102 0x35dc45286ad0b9a 0x9645a8451b8f2a 0xbbc1788bbe8a63)) (q (w 0xbbc178886e907f 0x19c0c882649097 0x215e3f982f105da 0xe6a408c0ad1021) (w 0x99434c818b066e 0xbc417682eb114a 0xcdc0f78a44866f 0xe6c0ea8a44866f))) (q (q (w 0xbac45282650d32 0xcdc03382f105da 0x2e7440543379012 0xacc688880e90b7) (w 0x62c3c8827d0b9e 0x217e17682f104ca 0x2034438caad101d 0x217c51588978b9e)) (q (w 0xbc417682650316 0x166242fc22d05de 0x114c42d48c58cd2 0x26c438085b90896) (w 0x203c13e859f107e 0x20fe42f83370b9e 0x203c406845314c9 0x43c08b80e50ee6))))))) (q (q (q (q (q (q (w 0x22c049897b0eaa 0x20fc42b87f305de 0x1b343b9485b866e 0x217e3f9810f04fa) (w 0x1d544be827b147d 0x1abc33a865b10be 0x151c029885b15f6 0x216e19b883f10ae)) (q (w 0x25a434f829b05c9 0x19d4469865b04fa 0x1e4404c8afb0d5e 0xa6e41f87f310b6) (w 0x302c0168ca71019 0xbb41f783bd06fa 0xdf65ce831f05de 0x185c1eb888d0b75))) (q (q (w 0x1c6c39b820d03ee 0xb40288d3d1112 0x215c28b82f30f5a 0x1d5413d8b9d0896) (w 0x1fcc14d880b06fa 0x492106c337107e 0x203c10683a90796 0x202c1be80fd063e)) (q (w 0xcdc41f87f30536 0x4942758a72824b 0x1d54047813b101a 0x1fcc17782ed06fa) (w 0x202c5ce831f107e 0x1e42092c3370536 0xa6c40581251022 0x49619b883f10ae)))) (q (q (q (w 0xb145b7892716e1 0x13f45b587fe8277 0xa6e5c685b0841b 0x1654182841f0f4d) (w 0xbce27e8a49166a 0xd845ce831f0535 0x27fc35588068537 0x137c2dc85350b3a)) (q (w 0x1abc4a7865b0e02 0x203c13e84530866 0x13f417782eb0b9e 0xcde40581251026) (w 0xbb419b82f3112d 0x21bc092881305de 0x2a3a092c2ef05e2 0x1d54556880d0146))) (q (q (w 0xbbc176844b08ca 0x1cda178c5cf101e 0x160424786f70766 0x15742ab88091706) (w 0x26a451b833d13b6 0x126428784bd0682 0xbb4175862f01c2 0x30943f9433787ea)) (q (w 0xbb4556880d066e 0xbc44a8877305de 0x2032178c5cf101e 0xbc427f8aad1042) (w 0x173c40782ef05da 0x114c6748432866f 0x9f442583371016 0xbbc17585cf101e))))) (q (q (q (q (w 0x2ff2092c815024a 0x27c2175c2ef05d6 0x1cc4c3433789fa 0x205219ec97b00ea) (w 0xa2c17843418b9e 0x2cdc1af83ef0eaa 0x1a42178c8c9102a 0xdf648780af119e)) (q (w 0xbc609287dd05e2 0x123e092837d0fb9 0x16742b782c313f5 0x1a4c06187f30ee6) (w 0x3a406f848f0b32 0x126411580af0db6 0x205409287dd05e2 0x15c45f2412587ea))) (q (q (w 0x15943e38c0285e3 0x33a417542f185e2 0xd0440781251016 0xbae10181ea824b) (w 0x21c21a0c49f09ad 0x203417782ed0b9e 0x2fc14a4125824a 0x496092881485db)) (q (w 0x1d408080c3146d 0x212c09242ef8116 0x16ec13a8992824b 0x28242258535015e) (w 0x412247c15d173a 0x19d446982e912b6 0x1346268893089d7 0xea22abc0e91a39)))) (q (q (q (w 0xd8c3ea856103ca 0xbf417f8a7f0dfe 0x5fc2e785450fa6 0x13f40c287a5112a) (w 0x8ac09c85f482ff 0x57427e8a9d034a 0x24222a2c7a502fe 0x1f5437f456f8456)) (q (w 0x15144c081e306ae 0x13f444a817f0ade 0xc1418d836282ff 0x5fc27e81e3115a) (w 0x7a409986c886af 0xe8c2e785751826 0x22b44c0822b06c6 0x242417f817f03c6))) (q (q (w 0xc121abc4fd06ae 0x15be18d854586ba 0x15d628283f90641 0x13f42b78b0d05fa) (w 0x2f422b7ca4f02fe 0x27140d2813f026e 0xe8c116822b044a 0xc0c4848b0d0b9e)) (q (w 0x13f4527856f05fe 0x29fa09bc35702fe 0x156c18181a58b9e 0x5fa2b7c357026e) (w 0x6920bfc56f0aea 0xd5c09b855b05fa 0x15d609a85ac834b 0x7944b58a9d02be)))))) (q (q (q (q (q (w 0xe1427e86ff060a 0x4dc2ad81a502fe 0x24fa09bc56f06ae 0x2dac09b86ff0aea) (w 0x15bc0d2830502fe 0x33c081413789fa 0x564175415f807e 0x696489822282ff)) (q (w 0xb92079c0f311b1 0x2012175c10110f2 0x168c1eb43578216 0x178a1c2c5bb0b72) (w 0x14522adc1f103e6 0x15be32083f7015e 0x9a61f482690925 0x4fa2bac4890d25))) (q (q (w 0x68c0bc8a291706 0x16561b089a882f3 0x105626084150d25 0x33aa260c46509e1) (w 0x10d22d6c4450832 0x6c57e45f58bfa 0x1a7c59c82631886 0x18be09288d30cb6)) (q (w 0x190615e89c10db9 0xd265ce83491715 0x27c4355c0af1141 0x35c0888ae88d93) (w 0x128442246f78156 0x1c4428246ff89e2 0x35d2282c4fd07f2 0x8e2388c58d0cd6)))) (q (q (q (w 0x77409485310fce 0x24d42e685430092 0x174a39bc125154a 0x1d5609280470082) (w 0x1dce0c582991941 0x8d4361875503be 0x2d6c12e8a450416 0x21743de87ef1482)) (q (w 0x24d44998655104e 0x1d5638882bd154a 0x1dce10582bd0ee5 0x46424288db10a1) (w 0x4442d58975108a 0x242e9801f0036 0x219c027877309ca 0x22c54689851b2a))) (q (q (w 0x1b0c5208b5b04c2 0x24cc32a80db046a 0x744522885d0e22 0x1dce09287bd0fde) (w 0x2e1c0ef80210205 0x2d2c3b987a31406 0x36c13082350d86 0x291432a89350bd6)) (q (w 0x24cc55288a50e22 0x1ef442e81d11482 0x36e0928b5b0fde 0xfbc1df8baf141d) (w 0x1d9c671831f0826 0x23c0a28abd0e1a 0x1fbc4548b390116 0x176a386c8a50bd6))))) (q (q (q (q (w 0x98412e8a03046a 0x7cc38681d7007a 0x291432a81f11472 0x1ef442e89330e22) (w 0x49406d8b5b0fde 0x1c36045851081b7 0x75c3174773828a 0x22a42e68b510086)) (q (w 0x47c3a2462f8132 0x6c00686888f23 0x22a44538cfd08a2 0x114609283e10eda) (w 0x14dc28f832b0b69 0x4bc65c87b88a6f 0x1be448046898252 0x115622a84e68df3))) (q (q (w 0x1e9625882cf1219 0xec40af8a030935 0x229445984f10bd6 0x15cc2c047a7824a) (w 0x2ec22b9c1330406 0x2c4c5ad47ad89ea 0xc4c57181448fa7 0x174c4e84313860e)) (q (w 0x195c0a085250626 0x6545ad81250b7a 0x20143e984f504ca 0x24cc525858d0cd6) (w 0x21743de890104ea 0x1a6c08b8a2c832b 0x97a189c82709b6 0x68450b47d3989a)))) (q (q (q (w 0x89c07485bd0576 0xb740d088b68fab 0x260c51d81da8fbb 0x184c2e547f380ce) (w 0x184e3d18c9b0206 0x3bc11e837b0c41 0x326c3de861306f7 0x5c430a89630c1a)) (q (w 0x19ac6a58785156a 0x6dc3d1810310ee 0x21dc3358d4b0c26 0x15b2309c7a30206) (w 0xdbc00f81bb0bbe 0x121407785cb0012 0x248430689630202 0x129c335866d10ee))) (q (q (w 0x2bbc24241bb824a 0x1c3c1bd436f894e 0xdbc35c89210c22 0xdc447c436f894e) (w 0x184449080ef090a 0xdbc2e587190e1e 0x124021803d094e 0x7bc505806703e2)) (q (w 0x6ec55a8d4b02e2 0x326c2538613005a 0x1e143d185470f7a 0x16ac48040ef908a) (w 0x17ac0ea8c3a86df 0x1e8c452886315ea 0xdc62d58785100a 0x37c07280e90186)))))))) (q (q (q (q (q (q (q (w 0x1b5c413437b80ce 0x7f40e3874506c2 0x21dc61d802d03d2 0x4fc366819f0cd6) (w 0x9cc13a824f02f6 0x13fc2cc837b04da 0x1dc03880c31626 0x3a440287a300f2)) (q (w 0x67e06f80e50f0a 0x6b40b88cbb1875 0xdbc43185eb0422 0x2294453865f15ea) (w 0x20143d1885d0f7a 0x71e09285ab0f0a 0x3a407280c3033e 0x9fc330419f81be))) (q (q (w 0x742e985db028e 0xb1c4538c3b012a 0xa9c2f586550596 0x84c45289330cbe) (w 0x1e8c061885d0f7a 0x1e14074880501ca 0x67c3f7886701be 0xe0c20b41e9824a)) (q (w 0x214c27f8345115e 0x1dc03884e1151e 0x33fc41b41fd80f2 0x30c01681fd04ff) (w 0x67c3f780e50f46 0x1e8c0618d0303d2 0x95c32f419f81ca 0x16ac40288a706de)))) (q (q (q (w 0x30c1bd895d0fde 0x1e8c074807700e2 0x37e07280df033e 0xb9c17281711725) (w 0x272a0cfc6750bda 0x220c4f041e98216 0x2646a341fd90a2 0x2d6c61242a78f46)) (q (w 0xb145ca42c7900a 0x20141fd822b0b32 0xb1c06f84930932 0x15740f442cb87f6) (w 0x19a44e043459502 0x8b406f85990926 0x296c26183fb0596 0xb2c1168599083e))) (q (q (w 0xdee1fd80df0926 0x1e1c3c28b5b1375 0x125c1a2849906f6 0x124c2cd85990b3a) (w 0x37c1fd82cb045a 0xd16371853a8597 0x22ca1bdc11b0f09 0x197a1c8cbb70722)) (q (w 0x107e40285ab11a2 0x1a6426d811d1459 0x13864138867114a 0x1386270815d144d) (w 0x13846658a171859 0x46c3a280570072 0x209c039820b083e 0x8763d1821d106e))))) (q (q (q (q (w 0x24946b98cf306f5 0x19c6288a8d0b9a 0x201410587a3043a 0x21445168062843b) (w 0x43408b8115005a 0x1ec03980df043a 0x18c413421d904e 0x4344288a2d005a)) (q (w 0xe42044063822e 0x20143c280630f46 0x2752031c745104e 0x1ac445181f703f2) (w 0x26401c82c51216 0x43c08e87a310a2 0x21743de874500c6 0x1fbc413880501be))) (q (q (w 0xeac3c24063824a 0x1e8c105811b06f7 0x18c08a87a30132 0x201403d80730416) (w 0xb2c11782310fde 0x1d12031c837043a 0x8764288cf1178e 0x8be4288cf109c5)) (q (w 0x8bc25d84050f09 0x1b0440284930932 0xb2c03d80df0b1a 0x1454348406380c6) (w 0xeae06f807b00e6 0x37c03185150919 0x124a031c07b00e6 0x1cc20fca5b0d26)))) (q (q (q (w 0x1912270c07b01be 0x2dbc5b8819502d6 0x21743de85a50b7e 0x22f4402858d0cd6) (w 0x13d455286eb0a9a 0x27742c5816b8596 0x13d45468cc7031e 0x2014105886715ca)) (q (w 0xb2c51b850310d6 0x37c03d84970696 0x264c0ae8186832b 0x19c6638958830f) (w 0x153651b8805030e 0x21ac40282c51281 0x214467c82a68adb 0x1e8a153c8370976))) (q (q (w 0x2014153837b86f6 0x1fbc3d180990926 0x19c4bd88370a9a 0x1cc10581950ada) (w 0x37c0318a370a06 0x18e27082cb00f6 0x278467c83190879 0x1e1c287885103fa)) (q (w 0x296c16580f50f0a 0x9f450e849901be 0x89c3f782cb159a 0x1e120cac07b00c6) (w 0x3dc08188a91a16 0x23046b18b4b170e 0x8f442e87bd057a 0x12642c6866b0e1e)))))) (q (q (q (q (q (w 0x314465541fd824a 0x3d43c242a78f46 0x2f1407b87ef0932 0x1e8c13d8d1681eb) (w 0xaf40fe813d1202 0x19ac03387ef116e 0x3d445285eb0b1a 0xd941138a1d0596)) (q (w 0x37c03d8063032a 0x45408c822e81eb 0x245449a87f3054e 0x68c03388a5154a) (w 0x287424c80f50316 0x6541b282270fde 0x20dc03180df00f6 0x96c21c40f589c2))) (q (q (w 0x7941a641fd8902 0xc1c67c83c10752 0xfc43388439060a 0xd6c41b809907b2) (w 0xf042188850887b 0xc6c54a84e1875a 0xb3c2f68cf48a9b 0x1e1410486fd0ac6)) (q (w 0x13cc36983050b1e 0xb2c4028ce10a9a 0x12241f883d90932 0x16fc2a8420981be) (w 0x5245038023059f 0x10b42c781b30286 0x24d437589dd11e2 0x2a94546824301f6)))) (q (q (q (w 0x21ac6638b3b1282 0x1224289802d0412 0x201410980df07b2 0x6122a6c0670596) (w 0xe8c1658a370a06 0x7a22b1c0df092e 0x10b4402856d844e 0xe8c2b185330282)) (q (w 0x21ac24b8067005a 0x28dc55289350a06 0x17222b1c2cb01be 0x12f466d8acf0b0a) (w 0xd225ec8050932 0xc143eb834d1476 0x1c3c49a8925097a 0x16345528a8d04ca))) (q (q (w 0x296c0338563198e 0x21ac24b834b0926 0x28dc2b682cb0a06 0x23440e3403581be) (w 0xb140b585c8838f 0x1c3c1328cc7031e 0x1264433858d09ea 0x37c51b850310d6)) (q (w 0x25f20b5c8050596 0x12f6640815d0746 0x124c2b6816b006a 0x28dc28184970696) (w 0x237201ac2cb01be 0x3154428416b8a1e 0xc6c1d483ad0782 0x12642b1816b05fe))))) (q (q (q (q (w 0x20dc40280df0926 0xd2c167416b8d92 0xf642a68243092a 0x2a9436086eb02d6) (w 0x140c66389410b1a 0x201410980df10d6 0x31d20b5c0670596 0x33841ec820909e6)) (q (w 0x37c0b58b55146e 0x5ae16588050426 0x144a104c52f10cd 0xd1c10442cf8912) (w 0x98c1d484f50282 0x277432a83070b1e 0x264546893319fa 0x1e8c1fb883707b2))) (q (q (w 0x140c435807512f6 0x82616580df0fd2 0x61c43384f517d1 0x1d41ec82090fde) (w 0x37c3f4850310d6 0xfc41ad83050596 0x62c14c88168413 0x61c1ab886715ca)) (q (w 0x1fa4281886b00ea 0x8241a582cb01be 0x33e42734187805a 0xeb41e086c110a2) (w 0xc6c21e83a9129e 0xaec0c58ae510ce 0x61c3f78213100a 0xd2c1ad83050412)))) (q (q (q (w 0x1e8c03d83f107ee 0x140c435807512f6 0xb2c06f802d0fd2 0x37c01682cf092a) (w 0x13d45668aba830f 0x2e24435420990ce 0xb2c4ae85010412 0x82603a807b07b2)) (q (w 0x1fbc04c81871151 0x37c4bd87a30412 0x61e1fb883700ea 0x37c02a87e916bd) (w 0x61c6a44055830e 0x1ec02a8ab9057a 0x1fa46c28a9480ab 0x25d2104c3d916be))) (q (q (w 0x2d0c5814299809e 0x1cec5aa81bf1996 0x7a44d9820706c2 0x1ec03a82cb01be) (w 0xa6410487a283d3 0xfc403a80df077e 0x1fbc0c383f7106e 0x219a02ac05503d2)) (q (w 0x61c033816b0bca 0x5946c941e980aa 0x8260c38067005a 0x21ac14cc63f11e1) (w 0x245c27042cf80ce 0x14a413a8a950526 0x12643f7827304da 0x33845aa81e90a02))))))) (q (q (q (q (q (q (w 0xfc403a8a39059e 0x20140c3806700f6 0x8243a282cb00aa 0x40c04b87c883d3) (w 0x20143de87a3020a 0x82609288a50bd6 0xdda167c04f02c9 0x2a9449a842d18b6)) (q (w 0x8243614347824a 0x9bc13a8b5103ae 0xb3c3d183470282 0x1ec03a885d0f7a) (w 0x331c0f483f7106e 0x19c1ec886b01f6 0xb2c02a8187100a 0x5ac56c858e81f7))) (q (q (w 0x277407d87ef0426 0x61c1ec886b151a 0x3ee1658055100a 0xc6c36988d10c25) (w 0xb402785010932 0x1fa46708b55152a 0xefc07d854706c2 0xfc40c3805503d2)) (q (w 0xd402ac2cb01be 0x1fbc1098958806b 0xb2c0338cc7006a 0x201406f8055146e) (w 0x22c461897c81f7 0x15451b897b00a6 0x201410980fb01be 0x249454640fb8596)))) (q (q (q (w 0x98c00588a882d7 0x176c3e489330caa 0x21743de827904ee 0x251c09288050f46) (w 0x28dc435818f0426 0x5ac15182a1100a 0x3ec16582130116 0x201406f8055058a)) (q (w 0x9ec047894682d7 0x5ac03e80850ece 0x3ec3d188050596 0x71c06f805500c6) (w 0x1fba031c2cb01f6 0x1c4201ac063006a 0x15b415a8063857a 0xd406f8055146e))) (q (q (w 0x3d415a4035832a 0x62c4ab405581be 0x37c28a856f0576 0x3ee0e88035104e) (w 0x134c3b3808518dd 0x1f412880fb106e 0x1543d185430116 0xd441388a50bd6)) (q (w 0x45404440fb81be 0x94421080f900b2 0x1f64f6807d12ea 0x27c3f78a230ecd) (w 0xaf407d807d0156 0x74406f803500aa 0x19c561836480fb 0x1f606f803500fa))))) (q (q (q (q (w 0x134c3f787d50ecd 0x22942f58837054e 0x2b0c03387a3104e 0x37c01a807d07ee) (w 0x1541038c8c8113 0x1f41fb883700ea 0x31443d188a50bd6 0x31ba07cc03500ce)) (q (w 0x154207dc13905ba 0x19141c9856b035a 0x2ad44548bff02e2 0x3e43c28d4b03a2) (w 0x3ec665823105b6 0x19ac02a885d0f7a 0x2a9437585eb0b1a 0x1fbc04c843910d6))) (q (q (w 0xf643d180890ada 0x1ab403e83f7106e 0x37c01a8827114a 0x1d140ac820081f3) (w 0x22a45ff8067005a 0x22942f58827054e 0x333407c87a30132 0x15b43f780990872)) (q (w 0x20dc1ec87a30112 0x2294356807d07ee 0x872044c0df006a 0x3e6088810f0226) (w 0x219c666831319f9 0xb2c02c810b0602 0x1a641fb883707b2 0x5940168035114a)))) (q (q (q (w 0x22451581bf00fa 0xa1c66040fb80aa 0x12ac0f882830652 0xb9422a83af0866) (w 0x2144678822f03b6 0x45408c80670ece 0x3e43c280fb1072 0x594515802d0316)) (q (w 0x1b0435689350112 0x16344528aa50cd6 0xf6403a83f7106e 0xd441380df00fa) (w 0x15607a8055057a 0x34d203ec11d038d 0x226413886708b2 0x9d4275870914d9))) (q (q (w 0x20dc048815d1832 0xd404440fb8ece 0x1e8c3b388370122 0x2442a1806701f6) (w 0xb2c01a88270ece 0x1f441b80f50f46 0xdea03ec2cb00aa 0x22602a8805023a)) (q (w 0x47c3a280391a79 0x70c3f78213104e 0x84c04c80890ece 0x201401a807d0fde) (w 0x20dc3d182cb00aa 0xdfc60b407d94aa 0x1634335807d01ea 0x299a044c055100a)))))) (q (q (q (q (q (w 0x1fbc3d18767011e 0x314c04281c681f7 0x201406f808901f6 0xfdc07a82cb00aa) (w 0x45c52a407d80fa 0xdba044c07d010b 0x305c4ae82750dee 0x15401a83ab0d22)) (q (w 0x330207ac07d0156 0x12ac25781f10762 0x2144117892d08aa 0x1bdc14381190f0a) (w 0xd4413806700b2 0x2ac06f810d0d82 0x1634335807d1642 0x2243b38055100a))) (q (q (w 0x125a07dc0f5106e 0x271c477834b0b7a 0x1a6401a836f04ea 0x4340168055114a) (w 0x37c07d80f5106e 0x115209cc07d0156 0x4e40898851145a 0x3d441b80fb1072)) (q (w 0x1f401a80df0156 0x2243b3858d0d82 0x3ee22586f481eb 0x22c34d8bc7106e) (w 0x299c3a28851145a 0x1a6441381110226 0x28e422b4139914a 0x1b3409c878482cb)))) (q (q (q (w 0x1d9c07a87ef04f6 0x37c2c6866b0112 0xb2c02a8805006a 0x5745b1403580fa) (w 0x1f613d829280ab 0x32c3668aab0cbd 0xa5c3c285ab0113 0x313a06fc58d0cd6)) (q (w 0x43451d8067005a 0x37c06b811112f6 0x3d601a88450b9a 0x1e1409cc27b0d99) (w 0x3d43f7858d0cd6 0x5920b5c0850ece 0x35c4bd80670222 0x1d9c07a87ef02d6))) (q (q (w 0x7bc47240f5810a 0x1d1403e82e900ce 0x9843c281410222 0x2143b3827b0272) (w 0x196c2c6866b0116 0x3d405587ef0b9a 0x2c84652877680fb 0x1d14428845718ee)) (q (w 0x163433581110226 0x2143b3885d0f7a 0x1f44138035108a 0x3e441340f5824a) (w 0x3ec45940f980fa 0x4440898a2d10a2 0x2ac452869901f2 0x209c06b80f50fde))))) (q (q (q (q (w 0x2ac06f407d80fa 0x37e01a884500fa 0x1d9c2c6866b0271 0x1fbc03e8785010a) (w 0xb54660407d81be 0x117423183af05a2 0x13c427782871446 0x164088878511b6)) (q (w 0xd40428767104e 0x19c05680e3021a 0x37e03e88050176 0x1d9c06f804f02c9) (w 0x38c0868851010a 0x201405d8067015a 0xae40ef40df80fa 0x17344808643057a))) (q (q (w 0x346c13a814101eb 0x37c3f7822719f6 0x2ec0868067005a 0x1f440280e3015a) (w 0xd457f884481bf 0x21406f8cf110a2 0xd5c08c813c81bf 0x1634511866b0fde)) (q (w 0x1f404287671936 0x1f606f811301be 0x1112042c2bd1445 0x20dc05183f908de) (w 0xfb443c8b3881bf 0x332c127859881f3 0x20dc0bd8a6907f2 0x22c048826d04e6)))) (q (q (q (w 0x1d9c115807d0f46 0x37404287c481f7 0x3ec58480668273 0x4f603e87a30216) (w 0x1f43d180fb114d 0x9d4148813d0556 0x47403e87a3006a 0x9b209ec11f0e8a)) (q (w 0x1e8c01a82ab1a9e 0x4f6115813d00fa 0xaf40c5842f00cd 0x2cac540810b01da) (w 0x47c3a2813d01ba 0x1fbc09c8766827b 0x12e209cc11d027a 0x4e440282ab00fe))) (q (q (w 0x1d9c09e87ef04f6 0x1f43d18035023a 0xb144db880480ff 0xb1437c4139857a) (w 0x1e8c40282ab027b 0x1e420b2c03500fa 0x49442e87bd1b16 0x1e8c0b2810b00ce)) (q (w 0x2144bf416580fa 0x1f4a042c27b1506 0x5ae40282ab0426 0x9ec0b580dd0109) (w 0x1fbc08e87f10ece 0x1f43d1807f02ca 0x3274453407f806a 0xd403e87a300fe))))))))) (q (q (q (q (q (q (q (q (w 0x21142538b7e810b 0x26441b846f0116 0x1fc64e87850fe2 0x1f43d18085006a) (w 0x140c1fe8474810b 0x42c07780671a0e 0x1f401a87a3193a 0x3bc03e81c681df)) (q (w 0x3be03f80850fde 0x20dc1f08acd1255 0x1e8c3c2884501de 0x3be03e807f006a) (w 0x1fba0b2c09905d5 0xa2c25c82eb01f6 0xd43d18c9d0166 0x1fc64d807d01de))) (q (q (w 0x5ee1158ae081f7 0x5ec3f78b5b02c9 0x129c07d876701be 0x1e1464e80ef1936) (w 0x1e8c01a884500fe 0x4e464d407f80fa 0x3ee03f8a5481bf 0xd442280df0681)) (q (w 0x1fc428807d0f46 0x37c13f87ee81bf 0x214206fc07d0f46 0xd4422807f093e) (w 0x4e403f88aa8273 0x112c43e88828273 0x37c1fc807f0272 0x37e09288fc80ff)))) (q (q (q (w 0x1af209cc12506a5 0x4942ec4165824a 0xe092800282f7 0x17820c3c1250bbd) (w 0x4944d14195824a 0x70e09282fa837f 0x25920e3c1250d01 0x49434141e9824a)) (q (w 0x82609285d28403 0x19f210ec1250bad 0x494559422f824a 0x9e609285e684df) (w 0x281213fc12512ed 0x4943824293824a 0xa8e0928b148543 0x3112153c1250cf1))) (q (q (w 0x4940fd42b9824a 0xb2e0928b8683f7 0x1f22167c1251405 0x49464f42d1824a) (w 0xbee092860685ab 0x3192180c1250b89 0x49463e4313824a 0x8e609282388683)) (q (w 0x103a1a9c1251839 0x4941524357824a 0x5ce0928172854b 0x11321b7c1251431) (w 0x494025437b824a 0xdfe092840a8097 0x362a1c9c12516d1 0x49454843ab824a))))) (q (q (q (q (w 0x1b6092806c877f 0x1d221e0c1250e25 0x494658440b824a 0x1086092849a881f) (w 0x2f620dac1250369 0x4941ff442f824a 0x496092883287ff 0x2a0221ec49909e1)) (q (w 0xf2454140f381e6 0x222c48043c99176 0x115607e8c30889b 0x5e2057c0af119d) (w 0x3f445a445d81c6 0x8f611e8b4a88c7 0x76a23ac1f5099d 0x40c14ec2e7053a))) (q (q (w 0x17342f586750c86 0x23b44b34489914a 0x1fb45fd88028937 0x9040d983d68957) (w 0x1f3c2658b510762 0x124a120cd7b1176 0x8240f444af87ea 0xec0ed44b993ae)) (q (w 0x8e42e644d383ea 0x14be13a890089c3 0x8a6114888704d9 0x2a0c45285871b31) (w 0x24e14080931a42 0x153619483730bf9 0x9f42dc858704bd 0x57402888308ac7)))) (q (q (q (w 0xb5c14485da8adb 0x19ac35488c116a2 0x47c396456f8b1a 0xdc646883708b0b) (w 0x229a2cdc2090bb5 0x5aa12bc65f04ae 0x1dca2d5c27b011e 0x2014109816b12a6)) (q (w 0x284427145c58556 0x19cc4a78915086a 0x12741ab45cb8cd6 0x138c2738333000a) (w 0x180c48a80b9016e 0x97c3e9801b0cb2 0x492199c08f0fa2 0x138c2738005019e))) (q (q (w 0x245405c81010e36 0x1604786030bd6 0x33c24e85871245 0x192410481c30432) (w 0x104404185f90bf6 0x2e405b8339000e 0x12e41894007846e 0x33c005849d0662)) (q (w 0x40438d84e309ce 0x180430288770d96 0x16ec1308237000e 0x14383865913b2) (w 0x16232808f0666 0x1e16c806d1181 0xba2036c0ad0561 0x6240334083928a)))))) (q (q (q (q (q (w 0x2e63118992816f 0x49636c890507d9 0x13c20c4c3d70b6d 0x113408142378896) (w 0x17ac2988af104b2 0xdb42774259914a 0x229434c83af072e 0xcce33b81e88563)) (q (w 0x2d2c19cc9c700cd 0xdb6274884486af 0x11404ec21d0139 0xe5e0af88eb0e46) (w 0x7a2208c49f047d 0x57c16787a708b6 0x1912226c8a50bd6 0x23dc15f82c102d2))) (q (q (w 0x19a24ec3ed148a 0x9142cc44b99a12 0x1a543ae4245849e 0x13a610e8686849f) (w 0x1036288840d1739 0x1fea2c3c31d0609 0x2f7214cc84f0532 0x25f403345d387f2)) (q (w 0x7b40c081bc8baf 0x112c5ce418183d6 0x176605689a0837b 0x25ca028c05100cd) (w 0x178c10045df8b3e 0x179e05188528bc3 0x11222f6c20500cd 0x11a2295c4470a56)))) (q (q (q (w 0xd62234c8a7164a 0x11320bdc17b0d1e 0x16343608ad1186a 0x10dc19484e68bf3) (w 0x17ee25681fb06f6 0x1112301c0c31a8d 0x14ea302c3f7015a 0x1202303c1c70dc2)) (q (w 0x992005c00b001a 0x1d5a306c0210046 0x9bc5a5461199da 0x188e0ff80668c27) (w 0x19a0cec19d00cd 0xe44454463f9452 0x196616287c28723 0x13c445d85c11201))) (q (q (w 0x5e403346698516 0x69416e822282f3 0x252c2b18434834b 0x322a2b1c88d0caa) (w 0x40a217cbc3085e 0xdcc2fa46798c1a 0x1ab4194800d0036 0x2edc45388a909e2)) (q (w 0x20f42c1883b114a 0x15322c1c76d0f66 0x13c4459881f0f5e 0x22a400d800d0722) (w 0x22943568435114e 0x34d4356881d086e 0xe44426400d914a 0x19a006c00d1046))))) (q (q (q (q (w 0x19dc210443799ba 0x1ab4266832908e6 0x108645284f11166 0xec40b686a103d1) (w 0x252c48c833b0952 0x24cc55284f11166 0x11ce13a8d508677 0x1dba266c1870c61)) (q (w 0x224c41d454d8236 0x4c416089d08beb 0x41404b81870412 0x1b2c33a88d30f96) (w 0xecc48184e7019a 0x1ea43f387bf0e66 0x220433044e78fbe 0x2bfa330c5350b76))) (q (q (w 0x1a063fc867d8fee 0x652341c453061d 0x1144579837b012e 0x7fc0b1437b8842) (w 0x7fe1d5873882c7 0x4ea343c11b0e69 0x2a34492858d0cd6 0x1fb418487e28277)) (q (w 0x4ac09481de8613 0xdec5e98d3a8253 0x1adc3f287db196a 0x2a344ee824d114a) (w 0x11442fa468f87c2 0x93434780990d3e 0x2a342f589dd105e 0x1a3e0a283e1114a)))) (q (q (q (w 0x34b2349c3e11509 0x6044c9469b8d3e 0x1ac613e823a8303 0x257235cc2c31201) (w 0x6a60d486bd8456 0x5143ed895f09cd 0x11b6236878e89cf 0x1f7a364c717034d)) (q (w 0xe42124c0990492 0x114c00646d788a6 0x1b660f8819e801b 0x1bd626781910b9a) (w 0x60237cc20b04b9 0x12120c0c15d0172 0x1b321c7c4ef071e 0x9d46d146fd8516))) (q (q (w 0x22c01681808e0b 0x22942f588a70206 0x112c05483d08e0f 0x1a0424f8aff186e) (w 0x1c1c2fa815d01a2 0x1a7634e8b6e87a3 0x173433a83d10ff2 0x1f6c323844c87a3)) (q (w 0x229448a8c350ffa 0x62616b81888e13 0x167c3548b510c8e 0x32d43d58b1907da) (w 0x229448a85f501a2 0x163438085cd0cea 0x40c24f838e8e23 0x1f921c7c8a50bd6))))))) (q (q (q (q (q (q (w 0xe3c3fd871397f6 0x261428b87110e2f 0xf442e68675151a 0x1c6622587828e23) (w 0x12741c28cad0766 0x84c1f681b3128e 0x1f8c1b7827d0c8e 0x1ecc41e883b0ff2)) (q (w 0x17ac28b83d10e22 0x19d445289150d32 0x163438085cd0cb6 0x116c100436f83a2) (w 0x2bfc6d382e3070b 0x191c11c81f3093e 0x23ac2fa87fd186a 0x229448a85eb1a12))) (q (q (w 0xdbc03380490252 0x5521e8c5cd0c86 0x14ec2d082bf17e2 0x1b8c10086c30c5a) (w 0x3c0ca8209043a 0x441e7421d83e6 0x2d3433f818706b2 0x87421681df053e)) (q (w 0xa7406681f303e2 0x191c1588d09070e 0xf4441e883b0ff2 0xdbc03380490252) (w 0x1a6448a86750c86 0x22942e689dd0bd6 0xa7e1c58517151a 0x32041a685050641)))) (q (q (q (w 0x1fea15fc4fd02ba 0x14143fb43598e12 0x17d4068830f06df 0x1c5c14f88a5122a) (w 0x261414f838b057e 0xe1e2e68675151a 0x69c0e7899b0de5 0x127c18787fd1006)) (q (w 0x73e2fa80d1186a 0x1c1c1c7871306b1 0xe1c2c981cf114e 0x2a343738985053e) (w 0x173433a88a5122a 0x73c1b78afe870f 0x19c684826b0bea 0x22942f58915070e))) (q (q (w 0xa9c1ab41cf853e 0x1aa413a87e304d7 0x132c1f684d70c8e 0x133c16289150cea) (w 0x20ec3fc88a50b9a 0x73e0e787b3107a 0xf5a14fc1210e69 0x29bc2db82d708ce)) (q (w 0x1d4c543890116a2 0x167c2c687010f56 0x6663f3819886af 0x2d741b7c08b0c35) (w 0x173c0e7438788aa 0x238c13a8526839f 0x1c8c30a89251b36 0xf461628124871f))))) (q (q (q (q (w 0x344162836f071d 0x79c15f81a886df 0x6a6102815d138e 0x1d6c528828b0f85) (w 0x5740608656840b 0x6d407583868183 0x119c22f887712c6 0x2dbc55b866b0cda)) (q (w 0x3043ad82050516 0x5744b6859f058a 0x1c32060c7f9107a 0x9346474387805a) (w 0x5141f08c87192e 0xb401e80430a22 0x34ec35b89dd0116 0x3444528a8d15a2))) (q (q (w 0xdec46583a6871f 0xf8464b824d0696 0xdc2888145105e 0x2774045802d007a) (w 0x2a345688d3b130a 0x1d4a22fc0d10a2e 0x21a4033429f853e 0x73c07e8aa10e0e)) (q (w 0x2bfc24787f688cf 0x1c0438380d10bea 0x6e4151448f8b1a 0x2a8c197837508b6) (w 0x167c6948aff0822 0x123c033845f0ff6 0x119c0e78a8d12c6 0x13445ce41b98a8e)))) (q (q (q (w 0x1aa41ab4375878e 0x1c1c22a80d1023a 0xf1e2e686750a2e 0x1ab41d58ce7053d) (w 0xf1c033838f114a 0x2a344ee882f049a 0x6e41ba814507c2 0x6e623381cf0a8e)) (q (w 0x27a4068867d0be9 0x51214fc15d0e0e 0x127c27881bd837a 0x19c22f87fb0d06) (w 0x73c4528915053e 0x173c0dc850308ce 0x1fd45fd87de8373 0xe3e58c8a6e853f))) (q (q (w 0xe3c56883871a75 0x1ad21c3cb9d0896 0x19c45da8771023a 0x1a3c1f0889d1652) (w 0x19d414f8387028a 0x17344c285eb0d5a 0x145c0dc8a8d114a 0xdbc03341b9839e)) (q (w 0x32f44804387963e 0x73c3fa82c5070e 0xc6c29e8894878f 0x2dac1158909060a) (w 0x1d3c1e3445f89fa 0x22c35e44678372 0xc3a247c15d09d6 0x173c24ec7fb0fee)))))) (q (q (q (q (q (w 0xe1c233858d0d82 0x16c41c08580870f 0xfbc0f785350c4a 0x1d4c17485bb08d6) (w 0x1b140028675111a 0x112c18789510d96 0x2c642a987ab0ffa 0x28c55e40058fb6)) (q (w 0xd2c0168ca707b2 0x2ecc49883a91776 0x366a1c0c31f173a 0xfac6418abd0116) (w 0xe041de862507de 0x142e78b9d041a 0xf1c0dc8b9d063e 0x5d42ee4005870e))) (q (q (w 0xb5c174896909be 0x16a433a865b111a 0x1c2c36586c50836 0x5143fd849d093e) (w 0x2c642e787ab0ffa 0x6e61c381b90fb6 0x366a106caed0fc9 0x173c106827d0132)) (q (w 0x140dc8387028a 0x504016842c800b 0x1f0a0dcc5330752 0x51448889c704ea) (w 0x30428189e90b9e 0x3063fc82c502ba 0xfbc235805b175d 0xdd441d8205081a)))) (q (q (q (w 0x263202dcb9d063e 0x2b0466843758236 0x195c54f817d07aa 0x1de410283751946) (w 0x1f0c13a883b0f4a 0xb1402d81451222 0x3674365417d8ff2 0xeb41e583670e7a)) (q (w 0x514033883b02fa 0x16e3fc82c500b6 0x16a0bec49915b9 0x41202dc0fd0b9e) (w 0xd1c16582d1001e 0x8444698b4b0d86 0x25042e684cf1ae2 0x19c02d88430322))) (q (q (w 0xb1441e87b30182 0xf9c553405b8ff2 0x12a40f486770d42 0xd9c0d383b5076e) (w 0x173c41e883b1222 0x1abc365874f028a 0x271c39e8275091e 0x206c02d85170ada)) (q (w 0x30437a80668183 0xb1402d845f1086 0x73c40d883d04aa 0x198202dc0050ff2) (w 0x27a45c5844b0282 0x9f461240c1973a 0x1fe402d87e3039f 0xdbc25c4005800a))))) (q (q (q (q (w 0x19a02dc82701a2 0x21120f4cd090e0e 0xdbe002880500b6 0x5ac2fc84610f4d) (w 0x1fbc3de885d16b6 0xdbc4028827000a 0x21140028851000a 0x14402416b800a)) (q (w 0x16e002805b06df 0x4943b3811d11b9 0x201406887ef0b56 0x2114002816b00b6) (w 0xdec0a2405b800a 0x22c016803d0a22 0x2e743fb412580ce 0x15744c7416b8896))) (q (q (w 0x2b44383812486eb 0x3441c585171a76 0x49642887bd10ba 0x112c2298b9d0289) (w 0x16c002812486f7 0x14422412586de 0x47c6c94125824a 0x34ec383806706e2)) (q (w 0xdbc09280d101fa 0x4960028845000a 0x2d6c2e2802d1a75 0x16c00287ef100a) (w 0x16e0028845024a 0x1932092c18100cd 0xaac03f436f830e 0x2572002c05b000a)))) (q (q (q (w 0x2c8c4e9405b8142 0x1cd40f4803915ce 0x229434c87f50ff6 0x60602b818086e3) (w 0xe061d784ad0861 0x178c1a9c3530725 0xb92141c3810506 0x167c35482e90312)) (q (w 0x1eac28b89c704ea 0x336c2588adc870f 0xa9c11f43b78ee2 0x7c43548b4b0c42) (w 0x332411c82b103e6 0x1fec323838700ce 0x3f43fe87ab0fea 0x1b042e686750a8e))) (q (q (w 0x1a721c3c58d0e02 0x75457a43c78cea 0xb4451884ce83ab 0x124021881f0f5e) (w 0x2b7462385c687ab 0xb142cf83e78d52 0x4a414e81f303e2 0x1734321867507aa)) (q (w 0x133a14ec58d0e1e 0xa7408182c503aa 0x234c1c383c700ce 0x1fda0eac5470b9a) (w 0x2cb21c3c44b1a02 0x19ac1f343c789ee 0xf9e30a887712c6 0x2b9c23081f9081d)))))))) (q (q (q (q (q (q (w 0x1ff41c78a450996 0x106e58c87db0f56 0xf5c218889b0b6d 0x227c23082d3081e) (w 0x1fec20d87f487af 0x18da20dc1d50e6a 0x1a6438c4467830e 0x173445288b311a6)) (q (w 0x2d344e1815288d7 0xa143e141538c62 0x22c4bc84e712be 0x7dc0fc83e717fe) (w 0x143d483270e66 0x106c16281d50a8e 0xa9c0a9448f8b3e 0x5d419a812b035a))) (q (q (w 0x241c3e189b90a12 0x123c109827d17e2 0x133c28b82c50b3e 0x1f7a0a9c5470836) (w 0x151c0a9881f0276 0x6d209dc41b03aa 0x19b4203833512c6 0x1f0c4dc8bf102a7)) (q (w 0x167c1098bfb0812 0x1f9432e8039058a 0xe6424881d0e7e 0x7fa0bac29d1a11) (w 0x4ec0ba881f0f5e 0x1423f841b0072 0x62201cc1d50a8e 0x2404380846105a6)))) (q (q (q (w 0x2c643d5858d071e 0x1f6c3fd8a450b3e 0x6260ea85170277 0x114c36786a3078d) (w 0x12a419f82a70386 0x245433383810c8e 0x19cc4d88963111a 0x1f9c335866d0cde)) (q (w 0x31ac2e341b58b3e 0x2dbc0b88645036e 0x167c0da86a916e2 0x145c3f387a9058a) (w 0x7ea0dac54708fe 0x2542308509032a 0x2fc44dc80cd0256 0xf4448389470f86))) (q (q (w 0x84c13e82c50b3e 0x6242a38175036a 0x140ea803900ba 0x118425685fc8073) (w 0x26e406680950c76 0xf444a389b10f86 0x2c9c3358213058a 0x1ebc14f87df197a)) (q (w 0x7540c48039103e 0x26e406381528073 0xf445fd87c317e2 0x1f9432e82c50b3e) (w 0x7540c480391092 0x18f201cc00508fe 0xb4024806706ea 0x4ae01a800480bb))))) (q (q (q (q (w 0x8e413a828504d5 0x173412084f10762 0x77a0a9c5171af6 0x54a0c4c1550042) (w 0x3f415f80671992 0x9020dac7ab0ffa 0x5143fb81b51632 0xe4002851705e6)) (q (w 0x6d640287fb0f56 0x7a20eac4fd1625 0xb4443d41ff8186 0x190c65481290482) (w 0x25c0f981f10e02 0x3424244858d0b9a 0x84e22980490722 0xe40eac1d50009))) (q (q (w 0x9ac12486d684d7 0xe400282f3028a 0xa14361426b8ba2 0x1224480809705a2) (w 0xa7602485431a12 0xafc1bac65d1201 0x514162829d00ce 0x6d401c800505e6)) (q (w 0x214413588490f6a 0xca40b641b584d6 0x1b0c5a586a1054e 0x135c14286ad0952) (w 0x35ec2658bc3099e 0x1ebc0b6c453058a 0xf1e23f826b903e 0xcc41b98333154d)))) (q (q (q (w 0x16ec1b381a707b2 0x253c4468915155e 0x19bc339859d0b4e 0x145c5b78ab70cd6) (w 0x19a199c453058a 0xccc65e83c7057e 0x207c00282f3028a 0x6d440e88270fea)) (q (w 0x1dc51b40398072 0x6d60ae895d1a1a 0x514229843d16d9 0x2db215fc3610536) (w 0xafc3fd82c502fa 0xd401c800506c2 0x114c486417d800a 0xbce04c8946857f))) (q (q (w 0x28da199c0990ac5 0xe40be83fb167e 0x336c56e4039800a 0xd9e24c84bb02fb) (w 0x1fd41b381ff0929 0x22c14582ea83ff 0x2d2422380c70d2a 0x20ac18e839d19b6)) (q (w 0x2db400287610976 0xd9e002803903fe 0xd9c1af84431a01 0xe21b3c0050072) (w 0x31c0f443c78b9e 0x1425d8827073a 0xe41e381ff16da 0xf1c40241ff800a)))))) (q (q (q (w 0x79c239865687a3 0x101e31e815d0aba 0x24451d8d1f0f09 0x34242a18489018e) (w 0x51402e840700ce 0xf440ff83c706ce 0x25e202ec3c7104e 0x251c04587f108de)) (q (w 0x1401c889d04fa 0xd020ffc05d07a2 0x229c075c8a901d6 0x1f6c58c80991b46) (w 0xd0623f87ab0fea 0x1fbc1b3c0990d61 0xf1c0ff81450682 0x75402ec00500ba))) (w 0x3ab 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220454363152390),(2,127008224264223),(3,450413291332935706),(5,517972787932028935),(6,69521499696981054815723542),(9,3033037474736217297269997036726999103628779534),(10,8892371075658583056529),(11,534850550051423518200377278608),(12,109962371203209),(18,1058472920119418994),(19,8892389092256384262289),(24,1288072927291629590),(25,596757828733772546724802691217),(26,1966299),(28,1058472921058983967),(37,23575750736071234615853062),(40,113809185431598),(42,1040432130981879922),(45,1040432131183337625),(46,8671010159419592695839),(47,1008923428546789520),(48,1053944579802652841),(49,16107675830),(51,1425454),(52,15436537953),(53,62871780364736984255660168),(54,127008291610783),(62,1966239),(63,16107061274),(64,1396163716931960857),(65,63777580449840),(66,16107970615),(67,8117414168678488031372),(68,96720817753091287584038941),(73,517962341498150937),(77,10256632915856673923083),(78,25993897523210070901473286),(87,127008022913138),(90,12215115830),(91,72846340961464289342849070),(92,1040432131384664214),(93,118210050777247),(94,995410978652020850),(96,571996610391686173595617656887),(98,21475319833),(109,1080977722236592159),(111,32342455257719094366240774),(117,388740376081397526593030807574),(118,102816619053134),(119,16107970675),(120,896303953507817708089764036648),(121,842273747042017394),(122,56523849801459286612951054),(124,391846156621307918),(125,240),(128,157232243359766),(129,157232243359758),(130,157232243326990),(131,69823362131476081516896302),(132,842273745968218226),(133,131953946189999),(146,1040432129304018990),(148,166029410197518),(149,131956899004447),(152,14905419600110310195234),(155,1058472921126355058),(156,124523049178988697696329757),(157,8264979114615846518842),(158,100609273618458),(159,12081004712),(162,1753174),(168,13873572903073956429896),(169,314451315153831867523117338822391971962894),(170,10847144912192706764806),(175,1288079526508879883),(176,1085494517682487497),(177,8892366574258851537069),(178,1824012830639841356),(181,8523404682182280290362),(182,2312442312143919435818598006013983),(183,120960977199218),(185,435608955238972847604334823372807269957642),(186,62263922938715350864617503),(187,1040432130981847154),(188,1058448727105191982),(189,32039854976035746496987142),(190,102265051308124),(191,1085494515534733454),(192,69823066965558152855208080),(193,1053962723153625202),(194,1040455772025569454),(195,222653386407942),(196,50184320121860138040179832348880232454),(202,224852409663494),(203,10994520702001000833034),(204,3691661007475349764659511394893834),(205,10994736881380184383498),(206,102815948431406),(207,1072090532096617398152890515498),(210,68613440133636077340803186),(211,193520556802135),(212,596756922002532365852302516338),(216,1378133375638200343),(218,71032915284523647956803734),(220,6125859696912937899834266526113839),(221,6510915953565790865366436855103503),(222,127007485272150),(223,123623216985037856336625674),(224,842273747243212914),(225,1805998431794724936),(226,69823841746828046554751146),(227,1824012830304206920),(228,8043708243432174264408),(229,8744765601171123798112),(230,1040418382992457758),(231,483383),(234,8671010159419593252895),(236,1080993118353318063),(241,129207784546474),(244,1040432124538380314),(253,1837523630058872904),(254,6936868843000473018281953585455155),(256,1837523629186318408),(258,8043465026509153714236),(259,103916131229846),(260,213857293385734),(262,67706560923137462866722847),(263,1396179110094872614),(265,30831187460379945858359327),(266,1378133375436881971),(267,1378164161762459699),(268,1378164162030895155),(270,1282431700738106162253921916693606407208099850),(271,100617462112370),(273,6936818041063652671602),(274,12148170866),(276,846779546632380530),(277,12282388594),(278,12550824050),(279,247617025508246573941046968348),(283,14563418204),(284,130869909538296972991258638),(285,265743168031678486),(286,1000370411501817269607763140642),(287,7718404188),(288,252569087712362044411837956127),(289,63779392602162),(290,115461137539186),(291,103916131229862),(292,4766908536861892264854642502131735),(294,203417369329699),(295,10201333784),(299,2213875032562933686298),(300,6899883954540231516183),(306,58830449360938),(307,846816880043695580120248672326),(308,8486488680436583743642),(309,4178458658000973105479888465682463),(311,14942272545964605792262),(316,15089702383366206349318),(319,2140029502325308604422),(321,7139655797812611033232186573864985),(323,3154452505),(328,12416630936),(329,31133529438104465258635274),(332,70730425426523139070091278),(333,8892389116448727556303),(334,247614304908508485226873503775),(335,1441265142939959374),(336,31738103172507353634668578),(337,4021867635813772754988),(338,2170465433734650055646644197908506),(339,1824012831176761416),(341,1080983769818849307),(344,53331616178190),(348,50180385232885341968731617219062284294),(351,517967289636282428),(355,16107651254),(357,1823983689890258959),(358,1711431637256331309),(359,14351814606019314769930),(360,14351832620417824284678),(362,15052993577442286829597),(369,1842027227269890082),(373,270246766048395286),(374,119309428228264),(375,10552596076484711604255),(376,72846451511323793389117610),(377,4243142982560129671199),(381,27202970916779489044283398),(384,940869492616817987341735567432),(386,14228750536),(388,579421831557859770564293869599),(391,193520556793944),(393,4206118886174890213382),(394,12027736546106405347334),(395,120960977182834),(401,986406528108871734),(402,70730646931632093518160014),(403,119309226369078),(409,15532676472404940611615),(411,71032915266509249380204658),(412,127005942538286),(413,282280555681630791056835076166),(414,71032915230462858631528562),(415,7626636655907708844436152337891382),(417,119861063303371),(418,1837526379173314600),(419,2170465433432160323809056613744671),(420,1040455773166624969),(422,127008761258150),(425,123323420558933361697587225),(426,199018785882147),(427,6862873405792077692980),(428,4543720319922070792129748031234071),(434,1053962723422486682),(435,47832715681823),(436,819741454112309264),(438,100954161428939081547038734),(439,168777316646918),(440,4685791281777425238524431174156319),(442,123157516910652),(443,26391433527334),(445,127007485337689),(446,1053962723757842546),(447,386577386038335467288713041540026365878298),(448,193520556695629),(450,15052993577442018426952),(451,8265127735607136297018),(452,132501755133982),(455,837769593967280186),(456,3579064714900919279638),(457,15054128486197920202831),(458,12987516754064487088144),(459,5800994477726347653479185984512024),(460,1945599024791339022),(461,1504245711217672206),(462,1277980),(466,47833453633558),(469,450385803542257681),(475,837755300316192826),(477,100066161819678),(479,17531416866987304116371462),(480,2109618216107070640644553686974498),(482,6715096760428079038481),(484,7748145969697802084374),(486,67707889498574073931432023),(487,12322780866295170981919),(489,8892344068353730928655),(490,96721665893466920930467855),(491,157907967936742849637940894854510763376674),(493,7748465774756885626994),(494,517967839459205205),(497,1522266157846528083),(498,1522279351986061395),(499,710612645641805653540163878946),(501,118211795902578),(502,21475328055),(503,119311441690777),(505,8523364149783822516369),(506,120410953375858),(508,14430134386),(509,14698569842),(510,1080990919330291919),(511,282281462117727569246540783638),(514,63228093095965),(517,3689785708439274799121),(518,1040449725315358862),(519,30226724577590380878692386),(520,63229167149147),(522,8265136760400725508246),(523,1058466322915647630),(526,433321934195562145398305284122),(527,986406529988247702),(528,284757040333823350210204196942),(529,702640710465478684),(531,927828394320977935),(534,11142315338119445266446),(535,284756435760206055206260326431),(536,193520556802128),(537,1540279456911474758),(538,1540279456911474710),(539,1441281085924638766),(540,1540278906820018198),(541,12215058480),(544,109411771653782901061181479),(550,16617317566371968862434698710594347031),(552,2332729673507765141262236760924182),(554,981886983817388059),(555,3691380761),(558,1058448728514617486),(559,8892389116447921987698),(561,7600896313664087515158),(563,164379270135814),(564,7969961764346052993050),(565,7932536844844729098257),(566,102266796490782),(570,3959808017),(571,123159866687693),(572,8264961083726608728111),(573,8597218666330316988586),(576,517972787932479526),(577,12765664863547799822362),(578,1558296054712582170),(579,1558295504352788506),(580,265738769448296462),(581,15975704552955713871886),(582,1035946125889749142),(589,67706561224881388558712862),(590,12987516751868282495034),(597,1441280536102748266),(599,990912328974418034),(603,837756952401887248),(606,579425762190501391540126408879),(608,6510313497),(610,63778184716348),(611,12987435655186334097495),(612,12765628834750780792858),(613,53330340937759),(614,162180246880262),(615,483376),(617,1360130521329647633),(618,963870386419859479),(619,53332488454175),(621,12322888959833724805134),(624,3689565013364829315086),(625,193520556802136),(626,463901001343385614),(628,179772432924678),(630,1396172513025007638),(631,6510313552),(632,6510313560),(635,194620672491619),(636,194621209362531),(637,8855477611151066710158),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(642,129208120172658),(647,121510733349021),(648,1040449725315334286),(649,986402131404865678),(650,8523382168583801094294),(653,963857191876878366),(661,968387732626915470),(663,1515580),(664,30239791308823),(667,13873563895874768879689),(673,43433863667734),(674,1058462474557808840),(678,819739254552182812),(681,132503634182202),(683,1058466321506164911),(685,15089887040847741313058),(689,15532676472404940611606),(695,213311967068194),(697,72846414752957380297089193),(698,8154447287109207810198),(700,85772107980828),(701,67707778953249512037220502),(702,1085494518957351078),(703,16375799922),(705,554663031952743786334015184918),(706,1013396788113293328),(707,1040449725651321031),(710,413),(712,70730646931632093517963423),(714,8670956121173276180594),(715,15168135282),(716,134154512908402),(717,30225064149929771279663110),(726,8265136758751122096278),(734,14161477815),(737,70730425516595134570651674),(741,97024377391585950889074710),(742,432),(745,134154848264306),(746,1035945575932575886),(747,1053944578527313966),(748,118761685950623),(749,14315123789751604543522),(750,282280554242613596177798856738),(751,208914927681595),(752,247613398103517349159771635746),(753,15089887040847405711394),(754,463901001410535438),(755,1035946125620879474),(756,1013431426891784399),(757,3514655),(758,132503030603822),(759,3984911101120263831612),(760,526977238139502632),(761,1540278906014588953),(762,8265123232001669980187),(763,3514641),(765,1010265470147019751397685649430),(766,247616118444883924500302872582),(767,3318039),(769,8080110801832988860438),(770,120411020517535),(771,31738066351081199910846504),(772,3318043),(773,8634058129426230091926),(774,58830448975883),(775,3514653),(776,1013423171090743320),(777,2028466281170160629202035841130502),(782,8634116675671562698867),(783,14499591230488700059682),(784,32947139636544433371283490),(785,132503030833198),(786,132505379938511),(787,3187043),(788,1693417238478389289),(789,3186983),(791,34457595853725325345546271),(793,3186987),(794,127008023109787),(796,3350827),(797,203417369329714),(799,842268248410013742),(800,1008909128519385149),(801,3547439),(802,247603725700719154157431570448),(803,193520556695625),(804,3186995),(807,3350835),(808,15100796956),(809,1008885487811043375),(810,3449143),(812,63227824660536),(813,3547447),(814,123157516910649),(815,32989308665882),(817,121510599155912),(818,8486511180284925698087),(819,208914927550524),(820,6510280729),(826,3547457),(828,10552019549200142417931),(829,3285329),(832,8265123247400873107514),(834,3318099),(835,837755852621824016),(836,1612415116274950179),(837,3318109),(838,12618009843415447429145),(840,1035948325248549047),(841,517963990765625373),(842,15100739608),(843,16443408573),(844,3514703),(845,57494912166266088324436146942078345242),(847,1288077325875011610),(850,1842027226867236898),(852,2621493),(853,1040451924875927735),(854,3514711),(856,32439284260886),(857,8523238036351483216022),(859,3514715),(860,3959881757),(861,1044962122311065775),(863,8670987630975357657242),(865,14315123789751940145186),(867,8265105198912805240857),(868,486442092244688956),(870,175925820325917),(872,986406526230118514),(873,986399382491603098),(874,8302003222002040750194),(876,8782565638935489725668479438544938),(877,986406528176308338),(878,123155772080189),(882,193520556761117),(883,3416427),(884,1053962173465280654),(885,3481963),(886,130307833036989),(887,8670956116774760267930),(888,31738066265495212992593954),(891,927842140230508701),(892,1396214294534086694),(893,3449203),(894,175925820104729),(895,1080983763846627357),(897,16443408569),(898,12483764380),(899,1040432130980831258),(905,1441275038275469371),(906,102816753819802),(910,67705675592014666150641694),(911,1085494518957334697),(912,14430150809),(914,4243215057748501389391),(915,963870386016690230),(920,1085494518957662409),(923,819698566112337951),(925,120409074098346),(931,12215058492),(935,1040449725315604594),(938,1080990368232030255),(940,282280554095039643588458012712),(944,123709890977992),(946,747786511497275891038583717902),(948,100617059360865),(950,517963990832963606),(953,1040445322906222615),(959,8892389088408227872910),(965,134153036587122),(974,72844680538322124993282214),(978,517967289367617565),(982,770178765380444234),(984,15167873138),(987,842274846687944858),(992,12214255646),(994,103366643630194),(995,1085468127255675049),(997,21475172369),(998,132503232192687),(999,6980042808),(1004,1008893183855820830),(1006,129205167038621),(1008,109412029908202684592807978),(1012,1058466322848104590),(1016,1013393482733314071),(1019,1008923976758140986),(1040,124259512541298),(1044,16443449533),(1047,1666451723256750181),(1048,1085463728604979342),(1052,788217356300238993),(1059,102815746965618),(1072,1585382527622455388),(1078,32947139636544433706827810),(1081,517973337956999210),(1082,1035915336006549520),(1083,3383583),(1087,1035951069798907993),(1090,1558298803491651610),(1091,12617998487),(1094,3449209),(1095,1085496716705767594),(1096,63778654224440),(1100,3383599),(1102,15100985398),(1106,428),(1107,2080587798),(1108,2080555022),(1110,1058472919582457970),(1111,1058466873409683663),(1112,12550840477),(1113,6510280784),(1115,12617998506),(1116,63228496011351),(1117,7785349176),(1118,3481959),(1119,123159664853081),(1120,491568),(1122,995410979054829682),(1123,120960977658043),(1124,990912328974811250),(1129,3547423),(1131,120960977428594),(1132,846779546565165170),(1135,123158859579485),(1136,103366643671154),(1139,1085496717980688557),(1140,120960977617055),(1142,100066161795102),(1144,11142315338119512449038),(1145,34458075451054643992690728),(1146,968374535870169230),(1147,170427993702438),(1149,31738066224962816346284066),(1151,175925820252177),(1152,491576),(1156,124259109585010),(1158,517967289636290620),(1159,1053960524197716082),(1160,1008926169338945623),(1162,3514721),(1165,522470889196322864),(1166,63228025896989),(1167,1058472916629209118),(1172,86322065391674),(1174,3959816221),(1176,1040449725382910154),(1177,420),(1178,3481903),(1180,206715971477560),(1181,1441238752646594590),(1184,481918149437308975),(1185,8670811983992618975386),(1188,1630427866859126826),(1189,3449175),(1192,53332219985949),(1194,8523287577596651708530),(1196,3959832618),(1198,1040432131183337622),(1199,1008923976489705526),(1200,134702725243050),(1201,3416445),(1204,11437373169657520209951),(1206,1085496714558021798),(1208,8486322008206566809616),(1213,932341340804694166),(1214,1053944579131490446),(1217,1080977169930641423),(1218,3416411),(1219,1058472920119394418),(1220,3948040130970779901969),(1221,1085494517078286505),(1223,1040432130981970062),(1224,393245),(1226,8633787858466026315806),(1227,15100788766),(1228,8634112177563386011744),(1229,282280555681626286357427617864),(1230,8265123215508995563547),(1231,927827294809759832),(1234,102816686727318),(1235,102816686727321),(1237,123159933321309),(1238,129206173802669),(1239,100615985512590),(1240,3383667),(1241,103366643867802),(1242,121508719919276),(1244,63777848918072),(1245,63777848885277),(1246,846779544954421390),(1248,103366643654770),(1251,127005942538415),(1252,102815008759950),(1253,1053945129088696474),(1254,1017933926604423282),(1261,124259042738290),(1263,968389381022015641),(1264,522470889263661112),(1265,120410080772283),(1266,522470889263661116),(1267,175934411194424),(1268,1040455773166624934),(1272,8523413693780991590574),(1273,1058470171944542378),(1274,1040455773099507878),(1276,13208332681418425950255),(1278,842273746773524594),(1280,175925551816721),(1283,3652689537967054733318),(1286,981872140209569820),(1289,120410617757855),(1290,120410953302203),(1294,120960977617083),(1295,8265123232005696979002),(1296,118208171557006),(1297,4026982425),(1298,96218677321870),(1303,1008893738108059706),(1305,15532671977602480005158),(1307,1058466323049865370),(1308,131951059410991),(1310,69519064483545852848431127),(1313,972895730905194646),(1314,450608),(1317,3449191),(1318,101167351980146),(1320,981868288160776281),(1322,1966304),(1324,118209782366374),(1325,120410617782426),(1326,8043600154838469697559),(1328,15101018170),(1329,12483035194),(1332,12416557208),(1335,7718240312),(1338,6510305367),(1339,1035928531555958934),(1340,69520134538887693346340978),(1341,120410080764018),(1344,842273747041992818),(1345,30790016974870),(1348,53332421509149),(1349,53332219920413),(1350,416),(1351,986407080079573106),(1353,79172689879056),(1355,6715263390866586460175),(1357,127007620407462),(1358,124257364795506),(1359,124807925784691),(1362,424),(1364,1017916332539568242),(1366,53332421525578),(1368,1053963273782280396),(1370,21475295261),(1372,986391685037965471),(1373,63779392733266),(1374,1040449725517127830),(1375,124259243876466),(1377,1058448728716075162),(1380,1085494518957400233),(1381,1693417237471961161),(1386,522470889196552252),(1387,1630397080533745738),(1389,6510280733),(1390,7718273084),(1392,6567554351181762887706),(1394,517972787932512298),(1395,53332488609809),(1397,14497276083),(1402,32989308600346),(1403,1612345298024587305),(1407,6510305368),(1408,119857237205085),(1410,842274297670320242),(1411,1098993770350174322),(1412,252227419736555537),(1413,1058466321506164850),(1415,8265123215510271164476),(1416,8486344547653704138866),(1417,124259512279154),(1419,12987435652987310841948),(1420,102266795671609),(1421,213862125977699),(1422,1585399020431089756),(1427,113257550340174),(1429,846779546565034098),(1430,916177787583101432530488442964),(1431,7018293144695921463842028973703194),(1433,1630361895557636173),(1434,1085496717980950733),(1436,1288077325875011598),(1438,118761685827735),(1439,129208119681138),(1441,8375664083211111284851),(1442,1058448728514576498),(1443,968391028141899890),(1444,972895730301067417),(1445,14905419600110645796898),(1447,120960977617053),(1448,458800),(1449,7748434238013682426006),(1450,129207382008015),(1451,932346290217803935),(1452,846820507706706249576388157522),(1453,16107618361),(1455,128657021952174),(1456,15168397426),(1457,100616455315570),(1461,1085496717980852429),(1463,21475319864),(1464,21475319856),(1465,8634112154473641828406),(1466,12987489725870190493793),(1467,102816619479190),(1469,8670987648019868377263),(1470,1008921775722152029),(1472,986391685037899935),(1473,102816485294234),(1474,1085496717980590253),(1477,1044962122311327951),(1479,120960977592525),(1480,981871586695684126),(1483,16107618352),(1485,3758481425),(1486,127008090284239),(1487,481935193209544730),(1489,1040445877025063113),(1490,8634062633025789968498),(1491,96768432914478),(1493,127006881923177),(1495,1058460275534569670),(1499,48384350666774),(1500,7600878300365559554063),(1502,129207314800733),(1503,203417369460818),(1504,3210102802481504575502),(1505,28723388447),(1506,1058449279075868826),(1507,53332220174353),(1509,63228428640285),(1510,13208386729564038815782),(1511,1630361895557537869),(1512,1044962122311000233),(1514,96768767614991),(1515,8670987648019868508330),(1517,1085494515534741673),(1526,86871888076830),(1527,100065759059985),(1529,111829881547431942942285874),(1530,968375087236792473),(1532,65889777844154731103076358),(1533,21475319863),(1537,124806650757288),(1538,8597025012095827361942),(1540,129205234262191),(1541,8523382168583667310797),(1543,8265069173412978876431),(1546,120410617364555),(1547,118209849516210),(1548,1040432681274720431),(1553,8523364137141049614495),(1554,483384),(1555,8375664084311025746090),(1559,927840490828922958),(1562,1585320401255915597),(1563,1008908581313675322),(1564,7600878292671192621082),(1566,927841588997636144),(1567,8634112156672665083962),(1568,1035926881885814886),(1569,11437373169657520111647),(1571,32947139713105627036581922),(1575,15975704609030874193934),(1576,1080977170870165519),(1577,7933045805483725889684),(1579,287),(1584,111833681743350910123655184),(1591,842272098311438490),(1592,1450044),(1596,113260167282749),(1597,32947139713105627372126242),(1600,1040455772025577647),(1601,12215058489),(1603,517964540790104090),(1604,1008892088639234076),(1610,1441251945980854319),(1612,981863890114289680),(1614,1080983767805583387),(1620,25233760344),(1621,47832447049742),(1623,175937967849528),(1625,11806979151805337927736),(1626,8043618185727237677083),(1627,16949685320931284633034605010952142854),(1630,113261912113209),(1631,539769061058762446553242501160),(1632,72538648572195291275821096),(1633,1053962166686457949),(1634,108203104088588605979025455),(1639,927825092632322126),(1641,11806925115755695177784),(1642,11843201539279130247199),(1643,837753100084912186),(1644,927827291655610446),(1645,12483526717),(1648,8670987648569691291822),(1653,8265109735504090431638),(1655,981897974974750798),(1661,118210050850999),(1662,47834259308566),(1663,47832447049754),(1665,2080587790),(1667,1035946124346056878),(1668,43433863667738),(1670,116010759012502),(1671,1966177),(1673,8301998703555718029335),(1674,115458788040793),(1676,282280554353321082217820389410),(1677,118210050842790),(1678,1058448729051619482),(1681,491575),(1682,1548344),(1683,123155436535866),(1684,6510305360),(1689,50031738830877),(1695,842273747780182166),(1696,6510313559),(1699,8080367511959618904086),(1702,1008926173902381086),(1705,1062978719843836079),(1707,8523413693231168676015),(1710,1540347076943732806),(1713,117279825469321911720181794),(1714,846820506821127387566534443087),(1715,1504280895925338182),(1717,86871619608606),(1718,968374537144442910),(1719,32438747373585),(1720,481918149437284378),(1722,175937968062524),(1723,711652309981650974),(1725,6510272592),(1727,1085496716705767622),(1728,14905446625006609326090),(1732,806229552631603247),(1735,126454307012669),(1736,203417369460786),(1737,1080950781651574799),(1738,131953073455160),(1743,129207314800791),(1744,391858252256043039),(1748,93468958605373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c40286b11139 0x13f441081450492 0xe4002805d03aa 0x1d842f48ba280bb) (w 0xe402e836116aa 0xedc3fd4039800a 0x5f624c817c80bb 0x10b20eac1a70ff5)) (q (w 0x7540d3884f181e 0x16342e686c10c86 0x51435d814100ce 0x3f4398853d069a) (w 0x1fdc1c741d58a06 0x1b040d3871283ff 0x7fc124c58d0cd6 0x140c39881d5028a))) (q (q (w 0x11c45a441d58072 0xc7618e8851163a 0xc740a281a710a1 0x754163858d0d82) (w 0x1264002817d0a1e 0x4a43be821c82fb 0x31c066842d0562 0x5d40f480490c8e)) (q (w 0x1634360851719b2 0x35c20eac5cd0c86 0x754427877b018e 0x9d44e3806708c6) (w 0x336c56e88c11202 0x1a1a02ec03900ba 0x5420eac7fb15ce 0x75415386e1070e)))) (q (q (q (w 0x167c3fd87fd0a2e 0x191c1ab858d0e02 0x2f0c33a89150d52 0x145c3fa87fb0b9a) (w 0xb1e21f8d0c83ab 0x32043b480c30926 0x55218ec5030e0e 0x4a40b4800f099a)) (q (w 0x150c21680cd11e2 0x145c0ba81e90092 0x5d62e6864304aa 0xb441a3800f1151) (w 0x1aa457a86c307aa 0x20940c882c5099e 0x19ac0ba881f0f5e 0x359c4be41758b1a))) (q (q (w 0xb1c40e84910696 0x57418e80c3060e 0x5d403387071902 0x1a64002817d0a06) (w 0x320218ec039114a 0xc740ba80670642 0xe402e81d50a06 0xbf4558405d800a)) (q (w 0x5f401c800500ba 0x5d61d9846a80bb 0x1f9c3d482890c89 0x2fec5b786a9059a) (w 0xbe4596417d8b3e 0x874351850d0a0e 0xac400780cd0006 0x150c2168d090252))))) (q (q (q (q (w 0x191c0ba817d0092 0x163438786c10cd6 0x173432189330df6 0x4ec38984cf084a) (w 0x11fc28b829f0956 0x1742c6866b000a 0xecc0be413b8072 0x1c3c33582131af6)) (q (w 0x7fc38984cf0b1a 0x4ec0a2829f0956 0x145c02e858d0cd6 0x6dc151405d8072) (w 0x5f632e82f28277 0x191c100845b0725 0x18c40aa41d58702 0x7fe02182cb0572))) (q (q (w 0x16d414483310c0d 0xdcc2cf8a6f0952 0x1fec0b584f11166 0x163438085170ffa) (w 0x12240ff88c0843b 0x171c198813a83ff 0x167c26784a90b6a 0x16343878701058a)) (q (w 0x3574248413b86e6 0x1c1c25e83070186 0xa8e45286ad1902 0xa140ff8cb7068d) (w 0x25620ffc1910512 0x2dbc0ffc1ff025a 0x6441838bb7012e 0x4ec15180670372)))) (q (q (q (w 0x69c65483ad0932 0x19d428b84531af6 0x1c0436085cd0c86 0x51410e82550b1a) (w 0xe4281805d0d56 0xbd40a8413b800a 0x59436f80c7096a 0x4c430f82a50d16)) (q (w 0xb342e3828906f2 0x167c5b786a915ba 0x213c3da8849058a 0x87435581450276) (w 0x19d4002847f0a2e 0x163438787010b9a 0x1bc209dc03900ba 0x22ec3e781b30b46))) (q (q (w 0x2c644598a4507da 0x1eac3fd816b0fb6 0x9f406041518a2e 0xcfa060cb9d064e) (w 0xccc2cf81659596 0x145c6bd81a708a6 0x163438086c11266 0x87628180c1028a)) (q (w 0x51410e817d0fc9 0x19d409d81510182 0x17401c85030b9a 0x30604b82d080bb) (w 0xfec115805b07b5 0x135a02dc9c700c2 0x1863b88cdb0962 0x24a45d2413b8ff6)))))) (q (q (q (q (q (w 0x54c033415188fe 0x7a41c881a901fe 0x5440a287f706e2 0x1ff4002805d0276) (w 0xe43fd87f50f56 0x174057413b900a 0x54616284ca815f 0x9aa0a9c9c704ea)) (q (w 0x145c0a980670426 0x4ec02e800508fe 0xce20a9c0af028a 0x2dbc14e817d84ea) (w 0x20742c6866b058a 0x5140a987b51092 0x23da057c13b015e 0x7540b4864f0432))) (q (q (w 0x6cc48a86550c8a 0x2f0c499817505a6 0x1eac3fe8a450996 0x90209dc7db0fea) (w 0x2c6409d81450fee 0x2bc28b87ab0fea 0x54209dc1d100ba 0x4120a8c32304fa)) (q (w 0x9e41524153812a 0x1aa40fd87a90512 0x26404b82c516de 0x12ac65483910762) (w 0x16343358701053e 0x114c05782491af6 0x5460a88039028a 0x2bc02e80050276)))) (q (q (q (w 0x5a636881448277 0x3424317808b0186 0x1fd43ed8b190a86 0x1409d806702a2) (w 0x309209dc0af00ba 0x2bc09d87fb0cba 0x126418b8060815f 0x1aac0a2845309e2)) (q (w 0x4ee30188a680c3 0x7fa0a8c7bb02d9 0x271c03381510322 0x190c12a851704ea) (w 0x4ec04b8b6f0b9a 0x163433587011952 0xe4030845308fe 0x18600286ab028a))) (q (q (w 0x19c0f88191033d 0x173402d82c5099e 0xe4427800504aa 0x2bc03088490ff6) (w 0x22c1e4403980ba 0xfd4225827d157a 0x1dba030cb9d0646 0x133c372840b06d2)) (q (w 0x26426a87db0f52 0x114c09d8d7b1952 0x1b043808061028a 0x1402e80fd0b1a) (w 0x5120a8c039015e 0x1fec3f2806106ce 0x17401c80af02a2 0x114c09d4005800a))))) (q (q (q (q (w 0x4ac2e780048073 0x133c16286d8800b 0x2be2e1883a80bb 0x1a92095cd7b0289) (w 0x1a43ed8b190c52 0x20043fa859f03aa 0x1c0436087fd0f56 0x171a09dc0050b1a)) (q (w 0xa24436415190da 0x2dbc35485c70f52 0x167c5fd8381058a 0x4ec034829f099e) (w 0x163438786c10cd6 0x31ea09dc0050a8e 0x1aa42e485c70512 0x167c1628b6f099e))) (q (q (w 0x4ec0b6c7fb0f6a 0x151c2c6866b0e1e 0x116c23083008277 0x1c3c24f8d2915fe) (w 0x14e420741758b1a 0x11841f685b7047e 0xe3c3ed8b190ace 0x1fe41b080690abe)) (q (w 0x1eac400859f02ea 0x19ac2a385010ffa 0x18820d4c58d0e02 0xa2425681b70f66) (w 0x1aa426b85c7098a 0x167c16284cf16de 0x7a62c6870f0cd6 0xd842af85670bbd)))) (q (q (q (w 0x151c28081a903d2 0x5b4002858d0e1e 0x151c2c6866b0e1e 0x102c1dc413b8276) (w 0x15bc11f84ef0ad2 0x192433d82a703aa 0x5b6325864d0c9e 0x116c1508bcf09dd)) (q (w 0xe3c2db82d7081e 0x95413e83ed15ee 0x14dc2c5816d042a 0x292c37d86e70d52) (w 0x2a3433a89150e02 0x167c452858d1266 0x200c4008c3f0b9a 0x153a0b6c7fd0f56))) (q (q (w 0x5420c7c18f0ad6 0x1c3c25682850512 0x163426784d71202 0x6a63dd8151858a) (w 0x1f9c3d485370bc1 0xa241668b730fd6 0x12b4254827d050a 0x6a4380870f1496)) (q (w 0x163449984d71202 0x5b4034859f058a 0x17820b6c0050276 0xb340b88b330802) (w 0x240456e86a90a6e 0x1c043878a4b0dce 0xb142678abb0cd6 0x167c2c68933151a))))))) (q (q (q (q (q (q (w 0x1fec3da8849109a 0x4ec0b68999109e 0x188209dc5cf000a 0x240414281710f7a) (w 0x171c0db8add06f2 0x167c162858d0e1e 0x1004660416d899e 0x219c27a8abb0a6e)) (q (w 0x171c1bc81b702da 0x1c3c5258171050a 0x133c4808add0e02 0xb142cf858d1266) (w 0x4ee002813b100a 0xc020b6c1eb00cd 0x6a621884e3065e 0x8ea0dbc14711ed))) (q (q (w 0x7a632e87e50132 0x5a6045809902d1 0x7ae1f281950d4d 0xaaa0ffcbbd034d) (w 0x1a42fa82138b9e 0x1d6c08e85f4843b 0x298a11dc28b00d2 0x87409e824180d2)) (q (w 0x2bac5a9421d800a 0x30dc22583f90146 0x30c2fa849f15fe 0x2fec10987f908aa) (w 0x9262c6866b196a 0xfb43f8811d19b5 0x1eac3fc87db06b2 0x662135c58d0cd6)))) (q (q (q (w 0x2dbc5fd8af50512 0xfc13582c5099e 0x19ac35485471a12 0x92408188a70b1a) (w 0x87445285eb0276 0x1b5469487fa8333 0xc141ae83a7075a 0x1f6c0478753168e)) (q (w 0x22c29583190ff2 0x1ea400e809c84d7 0x2dbc5fd8af50516 0x66414f826b058a) (w 0x229c081802d0012 0x229433585eb0492 0x4ec212821d0b1a 0x66616b88c0813b))) (q (q (w 0x1b043fc82130939 0x8ec5b742138b1a 0x19ac22a821301a2 0x346002809d0b1a) (w 0x1b043fc8a610939 0x274068813d0b1a 0x33c0a7831281a3 0x2c6434f8c4312d2)) (q (w 0x1440087f90fb6 0x1d6457a413d8276 0xa2465a87e70cbe 0xb142678b6f17f6) (w 0x195435480d1027a 0x2294499866b0bd6 0x4ec04e81450b1a 0x121c25181ea813b))))) (q (q (q (q (w 0x1adc01f83510992 0x22942f581030012 0x14120403f914e 0x13b468c825e81a3) (w 0xc4c0db85da829f 0x33c0a78095059e 0x2bfc2258468836f 0x4743fd41eb893e)) (q (w 0x229c047875303d6 0xfb466d82d7036e 0x1fe43ed8b190d52 0x19543fe87ab1002) (w 0x142c6866b1266 0x32d2109c13b043a 0xe5c3f1423b97f6 0x4b400e80090096))) (q (q (w 0x2bd40818d7104ae 0x8ec1e288a70cbe 0xb145b78c830166 0x22942f584250426) (w 0x2742c6866b0956 0x1aa409e401d843a 0x1f8c44e820c8097 0x514025823b0d3e)) (q (w 0x19ac2f58655003a 0x8742c688a51266 0x8245a5856e803b 0x19ac354803d0596) (w 0x2d2c173404b8b1a 0xdac011817a813b 0x1b6a059c4db0736 0x25c059413d8186)))) (q (q (q (w 0x5ee27f8b128167 0x1a241ff800d1099 0x2122006c9331496 0x6b4098850d02a2) (w 0x61c325821712b2 0x1a2400680970006 0x24cc52584cf02e2 0xe1628901050a)) (q (w 0x95400180691039 0x4140608d628007 0x1ed4424802d0932 0xd840ff87e9092a) (w 0xb1423f85470006 0x1b0433580cd0186 0x22942f5858d0e1e 0xe09e814502f6))) (q (q (w 0x36286850b0b8d 0x1a2423f83ff10cd 0x4fa060c9331496 0x55c10f85db0356) (w 0x25c138826d05a2 0x19c2e780c10116 0x133c0b88689053a 0xa1413a89331496)) (q (w 0x1634387800d1202 0xde411740c1858a 0x113c2d985c70b92 0xf6467e84350656) (w 0x1fa427f89cd13b6 0x1ab423f88a9005a 0x1634387800d114a 0x22c115826c82a3)))))) (q (q (q (q (q (w 0x1364060861102a2 0x240413a828b0006 0x30c063813d028a 0xb1400e813b000a) (w 0x34479400381a2 0x5c43878233035a 0x1634480865f15ea 0x3441628003099e)) (q (w 0x130a001c13b04aa 0x1fd404587ab01d6 0x13fc2ca826914c2 0x208436884af14b6) (w 0x7423f800507ea 0x3462060c0c30276 0x2a0c32a82d709da 0x51404c89331202))) (q (q (w 0x1eac3fe813b0182 0x2c643ed80051002 0x31e45380c18006 0x254446484bf0ee1) (w 0x11bc1f787fb06be 0x23c54787530896 0x208427f80c70116 0x1f6c00e813b000a)) (q (w 0x512002c0031632 0x1f6c060800519fe 0x28c36840058006 0x240419182570186) (w 0xca421940c1858a 0x124c0df83d903f6 0x35ec6a3849901fe 0x22740f4895f034e)))) (q (q (q (w 0x30c0668bfb0f52 0x1ab42f586c10cd6 0x1634387800d114a 0x240464180c1028a) (w 0x740018005058a 0xa143ac40038276 0xc12b865f15ea 0x24040b8870f001a)) (q (w 0x1416284cf0b1a 0xc642a240038276 0xfbc5218304800b 0x190c0948238803b) (w 0x11602281528183 0x161a063c4dd0601 0x336222844707d2 0x3460a08bab0f9d))) (q (q (w 0x1fc2066c3ef0199 0x141c29040eb88de 0x100c1f1413b8a12 0x210209ec58f0b16) (w 0xb244a0415183d6 0x2f5413141538422 0x5c649986551152 0x98c13082330625)) (q (w 0x6e00d814b0086 0x840d681871b01 0x25407f84e50bca 0xfbc59e801c82f7) (w 0x41200ec3050632 0x234c32d81010036 0x1fe40b58afe8037 0x69c0de416b8ff6))))) (q (q (q (q (w 0x6ae452891509e2 0x23220dec59f02e9 0x6fe605835b0706 0x7a63f2895f09e1) (w 0x69a0d4c45b0351 0x335c50f41ff99de 0x8462a08304841b 0xc3436784f904c9)) (q (w 0x69c19d82a7071a 0x24543238d7b08a6 0x2bfc19d4213914a 0x112c5ce887e842f) (w 0xf6460a8264843b 0x87e49986fb0b1e 0x1cac6448bc70ee9 0x1a346b28756845f))) (q (q (w 0x8bc2588b168467 0x87610e88be845f 0x19a049c4590125 0x68c033415782ae) (w 0x1660e880588347 0x19a0f3c1e700cd 0x7b403342038406 0x5760ae806683db)) (q (w 0x19a026c04d00cd 0x14c03341e583ca 0x5660ac806680a7 0x19a0f0c1e100cd) (w 0x7445af423b944a 0x9260e88a788483 0x29da12bc98b00cd 0x7440c2425f83a2)))) (q (q (q (w 0x98e0e889f0830b 0x19a134cb7b00cd 0x25ec033426b970a 0xa765ab806684f3) (w 0x19a035c06b00cd 0x1644033429f931e 0xa9635d80668547 0x19a155cc2300cd)) (q (w 0x1c7c03342b9984e 0xb360e88b108593 0x3382168c1d11a0d 0x1f1c03342f383a2) (w 0xbe668e806685eb 0x272a111c22300cd 0x1dfc033430183a2 0xc5e23d80668627))) (q (q (w 0x19a18ecc0900cd 0x2b0c0334329978a 0xcc635f8066865f 0x19a199c95d00cd) (w 0x354c033410b8216 0xcfe5ed80668677 0x19a1a0cbd100cd 0x1e7403343479832)) (q (w 0xd5e3e68066869b 0x36521acc45d00cd 0x355c033435b83a2 0xd9e418806686bb) (w 0x19a1b5cb4500cd 0x764033417782ee 0xdc64a1806683b3 0x19a0e2c1c500cd)))))))) (q (q (q (q (q (q (q (w 0x25b403343739072 0xe1e27d80668707 0x19a1c6c41d00cd 0xcc033416382c6) (w 0x2ee05d80668067 0x19a19bc1d1066d 0xbc4033433d867a 0xe3e2ab806685e3)) (q (w 0x19a0bfc17f00cd 0x74437b41a5834a 0xe462b9806683a3 0x19a02ac05500cd) (w 0x60403340b98172 0x5c60b880668303 0x19a0dac1b500cd 0xc1c068405b80b6))) (q (q (w 0x34600187a280cf 0x11b21c9cc250f1d 0x721cbc00304aa 0x35c13c401d968e) (w 0x5b40a082610116 0x24040f7865b19b6 0x14c13e8a450b9a 0x44466d41ef872e)) (q (w 0x30945cd87351202 0x7be13e839703de 0x75435281f9096d 0x163448086c119b6) (w 0x1eac3fe87f5148a 0xe5c0f781cf04fa 0x73c61287fa839f 0x15dc2af41cf84fa)))) (q (q (q (w 0x7be029841706c2 0x9f4480811319b5 0x162a0e7c397039e 0xd9a1cbc50d0a0e) (w 0x159c2f7405180a2 0xe6e2b285610696 0x2e5a1d8c4530841 0x12644dc43b79472)) (q (w 0x7945eb88ac8773 0x944fa8075021a 0x2cfc5b0813f067a 0x13f413582c90a0a) (w 0x17445b08136804b 0x9e2012c4fd004a 0xc1c67e413781ca 0x19e03385f2867b))) (q (q (w 0xc121e2c0530bad 0xbc33c431b8636 0x1772017c5cd11a6 0x2d4412e82d303e6) (w 0x196c2c6866b05ca 0xc3410b43c78b9a 0xa040338080842f 0x229435685cd0cb6)) (q (w 0x206171834480cf 0x1e34140c0690f31 0x2d21a2c003039e 0x2ac09243c9839e) (w 0x4de0558136824b 0xe720dacd9f0369 0x173433a86950dfa 0x295408b88050226))))) (q (q (q (q (w 0xc9437443d181a2 0x4960298124864b 0xf560e780030f81 0xf44001838900d2) (w 0x7be0f783d087b7 0xac2f683cb00d5 0x9cc00c8a69024e 0xa7403b872101ae)) (q (w 0x14ac18c830504f2 0x1fea00cc0530156 0x1a4c3bd402b8d02 0x35c034806b9076) (w 0xac0a280ab04f2 0xf5428083db03de 0xc0c4ef857a80ef 0x6414e831900f2))) (q (q (w 0x14c1e880770a56 0xf541ed80ab04f2 0x1c1200cc3d10b9e 0xc9447a829d01ae) (w 0x14c1ea8019026e 0x243c192401987b6 0x9140ab831280ef 0x9e414e807916c6)) (q (w 0x1da06bc0530156 0x14c1e880d7026e 0x661ea801907b6 0x353203bc3d5036a) (w 0xb144dc81578b9e 0x1e3c2cf807702fa 0xf5400c83d10006 0x1de00c83d5024a)))) (q (q (q (w 0xce416282751121 0x140c15285350b3e 0x1e3c00c83d500ee 0x1dc2eb80530006) (w 0x1de1ea801902ba 0xe2206bc0d7123d 0xccc0508d77061e 0x19cc48a87970456)) (q (w 0xce413a878f16de 0x35c02d874f028a 0xf541e880770006 0xc06b83c50032) (w 0xf4400c807702ba 0x24b42bc401987aa 0x4644028a3906b6 0x343c4288113022e))) (q (q (w 0x97a02dc0d10032 0x1de05888f51b12 0x4746b58b9b0b09 0x48439640a18006) (w 0x1bf4173874b03ea 0x64050876b0586 0xc2c6866b0f1e 0x73c3c682810143)) (q (w 0x2fbc39940d18006 0x35e0e78111021e 0x32c544837f09c5 0xb0c49686cd0942) (w 0x19ac45289150c1e 0x4543a841258b1a 0x1dbc16186fd192a 0x19ac0e787db01ae)))))) (q (q (q (q (q (w 0x35e06880190b1a 0x35c02d80690aa5 0xa240f88c4682fb 0x2dc435485df15ba) (w 0x151c0dac2c516de 0x9d452641ef8f6a 0x19ac00c81ef16de 0x5f4034858d0e1e)) (q (w 0x16c2e780d101ae 0xb142b5819e83df 0x17541a5855115ca 0x2134424819100ee) (w 0x2a3437385cd109e 0x1a402d81cf0b9e 0x34406b81ef02fa 0x194c14c40778032))) (q (q (w 0xa2c37e8422833f 0x1d92122c58d0cd6 0x67c0898245022e 0x1a403b802d009e) (w 0x3442e6864302fa 0x1de00c81ef01ae 0x1e5a068c2c51219 0xb1457f890d177a)) (q (w 0x1e3c48f879906f6 0x265a06bc00300ee 0x252206bc0d70006 0xc7c49881b90696) (w 0x26c069417d8322 0x178c2ff86090bf6 0x35c40f881f31696 0x19a41878adb0d52)))) (q (q (q (w 0x5f40a282c5099e 0x19ac32186e7075a 0x6ac45986ad122a 0x22942c685cd151a) (w 0x35c3d0879b0f12 0xdec0e780190f1e 0x1e6204dc00300ee 0x26e001809b0142)) (q (w 0x3432050c1cf016a 0x3943778a370a52 0xbcc1b080ab02c2 0x34e04d80770032) (w 0xa540148207010d 0x2fc20a812714d2 0x1e4312815b175e 0x104c1f98d0d0b7a))) (q (q (w 0xc7c5ce80b1157a 0xa6069809b00ee 0x1e9453a8a0d0409 0xa40158145058a) (w 0x1dc1bd80d30136 0x1d72043c05b0142 0xb142cf810f0d8e 0xac0a2808700d6)) (q (w 0x16c069809b0052 0x117c03b40298142 0xa602d80a10052 0x19a4395810f0ec9) (w 0x313c0fa87350f4a 0x3944d7802d009e 0xdec2e686430156 0x26c03b80290032))))) (q (q (q (q (w 0x330c068402b8142 0xa4015837b1006 0x43c102406b80ee 0x5f40a28421058a) (w 0xeb465489ab02d6 0x22cc32187010dce 0x17340d5858d151a 0x641c5837b00d6)) (q (w 0xac04d80770a2e 0x23fc027873e8057 0x1962035c0e5135e 0x43c10e875d0516) (w 0x1ac41d8d330ef6 0x213c2e681910cea 0x145c00c802b0ff6 0x28404d80770052))) (q (q (w 0xfec05e816e8057 0xac050809b00d7 0x9d45cd8c98810f 0x6ac4d58a4d0222) (w 0x26c05080770032 0x17203bc0870056 0x212442785cd0322 0x6403b81cf0ff6)) (q (w 0x16a00cc02b0052 0xe6200cc0190b9e 0x643484029989e 0x1cac16180888057) (w 0xa9c5a5405b8e7a 0x1aa4162866700bb 0x35ac6124077899e 0x21e001878f0236)))) (q (q (q (w 0x2dba044c11d0689 0x163433580891ad6 0x1782044c0030f1e 0xa24160846108b6) (w 0x35ac5cd409b850a 0x6405481808143 0xecc09581cf0f1a 0x643c9811d0f32)) (q (w 0x22400180870e5a 0x2246b583928113 0x26c46040898006 0x1e243ec8b510562) (w 0x1e641d987990f36 0x109c3c9878f023a 0x1cb404481f50032 0x2240508003010e))) (q (q (w 0x21e00180870e5a 0x73c3c6852f0671 0x1dac1ed878f0586 0xe12044c003010e) (w 0xb5427784f1075e 0x178c09087990c8e 0xa240fa81f10e5a 0x24044608915050a)) (q (w 0xb0c3cd8789114a 0x6400187930f1e 0x1dac16189011ad6 0xc044878f010e) (w 0x21e1c083528007 0xc07280ab06e5 0x26e0348b0e8113 0xf240888cdb0112))))))) (q (q (q (q (q (q (w 0x18842e340898006 0x167c354828903ee 0x1cfc17384050966 0x1fec3da877b19a6) (w 0x19ac360870f098e 0x51466d80190b1a 0x2861e4802b021e 0x26e0878cdb0135)) (q (w 0x1b1a050c3c90142 0x1fec3ae82c50b3e 0xf240158069017b 0x1d7205fc5470142) (w 0x1b045ba87fb018a 0x1634062c0190cd6 0x2242a380a1017e 0x1a41e440a18006))) (q (q (w 0xf74150851e817f 0xc34333818f1666 0x266442782c50d52 0x1fec3da881d109a) (w 0xf240158145017e 0x22f42c6870f0cd6 0xae00c8aa50dd6 0x1634015809b0189)) (q (w 0xc04483c90142 0x1c3c32380768057 0x1f7c2c6866b0d82 0x1f6c3d487e70fca) (w 0x6d203bc019039e 0x1c3c33587fb0f6a 0x1dc2a380690b1a 0x10040e340898056)))) (q (q (q (w 0x17242c485371696 0x54c2cf84cf058a 0x213c0c88555069e 0x1ed440e884d1332) (w 0x1c3c38087fb1092 0x2a9437588bd0b1a 0x26e00c89330df6 0x77445982850025)) (q (w 0xecc5cd87cb09a6 0x1fd439a803b03ea 0x22942fb80190ffa 0x1734321858d0cd6) (w 0x1ce46b787748027 0x224034809a8143 0x1ae2015c02b00ee 0x5743b787db1906))) (q (q (w 0x13408a83670222 0x2261e881cf0006 0x1aa425484610bc1 0x19d40fc81f7095a) (w 0x173426788b309de 0x1f943ef87330766 0x73c3ed87a90fce 0x157417a409b8032)) (q (w 0x34341ae8c03092e 0x2ac03680e50172 0xc1e880190706 0xbb430240bf82ba) (w 0xd7405882ab0172 0x26c05f85031592 0xac00180190112 0x32c1c6408987a2))))) (q (q (q (q (w 0x1dbc23282c30942 0x1f6c3f287e30ea2 0x454088836702ba 0xc1e881cf009a) (w 0x2a6c6758320809b 0x2b242ac858100be 0xbd412b853f051e 0x2e4686813f06ae)) (q (w 0x641c183390156 0x17e0ae800307a2 0xb1c22280b905d9 0x14cc1ae80b10556) (w 0x57402f85031592 0x64044804d0792 0x1361e8802b0006 0x1b445f8adb0179))) (q (q (w 0xac08a8111073a 0x11d4399402b8006 0x18ea02fc1cf0fb6 0x24046b683d90416) (w 0x267c66d81451a2a 0x64052810f098e 0x1bec2c686c101fa 0x74411740899266)) (q (w 0x642c686c10112 0x134015800300be 0x1fec23a873e80bf 0x134015805f0113) (w 0x17e03b804c8057 0x49203bc1150419 0x2944644874d0ebe 0x2f2c1ce409b88ca)))) (q (q (q (w 0xc015811100ee 0x1dec1618b0e80ef 0xac08880770ff6 0x43c06240778006) (w 0x163403b80030173 0x119400940bd8056 0x7d41d980288027 0x2d2402d83070076)) (q (w 0x114c04d8145014a 0x284225858d0cd6 0x2f400c81c90026 0x17c015804d0006) (w 0x13403b808900ee 0x4c2e783d08027 0x207456d87748027 0x4c03583d48033))) (q (q (w 0x163405c40298006 0xa600180290222 0x2932015c95f15fd 0x240413a80030026) (w 0x173c1ea802919b6 0x4e14b800387a2 0xa6001836114f5 0xa01dc10b0005)) (q (w 0x2d6c4f3404d86d6 0x16e001858d0cd6 0xc15d807b06c9 0x1de10d800280bf) (w 0xa044c2210005 0x684001409b85b6 0x2e60d180028143 0xa05ec22d0005)))))) (q (q (q (q (q (w 0x38400140bf81d2 0x32e0738002818b 0xa068c2af0005 0x38c00140d381b2) (w 0x36606e800281af 0xa06ec2b30005 0xad400140e1856e 0x39615d800281c7)) (q (w 0x862073c0130335 0x4c10a40e98026 0x42e009819681fb 0xa06ac01301a9) (w 0xaa4001411b833a 0x4ae16e8002824b 0xa0a9c2ad0005 0x1c540014161934e))) (q (q (w 0x5be4fe800282d7 0xa0bec9610005 0x92400141818482 0x64650e8002831f) (w 0xa0cbc8470005 0x4c13f419b916e 0x67e5c08002833b 0xa0d0c013145d)) (q (w 0x9a400141a39392 0x6d63c580028357 0xa0d8c0130361 0x2ddc00141b98c7e) (w 0x7265548002838f 0xa0e7c8870005 0x2c1400141ef91b2 0x7e64f1800283ef)))) (q (q (q (w 0xa102cb070005 0xae4001420d8d66 0x8664588002842b 0xa10dcb0b0005) (w 0x4c5fc421d91ae 0x8b600982fa8443 0xa013c0270005 0xb44001422f859a)) (q (w 0x91667d80028483 0xa124c9b30005 0x2704001426985f2 0xa064f3800284ff) (w 0xa111c2230005 0xc04001428598de 0xa5668d80028517 0xa14bca810005))) (q (q (w 0xc740014299934a 0xa861948002853b 0xa152c32f0005 0x4c69342a98662) (w 0xab619d80028557 0xa157cb2b0005 0x3b400142b3918e 0xad61a6800281db)) (q (w 0xa15bc7b70005 0x42400142b9937a 0xaee47380028213 0xa160cd3f0005) (w 0x255400142c39572 0xb1e21b8002858b 0xa166cabf0005 0xd6400141c18382))))) (q (q (q (q (w 0xb56602800285a3 0xa16dcb430005 0x4c1df42dd8e76 0x7660ec800285db) (w 0xa179c3710005 0x165c00142f9953a 0x7160e2800285f7 0xa180cb830005)) (q (w 0x1f14001416382c6 0x2ee05d8002860b 0xa083c1070005 0x89c0014313871e) (w 0x6960d28002844f 0xa079c0f30005 0x5e40014319942a 0xc76320800282f3))) (q (q (w 0xa192c0130c5d 0x3d400143298fba 0x8a6114800281eb 0xa197c8e10005) (w 0x4c0a7400384b2 0x5ee009817a829f 0x34620dbc013036d 0x4c00d42598026)) (q (w 0x4e00983c68037 0x6e411dc23b027d 0x1b943b741b98602 0x1f9c003876e8663) (w 0x2fc07243338f52 0xf0c2a083908677 0xfdc1598a5b0a1e 0xe441f88210868b)))) (q (q (q (w 0x12641d68191171e 0xd140a281a71af6 0x2e40b1809b027e 0x1d1a108c58d0d82) (w 0xcc21a2c3f718a6 0x9441a2814507da 0x19ac3608211050a 0xd407182bd0b1a)) (q (w 0x5142298b588423 0xcc65b98bbe84a3 0x229435683f704a1 0xdd4108836507b2) (w 0x84605c80e3057a 0xe743c4879b000d 0x2fc10840078d3e 0x64424c8d408423))) (q (q (w 0x5c2128c14500f6 0x9443f287990132 0x296c1ab8575028a 0x1ec04481f90322) (w 0x344105803500e6 0x87a068c211024a 0x642092c84f1332 0xa84180807b136a)) (q (w 0xd40b1833b017e 0xe7c1c8417181a2 0x8ec24b8a5b062e 0x39403d8357027e) (w 0x2fc0b1805f0602 0x3460b880d1006a 0xcca019c5ed0065 0x1e2e688d3000e))))))))) (q (q (q (q (q (q (q (q (w 0x5c614a82b70489 0x6c4017809706dd 0x1cfc41688a91202 0x1ed44278999024a) (w 0x5b401680690f32 0xbe1c580ed00a2 0x22fc0458d470555 0xadc0a281610532)) (q (w 0x92415e818b005e 0xc4c16e811b02e2 0xaf463880d1006a 0x16f2017c0d10492) (w 0xd9412482bd0a5e 0x34401780518626 0xaf4070402f817e 0x49628081d881a3))) (q (q (w 0x1fac3f187e10fbd 0x5c6522878c82c3 0xb1a0c8c5010355 0x173413e81b18cea) (w 0x19d42d9828083b3 0x1f8c2e68aff02ea 0x2e42a381d90fce 0x6c42e641d9805e)) (q (w 0x13ba0d8c1d90cba 0x102c171853703f6 0xfb427a859f0f96 0x2104421873d148a) (w 0x173433a87b3107a 0x2a9445e858d0e02 0x1ec24f886083b3 0x163436080d901c6)))) (q (q (q (w 0x19d41f682bd039e 0xb641ce42118b9a 0x19d41f68211043f 0xcc0ec82118b9a) (w 0xbc0d880fb02c6 0x1aa43e585e283b3 0x118422d82010cea 0x34a41da85cd0ad6)) (q (w 0x1f8c399841115fe 0x7643d487e70fda 0x6c407d81630066 0x69c0a241d9805e) (w 0xaf413f8b01059a 0x1b042e6867507da 0xbc0d884ff0b1a 0x1f2c17141d983b2))) (q (q (w 0x116c26b82010cea 0x34a41da85cd08c2 0x1f8c3998aff093e 0x7643d487e70f1a) (w 0x6c407d81630066 0x82c0714163805e 0x26642cf858b03b3 0xaf436e831d01b2)) (q (w 0x58c49986fb06ea 0x2bdc17141638362 0x210c1f684f503aa 0x206c3d9883d1082) (w 0x1b042e686750fc6 0x80655288bd0b1a 0x18e408542118422 0x57c0ea84c5035e))))) (q (q (q (q (w 0x1fb43ef859f02c2 0x234c10082110fce 0x1bac2c686c10b9a 0x2bdc352410b954a) (w 0x1e7c3c9899503aa 0x42c3c687890f36 0x2a9445e858d0d82 0x42e0d88163005e)) (q (w 0x193c0a380e911ed 0xfb40ea86a905c6 0x206c3d9883d1082 0x1b042e6865b0cea) (w 0xb340a240e98b1a 0x3a427f8aff08a6 0x2ab4229899a81d3 0xd4461a864715fe))) (q (q (w 0x1f9c3f687e30fbe 0x42c2c686c101d2 0x3a60d88163005e 0x26416981b7007d) (w 0x6cc0ce87e1029e 0x1bac522804502be 0x2a9432e88d30cb6 0x207442783750b9a)) (q (w 0x213442487b51076 0xbc07487e50f32 0x20b2022c1b102c6 0x26ac60b839b07c2) (w 0xaf409282f50396 0x9a411380d901ba 0x140415680b9008a 0x114034802f1076)))) (q (q (q (w 0x1c0c1a182f081bb 0x1e413682050496 0x7bc1c585d100e2 0x374076822b052e) (w 0x376022802f0172 0x70c2528569047d 0x14dc1ef80fd0c96 0x167c3548abb0b16)) (q (w 0x1c042e6867504aa 0x1bec55288bd0b1a 0x20ec424884d1266 0x3740348999109e) (w 0x10ba017c045005e 0xbc17c40e988a6 0xbe02280dd09fe 0x1ec47480f705e5))) (q (q (w 0x32c15482a50542 0x69c2b186c4808b 0x2d4249849908a6 0x51413c808b00ea) (w 0x37601780bb0196 0x131c229810f0465 0x1bec36083730662 0x16341ec80751296)) (q (w 0x51406e83651266 0x140405d80450196 0xd2c3d640dd805e 0xdd415e81f9033e) (w 0x11406e884d109e 0xb42022c02f0a02 0xa8c06ec19100a6 0x42e01780bb008a)))))) (q (q (q (q (q (w 0xf840de83511559 0x1b040a281ff0402 0x24cc37d882f0b1a 0x7f2092c0bb01ba) (w 0x20741868bf307c2 0x1f94426883b109e 0x24cc4a586fb024a 0x11406e81450216)) (q (w 0x132022c02f0176 0x136022802f01ae 0x13427f804505f5 0x32c09b8050808b) (w 0x1db2026c045005e 0x9e404580a5117e 0x1a441d882d0342 0x14605d838b01da))) (q (q (w 0x1c9428f85af1575 0xbe427a88bd07c2 0x20ec27f884f154a 0x376416884d061a) (w 0x207406e81a104d1 0x2ec026805100d2 0x2272017c045005e 0x22942f581451672)) (q (w 0x1fbc042802e808b 0x229a026c02f0b9e 0x1460a28c391a26 0x1d5a042c8ed1275) (w 0x240206ecc791446 0xec02640d181a2 0x229a017c02f0b9e 0x22942f581030012)))) (q (q (q (w 0x257c1f08da08013 0x1ab40a282671222 0xfec462404d914a 0x6540ea410b843a) (w 0x18e03180e2824b 0xe1c01680450f45 0x174405c850307fa 0x46c044813f02b2)) (q (w 0x32f2022c02f00c6 0xc1c22587cf06da 0x14cc5758535005a 0x5644fa8341070e) (w 0x1ec0448365027e 0x1a64281811b005e 0x18c02280b9114a 0x35d2022c063017a))) (q (q (w 0x19d402280e1057a 0x198c15940458b9a 0x18e5ce83490632 0xe8c07c88df0935) (w 0x4de0b68533005a 0x51e1f6827d19a9 0x1e64476845312a1 0xe7409b8141028e)) (q (w 0x140c164813f0432 0x4de15e811b0172 0x257c3f284b11219 0x7842be414f8ede) (w 0x4dc0a74161805e 0x140c164813f0432 0x51415e811b0172 0x140c03181610b9e))))) (q (q (q (q (w 0x4de01780450172 0xc7c4f481e50dd1 0x267417541618172 0x2644d582bf04fa) (w 0x26ac0a7849b02c7 0x46c164813f0432 0x140c0b08145057a 0x38c09b85cf0172)) (q (w 0x4fc0448045005e 0x46c022802f0592 0x51a09bc0b90a06 0x53c28189f50282) (w 0x4fc04d82bd0776 0x46c05c85030592 0xd941fb85cf028a 0x2e409b8045005e))) (q (q (w 0x173c4d58adc826f 0x5b618487de828f 0xaf409b809b028d 0x140c164813f01c6) (w 0x46c01780450172 0x1dbc0648b9e826f 0x1e343f687df0fc6 0xb24044813e8323)) (q (w 0x46c01780450a06 0x126a044c0b9026e 0x53c0a2813781f2 0x173c294844916fa) (w 0x4fc194838304d6 0xb403d8073057a 0x5e415282a10602 0x2240178045067e)))) (q (q (q (w 0x5140b1814e82f3 0x1dac25389b882c7 0x67647687970b3e 0x53a0cfc08901c9) (w 0x51424c85cf026e 0xb403184930256 0x6e415e807b027e 0xcfc02f80e10602)) (q (w 0x4ac0a3405f8a06 0x38418082bd027e 0x1f9202fc05f067e 0x1f9c3d4814501d2) (w 0x11402f819e80c7 0x17e0bc8089005e 0xfe45ce88290b31 0xbec0d281228113))) (q (q (w 0x1f9424f86c881d3 0x16641ec8bc10fc6 0x160418185670d2e 0xb418383a10722) (w 0x5fc29f820304ae 0x2e401985cf01d2 0x2240a282bd0236 0x353424d40338216)) (q (w 0x2240a2810b0066 0x173c18280bd057a 0xce022802f00be 0x22602f80b90306) (w 0x3a612983f90b31 0xa442c08065016d 0x1a5c18187210dda 0x80c02b83f90b32))))))) (q (q (q (q (q (q (w 0x3a409f817f0a7e 0x38c08d8045005e 0x642032c0b900be 0x1bb42c040b79a46) (w 0xc8417e8a9b01d3 0x56429f820304ae 0x19405b809b027e 0xbc07182bd0112)) (q (w 0xcc08d80b9008a 0x17c0cb805f017a 0x1e5c2538c868067 0x11467f87ee808b) (w 0x51406c80bf073a 0x2e4281802f07fa 0xca022c0330186 0x3ac453405f817e))) (q (q (w 0xc9c37f87a310a2 0x1e41ce84450896 0xcc061807101b2 0x1a6c597406580be) (w 0x1adc02f8065028a 0x30c02288a50bd6 0x2442022c0b90066 0x185c2b189850906)) (q (w 0x19634f80990c2a 0x26ac03280630fc5 0x2fb424d4063828a 0x3642e789ab00c6) (w 0x30c0178161028a 0x11405c85030066 0x8dc057406380be 0x36403c89ab088a)))) (q (q (q (w 0xcc06185cf00e2 0x18c02f80450172 0x19667f816c808b 0x1944768d4d0e39) (w 0x229c28d40658b3e 0x22644e811d09aa 0x173402886750109 0x1140a280650112)) (q (w 0xcc061805f00c6 0x30c03f40458172 0xfb2028c0450066 0x19ac36081a7063a) (w 0x2b52031c69f10ee 0x1f8c4af87e505b2 0x18c47689ba80cb 0x26ac0a2859d00ca))) (q (q (w 0x2fc31a81b5073a 0x30c02885cf04fe 0xbc022803302a6 0xcc0a9827e80c7) (w 0x9f44f0407f808a 0x112c4d58191015e 0x1e40da84450b3a 0x54c061807f00e2)) (q (w 0x173c03180b90066 0x11602f804500a2 0x1fc4d58007015d 0x173c02f8045028a) (w 0xcc061806300a2 0x1e422440078172 0x1c02d404580e2 0x16e31a802e80a3))))) (q (q (q (q (w 0xaf42e781630339 0x1fe06c829d00c7 0x14401980bf00b6 0x79c2f6805680b7) (w 0x6ac0228a9f03da 0x14402d805f00fe 0x66a022c033000e 0x36402880bf00c6)) (q (w 0xcc01780070c6a 0x348c15e819a80af 0x1c01980d90322 0x11602f8057008a) (w 0x16740a280f900c9 0x14a42cc84490776 0x1c403c839d057a 0x66c01687b1017a))) (q (q (w 0x2fc0f38ba701b2 0x11401780510b9e 0x166202bc033000e 0x4fc112817d00f2) (w 0x14419f80570c46 0xcc0038045005e 0xbfc34b857e800f 0x5ac09f82c50642)) (q (w 0xe2c0fb816f055e 0x8ac52c811b01da 0xec003403382ba 0xb5412381ce8077) (w 0x140c564852d027e 0xec0ae80b90236 0x15f2022c02f000e 0xad43118347042a)))) (q (q (q (w 0xec0ae804503ce 0xca01dc02f000e 0xce40e481c502ee 0xbc003803b0456) (w 0xce03a8278800f 0x1a01dc0d7000d 0x348c0a7404580fa 0x14607082bd0256)) (q (w 0x14408b8c8301a1 0xec05d81070236 0xcba028c007005e 0xc8417e8a9b01d2) (w 0x14fc101825700a6 0x46c09f815902fe 0xbc02880250176 0x65a012c045000e))) (q (q (w 0x144003802501ae 0x197408a84c6804b 0x245415e89011906 0x94c2cc8033114a) (w 0x88c04d85cf044a 0x9405d8145026a 0x35c022800700a2 0x14c30e4025800e)) (q (w 0x46c01d829f04d2 0x57400380bb020e 0x9402a802f004a 0x2a0a003c02f000e) (w 0x24cc32a825d147a 0x1e8c06d8754804b 0x5ec081402f800e 0x9bc09840339152)))))) (q (q (q (q (q (w 0x4a4019403b9082 0x2a9449a88a50bd6 0x1424097804a8067 0x14ac18385230a4a) (w 0x52c55288bd0116 0x9f41308043005a 0x19540a585470066 0x982022c0071266)) (q (w 0x83c52286c3059e 0x195465e881f0f5e 0x14601e80491266 0x1140a2827d1885) (w 0x52c499865500a2 0x11600385470066 0x16dc029c3350101 0x9f41f6816714de))) (q (q (w 0x1ee442a8c410b3e 0x16343358701008a 0x116280802f0576 0xfb42db80530b71) (w 0x14e13e866b0e02 0xaf432a81d911ed 0x23b40a589011266 0x11600380450f3e)) (q (w 0x1f8c1e78a371979 0x147413780230b6e 0x1ea40a682930a32 0x8407340238fce) (w 0x162c1ec802303be 0x18cc32480fd0486 0x3040f88b4b0d86 0x1f9c3d485470206)))) (q (q (q (w 0x229434c85eb0b9a 0x2a9449a858d0e02 0x12a011c9330df6 0x1aa401180558086) (w 0x1e342cf858d0cd6 0x1143d487e70fd6 0x14240984045800e 0x13d4662818715ee)) (q (w 0xcc04a8193031a 0x24d4454812909ca 0x52c1078aa5117a 0x12a02bc9330caa) (w 0x1634380827d1272 0x4b402b80430b3e 0x24cc32a827d04ba 0x7cc02940578296))) (q (q (w 0x1ee442a859f148a 0x15e003858d00ae 0x2c2b5801f0b35 0x2e272887304ca) (w 0x37c00888ed04c1 0x2bdc4fc820f0016 0x1e7c3d089950296 0x22f402b87890f36)) (q (w 0x2e4998655154a 0xde42fe401f800e 0xbb411a8add0b8e 0x534008848080af) (w 0x22a4081860d00ae 0x162c38788a50bd6 0x22f429b89330df6 0x15e2c68701154a))))) (q (q (q (q (w 0x1f9411a81fb15b9 0xf42e782ed032a 0x162c29b80570086 0xcc45b9859f0fda) (w 0x1ea43f387eb0f1a 0x1c0445e86fb003e 0x1142c68aa51266 0xe52022c02f000e)) (q (w 0xea41d683d30796 0xb400387e900b7 0x18e0c5830080bf 0x76a032c14b06ed) (w 0xea038caa5126a 0xb5c41181010fd2 0x5240a18531005a 0x1c446087370bd6))) (q (q (w 0x8c400388a506ee 0x1e7c42a87b9008a 0x96c137813c8077 0x75c4548b390206) (w 0x22942f586850292 0x77a03ac9330df6 0x2a9449a80750596 0x2d2c361862709ee)) (q (w 0x11411880070076 0x1e7c42a87b90a8e 0x39a01dc04500c6 0x142031c02108ce) (w 0x281c292830700be 0xdc52281f303e2 0x8c40198043007a 0x52c2a3802f008a)))) (q (q (q (w 0x2a9445e88a5122a 0x76203ac0070076 0x1d404288f70136 0x1634335814b008a) (w 0x1c01d89330caa 0x6f43f487e28077 0x8c3f2802d1772 0x1f9c2a38231113a)) (q (w 0x1142cf80070f1a 0x7c011c03b0fd6 0xd2c56b8300803f 0x2ee454b83cb074e) (w 0x1e3455286eb005a 0x167c02b403b8fda 0x24cc37d803b0662 0x1e343f587e70f52))) (q (q (w 0x8c00f87ed16e6 0x7e0228007005e 0x258c24f81a9061d 0x8e43b86c10c2a) (w 0xbe00f80c31a05 0x363c16581bb0139 0x105c42080d90f02 0xb401b87430796)) (q (w 0x1ee42a38231005e 0x1c684882310aa 0x14a017c01f0186 0x59c2c6803b8b3e) (w 0x1ee442a802f1882 0x12a017c5010576 0x11601b872f0e82 0x1d640f87af0095)))))))) (q (q (q (q (q (q (w 0x27e409785070095 0x1141e583a9060e 0x151c019802d0012 0x1d40038aa5117a) (w 0x342401780330012 0x151c00f80c3000e 0x1e5c0ab8484805f 0x15944f980338696)) (q (w 0x1d6280801f0186 0xf2c20b8033074d 0x13940fa802d0e5a 0x1c03a818b00ca) (w 0xce3cf801f0186 0x15941b180c50109 0x7c272818b03c6 0xcc2c6866b0a02))) (q (q (w 0x1c3cf88a50d6e 0x61c5a54065805e 0x194020804702e2 0x195410780330f26) (w 0x52c45289330d6e 0xbc3c4879b0f3e 0x173c3f2402f800e 0x1f8c1a588850067)) (q (w 0x40c0168417074e 0x1ccc2f586b70796 0x34241d588a50fbe 0xbc3d487e70f1a) (w 0xbe00f80c3000e 0x40c62880db000d 0x22942f5801f0186 0xbc3d18007005e)))) (q (q (q (w 0x1060168070805f 0x2e003802f0015 0x40c3f387a90095 0x234c005878d0012) (w 0x1c00f80c30b9a 0x51428888268013 0xb4453869f0116 0x2e2e688d30092)) (q (w 0x3274228811f10a1 0x9f4130401f908a 0x229c34f8772805f 0x2912023c5cd11a6) (w 0x982028c05103ae 0x98c003406583ae 0x1e629881dc80eb 0x19203eccab0289))) (q (q (w 0x173421d807f8cb6 0x150c003408584fa 0x77c0d680628113 0x24e401d406383ba) (w 0x7cc380827d0b3e 0x163432180790252 0x145c00388a90b9a 0xee0f9803a80f3)) (q (w 0x1b4c24a8c790771 0x26e06682fd06be 0x5c203cc0790011 0x16343cd87890076) (w 0x145c00380790077 0x144003409d8012 0x145c003803b013a 0x9dc55a40518012))))) (q (q (q (q (w 0x37c0ef409d8d86 0x163c12d8062815f 0x1d455e84f307b2 0x25408187bd028a) (w 0x190c37d808b0132 0x173449988a90bd6 0x18e2a38007114a 0x18c281807500f9)) (q (w 0x1c206808480c7 0x1f6016800900a2 0x1f40a2801f1b25 0x30c07f87bd0fd2) (w 0xe2c28b80070016 0x240288063005a 0x6141f0833c803f 0x51407f8035108a))) (q (q (w 0x7c28180750016 0x24028800700c6 0xc5412684e88017 0x160c026832b0852) (w 0x7e0a289330df6 0x884104809d1321 0x51421c83e10f66 0x1fa403e8307105e)) (q (w 0x1bec06180ff00be 0x11c35689150cea 0x2c45285cd1266 0xf4016800900a2) (w 0x1c03c80370086 0xde01c884e806b 0x8b401781d71321 0xd2c01b835508fe)))) (q (q (q (w 0x196c37380c30a26 0xb42e68a8d008e 0x2644548043007a 0x1c2818263028a) (w 0xe2c00f402f8b9e 0x10c01e81450132 0x2140908044803f 0x22a4021802f003e)) (q (w 0x51404c800b0a2e 0x14401a850304c6 0x1c01d80070012 0x156a005c0090a2e) (w 0x173433a87370d52 0x1e343f387a903aa 0xcc3ef88a5122a 0x7e00580070fde))) (q (q (w 0x69a017c00b0fdd 0x1f944af8d7b02ca 0x1c042e7859f028a 0x2e74017858d0d82) (w 0x145c0058327003e 0x36412440098012 0x173424585428017 0x28409f401f8092)) (q (w 0x9cc072816b02b6 0x3bc2e8402f84da 0xd635486128067 0x91201bc2e306a5) (w 0x15c55d403b84ea 0xa0c01b89008087 0xde45289150702 0x7cc14182e305c9)))))) (q (q (q (w 0x1b04022c08703e2 0x55405740478cd6 0x1360f986c30c56 0x82c31d83d90a29) (w 0x2c6c2c54051805e 0xe5c354859f0d86 0x30c094802f0416 0x19d432186fb0116)) (q (w 0x24cc2a18d09003e 0x151c02485170b9a 0x61c315818880af 0x4a40f98b4b0d86) (w 0x15e02b800680bf 0xb8456e800d00b9 0x245432388fb0b6e 0x16343878701114a))) (w 0x167c2e686750d52 0xbb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,801670972859211799),(2,8670938105125499658439),(3,46),(4,12215107699),(5,12617965725),(6,25502195772),(9,282280554168840128482819489826),(10,8892371075658583056529),(11,534850550051423518200377278608),(12,1008919576698355790),(13,130870426294833415283007510),(14,7933032308978427805810),(15,824202165739708447),(17,10588953574146885558363),(18,69519064483546403141206063),(19,1085496714423672977),(20,129207314800754),(21,8265105215404204843062),(23,8671010146774672425110),(24,1288072927291629590),(25,1966195),(26,6490618688681262000558013761675270),(27,30226724514524591523381273),(28,986341650546810902),(29,14429904953),(31,282282671080436168423507222554),(32,78618302996522),(33,157910128074227728678261629198214210248718),(34,7140200492337255147132708664393753),(35,1020092819095667873857650573337),(37,3689560502618174906374),(38,411078879733990671016301320377988903190534),(40,7505073454993128910613340721692787),(41,124523639524354046875205666),(42,450385803542257679),(43,8671010146770443952159),(44,113259362508847),(45,58490920415055204805552838854291095567),(46,34760380886604223374286882),(47,50180425894264476946824897506767388678),(48,8523382168583599997042),(50,93693817303194937204064271),(51,1040379898273128473),(52,15436537953),(53,120408805466226),(54,127008291610783),(56,26391433527310),(59,12282405043),(63,130868286256344784326279183),(64,31738066351074601834184738),(65,63777580449840),(68,5301854230),(73,63227757518873),(77,319903810806440524783372761238701553074232),(80,15772000427),(89,3724368744993824620565539639631365104503808014),(90,12215115830),(94,1466482),(95,1794203),(96,15975330754186642186254),(98,14698127515),(99,7707602883516972974824244885725256),(101,14698143899),(105,10671595675),(106,1270064574820999178),(107,1302683),(109,1080977722236592159),(110,927827295346475063),(112,12617859226),(113,12617924762),(114,11946770586),(115,1342130966025822218),(118,12281856078),(120,896303953507817708089764036648),(121,100616723734642),(122,6567734475372695437326),(125,240),(126,168228903354419),(128,157232243359766),(129,157232243359758),(130,157232243326990),(132,100615649935474),(146,106389161911794706130485254),(148,166029410197518),(149,12684992669),(156,124523049178988697696329757),(157,196819494412326),(159,12081004712),(162,1753174),(168,69521278376587316397596698),(175,1288079526508879883),(180,8080367521303252688919),(181,12416622746),(183,100616455241842),(184,100066161721374),(185,435608955238972847604334823372807269957642),(186,522475837602930779),(189,262474420197709230964178378775),(192,15705202735),(194,1040455772025569327),(199,8486331036854419079215),(204,393261),(209,10671562894),(211,193520556802135),(222,517972237975560283),(223,8523382168583600185458),(224,100616924930162),(227,12282282134),(228,124257230577778),(230,1040418382992457758),(231,1540247),(232,927842139223859247),(234,1837662168725332047),(244,1008923976489730102),(245,968327252305764378),(251,101167352037490),(252,14698496188),(259,103916131229846),(262,1040432681274671254),(265,282282671412527107397051342890),(267,34458186338709410604048463),(269,129207314604146),(271,1278013),(275,1499315),(276,103366442541170),(277,12282388594),(279,1035928529676419119),(284,130869909538296972991258638),(286,1000370411501817269607763140642),(287,7718404188),(288,126458267099183),(292,12617965722),(295,10201333784),(300,34458075482579291158675490),(303,1035928531555762223),(305,8523413693780991590447),(311,14942272545964605792262),(322,98967993155738),(323,3154452505),(325,128654807089199),(329,31133529438104465258635274),(333,8892389116448727556303),(339,1824012831176761416),(344,53331616178190),(345,14765744343),(347,101716369662106),(348,103364764582030),(349,132506923581613),(352,100617461899414),(353,120409141166239),(357,1823983689890258959),(365,1022417732069671027),(366,14698340522),(374,1992482575181083131910),(375,10552596076484711604255),(397,1040448076048335047),(401,986406528108871734),(402,4206249492763375951903),(403,119309226369078),(407,12617769074),(411,71032915266509249379713071),(436,819741454112309264),(446,1053962723757842546),(452,132501755133982),(459,203417369485362),(462,1277980),(466,47833453633558),(469,450385803542257681),(472,34760380900124920679948366),(475,131953610326063),(477,100066161819678),(480,2109618216107070640644553686974498),(486,67707889498574073931432023),(487,12322780866295170981919),(491,157907967936742849637940894854510763376674),(497,1522266157846528083),(499,710612645641805653540163878946),(501,118211795902578),(502,21475328055),(503,119311441690777),(506,120410953375858),(508,14430134386),(527,986406529988247702),(537,1540279456911474758),(544,109411771653782901061181479),(550,16617317566371968862434698710594347031),(555,3691380761),(571,123159866687693),(572,8264961083726608728111),(582,1035946125889749142),(608,6510313497),(618,963870386419859479),(619,53332488454175),(624,3689565013364829315086),(632,6510313560),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(642,129208120172658),(673,43433863667734),(678,819739254552182812),(710,413),(726,8265136758751122096278),(734,14161477815),(741,97024377391585950889074710),(742,432),(745,134154848264306),(748,118761685950623),(753,15089887040847405711394),(755,1035946125620879474),(757,3514655),(760,526977238139502632),(772,3318043),(773,8634058129426230091926),(774,58830448975883),(784,32947139636544433371283490),(793,3186987),(797,203417369329714),(801,3547439),(803,193520556695625),(804,3186995),(808,15100796956),(809,1008885487811043375),(810,3449143),(813,3547447),(818,8486511180284925698087),(819,208914927550524),(826,3547457),(834,3318099),(842,15100739608),(844,3514703),(852,2621493),(854,3514711),(865,14315123789751940145186),(872,986406526230118514),(878,123155772080189),(882,193520556761117),(883,3416427),(892,1396214294534086694),(893,3449203),(897,16443408569),(915,963870386016690230),(923,819698566112337951),(999,6980042808),(1012,1058466322848104590),(1016,1013393482733314071),(1040,124259512541298),(1047,1666451723256750181),(1082,1035915336006549520),(1083,3383583),(1094,3449209),(1095,1085496716705767594),(1100,3383599),(1102,15100985398),(1106,428),(1108,2080555022),(1111,1058466873409683663),(1116,63228496011351),(1117,7785349176),(1119,123159664853081),(1120,491568),(1129,3547423),(1140,120960977617055),(1142,100066161795102),(1147,170427993702438),(1149,31738066224962816346284066),(1152,491576),(1156,124259109585010),(1158,517967289636290620),(1162,3514721),(1165,522470889196322864),(1166,63228025896989),(1167,1058472916629209118),(1177,420),(1178,3481903),(1192,53332219985949),(1199,1008923976489705526),(1201,3416445),(1208,8486322008206566809616),(1217,1080977169930641423),(1219,1058472920119394418),(1220,3948040130970779901969),(1224,393245),(1226,8633787858466026315806),(1227,15100788766),(1228,8634112177563386011744),(1237,123159933321309),(1238,129206173802669),(1240,3383667),(1244,63777848918072),(1264,522470889263661112),(1266,522470889263661116),(1280,175925551816721),(1289,120410617757855),(1296,118208171557006),(1297,4026982425),(1305,15532671977602480005158),(1307,1058466323049865370),(1308,131951059410991),(1314,450608),(1317,3449191),(1326,8043600154838469697559),(1335,7718240312),(1338,6510305367),(1349,53332219920413),(1350,416),(1351,986407080079573106),(1353,79172689879056),(1362,424),(1370,21475295261),(1374,1040449725517127830),(1380,1085494518957400233),(1389,6510280733),(1392,6567554351181762887706),(1407,6510305368),(1412,252227419736555537),(1427,113257550340174),(1434,1085496717980950733),(1443,968391028141899890),(1445,14905419600110645796898),(1447,120960977617053),(1448,458800),(1450,129207382008015),(1456,15168397426),(1461,1085496717980852429),(1466,12987489725870190493793),(1477,1044962122311327951),(1480,981871586695684126),(1485,3758481425),(1486,127008090284239),(1490,8634062633025789968498),(1500,7600878300365559554063),(1503,203417369460818),(1510,13208386729564038815782),(1530,968375087236792473),(1537,124806650757288),(1559,927840490828922958),(1566,927841588997636144),(1579,287),(1584,111833681743350910123655184),(1601,12215058489),(1604,1008892088639234076),(1610,1441251945980854319),(1612,981863890114289680),(1620,25233760344),(1623,175937967849528),(1625,11806979151805337927736),(1630,113261912113209),(1631,539769061058762446553242501160),(1639,927825092632322126),(1644,927827291655610446),(1655,981897974974750798),(1668,43433863667738),(1682,1548344),(1684,6510305360),(1702,1008926173902381086),(1717,86871619608606),(1727,1085496716705767622),(1735,126454307012669),(1736,203417369460786),(1743,129207314800791),(1748,93468958605373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf3c0ef854b0b15 0x1924008800f01fa 0x213c008c6c3009a 0x1aa42cf805d1092) (w 0x229434c851704aa 0x150c49986fb0cea 0x1242e686430252 0x240038057003e)) (q (w 0x17607381de80af 0x17c3198001001e 0xaea031c1f10d86 0x111c10682710a52) (w 0x27944dc844b04ea 0x35203ac5a505a6 0x15a03cc49f0962 0x4202bc0330b9e))) (q (q (w 0x24cc37d88a50d32 0x1242e686430252 0x118422d80c68023 0x223417085b907ae) (w 0x185430b83e712c6 0x1f402a810480fb 0x333a042c1f103e6 0x223402885b90152)) (q (w 0xba4335866f1362 0x922043c59f0076 0x172c173809d857a 0x2be043881908a6) (w 0x2bc40d809d1235 0x167c2a380850186 0x1c28b881f0f5e 0x206c05f80ae813b)))) (q (q (q (w 0x21404e81010046 0x1ebc40f8517000e 0x242a380570b3e 0x16e404d8cce8047) (w 0x199c0138cd8810b 0x21413a82e1041a 0x1444d887010e1e 0x1c0fa87390b3e)) (q (w 0x36a466c890c80a3 0xb0461780a1004e 0x2442298757002a 0xa3c3ab40158116) (w 0x9c046820d027e 0x3245a5839d04de 0x1dc677881b00ea 0x540a2802f00a2))) (q (q (w 0x22c3d7881f0186 0x5600381f50e72 0x1f400a80550205 0x145c00381f103e6) (w 0x151c2cf87af103e 0x9e05f8086802b 0x314106812b0491 0x2a2c041839d04ea)) (q (w 0x167c013881908a6 0xe7415e800a804f 0x9c40d891d1236 0x167c011808b002a) (w 0x2e004803300ae 0x8fa00ac0551151 0x162c03c81df0a92 0x13407e8001001e))))) (q (q (q (q (w 0x182449986fb01fe 0x636186491696 0x2d2c00082cb0205 0x1542704001802a) (w 0x234c35480018002 0x20942e686750c86 0x145c12a80070016 0x15c2cf87af103e)) (q (w 0x173c40e400b8012 0x2e01980570016 0x215411c86a900c5 0x3e32181290cea) (w 0x2ca011c241000d 0x188411f4027861a 0x18ec1f182f70802 0x1b0c342864901fa))) (q (q (w 0x8e40f881f31696 0x19d435486430252 0x16dc170801e805f 0x9c0178509001a) (w 0x1c04452869904aa 0x24cc37d858d0e1e 0x173432180490252 0x362cf85431a12)) (q (w 0x1b0c149863300b9 0x190c094823903e2 0x147c18882ec803f 0x7c2848507072e) (w 0x3c354800d02be 0x1242a18d090252 0x19d445285eb04aa 0x1bec52585cd0c86)))) (q (q (q (w 0x362a380071266 0x162c21585190b69 0xbc0ef80fd0c76 0x1b0c06780210c92) (w 0x17ac0818239003e 0x16343808643114a 0x19d435489330df6 0x154007c0150b9a)) (q (w 0x208c40f87af164e 0x1c12a8547001a 0x21940088238801b 0x190c024812910aa) (w 0x10a008c5430b9a 0x190c094800f09ea 0xbb2007c59f0b9a 0xe5c5e6860d029a))) (q (q (w 0x3c284850710b2 0x4a42cf86a90022 0x190c33a80491a12 0x24cc37d8a4b0b9a) (w 0x1ebc02a800e8023 0x340088823103e 0x2412a80070016 0x178c0ea83888017)) (q (w 0x1e6c3c481f103e6 0x178c0ea8798801b 0xb5c6b58289023a 0x26444608b510ed6) (w 0x245433a86a9001a 0x1e2401988a50b9a 0x2c00387930f36 0x1c113828a8017)))))) (q (q (q (q (q (w 0x29ba010c0bf0023 0x9e5ce844b0076 0x9b413980bf056d 0xbbc16e82270142) (w 0x40c02f84e0805f 0x17ac00a80970096 0x19d43548643114a 0x4bc6c840438b9a)) (q (w 0x20bc0218051825a 0x1bec0138145005e 0x1c45289330bd6 0x1f3a013c51704aa) (w 0x14d45ce844b0076 0x9c281802f9716 0x20d4000882c8077 0x190c45285eb0086))) (q (q (w 0x167c2e686750d52 0x24cc37d8051105e 0x1c01d80210b9e 0x24013851704aa) (w 0x97a000c00b0066 0x9e113800705de 0x20b404b804b001d 0x1a40288015109a)) (q (w 0x24cc37d882f04aa 0x1c01180270b9e 0x445285eb0066 0x8a007c0090016) (w 0x20b2011c0090002 0x1a44cc883b1172 0x3c01180210b9e 0x600480330002)))) (q (q (q (w 0x367c0e382b704d9 0x89c16e80a1017e 0x8e00087a2801f 0x35341f78d6b13c1) (w 0x2e7414d8d7f0896 0x1e5a013c799063e 0x9c3ca8a75001e 0x8c2e7859f0f32)) (q (w 0x3e00580090002 0x3c3d180690711 0x2a007c0090002 0x240078503005e) (w 0x1e5c1d88388804f 0x8c01387950042 0x1e6c005838b0a2e 0x2e000800f0012))) (q (q (w 0x843cb83e1177d 0x24cc37d82410f2a 0x3c005879f132a 0x600380090002) (w 0x38415c818b0081 0x772005c2bd0013 0x2c460400f9306 0x45402c81a28017)) (q (w 0x13c455a8c888043 0x320c5ba81111356 0x173433a88a5122a 0x9e08886dc8047) (w 0x1dea017c06d0045 0x173433a802f156a 0x10642ec402f9906 0x8c1598b350986))))) (q (q (q (q (w 0x8c0c0848c8047 0x4440178501015a 0x2402011c02100b2 0x16408880230dba) (w 0x8464180ad021a 0xaf403d82c28047 0x19d424c82e511d2 0x22fc64185cd09e2)) (q (w 0x401080330046 0x22fc0a283cd000e 0x401080330046 0x24c3ae402f800e) (w 0x8c0a2802f0fca 0xcc00080070042 0x74410382848043 0x1c11382490156))) (q (q (w 0x5a010c0210002 0xbf423b813502d6 0x3dc09384c305be 0xfdc1f8806f135a) (w 0xd845aa81f9009e 0x5e3f48a371b3e 0x27c0e78c831a49 0x16245008a928047)) (q (w 0x2af419384f307b2 0x1c5ce831f030a 0x1bec2e68675015a 0x972017c0011266) (w 0x7d4170820b12e2 0x325415e800901c6 0xee2e6865b0cea 0x1f9c3f281bd0fc5)))) (q (q (q (w 0x434027802f0076 0x5c2a38007015a 0x1cf2017c0010042 0x7d4027873f037a) (w 0x20bc011800b021a 0x5c01789330df6 0x151c0108001000e 0x40278a20802f)) (q (w 0x604056841e8047 0x1302017c0070002 0x2e6c39f87291932 0x8c01780a71906) (w 0x8400b80070002 0x25c437c80f4805f 0x196c0fa82e10e66 0x325415e80090b9a))) (q (q (w 0x8c017810d005a 0x1c13185cd0cea 0x5c28180210002 0x1c039828a8013) (w 0x6140034023802e 0xbc01d80b4805f 0x1c0c08a130746 0x43402780170a06)) (q (w 0xbe00080210046 0x2c10581f518c1 0x13c49986fb0516 0x514011802f021a) (w 0x8400080070012 0x2ac0004009802e 0x1c403486528017 0x28409f82db1592))))))) (q (q (q (q (q (q (w 0x13c10380e50316 0x4341248227005a 0xcc00080070016 0x35c00480210022) (w 0x264432840098002 0x242e781191472 0x422000c0070002 0xc4081808b0186)) (q (w 0x12400080ed000e 0x2600080ed000e 0x9ec3ef400b98ae 0x1143a840118eae) (w 0x173200bc7e70fca 0x7c400940218036 0x261c0e485bc8047 0xbe000822b09fa))) (q (q (w 0x77c018c18b01e5 0x4d4099814105be 0x40c781f70452 0x441924033800e) (w 0x1a008c0890fbe 0x49201dcc3d0e6e 0x254067875d0ebe 0x1b4400b8a5d011e)) (q (w 0x190c061808b0252 0x34242a189150cea 0x1c02488a50b9a 0x75c45440178002) (w 0x1d5c3ef808f0026 0x320c00b881f0f5e 0x1c000803b03e2 0x1c0008010802f)))) (q (q (q (w 0x4600b814509aa 0x5e51182d70025 0x1e242c6804708ad 0x1e4c3cc878d0f36) (w 0x4600380110e96 0x37201dc7f10a85 0xec5848739023e 0x1c44e87f104f6)) (q (w 0x444cb80110d2a 0x11c0cc80368023 0x1e6c3a58799050e 0x16342f580090f12) (w 0x40768007114a 0x173c07d40118022 0x1aa008c011006f 0x13f45b0403b8002))) (q (q (w 0x21d46c740418002 0x4b409d82588087 0x7c4021814b04ba 0x115c5cd82871446) (w 0x196c000800704f6 0x10e4998a4b0b9a 0x1f94332827b002d 0x1c3da88490eba)) (q (w 0x428240178002 0xb5c0a58012808b 0x24043af874d0ec6 0x2d400380450086) (w 0x32c5d240438002 0x2dd4088821e808f 0x11e2027c58d0d82 0x2404023804f004e))))) (q (q (q (q (w 0x4464180430002 0x17040d34027800e 0x1b0448080171176 0x191c04040438b1a) (w 0x1f3c3ae874d0eae 0x7cc28b8ca900ce 0x2d4402186c10e02 0x2d4003858d1202)) (q (w 0x320c0138145117e 0x4641db40278022 0x173c0088007004e 0x35c1454027804e) (w 0x2c41174043800e 0x20ea023c001000e 0xe7416c895115c2 0x30c06982751356))) (q (q (w 0x22fc055810904da 0x8ac017803b008e 0x8ac021403b8002 0x9c008803b0002) (w 0x28e444c800e8077 0x9d465781190cd6 0x5bc089826d0282 0x4003822b0156)) (q (w 0x3e01d80270022 0x3e00785cf0075 0x161d380050751 0x41c580ed00c1) (w 0x419280068023 0x1d8c0bd81ea804f 0xee047824f0e9a 0x202008c011001d)))) (q (q (q (w 0xa1c1d28901065a 0x1f9c3a887270f9e 0x51426a80270f52 0x3b464180070022) (w 0x145c000800f0716 0x10e016805a8023 0x182c1f585cf08f9 0x10c454808b157a)) (q (w 0x16345cd86c101f6 0x1c19b8b9d063e 0x10e000838b01da 0x2f40c289090635) (w 0x41c580ed000e 0x234c01e8172808f 0x1d44393866b0c02 0x173445487a90fce))) (q (q (w 0x51426a83250b1a 0x320c00380110086 0x4007838b01da 0x16fc2f884408023) (w 0x7c402986e70026 0xeec143858d151a 0x1d2c3c681cd02e2 0x145c00887890f36)) (q (w 0xe2c0768c83000e 0x22a2008c001001e 0x1c2e68b5100fe 0x1ea43f380148027) (w 0x320c0038013002b 0x4007838b01da 0x1fc42d688ae807b 0xe2c076832307ea)))))) (q (q (q (q (q (w 0x33c00f40438116 0x240446982d30206 0x1fac046804b0b9a 0xec3d487e70ea2) (w 0x151c01e804314ba 0x3b40088c83000e 0xee000800f0716 0x1f8c01ec46515fd)) (q (w 0x173c13080170ea2 0x36c5a888a903ae 0x3b42e6865b000e 0x962021c0010716) (w 0x23c012875f0e9a 0x5a012c001000e 0x943a8889d007a 0x7c40f9804314ba))) (q (q (w 0x13fc4108b511202 0x4464180070076 0x4007838b01da 0x13540138014802f) (w 0x320c0038017028a 0x4007838b01da 0x1e240118170802b 0x1e3400080070f36)) (q (w 0x8e3cf814b002f 0x320c00880150f1a 0x3c1c580ed000e 0xaf419740118002) (w 0x3b464180011202 0x3c00880010716 0x150c00d8822801f 0x4600380010b9a)))) (q (q (q (w 0x560008021000d 0x460a280990021 0x213200dc8ed0045 0x42f34021802a) (w 0x257c10b4025801e 0x1f9c3f287df0fd6 0x401281450022 0x1e32012c0410023)) (q (w 0x1c02080250036 0x410d80010052 0x1f9401587e28037 0x207453a881a804b) (w 0x1140a280990a86 0xf02013c01b000e 0xac42d985af03e6 0x34a40ba8aff0e6e))) (q (q (w 0x1f943f187df1772 0x1c01387a90fce 0x11a013c01b0a8e 0x427e802716d6) (w 0x4b412c402781f6 0x52c51988f70a12 0x4601380108053 0xb405e800303bd)) (q (w 0xef444780050316 0x4c045801d168e 0x1c552893504fa 0x7a001c001001e) (w 0x17342d480cf00aa 0x1f8c3f5817503d6 0xc3d487e70fca 0x3ec00d8547000e))))) (q (q (q (q (w 0x2102001c011004e 0x26400a884d14ea 0xc0a28025000b 0x8a001c01b004e) (w 0xc3c688ed123e 0x32ca001c001000e 0x300c0e080a10ae2 0x9d4147828d0392)) (q (w 0x21dc49a866b0066 0x1c00480490c32 0x401780ed001e 0xba2004c00301f6) (w 0x1b042d485b3001a 0x16340ba84f10cd6 0x1e6c3cc8b910f2e 0x3ec00180ed0012))) (q (q (w 0x151c00080070036 0x4840074003806e 0x28c1fc8abc8013 0x460078001001b) (w 0x22a465e80651489 0x4e49986550a86 0x3142258d090031 0x22c0b48a8f0186)) (q (w 0x5600380010026 0x545ce81bf07dd 0xc9200ac00f0002 0x540a2801984fa) (w 0x30200ac001000e 0x25c3548055009a 0x173401c866b126a 0xc8c0a2858d154a)))) (q (q (q (w 0x1ea43f387e50fda 0xc0008007002a 0x113465f40158a2e 0x1f3c2db845b0a1a) (w 0xac432386a911f6 0x163438086c10cd6 0x29140f981f104fa 0x6e55289350252)) (q (w 0x33bc40f826f0479 0x4a4081801b1036 0x2a9449a858d0cd6 0x206a00dca45012a) (w 0x6c02480ff03d6 0x207401a803e8037 0x21243da884f1076 0x4c04a8a450036))) (q (q (w 0x22944b1866b0bd6 0x145c0038a8d0b1a 0x109400180150002 0x36000800f001a) (w 0x5140008019000d 0x26241b4400d801a 0x1f8c008800f0fbe 0x135c16c876f03d2)) (q (w 0x1f943f687e3093e 0x360018015001a 0x26401080990071 0x10cc18582a68023) (w 0x2d3c06083d91696 0x12643b786a900aa 0x13c456d86ad0cd6 0x257c452858d0b9a)))))))) (q (q (q (q (w 0x1ea43f387e50fd6 0x441081450022 0x34001800709fe 0x4e03288a88023) (w 0x1ee4420803502a1 0x562c6866b10aa 0x19540008029000d 0x6400a884c8033)) (q (w 0x7c40f98013012a 0x51413e8a4507da 0x19542c6866b000a 0x3400380111266) (w 0x118409c854c800b 0x1f8c1d58aff0e66 0x143d487e70fca 0x3c00380110b1a))) (q (q (w 0x14c2df80f0800b 0x52c0e981f10dce 0xeec546858d0286 0x1e6c3c4801702e2) (w 0x1e84476878d000e 0xdf2002c0050006 0x1c0c2e9400d8002 0x2a45fa8109168e)) (q (w 0x46000822b001e 0x1daa009c00b0009 0x1b0437282130062 0x11fc00687950b1a) (w 0x1e843cd800101da 0x114c0088794801b 0x1e64006879715fe 0xe00180050026)))) (q (q (w 0xa002c5cf076d 0xc00380050012 0x265c00140058016 0xb6464a4003800a) (w 0x1c2c6866b022a 0x3c087839d001e 0x35c08440058006 0x40018005014a)) (w 0x1e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h69 h73 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4059,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1214,(R u34 Z2122 34),Z3432⟩,⟨(R (R Z483 u2 2) u9 9),(R u60 Z1404 60),(R Z2297 u61 61),Z3639⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1737 98),(R (R Z2538 u81 81) u97 97),Z3858⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R Z2908 u119 119),Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4107,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u73 Z1267 73),(R u98 Z2161 98),Z3489⟩,⟨(R u73 Z541 73),(R (R Z1469 u31 31) u61 61),Z2333,Z3697⟩,⟨(R u80 Z821 80),(R (R Z1794 u67 67) u97 97),(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨Z1058,Z1991,(R u60 Z2968 60),Z3976⟩⟩,⟨⟨⟨Z316,Z4127,Z316,Z316⟩,(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3542⟩,⟨Z615,(R u32 Z1502 32),(R Z2376 u126 126),Z3758⟩,⟨Z917,(R u98 Z1828 98),Z2692,Z3910⟩,⟨(R u82 Z1108 82),Z2042,(R u62 Z3196 62),Z4017⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4147,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1366 u31 31) u59 59),(R u60 Z2240 60),Z3593⟩,⟨Z654,(R u32 Z1617 32),(R Z2457 u16 16),Z3799⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,(R (R Z2748 u119 119) u125 125),Z3933⟩,⟨Z1156,Z2076,Z3327,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1227,(R u34 Z2131 34),Z3447⟩,⟨(R Z511 u66 66),(R u60 (R u32 Z1412 32) 60),Z2307,Z3651⟩,⟨(R u80 Z752 80),Z1751,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z1021,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4111,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1274,Z2172,Z3496⟩,⟨Z548,Z1478,(R u62 Z2341 62),Z3716⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2636,Z3895⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2009 u111 111) u119 119),(R u62 (R u60 Z2978 60) 62),Z3983⟩⟩,⟨⟨⟨Z320,Z4133,Z320,Z320⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z622,(R u62 Z1507 62),(R u63 Z2390 63),Z3763⟩,⟨Z934,(R u98 Z1839 98),Z2707,Z3918⟩,⟨(R u82 Z1119 82),Z2046,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4023⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4155,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1381,Z2250,Z3613⟩,⟨(R u73 Z663 73),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2461 u16 16) u64 64),Z3805⟩,⟨(R u18 Z971 18),Z1905,(R u62 Z2761 62),Z3937⟩,⟨(R (R Z1179 u95 95) u119 119),Z2091,Z3335,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1242,(R u34 Z2137 34),Z3458⟩,⟨Z519,(R (R Z1443 u96 96) u124 124),(R Z2324 u111 111),Z3668⟩,⟨(R u80 Z805 80),Z1765,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z1038,Z1965,Z2946,Z3967⟩⟩,⟨⟨⟨Z303,Z4117,Z303,Z303⟩,Z1288,Z2185,Z3505⟩,⟨Z557,(R Z1494 u95 95),(R u62 Z2345 62),Z3733⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R (R Z2645 u119 119) u123 123),Z3900⟩,⟨(R u18 Z1082 18),Z2016,(R u60 Z3086 60),Z3995⟩⟩,⟨⟨⟨Z336,(R Z4137 u56 56),Z336,Z336⟩,(R u82 Z1331 82),Z2228,Z3572⟩,⟨Z634,(R u32 Z1512 32),(R u63 Z2398 63),Z3774⟩,⟨Z938,Z1866,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z1129,Z2056,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),Z4027⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1392 u95 95) u123 123),Z2258,Z3617⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1669 1) 34),(R u128 (R u80 Z2481 80) 128),Z3816⟩,⟨(R u18 Z981 18),(R u34 Z1912 34),Z2783,Z3945⟩,⟨(R u32 Z1184 32),(R u73 Z2097 73),Z3357,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4103,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1260 u9 9),(R u98 Z2154 98),Z3464⟩,⟨Z531,Z1452,Z2329,Z3686⟩,⟨(R u80 Z812 80),Z1777,Z2598,Z3879⟩,⟨Z1046,(R Z1983 u55 55),(R (R Z2961 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨Z309,Z4121,Z309,Z309⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3525⟩,⟨(R Z590 u16 16),(R Z1498 u125 125),Z2357,Z3741⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),(R u60 Z2656 60),Z3906⟩,⟨(R u18 Z1094 18),(R Z2034 u56 56),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4005⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4143,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1349,(R u60 Z2233 60),Z3578⟩,⟨Z647,(R u62 (R u32 Z1516 32) 62),Z2435,Z3789⟩,⟨Z950,Z1877,Z2733,Z3929⟩,⟨(R (R Z1151 u31 31) u55 55),Z2064,Z3321,Z4031⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1399 32),(R Z2272 u124 124),Z3632⟩,⟨Z716,(R u34 Z1726 34),Z2512,Z3835⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),(R u128 Z2900 128),Z3951⟩,⟨(R u32 Z1199 32),(R u73 Z2106 73),Z3412,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4060,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1215,(R u34 Z2125 34),Z3437⟩,⟨(R (R Z484 u2 2) u9 9),(R u32 Z1406 32),(R Z2299 u61 61),Z3641⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1739 98),(R (R Z2539 u81 81) u97 97),Z3860⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z2912,Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4108,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,(R u98 Z2163 98),Z3491⟩,⟨(R u73 Z542 73),(R (R Z1470 u31 31) u61 61),(R u62 Z2335 62),Z3703⟩,⟨(R (R u80 Z827 80) u96 96),(R (R Z1795 u67 67) u97 97),(R (R Z2619 u55 55) u59 59),Z3884⟩,⟨Z1064,Z1997,(R u60 Z2969 60),(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z317,Z4128,Z317,Z317⟩,(R u18 Z1308 18),(R Z2218 u111 111),Z3543⟩,⟨Z618,(R u32 Z1503 32),(R Z2381 u126 126),Z3759⟩,⟨Z922,(R u98 Z1829 98),(R Z2697 u124 124),Z3912⟩,⟨(R u82 Z1109 82),Z2043,(R u62 Z3197 62),Z4018⟩⟩,⟨⟨⟨(R u80 Z384 80),Z4148,(R u80 Z384 80),(R u80 Z384 80)⟩,(R (R Z1367 u31 31) u59 59),Z2241,Z3594⟩,⟨(R u73 Z656 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2458 u16 16) u64 64),Z3800⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1900 u69 69) u97 97),(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨Z1158,(R Z2086 u9 9),Z3328,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,(R u34 Z2132 34),Z3451⟩,⟨Z512,(R u60 (R u32 Z1413 32) 60),Z2311,Z3654⟩,⟨(R u80 Z755 80),Z1754,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z1023,Z1958,(R (R Z2934 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4114,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u73 Z1277 73),Z2174,Z3498⟩,⟨(R u73 Z550 73),Z1479,Z2342,Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),Z3001,Z3985⟩⟩,⟨⟨⟨Z323,Z4134,Z323,Z323⟩,(R u82 Z1325 82),Z2223,Z3559⟩,⟨Z628,Z1508,(R u63 Z2392 63),Z3764⟩,⟨Z935,Z1852,Z2719,Z3919⟩,⟨(R u82 Z1120 82),Z2047,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4024⟩⟩,⟨⟨⟨Z402,(R Z4158 u56 56),Z402,Z402⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3614⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R u128 Z2473 128),Z3806⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R u62 Z2762 62),Z3940⟩,⟨(R (R Z1180 u95 95) u119 119),Z2093,Z3337,Z4044⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4093,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1248,(R u98 Z2145 98),Z3460⟩,⟨Z522,(R (R Z1445 u96 96) u124 124),(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨(R u80 Z807 80),Z1766,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z1039,Z1971,Z2958,Z3969⟩⟩,⟨⟨⟨Z305,Z4118,Z305,Z305⟩,(R u18 Z1290 18),(R Z2191 u59 59),Z3517⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),(R u62 Z2349 62),Z3735⟩,⟨(R u82 Z906 82),(R u34 Z1812 34),(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨(R u18 Z1087 18),Z2020,(R u60 Z3087 60),Z3997⟩⟩,⟨⟨⟨Z346,Z4138,Z346,Z346⟩,(R u82 Z1332 82),(R u60 Z2229 60),Z3574⟩,⟨(R Z640 u9 9),(R u62 (R u32 Z1513 32) 62),(R u63 Z2399 63),Z3784⟩,⟨Z940,Z1867,(R Z2725 u61 61),Z3924⟩,⟨Z1130,Z2057,Z3317,Z4028⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1393 u95 95) u123 123),Z2262,Z3618⟩,⟨(R u80 Z700 80),(R u34 Z1714 34),Z2488,Z3823⟩,⟨(R u18 Z982 18),(R u34 Z1916 34),(R Z2804 u126 126),Z3947⟩,⟨(R u32 Z1187 32),(R u73 Z2100 73),Z3372,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4104,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1262,(R u98 Z2157 98),Z3465⟩,⟨(R Z533 u9 9),Z1453,Z2330,Z3688⟩,⟨(R u80 Z814 80),Z1778,Z2604,Z3880⟩,⟨Z1048,(R Z1984 u55 55),(R (R Z2964 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z310,Z4124,Z310,Z310⟩,(R u18 Z1302 18),Z2198,Z3536⟩,⟨(R u80 Z604 80),(R (R Z1499 u95 95) u125 125),Z2359,Z3745⟩,⟨(R u82 Z912 82),Z1824,(R Z2670 u56 56),Z3907⟩,⟨(R u18 Z1095 18),Z2039,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4007⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4144,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1355,(R u60 Z2235 60),Z3579⟩,⟨Z648,Z1532,Z2436,Z3791⟩,⟨Z952,Z1880,Z2736,Z3930⟩,⟨(R (R Z1153 u31 31) u55 55),Z2065,Z3323,Z4034⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1400 32),(R Z2274 u124 124),Z3633⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),Z2513,Z3837⟩,⟨(R u82 Z998 82),(R u34 Z1924 34),(R u128 Z2902 128),Z3952⟩,⟨(R Z1205 u56 56),(R u73 Z2109 73),Z3417,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4061 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1218,(R u34 Z2126 34),Z3439⟩,⟨(R u73 Z486 73),(R u60 (R u32 Z1407 32) 60),(R Z2300 u61 61),Z3642⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2541,Z3861⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),Z2921,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4109,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u73 Z1271 73),Z2170,Z3493⟩,⟨Z544,(R (R Z1471 u31 31) u61 61),(R u62 Z2337 62),Z3704⟩,⟨(R (R u80 Z828 80) u96 96),(R (R Z1796 u67 67) u97 97),(R (R Z2620 u55 55) u59 59),Z3885⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2005 u111 111) u119 119),(R u62 Z2972 62),Z3978⟩⟩,⟨⟨⟨Z318,(R Z4129 u56 56),Z318,Z318⟩,(R u82 Z1316 82),(R (R Z2219 u111 111) u123 123),Z3546⟩,⟨Z620,(R u62 (R u32 Z1504 32) 62),(R u63 Z2385 63),Z3760⟩,⟨Z924,(R u98 Z1836 98),(R Z2699 u124 124),(R Z3914 u56 56)⟩,⟨(R u82 Z1113 82),Z2044,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4020⟩⟩,⟨⟨⟨Z386,Z4153,Z386,Z386⟩,Z1370,(R u60 Z2242 60),Z3595⟩,⟨(R u73 Z657 73),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3801⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z1901 u69 69) u97 97),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z1167,(R Z2088 u9 9),Z3331,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,(R u34 Z2134 34),Z3452⟩,⟨Z517,Z1423,Z2320,Z3661⟩,⟨(R (R Z776 u95 95) u111 111),Z1763,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z1027,Z1959,(R (R Z2935 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨Z300,Z4115,Z300,Z300⟩,(R u73 Z1280 73),Z2177,Z3500⟩,⟨(R u73 Z551 73),Z1481,(R u62 Z2343 62),Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨(R u18 Z1077 18),Z2011,(R (R Z3017 u124 124) u126 126),Z3989⟩⟩,⟨⟨⟨Z334,Z4135,Z334,Z334⟩,(R u82 Z1328 82),Z2224,Z3560⟩,⟨Z632,(R u62 Z1509 62),(R u63 Z2394 63),Z3765⟩,⟨Z936,Z1854,(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨(R u82 Z1121 82),Z2051,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4025⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4159,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R (R Z1390 u95 95) u123 123),Z2254,Z3615⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1666 1) 34),(R u128 (R u80 Z2477 80) 128),Z3809⟩,⟨(R u18 Z973 18),(R u34 Z1910 34),(R Z2776 u56 56),Z3943⟩,⟨(R (R Z1181 u95 95) u119 119),(R u73 Z2094 73),Z3339,Z4045⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4095 u56 56),Z184,Z184⟩,(R Z1256 u9 9),(R u98 Z2148 98),Z3462⟩,⟨Z529,(R (R Z1446 u96 96) u124 124),(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨(R u80 Z808 80),Z1769,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z1043,(R Z1979 u55 55),(R (R Z2959 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨Z306,Z4119,Z306,Z306⟩,(R u18 Z1293 18),(R Z2193 u59 59),Z3521⟩,⟨Z581,(R (R Z1496 u95 95) u125 125),Z2351,Z3737⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2647,Z3902⟩,⟨(R u18 Z1088 18),Z2026,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z3999⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4141,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1341,Z2230,Z3575⟩,⟨(R Z643 u9 9),(R u32 Z1514 32),(R u63 Z2401 63),Z3786⟩,⟨Z941,Z1872,(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨Z1132,Z2059,Z3318,Z4029⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1394,Z2267,Z3619⟩,⟨(R u80 Z709 80),(R u34 Z1720 34),Z2499,Z3830⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R Z2805 u126 126),Z3949⟩,⟨(R u32 Z1190 32),Z2102,Z3385,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4105,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u73 Z1264 73),(R u98 Z2158 98),Z3467⟩,⟨(R Z536 u9 9),Z1455,Z2331,Z3690⟩,⟨(R u80 Z816 80),Z1780,Z2610,Z3881⟩,⟨Z1051,Z1985,Z2965,Z3974⟩⟩,⟨⟨⟨Z314,Z4125,Z314,Z314⟩,(R u18 Z1303 18),Z2205,Z3538⟩,⟨Z607,Z1500,Z2362,Z3747⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2679,Z3908⟩,⟨(R u82 Z1103 82),Z2040,(R u62 Z3194 62),(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z353,(R Z4145 u56 56),Z353,Z353⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3589⟩,⟨(R u73 Z650 73),Z1534,Z2446,Z3792⟩,⟨Z961,Z1881,Z2745,Z3931⟩,⟨(R (R Z1154 u31 31) u55 55),Z2067,Z3324,Z4036⟩⟩,⟨⟨(R u73 Z455 73),(R u60 (R u32 Z1401 32) 60),(R Z2275 u124 124),Z3635⟩,⟨Z724,(R u98 Z1735 98),Z2525,Z3841⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R u128 Z2903 128),Z3953⟩,⟨Z1211,Z2117,Z3424,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1224,(R u34 Z2128 34),Z3445⟩,⟨(R u73 Z491 73),(R u32 Z1411 32),(R Z2302 u61 61),Z3644⟩,⟨(R u80 Z751 80),Z1746,(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z2922,Z3958⟩⟩,⟨⟨⟨Z287,(R Z4110 u56 56),Z287,Z287⟩,(R u73 Z1273 73),Z2171,Z3495⟩,⟨Z545,(R (R Z1473 u31 31) u61 61),(R u62 Z2339 62),Z3706⟩,⟨(R (R u80 Z829 80) u96 96),Z1799,Z2630,Z3886⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2008 u111 111) u119 119),(R u62 (R u60 Z2977 60) 62),Z3981⟩⟩,⟨⟨⟨Z319,Z4130,Z319,Z319⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3547⟩,⟨Z621,Z1506,(R u63 Z2388 63),Z3762⟩,⟨Z926,(R u98 Z1837 98),Z2700,Z3915⟩,⟨(R u82 Z1115 82),Z2045,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4022⟩⟩,⟨⟨⟨(R u80 Z388 80),(R Z4154 u56 56),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1375,(R u60 Z2243 60),Z3596⟩,⟨Z660,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2460 u16 16) u64 64),Z3803⟩,⟨Z970,(R (R Z1903 u69 69) u97 97),Z2753,(R Z3936 u56 56)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2089 u9 9),Z3333,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1239,(R u34 Z2135 34),Z3456⟩,⟨Z518,Z1428,(R (R Z2323 u111 111) u125 125),Z3665⟩,⟨(R u80 Z804 80),Z1764,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z1032,Z1962,(R (R Z2938 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨Z302,Z4116,Z302,Z302⟩,(R Z1283 u81 81),Z2183,Z3503⟩,⟨(R u73 Z554 73),Z1490,Z2344,Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R Z2643 u119 119),Z3898⟩,⟨(R u18 Z1081 18),Z2013,(R u60 Z3085 60),Z3993⟩⟩,⟨⟨⟨Z335,Z4136,Z335,Z335⟩,(R u82 Z1329 82),(R u60 Z2226 60),Z3561⟩,⟨Z633,(R u62 Z1510 62),(R u63 Z2396 63),Z3773⟩,⟨Z937,Z1855,(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z1126,Z2053,(R u128 (R u127 Z3298 127) 128),Z4026⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),(R Z4162 u56 56),(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R Z1391 u123 123),Z2256,Z3616⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1668 1) 34),(R u128 (R u80 Z2480 80) 128),Z3813⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),Z2782,Z3944⟩,⟨Z1182,Z2096,Z3341,(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4097,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R Z1259 u9 9),(R u98 Z2151 98),Z3463⟩,⟨Z530,Z1447,(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨(R u80 Z810 80),Z1770,Z2594,Z3878⟩,⟨Z1044,(R Z1982 u55 55),(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z308,(R Z4120 u56 56),Z308,Z308⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3524⟩,⟨(R Z588 u16 16),(R (R Z1497 u95 95) u125 125),Z2356,Z3739⟩,⟨(R u82 Z909 82),(R u34 Z1814 34),(R u60 Z2655 60),Z3904⟩,⟨(R u18 Z1089 18),Z2029,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4002⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4142,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1344,(R u60 Z2231 60),Z3577⟩,⟨(R u73 Z645 73),(R u62 (R u32 Z1515 32) 62),(R u63 Z2402 63),Z3787⟩,⟨Z948,Z1875,Z2732,Z3928⟩,⟨Z1135,Z2063,Z3319,(R Z4030 u56 56)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1395 32),(R Z2270 u124 124),Z3620⟩,⟨(R u80 Z713 80),(R u34 Z1723 34),Z2511,Z3833⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),(R u128 Z2899 128),Z3950⟩,⟨(R u32 Z1196 32),(R u73 Z2103 73),Z3397,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4106,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,(R u98 Z2160 98),Z3488⟩,⟨(R u73 Z539 73),Z1464,(R u62 Z2332 62),Z3692⟩,⟨(R u80 Z818 80),Z1789,(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨Z1053,Z1988,(R u62 (R u60 Z2966 60) 62),Z3975⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,(R u18 Z1305 18),Z2211,Z3540⟩,⟨(R u80 Z610 80),(R u32 Z1501 32),Z2364,Z3756⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1827 98),Z2680,Z3909⟩,⟨(R u82 Z1107 82),Z2041,(R u62 Z3195 62),Z4011⟩⟩,⟨⟨⟨(R Z377 u16 16),(R Z4146 u56 56),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1364 u31 31) u59 59),(R u60 Z2239 60),Z3591⟩,⟨(R u73 Z651 73),(R (R Z1552 u96 96) u126 126),(R Z2456 u64 64),Z3794⟩,⟨(R (R Z964 u67 67) u81 81),Z1886,(R (R Z2747 u119 119) u125 125),Z3932⟩,⟨(R (R Z1155 u31 31) u55 55),Z2070,Z3325,Z4038⟩⟩,⟨⟨Z478,(R u60 Z1403 60),Z2276,Z3637⟩,⟨Z735,(R u98 Z1736 98),(R (R Z2537 u81 81) u97 97),Z3854⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R u128 Z2905 128),Z3954⟩,⟨Z1212,(R u34 Z2119 34),Z3428,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
