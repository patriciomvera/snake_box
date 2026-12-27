import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2577913 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117657408552976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 1728595) (lf 132506990739632)) (node (node (lf 3154239495) (lf 16107462768) (lf 3154239495) (lf 3154239495)) (lf 1098979476296319124) (lf 5973385241) (lf 25636634718)) (node (node (lf 32437539397643) (lf 14362124374) (lf 32437539397643) (lf 32437539397643)) (lf 43435608825863) (lf 139103322218653) (lf 3359031)) (node (lf 3154452519) (lf 6241755211) (lf 7047274569) (lf 3359079))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (lf 96218677297294) (lf 133604958691475) (lf 16309313747)) (node (node (lf 82209907429028706310520840) (lf 131953073193006) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 33539064487979) (lf 1794139) (lf 3449251)) (node (node (lf 837755303000948874) (lf 15369764960) (lf 837755303000948874) (lf 837755303000948874)) (lf 127007486173319) (lf 53332555800657) (lf 3547567)) (node (lf 3288670217) (lf 44535523106831) (lf 1630362445917274154) (lf 3342701))) (node (node (node (lf 756688309946753158) (lf 113260167282716) (lf 756688309946753158) (lf 756688309946753158)) (lf 16174686381) (lf 7852433429) (lf 1135041812513980628)) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (lf 33539064438813) (lf 120960977551514) (lf 3490073)) (node (node (lf 19193905166) (lf 128658296356966) (lf 19193905166) (lf 19193905166)) (lf 15638012103) (lf 133606435250403) (lf 3457359)) (node (lf 32438747488267) (lf 1712209) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 11476885643) (lf 1597603) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 119311441748167) (lf 1693423835615526968)) (node (node (lf 117657945956498) (lf 16241279043) (lf 117657945956498) (lf 117657945956498)) (lf 1663171) (lf 68725987057693) (lf 3211559)) (node (lf 811043) (lf 58829979607051) (lf 1612345848116297798) (lf 3440987)) (node (lf 8633913990596238000266) (lf 123709085573321) (lf 8855504637150434525356) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 15369109520) (lf 1597575) (lf 1597575)) (lf 1360113478899417126) (lf 63228026216531) (lf 1990771)) (node (node (lf 113809185431691) (lf 16912769148) (lf 113809185431691) (lf 113809185431691)) (lf 20804206630) (lf 5973286937) (lf 1056881)) (node (node (lf 3959644171) (lf 131955757547606) (lf 3959644171) (lf 3959644171)) (lf 56630151012359) (lf 9298154428528259072156) (lf 3506487)) (node (lf 6912532487) (lf 7315529805) (lf 108807456308923179341512744) (lf 3539303))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 8043744303020015894674) (lf 1099011914909499570)) (node (node (lf 7674638247921714299016) (lf 13087752250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1414163272303001642) (lf 50033349713947) (lf 3383707)) (node (node (lf 1286173) (lf 133055940280416) (lf 1286173) (lf 1286173)) (lf 1646665) (lf 12987084341976450695248) (lf 3260741)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 130307900137643) (lf 3441009))) (node (node (node (lf 1812062219) (lf 10469810204) (lf 1812062219) (lf 1812062219)) (lf 16174686353) (lf 14295916693) (lf 1990887)) (node (node (lf 15944596496403) (lf 14631329882) (lf 15944596496403) (lf 15944596496403)) (lf 68723570745373) (lf 53332555817045) (lf 3359007)) (node (node (lf 15100780697) (lf 131957099724906) (lf 15100780697) (lf 15100780697)) (lf 14027399305) (lf 1876069) (lf 3277139)) (node (lf 90068884478223274941366282) (lf 62127843434569) (lf 110016382146554406048989228) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 14362632278) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 14430134423) (lf 68726792364093)) (node (node (lf 1261056277933662228) (lf 117661569302606) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 11953940565911115726914) (lf 123709890977997) (lf 3260715)) (node (lf 1859747) (lf 120410416455883) (lf 15638257891) (lf 3244381)) (node (lf 4094009387) (lf 123709085573265) (lf 62129722695761) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 133050571571216) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 102157552558725185994768402) (lf 1666395641519816754)) (node (node (lf 113811198697611) (lf 113261375242286) (lf 113811198697611) (lf 113811198697611)) (lf 466985) (lf 123709622509769) (lf 3187075)) (node (node (lf 85232590957988797898440714) (lf 14630559834) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 98531217821732469624815622) (lf 794719) (lf 3440955)) (node (lf 127005338427527) (lf 15906480331) (lf 1080992019110461608) (lf 3391851))) (node (node (node (lf 11208417415) (lf 131951596797976) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 5973385299) (lf 7852679221)) (node (node (lf 3422773267) (lf 123157785346106) (lf 3422773267) (lf 3422773267)) (lf 102816351084699) (lf 12765570287405265141786) (lf 3391755)) (node (node (lf 10478164998020038606860) (lf 15704342629) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 4899528713) (lf 15101305041) (lf 3211591)) (node (lf 15637815465) (lf 114912858300559) (lf 129758144315562) (lf 3539313))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 7717953587) (lf 16443416725) (lf 7852597337)) (node (node (lf 117108525670547) (lf 1597541) (lf 117108525670547) (lf 117108525670547)) (lf 1515697) (lf 68725718605909) (lf 3490079)) (node (node (lf 1253521) (lf 138554572243056) (lf 1253521) (lf 1253521)) (lf 1663051) (lf 958565) (lf 3408215)) (node (lf 129205167038635) (lf 62127843434513) (lf 132507057873101) (lf 3187075))) (node (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 5973401685) (lf 14020102025498287898684)) (node (node (lf 7969822186296669536392) (lf 15369617486) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1745097) (lf 121510733455517) (lf 3408175)) (node (lf 1417385) (lf 120410416439435) (lf 15504007367) (lf 3440993)) (node (lf 7315365933) (lf 132505178579089) (lf 13577380161132188991536) (lf 85771570872336)))) (node (node (node (node (lf 1006706695) (lf 10939990040) (lf 1006706695) (lf 1006706695)) (lf 792729753094504590) (lf 133605092925651) (lf 16443662547)) (node (node (lf 927837190347636870) (lf 11677769774) (lf 927837190347636870) (lf 927837190347636870)) (lf 12416622745) (lf 123709622395033) (lf 3293443)) (node (node (lf 120407060603019) (lf 131956025983066) (lf 120407060603019) (lf 120407060603019)) (lf 118210990497927) (lf 6376054863) (lf 3244349)) (node (lf 1384489) (lf 15906611405) (lf 59930565173323) (lf 3539307))) (node (node (node (lf 22541666230281) (lf 95667980976156) (lf 22541666230281) (lf 22541666230281)) (lf 11879702673) (lf 6241853525) (lf 139104664576213)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 102816283967642) (lf 120410684874907) (lf 3178773)) (node (node (lf 19193348110) (lf 16241279077) (lf 19193348110) (lf 19193348110)) (lf 7047159881) (lf 63229100089443) (lf 3244363)) (node (lf 1400875) (lf 936862535504150670) (lf 68727060930667) (lf 3473779))) (node (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (lf 7717937171) (lf 12617996333166656897094) (lf 1693423836420964440)) (node (node (lf 954862087519273109) (lf 15704342595) (lf 954862087519273109) (lf 954862087519273109)) (lf 614467) (lf 68725987057749) (lf 3227941)) (node (lf 123155772539024) (lf 58829979623499) (lf 2007269) (lf 3539287)) (node (lf 129205167022219) (lf 62128917192721) (lf 130307900154029) (lf 3416479))) (node (node (node (lf 5301739535) (lf 15436374118) (lf 5301739535) (lf 5301739535)) (lf 12148170901) (lf 5973401673) (lf 16980541660)) (node (node (lf 3959660571) (lf 133054732320846) (lf 3959660571) (lf 3959660571)) (lf 1876181) (lf 139103322218709) (lf 3522863)) (node (lf 1876141) (lf 8634004080183119200394) (lf 1044962122311188646) (lf 3539297)) (node (lf 15906250925) (lf 132506252353681) (lf 132507057856689) (lf 102264245534736))))) (node (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 26941189349391) (lf 50033618231379) (lf 132506990543024)) (node (node (lf 5301723143) (lf 16241279011) (lf 5301723143) (lf 5301723143)) (lf 3825623079) (lf 6510288969) (lf 1056893)) (node (node (lf 50031738724379) (lf 15369683030) (lf 50031738724379) (lf 50031738724379)) (lf 56630687899719) (lf 139103053717661) (lf 3408183)) (node (lf 6912548903) (lf 7315497035) (lf 7047274537) (lf 3424615))) (node (node (node (lf 4765048839) (lf 113259898847256) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 133605361377491) (lf 16309313715)) (node (node (lf 11879456911) (lf 133052584837166) (lf 11879456911) (lf 11879456911)) (lf 33539064487963) (lf 51133398278219) (lf 3482023)) (node (node (lf 981870491076804746) (lf 126458870415456) (lf 981870491076804746) (lf 981870491076804746)) (lf 7896134315035445444742) (lf 106390194929471084095537232) (lf 3178821)) (node (lf 7046832169) (lf 43435743043599) (lf 1630361895557480490) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 117658213859356) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653521) (lf 14564368595) (lf 1135041812513980596)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (lf 68723570860077) (lf 990912328639266970) (lf 3522841)) (node (node (lf 157236471218190) (lf 131956831289446) (lf 157236471218190) (lf 157236471218190)) (lf 13490512009) (lf 8634112179769926238370) (lf 3490127)) (node (lf 58827831894059) (lf 53331750412365) (lf 59930564993069) (lf 3375481))) (node (node (node (lf 13624369291) (lf 13825064995) (lf 13624369291) (lf 13624369291)) (lf 837768498751226002) (lf 14564384979) (lf 2072701)) (node (node (lf 117657945956486) (lf 16241942642) (lf 117657945956486) (lf 117657945956486)) (lf 1728707) (lf 105180088500219139439820828) (lf 3260711)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 1612345848116297766) (lf 3473755)) (node (lf 8633913991695749628042) (lf 132505178595529) (lf 9298226494919463764140) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 126453501706256) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 50033618214931) (lf 64329148555315)) (node (node (lf 96216999387271) (lf 102266258800686) (lf 96216999387271) (lf 96216999387271)) (lf 20804157478) (lf 103971162662587912732344344) (lf 1056865)) (node (node (lf 6107127819) (lf 133055269191766) (lf 6107127819) (lf 6107127819)) (lf 56630687883271) (lf 6510338139) (lf 3522871)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 132506789404873) (lf 3211625))) (node (node (node (lf 10134610055) (lf 15369175064) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 8929188018558074372242) (lf 2007157)) (node (node (lf 1812111379) (lf 113262180548666) (lf 1812111379) (lf 1812111379)) (lf 1414163272303001626) (lf 12765570287955625001034) (lf 3424519)) (node (node (lf 33537051025429) (lf 138553498501216) (lf 33537051025429) (lf 33537051025429)) (lf 5436416071) (lf 12987084341976450662480) (lf 3293509)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 129207851638955) (lf 3457393))) (node (node (node (lf 2885804043) (lf 15369207836) (lf 2885804043) (lf 2885804043)) (lf 8855234388183685070992) (lf 14832836821) (lf 1990871)) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 11658617006051033448476) (lf 53332555817037) (lf 3408159)) (node (node (lf 1286289) (lf 133056611369066) (lf 1286289) (lf 1286289)) (lf 15638143177) (lf 827491) (lf 3293523)) (node (lf 102816082665643) (lf 44535523123217) (lf 110016824868412175078228012) (lf 3473785))) (node (node (node (lf 918820095555379338) (lf 14630469667) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825639475) (lf 972895731106496662) (lf 14020102025498824900700)) (node (node (lf 1261056277933662216) (lf 119860592590926) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 1646787) (lf 139103322218715) (lf 3309867)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 15638257863) (lf 3318163)) (node (lf 7315234859) (lf 132505178595473) (lf 62129722695729) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 97318524510351) (lf 102158438002440724053245970) (lf 1666395641519685682)) (node (node (lf 113811198697607) (lf 117659421818926) (lf 113811198697607) (lf 113811198697607)) (lf 466969) (lf 123709622509721) (lf 3195139)) (node (node (lf 102814874558611) (lf 15369715802) (lf 102814874558611) (lf 102814874558611)) (lf 118211393167559) (lf 6376087639) (lf 3473723)) (node (lf 783718705347707014) (lf 13758980237) (lf 1049465172316979368) (lf 3441003))) (node (node (node (lf 13356032135) (lf 133051108442136) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 6241820755) (lf 8389566549)) (node (node (lf 5570256915) (lf 12483076154) (lf 5570256915) (lf 5570256915)) (lf 12550815914) (lf 121510733439179) (lf 3244303)) (node (node (lf 14832345243) (lf 15705350250) (lf 14832345243) (lf 14832345243)) (lf 5973352521) (lf 15101272273) (lf 3293511)) (node (lf 12416524425) (lf 114912858267791) (lf 1062978719843958954) (lf 3359091))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 63225475784723) (lf 9003002018649834406036) (lf 7852597305)) (node (node (lf 117108525703317) (lf 1876163) (lf 117108525703317) (lf 117108525703317)) (lf 1507504) (lf 51133398294557) (lf 3522847)) (node (node (lf 15100747921) (lf 138554706460786) (lf 15100747921) (lf 15100747921)) (lf 50033081294923) (lf 1876195) (lf 3424599)) (node (lf 102816082649227) (lf 62128917192781) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 1140973579) (lf 1876003) (lf 1140973579) (lf 1140973579)) (lf 4094107701) (lf 53332287348809) (lf 139104664527069)) (node (node (lf 1269787) (lf 126457662455886) (lf 1269787) (lf 1269787)) (lf 1876169) (lf 139103053766861) (lf 3440943)) (node (lf 1482921) (lf 129206509461643) (lf 15504007335) (lf 3473761)) (node (lf 11879686315) (lf 132506252353737) (lf 13577380161132188794928) (lf 9663963152)))) (node (node (node (node (lf 2617319431) (lf 95667712540696) (lf 2617319431) (lf 2617319431)) (lf 96768768688294) (lf 118211795902611) (lf 16443662515)) (node (node (lf 1187857) (lf 15369355310) (lf 1187857) (lf 1187857)) (lf 12416524441) (lf 1008925627905638552) (lf 3326211)) (node (node (lf 120409073885339) (lf 133055537627226) (lf 120409073885339) (lf 120409073885339)) (lf 127007083520135) (lf 778327) (lf 3277117)) (node (lf 3825541159) (lf 15906480269) (lf 59930565173291) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 102265050841116) (lf 40133852274697) (lf 40133852274697)) (lf 16174686383) (lf 7852466261) (lf 139104664576181)) (node (node (lf 10403111059) (lf 133053390143546) (lf 10403111059) (lf 10403111059)) (lf 102816283967642) (lf 120960977617098) (lf 3277077)) (node (node (lf 157236471218190) (lf 16242221170) (lf 157236471218190) (lf 157236471218190)) (lf 7047028745) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 32438747504683) (lf 114363102478478) (lf 62129722712141) (lf 3539315))) (node (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (lf 92487031319405306755432466) (lf 1540282755513507922) (lf 1693423836420964408)) (node (node (lf 118207768879251) (lf 15705071722) (lf 118207768879251) (lf 118207768879251)) (lf 680003) (lf 53332555767837) (lf 3260709)) (node (lf 319523) (lf 58829040082955) (lf 1892455) (lf 3277145)) (node (lf 6862972516324592599178) (lf 123709085573325) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 43433863553039) (lf 15704342563) (lf 43433863553039) (lf 43433863553039)) (lf 16443154611) (lf 5973401625) (lf 16980476124)) (node (node (lf 6107144219) (lf 138552290541646) (lf 6107144219) (lf 6107144219)) (lf 1026937276964864194) (lf 123709890928797) (lf 3162419)) (node (lf 1876149) (lf 8634058123378647646346) (lf 1908841) (lf 3162467)) (node (lf 15906218125) (lf 8265082710607389065360) (lf 132507057660081) (lf 9664225296))))) (node (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 63227757764691) (lf 132506722107568)) (node (node (lf 5301985295) (lf 16241680498) (lf 5301985295) (lf 5301985295)) (lf 170428060811302) (lf 53332287234073) (lf 8658067569)) (node (node (lf 3959644179) (lf 126458199326806) (lf 3959644179) (lf 3959644179)) (lf 56630687948871) (lf 139103053652125) (lf 3424567)) (node (lf 3154436103) (lf 5167996941) (lf 7584161865) (lf 3457383))) (node (node (node (lf 9666409167489381498887) (lf 117657945423896) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 26941189365777) (lf 120410953375891) (lf 16309182643)) (node (node (lf 14026940559) (lf 138550143057966) (lf 14026940559) (lf 14026940559)) (lf 33539064422427) (lf 51133398278171) (lf 3514795)) (node (node (lf 981886983818403986) (lf 128657893703776) (lf 981886983818403986) (lf 981886983818403986)) (lf 8486430125394151096454) (lf 12986944728738600517712) (lf 3195205)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 130307900334283) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 119857237147676) (lf 900812294652502150) (lf 900812294652502150)) (lf 16174686377) (lf 14832804051) (lf 1103514964915290292)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860061) (lf 120410617757850) (lf 3244315)) (node (node (lf 10537345169) (lf 133056342933606) (lf 10537345169) (lf 10537345169)) (lf 14564335817) (lf 8929260084949279064226) (lf 3539279)) (node (lf 58827026554891) (lf 62127843434573) (lf 68727060930637) (lf 3408249))) (node (node (node (lf 13624500363) (lf 13825761358) (lf 13624500363) (lf 13624500363)) (lf 1089973376486105250) (lf 14564384967) (lf 68727329366109)) (node (node (lf 117657878806662) (lf 16912449603) (lf 117657878806662) (lf 117657878806662)) (lf 1859779) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 1612345848116068390) (lf 3490139)) (node (lf 1417261) (lf 114912858284177) (lf 9298240007367613317292) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 128652524994576) (lf 1335435) (lf 1335435)) (lf 1360113478899384334) (lf 63227757748243) (lf 64329148424243)) (node (node (lf 113809185431687) (lf 11677491246) (lf 113809185431687) (lf 113809185431687)) (lf 1515577) (lf 123709622509781) (lf 8657969249)) (node (node (lf 6107389979) (lf 138552827412566) (lf 6107389979) (lf 6107389979)) (lf 98530627489893313900199942) (lf 6510338135) (lf 3359035)) (node (lf 96218610196615) (lf 14027432139) (lf 132506789404841) (lf 3309929))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 8929206032956583854226) (lf 8389566579)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 1414163272302936090) (lf 12765570287955625000986) (lf 3211529)) (node (node (lf 10478164980977407000588) (lf 15435874405) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 5973286983) (lf 12987084341976316444752) (lf 3342661)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 129758144512202) (lf 3482023))) (node (node (node (lf 5033287691) (lf 126454307012636) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 16443449557) (lf 1892567)) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (lf 11658900734477227950124) (lf 68725987057755) (lf 3440927)) (node (node (lf 15100780689) (lf 138554169589866) (lf 15100780689) (lf 15100780689)) (lf 15638012041) (lf 860261) (lf 3342675)) (node (lf 129204361732267) (lf 62128917192783) (lf 110016824881924623227781164) (lf 3506553))) (node (node (node (lf 918828891648401546) (lf 14631067738) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074931) (lf 1777753) (lf 14020102025498824900668)) (node (node (lf 10268893333) (lf 123159127523406) (lf 10268893333) (lf 10268893333)) (lf 1679555) (lf 123709890977949) (lf 3326251)) (node (lf 1384611) (lf 129207314784459) (lf 15638257831) (lf 3375457)) (node (lf 4094042157) (lf 132506252353741) (lf 62129454063665) (lf 3539327)))) (node (node (node (node (lf 873787397950750854) (lf 85772107743256) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524477583) (lf 102158438020455122562727954) (lf 1666395090623021106)) (node (node (lf 783705509597364358) (lf 119858445107246) (lf 783705509597364358) (lf 783705509597364358)) (lf 3825639449) (lf 119311441666201) (lf 3227907)) (node (node (lf 120407060603027) (lf 126458467762266) (lf 120407060603027) (lf 120407060603027)) (lf 127007486189767) (lf 6376087631) (lf 3506491)) (node (lf 1035923583082487970) (lf 14832771277) (lf 1080992018976014504) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 7852433491) (lf 8389566517)) (node (node (lf 5570453523) (lf 126456320278586) (lf 5570453523) (lf 5570453523)) (lf 12550815898) (lf 121510733439131) (lf 3375377)) (node (node (lf 990878240020267148) (lf 16107044965) (lf 990878240020267148) (lf 990878240020267148)) (lf 7047094345) (lf 123709823844560) (lf 3342663)) (node (lf 15637881001) (lf 113813078204559) (lf 129207784521898) (lf 3391859))) (node (node (node (lf 80396297311661228071944203) (lf 138548935098396) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3959840787) (lf 1761367) (lf 7852466233)) (node (node (lf 810733705035423890) (lf 15435874371) (lf 810733705035423890) (lf 810733705035423890)) (lf 1597507) (lf 68725718605901) (lf 3178789)) (node (lf 1843353) (lf 58829174317131) (lf 1908965) (lf 3473751)) (node (lf 129205167055019) (lf 62127843418129) (lf 139104127639757) (lf 3375485))) (node (node (node (lf 1140973575) (lf 1876131) (lf 1140973575) (lf 1140973575)) (lf 7852204085) (lf 6510288983) (lf 139104597410012)) (node (node (lf 1946378259) (lf 128656685744206) (lf 1946378259) (lf 1946378259)) (lf 1745101) (lf 121510733389981) (lf 3457327)) (node (lf 1876137) (lf 129207314768011) (lf 127008828350631) (lf 3490145)) (node (lf 11611234445) (lf 123709085524113) (lf 13577380161131920359472) (lf 10939924496)))) (node (node (node (node (lf 4764803079) (lf 102264782405656) (lf 4764803079) (lf 4764803079)) (lf 96768768688270) (lf 133605361361107) (lf 134706483716275)) (node (node (lf 26939175837705) (lf 126455514972206) (lf 26939175837705) (lf 26939175837705)) (lf 101716906541208) (lf 977398781112287384) (lf 3350935)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 127008023109831) (lf 778319) (lf 3326269)) (node (lf 2751782921) (lf 1695823) (lf 1630362445917470794) (lf 3244397))) (node (node (node (lf 9740205152083120300038) (lf 10469531676) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 132503030849681) (lf 7852499029) (lf 134706483601589)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (lf 33539064504349) (lf 990912328639266970) (lf 3375385)) (node (node (lf 19193905178) (lf 16912449637) (lf 19193905178) (lf 19193905178)) (lf 14027399367) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 58827026571307) (lf 114363102445710) (lf 62129722712109) (lf 3309941))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (lf 102816485367955) (lf 1540282755513507910) (lf 1693423836420833336)) (node (node (lf 118207768879239) (lf 16107044931) (lf 118207768879239) (lf 118207768879239)) (lf 811075) (lf 68725987057741) (lf 3309861)) (node (lf 352291) (lf 58829979639883) (lf 57731273482311) (lf 3359067)) (node (lf 8633913991695816810658) (lf 132505178595533) (lf 139104396091565) (lf 3506557))) (node (node (node (lf 3154239499) (lf 15704809578) (lf 3154239499) (lf 3154239499)) (lf 12416622741) (lf 6510288981) (lf 139104597410012)) (node (node (lf 32437539397651) (lf 119861129461846) (lf 32437539397651) (lf 32437539397651)) (lf 1630279) (lf 139103322218701) (lf 3277107)) (node (lf 1026919682631073954) (lf 1679437) (lf 7584161895) (lf 3309923)) (node (lf 1062946280693907596) (lf 8855378520966094717072) (lf 132506789224625) (lf 13087408144))))) (node (node (node (node (node (lf 1335431) (lf 9664503824) (lf 1335431) (lf 1335431)) (lf 25841409253391) (lf 63227623530515) (lf 1085497268139327664)) (node (node (lf 81605370723237347941498886) (lf 16912449571) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 20804206642) (lf 6510288921) (lf 8658067553)) (node (node (lf 6107127827) (lf 128657222615126) (lf 6107127827) (lf 6107127827)) (lf 47834057990151) (lf 8265136760400524181660) (lf 3473719)) (node (lf 6912598055) (lf 6241787981) (lf 7584161833) (lf 3506535))) (node (node (node (lf 9597689991) (lf 119856968712216) (lf 9597689991) (lf 9597689991)) (lf 62125695688749) (lf 133605361344659) (lf 133605898215603)) (node (node (lf 14027202705) (lf 12482797626) (lf 14027202705) (lf 14027202705)) (lf 32439015923739) (lf 51133398212635) (lf 3547567)) (node (node (lf 981886983818403978) (lf 131956428636256) (lf 981886983818403978) (lf 981886983818403978)) (lf 8486466154191170060422) (lf 12987084341976450695256) (lf 3227973)) (node (lf 11879653543) (lf 100948774286038799349235726) (lf 130307900334251) (lf 3408241))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 16443416787) (lf 9298262528114529304756)) (node (node (lf 1220629) (lf 14630469699) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 1810525) (lf 3391773)) (node (node (lf 1286297) (lf 138553901154406) (lf 1286297) (lf 1286297)) (lf 15638077641) (lf 8929278099347788546210) (lf 3162451)) (node (lf 90067113590792198824411146) (lf 53331750412361) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 15944059559947) (lf 14362001443) (lf 15944059559947) (lf 15944059559947)) (lf 1089970077883973778) (lf 14430134471) (lf 68727329235005)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 696397) (lf 123709890978005) (lf 3162411)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 1612345298024710182) (lf 3539291)) (node (lf 3288703019) (lf 132506252353743) (lf 1974385) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 131951059927056) (lf 1597579) (lf 1597579)) (lf 1360112928808026126) (lf 63228026183699) (lf 1666395641519816786)) (node (node (lf 113811198713999) (lf 13087653934) (lf 113811198713999) (lf 113811198713999)) (lf 466997) (lf 119311441764505) (lf 3162371)) (node (node (lf 50031738707979) (lf 123159932829786) (lf 50031738707979) (lf 50031738707979)) (lf 98531217785703672605851654) (lf 6510338127) (lf 3391803)) (node (lf 127005338443943) (lf 14832738507) (lf 132506789159081) (lf 3359083))) (node (node (node (lf 13355835527) (lf 128653061865496) (lf 13355835527) (lf 13355835527)) (lf 11879702701) (lf 1744981) (lf 7852679253)) (node (node (lf 5570207763) (lf 119859250413626) (lf 5570207763) (lf 5570207763)) (lf 1414162721943142426) (lf 12765570287955624935450) (lf 3326217)) (node (node (lf 10478164998020038606868) (lf 15436914790) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7047028807) (lf 15101305049) (lf 3162439)) (node (lf 11879653513) (lf 114912858300615) (lf 129758144512170) (lf 3506545))) (node (node (node (lf 2885902347) (lf 128653330300956) (lf 2885902347) (lf 2885902347)) (lf 3959857203) (lf 16443482325) (lf 16242229462)) (node (node (lf 10182981059645553156114) (lf 1876035) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11658900734476825231388) (lf 53332555816989) (lf 3473695)) (node (node (lf 1843357) (lf 133057014022256) (lf 1843357) (lf 1843357)) (lf 8560262142083443769480) (lf 893029) (lf 3359063)) (node (lf 102815948431499) (lf 53331750412305) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 918828892453707914) (lf 15033172003) (lf 918828892453707914) (lf 918828892453707914)) (lf 3557187605) (lf 53332287348821) (lf 14020102025498824769596)) (node (node (lf 10268893321) (lf 13825253454) (lf 10268893321) (lf 10268893321)) (lf 1679561) (lf 139103053766869) (lf 3359023)) (node (lf 1482915) (lf 129207314800843) (lf 128108608413863) (lf 3408225)) (node (lf 7315267629) (lf 123709085556881) (lf 13577380161132188991568) (lf 83572547584016)))) (node (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 120410953392339) (lf 16443662563)) (node (node (lf 927820697673220230) (lf 123156980039726) (lf 927820697673220230) (lf 927820697673220230)) (lf 3825541145) (lf 123709622493337) (lf 3260675)) (node (node (lf 102814874558603) (lf 128657491050586) (lf 102814874558603) (lf 102814874558603)) (lf 113812943986823) (lf 778331) (lf 3522875)) (node (lf 1035920284480454790) (lf 15906513101) (lf 1925227) (lf 3506539))) (node (node (node (lf 13745036271623) (lf 10469269532) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849705) (lf 5704933397) (lf 112434676543674628493180980)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 12550750362) (lf 121510733373595) (lf 3457297)) (node (node (lf 6375563279) (lf 16108003440) (lf 6375563279) (lf 6375563279)) (lf 5436416009) (lf 1859683) (lf 3162443)) (node (lf 15637749897) (lf 114363102478534) (lf 1941613) (lf 3424627))) (node (node (node (lf 10403029131) (lf 11677319203) (lf 10403029131) (lf 10403029131)) (lf 7718002739) (lf 48934106587207) (lf 7047159865)) (node (node (lf 954848893111279762) (lf 15436636262) (lf 954848893111279762) (lf 954848893111279762)) (lf 581699) (lf 68725718605853) (lf 3195173)) (node (lf 1843345) (lf 43435877294091) (lf 1941733) (lf 3490135)) (node (lf 129204361715851) (lf 62128917192777) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 3154255887) (lf 15435874339) (lf 3154255887) (lf 3154255887)) (lf 12416622771) (lf 53332287348761) (lf 16980541676)) (node (node (lf 1946378251) (lf 131955220676686) (lf 1946378251) (lf 1946378251)) (lf 1876173) (lf 139103053766813) (lf 3506479)) (node (lf 1482925) (lf 8043708269824413548682) (lf 15503777959) (lf 3514795)) (node (lf 15906218155) (lf 132505178546321) (lf 132507057856721) (lf 95667175669776)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 96768768655502) (lf 120410819158163) (lf 134706483585203)) (node (node (lf 10035244958226898321416) (lf 128654538260526) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1531963) (lf 1008925627905540248) (lf 3416479)) (node (node (lf 120409073868939) (lf 15033213024) (lf 120409073868939) (lf 120409073868939)) (lf 118211393151111) (lf 1843297) (lf 3350935)) (node (lf 3825606697) (lf 44535523139599) (lf 1630362445917470762) (lf 3309933))) (node (node (node (lf 9740205152083657170950) (lf 13087506460) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686289) (lf 6241820693) (lf 139104664330421)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 120960977617050) (lf 3424537)) (node (node (lf 157236471218190) (lf 16913309820) (lf 157236471218190) (lf 157236471218190)) (lf 14564270279) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 58827831877675) (lf 113813011087502) (lf 68726792478797) (lf 3342709))) (node (node (node (lf 13624270987) (lf 1597475) (lf 13624270987) (lf 13624270987)) (lf 133603213615283) (lf 1540282755446358086) (lf 1693417238545760312)) (node (node (lf 83573018345606) (lf 16107724912) (lf 83573018345606) (lf 83573018345606)) (lf 1630403) (lf 53332555702301) (lf 3326245)) (node (lf 417827) (lf 58829174300683) (lf 57731273252903) (lf 3391835)) (node (lf 8633859947400709554314) (lf 114912858316945) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 5301723147) (lf 16107044899) (lf 5301723147) (lf 5301723147)) (lf 16443187381) (lf 53332287332377) (lf 1056863)) (node (node (lf 50029725442067) (lf 123159664394326) (lf 50029725442067) (lf 50029725442067)) (lf 47834058006599) (lf 123709890863261) (lf 3309875)) (node (lf 1368103) (lf 5436448843) (lf 62129454243913) (lf 3342691)) (node (lf 1433647) (lf 8855446076609772716176) (lf 132506990739664) (lf 113259361976336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2556402822d112d 0xe924abc54f0b95 0xbea4acc3cd0a1e 0xcf41dd495b868a) (w 0x1dc105495d877e 0x25863f1878092bf 0x1bca4b1c7e30d91 0x15f449149658f92)) (q (w 0x25a6243882c92cf 0x25ae49384871061 0xad24b6c05d0129 0xf7c1dd496f8176) (w 0x25a64b4892292e3 0x1ea24b9c7c90f8d 0x25de3e389758f92 0xbea4bcc10d1161))) (q (q (w 0x1f8c3774495892a 0x25ee3e487708ddf 0x1974295897d8f8e 0x2606288852a92ff) (w 0x22d24c1c57d0cb1 0x1db24c2c915021a 0x1fac340498792c6 0x262e36886a51313)) (q (w 0x1f84340498d8282 0x26463e1898f8d52 0x1db24c9c7e30f85 0x261c4c049958fc6) (w 0x1db43f187e0932f 0x266e29589998d02 0x15844cec9610f85 0x1c324cfc57d1306)))) (q (q (q (w 0xf64405470d8fc6 0x1dac36e49a19286 0x268e174816b0e56 0x1e124d2c9910cb9) (w 0x26a62b389a78d46 0x260a4d5c9970279 0x1f0c32d49ad9322 0x26c64c98700935f)) (q (w 0xaca4d9c36f0975 0xb942d649b583aa 0xe344ad49b785c2 0x1e924ddc3bd1373) (w 0xf9417d49bd8fc6 0xd2401a43df87be 0x1a9c36943498762 0x1c9c3e0879c8da7))) (q (q (w 0x8822e5c2e90b96 0x61c10449bf83aa 0x270e0dc82b69383 0x1b3a4e2c6ef0f49) (w 0xefa4e3c6f50f5a 0xbf41de49c985fa 0x27361ec852a9397 0xefa4e7c10d027d)) (q (w 0x145c48749bb9376 0x70c10549d18a22 0x195e32b85f493a7 0x27560b382610029) (w 0x1bea4ebc3e90779 0x15bc2c946fb8fa2 0xafc336456f8682 0x1e024ecc6830c6a))))) (q (q (q (q (w 0x17c23c0c5ef137a 0x16e42be866112ee 0xf7417d49db8d06 0x4fa4eec33d064a) (w 0x9dc13149df938e 0x278e0fb867693c3 0x8324f2c5cf0bfd 0x50436786a30dea)) (q (w 0x27a60a7881493cf 0xba43b487c10e4d 0x173c2d644e389c6 0x27b614c817c93d7) (w 0x27be3eb87d90edd 0x27c646288690029 0x1dd24f9c6a90fa9 0x1eb43a049f58eee))) (q (q (w 0x27e61d587e913ef 0x1bdc4fdc7770e85 0x27fe350870493fb 0x261c2944a018512) (w 0x45408c80149407 0x1db43f1875c822b 0x28163ec870e8ebb 0x21b400a4a078d96)) (q (w 0x239c00a486d9192 0x233400a4a099112 0x217400a4a0b90e2 0xf8417d485d9152) (w 0x283e18e83b6941b 0x1a02506c4e91419 0x13e417d4a118fce 0xa6c4f64a1389fa)))) (q (q (q (w 0x13cc1b484c093db 0x123e2478494942b 0x49224ac6a30de9 0xbea092c1270016) (w 0x146c486412787b6 0x286628d88e8942f 0x286e00780130241 0x5250cc51d1431)) (q (w 0x12ea43ac2fb10ea 0x1c0250ec2e105c6 0x26c41444a1f8fc6 0x1c22511c65d1443) (w 0x1b441448a258d4a 0x155c2ac8674944f 0x28ae3e487529453 0x28be22e8a2d8d9a))) (q (q (w 0x1f0c518c7e30e9d 0x28d632e845d1467 0x1b3251bc9bd0d91 0x289c09c4a3993fe) (w 0x17d435387b09477 0x28fe05d80e4947b 0x1bd4520c7ad0fd1 0x290e10686f58d02)) (q (w 0x834522c6a70df1 0x1174515873e948f 0x292e27982fa9493 0x1174526ca310ed9) (w 0x1f643eb4a4f8a52 0x1a9635286d094a3 0x21a6481886902f9 0xaca529c72305d1)))))) (q (q (q (q (q (w 0x19da52ac16502ce 0x27b452bc5570ab2 0x22240be4a5594aa 0xa6c52a8889927e) (w 0x1a7436f4a598532 0x7cc159469d82d6 0x18415946df85a6 0x26642944a5b856a)) (q (w 0x297e0ea821a94bb 0x1c0a530c23b05a5 0x93415a4a63940a 0x299e27584be94cb) (w 0x29a63b687e30e79 0x1d44535c7d90ebd 0x29b651c81388ea3 0x2542537c3130779))) (q (q (w 0x284a538c8fb07ce 0xf9c1f988c111e2 0x29d64fb86ce94e7 0x224a4b2c9650e09) (w 0x17c04a4a778a36 0xc9a53cc3bd076e 0x146c4814a7b85be 0x29fe517814094fb)) (q (w 0x14744484a819126 0x146c28b88fc9507 0x2a1e1b884ba950b 0x1592544c51b1189) (w 0xeac4744a8b8afa 0x1a8c3a9874108ba 0x50436686cf0d42 0x21644478014951b)))) (q (q (q (w 0x23044328014951f 0x146c28888fe90cb 0x2a4e28889229523 0x24a454ac5391249) (w 0x14444904a978a22 0x2a6e28888709533 0x2a7642380fb121d 0x87254fc68b1245)) (q (w 0x1812550c09103a6 0xd1c2c949dd93ba 0x2132551c6030c02 0x1faa552c8b501f2) (w 0x1b4636887eb8eee 0x2a9e344868b124d 0x2aa61a2834b0c09 0x17d4555c6a30f55))) (q (q (w 0x18c2d88546955b 0x11d44494aaf801e 0x24ac26b890e9563 0xe5c2f24ab3908e) (w 0xbd41ff4ab58aae 0x1f8c3c74ab785e2 0xef255dc7c31573 0x5dc14e4abd8642)) (q (w 0x2fc1334abf82e2 0x17c2560c2b3056e 0x259c10789c5938a 0x61c03b85b9045a) (w 0x72c5518897124e 0x19fc56081b903ee 0x2b0e491892110e2 0x1c44562c7c90f6d))))) (q (q (q (q (w 0xb1412b82ab0c22 0x2b0c45880f9158f 0xa6c14c89ed108e 0x14e44908871028e) (w 0xb44494862d1246 0xe5c0fb85e29587 0x225c30286010436 0x259c0bf8187124e)) (q (w 0x1c0c32d82850af6 0x1ed4354869f0f86 0x248433f86110f66 0x18b449289230a72) (w 0x46c0ac4ac99256 0x249404d8ac313a2 0x288c236846a9587 0xefc0bf80310972))) (q (q (w 0x282c047831f043e 0x147408e81df11da 0x20140a889d1157e 0xad415980611586) (w 0x2b2412682571162 0x21c4146867f05a2 0x192c494862d0c9a 0x2b0e495851b11fe)) (q (w 0x61c493823b112d 0x2b364de878e9597 0x1802567c7e30f65 0xe5c2f14ad18b6e) (w 0x5d40da86050c02 0x2b5618f83bc95a7 0x11aa56bc1871229 0x13141b483b5091e)))) (q (q (q (w 0x1e9256cc42501b6 0x1f643814adb959e 0x18441428add8f6a 0x9341594adf84ae) (w 0x1eca571c1b915c3 0x184433789f393e6 0x2b9633f8257058a 0x14b2573c31f077d)) (q (w 0x1444561452d92fa 0x2ba6225846a9587 0xef2575cacd0b41 0x192c4004aed8782) (w 0x15ac2c94aef9022 0x178a578c5550682 0x192c4a24af38aae 0x19244854af58c9a))) (q (q (w 0x2bd657a8af7920a 0x1f1257cc2770569 0x8ec3004afb94a2 0x61c10f889695fb) (w 0x25941424aff82fe 0x95c0e18b01841e 0x2c163e8868e9607 0x2c1e0b580010daa)) (q (w 0xaca0dec1bd038a 0xad402d86df03be 0x21c44948b031162 0x9340ff80711586) (w 0x2c0e317865c838b 0x24920e2c5110389 0x7160e28b098a22 0x2a42585c4870cb9))))))) (q (q (q (q (q (q (w 0x7160e28b0d8c96 0x24a2564c55b1591 0x8341118ac9161a 0xa1438286a10de6) (w 0x18120e2c071038a 0x18b43084ac98762 0x71628881c4961b 0x11b423580bd0569)) (q (w 0x47426283b51446 0x192c494862d0cfe 0x2c3e212851d11da 0x22c2588c7d90f69) (w 0x2445058b0f15be 0x147431688ed0126 0x144449588971252 0x2a444e8864b152e))) (q (q (w 0x2b7414341c5838a 0xad44584adf8c22 0x2b7c587c24d04ae 0x1444494892b0c5a) (w 0x2c4e548864b152e 0x4744238ac71161 0x2c4c0798ac7822a 0x23b404980911416)) (q (w 0x225c494851d0c5a 0x2a5c28888cd1256 0x2a444e88a9b0c96 0x2a4a0e2c1c5030e) (w 0x7160e28a910c9a 0x193a589c62d1219 0xa4c4144b158c12 0x184456e828a962f)))) (q (q (q (w 0x1bdc352813895bb 0x5c0de820f1633 0x964458811d002a 0x232c437807104ae) (w 0x3cc43888cd123e 0x282a56ecadd00b6 0x3cc43888cd158e 0x225c0c38adc958f)) (q (w 0x14e402d8ac70126 0xb4a563c51d11da 0x1bc41068add8446 0x184258dc7b50d3e) (w 0x225c0c38b1b161e 0x2c3e492853900e2 0x2c3c04980911415 0x14744768ac715b2))) (q (q (w 0xa3c149882913a2 0x248c494862d0522 0x2494548864d0c96 0x2b0c46689211256) (w 0xd442ce41c5838a 0x71628881c4958f 0x1a3e348868f0001 0xb4a348c33d14f5)) (q (w 0xa2256cc1df03e6 0x8bc0f04b0f8526 0x168258dc21f0442 0x8ec3024b1d8f1e) (w 0x2c763548b1c963f 0x2802590c62d0c25 0x26c43304b238526 0x1a441dd4b258512))))) (q (q (q (q (w 0x1f643784691877e 0x225a594c70f164f 0x61c4494b2b8442 0x5941104b2d95ea) (w 0x65258dcb1b02c6 0x914169419582c6 0x1e4c4e185a2965f 0x93430887b70d42)) (q (w 0x2cc62628351056a 0xf8c2ce85b9124d 0xda435082fb0f26 0xefc1de87b706a2) (w 0x100423384170c1e 0x192c494862d119a 0x123c58b865c9667 0x225a58bc8cd08da))) (q (q (w 0xc409c822100ee 0x1dc0bf8b2a966b 0x20a414981391446 0x2cd4235846d091e) (w 0x23b418f88cd0cfe 0x61c1444a238a3a 0x8841498b2b912e 0x11ac06e80311052)) (q (w 0x1a843e18705162e 0x288c36486cd0d52 0x16e449383eb100a 0x19fc2d1859d0372) (w 0xef432589290c5a 0x23b418f83bf06a2 0x2b2c57f46c98a3a 0xa4c32d828912ce)))) (q (q (q (w 0x2c5c23580dd1052 0x1aa434f87c30e06 0xda4364878f0f22 0x47c505831f077e) (w 0x19fc59880f3023a 0x192c494862d0c9a 0x1a7e28e88ed1666 0x2c6c18f803108d5)) (q (w 0x211c44b81150232 0xaac15782c50386 0x95c49288cd01e6 0x1b2632589291162) (w 0x70c4938a61112d 0xd4433585a30b72 0x19fc25f84c5098e 0x2c5c1b483be8f1f))) (q (q (w 0x1e4c3c786c908ca 0x1a843e187d50e22 0x18443d987b70d52 0x2ccc34f88b104ae) (w 0x24a4316851d11da 0x2b0c33f892b124a 0x2a6c54c89d1038a 0x1934549864b152e)) (q (w 0x76a0e2c5111522 0x17408d81150126 0x1b261f182fa8d3f 0x105c1cc83b70bca) (w 0x1e3e26284c108ce 0x1ece01580bb0029 0x83a511c257055d 0x1a9c38b4ac3830e)))))) (q (q (q (q (q (w 0x1c5e3ef8a230d4f 0x2c2a565c62d0cdd 0x121c2968aff8526 0x2c2e0c385668a5b) (w 0x2c5e0b485530a89 0x16d2598c4e10cd5 0xefa599c06100c6 0x18b44944b3586de)) (q (w 0x1c5c3354b378c96 0x12ec08e84c71162 0x19fc18f84671416 0x24a44958b3701e6) (w 0x16dc2da81b91666 0x1474476836f0b5a 0x23343258b1713a2 0x714548864d0a22))) (q (q (w 0x105c57484ba8e2f 0xe5c55a83e305f6 0x1c5c1df83b70f66 0xdbc2da85ad03ee) (w 0x147458b88ed1666 0x714548864d0c96 0x14444908871119a 0x7dc3c7471793a2)) (q (w 0x2c5c1b785b50b5a 0x23b23c7c64d0c96 0x1c5c3c787b38a3a 0x714466892113a2) (w 0x17c2da41c58a22 0x714548471780ba 0x1e3e2be8660838b 0x1cf2438c5cf0b5d)))) (q (q (q (w 0x14443d949bd937a 0x2ba64e8836f0f67 0x88259bc62b0ce9 0x87259cc17f0372) (w 0x18ac33c4b3b83aa 0x2cfe1ec85f4967b 0x6e44384b418afa 0x2d1614988249687)) (q (w 0x18525a3c5111051 0xb942a24b4984ae 0xc4c1ff4b4b82d2 0x292a5a6c3bf0776) (w 0x2d3e25d8a4b89de 0x225c4aa89c50415 0x27b416949c58cfe 0x1094262869f02b2))) (q (q (w 0x27140498213002a 0x16dc0dc8a9b13a2 0x17403887b30bae 0x249c4b388cd0b6a) (w 0x2a645a585ad0b9e 0x19340e28ae90c96 0x1094262469f9522 0x76c00a89c5823a)) (q (w 0x233434f808f011a 0x16b42eb8a9b13a2 0x16d402e87b3038a 0x19343258a991696) (w 0x1a7e2888ae91522 0xc4c25d84ef05f5 0x1a7c1df82df08ce 0x2d2c2d685d50f66))))) (q (q (q (q (w 0x2a4454c864d0c96 0x1a7e4e88ae9038a 0x11aa4f6c5111415 0xbec18983b7068a) (w 0x5dc32289e295d3 0x47427781e11697 0x19125a8c4c50976 0x5dc4f18b53889a)) (q (w 0x47405d81e108d6 0x19da5aac4250c96 0x19142358aa90bc2 0x84c15a80bd04ba) (w 0xbec5a581e103be 0xed45aa84bf09de 0x1a7c0e28b5106d2 0x192c3d98a9b1532))) (q (q (w 0x2a444e884250026 0x27444f6811d056e 0x13dc08a84be96a3 0xa4c5368286822b) (w 0x123c06d846a94db 0x3e45364b578026 0x24a4458884704ae 0x2d5c5a38b598a22)) (q (w 0x2a641b483b516a2 0x454038864b0f66 0x27b40098a91084a 0x4560e289d11536) (w 0x2ec27784f315d1 0x109408a84c50976 0x2a440e289ed0026 0x4563d98a9913a2)))) (q (q (q (w 0xedc27784f312b5 0x77c15b44f38976 0x2d6415a826702ee 0x1a7c0e284b709ee) (w 0x2a443258a9b13a2 0x2d4613d867895d3 0x77a560c2b31582 0x2d6633d8ac103ee)) (q (w 0x2ba43258a9b0d3e 0x13cc1b4848f168e 0x71454c8009063e 0x45400287b30126) (w 0x2744548846300e2 0x22c412b8a6c96b7 0x3cc32585111252 0x2d1c57484bf16b6))) (q (q (w 0xc7c2798369091e 0x24c0e28a990012 0x1c408a80050f66 0x13ce4e88a9108c6) (w 0x2b0c3dacb270f69 0x225c12b81c30c2a 0x144449289291162 0x16dc59b4ae9952e)) (q (w 0x77a5a3c60f166f 0x12d415b4b5b9696 0x105c5748b5b1582 0xac279846b0802) (w 0x71408a831f0126 0x2a6c54c89d10d3e 0x1934549864b0f66 0x2ba208ac0711522)))))))) (q (q (q (q (q (q (q (w 0x17c2628401056e 0x45402d805d0122 0x1ecc4e8869f00e2 0x2a443268a930c96) (w 0x12cc5ad8ac0822b 0x119c20b83bf06e2 0xf8c2f044f38c96 0x2b0632282fb0cea)) (q (w 0x2cf2574c511112d 0x47425f4b5d898e 0xbec4f684ef16bf 0xef41b48313063e) (w 0x274454881c50776 0x2d8608a87b31532 0x2d5c23580dd13d9 0x2a441b483af091e))) (q (q (w 0x123e3d98a9913a2 0xefc08e831f13d9 0x1ecc4e88a91098a 0x13bc5ad4b63822a) (w 0x2d625b2c4bf056e 0x192c5b18b65096e 0x2a6c3d9811509e6 0x1a7c54889d11532)) (q (w 0xdc42624b59838a 0x7142798b59023e 0x2a644e88a910d3e 0x13ce08a87b31536) (w 0x119c1898a4b150d 0x2d660078371077e 0x12ec16f83131495 0xf940ac4b63877e)))) (q (q (q (w 0xbec18983bd091e 0xb845ac84ef09ee 0x2a6408a8b6306d2 0x1ecc4e881c51522) (w 0x1e563d68794891f 0x288c2d18b658e26 0x144449488b10386 0xd4424784bf01e6)) (q (w 0x2a644e881c516c6 0x19345498a970f66 0x2c2454881150c96 0x123e2798ae90d3e) (w 0x6540b881731581 0xda425982fb0692 0x105c1df83bd13da 0xb8c2348467084a))) (q (q (w 0x192c326869f091e 0x2a643d9811516b2 0x6560e28a9113a2 0xbec1f185e10cf5) (w 0x8740fc86748693 0xd240bb8b4b0c8a 0x105c2598349877a 0xda4170864b08ce)) (q (w 0xbec1898348891f 0x7e410e43498c96 0x712279c67b03ee 0x11342354a938cf6) (w 0x2d544f680310cf2 0x17842fd821d043e 0x2d6454d83af1526 0xda41a4848f097e))))) (q (q (q (q (w 0x2a643d982e113a2 0x654279869f1522 0x8721a4c1c5022a 0x7840cb89ed834e) (w 0xef45b0831f1636 0x193454d84f30692 0x65424782e116b2 0x274454c87b3022a)) (q (w 0xd260e2869f1522 0x8840d38031032d 0x9ec32244f3843a 0x17840f082b50cee) (w 0xf8c23584f31696 0xbec18983bd1372 0x123c1a484ef096e 0x2a6c34f82e106d2))) (q (q (w 0x4545ac864b0c9a 0x2a444e88a990f66 0x2d8a0cac195038a 0x4540ca83bf08ce) (w 0x2a444e88a990f66 0x95c1554115838a 0x7160e185a0832b 0x1c0c1a4c7d90f21)) (q (w 0x13ce3158676891f 0x1a7e277841d0975 0x1ece1568b650b3d 0xef24dcc4470855) (w 0x17ec2f049d187c6 0x2a4e2db867a9523 0x168c3db87c90f25 0x1a9c15447b78c1e)))) (q (q (q (w 0x2a662c585fe952f 0x1e4254dc17f0af1 0x88c3024791964e 0x2c26227867a9583) (w 0x2c9e17082e30989 0x1c8c3a3c7d10e8d 0x1c8c3e887369697 0x23ea39bc2e906c6)) (q (w 0x139c5064b558c5a 0x2d661f38534941b 0xdbc2624b6189d6 0x2d962bd866096c7) (w 0x19825b3c2230be5 0x19fc3c74b6988f6 0x2dae2dc86708f1f 0x13125b6ca310f49))) (q (q (w 0x16e42f94b6f8846 0x2dce3e4878296e3 0xbea5bac05b0775 0x13a425d4b7789d2) (w 0x2886510865a96f3 0xbea5bdc03308d5 0xc4c1db4b7d8896 0x19744c9873c96ff)) (q (w 0x264e1c784be8e7b 0x8242b1859b0be1 0x180c0d885929703 0x124417d4b838bfe) (w 0x25941044b85891a 0x180a5c4c289170f 0x2e142354b8b87ce 0x2e3e1c784b3171b)))))) (q (q (q (q (q (w 0x2dda5c8c44505f5 0x291c3e74b7789ce 0x2e4e23d865c948f 0x2e025a3cb470b39) (w 0x1a8c3d286f30f0a 0x1c1438386a90d42 0xa4c2be82890e02 0x1a8611681870cfe)) (q (w 0x16820ebc1d70441 0xf8409346a38f2a 0x1aa61f383b6824f 0x1c160c38a470f1d) (w 0x5237cca3d0df1 0x1c8a40cc8211032 0x28f61748001160a 0x291e1278255160d))) (q (q (w 0xbea0b6c16d0029 0x113433a4b0587e6 0x224428c88929703 0x23f40818842972b) (w 0x2e1e5c3828a972f 0x2e6644985131129 0x1eba2a1c5530a85 0xdbc1db47af8eee)) (q (w 0xc1444881271737 0x226c4478541113a 0x13ac33c4b9d85fa 0x2e8633c88a4973f) (w 0x261e09e89870a4d 0x264c2624ba3898e 0x2e9628d813c9327 0x1b2a2bac575162d)))) (q (q (q (w 0x18b44d24ba78fb2 0x2eae4cc85269753 0x1a042558a6b0fc9 0x142c34384cd175b) (w 0x192c3268544975f 0x12ec03183788a8b 0x28e40a04bb1897e 0x187c3224bb3850e)) (q (w 0xe642f14bb584f6 0x2ede2d582ba8bc7 0x16725dcc2450c01 0x29342954bbb8b72) (w 0x43409e4a4d88ba 0x2e9e5d3875e977b 0x2efe08684af177a 0x100e20584031479))) (q (q (w 0x126624c849705f5 0x2c125e0c57b0c09 0x3ec2574b0587da 0x7e42f14bc386ba) (w 0xaca5e2c6050bfe 0x3e409e4bc784f6 0x2f2e26684ae9793 0x2dd24f6c9ed0441)) (q (w 0x1d742934b7580c6 0x1b4409f475d895a 0x1c7c39d46d18d02 0xd9600083650d36) (w 0x1dd25e6c5d50b59 0xf5c2f747758f5e 0x29a41d2457f8afe 0x28943ab47af8a56))))) (q (q (q (q (w 0x34c41c4a25850e 0x29a64c5813c81a7 0x28e609e8a39050d 0x2f3e45085cf1149) (w 0x149a5e8c6890d06 0x5024bdc75312f6 0x17ba5e9c45b145a 0x28bc09e4bd5879a)) (q (w 0x2f5e1e3852a945f 0x2f6629583cd1141 0x1f8c452876d0b9e 0x1a045d587e1099a) (w 0x2f762638baa97b7 0x20e25efc10d14d1 0x2f8633584d7026a 0x1fae34087eb0ead))) (q (q (w 0x1dbc2934be388ba 0x133433587d70fb2 0x2f963f286808edf 0x76a5f3c4e11755) (w 0x222a5f4c9d503ee 0x13345d04beb97be 0x18e43b788a49743 0x13345d5476f8c56)) (q (w 0x2e862638ba097db 0x1dd629387750bdd 0x1f643f24bef879a 0x2fc634087d78fae) (w 0x1cb41744bf38cd6 0x13341e68bce8e5b 0x1f8c3b685270a56 0x2fd629b85b4979f)))) (q (q (q (w 0x1e163408a410f09 0x2906450857d0ac2 0x19825fac1f717e9 0x22842be8561133a) (w 0x2654380499d913a 0x1fa63f486808e03 0x290444e49958f5a 0x1e063c085609483)) (q (w 0x19aa3eec7770fb9 0x2294266852313de 0x2fa24f7c62b0c72 0x2fa631185b500ba) (w 0x25402d82bb17d5 0x116c252852297d7 0x1b3c3aa87730286 0x15f42f787ab0f5a))) (q (q (w 0x16dc5f583eb1142 0x169c1e08071113a 0x2ac44f78be90c52 0xefc44985b710b2) (w 0x223c19383b70782 0x2fa6038814093df 0x185c2f281f70b69 0x2fa25f5c2f50c72)) (q (w 0x17bc3d587ad0d9e 0x225c35488a10afa 0xefc1db83c113de 0x223c3258b99064e) (w 0x27be44a889d0b6e 0x1e025edc51517b5 0x1d5a5fbc57d079a 0x1f5c3384bf98eee))))))) (q (q (q (q (q (q (w 0x2ac45ed47d78d02 0x135c069845297b7 0x14545f140d3898e 0x22443258893060a) (w 0x2fee44e889513de 0x1a0415786a70fd9 0x2ffe0aa881a97fb 0x225c5fd8c0188f6)) (q (w 0x2244325889317b6 0x2e8a4f7c89513de 0x225c574864b1562 0x131425d80f309ce) (w 0x16dc3b749ef93de 0x260c4bb85ee8edf 0x2274450857d12ef 0x1d0c3ee8be095d3))) (q (q (w 0xc141d28b3300b2 0x2ba41f3889106ee 0x1dbc44b85350782 0x227417a85b7111e) (w 0x225444985a506a2 0x1134315864b1732 0x18e4452844f08a2 0x11ec5ff889688a3)) (q (w 0x224c22887439562 0x5443fb44518c96 0x1e942f787dd87b2 0x173c450857d131e) (w 0x16dc24f8bed114a 0x2ba644b864b113a 0x192c5cc8bed1129 0x2f742294ba3912e)))) (q (q (q (w 0x223c42c80150172 0xc141e687ae97b7 0xd445ed83731122 0x2284314864b1126) (w 0x2ba45d188a50b9e 0x2e6444a889d112e 0x27bc2d284510c96 0x1c2e390870a8f5f)) (q (w 0x2ba634082870fda 0x22445d1c30517c5 0xa4c5744bdb86e6 0x19c4162883897c3) (w 0x125c22984c709f6 0x2e44458be11036 0x1f545ed801513aa 0x216434087e10fc6))) (q (q (w 0x9343258893111e 0x17ba05cc89d0c52 0x125c3d285350782 0x2f843f0881b0fc6) (w 0x173c450857d0d02 0x1ebc05c88a51426 0x223c44e85b71136 0x18a4126864b1732)) (q (w 0x1d0c4f785a508a2 0x2f8a05cc64b1126 0xc145ca88930e86 0x224c05c836f1122) (w 0x2e644e89ef0c96 0x1ebe1dd802f076d 0x27be1e089990a45 0x2341df82fd0f01))))) (q (q (q (q (w 0x15f43d783c107fe 0x22441828bf68f03 0x1e0644b88a10f02 0x2e6444a8ab10edd) (w 0x11ec1498a348edf 0x224418281551036 0x2fac3b7889716b2 0x227444d84511732)) (q (w 0x1134315864b1126 0x2ac45f14451889e 0x28d644983050edf 0x11ec5244bdb913a) (w 0x5541e0881b074a 0xc145ed88970a6a 0xd441b78891172a 0x113422784510976))) (q (q (w 0x11463258893113a 0x2341de82fd17c5 0x22841e083d90fee 0x29242be87749493) (w 0x292644e85b71142 0x225c5588ba11755 0x192c5cc889508a2 0x2f6e4ca87aa9743)) (q (w 0x1ebc1e08beb8bde 0x2f8c2be83051122 0x224c44e85b71142 0x2fde3258b990172) (w 0x224a5fdc3e70f5d 0x2fec448864b1746 0x2e6405c889d17ee 0x224c6008ba10c96)))) (q (q (q (w 0x206a5fbcba10c96 0xa341694c03828e 0x301e5098678980b 0x30261268be117fd) (w 0x1694314864b1732 0x2e862288ba117ee 0x226c3c08bf50bc9 0x76a3c0c89d0b6e)) (q (w 0x2fd631185b50562 0x2fde16282b31115 0x1f5a605c7d917c9 0x2fd431485a717ee) (w 0x20e408a87810ba6 0x131c27884e7114a 0x216426284bb0d3e 0x224c00182f50b6e))) (q (q (w 0x2e8405c84510c96 0x25644de85ee8d3f 0x30045174781879a 0x225c27384bf01e6) (w 0x16dc450857d0f02 0x224c4488305172a 0x1dbc44947818c96 0x26f61468b2e8edf)) (q (w 0x1d5c3bb8709050e 0x216412f817d08ba 0x206a5fac24d1136 0x9e45f08453092e) (w 0x139c6008bf504c6 0x1e042e9876f112e 0x22445ca824d060a 0xd442d2836f0c52)))))) (q (q (q (q (q (w 0x224c2288ba10d3e 0x227405c80050c96 0x1c2c14540b990b2 0x2f4432480b884c7) (w 0x11461e685288173 0xc9e1db87af064d 0x2fba34fc0f31355 0x1dbe34284cd1562)) (q (w 0x225c3c0cc0117c5 0x22442be83050ede 0x224c5cc8327112a 0x16dc44e864b0976) (w 0x1a141cb83990722 0x175445285d11142 0x226c44780b905f6 0x2db422c40b98c92))) (q (q (w 0x1a341e683050bde 0x11645e7874e8edf 0x29225b6c891060a 0x15f43b788910d1a) (w 0x16dc44e850b1142 0xe641cb85349493 0x1dec3e887229743 0xf24319853f05d2)) (q (w 0x1e1c2f789830ac2 0x1f8c3bb87a50f86 0x15f422c874f0eae 0x1dac3de4723860a) (w 0x1d5e17486370e56 0x196433083d304ea 0x1e943e1857f0bde 0x15823c3c57d0d1a)))) (q (q (q (w 0x25d42f74bcf8afa 0x1c8c22c83c50ea6 0x116a391c57d060a 0x1c9c17449759456) (w 0x1c3e605870e8e4f 0x1d0c3914bef855a 0xc9c4528891172a 0x22341c885d5072e)) (q (w 0x165c447889910ae 0x2f44449889d0b6e 0x292400a47239142 0x16d44528373099a) (w 0x223c42c81f70bae 0x198c4c787868e87 0x1dbc44887430bca 0x226c44c888d1562))) (q (q (w 0x15f45e888930b6e 0x2ffa3a1c89d1142 0x3004330476f8526 0x1eac3d687cb0ede) (w 0x225c29a83c10bde 0x111444a8b990e86 0x10bc210841d0886 0x22842be872305f6)) (q (w 0x16dc304888f1136 0x227405c86210802 0x2f4432588930c92 0xf041a883268843) (w 0x1db43b085230956 0x1d3c3a987e30f92 0x1334449888f08b6 0x224c44e8ab116da))))) (q (q (q (q (w 0xc143c0472397a2 0x1c8c44b8b591122 0x110c22288951732 0x174445282fb083a) (w 0x224c5e884210b9e 0x1004324864b113a 0x2e6447889b0172 0x16c2210c50b17d9)) (q (w 0xaba391c1b906a2 0xdac1934743821a 0x2de23a7c2fb024e 0x1434527476186da) (w 0xba23c0c3cd060a 0x145c340472b8e56 0x172e0f785ca8f0f 0x293a3d5c97d0cb1))) (q (q (w 0xba2524c3050d16 0x1ddc3b24a4f9696 0x2d2e08f84c48ecb 0x22823a0c9950e81) (w 0x30044cac89d135a 0x2f2c085840296db 0xf4c1938351175e 0x1db43af85230782)) (q (w 0x1f843f287e30fb2 0x290434083030616 0x226442b888d1142 0x1334449889d111e) (w 0x2de61f38b828607 0x225a387c70f0555 0x1941bb4baf9756 0x149a5fac5af0b5a)))) (q (q (q (w 0x225a5fbc4cd0ee2 0x2e6428689b309ce 0x13e433a4bff9126 0x225c606c6391817) (w 0x303e341868b114a 0x131c26686751149 0x19d2524ca491823 0x303c5f688a517ba)) (q (w 0x1804120817c97bb 0x14dc5204bed9772 0xbd444784a117ea 0x304e44e8891060a) (w 0x30040798305145d 0x304c44a84e7097e 0x192c44988910172 0x1e44fc4c13913a))) (q (q (w 0x224c44883050f0e 0x1d041d249f98c96 0x225427384bb06a2 0xfe41e087f713f2) (w 0x22441828c131706 0x192c449889d1136 0x42c00047418172 0xd443b584af0d32)) (q (w 0x206c2d6877d01a6 0x14dc29f840b0312 0x117c2b2846d08f6 0x215c4468be31482) (w 0x22842be85971132 0x1f943ec875f113a 0x1f9c3e487830ea6 0x52441c47538f0e))))))))) (q (q (q (q (q (q (q (q (w 0x206c06984ad01f6 0x224c236847b08ae 0x34c3b7866081a7 0x1f643e1875f0ea6) (w 0x1e1c3f087e50fc6 0x2274450857d1126 0x302c452864b0c12 0x139c4d940d38172)) (q (w 0x22545bc80d28ea7 0x2e444d87410ea6 0x225c5588bdc81a7 0x1d0605c864b01a6) (w 0x29023afc1b505a5 0x192c51a4783860a 0x27bc1934787913a 0x22444d9836f098e))) (q (q (w 0x225c558888f0f0e 0x1d0444a864b01a6 0x1d065d1889c81a7 0x1d023c3ca130ce9) (w 0x1f8644887419802 0x1f823f1cb051705 0x34c32588930e9e 0x22923f0c89b111e)) (q (w 0xe5429b86750606 0x22441b583270b5a 0x224c4478c110f02 0x2242181c89d1142) (w 0x14dc1ca83270f06 0x22541b685ad0976 0x224c44e888f0606 0x12ec52488948607)))) (q (q (q (w 0xf741c683951122 0x2ac41818b830782 0x34c17d87e1112e 0x227405c888f1136) (w 0x1d3a069c64b1126 0x226c08a8b9517fe 0xc141d24303911e 0x18ac5b688928f03)) (q (w 0x1e0e325830301a6 0x1dbc600873d0749 0xf041f38891060a 0x227444d87831706) (w 0x16b41a8862b1126 0x192c18180d30c2e 0xc144ac473d8172 0x18e45fb88a48f07))) (q (q (w 0xdac1b782fb112a 0x1f2439f87831122 0x223c44d89830f8e 0x12fa39fc3510c56) (w 0x1a7e44783770d3e 0x1f1c32c857b17d9 0xdbc44a8bf70f92 0x18e422788a50d3e)) (q (w 0xf041c682fb0c7a 0x2ac439f88a11706 0x16b4032873d112e 0x34c31586170b5e) (w 0x2e4447889b10b2 0x192c1818893113a 0x22843f1889681a7 0x34c344868b181e))))) (q (q (q (q (w 0x192405c888f1136 0xc0e03c813e81a7 0x2c5a31ec0790fed 0xb7c2ba469f85ca) (w 0x150e0b485428aeb 0x19020c9c1630325 0xb8c21446418ab2 0x19162ac86448853)) (q (w 0x151a323c5590c8d 0xb7c191454782d2 0x99e0b382668647 0x76a216c2e30859) (w 0x5940ee41db82ca 0x7860b281e083bb 0xdda0efc16503bd 0xb8c215437785c2))) (q (q (w 0x65e0b181968857 0xc922b7c5550add 0x1564321432585be 0x9960b382648c87) (w 0xdea0f1c16503c5 0x155c2f0437b85c2 0xde617083788bc3 0x16522c8c5550b21)) (q (w 0x155c2f245958aaa 0x164e2aa85928bcb 0x26e239ec16713c1 0x15645a9473f85c6) (w 0x1f1e2ac8bb48f07 0x7222a2c1690a89 0x1a244c141c982ba 0x16262a685888fc3)))) (q (q (q (w 0xc4231bc5510c6d 0xb641b3431185ae 0xd8e16c836286cf 0x173212dc15f04b5) (w 0x153c2e445cd8a9e 0x105616d84148b93 0x104a208c2db0821 0x5740e3441385b6)) (q (w 0x62e0ad818a838f 0xc32187c2d7061d 0x58429e430d85ae 0x14ee0b0853a8a7b) (w 0x50229fc1610a7d 0x1a2c57f47e38a22 0x1f9e2ab8a908fcb 0x2f2a42cc5171779))) (q (q (w 0x1a344e649598a16 0x267e344899e9307 0xd924dcc16515b1 0x5a4557436585b2) (w 0x14b6345852c939b 0x29320dec15d0379 0xb845c7450d8a1a 0x100e16d840293c3)) (q (w 0x1dd24d5c5111355 0x142c3ae47758d1a 0x277616f89dc8ebb 0x2a024f7c16516b5) (w 0x286454649f994ee 0x1a6634c80009493 0x234dc69b0001 0x1a5400046938d26)))))) (q (q (q (q (q (w 0x634b80008d2b 0x152012c6ab0049 0x1b540b540558d62 0x1aae36b816a8d2f) (w 0x5aa358c6d902d5 0x1b740b546d58db6 0x1b5e39282e882d7 0x1a02174c72905d1)) (q (w 0x1f6436346818fda 0x1563ec80548d8f 0x9235fc7c90d7d 0x1eb435b40258f92) (w 0x1b063bb86c08d6f 0x1dea361c7210d85 0x1f4439746d98fa2 0x1b763e886e68db7))) (q (q (w 0x1aaa349c7d30d25 0x1f4c36b46ab8fa6 0x1a563e086948daf 0x1c9a358c7c10d61) (w 0x1e8c37146e78f82 0x1ba63d186e88dc7 0x1b52000c7a30001 0x1e8c17446d58f46)) (q (w 0x1c863b5873285d3 0x1a62392c76b0e95 0x1dac39546998ed6 0x1abe38f86ae8e4f) (w 0x1c72376c71f0dd9 0x1c7c34d471d8e3e 0x58e0b180148d37 0x520b7c16f0029)))) (q (q (q (w 0x59400a416982d2 0x59e0b3801482cb 0x5238fc8790029 0x220400a4729910a) (w 0x1cbe43e80148e57 0x5f200ac7f50029 0x340be4007800e 0x46008817c801b)) (q (w 0x14f20bec86102f9 0xb7429d453d85ba 0x14fe16e853e8a77 0x14ea29ec54b0a79) (w 0x152c29f453b8a96 0x1cce17285428a7f 0x15ba2a3c5530a8d 0x111c3e3456f8356))) (q (q (w 0x151617285448e97 0x5f20b4c2e502d1 0xe5c3f3417d91a6 0x1c7e46b871e8ed7) (w 0x1caa394c8e30e51 0x236c397472b91be 0x563fe80148e5f 0x27323bbc517177d)) (q (w 0x1a1c210477b80c2 0x1e8e28d8be28843 0x2aac25586650bdd 0x2f943f48b6d14d6) (w 0xd445ac88a10afa 0x16b45fa83c10d06 0x1e1c45286210a6a 0x111c44a8b991126))))) (q (q (q (q (w 0x107422284190886 0x2e444d888f05f6 0x106644e80d30802 0x1eb623c84710e4d) (w 0x1d023e0c2fd076d 0x22945ca88910d06 0x192c3c388930e9e 0x223c20c82f50c32)) (q (w 0x192406980b91136 0x1d061ae87808833 0x1e1c452474f9122 0x15f42f785b70b72) (w 0x106444f889b111e 0xf041f3874e8f03 0x5c42c986048f0f 0x2e0c3e3caf303f2))) (q (q (w 0x27dc3c38b6c8f93 0x22544498b990fd2 0x14d44528683113a 0x3400381668fa3) (w 0x1e063c088a08fa7 0x1d3a3ecc3c107da 0x2eb23a7c3c107b6 0xccc4d147e786ba)) (q (w 0x16042c189a28fdb 0x218603081de8feb 0x17ca43cc0c10569 0x1e44fc487d97b6) (w 0x1bfe34c86fe9103 0x221632e8a3308b5 0x22823f5c7eb08b5 0x27361f688d38d12)))) (q (q (q (w 0x1e02519c369064d 0x106444f83c10f0e 0x192c5cc88951126 0x113c60486288f03) (w 0x226c17d8543088a 0x10643258b99111e 0x113431c87d08f0f 0x192c20c889f0c56)) (q (w 0x206c1268be08fa3 0x14d422184970c52 0x1e944fb87d10f02 0x150c3c3898f0fd2) (w 0x223c44d82fb113a 0x125e20c864b1732 0x284c3c0c6390cf1 0xbec24b8683114a))) (q (q (w 0x198224bc88f1136 0x2e9423d86cd12e6 0x15f43b781551036 0x224c44e83e71142) (w 0x1a945d247878c96 0x9343e8c2870e12 0x1dbc2268629149b 0x224c2a187870a6a)) (q (w 0x3cc20c8bb10c96 0xbec273841d097e 0x1e1e24b888f1136 0x1e1c34187811149) (w 0x226c17d849709ce 0x1242014497911e 0x12bc25581890792 0x1d942b285ef075a))))))) (q (q (q (q (q (q (w 0x26245b987a513ee 0xc14508898f0fd2 0x22442dc857d06ba 0x2e0c19388a51142) (w 0xe641c78a13072a 0x226444d888f098e 0xdf4449889d10ae 0x22543258b99092e)) (q (w 0x2e923c3c419113e 0x2a3641c8a8181f6 0x1d3c29a849d0292 0x1a043f486d313ee) (w 0xbd4449889d0f0e 0x22543258b99092e 0x2e0a20cc419113e 0x2294450874f8bb6))) (q (q (w 0x226c4e686830d12 0x2f6c3ec4787892e 0xf6c25d8b950c32 0x1f66274864b071a) (w 0xc140a988810fed 0x14d4448846d093a 0x106427487d91466 0x224c24b82f50f0e)) (q (w 0x54e44e888f0c96 0xeb420cca75027d 0x1fdc41c807901f6 0xdea24bc157029e) (w 0xef41db878780be 0x18140fc8af28fb3 0x1e543f448818bfe 0x273644f88a11776)))) (q (q (q (w 0x2a4618382ff1479 0xf041fc863d0751 0x2abe55585f28c7b 0x1d3256cc05d03bd) (w 0x1c547474d8d36 0xea257fc00d0022 0xa4c4d244198832 0x1e41e88418962f)) (q (w 0x2a360a78a8c8833 0x227c45085b90fad 0x1b3423d89748faf 0x21f62dc887c92eb) (w 0x12fa5a9c3690775 0x12ea5adc0f30802 0x262c5d24b6d871a 0x54e324815296f3))) (q (q (w 0x29a25c7c4791479 0x145c5cac83901f6 0xbec273889509f6 0x116a5ccc88f1136) (w 0x2e8e23d84ad0ea2 0x16dc5f94bb58812 0x206c07d8ba2977b 0x16643354ba382aa)) (q (w 0x2efe52884ab0c1e 0x17c0018a7b0779 0x2d9e2db8b669797 0x19e25edca2d0275) (w 0x95c51c4bdd888e 0x2f8e0fb85e49473 0x30125f6c5ad0b6a 0x25d45464bf78446))))) (q (q (q (q (w 0x25d60aa881b0812 0x58a5ffc14f1729 0xa4c4424c09805a 0x302e23d8bd2910b) (w 0x7c42e487270f3d 0x304603c86d0981f 0x304e355878b0b11 0x2eea60ac64d1139)) (q (w 0x18b429c87e11576 0x272e03889ca9577 0x305e25f80f314d1 0x223c44d82fb082e) (w 0x3cc5bc4c199732 0x1c41df4c1b897e 0x306c20087ea983b 0x30644498c01183f))) (q (q (w 0x1ebc5474c019732 0x225260cc4b916ea 0x18f2600cbff1802 0x1e409f86cf13ee) (w 0x302a31ec3f90fee 0x30860aa881b00f2 0x18b458b4c238802 0x309628b8894962f)) (q (w 0x5dc13e824b05a5 0x2c1a613c0d502e6 0x167403981830b7a 0x1c2c55c81390512) (w 0x1f0c12c82510da6 0x18ac32d8adf0f9e 0x14e400b8c2708a6 0x22743b780df0afa)))) (q (q (q (w 0x29dc5c6864d0176 0x226c4478155029e 0xd4442b888d1132 0x228425d83af01e6) (w 0x14d41f487f716b2 0x12fc54189b3113e 0x3745474b8d984a 0x2e344514c2796ae)) (q (w 0x2e3420b8a76971b 0x123453b4b8d984a 0xbec0a98c01171a 0x2e365cc888f1136) (w 0x2e662e385c51345 0x12ea600c2230be9 0x30ae2008c2986a2 0x12b25f6c36f17d9))) (q (q (w 0x2992616c0fb09ae 0x226c57f4a6581e6 0x30be527841295ff 0x2bfa618c4c70cf5) (w 0x841884c338c76 0x30de0d28588986b 0x30ee4d28c398cb2 0x227c1ae85390b39)) (q (w 0xbea61ec5b70b9e 0x1e82282c5030a0a 0x112c5c04c3f8d3a 0xe943988c349703) (w 0x120c29086d70752 0x17d40cf865a986b 0x16e43354c418b0e 0x121c60188389887)))))) (q (q (q (q (q (w 0x14a429584cf1807 0x31161e6898913ea 0x19ac33781f10b91 0x1fdc0a28b948b93) (w 0x2e0a0a2c529079e 0x51440d4b958c9a 0x2eac4c489f5090e 0x227c1ae8c34828b)) (q (w 0x223444c85cf187a 0x133445284c90996 0x30c44524c3588ea 0x27ec1a48c35099a) (w 0x22840a2898917ca 0x52c3fb4c35988a 0x27d42958c3d879e 0x51426788391312))) (q (q (w 0x297261acc35028b 0x228a622c8a1079a 0xcf42ff4c478c96 0x311c5584c498682) (w 0xd1c3004c35986a 0x9243024c4b8c06 0x198413a8636989b 0x192444e4c4f8cb2)) (q (w 0x30d40a24c519146 0x15ec59e8658828b 0x1fdc26382490c0a 0x30d61e08a1112e6) (w 0x31443168c391751 0x229426c86d70f16 0xf1c1e183cf186a 0x179c558888d1132)))) (q (q (q (w 0x14ac5088973146a 0x28d64c489f51562 0x30ea61ac39106f1 0x1b5c3c58a1112e6) (w 0x196461b865c9873 0x13923c5c6d70f16 0x266a272c6e70ed2 0x28d44508769879a)) (q (w 0x2d42084a359562 0x14ea61bc6110c1e 0x30f441c4c3b8efa 0x1341b34c3d89c2) (w 0x157429c83ab074a 0x1ce43a38c3d186e 0x19642c086e714a6 0x2b1444688990c5a))) (q (q (w 0x26244fd8a1112e6 0x4f21b3c4d909ba 0x131c21184bf01e6 0xf341b38c388abb) (w 0x13744468899078e 0x228c295862d09b2 0x11540a288950aba 0x27d434086d3146a)) (q (w 0xe7c09f43679312 0xd4426080f30a56 0x193444e85390b3a 0x19ec2db85cf113e) (w 0x1a043698a35098e 0x26244fa8be50692 0x51444a8367114a 0x311c4c489f517b2))))) (q (q (q (q (w 0x13846014367946a 0x1ce660a8a348abb 0x17bc2fa838b0b95 0x173c33d45cb8afa) (w 0x165c2e588a117b3 0x2294263888d1132 0x1d1c59e8c369807 0x14e4446889914a6)) (q (w 0xe2c1c0859c9873 0x2b1422a8c38987b 0x14e461e889f1422 0x2aac39c8c03113e) (w 0x22945f287e90692 0x51451a84c70aba 0xd9c290847d0906 0xd9e51a864b1146))) (q (q (w 0x1e7c2e4455d9756 0xf0c29445c98e4e 0x223444c85970b92 0x18b42f3847d0906) (w 0x1e7e5278c368e73 0x1ce444f85390b7e 0x2b1452889f50cd6 0x22745088be51312)) (q (w 0x2264451862d0c9a 0x11f423a8483111a 0x51455883670c96 0x309c23547398aba) (w 0x223c33d8a4b1892 0x12cc33d4a359136 0x16b41b68375146a 0x28d62e7864d0d3e)))) (q (q (q (w 0x1a5c1aa85c30b39 0x170c02581c6984f 0xd541d4859d0b46 0x1d2437482e90786) (w 0x22643088c3704ae 0x309c529404b911a 0x964023868e8dd3 0x36c06e8ae9151e)) (q (w 0x19ea613c857111a 0x167415d85b7096a 0x222c023835f13de 0x93412c82570d1e) (w 0x11ac20084170c2a 0xc240c186e9184e 0x18c42b0856305fa 0x14e402586510caa))) (q (q (w 0xd244fd864d113a 0x2f944c48b73158a 0x228c51a889f1422 0x215c44688991136) (w 0x11f423a848308da 0x1574243881b1562 0x1ce44528145112a 0x11e2ae8ab10c96)) (q (w 0x3112025c62d1885 0x1302023c367008e 0x19120a2c11f06ea 0xd441d4436784f6) (w 0x195625b82b48abb 0x187e33c861f0569 0x313a374c4e10a4d 0x1e843df895705ce)))))))) (q (q (q (q (q (q (q (w 0x7bc0cf82750d3a 0x25cc2fa87e10cc2 0x1dd43b987711556 0x4f2173c57d0a46) (w 0xd2c4f247399406 0x25cc6274345868a 0x172c39387a90f7a 0x15f417384cb0992)) (q (w 0x37406d8a8e85cf 0x1304060842a81b7 0x1dd61a588808ee7 0x55440d847b162d) (w 0x30c43c47a1914a 0x27be36c853c92af 0x18a258bc1d10bc9 0x2c5c2d64c278b4e))) (q (q (w 0x74415b4b178b6a 0x310e2e285ee9873 0x3116177858b1101 0x311e25f84010c25) (w 0x55c3fb80791319 0x19ea023c047112e 0xde42604c518bb6 0x10ac00580c118a7)) (q (w 0x162c34f4c559762 0x2fd62e789e517ea 0xea2619cc330ced 0x13c417d4c5794ea) (w 0xe645f144f189ea 0x2d1a27ac5ad0b6a 0x12fc260840106a2 0x2f8e2e885ac968f)))) (q (q (q (w 0x16d42ec806103b5 0xe544ad45d98b5a 0x1dcc25d495b8896 0xdb61b68bcc8ee7) (w 0xacc15b80bf04cd 0x1a5c36e81c6979b 0x2844562860e8dbb 0xbc417a8b8c98b3)) (q (w 0x317634f85ac98b7 0x30c262fcb0513c9 0x318e2ce8c618b6e 0x12ea632c5b70ced) (w 0xbea633c3990722 0x177433b4c69872a 0x31b61a887c098d7 0x2fb427a82f50ee5))) (q (q (w 0x26cc221877298df 0x1cde029873698e3 0x31ce1db833f064d 0x1dca63ac071027d) (w 0x3cc09f4c7786d2 0x1c422c8401098a 0x31e61db83bb05fa 0x158263dc1f703b5)) (q (w 0x283c17e889d0a72 0x2245474c7d876e 0x175c33b4089811a 0x113c22389b298ff) (w 0x31be1b78c6e9903 0x19ea641c0f318e9 0x2eaa642c2fb0baa 0xe242944c879562))))) (q (q (q (q (w 0xeea2e4c66b0b92 0x32261b985b500ba 0x13025f1c36b17c5 0x3062645c36f1906) (w 0x26cc2608c198182 0x31d44e44c8d86de 0x130420080f308b2 0x149a4e4c36f1366)) (q (w 0xf4c36b497d92fa 0x79c2cf4c8f8e62 0x66c0b585bd0be2 0x18c433085630e4e) (w 0x15f41eb83d30c5e 0x223444c88a1132a 0x1f0c3d2853910ae 0xd245088b73131e))) (q (q (w 0x1cc2648c89d17ca 0x323c1864c938dae 0x15f42b180230a52 0x223444c88a11482) (w 0xbc42834c8f808e 0x1db43ee8528992b 0x2284243881b131e 0x1db43ea85c88fbb)) (q (w 0x263c2f3888d1132 0x172645285970c5a 0x325e18983af1729 0x325c23584011759) (w 0x22541a8837301b6 0x17242e78a350b5a 0x206c23e848308da 0x228c5d787dd090e)))) (q (q (q (w 0x224444d8545112e 0x115464740db808e 0x2dcc4c7876d0a72 0x2eac23e84831422) (w 0x158a2e4c64d113a 0x196a2c1c5830306 0x28d62b187dd8506 0x167c5d6c1b90565)) (q (w 0x14a41e085ff0b6e 0x95c4458a350af6 0x1f0c3b68611049a 0x2dcc2e48be50692) (w 0x14e44c78a11158a 0x1fda445c64d113a 0xefc1f580710142 0xdfc1c281e7076e))) (q (q (w 0xfc2ce859f06a2 0x1b5c35586af0b86 0x8c18687310e6a 0x19442b0856305fa) (w 0x17242c1888b0c62 0x2eac241847d090e 0x2f9435a8b730692 0x227c29c898f1422)) (q (w 0x1154326889d01b6 0x224442b888d1132 0xfe4518897008e 0x321a050c60d050d) (w 0xeea01fc897007e 0x8418740db86a2 0x17261c78b7c8b87 0xeea355c4f70cf1)))))) (q (q (q (q (q (w 0x1abe0448a8f06e6 0x2241f283bd062e 0x109c08e84c487cb 0xbec1b589708d6b) (w 0x226c44783e50112 0x158c011830c87cb 0x222e1c885fe8e6b 0x1b224b8c36b076d)) (q (w 0xf8c5bf46c987ba 0xd145c082fa946b 0x1e1c1de4b7d8b9e 0x1f623c3c31d141e) (w 0xe443e34b7f8626 0x222e44588808f8f 0x2ee23e3c7c71705 0x2e9c0a14baf8b1a))) (q (q (w 0xfc3258c869773 0xe3c5c8403f912e 0x186431086750b5a 0x226c44780d30172) (w 0xa4c0a8881a8173 0x2e46126861481a7 0x1cda643c7270f79 0xd24555859f0afe)) (q (w 0x14e45f287e9139a 0x16e4023888d1132 0x263239bc89f1142 0x2844515845d0b86) (w 0x14841eb8a530db6 0x22022e1c4dd09b2 0x27e41e0807116a6 0x2bb2286c4550a1a)))) (q (q (q (w 0x1174295807105fa 0x1b4c51889f50282 0x27363e787c30f9a 0x19642bd832f0a19) (w 0x223444c89cd0f16 0x14362f380471122 0x2fb23c5c7371829 0x46c326869f0bb2)) (q (w 0x131c3c5836f0982 0x138441c84dd09b2 0xfc45284cd112a 0x228c0238891112e) (w 0x1e2e19083be8bb3 0x46455b8a8f0112 0x13043b9869f0182 0x32344d9836f18de))) (q (q (w 0x22642e1852a8233 0x11c44b803f111a 0x1cdc558898f0eda 0x22842ec88930232) (w 0x136426380471122 0x20e4266889509ba 0x228c44b803f09c2 0x28c44e44119914a)) (q (w 0x14ac3bc876d0da6 0x131c64683c1112e 0x170e0238891007e 0xbec20b88931562) (w 0x32344d983dd07c6 0x2254263889b111e 0x224444b803f099a 0xcd452745d9808e))))) (q (q (q (q (w 0x14ac3168659186e 0x2f943b687c31622 0x193444e8539131e 0x137426c888d1132) (w 0x229444b803f099a 0x1e7a39bc893113e 0x2f94588862d0906 0x1cdc326889d0a72)) (q (w 0x136444688991126 0x225c01f84cd09ba 0x143239bc89f114a 0x137426c855b0c5a) (w 0x225c01f84cd112a 0x46445285d90e6e 0x100460b450d9146 0xd442ce86650c1e))) (q (q (w 0x2c4429583c118f2 0x1db43528bf90692 0x14e44c7898917ca 0x2254263850d113a) (w 0x224444b803f099a 0x176439b889f008e 0x2ac44518119114a 0x4642ec873708aa)) (q (w 0x46645288a3112e 0x462286c64308a5 0x307c44941198c96 0x229426688950232) (w 0x2ac401f84c7112e 0x224a08cc8970232 0x22456a45d98c9a 0x1c43f140898d5e)))) (q (q (q (w 0x18ac23284528d5f 0xbec20d80d1132a 0xeec1de836b0626 0x226c44780890d5e) (w 0xfc2678839098e 0x262435280471122 0x260c3fb852b0782 0x225c450898f0eda)) (q (w 0x34664888968113 0x14ac0688089113d 0x224c44b898f0eda 0x3462e78c308113) (w 0x106e3ec85db1861 0xd442538c750775 0x15ec2ff85b70b3a 0xf0420d82fd0ac2))) (q (q (w 0x1a941a48b730a56 0x26245f28a110eda 0x34444f8539131e 0x228c2ec889d0112) (w 0xfc08c8897112a 0x172a044c0471122 0x263c3d285210906 0x193444e80d11142)) (q (w 0x198c44688990b2e 0xfc44b88950992 0x4f42538c628837 0xd2444f8539112a) (w 0x22744c48be50d4a 0x224c044841b0c9a 0x22601f88a30232 0x19e220dc7c30cb1))))))) (q (q (q (q (q (w 0x176608c803f098e 0xef239bc7ab0a55 0xf043cfc2fd0d5e 0x1a945fc852b08b2) (w 0x22444c789890eda 0x2242048897008e 0x115455888951146 0x224a044c8970112)) (q (w 0x12fc079864d16f2 0x22401f84c70802 0x27260d381928f57 0x27364c58be90779) (w 0x1eac32687eb1125 0x1eae44b864d1562 0x15ec2f485ff1141 0xef42db82fd0ac2))) (q (q (w 0x14ac641859d0782 0x1db4352834916e6 0x263c4c48be51422 0x26cc1a8889f0a72) (w 0x131c44b84bb097e 0x2240238891007e 0x1fae45187ab113a 0x14ac5a383c11831)) (q (w 0x2f943b683491622 0x293e44f8539131e 0x1de41df86d31905 0x1304449852b08ce) (w 0x32341b785c30782 0x224401f84c7112e 0x293c3f58089008e 0xfc26388970fd6)))) (q (q (q (w 0x11c44880890232 0x170e45187ab113a 0x2d346018a371915 0x1cfc17d83e50652) (w 0x3042e786791902 0xdbc1b684c10b5a 0x131c44d888f1366 0x22402388910cc6)) (q (w 0x1eac34f889d0232 0x170c21c88970a42 0x1cd42b0436d807e 0x1b6c3a38c370ca2) (w 0x223444c848314a6 0x2c445b98c3d08ea 0x14e45f28a110692 0x128444b836d113e))) (q (q (w 0x1eac44e8089008e 0xfc2e184391146 0x2674369879e8113 0x14fc62780d30f9e) (w 0xf6436c87bd0fee 0xb9c52987270782 0x2e444e83290afa 0x165c06888a10c92)) (q (w 0x224442b888d1132 0x2243048663008e 0x225426484cb0232 0xbea05cc897007e) (w 0xbd41bd40d18e9e 0x192c19380d11796 0x1fdc069866085cf 0x1172069c9830afa))))) (q (q (q (q (w 0xb9c17787d905fa 0x14ac1e080d31142 0x28445fc89f512e6 0x192c44e88931312) (w 0x226c44780b90c92 0x22408c80471122 0x192c55840b9912e 0x2e604488970172)) (q (w 0x222069c2f50bc1 0x306425d41198c96 0x320a173c369142a 0x186460d436d9316) (w 0x464449803f098e 0xfe04485d90172 0x116a044c3170779 0x18b44ca40b98812))) (q (q (w 0xf962048bd28233 0x11aa2e1c14f007d 0x29e4002802b085a 0x46239ac3130bb3) (w 0x316c093831d1706 0x226c0238891007e 0x265208cc46d111e 0xe445ca474f8c9a)) (q (w 0x2ef408c479f876e 0x2e14316874f0f3e 0xfc62d81270922 0x223c44d80471122) (w 0x20e4452889509ae 0x2e8a08cc46d0b86 0x4643a7c8930812 0x229444a84d7007e)))) (q (w 0x227a08cc5c31072 0x2f9452885ad0096 0x229444a84d71142 0x182434f8ba11072) (w 0x170c284838f141e 0x316c09381190a6a 0x224401f888f1136 0x79f808e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,15532473782929018912775),(31,1008901982633312302),(35,783696710215524398),(37,114852675792885824166387804),(42,126033247002113479417102347),(68,936862535436583047),(80,1396180213633278008),(92,12618090912057635045463),(104,626470506145563411690359947458),(105,1080994218402029740),(109,114363101986891),(138,1835103),(140,623987674263671280540750430254),(146,119859250954395),(147,8412728724089973891266),(162,1058466873409495179),(169,1094498417932353582),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,873797843311214726),(190,107214464712872),(197,10847144907794660253702),(201,95668787273862),(202,1414193508939948058),(203,126455112851590),(222,2170465435547780508135207559380998),(226,13355929156954310008879),(227,10994520702001000833034),(228,10994736874783114616842),(235,1058442130840731787),(237,837765199746654346),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(301,11289920815357093109778),(305,29058547750),(306,133053390684339),(307,133052988022930),(371,626464158879091990524054585390),(372,14794739153262386675778),(385,1288081175776280593),(390,12027664488512367419398),(391,12027736546106405347334),(392,12027736550504451858438),(401,963883583378350214),(402,1035941177416278150),(403,69521130771167260737863874),(418,1139543212648243401),(420,3416427),(433,12175256455500821782538),(434,262466865186225991416331452422),(435,134706416484531),(438,85221748768862),(443,981897982156300426),(444,1053955576194228362),(445,1053962173263995018),(495,8412670175645416308881),(498,4243174525351855054862),(513,2028466291749516060052333485178886),(520,12470404365078758055954),(521,12470512451469814947858),(522,12470512453668838203410),(524,4169387542459007057937),(525,1855553423006302296),(528,68725987041368),(532,981902380739747986),(533,1089988771796639890),(534,1089990970819895442),(552,106390195001530327535157327),(583,2974007),(586,3481903),(587,557125609419972116932867964974),(588,8412728726838417309849),(625,2028478672963555933725056765018140),(626,2515266406971510306941989988876316),(632,8412710713539151020189),(633,16980476021),(634,9298240006267967611082),(642,9335079443521531822237),(646,623994927929458630678025765012),(662,522470889263595545),(669,194620672491619),(670,194621209362531),(671,194621209395299),(673,128658297348290),(674,15302680791),(675,133056612294850),(686,12323339323644752551950),(695,15637995687),(698,133056142303399),(703,111225898279994892151955529),(705,196819494387753),(708,13282160193960348811304),(712,131957033582760),(713,128108541313192),(714,131957033337000),(737,783712655415951406),(740,8412710712439840768194),(741,4103511361706824287961695936856609728141787202),(742,13429788193594314162220),(748,329429557023886424276479991291152797139087),(752,1080994218401956012),(753,9298226494919463903404),(754,1135039063399170220),(783,9335146996966924705946),(795,13724936101522781667380),(798,4888617850670524958478818116747290),(800,138554908754132),(801,138554908754100),(802,134706416484532),(803,1135041812513849524),(810,995415927796752562),(811,111225898279984445247660080),(832,28992077918),(839,14351864145614343323654),(840,8486466158039661658246),(841,14499438098204019736582),(842,14647012050793696149510),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,16242229475),(848,34156102471268039605297169),(849,1914089222441615402),(850,3514655),(851,3547451),(852,1085491219147604166),(853,139104597270685),(855,19194306657),(856,14647165183078376472610),(858,1094495119531794579),(859,3481873),(863,3449113),(864,3514649),(865,3547417),(867,3416349),(868,8892357580805304344770),(872,70375052623886),(873,3547423),(874,14794739135668052885538),(875,14499591248083033849922),(876,3187043),(877,3187015),(878,2028384577127457100133599765872650),(879,102816686686381),(881,3285287),(883,14647165200672710262850),(884,106390195055573523063570461),(886,3350827),(887,3383599),(890,20335034462),(892,11179303431549678649392),(893,3186995),(895,11326598117525976858630),(896,2892087),(898,279805582223628740390021357582),(901,3547447),(902,3383611),(903,4722789854223926706202),(907,129207784038539),(910,3350845),(911,1035908187906162790),(912,3318087),(913,129758143275051),(914,3318099),(915,14942313105852063088706),(916,1089951383434608754),(917,1080944184179867760),(918,15052993570294320398402),(919,1053922586415644778),(921,15705358563),(922,329429557023886424276479991292802064580751),(923,38689906340720928076005456),(924,4722803383716721328154),(926,102266997989522),(927,1103514963975757970),(928,826976288808761382545797021775),(929,1414180314733232170),(931,3187027),(933,16443400371),(934,12507189738243388162054),(935,4564072051750956315908059276099613),(936,2842967),(937,8670983144970466771151),(939,2515308503280075497729613917339700),(942,38689205310399632647012378),(943,15637807273),(944,1058469622188753101),(946,3514715),(948,4722875442960160981071),(949,1067481768574460076),(951,123706735534126),(953,8929215044004330766538),(954,76171219020326789786992841),(955,50583642390587),(957,8929287106547042967691),(960,139104530170069),(961,134706416525492),(962,24093130846),(963,70730683825120790760251596),(965,1040445326933213319),(967,13872460506818700574776),(968,2973999),(970,3481963),(975,5111761497233467982012355657318446),(976,623989788297228443071690760238),(977,70374650470470),(982,14942313108601580388418),(983,114363102478471),(985,32644945174212514352021530),(986,3039535),(987,35063092001900240965287978),(992,114363102478407),(995,623994626214575619725585899720),(996,623994626214575619725585907912),(1000,47832514314266),(1001,68915929865480813025755282),(1003,4868357713407782542436868486037550),(1004,8634058125577939419334),(1006,13872528067960540389415),(1008,1693417239149863000),(1009,19193929742),(1010,206715971444761),(1011,38689574254288856049926223),(1012,28455207006),(1014,16617155289764583561958767352223170594),(1018,2129908054257763068531062230843426),(1036,684627416971264024),(1068,19193880635),(1070,837749804301860922),(1072,1053937981860438171),(1074,927821796849270862),(1076,963869287847886934),(1078,981864992377716826),(1080,1139543212648317098),(1082,64080595611984007657504902),(1084,116011027546259),(1086,38690238422652149052342320),(1088,9298244509318241714380),(1090,38689906295679983530164249),(1092,1135006073687965820),(1093,9298244509318241714379),(1129,131953073332270),(1194,8264925050529462878257),(1195,14161502355),(1196,12765709902292852490266),(1197,1026942225639678146),(1198,113813011112078),(1199,1360113478899417105),(1200,3383655),(1201,3383583),(1202,2548015),(1203,1035951067181686880),(1204,1035951069798907993),(1205,1080987066072694873),(1206,783720353071489158),(1207,102816283811987),(1208,1058460275534569670),(1209,3449209),(1210,68008497338226182302916654),(1211,316947713075276781219874537552),(1212,1008908577555570715),(1213,12655042948649678766168),(1214,13909421545661928276056),(1215,38689906309194081014251576),(1216,1585337444088873040),(1217,12987016787982040104977),(1218,1035947773545725979),(1219,4722803383716721393690),(1220,28723642462),(1222,8590704654),(1223,27717009502),(1224,25301090398),(1225,120410617782426),(1227,1292603468309790800),(1228,23690477662),(1229,576514084926324816),(1231,4280153588489935061062),(1232,8855473062466563088465),(1233,2028448957264014187371642338213922),(1234,576524530286788664),(1235,3481959),(1236,1914086473058533414),(1237,576514084523606042),(1238,4722888962555740143704),(1239,1855553423006302264),(1240,3088695),(1241,1058466873409683663),(1242,129205167079599),(1243,15839617219),(1244,1053943479552794762),(1245,68916778559838786648817806),(1246,16174620729),(1247,1058448728514674830),(1248,1360143715536330794),(1249,12550619179),(1250,986406529451647123),(1251,2482463),(1252,97318457368710),(1253,114363101405199),(1254,936862535235141726),(1255,1288081176581857294),(1256,1085481323140268174),(1257,11142315338119512449038),(1258,8965991420966902775942),(1259,1013423728900579470),(1260,1711436585125765173),(1261,37783101309059610951745584),(1262,596757225119620152176533700742),(1263,166582320054286),(1264,564568668145934015354218528918),(1265,139104596893867),(1266,1139543212648366288),(1267,423364756406321166),(1268,123705258901528),(1269,1139543212648317130),(1270,96218677321870),(1271,213862662848611),(1272,963850593868234838),(1273,3121523),(1274,3514721),(1275,3481935),(1276,7895990138266060177422),(1277,3514703),(1278,2744623),(1279,3449143),(1280,28253290534),(1281,10589007612394208985168),(1282,3416379),(1283,2580767),(1284,1134987379708313724),(1285,1008886590141939808),(1286,68917073748282960456048834),(1287,1040449725382910154),(1288,28186771550),(1289,9335079445721964413122),(1290,1139531116141191322),(1291,138552827412575),(1292,14362984543),(1293,107214867234971),(1294,14765744323),(1295,3383607),(1296,576524530957615142),(1297,1414193508872699930),(1298,23018799154),(1299,19260702758),(1300,16980418780),(1301,3449175),(1302,2810143),(1303,423386749323493402),(1304,3383639),(1305,569518614656042153484305891522),(1306,1085485721589465289),(1308,517965638153994266),(1309,30788875927566),(1310,2028448957264014187361744988487686),(1311,117658147283078),(1312,594280738511653825414731186222),(1313,4722789847626051534862),(1314,3547439),(1315,2028404386283890317982686632820742),(1316,7896134253454807318542),(1317,9335079443522806939842),(1318,98412129615898),(1320,3416445),(1321,14315123807345938333762),(1322,1139513522478481561),(1323,2072805),(1324,842274846687830140),(1325,12550815883),(1326,576514084926357584),(1327,1058448728581857446),(1328,16174743727),(1329,2580791),(1330,12549775387),(1331,1139534415481421978),(1332,8590704666),(1333,3416411),(1334,27489535729678),(1335,968388282987126926),(1336,9298172437973059895374),(1337,9335137992517120303182),(1338,2744607),(1339,117659421892654),(1340,7674777888649368436870),(1341,1035945575462789254),(1342,15369683039),(1343,423386749323493390),(1344,157236270391325),(1345,113261375381550),(1346,14631485535),(1347,990912328639307915),(1348,14362894431),(1349,1612350795918393382),(1350,10552551015741641121838),(1352,16617114724944771795730637837180223498),(1353,16980344941),(1354,8634085096041432768608),(1355,1950091627960090666),(1356,1085497268072218825),(1357,1044962122311188519),(1358,1008926173768187931),(1359,126458870636646),(1360,932347939015483531),(1361,8892393619499202773160),(1362,1035930179346415643),(1363,16107962497),(1364,132505715417264),(1365,3481969),(1366,15680308985534809243696),(1367,15680308985535077679152),(1369,9298167939323382202461),(1370,1135039063399211180),(1372,3383659),(1373,37783175123059703584325706),(1374,1040445877024571527),(1375,12416557208),(1376,132506722107441),(1377,1360143715469180942),(1378,3449203),(1379,1630414672786972770),(1380,8892375592454631850127),(1381,14020102025498757660732),(1382,3023211),(1383,3383667),(1384,132506721845357),(1385,76171219020309195453202601),(1387,1035947767102824487),(1388,1053937981860438159),(1389,3039601),(1390,1507377),(1391,522480785270702130),(1392,12550750259),(1393,12549775403),(1394,309520072913306434920503533597),(1395,968387732895285383),(1396,70375052869682),(1397,1661887643308867626),(1398,113812742193233),(1399,79172488314896),(1400,15637995688),(1401,1135037413930401964),(1402,7651246166),(1403,117655395418198),(1404,102816753819802),(1405,3121529),(1406,132506990739631),(1407,810743601982406702),(1408,2066260542078180442126),(1409,13872528067409711112248),(1410,8892357587952331268290),(1411,2028404384168011861222355525255174),(1412,139104664518869),(1413,1612345298024710191),(1414,1666400589322141746),(1415,20804059161),(1416,3416435),(1417,1135024761694216278),(1418,15436791923),(1419,76171182131347189529133243),(1420,20334198798),(1421,8633913992245169733770),(1422,1860046026913169450),(1423,132506722107567),(1424,1666400589322010674),(1425,28253143065),(1426,576517932814106662),(1427,14698438810),(1428,2580783),(1429,11437990227680877609016),(1430,963865985420017703),(1431,16174743721),(1432,114852675792886373586575389),(1433,129207784136843),(1434,1058466322848465038),(1435,139102985822317),(1436,96216797241383),(1437,1058448728581857422),(1438,16980344949),(1439,111225898279992692725645329),(1440,111225898279992142969831441),(1441,1139543212648316971),(1442,117657945423929),(1444,1666395090623021115),(1445,986403780672577675),(1446,594278926635913260167079264398),(1447,76472970792326687528386754),(1448,139102986346675),(1450,1135020363647705166),(1451,68916704763853643288092819),(1452,1085491220020134095),(1453,120960976576539),(1454,16979501149),(1455,990912328639144083),(1456,9335137992516986142927),(1457,1058466323049865370),(1458,1693481561586597944),(1459,13577871088677286715472),(1460,13872528061362329813017),(1461,114852675792884724251983932),(1462,990912328639324365),(1463,1094495120404332698),(1464,111225898334040836727767088),(1465,3449191),(1466,114363102093451),(1467,8412728729038447247554),(1468,70375053123610),(1469,7969961829222340280455),(1470,76473450479740094625972418),(1471,70730204196260227071967433),(1472,139104060383445),(1473,8892393619499203035336),(1474,8412728726839155589314),(1475,225206372802052134),(1476,252227970566275110),(1477,1085497267669557424),(1478,8301953677456122576942),(1479,16617155297193130492035750076149219334),(1480,1666430276136091730),(1481,13872528067959399579673),(1482,8892393618398818992328),(1483,8043744272225300602907),(1484,20771479616325677961960456857401491490),(1485,1058466322915647686),(1486,40380067300316465775547497824484122670),(1487,139104597319899),(1488,130307229155533),(1490,19193847834),(1491,2842911),(1492,4722929496051294076984),(1493,576514084926357592),(1494,12550815787),(1495,132506990731433),(1496,70730278001252019864174786),(1497,51680805011470),(1498,34760085716187645504339993),(1499,8670992143371883397274),(1500,190771575865358),(1501,13356005721448725102666),(1503,4650209049288385189583074884517069763633700946),(1504,132505111232617),(1505,104576031423286146071388189),(1506,76171219020335037466517712),(1507,134702725243050),(1508,157236471488541),(1510,133053457793194),(1511,1612350795918622790),(1512,1067482315981070382),(1514,111225898279994892219064399),(1515,106390194929471083827028041),(1516,139104396075228),(1517,188572552609806),(1518,139102986608851),(1519,70375053156411),(1520,70375052820505),(1521,1085496717980852429),(1522,27918336094),(1523,4722929486155689426973),(1525,4722875449008146071632),(1526,76171182131347190535807180),(1527,4722789854223926640666),(1528,25569525854),(1529,4722929496601989464156),(1530,42041744306580179555998423604816060610),(1531,466993),(1532,3514711),(1533,1085491219147604103),(1534,4722789853673566847002),(1535,8301818529879513849902),(1536,13577600845760602898512),(1538,1441849),(1539,9335151504965538218178),(1540,873790146729861258),(1541,423386199231766542),(1542,1139544312227045589),(1543,2271899778577775247328590166507581),(1544,576512434651742225),(1545,2271889873848535090615370251567138),(1550,113813011087375),(1552,557125609419954104183961272337),(1553,557136794935296119243526225937),(1554,119858445148206),(1555,73753441181594520896553131),(1556,120960977616971),(1557,120960976576587),(1558,12765709900643585114141),(1559,2312442308819152052944432278290450),(1560,16980475997),(1561,76473524271190299257405486),(1562,1067481768373346442),(1563,916177787583101432530488442964),(1564,129205167038618),(1565,222108463186019),(1567,13466573562360965169186),(1568,113652604423937924214161449),(1569,111225898334040836526440525),(1570,9298244509318174605513),(1571,111833755868118619438080050),(1572,132506990485703),(1573,132506990485680),(1574,132506722107537),(1575,931043344366755119139971072084),(1576,139104395952333),(1577,70730278001249820706291850),(1578,4908922546521090517159659309727938),(1579,10588854480660022771726),(1580,4722888963654916227154),(1581,1013427025824710702),(1582,1090000867968205002),(1583,626470506330048875623198916802),(1584,16979435613),(1586,16980541549),(1587,130306826453197),(1588,8412710709691464351938),(1589,139104597450925),(1590,114363101438023),(1591,623994928667413969166757707983),(1592,599234011523580212577161568458),(1593,69521241478653850850771138),(1595,73148129640483477639520461),(1597,1067455377946534026),(1598,59487314044485396128738061367320051758),(1599,139104597401773),(1600,1103511116020621519),(1602,76473229087281614337671362),(1603,13761721485134651785282),(1604,1058470171206344843),(1606,71032509456154577713086510),(1609,12064621030353373036610),(1610,8265136760399987286172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577913,get4 s2577913 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577913 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c507860918b9 0x223c44d803f18b6 0x31f23d5c0471122 0x15ec3d5889f0f0a) (w 0xe3c5d0879f0bfe 0x46429a85c30a12 0x223c44d8c5b024e 0x1d3c01f80471122)) (q (w 0x20e401f889509ae 0x12f208cc8a50b86 0xedc1dd846106da 0x49c5c284e906d2) (w 0x11c448803f18b6 0xfa1b6c88f1136 0x4641b688930f42 0x12f62748c7686db))) (q (q (w 0x316c09383131399 0x223c44d80471122 0x1d3e01f84e9171a 0x14d43a787a11125) (w 0x226c62d812706da 0x4640238891111e 0xcfc4e64119807e 0x49c284853506db)) (q (w 0x226c023889118b6 0x54c17785c3111e 0x1e1601f81191146 0x224462d812706d9) (w 0x54c447889b008e 0x1e7e01f81191146 0x1e7c29a874f0f09 0x223c44d8c5b024e)))) (q (q (q (w 0x1d3e01f80471122 0x2fb429b8b9d1481 0x1e140a982ef0c92 0x224462d81191146) (w 0x1d3c449803f008e 0x2e9409580e88f43 0x55440d876f08f6 0x1f5c34086d30d86)) (q (w 0x170c41c88a50f42 0x316c0938535098e 0x1d3c449888f1136 0x11c448803f0f3e) (w 0x206c23d89f88257 0xbf4038889302aa 0x316c09383b70776 0x27322e1c88f1136))) (q (q (w 0x170c1b78bc50682 0x1e140a9874f0256 0x1e7c29a81191146 0x223c44d8c5b024e) (w 0x46601f80471122 0x1f62095ca131909 0x170e177833f068a 0x1d3e01f8bff1129)) (q (w 0x2e323b7c9910cc1 0x13ac29a82e706da 0x316c09381190e9e 0x11c448888f1136) (w 0x1a2c44b403f807e 0x46634188a4808f 0x1a2401f436d807e 0x7404f474f9142))))) (q (q (q (q (w 0x1cc434e831100d2 0x197c36b872d052e 0x9a431584d30796 0x2bfc33e84af0752) (w 0x25cc35b89f7092e 0x6c4120855b14d6 0x1b34367835d0446 0x227c3018b830d96)) (q (w 0x4ac1be85db0606 0x12345c2807901f6 0x224c40d88390fee 0x25d40aa814f02ae) (w 0xd2c0a98a131146 0x226444d888f0af6 0x27e2368857111a 0x228c188c63b0cf1))) (q (q (w 0x2bfc449852f12ea 0x176c2ee8245170a 0x223c04f85ff0c0a 0x18ec33b409f9136) (w 0x163c0f98c328797 0x317c2d88bf50c06 0x2f0c1a8889f17a2 0xc0c3658a6b095e)) (q (w 0x13f441c87f701f6 0x55c26384f91426 0x223c04f8535029e 0x11c44888951136) (w 0x27e3a7836d007e 0x19ea24bc9fb0f2d 0x18f41ae889f17a2 0x13e40a7883901f6)))) (q (q (q (w 0xdb43a7809f160a 0x224444a889b111e 0xa22023c03f008e 0xe642ff409f8e16) (w 0x1a2c01f44d385f6 0x224c6288b848c7b 0x223c0a988a312ea 0x22841b688951136)) (q (w 0x18f444b803f0d12 0x22841f385c31426 0xfc44d888f0d12 0xdb431e8897008e) (w 0xc4c39a83bc82a7 0x225445189751126 0x55c29a8a1309f2 0x223c1b6889b02a6))) (q (q (w 0x170e023863d112e 0x28ac2578c6d08b9 0x2a3436586cd14d6 0x170c325889308f6) (w 0x20e40aa881b01f6 0x225429a84c70a02 0x225c023836d02a6 0xf9c46941538c7a)) (q (w 0x225c023803f02a6 0x110c5d840478c7a 0x54e2ed85cf05f6 0x19ea1b6c0c30855) (w 0x13ac44d888f02a6 0x2ec4611889282a7 0x54c1778491068a 0x1a2445081570fee)))))) (q (q (q (q (q (w 0x1a0c45284eb111e 0xfc448863d112e 0x11345cf4153808e 0x13ac1f382e705f6) (w 0x12fa2e1c89b111e 0x18ec39f8bc70242 0x1457f8b9f1372 0x7e412282d106e2)) (q (w 0x2aa42ff86a914f2 0x2e142e1834b067e 0x3234173814f02ae 0x229445084eb07ce) (w 0x1a2c3418689112e 0xfc44d888f02a6 0x13ac08c4153808e 0xfc34588970a6a))) (q (q (w 0x157208cc153008e 0x100436784bb13ee 0x1e41e08c210282 0x11c34188a509d6) (w 0x22841fc87f71122 0x1a2c44b81190d12 0x2f645d842e7807e 0xfb41738893082e)) (q (w 0x229445084eb160a 0x1a2c3418689112e 0xfc44d888f0232 0x2d844504119808e) (w 0x1a0c3448897114a 0x11c0a981190d16 0x7e433b403f807e 0x18d43198b98808f)))) (q (q (q (w 0x1b61c9806c8233 0x16ca0a9c1030959 0x75415d42e78c3a 0x15062a085b48727) (w 0x8722aec2c50ce1 0x161c5cc45b38372 0x97c00345c38b0a 0x18f62438baa8c3b)) (q (w 0x19f608281090d35 0x1ade083810b0d31 0x14d427f84fb05f5 0x13fe27c867a89f7) (w 0x272236bc11b056d 0x86a10ac02d042a 0x22c10f47358ada 0x1d3e0ea82b68117))) (q (q (w 0xefa3c2c2310439 0x65c110479f8122 0xcc11047a193da 0x1ef61b78c708f57) (w 0x1f5e26080c10975 0x12fa3f5c1e10435 0x193a3fbc44b0886 0xdea41cc5430c52)) (q (w 0x97c1594857871a 0x126c178849e911f 0x127e6438c4e8937 0x87a448c2610569) (w 0x15dc0cb4895811e 0x226e0fc867a9133 0x86a44ec1ab032d 0x2fc159489f831e))))) (q (q (q (q (w 0x145c09f48a5856e 0x111c32248d381f6 0x2341de46198c32 0x292c25f4975863e) (w 0x1dd63ba87c69317 0x17ba4c8c2570c21 0x9ec133499595b6 0x168c56685f4933b)) (q (w 0x5c41188aa29393 0x1be637c820c939b 0x31a24fcc0bd02cd 0x28de26284c1088a) (w 0x215c1de4a41867a 0x293e4b9865a90af 0x882546c1d3056d 0xaa2547c16502c6))) (q (q (w 0x16b2558c20b1652 0x168255bc5b518f6 0x25941454ad58f22 0x210a4b2c1871586) (w 0xbf42b34adb89ee 0xefc52083ba95ff 0x2ca61b785b49483 0x184a5a3c5390c1d)) (q (w 0x16dc2d84b5384ae 0xb5c649830c96c3 0x2e765888612861b 0xa125d1ca450411) (w 0x152c5834bbd84ae 0x9041694bcb85ba 0x2f4e57d865a97a3 0x13025f4c3d9129d)))) (q (q (q (w 0x2d2e5a5842b088a 0x248a5ffc4450855 0xc5c4e84c03830e 0x22041a083bc93a3) (w 0x2f744c54c1587c6 0x2f7659382f109de 0xaa25e0c3c11781 0x284a60bc24f057e)) (q (w 0x19fc5b44c19862a 0x306e1a08a7a96d3 0x1a60338069160d 0x3fe07f80c9025d) (w 0x16d260fc5390c21 0x1ffa610c5af0722 0xfa611c08500ee 0xc141d54c339506))) (q (q (w 0x1bd637a820e987b 0x290a627c0851319 0x3e44204a43830e 0x3e44284c5b9156) (w 0x174c2d74c5d9172 0x31a634285ee98c7 0x2f5263ac3cd0751 0x2a5c3404bd58d1a)) (q (w 0x71c34c86ea952f 0x31de11c8810838f 0x24ec00680070e51 0x8cc117800698f3) (w 0x5940b1821a98f7 0x58e0be800d000e 0x87410d805b1811 0x58a63ec8a51813))))))) (q (q (q (q (q (q (w 0x31f415b41638022 0x10b2641c1cb18fb 0x1912216c4b5088a 0x321633d8677089e) (w 0x293e3ed857d149d 0x1804302839715e5 0x25f64be865c872f 0x86a643c0c30989)) (q (w 0x10a2645c1ad0352 0x2c243224429888a 0x32364f181f71613 0xaca647c5dd1399) (w 0x2c243214c9184ee 0xf3c1ec88f68c87 0x133426788549613 0x5e42e98aa29927))) (q (q (w 0x32662438814992f 0x181264dc487104d 0x173c3004c9d960a 0x32860d48196993f) (w 0x328e34e877f0a79 0xde2652c35d0749 0x2e121bcc4c51326 0x99c15a4ca78722)) (q (w 0x138448e4ca995f2 0x23e2655cc93108a 0x18b44084cad96aa 0x25ec05c4caf9026) (w 0x32c61cc85e092f7 0x32ce33c867703aa 0x20e265ac1d50b69 0x15e43274cb78c92)))) (q (q (q (w 0xbbc17885089973 0x2ace6558ab28a13 0x18a40ea86490a85 0x4c44880c1114a) (w 0x19dc65886788a87 0xe5a65dc27f1963 0x10a265ec21b03aa 0x18a43258429896a)) (q (w 0x32fe0c8821e896b 0xbea660c18d0115 0x87a1f7c3ef07ea 0x141a1fac02b0062) (w 0x14141ca8a131496 0xe1c3f64395889e 0x17bc0f6819f04e6 0x1a142f8866d0cd6))) (q (q (w 0x1fb617a83fa833f 0x322c10f805d03c1 0x330e0d681a902e2 0x3112662c57d0be1) (w 0x311617882eb160a 0xe5633b83950cf5 0x2be2663c2411895 0x9143024cc990c2)) (q (w 0x333658285349997 0x1d62667c5cf0ced 0xd742574cd1948a 0x33561fb82fa99a7) (w 0x2faa66bc11b097d 0x16525f5c6850b72 0x167a66cc1b50696 0x11ec4424cdb8386))))) (q (q (q (q (w 0x18de3df8636910b 0x1efe01d80391345 0x24aa66ec36f0775 0x1fa266fc6830d16) (w 0x16524d4c5391352 0x11ec40c4ce1868e 0x11d423d88289033 0x23fc243882499c7)) (q (w 0xbc417a83fc99cb 0x338e6718ce487fb 0xb4a4f9c9f30cd9 0x17410d4ce5845e) (w 0x33a61e0853499cf 0x33ae147824f15d1 0x308a673cce7043d 0x87a676c3e707f2))) (q (q (w 0x3052677c1b10356 0xdec4ae4c1585de 0x12fc5594cf185de 0x7545e34cf3898e) (w 0x1cb403e869a99eb 0x33e631f82fa99ef 0x15122a3c2e50a8d 0x7e43b545458aa6)) (q (w 0x10b6060842c8ed7 0x178a036c05900d9 0xcc44c45e38aae 0x172617085c89133) (w 0x1f4a5b8c68516e1 0x1a0c56547d38022 0x2dae3428b6a9597 0x2e267dc51b08b5)))) (q (q (q (w 0x5e464740b98a26 0x1dee2a9877a991f 0x1d025e1c5151785 0x145c61647418a2a) (w 0xc0e28e8302985b 0x5024e7c517139d 0x5845e54cfd8a36 0x114634684509797)) (q (w 0x2ed267fca1d1761 0xb6c61745138a26 0x28de5938a36976b 0x2f720e3c15d038d) (w 0x5c464b4bdd85f2 0x26b634489ac985f 0x28ca5d4c6831751 0x147420c4a3385de))) (q (q (w 0x31063448c408833 0x2e62605c51b1815 0xbac5fa4b998a9e 0x170e2a685c297eb) (w 0xf9208cc54f0231 0x15343fa43e58a2e 0x29fe28d8a7e8feb 0x2de239bc68b0e6d)) (q (w 0x287462a4b798a36 0x38400280e298ab 0x16bc032837681c3 0x5f43e940e38b5a) (w 0x15fe346857e8fa7 0x114263ac50f18e9 0x9842a144518a1e 0x12e344804a84c3)))))) (q (q (q (q (q (w 0x1f9a2a1c1791399 0xbbc5fa47e78a2a 0x172e34485ca939b 0x21a5fac1f70bc1) (w 0x1a7a043c6950d66 0xb4a359c5730c46 0x186c1b34c97957e 0x18c25b837a86cf)) (q (w 0xc00281209a03 0x341626384be9a07 0x2902683c5390ac5 0xf3c4094d0986de) (w 0x7dc0f04d0b91f6 0x2bca686c21b19ce 0xc142b24d0f85de 0x1c40bf821e9a23))) (q (q (w 0x34563bf853e9a27 0x345e2aa85570c01 0x29ea687cd0f0b25 0x1846044cf199e2) (w 0x346e2be89469a33 0x16bc2d6806503b5 0x1a5c4f7859e83b7 0x20141e888ec93df)) (q (w 0x34761b7895c87a3 0x30862d78c210bc9 0x2a3a68fc57d1289 0x31ec0068a8f8022) (w 0x3486117823302fa 0x24a448780b911fd 0x2c4e589890a9a47 0xc92692c35d0b45)))) (q (q (q (w 0x11941db4d2785e2 0x4ec1ae8c569a53 0x1161a680448277 0x315e1f583e702b1) (w 0xef2037c39b00dd 0x243a1cdc21f0ade 0x218415a45138a26 0xa5e14b89a29a57)) (q (w 0x173c696c4eb0cf5 0x17743218c6a9a5f 0x34c60ab824a98d7 0x34ce49d862d127d) (w 0x44504862d18f1 0x34d66998007001a 0x16ba035c06b03f9 0x440b44d3783aa))) (q (q (w 0x34e62a98007001a 0x34ee4a8862d129d 0xb4a36ec1e90db9 0x18c0914d3d8466) (w 0xeda69fc8a5056e 0x14cc639cc7305be 0x350e2be865a9a83 0x321e08e8c870569)) (q (w 0x31f23c5c0930f15 0xbb458b4d4583aa 0x1a258bc2e505c2 0x4c409780c90196) (w 0x3dc07a869a8193 0x351e08d84c081eb 0x32ea6a4c23d0439 0x14bc24d4cbb82ee))))) (q (q (q (q (w 0x352e23d80b88937 0xbbc13f8bf50ced 0x35360da8595053a 0x32c464280d30c89) (w 0x353e1ec897e81a7 0x16ba6a8c4b71a7d 0xe5a6a9cc2103f2 0xd442624d0f9a1e)) (q (w 0x34162008d049aab 0x17602e80650775 0x2fc63418bf11595 0x227a6abc2451715) (w 0x4746044d598466 0x2e6c16f83269ab7 0x7546ac4d5d86de 0xa4c23d8b249ab3))) (q (q (w 0x357e12b8286964b 0x20924f9c9f30c21 0x358e28d8d618c9a 0x20726b2c51b1049) (w 0x27e43168ae5056a 0x278425b83710056 0x205426383b7077a 0x14e4275883509da)) (q (w 0x358c416864b1066 0x35941898b9b105e 0x208441584e705f6 0x209a4f0c11509d2) (w 0x14c44f08ae58a2e 0x147441149e1822a 0x5924f0c9e11ac7 0x23ca6b3c011000e)))) (q (q (q (w 0x3e44224d69830e 0x35b609f89cf1ad7 0x2b560e18ad513a5 0x1ed630887b50411) (w 0x35aa6b7c5391229 0x123c1424d6b821a 0x95c29c818719b6 0x5fc0dc821a891f)) (q (w 0x1ae0f1806a9ae3 0x29726b9c07b11f1 0x1a2c31e4d758d16 0x18f608a89291066) (w 0x3400880071415 0x35e6345899a9aef 0xc01681e10439 0x35f607d883a9af7))) (q (q (w 0x273a6bdcd7b032d 0x526bfc20b138e 0x24846bb4d81801a 0x44003871e9aef) (w 0x20726c1c92f001a 0x5544174d8582aa 0x31e60088c789b0f 0x362610589fd0751)) (q (w 0x362e2db83510b41 0x1a026bfc0771afd 0x70c6bf4ba39746 0x36361f586049aff) (w 0x8226c7c6850fd1 0x289c09e4d918372 0xaac02781c89b27 0x9d40b54d958552)))))))) (q (q (q (q (q (q (q (w 0x23b213ac5510336 0x2140a04d97810a 0x348e5fc8d229b33 0x27925a9c40916a5) (w 0x336a6cdc6410d92 0x113424e4d9d8b72 0x36860c885789b3f 0x19c26d1c18d043d)) (q (w 0x3e409c4da58d06 0x36943ef86d31b4f 0x1c40a78843058a 0x33342638c490b6e) (w 0xeec35482fb067e 0x369648188c5160a 0x9244498d7f1001 0x23a26bfc2230476))) (q (q (w 0x13643934da986de 0x36b61e9872c9b57 0x1fd2621c3d31885 0x13643964daf89ba) (w 0x120c5eb4db189ba 0x36ae26e8daa97af 0x328a6d9c77d0a79 0x1a72651c62d0c6a)) (q (w 0x196a6dac291051e 0x194c3364db79626 0x2c4c4c846538be2 0x109c5af49919216) (w 0x2360468abc9b73 0x14a206dc07101b5 0x23f26ddc5f30cd2 0x52c4214dbd86ba)))) (q (q (q (w 0x37063ca859e9b7f 0x210a6e1c4cd0a51 0xdbc3eb4dc5828e 0x37266da872c9b8f) (w 0x1eba6e5cb7513e1 0x4243474dcd86de 0x2fee1b78bfa9b9f 0x37462dc8dc11b1d)) (q (w 0x21a26e9c3f90c05 0x25626eac2370462 0xd441b788fd021a 0xc9c1788da492b3) (w 0x2b426d2c3e7118a 0xdbc5424ad18af6 0x4343874dd79432 0x23fa6ecc8fd150a))) (q (q (w 0x53c4214ddb82aa 0x24245a088009bbb 0x2d06111823b0472 0x4fc15680710b65) (w 0x377e14d88688b67 0x20945878d130fc5 0x16cc07c8843028e 0x1a9c38586d31682)) (q (w 0x16ce3f48aab0d02 0x29a45a0c0f91bb9 0x192448285b311fe 0x52c40045b38d06) (w 0x378e2d988ac9bc3 0x4626f2c3db1465 0xa242f884890306 0x1e9c08cc78f0cb6))))) (q (q (q (q (w 0x15f433f87c50e06 0x1c1c1e08aac8e07 0x5fc44c8b0f077a 0x2aac08c47a78442) (w 0x1b34367897313fe 0x6e43d380710272 0x15f43818a05055a 0x88c11d82331212)) (q (w 0x46633f88671186 0x5fc1568a63161d 0x1c0e10e821f0372 0xab43d3cd710511) (w 0x1b2c3668a0513fe 0x46438180710272 0x2d044828155104a 0x378c08a8a190c92))) (q (q (w 0x199c5d54119915a 0x51c4128ce30fca 0x1a0c508897311fe 0x22b41628843029e) (w 0x2ab40a78114955b 0x22b408c82c51086 0x22b455685b28233 0x16cc0aa81148b67)) (q (w 0x46608c8293104a 0x7222d9c2c51bb9 0xce42e3872d0dda 0x17cc154843909ba) (w 0x266c52e8b710bea 0xf640848aab0d4e 0x23fc3878d8f0d02 0x1a1448088c3022a)))) (q (q (q (w 0x12f617a84bc8393 0x55441282931abd 0x2d04155871113fe 0x8e448488010392) (w 0x95c0ff82230476 0x8620e4c8ad1216 0x1f8c145807102fe 0x1c2c35382a90372)) (q (w 0x23fc34386810da6 0x8664858257022a 0x1c0c376c0710271 0x1c543528155104a) (w 0x72410c8b410556 0x726456890b04ae 0xf6455589f51b75 0x45447f8d8f1312))) (q (q (w 0x2424400814f0d0a 0x210c111823b0472 0x1a1c5744219858a 0x53c146811511fe) (w 0xb14421821905a6 0x22b448582570392 0x338c6a741198232 0xf646e141c991fe)) (q (w 0x138452e42198d0a 0x1a1408a88ff07b2 0x2ab613b8a608e07 0x14126a7c58d193d) (w 0x14162ee867b1896 0x2f0a6b8c6491209 0xb444e4d8f974e 0x196c59b85f09b77)))))) (q (q (q (q (q (w 0xa8c5744b378afa 0x377618888689b87 0x2ed26f1c1270a69 0x3fc0a98385019a) (w 0x1b1c5358131025e 0x2c440798c4681ff 0x4be6ec8be50e1e 0x2a12098c17f0509)) (q (w 0x357a5dac11509d6 0x242c14989830e02 0x51c6ee882519c6 0x8ec484822f0466) (w 0x23fc08a82391002 0x3e426787388e03 0x10646d485e08e73 0x23f43b983510722))) (q (q (w 0x19ec31d863f0e72 0xf6408a86890cf2 0x210c07c890911fe 0x8bc11988690e02) (w 0x106611d82391002 0xf6420c84c71ae9 0x8e4400811511fe 0x242a20cc23b1212)) (q (w 0x1c0633c863b1472 0x1ce614981551049 0x12f43b98dd70bc1 0x2e7c33d863b0c7e) (w 0x3e43808a19150a 0x1ce411d814f1086 0x8bc11988690832 0x13ac5cb8a688e03)))) (q (q (q (w 0x10643808bb50a02 0x22b411d89090d12 0x19e220cc119121a 0x327c661470184fe) (w 0x2cf40e44c47836a 0x1c044348c471212 0x52c1468abf1002 0x464486814705a6)) (q (w 0x72647f868b022a 0x29a26d4c70105a5 0x3e447f868b022a 0x22b40e48dd99086) (w 0x1a246a141c98832 0x2414484862b1bbb 0x192462389730cf2 0x4f4485829d0d9a))) (q (q (w 0x4644868a391b52 0x3e40aa873905a6 0x72420c814f1086 0x26cc6614de7915a) (w 0x2e7c13f8619053a 0x5546f38a19150a 0x106408c890d05a6 0x2b6c47e41c98392)) (q (w 0x1de436988591792 0x4542638ce30a4e 0x376220cc8ff0d16 0x24344568419028e) (w 0x3fa20cc1c90232 0x4f436587771472 0x20942638901176a 0x1c94066841281ff))))) (q (q (q (q (w 0x60c034816b025a 0xa2448282550312 0x27fc3248153050e 0x1b3448586c714d6) (w 0x28e415e82c10d96 0x3fc4128801027a 0x1ce40aa8157176a 0x210c19488fd172e)) (q (w 0x10642808a1309d6 0x240446181c9098e 0x22b446288671206 0xbea066c119121a) (w 0x3fe3018aa90732 0x363208cc2491001 0x7bc58341c98492 0x83c33881850302))) (q (q (w 0x130403884c70416 0x43408488fd1482 0x305c156825501e6 0x240c48088c30552) (w 0x36ba15ec8c510ce 0x19c44ec85630c66 0x16dc29b81870cda 0x15042d885b5120a)) (q (w 0x256415e81b90376 0xaf634388671186 0xaf447480850fc5 0x26243b286a51126) (w 0x1f5434086a7148a 0x4545088b73131e 0xaf648688ff0d0e 0x83c209c0771bc1)))) (q (q (q (w 0x224c20cc905030e 0xa841454633819a 0x19244828633030e 0xb1442180cd1126) (w 0xa12319c8ad121a 0xaf2338c2910302 0x1c2c52280cd0c66 0x23fc34381150d02)) (q (w 0x106215ec8ad121a 0xab407c88430c92 0x1f8a20cc9070386 0x18ce34389890d4a) (w 0x2566082825517f9 0xb1442184130c65 0x33444982bd0832 0x1a1c34086a7148a))) (q (q (w 0x22b408a890d11fe 0x6140c08bca857b 0xaa408482c30516 0x1c2c60b895917fa) (w 0x4ba209c6810d4e 0xa2a097cbf1098e 0x1a043858419830e 0x6045de463384ae)) (q (w 0x14ec3bf8db50d3a 0x165c09782bf0c66 0x1a0438588671202 0x4be12b84130376) (w 0x104c09781c3120d 0x242c589899104ae 0x224c5088ac5057a 0x1a1c08a88ad019a))))))) (q (q (q (q (q (q (w 0x373a15ec90d11fe 0x6140c08697020a 0xaa460b828b0586 0x1a04353870b17fa) (w 0x224c5618d708827 0x18ce0668713092a 0x1dc1dd83e91001 0x224c6eb863300e2)) (q (w 0x1a0c5028be51432 0x18ce06682bd121a 0x16dc2dc8b8b1211 0x27660ab880092b3) (w 0x1ecc3368ca3044a 0x83c111818112b2 0x219c4808ac30416 0x1f5438984950d06))) (q (q (w 0x2762389c2ad0e1a 0x241c38987b380ee 0x28145f28a190c66 0x2d040668893055a) (w 0x243434188ad057a 0xaf448688ad0b66 0x1ecc34186d08c67 0x8b44ec46d19682)) (q (w 0x25843d28cc50e27 0x3694484857d0ac6 0x379429b85b7030e 0x15042da85b1120a) (w 0x1b4450c8a851bae 0x18cc0dc81c3120e 0x243444988c50d06 0x18ce45680cd057a)))) (q (q (q (w 0x7040c28181148d 0x256448346d18376 0x19b420084c71366 0x2b143ea86131596) (w 0xaa411187110e1a 0x16cc34182571562 0x104c50c8a850f66 0x240446186831626)) (q (w 0x242c12b890d10ce 0x4bc56289908c27 0x2434341890b1422 0x16cc4f9412f9626) (w 0x16c42da85b70a6e 0x1a0c589812f1bae 0x241c4858257121a 0x18cc30981b90386))) (q (q (w 0x33444988ad057a 0xaf60e18a96825f 0x291c34d8d150b05 0x1b6429d45b384aa) (w 0x13dc54946138d2e 0x43c02888fd0b42 0x88c6028288821f 0x61c386c2090c67)) (q (w 0x8341118c9e8e23 0x15ec2be80211212 0x1dfc29f85630ace 0x6ec2d982891b6a) (w 0x230c48387110382 0x16ce0c388671202 0x16ca388c1c30e19 0x2dcc388841904ae))))) (q (q (q (q (w 0x1a045088a450e16 0x1a2c6b88419830e 0x256612b828a8e23 0x5ac29d86310c21) (w 0x41434c49918efa 0x6ec4ac81851322 0xaf415486710382 0x1c444858257032a)) (q (w 0x1a045028b110e16 0x2404461841917ca 0x33444988ad10ce 0x23fc3458115025e) (w 0x24241228c9e832b 0xf2a0e0c57b0afa 0x70448488690b9e 0x90464f41c18afa))) (q (q (w 0x15ec2be81c11212 0x20403e86988383 0x61c150870c8833 0x1a04522870b0516) (w 0x61c47f81150d16 0x3344498195115a 0x1a2c13186808e1b 0x23fc3868af504ae)) (q (w 0x210a388c8ad022a 0x3712080c101021e 0x3f4167410f8582 0x1a5c36a868f0e36) (w 0xa4c1478825021e 0x3f431784108583 0xb3c30886150206 0x1c943bf871b0a76)))) (q (q (q (w 0x43c4c88db50daa 0x370c6758293104a 0x198c43389010b2e 0x95c5fe8be51622) (w 0x1c2c6af40fd8d16 0xb043458681021f 0x2ff407e89070202 0x198c43389011186)) (q (w 0x95c3458be50692 0x18c434e40fd9216 0xa9410381428203 0x6140c08d7101fa) (w 0x1a2c4c486a50e22 0x4bc0668893115a 0x1c340ca88ff022a 0x50e2e7860281fb))) (q (q (w 0x65643388c30831 0x1bc45028b410559 0xb3e04f86808583 0x173c0a18c0d1609) (w 0x8ac0ca816a8c5f 0x88c3178909044e 0x2404160820f0412 0x93c46288671206)) (q (w 0x65612b890b04aa 0xb3c318c18715e9 0x9141e588688dab 0x240c2e7862f0482) (w 0x1f0c59b462f918a 0x25842d9470d8f4a 0x16ce12b86ef143e 0x24242d98bb50e19)))))) (q (q (q (q (q (w 0x95c48589070c5e 0x24146eb85408e1b 0x10ec31b45419216 0x8ac3c7865b0d3a) (w 0x7042d9870d0f86 0x1b5431789090a82 0x18c40ca81b90376 0x198c4338901120e)) (q (w 0x65612b890b049e 0x4dc1568a630511 0x70c160820f059e 0x61c12b8af6826f) (w 0x83a09bc195026e 0x6560e182c10f66 0x35c207fc44b01fd 0x241c0ca81bb830e))) (q (q (w 0x4dc34489090c5e 0x2e2209bc2571216 0x18bc48486310e26 0x11b429a41959216) (w 0x18e432e81270383 0x2a145da8b9f0c56 0xb0646289031432 0x30631480c10969)) (q (w 0x27c3e782c10d01 0x95c48581bb1216 0x21a42c58cca8377 0x18e431d8b0505f6) (w 0x19ec33c85dd0bb6 0x1812160c8c51206 0xfcc2c588fd1afe 0x24141608a1309d6)))) (q (q (q (w 0x1a244848d93030e 0x65448381bb0cfe 0x240c09b82a30542 0x1ce412b890b118a) (w 0x4bc0668893115a 0x1dc536412f81fa 0x5540ab88251002 0xf9c30241379682)) (q (w 0x4bc09b8892832b 0x33607e80cd115a 0x290207ec9c70415 0x4be2da871700c2) (w 0x311a09bc3f119a9 0x9fc33b41bb846e 0xb0667387ea8543 0x1812167cc3f0b99))) (q (q (w 0x168a1f8c58b07ee 0xfde29c8be50692 0x71221dc58f05f5 0x36c2d041c586ba) (w 0x12d62048b2081b7 0xe5a2a0c6ff04b5 0x16346c645b38396 0x1a5436281108c5f)) (q (w 0x5044e3820e8223 0x18de1e080a88c63 0x117a34ac093043d 0xfa362c2d705b6) (w 0x1c40bf8205043e 0x2c42a046d58446 0x24c65f454182be 0x1c361828b0a8dff))))) (q (q (q (q (w 0x3522388c0930441 0x1c4e0ea8605014a 0x1fc238dc07119f9 0xf34407472580ee) (w 0x261a3d9cb090ffe 0x20435b47eb81f6 0x13341e788ea8d6f 0x318a4c3c5270a56)) (q (w 0x346b349c783a2 0x3409149f382fa 0x20467b4a398022 0x234c207843106fe) (w 0xccc36984ad095e 0x29743408bab14d6 0x103e07d84cf17ca 0x298e40785cf1019))) (q (q (w 0x116a3f5c4cf0fd5 0x2eac5348bf9094a 0x77c452445b9312 0xaca252c2670016) (w 0x24ec63c4a979a56 0x2abe55786ce9563 0x2b6e03285a91869 0x2bde40984cd1005)) (q (w 0x2462583c05b0245 0x234a584c85101f6 0x28e415d4b0b9b1e 0x136c3964a3993e6) (w 0x316c53444db89be 0x1a9446944df989e 0x19bc1c48c0e966f 0x1409143898cd6)))) (q (q (q (w 0x1f4c51c4b418006 0x1c0088d809473 0x2e2e27088529713 0x18ba5cbc27b0fa5) (w 0x44c5054247848e 0x61c688462f822e 0x2f2e4e185a0976b 0xad2606c3050acd)) (q (w 0x16e447b4c0f84be 0x443954c3591ea 0x268a61fc00d000e 0x268e43f893511ba) (w 0xb9400782e1156d 0x318e126828a988f 0x101451e4c798566 0x1d0e0e18742880b))) (q (q (w 0x213a651c1871a0d 0x51c4234cbf828e 0x133c50188d29997 0x33ae0bb8cb099ab) (w 0x33de0b981770495 0xc0a688c0851155 0x1ec4004d1581f2 0x1c0e38188009a57)) (q (w 0x359e3fc80f90fe1 0x5b26b8cc5d045a 0x48a6bfc2e106ea 0x22e252dc2b514b6) (w 0x11dc22d4d8195c2 0x363e2e78bae88b7 0x208a61fc937187d 0x121c3f74da5890e))))))))) (q (q (q (q (q (q (q (q (w 0x149c2948da5079e 0x370e4f982b29b5f 0x1fe25c4c8091711 0x121c41a4dc580ee) (w 0x37660a588029b9f 0x378642084e111f5 0x14ac29384cd1a15 0x254427088508a57)) (q (w 0x36bc2668dce9a17 0x315c301452b8a56 0x36941e6896a9bcf 0x266428f85270a52) (w 0x266661a88fa92d7 0x2ada6f4c14b1845 0x52c4054deb86de 0x25cc21e849e9bdb))) (q (q (w 0x15f44d683d7070e 0x127e6bc8bab1422 0x31aa6f7c07707c9 0x173c0ed4c6b82ee) (w 0x131431384f49be3 0x2f741b646278982 0x46c27b8cd7056a 0x247464d89869be7)) (q (w 0x14ae6d7852b15ee 0x261e45e810d1239 0x1dc401810d0ff1 0x342a6d7c141027a) (w 0xf3c4084d0b879a 0x13846df4df591f2 0x11e0238cb09b7f 0x33fa6fbc57d0edd)))) (q (q (q (w 0x19ec32285df088e 0x190c63f45df8cf2 0x16341cb4df98bae 0x92a6fdc171048a) (w 0x3ec4574dfd83f2 0x3312700c83b1bff 0x204c406880f0b72 0x252469d8c1e9c07)) (q (w 0x21644224e05929e 0x16e45f94e079792 0x382e0b285b49c13 0x24224efc9df0415) (w 0x214223bc83108ee 0x2462706c7f107b2 0x35cc4084b6b96d6 0x34061c78d009ae7))) (q (q (w 0x1ba022c1b70089 0x56c13a406f83f6 0x9d61798c4483f7 0x329228cc5191879) (w 0x14445e44c3d8a2a 0x31160bb8df88a23 0x25ba519c2ed1465 0x1a1462140bd817a)) (q (w 0x143e2878bd692df 0x3312598c6871661 0xbb46f24bd78d12 0x86628582189887) (w 0x19e2551cd171545 0x57436e4ca589f2 0x331628d8bb28dbb 0x28ba368c15f0da1))))) (q (q (q (q (w 0x153c1674a2f8a36 0x277668b89dc859f 0x366a4bfc68b12fd 0x57c5234d9b8ab2) (w 0x1fae28587ea948f 0x25ea627c51d189d 0x142c66a497b8a16 0x35466a882b699ab)) (q (w 0x3042282c1790a09 0x142c2074c118a3a 0x142e345850e881f 0x3292287c51519a5) (w 0x1a1443e45158c72 0x3fe68b80fe90fb 0x1fb2652c3cf0751 0x38144a147ed85e2))) (q (q (w 0x111417a8c5299a7 0x27ca629c3790856 0x1f4c6e14de583ee 0x19e46288cf89b87) (w 0x77a67cc17b1496 0x16e44924df983e6 0x29ac5888bbe9c0b 0x1dc0a58804977f)) (q (w 0x384623d87ee9c1f 0x191429a8c8107f9 0xff62758b9f0f06 0x34b2674c4c719d1) (w 0x1dc4694e138b6e 0x204c48e885511a7 0x246c46988529c2b 0x16e45eb48d39022)))) (q (q (q (w 0x1b1636288c29c2f 0x22c25edc0fb17b5 0x31f270cc8ad08ea 0x2dc258bc1d5162e) (w 0x343c5514aeb95d6 0x386e5e4884c9a1f 0x1c0c4214e1d916a 0x158c011830c8e07)) (q (w 0x250c116880a861b 0x4ee07d813a9c3f 0x34d432d857d1b05 0xf6457b4e21987e) (w 0x389610983ba9c47 0x3174713c303101d 0x2e640cf4e2982ae 0xb1407c82aa9c57))) (q (q (w 0x38b6509867a8557 0x31961118c6517ad 0x38be43484751aed 0x38c64848475124d) (w 0x2c6a5edcbdb1a95 0x53c7144e3382fe 0x38d60e589f29c53 0x2cfe2be8b3f1c05)) (q (w 0x380e43d88d91731 0x38de1b784f50fad 0x38e64558bdf11d5 0x23e271dc4f7097d) (w 0x58430a4e3d860a 0x38f44a24e3f82be 0x37c271ec0b908ba 0xe445c14e4198d6)))))) (q (q (q (q (q (w 0x1f641db82ef05ee 0xbd41ee80d09c87 0xcfc1a180f087bb 0x391636483b68687) (w 0x1a42705ca1d1c15 0x3492723c06300b6 0x10342024e498a72 0x2445b78690880b)) (q (w 0x1074093440d86e2 0x2dbe28d89068d23 0x392e28b851d11d5 0x340a726c52f069d) (w 0x32045cf4e4f829e 0x394e28e88f09ca3 0x23da72ac51d11e5 0x6b471a4e578a3a))) (q (q (w 0x1eba0d6c21f0442 0x38d60048115024e 0x247272cc5171229 0x145c4894e5b8a2e) (w 0x1036723840c9cbb 0x23ea432c51d10c9 0x145c4364e478a3a 0x398628b89189cbf)) (q (w 0x242a02fc05f0779 0x146c4f84e639576 0x399e28d89049ccb 0x2d2a734c51b1211) (w 0x246a08fc00b023e 0x396455d8b4b8a2e 0x145c48b4e6b9cc2 0x39be28b88029cdb)))) (q (q (q (w 0x19ec2f081770bbd 0xd3a2efc11509d6 0x23e2738c5910082 0x2eec29c8e738a3a) (w 0x16e42f787a51572 0x147447a4e758cfe 0x2b3c2008b469cef 0x17bc1a887a50976)) (q (w 0x19fc2be862d1cea 0x39d67398e770b72 0x2aec4cfcc6d133d 0x24ec4998d330a72) (w 0xb7c17083b69cf3 0x34cc2dc89769cf7 0x15f433f8933127e 0x3c0098e5e92ef))) (q (q (w 0x167456685ee9cbf 0x26545a34acd8cfe 0x39ba4cac67f0b72 0x452737ce61045a) (w 0x1e0c5cf4e7d8a5e 0x1ef42f04e7f82ee 0x12f4275867b1cfe 0x375c3ba47bd822a)) (q (w 0xf9c5198a7d1a82 0x3423baca85022a 0x12ea519c48d0922 0x350608a86a908c2) (w 0x1f1e3e385551115 0x1f2644085550f91 0x1f22740c3e71465 0x390c1898b830732))))) (q (q (q (q (w 0x1f1c1a5888a8733 0x17fa3e4cc7306de 0x4e2639c5550aae 0x2dd42604e83940e) (w 0x10945af4e8586e2 0x3c00988649d0f 0x3a2e28e88aa9d13 0x12ea28ec51d0ffd)) (q (w 0x2002746ccff06ea 0x3a3e734822d0a36 0x3a22456c51b1159 0x1f1c25d4e898012) (w 0x1f0c5678b470802 0x3144723862d0cba 0x2e14248846d0cfe 0x358c1498e531d12))) (q (q (w 0x286408a85350926 0x2d1e72a8e731cee 0x2ec2748c1d51865 0x2e842ef4b6d96da) (w 0x16c22efc1150cf6 0x5546b14e938372 0x2aea74ac1150526 0x11b42318e571852)) (q (w 0x39cc08a8535168e 0x39dc50c864d1caa 0x105c5828e569577 0x2aec1e08b6d1cea) (w 0x39547448e53022a 0x319a55dca190c9a 0x4545c2867b08c6 0x105c58285de968f)))) (q (q (q (w 0x391c5a3853516da 0x3a2472981151576 0x118c3b045df9432 0x2ec2354abb970a) (w 0xc9650c832510ca 0x219608a829f1c9d 0x5546b18ae114d9 0x356c5418ced022a)) (q (w 0x45407985fb0b52 0x28043794b479d12 0x2a0c67681871586 0x2d1c2d781b903aa) (w 0xfcc19288651d16 0x12fc74a85351caa 0x4543b08e8d0976 0x8b40ab851c864b))) (q (q (w 0x288c74581d51506 0x17d42db85af0372 0x1f2c3538aab0bde 0x395c2be865b0f9e) (w 0x19fc25f80f3064a 0x3a5429a83c11caa 0x16ba192c62d022a 0x16dc1168e8b1d22)) (q (w 0x2c842f785f504ae 0x1f0c3e58acf1556 0x395c28e857d0cb6 0x100420b8b0507de) (w 0x286433f862d064a 0xf0472a8e891ca6 0xc9608a8e950a6a 0x196a1f7ca930bdd))))))) (q (q (q (q (q (q (w 0x14763d48973167a 0x395c2be83ef0cfe 0xf0472a867f17b2 0xc947238e950a6a) (w 0x4547298e891576 0x28642a28e730c9a 0x14742f743258bbe 0xb841b48b848a3b)) (q (w 0x24bc4bb89368bbf 0x350463985de8ec3 0x39e449f4865822a 0x11b42ef892f126e) (w 0xeda4bbc64d022a 0x25dc500c4bb08c2 0x2802432c32510ca 0x4544328a290bbe))) (q (q (w 0x11844d945df864a 0x14d419285df1736 0x1b4c09c4461822a 0x18b432c87cf0bbf) (w 0x146c57a48658cfe 0x15ec038886512ef 0x1dd4440855b157a 0x1dd67328a1708da)) (q (w 0x17c4432c5df0f61 0x29dc2bc8e8f0af6 0xc840388093005a 0x151c33f8abd011a) (w 0x2365b78e690b72 0x234733851b1cc5 0x11b473287751cd2 0x11845b78a17097a)))) (q (q (q (w 0x3cc1928a87022a 0x23625d8351097e 0x2323bac51b0199 0x236230877516be) (w 0x23422189570855 0x31c2046c4610eea 0x1a215c3251bae 0x15e42c5858d19f2)) (q (w 0x193c55e8321005a 0x2343de8e7f0a8e 0x29f408a8a1d0856 0x1dd2500c32508c2) (w 0x3a145008e6516be 0x32e2500c32508c2 0xcfc55483bd042a 0x2804221849d0696))) (q (q (w 0x10ac2a3808d0f7a 0x12f453e8a1d0932 0x14d408a832508c2 0x19343b0408d822a) (w 0x11b45c2855317da 0x1dc51d442b822a 0x1cc09c4443830e 0x1e643a486d30002)) (q (w 0x6e43db85a30822 0x96422188a10442 0x203c29c829315be 0x252443f88dd1062) (w 0x21945b840739286 0x4e64058e1f00ee 0x87c0dc822315d5 0x16e409c8b8d0442))))) (q (q (q (q (w 0x4e608a867f1282 0x10462dc85391599 0x1f2c10f8aab1801 0xa4c221865b171a) (w 0x15f4208882f101a 0x18b408a867f0272 0x1cc21781268273 0xf043168139126e)) (q (w 0xf6c1f083e907ce 0x88c4e44073822a 0x2e34110821f0372 0x204c29c857d0d42) (w 0x25344a3883512a2 0xf9c1e0867f00e6 0x4541ed83e107d2 0x1e940dc8b1c80e7))) (q (q (w 0x16e45c685ef0442 0x347c4a589530d42 0x253c4a28aef1066 0x37c00b803100e6) (w 0xfa41f383c10cfe 0x1ce08a83db07c2 0x3b40b7850d10e9 0x11ac05d807301ba)) (q (w 0x3cc1a883b1075e 0x128454384bf0976 0xf6c215845507c2 0xf9c3268a1d0782) (w 0x1ce1928115011a 0x24cc497857d1329 0x24dc49f893b1a66 0x1cc2008417024e)))) (q (q (q (w 0xf9c1e08a1d0c9a 0x1ce1928115011a 0x2fb420b8553024d 0x1cc1ed83e71366) (w 0x4541928a1d011a 0x1dac64b85e080e7 0x1d4c05dc1550cf6 0x49c20b83db07ce)) (q (w 0x45404680731452 0x29da039ca1d064a 0x17bc747857b1b42 0x39a42dc867f16e2) (w 0x37e28d8b1281bb 0x3b608a85330119 0x99c5e3827908a5 0x2ae42d081b90566))) (q (q (w 0xebc73280dd0f4a 0x2a1c25d8b5f06a2 0x29f409383e90782 0x2dbc2dc8547143a) (w 0x2341f380731cd2 0x399209cc325022a 0x5be19083af023e 0x99a1d7c371023d)) (q (w 0x6e467082b302e6 0xb4747820b0af2 0x1e2c1df8a7700e2 0xf8608a83e707d2) (w 0xf841a884b91795 0x1ec43d28a451572 0x107c0b78e6501ba 0x49c1f483c10272)))))) (q (q (q (q (q (w 0x16e42a38a1d14fa 0x2341f38e6916de 0xc9403983af022a 0x1044615899481bb) (w 0xf0428d857d1216 0x45404683e71cd2 0x2dbc06f8a17064a 0x3743ba413980e6)) (q (w 0x285c09c8e6701da 0x6e45b040dd80e6 0x2914555820b0be6 0x3b633f87bb0f72) (w 0x3a3c076860f12ed 0x2cd4038809314ee 0x1dd40a2816f02d2 0xf9c73483e90782))) (q (q (w 0x375c3eb8115011a 0xc944d9840100e6 0x31bc34f855b0a6e 0x2341f380df01ba) (w 0x3760398325022a 0xf9c06e83db0175 0x2ee1928115011a 0x49c05d8c810cf1)) (q (w 0x2340398a1d14fa 0x1ce08a80dd064a 0x14c2a681870db9 0x15842b3866d0b3a) (w 0x160c2cf825704a2 0x14e460f82fd0b6e 0x193472c8e431706 0x258455c8acf14a2)))) (q (q (q (w 0xa4c32e87c30f8a 0x11b4249849115ca 0x2a1408a867f16b2 0x2d2c3168e5d1c96) (w 0x39aa029c0731cda 0x39843168e4b133e 0x7045a58e590a72 0x2a1408a80530c9a)) (q (w 0x307a029c0731cda 0x2b3c4b985630fba 0x17bc3d287a912c2 0x16e472c857d0a72) (w 0xf041f38e610c9a 0x45433f8e6d00a6 0x2d2c3168e4b150a 0xdac5c2405380e6))) (q (q (w 0x17445c2408d85c2 0x283c3548b8305be 0x2ee5ac8491011a 0x2a1408a808d1a51) (w 0x22ba046ce4b1cba 0x23429a40dd8a2e 0x1cc72d8053022a 0x1cc3268a84811b)) (q (w 0xa4c0aa8ae481db 0x2ef406e4139822a 0x16bc0ea821f02fe 0x39bc61285ad0762) (w 0x17bc2fa85b70446 0x1f3c3e5870b1556 0x1a7c33f81390cb6 0xfa40768e590afa))))) (q (q (q (q (w 0x396c31680530782 0x2341f38e611696 0x14e0398e4b022a 0x45474082df1c85) (w 0xedc1c8867a811b 0x25845e782fd0fb2 0x234730878f0f86 0x4e43268e590a72)) (q (w 0x3974542853508da 0x4540298e4b1696 0x397a046c0731cda 0x2aac1f741458012) (w 0x19e4315865b0f96 0x14c09c83c10cfe 0x2a143268e590afa 0x45404683e71cc2))) (q (q (w 0x4aa046c0731c96 0x45429a848d0922 0x16b42db851c8257 0x1a7c09c83c10cfe) (w 0x39840768e590afa 0x514046812b07ce 0x4545428e5d00a6 0x14a0b7c0731c96)) (q (w 0x2cec61241c18cf2 0x17d406e81870446 0x1c2c5558d5f0512 0x18ac32d87cf0f96) (w 0x15f40b783b10382 0x19fc09c80ed1cb2 0xf9c73083c11696 0x14c542808d0256)))) (q (q (q (w 0x392c08a8e5d028a 0x1ce325805380e6 0x45414981551ac9 0x4540ab8e8e811b) (w 0x1f5c3d78e6481db 0x1682095ca191d0a 0x29dc3858ab90f4e 0x88c07687cf0f86)) (q (w 0x39a42dc89db0f1e 0x399c3e4808d06a2 0x286402986490256 0x11b40398a1716de) (w 0x3520b7c1150a66 0x114c41c80b704f2 0x196c315814f02aa 0x15f42f787a912e6))) (q (q (w 0x107425f86491cce 0x14d41e08127011a 0x29f40298a1d0cfe 0x5bc5ac8e690b72) (w 0x2dbc50b81151432 0x187415940d580e6 0x77c56a88ad048a 0x2dbc50c8a7714f2)) (q (w 0x16dc038823b0446 0x17fc4dd889b0146 0x3441a5833f1552 0x192409583511d0a) (w 0x287451480731432 0x45406a853500a6 0x39a4747870482df 0x39946dc87748383)))))))) (q (q (q (q (q (q (q (w 0x14c0e08a770126 0x55c04680711432 0xbec0b7833f1376 0x3a147338c430f02) (w 0x287429a846d0c92 0x45406a80531452 0x49a0b7c0731432 0x1cc50c816f0a2a)) (q (w 0x287408a80d51452 0x1a4409540d580a6 0x286453e8dd71366 0x45450e80d500e6) (w 0x192c542407380a6 0x308a029c05300e6 0x356106807382ae 0x16dc619823b0c05))) (q (q (w 0x29442b1866b030e 0x196c3e187c512c2 0x131c33f8bc50af6 0x4ae7238e5300a6) (w 0x4ac72b8a4f0095 0x18b43268e550a72 0x13ac72384c70cfe 0x39cc08a80531cee)) (q (w 0x291406a412b9d2a 0x88c2db866b0fbe 0x45433f86050bfe 0x288206ac053098e) (w 0x19fc0c380d50af6 0x9344da8e8a81ab 0x1f3c38582871abe 0x30cc58f857b0cb6)))) (q (q (q (w 0x391c316867f01aa 0x356029811509d6 0x4540c38073041d 0x7546af8e8a80e7) (w 0x16bc0dc80731866 0x1c2c528866b0b6e 0x196c3e787c5148a 0x395406a8e570afa)) (q (w 0x19fc31685450c9a 0x13ac7238e73098e 0x4540298e950256 0x55c530809480e7) (w 0xa4c0aa89e081ab 0x554415412b822a 0x14a0e0c29302df 0x39f4029412b8256))) (q (q (w 0x2afc1688d0e864b 0x14c08a84eb01aa 0x163c326815501ab 0xac2758b9b1116) (w 0xc4c259846b077a 0xbec51a8371064a 0x14c27384e918e6 0xdae0398e7b022a)) (q (w 0x24cc7108afb0095 0x5e449b893f1276 0xb4a1edc17b02ea 0xd3a1f0c2330366) (w 0xf8611983e10ebe 0x39c21f4cc8b05a5 0x4540ab809507c2 0x131c27583db05f6))))) (q (q (q (q (w 0x45427384e90cfe 0x39ec1de802b00a6 0xd3a1f0c3b706e2 0x2d5c077816d0b22) (w 0x11ac01583e108d6 0xedc2598371077a 0xf6c27382fb0626 0x13ac095854517da)) (q (w 0x39ec1b5867f098e 0x13a419280730c9a 0x14c43258053022a 0x210a039c053022a) (w 0x14c08a84ed0a36 0x1cc04640ef80e6 0x15e41268130811b 0x196c3ba857b0576))) (q (q (w 0x25cc2d081b9011a 0x1f543ed870b1572 0x39a42dc866b0fbe 0x2dbc13a8351096e) (w 0xc545cd83b70a8e 0x131c33f864f01be 0x286450684eb142e 0x139c2748a7d05f6)) (q (w 0x1cc544811500a6 0x4ae109809481bf 0xd441418aff076d 0x2ae45678bbb0c22) (w 0x19fc33587d512c2 0xa1a098c5b90a72 0x3b45eb4275849a 0x61c54589610f4a)))) (q (q (q (w 0xc5c732840d14ee 0x29f417d8a1905fa 0x45402984e709d2 0x39a473380df1512) (w 0x1ad445640ed80e6 0x131c33f80ed0aba 0x4542758073142e 0xc9606f80ef00a6)) (q (w 0x554049829d1371 0x18a415b89d504be 0x19ac2ae862b115a 0x3bc50b84c70cfe) (w 0x305406f86490e66 0xdc425b84b30b1e 0x13ac5e283410d52 0x13a453e82fb141a))) (q (q (w 0x454544805309ce 0x18a21b5c0731432 0x25cc32d862b04ea 0x19fc3ef87db0e16) (w 0x27ca13ac08d01be 0xadc12f83db8482 0x29f416288ad056a 0x4542758073142e)) (q (w 0xf8606f80ef00a6 0x97c4b281c31159 0x90411d800714ee 0x2dbc733815501aa) (w 0x9341b88c1500e2 0xf84337862b0c52 0x12dc1b585b70c06 0x9d450b84c70b1e)))))) (q (q (q (q (q (w 0x1aa4259867f0af6 0x28342758bc50682 0x139c2748a7d05f6 0x1cc50c81151512) (w 0x37c324873300a6 0x12dc44888ac81ab 0x109c13a83250aba 0x3bc263867f01da)) (q (w 0x1924733857d0e66 0x35473485b901be 0x13ac0398a1716de 0x29da076c053022a) (w 0x27540dc809312ca 0x22b431482b7049a 0x9d4335855d0c56 0x12cc25b837100e2))) (q (q (w 0x16e407683b7077a 0x1ccc06a8e690afa 0x285c263867f16de 0x14c53e8a0d09d6) (w 0x3bc08a8a191512 0x1cc06f86491cce 0x322409585b481ab 0x2dd411d809481db)) (q (w 0x28c0768621098a 0xd0471a8cdd13ba 0x139c27482fb1736 0x37c32480d506de) (w 0x28645448053141a 0x3be08a807314fa 0x3340aa8b6913c1 0x2dd43e18e650d6a)))) (q (q (q (w 0x18842b084c512c2 0x39a45f6857d0a6e 0x2e6c71a82fd01de 0x192473380d506de) (w 0x13ac27384e9011a 0x2a240298a7d141a 0x37c08a80731432 0x283c1c7878680e7)) (q (w 0x14c08a83e70732 0x1cc72e8e4b150a 0x3564d88d5e811b 0x23472183131425) (w 0x392c029811507ce 0x2a1432681451cba 0x4c45e9408d80e6 0x131c33f862d0096))) (q (q (w 0x15f40398e4b00a6 0x284c27e8b7e81bf 0x14c08a80df1cb6 0x51472e8e4b150a) (w 0x398429880731cda 0x2d2c0298115011a 0x1cc542864d1cb2 0x37e69f85b4811b)) (q (w 0x8245de81b901ba 0x2c7c1118c25030e 0x25cc32d857b0c0a 0x1f7c3ed8a450e16) (w 0x396c2db862d0cd6 0x19fc5098b9509f6 0x193472c8053098e 0x2f8c5c2813907ce))))) (q (q (q (q (w 0x2a140a28e5d0a8a 0x3be03981151c96 0x454029814f0a11 0x28c2ec412b80e6) (w 0x4ac0a188710426 0x3bc1788313077a 0x4541f38be3170a 0x2d2c0a28e5d1c96)) (q (w 0x3be0398a850a8a 0xabc162810d1089 0x272c545413184ae 0x75461281871586) (w 0x16bc0dc813101ba 0x2944565866b0b6e 0x1f1452286a712c2 0x4e432d87cf0f86))) (q (q (w 0x13d431685c909f6 0x45433f8a131cb6 0x39747258053098e 0x1cc730857d028a) (w 0x6e457080dc8263 0x61c5618bbd050a 0x5163858a4500e6 0x374104c1d51a7d)) (q (w 0x1c2c0a28c251abe 0x2d2c33f865b0f9e 0x454280857d00e6 0x55c737427580a6) (w 0xc963838495041a 0x1cc08a8187177a 0xfa42d4867686d7 0x18ac0aa8c651ce2)))) (q (q (q (w 0x24c1db812b04ea 0x1c41b58c25011e 0x1ec47258313077a 0x4c424881391cc2) (w 0x2d2c2a2808d01de 0x2a143268e59022a 0x4e406e810f00e6 0xa1206ec0731696)) (q (w 0x1e242b1860b064a 0x1cc08a8187028a 0x43c1048c24821f 0x4ac280827501ba) (w 0xedc1de813900e2 0x14c08a81310626 0x15f42a28b4b1c96 0x396404680ef1cc2))) (q (q (w 0x14c40398a850c9a 0x2a143258053022a 0x16e4701405380e6 0x2362328e4280e7) (w 0xde206ec2b51c81 0x6bc02040ef884a 0x1efa020c605069e 0x32e07480eb0196)) (q (w 0x38a087c1d30f41 0x1a0c4a841158b9e 0x2dac48b412b8d12 0x4e668686028263) (w 0x2f7c4c680791005 0x5160298e3900a6 0x6be029810d0959 0x1bd2104c859174e))))))) (q (q (q (q (q (w 0xc0a13ac053030e 0xc0e02983cf1406 0x60e14881830511 0x249a192c05314b9) (w 0xf3448c436b9c0a 0x14c5d5439991d6 0xf861ae8bba879f 0x263a1f4c4c7079d)) (q (w 0x326c5d543ef80a6 0x87a206c053121e 0x14c6c94411847a 0x110e11e83f08857) (w 0x3252230c5cf1895 0x281c157449385de 0x12e634488f68933 0x2462274c6891291))) (q (q (w 0x1a2c47644fb8d12 0x14363458d768a13 0x249228ac2450482 0xfc0e185178d16) (w 0x1a2c487451b80a6 0x157612086068a3b 0x14c0d7810d1771 0x172634489428b1f)) (q (w 0x10322aec5dd0ab9 0x149a206c90f0d16 0x30b4420452780a6 0x181e1468bd08bb3) (w 0x1f4a305c1871015 0xadc15a825f0396 0x22e0c8808a8c1f 0x45c08981651811)))) (q (q (q (w 0x187611b8da2822f 0x167a310ccef0b29 0x19fe47d88f5186a 0xa72348c36b1255) (w 0x74c0b246a1828e 0x1bd61118d908dbb 0x2072382c1871285 0x14c6ba4753828e)) (q (w 0x1dd60298a108ec3 0x1e1e0298a271b31 0x25aa3c5c47d1345 0x61c3c3478f80a6) (w 0x11c64b47a79282 0x320c52a47a99962 0xf6a3d8ca610476 0x14c4be43db848a))) (q (q (w 0x4f6029813c8f6f 0x11620a0c0530281 0x14c09f445980a6 0x1ef60298982827f) (w 0x12b2257c053095d 0x14c25544ad80a6 0x14a602985288957 0x148a292c0530a49)) (q (w 0x14c22e452380a6 0x117e029845e88bb 0xea2258c0530961 0x14c1d543a980a6) (w 0xe9e02983a68757 0xeb21d2c0530749 0x14c4c643ad80a6 0x1f1602989e68f7f))))) (q (q (q (q (w 0x2ea23e4c0531765 0x14c5e447cb80a6 0x1f6e0298ae88f9f 0x26923efc05317c1) (w 0x14c340484580a6 0x21960298be48d03 0x1fa243ac0531311 0x14c44247e980a6)) (q (w 0x226e0298bfc910b 0xfa456c05314d1 0x14c4cd403f80a6 0x54e0298152927f) (w 0x26a24b0c05317d5 0x14c62c496b80a6 0x1cde029873692ef 0x26b24bec05312fd))) (q (q (w 0x14c6c4497f80a6 0x26260298bf29307 0x2fc24c6c0531ad9 0x14c387498f80a6) (w 0x26560298d788e1f 0xaf24cdc0531ba1 0x14c43e42bd80a6 0x104e029841290fb)) (q (w 0x2e8a1fbc05307ed 0x14c521499f80a6 0x1b5602986d4934b 0x116a4d4c05317dd) (w 0x14c24f445b80a6 0x26b602989de893f 0x38224d8c0531bed 0x14c09d49b580a6)))) (q (q (w 0x18c602986308277 0x381a4ddc0531949 0x14c6d749c980a6 0x276e0298e1c9397) (w 0x14aa374c0530dd1 0x14c3b7452b80a6 0x137e02984de8edf 0x1b124efc05317cd)) (q (w 0x14c5df46c580a6 0x279e0298e3c93c3 0x1da2500c05317b5 0x14c5ef476980a6) (w 0x28460298d989407 0x29c0531c35 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,15532473782929018912775),(31,1425454),(32,4888635183947949998675866315522182),(34,128103306305670),(35,1139544862251368625),(37,14020088509202183315548),(41,1288155947734974523),(42,126033247002113479417102347),(46,114363102224523),(47,936862535571259531),(52,16616688715103144019930474951534026758),(53,39216972464638030314626379749688213642),(54,111611974123661),(55,130302598029450),(57,579393721486876025016562384936),(67,1582191371073917348503010435743750),(68,936862535436583047),(69,1040428282691068039),(70,596757829582484926244700422351),(79,29058596902),(80,1396180213633278008),(92,1540294300586934359),(93,596758131740184380453814927567),(94,12550594707),(96,9003105606939358675099),(100,3166841946425577600608726120151796729356886022),(101,3122240455364267479428002563906189049081307153),(102,14362820694),(104,626470506145563411690359947458),(105,9335142504363957059756),(106,207265659838520),(109,109415461452963107158966287),(110,626470808782878217861223268506),(111,8670987648018593169564),(112,14362542231),(113,8707921672962785788108),(118,4766925868627680023343532468199558),(119,70730241089747271422206090),(122,15089733908563463725062),(126,1292559484488859662),(127,8892326058356624605360),(128,123616982111678016830898210),(135,8486344543253510054022),(136,1825580289944514897476308764278790),(138,76473450479738995181469900),(139,58639802126322834567553158),(140,1085485169819435024),(143,8929210537655118815371),(146,119859250954395),(147,8412728724089973891266),(149,16913399937),(151,581900735574761486513669161099),(152,940906974040123966614305194044),(155,8892357580805304238225),(156,72846414644858892733243558),(157,3948013103325701709838),(158,2342938),(159,19193348110),(160,2342926),(161,1139543212648169648),(162,8043708259924848934971),(169,12765561280206010277917),(177,8412526042313250930856),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,15369773080),(190,107214464712872),(193,20804591657),(197,10847144907794660253702),(201,95668787273862),(202,1085495068646301872),(203,126455112851590),(207,34714767393885933500583382057903757640672481845282),(214,68915671633582329186009230),(215,1558296054712647739),(221,9335137971074227364009),(222,2170465435547780508135207559380998),(224,15369773113),(226,109411771653779054783848495),(227,163425616307353245215308726278),(228,132506722099345),(235,1058442130840731787),(237,8707921672960638042284),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(253,1819518574713471015),(260,50583642456123),(266,11879637135),(268,12987070839973862924305),(291,1085494517682217105),(301,11289920815357093109778),(304,1099011912291967123),(305,29058547750),(306,133053390684339),(307,133052988022930),(314,576517380306714638),(331,16617053857906804222971016431100248089),(336,139104060121269),(341,1414199006430904349),(350,4722848401019082522671),(352,8633913992795529773222),(359,307042983687456028022492430370),(371,74055672631994578025996458),(372,14794739153262386675778),(385,4722803382616336842769),(390,487301631484064890391735115939970007236679),(391,12027736546106405347334),(392,139104530170037),(401,963883583378350214),(402,70375254491216),(403,69521130771167260737863874),(417,7416487435122425118868),(418,1139543212648243401),(420,3416427),(433,12175256455500821782538),(434,262466865186225991416331452422),(435,16443408563),(437,8855491120847081283680),(438,1089988771796639923),(443,981897982156300426),(444,8634062630277010899082),(445,1053962173263995018),(452,4237315833064222388369022851401518292576829506),(457,1058448728716075162),(458,9335115476167445512386),(459,9298244509318241452204),(460,8855419053355559501905),(461,8597119600882410184846),(466,1504246261309063238),(467,12322785372643846045710),(468,1504246261309063182),(469,1504246261309030414),(470,1504245711217672206),(471,8929210537655454359691),(485,139104530301109),(487,70375254491224),(488,8265069165717538734161),(493,1085492866602901675),(494,626470506145563408941379551426),(495,8412670175645416308881),(496,109412398870107956041179215),(498,517963990832963598),(500,121504625598552),(503,3383424),(504,1085494517279621265),(506,96768768532615),(507,4722884455657577725994),(510,626470808745984729166799863952),(513,2028466291749516060052333485178886),(514,19109680895795185690677187267669344262),(518,1008926173499719770),(519,2596433185703174020308357112676381),(520,1085463728604979342),(521,2596457944502815885657300934148130),(522,12470512453668838203410),(524,14942159963120948363279),(525,1855553423006302296),(528,68725987041368),(532,995413179554291858),(533,3758407706),(534,133055739748507),(541,72846377841457033391915177),(545,1085494517279613073),(552,1585329197751697487),(556,1540279456911474758),(557,576514084724989977),(558,188022394642502),(559,188022327492678),(560,1139543212648112304),(571,8855401009271242760281),(583,34760602292582298973306927),(585,1008927827197239452),(586,3481903),(587,2974031),(588,1292565532004139034),(589,121510599245976),(591,2596455472855711875676756696039490),(594,73148646005183659518574764),(597,1558296054712647754),(598,1558296054712647706),(599,1558296054712582170),(600,1558295504352788506),(602,13651153627726515724338),(604,131955220815950),(606,8929237562002467578061),(617,596757225045801650684908077250),(621,123314123386407213708361757),(623,927843788289736751),(625,2028478672963555933725056765018140),(626,2515266406971510306941989988876316),(628,131957099864170),(632,8412710713539151020189),(633,16980476021),(634,9298240006267967611082),(637,131956026122330),(639,139104060448981),(642,9335137975471669878941),(644,123159127793742),(645,193520556695625),(646,1008905284121591937),(647,12765628834750780792858),(648,157236672815133),(649,554663028300202893545627140121),(650,1085490667579646081),(651,128657893892202),(652,12322888959833724805134),(653,8634085128478770290731),(654,123159933100122),(657,12987084341976316444752),(658,1585320401323098192),(659,1585337444088905816),(660,1585337444088905808),(661,871585958027251676400141205601),(662,522470889263595545),(669,194620672491619),(670,194621209362531),(671,194621209395299),(672,282270278373146871828672757766),(673,1085497268004839597),(674,1859799),(675,16242262243),(686,1139543212446843053),(695,15637995687),(698,133056142303399),(703,13577312604388663763017),(705,196819494387753),(708,13282160193960348811304),(711,414381199000559630),(712,131957033582760),(713,128108541313192),(714,131957033337000),(729,623994626214584604382704558251),(737,309519165997612314212440637474),(740,131956831428710),(741,500916249433730844048614312445708524388418),(742,13429788193594314162220),(748,104579684157854059401461838),(751,29058351118),(752,1080994218401956012),(753,1135037413930541228),(754,1135039063399170220),(771,16174653497),(773,1035907082286850064),(775,8966144543353965183130),(777,262474119626695491017844785186),(780,16443400372),(782,1085463728806281351),(783,9335146996966924705946),(784,1080992017096761486),(787,623995230898868868974619549850),(791,8264983604474263158880),(792,25841342136334),(793,20804149286),(795,6493907013966452818001),(798,1089994265327452252),(800,138554908754132),(801,134706416681140),(802,134706416484532),(803,1135041812513849524),(809,7708226811946787223634977770381360),(810,995415927796752562),(811,111225898279984445247660080),(824,170427658133545),(830,15089733922307694616582),(831,896344759624742151614636867626),(832,3539072),(839,14351864145614343323654),(840,9298240005718076661856),(841,14499438098204019736582),(842,932341891634348167),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,16242229475),(848,101716906541213),(849,1914089222441615402),(850,3514655),(851,3547451),(852,1085491219147604166),(853,139104597270685),(855,19194306657),(856,14647165183078376472610),(857,15235178663),(858,1094495119531794579),(859,122407096840666035289022479),(863,3449113),(864,3514649),(865,3547417),(866,22952984643),(867,3416349),(868,8892357580805304344770),(872,30225580726323877744304167),(873,3547423),(874,3288653839),(875,120409073991837),(876,3187043),(877,3187015),(878,7158178969948368552070),(879,102816686686381),(881,3285287),(883,14647165200672710262850),(884,12987084357369814777885),(886,19194306586),(887,3383599),(890,1360184405720948774),(892,316946806048744545341571121166),(893,3186995),(895,1040445325188653191),(896,139102986379445),(897,67707741807523496568168534),(898,1080990361922691111),(901,3547447),(902,13208332681419566997551),(903,576493741612089370),(904,932341341542989959),(905,72846451646433980965052561),(907,129207784038539),(909,19194306647),(910,3350845),(911,1035908187906162790),(912,3318087),(913,129758143275051),(914,702640709861343247),(915,14942313105852063088706),(916,1089951383434608754),(917,1080944184179867760),(918,15052993570294320398402),(919,1053922586415644778),(921,15705358563),(922,1049465718582927530),(923,522474737889902672),(924,123709420126265),(926,102266997989522),(927,1103514963975757970),(928,100949254004974105169363023),(929,11585037213481465954351),(931,3187027),(933,16443400371),(934,12507189738243388162054),(935,129205167055002),(936,2842967),(937,102265117949976),(939,2515308503280075497729613917339700),(942,38689205310399632647012378),(943,15637807273),(944,6510313552),(946,3514715),(948,576522881220673615),(949,130307833077937),(951,70375724220472),(953,8929215044004330766538),(954,3440768),(955,50583642390587),(957,1090000867430719627),(960,139104530170069),(961,134706416525492),(962,1085463729074946190),(963,43434467778598),(965,4868055632764935815341953088061480),(967,8855364980475297538140),(968,2973999),(970,3481963),(975,932356186829086859),(976,1035924132972314758),(977,70374650470470),(979,8634112112689783701551),(980,1139544862251368600),(981,896312544523829383),(982,14942313108601580388418),(983,114363102478471),(984,9335137975472408092825),(985,1080977169931051089),(986,287236849347309189185243791398),(987,4722888953758908874808),(990,1585329197751664657),(991,1048590),(992,114363102478407),(994,26391433494542),(995,76171219020333936612565192),(996,3758505998),(997,68727194976312),(999,19193618461),(1000,47832514314266),(1001,1026919683100868776),(1003,120960977551507),(1004,8634058125577939419334),(1005,8590393394),(1006,13872528067960540389415),(1007,8590344217),(1008,1693417239149863000),(1009,19193929742),(1010,206715971444761),(1011,4722848418613416312911),(1012,3473536),(1013,576514084724998173),(1014,1008923428546789520),(1018,259998541189180248672323338274),(1019,120411087610010),(1036,5608467799828595417175),(1052,73753109108664451861070002),(1058,70376529526840),(1067,70730204160228680669446282),(1068,19193880635),(1070,837749804301860922),(1072,1053937981860438171),(1074,3408000),(1076,963869287847886934),(1078,981864992377716826),(1080,1139543212648317098),(1082,3506304),(1084,116011027546259),(1086,563012083009585200),(1088,9298244509318241714380),(1090,576524529816977433),(1092,1135006073687965820),(1093,9298244509318241714379),(1095,133603213615274),(1096,133603213394067),(1098,932341891634348177),(1100,13356040359),(1101,576493191252230170),(1102,128108541042822),(1103,1040428282691272873),(1106,12550750355),(1110,1048602),(1129,86447125308448151752818735),(1183,70375254458448),(1194,8264925050529462878257),(1195,14161502355),(1196,170432020308006),(1197,1026942225639678146),(1198,113813011112078),(1199,1360113478899417105),(1200,563012083009781840),(1201,3383583),(1202,463898252564316174),(1203,1035951067181686880),(1204,1035951069798907993),(1205,4722884455657577693222),(1206,783720353071489158),(1207,13577366650333038387277),(1208,1058460275534569670),(1209,3449209),(1210,968388282986668167),(1211,576524531696156754),(1212,1008908577555570715),(1213,38689869415704834284912727),(1214,522470888995160120),(1215,63779258556504),(1216,1585337444088873040),(1217,24181431311148993462222862),(1218,1035947773545725979),(1219,1135026965348057115),(1220,576529479565672540),(1221,76472970792326687394119834),(1222,1288149350664855566),(1223,68727195009084),(1224,67133518563449852033142546417290903586),(1225,120410617782426),(1226,6510280784),(1227,1292603468309790800),(1228,9298240005716868702286),(1229,563012083009732650),(1230,134706416214162),(1231,576487143736950822),(1232,8855473062466563088465),(1233,594245071879327059109264850984),(1234,576517380373864462),(1235,3481959),(1236,576493741612023834),(1237,576514084523606042),(1238,216198623455821838),(1239,1855553423006302264),(1240,576522881623326776),(1241,1058466873409683663),(1242,4722929496602325114972),(1243,15839617219),(1244,1053943479552794762),(1245,12322861933837510909966),(1246,16174620729),(1247,1058448728514674830),(1248,1360143715536330794),(1249,12550619179),(1250,986406529451647123),(1251,1085496717980688557),(1252,157244793782331),(1253,1288149352678817839),(1254,626470808782878213465190285513),(1255,157236270161934),(1256,1085481323139809415),(1257,11142315338119512449038),(1258,8965991420966902775942),(1259,1013423728900579470),(1260,123709420126224),(1261,1288155949748682854),(1262,72846340956976084891861126),(1263,576529478290440221),(1264,8458081755156015649691427482067026),(1265,139104596893867),(1266,1139543212648366288),(1267,103372086837123639960862807),(1268,123705258901528),(1269,1139543212648317130),(1270,96218677321870),(1271,492747810991224017340240771176099479879714),(1272,963850593868234838),(1273,1026919682631098536),(1274,3514721),(1275,3481935),(1276,873796744135131270),(1277,3514703),(1278,2744623),(1279,3449143),(1280,4243161012349989756942),(1281,8590680123),(1282,3416379),(1283,2580767),(1284,1134987379708313724),(1285,1008886590141939808),(1286,68917073748282960456048834),(1287,1040449725382910154),(1288,19193782319),(1289,9335079445721964413122),(1290,1139531116141191322),(1293,107214867234971),(1294,14765744323),(1295,3383607),(1296,576524530957615142),(1298,23018799154),(1300,16980418780),(1301,3449175),(1302,2810143),(1303,48384350666778),(1304,3383639),(1305,5132046386344455527119172654465218),(1306,1085485721589465289),(1307,8412701700842472407194),(1308,68916815340722098231640220),(1310,2028448957264014187361744988487686),(1311,117658147283078),(1312,68916852324294334302339214),(1314,3547439),(1315,247607957310045204831870730246),(1316,7896134253454807318542),(1317,9335079443522806939842),(1318,98412129615898),(1320,3416445),(1321,14315123807345938333762),(1322,1139513522478481561),(1323,2072805),(1324,842274846687830140),(1325,981887535050621074),(1327,1058448728581857446),(1328,16174743727),(1329,9335119933581074186256),(1330,12549775387),(1331,1139534415481421978),(1333,3416411),(1334,27489535729678),(1335,968388282987126926),(1336,9298172437973059895374),(1337,9335137992517120303182),(1338,2744607),(1340,7674777888649368436870),(1341,1035945575462789254),(1343,48384350666766),(1344,157236270391325),(1349,1612350795918393382),(1350,102816082509963),(1351,4624869764775942602002249773301894),(1352,16617114724944771795730637837180223498),(1353,16980344941),(1354,8634085096041432768608),(1355,1053945129088696492),(1356,1085497268072218825),(1357,1044962122311188519),(1358,1008926173768187931),(1359,126458870636646),(1360,932347939015483531),(1361,1085497268004847784),(1362,1035930179346415643),(1363,16107962497),(1364,132505715417264),(1365,3481969),(1366,132503299317935),(1367,10589007621191241433136),(1368,1089970077414260850),(1369,1135030266030686301),(1370,1135039063399211180),(1371,8670987639222433071242),(1373,71032804631087402815512770),(1374,1040445877024571527),(1375,12416557208),(1376,132506722107441),(1378,3449203),(1379,1630414672786972770),(1380,8892375592454631850127),(1381,1711436585595797564),(1383,3383667),(1384,132502963200105),(1385,76171219020309195453202601),(1387,1035947767102824487),(1388,1053937981860438159),(1389,130305953980587),(1390,1507377),(1392,12550750259),(1393,12549775403),(1395,968387732895285383),(1398,113812742193233),(1400,15637995688),(1401,1135037413930401964),(1402,7651246166),(1403,9298140877039728304144),(1404,102816753819802),(1406,132506990739631),(1408,2066260542078180442126),(1409,13872528067409711112248),(1410,8892357587952331268290),(1411,981870491076804751),(1412,1080983767806246939),(1413,3948017612972643033102),(1414,1666400589322141746),(1415,20804059161),(1416,3416435),(1417,1135040161366581334),(1418,15436791923),(1419,9298240006265349996719),(1420,20334198798),(1421,8633913992245169733770),(1423,132506722107567),(1424,1666400589322010674),(1425,28253143065),(1426,576517932746850329),(1427,14698438810),(1428,1058470171944542378),(1429,11437990227680877609016),(1430,963865985420017703),(1431,16174743721),(1432,14020088509751603503133),(1433,129207784136843),(1434,1058466322848465038),(1435,235851351302158),(1436,96216797241383),(1437,1058448728581857422),(1438,16980344949),(1439,61149599567608196705190763348494131248),(1440,119857237680263),(1441,1139543212648316971),(1442,117657945423929),(1444,1666395090623021115),(1446,594278926635913260167079264398),(1447,76472970792326687528386754),(1448,139102986346675),(1449,13651113095329869389883),(1450,1135020363647705166),(1452,1085491220020134095),(1453,120960976576539),(1454,16979501149),(1455,990912328639144083),(1457,1058466323049865370),(1458,1693481561586597944),(1459,13577871088677286715472),(1465,3449191),(1467,8412728729038447247554),(1468,8590647322),(1469,7969961829222340280455),(1470,76473450479740094625972418),(1472,139104060383445),(1473,8892393619499203035336),(1474,8412728726839155589314),(1475,225206372802052134),(1476,810742502202146832),(1477,8928926761944420720733),(1479,16617155297193130492035750076149219334),(1480,1666430276136091730),(1481,13872528067959399579673),(1483,1103507265045233832),(1484,2535581007851665260734022372622370),(1485,1058466322915647686),(1486,1878064824006098994),(1487,139104597319899),(1488,130307229155533),(1490,19193847834),(1491,2842911),(1494,12550815787),(1495,132506990731433),(1496,70730278001252019864174786),(1498,13208337187767973437487),(1499,8670992143371883397274),(1502,1396179110363332646),(1504,132502963167313),(1505,12765628834750780792861),(1506,76171219020335037466517712),(1507,134702725243050),(1509,13356284967165677625418),(1510,133053457793194),(1511,1612350795918622790),(1512,16174743725),(1514,13577312604388730871887),(1515,1657386792527913008),(1516,139104396075228),(1518,139102919499930),(1524,8929305058264664907793),(1526,76171182131347190535807180),(1530,1080994218401956011),(1531,466993),(1532,3514711),(1533,8892389113150192607367),(1535,1089992620221554834),(1537,1035951066040360999),(1538,1441849),(1539,9335151504965538218178),(1541,47834258939918),(1542,13208332681419566997542),(1543,133603213615258),(1544,70374045990929),(1545,2271889873848535090615370251567138),(1546,9298244509316563935374),(1547,1414199006430928938),(1548,626467483757213892971438072002),(1549,1049465171377447046),(1550,113813011087375),(1551,13651113095330943262770),(1552,9298240006267967209642),(1553,113259361722383),(1555,73753441181594520896553131),(1558,1558314196654506013),(1559,1085496718249033901),(1560,16980475997),(1563,916177787583101432530488442964),(1564,129205167038618),(1565,222108463186019),(1566,12322906976431257542726),(1567,1080962878159519856),(1568,13873608931871713525801),(1569,8486515704233438339277),(1570,139104463184045),(1571,129205704016046),(1572,132506990485703),(1573,132506990485680),(1574,132506722107537),(1575,8590581807),(1576,139104395952333),(1577,599233709255209296722970951818),(1578,599233709292125307270466224332),(1579,1085482423054205080),(1581,927843788289327131),(1582,1080966175620202523),(1583,626470506330048875623198916802),(1584,16979435613),(1585,20805214246),(1588,13577366650333306880080),(1589,139104463233197),(1590,114363101438023),(1593,16175112400),(1594,12322934001327489499150),(1595,1089968428347703312),(1596,170436853055526),(1597,1026919682966675591),(1598,873801143859667114),(1599,139104597401773),(1601,873801143859667117),(1602,139104463192244),(1603,120410080764051),(1604,1058470171206344843),(1605,101716571013289),(1606,1139543758712709291),(1607,1139543212312354989),(1608,102816753819818),(1609,1134992874514653275),(1611,11812577432),(1612,702645111263797276),(1613,981868288160776281),(1614,72846340947976033335263408),(1615,1139543212648366256),(1616,126456253702278),(1617,13208386729564038815791),(1619,71637267540893617756922050),(1620,1089973926577258642),(1621,1135026963334570077),(1622,1135040160829710414),(1623,1135040156668960784),(1624,1139544862251368620),(1625,76473561182699992212930731),(1626,1058470170803527855),(1627,73753441168072177142481074),(1629,1139542662825058485),(1630,623994626140594960057253593254),(1631,128653128974364),(1632,792729753027223687),(1633,1053944579802652841),(1634,47832514314254),(1635,132506990485677),(1636,70729060363004822636822699),(1637,123155570753564),(1638,72846193360509896266252482),(1639,139104597450987),(1640,2810159),(1641,916151800327122249307646722098),(1642,4722803382066648162318),(1643,990912328639144093),(1644,131957033476281),(1645,13355929156955920621615),(1646,1058466322915647630),(1647,16913268865),(1648,131957033410728),(1649,123159664853081),(1650,12349464749),(1651,96768768655499),(1652,123709554401361),(1653,1139544862251368629),(1654,1085491219280551951),(1655,128104850071694),(1656,4746653365566915461945481910894726),(1657,9298167934925336166493),(1658,1103511113872875695),(1659,1080963428250927248),(1660,9335137989217176010933),(1661,188022394642514),(1662,19193847822),(1663,8634067138824709456076),(1664,128657693171867),(1665,102265051635847),(1666,120406858768467),(1667,13208386729564038815782),(1668,71032804604059206437519502),(1669,76171181775491893016797263),(1670,8744810635517526139046),(1671,76171219020333934464827560),(1672,927843781712404495),(1673,96768767614991),(1674,1288072928096919569),(1675,16175112368),(1676,7158129430351393734795),(1677,1135033558256984169),(1678,1058466322848489614),(1679,1089997561312190569),(1680,1026919682966675598),(1681,129666223386726832070721624),(1682,13355924648408021327914),(1683,1035945026109628550),(1685,7895855029178331422735),(1686,139104060448987),(1687,1139543212648308955),(1688,8855450562615200546984),(1690,9298248983227028275317),(1691,1062978719843836079),(1692,124806650757288),(1693,1135040163111411824),(1694,12349464745),(1697,13872528067961144795192),(1698,1058452577610760367),(1699,990912328102273181),(1700,1085463728873414798),(1701,1540294300586926105),(1702,76473413581751094210814104),(1703,9335137998015349260457),(1704,995407130629849244),(1705,9298240006267967250602),(1706,120410617364555),(1707,1085497267669557417),(1708,1058472918575866025),(1709,66195846802871445708161179),(1710,71032878391039350506381512),(1711,170432020308024),(1712,127003794259992),(1715,837755302261776400),(1716,1035941169227751463),(1717,119857236893723),(1719,8486484121854260568154),(1720,72542412068313880431288347),(1721,8929151952371149299727),(1723,1008905284121591904),(1725,579425458483167335003517681831),(1726,837755298705260571),(1727,8670956114573656211590),(1728,1080957376573947955),(1729,1035926881885814886),(1730,123707540848664),(1731,128657960812568),(1733,1630433370859986986),(1734,1085495067438088337),(1735,1139543212648358057),(1738,777516413555760094553181634604),(1739,1008919572671488015),(1741,606663768154312136763654136002),(1742,109412398870107956040917039),(1743,1103501220080320664),(1745,792729753027199111),(1746,927825092632322126),(1747,157234122432526),(1748,139102986346672),(1749,122408351372412926619615298),(1750,1010193227901060127682560852034),(1752,123315045737123898500644930),(1753,222109000056931),(1754,1842027227001487394),(1755,931007080798429660733552377912),(1757,128108541042831),(1758,8043744245287265886283),(1759,7895859554219643871318),(1760,1914089222441812010),(1761,1026923531458674856),(1762,837748699420811279),(1763,1058466873409659027),(1764,247613398103517356857225478178),(1765,64685206127247668836089942),(1766,1058466322915647623),(1767,1134990677303369817),(1769,1085497267669303441),(1770,8892294512816187367510),(1772,119857304256528),(1773,117658012614742),(1774,1693417239149862968),(1775,7896039728446342111318),(1776,9298086840441269624910),(1777,68917073743777711762563266),(1778,1067478468093370536),(1779,8892393606851329228952),(1780,113260234137615),(1781,71032730817082911062605962),(1782,126454374121488),(1783,4243161012903638065169),(1784,76473450479738993033724076),(1785,9335142492817742848157),(1786,8929151952371149709393),(1788,1053939631262097546),(1789,1135039612953878697),(1790,8855504605810728960144),(1791,981886977240703003),(1792,981886983817609243),(1797,581900130890490747562029564038),(1798,8855139796093801996316),(1799,1008892634636607503),(1800,684626314170916880),(1801,139103322202221),(1802,86447494243329625943932975),(1803,13577366650333239762992),(1804,1008923976758140986),(1807,8855473062466562695215),(1809,76170370064718250629636177),(1810,7674777890848593273003),(1811,10552618553244786483226),(1812,10552618597779973734479),(1813,2329668603827925542803029412029136331589442111276283396130),(1814,9335115476168519254210),(1815,8265105214309727010905),(1816,1080987070233444441),(1817,8633913992243559088167),(1819,76171182131347190535807123),(1821,1139531116342124698),(1823,203417369329699),(1825,72846414743955678869184710),(1826,72846193301955953345216706),(1828,109412029908202684592807978),(1830,70125999567891541779857544),(1832,9335110970919221895375),(1853,13960339651),(1855,9335142496116613521581),(1856,5132046386344455527119172654457026),(1857,21139505166),(1859,990912328974688403),(1865,129758144315435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577913 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d250bcb3710e9 0x61c3e24a198eca 0x289e0a788529447 0x117251dc21d007d) (w 0x289467d4a4397f2 0x293e10f803e944b 0xd3a516ca2d08bd 0x20ea52ec02f004e)) (q (w 0x22bc45588b71616 0x35a44fb83a894d3 0x29de0a086310d9e 0x29f610e802d032d) (w 0x38a541c097043d 0x12b21f6c3ed0bee 0x872542c6cb14d6 0x1762543c21b1b76))) (q (q (w 0x23a447d88eb0812 0x4f442c8d7c8bb3 0x35a41ae87a69513 0x24123d3c63114ee) (w 0x1dc4004a779446 0x2b0e03c81409573 0x502566c0770281 0x72c0fe4ad58da6)) (q (w 0x11fc242872c95bf 0x14a41c585f2890b 0xe2e1e9876d0f4a 0xeaa572c0850755) (w 0x3f40a04a7594ea 0x23e2574c07701fb 0x2cc51e43b98772 0x2ac51e4aeb8866)))) (q (q (q (w 0x1a9409e443f887e 0x3a4055813c947b 0x21d44fa85228157 0x2ac2577c68b08ea) (w 0x4fa57dc29b0532 0x1b4c3404aff81e6 0xa2258ec13f1617 0x1c8c1054b378da2)) (q (w 0x1b4410647238752 0x2d2e5288864968f 0x1d625abc00b1a31 0x70c44d4ad595aa) (w 0x257e116895e96c3 0x59a5b4c1ed0d39 0xefa5b5c7110122 0x7543d0485790ae))) (q (q (w 0x2dbe24e8ba096db 0x2dc62e784611c59 0xdda5bacba70961 0x334422f4377871e) (w 0xa444c834e96ff 0x177c3a2434f832e 0x340038a8e8bbf 0x1e453a8ac2801b)) (q (w 0x2a402c806e9133 0x38940ef40598776 0x1760f9805d06f6 0x2a673d8c190fb1) (w 0x86a53acc911799 0x2dd45404a7d94fa 0x88401f4a8181f6 0x2dd61a087d8951f))))) (q (q (q (q (w 0x47e0ef8065023d 0x1ed60c382570f69 0xab24fec9fd041d 0x31425c6c1f103d6) (w 0x95c5124b9589fa 0x176c2e78cfe944b 0x2ea64db88da9747 0x14d43398a991425)) (q (w 0x284c29889cc9757 0x177c1d44bb389d6 0x262c1a880f30bbf 0x4c00a498b8976) (w 0x47c0ee4015801e 0x77603b813e823f 0x22b25dccb411951 0x2a244574bbb81e6))) (q (q (w 0x26dc1ca49c99392 0xe340714a898b9e 0x8c464140e38b5a 0x16460d88590977f) (w 0x208a5e4c47b19f5 0x28f43844bd382aa 0x2f7e5fc845e97b7 0x21925a5cb4b0cd9)) (q (w 0x55c3fc4b9d973a 0x4fc1d1845e97c3 0x3ec09e44b18962 0x2424635890c97c7) (w 0x1fa25f2c6890d06 0x3a4c1054be793ee 0x2fbe1f5860297d7 0x1fa25f8cab9027d)))) (q (q (q (w 0x133429346a38d46 0x2ff62c6860497e7 0x31f2600c3c11301 0xc8a604c1cb045e) (w 0x1e543f4402f805e 0x16e43428b4a9833 0x77c1118c969697 0x12540dc80610416)) (q (w 0x93436782b3056a 0x209414987c90282 0x22b2612c893019a 0x52c4218c2981f6) (w 0x2d160a88b449857 0x125416986f5056d 0x10ac14480f30e0e 0x61c0668ab9168a))) (q (q (w 0x1a343df46f59126 0x2d1637a815711fe 0x2004116855b14ed 0x1bd637a8893168a) (w 0x33dc5e681b901f9 0x200455c822d05a6 0x33432488930bce 0x23a237ac6f5120a)) (q (w 0x3f4675808519ba 0xadc15a81b904f6 0x29c05188691776 0xb4c1118243047e) (w 0x55c47f868d0bce 0x20407a8dac8147 0x22b4192833308fe 0x243427089df0f7e)))))) (q (q (q (q (q (w 0x210c61588fd0146 0x23fc0a588250d1a 0x33437a815702a2 0x224c46188671202) (w 0x3d606182668147 0x27c2199c3d90a51 0x1a34614447f8642 0x55c0a588ff1086)) (q (w 0x19240dc8a748deb 0x3340518a7701fa 0x224c400822d1572 0x29de6468a7490cf) (w 0x376a37ac6f510cd 0x15f411686f907b2 0x5444008ab90d12 0x23fc5538526968b))) (q (q (w 0x19ec0ab84c719c6 0xf7c0388cdd17ea 0xadc5ee8a150282 0x1c2407986a513ea) (w 0x1e1c144842b11d2 0x24140c38b4510ce 0x179c48188c50c92 0x334051828d1126)) (q (w 0x11fa1efc6f511fa 0xdbc59a864f190e 0x21447483af023e 0x1efc44980cd00e2) (w 0x1bd447e8abf0d12 0x33405183df14ea 0xa6453b8a58875f 0x198c05183df075e)))) (q (q (q (w 0x27c34043af819a 0x1a14051828d013f 0x377a1efc3af121a 0x544381447f8532) (w 0xebc486814702aa 0x338c4af89d88deb 0x1bd4051828d0f96 0x19243408a451216)) (q (w 0x24343428893120a 0x192453a81b9075e 0x28c4498187120a 0x1c42051c3df019a) (w 0x31842f943af8322 0x1ef21efc3d90666 0x8e440083d90cae 0x195e14682d30446))) (q (q (w 0x27c32b873911fd 0x1fa443a8aab13ea 0x23a204fc6890146 0x27c434487111822) (w 0x229440080f300b6 0x26fc10d82390e9e 0x5fc06680a303aa 0x1a24456409f813e)) (q (w 0x1a243ed465781e6 0x183c11982d3051a 0x195c15a824d1206 0x34a37ac0cd0146) (w 0x72c381ccb104f6 0x128c26188fc8e23 0x12c59084c70802 0x24342dc85a106a2))))) (q (q (q (q (w 0x1f543ca8ac50e22 0x1a241f787e90eea 0x9340dc86f51216 0x179c32b82b5056e) (w 0x27c48380cd0146 0x18141d98578813f 0x16340c780a3843e 0x19da251c8691baa)) (q (w 0x7544384657978e 0x1ce61508c848deb 0x338c49f8bc10edd 0x9fc30c486791fe) (w 0x219c2758b9f1762 0x1e542d0835d11fa 0x1bd448388e90fd2 0x31f40dc828d0f62))) (q (q (w 0x1ce42ed85b7118a 0x6524ecc23b05a6 0x219c50aca130b16 0x2764251827f0cf2) (w 0x23143d88c6b1206 0x193c11d82d3051a 0x1ec6066809f1212 0x23142518a150e01)) (q (w 0x128e11d82d31206 0x2e7c275873f1745 0x16841ae88fd023a 0x1b2c1268349056a) (w 0x23a403c8ac30f92 0xa3437a89070946 0x231463e81b905a6 0x16dc11d81571002)))) (q (q (q (w 0x23fc16987390c9e 0x24243458be50476 0x128e3d880cd013e 0x284c27c858b1939) (w 0x1ec60d18c128deb 0x87c2bc833d005d 0xbe2c6818f17fa 0x231406685f918f9)) (q (w 0x31f2433c09f1212 0x16bc46289d98bf6 0x8ec4844a1583aa 0x28543024b45813e) (w 0x7542d78b4510ce 0x219e04f8909019a 0x28564628b4518f9 0xfbc4d74ba3819a))) (q (q (w 0x15ec530828d135f 0x2e8c0e58b45072e 0x3343418b1310ce 0x128c486809f1212) (w 0x343c0ea8a7c8947 0x2852433c17302ee 0x334251854703aa 0xc0e34583028947)) (q (w 0x14c436488ff11d2 0x28562638903118a 0x28545d1c5690bfd 0x92415a880101e6) (w 0x321422782d304f6 0x173c33d86770e72 0x27c4848547019a 0xa4c4224a158d3e))))))) (q (q (q (q (q (q (w 0x27c5d189089763 0x1b4c5f84ba38d3e 0x92458986110f76 0xacc16980f3049a) (w 0x24242d38a75056e 0x128c449890b013e 0x33450a85470a6e 0x338c149897c97cb)) (q (w 0x13844218147104a 0x88c5f5497d91fe 0xea42bd83510c02 0x1f0c52289fb0cb6) (w 0xa4c1f7868110ea 0x23a4412880100f6 0xf041f3815507f2 0x304e0798bf097d7))) (q (q (w 0x18441268c29856a 0x20943698acf02a2 0x14a429687790eda 0x1a0c5f588ff12fa) (w 0xf04486890b1626 0x128c4498be51746 0x151c04f89090a6e 0x332296c0cd142a)) (q (w 0x29546714825979a 0x24324bec2d318d6 0x24fc124897d1b7e 0x3341fc88ff064a) (w 0x28561e0809f1212 0x46c15a836d0985 0x133427088fd1086 0x23fc3f68325098e)))) (q (q (q (w 0x304c260436d8782 0x196c1148588959f 0x2c4c14982750416 0x1d6c2da848b0372) (w 0x1c9c17489070f1a 0x2b3c47e835306ba 0x147c5828531085e 0x2314480890d06da)) (q (w 0x1f0c48489031186 0x1a043698a4507de 0xeac19683a906a2 0x21d44fd880100f6) (w 0x241a1a9c8e90782 0x14c45448acf1b7a 0xd44474890307e6 0xc942fd8c3086db))) (q (q (w 0xd4c1b688ff12fa 0xea434086d31212 0x21d44fd880100f6 0x24121a9c8e90782) (w 0x9d4107836d9536 0x241c2da83ed0372 0x14c456788fd06ba 0xd44474880100f6)) (q (w 0x23fc1a9893e87db 0xea41d582fd07da 0x27ec50a880100f6 0x1a0443a8a450da6) (w 0x27c48480cd11d2 0xf0429684a31126 0x240c6098a3686a7 0xe543b5897c87db))))) (q (q (q (q (w 0x2314266890d1512 0xf9c47f83e31206 0x5dc0fa88248917 0x1384421813500da) (w 0x2f7425f890d0892 0x122c47e83ed1826 0xc9449f86d3098e 0x128c44980cd0d02)) (q (w 0x231448186c90782 0xf9c47f83eb07c6 0x1b604f890906a6 0x88c105807b0231) (w 0x21c40a181b90233 0x224c296809f1212 0xa346db41358946 0x18141a9c57b05a6))) (q (q (w 0xfbc3e1811907db 0x24240dc8681148a 0x1a045228135013e 0x1b447484a31126) (w 0xd4e2fc83528893 0xbf410689a506d9 0x3134695436d875a 0xd4c302822306da)) (q (w 0x11242da85af06a2 0x1f0c52289fb026a 0x24241f7868110ea 0x23a4036852d013e) (w 0x2fc209ac4a31126 0x6f412c8b210166 0x9a41068181030a 0x464400886900f6)))) (q (q (q (w 0x88c1208249048a 0x27c48488c31202 0x1a043698a451216 0x128c4498775158a) (w 0x27c484890d07da 0xfbc3e1890700da 0xa721a9c8e9026a 0x295453a81b51992)) (q (w 0xdb6635860505a6 0xfb60dc8c13056d 0xd4c1b682490232 0x1b404f8909019a) (w 0x4d434086d3148a 0x466251889311d2 0x4d615b88a51b95 0x222c1dd87af15b2))) (q (q (w 0x7e408c84a3019a 0x27c48486050bfe 0xef21a9c59700da 0x4d2224c579042a) (w 0xc541908cf900ba 0x914434864f0892 0x18140fc852d118a 0x24242ff85db019a)) (q (w 0x4642cb8353013e 0x3b41dd405d80da 0xc844f888a50b52 0x724644864f0892) (w 0x14b4066805d120e 0x242430285ff0232 0x26ba02ec06d013e 0xb4c146857b1626)))))) (q (q (q (q (q (w 0x173c1b6405d80ba 0x2424066860300ba 0x17603684a3013e 0x502036c63f0ced) (w 0x92434086d31572 0x2424251889300ba 0x173c430405d813e 0x3b61508c9115f2)) (q (w 0x2ae46128b4315d1 0xb4c0ab82231002 0x128c449815501da 0x1a2c47f8c6b0a5a) (w 0x24240668683121a 0x32a208cc05d013e 0x77c169800b00c2 0x21a45e685cf048a))) (q (q (w 0x24346358119190a 0x334251805d0d06 0x309202ec09f1212 0x224c14d81571572) (w 0x91416981b5193e 0x1f8a08cc09f1212 0x1a2c4c087790da6 0x4d603888ff19c6)) (q (w 0x4d464e85310f01 0x231410f86050782 0x6a40da829b1206 0x211209ac24505a6) (w 0x338c34583cf16ba 0xa6c09a811911fe 0x21a412282d3051a 0x46604f890900ba)))) (q (q (q (w 0x177412086491545 0x27c484805d02e2 0x32dc1308428826b 0x19e403085cf03be) (w 0x18ec15982b50cee 0x231409a811904be 0x33402e809f1212 0x4d61ae86a28233)) (q (w 0xa141268bad04e9 0x83a1a9c18713fe 0xd4c37986cd07da 0x1dc3248905030e) (w 0x5445df88011126 0x1a0c02e88c508fe 0x27c4848119121a 0x2cb21a9c28d019a))) (q (q (w 0x1924433436d8c12 0x2be4079842b06da 0xb4c1468353053a 0x27c484811900ba) (w 0x267a1a9c75f019a 0x6e457a836d830e 0x904434825f0566 0x1a0c02e860907db)) (q (w 0x27c4848119121a 0xd4c0d88223019a 0x11fe11d803e8853 0x27c48483530852) (w 0x182412283ec86a7 0x464486868300ba 0x88c066809f1212 0xa121f6cb451126))))) (q (q (q (q (w 0x61c340870b180a 0x464486824d0d06 0x1a0c340442987da 0x23a2245c119121a) (w 0x27c48481c91422 0x122c3698c2906a6 0xd441d4448b819a 0x14b603d89a48947)) (q (w 0x182457a84290915 0x16cc63e442980ba 0x4641a987130917 0x27c48483ed118a) (w 0x162606684291126 0x16ce10e8b57012d 0xe4c4ea86230e2d 0x87401685890b66))) (q (q (w 0xd4c24581d50436 0x2424462805d0232 0x10a444983ed013e 0x33544214589819a) (w 0x1ad415d811311fa 0xec44ea89f111fe 0x24343418aa1032a 0xb403886050782)) (q (w 0x122c0ea821b043a 0x231402e811906a6 0x224c1f6809f1212 0x1762c480cd0852) (w 0x37204fc29914c1 0x33653c869f1682 0x23206ec2ef16e9 0xdfc1b1408d8c9a)))) (q (q (q (w 0x11bc239872c8227 0xd4e5f387408233 0x15e21b1ca0510c9 0x33821d8c6490a8e) (w 0xfb62bc85fd19de 0x10a634384e10649 0x193a237c4c70191 0x393450944738c76)) (q (w 0xc143d1448b8a62 0x17f631689888b13 0x28ba389c3f316ed 0x4ac23d84eb1612) (w 0x20c40a783131212 0x4aa38bc2fd02aa 0x24dc46f87171426 0xda43fb82fa8e2f))) (q (q (w 0x24dc46f80f31612 0x28bc23289088e83 0x14d4236833f0e82 0xeec1de82fd0e2e) (w 0x53c407807911ee 0x1c5e03883c102ae 0x13ac48c8b09095d 0x16943144741898e)) (q (w 0x1d0431586751072 0xedc2af83510cbe 0x25cc4ff88f70512 0xbf4182824d14d6) (w 0x29fc3e486cb0d9a 0x11ec1498cfd0802 0x192448489431816 0x169641888df0c96)))))))) (q (q (q (q (q (q (q (w 0xb3c33d81f108dd 0x168c2cf837f0b6e 0x22840ea89490a72 0x6e40798189030e) (w 0xacc15a82890306 0x22e4363834913fe 0x94412b86cb0d9a 0xa4c3e48141049a)) (q (w 0x214449a887f11ba 0x16944a786831062 0x5540ab880f0256 0x11be1e08717029e) (w 0x29b42d48d5f1b01 0xe4407985e10526 0x14d433d84bf1cfe 0x1b3427589ff0976))) (q (q (w 0x302c0a089190802 0x250c32689091402 0xf042d2894f08de 0x20c40a788510e2e) (w 0x11be493812b02aa 0x19e425f874b0569 0x61c21545a589d6 0x175c1738c7e8e2f)) (q (w 0xb1c164869685cf 0xdc0c480248baf 0x1d061c182ce804b 0x168a3a5ccbb01a5) (w 0x43445c475b9832 0x51c414478d9232 0x2eec15a824d0fbe 0x286425747af8d06)))) (q (q (q (w 0x24ac66f87af1566 0x34041bd83910cf6 0x243c1a880f300c6 0x1fa43ca8bca8f5f) (w 0x2e0c4958cdf06d6 0xe3c1c683910cf6 0xd44490837b05de 0xdee3d789250c92)) (q (w 0x1ebc1bd8065056d 0xe3630d82b486f7 0x2a8c66f86910d45 0x6e40f981f713c6) (w 0x1a8e492864902e2 0x225c0c382630d01 0x12dc33c8c0919be 0x93430d86a3056e))) (q (q (w 0x19244918351119a 0xa3438b437b86f6 0x3cc0e586df112e 0x248c1bd82b50566) (w 0x11e46e4437b8c92 0x18ac4bf865b08e2 0x168434885bb0cee 0xfbc3f487c30f2a)) (q (w 0x2a8c4938aa712ce 0x5c40dc81f303ee 0x247c43788cb03ca 0x1924491864b11fe) (w 0x3e445646a3924a 0x9044238aa70e2f 0xa4c41482d3028e 0x13cc34847af851a))))) (q (q (q (q (w 0x249c4b38bd70cb6 0xdb2279c6491246 0x13cc2a188970386 0x1e943d7822303f2) (w 0x192449183ef0f86 0x29f4595436d924a 0x5c4340870b06da 0x22c43d783510d46)) (q (w 0x2a8a1b6c6491246 0x337c55385dd0482 0xdb4279c64902e2 0x5fc145436d86f6) (w 0xaf4385803f0436 0x2a9a15ec2570d02 0x24921bdccdf18d6 0x2f34458837b057a))) (q (q (w 0xaf61b6892902ee 0xb1442386a105a5 0x32122a1c17102ee 0x225c0e185a10b6e) (w 0x1e545de817f0436 0x1ebc34087e90e16 0x22c415e85431256 0x24a41a88177179a)) (q (w 0xaf61b6837b124a 0x15ec32d828d1371 0x1e542d0836b0c02 0x24941f787e90f86) (w 0xd8c154436b8372 0x2b7c45882570a86 0x278c495862d06d6 0x1940fb81f50c86)))) (q (q (q (w 0x5dc1bd82bd0372 0x7d61b6892906a2 0x22c43d782570fb5 0xdec49482bd979a) (w 0x5dc1b681f503e6 0x24ac5888b0c83eb 0x9341bd8c8510ca 0xd8e30481770566)) (q (w 0xd2466d82410d21 0xdec32188650cee 0x7cc1b188b102ee 0x7e6492860903f2) (w 0x1c3417e83bf11d9 0x61c4d380710ace 0x248c47f87e9134a 0x24a4324864b09e6))) (q (q (w 0x7e611181f503f2 0xaf60bb86090579 0x166c5eb8241124d 0x24a432489231382) (w 0x1fa45558495057a 0x225c0fc81f30446 0x13cc1bd41f9924a 0x357a0fcc22f03f2)) (q (w 0x1c2c16982bd851a 0x18240fc837b0d02 0xdb60bb8bcc86c7 0xd8c45885438c12) (w 0x5c5c78cfa8c87 0x93412c82b50c5e 0x27845908ab309a2 0x243c204835906c2)))))) (q (q (q (q (q (w 0x18b448f886f1196 0xad2317cb111256 0x321c133870d9776 0x193447f836b0c5e) (w 0x24ac3168865124a 0x21d45fc8609190a 0x14e4348859e86d7 0xd241b589231546)) (q (w 0x7dc0e58c8510ca 0xdec32181b9039e 0x5dc30483631162 0x7e40fa892502e2) (w 0x25540a88828839f 0x225c0c3899f164a 0x305c0c1816a86c7 0x26c4502870b0f5a))) (q (q (w 0x2194340896106fe 0x72c45886a30f5e 0x232c0f281b906c6 0x23fc279891f10de) (w 0x259c49289230c96 0x7960e789290c92 0x2ed454587c111d9 0x1fa44b089a70782)) (q (w 0x79453e8897030e 0x13cc0fc81f502e2 0x2494491864b11fe 0x73c494864912ce) (w 0x17bc2cd820e83cb 0xedc1df83c100e2 0x158c54588ed05fa 0x2aac24a89a7176a)))) (q (q (q (w 0xd8e44b81870fd2 0x18ac45887af135d 0xd8c53e89e30396 0x5c44b381e51256) (w 0x23fc27981f903ea 0x24a432489230c96 0xa120f2c925039e 0x7d6159824d0c0e)) (q (w 0x7d445887af0511 0x225c0c386810e16 0x249c55181f714fa 0x1924279892303ca) (w 0x7e40b881cf1252 0x79612b889a839f 0x1fba0fac31b0af1 0x281c15541f98526))) (q (q (w 0xf60d0803c8637 0x1ccc33b85a70565 0x68632486170c46 0xd8e03b822d1349) (w 0x273a1b5c1551251 0x52c429437b9616 0x4be1b7812e86ff 0x26b22cdc1b91305)) (q (w 0x347c2fa460780ee 0x188e05f8b068c2f 0x3fa317ca2d19f9 0x8c43e940ff92b6) (w 0x1a8e2e78ba88c87 0x33ea3d6ca951245 0x1dd451583cf1a0a 0x1fde05c88028f5f))))) (q (q (q (q (w 0x249a23bc477124d 0x202a3d9c7b307a2 0x1a2c3db482595d2 0x24941ae85de8f6f) (w 0x1a2c45845df91da 0x27ca28dc51b10c3 0xec2433c1a915f2 0x163444f85790b4e)) (q (w 0x215a445cbaf031e 0x4cc6a840338066 0x224e15982b716a2 0x25741dd876b0729) (w 0x19ec1c88bf4912f 0x9ec15a88971a02 0x754658821f1a42 0xb841df48979812))) (q (q (w 0xc6c3e7489f85be 0x228603b87be8637 0x2222474c689187d 0x384455c48fd8d06) (w 0x1a0c4a9490180ee 0x24363458804920b 0x31ca303c0f90c0d 0x100422c495587ce)) (q (w 0x10ee21d8c9c88b3 0x259e5fa836d0bc1 0x18124bec4750a4d 0x1b2430249a5847a) (w 0x27862ab8de4935f 0x2d5a374c6870dd1 0x1a341994a01801e 0x28563438bf28667)))) (q (q (q (w 0xe2a06ec34701b9 0x345c07f438b8d1a 0x28666398bc481ff 0xc9a516cc731705) (w 0x295c1ca43279cf6 0x2ee1f380ba872b 0x1ec2006c17d0019 0x5dc076417d8a9a)) (q (w 0x1ec634289b481db 0x2baa4dac68713bd 0x8dc01749df85b6 0x101616d8404805f) (w 0x2cfa536c5591755 0x7543884a958d16 0x262e525898a8e23 0x17f24d8c6891361))) (q (q (w 0x3c09745fd8d06 0x1da63468768825f 0x29da1eec2ed07b9 0x1a2c2074a7782ee) (w 0xa6c14c8006881f 0x2a6e0a88812800f 0x18ba1c6c38d0c51 0x368a550c30500f2)) (q (w 0xb943144ab98126 0x15f45924acf996e 0x19e40d080c095b3 0x11d43db40c1856a) (w 0x1b7e55f86de95bf 0x2bae2d08791041d 0x2a8a583c0f916f1 0x1a242374b0d83ee))))))) (q (q (q (q (q (q (w 0x2c4e3448c5c88df 0x2472595c689101d 0x1a0c4094b2d8d06 0x2d0e03c8b88967f) (w 0x370a45ec6831179 0x1a244284b4594ae 0x2dd66b58dfe96af 0x1f4a5bcc6891171)) (q (w 0x2e9c09f4b8396a2 0x1f7c41444ad895a 0x3c40a880429713 0x23ac08688aa8087) (w 0x7360e68a7c971f 0x26364c68e01027d 0x2e8e002800b012d 0xa2c144826b0a81))) (q (q (w 0x19ec5b382d2974f 0x177e2ef890e96cf 0x4fc352868b10e9 0x4dc19e83fa9753) (w 0xb7c30086050bb6 0x5c452c8d3c826f 0xea463a83d087f7 0x125e24b83a887a3)) (q (w 0x265c09f4bab8b3a 0x2eb626688fa932f 0x20125dec08511ed 0x2eb44754bbf9586) (w 0x190e11b864291d7 0x26625b5cb6b0441 0x2eb62fa85f1079a 0x2f162608bff0989)))) (q (q (q (w 0x2f2e2d689e10b69 0x12042448295052d 0xa5e17e8564852b 0x1c24521c2fd1485) (w 0x16ac10883ec97bb 0x112c4ad84d297cb 0x256e1e688b889a7 0x149c4c083c71b61)) (q (w 0x1b2402f8a3497d7 0x187c66b405f8626 0x2fc6326805c8c3f 0x10244424bf38812) (w 0x2ffe0ab880a97eb 0x304e32586450ced 0x31a260bc35d0751 0x188c1594c198b72))) (q (q (w 0x35ac7004623856e 0x2a16542813c984b 0x1e428c846f1159 0x30ae2e488749853) (w 0x2cac3fc8a031005 0x2ff2614cc2b1852 0x2cf45a94c2b848a 0x2d0415b4b3d9622)) (q (w 0x30c603c813a96a7 0x1ae2619c1a905a5 0xec067830f0db6 0x3a4075843704de) (w 0x302c36680b50d7e 0x3aa137c47b0282 0x9bc366801d0d7e 0xa4c23d87c90282))))) (q (q (q (q (w 0xc36186856084df 0xc2e18581890acd 0x102405c875102a5 0x1b6e149881482a7) (w 0x75417282e10b69 0x22b453287da8ea3 0x13ac55d853494cb 0x2e142328970986b)) (q (w 0x287c0508cfa88cb 0x66c2b140a19462 0x140c3c04971834a 0x1a1e34389888a07) (w 0x1e0645b85391169 0x10fa50fc1c31381 0x15142da4c4d866e 0x31664ea839298a3))) (q (q (w 0x26ca630ca8913c9 0x342420e8d0309e2 0x1f1c1dd44f185e2 0x200c25a88129367) (w 0x254c70b894a896b 0x1dc4074c65928a 0x21d449f8d2298cf 0x1fbc22d880498d3)) (q (w 0x23fa637c8011006 0x201448789291bde 0x31c65fc8cfa91ff 0x43e0018091021d) (w 0x26c263ac0510a81 0x36d46a14c7f88ea 0x148c2f485fc9903 0x3832291c3ef0eda)))) (q (q (q (w 0x2da22f4c5e702a2 0x2da633685f304e6 0x171c2e1826b1321 0x36ac2f48b690b72) (w 0x19640d285851b62 0x20f441b884912fe 0x1e9436d84d90c5a 0x2b141f787d50f86)) (q (w 0x36d20d2c6890eea 0x36c46208b690b8e 0x1f540d284830a42 0x21241f787a50f86) (w 0x18b4344883d106e 0x20ec1618db4834b 0xa1a161c8371092 0x21f40f6869d04da))) (q (q (w 0x2b1461b853b1696 0x161c34087750e16 0xfbc3e1865b1a86 0x36ac529877d0e8e) (w 0x11d424185211b62 0x136426e81a50f96 0x20f441b88491926 0x211c31686630d12)) (q (w 0x170c1368990834b 0x1a2432d8d430b0e 0xb2a136c5c70c5a 0x9b413982c3053e) (w 0x171439687270e3a 0x263c2fe8ac50b8e 0x20f441b88490eea 0x1f0c31687b10d12)))))) (q (q (q (q (q (w 0x1a2423e848307de 0x106a136c1a5108e 0x69413683ef0a46 0x5543168689108e) (w 0x350c326884c834b 0x18b434483ef0f86 0x1f2c40a847b1086 0x60a0d2c1a50db6)) (q (w 0x60e34486810e16 0x274c4e084191b65 0x9d429e426d8386 0x1a5c0b586d90832) (w 0x367413682270456 0x21e452d426d8386 0xb2e2048a248587 0x17220dc1b9055d))) (q (q (w 0x349443d44d9860a 0x188a291c15d02c2 0x33943c28abf028e 0x58a29ec3970396) (w 0x1e122f4cd17013e 0x12840a381cb0c46 0x1d1e0da8a608e3b 0x128429e871d0bd2)) (q (w 0x337c5dd471d8cc6 0x1c7414e8aad056a 0x128429e8a61036a 0x5fc215453d8cc6) (w 0x1e1659288288e3b 0x2a1a3d8c10d0855 0x5842cf483d961a 0xf5c6d8484382ba)))) (q (q (q (w 0x1e1a43cc3cf132a 0x10dc07447878526 0xc5422440cb8196 0x7546a98b16886f) (w 0xebc60888f89323 0xee2512c9530d0a 0x75c55a85751822 0x5a402d80630ef6)) (q (w 0xadc63b80f3144a 0x238c6048b17114a 0x7544a789530d0a 0x1f221dcc9910d3e) (w 0x1a2c3df45758526 0x24a434587da8ef7 0x1f2403b881102ae 0x9344518293144b))) (q (q (w 0x2c3623a86e8956b 0x1dc3bd4b1795ea 0x55449481511022 0x2ad64518ab51066) (w 0xa1a592c1511065 0x4f436689ff0526 0x30de1ec899496d3 0x2044644c22d15d1)) (q (w 0x24a415981b902ae 0x253c55a87bf0d16 0x1a2c3864c939146 0x1dc40881571252) (w 0x324e55a88a31926 0xad264ac1571251 0x2ad415a4c9f8236 0x29e45d94ca59776))))) (q (q (q (q (w 0x9242988a131892 0x2f642e7814f1682 0x31ac54b8d2f16e2 0x1a2c4948905056a) (w 0x24ec55a8c93194a 0xd8402a4a7991c6 0x8945b88a471296 0x1b4410580690446)) (q (w 0x10ac24a81850302 0x1b2c3678255049e 0x4344298a2500ee 0x53c149881111a6) (w 0x220c0aa883302ae 0x238c49d893911c2 0x24a4482891b1176 0x234e53c88a30d16))) (q (q (w 0x234c512c689129d 0x246c53c88bb1406 0x228c042877a91a7 0x12545a386068ef7) (w 0x2f2255acda70d9e 0x1541ab847b0196 0xa0c57a8a4700d2 0x220c0c381850402)) (q (w 0x28ac35f86cb01f2 0x93c12a8da70d9a 0x24e455a82250452 0x3e45b4878711c2) (w 0x53c4088d7310a6 0x24a40aa883302ae 0x22ec451839d0ef6 0x33e4558420194f2)))) (q (q (q (w 0x25142c6858b18d6 0x253c0c38195120a 0x257c10782231252 0x1a040e189d30d16) (w 0xd5e03b88e31296 0x25b459485710d3d 0xf9c5fd86a919ba 0x1b442ba477b86de)) (q (w 0x2384116895f041a 0x50436784951272 0x30045cd457580ee 0x1a7c2a2857119c6) (w 0x37aa4e9c9290d16 0x1dec4e9812f825e 0x1db41ab8575129e 0x1b3c4b186d3092a))) (q (q (w 0x228c49d80770282 0x80447c8a791176 0x39e04d80e711a6 0x36a1abc68b1929) (w 0x36e3f487bf0f2a 0xd5c58587cf06fd 0x29e445d80e71022 0x9d21abcb2501cf)) (q (w 0x4bc4a581c300ee 0x228c49d89450d3e 0x80447c8a791176 0xdfe1ab881111a6) (w 0x2c5a2bac47515e9 0x3e40ee89630eda 0x5540a3892910a6 0x20cc53c88bb1146))))))))) (q (q (q (q (q (q (q (q (w 0x156c1ab881101ce 0x17e421b477b86fe 0x19ec1698cf90a8e 0x31ac5588afb17b2) (w 0x131c4a783c11856 0x11d44be87bd127e 0x24a443a8af513ea 0x156c3bd895302aa)) (q (w 0x80447c88e306fe 0x2044073883311a6 0x1a2c1b5420186ae 0x39e07388330402) (w 0xfb2100c1071159 0xebc55e83bf0b56 0x24c37f83210322 0x32d44498bcc86af))) (q (q (w 0xa8c143436b83aa 0xdfe340870b115a 0x28a1d7c23b043d 0x28e2c6818f046e) (w 0x26fa1f6c23b0a79 0x369a015c0310056 0x1c5a018c2ab140e 0xaae45d8853120a)) (q (w 0xaaa21bc3cd0851 0x2414456453d829e 0x118454445ab8cc6 0x1c5e31f86788dff) (w 0x312c3bdc3950c05 0x2984146837e9147 0x3432469c0e71352 0x6ec55882a10e3a)))) (q (q (q (w 0x24ec5308b71051a 0x24a4073823b11c6 0x254c14f8c6b0d16 0xb022d5c8d30b56) (w 0x50a0d5c1710356 0x1c7649d86ff8dfe 0x1a24149837f1351 0x55441985ab129e)) (q (w 0x1c9c2c3816a86ff 0x17d42f98339171a 0x1e941c586a70872 0xfbc340893f064a) (w 0xdfc494868b07b2 0x253c49c88e11106 0x9a463b82230b56 0x39c119822f1562))) (q (q (w 0x16ae0e5836c86ff 0x2e9a258c40b0961 0x12403a821f02fe 0x39c47087bf00e2) (w 0x2fa2469c77513fe 0x26a60738c770476 0x1961df806510ad 0x19d4396862b1901)) (q (w 0x17bc2db85bd0b76 0x23844418d1f0906 0x1e943ba89731272 0xc9421c84c707de) (w 0x16ee4a2868b127e 0x16ec2bac55b0ae9 0x16ee4a5868b127e 0x254c4b085751a3d))))) (q (q (q (q (w 0x1a2c49f894b0b76 0x5ac15f88ba8b77 0x17ac33681ed1a8a 0x238c49c88830346) (w 0x93c2e141ed81ce 0x171c1dc88bb1b2a 0x238444185f30cd2 0xfbc3d280e703fe)) (q (w 0x165c2f38865140a 0x19440f642bf92a6 0x10e41f787d5057e 0x36ac37585bb127e) (w 0x24e4345832511c2 0x93c6ca41ed92a6 0x39c0ff83b91176 0xafe4328a050b2e))) (q (q (w 0x199415f8c410d39 0x17bc2fa866903de 0x36ac6d886eb03da 0x25cc49c88e11106) (w 0xc941f787a50eea 0x254c2dd85e70d16 0x7b6345893f0906 0x24e447085cb15e9)) (q (w 0x198c2cb83ef0f4a 0x16ec0f6848308ea 0x1a2c49f83250872 0x121c0a3883283db) (w 0x323c57d82d2857f 0x7b44a780e70aea 0x1a2c49f84871066 0x10a415f885283db)))) (q (q (q (w 0x1a2c49f81ed12a6 0x253c2ba861683db 0xfbc3d280e70476 0x7b4111868b127e) (w 0x15dc545894483db 0x22541de817f05fa 0xf6447c8811011e 0xafe1e080e7079a)) (q (w 0xa3441984870edd 0x177455882d3013e 0x15ec301868b01ce 0x7b41e089a90c0a) (w 0x52c5c5863c864b 0xc944a9851f02a2 0x23e41e6894f1bea 0x1abc677432583da))) (q (q (w 0xf344a78605064a 0x21d435280e711f2 0x7b44d483c10d16 0x181415f894e864b) (w 0x23c10f83bd0ade 0x1a2c3ba8b7301ce 0xc940f689a90782 0x1814357839a857f)) (q (w 0xafc40883d9129e 0x7b41e089a9064a 0x1a2c07388750d4a 0xafe1cd860483db) (w 0x32d4016889d1591 0x2bd2192ca5f1676 0x14f4494456f8ab6 0x2c1c429457583da)))))) (q (q (q (q (q (w 0x1a240f68929029e 0x15de4a7856f1176 0x1e7c2ddc8a50e51 0x39c0ea8cb50ae2) (w 0x185c1b985ba8c2f 0x39c2bb81d506ae 0x2d445cf837686af 0xacc5e6806304f6)) (q (w 0x24a407381d50e9e 0x18e1ab857703da 0x1ca45cf850116a5 0x229402d827b16a2) (w 0x7543a782b3179a 0x26fc0f6892901ce 0x39c0318cb50ae6 0x39c2bb83b90aee))) (q (q (w 0x238c11d8d4480c7 0x29b21abc06301ce 0x2e545be8ccf0a62 0x238c49d82ab17b2) (w 0x7b4494806306ae 0x18e0f68929029e 0x3e445d81cb10cd 0x289c07980e71276)) (q (w 0x1a9467e8071043a 0xa34144842b0e12 0x24a4073817f05a6 0x62a155c56f03da) (w 0x8c01c86fd0dc6 0x1174075881104b6 0x2f2423d8157016a 0x2ac414f883304d2)))) (q (q (q (w 0x156c0ff81e115f6 0x86c0f6892900c6 0xa2451586bf19ce 0x33f436689ff050e) (w 0x15bc155821f00e2 0x2afa01cc0e705a6 0x24a4169803902aa 0x222c4a7403983da)) (q (w 0x1efc22e868905fa 0x24a40aa883308f6 0x33f43668a2b03da 0x39c155821f00e2) (w 0xa3401c40638ade 0x20ca01cc06305a6 0x7b449481550526 0x1c434487be80c7))) (q (q (w 0xe4073823b129e 0xdfc59c842a816b 0x18c01c80e701f2 0x7b4494814f10a6) (w 0x1a2453240b5816a 0x8ec4a780b51176 0xe603180e70072 0x253c43e839512a5)) (q (w 0x238c111876b0476 0x18e1e0894b01ce 0x2d645680f911a5 0x33fc47c8c311235) (w 0x19142f0844707ce 0x16ac33c8ba104fe 0x252c07382d30cf6 0xaae0f689290782))))) (q (q (q (q (w 0x1f5c2608a010241 0x4ec1d4891b06a2 0x1b3c4fb80e700f2 0x48642988bb0f9e) (w 0x48447c83e71449 0x204405a89050556 0x55c298853310a6 0x252c0f68929029e)) (q (w 0x19e2031c0630782 0x2d448280d1089a 0x53c0ab88531022 0xe4471893b01fe) (w 0x39c11d81ed1252 0x284c2f140d180c6 0x2a1c0fb80d10a6a 0x24ec11d86050c06))) (q (q (w 0x7b449480e711c6 0x3192031c0630072 0xfbc05a87a50446 0x18c4a78039120a) (w 0x22ec2d2891a81a3 0x22b407980f901f6 0x1a24090c1ed1252 0x53c408885301a2)) (q (w 0x24a4031894f02ae 0x20f4687406383da 0x2c1411d88810876 0x214a068c2f105de) (w 0x55c0a78811016a 0x319411181ed1252 0x3444a783ef0f4a 0x24a403180e70072)))) (q (q (q (w 0x2d649d88e303da 0x2d40a7812110a5 0x100a05ac1ed1252 0xc4c038890b004a) (w 0xd641db895d05fa 0x12bc47c835106c2 0x1b345428a6b1786 0x20445f180fb0d96)) (q (w 0x24a449c888302ae 0xca401c894503da 0x242c3ec89e6804b 0x28ac2368491067e) (w 0x2f8c26386cd0a6a 0x252c01c84a1004a 0x554419814f10a6 0x960f6892905de))) (q (q (w 0x13ac29a84910c9d 0x241401c80251236 0x2892012c1ed1252 0x2d4031802507e6) (w 0x14f2012c1ed1252 0x7b449480e71322 0xe4a031c0390d3e 0xef45d940b5849a)) (q (w 0xd141098341199a 0xbc40a1887113ca 0x214c3e788ba81a3 0x39c031814f06d6) (w 0xe434f81ed1252 0x1a0436985e7004a 0x234c09e40398d12 0x55c2ba8811053e))))))) (q (q (q (q (q (q (w 0x39c11d81ed1252 0x1c72031c6810da6 0x18a073c0e70476 0xe44a780e7120a) (w 0x17e45434025804a 0x18e52188748073 0x1b9c12984070c29 0xb3c3cd879d0d1e)) (q (w 0x7bc0d185eb0b9a 0x267c197804d0042 0x1a045228d07041e 0x219458887e9134e) (w 0x39e29c875b0706 0x2d64536844f0c81 0x2084232412187ce 0x2f3a0a1c8231056))) (q (q (w 0x1a243f489a70f82 0x20ac4108823024e 0x7a43fa41a3891a 0x1964336859f04e6) (w 0x10cc3e187d50f2a 0x17f44bb83ef0fd2 0x16dc31686830f96 0x205c1ee8a2d106a)) (q (w 0x14e41be882b103e 0x19ec41a41e9905a 0x68c316838f0722 0x14e40f4883112fe) (w 0x11b4416864b004a 0x208c0938b850922 0x20bc246882b1042 0x208c09381430c9a)))) (q (q (q (w 0x50e246882b1042 0x2d2a0d1c2c5131d 0x301c41a41e98c5a 0x11b44bf862b0c5a) (w 0x20c441588210922 0x1934416864b004a 0x19bc16289e883db 0x2c143268a3284a7)) (q (w 0x20ac410848d03da 0x8ec296881a8557 0x55c3f782d30446 0x50c2368845051a) (w 0x1a0c0f6864d105a 0x920a1c2ab106a 0xb3e31681ed8c96 0x50e15588350286))) (q (q (w 0x17c51a81df1aa1 0x178c0a78a2d05e2 0x28444118b5907ce 0x50c410882b1036) (w 0x20d434186810da6 0xa34530828d17a2 0x8ec64b839680bf 0xca636f8a968557)) (q (w 0x206c0c38285049a 0x17c32d857b0556 0x1a041f7870b0f86 0x20d4167882d0d06) (w 0x131c4ec853480bf 0x34dc31685b71312 0x7543258545004a 0x20d434181431042))))) (q (q (q (q (w 0x6e41a88c5086af 0x1fbc03d82750752 0x14d441183c107f2 0x27dc0a1882b0176) (w 0xf9c07140bb8fd2 0x270411186030e26 0x19ac2db85af0372 0x29143ea80bb098e)) (q (w 0x20ac2a2868107de 0x206c41a86831042 0x17c41a82cf06ae 0x131c129405f905a) (w 0x205468a87ee8177 0x2d640a781571046 0xfbc36987d50176 0x20d434181430d02))) (q (q (w 0x20d4167805f103a 0x2f9c61e405f8c9a 0x55c56187ee8177 0x20bc5e187670da6) (w 0x131c5828823139a 0x192c27588271426 0x50c6668501102a 0x38e02f88211056)) (q (w 0x88c40d80fb1359 0x118406880710372 0x390c1de85cf0b5e 0x209c40a80e30626) (w 0x333450984eb0a02 0x2084415805f160a 0x346325869f0286 0x14e41ae8a931755)))) (q (q (q (w 0x944138115105e 0xf0417a864b0d3e 0xfe43f78079105a 0x13e45ac88230a6a) (w 0x38e0a1805f01a2 0x1e407184171315 0xf0417888211056 0xfe43f78b591046)) (q (w 0x17c06884f90a6a 0xf8202fc64d0286 0x33a402540d18a72 0x1f7430840e39832) (w 0x38c41a87a90c56 0x1f544d38ac51a0e 0x1fa43ba87a50f86 0x50c417853907de))) (q (q (w 0x15f432580250d12 0x17c418864d105a 0x209c1e08c3481c7 0x8b40c38a170df2) (w 0x53c40d881500ee 0x1a24410882b06d6 0x20b42be864b0a8a 0x38c02f88310c9a)) (q (w 0x26441b1881a822b 0x151441680e3022a 0x17c41886890c9a 0x1c3a071c1570fde) (w 0x29f208ac685058a 0x79403881b913da 0x8b407c8da7007e 0x53c0ab88150fde)))))) (q (q (q (q (q (w 0x1e9436985f50446 0x192c01283ef0d02 0xf04326882d0afa 0x20c434480e3103a) (w 0x1c4537425380be 0x1b4c41a8da71426 0x20ac12b8681022a 0x205407c85350d12)) (q (w 0x94c071881d029e 0x17c41888210286 0x3044411411583da 0x20543f780f9022a) (w 0x2074344814f02ae 0x17e02f883101c6 0x173c1a28b810939 0x50e2db81c4822b))) (q (q (w 0x19da0e2c6490049 0x143c3b187950286 0x13242658a528287 0xb160e1841284a7) (w 0x95c127825504d9 0x1fa41628a450f2a 0x2d6c5ce426d8d02 0xf7a0f2c25703ca)) (q (w 0x82a1a2c7a50eda 0x77403b80f31386 0xd66344883086af 0x2d6401743618476) (w 0x19e413f8783053a 0x1a24418864f0dea 0xd841698d450a8e 0x20ac345882900be)))) (q (q (q (w 0x193401743619042 0x29dc14e80d30146 0x2e946b0402f8a8e 0x20b40178af901e6) (w 0x1b4c3ca859f0a72 0x16dc0dc86810fd2 0x351439c8a75105e 0xd84012882105a6)) (q (w 0xd8e28f81588147 0xdac31186b30441 0x4cc1b18829173e 0x75467a82b30cf2) (w 0x8cc5a282390e9e 0xd844564363845e 0x11c13d82b501e6 0x8cc5a2823b06c6))) (q (q (w 0x177a051c0a3045e 0x1b240ac811b1752 0x181464e83c1014a 0x9fc31c829d036a) (w 0x1c41698a570182 0x351463e82b101e6 0x25cc5538b9286c3 0xbbc5b743638d9a)) (q (w 0x11ec22e43738bc2 0xdcc33d848b05fa 0x31f46a6828d06c6 0xa740d986390c56) (w 0x35141b08cb104fe 0xb4c52b8c0900ba 0x3cc09f86cd1456 0x1a2458e436380e2))))) (q (q (q (q (w 0x3cc1b083631062 0x33121b0c0710c96 0x1c41b082b5049a 0x192c169805d051a) (w 0x2d1431d80c086c3 0x295c43381a90562 0xd8c1b0821e86c7 0xd861698c0918fa)) (q (w 0xb4c3318c0914b2 0x157c4b9865e86ef 0x4fc517842b0d9a 0x30403888d70c56) (w 0xd8c158821f0c92 0x240078819051a 0xb4c3318a590026 0xdde079837700ba))) (q (q (w 0xacc645888f0fa5 0x1c412687c886fb 0xd8c1bb821f056a 0xb4c1468a5706fa) (w 0xacc0798a4c86c7 0xa340b881cb0c1e 0x295c02e82d306c6 0x223c31d8cb286c7)) (q (w 0x8ec119822f168a 0x1acc5b5436386c6 0x75a1bbc75103aa 0xacc3a7805b0d66) (w 0x11b44cb405b83aa 0x249c5578ba483af 0x1ecc0788aa703ae 0x9c5a984eb02b2)))) (q (q (q (w 0xac0c889bf00e2 0x1a7c1bb805b02ce 0x229413c875106d6 0x75407981330566) (w 0x19e465885b70e9e 0x88c1b1805d0cee 0x8cc5a282d10472 0x2a9c45640278476)) (q (w 0x9ec15a802b81e6 0x8cc5a280270476 0x3c623d805c80b7 0x13ec25c807907c9) (w 0x3c401288ad1656 0x5541b980a31a5a 0x8e402e836300b6 0x3cc31f8cf50476))) (q (q (w 0x2d14013827b056a 0x227c44b405b8466 0x84402d80f194ae 0x2d140138bc70426) (w 0x296a013c23b0466 0x295c37a8b9f0026 0x1a2c1e7405b8cf2 0x144a0ebc8cd0323)) (q (w 0xfc467c88ad0d16 0x75c012805d02b2 0x131c099805b19c6 0x2be413f80f30cf2) (w 0x2964051802f155a 0x29d40ea874b0cc6 0x193c1b1802705a6 0x9e1b185ab06c6)))))))) (q (q (q (q (q (q (w 0x16e1b681771919 0x28e48c8c891005 0x1c120ebc1f3192d 0x1dc10686490d12) (w 0x22b43678b2b092a 0x19cc0fe8223027a 0x3cc01f81570f52 0x53c0918057004e)) (q (w 0x16c0eb82b7114a 0x19ec6fe8c9680af 0x55c02b812382e2 0x35441734057804e) (w 0x48c275813300ae 0x75c15b82b302ae 0x2f4202bc05b004e 0x15e0aa8057157e))) (q (q (w 0x19ec2638adf039d 0x93415981d103ee 0xa3402b805d0fa2 0x201403b8cc483fb) (w 0x93433d84c715be 0x3cc15b82b503ee 0xfc02b805d03fa 0x7f61468151004e)) (q (w 0x93415b80f30fa1 0x7f431580c113c6 0x16e146805b00ba 0x2f440f9802b056d) (w 0xae02b805b05a6 0x2a9c02dc3cf1711 0x8fc09184c719c6 0x15c01382d317a2)))) (q (q (q (w 0xac0eb82b3049a 0x5dc0b8802b053a 0x29d467b82d28057 0x2b8c3e44057979a) (w 0x202a0ebc0fd0247 0x1fbc595860b15b2 0x20b20f9cc6700ee 0x1f140eb81870526)) (q (w 0xa3414441fd83e6 0x1b34169818713fe 0x7f40a082231c3e 0x9c02e803f03e6) (w 0x6e44ff8c7883e7 0x61c0a086310d9a 0xef45ee828883fb 0x33b4611807703f2))) (q (q (w 0x61c0fe80711202 0x333c23983da85cf 0x93454b82b316e2 0x20b403b82930f92) (w 0x174173880b11ae 0xfc0f9802b14ae 0x16a0f9c157004e 0x97c060405b898e)) (q (w 0x16c33c425f8c76 0x934671864f0c36 0x193a02dc1f3154e 0x16c38642e78c36) (w 0xa2202dc1f3154e 0xf44e0436383f2 0xadc34981b90d5a 0x7f4079804900ee))))) (q (q (q (q (w 0x2bc198801d0856 0x3a4075845d19f6 0x1c2424a86c117f2 0x20a414982890e0e) (w 0x300c491886f1196 0x1740f98ce3007e 0x9bc53f401d804e 0x131c292403d80ee)) (q (w 0x181430d83c10cf2 0xb4c37f81b5152e 0x193c12f8b45048a 0x2be015802714ae) (w 0x1f94126862b0181 0x193c3858973050e 0xa4c05787790ee2 0x740f98ce300b6))) (q (q (w 0xa244de8b4484df 0x1de4327870b04be 0x61c00e802b015e 0x16c01f826f105a) (w 0x7601381f319c6 0x260202dc703152d 0xbf41d840af8d16 0xa1c3848bf908ba)) (q (w 0x7ce6a78a97049a 0x2a5c658861b0e95 0x169c031857884df 0x9bc3248a750e72) (w 0x6a40da81f3154e 0x18e12182d3051a 0x16b2137c5a91125 0xfa45c143318ad2)))) (q (q (q (w 0x22b40798a9d056a 0x9745e2436d94ae 0xac5a2825f056a 0x2a9c671836d1776) (w 0x1954283436d8056 0x19dc036838f04f6 0xdb4036c26f0cf6 0x18c5a2825f00b6)) (q (w 0x174013801d19c6 0x9be0ab814b0056 0xb4a050c0a10ed9 0x2d14137824901da) (w 0x1740ab8ce300c6 0x18e00e802b004e 0xf622d803d1005 0x9be4138def0fdd))) (q (q (w 0x9bc3458c4f0079 0xfc0948df311fe 0x156c013805d02b2 0x946718063003a) (w 0x6a40f9403d84be 0x9142c682d3051a 0x9c02e803d168a 0xf6671801d0056)) (q (w 0x333c4db81211765 0x295c08a85cf17b2 0x45600e803d0c92 0x33f2054c4eb0151) (w 0x11ec41341218da6 0x7ce22e845f0812 0x284c24580290081 0x240c940298a62)))))) (q (q (q (w 0x7cc17e83b10052 0x2a461181210eb2 0x13ac29886770bf2 0xb4c5c1827b0936) (w 0x295c02e817301da 0x2e54012803f00c6 0x2a5c01e801d0c92 0x1294013802b022a)) (q (w 0x9c3248115152e 0x72014c01d0056 0xa4013805b0c92 0x2b540f9403d8056) (w 0x32142d3857905fa 0x33dc12581a70362 0xa343e44041804a 0x3b602b804105a6))) (q (w 0x1fc408ac0fb16d1 0x28c480807704de 0x6e415885a501da 0xf4324802500ae) (w 0x74015805d049a 0xfc0a7802900c6 0x3d804e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026922431410020487),(6,8412526041763293757582),(8,1026919682631073939),(10,107212048482320),(14,1139537163924758680),(18,1982578),(19,139102583742639),(20,1139543211238711448),(21,139102583742637),(23,5132048863433570426804413509525656),(24,562982392370012174),(25,70730204160208885702017159),(28,8892398124748231794858),(30,9335065928873486475416),(31,1425454),(32,189339183981969797953531190230183456741475931382276110),(33,534850550051423518200377278598),(34,128103306305670),(35,1139544862251368625),(37,14020088509202183315548),(41,1288155947734974523),(42,126033247002113479417102347),(43,8929305098402007433360),(44,586846450401634976841080094856),(45,76473487395749536703299756),(46,1753174),(47,123709487775768),(49,1139528366019510417),(50,8634058125027579355278),(52,16616688715103144019930474951534026758),(53,39216972464638030314626379749688213642),(54,76473229069257868301475996),(55,130302598029450),(57,579393721486876025016562384936),(67,1582191371073917348503010435743750),(68,936862535436583047),(69,1040428282691068039),(70,72846414689911934054695119),(79,132503299285145),(80,13023928300423170678840),(81,8855419019270228926506),(84,5132029055486136986701179913887948),(85,10552798666439797186579),(87,193520556769360),(90,1058448728514576435),(92,1540294300586934359),(93,4722848418062922276934),(94,12550594707),(96,1139544862452310194),(100,3166841946425577600608726120151796729356886022),(101,3122240455364247197018398912235765101830021137),(102,23112693358535177049150766490489973722223033417872),(104,896306371617738378730550288463),(105,9335142504363957059756),(106,207265659838520),(109,7674777850162031976490),(110,1053970420540760265),(111,8670987648018593169564),(112,14362542231),(113,1013428126208950296),(115,11693395901397533929811390012770551132068507861026),(119,70730241089747271422206090),(120,626470203065373612714256285838),(122,133055068405939),(126,26391433527310),(127,1085489020795371696),(128,123616982111678016830898210),(135,1035941726299480203),(136,1825580289944514897476308764278790),(137,12175256457150223441930),(138,50031134744601),(139,58639802126322834567553158),(140,123314123386405015691821122),(143,73148646149317538956542123),(145,102808095645710),(146,119859250954395),(147,8412728724089973891266),(149,16913399937),(151,71032804635591001771557038),(152,940906974040123966614305194044),(154,4722852930459380867114),(155,5132046386948918432420138231324848),(156,72846414644858892733243558),(157,3948013103325701709838),(158,2342938),(159,19193348110),(160,2342926),(161,5132053776805204168304699088691226),(162,8043708259924848934971),(169,34760011924706101771591709),(177,8412526042313250930856),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,873791246241448070),(183,15369773080),(190,277330306866150144393750085666),(193,7584145449),(197,10847144907794660253702),(200,6510313560),(201,95668787273862),(202,1085495068646301872),(203,126455112851590),(207,34714767393885933500583382057903757640672481845282),(208,139104530227387),(209,563013181514407965),(210,702630269064978460),(213,8634125667475641458857),(214,68915671633582329186009230),(215,1558296054712647739),(221,9335137971074227364009),(222,2170465435547780508135207559380998),(224,15369773113),(226,1892466),(227,163425616307353245215308726278),(228,132506722099345),(230,8671005639326553186472),(231,128657894252640),(235,842203919865470990),(237,8707921672960638042284),(238,157233317101585),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(242,66499000329233421088284714),(244,563013182924087356),(246,1761394),(249,12618554814706702016582),(250,8560329705973458714759),(252,83572547854352),(253,1819518574713471015),(254,102811249795086),(256,8590680083),(260,50583642456123),(266,11879637135),(268,12987070839973862924305),(291,1085494517682217105),(297,117269494288334069109948482),(301,11289920815357093109778),(303,139104529899701),(304,1099011912291967123),(305,29058547750),(306,133053390684339),(307,133052988022930),(310,2596457948433337617075271555735586),(314,576517380306714638),(330,247614909260764848597254815769),(331,1612398074985766950),(336,139104060121269),(341,9298244509318241443992),(350,170436718387259),(351,8892267506061763010702),(352,8633913992795529773222),(353,981900729794314396),(354,2596457946619690480110059634679842),(357,4243161012903638163512),(359,14429429877),(371,134705611194547),(372,14794739153262386675778),(385,436899746691629073),(389,1612345298024849415),(390,59485062437019639940397353020015870024),(391,12027736546106405347334),(392,139104530170037),(397,68723436568605),(401,963883583378350214),(402,596758131813975853199575613615),(403,8486466158589753508040),(404,1053945129088696472),(408,1062978720313958602),(409,1585329197751697425),(417,7416487435122425118868),(418,124528694049330983248199697),(420,3416427),(423,70126184012814280738275495),(425,38689574294820702671994959),(427,11143121552821555945489),(428,131951596937240),(432,76473524082046262001918104),(433,1396199457032552464),(434,262466865186225991416331452422),(435,16443408563),(437,9335142501614641176751),(444,8634062630277010899082),(445,70374851567630),(452,4237315833064222388369022851401518292576829506),(453,1855545175393804336),(454,8966135548799899549850),(457,1058448728716075162),(458,1139540462124204226),(459,9298244509318241452204),(460,8855419053355559501905),(461,8597119600882410184846),(466,1504246261309063238),(467,12322785372643846045710),(468,1504246261309063182),(469,1504246261309030414),(470,1504245711217672206),(471,132502896558222),(472,1053969871657287846),(485,139104530301109),(487,70375254491224),(488,827011653689239581708784320526),(493,1085492866602901675),(502,72846414716917036459466843),(503,3383424),(506,96768768532615),(507,4722884455657577725994),(509,842269348928364668),(510,626470808745984729166799863952),(513,2028466291749516060052333485178886),(514,2332724718724998253256490438705158),(518,1008926173499719770),(519,284756435760206043108948066333),(520,1085463728604979342),(522,12470512453668838203410),(524,14942159963120948363279),(525,1414224295198343194),(528,68725987041368),(532,68725986951197),(533,3758407706),(534,133055739748507),(539,563012082338488349),(541,596756016009261034817843495081),(543,16617236399593237087901235419493253126),(545,1085494517279613073),(548,70126220951338424833982641),(552,1585329197751697487),(556,1540347076943732806),(558,188022394642502),(559,188022327492678),(567,131950053163089),(571,8855446079355061403737),(575,16174686254),(578,123314123386405014953541657),(583,34760602292582298973306927),(585,1008927827197239452),(586,3481903),(587,1634850650502807566),(588,1292565532004139034),(591,2596455472855711875676756696039490),(593,1504313881341321230),(594,73148646005183659518574764),(597,1558296054712647754),(598,414381199000289294),(599,1558296054712582170),(600,856757880895007686586643202067),(602,916151799441246122774821748752),(604,131955220815950),(606,8929237562002467578061),(617,72846340947973834647601346),(620,117654657032263),(621,123314123386407213708361757),(623,927843788289736751),(625,2028478672963555933725056765018140),(626,2515266406971510306941989988876316),(628,131957099864170),(632,40380067302790532244005400549629476999),(633,133605696577665),(634,9298240006267967611082),(637,131956026122330),(639,139104060448981),(641,139104530112669),(642,9335137975471669878941),(644,123159127793742),(645,193520556695625),(646,1008905284121591937),(648,157236672815133),(650,1085490667579646081),(651,128657893892202),(652,12322888959833724805134),(653,8634085135078860529707),(654,123159933100122),(657,1630431714076123171),(659,1585337444088905816),(660,1585337444088905808),(661,871585958027251676400141205601),(669,194620672491619),(671,194621209395299),(672,282270278373146871828672757766),(673,102815948423283),(675,16242262243),(686,1139543212446843053),(703,13577312604388663763017),(705,196819494387753),(708,576517383058546767),(711,414381199000559630),(712,131957033582769),(713,128108541313192),(714,131957033337000),(717,51684530623402246461054990),(729,510089935581870120122855850118),(737,309519165997612314212440637474),(740,131956831428710),(741,500916249433730844048614312445708524388418),(747,117270416639030957860732957),(748,856730677555863171585989828686),(752,1080994218401956012),(753,1135037413930541228),(754,1135039063399170220),(756,8892123373281232617625),(766,68727195140188),(771,2176931999321182937105),(773,1035907082286850064),(775,8966144543353965183130),(777,262474119626695491017844785186),(780,16443400372),(782,1085463728806281351),(783,76473524199157445237645466),(784,1080992017096761486),(787,623995230898868868974619549850),(791,47834259308558),(792,25841342136334),(793,20804149286),(795,6493907013966452818001),(801,8892357563211104788655),(802,134706416484532),(803,1135041812513849524),(809,7708226811946787223634977770381360),(811,1139540460647653546),(824,170427658133545),(830,15089733922307694616582),(831,896344759624742151614636867626),(832,3539072),(835,563013732344275036),(839,14351864145614343323654),(840,9298240005718076661856),(841,14499438098204019736582),(842,932341891634348167),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(847,16242229475),(848,101716906541213),(849,1139543212648063082),(850,3514655),(851,3547451),(852,1085491219147604166),(853,139104597270685),(856,14647165183078376472610),(858,1094495119531794579),(859,122407096840666035289022479),(863,3449113),(864,3514649),(865,3547417),(866,22952984643),(867,3416349),(868,8892357580805304344770),(872,30225580726323877744304167),(873,3547423),(874,3288653839),(875,120409073991837),(876,3187043),(877,85772107980828),(878,7158178969948368552070),(884,1585335794821431325),(886,19194306586),(887,3383599),(890,626470506182456906985476997296),(893,3186995),(895,1139543212648333488),(896,139102986379445),(898,1080990361922691111),(901,3547447),(904,76473487395723697643184299),(907,139102986608821),(909,19194306647),(911,1035908187906162790),(912,3318087),(913,6775072594738679978593589918031886),(914,702640709861343247),(915,14942313105852063088706),(917,1080944184179867760),(918,15052993570294320398402),(919,1053922586415644778),(921,15705358563),(922,1049465718582927530),(923,522474737889902672),(924,139104463192249),(926,102266997989522),(927,1103514963975757970),(928,307042983687451524422865059874),(929,11585037213481465954351),(931,132506788946089),(933,9335142504363957100716),(934,12507189738243388162054),(935,129205167055002),(936,129205704024239),(937,102265117949976),(939,2515308503280075497729613917339700),(941,576519582752784426),(942,38689205310399632647012378),(943,15637807273),(944,6510313552),(946,3514715),(948,62128917250127),(949,130307833077937),(951,70375724220472),(953,8929215044004330766538),(954,3440768),(955,50583642390587),(957,9335137998563024847024),(960,8634112156672665083962),(961,134706416525492),(962,67705454285135574838468646),(963,43433863725081),(965,4868055632764935815341953088061480),(966,1080983769819512859),(967,8855364980475297538140),(968,2973999),(970,3481963),(976,1035924132972314758),(977,70374650470470),(979,4746653361935599532023687703511054),(980,1139544862251368600),(981,896312544523829383),(982,8634112177563386011744),(983,8080367529002653122647),(984,50031738945574),(985,1080987069696835665),(986,287236849531992808751834193962),(987,522470889263661112),(990,1585329197751664657),(991,1048590),(994,26391433494542),(995,76171219020333936612565192),(996,3758505998),(997,68727194976312),(999,19193618461),(1001,1026919683100868776),(1003,120960977551507),(1004,8634058125577939419334),(1005,8590393394),(1007,8590344217),(1008,1693417239149863000),(1009,19193929742),(1010,206715971444761),(1011,4722848418613416312911),(1012,3473536),(1013,576514084724998173),(1014,1008923428546789520),(1019,103371201006048505968123920),(1042,8486150848331049721898),(1052,73753109108664451861070002),(1057,199018853261347),(1067,8634058125027579117706),(1068,19193880635),(1070,837749804301860922),(1072,123157785616442),(1074,3408000),(1076,963869287847886934),(1078,981864992377716826),(1080,1139543212648317098),(1082,3506304),(1084,1010197762295292952618648404034),(1086,563012083009585200),(1088,9298244509318241714380),(1090,576524529816977433),(1092,1135006073687965820),(1095,133603213615274),(1096,133603213394067),(1099,42041703709566067864962077983834947726),(1100,43985767284753),(1101,576493191252230170),(1103,13893132430),(1104,8590319633),(1105,1139543212715163824),(1106,12550750355),(1110,1048602),(1118,138550948405306),(1140,1080962878159519873),(1141,9298140911124588765262),(1150,1135006073687965825),(1152,7895891089861858680847),(1158,123154967044112),(1194,132506520920271),(1195,14161502355),(1196,170432020308006),(1197,8855274878243026100282),(1199,1360149213027319825),(1200,563012083009781840),(1201,3383583),(1202,463898252564316174),(1203,8929305125893824938171),(1204,1035951069798907993),(1205,4722884455657577693222),(1206,783720353071489158),(1207,13577366650333038387277),(1208,1612345298024603689),(1209,3449209),(1210,968388282986668167),(1211,576524531696156754),(1212,1008908577555570715),(1213,38689869415704834284912727),(1214,1585337444088905815),(1215,63779258556504),(1217,24181431311148993462222862),(1218,1035947773545725979),(1219,1135026965348057115),(1220,576529479565672540),(1222,1288149352678916110),(1223,68727195009084),(1224,9298240006267967332527),(1225,120410617782426),(1226,6510280784),(1228,9298240005716868702286),(1229,563012083009732650),(1230,134706416214162),(1231,576487143736950822),(1232,8855473062466563088465),(1233,594245071879327059109264850984),(1234,1085495067505189009),(1235,3481959),(1237,576514084523606042),(1238,216198623455821838),(1239,72846340947968886174138544),(1240,62129319903288),(1241,623994626214575608730402488462),(1242,68725987016733),(1243,15839617219),(1244,1053943479552794762),(1245,12322861933837510909966),(1247,1058448728514674830),(1248,1360143715536330794),(1249,12550619179),(1250,986406529451647123),(1251,1085496717980688557),(1252,157244794028188),(1253,1288149352678817839),(1254,626470808782878213465190285513),(1255,157236270161934),(1256,1085481323139809415),(1258,8965991420966902775942),(1259,1013423728900579470),(1261,1288155949748682854),(1262,72846340956976084891861126),(1263,2028471242300489109506482273075206),(1264,130304208887976),(1269,1139543212648317130),(1271,492747810991224017340240771176099479879714),(1272,963850593868234838),(1273,1026919682631098536),(1274,3514721),(1275,3481935),(1276,873796744135131270),(1277,3514703),(1278,1508731716511252494),(1279,3449143),(1281,8590680123),(1282,3416379),(1284,1134987379708313724),(1285,1008886590141939808),(1286,68917073748282960456048834),(1287,1040449725382910154),(1288,19193782319),(1289,9335079445721964413122),(1290,1585335794821455960),(1291,70374851321870),(1292,9298244509318241820880),(1293,107214867234971),(1294,14765744323),(1295,11142315362309506465839),(1296,576524530957615142),(1297,56628070440974),(1300,16980418780),(1301,3449175),(1302,1085497268005109960),(1303,48384350666778),(1304,3383639),(1307,8412701700842472407194),(1308,68916815340722098231640220),(1309,96768432914478),(1310,3514394),(1311,117658147283078),(1312,68916852324294334302339214),(1314,3547439),(1315,247607957310045204831870730246),(1316,7896134253454807318542),(1317,9335079443522806939842),(1319,96768164479022),(1320,3416445),(1321,14315123807345938333762),(1322,1139513522478481561),(1323,2072805),(1326,8560262142083443318919),(1327,1058448728581857446),(1328,16174743727),(1329,9335119933581074186256),(1331,1139534415481421978),(1332,579421832443623279609919258638),(1333,3416411),(1336,9298172437973059895374),(1337,9335137992517120303182),(1338,133053457834154),(1339,1139543759182569645),(1341,1035945575462789254),(1342,1035924683063902376),(1343,48384350666766),(1344,409875400350056477),(1345,62266173752288552179286150),(1346,50583642456090),(1347,1049465168827113642),(1349,1612350795918393382),(1350,102816082509963),(1351,93469629595694),(1352,16617114724944771795730637837180223498),(1353,16980344941),(1354,7464550728467797449355859845718064),(1355,1053945129088696492),(1356,1085497268072218825),(1357,138548733771792),(1359,126458870636646),(1360,463918595878543377),(1361,1085497268004847784),(1362,1035930179346415643),(1363,16107962497),(1364,132505715417264),(1365,3481969),(1366,132503299317935),(1369,1135030266030686301),(1371,8670987639222433071242),(1372,932341891634372743),(1373,71032804631087402815512770),(1374,1040445877024571527),(1375,12416557208),(1376,132506722107441),(1377,19193782289),(1378,3449203),(1379,1630414672786972770),(1381,1711436585595797564),(1382,19193520145),(1383,9003105611336935686322),(1384,132502963200105),(1385,76171219020309195453202601),(1387,1035947767102824487),(1389,130305953980587),(1390,1507377),(1391,522470889263652920),(1392,12550750259),(1394,1504246261309030447),(1395,968387732895285383),(1396,26391433527313),(1397,32644945066118975328665614),(1398,113812742193233),(1399,53332488675408),(1400,15637995688),(1401,1135037413930401964),(1403,9298140877039728304144),(1404,102816753819802),(1406,132506990739631),(1407,19194404878),(1408,2066260542078180442126),(1409,13872528067409711112248),(1410,8892357587952331268290),(1412,1080983767806246939),(1413,2351232),(1414,1585335794821423133),(1415,20804059161),(1416,3416435),(1417,1080966175620341787),(1418,15436791923),(1420,20334198798),(1421,8633913992245169733770),(1422,8590147598),(1423,132506722107567),(1424,1666400589322010674),(1425,28253143065),(1427,14698438810),(1429,131951060066320),(1430,138553095888986),(1431,16174743721),(1432,14020088509751603503133),(1433,129207784136843),(1434,1058466322848465038),(1435,767553049937662097064248860715),(1437,1058448728581857422),(1438,126039851738181534543962171),(1439,138548129832976),(1440,119857237680263),(1441,6641602578039987363855),(1442,1139513522142937256),(1444,1666395090623021115),(1446,594278926635913260167079264398),(1447,76472970792326687528386754),(1448,139102986346675),(1450,1135020363647705166),(1451,131951865372700),(1452,1085491220020134095),(1454,16979501149),(1455,990912328639144083),(1456,4722848400468722704410),(1457,1058466323049865370),(1458,1693481561586597944),(1459,111230510447940262788210768),(1460,3355656217),(1462,8671005645373866885254),(1464,76473450479740095162761392),(1465,3449191),(1466,981886983817371675),(1467,8412728729038447247554),(1468,131953878638650),(1469,7969961829222340280455),(1471,166581850751046),(1473,9335079442970366541992),(1474,8412728726839155589314),(1475,225206372802052134),(1476,1008889888005423154),(1479,981897980947316763),(1480,1666430276136091730),(1482,139104395993293),(1483,1103507265045233832),(1484,2535581007851665260734022372622370),(1485,1058466322915647686),(1486,576524531696025650),(1487,139104597319899),(1488,130307229155533),(1489,113259563843727),(1490,19193847834),(1494,61149599567608198992587028488545640496),(1495,132506990731433),(1496,70376529526809),(1498,13208337187767973437487),(1499,8670992143371883397274),(1500,73148055709376048048259207),(1502,1080977167783157775),(1503,1288152648394735695),(1504,132502963167313),(1507,134702725243050),(1509,1058470170803470504),(1510,133053457793194),(1511,1612350795918622790),(1512,16174743725),(1513,123708883189784),(1514,13577312604388730871887),(1515,1657386792527913008),(1516,139104396075228),(1517,2547738),(1519,235851083300934),(1520,123707540848656),(1521,19193880605),(1522,4766938248330156740082952647827598),(1523,2744448),(1525,8276094666767776804783863443873858),(1526,76171182131347190535807180),(1527,1085497266461343889),(1528,1892438),(1529,127001311273043),(1530,4722888963654446407705),(1531,466993),(1532,3514711),(1533,8892389113150192607367),(1534,1085494517749383337),(1535,126458937524240),(1537,1035951066040360999),(1538,1441849),(1540,106665178685613),(1541,47834258939918),(1542,13208332681419566997542),(1543,133603213615258),(1544,70374045990929),(1545,1139540462526955700),(1546,9298244509316563935374),(1547,12322906976431257542670),(1549,1049465171377447046),(1550,113813011087375),(1551,13651113095330943262770),(1552,9298240006267967209642),(1553,113259361722383),(1554,119859250954267),(1555,73753441181594520896553131),(1556,582618912305818492874783244905586501476378),(1557,132506654998697),(1558,1558314196654506013),(1559,1085496718249033901),(1561,11812544679),(1563,62128917250065),(1564,129205167038618),(1565,222108463186019),(1567,1080962878159519856),(1569,8486515704233438339277),(1570,139104463184045),(1571,129205704016046),(1572,132506990485703),(1573,132506990485680),(1574,136128400686889749762659555718424179056646),(1575,8590581807),(1576,129207046324394),(1577,599233709255209296722970951818),(1578,599233709292125307270466224332),(1579,1085482423054205080),(1580,601709890642776143012215996550),(1581,927843788289327131),(1582,1080966175620202523),(1583,626470506330048875623198916802),(1584,9335137998015416795336),(1585,20805214246),(1587,1080943082922696719),(1588,73148277209932462050443344),(1589,139104463233197),(1590,114363101438023),(1591,67707889642689263953772560),(1592,235851150450770),(1593,16175112400),(1594,282272998751415932072799461382),(1597,1026919682966675591),(1598,873801143859667114),(1599,508963389251969080),(1601,873801143859667117),(1602,139104463192244),(1603,120410080764051),(1605,101716571013289),(1608,102816753819818),(1612,702645111263797276),(1613,981868288160776281),(1614,72846340947976033335263408),(1615,120409074057373),(1616,126456253702278),(1617,13208386729564038815791),(1619,71637267540893617756922050),(1620,1089973926577258642),(1621,1135026963334570077),(1622,1135040160829710414),(1623,1135040156668960784),(1624,1139544862251368620),(1626,1058470170803527855),(1629,1139542662825058485),(1630,623994626140594960057253593254),(1631,128653128974364),(1632,792729753027223687),(1633,1053944579802652841),(1634,47832514314254),(1635,132506990485677),(1637,123155570753564),(1638,72846193360509896266252482),(1639,139104597450987),(1641,916151800327122249307646722098),(1644,131957033476281),(1646,1058466322915647630),(1647,16913268865),(1648,131957033410728),(1649,123159664853081),(1650,12349464749),(1651,96768768655499),(1653,1139544862251368629),(1654,1085491219280551951),(1655,128104850071694),(1656,4746653365566915461945481910894726),(1657,9298167934925336166493),(1659,1080963428250927248),(1660,9335137989217176010933),(1661,188022394642514),(1662,19193847822),(1663,8634067138824709456076),(1667,13208386729564038815782),(1668,71032804604059206437519502),(1669,76171181775491893016797263),(1670,8744810635517526139046),(1671,76171219020333934464827560),(1672,927843781712404495),(1673,96768767614991),(1675,16175112368),(1677,1135033558256984169),(1678,1058466322848489614),(1680,1026919682966675598),(1682,13355924648408021327914),(1683,1035945026109628550),(1686,139104060448987),(1688,8855450562615200546984),(1690,9298248983227028275317),(1691,1062978719843836079),(1692,124806650757288),(1693,1135040163111411824),(1698,1058452577610760367),(1699,990912328102273181),(1700,1085463728873414798),(1701,1540294300586926105),(1704,995407130629849244),(1706,120410617364555),(1707,1085497267669557417),(1708,1058472918575866025),(1709,66195846802871445708161179),(1710,71032878391039350506381512),(1711,170432020308024),(1715,837755302261776400),(1716,1035941169227751463),(1719,8486484121854260568154),(1720,72542412068313880431288347),(1723,1008905284121591904),(1725,579425458483167335003517681831),(1727,8670956114573656211590),(1729,1035926881885814886),(1730,123707540848664),(1731,128657960812568),(1733,1630433370859986986),(1734,1085495067438088337),(1735,1139543212648358057),(1739,1008919572671488015),(1741,606663768154312136763654136002),(1743,1103501220080320664),(1745,792729753027199111),(1746,927825092632322126),(1747,157234122432526),(1748,139102986346672),(1749,122408351372412926619615298),(1752,123315045737123898500644930),(1754,1842027227001487394),(1760,1914089222441812010),(1762,837748699420811279),(1763,1058466873409659027),(1766,1058466322915647623),(1767,1134990677303369817),(1769,1085497267669303441),(1772,119857304256528),(1774,1693417239149862968),(1776,9298086840441269624910),(1777,68917073743777711762563266),(1779,8892393606851329228952),(1780,113260234137615),(1782,126454374121488),(1784,76473450479738993033724076),(1785,9335142492817742848157),(1788,1053939631262097546),(1789,1135039612953878697),(1797,581900130890490747562029564038),(1799,1008892634636607503),(1801,139103322202221),(1802,86447494243329625943932975),(1804,1008923976758140986),(1807,8855473062466562695215),(1809,76170370064718250629636177),(1811,10552618553244786483226),(1812,10552618597779973734479),(1813,2329668603827925542803029412029136331589442111276283396130),(1815,8265105214309727010905),(1816,1080987070233444441),(1817,8633913992243559088167),(1819,76171182131347190535807123),(1821,1139531116342124698),(1823,203417369329699),(1825,72846414743955678869184710),(1826,72846193301955953345216706),(1828,109412029908202684592807978),(1832,9335110970919221895375),(1853,13960339651),(1856,5132046386344455527119172654457026),(1857,21139505166),(1859,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577913 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b648080770fed 0x1024090c4c71509 0x6d467080a30a6a 0x169c0bf857919b2) (w 0xb4c14687390512 0x7cc17e80ed0082 0x6e401f802900c6 0x2a5c32480250566)) (q (w 0x27fc00e80270056 0x3cc5d286cd1456 0x10602e803d056a 0xff431f85a90ee5) (w 0x1042758b9f1a5a 0xf454b82b30c92 0x18c00e802b004e 0x2284637401d8052))) (q (q (w 0x9c014803f154e 0x187a014c063003a 0xa46f9811b09ee 0x76031801d02b2) (w 0x5fc2bc897316c9 0x2e9421582fd0d9a 0x2c641064029945e 0x173c03685ac807b)) (q (w 0x2744611803c8083 0x64c0048b4119f2 0x8540d38b450496 0x88c01f814702fe) (w 0xac52a815105a6 0xf6079801d004e 0xb7c5a081f519f1 0x134c02140638af2)))) (q (q (q (w 0xb7c0318a3f0686 0x9e432b85f90af2 0x10454b82b116a2 0x9145a2825f0c9e) (w 0x554169814714ae 0x9c0158a55007a 0xffc1dd4041803a 0x17542d4896d0646)) (q (w 0x193c02d8bcd0af2 0x3b60dc89ac80c7 0x22942da8d7f01bd 0xffc1de8c2301da) (w 0xfc59985d5012a 0xb9c65840df81e6 0x192453d80df152e 0x308c076406380c6))) (q (q (w 0x16a41a183bf01bf 0x2540b688a5016e 0xbac17785e11666 0x28fc079803f00c6) (w 0x92c0d88cf70446 0x2d3c39f867880c7 0x295c32781f51496 0x12ea05bc009000a)) (q (w 0x2dc06086190ce6 0x6c467b82b10b52 0xf40318b410496 0x51c169815502a2) (w 0x9c0158a550082 0x354433c403d803a 0xacc5e685b50c36 0x10467b8147007a))))) (q (q (q (q (w 0x29540a882d3004e 0x16a01ec01d0056 0xf454b8cb10c36 0xf602080270056) (w 0x10605f861b1339 0x12dc1c7849305f5 0x10454b85ad136e 0xf433d8677089e)) (q (w 0xac0aa814714ae 0x37a01ec01d004e 0x2f1c67b806d1c8a 0x19ec33b8c85089e) (w 0x88c01f814714ae 0x29540a8815505a6 0x18e00e80270056 0x18c2e785a700ad))) (q (q (w 0x6842a3869f0ae2 0x9c0a8803d05ca 0xd1201ec0f3003a 0x15e346895f0dde) (w 0x28a031c60b170d 0x3d402d8b63081e 0x1fcc3fd8649004a 0x3f46118063100e)) (q (w 0x6e401f80570fe2 0x15e15a824d056e 0xfc02b8c6701f9 0x201202bc2b70372) (w 0xfc67b805715d2 0x15e15b81b90446 0x124c072844b0085 0x37e408f80030a0e)))) (q (q (q (w 0x9e433b8ccf0bb6 0x2e0c12f827b04ba 0xad402b824507b6 0x5540a8803d056e) (w 0x740a38a5505a6 0x7652b80270056 0x22b43df80f91b89 0xf63df87250057)) (q (w 0x1fc442781c315d1 0x2ba448640439076 0xac02bc03f0a36 0xae01f82230086) (w 0x3e41498b3716d1 0x95c0868b688087 0x1b344ff804280b7 0x24c40a7884f0f9e))) (q (q (w 0x361c345892511b2 0x10e3458925116e 0x3cc0aa8b69105d 0x249415982b7049a) (w 0x1a0c4a640638d16 0x6e4031804280db 0x18e0ff851a8087 0x23f205bc68311cd)) (q (w 0x23ea05fc17b02ea 0x9440de40c18d06 0xa1c0c0818504b2 0x10415b40df8512) (w 0x55409587a90566 0x70c5bc81b9154e 0x192445a40418086 0xa2406f8187004a)))))) (q (q (q (q (q (w 0xa4c0a086cd13fe 0x55c40e87f900ee 0x22cc453806302aa 0x251a021c0430386) (w 0x48c02140638d06 0x20d206fc29300ee 0x337c0aa80e58d06 0x38e0aa80e281db)) (q (w 0x7f4071864d153d 0x1dc06f80ed003a 0x55448640df8086 0xa34169824903f2) (w 0x4f436689ff050e 0xacc15b824d01e6 0x6e4020804301be 0x7fc00e80568083))) (q (q (w 0x193466f82490446 0x1045c38187153e 0x3f2021c223049a 0xef461140578446) (w 0x45440140df80e2 0x15c03b87ef0fe2 0x2e7c0a781550492 0x15645cb4057849a)) (q (w 0x10c020805681db 0x10e122824101da 0x10c02bcae9167d 0x10e11180410492) (w 0x2caa08ac15719ed 0x53c0ab8b570c0e 0x55c5748b2a823f 0x2a9c02180410446)))) (q (q (q (w 0x176c3bd40438086 0x29dc252412385de 0x1b220b6c27704ca 0xa6c3028c570a06) (w 0x1aa0c9ca57036a 0xa742ee850502a2 0x21428481930fa6 0x4c0058123198a)) (q (w 0x192c02e801d0e7a 0x9340ff816d14ae 0x10c1698277051a 0x1dc3e4406b954e) (w 0x55c1468b2b0247 0x65461187c882db 0x55c0b6829d036a 0xa3413b806b02aa))) (q (q (w 0x1ae021824d05a6 0x48e0ab8123167d 0x10c169828d19be 0x172021c24d00d6) (w 0x5b6325806b99fa 0x2cfc0c380770c61 0x37ec0ab80630327 0x25320d0ccdf0082)) (q (w 0x95c341893d13de 0x69e0af8041117a 0x10c0ff85b7152e 0x1b2c1a48229044a) (w 0x1d020d8c0770282 0xea454b81a70d06 0x379c30180c10782 0x1b3c1a489f70362))))) (q (q (q (q (w 0x1dc0af81410d96 0x894114812304d2 0x2afc59f8193053a 0x53c0ab8057051a) (w 0x1040ff82d302aa 0x68466f85e70086 0x6861f383ba8327 0x64c111824900ad)) (q (w 0x1aa446041938082 0x2dfa0d3c2df05c2 0x209441c89c10802 0x17433989dd0446) (w 0xc4c62483170682 0x1f640ab80a905fa 0x13e427580430082 0x2a60c984fd1426))) (q (q (w 0x18c411186f51ad1 0x69c0ab8c2301fa 0x29cc0d380410152 0x64c5398c730326) (w 0xcfc06f80fc8153 0x176c33c8b851b3e 0x2d640ca85ff0446 0x1040aa83e702ae)) (q (w 0x3f20d8c1931452 0x55c61181f59582 0x17423d8a4883fb 0x14dc2bc82fd0c9a) (w 0x18041a485b70b3e 0x88c365817f1ad2 0x208c57481410c62 0x1ffc1e08c2302aa)))) (q (q (q (w 0x6c447a81fd07f2 0x6c605481a70082 0x291c04e835b00a9 0x22ac62d80eb0196) (w 0x17400e847b1816 0x210443188ef117e 0x1afc36582930f92 0x35a432681410d9a)) (q (w 0x18c41128229030a 0x208c3ff8c2315d2 0x23d40aa814f02ae 0x3a0204ec1930082) (w 0x32e5ac8a290c9a 0xd2c0658d9f0cf1 0x6c404e815516b2 0x2760c981a70152))) (q (q (w 0x176c286871705f5 0x1122054ca290bba 0xc5418886050a8e 0x1774054850d0b16) (w 0x32e73d8c2b0cf6 0xc442cf85390049 0x90433d850d0b6e 0x31b457541a7848a)) (q (w 0x180c2bd85b70aca 0xd245b981a70c0a 0x61c10786f10de6 0x145c02080cb153e) (w 0x32e04e85090326 0x9429c8a930b3d 0x1bdc1a486a502da 0x2a7c0c3820f0de2))))))) (q (q (q (q (q (q (w 0x243403b85170082 0x33120b6c09d0326 0x744308257180a 0x19ec3b5864d00ba) (w 0x1dc065816d004a 0x192404e8193121a 0x1a845e840cb82da 0x19ea0b6c17702e2)) (q (w 0x9246d441a78152 0x1620d8c0cb0326 0x61c0a5863100e2 0x143412381b7153e) (w 0x2fbc1f585dd0362 0x10406582490392 0x32e04e85090326 0x7220d8c68b1199))) (q (q (w 0x243465181fd8af6 0x259413180770f12 0x6ba106c257030e 0x1d0c38a84090eca) (w 0xc542248604835f 0x13bc52586c90b16 0x14740d78bf0842b 0x131c0d88a57042a)) (q (w 0x83454f41af84ae 0x2a5a0d7c509035e 0x6bc430820d98d6 0x1040ff86090a8e) (w 0x64c06585170086 0x192c00e41af813a 0xb4c0a8802a8453 0x13cc2868299028e)))) (q (q (q (w 0x18cc4e0402b8452 0x33ec3ac8a450e16 0x18ec0c388390802 0x143454f805d19c6) (w 0x13cc324864b0056 0x6c4021804103fe 0x6bc012809d0326 0x6d422289ae8057)) (q (w 0x5d433982d31072 0x111441c41af848a 0x6bc30186c9089e 0x5d40d8864b0c92) (w 0x6c445141af848a 0x1472125c245048f 0x85402e8ce30596 0x21842478a9f0c9a))) (q (q (w 0xb4c54b828d0536 0x6c428b824b0b6e 0x94122817502e2 0x32c01581af0a8e) (w 0x10c0c9809d0a12 0x1824642402b83fe 0x32e1258192813b 0x1745da8bc10a31)) (q (w 0x1bdc5b989fb0c96 0x104042820f0de6 0x6be0c382450056 0x2a7a10ac4970b41) (w 0xec20d7c1af0c92 0x2bfc261424b9866 0x1d1433c86d3088e 0xbf409b83ab09de))))) (q (q (q (q (w 0x4de1228175073a 0x14e410787910b3d 0x4dc28e425f830e 0xf0410a835106ba) (w 0x2a7c2c68bfd0496 0x6bc012808504be 0x10412280cb0b6e 0x32e0c985170056)) (q (w 0x6c41ca8a4b0151 0x95c580413794ae 0x741698861051a 0x2a7c1d8864d02fe) (w 0x147409b833d04be 0x1041e0821506ba 0x64c06585170056 0x61c4fe8518835f))) (q (q (w 0x192c02e8649153e 0xf043b581af004a 0x21820d7c02b0082 0x15e400e817f12b2) (w 0x151c12f8a9f0c9a 0x1bcc31d89ff004a 0x88c120820b0a1a 0x6c40d786771146)) (q (w 0xd7428e8137067a 0xac02083c1042a 0xd1c0c980cb0a2e 0x8541ae851d026e) (w 0x145c01580410782 0x117a09bc1930196 0x143431d86290802 0xc145da857b0aba)))) (q (q (q (w 0x28ac5b9864b00ba 0x97c10780250de6 0x1043998a9f030e 0x32c28b802b0086) (w 0x7d20d7c1370326 0x6bc09b80410b16 0x131c20484aa83eb 0x180c32680a900ba)) (q (w 0x29143b2820b0446 0xd742d087990f2e 0x292c0d340a98362 0xac02080a90a3a) (w 0x32c0c981b10a2e 0x4dc0d78c7303ea 0x12aa054c1af038a 0x9433d84c717e6))) (q (q (w 0xf2c67c851d06ba 0x143428b8a990362 0x1ed443041378482 0x14e433b862b152e) (w 0x10c0ff8137153e 0x82c3788a6b0a2e 0xf2c01280410446 0x2a42db82410a1a)) (q (w 0x64c065802b010a 0x95c54b8860826f 0x166433b862b0c22 0x9409b83c11306) (w 0x14343788b110796 0x7fc11182410416 0x16dc28b80430082 0xac06580850152)))))) (q (q (q (q (q (w 0x2a42db88a30326 0xac0c981b1010a 0xb4c0aa829c8153 0x92461180fc8197) (w 0x104015839d0446 0x29a42c78ad681fb 0x100437a80850c62 0x192c00e8acf05c6)) (q (w 0xc445cf84c70a02 0xe7402180410c76 0x64c52b80a90056 0x4de05480fd0196) (w 0x64a0d3c0cb0151 0x40c0a141af9b52 0x20fc0ef82b31152 0x7fc00788db1192))) (q (q (w 0x7d601581930086 0x4340a1805b105d 0x123a02dc02b0326 0x245c48a88270526) (w 0x97a02dc5b700b6 0x2a5c45b88b51a22 0x7d437a815500b6 0x131c27585010ce6)) (q (w 0x10c02081ff035e 0x16dc2ab802b073a 0x69c05481930bba 0x16e07e8137004a) (w 0x82c37b86a51319 0xa8416982231846 0x19dc0a784eb0c8a 0xe74020867b09fe)))) (q (q (q (w 0x83405481570056 0x16c0ff80430326 0x13ac50e405b826e 0xec43d38ad681fb) (w 0xd4417e8447169e 0x14c41d483ab0cf2 0x181464e83c107e6 0x18c40bf8175073a)) (q (w 0x1b3c4fb828d0082 0x21416981b50282 0x2a40c9805b048a 0xd7c02a41378056) (w 0x93c12a8a4700d2 0x21345528225050e 0x250449688d5116a 0x61c0ad81990c16))) (q (q (w 0x1b2c1468631030a 0x125410586cd13fe 0xb4c54b81410d9e 0x9140ff804302e2) (w 0x2a402d814f02ae 0x156020802b010a 0x15409b82df0761 0x18c40bf82d3036a)) (q (w 0x9140158041010a 0x34c4169402b80b6 0x15655388e904fe 0xabc38a86a50f9d) (w 0x12646d3405b81f2 0x5d40bc88e880d3 0x35c421540a982f6 0x88c1698157051a))))) (q (q (q (q (w 0x10408f4137954e 0x61c09b802b154e 0x2a9c324814f0b92 0x94015822916f2) (w 0x4de31d8cea823f 0x2de4589825700d1 0x55c595406996ae 0x1c5435281dd0287)) (q (w 0x2a9c0208b13055e 0xac08f8b7904ae 0x2a9c0aa814f0652 0x4ac015804303fe) (w 0x9dc169402b8056 0x50459186cc8083 0x55c59f804380ee 0x1ec427d411f81ca))) (q (q (w 0xa3413f8ccf173e 0x2dc20c9c02b05a6 0x10aa0d3cb791152 0xb4c57c828d01e6) (w 0xac0bd8193034e 0x1a7c5828a988327 0x2f641e584ff1426 0x744188df10b9e)) (q (w 0x7fc410805f0d12 0x17e015817b02ee 0x27342c58c490199 0x284c0768b0518be) (w 0x13fc066c4eb0a02 0x333c12489b70796 0x5dc0ff85cf17b2 0x47c0c9802b02f6)))) (q (q (q (w 0x47c0c981ff022a 0x1a2435188de822b 0x33208fc597016e 0x333c1e584ff02ae) (w 0x47c0ff85cf17b2 0x336015817b02ee 0xcc20c9c2b31179 0x1b3c4fb83a906a2)) (q (w 0x18041e08a711422 0x1a0c01585e70c06 0x95c0dc8192834f 0x88c0918057049a) (w 0x55c0728293034e 0x81402b4193804a 0x19240c941af840e 0x374a0c9c18700c6))) (q (q (w 0x6bc0c941dd8492 0x55c02b419383ba 0xb4a02bc207040a 0x15e445e85a71922) (w 0x2b9401282fd04ae 0x17ec53885f70c92 0x6be01585e70782 0x197c0eb822502f9)) (q (w 0x95c60588bd0c1a 0x3ac012805d0076 0x14d42368649170a 0x25cc35f89f7035e) (w 0x2cfc0a086cd0d9e 0x9a408f81570246 0x18c2f3815b02fe 0x17440728293030e)))))))) (q (q (q (q (q (q (q (w 0x1a0c02b802b0326 0x1c64166417d82f6 0x3cc11280c90d62 0x95c45e82b503ae) (w 0x93449e88e504d2 0x7140a086cb0d8e 0x53c0918b3f10aa 0x6140c0815b02ae)) (q (w 0x5f4263818700c6 0x394341829300ae 0x166a02bc0cd022a 0x3262d685af06a2) (w 0x54a066c64d0039 0x131c2808b5708f6 0x19e4012805d09f6 0x154324864d173e))) (q (q (w 0x2de402f817703fe 0x4540c385c9019a 0x1f1202ac0570256 0x8fc0c38b2b00ee) (w 0x192416985c90446 0x15414e88e9188a 0x2d146f840578056 0x17e01581ff1a72)) (q (w 0x17c0bc82410dfd 0x15e02a802b00ae 0x30403d81a7185d 0x2cfc120860307ce) (w 0x15447e85d303ba 0x15602b812b0056 0x6e44fb84a30b61 0x61c56186310d9e)))) (q (q (q (w 0x308c0318b3f0782 0x2ebc0ee86030182 0x4ac122802b1aae 0x61c3c3405780aa) (w 0x302a02fc0e500c6 0x2ddc25d81158802 0x28ac0ba8d4b165a 0x17407281410d9a)) (q (w 0x941d483510c9a 0x17c5fe86490782 0x15c2e8843b05e2 0x914015811f02ea) (w 0x1b3c4fb80550256 0x6d459740578282 0x1dc02b80c1032a 0x1541228157167e))) (q (q (w 0x1a0c49e40578256 0x12b42638b3c80bf 0xff427d810d0812 0x193402e8649004a) (w 0x2de40b981410d96 0x1dc04d80cd1b1e 0x50c015805500ae 0xac02a80571b1e)) (q (w 0x55c0218b2a8247 0x10e09185c9030e 0x48e0ba82450dfd 0x15c091804306b1) (w 0x2fa021c02b00aa 0x554021405582f2 0x10240908b3c8087 0x15e42c86cb021a))))) (q (q (q (q (w 0xbec1c7856913d5 0x333c22781b118c2 0x2a9c2e78a570cf6 0x2fe0218cdf0056) (w 0x1ee452289f70e45 0x2a641e082230f76 0x162c6cd8509010a 0x19ec22781b1017e)) (q (w 0x1bfc120850d0796 0x363c66785cf14ae 0x10c5538cdf0056 0x95c06688608243) (w 0x94667862b0c22 0x1bfc120850d0796 0x337c2e78d8f14ae 0x4840218aa70056))) (q (q (w 0x48429b80c88243 0x366c1e08509010a 0xf2c05f858b1532 0x88c120844f0a1a) (w 0x295c33d86ff199e 0x337c2e781b11b1e 0x2fe0218aa70056 0x3cc25b84af0a39)) (q (w 0x76c37882b514d6 0x90412289c101da 0x1bfc66784c70446 0x173c0ff8a570cf6) (w 0x21c40dc80bf153e 0x337c55389eb06a2 0x1452064c02b0086 0x154c34f86ff0796)))) (q (q (q (w 0x337c2e780bf0192 0xae0158043154e 0xfc553823b048d 0xb2c01240438056) (w 0x746718acf10c2 0x111428e864d00ba 0x1bfc0d882fb1496 0x176c11d828d1a2e)) (q (w 0x27c530827f155a 0xac01f85dd0a1a 0x218205fc043154e 0xd7409982b50eee) (w 0x1bfc28b851d0926 0xfc556823b1a2e 0x3262638aa70056 0x142406484f702b1))) (q (q (w 0x110c2c5860507c6 0x143404f823b017e 0xac01f80430bba 0x298413f8679154e) (w 0xfc02185dd0a1a 0x343205fcaa70056 0x326015803f1af6 0x8ec0cb83f516f5)) (q (w 0xeba090c02b007e 0x1e6436981210dda 0x10b407f85390b3e 0xad433c802501e6) (w 0x6e406480270452 0x9fc05f8a9f14fa 0x29840d8850d155a 0x8ec68b86ff0a2e)))))) (q (q (q (q (q (w 0x17742db802b007e 0x56205fcaa70086 0xecc3f641238266 0x2f407a846b13ba) (w 0x48c65482b5000a 0x8a40138a6101fe 0xfc11d8605014a 0x45c0ac40bd8056)) (q (w 0x1fb41268695056a 0x19e431586450c22 0x167c3c98ac5017a 0xbc0528a9f0a72) (w 0x18140dc81ad004a 0x6d464581a90452 0x2fc0b981bb07f6 0x1bfc28b80430b6e))) (q (q (w 0x6c411d8a611a2e 0x198c015803f154e 0x25c5d18bb8805f 0x14d44b383e719fe) (w 0x1e0c52f861905ea 0x8a40d68ce70c8a 0x295c33d814f02ae 0x19e413f80cb0352)) (q (w 0xac01f82d3005e 0x1a5461484b88087 0x38406c80c502ca 0x192c31c812500ba) (w 0x9344fb84bb0c92 0x1a942d48619004a 0x1c4034805b0d9e 0x6e43e7867b0cf2)))) (q (q (q (w 0x2c4c08f821f19ce 0x6a46458b7916ae 0x147c06581bb1986 0x53c0ab815505a6) (w 0x10c017802b007e 0x2a0a021c2d30e02 0x4840308b4101ba 0xb0c57c8c910b26)) (q (w 0xfc0da80270c9a 0x32202dc2770056 0x58c02d81390ada 0x1bfc3028603036a) (w 0x2afc0a781571a2e 0x14c429782d302aa 0x10c275802b007e 0x309c1e5405b805e))) (q (q (w 0x29740b2406184fe 0x32c06c81b5018a 0x38408f8a1300c2 0x339c10d864b03c2) (w 0x13e42978abf043e 0x2a1420080a90a62 0x3ec215817f098e 0x95c0128125049a)) (q (w 0x1b344ff828716f2 0x10c27584fb17c6 0xb4c146814f16ae 0xbc015803f02aa) (w 0x1784609406180b6 0x9c15981d51976 0x27fc143824d00c2 0x2d5c27d8be30d9a))))) (q (q (q (q (w 0x13e427e84eb00b6 0x5540a78abf0086 0xac01f82d3051a 0x384c2cf4043805e) (w 0x1b2c09d834909f6 0x12e409e846f00f2 0x84415a80f101e6 0x3b429c81b90426)) (q (w 0xdac02384e9178e 0x147c32580250d3e 0x19342e482391656 0x23a40a78b57004e) (w 0x8ec017822f0466 0x11e015803f0086 0x16e12b8b1316d1 0xd640a78137004a))) (q (q (w 0x8bc11988e902aa 0x10c11d804716f2 0x186017802b007e 0x18ec012814f00b5) (w 0x8cc474815506b2 0x11c5bc802f045e 0xac01f80430476 0x1740dc8c5080b7)) (q (w 0x15e12b8057055e 0x19c04b839d06c9 0x2c1858221070a 0x14dc2d3812d000a) (w 0xa0431480c701ae 0x102c5b4815f049a 0x16442e4805d069e 0x15c01286490c96)))) (q (q (q (w 0xd443638a0516e6 0x1ddc36586cd0802 0x14bc29887cf0412 0x131c33b859705a2) (w 0x47c0548a1309f2 0x23a40aa835900c2 0x8e4595822f0466 0x19e42808b570206)) (q (w 0x2e7c27d804716f2 0x10c11d802f00b6 0x2a02017c02b007e 0x28f438a40438812) (w 0x13640314047855a 0xf04324864b1132 0x6d46af8605004a 0x8ec45e8b2f051a))) (q (q (w 0xbc015803f0256 0x6d40ca80c080af 0x55c59f8b2f00ae 0xbc095823b19be) (w 0x1b344ff802b007e 0x16cc05a828a80af 0x2cec0ea817f005a 0x2dc1558cbd032a)) (q (w 0x55436689ff02e2 0xac01f812b0476 0xbc66f805702ae 0xb43a3812a805b) (w 0xb6017802b007e 0x50202bc08d1741 0xf9c0ca839b00e2 0xbc095823b19be))))))) (q (q (q (q (q (q (w 0x16e016802b007e 0x337c0ab8ac3167d 0xbc02d80c1005a 0x3041f382be805b) (w 0x8ec66f807100f2 0xac01f802f0256 0x1746538a0e80b7 0x1b94390830f14fe)) (q (w 0xec01b855b0316 0x2aa40758593033a 0xb402a80b708da 0x6541f386bf01ca) (w 0x8ec0a780c11bce 0xa24015803f0256 0x16c0a086cd13fe 0xbc66f8157167e))) (q (q (w 0x16a457883b6806f 0x86c01b85350bc6 0x27fc016828902fe 0x2cfc02d81410d9a) (w 0xf9c0a78de702ae 0x4ac11d8cdf032a 0xbc060802b007e 0xbc07281770526)) (q (w 0xfc095823b0196 0xbc66f802d0056 0x8ec0658cde806f 0xac01f802f0256) (w 0x1cd453e403b805a 0xac01f812b0476 0x172030c02f005a 0x100432580631542)))) (q (q (q (w 0x169c01286290c92 0x2ab445e8d0d1abe 0x5fc01b821b04fe 0xec530828d0512) (w 0x16c0a086cd13fe 0x8ec66f8157167e 0xac01f802f0256 0x19343b98b2c80c7)) (q (w 0x168417a835d0c92 0x343c0368af30bc6 0x6e456d806303aa 0xa34144817f0436) (w 0x16dc01d817714c2 0xac01f812b0476 0x27fc3658349005a 0x2cfc02d81410d9a))) (q (q (w 0xe740178cdf02ae 0xbfc529403b806e 0x8c20b868f00ba 0x114c596815f04b2) (w 0xd7c1aa87c90512 0xa3413f827d182e 0x58c530806d004a 0x17c0e581d50c92)) (q (w 0xb455186cd13fe 0x27dc1d485310a66 0x10bc02d81410d9e 0xb5c02a80b7160a) (w 0xec30183c11132 0xac01f812b0476 0xbc66f8157167e 0x357c0e24023806e))))) (q (q (q (q (w 0x8c45e8a61051a 0x16c0a086cd13fe 0x8ec01d802d1546 0x2cfc015803f0256) (w 0x1840178cdf02ae 0x4ac11d803b0c02 0x554015803f005e 0x2c2c011c02f19be)) (q (w 0xb603887a08057 0x1a02017c02b1749 0xee38580378046 0x8c60840558516) (w 0x17e01187be80b7 0x25da030c2911731 0x18e01184090c5a 0x8c26a85c51311))) (q (q (w 0x1a608384b080cf 0xf3a036c0851181 0x8c2438bb116ba 0x32b46f087b6811b) (w 0x36944118293011a 0x55c0a88d97010a 0x92052cc230296 0x182432340a98846)) (q (w 0x2de4ea8024816b 0x99a05ec6090a8d 0x8c29340bf8c12 0x316011865c8183) (w 0x1962063c0230cc1 0x8c32d40c98046 0x36620e802481af 0x9206ec4270049)))) (q (q (q (w 0x8c2f940e18c4a 0x3c601185ee81cb 0x19b207dc0230be1 0x8c29440ff8046) (w 0x45e30482648207 0x2c0a08fc6090d3d 0x8c3ed41218046 0x49601187de8247)) (q (w 0x1d72095c0231355 0x8c3d1412d8046 0x4ee01183ee8267 0x21920a1c0230ee9) (w 0x8c43a41538046 0x58e01187e882bf 0x22120b9c0230fcd 0x8c44d417d8046))) (q (q (w 0x61601188ac8303 0x1dca0c9c60918a9 0x1ad4012419d8c12 0x6a6304842c834f) (w 0x920d6c02312d5 0x8c4bb41af9122 0x6ee13080248363 0x34ea0ebc609195d)) (q (w 0x182469a41db8c12 0x34e30480d283bb 0xfda0fac6090979 0x8c4cf42058046) (w 0x83601187ea8413 0x313a10ac0230711 0x8c4bd42218046 0x8a63048bcc844b)))))) (q (q (q (q (q (w 0x9211fc023093d 0x182463542478c4e 0x93e011852a8497 0x1dba12ac60919a5) (w 0x8c26f425f8046 0x98e0118a0284c3 0x92132c02304e9 0x8c0a242678c1e)) (q (w 0x9be3048c52828b 0x267213ac60914e9 0x8c2c442798c12 0xa060118a1684fb) (w 0x1d6a14dc0231441 0x8c09a42a18046 0xaae3048710826b 0x25f2156c02306a5))) (q (q (w 0x8c3d742c38046 0xb3630489668597 0x2e72172c0231639 0xe3401242e78046) (w 0xbc6011878e85df 0x2ec217ac02316c1 0x8c5c442ff8046 0xc46011837a8617)) (q (w 0x2fd218bc02317d5 0x8c5d643238046 0xcc60118b668653 0x9219ecc0f0049) (w 0x8c3c2433f911e 0xd2e62c80248687 0x9207ac60901e9 0x8c43c434f89e2)))) (q (q (q (w 0x8c3048c6886a7 0x36e01180da86ab 0x39a100c0230401 0x8c05d40e78046) (w 0xd6601186528177 0xb121adc02317cd 0x8c13642c58046 0x79601181e484db)) (q (w 0x1d2a1a2c0230689 0xd84012435f8c12 0xa6011802886c3 0x92011c0230079) (w 0x18240524025826e 0x29609d876c807b 0x24aa09bc17115a5 0x1b7415b43659b9e))) (q (q (w 0x95c091436b835e 0x58c29c8dc086db 0xdde47988f506e7 0x1e5409a8d6f0b3d) (w 0x11d4487413582c6 0x22dc0d688b486f7 0xdfe2be8d0686fb 0x22d21c1c07115d9)) (q (w 0xbd21c2c8b71946 0x6a40f642f584ae 0x6e415041a988d6 0xe3651581428713) (w 0x13343b040b98172 0xe564d38162871f 0x5e452585dd198d 0x28b41e08aee8737))))) (q (q (q (q (w 0x7b402e82eb038a 0x131c275839b119a 0xe6e2ee867b0bba 0x288a1d5c4750e6d) (w 0x92c1cd43af80f6 0xa0e14186108737 0x1721d9c0771445 0x14c428343b983da)) (q (w 0x1dea1e5c2ed0c06 0x2f4414e81550926 0x19ec33b844f0796 0x9042ee817102ee) (w 0x29f20b6c16d0736 0xcc2120c1710396 0x58c3b08aab098e 0xe6e0dc8372853b))) (q (q (w 0x50a1e5c62d02f9 0x2f7c0af43cf958a 0xec667083b087bb 0x5ba1efc7511a89) (w 0xbfc0b743e188f6 0x5e40ba81dd07c2 0x51c41543e382f6 0xa4c4d8893687cb)) (q (w 0x554298882b18e6 0x5e40e28d8307c2 0xfa61f1817b02ea 0x37744bf829502dd) (w 0x233c43985490b8a 0x8ec1d7803e82df 0x2554111880911e2 0x24dc5168d1707f2)))) (q (q (q (w 0x7c40a1897302de 0x360c2fe81dd131e 0xfa4481864d03da 0x5d4444855705e6) (w 0x5be263817b02f2 0x20ac61681491095 0x37720a4c4090646 0x240c3268d830382)) (q (w 0x7740a1897307c6 0x7c60bc817502f6 0x11c423c828f1c55 0x21cc2a4897f1bba) (w 0x29444b9857d119e 0x60c0b18aab02a6 0x7044d841838286 0x7b46c1805d07c2))) (q (q (w 0x5e40ba81f1038a 0x1ec23f41c182f6 0x15542ff83c10a32 0x23c44048d170aae) (w 0xfa0f8c16313ee 0x1c403d82fd17ca 0xd442d783a9074a 0xbdc2a9819d0326)) (q (w 0x23c41e0855705f2 0x524489407b838a 0x24bc0e281dd00f6 0x58c53589f703e2) (w 0x5e40ba888902a6 0x202468b816f02f6 0x155c2aa85ff07f2 0x11540e0893712aa))))))))) (q (q (q (q (q (q (q (q (w 0xd445a183a880f7 0x5e447885531796 0x58c4fb817b02ea 0x244c5a18c168293) (w 0x14e40d8840119fe 0x58c4fb81491266 0x19340f68d8303ba 0xf04478807b1206)) (q (w 0x24dc2ff83f912aa 0x5d40bd816f0382 0x155c2aa82f702f2 0x1ee2ab85590cee) (w 0x1820a4c5b906e5 0x3774565868704e6 0x25cc528852108fa 0x7740a1815312fe))) (q (q (w 0x295c44488cf10e6 0xf5c0bd817902ea 0x24841e08c73126e 0x79c1ac406180f6) (w 0x2aac3338db50b42 0x6441a9834914a2 0x54c0b1818318fe 0x244c6ae89330b72)) (q (w 0x38bc193842106a2 0x360c03081ed10d2 0x233c439854905e6 0x5e40ba8a571112) (w 0x24dc1e688f102f6 0x1ec49083c118e6 0xbfc1f2884a80c3 0x19340ee8e2f136a)))) (q (q (q (w 0x1ec4908061038a 0x5e40ba8a571112 0x121c1f2406182f6 0x248421489951096) (w 0x18452b888900f6 0x1860bd817502f2 0xeca03dc2231445 0x13b450e416f845a)) (q (w 0xe3467d41759436 0xae01589ca82f3 0x6120bdcacd1019 0x2bdc081418398ba) (w 0x9b44094193900a 0x1fec40387f3101a 0x49c1de419d8ff2 0x6c603082e3082e))) (q (q (w 0x49a0e0c06105f5 0x1845c2412780c2 0x79e0308b0483bb 0x28da008c0610021) (w 0x18452041f180c2 0x9ce0308b4e845b 0x333214ac06118f5 0x18450642f380c2)) (q (w 0xbe603086c885ef 0x28e217dc0611a41 0x1844f9432380c2 0xd660308aba864f) (w 0x2dda133c06104cd 0x1841ed43af80c2 0x36030800c8767 0x225a1edc0610875))))) (q (q (q (q (w 0x18400343e180c2 0xf8e0308642800f 0x378a1f2c0611a11 0x18409743e980c2) (w 0xd3e030834e825f 0xdca030c0610dfd 0x1aac48743ef8d22 0x10ac07c810d108e)) (q (w 0x35dc13f82c102fe 0xa3411d88b11986 0x9a13fc16d14c2 0xfc613f80278c9a) (w 0x4740ac808b0db9 0x17a413b8af9193e 0x243c6418c7d1aee 0x4dc49588cd07da))) (q (q (w 0x22e530823b07e2 0xd0c02e82cf0535 0xb042bd809f02fe 0x24ac14683971aee) (w 0x298411d83f1026e 0x343a045c1cf0116 0x9fc5518a7d03ee 0x22c530823b1986)) (q (w 0x4de09b8d0e813f 0x228c63e85b70735 0x90409b8a5506c2 0x29840458923013e) (w 0x22e49288cd0476 0x27e52a835f06c1 0x1c1858c750309 0x6e436e85a1002e)))) (q (q (q (w 0x18d431681bb18fa 0x25cc1a48ddd0c56 0x24ac348814302a6 0x249c46588cd013e) (w 0x248c14f89250116 0xb4412082d1051a 0x2f5a00bc2d3000f 0x4ec3d289230d22)) (q (w 0xa0c6ee409f924e 0x9431587ad06fe 0x2dcc562809f1962 0x8cc6bb814312e6) (w 0x1c67280170446 0x248c492808b124e 0x138c2538184800f 0xa1c128816b0592))) (q (q (w 0x232c43783810e4e 0x5e0a189ff123e 0x5c2d081b904e9 0x35c19c84390b0e) (w 0x18b42fe81e90f96 0x54c1a4814312e6 0x2494169828d124e 0x71404586911256)) (q (w 0xbf42244017800e 0x12403a840507ba 0x193402e8ba519fa 0xcd41ea81c5017a) (w 0x20143d9857b0782 0x88c11c80fb10fa 0x4ec35287a5002e 0x249c48f886f02be)))))) (q (q (q (q (q (w 0x1a444958007124a 0x1e41e840178116 0x5a012c8ed100a 0x2c3a003c007004e) (w 0xdc400bcb1b02fe 0x20a45df88ed045a 0x1c442381470296 0x27fc07980f9121e)) (q (w 0x614131805f0d4a 0x22c4466815f0286 0x1d3420a4007800e 0x9f41ee84310166) (w 0x6140248083060a 0x3134075402780be 0x230a045c38701d2 0xb745a4409f8c9a))) (q (q (w 0xb5c1ee41bb85b6 0x6ea04fc09f05b6 0x216446341bb879e 0x3cc4df83e5114e) (w 0xb5c317813d00e2 0xa240bf82db05aa 0x1b143ac86d30e16 0x26943fd41cf9186)) (q (w 0x158403c83c10af6 0x27dc4d383ad074a 0xb6416b86c50eaa 0x7a604f88d505ba) (w 0x22fa13ac35b0749 0x73e0f681cf03d2 0xe458f41e98376 0x7a445381d51a6e)))) (q (q (q (w 0xe604f81cf023e 0x22fa0ddc1bb114d 0x34dc2fd832504ea 0xf0408f82d905ae) (w 0x16d4079841a83d3 0x6ea0f8c36f03e2 0x27c0e7803903d2 0x61c1ca85668073)) (q (w 0xb5c01c81bb911a 0xe604f88d505ba 0xe40e7c28d14c1 0x235416e82d70376) (w 0x16dc57e4039813e 0x1e542b0859d0af6 0xb5c0a1816316e6 0xe446c82dd05b2))) (q (q (w 0x23540dd809f11aa 0xe616e82d7013e 0xb5c0a18b73179d 0x235401c88dd05ba) (w 0x54404b4039813e 0x1fc085813e813f 0x7a65a880be8377 0x64213ac3eb12e9)) (q (w 0x52c407427f890e 0x7360b881cc8507 0x1d5a14dc9df19f5 0xb0601c84cb0992) (w 0xbf418e813300b9 0x50435b813c8593 0xcb406442cf8072 0x72064c5810ac2))))) (q (q (q (q (w 0x2b6c33d42d183da 0x584606887685ab 0xcb405d42d782b6 0xb6601c852104a6) (w 0x181216dc0391521 0x14e41c442dd846e 0xa1a0d7c1af114a 0xb0c493431d97b6)) (q (w 0x612192c4c709d6 0xd0e165833981e6 0x7b471889271212 0x60e276818286b7) (w 0xd6a1b0ce3b12a1 0x37419c84bf0306 0x29605282c28307 0x1405b8bb705dd))) (q (q (w 0x37426281830026 0x1cca1adc00b0672 0x2dc1ad82ef038a 0x3740c18013000a) (w 0x26520c1c00b0672 0xc0a1adc1330742 0x299c25f8927098e 0x317403c803112a2)) (q (w 0x203c47b88b910a2 0x2142018c339028e 0x54401843038636 0x302018c0c3049a) (w 0x25421c0c92708ee 0x13b453388510346 0x22e425f84c70702 0x30c19c813b0eda)))) (q (q (q (w 0x40a018c0310306 0x38a411c89270f66 0x23dc25f84c705a6 0x57c3b686a50672) (w 0xf403d41a38276 0xfc326894305a6 0xc408b82770346 0x952018c1830186)) (q (w 0xd442ce85b70cee 0x14e43ca8b11098a 0x19344a1816302a6 0x2d8c4a48183049a) (w 0x1ee06183390062 0xa2c0fd81890d31 0xb2a0d1c039050e 0x242427689271c62))) (q (q (w 0x9de25f88b90606 0x45c13b8ceb12a1 0xce40188b63049a 0xc603d81830186) (w 0xa340aa8e310189 0x76c09289b91062 0x4ec3e181830016 0xadc0d789430c9a)) (q (w 0x1ee19c8b631292 0x87c1da875f0af1 0x250a08bc233031e 0x25241a88117035e) (w 0x1ec6048c3f022f 0x4c12682cd0cee 0x97426283511326 0xce45b180bd0062))))))) (q (q (q (q (q (q (w 0x19da03dc1830186 0x992092c2b715b6 0x308401f81b9177a 0x47c61c81251322) (w 0x13140c1864d1286 0x30c005807b06f2 0x33f2092c0310672 0xfc0af86a5177a)) (q (w 0x2c1bc81d5035f 0x47a13bc3390186 0x9dc0d785af1ab2 0x60c61c8c3f0bca) (w 0x2c1bc899304ba 0xc403d83390186 0xc400e81251212 0x1c6c1164031824a))) (q (q (w 0x49635283390026 0x33ec23683e91c61 0x4c200841f0966 0x1c6c1de41af9212) (w 0xe0c67e427785ee 0x1a9413b89270206 0x38c213bc4c713ea 0xbf418a845d075e)) (q (w 0x4940d78b5f04ee 0x4965fc89090026 0x8b213bc5791285 0xd1c13b42cb8966) (w 0xa2c1de853902fe 0x2c444ff82fd0c2a 0x10040a9814307ba 0x2f44a484251212)))) (q (q (q (w 0x60c19c801307ca 0x107c00983690382 0x249c71880ae84ef 0x28c41e081270eda) (w 0x250c18a81af077a 0x22e415d81b9040a 0xda40e0827704ae 0x30c20f842506a2)) (q (w 0x4c03883e51292 0xb2c26081830672 0x17c19c801300e2 0x31741628360835f) (w 0xe445c893510fe 0x60c01f825705ea 0xce40d78b631292 0xa4c41842779172))) (q (q (w 0x22e40c1836d028e 0x6e40168da68577 0xb60af81810d4a 0x25443b68325097d) (w 0x24245d2831b12c6 0x22e412b802d0c9a 0x1415d8c5d10a2 0x9dc0c18339035e)) (q (w 0x1ec08b80ec805b 0x13140c18b63017a 0x4c6048339035e 0xb419c82b5005a) (w 0x6e463182b880f7 0x4944a18705040a 0xb426283511292 0x50c4ff815f007e))))) (q (q (q (q (w 0xce40d78b6300f6 0x270c150407b8306 0x1ec32689430a72 0x252401684c506a2) (w 0x60c19c81af16c6 0x113c00e80b4805b 0xc4061818316be 0x113c1b3407b84ba)) (q (w 0xad4018807b1d0e 0x14e44a440318672 0x2b0c141885080f7 0x23dc0af86a50f9e) (w 0xc601888b9005a 0xc40a78b090309 0x9c419a82c08063 0x31406380c1142a))) (q (q (w 0x1b344b189730eda 0x2d609e812b063a 0x2062c0390379 0xe434c40018072) (w 0x45e01c869a81db 0x1392092c0390b95 0xe417441818072 0x6be01c87268307)) (q (w 0x1cb20dec03914a5 0xe434742058072 0xa0e01c869284ef 0x170a15dc0391731) (w 0xe433e42c18072 0x71e01c81c68597 0x36aa0cfc039033d 0xe46d842cd8072)))) (q (q (q (w 0xc0e01c841885d3 0x1b4218ac039148d 0xe426d431b8072 0x44601c8110864b) (w 0x103a10ac0390429 0xe42a043478072 0x8fe01c823e86c3 0x10fa1b3c0390909)) (q (w 0xe408c43698072 0x21e01c80868233 0xd4a18bc039062d 0xe413643538072) (w 0x39e01c80e684db 0xb12129c03904a5 0xe401342c58072 0xe601c808a804f))) (q (q (w 0x2dd2045c0910e55 0x179c54a40918252 0x51614f814486db 0xdc600783710459) (w 0x17a0cec19d101d 0xce41b8838180e2 0xe26079802e86e3 0x5a41b88dc71c15)) (q (w 0x25421cac7d706e2 0x2a425f439b8ed2 0x96413b81bc8153 0x71a090c2870242) (w 0x34942ce81c783d6 0x183463841eb86ba 0xa4c17f812302be 0xcac1c389de85ff)))))) (q (q (q (q (q (w 0x5360a68c228743 0xcdc00c84cb06d1 0x3ac07480c1015e 0x12438486c113ea) (w 0xcde3e48287063a 0x2bc00c810b0071 0x3ac09e87e30182 0x6636086a513ea)) (q (w 0x42c265860d0259 0x1bec13b818304b6 0x110406786b90d76 0x3a419d801b015a) (w 0xd82056c27101d6 0x7c26583350242 0x1f8c06080af0216 0x1b0c4b18779027a))) (q (q (w 0xa2413880ad0d7a 0x1f3438487e5018e 0x6624383370032 0x1a5a056c2931045) (w 0xdbc1ca40cf84ee 0x18842bc40e99b9a 0x95c0bf80548243 0x87c2fc85ac825b)) (q (w 0xbac09085791636 0x5a409682e105be 0x48642e81c502ca 0x27e149809f1041) (w 0x39ec01dc03b1abe 0x5a417085ad0bee 0x43474182ae825b 0xedc1ff80fd10da)))) (q (q (q (w 0x16b42f2803b011e 0x5a42ca81710356 0xbb417082df05d6 0xee038885d04ae) (w 0x3f635483ab1415 0x27c06b89730285 0xf04504862d01fa 0x4b40f0813902da)) (q (w 0x84c2bc857b0076 0x5a40dc8121042e 0x59442e82e105be 0x27e55b81e28077) (w 0x5a404f803b17e1 0x3340e2816505c2 0x193401789f08077 0x27e0b28b2701e6))) (q (q (w 0x7144f884750449 0x21b450584cd0c9a 0x3f601d8a09013e 0x10241e581551041) (w 0x282432689f110da 0x3f404f81650076 0x39c1b9403b838a 0x994036803e813f)) (q (w 0x307413240e7807e 0x1c7c16f81b901ce 0x594170803f0076 0x33f40f689f081cf) (w 0x1c407ec15f0d4a 0x4860b288c1113e 0x1a9409f80f3164d 0x12a45c8412d82be))))) (q (q (q (q (w 0x14e407982a1056a 0x2b143a8872f027e 0x57c0a188a90d4a 0x4840dc886d0622) (w 0x594073803b0e3e 0x230460e8165025a 0x4860b282e105be 0x8e410f8c33032d)) (q (w 0x48403c87fd00e2 0x4fe0b2803b01ce 0x4b20b6c175164d 0x3f2096c165027e) (w 0xd740dc82a10a72 0x4fc090803b0e3e 0x39c0b287510e5e 0x217201dc12d10da))) (q (q (w 0x57c352803b139e 0xee09f812d10da 0x39e04183090759 0x84196827704a5) (w 0x41c25383a50752 0x13342fe40fd8376 0x48614989b0820f 0x15209fc30302d5)) (q (w 0xa0c39840559806 0x21540d2885082cb 0x60e163898e82eb 0x18420cbc4e10bf9) (w 0xfa0d2c6710c26 0x8f401f41ab811e 0xb0414880d683c3 0x120c23e821500e6)))) (q (q (q (w 0x26d42148b3109c2 0x1f0c498887b0c5a 0x13840c1813b0faa 0xb4a039c94d197e) (w 0x7dc52a80d30766 0x25220c1c09d0452 0xd5c1a2803f0476 0xb4c0a88223101a)) (q (w 0x144445b81830532 0x1b4c5228147109e 0x1ce039813b006e 0x83465f418383da) (w 0x60c4838475122e 0x60c017890683c7 0x83407c8cbe841b 0x60c23a8906841b))) (q (q (w 0x8a62708cbe844b 0x253400e820d116d 0x2522106c1830452 0x23d41de82f90fc2) (w 0x8a617e88db060a 0x25cc11481c51281 0x10d421780710ee2 0x1240008749082a)) (q (w 0x117467e802110f6 0x1b4c5d280b300e6 0x33ec0f184a10ef2 0x834060876d1462) (w 0x61128183120e 0x1ce0008487105d 0xa2a059c0830595 0x17c38580711c66)))))))) (q (q (q (q (q (w 0x30dc4064183806e 0x78e11d82391292 0x8364ca8bc104bd 0x78c4d882259292) (w 0x441782931282 0x2532114c64d00e6 0x5f41e5862b0cf2 0xa20bec001105e)) (q (w 0x5f420084bf01e6 0x2f411489070526 0x44178073038a 0x3040508ade8053) (w 0x1cc0e28029098e 0x20bc11489070526 0x31fc11240298002 0x241c014894103c6))) (q (q (w 0x20bc14980730452 0xa4c10640298002 0x8ec4a48001105e 0x52c40683d91292) (w 0x6444ca84cf109e 0xa60398029122e 0xcdc08682570169 0xa4c498887b0032)) (q (w 0x1ce000882f090e 0xcd41c386670301 0x1f9406380c1087a 0x258c02389730eda) (w 0x10ac09e831b0d9a 0x121c149812b063a 0x2860a5817a808f 0x2bc060801b0071)))) (q (q (q (w 0x27fc3b680eb0512 0xa4c36689630d7e 0x11c08480a1090e 0xa401f893110f6) (w 0x44178073109e 0x1a9405581108037 0x1c2402480810d82 0x9345b482870f92)) (q (w 0x21ec00d88b7193e 0x121c1498029007e 0x245c4278001105e 0x2344a6401b80e6) (w 0x20bc00d8487136a 0x840d640018002 0x144150401b803e 0x302401f4029809e))) (q (q (w 0x11e0e5803e8073 0x17a027c0790bb1 0x13dc423405186b6 0x2363a7803e80e7) (w 0x8402483870535 0x17c0c88bf90656 0x243c0af8133030a 0x2e4435891106aa)) (q (w 0x23bc43183a08143 0x840288191132a 0x33ec0c2805f0092 0x23b422e815f17f2) (w 0x2ae0af827d17f2 0x2ac47980511245 0x2ae11781cc80a3 0x1b9205accb5007d))))) (q (q (q (q (w 0x243a05cc18b01da 0x42417240bd92f2 0x62c370828300fe 0x95c6af828b0522) (w 0x902060c0370e16 0x56c10740c78462 0x11d411f40eb82ba 0x14623a80508257)) (q (w 0x4ce29f81170efd 0x38620bdc10b0805 0x24c045417d8c9a 0xf0c26e81028117) (w 0xf1c18083a68207 0x1df407682cd0106 0x10041a886150a76 0x165c26384bf0982))) (q (q (w 0x13ac72883e88303 0xf343b0418b82da 0x72e45588b11172 0x7362a6854f17a9) (w 0x142c102847d062d 0x11d41a141e38206 0x17c0598184841b 0x896106805c8167)) (q (w 0x1a940a0814d04c1 0x2a402e414d82be 0x4d609a83768153 0x492114c0791375) (w 0x1da43d2847d0906 0xf34459813b0396 0x1162092c8b91156 0x9cc17e805d1c62)))) (q (q (q (w 0x1cac68e8b3515ce 0xdbc1b8802d0116 0x1d6435381f08397 0x22c0e58d1d19ba) (w 0x120c10a402d805a 0x13341c7842108fa 0x1142045c13b0faa 0x211a0e5c3cd01fa)) (q (w 0x1ca0f8ca671c76 0x1f1c0d0407389d6 0x3fa10ac3e7182a 0xee207fc5510a9e) (w 0x256c455422f8256 0x8f604181408463 0xc2410081bb04ed 0x2ec3b086a505b2))) (q (q (w 0x8c445b815f132a 0x22cc42d88b51156 0xf241e284028177 0x8fe27a84c08463) (w 0x2dcc16b80271169 0x266c44342418286 0x5760ae816110f6 0x309212dc14f1391)) (q (w 0x56c05c425f829e 0x1e45f040b98336 0x2f820cdc8ab00be 0x28541cc42719586) (w 0x37644e440af815e 0x51404d827390b2 0x4dc15f0d4a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704342625),(3,128657894269024),(6,810744151738220686),(8,98967590600851),(10,107212048482320),(11,93700384934126004598816793),(12,247617327665770370719444860953),(13,517972787932028935),(14,16980295867),(17,102265051545647),(18,100953571006987253626699850),(19,4206321569051259297826),(20,58830448975883),(21,119859250855983),(22,2821370977737024683744856171478401862886449202),(23,712730),(24,131956496031856),(25,70730204160208885702017159),(27,432),(28,106665178669102),(29,94018043199622),(30,113257415565327),(31,1425454),(32,12148170928),(33,517963990765748253),(34,128103306305670),(35,102815948431406),(37,14020088509202183315548),(39,7018337710537631101632428676096015),(40,1035951073422745687),(41,1288155947734974523),(42,1035951066040385583),(43,4888647568789136306613495990444237),(44,586846450401634976841080094856),(45,5301813265),(46,1753174),(47,14),(48,139104396075184),(49,563013181917323351),(50,8634058125027579355278),(51,563013732679770189),(52,104584702257691367991533587),(53,19194888206),(54,113262784274447),(55,130302598029450),(57,1139532216457232412),(61,8855491060922825105507),(67,193132550029904561722414415878),(68,936862535436583047),(69,37783212012043701418991707),(70,129205166882862),(72,119859249913883),(77,119860593377339),(78,139104060080243),(79,20605366676720917908702815054700265506),(80,8265123247396108304471),(81,8855419019270228926506),(82,6510313559),(84,990912324880449622),(85,129208052736173),(86,113259898847289),(87,106394327545140724812750936),(89,224855429963810),(90,1058470170803527726),(91,7158178972145177116786),(92,30829711536184471387717638),(93,594281949503860105449023692858),(94,1008926175781453851),(95,98968060182643),(96,284757039558888937585926881286),(98,264949393471234821048244518918),(99,1085493966584275117),(100,13873563895874768879689),(101,123707139162280),(102,16980435131),(103,247603725516224686323537100806),(104,896306371617738378730550288463),(105,9335133493862543491187),(106,207265659838520),(107,206715971502136),(108,120410819158130),(109,936862529195171882),(110,120410684416114),(111,936857583808274447),(112,14161436786),(113,123709488062488),(114,1657386792527724592),(115,1504258905692782599),(116,1058466873409667279),(117,166029410197518),(118,1823976541990764550),(119,70730241089747271422206090),(120,1657386792527921232),(122,116010557792371),(125,1657386792527921200),(126,454664764135704246773196207125198964801563),(127,208915598712892),(128,123616982111678016830898210),(129,1585335794821357645),(131,563013182588461147),(135,1035941726299480203),(136,222846737750257574251306500102),(137,12175256457150223441930),(138,116004315406350),(139,1841990940500246534),(140,15052993577442018517068),(143,15436898419),(144,62129319903257),(145,458802),(146,4868332964280543209563952390086714),(147,1013426478418354370),(149,37480906774665699647037527),(150,986382336437338246),(151,8670987648569691291822),(152,940906974040123966614305194044),(153,34458297014635613919461382),(154,579425459663894030720105799722),(155,76171219020333935068840108),(156,72846414644858892733243558),(157,413),(158,2342938),(159,247603725626923168463912583183),(160,2342926),(161,420),(164,4612203994514123972650),(166,123708884074543),(169,416),(174,138554169499683),(175,428),(177,424),(178,1472695771055865862),(179,873796743799586950),(180,124804368777350),(181,14905419600110310195234),(182,123709756563642),(183,62129319567377),(185,481935743771099215),(186,1135039057962623004),(188,5906292818),(189,2028466291749516060052333485318150),(190,1040454671707873338),(192,18582268726655054913111449876323181348351141124942262748463114),(193,1053944579131260978),(194,26),(197,76473229073770265968238778),(200,6510313560),(201,106394770294026689950908432),(202,1085495068646301872),(203,563013182588461085),(205,123708884074554),(206,76171182126821595641405456),(207,4237642504136466491770432380115204790121078818),(208,1085491219147604110),(209,767558189237413981697890992138),(210,4126059831139285923338622190640939315199574050),(211,986399381619105906),(212,8154433776309922652310),(213,113809185431598),(214,517972787932479526),(215,1824012830304206920),(216,68010157995617108115374222),(221,157236270325771),(222,1747451636638908488),(224,116561924391106),(226,1892466),(227,32945368614000418885812230),(228,132506722099345),(229,479173073694554328114105986992266096689179),(230,1657386792058101839),(231,16174669881),(235,1134986278787244048),(237,1135039055345377392),(238,1013429227600052418),(239,1053937981860438154),(240,132503030603822),(241,15054128499942016950351),(242,8117553744529989263402),(243,1085491219483205826),(244,1139531664017473651),(245,60149737269758787654810196241998233606),(246,1761394),(248,9335038905074483724316),(249,12618554814706702016582),(250,8302021239149329752179),(252,83572547854352),(253,1819518574713471015),(254,132505043869801),(256,745491),(258,1837523629186318408),(260,26391433527334),(262,14697635927),(266,76171219020333937753448590),(268,12987070839973862924305),(272,647215),(274,14698594401),(276,1504255607157899281),(278,8080606260471344087182),(279,4575306002766809038945),(280,18777373906753686220848848906372595718),(286,19193782279),(287,76171182131347190535766170),(288,69520097330096438881411130),(291,623994324019964650324212531314),(293,139104395567219),(295,106394770266998495654314081),(297,14315123814493904920648),(298,916151800253308249208303517746),(301,157245264052410),(303,123709689380891),(304,113262181187631),(305,745531),(306,56628003291150),(307,842269348861263986),(310,37783101309057959738073122),(311,579422134970316159343226077299),(312,1288153200968982586),(313,1288149352678121488),(314,1085485721588998279),(315,1751918947952836614),(316,134702188085363),(318,56630755123279),(319,6510313497),(320,6107144206),(330,98967926202503),(331,1612398074985766950),(334,1139511868378587216),(336,58830449360938),(341,76473413370052224239362163),(342,3948067152569081397327),(349,309519165997517732022256468002),(350,170436718387259),(351,8892267506061763010702),(353,193520556802135),(354,37782879916581337239511074),(356,127007486173272),(357,1842004685469474822),(359,1824115085355114530),(360,16980074610),(362,1139531665829879979),(365,2028456387322359838346022978994186),(366,1085495067505189033),(370,213006),(371,63779392602162),(372,15053106169082507141192),(375,8338874180054748971122),(376,1080977170467922012),(377,8892344074404938547394),(378,517972784979501082),(379,8302030249097497796802),(381,98967926202510),(383,63227824889881),(389,123155503644722),(390,59485062437019639940397353020015870024),(391,12027736546106405347334),(394,30225322435874200030887942),(401,8043622688235273388188),(402,15052993577442286829597),(403,98967590625448),(404,7464550728467797728579036809797680),(408,13577943169914582736976),(409,1585329197751697425),(412,155),(414,102816485163122),(415,102816485294194),(417,120403033522263),(419,34760307099634525471522845),(420,3416427),(421,581890458266250536891381235826),(423,4766908538978287266514120997920882),(425,15053106176229534081112),(428,8670983144970735247554),(431,9335133493862879035507),(432,34456525915544701768908806),(433,1396199457032552464),(434,1135030261601239129),(435,15052993577442018426905),(437,7158178969947227603058),(438,911200039874400410935493402672),(440,14698537099),(441,517973337956999210),(443,70730646877534465519370282),(444,8634062630277010899082),(445,1008926169338945623),(446,70730646787462470421659686),(447,13208386732862775025702),(448,143),(449,113812741693455),(450,886435798775119739300476305455),(452,1269847),(453,1855545175393804336),(454,343),(457,1058448728716075162),(459,9298244509318241452204),(461,9298239945236414136399),(470,1504245711217672206),(471,1013431426891710658),(472,72544183293550672729145510),(473,132503232192683),(476,933974),(493,72846082621489861283414185),(494,5839142982),(495,129205167063215),(496,5132043903511798943817614314750094),(497,1085466478256726191),(498,8670956116774357254286),(503,5111761502069503036140275435831338),(506,96768768532615),(518,1008926173499719770),(520,1085463728604979342),(528,68725987041368),(532,68725986951197),(539,563012082338488349),(552,1585329197751697487),(558,188022394642502),(575,16174686254),(586,3481903),(602,916151799441246122774821748752),(645,193520556695625),(657,1630431714076123171),(669,194620672491619),(671,194621209395299),(673,102815948423283),(703,13577312604388663763017),(705,196819494387753),(747,117270416639030957860732957),(752,1080994218401956012),(753,1135037413930541228),(766,68727195140188),(773,1035907082286850064),(782,1085463728806281351),(795,6493907013966452818001),(831,896344759624742151614636867626),(842,932341891634348167),(850,3514655),(851,3547451),(873,3547423),(874,3288653839),(875,120409073991837),(876,3187043),(877,85772107980828),(878,7158178969948368552070),(884,1585335794821431325),(886,19194306586),(896,139102986379445),(898,1080990361922691111),(901,3547447),(909,19194306647),(917,1080944184179867760),(921,15705358563),(936,129205704024239),(937,102265117949976),(944,6510313552),(946,3514715),(948,62128917250127),(960,8634112156672665083962),(965,4868055632764935815341953088061480),(966,1080983769819512859),(970,3481963),(976,1035924132972314758),(981,896312544523829383),(985,1080987069696835665),(990,1585329197751664657),(999,19193618461),(1010,206715971444761),(1057,199018853261347),(1067,8634058125027579117706),(1088,9298244509318241714380),(1103,13893132430),(1105,1139543212715163824),(1106,12550750355),(1141,9298140911124588765262),(1152,7895891089861858680847),(1195,14161502355),(1199,1360149213027319825),(1200,563012083009781840),(1204,1035951069798907993),(1206,783720353071489158),(1207,13577366650333038387277),(1208,1612345298024603689),(1210,968388282986668167),(1215,63779258556504),(1218,1035947773545725979),(1219,1135026965348057115),(1224,9298240006267967332527),(1226,6510280784),(1228,9298240005716868702286),(1232,8855473062466563088465),(1233,594245071879327059109264850984),(1235,3481959),(1241,623994626214575608730402488462),(1248,1360143715536330794),(1250,986406529451647123),(1251,1085496717980688557),(1252,157244794028188),(1253,1288149352678817839),(1259,1013423728900579470),(1261,1288155949748682854),(1264,130304208887976),(1274,3514721),(1276,873796744135131270),(1277,3514703),(1279,3449143),(1288,19193782319),(1292,9298244509318241820880),(1294,14765744323),(1295,11142315362309506465839),(1309,96768432914478),(1314,3547439),(1319,96768164479022),(1322,1139513522478481561),(1328,16174743727),(1329,9335119933581074186256),(1331,1139534415481421978),(1341,1035945575462789254),(1347,1049465168827113642),(1349,1612350795918393382),(1350,102816082509963),(1351,93469629595694),(1355,1053945129088696492),(1357,138548733771792),(1360,463918595878543377),(1362,1035930179346415643),(1364,132505715417264),(1366,132503299317935),(1369,1135030266030686301),(1372,932341891634372743),(1374,1040445877024571527),(1375,12416557208),(1377,19193782289),(1378,3449203),(1379,1630414672786972770),(1381,1711436585595797564),(1384,132502963200105),(1387,1035947767102824487),(1390,1507377),(1392,12550750259),(1401,1135037413930401964),(1403,9298140877039728304144),(1404,102816753819802),(1407,19194404878),(1414,1585335794821423133),(1415,20804059161),(1418,15436791923),(1421,8633913992245169733770),(1424,1666400589322010674),(1427,14698438810),(1432,14020088509751603503133),(1434,1058466322848465038),(1446,594278926635913260167079264398),(1450,1135020363647705166),(1457,1058466323049865370),(1462,8671005645373866885254),(1465,3449191),(1479,981897980947316763),(1482,139104395993293),(1485,1058466322915647686),(1488,130307229155533),(1490,19193847834),(1511,1612350795918622790),(1513,123708883189784),(1526,76171182131347190535807180),(1527,1085497266461343889),(1531,466993),(1532,3514711),(1533,8892389113150192607367),(1535,126458937524240),(1537,1035951066040360999),(1546,9298244509316563935374),(1547,12322906976431257542670),(1549,1049465171377447046),(1551,13651113095330943262770),(1552,9298240006267967209642),(1553,113259361722383),(1554,119859250954267),(1565,222108463186019),(1569,8486515704233438339277),(1571,129205704016046),(1573,132506990485680),(1581,927843788289327131),(1582,1080966175620202523),(1587,1080943082922696719),(1598,873801143859667114),(1603,120410080764051),(1612,702645111263797276),(1613,981868288160776281),(1615,120409074057373),(1616,126456253702278),(1617,13208386729564038815791),(1621,1135026963334570077),(1624,1139544862251368620),(1630,623994626140594960057253593254),(1632,792729753027223687),(1637,123155570753564),(1646,1058466322915647630),(1649,123159664853081),(1653,1139544862251368629),(1654,1085491219280551951),(1655,128104850071694),(1656,4746653365566915461945481910894726),(1657,9298167934925336166493),(1659,1080963428250927248),(1660,9335137989217176010933),(1661,188022394642514),(1662,19193847822),(1667,13208386729564038815782),(1669,76171181775491893016797263),(1671,76171219020333934464827560),(1672,927843781712404495),(1673,96768767614991),(1677,1135033558256984169),(1678,1058466322848489614),(1683,1035945026109628550),(1692,124806650757288),(1699,990912328102273181),(1700,1085463728873414798),(1706,120410617364555),(1709,66195846802871445708161179),(1711,170432020308024),(1715,837755302261776400),(1716,1035941169227751463),(1729,1035926881885814886),(1730,123707540848664),(1733,1630433370859986986),(1734,1085495067438088337),(1739,1008919572671488015),(1745,792729753027199111),(1767,1134990677303369817),(1774,1693417239149862968),(1776,9298086840441269624910),(1780,113260234137615),(1782,126454374121488),(1788,1053939631262097546),(1789,1135039612953878697),(1799,1008892634636607503),(1802,86447494243329625943932975),(1807,8855473062466562695215),(1809,76170370064718250629636177),(1811,10552618553244786483226),(1816,1080987070233444441),(1819,76171182131347190535807123),(1821,1139531116342124698),(1823,203417369329699),(1825,72846414743955678869184710),(1828,109412029908202684592807978),(1859,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577913 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x78a0a2c007007d 0x21ac488891d0166 0x2ce09d876d04c6 0x302141c1511039) (w 0x20c082828b02b6 0x17c0c2822113fe 0x3062ad82570286 0x5fc14482930505)) (q (w 0xfc3fc8239043e 0x8844ff807100f2 0x306060814300be 0x48c62d81470159) (w 0x3044558257030a 0x2e414540c1838a 0x2e612b8d5f020a 0x282130cde904c1))) (q (q (w 0x1740c280bd08ea 0xa0e0c2864d04be 0xa1e02f83831329 0x95c0bf8b0f1b09) (w 0xf9400381831636 0x27fc03880f3113e 0xdc40a1805f030a 0xa1e16482868523)) (q (w 0xf940c1825702fa 0x61403880f3113e 0xa4428f837100be 0xc2a0bec2830182) (w 0x22c412b80f91996 0x55c0aa89008523 0xf9c533819c8533 0x33ec1de89d70802)))) (q (q (q (w 0xf9414882990592 0x1c403b80f3113e 0x57c02f818517f2 0xa0c326805d0182) (w 0x1720bec17d007e 0x1934060828708ea 0x1f92060c1c502fa 0x2474316829301aa)) (q (w 0x18ac17340d5904e 0x6000892482fb 0x37b20cec4f70cf5 0x1c140c3884d12be) (w 0x95c17a828b01f2 0x50c4ff80010386 0xa0e0608037148a 0x9b6496826d128d))) (q (q (w 0xa8c18a80ff1279 0x61c11582270516 0x4240ae826d143e 0x3fc106892681ff) (w 0x27fc09d87d50002 0x2e9401b8a450286 0x57c3528cfd0102 0x362c26040ff807e)) (q (w 0xc52136c4f7033a 0x3174115c22b044e 0x212450f81870516 0x20407f826d109a) (w 0x33f43e780f30212 0x17400081c3174a 0x1a9401f828303da 0x29140a189ff02be))))) (q (q (q (q (w 0x3040a98349006e 0xa465d283b881ff 0x244414580810455 0x1e3450f818704ca) (w 0x70c4c2810d0212 0xdc522814313fe 0x3040af86a50522 0x3fc01f82830002)) (q (w 0xefc3d587a081ff 0x16f40df83728507 0x2e429c861103f6 0x357c145801f01da) (w 0x27fc0ff815d00be 0x4140848143158a 0x2b1412b825504ae 0x1a00fc0c10286))) (q (q (w 0x7c0f6805d041a 0x168200fc0ff0002 0x1d8422882a50226 0x1db439d82e90262) (w 0x54c1a4813b0faa 0x9ca05cc5b91222 0x2e4165805f00ea 0x261c43585b90afe)) (q (w 0x42400f89850f1a 0x3fc0038001021a 0x57c352813b0f4a 0x2afa00fc1850182) (w 0x26842f08331028e 0x6740a584c10722 0x1e944a18aa509ee 0x2e607980c10276)))) (q (q (q (w 0xd442d181bf0345 0x100471d84c5106e 0x95c29c86150c22 0xd240a18ac513fe) (w 0x7b4112411382a6 0x41408481130263 0x2e605c80f301f2 0xcc4315828d1bb9)) (q (w 0xf6419984c70cf2 0x1e34612814b1006 0x1db408680b9130a 0x30409d87c30f4a) (w 0x1c000801f030a 0x604228401f81fe 0x95c11f836f11e6 0x41408480f3023e))) (q (q (w 0x1db44a18877125a 0x2b140af89fb0276 0x5f205cc9470286 0x38ec07fc6790802) (w 0x4c412b80b909ee 0x3044c28aa501e6 0x2e600f80c11246 0x26540f2866706c9)) (q (w 0x52c17887b3098e 0x95c0dc82a9028e 0x3e40ba80370d4e 0x8fc1b780ab1842) (w 0x7c060811f01e6 0x30940a380d48157 0xc32055c10d0156 0xd4c29f848308fa)))))) (q (q (q (q (q (w 0x2dcc05982cb0efe 0x434488886b0286 0x4ec3d2857d12de 0x17c0108a8a8167) (w 0x860a18b730312 0xb2c059811906a5 0x24442be896f0042 0x4c43c6898710d6)) (q (w 0x1e9405c810d0b2e 0x2ae00f80ab0276 0x87c11c87b30539 0x1c4146817f07ca) (w 0x27fc02f8d5f0516 0x95c0798b270286 0x298c1a882288167 0x67447b814b0982))) (q (q (w 0x2cc62e802d09ee 0x2c9c0af89fb0b2e 0x30408f80ab01e6 0xa72016c257003e) (w 0x52c40183d9057a 0x434016878d184a 0xb6055814313fe 0x4c43c689110255)) (q (w 0x198c01681ed00ba 0xb605c810d0156 0xd441b7814b0049 0x211c49380f3047e) (w 0x3fc0f8402581f2 0x47c12b802500e6 0x57c4fd80f901e6 0x1c41f288ec804b)))) (q (q (q (w 0x7b402e8cfd004e 0x2f40af86a5004a 0x30401688cd10de 0x2e408680f3003e) (w 0x35a41454025830a 0x7c097802d8442 0x940a189ff007e 0x1ce12b80c1023e)) (q (w 0xfc0868ad70515 0x95c060814313fe 0x1ce0128073030a 0x2ae153822b1381) (w 0xb447988ef11ee 0x884038808107ca 0x3cc0848b2700be 0xdc522814313fe))) (q (q (w 0x2ce0af86a50522 0x17c14580810155 0x26143c68ad71222 0x50c4ff810d0212) (w 0x2ae0608037148a 0xa4205cc1610265 0x7c03980b30156 0x940af86a5007e)) (q (w 0xd3c53d401f8182 0x227c68e8b350382 0x5fc0e78288804b 0x27fc02f8071043e) (w 0x7c039c23b0286 0x2ce56883728157 0xa240a581510db5 0x27fc038841102fe))))) (q (q (q (q (w 0xafa06ac14300be 0x251a047c3eb011e 0x24b455282c504da 0xa2c0ad8ad7030e) (w 0xbd412b80f3021a 0xd240a189ff0386 0x272a07fc0c102a6 0x3fc0af86a50262)) (q (w 0x4c45c74113807e 0x3fc0af86a51422 0x2fbc2db80da8233 0x9240e1811907d6) (w 0x1a9407f81130522 0x4055803f02be 0x344c14540ab803e 0x3fe0a189ff00be))) (q (q (w 0x44e00f823b04ae 0xf941e0837b1329 0x1c4028889f057e 0x44c0f6805f00ba) (w 0x30400f823b0156 0x1460c2810d01e6 0xb4145812f15ad 0x4340a189ff007e)) (q (w 0x2ac0c28257023e 0x158a016c0c100a2 0x2e3c56b880303fa 0xf941304113930a) (w 0x2e4089805f00e2 0x17c5b9808100ee 0x8842cb80c10286 0x434084810501e6)))) (q (q (q (w 0x1440168c47007e 0xb60c2801f0156 0xfa028c23b01fd 0x95c060805100aa) (w 0xfa00fc01f005a 0x211c003805f1c1e 0x452003c02d01f2 0x23b41f28b6300e2)) (q (w 0x20a4671805d04fa 0x248c466814703da 0x2f442380070182 0x7c01680f301f2) (w 0x9640e34007830a 0xd4430a82a10b3a 0x131c25f84c10802 0x22ac05d8451115e))) (q (q (w 0x2b1409d876d1162 0x22e40a983490286 0x22dc02f801b0f02 0x7e0608007116a) (w 0x341c199832f0649 0x21c08b811106fa 0x60c58d825902fe 0x216c45984a106e2)) (q (w 0x50c5b9813b0eda 0x1c43c0802903fe 0x22d445b805f0036 0x120c129402d873a) (w 0x21c13b87bd0666 0xb4457820100a3 0x17c00d801f073a 0x216c45987810052))))))) (q (q (q (q (q (q (w 0x1db445b88b1116a 0x1c45c80c10276 0x2a200fc0f303fe 0x72c26388af0482) (w 0x22cc455876908a2 0x1a9409d876d10b6 0x3cc45c815f13f6 0x1c09888b08053)) (q (w 0x8640108086805b 0x804117813b0eda 0xa41ce802d115e 0x22cc00f805f0092) (w 0x30445888b510b6 0x6140ff80071172 0x96412880c4803f 0x27fc02f828b0102))) (q (q (w 0xdfc45b40558286 0x22d40c3814316e6 0x9ac1b040a98182 0xa24040807d0157) (w 0x2e60c2805f0516 0x7c01f81870152 0x3040a189ff116a 0x2e200fc0071172)) (q (w 0x50c4ff88b5030e 0xa22054c0c1000e 0x5fc03a80ab8156 0x12406a821f0ff2) (w 0xb407f809100e2 0xfc11d818500be 0x1c0a189ff0152 0x1fe2048c01f005b)))) (q (q (q (w 0x344403b857b0392 0x341a054c0c1070a 0x8740bf81b90166 0x2a401f823b043e) (w 0x22d4048805f00e2 0x1c0a18b73116e 0xa2a00fc01f0182 0x1240c380810156)) (q (w 0x24401080508123 0xe741f288af0402 0x3cc01480710092 0x1db44ff818500be) (w 0x22a445c813b0286 0x30445a885b1166 0xb400f80071162 0xa60f181248043))) (q (q (w 0xe2c3de83670ea5 0x62436a8087022e 0x30445a885b1166 0x7fc3b680071162) (w 0x1a940a389c8805b 0x3cc45483e502be 0x17c0c2801f00e2 0xa4c40e4051800e)) (q (w 0x22e4016828900a2 0x1240a189ff0276 0x57c35289c9073a 0x7c1f288af0402) (w 0x1c40c280f31152 0xaa016c00700be 0x2724016803f0296 0x1a9400f88a907ca))))) (q (q (q (q (w 0x17c03880f302be 0xa2015c007030a 0x8e407f8259022e 0x2b0c11e803f0ff2) (w 0x12401588ab1a22 0x216c459818500be 0x7c2cb88b1116a 0x1a9409d876d0042)) (q (w 0x7e060800702be 0xa5c1de402180e6 0x1fe40e483eb0af6 0xfc0c38d1100ee) (w 0x2dcc02f80710042 0x1c06088b50286 0x2440a04007803e 0x7e369870b027a))) (q (q (w 0x3cc03883e504b5 0x22a4003818500be 0x22aa010c15f0d4a 0x1a94010802984e2) (w 0x2fb2010c00702be 0xdbc2d6818b1742 0xac1ac8b148057 0x30408f800702da)) (q (w 0xb60aa80068057 0x1260c2825f000d 0xe04012402b8056 0xac0f680c11886) (w 0x11ec0904025800e 0x98c3c68985104e 0x94016805d030a 0xac01080c103da)))) (q (q (q (w 0x210456187f0804b 0x95c07f8239029e 0x61407c815f0d4a 0x1c0a6803f0057) (w 0x210441b8026805b 0x7b402e814f13b6 0x57c0c286a501f2 0xb400384a10182)) (q (w 0x9e013805c805b 0x84012802d0135 0x960a780068043 0xd0404a823b0329) (w 0x2e6c07483af02ae 0xf9c1b88bfb19ba 0x1c0b6819b00a3 0x5b4028802d0042))) (q (q (w 0xfa010c0070042 0x84024402d94c2 0xefc2de8ac68043 0xdf44b882fd02d6) (w 0x1d407683610f02 0xa2413581570ff2 0x3dc0388b1b02fe 0x60c0c2805f0162)) (q (w 0x2dcc01b870b06e2 0x1c0a983490286 0x30445a885b1166 0x20ec0148021116e) (w 0x57c35288b9004a 0x5c40a4029800e 0x1a9402f87cf00e2 0x8401b870b02be)))))) (q (q (q (q (q (w 0xa4003815506e2 0x7b40134017804a 0xac0298c5b106e 0x1a9425081850f9e) (w 0xa400380c102be 0x8a00bc017004a 0xfc003802502ae 0x2a1a00bc0170047)) (q (w 0x4e40ca82bf042e 0xf9c01080c10476 0x5e00b8023000e 0x61462d8ac31acd) (w 0x5c0ab815f0d4a 0x1e0248025000e 0x251a00bc4c70ec1 0x61c30587050432))) (q (q (w 0x11d4057839a8043 0x307a011c2c311d6 0x25a2012c8f316aa 0x10a46e740278c9a) (w 0x35541504029932a 0x50c56286150802 0x9e0138ce28057 0xfa024c47b05fd)) (q (w 0x75401f40518472 0x1ce049803e80a7 0x25b203ac18d007d 0x86c01f408783fe) (w 0x24e11b803e8123 0xfa04ac1ff03bd 0x8cc01f409b83a6 0x2ae10b803e8153)))) (q (q (q (w 0xfa04cc1ff0131 0x63c01f40af8426 0x2ce11a803e8163 0xfa05cc211007d) (w 0x2a3401f40bb8f42 0x30614a803e817b 0xfa06acc7d007d 0xbec01f40e9997a)) (q (w 0x3de6a4803e81db 0xfa07cc3f5007d 0x368c01f410599de 0x4366ad803e8213) (w 0x33da088caad007d 0x99c01f411383fe 0x36006803e822b 0xfa08bc393007d))) (q (q (w 0x7fc6fc41198556 0x49630e803e8243 0xfa095c3e1007d 0xf8c01f412f9572) (w 0x4e6660803e8267 0xfa0a6c34b007d 0x264401f410f821e 0x57634a803e82b7)) (q (w 0x2a5a0b5c751007d 0x1b7401f416d83fe 0x31e063803e82fb 0xfa0c0c36b007d) (w 0xb7401f418396da 0x6261ef803e830b 0xfa047c08f007d 0xa0c01f40ff81fe))))) (q (q (q (q (w 0x15442a58610807f 0x23e0f0808e8317 0x215a03dc07b1285 0x17044d1418d99e2) (w 0x656561880c831f 0xada0cdc29f000d 0x60c038800715fe 0xaca0c1c00700a6)) (q (w 0x1415b84b703d2 0x14c2da815b0306 0xdc3698007023e 0x67616880068307) (w 0x53408b8375048d 0x2a4048810d00ea 0x14c01c833f1a72 0x60c0ce800702b6))) (q (q (w 0x2d403981688073 0x43c1b7803f034e 0x2d408f800700a6 0x23da01fc00706de) (w 0x4ac3d9829d1c4e 0x3cc05780510172 0x4641af82b505a6 0x1d60038145008e)) (q (w 0x229405ac2791961 0x1c03a85430566 0x45e1d1814080eb 0x1d601b86d300e9) (w 0xd446a3412b8072 0x16e42fe85a1098e 0x9540158539128e 0x1e5408d8c9f049a)))) (q (q (q (w 0x1c0a18ac502c6 0x2714039812c8237 0x2f3c1a882fd077e 0x58c4d385390542) (w 0x536003809b0372 0x5344a385b9032d 0x3243c5414d844a 0x160c12885bf0b82)) (q (w 0x9541b981db0dd2 0x5344a1895100f6 0x40a2811b02ea 0x269c09d87c30eda) (w 0x6e40a18ac502c6 0xa8408b8bce8193 0xdc36985390cfe 0x45e0b18795134e))) (q (q (w 0x5364a3843711e5 0xe7c0a04117822e 0x254403d84290542 0xdc369811711ee) (w 0x40a2811b02ea 0x248a064c0c90372 0x88c1b6411787de 0x5fc54780910356)) (q (w 0x1b5c0ba414186fe 0x251c2dc862d1662 0x9520b4c0070282 0x1f543d2816915c2) (w 0x2b140b189a70276 0x1a0b4c0070286 0x88c04841838dae 0x15f41bf832902fe)))))))) (q (q (q (q (q (q (q (w 0x58c4d3813b0f4a 0x11f40c74091829a 0x1ba42c182511662 0x9540ed81030a16) (w 0x23dc4a1895100f6 0x4ec3ea876d0122 0x50c5628163134e 0x5a40c181750123)) (q (w 0x4ac0648001028a 0x54441a40c98072 0x4ae15b80068207 0x1a08bc1171249) (w 0x744003414d84ba 0x60e0ec800682d3 0x1a029c053000d 0x47400340b7816e))) (q (q (w 0x63e1588006823b 0x1a0cbc2b9000d 0x11c00341a3856a 0x26e04d8006808f) (w 0x1a0d3ca55000d 0x255c00341ab95f2 0x2f605e8006837f 0x1a06ac0d5000d)) (q (w 0x321c00340e981d2 0x43608680068387 0x1a08ac115000d 0x23400341c78646) (w 0x46608c8006811b 0x1a0e5ce87000d 0xbbc00341cf938e 0x74e19e800683a3)))) (q (q (q (w 0x1a087c10f000d 0x74003415b82b6 0x38e0718006803b 0x1a0b5c16b000d) (w 0x5f4003416d82da 0x31e063800682fb 0x1a0c0c181000d 0x66c0f540cd819a)) (q (w 0x660cd801883ab 0x7a003c189000d 0x3740e8401f8336 0x17206ec17d016e) (w 0x2cc09c4189974a 0x17410681448167 0xe601c80c903da 0x33ea049c093025d))) (q (q (w 0x343a064c05d08ea 0x6a4380412f88fe 0x11fc01680f91552 0x4740968cf90632) (w 0x3e601c8b150136 0xc9c092c6ed0249 0x1b4c01c80c701f2 0x26c08e812d006e)) (q (w 0x1b4c09240f981e6 0x31c07c812f006e 0x26c08e812d0072 0x3e60d1805301e6) (w 0x10040a2838d0191 0x1ccc07c81ed03a2 0x7b402e838900a6 0x4cc07f40f981f2))))) (q (q (q (q (w 0x93401c817d029a 0x44405f40ff81f2 0x3e407f8005023b 0x2a8440240ff8072) (w 0xe34064892311da 0xde40f6840100ba 0x2dc08a80b30126 0x26c07c818f01fe)) (q (w 0x432049c03900a6 0x24c01c812b08fe 0x24e0a680d28073 0x57203ac08d00e9) (w 0xd92019c0730066 0x388a059c0270292 0x2cc4ca81910296 0x2a6c05940b7828e))) (q (q (w 0x32ac0c8804b0666 0x4ec3ea876d016e 0x9540dc8001022e 0x50c56281a3049a) (w 0x2ce01c811f02b6 0x2de57b804b1025 0x41a059c0750165 0x32648a89470b72)) (q (w 0x5d40a3814b049d 0x3260a080c881a7 0x32412a824d032d 0x47c0ad8001028a) (w 0x58c4d3813b0f4a 0x34a064c143158a 0x56c09d876d0122 0x56c0008145023e)))) (q (q (q (w 0x1d405980c9023e 0x2460ce80758072 0x7b402e871b0319 0x74c19380a90066) (w 0x14c023810f0072 0x4ac01b86d300ea 0x2ce0e688ee8067 0x1db403a80230771)) (q (w 0xcc01c80910276 0xcc04681448067 0x392447b40338672 0x62203ac9431232) (w 0x3f2048c0370da6 0xf343b484510a46 0x4ec3b680370da6 0x58c3ca815f13f6))) (q (q (w 0x2ce09d87a50166 0xdda064c20103a9 0x11fc00340d39332 0x6441640078066) (w 0x4a443b892d122a 0x16dc0dc815906e6 0x228c06a828d034e 0x5140ce800105a6)) (q (w 0x1c063803908fe 0x66019808f0066 0x23e23f81370059 0x64063c033018e) (w 0x6e409a4019800e 0x445180d50b6e 0x1c00c80390066 0x31c0ce803308fe)))))) (q (q (q (q (q (w 0x14e40644007800e 0x58c3ca8947129a 0x6601b86d30376 0xd7429c80e703a9) (w 0xc4c1c083bc8067 0x1c0e582f7075e 0x2ea01cc17d162a 0x12fa01cc0390702)) (q (w 0xc7c1de81b105ee 0x1c01c8073162a 0x14c077817c8073 0xe458a80bd0256) (w 0x13ac16a84c08177 0x340608108818f 0x2b0c0fc8122801b 0x1a940aa81a3049a))) (q (q (w 0x34c003815702be 0x14c00380c70372 0xd2060c0390256 0x312c1a680af0172) (w 0xbcc1d785e31432 0x118c23380c103ce 0x105c063804708d2 0x2f4029826f06f2)) (q (w 0xe405d80050256 0x2240e04035800e 0x36425f4039824e 0x1cc01c408989ce) (w 0x1ccc0f680dd1886 0x2241b8803f0256 0x26c06e4039800e 0x2260708196807f)))) (q (q (q (w 0x234399803f0255 0x74c006403f806a 0xd401f8047001b 0xc1bc80890702) (w 0xd401c808d007e 0xb40da81848007 0x53408c832707ce 0xb600380470346)) (q (w 0x5f4039831f00c9 0xc0468b15005a 0xd604981a2805b 0x4cc2358d2707b5) (w 0x53406189f9064e 0x2e5458a81dd0346 0x1c046817d006a 0x68a01ac09b008e))) (q (q (w 0x4740d14039816a 0xb401a80050072 0x293a016c047011a 0x245a01ac2d31942) (w 0xe648a891d0292 0x5d401a80710501 0xc9c003814f0152 0xc401c81a3029a)) (q (w 0xb402381b902fa 0xd60018007011a 0xc7c0aa81f300b9 0xd4039806505fa) (w 0xc046815f17f2 0x15c579403f800e 0x2bc07486031836 0x85472180730156))))) (q (q (q (q (w 0xc046803f07ce 0xfe0168047000e 0x2b0c00c80d11015 0x57c352823d032a) (w 0x41200cc1630f2a 0x4bc0ab8397012e 0x26c023803508fe 0x1c046803f005a)) (q (w 0xd601c8918800f 0x68c01cc041017d 0x6403a4041800a 0x1a940208051032a) (w 0x34c0b1879502be 0x23c04681b9006a 0x11c016803f000e 0xe0958003011a))) (q (q (w 0xe0400640078302 0xe0238003000e 0x1e0af86a500d5 0xe19c80030255) (w 0xf72006c4b51001 0x17422e837b0812 0x2af200cc15f17f2 0x5340be83210762)) (q (w 0xb4c05780a901da 0x48c145828d02fe 0x68c12680370e16 0x512016c0530006) (w 0x8e0af89f50046 0x8c003814f009d 0x9bc01c8051001a 0x26c126864d00ba)))) (q (q (q (w 0x1d9400180cd0346 0xb40a18ac502be 0xe04527400780a6 0x53419380b10152) (w 0xc0d18047000e 0x1e0958003038a 0x37ec19381110345 0x11c0038003019a)) (q (w 0x15ac1de400780a6 0x1e003812a8047 0xc016c64d0121 0x326a001c00701e6) (w 0x1d844ca8c99099e 0x81408080d6800f 0xf4c1eb82270bda 0x83c0e08705085e))) (q (q (w 0x1c418980eb0416 0x1c1e083bb076e 0x90c18582d3051a 0x66400e81510296) (w 0x58c24a813b0f86 0xc0a18ac50316 0xe40438b4c8073 0xe600e81b90006)) (q (w 0x394078857d1c3d 0x55c04383bb0782 0x1e9400280390062 0xe600181c30276) (w 0xb4c00381b30c6d 0x52c121830b00de 0x257c305400782a2 0x1254611820f0e0a))))))) (q (q (q (q (q (q (w 0x55c003403f82c6 0x70c01c8099007e 0x7dc04a85a90baa 0xc04e85b713c2) (w 0x2fc00580050372 0x28a002c1a3049a 0x68a003cacb09ae 0x2dc6334039817e)) (q (w 0x4010820f00ee 0x1f540af89f5022e 0xd40b184950276 0x103440b83468083) (w 0x52c0ba8ab304fe 0x9340c581510616 0x55c0a18ac50346 0x300a023c11f1c6e))) (q (q (w 0xa12010cad70042 0x27d4010820917ee 0x9340a189ff02be 0xaec0cf40218346) (w 0x37742be84810912 0x175c36c853b12fe 0x18b4163861102c2 0x38c0ba8e15000e)) (q (w 0x840188b15029e 0x11c0d1824d0316 0x1e943e187d5158a 0x57c09d81430d4a) (w 0x5a471b80110332 0x1e0dc811f0b2e 0x33cc29c804b128d 0x4ec3ea811b0056)))) (q (q (q (w 0x40a18ac504aa 0xd1c02588868023 0x400880351566 0x62c09d87d5022e) (w 0x5d40a18ac504aa 0x93407a814b02ae 0x42010c1b90346 0x1040d181bf049a)) (q (w 0x2540b880210196 0xe400580070242 0x1e00281b90006 0xbc40148d0b1bc1) (w 0x248c6cb82648023 0x55c0ba81510022 0x52c01f40118006 0x4401f40218372))) (q (q (w 0x1400380210372 0x328a002c12b0006 0x1e4a3894d1a36 0x252008c2070515) (w 0xecc05f80610016 0xc09581a30496 0x11402c400b800a 0x2fbc0e482750296)) (q (w 0x23ec409815107d6 0x71c0db80588043 0x52c6c683eb17de 0x20140aa83628053) (w 0xf9401488030116 0x50c4ff85970bce 0x54405682888057 0xaa018c0851846))))) (q (q (q (q (w 0xf94014880703ae 0x1dc11180210062 0x9944e08071010a 0x50c4ff8163092a) (w 0x4aa010c003030e 0x73c010802b8372 0x202c1f280288043 0x1c4042807711e6)) (q (w 0x17c6c182450006 0x2c08f81cf0042 0xa12010c005162a 0x27a014c251051e) (w 0x14e40d6858300aa 0x269c443893d129a 0x68a018c18702c6 0x429c8611049a))) (q (q (w 0xe60a18ac5042a 0x8240f78863027d 0x9642c180c506e6 0x23d401288ef0a72) (w 0x1c404080850072 0xa4018862d00be 0x2b144ff8163134e 0x9600181870286)) (q (w 0x202c60a83eb1365 0x1c4042807711e6 0x96001802500be 0x6c2e0804d019d) (w 0x6e13283730542 0x2c00280210049 0x33b41f58192800b 0x6a005c3bd0782)))) (q (q (q (w 0x25d401e401b818a 0x88c089820b014e 0x760dc801d05a6 0x58c24a8add1381) (w 0x10cc1c381ae8043 0x3ec2fe877d0b0a 0x89c2e3853b01ca 0x18b459081a50c22)) (q (w 0x62c4ff813b0f4a 0x250c4a38143158a 0x74134802110ee 0x60c126814d02ce) (w 0x4ac0d581a30372 0xc0b18495000a 0x9ec675401d8b2e 0x2010c17702da))) (q (q (w 0x524000c80d02ae 0x269c003816f0056 0x6a003c02102c6 0x17c2c182590102) (w 0x254403d894904aa 0x9a4003887f126a 0x50c5628163134e 0x55c08b40078042)) (q (w 0xd442608035020e 0x12544af85a11016 0x131c2dc81630f2a 0x250c4a389410096) (w 0x1c015813b0faa 0x14001801d0042 0x6e0c38208800f 0x88c00ec1ab05a5)))))) (q (q (q (q (q (w 0x202c124801c8043 0x1c002805f00ee 0xac00d40078006 0xc00280070042) (w 0x1e06680058672 0x2c340248bd311d9 0x27d4326884100ba 0x308c002815f0296)) (q (w 0xc042800711f6 0x124081401b80be 0x17467e80771026 0xc0af86a50c9a) (w 0xc3c71f8164803b 0xdec19684570402 0x50c56280a10032 0xb3c61d402180ba))) (q (q (w 0x55c3f9880300c6 0xf94326805d0042 0x57c01686a501e6 0x1c400e839d0ab6) (w 0x17c03b808100fa 0x165c00180070036 0x80c06d4025800a 0x16e44b080fb0782)) (q (w 0x1682014c13b0f4a 0x68c1a8824d0022 0x1c2c0388003045a 0x460a98349006e) (w 0x19c13b84d10379 0x200c12c804b0b0a 0x840ab800d03ae 0x16e42a688430022)))) (q (q (q (w 0x1f41ce855b0052 0x2b1409d87d50102 0x3cc0a983490286 0x193401680770002) (w 0x6c00e805f004a 0x60018005000e 0x55c4938e31050d 0x17c326800118ce)) (q (w 0x6002801b0006 0x361f580230391 0x1dc006820d1009 0x17a006c05f00e2) (w 0x22040ab856b01be 0x1c00683e703ea 0x6c012864d00ba 0x360008003000a))) (q (q (w 0x1c403b82fd0015 0x4ec02f80190eda 0x10c401400b8c9a 0x6840ab87f106a2) (w 0x53c02f807100ee 0x193402e800d0016 0x6c00380030002 0x160e28001800a)) (q (w 0x672003c01f006d 0x1dc5ff400b8002 0x248c2108914801b 0x248a008c947004e) (w 0x174671801f0686 0xc01b800103da 0x7c0084019800a 0x400180370032))))) (q (q (q (q (w 0xa008c0050016 0x17a003c001000e 0xc0088007001a 0x1c4914003800a) (w 0x1e0a38002800b 0x71400280010261 0x294002400d8002 0x40f6805d038a)) (q (w 0x3400580071566 0x24000c00302aa 0x1617180008007 0x2003c2df0001) (w 0x4c0004009801e 0x3617080008017 0x2007c85f0001 0x2c01d401191a2))) (q (q (w 0x2312009c0090006 0x1314079864d005e 0x66002800d0002 0x6e000806d00bd) (w 0x5ec0b9843902f1 0xf241e2830705b6 0xb9460b83ad0216 0x1a9403489fb06ba)) (q (w 0x3c0af876517f2 0x14400a401d8022 0x7403880791476 0x5ac32688db118a) (w 0x230400c88c90036 0x4c00180010e56 0x5200cc00b0012 0x5c50e401d82ae)))) (q (q (q (w 0x4f200bc001119a 0x1a9400b88c90166 0x230446683cd02be 0x400d816b0e56) (w 0x5e00580030012 0x1314079805b0039 0x3400280030002 0x80401981ec800b)) (q (w 0xd240af89fb118a 0x40b588db02a6 0xab411883dc803b 0x1fc041801d060a) (w 0x23240b588db00be 0x40078011000a 0x1cac460801b002e 0x2c000801911ae))) (q (w 0x52002c0030012 0x2304038807901ee 0x4c0018001000a 0x1c1df801b00be) (w 0x2f8071001a 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h11 h15 h27 h31 h55 h59 h60 h61 h79 h80 h91 h94 h95 h96 h123 h124 h125
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577913 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3907,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,Z2064,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u15 Z317 15),Z4010,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1337 u94 94),(R u60 Z2239 60),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z626,Z4116,Z626,Z626⟩,Z1753,Z2371,Z3572⟩,⟨(R u27 Z922 27),(R u34 Z1910 34),(R u60 Z2655 60),Z3784⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3927,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u95 95) u119 119),Z2100,(R u123 Z2952 123)⟩,⟨⟨Z376,Z4030,Z376,Z376⟩,Z1452,Z2276,Z3333⟩,⟨⟨(R Z665 u79 79),Z4134,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1791,Z2446,Z3620⟩,⟨(R u18 Z982 18),Z1965,(R (R Z2724 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3949,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u96 Z1223 96),(R u34 Z2137 34),(R Z3012 u124 124)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1508,(R (R Z2326 u111 111) u125 125),Z3437⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31),Z4153,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31)⟩,(R u98 Z1828 98),Z2525,Z3684⟩,⟨Z1037,Z2011,Z2762,Z3854⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3992,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,Z2198,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4097,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R u98 (R u65 Z1692 65) 98),Z2345,Z3500⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z1074,Z2042,Z2802,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3911,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1151 u31 31) u55 55),Z2076,Z2912⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),(R u60 Z2243 60),(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R u15 Z632 15),Z4120,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1765,Z2380,Z3578⟩,⟨(R u27 Z937 27),(R u34 Z1917 34),Z2670,Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3931,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,Z2112,(R Z2963 u125 125)⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,(R (R Z1469 u31 31) u61 61),Z2294,Z3341⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,Z1799,(R Z2459 u16 16),Z3637⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),Z2736,Z3828⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3953,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1228 96),(R u98 Z2152 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z460,Z4084,Z460,Z460⟩,Z1520,Z2330,Z3460⟩,⟨⟨(R u80 Z816 80),Z4158,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u98 Z1838 98),Z2541,Z3703⟩,⟨Z1046,Z2017,Z2776,Z3861⟩⟩,⟨⟨⟨Z261,Z3996,Z261,Z261⟩,Z1288,(R u123 Z2212 123),Z3197⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z4103,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,(R u34 (R Z1729 u2 2) 34),Z2357,Z3522⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R u123 Z2622 123),Z3745⟩,⟨(R u18 Z1081 18),Z2046,Z2871,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,Z2086,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z342,Z4022,Z342,Z342⟩,(R u60 (R u27 Z1403 27) 60),Z2254,Z3318⟩,⟨⟨Z643,Z4125,Z643,Z643⟩,Z1770,(R u63 (R u15 Z2392 15) 63),Z3593⟩,⟨Z962,(R u98 Z1937 98),(R Z2695 u124 124),Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3936,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1212,(R u34 Z2119 34),(R u60 Z2969 60)⟩,⟨⟨(R u1 Z423 1),Z4056,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1490,(R Z2302 u61 61),Z3363⟩,⟨⟨(R Z695 u16 16),Z4143,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u34 Z1803 34),(R u80 Z2476 80),Z3644⟩,⟨(R u82 Z1009 82),Z1988,(R (R Z2750 u119 119) u125 125),Z3832⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u27 Z1239 27),(R u98 Z2163 98),(R u60 Z3085 60)⟩,⟨⟨Z492,Z4089,Z492,Z492⟩,(R u96 (R u80 Z1649 80) 96),Z2335,Z3465⟩,⟨⟨(R u96 (R u80 Z820 80) 96),Z4164,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,Z1852,(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨Z1058,Z2021,Z2782,Z3866⟩⟩,⟨⟨⟨Z300,Z4000,Z300,Z300⟩,(R u18 Z1297 18),(R u60 Z2226 60),(R Z3201 u61 61)⟩,⟨⟨Z615,Z4107,Z615,Z615⟩,(R u98 Z1736 98),Z2362,Z3538⟩,⟨(R u82 Z906 82),Z1893,(R u123 Z2634 123),Z3760⟩,⟨(R u18 Z1094 18),Z2053,(R Z2881 u55 55),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3921,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1176 u95 95),Z2093,(R u123 Z2941 123)⟩,⟨⟨(R Z352 u79 79),Z4026,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u96 Z1432 96),Z2267,Z3325⟩,⟨⟨Z653,Z4129,Z653,Z653⟩,Z1781,(R u63 Z2399 63),Z3601⟩,⟨Z970,(R u98 Z1948 98),Z2706,Z3809⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,(R u96 Z1216 96),(R u34 Z2128 34),Z2997⟩,⟨⟨(R u65 Z440 65),Z4061,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1498 u94 94) u125 125),Z2320,Z3412⟩,⟨⟨(R (R (R u15 (R Z745 u11 11) 15) u16 16) u31 31),Z4147,(R (R (R u15 (R Z745 u11 11) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u11 11) 15) u16 16) u31 31)⟩,(R u34 Z1813 34),Z2499,Z3665⟩,⟨Z1023,(R Z2006 u111 111),Z2755,Z3839⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u27 Z1251 27),(R Z2191 u59 59),(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R Z511 u66 66),Z4093,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u34 (R u1 Z1666 1) 34),Z2341,Z3491⟩,⟨(R u80 (R Z825 u79 79) 80),Z1860,(R u98 (R u82 Z2587 82) 98),Z3724⟩,⟨Z1069,Z2031,Z2789,Z3875⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4006,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1322 82),(R u60 Z2231 60),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z621 15),Z4111,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u98 Z1742 98),Z2367,Z3543⟩,⟨(R u82 Z912 82),Z1901,(R Z2643 u119 119),Z3764⟩,⟨(R u82 Z1115 82),Z2057,Z2898,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1132,Z2065,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u15 Z318 15),Z4011,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u27 Z1343 27),(R u60 Z2240 60),(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z628,Z4117,Z628,Z628⟩,Z1754,Z2374,Z3574⟩,⟨(R u27 Z926 27),(R u34 Z1911 34),(R u60 Z2656 60),Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2102,(R u123 Z2953 123)⟩,⟨⟨(R u80 Z387 80),Z4031,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1453,Z2281,Z3335⟩,⟨⟨(R Z666 u79 79),Z4135,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1794,Z2456,Z3632⟩,⟨(R u18 Z983 18),Z1971,(R (R Z2726 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3950,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1225 96),(R u98 Z2145 98),(R Z3013 u124 124)⟩,⟨⟨(R u65 Z452 65),Z4081,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1509,(R Z2327 u125 125),Z3439⟩,⟨⟨(R (R u15 (R Z750 u11 11) 15) u31 31),Z4154,(R (R u15 (R Z750 u11 11) 15) u31 31),(R (R u15 (R Z750 u11 11) 15) u31 31)⟩,(R u98 Z1829 98),Z2537,Z3686⟩,⟨Z1038,Z2013,Z2763,Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3993,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1282 u91 91),(R u123 Z2199 123),Z3177⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4098,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R u98 (R u65 Z1694 65) 98),Z2351,Z3503⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨Z1075,Z2043,Z2804,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3912,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),Z2077,Z2921⟩,⟨⟨Z332,Z4018,Z332,Z332⟩,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z2245,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R u15 Z633 15),Z4121,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1766,(R u63 Z2385 63),Z3579⟩,⟨Z940,(R u34 Z1922 34),Z2679,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3933,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,Z2114,Z2965⟩,⟨⟨(R u1 Z411 1),Z4053,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1470 u31 31) u61 61),(R Z2297 u61 61),Z3343⟩,⟨⟨Z677,Z4140,Z677,Z677⟩,(R u34 Z1800 34),(R Z2460 u16 16),Z3639⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),Z2745,Z3829⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3954,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1231,(R u98 Z2154 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z471,Z4085,Z471,Z471⟩,(R Z1521 u32 32),Z2331,Z3462⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z4159,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,(R u98 Z1839 98),(R u34 (R u18 Z2551 18) 34),Z3704⟩,⟨Z1051,Z2018,Z2778,Z3862⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3997,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1290 18),(R Z2218 u111 111),(R Z3198 u61 61)⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z4104,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,(R u98 Z1730 98),Z2358,Z3524⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,(R u123 Z2628 123),Z3756⟩,⟨(R u18 Z1083 18),Z2047,Z2872,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3917,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2088,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z345,Z4023,Z345,Z345⟩,(R u60 (R u27 Z1404 27) 60),Z2256,Z3319⟩,⟨⟨Z650,Z4126,Z650,Z650⟩,Z1777,(R u63 Z2394 63),Z3594⟩,⟨(R Z964 u91 91),(R u98 Z1938 98),(R Z2697 u124 124),Z3805⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3937,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1213 96),(R u34 Z2122 34),(R u60 Z2977 60)⟩,⟨⟨(R u1 Z424 1),Z4057,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2307,Z3385⟩,⟨⟨(R u80 Z701 80),Z4144,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u34 Z1810 34),(R u80 Z2479 80),Z3649⟩,⟨(R u82 Z1010 82),Z1991,(R Z2751 u125 125),Z3833⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1245,Z2166,(R u60 Z3086 60)⟩,⟨⟨Z498,Z4090,Z498,Z498⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2336,Z3467⟩,⟨⟨(R u80 Z821 80),Z4166,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1854,(R u98 (R u82 Z2577 82) 98),Z3719⟩,⟨Z1063,Z2025,Z2783,Z3868⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4002,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u18 Z1299 18),Z2228,Z3220⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,(R u98 Z1737 98),Z2363,Z3539⟩,⟨(R u82 Z907 82),Z1894,(R u123 Z2635 123),Z3761⟩,⟨(R u82 Z1103 82),Z2054,(R Z2883 u55 55),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1177 u95 95) u119 119),Z2094,(R u123 Z2942 123)⟩,⟨⟨Z353,Z4027,Z353,Z353⟩,(R u96 Z1437 96),(R Z2272 u124 124),Z3327⟩,⟨⟨Z654,Z4130,Z654,Z654⟩,Z1782,(R u63 (R u15 Z2401 15) 63),Z3602⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z2707,Z3810⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,(R u96 Z1217 96),(R u34 Z2131 34),Z2998⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3417⟩,⟨⟨(R (R u15 (R Z746 u11 11) 15) u16 16),Z4148,(R (R u15 (R Z746 u11 11) 15) u16 16),(R (R u15 (R Z746 u11 11) 15) u16 16)⟩,(R u34 Z1815 34),Z2511,Z3670⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),Z2756,Z3841⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3985,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1260,(R (R Z2193 u11 11) u59 59),(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨Z542,Z4094,Z542,Z542⟩,(R u34 (R u1 Z1668 1) 34),Z2342,Z3493⟩,⟨(R u18 (R u1 Z833 1) 18),Z1862,Z2594,Z3729⟩,⟨Z1070,Z2039,Z2793,Z3876⟩⟩,⟨⟨⟨Z310,Z4007,Z310,Z310⟩,(R u82 Z1323 82),(R u60 Z2233 60),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z622 15),Z4113,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u98 (R Z1745 u66 66) 98),Z2368,Z3553⟩,⟨(R u82 Z914 82),Z1903,Z2647,Z3765⟩,⟨(R u82 Z1121 82),Z2059,Z2901,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,Z2067,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u15 Z320 15),Z4012,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2241,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z630 15),Z4118,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1763,Z2375,Z3575⟩,⟨(R u27 Z934 27),(R u34 Z1912 34),(R u60 Z2664 60),Z3789⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3929,(R Z113 u11 11),(R Z113 u11 11)⟩,Z1185,Z2103,(R u123 Z2954 123)⟩,⟨⟨(R u80 Z388 80),Z4033,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1455,Z2283,Z3337⟩,⟨⟨(R Z667 u79 79),Z4136,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1795,(R Z2457 u16 16),Z3633⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),Z2732,Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3951,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1226 96),(R u98 Z2148 98),(R Z3015 u124 124)⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,Z1510,(R (R Z2328 u111 111) u125 125),Z3445⟩,⟨⟨(R u80 Z814 80),Z4155,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u98 Z1836 98),Z2538,Z3688⟩,⟨Z1039,Z2014,Z2767,Z3859⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3994,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1283 u91 91),(R u123 Z2204 123),Z3194⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4101,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R u98 (R u65 Z1695 65) 98),Z2354,Z3505⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨Z1076,Z2044,Z2805,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3913,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u31 31) u55 55),Z2080,Z2922⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,Z1394,Z2250,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z634 15),Z4123,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1768,(R u63 Z2388 63),Z3589⟩,⟨Z949,(R u98 Z1932 98),Z2680,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3934,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,Z2115,(R u60 Z2966 60)⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1471 u31 31) u61 61),(R Z2299 u61 61),Z3352⟩,⟨⟨(R Z693 u16 16),Z4141,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u34 Z1801 34),(R Z2461 u16 16),Z3641⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),(R (R Z2747 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3955,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R u98 Z2157 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,(R Z1522 u32 32),Z2332,Z3463⟩,⟨⟨(R u80 Z818 80),Z4161,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u98 Z1841 98),(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨Z1053,Z2019,Z2779,Z3863⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3998,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1293 18),Z2223,(R Z3199 u61 61)⟩,⟨⟨(R u80 Z592 80),Z4105,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u98 Z1731 98),Z2359,Z3525⟩,⟨(R u82 Z901 82),Z1886,(R u123 Z2629 123),Z3758⟩,⟨(R u18 Z1087 18),Z2051,Z2878,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3918,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1161,Z2089,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z347 u79 79),Z4024,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u60 Z1410 60),Z2258,Z3321⟩,⟨⟨Z651,Z4127,Z651,Z651⟩,Z1778,(R u63 Z2396 63),Z3595⟩,⟨(R Z965 u91 91),(R u98 Z1942 98),(R Z2699 u124 124),Z3806⟩⟩,⟨⟨⟨Z139,Z3939,Z139,Z139⟩,Z1214,(R u34 Z2125 34),(R u60 Z2978 60)⟩,⟨⟨(R u1 Z426 1),Z4059,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2309,Z3392⟩,⟨⟨(R Z722 u94 94),Z4145,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u34 Z1811 34),(R (R Z2482 u111 111) u128 128),Z3651⟩,⟨(R u82 Z1011 82),Z1997,(R (R Z2752 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨Z218,Z3960,Z218,Z218⟩,(R u27 Z1247 27),Z2170,(R u60 Z3087 60)⟩,⟨⟨(R Z506 u66 66),Z4091,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1659,Z2337,Z3488⟩,⟨(R u96 (R u80 Z822 80) 96),Z1855,(R u98 (R u82 Z2583 82) 98),Z3721⟩,⟨Z1064,Z2027,Z2787,Z3873⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4004,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u18 Z1303 18),(R u60 Z2229 60),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z619 15),Z4109,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u98 Z1739 98),Z2364,Z3540⟩,⟨(R u82 Z909 82),Z1898,Z2636,Z3762⟩,⟨(R u82 Z1108 82),Z2055,(R Z2884 u55 55),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1179 u95 95) u119 119),Z2096,Z2947⟩,⟨⟨Z365,Z4028,Z365,Z365⟩,(R (R Z1444 u91 91) u124 124),(R Z2273 u124 124),Z3328⟩,⟨⟨Z663,Z4132,Z663,Z663⟩,Z1789,(R u63 (R u15 Z2402 15) 63),Z3604⟩,⟨(R u18 Z973 18),Z1958,(R (R Z2721 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3947,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1218,(R u34 Z2134 34),Z3001⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1506,(R Z2324 u111 111),Z3432⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31),Z4151,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31)⟩,(R u98 Z1826 98),Z2512,Z3680⟩,⟨Z1027,(R (R Z2009 u111 111) u119 119),Z2757,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1267,(R (R Z2195 u11 11) u59 59),(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,(R u34 (R u1 Z1669 1) 34),Z2343,Z3495⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z2597,Z3733⟩,⟨Z1071,Z2040,Z2794,Z3878⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4008,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1328 82),(R u60 Z2235 60),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z624,Z4114,Z624,Z624⟩,Z1746,Z2369,Z3559⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R u60 Z2652 60),Z3773⟩,⟨(R Z1126 u94 94),Z2060,Z2904,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1141,Z2074,(R Z2911 u128 128)⟩,⟨⟨Z323,Z4015,Z323,Z323⟩,(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R u60 Z2242 60),(R u63 Z3267 63)⟩,⟨⟨(R u15 Z631 15),Z4119,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1764,Z2377,Z3577⟩,⟨(R u27 Z935 27),(R u34 Z1916 34),(R u60 Z2665 60),Z3791⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1186,Z2109,Z2958⟩,⟨⟨(R u80 Z399 80),Z4051,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1464,Z2285,Z3339⟩,⟨⟨(R Z668 u79 79),Z4137,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1796,(R Z2458 u16 16),Z3635⟩,⟨(R u82 Z997 82),Z1980,Z2733,Z3827⟩⟩,⟨⟨⟨Z194,Z3952,Z194,Z194⟩,Z1227,(R u98 Z2151 98),Z3016⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,Z1519,Z2329,Z3452⟩,⟨⟨(R u96 (R u80 Z815 80) 96),Z4157,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,(R u98 Z1837 98),Z2539,Z3697⟩,⟨Z1044,Z2016,Z2768,Z3860⟩⟩,⟨⟨⟨Z249,Z3995,Z249,Z249⟩,(R Z1285 u91 91),(R u123 Z2210 123),Z3196⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,(R u34 Z1723 34),Z2356,Z3517⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨(R u18 Z1077 18),Z2045,Z2859,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3914,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1155 u31 31) u55 55),Z2083,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z336,Z4021,Z336,Z336⟩,(R u60 (R u27 Z1398 27) 60),Z2253,Z3317⟩,⟨⟨Z638,Z4124,Z638,Z638⟩,Z1769,(R u63 Z2390 63),Z3591⟩,⟨Z950,(R u98 Z1936 98),Z2692,Z3801⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3935,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1210 96),Z2117,(R u60 Z2968 60)⟩,⟨⟨(R u1 Z415 1),Z4055,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1473 u31 31) u61 61),(R Z2300 u61 61),Z3359⟩,⟨⟨(R Z694 u16 16),Z4142,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u34 Z1802 34),(R u80 Z2474 80),Z3642⟩,⟨(R u82 Z1008 82),Z1985,(R (R Z2748 u119 119) u125 125),Z3831⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3956,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u27 Z1236 27),(R u98 Z2160 98),(R (R u123 (R Z3068 u91 91) 123) u124 124)⟩,⟨⟨(R Z484 u2 2),Z4088,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1526 u32 32),Z2333,Z3464⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4162,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,Z1850,(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨Z1057,Z2020,Z2781,Z3864⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3999,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1296 18),Z2224,(R Z3200 u61 61)⟩,⟨⟨(R u80 Z596 80),Z4106,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u98 Z1735 98),Z2361,Z3536⟩,⟨(R u82 Z903 82),Z1892,Z2630,Z3759⟩,⟨(R u18 Z1089 18),Z2052,(R Z2880 u55 55),Z3895⟩⟩⟩,⟨⟨⟨⟨Z88,Z3920,Z88,Z88⟩,Z1167,Z2091,(R u123 Z2940 123)⟩,⟨⟨(R Z348 u79 79),Z4025,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u60 Z1414 60),Z2262,Z3323⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,Z1779,(R u63 (R u15 Z2398 15) 63),Z3596⟩,⟨(R Z967 u91 91),(R u98 Z1943 98),Z2700,Z3808⟩⟩,⟨⟨⟨Z146,Z3941,Z146,Z146⟩,Z1215,(R u34 Z2126 34),Z2990⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2311,Z3395⟩,⟨⟨(R u15 Z739 15),Z4146,(R u15 Z739 15),(R u15 Z739 15)⟩,(R u34 Z1812 34),Z2488,Z3661⟩,⟨(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),Z2753,Z3837⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3981,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u27 Z1248 27),Z2172,(R u60 Z3091 60)⟩,⟨⟨(R Z507 u66 66),Z4092,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u34 (R u1 Z1663 1) 34),Z2339,Z3489⟩,⟨(R u96 (R u80 Z823 80) 96),Z1856,(R u98 (R u82 Z2586 82) 98),Z3722⟩,⟨Z1065,Z2028,Z2788,Z3874⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4005,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1316 82),Z2230,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z620 15),Z4110,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u98 Z1740 98),Z2365,Z3542⟩,⟨(R u82 Z910 82),Z1900,(R u123 Z2640 123),Z3763⟩,⟨(R u82 Z1109 82),Z2056,Z2897,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1180 u95 95) u119 119),Z2097,Z2948⟩,⟨⟨(R Z374 u16 16),Z4029,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1447,(R Z2274 u124 124),Z3331⟩,⟨⟨Z664,Z4133,Z664,Z664⟩,Z1790,Z2435,Z3613⟩,⟨(R u18 Z981 18),Z1962,(R (R Z2722 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3948,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u96 Z1222 96),(R u34 Z2135 34),Z3010⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1507,(R (R Z2325 u111 111) u125 125),Z3434⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z4152,(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,(R u98 Z1827 98),Z2513,Z3683⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),Z2761,Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3990,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1268,(R (R Z2196 u11 11) u59 59),(R u60 (R Z3095 u59 59) 60)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4096,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u98 (R u65 Z1689 65) 98),Z2344,Z3496⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2604,Z3735⟩,⟨Z1072,Z2041,Z2799,Z3879⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4009,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1329 82),Z2236,(R u63 Z3235 63)⟩,⟨⟨Z625,Z4115,Z625,Z625⟩,Z1751,Z2370,Z3560⟩,⟨Z917,(R u34 Z1906 34),Z2653,Z3774⟩,⟨Z1129,Z2063,(R (R Z2906 u119 119) u128 128),Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
