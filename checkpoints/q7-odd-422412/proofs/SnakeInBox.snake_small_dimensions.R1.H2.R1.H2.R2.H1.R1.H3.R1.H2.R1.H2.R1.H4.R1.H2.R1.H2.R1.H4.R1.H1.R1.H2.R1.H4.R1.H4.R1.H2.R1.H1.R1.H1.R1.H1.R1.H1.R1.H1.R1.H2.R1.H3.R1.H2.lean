import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2575758 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15435874339) (lf 548871) (lf 548871)) (lf 129204227498123) (lf 5436448843) (lf 2039929)) (node (node (lf 5436219409) (lf 136352327729216) (lf 5436219409) (lf 5436219409)) (lf 63225878454323) (lf 1720518) (lf 3195173)) (node (node (lf 3959644179) (lf 138554706460786) (lf 3959644179) (lf 3959644179)) (lf 94298575369917379513745432) (lf 958565) (lf 3309923)) (node (lf 1859747) (lf 106115288670369) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 581639) (lf 13087653934) (lf 581639) (lf 581639)) (lf 15906218155) (lf 44535523139655) (lf 68727329235005)) (node (node (lf 14161191059) (lf 16241279043) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 120410684874907) (lf 3162419)) (node (lf 981886983818403986) (lf 136902151184537) (lf 127008828350631) (lf 3506539)) (node (lf 56628540203047) (lf 11953940565911115726914) (lf 13577380161132188991568) (lf 10201096216))) (node (node (node (lf 900812294652502150) (lf 119858981978166) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 132505178546321) (lf 8658067521)) (node (node (lf 1677910023) (lf 15369715802) (lf 1677910023) (lf 1677910023)) (lf 16443187381) (lf 139103053766869) (lf 3326269)) (node (lf 990879889489035404) (lf 102816351084699) (lf 136905372803241) (lf 3277173)) (node (lf 3288670247) (lf 15503794375) (lf 1666395090623021106) (lf 102265050841116))) (node (node (node (lf 95118293049483) (lf 126456320278586) (lf 95118293049483) (lf 95118293049483)) (lf 97318524493969) (lf 8929206032956583854226) (lf 3383707)) (node (node (lf 84626873552489231146975240) (lf 16644874360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101167352135830) (lf 1802400) (lf 3342663)) (node (lf 10805813401) (lf 35738221977629) (lf 15772442795) (lf 3383707)) (node (lf 8560118009301034123400) (lf 1044949476249747592) (lf 68727597867093) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 7315529805) (lf 13872528070710125199416)) (node (node (lf 936845489248239752) (lf 14630469699) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225610002451) (lf 1622166) (lf 3326245)) (node (lf 6107389979) (lf 101717107974297) (lf 2007269) (lf 3424615)) (node (lf 1417385) (lf 12953452704) (lf 9298240007367613317292) (lf 128652524994576))) (node (node (node (lf 11208302727) (lf 15369355310) (lf 11208302727) (lf 11208302727)) (lf 1062946280693907596) (lf 1712209) (lf 14020102025498824769596)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 120960977551514) (lf 3359031)) (node (lf 33537319477275) (lf 9150418326558640242840) (lf 62129454243913) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 1679561) (lf 16175145169) (lf 10201374744))) (node (node (node (lf 614411) (lf 128655075131446) (lf 614411) (lf 614411)) (lf 35737416622097) (lf 63228026200147) (lf 3162371)) (node (node (lf 10256632912558071889926) (lf 133055537627226) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 31339772796951) (lf 16980353237) (lf 3440961)) (node (lf 1318945) (lf 12550750362) (lf 9150666052579048063144) (lf 3424633)) (node (lf 7046832169) (lf 1646665) (lf 133605898215603) (lf 10469621788))) (node (node (node (lf 918828892453707914) (lf 136351925076026) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607917) (lf 7852433491) (lf 3178773)) (node (node (lf 828750302635278484) (lf 131956831289446) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953558581) (lf 1859683) (lf 3490127)) (node (lf 106113677861009) (lf 68723839311901) (lf 62129722712141) (lf 3506559)) (node (lf 58827831877675) (lf 58829979623499) (lf 112434676557187076642734132) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 15906480331) (lf 16712106216)) (node (node (lf 5570224147) (lf 1597541) (lf 5570224147) (lf 5570224147)) (lf 92487031319405306755432466) (lf 1794139) (lf 3162411)) (node (lf 120407060603027) (lf 136902151184567) (lf 1612345848116297766) (lf 3178857)) (node (lf 1876141) (lf 614467) (lf 1925351) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 62127843418129) (lf 16980541676)) (node (node (lf 29139004497941) (lf 1876046) (lf 29139004497941) (lf 29139004497941)) (lf 7852171315) (lf 68725718605909) (lf 3506487)) (node (lf 85837127663781805736280076) (lf 33539064487963) (lf 66528037642313) (lf 3457393)) (node (lf 100616656707719) (lf 1876173) (lf 132507057660081) (lf 131951596797976))) (node (node (node (lf 11476770955) (lf 138550679928886) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 14698586323) (lf 3285391)) (node (node (lf 10268893319) (lf 15436914790) (lf 10268893319) (lf 10268893319)) (lf 1396146674501730326) (lf 16980353181) (lf 3547567)) (node (lf 2214797329) (lf 35738222026797) (lf 59930564976683) (lf 3219847)) (node (lf 11342766217) (lf 5973352521) (lf 1099011914909499570) (lf 126454307012636))) (node (node (node (lf 647185) (lf 12885540928) (lf 647185) (lf 647185)) (lf 132503030800529) (lf 7852433429) (lf 3522845)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 66524816023607) (lf 106994141370980030466244642) (lf 3391835)) (node (lf 864779649611399312) (lf 95509714816837451367415836) (lf 68727060930637) (lf 9663963152)) (node (lf 58827831861259) (lf 99740291233316286277107722) (lf 139104664576213) (lf 1335363)))) (node (node (node (node (lf 873787397950750854) (lf 100067235512366) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315267629) (lf 14027432077) (lf 16712007864)) (node (node (lf 82814444134824463330082835) (lf 15704342595) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816485367955) (lf 12765570287405265141786) (lf 3457327)) (node (lf 120409073868947) (lf 136902151184565) (lf 15638257863) (lf 3342697)) (node (lf 30239724216359) (lf 1663171) (lf 1974385) (lf 95667712540696))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 11879702699) (lf 14027432081) (lf 1056863)) (node (node (lf 954862087250813074) (lf 16241279054) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622771) (lf 14832853205) (lf 3391803)) (node (lf 720662262378037388) (lf 1414163272303001642) (lf 136905372803303) (lf 3391859)) (node (lf 127005875298439) (lf 56630151028807) (lf 64329148424243) (lf 10469269532))) (node (node (node (lf 13624500363) (lf 12482887738) (lf 13624500363) (lf 13624500363)) (lf 91882494582086001678942224) (lf 16309248211) (lf 3449251)) (node (node (lf 819738705199775878) (lf 16108003440) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107859607) (lf 778319) (lf 3293509)) (node (lf 35736342732817) (lf 68723570860085) (lf 1630361895557480490) (lf 3441021)) (node (lf 15637815465) (lf 13490512009) (lf 66528306159701) (lf 136349911810076))) (node (node (node (lf 385031) (lf 126456722931776) (lf 385031) (lf 385031)) (lf 8855234388183685070992) (lf 16443482325) (lf 3473695)) (node (node (lf 6107144219) (lf 133057014022256) (lf 6107144219) (lf 6107144219)) (lf 66524816023605) (lf 1876069) (lf 3539291)) (node (lf 811043) (lf 11806492703664571351088) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 102816082665643) (lf 1053962173263995074) (lf 9298276040563618513076) (lf 14630469667))))) (node (node (node (node (node (lf 548883) (lf 15436374118) (lf 548883) (lf 548883)) (lf 102816082649227) (lf 6241755211) (lf 66528306077753)) (node (node (lf 114910844559497) (lf 138551351017536) (lf 114910844559497) (lf 114910844559497)) (lf 63225475784723) (lf 14094483606) (lf 3227941)) (node (node (lf 6107127827) (lf 138555109113976) (lf 6107127827) (lf 6107127827)) (lf 94300641405253634983526424) (lf 1876195) (lf 3342691)) (node (lf 368681) (lf 106115221553312) (lf 139104127393965) (lf 9664503824))) (node (node (node (lf 2617434119) (lf 11677581358) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 5436465227) (lf 68726792364093)) (node (node (lf 10403111059) (lf 16241942642) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 120960977617098) (lf 3195187)) (node (lf 981886983818403978) (lf 136901614182553) (lf 1044962122311188646) (lf 3178861)) (node (lf 56628003266567) (lf 1646787) (lf 13577380161132188991536) (lf 13087473688))) (node (node (node (lf 1138699) (lf 12214640694) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 16174948497) (lf 8658034801)) (node (node (lf 3691192343) (lf 126458467762266) (lf 3691192343) (lf 3691192343)) (lf 16443154581) (lf 121510733455517) (lf 3350935)) (node (lf 270359) (lf 102816283967642) (lf 132506789159081) (lf 3342709)) (node (lf 3825541159) (lf 13490512007) (lf 134706483716307) (lf 105563585773596))) (node (node (node (lf 112710479093899) (lf 128655343566906) (lf 112710479093899) (lf 112710479093899)) (lf 106114751783057) (lf 1744981) (lf 3178761)) (node (node (lf 101715631349911) (lf 16912449637) (lf 101715631349911) (lf 101715631349911)) (lf 101167352037526) (lf 14765654176) (lf 3293515)) (node (lf 106113677893777) (lf 68723839311925) (lf 1062978719843958954) (lf 3408255)) (node (lf 1400875) (lf 1663051) (lf 68727597867061) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 7315628109) (lf 13872528070710125068344)) (node (node (lf 936845490254913672) (lf 14631329882) (lf 936845490254913672) (lf 936845490254913672)) (lf 63225878437907) (lf 14094483606) (lf 3162407)) (node (lf 50031738707987) (lf 136901614297269) (lf 1892455) (lf 3457383)) (node (lf 1482921) (lf 106115221553312) (lf 1974507) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 126455514972206) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 62127843434573) (lf 14020102025498287898684)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 990912328639266970) (lf 3408183)) (node (lf 51131384569883) (lf 9150449853405299277976) (lf 62129454243881) (lf 3375473)) (node (lf 88859811120682653817520134) (lf 1745097) (lf 16175145137) (lf 15369175064))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 62126769446959) (lf 63227623530515) (lf 3187075)) (node (node (lf 100615582834835) (lf 136354072559706) (lf 100615582834835) (lf 100615582834835)) (lf 31339772698647) (lf 14832803997) (lf 3473729)) (node (lf 2214830105) (lf 102816283967642) (lf 8855486620552901755048) (lf 3449251)) (node (lf 7046897705) (lf 5436416071) (lf 134156727894226) (lf 119857237147676))) (node (node (node (lf 139275) (lf 138550948364346) (lf 139275) (lf 139275)) (lf 132503030833297) (lf 7852466261) (lf 3211543)) (node (node (lf 828746454143238280) (lf 133056342933606) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279136309) (lf 63229100089443) (lf 3342673)) (node (lf 10805780625) (lf 68723570810909) (lf 62129722712109) (lf 3539327)) (node (lf 32438747488267) (lf 58829979639883) (lf 139104933028083) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (lf 3020251149) (lf 13758980237) (lf 136905574121656)) (node (node (lf 3422773267) (lf 1876163) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 12765570287955625001034) (lf 3244331)) (node (lf 102814874558603) (lf 136901614297257) (lf 1612345848116068390) (lf 3211625)) (node (lf 1876149) (lf 680003) (lf 1925295) (lf 85772107743256))) (node (node (node (lf 9740205152083120300038) (lf 136351119769646) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3154468903) (lf 62127843385361) (lf 16980541660)) (node (node (lf 10182981059645284720658) (lf 15435874382) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094107701) (lf 68725718605853) (lf 3522871)) (node (lf 121506840682651) (lf 33539064422427) (lf 66528037642281) (lf 3482023)) (node (lf 127005875314855) (lf 1876181) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 13624254603) (lf 105565599039546) (lf 13624254603) (lf 13624254603)) (lf 62126769446953) (lf 16309199059) (lf 3293443)) (node (node (lf 12282175639) (lf 15704342629) (lf 12282175639) (lf 12282175639)) (lf 1396146124410372118) (lf 9298154428528259072156) (lf 3178821)) (node (lf 4362346521) (lf 35738222026781) (lf 1630362445917470794) (lf 3375485)) (node (lf 15637749927) (lf 7047094345) (lf 133605831098546) (lf 128653330300956))) (node (node (node (lf 5301985297) (lf 119859653066816) (lf 5301985297) (lf 5301985297)) (lf 132504104607889) (lf 14832804051) (lf 3359007)) (node (node (lf 1946378259) (lf 133056611369066) (lf 1946378259) (lf 1946378259)) (lf 66524279136297) (lf 8634112179769926238370) (lf 3440987)) (node (lf 319523) (lf 1581121) (lf 68727060930605) (lf 10939924496)) (node (lf 90067113590792198824411146) (lf 129207314784459) (lf 139104664576181) (lf 1597603)))) (node (node (node (node (lf 1105927) (lf 102266258800686) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 15906611405) (lf 136905574121656)) (node (node (lf 10134659219) (lf 15705071722) (lf 10134659219) (lf 10134659219)) (lf 133603213615283) (lf 121510733439179) (lf 3522863)) (node (lf 120409073868939) (lf 136901614280857) (lf 15638257831) (lf 3359083)) (node (lf 56628003282983) (lf 1728707) (lf 62129722695761) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 132505178579089) (lf 25636634718)) (node (node (lf 954862087519248530) (lf 16643981390) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 14832853197) (lf 3506491)) (node (lf 990879889489084564) (lf 1414163272303001626) (lf 136904835915977) (lf 3424627)) (node (lf 6715398561535624495238) (lf 56630151012359) (lf 1666395641519816786) (lf 10940022812))) (node (node (node (lf 909820593553113227) (lf 119859250413626) (lf 909820593553113227) (lf 909820593553113227)) (lf 106114751783085) (lf 14698569875) (lf 3482023)) (node (node (lf 1253401) (lf 16241279077) (lf 1253401) (lf 1253401)) (lf 100617327796375) (lf 14832771233) (lf 3342661)) (node (lf 35736342700049) (lf 33539064438813) (lf 15906726059) (lf 3473789)) (node (lf 12416524425) (lf 15638077641) (lf 66528306159669) (lf 138548935098396))) (node (node (node (lf 647175) (lf 128655746220096) (lf 647175) (lf 647175)) (lf 1466419) (lf 14832803989) (lf 3490079)) (node (node (lf 50029725442067) (lf 136355548954736) (lf 50029725442067) (lf 50029725442067)) (lf 35737953443865) (lf 827491) (lf 3318163)) (node (lf 1368227) (lf 11806492703664571351072) (lf 139104396091627) (lf 105562780467216)) (node (lf 96218878664843) (lf 981896882577490058) (lf 9150688575524852891828) (lf 14631067738))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342563) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 7315497035) (lf 66527500640313)) (node (node (lf 792721505079361672) (lf 639043) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284424723) (lf 1720470) (lf 3260709)) (node (lf 3959644171) (lf 94300641436780481642561560) (lf 1908965) (lf 3359079)) (node (lf 10773348927599370633250) (lf 12953518256) (lf 8855504637150434525356) (lf 15369109520))) (node (node (node (lf 4765048839) (lf 119858445107246) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 5302214727) (lf 14020102025498824900700)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3277107)) (node (lf 981886983751221386) (lf 7084382990303170461848) (lf 1908841) (lf 3244397)) (node (lf 56628540137479) (lf 1679555) (lf 13577380161132188794928) (lf 10201186328))) (node (node (node (lf 221195) (lf 15369420854) (lf 221195) (lf 221195)) (lf 35737416622121) (lf 1080978823225868432) (lf 8658034753)) (node (node (lf 3691175955) (lf 128657491050586) (lf 3691175955) (lf 3691175955)) (lf 1499191) (lf 139103053766861) (lf 3375425)) (node (lf 221207) (lf 12550815914) (lf 136904835670185) (lf 3252619)) (node (lf 7046766631) (lf 15503777927) (lf 134706483716275) (lf 10469531676))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 5973385299) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 16913309820) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617260679318) (lf 1704096) (lf 3359055)) (node (lf 10805813393) (lf 35738221912093) (lf 1941613) (lf 3441023)) (node (lf 32438747504683) (lf 50033081294923) (lf 112434528969722038816768052) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 16241279011) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 14027432139) (lf 13872528070709319761976)) (node (node (lf 1204243) (lf 827459) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 66526426865689) (lf 3211559)) (node (lf 50031738707979) (lf 106115288719529) (lf 57731273482279) (lf 3506535)) (node (lf 1876137) (lf 1597507) (lf 1974503) (lf 133050571571216))) (node (node (node (lf 11208417415) (lf 128654538260526) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 62127843434569) (lf 139104664527069)) (node (node (lf 14161436819) (lf 14630469710) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 120410617757850) (lf 3424567)) (node (lf 85835946946058649289785356) (lf 1531963) (lf 66527500755017) (lf 3408241)) (node (lf 100617059377319) (lf 1876169) (lf 16174948529) (lf 126454038577176))) (node (node (node (lf 5033517067) (lf 133053121708086) (lf 5033517067) (lf 5033517067)) (lf 62125695688721) (lf 63228026183699) (lf 3195139)) (node (node (lf 10268893331) (lf 138553095848026) (lf 10268893331) (lf 10268893331)) (lf 1396146674501828646) (lf 16980353229) (lf 3506497)) (node (lf 2214830097) (lf 102816283967642) (lf 9150634525732254580904) (lf 3539321)) (node (lf 11879653543) (lf 5973286983) (lf 134156727894194) (lf 10469810204))) (node (node (node (lf 139271) (lf 12885450816) (lf 139271) (lf 139271)) (lf 106114751733905) (lf 7852499029) (lf 3424537)) (node (node (lf 828750302635278472) (lf 136354877866086) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953558569) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 12953329817) (lf 68723570745373) (lf 68726792478797) (lf 83572547584016)) (node (lf 58827831894059) (lf 50033081278475) (lf 136905641320661) (lf 548899)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 14832771277) (lf 16712106168)) (node (node (lf 5570256915) (lf 15435874371) (lf 5570256915) (lf 5570256915)) (lf 100617462112403) (lf 12765570287955625000986) (lf 3309867)) (node (lf 120407060603019) (lf 136901614297241) (lf 1612345298024710182) (lf 3228009)) (node (lf 1026919682631073954) (lf 811075) (lf 1892527) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 138550143057966) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 12396576851988690042896) (lf 16980476124)) (node (node (lf 86321931657363) (lf 15704342606) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 68725718556701) (lf 3211577)) (node (lf 86322065875085) (lf 32439015923739) (lf 108807751456828358694338600) (lf 3539313)) (node (lf 100617059360903) (lf 1026937276964864194) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 12482797626) (lf 11476885643) (lf 11476885643)) (lf 62125695639569) (lf 14295916691) (lf 3326211)) (node (node (lf 12282159251) (lf 15705350250) (lf 12282159251) (lf 12282159251)) (lf 101717107957927) (lf 6376087631) (lf 3195205)) (node (lf 4362346513) (lf 68723839311931) (lf 1630362445917470762) (lf 3391869)) (node (lf 12416589993) (lf 14027399367) (lf 2007157) (lf 131951865233436))) (node (node (node (lf 385035) (lf 12885729344) (lf 385035) (lf 385035)) (lf 7084346957107568115856) (lf 16443416787) (lf 3408159)) (node (node (lf 1946378251) (lf 136355146301546) (lf 1946378251) (lf 1946378251)) (lf 66524279136281) (lf 8929260084949279064226) (lf 3473755)) (node (lf 352291) (lf 35738222010417) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 90068884478223274941366282) (lf 120410282221707) (lf 139104933028053) (lf 639011)))) (node (node (node (node (lf 188423) (lf 105564793733166) (lf 188423) (lf 188423)) (lf 11879686315) (lf 14832738445) (lf 2072701)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 121510733439131) (lf 3178801)) (node (lf 837755303000948874) (lf 106115288604825) (lf 15504007367) (lf 3391851)) (node (lf 56628540153895) (lf 1859779) (lf 62129722695729) (lf 102264782405656))) (node (node (node (lf 756688309946753158) (lf 13087719478) (lf 756688309946753158) (lf 756688309946753158)) (lf 11745452199) (lf 16174948553) (lf 8658067577)) (node (node (lf 1237015) (lf 16912449614) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 16980353243) (lf 3522875)) (node (lf 990879889489084556) (lf 1414163272302936090) (lf 136904835915945) (lf 3506547)) (node (lf 8486285992611741450374) (lf 12027628456416746422278) (lf 1666395641519816754) (lf 95667980976156))) (node (node (node (lf 86321394720907) (lf 12483076154) (lf 86321394720907) (lf 86321394720907)) (lf 97318524526737) (lf 16309182611) (lf 3514795)) (node (node (lf 31337759301653) (lf 16242221170) (lf 31337759301653) (lf 31337759301653)) (lf 828762948696850582) (lf 1802448) (lf 3162439)) (node (lf 88521223381137) (lf 68723570860077) (lf 130307900334251) (lf 3539325)) (node (lf 15637881001) (lf 14027399305) (lf 68727329415253) (lf 11677319203))) (node (node (node (lf 647215) (lf 131954281152576) (lf 647215) (lf 647215)) (lf 32439284441139) (lf 16443416725) (lf 3522847)) (node (node (lf 50029725442059) (lf 138554572243056) (lf 50029725442059) (lf 50029725442059)) (lf 66524816023593) (lf 860261) (lf 3514795)) (node (lf 1400995) (lf 11806492703664571285536) (lf 139104127639757) (lf 13087408144)) (node (lf 102815948431499) (lf 1053954476615417994) (lf 9298262528114529304756) (lf 1876003))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 6241787981) (lf 13872528070710125199448)) (node (node (lf 936836693155217544) (lf 1597518) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225878470707) (lf 14094483606) (lf 3309861)) (node (lf 6107127819) (lf 106115288719541) (lf 1941733) (lf 3408231)) (node (lf 1417379) (lf 12953518240) (lf 9298226494919463764140) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 11677769774) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 12322848423588720623686) (lf 14020102025498824900668)) (node (node (lf 14161207443) (lf 16644595832) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 120960977617050) (lf 3309875)) (node (lf 1286173) (lf 9150449853405433594024) (lf 66528037642343) (lf 3342701)) (node (lf 88858040197222780681601030) (lf 1745091) (lf 13577380161131920359472) (lf 119856968712216))) (node (node (node (lf 352267) (lf 126456051843126) (lf 352267) (lf 352267)) (lf 62125695688745) (lf 1728595) (lf 8657969217)) (node (node (lf 3691175943) (lf 131956025983066) (lf 3691175943) (lf 3691175943)) (lf 31339772796967) (lf 139103053766813) (lf 3408193)) (node (lf 1288081172622163990) (lf 12550815898) (lf 9150666052579048063176) (lf 3375481)) (node (lf 3825606697) (lf 1035937878814244998) (lf 134706483585203) (lf 13087506460))) (node (node (node (lf 918828891648401546) (lf 133053390143546) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751766673) (lf 6241820755) (lf 3424531)) (node (node (lf 720660063086346376) (lf 128658296356966) (lf 720660063086346376) (lf 720660063086346376)) (lf 1515577) (lf 14765654176) (lf 3457359)) (node (lf 12953329821) (lf 68723839311917) (lf 68727060930667) (lf 3473791)) (node (lf 58827026571307) (lf 58829174317131) (lf 112434676543674628493180980) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 16241680498) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 14832738507) (lf 136905641238713)) (node (node (lf 3422740499) (lf 1876035) (lf 3422740499) (lf 3422740499)) (lf 92487031301390908245950482) (lf 66526426767385) (lf 3326247)) (node (lf 102814874558611) (lf 106115288719513) (lf 1612345848116297798) (lf 3539303)) (node (lf 1482925) (lf 581699) (lf 1974447) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (lf 3288719403) (lf 62127843434513) (lf 139104597410012)) (node (node (lf 15944596496403) (lf 827470) (lf 15944596496403) (lf 15944596496403)) (lf 4094074931) (lf 1810525) (lf 3473719)) (node (lf 85837127663781805736280084) (lf 33539064487979) (lf 66527500754985) (lf 3441009)) (node (lf 96218610196615) (lf 1745101) (lf 132507057856721) (lf 128653061865496))) (node (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 12470512450370236071954) (lf 3227907)) (node (node (lf 100615582834823) (lf 15435874405) (lf 100615582834823) (lf 100615582834823)) (lf 1396146674501828630) (lf 14832738461) (lf 3522881)) (node (lf 4362346525) (lf 35738222026805) (lf 1925227) (lf 3187075)) (node (lf 12416524455) (lf 7047028807) (lf 134156727763122) (lf 15369207836))) (node (node (node (lf 385041) (lf 13087801408) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 6241820693) (lf 3375389)) (node (node (lf 828750302635262088) (lf 138553901154406) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953558553) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 12953329809) (lf 95507501207548606221221916) (lf 68726792478765) (lf 85771570872336)) (node (lf 58827026554891) (lf 58829174300683) (lf 136905641320629) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 15906513101) (lf 136905574121656)) (node (node (lf 5570453523) (lf 15436636262) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 12765570287955624935450) (lf 3408175)) (node (lf 120409073885339) (lf 106115288703129) (lf 128108608643271) (lf 3309929)) (node (lf 1368103) (lf 1630403) (lf 131957100691630) (lf 10939990040))) (node (node (node (lf 110510650499207) (lf 102266795671606) (lf 110510650499207) (lf 110510650499207)) (lf 97318524510375) (lf 16174948557) (lf 139104597410012)) (node (node (lf 117108525703317) (lf 16107044942) (lf 117108525703317) (lf 117108525703317)) (lf 7852236853) (lf 68725718491165) (lf 3359035)) (node (lf 121506840682645) (lf 11584825526706189451290) (lf 108807751488355205353373736) (lf 3359091)) (node (lf 127005875364007) (lf 1630279) (lf 64329148555347) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 13087752250) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 133605361361107) (lf 3350935)) (node (node (lf 12282159239) (lf 16107044965) (lf 12282159239) (lf 12282159239)) (lf 101717107957911) (lf 778331) (lf 3227973)) (node (lf 35736342732825) (lf 33539064504349) (lf 1630362445917274154) (lf 3416479)) (node (lf 11879653513) (lf 15638012103) (lf 68727597867123) (lf 133051376877596))) (node (node (node (lf 647179) (lf 15369502784) (lf 647179) (lf 647179)) (lf 8855301943827497320616) (lf 14295916693) (lf 3440927)) (node (node (lf 3959660571) (lf 138554169589866) (lf 3959660571) (lf 3959660571)) (lf 35737953542169) (lf 8929278099347788546210) (lf 3490139)) (node (lf 417827) (lf 35737953509409) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 90068884532266470469812234) (lf 129207314768011) (lf 139104933028021) (lf 1335374)))) (node (node (node (node (lf 319495) (lf 11677491246) (lf 319495) (lf 319495)) (lf 11611234445) (lf 15906480269) (lf 68727329366077)) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 121510733373595) (lf 3211569)) (node (lf 981870491076804746) (lf 136902151184553) (lf 15504007335) (lf 3457387)) (node (lf 30239724199943) (lf 630857) (lf 62129722499121) (lf 105563317338136))) (node (node (node (lf 900812294115631238) (lf 12214452278) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 14027399313) (lf 8658067569)) (node (node (lf 1677910035) (lf 14630559834) (lf 1677910035) (lf 1677910035)) (lf 12416622741) (lf 14832853149) (lf 3277117)) (node (lf 990878240020267148) (lf 1414162721943142426) (lf 136905372803273) (lf 3539315)) (node (lf 8486322021408760414342) (lf 12027736542807803314182) (lf 1666395641519685682) (lf 100066027552796))) (node (node (node (lf 95117487743115) (lf 15369453626) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783081) (lf 133605361344659) (lf 3547567)) (node (node (lf 48929945346069) (lf 16643981413) (lf 48929945346069) (lf 48929945346069)) (lf 101167352135846) (lf 14765654176) (lf 3211591)) (node (lf 106113677893785) (lf 68723570860061) (lf 130307900137643) (lf 3359103)) (node (lf 15637749897) (lf 15638012041) (lf 68727329415221) (lf 11678277678))) (node (node (node (lf 9961593105863934033926) (lf 133053792796736) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 63225610018867) (lf 14161600663) (lf 3178789)) (node (node (lf 50031738724379) (lf 136355683172466) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 893029) (lf 3162467)) (node (lf 1466531) (lf 11806492703664302850080) (lf 139104127639725) (lf 9664315408)) (node (lf 129205167038635) (lf 1679437) (lf 9298276040562678857908) (lf 1876131))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2072482c4590901 0x1dea483c24d04ae 0x241e48387750496 0x24261c783950a1d) (w 0x242e0b981790a21 0x1e1a486c9070b4d 0x1d84382490f80de 0x19ce3b086728e0b)) (q (w 0x244e0a389118d8a 0x51a48ac7610d89 0x197c36749178212 0x246607883468d9f) (w 0x1cba48dc74b0e91 0x181a3a4c7490e96 0x424430491d8a4e 0x1d7c31d491f9186))) (q (q (w 0x1d843af49218cc2 0x1ade3b086b69247 0x61436c86fb0d0d 0x196c38549258742) (w 0x1d1a494c515124f 0x24ae31d89239246 0xb9c170492d923a 0x1d7c3b0872a925f)) (q (w 0x19f2498c63b0b4e 0x1d1439249338cbe 0x15de0c285770d06 0xdfa49ac1a10469) (w 0x1da431d49378496 0x18ec32f876a8ed3 0x1f5233ec67d1273 0xd4c3e5493b86a6)))) (q (q (q (w 0x2f4170493d86f6 0x25060cb82e4927f 0x24324a1c0d10911 0xa8c00c490d8a4e) (w 0x1d3c350494582fe 0x614147867f0d43 0x251e17882cc851f 0x17fa4a4c35506f1)) (q (w 0xd64313494b8582 0x168a1acc63d0bc6 0x12224a6c2470a66 0xf541e3494f87aa) (w 0x254e15c82a492a3 0x1b124aac2210c61 0x12f444149578d6e 0xc5c0ca495990e6))) (q (q (w 0x2576330875292b7 0xe2a4afc7330dcd 0x10f4272496184de 0x1ba637e86e892c7) (w 0x1b1a32cc6590d59 0xdf4356c7550eae 0x25963b086ee8d8f 0x19d435cc7570d71)) (q (w 0x222c3fd801892cf 0x25a64b287528ff7 0x25ae40b88ab0031 0x1fae43787eb0031) (w 0x1f9e42b87e70031 0x18ea4b6c6570db5 0x24e435947658eca 0x133426483b49273))))) (q (q (q (q (w 0x256e18e895a92df 0x18c234cc65b0d31 0xb424b8c5070a12 0x3c090497385ce) (w 0x5c08e41218246 0x1ffc00c41238026 0xe6c25147ff876a 0x1d8435449758732)) (q (w 0x25de13d833a8d53 0xb44358c65d0d61 0x142431749798cf6 0x1ac4169497b8a0e) (w 0x62358c2870cf6 0x1a6a3f1c83d0fc6 0x96c1c4469b8cbe 0x25fe26283b492fb))) (q (q (w 0x19ea4c0c7570ea9 0x1d44340465d8cba 0x65233dc1850d6a 0x239440b883504b6) (w 0xa4432886a49307 0x97c41a46518d0a 0x1b4c1d049839306 0x5f40bf8344930b)) (q (w 0x261c4b8895a930f 0x239440b819492b7 0xc5c18e895b102f 0x61432b868892b7) (w 0x1a262f586148caf 0x12124c3c0550689 0x5fc172498988b6 0xe6c245498b82f6)))) (q (q (q (w 0x9941c2448b872e 0x263e2f585cc931b 0x1bc2372c95d0dc9 0x18f444049918eae) (w 0x10dc26e49938c82 0x17d429f896f076a 0x18424cac6150c32 0x191c44049978bd6)) (q (w 0x9a41c449998c86 0x1edc31f87b09337 0x267e26c8822933b 0x26861aa83530fb5) (w 0x18ec1be89150ebd 0x1f4248ac3690ebf 0x219a4d1c86106a6 0x20d24d2c7d706a6))) (q (q (w 0x23da4d3c7bd06d2 0x144a4d4c7d306d2 0x136445d49ab8a4e 0x237c33d8302935b) (w 0x1f7c41080188607 0x122c4c580188fbf 0x221c3fb80189317 0x26be15d80ba8fef)) (q (w 0x26c628185090b95 0x6f24d9c4550909 0x3dc3e841bd82f6 0xa4c1a249b590c2) (w 0x14142848612936f 0x32c14e82e09373 0x26ee32d87308197 0x26f628384170b11)))))) (q (q (q (q (q (w 0xcf238dc7610e35 0xca24dfc35f03da 0xdfa4e0c189031e 0x1d2c39d49c38492) (w 0x1d863b087368e77 0x9d24e2c65f0e7d 0x1ab41bd427583aa 0x68446149c78c52)) (q (w 0x1ab431449c99082 0x1ce43ab86aa9397 0x1cde4ae8736939b 0x19224aec2b9068d) (w 0x1433f89cf8e9e 0x79c0f789d1830a 0x274e3ab873883df 0x1ce639c87570e0d))) (q (q (w 0x275647a82f110f5 0x124ebc27b05b9 0x1cb2324c64b0c92 0x175c2df464b9302) (w 0xbbc17887b48e5b 0xdec4ab833c93b3 0x21a40f6883292af 0x2064178881c93b7)) (q (w 0x277e0d082d093bb 0x18a232fc65f0d79 0x68428a46bd8bae 0x60428184f493c3) (w 0x278e1aa887089eb 0x1aba4f2c6b70ea5 0x27342df49e78cb6 0x1cc432d86ca939b)))) (q (q (q (w 0x25fe260897e8cb7 0x1c7a4f4c5d50c65 0x279c38549eb8e66 0x279e143833a8e17) (w 0x1aac38ec7570e39 0x15942ea863093db 0x27c6186838493df 0x18d22d8c5b10b09)) (q (w 0x197c19c49f38aca 0x27de23c863493eb 0x27e61cc839b0959 0x1e2a4fdc5d71179) (w 0x92c4fec82f0492 0x241c4fe49ff8456 0x28062b3862a93fb 0x21c2501c2f51101))) (q (q (w 0x11642564a0589b2 0x28262b385a4940f 0xed2384c74b0e11 0x12e426e4a0b8976) (w 0x283e25d84a2941b 0x1702508c35f0f85 0x12224e2c6b3138a 0x28c2424a138062)) (q (w 0x10341ea83b4942b 0xb9250bc4dd0912 0x6241954a1984f6 0x286e23983b48657) (w 0x184430c82c10bf9 0x282e25c8a0a943b 0x287e43c84eb10f5 0x189429285d50c21))))) (q (q (q (q (w 0x18e439587530b46 0x288e29286189443 0x152a512c2b90649 0x289e308861503ba) (w 0x155a514c1d90c31 0x73c0de4a2b93d6 0xb94517c2e1145b 0x1e8c3cb80189463)) (q (w 0x63c13c83888f2f 0x1d4c3154a338316 0x1cac2d246618cc2 0x144e786d2946b) (w 0x164c27946d38742 0xa144e849cf8b2a 0x11cc270427d84fa 0x7541944a37890a))) (q (q (w 0xed251cc389070e 0x142450e4a3b887a 0x13a42e64a3d8c22 0x290614f82e4947f) (w 0x290e272841509c1 0x1842522c29f0699 0x140c2794a478a8a 0x292622c848489e7)) (q (w 0x129c525c4790b95 0x12f43194a4d88ae 0x18440ee8614949f 0x2064037877694a3) (w 0x1946328818494a7 0x107620a841d0111 0x2956256840f094d 0x19d252bc29f0ba5)))) (q (q (q (w 0x10e42714a598eae 0x248c3054a5b82de 0x29762eb89238c76 0x124c52fc9910ec5) (w 0xfb43694a618c76 0x259c19e43e587ca 0x128c02b83fc87db 0xda41bd4a63894e)) (q (w 0x171c2fd4a658c82 0x5942224a67857a 0xebc1d584dd09c2 0x161e20d858694d3) (w 0xcd62ac83350b81 0x198624986610ddd 0xe1a377c5670aa5 0x29643784a6b82be))) (q (q (w 0x42424b891714b3 0x1d9e3b3863a94db 0x10dc51d4a6f8e66 0xfac07c84969477) (w 0x1c7c39986f494e3 0xfac2ac84930e3f 0x29ce15e83448e67 0x1e4a53ac0f7028d)) (q (w 0x1cf253bc76d029a 0x1cf637b85bb0dfa 0x168a53cc1db007d 0xa7c2e64a7b84a6) (w 0x29ee2998a7a94fb 0xb3a53fc27b0b9d 0x2a0613d89399272 0x29fa541c0710ee9))))))) (q (q (q (q (q (q (w 0x19f40a34a7f8baa 0x2a1e17382ce950b 0x6f2544c2071489 0x1d8c31d4a8b839a) (w 0x2a3e3aa8757151b 0x189233ec67d122d 0x2243ba4a91951e 0x1d543ab87629527)) (q (w 0x1b6e36d83a08eab 0x137254ac0d30f31 0x16bc3084a978852 0x18ec3aa862a8b5f) (w 0x2a660b584e48eab 0x208454dc3c70901 0x2a7e2148426953b 0xcfc550c65f0ed5))) (q (q (w 0x1d242d04aa38c76 0x2a963678a648e93 0x1ef2359c6d10d65 0xd7c3aa4aa786be) (w 0x120401784849553 0x2ab62218a829557 0xcea54ecaab1539 0x7741c54aaf86be)) (q (w 0x2ac60b6838683bb 0x2a72559c26f0709 0x1acc1694ab58b22 0x2a6e5558a9a956f) (w 0x2ae6018802f05c5 0x1cc255dc3130c31 0x2af62d0873194de 0x106c55fc41709b9)))) (q (q (q (w 0x6f2561c3b51583 0xb7c1708ac5805a 0xb840c58ac4958f 0x11d45134ac585be) (w 0x2b2e2298ac29593 0x2ad2564cac90769 0x2b3641488211596 0x1e62567c92b0c19)) (q (w 0x114c1da4ad182d6 0x2b56293850e95a7 0xc3416f4ad789d2 0x1b5e36b83a095b3) (w 0x184256dc5390c21 0xc441714add88ea 0x2b862f5862e95bf 0x2b82571c109067d))) (q (q (w 0x20a431f883512de 0xfcc5074ae59042 0x74e0e9854a941f 0x17543144ae78c32) (w 0x2bae0b2877495d3 0x1374576c4391505 0x2bc6084849695df 0x10a42178aeb09cd)) (q (w 0x1b6636c83a095d7 0x17fa579c4e90b95 0x2bd62e585d3057a 0x1a3e1d0896d0d1d) (w 0x25b617f815706f5 0x143c28a81c50a6d 0x2be6541882295ef 0x12b237bc6fd0ded))))) (q (q (q (q (w 0x2a8431d46fd8236 0x20ac496882e9543 0x2a86550833a95f7 0x20744ee82ff1529) (w 0x109c53786e693bb 0x29be21485a68dcf 0x297e31d8a5f0929 0x25bc3174a9581fe)) (q (w 0x1bc407c849495fb 0x1bc631d87630eae 0x208a3abcaef1045 0x103426e476395da) (w 0x1bc2580c40f15ff 0x2c0e26787bd095e 0x2c1640e816f0ee9 0x1ef425784470de1))) (q (q (w 0x208422983b5099e 0x208c41284d51052 0x114c1da8757156a 0x116455a88211052) (w 0x190c41946f1956a 0x20bc378875795ca 0x1852378cacd0b16 0xe7427a4acd8622)) (q (w 0x26be04f89ae89eb 0xaa2279c18109e5 0x5ec0dd42a982fe 0x17ee28485fa8377) (w 0x13da2fec5090bf9 0x5fc15344f78302 0x11861cd8460854f 0x822105c17d0415)))) (q (q (q (w 0xe641fd420982fa 0x6fe0bd81be87f7 0x17e21e3c397078d 0x5fc15245f98a12) (w 0x252e284894a854b 0x16122ffc5090bfd 0xe641fe45858a0e 0xfe61cc83f887fb)) (q (w 0x151a2a4c5050a91 0x14142a545478a0a 0x162628385888a97 0x254a2a6c5050a99) (w 0xdcc4fe495382fe 0x273e0c089ce93fb 0x7d2533c50914cd 0x190c48e41f582ea))) (q (q (w 0x179e28085e6923b 0xfc21dfc38f077d 0x5d40fb43f18722 0x14d627e853483ef) (w 0x17a229bc4fd0a6d 0x14042f245e98a02 0xa460bb82908bcb 0x69a146c1770519)) (q (w 0x13fc2bc41a782e6 0x15d627f85748af3 0x7ca227c393089d 0x5cc0d541f382ea) (w 0x6a60b981a88357 0x13ba1dec38f0779 0x5e427644ef82f2 0x13c60bc84f089db)))))) (q (q (q (q (q (w 0x16c24d9c0cd1365 0x135c48b45b18a0e 0x2536321894c922f 0xa3a4a8c39712a1) (w 0x2044181428f82ee 0x29a62658a688607 0xf920f7c17503dd 0x26e44ca43e58722)) (q (w 0x24563208914932b 0x12572c151122d 0x195400246538ca6 0x193632680048cab) (w 0x262002c64f0009 0x19fc0c240998cce 0x199e34081848c9f 0x61233fc6830309))) (q (q (w 0x1a1c0c246818d0a 0xe8636a83a0830b 0x19b231dc76b0c75 0x1d2c04c466d8e96) (w 0x19c636886708133 0x1b72341c74f0dfd 0x1d3c34546858e9e 0x1a2e3a786908d0f)) (q (w 0x1932348c7510d45 0x1d44333464d8ea2 0xe863a883a08ccf 0x12351c7450e29) (w 0x1d1433f40058e8a 0x1b463a286d68cff 0x1b8a340c7290d01 0x1bec32946d58df6)))) (q (q (q (w 0x1b5e37d86d88ca7 0x1952360c6c30d81 0x5ec00c46558d86 0x6060c0801882f7) (w 0x620bec17d0031 0x61c00c417f82fe 0x1b0e3f88018830f 0x6236cc8030031)) (q (w 0x202c00c46dd901e 0x1bee3dd80188dc7 0x6237fc8130031 0x1dcc00c4715900e) (w 0x2e00581948033 0x652008c0110329 0x1fcc0ca4015802a 0x13be1ca84ee832b))) (q (q (w 0x13c2276c39509d9 0x13ec27744f1872a 0x13b627d84ec89df 0x13ca278c4fb09e1) (w 0x140c27b4729873a 0x1d1628189ce89ef 0x6023a5c47514cd 0xe343614181873a)) (q (w 0x65644981948d87 0x1b622d8c4170b61 0x228c36e46d9912e 0x1b8e44f86e28dbb) (w 0x1bfa37dc7c70df5 0x226c38a46ff914e 0x663be80188e2b 0x29b23a7c6411291))))) (q (q (q (q (w 0x190c486475189ae 0x159c57e88348ed7 0x208429385a10aca 0x1dce378882d1052) (w 0x2a723ddc5a90c21 0x208441483b508a6 0x1fce18888188fe3 0x254a401c0ff155d)) (q (w 0x13cc2e5480785ae 0x2482405c6f11042 0xdd4304480f89ae 0x1d1c2d186271027) (w 0x2a3449089bb1302 0xa40de490d8ece 0x44005817e8053 0x10dc3b9882e9293))) (q (q (w 0x135c41247738852 0x1dcc58184dc939f 0x111c26b87671376 0x299e1a9837a8ee7) (w 0x1dcc3f84a6d85fe 0x1dce405882b104a 0x133c24a80ff0f79 0xbfc5324aaf895e)) (q (w 0x1dce3b988329607 0x2982583c9911519 0x12bc4118a6187d6 0x111c26b843709ba) (w 0x20b43f88829144e 0x20943b9880b0de2 0x202e0b78af88ee7 0x2bf441a8641103a)))) (q (q (q (w 0x290c41488211596 0x1bc441084f30b96 0x2492279c7f10ee6 0x10dc2cb477387a2) (w 0x2bf617f837e9597 0x2c26296852f1249 0x18a2407c80f0ea5 0x2a9e25784cf154e)) (q (w 0x63c585c0550411 0x25bc2ff8347068a 0x240538a30961b 0x2c4649086c4961f) (w 0x2c3641088291619 0x2c3440d880f154d 0x20a4410896f106a 0x17543788825075e))) (q (q (w 0x2b2c26e480f8b8e 0x2a74378880f1597 0x1252407c7f109e6 0x246654689911232) (w 0x135c2578447104a 0x135c5574b0d904a 0x206c553875312ca 0x20d42238825161a)) (q (w 0x2abe39885a4954f 0x203c2f58aa71595 0x171c2ea86f10fe2 0x2be2407c4f3153a) (w 0x20d440e84cd14b6 0x2a76419863d0c8a 0x2a0a52dca5b1505 0x208c5218aa782de)))))))) (q (q (q (q (q (q (q (w 0x1a9e32986a69597 0x20d43208acb1039 0x13cc4078a9d0bd6 0x2bfc25144f38fe2) (w 0x1fc427984590976 0x10dc3ab882e89e7 0x94c0c247f1882e 0x292e2398a4a901f)) (q (w 0x2a762e684750ba5 0x17b441a863d1065 0x1bdc5384acb8be2 0x16344174af98ed2) (w 0x1d9c4f586ef15ff 0x13a441a882307d6 0x209426b882d104a 0x2c3625c84c91496))) (q (q (w 0x20bc37789eb0ecd 0xedc3734b13905a 0x298c41283eb0902 0x2c3426e84291046) (w 0x208441483b509e6 0xed422986f1105a 0x2092373c8211052 0x208c26a845314c6)) (q (w 0x1bc458686e71042 0x208441483b509e6 0x2c361b386568dcf 0x2c5648389a706f9) (w 0x29c258bc5ed15b5 0x111c5794b198966 0x1c41b48b0495e7 0x29c44b287530c56)))) (q (q (q (w 0x1ef42578a430ace 0x13cc5778aff099e 0x208c378882d0dce 0x2bae57587bc8de3) (w 0x138a582c1b905c5 0x133c21c8b1b82ca 0x2c7e3258626963b 0x1f7a590cb1106fd)) (q (w 0x2c8e00880150016 0x1b9a592c4470b9d 0x133426e87638ec6 0x1bc637888350dce) (w 0x1d5251fc27b147d 0x9ec49747558ace 0x2c9e1738384925f 0x1372557c567155d))) (q (q (w 0x1b9c37888250976 0x73416f46e78ec6 0x1d8e20684a28de3 0x20ca373c99f0dcd) (w 0x18fc31e882f162e 0x2cae26488351653 0x2cac59486331069 0x20a441083b51596)) (q (w 0x2bfa565c6e709e6 0x2b2c279841b0eae 0x2b2c3f884dd0dce 0x11cc54d44f38dce) (w 0x208441483b50dcf 0x1fc612083888eaf 0x109a565c44d07c9 0x2a3c3144aff876e))))) (q (q (q (q (w 0x1252595c9a71653 0x27741bd4b2d92d2 0x18943728426965f 0x20b2372c56707d6) (w 0x208c1db86e50b22 0x20d425786e58902 0x12e441284730852 0x13cc41888330bae)) (q (w 0x20a41da84c9106a 0x2cc641787571042 0x1b943ba842f1045 0x2cbc24246e582de) (w 0x269c314875d0d9e 0x13940a486e5103a 0x20cc25788350bae 0x2cc441784f31062))) (q (q (w 0x12e441284cb08e6 0x208441483b50992 0x1d5c4e7858d0eae 0x208441483b50972) (w 0xed423c8a268dcb 0x1d5e37288211052 0x19862b383eb0cc1 0x2cbe30885190901)) (q (w 0xed423c84730eae 0x1d5e37288211052 0x1b9a598cb1114c9 0xed423c875715b6) (w 0x1b9637288211052 0x20a418c831f1645 0x2b6e588837a8eaf 0x2072588cb2d0c51)))) (q (q (q (w 0x16e424a4b2d954e 0xdea599c6291006 0x11d43194b359222 0xdec24289a7166f) (w 0xbfc54286c5017a 0x20743cc80f91242 0x11143de816f02d6 0x208441483b514d2)) (q (w 0x1b94270814909ba 0xda436386289673 0x2a12363c5d70966 0x2ce44194b3b817a) (w 0x2cf657f84809673 0x1e6259fc165120d 0x1d740b586cf1606 0xda43638629120e))) (q (q (w 0x5242eb881d0966 0x2c0e37284e08d8f 0x24fa5a0c0bd0911 0x17542dd493f84f6) (w 0x2d1636b87169687 0x13745a3caad1045 0x2d2e2c68a9a9693 0x2ce659c86e51691)) (q (w 0x1f7a5a4c4511535 0x2d362428aab0146 0x2d3e25184a700ae 0x20a41da8b5188a2) (w 0x2ce441286e51042 0x2d4e1a98ada9673 0x2bee2eb859115f5 0xed459c8b51139d)))))) (q (q (q (q (q (w 0x273e37288211052 0x249259cc1651505 0x2a6a5aac5730ae2 0x16342d4861108ea) (w 0x20a41da84dd088a 0x2b2454d4b579042 0x2084414858b0b22 0xb9c5324ac9939e)) (q (w 0x2c643de4b598c2a 0x2d5c3b481650dee 0x208c58189cf0dca 0x2d5e2fa86329607) (w 0x273c3728b03106a 0x20b44108829076a 0x1b945a888251592 0x1b964108829076a))) (q (q (w 0x1212317c5f50c5d 0x175430a4ac9888e 0x2d4631482e71607 0x2cca5adc3550ebd) (w 0x169a599c4b301fe 0x18625aec37f0cb6 0x267c3724b5f8622 0x3e425984948dcb)) (q (w 0x2d8e52186e496c3 0x1b1a587c0ad161d 0x264453846c7954e 0x2d962c58a8d105a) (w 0x1ef441a86c7105e 0x208425784cf12de 0x209441186e51052 0x1e625b3c4f31062)))) (q (q (q (w 0x58440e890715fa 0x20d257ec14902ce 0x2bf43de86c70c6a 0x10dc417863b0d9e) (w 0x20cc3728439082e 0x2d9c26e84f31062 0x20945b188331046 0x2bf60b28afc8d8f)) (q (w 0x2d8e078827b068d 0x2e239ec73d0925 0x2d9e0a0813d013a 0xefa591c8291645) (w 0x195c39343bf8042 0x169c0e3860896d3 0x159c3124b6b8a66 0xedc223848096db))) (q (q (w 0x1204053846096df 0x1c942ba4b718912 0xefe1df84268aeb 0x172a5b9c24106fd) (w 0x12225bac5f108a6 0x17cc2e64b7781a6 0x2dee20883fc96f3 0xe2a5bec1630711)) (q (w 0x1241f84b7f84e6 0xedc24443f1884e 0x102c20185529703 0x2d3e22c8b4e9707) (w 0x1c62351c6a30e49 0xf042404b858cae 0x2db62eb8b6c970f 0x12a25c4c115140d))))) (q (q (q (q (w 0x12aa5c5c11b07ee 0x3aa255c11b07ee 0x252c5624b8d935e 0xf142444ac58bfe) (w 0x2e461e183b4971f 0xd225c9c27b059d 0x44c1a44b9580b2 0xdfa5ccc207172f)) (q (w 0x3c44bb4b9b8d8a 0x1d3a4bbc4a70b9e 0x16ca5cec25305fa 0x2ce42694b9f8aca) (w 0x2c5658a881c9673 0x13745d0c43f1505 0x1ef44d3896c9747 0x20740ac8b1492db))) (q (q (w 0x2b4258ac7750f7a 0x25b640e8b1512da 0x16942c885671059 0x10fc3b589071056) (w 0xde2568c4f30852 0x17845aa82fd04a6 0x2c5631586290bc6 0x16824b6cafd12d9)) (q (w 0x1b925d2c42b0ae2 0x2e9e26e843d086e 0x2e9c417896d09c1 0x2ea6419863b0d9e) (w 0x2ea425784bf1655 0x20d441885d7103a 0xf545b84b2b9066 0x258c3634bab8756)))) (q (q (q (w 0xeac1e08b70975b 0x9042928b9e975f 0x26041bf86090c4a 0x1d9454686cf1236) (w 0x5843cc82ff0c76 0x1b1c1d483ab09a6 0x175c5d6814909b6 0x12bc41988351062)) (q (w 0x2eb65d584e4973f 0x18a44d384cf139e 0x2a34367898112da 0x12bc5cf882f0c76) (w 0x20c42eb8b2b1752 0x25b640e88351066 0x20bc272873115a1 0x13cc41a883312c6))) (q (q (w 0x2774598473192da 0x116425f84850f7a 0x25b440e88351066 0x273e5d487310292) (w 0x2ce24eec0bd1591 0x13cc1d583a9139e 0x1cc65d4873112da 0x1b9436384bb174d)) (q (w 0x273e22385be92db 0x296e3988a5b0dc9 0x1cc44b68aa712c5 0x296c25d86c692db) (w 0x2a9c27046c78dca 0x13b42dd4a5b8e62 0x195c29384650e06 0x2dac2d38a5d16aa))))))) (q (q (q (q (q (q (w 0xe1c214824105ce 0x1cec2eb84e50712 0x1d9c4dd87651236 0x2dac5aa4ad18ae6) (w 0x1dd457d848d085e 0x2b440b6816f0f32 0x209c25f87bd06d6 0x246c39887dd103e)) (q (w 0xf243b389bb0eca 0x2db441686250d8e 0x260452d84af0c52 0x175c4b6882f151a) (w 0x2b4641a88311066 0x2b442698afd1759 0x1b1c1d483ab14b6 0x25b441789210d8a))) (q (q (w 0x1fc42d346c79066 0x25b629387671376 0x20ac2c88a611059 0x111c22c882512da) (w 0x20bc21483d50902 0x13844b184e5095e 0x1b1c27987311066 0x18d2363c731154e)) (q (w 0x12f45d64417882e 0x20a441084e112de 0x2afc31a47318d8e 0x2e8c37286c714b7) (w 0x113406083e495a3 0x125424b81470892 0x209c0b5879901f2 0xf9654181490fba)))) (q (q (q (w 0x20943b4865d0dee 0x134425e83c90f7a 0x1cc456884af12de 0x20c436388291042) (w 0x1ef42578b648e63 0x138425e882509a2 0x25b43b54afb8d8e 0x2be441685911056)) (q (w 0x20cc2728429087e 0x209426887bd095e 0x1cc427984e1097a 0x20bc3b389bb0d8e) (w 0xa7c16f473195f6 0x3bc04d80ba8ed7 0x277424a409b81da 0x2a344c880f9150a))) (q (q (w 0x13443de84af0292 0x1cc456884bd104a 0x195c3a146c78d8e 0x30403b89d08e63) (w 0x85c1b08253017e 0x24cc1bd837f028e 0x1a4c0fa496d8d9e 0xf0c24449dd8cfe)) (q (w 0x2bee188838495a3 0xb9417182b90551 0x2cae06b8b8e95fb 0x2872598c4791439) (w 0x287259cc3ab0a7e 0x126c59e4b658a76 0xc8430c4b3d87c6 0x2e7e1aa837a971f))))) (q (q (q (q (w 0x6ea5d4c35506f9 0x148c01681cf05b2 0xc2c3094bad8912 0x15fc31a4bb18bee) (w 0x2ed62fb86329767 0xa9a2bec57d0c69 0x2ede1a283490152 0x149429f85a1105d)) (q (w 0x1c40348a929773 0x158c12081ff040e 0x2ee441785650b4e 0x149429f83df07b6) (w 0x164427a4a938d8e 0xeac1ed8a1c9777 0x2ef457686e4977b 0x2bb636384dd1052))) (q (q (w 0xda448a859f0c55 0x10bc3ba816f103a 0x167e0a489210ea6 0x2f45498a751035) (w 0x5242cf8489167a 0x2ce427283d7105e 0x12bc41a8bbd143a 0x1cac27a84bf0f7a)) (q (w 0x1da4374865d1242 0x12e425d86e516ca 0x20a4363882515da 0x193c34581f29527) (w 0x167c2b38bb896cb 0x287459c84e5105e 0x12bc41a882d177a 0x248439584bf0f7a)))) (q (q (q (w 0x2bb425c84bb0dca 0x2a4c41486c7104a 0x167c25e8aee8b3f 0x2e843724a93904a) (w 0x167c25e84dd1526 0x1cec2dd459f904a 0xa741724a938eca 0x111c2434aed81aa)) (q (w 0x2e860788a8495df 0x1b9229ec53d1575 0x17f25dcc3ab075e 0x2efe513854b0316) (w 0x2dc41eb858b0b22 0x167c2488829143a 0x15f25e0cbb90d8e 0x20a441086e512de))) (q (q (w 0x13441f287bc8dcb 0x2eac26e84e5095e 0x197437b86e50792 0x20c42cf84910ed2) (w 0x10a457f43e59782 0x12bc2598aea8dcb 0x29842db862495d7 0x1cac3a985a115d6)) (q (w 0xfac41889211626 0x20b441785670b3e 0x2874292853907ca 0x20d45dc86c71052) (w 0x2bae1db8b708b6f 0x143c57fc5251479 0x13ac3b2870915d6 0x20c424885b71056)))))) (q (q (q (q (q (w 0x1b1c2cf83e5105a 0x1b945b845b79772 0x12443b486e909ba 0x167c1f2882d07d6) (w 0x20a42db896f1772 0x1b96363853b1042 0x25bc1db8a9f09b9 0x1da43748baf175a)) (q (w 0x208427b84911052 0x167c1f2882d07d6 0x1b1c37286190b6e 0x2bdc35185788dcb) (w 0xf4c204859b042a 0x109c28785530ab2 0x2a3437487090e3a 0x13ac57587690eca))) (q (q (w 0x16dc30e86e51056 0xf9441683eb1772 0x12443638601104e 0x2b2a1f2c8310b3e) (w 0xf5c240459f8892 0x7fc1a245b7956a 0x117c2e946a3853e 0x1b96061814688bf)) (q (w 0x2a7e20d84110945 0xed255ac0cf1609 0xa7c1a34acb882a 0x2c162c0863095d7) (w 0x13942698167167d 0x248439585a709ba 0x14941d48bb90922 0x2c4e1f284f307b6)))) (q (q (q (w 0x1374272816509a5 0x2c4c2178775167f 0xf6c1d48bb90922 0x2092589c3e509e6) (w 0x13cc1eb8b13120a 0x2cfc5414b1387ca 0x24e43f94a8387aa 0x206c1aa8331103a)) (q (w 0x171c24a80f1068e 0x122424080bd088e 0x1bdc41282e70d8e 0x24843a986290ed2) (w 0x2ee454183e50baa 0x2c4c30886190752 0x20d436383e509e6 0x20744d389c68fe7))) (q (q (w 0x1ef41af881a934f 0x12b425f8b4d0236 0x18a422c8b4f167a 0x24843b487530dd2) (w 0x18442ea88350fe6 0x1fce36383e51626 0x5240b2816f134d 0x10a4217877509ca)) (q (w 0x18442ea88350fe6 0x1b1c589861905ce 0x206406189388eeb 0x206c1a3827b053e) (w 0x1e6440e89c706aa 0xf940b0813302ce 0xe042d947f38292 0x2994312881d0aca))))) (q (q (q (q (w 0x1ef449086c50ea6 0x2e9c4b181490fe6 0x184430c85d505ce 0x1dd44178a3b0a7e) (w 0x13cc5dc88291042 0x1dd641a86c707ca 0x13cc3ba84af1745 0x25b437c477587ca)) (q (w 0xc4440e80f9092a 0xb9c3ee881f104e 0x1ef40a4853f105e 0x137425e882509a2) (w 0xf5c24480e30f32 0x185430883db09ca 0xf9427987750bd6 0x15841a647dd8d8e))) (q (q (w 0x173407880ff1036 0x24e437b827b092a 0x2f43ee88190ed2 0xf5c2db8489088e) (w 0x13443de861505ce 0xf6c26e84bd104a 0xf9427985eb0c22 0x14fc2cb87750d8e)) (q (w 0x1dd42f586110a76 0x12bc36383e509e6 0x17ac30883db09ba 0x1b1c1f284f30eea) (w 0x16de1af8b3287cb 0x1a7e12c86670d3d 0x1b1e1d585f5144d 0xed23bac57f0c61)))) (q (q (q (w 0xf6c30847dd96ae 0x25fc31783b48fe7 0x186e2ea861a9033 0x195a1d0c3a10dbd) (w 0x1442413c24f04a6 0xe1a4b6c52f033a 0x99c4ad49a78622 0x12524adc3870712)) (q (w 0x1cc42f24a839592 0x117406a84848e63 0x174616b85d09627 0x156250dc40f1435) (w 0xebc2c24b3383e2 0x2cfe4a28346967b 0x18425a6c27b05bd 0xf944114b4f8c5a))) (q (q (w 0x2d5e2fb861487cb 0x1d5c59185f70c25 0x13923abc26904de 0x191c5964aa7954e) (w 0x13845d3c3e51747 0x1c8637487209773 0xf943208aa71039 0x208c5d384e4954f)) (q (w 0x12140718170974f 0x1cf4591844704d6 0x16cc275875703aa 0x17ac2fb862d1062) (w 0x20b430883eb0baa 0x162c4ca853f1056 0x13945d3882f0b1a 0x2084414896f095e))))))))) (q (q (q (q (q (q (q (q (w 0x2a9c41a84dd09a2 0x2cb239ec8251046 0x139439e88330c8a 0x20ba39ec3e51046) (w 0x20b631f882b955a 0x197c19e4aa787ca 0x13cc2f587f2955b 0x2d1c5dc882e9647)) (q (w 0xb425d3c73d1046 0x2eac4b74bb98d66 0x20a44108b23174e 0x208c39e8aa7106a) (w 0x20cc321882a954f 0xf94411873d154e 0x20d43208b2c8e7b 0xf9426e84e5097a))) (q (q (w 0x1922415c8230e7a 0x20b441a4aa78516 0x20b6415882307ca 0x20ba41ac31f0c31) (w 0x12f427088231746 0x2c8e1f2873d105a 0x10f42fa85af1031 0x20b45918a3b086e)) (q (w 0x20ac39e88291042 0x190c5a3882e886f 0xf9421b88331056 0x10de112863087cb) (w 0x1cf62f185e116a9 0x125240cc41300cd 0x29c0bd482b81fe 0x1a2c0fb482d805a)))) (q (q (q (w 0x80c1a448338c9e 0x2cb617f884e9647 0x5f25a3c2050699 0xda44284ba380aa) (w 0x2f061af862a974f 0x2f0e298853316a9 0x20fa32dc65b1411 0x41432a4bc580fa)) (q (w 0xd8c1bd4bc78202 0xad43144bc985f2 0x193a5e5c36306f6 0x194a5e6c243048a) (w 0xed25e7c103020e 0x13745e8c4cf0996 0x90c122818497a7 0x2f5e038877697ab))) (q (q (w 0x211400a80110fc5 0x13345d387be97b3 0x2c5ec4ba7899e 0x2f6e038883e97b3) (w 0x2f625eec097051d 0xc741c54bd9908a 0xc5c1c34bdf84da 0x2f8e133838897c3)) (q (w 0x18d25f2c2a3068d 0x251422f4be7844a 0x17325f4c83d0fc6 0x20fa5f5c29b0bde) (w 0x2bcc3774bed80e6 0xd24054834495e7 0xc5c18e8bd897df 0x26fc4f28a0097e3))))) (q (q (q (q (w 0x25fc2534bf386be 0x2cc6598861097eb 0xa9a5dfcbbf1439 0x20b42444bf7857a) (w 0x1c2c28a482d8902 0x1ce42de470b85a2 0x2fe6052817e8e73 0x12b425484731595)) (q (w 0x172c15e82a49597 0x90411f4bfb8ba6 0x2ffe22c85d297fb 0x11642e582bd0ba5) (w 0x300e10889d09803 0x116460082a50ba5 0x95c32d8ba8980b 0x301e1fe84a48cb7))) (q (q (w 0xdf2604c1b705c5 0xed2605c35302b2 0xaa41704c0d8782 0x2bf40de818b039e) (w 0x68c0cd89d0981f 0x68e27585ba8337 0x14942ea8b1f0b45 0x238258fc6190c2a)) (q (w 0x1a2c3274c119372 0xe3c1d083bc8d17 0x16fe4e985be8743 0xb32609c69b0469) (w 0x13ec4e84c15850e 0x9a41c24c17872a 0x306e1eb84889833 0x16a116c22d0671)))) (q (q (q (w 0x186260ec221044e 0x65c5a64c1f9836 0x1a6c32f82350672 0x130459b8bf4969b) (w 0x2fd64fc84c18756 0x2862610c5830c69 0x159c3134a19832e 0x309627585bc9847)) (q (w 0x2522613c5eb14f9 0x184415c85050eea 0xe6c056861514a2 0x30a62f585cd0b96) (w 0x22dc615c0710f15 0x30be0388778985b 0x1cc3c54c3190b2 0x1bc3bf4c33916e))) (q (q (w 0x22461bc07d186b 0x30ee4cf83e49873 0x12a261ec42f0b4d 0x31061f98c3f8976) (w 0x30ea621c4590b95 0x311e2c98c4580fa 0x312642c80f70f91 0x312e43280f70fa9)) (q (w 0x31361a4805707f5 0x23f261ccc391875 0x18fc2d04c4f8c8e 0x139409984d298a3) (w 0x30dc61d4c5389ba 0xf7c2c98c3898ab 0x162c2c88a2707b6 0x158a61cc6110a0a)))))) (q (q (q (q (q (w 0x31360ff8225189a 0x89c2b1805307f5 0xea422c8c4d1872 0x7fc2c58591144e) (w 0x185415c894912a6 0x172c1cd80ad14a2 0x30e630885050b9a 0x18ea626c24b10e1)) (q (w 0x315e1aa89f593ea 0x1a5262cc07d10e1 0x21fa0f9c1f30ca6 0x1b7262dc78d04c6) (w 0x317646e80110016 0x317e12f825b0015 0x318612f825b1291 0x217c008800b0fcd))) (q (q (w 0x8fc2ca81be98c7 0x318e00a8c62837f 0x319624e847308c1 0x18d431884790bf5) (w 0x4400a87ea98cf 0x252a634c8770016 0x120a635c5cd153a 0x2ac2e74c6d88b6)) (q (w 0x27de4fb85fa98df 0x82420d858f0b09 0x31c64aa86330c62 0x8fa639c2b90689) (w 0x17e263ac1d5039e 0x1d142e645f993ee 0x13744cb84d293ef 0x31e6039885898ef)))) (q (q (q (w 0x13be32b870309dd 0x50263dc3eb084d 0x31f626784e30832 0xff20dfcc75037d) (w 0xb9263ac4ad14aa 0xc7c0054c7f836a 0xa9c1a34c818632 0x1cc4564c8392ba)) (q (w 0x27ec45c4c858f02 0x32262eb88f2990f 0x322e2c5858d0e51 0x32362708a4309a5) (w 0x1392647c5eb0c61 0x13ac4234a6f94de 0x22c20c80689923 0x8e46394085810a))) (q (q (w 0x106620d85848117 0x134a592c5d51649 0x1384649c3a90756 0x325e18f838a992b) (w 0x18ca637cc6f17c9 0x138220cc6310832 0x2aac06c4c99895e 0x10fc1da4c9b890a)) (q (w 0xeac5734c9d8872 0x1dca573c6150bfa 0x85c0e382b3080e 0x168c31386250b42) (w 0x10a427244078c7e 0x149c2d147738292 0x16ca650c24b193f 0x25bc31a4ca38a7e))))) (q (q (q (q (w 0x329e02b811c994b 0x15362d9858d0a99 0x25ba654c5f70c61 0xc7c1c24cab8a7e) (w 0x32be51d84dc995b 0x18c2658c96f0c65 0xfac24b4cb38af6 0x110622083b4996b)) (q (w 0x129a594c5d51651 0x241e34cb7822e 0x2af265cc46116e2 0x155255ec63f0ace) (w 0x31ac1704cbb83da 0x1a86350864e997b 0xb7a65fc53b0769 0x24a43b34cc18622))) (q (q (w 0xc341c5492989d6 0xaa2662c25f1987 0xaf42e38cc7815a 0xeac1d784449993) (w 0x33361f588f69997 0xed2667c2bd05bd 0x127425d848107ae 0x1212506c4dd141a)) (q (w 0x1cdc3134cd18156 0x12041eb8a9a99a7 0x335e12d838499ab 0xb8c16f80a50551) (w 0x336e0f1823e99b3 0x3b266ec3dd007d 0x30da66fc03901a2 0x52c3724ce18886)))) (q (q (q (w 0x338e1908ab08dcb 0x339624083d70c31 0xd1c1a4820317f1 0x33a6029806899cf) (w 0x9e2675c4bf09c1 0x1dda676ca3b193a 0xe7427b4bdb97b6 0x1d161ce874489ef)) (q (w 0x31922d8c2250b61 0x14c40c4c658156 0x161e28385869033 0x2fc20e9c50503a5) (w 0x57c5f04bf1861e 0x2f7e0b48bde82bf 0x2ea250dc39b1435 0x135c5784ba98c82))) (q (q (w 0x282631f8a0895e3 0x1af24a4c0151291 0x18fc50046bd8c7a 0x2f8606b8c7e9403) (w 0x2d82538c4d514e1 0x135458c4b6189ae 0x2ce61d68b389633 0x305a5e4c63d1791)) (q (w 0x190c6504c1782f2 0x32864ba8a6298ff 0x1b1a57ac9b115e9 0x18fc5f946c78766) (w 0x196e323865a97e7 0x7ca565c9f91595 0xecc5fa41f382ea 0x33be2c98a6297eb))))))) (q (q (q (q (q (q (w 0x2972496c6431259 0x13543994a5d8c7a 0x2dae3218b6a8e67 0x2d524e3c641138d) (w 0x13f45e14b5589fe 0x2f2e3208bca9787 0x66a39ec4ff0e79 0x13f4584419b82e6)) (q (w 0x285e2458a169613 0x2c7a486c63d1219 0x6544a44b1f8c7e 0x2e9631f8ba49293) (w 0x2db2637c2a318dd 0x13142be4b6d8c86 0x15f626a8a60898b 0x2d6a3abc2650ead))) (q (q (w 0x190462b4a618c82 0x315e110858496b7 0x1fe002866500fd 0x318a332c9c10709) (w 0x17fc2e64c6390be 0x1f440d4cf1953a 0x33ce0da8afc9037 0x33d600380090239)) (q (w 0x19241b282fb0c9d 0x30405f837d06fe 0xaac31d8a850d9e 0x974429879d18c6) (w 0x5bc0b5824104c2 0xf541ec80870112 0x98642a885d0fca 0xf1a67bcc9d09bd)))) (q (q (q (w 0x1f0267cc81b0b2a 0xf64130808702ca 0x10c0278cf907aa 0x21e07884d91036) (w 0x1f9c130c0a319a1 0x21e0a48859010e 0x21ac40dc369138d 0x137425e886a99a3)) (q (w 0x59409080870c82 0x21e1ea816f10a6 0x144267cc319070d 0xc1c1c24cfb89d6) (w 0x4c00b87ea99fb 0xaa400481bc99ff 0x340e1e384889a03 0x61a682c0ab0ba5))) (q (q (w 0xa5c1508c6903f6 0x1ad41804cff99fe 0x149c48143018cce 0x111426e46b591de) (w 0x341e1d583af08e6 0x14d2684c68d034d 0xd7c35e4b85970a 0x23ac29388fe9a17)) (q (w 0x239c29388f49a1b 0x4400a86d89a1f 0x344612f825b18be 0x2c00880150dfd) (w 0xc1c1888d1391c2 0x126268ac1d504b6 0xfac2ac4d1787d6 0x346e23a84849a33))))) (q (q (q (q (w 0x34765b089690c51 0x1a2020c3df0081 0x9a457d4d1f883e 0x348e05183469a43) (w 0x26dc692cb0b068d 0x6f416e4d27831e 0x18d216ec0090146 0x34ae2bd8d29897a)) (q (w 0x27c2696c57b0c69 0x34c1704d2f84de 0x34ce14f8c6a9a63 0x1ca238fc71f0ab1) (w 0x2c120d9ccf10366 0x182269ac5810bf2 0x16242b147498e92 0x23922c4c3f71882))) (q (q (w 0x34de47088dd0bae 0x1bfc4b585d718b9 0x34dc0058011002a 0x8fc16a834492d7) (w 0x96c69dc1f91a73 0x4400a81809a7b 0x252269fc5030016 0x540bd4d418526)) (q (w 0x17f26a1c1950022 0x175c47c4d4588ea 0x12cc4654d4791fa 0x8dc1c24d498fb2) (w 0x8445b24d4b936e 0x1afe34086be9a9b 0x353e18f825f0709 0x2fbc1a48057023d)))) (q (q (q (w 0x354e23c8bbe9aa3 0x18526aac5c71935 0x149c3044d5794e6 0x159c2c988489ab3) (w 0x357622c8aaa9ab7 0x310a6afc1170951 0xfdc37e4d618baa 0x192e3258a088dfb)) (q (w 0x2eec2b14d639402 0x99c1368d409777 0x359e14f83449acb 0xa7c3b5802d05c1) (w 0x6c46a082e09ad3 0x31943194d6b805a 0x2cf42fd4d6d8e96 0xb0459ec41918ce))) (q (q (w 0x127e24f8d509adf 0x17f26a8c3db0c31 0x14426b8c29f0526 0x89463347398e72) (w 0x199c6844d73967a 0x35de1f184ac9aeb 0x1af26bcc0d505c1 0x18a235ec63d151e)) (q (w 0x1bdc3a98495164a 0x2d7a592c7691242 0x5b41c54d7b8a82 0xb3a6bfc31d1afb) (w 0x334c2de4d81850e 0xc2c1898d3e99a7 0x17f423a8aaa9b07 0x361e26c87a49b0b)))))) (q (q (q (q (q (w 0x1eac00880150f2d 0x1c526c4c7ab0016 0x235400a80110016 0x36360fc8bee9b17) (w 0x363e00a800b02f9 0x54008800b0fed 0x68441f4d919162 0x3dc3e54d939166)) (q (w 0x365e61b83e49b2b 0x2c6c880730031 0x1d5c2fb80150022 0x9a42d58c110c26) (w 0x1804559838504e6 0x1d5e39d86768b57 0x365a559c5eb0c25 0x31e43bc4d998b1e))) (q (q (w 0x366e27588c298f3 0x36526cec0730ef1 0x183c3184d958212 0x16b62d684e49b3f) (w 0x136c2d94da18702 0x367c31a8da10712 0x18b46574d9f8b56 0x65428386110bea)) (q (w 0xc6418f8d9f0b02 0x14fc6584da18b56 0x16040ca8da10c1e 0xc7c18c8d9f0a0e) (w 0x27b416645ab8b56 0x1d424f6c1a11976 0x13ac4f6475187d6 0x11a45a249ed850e)))) (q (q (q (w 0xf3c0e48537080a 0x14542ac85c10b7a 0x7b44f682350a22 0x27ac493869909d6) (w 0xb3435589d30d5e 0x22e2355c1a1050e 0x19a4f6c78d00e6 0x5060a0813b009e)) (q (w 0x29c25a2c0f90f81 0x4400c4cb19322 0x5400586d89b3f 0x31726d0c8d10022) (w 0x1bc3c44c5d802a 0x304e609863a9b47 0x369642781a111d9 0x24126d3c06f0f1d))) (q (q (w 0xf544824da987ae 0x241428b8cd49b57 0x27e46d483b51496 0x36b622c84a714aa) (w 0x300a6d7c63f0ecd 0x1b92601c235008e 0x175451f4db181ee 0x1c2430489470a22)) (q (w 0x2de251fc91b0cb2 0x92c1be4db38536 0xbbc0a9837a9b6b 0x334068817c9b6f) (w 0xc6c18580d89b73 0x2d826ddc00f000e 0x14143084dbd94b2 0x241c43e4dbf8a12))))) (q (q (q (q (w 0x313c1bc490793fe 0x191447d4dc18e9e 0x159c65d4dc38c8e 0x2c861788b209b8b) (w 0x5bc6e3c2630711 0xe6c1d38af49b93 0x7f46b34dcb873a 0x12cc3208d1c9b9b)) (q (w 0xc8c6c84d1d86d2 0xa7c2e74dcf8636 0x374e05284849ba3 0x2aba195c18f0655) (w 0x4f26eac63f085e 0xd8c5864dd7895e 0x17944138742961b 0x178c2774dd9856a))) (q (q (w 0x7c0d54ddb8bae 0x8c0d441ab846a 0xbcc17586568047 0x182430f85a28353) (w 0x193c34381aa9bbb 0x37860d085109bbf 0x19226f1c9eb0aa9 0x19fc2ba4de5820a)) (q (w 0x159c6f18dae8aeb 0x2ab6556863a8cff 0x379e27084cb1939 0x95c61e4de989ca) (w 0x18ac2a884969bd7 0x111c2ea8b109bdb 0x37be0b383889623 0x36ba6f8c167070d)))) (q (q (q (w 0xc6430a4df39376 0x19226fbc5ef1beb 0x98c5be4df9818e 0x88e111813896fb) (w 0x27be30489ef0b45 0x193a6fdc4690bd1 0x11bc05946878d0e 0x11be2ea89ce8167)) (q (w 0x2a826fec5eb0c65 0xc5c5584dff850e 0x380e3218d589c03 0x29826fac5f71be9) (w 0xf3c29b4e058496 0x379229bc5110a2a 0x3146fc4de58202 0x27d60f689f49bf3))) (q (q (w 0x1cf2543c0bd150d 0x2f44b94e07848e 0x16f46fd85c092e7 0x1a0c3a184ed1bf7) (w 0x16f2704c64f0cae 0x1c040c284ed0bb6 0x25fe4bf86329c17 0x383603c80750ca5)) (q (w 0x14d2707c0ad0549 0x86c2d285a307a6 0x110c58d4535842e 0x384625e84e09637) (w 0x1852709c96f09c1 0x10ec2204e158642 0x1106275867e8877 0x19fe30a82bd15cd)))))))) (q (q (q (q (q (q (q (w 0x1adc48b893f0675 0x4241be86c50ce6 0x24fe16086308d6f 0x2b9e0c785f70831) (w 0x179a70bc29716f1 0x179e304860d08d6 0x15e25b4cb690af1 0x92c3af4e19880a)) (q (w 0x101439385789c37 0x387665d85590cae 0x14da498c5271261 0x388632b8e1f8e32) (w 0x2f525eec2ad17b9 0x204c64f4e239c1a 0x3362409c6450a4e 0x2f41714e25835a))) (q (q (w 0x38a621f896e9c4f 0x1382715c4d113d1 0x28ec2724e2d82d6 0x1f6a718c4cb1c5f) (w 0x1efa719c7d70bae 0x1a9c1484e3585e2 0x38de03888708d4f 0x22f25cbc203172d)) (q (w 0x1f445d4e3980fa 0x38f603e87c89c77 0x1a9a71fcb0716c1 0xdfa353c1770126) (w 0x2e82720c2ed04a2 0x1afc1b84ba18292 0xd24028813e86e3 0x390e1b487c88d7f)))) (q (q (q (w 0xf92722c07d1169 0xba43274e4780fa 0x171c2e48c389c93 0xed42a286189c97) (w 0x38de71b877a9c9b 0x1f22727c06f0f21 0x1e32728c76f00e2 0x395645c8e5380e2)) (q (w 0x22e272bc079179d 0x11e46b84e5980fa 0x248436289c29cb7 0x397e03e88b69cbb) (w 0x2cb64ec8b2d0f35 0x27664ec8a030f3d 0x280e0ca80111b1d 0x47a6c7c5070c61))) (q (q (w 0xd12730c0150022 0x237462e4d259a4a 0x398e03e8d9098bb 0x16602c855f16f5) (w 0xb7a2afcd411a49 0x2c0088b7b82f6 0x399e03e87f69ccb 0x2ea734c24b18b1)) (q (w 0x26ba04ec09d08fa 0xda447e4e6b88fa 0x3e44634e6d8faa 0x19243914e6f8faa) (w 0x39ce1e384869ce3 0x39d65018e610699 0xe4c444857d1131 0x39e603e88589cef))))) (q (q (q (q (w 0x39ee03e8c491509 0x2a8273ece7907c9 0x3fc3e44e7f84f6 0x8bc5564e81915a) (w 0x3a0e084835514c2 0x3a1628084fd0c0d 0x2b1a29cc5390c31 0x2408f4e879a82)) (q (w 0x24dc7364e89800e 0x35041a34e8b86f6 0x39d64a48e749d1b 0x367e00580151b3d) (w 0x3a3e3ec83691205 0x492735ce6b01dd 0x20da092c0070012 0x17d430a4e918212))) (q (q (w 0x39964a48e649d27 0x3a5608a81110fed 0x23d25bdc17f16f5 0x19ac06449db93b6) (w 0xc2414b8d308193 0x19141258b208cd7 0x2dce3628b729d2f 0x3a0a74ccbc30b4d)) (q (w 0x191c70d4e838c82 0x3a6e6b886149c37 0xc9a540c0bd1501 0x167c24a432783aa) (w 0x11ec073459f892e 0x3a7e14d83469d3b 0x22da750c0470ca5 0x1f62751c8b50ace)))) (q (q (q (w 0xbc445d4e359c6a 0xbc46894ea5907e 0x5437d4ea797b2 0x18d2754c0110016) (w 0x543714eab898e 0x2492756c0110016 0x3abe45f87f91112 0x202446b889d1249)) (q (w 0xa60e880289d63 0x746143822d1829 0x172c2e680ad12a5 0x42c0868652845b) (w 0x43662c881c8217 0xd1a40ec6c71c99 0x19ec1824e4d8156 0x19ee0f68ae2860b))) (q (q (w 0x1c7e0f6871f15e1 0x1892390c7210ddd 0x8745014ae392d2 0x3ad61368c369d67) (w 0x252275bc1a119f5 0x3ae64b88b3d04de 0x22ca75dc273186d 0xb9c6c04ebd80fa)) (q (w 0x3b0603987869d7f 0x21a2761c07d1159 0x3b1643088651ab2 0x121a763c18f0831) (w 0x547324ec98b86 0x2e346984e65832a 0x63c13c4b8d81a6 0x1c43c84ecb8316)))))) (q (q (q (q (q (w 0x1dba767c8bd1d9b 0x1f4a768c77901ee 0x3c459d4ed38eaa 0x4400587fa9dab) (w 0x23647564ed7802a 0x3b5e4608ed69d5b 0xd1276cc30b16ad 0x25c46a08edb9406)) (q (w 0x367e3c28d9e9dbb 0x4ba76fc07d1161 0x7645af40df81be 0x3b8e07c87c89dc3) (w 0x22f24b0c30d12c1 0x3a8c3154ee59d46 0x11ec05c4ee7917a 0x252209cc139027a))) (q (q (w 0x25244c74ee99822 0x34d60c78d349dd7 0x3282776cd65158d 0x252e4a583af08f2) (w 0x3bbe73c89171d85 0x8042b182250709 0x89c1fd85629de3 0x88a032c21f00ca)) (q (w 0x424466421f8702 0x18409f422390d6 0x3bd60b18be29de7 0x6ce0c581b315b1) (w 0x3bde06a80d70301 0x23e25f9cbf30f91 0x23da77cc8fd14ba 0x23ea77dc86b03da)))) (q (q (q (w 0x23b447a89db0882 0x349a220c90311fe 0x3be447d4d278526 0x25240058a309df3) (w 0x4cc24e8e889dfb 0x10de21b84189dff 0xe12780c527159d 0x3c0e16f8ac7039a)) (q (w 0x17ec2c184751941 0xaa2782c6330c6a 0x3c1e5638acd057a 0x17e62bf85f90ee9) (w 0x5f22fdcd1b0bf5 0xe6c587830d1ad2 0x158470b8a571406 0x1544b885970d46))) (q (q (w 0x346e6b3829f068e 0x18d41c48eff02f9 0x3bb61368eec9dff 0x3bfa784c1090675) (w 0xd1c10e82210156 0xa7c6e68d6714ae 0x3bfe11282789b9b 0x26ba74cce990b49)) (q (w 0x34c424280e908ee 0xc40de4f0b81a6 0x2b1c6808cd89e1b 0x1e2c2b38c9e9a03) (w 0x3c463c88f0f8f12 0x23e44788d471849 0x32262b38c889e27 0x23ac47385d71845))))) (q (q (q (q (w 0x1e3a611c8e911de 0x3c5e45d8f1580e2 0x3c6653a89170f95 0x375a78dc5671521) (w 0x1f3c7544dd780ba 0x25c460c8e869d53 0x1ce03988b29d0f 0x10278eca01118d)) (q (w 0x89c68f404183be 0x276161809c844f 0x36b2483c22b120d 0x23446884d1f8a0a) (w 0x31ee26a8c7a9a23 0x34d26d6c6471bd5 0x63c2fc4deb8b56 0x348e0528d228bf3))) (q (q (w 0xd1a558c31d1561 0x191c49b4f1f8526 0x327e3218c9e926f 0x2e125dec3ad1779) (w 0x5d45b24b8589fa 0x35360ba8d4c96cb 0x376a16ec0a905b9 0x13fc2ba4ddb82f2)) (q (w 0x5760ae8de88aeb 0x14d25b4c4ff16d1 0x5dc13e45358306 0x127e24f834884fb) (w 0x283233fc9b90cfd 0x18f474c4a0d8a0a 0x2c563238b149d33 0x376a65ac4d51969)))) (q (q (q (w 0xc1c6a54ddb8a02 0x2c863228b209a97 0x167a557c63f155d 0x3c4c47444d589aa) (w 0x884501459f91f6 0x3b6e4a48eda9e27 0xe1a661c26d1985 0x331c2424f21860e)) (q (w 0x363c77e4cc785c2 0x331e2fd8cc7061a 0x27c2791c16f186d 0xd1c78982211d72) (w 0x27c663389710692 0x329a75cc4bd09b9 0x174c25384a30542 0x3c962578a96994f))) (q (q (w 0x2db2793c39b0b95 0xfec5dd464b8c96 0x3cae07f87da9e53 0x3cb642d84b30f81) (w 0xd145f7811302fd 0x297435a4f2f8692 0x5443b74f31959e 0x3cd60a587da9e67)) (q (w 0x29d279bc14b0fa9 0x29d279ac7db1e6a 0x32742724f398296 0x3cf671684b91e77) (w 0x3cca072c0cf01c9 0xd1253bca770296 0x35cc2bf8f131a82 0x1a3a799c97118ce))))))) (q (q (q (q (q (q (w 0x155c0d58401072a 0x159c0f68a091b8a 0x149c29885e10357 0x248c74286b50a66) (w 0x24843a3872b159e 0x1d9c34c8a8d0e3a 0x28262148aae8d1f 0x13ba742c567193d)) (q (w 0x37144a6835909f6 0x12dc36b43598ace 0x165a277cbc1030a 0x16541f24f3f8456) (w 0x3d0e14e817e9e83 0x3d163c380711165 0x3cc65678f311a19 0x308e477835f1845))) (q (q (w 0x1e4c3d98d0b0f6d 0x3d262c983e49e8f 0x3d2e2728cdd01dd 0xf9277ccf311df1) (w 0x3c945004f318b1e 0x178436d4f25957a 0x3d3e21986d69e9b 0x2b1a79bcf370f61)) (q (w 0xa7c699858f0366 0x3c420d9c58b0e52 0x1cac6d3890f00de 0x9041f2816f1242) (w 0x236478d88d49e23 0xe5c1da8d3711ca 0x132c25f8bab16e2 0x290c27284e1095e)))) (q (q (q (w 0x243e293890e9a6f 0x243c2d18c890c11 0x3d4649087470e56 0x2b5428880250741) (w 0x12342d38c3d0862 0x1ad43c884eb091e 0x238c47b88ef0f6e 0x24843958f511202)) (q (w 0xe1a7a8c7650e12 0x99c7314f539e46 0xc341838c371eab 0x3c8c1c44f579ea6) (w 0x1e227abc3e51eae 0x13ac6694f5980e2 0x34ec6894f5b8bae 0x362c7428eac9a77))) (q (q (w 0x3d7612f82411a22 0x8dc1a18ba1070d 0xa4c17082df017a 0x335c490872b1eba) (w 0x2e86101823e846f 0x5fa11bc2370709 0xa4c63080d71742 0x65c16f82e3053a)) (q (w 0x23bc35a84eb0a22 0x239445588fd11ee 0x2e863b287091202 0xb841a181511da9) (w 0x97c1318d410f1e 0x15540f1838511c2 0x1ed447a84eb0ace 0x8dc47f88fb11da))))) (q (q (q (q (w 0x1c747ab8cd71742 0x96c7ae4237951a 0x18242938da08687 0x2d025d0cead12d6) (w 0x34f45d04b41876e 0xb9c49087471eae 0x34f611b830d060e 0xc3469e8d151a75)) (q (w 0x8de7ab8237060e 0x1dac11e89b719e1 0x1ca411b8d33053e 0x3c2a11bcf570b26) (w 0xc3c53583851e22 0x13ac39c4a6b846e 0x25ac6a088d10a4e 0x344c6c58c5d1d5a))) (q (q (w 0x9ec5358cd7035a 0x34c17181970526 0x8dc1878d31053e 0x6f650981bc8e73) (w 0x29ae06982e3039a 0x1ce42c98d7d061e 0x340211bc237061e 0xe1a39cccd9039a)) (q (w 0xd0a69dc3851e22 0x8ac4c18ead1be6 0x1f421a1c25b04be 0x1f4a4c1c8611846) (w 0x327c2b3886314ea 0x18ec49981671306 0x52449087530e56 0x7c2ec83a09847)))) (q (q (q (w 0x2b5428885690866 0x327c61e85a70b7a 0x23bc35a879109d6 0x308c48088e311ee) (w 0x1c24490872b017a 0x2a344e9859f0eca 0x23bc35a8cfa8743 0x2bf2219c90111ee)) (q (w 0x9ec14a83a10476 0x8dc1a182630482 0xf3c37083bc987b 0x1c40368bc70a22) (w 0x1e2c43284eb1252 0x23e444e88f111d2 0x34f654287650e12 0x5dc69e8c230865))) (q (q (w 0xb7c05e83a1032e 0x98c0a48c3d05c2 0x9043b287091a76 0x13ac47b43a1846e) (w 0xe861d083868867 0x23d43c78dd51175 0x98c1d0890311f6 0xe861c28d3b0482)) (q (w 0x2e841338f511865 0xf944908ef90e8e 0xc3c18382e70686 0x308e1d08241061a) (w 0x8dc6118d150881 0x59c69b44418742 0x3c941af8e329847 0x168421484e502ce)))))) (q (q (q (q (q (w 0x175c64488f310ce 0x1d1c30487530e56 0x2f479c4c3d9242 0x308c1db8e330912) (w 0x1edc43584eb15aa 0x182461e890111ee 0x18ec499830f0a4e 0x1d9438489210e8e)) (q (w 0x30f61d082e7046e 0x24843a98c231305 0x15b425b8a909307 0xa046118b090faa) (w 0x167c4328609091a 0x23f46a388f10f62 0x30f447c8809113a 0x274c5d0820d1306))) (q (q (w 0x24845468ef90e8e 0xc3c18382e7046e 0x24924c1c3a1061a 0x189c5c1846d0bbe) (w 0x1f622efc35f1782 0x14ac29485df1bde 0x159c46f88a51022 0x24843a9820d09d6)) (q (w 0x22ea2efcdaf13d6 0x177c55e850f0842 0x13ac49389eb0aa6 0x23d46898daf0ace) (w 0x240c47d88ed10d2 0xc34220898311fe 0xe8611b83a1060e 0x18ac2ea8c431e59)))) (q (q (q (w 0x9041c244218c4e 0x1eda220c567193e 0x5b40b380bd1e6a 0x8d40cb838705c6) (w 0x1e422efc9330d36 0x904126838b02de 0x177e4358efb0bbe 0x1394492c16f1b45)) (q (w 0xe2c12085a70852 0x149c2ef8441124a 0x177e490872b0c76 0x1edc492c0bd15c9) (w 0x19ac3c882e1119a 0xd0c13182971802 0x24cc1c2886b0e52 0x24943d749838c76))) (q (q (w 0x19ac78782e1118a 0xd0c13182971802 0xe1443187290482 0x177c1f289830882) (w 0x18ec49089330e56 0x2d32220c3a1046e 0x177e0f6835906ba 0xb8446189250f59)) (q (w 0xa5c600866b0f0e 0x177c1f28d1104c6 0x24cc40085b50482 0x26ec4f58753070a) (w 0x239c6d7863b1242 0x1ca422088ef10c2 0x230a220c3a1046e 0x2f0425986271ac2))))) (q (q (q (q (w 0x7b45a645df86be 0x231c49287b09307 0x3004335878b05c2 0x1ca41a18263052e) (w 0x59c3ea429790ca 0xf944c1835f070e 0x23c447e8241052e 0xe14432863b1266)) (q (w 0xa5e1d082370882 0x2484395852714dd 0x12340c181aa8883 0x1eb43478359091e) (w 0x233c477886111ce 0x1d4c38e84411002 0x2484546869b0e56 0xb141a183e50c76))) (q (q (w 0xb9c1d085b5046e 0xe04120830f060e 0x17442424183852e 0x310c42d8b61088e) (w 0x259448d86090baa 0xb9c64f872b0e5e 0x18920d5c5670a4e 0x3d3a1a1c5e1096a)) (q (w 0xfa424b43598862 0x310c36d885b01f2 0x18342ea8621091e 0x1cbc4b2891b0c12) (w 0x195c1ac85a10e56 0x21742b3836b030a 0x6ac12a87e510aa 0x1de43e083430842)))) (q (q (q (w 0x149c173816f02ce 0x834187879d0ace 0xe24186830718c6 0xa5c0c183a10e52) (w 0xd640c241ab846e 0x13940b7877904aa 0x182421485e10bc6 0x26ec48d85a30b42)) (q (w 0x8340d5875b0eb2 0x217442a87e518c6 0xc3418382e7046e 0x6ae2b38527052e) (w 0x59c1af80810edd 0x139455e8f2502de 0x26ec3a984290b46 0x6ac6d78921157a))) (q (q (w 0x37a040c5270ace 0x42478c835f0966 0x23140a481670fa6 0x18242ea8c430712) (w 0x3c0449986710e8e 0x218c3d7863b1242 0xe8411b87290102 0x60c14b830f05ce)) (q (w 0x5bc76740818a4e 0x60c040838901bf 0x177c6f787d08103 0x239c2b389210ea6) (w 0x1ca404088ef10c2 0x2060c183a1046e 0x60e62184591295 0x12cc07f8ded1559)))))))))) (q (q (q (q (q (q (w 0x23f41af8183118e 0x2644490875311e2 0x1bc1f24183951a 0x1e2c0b3838904b6) (w 0x3ab40c187d51dea 0xc1c186808110ca 0xe8411b8729052e 0x189c6b08d488103)) (q (w 0x60e3ec835f1782 0x276c6e2850d1825 0x90412d85a307ca 0xc3468981670712) (w 0x1d4c0c18df1060e 0x36bc49089bb13d6 0x23ec47a856710d2 0xe8404088ed1206))) (q (q (w 0x1ce2040c2370e52 0x6ae1c281839d96 0xf9214bc16f1859 0xd0e04085931ea6) (w 0x219c2eb892b1d89 0x175c4f6435985ce 0xdac487860886d7 0x3d24490874702de)) (q (w 0xa5c1a182e70102 0x169c70385a086d7 0x149c484890b0c12 0x1f441af86bc8743) (w 0x3d1c24783a111d6 0x13942708429095e 0x1d1c1738ef9061e 0x249c4dd89210ea6)))) (q (q (q (w 0xd0c1b583591b5e 0x10860408f49046e 0x13841af84af0d79 0xd6421088f90faa) (w 0xd661b582370686 0x61479c80bf1c19 0x22a440a83e5048e 0x164c43587db11c6)) (q (w 0x37c27284290b4e 0x1d1c49986090bb6 0x834490863b0e56 0x1ad440b87b71202) (w 0x20411b835911fa 0xc34187830705ce 0x10a41d043598686 0x1cac3a3870909ca))) (q (q (w 0x3c044908765091e 0xb9c430879d06d7 0xf245698a9a8843 0x139452184290742) (w 0x24843a3836b0f56 0x178c39e84ee86d7 0x248c29985310bc2 0xe864908753159e)) (q (w 0x178c39e82471d31 0x10a425786291782 0x123c24684e509c2 0x1eb41af820d0742) (w 0x225446787d11b42 0x249c3a9836b1002 0x8366d789211376 0x1392123c4531535))))) (q (q (q (q (w 0x2a6a1d0cc951b56 0x834210443188b2 0xc3c18382e71e46 0xf946e58343061a) (w 0x8dc04083590b26 0xd0e0b78c2a841b 0x3fc592827b1005 0xe8421888c70966)) (q (w 0xd7c31d865f0686 0x83443287d5116e 0x83611b83591b96 0xe8421882471919) (w 0xd646e5820d01be 0x8360c58e2481bf 0x37a11bcb55080d 0xe5c1da43599be2))) (q (q (w 0x132c0c88bab16e2 0x13942708ba1097e 0x59c49087471486 0xc3418382e701be) (w 0x249c1b5435986b2 0x3b021b5cdaf1376 0xdac4598da11dea 0xc1c17383e51b96)) (q (w 0x59c2c9830d061e 0xf9406f8df11cbe 0x38e404083590b26 0x37e040859307ca) (w 0x2042c98e3b07c9 0x3c8c405408181be 0xd6622c84a281bf 0xd7c1b5c0f70675)))) (q (q (q (w 0x108679183e4880f 0x1f5a220c0810b2a 0xe1a25ac7b30296 0x28dc64e44ef8882) (w 0x3d541c4450d8916 0x30dc1f2830d060e 0x16541f284ef0882 0x2e1c1da40818102)) (q (w 0x13be1878f0a8883 0x2a4c4b184471535 0x31744b58da109d6 0xe1c18381951b16) (w 0x162c06f89611336 0x1746040858d0102 0x2bd22efc4b31a15 0x1164653860d9496))) (q (q (w 0x19ec13d8cf08c43 0x2522335c63b0cbe 0x3b5c22c8bff1362 0x3c846318d8b0cd6) (w 0xf9421089611336 0x17442c581b30e52 0x163c040858d0102 0xc3410640818102)) (q (w 0xb5c6b684848367 0x6241c28f13068a 0x27c459e8c671ae6 0x3152210c9711a4e) (w 0x2044b883811dda 0x33f41868edc8ba3 0x10842fc85d1070a 0xc3479944218102)))))) (q (q (w 0x10841c48f21070e 0xe6c6e644218102 0x20468d84208ba3 0x3b741838e868843) (w 0x822335cd2f1a6a 0xd1c2e980550ba2 0x162c14f8d670e52 0x108604084210cd6)) (w 0x17466b98239136d 0xc346338f131a71 0x25c42e8838519fa 0x174604084210b26))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(17,10847144907794660253719),(20,126455515504777),(32,128103306305670),(44,15906463915),(50,71032730812560617791135882),(57,126450682683409),(63,193138595101796551330933850118),(64,9298276011972355948638),(66,53199082463666751790989448),(67,497712046715162658492732457018),(69,842274847292006575),(76,127242468005662085500534803),(77,64079857652130375701569672),(78,134700644655253),(89,10183021592041931055122),(100,14462490561363849658374),(101,842274297670213779),(111,12953436321),(114,55617339931263982684405895),(133,122407096840672632358789126),(134,12886327360),(144,119859250954395),(145,107214867234971),(146,119859250946183),(156,54407565547911714012545164),(160,66498447125093785481150608),(174,1026927378205712529),(175,106115020071065),(189,873790146729820294),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(193,4908937404822658870526732519456912),(194,14905419600110310195234),(195,873793445264703622),(202,107214464712872),(205,2089335797133173826439968242941962),(209,13651113095330943262802),(211,10846928735012546469894),(212,123617129618052973334986786),(213,4908937404822917133951513866387600),(217,8929093428670369226921),(221,819750800968704134),(222,1035923583082487958),(223,6826115059173484216454),(232,6369444173129812637842476311650351),(233,1080992019110232231),(238,1049444827861950624),(247,2170465435547780508135207559380998),(249,163425616307353245215308726278),(250,10994736874783114616842),(251,10994736881380184383498),(260,1053937981860438154),(261,1053944578930204810),(262,8929061902373466005673),(271,58337496888945382551404692),(273,1135026965348057115),(275,130302598029450),(278,9003105606937009922230),(283,2329668603827925542803029412029136331589442111276283396130),(291,1094501167584051394),(304,1269907),(314,7084382987553988771984),(318,2028404386284037923462673126735878),(326,11289668611578937106450),(327,282280554095039643588122443794),(328,11289920815357093109778),(331,131954348662896),(338,837769598330101906),(339,1089971177462849682),(340,1089973376486105234),(366,69520023853914703256576147),(384,2028399433919380983149711151349784),(385,614054529363309102598229131288),(386,2434136759790973803798492227059736),(403,9150449853405433594033),(405,1116998273120706712),(410,7505387856700126030729720984199195),(417,1080970024246444111),(428,133605428519114),(437,1414163272303001629),(440,2515266397298923014271456770277404),(464,1135040710250332316),(478,1468216364308684806),(479,827042477460491789297842208840),(483,126457260597382),(498,11677712430),(502,1292566082363932698),(504,6775141880085588885621298107613254),(508,128657491853515),(509,119860459298954),(510,128656552321162),(515,1414199006430904349),(523,139102986576077),(524,1139544862251368620),(526,995408229403074696),(528,614087779841461943726708359262),(536,1094501167986704578),(537,9298212923639857995875),(539,1139544862251368625),(541,8892357580805304238225),(544,8523422699331180396738),(551,1522279351851835410),(559,1094498968963268755),(560,1089990970819895442),(567,1666466566462398514),(581,1597590),(591,995407130629849244),(597,8670960626972128403595),(602,1089956881932107809),(608,9335079442422892609690),(610,139103993290957),(618,57491443542417847953778846112267059206),(630,194620672491619),(631,869295344135143577),(632,194621209395299),(633,133604085973038),(634,16242229475),(635,16242262243),(646,1026935624744222865),(666,911232676960712175905661231149),(667,891425031574052344718489354278),(668,136905372786872),(670,136904701305001),(675,1117024664621465800),(676,1117024664621465768),(677,1080992019110232232),(678,74962293209714411527602344),(687,70730573005027165586423976),(698,277331515939561726010775109666),(699,2515288693821595256373964144181282),(700,13429788193594314162220),(702,4722848418613416312911),(706,1080994218401956012),(707,1135037413930541228),(708,5111761502371808746430327438917771),(719,7505115550093248009750285254524978),(725,139104932995265),(726,16174686368),(727,1121530463809020113),(728,130307833077937),(731,63145348290971402350547985950191345693),(735,1878064824006098994),(744,5030636817228663937641171072843870),(751,114852565094406981922807837),(754,13724918087124272185396),(755,7627107077052457967525339045756980),(756,13724936103172250435636),(764,1139547061408850093),(765,1117027414004105366),(766,1135041812513849524),(767,1135043461982617780),(774,9298276039463033086162),(781,136904768422005),(784,623996742166783319305625198748),(791,1139547610761887957),(797,28992077918),(804,14351864145614343323654),(805,309521584070648513798452412464),(806,14499438098204019736582),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,309519165923712737481087778833),(814,3514655),(815,3547451),(816,21270183513565901537836806884918157372),(818,9150454355355390812312),(819,14499591230488700059682),(822,3449113),(824,3547421),(825,3383583),(829,11585037213481465954351),(830,4722789871266356789270),(831,623997044361407791257462661287),(832,14794739135668052885538),(833,3187043),(834,3187015),(835,10884029392041627942946),(836,139104933011640),(837,11031603344631304355874),(840,3219763),(844,3481903),(845,3547439),(847,2271877479334687806636249575604240),(848,11326751249810657181730),(849,1094503914618151085),(851,282270278373146871828672757766),(852,3383607),(853,163354646046384696539016463816118745096239),(854,3121473),(856,10588949044705714552854),(857,3547447),(858,9298276032309361516649),(859,3732416491815269635043421132816416),(860,3416379),(862,4612231017210527318076),(863,8117409651884519751819),(864,3350845),(865,80273610948675),(867,1139547611030405333),(871,3547457),(872,14647165200672710262850),(873,2028448957264014187361744988487686),(874,3318091),(875,14942313105852063088706),(876,1035908187906162790),(877,15052993570294320398402),(878,1089951383434608754),(881,1080944184179867760),(882,10551960978765352484889),(883,1035949424625909954),(884,3514703),(887,13356005721448725102666),(888,828762948696940713),(891,3514715),(893,702641815480746012),(894,1058466323049701515),(895,1116972981198831736),(898,3383655),(900,3449191),(901,31133455732197912253612054),(906,1053922586415644778),(909,3383659),(910,3416427),(911,32342381650910975959195695),(912,12359881541468409315402),(916,15705358563),(918,13651153631026661179442),(920,2434178864865468816020628893401122),(921,32342381650910976496230442),(923,3121523),(924,599232499111769452597506089134),(925,3449203),(930,1859759),(932,316949224343254284145827381304),(933,136355885244595),(935,11806479192865622130736),(936,32342160285471893740584982),(938,38690238422652149052440636),(939,3039519),(943,4722789856972772868128),(944,3383667),(945,990912328639324365),(946,28186771550),(947,28455207006),(948,28723642462),(949,1094477526137757862),(953,663585),(954,139104597401773),(971,684627416971264024),(989,136905574195409),(1006,76473745596115677668245698),(1007,783706608773414958),(1009,819735405792378934),(1011,837749804301860922),(1013,864771402066083904),(1016,12953321521),(1017,136905573933257),(1019,80273610948686),(1021,981864992377716826),(1023,64080595611984007657504902),(1025,11585118278274758623261),(1027,837771247530205330),(1031,1000289707586632952700958244898),(1033,7627097171416228316220263823319101),(1035,1135006073687965820),(1036,111611974123661),(1037,37783211921949165929889821),(1038,5132066196407472442720089462472873),(1043,123616834470152191827386402),(1045,104575551798932480008347677),(1046,108864671637642),(1049,2150183023526277184971203076702218),(1050,136904768495785),(1154,16309248198),(1155,1080969473349263407),(1156,196819561537603),(1158,309521584107542002496432750657),(1160,2629919),(1161,1445707159580131350),(1162,4612109392529710120989),(1163,1288079525166710806),(1164,56523849684386590042579026),(1165,3449209),(1166,13872496542763753201752),(1167,1035947773545725979),(1168,27717009502),(1171,3481959),(1172,38689869460746878073749542),(1174,4464634545523806421080),(1175,100615380738099),(1176,38690090848697360352673840),(1177,3547423),(1178,11142297321521979711530),(1179,11806425149669892284448),(1180,4722789852024635015190),(1181,8855139778499468304443),(1182,6490910862178492698276088439570464),(1183,139104060121269),(1184,100617260548135),(1185,13288808583),(1186,8965991420966902775942),(1187,11437526296992653131814),(1188,1026919683100868776),(1190,13577348635934796931113),(1191,14027399318),(1192,126457864577158),(1193,837771247731761298),(1194,139104596893867),(1195,316932297315501120110570242074),(1196,995401079087382592),(1197,7121285473553404272764),(1198,102816753819802),(1199,3481935),(1200,1085473625350676640),(1201,16174882976),(1202,3383643),(1203,2580767),(1204,3121499),(1205,76171477310752275358351477),(1206,13208413748962376736809),(1207,1139536064882999490),(1208,2072805),(1209,1396217599444312102),(1210,14765744323),(1211,777500098112323837167787278395),(1212,1292563883072208918),(1213,16980418780),(1214,106114617548960),(1215,9335151504965135564994),(1216,3416445),(1218,14315123807345938333762),(1219,102816283844747),(1220,14698070163),(1221,824241204979908742),(1222,132504104665263),(1223,1139547611231699122),(1224,3416411),(1225,136352327803005),(1226,1139547611097219256),(1227,139104933011688),(1228,136352327802993),(1229,132504104575136),(1230,1135039057694302232),(1231,11677720622),(1232,1134992872366907451),(1233,8486340029205837258813),(1234,8929061886975671803965),(1235,136902151168160),(1236,9298212941231439749181),(1237,13208413754460270542886),(1238,16643981407),(1239,116560246309013),(1240,16309330130),(1241,14295441555),(1242,1035930179346415643),(1244,16711983288),(1245,3481969),(1246,1135039063399211180),(1247,94905289007684416478355482),(1248,1116994424628682904),(1249,96718788228417968880746513),(1250,1400682712608161842),(1251,37783211921949166198521888),(1252,8486484158686758821927),(1253,11843386224801097678908),(1254,1400683263504826418),(1255,1666447868389384242),(1256,2028404384168011861222355525255174),(1257,3416435),(1258,9150639008432972570679),(1259,828762947891413043),(1260,1116998270905163831),(1261,9150639005139001606187),(1262,2150183021712667094620374800023562),(1263,11437445227251558113302),(1264,13208332681418425950255),(1265,864759853166862395),(1266,3121467),(1267,11585073225236054728730),(1268,16980344949),(1269,3481963),(1270,133050571571247),(1271,7627097211311223121392341482930224),(1273,16980344941),(1274,38689574254271261716135983),(1275,1099011912761753775),(1276,14698438810),(1277,1134973634403524686),(1278,1080959577744744497),(1279,1080943079768596527),(1280,14020088508102268911676),(1281,1026919682631098536),(1282,12885680192),(1283,133605361270938),(1284,7711302034893602275376),(1285,1026942225773822146),(1286,1049459123660800155),(1287,129207314825421),(1288,7084252354570109820987),(1289,11208409223),(1290,14094131347),(1291,1026941675548270742),(1292,100615380688935),(1293,1026942225236975816),(1294,9298280542513307353300),(1295,8634112159971199967296),(1296,1020137852615619341748288585776),(1297,16711614569),(1298,7084382990303103352984),(1299,9187577558973267345608),(1300,136901547139241),(1301,1914089222441615402),(1302,1035929630799093894),(1303,69519986937908557633470598),(1304,8486326530506415587462),(1305,8855306449626147848336),(1306,15200693639618629337136),(1308,9150454355355659141272),(1309,1085492868750647490),(1310,1135044011537268948),(1311,69955552220664109067963232467118645286),(1312,1094477526070509718),(1313,1679520),(1314,1094477526070542490),(1315,136905573867689),(1316,16309248150),(1317,133605831188693),(1318,1094498968963555482),(1319,16980541659),(1320,16712106153),(1321,100067236249654),(1322,120410617782426),(1323,1094498968359362743),(1324,2842911),(1325,16980345037),(1326,4612231017210527285304),(1327,4722789871818260496410),(1328,4612109392530448449568),(1329,8634067138824709439682),(1330,11806479192865420607517),(1331,96718788228419618752167965),(1332,16107872413),(1333,8486331036855023550617),(1334,792320315233275876320261414937),(1335,13577524284566937600048),(1336,12765628834750780792861),(1337,134702725243050),(1338,10551960980964577091606),(1339,85772108693537),(1340,900821639964467334),(1341,111225898316026438285271081),(1342,1099011914909311159),(1343,133604756594739),(1344,6604614492306805293111),(1345,12765822490634336559130),(1346,576512431497625622),(1347,1396217599444312114),(1348,8966176068551893532811),(1349,1035925232752582790),(1350,27918336094),(1351,25569525854),(1352,4722929496601989464156),(1353,4722888963654916227154),(1354,38689094629935189986861085),(1355,1802321),(1356,13959897233),(1357,126457931694274),(1358,133605831123122),(1359,130306826453197),(1360,4722789854223926706202),(1361,4722789853673566847002),(1362,15975443353523779272733),(1363,963152109616575732607795412998),(1364,38690238400127003955519517),(1365,1720455),(1366,4722789854223926640666),(1367,4612194984015461744688),(1368,12953395353),(1369,1139547611231748280),(1370,1040432681274515591),(1371,1950088878576943126),(1372,109413756493959),(1373,136904768413865),(1374,4612194984016132948048),(1375,15906603213),(1376,1941709),(1377,1067478470241091778),(1378,623996742240588306150480822446),(1379,8486331036855090659496),(1380,1228883),(1381,8412701700842472407194),(1382,136905573802167),(1384,13490110599),(1386,13208413754460270772294),(1387,13208891140419489685574),(1388,869295345343209638),(1389,4722789856972772933664),(1390,136904768659667),(1391,1121502422369616022),(1392,1139547611231781084),(1393,12802616916633994494044),(1395,1139547611030438069),(1396,14020628948305098539068),(1397,133603213631642),(1398,102816619479187),(1399,13288783955),(1400,1558296054712582203),(1401,896342341883292443312474710090),(1402,9298276039463033012434),(1403,7302553858654636807934968194465862),(1404,38689574254288856049901597),(1405,136902151168176),(1406,8929061901822569136274),(1407,1135044011537105001),(1408,1679563),(1409,16711614581),(1410,139104597450925),(1411,23287824478),(1412,2454431560583041301546289728946210),(1413,1053937981860438171),(1414,123617277192009961460531234),(1415,1035943925054292115),(1416,4969712802281476021418593589100570),(1417,16308953235),(1418,4237577169922119083631047376055497164277121058),(1419,1121529914053157077),(1420,12765709907790410670109),(1421,132505916383377),(1422,13758603409),(1423,75262421235841874316984368),(1424,4464535439940503601184),(1425,102816082509963),(1426,4929066279031579845472555744329754),(1427,12953452601),(1428,9039481125595769438268),(1429,15503646855),(1430,1116992773347090489),(1431,136905574113490),(1432,9298280542513307353309),(1433,13355924648406880313355),(1434,10589007594799740944416),(1435,139102986608851),(1436,1135044011537342665),(1437,680113918785617946),(1438,76473708765688922161709228),(1439,8965991420965225054342),(1440,581655),(1441,1666466560019808338),(1442,837755298705260571),(1443,1058448728716075162),(1444,1035948325114282178),(1445,132505245647042),(1447,1139547610829095133),(1448,114857139918467956908458041),(1449,38689094508320406116761629),(1451,139104932528309),(1452,96723253146666074250674205),(1453,4612109392530448465962),(1454,316946806048744554688024018976),(1455,136904768495799),(1456,1558314196654506013),(1457,12549775387),(1458,247605539200129040543652315146),(1459,66498742309027761852973196),(1460,307042983687456028022492430370),(1461,113652604392412726822567977),(1462,114852565094406983399596124),(1463,680007),(1464,133055538430150),(1465,15200914324243821821984),(1466,139104530219221),(1467,13289054361),(1468,1139544311555596466),(1469,7158165463545855164550),(1470,106114617417873),(1471,1085473625417711761),(1472,1228871),(1473,1630361895557636173),(1474,297137347494716228791800496162),(1476,1094495119531548811),(1477,1058466873409495179),(1478,7822248250200070234248),(1479,136904768495769),(1480,8412670172896100368519),(1481,1396214294534086678),(1482,111612980838539),(1483,102816082534539),(1484,129205166907531),(1485,15200693613226860347424),(1486,96718677800186443045756969),(1487,96718788498638895130804256),(1489,873792346357121158),(1490,13577366650333038239821),(1491,8154384218563153469494),(1492,11806479192865622065184),(1493,133055538405577),(1494,8560329705973257543854),(1495,133056410894537),(1496,1139547610493149365),(1497,139103993299117),(1498,139104932823221),(1499,1089973926376145066),(1500,1950089428668301334),(1501,1090000867967975594),(1502,1135044011537080521),(1503,623997044361407791260415721672),(1504,114852675792881974466011165),(1505,2535600816102142132265419658395682),(1506,12214255663),(1507,15089733922307694616582),(1508,11806479223652350337056),(1509,114859759342597481028821024),(1510,117269494144196338226946082),(1511,14942272563556993163270),(1512,1026942224498704541),(1513,1026935077673123997),(1514,122105197422654854925770786),(1515,100065222451254),(1516,819754099772031030),(1517,12214992950),(1518,282280555164973319511150526504),(1519,106114214731921),(1520,100617260753031),(1521,106114483224721),(1522,133603213394067),(1523,139102986313901),(1524,601707171482019217629267410998),(1525,1121529913046163637),(1526,100059182391313),(1527,12550750355),(1528,869296444452053046),(1529,3164365417335584352923594642546714),(1530,139102919499930),(1531,1103514961828012178),(1532,873796744135131270),(1533,8966135548799832473746),(1534,96218677297201),(1535,133605831172274),(1536,133605831172277),(1537,3367548648892260790728930442054176270729756678),(1538,8966135553747634798738),(1539,70730278001252019729547402),(1540,1040432681274695830),(1541,96718788228419618215272465),(1542,8523422699330777702594),(1543,599232499111764944048062873734),(1544,15369437304),(1545,4722789847626051567654),(1546,11437499272096421175334),(1547,29922832695026112912244742),(1548,132504104665261),(1549,15638012054),(1550,1067464173972308107),(1551,136902688047254),(1552,139102986543277),(1554,13651113095330943262770),(1555,9335174031210079281335),(1556,1139547611231772898),(1557,131951059927119),(1558,16107307120),(1559,102264245706810),(1560,12483428410),(1561,131951059927087),(1562,9664315439),(1563,1179695),(1564,9187577560622870315190),(1565,1425454),(1567,120410282213530),(1568,129207314784410),(1569,134156727894235),(1570,1425487),(1571,1925199),(1572,102265051004955),(1573,1080966175620202523),(1574,864753256096997423),(1575,1135039056150757441),(1576,13577366650333306880080),(1577,9298140914430573641883),(1578,1425552),(1579,1080994218401956011),(1580,12885426223),(1581,8929021365024385925136),(1582,1089970077414260850),(1583,8412584591307564245127),(1584,564559297937638673671957897362),(1585,837768498281513018),(1586,133055739748507),(1587,1139547061408858292),(1588,864790096045736000),(1589,9298276039463032791218),(1590,120409812025491),(1591,134156727574675),(1592,1139544861848199306),(1593,102816753819818),(1594,1053962723422060682),(1595,616567590367932117104318840988),(1596,102264245534767),(1597,12322906976431257542726),(1598,112710680551572),(1599,111225640025577860217970735),(1600,9187505475537685807239),(1601,8929066406522781909138),(1602,119856431841327),(1603,1135040155125456974),(1605,1974499),(1606,1135026967093182620),(1607,139104933011692),(1608,8486321992267675230262),(1609,1135028616763613340),(1611,1121502421899878560),(1612,1310813),(1613,115460935975058),(1614,1026937277300359313),(1615,13577348635934797389872),(1616,1053963273782313164),(1617,9187564045973885362352),(1618,1139540463399272642),(1619,601707171519056836361146785948),(1620,139104932954293),(1621,76473745654669621260427458),(1622,136902151110825),(1623,1085492869287542978),(1624,15385066493217537122333),(1625,139104597450987),(1626,12765628834750780792858),(1627,990912328639144093),(1628,8929260079450714431688),(1629,13355929156955920621615),(1630,76171477315281164491440278),(1631,75264229494205887253414082),(1632,1121502422369714342),(1633,869295344739156113),(1634,869295345141883040),(1635,344406966300771692256304447720483695460502),(1636,134704335896755),(1637,131955691233424),(1638,9298212923638247186507),(1639,1103483076057931942),(1640,5111627768877078370796643796910109),(1641,316950433269082905973854011442),(1642,128108541395138),(1643,106115221545133),(1644,8929061902373466046630),(1645,96768768655403),(1646,941344690761965702),(1647,828755250907390087),(1648,16174948399),(1649,16711688345),(1650,136903292166328),(1651,7158178969947227742342),(1652,918845935957803149),(1653,14698152093),(1654,564564738694185799157019934888),(1655,8117553796213009563823),(1656,9298276039463032750258),(1657,73146875099735434166681735),(1658,102265051635847),(1659,8412706206090830020753),(1660,136902151151776),(1661,13208386729564038815782),(1662,106115154485424),(1663,4929100957977402469016370397888576),(1664,599232499111769452597506064552),(1665,126457260195974),(1666,1094498966211616915),(1667,131955691249808),(1668,14462490573459618586630),(1670,9150675058121249792105),(1671,9150639029324163661929),(1673,1116991675178483832),(1675,104576031423285595711594522),(1676,13355924648408021327914),(1677,626471110977417097231623184558),(1678,4612208486017445404701),(1679,133606300934298),(1680,1121528811319910573),(1681,12550594707),(1682,1053945129088696492),(1683,1053945129424298158),(1684,16980476123),(1685,139104396075227),(1686,139104396075228),(1687,132504104657065),(1688,101167352135833),(1689,76171477315281164759933111),(1690,1139547061408899245),(1692,6899915550115562381482),(1695,124806650757288),(1696,8412557571359201657000),(1697,8412526040113757872262),(1698,1135041812513841332),(1699,9298249016208954138736),(1701,7121285486199667286183),(1702,247606446115881703097323814922),(1703,136902151102633),(1704,136903225057464),(1705,5111783788315420822729689170419912),(1706,9039999070894703181970),(1707,1121499123901964458),(1708,113643749955257346237980728),(1709,6715403041492127555638),(1710,16309248135),(1711,990912328102273181),(1713,37783101309053563100954672),(1714,68915893003520062491336849),(1715,133603213631658),(1716,1094477526137757831),(1717,68915671629080378624761991),(1718,9335169527059689398427),(1719,626472622319213125292392915116),(1720,9298262511619103187123),(1721,76473708765688922161709233),(1722,2028374673607142817089751238328326),(1723,120410617364555),(1724,101167352135827),(1725,1121528811319910569),(1726,106115221553305),(1727,106114684625049),(1728,11437499272096421175318),(1729,1121521114201645228),(1730,1135041812513587335),(1731,10201325592),(1732,810742502202212376),(1733,1053941280395296874),(1734,102816082665619),(1735,16980541669),(1736,98967590600782),(1737,1035927975088218151),(1738,119857236893723),(1739,11678122078),(1740,16174415966),(1741,8486484121854260568154),(1742,837748700830187567),(1743,810742502202146832),(1744,1035926881885814886),(1746,9150620988537844391975),(1747,136349106503727),(1748,133606300934345),(1749,133605361328329),(1750,13577312602188029632529),(1751,233104854622302),(1752,10551960980966120595481),(1753,1139544311555645621),(1754,96718788444595699669393440),(1755,11806492703664571342873),(1756,873792346222944394),(1757,1121498024188764299),(1758,1292601818639646749),(1759,2040037),(1760,792357796324009019919118565424),(1761,136355549028417),(1763,106114617442449),(1764,12953444497),(1765,138555110088899),(1767,1121498023584800846),(1768,1099011913835569335),(1769,14094327955),(1770,37783101309054662545375249),(1771,5903665253400680947805),(1772,19940793260981850140194676532354359330),(1773,37783396502000237560561704),(1774,62481180045575623294736281731837919280),(1775,411078048925814595148352666896638757109794),(1776,13208337187768711438383),(1777,1914089222441812010),(1778,14351864159359312551942),(1779,8412656656597042569361),(1780,1026927378407071889),(1781,1139543762806513837),(1782,517286689427102108695301729244003095109658),(1784,12953518237),(1786,139104932602037),(1787,136905506693301),(1788,14351864157160289263626),(1789,921139219441970303187357696050),(1790,139104933011676),(1791,38689869402176441069002778),(1792,12953493657),(1793,13872496542763753201720),(1794,37783101250491923128770592),(1796,4125806661722910743014263376384913609589063714),(1797,549957784193497929607120731413282958934050),(1798,1823994136123162642),(1799,950361788171845811),(1800,16980336800),(1801,1139536063473664160),(1802,136905573802137),(1803,1139544311555612853),(1804,13429788193594314154028),(1805,4169387534761486311456),(1806,33067857343278268256500813882572209388418291269666),(1807,1010267275345448851108805279782),(1808,487304290122605574901487157182466651111458),(1809,247607957531410640065261748242),(1811,101167352037399),(1812,9335079443522135802001),(1813,16979828853),(1814,14765203601),(1815,1085492868750524576),(1816,8892357585752099651741),(1818,9150404801458388541468),(1819,12886081600),(1820,16912449583),(1821,16643981359),(1822,10469367836),(1823,4722929484506220609565),(1824,96718788228417418722279441),(1825,702630266581557309),(1826,15704342575),(1827,11677712463),(1828,960671696029278924051612762146),(1829,9187573052623585460403),(1830,116011027546259),(1831,138548129792047),(1832,10470162460),(1833,133050571571279),(1834,16241524850),(1835,14942272563557865635867),(1836,16241279023),(1837,9298262516566905512115),(1838,38689094508318756245340177),(1839,16107044911),(1840,68916815309192502525001883),(1841,98967590600751),(1842,8412544060560386654376),(1843,80273610948655),(1844,105560699969583),(1845,74053495659447466765525128),(1846,9298239962829606625341),(1847,1080983767806246939),(1848,13466420430076284846086),(1849,1035943376439132294),(1850,68916815340722098231640220),(1851,8634058081589755764803),(1852,12482723887),(1853,56220806572743686508249110),(1854,102266259095610),(1855,6604510890821396422682),(1856,981870485908709403),(1857,37782400260706323283697696),(1858,111225787635561995961163824),(1860,119857237680263),(1861,6490995067489639504846907622416416),(1862,8412557571358731862170),(1863,9298275991627162460221),(1864,837769592356388891),(1865,139104932765880),(1866,986374640459890766),(1867,36574175430877293685628960),(1869,76171514069136283052466355),(1870,8154420235271450837128),(1871,133603213615258),(1872,14942159960921925107718),(1873,1080992561818869838),(1874,1116992768381034553),(1875,74960116241692341310070841),(1876,810742502202245148),(1877,139104060399773),(1878,1080962878159519856),(1879,539769061058762446553242501160),(1880,594245071879327059109264850984),(1881,1026919682966642856),(1882,106114751733807),(1883,108203104088588605979025455),(1884,16980336848),(1885,132504104607791),(1886,15435874351),(1887,11437814554856864014358),(1889,14630469679),(1890,7626800101776549144912080545464376),(1891,1139544862251368629),(1892,1103515514603880598),(1893,1080963428250927248),(1894,138548129792079),(1895,16912613500),(1896,837755302261776400),(1897,4746470123236986340494427420065820),(1899,981883686357368922),(1900,139104932520117),(1901,1026923531458674856),(1902,9334894775044746346664),(1903,1876015),(1904,1121502422369706153),(1905,85768014512155),(1906,1135039063197065294),(1907,940910601039015798629649203260),(1908,6789212565475876470904),(1909,626472924476817994559859818664),(1911,10552519497138366054422),(1912,71032730740514020681687179),(1913,8117346601489736564875),(1914,106114483200145),(1915,124806851911818),(1916,41875712504042078660114793304267882552),(1917,9298212957725321977899),(1918,569521333595312034896233693334),(1919,8855504605810728960144),(1920,38690090848697360352739384),(1921,8486371569801828384942),(1922,626472622208496621056993689773),(1923,41377130281440345853462480665695289490),(1924,1414180314800414770),(1926,1035937327380496551),(1929,1067478468093370536),(1930,136349106503759),(1931,16644178040),(1932,86446239585475346231984150),(1933,38690238436166247341867100),(1934,940906973449409311594649436220),(1935,102816619602074),(1936,106115154485408),(1937,12953329711),(1939,134156727894211),(1940,73148720008353628869181578),(1941,9297861642867312123931),(1943,873801143456866438),(1944,16174006318),(1947,1080949682677350433),(1948,10551960980964375732246),(1949,1026937276293447825),(1950,8412701692593316241553),(1951,131957100691503),(1952,15502917678),(1953,7158178974346951868550),(1954,15436218470),(1956,15771353134),(1957,55616786528941771397922950),(1958,1010196855453372303454191026242),(1961,12953518127),(1963,106115154427998),(1964,128652524994639),(1965,2596457950851484440261049218203698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575758,get4 s2575758 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575758 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f40fc8ad91db9 0xa7c6b3872916f2 0x10842c785d10b26 0x5bc0c144218102) (w 0x59c73d41838702 0x60c67e8cc7017a 0xf942cb85f90292 0x27ba0c1c0810842)) (q (w 0x2484293872b0e8e 0xc347568da11a26 0x3c841c3824105ce 0x165c2fc81830712) (w 0x12f465341838102 0x17e63788ac68ba3 0x1742335c27b0cf5 0x25242e645d188b2))) (q (q (w 0x1dd43188d3f0a0e 0x1a3e06f83868cf7 0x3aa477e80f71675 0xf9461b826718c6) (w 0x3bfc0ca8c9c8de3 0x134431a84e31766 0x36240a58ea88e7b 0x1cf43788a7704ce)) (q (w 0xe2433d85090be2 0xc3418785971e42 0x10840c180df0d1e 0x1c43b641838102) (w 0x19ee12f838a861f 0xedc2e08a190a29 0x1a3e2428489088e 0xf6463081e11291)))) (q (q (q (w 0xf1c1cb8cd71b52 0x26c424282d705b6 0x11645ff8d5d120a 0x30c2378cb131c2e) (w 0x250239ec42102de 0xedc23089ab015a 0x2f424284891a0e 0x27cc2d0480b9e32)) (q (w 0x202c25e84dd0852 0x1d9c32e87091376 0x149c39e87690eca 0x2040b781670292) (w 0x1c2405e868e8e7b 0x2a343b28a8513a6 0x21a43ec84eb01ee 0x3d1439e88ff11ea))) (q (q (w 0x5240c185930842 0x1062347c16f02ce 0xe043a5823f12aa 0x26ac0cb82e305ca) (w 0x2f42428489076e 0x1d9432e87091e32 0x164c0a48c310ed2 0x17447a28f170102)) (q (w 0x10840b3816f0d1e 0x2040c185930e52 0x12f426484608d1f 0x122424084e101aa) (w 0x31742758ad5076e 0x1cf63b287091b16 0x3b5c75480ff1969 0x138437884af09a2))))) (q (q (q (q (w 0x1da437b873d1b22 0x36846c58c631a26 0x1a3c790897d198a 0x60c2c987290842) (w 0x25f4756468f8102 0x6ce0d982971e42 0xd0c4be8cc51d59 0x1a3c0d98e17116e)) (q (w 0x2040c185930e52 0x266c73140818842 0xf9406f89611e42 0x206040858f0102) (w 0x18d20c1c4bd0945 0x134427183890b62 0x2042ca8f568367 0x108614e8d788103))) (q (q (w 0x2622347c1f91405 0x39a411a46f181aa 0x1dac11e8a728e7b 0x1d144fb8d3319e2) (w 0x33c23a5cdcb053e 0xa7c54487291e3e 0xa7c5178a409017 0x46c10383489217)) (q (w 0xa7406a8a30921f 0x6046998b7a9247 0x2b457e49259b96 0x7f4746492b85ca) (w 0xa740be49418692 0x22b24a5c349068e 0x24da4aac8590cfa 0x131c25349838d9e)))) (q (q (q (w 0x26de4a783c69313 0x21ec4398d1710e1 0x61400e8ea093df 0x286626387d893e3) (w 0x340a22fc2a108bd 0x2a12517c4610756 0x21ea518c07d1dc6 0x28de43c887f1252)) (q (w 0x1212544c67d10a5 0x2c3c2e94a2f945e 0x2c8c4a54acf8542 0x2b4e5878c0e9297) (w 0x3aa56cc2bd0c65 0x202c4924ae587b2 0x24962c78c0e9017 0x346257ec0a91a09))) (q (q (w 0x2cee4388b0f89d6 0xcea5a6c0d51491 0x1b3435d837b125e 0x2efc5608ca48d9b) (w 0x36fc497ccaf076a 0x122424e84510786 0x3406b84851aba 0x1eec5134b559656)) (q (w 0x319423084dd08ea 0xc41e181251482 0x35c24284891b7e 0x1eee0048b2b16aa) (w 0xf0c1da8b01187d 0x12142448dbf08a2 0x1eee3dd800d01ae 0x135e26b84d91159)))))) (q (q (q (q (q (w 0x59c0d947bb8f76 0x2c066998d688367 0x22c25aacc37133d 0x11445c84b7989b2) (w 0x2dee0068aab0912 0x30da5c3c4d91165 0x2e8626e8b91993a 0x267c1d78b79001a)) (q (w 0x30f60a987a49847 0x2dec25d8cf31845 0x357406b800916f2 0x30fe26c88b69847) (w 0x45c53b89af01cd 0x137c2068c9d1596 0x12ec1d783a90292 0xe045ae8a0489bf))) (q (q (w 0x10a41a0823f0482 0x290c50b84dd0952 0x30fc29384df0b2e 0xac17282e305ce) (w 0xebc25d84890062 0x26b45bc8b8716f6 0x1eec00686391846 0x59461b44df81ae)) (q (w 0x3425d8cae8f77 0x2de406b8b7b075e 0x2dea26fcb2b09be 0x2b2e22c8a0f1362) (w 0x310467a8b1d16a9 0x35c26f8b7916f6 0x2cae5bc8b7a963b 0xb941a08ac11775)))) (q (q (q (w 0x2cac62083f31426 0x35c26f8acb163a 0xfce26b84df0b26 0xd3226fccd10f81) (w 0x33941da434d8406 0x2c7626c87f69597 0x293425e861915e9 0x2cae22c8d1f094e)) (q (w 0x12ec25c8acb0c41 0x15c08a84a30ba2 0xb5c58e80131656 0x117c2e98a57090a) (w 0x117e22c89b107e6 0x271a2e8c4d91179 0x52426fc4df1342 0x2d7c1d082e7140a))) (q (q (w 0x164c562462199ca 0x1bf42e785d50c42 0x36a42578a07022a 0x12f425c83b50ba2) (w 0x2c4c0c083f70946 0xe743948a0f07e6 0x188622c89b108be 0x21c50289a10675)) (q (w 0x3c41d08c3702de 0x116425184bd140e 0x271e2c98c3a810f 0x2b54387865f010e) (w 0x171416b8617135a 0xedc274862104f6 0x36a450381150dfa 0x12e41da8c3f170e))))) (q (q (q (q (w 0x2c4c0c083f70946 0x283c242890507e6 0x26c422f839d0e52 0x324c0e9408788b2) (w 0x17160b38b5f1982 0x289a30bcc851049 0x2e409f46218bda 0xa8422e85d29597)) (q (w 0x21e04384d68543 0x135c37883f31639 0x2b545b781a29657 0x13ac3a987050ec2) (w 0x16140c78f0496df 0x137420b84bd0c6a 0x3bca5bdc4bd082f 0x5c405c8011022a))) (q (q (w 0x3c5af8bb11576 0xaa466081709847 0x17dc254811b022a 0x1f7451381d307ea) (w 0x138464e8c2307b6 0x34c5bd86c709ba 0x12f44bd800f0026 0x12220e9c0871656)) (q (w 0x12f40e984dd136e 0xf41f041d387e6 0x1ce41c2403d8a92 0x15265b78b6c87c3) (w 0x22e21fac3f50945 0x1bbc275873989b2 0x159c2d0872b0e36 0x136445a49b78c72)))) (q (q (q (w 0x1d8422381a296df 0x16841f1872b0946 0x18e429385d7136e 0x26de39c8b6f0ace) (w 0x26b45de8b49177d 0x2de426e8429136e 0x26de2e88c3f170e 0x21c0e98b2b0026)) (q (w 0x15262eb854896f7 0x18e431287370345 0x17c0fd805a8e6f 0x18540b88dbb0022) (w 0x165c39b85d5159a 0x111c632849b01a6 0x335460d854509ca 0x12fc2b38b31177a))) (q (q (w 0x2cac00984bb076a 0x15244d68b790972 0x21c39c8b7b095e 0x30fc0e985d116de) (w 0x2e844cf405b970e 0x12f425184510b26 0x16c5bc83f70026 0x175c3a4405f9656)) (q (w 0x3bc44d682e70a4e 0x26f41da8171177a 0x13845608429193a 0x159456980d309ba) (w 0x45402a8bbb0b26 0x2e2c25184a908a2 0x4c27a83f30c72 0x30fc5c38b7907ee))))))) (q (q (q (q (q (q (w 0x17c2e880870e72 0x6aa0e9cb2b00b6 0x182450282e702de 0x1d644dd891b18fe) (w 0x21c31c86250eb6 0xc341f041ab8a4e 0xf601e81710316 0xf20fdc2ff09bd)) (q (w 0x2814256816f08fe 0x15945dd81fb00aa 0x2e1c27281490356 0xed425f84af187e) (w 0x2de425c80130976 0x303c0698d87133e 0x74c2c9800f121e 0x26b42eb83f307ee))) (q (q (w 0x17c2e880870e72 0x4c5c88b2b00b6 0x164c4cf84b916f2 0xf602d8b2b03a6) (w 0x2220d5c3111e0d 0x146028820104ee 0x340439a82e71305 0x16242b2818f0b46)) (q (w 0x5c412580511776 0x13940a481ab140a 0x14942a283df141a 0x34c01e8b31177a) (w 0x164c4cf890f181e 0x12ec25c84bf076a 0x2de461f805f03a6 0xfcc31c805b07ee)))) (q (q (q (w 0x3c009808709ea 0x120201ec4d71656 0x1112028c39b072e 0x3c8c502405b977a) (w 0x34c6c381fb00bf 0x267c1f986f1124a 0x17442eb81490b1e 0xf4645845f0e72)) (q (w 0x29ac0b8408789ae 0x34bc2d9827104ea 0xd1c14989490a86 0x46c1a481fd0b0e) (w 0x139459c89ad010e 0x12ec25c84bf076a 0x117c26e84af097a 0xf42c5858f1916))) (q (q (w 0x1bc458e801316f2 0x2f02043c3f309ae 0x22b43e488590966 0x4c5a48a3a8357) (w 0x2de426b86f1163a 0xf4043843d07e6 0x281417f8936807b 0x2db43ae86cf1e46)) (q (w 0x241406987391b0e 0x1441da83c10912 0x30fc5bc803d0292 0x12e425d84af16de) (w 0x2c72043c4bd0ba2 0x21620e9c013002e 0xfd465041fb89b2 0x1394043899e8403))))) (q (q (q (q (w 0x137401e85950b22 0x24145984087935a 0x12e41da83c10a76 0x137402884bd0976) (w 0x21e01e80871b7e 0x135a0d5cea30355 0x101c42c4087810e 0x163401e42758f92)) (q (w 0x1dfa043c08704ef 0xfdc251439789b2 0x11445c843e19942 0x2c742c8899f0402) (w 0x21c01e86f10b2a 0xfcc0e984d716f2 0x192c2c88b6e87eb 0x1ce44d6899f049a))) (q (q (w 0xe5c6d58bbd0b2a 0x12e42e88c9d076a 0xfd425784bd0976 0x2de426b81d3187e) (w 0x21c214803d07e6 0x136441f403d84ee 0x28c6034087807a 0x340e94277801e)) (q (w 0x9dc20684a483a7 0xf42428c9b0146 0x197c26c827484ef 0x9dc22385c10e7e) (w 0x21c143816702da 0x9d65b784eb03f6 0x26b42ea843f144d 0x196c7ad8cd3072e)))) (q (q (q (w 0x52413a8a0506aa 0x21c1438b790c72 0x30fc2b3842903f6 0x9d65b78b8709d6) (w 0x9de29281970a45 0x30ea1f9c76314c5 0x9d461b83f58b2a 0xfcc2288c9d1476)) (q (w 0x9d619681d316f2 0x3afa22fc3a9125d 0xed44a78d51017a 0x170439f86b308be) (w 0x30ec2ca8b8709d6 0x9d42e88417186e 0x21c39c828709c2 0x28ec64e844716de))) (q (q (w 0x13740e983f308a2 0x16545aa427596f2 0x26dc5bc81d3193a 0xfcc2288a3b0c3a) (w 0x11fe0e984dd16f2 0xf041ed8bad1aa1 0x2de42ca8a5b076a 0x74c22f44ad83a6)) (q (w 0x315c1a2445f96f2 0xa9c256845f0c6a 0x11fc2e88417176a 0x13dc01e827503f6) (w 0xfcc2288a3b08b6 0x9d60e984dd16f2 0x129c1f080a31639 0xf865558485141e)))))) (q (q (q (q (q (w 0xbc46c3816d1409 0xb3a1f9c08705ea 0x164c5aa4417817a 0x9d41f08451193a) (w 0x9d60e984dd16f2 0x129c24280a31935 0x9d426b43e1807a 0x12140668b1c84eb)) (q (w 0x128c02b8d5d07c2 0x135c13a8459094e 0x159c39b8b8684eb 0x30fc22385d50a76) (w 0x2ce467286150c32 0x12bc27283f3135a 0xb9c2e8873904ea 0xb4413b860887c3))) (q (q (w 0x1d743ac86b31236 0x30fc2448b6d017a 0x12bc31c858d0782 0x175c5b7808704ea) (w 0x6844cf42778ba2 0x2f41db870b0b1e 0x2e1c04384850902 0x267c1bf805e88bf)) (q (w 0x14942d9858f0482 0x159436787470c12 0x68c39b873f0ec2 0x152461f845f088e) (w 0x13940a484af0c72 0x9d425e85d10bae 0x9dc5b78b8709d6 0x2de425c83b5097a)))) (q (q (q (w 0x17e13a84bb03a6 0x7ec14389c51b01 0x1cdc2ea86151906 0x116c24e80bd09d6) (w 0x306c2b38b87088e 0x287461f853b19aa 0xf402f89ad1672 0x17440438739095e)) (q (w 0xed45b783e109ee 0x12ec0e98b790972 0xb4a02fc275097a 0x7ec0d08287139a) (w 0x2f42c98347133e 0x14ec60d82bd170e 0x111c24e85d50bfa 0x26b467286150c32))) (q (q (w 0x1ce425e84e507e6 0x12ec0e983b5010e 0x17c5bc82750972 0x2d044d541a385ce) (w 0x164c4cf81a105a2 0x1d343a386b30e0a 0x162c61f85270c12 0x21c31c8591170e)) (q (w 0x17442eb81a300be 0x7ee39c8275097a 0x21c0d08f230e79 0xe5c1268a2087c3) (w 0x28142b1816f0aca 0x1b141f0893703c6 0xb4435786a90d32 0x2f42c9899f0342))))) (q (q (q (q (w 0x306c5c384f50936 0x287461f853b19aa 0x5240fd89ad1672 0x174404384af09ca) (w 0x12ec0e983b5097a 0x17c5bc82750972 0x38c64d405f8346 0x2bd40528ce50347)) (q (w 0xe84242803d17fe 0x12e425d83b5097a 0x9d425f84591362 0x17c0e98c8b007b) (w 0xb3c53f860883f7 0x1c3c38286b30e8e 0x18e41f9852715aa 0x1d1461d4397810e))) (q (q (w 0xb9c38581a107c3 0x30fc1cb89ad19ca 0xe8401e84e903f6 0x21c24280bd097e) (w 0xf045c383b7097a 0x12ec0e983b5120a 0x11644d882750972 0xe1c502403d80be)) (q (w 0x17e26d82e705e2 0x164439c84f704ed 0x1acc4ef899e83f7 0x2dbc304874d0b26) (w 0x7ec5c385490a4e 0x2f44d685d700be 0x12bc31c894f177a 0x12f42e880870e72)))) (q (q (q (w 0x74c1da8a3b187e 0x2de413a84b90976 0x26c41da405f807a 0x17c22c8dab00a2) (w 0x9d425c84bb007a 0x17e6a98a26807b 0x58407186891925 0xf601e84d6810f)) (q (w 0x120a0e9c2571ac5 0xda450041fb8786 0x24140288c0c84eb 0x294451285cc84ef) (w 0x36b443243978c2a 0x21aa1f9c77910b2 0x218c432845f84ea 0x2c5c123447f8f82))) (q (q (w 0x126e1ea8480848f 0x74a206c40d07f9 0x227c1da41d386d2 0x5c5fd44ad91b2) (w 0x2e226bc39d0736 0x171c61c44d98142 0x3b415f80ba89bf 0x55c3e044f581ce)) (q (w 0xf449044f78f3a 0x15264ec88388a87 0x161e321863d11f9 0x23dc45e8cb51199) (w 0x174679588cc8b13 0x23121fcc40f07f1 0x162424a85fd9e3a 0x18e601e89811322)))))))) (q (q (q (q (q (q (q (w 0x192e31e863f11f5 0x1aa60aa814f0edd 0x2a3c0d5863f116d 0x1e020d5c03d0c96) (w 0xf433e86af80e2 0x211406187aa8e17 0xf438589548e1f 0xf408484948e17)) (q (w 0x1cde0b28ecc8e6b 0x1ce62728c9d1d99 0x59461747378e6e 0x1d26223857c8e7f) (w 0x1d3648b8a590e69 0x110c45880710f09 0xf43b447599476 0x2f456486388eb7))) (q (q (w 0x1d8601e8a608c73 0x1f2a3b1c03d160d 0x52c3cf490f829e 0x54c3c949258f86) (w 0x1f2c2b38aa8925f 0x255601e864b118e 0x155c65a83331401 0x24844f586f70ea6)) (q (w 0x159c31f8daf0ed2 0x17f24c1c3eb007a 0x2c624cfc87306aa 0x218c3e0847f12d2) (w 0x54c437496990d6 0x2a6c2238a94935b 0xf473f8b24936f 0x20ac2238b4a937b)))) (q (q (q (w 0x30ec4df86bb0dee 0x1f2474088b50b1e 0x1aee01e88bd115a 0x324c35d807d1e61) (w 0x311235dc03d095e 0x162c35d49bf8b1e 0x13943dd8c3a8d77 0x271626587590b1e)) (q (w 0xf46db80c31225 0x2736038877a9227 0x2a6a35dc9c50d75 0x276645e89c58e92) (w 0x9c6138826b1dad 0x277e00480a51ce5 0x2aea502cb070b11 0x277c4a94a0d8a82))) (q (q (w 0x11e42e78acd0c2a 0xd5443d495388e6 0x2a344c889bd196a 0x260c3e949df807a) (w 0x260c46a4a1d8faa 0x260e21f8c9d095a 0x1982510c9b10881 0x277c4f14661807a)) (q (w 0x277e2578109137a 0x267a4f1c6bb0c96 0x192c25789e3151e 0x12524f1c03d0d76) (w 0x180c49c84470662 0xf5455e80bd0902 0x59c2728429129e 0x6ac41f8bd11522))))) (q (q (q (q (w 0x22dc45a88bb1dce 0x20425788b11d46 0x192c54689811322 0x26f20d5c03d065a) (w 0x1cd2512c35f01fe 0x296e1ea8481088e 0x59c2728983088a 0x289450e84cb099e)) (q (w 0x12bc54689910356 0xf44f186bb0c96 0x376c1f386ee8357 0x2abc12a85271d5e) (w 0x10a43c0835d157a 0x13941e4843f0bfa 0x1c744c085e30bc2 0x2a3478d816717a2))) (q (q (w 0x230432584af12aa 0xf446288cb118e 0x1aec4f181ab115a 0x95608489bc8357) (w 0x12bc43e895586aa 0x1f0a4c1c6bb0c96 0x192c2578a2512aa 0x12bc12a49bd8d76)) (q (w 0x2bd41db8ad693c7 0x1cd443c84470902 0x132c4f183550b22 0x6ac2578983137a) (w 0x1d943848a8d1322 0x260e01e86bb0c96 0x22024dec43f09c9 0x192c257898312aa)))) (q (q (q (w 0x264439a49558d76 0x278e2238983951a 0x12bc64985911536 0xf40d586bb0c96) (w 0x64c2818cf0943b 0x29ae22e82a494c3 0x2f4454d819314c2 0x1644546899114b6)) (q (w 0x12bc50e816709ca 0x255404081ab065a 0x255601e86bb0c96 0xbce179819d05a1) (w 0x230c36a83b907e1 0x15cc2f18591030a 0x18ac314839f085a 0x26043748b9d162a))) (q (q (w 0x18ec54687690d9e 0x22fc444854f095e 0xf41aa88ad0ff2 0xe7e46588c70c96) (w 0x11cc3d3816d1919 0x324c3e58a9b1b62 0x9347a443f1807a 0x10fc21487810b4e)) (q (w 0xfc40b38bd109ca 0x149c46080811082 0x24cc46585911186 0x231c490872b0c76) (w 0xe7c439803d0d76 0x255435d864b0356 0x36fc65f86108357 0x277a126c4cb099e)))))) (q (q (q (q (q (w 0xd54574439f8b22 0x12bc64987c3144e 0x52427243f19b7e 0x2f41ea8a890dab) (w 0x1cd422384850902 0xfc45e8825506aa 0x26442578a251b7e 0xf41968a8d1302)) (q (w 0x9560d586bb073e 0xe7e45b8bf31169 0xfc630c85951759 0x288429d83c10b86) (w 0x2556267824d17a2 0x33942e980a5100d 0x2c445134807890a 0x12bc64981091536))) (q (q (w 0x32d24efc03d1b7e 0x34c250ec56715c6 0x36fc5134a5b862a 0x18fc320887c94ff) (w 0x95635d82551513 0xf046a885c31759 0x254c6464a958a76 0x1f41cf49539926)) (q (w 0x424257859507ca 0xe7e35d8591007a 0x9345108a9509c9 0x132c267816717a2) (w 0x9546df8595073e 0x145c2e5439f8356 0x19ac2e64a958c22 0x1c7c37c84e90cbe)))) (q (q (q (w 0x19ae08483eb196a 0x172c2e6831914d5 0x1f4a38fcacd0c2a 0xd7c3e487d5143a) (w 0x2876257810913be 0x494640821f0711 0xc8422e80d90172 0x3544403894f0622)) (q (w 0x28740b38bd109ca 0x292c38f85d50bde 0x9546df832d0e52 0x2e635d839f0356) (w 0x324c1ed816709c9 0x87e6df8a270c22 0x1714403c0c30f7d 0x111c664874d0f26))) (q (q (w 0x2a6c1af814902da 0x12bc64989df12a6 0x9541cf821f065a 0x4e22e2c6bb0356) (w 0x1c0928c8100ca 0x120422e85c301b2 0xf544a783110642 0x59c5e884e51aa2)) (q (w 0x2e410f85ef0b8a 0x9546df86bb065a 0x325a032c39f0356 0x254a05cc31f1452) (w 0x1aec45b832d0686 0x111c0a8874c824b 0x1e2c24080bd0f62 0x32741ea894f0642))))) (q (q (q (q (w 0x59c5e884e51aa2 0xe7c10f8479024a 0x9546df80650c7e 0x1960d586bb095e) (w 0x5245d4824b1e81 0x2a542404125807a 0x49209cc47308f2 0x32344cf875d0d9e)) (q (w 0x21cc46384af0b22 0x6ac35d813912aa 0x29fa092c0651182 0x18fc2578c931652) (w 0x21cc1aa86bb118e 0xf40d58065024a 0x9560b286ae824b 0x95c2ea89cb1b81))) (q (q (w 0x35443c0861105ce 0x9542728c9d07b6 0x12bc09284cb17a2 0x18fc45688c10356) (w 0x21cc1aa86bb118e 0x1654723412580ca 0xf403288ad04ab 0x254c0b786ae873f)) (q (w 0x3d222e2c8ad065a 0x1acc46282d10342 0xb9c420863b1e36 0x253c6a88b5f017a) (w 0x59c5e884e507b6 0x230c10f85d50b8a 0x18fc46084af073e 0x49435d8065118e)))) (q (q (q (w 0x2812032c03d0356 0x191c25785910ba2 0xf435d806511fa 0x15f42c888f6824b) (w 0x133c51084470357 0x22f425781250996 0x19447e8647119a 0x49603288830d76)) (q (w 0x12bc64989b70fb5 0x23f44418647119a 0xf403281250d76 0x87e0b289bc824b) (w 0x239409284cb0e6d 0x22f2092c065117a 0xe7e01e806504aa 0x32342e2c16f1d99))) (q (q (w 0x22f46498a9b08e6 0x17be2c389028ba3 0x174426581670e71 0x49403288bd11ca) (w 0x53c4974065873e 0xe7e04082a4824b 0x325a2e8c03d1c09 0xc7433d46bb84be)) (q (w 0x1cde1f586ee8cf7 0x23dc394874915e9 0xbfc0f689568e73 0x1e9445a835302ae) (w 0x21c445d8e810f92 0x15f441587d2925f 0xf45468991007a 0x1e042938dac9057))))))) (q (q (q (q (q (q (w 0x232c43988c3118e 0xf4490882b0e56 0x1f2c605878092a7 0x18ec41586cf10e6) (w 0x254a483c907007a 0x241e48383e50b2a 0x26fc01e892f1e61 0x2f44c88a82925f)) (q (w 0x22b4740870b151a 0x36624a9c03d065a 0x25bc4b1892f02d6 0xf403284d112e2) (w 0x1e9417f8b52925f 0xf443888bb0f92 0x121405e8f1892ab 0x1da432e882b088e))) (q (q (w 0x29b43e5482b807a 0x20ac46587a710e6 0x255401e863b0d9e 0x5244de8a7692ab) (w 0x20ac357495592aa 0x2a62415c9530d5f 0x5543bf4953887e 0x111c483895790e2)) (q (w 0x52427283d50902 0x24bc4aa89531056 0x13444b8896f095e 0x22ea415c03d00ca) (w 0x21f2483c8710c8a 0x250a497c9991b86 0x26fc49749558786 0x20e2415c82b120e)))) (q (q (q (w 0x266601e85491272 0x12145fd80a50ba5 0xf44bc8146933f 0x2d406680e692f3) (w 0x121405e867c936f 0x2a344c88495088e 0x272e257803d0212 0x272c4efc58b125d)) (q (w 0x1d0c2f349cb9056 0x231c70d83e48bcf 0x1f2c1a9858b0b26 0x21cc01e806509a2) (w 0x2b424e5c82b1396 0x25c44b74a0581ae 0xf544f18480943b 0x1942578a1d09ca))) (q (q (w 0x278e01e89cb0292 0x1f2c64e81590f01 0x21cc26484d109ca 0x5244ef89e31182) (w 0x566032882b1396 0xe5a415c24b06f1 0x139404385cd05ae 0x14ec1ed8c1b0e52)) (q (w 0x18446df868912de 0x1940ac89cb8bd6 0x191c59a8a7493bf 0x21cc3e588c706a6) (w 0x139405e81490e9a 0x25bc29f83db1836 0x17ac3088dbf095e 0x111c01e868905ce))))) (q (q (q (q (w 0x277c2c88cd509a2 0x1940ac85eb0c22 0x22dc33588f082b3 0x363c4b7474d918e) (w 0x3c8c4b149df80ca 0x163c1f289df13c7 0xe7a4efc03d02b2 0x238432185cd08ba)) (q (w 0x12b40c985031362 0xf426684c912de 0x173c06682a4873f 0xcb41cf42a5890a) (w 0x12b6032815913be 0x22da399c1ed0e65 0x23c2513c8bb0c86 0x231a514c8f50c86))) (q (q (w 0x172a536c8cb0c86 0x165439489f714d6 0xa9405280d894d7 0xa962428aab0b9e) (w 0x3b0c4c1c03d1305 0x28a433588ca9507 0x111c5418643144e 0x29ac1f2874d054a)) (q (w 0xa9601e8ec7065a 0x172c335ca210e51 0x10623a6c3ab0752 0xf92541c631183a) (w 0x17344fb84e90e66 0x2a0c0bf4733807a 0x1d342238a6d0e66 0x2c4c5028a271452)))) (q (q (q (w 0x12b409082a50102 0xfe403284af13be 0x134401e832d02b2 0x14244b7412180ca) (w 0x278c152c0650242 0xf40ac858f07ca 0x12b6335899e87f3 0x254c357814d0f01)) (q (w 0x1da432e8db10f4e 0x260c45687cb1082 0x190c3c7466b807a 0x253c272816f0686) (w 0xd0e3a88071017a 0x3aa4357c14d0031 0x25f44a18ab10022 0xf5472381491472))) (q (q (w 0xd0c0a484e5193a 0x19ac5138a2914da 0xcb4256844708ba 0x29da335c03d0752) (w 0x52427284ef193a 0x289c5148a6d0686 0xfe4152866b0102 0x17c42848159095e)) (q (w 0xf403281210be6 0xed2090c06509a2 0x1324266839f0a12 0xd0e0b789bc854b) (w 0xe7e476864311d1 0xa941fcc343186d 0x162c196859307ca 0xf403281590242)))))) (q (q (q (q (q (w 0xa9606189788243 0x145c1da84730901 0x323c394841b0a76 0x1c7c18c8d3f0eea) (w 0x1a246df861114a2 0xcb40ac81210bd6 0x1d2446a406580ca 0x21f2090c8b11362)) (q (w 0x2cb41bf41599276 0x3b1c5668a6a89df 0x325a28bc5eb0b56 0x14403245f184da) (w 0x19ae01e875e80cb 0x3e451888070f25 0x5245468991092a 0x220a38fc03d07ca))) (q (q (w 0x1cce4c989030c8a 0x2164431858d1389 0x2b123a4c733095e 0x1c7c3a6ca7d053e) (w 0x2a6c39484470b1e 0x1d2439984af0b1a 0x1c7e0328c93191a 0x21c443d8af90f85)) (q (w 0x30dc2794749807a 0x323438f816b0b1e 0x11cc5a5471f9926 0x1cda38fcc930e3e) (w 0x111c38d8af509d2 0xda423f86610ea6 0x21ac3e0885310ca 0x11fe399885910c6)))) (q (q (q (w 0x1c6e01e8b2d15b5 0x220c43e875510f5 0x1c6e01e87330e36 0x39b45d38e971d1d) (w 0x1c6c3a48751807a 0x108238dc733095e 0x1540be82090656 0xa7c6b383471d12)) (q (w 0x165427984d30e36 0x324c257806508fe 0x494492471b8e3e 0x1f4a38dc71b024b) (w 0x3e43aac7c90afa 0xf45468991092a 0x1d2e3a5874c8ed3 0x2bd43b4c4470ed1))) (q (q (w 0x12bc399871b0e52 0x201e72188bc8e37 0xf41b48af911ed 0x1da63b48a9a924b) (w 0xf454686391509 0x3e476987da8c73 0x18e601e86391cde 0x94c38e8ddb0ddd)) (q (w 0x2c841f58a8d1e36 0x1f6c3ec87d306ce 0x2e9c7368807124a 0x1ccc25787490c72) (w 0x148465e4639807a 0xa7c06982e50912 0x324c3b4850b0c72 0x11fc38d84d30e66))))) (q (q (q (q (w 0x11fe257871f00ca 0x15f438e85d515e5 0x14861f58a8d1e36 0x1f6c3e487d30faa) (w 0xf43998749029e 0x11fe38f84af08fe 0x292c240851d1535 0x11fe649847f08e6)) (q (w 0x324c54d84471c7d 0x1943e0886b0b22 0xbc45524639807a 0x1ccc31c471b8c76) (w 0x284c485463988fe 0x2cb41bd471f9482 0x1d46399810d0ea2 0x1b3c3a8816b186d))) (q (q (w 0x164c0a487330c76 0x3c452f4751807a 0x1d443a68561148a 0x164c2798733095e) (w 0xf42238c9309a6 0x1da62178b5c8ea3 0x18e42c587511535 0x324c23f85910dce)) (q (w 0x324c2c886e7191a 0x1c6c420447f88fe 0x163439486e70e96 0x216c46687331926) (w 0x21cc3e588cb00ca 0x323231cc03d08fe 0x18e40a4858d0dce 0x2a3c2fe46399926)))) (q (q (q (w 0xda439984af0c72 0x11fc43988cd0f96 0x53c70d4639807a 0x162c463859309e6) (w 0x1f2c43983690c72 0xf4649847f119a 0x148601e852088ff 0x2a344c88b610ea9)) (q (w 0x7742d94639807a 0x106c7918ebb0a9a 0x13cc37384d3082a 0x11fc649858f0b1a) (w 0x120428e860c83bb 0x1c6e79184f28c1b 0x1d46649874b8b2a 0x17ba306c4730c19))) (q (q (w 0x183464645ef8c96 0x1ce445e464b8ea2 0x1b9c57a84470c72 0x7742f7864b0e52) (w 0x192e23f8c93095e 0x3abc298842d1579 0x17844a685fd06da 0xffc39587530bc6)) (q (w 0x134c2b389211e36 0x165430688c709e6 0x1f2c64984af0b1a 0x2334465863d118a) (w 0x37243c0436d807a 0x165c2938abd085e 0xdb446181dd118e 0x22b446688cb118a))))))))) (q (q (q (q (q (q (q (q (w 0x77601e847f0c96 0x324c2798f231919 0x11fc64986e70b26 0x2d620eec1dd0b22) (w 0x1b3c3a986290baa 0xda424986f912ca 0x1f0442983eb0c82 0x216c42c886310d6)) (q (w 0x276447b436d807a 0xffe54d84470c72 0x29940b582ef0f4d 0x248412486c50f02) (w 0x21cc42083690ebe 0x5241ff88cd0f96 0x163c2798247191a 0x24cc0a343ff807a))) (q (q (w 0xf407884950df2 0x107402085b288ff 0x35c0b8847f04e2 0x296c1a3871f017a) (w 0x134c20d83ff053e 0x111c1b6858f17d6 0x28ec2c687291536 0x91c64681491b7e)) (q (w 0x324c0ee84af00ca 0x38e43208c588083 0x2334320887284e3 0x13cc138804086db) (w 0x1f22020cc930b1e 0x2d843e9427196c2 0xf4249827107d6 0x1042c7871a84e3)))) (q (q (q (w 0x7746498247191a 0x21644b488528083 0x74e21781d2848f 0x20fc40380f91225) (w 0x1f443887c90f4a 0x359a1ffce391512 0xd1c08f841d80aa 0x5ac1ff829f1626)) (q (w 0x16542798247186e 0x1046498065095e 0x1ab46da43ff8292 0x16541b4827509e6) (w 0x21cc46288c706da 0x12bc1ff88cd0f96 0xffe0a480411926 0x11fe01e8a891519))) (q (q (w 0x18361a38987023d 0x117453f85c7048e 0x37440d42479536 0x1e040b587a7028e) (w 0xd1c078812f03a6 0xda43ae89330ce2 0x21cc46288c704ea 0x22b4466885b0f96)) (q (w 0x2a6c2ea85c7048e 0x12bc0a483ff14fe 0x1040ee8c9300ca 0x4e431040dd807a) (w 0x18fc31241399b7e 0x30aa0e9cea3116e 0x1d4c0e986390c7e 0x74e767827112ca))))) (q (q (q (q (w 0x231c2b3863f1521 0x111c0e988cd118a 0x1d2c53f8a9b0baa 0x4e464680dd02de) (w 0x77464984af0082 0x3762c58041807a 0x4e63c381a10eed 0x74e103811f068d)) (q (w 0x1f044298d1d10d5 0x3c8c03281d310b6 0x170c2b1859309e6 0x37453f85d50b8e) (w 0x286c2698c8d0836 0x2a6c373844708ba 0x7746df80410b22 0x36741f240419926))) (q (q (w 0xa6c0fc894881bb 0x7766e98c9a83a7 0xd1a123cb97167d 0x29020e9c34903a6) (w 0x5f2138c1b901ae 0x359c5758055021e 0x21642be886280ab 0x2f443dd896287ff)) (q (w 0x163c020812107ca 0x106e01e84af0e66 0x163c279c0651cf9 0x35541a34563807a) (w 0x18440b08aeb17ca 0x28ec29f896318a6 0x18e62678dbf17a2 0x292c020841b0ac6)))) (q (q (q (w 0x1a8220dc58d0e52 0x18a4148852f0436 0x175415586091522 0x9ec04785cd19e2) (w 0x1d1c32c894705a2 0x1d9417881a11302 0x1d344208a8d1242 0x12bc465858f104a)) (q (w 0x1fe445f8a4b0b6a 0x230c439885b119a 0x2092148c03d06da 0x18e4148436d80fa) (w 0x1ca4525841b10b6 0xa4602080650b1a 0xa440b385ad0711 0x59c71742918082))) (q (q (w 0x189453d8dda8837 0x26ec4f587530e6e 0x124c1b386f512ca 0xf42b383eb0cc2) (w 0x132c2678a208ac7 0x21a42b184470b5b 0x218c435885310ca 0x1ccc28584af10b2)) (q (w 0x18e601e89188c4b 0x111c39984af0b92 0x23642b188e08b93 0x2aba2b1c8d510ee) (w 0x92c325ce970ee6 0x22ec45a88b7107e 0x198601e88bd10e2 0x13922d6c5c90b59)))))) (q (q (q (q (q (w 0xf943dd85c99722 0x158c01e84cb0b2a 0x12bc1f286610356 0x111c2ca87330a16) (w 0xf426585ad15ea 0x6ac13880548357 0x158e08781808357 0x220c43d852110f9)) (q (w 0x6ac31245ad8e66 0x6ae148804100ca 0x2f4429d83c107e1 0x9345108dbf0b86) (w 0xd12126c4cb099e 0xfc64a2810f02fa 0x158a123cb97048e 0x43c3fb45638226))) (q (q (w 0x44c1f846258226 0x10412681aa87e3 0x1e9c0a98e968357 0xf0450289431082) (w 0x192c4204661807a 0xf412588cb00aa 0x2f442ca88250cc2 0x231443988cd1182)) (q (w 0x93442d88cb118e 0xa4402080650356 0x21ac29088648357 0x192e2f7885910c6) (w 0x25740fe81210021 0x7541f88b3f0692 0x33b21f8c389070e 0x132c4a184e51382)))) (q (q (q (w 0xfc41e2812103aa 0x16543258389070e 0x17bc25781670102 0xa440208065007a) (w 0x90450443c58356 0xf40b3838909ca 0x233446288c707e3 0x6ac1488041078a)) (q (w 0xffa0d5c041049a 0x1222126c5ef095e 0x2f441e186391502 0x22c44388ea5107e) (w 0xf1601e85ef095e 0x2f3c1b38363101d 0xf2424a8b151bba 0x1cac3a3852705e2))) (q (q (w 0x2f444c889810d8a 0x23d4473884911e2 0x1ce473b880511a6 0x16b40908a8d1242) (w 0x6c58083c50afa 0x9342f784af048e 0x1ca45258af5088e 0x19402082910356)) (q (w 0x31fc45943c5807a 0x21c445d8ea3116e 0x2484395807d117a 0x6ac2f783c507ca) (w 0x31821e2c03d0522 0x165c63581210116 0xf140b38389070e 0x93422e85ef095e))))) (q (q (q (q (w 0x1ca45258af5088e 0x19402082910356 0x1b6c1798b0c8117 0x178421580bd0bfa) (w 0x210424489810cb2 0x2a343b28a91157a 0x17bc1238b010786 0x159c3fc88bf1112)) (q (w 0x231c29388c5119a 0xdb401e83c91196 0x12bc5e883f110e6 0x231446688c10e52) (w 0x22b442d88c3118e 0xa4402080650116 0x12bc290408b8356 0x219431f885910c6))) (q (q (w 0x105c60d424d90d6 0x1854308827b05ce 0x1d942ea86590b9a 0xbce01e883f1522) (w 0x18942cb82031489 0xbcc50282a10fee 0x1ca445e8ea31512 0x12544c8847e85e7)) (q (w 0xe5c2e3834701e2 0xf0c5558943088e 0x12bc01e8729048e 0x2a1a1e1cdbf17a2) (w 0x174c2428ce504f6 0x15f43b284470cb2 0x12bc1e188f710a2 0xf46df8bd10e52)))) (q (q (q (w 0x36fc5e882f30b2e 0x6ac0458065049a 0xbce25780410522 0xf0e5448c4f1105) (w 0x1521e2c20302f9 0xf0c17943f1940a 0x9346df8bd107e2 0x10414880650116)) (q (w 0x165c62f824685e7 0x36fc17981670712 0x104148824d17d6 0x6ac394808b00ca) (w 0x74c1ed8c52848f 0x3c6c2ea8a470c22 0x292c25784cf17a2 0xa44463863f118a))) (q (q (w 0x6ac39488c1119a 0x22c032824710b6 0x22b41b6803d0082 0x6ae2c9808b848e) (w 0x22a123c03d09e6 0x149c6ee424d8b16 0x22cc7528b150496 0x22143fa88bd116e)) (q (w 0x1b145468981115e 0x17bc49087470e56 0xa4671d807d007a 0xa42179c2f1147d) (w 0xa465e883c9095e 0x1c042238bcf0929 0xedc1dd84f10902 0x149c0d089ab0a22))))))) (q (q (q (q (q (q (w 0x21f443c88811072 0xa443f4887110da 0x2a343b289910e12 0x17bc2a785b5095e) (w 0x9342c883e5007a 0xf4020808b0356 0x25546dc8f2e8523 0x28cc0ea8329129e)) (q (w 0xe245cc838709ca 0x2f4414881670686 0x1040d582470116 0xb9c6f84291849a) (w 0x196417982cd10ee 0x149c0d0827b0eca 0x211441488e114c2 0x164414888d911a2))) (q (q (w 0x17bc02081ab0116 0x202a126c03d049a 0x2f445898a050ac6 0xa7c2c88a610e9a) (w 0x22c02084cb049a 0x3742126c1ab048e 0x326a148c47308f2 0x2f941a3856109be)) (q (w 0x172409981610692 0x6ac1f28dbf0996 0x104045824d048e 0x164c73e408b807a) (w 0x281402a82468267 0x1046df8bd10116 0x6844254055849a 0x87c642408b91d2)))) (q (q (q (w 0x1045e881ab104a 0x15f2020c0551182 0x214c4e588690c8a 0x111c431885b095e) (w 0x15626684c9095a 0x163c43286430af9 0x37601e80dc8357 0x37428b81ab10d1)) (q (w 0x218c22380550686 0x133442d84af095a 0x15642f896f0992 0x246c0ce86570bcd) (w 0x19dc4bc836506c2 0x191437280c31226 0x37601e814f05e2 0xdfc1f9895309ed))) (q (q (w 0x92c17986c90e5e 0x6842c588650a4e 0x164c1f2859110c2 0x20dc434864505e2) (w 0x2dca0d5c03d10a6 0x1b9411380890ce6 0x5c46478dbb01f2 0x524043879d064a)) (q (w 0xf6c43284e50c8e 0xb9c29f8c1b07be 0x17ac3448a470c22 0x20dc42d88530356) (w 0x13443e0885f12de 0x194020885900aa 0x19463c41ab807a 0xd0c01e859307ca))))) (q (q (q (q (w 0x1044b780550356 0x156032885910be 0x1e920d5c0650265 0x1acc0b582d10186) (w 0x364c72e863b0efe 0x258c1f2858d0292 0x87e01e883f0b1e 0x92c24a812906f1)) (q (w 0x28841f284471d2e 0x1b4a094c03d0b2a 0x124c07e80fb07d2 0x11ac2e58447092a) (w 0xbcc30481a50baa 0x1ca44598f010a4e 0x1b3c48d89910252 0x22dc31d8765151a))) (q (q (w 0x20fc4b783c9043e 0x1f2445a89071d4a 0x22c445688711176 0x12bc45788850fea) (w 0xf402084c9099a 0x21dc322812081f7 0x1d9207ec8c111c2 0x1f407d4121807a)) (q (w 0x4a601e858f07ca 0x95210fc64515f1 0x91e07d8227807a 0x174c35980bd1725) (w 0x15f4223863b090a 0x1da2126c03d095e 0x254c3c4825584ae 0x3e429380dd0f5e)))) (q (q (q (w 0x1f4c47388f1029e 0xbc4126880511a6 0x23d2126c7290b6a 0xc9601e87d915f2) (w 0x24bc192824d0e91 0xf4590424d895e 0xd960ee85d2864b 0xdec070866d0d91)) (q (w 0x193c01983610162 0x94c03d86490cc6 0x3d40388325049e 0x1e9c06180dd01e6) (w 0x53c17887f9117e 0x1e02019c8cb0a4e 0x149c019895304aa 0x230c46382f1029e))) (q (q (w 0x9343e588cb10e6 0x24bc73b861d0b6a 0x25bc1e480fb0252 0x104257824701fa) (w 0x1efc57c88488067 0x3ec25780331082 0xce01e8129125e 0x364c49b82f30d91)) (q (w 0x2c64598527107e 0xbcc0a4872f14dd 0x149c1258d930162 0x3a9441f88b71166) (w 0x311449788711176 0x16442c5859307ca 0x1f3a019c03d0066 0x134401940b1829e)))))) (q (q (q (q (q (w 0x3a240be40338082 0x171c1a283470406 0x10dc33240dd88ba 0x287402040e18832) (w 0x171c744834681eb 0x148a07dc0e101b2 0x6ec21b83db0b86 0x2554558838909ca)) (q (w 0x122422e80fb02da 0xf042ca858d1442 0x366207dc3a90756 0x4a601e80fd8686) (w 0x37607080dd06c9 0x2ac44be8e6103a5 0x4a42cb80dd02da 0x3d407d87291b66))) (q (q (w 0x104019805512e2 0x3d601e8a5e81bb 0xd0c01e85931b2d 0xcc06e897112de) (w 0xce02084d10082 0x3baa06ec1d50d11 0x272c01940fb9a7e 0x3a241a541298082)) (q (w 0x21c64780d90aba 0x306c22e8e4b09ca 0x25bc3088cd507b6 0x140c2c885eb00aa) (w 0x10401981291852 0x3a2406c8c1a810f 0x3c4c1a48bef12de 0x184452883190642)))) (q (q (q (w 0x21c31889710d12 0x10401985eb00aa 0x21a2019c04109a2 0x1f0442c8863043e) (w 0x216c257803d10a6 0x15602084d100ca 0x2bac6b38a051745 0xa8453e850912de)) (q (w 0x34c1958418810f 0x147c24485c30ed6 0x322c4b783c11442 0x133404385030e52) (w 0x15401982910082 0x4a620e8aea80ab 0xf4032813300a9 0x21c2b08d668267))) (q (q (w 0xcc09980550082 0x219407e896e80ab 0x21a442f80810c86 0x1540208065007a) (w 0x3bdc76440658066 0x31c404387290a3a 0xcc094829f068a 0x346a043c04100ca)) (q (w 0xd14102858b0b22 0x1540328087053e 0x272c02ac0330082 0x19601e81ab0082) (w 0x309c13881290301 0x21e2f58dd108ba 0x1ca43518d830d11 0x192043cc27010e))))) (q (q (q (q (w 0x1542f58087159a 0xce02880410066 0x52427284430d51 0x2a6c3738cb88083) (w 0x321c45d40558066 0x177c4f2880280cb 0x3f65d78bd0810f 0xb945f080d502f9)) (q (w 0x51e01e81468267 0x12520d5c03d092d 0xf424c41bb807a 0x91e01e8426843f) (w 0x2972126c03d1229 0xf453a4255807a 0xa4601e893884e3 0x18ea150c03d1219))) (q (q (w 0xf454642f3807a 0xdb601e87668657 0x2a8a1ddc03d077d 0xf454243bf807a) (w 0xf7e01e85b68783 0x2af21f2c03d16b5 0xf449443e9807a 0xfce01e8a9287e3)) (q (w 0x1b921ffc03d1259 0xf45484417807a 0x109e01e86bc883b 0x36c223fc03d1541) (w 0xf46ea4493807a 0x125e01e8dae892b 0x27d224cc03d1bd9 0xf455744ad807a)))) (q (q (q (w 0x137e01e8c12899f 0x3a0a279c03d1559 0xf474b44f7807a 0x147601e8e1a8a2f) (w 0x3be2290c03d1bfd 0xf478d4523807a 0x158601e8f188abb 0x3cc22b1c03d1e71)) (q (w 0xf473d457d807a 0x20601e80808b5b 0x28da2dbc03d1cb9 0xf44f745c3807a) (w 0x177e01e89308b93 0x2c6201ec03d0cf9 0x394a2f3c6410ec6 0x1522fec8b902de))) (q (q (w 0x27b441840559416 0x15062a088348c73 0x20c231dc4431ca5 0x19862c7864b9cb2) (w 0x138a331c39d1e4d 0x338461d46659e46 0x21c2336c58f09ba 0x163c62288bd0c82)) (q (w 0x19f665586108ce3 0x1a862f586631b7e 0x31dc22c8c8b06c9 0xea41d18dbf0836) (w 0x2d7c5c7843d0756 0x19b435086710a7e 0x3c8c4cd43658cc2 0x15046df8a0b032a)))))))) (q (q (q (q (q (q (w 0x163c61d80331bee 0x19b4350867106ca 0x1f444343658cc2 0x36fc59c8a0b0837) (w 0x30ec1b285b50b56 0x2b74650443d8b1e 0x32bc26e83af0b52 0x10f44ba858b1b7e)) (q (w 0x150609189f8887b 0x16a60a389171689 0x205a351cf230af9 0xc64356cead0c7e) (w 0xc645db46bd863e 0x65c29b46d3870a 0xc644b8868e8dcb 0x1a3e1c28cad0da6))) (q (q (w 0x1bd6767863f1859 0x3f2380c4bd1755 0x36d41fa40fd897e 0xc2c66786148e37) (w 0xa5614a8d788e3f 0x1f5a397ca230b45 0x152a399c90106d2 0x95c3c647399836)) (q (w 0x1d2e0e182348e93 0x2e123a6c31318b9 0x18d448047518396 0x1d2e3a58dde8eab) (w 0xc5e18e831718b9 0x2374270834317a1 0x1e3218ec1491146 0x12d43d9831d02a2)))) (q (q (q (w 0x12d62a18752863b 0x5241c3475d8c56 0x96c13386388ebf 0x5243af83170712) (w 0x55443f4317863a 0x1f5a18ec78d062e 0x228c46e814f02ba 0xc7618e831710fe)) (q (w 0x28d231cc5430d89 0x54c3d9475f8a86 0xc5e18b887f063a 0x36d218ec1ed077d) (w 0x127c5dd476386d2 0x1d960a8879e893f 0x29e08c80a718e9 0x5ea3b3c59310f5))) (q (q (w 0xb8c17081b5053a 0x1dae2eb88828ed3 0x87a3b9c4eb11e9 0x39c42bc47bb94b2) (w 0xf0e33883c28ff3 0x21fa1fdc40f07f5 0x280a207c8f90c8e 0x2eda18dc3230636)) (q (w 0x191c3e1432398e6 0x191c46346718faa 0x7a43fc480390e6 0x2cb42a447f983e2) (w 0x21e432388e88a93 0x21c432388b69017 0x13440b284e0901f 0x13ac3b38c3a904b))))) (q (q (q (q (w 0x1bcc39d85bb00fa 0x13523b3c0f90376 0x51c33a899100f6 0x20a62238485017a) (w 0x52430885d50ece 0x139440583d701f2 0x2ebc5b88671081e 0x134401983c91756)) (q (w 0xf0c257896f0992 0x1fa443a886f10ee 0x21ea3b3c92f0922 0x19e44af8c7b0b22) (w 0xedc1ea83c7028e 0x12142408aab017a 0x13840a484dd0852 0x273233cc0f90ece))) (q (q (w 0x21bc43b8831993a 0x22fe3b3883589ba 0x243624885910b91 0x51c05e85190911) (w 0x184448686f91266 0x111c45f85f50d8e 0x24bc1e180f90cf2 0x14663b384e10292)) (q (w 0x146433881651399 0x20c228cc76709c2 0x256441a467188a2 0x2fd41e1861d0a32) (w 0x19e61e185191006 0x21bc43b86710945 0x14644ac84dd1006 0x1faa251c3c30c3a)))) (q (q (q (w 0x12842428aab0146 0x200c33c84a300ae 0x191c61540578a32 0x18cc1e144a180ae) (w 0x24bc1e18c9d0bea 0x128426e88d9113e 0x39a250c0570c8e 0x202441444a38176)) (q (w 0x200c1e484af11ae 0x2eac2728149081e 0x227c46c896f0066 0x15c32384bd1cde) (w 0x14661e184a109a2 0x13ac61d859311e1 0x1bcc39d85bb00fa 0x12bc73785190376))) (q (q (w 0x202c20784d11006 0xf5c30885d5175e 0x132425e803316e2 0x191c46c889f12de) (w 0xf0c250892f00ae 0x6ee4b18e1280af 0x15a207c58b1135 0x2d3c2d94057937e)) (q (w 0x221c3178cae8943 0x203c48383c31162 0x32bc2fa85af00ae 0x221c458890709ba) (w 0x14661e18057101e 0x16be02b858f101d 0x364442c821d176d 0xb9c0ea85f70d56)))))) (q (q (w 0x16bc61d89950c22 0x191444288af107e 0x136c25088710c8e 0x162c45a896f0a7e) (w 0x241c1b285b50a32 0x203c45888870376 0x87602b88b30786 0x364418a826b02e1)) (q (w 0x8745068bb10c32 0x6ec26d84a109a2 0x22c4443896f0a7e 0x15c40789070a32) (w 0x15c407858d0786 0xaf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(17,10847144907794660253719),(20,126455515504777),(25,16309264602),(30,576510784042172438),(32,132501620662305),(40,195),(42,1035953273453478082),(43,1572993),(44,15906463915),(45,76171514204273410609610896),(47,623997044361407791260415795400),(50,1135043461780512846),(57,126450682683409),(63,193138595101796551330933850118),(64,136352395354240),(66,53199082463666751790989448),(67,37783396492986988307562525),(69,8855473083357954695207),(76,127242468005662085500534803),(77,64079857652130375701569672),(78,134700644655253),(83,8634062617628936134794),(88,125904550895649),(89,10183021592041931055122),(92,136902151053472),(100,14462490561363849658374),(101,842274297670213779),(110,1139547611231297705),(111,12953436321),(112,626472622282310626644432699544),(114,55617339931263982684405895),(122,576511335945879578),(125,76473745663674068514472104),(126,8929264588548503781533),(133,122407096840672632358789126),(134,12886327360),(144,3440768),(145,107214867234971),(146,105563586494497),(148,133603213631627),(153,58639654561377445085495434),(156,8486322008206566809616),(160,66498447125093785481150608),(163,157232310468630),(172,8855301932278463569979),(174,1026927378205712529),(175,106115020071065),(189,873790146729820294),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(193,139102919475402),(194,14905419600110310195234),(195,873793445264703622),(202,107214464712872),(205,2089335797133173826439968242941962),(209,7748465776955439112338),(211,10846928735012546469894),(212,123617129618052973334986786),(213,1558296054712582170),(217,139103925969053),(221,1139543212178292896),(222,1035923583082487958),(223,6826115059173484216454),(232,6369444173129812637842476311650351),(233,8966144543353965183130),(238,115460936196248),(247,2170465435547780508135207559380998),(249,163425616307353245215308726278),(250,10994736874783114616842),(251,10994736881380184383498),(253,115462211027079),(256,1053963273782313099),(260,1053937981860438154),(261,1053944578930204810),(262,8929061902373466005673),(271,1558295504352788506),(273,1135026965348057115),(275,1892431),(278,9003105606937009922230),(283,2329668603827925542803029412029136331589442111276283396130),(291,1504246261309063238),(294,562985690770702365),(298,563016481593032760),(304,1269907),(312,1288061931168702486),(314,114852565058373786924490781),(315,8966158076695788814540),(318,2028404386284037923462673126735878),(326,11289668611578937106450),(327,282280554095039643588122443794),(328,576491542320398358),(330,101167352160403),(331,131954348662896),(336,37783396497502685851615297),(338,2066283055127843782681),(339,1089971177462849682),(340,1089973376486105234),(366,69520023853914703256576147),(377,3539072),(384,2028399433919380983149711151349784),(385,614054529363309102598229131288),(386,2434136759790973803798492227059736),(391,83572548034584),(395,16241279009),(397,9187505471138766872729),(398,4722848400468722704410),(401,1089973926577488042),(402,544971292731113504),(403,9150449853405433594033),(405,3408000),(410,7505387856700126030729720984199195),(417,13490462865),(422,842270998598467723),(428,133605428519114),(434,136905371951218),(437,1414163272303001629),(438,3473536),(440,2515266397298923014271456770277404),(459,75264635376617603538010264),(463,1117024664419311718),(464,1135040710250332316),(477,100957333674368742474727496),(478,1468216364308684806),(479,576493191252230170),(480,70370891874326),(482,7158178969948368552070),(483,126457260597382),(495,7708172398800220013494626989596701),(496,1859630),(498,562985691509047338),(500,563012083009781840),(502,1292566082363932698),(504,4722884455657577693222),(505,576524531696156754),(506,1892398),(508,13490462767),(509,121510666264714),(510,128656552321162),(511,544999334170386520),(515,1414199006430904349),(518,128656887865482),(519,16174833770),(523,1288059731944095769),(524,1139544862251368620),(525,1597487),(526,576529479565672540),(528,102816686727315),(531,563016481593065532),(536,1094501167986704578),(537,9298212923639857995875),(539,1139544862251368625),(541,8892357580805304238225),(542,1121528813064822913),(544,8523422699331180396738),(551,1522279351851835410),(559,7707939627386654650935161655869469),(560,1089990970819895442),(567,1666466566462398514),(575,576493741612089370),(581,1597590),(585,1288061932712206361),(586,4612194984014454849553),(587,28455182449),(588,63145347830456800377835441619514777626),(589,14094573769),(591,73148720008355276995772572),(592,76473745654669071034745008),(593,524940984222544644121723814024),(597,8670960626972128403595),(598,4722848401019082522671),(602,3121280),(608,9335079442422892609690),(610,139103993290957),(615,563012083009585200),(618,57491443542417847953778846112267059206),(619,133603750527158),(620,954879131560116373),(623,576487143736950822),(630,194620672491619),(631,792356585258758943291015036960),(632,194621209395299),(633,576493741612023834),(634,64078972100324597892792456),(635,4612095881731566329888),(646,1026935624744222865),(651,4464621008333423632416),(654,508942496047685664),(656,4722884429816101527578),(657,5111781311528574055189794104475704),(666,911232676960712175905661231149),(667,891425031574052344718489354278),(668,136905372786872),(670,136904701305001),(672,120409610993820),(673,3383424),(675,1117024664621465800),(676,1116998272919207993),(677,1080992019110232232),(678,74962293209714411527602344),(686,4722929496602325114972),(687,70730573005027165586423976),(688,10552519480646496944150),(689,1288061930967343126),(698,277331515939561726010775109666),(699,2515288693821595256373964144181282),(700,13429788193594314162220),(702,1974318),(706,1080994218401956012),(707,138554572284025),(708,104581381609640741120475162),(719,7505115550093248009750285254524978),(724,10552375365460568571926),(725,139104932995265),(726,6862891427333721554966),(728,130307833077937),(731,4722659247634904252433),(735,1878064824006098994),(737,599233709660938544266187636774),(738,1135013219774988367),(740,104580717454782197068726298),(744,4612194960923368480800),(751,4722911480553876881456),(754,13724918087124272185396),(755,4612167953620597743645),(756,13724936103172250435636),(759,138555110064257),(760,1121502421430042769),(764,8486331036855090684078),(765,1117027414004105366),(766,133053860290674),(767,1135043461982617780),(774,981887535050621074),(779,119858445549658),(781,136904768422005),(784,75264598469620858676224200),(786,842259452384034894),(796,2629760),(797,1090003615001493583),(804,14351864145614343323654),(805,16241770610),(806,14499438098204019736582),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,309519165923712737481087778833),(814,3514655),(815,3547451),(816,16242319474),(817,16376553667),(818,120960239280175),(819,14499591230488700059682),(821,576496490458251296),(822,1974492),(825,3383583),(829,869290946692645017),(830,76473745668184818189050050),(831,623997044361407791257462661287),(832,14794739135668052885538),(833,3187043),(834,3187015),(835,10884029392041627942946),(836,139104933011640),(837,11031603344631304355874),(839,626472924439766858985140256943),(840,3219763),(844,3481903),(845,3547439),(847,2271877479334687806636249575604240),(848,1139547611231822045),(849,16174817441),(851,282270278373146871828672757766),(852,85771571175457),(854,9298239976027773534337),(855,5387097863744825597981),(856,10588949044705714552854),(857,3547447),(858,9298276032309361516649),(859,3732416491815269635043421132816416),(860,3416379),(861,1121502421832769696),(862,76171514195240371220742273),(863,8117409651884519751819),(864,3350845),(865,80273610948675),(867,1139547611030405333),(870,8681324441756734285428465414176794),(871,3547457),(872,14647165200672710262850),(873,75264561364439886183399594),(874,1703969),(875,14942313105852063088706),(876,1035908187906162790),(877,15052993570294320398402),(878,1089951383434608754),(881,1080944184179867760),(882,891425033308082321392344514600),(883,1035949424625909954),(884,3514703),(887,13356005721448725102666),(888,14698340499),(890,138554572406913),(891,3514715),(893,702641815480746012),(894,1058466323049701515),(895,1116972981198831736),(896,1139543761464467657),(898,3383655),(900,3449191),(901,65893320006381429019901974),(903,125906296438807),(906,1053922586415644778),(909,96722588541455266862301216),(910,3416427),(911,136901480063142),(912,12359881541468409315402),(916,15705358563),(918,13651153631026661179442),(919,111230362711827299194208304),(920,2434178864865468816020628893401122),(921,9298248970028995584061),(922,1558296054712647739),(923,109412398870107956041179215),(924,1080992019109970070),(925,3449203),(926,11142698173774585741350),(927,837758051913687098),(930,1859759),(932,8928872712701510950961),(933,411078048925822023393198867443441444667426),(934,75264561328408890006929522),(935,11806479192865622130736),(936,297137347494716231541116469282),(938,1090000866960703602),(939,3039519),(940,132505379938498),(941,3506304),(942,576529479028670524),(943,576522881958805552),(944,562985691509030944),(945,792320315381066004991593152541),(946,864774695634083857),(948,58639802162356030840946826),(949,9298023770806375309376),(953,9150638968851158327395),(954,139104597401773),(971,684627416971264024),(989,1292583126337929242),(1006,76473745596115677668245698),(1007,783706608773414958),(1009,819735405792378934),(1011,837749804301860922),(1013,864771402066083904),(1016,12953321521),(1017,136905573933257),(1019,80273610948686),(1020,168798665395774055638519414805783537401862),(1021,981864992377716826),(1023,64080595611984007657504902),(1027,1134992873239355453),(1033,7627097171416228316220263823319101),(1035,1135006073687965820),(1036,111611974123661),(1037,37783211921949165929889821),(1038,5132066196407472442720089462472873),(1042,16979828881),(1043,123616834470152191827386402),(1045,96718788444595699669467183),(1046,108864671637642),(1049,2150183023526277184971203076702218),(1154,16309248198),(1156,196819561537603),(1157,73450729886136376067539078),(1159,981870486714064929),(1160,2629919),(1163,1288079525166710806),(1165,3449209),(1166,13872496542763753201752),(1167,1035947773545725979),(1169,8486344547653704114310),(1171,3481959),(1173,8929174493463661822102),(1177,3547423),(1178,11142297321521979711530),(1179,11806425149669892284448),(1182,6490910862178492698276088439570464),(1183,139104060121269),(1184,8412557571358463312011),(1186,8965991420966902775942),(1187,11437526296992653131814),(1188,1026919683100868776),(1189,7158178974346683564166),(1191,14027399318),(1192,126457864577158),(1193,13490135185),(1194,13490135175),(1195,105562780581921),(1196,995401079087382592),(1197,7121285473553404272764),(1198,102816753819802),(1199,3481935),(1200,1085473625350676640),(1201,16174882976),(1203,2580767),(1205,76171477310752275358351477),(1206,13208413748962376736809),(1207,1139536064882999490),(1208,2072805),(1209,1396217599444312102),(1210,14765744323),(1211,777500098112323837167787278395),(1212,2066283055127843782678),(1213,16980418780),(1214,106114617548960),(1215,9335151504965135564994),(1216,3416445),(1218,14315123807345938333762),(1219,102816283844747),(1220,1139531116342124698),(1221,824241204979908742),(1222,132504104665263),(1223,1139547611231699122),(1224,3416411),(1226,1139547611097219256),(1227,139104933011688),(1228,614076294640189578897028169750),(1229,132504104575136),(1230,1135039057694302232),(1232,1134992872366907451),(1233,8486340029205837258813),(1234,8929061886975671803965),(1235,136902151168160),(1236,9298212941231439749181),(1237,13208413754460270542886),(1238,107215268880409),(1239,116560246309013),(1241,14295441555),(1242,1035930179346415643),(1243,720662262310920328),(1244,16711983288),(1245,3481969),(1249,96718788228417968880746513),(1251,1925166),(1252,8486484158686758821927),(1254,105562780590144),(1255,1666447868389384242),(1256,2028404384168011861222355525255174),(1257,3416435),(1258,9150639008432972570679),(1259,828762947891413043),(1261,9150639005139001606187),(1262,2150183021712667094620374800023562),(1264,13208332681418425950255),(1267,11585073225236054728730),(1268,16980344949),(1269,3481963),(1272,2028404384168011874736454016098322),(1273,16980344941),(1276,14698438810),(1277,1134973634403524686),(1278,1080959577744744497),(1279,1080943079768596527),(1280,14020088508102268911676),(1281,1026919682631098536),(1282,13490380935),(1283,133605361270938),(1285,1026942225773822146),(1286,136905372393641),(1287,129207314825421),(1288,7084252354570109820987),(1290,14094131347),(1291,1026941675548270742),(1292,9335169515515353694236),(1294,139103053611202),(1295,8634112159971199967296),(1298,73446966471072129072193565),(1299,136355549028430),(1300,1117024664687747178),(1301,1914089222441615402),(1302,1035929630799093894),(1303,8929260079446553149574),(1308,9150454355355659141272),(1309,1085492868750647490),(1310,1135044011537268948),(1312,1094477526070509718),(1313,1679520),(1316,16309248150),(1317,133605831188693),(1318,1094498968963555482),(1319,16980541659),(1320,16712106153),(1321,100067236249654),(1322,120410617782426),(1323,1094498968359362743),(1325,136901480038553),(1329,8634067138824709439682),(1330,11806479192865420607517),(1331,96718788228419618752167965),(1332,16107872413),(1334,1117024663614005338),(1336,12765628834750780792861),(1337,134702725243050),(1339,85772108693537),(1340,900821639964467334),(1342,1099011914909311159),(1343,1121530463741853896),(1349,1035925232752582790),(1355,1802321),(1357,126457931694274),(1358,133605831123122),(1359,130306826453197),(1363,963152109616575732607795412998),(1365,1720455),(1368,12953395353),(1369,1139547611231748280),(1370,1040432681274515591),(1371,1950088878576943126),(1372,109413756493959),(1375,15906603213),(1376,1941709),(1377,1067478470241091778),(1379,8486331036855090659496),(1380,1228883),(1381,544757696995541912651406917772),(1383,8966153571994233585811),(1386,13208413754460270772294),(1388,139102986346675),(1391,1121502422369616022),(1392,1139547611231781084),(1394,7416487435122425118868),(1395,1139547611030438069),(1397,133603213631642),(1398,102816619479187),(1399,13288783955),(1400,1558296054712582203),(1402,9298276039463033012434),(1403,7302553858654636807934968194465862),(1405,136902151168176),(1406,133605830647955),(1407,1135044011537105001),(1409,16711614581),(1410,139104597450925),(1412,2454431560583041301546289728946210),(1413,1053937981860438171),(1414,123617277192009961460531234),(1415,109412029908202684592807978),(1417,16308953235),(1418,4237577169922119083631047376055497164277121058),(1420,12765709907790410670109),(1421,132505916383377),(1423,75262421235841874316984368),(1425,102816082509963),(1427,12953452601),(1430,1116992773347090489),(1431,136905574113490),(1432,9298280542513307353309),(1433,13355924648406880313355),(1435,139102986608851),(1437,896326621125189899971633610794),(1438,76473708765688922161709228),(1441,1666466560019808338),(1443,1058448728716075162),(1446,133605361115283),(1448,114857139918467956908458041),(1451,139104932528309),(1457,12549775387),(1458,247605539200129040543652315146),(1459,66498742309027761852973196),(1460,307042983687456028022492430370),(1461,113652604392412726822567977),(1464,133055538430150),(1466,139104530219221),(1467,13289054361),(1470,106114617417873),(1471,1085473625417711761),(1472,1228871),(1473,1630361895557636173),(1476,1094495119531548811),(1478,7822248250200070234248),(1482,111612980838539),(1483,102816082534539),(1484,129205166907531),(1485,15200693613226860347424),(1486,96718677800186443045756969),(1487,96718788498638895130804256),(1490,13577366650333038239821),(1492,11806479192865622065184),(1493,133055538405577),(1495,133056410894537),(1497,139103993299117),(1499,1089973926376145066),(1500,1950089428668301334),(1501,1090000867967975594),(1502,1135044011537080521),(1503,623997044361407791260415721672),(1504,114852675792881974466011165),(1505,2535600816102142132265419658395682),(1506,12214255663),(1507,15089733922307694616582),(1508,11806479223652350337056),(1509,114859759342597481028821024),(1510,117269494144196338226946082),(1512,1026942224498704541),(1513,1026935077673123997),(1514,122105197422654854925770786),(1515,100065222451254),(1516,819754099772031030),(1517,12214992950),(1518,282280555164973319511150526504),(1519,106114214731921),(1520,100617260753031),(1521,106114483224721),(1522,133603213394067),(1523,139102986313901),(1524,601707171482019217629267410998),(1526,100059182391313),(1527,12550750355),(1528,869296444452053046),(1531,1103514961828012178),(1532,873796744135131270),(1534,96218677297201),(1535,133605831172274),(1536,133605831172277),(1537,3367548648892260790728930442054176270729756678),(1538,8966135553747634798738),(1540,1040432681274695830),(1544,15369437304),(1546,11437499272096421175334),(1547,29922832695026112912244742),(1548,132504104665261),(1551,136902688047254),(1552,139102986543277),(1554,13651113095330943262770),(1556,1139547611231772898),(1557,131951059927119),(1559,102264245706810),(1560,12483428410),(1561,131951059927087),(1562,9664315439),(1563,1179695),(1565,1425454),(1566,83568118734881),(1569,134156727894235),(1570,1425487),(1571,1925199),(1572,102265051004955),(1573,1080966175620202523),(1574,864753256096997423),(1576,13577366650333306880080),(1578,1425552),(1579,1080994218401956011),(1580,12885426223),(1581,8929021365024385925136),(1582,1089970077414260850),(1584,564559297937638673671957897362),(1585,837768498281513018),(1587,1139547061408858292),(1588,864790096045736000),(1590,120409812025491),(1591,134156727574675),(1592,1139544861848199306),(1593,102816753819818),(1594,1053962723422060682),(1597,12322906976431257542726),(1598,112710680551572),(1599,111225640025577860217970735),(1600,9187505475537685807239),(1601,8929066406522781909138),(1605,1974499),(1606,1135026967093182620),(1607,139104933011692),(1608,8486321992267675230262),(1612,1310813),(1613,115460935975058),(1614,1026937277300359313),(1615,13577348635934797389872),(1616,1053963273782313164),(1617,9187564045973885362352),(1618,1139540463399272642),(1620,139104932954293),(1623,1085492869287542978),(1624,15385066493217537122333),(1625,139104597450987),(1626,12765628834750780792858),(1627,990912328639144093),(1628,8929260079450714431688),(1629,13355929156955920621615),(1632,1121502422369714342),(1633,869295344739156113),(1637,131955691233424),(1638,9298212923638247186507),(1642,128108541395138),(1643,106115221545133),(1644,8929061902373466046630),(1645,96768768655403),(1646,941344690761965702),(1647,828755250907390087),(1648,16174948399),(1649,16711688345),(1650,136903292166328),(1651,7158178969947227742342),(1652,918845935957803149),(1653,14698152093),(1654,564564738694185799157019934888),(1655,8117553796213009563823),(1656,9298276039463032750258),(1657,73146875099735434166681735),(1659,8412706206090830020753),(1660,136902151151776),(1661,13208386729564038815782),(1662,106115154485424),(1663,4929100957977402469016370397888576),(1664,599232499111769452597506064552),(1665,126457260195974),(1667,131955691249808),(1668,14462490573459618586630),(1670,9150675058121249792105),(1671,9150639029324163661929),(1673,1116991675178483832),(1676,13355924648408021327914),(1679,133606300934298),(1680,1121528811319910573),(1681,12550594707),(1682,1053945129088696492),(1683,1053945129424298158),(1684,16980476123),(1685,139104396075227),(1686,139104396075228),(1687,132504104657065),(1688,101167352135833),(1690,1139547061408899245),(1692,6899915550115562381482),(1696,8412557571359201657000),(1697,8412526040113757872262),(1698,1135041812513841332),(1699,9298249016208954138736),(1701,7121285486199667286183),(1702,247606446115881703097323814922),(1703,136902151102633),(1704,136903225057464),(1707,1121499123901964458),(1708,113643749955257346237980728),(1709,6715403041492127555638),(1710,16309248135),(1711,990912328102273181),(1714,68915893003520062491336849),(1715,133603213631658),(1717,68915671629080378624761991),(1718,9335169527059689398427),(1719,626472622319213125292392915116),(1720,9298262511619103187123),(1721,76473708765688922161709233),(1722,2028374673607142817089751238328326),(1723,120410617364555),(1725,1121528811319910569),(1726,106115221553305),(1727,106114684625049),(1728,11437499272096421175318),(1730,1135041812513587335),(1732,810742502202212376),(1733,1053941280395296874),(1734,102816082665619),(1736,98967590600782),(1737,1035927975088218151),(1738,119857236893723),(1741,8486484121854260568154),(1742,837748700830187567),(1743,810742502202146832),(1744,1035926881885814886),(1746,9150620988537844391975),(1747,136349106503727),(1749,133605361328329),(1750,13577312602188029632529),(1754,96718788444595699669393440),(1755,11806492703664571342873),(1756,873792346222944394),(1758,1292601818639646749),(1759,2040037),(1763,106114617442449),(1765,138555110088899),(1767,1121498023584800846),(1771,5903665253400680947805),(1772,19940793260981850140194676532354359330),(1776,13208337187768711438383),(1777,1914089222441812010),(1778,14351864159359312551942),(1779,8412656656597042569361),(1780,1026927378407071889),(1781,1139543762806513837),(1784,12953518237),(1786,139104932602037),(1787,136905506693301),(1788,14351864157160289263626),(1789,921139219441970303187357696050),(1790,139104933011676),(1792,12953493657),(1793,13872496542763753201720),(1796,4125806661722910743014263376384913609589063714),(1797,549957784193497929607120731413282958934050),(1798,1823994136123162642),(1799,950361788171845811),(1800,16980336800),(1801,1139536063473664160),(1802,136905573802137),(1804,13429788193594314154028),(1806,33067857343278268256500813882572209388418291269666),(1807,1010267275345448851108805279782),(1808,487304290122605574901487157182466651111458),(1809,247607957531410640065261748242),(1811,101167352037399),(1812,9335079443522135802001),(1813,16979828853),(1814,14765203601),(1816,8892357585752099651741),(1818,9150404801458388541468),(1819,12886081600),(1821,16643981359),(1822,10469367836),(1824,96718788228417418722279441),(1826,15704342575),(1828,960671696029278924051612762146),(1830,116011027546259),(1831,138548129792047),(1832,10470162460),(1834,16241524850),(1835,14942272563557865635867),(1837,9298262516566905512115),(1839,16107044911),(1841,98967590600751),(1842,8412544060560386654376),(1843,80273610948655),(1845,74053495659447466765525128),(1850,68916815340722098231640220),(1852,12482723887),(1858,111225787635561995961163824),(1860,119857237680263),(1861,6490995067489639504846907622416416),(1864,837769592356388891),(1865,139104932765880),(1866,986374640459890766),(1869,76171514069136283052466355),(1870,8154420235271450837128),(1871,133603213615258),(1873,1080992561818869838),(1874,1116992768381034553),(1875,74960116241692341310070841),(1876,810742502202245148),(1877,139104060399773),(1878,1080962878159519856),(1880,594245071879327059109264850984),(1881,1026919682966642856),(1882,106114751733807),(1883,108203104088588605979025455),(1884,16980336848),(1886,15435874351),(1890,7626800101776549144912080545464376),(1891,1139544862251368629),(1893,1080963428250927248),(1894,138548129792079),(1895,16912613500),(1896,837755302261776400),(1899,981883686357368922),(1900,139104932520117),(1901,1026923531458674856),(1903,1876015),(1904,1121502422369706153),(1906,1135039063197065294),(1908,6789212565475876470904),(1911,10552519497138366054422),(1914,106114483200145),(1917,9298212957725321977899),(1921,8486371569801828384942),(1924,1414180314800414770),(1926,1035937327380496551),(1929,1067478468093370536),(1930,136349106503759),(1931,16644178040),(1936,106115154485408),(1937,12953329711),(1940,73148720008353628869181578),(1947,1080949682677350433),(1949,1026937276293447825),(1950,8412701692593316241553),(1951,131957100691503),(1953,7158178974346951868550),(1954,15436218470),(1957,55616786528941771397922950),(1958,1010196855453372303454191026242),(1961,12953518127),(1964,128652524994639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575758 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a10ec5431735 0xdea1e1c5610b52 0x56c2db44db8c72 0x3b645828d9082b7) (w 0x183c5634519941a 0x10ec2de84a104f6 0x4843bf873b04d6 0x162c45a84eb02b6)) (q (w 0x208c2c086351162 0x17d42f588b90b1e 0x364445985190baa 0x56e4438a0d1db2) (w 0x3b646c885811949 0x14fc4588887141a 0x21c40ad82e70c32 0x4820adc0570b1a))) (q (q (w 0x9ec21dc5bd0e76 0x22d4275858f158e 0x56c3d283150b16 0x22e42ea8a0d1166) (w 0x15c2c685190bd6 0x18644b9848682b7 0x14441f88525076e 0x22cc2c788231b26)) (q (w 0x111c09087090cb2 0x163402b85d507e6 0x121e45c815b107e 0x221c243867d0c65) (w 0x2c146e744879162 0x56c34485eb072e 0x22e42758486872f 0x22cc2a78729072e)))) (q (q (q (w 0x162c45a43978b1a 0x31cc30a4397872e 0x87408644878bee 0x146675288708943) (w 0x28922b0c2570b49 0x18fc45e45af8966 0x16ee0a983c08b6f 0x1d6a25ac4b50c4d)) (q (w 0x53c3e4460f80ae 0x18e6125821c8c5f 0x105a2dfc5bf0655 0x302461d464581f2) (w 0x28ac1b64671817a 0x258c5e884e08cf3 0x1aae23d80ba8cfb 0x51a251c3ab0945))) (q (q (w 0xc641c246f381e2 0x1d9e4f5836c8df3 0x12d62b3863f0969 0x200e716895312dd) (w 0x194231cc6470c71 0xb3416882af011e 0x93c36786b306f6 0x194610e82f304a6)) (q (w 0x204a405c0570a85 0x319a407c5d50aca 0x58433e4823927e 0x20a62a187468cfb) (w 0x1d6a418c2c70a6d 0x15ec58548358dd2 0x22fe49f8c7312ba 0x87a33cc3eb0cf1))))) (q (q (q (q (w 0x5bc5eb490787d6 0x244e50584e0921b 0x245602b893d10e5 0x274248ccad510f1) (w 0xcf4023801d03d2 0x248619586b90782 0x10ae216842b0db5 0xe241c381d51d65)) (q (w 0x1d761aa875c924b 0x137220ec5d70839 0x53c533492980aa 0x1cec56485c0925b) (w 0x15c478812109d6 0x350447c8cd70b26 0xd146b3827b05aa 0x6dc47481ad11b2))) (q (q (w 0x1b8c1608420925f 0x7e450182030832 0x6b446c892f040a 0x53c3ea492f836a) (w 0x6d444f894a9263 0x3d41db8aee9273 0x19fc2f7493b87e2 0x1f5447884b31276)) (q (w 0x46c08988c70b26 0x65c05482d50dc6 0x24e407888fd11d2 0x359c0db88f9036a) (w 0x44c37140a9925e 0x1aa4126410f821e 0x90412d825d10fa 0x9360fc87d51a72)))) (q (q (q (w 0x93417081f90151 0x24e4087892f11fa 0x351c40d40a9836a 0x3cdc43e8c6f11f6) (w 0xc2418382c10616 0x1da43ea88fd05ce 0x1b8c08c88c70966 0x2a46a08ead130e)) (q (w 0x23f40d688d9113e 0x24e408787d5125e 0x43e17180a9836a 0x16544a5811b145d) (w 0x3c0038a41113e 0x35b40c1424d8152 0x8841a483fd1d12 0x164c75681670b06))) (q (q (w 0xe14186838918ce 0x1b8c52080810bde 0xa4c14e8c61049a 0x2b7c44f88d90152) (w 0x1cec2cf41838152 0x2da2126cd730242 0xa4c59e4309880a 0x15c090873b0b3e)) (q (w 0x29042c985950306 0x8fa2cfc27b0152 0x164c2cf81f9049a 0x9ec0548a410b2a) (w 0x9360c180570526 0x15c0a98bfd0439 0x1ec4173818310fa 0xc4c75681f9062a)))))) (q (q (q (q (q (w 0x2a4149810f049a 0x4ca054c0a905ca 0xb6444f823f0406 0x3ab40ea80a905ae) (w 0x60e1018c72821f 0x43c0c1813318e5 0x2a416b82d9113e 0x43c0fc8344821f)) (q (w 0xf02087c0a905ae 0x318402b887d029e 0x227c5cb87d5047e 0xd24078834511b2) (w 0x35406b86e28307 0x15c195424d8152 0x80c007818285b3 0xa4c12680a9017a))) (q (q (w 0xd12087c10f05be 0x2a416d824d0406 0x243c43940a9821e 0x60e3b38558821f) (w 0x93643482f110a5 0x167e3e58af10f81 0x43e42d810f1229 0x43c2cf80f90355)) (q (w 0xbcc19586cf1322 0x6ae7008e74821f 0x167e463810910c9 0xefa3b3cab705e5) (w 0x92c11a43bf850e 0x243e6de86449037 0xa1c2498967080d 0x24be31f875a922b)))) (q (q (q (w 0xe441ca85531131 0x189c23685e49273 0x150c3a983550eba 0xcec1a7864e8bcb) (w 0x39223aec1451bf2 0x1d741e082911bca 0x15c179865f04fa 0x1dc03d827d86e6)) (q (w 0xdf41bf835105da 0xdcc02b85430d8a 0x23e41b288fe8ebb 0xef249dc63f0c7a) (w 0x1c445c493d879a 0x250e061803c927f 0x138a4a6c16109c1 0x24924b2c4d102c2))) (q (q (w 0x3a6a15cc3870572 0x152e30c854b0756 0x5fa21dc4eb0875 0x1f7a4b3c29d00a2) (w 0x1f7e3fb859500fa 0x20ba209c41319d1 0x3082417c0a91cbe 0x35c4b344cd899a)) (q (w 0x5247a5812492cf 0x9ac2d580570782 0x13c089809d0452 0x7f44a0863101e2) (w 0x26e400381890b02 0x2745068948813b 0x26e44b380bd0526 0x14fc54d409d85ae))))) (q (q (q (q (w 0x186400986151a8a 0xa7c149809d0a72 0x252a04ec96705ae 0x259c00980070236) (w 0x14e623a846084d7 0x186429c859519a9 0xb5c14f826b0c2a 0x30ec14e89670026)) (q (w 0x14fe069812484d7 0x26e44b389410226 0x252616b8149070e 0x17d430c81df0135) (w 0x26e0a481250c2a 0x4f41a4841f18ad 0x2e6426881130c6a 0x259c14989490136))) (q (q (w 0xb5c0a48387013a 0x17402d84e68137 0x44c5e8813d00c6 0x39ac30a405d8026) (w 0x15140ef805d024a 0x14fa031c1491372 0x18c2a5853b00ba 0x259c14f809b0c32)) (q (w 0x5241c3809d1372 0x81c24f405d85ae 0x26e0fe822880c7 0x22f44388807163d) (w 0x22b20efc07d116e 0x22f407c8ea30956 0x8a60a3807d0f92 0x1f2445e876310e1)))) (q (q (q (w 0x19cc362807d116e 0x77e05e81df0452 0x1f4114cc4d116d 0x77e30a8d4503be) (w 0xe146b2805b09b9 0xebc72d89b9013a 0xb5c14f86151ae2 0x2740ef826a875f)) (q (w 0x259c30a8e5b00ba 0x15c16b829f0526 0x44c35f405d875e 0x35c472d805d08fa) (w 0x1764b382d70c2a 0x2741038abf18ad 0x77e4b3805d0c6a 0x46c29c8ce51585))) (q (q (w 0x18d42fa81df0692 0x4c14e829f0c66 0x17416b89b912ce 0x14ec031859683bf) (w 0x25bc30a86190c5a 0xa7c02e81df09a2 0x26e404e89670026 0x176135822b05ae)) (q (w 0x18041888c111cc9 0x73406e8cd8813b 0xb8413d847e81bb 0xf4c3a841df817a) (w 0x5bc131838a84d7 0xf2c1e785a0875f 0x335c0d68d4087a7 0x3ba220fc2e305c2))))))) (q (q (q (q (q (q (w 0x18540d682bd19ae 0xc4430082e305c2 0xc4466b447d8102 0x8ec67e449f8102) (w 0x8ee24f81ad1b22 0xc444dc871f18c1 0x20466080a5110e 0x204188823b070a)) (q (w 0x17ac21b423b88fa 0x127e0b389a688fb 0x269a11dc23b18a9 0x20411d84ab82de) (w 0x3ab43218d128477 0x330c7908be30a7f 0x8ec255862d82de 0x1afe0d68c548957))) (q (q (w 0x7641c2471f8956 0x62c38f8cd91566 0x16dc45b41d9861a 0x289c11d81d90b6f) (w 0xd5c78441d98476 0x1c7e4e986b91bf6 0x31523a8ca270475 0x2b9c6c844ab8956)) (q (w 0x12ac2c9831119ae 0x8ec2db875103b2 0x8ee31e8da683b3 0x5bc11d44ab9c9e) (w 0x205a4a4c16f1c9e 0x24024a5cd130c7a 0x3c846c8493b9276 0x37c4b0c9611336)))) (q (q (q (w 0x18f445d40df83b2 0xf024b9c08112d3 0x163c06f41df83be 0x3b842a540df83b2) (w 0x7661888afb1e06 0x6b40da8d4b1a85 0x335c20f805d05be 0x1d4420fc3111372)) (q (w 0x12f408f454b81be 0x18d45758acf1307 0x7f60fe82211046 0x208e6d386431865) (w 0x33044c3c05d05c5 0x152c62a49938622 0x152e3a889a702de 0x350c2c5898d1a4d))) (q (q (w 0x264c6908d6b1af6 0x152c06f83111372 0xd1c16e811e8ea3 0x34bc4b880631a82) (w 0x30646958d2d0af6 0x1d4411d808085bb 0x59c16e816f1c9e 0x152c2c68c3b01be)) (q (w 0x22f43a889728477 0x34bc4b8855e85bb 0x37c60c823b05ba 0x8ee2a5898d0a96) (w 0x364216ec58f0a95 0xc34183854b1bd6 0x2524040423b8476 0x1d4416e8c3b0476))))) (q (q (q (q (w 0x349211dc54b12c2 0x6cc1a28f0303fa 0x163c6458d2719e2 0x8ec14f858b0b1a) (w 0x37e06f854b0ea2 0xbe018802f1481 0x5f40c0839b14ad 0x7f66b38d230063)) (q (w 0x2bf43a2851f1215 0x2469182e515d6 0x1c416423b853e 0x1d1428f8a2d1e1a) (w 0xb9417081cf073a 0xbc24441cf853e 0xbc094817a805f 0x295c1cd82e50476))) (q (q (w 0x1e92017c29f039e 0x37c02b88710b76 0x33c57580f1017a 0xbe017812903fa) (w 0x21ec43c843b10fd 0xdc044417b80ae 0x73e0c78bb6806f 0x25fa16ecc570b0a)) (q (w 0xb7a170c3ab0bea 0x28141da42df930e 0xc3618982de860f 0x1144531439d8362) (w 0x152e2838f128877 0x1aa43e1814d0ef5 0x15ee2f585ca8abf 0x15a1cbc5ab072d)))) (q (q (q (w 0x18b402b45858d46 0x172e00489228b77 0x36d2316c641173d 0x1af402b46a38c8e) (w 0x10f621e80568d53 0xb820fec12903f9 0x191c3b142e18766 0x29e00780a68d7b)) (q (w 0x2a6a260c3b30981 0x36fc598475180a2 0x20b60288cd48ec7 0x1882485c9711949) (w 0xeac37346218756 0x248e0ba89dc8dcf 0x128a45fc18f117d 0x18fc2ae44a387ba))) (q (q (w 0x177e32185de8abb 0x2efa38dc6470e35 0x15c4cc49499b7e 0x17e6df805e92c3) (w 0x1523fcc1750ff1 0x2e64031405580a2 0x148e2c3852280c7 0xdf2087c057021d)) (q (w 0x17ba2c3c37300ae 0xe9c17046a98d52 0x170e02b85c285c3 0x1b9a310c3b30c41) (w 0x18f420e43a7874e 0x148e3008522883b 0xd3231ec4bd1d11 0x7c353434d8236)))))) (q (q (q (q (q (w 0x59c27046e7808a 0x1e3c321878a92e7 0x16ea4c3c57d12ff 0x1c461d89870b1e) (w 0x367a2ddc0df00fa 0x16ec040498780e2 0x16ee4b88eda8103 0x26363ec86430fa9)) (q (w 0x264e432864310d1 0x62c040831101b9 0x26660d68c3a81bb 0x336204ec09d0101) (w 0x20467e83110d12 0x37c66b8c44933f 0x267a4d8c0810622 0x1afe06e816f0d7e))) (q (q (w 0x5bc35f8b57130d 0x26c4040831101be 0x2044d380df0b8a 0x2d5c2dd46bf8c7e) (w 0x17141c289b1039a 0x18fc35f82df134e 0x1716040831101be 0xa5e04089a7052e)) (q (w 0x1afe3ed863f0fa9 0x2024cfced90101 0x1c406f49a7934e 0x3dc1af81de9363) (w 0xc444d8876f0f22 0x269c0a4816f02ce 0x37c6178081052e 0x315214bc9a702de)))) (q (q (q (w 0xc4414b82df036e 0x6de4d3816f0102 0xa5c040841f03b1 0x2bec04041b7836e) (w 0x27466b8d0083b3 0xc4434480dd1db2 0x18f431a42978102 0x335c11283491516)) (q (w 0x7342fb809d1d66 0x76414b82df0c2a 0x127c18886011822 0x18620e6c081036e) (w 0x20418882df0a36 0x311406f41cd839a 0x335c4cf809c81bf 0xc440e680dd01be))) (q (q (w 0x20457d81b70102 0x3760b78b7e813b 0x315206fc58f0139 0x27418880df01ba) (w 0x30c42040818102 0x88c2c4409d8f4e 0x1e7417f886881bb 0x22b4084885881bf)) (q (w 0x7360848906836f 0x76622e82a30ba5 0x39e445684f71179 0x3334466429780fa) (w 0x93612688368623 0x232c20fc2f10c59 0x1f041b4886a893f 0x1a14388451b9342))))) (q (q (q (q (w 0x61e50281868b13 0x174a2fbc3f71711 0x129c5fc80a30302 0x116455583f7090a) (w 0x83c491463d86b2 0xcec19c804b0d0b 0x241e04082d88097 0x1852043c287010d)) (q (w 0x1abc37d4315862a 0x1abe0068013002e 0x1f3c0a78dc710ed 0x21bc79d499f89a2) (w 0x267c264814f1b8e 0x269e3e38f3a9343 0x267c26484d11342 0x367c0a68ea8933f))) (q (q (w 0x157c4be867b1c02 0x3154268899f14ee 0x26867918056933f 0x25bc4d8c3d716e1) (w 0x323c264819100a2 0x26f65f384bd044a 0xcac3e18cb110e1 0x21ea4dfc057043a)) (q (w 0x12824e0c057043a 0x21ca250c59300ae 0x27024e2c057043a 0x134425784a1137e) (w 0x5241c084bd138a 0x25bc1ea82e709ca 0x26f40288b710c32 0x8940c88241191e)))) (q (q (q (w 0xe065f384bd0992 0xcc0c7822518ce 0x3142250cbe7097a 0xafc07349bd8ace) (w 0x4243e049bf81da 0x1f1c4b749c181f2 0x216a4e2c4d10f9e 0x6524e0cd951382)) (q (w 0xe0451c419597be 0x272e040818f0712 0x294229dc53b12dd 0xd4c43849d18bd6) (w 0x7b427949d98f92 0x19645938d8093bb 0x1ac42b149df8cee 0x278e0408a388d63))) (q (q (w 0x27963d382ef10e5 0x3ea4f6ce911081 0x36b43c649d193a2 0x9e24f7c87f11f2) (w 0xffc3e8427982de 0x154a4fac7d50fb2 0x21ec1f5836d13d6 0x15824fbc05710e6)) (q (w 0x14e4242442f885e 0xd1402e8bef0c66 0x1f722b0c6350442 0x15844ba811b030e) (w 0xd245f784cd0322 0xf020c3c6350442 0x17ec04080bd00ae 0x63c0c384e10292)))))))) (q (q (q (q (q (q (q (w 0x8841a480f10c66 0x18c79441878c6a 0x12f4266857f03fe 0xe0404d4063830e) (w 0x7e41a4811f009e 0x63c63385971b1a 0x18c0c384bd09a2 0x8fc16d8484809f)) (q (w 0x2fbc23083450b2e 0x13c11282210992 0x13e0c384bd00c6 0x221c031cbaf12dd) (w 0x208204dc4bd0322 0x165404d806300fa 0x61c25e8191009e 0x25bc51d8ca2809f))) (q (q (w 0x16041c080510992 0x6440c3804f1a6a 0x18d42688982809f 0x4a4575823b0442) (w 0x1f0a027c04f1ace 0xbd417f87bf0102 0x26e61e887080c7 0x154a031c0630f25)) (q (w 0x14420c3c4010812 0x1212112c1cb0386 0x8b430a423b88a6 0x218c2758860845b) (w 0xe06648884885b7 0x2d1a200c1ed1269 0x254c50544cd928a 0x1dec33e87648ac3)))) (q (q (q (w 0x19f22c0c87710de 0x165e3b6877d0f0a 0x16062c0815302aa 0x23ba2fdc109043d) (w 0xda43e847658ace 0x3a14479478591de 0x1f7647588ff1202 0x20860c883b100d1)) (q (w 0x183c32e86f30691 0x18b448889168c1f 0x24460048cf28de7 0x44c09b8b951abd) (w 0x262c23b8b8d08c2 0x3b407581b1090a 0x10842c78029037a 0x34c414f80d305c6))) (q (q (w 0x2c605888768053 0x44e3f5814f0df5 0xbe417e8605046d 0x2040d487be826f) (w 0x1f0428d835d0f86 0x6a630e87b90f9a 0x14cc5e182af1c15 0x175c32186091ab2)) (q (w 0xcb41b741b18ae6 0x6c409b82b30352 0x15c436d86d70d82 0x1cac3a9873b0ae6) (w 0x150c0908427083a 0x190c3e287b90f9a 0x110209bc5d70aba 0x111c22487cb141e))))) (q (q (q (q (w 0x118c38184ed07e6 0xacc2b98bc30cae 0x1f1c3e78427083a 0x190c3e287b90f9a) (w 0x72c2eb855d0fa6 0xffc321860b0c0e 0x16644fa88290bae 0x6a63ec85d70c86)) (q (w 0x9041ba8d7d0f85 0x1e4c30485a705ce 0x190c247853107a2 0x9041c187c28363) (w 0x35642d38dad05ce 0x193c34184ed0a4e 0x10a43b78b6b0f92 0x1f3c2728c8d1e7a))) (q (q (w 0x190c3dc87cd0f8e 0x1bc2c987bc8397 0xabc0e5816b0ede 0x11943c985bf07e6) (w 0x6c409b8463091a 0x107439587470ae6 0x1f4c0d48543084e 0x175c30e86430aba)) (q (w 0x16543e841378fb2 0x1ef433586231026 0x1dbc3e1806f04ae 0x1cac0a4816b02da) (w 0x326432185430e8e 0x6a63ec85d7026e 0x1f220d8c16f1ca1 0x1b8436d84030776)))) (q (q (q (w 0x1f0c2778bc9104e 0x1ee43e682c50362 0x1d6c37486c50f8a 0x1d1c6ac848f091a) (w 0x5242eb86430a86 0x1e4c26e842909c2 0x18c12a8137095e 0x1ef20d8c7d90352)) (q (w 0x2043e18e8b0b2a 0x13840a481b10f7e 0x6a40318d590fa2 0x16642a186c50e8e) (w 0x1f642eb861d0c86 0x183209bc137095e 0x20ec49041a99c9a 0x5d404782c91086))) (q (q (w 0x11fc1e08251055a 0xd543b084db09e6 0x95c43d41b18c82 0x114c3a841cb8f12) (w 0x126c3a842378756 0xd7632d876c85c7 0xdbe41387430bc9 0xe0e0a3806d1bc9)) (q (w 0x232a1ddc1651bd1 0x25c45d83d1839a 0xab40e3828f17fe 0xdf41bd81e904f6) (w 0x2644362833d0676 0x237c33a86730d72 0x220402b82c511fe 0xa3e47a80810e52)))))) (q (q (q (q (q (w 0x1bdc223845907a1 0x15c45d86cd090a 0x2f447a80811102 0xa3e2da828f028e) (w 0xa0414581c71241 0x23fc23f866b09b6 0x237c4528811051e 0x23d4040888100ae)) (q (w 0x22ec1dd8f14851f 0x238445383530fb2 0x2bd21e8c0811102 0x232c22c8a4d1312) (w 0x3c407b81090fb2 0x100c1e8828e8807 0x379c271428f8e52 0x95c26743d189a2))) (q (q (w 0x37a4272878d0852 0x21fa201c8a311ba 0x11060b381650e92 0x244a224ccf91249) (w 0x76c042447792c6 0x131c6af448d8716 0x91417d821c891f 0xf04048821e85f7)) (q (w 0x40e3ad86f70206 0x15da24dc5930c95 0x16431a44098812 0xf0419882ce80b3) (w 0x13b617986b30186 0x1c447f8c5b0da5 0x15c2e286470c86 0x163c1e088f91172)))) (q (q (q (w 0x80c05e831701e2 0x2c8c32545318c96 0x19143d945318a62 0x28c673864a8a67) (w 0x28e45185310dba 0x14c645086e7028d 0x5bc5be8be30109 0xdcc325878d18b6)) (q (w 0x28c0038027127e 0x31c44b38bf6804f 0x2400383470692 0x15c05e83c101e2) (w 0xc5c24d80a3004e 0x213406787b2810b 0x100a2b8c2f105fe 0x114457f440382c2))) (q (q (w 0x23242118c75137a 0x150c39586790aae 0x23cc48085671172 0x108c0f183488847) (w 0x3c416c871d000e 0x2f401380570782 0x21418b849b0146 0x108e325858f11f2)) (q (w 0xa84413846b0855 0x2f242b8852307d2 0x108c47f87dd1a1a 0x165447c88b90ace) (w 0x1cac04289010b1e 0x15c43f85430d8a 0x126c47980a3004e 0x192c46d88a1101a))))) (q (q (q (q (w 0x16543254027862e 0x237422083d0810b 0x13c0e740a39146 0x6b418642a183f2) (w 0xd145398d41167a 0x228c3b441ad8832 0x1d3459e430d8c96 0x6b4101830d0582)) (q (w 0x166420c864b11ba 0x30c29882ce835b 0xa840d6884d0ca2 0x26941a98361004e) (w 0x200c05187b30fae 0x95c32c865d0f1a 0x126c10e81210eb6 0x228c46e88db101a))) (q (q (w 0x136a013c6470c96 0x209c58684b5056a 0x6b633088f88147 0x18645ab854518b9) (w 0x25bc5e88732861b 0x1d52211c8a311ba 0x13840b087d706d2 0x87417787b30846)) (q (w 0xc5c1b980570cd6 0x133c48589008883 0x110443f826511f2 0x192c45182410b62) (w 0x23e2220c42911e6 0x17f41c445318b1e 0xbb439844418882 0x136c231856f05e2)))) (q (q (q (w 0xed45e586290c56 0x138452184af0846 0x228c46e88db101a 0x1b1443f88f3062e) (w 0x110402b85430ea6 0x108c70989008847 0x219a211c8a311ba 0xbbc249829116c6)) (q (w 0x1f5c3d980c3082e 0xbcc499816502d6 0x15c43f84231caa 0x5b429944238882) (w 0x19743a9827510fe 0x24ec464892f0a86 0x25bc50587d71202 0x139426e8bd3095e))) (q (q (w 0x108c47988a311ba 0x1f5a211c66111f2 0x9c4808a650776 0x254c3d982ef09b6) (w 0x108c18b88a311ba 0x1f5a220c5430d8a 0x2532201c3690806 0xa84186453389a2)) (q (w 0x100c4808533134a 0xb9c17788ff0f66 0x95c335821d064a 0xc5c32584410f1a) (w 0x6b60d6842311e6 0x21fc21183431ca9 0x5b427241ad835a 0x100e21f8e54861b))))))) (q (q (q (q (q (q (w 0x19d44c88a711171 0x12bc26e44418c8a 0x59c3eb88f30882 0x2322186c30d0f66) (w 0x15c272830d1d72 0x6b421184031276 0x354448541ad8936 0x8742d282e70aca)) (q (w 0x10a443f83171146 0x20402b85430e56 0x3272186c1ad109a 0xc3412b878d0d8e) (w 0x21fc04288a311ba 0x16640d6884d0102 0x9e01384da861b 0x27bc40187b305fe))) (q (q (w 0x166418688ff1a1a 0x21fc18b88a311ba 0x20402b85430e56 0x21445c81ad109a) (w 0xc3431d88f8861b 0xc5c013430d9172 0x2134040887f00ae 0x200c3d94027835a)) (q (w 0x237429382ff13de 0x21fc04288eb1146 0x22e40d6884d0102 0x12f44d844038b32) (w 0x3a4c26e861912de 0x9c173840311fe 0x1cac18688a311ba 0x213404080570a86)))) (q (q (q (w 0x9e3258531035a 0x23cc3ee85670e5d 0x192c10e82e70b26 0x9c480887f062e) (w 0x198447c85430e56 0x21340408057010a 0x9d43eb430d835a 0x137427284af02ca)) (q (w 0x150c3a980271202 0xc3412b878d00ae 0x20443f866111f2 0x164c47981ad109a) (w 0x12dc13a44038c96 0x29a429487d70db6 0x10a464e83e908c6 0x1e3447980a30806))) (q (q (w 0xc3412b82530b26 0x198447c85430ea6 0x15c43f80271202 0x23ac0d6884d0102) (w 0x228c3258317010a 0x203445088db11ba 0x2160408c58804f 0x17020d6c3e30669)) (q (w 0x192436882830896 0x15e45b487230e4a 0x8410c81c90b3a 0x33ec26f83cf0092) (w 0xcac4e9836d124e 0x9d62758183080a 0x1e62070c08101c1 0x1e942ca828380fa))))) (q (q (q (q (w 0x9c22c8976861b 0x100e1dd876c862f 0x12d2202c35f084d 0xc3c3d244238bae) (w 0x1384225c16f0883 0x32bc22982e288c7 0x5bc187449b89ba 0x14c641a8c7a896f)) (q (w 0xa0a2a2c4bd0065 0x265a2abc7a50b1e 0x282a29dcdfd0a76 0x38ac3c945719b56) (w 0x155c3d8892d1ab2 0x1e4a2b9c79f00ae 0x77c2bbc3bb01ee 0x1eac1be82570eda))) (q (q (w 0x15c2ab87b10f46 0x134454b45798f3e 0xd4c1ba87930b4e 0xb9c2a485790b63) (w 0x1ec43da85270ae6 0x15ce3cf80570aae 0x15c2ab85b10f61 0x15dc29045b18f3e)) (q (w 0x15e412b879b0eda 0x186429285b106fa 0x1ec43d187ab05ce 0x1cac362879f0aae) (w 0x100a1bec0570a86 0x24b410e879304ae 0x155c3d887a30f56 0x19c22bbc79f00ae)))) (q (q (q (w 0xeec3b6838300de 0x149c3c9864f0f5a 0x15e42d8835306a2 0x1ed42a482f905fa) (w 0x1e542bb82e706fa 0x1e8c3d587a90f42 0x1b143cf85570f62 0xbcc49985430e56)) (q (w 0x1344270437d80ae 0x16c60a481250aef 0x1d821bec02706fa 0x1e6a2e2c25702aa) (w 0x3dc17385210af2 0xeec3c98125125a 0x150c36285c50eda 0x1eac1be87b706aa))) (q (q (w 0x15c2ab87b10f46 0x169a1bec0270f3e 0x1e721bbc60906ee 0x554201437d86fa) (w 0x1e7c3d187ab024a 0x100c2b9879c8807 0x1eb43a3872b0d8a 0x2d443164573861a)) (q (w 0x32741ae457986aa 0x37f426e87b70852 0x1ec43d187ab0c42 0xdf43ce879f0aae) (w 0x3d321aec30d0806 0x2f2421684b5104e 0x1d844de8ba506aa 0x1ed42b985270f6e)))))) (q (q (q (q (q (w 0x1ea43d0879506ba 0x1ec4201879d0f3e 0x1b1418687ad0aae 0xd7640587a50e56) (w 0x93c03b89230679 0xd545e48b9d0d72 0x1edc2e882d90ec2 0x1e7c3d487b50ae6)) (q (w 0x1b142ab87b10806 0x1e9c084880b0f4a 0xdf41ae87af0c7a 0xc3a1aec79d0f46) (w 0x188426e830f993a 0x155c3d187ab06ba 0xd763d2830d06fa 0x4bc58a84711bb1))) (q (q (w 0x2ea4316862901ee 0x12fc3db87930a36 0x15401983c9097a 0x19bc3a9835d095e) (w 0x100c186880b0d8a 0x1e543ce837d0b6a 0x1ec43d587a90f42 0x4be3cf80570aae)) (q (w 0x1a8c186c9c70f5d 0x19cc4c086c51402 0x2f409281470cea 0x155c3d88a49097e) (w 0x1edc01984af0f3e 0x165428e879886bb 0x1e8c3d580fd024a 0xdf63cf85570f62)))) (q (q (q (w 0x12043b183d700bd 0x109c07a87b5088e 0x15c2ab87a706fa 0xd7401387b7095e) (w 0x2f41738c1e81eb 0x109c1e084db0f6a 0x494013879f00ae 0xd7407a84bf1416)) (q (w 0x1edc25787a30f56 0x28042c987ae81eb 0xb6428e89811876 0x155c3d884bf024a) (w 0xd763db84af0f3e 0xf5c2138a3d0f69 0x1e4c5e884cb16e2 0x9c1ae87a701f2))) (q (q (w 0x1edc25787a30f56 0x12fc019435d81ea 0xa7c1a6879686fb 0x29a1a6cd5d1626) (w 0xd3464d81dd168e 0x29243d2807d1876 0x1e4c07c87a708b2 0xd741be80f1025e)) (q (w 0xdf43c940a781ea 0x1edc3cf80a706d2 0x4be275873681eb 0x4bc3d785930505) (w 0x1eb43d282d90e3a 0x1e9c07a802701fa 0x29c1b48793097e 0x1ec43d187ab0f6e))))) (q (q (q (q (w 0x1352053c79f0aae 0x1d6c1e0801d0dee 0x1ea43ca80270f4a 0xf242d884af00ae) (w 0x3e43d587a312de 0x13443c984bd0f4e 0x29c25e8033014e 0x165459b82e2814f)) (q (w 0x32743d2807d1876 0x29c26e87a30f56 0x27cc12b875e81eb 0x3d426e876d0852) (w 0x1ec4053879f00ae 0x133c18640f58aae 0x1e9a141c25700de 0x164c3d785e70876))) (q (q (w 0x1e943c986bd1876 0x1db41dd8c9d0872 0x1eac17986cf0506 0x1ec43cf80570f46) (w 0x10a407a87b70aae 0x29c270814909ba 0x149c2c887ac814f 0x190c26785a70f5e)) (q (w 0x1edc2a1872b0fe2 0x1384272896f0852 0x1e8c3d5816f0686 0x29c2ab87b10c86) (w 0x16ea07ac7b50882 0x112405c89cb090e 0x3d405387ab0896 0xc3622580a68507)))) (q (q (q (w 0x36221a6c5710065 0xe1c02d831917c6 0x139452180b9069a 0x155c3d187ab061a) (w 0x118c14180f5014e 0x12dc27040b9814e 0x1e8c3d580f5869a 0x29a141c7a5014e)) (q (w 0x1c04222430d88c6 0x14821aec41500b6 0x1edc31f835f01fe 0x282c4b787930f4e) (w 0xc341ae83430776 0x1e8c3d58283004e 0x1e7405380810f36 0xa0e2ab87b10172))) (q (q (w 0x1e9414184b709c9 0x1dd43944283814e 0x14ec2f589d1045a 0x1eda116cdf70102) (w 0x282c4b787a7010e 0x29a40b7879309c2 0x1e8c3d583ab1996 0x29c040879b0aae)) (q (w 0xa0c3da80b90f3a 0x1e8c3d58027061e 0x1eac3d280f50f4a 0x1392043c0a70f46) (w 0x21e05380870896 0x9a07acc29004d 0x35bc20c428397fe 0x25fc0388a26861b))))))))) (q (q (q (q (q (q (q (q (w 0xdf65e28c3a861f 0x2b9c5db85451bf9 0x32746ce43c98102 0x138442f88570992) (w 0x39140f684e510b2 0x75425085ba8807 0xe1c1c483230536 0x15c0408403068a)) (q (w 0x6344a5432383c6 0x25a445e44038326 0x10b62c68054882b 0x100c21644399b7e) (w 0x266c27089630872 0x1aa2201c32300ae 0xd3402d838717c6 0x139452184e11b7e))) (q (q (w 0x16e2f7805700a2 0x204428863f1095 0x100c02d442d80ae 0x18fc471405b8646) (w 0x190c427432391ae 0x100e02b80811096 0xfa05cc16d0171 0x120c0758ae50056)) (q (w 0x16e4d0805a807f 0x208a21dc0c3010d 0xf24116444182de 0x17ac64786630a96) (w 0x18fc474422d863e 0x1f42db43c991de 0x105603e84148897 0xe22231c4bd094d)))) (q (q (q (w 0x1ca238c0570b0a 0x163409c80738b1a 0x15c23882730102 0x121c0d08bec890f) (w 0x163423882730272 0x3b5a09cc0570102 0x10f467c8d911a32 0x1c741b284eb00ae)) (q (w 0x1e1a11ac2350d2e 0x4e4722823500e6 0x1614134826f0b1a 0x15c23882730482) (w 0x174c013405b80b6 0x11c413984aa80e7 0x25ba02dc05b00ae 0x16c443805707f2))) (q (q (w 0x199402b405b9162 0xca202dc05b19c2 0x2041c4838502da 0x1f402d413980ae) (w 0x8d625e897480b7 0xd1c30681a91429 0x9a613388228353 0x15c0c781890272)) (q (w 0x9e41c2413980b6 0x15c29f82c1070e 0x15c136882284df 0x9e4220838884f3) (w 0x17bc09c841904de 0x4e602d822b00ae 0xe2a137ceb500ad 0x15c18f826f1e46))))) (q (q (q (q (w 0x2b9c731426f8272 0x112c137813900b6 0x2f8c61b405b80b6 0x16c02b8f2300ae) (w 0x139471484e080b7 0x64429f413982de 0x3b1a137c193031a 0x64435642798be6)) (q (w 0x21aa18fc193031a 0x1d421b2c8650c7e 0x28f21c5c39b0746 0xe9c02a834d07b6) (w 0xc7c2c884e109ca 0x30da1d3c05100b6 0x1441d380570272 0x16c2c583a712e2))) (q (q (w 0x16f43ab8492874f 0xa1c28084fb07f3 0x15c79183a6887b 0x2bc2268098874f) (w 0x26607b80bf0516 0x2be1ab82810675 0x15a1abc3a70829 0x52c4bc4415870a)) (q (w 0x13440618109131a 0x293c319840314da 0x105417382c11966 0x162c4c942c180b6) (w 0x5241528402882b 0xe2445f82e701e2 0xb0420a838512ba 0xa9602b805b0456)))) (q (q (q (w 0x162c160c6430f61 0xe9c02d82a50f6a 0x10562c5805a854b 0x63c2648ced09c9) (w 0x1054765816f0326 0x15c1ab82a50456 0x1054765816f09c2 0x15c1ab82a50456)) (q (w 0x229c321889e854b 0xa961d38415054a 0x229c321840f113d 0x16441cf43578a9e) (w 0x16c15284030342 0xe12152c3a7082a 0xa94194853f04d2 0x162c02b8081074e))) (q (q (w 0xb043da426980b6 0x62c4f18056854b 0x15c22083a704d2 0x9a602d858b074e) (w 0x9bc2f788031045 0x105402d835704d2 0x16e02b826919c6 0xc3a134c9b91039)) (q (w 0x30ec1c4816f0b1e 0x15f2137c05700b6 0x29cc21b42c180b6 0x97c29f85930472) (w 0x30ec137825b04ca 0xfe2187c05700b6 0x1754013828709d6 0x10dc5148279131a)))))) (q (q (q (q (q (w 0x16542c9839f0366 0x14fc70082a50806 0xc3c4c9825b04be 0x16c61d826f04ca) (w 0x7c60b426f80ae 0x26432b87430e3e 0xd6c0578601087a 0xcfc0f8817513ce)) (q (w 0x70c07c86750d72 0x19dc32c82d31b02 0x49c248832d0786 0x1ea41824099850e) (w 0xd6c0ba81c30132 0xcfc0578d8105a6 0x19dc35c865913ce 0x15c1b983c30cea))) (q (q (w 0x29dc07c84910c02 0x266143832d024e 0x2646fa85bb18c5 0x98c12d8d4f0c3a) (w 0x10ec2d5847d004e 0x16c61d826f19c6 0x13444b9409980ae 0x353c6fa8ea901f3)) (q (w 0x15c02d8c3b04de 0x16c61d825b0132 0x2b9c5ec409980ae 0x16ac12d8d4f0102) (w 0x15c02d8c3b04de 0x2645738d8a824f 0x30ec12d8d4f024e 0x9bc02b85ab00b6)))) (q (q (q (w 0x16ac4b8822c8133 0x49e02b826f0632 0x10ec2d489df1861 0x9c0b781490642) (w 0x2041c281270d1e 0x2641c4816704de 0x2f6c02b805b1876 0x20404c838902de)) (q (w 0x277c249409980ae 0x1f2c04e885b0f4e 0x27602b80811082 0x116c06c802d047d) (w 0x13741da8cef129e 0xb8431a85830442 0x9c04e8235097a 0x20412d81270d1e))) (q (q (w 0x25c41378ce30132 0x15c02d8c3b0366 0x12f450b84a8805b 0x3b5c2fa811d01b2) (w 0x16ec20c8011002a 0x353c040802d1902 0x2b9c4b88ce30132 0x30ec0d9826f0b56)) (q (w 0x273a016c05700b6 0x19d4231828713a6 0x124c2ea811d004e 0x4400a80fb1dae) (w 0x2f647548c630832 0xb466b85bb1b12 0x2044b88ae70366 0x338c04c85ab1a9e))))) (q (q (q (q (w 0x15c02d8c3b04de 0x4402d89c68023 0x30ec2c785ee8023 0x15a016c01100b6) (w 0x5bc37a40998712 0xb0402b8099013b 0x1ac421640998022 0x37c207dc0110582)) (q (w 0xb04008825b0d52 0x16c61d80570132 0x49e02d83f4823b 0x96c3568df70059) (w 0x26412f82c10022 0x70e02d8c3b00ae 0x37ec275859311ed 0x279c1ad86570e86))) (q (q (w 0x5cc0ce86b913a6 0x3dc07d89150cea 0xb430082870ac6 0x1afc35682ab0646) (w 0x70c01383c9023a 0x26412d812704be 0x267402b805b1876 0x44160842d0876)) (q (w 0x3ec6ab836481f7 0x1ab4354802d19c6 0x26412f801104b6 0xb0402d8c3b00ae) (w 0xc7c04e844880b7 0x4402b802d00b6 0xb617980118582 0x10ea02bcbf90909)))) (q (q (q (w 0x16e45388e10cfa 0x220c43d842310f9 0x564498866a8133 0x276008886510fa) (w 0x3ee79e80331c59 0x18bc438411d80a2 0x70e71e8c3a824f 0x1f520f8c0111055)) (q (w 0x1ec4463884b121e 0x54c3b6422191fa 0x171442d422d82aa 0x4de09b87d484b7) (w 0xcea137cd0f11e1 0x21f213cc10906aa 0x2b5443042a59232 0xba402542c190ca))) (q (q (w 0x16ea179c1c7050e 0x39e461b826704da 0xa1c1198766860b 0x33e2187c011077e) (w 0x9a18fcc3702de 0x16d4154432388b2 0xa6e14d80268553 0x9a194c5cd004d)) (q (w 0x441bf433f8b9e 0xd6e008837886af 0x1182153c5b5054d 0x17ac01343658b6a) (w 0xde6008860686e7 0x9a1bfc0110c11 0x115c013439f88a6 0xefe22e8026874f))))))) (q (q (q (q (q (q (w 0x16921e4c5c7004d 0x442d043f98022 0x103e00885a28807 0x18a220ac0110c4d) (w 0xa7c013442d8022 0x10de2f68026853f 0xdea151c2a3004d 0x442d3437b8022)) (q (w 0x11065038026887b 0x9a224c5b51479 0x2bd4013444b949a 0xa460088290889b) (w 0x9a229cae1004d 0x16d45b844579482 0x11765ba802688b3 0x482230c0110a85))) (q (q (w 0x4419541218022 0x11c6008875a8657 0x9a1b6c01106d9 0x2a74013447d9496) (w 0xf0600883c0890f 0x9a1efc01107bd 0x16d45de4493920a 0x12ae2da8baa8943)) (q (w 0x9a25bcc05004d 0x16d44a444d59802 0x14fe5f480268a43 0xfc22a1c5b50ec5) (w 0x2f9401343f18022 0x152e2da8c828a8b 0x9a1f9c01107e5 0x33c40134557931e)))) (q (q (q (w 0x15c667f80268ac7 0x9a2b9cd5d004d 0x16d469a45839886 0x16862da896a8b0b) (w 0x9a2d1ca7d004d 0x323c01345a59ace 0x16ae6e580268b4f 0x319a2d8c5b51b09)) (q (w 0x16d459e45b78b6a 0x17362da8d728b8f 0x36da23fc01108fd 0x347c01345cf8022) (w 0x17966d580268ba7 0x2eea2f3ca49004d 0x4424c45eb8b6a 0x12b600884ac8933))) (q (q (w 0x19aa2f6c0110d6d 0x1a2401345ef8022 0x17d62da867e8be7 0x137a29ac0110a69) (w 0x444e144df8022 0x13ce00884f28bfb 0x2eda302c0111c81 0x4476246078b6a)) (q (w 0x148e2da85228c13 0x9a305c5b51a01 0xe8401344318862 0x18362da8dea8743) (w 0x16b2311c0111781 0x16d410645ad8022 0x170e2da85c2841b 0x1b32310c621004d))))) (q (q (q (q (w 0x4401e46278022 0x18a62da892a807b 0x9a315c5b5145d 0xcc013462f969a) (w 0x13be00884ee8067 0x9a1acc359004d 0x74c01341298252 0x9de13b802683a7)) (q (w 0x16ba26bc4d7004d 0x1c2a2d7c0270022 0x16d402f463b8022 0x1962da806480bf) (w 0x32e210ec0110439 0x15ec013463f8b6a 0x19064cb80268af7 0x2fda321c6a1004d))) (q (q (w 0x4449646478b6a 0x194600889208c97 0x299a330c0111285 0x440c146638022) (w 0x199657580268307 0xb72335c0110cf1 0xbc01342dd8b6a 0x77e00881de805f)) (q (w 0xf4a0bdc5b502f5 0xc401343d38022 0x7f60fe80268063 0x14e22dfc0110b7d) (w 0x16d40e745398b6a 0x18f631e8026839f 0x10ba26dc01109b5 0x4418e442f8022)))) (q (q (q (w 0x17de2fb8026863b 0xbea0ecc1d9004d 0x3a7c01342fb8022 0x19ce00889dc8ce3) (w 0x2442147c28f004d 0x37f401346778b6a 0x133626680268cf3 0xdba11dc23b004d)) (q (w 0x8dc013436f8022 0x13b600884ec846f 0xa82081c0110205 0x4405142a18b6a) (w 0x3f62da80fc8147 0x9a13ac01104e9 0x44298449b8936 0xdde00883768a63))) (q (q (w 0x15e229dc53b004d 0xd3401340118022 0xd762da835c869b 0x9a186c5b50619) (w 0x47401340fb81f6 0x4762b08e2c804f 0xd4419b820f0b0d 0xbb417482c90c9e)) (q (w 0x219219bc65f0d9e 0x341c1b2456182b2 0x21e459d88728af3 0x15141e283488b6b) (w 0x19fe23087528a8b 0xdfa341c9910655 0xbbc26d46898bae 0xd7c24c833c8d1f)))))) (q (q (q (q (q (w 0x10b207fc0ff0966 0x19ac41f433d8baa 0xdb42758de286bf 0x12ce45988b50933) (w 0x27ac3358d9b0aa9 0xd7c424469786da 0x1a8623086c486bf 0x1aa643183f110c1)) (q (w 0x33ea356c16d0875 0x9ac20746b18a4e 0x3adc41b426b87f2 0x5ea35bc86310c2) (w 0x20e235ec839050e 0x1d046fd46bf9d6e 0x21e435f887a8d83 0x1b36143831c8d7f))) (q (q (w 0x212a368c90d107d 0x38b43bb46d38846 0x1efc0a5814d0f36 0x20c5f880ee8daf) (w 0x2f8c5f8408384ce 0x327423d80831afa 0x52441e884509ca 0x1e6c0a687770dae)) (q (w 0xd6a041c7bf0296 0x53c41c40ef8d42 0x572041c7bf0106 0x99e041883d108a) (w 0xec5e880b719ed 0x99e1338bda8077 0x1a86422883d0775 0x5443bb40838106)))) (q (q (q (w 0x20e133879b0106 0x136a133c0f10781 0x1a845ed46d786aa 0x1b7625f80328d43) (w 0x18da373c92706d9 0x378443c46f5938a 0x1c644188dfa8df7 0xbb434086570e82)) (q (w 0x914710470185d2 0x1c7e26d88528e17 0x11ec0748a791d39 0xb3c01182cc88f7) (w 0x1eac0a587ce8047 0x21c0a589a68e47 0x52453b84c90e46 0x55c3e744c989a2))) (q (q (w 0x5244cf41578f56 0x1c964b888028e47 0x132639180510992 0x179a391c61d12b5) (w 0x29625b8283014a 0x113430c81a309c9 0x29541da85e5097a 0x20f42e9844b094e)) (q (w 0x29414182a30646 0x1f8c37e88450e52 0x179c52a857304ee 0x29414182a30646) (w 0x15cc29f41a3908a 0xa8e05282778236 0x68e151847d0345 0x2940d18277094d))))) (q (q (q (q (w 0x1d141be41a38646 0x27c15341a38346 0x27e1a3813b0576 0xdea13bc73b0241) (w 0x108c40b42a385e2 0x26604c88808577 0xdf628d8a111105 0x1f3a1dac67f1401)) (q (w 0x112e0a4816114ca 0x126225bc4bd12f5 0x1bd4472453f8ace 0x14241d6835506a6) (w 0xb9c0f845d38a0e 0x30ec30588d90d8a 0x164c2c5859108c2 0x6440c9818d18d2))) (q (q (w 0x16cc2218d9e8bcb 0x6340c982410492 0x236428385050322 0x8540fb45058496) (w 0x1bc03e84348b67 0x182e2148402886b 0x11fc33fc27b0651 0x1bd608485090a06)) (q (w 0x9042fc82e706b5 0x367c221854d0b1e 0x141c1d688b100e2 0x6440c9818d18d2) (w 0x25c415d88d486b7 0x31a442f85d30bca 0x23640c88193031a 0x9ec23086c506b6)))) (q (q (q (w 0x174c47086f508fe 0x6440c9818d18d2 0x235215dc85f0212 0xaec460435b8846) (w 0x54c30742bb9b7e 0x34c3ff87ab040e 0xd9424280bd01ae 0xec41d685930b96)) (q (w 0x64463488930766 0xaec2d18193031a 0x1162211c5030a12 0x23542758ad5076e) (w 0x36fc47083b30846 0xaec2d181210e12 0x6446d085030a12 0x15f2211c193031a))) (q (q (w 0x64c0c68c690a0a 0x110c27245078322 0x110e0a480b10b02 0xb9c17f80290f55) (w 0x2364283844306ae 0xaec01686cf0846 0x6346348dbf11c2 0x30ea014c1910326)) (q (w 0x108e2ca82bb9dbe 0x26e475340298052 0x6440c6819305ce 0x108e21188d08a9b) (w 0x31a428384430649 0x21140c88193031a 0x13822c0cdbf11c2 0x1c3c22585e58066)))))))) (q (q (q (q (q (q (q (w 0x31a42a684610d8a 0xa40c88193031a 0x112c33f82ce8897 0x31a42a685090a06) (w 0x21140c88193031a 0x380c211444b8052 0x153440b844b0b42 0x6440c9818d18d2)) (q (w 0x36fc47081211236 0x25c4014858111b2 0x136a014c1210cb2 0x2384178885f0ba6) (w 0x64c0c68c691b7e 0x116c15444238322 0x12bc3d584a71a62 0x136c21382e705fe))) (q (q (w 0x14242c18dbf11c2 0x31a442f85d30a06 0x63401484b7102e 0x77a225c1930322) (w 0x136c07881df85ce 0x31a442f85d30896 0x112e0c88193031a 0x30ec46c859306b5)) (q (w 0x31a42f785050a0e 0x12dc40b8dbf11c2 0x140c01485090b06 0xd6e0c8818d0326) (w 0xd1c223827b0b7d 0x1f3c25f8117196e 0x205c2d0835b06d2 0x634634844b096e)))) (q (q (q (w 0x160c6df81910326 0xd6e28180290a12 0x2e5c25f83fd1abd 0xda461d87cf0b26) (w 0xec419284db0a0a 0x205c634854d11c2 0x211421184b71b7e 0x6340c9802906b6)) (q (w 0x12fc65b435b8322 0x50e0a182d08847 0x149c1bb842909cd 0x2c422184bf11b2) (w 0x168447085951b42 0x246c4dd85831b7e 0x1424281812106da 0x6440c9818d18d2))) (q (q (w 0xa425b835b0292 0xec42c883fc86ef 0x36840d0814287fb 0x12a409e805307fa) (w 0x217c3e78117097e 0x3bc32c85d306d2 0x524422854d0242 0xa425b881706b6)) (q (w 0x31a41bb8c3b0a0a 0x3be0c88193031a 0x9ec06981bd05c9 0x63428185a30e5a) (w 0x3b20a1c4470a12 0xb9c3ff8035019e 0x217c09d874f0142 0xeb40a987ab0286))))) (q (q (q (q (w 0x52444983b30762 0x141425b881706b6 0x63463483771876 0x48439d80ef0326) (w 0x104c25384610d8a 0x64401484a91032 0x2c2050cdbf11c2 0x33e1ad8149027a)) (q (w 0x12a406780530141 0xd407240538052 0x54c3a787ab05ce 0x45c088885f0ffe) (w 0xeb4410813500ce 0x224c1d983b10322 0x2a9c19440678292 0x9ec0f581e50c9e))) (q (q (w 0x13cc00d82ad05fa 0x1ffc2e9874f08fe 0x140c08b811110be 0xecc1d88509075a) (w 0x224c44787fd09f2 0x6440c684b7102e 0x2c407885050326 0x64c0c68c6911c2)) (q (w 0x30ec1ad80290322 0x28623086c506ee 0x28418a8b6702ad 0x5241d9850900ce) (w 0xa425b881706b6 0x31a41bb8c3b0a0a 0x3bc0c88193031a 0x2c2033c4610d8a)))) (q (q (q (w 0xa40298067022a 0x2c41ad405386b6 0x19c25f805280cf 0x10a426740538052) (w 0x23642c884e311aa 0x12dc40b835b0292 0x6346348c3b0a0a 0x19c25f81910326)) (q (w 0xddc029858d0052 0x14e06b86768053 0x261a033c4d9027d 0x6440c681931b8e) (w 0x28615d88b10052 0x64c050816f130d 0x22c40148191031a 0x48c25f89748053))) (q (q (w 0x2c60b28cea8143 0x136a067c1090f75 0x33c48b40e585fe 0x219431c8852819f) (w 0x446173863881df 0x214a08ac9fd0b0d 0x29fa091c37d0a36 0xd94019413586e6)) (q (w 0x4f601483ba8277 0x2a00ac0290029 0xa464e400b8052 0x50e0148cae827f) (w 0x35aa0abc0291a81 0xa40ae418d8052 0x6460148a0282bb 0x25020c9c0290a19)))))) (q (q (q (q (q (w 0xa40e941bd8052 0x7960148a0a83a7 0xc6a0f5c02917a1 0xa402a42bb8052) (w 0x6ee01481ba80ab 0x6aa172c0290cf9 0xa449241ab8052 0xc6e0148928862b)) (q (w 0x37a2183c029060d 0xa423b43298052 0xda601483d086b7 0x14ea15cc0290571) (w 0xa409c43738052 0x476014811c8273 0x3ea1bbc0290935 0xa401340fb8052))) (q (q (w 0x3f601480fc804f 0x38c21a6c0290699 0xa401d437d8052 0x17bc2368dd88053) (w 0xee25a83b509b6 0x63c185818d05bd 0xeb603e8884831b 0xe4c1ca85d707e5)) (q (w 0x30ec0f681828763 0x21541d9c3950722 0x18b41798ba88777 0x162c44c42f386aa) (w 0xe4c1c885fa87a3 0x684373851487fb 0x163444a858f103e 0x20ca209c395071e)))) (q (q (q (w 0xeb440f44438422 0x222434183fc875b 0x166c2c9893887fb 0x257c4f5850f048e) (w 0xe3c090836d0e12 0x22141d683950722 0x104e209889d112a 0xe3c12384291d71)) (q (w 0x9dc2e0444b8722 0xeb42ca841284ef 0x11de03e802e8827 0x104c41d83b310aa) (w 0x16542c88899103e 0x22a422588848767 0x1c1c374871d0dde 0xe441c78ad50e1a))) (q (q (w 0x112e2c7889d072a 0x12f422985651271 0xe541c886ef1152 0x241c41d44539132) (w 0x2294229871d0826 0x163c44e88990896 0xeb42c983b3112a 0x163c1dd83d08767)) (q (w 0x1d6401984dc8777 0x112e0a484da87a3 0x162c394848707a1 0xe342c683bb053e) (w 0xeee1d984131076 0x10a44548721048d 0xe441c784dd0cf2 0xcc1dd889d072a))))) (q (q (q (q (w 0x20ec44c802f0766 0x11dc40f43d18826 0x104c41d83d10b26 0x20ec06b81fc87a3) (w 0x147c22b41fd8826 0x76409486c288a7 0x7f422b81b908a6 0x91a094c4131076)) (q (w 0x2b5438686e9152e 0xe3c0198129112a 0x22941d983950722 0x22141dd889d07a2) (w 0x21541d983fc8253 0xe5413b41298252 0xdaa0dcc1290726 0x112c0dd41fd86a6))) (q (q (w 0x1a44333828d06a2 0x69c301889d0d1a 0x14544848ad5038a 0xec415887091152) (w 0xe3c0dc83f30242 0x1fb44468395071a 0x21b41c980030002 0x8ac209883b0102)) (q (w 0x229444a8129075a 0xe2ca83ac8003 0x149430840018002 0x4842ea87091212) (w 0xe54001889507e6 0x600081290726 0xe0c6839d0321 0x2a094c13f09b9)))) (q (q (q (w 0x97411f400b873a 0x95c0aa821c8373 0x91e03e8d92838b 0x8b212ecad9054d) (w 0x51a13bc125027a 0x5443bd42b187da 0x1e8a116c22d0f3e 0xbbc36b436b935a)) (q (w 0xe3e09e8790871b 0xe460008e57028d 0x14b428783cd06f1 0x2e0c6800a86f3) (w 0x22da1c9c1df09b5 0x76c0744395844e 0x2d605a8161136e 0x76e43e856109b5))) (q (q (w 0x219404e822f09e5 0x71c4f843ad8ac2 0x76c04e8281041e 0x20241e0847f09e6) (w 0x24c42b0886511ae 0x31d204ec00110fa 0x98400788b7188e 0x276625809c84c3)) (q (w 0xec60008e2309bd 0x9821d9c4eb11e1 0x2f41e0426188b6 0xf461aa83928777) (w 0x354421b813f0889 0xc8470a84e51486 0x10ec1e0416d82da 0x7be00081ee8643))))))) (q (q (q (q (w 0x194a002c0010009 0x432a43ed8002 0x104e000898487fb 0x1922225c0010db5) (w 0x432644538002 0x11de0008bc688af 0x66a0f9c00103e5 0x4584419b8002)) (q (w 0x126e0008c02890f 0x37e225bc0011c19 0x46f244cf8002 0x138e00086a689b3) (w 0x1fe2085c0010215 0x432844f98002 0x9f6000827c8a07 0x10aa282c0010eb9))) (q (q (w 0x403f442b8002 0xe0e000838280ff 0x882000c00104e9 0xb2110cc9b088e) (w 0x212c61d808b1772 0xabc10b869e84eb 0x54c03885cf043a 0xb4416781a1033a)) (q (w 0x22dc474880911ae 0xb435984610d8a 0x212c061884b05de 0x1f545be878a82a7) (w 0x30c322827500e2 0x197442588b7118e 0x6760a9887d08e2 0x67419182611935)))) (q (q (w 0x25cc110419d81b6 0x20b419183bf0276 0x23ec11b85f30c32 0x21f40ce82e705ea) (w 0x54e06d884b02a6 0xd34270419d905e 0x36c05c822189ca 0x2e40a987b08173)) (q (w 0x2e61ca8081113e 0x1f40a9c5451875 0x99c44f8573116e 0x1f5405c887d029e) (w 0x179c05e83230846 0x1ec41ca819c8173 0x33b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,168799163856272483143475468774585410043938),(1,9187320822454533054599),(2,1787947744971800582),(5,1121499123834781831),(8,940931153109499728499986358304),(10,98967590600851),(12,657604719695413264),(17,767611684168065468537604784168),(19,87971199066226),(20,58638805916562366166868105),(22,432),(23,102816619053134),(24,56524034345510701504708722),(25,14832844914),(27,7674750854955030118535),(29,20771621605576233774097302412956287008),(30,50031738748950),(31,63475394688276016892379280),(32,132501620662305),(37,52174349017582079009859655311515041832),(39,139100771770541),(40,195),(41,837770147750010995),(42,15436849352),(43,945862586389315718),(44,139102986526891),(45,9150670514389850185751),(46,1121499123834839191),(47,76171514195260714602004595),(49,702645112874147868),(50,1135043453391888462),(51,544757698139343629662230347916),(57,124258908258418),(63,23575750736072334194589702),(64,1581239),(65,12214255649),(66,12281446447),(67,1245208),(69,8855473083357954695207),(76,623996742056138868812214173756),(77,105563317452833),(78,72542633564357355266506770),(79,66497819980831275630149747),(80,120409610993819),(81,67959316865511071794822338479277752352),(82,1017933924792713330),(83,12886147096),(84,1080966727188471920),(87,11585073224685896048666),(88,14698127505),(89,10183021592041931055122),(90,761194658957279379),(92,1080984319642452080),(100,14462490561363849658374),(101,842274297670213779),(103,3357676757270472687638),(110,104581381609640745281486940),(111,9150422813657874776121),(112,76473708774696121416556696),(114,544971293066526745),(119,72542633564303475236790304),(122,1139547610694828146),(124,16980123805),(125,873786298908942450),(126,1040453022977859699),(127,940939013525403961419945697309),(129,50032745381907),(133,14942272559708702466054),(134,12886327360),(135,65893541556476893261807672),(136,833228057832972320),(137,7084252366119948566561),(138,96722920790031218923503648),(142,120409543614609),(144,420),(145,1135012671697158205),(146,105563586494497),(147,105563585888289),(148,120960507723921),(151,896306371617738378730550288463),(153,58639654561377445085495434),(154,9335174029561080381554),(155,9150666010240803037212),(156,139101241614481),(157,995415378645115026),(158,13020405905),(159,116562259886225),(160,66498447125093785481150608),(161,132505916833986),(163,157232310468630),(169,7158178958401013170222),(171,842273747646120104),(172,8855301932278463569979),(173,9335174030108285919310),(174,106663165239441),(175,106115020071065),(182,9187559519283506782322),(189,70730646814484620961644594),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(193,58830449360938),(194,14905419600110310195234),(195,1630361895557537869),(198,1121499123834855559),(200,98967590625448),(201,114909703749777),(202,7195099482442398113937),(205,255045873156951779398740230154),(206,1080966725107597424),(209,120408737988662),(211,10846928735012546469894),(212,119859318243484),(213,65893578454477441502249113),(214,7505387883296789250697935456788507),(216,450647957179637375412354629649),(217,139103925969053),(219,119859250315291),(220,788225053955506321),(221,139104395739296),(222,842273746907775115),(223,6826115059173484216454),(225,11678220316),(226,62126769504273),(229,8633940996796946661425),(230,12765628834200420999227),(231,842273197487636595),(232,6369444173129812637842476311650351),(233,842269348861263986),(236,124257364500594),(237,72542633564357355064721440),(238,115460936196248),(239,6751778579394756608026),(242,121510733349058),(245,121509458231453),(247,264949393471234821048244518918),(248,11806425149670160793647),(249,17531121683048928624328710),(250,10994736874783114616842),(251,10994736881380184383498),(253,115462211027079),(254,1414166021082071069),(256,1053963273782313099),(260,1053937981860438154),(261,1053944578930204810),(262,6863017558368448749683),(270,35737886392352),(271,1558295504352788506),(272,13020430450),(273,1135026965348057115),(274,1612345298024603689),(275,1892431),(276,1080969468920078383),(278,105563317993505),(282,16980336835),(285,14295416946),(291,126456051392551),(294,9150449853955188408377),(298,563016481593032760),(301,65893319920804791843299345),(302,9335043393282626437235),(308,626472924366146525223168966825),(309,61146921975065661993044060364001869858),(311,9150666053128802877545),(312,1288061931168702486),(315,873803891027222561),(316,11585118278275161350194),(318,16616668450029234759063359579467366406),(321,124259512238194),(326,11289668611578937106450),(327,614088990132322570773237030944),(328,30790016974870),(330,101167352160403),(331,9298140900127324626976),(333,102816485367922),(335,102816619585650),(336,1139513521807401075),(337,11806461178467179749408),(338,886437612163876186140134916160),(339,819754100241612915),(340,837768498751094899),(344,2213875024315052933142),(348,106114885968032),(349,1121498023584948377),(352,886437612163849164542370693178),(364,3408064),(365,8634112156672665083962),(366,72544293987523164351414387),(367,1121499123901980838),(368,139104932815061),(369,15436759249),(370,132504171552921),(377,435613604393221749886849273765242627014688),(381,292759817054060569),(384,2028399433919380983149711151349784),(385,614054529363309102598229131288),(386,9334921794993040867375),(387,954875284209197191),(388,307042983687451524422865059874),(390,76473708756678421083684979),(391,4243016879570935824406),(392,9298212975317508284491),(394,106114953076896),(395,94909679841768682671276091),(397,126457797476546),(398,481917599077490714),(399,136902151151663),(400,83566574960666),(401,14698569842),(402,544971292731113504),(403,9150449853405433594033),(404,106663366598801),(405,416),(410,7505387856700126030729720984199195),(411,589433529093262897542433812401564720250903),(414,1711502556964552764),(415,134154512908402),(417,13490462865),(422,121510062211186),(427,1441187618644951072),(428,120960977551474),(429,132505849577632),(430,9187559534127987425395),(431,8633895941007986835498),(434,981901281160478835),(436,1139517369091334289),(437,107215269855265),(438,424),(439,170161124192880507379636556270046649131042),(440,2515266397298923014271456770277404),(441,1139547610426130546),(443,1085493968799023218),(444,113652235457531251960594505),(445,1441187618913452064),(446,1085489019251589277),(447,1693419988130267192),(448,8634112154473641828406),(449,117578587760863920963895313),(453,1884355),(454,4611978784842451255321),(455,1135013769262366736),(456,122414291183444772698456086),(457,6751801097942783492122),(459,139104932995150),(462,1121499123834757255),(463,14295916658),(464,1135017617754652786),(467,120410819158130),(470,72542633564357355064647706),(471,106115221545105),(472,247607654820317868644488200210),(473,8855491060922825105507),(474,563012083009683516),(477,10133700634),(478,1468216364308684806),(479,14161174642),(480,2147696662),(481,10552519497145680920598),(482,7158178969948368552070),(483,126457260597382),(484,134704335839346),(488,6752071316669204791322),(489,1657386792527667271),(495,940939013525403965817992208413),(496,1859630),(498,562985691509047338),(500,563012083009781840),(502,1823976541990764550),(504,517972787932479526),(505,63779392733266),(506,1892398),(508,1657386792527724592),(509,121510666264714),(510,1841990940500246534),(511,544999334170386520),(512,91277847448039477437923375),(513,1657386792527921232),(514,4612231017210392829981),(515,1414199006430904349),(516,2515288693821595278891962281033762),(518,128656887865482),(519,1657386792527921200),(521,1747451636638908488),(522,1711436585663037500),(523,1288059731944095769),(524,1139544862251368620),(525,1597487),(526,563016481593196636),(527,96718677800160054364004384),(528,102816686727315),(531,563016481593065532),(533,15053052125886106181711),(534,1711436585662906428),(535,13577312604387052888081),(536,1035948324241817714),(537,9298212923639857995875),(538,1513254010118275119),(539,136905641074802),(540,136905372704968),(541,10200997911),(542,1657386792259289136),(544,120410080493682),(545,2150183024433192946639856491315210),(548,1135044010866016371),(549,1837523629186318408),(550,9298276030116244635762),(551,1522279351851835410),(553,1751918947952836614),(555,1769933346462318598),(556,119860996128883),(558,139103389261938),(559,7707939627386654650935161655869469),(560,413),(561,139102919475354),(567,1666466566462398514),(568,428),(571,1842004685469474822),(573,547233880043450850055872970886),(574,124259646742642),(575,32989308665882),(579,299613227610234533879222730786),(581,1597590),(582,477898054246660987459260784778),(583,1139531115805499549),(585,14698463346),(586,4612194984014454849553),(587,28455182449),(588,517973337956999210),(589,411077715827796721407849408258558233034758),(591,6490985157319089344654892337651744),(592,1135044009322422387),(593,517519691585273118271856623762),(597,119860794826867),(598,481918149437308975),(601,8634112117639532363818),(602,563013732679901244),(603,222654259019794),(608,1139531116543754394),(610,139103993290957),(612,16980353057),(614,581890458266250536891381235826),(615,1751930493898776586),(618,124259512262770),(619,107214867447922),(620,1751932692922064902),(621,35738154893344),(623,26391433527334),(625,34456525915544701768908806),(630,2250768520160596983833),(631,96723215973969593341706272),(632,194621209395299),(633,32989308600346),(634,64078972100324597892792456),(635,4612095881731566329888),(636,2515296122368783587787465577086982),(641,17780452833154253255857309269333590034),(642,247611886540355916106073128992),(651,4464621008333423632416),(652,1116998272918601785),(654,508942496047685664),(656,76171514195260713998024819),(657,76171182108771461058199608),(664,481935193277063238),(665,16979828889),(666,111234457600773039487164461),(667,891425031574052344718489354278),(668,1103501769634365555),(670,136904701305001),(671,4612203994514123972650),(672,120409610993820),(673,1135044010866090099),(675,1117024664621465800),(676,1116998272919207993),(677,6899915549564329934963),(683,1139547610090455154),(686,563013732679901276),(687,105563586428961),(688,8855301948774091194429),(689,9298276030114096889970),(696,3894675784061386728966843488157760),(698,277331515939561726010775109666),(699,16979853469),(700,8855419056107627348083),(701,1139547610090717298),(702,1974318),(705,134155586986098),(706,1139547061341233267),(707,1441187618913386528),(708,2957639),(715,1085453831522942992),(719,1080983769819512859),(722,102816619511922),(723,139104932954226),(724,10552375365460568571926),(725,138555109695602),(726,837755295752257558),(727,563012631691485213),(728,1135041808352469107),(729,10994750418568285085706),(730,896338109720888330699430953002),(731,1139547061005746291),(733,1139513522142937256),(735,63779392602162),(737,70730646814484068185931814),(738,563012080190840849),(739,76473708756678420748140659),(740,104580717454782197068726298),(741,1035930730914758803),(742,76473708756678420748181619),(743,1441187618913443865),(744,4612194960923368480800),(751,544997684231667760),(754,14631043186),(755,14698070130),(756,13724936103172250435636),(757,1062978718233084019),(758,455617246170867498827846647840),(759,35738154827808),(760,1121502421430042769),(761,139104932528242),(762,623997044287575753677247668339),(763,1058466319492538482),(766,11806208971939372072977),(767,1135043461982617780),(770,11806208971389213605905),(771,842273197957398643),(772,931005871798895159290219675704),(773,1657439569421631592),(774,1139543209829310579),(779,119858445549658),(781,136904768422005),(784,1121528264047370354),(785,14020088505352482938909),(786,842259452384034894),(787,1059731987518848873676346228762),(788,7785363769252576936051),(789,8486484141098331586675),(790,11806479192865622130720),(791,120408805367922),(796,508942495779250208),(797,8043618164836852301846),(798,1058466873409552498),(799,8486484175187554664563),(800,139104932921458),(801,1139547611097440370),(803,1103481976277581939),(805,1441187618846343197),(807,14315123789751604543522),(811,15089887040847405711394),(812,3449143),(813,309519165923712737481087778833),(814,3514655),(815,3547451),(816,409860005374984217),(817,11806208973589243494429),(818,102816619380850),(819,14499591230488700059682),(821,486447589735653418),(822,1974492),(824,102816485163122),(825,481918149437284378),(828,139104932823154),(829,869290946692645017),(832,14794739135668052885538),(834,262473513392673069347169959946),(835,10884029392041627942946),(836,13872514559911175979064),(837,11031603344631304355874),(839,292766964819165209),(843,69521277926230652866912298),(844,3481903),(845,3547439),(847,2271877479334687806636249575604240),(848,12215099446),(849,11806425149670160719904),(852,70730646787462470421659686),(853,995394484165582994),(854,106113677058071),(855,107212853870625),(856,108203325485551235583762470),(857,3547447),(858,9298276032309361516649),(859,7261682063565781206096727329161263),(860,3416379),(861,1121502421832769696),(862,579425458704555253046377447483),(863,7261682063566002567025611843829807),(864,990463861641951598581708652594),(867,1139547611030405333),(870,4243233054552609906714),(871,3547457),(872,106115087212598),(873,594266229594006014790428229686),(874,1703969),(876,1035908187906162790),(878,14832345202),(881,1080944184179867760),(882,891425033308082321392344514600),(883,359),(887,13356005721448725102666),(888,14698340499),(889,37782289463144991978422294),(891,3514715),(892,136902151151792),(893,886434588446978270551398080559),(894,1058466323049701515),(895,1116972981198831736),(896,276899572657911084732245871725231149004965029429477410),(898,3383655),(900,3449191),(901,32702437332454480851705718958408879864043574444066),(906,1053922586415644778),(909,11806956600814805155872),(910,3416427),(911,7084387426824400338976),(913,9334921798840191492241),(914,139101241286801),(916,15705358563),(918,13651153631026661179442),(922,1558296054712647739),(924,1080992019109970070),(925,3449203),(926,11142698173774585741350),(927,837758051913687098),(933,411078048925822023393198867443441444667426),(935,11806479192865622130736),(936,15436759240),(944,562985691509030944),(946,9298194903193631940710),(948,58639802162356030840946826),(949,9298023770806375309376),(953,9150638968851158327395),(962,9298194926832661831741),(1007,127003392032902),(1009,819735405792378934),(1011,837749804301860922),(1013,864771402066083904),(1017,136905573933257),(1019,80273610948686),(1021,981864992377716826),(1027,1134992873239355453),(1031,7627097208897392872371151748735037),(1037,11142342363015744405542),(1042,16979828881),(1043,123616834470152191827386402),(1046,15638249682),(1158,869294794445807670),(1163,1288079525166710806),(1165,3449209),(1166,13872496542763753201752),(1167,1035947773545725979),(1169,262473513392659557448776220682),(1171,3481959),(1177,3547423),(1178,11142297321521979711530),(1179,11806425149669892284448),(1182,1468222412025290758),(1187,11437526296992653131814),(1190,14765236377),(1191,14027399318),(1192,126457864577158),(1193,13490135185),(1194,13490135175),(1195,105562780581921),(1196,995401079087382592),(1198,102816753819802),(1200,74960485185570012660121622),(1201,16174882976),(1202,139102180843673),(1206,13208413748962376736809),(1209,14765531293),(1210,14765744323),(1214,106114617548960),(1216,3416445),(1220,1139531116342124698),(1226,1139547611097219256),(1228,100616656707630),(1233,8486340029205837258813),(1236,9298212941231439749181),(1237,13208413754460270542886),(1239,116560246309013),(1241,14295441555),(1242,1035930179346415643),(1243,720662262310920328),(1245,3481969),(1247,815239503753166984),(1248,119859250954267),(1250,139103053611036),(1251,1925166),(1252,8486484158686758821927),(1254,105562780590144),(1258,9150639008432972570679),(1259,828762947891413043),(1260,864776895597092923),(1261,9150639005139001606187),(1264,13208332681418425950255),(1266,8043645190834743615543),(1268,16980344949),(1269,3481963),(1270,981886985562406939),(1275,70730204092622452745166912),(1276,14698438810),(1277,1134973634403524686),(1279,1080943079768596527),(1292,9335169515515353694236),(1294,139103053611202),(1295,8634112159971199967296),(1313,1679520),(1319,16980541659),(1321,100067236249654),(1325,136901480038553),(1330,11806479192865420607517),(1332,16107872413),(1339,85772108693537),(1343,1121530463741853896),(1355,1802321),(1359,130306826453197),(1365,1720455),(1368,12953395353),(1370,1040432681274515591),(1372,109413756493959),(1376,1941709),(1381,544757696995541912651406917772),(1386,13208413754460270772294),(1388,139102986346675),(1394,7416487435122425118868),(1395,1139547611030438069),(1398,102816619479187),(1400,1558296054712582203),(1403,7302553858654636807934968194465862),(1409,16711614581),(1414,123617277192009961460531234),(1415,109412029908202684592807978),(1420,12765709907790410670109),(1421,132505916383377),(1425,102816082509963),(1430,1116992773347090489),(1431,136905574113490),(1433,13355924648406880313355),(1441,1666466560019808338),(1458,247605539200129040543652315146),(1467,13289054361),(1472,1228871),(1473,1630361895557636173),(1484,129205166907531),(1497,139103993299117),(1506,12214255663),(1508,11806479223652350337056),(1510,117269494144196338226946082),(1514,122105197422654854925770786),(1517,12214992950),(1518,282280555164973319511150526504),(1520,100617260753031),(1521,106114483224721),(1527,12550750355),(1546,11437499272096421175334),(1547,29922832695026112912244742),(1554,13651113095330943262770),(1557,131951059927119),(1560,12483428410),(1562,9664315439),(1563,1179695),(1565,1425454),(1571,1925199),(1572,102265051004955),(1573,1080966175620202523),(1579,1080994218401956011),(1580,12885426223),(1590,120409812025491),(1594,1053962723422060682),(1598,112710680551572),(1599,111225640025577860217970735),(1606,1135026967093182620),(1612,1310813),(1615,13577348635934797389872),(1616,1053963273782313164),(1620,139104932954293),(1626,12765628834750780792858),(1629,13355929156955920621615),(1637,131955691233424),(1645,96768768655403),(1646,941344690761965702),(1647,828755250907390087),(1648,16174948399),(1649,16711688345),(1650,136903292166328),(1653,14698152093),(1660,136902151151776),(1661,13208386729564038815782),(1665,126457260195974),(1668,14462490573459618586630),(1676,13355924648408021327914),(1682,1053945129088696492),(1684,16980476123),(1688,101167352135833),(1702,247606446115881703097323814922),(1703,136902151102633),(1709,6715403041492127555638),(1722,2028374673607142817089751238328326),(1723,120410617364555),(1727,106114684625049),(1728,11437499272096421175318),(1736,98967590600782),(1737,1035927975088218151),(1738,119857236893723),(1743,810742502202146832),(1746,9150620988537844391975),(1750,13577312602188029632529),(1756,873792346222944394),(1763,106114617442449),(1771,5903665253400680947805),(1786,139104932602037),(1789,921139219441970303187357696050),(1792,12953493657),(1793,13872496542763753201720),(1796,4125806661722910743014263376384913609589063714),(1799,950361788171845811),(1800,16980336800),(1804,13429788193594314154028),(1806,33067857343278268256500813882572209388418291269666),(1807,1010267275345448851108805279782),(1811,101167352037399),(1814,14765203601),(1818,9150404801458388541468),(1819,12886081600),(1821,16643981359),(1839,16107044911),(1843,80273610948655),(1852,12482723887),(1860,119857237680263),(1865,139104932765880),(1866,986374640459890766),(1870,8154420235271450837128),(1877,139104060399773),(1880,594245071879327059109264850984),(1883,108203104088588605979025455),(1884,16980336848),(1886,15435874351),(1891,1139544862251368629),(1894,138548129792079),(1895,16912613500),(1896,837755302261776400),(1900,139104932520117),(1906,1135039063197065294),(1911,10552519497138366054422),(1914,106114483200145),(1917,9298212957725321977899),(1931,16644178040),(1951,131957100691503),(1953,7158178974346951868550),(1954,15436218470),(1961,12953518127),(1964,128652524994639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575758 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc0198e2d1855 0x56a05cc0b9033a 0xe2c18d415b8102 0x8de040890c833b) (w 0x15c2130c37d09c1 0xcb431d42678102 0xc6e173835684eb 0x23d21bec0f709e5)) (q (w 0x212443d8863083e 0x1b343bc439591ee 0x30ec0378a530f12 0x141e14482d28847) (w 0x2054471850311ed 0x143619184a68a13 0x113228ac1d90149 0x2e044d5451b8e52))) (q (q (w 0x154c10a81f28a3f 0x33ea296c3eb1a32 0xbf4327453b8dce 0x2f242f7821d06ce) (w 0x26a2a2c4610d8a 0x312c1d6454d80fa 0xfbe1f78b32875b 0x15c623f82c90781)) (q (w 0x1e922b9c0471245 0x193a17ac8bb05ea 0x159c335458188a6 0x168620d8c3a8b37) (w 0xb4c2d1c0bd0915 0x174e09086590342 0x1c543fb859b0dc5 0x174c61d85930b1e)))) (q (q (q (w 0x18d22cdc9f90ff6 0x164c2c78c570066 0x166c45589f9074a 0x1f8c039827b0682) (w 0x78c3ef86d90062 0x166e0be81810736 0x9ec2cd85d31875 0x60401880730fc6)) (q (w 0x1f7c36c817d0736 0x166e00084988063 0x222a2e9c5a102f9 0x60c45583eb046a) (w 0x1fdc37184eb0a7e 0x174c2c9858f0e2a 0x1b640be81e30062 0x12f444540318fbe))) (q (q (w 0x60c45583eb0c6a 0x1b640f184eb0a7e 0x1b8c38a87f70fbe 0x5f41d2858f18ae) (w 0xd4c4e245d38b26 0x197c45583390c6a 0x9ec1d1802d07ca 0x1cc133839b00e6)) (q (w 0x315c0c485d309ae 0x78c2c9858f0416 0x5f41d2839b0302 0x5f42d080310fce) (w 0x1ce05089f88063 0x2864ba84c70a81 0x4cc5f080170061 0x5f6024807e8267))))) (q (q (q (q (w 0x17a417b82b706f5 0x82e05f83ec8313 0x99e439810910a5 0x245c03d84570191) (w 0xc5430340c980ee 0xebc13181be856f 0x128421c835c8673 0xe8e0a48dc686bb)) (q (w 0x1e1a1d2c1510ef9 0x10a436e80fd0bbe 0x1e3c63e84e50282 0x367c3c58319057e) (w 0xe1c120825f04ca 0x5244be81510712 0xe8c53b8087074a 0x50625b818481fb))) (q (q (w 0x70a0a8c0510279 0x21c0a8814b01fa 0x3f607e8c3b186e 0x1b720a5c4570dbd) (w 0x13940a8c1eb0956 0x70e02884e1097e 0xada09bc1370fb5 0x1e4420287791c02)) (q (w 0x2040a4814d0f1e 0x12bc272835d026e 0x3f40e184e10992 0x163402a414d8292) (w 0x524270814d12c6 0x5240e186af0442 0x4745f181aa829b 0xfd41878e788357)))) (q (q (q (w 0x9c55881ab1382 0x64c05e8055023a 0x9e1a184e509c2 0x52407e814d00a2) (w 0x652041c0810106 0x20c0ae815f1dea 0x158a041c0fd029a 0x8b207ec18102fe)) (q (w 0x13820a6c125027a 0x20c0a4855f03d6 0x57e36a83dd001a 0x57c01a813d0249) (w 0x53201ac00d0106 0x7ea092c00d0106 0x138425f81eb0276 0x39c0068009016e))) (q (q (w 0xd40a4812501a2 0x2dc35584e0816f 0x49406889bf01ce 0xd601a80090292) (w 0x1f0205bc15109c1 0x2d466e40e7829e 0xd40a480cd136e 0x640aa87ea816b)) (q (w 0x49605583648033 0x53209dc23f1875 0x195c225415186d6 0x26cc09f84e482bf) (w 0x44a0bfc0510292 0x20c028817f027a 0x2d42724113806a 0x524089855f0032)))))) (q (q (q (q (q (w 0x20c0a880350106 0x4c06d814c8033 0x15201ac0830032 0x1b5421f8871044e) (w 0xd40538e2d0106 0x27344ab40358106 0x157a01ac083006a 0x52413b85770e4a)) (q (w 0xd400c80130106 0x4dc5978a7e80ab 0x4fc2398479029e 0xd342af804112a6) (w 0xd413b84e509c2 0x6400981490106 0x33ac05b403580aa 0x4c0a484e5006a))) (q (q (w 0x2dc27240198032 0x1a3c27680ee806b 0x1ec23b404185de 0x7c01083f08107) (w 0x2d605e8626803f 0x6f205bc1f91875 0xd443a541138236 0x233412d8780829b)) (q (w 0x118436282f2829f 0xea0a8c32b0d72 0x1a1c011403b86aa 0x13c41fe87028047) (w 0x60609184da82ff 0x104c1f5810308a5 0x64e03b88431092 0x1a120cac7250875)))) (q (q (q (w 0x2cb432541ab9086 0x6f65ed87bf0e4a 0x22f20f5c7250ef1 0x216445d883f083e) (w 0xabc27141f990e2 0xf04148806b00da 0x12dc5ea406d89b6 0x221c172812683f7)) (q (w 0x133c327409b8136 0x8b61138858824f 0x165461d813d186d 0xb4367871b13b2) (w 0x8b411388b7110e 0x4f42d4422d8b1a 0x96e42b87250876 0x8b20dec6a10379))) (q (q (w 0x89c438422d8032 0x1bb42274227845a 0x996233822d87fa 0x13fc20742778206) (w 0xc9442842b789fa 0xfb434a42bf8ec2 0x8a0fac1f505e7 0xc3e1a8834f04a6)) (q (w 0x94c03b807b04f9 0x30ea18cc505049e 0xa8a1aec58f1cf2 0x15c4325430f861e) (w 0x118436280f706a6 0x5cc40d880886d7 0x28605085aa870f 0xff2041c0830781))))) (q (q (q (q (w 0xe2604180c7018a 0x2c62d680b1186d 0x22f21d1c4d91799 0xe9672f807d0ba2) (w 0x1f84156808f0a05 0xdac0fe82711086 0x17bc71a81c701ee 0x11c432e812309b6)) (q (w 0x179a1d7c02d0cbe 0x10ec4b04405817a 0x175418b440f9072 0x48c31184b5095e) (w 0x220c2b388530f86 0x104e13887c2862f 0xdf221cc6970965 0x40c27c437d86a6))) (q (q (w 0xf400e81830aa6 0x113e2a98af10816 0x12a222bccdb1875 0x11de07880f71432) (w 0x147a0d6c4470359 0x11e62428629032e 0xc3a264c42b0805 0xa1c19282f10a2e)) (q (w 0x23a44678801108e 0x48432c84610d8a 0x7a42b78554861f 0x66e0cd83b089e3) (w 0x12b408281010502 0x237c61d89db0ce6 0x60a1d8c8f51022 0x37ec19785551c32)))) (q (q (q (w 0xd4432b87270e86 0x13e6090873b069e 0x3c408484631195 0x111c14582810a06) (w 0x204446f83f30b7a 0x15522a0c1210e76 0xec22aac1e90432 0x13e42f785550b1e)) (q (w 0x166440888df044a 0x1c2447688f509d6 0x157e434858b0242 0x13e40e481c10a75) (w 0x157c27584db043a 0x162c47a82d90e3a 0x23b440888df0b32 0xfe20e4c869044e))) (q (q (w 0x134431a8565152e 0x21a41a983750fb2 0xfe428e89c687f3 0x1f621fcc4610e56) (w 0x714331878f027a 0x1b1443488a707f2 0x1241f643f988c2 0xcbc1e08183003a)) (q (w 0x1d0c6fd828b0662 0xd3c1a88657030a 0x232a198c1210e76 0xcd439a83e308ee) (w 0xa2c2dc846d0a06 0x1d0c3da8dfb0312 0xad43c788270e4a 0xcc42f7854104ae))))))) (q (q (q (q (q (q (w 0x229c40888df044a 0x1bdc23086c51206 0x48439d870908e2 0x94c198418989d6) (w 0x13ac0c484db043a 0xb6438e83f911ea 0x21a448181c911f6 0x89c46f881111da)) (q (w 0x2fc03583ec8313 0x193c34f83830182 0x10ec6c041c9830a 0x1de4037857c856b) (w 0xcd6392876e8663 0x1bc44387a512ca 0x163c61d807d19c2 0x38721c1c35305fe))) (q (q (w 0x1f341f1c4eb03da 0xfe63e987d10f72 0x1e1c3b8878307c5 0xfe42688b1b0f12) (w 0x163c61d8249048a 0xd3c1a88383043a 0x162c2cc818906a6 0xd7411382d90e3a)) (q (w 0xfe4117837c8707 0x16642c78c3b0486 0x136c17e82f90bde 0x30ec124859687c7) (w 0xf8c2688b1b0b1e 0xe0c26d85ef05fe 0x89c16c871d06ba 0x1562124c58b0312)))) (q (q (q (w 0x3bec17d8cbb0612 0xb942c787b71876 0x1664091834f06a2 0x23dc455881510d6) (w 0x1422184c2d90e3a 0x1f6c07b81fd0516 0xbfc17e87b705ca 0x197c18484db05f2)) (q (w 0x22ac47b84eb005a 0x162c124886b11de 0x1022124c189044e 0xdd464f843d0436) (w 0x86e29382f905fa 0x2fc087842b02f9 0x12bc3ce84030182 0x1c9441285650786))) (q (q (w 0x195c3188a4f0c66 0x17542ed85d90ef2 0x18240e2824f04a6 0x1cac10d80ef043a) (w 0x11c432e84610e8e 0x149c3f2885d10ae 0x21840c4824910ca 0x7aa05fc54f044e)) (q (w 0x136c2f780df04ae 0x1bc6ba410f90ae 0x1c9464f87790ad6 0xbc417c82fd06ea) (w 0x215c230872b01be 0x5f608787e510ba 0x1a3442d825b034d 0x176c3bc8667149e))))) (q (q (q (q (w 0x71412782530baa 0x5f4077821d0c12 0xb6c35882c1004a 0x219408780bf10c6) (w 0x62442e87e510c2 0x197423087470492 0x89c090870908e2 0x1e5410d87ac817f)) (q (w 0x5f617f87b10f52 0x86a0f5c5330fa1 0x14cc2b087b90f9a 0x5f62a7817d03d6) (w 0x7140f5c13d0f0d 0x96e47488970fa2 0xc262b08937138d 0x1ec429789ff0391))) (q (q (w 0xdfc412880911ae 0x134431985d51c06 0x1d1c362825b0612 0xd4c238865d08c2) (w 0x96e10e8351069e 0x15843e381c50669 0x5f412d83098a66 0x5f6230872b06a6)) (q (w 0x182a12dc57306f9 0x209403143838aca 0x92c127876d04b6 0xbe43d887a904ae) (w 0xcd2031c2fd05fe 0xcd63ea87c704ae 0x11c00e828b03e9 0x7f40ba822f041e)))) (q (q (q (w 0x11c432e837d04e2 0xcd20fac02d0cbe 0x17bc03181f50a66 0x6242a7817d09b6) (w 0x18e05f82270492 0x1dbc346806f034d 0x1c943338ad5004a 0x1ee43e684eb0d62)) (q (w 0x15844d187d30f8e 0x29c17881210e12 0x29c29982ff05fa 0xd441a7835305fe) (w 0xf8e0128d0882fb 0x1ac427586670a1e 0x1f34293893704a6 0x15844d187d30f72))) (q (q (w 0xda60b2836887f3 0x27fc3c582510391 0x202446b87b106d2 0xda43c34251913e) (w 0xe0c31b4369912e 0xe0e70185d509ba 0x9440e283690a4e 0x1b1415a83f909a2)) (q (w 0x197423087470e56 0x484384865908e2 0x8741a8834f06a6 0xd4c0be830902fa) (w 0x199c1f18ad482fb 0x13ac35885550496 0x1ec43d487950f5a 0x1ac446742518f5e)))))) (q (q (q (q (q (w 0x8fc04e8503032e 0x5d40f1828b1876 0xdf40fe81f50ce6 0x484384833501ee) (w 0xbf417c802d0cbe 0x14cc2f7824109b6 0xbe417f82fd04a2 0x5f426d85ef0546)) (q (w 0x9240c480bf00c6 0x48438484610d8a 0x18e11382d90e3a 0x48c10d81c5071d) (w 0x238c47784610e56 0x153c47e88ab102a 0x1e440ae8136813b 0xbfc12b81f50f6e))) (q (q (w 0x153c04e84db0bde 0x22ac43582270312 0x276124806311fa 0x15a41e58435034d) (w 0x327c21e86eb0d1a 0xbf41ba86570cce 0x238c230872b05e2 0x9447b88fd102a)) (q (w 0x2fe4358351069e 0x5f60c385690805 0x209c23583cd0895 0x2fc10e85231c06) (w 0x21ac2308747069e 0x2b54358881511c6 0x1c2447788f709d6 0x35d205fc8fd0242)))) (q (q (q (w 0x147417c82fd049e 0x2fc26d85ef0546 0x1ac456a802502fa 0x1ad404e88f709d6) (w 0x23bc471881511fa 0x1cac384871d00c6 0x118409082d90d8a 0x18e1248189044e)) (q (w 0x1b2c48d89bb0705 0x276293837b0d92 0x2fe0e382f70391 0xb1407b80af0605) (w 0x1ed417283af0fb2 0x15541d8822b017e 0x71c32e865f0e3a 0x13ac01682d909b6))) (q (q (w 0x23d41aa876108e2 0x204445388ed10d2 0x18c30e822711be 0x1a02057c58b0b32) (w 0x48c35284150ade 0xbc417e82e5051a 0x217442b861d01be 0x2e0c20e40bf8fca)) (q (w 0xd9c23284870ada 0x2fc26d825506fe 0x1c745e485bd012e 0x1b143a387530e76) (w 0x118409082d907e6 0x1f94430886305b6 0x12bc33640978bae 0x2bc04b8355084e))))) (q (q (q (q (w 0x25e03182270b16 0x23ec43485d1138d 0x14a41e9850e815f 0x28c5c185dd0896) (w 0x159c27583b5096a 0x27ac0e380af11ea 0x1d8426d89bb124e 0x21a447d8355092e)) (q (w 0x28e46f881111da 0x26ac396819713ad 0x2ddc24283b7088e 0xb9c12680df01a6) (w 0x1d1c384873b06fe 0x219423081210a4e 0x34c2057c5d710c2 0x2fe2e8804b04f6))) (q (q (w 0x1a8405f88090ae9 0x197c30e81f5026e 0xbc417381c7005a 0x102c27f84db05f2) (w 0x1d4c20a8219084e 0x28c2eb835508c2 0x119c75840bf8ec2 0x23a427583f306f2)) (q (w 0x86405380bf0ace 0xbe417f84150816 0x1d1c3a98709038e 0x4843b084db084e) (w 0x2bc1aa85d708c2 0x18c11380970146 0xf04093830080c7 0x126402683330422)))) (q (q (q (w 0x48438482250aa6 0x12a413340978566 0x30410540a381e2 0xccc10883c1030a) (w 0x154c24c8097009a 0xacc0908709044a 0x29e4ac8634812f 0x28e13384bd0145)) (q (w 0x11fc04782810a05 0x6b423140af8782 0x28e07882670146 0x175452789f710e1) (w 0x21e424c832f02f6 0x220a05fc87b143e 0x15442da40a7814e 0x15940538491089e))) (q (q (w 0x1bdc2cc8853017e 0x287c16c871d08e2 0x220c2c5887b044e 0x28c42940bf80c6) (w 0xb6438e81210e76 0x28c339857c8147 0x162c50f887b017e 0x18c441822710a6)) (q (w 0x3062c9810c817f 0x90422b410d80c6 0x49e64f8cbb0932 0x119c23c843b0325) (w 0x17241dc8cb50e4a 0x1fa443788711c6e 0xb6438e817d0dee 0x144401284610e56)))))))) (q (q (q (q (q (q (q (w 0x48438488790a4e 0x28c1e080bd08e2 0x964398a1f10f6 0x15940128491014d) (w 0xa942888197024e 0x1c740868a1f10f6 0xb64293872b0e12 0x2fc43e84610242)) (q (w 0x21e444088531106 0x15f2012c22700c6 0x25a051c06318b2 0x21f404c8e030ace) (w 0x43450f887b0146 0x118416c87470e3a 0x21e442988750fd2 0x942eb861d044e))) (q (q (w 0xdda012c0631102 0x18ca031c4d110ae 0x43c04bc635101e 0x1344031859f0133) (w 0x2184230872b0e8e 0x88c4e0822710d2 0x2c6c30b4063804a 0x36b40db40a38b1e)) (q (w 0x231c293813d0f02 0x118439584d10146 0x42446588c31116 0x89c11189c100c6) (w 0x18d44078a4e80c7 0xd7443284bd021e 0x2184230872b0e8e 0x29e113886910d6)))) (q (q (q (w 0x3c4012832308c5 0x1f6c25f850c817f 0x3c405380f7017e 0x262031c02500c6) (w 0x1cac43588610066 0xd7443284610e8e 0x266113802510d2 0x38ec61d8593051d)) (q (w 0xdac02d87d8814f 0x16e05383c1109e 0x1dc129824f04f9 0x133c19b40bf8a0a) (w 0xf0401681c500d6 0x23ec05f88ba821b 0x213c1e080c700b6 0x89c46f8811014e))) (q (q (w 0x16e04c8063004a 0xd3c1a8808f0335 0x7b4339831d00ea 0x22cc45a88af0fea) (w 0x30ec2c583c100fa 0x1c943c340a78b1e 0x89c05340bf8f5a 0x22bc3fa821a814f)) (q (w 0x1f435189371166 0x118439586c51cbe 0x76a087c54f138e 0x1c9409e87b105fe) (w 0x77c04e41279856 0x1cac7a2809d812e 0x49c09484610e8e 0x1ca422e848b0066))))) (q (q (q (q (w 0x9405383c1017a 0x2744594127844e 0x1cac3a38127116e 0x89c019810f08c2) (w 0x18c04c805b014e 0x6543c5409d804a 0x25c05f410f9096 0x1d1c3958071021e)) (q (w 0x1b1415183c10186 0x25c459412788c2 0x6f41518127116e 0x1cac36280330916) (w 0xf0405e84610e8e 0x29c0128227013a 0x16e031809900b6 0x211c061810d017d))) (q (q (w 0x25e1e088cf1002 0x37418882770399 0x30ec03b859311ee 0x7440a8297117a) (w 0xf0423886f7119a 0x16c01280630132 0x26620283c080b7 0x16e012805b00c6)) (q (w 0x22ea031c4bd0c79 0x2c6c198409d988e 0x2fe73c89c6814f 0x139c2cf813f029d) (w 0x34c11d81610146 0x42426d82ff0f4e 0x16ac01980bf06aa 0x2162051c9c10c3a)))) (q (q (q (w 0x16c0518c4707a2 0x1322051c025013a 0x149c41385e10c3e 0x1cac2c5859f0c12) (w 0xbc41928bc90e8e 0x21843f2885d0546 0x118436289ed083e 0x94c43240dd836e)) (q (w 0x48c1b3864f05ca 0xc9415184cf0876 0x2f2442e87e5106e 0x16c30e84610d8a) (w 0x13cc17e81aa821b 0xd5415f862d083e 0x153c03e8077021a 0x11843628bc90b56))) (q (q (w 0x9404e80dd0782 0x16c30e82270146 0x28c23086c503f2 0x2d9204ec05b0c3a) (w 0x327c335824f04a6 0x29c2cf8e790ace 0x218c430885d0066 0x11843628bc90e56)) (q (w 0x216c08389c110d2 0x12c411640a3836e 0xfac65a8103043e 0x11c400e86f700ee) (w 0x218c05188590782 0x16c11387e510b6 0x53a051c025013a 0x3a4076859f0052)))))) (q (q (q (q (q (w 0x222c4e082e502c2 0xb9c17f87a701a6 0x187408488cb09b6 0x28c1aa839306aa) (w 0x42424f402980b6 0x32442040a793da 0x23c023801d00fe 0x13cc339857102ee)) (q (w 0x29c0d883c108fe 0xd54316854901b6 0xe54238865d0146 0x16c30e84610d8a) (w 0x602014c029013a 0x179c06980df097e 0x16c30e80f10a1a 0x151204ec0250052))) (q (q (w 0x1d425b845317aa 0x28e23086c51792 0xa4012809d0131 0x130c1fb851a813b) (w 0x21a053c7d90dfe 0x34c06b80a701ca 0x18bc2f384410a1a 0x1052043c0f10646)) (q (w 0x21a053c50109fe 0x9430e822701ee 0x16c04e83550052 0x18f4257842c810f) (w 0xa0c19f87290baa 0x1ae44c0833b04f6 0x2f424240c98646 0x2840648675028e)))) (q (q (q (w 0x274043832306aa 0xa402d8025044e 0x30ec2c782c0810f 0xedc362807d0e0a) (w 0x12fc09184930546 0x29428684e910b2 0xa402d861d044e 0x21c41b8869004a)) (q (w 0x9420283c101e2 0x33437f409d8052 0x38d42fb85e701a2 0x2941b5841f0e52) (w 0x1b141aa84db0346 0xd5426d854908c2 0x16c0148087013a 0xcf2014c227004a))) (q (q (w 0xa4060405b895e 0x1dc0488264810f 0x1fa443885c9196a 0xf400e887b04ce) (w 0x11c437b885310e6 0xa40128087013b 0x1f0c25f863c810f 0x286429886f01ee)) (q (w 0x3dc25384bf0f85 0x214c191809901e2 0x640128029010e 0x1e74392886a804b) (w 0x1dfa014c8570ef2 0x95c0e587810a62 0x21e230872b087a 0x266176825306ad))))) (q (q (q (q (w 0x2f72060c30b0529 0x1ae42f6827904a6 0x33c33a82e703d2 0xb1448b86f30562) (w 0xc4c10640c986aa 0x96426c869c819b 0x18b42788393038e 0x23f427583550ec2)) (q (w 0x1184362880911e2 0x13cc14083a2819f 0xd543b0822f07ca 0x30ec03c8397117a) (w 0x1fd442c88af0b1e 0x18403340d1804a 0x31244c484c1098e 0x2b2a033cd9101e2))) (q (q (w 0xb8474a84c700c2 0x296c033839313b2 0x216476c82a91b22 0x14c3fb8025019a) (w 0x40403f40618de2 0x22f41aa85c50726 0x164c45a801f00c2 0x8ac02987f70086)) (q (w 0x22dc3fa88591166 0x20b430840438de2 0x234c0a888f680c3 0x34e1f288ee80cf) (w 0x29fc06dc4471685 0x27a42de40dd8ea2 0x25cc35683c281bf 0x11cc26940e589c2)))) (q (q (q (w 0x12142708a43006a 0x3a602880bd0d5a 0xcc238865d01c9 0x40625f897281db) (w 0x41e270834303c9 0x43641f823717b6 0x41a093c1010b59 0x4e4428410782de)) (q (w 0x36209ccbdb07be 0x3662448481077e 0x5fa0a7c4370c29 0x52c1de417d82f2) (w 0x7ba0a5c0c7018a 0xb4c03c828904fe 0x138a0bfc1210cb2 0x1e416982d1055a))) (q (q (w 0x1acc0a380450342 0x31b427a40459266 0x332c22283dd07aa 0x4740e184e51486) (w 0x43405e843b0d5a 0x1ce0408073021b 0x134450e80150945 0x57401340159c02)) (q (w 0x164c61d807d186a 0x2f421d86ad0916 0x210409c87be82bb 0x1cc0ae883d0d42) (w 0xb43a986f70cbe 0x2fc040846108e2 0x3b4623883e80e7 0x1ce0408073080a))))))) (q (q (q (q (q (q (w 0x4f2093c127138d 0xf413a89c11116 0x2fc03981270782 0x3b4201ec0190b16) (w 0xf046248071020e 0x64040810d0202 0x3b4205fc35b00e7 0x41e1e08c4900e2)) (q (w 0x5bc08386ad0da1 0x2fe0808081017e 0x1cc05f814906b5 0x2fe0b381c280e7) (w 0x27041e080270875 0x32d2013c073017e 0x20fc23886f71932 0x20401388491082))) (q (q (w 0x1cc05f89c1007a 0x134c4be8014804f 0x1394521867b1996 0x3b421d842301ca) (w 0x11c41e0865d017a 0x2fc4e0803d0102 0x9c5ed802700e6 0x1ab41e040158102)) (q (w 0x5401ec16f17b6 0x1cc05f89c10102 0xac24140158032 0x32342398e9d08f6) (w 0x197407289630376 0xf0423880bd0876 0x1cc00a80bf1382 0x2040138bdb004e)))) (q (q (q (w 0x52401e40158032 0x1cc05f89c1002a 0x12fc25240158102 0x42407b888b0f8e) (w 0x9e1cc839b01e2 0x215c01385a30781 0x30ec19c877c804f 0xc4040807d00e2)) (q (w 0x221c009800d002e 0x44f0400d802a 0x22ec4fd8c248003 0x465d40139166) (w 0x155c707857a8003 0x111c6bb8182802b 0x5e090873b0b82 0x18f421884bf0741))) (q (q (w 0x1ce1318c3a8063 0x30ea05fc2051875 0x6bc61d40e5836a 0x406115820881db) (w 0x30ea086c2031875 0x8f461d412784be 0x57611c8c3a8273 0x30ea0b3cb231875)) (q (w 0x2f8461d4181837e 0x6266a78c3a830f 0x172a0c9cd5b1875 0x74c61d419b8456) (w 0x4ce0998c3a834f 0x34920d5c7691875 0x2a461d41ad8456 0x6be2668c3a8153))))) (q (q (q (q (w 0x30ea0d8c2a11875 0x8ac08a41b5878a 0x6de0dc8c3a822b 0x30ea066c0cd1875) (w 0x10c61d405380a6 0x6e635d8c3a8087 0x20b20ddc00d0049 0x6f630c861508de)) (q (w 0x218449a80470885 0x13ec2de41bf8fca 0x23c17941c38a02 0x740ba821103ee) (w 0x305416682d1008e 0x38220e4c1a1126a 0xd4460a834f0332 0x7244308801050e))) (q (q (w 0x31620ccc24b03e2 0x3ae41e141c9801a 0x1de4061813d027e 0x2164038861d0052) (w 0x10403780288397 0x1dea014c00d10a6 0x68403782d3032a 0xb4359886f10f2)) (q (w 0x18e417381bc8083 0x6560dd81210e76 0xb4c037889f021d 0xa1c02081950116) (w 0x1874162800d0052 0xa64e3802d0d66 0x147404c82e9037d 0x214c43280ef0496)))) (q (q (q (w 0x1184362800d10ba 0xa2020c02d0d36 0x18e437d402980aa 0xf6c272814903b6) (w 0x190417384d10a4a 0x13a42f98679026a 0x484384802901ea 0xa60dd800d138e)) (q (w 0x144c2df85250c35 0x122424283b7088e 0xb435982d3017a 0x9f2045c1210e12) (w 0x22a07ac07500f2 0xb9c477810f8342 0x4d614386390ba2 0x21bc0cac13d1399))) (q (q (w 0x6560ca8870837b 0xa1c43784070f86 0x197c014888310a6 0x17a0dfc00d005a) (w 0x17e27284e10942 0x1e7412b816b0ef1 0x1cfc091868f0bde 0x216402f81d3801a)) (q (w 0x6fc0dd802910ca 0x23f418c88bc83b7 0x70c0a8881503bf 0x76c14381210e76) (w 0x5460df80290a9e 0x39c0aa83290ef1 0x542073c14910ae 0x4d472f41498032)))))) (q (q (q (q (q (w 0x52402080290392 0x214a020c54f0376 0x102073c00d01ce 0x8428940418032) (w 0xc6403f859d1166 0x48438485c506de 0xba43a980a70ec2 0x1b143168571020a)) (q (w 0x387a010c35508c2 0x22dc03d808302fa 0x15c4082802111d2 0xb1c0bb81210e12) (w 0xba402582850592 0x1d840e3802d0cbe 0x1d4c05386c50c5a 0xc2010c35508c2))) (q (q (w 0x135c014885903a6 0x344298041058a 0x74c2f2403190ca 0x214c432803110b2) (w 0xc60208029001a 0x77a025c00d0141 0x86010881511c6 0x153c20283c10096)) (q (w 0x10401481bb0c02 0x58401a404b8062 0x19842d7879f0f86 0x135c006888310e6) (w 0x18042a78021058a 0xc40dd80410052 0x101405840218096 0x38dc09181148063)))) (q (q (q (w 0x10ec2f2816b02c2 0x1b1400680311dde 0xd6016893308c2 0x6402080290042) (w 0x13b42e740218b16 0x118436287b705de 0x862c880208053 0xd3c0e081730045)) (q (w 0x136c10e8c1506a2 0x1cec0e1802d0d66 0x1d3a011c2870242 0x1b3c359865f03a2) (w 0x3471b404186aa 0x9436381ca8097 0x215c0168933001a 0x20e1b18d4c80ff))) (q (q (w 0x17bc174824f16c9 0x1bbc02680830e3e 0x26403f886b0a7e 0xb6c431885310ca) (w 0x1b14006885d10c2 0x84195871d08c2 0x1fe18c88b4809b 0x26d417781610f59)) (q (w 0x1fc2758023012e 0x1cec14381c3058a 0x3450f81790242 0xecc47440238042) (w 0x12f406f80230107 0x48439d8e11046a 0x8e02682870042 0x112c215852907d1))))) (q (q (q (q (w 0xfbc2ee83e70712 0x21ec50f86bd0dde 0x21e4441887d10e2 0xcac38e82c50fd2) (w 0x48439d82870386 0x13ac18c88b2812f 0xa1c0e181790106 0x182050c1210e76)) (q (w 0x16f42ea85c1088e 0x1cec04b80670142 0x340dd82870242 0x8e011804d0042) (w 0x25b42ed83b902bd 0x11a4030888115aa 0x17542b58569088e 0x287c35e89f70b82))) (q (q (w 0x21e443e887110f6 0x70c38482c50fd2 0x19e090873b050e 0x1fe402807f11e1) (w 0x111c2ea80610375 0x1fc05085c10b7a 0x48439d82870386 0x84011804d00ce)) (q (w 0x1b02011c019001a 0x7c0f786810512 0x1a8c174881b0422 0x3bc0d085270a56) (w 0x1adc431885310ca 0x1f9442e886105b6 0x118436282c5001a 0x1cec384802d0d36)))) (q (q (q (w 0x13601180210242 0x1afc200859d1975 0x21e443e887b143e 0xb9c0454067858a) (w 0x23c447381990342 0x70c35984610d8a 0x134033873b050e 0x1c24195871d0046)) (q (w 0x84016869b0242 0x145c47a8601001a 0x8c026806711e2 0x484384832b0e3a) (w 0x34010802d0d36 0x10041ba8c1480ff 0x22e14384ad0342 0x15940858eab1391))) (q (q (w 0x206c1358185033e 0x268c12586390132 0xd4404588e9061e 0x1b342568387069e) (w 0x70c033807f03da 0xb14006804d050e 0x1a6c230872b0d8a 0x1cec384802d0d66)) (q (w 0x84195871d0242 0x214a026c61d0046 0xb434d800d00ce 0xcac38e81210e12) (w 0x132033c0230042 0x109442c404d8032 0x219443589e10dde 0x1c2443082db10c6))))))))) (q (q (q (q (q (q (q (q (w 0x84195871d0242 0xe5203fc04d0046 0xb1400688f1026a 0x8c01084610d8a) (w 0x25e03f804d00ce 0xa1c0f6808b01a5 0x22c00c80968117 0x8c033804d00fe)) (q (w 0x8e016869b0d66 0x12bc26581230769 0x13942708779027e 0x1cac42c81d3085e) (w 0x159c429885708c2 0x34010886310d6 0x19e0068226809b 0x8a03fc175070d))) (q (q (w 0xd9c135402380ce 0x2b9c00a40678ace 0x25e0118021058a 0x1ca2050c1bb07c2) (w 0x34e04b80b186e6 0x136050804d10c9 0x1a6c03c80c50935 0x68402282e905da)) (q (w 0x218431c851d005a 0x214c125885d0fca 0x1cac13540df801a 0x147423082e906ce) (w 0x3be28b824b0c72 0x34c43441058a16 0x8442b80230a2e 0x134432800d10a6)))) (q (q (q (w 0x159c08280de81a7 0x8c02680d310d6 0x214c01088630fca 0x1360738865001a) (w 0x1f0c18b80ff10e5 0x21ec43e804d0046 0x197c23087531106 0x8423886f7005a)) (q (w 0x2844378195001a 0x58411040d3801a 0x1f343dc803a81bf 0x37c3ed87d30faa) (w 0x134011802706d6 0x2840dd860101a6 0x1e5401d40df8042 0xe3405387af0f62))) (q (q (w 0x1d4c06f802906aa 0x2840dd860108c2 0x84011804d01a6 0x25c26b80b08053) (w 0x6ec0108023058a 0x640148023006a 0x2c6a014c57d0047 0x9fc1b8403589a2)) (q (w 0x8741668217048a 0xee01686b309b6 0x1360f382431269 0x87401d83610e15) (w 0x166416d870109b6 0x1f94300861d0046 0x1cec38481a110ba 0xb434d804d0242))))) (q (q (q (q (w 0x3442988610376 0x201dc02110c6 0x21e450f81ed0342 0x1c7438487e910f6) (w 0x1cec14381c30656 0xa1c08740018242 0xec014409785ce 0x1e1c01a89a28077)) (q (w 0x42fe81a109b6 0x840068c150052 0x1184362861d0046 0xd601d802d0d66) (w 0xd417389950045 0x5201ac0270376 0xd4321855715b2 0x8c01082c50e52))) (q (q (w 0x154011858d0376 0x22043b5817a802b 0x133c1448290806b 0x1c6429b81a507da) (w 0xd9c58681850c9e 0x1184362837b06c6 0x16f201dc1210e12 0x156090873b1606)) (q (w 0x4256861f1975 0x1c7443d817b143e 0x102000c2870656 0x182020c8e7012e) (w 0x111c16286bd0baa 0x287c14385c1006a 0x48439d800d10a6 0xea030c021002a)))) (q (q (q (w 0x5943bc860500d6 0x16641bd812304c2 0x1f9423086c50046 0x54435885710ba) (w 0xee00680250c02 0x47408382c900a9 0x1f0442c8b1910b6 0xb9c177879d05ca)) (q (w 0x8c00680250076 0x215c03084710dee 0x218401082db10c6 0xe5201dc01510d6) (w 0x404588f70082 0x1b14162800d0076 0xb4359869b08c2 0x640148021002a))) (q (q (w 0x10ec03687788003 0x48c13082e502ca 0x1b14000802306f6 0x214c42b801508c2) (w 0x16c0a1403b801a 0xb9430a814f0246 0xec17382ef0f3a 0x11843a98001004a)) (q (w 0x21ac006885310ae 0x27201dc023002a 0x1ca4162800d014a 0x3d2020c0010042) (w 0x23bc49a804d048a 0x23dc40a88e31df6 0x8400a802d0d36 0x5602080290076)))))) (q (q (q (q (q (w 0x601480010061 0x15c46ca82e513c9 0x8c006802709ee 0x1184362862d06aa) (w 0xec02080150002 0x8a000c0190052 0x2ba000c0010b1a 0xab412d4015844a)) (q (w 0x11fc26d820f04a6 0x3dc1a9837d0bde 0x1a6c1a7814c8043 0x92c016851d0c72) (w 0x19a013c1ed0047 0x13ac00a40298566 0x3dc3258353124e 0x1efc1b686c50042))) (q (q (w 0x210c350884708c2 0x3441c88370fc2 0x3ae422440158002 0x122422883c707aa) (w 0x104a018c4850e72 0x344298871037a 0x117a01dc02d1266 0x10fc26e84af097a)) (q (w 0xb6c09e80dd0f82 0x1c44e3877910c6 0x11843a9838b10b2 0x2f401d81210e76) (w 0x5406680530062 0x3402140418376 0x843e940438716 0x9c43ed402191a6)))) (q (q (q (w 0x137425784bd0022 0x8427580dd087e 0x24cc367838b027a 0x1cec2308753005a) (w 0x36c319404d8242 0x37426e84a105c6 0x41a02ac1210e76 0x3d642758055097e)) (q (w 0xec0208043009a 0x3340298031017a 0xee0dd8015138e 0xf0403881eb1369) (w 0x2f401d88b30716 0x5402980cd0062 0x134401040318376 0x13742e186a907e2))) (q (q (w 0xedc1ea8197138e 0x18a422a863f0892 0x121439c862b0912 0x5402980cd001a) (w 0x1122010c0310376 0x4f45348579105a 0xf0a01dc38b0786 0xd9417184dd09a2)) (q (w 0x2f406a803b0d8e 0x5401689330042 0x268a010c0310376 0x1c41c98787027a) (w 0x218400688790716 0xc4010891f1166 0x12f40674015802a 0x21f402a807b00e2))))) (q (q (q (q (w 0x23a445b8865001a 0x271c041836d13d6 0x540dd80011096 0xe4c09e81588043) (w 0x22dc010859f1856 0x212c44f887d10ca 0x56000800d002a 0x1862010c0010345)) (q (w 0xc8c141882d05ae 0x840dd83e10bce 0xcc0944021802a 0x1c43bb80318c42) (w 0x3441e883f004a 0x9601080150002 0xee3bf865b1169 0xfac37b80b50191))) (q (q (w 0x1e0c3c48109039a 0xec03883550f02 0xb8c223804b1862 0x19e426e8a971d9e) (w 0x271c019838b0062 0x6ec0128021002a 0x227c0188c2a804b 0x540dd8025116e)) (q (w 0xb8c26e40158042 0x30dc00a40218646 0x1f44ec851c804b 0x34012813d075a) (w 0x106c00a81c91cf2 0x3a4c09f4015802a 0x18e409182e709ca 0x9609e800d0a3a)))) (q (q (q (w 0x72401dc3f50029 0x940b587928083 0x9617d8c37027a 0x9470485a70749) (w 0x7b4197826b0aca 0x8c1a7835306a2 0x147431c8761056e 0x1041258e7900fe)) (q (w 0x180400a850b0002 0x1cec1b686991376 0x397c01d81bb0242 0x9c44d40238076) (w 0x215c44f83f50b22 0x8c3f7889110de 0x400680150a16 0x8e2be80158032))) (q (q (w 0xdda000c0011789 0x22f400884af01a2 0x54006885902b6 0x1f423087530d8a) (w 0x6ec01181c90002 0x26a000c0150b1a 0x54006800100fa 0x542c6838b0046)) (q (w 0x1062006c32d0003 0x14fc48140118c8e 0x2754344401591da 0x212447a88f704de) (w 0x23ea011c4610e8e 0x6242dd4015802a 0x73c012c0011bea 0xd2400040278002))))))) (q (q (q (q (q (q (w 0x10627588ee8077 0x2021c2930001 0xa6c000404b8532 0x14e0ff8000809b) (w 0x202ac2070001 0x46c000405b817e 0x19e08c800080c3 0x2035c1170001)) (q (w 0xd14000406d8682 0x20e1a5800080ff 0x7da045c3470001 0xa7c0004097801a) (w 0x27605b80008137 0x2050c10d0001 0x32c00040a5853a 0x2be5cc8000814f))) (q (q (w 0x2058cbef0001 0x340f940b582ce 0x2fe2a58000816f 0x2064c95d0001) (w 0x1bf400040cb82ae 0x33e2d28000819b 0x2068c00d09c5 0x108400040d38336)) (q (w 0x376312800081b7 0x206fc1a70001 0x6ac00040e795da 0x3de303800081eb) (w 0x207fc1ad0001 0x199400040a98152 0x41e16e8000820b 0x2017c02f0001)))) (q (q (q (w 0xb7c0004109873a 0x17602e80008217 0x2027c04f0001 0x19c4000410d83b2) (w 0x4560d78000821f 0xc1208bc1b10001 0x6a40004119801a 0x48e0da80008237)) (q (w 0x16ca04fc09f0001 0x54c0004129801a 0x50e3918000826b 0x20a4c18d0001) (w 0xc000414d9e86 0x2e00580008007 0x20a7c48f0001 0x3429640b98172))) (q (q (w 0x6089800082a3 0x162006c00d0089 0x1702022c14f098e 0x31404780910702) (w 0x135455580fc8227 0x80207ec3230a2a 0xc8c07e85ff08fa 0x4ea07ec4d50b06)) (q (w 0xd5c01a414f8b9a 0x1b1409d814f0482 0x2664085403588c2 0x17d4085414f8626) (w 0x5563b988ec82a7 0x5542eb843311dd 0x12e02585c682af 0x566423853f10a1))))) (q (q (q (q (w 0x211c4208b0f107d 0x231c58788b682bf 0x4403f416591d2 0x1ec0a841678162) (w 0x1214363812482e7 0x52c3888af6824b 0x40c0a84177899e 0x54677284b28207)) (q (w 0x23dc18884eb0205 0x1dc1b689eb11de 0x27400181228207 0xf0407880828007) (w 0x5ca02ec0bd00ba 0x116c63a408389d6 0xec0b9c05b0246 0x1642544179816a))) (q (q (w 0x1cb40204059897a 0x54045827b002e 0x56090873b0046 0x57400bc0bf0709) (w 0x111c02c857d002a 0xec0f1805b18ea 0x5605a81790012 0x10625c83a7094d)) (q (w 0x113439480cd0229 0x10419184631556 0x12a420684dc8083 0x5600a8040817f) (w 0x22a066c5b510f5 0x271c091857d0096 0x44045404b813a 0x271c02580090afa)))) (q (q (q (w 0x14fc4624011813a 0x15a025c8c3119a 0x48c050808b015a 0x40c097878680af) (w 0x27ac03d8f5900e2 0x2c3c3b2407b86da 0x12e02588c6815b 0x592004c009002d)) (q (w 0x240398f5900f6 0x12c0a8836d13d6 0x592004c9c703c6 0x240118439015a) (w 0x27ac0f181510096 0x15c2be89c706da 0x2601d80150022 0x38409a83c91555))) (q (q (w 0x49c6bf805b0116 0x4604e810f0322 0xd7a00bc6ad0521 0x214442580238326) (w 0xe1417380171082 0x442b1827b0572 0x540878191024e 0x1ca404e81e30012)) (q (w 0x434091401180b6 0x18d45608c56802f 0x2400a805b0066 0x2104011885080af) (w 0x3d1429380868047 0xb9c14881450b92 0x3c5c1db81e10852 0x122401c854709ba)))))) (q (q (q (q (q (w 0x1bdc4aa8e2d1b72 0x10ec148403988e2 0x16c05080390a92 0x22c13d802301da) (w 0x2e4555844701be 0x15c00b81e30066 0x2402d87290022 0x5844d74015802a)) (q (w 0x5e6dc8cdf01d6 0x9ec00b84ef081d 0x37c04581d703aa 0x9040508aab073e) (w 0x11843628015026a 0x262be80090022 0x1efc4288b19107d 0x4642086a11092))) (q (q (w 0x212a004c0090075 0x41a00ac84902b2 0x5e25e86351582 0x1e2c3c4853f0f0d) (w 0x10ec08e80239d9a 0x540a883c100e2 0x3c42be8017802e 0xe602d800903c6)) (q (w 0x212202bc0ab0a71 0x62c01f407382be 0x171c39282c300ae 0x340a01fc419061a) (w 0x15e09e89531d12 0xfc0a880710046 0xf04039843b017a 0x15f41b689eb01e2)))) (q (q (q (w 0x78c02d809d0072 0x97403f40398012 0x2401c8067097a 0x21243698850807f) (w 0x105c0594067909e 0x84c0338131025a 0x114c05b86690422 0xaac00b8175008e)) (q (w 0xf04089801d01ee 0x1974230866f01e2 0x271c090873b08e2 0x1ac01f81370072) (w 0x59a01fc57d0012 0x271c01c8067822e 0x2c42bc848480d7 0xf0405e843b00ae))) (q (q (w 0xe400480f10022 0xfc4e384710dee 0x328201cc57d00d6 0x12f431a83590822) (w 0x328201fc32301fa 0x1ca401f4057953e 0x158a01fc039138e 0x5840158577137e)) (q (w 0xf0405e843b0912 0x43408f81230d42 0xe403680a101e2 0x271c004803f0e52) (w 0x18cc1e484848057 0xf0405e803300fe 0xc9c0c0406b81e2 0x3a2405d83c715ca))))) (q (q (q (q (w 0x8ec03f804d129a 0x44074843b0912 0x1bdc1e080bd00d6 0xac00480f108e2) (w 0x1ca4086803f0066 0x2600c8039138e 0x27467c81b90321 0x5bc03880228023)) (q (w 0x942be81510022 0x271c00481e3013a 0x6240c840118076 0x1d42015c10f013a) (w 0xea01cc32319ca 0x4600480110056 0x338c2be83210029 0x78c02d809d004a))) (q (q (w 0x5600880f10012 0x54004802700bd 0xf0421d8bda802b 0x3c401e8014804b) (w 0x68a00ac57d0022 0x3c40b683c10876 0x2400a857d0022 0x960188024804f)) (q (w 0x442be816d01e2 0x460048015004e 0x4fc0b9815d006d 0x12e40f280710046) (w 0x1a40f184bd02a2 0x12ec01d809d097e 0x15f44e380b5017e 0x3c40f18016802b)))) (q (q (q (w 0x19a00bc015138e 0x148200bc017138e 0x127422884dd0942 0x3c41e080bd090a) (w 0x15f400a8009002e 0x12ac31f82e2802b 0xaec0448170802f 0xf64268861900d2)) (q (w 0x137427283a907ae 0x57422c8017033a 0x4400481170d8e 0x4601d80b5002a) (w 0xb8c00b847514fd 0xf5c22c40178956 0x67426e83ab0a86 0x240088017802e))) (q (q (w 0xeec0924011802a 0x4400a800901e2 0x15f400a8009002e 0x139407181dc8023) (w 0x179c1418039069a 0x441f080210646 0x1fcc53f40158012 0x5c1e4808a802f)) (q (w 0x15f401984dd05c6 0x5e0048011002a 0xf1a010c1e30075 0x12244a781611d12) (w 0xcc05e84e109ba 0x5c07880250782 0x24008857d002a 0x55c2df40098032)))))))) (q (q (q (q (q (w 0x61c223827b0b82 0x2840b9805918ea 0x2402081210e76 0x26a008c9c70076) (w 0x2404580430b8e 0x8a00ac09d138e 0x29940e28137027a 0x35c08180f505ce)) (q (w 0x12c00c80a90036 0x244e3802d0d9e 0x1e3c28f8786802f 0x26a404187848037) (w 0x136c0e2801b027a 0x36c06a819705ce 0x5c091808d01ce 0x249c4f58077019a))) (q (q (w 0x204025815106da 0x78c00880a9138e 0x2400c80150142 0x4601d8009020a) (w 0x27400180c10321 0x4401d8009029e 0x741e040038afa 0x2409c81328023)) (q (w 0x56001806d0142 0x1fa00bc2410635 0x389c1e0401b802a 0x39401a82e7003b) (w 0x5c09d40238102 0x5e01686cf003a 0x8c0a680610c55 0x5407883c1017a)))) (q (q (q (w 0x9ec00180a50086 0x6400489c70036 0x15f400a8009019e 0x21c424a877a803b) (w 0x5c120887b1106 0x20400c81b70276 0x544e380a901e2 0x13c0a982d50006)) (q (w 0x7404d814f0196 0xfd42be801b0012 0x30dc0b183148007 0x240b7848c8013) (w 0x14c0c88c3704da 0xc79f800300aa 0x316400140098076 0x5e61b8002802b))) (q (q (w 0x4a200dc2471035 0x6a00ec2150d16 0x8400dc36d0d32 0xba4166402398b2) (w 0x8c72f402584fe 0x2600480238006 0xa9c2c5800f0201 0x3e01d808b0c1a)) (q (w 0x5ea013c58b0011 0x31c0f7827f0bb6 0xfc42cd817f0226 0x21ec35f81a10a5e) (w 0x220441c87e910ea 0x1cec1b6892710f2 0x8c4192402b8242 0xd60018da50063))))) (q (q (q (q (w 0x2f544a38289096d 0xde40288f511a6 0x14ec27e87f50b35 0x24d403e803707e2) (w 0x1964012836d0d32 0x55438040378242 0x17bc192821111be 0xdc0ba822f043a)) (q (w 0x1cec1b689270b32 0xa240fd40378242 0x233c4768947064a 0xd401280371002) (w 0xc09086590c3a 0x12642b285b6806b 0xc01a8bc48073 0x3c30e80270056))) (q (q (w 0xe5a007c0030012 0x24001800f00fa 0x2f3426782d0801f 0x22bc3fa8025064a) (w 0x48432c8c590a32 0xb3201ac07500fa 0x50201ec27f05d6 0x126426f82190fea)) (q (w 0x13ac144896d03de 0x1f445a8013115e 0xdb4493803d00f2 0x684090873b0cb2) (w 0x3af40018e3b0006 0x1242c040138006 0x12640c1801f0ade 0x9c0098bc4803f)))) (q (q (q (w 0xef201ec00f0006 0x6844f08511079e 0x8940f7801e807f 0xb441698093055a) (w 0xfc41e781770782 0x22bc3fa84eb1d6e 0x1f403a88b5117a 0x18042cc81a100f2)) (q (w 0x48432c836d124e 0x9c0018ebd0006 0x2f14004803d001e 0x3d4a004c0190006) (w 0x8c00180090192 0x3fc15e8ec6801f 0xf3c0a5401f831e 0x9e0d084de8047))) (q (q (w 0x3a01ecebd0005 0x31428340418b16 0x12e5e280028093 0x1be2026c0c90709) (w 0x161c43d405984e6 0x1e2404b80590422 0x1a4c370803f09d6 0x1f4037800507fa)) (q (w 0x5d40d0804900f2 0x1b140048027008e 0x19641b6892708c2 0x4c001803d0242) (w 0x2c00f0082 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120408805539979),(1,1589294),(2,5111736731177909781531074396291104),(4,8486376072301742604403),(5,136901479989383),(6,130870426294833415283015702),(7,8855473089959722958963),(8,2147696647),(9,76171477274750967606042679),(10,13020692544),(11,1589392),(12,33),(13,8486321991165344604202),(14,269902968788015713165857013770),(15,1139542662825025583),(16,1261611),(17,31737180776745326921048074),(18,11437499275394888933414),(19,463901001410535466),(20,500916415729224516758209594190558925291554),(21,5030617007164318820396362742890543),(22,432),(23,12281856078),(24,4464404830053214773280),(25,14832844914),(26,5030513005691289273640141615054880),(27,2765620475704093192190727085974097595719794720),(28,76473708486397017264545834),(29,1392794),(30,15436628070),(32,8671005649222627442803),(33,12282405043),(34,139102919155869),(36,1396179110094749715),(37,13020610614),(38,106115020226714),(39,16980041901),(40,195),(41,15772000427),(42,15771984011),(43,1067481769313001682),(46,1121496923938938912),(48,14698111115),(49,1139539913039429746),(50,1135043453391888462),(64,1581239),(66,12281446447),(69,1458330),(75,1342130966025822218),(76,11806425149669825126432),(79,8117387135535851716723),(81,2535600812171509643803119939895302),(83,101167351931027),(87,15771869323),(92,16107061360),(101,100617327837352),(104,4206091864025759563782),(105,126456119320623),(108,891812791979130994),(110,86322065752142),(119,2535581007550097857085773581664288),(124,16980123805),(125,873786298908942450),(127,128654807236655),(132,136901479964807),(133,136901547188390),(136,833228057832972320),(140,1139516820677861423),(141,14631190684),(144,420),(161,1139516819335487633),(163,157232310468630),(164,136901480063111),(165,23576710133417695477161994),(173,1139547611097129038),(194,14905419600110310195234),(217,139103925969053),(238,115460936196248),(269,500916249596007452945182747851300016693282),(270,35737886392352),(274,1612345298024603689),(276,1080969468920078383),(308,626472924366146525223168966825),(328,30790016974870),(347,202317723639856),(378,1116976275706552375),(387,954875284209197191),(399,136902151151663),(401,14698569842),(438,424),(451,11142914320168420458531),(456,122414291183444772698456086),(478,1468216364308684806),(480,2147696662),(484,134704335839346),(504,517972787932479526),(509,121510666264714),(510,1841990940500246534),(511,544999334170386520),(522,1711436585663037500),(526,563016481593196636),(541,10200997911),(553,1751918947952836614),(560,413),(589,411077715827796721407849408258558233034758),(601,8634112117639532363818),(602,563013732679901244),(603,222654259019794),(610,139103993290957),(651,4464621008333423632416),(654,508942496047685664),(666,111234457600773039487164461),(667,891425031574052344718489354278),(670,136904701305001),(678,105563317198881),(686,563013732679901276),(706,1139547061341233267),(708,2957639),(717,20605366676720917908702815054700265506),(728,1135041808352469107),(735,63779392602162),(757,1062978718233084019),(759,35738154827808),(760,1121502421430042769),(789,8486484141098331586675),(796,508942495779250208),(812,3449143),(819,14499591230488700059682),(844,3481903),(845,3547439),(849,11806425149670160719904),(857,3547447),(867,1139547611030405333),(871,3547457),(882,891425033308082321392344514600),(892,136902151151792),(900,3449191),(914,139101241286801),(918,13651153631026661179442),(924,1080992019109970070),(925,3449203),(926,11142698173774585741350),(1019,80273610948686),(1027,1134992873239355453),(1166,13872496542763753201752),(1171,3481959),(1177,3547423),(1179,11806425149669892284448),(1182,1468222412025290758),(1192,126457864577158),(1237,13208413754460270542886),(1277,1134973634403524686),(1370,1040432681274515591),(1372,109413756493959),(1497,139103993299117),(1506,12214255663),(1521,106114483224721),(1547,29922832695026112912244742),(1563,1179695),(1580,12885426223),(1599,111225640025577860217970735),(1620,139104932954293),(1660,136902151151776),(1661,13208386729564038815782),(1684,16980476123),(1736,98967590600782),(1737,1035927975088218151),(1771,5903665253400680947805),(1839,16107044911),(1843,80273610948655),(1860,119857237680263),(1883,108203104088588605979025455),(1906,1135039063197065294),(1951,131957100691503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575758 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x14dc38887f508a5 0x31641228243182e 0x12403c807d00ea 0xdb449385990556) (w 0x1be40d081210cb2 0x4c30080050482 0xf4020800f0012 0xdc01540058006)) (q (w 0x8601080268027 0x1f42b2822f0965 0x13400980031952 0x1430e80210482) (w 0x3c004803d0342 0xc5e280030082 0xf340a540058032 0x22ec3fa83ff1356))) (q (q (w 0x68418f8e5f00ca 0x1f41b689271166 0x3c42c580750782 0x1f441f8003000a) (w 0x2f8c6c840098006 0x24f44d5400f8be2 0x3c03288bb123a 0x1fd40b483fd0dc2)) (q (w 0x68472f877f0f4a 0x2406180c51166 0x11843a3801100fa 0x1bc1e0836d124e) (w 0x14078858b00ea 0xc03e883f0006 0x2641b1801c8013 0x23a428e80ef0036)))) (q (q (q (w 0x200446788ef10f2 0x4e23086c50a9e 0x1a8c12580990935 0x397c45787f5004a) (w 0x1d400981a118b2 0x1f41e08011018a 0x1b14004800501e2 0x19641b6869908c2)) (q (w 0x2f14001858b0242 0xb2c24d40098006 0x50a008c09905d2 0x84404b401382d2) (w 0x4c62c873d0d46 0x1e943fa84b70d2a 0x1d46c98e5f0efe 0x1a6406180c500de))) (q (q (w 0x11841b683c10d8a 0x3c4001807d0b16 0x12c004854f000a 0x3adc01183f08013) (w 0xf40d088b50fea 0xf0403e836d124e 0x14078800900ea 0x166c1f840058006)) (q (w 0x5d41c387e88013 0xc0028bc48037 0x24dc008851c800b 0x22bc43888b70452) (w 0x1f403c83c1018a 0x1a6c00d84610d8a 0x14d40c24011805a 0x1143e4401d8e2e))))) (q (q (q (q (w 0xe4407988ad0076 0x264174801d096e 0x22dc49b85170a3a 0x1b1403e88af10e2) (w 0x6c49984610e56 0x514078802d0d36 0xc002850b0022 0x22ec01880348023)) (q (w 0x4200ec07d10e2 0x22a008c0050b1a 0xb3c0a3827b01e2 0xe143d282e70186) (w 0x24cc35981190026 0x1634016801f186e 0x14001807d0022 0x142c88003178a))) (q (q (w 0x4e2c880048023 0x3e0b78cf9001d 0x22f477280ef18b2 0x30dc03e8e5f0fea) (w 0xc00880050a16 0x58c04f401f8026 0x30dc078812b0f92 0x1382010c4af0006)) (q (w 0xf0406187a502d2 0x105400e8c370042 0x12bc230875300ca 0x22f445d8ee5083a) (w 0x4c008801f00fa 0x12c002858d0006 0x4603e8002800b 0x4e03080550075)))) (q (q (q (w 0xa00ec0af100d 0x9a200fc005010a 0xc1c73380010626 0xc06984c50d8e) (w 0x15fc1fd85ea8003 0x399c00580531766 0x174315400b81a6 0x4005800700aa)) (q (w 0x142c8800301a6 0x16c439c86108003 0x399c084814901ae 0x1e00180d30026) (w 0x16c439c81110c25 0x2e084814901ae 0x18ac733805500b9 0x316406980070016))) (q (q (w 0x1404085910002 0x60018e5f0006 0xadc459821b1175 0x1a6c395807d0036) (w 0x118431c851d0496 0xc0408c59005a 0x164400080050a9e 0x60018e5f0c3a)) (q (w 0x1fdc06b8ab90911 0x24dc173807d003a 0x397c01686cf0d46 0x140698001010a) (w 0xa2000c5910006 0x118431c851d0e56 0x22f44388229116a 0x32c07f40078fea)))))) (q (q (q (q (q (w 0x44003400b809e 0x204285853d0016 0x1430080010006 0x1e00080031e7e) (w 0x1fdc2ae80dd1bad 0x2ad44fd88bd100e 0x1e9439280a702d6 0x14743bf82e705fe)) (q (w 0x22ec45a806f0c72 0xc002801f00fa 0x1e92005c0070002 0xbfc3bf8ee50e4a) (w 0x22cc45d806f18fe 0x1cac042863900fa 0x14003800b08c2 0xc72f80010006))) (q (q (w 0x56a003c58d0003 0x2e00080050022 0x14dc1e785890779 0x1e411883f119f6) (w 0x484384824509d6 0x42c38986e48027 0xd8c17382250cce 0x18042f7821d06ce)) (q (w 0x13ac00981210e12 0x1fd443888b5117a 0x2c00888b3115e 0xc300858b000e) (w 0x42cc80050102 0x254049872c8017 0x1cec1e080790146 0x2442df40138242)))) (q (q (q (w 0x1e4051401b811e 0x2009c0130036 0x8c4004401b8b16 0x8cc67d4009845e) (w 0x10c2de80390c06 0x8742c280ff04f6 0x22f445a84eb0012 0x22cc45787f51176)) (q (w 0x484384873b0022 0xc00080050036 0x600f800b000e 0x1fd445d80650025) (w 0x430e807d115e 0x64001800b003e 0x13744a880d88003 0x4008802e800b))) (q (q (w 0x1e94177883e800f 0x2e006802c8013 0x1e9441f88b30186 0x3600180010022) (w 0x2e42c6800b1165 0x20fc004843b0c72 0x5400180010022 0x1e00380030a9a)) (q (w 0x156c01d8e890009 0x3e403180330c6a 0x400385910102 0xc8c25e8056800b) (w 0xf240ee40099a52 0xcc31980810236 0x400281b30012 0x2040064005800e))))) (q (q (w 0x30da004c591000e 0x1c0018011001e 0x178c15784b48017 0xf0403c807501a2) (w 0x22d445e88b70522 0x10ec00888bb05ea 0x2c0018009000a 0x2045e280010b1a)) (w 0x20400680070006 0x3ea001c019000e 0x5c001800102d6 0xa2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h79 h94 h95 h103 h107 h108 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2575758 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4005,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1059,(R u34 Z1906 34),Z3071⟩,⟨⟨(R u7 Z363 7),Z4077,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1242,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3489⟩,⟨⟨(R u15 Z630 15),Z4166,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1415,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),Z1649,Z2794,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4021,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1109 82),Z1959,Z3196⟩,⟨⟨(R u65 Z441 65),Z4097,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,Z2320,Z3553⟩,⟨(R Z667 u79 79),Z1439,Z2636,Z3808⟩,⟨Z935,(R u34 (R Z1729 u2 2) 34),(R Z2880 u55 55),Z3926⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4040,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,Z2056,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z517 15),Z4126,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1329 82),Z2361,Z3604⟩,⟨(R Z723 u94 94),Z1490,Z2691,Z3847⟩,⟨(R u18 Z971 18),(R u107 Z1780 107),(R (R Z2938 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z281,Z4059,Z281,Z281⟩,Z1214,Z2115,Z3341⟩,⟨⟨Z586,Z4150,Z586,Z586⟩,(R (R Z1390 u95 95) u123 123),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3651⟩,⟨(R u112 Z816 112),Z1512,(R u119 Z2739 119),Z3881⟩,⟨Z1021,(R Z1850 u108 108),Z2977,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,(R u34 Z1917 34),(R Z3093 u59 59)⟩,⟨⟨(R Z402 u71 71),Z4083,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1251,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3496⟩,⟨(R u15 Z634 15),Z1423,(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨(R u82 Z906 82),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2805,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1126 u94 94),Z2011,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z449 65),Z4101,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z674,Z1444,Z2653,Z3823⟩,⟨Z940,(R u98 Z1735 98),(R u119 Z2891 119),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4045,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1190,Z2070,Z3317⟩,⟨⟨(R Z536 u43 43),Z4130,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1344,(R u112 Z2367 112),Z3616⟩,⟨Z777,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2695,Z3860⟩,⟨(R u18 Z983 18),Z1799,Z2958,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4063,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1223,(R u34 Z2125 34),Z3412⟩,⟨⟨(R Z614 u108 108),Z4154,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1395,Z2488,Z3686⟩,⟨Z820,Z1516,Z2756,Z3885⟩,⟨Z1032,Z1860,Z2991,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),(R u98 Z1937 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4089,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1260,Z2276,Z3517⟩,⟨Z651,Z1427,(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2843 119) 127),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u7 Z1135 7),Z2027,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z471,(R Z4107 u103 103),Z471,Z471⟩,(R u18 Z1297 18),Z2335,Z3578⟩,⟨Z695,Z1453,Z2664,Z3829⟩,⟨Z951,(R u98 Z1740 98),Z2901,Z3936⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4049,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,(R u107 Z2091 107),Z3324⟩,⟨⟨(R u107 Z547 107),Z4142,(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1366 u31 31) u59 59),(R u112 Z2371 112),Z3620⟩,⟨(R u15 Z782 15),Z1502,Z2710,Z3868⟩,⟨(R u82 Z999 82),(R u34 Z1810 34),(R Z2962 u123 123),Z3955⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),(R Z4067 u103 103),(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1227,(R u34 Z2137 34),Z3458⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,Z1401,Z2513,Z3735⟩,⟨(R Z824 u79 79),Z1525,Z2767,Z3898⟩,⟨Z1043,Z1877,Z2997,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4017,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1089 18),(R u98 Z1944 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z429,Z4093,Z429,Z429⟩,Z1267,(R Z2302 u61 61),Z3540⟩,⟨Z663,Z1433,(R u119 Z2626 119),Z3800⟩,⟨Z922,(R u98 (R u65 Z1692 65) 98),Z2859,Z3922⟩⟩,⟨⟨⟨Z175,Z4035,Z175,Z175⟩,(R u119 Z1159 119),(R u112 Z2052 112),(R u63 Z3235 63)⟩,⟨⟨(R Z509 u66 66),(R Z4111 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1316 82),(R u112 Z2356 112),Z3591⟩,⟨(R Z718 u94 94),(R (R Z1469 u31 31) u61 61),Z2678,Z3835⟩,⟨Z963,Z1752,Z2922,Z3941⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4053 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1205,(R u107 Z2102 107),Z3333⟩,⟨⟨(R Z559 u79 79),Z4146,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1375,(R u63 (R u15 Z2402 15) 63),Z3639⟩,⟨Z791,Z1507,(R (R Z2726 u55 55) u61 61),Z3876⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),Z2968,Z3959⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4073,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1231,(R u98 Z2160 98),Z3464⟩,⟨⟨(R u15 Z622 15),Z4162,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1407,Z2541,Z3741⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1628 u31 31),Z2779,Z3902⟩,⟨Z1051,(R Z1899 u103 103),Z3013,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1063,(R u34 Z1910 34),Z3086⟩,⟨⟨Z398,Z4078,Z398,Z398⟩,Z1245,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3491⟩,⟨⟨(R u15 Z631 15),Z4167,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1418,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨(R u18 Z890 18),(R (R Z1653 u94 94) u95 95),Z2799,Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4022 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1114 82),(R u7 Z1962 7),Z3197⟩,⟨⟨(R u65 Z443 65),Z4098,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,(R (R Z2323 u111 111) u125 125),Z3555⟩,⟨(R Z668 u79 79),Z1440,(R Z2644 u123 123),Z3810⟩,⟨Z936,(R u98 Z1730 98),(R Z2881 u55 55),Z3927⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,Z1184,(R u112 Z2057 112),(R u63 Z3269 63)⟩,⟨⟨(R u15 Z518 15),Z4127,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1334 82),Z2362,Z3613⟩,⟨(R u15 (R u7 Z729 7) 15),(R (R Z1494 u94 94) u95 95),Z2692,Z3849⟩,⟨(R u18 Z972 18),(R u107 Z1781 107),Z2946,Z3946⟩⟩,⟨⟨⟨Z282,Z4060,Z282,Z282⟩,Z1216,Z2117,Z3351⟩,⟨⟨Z597,Z4151,Z597,Z597⟩,(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3668⟩,⟨Z817,Z1513,(R Z2751 u125 125),Z3882⟩,⟨Z1023,Z1852,Z2978,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,(R u34 Z1922 34),(R Z3094 u59 59)⟩,⟨⟨(R Z404 u71 71),Z4084,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1254,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3498⟩,⟨Z637,Z1424,Z2594,Z3789⟩,⟨(R u82 Z907 82),(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2834 119) 127),Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2014,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R Z2327 u125 125),Z3574⟩,⟨Z681,Z1446,Z2654,Z3826⟩,⟨Z941,(R u98 Z1736 98),(R u119 Z2892 119),Z3933⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1191,Z2074,Z3318⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,Z1349,(R u112 Z2368 112),Z3617⟩,⟨(R u15 Z778 15),(R (R Z1498 u94 94) u125 125),Z2696,Z3861⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4064,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1224,(R u34 Z2131 34),Z3424⟩,⟨⟨(R Z615 u108 108),Z4155,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1398,Z2499,Z3696⟩,⟨(R u112 Z821 112),Z1519,Z2757,Z3886⟩,⟨Z1037,Z1866,Z2992,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4014,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1082 18),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4090,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,(R Z2297 u61 61),Z3521⟩,⟨Z652,Z1429,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2847 119) 127),Z3918⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4032,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u7 Z1141 7),Z2030,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z483 u2 2),(R Z4108 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1299 18),Z2339,Z3579⟩,⟨Z701,Z1455,Z2665,Z3830⟩,⟨Z952,(R u98 Z1742 98),(R Z2911 u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4050,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1200,(R u107 Z2093 107),Z3325⟩,⟨⟨(R u107 Z548 107),Z4143,(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z1367 u31 31) u59 59),Z2380,Z3632⟩,⟨(R u15 Z783 15),Z1503,(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u82 Z1000 82),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4069,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1228,(R u98 Z2148 98),Z3460⟩,⟨⟨(R u15 Z619 15),Z4159,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1403,Z2537,Z3737⟩,⟨(R u18 (R u1 Z833 1) 18),Z1606,Z2768,Z3899⟩,⟨Z1044,Z1886,Z2998,Z3992⟩⟩⟩,⟨⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u18 Z1094 18),(R u98 Z1948 98),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1268,Z2307,Z3543⟩,⟨Z664,Z1436,(R u119 Z2627 119),Z3801⟩,⟨Z924,(R u98 (R u65 Z1694 65) 98),Z2871,Z3923⟩⟩,⟨⟨⟨Z185,Z4036,Z185,Z185⟩,(R u119 Z1162 119),Z2053,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z510 u66 66),(R Z4112 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),(R u112 Z2357 112),Z3595⟩,⟨(R Z720 u94 94),(R (R Z1470 u31 31) u61 61),Z2681,Z3837⟩,⟨Z964,Z1765,(R (R Z2933 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4055,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1210,(R u107 Z2103 107),Z3335⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,Z1381,(R u112 Z2476 112),Z3641⟩,⟨Z794,Z1508,(R u119 Z2730 119),Z3877⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),Z2969,Z3960⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z4074,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1235,(R u98 Z2161 98),Z3465⟩,⟨⟨Z625,Z4163,Z625,Z625⟩,Z1411,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1629 u31 31),Z2781,Z3903⟩,⟨Z1052,(R Z1900 u103 103),Z3015,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4007,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,(R u34 Z1911 34),Z3091⟩,⟨⟨(R Z400 u71 71),(R Z4079 u103 103),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1247,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3493⟩,⟨(R u15 Z632 15),Z1420,(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2802,Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),(R u7 Z1971 7),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,(R Z2324 u111 111),Z3559⟩,⟨(R Z670 u79 79),Z1441,Z2647,Z3813⟩,⟨Z937,(R u98 Z1731 98),(R Z2883 u55 55),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4043,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1187,(R Z2060 u103 103),(R u63 Z3271 63)⟩,⟨⟨(R u15 Z524 15),Z4128,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1341,Z2363,Z3614⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2693,Z3854⟩,⟨(R u18 Z974 18),(R u107 Z1792 107),Z2947,Z3947⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,Z1217,(R u34 Z2119 34),Z3385⟩,⟨⟨Z612,Z4152,Z612,Z612⟩,(R (R Z1393 u95 95) u123 123),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3680⟩,⟨(R u112 Z818 112),Z1514,Z2753,Z3883⟩,⟨Z1025,Z1854,Z2989,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u98 Z1932 98),(R Z3096 u59 59)⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,Z1256,Z2239,Z3500⟩,⟨Z638,Z1425,Z2598,Z3791⟩,⟨(R u82 Z909 82),Z1659,(R u127 (R u119 Z2837 119) 127),Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2017,Z3220⟩,⟨⟨(R u65 Z452 65),(R Z4104 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨Z692,Z1447,Z2655,Z3827⟩,⟨Z948,(R u98 Z1737 98),(R u119 Z2895 119),Z3934⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4047,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1192,Z2083,Z3319⟩,⟨⟨(R u107 Z542 107),Z4132,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1363 u31 31) u59 59),(R u112 Z2369 112),Z3618⟩,⟨(R u15 Z779 15),(R (R Z1499 u95 95) u125 125),Z2697,Z3864⟩,⟨(R u82 Z997 82),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4065,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,Z1225,(R u34 Z2134 34),Z3434⟩,⟨⟨(R Z616 u108 108),Z4156,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1399,Z2511,Z3706⟩,⟨(R u112 Z822 112),Z1520,Z2761,Z3895⟩,⟨Z1038,Z1867,Z2994,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4091,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1264,(R Z2299 u61 61),Z3524⟩,⟨Z653,Z1430,(R (R Z2620 u55 55) u59 59),Z3795⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2850 119) 127),Z3920⟩⟩,⟨⟨⟨Z172,Z4033,Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),(R Z2033 u48 48),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z486,(R Z4109 u103 103),Z486,Z486⟩,(R u18 Z1303 18),Z2348,Z3582⟩,⟨Z702,Z1464,Z2671,Z3832⟩,⟨Z960,(R u98 (R Z1745 u66 66) 98),Z2912,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4051,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1201,(R u107 Z2094 107),Z3327⟩,⟨⟨(R u107 Z554 107),Z4144,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1369,(R u63 Z2396 63),Z3633⟩,⟨(R u15 Z785 15),Z1504,(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),Z2965,Z3957⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4071,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1229,(R u98 Z2151 98),Z3462⟩,⟨⟨(R u15 Z620 15),Z4160,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1404,Z2538,Z3738⟩,⟨(R u18 (R u1 Z836 1) 18),Z1617,Z2776,Z3900⟩,⟨Z1046,Z1887,Z3003,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1103 82),(R u98 Z1949 98),Z3177⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,Z2309,Z3545⟩,⟨(R Z665 u79 79),Z1437,(R u119 Z2632 119),Z3803⟩,⟨Z926,(R u98 (R u65 Z1695 65) 98),Z2872,Z3924⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4037,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u119 Z1168 119),(R u112 Z2054 112),(R u63 Z3265 63)⟩,⟨⟨Z512,(R Z4113 u103 103),Z512,Z512⟩,(R u82 Z1323 82),(R u112 Z2358 112),Z3596⟩,⟨(R Z721 u94 94),(R (R Z1471 u31 31) u61 61),Z2682,Z3840⟩,⟨Z966,(R Z1768 u43 43),(R (R Z2934 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨Z275,Z4057,Z275,Z275⟩,Z1211,(R u107 Z2106 107),Z3337⟩,⟨⟨Z568,Z4148,Z568,Z568⟩,(R Z1388 u95 95),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3642⟩,⟨Z814,Z1509,Z2733,Z3879⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),Z2971,Z3981⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z4075,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1236,(R u98 Z2163 98),Z3467⟩,⟨⟨Z627,Z4164,Z627,Z627⟩,Z1412,(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1630 u31 31),Z2787,Z3905⟩,⟨Z1057,(R Z1901 u103 103),Z3016,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R u34 Z1916 34),(R Z3092 u59 59)⟩,⟨⟨(R Z401 u71 71),(R Z4080 u103 103),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1248,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3495⟩,⟨(R u15 Z633 15),Z1421,(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨(R u82 Z902 82),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2804,Z3912⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1121 82),(R Z1979 u55 55),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨Z671,Z1442,Z2652,Z3817⟩,⟨Z938,(R u98 Z1732 98),(R Z2884 u55 55),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4044,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1189,Z2064,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z529 15),Z4129,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1343,Z2365,Z3615⟩,⟨(R (R u15 Z747 15) u31 31),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2694,Z3858⟩,⟨(R u18 Z981 18),(R Z1795 u103 103),Z2948,Z3948⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4062,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1222,(R u34 Z2122 34),Z3405⟩,⟨⟨(R Z613 u108 108),Z4153,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1394,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3684⟩,⟨(R u112 Z819 112),Z1515,Z2755,Z3884⟩,⟨Z1027,Z1855,Z2990,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),(R u98 Z1936 98),Z3112⟩,⟨⟨(R u1 Z420 1),Z4088,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1259,Z2243,Z3506⟩,⟨Z650,Z1426,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2841 119) 127),Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u7 Z1132 7),Z2021,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z460,(R Z4106 u103 103),Z460,Z460⟩,(R u18 Z1293 18),Z2329,Z3577⟩,⟨Z694,Z1452,Z2656,Z3828⟩,⟨Z949,(R u98 Z1739 98),Z2897,Z3935⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4048,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,(R Z2088 u43 43),Z3321⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R (R Z1364 u31 31) u59 59),(R u112 Z2370 112),Z3619⟩,⟨(R u15 Z780 15),Z1501,Z2700,Z3866⟩,⟨(R u82 Z998 82),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4066,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,Z1226,(R u34 Z2135 34),Z3451⟩,⟨⟨(R Z617 u108 108),Z4157,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1400,Z2512,Z3733⟩,⟨(R u112 Z823 112),Z1521,Z2762,Z3896⟩,⟨Z1039,Z1868,Z2995,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u1 Z426 1),Z4092,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,(R Z2300 u61 61),Z3538⟩,⟨Z654,Z1432,Z2623,Z3799⟩,⟨Z917,(R u98 (R u65 Z1689 65) 98),(R u119 (R Z2855 u103 103) 119),Z3921⟩⟩,⟨⟨⟨Z174,Z4034,Z174,Z174⟩,Z1156,(R u112 Z2051 112),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z498,(R Z4110 u103 103),Z498,Z498⟩,(R u18 Z1306 18),Z2349,Z3589⟩,⟨Z710,(R Z1468 u31 31),Z2673,Z3833⟩,⟨Z961,Z1746,Z2920,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4052,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,Z2096,Z3328⟩,⟨⟨(R u107 Z558 107),Z4145,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1370,(R u63 (R u15 Z2398 15) 63),Z3635⟩,⟨Z789,Z1506,(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2966,Z3958⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4072,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1230,(R u98 Z2152 98),Z3463⟩,⟨⟨(R u15 Z621 15),Z4161,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1406,Z2539,Z3739⟩,⟨(R u18 (R u1 Z838 1) 18),Z1623,Z2778,Z3901⟩,⟨Z1048,Z1898,Z3004,(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1108 82),(R u98 Z1950 98),Z3195⟩,⟨⟨(R u65 Z440 65),Z4096,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2311,Z3546⟩,⟨(R Z666 u79 79),Z1438,(R u119 Z2633 119),Z3806⟩,⟨Z934,(R u34 Z1719 34),Z2875,Z3925⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4038 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1176 u71 71) u95 95),(R u112 Z2055 112),(R u63 Z3266 63)⟩,⟨⟨(R u15 Z513 15),Z4125,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1328 82),(R u112 Z2359 112),Z3602⟩,⟨(R Z722 u94 94),(R (R Z1473 u31 31) u61 61),Z2690,Z3841⟩,⟨Z967,(R Z1770 u43 43),(R (R Z2935 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨Z276,Z4058,Z276,Z276⟩,Z1213,Z2109,Z3339⟩,⟨⟨Z569,Z4149,Z569,Z569⟩,(R (R Z1389 u95 95) u123 123),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3644⟩,⟨Z815,Z1510,Z2736,Z3880⟩,⟨(R u82 Z1012 82),(R u98 Z1841 98),Z2972,Z3982⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4076,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1239,(R u107 Z2211 107),Z3488⟩,⟨⟨Z628,Z4165,Z628,Z628⟩,Z1413,(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1631 u31 31),Z2788,(R Z3906 u103 103)⟩,⟨Z1058,Z1905,Z3017,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
