import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951059927056) (lf 90119) (lf 90119)) (lf 56628540137479) (lf 14564270279) (lf 1974385)) (node (node (lf 42333143965709) (lf 133053121708086) (lf 42333143965709) (lf 42333143965709)) (lf 11216124826914660876304) (lf 123709085556881) (lf 1693419987324829752)) (node (node (lf 5838675991) (lf 138554706460786) (lf 5838675991) (lf 5838675991)) (lf 35737953558581) (lf 136904298930329) (lf 3473695)) (node (lf 1288047087359016974) (lf 106115557187741) (lf 1908965) (lf 3391835))) (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 7315497035) (lf 1666395641519816786)) (node (node (lf 1171591) (lf 123158187999296) (lf 1171591) (lf 1171591)) (lf 102816619585683) (lf 16242073746) (lf 1711436585663037500)) (node (lf 84628054252200188107210760) (lf 136901614297269) (lf 8389369941) (lf 3211569)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 127008828350631) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 1417387) (lf 15906480269) (lf 68727329415221)) (node (node (lf 5570207763) (lf 15033172054) (lf 5570207763) (lf 5570207763)) (lf 7852204085) (lf 16443449557) (lf 3195139)) (node (lf 1269787) (lf 9150449853405433594008) (lf 1135030266232471756) (lf 3375425)) (node (lf 123705863905425) (lf 680003) (lf 136904835915945) (lf 3539315))) (node (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 62128917192781) (lf 9298276040563618513076)) (node (node (lf 1220629) (lf 16107044965) (lf 1220629) (lf 1220629)) (lf 1396146674501828630) (lf 66526426882121) (lf 3457297)) (node (lf 85837127537679366701088780) (lf 102816283967642) (lf 123709622460577) (lf 3162443)) (node (lf 368681) (lf 56630687883271) (lf 1941613) (lf 3416479)))) (node (node (node (node (lf 9518817198302440800262) (lf 85772107743256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766215) (lf 15638077641) (lf 7584161873)) (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 132505178546321) (lf 136905641238745)) (node (lf 3691175943) (lf 66524816023607) (lf 1117012018828214424) (lf 3195173)) (node (lf 157231907782670) (lf 103916399599773) (lf 7047274595) (lf 3244381))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 7046766601) (lf 5436448781) (lf 135806129692851)) (node (node (lf 82208726765350394861289480) (lf 131954281152576) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 6863008549520194945170) (lf 7852433491) (lf 139104664527037)) (node (lf 119307817394327) (lf 101717107875993) (lf 8389369885) (lf 3326259)) (node (lf 53330676293661) (lf 1441187618913452080) (lf 1108013067185733798) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (lf 1532075) (lf 14966988999) (lf 112434676543674628493180980)) (node (node (lf 3422773267) (lf 16107044950) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 16443416725) (lf 3293443)) (node (lf 3959660571) (lf 1531963) (lf 1843297) (lf 3522881)) (node (lf 1008894837687255184) (lf 696387) (lf 136904835670185) (lf 3342709))) (node (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 62128917192721) (lf 16712130803)) (node (node (lf 10182981059645553156114) (lf 16643981413) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957911) (lf 53332287332377) (lf 3293461)) (node (lf 103914654638235) (lf 35738222026781) (lf 1013431976714698912) (lf 3211601)) (node (lf 1417379) (lf 15503777927) (lf 16980517101) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 12282290311) (lf 15638012041) (lf 132506990739664)) (node (node (lf 1140973575) (lf 15369453626) (lf 1140973575) (lf 1140973575)) (lf 92487031301390908245950482) (lf 5839167571) (lf 1121531563521933528)) (node (lf 100615582834823) (lf 35737953542169) (lf 190221686292506) (lf 3326245)) (node (lf 4362346525) (lf 139101174472885) (lf 57731273252903) (lf 3408225))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 14832738507) (lf 1108019665061036242)) (node (node (lf 936828446616682632) (lf 704579) (lf 936828446616682632) (lf 936828446616682632)) (lf 8929061901273685835922) (lf 5973385237) (lf 139104597409980)) (node (lf 119309428007061) (lf 136902151184565) (lf 105181121531399715324264476) (lf 3506487)) (node (lf 53330676293649) (lf 106115557171361) (lf 66527500755017) (lf 3244399))) (node (node (node (lf 900803498022609030) (lf 548899) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288703019) (lf 14966939791) (lf 136905641320629)) (node (node (lf 12013707411) (lf 15033213024) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 1540279456911376406) (lf 3482023)) (node (lf 221195) (lf 1414163272302936090) (lf 1585320401323032608) (lf 3227973)) (node (lf 319523) (lf 1745097) (lf 15906660555) (lf 3424633))) (node (node (node (lf 11476787339) (lf 105565330604086) (lf 11476787339) (lf 11476787339)) (lf 1392782) (lf 14027432081) (lf 16577880247)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 135801968320663) (lf 66526963769369) (lf 3522841)) (node (lf 121508719730837) (lf 68723570860077) (lf 13060754226330580041762) (lf 3408215)) (node (lf 1876137) (lf 5973286983) (lf 16980484269) (lf 100065222246416)))) (node (node (node (node (lf 1006706695) (lf 123155503644696) (lf 1006706695) (lf 1006706695)) (lf 8486322021408760414342) (lf 1663115) (lf 16175136976)) (node (node (lf 9731956871) (lf 136351925076026) (lf 9731956871) (lf 9731956871)) (lf 133602945179827) (lf 102158438002440724053245970) (lf 1121530463204868280)) (node (lf 100065692762246) (lf 66524816023577) (lf 6510321749) (lf 3375401)) (node (lf 6509830169) (lf 139100905971869) (lf 128108608643239) (lf 3539297))) (node (node (node (lf 13355901063) (lf 15369207836) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 15906513101) (lf 1108019114164240562)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 3557187605) (lf 14832804051) (lf 2023647)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 123709890863261) (lf 3440955)) (node (lf 106113677893777) (lf 12953551008) (lf 136905372803303) (lf 3359091))) (node (node (node (lf 1006739467) (lf 15033720928) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 122059750981774) (lf 139104933028053)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 48934106603545) (lf 3211529)) (node (lf 85772310036618) (lf 103916399583387) (lf 123710025179345) (lf 3162439)) (node (lf 1368227) (lf 1876181) (lf 15839543498) (lf 3187075))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 16175079633) (lf 66528305946681)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 9076626847213796245654) (lf 123709622493337) (lf 3522845)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 860261) (lf 3539287)) (node (lf 1026919682631073954) (lf 5436416009) (lf 132507057627309) (lf 9664380944))))) (node (node (node (node (node (lf 155655) (lf 133050571571216) (lf 155655) (lf 155655)) (lf 10846928731713944436742) (lf 15638012103) (lf 7584194665)) (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 132505178579089) (lf 13872496542763149099064)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136309) (lf 136903761928345) (lf 3490079)) (node (lf 157232310468630) (lf 139101174472891) (lf 1941733) (lf 3440987))) (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 5167996941) (lf 1666395641519816754)) (node (node (lf 26939175854093) (lf 12885729344) (lf 26939175854093) (lf 26939175854093)) (lf 133603213631667) (lf 1744981) (lf 1711436585662906428)) (node (lf 84628054252200188107194376) (lf 106115288719529) (lf 6241820701) (lf 3162419)) (node (lf 53328528777241) (lf 9298023808193998979228) (lf 135805189808295) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431499) (lf 14027415751) (lf 68727597867093)) (node (node (lf 1812127763) (lf 827478) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 14564368533) (lf 3227907)) (node (lf 3959660571) (lf 9150418326558640242840) (lf 1008927826794610844) (lf 3408193)) (node (lf 123708011454617) (lf 811075) (lf 136905372803273) (lf 3178869))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 53331750395921) (lf 9150688575524852891828)) (node (node (lf 15944596496403) (lf 16108003440) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501730326) (lf 48934106505241) (lf 3178773)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 1013431976714764496) (lf 3244363)) (node (lf 434221) (lf 12027736542807803314182) (lf 68727060930637) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (lf 15503532199) (lf 14027399305) (lf 7584161841)) (node (node (lf 918828892453707914) (lf 12482953274) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878470707) (lf 132506252353681) (lf 136905641238713)) (node (lf 5838659591) (lf 31339772715033) (lf 6241804315) (lf 3227941)) (node (lf 1318945) (lf 139100906021037) (lf 57731273482311) (lf 3277149))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (lf 89464347826477860678582280) (lf 7315628109) (lf 134706483716275)) (node (node (lf 82209907429036952849072140) (lf 133053792796736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8929061901273753084066) (lf 5704933397) (lf 139104664395965)) (node (lf 101715094462601) (lf 136901614297257) (lf 68725987057749) (lf 3359031)) (node (lf 35736342700049) (lf 1441187618913452064) (lf 1108012517094375590) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 12483584058) (lf 92919001391241) (lf 92919001391241)) (lf 1400971) (lf 14027382927) (lf 112434676557187076642734132)) (node (node (lf 5570453523) (lf 16241279062) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 48934106587159) (lf 3326211)) (node (lf 3959644179) (lf 33539064487963) (lf 53332555800609) (lf 3547567)) (node (lf 1008911880453062808) (lf 630857) (lf 8855486620552901755048) (lf 3252619))) (node (node (node (lf 10403029131) (lf 16912449571) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 12396716465226405969936) (lf 16712130791)) (node (node (lf 86321931657363) (lf 16644874360) (lf 86321931657363) (lf 86321931657363)) (lf 135802102669491) (lf 66526426865689) (lf 3375385)) (node (lf 121506840682651) (lf 68723839311931) (lf 1013431976446263456) (lf 3162451)) (node (lf 1482915) (lf 126457260597382) (lf 16175177933) (lf 83572547584016)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 15503646887) (lf 1663051) (lf 16175169768)) (node (node (lf 1215980696489771014) (lf 126456320278586) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 92487031319405306755432466) (lf 7718215763) (lf 1121531563521933496)) (node (lf 83573018345606) (lf 66524816023605) (lf 190221686226970) (lf 3162407)) (node (lf 6509830173) (lf 106115557073053) (lf 6913024071) (lf 3440993))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 15906480331) (lf 1108019665061036210)) (node (node (lf 936836693155233932) (lf 15033172035) (lf 936836693155233932) (lf 936836693155233932)) (lf 1482805) (lf 6241820693) (lf 139104597278908)) (node (lf 119309428007049) (lf 136901614280857) (lf 139103322218709) (lf 3522871)) (node (lf 88521223381137) (lf 106115490054304) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 704547) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 14966907023) (lf 139104664576213)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 1540278906820018198) (lf 3514795)) (node (lf 483355) (lf 1414162721943142426) (lf 1585320401054597152) (lf 3260741)) (node (lf 352291) (lf 1876169) (lf 15906660523) (lf 3449251))) (node (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (lf 1360014) (lf 15101206729) (lf 16577781943)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3375389)) (node (lf 121508719730829) (lf 68723570860061) (lf 16309346531) (lf 3424599)) (node (lf 1482925) (lf 7047028807) (lf 15906480301) (lf 102264245534736)))) (node (node (node (node (lf 2617319431) (lf 10201374744) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 1679437) (lf 1990771)) (node (node (lf 9731956871) (lf 138550948364346) (lf 9731956871) (lf 9731956871)) (lf 102816485367955) (lf 133604958691475) (lf 2072701)) (node (lf 1253401) (lf 66524279021593) (lf 6510321741) (lf 3244331)) (node (lf 4362346513) (lf 139100905906333) (lf 128108608413863) (lf 3162467))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 1342096881098178570) (lf 14027432077) (lf 2007157)) (node (node (lf 1543675923) (lf 16241279043) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 16443416787) (lf 2015454)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 139103322218653) (lf 3506491)) (node (lf 123705863938193) (lf 12953518240) (lf 132506789404873) (lf 3391859))) (node (node (node (lf 2885787659) (lf 15435874339) (lf 2885787659) (lf 2885787659)) (lf 3288702989) (lf 122059750949006) (lf 139104933028021)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 53332287348809) (lf 3260681)) (node (lf 102265051635858) (lf 103366643826858) (lf 123710025179297) (lf 3211591)) (node (lf 1400995) (lf 125358554317000) (lf 15839543466) (lf 3219847))) (node (node (node (lf 7453250302387237781643) (lf 15369420854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416572945) (lf 15101206673) (lf 1693419988130267224)) (node (node (lf 1677910035) (lf 136355548954736) (lf 1677910035) (lf 1677910035)) (lf 1107986675685179542) (lf 136903762026649) (lf 3359007)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 893029) (lf 3211609)) (node (lf 1368103) (lf 7047159881) (lf 9298240007367613317292) (lf 123154966773776))))) (node (node (node (node (node (lf 548871) (lf 136349106503696) (lf 548871) (lf 548871)) (lf 10847144904496058220550) (lf 13490512009) (lf 7584194641)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 132506252353737) (lf 136905775554745)) (node (lf 3691175955) (lf 35737953558569) (lf 1117015867454554312) (lf 3522847)) (node (lf 157232310468622) (lf 103916399665309) (lf 2007269) (lf 3490139))) (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 3288670217) (lf 6241787981) (lf 1666395641519685682)) (node (node (lf 44531361898509) (lf 15369502784) (lf 44531361898509) (lf 44531361898509)) (lf 133602945163411) (lf 5973385299) (lf 1711436585126035516)) (node (lf 101715094462613) (lf 106115288719513) (lf 8389369933) (lf 3277107)) (node (lf 35736342732817) (lf 1581121) (lf 1108013067185963206) (lf 3457383))) (node (node (node (lf 9740205152083120300038) (lf 12214255651) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12550774955) (lf 14966989003) (lf 68727597867061)) (node (node (lf 3422740499) (lf 1876054) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 16443482325) (lf 3260675)) (node (lf 237595) (lf 9150449853405433495704) (lf 1135028616360984732) (lf 3440961)) (node (lf 123708011454609) (lf 598083) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 62128917192777) (lf 9298262528114529304756)) (node (node (lf 46731190542357) (lf 16241279077) (lf 46731190542357) (lf 46731190542357)) (lf 1396146124410372118) (lf 66526426882073) (lf 3227925)) (node (lf 85837127663781805736280076) (lf 35738222026805) (lf 8302034753247350751392) (lf 3260747)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 68727060930605) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 15638143177) (lf 7583965233)) (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 8855446076609772716176) (lf 136905641107641)) (node (lf 5838921751) (lf 66524279136297) (lf 6241738779) (lf 3260709)) (node (lf 2214830105) (lf 139100906021021) (lf 7047274567) (lf 3318163))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 7315496973) (lf 134706483585203)) (node (node (lf 82209907429036952849072136) (lf 136352327729216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8929043885775664726162) (lf 6241853525) (lf 139104127525053)) (node (lf 119309428007063) (lf 136901614297241) (lf 68725987057741) (lf 3408183)) (node (lf 53328528744465) (lf 1441187618913386528) (lf 1908841) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 12885426211) (lf 110511187435657) (lf 110511187435657)) (lf 12550758539) (lf 14966988943) (lf 139104933028083)) (node (node (lf 10134659219) (lf 16643981398) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 1540279456911474758) (lf 3350935)) (node (lf 221203) (lf 1414163272303001642) (lf 1585320401323098192) (lf 3178821)) (node (lf 1008911880453062800) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 3375481))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (lf 11476983951) (lf 15101206733) (lf 16712130743)) (node (node (lf 99516071190675) (lf 16912449637) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 66526963769417) (lf 3424537)) (node (lf 103914654638221) (lf 33539064504349) (lf 1013430876934635680) (lf 3293523)) (node (lf 1417385) (lf 1646665) (lf 16175177901) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 15503515783) (lf 1486229663507824650) (lf 132506990739664)) (node (node (lf 9731956875) (lf 131953878499386) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 7718232147) (lf 1121531563521802424)) (node (lf 100065759912082) (lf 35737953443865) (lf 190221015138330) (lf 3309863)) (node (lf 2214797329) (lf 139101174472877) (lf 6912794663) (lf 3490145))) (node (node (node (lf 13355835527) (lf 10469687324) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 13758980237) (lf 1108019665060905138)) (node (node (lf 936836693155233928) (lf 827459) (lf 936836693155233928) (lf 936836693155233928)) (lf 3825639475) (lf 7852433429) (lf 139104060407996)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 123709890928797) (lf 3359035)) (node (lf 106113677893785) (lf 12953551032) (lf 66528037642281) (lf 3309935))) (node (node (node (lf 900812294652502150) (lf 1335382) (lf 900812294652502150) (lf 900812294652502150)) (lf 3020251149) (lf 122059750981830) (lf 139104664576181)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 12685058197) (lf 1777753) (lf 3547567)) (node (lf 102814874558611) (lf 103916399648939) (lf 123710025212121) (lf 3293509)) (node (lf 417827) (lf 1745101) (lf 15906463915) (lf 3506553))) (node (node (node (lf 11476885643) (lf 12214517814) (lf 11476885643) (lf 11476885643)) (lf 11409866894) (lf 16174948553) (lf 1117028513516142774)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 1107986675685277862) (lf 103972048137830297449857048) (lf 3391773)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 1089997568963535010) (lf 3473751)) (node (lf 1876141) (lf 5973352521) (lf 139104396091597) (lf 105562780467216)))) (node (node (node (node (lf 4764803079) (lf 15369175064) (lf 4764803079) (lf 4764803079)) (lf 3288670247) (lf 5436448843) (lf 64329148555315)) (node (node (lf 1187983) (lf 12885450816) (lf 1187983) (lf 1187983)) (lf 133603213615283) (lf 16242082003) (lf 68727329235005)) (node (lf 48932092846103) (lf 106115288719541) (lf 8389402717) (lf 3309867)) (node (lf 6509830161) (lf 7084401006900703232156) (lf 135805190037703) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550774955) (lf 15906611405) (lf 68727597867123)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 14295916693) (lf 3162371)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 139103053717661) (lf 3522875)) (node (lf 123708011454621) (lf 581699) (lf 132506789404841) (lf 3424627))) (node (node (node (lf 5033271307) (lf 15436374118) (lf 5033271307) (lf 5033271307)) (lf 7315267629) (lf 122059348295822) (lf 136905641074869)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 11437233557518980268054) (lf 66526963769431) (lf 3211535)) (node (lf 102265051635850) (lf 103366643826842) (lf 123709890961617) (lf 3293511)) (node (lf 1466531) (lf 1630279) (lf 15839346858) (lf 3375485))) (node (node (node (lf 15944059559947) (lf 126456051843126) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446953) (lf 16174948497) (lf 1693419988130267192)) (node (node (lf 1677910023) (lf 138554572243056) (lf 1677910023) (lf 1677910023)) (lf 1107986125593821334) (lf 136904298930377) (lf 3408159)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 958565) (lf 3293529)) (node (lf 30239321546759) (lf 7047028745) (lf 925799) (lf 15369109520))))) (node (node (node (node (node (lf 548875) (lf 138548129792016) (lf 548875) (lf 548875)) (lf 12282306727) (lf 14564335817) (lf 7584194609)) (node (node (lf 112711552966797) (lf 105565599039546) (lf 112711552966797) (lf 112711552966797)) (lf 63225878454323) (lf 123709085524113) (lf 136905775456473)) (node (lf 5838659603) (lf 35737953558553) (lf 1008925627771322520) (lf 3178789)) (node (lf 157232310435854) (lf 139100906021045) (lf 1892455) (lf 3539291))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 7315529805) (lf 1666395090623021106)) (node (node (lf 44533509398543) (lf 126456722931776) (lf 44533509398543) (lf 44533509398543)) (lf 133603213598867) (lf 6241820755) (lf 14020088509751603462204)) (node (lf 101715631349911) (lf 136902151184567) (lf 6241755165) (lf 3309875)) (node (lf 53328528777233) (lf 35738222010417) (lf 1108013067185963174) (lf 3309929))) (node (node (node (lf 9740205152083657170950) (lf 12215148598) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550758539) (lf 14027415695) (lf 112434528969722038816768052)) (node (node (lf 5570224147) (lf 15435874390) (lf 5570224147) (lf 5570224147)) (lf 7852171285) (lf 14832803989) (lf 3285391)) (node (lf 1946378259) (lf 9150449853405299277976) (lf 1843423) (lf 3506497)) (node (lf 864779649611399312) (lf 630851) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 5033385995) (lf 16643981347) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 53331750363153) (lf 9298276040562678857908)) (node (node (lf 10182981059645284720658) (lf 16242221170) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107957927) (lf 66526963769429) (lf 3277077)) (node (lf 85837127663781805736230924) (lf 35738222026797) (lf 1013431976714764448) (lf 3342667)) (node (lf 1384611) (lf 13490512007) (lf 13429734148748914294828) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 14564270217) (lf 132507057856721)) (node (node (lf 1140973579) (lf 12483076154) (lf 1140973579) (lf 1140973579)) (lf 92484965266054652776169490) (lf 1728595) (lf 136904835801273)) (node (lf 100615582834835) (lf 66524279136281) (lf 190221686292554) (lf 3309861)) (node (lf 2214830097) (lf 106115557138589) (lf 7047274535) (lf 3375457))) (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 14027432139) (lf 135805995344051)) (node (node (lf 720655664502898824) (lf 138551351017536) (lf 720655664502898824) (lf 720655664502898824)) (lf 8929061900174174208146) (lf 7852466261) (lf 139104597410012)) (node (lf 101715094446217) (lf 106115288703129) (lf 68725987057693) (lf 3424567)) (node (lf 53330676293657) (lf 1441187618644951072) (lf 66528037642343) (lf 3162479))) (node (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 13624729743) (lf 136905641320661)) (node (node (lf 10403094675) (lf 16912449622) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 1540279456911474710) (lf 3449251)) (node (lf 3959644171) (lf 1414163272303001626) (lf 1585320401323098144) (lf 3195205)) (node (lf 1008911880453030032) (lf 1679561) (lf 9150666052578913616040) (lf 3408249))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 1392806) (lf 16174948557) (lf 16577880295)) (node (node (lf 117108257235091) (lf 16913309820) (lf 117108257235091) (lf 117108257235091)) (lf 100617327796375) (lf 53332287234073) (lf 3490073)) (node (lf 121508719763613) (lf 33539064438813) (lf 1859683) (lf 3359063)) (node (lf 1482921) (lf 5436416071) (lf 16980484301) (lf 10939924496)))) (node (node (node (node (lf 89070240874630) (lf 10201251864) (lf 89070240874630) (lf 89070240874630)) (lf 127005875298439) (lf 1679563) (lf 16175169744)) (node (node (lf 9731956875) (lf 133053390143546) (lf 9731956875) (lf 9731956875)) (lf 100617462112403) (lf 5839151123) (lf 1121531562716496056)) (node (lf 100065759912070) (lf 66524816023593) (lf 1810525) (lf 3326247)) (node (lf 4362346521) (lf 139101174472861) (lf 13208337187768711561254) (lf 3514795))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 1044936279962468488) (lf 14832771277) (lf 1099011914909499570)) (node (node (lf 936836693155217544) (lf 15435874371) (lf 936836693155217544) (lf 936836693155217544)) (lf 4094074931) (lf 14564368595) (lf 1139544861982818492)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 139103322218701) (lf 3391803)) (node (lf 123705863938201) (lf 106115490054304) (lf 108807456308923179341512744) (lf 3482023))) (node (node (node (lf 1138699) (lf 15033172003) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 114362766901390) (lf 134706483601589)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 16443220149) (lf 53332287348821) (lf 3383707)) (node (lf 102814874558603) (lf 103916399648923) (lf 123710025212065) (lf 3342661)) (node (lf 811043) (lf 1876173) (lf 15235375275) (lf 3539321))) (node (node (node (lf 13624369291) (lf 123157516910646) (lf 13624369291) (lf 13624369291)) (lf 35737416605713) (lf 14027399313) (lf 2039929)) (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 1107986675685277846) (lf 136904298930389) (lf 3490077)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 827491) (lf 3490135)) (node (lf 1876149) (lf 7047094345) (lf 139104396091565) (lf 9664225296)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 6241755211) (lf 64329148424243)) (node (node (lf 1171595) (lf 12885606464) (lf 1171595) (lf 1171595)) (lf 133602810945683) (lf 14228807826) (lf 1711436585663037532)) (node (lf 84628054252200188107210772) (lf 101717107974297) (lf 6510321693) (lf 3326251)) (node (lf 6510092321) (lf 9298023808194401697964) (lf 135805190037671) (lf 3228003))) (node (node (node (lf 40133315338247) (lf 133051376877596) (lf 40133315338247) (lf 40133315338247)) (lf 11611234443) (lf 14832738445) (lf 66528306159701)) (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (lf 3825639445) (lf 14832836821) (lf 3187075)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 139103053652125) (lf 3350935)) (node (lf 106113677861009) (lf 614467) (lf 136904835915977) (lf 3506547))) (node (node (node (lf 1812062219) (lf 16107044899) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 1712209) (lf 139104664330421)) (node (node (lf 7748434236364146507923) (lf 15436914790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 53332287348761) (lf 3244303)) (node (lf 1286173) (lf 103366643761306) (lf 123709890896033) (lf 3342663)) (node (lf 1859747) (lf 56630687899719) (lf 15168258218) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 131953610063926) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446929) (lf 132506252353741) (lf 1693419988130136120)) (node (node (lf 3691192343) (lf 136355683172466) (lf 3691192343) (lf 3691192343)) (lf 1515577) (lf 123709622395033) (lf 3440927)) (node (lf 1288047087359016974) (lf 106115557187757) (lf 1876195) (lf 3359067)) (node (lf 56628540153895) (lf 14027399367) (lf 24562761830) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24162fe809d0ffd 0x1162483c40707b5 0x1bea484c45d07fe 0x24363a0890b8fd2) (w 0x1fa43a0490f8306 0x244e0a981829223 0x116248ac899033e 0x1d2248bc09d08e2)) (q (w 0x1b4c3a347498daa 0xd7248cc703075e 0x1f4c3e8491b8282 0x19f448fc745123b) (w 0x248e0a9888c9243 0x1c1433f86d50fad 0x249e2b985a4924b 0x1f44494c7d30f25))) (q (q (w 0x24ae33f85530fa3 0x19ea496c19f0aa5 0x54c449492f8b5e 0x24ce485878e9263) (w 0x1cd249ac7e90f99 0x11a43ff49378fd2 0x1e34387493991e2 0xf3449dc1e50eaa)) (q (w 0x1b4636887a4927b 0xbda3d2c9350e55 0x8c42e7493585fe 0x10be2178906927f) (w 0x11dc1ed494188b6 0x1b54382447788e2 0x250e12482748e0b 0x2516088821105f5)))) (q (q (q (w 0x20f24a3c2a306b5 0x43448949498a3e 0x20f24a6c19f1297 0x3e417b494f86d2) (w 0x254e0a9818492a3 0x250422e4955833e 0x67c0cd87fa9283 0x774153801692af)) (q (w 0x256e23d845a92b3 0x1c1c391c7d90e45 0xb7a4aec1e50522 0x166c2e6495f8612) (w 0xdac1d449618806 0x258e16986668753 0x259613880730bb9 0x61a48dc3631235))) (q (q (w 0xaa24b3c19901fe 0x99435849698592 0x24dc3a0496b84c6 0xdac1d5834d12db) (w 0x17a4308496f833e 0x25ce2dc861292e3 0x1b924bac4790c21 0x1f2c3a846e58f96)) (q (w 0x169a4bbc3cd0f12 0x17a42ec49798426 0xeb4486818692f7 0x22bc1c0889a92fb) (w 0xe5c1c6888692ff 0x1f843c8497f92fe 0x11e42b549818fbe 0x26161c6835c9307))))) (q (q (q (q (w 0x1f724c3c855002d 0x1e5c3ca49898dae 0x15444c6c7471317 0x2646242856a931f) (w 0x1bea367c6cf0e5d 0x24cc2a846fb9312 0x1d0a0c0c1810e5f 0x1dfa4c9c7df0fc2)) (q (w 0x265e3c789958fd2 0x1cda4ccc6d30e75 0x266e37e87378fc2 0x1f724ccc9990f09) (w 0x21b400b499d932a 0x213e4278016933f 0x5a42cc859002d 0x11cc1ed484b9096))) (q (q (w 0x159c2b585370a66 0x14dc23685689343 0x268427f84f907b6 0x14cc1ed49a38a8e) (w 0xe541dc49a58a6e 0x26a6109826e934f 0x56a4d5c98d0759 0xf6a0adc15d0022)) (q (w 0x1fa4395415d88da 0x26b648f867e8e57 0xd3a4d7c72b0e81 0x1b4c39849b18506) (w 0x26d638182e31367 0x26de2c185850d5d 0x1bfc4dcc7d30ee5 0x1dba4dec4d11377)))) (q (q (q (w 0x26fe3e6876f8fd2 0x4624e0c6cf0dfd 0x211c00b49c381a6 0x21d418488cc908f) (w 0x84c17e49c5913e 0x21d426e8882938f 0x1dbc3c749c990ee 0x1f7e3f087de9397)) (q (w 0x7e2369c6d30e05 0xc2446d47038462 0x1c924e6c8771142 0x1b1e38682930d8e) (w 0x2156462885503f1 0x1ac24e7c74d0799 0x7e24e8c5830b0a 0x1c42436c8ef10da))) (q (q (w 0x24ea366c1e50d9a 0x1aea388c3cd057e 0x1bc13a48ef8ce2 0xd6c06c82e7002e) (w 0x1a5249dc23d06be 0xdfc1da49d38c9a 0x1614328870293ab 0x1c0e0ec86950d2e)) (q (w 0x15fc4ebc5850c65 0x276e03a835a93b3 0x17724eec24904dd 0x1cdc39649df8492) (w 0x18ca4f1c34f13c3 0x15cc2ed49e58c9a 0x27a62a386ba93cf 0x1e024f5c4851349)))))) (q (q (q (q (q (w 0x27be3b889ed8fc2 0x15cc31c49f18a22 0x27d624a851093e7 0x1a424fbc47911f9) (w 0x185a4fcc6690c9a 0x70c1dd49fb8bea 0x3da4ffc32513fb 0x280616a84c702e2)) (q (w 0x15a422a843107b5 0x3345004a0388da 0x281610982749403 0x210a503c49511e5) (w 0x20ea504c36b06d2 0x225a505c89306d2 0x9ba506c83f06d2 0x24640c34a0f84ca))) (q (q (w 0x284e0a288369423 0x28562bf85850c61 0x285e04f824704e1 0x185c30984090b99) (w 0x286e10382729433 0x287644981431075 0x287e1be829506b5 0x28862c085850d25)) (q (w 0x288e203840d0c31 0x2372512c0770bb9 0x1772513c8370a52 0x17ea514c26304d2) (w 0x1232515c5830872 0xd02516c3d107aa 0x1a1616986850772 0x1cd636b873506a1)))) (q (q (q (w 0xd061a281ef0681 0xd160f681f30685 0x1ce43dec7d30f79 0x1fa63f487b8945f) (w 0x28c60f681f3067d 0x28ce35189930755 0x1eec51ac7e10e59 0x28e6141835a946f)) (q (w 0xe824c4c9890f71 0x117c22d4a3b859e 0x231c33788ca947b 0xb24167835c947f) (w 0x290e3ef87ce9483 0xeac522c96d069d 0x29263ec86bc948f 0x292e0f280090e0e))) (q (q (w 0x19fa526c5ad0cf9 0x13c433f4a4f8c7e 0x1eee3f087ba94a3 0x1ee636b87b90c45) (w 0x14a529c4c301ed 0x19ac4634a55881e 0x19a44654a57919a 0x19c44654a59919a)) (q (w 0xa0c1794a5b90ea 0x1afc35e800894bb 0x1afe1ff83ea8d7b 0xb94187828b14b1) (w 0x18f43124a5f85c6 0xd344f082e494c3 0xb8c3d2868094c7 0x117435f845894cb))))) (q (q (q (q (w 0xc1c18488248d7f 0x29a64b6835094cf 0x7bc535c3a10769 0xc1c4374a6d83da) (w 0x29c623a83da94df 0x1a9236ac6d50e79 0x18f4351473d8bc2 0x29461878a5094e7)) (q (w 0x29d60ef857f0ae9 0x177a53bc9370fb9 0x177a53cc07500ee 0x1a0253dc07100e6) (w 0x17a42ed4a7d8fa2 0x2a0601d827294ff 0x1aca541c24904e1 0x1aba542c63b06c6))) (q (q (w 0x19b446d4a878bd2 0x19a42ba4a8990ee 0x19cc2ba4a8b8cd6 0x26bc17045758ce2) (w 0x2a3e31d86b2951b 0x2a4635a82d70d5d 0x9c2549c26504e1 0xa2c1a74a9584c6)) (q (w 0x2a6619183b4952f 0x184254dc5bb0c21 0x131435a4a9d8bc2 0x1d343ec876a953f) (w 0x2a8631d867e8ed7 0x158a3b0c7d90ec1 0x16b43404aa388f2 0x2a9e32c86b2954b)))) (q (q (q (w 0x2aa62028403046d 0x22b2555c1fb05c5 0xf942d24aad861e 0x2ac61b98830955f) (w 0xf6a559c4bf07b5 0x11e430b4ab58982 0x2ae627e83da956f 0x185a51aca350f01)) (q (w 0xb4c3324abb8bc2 0x19fa55ec6910d2e 0xa0c1b04abf89ca 0x1a5411985ca9583) (w 0x92c13a4ac38d22 0x576239815c958b 0x2b1e51582690771 0x5a564c47908a9))) (q (q (w 0xb3c1dc480d901a 0x1f743524acb8776 0x29243a646d78dae 0x5a3a6c3cd0012) (w 0x12141ed41e783ce 0x1a442c28abc890b 0x15ac21b85669493 0x2b3e1518360959b)) (q (w 0x159a568c37f06bd 0x1aba569c569080e 0x52441a4ad58982 0x2aa655483ea95af) (w 0x154a4d5c9ab0a9d 0x19c417e4ad988d2 0x13143184adb8546 0x274e33489d295bb))))))) (q (q (q (q (q (q (w 0x2b7e34882330d29 0x24f2363c6c703c9 0xc5c25a842d04c2 0x59435186a50626) (w 0x1bcc3ee83ab02c6 0x24cc2a74ae18e82 0x60a572c18315c7 0xa8c31c4ae78202)) (q (w 0x2bae2d08a7495d3 0x1bf2576c29705ed 0x266c0c24aef8fc2 0x2bc61b5819b069e) (w 0x2bce020831b0241 0xa2c2888a3505c1 0x5145704a35892a 0xd42570c19106f6))) (q (q (w 0x50c5738af59336 0xb844e0818695ef 0x2bee1bd83aa95f3 0x1dfa4d6c9ad0755) (w 0x2b2236bc50f0dae 0x16e430c4ac98a8e 0x13444e5855295fb 0x2c060da83b695ff)) (q (w 0x244c3c0caef0f01 0x1d32577c1530a26 0x1a4a581c4970922 0x13e41ed4b058cd6) (w 0x16b430c4b0789fe 0xc64585c6811613 0x2ae627b8ab8961b 0x7e223fc47f0909)))) (q (q (q (w 0x8541058017047e 0xb3416b835a890b 0x2c464998552961f 0x50c0c14b13830a) (w 0x40426f89bc962b 0x63c4044b1795ce 0x14742894b198fd6 0x1dc03784589637)) (q (w 0x14444cb854e963b 0x18843cb87be963f 0x1cfc3b34b218f0a 0x2c8e00484150d96) (w 0x2c9620b85ef0bb1 0x177a593c18b0755 0x26cc3bb4b298832 0x27064e082e09367))) (q (q (w 0x24a42a74b2b8306 0x26ec0c347738ee6 0x2c440c14929899e 0x26f64de81829623) (w 0x9345674b2d821a 0x2cc61c08b00965f 0x1a923abc7570799 0x2340c34b339326)) (q (w 0x2cde22f8550966b 0x1aea59cc1c31345 0x1e5c3bb4b3b8cd2 0x2cf60e0856a8eef) (w 0x2bea028c051046d 0x1cca11bc7990e92 0x117c22a47338e96 0x11525a0c3dd167f))))) (q (q (q (q (w 0x1a525a1c459006a 0xdcc1a74b45865a 0x2d2623c8b42968f 0x1a925a5c1c3076d) (w 0x1e563ca87970fca 0xfaa3f2c73305c9 0x115a5a1c4551686 0x265c2a84b4d87d6)) (q (w 0x2d460868182969f 0x19243aa878d0f8d 0x35c17b4b53879a 0x2d5e10785a696ab) (w 0x2d6632882990c65 0x16aa3a8c7510799 0xd7249fc5a5127e 0x16e43484b5b85ae))) (q (q (w 0x2d7e2098b4296bb 0x2d0a5b0c64d0d5d 0xf6c0ae8b63882e 0x2d9e11885ca96cb) (w 0x2da632882990c69 0xf325b5c1530a25 0xb3433347558eaa 0xf325b6c6310c72)) (q (w 0x1e5c3c2476b8ed6 0x1dfe488877e8f0b 0x153a488c10d05c1 0x247c1d54237846e) (w 0x194c29986ae96df 0x2dce1b183b496e3 0x2dd62b484bf0ad5 0x1aba5bbc5ad0c25)))) (q (q (q (w 0x151c5514b79934a 0x2dee2d6867a9547 0x154a5bec66f0d75 0x29dc3514b7f88be) (w 0x2e0e2dc86109703 0x2e1617b803705e9 0x1a525c3c18d15cd 0x7741574b89864e)) (q (w 0x198e2c28662855f 0xab2332c5850cc9 0x76410c42ad83ba 0xac60ee82b08433) (w 0x19824b0c58112c1 0x77415546618b0a 0xaa60ee82a88557 0x199a4b1c58512c5))) (q (q (w 0x16042e546678b0a 0x173e2c085ce8b97 0x17322fdc5830bf5 0x7744b445cd8b02) (w 0x2a2e0ef8a8a92d3 0x2ba22bac1df0ae9 0x19ac5ae4ae98ce2 0x8ee0e9823a96bb)) (q (w 0x19222dbc5790b6d 0xefc20a46498afa 0x192e2be864a882b 0xa4a323c57d0c8d) (w 0x754148429383aa 0xa3e0ea828e8523 0x179a101c1d10405 0xf0424c45e78af6)))))) (q (q (q (q (q (w 0x7460e882048933 0x15c2102c3bd07c5 0x151c5a441d783ae 0x15c62a389a087c7) (w 0x2572381c6690e05 0x76c242495d83aa 0x26861df8b22890b 0x24ea581c3c11605)) (q (w 0xf3c501493b83d2 0x2c8e0ca89129407 0x22364c6c90011 0x1b0400446cb8d96) (w 0x1b0e36180088d83 0x792004c6c50011 0x1c240f246c58e0e 0x1c2638581e48e0f))) (q (q (w 0x792385c70d03c9 0x1c6411541e58e1e 0x1c363a783cc8457 0x17fa1e6c7530799) (w 0x1ed42ff470f8f62 0x17fe3d785fe8e33 0x1bb237ac7e10de9 0x1edc37046ed8fa6)) (q (w 0x1bbe3cb86ee8dc3 0x1bc237bc7970ded 0x1d2c37c46f18e96 0x1d2e3ec879a8df3) (w 0x1c4a3a7c7d90eb1 0x1f642ff47138fb2 0x1d4e3ed879c8bff 0x1c1a360c7db0d81)))) (q (q (q (w 0x1f6c38647078fb6 0x1d663e5879e8e1b 0x1c22361c7cb0d85 0x1f2c3a847098f96) (w 0x1b6e3d986da8ea3 0x223b2c7b30ec9 0x1ecc38540098f66 0xf363d983cc8e17)) (q (w 0x1d72374c78d0dd1 0x1e343b6475d8f1a 0x1df63c6877c8edb 0x1d52364c78d0d91) (w 0x1cfc38b47558f1a 0x1c7e39f871e8e2f 0x1b2a394c73f0e51 0x76400b46cb8e7e))) (q (q (w 0x7ae0f5801683b3 0x5a0efc1df002d 0x77400b41db83b6 0x7a60f4801683bb) (w 0x5a39fc85d002d 0x218400b478d90ca 0x1e6e41580168f2f 0x5a3cec869002d)) (q (w 0x3c0fc40178fde 0x4e00981f8801f 0x75a00ac01503f1 0x25820ebc5770786) (w 0x1d451241f98462 0x1ebe0c68af68f3f 0x280a3d8c199162d 0xf7422a47b387ae))))) (q (q (q (q (w 0x27a435c8b648f6b 0x1f2e39b834e8f6f 0x7723e9c149168d 0x2b9a3ecc013001e) (w 0xda41d547db82a6 0x1fbe21e86168fc3 0x20ae24f80dd0c65 0x16ce2d885b31279)) (q (w 0x1c9a42ec7810309 0x26fc26748618d92 0x1f2c37e48658cfe 0x21a648e86808f97) (w 0x2b724b0c14516a1 0x12ec31c4a038972 0x26742894a258c66 0x14a40a48add8d4a))) (q (q (w 0x193c5ae4af786e6 0x2d1e1c983b8962f 0x2d261b583190755 0xbea5b2c4e51619) (w 0x6ec2b44b8b842e 0x6125c6c5390902 0x1a0237dc6a50df6 0x18d248fc3af123e)) (q (w 0x2e461418b8f891e 0x24d25c9c14515cd 0xc544ae49358506 0x2dce17f8b72972b) (w 0xee25cbc4f7162d 0x1d241d54b9986c6 0x2e764ce85109737 0x40428889ef099d)))) (q (q (q (w 0x19f25cfc49509ca 0x40c4324ba18c06 0x2e8e33586ba90cb 0x1a8a5d2c7810a21) (w 0xdcc0a48b9d973a 0x2ea630f8510974f 0x26825d5c6a30fa6 0xa2c5954bad811e)) (q (w 0x2ec61c686b2975f 0x7625d9c103099d 0xa0c4a84bb58066 0x2196187886492a3) (w 0x139408081951251 0xeac542867e976f 0x1de43b787490f9a 0x2eee33986ba9773))) (q (q (w 0x2ef62f387550f55 0x164c3104bbf84be 0x187c33f4bc1899a 0x14c09d4bc385c2) (w 0x2f1e0ca8ae6978b 0xeda5d3c529174d 0x180c17f86a106c6 0x1f343ee867b0cfe)) (q (w 0x2f2e1bf83b89793 0x184a5e6c14116a1 0x18ec34a4bcf8bda 0x2f4e35182ff17a3) (w 0x2eae29481491755 0x2f560a285290a21 0x198a5ebc2d70d69 0x2c842874bd985ae)))))))) (q (q (q (q (q (q (q (w 0x1abc5ec86b497b7 0x2f7621885d897b3 0x185a3b5c76b0931 0x14fc1ed4bdf886e) (w 0x12fc56a453f8a7a 0x2f860d783aa95ab 0x179a5f1c3970771 0x16b454e47a98f52)) (q (w 0xd725f2c67b0d3e 0x21742894be7859a 0xffc3084be9828a 0x102430943ff8806) (w 0x15cc5b64beb8c2e 0x15cc2ec4b6d8cde 0x1a04160864897db 0x19543194bef8cf6))) (q (q (w 0x2fce0dc83b897e3 0x153a1ffc5e907fd 0x153a5fac6a31302 0x1e625fbc3ab131a) (w 0x100c2d34bf99736 0xe0c1af4bfb8b56 0x80e389820297fb 0xd841af82cb0559)) (q (w 0x3006397818297ff 0x300e203840d12e1 0x3016126815706bd 0x2b82603c47f0ad1) (w 0x19bc4934ae18a52 0x4f4500813e924f 0x9141af4a01876e 0x302e2dd86189813)))) (q (q (q (w 0x2f963ef891d17c9 0xbd2606c5f517b1 0x3da607c6710546 0x304609e813f019a) (w 0x1a8c17f863b1609 0x1e443a487df0756 0x2bf422f85510f32 0x1c2438d823a9827)) (q (w 0x304e2dc8c128e37 0x154260ac3270769 0x14bc1b98c178f2a 0x306e2fa86ae9833) (w 0xbf417d82c9055d 0x307e26a8694983b 0xf6a610c5eb0bb1 0x16fc2d24c238b86))) (q (q (w 0x140c27d83da984b 0x30a619c83ba984f 0x241e25f8437120d 0x2af61e885c31579) (w 0x30ae35a85ef07b5 0xeb2616c36b0755 0xc843494c2f86d6 0xe2c35a4c318cb6)) (q (w 0xe1c3594c338be2 0x3641564c358cb6 0x2bfa61bc35b06be 0xbf257fc1990202) (w 0xc8434a4c398542 0x30f635c865d1877 0x1ad261fc2d70cc9 0x310e2f88c418736))))) (q (q (q (q (w 0x17a4622c5c50c25 0x312653a85d8988f 0x26aa625c47f12e1 0x26542874c4d86d6) (w 0x19a43288c3a989f 0xa8c122835a9877 0x314e13486b298a3 0x2e2a62ac0ff0305)) (q (w 0xa8c1ae4b8b8222 0x194414e863498af 0x1a7c22f8a9c98b3 0x14743c787dd0a9a) (w 0x316e3348690953b 0x18c262ec5f70d61 0x104c3da482b9056 0x2eae1b98baa8f6b))) (q (q (w 0x265426687b50a1d 0x17ac1ed47b58ede 0x11542008b4298bf 0x318e48386ae98c3) (w 0x26843af83cb0409 0x9c03380c30d96 0x133c266850f0a22 0xf2e10e893c8187)) (q (w 0x1c82632c65d0d29 0x1052140c2810e0e 0x192a390c9cf0ec2 0x1d8631086270576) (w 0x1d82633c5f10d61 0x1f143d08c6983ae 0x2eca635c3cd0eaa 0xb345ad4bb389be)))) (q (q (q (w 0xe4017813a96b7 0x9c102402f87d6 0x1a7a636c4cf099a 0x31be31e867b0c06) (w 0x31c61ed85ef17b1 0x2a72061c4950185 0x2f943c94a9d96f6 0x2b542824b7b8f22)) (q (w 0x2a725f2c5e91806 0x1fa45e04a9d8f9a 0x125431e8a9d0ede 0x104c2c38c4898e7) (w 0x1f7c48e8c6e9893 0x31be2a687910f26 0x31d6340860b075d 0xeea610c4171841))) (q (q (w 0x1f442a74c778392 0x31e6386875a8fa3 0x9e613c827d0d99 0x19ea63dc38306b5) (w 0x1814304869f1486 0xb82637c63d18de 0x4340c34c7d8c3e 0x1ed624a87b498ff)) (q (w 0x12540618c490a1d 0xeda624c9950ede 0x1f1c3234c818372 0x10c45594c838eaa) (w 0xb142578c828863 0x321620184549907 0x1a7a643c64f0c61 0x1152641c6a51906)))))) (q (q (q (q (q (w 0x11bc5384c89882e 0x322e2e1861894e3 0x254a646c3db08ea 0xf3c5b14c8f95c6) (w 0x300c56a83da96c7 0xf542824c918bd2 0x16ec5574c93879e 0x32561538360955f)) (q (w 0x1e3c3b789950185 0x21742884c978a9e 0x189c392828e90bb 0x164c08686410012) (w 0x133c2f0869f004e 0x1fa462487df099a 0x54c3c787910ede 0x153c64b814d02a2))) (q (q (w 0x2682004c495163e 0x17f464b4641883a 0x153c624878e8e4b 0x32663aa87c69893) (w 0x154a64dc7051669 0xf7451e4c9d89ba 0x273c3a78c6c947b 0x32863bb87be993f)) (q (w 0x3032635cc6b193e 0xcec34b4c0d87aa 0x3092651c66b0b82 0xf9c22d4c2587ca) (w 0x329e24a84ce994b 0x26b2654c4950999 0x25641ae4cab8c7a 0x40424a8928995b)))) (q (q (q (w 0x143c4f784d2995f 0x32ce4cc83509963 0x27a2638c9a518e1 0x196c34a4cb58cde) (w 0x32e632d86b2996f 0x269265dc195195d 0x32f62b5856909fa 0x1aba65fc0ff15f1)) (q (w 0x33062fa86110d12 0x1a5a661c46d1571 0x131461f4cc5866e 0x1aea61fc695076e) (w 0x13043324cc78d0e 0x1aea665c6931993 0x69c5fa4ccd8cda 0x52428841a78a5e))) (q (q (w 0x33463368696999f 0x76249fc573127d 0x20b2669c03701ae 0x147428f8885071a) (w 0x313628e8c4c99ab 0xd7a66bc24b0bb9 0x12c43884cd9848e 0x58c111825b0852)) (q (w 0x14bc11b44b182ca 0x1c4618c8882846f 0x177a66dc24906c1 0x8e41384cdd8ae6) (w 0x2cce5998c2e99bf 0x2fde278831917ed 0x33860a5814f0d95 0x338e18983750755))))) (q (q (q (q (w 0xdd41d582c10d45 0xdac5348c2e8583 0x339604e827086eb 0x339e0a681510d91) (w 0x33a629c853507b5 0xc441d54ceb8ac6 0x105c48b4ced86ca 0xd7c1658360922f)) (q (w 0x54009884699df 0x148463c4cf190f6 0x1dbc0618c6d0a4a 0x1882061c495132a) (w 0x272c64f4c798c7a 0x125428c851b15b2 0x21d404e87f1033a 0x21ec35c894119e7))) (q (q (w 0xf4426a887910e6 0x21f4493888107da 0x1004511887f0bfa 0x21cc6794cf5881a) (w 0x31aa679c5fd10f2 0x125428c851b0cee 0x115c2e8887517b2 0x145c43c887319e6)) (q (w 0x169444088850bfa 0x17f443e892719ea 0x135428e8a2310fe 0x100420683ed07a2) (w 0x325c43a4bd9880e 0x1fc40ce884510e6 0x21f44938881013a 0x67405a87f098d7)))) (q (q (q (w 0x174443a8c490316 0x249c4408c6b08ae 0x101c26a884510e6 0x10342d28bd9081e) (w 0x21ba624c87d0802 0x288c43f4c6b96d6 0x25c4230887e99e7 0x18f431f8885193e)) (q (w 0x1d6c3a981d717b6 0x15343c189b918da 0x1ed424a878f0a1e 0x220444188750826) (w 0x1ae4337866b08aa 0x21e4439887d1892 0x100420683ed09aa 0x33ca31fcbd9080e))) (q (q (w 0x1fc231fc63f0bfa 0x249c04e88811976 0x186443f85fd10fa 0x203c43a8941011a) (w 0x18fc43b84ff0a8e 0xf442068401080e 0x9c231fc4d510f6 0x147c58f407980f2)) (q (w 0x25060078cf08ea7 0x185c1dd8269066a 0x21c441683b9071e 0x6640cf8193101e) (w 0x245ecc18b10f6 0x151c43b851d10ea 0x220426a884510e6 0x18fc6388be49893))))))) (q (q (q (q (q (q (w 0x2f962f48ad510f6 0x1a2453a8bdd150d 0x32445f28bdd8b72 0x312444289710bd2) (w 0x2f746484be590f6 0x18425eec9710bd2 0x6642a74c49998e 0x21d428e87b50f1e)) (q (w 0x2ae46138877101e 0x2f744428c490bd6 0x2f9444084d510f6 0x2a7463980c29893) (w 0x19ec1fb88750c7a 0x1a7c2a687e3123a 0x2114439851d16f6 0x30e31e84d510f2))) (q (q (w 0x1ed634f87b50fb9 0x62c657808d08b5 0x2c1c2b4880f10ea 0x221425f80c310ee) (w 0x17842f585e907b6 0x220431f84d510f6 0x3124441861717ca 0x130425b8630953b)) (q (w 0x2f96118826e96f7 0x18dc14f8cf10c32 0x185c2f685d10baa 0xf6c42384c1096e) (w 0x116c20b84190142 0x2a7431f887b08aa 0x17462e886169893 0xf6c26084b70c62)))) (q (q (q (w 0x1ae431f887b082e 0x1474647886e98e7 0x324431a888512b2 0x21ec1ea84c1096e) (w 0x17ac30b4c8f89aa 0x28464783db193f 0x31cc22b808d013e 0x1ae42a3887717b2)) (q (w 0x2a7431f887b1892 0x2dec344882a953b 0x249c3378573127e 0x21bc1c686b4927f) (w 0x221441689530bde 0x145c28e851f0e0a 0x6742a987250f32 0x21d443b87f108d2))) (q (q (w 0x115c2a3808d013a 0x2114439841708aa 0x1acc66a886e9893 0x1474382888512a6) (w 0x2b643928c738f32 0x23404e87f1033a 0x151c43b884510e6 0x17541384c8f90ea)) (q (w 0x32ee28e888515aa 0x203c05a81330775 0x6740cc88710fe2 0x32ec392818b033e) (w 0x21dc43a8c8f08ae 0x12fc42288730a8e 0x220462483db0982 0x13542fe887d127e))))) (q (q (q (q (w 0x2a7443f887b0c7e 0x325c6398ad88e4b 0x203c5838877033a 0x220c43a8495176e) (w 0x2743f886bb0cd6 0x1304392845b011a 0x21cc62483db097e 0x24fc44084d5108a)) (q (w 0x2a7443f85fd10fa 0x325a392c87b0c7e 0x92c03d493f8a3a 0x3126124835e953b) (w 0x12546274c738282 0x32ec2a688750f1e 0x2df4440841309aa 0x5dc1c48088989f))) (q (q (w 0x504416886f02f2 0x10645738b931646 0x2343bc845d0e0a 0x220424a8caf099e) (w 0x21f40ca810116fa 0x13e42fe8875101e 0x11b443f87f10986 0x11e42b0847b02ba)) (q (w 0x1c9448384d50a8e 0x111c6274c8f90f6 0x24fc4424c4f88be 0x1fc40ce8a8710ea) (w 0x161c422887308fa 0x331c04e848c998f 0x2df44408c4f08ba 0x1c94483863f09aa)))) (q (q (q (w 0xf54647887710f6 0x29d42ef448d8982 0x5041248c95189f 0x254c0c2884710de) (w 0x234223809f0142 0x32ec5418c6a998f 0x2654663845d0826 0x154c3cc878f0e0a)) (q (w 0x21fc23e87f1033a 0x1354246887d0bfa 0x323c43b872508be 0xa0c11d8352891b) (w 0x1c74352863506e2 0x125436484211102 0x23c04881071342 0x254c4898b6b0a22))) (q (q (w 0x1f7c541886f02a6 0x1e4438286d5132a 0x14742a987990f1e 0x2a1c3f88885033a) (w 0x21cc2fe887f08fa 0x2dea635c45f108a 0x1ebc4164cbb8ae6 0x1acc40783630732)) (q (w 0x173c2fd8cf109f6 0x85430782650472 0x16ac2ec85df0462 0x1c94483863f0b4a) (w 0x331e26083d510f6 0x33c656a85d304e1 0x33ce2a689970a21 0x33cc28e8cf11109)))))) (q (q (q (q (q (w 0x125422f8153198e 0x31ac43e8cbb1102 0x130425b8445089a 0x21ec4838c8f10ee) (w 0x21d435c84d50e4a 0x2a0c4374c6b891a 0x1c94246844d18d6 0x12544d08514891b)) (q (w 0x21d4440810718d7 0x54c047809117da 0x265443789531226 0x1e643c789df0e0a) (w 0x17f40ce8ad910fa 0x10e4238887f0fe2 0xf6c217841b08de 0x18fc26a884510f6))) (q (q (w 0x323c43b848d0e4a 0x11c65498612885f 0x127a246c09f08b9 0x168413a4725896e) (w 0x323e12582709527 0x2a4c2ef4cc7813e 0x32445ee8c0c9527 0x325c28b851d110a)) (q (w 0x2114439887b1102 0x19bc65d4bdd89aa 0x153628e854c9977 0x220c4078b4910e1) (w 0x13e40de818b1693 0x33c625f856909ee 0x21fc679c46f193d 0x221267ac87d0bfa)))) (q (q (q (w 0x145c28e863b0d6e 0xd44288862106c6 0x1dc436a89ed0f76 0x54c65484950ef2) (w 0x21bc35d854710ee 0x15bc2ce88810472 0x17645f685dd13be 0x9d25f6c87507ba)) (q (w 0x174c2d086bb08a6 0x12544f8459d8b3a 0x82c00a45a19952 0x20ac34486510b4e) (w 0x54c28e85a11102 0x1ae42a388771926 0xf541ee84d510f6 0x10bc1f4884710ea))) (q (q (w 0x14a44164cf7998e 0x18f42b487b5036e 0x220c28285091102 0x21bc67b8ba316fa) (w 0x22142ce85df0492 0x17842f9843d0bde 0x21d420b83d517da 0x10bc26a863f19ea)) (q (w 0x16764e5892c8a0b 0x11240ae8ba31925 0x21ec1ea8cf50a0a 0x104c5f64505885e) (w 0x2f222f9c51d0a1e 0x1d64438870f037a 0x188433f81d70632 0x2c1c441880f0c7a))))) (q (q (q (q (w 0x12542f988771572 0x1f343b887bb13da 0xf7426a8ca90ede 0xf6c56a8885085e) (w 0x161c43d863f0a0a 0x21fc22186168be7 0x21f453a85fd0bb2 0x22145ea882d0be6)) (q (w 0x1dc44f6849515aa 0x18fc28283db1952 0xf7444084d510f6 0x175413a4443885e) (w 0x2f6428e80088be7 0xec2f983e310ee 0x211443983eb006a 0x220431f842f09aa))) (q (q (w 0x2f72004c8750886 0x13ec43b880f0332 0x1ca414747b589ee 0xad42a387a319e2) (w 0x188433f887703ae 0x220c31e80c30c4a 0xfa442380b90f6a 0x1d2466380090b0e)) (q (w 0x1dbc3e687bb0ef2 0x2f5441684430bc2 0x32a43b889ed092a 0xf7444084d510ea) (w 0x18fc28283db085e 0x153443b400990f6 0x1e3c004845f08f2 0x135443a8ca90ede)))) (q (q (q (w 0x2621783dd1102 0x42c061c0631341 0x60c0c280b90a4a 0x62c42385a10a2a) (w 0x5ec0be83e90282 0x17f4135826910fa 0x20b4004887f0bf6 0x331c422869b17aa)) (q (w 0x1c1424a84c3097e 0x32a43b889ed0ef2 0x21ec31f850507b6 0x10bc1ee888109aa) (w 0x14c2004c8750886 0x42c3c58913033e 0x1a420a89a10eca 0x168428a8351083e))) (q (q (w 0xe5c437887102a6 0x1254422815f071a 0x27b43bc86d50e0a 0xd8c4428ca90ee2) (w 0x2c1c5c3880e8887 0x5142d0851f10ee 0x211c05c8443105a 0x21fc2fe887d07d2)) (q (w 0x244428c910d66 0x21d465487790e0a 0x331c21783dd09aa 0xf6c26084bf0946) (w 0x220443d863f0a0a 0x153c22f8bd88013 0x2572221c51d0a9a 0xeac111825d0196))))))))) (q (q (q (q (q (q (q (q (w 0x30bc1a78b1f0d4a 0x1474160815306d6 0x1d9655d86a48b43 0xbfc34786811105) (w 0x17843528363076a 0x135430c86170b5a 0xd401d82748d1f 0xd8c124835b12b2)) (q (w 0x21c42d0876510de 0x10bc43c8bd90d1e 0x1b543a4851d0c36 0x24743c887df0f32) (w 0x110e26a84430f26 0x110c2258a8107d5 0x32444428cc7085e 0x32ec43e85fd10fe))) (q (q (w 0x21ec31f83db0012 0xec2f944438a0a 0x2d0c30b83eb089e 0x21fc217854708f2) (w 0x2465d887d0bfa 0x21ec31f850507b6 0x2422188768013 0x10be30d8aea8013)) (q (w 0x1aca221c7cd16c9 0x82c2d3444b8732 0x16864cb850e8a0b 0x27bc26645f38a9e) (w 0x32645f7463f8a2a 0x1e2e43d89408d1f 0xeea3dac47b0ad1 0xcbc1db4941866a)))) (q (q (q (w 0x2c1a5b2c38f132f 0xe3c1db4b87971a 0x2f6604e82729793 0x2f761c9838f0f15) (w 0x8625f6c5a30431 0x82c1374c938462 0xd7c06c835a9933 0x5e4133808899e3)) (q (w 0xcd43c54cf582ee 0x5140c24cf7865e 0x33ee145862299f3 0xab267ec47508a9) (w 0x28dc17142ad859a 0x1a5c31d82ff0c42 0x7ec5324cff8d22 0x29962d285ab0b5a))) (q (q (w 0xeb2680c1ed1431 0xb2c1d14a6994d2 0x341606a81dc9a07 0x18e431882cd0551) (w 0x34261238bfe9a0f 0x9d2685c21305f5 0xeb2686c1db03b2 0x17ea0d2c369034a)) (q (w 0x11a43fc4d0f887a 0x344e14586249a23 0x104c68ac5e10bb9 0x34663dd86249a2f) (w 0x1ea68dc28b05bd 0x16aa03dc26504d6 0x1a8201ac033006a 0x18d446c4a439486))))) (q (q (q (q (w 0x347e2dc85a69a3b 0x15ac690c53502b9 0x317e5118c5e9a47 0xaba692c40307d5) (w 0x1fc5254d278596 0x38c0b1407f80fa 0x170c30840e3828e 0x1846326882a828f)) (q (w 0x1ac2694c66916f6 0x16043ec85f10716 0x2b7c34889690592 0x18c406e8d290d2a) (w 0x34a6334864d0c66 0x10ce2ed84330bbd 0x20da695c10d099d 0x6743fa4d2d86f6))) (q (q (w 0x2dec4154d2f9142 0x50c41e4d318cd2 0x14bc2a74d33912a 0x34de2f685da9a6b) (w 0x1dc0ee803504e1 0x176c13485df06be 0x1f641228d371586 0x1a544b48adf0592)) (q (w 0x1a442c0863301ba 0x25a633486311a62 0x19a44b483d11055 0x15ac0b5854492d3) (w 0x3c3c64ac38ac6 0x9ba698c8e70026 0x4c0078d3983b6 0x34ee009800f03b2)))) (q (q (q (w 0x2244009800f1095 0x9bc0378bb49a7b 0x33c411e8bb584e2 0x34fe11e835f047a) (w 0x2ed269ec0151a79 0x5469d4d4199e2 0x35066a0835e9a77 0x350e35884c50cc5)) (q (w 0x290c33e4d458d6a 0x4c00a884e9487 0x258a6a3c8a5001e 0x2e9a4b1c633144a) (w 0x352624a8ba78c7a 0xd723e8c7d10cfd 0xf26a5c36104c6 0x19cc2d5403d87d2))) (q (q (w 0x353e2b985aa9a9b 0xd6a6a8c5730b4d 0x8b41374d53859e 0x17c46a18c329aab) (w 0xf742d54c338716 0x355e1c58c369a87 0x1aba331ca9f0cc5 0x17dc6804a9f98a6)) (q (w 0x35662f885da98a7 0x2a541af4d5b8482 0xb246a94d5d847a 0x198633186609aa7) (w 0x198e28e851f1085 0x20ba6afc47f0c31 0x184a6b0c88d0a3e 0x10ec0be4d638bd2)))))) (q (q (q (q (q (w 0x22126b2c5390ad2 0x147458f4d678a3a 0x201c31e88029ad3 0x159c56685449ad7) (w 0x35be32686b09adb 0x22a3b9c773194d 0x35c605780b50876 0x4d239ec7df0e79)) (q (w 0xeda529c13d14a6 0x9246a94d7386fa 0x35de12485de9aeb 0x34ea5c7c63b171d) (w 0x35e61bf837d1aaa 0x35ee1e783d10a89 0x2b4a513c663144d 0x9246aa4d7d9af6))) (q (q (w 0x360619b83ba9aff 0x159a6c1c24919e1 0x361633f851709aa 0xd46c3c21504e5) (w 0x120424383da806b 0xc401b82728903 0xbd46c5cd051b13 0x150a6c6c6b905f6)) (q (w 0x131429f8437134a 0x34de1208d369b1f 0xa5c00a8d9194ea 0x10345b34d93854a) (w 0xd726cac6930d2a 0xb3416b8b0f00ea 0xf4423f8c0a9b2f 0x17a45eb8a869817)))) (q (q (q (w 0x1ac46c786b497af 0x36662cc826e9b1f 0x1ac26cdc08d04e1 0x36762f4865b070e) (w 0x241c6cfc5c50c31 0x368e23f85629b43 0x1ac26d2c32b19a1 0x27ec1ed4da78bd2)) (q (w 0x36a624483da93f7 0x36ae2068401124d 0x177a6d6c5c10a09 0x21926d7c4190496) (w 0x145c35a486589ca 0x35c17b8c929b63 0x27422c4db3801a 0x36de2a3847b1b6b))) (q (q (w 0x36e629f839b0d6d 0x20426ddc4951961 0x203a6dec89909ca 0x20626dfc88309ca) (w 0x236a6e0c4dd09ca 0x370e6e0882509be 0x371646084f1102d 0xaba6e3c3230775)) (q (w 0x18b6166862d01ba 0x37266e18dc51199 0x1a826e5c2cd05e9 0x137c46c49899312) (w 0xe541da4dcd9046 0x1c6038826e9b9f 0xbec17a80d5055d 0x9bc1098a18855f))))) (q (q (q (q (w 0x37460f6826304d2 0x25926e9c40b00a5 0x1c41394dd58496 0x375e220808880e3) (w 0x37661e78b071321 0x1a5c34984c118bd 0x329c650862698bf 0x8c41394ca1892a)) (q (w 0x37760c68c549bb7 0x37226efc3391695 0x1a426f0c4d50d2e 0x16141ec85810a0e) (w 0x91c6824de387a6 0x1d9a6f2c35d06be 0x101402947678e3e 0x37a61248b0e9bcf))) (q (q (w 0xf6a6f5c0f3027d 0xf542834ded8cbe 0x15fc5454def879e 0x15d62bf85749517) (w 0x30c25b3c58116cd 0x19ac6124c318cda 0x33de1928cf6984b 0x2d924abc9571a5d)) (q (w 0x6fc4a04b65836a 0x2fb601d8bec9a5f 0x27926e0cdc11b89 0x19b45b449e58cd2) (w 0x1f6600a87d896d3 0x2e226e2c475028d 0x7d46294b898cda 0x37c6120827098a7)))) (q (q (q (w 0x2e4a55ec3d31579 0x7cc6194b93831a 0x1ece1ea87b29867 0x2bfa3b5c3c10ed5) (w 0xefc3904aff89be 0x36565108d948e43 0x16ca6dcc1f51b71 0x3408b45b38af2)) (q (w 0x151c3d94115822a 0x1ece0fa8d00822f 0x2fda680c0111a11 0x1b7c0494bf7835e) (w 0x64c42146c38d86 0x224469e46df91ba 0x289433386329a13 0x37ce1088c1c9a7b))) (q (q (w 0x324a6fac37b1465 0xed201dc03b0b36 0x37de18e859b8722 0x34ea6fcc31d0769) (w 0x368a6fdc323063a 0x7ec1394dfd9af6 0x16042c186129bff 0x98c4d487b29c03)) (q (w 0x81c50c4e0384d2 0x19c46934e058426 0x3401882fb05e6 0x351c11f81e89a4f) (w 0x18fa703c299054a 0x382622c83dd0826 0x173a705c0751769 0x29ca2e7c5a717f6))))))) (q (q (q (q (q (q (w 0x69a5fdc513133a 0x280c41541a78c7a 0x383616b86929407 0x342a707c53b0d65) (w 0xdcc5394d0b8ce6 0x176c21985fa9c23 0x343600a8d0c9c27 0x3c00980150f39)) (q (w 0x106435f4e1591d6 0x230270cc00b1c2f 0x387646c8e1b994e 0x232c70fc63d119d) (w 0x388e1248d409c43 0x9ba712c0d302b1 0x26743514e278482 0x104402a499d97aa))) (q (q (w 0x11f423c81c89c53 0x1106220808a9c57 0x34ea716c09d0161 0x1762717c37f06fa) (w 0xd72718c617088e 0x174c3094e3381a6 0x38de15189629c6b 0x188271cc5f70d69)) (q (w 0x198462e4e3b892a 0x14a45cf4e3d8bee 0xec469f8dfa973f 0x38fc71783b89c7f) (w 0x37ee2bf8dfa9c7f 0x77a720c2490bb5 0x15fc0078013002a 0x19cc10985ce9c87)))) (q (q (q (w 0x391e14a87d89c8b 0x23e2724c01503b1 0x2102725c8fd0c7a 0x14a441f4e4d8a52) (w 0x284540845c9c9f 0x394619b83b49503 0x33c41af807702b1 0x39560808ca69ca7)) (q (w 0x10262e584091909 0x19f2540c6b91501 0x1f40b24c858b5e 0x11a42a84e5780ce) (w 0x396e0c583ba9cb3 0xbda72ec6710c69 0x397e1518c0f006e 0xdc1068e4705ed))) (q (q (w 0x398e13c87569cc3 0x329a732c23d04dd 0x11a44954e6789ca 0xcc01882fa9cd3) (w 0xd840378a949cd7 0x34c1b04e6d86b6 0x39c6150835a9cdf 0x19cc739c21305e9)) (q (w 0xbec1078e469ceb 0x1a8a73bc67305ee 0x18625c7c511171e 0x26045394e799c56) (w 0x11e430c49818a9e 0x39f622385de9cf7 0x17045828cc90d2d 0x3262664c3370cd6))))) (q (q (q (q (w 0xcd44fe4e7f8492 0x3a0614582e093fb 0x3a0e6a98d551c85 0x3a16190832b1c85) (w 0x207400980151019 0xbea743c81d001e 0x1ae41948e89840e 0x3a3611e8cf09d17)) (q (w 0x3a3e00a800f03b5 0x3a69cc1d91a71 0xed41ca83911c02 0x34e470080129d23) (w 0x3a441da83950722 0x34e470080149a73 0x34e61da8391072a 0x1a4a748c7bd0dfd))) (q (q (w 0x1a62749c6690c9a 0x11bc30986a9184e 0x7c41cb81c90c32 0x34e42e283b51b02) (w 0x6fc1cb8e789d2b 0x34e42e28d811d2a 0x158434c4e79876a 0x39e430986190d52)) (q (w 0xed469c85c51b02 0x160c2fb8d3a8ac3 0x34e62b083370662 0x34ea73cc3830d61) (w 0xcdc1988e959c02 0x8e41374e978ac2 0x1a2c62e4e9983f6 0x3a5c1ca85610c26)))) (q (q (q (w 0x3fc40b45619a72 0x3c42c4d39821a 0x22274bc013002a 0x1ae0be817900d6) (w 0x222a044c145105d 0x21d274dc8110202 0x3a7669c880f0202 0x3a7e0ca81990ff5)) (q (w 0x3a5a750c013002d 0x3c39f4e9791a6 0x3a8e46f8013002a 0x34c2752c391076d) (w 0x11f430c4d31802a 0x222c086886e9d4f 0x3772755c6711d53 0x4341714925924a))) (q (q (w 0x3abe0a18ddc9d5b 0x2fc2758c1111a09 0x9146ac4eb3853a 0x3ad64868b509ab3) (w 0x3ade18381970755 0xd341a780650475 0x33162e08cc49d73 0x762739c6b91ce5)) (q (w 0xdc16b8d971c66 0x1ae416982f505ee 0x1e045ea4d97859a 0x5d404285409d77) (w 0x1254689454182f2 0x191c39487c89a27 0x307a394c2bb0522 0x1a8c2a78c1f8c76)))))) (q (q (q (q (q (w 0x16142c086909d7b 0x3b0629c8b069d7f 0x9ba761c197103d 0x2672762c35b05ce) (w 0x39724cec37b0a52 0x17a430b4e5d8546 0x32ce65985129d8f 0x60c07c89b105f9)) (q (w 0x1d04116890b126e 0xacc1b28ced068e 0x46c1a081970d72 0x3a409142b3874a) (w 0x1af43ab86e307f2 0xd442a980610d96 0x24dc376898b030a 0x147c28d85191216))) (q (q (w 0x2fdc3a087450e8e 0x3f407d81970756 0xfdc10d893c8247 0x18ec1698683068e) (w 0x145c28d85190d66 0x24744c5854f0aa6 0x19dc17f87450e8e 0x2a84359421b874a)) (q (w 0x24a341c2ff0a2e 0x1b0436286dd04f6 0x3ec07e80630d7a 0x26540c1818516d6) (w 0x153c3cc878f0e0a 0x2341394093832e 0xd1c0c2822d0d97 0x1acc3eb82d30e0a)))) (q (q (q (w 0xebc04985170d06 0xdac1b388cf0436 0xe9433b82ff06c6 0x230c45881970236) (w 0x48c487409390a6 0x214c46080930756 0x37040cb88b11186 0xbfc0a982b30236)) (q (w 0x118c58840938cee 0x1c2c1e6804510ae 0xd9c07486e70db6 0x7406083c106d2) (w 0x15e411384b507fa 0x133c26883ab075e 0x1a0433f8121023e 0x247437689b90e82))) (q (q (w 0x40457386ff1216 0x37040a982b30126 0x65c08d867705fe 0x21d474e8bae808b) (w 0x3061098a0e8127 0x1862091c20904e5 0x11fc56483db0806 0x1eac2f3421b918a)) (q (w 0xd1e18c8be08567 0x14ae296852b0ead 0x3412341c2391c25 0xa6442a46db8496) (w 0x1c2e30d82ae8dbb 0x742550c29b06b9 0x346c0128eb903c2 0x24dc3958e810516))))) (q (q (q (q (w 0xc3418186cc83c3 0x39b61238e6c9d73 0x2daa764c155130d 0x2e843504ecb8826) (w 0x1fe25d0c7df123a 0x388467d4ecd813a 0x16bc4634cfb9196 0x1c4e38981d09d9f)) (q (w 0x279a768c0250d8a 0x14742a84ed38482 0x3b5e04f82709dab 0x261a76cc0a104e5) (w 0x8441394edb813e 0x14745194edd8142 0xfd412e8bbc9dbf 0x153c35284a5083a))) (q (q (w 0x262c3ee85110aa2 0x32cc39d89370f0a 0x14740a9837506a2 0x1af2770c19f06d6) (w 0x17f4463414f829e 0x28fa772c5731dc7 0x186c77286330bfa 0x227c46188b11dc2)) (q (w 0x16e45824ee78472 0x183464f88c89dd3 0x1354613892d08be 0x25bc1d689c50d2a) (w 0x1cec4c588c5033e 0x24dc3a08eb7102e 0x21d444f836b069a 0x3bb64f488c09dd7)))) (q (q (q (w 0x21d4465828b1dd6 0x38846c28a729ddf 0x232c34d88cd138a 0x3bc628086949b0b) (w 0x295c779c5fd1dc1 0x230c458896f0612 0xf6a77ac875113e 0x37ac2b585350816)) (q (w 0x36142808acd0ace 0x1ae477a88c1036e 0x1ce448e88c51dde 0x1d0475b88170fba) (w 0x232c145834d126e 0x37ae43a889f06d6 0x61a777c5fd1191 0x338408482e30042))) (q (q (w 0x242c395893706a2 0x28cc27687410a56 0x23344e289ad0756 0x21d442988c31162) (w 0x14ae44f819f06d6 0x3bca4d6c5731b59 0x8e4779c8c31162 0x194442a89ad118e)) (q (w 0x227c773863b0a56 0x1ea2295c2410472 0x181c29687a98e12 0x18ec35086a304ba) (w 0x1d043ee8eeb075a 0x24dc17f83050602 0x232c145834d12de 0x214c461819f0a56)))))))) (q (q (q (q (q (q (q (w 0x8e444f836b10ea 0x2c9c6c2452b9dda 0x227a296c89f138a 0x1cd2593c2391de6) (w 0xeac41a87410286 0x2c1c2b5818b036e 0x242c4894735918a 0x65c75b8d858e82)) (q (w 0x2d8c39a88171d3a 0x271444f887508f2 0x17f4464889f06d6 0x1ae459388c10472) (w 0x19a430d8a3f0cde 0x145c3b247358a56 0x17f446484791546 0x1404593c8c706d6))) (q (q (w 0xdac75b88170cea 0x19ac2964ee790ea 0x1ae444f836b1dce 0x14b477a88c08a5b) (w 0x24dc48e87410fba 0x232c145834d0e72 0xdac43a852b0e6a 0x14ae4458239113e)) (q (w 0x14b620981531635 0x178439ac51d0d49 0x26543ef852d0bba 0x67c1d587410e86) (w 0xf4410d4ee786d6 0x86e2a384791686 0x227c4e28ee71dd9 0xeac3bf8b6a9de7)))) (q (q (q (w 0x15ac20985170316 0x2d8c55c821b1546 0x3b9c46084790a8e 0x17f4464836b118a) (w 0x105c2ee477f918e 0x308a77cc5eb1def 0x309c34a86970c9e 0xbfc18388171df2)) (q (w 0x23142fe88c90efe 0x30941ed477f918e 0x1dfc2b98433144a 0x227c43a88c51de6) (w 0x123c2e886368eff 0x54c20989950a2a 0x2c9c58388168ba3 0x23143a087dd1d6e))) (q (q (w 0xfb455a4b2786d6 0x1494290876b1546 0x2dac28a82890a2e 0x24dc4ca85d1069e) (w 0x86c2098153164e 0x3be477388c108f2 0x231446185fd1192 0x186c51f866f06d6)) (q (w 0x21d43bf8669138a 0x2c9c46045d1913e 0x1cec49b87850a5a 0x10cc2ef8153069e) (w 0x232c145836b14ea 0x75c67087a28eff 0x3a041a78cfb004a 0x1cac49b87e912be))))) (q (q (q (q (w 0xdac34d88531162 0x2ef2593c8cb0516 0x12b41fd842b0c0e 0x19f453986a104ba) (w 0x1f343ee83a90cfe 0x27147108b270e82 0x1a6c46188b1119a 0x21d4465889f06d6)) (q (w 0x1c5438e81e08753 0x9408280650d92 0x24dc16f8e81069e 0x25bc1d587410e56) (w 0x3bb4145836b033e 0x161c46588531162 0x147460940258efe 0x1c560a9834e83c3))) (q (q (w 0x307c350471d926e 0xeb43068607125a 0x1c743a0878f0fba 0xdac0cf81e11192) (w 0xea401282ff1dda 0xa2c44f877f0b0e 0x15aa012c8751196 0xea20f0c54708f6)) (q (w 0x21d43bf85870cd6 0x1744012c025113e 0x17465c381e08753 0x15ac2b385350901) (w 0x1fe42e888348eff 0x135428b8aa292df 0x1a6c7108cab1466 0x14ac1d44b279196)))) (q (q (q (w 0x25bc46043a99116 0x62c0cf819b0322 0x14ae0cb8817118a 0x1544352845f1575) (w 0x289424f496f8a3a 0x6d41d04b878c72 0x355474e83b50776 0x86417181ef03da)) (q (w 0xd4411c826f03f6 0x1bf437f87370d9e 0x1a6c04680a112a6 0x2b2c42a4c1382a6) (w 0x3a7446081c313fa 0x262c3ee891312de 0xd4439d89370da6 0x304c13882390482))) (q (q (w 0x2324445887502a6 0x1aec5be8a3f0bfa 0x1cf437e496f8c36 0x23422689530c2e) (w 0x42403186408e7b 0x254c320c551020a 0x1cec369898b1226 0x9c411c83511966)) (q (w 0x2324460851d0e7a 0x214c46385fd0a8e 0xfd43b5473d82a6 0x123c31d8b9c9827) (w 0x18625cec6390c66 0x15cc5ce4c1f8b32 0x1cf477681530a3a 0x222c4b7873d8d72)))))) (q (q (q (q (q (w 0x2c8a4b7c3a910ea 0x3724670c51d15c6 0x23043fc88171d3a 0xee40de81b9036a) (w 0x320a67dc6bb0cd2 0x13a423187df177a 0x300437e8dc109de 0x205c74e8b2319c2)) (q (w 0xee40dc81b50ff2 0x17f42a388c10a3a 0x54c46188b1118e 0x10742528c1289df) (w 0x2c6c288854f0aa2 0x242c05c89ed0f1e 0x2844a989870dfa 0x54c461808d013e))) (q (q (w 0xce44b14c138a3a 0x1c144898e9d1602 0x18e424785110f0e 0x14742b981530d36) (w 0x33ec35c85471182 0x20d467d861b09de 0x258e1b1837306e2 0x25be1d4888b12de)) (q (w 0x3a74773c1b50771 0x2e5e5cb847e9ddb 0x2e3e3ef89ed171d 0x244a779c39310a9) (w 0x23466f4eed9dda 0x3bf60c28efb86a2 0xeec1c9833510a9 0x3bfe0da8b650772)))) (q (q (q (w 0x7ec1a889e114bd 0x297e13882730472 0xb8a780c1fb04dd 0x1cdc36783511d32) (w 0x1cf2781c6fd0dfe 0x222c35d887512c6 0x2a0410c473d8752 0xe8465981ef0826)) (q (w 0x9c41398a950472 0x50c1b1869b1826 0x230441a852f1116 0xed477f83bb0386) (w 0x19bc52c830f102e 0x186c1d488750e7a 0x3bf239ec96f05fe 0x3bca4b1c7050daa))) (q (q (w 0x6f41dc8acb1b02 0x254c3208b1a92df 0x1b4c3c2898b1226 0x14740a9834f0e76) (w 0x124c1fa87208c83 0x153c2a88069083a 0x1e3c1a98b1b0a22 0x1bf4485873713da)) (q (w 0xd8c1b988351dda 0x214c461851d0c82 0x29660a988750516 0x3bfc1dd8a951475) (w 0x2340e18a818772 0x1b4c48989531d3a 0xa2c34d834f0e76 0x2964460815310ea))))) (q (q (q (q (w 0x6f41dc4eed9116 0x3bb41b18373106a 0x232c4458a591182 0x8e40fd8a6294b3) (w 0x3bca531c27104e6 0x98c7804eed871e 0xeec17f8a3b05be 0x1cf452c4a3b8772)) (q (w 0x3bfc40b473d8752 0x3bce0c98199106a 0x2a0441a818f1d99 0x622540c18b1dfe) (w 0x2f62782c3511336 0x1fe441a8eed045a 0x2a0440b8195031a 0x2a060c583b90776))) (q (q (w 0x20d451d814313c5 0xee41b1888b0d36 0x1cf434d8a8093c7 0x3bfc4f143a98752) (w 0x194419886948e7b 0x23046e48e6893c7 0x2a062348ed49477 0x227c1b5871d0e81)) (q (w 0x39a618382e08e3b 0x67c29585471181 0x21d442986409dab 0x227c1b583a90506) (w 0x23457c4f079116 0x205c74e830714c6 0x1c741d54a6390ea 0xdac35d8669138a)))) (q (q (q (w 0x3c1c4608547113e 0x1c7644583a90506 0x3a741838a8d1d6d 0x227a546c875102e) (w 0x9dc5254af99daa 0xeb408283050602 0x1b4c3a081830756 0x1cec49b8091011e)) (q (w 0x2bc61b5834f15e2 0x3baa38ecaf90e39 0x140409c4af99dea 0x1fe457c88c10382) (w 0x6441d58af1138a 0x24dc41a87410286 0x9411c834d1bd6 0x35406882cd0592))) (q (q (w 0x2a3438e82b10556 0x21d442988c31162 0x227c1b583a90506 0x42435e40259116) (w 0x2a362368b068e3b 0x2ec00f83f50e99 0x1a8c2148059096a 0x6140c1854f0aa2)) (q (w 0x262c3ee816502c6 0x1cec49b86f70da6 0xdcc0a1852f069e 0x3bcc32088748853) (w 0x1d5438c464190a6 0x13a42c3846915e3 0x13bc600841d07ea 0x54c28e8aef19c2))))))) (q (q (q (q (q (q (w 0x205c77988c31162 0x1fe2277ceff1d3a 0xdc467d84ef17e6 0x10a441a864106c6) (w 0x22c446188531de6 0x147460044ef8c36 0xa0c277464182a6 0x2964012888b0752)) (q (w 0x60a277c0251de6 0xd8c52cc1530f96 0x3bfc0de8e9d0772 0x941d482831116) (w 0xe8257cc4ef1182 0x70c1dc82cb152a 0x29640c28e9d011a 0x13bc46080250d36))) (q (q (w 0x50c1a7873b0da6 0x222c57c883506e6 0xb82277c3a90506 0x296643a8eff1d3a) (w 0x20d40c6873d102d 0xd3c39c86cf14b2 0xeec1b182ff02a6 0x21d4277818b0772)) (q (w 0x941d482831116 0xb2c16483b4804b 0xe641cd88548753 0x1cf628b8e5889df) (w 0x296648589371df9 0x233a57cc5bd1ac5 0x14fa670c0250bd2 0x37ae35a8cfb97d6)))) (q (q (q (w 0x17c47694eeb8bee 0x3bac46485fd118e 0x17a46f54ed3918a 0x114c2d54deb918a) (w 0x82c2b98ef584e6 0x17f44638a3f16fa 0x18ec5264efd9192 0x1abc3298a709e0f)) (q (w 0x17a430b8beb0a7e 0x3bf630d8efd118a 0x3c26208840b0c31 0x231c51f857317e1) (w 0x1ac467088c90bfa 0x13bc76988550caa 0x94467861b1dfa 0x3c2e583856699c3))) (q (q (w 0x4e409a802d14a9 0x185a786c2cf05aa 0x194c3548f0f88fe 0x3c4e52c87409e23) (w 0x2a1a78ac0331925 0x1a5461385e917be 0xbfc4e2864d0cd2 0x3c4c1d54f17918a)) (q (w 0xda401288cf1e2e 0x227c44588350286 0x15cc4f289c49e27 0x17f43a088c70756) (w 0x3c4c464889f14b2 0x227c1b48025119e 0x338444588350286 0x233c77e84ee99c3))))) (q (q (q (q (w 0x13a43b54f13804a 0x1444170854f0512 0x10744f686cf0f1e 0x300437e86ff1216) (w 0xfb40a9891315de 0x195435985170a7e 0x230c77e8ed310aa 0x3c4c30d888b118a)) (q (w 0x3a7401288cf1182 0x21d444f8817060e 0x3bf4769885489d3 0x3c4c769c6b30caa) (w 0x338446784e90a76 0xc1c78144e9804a 0x20d41b481431bba 0x338440b8e9d09d2))) (q (q (w 0x13a644f88751116 0x231c2fe8d631191 0x2d2670c20b0462 0x5742b14efd809a) (w 0x3c5e28f8cce9e27 0x333c21180e50ed5 0x27b40b2816301c6 0x12a432540e38dea)) (q (w 0x163c1108ed08c97 0x271433e895f1d02 0xa2c42988c3119a 0xd941b388751196) (w 0x17f452b4221913e 0x1dae0db89a28b1f 0x3b3252cc15314b1 0x3384464827304fe)))) (q (q (q (w 0x1acc35784ef0bd2 0x13bc3548c449d9b 0x328c42a4c459bd6 0x24b462184d51bd7) (w 0x3b462fe860d118e 0x196c7688c451191 0xeac1d689c51d9a 0x222c52c87410f1e)) (q (w 0x296644f8025119e 0x231452c876b1181 0x30aa3b5c025119e 0x23242fe88c7184a) (w 0x8842b78c450cb2 0x2474359863b0c46 0x1d043a2872b0fd2 0xa2c01288cf118a))) (q (q (w 0xd8c44588751196 0x1f340eb87b88443 0x182c13c867d0f46 0x230c46689c5075e) (w 0x182e2fe889f10a6 0x182c613865b1bd5 0x23242fe88c70bde 0x233c4628c430bd2)) (q (w 0x21d4465828b004a 0x1acc35a863b1116 0xd8c01288cf0442 0x222c44f876b06ca) (w 0x182e61386968443 0x1172110c4e90441 0x9c435d8bed0baa 0x94467827319c2)))))) (q (q (q (q (q (w 0x17d430688c88f73 0x230426a8c27125a 0x1ae4496cef10d2a 0x233c46286af0f72) (w 0x99435a47b9804a 0x1ee432d885504c6 0x233c1398ce104e2 0x24b435747b9804a)) (q (w 0x17dc42a492d918a 0x271404687b894b3 0xeac1d6818505fe 0x1b4c49b87411316) (w 0x232c145834f0e76 0x20d41b4814310ea 0x8843dcc88b113e 0x3a641a6422189d2))) (q (q (w 0x1934334892c97db 0xeac1d682ff138a 0x1cec49b898b0e82 0x20d43dc8143069e) (w 0x94467888b0ed6 0x1dae1108283113e 0x1ee616582cd0d65 0x5ec35b81b31bad)) (q (w 0x3440f982cd02f2 0xac4155801101b2 0x6cc1358dd68557 0x364068817902f6) (w 0x18a43168d070022 0xaac35986b50c56 0x1dac1b18369106a 0x94467888b0442)))) (q (q (q (w 0x13a44654221913e 0x21d444582830516 0xd8c76988ce8557 0x227c5318369106a) (w 0x222c01282ab0442 0x1cc436989128563 0x13a643a8e9d1d02 0xc1c15888cb1116)) (q (w 0x227c43a8221102e 0x129420e874c8443 0x41408480630563 0x2dac288854f0aa2) (w 0x1e144c5891312a6 0x54c1a7873b0da6 0x14fc29d83ed1182 0x214c46288c31162))) (q (q (w 0x50c522462d8a2e 0x42402c86bc8d6f 0x50c58a8185020a 0x1b4c0b2825b0d8a) (w 0xc041a7873b0dee 0x22c41d683ab060a 0x227c43a88531186 0x357a02cc1430a2e)) (q (w 0x1adc02c476b8b86 0x16643a862d106a 0x41408480610561 0x2dac288854f0aa2) (w 0x262c0c1818506a6 0x1d1c4858937132a 0x2daa158c1530e82 0x18403183531332))))) (q (q (q (q (w 0x61408281090d7a 0x13ca316c1530306 0x1e3c288854f0926 0x18b437e890b13da) (w 0x7943be89d31196 0xc2418285030d8a 0x230c45882ff138a 0xfb408d887510a6)) (q (w 0x3bf2249c89f02a6 0x1fe446481b30912 0x234362827b04fa 0x230c45881850c5a) (w 0x11aa13ec15310a6 0x79413c876904f6 0x10743aa87570e1a 0x14442a78551094a))) (q (q (w 0x242c4f6878f16d6 0x124c1d7827d0dfa 0xfb446081530562 0xd9441a853f0a76) (w 0x22c402c836706d2 0x21d442988c51186 0xf2a02cc517113e 0xb742a78367094a)) (q (w 0x33b41d7841d0a22 0x27b4367878f1d6e 0x1bfc48582b11802 0x54c4898aef0dfa) (w 0x14fc29d83ed1182 0x214c46288c31162 0x3aba13cc3070a2e 0x20d41b481430f96)))) (q (q (q (w 0x16440b8e9d04f2 0x21d444582ab0442 0x3b5444f8025119e 0x13dc2b34059913e) (w 0x18ec5434221980e 0x9f622f8b0c84f3 0x159c2b484f90901 0xac632686b28557)) (q (w 0xb763a08937152d 0xc3c1db81c3102d 0xcbc5a543cb85fe 0x122616986b288d7) (w 0x28ea249c2331ac5 0x215424988c9151e 0xbfc1a287f90912 0x3bfc1dc83b50372))) (q (q (w 0x233401288cf072e 0x13ce02c88c11de6 0x12261c884890769 0x17a43cc8b370c2d) (w 0x222c0a1851f12c6 0xd8c4608ef309ef 0x2f6468885508c5b 0x1ade4b18ce10f32)) (q (w 0x50c46087698a3e 0xd8c244839510aa 0x18b446488c11de6 0x233c02c84f3106a) (w 0x2962316c88b004a 0x17c442a477d8926 0x205c6e489248f97 0x1ad431d87cb066a)))))))))) (w 0x122446688750d66 0x233c27988350286 0xed417f888b004a 0x279c62d00b2))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14564114486),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(18,102266796220502),(23,69521204522110359302250644),(26,135255434215559),(29,128106460790951),(30,8523143442064859005063),(34,67708073979508564123148313),(40,574464631308560197743736389766),(44,105565600006230),(53,544755279439118145865691332752),(56,1360011),(60,13624262795),(61,8744666513181148037259),(63,16616688715103144019930474951534026758),(68,102265050841115),(73,450656117724162254932422164506),(96,130307631538349),(97,2804242887868810387462),(113,38091657701541208186002454089312995493130008739865),(138,12215058583),(139,123708817064096),(145,11342561415),(163,1121528814205796553),(167,117570471193471488425607174),(173,12483526811),(174,125359426797777),(192,29319845686869884164816910),(210,11806208973588706598929),(211,309521584070576445756906119185),(232,1324114368224616454),(235,23757373539),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,123709554950289),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,136355079839911),(257,1751929944545746950),(258,1468229558448218118),(268,1035927981128999046),(269,8892366595151049080918),(272,75264524628598619127906464),(277,124523196595302106745061384),(283,37782510927659966457446429),(285,163830185680906),(316,139104395952245),(318,113647918919402609286062105),(320,277328793864097631546246447120),(327,11289668611578937106450),(328,11289920813158069854226),(329,11289920815357093109778),(340,837769598330101906),(341,68917073752787106550456465),(342,1103514961828012178),(343,74357866968202067710476454),(344,1139547611231649980),(345,1819515829424324652),(352,114859759342597481028821024),(366,11843327642267988451354),(416,1116998273120780440),(418,1116994424628682904),(419,11806461196059701379097),(442,37781330205425513064038426),(468,12953493683),(485,68009198643278599135109175),(486,14794739153262386675778),(497,132506252296327),(511,139104395796679),(516,8855486620552499118248),(522,181424519471114),(532,2535548817783202240660741470552093),(535,124807925784691),(536,1026942225639629000),(537,15168282794),(544,1067447680156934282),(545,124528251687765581784162329),(549,1139544860908757149),(565,1013416031648391321),(568,132506721820814),(571,125358554357905),(575,1085492869623087313),(576,1026944424327389329),(578,8523422681736376803474),(580,139102986444981),(582,122059348295819),(585,139104395665577),(588,12470512451469814947858),(600,212523165492200682788326650029407069528578917757329434),(628,55011733120625275260305440),(631,1139514620849135702),(633,9150593987835231387734),(635,626470504521659892373567832093),(642,1108013067185963177),(661,122051562577953),(662,1558357079889813563),(671,1139536064882999453),(672,5111721881337825933207185560600721),(678,1585335794821431376),(688,139104932995265),(696,1139536065151565984),(698,16577749175),(711,135797740019798),(717,139101174431925),(718,1544788004408262721),(720,194069976989770),(729,2454431560583041301546289728946210),(731,13282160193960348811304),(741,1080992019110232232),(742,1117020816129196200),(743,74962477695182193261084838),(744,68917073752754121000296593),(755,1639371844329504812),(761,3579082729849386254368),(765,1135039063399170220),(767,26106265702),(773,75264709114055402792091801),(776,9335174032860487893204),(799,3247018815225405685786),(800,4612122911575667638294),(803,13724918087124272185396),(804,13724936101522781667380),(805,13724936103172250427444),(816,9150688575525389566132),(817,138548934877277),(818,1135041812513849524),(819,1135043461982617780),(833,1135039062660710443),(834,74660209112577916204744856),(839,511805285337479959051515661745160391819330),(859,42040263373724750337094394371341811738),(862,14351864145614343323654),(863,1035949973643051142),(864,14499438098204019736582),(865,19948530483311984024567814),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,1359887),(870,15089887040847405711394),(871,3449143),(872,3481959),(873,3514655),(874,3547451),(875,4612172457770182328380),(877,98417767538822),(878,8965941876972485673046),(879,1135030261869674529),(880,3481873),(882,3252501),(884,3318037),(886,3449113),(887,3514649),(888,3547417),(890,3416349),(891,3514653),(892,3547421),(893,37782916774041236187332622),(897,9187573042176412975271),(898,3547423),(899,14499591230488700059682),(900,14647165183078376472610),(901,74355800923858063028699251),(902,14499591248083033849922),(903,26576027750),(904,9150404751430072582169),(905,1751956332824813574),(906,172627352576050),(907,3350823),(908,27112898662),(909,30225064149931420949954570),(910,117570471175457089647689738),(911,3350827),(912,3689727158897085054986),(913,3186995),(914,14564352146),(916,36272091640008663909163026),(917,3383607),(919,1292586425543950368),(921,3547447),(922,1711436585126076476),(923,3416379),(926,12987503185538090008593),(927,1035908187906162790),(932,3547457),(933,3187043),(934,2028448957264014187361744988487686),(935,3187015),(936,14647165200672710262850),(937,3579064712148986077210),(938,14942313105852063088706),(939,15052993570294320398402),(940,3252579),(942,3318087),(944,921139219441970303187357958226),(946,14020610977887054168124),(947,2711851),(948,42040263373724750115616371344947781658),(949,9187564041576979792073),(950,3318099),(951,3383639),(953,34760196396650438494257174),(955,3514711),(958,9335137999111773913174),(959,68917073752784907527233681),(960,2842911),(962,3514715),(965,819754099772031030),(966,1089951383434608754),(970,1589839395187032124),(971,1080944184179867760),(973,702641815480746012),(974,1116972981198831736),(975,15838961803),(978,3088695),(980,277331515718200797126260490274),(983,3210003717241516040217),(984,436896997308579865),(985,1117025214578606253),(986,1013431976714305681),(987,1035953273722011848),(988,139102986346675),(989,3416435),(990,3449203),(997,1139541009933598806),(1000,36574286124867380446691360),(1001,1414199006430904349),(1004,1026919683100868776),(1005,1288077326143455257),(1007,3416445),(1008,11806208973589243494429),(1010,1950088878576943126),(1012,3383667),(1015,132505983910093),(1030,684627416971264024),(1045,1108019665061036244),(1059,819735405792378934),(1061,837749804301860922),(1063,864771402066083904),(1066,98967590600790),(1068,1008886590141939808),(1070,414376247842521102),(1072,11326598117525976858630),(1074,4464634531228745654297),(1076,1896081970556502072),(1078,1135006073687965820),(1143,16309272759),(1154,126453434687504),(1155,125359158403281),(1156,122059348320398),(1157,3383583),(1158,2629919),(1159,176473763954710),(1160,1396163716999209010),(1161,157234122457110),(1162,86447346525242053827764246),(1163,14899847313),(1164,1292568830941724704),(1165,102816283074587),(1166,3449209),(1167,36573843362462369216593952),(1168,1445722008624889912),(1169,123157785346075),(1171,133606233923782),(1172,3247018815222586720270),(1173,36574286124865180886564896),(1175,13872496542763753201752),(1176,126456320278555),(1177,2892063),(1178,1107986123713880115),(1179,3383611),(1180,8855473062466563088465),(1181,6936818046562217599110),(1182,2028448957264014187371642338213922),(1183,2535585957496681905344577211220000),(1184,106114214789273),(1185,12550717582),(1186,1107986675685073031),(1187,1094478076094898346),(1188,1080949679992873053),(1189,1288077326143643680),(1190,10551974507158836830263),(1191,8855139778499468304443),(1192,1107986675684237335),(1193,157234122457102),(1194,1288082824104468494),(1195,123158188392481),(1196,1094477525801844870),(1197,1013431975237787790),(1198,282280554095039643588122443794),(1199,11437526296992653131814),(1200,1288077325875019805),(1201,1950091627959943194),(1202,15839084683),(1203,1288082823433101326),(1204,1121530463943147702),(1205,139104596893867),(1206,2629947),(1207,1121520015226675286),(1208,139104396050640),(1209,136905372827879),(1210,132506990739681),(1211,12876277769596593307714),(1212,1108013067185963191),(1213,139104396001482),(1214,2398346971950310670350),(1215,851266649557827642),(1216,309521584070576447957808676896),(1217,1085491220154351776),(1218,1139513522008596634),(1219,80273610948694),(1220,1670904189016703036),(1221,3514721),(1222,2892097),(1223,1445708812874547232),(1224,8892344075504450085024),(1225,3121473),(1226,3383643),(1227,869298094323531929),(1228,2842939),(1229,2580767),(1230,563013730599182365),(1231,1134987379708313724),(1232,2804242887868810346502),(1233,1139536065151107225),(1234,1139536065151606984),(1235,139101174341792),(1236,15503646890),(1237,29319845722916825407553568),(1238,1121531563454816425),(1239,2629943),(1240,1414228693312036890),(1241,2810167),(1242,1292563883072208918),(1243,16980418780),(1244,3449175),(1245,2810143),(1246,3247018808625516986390),(1247,3088727),(1248,1292563883072307222),(1249,100065961238662),(1250,1116998272918667321),(1251,1108012514208530582),(1252,1117015865104736310),(1253,2892119),(1254,9150593972441799458873),(1255,14315123807345938333762),(1256,16980418748),(1257,1139547611231617208),(1258,106115422945453),(1259,1108019114365698226),(1260,135256239546546),(1261,846779546229497995),(1262,1532070),(1263,15839346875),(1264,2580791),(1265,9187586567820849717429),(1266,1139547611231699122),(1267,133606502359210),(1268,2015457),(1269,9335137994166656278737),(1270,3416411),(1271,2842967),(1272,188572418850842),(1273,1108019114499784882),(1274,1558308699163516954),(1275,1135030815182258288),(1276,1139547611231748312),(1277,9335137994165783757000),(1278,123708011520153),(1279,123708011634841),(1280,66801121396443998319747208),(1281,1108019665061036253),(1282,127005875323022),(1283,1089997560506671187),(1284,1134992872366907451),(1285,8486340029205837258813),(1286,8929061886975671803965),(1287,15906218150),(1288,2398328957551801188366),(1289,123155772080155),(1290,135256239546578),(1291,1532043),(1292,9150670557827942875304),(1293,12282306702),(1294,1035930179346415643),(1295,869297544702107818),(1296,136905708314808),(1297,16175014089),(1298,1108019114164265138),(1299,138553498763357),(1300,13557538989),(1301,1135039063399211180),(1302,1080987070167130256),(1303,3039547),(1304,1116998273120780461),(1305,37783211921949166198521888),(1306,284754017539487811691310432278),(1307,3039543),(1308,103366643761203),(1310,122055320805447),(1311,135797337276502),(1312,102816753819802),(1313,37783396497499936803749944),(1315,19647258443769736931311642),(1316,76171514222288910174322900),(1317,2028404384168011861222355525255174),(1318,1693481561117065272),(1319,13872496542212319518776),(1320,13872496542762679066649),(1321,455616342022563348727372857480),(1322,977373487780929670),(1323,135797739929686),(1325,135797337145398),(1326,828762947891413043),(1327,5010106773067238639459031150960662),(1328,13651153631026661179442),(1330,4990044759108075033841701747089430),(1331,1116976274834137143),(1332,19647258443765338347929626),(1333,76169447916704787735085212),(1334,9298028310144627318940),(1335,6863008486290155315225),(1336,132506453704913),(1337,14020088512500852293692),(1338,16242229475),(1339,3121467),(1340,15167873163),(1341,15167774859),(1342,1589837195895308344),(1343,139104396001450),(1344,12987070839973862440977),(1345,1532046),(1346,139102985822269),(1347,139104597450972),(1348,1112512261316673590),(1349,16712130787),(1350,1026944424662933657),(1352,139104060407989),(1353,1040442577953046670),(1354,12684992654),(1355,11585073225236054728730),(1356,106115490046121),(1357,1085497268072218825),(1358,909811796654784651),(1359,139104597278893),(1360,846779546430816403),(1361,132506252443864),(1362,1693481561116835896),(1363,1139547609688088764),(1364,8486398591398652985478),(1365,1396207697464320022),(1366,9150449786876590481433),(1367,1108018014988288201),(1368,7084252354570109820987),(1369,1026942225639637192),(1370,1103507267595632840),(1371,16175169761),(1372,1121521666642092236),(1373,16174940269),(1374,76171514222288910778302665),(1375,13872496542762007986201),(1376,102815746965555),(1377,623989790068512244248981635227),(1378,11141234827),(1379,9298240007366338158752),(1380,132506252296390),(1381,12953493664),(1382,1013431976446238880),(1383,1094477526070542490),(1384,869297544030929050),(1385,1013431976714641568),(1386,139104060383445),(1387,85767678812187),(1388,12987016787981636993041),(1389,1094477526070509718),(1390,4612172457769645342746),(1391,1121531563521802409),(1392,8356662278288005276187728172826653),(1393,1292586425544015904),(1394,3579082729846030417942),(1395,1288077324331466777),(1396,1094498968359362743),(1397,133056142303399),(1398,9076626847213997441171),(1399,414371851607998486),(1400,33853686535406800966582338),(1401,693282995252667918627511648273),(1402,1292566082363932698),(1403,563009332015751197),(1404,139104396042409),(1405,11806479192865420607517),(1406,136905372786896),(1407,436896997980028953),(1408,869298094524833945),(1409,247614305056154502556540813318),(1410,1121530463204991160),(1411,1026944424662892697),(1412,16174940265),(1413,13873037025297109286968),(1414,113647919311233919278915609),(1415,134702725243050),(1416,3579064711049474424854),(1417,3579064711049474424846),(1418,1288061931168702486),(1419,9187573055923462799573),(1420,702645114417455128),(1421,1558314197057093658),(1422,122059750596747),(1423,3579082729849385910298),(1424,1562812850090295378),(1425,1288061930698883089),(1426,16980394189),(1427,40214035490318986282695826871176069152),(1428,15167996043),(1429,2066283061724913549334),(1430,3247018808627060539418),(1431,1094477526070411403),(1432,869297544769020057),(1433,309517654212968340240143351840),(1434,157239759601686),(1436,1139536065151377561),(1437,16712098014),(1438,8302034751047790174353),(1439,122059348295761),(1440,122059347337287),(1441,1035949974046195912),(1442,9187586568370605449369),(1443,106114483224733),(1444,6490985149463174725240367836741664),(1446,8486439133692984148102),(1447,1562802403186180128),(1448,1288077325875019802),(1449,2515308503280075497729613917339700),(1450,9076748444953826705555),(1451,9076843046387410460841),(1452,9187586567821520724149),(1453,134702725243034),(1454,1121530463808970968),(1455,1035949974046179403),(1456,1139547611231781084),(1457,126458737066189),(1458,106115020071065),(1459,1080992019110232231),(1460,1121529911972389045),(1461,190221686227003),(1462,76171477315283916290687186),(1463,1697892797673570336),(1464,1139544312227045589),(1465,12952510521),(1466,1013431976244936864),(1467,16175169641),(1468,9335151509363786260680),(1469,1108019114164297941),(1470,16309346526),(1471,1585381974309797920),(1472,1418702609883824188),(1473,1121528814205984976),(1474,1107986675685277831),(1475,1108019114163978386),(1476,1121530462130938039),(1477,9076838516946373910663),(1478,1013431975707648145),(1479,1032516350667832778242279309338),(1480,1108019665059864627),(1481,157236001480729),(1482,18943527341844850648433164718503567378),(1483,75264598474125008059506897),(1484,12953321533),(1485,1950094376806318112),(1486,609139949910678714748773040154),(1487,37783396492984787270844441),(1488,1042471548207216034318083653688),(1489,16711999710),(1490,157786093273114),(1491,4612231017209721741341),(1492,12765673883391505096730),(1493,114860719424487788795879453),(1494,22972357737421294828380166),(1495,34758794281953104350101526),(1496,1139544860908806301),(1497,12618009843415447429145),(1498,11409776786),(1499,4464503924086947323918),(1500,849303339624973870246088081440),(1501,15503966391),(1502,277331515718236839119298248748),(1503,277331515718236839119298248765),(1504,916178996508921049908308009042),(1505,7626953570371634206016490371997718),(1506,4381495706021261461097490666356870),(1507,1288077323928805393),(1508,869295895300276381),(1509,106115422855328),(1510,1288114711418036256),(1511,16175136941),(1512,1121531561642492021),(1513,940909694565930950099722534969),(1514,190223900885021),(1515,139104395952309),(1516,1360017),(1517,4280162592940008030282),(1518,7121294492848293650486),(1519,132506990649549),(1520,11806353092076122865689),(1521,139101174235293),(1522,15637758121),(1523,1103485275349622938),(1524,414371849796034574),(1525,16175169737),(1526,1414163272303001639),(1527,931043344219167655751412547668),(1528,9335160520411197120690),(1529,106115489833105),(1530,37783211944482009621430304),(1531,4464548965583463874585),(1532,1589806406616678432),(1533,37783396492987539070091290),(1534,1139516821147566234),(1535,8929066404872709161106),(1536,3579082725447983906838),(1537,139104395927753),(1538,103366643654795),(1539,72846193360510996046315680),(1540,103366643785882),(1541,1085494519091962057),(1542,9335169527061703000269),(1543,1094477526137757862),(1544,534854176828936409132123234440),(1545,43223710250705109989679136),(1546,136902151209143),(1547,37782916796576829731733536),(1548,37782916796570231252451357),(1549,1139544862318362829),(1550,74357866968201516813566098),(1551,1085494519024713895),(1552,16175087821),(1553,9187564044325960188108),(1554,136904701657289),(1555,1121521666105114777),(1556,136902150979737),(1558,11806479192865622130720),(1559,11806479192865622065184),(1560,1139547610493149365),(1561,1139547061408456877),(1562,1139547609687875765),(1563,8929070911221921120426),(1564,9076640358011872919699),(1565,1121529912375042229),(1566,9187482970185811812533),(1567,5111783788617652192057254613549216),(1568,1139540462862180509),(1569,139102986281117),(1571,139104932995241),(1572,12617998490),(1573,9335137996365880893652),(1574,37782510927659966658904096),(1575,133056343654570),(1576,1094478076094898349),(1577,1139547061341700269),(1578,1288059732145422361),(1579,1094478076094898330),(1580,9187586567820447015093),(1581,1121530463943196888),(1582,1139544862318100653),(1583,75264709154592749120159928),(1584,1035949974650224842),(1585,9335151509363786195153),(1586,9187586552977241342133),(1587,139104597016749),(1588,7545972555182002948031948809470034),(1589,7017998475369454239003046335037446),(1590,103375185313602399407587400),(1591,37783396492999085485949016),(1592,76473708765682324488224968),(1593,12617998363),(1594,931027628072796158036596424736),(1595,8265010640915501613200),(1596,13651153631026661310546),(1597,1139516821147631786),(1598,93696068076206599713513494),(1599,1288077325875019790),(1600,869298094524833937),(1601,517249969341432039186687935647780430217282),(1602,13872496542763753201720),(1603,9187586567821520969938),(1604,122059751006406),(1605,136905372598473),(1606,1121528813668958412),(1607,1163403),(1608,1139543212178481356),(1609,1049465169229701254),(1610,1094477525197996179),(1611,2332729673507802039258933757231136),(1612,15503540393),(1613,238053864243222),(1614,12987052816778589241376),(1615,16174940365),(1616,4243192538101029683222),(1617,1121523315305160857),(1618,999913479975583879),(1619,1540294300385599510),(1620,1540294300385599558),(1621,309521584070535900715876286496),(1622,8965964399367460831366),(1623,4243147501551308972046),(1624,3394592767815082098710),(1625,3394534208924291514394),(1626,16309346529),(1627,9335174032858675609781),(1628,1139547609687883957),(1629,133606166700245),(1630,76473745596118427655340192),(1631,2066283061724913541134),(1632,76473745654662473696542925),(1633,1121521666642092241),(1634,9187586561223779950761),(1635,139),(1636,76171514204268461733347497),(1637,623997044508990752148120076468),(1638,16711925943),(1639,1558296054108479517),(1640,1121523865061097655),(1641,116009685147786),(1642,6973711533054597242934),(1643,15839346827),(1644,103366643630219),(1645,12550815898),(1646,133606166577322),(1647,1163307),(1649,11806479223652350337056),(1650,1392785),(1651,1823994135250690054),(1652,1026944424931295389),(1653,68917073752784910748811421),(1654,11806208973589042167833),(1655,102816485294234),(1656,103366643761299),(1657,1974477),(1658,544755278406032920444406988938),(1659,869296444452053046),(1660,157232310493198),(1661,9335137998564904116381),(1662,1085489569544609990),(1663,41377211416037469320923458104017076246),(1664,1089973926375932043),(1665,9298023808193931870364),(1666,98416425255046),(1668,837768498281513018),(1669,127005942538390),(1670,68915413320611902811881606),(1671,1135039063399309484),(1673,13651113095329600725047),(1674,13557383277),(1675,11409399883),(1676,1878064824006098994),(1677,11437499272096421175334),(1678,74357940926329441703837792),(1679,9187586566722344992934),(1680,1026944424931369117),(1681,68917073752787660064424093),(1682,128108541304966),(1683,57128607994349596349423751),(1684,1139547611231699126),(1685,1540279456911474743),(1686,8264843975289668640829),(1687,106114214731921),(1688,8929251051358054056050),(1689,1080966175620202523),(1690,12987070831177165439005),(1691,16175087789),(1692,10200997911),(1693,125356406571176),(1694,76171477328801312108085426),(1695,12617998509),(1696,12617998506),(1697,1108012517094113351),(1698,9335169527061367193780),(1699,864790096045736000),(1700,4612231017210057285661),(1701,102816283992218),(1702,1040455772025577638),(1703,1108019114499686566),(1704,1108019114567065766),(1705,102816753819818),(1706,12416532649),(1707,76473487157030168680571050),(1708,139103389049005),(1709,16980394157),(1710,102815948292238),(1711,1085495068847775956),(1712,1008908581582118970),(1713,16980517096),(1714,68010268631032906560807060),(1715,1135007168165814326),(1716,4612122915975257653274),(1717,9298248963432396005392),(1718,76170628670472686065156252),(1719,1139547611231781052),(1720,51989713904173907562283144),(1721,869297544769216672),(1722,12550873269),(1723,15168258235),(1724,8412584596256037740714),(1725,138553297805468),(1726,9298172445125053251740),(1727,12550873257),(1728,136902151053472),(1729,12617998483),(1730,176475575943190),(1731,15503310983),(1732,1237127),(1733,12013723786),(1734,1004403884255658122),(1735,9335115476167445512380),(1736,133057082081453),(1737,72846267160976646538068115),(1738,75264709168105197135134887),(1739,1103504516803125429),(1740,128108608643242),(1741,1392655),(1742,1139547611097161909),(1743,136905372598441),(1744,9187564041576711397545),(1745,72846193360510996046348500),(1746,1121523865061089449),(1747,139104597450940),(1748,8892357580805304320145),(1749,133606166700233),(1750,1121531562649469097),(1751,1851531),(1752,139104060145757),(1753,609136927743852281994581172371),(1754,122059750981777),(1755,15101149329),(1756,9335151509361906786461),(1757,4243165515952637394966),(1758,9150422813659485626426),(1759,9150404799260976144438),(1760,123155503849561),(1761,1117015863091470423),(1762,136905372827849),(1763,106115154387104),(1764,136354475475033),(1765,9076901567341157327014),(1766,8929233021562488823895),(1767,139101174431917),(1768,9150670553427144532141),(1769,941344690761965702),(1770,1933451),(1772,72846193360510994770821273),(1773,15637749902),(1774,1288059731944095769),(1775,1121520015226929305),(1776,9076843042536300937305),(1777,1121531562515234968),(1778,846779544618852486),(1779,896308694488260742),(1780,16443203765),(1782,9335156008563756302517),(1783,123159866613912),(1784,1417358),(1785,74357866968201515739791495),(1786,37783211921949165929889821),(1787,139101174423733),(1788,106115490046133),(1789,1022423230701822124),(1790,5111763976136230252912119719207068),(1791,1163303),(1792,1974501),(1793,1117025211424104621),(1794,9150670557827808288935),(1795,601696894284350885131875041344),(1796,549708248927772503640134795290),(1797,10403070091),(1798,9187586561771723751605),(1799,1139544861244358813),(1800,114852565094406981989916701),(1801,1135039062660710570),(1802,1116991675178483832),(1803,1035949969616494726),(1804,126458736525451),(1805,12618581815962226065430),(1806,12618662940678902448150),(1807,1134973634403524694),(1808,1135040155125456982),(1809,1540283),(1810,85772310077578),(1811,1417382),(1812,1049431082355728518),(1813,1085482419967197336),(1814,114358941221000),(1815,1026926830597660840),(1816,132506990690447),(1817,846779546229465235),(1818,132506722263211),(1819,623996742277540348789905629367),(1820,1139543211641372845),(1821,1666395641519816791),(1822,76473708765689468830515373),(1823,8412584595156391878824),(1824,15839543483),(1825,124806650757288),(1826,9150666051479267631272),(1827,8412557571359201657000),(1828,68915413320611904489603206),(1829,9298249016208954138736),(1830,1116978477884440669),(1831,1089956880120168541),(1832,136902151209129),(1833,914334090999971996),(1834,1540294300385599513),(1835,703177750375228977241928114187),(1836,12987016787981905428497),(1837,12953518113),(1838,1099011913835569335),(1839,9076892561791237152903),(1840,609135415000036175628993880199),(1841,18777373889419200718953653516160606242),(1842,12550774950),(1843,12618117945200002408470),(1844,11437274089915626496022),(1845,1107986675684991111),(1846,102816283992203),(1847,842270998262898835),(1848,846779546565165203),(1849,1040454121818611890),(1850,127005942538418),(1851,69823878640316744065187990),(1852,1139544861982597307),(1853,16175136993),(1854,124258841084047),(1855,15503679657),(1856,11437499272096421175318),(1857,1022419932166848682),(1858,1121521114201645228),(1859,810742502202212376),(1860,1107986675685204118),(1861,1004403333560213654),(1862,103366643785875),(1863,8412526040113959207050),(1864,3039519),(1865,1139547611231748280),(1866,132503232151720),(1867,1008905284121591904),(1868,352295),(1869,102264782405655),(1870,12215058455),(1871,123154966257689),(1872,564555065922452710034360025104),(1873,1035926881885814886),(1874,1139516820946329760),(1875,16175136913),(1876,102266795671575),(1877,1112522711106011159),(1878,1396163716999208998),(1879,1288061932712206361),(1880,824257148368380042),(1881,9335160520411197169845),(1882,1445703312832987162),(1883,1441187618913443865),(1884,123617129618052973334986786),(1885,157788307865629),(1886,63145469824532484641910563800802099232),(1887,136905708314840),(1888,8412728729038312677529),(1889,1035911484024561697),(1890,846779546699489450),(1891,16980517072),(1892,6899789433930282745942),(1893,190229135458363),(1895,1035894442332856406),(1899,1392779),(1900,1360007),(1901,80273946493014),(1902,1499271),(1903,37783211944467164335374368),(1904,309518863434079978535684366378),(1905,15435964502),(1906,133605897412694),(1907,106115489833113),(1908,1121530463808970936),(1909,9335137994164172857501),(1910,869298643206905942),(1911,16106971222),(1912,9187586568371209437337),(1913,106109382344737),(1914,1108012517094580390),(1915,15839371434),(1916,16174915754),(1917,1414163272302805007),(1919,106113409425494),(1920,1392679),(1921,86742641432381656462999574),(1922,2213875024314650247182),(1923,1693488165703065656),(1924,16174882953),(1925,68917073752787109503303833),(1926,467996044942069503757403734160),(1927,1085497267871031508),(1928,76473598089728628885299389),(1929,8412728729588270301396),(1930,1049465169229701263),(1931,1558298802887548957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b63cc86d5152d 0x231c7778f11150d 0x231404988cb16fa 0x20d40c6888b0286) (w 0x27f440b830f072e 0x233c1c8839510aa 0x233402c84f3004a 0x18ec642492590ea)) (q (w 0x247435988c71192 0xd0c37f8b7d0926 0x24c2448ddd1196 0xf2c1da8025119e) (w 0x205c0c58875119a 0x6f441a81430386 0x13cc02c89250772 0x50c35b44899116))) (q (q (w 0x13dc46488c11de6 0xe541cb8855106a 0x233c44583630722 0x3bcc2448517004a) (w 0x244a249c0591182 0x37242a787990e0a 0x1ade46085171d3a 0x24965f58d8f0c2d)) (q (w 0x3b3a496c8c50bee 0x18ec330867d16fa 0x15443c986b1123a 0x24b446487cb08d2) (w 0xcd40df88550ff2 0xed417f86b7065e 0x222c77984930772 0x145c02c8025119e)))) (q (q (q (w 0x124e46688c10912 0x1bf4577809301c5 0x230c6ee8e9d031a 0x38e40b851710ea) (w 0x21544fe8817061e 0x21d41b18391072a 0xfb441a88cd00b2 0x222c56b88c5134a)) (q (w 0x9446784930a76 0x39424c4a3b8912 0x1fc0f281610eda 0x231c144820103fe) (w 0x2df466782e105c6 0x232c37a89ed0d9e 0xdb41b786fd0dfe 0x1fe46ee8e9d0126))) (q (q (w 0x70c0e280e3102e 0x28ec1dc83cb0316 0x269441a83ed15ae 0x122428b84930a76) (w 0x214c46288c31162 0x9446788751116 0x396203fc8cd00b2 0x13dc4b188c90f32)) (q (w 0x1fe444581430a3e 0x3bcc19a83bb037e 0xe541c8885506c6 0xc3c7818eae81c7) (w 0x20d44fe88171d3a 0xe441ca839710aa 0x13ca072c87506c6 0x20d20b0c07f0a8e))))) (q (q (q (q (w 0x273a071ceff01c6 0x23c35e85430836 0x1c1427684e7030a 0x1e6408281091256) (w 0x1544600863b098a 0x23243e584690d62 0xcd43fc8855125a 0xed40df82ff065e)) (q (w 0x20d40a180e30772 0x22c477986b71dfe 0x145c43a88531186 0x94467805902c2) (w 0x38e46688c11116 0x155c56b80e50771 0x1fc0b080e30a76 0x94467888b119a))) (q (q (w 0x1da4464407f80b2 0xd8c4608ef30ac2 0x1fc1c8839510aa 0x233c1cb88350286) (w 0x38e4458059004a 0xbfc19c84e91195 0x3bcc07183b50562 0x233c03f88c11116)) (q (w 0x232a072c059004a 0x222c54b81619676 0x8061b1807f10ea 0x5fc0468a5f0d75) (w 0x21d4100873b0da6 0xd8c4b788350286 0x3944fe8e9d102e 0xe5442a8d810316)))) (q (q (q (w 0x94467807f0722 0x2a5a0bfc0591116 0x274c37e88cb0e6e 0x205c0bf855b1d5e) (w 0x21544fe8d81066e 0x21d41b18391072a 0x3944b788350286 0x16401288cf00fe)) (q (w 0x24c465417f9116 0xac46ef818b05fe 0x50c0bf83b9076a 0x1fc072896f106a) (w 0x1644458025119e 0x5fe1ca885481cb 0x1fe40a984691801 0x3392100c5170372))) (q (q (w 0x24c465864d12d6 0x80441a81c90286 0xcc419c88551d3a 0xee41da8e5105fe) (w 0x222c4608ef301c6 0x16403f85611192 0x38e01288cf01ca 0x215419b85c90d31)) (q (w 0x13f41c883950d56 0x1022100c8c5134a 0x1a5434c85570cd6 0x158432d8331076e) (w 0x80446289a509fa 0x155c0b042898826 0x373c17f83b90126 0x634577828910aa)))))) (q (q (q (q (q (w 0x39446ef88171d3a 0x14ec41a8ad70402 0x94467888b01c6 0x39428b807f00b2) (w 0x288c21e83da804b 0x247452640598c2e 0x24e382895280ff 0x1b14071c14b029d)) (q (w 0x416082871c81cb 0xeda0a5c5471305 0x2ae42b5414f8662 0x14d429c815d02c3) (w 0x15ac29c8ab88403 0x1d2c0eb42898ad2 0xf2e32c8a7086df 0x75c311864b0c4d))) (q (q (w 0x1b14366874b0f92 0x10f62b98d288813 0x15cc3198f070b4d 0xe440bf44898cde) (w 0xaa606e82a882ff 0x1ed2249c6530d65 0x12fc02c4499838a 0x14740a98b8e80b3)) (q (w 0x94338888b09cf 0x13a4141871489d3 0xeac3a089370e86 0x222c460836b033e) (w 0x67c76f44e9919e 0x388444588c106d6 0x13a646688cf09d2 0x3b82279c21304e5)))) (q (q (q (w 0x222c46188b119be 0x44436d44f79182 0x2e744638d0b140a 0xdac27b8ee50bfa) (w 0x54c28e80250ce2 0x23040cf861b1826 0xc6440b82ff1116 0x13a627488cf119a)) (q (w 0x13de53989630fcd 0x67c1b5851d02a6 0xbd40388eb089fb 0x155e33982131a16) (w 0x232c46684fd1115 0x13a646784e91182 0x139e0a989b109cd 0x13f6190832b10a9))) (q (q (w 0x2d622adc2410bb9 0x17e461146238cda 0x36a22fcc6170c32 0x1a92241c5f90906) (w 0x1e1c3f3852d1a2a 0x54c77089630472 0x230446188b10a3a 0x180444588cf06d6)) (q (w 0x9bc1098ee28a5b 0x9427484fd0482 0x244a274c52d1192 0x17f44638d0b01f2) (w 0x2812325c0251116 0x192a355c08d0472 0xeb43a086b79216 0x1b6e44588cf06d6))))) (q (q (q (q (w 0x1adc3ee86070e69 0xdac46084e90db6 0x14b4464888b119e 0xbd40388d8a89d3) (w 0x227a296c2131a16 0x230444f819f09d2 0x3a2c18f885489d3 0x114489881701f2)) (q (w 0x2334012888b18a6 0x34dc11986dc8d6f 0x84c2b989790912 0x1d14485891d0d6e) (w 0x1aec17f88cd0e82 0x33ec41a4489804a 0xeac1b183690d6a 0x222c46285e90912))) (q (q (w 0x1aac1a8448985fe 0x38f2355c15312a6 0xc7c19488551c06 0x1adc02288168d6f) (w 0x2334012888b0d76 0x1b6e64d82728d6f 0xd3a244c4890d6d 0x242c49b891312a2)) (q (w 0x1ade0a983ad0e82 0x17a47028dd51b19 0x122401288c50d76 0x381422382728913) (w 0x15d42f485d91d8e 0x122601288c50912 0x1b7616982cf0d61 0x81c38ec0711b19)))) (q (q (q (w 0x227c24488c88e6b 0x145c54f448989d2 0xeac3a3898b0aa2 0x117c6dc883506d2) (w 0x184c30b8beb0d16 0xbfc19084fd0efa 0x30023b4c0251116 0x50c17b80f90a3e)) (q (w 0x13bc4c388351b26 0x17146c68d8f0422 0x358c6ea8beb08be 0x1aec2f4852d1d8e) (w 0x94336888b118a 0x230424488c90ed2 0x3b8a244c4e9113e 0xca442a44ef8ce6))) (q (q (w 0x9bc40b8241063e 0x17f44638213008a 0x1aec46680251116 0x261a022c02509de) (w 0x11444f4769821e 0x39ac76d40458912 0x1cdc1a98239140a 0x35432581530dfa)) (q (w 0x231c6858e730506 0x192e012888b0bfa 0x11401284ef0d76 0x114454a40458912) (w 0x17c412085dd1ade 0x29d42288a0489df 0x9042ed85dd09de 0x19b435d84fd0be2))))))) (q (q (q (q (q (q (w 0x19b432544ef804a 0x103429f44fd804a 0x192e4e98e930562 0x9433684fd0d75) (w 0x13a4244804509de 0x19cc1198b56808b 0x1a0425786488913 0x67c02244af8cfa)) (q (w 0x52a022c89f1182 0xc6440b81b7160e 0x11e44778b63164e 0x11401288c50a8e) (w 0x13a644f888b06d6 0x13be16582cf05e9 0x104c56b852917f5 0x2d8c41a88cb0436))) (q (q (w 0x151c23c84e911de 0x222c1b58045004a 0x231c77788cf113e 0x1aac445421b919a) (w 0x1d0449b890b004a 0xeac17f852c89d3 0x86c274867306d6 0x227c44588cf06d6)) (q (w 0x3334012421b804a 0x86e02285470436 0x2324274c5e9156d 0x1aec33988c70bfa) (w 0x86e012821b008a 0x86e10d85470089 0x159a27ec207055d 0x70415546ab9572)))) (q (q (q (w 0x14ae2a3852a8557 0x11644f821b008a 0xee210dcc5f0c25 0x9402283231dda) (w 0x210a3b6c0450776 0xeaa3bec83f0c7a 0xc2441647cb8612 0x21864308292925b)) (q (w 0x18924a8c51d1205 0x84438e4625892a 0x251635c894492c7 0xbf234ec69d0a9d) (w 0x54007801303b2 0x3a9a4b7c6b91c8e 0x17f441e49838b7a 0xd7a51dc83b1363))) (q (q (w 0x11a522c26904ca 0x11e05480ab07f2 0x1bf43ef86b91d79 0x134a054c90b0f1e) (w 0x37fa055c3bd0782 0x3244304a4d811a 0x2846c340c983aa 0x296613d83ae90c3)) (q (w 0x27045a84a5f860a 0x147435149c1821a 0x2a3e086882c94c7 0x86a55bc60d0aa1) (w 0x36c3924ad78b8a 0xd7c6818360964f 0x9a44b94b378492 0x2d5e05082749697))))) (q (q (q (q (w 0x14a5acc4dd0a9d 0x51457244118822 0x2e7635c8ad695cb 0x33e424a8d190df9) (w 0x304e2e085a897f7 0x1a4c25f840d0a0d 0x14743b944bf8d2a 0x30ae23e8d9e9847)) (q (w 0x203a622c23d04e1 0x204a388ca670e22 0x2e12533ca67155a 0x4c7474aad8d72) (w 0x196c1998694970b 0x3bda642c6b918bf 0x147c5714c9b8bde 0x4c0ac4cdf92c2))) (q (q (w 0x394c2ee4ce1802a 0x3a5a67dc2450be2 0x812681c38b070e 0x17a447d4d078eb6) (w 0x34561ee8ca89a23 0x3466194831f12dd 0x33ea4b2c24d12c9 0x346417b4cfb8716)) (q (w 0x147c5724d198d72 0x285650a88e695cb 0x3022694c8e71a61 0xe2c71c4c098716) (w 0x201418487f09a63 0x171e2e386189b0f 0x4c6c5c1d905e9 0x150c4db4d8d801e)))) (q (q (q (w 0x201a1ebc3d707b2 0xdec47e4d938a3a 0x1bc0ac4da9907a 0x375e0a2883c9b73) (w 0xd825f3c38517cd 0x34626efcb8519c2 0x83c1574d199c8e 0x15f42bc867a9bd7)) (q (w 0x38e62dc86969c07 0x1a7c3518427177d 0x1f963f28778884f 0xf2121c24306bd) (w 0x124088809b042e 0x26e0ab8ec8807b 0x90a10bc7d91bbd 0x5475042438712))) (q (q (w 0xb343ec4bbf801e 0x377e0a9886e859b 0xaba735c5c50d2d 0x1ae466889d30462) (w 0x1ae43ec8d8c9d1f 0x362e0ee8d8a9b1b 0x35ba750c51717ad 0x2162757c5f10736)) (q (w 0x280a758c15702aa 0x1ae435886b30ba6 0x1ae419d8e6a9d7b 0xccc32886949cd7) (w 0xc2426e86809d93 0x3b3e1c288549d9b 0x1e6a496c92d1081 0x3b46009800f002a)))))) (q (q (q (q (q (w 0x2b5a769c5eb1705 0x543cb4ad79442 0x189a76ac013001e 0x24f276dc28b092a) (w 0x24f642f88e11172 0x3b7e1cf826702ed 0x176a770ca270d49 0x25fc4184ee584d2)) (q (w 0x3bbe2e483da9ddb 0x350a779c6510d25 0x64c4184ef783f6 0x3c0e28f88309dfb) (w 0x772783c2690c25 0x64c4174f11854a 0x3c6e1ca8e3c9e33 0xd741b0837f1709))) (q (q (w 0xe541c88e429e3b 0x147c3978cf89e3f 0x64c0ce87ec8e5f 0xe541c88e149e43) (w 0x3c960df83b89e47 0x18ca793c7d9170d 0x18ce35c82cb05ae 0x265a794c9531135)) (q (w 0x546c649978722 0x3cae0df83ba9b1b 0x20da796c1931629 0x43c0ec4f2f831e) (w 0x1ae417b82f5155a 0x337e0c98cde9e63 0x204a799c4bf0d65 0x3c9a79ac19f0332)))) (q (q (q (w 0xaba793c0151c86 0x1ae410785c11d26 0x6640c98808855f 0x3b564718ed49e6f) (w 0x2efa79cc321196d 0x13c44814f3b8ffa 0x137c4674f3d904e 0x38ac30b4f3f904e)) (q (w 0x3d0e0dc8d809e83 0x3d160ce81990fd5 0x32027a3c4df103d 0x1f644f24c81872e) (w 0x2dec2e485069e93 0x3c6a2e4ce9313a6 0x26ec4894f1b83e6 0x38627a6cca71e97))) (q (q (w 0x24fc4794a7b94f6 0x216e47b885b116e 0x24fe47e8c2311f1 0x226a3b6c1b90ed9) (w 0x6e45a34f4f82a6 0x240c21488409ea3 0x226445e886711d2 0x3d5677188c89ea7)) (q (w 0x37ae0f786731bd5 0x24ba7abc66d1199 0x201449c88011ad6 0x4c0078e489ad7) (w 0x319e1ca8c669c93 0x3d666998949163d 0x319a7adc64d1b29 0x19861ca85f10cc2))))) (q (q (q (q (w 0x3c843fe8b65177d 0x43c5764bbf833a 0x319e14c8e8695db 0x3d7642081931ea5) (w 0x3b427afc1551019 0x10646c54ed19072 0x208426f88c89ec3 0x204426f888a9ec7)) (q (w 0x202426f88349ecb 0x3c1e78383b89ecf 0x38a2585c45f1615 0x9ac2204e29846a) (w 0x11063358cc484d7 0x112121c1570485 0xf4c605476d8eda 0x12662a384989817))) (q (q (w 0x3c6a4d6c66b1359 0x7cc3304cc58ac2 0x349e0198d268cc3 0x332206ac0d51c65) (w 0x7bc7864cc983de 0x28667008a189c67 0x2ef271ec1f31c79 0x15ec3d44bbd8af6)) (q (w 0x1dae1e8876a8af7 0x3a3a2e8c1b30ba1 0xcac15747a98656 0x3a3e3348f5a855f) (w 0x802214c1930851 0x7d42fc42018a8e 0x120e0fa84828bf3 0x86a775c1f51dd5)))) (q (q (q (w 0x380c347421b9c02 0x15cc33786308d1f 0x397e3388e5e8c63 0x31624bcc67312f1) (w 0xf4c6ec4c598cd2 0x14b6339852c9bb3 0x38da6d9c0dd1b65 0x7bc3d44e378ce2)) (q (w 0xabe0f782ae8f53 0x2b9202cce0100b1 0x6a411b4ae58326 0x8de0c9872e8353) (w 0x2e72397c39b1dd5 0x69c4cf4b9d83e2 0x1e343cd80170f3a 0xd6c2c187d8834f))) (q (q (w 0x35aa50fca1f0bb6 0x32a44584d6b88d2 0xd82775c3bd1176 0x9945c24f0d83ba) (w 0x1d4e0a487529e37 0x13145efcbdf0a85 0x17dc30b4f5b8d62 0x3a9618e8ea49ed3)) (q (w 0x207a7b5c6d5069d 0x287447b883b173e 0x2e7e0808b14943b 0x1422175c2eb06b5) (w 0x1fb2284c56b16ea 0x63441e4f6d832a 0xdfc1be8e149edf 0xdfc1be8d289ee3)))))))) (q (q (q (q (q (q (q (w 0x3dd6583856a9ee7 0x2c6658c818d1ed9 0x3db62b384f9180d 0x384a7bbc0ab1161) (w 0x35ac49f4f7984d2 0x26e43c78e1d0aa6 0x61c37f890b123a 0x3dee31e86249ad7)) (q (w 0x236447c8a811005 0x262c3de8f291ef6 0xd3439d87390da6 0x3e474d82f30506) (w 0x37241b18f551ad6 0x35ae2fe88f49503 0x6e45408f7d91f6 0x8e412483a1036a))) (q (q (w 0x81c139826f011a 0xed40f681ef0316 0x81c4ee4a818646 0x2a040de83a11eff) (w 0xc8c1da81ed03de 0xa840ee4a819776 0x3e0e2fe88d49f03 0x92450f4f8591ae)) (q (w 0x216e2fe885a943f 0x23f441e8e111129 0x1e443ef885b11f2 0x24fa7c3ca270a9e) (w 0x62c42d88210202 0x223242dcf551b92 0x3d5249fc88b09ba 0x13747aa4f879f0e)))) (q (q (q (w 0x352441b4f559f0e 0x237446088d9111a 0x216c7c24d499eaa 0x3d565dd83b5064a) (w 0x3e1e46384e5103d 0x24bc3e6876f194d 0x224c74d84e50c7a 0x222c44d8897112a)) (q (w 0x231a497c8991022 0x28762fe88f3143a 0x1cdc4f687df1755 0x34cc41e8bc70dfa) (w 0x23f446488011042 0x3df44978a1d11f2 0x70c0de8e23125f 0x28765dd8f55038a))) (q (q (w 0x34ce1bf82491c25 0x3a5a6a4c18b1a91 0x6d41c7839310b6 0x29d46998f7d1a92) (w 0x216e50e8a811776 0x2a064108b9f1079 0x14b453a8d33125d 0x216c0de81c3038a)) (q (w 0x1aea42dca1d0762 0x2740e442eb85d6 0x38042f68d3a925f 0x2a641da831d1432) (w 0x38ba50ecbbb10b6 0x216c7008d499efe 0x175435f4f55943a 0x72404e8f8984e2))))) (q (q (q (q (w 0x28640e48bd90422 0x28741d88f5514da 0x11d40284f8b90b6 0x38c42ea84550c1e) (w 0x286c1378d271552 0xe3c1c98d3b040e 0x29d47008f8b0372 0x28741d88f551776)) (q (w 0x69c42c405190b6 0xbcc693810f034f 0x6e61b1827300e2 0x37c2e683d10939) (w 0x177c223815b0c32 0x27c0d38a75021e 0x6e41088f8904da 0x9a41d082d506c6))) (q (q (w 0x3c120d3cbbb1432 0x43c425879b0286 0x8e40468d2701f2 0x9bc139807105e6) (w 0x3c2402941b986c6 0x4ec17886ba8f37 0x13540dc82110f36 0xe841d482d5034e)) (q (w 0x6d45368a1904d2 0x3d545dd8051037e 0x14642d8a1d0762 0x37e469d823d05d5) (w 0x35247008a99076a 0x288c6fe41a79c02 0x38ac30c85cd07a2 0x14a43be41b99c02)))) (q (q (q (w 0x6e2175c6a50d42 0x28741d88bbb14da 0x1440de81c3034e 0x34cc1dc405190b6) (w 0xc941dd41a794ea 0xbc61c083b88373 0x69e0288bbb034d 0xec67908f2f0ff5)) (q (w 0x9a43beca750bb5 0xe8413189a904c6 0x3a8a42dcacb0772 0x3b547228a1d8bfa) (w 0xe4c1918dfb1447 0x216c56583b90776 0x38620d3c051034e 0x374c09f485b813e))) (q (q (w 0x287476a4aa98ad6 0x3a52699c3231a4f 0xee26a4cdc71596 0x69c6a481f51ba2) (w 0x20ea028c8ef00a2 0x231c449881f173e 0x23245408894834f 0x237426e88ce9503)) (q (w 0x374626e88d4973f 0x20da6e9cf6f1041 0x8e41a84df9831a 0x3d4c46d4dfb84e2) (w 0xd3c5c88cce9bfb 0x13f270cc937132a 0xe4c1da44fd83de 0x3c2628e8c6e9d2b)))))) (q (q (q (q (q (w 0xd3a797c08d12a5 0x63441f4f538286 0xc745e44f559046 0x38462948e109793) (w 0xe0c3308f7f143d 0x287e477805114ea 0x3dbe44a85fd1125 0x215470a84dd1d2d)) (q (w 0x3a1c3d78ed09eff 0xd8c1c8817f0472 0x2741da8a1b04e2 0x54c588417f8392) (w 0x207c46a89390202 0x2c8a3d7c5fd118e 0x26e47334b238202 0x40459186ff1f17))) (q (q (w 0x232447c88211002 0x5fc64087af11f6 0x19840c58a1f1ede 0x34ca0bfcdc900a2) (w 0x144330817f063a 0x20ec503875282ff 0x3dbc2fe88c711aa 0x235c24a8f588f5f)) (q (w 0x6d43d788c911f2 0x5fe50f818b02fe 0x23ec46484dd11ad 0x231c6e888f48f5f) (w 0x5fe0bf87af0bfa 0x26e440f81011ccd 0x23d447981a70dfe 0x70c0de818b0bfa)))) (q (q (q (w 0x4047c541a79dc6 0x2a044108b238dfe 0x69c47d88c911f2 0x287c0e181bd0316) (w 0x24fc44c417f82fe 0x5fe477817e834f 0x3a944d38dc71a4d 0x38c20bfc05102fe)) (q (w 0x34ec53a8a1b0bd2 0x314c7008df711de 0x1465dd805102fe 0x37920bfc19d15b1) (w 0x1c250fc11301a6 0x2546474a81840e 0x21a62c68868812b 0x76c7094c8f8dfe))) (q (q (w 0x37460d687f49a67 0x379645385fd1151 0x1cfa752c5fd103d 0x2fd239fc7970bfa) (w 0x13740224f598a3a 0x3e3628f87729f17 0xd7c1ae82a103b5 0x37466e888129f1f)) (q (w 0x144c28884a90e41 0x385e0378e169f23 0x3e4e12482a106c1 0x265422d878f16fd) (w 0x3e5631f851507ba 0x3e527cbc8ef140d 0x5fa7cac6bf0826 0x23448289551266))))) (q (q (q (q (w 0x17f40a98f971f2a 0x17f445380451f33 0x31d27cdcf931ede 0x1e643c98749123a) (w 0x1834304891e98eb 0x3e6a48fcc750aa6 0x14439f8f931f16 0x3e5c58f4c75998e)) (q (w 0x20ec28f88c709ba 0x1cfc0a081550bfa 0x3e6263acc75198e 0x231c44988a71f16) (w 0x31d60288c750bfa 0x3bf27cbc2ff123d 0x67c4534efd833e 0x3e6e0cf884e9f33))) (q (q (w 0x3e627cec38d1f1d 0x31d40288f9f8bfa 0x4e452a813498eb 0x37ee36a8dfa94ab) (w 0x3e8663a8f930f2d 0x3e8e24a88ef11f1 0x13342a984131681 0x27b44dc878f0a2a)) (q (w 0x254c37e86ff1216 0x23247d18f95011a 0x2d0663a889502a6 0x15243d78cc71f42) (w 0x29d45944fa198ea 0x385e70b8fa09f4b 0x252458f8fa31191 0x1ebc5a0814102aa)))) (q (q (q (w 0x3e8470b87970a92 0x31d4454819f18ea 0x29ea5a0cf7d00a2 0x3c3253dcb2f14ea) (w 0x29ec597cf930492 0x296618b8a5894f7 0x1bfc588891d04f9 0x31d6489815304fb)) (q (w 0x18f470bc36b1eb1 0x213c425878d133e 0x32a42c6867a9097 0x1e3c3c9876f123a) (w 0x226c31e851d0a9e 0x3c3626e8893112e 0x14542a98413167d 0x1bf448589ed0f1e))) (q (q (w 0x54c7ca808d12a6 0x3e5259fc49507ba 0x14747948153011a 0x1dbc382878f0a9e) (w 0x137459f8ca90ef2 0x14402284951e1a 0x10840614fa194f6 0x42c4a98b6b0d4a)) (q (w 0x1c144ca87df1226 0x153c3cc878f0f22 0x218c480851d06d6 0x2e47868fa11156) (w 0x331c02284dd1096 0x9ca061c05114f6 0x34247d0c2071c62 0x12542f9851717ae))))))) (q (q (q (q (q (q (w 0x17a42ec8413112e 0x3e8400a4fa394ea 0x3e9e2f48bd7136e 0x153c3c7899516d5) (w 0x3e8c7d385171f53 0x29fc2ec841303b6 0x13740618c530bd2 0x331c53d8051008a)) (q (w 0x30e4778a751682 0x1eca53dc20704dd 0x3e8450c4fa38bda 0x33647c74fa18bd2) (w 0xf6c53885c699b3 0x3e9e0d981388b8f 0x4ea06ec0dd16a9 0x20c2202c401080a))) (q (q (w 0x382a5aac8af0a5e 0x12546b44e0b8022 0x1e344cf89871ad3 0x177c2098512933f) (w 0x153c3c789950492 0x5044cf81550cc6 0x33e24cfca7514f2 0x924138890b011a)) (q (w 0x22c4461883515c2 0x13b404d889f10a6 0x1444cf8b9f09ba 0x2602276c0c30a92) (w 0x29e4061499f89ba 0x35a44574a7994ea 0x9444ae4ae19156 0xeac1a78351062e)))) (q (q (q (w 0x19143cc87490daa 0x3d642a789810afa 0x2576626836b0a3a 0x133404680930ef1) (w 0x240424a8b3f1f2a 0x5047868ae112ba 0x212c16d80450172 0x30c02884ed14f2)) (q (w 0x24e27680511f16 0x1aa061c2ff05e5 0x29d47d044ed839e 0xfaa049cb410126) (w 0x23bc0494405880a 0x36406d86388127 0x6c40d787ea9097 0x3e2469286148363))) (q (q (w 0x255c04e847d08b6 0x1445a080930a92 0x13602683ea8127 0x1cec1d58935069d) (w 0x6f45f146158e8e 0x25762c08618926b 0x2a5a244c4891bd5 0x394c2ef4a2f945e)) (q (w 0x77c0f48d3294f3 0x2cfe47183da95c3 0x4dc09e82d101ed 0xb46533887081ef) (w 0x299e0cd81910fd9 0x1e04699c1530a21 0x3a7c40c4d699226 0xe3c0a74deb9e8a))))) (q (q (q (q (w 0x3a7e3a48c2e829f 0x3c36418818d1025 0x32ca7a2c1971011 0x243a7c4c14906e6) (w 0x1fea487ceb701fe 0x6ae0d888190356 0x3a5a0d8c4370fdd 0x17146d247ef9596)) (q (w 0x3e56243856a9f17 0xc3618681ff05c5 0x139a7d0c27f0ffd 0x3eae37e84e78e6e) (w 0x3d127d6c1bd0511 0x25047214f458322 0x3ebe0da8b65168e 0x2cf27d4c19f1f51))) (q (q (w 0x64441b4b3d890e 0x60a7d8cefd1142 0x17a45f549b5936a 0x3ed618986c49f67) (w 0x22827b5cf6b0f31 0x3e520d5c1ab1ba2 0x34bc7684dd1838a 0xee27cac997134e)) (q (w 0x253c4544fb78316 0x3ee638883ae929f 0x54c38a8b910a21 0x1e3c4ca87990daa) (w 0x3c367a28f0c9723 0x1f626eec1451bb9 0x32b27ddc29d047a 0x3eec1ae4cad980a)))) (q (q (q (w 0x76c5da4fbb86be 0x76a7dec15702aa 0x251c62b807502aa 0x3f060aa81de9f7f) (w 0xd6a609c20b1825 0x32b44ac815503b6 0x55c7e04cad980a 0x90e12180129f83)) (q (w 0xeac7e1c3631a81 0x3f1e0cf88da9f8b 0x3d227e4c19f10ed 0x1d44a34f499c86) (w 0xe2c628407598ae 0x384453b87d29f97 0xd3c53b8a729c23 0xbfc1418a4694e7))) (q (q (w 0x291e1098d0b05fa 0x25bc7238d5305ed 0x81c6aa82fa94ef 0x330455c4a7794ee) (w 0x3f363c085129983 0x3e22632c33118c9 0x17b430b4f898a52 0x26ee4dd84d29f9f)) (q (w 0x278a7e8c1bd168d 0xcc10c49e38cd2 0xcc469d4fd384e2 0x3c541384fd5866e) (w 0x244c0444f1584de 0x92453c4fd78306 0x3f6632c8d5e94f3 0x3f6e4a9890d1859)))))) (q (q (q (q (q (w 0x3f761d582ff0a59 0x1a527efc3150d99 0x6126e5c3211b96 0x50c0d28fe1921a) (w 0x2c404181ca9fc7 0x3f960a181848397 0x3f9e00580110225 0x12ce25980bd0e99)) (q (w 0x2d720e5c1cb0169 0x17b44b9474d8cb2 0x47c05e81829fd3 0xcbc69440bd81f6) (w 0x2d1c1dd8feb866a 0x22ac0c58193107e 0x241c05b4fed833e 0x6644114fef826e))) (q (q (w 0x37446744fed9fda 0x1642b44ff18ace 0x2dc0b983b89fe7 0x2ae42848569081e) (w 0x23645c6818b1fe2 0x236423d88e71fda 0x6544014ff19fda 0x3d567aa88231fe2)) (q (w 0x63c4018fef0555 0xee41338393107e 0x62c47381310266 0x396c7f58fed11b2) (w 0x78440142679eaa 0x62c1c9883f031e 0x3fac1338ff18772 0x3fb446c818b1cb6)))) (q (q (q (w 0x4b47f842679eaa 0x3fb446c818b1fd6 0x62c1dd82671eaa 0x99c0cd88aa84cf) (w 0x174441f4f559006 0x3fb446c88e70322 0x3d567aa82671156 0x22ac7aa81971045)) (q (w 0xc7c694426784ce 0x15620780549eab 0x373426e8c8511fd 0x143a6e6c8d909aa) (w 0x123c72e4ff18a3a 0x2d5c04f81dc9feb 0x39be1508e6e9fef 0x9ba7fcc1951025))) (q (q (w 0x26fc55f4ffb85de 0x143a733ce670c7a 0x13427fec77113da 0x18ec7fa4fff9396) (w 0x19b419582f69feb 0x35361098d4ca003 0xbda801c63d157d 0x622802c6b9063e)) (q (w 0x3bdc26950079376 0x1ae436789b905ca 0x123c24a8d1c9def 0xa2c4e04d1d8d72) (w 0x402e6138e6aa013 0x3f662e28fd90d21 0x3f642aa85591981 0x51477645558d72))))) (q (q (q (q (w 0x125428a455982a6 0x3bb616786b29983 0x3f6635c865b0d2a 0x2152517ca2f1a25) (w 0x145261ac045186a 0x19b45a2500d8f02 0x4c0078d0c968b 0x9aa807cdf11a1b)) (q (w 0x1b622c80b100da 0x2c619d83331709 0x29c41ed8b8316c5 0x183c6c7426b9b8a) (w 0x3f4c1374b838d32 0x193433486349b8b 0x138c4bb85309fa7 0x514806896092ef))) (q (q (w 0x404e3828fd6a023 0x97e12f825706a1 0x3032168c71105a1 0x19a43084c0d8a6e) (w 0x14ec0dd85668c23 0x31062fb8c40a02b 0x405e79a81971141 0x40660a9900d12a5)) (q (w 0x1d342c28a7115f9 0x38646c8474d96ba 0x15642a888870f1e 0x351c41888a10716) (w 0x36461b189570d36 0x23c04080bb1341 0x5940b18b6b003e 0x284c4468fd719f2)))) (q (q (q (w 0x215c68188370ff6 0x265437a898b0aa2 0x1d043a187471216 0xd8c4ab8d910756) (w 0x117c75f8a710cb2 0x1d34763847d08f2 0x4342ac8c008177 0x1a6c4508871113e)) (q (w 0x23640a98a968ab3 0x15446818a89111a 0x1d043a389371316 0x19a433685590756) (w 0x255c22f86770176 0xd8c763847d08f2 0x3a5c4c783aa8177 0x117c05d839b1a8e))) (q (q (w 0x11e423e895706c6 0x2e1453f40bb9d8e 0x156653a839b1c02 0x2a261ce8e01042d) (w 0x196434a866d1e29 0x7d41318a710c26 0x274c2f485591512 0x1d3476380bb05fe)) (q (w 0x22343f088368177 0x17dc6c745599142 0x29fa544c47503ea 0xda40a183510472) (w 0xd6a6c8ce431a12 0x36444e887d9170a 0x3b442a887990daa 0x117c5448d471d2e))))))))) (q (q (q (q (q (q (q (q (w 0x2a2623e847912ae 0x11d4538853f154d 0x2ec54489d1154f 0x223205dcc471d8e) (w 0x404c3cc4a8995de 0x38cc74e8a890aa2 0x104c1398c93006e 0x19b430785d91c62)) (q (w 0x1a5434c81cd14ea 0xb3c1cc838713a6 0x11f423c895708be 0x29047eb40378cb6) (w 0x1e643828c010282 0x223234cc45f0aa2 0x284c48783691b3a 0x228441b88771032))) (q (q (w 0xccc1908e9d0d32 0x196c01b8aa71706 0x255c23a80bb03ee 0x3b1c3a6847d08f2) (w 0x2ee2c283ca806f 0x21dc40c8a13121d 0x2ec54343cb9142 0x23454a40bb8a2e)) (q (w 0x3b1c05d80368d33 0x2ee2f48d8e806f 0x1ad23a6c66d1e71 0x17dc53f81b104c6) (w 0x2a9e6a986949513 0x65c4874b838cb6 0x311e1958734921f 0x2e126c8c2491f89)))) (q (q (q (w 0x4042674d9d8482 0xe6416c4e1989ca 0x3b4614189c09c67 0x1d9e20a87670475) (w 0x14541298069083e 0x1e141a9834f1a66 0x189c3e087bf0daa 0x14a45c74f3982a6)) (q (w 0x406e0cb8ae6a027 0x1d2438283ab1236 0xb2c31a491b832e 0x3b9280ec6b905ae) (w 0x11f430b4ee58482 0x35046bc83baa03f 0x15444604d798492 0x16645e78854a043))) (q (q (w 0x2f3e124826f1932 0x12604c80490169 0x205a04cc9411c5d 0x408e41a8335031a) (w 0x205a812c19f1181 0x64c0c688c113fe 0x1db63b68835004a 0x408a4ffc18b1595)) (q (w 0x21541dc83bb0702 0x62c3b68bcb13fe 0x1db4295889e8edb 0x14ae3b6889f204a) (w 0x1fe40cd8eff113d 0x63c41a476d8a56 0x1db629587f90eda 0x1fe43b68195102d))))) (q (q (q (q (w 0x33a47b6452b8a56 0x14742a7476d9bb2 0x27fe19a8b308ff3 0x3b3a48cc9190309) (w 0xb3c7064b318712 0x367c26a8b7e9797 0x14ac6988c3513f2 0x8f41bf8d4096ff)) (q (w 0x34c61988ef2986b 0x37661be837f10a9 0x2894706c0db093d 0xa74319835d0c72) (w 0x3b3e1348e228c73 0x279c7678c9910a9 0x15cc5be86390492 0x279e77180250cde))) (q (q (w 0x313a779cc2713a5 0x13fc59e4c4f8c36 0x3bfe15589a5167b 0x1b1a7b6c1411481) (w 0x279c4655023856e 0x355c7778854a04b 0x1a545c186970cb2 0x23141248c9b0b1e)) (q (w 0x326c61380250c36 0xc244e282ff118a 0x227c43a8307102e 0x1a922c7c0250492) (w 0x277c3ef85e11f86 0x309c3fc84170f22 0x2714462852b09aa 0x227c43a8307102e)))) (q (q (q (w 0x2e0e28e80250492 0x30dc42a8d991dc9 0x328c34a8697161e 0x295c4f488c11706) (w 0x163c46785fd118e 0xbfc30d80250492 0xc1c40b8309138a 0x163e812889f10ea)) (q (w 0x1cac16f82491471 0x2e0e3a08d909473 0x9444f858f0a56 0x92464c8ee29ddf) (w 0x28e41c5838710aa 0x163c01288751dde 0x85610a8b569473 0x20d42948ba91be9))) (q (q (w 0x336c0a082150136 0xb7c2fe8283118e 0x36443a0872b132a 0x28e4467852b0492) (w 0x21d444f90250b1e 0x39fc53a458f804a 0x9241c18dd91c26 0x163c4f38e23186a)) (q (w 0x922c7c0250c02 0x163e2c781fb13ba 0x1ac24f3c4510bbd 0x29fa51cc387161e) (w 0x302c4d24b578492 0x7e422486189753 0x23245ab802483f3 0x2c3c7744c0b8b1e)))))) (q (q (q (q (q (w 0x34dc12488551aa6 0x23244668a571b5a 0x295e2c380250b1e 0xd8c6ec89c51485) (w 0x19dc01285ad1a82 0x111c5414a438bc2 0x290c30c82490bbe 0x9412485db1932)) (q (w 0x1db2521c58f1192 0x3884521476d836e 0x290e60588cf14ae 0x186252bc2491b89) (w 0x302e78a82711cfa 0x23240128df58492 0x28ca521ca430b1e 0x227c4e288350a52))) (q (q (w 0x35041b18dd91662 0x7bc29588cf1c42 0x354c5878ee9119a 0x163c4648a75179e) (w 0x35060128a430492 0x9246a085e91471 0x945218a75179e 0x1d1251cc58f1192)) (q (w 0x1c144b3407f80fe 0x23046e485530f32 0x290e04688170a56 0x290c6af855f0925) (w 0x2314139861908be 0x8cc19a83b90ac2 0x21541c183b5045a 0x23240128a3910ea)))) (q (q (q (w 0xe0c69f455f8b1e 0x17a473c4875804a 0x232443a855f0caa 0x157e0128a390b1e) (w 0x171a43ac0a10245 0x249432988c50bea 0x23146d3865510aa 0x171e2c788c91472)) (q (w 0x2dfa492cda115bd 0x249417f88c117f2 0x171435d8e930aaa 0x227c462852b0cd2) (w 0x163c54388c88aab 0x117c5bc9020924b 0x145c356861717d6 0xeac3a3898b124a))) (q (q (w 0x23142958555138a 0xd8c2af889f1472 0x15562c788c9004a 0x2714309807f0755) (w 0x18ec32686a9119a 0xd8c1c388550aaa 0x232429580250b8e 0x157c44f8a390b1e)) (q (w 0x15561c58d3e80ff 0x383203fc02500fe 0x92478a455f8972 0x163c4648dd90b7a) (w 0x295c01245c7804a 0x3b9431983a2918b 0x2cc44628b7d0ae6 0x171c012807f1472))))) (q (q (q (q (w 0x1fe012824917ca 0x1fe03f8e230049 0x20d22e3c24906b5 0x23041b08155046e) (w 0x285c73d8959130e 0xcc046861908be 0x1fc124826f04e2 0x942c788c91472)) (q (w 0xce19783b4804b 0x1fe1c483851a75 0x34ac74086791a25 0x26e43c38733021a) (w 0x163e24a87830f7a 0x2c32462c2390bb9 0x272c65349258f9a 0x22124e2c4df0aa6))) (q (q (w 0x104c46249cb97ae 0x9641618a4a918b 0x2f408f82250032 0x2f60c38121075e) (w 0x3ed251cc5e913bd 0xeb41d5827704f6 0x290e58184cc84f7 0x119e2318467139d)) (q (w 0x116c52bc4010861 0x295c2b54b0388b2 0x295e22c845b0ad2 0x2de628b8dd70a25) (w 0x271a5bfc6fd13da 0x6443f049c78ce6 0x31b42c58626979f 0x1b04393875b051e)))) (q (q (q (w 0x34ac0a9815119ce 0x125426781070216 0x1e5a147cca907e6 0x84c67889471f4a) (w 0x3b522c5c2490422 0x81c2c583870716 0x336c1ac8e128b17 0x3b5416782f70aea)) (q (w 0x162c10388e31c8e 0x9a42ba85da86b3 0x1a640c2457584c6 0xbfc57d87411216) (w 0xd5c0c8857505ee 0x22a42c588fd0282 0xd641c4883d06fe 0x15d60c8883c86af))) (q (q (w 0x98c1ab8acf0ef9 0xd5e109835904d2 0xd661ab821119b1 0xd6406c8b290f2d) (w 0x251c1098a750422 0x8f41ad823d06ae 0x924738458b86ae 0x162c72389db0f2e)) (q (w 0xd641ab820711c6 0x3b521abc26f0422 0xd5a1acc31f0652 0x2f41d543578492) (w 0x39bc5da8360817b 0x9241ab8ffb06ae 0x162e6658cd086af 0x11ec04e8b0303c1))))))) (q (q (q (q (q (q (w 0x12547fe46998a8e 0x1a642b447279952 0x221a34cc54708f6 0x22023adc8990612) (w 0xdf4235477d965a 0x99c63f4797842e 0x54c44a49db9102 0x2f9679a88a09653)) (q (w 0x37725fcc66b1c71 0xdfc7624c6d9d76 0x3542665c9d5047a 0x324401b4cd98cde) (w 0x3a044d78c2c99cf 0x225c08189c4935f 0x9aa6a0c88d1022 0xd940f2426b8bd6))) (q (q (w 0x23fc6138bf89aa3 0xbfc18383091046 0x4344654d5f91ce 0x37665f988029b43) (w 0x29d42fe8a7f11f1 0x2c3c61b4e0d91e6 0x4443b44b0f8d66 0x388604e8a828ed3)) (q (w 0x2aca6dcc0d91b71 0x2ace09a8139081e 0x38e627c84ff18e1 0x31fa723c5d508ad) (w 0x23da738c10d1376 0x241c02c4e798bfa 0x162e336858a80b3 0x3e02038c2ef00e1)))) (q (q (q (w 0x207a174c2e912c6 0x2062177c8d50332 0x298a73ecf35202e 0x33324c9c3ad1326) (w 0x6ec35542e985d2 0x227a355cce9171a 0x3b164558ebb994e 0x235a771cf3f11b9)) (q (w 0x1c41744ee59ec6 0x22a46d483ac80e3 0x34b669688a085d3 0x19b4510832d1bc5) (w 0x274454c87d89443 0x378e66582950706 0x38ba777c5fd11bd 0x3e961aa8a7b1c02))) (q (q (w 0xa5453d8e431c25 0x332c1da83551f4a 0x160c72043559bc6 0xd5419187d91c86) (w 0x3e4a1aacccb052a 0x382c1b04ccb81a6 0xbd466581d9048e 0xd5455686b905ee)) (q (w 0x38042fe88e2848f 0x16044bc835591be 0xc8c71f48df8afe 0x3632123c24711be) (w 0x18ec3e84ccb9b9e 0x37247db8ccb05fe 0x145c6fb8ccb064a 0x274454c86b10d6a))))) (q (q (q (q (w 0x280e35c8a029997 0xc8e10383230e39 0xe4419183d71a75 0xf5e6658395072e) (w 0xe541c883231a75 0x37dc69d471d8b06 0xf5c38e85831532 0x23321ebc3d70be2)) (q (w 0x153c3cc87050fb6 0x269c0c582471132 0x37241eb8517104a 0xc941ca85f10d6a) (w 0x37dc70a471d9b9e 0x1c7638e83d71532 0xf5c38e83231e45 0x371c5a38e1487af))) (q (q (w 0x2b8c3ed471d9792 0x6d441288cd1b92 0x226428e871d0316 0x1c761eb8903048e) (w 0xfd423184910e41 0x30045778d6915ca 0xbdc02b88cd01f2 0x72414183251e62)) (q (w 0x147447486b91eba 0x240c38e88410292 0x62c123889907ae 0x187c3944463900a) (w 0x1d4c5fa80cb0952 0x3724394c3730a3a 0x62c23181bf1bfa 0x240c38e884105b6)))) (q (q (q (w 0x118e123889907ae 0x3daa3edc1b91b91 0xb6c3ed8d350e52 0x21040a4890306e6) (w 0x118c0c982471132 0x118e1eb871d1082 0x6e679b818b0371 0x2d1c6a48e431445)) (q (w 0x371c0dc871d9792 0x371c38e41b98316 0x54c57388548e3b 0x13c42a787990e0a) (w 0x25e450e47299d0e 0x36342c08e0111c6 0x390c28e8729064a 0x1ca61918d0910da))) (q (q (w 0xfd420e84a50e41 0x30045778d6915ca 0x10a414182f701f2 0x22c4429883500ae) (w 0xc7435c89871186 0x1f4c41f442982a6 0x60a252c2830532 0x1b5425282f701f2)) (q (w 0x2c7c3cc84950e0a 0x1ae421484dd0a9e 0x4012214c153063a 0x3e448084a58532) (w 0x233c58f8ae5092a 0x54c2148b9f1086 0x1ae45b2894515da 0x10a618e83d708c6)))))) (q (q (q (q (q (w 0x3e41d4c3a905ed 0x1c1418e86b91226 0x118c6e0854f0f32 0xe3c1da44298852) (w 0x6e421487288fb7 0x10a612383d708c6 0xc7421487db144d 0xf5c23181b90e52)) (q (w 0xc743ed4429848e 0xf5c23181b90e52 0x3e47eb47db848e 0x91c35c829905ee) (w 0x12544454853863a 0x20bc5ea8853112e 0x1e6438287290fb6 0x14742a7878f132a))) (q (q (w 0x118c0dc84291136 0x10a40d3824707ae 0x13744454429848e 0x3a2394c24708c6) (w 0x191424b81e50dd2 0x3864579811f0c86 0x1fcc4088e9b157e 0x3a547a881b505fe)) (q (w 0x223c127815f0e3a 0x1dbc3cc86f11092 0x1e3c4458793123a 0x6e444d851d0a9e) (w 0x1ba65c988108c87 0x2a545c7809f1e21 0xc944a283b506c6 0x2f5424a88970dd2)))) (q (q (q (w 0x1ae4321882f028a 0x222c3cc87050f22 0x1ca42a7878f132a 0x6e4214889b0a3a) (w 0x190e12383d708c6 0xc944a98dc115c5 0x2342288a29076a 0x1ba62268fce864b)) (q (w 0xc966f8832508c5 0x2b642a98b0b11f9 0x364c79e891d0f1e 0x6d437f890b05fe) (w 0x289c7948e951ea2 0xf5c12383250a3a 0x118e6f8808d08c6 0x118c5a386630649))) (q (q (w 0xf5c0dc84290c86 0xc961098e268373 0xf5e44d8fe51085 0x10a654a84511451) (w 0x9947024463982a 0x6e2321c27304e2 0x17f446b446388c6 0x235422686170e3b)) (q (w 0x30542968269152a 0x3e0a394c463064e 0xc9623188d7064a 0x185a231c1f50c85) (w 0xc942318643889a 0xc9619285ed0e52 0x176411c84131f11 0x4a471544638bb6))))) (q (q (q (q (w 0x36545c48d490c2e 0x118a394c3250d72 0x118e41b88dd14ea 0x35c6698f6119ad) (w 0x2ab417b8463203a 0xe3c16584ef1ce6 0xc7444686b90722 0xc9412383231d2e)) (q (w 0xc8c74b831d076a 0xe3c77042cb864a 0x37dc1da88dd06c6 0x1f7c16585e1063a) (w 0x62c07c89130dfa 0x223419283231d2e 0x8e46724247848e 0x3a5c18e83ba8597))) (q (q (w 0xea2231c3250646 0x3a5c18e8463048e 0x91e19286b90646 0xea618e86b90751) (w 0x118e24a851d1ad1 0x38b20dcc1b9048d 0x1ae46ca87290c1e 0x7247f383d50116)) (q (w 0x170c09480550a0e 0x6e45e58d951712 0x258c1d481ef064a 0xb5c35c84ef071e) (w 0xc74296831d076a 0x363202ac31d0776 0x15419283271442 0x2bf202ac1b90646)))) (q (q (q (w 0x2e12045c1f5172e 0x3ba2094c22d1482 0x33420dcc3210ca2 0xeea123c32d0a02) (w 0x40c26841c5838a 0x57465287b6863b 0x1ae433680508647 0x5ac72940518d76)) (q (w 0xe0c63d8bfd0f72 0x15a460189a4864b 0xc9e23c895d0ae2 0xea6699861f14c5) (w 0x1cdc4f687df069e 0x14744a981530dfa 0x8de22f82368c1f 0x152394c09d08b5))) (q (q (w 0xbea028c0510a8e 0x98c06a405580e2 0x390c4eb40719cde 0x19c456782630252) (w 0x4a6167822d0546 0x1bf23edc90b0309 0x20c445781852026 0x76a429cfe10756)) (q (w 0x315a06ac94701aa 0x19c417b82fd0252 0x7cc6ab41298546 0x222e1c58d2885fb) (w 0x156336805505e9 0x1524b1c66b1b59 0x3c6a106c20d0656 0x1c140c449878b06)))))))) (q (q (q (q (q (q (q (w 0x63c3fa49d78ef2 0x304a50eca671062 0x158401b4a218cd6 0x1dae1e9876a806f) (w 0x352511c31f15d9 0x7c4805407580ea 0x298e3368dca81ab 0x1a6231cc6b90c71)) (q (w 0x3b3c72041c18382 0x16670080588d33 0x363a193c547064d 0xcdc5ce49d193a2) (w 0x29de35c8a769533 0x3f8a0e9c1d30e35 0x1584673471b8322 0x2bb62808e38955b))) (q (q (w 0x3e422e4c6690b91 0x19a46984af38afa 0x24e33b80929713 0xc8a5cbc6b91de9) (w 0x19cc52343238a8e 0x2e761ee84d2948f 0x133a5e4c5b90435 0x13743e84bb99772)) (q (w 0xe2c1c38e4297fb 0x304e4c68b589807 0x81260acc030d65 0x32c26945918b22) (w 0x12bc14980030b22 0x1b143ae87c90e46 0xadc1bb81e50d9a 0x24441d583af043a)))) (q (q (q (w 0x242c36787411d5a 0xe184810d0dfe 0x20da257c1bd0acd 0x2a541dc475d8292) (w 0x200c5e388228f93 0x31ee2fe88fc98af 0x73c67a4ca591ee 0x154428e8f3e839f)) (q (w 0x37e440c4ccb8aa6 0x1ee43ec4cd19e6e 0x29f653e87f88f73 0x25561b58fab12a9) (w 0x226266bcedf02f1 0x2d1a673c8110632 0xe346564d31836a 0x54c57a89529a6b))) (q (q (w 0x355e1208dc49a93 0x363e4a980890309 0x22b26c9c0ff1369 0x1d6c4374dad9f8e) (w 0x22a418488fa8eb7 0x13043334dc790fe 0x199e0c58b468983 0x372e158826916c1)) (q (w 0x243a6f1c3091859 0x174c78a4df786d6 0x294a6fcc6170c32 0xdec44d4a53839a) (w 0x112a504ca09105e 0x249447e444b8caa 0x3fdc13a4dfd904e 0x37ac5b283b09c17))))) (q (q (q (q (w 0x2cce1b58b329c57 0x9c06280671341 0x34141258e0a804f 0x342c73a8213021e) (w 0x17644c385de80cf 0x14544cc8352818b 0x134a71cc4950516 0x22ba71fc2e51366)) (q (w 0x39ce28b851d150e 0xc7c51189451b15 0x393c4804ecf8d72 0x3b7e086887c9c9f) (w 0x92027c04f1821 0x255a022c04500a2 0x25a2608c18b1282 0x3b22770c6510c46))) (q (q (w 0x9743624ec98cd2 0xeac11186a50582 0x9440e94ee9875a 0xd3c1a680651deb) (w 0x319e633882280cb 0x59a258c3f50961 0x1b9c36680e704b6 0x37aa0b3c3cd0eae)) (q (w 0x121c3554c119822 0x2cf421846ab8512 0x151c6db81e10556 0x40545698ab48863) (w 0xa2c7084ab58a76 0x384624a886495a7 0x3bc6336832d1de1 0x3e82788cf151cf5)))) (q (q (q (w 0x26c45054f1b8bfa 0x2cfa4d8cf6f06d2 0x14dc29989a51dde 0x2e4c0a28fcc9e47) (w 0x3ca641d88c7103e 0x20845bc87811725 0x3ca42fe883d1192 0x145c6db8b3d0826)) (q (w 0x2cf679185470a76 0x379447d89b104f5 0x70c12386bd06ae 0x208400f808f10fe) (w 0x2b9c0c2818316a2 0x2de43c387490e0a 0x2e4201853b1bae 0x151c42d83e70e7e))) (q (q (w 0xf4c20085710316 0x3c8c4648b3d1002 0x91e42f88b911c2 0x20741ffc3ff1349) (w 0x25741ff4b799042 0x91e209824708f2 0x360c4d843ff8c02 0x1e1c3a483ad06c6)) (q (w 0x37940a28f1b0a26 0x17f441d881f1672 0x104c29d8517048e 0xf9c20c873f167a) (w 0xf4c20085710316 0x3ca21f3c3ff1e46 0xf9c123811b0bfa 0x91e29d85170826)))))) (q (q (q (q (q (w 0x37946e387e10005 0x2cb42728b791672 0x27e447788fb10fe 0x24744dc874111f2) (w 0x217437f890b092a 0x217c4648dd719f2 0x145c34d883d11c2 0x100c1f683dd0a76)) (q (w 0x91c2a38909011a 0xf4c20085710316 0xc2450840039e46 0x3e1c59c8de51e36) (w 0x23d443e8edf165a 0x217450389f911de 0x17f441d88c7028a 0x2342b8818b0006))) (q (q (w 0x24241e984030802 0x145c7918b3d0a8e 0xe12383dd0a76 0x91c1f18d251cf5) (w 0x2fa441d40038006 0x20f45bf8cf8848f 0x14ec28b82470bfa 0x116c04684550826)) (q (w 0x151c0018f2308e6 0x268c58c400389d2 0x2cf41e980030316 0xe29d84e91e46) (w 0xcd4583804f1349 0x14cc29d81ef03e2 0x36e41ad404f8a6e 0x6441d7424786be)))) (q (q (q (w 0x14ec41c89a487c7 0x2260a9808887cf 0x12541ffcba50305 0x14ce3268ade8807) (w 0x363c0c48191151d 0x3a045b98a968ae3 0x1bfc36786fd0e6e 0x2a5c5428d1292bb)) (q (w 0xbd24d8c7bb0e6e 0x66c3f84a07840e 0x83c02a4a8590e2 0x33e463f882c951f) (w 0x8143a786e2967b 0x12ac15c804301d2 0x32c376811f0242 0x13940c38bb70dfe))) (q (q (w 0x7437681208087 0x32fc0c380430dfe 0x10e18784e501fe 0x15bc14589791059) (w 0x20c2065c62114c2 0xc3c18c882d00a2 0xcb43398b8a840b 0x12ae1698eec8573)) (q (w 0x1d3e3098d990bb5 0xeac2a884b10a9d 0x1bd43a0878f075a 0x29861b486fd1216) (w 0x294063801f0d85 0x14445b5855100ba 0x1bdc3c2898b02ca 0x3f5c67c80f90c2a))))) (q (q (q (q (w 0xda40a486b914c2 0x29635c89e880bb 0x29446d851f00b9 0x22b44748867117a) (w 0x176420889900a2 0x220c052cb510089 0x210444c814300ba 0x329c4f78cce80bb)) (q (w 0x3a2c68c4b73892a 0x816102880896f3 0x35ca55ec61b1579 0x31f42674b7f8662) (w 0x9aa5c5c76f0e56 0xb3c7a4426b87aa 0xac44e985331d7e 0x2e962b9884a9727))) (q (q (w 0x21da249c53d0925 0xfe42594be99382 0x333e2ea8e3098fb 0x353a5c0cb8106a1) (w 0x256466d4d198cde 0x2e4e6e58b929a9f 0x2002208c2350821 0x3fe26b9c8a90336)) (q (w 0x360e45287f50eda 0x66c3f587fd0ed9 0x34ca6c1cd83032e 0x344a6c7c4950b1e) (w 0x36ac1ed4d998c7a 0x38141394cbb9976 0x36e60a985149b57 0x3afe2098e31892a)))) (q (q (q (w 0x3bb60288edd109d 0x1ee2791c4b7026d 0x38ec46147b9936e 0x230e2be857711ca) (w 0x201a71dc4dd0999 0x2092794c8051ef6 0x395646688ff1caa 0x208279ec1971049)) (q (w 0x30b27a4cb292036 0x346f94d859b0a 0x209c7a78ae69be7 0x1fd456c88a89ebb) (w 0x12f47914f6b9142 0x1acc54f839c9e47 0x36c06b81289ef7 0xa8c3388ae9170e))) (q (q (w 0x22940c8883895d3 0x3ec40e08a1c9f07 0x1447c1cf831e1a 0x3bfe2a38efe9f23) (w 0x299c41c818b0861 0x299e1d28fb11e8a 0x3d1635286050aa1 0x3e862d382330b9d)) (q (w 0xb411780930431 0x3eae31d8bfc9f4b 0x1d0c3a283631741 0x2e861248d9119e2) (w 0x32a6f9c1111be5 0x18f42d686031312 0x20d2065c5fd1076 0x1a6c513498989ba))))))) (q (q (q (q (q (w 0x20dc4c488409f6b 0x210441b8fb518de 0xad414785109313 0x1fa441a8625092a) (w 0x1a7c3ee876f132a 0x20a433f867b0c06 0x1442147c63d1066 0x143c6538ca9004e)) (q (w 0x20a441a8625092a 0x1fa43ef869f0bc6 0x1f343e7876f132a 0x9e420863d051e) (w 0x1443518a091061 0x163c4ca882d0fba 0x18f434d882f1a66 0x2e840a08bfe851f))) (q (q (w 0x186c533892d07fe 0x2eec416810d0492 0x17f441d8547051e 0x2624420863d106a) (w 0x27f461a8796856b 0x20e414782b51062 0x262441a84e51012 0x20d424a80271082)) (q (w 0x8148018808804f 0x20c41848910840b 0x1ccc3e682050386 0x20d2147c7c10fd2) (w 0x2a3410242b59b32 0xa3c3e685670ad2 0x20e414582b50fd2 0x1b5438a4205906a)))) (q (q (q (w 0x30b215ac6250f82 0x39d417f8a671242 0x125406582b50506 0x20c42fe883b0c7a) (w 0x1444188a0900a2 0x1a6c4178205105a 0x34aa065c8350a8e 0xa3c3bb856709aa)) (q (w 0xa0c102c6250f7e 0xa3e24a882d0c7a 0x81624a863d0409 0x62466080911759) (w 0x1efc3828785056b 0x3de42ed47158f82 0xa3438a86208f2f 0x336c0a0810d040a))) (q (q (w 0x202415587ed051e 0x20e42928e11092a 0x20b428b863d1052 0x92471187970ade) (w 0x20ec41a80cb1776 0x9c28b85fd0a8e 0x1a6c42086011312 0x92434c8e12804f)) (q (w 0x81622882708197 0x2a342b3428f99ba 0x183460b46998ad2 0x263461647158c0e) (w 0x39247218d1e8fdb 0x248607f89129053 0x26261c783930029 0x17ca4c6cf4711a9))))) (q (q (q (q (w 0xa645c34a8d89be 0x26604c83b89743 0x9253ec4f114f9 0x2440714bad821a) (w 0x251a071c1870306 0x33b40724c17871a 0x31be124821481cb 0x2b145158aeb08ad)) (q (w 0x77c03780770f3e 0x3dcc678835f042a 0x29d41248c351cfe 0x137447f40778196) (w 0x3fcc0a5479f947e 0x641a580c8958b 0x17f45dd88f295d7 0x13744654cdd91f2))) (q (q (w 0x312448988969a3f 0x3d1e0868b510282 0x1c147a38a3f0d75 0x220468f85530f32) (w 0x23fc133836319ba 0x23e42fe88f31746 0x3d1c66e88809a3f 0x137434787d70e0a)) (q (w 0xf941ed88cb0946 0x200c04e891708b6 0x11a423284610c12 0x239c45d8d1f08be) (w 0x23fc133869b06c6 0x23e42fe88f31746 0x17c1618aea99bb 0x2d4408f812105c2)))) (q (q (q (w 0x1c14378873313b6 0x220408682671176 0x1f0c00e871295d7 0x1b3c324812105c6) (w 0x16d416284a90dda 0x1344340867f0dfe 0x1de43eb8f471a56 0xd8c272830f15d6)) (q (w 0x76440810d04ce 0x6dc4558e231419 0x7441189a31672 0x23644f48bbb147e) (w 0x23cc5d188ff19ba 0x1a6c1b188e70bfa 0x167c35d401d91f2 0x12a618782e2858b))) (q (q (w 0x16d635c83330c15 0x34da305cf150c31 0x266c7f242c5858a 0x368458a46498fa6) (w 0xd44440873b0da6 0x9c413982390426 0x1c4e0a183730316 0x1b4c3e9cb511195)) (w 0x9c411c83510e76 0x225c48083730286 0x575c83f0316 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139103657795805),(4,14564114486),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,9335142504363151212605),(18,1491030),(19,9150287690829002579996),(23,69521204522110359302250644),(25,106115490029721),(26,135255434215559),(27,139104932995288),(29,128106460790951),(30,1040432129505370247),(33,20106642457449452346293630597637218318),(34,1523798),(35,45199106531676837930013731261190864902),(36,936836693692129415),(38,8486398574354611904646),(39,76472860120860096462061721),(40,1581239),(42,1121499123901980838),(44,16175046873),(46,86447346691911527884062752),(50,777456570030584208179836887080),(51,1040432681274515590),(53,544755279439118145865691332752),(54,71637046103369999774236808),(56,842273747243294867),(58,8965964399369407094918),(59,9298249016213786550386),(60,13624262795),(61,8744666513181148037259),(63,1026924631440031901),(68,12483526683),(69,9187573055923462873261),(73,8486502173637977514081),(74,1187979),(76,1026926830463221913),(77,842259452384034902),(82,1288131751700594714),(84,5821668117791996939387748397580320),(85,188022327369750),(88,9187505471138766872729),(93,9335137994165582364860),(94,29233222134314316329596799643072931738253458063370),(96,130307631538349),(97,824256599484973113),(98,124258371403944),(100,282270278373146871828672757766),(101,138554573078715),(106,9187564038826791084185),(110,1108001519159402643),(113,963203791195364248659031146513),(114,3568255355679117545971117879083974603999223814),(123,534854175943384603354314457224),(130,14351864157160289263626),(138,12215058583),(139,123708817064096),(145,11342561415),(148,1094477526070411414),(163,1121528814205796553),(165,132506252411040),(167,1121502422235349149),(173,12483526811),(174,125359426797777),(176,75264044999740253590356128),(179,14262188209865131906935425040910566144882255701114243992715282),(191,1585329197751664657),(192,29319845686869884164816910),(210,11806208973588706598929),(211,1117015865373171770),(212,4612122915974116999197),(213,1008911879848984609),(216,16175046861),(220,9187573055923462529205),(224,125359426314385),(226,123708011643025),(229,554660008826799254484510949512),(231,37222846517228018069547797502592417930),(232,1324114368224616454),(233,3689583026114675408906),(235,23757373539),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,123709554950289),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,1117025213705937063),(256,9187505493132287672477),(257,1751929944545746950),(258,14966939818),(262,1121499123834757255),(266,15503540359),(267,8412557569709464420508),(268,1035927981128999046),(269,1121531563320606904),(272,75264524628598619127906464),(277,124523196595302106745061384),(283,114905474899982),(285,163830185680906),(289,8412557569709195894923),(291,846779545692635279),(303,1414190210337841178),(307,133055806062625),(309,1121528813669040333),(316,139104395952245),(317,7870367244415686452791706793541649),(318,47690942709109146198103639400783224854),(320,277328793864097631546246447120),(324,75264044999740253589995677),(327,133606166749354),(328,11289920813158069854226),(329,11289920815357093109778),(340,950361788171845811),(341,8412728729588269785233),(342,1103514961828012178),(343,76473745609628124609700009),(344,1139547611231649980),(345,1819515829424324652),(346,57494911871596761857103221568651280401),(348,1121523313090437255),(352,114859759342597481028821024),(354,1085494518688882855),(357,1187883),(358,1103507265045233832),(360,1116998272919207993),(366,11843327642267988451354),(372,792357796324581029851909455904),(373,940910601112451492506231472188),(375,1035951069798907937),(376,106115422748829),(382,9335142475223409205418),(390,11437526317883373985814),(398,12617969311017995788313),(401,8486529218330720583815),(402,76472048338016765945921697),(403,139104395993248),(416,1116998273120780440),(418,1116994424628682904),(419,11806461196059701379097),(426,1884389),(427,131953946189936),(428,8855270421928506237040),(439,26106183779),(442,37781330205425513064038426),(468,7708172341677995295244046005919795),(472,123155772473377),(485,554655172754509353296666787872),(486,14794739153262386675778),(491,86447494099214436525146126),(497,1441187618644951069),(499,1139534415615557660),(511,414376247842521110),(513,4243165515949818462230),(514,69520577260728968090386566),(516,503638508511097501600358499547805483597858),(520,128102769434758),(522,181424519471114),(531,63140865388219903148654454255768895554),(532,14966825133),(535,124807925784691),(536,1026944420837269649),(537,15168282794),(542,1139547611231740086),(544,1121523315305357481),(545,124528251687765581784162329),(549,1139544311152943261),(561,37783175050991111476871190),(563,117269494288329120636485649),(565,1013416031648391321),(568,132506721820814),(571,125358554357905),(575,1085492869623087313),(576,1026944424327389329),(577,1121528812594897041),(578,8523422681736376803474),(580,8929264587446643253417),(582,122059348295819),(585,1139544310683238557),(588,123709823656081),(594,8966122023157207605398),(596,11437526291493953937430),(597,139102986379445),(599,8302034753247350628509),(600,25942769225122153660669548427196984680334556897306),(601,16617236399593237087901235419493253126),(607,75264709168096400438132888),(608,1135043461982658740),(627,126039593587352792000331835),(628,16980517089),(630,37222846517228019213326997614924824720),(631,1107989424464371878),(633,15503646862),(635,309521584070553912365539393562),(638,9076888057641853968553),(642,1108013067185963177),(644,74961702850853658038632600),(661,704545),(662,15503655095),(665,9335174032860487811241),(671,1139536064882999453),(672,5111721881337825933207185560600721),(678,1585335794821431376),(682,16980074669),(683,127005942538393),(684,792349332072929274772731658272),(685,15839346861),(687,14832787611),(688,139104932995265),(696,708157924237167049704187576334),(698,1080949679992610849),(701,33853944681719847509622818),(709,76171514204269010885206196),(711,12802585385937098203191),(712,12027750053606685204486),(717,139101174431925),(718,1544788004408262721),(720,194069976989770),(729,2454431560583041301546289728946210),(730,75264192587204191636070553),(731,13282160193960348811304),(739,12617998514),(740,626472924476808986261361860760),(741,1080992019110232232),(742,1117020816129196200),(743,74962477695182193261084838),(744,8412728729584041926801),(755,1639371844329504812),(761,3579082729849386254368),(764,1121528812595183789),(765,1135039063399170220),(767,26106265702),(773,1085493967993618602),(775,37783175050976268069896206),(776,1139547611231699156),(778,8681480432176133911903036615426074),(785,1121529913046130869),(786,1666395641519726642),(790,13023919262985399754778),(792,134156727935186),(793,1094498969231794357),(796,1094498969231777973),(799,3247018815225405685786),(800,4612122911575667638294),(801,132506990665871),(803,13724918087124272185396),(804,4611951758295341178894),(805,76473745663674069051441309),(816,1139547061408506029),(817,138548934877277),(818,1135041812513849524),(819,106114483200033),(833,1135039062660710443),(834,74660209112577916204744856),(839,62476231120297846563851675032787419202),(844,8412728729588269842585),(846,106390084339080283384422432),(853,75264044999740250368745617),(859,609122116667910466135189225504),(862,14351864145614343323654),(863,1035949973643051142),(864,14499438098204019736582),(865,19948530483311984024567814),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,1359887),(870,15089887040847405711394),(871,3449143),(872,3481959),(873,3514655),(874,3547451),(875,4612172457770182328380),(877,238055407747094),(878,139104060121269),(879,1135030261869674529),(880,3481873),(882,3252501),(884,132506117841039),(886,3449113),(887,3514649),(888,3547417),(890,3416349),(891,3514653),(892,3547421),(893,37782916774041236187332622),(897,9187573042176412975271),(898,3547423),(899,14499591230488700059682),(900,14647165183078376472610),(901,74355800923858063028699251),(902,14499591248083033849922),(903,26576027750),(904,1116992773347090489),(905,599232800420697969494705266717),(906,37783101264017565484982304),(907,3350823),(908,27112898662),(909,2398342468350481932302),(910,131956428562528),(911,3350827),(912,3689727158897085054986),(913,3186995),(914,14564352146),(915,4243165516503265656902),(916,122059750949009),(917,3383607),(919,139104395567261),(921,3547447),(922,122607896027305),(923,3416379),(926,12987503185538090008593),(927,1080990364205138054),(932,3547457),(933,3187043),(934,1139547609419407541),(935,132506990731434),(936,14647165200672710262850),(937,3579064712150798041117),(938,14942313105852063088706),(939,15052993570294320398402),(940,3252579),(941,9150449853955188408377),(942,1008892084880891931),(944,921139219441970303187357958226),(946,14020610977887054168124),(947,342314806319341578),(948,824242854582894678),(949,136905372737737),(950,8892357587953001930905),(951,3383639),(953,34760196396650438494257174),(955,3514711),(958,599217989345170532085065318426),(959,68917073752784907527233681),(960,2842911),(962,3514715),(965,819754099772031030),(966,1089951383434608754),(970,1589839395187032124),(971,1135039062660849834),(973,1085459878837821574),(974,1116972981198831736),(975,74962514597613210182623321),(978,3088695),(980,76473745573595479300038825),(983,1117024664016519257),(984,436896997308579865),(985,1117025214578606253),(986,1013431976714305681),(987,1035953273722011848),(988,1139531664017686696),(989,3416435),(990,3449203),(996,106114483224718),(997,11806461178467179749408),(1000,36574286124867380446691360),(1001,10552627543947541217306),(1004,1026919683100868776),(1005,227051298832398),(1007,3416445),(1008,11806208973589243494429),(1010,1544764912113598486),(1012,3383667),(1014,13023964301730452537376),(1015,8265010634319237218400),(1020,1585335794821431328),(1030,684627416971264024),(1044,616568497394396776992341328040),(1045,1108019665061036244),(1059,819735405792378934),(1061,1108019114163789971),(1063,864771402066083904),(1065,343045504546277313799569522651831073980430),(1066,98967590600790),(1068,1008886590141939808),(1069,15436857483),(1070,414376247842521102),(1072,1892487),(1074,4464634531228745654297),(1076,15532703502249109282872),(1078,1135006073687965820),(1082,1384583),(1093,76473487166040116714340466),(1121,24832262245),(1122,15838306347),(1135,1876151),(1143,16309272759),(1154,126453434687504),(1155,125359158403281),(1156,122059348320398),(1157,3383583),(1158,2629919),(1159,292766964819116057),(1160,1396163716999209010),(1161,157234122457110),(1162,86447346525242053827764246),(1163,14899847313),(1164,2398328957551801221134),(1165,130873119857255742324539417),(1166,3449209),(1167,36574175444400737622622240),(1168,1288061932712230937),(1169,123157785346075),(1170,124528251687765581851271193),(1171,133606233923782),(1172,3247018815222586720270),(1173,36574286124865180886564896),(1174,9150404801458388541468),(1175,1008894837687255183),(1176,126456320278555),(1177,2892063),(1178,139103321989277),(1179,3383611),(1180,8855473062466563088465),(1181,6936818046562217599110),(1182,594245071879327059109264850984),(1183,1008908579233275962),(1184,106114214789273),(1185,12550717582),(1186,1004403884255551623),(1187,1094478076094898346),(1188,1080949679992873053),(1189,1288077326143643680),(1190,10551974507158836830263),(1191,8855301932278463569979),(1192,1135043453593067613),(1193,157234122457102),(1194,74357903586922801184333838),(1195,123158188392481),(1196,1094477525801844870),(1197,1013431975237787790),(1198,86747548518508491603918870),(1199,11437526296992653131814),(1200,1288077325875019805),(1201,136904701657257),(1202,15839223947),(1203,1288082823433101326),(1204,1121530463943147702),(1205,139104596893867),(1206,2629947),(1207,564568062428483462197262221462),(1208,139104396050640),(1209,136905372827879),(1210,132506990739681),(1211,168796671290074395025922142542957067337753),(1212,127558852821175),(1213,139104396001482),(1214,2398346971950310670350),(1215,851266649557827642),(1216,309521584070576447957808676896),(1217,132506654679185),(1218,1139513522008596634),(1219,130304208887976),(1220,8412584596254762442899),(1221,3514721),(1222,8486511163792654278743),(1223,1445708812874547232),(1224,8892344075504450085024),(1225,37783211944467164335308832),(1226,3383643),(1227,1139516820744831129),(1228,2842939),(1229,2580767),(1230,563013730599182365),(1231,309521584070576447957741568032),(1232,2804242887868810346502),(1233,1139536065151107225),(1234,1139536065151606984),(1235,139101174341792),(1236,15503646890),(1237,29319845722916825407553568),(1238,136905507004585),(1239,309519768837001462063827255318),(1240,1032518465439183128783235768346),(1241,2810167),(1242,2066283055127843782678),(1243,16980418780),(1244,3449175),(1245,1292580927314640918),(1246,3247018808625516986390),(1247,3088727),(1248,3209985700644520198170),(1249,100065961238662),(1250,34760196374128038619848726),(1251,127005875388566),(1252,1117015865104736310),(1253,8892321535513731235894),(1254,9150593972441799458873),(1255,14315123807345938333762),(1256,1139540462124204220),(1257,1139547611231617208),(1258,106115422945453),(1259,188567989174286),(1260,135256239546546),(1261,86447125326476841899974670),(1262,1532070),(1263,15839346875),(1264,2580791),(1265,1121529912375124149),(1266,1139547611231699122),(1267,124259780608143),(1268,2015457),(1269,9335137994166656278737),(1270,3416411),(1271,2842967),(1272,188572418850842),(1273,1108019114499784882),(1274,1558308699163516954),(1275,1135030815182258288),(1276,1139547611231748312),(1277,9335137994165783757000),(1278,123708011520153),(1279,869297543762387097),(1280,66801121396443998319747208),(1281,1099011914909606109),(1282,127005875323022),(1283,1107986675685277865),(1284,1135009371148263485),(1285,8486340029205837258813),(1286,8929061886975671803965),(1287,15906218150),(1288,2398328957551801188366),(1289,123155772080155),(1290,135255299866738),(1291,1532043),(1292,1117025214578606248),(1293,12282306702),(1294,105563586428961),(1295,846779544484634758),(1296,136904701427881),(1297,1107986125795041427),(1298,1108019114164265138),(1299,138553498763357),(1300,13557538989),(1301,1135039063399211180),(1302,1080987070167130256),(1303,35063091911807356153290778),(1304,1116998273120780461),(1305,37783211921949166198521888),(1306,284754017539487811691310432278),(1307,3039543),(1308,139104395804859),(1309,131956831649820),(1310,122055320805447),(1311,135797337276502),(1312,102816753819802),(1313,56826525278669262588713089981120331782),(1314,130304678666394),(1315,571983612040409045366091284506),(1316,76171514222288910174322900),(1317,2028404384168011861222355525255174),(1318,319503),(1319,13872496542212319518776),(1320,13872496542762679066649),(1321,37222278560237887437003879249375002760),(1322,455612715245090992391564951686),(1323,8412728729587464536206),(1324,11806461178465904492561),(1325,135797337145398),(1326,828762947891413043),(1327,11806208971389213605905),(1328,390660774542806199975480254115423709274138),(1329,1121515066753458342),(1330,4990044759108075033841701747089430),(1331,85766269313052),(1332,19647258443765338347929626),(1333,76169447916704787735085212),(1334,9298028310144627318940),(1335,6863008486290155315225),(1336,132506453704913),(1337,309521584070553912365539541018),(1338,16242229475),(1339,68916999808164484594614422),(1340,124257431937180),(1341,12282314921),(1342,37783396443450690739896345),(1343,139104396001450),(1344,12282306699),(1345,1532046),(1346,864791193677381665),(1347,139104597450972),(1348,1139543212044165293),(1349,16712130787),(1350,29319845718422572568412185),(1351,9187518983037966016681),(1352,139104060407989),(1353,1040442577953046670),(1354,12684992654),(1355,11585073225236054728730),(1356,1121528813333258409),(1357,1085497268072218825),(1358,909811796654784651),(1359,139104597278893),(1360,846779546430816403),(1361,132506252443864),(1362,1693481561116835896),(1363,75264709168092000109895850),(1364,37389040611228483354066910387989774470),(1365,1396207697464320022),(1366,1139547611097497804),(1367,1108018014988288201),(1368,7084252354570109820987),(1369,564567458592767445992035500180),(1370,5132056289260196206371665603698833),(1371,12987016787981905567776),(1372,1121521666642092236),(1373,16174940269),(1374,76171514222288359344644211),(1375,13872496542762007986201),(1376,102815746965555),(1377,623989790068512244248981635227),(1378,1085491220154286240),(1379,9298240007366338158752),(1380,132506252296390),(1381,12953493664),(1382,1013431976446238880),(1383,1094477526070542490),(1384,869297544030929050),(1385,4612231017208178204701),(1386,139104060383445),(1387,1121531563320213673),(1388,12987016787981636993041),(1389,1094477526070509718),(1390,4612172457769645342746),(1391,1121531563521802409),(1392,1135039057291722886),(1393,1292586425544015904),(1394,53332219764758),(1395,1288077324331466777),(1396,133605830910135),(1397,623994926674832304345625542711),(1398,9335142497766283616409),(1399,414371851607998486),(1400,33853686535406800966582338),(1401,104576400349151623639154698),(1402,1292566082363932698),(1403,563009332015751197),(1404,139104396042409),(1405,11806479192865420607517),(1406,136905372786896),(1407,436896997980028953),(1408,869298094524833945),(1409,8412715218239430983822),(1410,1121530463204991160),(1411,1026944424662892697),(1412,16174940265),(1413,13873036977466138828856),(1414,113647919311233919278915609),(1415,76473487305652255388516522),(1416,3579064711049474424854),(1417,3579064711049474424846),(1418,1288061931168702486),(1419,9187573055923462799573),(1420,85772108693537),(1421,1558314197057093658),(1422,122059750596747),(1423,3579082729849385910298),(1424,1562812850090295378),(1425,1292599621227044889),(1426,16980394189),(1427,14564352155),(1428,131953878499355),(1429,2066283061724913549334),(1430,3247018808627060539418),(1431,842273745968119942),(1432,851283145185796182),(1433,37782916774043986778521632),(1434,157239759601686),(1435,9298023807093950349466),(1436,1139536065151377561),(1437,16712098014),(1438,10552357351061790654478),(1439,1080980472493310064),(1440,74962256289212361784475745),(1441,1035949974046195912),(1442,1121530462130856089),(1443,106114483224733),(1444,6490985149463174725240367836741664),(1445,1121528813870096557),(1446,8486439133692984148102),(1447,1562802403186180128),(1448,1288077325875019802),(1449,2515308503280075497729613917339700),(1450,9298023790046486437952),(1451,139104396001467),(1452,12987052816778924843040),(1453,134702725243034),(1454,1121530463808970968),(1455,1035949974046179403),(1456,1139547611231781084),(1457,126458737066189),(1458,106115020071065),(1459,1080992019110232231),(1460,1121529911972389045),(1461,190221686227003),(1462,76171477315283916290687186),(1463,1697892797673570336),(1464,1139544312227045589),(1465,34760011911194751254372374),(1466,1013431976244936864),(1467,16175169641),(1468,68916999808164484594475158),(1469,1108019114164297941),(1470,16309346526),(1471,1121502422638174368),(1472,37783211921946417352228890),(1473,1855585855176376352),(1474,1026919682631098536),(1475,1108019114163978386),(1476,1121529913448865973),(1477,1022573837773095336522956595222),(1478,1013431975707648145),(1479,1032516350667832778242279309338),(1480,106696780478087195682897979),(1481,9335174032860487844056),(1482,18943527341844850648433164718503567378),(1483,127008761438374),(1484,12953321533),(1485,1950094376806318112),(1486,1540340479806816278),(1487,1135030259722166361),(1488,9076892583231646769298),(1489,16711999710),(1490,1108019114499334291),(1491,4612231017209721741341),(1492,9335137995816125079773),(1493,114860719424487788795879453),(1494,12214263831),(1495,34758794281953104350101526),(1496,1139544860908806301),(1497,12618009843415447429145),(1498,11409776786),(1499,4464503924086947323918),(1500,42041297796418856933272514776873041942),(1501,15503966391),(1502,33853944717761840547381292),(1503,58337017233056073467568161),(1504,916178996508921049908308009042),(1505,7626953570371634206016490371997718),(1506,4381495706021261461097490666356870),(1507,1288077323928805393),(1508,1121531563320598712),(1509,1121531562716274869),(1510,1288114711418036256),(1511,1441187618846343197),(1512,1121531561642492021),(1513,940909694565930950099722534969),(1514,190223900885021),(1515,139104395952309),(1516,1360017),(1517,4280162592940008030282),(1518,7121294492848293650486),(1519,8892393616200198422684),(1520,11806353092076122865689),(1521,139101174235293),(1522,1008911879848329249),(1523,1103484725190959258),(1524,554652147266809534891753209882),(1525,16175169737),(1526,1414163272303001639),(1527,931043344219167655751412547668),(1528,9335160520411197120690),(1529,106115489833105),(1530,37783211944482009621430304),(1531,4464548965583463874585),(1532,1121528813870317752),(1533,35063091911801856782999566),(1534,36574286124867380379582496),(1535,8929066404872709161106),(1536,3579082725447983906838),(1537,1139535512979595432),(1538,103366643654795),(1539,72846193360510996046315680),(1540,139100771688602),(1541,1085493969201578154),(1542,9335169527061703041229),(1543,1094477526137757862),(1544,123156644888609),(1545,11843354684208932642848),(1546,9335151504415446753448),(1547,9335146978823103660189),(1548,37782916796570231252451357),(1549,1139544862318362829),(1550,74357866968201516813566098),(1551,1085494519024713895),(1552,16175087821),(1553,37783175050991663111733270),(1554,136904701657289),(1555,1121521666105114777),(1556,136902150979737),(1557,136905372278929),(1558,11806479192865622130720),(1559,11806479192865622065184),(1560,1139547610493149365),(1561,1139547061408456877),(1562,12953542829),(1563,8929070911221921120426),(1564,9076640358011872919699),(1565,1121529912375042229),(1566,9187482970185811812533),(1567,5111783788617652192057254613549216),(1568,1139543211641249949),(1569,139102986281117),(1570,12550774926),(1571,136904164434089),(1572,12617998490),(1573,9335137996365880893652),(1574,37782510927659966658904096),(1575,126457394577523),(1576,1094478076094898349),(1577,1139547061341700269),(1578,1288059732145422361),(1579,86447125011203977263112218),(1580,1121529911972421813),(1581,1121530463943196888),(1582,1139544862318100653),(1583,9335174032858675585177),(1584,1035949974650224842),(1585,9335151509363786195153),(1586,9187586552977241415861),(1587,55314960956459177848225816),(1588,7545972555182002948031948809470034),(1589,7017998475369454239003046335037446),(1590,562995037089275929),(1591,15503679623),(1592,76473708765682324488224968),(1593,12617998363),(1594,4888360325289257679575957035491350),(1595,8265010640915501613200),(1596,13651153631026661310546),(1597,138554572243047),(1598,136128400686889749762659555718424179056646),(1599,1288077325875019790),(1600,1139516820946133137),(1601,517249969341432039186687935647780430217282),(1602,9335174020214291865753),(1603,9187586567821520969938),(1604,122059751006406),(1605,136905372598473),(1606,1121528813668958412),(1607,10588976090494949449784),(1608,1139543212178481356),(1609,1049465169229701254),(1610,1094477525197996179),(1611,2332729673507802039258933757231136),(1612,15503540393),(1613,16980222122),(1614,12987052816778589241376),(1615,16174940365),(1616,4243192538101029683222),(1617,1121523315305160857),(1618,138554573111420),(1619,1540294300385599510),(1620,1540294300385599558),(1621,309521584070535900715876286496),(1622,1094478076094685318),(1623,4243147501551308972046),(1624,3394592767815082098710),(1625,3394534208924291514394),(1626,16309346529),(1627,9335174032858675609781),(1628,1139547609687883957),(1629,1094501718346637516),(1630,76473745596118427655340192),(1631,2066283061724913541134),(1632,1558308698827866138),(1633,1121521666642092241),(1634,1139543762806513837),(1635,139),(1636,9298280542513239957673),(1637,12987642818567015628832),(1638,16711925943),(1639,1085491768634728591),(1640,123155772538913),(1641,116009685147786),(1642,6973711533054597242934),(1643,5111711971772808855189187672096916),(1644,133606233923750),(1645,12550815898),(1647,436897548205482013),(1648,8412526040113757782171),(1649,11806479223652350337056),(1650,1392785),(1651,9150422813657874776121),(1652,1026944424931295389),(1653,68917073752784910748811421),(1654,11806208973589042167833),(1655,102816485294234),(1656,103366643761299),(1657,1974477),(1658,544755278406032920444406988938),(1659,869296444452053046),(1660,157232310493198),(1661,139100771688604),(1662,1085489569544609990),(1663,41377211416037469320923458104017076246),(1664,1089973926375932043),(1665,9335061411529963667552),(1666,98416425255046),(1667,1765467133854670854),(1668,837768498281513018),(1669,127005942538390),(1670,1026919682631073934),(1671,1135039063399309484),(1672,1139547061072363632),(1673,13651113095329600725047),(1674,1540340481685913687),(1675,11409399883),(1676,133606166544550),(1677,11437499272096421175334),(1678,73752740142237981417857107),(1680,1026944424931369117),(1681,68917073752787660064424093),(1682,128108541304966),(1683,1080990366487117992),(1684,1089970077414260850),(1685,1540279456911474743),(1686,8265006121920630620221),(1687,106114214731921),(1688,106114483200153),(1689,190221686292539),(1690,1139544308938154118),(1691,16175087789),(1692,10200997911),(1693,125356406571176),(1694,76171477328801312108085426),(1695,12617998509),(1696,4908897777441962907094205885505568),(1697,1108012517094113351),(1698,9335169527061367193780),(1699,864790096045736000),(1700,270248416054083598),(1701,102816283992218),(1702,127008761233591),(1703,1094477524124123270),(1704,1000285777286429109445917474850),(1705,102816753819818),(1706,12416532649),(1707,126456052424872),(1708,139103389049005),(1709,16980394157),(1710,102815948292238),(1711,599235825318070393513273925687),(1712,1008908581582118970),(1713,16980517096),(1714,68010268631032906560807060),(1715,1135007168165814326),(1716,414376249654509590),(1717,136354877866097),(1718,76170628670472686065156252),(1719,1139547611231781052),(1720,51989713904173907562283144),(1721,1080969473349779489),(1722,12550873269),(1723,15168258235),(1724,125357279109280),(1725,138553297805468),(1726,9298172445125053251740),(1727,12550873257),(1728,136902151053472),(1729,72846082666519258004062241),(1730,4611978784842518364182),(1731,9150404794861318774800),(1732,1237127),(1733,9076626847211648532614),(1734,68916999794653686249390248),(1735,4464630030378232930359),(1736,1441254689458290720),(1737,2066283055127843782681),(1738,75264709168105197135134887),(1739,1103504516803125429),(1740,111830250545370408717606967),(1741,1392655),(1742,125356406562984),(1743,136905372598441),(1745,72846193360510996046348500),(1746,1121523865061089449),(1747,139104597450940),(1748,9298239962829606625341),(1749,9150670557827808288910),(1750,1117015865776078881),(1751,1851531),(1752,139104060145757),(1753,74357535124981968016826515),(1754,122059750981777),(1755,15101149329),(1756,190221015138363),(1757,4243165515952637394966),(1758,9150422813659485626426),(1759,9150404799260976144438),(1760,123155503849561),(1761,1117015863091470423),(1762,126456052400296),(1763,9150666030035837517881),(1764,136354475475033),(1765,1139547611231649965),(1766,626470808155634851416262778967),(1767,139101174431917),(1768,8302034751047320739985),(1769,1080949682677350433),(1770,1933451),(1771,131951865233435),(1772,8929093429768135524368),(1773,15637749902),(1774,157233853997081),(1775,102266795638811),(1776,9076843042536300937305),(1777,96718677800160054364004384),(1778,131956831944768),(1779,896308694488260742),(1780,16443203765),(1781,123155504037921),(1782,9335156008563756302517),(1783,123159866613912),(1784,1417358),(1785,9076888057641786613895),(1786,1085493969201619126),(1787,4611978784842451206169),(1788,1085493969268900022),(1789,1950136708004012058),(1790,8356976741354039034996823241195585),(1791,1163303),(1792,1974501),(1793,206716307021912),(1794,9150670557827808288935),(1795,601696894284350885131875041344),(1796,549708248927772503640134795290),(1797,98417700552850),(1798,1139543762068127858),(1799,1139544861244358813),(1800,4464634546622243987481),(1801,1135039062660710570),(1802,1116991675178483832),(1803,37783211944479809054662688),(1804,1540297598853333017),(1805,12618581815962226065430),(1806,12618662940678902448150),(1807,1134973634403524694),(1808,1532049),(1809,1540283),(1810,85772310077578),(1811,1417382),(1812,128103306305670),(1813,1008912431550955553),(1814,114358941221000),(1815,1026926830597660840),(1816,1558308698827866171),(1817,76473560930495114746503316),(1818,132506722263211),(1819,76171477315281164759933111),(1820,34759827380688225944551450),(1821,12618117935304398225478),(1822,9335169527061702738093),(1823,26297162157928486757777430),(1824,15839543483),(1825,124806650757288),(1826,9150666051479267631272),(1827,1067467474185052302),(1828,1026919682631073959),(1829,9298249016208954138736),(1830,1116978477884440669),(1831,1135040157474242653),(1832,136902151209129),(1833,914334090999971996),(1834,12618689972176029679704),(1835,703177750375228977241928114187),(1836,12987016787981905428497),(1837,12953518113),(1838,1099011913835569335),(1839,1094477526137757831),(1840,609135415000036175628993880199),(1841,18777373889419200718953653516160606242),(1842,12550774950),(1843,37783396492984789082775574),(1844,11437274089915626496022),(1845,9187564038827596390553),(1846,102816283992203),(1847,842273747041968275),(1848,3210102802481504583694),(1849,9003096581040084066368),(1850,127005942538418),(1851,69823878640316744065187990),(1852,138553901154417),(1853,16175136993),(1854,123158188458017),(1855,15503679657),(1856,11437499272096421175318),(1857,1022419932166848682),(1858,1121521114201645228),(1859,810742502202212376),(1860,1107986675685204118),(1861,1004403333560213654),(1862,103366643785875),(1863,76473745663680668939780263),(1864,3039519),(1865,1139547611231748280),(1866,106115221528733),(1867,1008905284121591904),(1868,352295),(1869,102264782405655),(1870,12215058455),(1871,15975443353523980730400),(1872,139104395632733),(1873,1035926881885814886),(1874,126454038667288),(1875,16175136913),(1876,102266795671575),(1877,1112522711106011159),(1878,1396163716999208998),(1879,1139547611231264925),(1880,8264983604474263158880),(1881,9335160520411197169845),(1882,1445703312832987162),(1883,1441187618913443865),(1884,123617129618052973334986786),(1885,12618437700773613142038),(1886,9335151513211741110443),(1887,1558357079218643003),(1888,8412728729038312677529),(1889,1035911484024561697),(1890,12618662923086179336214),(1891,16980517072),(1892,1121529912375025817),(1893,190229135458363),(1894,113643491624268673533354039),(1895,1004403334365520010),(1896,6604326222345617539098),(1897,1121528813870252237),(1898,1080962878159519856),(1899,1392779),(1900,1360007),(1901,13651108582384124518455),(1902,1499271),(1903,1035927976699158551),(1904,136905506963637),(1905,1135030261601239129),(1906,1080987066072694873),(1907,106115489833113),(1908,64475265903537215234865257122017591328),(1909,188032729415747),(1910,100615112966208),(1911,15436914801),(1912,1121530462734835865),(1913,76473745663674070125183129),(1914,3689583028863454478346),(1915,8539466439748039542110470267093014),(1916,16174915754),(1917,1414163272302805007),(1918,105563586043937),(1919,1139536065151049873),(1920,1392679),(1921,864776896872423488),(1922,2213875024314650247182),(1923,1085495066498539680),(1924,4612231017211802427480),(1925,68917073752787109503303833),(1926,105563586494497),(1927,1085497267871031508),(1928,1085493969134469290),(1929,8412728729588270301396),(1930,128108541165738),(1931,1558298802887548957),(1932,837755299107913761),(1933,1035907086716248113),(1934,68915893003518413156712602),(1935,1139535513248047272),(1936,85771571437601),(1937,7859263322892843270280),(1938,106115489800337),(1939,9076892584330956996776),(1940,916151800548050767197394845712),(1941,106115221364881),(1942,1288082823701569558),(1943,157239759822880),(1944,8228076619823156764810),(1945,626472924587570515497180397720),(1946,105563317608481),(1947,85772108308513),(1948,517967838720778290),(1949,810742502202146832),(1950,1116976278525190177),(1951,1134990677303369817),(1952,1085497263374172312),(1953,1121502421430018193),(1954,940940819941210074808477777952),(1956,86447051377354467667796033),(1957,188570203848726),(1958,4243147501553120968726),(1959,138550948364315),(1960,106114483200145),(1961,1414163272303001629),(1962,73146838206245638688153714),(1963,135801967935574),(1964,4612208489316382900256),(1965,76473450484241495498391708),(1966,86447494099212237502341152),(1967,56523075042764573104979992),(1968,9076712416156807479430),(1969,1080947480969617497),(1970,837753100084912186),(1971,702645111263797276),(1972,139104395853997),(1973,871582331471090706600543387680),(1974,102816753819675),(1975,131956831895610),(1976,9150454359204419666040),(1977,8929093430319905046642),(1978,68917073752780512433537177),(1979,22951780374),(1981,76473561092630749182853276),(1982,136355549855864),(1983,9150593965844059193433),(1984,842273747645841542),(1985,12886179873),(1986,131956832206944),(1987,1035911485299933273),(1988,562990639311306781),(1989,1121528812863414441),(1990,34760196378635486537949206),(1991,6936818045460759527558),(1992,12282200097),(1993,102816619380883),(1994,76471679254499459742179356),(1995,55917283778202527154577440),(1996,1035933474257379361),(1997,7084207325725359611937),(1998,76471457997153916479946886),(1999,1035933474995576865),(2000,74962477695182193261224102),(2001,136355616964781),(2002,8486502164842085818465),(2003,65288783368158364753363089),(2004,3579082729848849309755),(2005,74051171000361621890990112),(2006,75264044999740253590266013),(2007,124807523049625),(2008,123158188490785),(2009,16980517065),(2011,12953550881),(2012,96723215973969593341706272),(2013,8966144543904526303386),(2014,102814874558598),(2015,8965964399369407144070),(2016,1022419930287661190),(2018,11806758473767282212896),(2020,1008906376451637281),(2021,1139544308938367149),(2023,16174940333),(2024,123708011552925),(2025,1139547611231568050),(2026,1121521664494346412),(2027,1288131758478589974),(2028,9335174020214560587957),(2029,4611978784842518364174),(2030,11806956639297712128032),(2031,1012665177679264893948108488729),(2034,1288061931168702478),(2035,10201784459),(2036,136905372786861),(2037,8929093428119875035250),(2038,133048558166049),(2039,4624936607492623158634518515122312),(2040,1558314197057159242),(2042,1094477526070108243),(2046,188572418850890),(2047,1589819052812451862),(2048,1121496924475957398),(2051,3210102802479558344718),(2052,34759827313132582266470426),(2054,157785422118938),(2055,125356406538382),(2056,3210102804680527839261),(2057,1032516350667832778240131571738),(2060,369335855334293518),(2061,1288077326546059289),(2062,1094497319091937461),(2063,16175169681),(2065,2312442301262406305528384630046738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b435f85d51c09 0xa5c17f82f70d72 0x22ac3c68d290756 0x22040288211040e) (w 0x1d0458a80f915d6 0x92c12088f90da6 0xd442fe873b126e 0x239c13882730472)) (q (w 0x23cc0a183730316 0x225c480883f0e26 0x2b402088228e27 0x181430381c303a6) (w 0x1a9446c825500b6 0x23947278e5902ca 0x10641f89010316 0x8ec2f3871f0f59))) (q (q (w 0x95402d8081015b 0x8ee72781650d4a 0x1bd404e88030082 0x1e3c38086e10fbe) (w 0x1bf439b83511216 0xa147f283730286 0x23432480511102 0x1060c58901107e)) (q (w 0x274401827f0475 0xd4402088ab075a 0x1bd439b87df0e82 0x2347f286fd1216) (w 0xdcc0c581430e26 0x1064808897107e 0x95402d80810ecd 0x27b40b283510a26)))) (q (q (q (w 0xc72040c6f50e6e 0xccc16c423b89ca 0x92464c8e0c84ab 0x7bc0f6839d0746) (w 0xe1c445428582d2 0x24047278adc863b 0x35dc2098e410bc2 0x5a41b1814114ea)) (q (w 0x15ea324c285063a 0x96c2168607060a 0x1a946c883ad0582 0x1bd43ef874102ca) (w 0x61444086fd1216 0x2a0c137808d0426 0x62c43186491c9e 0x5a441f83630282))) (q (q (w 0xc7448082491156 0x17f447c425b850a 0x1a72324c8f3050b 0x6f446c8a5109e2) (w 0x3fac1dc88ff1046 0x1441da88811faa 0xdac1b988ab107e 0x24743c7835106c6)) (q (w 0x1bf437f890b0e6e 0x70c34c469d91ce 0x6f402047138a8e 0x1c4c62b88ca8e3f) (w 0x8aa3b3c8e70932 0x1c24073830b03fa 0x1d8c4d0803f0dca 0x105424b82c715e6))))) (q (q (q (q (w 0x14440b188cb1cae 0x200c251883f0a26 0x11cc23d815d19d2 0x145c47388e510c6) (w 0x39e0468184807f 0x7f62a38b030ad5 0x181c2f18603007d 0x7f423c88f90bca)) (q (w 0x145c3528b8101ce 0x14444088e70ece 0x1bdc34d83490e3e 0x1f7439d87850da6) (w 0x1c7c5cc8351126e 0xb4201fc69b0692 0x3f741448565160e 0x11ec48b85171c9e))) (q (q (w 0x17f440186a511e6 0xeac473827f0c0e 0x8ae2a388ab0d36 0x8ac47c847914ad) (w 0x292a115c54711ce 0x9dc00f808f01f6 0x200c0c2818319da 0x1040db81bb1046)) (q (w 0xd2447288bb10c6 0xa24073822a8513 0x1d043ee83ab0446 0xd4439d89370da6) (w 0xfc455837506d6 0x1c143e9403f8d36 0x3d12115c5510f32 0x1cec49b898b0fba)))) (q (q (q (w 0x11a46ec428986a2 0xd8c1b9883f0456 0x220401f88d90512 0xfc46c851d00a2) (w 0x34c47f483428457 0x1a740f981ed1d2a 0x8ac47c805101ce 0x9944b983428513)) (q (w 0x1440f98e951a62 0x99434e87d284cb 0xa2413982710416 0x8ac47c80511102) (w 0x2a5436980e68457 0x2b2c1a883a10e76 0x20fc02083730772 0x8ae34d83490456))) (q (q (w 0xe840f682631b89 0x14402083b91596 0xa260f68d5684cb 0x364c41142c780a2) (w 0x22041da8ee705fe 0x3154411430b80a2 0x34a411683bb036a 0x9cc0fd830b071e)) (q (w 0x994163869d01ce 0x144440869b0692 0x147438a422b8456 0x9742bd426591f2) (w 0x1544352841d0617 0x88c58d851d0582 0x1f7413286010756 0x24dc3c2898b0e82)))))) (q (q (q (q (q (w 0xdd41b583510e76 0xfc46c822b1156 0x3a842a8422b90c6 0x3b1c118845f1a52) (w 0x9cc13882411ac6 0x9964c586d301ce 0x99420ac4e911b1 0x8ac48083510e76)) (q (w 0x3b1c7d980ba84cb 0x9941b188e70947 0x2202132c22b1202 0x3cc12a45659cea) (w 0xc1c47f88230cb6 0x274430b42558612 0xc6447f45e397d6 0xf418f80668bcb))) (q (q (w 0x40408688231102 0xbfc12a8564807b 0x1d041a983af0506 0x60c37e890b0e6e) (w 0x232c2fe88f3007a 0xd245348363141a 0x99447c822b1202 0x17f4479403d9156)) (q (w 0x1596132864884ab 0x1a76196866d05ed 0x220413982130ac9 0x1b960c28b51011a) (w 0x225a37bc3291ea9 0x5140a9883f00fe 0x17b43a7470991ce 0x114453a8d768e9f)))) (q (q (q (w 0x1c2412482711932 0x1c260a988971c46 0x208c44086f71a15 0x1bde07c8101021a) (w 0x225a3b1c9e704e1 0x1d8c11c824904ca 0x23e42a388d91fda 0x1c244798a750bfa)) (q (w 0x200c1da803c8ecf 0x2c4456c82ff0c1a 0x34a44408dcd136a 0x1bdc0fd820b0426) (w 0x99447c87670482 0x242c3c7822b1202 0x1bf439b835106c6 0x23647f688cb0dca))) (q (q (w 0x1c2412488970a8e 0x1cf435a403d8472 0x2e5c04e85d31006 0xd441b1803d04e6) (w 0x242c48087370f1e 0x1b9411588f90dfa 0x8e4124889704ca 0x3fb446587670e12)) (q (w 0x23fa01ec54711b2 0x135426e82ff0d2e 0x1e3c56c810d136a 0x242c401888111f2) (w 0x7ec1098599183e 0x1d8c073844d013a 0x1ae401e827104de 0x3fb446587670e12))))) (q (q (q (q (w 0x225a01ec54711b2 0xfe11c8249007e 0x276a115c03d0d75 0x19ac3cf4265811a) (w 0x30b444b460d8b0e 0x1b9601e82671b22 0x6d44a046f78612 0x116c2d182548e13)) (q (w 0x11a4401809d17b2 0x30e212ac45f007a 0x24a2d1c2130ce6 0x116a39ec2110426) (w 0x99201dc2730076 0xec30c4265807a 0x1d9e5658d288077 0x2bc2162c2c504dd))) (q (q (w 0xfbc12a8425094e 0x1344267855316b2 0x1bfc48589b90f1e 0xf413388e51176) (w 0x54c44b4255947e 0x2d440c3808d1506 0x23fc440810d04aa 0x19ac339860d147e)) (q (w 0x9562c3803d04ce 0xf413381530fa5 0x95612a822a894f 0x159611c81530ac9) (w 0x95401e826704e2 0x333c223860a8c1b 0x182c2b285de8c17 0x99c6fa88970c1a)))) (q (q (q (w 0x17f447c8a75007a 0x23fa2b2c25511e6 0x15943368edd0126 0x95601e82550456) (w 0x1e3c2688a3d0aa5 0x159637f890b1372 0x54c07c8a470ef9 0xf74046827f12fa)) (q (w 0x105c64484591006 0x99c1b5815d122e 0x24044658897007a 0x95446c83d518e2) (w 0x1df2305c8e7079e 0x57464483dd02a6 0xf5401e826711ce 0x22ac028825511b2))) (q (q (w 0x135446588970c16 0x2b32305c03d1746 0x2e8a306cceb0082 0x239c306479f807a) (w 0xf3c12a88d9007a 0x239c0ae879f18e2 0x95446c83d5079e 0x167c13a43cf8c16)) (q (w 0x54c3e4803f1c26 0x2364480803d04ce 0x54c01f460b84aa 0x8ac30584470bba) (w 0x2b1c480889704ce 0x236438f803d0ad6 0x35543b3422b84aa 0x240401e8267007e))))))) (q (q (q (q (q (q (w 0x1e7c38f83bb068a 0xf3c473822b160e 0x14412a88d911f2 0x9d2115c89702a6) (w 0x3f743a0890b01ce 0xd1601e82670426 0xf3e3a0890b1295 0xfc1a288810dee)) (q (w 0x8ac455836b02a6 0x236401e82671202 0x23fc44b88cb04aa 0xf3c1d5422b8f3e) (w 0x232c01e82670612 0xf3e6ff89b4868b 0x2ce4411810304ce 0x2eec44088cb11ce))) (q (q (w 0x182e01e825511b2 0x123c0ad80e101bd 0x2edc0af811f0506 0x1e3402186ed1382) (w 0x200c37f81150efa 0x23404e80e7013e 0x1394081830f0c16 0xd144558b391046)) (q (w 0x232c2c3826711ce 0x23645dd8881112e 0x21840a9803d04aa 0x743cf88ff112e) (w 0x277200ec03d0456 0xf435d8d770b3e 0x33c464c831c81cf 0x218407384190f1a)))) (q (q (q (w 0x992073c01d0492 0x1bdc4a187411216 0x2e8c35d88ff0b3e 0x32c480803d1196) (w 0x7407380771156 0x7412489a91102 0xf41338bcc803b 0x33bc1628d2880ef)) (q (w 0x1bdc3a0890b00ee 0xc747b989011156 0x326447f88811c46 0xf41248ba31776) (w 0x129a03bc01d1196 0xc241d587411216 0xd8c4408ba311fe 0x225c01e82671156))) (q (q (w 0x39e01e8bbb00ee 0xe3c69485bd1cf5 0x39c12a88d91fa2 0x2be4694422b803a) (w 0x8ac00e80770742 0xe440208aca84cb 0x99412082c4863b 0xf4073822b063a)) (q (w 0x176a073c077003a 0x276a115c6130b32 0x357c1d587411216 0x234440822b0bd6) (w 0x99c13782710426 0x24041b988cb007a 0xee4455883f112e 0x1dc47384a30082))))) (q (q (q (q (w 0xfa115c0e7003a 0x128c480822b0292 0x7401e826711ce 0x1dc44b825511b2) (w 0x2b201fc83f01ce 0x144c12b80690842 0x30bc3a089951666 0x1644c88ce8815b)) (q (w 0x95e120874e8457 0xf54261848b00d6 0x8ac60385690ace 0x236400e803d11ce) (w 0x8ae01f80e704aa 0x22041d5890d1241 0x2e8c47f8bbb0632 0x22ac251890106d6))) (q (q (w 0x1db4411822b037a 0x1dc44b80e7007e 0xf413388e7003a 0x3dd200ec25511b2) (w 0x5ac624403f8386 0x1754692845480ef 0x39ec30b80a11e2a 0x11e416d803d0076)) (q (w 0x17f447c825511b2 0x1052073c01d11e6 0x74479828504aa 0x39c666888082d7) (w 0x74324422b807a 0x7401e8b6284cb 0x20fc1bd82ea84cf 0x208c30b81b70bc2)))) (q (q (q (w 0x14445587dd124a 0x5ac48080e71102 0x23642b4826509aa 0x8ac47f803d04aa) (w 0x163408084d0858b 0x1b943a2891d0d02 0x99c58388230632 0x23fc162876f1196)) (q (w 0x95446c88e70456 0x144455801d11e6 0x5ac48080e71102 0x23cc142805909aa) (w 0x11e4132422b803a 0x8ae12a88d90456 0xdac41f8077112d 0x144455836306f6))) (q (q (w 0x5ac48080e71102 0x2364115814b1546 0x32342f2407784aa 0x239c3b685351046) (w 0x5ac48088ab0dca 0x39c44080510362 0x23641158aa3007a 0x96c711403d84aa)) (q (w 0x17b401e8041166e 0x39c44080510c2e 0x8ac0a5847902d6 0x1d9201ec25511b2) (w 0x1dc01e87430fbe 0x236423c8aa30a2e 0x8ac0b5890104aa 0x7600e88f3050a)))))) (q (q (q (q (q (w 0x275a01ec2491351 0x2282020cec502a6 0x19cc03bc4df13d2 0x102073c051113e) (w 0x221c33980e713e6 0x204c06b80f9007a 0x26a4125884f021e 0x9cc0468051138e)) (q (w 0x3477640e78426 0x102073c0e70016 0x84c139808d0202 0x14401e889f110e) (w 0x14444f867300ee 0xb241948d9c8083 0x104409852d04de 0x1440738213114a))) (q (q (w 0xd41198e068083 0x19cc028852d04de 0x84c66c85730426 0x20c2020c04101ce) (w 0x1046f240778292 0x32d400e40e78c02 0x8ae55d8af682d7 0x30b212ac53b0acd)) (q (w 0x15212dc36b17a6 0x3a9441042658426 0x1b545f68d1a84cf 0x72142c28b0e66) (w 0x146c4e742c59a32 0x67c40c42eb8a32 0x3d440a78e86863b 0x139c00e414f9e86)))) (q (q (q (w 0x10561c18e22868b 0x129e40c81031c39 0xab606c86290559 0xb32273cb7d0039) (w 0x11e456242cd8b0a 0x11e422c45e58a8e 0x18364ae81828c17 0x35a2314c9b10df9)) (q (w 0xd3a324c9b10a2e 0x26c2143c36d050e 0x3a440c4436d8a2e 0x1b9608681531db6) (w 0x72015c02b1551 0x289400e46f79fa6 0x1d9659d801c8e3f 0x1bfc3678f0105c5))) (q (q (w 0xed23b3c0511106 0x1d9c17f8c991ee2 0x17f447d47678492 0x104c72685128efb) (w 0x1e3653f8d771206 0x39ec46d82370c31 0x1e3453a88ef1926 0x2340c286fd13da)) (q (w 0x343be82711082 0x5540a0826f0b0e 0x236c2188804846f 0x6340c9818f104a) (w 0x1df642088eb0316 0x277a11bc155046e 0x2a54134878d88a2 0x1e7e67888eb14ee))))) (q (q (q (q (w 0x8bc26a813b1b91 0x220c10c8cdf1aaa 0x342c3826f0f3e 0x866466854711b6) (w 0x108c15f822302cd 0x58c28983ad0756 0x27b43a088ad02ca 0x1bf448587670dea)) (q (w 0x2d4426f84db09ae 0x271c4418cdf021a 0x23a445e821911ea 0x34c05c814110ce) (w 0x23343be80cf01b2 0x236c28f8cf106c6 0x59e0aa88410a8e 0x28a464c83871a75))) (q (q (w 0x33045ea84131206 0x2df4678801d092a 0x2d4437e89ed11d6 0x23d44e388cd1106) (w 0x21043be8167046e 0x50406980d902aa 0x7ec56082e482cf 0x1bfc0b386cf04de)) (q (w 0x27c0508b350f3a 0x3e4a10cc88304e2 0x27c050879d02ce 0x233210cc21904e2) (w 0x4d44124237821a 0x1b4c59a818b032a 0x34411b82e50e62 0x35541b082831a0a)))) (q (q (q (w 0x8bc0fd809d100a 0x9c4050879d02ce 0x9bc10388831dae 0x1df411b821881a3) (w 0xa8470a88830712 0x59c678836119de 0x2840f4413581a2 0xd7c70a8a951dae)) (q (w 0x2ed409a80d119de 0x325400e40d1826a 0x351c120828e826b 0x22b44098ee11946) (w 0x15cc44f84dd09be 0x86666f883082cf 0x39ac80786e91a8d 0x135476481671bca))) (q (q (w 0x137426f88ad1026 0x227c45288710432 0x11442ee41679142 0x3634374900e8433) (w 0x204c61d832d1cd6 0x135426e84df115a 0x403a11bc89f114a 0x12947458cf9011a)) (q (w 0x4043cc88130e0a 0x8dc572854f01f2 0x59c07388a91e06 0x228444f88a51062) (w 0x34fa073cf830a8e 0x33420b3ce431806 0x8de0c58be5168e 0x53a147c31d1025)))))))) (q (q (q (q (q (q (q (w 0x62c79b8deb0332 0x66c453414f8a92 0x3d2445442bf8ffe 0x129604485708847) (w 0x15c60cd81970fd5 0x3bda035c0f500d5 0x3fd455f46e98ade 0x246c3bc87d71c32)) (q (w 0xd3a3b3c01d0546 0x18c23cec15306d6 0x1cd232bcb6d0cae 0x15cc770479f8652) (w 0x1f264f083528f5b 0x72338c6710039 0xa6400e46698cd2 0xa7614e801c8533))) (q (q (w 0x7214fc29f0039 0x195400e46518ca2 0x18d631a801c8cab 0x7231bc6370039) (w 0x186c33245738ae6 0x1f4e4ac801c8ccb 0x72315c62b0039 0x193400e462f8c5e)) (q (w 0x194e329801c8c9b 0x127224dc49b0039 0x186c250449d8c36 0x19be337801c8943) (w 0x7233ac61b0ce9 0x193c00e42a38546 0xa9e153801c8c9f 0x72152c2a50039)))) (q (q (q (w 0x186c53a47038e06 0x200e30d8a488fff 0x72411c8ef0039 0x2b6c00e483f96c2) (w 0x218e5b4801c909f 0x72440cb710039 0x249c00e488b962e 0x20ae415801c912f)) (q (w 0x72452cc3b0039 0x186c61f48ab96f6 0x232e30d8c1c9177 0x340246cc9690039) (w 0x186c61948e58c36 0x23be4f2801c91cf 0x72479ce370039 0x186c71e48f99a7a))) (q (q (w 0x240630d8e4a91ff 0x7248bce5f0039 0x303c00e491b928e 0x249e6b7801c924b) (w 0x35124a3cbf10039 0x186c66449598c36 0x25a672e801c92bb 0x724c8ce930039)) (q (w 0x3aac00e49b198b2 0x275e628801c93a3 0x724edceb30039 0x274c00e42b18562) (w 0x192e325801c93a7 0x72311c6230039 0x2e3c00e49e1970e 0x10f621e801c93cb))))) (q (q (q (q (w 0x30da4d6c9ad0039 0x18cc00e49f38c36 0x283675e801c8c67 0x72330c61b0cc1) (w 0x186c66246318c62 0x28f630d8eea944b 0x722e4c5c90039 0x186c27e4a3f9d1e)) (q (w 0x122630d848889fb 0x72425c84b0039 0x3efc00e4a49995a 0x295e5c8801c9497) (w 0x7253acfbb0039 0x3f2c00e4a779d5e 0x2b0630d8c0c9577 0x72563cacf0039))) (q (q (w 0x184400e4acd9e4e 0x27e64fc801c8c23 0x724f1c9e30039 0x18e400e4acf9de6) (w 0x2b6e30d8b0e8c73 0x7256ec61b1a81 0x407400e4aeb9712 0x6e60dc801c95e3)) (q (w 0x162a501ca030039 0x22c00e458b8c36 0x2bce809801c8117 0x72094c1290039) (w 0x186c5ff407580ea 0x2bb630d8aec95ef 0x72429c8530039 0x186c17e49d993b2)))) (q (q (q (w 0x2c3e643801c85fb 0x7258bcdcb0039 0x112c00e4b339a6a 0x14ce299801c8897) (w 0x724aac9550039 0x305c00e44938926 0x2cde5d0801c966b 0x7259dcba50039)) (q (w 0x186c4614b619976 0x2da630d8e549187 0x725b6c61b1be5 0x353c00e4b719726) (w 0x2ba6574801c96f7 0x129a5becc5b0039 0x3b2400e44a78c36 0x39e073801c8c37))) (q (q (w 0x7232bc6570039 0x361c3fa401d8f5a 0x2e062a385668f5b 0x169a5c3c2510759) (w 0x1ae43ec8e430b02 0x2e3e4a788949713 0x105c59f8eef07b5 0x147c46d4b3f818a)) (q (w 0x153c6fd87989723 0x1acc2fa8dec9727 0x2b9a2fac1f70d6a 0x3bfc3f84b239646) (w 0x2e8620a88849733 0x20b45d2c39717e5 0x6b40d188710fe2 0x63441641a3835e)))))) (q (q (q (q (q (w 0x68c43b853b035b 0x2e6443b41a3901e 0x6be43d8193031e 0x67443b4b998346) (w 0x2e64416853b176b 0x2f367a88cf6976f 0x3f244388397076e 0x20b429d8bb70fe2)) (q (w 0x68e0c581a31732 0x3bfc7e48ba510e1 0x6bc4164b9990f6 0x6b440741af9732) (w 0x2ad435941ad835e 0x21c42a38b8d072e 0x6b40cc819710ee 0x62c43d81af101e))) (q (q (w 0x4c46b241ad8346 0x2e041db8547160e 0x6741cb880f10ee 0x62c43d8a85032a) (w 0x68e0d687f10346 0x1fc40d1818f1059 0x64c43b41a3835a 0x1fc42a382aa835b)) (q (w 0x64c0c7880f10ee 0x6be416887b031a 0x1fc20d6c1ad1059 0x62c0d6818f03c2) (w 0x7143f84ab5905a 0x7160d6882d031e 0x4b409881331fdd 0x2ad4583843f038a)))) (q (q (q (w 0x6340c7880f0fe2 0x62c43d81af035a 0x131c5594133905a 0x64443841ad87aa) (w 0x21c2099c82d0266 0x34bc5ee41af9f92 0x17447e488710766 0x71643d818b0266)) (q (w 0x34c21fc031108d 0x17447e4406f80de 0x3fbc0be484790e2 0x62c43d833517ba) (w 0x4b6098812d0266 0x21ec240c481016d 0x21c47e483d50316 0x2ad65838fc89567))) (q (q (w 0x2ace438887b1566 0x21c455980851569 0x4b2559c13310f6 0x4cc5598cf70106) (w 0x33dc423412d838a 0x714099887b0106 0x55c21f80ae908f 0x5f406982cf073e)) (q (w 0x1aac29a8a3102ee 0x4cc0d1818b10f6 0x49442383a51f92 0x1bc0ba4177838a) (w 0x62c19a8bdd015e 0x3f22037c1250266 0x62c057c87b0902 0x211c037887102ee))))) (q (q (q (q (w 0x211c057406f838a 0x62c037813701ea 0x3c92037c133025a 0x1bc438833517ba) (w 0x6ba037c133038a 0x174409940af97ba 0x2bc099412590f6 0x2be092806f0096)) (q (w 0x3f24438812b0765 0x1bc057818b024a 0x245e681388257 0x4ac0928fc910e2) (w 0xeca095c18b0266 0x21c4095818b025e 0x1bc09280af1f92 0xedc4a08bdc80df))) (q (q (w 0x496099818b015f 0x21c0ce8f0b10ed 0x49467b839302fa 0x1fc4099818b10f6) (w 0x21e0378a8500de 0x33da092c06f1509 0x2ed43f8412b9a62 0x1bc099887b1a42)) (q (w 0x14e401f412d810e 0x21c092812d176a 0x1bc3f8813310f6 0x5c409583b6810f) (w 0x21dc542818b1702 0x21c03787f1033a 0x4c405741258266 0x1bc0c58a85024a)))) (q (q (q (w 0x1e2a037c133010e 0x2d945a380879282 0x62c2a38fc910e2 0x1fc2037c06f0266) (w 0x15ac6748487032a 0x4cc0c5887b0ace 0x280a057c06f101e 0x151c05741258ae6)) (q (w 0x66443b40af8012 0x2be037880f015e 0x24095c1bb0efd 0x2d22096c87b0a8e) (w 0x3b2c484412f815e 0x3f6c3a0808d132a 0x5bc624886f025e 0x22142398ac30ad6))) (q (q (w 0x14ec67485390a6a 0x151c057887b0a2e 0x4be16888710012 0x28440468a831bbd) (w 0x1d044858e9d0306 0xb4443f827f1f72 0x2bc2578aa310e2 0x242a3812d0fe2)) (q (w 0x11cc0de856a825b 0x240968ce9025e 0x2e02096c54710f6 0x17f443f412f9a46) (w 0x4b2099c87d0263 0x6dc5518ce90ed6 0x52c099800910f6 0x4b209bc0090266))))))) (q (q (q (q (q (q (w 0x21ec09781b71746 0x4de2a381370012 0x52e3a187df0d41 0x6f47d68cc3025d) (w 0x3b0409741718a8e 0x21ec09681b70d32 0x19a44f4412d8a8e 0x6be2b980ca82ef)) (q (w 0xda0e2c66f18a5 0x23fa1d9c6130d12 0x269c7d8443f8736 0x10fc7b484790316) (w 0x7cc1c58958887f 0x151c1cd8fb08903 0x178a257c18b134e 0x1aea257c4af0bee))) (q (q (w 0x10fe21f84af038a 0x269c2fb901f12ad 0x27ac65e44af8316 0x12bc2a3818b0442) (w 0x3d6a110c1f5087e 0x1ad46e783430386 0x15842fb81ed03e6 0x337a1cac395134e)) (q (w 0x94417888d127e 0xb6c1ca443f85b6 0x8fc76b43958e5e 0x12be11e8dc4847f) (w 0x178e0fa8a891559 0xecc30b8c63006d 0xece2fb81f50f66 0x2232344c5f712e5)))) (q (q (q (w 0x1abc28b8ba90aa2 0x24744c5867d0c76 0x221c1d587450e8e 0x184c2d688990eb6) (w 0x2a5c2a8875c8d57 0x1d043a389371316 0x15440a4862c8eff 0x1dfc1d585591062)) (q (w 0x1dc0a4892c8c5b 0x15443cc86d5152e 0x2ea416d862d139a 0x3da422f86ab0a2e) (w 0x1a2424088ff06c6 0x8841ca83b30e5e 0x52616d81f50bee 0x28ba316cb6f0cf9))) (q (q (w 0x2a7c31d802502a6 0x3da422f86ab0292 0x1a2447f848106c6 0x17dc0fa82db0766) (w 0x18b20a4c3950442 0x16401b43b38612 0x194c52b4059962e 0x2e44240ca710aa2)) (q (w 0x1202316c45f1082 0x7d431683b31e06 0x16b41ca872f0442 0x71430b845f0c26) (w 0x2282240c1490bee 0x16b424088db0766 0xe5411085f70c26 0x3da448380368903))))) (q (q (q (q (w 0x5240fa8481162e 0x22645bb83b28903 0x120411085f70aaa 0x1a242aa88868d13) (w 0x52402c8481072a 0xeac22f898e8903 0x223402c875b0c2e 0x15561c585f7110e)) (q (w 0x24741a78ecd00ed 0x1e643c9862d0daa 0xe5428b85550aa2 0x18d4141845f0442) (w 0x9430985ad0972 0x1cbc30b84370a86 0x17dc3578c5d038a 0x524240863b03ea))) (q (q (w 0x1d745f4407785b6 0xa0c0128077139a 0x10dc2a184b90c6a 0x1cbc2aa81c50c2e) (w 0x31742fb86af0a2e 0xe540a484810c76 0x52402c82db0442 0x22040fa8f0e80b3)) (q (w 0x1660a480590bee 0x269423f8a9b18a5 0x13140a4892703ea 0x1641b186b50d62) (w 0x1ac42628bdf0bee 0x1cbc02c83630d6a 0x3e6446a40598bee 0x5261cc8cb880ef)))) (q (q (q (w 0x5a0e2ce2b12ad 0x3eda00bc859033a 0x363c4204221872e 0x2dcc4084395905e) (w 0x32f426a8395031a 0x2c640c584871ba2 0x1440d18d390a8e 0x3c3420a852b19a2)) (q (w 0xe566688517134a 0xe5440e818d1071 0x14ec1108e7c831b 0x62c4d3418d831a) (w 0x363c6844221943a 0x280419c832f1c2a 0x145c205852b082a 0x68c0c6818b009e))) (q (q (w 0x15741108a1d00a2 0x63c3fe404f8762 0xfa0d1c3e7134a 0x28740d183d3009e) (w 0x6341d885470a6e 0x12544f88ca6809f 0x25041c88e968347 0x62c0c983b9134e)) (q (w 0x3432110c18b1f2a 0x12dc24e43959bb6 0x196c1c88f3287cf 0x120631e88648817) (w 0x21dc44681031d01 0x12765e88d12890f 0x24653828b0fc9 0x1ccc24344b989aa)))))) (q (q (q (q (q (w 0x262c2a784a6890f 0x2ecc45045378eee 0x236a2a1c307092a 0x16fc401455592a2) (w 0x2ac4457455d87a2 0x14a44fa45f79412 0x1d243ee825a8c5b 0x15fc4ba8b3e84b7)) (q (w 0x160c2c083d907a6 0x38e2344c1f703e2 0x8e4209889102a6 0x942ed80c51c82) (w 0x1a24337867310f6 0x7dc0f885830afe 0x8e40a98cb28ce7 0x7dc06285db0826))) (q (q (w 0x1ac41b181f10afe 0x26dc28b85830b0a 0x304c3e545859122 0x15fc72085848d13) (w 0x19ac1aa45858b06 0x19bc7bf8f088d57 0xf4c2bf88e3167e 0x21b433988d307b2)) (q (w 0x23ac0fb81f503e2 0xf4e2c286ab1c02 0x28521eccedd0125 0xf4c0fb89d90552) (w 0x12540868e3e8553 0xaa646f82a88b0b 0x19ce18484dd123d 0x21ec145858510a9)))) (q (q (q (w 0x16940fd83dd12f2 0xf4c2c0857f0b4e 0x7dc0fa81f11122 0x39020f8c2a906aa) (w 0x7c60f885830afe 0x3e6c42c41f59dfe 0x1a0204bc957012e 0x15420fbc4cf137e)) (q (w 0x54c80642a98b42 0xc413943559226 0xc606b8cd30226 0x4440ef8d0513c1) (w 0x35c25086710062 0x4fc17682728063 0x2c04a8a8100a6 0x127c25e83d10e4a))) (q (q (w 0xc47f3809f01ae 0x5b40b48a9c8017 0x11c4009829905b2 0x734540852d0b9a) (w 0x7c41e88051145a 0x2c0938695012a 0x12ec25e872508ae 0x35c2508671093e)) (q (w 0xc42a38fe7013e 0x1e2005c0310832 0x2c246803100e6 0x27c279400b8062) (w 0xe424f83d107d6 0x2b32018c00b01ae 0x7a40f384a10ce2 0x2c01c803103d6))))) (q (q (q (q (w 0x1aea005c1f101ae 0x362408c40318cea 0x240a005c00b01ae 0x28244434039973e) (w 0x245445640738bee 0x4463348b7080f3 0x2042093c59d099d 0xd5443741698332)) (q (w 0xb6633889e882db 0xbb60f88d311a75 0x19f4340863d0071 0xf6e0f883da87a7) (w 0x26921f5c1f11345 0x7c40ae447183e2 0x12160f8848482bb 0x11fa246c1f10f6d))) (q (q (w 0x7c455c447f83e2 0x12860f88b06893f 0x4a00ac1f10029 0x7c4007401383e2) (w 0x12ee0f88c8c801f 0x312a25ec1f11921 0x7c448344f383e2 0x16060f88c268aff)) (q (w 0x330a2c1c1f119d5 0x7c429f458583e2 0x16760f887d88a7f 0x368a2d0c1f11671) (w 0x7c453845a583e2 0x17360f88d3a8b4f 0x38ba2fbc1f11cc1 0x7c473b46ab83e2)))) (q (q (q (w 0x192e0f8864a8ebb 0xaaa100c1f10401 0x7c42e842ab83e2 0x1dfe0f8896e8ba3) (w 0x338210bc1f1042d 0x7c45c247b383e2 0x1f660f88d8c8f6f 0x27ea3f2c1f11e39)) (q (w 0x7c453a47fd83e2 0x90e0f882429007 0x403a40ec1f119d1 0x7c4058483983e2) (w 0x211e0f88d0c8163 0x2ea432c1f11599 0x7c47ea40bb83e2 0x1fe0f8807e90f7))) (q (q (w 0x2b3a3b6c1f10ed9 0x7c4581489183e2 0x7060f881c091a7 0x11da46fc1f11af1) (w 0x7c4556447783e2 0x23ae0f88e4891c7 0x2bb2191c1f10645 0x7c45bc48ff83e2)) (q (w 0x10c60f88430920f 0x7f2135c1f104d5 0x7c45b041fd83e2 0x2660f880989213) (w 0x3c4a414c1f11051 0x7c44c4491583e2 0x24fe0f88daa924f 0x1c4a34cc1f10d31))))))))) (q (q (q (q (q (q (q (q (w 0x7c42da471383e2 0x5860f881608b6b 0x128a32bc1f10cad 0x7c401f44a383e2) (w 0x6b60f881ac807f 0x4ba095c1f10255 0x7c40b8412f83e2 0x7c60f8839482e3)) (q (w 0x29221cac1030951 0x243458a44a990c2 0x25660c8810d179e 0x4824b7c48f0ded) (w 0x25d6212811f18fa 0x2024bcc59f04dd 0xdce294815306e6 0x22c44c4c10d1eed))) (q (q (w 0xf041e18c78931f 0x1efc3bb89889347 0xf041e1828b0c4e 0x406c1a589109313) (w 0xeaa4d2c3071d6e 0x22cc0cf8b510696 0x256448888330eda 0xd2e44e89a5102a)) (q (w 0x22224d2c08d2031 0x39c44a5808d1506 0x1de438283c1077a 0x26de458810d0156) (w 0x20545b2898305d9 0x66444e87f71066 0x26dc0cf819d0326 0x1c245b282ec9307)))) (q (q (q (w 0x326471a850485db 0x388a282c6b90b7a 0x260c459407f80fe 0x39c445847098a8e) (w 0x2f247f4887a9307 0x1f2c1b184a2936f 0x14fc13c83b2937f 0x128c7d985ad06c6)) (q (w 0x22f21d9c5e90c26 0xd2c17f830917f2 0x1de43a487050e66 0x1c24458810d0156) (w 0x308448440ab913a 0x2624458434b8ae6 0x2766055834b1313 0x22241248c9900fd))) (q (q (w 0x2344c1407f93b2 0x27661e083bd1506 0x2ac26a8b2d1161 0x6444ec88890286) (w 0xef444e807f1066 0x2ae3bb898e80ff 0x388a4ecc98909cd 0x222473f89eb8d56)) (q (w 0x1fe384807f13b2 0x1c261e083bf1b71 0x27661e083bf1fe1 0x1e3c3e68b0b0aa5) (w 0xef426e84cd0ede 0x252c44449f18782 0xef4738808d1286 0x1c2444449fb8782))))) (q (q (q (q (w 0x17944594a119286 0x284404e87f7033a 0x3ab40fd89fb0316 0x1dc4382873313da) (w 0x22c40868f770ef2 0x39ec60889828fef 0x3c546e2808d013a 0xb6c1e083bd1506)) (q (w 0x1a524c1c24900fe 0x262433449fb8c9e 0xb6c78a4a118d2e 0x1edc4c4861a942b) (w 0x1fc5088a150482 0x260c44487f705fe 0x1ae45a149898b02 0x17544c385c318ca))) (q (q (w 0x185c30c84bb1b8a 0x367c4c44a159b3e 0x8e47c48832945b 0xeec78a88bf036a) (w 0xc2444e8ec70c32 0xb6c1df8a2d117a 0x22243fb82ff00fe 0x306445f4a2d9306)) (q (w 0x173450c83910bc2 0x358c4d28dda9463 0x6d44198a3114da 0x22741da83bb0316) (w 0xefc45e8fa30612 0x1fdc17f807f0782 0x22cc22f89831112 0x17144c449a588f2)))) (q (q (q (w 0x28b44d285811422 0x260c44487f705fe 0x22cc57f88b09307 0x20541de845f08f2) (w 0x2c3c28e87269313 0x174c34388b11166 0x371426a849f096e 0x367c50a86170c32)) (q (w 0x238c45f84bb1312 0xc3c18388bd113a 0xefc1de8983102a 0x33cc3fb807f05b6) (w 0xf041de8e3a80ff 0x12ee3c7817e896f 0x1fc45c85fd116d 0x326447585ce8d0f))) (q (q (w 0x92421e89db1ab2 0x173e2b9866f035e 0x263c3b889ed0e11 0x263c4f78cc08e4f) (w 0x336c0a083bf1162 0x1a1c2e786270506 0xf041e187bf05b6 0x2ac393888900fe)) (q (w 0x2ae07c869c80ff 0x1a1e03f882310e5 0x390a2f6c5ed0ab5 0x1c9e2f685df14f6) (w 0x17b43938c470f6d 0x2d3a3fbc07f10e6 0x22cc0d589d90a3a 0x2bf4045848308be)))))) (q (q (q (q (q (w 0x3e2c45f832d1052 0x6e444589f917f2 0x21cc33880510b72 0xefc154408b80fe) (w 0x310443241ab8782 0x147c45f88330896 0x21cc33885170a3a 0x67c0d541b980fe)) (q (w 0x21cc028889d0372 0x151c34341ab80fe 0x6ac241c8b30553 0x112441141ab88be) (w 0x6ac2de820f0b52 0x6ae03f88730ce2 0x83e4ec89ef096d 0x16e610782d91165))) (q (q (w 0x22fc10789e91165 0x22f40d588b11d8e 0x1fc43986710116 0x3a0c479408b8696) (w 0x1f0c18b82028357 0x1f342cb8bef0d02 0x12dc3ba876f0da2 0x141e183bd09ba)) (q (w 0x21cc028889d0792 0xefc7fe420380fe 0x2d1440a434b8782 0x1fc43984d509be) (w 0x6e41a58a428793 0x22f432683c90b8a 0xf1c1de85ad0406 0x1c0028851116a)))) (q (q (q (w 0x1a6c04588b7078a 0x6e6455882a8117 0x22cc458808b1ac5 0x1fc43988230a8e) (w 0x105c0a383da8117 0x1a7c3fb85a70bc2 0x1f7435d86510c9e 0x14741078995117a)) (q (w 0x19c415488b313b2 0x80e31d807f10e6 0x22f44dc83c91485 0x22cc4ec820f0f06) (w 0x22c45f82030552 0x214445a83c7077a 0x22c41e28007000a 0x1e7e083a2800b))) (q (q (w 0x17cc80085171829 0x193437b83c90016 0x22c415183c1077e 0x14444e819f15d2) (w 0x151c459807f10e6 0x2ac40a408b8d0e 0x22fc28e8a8d1962 0x151c459819f0116)) (q (w 0xefc1de88b10d0e 0xa8c028889d0782 0x21ca045c07f10e6 0x22c45e807f0b72) (w 0x20ca055c8bf1162 0x137403a8ae5071a 0xb6445988b11dba 0x22c45e807f10e6))))) (q (q (q (q (w 0x18fa055c0f90156 0xb6445988b109ba 0x22f405581290282 0xf041df83bd0116) (w 0x18fa045c07f10e6 0xefc1de84dd02a6 0x120c04588890782 0x31422782728117)) (q (w 0x26b41098d4d0c46 0x21cc2fe88b70ae6 0x22f400288b900fe 0x342a002c8b10116) (w 0x137c45e8815065a 0x3ddc26684b701f2 0x21cc1e083bd1162 0xda47a9408b80fe))) (q (q (w 0x3e2c166869c8157 0x135445e88150792 0x3ddc51e84b70202 0x1ffc4598d371162) (w 0x22dc2fe88b9000a 0x2222101c07f10e6 0xbdc17f87091b22 0x14444e819f0d72)) (q (w 0x83e03f88731166 0x22f439e80c313e1 0x83c35d866d1162 0x27b43dd86270506) (w 0x80c3bc87710e92 0x22740cf83c10786 0x22e400288b300a2 0x1fc43988b70bfa)))) (q (q (q (w 0x22245ab88be8187 0x22c41aa8dbb0a3a 0x17f445c80c301f2 0x67c1e083bf077a) (w 0x1fc4398051113a 0x143ff88b71166 0x80e6028f8e8187 0x189c3df87770115)) (q (w 0x141e083c30506 0x22a107c0c31166 0x271c07c86db0ef2 0x14444e819f041e) (w 0x1fc43982131166 0x13a445c408b8186 0x30e04588b70bfa 0x1db4351837b1065))) (q (q (w 0x139455188150a2e 0x1ddc3ee84cd09aa 0x18f44d187bf0fd2 0x151c45880c3117e) (w 0xf041de85fd1172 0x1fc4398051113a 0x22dc00288bd0116 0x1fc5dd8872800b)) (q (w 0x160458547000a 0x19b435d85470115 0x1603f8873000a 0x1fe46e84151141) (w 0x22bc347864d1159 0x1634248851b1ce6 0x133c2a787f907de 0x137c4de8ebb1622))))))) (q (q (q (q (q (q (w 0x24744dc878f113e 0x244c6f286ff1216 0x22e00288a702a6 0x162a061c3851541) (w 0x3a107c5c10656 0x83648b81ab041a 0xaa60c1890d0755 0xa8c0aa8fc113c1)) (q (w 0xe141c4820d0ce2 0x2252106c91b166a 0x19741ed434b86ae 0x9142fb81da877b) (w 0x98c3db4245849a 0x1732126cdc51596 0x15cc00e87630482 0x36cc36543bf935a))) (q (q (w 0x2bac5788d490e4a 0x3714432823913c6 0xed41b186b900a2 0x2bd40c143c190f6) (w 0xf1624d83da8787 0x2bc434a85c30e4a 0x1ae432882cf1796 0xf260c58d80878f)) (q (w 0x15c440981950fe9 0xf242a38e7c889f 0x9cc6c480968793 0x4fc09e80cd0a8e) (w 0x36043818697046a 0xcec0c581ed0d72 0x11dc05a40978792 0x62c608804b013a)))) (q (q (q (w 0xf2404b84fb0a02 0x160421a8e2c8097 0x13ec04e8477169a 0x3ebc53540978a06) (w 0x23f2066c1ed03de 0x3e144d58bf51e36 0x4f60738a271412 0x3e14004810d1621)) (q (w 0x4f4075817b0282 0x10e42ec80cd073e 0x2d3422f843b0afe 0x160404b821b082e) (w 0x1354281863b03b2 0x8bc1038209008a 0x92c34b86931322 0x9c46ed82731506))) (q (q (w 0x12c0f681ef0d72 0x2dea04bc9ad0676 0x7bc6bb8e23000e 0x2554652400783da) (w 0x3e1435c8de51ede 0x2372003c9ad000e 0x135431d86a70a9e 0x36542f087df0f1e)) (q (w 0x277c37e890b0e06 0xe845138b3d13ba 0xed401281b506c6 0x1ae400380511852) (w 0xcec02581ed03de 0x27c050808d135a 0x25c2268d9f08a2 0xd8c6a48f6e800f))))) (q (q (q (q (w 0x184411c85d30d62 0x28fc27d826f13ba 0x367c00385330c9a 0x1ae404b808d089a) (w 0x151c4d6833b0096 0x3e417d8e9c800f 0x174c13740978d72 0x28fc25f86af019b)) (q (w 0x1ae432685c9087a 0x4f654c833700a2 0x3dbc09fc1530785 0x9c20bdc26f0472) (w 0x3dbc09f82390432 0x5ec3818def0bf6 0xcdc02581ed1d3a 0x26b472883631532))) (q (q (w 0x1440038547027a 0x2a0c1c0892e827b 0x1c6c08e51027a 0x22ac308413d8a8e) (w 0x174c6aa417b8d72 0x1ae4299817b15aa 0x76451f826e83b3 0x24240bd8ad50ba6)) (q (w 0x1c2a38def097a 0x3daa0ecc6b90a66 0x8263a0878f0756 0x242c7b78e9d1225) (w 0x5cc0b780b70412 0x1ac43578363073a 0xcac6aa8d7f0ba6 0x1034207899105fe)))) (q (q (q (w 0x24240ec8507080e 0x13546f7817b097a 0x7bc35c85330c9a 0x151c003804b03da) (w 0x252c00440b7827a 0x5be48580251ede 0x37bc484804b1afe 0x184a0b9c0070a8e)) (q (w 0x8cc46c8173019a 0x6e2066c68d045a 0x398c47e41738d72 0x47c6cf83f90586) (w 0x146c28c845f0242 0x154c0818be1075e 0x237441388af0a9e 0x6e6002886b11da))) (q (q (w 0x22846168d7f1119 0x1c02581b90ff2 0x4f405b80250a8e 0x1fe444241b985fe) (w 0x1e3c0dc887703b3 0x12c06687410dd6 0x3362a384d5016e 0x24240b7878d1505)) (q (w 0x141c2f08407028e 0x37bc31d864f0d3e 0x8c44ee816e828f 0x51c34985c10b8a) (w 0x1fe43c787910fbe 0x33426a86b90a3a 0x51e02580070a8e 0x1ae42fe8ad711ad)))))) (q (q (q (q (q (w 0x1004510416f91aa 0x1704349864f0a0e 0x1ae40a3816f0373 0x51e0038547019a) (w 0x151c06686b90371 0x2b5c47e416f800e 0x5bc47b86b90bfa 0x33605b80cd028e)) (q (w 0x1ae415281131d11 0x33476e80070656 0x33419586b9140e 0x17f44d688f6819b) (w 0x29bc408414791fa 0x1e643a48c4d075e 0x26b4453416f8ff2 0x1f7c34f860702de))) (q (q (w 0x14743fc87910bfa 0x17f44d688d482df 0x5be0a3816f0373 0x8261b587151325) (w 0x14747b284df1026 0x51c0b781b9004a 0x22a470b889482df 0x51c0b78ee511ae)) (q (w 0x51c2d38d9e828f 0x1ae456f864f0c76 0x17f40d7881e828f 0x1c0c137416f9042) (w 0x51c0f68d7f0492 0x4f405b80cd188e 0x1e02580070a8e 0x1428d851916a5)))) (q (q (q (w 0x35dc2288a828097 0x3360d087e0816f 0x21fc47d8de31129 0x109a09ec8fd1152) (w 0x1fe41fa84d70c8e 0x242c3ef878f0aa2 0x51e002851d0dfa 0x3b520d0c64b11f9)) (q (w 0x6be36e86b10736 0x6e632b86550c61 0x292c1c2838910c9 0x3f3c7b142198d72) (w 0x2634463421b8bfa 0x3d8c22285ec846b 0x219411a85fd0436 0x13546e488a5000e))) (q (q (w 0x20e210dc5490d72 0xcee2f682fb88a2 0xe6e0f681f31bca 0x81612082050bd9) (w 0x30a21cec4df0aa5 0x8c402a439f837e 0x2a0a118c32b1b4a 0x100663f83c9811a)) (q (w 0x23f42ba8da90df5 0xb04216857a880f 0x36a442f840702ca 0x88c37e87df0dea) (w 0xba441e88fd15f6 0xe940c2890b0e82 0x1d04174840704ba 0x88e1d281851216))))) (q (q (q (q (w 0x18c13086c90565 0x1a94063801f0842 0x60c5ea851302ca 0x242c4ca86f50fbe) (w 0x1429487410e86 0x14a41e48222803f 0x2cea063c83d11fa 0x2e3c487425d8cde)) (q (w 0x24cc5ac42619152 0xb063d2867e8567 0xc1c07f8197135d 0x2c044a0892685d3) (w 0x2aa1e4c339036a 0x3b52055cf2d1336 0x2d02203c335065e 0x1572207c9c70d3a))) (q (q (w 0x13fc40e44278d72 0x153c4c58614885b 0xedc3428636886b 0xd541b18283091e) (w 0x104c2eb813f06a6 0x9c435f86bb0472 0x234c24c443982d6 0x22a4400812b08f6)) (q (w 0x10e2095c197032a 0x1bf439b8d391652 0x2254410812b1242 0x10e600682db1506) (w 0x10e44548307079d 0x2ca44108d390256 0x15fc0fe412b9506 0x4ae0958699025e)))) (q (q (q (w 0x10a1e7c42d0d31 0x232411d83950b2a 0x57c100804391f6 0x1614021442d832a) (w 0x1b3c4dc842d0ad2 0x34e40ca81870dfe 0x200409783cf1042 0x57c095808d013a)) (q (w 0x10c411887e8087 0x4ae1e7812e8087 0xf3e44a8b291bed 0x6dc0bb88230681) (w 0x6820bbc043037a 0x2dea0d0c36306d6 0xd06008800d02aa 0x18ec33f84d51229))) (q (q (w 0x124c48e88fb0d66 0x1bfc1b181a10a76 0xf3c490890f11fa 0xc1c1a088951652) (w 0x22a40bb882310fe 0x62c0db81bd1042 0x2252021c5470086 0x341b1836b1496)) (q (w 0x32a20bbc0511152 0x1a741ef88fb09c2 0x335c35e80d9139e 0x145c290852500c6) (w 0x42c07581b71446 0x108c4a989f51982 0x1b4c3bb87851226 0x238442f80b90c2a)))))))) (q (q (q (q (q (q (w 0x2ca452388f10d36 0x22a444a836b0086 0x4aa06cc00500a2 0x2c8c410812b836e) (w 0x10c06c866d11f6 0x74a06ccb291192 0xc541888741170e 0xd54410890b00d2)) (q (w 0x43c0c1813f0552 0x232424a80d901f2 0x2ca41b5804311c2 0x151c02888a9112a) (w 0x5547ce40d986ae 0x25da0d0c011001a 0x26e420f84cf09b2 0x40437f8d6906aa))) (q (q (w 0x225447084950846 0x152446480051042 0x684028804302be 0xfaa1a0c0d911fa) (w 0x36447e8341036e 0x20842e88d7281b3 0x14445480d9032e 0x1eec68940d98a8e)) (q (w 0xf3e2a385d08683 0x43442f8b290569 0xe046e3867e856b 0x5541f581791202) (w 0x1c144f687cd056a 0x34ac3bc87710ede 0x23ec20d8539092a 0x135428084a11192)))) (q (q (q (w 0x10c06c887f0172 0xf3c40081b701d6 0x5e42a3812e82f3 0x80447d4179836e) (w 0x21fc29d88fd0902 0x12540bc882101b2 0x33d215ac0431192 0x11b40ae814101e2)) (q (w 0x151c3828569178e 0x2e0426a8ca70ef2 0x4440088c9056a 0x5e469c88210086) (w 0x1ed2078c0d910fe 0x11ec46982b58a8e 0x1354657808d0a8e 0xbc61788b28879f))) (q (q (w 0xbc40d185170569 0x13541e781971152 0x36443f80f11a72 0x78402181791042) (w 0x2eba078c8c901e2 0x2e0a0d1c8951652 0x68c0f0c4011216 0x62c0de88a9060e)) (q (w 0x36443f8d3901e2 0x23240bc88210086 0x3662c987188087 0x19e420a8d911151) (w 0x1b943b08621112a 0x1f1c22e808d01b2 0xf741f885470eaa 0x23f429185270826))))) (q (q (q (q (w 0x27d46608ca709a6 0x20f447084950c5a 0x26e437e87bb13da 0x60c48587410dfe) (w 0x232400280431bae 0x23ec569889481b3 0x7d447e839f0132 0x374c0c788a91002)) (q (w 0x20f406c818b0aea 0x43446440998086 0x3bc447d40998132 0x40431d89011042) (w 0x232424a83ff133a 0x375c41e88fd0a52 0x21fc02888a90aea 0x59206cc0430132))) (q (q (w 0x2e3c0d280a38146 0x7d440083570696 0x4043a486f91042 0x27d41ff885d0f0e) (w 0x1444548575107a 0x2345fd40f1892a 0xbcc139863b0506 0x14c0f782071ef6)) (q (w 0xd6423980ef0276 0x23fc6ad8563122a 0x22545c78a470ffe 0x22a42ba883d001a) (w 0x3c428b854700a2 0x10c6eb809910fe 0x40441081f501f2 0x26443f835701b2)))) (q (q (q (w 0x29640348ef481df 0x2e3c09f8287034a 0x46c1ab834b09ea 0x11ec3bd8801038e) (w 0xfc42b185670e1a 0x330465384d309aa 0x1cdc4f689b90e82 0x60c37e86ff1216)) (q (w 0x145c291852701de 0x1524470849501e2 0x22a42ba8dd7107a 0x10c04c887f00a2) (w 0x232400280d90a8e 0x1b1a06cc8230133 0xadc1bb874114be 0x256459582a91216))) (q (q (w 0x21fc6e3810d12c2 0x2e408880d901df 0x375c41e88e110be 0x159c0c580990086) (w 0x27ec48a40d99152 0xaa417f8dc70cd2 0x159c0c5887f021a 0x3646d488231152)) (q (w 0x159c40081c31152 0x10c6eb88c90556 0x3ba06cc5470132 0x22a40c788e110be) (w 0xaac40087131046 0x36428088c90a8e 0x10c6eb883d0172 0x7c09e40d98132)))))) (q (q (q (q (w 0x36a441180c70446 0x375c41e885f11fa 0xa077cf831152 0x36428b80ef02d6) (w 0x2643b280430132 0x3c60ae856a81df 0x11ec5548289080d 0x131c35d866f13fa)) (q (w 0x364006856b01e2 0x26407780510386 0x2cb41ee811681b3 0x63c218880081e3) (w 0x36426a84a101e2 0x3bc02881c310fe 0x10c6eb883d1192 0x16541ca40d98a8e))) (q (q (w 0x23ec078c23b01df 0x23240b588f10eca 0x1bfc4dc86cf0a8e 0x2084028887f1bba) (w 0x9841838d90822f 0x22a46eb882310fe 0x4f604c82d88237 0x377448587410235)) (q (w 0x151c410813d10fe 0x20f406c8dd3022e 0x16ca021c0430132 0x1a0428d85190576) (w 0x1ebc1a78b590cfe 0x217c478834b1192 0x24743a0893711f6 0xeac3a3898b0e8a)))) (q (q (q (w 0x67c33882f705fe 0x1446b80511152 0xbdc1ac824f138e 0x43c0218671054a) (w 0x23bc2cc899081b3 0xa9434e4117947e 0x5dc6d4411b821e 0x4f602888a911fa)) (q (w 0xa940088f31081d 0x34087804311ae 0x6bc28b8faa82bb 0x23242f882ff0d6a) (w 0x235c02888a9033e 0xd8c09e88fb0086 0xd64194811b01b2 0xd5c5c7413d82ba))) (q (q (w 0x14408d80d9027a 0x3b940808ae481b3 0x20f441088d71192 0x12a08dc0d90086) (w 0x2afc3d8868107e6 0x247447088fb0632 0x1e3c3fc854f0dfe 0x67c464901b1216)) (w 0x27b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139103657795805),(2,67),(3,136904164319346),(4,14564114486),(5,1728663),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,8264798949741574537249),(14,136904701288562),(15,6510963001634144262794235944845327),(18,1491030),(19,9150287690829002579996),(21,306291020687183735636516129900061768417417),(23,69521204522110359302250644),(24,1117019166324736115),(25,106115490029721),(26,135255434215559),(27,139104932995288),(28,1135043460572610649),(29,1085489569947107470),(30,15503679671),(31,8302034746649475555481),(32,15503646784),(33,131956496031856),(34,1523798),(35,45199106531676837930013731261190864902),(36,936836693692129415),(37,307044495029306098179413442612),(38,8486398574354611904646),(39,9335047882586253582369),(40,1581239),(42,1121499123901980838),(44,139104395567159),(46,86447346691911527884062752),(50,777456570030584208179836887080),(51,1040432681274515590),(53,4462657536922256616090412386558096),(54,71637046103369999774236808),(55,100065826226209),(56,842273747243294867),(57,1135012671697158205),(58,6936818045460558168178),(59,1035951072483262497),(60,86447346552299937019469846),(61,8744666513181148037259),(63,1008909129190473792),(64,1032469800271733304554181312529),(67,58337386221991189621710902),(68,12483526683),(69,569510450089573041767528472598),(73,8486502173637977514081),(74,1187979),(75,1004403883114692631),(76,1080987615492989040),(77,842259452384034902),(81,5760432126539998129641394700165135),(82,1288131751700594714),(84,5821668117791996939387748397580320),(85,3578961116714380795926),(86,2535578526832950921779806254399514),(87,12214255649),(88,1121498023584948377),(91,15168430267),(93,1139543210903273660),(94,29233222134314316329596799643072931738253458063370),(96,130307631538349),(97,842272646657949843),(98,124258371403944),(99,623994322248793442985896575002),(100,282270278373146871828672757766),(101,138554573078715),(102,11806208973589243469849),(104,136351992594552),(106,9187564038826791084185),(108,72542301374340292921917466),(110,1108001519159402643),(113,963203791195364248659031146513),(114,3568255355679117545971117879083974603999223814),(115,1004408280489803840),(119,93696215596118193891368985),(120,103374595103368679958962201),(123,534854175943384603354314457224),(130,14351864157160289263626),(136,1139547609688113266),(138,12215058583),(139,76473745650139080242290802),(141,72542301387851091804028954),(145,11342561415),(146,1099005317638496370),(147,29319698144469983294922774),(148,842273745968218226),(149,123709957578905),(150,1117016414861107254),(151,1013431976445870237),(152,131953609990198),(153,131956831862838),(154,842266599142613106),(155,123707273224246),(158,41210935929921450920000381307370815513),(159,270248416054083606),(163,506387850568303558014847514298878165155872),(164,1139547609687826589),(165,1445724207648178236),(167,1121502420288675873),(173,12483526811),(176,9187491980683266064544),(179,1139535512845320360),(180,837753100084658209),(182,56221765596258941899374614),(183,9298239979874721611800),(184,136904298733725),(185,1099002568859394162),(189,9335174021864029364338),(191,1585329197751664657),(192,29319845686869884164816910),(198,1139532211961094177),(208,1139513522344140947),(209,594267438150850183109682659350),(210,11806208973588706598929),(211,1117015865373171770),(212,4612122915974116999197),(213,623996740100563315673284296818),(214,8154420248466060157078),(216,16175046861),(220,1117019715275235442),(224,15100747921),(226,123157450194977),(229,554660008826799254484510949512),(231,37222846517228018069547797502592417930),(232,1324114368224616454),(233,3689583026114675408906),(235,23757373539),(236,106394770104808981389557792),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,6899474132472839987232),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(248,128105185640590),(250,139103321661585),(251,36573843362474465589395478),(252,1117025213705937063),(254,1013431426153185422),(256,1121520017105748125),(257,6936818045460960985222),(258,16175063213),(260,309520072839514953374958575648),(262,6899906535768206827634),(263,76171514154702476680700019),(266,15503540359),(267,842272097908883612),(268,67404514350050245184897138),(269,69521462699940354349342809),(272,76472823101250817437605921),(277,8892267460974940217373),(280,1121515067021910185),(282,1035951069798907993),(283,1008901434487865377),(285,12618117929805699014681),(287,1417355),(289,842272097640358027),(290,74355837817346209843830930),(291,846779545692635279),(294,8486371572550540263584),(298,9335065933273478987933),(299,16175128749),(301,71952822241183772580715340377056829472),(302,127003996086386),(303,1414190210337841178),(306,1121523313359126711),(307,131956831617048),(309,136905372713165),(316,139104395952245),(317,7870367244415686452791706793541649),(318,47690942709109146198103639400783224854),(320,277328793864097631546246447120),(322,15975398314778928021559),(324,15436529837),(327,1008911879848075288),(328,11289920813158069854226),(329,11289920815357093109778),(332,100617462112370),(334,102816485367922),(335,99517816004722),(337,102816619585650),(338,100617327632498),(339,102816350888050),(340,2398346976348357214230),(342,1112523810350194843),(343,76473745609628124609700009),(344,1139547609687883890),(345,10588976087196683132960),(346,123709823385745),(348,1121523313090437255),(351,1035933477075992609),(352,1400686012351053880),(354,127006881923186),(355,15436619949),(357,1187883),(358,134702188298408),(360,1116998272919207993),(364,15100993650),(366,11843327642267988451354),(372,4612203968122623287321),(373,14315123814493904764994),(374,12953297049),(375,1035951069798907937),(381,122609171071144),(382,9334894774494520754291),(389,33853944681719847845167138),(390,11437526317883373985814),(398,1008889883777048600),(401,1035951623581581447),(402,76472048338016765945921697),(403,139104395993248),(413,1085490117823799464),(416,15385107038258298576951),(418,126039593055921988656660539),(419,11806461196059701379097),(421,131953677172794),(426,369335855334293526),(438,1032518461565267794112427778074),(439,26106183779),(441,15385147539864928100369),(442,37781330205425513064038426),(458,11437526309087280939033),(461,1035950522728030272),(462,12986944724889504055321),(463,136902150922385),(468,7708172341677995295244046005919795),(472,123155772473377),(473,76473450128400489617219616),(478,1121531011081502901),(479,136904701632626),(480,5050889511132072871928850079506464),(481,2213875024315052933142),(482,950371684984184946),(483,75264524606069073904050290),(484,1121502420624679059),(485,554655172754509353296666787872),(486,14794739153262386675778),(489,931007081019835621766788350008),(491,86447494099214436525146126),(492,1035949972367810657),(493,14228750536),(497,1441187618644951069),(499,14564352115),(501,139103321718937),(511,414376247842521110),(512,1288132303604080672),(513,4243165515949818462230),(514,69520577260728968090386566),(515,8855306451825036828784),(516,503638508511097501600358499547805483597858),(517,626472924587480426461934297240),(520,128102769434758),(522,16980123835),(531,76171514154724469329436787),(532,14966825133),(535,124807925784691),(537,15168282794),(538,334868258183208656722465986525190942883866),(542,1139547610426032242),(543,8264979100322597650487),(544,1121523315305357481),(545,124528251687765581784162329),(549,1139531664151781490),(551,105563317993505),(561,37783175050991111476871190),(563,117269494288329120636485649),(565,1013416031648391321),(568,139103322218696),(571,14228791441),(575,132506252378321),(576,37783396492984790827851801),(578,1040430481446068370),(579,8782838011740538888822141059792921),(580,8523413677836462268531),(582,126458938425544),(585,1139527816330846322),(588,123709823656081),(589,117112149532786),(590,7505108121847589904702478704140343),(591,136904298930380),(592,123709622419609),(593,16980517052),(594,86445059110982305872093198),(595,846818692325426692412100239415),(596,1040434880566239346),(597,139102986379445),(599,1035930730847641768),(600,25942769225122153660669548427196984680334556897306),(601,16617236399593237087901235419493253126),(604,65590940846898252867747862),(605,1855545175393894417),(606,139104395927756),(607,75264709168096400438132888),(608,1135043461982658740),(627,15503966322),(630,37222846517228019213326997614924824720),(631,1107989424464371878),(633,1139543212446982356),(635,309521584070553912365539393562),(638,9076635854963142369395),(642,132506655121577),(644,74961702850853658038632600),(661,704545),(662,15503655095),(665,9335174032858675486834),(667,8701708363047590773108937513689120),(671,139103053611165),(672,5111721881337825933207185560600721),(673,846818693801166213358981406745),(678,1585335794821431376),(682,1135043460572577885),(683,127005942538393),(684,792349332072929274772731658272),(685,15839346861),(687,14832787611),(688,139104932995265),(690,710644683172109104193011449878),(697,15504007282),(701,33853944681719847509622818),(704,136903761952921),(705,8302034751047790559389),(711,12802585385937098203191),(712,12027750053606685204486),(717,139101174431925),(718,98968060395688),(720,139103321989273),(721,1040434330541932691),(722,8892344075504718643412),(723,16174973137),(730,9187523506430144848025),(731,13282160193960348811304),(739,12617998514),(741,1080992019110232232),(742,12081004712),(743,1080990916712775794),(753,1139547611097481389),(754,16175079584),(755,1639371844329504812),(761,3579082729849386254368),(762,9335137989766931775669),(764,1121528812595183789),(765,1135039063399170220),(767,26106265702),(773,1085491220154237070),(774,58334913813285427608764438),(775,37783175050976268069896206),(778,8681480432176133911903036615426074),(781,1121515066619011186),(786,1666395641519726642),(788,710654055224984257309463470106),(789,134705409581170),(791,135804921208946),(793,1017936124017287282),(794,1108019662846050418),(796,1017936123883069554),(800,4612122911575667638294),(801,132506990665871),(804,69291141014670969945474053788135538710),(806,139104933027954),(807,136905641074802),(808,136905640812658),(809,139104664330354),(810,139104664068210),(816,1139547058120007795),(817,138548934877277),(818,1135041810500321395),(819,106114483200033),(820,16712130674),(824,16577388658),(825,36574175444400187866800160),(826,1117028512710443123),(833,1135039062660710443),(836,299610809352780439751368302624),(839,62476231120297846563851675032787419202),(853,106115557187752),(859,609122116667910466135189225504),(862,14351864145614343323654),(864,14499438098204019736582),(865,19948530483311984024567814),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,1359887),(870,15089887040847405711394),(871,3449143),(873,3514655),(874,3547451),(875,4612172457770182328380),(877,238055407747094),(879,1135030261869674529),(880,3481873),(884,8539466438836770384869218417262614),(886,3449113),(887,3514649),(888,3547417),(890,3416349),(891,1139547609016713330),(892,3547421),(893,37782916774041236187332622),(898,3547423),(899,14499591230488700059682),(901,74355800923858063028699251),(903,26576027750),(904,1116992773347090489),(905,123709823656089),(906,37783101264017565484982304),(907,3350823),(909,2398342468350481932302),(910,131956428562528),(911,1108009767442727026),(912,3689727158897085054986),(913,3186995),(914,14564352146),(915,1085478573153091754),(916,122059750949009),(917,3383607),(919,139104395567261),(921,3547447),(922,122607896027305),(923,3416379),(927,1080990364205138054),(932,3547457),(933,3187043),(934,1139547609419407541),(935,132506654711978),(936,14647165200672710262850),(937,3579064712150798041117),(938,14942313105852063088706),(939,15052993570294320398402),(940,3252579),(941,9150449853955188408377),(942,8523238036351483216022),(945,15168430250),(946,16711925874),(947,463044887513605116125365338137),(948,824242854582894678),(949,136905372737737),(950,1085491220153868441),(951,3383639),(953,34760196396650438494257174),(955,3514711),(958,136349911810081),(959,67404514350056843261575318),(960,2842911),(962,3514715),(965,819754099772031030),(970,1589839395187032124),(971,1135039062660849834),(973,1085459878837821574),(974,1414199006833631282),(975,122607828803737),(980,76473745573595479300038825),(982,9150449851753615007760),(983,1117024664016519257),(984,436896997308579865),(985,810742502202245275),(988,1139531664017686696),(989,3416435),(990,3449203),(996,1400651923061030938),(997,11806461178467179749408),(1000,36574286124867380446691360),(1001,842271545871089778),(1004,8228076619823291138216),(1005,227051298832398),(1007,3416445),(1010,7121285484550198460570),(1012,3383667),(1014,13023964301730452537376),(1015,8265010634319237218400),(1020,1585335794821431328),(1022,1139543211104665800),(1023,15436898419),(1025,846779545558401138),(1030,684627416971264024),(1038,123709890822301),(1041,14899667058),(1044,75264709154589447095156904),(1052,12080971918),(1055,1139547610761887858),(1059,98967590600846),(1061,1108009763550158962),(1063,842273746773524594),(1065,343045503511839755041592806000172019695630),(1066,98967590600790),(1068,1008886590141939808),(1069,15436857483),(1070,414376247842521102),(1072,1892487),(1073,1121511768218574962),(1074,1107984475923742834),(1076,15532703502249109282872),(1078,1135006073687965820),(1082,1384583),(1085,136902151184556),(1088,1139540463198052466),(1096,9335174009766783688818),(1099,127558852591730),(1106,1121515066753458290),(1117,5111783788616877406275515687633011),(1121,24831221861),(1122,15838306347),(1125,74355800919345115539062899),(1135,12953542816),(1137,139104932995276),(1138,842273196212314227),(1139,1139547057717354611),(1141,98967590600871),(1143,1139547610090455154),(1148,76171477328791963172225138),(1151,1139534415346737267),(1154,126453434687504),(1155,8228090130621636223126),(1157,3383583),(1159,292766964819116057),(1160,1396163716999209010),(1161,157234122457110),(1162,1013431976714764500),(1163,842274297670066290),(1164,2398328957551801221134),(1165,846779546565165170),(1166,3449209),(1167,36574175444400737622622240),(1169,123157785346075),(1170,842274297670320242),(1171,869298643206906003),(1172,3247018815222586720270),(1173,36574286124865180886564896),(1174,9150404801458388541468),(1176,126456320278555),(1177,2892063),(1178,139103321989277),(1179,3383611),(1180,8855473062466563088465),(1181,6936818046562217599110),(1182,594245071879327059109264850984),(1183,1117025214578221198),(1184,106114214789273),(1185,12550717582),(1186,1004403884255551623),(1187,9335160511062328361074),(1188,1080949679992873053),(1189,1288077326143643680),(1190,10551974507158836830263),(1191,8855301932278463569979),(1192,1135043453593067613),(1193,157234122457102),(1194,74353550105781809829077006),(1195,123158188392481),(1196,3210026235240592629789),(1197,1013431975237787790),(1198,9298280536463375671411),(1199,11437526296992653131814),(1200,1288077325875019805),(1201,136904701657257),(1202,15839223947),(1203,1288082823433101326),(1204,1098993770350174322),(1205,139104596893867),(1206,2629947),(1207,1139547606868705363),(1208,139104396050640),(1209,136905372827879),(1210,209530010150096005081521412084636491548285924710367238),(1212,135805190037674),(1213,139104396001482),(1214,2398346971950310670350),(1215,851266649557827642),(1216,309521584070576447957808676896),(1218,1139513522008596634),(1219,130304208887976),(1221,3514721),(1226,3383643),(1227,1139516820744831129),(1228,2842939),(1229,2580767),(1230,563013730599182365),(1231,309521584070576447957741568032),(1232,2804242887868810346502),(1235,139101174341792),(1236,15503646890),(1237,29319845722916825407553568),(1240,1121511768487010418),(1241,2810167),(1242,2066283055127843782678),(1243,1121531563320598721),(1244,3449175),(1245,1292580927314640918),(1246,3247018808625516986390),(1247,96723400707105666021908512),(1248,3209985700644520198170),(1249,100065961238662),(1250,34760196374128038619848726),(1251,127005875388566),(1252,1117015865104736310),(1253,8892321535513731235894),(1254,9150593972441799458873),(1255,14315123807345938333762),(1256,1112491370192781335),(1257,1139547609419415666),(1258,106115422945453),(1259,846779546565189746),(1262,1532070),(1263,15839346875),(1265,1121515067424546930),(1266,1032516348269517351832473010202),(1267,124259780608143),(1268,2015457),(1269,12953542824),(1270,3416411),(1273,6936818044912748806259),(1274,1558308699163516954),(1275,1135030815182258288),(1277,9187586552977241342066),(1279,869297543762387097),(1280,66801121396443998319747208),(1281,1099002568859426930),(1282,127005875323022),(1285,8486340029205837258813),(1286,9335151502214275883122),(1287,15906218150),(1289,123155772080155),(1291,1532043),(1292,1117025214578606248),(1293,12282306702),(1294,105563586428961),(1295,846779544484634758),(1296,136904701427881),(1297,1107986125795041427),(1298,1139543209829310579),(1299,138553498763357),(1300,13557538989),(1301,1135039063399211180),(1303,35063091911807356153290778),(1305,37783211921949166198521888),(1306,284754017539487811691310432278),(1307,3039543),(1308,139104395804859),(1309,131956831649820),(1312,102816753819802),(1314,130304678666394),(1315,571983612040409045366091284506),(1316,846779544820039794),(1317,6936818045460960821362),(1318,319503),(1319,13872496542212319518776),(1320,13872496542762679066649),(1321,37222278560237887437003879249375002760),(1322,455612715245090992391564951686),(1324,11806461178465904492561),(1325,135797337145398),(1326,828762947891413043),(1328,390660774542806199975480254115423709274138),(1329,1121515066753458342),(1330,4990044759108075033841701747089430),(1331,85766269313052),(1332,19647258443765338347929626),(1334,9298028310144627318940),(1337,309521584070553912365539541018),(1339,1139547606533513330),(1340,124257431937180),(1341,12282314921),(1342,37783396443450690739896345),(1343,139104396001450),(1345,1532046),(1347,139104597450972),(1349,16712130787),(1351,9187518983037966016681),(1352,139104060407989),(1353,1040442577953046670),(1354,12684992654),(1355,11585073225236054728730),(1356,1121528813333258409),(1357,1085497268072218825),(1359,139104597278893),(1361,132506252443864),(1362,1693481561116835896),(1363,75264709168092000109895850),(1365,1396207697464320022),(1367,1108018014988288201),(1371,12987016787981905567776),(1373,1139513522344271986),(1374,76171514222288359344644211),(1376,9335169526510873321587),(1378,1085491220154286240),(1379,842273747041992818),(1380,132506252296390),(1381,12953493664),(1384,869297544030929050),(1385,4612231017208178204701),(1388,12987016787981636993041),(1389,76472675504797274000932979),(1390,4543720310856012624776460537094176),(1391,1121531563521802409),(1392,1135039057291722886),(1393,1292586425544015904),(1394,53332219764758),(1395,1288077324331466777),(1396,124257364795506),(1397,1121523863517569138),(1399,414371851607998486),(1400,1004418178309595250),(1401,1032516348269517351830325272602),(1403,6899902032168378056819),(1404,139104396042409),(1406,136905372786896),(1410,1121530463204991160),(1412,16174940265),(1414,113647919311233919278915609),(1415,9187586558474799693938),(1416,3579064711049474424854),(1417,3579064711049474424846),(1418,1288061931168702486),(1419,1139547609687761010),(1420,85772108693537),(1421,1558314197057093658),(1422,122059750596747),(1423,3579082729849385910298),(1424,1562812850090295378),(1425,4464630027625762603033),(1426,16980394189),(1427,14564352155),(1428,131953878499355),(1429,2066283061724913549334),(1430,3247018808627060539418),(1431,842273745968119942),(1432,851283145185796182),(1433,1139513520599122034),(1435,9076815998398346969202),(1441,1035949974046195912),(1443,106114483224733),(1445,1121528813870096557),(1448,1288077325875019802),(1450,9298023790046486437952),(1451,139104396001467),(1452,12987052816778924843040),(1453,134702725243034),(1454,1121530463808970968),(1455,1035949974046179403),(1457,126458737066189),(1458,106115020071065),(1459,1080992019110232231),(1460,12618689922695858905176),(1461,190221686227003),(1462,9076635854411373011059),(1466,1013431976244936864),(1469,842257801975742578),(1470,1121530463204868210),(1471,1121502422638174368),(1472,123709823844512),(1475,11806208974138261200928),(1476,69823694141348060060778662),(1477,1022573837773095336522956595222),(1478,1013431975707648145),(1480,1117015860944019485),(1481,351604291002770912147912523802),(1482,18943527341844850648433164718503567378),(1483,127008761438374),(1485,1950094376806318112),(1486,1540340479806816278),(1488,869297544634531894),(1489,16711999710),(1491,4612231017209721741341),(1493,114860719424487788795879453),(1494,12214263831),(1496,1139544860908806301),(1500,42041297796418856933272514776873041942),(1501,15503966391),(1502,33853944717761840547381292),(1503,58337017233056073467568161),(1504,916178996508921049908308009042),(1505,7626953570371634206016490371997718),(1506,4381495706021261461097490666356870),(1515,139104395952309),(1516,1360017),(1517,4280162592940008030282),(1521,139101174235293),(1523,1103484725190959258),(1524,554652147266809534891753209882),(1529,106115489833105),(1530,37783211944482009621430304),(1531,4464548965583463874585),(1532,1121528813870317752),(1534,36574286124867380379582496),(1536,3579082725447983906838),(1540,139100771688602),(1541,1085493969201578154),(1544,123156644888609),(1549,1139544862318362829),(1551,1085494519024713895),(1552,16175087821),(1553,37783175050991663111733270),(1554,136904701657289),(1557,136905372278929),(1558,11806479192865622130720),(1559,11806479192865622065184),(1560,1139547610493149365),(1562,12953542829),(1566,9187482970185811812533),(1568,1139543211641249949),(1569,139102986281117),(1570,12550774926),(1572,12617998490),(1574,37782510927659966658904096),(1575,126457394577523),(1583,9335174032858675585177),(1584,1035949974650224842),(1587,55314960956459177848225816),(1588,7545972555182002948031948809470034),(1589,7017998475369454239003046335037446),(1590,562995037089275929),(1591,15503679623),(1593,12617998363),(1594,4888360325289257679575957035491350),(1595,8265010640915501613200),(1597,138554572243047),(1599,1288077325875019790),(1600,1139516820946133137),(1601,517249969341432039186687935647780430217282),(1602,9335174020214291865753),(1605,136905372598473),(1607,10588976090494949449784),(1611,2332729673507802039258933757231136),(1612,15503540393),(1613,16980222122),(1614,12987052816778589241376),(1615,16174940365),(1616,4243192538101029683222),(1617,1121523315305160857),(1618,138554573111420),(1619,1540294300385599510),(1620,1540294300385599558),(1621,309521584070535900715876286496),(1623,4243147501551308972046),(1624,3394592767815082098710),(1627,9335174032858675609781),(1628,1139547609687883957),(1631,2066283061724913541134),(1632,1558308698827866138),(1635,139),(1637,12987642818567015628832),(1638,16711925943),(1640,123155772538913),(1642,6973711533054597242934),(1645,12550815898),(1647,436897548205482013),(1649,11806479223652350337056),(1650,1392785),(1651,9150422813657874776121),(1654,11806208973589042167833),(1655,102816485294234),(1656,103366643761299),(1657,1974477),(1659,869296444452053046),(1660,157232310493198),(1661,139100771688604),(1662,1085489569544609990),(1663,41377211416037469320923458104017076246),(1665,9335061411529963667552),(1667,1765467133854670854),(1668,837768498281513018),(1669,127005942538390),(1671,1135039063399309484),(1672,1139547061072363632),(1673,13651113095329600725047),(1674,1540340481685913687),(1675,11409399883),(1677,11437499272096421175334),(1678,73752740142237981417857107),(1682,128108541304966),(1683,1080990366487117992),(1685,1540279456911474743),(1686,8265006121920630620221),(1687,106114214731921),(1688,106114483200153),(1689,190221686292539),(1691,16175087789),(1692,10200997911),(1695,12617998509),(1697,1108012517094113351),(1701,102816283992218),(1704,1000285777286429109445917474850),(1705,102816753819818),(1706,12416532649),(1707,126456052424872),(1709,16980394157),(1710,102815948292238),(1712,1008908581582118970),(1713,16980517096),(1715,1135007168165814326),(1716,414376249654509590),(1717,136354877866097),(1718,76170628670472686065156252),(1720,51989713904173907562283144),(1721,1080969473349779489),(1722,12550873269),(1723,15168258235),(1725,138553297805468),(1726,9298172445125053251740),(1728,136902151053472),(1729,72846082666519258004062241),(1730,4611978784842518364182),(1733,9076626847211648532614),(1735,4464630030378232930359),(1736,1441254689458290720),(1738,75264709168105197135134887),(1739,1103504516803125429),(1740,111830250545370408717606967),(1741,1392655),(1743,136905372598441),(1746,1121523865061089449),(1747,139104597450940),(1750,1117015865776078881),(1751,1851531),(1752,139104060145757),(1754,122059750981777),(1755,15101149329),(1757,4243165515952637394966),(1758,9150422813659485626426),(1759,9150404799260976144438),(1760,123155503849561),(1761,1117015863091470423),(1762,126456052400296),(1763,9150666030035837517881),(1764,136354475475033),(1770,1933451),(1771,131951865233435),(1773,15637749902),(1775,102266795638811),(1776,9076843042536300937305),(1778,131956831944768),(1779,896308694488260742),(1780,16443203765),(1781,123155504037921),(1783,123159866613912),(1784,1417358),(1788,1085493969268900022),(1790,8356976741354039034996823241195585),(1793,206716307021912),(1796,549708248927772503640134795290),(1797,98417700552850),(1799,1139544861244358813),(1800,4464634546622243987481),(1801,1135039062660710570),(1805,12618581815962226065430),(1807,1134973634403524694),(1808,1532049),(1809,1540283),(1810,85772310077578),(1811,1417382),(1812,128103306305670),(1816,1558308698827866171),(1817,76473560930495114746503316),(1820,34759827380688225944551450),(1824,15839543483),(1825,124806650757288),(1826,9150666051479267631272),(1827,1067467474185052302),(1830,1116978477884440669),(1832,136902151209129),(1833,914334090999971996),(1836,12987016787981905428497),(1837,12953518113),(1842,12550774950),(1843,37783396492984789082775574),(1844,11437274089915626496022),(1846,102816283992203),(1847,842273747041968275),(1852,138553901154417),(1853,16175136993),(1854,123158188458017),(1855,15503679657),(1856,11437499272096421175318),(1857,1022419932166848682),(1858,1121521114201645228),(1859,810742502202212376),(1861,1004403333560213654),(1862,103366643785875),(1864,3039519),(1867,1008905284121591904),(1868,352295),(1869,102264782405655),(1870,12215058455),(1871,15975443353523980730400),(1873,1035926881885814886),(1875,16175136913),(1876,102266795671575),(1878,1396163716999208998),(1880,8264983604474263158880),(1882,1445703312832987162),(1884,123617129618052973334986786),(1885,12618437700773613142038),(1887,1558357079218643003),(1889,1035911484024561697),(1891,16980517072),(1894,113643491624268673533354039),(1895,1004403334365520010),(1896,6604326222345617539098),(1897,1121528813870252237),(1898,1080962878159519856),(1900,1360007),(1902,1499271),(1903,1035927976699158551),(1905,1135030261601239129),(1906,1080987066072694873),(1908,64475265903537215234865257122017591328),(1915,8539466439748039542110470267093014),(1916,16174915754),(1917,1414163272302805007),(1918,105563586043937),(1922,2213875024314650247182),(1923,1085495066498539680),(1924,4612231017211802427480),(1926,105563586494497),(1928,1085493969134469290),(1930,128108541165738),(1931,1558298802887548957),(1932,837755299107913761),(1933,1035907086716248113),(1935,1139535513248047272),(1936,85771571437601),(1937,7859263322892843270280),(1938,106115489800337),(1940,916151800548050767197394845712),(1941,106115221364881),(1943,157239759822880),(1944,8228076619823156764810),(1945,626472924587570515497180397720),(1946,105563317608481),(1948,517967838720778290),(1949,810742502202146832),(1950,1116976278525190177),(1951,1134990677303369817),(1952,1085497263374172312),(1957,188570203848726),(1958,4243147501553120968726),(1959,138550948364315),(1960,106114483200145),(1963,135801967935574),(1964,4612208489316382900256),(1966,86447494099212237502341152),(1967,56523075042764573104979992),(1968,9076712416156807479430),(1970,837753100084912186),(1971,702645111263797276),(1974,102816753819675),(1975,131956831895610),(1982,136355549855864),(1984,842273747645841542),(1985,12886179873),(1986,131956832206944),(1987,1035911485299933273),(1989,1121528812863414441),(1990,34760196378635486537949206),(1992,12282200097),(1995,55917283778202527154577440),(1996,1035933474257379361),(1999,1035933474995576865),(2000,74962477695182193261224102),(2001,136355616964781),(2002,8486502164842085818465),(2003,65288783368158364753363089),(2004,3579082729848849309755),(2007,124807523049625),(2008,123158188490785),(2009,16980517065),(2011,12953550881),(2014,102814874558598),(2016,1022419930287661190),(2018,11806758473767282212896),(2027,1288131758478589974),(2028,9335174020214560587957),(2030,11806956639297712128032),(2031,1012665177679264893948108488729),(2034,1288061931168702478),(2035,10201784459),(2047,1589819052812451862),(2051,3210102802479558344718),(2052,34759827313132582266470426),(2056,3210102804680527839261),(2060,369335855334293518),(2061,1288077326546059289),(2063,16175169681),(2065,2312442301262406305528384630046738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c742811705f1 0x4f437b8b1711de 0x23f40d0889519da 0x1e3c2a787f90a2e) (w 0x3b9480d890b0e82 0x364410811b1192 0xa9433888a9033e 0x35e02188d700a2)) (q (w 0xd3c695828312dd 0x2ec41b184d5112a 0x23f432682b10222 0x1cdc28b89490a3a) (w 0x36637f89b90dfa 0x8742478d690d8d 0xeac1d786f7056e 0x2704454824f0506))) (q (q (w 0xbfc19c8ed51d5a 0x217c29989d318be 0x1b3c334810d11c2 0x2d4448587410dfe) (w 0x179c0f18146822f 0x320c3aa87ab0f8e 0x45c47e8b1b083a 0x135477284db09ae)) (q (w 0x1e3c06c854f1802 0x1bf448589ed0fbe 0x43446b88e116a2 0x36600286771192) (w 0x22a441083c91079 0x3640cf81990326 0x21fc02188d70172 0x6d41dd40b981ae)))) (q (q (q (w 0x2e43d78cdf107a 0x35c43f804311ae 0xaec02541179192 0x1e3c33f854f0ff2) (w 0x1bfc48583ef123a 0x2d445968b111382 0x3c94400411b821a 0xcd4493811b033a)) (q (w 0x23ec470811705fe 0x2e43d78cdf107a 0x35c43f804311ae 0x67c08d41179192) (w 0x21fc47088a91b8e 0xc3c08d413d91f6 0x4f408b88210332 0x232405c88fb0f5e))) (q (q (w 0x21fc02188d711c2 0xfdc02540b981ae 0x1a042a787f90576 0x242c48e878f0cfe) (w 0x60c5888b2b0dfe 0x51e00286c8822f 0xf320aec0050ea1 0x143aa416b800a)) (q (w 0x5e600289ce82ef 0x1af20cec0050ead 0x1436041a1800a 0x78e0028c82835f) (w 0x1a3a10ec005192d 0x145de4223800a 0x416002810484c3 0x12ca064c0050191))))) (q (q (q (q (w 0x1405e4287800a 0xaae0028466817b 0x12c215bc0050d85 0x1453042f1800a) (w 0x39600280e485f3 0xbaa071c00501c5 0x144ba42eb800a 0x8361068ac6800b)) (q (w 0x22a2063cdd7018d 0xd240224357833e 0x26e04d804486b3 0x2c3a1bbcb310089) (w 0x19ac41443c98cd2 0xf3e4758b88879b 0x24521efc66b136d 0x19c459b43f38a8e))) (q (q (w 0xf2e66883ca881f 0x2872211c4a71181 0x2d42216c9571b06 0x1fc2218c10d1376) (w 0x10e643f88771cb2 0xa3421dc1a102f1 0x1c92146c2e1149e 0x2294431832101ba)) (q (w 0x814003886d01bb 0x329a233c66d1046 0x1bfc4dc85471dc6 0x34c0cb8b2f1eba) (w 0x288c17b882701f2 0x22bc0068011052e 0x4646787d900a2 0x36bc04f8a050ffd)))) (q (q (q (w 0xa5e233824b8496 0x4414b8edd1b15 0x1cd410284670cda 0xc84195886c852f) (w 0x83214bc205052e 0x1447c184678492 0x2a54046885288db 0x6ac239c3630282)) (q (w 0x9241ad8cdb041a 0x226c151867100a2 0x1d417b41ab85fe 0x1d61518671122e) (w 0x8640808ae51085 0xcb419588271e7e 0x3b7446783490356 0x19c44f488dd1046))) (q (q (w 0x2bc451483a28357 0x2c7378f610432 0xbdc03a82070492 0x208c0d58925122e) (w 0x11b4151867100a2 0x289c0a284028357 0xc245e144039086 0x1a5421383bc88db)) (q (w 0x109e33585810666 0x2f62241ccfd1685 0xbfc52e44a78426 0x1cdc3a083ab069e) (w 0x12c60c286fd1216 0x68a16ec2dd0759 0x112259c30701fe 0x225414584b79382)))))) (q (q (q (q (q (w 0x1b4c05244cd9652 0x2ca444a8a970e76 0x13d6047810489d3 0x18402d80471001) (w 0x1b640e982cb0002 0xd4c42f88e10e0e 0x1bf438087370dc2 0xa2c18283a7014a)) (q (w 0xd9c1b284b31652 0x1a92000c89509d2 0xa1a023c37104be 0x154c1fc80190a36) (w 0x262c090811f0a9e 0x2cac02f87310dde 0x3fc0cc8cbf05c2 0x640a8800480b7))) (q (q (w 0x60c4b3854f0aa6 0x1bbc369898b0242 0x2c7a002c0ff0332 0xa4c0a8851b0c3e) (w 0x1b9c39181a102d6 0x2fc25a80e90dc6 0x48408f83fd0036 0x32200cc2bb0332)) (q (w 0x8428d83f7051a 0x259c2a7855302a2 0x1bc448587990306 0xb8c15d80190dd6) (w 0x1f543988a510d02 0x66407f805b000a 0x244c1a5401989e2 0x6e0cc86eb1216)))) (q (q (q (w 0x24f2010c1530695 0x964112851b0a32 0x1d043c783af0a9e 0xaa41fc890b0586) (w 0x47c0108b110306 0x13c40cc801b0242 0xd0a00dc0511152 0xeec56586190466)) (q (w 0x2d1c4a08bbe8043 0x17e2a48deb0316 0x1861c9838f1e75 0x255c02fc05f1e41) (w 0x67c44340a58a92 0x8960cf88ae817f 0x1ee4255865f1c65 0x3d47cf820b11d6))) (q (q (w 0x9cc77e8c431e6a 0x96623e8357013a 0x27d2143ce430189 0x2caa146c3511332) (w 0x242c0c140ff81fe 0x3fe18780fe8527 0xaee54b896d0f95 0x1cec4af8e9906a5)) (q (w 0x1f2468d42c38e62 0x7ec16f42cb8472 0x8e41da826f05fe 0x1cec54b835306c6) (w 0x226a16fc28b0e62 0xb8e28b851d17ae 0xd0e1cc853f0be9 0xada1d3c96b1351))))) (q (q (q (q (w 0xcac54742b780c6 0x1ea2107c20f055e 0x54c44342af8462 0xb4c164863487ef) (w 0xa2c28e8a7287f3 0xe5c408882702a6 0x12ae7db83630702 0x3c12013cad3004d)) (q (w 0x9cc11c808d02a6 0xe043f9836304de 0x18603083bb045a 0x1fba116c3811c45) (w 0x2746f844b59ea2 0x235c0c9883c89e3 0x13fe26a867e8327 0x3e0078013002d))) (q (q (w 0x2372009c0bf1119 0x11dc22c4017844a 0x89679e88ac817f 0x20fa291c19b0f59) (w 0xf7411d45338bde 0x15760018aa28a73 0x100a2b5c28b05c9 0x100e41388cf0202)) (q (w 0x206423484f10fd5 0x104c2b780c489e3 0x205c24a850f0c42 0x15443c787e9132a) (w 0x145c0c685719032 0x193427881ed0cb6 0xa3a0c6c63b1b92 0x20222bac18b134e)))) (q (q (q (w 0x20642b8851f1886 0x193427881ed0cb6 0x6342ba863b1b92 0x37220c6c8191e7e) (w 0x63477284d5006e 0x252a0c6c8191e7e 0x15d668987c10e0a 0x31cc1ff457f902e)) (q (w 0x12542bf8f651d3a 0x16164078819102e 0x15fc0c58d81051d 0x5147b3457f9b92) (w 0x161474e838d07fe 0x15fc7b28415051e 0x3724157880f1032 0x15fe40b849509aa))) (q (q (w 0x3d941c6824913e5 0x147c2a588090aea 0x203c40b88190afe 0x3a1c26a8dc9055e) (w 0x18ec326865b031a 0x63640c8f3f1b92 0x1e3c7728ab7075d 0x1e1c4ca80370e92)) (q (w 0xbfc40c8f3f1a66 0x372435c818d0d2a 0xabe409828f09aa 0x1440a78e9d07fd) (w 0x20646e482af02a6 0xcf41d38e868aeb 0x17f411a82491aa6 0xdc7b28ee5082a))))))) (q (q (q (q (q (q (w 0x1a5440c8f3f0aea 0x1ae46e4818d15be 0xe9e40b849509aa 0x2b7c7ec8a9f1d0d) (w 0x145c1d3457f8d72 0x206479f818d0afe 0xee21d3c4d51b92 0x2b7c0c5828f1e3e)) (q (w 0x16162bf8a030d72 0x59c520855f1361 0x283c358455f9406 0xaa437b836305ce) (w 0xabc0a9848f0996 0x204428b82ff102e 0x3a142c28adf0abe 0x3cfc2bf83a71406))) (q (q (w 0x1ae40c686951032 0x14440984d51b92 0x2cac14186f6855f 0x3a742ba8153091e) (w 0x157c408851705fe 0x1ae434a8adf0afe 0x3cfc0c683a70b0a 0x203c26a8dc91032)) (q (w 0x3e430a418d855e 0x34cc1b58d690f0a 0x3e02157c6b902a6 0x72c3f542e7942e) (w 0xebc66580a708be 0x1e1c4ca87490f1e 0x50442e8511011a 0xbfc1908e871a96)))) (q (q (q (w 0x1a4434a8adf1c52 0x204c14788190d72 0x72e76e82e700a2 0x3a1c1218f5f1a95) (w 0xcac5b380548487 0x90c1078f8b1b4a 0x20246cb866507a2 0xb9c0e5863b133a)) (q (w 0xa3c40982af1eca 0x372426a80511dba 0x63440c851d0d36 0xcf20e5c817092a) (w 0x2b7c5208e87186a 0x372426a86b90d2a 0x291430b8ee48487 0x15c4743845f09e2))) (q (q (w 0x5041218be70c76 0x5144048d691eca 0x147440b849507fe 0x72c74e818d1032) (w 0xd8c17f8a32855f 0x30ac2e284ed1bc2 0xe9e0f68dc90d72 0x17ec4b28e21039d)) (q (w 0xf5431d8813074e 0x2f9c33284c50992 0x5040a288090486 0x35a47b2869b07fe) (w 0x12540c6851d1d3a 0x7b40e58819102e 0xe0472841cf855e 0x51440482af039e))))) (q (q (q (q (w 0x37246b483ff1eca 0x12540c688190a3a 0x72e0e58e9d102e 0x72c0e7c14f051d) (w 0x86a0e5c8191b92 0x37240e58819077e 0x11c30282608487 0x107439b87df03c6)) (q (w 0x252c57786410dfa 0x135c40d8e9d02a6 0x203c28e881709b6 0x63440c8dc10486) (w 0x15cc10d41e38396 0x3db41ff421b95d2 0x26c4328848f0d2a 0x169c2fc42438d72))) (q (q (w 0x193c0b782af9b92 0x90c432833d0d2a 0x78c7b2821b1d3a 0x63434d88190a3a) (w 0x372400386b909aa 0x90c4328c350396 0x147426a86b91d3a 0x3d9410d8dc9000e)) (q (w 0x20640c681cb03c6 0x5be40c8dc9039e 0x1ae41908d970d29 0x72e0e78818831b) (w 0x636022818d0049 0x114604809b19f5 0x37ac6c084b4839f 0x19342af41e399a2)))) (q (q (q (w 0x215458b821b93a6 0x940228231114a 0xeac08e81828487 0xdec57987430dfa) (w 0x1ae476e82191ece 0x504028889f0a56 0x8c445288551a96 0x3cfc02280250546)) (q (w 0x137c26a8dc90486 0x86c088424382de 0x36043338e968223 0x9476e81ce8437) (w 0x11443ff80c4839f 0x5647128a950b46 0x9411e8e6d06b6 0x26c02288551a96))) (q (q (w 0x215476e82e71a96 0x94022818d0462 0x5bc6e484d509be 0x2af461083da831b) (w 0x8d43ff85fd1dca 0x1d3461e8a630426 0xdee6e484d50d72 0xc5461680cd0a61)) (q (w 0x57467686cd0f12 0x242c20f8741033a 0x4041aa89131ad2 0x1d045c3813e819b) (w 0x244c066890b06ce 0x234442b88a11cfa 0x1eec24e40cd8202 0x244c5f486fd05fe)))))) (q (q (q (q (q (w 0xa2c0a988c10d72 0x62c0f1415d90ee 0x1354066805102ba 0x125426c84e31b92) (w 0x634460816f0202 0x24ec50f8d0a82bb 0xdc46b85fd046a 0x13546e482311a06)) (q (w 0x3ac451383fe806f 0xdc1738d4b0282 0xdec76e8e7d1d2e 0x372426a80510462) (w 0x23040b78101092a 0xde0c6815d111a 0x8c635c8d75196d 0x31b441b83851c45))) (q (q (w 0x372426a823111ba 0x2234460816f092a 0x63401b887702ba 0xe241bf83ca8463) (w 0xdee11e89f306c6 0x2a0a1d3c1e11181 0xc1c1d343cb889a 0x223401b887702de)) (q (w 0x32a1d3c18d02ba 0x10544ae8a990ffe 0xdec74b83a71142 0x5744468dc90462) (w 0x86a01bc037031a 0x62c73e8cd116fe 0x6340ae888d006e 0xb2468e40379b92)))) (q (q (q (w 0x278c32880cd0d2a 0x15620aec8c10d72 0x6364e98a7705fe 0x23746168b950f39) (w 0x3346768497031a 0x234416d80511142 0x1ae40ae8865049e 0x1d0437e8737000e)) (q (w 0x230408089131216 0xefc14440cd911a 0x22340ae8865019a 0x90c46084e309b2) (w 0x1c35c84d502de 0x3342066c0371b92 0x21940668e7d0cce 0x135435c888d02ba))) (q (q (w 0x13642718dc9000e 0x5bc01b82431182 0x19446ba8694819b 0x13546e480cd0d72) (w 0x279437e415d806e 0x5045138d2d15ce 0x1441518ac7041a 0x63646e88c10d72)) (q (w 0x37242fe83bf0469 0x27ec157420d806e 0x44411e818d067a 0x5bc12180cd09aa) (w 0x574432820d1dca 0xdc6e480070d72 0x50417f8ed0841b 0xdfc56889d506b6))))) (q (q (q (q (w 0x8f40c68877041a 0x5bc35c815d10ca 0x33408882431182 0x13546e48037000e) (w 0x278c3338864819b 0x1c0668e7d19a2 0x135435c8dc9006e 0x252c7488d98806f)) (q (w 0x29045ad8694819b 0x164c79c415d8d72 0x37a4553416f8862 0xda0c6c6b90492) (w 0x5dc3d040378a8e 0x26c1c68202841b 0x14743e8421b808a 0x369a118c8cf1c3e))) (q (q (w 0x2fdc3e883630c76 0x3b7410d88350a3e 0xc6448f88c90462 0x23344608051113e) (w 0xa0c31d86248437 0x155442089851762 0x3e3403c81410a2e 0x1c1457387bb0ee6)) (q (w 0x2da43bc87710202 0xdc10d805111b6 0x1dcc28b8bb88463 0x1bc405e4235892a) (w 0x8d2121c7490e0a 0xabe02082a38632 0xa8c045c08b110d 0x37f2157c051055e)))) (q (q (q (w 0x2714733876f08be 0xb2618c8037194e 0xb221bfc36b1955 0xb2601b8319123e) (w 0xabc16480410115 0x185a157c051006e 0x1ffc4bd85e9088a 0x8c408082ae874f)) (q (w 0x185a157c0370436 0xa8a1e5c5e90796 0x2d5c6f242a3806e 0x14415180410ffe) (w 0xabc11880370436 0xb2461188ae8547 0xdc10d80510546 0xdc10d81010462))) (q (q (w 0x54412187788547 0x4045918319099e 0x215c46888a1092a 0x86c02882310546) (w 0xb4402d421b806e 0x22644c284150506 0x15545a889130282 0x337c3b987051082)) (q (w 0x220c5b481030ef2 0x9401b88e910ce 0x8d4012405b8436 0x9401b87110592) (w 0x2e8443742319d3a 0x2c8c3b981530a3a 0x3a74012830f05a2 0xa8e1fb8b228487)))))))) (q (q (q (q (q (q (q (w 0x15e40b688490031 0x2c8c0fb850d02a6 0x5b624a87731f1a 0x21c44518f8d0031) (w 0x23b400c41f7909a 0x3e34733888510d6 0x5b41a481f7082a 0xdc74e82310486)) (q (w 0x16e02d821b004a 0x1bac38280bd00fd 0x2e2c3bc888d0e82 0x108c240815302a2) (w 0x2c8c7088e9d061e 0x234446d8877092a 0x9401b805b10ae 0xe443c5405b8436))) (q (q (w 0x121a0b6ca250946 0x386c733877900fe 0x40402880af061e 0x66446d8e7d032e) (w 0x16e01b805b0a56 0x1fe203fc38d1495 0x3f7c08f41f78fda 0x1b9c1a780e906ce)) (q (w 0x1c8c0b5819d0522 0xbac2488497084a 0xfbc2678ced0a9e 0x1bb44dc87410f1e) (w 0x242c3d88b110e6e 0x1e40a986fd0dfe 0x219c47482db1132 0x4045728051115a)))) (q (q (q (w 0x2c31d896880f3 0x2544094836317ea 0x1fc7e08a4b1206 0x210403c8ae91dba) (w 0x1e6466810115ca 0x14402081010115 0x40400d40e9808a 0x1e643a483468037)) (q (w 0x11d405d839d06c6 0x47e2f4861708be 0xc6448f80450036 0x1124586419d806e) (w 0x16b43c98897123a 0x86e18c8a7d0ff2 0x86c7a7827d1eb9 0x8c602280370202))) (q (q (w 0x1fe4121c58d1ffd 0x31d4449889b14fa 0x11213ec319008a 0x8c413e42918202) (w 0xc6448f80450036 0x1e4074819d0522 0x25a200dc03700b6 0x1f4458f863b091e)) (q (w 0x2fda074c51f028a 0x292c46783630a3a 0xc64074883500fe 0x1d9a074c051113e) (w 0x3b7407481458632 0x3a423380e681d3 0x16c03c80510036 0x2a9444b401b806e))))) (q (q (q (q (w 0x26f437f83dd123a 0x1e608081531226 0x228446d83191182 0x323c4de40e980a2) (w 0x235408081531226 0x2234074819d9182 0x236c18c805b006e 0x51400d80511142)) (q (w 0x228446d88c100b6 0x14473e80510036 0x3a62b98a648037 0x7ec2ca82c511e9) (w 0x54c59689b507ba 0x220c44c8103028b 0x1c44012805b006e 0x57c00c42318036))) (q (q (w 0x2124447843f0033 0x2ca409e427d90de 0x9413e8c750523 0x247c02d8e9d074a) (w 0x6c38880370462 0x1ad40bf8d108463 0x15546408397100a 0xbfc3c7854f0a2e)) (q (w 0x2b940a2890b1082 0x22b444c81031226 0x16da0a2c0251106 0x88c3d386090b1a) (w 0x1fe4248851b02ee 0x1e3c1f784cf0a9e 0x1ec4588891d1372 0x244c0a986ff1216)))) (q (q (q (w 0xc3c18d887910de 0x1ec4434887c82ef 0x244c0a980790dfe 0x380a157c17710de) (w 0x54c37f8117123a 0x11346ed42c59226 0x17a47638d631432 0x5dc162827c8593)) (q (w 0x3a20bbc025055e 0x3a740bb40e98d72 0x16c01b8145006e 0x36420a2c2310036) (w 0x219c44180050e8e 0x21f2118c71111d2 0x86c53e87f90486 0x9443f811f110a))) (q (q (w 0x784012411f923e 0x3a74118811f0437 0x1c440a2805b006e 0x15cc05b411f8036) (w 0x90e5d088708463 0x1fe43cc87050801 0x220c45684151206 0xe04639427d804a)) (q (w 0x2b94382882d15ce 0x90c3fc8e9d0f32 0x6c012803710e2 0x39a121c11f028a) (w 0xc3c42688a30032 0x2dec7e08c768033 0x30d4050809d1d06 0x2dc12480191506)))))) (q (q (q (q (q (w 0x9f41218349142e 0x51400d805b006e 0x8b40e44019823e 0x47e54188df013a) (w 0x9444680790339 0x21da03cc877061e 0x47c45041458436 0x21dc1878079028a)) (q (w 0x16c01b801911b6 0xe2440140198036 0x47e0cc801880f3 0x17f446b847d0041) (w 0xb84141871e828b 0x1de4042873307b6 0x114c224823b0166 0x15cc07483dd07ca))) (q (q (w 0x33446f5814511aa 0x40c0c586b91cfa 0x2bc08f88db061e 0x16c00d80250032) (w 0x54c5914019806e 0x6e151805110de 0x6202dce671eb9 0x3b7410140198a8e)) (q (w 0x244c0a08811071a 0x1c443bc87050306 0x205c4128235194e 0x6401b8ae51012) (w 0x18244b88820810b 0x124428d82230b5a 0xfbc22f84cf0a9e 0x2c4448e89b90f1e)))) (q (q (q (w 0x54c37f890b137a 0x1fa074c69b1226 0x18ec160407f9dba 0xd7c1418a0d05c2) (w 0xb4408b8141130a 0x20441c6807f101e 0x209440d808501d2 0x2b944048813102e)) (q (w 0x1c4203fc019006e 0x36441b182ff00ea 0x8c40881a11dd2 0x244c2688151029a) (w 0x1dbc3ef8183030e 0x1e3c3c887490e0a 0x14743fc87730f32 0x206c01b807f104e))) (q (q (w 0x6440988171016 0x310c27e87b88047 0x1d4c58f88090a2e 0xdc35c881102a6) (w 0x1d600c8817092a 0x1d747b08245189d 0x1d44738edd0542 0x1ae417f809705ee)) (q (w 0x9e203ace9d01f2 0x169c404892b0a7a 0x204430b875308be 0x247c41083cb0bd2) (w 0x209401b849500ea 0x1d600c8813102e 0x1ae428f83690869 0x93c1038c6680ff))))) (q (q (q (q (w 0x216405881b0d8a 0x68402b82111019 0x25c17b82a5010a 0x1ae417f83170626) (w 0x3a7407c88251016 0x6440b810b020e 0x1e641b18b9a80af 0x117c23a85530176)) (q (w 0x247c41085e90c2e 0x209401b807500ae 0x87203ac0191026 0x147424a863d1782) (w 0x1fe43c787e90ede 0x2ba476e8fc0810b 0x6a440888090252 0x209c042805703ee))) (q (q (w 0x8c07c8e9d00ea 0x202c01b8819063a 0x644098825102e 0x11b426740238a8e) (w 0x1bfc48e86cf1372 0x363c1b686fc80af 0x3a744a5815301d2 0x203c4128817006e)) (q (w 0x20442a3881900a2 0x1d600c8023082a 0x1d40c58be319a1 0x21203ac0230a8e) (w 0x209c412880b0956 0x206466f880900ea 0x203c40b80370a8e 0x25e00c802300a2)))) (q (q (q (w 0x244c0468a831021 0x1fe43cc8705030e 0x153430488208177 0x1f3c3c88ea70d02) (w 0x204474383450466 0xee41b18381071e 0x37ac3338e5b05fe 0x202404b80bb0316)) (q (w 0x151c40c8e9d19be 0x1444078075104e 0x209401b86b90046 0x20d200cc019102e) (w 0xbdc04d82ff0352 0x3b7446082e71a96 0x9401b86b90a8e 0x372011c8cf008a))) (q (q (w 0x25e00c80758d72 0x2f5c27782130b95 0x30c425f8f33081a 0x1ae43ec8cb70cb6) (w 0x44c465409b8032 0x37635c88eb002a 0xa5a074cc231135 0x404074801908c6)) (q (w 0x42081c037008a 0x92c0818ae108c6 0x26c01b80e90d72 0x6476e80dd0642) (w 0x13f2008c0450202 0x223204dc6b90656 0xdc0088e1b1e96 0x6404d80450202))))))) (q (q (q (q (q (q (w 0x1de465340118a8e 0x40401b82130db6 0x178c074409b808a 0x3d3444687ff1ede) (w 0x6401b809b01bb 0x151c00880450202 0xa9434586348023 0x24a40f485a9091e)) (q (w 0x9cc046809f08a6 0xdc35c852d0426 0x219402280191dba 0x6400386b900ea) (w 0x40e1028f6e8137 0x2c5c47b820518f5 0xdc3fc854f0a2e 0x81438e411f8032))) (q (q (w 0x24cc08f412991aa 0x40c09481011226 0x1c35c807510ca 0x114080809b0032) (w 0x2f2008c0110a8e 0x1bc41838ae702a2 0x212444787490e0a 0x3d343bc886f110e)) (q (w 0x7404dc101194e 0x6401b80450022 0x47e55586da817b 0x153c00287990e62) (w 0x212444782e3060e 0x21bc44688871ede 0x2282002c0450202 0x39a4004408b8116)))) (q (q (q (w 0xfe431a86950506 0x1b3c4dc84cf091e 0x6432880370d72 0x4044898004828b) (w 0x22c0a286ff008a 0x4404d8101017a 0x162a38037008a 0xa24045c3bf0031)) (q (w 0x1c00286b910ca 0xdc02280110136 0x44c3bf40058032 0x1c40894011802a) (w 0x8e0e7802280e3 0x3f9c08980d3165d 0x1ae4190829505ee 0x1f6204dc0191dba))) (q (q (w 0x4202ac055040e 0x3b7404d80550656 0x8c44f40118032 0x8f46cd8cae8047) (w 0x3b7400880710046 0x3642008c005006e 0x26e43a08ebb0a86 0x2420086ff1216)) (q (w 0x1400c8037031a 0x8e0088e9d004a 0x141c261829b01bd 0x57447281db07ce) (w 0xf3202ac01919de 0xe3406540719932 0x9c204dce43042e 0x1c404d8a2108a6))))) (q (q (q (q (w 0x8c038c24913e6 0x8e00880050032 0x8c3ff80b70009 0x23405481868047) (w 0xe2454a8a270806 0x8f417e89f306c6 0xcf40f98e9d0032 0x8c0f981ed06f6)) (q (w 0x462a38011000a 0xefa011c7151355 0x31a04dc0190022 0x289c1b181ab0046) (w 0x2aec1cd82050252 0x3b74432821913ae 0x1c01b86b900ea 0x2c9c0c640238032))) (q (q (w 0x2a614e89b119b6 0x8c05484af10c9 0x4400380050d72 0x162a3809b0032) (w 0x32e43288c1b078d 0x369c16784be8023 0x6432886b90022 0x151c73e80048023)) (q (w 0x8e7a6886e800b 0xe5c198865b1e65 0x1ae47a68fd71a12 0x1de438284150032) (w 0x1440128037194e 0x309204dc0511d3a 0x196431085070ade 0xcdc2e086930c76)))) (q (q (q (w 0x1dc43dd809b0882 0xdc35c8495194e 0x14474e80250032 0x1ae4198840a8137) (w 0x5fc3f940a98032 0x3f5c44688951ea2 0x1e3c3bc87051e9a 0x1440128ca70ede)) (q (w 0x14474e80370136 0x26e20a80190ac2 0x2f6004815d10dd 0x152063c0e91119) (w 0x7ec2df85ab07d2 0x328417286930ade 0xdf41ae8283059a 0x6435c8331017a))) (q (q (w 0x329c3bc8733022a 0x1440128e9d006e 0x1541e787e480ab 0x3d345738141018e) (w 0x1c1400c809b12ba 0x3a7401b8ca70ef2 0x1560028051004a 0x23406381411ab9)) (q (w 0x32bc7a68ae700aa 0xdc65387790e0a 0x26c0288e9d004a 0x14421e4055800a) (w 0x154045409b8032 0x2429b82de80ab 0x289c063869502a6 0xed41c7837d05ae)))))) (q (q (q (q (q (w 0xcc401280370d72 0x14474e80a90032 0x8f406e408b800a 0xdc54c8dc50b9a) (w 0x14474e80250032 0x2dc7a68f6e8153 0x3a743ff8025006e 0x1404580a900a2)) (q (w 0xf1c1da408b80aa 0xcc46f7840d0b96 0x6400389e315d6 0x2a416388648153) (w 0x1c35c800500aa 0x355a02ac08b0032 0x151c02a408b80a2 0x640a781e280ab))) (q (q (w 0x151c02a818b000a 0x209c0a48808800b 0x87428b851d0a3e 0x205c2c3880b0032) (w 0x204202ac037000a 0x83c74e80711e9a 0x209c4048c431d0e 0x87428b851d0a3e)) (q (w 0x202c00c803700aa 0x1440b828f1032 0x35dc40840558b0e 0x17cc58f841302a6) (w 0x14744718826817b 0x206400c80bd1842 0x1ffc01b8817092a 0x2f6002828f00aa)))) (q (q (q (w 0x2f4069c5fd1041 0x1560028055103e 0x208205ec019077e 0x2ec41385fd0022) (w 0x206401b80971d3a 0x2f440f8055051e 0xcec4104011800a 0x1c0088e870bfa)) (q (w 0x2f440f801900aa 0x10544134011800a 0x1dcc7a6851d1022 0xdc0a78e9d102e) (w 0x14400288190032 0x2ec41340558022 0x206401b8e9d0136 0x1402a801100a2))) (q (q (w 0x2a41638e86806f 0x1c0088005006e 0x640e5801900aa 0x1002002c547000a) (w 0xb4c41c401180ae 0x26fa00ccb5d17f2 0x17bc54840378e82 0x1143b4890680ab)) (q (w 0xca46844057800a 0x25e00286b90e16 0x9244a184510e4d 0x1c2a04bc205012e) (w 0x1ae40d388991f2e 0x3b3c04b834b007a 0x1410980410496 0x26e0d380c6807b))))) (q (q (q (q (w 0x21408682351135 0x221c424875b10de 0x2a601281a71132 0x87404285171395) (w 0x4205dc4dd108a 0x26e475d4011821a 0x43420080110dfe 0x335456d88848023)) (q (w 0x211410e80850a2e 0x92406884dd0022 0xf401285870152 0xf64dc8ca68023) (w 0x3b3c19482fb050d 0x141258067040a 0x1ae41a48b6d017b 0x3042ad40dd800a))) (q (q (w 0x3e841398e4308a2 0x92c0338ecf0652 0x37e35c8213000a 0x37a074c4891c89) (w 0x1435c8b6d01ba 0xbac1ff40dd8692 0x43424a815311d2 0xd644e484dd09b6)) (q (w 0x2ee05d88828203 0xd64089c10d1e99 0x3104282878a822b 0x2144168517110a) (w 0x2ec24a8753043a 0x40408a8883108a 0x3741ac85870bfe 0x1bfa094c6010022)))) (q (q (q (w 0xa2c24a894b1dee 0x5161ac89c9021a 0x3ce20a7c6b9155d 0x51414584950ade) (w 0x6820a2c3591392 0x11a41758b13011e 0x6cc1ed87f107da 0x15435981390cbe)) (q (w 0x21e4002839901e6 0x326202ac517108a 0x188431d86af0ba6 0x330209cc56f0f7a) (w 0x1e0c0c28ad9056e 0x32a20aec6ff0f26 0x5744dc81391a86 0x310c02a878b0416))) (q (q (w 0x20b428b888505fe 0x247c07c81070216 0x8c3a9821d010a 0x21146ef887f092a) (w 0x1ae444188710012 0x44c1ac83490b0e 0x4406e8359028a 0x31bc06f40118252)) (q (w 0x3b3c109888d012e 0x37a02ac0050496 0x1541a48b6d017a 0x3d3202ac0050d72) (w 0x4340f0888d028a 0x1544e688c110ee 0x19a008c0111142 0x1402ac32d0572))))))))) (q (q (q (q (q (q (q (q (w 0x642268afc80cf 0x169c76940198a0a 0x1400c84fb0b02 0x1c840eb8bda8033) (w 0xffc0bc81510e96 0x109c31d851d0836 0xccc64286951136 0x223c2c380050d72)) (q (w 0x7ec2cc8cfe812f 0x389c3b1856f0d72 0x43404b8d090482 0x136c26b886f092a) (w 0x1426a8ca3004a 0x27cc2148070812f 0x25c1248071831a 0x1f14634409789aa))) (q (q (w 0x1eec175816b0e96 0x1474093877108ca 0x434695851b0a32 0x21bc44a8495043a) (w 0x2f6443888f1092 0x63410e8cd513e5 0x9240128009108a 0x100401e86fe81bb)) (q (w 0x25c05e80dd021a 0x19c01286770b0e 0x135403840978032 0x100437f89b91a56) (w 0x223443b84950492 0x440338025012e 0x18ec28e820880e3 0xccc6428695110a)))) (q (q (q (w 0x36c204bc0050d72 0x114431d8bdb152a 0x16642ee86910826 0x1ae46ad85f10ade) (w 0x1e1a05ece270482 0xdac69987151d3e 0x1e2c05e88850a3a 0x21c443f8495012e)) (q (w 0x328c00c8067004a 0x1ba437f4097800a 0x43424a894b1e72 0x2404b40bd8516) (w 0x14fc0a4409780ce 0x9405e809681bb 0x2f443b409780ce 0x19c0128071012e))) (q (q (w 0x55406140118022 0x25e196826480e3 0x30e0088e2112ad 0x3bdc11c873906a5) (w 0x3ce4209856f0bbe 0x4342c7828b1982 0x129c037849502a6 0x14ac00280c30026)) (q (w 0x37e0088dad12ae 0x1ce406e868306a5 0x30944b18ef7108e 0x4341458f390ade) (w 0x37c4037849502a6 0x4c04e801900ce 0x3ec429580050186 0x4606f801112ae))))) (q (q (q (q (w 0x407c13881f91c8d 0x6604e847d17b2 0x173202bc0570049 0x19e0028ecf0f3e) (w 0xef2037c10d0ad5 0x30e2da86950b86 0x3542c08d090666 0x30a06ec0050d72)) (q (w 0x16046e285cd0162 0x2c600286b901aa 0x2147ac836b1099 0x19a061c4dd0c7a) (w 0x443ff8d371b5e 0x35600883a680cf 0x272401c810d08c5 0x4546b38b1e81bf))) (q (q (w 0x2a424a80df02a6 0x1ffc6d78d3700ae 0x37e06a80670022 0x221408ac28b02dd) (w 0x49e0a9849511ee 0x1e1c4ca825b10e1 0x14742318d33021a 0x125400886b9024e)) (q (w 0x36bc69b8057024f 0x3742c080110ffe 0x34dc61080d501be 0x19c00280110ffe) (w 0x21dc24a811481ab 0x35449188d5111a 0x1ffc6d78d3700ae 0x1ffc05b80670022)))) (q (q (q (w 0xca427e40678022 0x1d8a06ac0050d72 0x114442340dd8482 0x3b3c05b80d5018a) (w 0x1eba062cdaf000a 0x4c206ac4dd1ad6 0x3547a68edf021a 0x3146d780570152)) (q (w 0x443ff806701ba 0x37e32486fc8153 0x49c099894b021a 0x15c24a80c502a6) (w 0x1ffc6d7806701ba 0x44c00441158022 0x15c7b7811509aa 0x19c06e80c51b5e))) (q (q (w 0x3e1405480110ffe 0x1ffc05b801100ce 0x9a432140578022 0x19e11e8d3f04e2) (w 0x255c04e8df10189 0x2a602b80110ffe 0x37c461080b10031 0x17f41ab80c5813a)) (q (w 0x443ff80a51f32 0x235a052c0a900ae 0x23544ab85fd018a 0x1ffc02b80a9014a) (w 0x252c44d40118022 0x6bc6834057910a 0x2a640e856c814b 0x2e9c15d81371059)))))) (q (q (q (q (q (w 0x18f451740c586d6 0x462a38010822b 0x27240b68663163d 0x144012849510ee) (w 0x35841ff41278022 0x49c086860d0253 0x440288025092a 0x14144f581278112)) (q (w 0x4400282ed07be 0xe7c3c784388263 0x1d4c78b8145132a 0x9424a80050a3e) (w 0x4e6008805110ee 0x2d9469881b5010d 0x144378139105a 0x4a2043c01100a2))) (q (q (w 0x250468441298112 0x4a45b28d31036a 0x14043810d017a 0x440288025092a) (w 0x115c51585dc810f 0xdf41238e531526 0x30d473f8faf042e 0x1420a80cb0492)) (q (w 0x21e09880870022 0x250404e8acb1071 0x5400740bd800a 0x25040e283b11a62) (w 0x62c05e80050316 0x151c0088087001f 0x2f61058b96810f 0x2c417681ef024d)))) (q (q (q (w 0x4416380511842 0x49e00280870ffe 0xe842e683350769 0x308405882c9024e) (w 0x21c3ff8051058e 0x2c6002801105da 0x98c50c83390769 0x1446e285cd130e)) (q (w 0x6fc5658127800a 0x2c2098c0051a5e 0x4417681310762 0x9d2058c005010e) (w 0x1bc11c81fb13ce 0x1bfc39b86cf06a6 0x4cc5a8828b0dfa 0x14401280891ede))) (q (q (w 0x2c404387ff0022 0x6d44a08d2680df 0x440378b651a62 0x1be0588005010e) (w 0x62c4a0824d0771 0x2da058c00500a2 0x21c058806f0ffe 0xbd2008c5470022)) (q (w 0x1ae4109831f0532 0x186a037c011000a 0x20bc44c8cdf09aa 0x14446886f087e) (w 0x1292043c0450022 0x147c5c982f9011a 0x211441689c906d2 0x2c6044804510f2))))) (q (q (q (q (w 0x24b442084dd0589 0x23a41784131821a 0xc241d68c0103aa 0xda428f8cdf0156) (w 0x1bd43a0813112b2 0x4345a886fd1216 0x22402280110162 0x27344ac88368157)) (q (w 0x2ae02280ab10ee 0x39c0378087003a 0x1b2c67c40b18022 0x22645ac87990e0a) (w 0x1544468213008a 0x4c60028d61105e 0x219422680c10c2d 0x1ae4296832904e6))) (q (q (w 0x3061098011000a 0x137448f82ff0aad 0x39c022883d1082 0x1c8209cc0050022) (w 0x1a4230814591d2 0x137426b84db0f5e 0x2b941e18aef1802 0xda428f8a4701f2)) (q (w 0x22407380450272 0x4405880c10262 0x1d0407c82928163 0x20dc1b48fdd148e) (w 0x39c04481310162 0x15600280550022 0x2c6437843f1131 0x4407380c18156)))) (q (q (q (w 0x15600883bf00aa 0x103c4a28cc703bd 0x1435c831f1446 0x3e474541318022) (w 0x69c0818ae51a12 0x40e002888d105e 0x219209cc79f0009 0x4435c8139040a)) (q (w 0x137403481448293 0xf0c1fa841d0922 0x30041ff8ae515de 0x137402e41458a3e) (w 0x3e430a807f0da6 0xda402286b9028a 0x5247c280891476 0x106403d405d8206))) (q (q (w 0x18ac7988dd5013e 0x1ae406e8e271b2a 0x814002832d0022 0x4c402e800710ca) (w 0x327a02ec0110d72 0x160434985cb0b4e 0x186c328850309f6 0x21c055807b8666)) (q (w 0x17435c800503de 0x44073815b00aa 0x15402e80c080ff 0x2ae00880e702b6) (w 0x1c060c28910c9 0x15402e807f0156 0x56c00880e70d72 0xa9408789c680ab))))))) (q (q (q (q (q (q (w 0x3b74139809f03d2 0x84c037801110ca 0x14b202ec6b9000a 0x176002805d0652) (w 0x43c037c23f0e7d 0x1fe7138211000a 0x1ae417b82a500dd 0x1fc71382110022)) (q (w 0x35c78d891880df 0x9c439f808d013a 0x8441208011047e 0x54c03782ff1c4e) (w 0x3dbc35c813910ca 0x4402e81310292 0x17409881491bca 0x53c1e281ea80bb))) (q (q (w 0x6e46d78c21006a 0x1be00886b90ae6 0x47a03fc5051a11 0x1fe43cc80ab8e66) (w 0x1bc03f872f1136 0x69c08686730522 0x21bc44388990eb6 0x15402e8045111a)) (q (w 0x307c2d4407f8022 0x280c1f284750b76 0x1ae422586550686 0xdac1a240d78022) (w 0x1bf406b80390207 0x4435c89c9129a 0xdac0468b92823f 0x1ae4481855512aa)))) (q (q (q (w 0x15a098c1530022 0x1e643c887050206 0x40e02280110d72 0x45e0868309022d) (w 0x4e63fc888511da 0x47c06b81310206 0x47e0a980450022 0x35c3c787f9115d)) (q (w 0x22b44a584dd1216 0x35e022811f10e2 0x34cc14f894712a1 0xd424781eb13da) (w 0x15cc0dc8daf0dfa 0x1ae44e484dd129a 0x1954092411f8022 0x762092c0110896))) (q (q (w 0x4f409881030ce6 0x54c0088045023e 0x516159894a823f 0x22bc43888ad0a3a) (w 0x35c092811f0293 0x49446e40d7808a 0x21dc4e6810d1b0a 0x35e02280d71142)) (q (w 0x25341b583450df9 0x4435c89c90072 0x47c09c8130823f 0x54c02280110206) (w 0x2192081c0450292 0x1ae42b980dd017a 0x1fc06b80bd8022 0x2d6202ac05500ba))))) (q (q (q (q (w 0x1de43cc8d2b0a16 0x69c086811b0156 0x21bc44788990eb6 0x1fe0228011111a) (w 0x37942fe867311e9 0xb2406a813d0266 0x15402280110206 0x2ae02e807f02a6)) (q (w 0x242c46e803711ad 0x4344a58d850bfa 0x21dc4e688d511b6 0x11403f80ab1142) (w 0x7201bc05500ba 0xdc00ec0bd0022 0x1ae403d800480ab 0x1540608011000e))) (q (q (w 0x1ae402e8037000e 0x25476740378022 0x37c44324055800a 0x1ae450d805500bb) (w 0x1564ab809d0022 0x76c12e849b0a81 0xd43198e131b5e 0x4435c85730372)) (q (w 0x49400280f303e6 0x255c7c1818b00de 0x6b423b4035806e 0x5d40be80b31386) (w 0x3ac19f8083152a 0x9cc242820b11d6 0x62c01a886104e2 0x144ab809d1f06)))) (q (q (q (w 0x379201ac03700aa 0x1dc38e8055833e 0x255c01a801900ef 0x7600e8019806e) (w 0x1a4c23b8df90b95 0xccc28184fb02e6 0x1ae403a861b0ca2 0x1740088007000a)) (q (w 0x27400c8007003a 0x4435c803712ae 0x15cc31983b48033 0x64002832f0022) (w 0x2504432401d817a 0x18ca01acd31036a 0xcc6e28a190ba6 0x7bc02880050022))) (q (q (w 0x14197859a8067 0x3e1406a854e806f 0x4cc5a8890b0f1e 0x2240198037144e) (w 0x144022800516ca 0xce00c800f003a 0x49c164833514d9 0x6400e800505da)) (q (w 0x337c09940378066 0x7402280d51476 0x3e1400c8051006e 0xcc01a8037003a) (w 0x6400280110d72 0x2d9469888648067 0xd600880050d72 0x49c16383c1010d)))))) (q (q (q (q (q (w 0x1c01a8051003a 0xcc00c800f0022 0x2bac28185ca801f 0x3c04588650c36) (w 0xcc00386b9003a 0x3e00280190022 0x26a4087809f03b5 0x84c76e884f04e6)) (q (w 0x18e200cc011000a 0x19c10b401d8ae6 0xce007850500de 0xde00780190b9d) (w 0xda02ec1cd14a9 0x12a2019c0110066 0xcc0078037870a 0xe2469f40678022))) (q (q (w 0x1ae4282806710ca 0xce019800f0022 0x8f41c482151491 0xcc2e7406790ca) (w 0xce00780110032 0x9cc02ec09d00b9 0x1a4c00680ed0b32 0x1944199800b0e4a)) (q (w 0x1ae44d886390c36 0xcc0088007001e 0x59c0bd400b800a 0x1be00880070222) (w 0x18ac6a5847306b5 0x1ae434b8b7d05fe 0x1d611e80111f06 0x564067805d1529)))) (q (q (q (w 0x352c736835b1c4a 0x3f1417f8b050c56 0x13542a787990e92 0x3e0c732859900ea) (w 0x219411e821501ce 0x289c00880070d72 0xcc002800b00de 0x3c8c1e4405d801e)) (q (w 0x44002811901ee 0x1ae4425813480df 0x1a340b940758022 0x734029806f14a6) (w 0x219411e80750232 0x1400880070d72 0x2746224053801e 0x85402e8c2500a6))) (q (q (w 0x1ae40058865047a 0x1c002800f012e 0x186a005c0110066 0x144d880710e4a) (w 0x3c00580670022 0x4401980070d72 0x36c50b81588017 0xa746f48cdb0c6a)) (q (w 0x246a019c0110d72 0x371411e80110852 0x14e35c8865047a 0x18d202ec0330022) (w 0x277c1d180db0d52 0x91c0f38b7b0fa6 0x92454180a108a2 0x7b401980110d72))))) (q (q (q (q (w 0x19e007805d142e 0x174007406f8016 0xa741c285c680bb 0x1bc02980718022) (w 0x2e008800f0016 0x2a0c0508fc116f5 0x285c43a81e680a7 0x23e203ac00f0016)) (q (w 0x1d400682a71666 0x2c0038a1700a6 0x1bc03880110d72 0x1e4432400b801e) (w 0x3a006c0110d72 0x273200ec011003a 0x4411e8fc5077e 0x2c00780191142))) (q (q (w 0xebc13f87fa80df 0x14144e68bd911ae 0x1bc10b80070416 0x25844858741003a) (w 0x228446088371f06 0x3c008801910ee 0x4401b401d8016 0x85201bc01d001e)) (q (w 0x3474b8eb1047a 0x74005800f006e 0x2c28285ce8017 0x19c008800f0032) (w 0x285c02980b68017 0x2e00780110016 0xd2006c0110461 0x3a00cc00513fe)))) (q (q (q (w 0x130409d400d801a 0x36c067822f0c6a 0x1f4c66d89dd1c4a 0x1c19a887503ce) (w 0x3450b805d0066 0x6420a80110d72 0x16002800f0016 0x1eb2003c79516b1)) (q (w 0x2e1d683ab04fe 0x208c002c5470009 0x3e0028bba801b 0x220c481836b152d) (w 0x142734011915a 0x761b582ba8033 0x1152019c10d0089 0x104c22f89b91a2a))) (q (q (w 0x254c80c8b130dfe 0xd6002849502a6 0x3f5a01bc0050d75 0x242c0d38dbd0eda) (w 0x4343a08745007a 0x221c44c886f137e 0x20b201ec005008a 0x1d4c3c585171886)) (q (w 0x21dc4e480bb043a 0x75c79c81d50516 0x161c57c870f0eb2 0x2a8a029c4950c02) (w 0x2b0454d84bd08e2 0x11401e805308f2 0x2fa2029c00f0bd2 0x272426e828b0612)))))))) (q (q (q (q (q (w 0x14704845a80bb 0x29641b38d5080cf 0x1be0d0814704f6 0x1fc43cc808f0e92) (w 0x19c22f847d193a 0x41c0858035011a 0x3d3443b8879108a 0x12540a9805d0226)) (q (w 0x20bc3b6809a80e3 0x3844086899d1022 0x226c31e8045092a 0x14c443889910de) (w 0x11203ac005001e 0x4439d86d31296 0x2702008c1531106 0x314442828b0612))) (q (q (w 0x1e624a815300e2 0x1e443880cd115d 0x1d40088079808a 0x142738053001e) (w 0x22340d387f880a7 0x1ee221881080eb 0x244476682270d8d 0x1ccc48e8379075e)) (q (w 0x1a240a686450e92 0x46c5fe87990f26 0x22340d380750a3a 0x2264424888f008a) (w 0x22403982a880ff 0x237408b88848107 0x21e48188ed0072 0x209a045c10d1b09)))) (q (q (q (w 0x43422180830eda 0x15c442890b0612 0x19ea02bc0051206 0x1a843f1891d1612) (w 0x18f41b586170bc2 0x14c253842c8107 0x104c6da4095800a 0x36b4491858f1982)) (q (w 0x11f40c583270026 0x14ac04a80af085a 0x25e0028053033e 0x5c491836b0229) (w 0x67c29580131b5a 0x204428b8d8e8137 0x26c0e08569044a 0x14ac0c58197012e))) (q (q (w 0x254057842d08fa 0x401a04bc00500a6 0x116422a808d07ba 0x22b42c78cc10826) (w 0x125404b83f7110e 0x2bc086842d08fa 0x14029852b012a 0x175c50240538032)) (q (w 0x2566db80e9013a 0x11204bc08d1625 0x371c266409b89ba 0x27e007805310fe) (w 0x22643ad891f1119 0x13d448940ab834e 0x10243e0870512a6 0x12da059c28b0d8a))))) (q (q (w 0xd9c1b280b3060a 0x54c2c3827f05ba 0xdbc08040b38516 0x11424a81131e72) (w 0x2de441828b11b6 0x3c04f80ab0b0e 0x146c4ca8c6a8177 0x1e3c048808f020e)) (w 0x327401a8f4d043a 0x211423480451392 0x161c18489cd0f5a 0x5ec0ab02a6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,594267438150850188057619390496),(1,139103657795805),(2,223),(3,309521583812322030925807845408),(4,14564114486),(5,6490985149463174689204974150713376),(6,1499250),(7,1892535),(8,5111781296415008845469788225888288),(9,1008911882129981473),(10,98967590600851),(11,1135030264285593633),(12,1892466),(13,460550268863347790103783407641),(14,309521584070432314625576140826),(15,6510963001634144262794235944845327),(16,74962293083605374415929496),(17,460568704982101429442708766742),(18,1491030),(19,614065412204744604099581272119),(21,306291020687183735636516129900061768417417),(23,69521204522110359302250644),(24,1117019166324736115),(25,12482699287),(26,34760196378635488349913102),(27,246),(28,1135043460572610649),(29,1085489569947107470),(30,5132063720828223185150310751879200),(31,8302034746649475555481),(32,15503646784),(33,131956496031856),(34,1523798),(35,114859537981668596111482906),(36,936836693692129415),(37,307044495029306098179413442612),(38,8486398574354611904646),(39,9335047882586253582369),(40,1581239),(41,1117025214242750650),(42,1080990367291809825),(43,2810231495170401517011760112105056972420161568),(44,139104395567159),(45,389324902212325383677499661605541523955734),(46,337597330061151097514121222569541979340826),(47,106112536551457),(48,58337644386327981596000272),(50,777456570030584208179836887080),(51,7674485094194610847770),(53,4462657536922256616090412386558096),(54,71637046103369999774236808),(55,435581536260639390488881671462789463490566),(56,41210956484699020301863046566484860960),(57,1135012671697158205),(58,106394622720056506813202464),(59,1080990369440071713),(60,41875712501551689848638373099219673120),(61,8356949506674429261328575598436410),(63,41210611589635087786367817148315131936),(64,1032469800271733304554181312529),(65,596749967690404270428587040827),(66,309521584070576445758718099488),(67,41875712459458703910683878570013753370),(68,12483526683),(69,37782141889192402302197792),(73,8486502173637977514081),(74,614090803558134668337282687091),(75,5276205702628667293722),(76,1080987615492989040),(77,102262702350425),(79,74961924076662453399584800),(81,5760432126539998129641394700165135),(82,30830265051093924579459078),(84,8302007725051442626717),(85,5030592236878516465516952416632864),(86,2535578526832950921779806254399514),(87,12214255649),(88,9150593969143265067066),(89,21102504027068368974997023304432482319953396236305),(91,5030592235064979882920344075853856),(92,1080944732324888602),(93,5030609577710694396704969072320544),(94,22655851419624331525168503506000930761555879338016),(95,999915679065972878),(97,475406758482079015849985269792),(98,37388229089520207599945611088163504154),(99,5111721873477114556779671809425430),(100,34456525915544701768908806),(101,138554573078715),(104,136351992594552),(105,131951596724248),(106,74962256289213455524372567),(108,5050914270232175178596253694115858),(111,47691186083166087010787189058579939350),(113,117578587760863920963895313),(114,435578046327251259143184955956725259902982),(119,93696215596118193891368985),(120,103374595103368679958962201),(127,4464359791307155259417),(130,1751930493898776586),(137,4243147501553121157152),(145,11342561415),(148,67706708789821279475859478),(149,123709957578905),(150,1117016414861107254),(151,1013431976445870237),(153,131956831862838),(154,842266599142613106),(155,123707273224246),(158,41210936123061253877660362693975662618),(159,270248416054083606),(162,36573585126071830621642784),(163,1823976541990764550),(165,1445724207648178236),(176,9187491980683266064544),(180,837753100084658209),(183,2332732146365196995479453974134810),(184,136904298733725),(187,37222156860810672164221760822696943638),(191,1585329197751664657),(192,29319845686869884164816910),(201,1080987066341130273),(208,1751918947952836614),(209,594267438150850183109682659350),(210,11806208973588706598929),(211,1117015865373171770),(214,8154420248466060157078),(216,16175046861),(224,15100747921),(232,1324114368224616454),(233,3689583026114675408906),(235,23757373539),(238,98416089710726),(240,6899474132472839987232),(242,14905419600110310195234),(245,99515601338502),(248,128105185640590),(250,139103321661585),(251,37782510927659966658969632),(254,1013431426153185422),(256,1121520017105748125),(262,1598832848935682120),(266,15503540359),(267,842272097908883612),(272,76472823101250817437605921),(273,7626493056676983223126425174900808),(277,8892267460974940217373),(278,12953542813),(283,1008901434487865377),(285,12618117929805699014681),(291,846779545692635279),(298,9335065933273478987933),(299,16175128749),(300,626464158657735556988802965537),(303,1414190210337841178),(304,4132561611054912176172),(307,131956831617048),(309,136905372713165),(320,277328793864097631546246447120),(322,15975398314778928021559),(324,15436529837),(326,34760011906676308220133402),(340,2398346976348357214230),(341,14315123814493300858897),(342,1112523810350194843),(344,1139547609687883890),(346,123709823385745),(349,299616248522722925113529073690),(351,1035933477075992609),(353,129359527103597574468550682),(354,2454453841690507206355192805326870),(355,15436619949),(357,423410252229882007121058643994),(360,1116998272919207993),(364,15100993650),(366,284745856294081232413839851546),(367,15791282185049337159706),(369,8892168412571007426618),(372,4612203968122623287321),(374,12953297049),(375,1035951069798907937),(380,47688082829932397421023843468236267546),(382,9334894774494520754291),(389,33853944681719847845167138),(390,11437526317883373985814),(401,1035951623581581447),(402,76472048338016765945921697),(416,15385107038258298576951),(426,369335855334293526),(441,15385147539864928100369),(442,37781330205425513064038426),(443,103915124400214),(447,309521584070535900715809177632),(458,11437526309087280939033),(468,7708172341677995295244046005919795),(472,123155772473377),(473,76473450128400489617219616),(481,2213875024315052933142),(489,931007081019835621766788350008),(491,86447494099214436525146126),(492,1035949972367810657),(493,14228750536),(497,1441187618644951069),(501,139103321718937),(505,123709823844564),(507,105565599039515),(511,414376247842521110),(512,1288132303604080672),(514,69520577260728968090386566),(515,8855306451825036828784),(520,128102769434758),(522,16980123835),(534,1085489568873054241),(535,124807925784691),(536,3210102802481504583706),(537,15168282794),(541,247613398103517339262421909510),(545,124528251687765581784162329),(551,105563317993505),(561,37783175050991111476871190),(565,1013416031648391321),(571,14228791441),(575,132506252378321),(576,37783396492984790827851801),(577,8892366593502050074822),(582,126458938425544),(585,1139527816330846322),(588,123709823656081),(591,136904298930380),(592,123709622419609),(593,16980517052),(595,15503646865),(600,3712091998898415016360205170720782),(601,594267438150850188057484984345),(604,65590940846898252867747862),(605,1855545175393894417),(606,139104395927756),(627,15503966322),(628,72542411883648704261316640),(633,1139543212446982356),(635,309521584070553912365539393562),(639,1693472765024043064),(644,74961702850853658038632600),(657,74960485185565614680776737),(661,704545),(665,1139547609688023154),(668,12618469229269472436249),(671,139103053611165),(682,1135043460572577885),(686,1139543212312764632),(688,139104932995265),(690,710644683172109104193011449878),(701,33853944681719847509622818),(705,8302034751047790559389),(711,12802585385937098203191),(712,12027750053606685204486),(718,98968060395688),(720,139103321989273),(722,8892344075504718643412),(723,16174973137),(742,12081004712),(754,16175079584),(761,3579082729849386254368),(773,1085491220154237070),(774,58334913813285427608764438),(775,37783175050976268069896206),(788,710654055224984257309463470106),(791,135804921208946),(809,139104664330354),(816,1139547058120007795),(817,138548934877277),(825,36574175444400187866800160),(826,1117028512710443123),(836,299610809352780439751368302624),(853,106115557187752),(859,609122116667910466135189225504),(866,14315123789751604543522),(871,3449143),(873,3514655),(874,3547451),(875,4612172457770182328380),(879,1135030261869674529),(886,3449113),(891,1139547609016713330),(892,3547421),(893,37782916774041236187332622),(898,3547423),(904,1116992773347090489),(905,123709823656089),(906,37783101264017565484982304),(907,3350823),(909,2398342468350481932302),(912,3689727158897085054986),(916,122059750949009),(917,3383607),(921,3547447),(923,3416379),(927,1080990364205138054),(932,3547457),(935,132506654711978),(937,3579064712150798041117),(941,9150449853955188408377),(946,16711925874),(949,136905372737737),(950,1085491220153868441),(951,3383639),(955,3514711),(958,136349911810081),(960,2842911),(971,1135039062660849834),(973,1085459878837821574),(974,1414199006833631282),(982,9150449851753615007760),(985,810742502202245275),(989,3416435),(990,3449203),(1005,227051298832398),(1007,3416445),(1020,1585335794821431328),(1022,1139543211104665800),(1023,15436898419),(1038,123709890822301),(1041,14899667058),(1059,98967590600846),(1068,1008886590141939808),(1069,15436857483),(1078,1135006073687965820),(1085,136902151184556),(1088,1139540463198052466),(1096,9335174009766783688818),(1117,5111783788616877406275515687633011),(1121,24831221861),(1122,15838306347),(1135,12953542816),(1137,139104932995276),(1151,1139534415346737267),(1154,126453434687504),(1157,3383583),(1159,292766964819116057),(1160,1396163716999209010),(1161,157234122457110),(1166,3449209),(1167,36574175444400737622622240),(1169,123157785346075),(1172,3247018815222586720270),(1173,36574286124865180886564896),(1176,126456320278555),(1178,139103321989277),(1179,3383611),(1180,8855473062466563088465),(1183,1117025214578221198),(1184,106114214789273),(1189,1288077326143643680),(1190,10551974507158836830263),(1191,8855301932278463569979),(1192,1135043453593067613),(1193,157234122457102),(1195,123158188392481),(1197,1013431975237787790),(1199,11437526296992653131814),(1209,136905372827879),(1212,135805190037674),(1213,139104396001482),(1214,2398346971950310670350),(1215,851266649557827642),(1216,309521584070576447957808676896),(1221,3514721),(1226,3383643),(1227,1139516820744831129),(1229,2580767),(1230,563013730599182365),(1231,309521584070576447957741568032),(1232,2804242887868810346502),(1235,139101174341792),(1241,2810167),(1244,3449175),(1246,3247018808625516986390),(1247,96723400707105666021908512),(1248,3209985700644520198170),(1252,1117015865104736310),(1254,9150593972441799458873),(1256,1112491370192781335),(1262,1532070),(1268,2015457),(1270,3416411),(1273,6936818044912748806259),(1275,1135030815182258288),(1280,66801121396443998319747208),(1285,8486340029205837258813),(1289,123155772080155),(1294,105563586428961),(1299,138553498763357),(1303,35063091911807356153290778),(1305,37783211921949166198521888),(1306,284754017539487811691310432278),(1307,3039543),(1308,139104395804859),(1309,131956831649820),(1318,319503),(1325,135797337145398),(1331,85766269313052),(1332,19647258443765338347929626),(1334,9298028310144627318940),(1340,124257431937180),(1341,12282314921),(1343,139104396001450),(1345,1532046),(1347,139104597450972),(1349,16712130787),(1355,11585073225236054728730),(1361,132506252443864),(1376,9335169526510873321587),(1378,1085491220154286240),(1380,132506252296390),(1381,12953493664),(1390,4543720310856012624776460537094176),(1392,1135039057291722886),(1393,1292586425544015904),(1399,414371851607998486),(1403,6899902032168378056819),(1416,3579064711049474424854),(1417,3579064711049474424846),(1418,1288061931168702486),(1420,85772108693537),(1422,122059750596747),(1423,3579082729849385910298),(1424,1562812850090295378),(1425,4464630027625762603033),(1426,16980394189),(1428,131953878499355),(1429,2066283061724913549334),(1430,3247018808627060539418),(1431,842273745968119942),(1441,1035949974046195912),(1443,106114483224733),(1445,1121528813870096557),(1448,1288077325875019802),(1450,9298023790046486437952),(1451,139104396001467),(1452,12987052816778924843040),(1454,1121530463808970968),(1455,1035949974046179403),(1457,126458737066189),(1458,106115020071065),(1461,190221686227003),(1466,1013431976244936864),(1472,123709823844512),(1478,1013431975707648145),(1480,1117015860944019485),(1486,1540340479806816278),(1489,16711999710),(1491,4612231017209721741341),(1493,114860719424487788795879453),(1494,12214263831),(1496,1139544860908806301),(1506,4381495706021261461097490666356870),(1529,106115489833105),(1532,1121528813870317752),(1536,3579082725447983906838),(1541,1085493969201578154),(1544,123156644888609),(1558,11806479192865622130720),(1559,11806479192865622065184),(1572,12617998490),(1574,37782510927659966658904096),(1584,1035949974650224842),(1599,1288077325875019790),(1605,136905372598473),(1612,15503540393),(1613,16980222122),(1614,12987052816778589241376),(1616,4243192538101029683222),(1618,138554573111420),(1619,1540294300385599510),(1624,3394592767815082098710),(1632,1558308698827866138),(1635,139),(1637,12987642818567015628832),(1638,16711925943),(1640,123155772538913),(1645,12550815898),(1649,11806479223652350337056),(1650,1392785),(1651,9150422813657874776121),(1655,102816485294234),(1656,103366643761299),(1657,1974477),(1659,869296444452053046),(1660,157232310493198),(1668,837768498281513018),(1671,1135039063399309484),(1675,11409399883),(1682,128108541304966),(1683,1080990366487117992),(1685,1540279456911474743),(1688,106114483200153),(1689,190221686292539),(1691,16175087789),(1692,10200997911),(1705,102816753819818),(1706,12416532649),(1712,1008908581582118970),(1713,16980517096),(1716,414376249654509590),(1718,76170628670472686065156252),(1720,51989713904173907562283144),(1721,1080969473349779489),(1725,138553297805468),(1726,9298172445125053251740),(1730,4611978784842518364182),(1735,4464630030378232930359),(1736,1441254689458290720),(1740,111830250545370408717606967),(1741,1392655),(1743,136905372598441),(1750,1117015865776078881),(1751,1851531),(1755,15101149329),(1757,4243165515952637394966),(1759,9150404799260976144438),(1761,1117015863091470423),(1763,9150666030035837517881),(1764,136354475475033),(1775,102266795638811),(1778,131956831944768),(1779,896308694488260742),(1797,98417700552850),(1799,1139544861244358813),(1800,4464634546622243987481),(1801,1135039062660710570),(1805,12618581815962226065430),(1809,1540283),(1810,85772310077578),(1812,128103306305670),(1816,1558308698827866171),(1820,34759827380688225944551450),(1824,15839543483),(1830,1116978477884440669),(1833,914334090999971996),(1836,12987016787981905428497),(1837,12953518113),(1852,138553901154417),(1853,16175136993),(1854,123158188458017),(1856,11437499272096421175318),(1857,1022419932166848682),(1859,810742502202212376),(1862,103366643785875),(1869,102264782405655),(1870,12215058455),(1873,1035926881885814886),(1876,102266795671575),(1878,1396163716999208998),(1880,8264983604474263158880),(1882,1445703312832987162),(1884,123617129618052973334986786),(1887,1558357079218643003),(1889,1035911484024561697),(1891,16980517072),(1900,1360007),(1902,1499271),(1908,64475265903537215234865257122017591328),(1916,16174915754),(1917,1414163272302805007),(1923,1085495066498539680),(1924,4612231017211802427480),(1926,105563586494497),(1928,1085493969134469290),(1930,128108541165738),(1932,837755299107913761),(1933,1035907086716248113),(1940,916151800548050767197394845712),(1941,106115221364881),(1943,157239759822880),(1948,517967838720778290),(1952,1085497263374172312),(1958,4243147501553120968726),(1959,138550948364315),(1963,135801967935574),(1964,4612208489316382900256),(1966,86447494099212237502341152),(1970,837753100084912186),(1975,131956831895610),(1982,136355549855864),(1984,842273747645841542),(1985,12886179873),(1986,131956832206944),(1987,1035911485299933273),(1992,12282200097),(2001,136355616964781),(2002,8486502164842085818465),(2003,65288783368158364753363089),(2004,3579082729848849309755),(2008,123158188490785),(2009,16980517065),(2014,102814874558598),(2016,1022419930287661190),(2027,1288131758478589974),(2034,1288061931168702478),(2052,34759827313132582266470426),(2056,3210102804680527839261),(2060,369335855334293518),(2061,1288077326546059289),(2063,16175169681),(2065,2312442301262406305528384630046738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1fc43fd86730089 0x4340bf88768183 0x262c489804500ba 0xebc3a087471216) (w 0x54c05e80c104fe 0x3d47d340bd8156 0x1d4c07c8477105a 0x272424a8f4d00ce)) (q (w 0x1c444e68009008a 0x3060a982ff0612 0x174089891f10ed 0x2f404e80c1008a) (w 0x27c05581530176 0x23a4059405d801e 0x2ae441889910ce 0x7d41688d391655))) (q (q (w 0xa2c34d80ab100a 0x2264441801102a6 0xa427080a48023 0x34ac0a8814d09a6) (w 0x12545a8810d1d5a 0x242c395876f008a 0x161c13f83af0e82 0x6ec15a40a59092)) (q (w 0x10c465880890a2e 0xf740228495021a 0x2746db845b0826 0x1d6c05287f308f6) (w 0x17404f801110de 0x2682052c005001e 0x244c6608527020e 0x1d0c48589950102)))) (q (q (q (w 0x694048808f0e82 0x20b402283690e36 0x1eb4422813704fe 0x2ae0a980110612) (w 0x20466085271341 0x1d043a18107132a 0xf8c1548091011e 0x20b413f83690e36)) (q (w 0x54c42281370fe2 0x54c05580452012 0x36fc0fa88848123 0x12540338431018a) (w 0x2744ad804507ba 0x2940a9809108f6 0x174007809f0022 0x129c4ab4011800a))) (q (q (w 0x2745ce845c80bb 0x145439884130eee 0x2734086858f1d02 0x248c24a805d015e) (w 0x14ac0098dad12ae 0x4e0028011033e 0x3e4404a812b089d 0x14008801300a6)) (q (w 0x1fcc0e0881080a7 0x3a0451b8f2880bb 0x62c227852307d6 0x246057828b0a56) (w 0x116c26a83e50151 0x24423d809d00ce 0x434533805d02a6 0x62c24a8053015e))))) (q (q (q (q (w 0x65c0c8819b0a56 0x4600280130022 0x270437e86790681 0xa2c02281131296) (w 0x221c1fb804110e2 0x10600880408027 0x116405f8259002d 0x255c450809d0a3a)) (q (w 0x1e8a00bc0050a2e 0x1ccc0eb89111d72 0x28bc3e083711e72 0xfac457863d1b32) (w 0x104c00b8db7089e 0xa2c2c78d8f1982 0x14ac24a8041015e 0x221c45680130316))) (q (q (w 0x4442688a307ee 0xad2008c0190b0e 0x1a2444240138a76 0xea00bc4dd1302) (w 0xad42274041813a 0x14e002818b0256 0x211c24a82e30be5 0x2840918045034e)) (q (w 0x25ec2098d370126 0x1444688990ffe 0x2246b0851280bb 0x4402e803c8123) (w 0x4064046893e807b 0x104c2f48045092a 0x11202ec7ff12f6 0x17602e888300e2)))) (q (q (q (w 0x8e40a98e390089 0x1ffc4bd841314fe 0x4401e805d00e3 0x254c36982c2807b) (w 0x256034835280bb 0x3dba04fc00507b1 0x172052c03d0022 0x9c202ec28b02a6)) (q (w 0x1740468a4d0596 0x4cc14581530612 0x2947be8f85013e 0x1ca201ec03d0022) (w 0xc2c350405d800a 0x112052c0650c3a 0xdac1388239051a 0x1f7c1d4879c8153))) (q (q (w 0x1d043a18937132a 0x23405440ab86d6 0xdac4a881530c1e 0x212054c8991206) (w 0x2ce4248045034e 0x2ee01e80a91136 0x2a4008809f00f1 0x11203cc0bb007a)) (q (w 0xdac27b40a98186 0x265475f85de8177 0xdd405ec7410472 0x9b425840bf985e) (w 0x142ef845d011a 0x1f7405286208183 0x1e0c4ca86d50f7a 0x104c06040a58f0e)))))) (q (q (q (q (q (w 0x3ac20280a51c62 0x2fc76e8859021e 0x2064022885b092a 0xbfc1898319062e) (w 0x18f446888570ffe 0x2ec513852506d6 0x44491801d10ee 0x1e444688db11ba)) (q (w 0x76002803d0c02 0x19f412f85b104c1 0x24dc3ef891d0d42 0x30b43a087430e8a) (w 0x2ec2928521003a 0x236c31e86011246 0x223401e88dd06d6 0x76008807911aa))) (q (q (w 0x18f41b5809b1eb1 0x3dbc65280111efa 0x3e1400e803d0022 0x157200ec011003a) (w 0x4400e8ac1097a 0x447be8903007b 0x51c047818480f3 0x38c07e80fb01ca)) (q (w 0x26e0f286c50502 0x143b68f5d0089 0x110c02240a59216 0x11e43b68827014a) (w 0x128409d40a5800a 0x3e40f580ed0183 0x21b420b84191bce 0x29ec305845b162a)))) (q (q (q (w 0x1d0411c808d1216 0x11e41d68a690e36 0x7044038edd0286 0x3e41e140c3800a) (w 0x38403e813b03a6 0x1f60a1816302ca 0xf5c1a8808f03a5 0x1f4379890b126e)) (q (w 0x17ac2508aa30a2e 0x9dc73d86170822 0x209c0e088070186 0xbfc1898319062e) (w 0x210c0a1847911da 0xf5a03ecedd1136 0x1d0448589371df6 0xaec442807d0756))) (q (q (w 0x29403988430286 0x4401e889b1f46 0x95201ec01d00f2 0x1441d88ff036e) (w 0x2084259887e80fb 0x253c39f812b1dba 0x1ffc6d78f6f0086 0x2c8c0224043800a)) (q (w 0x207a052cf6f02a6 0xda402185fd00fa 0x2f453440439ede 0x207c0fa8f1b075a) (w 0x1cfc02280990bfa 0x10c15d81331dba 0x1ffc6d78153014a 0x4401e8ca51ede))))) (q (q (q (q (w 0x1b201ec079003a 0x185c0e38e29013a 0x3b7423c85e51cf6 0x2fc7ab4043800a) (w 0x1b61b581530d6e 0x74c30f80690a29 0x1f7c03283510d42 0x26a032c73713da)) (q (w 0x9dc03287430dfa 0x185c0dd85e1100a 0x10c0a9806d0bca 0x180417f8311062a) (w 0x11e41b5886711d2 0x10e41282e91106 0x1d044ca89371755 0x112032c7430fbe))) (q (q (w 0x1d0448581532036 0x1ffc4128043185a 0x4400e8899007a 0x1be40518fe48087) (w 0x145c35287e70e0a 0x17842f584a11546 0x50c03281a50c2e 0x1db40e08841100a)) (q (w 0x22641b584790086 0x10e002801d007a 0x16a032c14b0755 0x1f5c38280451d36) (w 0x204473d85ad0cfa 0x16e31e869b19ce 0x2674036c4950089 0x143b6882f0c7a)))) (q (q (q (w 0x1f62f0806480f3 0x10c00e807900b5 0x145c05d405b807a 0x20c26a8aa302a6) (w 0x54c12f407988f2 0x16a041c3fb04c2 0x10c00e803d00f2 0x16e002876c8087)) (q (w 0x1e60a980bf0089 0x207c03c81c11e35 0x331c39f80990bfa 0xc2418c81331dba) (w 0x20a03ccf7d0ffe 0x24dc48e867d0c06 0x12b43a087450856 0xdfc6168a3300ca))) (q (q (w 0x18f47b7836b00f2 0x7401e80431efa 0x1574450401d8022 0x12f40388871013e) (w 0x221c00887ff164a 0x379400e88af115a 0x221a01ec011003a 0x74456803d0152)) (q (w 0x1eec03686208087 0x1452032c8ad0c7a 0x182c209806d1642 0x19437e8185011a) (w 0xfdc456803d0c7a 0x446f280431142 0x982032c005003a 0x1a7c5b580470842))))))) (q (q (q (q (q (q (w 0x204c28b83ed09d6 0x13543b68aa30b06 0x24745d5867b1062 0x1bfc39b89ed0fbe) (w 0x1423c863d0dfa 0x19f408e867a808f 0x1e0c3b6891d1026 0x1b45d385151062)) (q (w 0x614046860b0826 0x1942c480470306 0x22b401e863d110e 0x22841fb88a70bfa) (w 0x740088de50086 0x7fc4af401d800a 0x60c4e886ba807b 0x21bc4df87411216))) (q (q (w 0x23c0374043800a 0x1db423c807a808f 0x408c1704065800a 0xf4362406d861a) (w 0x1b408481050192 0x21ba01ec151029a 0x22400288230766 0x226400e88230086)) (q (w 0x10e00280111ede 0xeac67183790079 0x116a01ec7470e62 0x11e404688110a72) (w 0x11403a8c7f00b6 0xf436987771316 0x21bc424888f0112 0x22647b78893001a)))) (q (q (q (w 0x7c3ed403d800a 0x1cc41783ab0e82 0x19200fc89b1092 0x11403f8b511216) (w 0xf443785fd003e 0x3dbc449800d0eb6 0x74021889b1132 0x194c543401f8022)) (q (w 0x3b1c7d985a70a7e 0x11417c894c807b 0x219c47488db1722 0x1692021c1531106) (w 0x19600280031102 0x12f401e88410086 0x3df42f4882319e6 0x1542021c0051206))) (q (q (w 0x1e4467c81a5014e 0x147c04082f90e86 0xecc6ef406d86d2 0x1b4416406f8112) (w 0xf443c88450fe2 0x17a480f8309139a 0x211402387f0807b 0x434083810b0e92)) (q (w 0x2c4458987990afa 0x185c22f8c9d1256 0x3ad44df404789ba 0x407c01e804710ee) (w 0x7c00685e900de 0x1ff201ec045003a 0x19423f84f3081a 0xf4023c5e91102))))) (q (q (q (q (w 0x282a01ec01d0022 0x4f2032c94f0bfa 0x3e1402280d50ce6 0x44099801d0086) (w 0xfca036c01f02a6 0x1acc249863b09fe 0x1bfc1b18065123a 0x1140868b510552)) (q (w 0x54c184806d0006 0x10c006803d0266 0xf6008801d003e 0x347a780870089) (w 0x27dc02b80448087 0x17f447e800d0086 0x4400e803d11ee 0x10742bd86a4807b))) (q (q (w 0xc1418080ad04a2 0x4fc6008aef0fbe 0x252c08686fd1b0a 0x54c022800d1106) (w 0x7443388db0aaa 0x7c01e836b0d36 0x108418540438c02 0x147462680071f52)) (q (w 0xc5c1848313108a 0x13740fb84dd06d6 0x21dc4e6808a800f 0x74021800d000e) (w 0x114300801f007a 0x1bf4797860a800f 0x201411580810826 0x16c0e088411c9a)))) (q (q (q (w 0x220c0a9890f104a 0x10e002847906d6 0x20b46bd8b5f0455 0x1284184805b1546) (w 0x1423c869b05a2 0x20b41b987f080af 0x3a74086805b0382 0x15c6168d850e86)) (q (w 0x208c6798043008a 0x4400f803d003a 0x112003c005000e 0x147441181330d12) (w 0x7c01e836b1f0a 0x7400880071efa 0xcc6c24043800a 0x10c16c81330612))) (q (q (w 0x7400880071efa 0x19ea003c03d003e 0xfbc2c68b590096 0x2c4448e878f0606) (w 0x1bfc48582c5165a 0x1144a584dd021a 0x228c00e882310e2 0x4445388ad110e)) (q (w 0x7e002800707ee 0x22bc00f80471141 0x7e0038011003a 0x3443881450089) (w 0x204a01ec8870a3a 0x2a8c11d854500b6 0x2d0c63083dd07a2 0x10e00284790906)))))) (q (q (q (q (q (w 0x128459680ef1025 0x144c28b8aa309aa 0x1b3c4dc80430826 0x252c37e86ff13da) (w 0x33cc411804510e2 0x7c34d803d1142 0x4445388ad110e 0x1400e800707ee)) (q (w 0x1e00380111bca 0x2d4024804d00b9 0x255c7c2847d013a 0x67c0c580111cfa) (w 0x704761401d800e 0x11ec562401f857e 0x140c5844f1042 0x140e0842c807b))) (q (q (w 0x10c0e08d728087 0x7400f85fd007a 0x7600381970022 0x7e2898d170d49) (w 0x2b1405a8fa51141 0x10b423e809d04e6 0x62c00e88ad1bca 0x1e0028011000e)) (q (w 0x333200ec0051745 0x1f44b9403d800a 0x2d741b582ff0c76 0x10e004888517f2) (w 0x1732023c0050ec9 0x6fc4a089a7132e 0x370c17688368093 0x6d467b83b68097)))) (q (q (q (w 0x22144168661072e 0x3d3404287531d3a 0x211444189c9092a 0x2da026c54900a2) (w 0x114026811309ba 0x1362c3854900a2 0x2fcc3b784bb0fe5 0x2cc24a897f1a56)) (q (w 0x15241d280450162 0x15e028886f1132 0x2252032cf091135 0x152402681a700ae) (w 0x3f5c5138ae280af 0x15c00c406d8a92 0x269c1cb806a80af 0x6d42d3846f08fa))) (q (q (w 0x14744168067110a 0x2c7c3a9808d0a2e 0x8c24a80351d3a 0x14443789c91bbe) (w 0xea011c0450a92 0x2343c7855308be 0x125465389290ede 0x8c086804d034e)) (q (w 0x15c2a48051008a 0x8e00284e7000a 0x203c5d385a11109 0x11400d882d092a) (w 0x21bc4418877025a 0x83200dc051074a 0x15dc0eb841f095a 0x3ce41aa8d6907e2))))) (q (q (q (q (w 0x54c24a81130862 0x11401ac28b021a 0x136011801b0b0e 0x4ac28b808907fd) (w 0x383a02bc0050e26 0x22431d889b072e 0x20445918e110902 0x114086849500ae)) (q (w 0x6c0268899111a 0x2e8c00284e70046 0x118c442401b800a 0x125c6b4402390ee) (w 0x25042e6404d81b2 0x15e0c58b4716ca 0x372448889b3194d 0x43472d805705fe))) (q (q (w 0x144057828b0a56 0x88401386de80cf 0x33441d881930efa 0x9e02880af00ce) (w 0x5a402f804900c9 0x22640d38895111a 0x1732013c01b004e 0xce419b8331046e)) (q (w 0x6c1d280271cb6 0x126423d81fc804f 0x140954049813a 0xaf412981d280cb) (w 0xd4c7188063043e 0x27b40c48e81152e 0x15dc38287330daa 0x329c65087790ee2)))) (q (q (q (w 0x14ac08684d50972 0x18e0a980af0516 0x19e002818b025d 0x19c28b8d8f0ef9) (w 0x14ac0c580631702 0x20ba035c051015e 0x6540c788110256 0x1ac037c0050fe6)) (q (w 0x6c013818b0092 0x1c60b8808880d7 0x13c58c83391175 0x19ac0318b8100ce) (w 0x9c024806f00d6 0x9e00d80510316 0x1ddc51a854b194d 0x14ac72d82df05fe))) (q (q (w 0x2102027c051015e 0x2d2c1c985ad07a6 0x32642e680591e0e 0x2a5c1a681430472) (w 0xa1439687d70e6e 0x2b2c17f83631d02 0x62c1458e5b0772 0x14ac02880af021a)) (q (w 0x5a202cc0270036 0x223402bcf1900ae 0x179202cc01b00b2 0x164013801b0316) (w 0x3a8a00dc00509ce 0x2d9469881b51282 0xcc411b8e86804f 0x396c1d28339066e)))))))) (q (q (q (q (q (q (q (w 0x20845a3840680b3 0x17f472d818b0326 0x107c04a872080c7 0xd546b487370aee) (w 0x1bf426b84db1e72 0x4345a88113092a 0x144099828b008a 0x19e00d81531f0a)) (q (w 0x2474111858d1271 0x146428e83ef013a 0x2c442b286ff0a36 0x4345a88145165a) (w 0x1d947be804501aa 0x54c7c2813300ce 0x19e002801b00a2 0x35c4031802705dd))) (q (q (w 0x13c3b28f7d1f4a 0x2740a9828904e6 0x62c0cc805f10b6 0x2bc295810d0036) (w 0x3e14002805100ce 0xcc30640278036 0x1423e8040809f 0x17e1cb84a28083)) (q (w 0x3c52031c153009d 0x185c30c84830baa 0x26f4033c45f07ba 0x140228dc91996) (w 0x20141b9884080d7 0x198c0368b590072 0x1bf4020806b05da 0x2d44485878f021a)))) (q (q (q (w 0x54c0318765008a 0x1402880270036 0x3c5411c83c28073 0x18e2518d6306c6) (w 0x54c022810d0072 0xe6013801b00a2 0x1ae01c80511bbd 0x4ec3cd802d1db1)) (q (w 0xbb453683a105aa 0xb667b8f2b076a 0x1402885610061 0x3e40168e9c8063) (w 0xc4011802d80a2 0xb1c0138009008a 0xc6028801b0072 0x2602880090059))) (q (q (w 0xe4422f809703e1 0xed40048d631d8e 0xb1c0288e9d19ee 0x19c58840098036) (w 0x296c4e48009137a 0x1ac01886bb0eca 0x9c00d80510072 0xb64918009800a)) (q (w 0x24028804f10ed 0x3bc5964031805a 0x57c176804b1032 0x2d4437f86cf11b6) (w 0x237201cc05110ee 0xe441b837300c6 0x1fec0868b510dfa 0x21dc3b28041008a))))) (q (q (q (q (w 0x6c00488d500a2 0x140188027005a 0x17340208c108013 0x1440c582c71596) (w 0x24013801b005b 0x240288ea88013 0xc600d8f6e804f 0xbb440840398012)) (q (w 0x22640d380b102ee 0x223402880270eca 0xe2025c0050012 0xb600d804b005a) (w 0x18f41da887b1131 0x12e352869f06c6 0x17c4bd84130121 0x6c01687ff0012))) (q (q (w 0x1784025404f8072 0x14742a8845f0c2e 0x1f7c3c7804f1136 0x223437e890b13da) (w 0x241448039005a 0x112025c0510036 0x117c7eb82ed15ba 0x12c0c3808d0076)) (q (w 0x24028886f004e 0x15c0028039005a 0x4ca004c009111a 0x9e00d80510066) (w 0x349c54b836308d5 0x3f5c04486fd0e6e 0x240e1894100ca 0x3fc7be402d8036)))) (q (q (q (w 0x6c01a815301a6 0xfc439040358516 0x230c20f8069095a 0xd546b4843106a6) (w 0x44c24a87370f76 0xd403881830dfa 0x24145802d008a 0x9c00d82c70062)) (q (w 0x9e00d80510266 0x1c4c6be81ad0919 0x4dc0e18cf70b42 0x14407c80331d3a) (w 0x1400d82c70012 0x2bbc46283c2805b 0x11ac28b8d0f06c6 0x22469385a10e26))) (q (q (w 0xc40e1894100ca 0x24016801b058e 0x17f407888208067 0x74438b875e806b) (w 0xa41fe82290b22 0xc3c11d81210d02 0xd440f8f87072a 0x247437686cf1372)) (q (w 0x1147be894b0dfe 0x1d9401680330266 0x9c018801b00a2 0x5c40104027800a) (w 0x8623c8051037a 0x2842ea8d251591 0x39ec01d8f411e2a 0x11e400d80510bca)))))) (q (q (q (q (q (w 0xfc01080050012 0x9c004847919e6 0x168458c4021800a 0xac5004027926a) (w 0x2504693832f035a 0x159c6b68b19098e 0xa6002818b025e 0x62c030819504cd)) (q (w 0x144057852b021a 0x12400d812b0772 0xae002818b0012 0x2c646be84f90919) (w 0x12401380290056 0x24010818b058e 0x242f280050036 0x158a004c0210316))) (q (q (w 0x142b4401b800a 0x9e002845c8043 0x2d0a014c0051639 0x145c6402b800a) (w 0xc60028b62805b 0x2dd2019c0051af9 0x142844035800a 0xee00280928073)) (q (w 0x2b1201fc00504d5 0x140b04049800a 0x1600282548097 0x3e0a027c009000d) (w 0x1512002c18b000a 0x11e401080350362 0xd60048de48043 0x60a02bc9311381)))) (q (q (q (w 0x434498849501be 0x68a02fc2db004a 0x43402f85fd0002 0x17e16d80251ede) (w 0xaa428b83630561 0x1bdc24789311ad2 0x3dbc02780570506 0x10dc2994061821a)) (q (w 0x224440f40318062 0x13c03082ff060e 0xd8c59482a880c3 0x2ca402640638562) (w 0x4347b780630a2e 0x13602782db004a 0xbfc18388911041 0xc403085fd009a))) (q (q (w 0x13c16d805f004a 0xc60048077006a 0xc4a581530c51 0xb6c0128f6f0062) (w 0x113c0168f0c8007 0xc0028501093e 0x11c018804f0012 0x15c0124003809e)) (q (w 0x13a2002c28b05b6 0x142fe88fd06d6 0x246f28f6f0006 0x147438a82dc800b) (w 0x37941b585fd1262 0x140008e790012 0xc0048f851bca 0x2403b40059ede))))) (q (q (q (q (w 0x1e7447b4005800a 0x1bf400087370bfa 0xa2c00181831656 0xd416d8bad02a6) (w 0x80402940019ede 0x13c00280091f06 0x13c02380010316 0xe59288e28003)) (q (w 0x2341ee8413004d 0x26540c384d30a1e 0x1e643c787050ede 0x68415587f2800b) (w 0x36ec01783e100ba 0xf6c07a802b0826 0x117c449888f1092 0x367c68483331916))) (q (q (w 0x534002855108be 0x135c09483ff02a2 0x147424a84d51eca 0x226c4468d37018e) (w 0x467987ff0006 0xb6c012810d009e 0x3d3c24a816e800b 0x2282016c28b11ee)) (q (w 0x266c3ce402f88c6 0xa2c086802f1296 0x1b5a017c2db004a 0x177c2ed84130bc2) (w 0x24017802c8063 0x400287ff0006 0x11c16d8025009e 0x1044ab4003809e)))) (q (q (q (w 0x416d80090006 0x2243b5881c8007 0x145c086849507fe 0x12c0c582db004a) (w 0x33cc24f8aa308f2 0x11c02780010006 0x240088001809e 0xc00e80008007)) (q (w 0xe0dd80128003 0x2872002c48b0091 0x4099401180b6 0xb601e804e8027) (w 0x4e027801d0026 0x6844ca87dd1dd1 0x42c0478d330156 0x183c24a851d020e))) (q (q (w 0x21e442280450046 0x22141b580410fe2 0x4c0038cf311c6 0x21dc004887110de) (w 0x2400380470002 0x8ac209802a8047 0x238c442886f1af6 0x127c23c882d0036)) (q (w 0x4c004800719e6 0x8e0008023026e 0x4c01f88e30085 0x4437800910e2) (w 0xf400480070046 0xb40574007809e 0x3c32000c001000e 0x62c1f5844f0006))))))) (q (q (q (q (q (q (w 0x1e20a80008007 0x2322004c62f006d 0xe9443f8dc703c2 0x19d401b40138002) (w 0xae0cc80588047 0x2016c3870001 0x924000402f870a 0xfe0ab8000806b)) (q (w 0x2021c3810001 0xd6c000404582aa 0x12e1af80008093 0x2026c38d0001) (w 0xe0c000404f86c2 0x1661c5800080af 0x202dc1350001 0x33c4000405d93ba))) (q (q (w 0x1866a9800080bf 0x2031ce530001 0x3a3400040678d56 0x1ae741800080d3) (w 0x2036ceb10001 0x3f04000406f965e 0x1ce7de800080e3 0x203ac2170001)) (q (w 0x29e4000407793e6 0x1ee624800080f3 0x203eccdb0001 0x3904000407f91be) (w 0x20e5ab80008103 0x2042ce230001 0x2a0c00040899472 0x23e6c880008117)))) (q (q (q (w 0x2048caf70001 0xbf40004093864a 0x25e1238000812b 0x204ccbb10001) (w 0x33bc000409b8196 0x28e0688000813f 0x2052cf810001 0x8b400040a78802)) (q (w 0x60f080008153 0x9c2009c0131151 0x16c02781dd0142 0x8c6638035009f) (w 0x1dc0498aca80b7 0x234045405780ae 0x1d044858093830a 0x4cc6f28309011e))) (q (q (w 0x50404d85df00ae 0x16c01a87ff0146 0x1e3c72c890480af 0x2e433181851216) (w 0x2340508ae100e2 0x1c16382711c26 0x401240ab8282 0x4cc6f283090003)) (q (w 0xd402b80ab0146 0x24a02bc05b198e 0x33944ab40938282 0xec2056c0070157) (w 0x22c050809d00e2 0xd402b80ad0136 0x20f202bcf8500b6 0x12544be90111e36))))) (q (q (q (q (w 0x2740998de5021a 0x22c1b1804d011a 0xd42ef84130096 0x1e04660404b8ffe) (w 0x5040128133014e 0xd42ef84130096 0x11c00380250ffe 0x1ffc04d404b80ae)) (q (w 0x12e02b80470096 0x15c025802b00a9 0x111c763402b9f0a 0x12e01a808904e2) (w 0x15601a87ff1815 0x9422f810d0301 0x2a430c808d0cc6 0x15e01a808b1e2a))) (q (q (w 0x1e3c3fc8087115d 0x9426e80a71216 0x13c0a0804b00ae 0xd40518055198e) (w 0x366c0c240578056 0x2d643cc8705010f 0x15c442851d004a 0x331c02a804f0282)) (q (w 0xd4051802b0096 0xdc5458c0a80af 0x15e015803500ae 0xd8c51385e10df5) (w 0x3c540548613011a 0x21601a808b010a 0x2144e680011141 0x331c02a804f0282)))) (q (q (q (w 0x12c46e8877006a 0xfc41f0843a8003 0x5340a885250a42 0x33042878e1b09a6) (w 0x1bf437f89ed1372 0x104c08680a7092a 0x11c54585df004a 0x215c46e8001006e)) (q (w 0x15c43b88d511a2 0x6015804b006a 0x40c5807f0155 0xec0514001806a) (w 0x2302015c0351dba 0x23745138031092a 0x1241b18f850106 0x36bc03780a500da))) (q (q (w 0x1ffc01a80011dba 0x400680010056 0x1a2000c001007a 0x23a00ac01500b2) (w 0xae0998de50612 0x1a02018c22f04dd 0x30440982d109ca 0x2c45385af0062)) (q (w 0x38946aa809d019e 0x1643d9827102b2 0x16c1b1802d009a 0x326c00380a3198e) (w 0x24740008025006a 0x2e48587410dfe 0x564156853b0131 0x21a018c05f0092)))))) (q (q (q (q (q (w 0x27a400980310016 0x16c0a08001000e 0x16a005c035198e 0x14a451d40138126) (w 0x3294015801f0086 0x1f7c3a08363006a 0x4c37e890b13da 0xd4051805b0282)) (q (w 0x2402440138016 0x26c01a80230026 0x401a8f110016 0xe00380028013) (w 0x1fc0108065089d 0x24001818b0082 0x1ac1dd400b8002 0x14a009c035058e))) (q (q (w 0x1c405083230a6a 0x2c04d80131f06 0x240c580010006 0x44227400980b6) (w 0x6a002c18b000a 0x1ec005c4470d5a 0x2c01840118116 0x106424f80110116)) (q (w 0x10cc040809b006e 0x400480350bbe 0xd4788400b8ffe 0x24023800b0002) (w 0x81c6aa82f28013 0x1340168e2500ea 0x2f12005c0350092 0x6c06780611af6)))) (q (q (q (w 0x704712815900ea 0x4623c80650942 0xbc1bb8b231d0d 0x71c01040138282) (w 0x140088ce50026 0x9a4005809b14f6 0x28c052806f0092 0xf404084331b5e)) (q (w 0x3b74028800d0ffe 0x601a80090002 0x27c0008c990029 0x172004c0350122) (w 0x2404d80370b3e 0x2600080190002 0x22bc4508b55133d 0x21dc29789808017))) (q (q (w 0x220c442882d1392 0xc2450982a8801b 0x434513800b002e 0x27c3a7859c8017) (w 0x40048c9900fa 0x2c0064009806a 0xc7d8400b804a 0x13403b4003800e)) (q (w 0x11401f81eb15c2 0x382c2178026800f 0x12402f809700c6 0x326403a400d80f2) (w 0x1c0068095005a 0xd40048001042a 0xdc4bc87968027 0x1c0068013002b))))) (q (q (q (w 0xd40048001042a 0x410a80728027 0x71c0198038802f 0x11e412b80290022) (w 0x85477c8ce51932 0x2c00480350002 0x5c006836300ce 0x326400480a30096)) (q (w 0x2e00080350026 0x1c00180150019 0xd40048001042a 0x5c7d840038016) (w 0x62c001807f000a 0x6401a80090016 0x74000800f0002 0x2))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h45 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u109 := (R u45 Z2276 45)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3914,(R u1 Z8 1),(R u1 Z8 1)⟩,Z937,(R u98 Z1827 98),Z2859⟩,⟨⟨Z262,Z4047,Z262,Z262⟩,(R Z1205 u23 23),Z2052,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u15 Z519 15),Z4166,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1395,Z2268,Z3464⟩,⟨(R (R u15 Z746 15) u47 47),Z1529,(R u98 (R u82 Z2583 82) 98),Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4070,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,Z1273,(R (R (R Z2116 u97 97) u107 107) u109 109),(R (R Z3199 u61 61) u64 64)⟩,⟨Z590,Z1424,(R u45 Z2335 45),Z3546⟩,⟨Z789,Z1551,Z2636,Z3773⟩⟩,⟨⟨⟨Z158,Z3959,Z158,Z158⟩,(R u117 (R u87 Z1053 87) 117),(R u98 Z1950 98),Z2972⟩,⟨⟨(R u1 Z415 1),(R Z4115 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3319⟩,⟨Z618,Z1443,(R Z2376 u109 109),Z3614⟩,⟨Z821,(R u34 (R u1 Z1668 1) 34),Z2682,Z3841⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4010,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),Z2025,Z3013⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,(R (R Z1364 u31 31) u59 59),Z2231,Z3395⟩,⟨Z693,(R (R Z1499 u95 95) u125 125),Z2479,Z3661⟩,⟨(R u18 Z890 18),Z1766,Z2753,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3918,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u87 Z949 87),(R u98 Z1837 98),(R u55 Z2865 55)⟩,⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,Z2056,Z3111⟩,⟨(R u15 Z529 15),Z1401,(R Z2273 u107 107),Z3489⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1534,(R u55 Z2595 55),Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z986 18),(R u34 Z1918 34),Z2942⟩,⟨⟨Z374,Z4075,Z374,Z374⟩,Z1282,(R u34 Z2125 34),Z3221⟩,⟨Z598,Z1428,(R u45 Z2339 45),Z3561⟩,⟨Z793,(R (R Z1628 u31 31) u64 64),(R Z2645 u119 119),Z3813⟩⟩,⟨⟨⟨Z172,Z3985,Z172,Z172⟩,(R u117 (R u87 Z1064 87) 117),(R u103 Z1989 103),Z2990⟩,⟨⟨(R u1 Z423 1),(R Z4120 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3325⟩,⟨(R u45 Z628 45),Z1447,Z2435,Z3619⟩,⟨(R Z825 u79 79),(R u34 Z1716 34),Z2693,Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4014,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2031,(R u127 Z3045 127)⟩,⟨⟨(R Z484 u2 2),Z4149,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1370,Z2236,Z3418⟩,⟨Z700,Z1503,(R Z2485 u128 128),Z3690⟩,⟨(R u82 Z902 82),(R u103 Z1791 103),(R u117 Z2781 117),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z960 87),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u15 Z305 15),Z4058,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1259,(R u45 Z2065 45),(R Z3118 u128 128)⟩,⟨Z546,Z1406,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3496⟩,⟨(R u15 Z780 15),Z1539,Z2604,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3946,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R u98 Z1936 98),(R Z2959 u125 125)⟩,⟨⟨(R Z402 u88 88),(R Z4081 u107 107),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1287,(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z607,Z1433,Z2355,Z3578⟩,⟨Z797,Z1644,Z2655,Z3821⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3989,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1077 18),(R u103 Z1999 103),Z2995⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),(R (R Z2195 u47 47) u59 59),Z3335⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R Z1471 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R u117 Z2732 117),Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4035,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R u103 Z2041 103),(R u127 Z3057 127)⟩,⟨⟨Z492,Z4154,Z492,Z492⟩,Z1387,Z2242,Z3439⟩,⟨Z716,Z1509,(R Z2511 u53 53),Z3718⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R u117 Z2788 117),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3931,(R u1 Z89 1),(R u1 Z89 1)⟩,Z967,(R u117 (R u103 Z1894 103) 117),(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨(R u87 Z332 87),Z4063,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1265,Z2088,(R Z3123 u128 128)⟩,⟨(R (R Z564 u79 79) u107 107),Z1413,(R u45 Z2330 45),Z3508⟩,⟨(R u15 Z784 15),Z1545,Z2624,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u98 Z1943 98),(R Z2964 u125 125)⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,(R u18 Z1296 18),(R u98 Z2148 98),(R u127 Z3258 127)⟩,⟨Z614,Z1439,Z2370,Z3593⟩,⟨Z817,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2678,Z3833⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4000,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),(R (R u103 Z2008 103) u119 119),Z3003⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,Z2227,Z3352⟩,⟨(R (R Z666 u79 79) u109 109),Z1481,Z2466,Z3642⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,(R u103 Z2045 103),Z3087⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1391,Z2262,Z3458⟩,⟨Z720,Z1515,(R u34 (R u18 Z2557 18) 34),Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1812 34),Z2795,(R Z3907 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3915,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z938 u23 23),(R u98 Z1828 98),(R u55 Z2860 55)⟩,⟨⟨Z287,Z4048,Z287,Z287⟩,Z1235,Z2053,(R Z3097 u64 64)⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1398,Z2269,Z3465⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1530,(R u98 (R u82 Z2586 82) 98),Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),(R u34 Z1912 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z356,Z4071,Z356,Z356⟩,Z1274,Z2117,(R (R Z3200 u61 61) u64 64)⟩,⟨Z591,Z1425,(R u45 Z2336 45),Z3553⟩,⟨Z790,Z1552,Z2640,Z3774⟩⟩,⟨⟨⟨Z159,Z3960,Z159,Z159⟩,Z1057,(R u103 Z1985 103),Z2977⟩,⟨⟨(R u1 Z417 1),(R Z4116 u107 107),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),(R u98 Z2158 98),Z3321⟩,⟨(R u15 Z621 15),Z1444,(R Z2377 u109 109),Z3615⟩,⟨Z822,(R u34 (R u1 Z1669 1) 34),Z2690,Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),Z2026,Z3015⟩,⟨⟨Z460,Z4146,Z460,Z460⟩,(R (R Z1366 u31 31) u59 59),Z2232,Z3412⟩,⟨Z694,Z1500,(R Z2482 u128 128),Z3665⟩,⟨(R u18 Z894 18),(R Z1769 u39 39),Z2767,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3920,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z950 87),(R u98 Z1838 98),(R u55 Z2866 55)⟩,⟨⟨(R Z298 u66 66),(R Z4054 u107 107),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1248,Z2057,Z3112⟩,⟨(R u15 Z530 15),Z1402,(R u45 Z2283 45),Z3491⟩,⟨Z777,Z1535,Z2597,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3942,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,(R u34 Z1922 34),Z2947⟩,⟨⟨Z377,Z4076,Z377,Z377⟩,Z1283,(R u34 Z2126 34),Z3222⟩,⟨Z599,Z1429,Z2341,Z3572⟩,⟨Z794,(R (R Z1629 u31 31) u64 64),(R Z2646 u119 119),Z3816⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,(R u117 (R u87 Z1065 87) 117),(R u103 Z1991 103),Z2991⟩,⟨⟨(R u1 Z426 1),(R Z4121 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),Z2174,Z3327⟩,⟨(R u15 Z630 15),Z1453,Z2448,Z3620⟩,⟨(R Z826 u79 79),(R u34 Z1719 34),Z2696,Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4015,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R Z2034 u39 39),(R u127 Z3049 127)⟩,⟨⟨Z486,Z4150,Z486,Z486⟩,Z1371,Z2239,Z3432⟩,⟨Z701,Z1504,(R Z2486 u128 128),Z3697⟩,⟨(R u82 Z903 82),(R (R Z1796 u97 97) u107 107),(R u117 Z2782 117),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u87 Z961 87),Z1852,(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4059,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1260,(R u45 Z2070 45),(R Z3119 u128 128)⟩,⟨(R (R Z560 u79 79) u107 107),Z1407,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3498⟩,⟨(R u15 Z781 15),Z1540,(R u55 Z2606 55),Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3947,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R Z2960 u125 125)⟩,⟨⟨(R Z403 u88 88),Z4085,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1288,(R u34 Z2135 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z611,Z1436,Z2367,Z3579⟩,⟨Z814,(R (R Z1653 u88 88) u95 95),Z2656,Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3995 u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),(R u103 Z2002 103),Z2997⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),Z3337⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1473 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3637⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R u117 Z2733 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4036,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u103 Z2042 103),(R u127 Z3062 127)⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R Z1388 u95 95),Z2247,Z3451⟩,⟨Z717,Z1510,(R u117 Z2525 117),Z3719⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R u117 Z2789 117),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3932,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,Z1905,Z2912⟩,⟨⟨(R u103 Z333 103),Z4064,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1267,Z2100,Z3177⟩,⟨Z565,Z1414,(R u45 Z2331 45),Z3521⟩,⟨(R u15 Z785 15),Z1546,Z2630,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1046 u23 23) u53 53),(R u98 Z1944 98),Z2965⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z615,Z1440,Z2371,Z3595⟩,⟨Z818,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2679,Z3835⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4005,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1088 18),(R (R u103 Z2009 103) u119 119),Z3004⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,Z2228,Z3355⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1495 u95 95) u125 125),Z2468,Z3644⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z244,Z4043,Z244,Z244⟩,Z1199,(R u103 Z2046 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u15 Z513 15),Z4163,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1392 u95 95),Z2265,Z3460⟩,⟨Z722,Z1516,(R u34 (R u18 Z2560 18) 34),Z3726⟩,⟨Z917,(R u34 Z1813 34),Z2805,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z940 u23 23),(R u98 Z1829 98),(R u55 Z2862 55)⟩,⟨⟨Z288,Z4049,Z288,Z288⟩,Z1236,Z2054,Z3101⟩,⟨(R u15 Z524 15),Z1399,(R Z2270 u107 107),Z3467⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1532,(R u98 (R u82 Z2587 82) 98),Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z982 18),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z357,Z4072,Z357,Z357⟩,Z1277,(R u34 Z2119 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z594,Z1426,(R u45 Z2337 45),Z3559⟩,⟨Z791,Z1606,(R Z2641 u119 119),Z3789⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3983,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u117 Z1058 117),(R u103 Z1986 103),Z2978⟩,⟨⟨(R u1 Z420 1),(R Z4117 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R u98 Z2160 98),Z3323⟩,⟨(R u45 (R u15 Z622 15) 45),Z1445,(R Z2380 u109 109),Z3616⟩,⟨Z823,(R u34 Z1714 34),Z2691,Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2028,Z3016⟩,⟨⟨Z472,Z4147,Z472,Z472⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3415⟩,⟨Z695,Z1501,Z2483,Z3666⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1778 103),Z2768,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u98 Z1839 98),(R u55 Z2869 55)⟩,⟨⟨Z300,Z4056,Z300,Z300⟩,Z1251,Z2063,Z3113⟩,⟨(R u15 Z531 15),Z1403,(R u45 Z2285 45),Z3493⟩,⟨(R u15 Z778 15),Z1536,(R u55 Z2600 55),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R u34 Z1924 34),Z2948⟩,⟨⟨Z378,Z4077,Z378,Z378⟩,Z1285,(R u34 Z2128 34),Z3223⟩,⟨Z601,Z1430,Z2343,Z3574⟩,⟨Z795,(R (R Z1630 u31 31) u64 64),Z2647,Z3817⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,(R u117 Z1069 117),(R u103 Z1993 103),Z2992⟩,⟨⟨(R u65 Z434 65),(R Z4122 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),(R (R Z2191 u47 47) u59 59),Z3328⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R Z1469 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3632⟩,⟨(R Z827 u79 79),(R u34 (R Z1729 u2 2) 34),Z2697,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z1167 87),(R u103 Z2039 103),(R u127 Z3051 127)⟩,⟨⟨Z488,Z4151,Z488,Z488⟩,Z1375,Z2240,Z3434⟩,⟨Z711,Z1506,(R Z2487 u128 128),Z3704⟩,⟨(R u82 Z906 82),Z1799,(R u117 Z2783 117),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z962 87),(R (R Z1875 u39 39) u53 53),(R (R Z2908 u88 88) u119 119)⟩,⟨⟨(R u87 Z329 87),Z4061,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1262,(R u45 Z2076 45),(R Z3120 u128 128)⟩,⟨(R (R Z561 u79 79) u107 107),Z1411,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3505⟩,⟨(R u15 Z782 15),Z1541,(R u55 Z2613 55),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3950 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R Z2961 u125 125)⟩,⟨⟨(R Z404 u88 88),Z4087,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u18 Z1290 18),(R u34 Z2137 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z612,Z1437,Z2368,Z3589⟩,⟨Z815,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2665,Z3824⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3996 u107 107),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1082 18),(R (R u103 Z2005 103) u119 119),Z2998⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1331 82),Z2223,Z3339⟩,⟨Z650,Z1478,Z2462,Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R u117 Z2736 117),Z3863⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4039 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u103 Z2043 103),(R Z3068 u107 107)⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,(R Z1389 u95 95),Z2249,Z3452⟩,⟨Z718,Z1513,(R Z2538 u97 97),Z3721⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),Z2793,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3933,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z971 18),(R u34 Z1906 34),Z2921⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4065,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1268,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3196⟩,⟨Z575,Z1421,(R u45 Z2332 45),Z3524⟩,⟨(R u15 Z786 15),Z1547,Z2634,Z3767⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R u87 Z1051 87),(R u98 Z1948 98),Z2966⟩,⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),(R u98 Z2152 98),Z3317⟩,⟨Z616,Z1441,Z2374,Z3596⟩,⟨Z819,(R u34 (R u1 Z1663 1) 34),Z2680,Z3837⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4006,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1089 18),(R (R u103 Z2010 103) u119 119),Z3007⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1362 u31 31),Z2229,Z3384⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1496 u95 95) u125 125),Z2472,Z3649⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z249,Z4044,Z249,Z249⟩,Z1200,(R u103 Z2047 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u15 Z517 15),Z4164,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1393 u95 95),Z2266,Z3462⟩,⟨Z723,Z1527,(R u34 (R u18 Z2561 18) 34),Z3730⟩,⟨Z925,(R u34 Z1815 34),(R u63 (R u55 Z2811 55) 63),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3917,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u87 Z948 87),(R u98 Z1836 98),(R u55 Z2863 55)⟩,⟨⟨Z293,Z4050,Z293,Z293⟩,Z1242,Z2055,Z3105⟩,⟨(R u15 Z525 15),Z1400,(R Z2271 u107 107),Z3488⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1533,Z2594,Z3741⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z363,Z4073,Z363,Z363⟩,Z1280,(R u34 Z2122 34),(R Z3203 u64 64)⟩,⟨Z597,Z1427,(R u45 Z2338 45),Z3560⟩,⟨Z792,Z1617,(R Z2642 u119 119),Z3799⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3984,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u87 Z1063 87),(R u103 Z1988 103),Z2989⟩,⟨⟨(R u1 Z421 1),(R Z4118 u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1308 18),(R u98 Z2161 98),Z3324⟩,⟨(R u45 Z625 45),Z1446,(R u127 (R u103 Z2416 103) 127),Z3618⟩,⟨(R Z824 u79 79),(R u34 Z1715 34),Z2692,Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4013,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),Z2029,Z3017⟩,⟨⟨(R Z483 u2 2),Z4148,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1369,Z2235,Z3417⟩,⟨Z697,Z1502,(R Z2484 u128 128),Z3670⟩,⟨(R u82 Z901 82),(R u103 Z1779 103),(R Z2776 u53 53),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u98 Z1840 98),Z2897⟩,⟨⟨(R u15 Z302 15),Z4057,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1256,Z2064,Z3117⟩,⟨Z541,Z1404,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3495⟩,⟨(R u15 Z779 15),Z1538,(R u55 Z2601 55),Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R u98 Z1932 98),Z2953⟩,⟨⟨(R Z400 u88 88),Z4078,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1286,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z605,Z1432,Z2345,Z3575⟩,⟨Z796,(R (R Z1631 u31 31) u64 64),Z2652,Z3818⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,Z1076,(R u103 Z1997 103),Z2994⟩,⟨⟨(R u65 Z437 65),(R Z4123 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),(R (R Z2193 u47 47) u59 59),Z3333⟩,⟨(R u15 Z632 15),(R (R Z1470 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3633⟩,⟨(R Z828 u79 79),(R u98 Z1735 98),Z2699,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u103 Z2040 103),(R u127 Z3055 127)⟩,⟨⟨Z489,Z4152,Z489,Z489⟩,Z1381,Z2241,Z3437⟩,⟨Z713,Z1508,Z2488,Z3716⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R u117 Z2787 117),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3929 u107 107),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z963,(R u117 (R u103 Z1881 103) 117),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨(R u103 Z330 103),Z4062,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1264,(R u45 Z2077 45),(R Z3122 u128 128)⟩,⟨(R (R Z563 u79 79) u107 107),Z1412,Z2329,Z3506⟩,⟨(R u15 Z783 15),Z1542,(R Z2618 u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1021 u88 88),(R u98 Z1942 98),(R Z2963 u125 125)⟩,⟨⟨(R Z405 u88 88),Z4091,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨Z613,Z1438,Z2369,Z3591⟩,⟨Z816,(R (R Z1655 u95 95) u128 128),Z2670,Z3830⟩⟩,⟨⟨⟨Z194,Z3999,Z194,Z194⟩,(R u18 Z1083 18),(R (R u103 Z2007 103) u119 119),Z3001⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1332 82),Z2224,Z3341⟩,⟨Z652,Z1479,Z2465,Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),(R u117 Z2745 117),Z3864⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4041,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1196,(R u103 Z2044 103),Z3071⟩,⟨⟨(R Z510 u66 66),Z4157,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1390 u95 95),Z2261,Z3456⟩,⟨Z719,Z1514,(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),Z2794,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u34 Z1910 34),Z2922⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R Z4068 u107 107),(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,Z1271,(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R Z3198 u61 61) u64 64)⟩,⟨Z588,Z1423,(R u45 Z2333 45),Z3525⟩,⟨(R u15 Z787 15),Z1548,Z2635,Z3769⟩⟩,⟨⟨⟨Z148,Z3958,Z148,Z148⟩,(R u87 Z1052 87),(R u98 Z1949 98),Z2968⟩,⟨⟨(R u1 Z414 1),Z4101,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3318⟩,⟨Z617,Z1442,Z2375,Z3613⟩,⟨Z820,(R u34 (R u1 Z1666 1) 34),Z2681,Z3840⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4009,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),Z2011,Z3010⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2230,Z3385⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2476,Z3651⟩,⟨(R u82 (R u65 Z866 65) 82),Z1754,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z261,Z4046,Z261,Z261⟩,Z1202,Z2051,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u15 Z518 15),Z4165,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1394,Z2267,Z3463⟩,⟨(R (R u15 Z745 15) u31 31),Z1528,(R u98 (R u82 Z2577 82) 98),Z3733⟩,⟨Z926,(R u98 Z1826 98),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
