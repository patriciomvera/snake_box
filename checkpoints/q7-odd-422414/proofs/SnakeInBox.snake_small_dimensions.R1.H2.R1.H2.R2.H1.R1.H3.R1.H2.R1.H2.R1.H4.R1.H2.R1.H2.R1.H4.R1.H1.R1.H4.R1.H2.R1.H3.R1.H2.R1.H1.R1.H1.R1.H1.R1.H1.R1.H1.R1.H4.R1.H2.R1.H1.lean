import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685090997) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 47830433718279) (lf 68723570810909) (lf 1135043461982617780) (lf 105565599039546)) (node (lf 1482921) (lf 119860593516682) (lf 3162419) (lf 138553901154406)) (node (lf 26941189316623) (lf 1794261) (lf 3359091) (lf 26941189316623))) (node (node (lf 11208417415) (lf 100617260679318) (lf 1925327) (lf 12482723875)) (node (lf 50031738724379) (lf 9298010295745849426076) (lf 1711438235534524524) (lf 12885729344)) (node (lf 127005875364007) (lf 131955221397648) (lf 3473729) (lf 127005875364007)) (node (lf 35737416622097) (lf 106994141352965631956762658) (lf 3539325) (lf 35737416622097))) (node (node (lf 94568470126730) (lf 136901614297257) (lf 64329148424243) (lf 16107044899)) (node (lf 4093878299) (lf 811075) (lf 3162371) (lf 119860592590926)) (node (lf 15637881001) (lf 5973385299) (lf 3408215) (lf 15637881001)) (node (lf 106114751733905) (lf 128108608643271) (lf 9664225296) (lf 106114751733905))) (node (node (lf 1187857) (lf 103916399583387) (lf 68727597867123) (lf 128654538260526)) (node (lf 4362313753) (lf 1646665) (lf 3178789) (lf 14630559834)) (node (lf 3288703019) (lf 118211594469526) (lf 3359079) (lf 3288703019)) (node (lf 102816619585683) (lf 136904835915977) (lf 12482723864) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 31339772796951) (lf 68727060930637) (lf 117658213859356)) (node (lf 47832446984211) (lf 106115557187741) (lf 13872528070710125199416) (lf 119859250413626)) (node (lf 30239724216359) (lf 43435743043599) (lf 3506487) (lf 138554169589866)) (node (lf 1360113478899384334) (lf 1745053) (lf 3342709) (lf 1360113478899384334))) (node (node (lf 109962438189190) (lf 35737953558553) (lf 1695919) (lf 1335363)) (node (lf 6107127819) (lf 4362575921) (lf 16980549869) (lf 133053792796736)) (node (lf 8486322021408760414342) (lf 63228026216531) (lf 3293509) (lf 8486322021408760414342)) (node (lf 62126769446953) (lf 133056612294818) (lf 3441023) (lf 62126769446953))) (node (node (lf 3154255887) (lf 1116994424628740264) (lf 1666395641519685682) (lf 16644333688)) (node (lf 846763051944411276) (lf 1630279) (lf 3350935) (lf 131955220676686)) (node (lf 32438747488267) (lf 16443416787) (lf 3539287) (lf 32438747488267)) (node (lf 1466419) (lf 15504007335) (lf 9664503824) (lf 1466419))) (node (node (lf 12013707411) (lf 103366643826842) (lf 68727597867061) (lf 138550143057966)) (node (lf 352291) (lf 1908937) (lf 3211559) (lf 133055537627226)) (node (lf 11879686315) (lf 66526426865689) (lf 3309929) (lf 11879686315)) (node (lf 6863008549520194945170) (lf 136904835670185) (lf 14362001432) (lf 6863008549520194945170)))) (node (node (node (lf 1105927) (lf 1396146124410372118) (lf 139104127639725) (lf 128653330300956)) (node (lf 100065692762246) (lf 103916399599773) (lf 16712106216) (lf 131953878499386)) (node (lf 56628540137479) (lf 12322848423038629232654) (lf 3440955) (lf 136355683172466)) (node (lf 11879702695) (lf 6376087631) (lf 3449251) (lf 11879702695))) (node (node (lf 5033385995) (lf 66524279136281) (lf 62129722695729) (lf 14362632278)) (node (lf 102814874558603) (lf 106115490054320) (lf 1056863) (lf 14362001475)) (node (lf 3825606697) (lf 133605092925651) (lf 3342667) (lf 3825606697)) (node (lf 106114751783085) (lf 958565) (lf 9663873040) (lf 106114751783085))) (node (node (lf 3154239495) (lf 33539064422427) (lf 134706483585203) (lf 102266258800686)) (node (lf 1288081172219478030) (lf 56630151012359) (lf 3547567) (lf 119861129461846)) (node (lf 102816082665643) (lf 12617996333166656897046) (lf 3490139) (lf 102816082665643)) (node (lf 63225878454323) (lf 62129454243913) (lf 133050571571216) (lf 63225878454323))) (node (node (lf 12013756563) (lf 35738222026781) (lf 136905641320629) (lf 113261912113206)) (node (lf 1400995) (lf 58829174317131) (lf 3309867) (lf 16107044965)) (node (lf 12685025453) (lf 1558297154224275530) (lf 3178861) (lf 12685025453)) (node (lf 1482805) (lf 59930564976683) (lf 16107044888) (lf 1482805)))) (node (node (node (lf 79187223900077411688054791) (lf 100617327796375) (lf 1974503) (lf 138548935098396)) (node (lf 3959660571) (lf 139101174472885) (lf 2072701) (lf 12885450816)) (node (lf 96218610196615) (lf 1695889) (lf 3326269) (lf 96218610196615)) (node (lf 1450033) (lf 778319) (lf 3375485) (lf 1450033))) (node (node (lf 13624270987) (lf 106115288719541) (lf 1657395039200706608) (lf 15435874339)) (node (lf 120409073868939) (lf 12953518256) (lf 8658067521) (lf 16107044931)) (node (lf 15637749927) (lf 981902380739747986) (lf 3490127) (lf 15637749927)) (node (lf 106114751783057) (lf 1612345848116297766) (lf 95667175669776) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 1414163272302936090) (lf 134156727763122) (lf 117659421818926)) (node (lf 204817) (lf 118210990497927) (lf 3440927) (lf 131955757547606)) (node (lf 129205167055019) (lf 14430126278) (lf 3162467) (lf 129205167055019)) (node (lf 92487031301390908245950482) (lf 66528037642313) (lf 286744) (lf 92487031301390908245950482))) (node (node (lf 1237015) (lf 68723570860061) (lf 139104933028021) (lf 128655075131446)) (node (lf 1384611) (lf 58829174300683) (lf 3457327) (lf 128658296356966)) (node (lf 15906218125) (lf 14698569931) (lf 3457393) (lf 15906218125)) (node (lf 7852236853) (lf 1630361895557480490) (lf 10469269532) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 68727060930667) (lf 105563585773596)) (node (lf 47832447000599) (lf 95507501207548606221221916) (lf 2039929) (lf 12482797626)) (node (lf 1482925) (lf 128656686538890) (lf 3408183) (lf 131957099724906)) (node (lf 25841409253391) (lf 2072795) (lf 3391859) (lf 25841409253391))) (node (node (lf 13355901063) (lf 1515577) (lf 1925295) (lf 12483584058)) (node (lf 3959644179) (lf 9298023808193998979228) (lf 14020102025498824900668) (lf 126456722931776)) (node (lf 127005875298439) (lf 1728595) (lf 3522881) (lf 127005875298439)) (node (lf 62126769446959) (lf 106994141370980030466244642) (lf 3359103) (lf 62126769446959))) (node (node (lf 1171471) (lf 136902151184565) (lf 63228563054643) (lf 16107462768)) (node (lf 103914386186381) (lf 11953940565911115726914) (lf 3187075) (lf 13825253454)) (node (lf 1400875) (lf 7852433491) (lf 3424599) (lf 1400875)) (node (lf 132504104607913) (lf 15638257863) (lf 113259361976336) (lf 132504104607913))) (node (node (lf 792713258540826760) (lf 102816351084699) (lf 66528306159701) (lf 131953073193006)) (node (lf 4362313745) (lf 7047028807) (lf 3227941) (lf 126458467762266)) (node (lf 4094009387) (lf 66526426882133) (lf 3424615) (lf 4094009387)) (node (lf 133603213631667) (lf 136904835915945) (lf 12885426200) (lf 133603213631667)))) (node (node (node (lf 1335435) (lf 1396146674501828646) (lf 68727060930605) (lf 119857237147676)) (node (lf 5838921751) (lf 139101174472891) (lf 13872528070710125068344) (lf 12483076154)) (node (lf 56628003282983) (lf 1504253957890457670) (lf 3522871) (lf 133057014022256)) (node (lf 1360112928808026126) (lf 2072733) (lf 3252619) (lf 1360112928808026126))) (node (node (lf 1138699) (lf 66524816023607) (lf 1080992568866095278) (lf 13825064995)) (node (lf 6107389979) (lf 4362543153) (lf 16980549821) (lf 136352327729216)) (node (lf 1384489) (lf 50033618214931) (lf 3342661) (lf 1384489)) (node (lf 62125695639569) (lf 827491) (lf 3473791) (lf 62125695639569))) (node (node (lf 5301739535) (lf 1116998273120764072) (lf 1666395090623021106) (lf 16912449571)) (node (lf 221199) (lf 47834058006599) (lf 3449251) (lf 133054732320846)) (node (lf 58827831894059) (lf 2007253) (lf 3359067) (lf 58827831894059)) (node (lf 32439284441139) (lf 1044962122311188646) (lf 126453501706256) (lf 32439284441139))) (node (node (lf 10403111059) (lf 103366643761306) (lf 112434676557187076642734132) (lf 102266795671606)) (node (lf 417827) (lf 1646729) (lf 3227943) (lf 136354072559706)) (node (lf 12684992683) (lf 66526426767385) (lf 3391851) (lf 12684992683)) (node (lf 8929061901273753084066) (lf 1080992019110232232) (lf 14630469656) (lf 8929061901273753084066)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 131957302050988) (lf 131951865233436)) (node (lf 117657878806662) (lf 139100906021037) (lf 136905574121656) (lf 133053390143546)) (node (lf 88858040197222780681601030) (lf 1695943) (lf 3473723) (lf 138554706460786)) (node (lf 11745452199) (lf 778331) (lf 3539321) (lf 11745452199))) (node (node (lf 5033517067) (lf 66524816023605) (lf 70926084186161) (lf 14630469667)) (node (lf 120407060603019) (lf 106115490054320) (lf 25636634718) (lf 14630469699)) (node (lf 7046832169) (lf 120410819158163) (lf 3359055) (lf 7046832169)) (node (lf 97318524526737) (lf 1892455) (lf 85771570872336) (lf 97318524526737))) (node (node (lf 5301723143) (lf 32439015923739) (lf 133605898215603) (lf 105564793733166)) (node (lf 237593) (lf 56630687883271) (lf 3383707) (lf 14362124374)) (node (lf 102815948431499) (lf 12617996333166656798742) (lf 3539291) (lf 102815948431499)) (node (lf 32439284424723) (lf 62129454243881) (lf 136349106503696) (lf 32439284424723))) (node (node (lf 14161240211) (lf 68723839311931) (lf 139104664576213) (lf 117659958689846)) (node (lf 1466531) (lf 58829979623499) (lf 3359023) (lf 16241279077)) (node (lf 11879686285) (lf 1558297154224275482) (lf 3375473) (lf 11879686285)) (node (lf 4094074931) (lf 1630362445917470794) (lf 16241279000) (lf 4094074931)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 1974479) (lf 11677319203)) (node (lf 6107144219) (lf 106115557073053) (lf 70926889558125) (lf 113262583201856)) (node (lf 100616656707719) (lf 1974473) (lf 3350935) (lf 100616656707719)) (node (lf 35737416622125) (lf 1859683) (lf 3391869) (lf 35737416622125))) (node (node (lf 11476885643) (lf 136901614297269) (lf 1657395039200673840) (lf 15436374118)) (node (lf 981870491076804746) (lf 581699) (lf 8658034801) (lf 16643981379)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3539279) (lf 12416589993)) (node (lf 132504104607919) (lf 1612345848116068390) (lf 100065222246416) (lf 132504104607919))) (node (node (lf 96216999387271) (lf 1414162721943142426) (lf 1099011914909499570) (lf 119858445107246)) (node (lf 532505) (lf 127008023109831) (lf 3473695) (lf 133055269191766)) (node (lf 129205167022219) (lf 14430126230) (lf 3228003) (lf 129205167022219)) (node (lf 102816619602099) (lf 66528037642281) (lf 1335320) (lf 102816619602099))) (node (node (lf 47830433718291) (lf 68723839311925) (lf 136905641074869) (lf 131953610063926)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 3506479) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 14698569883) (lf 3482023) (lf 8707709976289488486540)) (node (lf 12416622771) (lf 15906726059) (lf 10940022812) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 16443220149) (lf 68726792478797) (lf 10469531676)) (node (lf 3691175955) (lf 106115557187765) (lf 66528306077753) (lf 113262180548666)) (node (lf 98967590600866) (lf 7315497035) (lf 3424567) (lf 133056611369066)) (node (lf 1360113478899417126) (lf 1794205) (lf 3424627) (lf 1360113478899417126))) (node (node (lf 13745036271623) (lf 31339772813337) (lf 1892559) (lf 12885426211)) (node (lf 6107127827) (lf 1581121) (lf 1711438235534524476) (lf 128655746220096)) (node (lf 6715398561535624495238) (lf 50033618231379) (lf 3547567) (lf 6715398561535624495238)) (node (lf 62125695688721) (lf 128658297348258) (lf 3383707) (lf 62125695688721))) (node (node (lf 25839664226311) (lf 136902151184553) (lf 1666395641519816786) (lf 16241680498)) (node (lf 12684861595) (lf 1745097) (lf 3293443) (lf 126457662455886)) (node (lf 32438747504683) (lf 7852466261) (lf 3473751) (lf 32438747504683)) (node (lf 132504104607889) (lf 15638257831) (lf 117657408552976) (lf 132504104607889))) (node (node (lf 3422740499) (lf 846779546229620890) (lf 66528306159669) (lf 133052584837166)) (node (lf 4362280977) (lf 1646791) (lf 3309861) (lf 128657491050586)) (node (lf 7315267629) (lf 66526426882121) (lf 3457383) (lf 7315267629)) (node (lf 133602945163411) (lf 136905372803273) (lf 548888) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 1396146674501828630) (lf 110016824868412175078228012) (lf 10469810204)) (node (lf 118209782145171) (lf 103916399665309) (lf 13872528070709319761976) (lf 126456320278586)) (node (lf 30239724199943) (lf 1504253957890457614) (lf 3359035) (lf 136355548954736)) (node (lf 97318524510375) (lf 138553096568988) (lf 3375481) (lf 97318524510375))) (node (node (lf 2885804043) (lf 31339772715033) (lf 1974385) (lf 13825761358)) (node (lf 50031738707987) (lf 11806492703664571351088) (lf 16980484285) (lf 138551351017536)) (node (lf 3288670247) (lf 102158438020455122562727954) (lf 3162443) (lf 3288670247)) (node (lf 62126769446929) (lf 860261) (lf 3506559) (lf 62126769446929))) (node (node (lf 43433863553039) (lf 1531963) (lf 134706483716307) (lf 16912769148)) (node (lf 188431) (lf 56630687948871) (lf 3482023) (lf 136353267253326)) (node (lf 58827026554891) (lf 1745045) (lf 3391835) (lf 58827026554891)) (node (lf 63225610018867) (lf 1908841) (lf 128652524994576) (lf 63225610018867))) (node (node (lf 12013723795) (lf 102816283967642) (lf 139104933028083) (lf 105565330604086)) (node (lf 811043) (lf 1663051) (lf 3162411) (lf 138553095848026)) (node (lf 11611234445) (lf 1794139) (lf 3457387) (lf 11611234445)) (node (lf 8929043885775664726162) (lf 1925227) (lf 15435874328) (lf 8929043885775664726162)))) (node (node (node (lf 2617368583) (lf 101717107957911) (lf 138554573168812) (lf 133051376877596)) (node (lf 5972893719) (lf 139100906021021) (lf 16712106168) (lf 136351925076026)) (node (lf 88859811120682653817520134) (lf 1695945) (lf 3506491) (lf 138555109113976)) (node (lf 11745452175) (lf 6376054863) (lf 3187075) (lf 11745452175))) (node (node (lf 10403029131) (lf 66524816023593) (lf 1657395039200706664) (lf 14631067738)) (node (lf 120409073885339) (lf 12953551032) (lf 8658067577) (lf 15435874371)) (node (lf 11879653543) (lf 133605361377491) (lf 3408207) (lf 11879653543)) (node (lf 106114751783081) (lf 57731273482279) (lf 9663963152) (lf 106114751783081))) (node (node (lf 43433863536647) (lf 1414163272303001642) (lf 134156727894226) (lf 11677491246)) (node (lf 237585) (lf 118211393167559) (lf 3522823) (lf 126458199326806)) (node (lf 129205167038635) (lf 12617996332616565440534) (lf 3318163) (lf 129205167038635)) (node (lf 63225878470707) (lf 66527500755017) (lf 138548129792016) (lf 63225878470707))) (node (node (lf 14161436819) (lf 68723570860085) (lf 139104664576181) (lf 119858981978166)) (node (lf 1859747) (lf 58829979639883) (lf 3408175) (lf 16643981413)) (node (lf 15906250925) (lf 1558297154224209946) (lf 3408241) (lf 15906250925)) (node (lf 7852171315) (lf 1630362445917470762) (lf 16643981336) (lf 7852171315)))) (node (node (node (lf 11208351879) (lf 101167352135830) (lf 1974447) (lf 11678277678)) (node (lf 50029725442067) (lf 139101174472877) (lf 70926889558077) (lf 117660629778496)) (node (lf 127005875314855) (lf 1646737) (lf 3375425) (lf 127005875314855)) (node (lf 62125695688749) (lf 63229100089443) (lf 3416479) (lf 62125695688749))) (node (node (lf 13624369291) (lf 106115288719529) (lf 1974505) (lf 15704342563)) (node (lf 981886983751221386) (lf 614467) (lf 8658034753) (lf 16912449603)) (node (lf 15637815465) (lf 1089990970819895442) (lf 3293523) (lf 15637815465)) (node (lf 106114751766673) (lf 1612345298024710182) (lf 102264245534736) (lf 106114751766673))) (node (node (lf 927820697673220230) (lf 103916399648939) (lf 133605831098546) (lf 11677769774)) (node (lf 532497) (lf 118211393151111) (lf 3490079) (lf 136353804124246)) (node (lf 8633859947400709554314) (lf 118211594469526) (lf 3309923) (lf 8633859947400709554314)) (node (lf 133602945179827) (lf 108807751488355205353373736) (lf 11677319192) (lf 133602945179827))) (node (node (lf 3691192343) (lf 68723839311917) (lf 1117027414004367540) (lf 136351656640566)) (node (lf 1482915) (lf 129207314768011) (lf 3522863) (lf 133056342933606)) (node (lf 1433647) (lf 14698504347) (lf 3506545) (lf 1433647)) (node (lf 12685058227) (lf 130307900334251) (lf 95667980976156) (lf 12685058227))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 68726792478765) (lf 113260167282716)) (node (lf 5838659603) (lf 106115557187757) (lf 13872528070710125199448) (lf 117660227125306)) (node (lf 1368103) (lf 1695823) (lf 3473719) (lf 136355146301546)) (node (lf 1360113478899417102) (lf 2072789) (lf 3539315) (lf 1360113478899417102))) (node (node (lf 92918464454791) (lf 66524279136309) (lf 1892527) (lf 12886237248)) (node (lf 3959644171) (lf 35738222010417) (lf 1711438235534458940) (lf 131954281152576)) (node (lf 8486285992611741450374) (lf 63227757764691) (lf 3178821) (lf 8486285992611741450374)) (node (lf 62126769446957) (lf 133056343859362) (lf 3408255) (lf 62126769446957))) (node (node (lf 43431850270727) (lf 864792845495992488) (lf 1666395641519816754) (lf 16643981347)) (node (lf 12684861581) (lf 1736904) (lf 3326211) (lf 128656685744206)) (node (lf 58827026571307) (lf 1745107) (lf 3490135) (lf 58827026571307)) (node (lf 8855234388183685070992) (lf 15504007367) (lf 119856431841296) (lf 8855234388183685070992))) (node (node (lf 3422773267) (lf 103366643826858) (lf 68727597867093) (lf 136351119769646)) (node (lf 319523) (lf 15638012103) (lf 3326245) (lf 131956025983066)) (node (lf 7315365933) (lf 66526426882073) (lf 3539303) (lf 7315365933)) (node (lf 133603213598867) (lf 136905372803241) (lf 13825064984) (lf 133603213598867)))) (node (node (node (lf 89070240874630) (lf 1396146674501730326) (lf 139104396091627) (lf 126454307012636)) (node (lf 118209782145159) (lf 139100906021045) (lf 136905641238713) (lf 128655343566906)) (node (lf 56628540203047) (lf 1504253957890424846) (lf 3391803) (lf 138554572243056)) (node (lf 11879702699) (lf 6376087639) (lf 3424633) (lf 11879702699))) (node (node (lf 5033287691) (lf 66524279136297) (lf 70926084186217) (lf 14362001443)) (node (lf 102814874558611) (lf 106115557171377) (lf 139104597409980) (lf 13825065027)) (node (lf 3825541159) (lf 120410953392339) (lf 3244363) (lf 3825541159)) (node (lf 91882494649641645356941328) (lf 893029) (lf 3539327) (lf 91882494649641645356941328))) (node (node (lf 3154239499) (lf 33539064487963) (lf 134706483716275) (lf 100067235512366)) (node (lf 1812127759) (lf 47834057990151) (lf 3514795) (lf 138552290541646)) (node (lf 90068884532266470469812234) (lf 12617996333166656897094) (lf 3473755) (lf 90068884532266470469812234)) (node (lf 32439150206995) (lf 66528037642343) (lf 131951059927056) (lf 32439150206995))) (node (node (lf 14161207443) (lf 1548349) (lf 136905641320661) (lf 12214362166)) (node (lf 1368227) (lf 50033081294923) (lf 3195179) (lf 15704342629)) (node (lf 15906218155) (lf 50033349713947) (lf 3506539) (lf 15906218155)) (node (lf 8929061900174174208146) (lf 59930565173291) (lf 15704342552) (lf 8929061900174174208146)))) (node (node (node (lf 4764852231) (lf 101717107859607) (lf 1974507) (lf 136349911810076)) (node (lf 1269787) (lf 106115557138589) (lf 16712007864) (lf 138550948364346)) (node (lf 100617059377319) (lf 1974479) (lf 3522875) (lf 100617059377319)) (node (lf 792729753094504590) (lf 778327) (lf 3219847) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 66524816023577) (lf 13577380161132188991536) (lf 1335397)) (node (lf 120409073868947) (lf 12953551024) (lf 8658067569) (lf 15704342595)) (node (lf 12416524455) (lf 133605092909203) (lf 3457359) (lf 12416524455)) (node (lf 97318524493969) (lf 1612345848116297798) (lf 10939924496) (lf 97318524493969))) (node (node (lf 5301985295) (lf 1414163272303001626) (lf 134156727894194) (lf 113261375242286)) (node (lf 532509) (lf 127008023060679) (lf 3408159) (lf 128657222615126)) (node (lf 102816082649227) (lf 118211661586583) (lf 3514795) (lf 102816082649227)) (node (lf 63225610002451) (lf 66527500754985) (lf 10469212184) (lf 63225610002451))) (node (node (lf 116560313360530) (lf 68723570860077) (lf 139104933028053) (lf 126456051843126)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 3440943) (lf 16912449637)) (node (lf 12684992653) (lf 12765570287405265141786) (lf 3441009) (lf 12684992653)) (node (lf 4094107701) (lf 1630362445917274154) (lf 16912449560) (lf 4094107701)))) (node (node (node (lf 13355835527) (lf 101167352037526) (lf 1925351) (lf 12215148598)) (node (lf 50029725442059) (lf 139101174472861) (lf 68727329366077) (lf 119859653066816)) (node (lf 100617059360903) (lf 1974417) (lf 3408193) (lf 100617059360903)) (node (lf 62125695688745) (lf 106993846205060452603936802) (lf 3441021) (lf 62125695688745))) (node (node (lf 7453250302387237781643) (lf 136902151184567) (lf 1990771) (lf 15704809578)) (node (lf 1286173) (lf 680003) (lf 8657969217) (lf 117661569302606)) (node (lf 12416524425) (lf 1744981) (lf 3359063) (lf 12416524425)) (node (lf 132504104607917) (lf 15638257891) (lf 105562780467216) (lf 132504104607917))) (node (node (lf 927837190347636870) (lf 103916399648923) (lf 2007157) (lf 126455514972206)) (node (lf 1946361873) (lf 1035941177416278150) (lf 3522847) (lf 138552827412566)) (node (lf 1417261) (lf 14430027926) (lf 3342691) (lf 1417261)) (node (lf 133603213615283) (lf 136905372803303) (lf 12214255640) (lf 133603213615283))) (node (node (lf 5838675991) (lf 68723839311901) (lf 1135041812513849524) (lf 138550679928886)) (node (lf 1417385) (lf 128657491869899) (lf 3244337) (lf 136354877866086)) (node (lf 26941189349415) (lf 120410617757850) (lf 3539313) (lf 26941189349415)) (node (lf 16443154611) (lf 15772442795) (lf 100066027552796) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103238bc33506b1 0x6b4329440d875e 0x68c2df4719834a 0xeda38cc7190b72) (w 0xee238dc2bb0582 0x10ea38ec0e701da 0x16942b0471f8e32 0x1c862c884f68ac3)) (q (w 0x134429147238ac6 0x1c9604b82688a47 0x15da393c5910b1d 0x10ec2c7c58f0b22) (w 0x13ce2d284f28e53 0x121a395c3cf0cbd 0x2ac346472d879e 0x168c259472f8dc6))) (q (q (w 0x16942d1473189a6 0x1cd62b0858c8e67 0x1592286c5a50a19 0x1ce61de8737899a) (w 0x12cc399c7330b19 0x15ca39ec72d0e77 0x10ec2d1873f8b4a 0x134426f45a38966)) (q (w 0x1d06087818489bf 0x99a279c4f30ae5 0x16b4259474383c6 0x1c7e1e7871e8b5b) (w 0x3a3a2c14b030d 0x14020f3c0f303ce 0x3dc0ec84e10b2a 0x1406115820a83b3)))) (q (q (q (w 0x12023a3c2730559 0x9d425147498406 0x10da3a5c4b508d2 0xd7a3a6c19f07b6) (w 0x163c21b474f85ca 0x12d420183cf091a 0x1c9613787248b1f 0x12ba3a8c1fb03d1)) (q (w 0x1ab23a9c16b02de 0x1a5a3aac69f0706 0x1a023abc6ad0512 0x1d5e3ab829f052a) (w 0x14da3acc4d30b31 0x70c15c45378af6 0x14e62ab85388eb7 0x132c282475d89f6))) (q (q (w 0x166c2ce851e8997 0x1d7e2d2854a8a3f 0x143a3b0c4cf0a29 0x1d9626b87638b3a) (w 0x3a3b0c7610aa1 0x1d7c2cc46358c6a 0x1da6326800e8ecf 0x3a313c627001d)) (q (w 0x5c415046238c46 0x14aa3b5c2b50572 0x1db627382c30992 0xe1c3b7c315058d) (w 0x16a62d484b28ee3 0x13e23b9c387058d 0x1dde0c48775899a 0xe5c36f45218a42))))) (q (q (q (q (w 0xe641cb86be8ef3 0x150e2c885428ef7 0x14fe2c685a50a7d 0x1df621d84d10afd) (w 0x16aa30fc61f001d 0x13e625984f90af6 0x134427e477f8312 0x1e0e0d882b68f03)) (q (w 0x13723c2c59d0b35 0x6c40824787899e 0x1e2e32686690f13 0x13740c484cf09f5) (w 0x1e2c0da8668899f 0x18c6318810489bb 0x4123c5c5270585 0x1324273464d8c9a))) (q (q (w 0x11b424a44c981ee 0x1e260da878889cf 0xa1c159816904cd 0x1e3e14582688f1b) (w 0x84412b87630a05 0x1e4e23684568f23 0x14ca3cac7590a65 0xc6c3b947978b4a)) (q (w 0x1e6e2ce854c8f33 0x12d435545418a82 0x12fc355479d8972 0x1cdc2a2479f8976) (w 0x141639085048a8b 0xa74390c1bf056d 0x17dc25b85f08f43 0x3bc079821a8f47)))) (q (q (q (w 0x1e9e1cb86588f4b 0x1e240c881fd0435 0xe6432b47898f4a 0xe5c1c986d08f4b) (w 0x9cc13886188f53 0x1eae1c986ea84e3 0x1b323d6c3cf0775 0x187400747af8732)) (q (w 0x18b6316800e8c3b 0x99a093c0ef024d 0x15e23d8c28503b6 0x52c12c47b3899a) (w 0x40c12447b584f2 0x16442c247b781fe 0x16962d285808b0b 0x1b8a181c30306fd))) (q (q (w 0x12923dcc675021e 0x1d642c0451f8a3e 0x1d6610082a08b03 0x9a23ddc58d0919) (w 0x62a3dec1fb0402 0x165426047bf8a0a 0x3dc00084e10f83 0x1f160a3814d0f87)) (q (w 0x160a231c4630915 0x52c0c547c78b3a 0x1c1c11586a48f93 0x130c26080008f97) (w 0x130e3c285748983 0x13d22bac4610891 0x1f3e28787cd8b3a 0x8a6114822b0be9)))))) (q (q (q (q (q (w 0x1f4634a814b0ccd 0x62a3e9c10f041d 0x134428b47d5821e 0x145e23084a489a3) (w 0xe9a3ebc10f0779 0x9cc34d43a781ea 0x143628685988fb3 0x1eea266c4cd0a0d)) (q (w 0x1cfc29947bb879e 0x1cfe11885e68a67 0x15b22c1c7cd0b05 0x1f6e289856d8af6) (w 0x95a266c4cd0ac9 0x1f6c12c47dd83aa 0x15aa3edc14b07ee 0x1f8628187df8b3a))) (q (q (w 0x61a3f1c4d104a9 0x1f342b544f389e6 0x14b62ca852c8ad7 0x1dba3e6c4610d9d) (w 0x66421c47e58702 0x198c0d085ce8fcf 0x129a0d0c17d0346 0x50c13647e98806)) (q (w 0x1fb611886aa8fd7 0xdfa3f7c2d506bd 0x100c21c47f1866a 0x158e2c885628fe7) (w 0x92a2c8c5050309 0x107c1d3424b81fe 0xd1c16347f58802 0x125c101847e8fef)))) (q (q (q (w 0xe0416347f98922 0x1ff61b3848a8ff7 0xe7435247ff88c2 0x133410748018d46) (w 0x91e0fd8246899b 0x124424a814107d5 0x201609e84969007 0x13f2403c3b5086d)) (q (w 0x4dc09344fd8efa 0x2026110877d843a 0xd622edc5db001d 0x80415b480b8626) (w 0x40c0e3880d8572 0x1664253480f8202 0x141410744d389a6 0x43e085269023))) (q (q (w 0x7f415a45278586 0xe923e0c75103d2 0x1f0a409c4270846 0x12023e1c1cb03a6) (w 0x205e2558815840a 0x203c0fe881308ad 0xa2c144838c9033 0x20761a3835a9037)) (q (w 0x92207cc0f9001d 0xadc15a881f8276 0x208e18d82c69043 0x9b2412c39b08ad) (w 0x8f415a482783c6 0x20ae143826a9053 0xad23b6c76d01ed 0x1962416c2b902e2))))) (q (q (q (q (w 0x95a417c657072a 0x284304483189a2 0xe3c32d48338da2 0xfa424848358cb2) (w 0x20e60f18220906f 0x125241dc34b08a9 0x11720a0c4910282 0x167426b483d83c6)) (q (w 0x12cc399848a907f 0x169a420c4610e67 0x12cc1b888438f36 0xbbc17b8526908b) (w 0xdc4269854a908f 0xfce20183f289a7 0x149a2a5c83f0a99 0x12ca41fc32b064a))) (q (q (w 0x15ee2bd85ab8b56 0x26c1ba45658aca 0x814133484985ea 0xcbc180484b83fe) (w 0x3542eb484d858e 0x10da428c5b1109f 0x78c22b48538352 0x214e1ed885290ab)) (q (w 0x209a42bc2230419 0x70415c485982b6 0x217609a812690b7 0x167442fc5a70965) (w 0x128c431c59b10c3 0xd7616f835c90cb 0x166e2cd859d0b4d 0xb0a433c8630941)))) (q (q (q (w 0x4fc15c452b8a56 0x21ae1b385dc90d3 0x198c1e78565076d 0x151e2ab85468acb) (w 0x166e259859b094d 0x12cc12d84d10b5d 0x142e292850a90db 0x21be259820d0b5e)) (q (w 0x166a438c0830462 0x8c1ad487384f2 0x9e412b487586b2 0x21e611182b890ef) (w 0x10d42bcc57b0af1 0x21d416f83588af7 0x21f6010812690f7 0x21f243fc21b043a))) (q (q (w 0x120410d821d0202 0xcc4163487d8e92 0x220e39d848c9103 0x86a442c3cf076d) (w 0x21842874887847a 0x9a2430c2590a1f 0xf7c2484889840a 0x223611f821e9117)) (q (w 0xfaa447c0ab04b5 0x117c25241398272 0x224e05583749123 0x1152161c5290585) (w 0x7fc24045298736 0x154244ac45508ba 0x105c40145518aae 0x8322abc2c708de))))))) (q (q (q (q (q (q (w 0x159432f48978116 0x226e1a582c69133 0x197c32c82cd0ac9 0x105c22a839b0cce) (w 0x108443d84210cae 0x20ba2b2c89b0aae 0x1594210882f90f6 0x226e28782568acb)) (q (w 0x159425a83870cd1 0x155e16385570cce 0xdca2b2c09706e5 0x284421c4b31086) (w 0x227e1448268913b 0x155a44cc2cd1131 0xb6c1ac4557883e 0x228604d837285b7))) (q (q (w 0x12cc2d3859d0a9a 0x167610e864e8a9b 0x155e16383470aad 0x125229fc53f069d) (w 0x3d41d245a7847e 0x7be07981ee874b 0xea2092c0ef0249 0x3cc0f643a981ea)) (q (w 0x576078815c83db 0x7aa094c0ef0251 0x3cc0f441eb81e6 0x1d46079875083d3) (w 0x205a409c0f51025 0x12ec39648178696 0xbee15e82fa8e5b 0xf720a7c0e9029d)))) (q (q (q (w 0xec423543dd875a 0x44e073811288d7 0x452196c2bf0659 0x3b41d0411581ce) (w 0xe7e076839e8743 0x1d321d1c0ed0745 0x3cc3e0474d8976 0x76607581d88f83)) (q (w 0x211a3e2c0e90f89 0xafc41f4847857a 0x3f607e8818907f 0x2262c4c50001) (w 0x135400c4001898e 0x131e27080f68033 0x3da26ac4e301ed 0x16bc25940f789ca))) (q (q (w 0x6629280188967 0x13b2270c5950ab1 0x165c27744e38b2a 0x13b62c5855a89cb) (w 0x1352275c58b09d5 0x155429e44d58b16 0x13162aa84c489df 0x1462161c5550585)) (q (w 0x146c00045198a36 0x3be077800e8003 0x3a07ac0f5001d 0x3cc00740f181e2) (w 0x3ee07d800e81e7 0x3a28dc629001d 0x18ec00745258c6e 0x1556322800e8a7b))))) (q (q (q (q (w 0x3a2acc643001d 0x1924007455b8bf6 0x165631f800e8b17 0x412007c5b7001d) (w 0x2c0824007800e 0x3600681048017 0xe7a082c2c10741 0xb041d1439f8582)) (q (w 0x4161d581048743 0xe821cfc3ab073d 0x12e43a343a18756 0x165e15787888747) (w 0x3f22d7c4bb0e3d 0xd8c16140fd840a 0x14fc39645b786ca 0x155c1d2883a8a7f))) (q (q (w 0x14d22fdc2c7068e 0x8fc32745358f36 0x18de05088768c53 0x122231dc2150ea1) (w 0x163421b84a3054e 0x217c39887b30f0a 0x1d422b42a78b56 0x2c00380f28c7f)) (q (w 0x115431f83388c87 0x19163cd885e8c7f 0x1db2324c2f51089 0x5721eac3d507ae) (w 0x1bc404471f8076 0x1c941b94747800a 0x15e421c4789894a 0x202612883f68af3)))) (q (q (q (w 0x195c166886b0a7d 0x6a407b453f8cc6 0x2116285820c9033 0x117241dc3471075) (w 0x21221a4c4570692 0x195a435c5ad0aa2 0x10643314877884a 0xbd42d5856d07e6)) (q (w 0x196c1cd866910ee 0xb6c32b48778cc2 0x21dc451c391106a 0xe1c1a3883b0cb6) (w 0xb1c2fd85570702 0x21de237888a8aaf 0x14a2452c29b056d 0x6f438f45298646))) (q (q (w 0x229e1338269056e 0x22a608280010abd 0x2c00680070c39 0x22b619184589157) (w 0x166a412c1c91049 0x1984331859b8806 0x22c63228374915f 0x15e2459c0d70bf9)) (q (w 0xc8c1a845798806 0x22de09a821a916b 0x22e62dc80e50bb9 0x12d433188770ccd) (w 0xb1c1c38669096e 0x12822abc5fb0aae 0xe7420184450b02 0x108429f458188c2)))))) (q (q (q (q (q (w 0xca42c086610cbe 0x14fe331865f08c2 0x14fc32c880b10f5 0x196c1c38669068e) (w 0x155c33282c70702 0x20bc40588348a7f 0xb1c1c083470a7e 0x160613782b68a7f)) (q (w 0xb4418745fb8332 0xb241854047808e 0x22ee4358660905f 0xdca45ec8630949) (w 0x15041a848bf8ece 0xca41b3807f06e6 0x230e20d887a9183 0x26c46088c58cb2))) (q (q (w 0x155c33283470bba 0xe0432d83890bfa 0xe4c16386670a7e 0x14fe16383810cb6) (w 0xbd4250876706e1 0x109433086570806 0x1e5418548c1883e 0x1e5620182f50942)) (q (w 0xb243ca841f0cc1 0x196416d83590cae 0x198c33488c10652 0x199c33484610a7e) (w 0xe1c1a383810cb6 0x1e562ab8665058e 0xad2451c8a30cb5 0xca42a648c18446)))) (q (q (q (w 0x228c20c87948a9b 0xb1c1c083470a7e 0xb1c1a588028a7f 0x15442be47958a7e) (w 0x100c17a843506e2 0x107c21286610cae 0xbd4269457d8652 0x15f433444d38806)) (q (w 0x19641e183588afb 0x1e5424883cd0afa 0x196c1a58347070e 0x155c33282c70702) (w 0x200a1e1c6630a7e 0xd1c1c083c31146 0xf0e29f82c70696 0x155c332854d1189))) (q (q (w 0x17f41c0865b068e 0xd2c1e1888b0712 0x22aa2bec53f058e 0x20d23cac243048a) (w 0xf0c445857d1186 0xe041a583470a7e 0x66443c43c3858e 0x15f645f84a48a7f)) (q (w 0xd6241ac2791179 0xb2c423482f905e 0xb0c2b442cb859e 0x21e6197887a8ad3) (w 0xd6c43a806b0c39 0x219620188648c3b 0x222e20584090ed9 0x228e15c81990875))))) (q (q (q (q (w 0x71a45fc223090a 0x230e15c82b502e2 0x15cc2c688bf0919 0xad245fc58d090e) (w 0xa1c15b48c584de 0x117c24a48c7837e 0x1d1e03a87469193 0x232e04b81c904d1)) (q (w 0xf6c21d81310911 0x233e20184a0919b 0xcf2468c32306b1 0x234e1af835900de) (w 0x115a46ac1c5056d 0x8242ce48d788ea 0x88c03c84490392 0x16760e282b88413))) (q (q (w 0xc3c185802f05f5 0x826104835085f7 0x233a46cc2d706b1 0xa2c13548cf88c2) (w 0x9ac0fe81ec91b7 0xb6416348dd84da 0x23860e4820c91bf 0x56c471c0b104d5)) (q (w 0xe1441a85fc91cb 0x19a4332866708c2 0xdcc12784a4906b 0x16143cd87850892) (w 0x196c19485a910be 0x19942308659106a 0xada41ac6670cd2 0x20d432847e78fce)))) (q (q (q (w 0x7241f78254906b 0xb341eb8457076e 0x132420c865f074a 0x117c23484670a56) (w 0x129c2528407080a 0x217c26885630f0a 0x105c33084b30b52 0x199c30d86550cba)) (q (w 0x9e42ab82e10cb2 0x19a441a83850bfa 0x226432f43ef8ca2 0x15741d0841f1133) (w 0x129420484670586 0xfb442f8785094e 0x9e41f78663115e 0x195432e83850bfa))) (q (q (w 0x194432c86690cce 0x20d42ab82e1087e 0x10641d2889487df 0xfbc32d86490646) (w 0x198441a8557058a 0xbbc2db48e7882e 0x2254191834f06e2 0xb341cd83a10aba)) (q (w 0xfb420f865f1132 0x196433386550cba 0x20d42ab82c5087e 0x16a42a183ef0cb6) (w 0x20d6473885f0f36 0xbd4201880906e9 0x19a441a8661115e 0x1e6c1f7865b0ca2)))))))) (q (q (q (q (q (q (q (w 0x239c331885f0fbe 0x202618d83c287df 0x118a41ac3290c91 0x222c2db83270412) (w 0x59c140840901ee 0xe1425284a10bfa 0x186c32a865d119a 0x16142a186630cb2)) (q (w 0x217c3c285a90e4e 0x199423085ab0f66 0x1e220b3c2e10cd2 0x196c19484490392) (w 0xfbc32c83c302ce 0x1e143cd85a90b0a 0x1994230880910be 0x1c7a0b3c6670cd2))) (q (q (w 0x194a104c26902d2 0xc9e2dc85fd01c6 0x22bc201826f0fcd 0x16ac3d986630cc2) (w 0x157418285b688c7 0xe841858435117e 0x197c44c82cd079e 0xc9c23183ed083e)) (q (w 0x199c32a865d063a 0x14e439886590cd2 0x198c2d587b30b5a 0x59c2ab843f1012) (w 0x100c3304327870a 0x1c6432f8439083e 0x19a4333831d0b5e 0x155c33185ab0f66)))) (q (q (q (w 0x1e2620f865e8b6f 0x118c21d841f0e55 0x16dc14482b70332 0x1ecc1f786690cce) (w 0xe3440486630b56 0xc9c0b38557058a 0x8d40d482ac82cf 0x129423484671116)) (q (w 0x5541354327894e 0x102421a43ef850e 0x194c1c288b288c7 0xb1417288d28b6f) (w 0xb1416b88d28e57 0x22be39583c28fcf 0x22e22dbc1670b6e 0x16dc2ab8653063a))) (q (q (w 0x157c1cf84448b6f 0x222c26483cf0682 0x88c466843b1082 0x118415b82b50332) (w 0x1ecc2d487270b0a 0x17f4140840b0b56 0x186c32a865d070a 0x12841e182e10b6e)) (q (w 0x1e14252826f119e 0x1184404866310be 0x1cac33486650cce 0x1772140c1670786) (w 0x2b442388bf06d2 0xada056c61b0cba 0x66405686511036 0xdcc1b880470876))))) (q (q (q (q (w 0x1cc43cd85390f66 0xf3c42f85ad0b56 0x192433040478cb6 0x196c023865f083e) (w 0x16e41ac8323066a 0xc6c331831d05ca 0xb8416285b70cce 0x2b60b382810aae)) (q (w 0x196c2a6872b0cb1 0x1dcc1c583830bfa 0x22ea0b3c665015a 0x196c1c585fd082e) (w 0x1032140c0ad0706 0xc2c27082ef0ae2 0x199c44c82cd0742 0x59c21f80ad0932))) (q (q (w 0x234402342ef8cbe 0x10ec0b282ef0cb2 0x197c1e785af086a 0x21ac2dc8661083e) (w 0xb14333831d05ca 0x196c1c585fd05c2 0x2b40b385570706 0x198c2d587b30a6e)) (q (w 0x78c10d40478502 0xbec296878a815b 0x59e16c835e82cb 0x1fe2140c34b0ff1) (w 0x20ba177c2c507ca 0x4921a0c2ed06f2 0xf2c0108137042e 0x1c40f6437986be)))) (q (q (q (w 0x1fe21f2c26704d6 0x14b6162840d85d2 0xe0c2a6c0470786 0x161422245718cb6) (w 0x81423f45af8b52 0xf0e16283c28b6f 0xb341aa80cf061d 0x15441b9841f0cbe)) (q (w 0xca42d685390a8e 0x11fa2dcc5710cca 0x1e2e40183eb0202 0x19642b8836d115d) (w 0x100c2bd45b98b72 0xb3446986588af7 0x20d433248098592 0x206e2dc86610ae2))) (q (q (w 0x1964417c7e70ee5 0x15342b8836d1036 0x16b429c830a8a9b 0xf0c2a6865f1012) (w 0xdb42dc866105ea 0x554133454d8ae2 0x78c134457183c6 0x1e2616687888b73)) (q (w 0x206e2a682e90aad 0x21fa41ac2870565 0x21bc314489983c6 0x1944139824f0ca6) (w 0x11441b9809704d2 0xd7c1ac80790646 0x154432d8223008e 0x1664252826f0b5a)))))) (q (q (q (q (q (w 0xb942a6845f0e62 0x155c40d8491092e 0x18a633480470a9a 0x20fc1aa80cf06e5) (w 0xc2c18782f700a6 0x198431486590f12 0x154425084090806 0x16b42cc85390a8e)) (q (w 0x186c32e865b0e62 0x124422f866905c2 0x11c2a685571036 0x17f413c86508c53) (w 0xdfc1c2861d0172 0x21ba1a0c3350682 0x44c00081f30112 0xef41e9801509aa))) (q (q (w 0x13ac32f83a1076e 0x14bc298841f09da 0xc2c18782fb005e 0x19841a086590f12) (w 0x1294204840b0806 0x166429c85630942 0xdb439885ad0b52 0x186c32a865d0c52)) (q (w 0x124422f8669087e 0x153440d84970446 0xc6c3314001808e 0x62a685570002) (w 0x11b4044c2e90921 0x11c2a681138aae 0x11ec24a40018002 0xb1423b8802808f)))) (q (q (q (w 0xd0620884ae85f7 0xede16282d511a5 0x69e0d381a90991 0xad20d4c4410419) (w 0x1e445a4441847e 0xcdc046835a88ef 0x13ae237845488f7 0x20ea276c21508b5)) (q (w 0x7f40f4452f874a 0x152e2a580d08a63 0xd422a6c10507f1 0xcdc1ac45578652) (w 0x79c13442d585aa 0x186e39887ba8bfb 0x15061b8854106a9 0x86a30ec76104b1))) (q (q (w 0xf0c3b746298392 0xae2000c0010cae 0x14e42b743c3827a 0x10f41a584908adf) (w 0x12d433186671046 0x1502328c001096e 0xe9c404840105da 0x1994194841f0cbe)) (q (w 0x142c10745418cb6 0xdc408385530cbb 0xea421582f50796 0x5a404185410cc2) (w 0x177419482b70c9e 0x12ac111823f0f2a 0x124424b86590952 0x1dcc17282e90e56))))) (q (q (q (q (w 0x194c0898665070e 0x19a43cc8663097e 0x196c32b80010ca2 0x12ec3cc86628227) (w 0x194433481130cce 0x106c33141138002 0x43348113096e 0x20c2089c1130ee2)) (q (w 0x208a2a0c58703aa 0x12dc33185878702 0xe0c08980010cd2 0x80c15a40018226) (w 0x193e0ba84ae8227 0x125415a834b0b6d 0x11a4233888a8ca3 0x195e05083728ca7))) (q (q (w 0x1966010806f01dd 0x19f232fc15704d5 0x1e5c1874661846e 0x199613c84a68cc7) (w 0xf661ec83db1115 0x1312334c06703b1 0xb1a054c0a50152 0x7f413647618712)) (q (w 0x2c30f478984d6 0x177a30fc007001a 0x77c133479580fe 0x1eee0de88a48f2f) (w 0x187a404c2970569 0xeea40dc29b052e 0x115a39ac48d0e6a 0xfca418c1df08e2)))) (q (q (q (w 0x1c413345298a52 0x14343f4483f84d6 0x1242457c2790f6a 0x1e2c3fc42818502) (w 0x22ce0ff81ec8f17 0x22d61ac865906bd 0x62245cc17f07e9 0x52c27944fd89fa)) (q (w 0x1b407944f38fe6 0x11540ff81e89177 0xcd422e48bf88ba 0x23a60ab88dc91cf) (w 0x952475c7cf04b1 0x4ec15a47cf8f9e 0x15ac1fb48ed838e 0x1f54282821091df))) (q (q (w 0xe742224505821e 0x23c60d285bc8fab 0x131a479c1d50891 0x1f1c22444e389c6) (w 0x23d63c081848893 0xd7a47bc1d50415 0x12ac2db48f985ce 0x1f3e3e7818a8b6f)) (q (w 0xcea47dc2d706bd 0xd9c396433b868e 0x954083862891fb 0x18a63c084d1030a) (w 0x23fe0e5827504a9 0x128a480c3890edd 0xe7422349038806 0x241e2368854920b))))))) (q (q (q (q (q (q (w 0x190c2088293095d 0x12540a0875103f6 0x11b422b845500ea 0x15c02485c29213) (w 0x24363d280009217 0x62a487c2cd061d 0x43c3bf44f989f2 0x1a4404c86128eff)) (q (w 0x244e25f870e9223 0x1a6a3f1c7e30965 0x1c2aa491580ae 0x6c400345558016) (w 0x6c43214917836a 0x1c3114919836a 0x109c094491b8016 0x14d41864129832e))) (q (q (w 0x246e006891a8a6b 0x24761bd83470679 0xbd43f985330619 0x24861a5847c923f) (w 0xd243a44923895e 0x804133492588ae 0xa4c2088922924f 0x24ae14983e49253)) (q (w 0x65a493c1fb124d 0x115a496c13b026e 0x157c082492f9026 0x24b409449318992) (w 0x24ce08f82208253 0x24d61218245000d 0x1b2a49bc15304d5 0x118438247cd8f9a)))) (q (q (q (w 0x105c20c83a49273 0x24f623684ae9277 0x18a49fc39d0ced 0xa1415a49418082) (w 0x25160c789269287 0x251e25781590825 0xad24a4c203124e 0x22b24a5c285124e)) (q (w 0xb141c648ad88be 0x253e12282b8929b 0xada4a8c413095d 0x252415a49538516) (w 0x21d40484949850a 0x16c0cb495586b6 0xb1a08cc1b70232 0x4e424b4957863a))) (q (q (w 0x4e624a847f058a 0x10da4acc4b70941 0x25760d1895b879e 0xaca227c44f074d) (w 0xdd24afc2450516 0x117c45e496185ea 0x234c00282de917b 0x12dc2bd42df867a)) (q (w 0x234e0a583f48af7 0xb1a4b1c75d0311 0x8fc41a496587c2 0x25a611f821a92cf) (w 0x1ce61ce87390b55 0x1782458c0a11161 0x162a4b5c69506ce 0xad24b6c5db06ce))))) (q (q (q (q (w 0x8fc24b45978b2e 0x25c611e82b892df 0x1c224b9c2c50641 0x7fc10d497585ea) (w 0x25e600580ee92ef 0x25ee0d8829d0565 0x87c10d806d03dd 0x2c006859492fb)) (q (w 0x25fe1228243126a 0xb9e1ac82e7092d 0x26060e181bf0c3d 0x260e4118957038d) (w 0x16da339c7950ce5 0x1cc48e45b78696 0x224e1c988928f2b 0x190a3f9c4b70fe5))) (q (q (w 0x12d428b4643801a 0x1fa625b87e88a2f 0x24ca2abc38f0aad 0xe44424491d811e) (w 0x22861c988a09093 0x2572494c1031251 0x12dc45749338976 0x25260818948915f)) (q (w 0x210239ec4bb0e79 0x12ec4664841896a 0x222e1d7888a919b 0x194a1ecc3ad07b1) (w 0xeb41ea43af875e 0xa9e25a82a687ab 0x233a231c4b708c5 0x2447446538976)))) (q (q (q (w 0x19261c88648919f 0x115a279c4b709e5 0xee2240c3490902 0x8e415948e9873a) (w 0xeee16683ba92bb 0x261611e82391155 0x49e0f78005024d 0x7be36782cd0e01)) (q (w 0x261e38083cf0e29 0x124a4c4c3c908ad 0x9e428b498b840a 0x1bf41e78710931b) (w 0x1be41e78706931f 0x2c006853c9323 0x264e0da81b1122e 0x162a4cac6a30472))) (q (q (w 0x265e003800b001a 0x4ec0d88239047e 0x12941d784a69333 0x1b6c23086de9337) (w 0x267617a83f88db7 0x259a4cfc21304cd 0x1ac1344967837e 0x268e38f82689343)) (q (w 0x269614281030f62 0xe924d3c1e31249 0x1faa4d4c481023a 0xca422247eb812e) (w 0x26ae1e7843a888b 0x26b644c81350159 0x162c3b484610aa9 0x1da6003800b001a)))))) (q (q (q (q (q (w 0x3d24cfc99f032d 0x26be003800b001a 0x3ba4d8c1db0c85 0x26d600589b3801a) (w 0x1c2a41ac1b11069 0xaca4dbc70f08c2 0xa143d8818d831a 0x9140da82b28f63)) (q (w 0x9ac01e80ba9373 0xe74442403d907e 0x26f61e784889377 0x1fca4dfc33508a9) (w 0x27063f484c38986 0x9b413582911361 0xa340ed82649387 0xa240578264938b))) (q (q (w 0x1ae035826c84cb 0x78c05680210439 0x46c4d8821c938f 0x1d0c49449c98042) (w 0x155a494c28702aa 0x104c49149cb86ce 0xf61be803c8827 0x11fa1bec2e9092d)) (q (w 0x271223fc1e303b6 0x78413349c58162 0x104c0ba8922939b 0x273e046821c9247) (w 0x145a4e8c3670e79 0x12924e9c4b510c6 0x15442cc8373115a 0x25ba456c5ad0e62)))) (q (q (q (w 0x16644cd49d587ce 0x9141f1849693af 0xf641b2848693b3 0x26ba243c4b51116) (w 0x9044d749db8486 0x222442a49dd8476 0x277e1c985ea9113 0xe642f349e18fca)) (q (w 0x148415649e193c2 0x2c00685da8a43 0x1c2ca49e3800e 0x20fa2cac00d0016) (w 0x1c07849e582a2 0x26bc24049e7801a 0x18b24f4c23f047a 0x27ae006800b000e))) (q (q (w 0x27b6362810f0ce1 0x1d124f7c0990c15 0x612477c14b11de 0xfe22c1c4470b06) (w 0x15b40c583bd0612 0x95428987750e6e 0x27ac1ce810f0296 0x106c455853d0b2a)) (q (w 0x75420e8419082e 0x1554145891b04de 0x1c4d786430f26 0xa6414e800d0016) (w 0x86c30f49f1856a 0x3400380ef13e2 0xa6414e800b0c86 0xe7437149f1856a))))) (q (q (q (q (w 0x27be05589ee93e7 0x27c44fac1c3129d 0x234c3f0820a93e3 0x1f860ea839d021e) (w 0x15a24fbc28b04cd 0x4cc1ee83050686 0xfe4225844705c6 0x1f840c283b9077a)) (q (w 0x1cdc3ba839d0296 0x140c3e385070ada 0xb8e08781d50416 0x246c171841712fd) (w 0x14f43c9855513ee 0x3cc07885250a36 0x187c1118483085a 0x90c12289af047e))) (q (q (w 0x914121800713e2 0x90c122800b13e2 0x914121800d13e2 0x22aa171c41913e2) (w 0x91412182e3083a 0x1f42f442e393e2 0x1e8417143058116 0x19ac0a5867885c7)) (q (w 0x146e1cc830e87bb 0x3a292c3050ce5 0x1c29e45698016 0xad2339c00b001a) (w 0x342aa47e18532 0x61c3ae830c8aab 0x22ae47a84b28ebb 0x23d633e810f0dfd)))) (q (q (q (w 0x16aa4f8c2e50e2d 0x22c10749f9896e 0x16462c8820a93f7 0x14041dc845f1049) (w 0x1c9c26585630912 0x20960ef88d68a03 0x13122c8c10f0b21 0xca4479404f809e)) (q (w 0xb3417a86f891e7 0x1a9a4fec30f061a 0xab20d0c1a10e32 0x1c321d1c3a31226) (w 0x234a38cc4bf097a 0x36c2f648d38806 0x28060dc82b693ff 0x280e14381530e85))) (q (q (w 0xd6a502c1e308b1 0xffc0ae4a0780da 0x6f415b4a099026 0x92e081824a9417) (w 0xdd22bcc4b70af1 0x11a4498461d8c3a 0x89c2644a0d88c2 0x127c21b4227845e)) (q (w 0xebc21a422f8912 0x28462b683f4941f 0x1822509c0a70981 0x28444fc4a158132) (w 0xe244ab4a178806 0x11741a483389433 0x1e408382109437 0x129c1f88374943b))))))))) (q (q (q (q (q (q (q (q (w 0xc8c22f857c943f 0x288614d86308afb 0x2882511c107032d 0x1d940684a21852e) (w 0x3642f4476584b2 0x90c24a4a258b8a 0x5cc0644a2788e2 0xd0e1a1846a9453)) (q (w 0x1822235c1d51135 0xa743184a2b81a6 0x28be17a87da945b 0x33e0c580cf0421) (w 0x131c051c0a31425 0x33c13b810d0212 0x1e04436825511fe 0x33e25984d10a16))) (q (q (w 0x52408681090f85 0x90c15a4149828a 0x1f8e0a587e290db 0xeba42bc07910ad) (w 0xd0c2254a13833e 0x13842c4839f088e 0x28b21a1c4c70992 0x119422345898532)) (q (w 0x11962ae80f7073e 0x1574027c051009d 0xea41e54051820a 0x77443f4a2d883e) (w 0x28ce1ce8a169463 0x4e624a81ff0271 0x12be1018201095d 0x125251ac39d0895)))) (q (q (q (w 0x77446b4a3788f2 0x28e623c895091af 0x86a2d1c3cf0b45 0x1dca51dc1fd0402) (w 0xe244114a3d863a 0x52c4758744947f 0xf7c0dd887e91d7 0x118430c4a41847e)) (q (w 0xca42ba4a438c2a 0x238e0ab88e2948b 0x291e15d82bf06a9 0x177a524c2cd0fad) (w 0x178a330c2290cc2 0x279a114c2290fda 0x11b431f47ed8016 0x3400580ba93cf))) (q (q (w 0x293602485ce9497 0x86a4d1c9a304cd 0x292c1364a4f81de 0x192435b4a4b8fda) (w 0x125a15fc2bf0d66 0x258c4874a518446 0x72444d4963821e 0x1b04050860694a7)) (q (w 0x295e08e897c94ab 0x268a52cc3df092d 0x26c443f4a5b83be 0xc00280ba94bb) (w 0x292e3218a4a94bf 0x15a249bc291126d 0x2f22b4c007001a 0x293a05ec003000a))))) (q (q (q (q (w 0x1f443834a4f81e6 0x29861ec843a8fa3 0x12523dfc7bf0421 0x1e4437447f88fe) (w 0x41c4554a638392 0xeee08783ba94cb 0x9a2533c2cd0779 0x100c3644a6983be)) (q (w 0x8ac3664a6b8d8e 0x342ad4a6d8ce2 0x15622adc00b000e 0x29be0058007001a) (w 0x1b8431986b30ed9 0x1ace0a5888e8c67 0x1fb23b3c7670941 0x43c474476d82d2))) (q (q (w 0x29c602b86c6911f 0x1c2438182e30e0d 0x190c0068a1a94e7 0x1a444de869494eb) (w 0xa644d74a778d1a 0xa644a84a79853a 0x190c50d4a7b8206 0x185c04c87b494fb)) (q (w 0x1c0a53fc6950e2a 0x71a540c6910296 0x1a12541c1010206 0x52c3e74a8580ae) (w 0x23c647886908f9f 0x2a1e36481a50b85 0x254250aca150d0d 0x282a544c10308ea)))) (q (q (q (w 0x8e44cb4a8b850e 0xadc15a81bd0382 0x344d78a7c951b 0x2c003863494fb) (w 0xb3437d4635801a 0x2a463f689f6951f 0x7145374a939362 0x7044a74a95837a)) (q (w 0x2a6609e896e952f 0x17dc54dc0d30c31 0x1d6e11e875a953b 0x2a7e360804d0b8d) (w 0x1552550ca6b0d9d 0x28ec4be4aa39082 0x1b0454f830c954b 0x29ac253437586ea))) (q (q (w 0x1b6c2524a9f8d9e 0x1da36dc6df0dba 0xac2064c0c9069a 0xa5c2aa42b1837a) (w 0x22942ca434d8536 0xa5c31a4aa78c22 0x190c3c94aa98536 0x226449d89a69557)) (q (w 0xa1c2b848998832 0x2abe00d8838955b 0x2ac649283c70e2d 0x1002559c34b0e91) (w 0x5b60b681790602 0x27a20bcc29b1451 0xac2514c2390c86 0x2ac37642b18536)))))) (q (q (q (q (q (w 0xa5c4bc4ab58d2e 0x221a158c2b1056a 0x27a24bcc1011352 0xf241d249a98472) (w 0x87441c823f134e 0x2a8c4cb49e983c6 0x29fc3834aa38c9a 0x1c3c420870a94ff)) (q (w 0x1a5c0a58708956f 0x1f44519870c9573 0x1c5438886ff0e0e 0x295e0808a569467) (w 0x259e11f896714b9 0x1c324d2c1db1349 0x1c4d94a5d956e 0x193c4a849b38016))) (q (q (w 0xd0614e83408c9f 0x271c07849219242 0x20f43f68747047a 0x10ac55683ff11ae) (w 0x1d0c0f182690076 0x67407b43ff8516 0x29960a58a6491af 0x2ade300809b0d11)) (q (w 0x29fa530ca610871 0x7f443f450f8a1e 0x70451882a094ff 0x28c615a82b9105a) (w 0x49e43f812712f9 0x21fc55dc1dd0c85 0x1be255fc17d157b 0x1c1a560c68d0fc6)))) (q (q (q (w 0x2412561c6950fc6 0x24163858703136e 0x240a49cc4031271 0x1c0437e86f908c2) (w 0xa6c39049038df6 0x2b1620188668e43 0x2b44d283c90901 0x1b9a563c41f03c6)) (q (w 0xf244924ac98fd2 0x3ec5144acb8442 0xbac0144acd847a 0x186c2ac402980c6) (w 0x1b32175c53d0b16 0x68229ec5d3009a 0x2c449b41a182fa 0x24de0e08a948b17))) (q (q (w 0x24821cac395121d 0x1b44d0490f8206 0x22260ed88889243 0x256a4d0c3e71481) (w 0x3b4506495b8976 0x5260758148941b 0x1f0a1c7c38f13f9 0xf413547c381d6)) (q (w 0x27f625a8a60807b 0x2582193c4bf064d 0xec450643918722 0x1ec611c87b0897f) (w 0x1bea4b0c21504d1 0xc0a482c70d120a 0x26dc3fe4a0d8676 0x29062f8870d0db2))))) (q (q (q (q (w 0x1fb200fc01f06bd 0x190c5484a6182de 0xa64541895c9523 0x2b3e0b4815c952b) (w 0x1f824b8c1c112e1 0x28430847e18472 0xe52568c7e31136 0xd9c2fb45338a66)) (q (w 0x14ce299843a95a7 0x52c54081a50b99 0x1ca6394848c95ab 0x274a261c4c30ca5) (w 0x10841804ad784de 0x274c36e4ad98fea 0x186256dc26f0dbe 0x1adc4fe4add8142))) (q (q (w 0x2b7e4fc85790f66 0x1bac34a83291139 0x2b8e1b3873295c3 0x278c3b489970c62) (w 0xbae4b682ea95cb 0x992570cae10c2d 0x21044c3426583c2 0x3642fa4ae79106)) (q (w 0x3642fb4ae98ba6 0x17bc06c85cc95d7 0xc842108a9d0af2 0x3640074aed929a) (w 0x53a007c0b10bb6 0xcc1f884e909ca 0x61c0c48375022a 0x441c4876f1216)))) (q (q (q (w 0x9940648097001e 0x10e41ed83cf15da 0x5cc0b48ae90876 0x81c0be81c702be) (w 0x66411c823d049a 0x217c3cd8573056e 0x29042d585370eea 0xad411187310b1a)) (q (w 0xce03f89ca801f 0x15544f189970c62 0x150c00781bd0c6a 0x8e411e82b70b52) (w 0x3642f5400f856a 0x34c30a41158b8e 0x16ca1bac5f304cb 0x274c1ba43f181b2))) (q (q (w 0x13a654e8ae909cb 0x2bb64f180d30ab5 0xa2414284e912e2 0x3e007826f050e) (w 0x2bbe2ea80d50c31 0x9d42f285d913f9 0x274c4b5836706c6 0x2bac2ea4af19082)) (q (w 0x174257acaf115e7 0x2bde2f985d181b2 0x6f45748a2515ea 0x8e40cc8a4115ca) (w 0xad415b8223047a 0x1cc42c68573001e 0x2be609a897c95eb 0x2bee0be82b91186))))))) (q (q (q (q (q (q (w 0x2bf6111823d15c9 0x13a414b829b15f6 0x13a657a826f001e 0x9bc57dc9d31539) (w 0x2aa401989e295ff 0x16a42a18aff052e 0x2bee3dd8afa8067 0x265a019c26f0066)) (q (w 0xcc57082970536 0xd341ba403395b6 0x2bd427489710066 0x2ac475400f801e) (w 0x21041b38a2a8067 0x20ac05a88511536 0x88c11e81c702d2 0x3c0be82b5056e))) (q (q (w 0x34c309434d95d2 0x21444e98a9a89d3 0x2ba41a6826f0512 0x278c1b38630869b) (w 0x8e40de8a2b9546 0x25c415a82b70446 0x2b6e1428aec9547 0x25c455182870512)) (q (w 0xa1c142899695c3 0x25c45708a8d15eb 0xa142aa434d869a 0x2bdc4b88aa3050e) (w 0x27f21a6c34d0e22 0x1ac4343836904ea 0x210457885e90c5e 0x6645208af313a6)))) (q (q (q (w 0x15cc15a82b70446 0x9d657487310b1a 0xae44618a8315f1 0x2a72388c34d02fa) (w 0x8e457e89d30536 0x2ba413a826f0e22 0xa5c54d4275869a 0x5c456b85f70c9a)) (q (w 0xae457d8afc869b 0x2a8c137834d101a 0x265a1a6c27512e2 0x21063dd8711852e) (w 0x2a340698a418c2e 0x9d44b8834d0bea 0x34c1c2861484eb 0x3e00782750be6))) (q (q (w 0x88c11c8a2b132d 0x1d6c15a82b7037e 0x214406983f084eb 0x2aa44e58554869b) (w 0xa5c4f1807f070a 0x5c43ad834d1442 0x714574800f038a 0x3c13a85a90a86)) (q (w 0x9d606c85d280ff 0x1c841f8c31f0699 0x203415c8afd1397 0x25a2007c00f00fe) (w 0x1c005800d01de 0xa1454c807f8c86 0x3415840ef82e2 0xac6150897d000e))))) (q (q (q (q (w 0x28ec43f83c50925 0x230c15881fd040a 0x1104077817102fa 0x3c11f82b91532) (w 0x8144d084928563 0x49a1e2c23f03fa 0xac41e2896f07be 0x110415c80ef1532)) (q (w 0x3e0be800f047e 0xd4c2ab82cd0dc5 0xf7e06c85f08563 0x2be415c49a18b9e) (w 0x3c15a828b0fc2 0x18d419486569457 0x156c42f879b0706 0x16262c4891b0aaa))) (q (q (w 0xa2c14e829f1456 0x28ae00787e1056a 0x278c069838b0ab5 0x2a0c487864e9507) (w 0x8f415b838708fa 0x11f600787e11456 0xa2c14e829f0b11 0x1f84515823d08fa)) (q (w 0x227448d447d801e 0x18d42ad83291526 0x1e842aa83830716 0x1d6c31887e10eb6) (w 0x3c3f0847d0f42 0x25f409a89b288fb 0x110415c828b053a 0x3c3f0847d047e)))) (q (q (q (w 0x1d0c0b489a8801f 0x28a4007447d83c6 0x1a442bc868e8b13 0x1fcc4c3489d8d2e) (w 0x243e39885731106 0x243c1b385790bed 0x100c40388d2921f 0x22ac48787150dfe)) (q (w 0x1f7c39885730296 0xd9c30d480790be 0x201c38385ef0df2 0x243e201895a900f) (w 0x1b7c36e86d50dae 0x201e3988573100e 0x1d343a583ab1261 0x17523a6c40311a6))) (q (q (w 0x16642b9874d0092 0xecc42f87df0e62 0x39c2d587750e8a 0x14f2498c14b1156) (w 0x1dd43a28931084a 0x119c4fe49318b56 0x1adc2f787fd08d2 0x1c1c38486d70c7a)) (q (w 0x16342b988071262 0x227644e89a10e62 0x119c35a863913f9 0x220c39983cf08d2) (w 0x17b2498c7310ae6 0x24c44c349fd9356 0x26ac36a49319106 0x15cc4fe893106ce)))))) (q (q (q (q (q (w 0xe5436649318e62 0x1b74515c6ff0a7a 0x16ac29b89311507 0x16ac29b83949533) (w 0x173c37d86c9009a 0x108454c8aa38db2 0x57c0de889d083e 0x11f40cc843f0b12)) (q (w 0x20a415b82b50446 0x11dc110447d801e 0x150c083864308b6 0x1ccc2d488ab08be) (w 0x246c2ca83670296 0x278c4cb89af0c62 0x88c11c8199037e 0x105c44c82b5056e))) (q (q (w 0x3c0be882908fa 0x11f656389ac88ef 0x2b0c0cc85a31581 0x11f409a88870392) (w 0x9bc0be800f055e 0x2704347482988ee 0x1adc4eb48998d2e 0x1f8c39887090c7a)) (q (w 0x109419082e11132 0x2b0c09581991052 0x4d444381c912e2 0x5f400782af08fa) (w 0x1c0a414c47704de 0x20a444cc6910fc6 0x9bc09a88870392 0x3c23b82af08fa)))) (q (q (q (w 0x262443f482982fa 0x246c0ee82051476 0x11dc157847d02e2 0x28ea44ec17d001e) (w 0x7760ee82051312 0x2afc314814b0b2a 0x664137889d0966 0x11dc0b882af1052)) (q (w 0x1342994829801e 0x1a3434283cf0a67 0x1a1c34a86910b7a 0x262652386b0913b) (w 0x2a0c4cdc2e11335 0x18a407489890642 0x12cc29b85990a86 0x10844fc87310b52))) (q (q (w 0x26264b8812b083e 0x261c38085330d9d 0x9bc4c486df0baa 0x227409a821f00f2) (w 0x20a420f842112e2 0x3c23b82af08fa 0x25c4551819902fa 0x2af4414841f0842)) (q (w 0xabc0b88829083e 0x14ce23b800f02fa 0x20a60f182871351 0x262630080d30bc1) (w 0x203411e891b0536 0x11dc29982b91052 0x3ac3a649ad801e 0x119c56f49c18fc6))))) (q (q (q (q (w 0x18f42f787fd08d2 0x16342b989c10dae 0x217c3ef87310b32 0x10fc28788070766) (w 0xa6c54e815f0446 0x20a44d6823d0b12 0x9bc29982b9001e 0x244412c480788ee)) (q (w 0x162414d88071502 0x217c3b1823d04de 0x14cc15c8829135a 0x762403c00f08ee) (w 0x234c3a580670756 0x100c3f1814b04b2 0x220c1ec86648e97 0x1ff41b3846908ce))) (q (q (w 0x18f435b8aa70bde 0x16642c6874b0dae 0x217c3ef87630e62 0x265c14d850e8e97) (w 0x19a2287c829047a 0x1ff43f1825903ea 0x1b7c3848ab90bee 0x674287874b0dee)) (q (w 0x9bc21f8207033e 0x163411e8223101a 0x20a442f87630e62 0x7d600784770572) (w 0x19c441813303b1 0x9640af836708d2 0x226453785f10ffa 0x1c3c36c86f11502)))) (q (q (q (w 0x1d8c40381f50e1a 0x26b4398885f0b1a 0x2034137843f040e 0xae4414823d0446) (w 0x19e00784770a66 0x1ca2099c7b30875 0x1a544b5868d079e 0x73c42341d98d0e)) (q (w 0x1540b2888b0c6e 0xc2c20483d307a2 0xcfc3b1843b072a 0x217c3d985370872) (w 0x1b344fc82cd12ae 0x1bd438a86170dfe 0x24c435d86dd0c8e 0x162414d81d91532))) (q (q (w 0xae4414823d0446 0x10841f684770a66 0x1560078067083e 0x1cd42c681810cc5) (w 0x1a141e782cd091a 0x1a1c34a896b0d1a 0x16d44cd832082cb 0x8f451441818b82)) (q (w 0x10c4332860e839f 0x176444541d9879e 0xd941b384690bca 0x7642468489086a) (w 0x73c14d8957067e 0x27e43d982b90446 0x73e39885990b1a 0x1234244836b141d)))))))) (q (q (q (q (q (q (q (w 0x18bc35886d5079e 0x16640c081cf0bd2 0x27e439887b30b1a 0x60615c822304de) (w 0x17dc4c383671105 0xae411181810dbe 0x73e02b830e8303 0x1b344fc82cd0a6e)) (q (w 0x60436e87150dfe 0x1540d2819f02ca 0x14cc15c88290446 0x19c20f842108ee) (w 0xbdc4584055801e 0x20427784c1065a 0xd3c07b84c700f6 0xf5c234846706a6))) (q (q (w 0x184c44187330a86 0xa6c1b382cd0b52 0x17c437d86c902be 0x1904378869114de) (w 0x1c3438786d90d72 0x19c20f842100aa 0xae4111823d1052 0x3c21f8533101a)) (q (w 0x1064297405588ee 0x3c02a84171046 0x1b5c1b385ee80ab 0x5f43b8842a80cf) (w 0x16f406f85e080f7 0xa2c14f89710c02 0x20602a823d056a 0xe0c3f18ad10dc9)))) (q (q (q (w 0x221c0e4829f0102 0xad413782b9026a 0x2a4a040c055047a 0xa2c3a182b702d2) (w 0x2b8c2f041658fc2 0x117c11186870d2a 0x2040b282b70c9e 0x60602a82b5001e)) (q (w 0x1c005800d05d5 0x1ec02a41f58c62 0x344b6873280f7 0x265c31880070016) (w 0x1dd44858744840f 0x19c39942eb8b56 0x81c0de82eb0e0e 0x1f840c0807b084a))) (q (q (w 0x66415a82230102 0x15415b864f08be 0x60640b845680f7 0x246c2ca87e30392) (w 0x1ec137829d14f2 0x1543f0808102ca 0x27f42f8407b801e 0x183c05086e28103)) (q (w 0xef40c18394840f 0x20cc52a8207059a 0x226c2b185370c52 0xe6c2d485ab0966) (w 0xb141c188170c7e 0x72444e826f0642 0xa7c0cc8135110e 0x8f44b882b50572))))) (q (q (q (q (w 0x1ec20f842107fe 0x81e0be8055001e 0x1b3436288fd0bcd 0x14f41ca42eb8d92) (w 0x1ff404042f78dfe 0x1b52175c2eb05ee 0xbac36e86d9137a 0x16ac2b9858d0a6e)) (q (w 0x71c1a0845f0e62 0x18fa175c19902fa 0x260a17bc383070e 0x6f44d782f708e6) (w 0xad415b822305d6 0x1ec20f84210fc2 0x81c0be8055001e 0x29e4321818080f7))) (q (q (w 0x3c103807b053a 0x286a03dc0550fc2 0x24ec321800d0706 0x1f8403d87a10eb6) (w 0x3ca007c00f00aa 0x243c4c9405583c2 0x220c573898e80f7 0x1b541b385ec81e7)) (q (w 0x2a7423083748303 0x1c0413c8902840f 0xbde56986de85d7 0x17da103c2070e79) (w 0xcb62eb85f3131a 0x19ca19fc4230001 0x128c2cf87270e5a 0x29bc4f1840306ce)))) (q (q (q (w 0x165431887690c9a 0xd3e1378285050e 0x3c1b2c41d0001 0x108c1a78af487a3) (w 0x88c11c8ae487af 0xad2218c1b1036a 0x3c00044398472 0x18c41b3858e88e7)) (q (w 0x165426e89e314de 0x88c11c8999132a 0x66415282b50846 0x6d41eb81b1036a) (w 0x21ebc00f08e6 0xf5e00783d7084e 0x265c2138423069d 0xae4143823d130a))) (q (q (w 0x3c1eb880d056e 0x1c2c28b870e869f 0x34c30743d78b46 0x2144274820708e7) (w 0x3c00084270372 0x60443183d6840f 0xad41378199040e 0x3c00084270862)) (q (w 0x17d406f85d2840f 0x40dc82070c2e 0x1da44e84207801e 0x264c4f18a6f132e) (w 0xad410382971442 0x109c0d881b50862 0x2972103c00f0002 0xd9c19640f381e6)))))) (q (q (q (q (q (w 0x3cc43186db12d6 0x34c30b43d784de 0xa6c1eb84318bea 0xadc406834f15fa) (w 0x109c10382b90446 0x3c1b2800f0002 0x12043d880ac840f 0x440989a7069f)) (q (w 0x15ec17b43d783c6 0xbde30d83cf00ce 0x265423bc8a503e9 0x185c201866489df) (w 0x1652287c6950e0e 0x6d40d8829700f6 0x1ee15c82b50332 0x8e411182a509dd))) (q (q (w 0x15ec03344ef847a 0x88c27783cf0c36 0x15cc007800100f6 0x6c4388407b8e62) (w 0x13be15c82b5036a 0x8e411e899908ed 0x137223bc4ef0446 0x88c15c82b5052e)) (q (w 0x17dc4c383671106 0x29ba03dc07b0dbe 0xad40da81b1052e 0xa6c3c144dd8572) (w 0x8e411e81f50a2f 0xa820fac4dd0446 0xad40dc81b101fa 0x3c1eb80010572)))) (q (q (q (w 0x76449840fd840e 0xbdc3468181091a 0x16642c684230a1e 0x3c1eb80010e62) (w 0x76607e8223040e 0x76438a82f70e01 0x88c00780010846 0x13a42f840fd81fa)) (q (w 0x11da07ec0fd03b3 0x421180fd00f6 0x407e81f5001e 0x3c0008427001e) (w 0x10744bc887e801f 0x105c1d281e3134e 0x3e1e8800e80f7 0x240c07ec9ab03b1))) (q (q (w 0x15cc15a826f0332 0x7d621887310b32 0x202c1af879512c1 0xabc007842b0626) (w 0x1cac16341f583ea 0x7d4103c389070a 0x1da443241f5801e 0x29bc32682f78b2a)) (q (w 0xae41378287047a 0x7d60fa880d056e 0x20454d89d304c9 0x15cc15a826f0332) (w 0xad414484310e62 0x25407942658572 0x2ba439885730102 0x71c1f7809701a2))))) (q (q (q (q (w 0x16b43c381991216 0x21ec005884c8103 0x105418e81430802 0x6f44f58057030e) (w 0xe9c2d587750102 0x10840cc823d0472 0x994111800f03ea 0x15544e9864c8103)) (q (w 0xadc137828715ea 0x99411c823d0102 0x269424040818002 0x172a04ac1e3074a) (w 0xae20fac6fb034a 0x25455689a908fa 0x29ba040c08103c6 0x6644c98595121e))) (q (q (w 0x1cc42b98943036a 0xae204ac2b9106a 0x86c0f081db1232 0x261c1ce83b9020e) (w 0x1c4c38787090e02 0x9d2132c5a90ac6 0x9bc3f443138372 0x17d438383130566)) (q (w 0x20413280950e1a 0x19ca04ac7310b32 0x29bc3b48489079e 0x994143878284cb) (w 0x88c398858d0102 0xc4e04a823d0472 0xc4c4cc8af5056d 0x2560408095047a)))) (q (q (q (w 0x2544d381e3069d 0x2060408423074a 0x2564be8135024d 0xad404a810114fd) (w 0xbac30741278572 0x165c09342eb8d1a 0xbaa093c2b90102 0x15cc2cc820701fa)) (q (w 0x664040800f0e62 0x3f44cc8a3281fb 0x10d207ec1270102 0x163424485731272) (w 0x34c52143138e62 0x122418985f7040e 0x1cc42c6800f079e 0xbaa189c1270446))) (q (q (w 0xbae3988599040e 0x7441ea840510cd 0x2414348848906d2 0x1c3c4db87030be2) (w 0xc4c38586410d72 0x1f1c132815f05d6 0x1cc442f80f30b1a 0x8e41118081001e)) (q (w 0x185a0e8c127047a 0x16642018665114a 0x1a5438389970e62 0x3f40e887150e1a) (w 0x2040938239047a 0x15cc1e788a281fb 0x9dc31441278e62 0x17b20e8c14b0e9a))))))) (q (q (q (q (q (q (w 0x40dc85cb01b2 0x18e421f819903a2 0x1ecc2b685990572 0x1be44fc84b30e62) (w 0x20409387010d1a 0x52c314412781fa 0x2682132c00103a3 0x23140e842eb8372)) (q (w 0x1c0c0cc82eb0002 0x49c15c86910966 0x1fcc37c41278102 0x1cc42b985a30e02) (w 0x13b41ad42eb8332 0xd3e1e7857a8627 0xcc431b81c908b5 0xadc14d838d0c22))) (q (q (w 0x122422f89bf0dca 0x12cc39884d10b1a 0x3c1a7868f0b2a 0x88c07e8081074a) (w 0xbac093823d0472 0xcc4189434f879e 0x26fc15b829b071a 0x1cc42c6848908be)) (q (w 0x3c1e7834f0c9a 0x8e411180fd074a 0xc4e1758127047a 0x183c15b829b0ce5) (w 0x100c39885990cca 0xc4c380868d0df2 0x49c11e82390102 0x2acc4df42eb85d6)))) (q (q (q (w 0x28450f88608627 0x1c3c13c83130dce 0x1e6c39885990e06 0x1243a2431390be) (w 0xadc0cc81b10002 0x184c14d87bb0b9e 0x29bc25987810626 0x8f417587030d22)) (q (w 0xe9400781270472 0x185a07ec0fd0102 0x66413241278cca 0xad415c84ef04de) (w 0x22aa132c6950966 0x43e888d3076a 0xadc0cc81b1086e 0x8e411e89970536))) (q (q (w 0x15b42cc812704ca 0x1a544fc87310f66 0x1c5438687070806 0x3f604080fd0dfe) (w 0xa840fe842310fd 0xae45528171026a 0x49e04080fd056a 0x28c4416880f0541)) (q (w 0x2040938423056a 0x1cec53b412781fa 0x996111869308c2 0x122421d8a130869) (w 0xbae1e7871b0e3a 0x183c189c27913a5 0xcb41b582eb0dfa 0x16642c6822301e6))))) (q (q (q (q (w 0x27e439b87b30e62 0xcfc040812704ca 0xc4c30940f381fa 0x49c13280f30e16) (w 0x21ea079ca9d0102 0x163417582e11102 0xcc443d41278e62 0xbae4f8894c84cb)) (q (w 0x18da189c33510f5 0x9941c6432d8392 0x3cc21082eb0626 0x2562079c0fd001e) (w 0x81c07943139116 0xa5c04a434f801e 0xe9e06c85ce812b 0xed653785f10f76))) (q (q (w 0x27e21e8c0d90b79 0xae40cc83cf0266 0xf5606c85ca8267 0x4cc2f686730382) (w 0x4ce15c82b5052e 0xa5c09989371341 0x4ce15a82b9105a 0x27e43d98737024d)) (q (w 0x19cc3dd83d4824f 0x421081270bda 0x108c11e82390446 0x8e411e83b5001e) (w 0x3f41a780f30266 0x49e06c85d481fb 0xa5c32681c115e5 0x4ce15a82b9105a)))) (q (q (q (w 0x28a42fb87bb024d 0xd3c07e8133047a 0x3f621880f381e6 0x13bc15a80950571) (w 0x17d43dd8274812b 0x8e411e8997024f 0x3cc04080fd012a 0x265c0e08ae88103)) (q (w 0xad415c882d052e 0x8f40938a28812b 0x3cc04080fd012a 0x2560d284f28103) (w 0x2b32079c23d14ad 0x23424089af1406 0x25e44d28ac7011e 0x107c0f1842713d2))) (q (q (w 0x11541e3836081fb 0xcd45588ab3042a 0xf2c16b8320824f 0xae4461811d027a) (w 0x4cc4b882f68267 0xa1415c817104de 0x107c1d48425056a 0x4ca13ac00f0102)) (q (w 0x24dc09942f78382 0x4ce15a82850572 0x4cc13a82f70c99 0x107c14283a9084a) (w 0xae40b8800f0102 0x29c40c44133856a 0x2624259878103a2 0x41c20f8001084a)))))) (q (q (q (q (q (w 0x9bc0cc8133154a 0x4ce04082b50572 0x1da42ca8ac50c99 0x107c1a68a8b14de) (w 0x4cc11e82390102 0x26402b88ea83a3 0x16544f5891b04f2 0x9d60cc81bd0ab6)) (q (w 0x139217bc81d12ad 0x8e413a82b704de 0xd3e2128001047a 0x2640de858110c1) (w 0x1a5c30c8ab90c9a 0x8e4040834d069e 0x7440008133047a 0xa82099c081083e))) (q (q (w 0xad415c817103ba 0x77606a85d483a3 0x1e1429b830f153d 0x342187c4d709b6) (w 0xb244c4830f13de 0x10c4ab833106b2 0xbdc03c808f0052 0xadc137875902ee)) (q (w 0x411e823904ea 0x1094093834d153a 0x74620f80fd03a2 0x109c040800f0266) (w 0x3f410341338102 0x9d60998081001e 0x66448d8a650b29 0xad415c8297154a)))) (q (q (q (w 0x4cc103800e85ef 0xd5c1c48894840f 0x114c1ac430f8796 0x4f410f830f078e) (w 0xae4461811d110e 0x1a1448f8688861f 0x23ec163434f8d1e 0x1b921abc925042a)) (q (w 0x135c279879b06e6 0x324191809701a2 0x1e410a808d08b2 0xd842298aca876b) (w 0x1d241ab83c7076a 0xabc0e381730712 0x49c4858239083e 0x16520b9c23d084a))) (q (q (w 0x9bc14d8aa90066 0xd5e46c82c68067 0xd3c0198173056d 0x1094093890b0472) (w 0x107c007830f047a 0x28ba0b9c0010102 0x171c13784030156 0x2a1c0d282b70b9a)) (q (w 0x49c0b9819911e2 0x107c007830f084a 0x268457980010102 0x15c1c2803282e7) (w 0xa5c0cc891b13d6 0xce3dd82b50572 0xbd43ed85fb11dd 0x18d420180570156))))) (q (q (q (w 0x29bc326859513d6 0xcc11c81271236 0x5cc4b887bb084a 0x9d40008207083e) (w 0x109c0998081001e 0x25c457a40338102 0x22ba093cae9151a 0x174c5468a410132)) (q (w 0x10943668057012a 0x3cc333870d0e0e 0x107c38a81270d2a 0x252079c0330102) (w 0x74407940958092 0x25c4420800f0102 0x1a5404a85d3151a 0x3cc20f80fd0e0e))) (q (q (w 0x1c54040800f0cce 0x20421380330e1a 0x21fc14286428067 0xc8c43d4081856a) (w 0xe742d783170636 0x16542aa87690ce6 0x231c04080958472 0xcc00784170eb6)) (q (w 0x3ce11c88088103 0xbda07ec3f10065 0x1c843ad800f012a 0x20400084170066) (w 0xcc20c803301fa 0x103 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,76171477184658633355427934),(12,130868802688602808906743815),(15,118207567487111),(20,6494010598407284031622),(25,76171477301752223667060830),(30,914334090999971996),(35,136903493353653),(39,14942159963120948363279),(40,282281160218219465731658104847),(42,842273747645841542),(51,1053959968669909081),(53,842270998262898835),(61,623996742166850879347819503799),(63,9187347844052834156712),(64,623996742129741192578487812190),(68,16712106185),(81,14351864159359312551942),(84,14942272563556993163270),(86,1094477526137757862),(94,119859250946183),(100,6936786505969716838540),(103,174245343079428345645767602044337928880162),(119,9187347847351838892209),(120,94018043199622),(121,106115154485405),(122,124804368777350),(123,14905419600110310195234),(124,92918531571846),(125,95117554827398),(126,76171477090077541810569310),(130,194621209362531),(137,134703127953589),(138,14630912090),(140,788223404620783751),(146,819750800968704134),(148,55919534564749182701256838),(156,623997044361407791257462661287),(160,16712106153),(164,247607957310063223079140941863),(167,10994736881380184383498),(174,1053937981860438154),(178,9335146982121907085480),(179,118210990096519),(182,71032730812578760806736010),(188,7121240444704224657556),(192,1035945570160394329),(198,7121289990348647784615),(208,1080969473349263407),(211,123616834470152191827386402),(212,93696068076206599713513494),(231,1504253957890424879),(236,16107405424),(238,138548129792029),(243,1094477525801844870),(244,837769598330101906),(245,1089973376620331187),(246,1089971177462849682),(247,9298194954321929101383),(250,8855473062466562695215),(260,70729097265498520244568235),(275,123617129618052973334986786),(276,136352327213111),(279,62481180045575623294736281731837919280),(291,864792845495984296),(293,136352328261805),(306,8966153565948933161160),(312,1134992872366907451),(320,138555177189608),(339,309521584107542002496432750657),(344,6937153602757642903437406078885910),(351,1053962168162705475),(353,14942313105852063088706),(357,2028466291749552967052931537059858),(362,1094492920844198035),(365,127008023134415),(367,599232500292500700848365093064),(369,139104932995265),(371,1121514518809747640),(373,1135040711190192284),(375,1135044011537342665),(381,1139547611030405333),(385,8634062630277010899082),(386,14361747479),(393,63140865388220204789723465664258441250),(403,517282369375258677201055497822108406743074),(406,11585361491348481859613),(413,133055269986450),(415,15771353134),(416,1139544861915488429),(417,4125806661722910743014263376384913609589063714),(420,133605831123122),(422,1278096),(427,127008023150802),(430,69521167673662057521266822),(434,16174006318),(442,16241623154),(444,70126220951342272520593582),(446,16711753912),(455,100953940049925980071518222),(456,1558304301049831450),(458,1504258906229694478),(463,194620672491619),(464,194621209395299),(465,792357796324009019919118565424),(466,15705358563),(467,131951059927065),(468,16242262243),(471,2535600817311215543840439949131810),(475,1089990971021189321),(477,108202698242195238399959087),(481,128106058154153),(482,75264524470952838343073969),(488,102264245534745),(492,2535600816102142132265419658395682),(494,8633913996085943459883),(495,16107044881),(498,8929070911221921120426),(504,1974428),(505,13356005721448725102666),(511,5132051341127000919071551087108270),(518,1135044011537105097),(521,626472622208523650349258932396),(536,16644276344),(540,106115490046133),(544,136902151209143),(546,13651113095330339184727),(548,1878064824006098994),(551,134705611301043),(561,1657393389933232205),(562,549957784193497929607120731413282958934050),(565,38689869402176441069002778),(569,126454307012633),(573,133605092679827),(575,76171514069136283052466355),(576,9298276039463032750258),(579,4192710258614144095408718211193115768867061794),(599,139104060121269),(601,28992077918),(607,37783396502000237560561704),(608,14351864145614343323654),(609,4612231017211802509360),(610,14942159955973048975366),(611,14315123789751604543522),(612,15089887040847405711394),(613,3449143),(614,1616823056242884630),(615,1292559484488826894),(616,3547451),(617,2596457948433337590067419230625852),(618,14647165183078376472610),(623,3547423),(624,3187043),(625,11031603344631304355874),(627,139104933011640),(628,131951865233433),(629,1121529913046376658),(636,4722789847075960176654),(638,38689795660229544629288974),(640,69955552220664109067963232467118645286),(642,31131869222130632009891854),(645,3547447),(646,3121467),(651,106114617548957),(652,3350845),(653,183623744012302),(655,1445725857519665212),(656,316932297315487604913977212942),(657,3547457),(658,14362787863),(659,2028448957264014187361744988487686),(660,896342341883292443312474710090),(661,15052993570294320398402),(662,138555177189577),(663,133606368133333),(664,851282596369686674),(666,1562800753046274062),(667,3481935),(668,3514703),(671,12952477745),(672,13688002049638943612954),(673,3449175),(674,2941271),(675,3514711),(677,1562800749489078286),(678,109420847483397314911485994),(680,3514715),(682,1089970077414260850),(683,12618090910408166268950),(684,1080944184179867760),(685,810742502202245148),(688,3383655),(689,3449191),(690,1558330689530323026),(692,810742502202146832),(693,2973999),(694,3481963),(695,2974031),(696,8966176069101918019757),(698,13651153631026661179442),(700,563012083009699888),(701,563012083009781854),(702,606654394809750490895757049882),(705,287236849347309189185243791398),(706,3449203),(707,1974491),(709,102815948316811),(712,31131906138138427236147242),(714,1053941280395296874),(717,4722929494952654913596),(718,132504104665233),(721,4722911480553876996144),(722,3383667),(723,136905573802167),(724,28186771550),(725,28455207006),(726,28723642462),(731,16443654333),(732,1094478076094898330),(744,133050571571225),(749,80273610948632),(765,12952510513),(766,8965964399367460831366),(781,38690090848697360352739384),(782,28413114401664562478006298),(783,819754099772031030),(785,837749804301860922),(787,864771402066083904),(790,927821796849270862),(793,539769061058762446553242501160),(794,981883686357368922),(795,11585118278274758623261),(797,837771247530205330),(799,9003105606939157643476),(801,98968060395688),(802,23287824478),(804,576519582283087951),(806,1135006073687965820),(807,9335151511563211866289),(808,1135044011536949432),(809,14020088512500852465771),(811,12765570287405265018909),(812,116009685147786),(814,1950089428668301334),(815,846779546028163211),(816,136351656190009),(818,14020102025498287628317),(825,1035926881885814886),(857,11585037213481465954351),(907,133605361377478),(908,136355549028417),(911,1053937981860438171),(912,132504104575133),(913,2941231),(914,102816283074587),(915,3449209),(917,133055538454729),(919,1035947773545725979),(920,27717009502),(923,3481959),(924,38689869460746878073749542),(927,927808048926761015),(928,11142297321521979711530),(929,1094478076094898346),(930,11142315338119512449038),(931,1035943925054292115),(935,14430052502),(936,837771247731761298),(937,139104596893867),(938,105561438502976),(939,851266649557827642),(940,9298010295746184970396),(941,132504104657065),(942,28412671679800195573694478),(943,3383643),(944,1638557),(945,3416379),(946,28411970635968100255842318),(947,1562819447831298156),(949,9298028310144627409052),(950,98967926169768),(951,1736911),(952,2072783),(953,2072776),(954,3481903),(955,1914056233065955342),(956,138552827412575),(957,14362984543),(958,69519986937908557633470598),(959,38689426680315922522431502),(960,3547439),(962,3416445),(963,3514655),(964,102816485294234),(965,76171514204273412018962632),(966,869297544769192109),(967,1139516821147631770),(968,18136064257745605194104854),(969,1139547611231699122),(971,1094478076094881962),(972,2072817),(973,3416411),(974,136352327803005),(975,136352327802993),(976,139104395731117),(977,138554572283928),(978,113261375381550),(979,117659421892654),(980,14631485535),(981,136354072559711),(982,13208413754460270542886),(983,136353267253343),(984,7121285486199667286183),(985,3481969),(986,94905289007684416478355482),(987,136351858475181),(988,8486484158686758821927),(989,106114483200145),(990,102816753819802),(991,16624574905800796888285198),(992,869296994879168658),(993,2028404386284037923462673126735878),(994,2170465435547780508135207559380998),(995,3416435),(996,11142315338119445266446),(997,9150639008432972570679),(998,9298248997517256466510),(999,32340979549720044529565710),(1000,9150639005139001606187),(1001,11437445227251558113302),(1002,13651113095330943262802),(1003,13208332681418425950255),(1004,7600923318221502128187),(1006,11585073225236054728730),(1007,3416427),(1008,139101174423733),(1010,1794255),(1011,1089998118048161993),(1012,1711436585461702716),(1013,102816282927131),(1014,98967590625448),(1015,118211393167510),(1016,1094495120404332698),(1017,1657393389933256752),(1018,1090000867967975594),(1019,1728712),(1020,1135044011537268948),(1021,1794248),(1022,113643749955257344492765209),(1023,930969599781064652067789275161),(1024,8634112159971199967296),(1025,1121530463741853896),(1026,136901547139241),(1028,106115221594269),(1030,12953493680),(1031,1080970025589129360),(1032,1364621477110136854),(1033,1859759),(1034,1135043461982617789),(1035,16645005501),(1036,1000289707586632952700958244898),(1037,7121294492848293650486),(1039,1116994424628740273),(1040,1116998823077920948),(1041,1974484),(1042,1139544311555645621),(1043,1094477526070542490),(1045,869297544030929050),(1046,12953518253),(1047,1139543762135630039),(1048,1121529913046163637),(1050,869297544769167533),(1051,136905573867689),(1052,1094477526070509718),(1053,16309305557),(1054,1094498968359362743),(1055,103366643761299),(1057,576512435457507354),(1058,1950089428668399638),(1059,2028466290842674116885172300431366),(1060,1558304301049831453),(1061,134702725243050),(1063,10469179409),(1065,111225898316026438285271081),(1066,1099011914909311159),(1067,1396217599444312114),(1068,8966176068551893532811),(1069,106115221495953),(1070,1035925232752582790),(1071,27918336094),(1073,25569525854),(1075,576529479565672542),(1076,106114684625033),(1077,4722848419712927916061),(1078,136902151209141),(1079,4722789852024635015190),(1080,38690090763120168722120729),(1081,4722929492203003142173),(1082,14430126215),(1083,1121529914053157077),(1084,8486488680436583743688),(1085,1035946125889749192),(1086,623996742240588306150480822446),(1087,8486331036855090659496),(1090,13208413754460270772294),(1092,8966135536155247419546),(1094,1121502422369616022),(1095,108203104088588605979025455),(1096,1711502557166149692),(1097,190221619118139),(1098,9298276039463033012434),(1099,1396163716999209010),(1103,869297544366366874),(1104,190221619183645),(1106,106114684657821),(1107,70729281737447804836888721),(1108,282281160218219458583758716934),(1109,4722789847626051567654),(1110,601692661014597149105469227034),(1111,37783101309035418944249882),(1113,1103514961828012178),(1114,118210788909194),(1115,828762948696940713),(1116,109411771653782901061181479),(1117,98416425255046),(1118,1103452285839327292),(1119,8966135548799832473746),(1120,12953550905),(1121,8855306451275415355536),(1123,132504104689837),(1124,16711614581),(1125,103366642786331),(1126,13873608934620694192169),(1127,8929066404873044705419),(1128,14430027859),(1129,109412398870107956040917039),(1130,132504104698001),(1131,1000289707586574404256400736290),(1133,1139516821147566234),(1134,8929066404872709161106),(1135,118211728695431),(1136,1396214294534086678),(1137,846779546028187787),(1138,1058449279075721355),(1139,1094498968963571890),(1140,13208386729564038815782),(1142,72542670466864250772357264),(1144,8855274904080005603375),(1145,111829918476942290041921591),(1146,9150620988537844391975),(1147,11437499272096421175334),(1148,128107534688406),(1151,11585118260682304167978),(1152,1695901),(1154,7505115550093248009750285254524978),(1155,9335174031210079281335),(1156,9335174031210683580598),(1157,113259361722383),(1158,13825851438),(1161,1135039056150757441),(1162,927847080649941007),(1163,869293696008708231),(1164,7121253958802984001682),(1165,837768498281513018),(1166,968374537145409671),(1168,103366643605651),(1169,626472622208523650349258932401),(1170,9298276039463032791218),(1171,102816753819818),(1172,76473708734137883092770989),(1173,76473487157030168680571050),(1174,833262149740863630),(1175,134156727500975),(1177,111225640025577860217970735),(1178,1121502422503882887),(1182,1139547611231781052),(1183,8486321992267675230262),(1184,53199082445646305766228104),(1185,106115422945461),(1186,842274847292006575),(1187,626471413208682846405227020459),(1188,9335133471323024957615),(1189,106115422920874),(1190,138553096478876),(1191,136902151110825),(1192,9335151511563211866284),(1193,139101174456496),(1194,118211594338450),(1195,1736849),(1197,13577348635934797389872),(1198,869298094457921712),(1199,9335174003719671251113),(1201,255044061059638563850640809998),(1202,136904835915988),(1203,616566985831122729758635704488),(1204,1121502422369714342),(1207,136904768495799),(1208,106115154387089),(1209,131955691208848),(1210,9298212923638247186507),(1211,1103483076057931942),(1213,1139516820946280621),(1215,9187532497135450030186),(1216,8892199938323725557814),(1217,954860439459954856),(1219,9298276032309361516649),(1221,1121523863249158325),(1222,14020088512500852023325),(1224,9150639029324163661929),(1227,1116991675178483832),(1230,13355924648408021327914),(1231,465521978879489530049099808910),(1232,16107307120),(1233,8633923006042299809964),(1235,76171477315281164759933111),(1239,124806650757288),(1240,842273747646120104),(1241,98967590600871),(1242,810742502202335366),(1244,1121502422705234089),(1245,108203325485551235583762502),(1246,113643749955257346237980728),(1249,6899906535768945041562),(1250,6899906541816393212043),(1251,1094477526137757831),(1252,6899911046515666509959),(1253,16174817453),(1254,846779546565165203),(1255,968375087236792467),(1257,563016481593081916),(1258,1121528811319910569),(1260,136904701386921),(1261,9187500971938058436776),(1262,1121521114201645228),(1263,14630510616),(1264,778264),(1265,98967590600728),(1266,846779546028318867),(1267,76473745663672971553325268),(1269,927840490828922958),(1270,8486430115490425069607),(1271,119857236893723),(1272,133605361377481),(1273,8486484121854260568154),(1274,136905372475561),(1275,1139516821147631786),(1276,233104854622302),(1277,1396163716999208998),(1279,15435874369),(1280,106115489980561),(1282,1099011913835569335),(1283,118211594313875),(1284,124806113878154),(1285,106115489964177),(1286,599233709255209296722970951818),(1288,1914089222441812010),(1290,963872585308356635),(1291,4612194984015730294826),(1292,1286289),(1293,8966135553199758000274),(1294,1396207703839662130),(1297,792729753094307879),(1298,14362476630),(1299,136905506693301),(1301,827018908129880225243969806383),(1302,1089998668676251814),(1306,13651108587333000773682),(1307,139104932528309),(1308,76473745650166568704188588),(1309,103916131229862),(1310,2072721),(1311,1974429),(1314,111830250545370408986271794),(1316,108202661326189092844003375),(1317,8043622688235273388188),(1318,1080943082922696719),(1319,828762946549137542),(1320,16712007737),(1321,6604510890821396422682),(1322,8043708243427744768027),(1324,136905372786872),(1325,73450877464594764864536748),(1327,119857237680263),(1328,130304208887976),(1329,6604614492306805293111),(1331,13208332681419566997542),(1332,1094478076094881946),(1333,8855491110951476633678),(1334,9150512902143969075257),(1335,1080962878159519856),(1337,8633945489401927565418),(1338,73450582451812417672675496),(1339,7626800101776549144912080545464376),(1340,1139535513248047272),(1341,9335151511563211907253),(1342,8966099522201434030248),(1344,8855491099955487432747),(1346,927843781712404495),(1348,9335147007963584495797),(1349,106115422855313),(1351,8855473044873370263623),(1352,9334921798841533825192),(1354,76473413397076021429518480),(1355,136902151053457),(1357,138548935098393),(1359,940910601039015841513018605628),(1360,9298240005716868702286),(1362,8929075414271926919334),(1365,76473745663672969002844328),(1367,8965959893569615552647),(1370,1135026965348057115),(1371,981886983817609243),(1372,9298212957725321977899),(1373,1094475326778867880),(1378,4722929496602325114974),(1380,114856808282398597606752316),(1383,1053939631262097546),(1386,594281947880267333963476230187),(1388,8929287110394729808010),(1389,7121294495597341245596),(1390,9297861642867312123931),(1396,16644178040),(1397,16912449553),(1398,98967590600860),(1399,138548935262332),(1402,9150454359204419666040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120204ac83b1129 0x12cc26886b30392 0x18d432188e6824f 0x3cc48d8595024e) (w 0x43ad80fd0e42 0x20420b807b074a 0xcc20c8033001e 0x21fa007c033083a)) (q (w 0x34c3004033916e 0xd340e08aec80f7 0xad415c882d053e 0x2bb2040c00f0fc2) (w 0xe2c07ec34d037a 0x20411e87e1056e 0xa745764127801e 0x20411e8127053e))) (q (q (w 0x27aa007c00f0fc2 0x8f40b240818836 0xa2c15b82b51246 0xf442f041278fc2) (w 0x5ce14e8a0a8267 0x21641d288890901 0x1df441c41d183c6 0xd2c22c420783c6)) (q (w 0x3d44d38a4e84eb 0x9ac0a188aa85ef 0x9a40f080f0861f 0x784136434f84d6) (w 0xb34365436182b2 0x3ac076844a876b 0xf561948a3487a3 0x1a8c35487390d49)))) (q (q (q (w 0xd4c1da86fc87af 0x1d1c22e43b58aae 0x197c1a743ef83ca 0x7460e882f6869f) (w 0x1016038807308b9 0x1b5a20ac7e50ef5 0x22bc3044437872e 0xe5c50a86870db2)) (q (w 0xe5e1c183850ef2 0xd6c1af832f11bd 0x1ea4197c415011e 0xe4c1cc86c08897) (w 0x23c1af82dd08ef 0x271a16ec32f0896 0xe64362432f934e 0x11f606d85e68897))) (q (q (w 0x1b8a26ec3990d91 0xe4c37644e58726 0x13be210847689db 0x24a279c41b08ed) (w 0xe9421482dd07de 0x1e9c10383968127 0x24c21b842905ba 0xe5e0ab826c8127)) (q (w 0x1dec21080930ef5 0x225417382c68127 0x117410a83830702 0xcd619a835b066a) (w 0xbaa1f7c3990d9d 0xe0416387f10166 0x11ec07a82fd0706 0x24c19a83a505ba))))) (q (q (q (q (w 0x2ce1c986e68127 0x1dba16ec4ef0749 0xb7404984771076 0x11bc40140938126) (w 0x1dbc198835a85bb 0x79419b845c85d7 0xbf620a87a883cb 0x22143ea82c911a1)) (q (w 0xe742cc85610b4a 0x10de1c986e8866b 0x194a287c3930dc9 0xe643654335866a) (w 0x14f61cc86c68a67 0xd3219ac4610669 0xe142b0c38112ae 0x11dc1db87728b03))) (q (q (w 0x162604982fd0b02 0x1eac2c4833509d9 0x10dc05984e505fa 0x16262c0850f0126) (w 0x1e2a2c7c2fb0edd 0x1624401858f0696 0x160417e8477076e 0x160423b84210126)) (q (w 0xbf629683208127 0x1dec2c4c41b0125 0x181c33286848b1f 0x11dc43c88228b2f) (w 0x24c18d858f0b12 0x6222c4c4250127 0x29ac2cb458f8346 0x169620c80928b2f)))) (q (q (q (w 0x14f22d7c3990b85 0x1e940d284c3083e 0x14b421385330f5e 0x255c16385af13e2) (w 0x13741c1838107de 0x1694049877b08ee 0xe6433840938b12 0x41c1e543998126)) (q (w 0x1e410644c3879a 0x24c1c986748b13 0x24c11889de8127 0x83c26184888727) (w 0x16842cf850b0e4e 0x13741af865300f2 0xe64258841905ae 0x130e1f784610a7a))) (q (q (w 0x130a2cfc23113c1 0xea620f85330752 0x108c28587d30f49 0xf3c29e84890b26) (w 0x167c1d4844b066a 0x14b403c87af08c2 0xe6429984b10e9e 0x208c26e838307de)) (q (w 0xe663f28381058e 0xe041cc89f1058d 0xea62798399882a 0x2cc212833509c9) (w 0x10dc3d5850f0752 0x11dc1db877309da 0x13ba19ac3990f52 0xe4a19ac3350732)))))) (q (q (q (q (q (w 0x7242bf88450732 0xe941e7845b086a 0x13b416d840309ca 0x2cc198834b00f2) (w 0xc5c3b782eb0ee2 0x24c23b84b10a1e 0xe643d483350f56 0x24e1cc84770842)) (q (w 0xd1c1a582db1005 0xc5c059c3150ede 0xe643d484770126 0x38e07185b08127) (w 0x16ca16dc3670bcd 0x175a072c0e101ca 0x91c22b40e381c6 0x992123c4950282))) (q (q (w 0xb941ac426590ee 0x38e07280e285d7 0x3962f080e10c01 0x19b2198c0930e61) (w 0x12d438742298452 0xe4437643358976 0x1bb21c9c7090d9e 0x2b24372439995ba)) (q (w 0x12d425b870c8753 0x165c25b86c8876f 0xfbe04983b710c6 0x105604980ab06e5) (w 0x192221bc04b0ba9 0x191420a444b8646 0x11de04985ac88b7 0x19e437c80570efd)))) (q (q (q (w 0xa5c43644b18126 0x13762fd87e88987 0x13962f380e10c0d 0x13b61c880930c89) (w 0x24c17a80ab0c39 0x13ce06b860a89df 0x143e30180d30bc5 0x175a299c0d70c21)) (q (w 0x9e430e453d81b6 0xbd42bfc0930142 0x182c20188728b27 0x165e04983b70dce) (w 0xfdc1c882510fd1 0x1cc42b685510b32 0x100c25b89f90b5a 0xea2128c2f50126))) (q (q (w 0x1fca2cfc69f04e6 0x294c45644dd89ba 0xc7c2e345a18126 0xc8c20c887a8b4b) (w 0x1ed428a85510cae 0x2954363841d121a 0x24c36786c10c0e 0x13be0a584ee8b5b)) (q (w 0x12d442f45af86ca 0x52c3cd857f0c2e 0x24c05582f50722 0x9e425a85a08aff) (w 0x2ac2bf86110e0e 0x996132838c8aff 0x24344a685ad0afe 0x3542d2457f883a))))) (q (q (q (q (w 0x16ba2bfc57f0c16 0x1696049870904e2 0x13bc02b85fb0e89 0x1694356841d121a) (w 0xe641c885530f02 0x16b42bf87090dda 0x13be51f8417129a 0x13e6049810f09f1)) (q (w 0x116e43d832308b5 0x1d44002806d06b9 0xd2c22c85a7092a 0x9cc54f435d868e) (w 0x9cc35245538d36 0x217c3cd85a10722 0x944352457f8126 0x94430845a58d4e))) (q (q (w 0x24c26942518c26 0x16842bf87d889a7 0x37406d85b08aff 0xedc055857e8b5b) (w 0x218c2cf457f89de 0x24c27783b70afe 0xc8c12783728aff 0x1e41ac848510de)) (q (w 0x219c3a782e50af6 0x2a7c1f786710ec2 0x29ac36486c70d9a 0x217c3c2879b001e) (w 0x93e049824d076e 0xfbe13c80a10b41 0xb941ac83230829 0xe244ab8321090b)))) (q (q (q (w 0x1e6c12783ef04a2 0x15fc27783b710be 0xbc41f9424f8126 0x6ac1e78633097e) (w 0x171c13b857b0af2 0x119c170831d0752 0x1d843ef878508d2 0xedc2cb885f158a)) (q (w 0x24c37286eb0dce 0x6ae277824f0d82 0xedc4a6841f08b5 0x93e04981ab09de) (w 0x1d820f4c33703d1 0x217c3cd82f1890a 0x24c27783b7049e 0x182c06985ea849f))) (q (q (w 0x10ec0d2833e88b7 0x116c3b0831d0b8e 0x1bac20f86e3079e 0x13bc37387310ae6) (w 0x13bc1db81ab0126 0x259424841ab849e 0x129422f824f8712 0x154c2d2825104e6)) (q (w 0x13bc42f83ef0f0a 0x94620f80930356 0x180c40182731121 0x1e6c1f782f1129a) (w 0x944049885f0f0a 0x164a128c1ab09de 0x93438186131502 0x1174036863a85e3))))))) (q (q (q (q (q (q (w 0x200a1f7c35b05ce 0x2534055887b0afa 0x1d9c1c8445b8126 0x12e435344698806) (w 0x13bc1288485896e 0x20ec1df849084a3 0x11341bc43bf8696 0xde61f082d706fa)) (q (w 0xd764a6835d0719 0xefe0d583bf0719 0x1d84127837906ad 0x109c1df824f8712) (w 0xf0422a43798356 0x90c0f443bf8922 0x169c24a845508ae 0x184c23486108783))) (q (q (w 0x2ac22d82790c0e 0x24d40bc88a488b7 0xcdc0488077017a 0xdf41f7874f047e) (w 0x117c238845b0ec2 0x9341d2883b0782 0x13bc1bc81ab04a2 0xf06044880280ef)) (q (w 0xde41aec24d06b9 0x3221f7c1ab04a2 0x2f449a816d0536 0xcdc22680910006) (w 0xb943a7823f06b2 0x11c41f7876106fa 0x13bc12680770782 0xe1bc81ab04a2)))) (q (q (q (w 0x1de1228805129d 0xbc205ec427049d 0x109c00080bd083e 0xc25b86c90356) (w 0x2682064c09309de 0x3241e0834b12ae 0x6ac2778003096e 0xd2c1df83588007)) (q (w 0x22f440140c9868e 0x13bc37384b7129a 0xc1bc869f04e6 0xe8a0b6c0930356) (w 0x88c0d6845f0a3e 0xba41be85c70922 0x5b41c4876112ae 0x13bc37384b70356))) (q (q (w 0x5b6001869f04e6 0x1b94107810f067d 0x19d42598ac50a16 0xdf44b780790446) (w 0xd743b082e90e9e 0xde437183c108be 0x13bc00186e7096e 0xe04981ab02da)) (q (w 0x5b6324841f0e11 0xfe41cd883b0719 0x2ae417a854f0ada 0x107c1cc87090726) (w 0x109c00086ed0d9e 0x5b20d5c093049a 0xd5c38a83230976 0x1bb40d58389017a))))) (q (q (q (q (w 0xc36784ef0e1e 0x21ec1a3838c8357 0x1c52127c94d035b 0x152c20a4251866a) (w 0x1e419180ab0096 0xb943a785d506b2 0x93c1c4876112ae 0x6ac00186ed0d9e)) (q (w 0x38430540038126 0x14f2070c5eb0d3e 0x6d44a741ab81ae 0x9ce026877e849f) (w 0xfca178c1fb0569 0x112c44a433585ea 0xd3219fc709074a 0x3742e1435d863a))) (q (q (w 0xd743b943798d36 0xc1d1c38b06bb 0x1a6c25e86cc8007 0x1e7c38c86a6877f) (w 0x22fc036845c87df 0x23c0b343f386b6 0x10560d182ac82cf 0xe9422b8215048d)) (q (w 0x139c3b983e111f2 0x1b22225c46d0922 0x1c0a226c6cd0976 0x1b9a22dc7070976) (w 0x1152234c6eb0976 0x109c1d2892f03d2 0xfcc1ab83a483d3 0x1bfc25d86fa87e7)))) (q (q (q (w 0x147e544882089df 0xb8c53d85a703d1 0x12f435641e988da 0x21f229ec79d0e2a) (w 0x180a2a5c85503c6 0x24c34d86a510d6 0x1a9c2cd86a48aa7 0x15f6049853d0d5a)) (q (w 0x2a7a0d5c1ab0a1d 0x14a2287c09310c6 0x2b1432487df08be 0x21ea294c2f510be) (w 0x35c356457f868e 0x24c29445978c32 0xd641e380948a53 0xedc12843c7868e))) (q (q (w 0x181c06985e684a3 0x17bc0698610876f 0x6b41e3838c8b37 0x228430341ad929a) (w 0x6b44a68264878f 0x167e06a85be84cb 0x1686049848510bd 0x9941c680c905b9)) (q (w 0x13e2064c1ad129a 0x43c2dd41ad80ae 0x13e433642658b96 0x255216ec9150d46) (w 0x238c2fe45a5940e 0x9d61a382748b5f 0x48e091808f1071 0x16e401d80af01e1)))))) (q (q (q (q (q (w 0x192434745b38e86 0x28fc06445b58d0a 0x128442984be8b83 0x1ecc2b68599066a) (w 0xdc413e854f0ebe 0x24c20182f509a6 0x170e1c4835689a7 0x1a4434a84d30646)) (q (w 0x1a1434786970d02 0x1592269c53d0766 0x9bc42f82690f36 0xc9a2b2c0930a1e) (w 0x1e1428e83730e4a 0x1c0c42f87310f36 0x18f437787070d4a 0x15940b686490d6e))) (q (q (w 0x14f4229876105c2 0x15e20b6c0930646 0x5b42e144538346 0xc3e049830e82db) (w 0x10c2be86610a41 0x9bc063825d007e 0x4940808481061e 0x41c45a80210162)) (q (w 0x255c17481a10796 0xe2421380010a7a 0x1d8416b835f02da 0x205c2d9403f8126) (w 0x5b401f812310aa 0x31e05780f4807f 0x1ab435285290d4d 0xfc26941258a7a)))) (q (q (q (w 0xc06485c105fe 0x2bc0788266807f 0x5b647185af03ce 0xfa063c0b1018d) (w 0x86a01fc0c9017a 0x4760f189dd023a 0x79e05880af0c59 0x17aa16bc58b0015)) (q (w 0x24c22942ff81b6 0x1a7c37684270cb6 0x170401f86e70dca 0x1a5c2948690807f) (w 0xc3e12886850d1e 0x4ec1c487b71305 0xc3c14482b7056a 0x24c128800f084e))) (q (q (w 0xfc2e080c90006 0xadc0cc8578861f 0x1b9437380930512 0xc18786ed0d12) (w 0x2f401f85c10192 0x9442da403f8192 0x1594531835e861f 0x29b4338876105b2)) (q (w 0xb6604982510d36 0x2a413e827b1031 0xb841b98327045e 0x15cc2c683cf0456) (w 0x1d843cd87850a3a 0x1c1c37c86790e06 0xcfc15f863d0dde 0x1924092885f0e62))))) (q (q (q (q (w 0x5b4008832f05b2 0x2254191830f04a2 0x170401f83a51076 0x4604980030192) (w 0x18f438383af0e05 0xb8409584a7094a 0x1d8432187850c92 0x217c287833f057e)) (q (w 0x9bc14682910902 0x20ec44a832304a2 0x1b12117c093074a 0x1b3453586c91266) (w 0x1c0a15fc6cf0d36 0x192409284b10346 0x43988573057e 0x8bc12880110a96))) (q (q (w 0x20ec44a8323061e 0xc2e0803f074a 0x2462008c0930192 0xad42158925128a) (w 0xcdc1178011056e 0x20ec44a8323061e 0x3242e0803f074a 0x15ec37640118006)) (q (w 0x1bac37383cf0dca 0x170400886e30126 0x14a43474011807e 0x1a5c34884b70d0a) (w 0x88c2c488f8824b 0x115c24a84910392 0x219c2d4845f0996 0x209a117c0930ce2)))) (q (q (q (w 0x18b40f3842b02ae 0x1214117816703ca 0x79e1d286cf14d6 0x25c1b9879b0b41) (w 0xc8c123845104d2 0x24c1d2816d10ea 0xba445e8490845f 0x24c3b0822f04de)) (q (w 0xb9c0e48856845f 0xc8c265845d06b6 0x1c2433f86490b52 0x24c3b083a5045e) (w 0x4943b081e70856 0x170401f80110006 0x244c35641e78192 0x55c078422f890a))) (q (q (w 0x10ac0628827048f 0xe940b381e50b66 0x79411781e683cb 0xfc00181250ec2) (w 0x5b20f2c0c90b82 0xa2415b842b122e 0x1704092883103ca 0xe9400880030192)) (q (w 0x117c044403f807e 0x12dc3728761158a 0xfc37685c10dce 0x4604980c90022) (w 0x256c0d384630a55 0x7e4233849f079e 0x107c1938a770d1a 0x1e1428e85730b1a)))))))) (q (q (q (q (q (q (q (w 0x19ac115885f0e62 0x12d4341868b0c42 0x24c34886970d2a 0x4962118010807f) (w 0xb843408417007d 0x107c008403f8ec2 0x53c08584e282db 0x61c0c4827d04f6)) (q (w 0x1e1428e8775064e 0x217c39885ab150a 0x1a440d1816d0d1a 0x11ec311802b0636) (w 0x1d84170803f02ce 0x188400883ed0192 0x1a5425a86830d16 0xc34080010d2e))) (q (q (w 0x1a32015c093024a 0x19ac2de88f104e6 0x3c18e831b083e 0x1a1400880c90ec2) (w 0xc34b8695096a 0x49401580930002 0x83c03e85f08057 0x1bec33d822b021e)) (q (w 0x168c06e85ca807f 0x132c01f81a312ae 0xfe04982510b52 0x1c3447a80570b1d) (w 0x16ac3ba803f0d9a 0x140201fc09304a2 0xe2401f410b8456 0xc8c0548372807f)))) (q (q (q (w 0xb441d083590aba 0x43c3d683b90592 0x1a8c355866d079e 0x189434d86990d4e) (w 0x16a43cd8563007e 0x9441f6843f10be 0x170420f80010126 0x24c0648011024a)) (q (w 0xad4407881e807f 0xa2418e80a9856e 0x4940158761007e 0x74201fc5c10192) (w 0x1d8423d8167018e 0xe2401f841f0a96 0x49401580110192 0xfe0ef88208057))) (q (q (w 0x1a440d18a850efd 0x12e421180010636 0x31e049866b0d02 0x145c00088f104e5) (w 0x12dc23882451236 0x16f434883c106fa 0x19ac063831d1046 0xc34286970d1a)) (q (w 0x1d8405e83890022 0xdca063c0930192 0x1e043cd81870fd6 0x114404984b310be) (w 0x242c24883590646 0x255c17482e50342 0x8bc00087610712 0x31c09287610636))))) (q (q (q (q (w 0x5b604980c90056 0x5a4200844f04cd 0xf044c1830102ea 0x208c03b88e5056e) (w 0x31c092816d0512 0x32405e83890022 0x3742de40bd8056 0x3241c4868112ae)) (q (w 0xba44b740c78006 0x209c42c80f0824b 0x49406385b3018a 0x1d8405e847b02ce) (w 0x4601580110192 0xae37d810f0cf5 0x2f637d81ad0cf5 0x452062c0dd0b8d))) (q (q (w 0x440648761063a 0x1a5425e86488023 0x1a3c34486810896 0x31e1c383f30646) (w 0x107434884bb0c91 0x4026830c8193 0x1a52092c0930b7a 0xc7409281e90192)) (q (w 0xdc42a78537018e 0xfcc347832305ea 0x24c3b983870d12 0xe2c0728680818f) (w 0x13f2064c0030022 0x1a4447884bb079e 0x16f40268695082e 0x108c00080030d0a)))) (q (q (q (w 0xd044ed40e58126 0x11b448484e7106e 0x107c346810f01ca 0x324211831d0002) (w 0x1a140088773018e 0x31e04980030cd6 0x142c107807d0bcd 0x420c89ed0966)) (q (w 0x3960498671083a 0x68c1b980c10559 0x109c1ab80010646 0xbcc29341258126) (w 0xdcc1b8809f013a 0x117c1a284550646 0xf3c08584890222 0x4941d286c50c36))) (q (q (w 0x217c29187270f36 0x39436484b30b52 0x29b4338877305c2 0x1b3430386c7077e) (w 0x1abc31586c10d36 0x24c00883870d86 0x27e04985a8813b 0x42072c5530d3d)) (q (w 0x192427941258f32 0xc8c1f780e50a66 0x49404e838706ae 0x1e447040e58022) (w 0x12cc1ad845d0a16 0x14cc04986490646 0x1c1a0b3c3a50456 0x5b6049861710d6)))))) (q (q (q (q (q (w 0xfbc0b681670aa5 0x39404e812501c2 0x17fc435867881c3 0xfbc04e80e10cea) (w 0x10ea04ec093024a 0x68c4f6810b0aee 0x19c436486c5079e 0x3861f7869b0d9a)) (q (w 0x684072c04d09f9 0x38a085c6a70b7e 0x496008838712ae 0x255c336810f0215) (w 0x1a8c35586a7079e 0xe1c00080e1024a 0x108c20f841707de 0xe2c0498011013a))) (q (q (w 0x24c421409d8022 0x42e04981ce81c3 0xadc41081bb14b5 0x147c14582b50f6e) (w 0x44063809d0516 0x20941fe84ae824b 0xa2c4fb82b51042 0x274092828b007e)) (q (w 0x139a01fc011018e 0x26bc555409d8276 0x11b40448772818f 0xdc201fc011007e) (w 0x22604982f50a6a 0x1d0a092c24b138d 0x15c201dc5b90076 0xe2c0d541678526)))) (q (q (q (w 0x1a420d0c01102db 0x1a5400784bb0f32 0xfc0d080110126 0x1d6c0b240038006) (w 0xc00881a1024e 0x107c1ff4165807e 0x78c4fb8159082e 0x440d0800302ca)) (q (w 0x4744d74003807e 0x3d401d828f0526 0x281419b89070246 0x277427340f588da) (w 0x241c07a83a502ce 0x3d42d380c881eb 0x4401f800308da 0x21ec2bf82de8007))) (q (q (w 0x1f3436640118006 0x26342868636807f 0x3d63f387608193 0x88448e808d01e1) (w 0x34604980d0811b 0xd4a08ec09306e5 0x24c1aa41238126 0x59e049835082cb)) (q (w 0xc320d0c09306ed 0x24c18541a78126 0x73e0498310835b 0x21c20e8c09310dd) (w 0x24c15341e58126 0x7a604984b283cf 0x16aa0fcc09310bd 0x24c00042738126))))) (q (q (q (q (w 0x9ee049857a8003 0x1d7213ec0930e71 0x24c43342a78126 0xafe04989d2855b) (w 0x285a168c0930c39 0x24c2bc42d98126 0x33e04980ce85bf 0x22aa173c0930ec9)) (q (w 0x24c3bf42f38126 0xc2e04989628603 0x2b12186c09308d5 0x24c158430f8126) (w 0xc4604983648563 0xf5a007c093001d 0x24c1da43278126 0x24e04985a2866f))) (q (q (w 0x4216bc9c505ad 0x2fc1ba40118ff6 0x1c842618554817f 0x2fe05f861513ea) (w 0x1c4a023c243008d 0x2fc35484b90f32 0x178c06c85be817f 0x18fc2388a74867f)) (q (w 0xb4605082d0868b 0x208c43b84170a5d 0xbbc3fd40bf817e 0xbbe05f843f05c6) (w 0x1afc3608329078d 0xbd41c786d686a3 0x1b8c1ca86d086a7 0x29bc25b864c86ab)))) (q (q (q (w 0xd66122824306af 0x7a1afc04b0729 0xe0c395401f8036 0x3d61c280f486cb) (w 0xdc611d89770929 0x6121b9c8f907d5 0x137c0f4412f825e 0x28642e8437781a2)) (q (w 0x7e21bac3750be6 0xf43fa438f8f0a 0xe862ab869e807b 0xc0a035c1e100d5) (w 0x2dc1b080b700de 0xd8619480e0816f 0x180a1d7c3290341 0x150447943b58b3e))) (q (q (w 0xefe06b86128773 0x8bc05f843f0501 0x8be117843d0a7a 0xf921e0c4190021) (w 0x7542c143c7924e 0x198411443cb821e 0xf5e06d86a68453 0x472117c16d045d)) (q (w 0xca40b243ed8652 0x11e4493849487df 0xffe198857287e7 0x1b3a200c47d0d35) (w 0x1f844f5444b896e 0x11462a38164889f 0x11da1c7c38f0945 0x11040934453845e))))))) (q (q (q (q (q (q (w 0x1b5c1b08704824f 0xd4c0d343918722 0x112622481f886a7 0xca432444558652) (w 0x119e02b80d088c7 0x684068830902c9 0xc261448a008343 0x1822235c53704e5)) (q (w 0x11c62f480d31432 0x289223dc28904d5 0x8044c5447188e2 0x12062b6827288fb) (w 0xe3e20184b7071d 0x1d40f6448588be 0x5d449e83c68923 0x40c51c449f82d2))) (q (q (w 0x1296198858c8947 0x249c3de840f0e3d 0x1cc19c440f895e 0x9ca19cc34706f6) (w 0x2b54478437b8eea 0x1db2253c1890316 0x12c615b82b50276 0x13a2156c4610559)) (q (w 0x12ce2f882510716 0x2a5c1ac880914dd 0xe2c1d3822f0f76 0xe9e2f884b303b2) (w 0x872259c82d045d 0x45c4d88a6f0402 0x12f606b86a68973 0x12e41488613050e)))) (q (q (q (w 0x130e1df86a68973 0xd3e25c811f069d 0x12e605780b10ab1 0xd3e08f834f03b2) (w 0x1a9a0c6c18d1399 0x254c12844d381ba 0x76c0f08919001e 0x241226fc34f111a)) (q (w 0x138e491809f0b0a 0x8842f884df07ad 0x8f41eb434f869e 0xf5a26fca6f0be2) (w 0x137e2f884df0472 0x13a62f8823f07ad 0x99c27482870495 0xd3c10a84df02a2))) (q (q (w 0x29ba26fc21b0497 0x184c25e82850f1a 0x137c08b811f0972 0x94225cc24b04da) (w 0x130a26fc00f0516 0x27c2c28905052a 0x109c26f822f0846 0x12e625c81e30392)) (q (w 0x184c0cb89190979 0x9ac13388e3006e 0x245c11784e2897b 0x12f445d801b032e) (w 0x76c10c84270846 0x12e413387430392 0x20f225cc34f00d6 0x2b40908659074a))))) (q (q (q (q (w 0x17c2090c15702b2 0x118c37343d787ae 0x283412886d909bf 0x9741318413011e) (w 0x1b240f081db1176 0x1c2c21481930436 0x5440ab87030242 0x92c1a784b902b2)) (q (w 0x6341028a6e811f 0x156410d8117092a 0x23c41a834f1176 0x9740cb41218496) (w 0x76c4d889191372 0x14010801b0436 0x92c1a788350242 0x7e200dc3d7011e))) (q (q (w 0x2b42db4121845e 0x253c26940ad8496 0x4f40cb80590b9e 0x6c0ab80ad0926) (w 0x130a056c24b011e 0x2b44d889c3106a 0x86c00d815704be 0x2425e40ad8496)) (q (w 0x76c00d80ad02ae 0xefa056c24b0436 0x6c0ab826d0162 0x1a9c056834f0432) (w 0x12544258a6e827b 0x2b408b813d106a 0x92c047801b02ae 0x23e24083f88037)))) (q (q (q (w 0x2b630880d70d49 0x4f6083837b0311 0x56637380ab0d21 0x6120c4c2490565) (w 0x8c42e9418d8346 0x3bc15c41938b62 0xada125c23f0882 0xd3e1c3895711da)) (q (w 0x11fa1bdc057039d 0xefe24b83eb058a 0x1afa1f5c9d512cd 0x1b2c36386c507aa) (w 0x68c3f943d58d82 0x120610a82b888ff 0x3be24080ef0881 0x100c35280db0bdd))) (q (q (w 0xffe11783fe8903 0xfba21ac22f0869 0x120421a43ef859a 0x3bc1eb43ff87fe) (w 0x17dc06d86ac886b 0xf34077843507fe 0x1a721ffc215092e 0xf843b943a18742)) (q (w 0xa540d54435945a 0xbec1be82c68903 0x78c1ff843505f7 0x15410a80230432) (w 0xb1c1c481aa8047 0xefc1f4c3e907ff 0x85420f82fb092e 0x125a011c0ef0046)))))) (q (q (q (q (q (w 0x8e0118215087a 0x54c16b83eb0355 0x296424b83e70c86 0x8c10a841d03b6) (w 0x3be15886c08047 0xb5e10a82b502d9 0xfa41df83e107fd 0xad401182d7092e)) (q (w 0x56c01e4023842a 0x54e0a9817a807b 0x78c01185b70929 0xa2c2404023842a) (w 0x8560df82b882f7 0x1fb20d9c1b30001 0xae209bc1370f7a 0x45c4d842d78372))) (q (q (w 0xbee10f821d106a 0x1b24367838f0d8d 0xacc13784230852 0x7fc32181b112f6) (w 0x87424a811708be 0xefe007823f043e 0x108c36384850929 0x25ec15986cf04de)) (q (w 0x1b24007823f0362 0x8140c8895c87cf 0x8fc08b849513d6 0x24620c8c3e7001e) (w 0x3c4b4806d06e2 0x3c11f81910572 0xae20c8c429077e 0x3c11f842510ba)))) (q (q (q (w 0x5c44da43718042 0x2aea1dfc9710572 0x110415c8aa502e2 0x3c4b4823f12e2) (w 0xfa6236864e87cf 0xf9c1f5c0771185 0xdc6007823f06e2 0x4d41f3c1710c85)) (q (w 0x87c22081fd0572 0xdc4007823f043a 0x25c40fe83e6826b 0xdc611f84410572) (w 0x3c0c8823f07d5 0x27ac10285a687cf 0x110415c897102e2 0x8fc0c8813507ce))) (q (q (w 0xefc2204135801e 0x1b2425b86cf0fc2 0x10940194191847e 0x64411f82d70572) (w 0x8fc4b4821d0042 0x12ec4cb4021826a 0x1f840b9803394de 0x820c8c25112e2)) (q (w 0x8609a819106e2 0x9421b8c44b0d91 0x4d403b844d0ee2 0x268425d8ae8877f) (w 0x230a1f3c021026a 0xf9c11f83bf0042 0xffe23c8a7a87d7 0x10a411f897b13d6))))) (q (q (q (q (w 0xf9c1df83eb0846 0xdc421488c287d7 0xefc1f3823f07d6 0xad2010c1350042) (w 0x193209ac2391476 0xf9e4cb83bf896a 0x113a1f5c41b0041 0xfac010875b0f42)) (q (w 0x10f625a86cc886b 0x6fc4f5444b801e 0x1d6c22082b9078a 0x10d4367844b047e) (w 0x26d2010c3eb0042 0x86c08b811f0f62 0x8fc41a82fb0046 0x3c214844c85f7))) (q (q (w 0x49a17dc02105f6 0xa2c11e80331252 0x3c1288191152a 0x3c128828b056a) (w 0x87a093c2fb0042 0x92c093421f8046 0x92c01041278042 0xa141df8af4847b)) (q (w 0x202125c3e70872 0x1d6c463824b0fc2 0x8f40938021001e 0x7600e8aae8043) (w 0x206035816b1241 0x49e413816b026d 0x1bc0408a091079 0x16e2035c00900d6)))) (q (q (q (w 0x78c10e8221024e 0x204c1e482068103 0x1ac1108081080a 0x1a6a035c1e3000a) (w 0x36c2ed412789ca 0x40c49541378c4e 0x86e10f821a840f 0xed210fc11b0482)) (q (w 0x64411740e381c6 0x8861ac822e8323 0x6aa11ec2ef045d 0x12d43ff40fd81fa) (w 0xbee162857e85df 0x103a05bc009016d 0x5c424f43598206 0x92e125822e876b))) (q (q (w 0x24a187c4b7061d 0x239401e40938976 0x8861108250807b 0xab2193c22f064d) (w 0x8ec51b42ad896a 0xb7611782dc877f 0xa2c134833908b1 0x2e605c83968673)) (q (w 0x6be26a84ff035d 0xadc11c81bf07cd 0x9421cbc251056a 0xf1600783830b0e) (w 0xf262e984bb0b9d 0xfae37584b50dd9 0x103e2ea84b50ba5 0xf2221ac35306a9))))))))) (q (q (q (q (q (q (q (q (w 0x10740c844398622 0x15c02580010872 0x1a5a010c00f0042 0x185a21cc695096a) (w 0xfac0508399096a 0x4d40cc813c8733 0x843ac82a10572 0x2bb209ec9cb0622)) (q (w 0x4f4225c2b50472 0x112a09ec9cb0eb6 0x4f456d89cb0eb6 0x34209ec9cb0eb6) (w 0x87403c8107099e 0x66411c8021026a 0xf9c0fe8311101a 0x92c21c8399072e))) (q (q (w 0xf1409e89cb0eb6 0x156c06f89e28043 0x843f081358ad2 0x864e5831f0eb6) (w 0x4f62b480d913c5 0x1d6c01080f3063e 0x35430540219396 0x185c25d861281e7)) (q (w 0xf24125c0d50473 0x3c1c58250872f 0x12ec34a43998042 0xe641cb43c58d22) (w 0x3e00780210322 0x3a010c1170001 0x12dc309407f80fe 0x81424a41178c32)))) (q (q (q (w 0xae40b8807f0323 0x1dc0078441047e 0x11ac1ca400f801e 0x816235843480ff) (w 0x8fe36080ab0d09 0x1bb21cac21f0fd9 0x8ac386439792ea 0x20821ccc67b0d4e)) (q (w 0x15bc0d34441853e 0x113e02b86c88897 0x9c4300827f0d2d 0x9fe19d837e84e3) (w 0x59219dca8f0d91 0x11bc163437f8a8a 0x3260ea80c8858f 0xc2a23cc3170021))) (q (q (w 0xf22240c04d034a 0x40c07e44858092 0x69a24bc38b01fe 0xb344dd449f85ea) (w 0x5cc3d083c88973 0x130e4f78ab6897b 0x133e2e680d50c21 0x134e14e8497056d)) (q (w 0x22120a0c46d0281 0x135637186eb059a 0x253c271c1c10699 0x11ce23985ec89cb) (w 0x13a62ef80d30bfd 0x17d2220c00f0881 0x31434f44f381b6 0x31e0a080c6818b))))) (q (q (q (q (w 0x1ba426a89f30dc9 0x115436544d58da2 0x2b6222ac6bf0d82 0xa4c2088155007a) (w 0x125c0a9403d8706 0x9ac05d8293006a 0xa4c21589e502a2 0x1dc401e83830716)) (q (w 0x9ac41f80ba806b 0x1b4425c86e28177 0x13520a9c6eb0dca 0x27c3cd85630722) (w 0x8641ad84950242 0x10ac00d8197133e 0xdc04b8267045e 0x20fc19e80bb04d6))) (q (q (w 0x12a40ba816f070e 0xe0c01e8771006a 0x49c00782930716 0x6e3b8838b001e) (w 0x1d4c0e4845f08a9 0xd8404b826b04d2 0x1b2c3b987e70d7e 0xd61c182930d82)) (q (w 0xca41b088cb0891 0x117c007822f0526 0x13b436b403788e2 0x25c1b0800f045e) (w 0xa4c01b875304d6 0x1dc401e801b006a 0xd61ba800f045e 0x126401a82ff0ea9)))) (q (q (q (w 0x6c417800f0706 0x49200dc7990706 0x1ac0b780f1127a 0xa4c00d87430076) (w 0x3c301401b801e 0xd611882370bfe 0xde16981110779 0x12c201ac0350bad)) (q (w 0xee134826b03be 0x1a3201ec2431285 0x19e205dc68f073a 0x14e40e74111927e) (w 0x4961c281aa8243 0x29a20b7c3cf111d 0xa143cb4219850a 0x190c04e895e846f))) (q (q (w 0x2762368339046e 0x1b4a149c5ad067d 0xeac37086f3088a 0x29142ea42ff8762) (w 0x38a19cc5c70ba6 0x219ec00f1202 0xc6419e433f8852 0x1cc0378080867b)) (q (w 0x1be0f1883d1436 0x20611982350625 0x180c00782270bfd 0x1834300827104ee) (w 0x1192113c4990bf2 0x26f41ed83d903e6 0x102c23084bb0912 0x89c126828283e7)))))) (q (q (q (q (q (w 0x14640f9808103ee 0x102c204852b0586 0xafc15685990b0a 0x17e43068331013e) (w 0x118418784bb0c0a 0x12ec01a848a8103 0x185c25d84a508c2 0x7ce1b585d6806b)) (q (w 0x7cc04083690bad 0x12ec01a83310b1a 0x1d0402840358c2e 0x412028c14b0e8a) (w 0x3dc270804f09f2 0x1440ce819f098e 0x21ea028c14b11a6 0xa6c006408185d6))) (q (q (w 0xa543a14105852e 0x7ce43684b0833f 0x2302113c289056d 0x8c4107423384de) (w 0x54400d8206846b 0xcac04381a084e3 0x6862128320810f 0x9de121847d0569)) (q (w 0x2072c1a501c9 0x11841c74283884e 0xc5c18d8010852b 0x27c43fd42ad8832) (w 0xbae50c81aa8587 0xc4e2f180dd0b62 0x17b2195c39d0669 0x10ec2f783cf083e)))) (q (q (q (w 0x39219ac4bb05be 0x179c2ee810f079e 0x107c21084230bda 0x12ec189800f0bbe) (w 0x213a072c2ad0be2 0xb7c1b4c5f70716 0xab42f881a50bde 0xda21b5c5f501ca)) (q (w 0x109c2f683cf04f6 0xab42f8836b0002 0x3962fa80e50bde 0x15cc15f85fb0669) (w 0xc2fb833106ea 0xc7418c87fb0ee6 0xc4c15685f10976 0x9ec07285b084f7))) (q (q (w 0xfcc54840e58bea 0xa2c0f9807709a6 0x289c530826a84f7 0xb543f7809114be) (w 0x3c001893d0282 0xc4a048c3830516 0xa0a0c0e504f6 0x2a2c4f1427b8586)) (q (w 0x9ec32882fd0486 0xc4c15680770166 0xc82072c14101ca 0xc320a0c2fd06ca) (w 0x17dc25b82790142 0x1fec3b985d70bd6 0xdd40a0831d1432 0xc4c00785df04f6))))) (q (q (q (q (w 0xab42f880e50bc2 0x682059c2ad0166 0x68615683150632 0x1dcc2f580c90bed) (w 0xb141c485d70ff6 0x1784189800f0bbe 0xb0e05985f501ca 0xba43a78a1d1459)) (q (w 0xb0c4ab832105ca 0xdd40ea81e90a16 0x17d425d80e50bc2 0xc4c00785df0166) (w 0x9ec15685f10342 0xcb42eb41a18342 0x17ac3b082750bee 0x1f9418a876f0ee2))) (q (q (w 0x17840f484d104f6 0x2cc2fa84bb01ca 0x175a13ac2ad0be2 0x1d842fb85eb0192) (w 0x177c18a87710fca 0x17d407285e1001e 0xc4c13a83750166 0xe0c2ba85f68193)) (q (w 0x44040872b0646 0x16142f0837503aa 0x177c0728275013e 0x2cc2fa84bb001e) (w 0xc4c15685f10342 0x5fc12a40818192 0x33a059c1d511ee 0x74c02840c98296)))) (q (q (q (w 0x1e042b681d50396 0x1460f482730192 0x251a064c1f7098d 0x6c4548823708ea) (w 0xa2c4a981bb036a 0x6d44a48a90819f 0x5fe14582b70376 0x33c0bf8151040d)) (q (w 0xed441040cf801e 0xa2c00782b5056e 0xff404e417f8206 0x11b449e89511212) (w 0xb8c0bf828b001e 0x3c25883e4813b 0xa2c178828b013a 0x2740f98266813b))) (q (q (w 0x3c054409d8516 0x2a604e80cf0516 0x2a415a83591041 0x274067828b001e) (w 0x249c1fd89508153 0xad44108203095e 0xa2c00780a911aa 0x19ea04ec09d02fe)) (q (w 0x1baa054c5f10106 0x59419485eb06ce 0xe2c30840cf8246 0x1732091c0d10132) (w 0x15c02486c70632 0xd0c27383748343 0x1f1c08784831572 0x28c0c180d109ae))))))) (q (q (q (q (q (q (w 0x3a40a28109098e 0x1adc3778149021a 0x412683dd0296 0x2fa0e5c22f001e) (w 0x12dc24e8a81088e 0x1d8c3e382570396 0x28c1cf80d109ae 0x3a426484c70abe)) (q (w 0x4340848183028a 0x1adc3778149021e 0x412683dd0296 0x11c20a2c22f001e) (w 0x9e423c87910106 0x28fc308894d0142 0x10642f786f9021e 0x29cc0ea85870dca))) (q (q (w 0x19e424182e3017e 0x60e381822f001e 0x1f4425a87991571 0x1c0c0be868f0306) (w 0x7de1c5859a8397 0x231c2ca897f1285 0x1c2425a870713ea 0x8bc38181cb03ee)) (q (w 0xf9404887728397 0xa2c04e838b0946 0x8940a24091801e 0x28f425341458446) (w 0x1bbc00786790292 0x50c048868f0d6e 0x1c24216845b045e 0x8320a4c1cb096e)))) (q (q (q (w 0x1dd40a48211028a 0x48c26c84db0996 0x19e40be81a100fa 0x1c24048868f001e) (w 0x72c216845b096e 0x2462f7822f0286 0x52c2f0838b00f5 0x5fc548407b8122)) (q (w 0xadc1e381df0276 0x1ec14589f7056a 0x1ee0a1822f001e 0x45a091c94b045d) (w 0x12dc0ee414581be 0x17c406f85ce8293 0x10f436741498292 0x5fc026808882ff))) (q (q (w 0xfac41d83750652 0xc7c2c38823081e 0x8bc4fa8419074a 0x48c1f34089862e) (w 0x29220d0c22f118e 0xe740878083099a 0x90c30f867313c6 0x72e117800f0446)) (q (w 0x231c0e58651045d 0x72e05f843f045e 0x10640e5803d13d5 0x2440a180890342) (w 0xc5c11788c700f6 0x11c418d83c08113 0xd5a044c3170112 0xf940d0c077050e))))) (q (q (q (q (w 0x944117800f0246 0x175425b85ce8247 0x19fc25b867a8397 0x48a0eec22f001e) (w 0x2bac0e541238286 0x289c03b83571516 0xf7a0fbc22f04a2 0x2a2c0e581f7096e)) (q (w 0x48c513807706ae 0x1ec117808904a2 0x292418b86848113 0x159a091c5070e6e) (w 0x9401b82d30032 0x16743e285bd008a 0x88c112822d03ae 0x20c091820f0422))) (q (q (w 0x52c341868b045e 0x10e405f85e1021e 0x11c200cc14b0d1a 0x106405d8019055a) (w 0x10e425b8691017e 0x1ec04483dd1572 0x2440a5822f001e 0x1bc425b86f68033)) (q (w 0x149403e80e4804b 0x19ec25d867c806f 0x17d2022c22f001e 0x223a03dc5f7096a) (w 0x19ca044c7410e46 0x7ec4c084190b22 0x72400c800f0446 0x8bc0df81c30332)))) (q (q (q (w 0x19fc25a867c8123 0x8bc04882b48177 0x39625b85f68123 0x48e08b80d303b2) (w 0x11c40fbc07d0101 0x13dc2658897041a 0x72c103c049030e 0xad41118221037a)) (q (w 0x640ee81990392 0x7aa112c091045e 0x8bc00783e910da 0x5e412584bc845b) (w 0x4ec03880690066 0x8b415a87c103f6 0x894048822f001e 0x1c6007882080d3))) (q (q (w 0x12442d24179845e 0x193c0ff817907d2 0x8bc0078069013a 0x8ba034c2250122) (w 0x1a60348091856e 0x1bea0bcc37d0ec1 0x45a0fdc701096e 0x14c40a4894f020a)) (q (w 0x416128822f001e 0x94411789d906ad 0x2402f802883ff 0x5dc2988105000a) (w 0x3c0ff80ff050e 0x10940fe817d045e 0x41602481ca8053 0x5de14382210571)))))) (q (q (q (q (q (w 0x7f4117800f03d6 0x5de0bb822e83ff 0x14c403a84eb0edd 0xe9421581ff02ee) (w 0x8bc00782510052 0xd72014c06902fa 0x1a41178029053e 0xa7c27186428053)) (q (w 0xa40b8822f03fa 0x5e43b5417780d2 0x45a0bcc1fd045e 0x7040bc82890292) (w 0x5c40bb825106ae 0x7f41178029055e 0x27d4576402980d2 0x10fc0f58289050e))) (q (q (w 0x7f4117800f017e 0x2520a4c02900d2 0xe94007853100ea 0x2ea03ac22f0832) (w 0x11ca04ac22f001e 0x5fc02b80370a0a 0x8bc04a800f0836 0x6403a80bb8512)) (q (w 0x8bc20c80690392 0x7aa03ac1490052 0x52420c80750176 0x72400c822f001e) (w 0x1d6014806903fa 0x1d4014829f07e1 0x23da014c069045e 0x1dd426587410a7e)))) (q (q (q (w 0x75412a85130a22 0xdd2034c10f045e 0x2540348075924a 0xecc1d280290032) (w 0x52620d86708177 0x161c2ff86750b26 0x60c034867f1036 0x3c05d80bf048a)) (q (w 0x8bc137842d0032 0xa6c06f86008177 0x16f42f082451236 0x8bc10080bb0872) (w 0x4d205dc22f0572 0xa141438289048a 0x4d611780bb0572 0x13dc2658037041d))) (q (q (w 0x106c0bf804d0316 0x4d404a840f021e 0x3c05d82b90446 0x1bfa01bc019045e) (w 0x106405dc701096a 0x27d420c8672826b 0x8bc1438285026a 0x5e6406822e82ef)) (q (w 0x106c362804d093d 0x1b8c12a85130a6e 0x19dc37c858703aa 0x2fc20c85cb0d1a) (w 0x9bc00c822f001e 0xdc09a803702ee 0x183a01bc091063e 0x90c15a829701aa))))) (q (q (q (q (w 0xdc0df81c30ce6 0x99409ac22f0832 0xdc0e2800f0832 0x3542ff4177845e) (w 0x260412182b5052e 0x7141328177021e 0x8bc0078419006e 0x19d417a814882ef)) (q (w 0x19e4088858707f2 0x44605f822f001e 0x25fc0c189430d1d 0x18d20a4c22f0b2a) (w 0x8f401e89eb133a 0x9dc1174183845e 0x246c24d83ca83d7 0x106c0c181eb0c9a))) (q (q (w 0xe7404483f5079a 0x61427a87df017e 0x22409a85ca8113 0x13d43ef81110292) (w 0x10b420c8177030a 0x7140cc81bf0386 0x22600c822f006e 0x2fe38484b50e0d)) (q (w 0xb341ba800308e1 0xbd44ce81cf073a 0x11741ba411186da 0x4442c383ea826b) (w 0x14e420d817f009a 0x1d0427a84fb0fbe 0x25400c81990176 0x8bc01b81c5081e)))) (q (q (q (w 0x1e6420c8089017e 0x22622583f6806f 0xe740c5856b07e9 0x3c0c44095821e) (w 0x1f44f140bb845e 0x2fe02b809905ce 0x3f2088c20913ed 0x8bc15a813b0406)) (q (w 0xe2c04880370c9e 0x52611082b481fb 0x17820bbc037045e 0x36408480310f86) (w 0x149410389fb01a2 0x132c01b802503ba 0x61c27d878709ee 0x8bc00784710032))) (q (q (w 0x1c2425b870282ff 0xaec167817e8307 0x9ec28d82a708e2 0xd2c140876f06e2) (w 0x57c29c8251091e 0xad411181bd0396 0xa40bb816904ce 0x640cc818709f6)) (q (w 0x5fe117803701fa 0x83c10681090f85 0x1c5c0a04185859e 0x20c0c2414184a2) (w 0xe5c164814108e2 0x12dc28d85f70d2e 0x940ee82bd074e 0x69c17c8307006e)))))))) (q (q (q (q (q (q (w 0x1a420a0c0370306 0x23a447b8095085e 0x7ec22b810f06ea 0x5041b88425074a) (w 0x99c15a822302fe 0x5dc0af8169037a 0x13ec26585630a72 0x640cc818709ee)) (q (w 0x60c11781dd0052 0x8bc15b803701fa 0x3f61448144812b 0x5062f881cb045e) (w 0x1a440ea81d31151 0x43c08680e70282 0x5de17c86b903ba 0x5dc12a80fd0d21))) (q (q (w 0x6411783f707ea 0x72c1b8818304de 0xdc2f887df0ec6 0x50601b814081fb) (w 0x75427080310a99 0x96412a84c70f86 0x101c0a0869111fe 0x6435c870f01fa)) (q (w 0x60c012809504de 0x1094086810901ce 0xdc0ee810f03f6 0x952018c7df0ec6) (w 0x1d5c0a240fd8f86 0xa820a0c22f054a 0x3f40af880f070a 0xbe41cb8141049a)))) (q (q (q (w 0x69435e85f7054e 0x8bc3b18031096e 0x254137801902fa 0x4340848183004a) (w 0x43c0fd842506e2 0x9601b81cb03ba 0x13d40c381a5074d 0xdc00c81cb004a)) (q (w 0x88442d8356804b 0xc61178287050a 0x1fec17a83a9072d 0x1e1429c83e1034e) (w 0xd5c27a84fb08fa 0x6640b881c1030e 0x94404a826f0032 0x8bc21283710306))) (q (q (w 0x12dc3734109806e 0x60c17a83970283 0x13440598690828b 0x22429d84330a16) (w 0xdd40a281a7054e 0xe041a5834708b2 0x42415c822312ae 0x10941b880250062)) (q (w 0x64117810f03f6 0x77404a826f0052 0x4d2012c0370306 0x226191839b0886) (w 0x3c054808301c9 0x1942054c1dd045e 0xdf41178495058e 0x774128820f0446))))) (q (q (q (q (w 0xd6c3a787f68167 0x2cc03c80a908e2 0x940c584f70996 0x8ba012c0370032) (w 0xb2428d40b393b2 0x144c0838537145a 0xdd40ea82550f9e 0x187c2ca89eb0f26)) (q (w 0x1094059891b14f2 0x9bc0148019001e 0x9414c829d0516 0x1f3a059c22f012a) (w 0x165433981d5021e 0xaa072c91b0c3e 0x62c0c38265034a 0x91425584928213))) (q (q (w 0xe943c9837501ca 0x9bc014800f0166 0x9414c829d0516 0xf0a059c22f012a) (w 0x1e4c1ba80e5048a 0x9bc014800f074a 0x9414c829d0516 0x396059822f012a)) (q (w 0x156c30f80bf13d5 0x39421283e31236 0x9bc00c800f0166 0xa6414e829f0516) (w 0x2ce1178095004a 0x28405fc38308d1 0x69c17a80be81cb 0x43c2778425089a)))) (q (q (q (w 0x144c3ba85370316 0xf1411c80e504b2 0xa7c059804508b6 0x25413780250516) (w 0x9601b8019045e 0x13bc19180690269 0x1544212811d074a 0x96417a8515089a)) (q (w 0xe0c23480a105a2 0x1140148019078a 0x9441c5823908b6 0x3fc05d4019806e) (w 0xa2c4d181110206 0x6f42424045845e 0x8bc08180ff0176 0x11400c826f004a))) (q (q (w 0xdc128817d0052 0x8bc089803280d3 0x8bc0e08484812b 0x1a44a88095056e) (w 0x944022801904de 0xdc014817d045e 0x1dc40e54019804a 0x704014c90b0092)) (q (w 0xae41178025006e 0x11600c822f048a 0xffc02b877113d5 0x640128037045e) (w 0x64415a4069808a 0x8bc034822106ae 0x660228019006e 0x41402b831906e1)))))) (q (q (q (q (q (w 0x8bc0b98028808b 0x9401b8019008a 0x4ec24b81c68033 0xa7414c8032804b) (w 0xa6c0914029845e 0x20344a782b706ae 0x522019c251045e 0xc611781bd0062)) (q (w 0xde110880906ad 0x11634884b70d2d 0xee2034c1410dd9 0xad413780ab1192) (w 0x1fd204ac1dd045e 0xbb40a182b702ea 0x1f741d7825b04de 0x2ac0ea843f045e))) (q (q (w 0x142428185510ec6 0x2541118221041a 0x2a40ee801903aa 0x107c18581fa812b) (w 0x72c15b804d0332 0x6411787bb0536 0x37c0e540a183ba 0x59205dc1170167)) (q (w 0x1cdc2a38a490112 0x1e4428385090392 0x7ec08782cd041e 0x6f415b826f083e) (w 0x88405580a10176 0x2a40ee822f0446 0x64034842106e2 0x286513822e8113)))) (q (q (q (w 0x12cc050807706ad 0x8bc04a83750112 0x9ec206408980d2 0x107c21082fb0022) (w 0xb341bf83ba812b 0x2ec21083708177 0x2ee0ee8019079a 0x15242858a51041d)) (q (w 0x10841b882cd02ca 0x6404a84710176 0x2a40fd81dd021e 0x25423883750652) (w 0x7cc1e340bb8032 0x2fe117800f056a 0xa2414282871495 0x8bc05d89d9017e))) (q (q (w 0x684117406980d2 0x141c08787768177 0x13420f820d03f6 0x88c13381cb0392) (w 0xad40f981990062 0x10841b880bb056e 0x22402280690142 0x77404a84710152)) (q (w 0x31a018c019045e 0x8bc23680a10682 0x2c3f68ad8808b 0x203c00c804500ee) (w 0x8bc0be8031147a 0x114256834e808b 0x116018817d045e 0xa744168025056d))))) (q (q (q (q (w 0xc451e817d008a 0xc740594025845e 0xe0c1c287fb022e 0x9600c8417004a) (w 0x179a018c4170031 0x1dc42f685b10902 0x17c43d1841f147a 0x177c04084710062)) (q (w 0x64117800f004a 0x71406c840e804b 0x1ec117880d04a2 0x34c11c4045804a) (w 0x1a625d85f0809b 0x5f408183871305 0x2082022c04502f2 0x3c01280450052))) (q (q (w 0xf9a018c031045e 0x11412480310966 0xc6012822f001e 0x9400c841704a1) (w 0x1a603485f4808b 0x4040268441045d 0x1a402280250062 0x6600c8025082e)) (q (w 0xe2c02640258622 0x404881bb00d2 0xc12018c22f0032 0x128c09e404583ee) (w 0xb8c0dc81b11372 0x8bc00c80010062 0x2018c22f056e 0xc400c804d8846)))) (q (q (w 0x10a41be83208063 0x6d40dc82af0052 0xc400c80010376 0x1740cb4029845e) (w 0x26cc0058007147a 0x6400084290fda 0xc414c829d0052 0xa44a7400b845e)) (q (w 0xf22005c22f0016 0xe1c034895701be 0xc414f841d0472 0x8bc00c80010016) (w 0x17 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,133605294268622),(3,98967590600839),(5,2072705),(6,98967590600851),(7,1581239),(8,126458267287752),(12,1056815),(13,139100771770541),(14,1094477526070321287),(15,14429577351),(16,100616656707630),(17,1121499123834839191),(18,1974401),(21,8855473083357954695207),(25,138554572669057),(26,9150287690829002579996),(27,76171181942166315949334657),(29,1094480824941109402),(30,136902151200949),(31,9298276038911934242894),(34,450583),(35,136903493427381),(38,1925166),(39,14942159963120948363279),(40,21270183513565901759080624585122897954),(42,842273747645841542),(51,1053959968669909081),(53,133603213631635),(55,8966135553199758074039),(56,136352395395252),(58,9298276030114432434290),(59,16711688361),(63,576517382991372302),(64,1761304),(67,856757880895007686586643202067),(70,64986515114354248252702858),(71,576519582752784426),(73,66528037625904),(78,139102583791803),(79,3440768),(81,14351864159359312551942),(86,128655746629738),(91,66196289524733063027941523),(92,986391134678147211),(94,594280738806801738289658585130),(98,119859653509210),(100,117269494126184688160931874),(103,103372308143959300899389462),(104,157231907782670),(112,70374851756058),(113,12886179984),(119,6937153602761000305435512970862614),(120,94018043199622),(121,119857237147665),(122,133056410869917),(123,14905419600110310195234),(124,92918531571846),(125,95117554827398),(126,427411269541433626037819477481425268195334),(132,747788327763868571996120236046),(133,183623744012335),(138,14630912090),(139,1135039057962737692),(140,788223404620783751),(144,1932087675817869326),(146,1794240),(147,113262583840846),(148,55919534564749182701256838),(151,11142090152090762821673),(153,12483428410),(155,105562915291270),(156,623997044361407791257462661287),(167,10994736881380184383498),(169,59487983428382150590640564383324520527),(172,1080983769819512859),(174,1053937981860438154),(178,1540278906820018198),(179,1540279456911474710),(182,2072768),(183,886401642377635721902182293551),(189,16980091067),(192,1035945570160394329),(198,11142342363015744405542),(201,1116971876250738704),(207,9335146978823103660189),(211,183623744045070),(212,93696068076206599713513494),(213,1573020),(214,183623744045126),(215,2271877482961575959455378239143952),(217,97318390079534),(229,1135039057157431312),(232,576491542320398358),(236,16107405424),(242,4722911466257004249113),(243,37783396497502685851615297),(244,3539072),(246,1089971177462849682),(247,9298194954321929101383),(249,136902151209131),(250,8855473062466562695215),(252,3408000),(258,70730646931632088215576590),(266,132504104665261),(268,1094480824873951386),(269,1121499123901980838),(271,1121499123834757255),(275,106115422879901),(276,136352328237113),(279,1572993),(281,12952510521),(282,11437526291493953937430),(283,1094480824873951402),(287,981897980947316763),(291,842269349062525062),(295,136902151102633),(306,8486322008206566809616),(312,1139543759182487725),(313,3473536),(318,4722884455657577693222),(319,8929210537655118545042),(321,1892398),(329,1573008),(330,4612231017211802509372),(344,846820508149126327687409426454),(351,68727597850684),(357,2028466291749552967052931537059858),(363,106115221545105),(364,563012083009732650),(365,927808049665204302),(366,69520835551190734189486122),(367,68727060914224),(373,1573009),(375,113643639274792352479641625),(377,576487143736950822),(379,623996742166607659126263726214),(381,126458267345102),(383,1666464917665529957),(384,4722830383871055749134),(385,8634062630277010899082),(388,869297544165040273),(390,4722884429816101527578),(391,68727262290027),(392,1974318),(403,73148646198845033249505318),(405,896306371617738378730550288463),(407,76171477315281164759916679),(408,3383424),(411,846824135369716858559388114966),(412,7505115550092362133623752429551632),(413,8855473096552094556231),(414,1695927),(415,1695790),(418,616567590146571189319584022696),(420,133605831123122),(422,1278096),(424,104580127140965141401460814),(425,100953940049993600305061902),(426,100953792421997815033094158),(431,1504258906229694481),(432,576523980329639962),(441,8855486620552029077654),(442,1982578),(443,70370489188366),(444,113262583742542),(445,1504245711217672239),(455,563013732679901244),(457,104581381609640746623664154),(458,75262532177551932897190023),(459,9298212975317508284491),(460,9150666030035837517881),(464,846816881224440323224990384150),(465,253),(466,15705358563),(471,12765664862997775466522),(475,13825704014),(479,139104932520117),(483,8929070911222122463402),(488,203417369329699),(490,7505090787060779112545627602010162),(491,16107700336),(498,8929070911221921120426),(502,1558308699096408090),(503,103367400792108542871592982),(512,13825998926),(514,133605830647955),(521,626472622208523650349258932396),(522,96718788444595699669467183),(536,16644276344),(538,100953940049995807582707726),(539,1134986279256711183),(551,1080977167783157775),(552,1932092074401251350),(553,3506368),(561,4722884455656772526159),(563,1288072927291588630),(565,2744448),(568,1753174),(569,15436316774),(571,3506304),(573,869297543829495962),(575,13577366650333239451695),(579,4192710258614144095408718211193115768867061794),(584,1089987120515678387),(591,1504261105521385486),(593,9335174029561348718773),(600,106115490021547),(604,886401642377635721902182555727),(607,37783396502000237560561704),(608,14351864145614343323654),(609,119859250954267),(610,14942159955973048975366),(611,14315123789751604543522),(613,3449143),(615,128653330612330),(616,3547451),(622,14021182926793393184875),(623,594277110037035987648226451535),(626,136902151053468),(628,12215091254),(633,16643981377),(636,4722830383870988599310),(645,3547447),(651,106114617548957),(653,183623744012302),(658,14362787863),(662,138555177189577),(667,3481935),(668,3514703),(673,3449175),(675,3514711),(680,3514715),(683,12618090910408166268950),(685,810742502202245148),(688,1794204),(689,3449191),(692,810742502202146832),(694,3481963),(698,13651153631026661179442),(704,219),(706,3449203),(714,1053941280395296874),(715,138551351279740),(794,981883686357368922),(799,9003105606939157643476),(801,98968060395688),(806,1135006073687965820),(814,1950089428668301334),(825,1035926881885814886),(915,3449209),(917,133055538454729),(919,1035947773545725979),(923,3481959),(927,927808048926761015),(928,11142297321521979711530),(929,1094478076094898346),(940,9298010295746184970396),(944,1638557),(953,2072776),(954,3481903),(960,3547439),(963,3514655),(964,102816485294234),(967,1139516821147631770),(969,1139547611231699122),(973,3416411),(988,8486484158686758821927),(990,102816753819802),(991,16624574905800796888285198),(993,2028404386284037923462673126735878),(994,2170465435547780508135207559380998),(996,11142315338119445266446),(997,9150639008432972570679),(1001,11437445227251558113302),(1003,13208332681418425950255),(1007,3416427),(1010,1794255),(1012,1711436585461702716),(1014,98967590625448),(1017,1657393389933256752),(1020,1135044011537268948),(1021,1794248),(1022,113643749955257344492765209),(1024,8634112159971199967296),(1025,1121530463741853896),(1030,12953493680),(1032,1364621477110136854),(1033,1859759),(1034,1135043461982617789),(1043,1094477526070542490),(1045,869297544030929050),(1048,1121529913046163637),(1052,1094477526070509718),(1053,16309305557),(1055,103366643761299),(1059,2028466290842674116885172300431366),(1060,1558304301049831453),(1076,106114684625033),(1095,108203104088588605979025455),(1097,190221619118139),(1099,1396163716999209010),(1103,869297544366366874),(1107,70729281737447804836888721),(1113,1103514961828012178),(1116,109411771653782901061181479),(1126,13873608934620694192169),(1127,8929066404873044705419),(1131,1000289707586574404256400736290),(1133,1139516821147566234),(1134,8929066404872709161106),(1147,11437499272096421175334),(1152,1695901),(1154,7505115550093248009750285254524978),(1157,113259361722383),(1162,927847080649941007),(1164,7121253958802984001682),(1166,968374537145409671),(1174,833262149740863630),(1175,134156727500975),(1184,53199082445646305766228104),(1191,136902151110825),(1192,9335151511563211866284),(1195,1736849),(1209,131955691208848),(1219,9298276032309361516649),(1224,9150639029324163661929),(1233,8633923006042299809964),(1235,76171477315281164759933111),(1240,842273747646120104),(1251,1094477526137757831),(1252,6899911046515666509959),(1253,16174817453),(1255,968375087236792467),(1260,136904701386921),(1267,76473745663672971553325268),(1269,927840490828922958),(1270,8486430115490425069607),(1274,136905372475561),(1277,1396163716999208998),(1279,15435874369),(1280,106115489980561),(1283,118211594313875),(1286,599233709255209296722970951818),(1288,1914089222441812010),(1292,1286289),(1297,792729753094307879),(1301,827018908129880225243969806383),(1310,2072721),(1317,8043622688235273388188),(1318,1080943082922696719),(1319,828762946549137542),(1327,119857237680263),(1331,13208332681419566997542),(1333,8855491110951476633678),(1335,1080962878159519856),(1342,8966099522201434030248),(1346,927843781712404495),(1349,106115422855313),(1355,136902151053457),(1357,138548935098393),(1360,9298240005716868702286),(1370,1135026965348057115),(1383,1053939631262097546),(1399,138548935262332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xca014c45706e9 0xda018c00b004a 0x6d4012800b0362 0x64000822f0062) (w 0xcc06a81168067 0x8bc01881b90396 0x2c01280190002 0x142c00cc1e90017)) (q (w 0x1aac1448616804b 0x9ac2fa84f301a6 0xce00584148063 0x1c0a01bc00b08ed) (w 0x1efa02ec00b09be 0x1a607480eb01ce 0x21a03dc9910e05 0xb2c0d34087814a))) (q (q (w 0x11e02389568113 0xdd2048c1df06e9 0x10fc0f6409588b2 0x296005848a8143) (w 0x1222054c00b0919 0x2c25040b38016 0x2fe0f183748177 0x1fe2063c46f06e9)) (q (w 0x2c0e840d5887e 0x39641c837481bf 0xcc2080c00b03c9 0x2c04f41058016) (w 0x44600581f8813f 0xdd2089c00b04e5 0xd241ba41179076 0x48e21f852c823b)))) (q (q (q (w 0xdd209ac43f0e55 0x20c41ba413d8c7e 0x51621f88ce8283 0xdd20a4c00b04f9) (w 0x24bc1ba415f8f26 0x5d64d3837482e7 0xdd20bbc9c706e9 0x10fc20941798e86)) (q (w 0x60e00587fc82ff 0xbca09cc43f0271 0x2c18041858016 0x62e21f83e48313) (w 0x24120c8c00b0619 0x10fc19341a1887e 0x69e21f8336834b 0xdd20d8c32f06e9))) (q (q (w 0x10141ba41bd85ee 0xe0018374837f 0x3820e3c00b09f1 0x2c05e40e18016) (w 0xfe21f803e817b 0xdd20e5c00b06c1 0x10fc50641cf904e 0x74e53e837483a3)) (q (w 0xdd20eec43f078d 0xd141ba41df93ce 0x79621f88b283c7 0x23a0f4c00b08c5) (w 0x2c1bb408f8016 0x7b621f83d483d7 0xdd20fbc43f11b9 0x2c03f406b80d6))))) (q (q (q (q (w 0x7600e837480ff 0x8120fcc43f04fd 0xec1ba41fb8016 0x67e0cf83748077) (w 0xdd20fec21906e9 0x10fc17f41ff846e 0x81e21f8490840b 0x9c2037c06f06e9)) (q (w 0x10fc07a4209887e 0x836005846a81eb 0x1662005c00b00a1 0x11840594051820a) (w 0x8660ea80de8167 0x886089839d1421 0x19b2112c6c50d8e 0x8b635186a5111e))) (q (q (w 0x16ea029c05301a1 0x150c04f422f81b2 0xc7411742378aae 0x8be2ef84e90ec2) (w 0xa04ac3230129 0xa2401d4003870a 0x8f639b81128473 0x1fa2122c451006d)) (q (w 0x100c110405180a2 0x93618c82928497 0x4128c90b03d5 0x8d6041823484ab) (w 0x86a044c0890a35 0x40e081823b1392 0xaf415d820d06f5 0xaec3eb420d8d5e)))) (q (q (q (w 0x36c2f242578582 0x8f611e825684b3 0x8f435a84250419 0x6b2106c4290caa) (w 0xaf415d81130a6e 0x5d20d6c20d0d5e 0x96434c41759026 0x6b60d6866f001e)) (q (w 0x1a081c1030729 0xcf4128420d843e 0x4072806300f2 0x5d408d813b027e) (w 0x740bb820d000e 0x2c40578136800f 0xa341488007001e 0x25c0bc819f0186))) (q (q (w 0x30e02b89ec800f 0x364072ca190ba9 0xf3c054411b9536 0x3b453386388153) (w 0x14e4229413781ce 0x14e4044410b8216 0x43c11a4089806e 0x5d622781ea8277)) (q (w 0x13120bbc1ad0f89 0x6b4260419f835a 0x87e0d68486841b 0x1f0a027c1ad009d) (w 0x6b4051423d835a 0x2e0d6800a8147 0x6207ec1ad01f9 0x1c0e741ad8cba)))))) (q (q (q (q (q (w 0x9460e480de800f 0x842092c00f0249 0x46c2fb425783ae 0x8ac0d480a484b3) (w 0x1a8c1af85be814b 0x8ae4ff86a28353 0x131a12dc73f0d99 0xa5c2b4420d841a)) (q (w 0x48401b42718536 0x142c3e94121859a 0x37a139c0190c1e 0x6460ea81910466) (w 0x64c15a807704e1 0x109c00840778446 0x1d20c9c319063a 0x204c10c80df0392))) (q (q (w 0x6d44a785bd0572 0x1d61388289053e 0xc07a80930b95 0x15a42e782430ba6) (w 0xad40cc81b50376 0x1f403b8075056e 0x145c007822f01b2 0x64c1a680811202)) (q (w 0x1de408874080eb 0x34c03e841f04e5 0x2864040800f045e 0x229a049c0750002) (w 0x14430081c904de 0x1dcc08d800b01be 0x18342fc822f00fa 0x184400780750002)))) (q (q (q (w 0x2864049808101a6 0x7ac54584c28127 0x181c4ec80570ab6 0x1fec02383190022) (w 0x8c40494011863a 0x1d400080110c2e 0x34c007822f00fa 0x460408a19063a)) (q (w 0x2864008831f03b1 0x1d841c281348023 0x441a689010006 0x186401a86128007) (w 0x6ac50c82928023 0x2001c003006b 0x5c0a44047832e 0x4c40974015802a))) (q (q (w 0x1f60a8800080eb 0x59a040c5570dd5 0x1c9c2658543014a 0x29611b80ee8127) (w 0xe842a180930101 0x2c37240818a86 0x3be0cf84f08127 0x39e073818d0c81)) (q (w 0x207ac2530421 0xfbc375405b80b6 0x72c375411b8dfe 0x592097c00308e2) (w 0x486166812106de 0x192a09ac41b0801 0x3a4076863d05b2 0x54618e87fa81db))))) (q (q (q (q (w 0x3ca0b2c2db0d99 0x225a079c5c71202 0x8f407e80a30192 0x1834096819d021a) (w 0x29c03481870f92 0x132c04580cb0132 0x642688781013e 0x28e0a5800308e2)) (q (w 0x2ad403486e10125 0x22c06580ab02b2 0x1b3a034c00308e2 0x119c07686c30016) (w 0x1e1c045806902ea 0x2e0018471006e 0xe140ec80a3099d 0xc238808b04aa))) (q (q (w 0x3c11781510002 0x119c3634093884a 0x1e1c04580690016 0x2e0018471006e) (w 0x1a62618467076d 0x1094049800b0716 0x22c00080370f0e 0x3c0018471045e)) (q (w 0x24e20c841f084e 0xe0c06087e90d2d 0x1a22051c3850c02 0x2a1423380a3093e) (w 0x22c00084250d0a 0x4142cc80930d1e 0x11c401b85390f0e 0x109c007822f0006)))) (q (q (q (w 0x106420f80930d22 0x28e04581908127 0x29e08780f5038d 0xc238808b0196) (w 0x75c0e681768193 0x96c0b280a881db 0x2a636486c50d9a 0x1a141af81510b79)) (q (w 0xdc29c84710d1a 0x183a07ac0930006 0x7ac04c80c9070a 0x11c404581511216) (w 0x6428580f5045e 0x134049800f0006 0x172442340998842 0x384449804b064a))) (q (q (w 0x4dc17081eb00a6 0x2a419080ab010e 0xc238808b022a 0xdc2a885470f0e) (w 0x27c2b181050b1a 0x11c4045806880a7 0xdc3c38099045e 0x1a600780030842)) (q (w 0x1cbc11f812106a9 0x1a450c890b03d6 0x26411784710116 0x108401b85470a72) (w 0x134049800f0006 0x240418c834c80d3 0x242c053872e8133 0x64285800104aa))))))) (q (q (q (q (q (q (w 0x25cc12781e2814f 0x45402980ab0146 0x286409980a70a2e 0x8bc00184710116) (w 0x24c2c0800f074a 0x288a029c09900d2 0x88c3ac820f02d6 0x28e16b8a010372)) (q (w 0x28c000800b1509 0x7ac02180190a16 0xc26184710116 0x28f4034800f045e) (w 0xd342c080530132 0x48411f400b80a6 0xc23880cb0e5e 0x7ac485831080a7))) (q (q (w 0xdc2a3811500a6 0x8bc022831f0836 0x2c2c0800f0126 0x1ee411a85ea8017) (w 0x6e400040458dd6 0x1a608f800080a7 0x2049c17d02b9 0x6d4000409982ae)) (q (w 0x29e0ca80008147 0x202fc17d00bd 0x6dc000405980b2 0x2ae0be842a8153) (w 0x2064c18f0001 0x51400040e19026 0x3f648c800081eb 0x2086c1290001)))) (q (q (q (w 0x24b400041158232 0x47e0b980008233 0x2090c91d0001 0x280400041298a2e) (w 0x2360468000825b 0x205bc0b70001 0x5f44d141338612 0x5160be8ace826f)) (q (w 0x205cc0b90001 0x824000414b85ae 0x566123800082af 0x11c2000c24f0001) (w 0x464124415d8006 0x117c04a81668233 0x4040c180830392 0x4142c6847100ce))) (q (q (w 0x19e2f780370a8e 0x58c0a7806501dd 0x83c016801301d2 0x6243a088f70416) (w 0x4e0d18033021e 0x1a92016c95701c5 0x1a9c34d869f0656 0x1732019c6a30d5a)) (q (w 0x19605680dd1432 0x1fe380807f0d9d 0x20e2cb80dd01c9 0x1d0204ac0e901cd) (w 0x178a056c1470336 0x29ac0f340e38276 0xf3c25c803f0d9e 0x69a01fc1130e6e))))) (q (q (q (q (w 0xac2072c6c102ca 0x394166811b0302 0xe1c0ef40e7819e 0x3be00582ea81d3) (w 0x2e077800b0525 0x33c15882cd0301 0x151c05240cf81ca 0x7bc0a440a5806e)) (q (w 0x2542072c7010e12 0x1f2c05940ef83ca 0x19e4383870900f6 0xc0a03dc1050b1a) (w 0x1e2413680f5040e 0x76c00540b38016 0x246048800a8203 0x2a08dc2850015))) (q (q (w 0xa340054147851e 0x5560aa800a829f 0x2a0adc15b0015 0x98c00540b5816a) (w 0x59e12f800a82c7 0x2a058c0b10015 0x2bc005416b8512 0x5ce133800a815f)) (q (w 0x2a0bac26b0015 0x9b4005417d84d2 0x2fe05f800a8303 0x2a03ec07d0015) (w 0xa1c00540998132 0x63e0f0800a8307 0x2a0c8c25d0015 0x98400541938522)))) (q (q (q (w 0x65e3de800a832b 0x2a0cdc83f0015 0x3d400541418282 0x69e46d800a81eb) (w 0x2a0dac82b0015 0x5e400541b79362 0x6e6545800a82f3 0x2a0d8c1b10015)) (q (w 0x73c00541bb837a 0x73e525800a837b 0x2a0eac1dd0015 0x2dc005418b8316) (w 0x4ce099800a816f 0x2a0edc47b0015 0x4dc00541dd913e 0x2e605c800a826f))) (q (q (w 0x2a0efc21b0015 0x7dc00540238046 0x7600e800a83c3 0x2a00dc01b0015) (w 0x5ec005403b8076 0x7960fe800a82f7 0x2a0f3c1ff0015 0x1bc00541f78f1e)) (q (w 0x27604e800a80df 0x2a0abc1570015 0xc4005403d807a 0x7f63c4800a8063) (w 0x2a0acc1590015 0x89c00541ff8472 0x15602a800a8413 0x2a081c1030015)))))) (q (q (q (q (q (w 0x1ac0054007800e 0x90401081de8017 0x1a400e80468043 0x19fa00ec0fb02e2) (w 0x47a034c6770496 0x5ca035c191102a 0x1b9a077c19b01de 0x13407dc6c102a6)) (q (w 0x2a84112411f8652 0x1f4081815882a7 0x66e0c8817e8207 0x1b8c376824b0dc9) (w 0x47403541df8dce 0x82e40a802880d7 0x1a633c80690cf5 0x8662e6824b0b95))) (q (q (w 0x19e433f82950cf5 0x82c0b9421b8cfa 0x4fc031834c8417 0x10415c880d001a) (w 0x1f405380c903a2 0xc059838501ea 0x10d406581ca801b 0x574001815303be)) (q (w 0x50c06780308083 0x274045800d0082 0xc117815d0622 0xcfc01b85470a72) (w 0xe14016400d809a 0x3d40e883030666 0x34026833f0006 0x54c0f481de805b)))) (q (q (q (w 0x5740b6831100f6 0xb4006804d067e 0xc440bd80ee8083 0x1040a1804d02ae) (w 0x1b8c0f486c480c7 0x1ec1eb8033007e 0xfe089856d02ba 0xb419f804d00c6)) (q (w 0xc4402081430062 0x32415b400d801a 0x80408c402d832a 0xb41a6814b025a) (w 0x22c0f58043016a 0xb604b822f02ba 0x73410f4041801a 0x11842ba80bb119a))) (q (q (w 0x9141b1833b03de 0x4bc08f80a507a2 0xc4404e808b0082 0x15cc117815d0006) (w 0x1cdc08285990b1a 0xcfc04f85850226 0x6aa020c00d012e 0x5b401f4063816a)) (q (w 0x1041888063025e 0x13419f800d012e 0xfe0ff8560801b 0x37c0e4806b0301) (w 0x28c04582b90446 0x7fc0c1803f039e 0xc0f2803b013a 0x8bc01a83a502ba))))) (q (q (q (q (w 0xb401dc00d009a 0xad41018028805b 0xa60b181950962 0x14c0998a5f0219) (w 0x3f40b9403f8296 0xd34057816b0412 0x10c01481e7007e 0xdc3c3808b01a2)) (q (w 0xe94117815d005a 0xec04b800d009a 0x43f6400d806a 0x1be2014c07d007a) (w 0x77c0a983ef03d2 0xc740638802805b 0x76c0e7403b92ae 0xf40008029036a))) (q (q (w 0xb7c15480508053 0xf5c01980650106 0xfe089856d02da 0xe4c37384dd0dc9) (w 0x27401480970396 0x15440ae8003007e 0x4142cc8573006e 0xcfc02683110053)) (q (w 0x78a01fc00d0b02 0x192000c0010252 0xd4c0d48437061e 0x41eb80c506f2) (w 0x45c1c6813d08be 0x3a419f815d0076 0x160401b85390006 0xc4401f804d01c2)))) (q (q (q (w 0xcac3264001801a 0x19cc2ca8a6f13d6 0x84c09c400d8c6a 0xfe09280008077) (w 0x106080819b017d 0x4020817b02f9 0x7ea020c07d009a 0x151c0ae802d019a)) (q (w 0x1712021c153006e 0x12c0fd40518672 0xc021806e8097 0xcfc1d281430082) (w 0x10601f8001009a 0x14e020817b02e9 0x41c15f80e50dbd 0x1ae0ba826f037a))) (q (q (w 0x1be05481b3036d 0x11c02d805900a9 0x12c028806f00d6 0xc0c081c903da) (w 0xc404f858500a6 0xcfc01f8041037a 0x572018c001009a 0x1e405b8547005a)) (q (w 0x8ec1df821d006e 0x40c3f681b70016 0x84026814300fa 0xdcc06a400b8002) (w 0xec023402d85f6 0xb40fc81d10072 0x8c0db801b02e2 0x840ba8181031e)))))))) (q (q (q (q (q (q (q (w 0x1340144021837a 0x2c0de80210047 0x13419f80010062 0x273c52740218622) (w 0x1cc1ad40298242 0x2340148159042e 0x58c04c80010242 0xcfc02140298042)) (q (w 0x1340a1803f0052 0x6fc0dd40298746 0x41d180290362 0x8404c804d074a) (w 0x59c0bf40298622 0x5ec0b9402d8202 0x1340148021005a 0x6aa00dc0010036))) (q (q (w 0xa4007801b000e 0x454149401b8002 0x53c0c9800d01f2 0x2bc0268001001e) (w 0x440b980210162 0xfc19f803301ae 0x15b400d8029001e 0x3602680010226)) (q (w 0xebc0978575072d 0x18c07d81ed023e 0x72419f800302ba 0x154439b8585001a) (w 0x3c01b8113013e 0x13401080970002 0x474105400d8036 0x400d800d017e)))) (q (q (q (w 0xc44014804d074a 0x3419f800a801b 0x9342c080228017 0x3400dc001001e) (w 0x7600e81788047 0xa8c00e80b90719 0x57c08e8007037e 0x3c01181790282)) (q (w 0x34010804d074a 0x2fa003c00b0002 0x400680070036 0x1a6a000c2830622) (w 0x1e352869f03d2 0x44c3ba890b0211 0x2841038a068017 0x12c2006c1f7013a))) (q (q (w 0x21a44a0401b82d6 0x14942a380e6803b 0x54400f803708e2 0x3c40ee80271282) (w 0x2c0e0815b0142 0x1fb400081430842 0x17c00e401f82aa 0x70400f80050036)) (q (w 0x55421087ed0016 0x160a1800102b6 0x34c21882bf0bed 0x5f40ee826f0022) (w 0xacc07f82488023 0x28400481450126 0x400280110322 0x24041a64005801a))))) (q (q (q (q (w 0x5543f68005152e 0x2454b800a8013 0x50c00081550fda 0x88c1284009800a) (w 0x6e454b87ec8017 0x293402482188023 0x71c0fa81868037 0x444808aef0036)) (q (w 0x340a18069000a 0x400481130eea 0x1600080090156 0xdc2a3815101cd) (w 0x1b41ad84710a4a 0x2621081e10302 0x242c51582bf00fd 0x11c400480370a72))) (q (q (w 0x9bc103806d06b6 0x62c0f081810842 0x2600281a70002 0x1c043848987111d) (w 0x86c0d08431057e 0x62c0c0826f0392 0x44c39b81a703b6 0x4004809f0b0a)) (q (w 0x13943214009800a 0x240ed81b50302 0xe644fd4005800a 0x30c0c340098056) (w 0x1b22006c1a3031a 0x44c3ba800d017a 0x36000842105ba 0x1aac336816f0d49)))) (q (q (q (w 0x38c35540118d46 0x404f84cb0d46 0x17b411480128037 0x6c117800101b6) (w 0x27c28e87750996 0x8bc0ae81050226 0x1d402788d68027 0x44c3ba81c7030a)) (q (w 0x50c0c0401b821e 0x75c0e6801b003b 0x43c4fd82110392 0x132c35186250d42) (w 0x183a00dc08b013e 0x408782651432 0x6340e4801c803f 0x35c06e801f0422))) (q (q (w 0x8bc0ae808b0036 0x27c26581130eea 0x3b200dc3d70002 0x5241e9821105a6) (w 0x1a94116810f0496 0x7635186a10d5a 0x832002c0050035 0x23c00a8407005e)) (q (w 0x560bb81c70442 0x4c40b086a1035d 0x1840c481c70556 0x6240cc82b90526) (w 0x15a200dc223085a 0x85415c81c50386 0x6c02b8049026a 0x84411180eb039a)))))) (q (q (q (q (q (w 0x8bc045810f041e 0x404f84cb02ba 0x1bfc11182ee803f 0x70c4fa82b90bda) (w 0x2744e587010ce6 0x4142c6801f0456 0x160ae8003000a 0x61200fc14303f9)) (q (w 0x21412b4021821e 0x46c0cb82b48047 0x8ac00f8020804f 0x141178001004e) (w 0x6c00b8014803f 0x20040d286a50d5a 0xaac09880eb0d42 0x43c4fd80230422))) (q (q (w 0x132c0ae808b0456 0x105c0138001013e 0x8bc00281f1003e 0x9c00640158746) (w 0x5400281fd0286 0xc04e822a801b 0x14013822a802f 0xaac00e86a68037)) (q (w 0x8bc0ae808b13f6 0x27c26581130e6e 0x9c00d810f003e 0x54006822f000a) (w 0x8c0cf401b8002 0xeb41e980f705a6 0x2b40a4814d012a 0x4c008818d111e)))) (q (q (q (w 0x5c251810f0012 0x132c00d8147013a 0x44c04f87750e6e 0x5741178015001a) (w 0x400281f10006 0x2a5c0dc89ea800b 0x21c0444009807a 0x1aac040869f06c6)) (q (w 0x22c34d89150c4a 0xdc2a885470f0e 0x3604f8585040a 0x1862008c00702b9) (w 0x182a009c6ed0136 0x1b9200ac61103d2 0x5404d80c10fd2 0xd4402e84670026))) (q (q (w 0xdc2a887870006 0x4e0ae81050b32 0x4c50c81230641 0x22c0018011013a) (w 0x40ae841f045e 0x5a40ea40118b02 0x88c06f81c9026e 0x4c0b58209056a)) (q (w 0x1604008800d013a 0x574117808b0006 0x20a006c41f0002 0xf5c032816d08fe) (w 0xa9400081050ae6 0x3620c841f001a 0x242c02b800902c9 0x22c2c080a503d6))))) (q (q (q (q (w 0x25c000815d045e 0x49a004c00d000a 0x7ac48580571432 0x40ae822f0116) (w 0x240068005012e 0x1a006c1250013 0x24007815d083e 0x11fc0324007801a)) (q (w 0xf5c0b6841f0106 0x1c0828573001e 0x1e20c80010012 0x8ac20082cd0215) (w 0x4004800f000e 0x26212800782ba 0x512006c7e5000d 0x6e431a40118162))) (q (q (w 0x1a009c03d01e6 0x2a5c0094015849a 0x4e0ae83ed01e6 0x3c117804502b9) (w 0x25c00983ed002f 0x142c00a800f000a 0x2401b80190aa2 0x1c0ae8001001a)) (q (w 0x1e25f88b8800b 0x74a004c0250275 0x2c0b9400d952e 0x5ac0f9800b856a) (w 0x6e40064013869a 0x8bc2c08013007a 0xd400780030a4a 0x88c03b400d800a)))) (q (q (q (w 0x79c15a81990286 0x1494002811b101a 0x3c117810f0006 0x6b2009c001006a) (w 0x73c0e082b90446 0x11cc0dc810f0026 0x14941178001069a 0xd420f800f0006)) (q (w 0x28642e540158b02 0x1c400985ed01b2 0xd420f801502d6 0x46c09b4013801a) (w 0x67400340158122 0x83c20187f3071e 0x70415c822300ce 0x1c40e9826f0256))) (q (q (w 0x15cc1d982590a4a 0x1f7c04f84cb020a 0x106421881d90222 0x8bc0098001000a) (w 0x16041a681b9001e 0x3401a8003013a 0x41a681b9002a 0x1e0098035000a)) (q (w 0x7fc10480110015 0x4003800b82d6 0xc292822f000a 0x1e0098035001e) (w 0x179c2f788490bad 0x11cc00480170632 0x27c265834d0862 0x8bc0ae81110f36))))))) (q (w 0x1604003800b001e 0x4292800d0026 0x3c1178003000a 0x6a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h55 h59 h61 h76 h79 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u110 := (R (R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R u110 (R u104 (R u98 Z1942 98) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1325 82),(R Z2751 u125 125),Z3945⟩,⟨Z521,Z1519,(R Z3017 u114 114),Z4050⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u102 102),Z3553,Z4157⟩,⟨Z1135,(R u112 (R u110 Z2356 110) 112),Z3833,Z1135⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2846 119) 127),Z3985⟩,⟨Z628,Z1551,(R (R Z3198 u46 46) u61 61),Z4071⟩,⟨Z961,(R u104 (R Z2060 u102 102) 104),Z3617,Z961⟩,⟨Z1190,Z2512,Z3879,Z1190⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z1429,Z2922,Z4009⟩,⟨(R u16 Z674 16),(R u34 (R u1 Z1669 1) 34),Z3317,Z4104⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3718,(R u82 Z1011 82)⟩,⟨Z1225,Z2623,Z3904,Z1225⟩⟩,⟨⟨Z353,Z1481,Z2966,Z4029⟩,⟨(R u16 Z789 16),Z1799,Z3488,Z4125⟩,⟨(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),Z3784,(R u18 Z1077 18)⟩,⟨Z1273,Z2681,(R Z3924 u76 76),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1344,Z2767,Z3950⟩,⟨Z528,Z1529,(R Z3093 u59 59),Z4055⟩,⟨Z922,Z1971,Z3578,Z4161⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 (R u110 Z2368 110) 112),Z3849,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1400,(R u127 (R u119 Z2852 119) 127),Z3991⟩,⟨(R u15 Z633 15),(R u16 Z1620 16),(R u110 Z3220 110),Z4076⟩,⟨Z967,Z2076,Z3639,Z967⟩,⟨Z1200,(R (R Z2539 u97 97) u114 114),Z3883,Z1200⟩⟩,⟨⟨(R u15 Z308 15),(R Z1444 u76 76),(R (R Z2935 u59 59) u61 61),Z4014⟩,⟨(R Z718 u80 80),Z1746,Z3328,Z4110⟩,⟨Z1037,(R u98 Z2151 98),Z3724,Z1037⟩,⟨Z1235,(R u119 Z2633 119),Z3910,Z1235⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1496 u95 95) u125 125),Z2978,Z4033⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 (R u98 Z1837 98) 104),Z3500,Z4130⟩,⟨(R u82 Z1103 82),Z2239,Z3799,(R u82 Z1103 82)⟩,⟨Z1282,Z2693,(R Z3929 u76 76),Z1282⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1367 u31 31) u59 59),Z2788,Z3956⟩,⟨(R (R Z559 u76 76) u79 79),Z1534,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4061⟩,⟨Z937,(R Z1984 u55 55),Z3593,Z4165⟩,⟨(R u119 Z1162 119),(R u63 Z2396 63),Z3861,(R u119 Z1162 119)⟩⟩,⟨⟨(R u1 Z212 1),Z1404,Z2872,Z3996⟩,⟨Z652,(R (R Z1653 u80 80) u95 95),(R u63 Z3235 63),Z4081⟩,⟨(R u18 Z981 18),Z2093,Z3670,(R u18 Z981 18)⟩,⟨Z1210,(R u34 (R u18 Z2561 18) 34),(R Z3895 u76 76),Z1210⟩⟩,⟨⟨(R u15 Z317 15),Z1455,Z2948,Z4018⟩,⟨(R (R u15 Z750 15) u31 31),Z1765,Z3339,Z4114⟩,⟨Z1051,(R Z2193 u59 59),Z3739,Z1051⟩,⟨Z1242,Z2653,Z3915,Z1242⟩⟩,⟨⟨(R u65 Z449 65),Z1503,Z2995,Z4038⟩,⟨(R u82 (R u65 Z862 65) 82),Z1855,Z3524,Z4145⟩,⟨(R u82 Z1113 82),(R (R Z2297 u46 46) u61 61),Z3810,(R u82 Z1113 82)⟩,⟨Z1288,Z2710,(R Z3936 u76 76),Z1288⟩⟩⟩,⟨⟨⟨Z113,Z1381,(R u127 (R u119 Z2837 119) 127),Z3960⟩,⟨(R u15 Z621 15),Z1539,Z3177,Z4065⟩,⟨Z949,(R u112 (R u104 Z2046 104) 112),Z3604,Z949⟩,⟨Z1182,(R u63 (R u15 Z2402 15) 63),Z3873,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1421,(R (R Z2883 u40 40) u55 55),Z4005⟩,⟨Z664,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3268 63),Z4095⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3686,(R u82 Z1000 82)⟩,⟨Z1216,(R (R Z2616 u55 55) u59 59),Z3900,Z1216⟩⟩,⟨⟨Z329,(R (R Z1471 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨(R u16 (R u15 Z782 15) 16),Z1781,Z3463,Z4120⟩,⟨Z1064,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3765,Z1064⟩,⟨Z1259,Z2664,(R Z3920 u76 76),Z1259⟩⟩,⟨⟨Z512,Z1510,Z3004,Z4045⟩,⟨(R u82 Z901 82),Z1868,Z3540,Z4153⟩,⟨(R u82 Z1121 82),(R u110 Z2307 110),Z3829,(R u82 Z1121 82)⟩,⟨(R u18 Z1306 18),(R (R Z2726 u55 55) u61 61),Z3941,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),Z2755,Z3946⟩,⟨Z522,Z1521,Z3071,Z4051⟩,⟨(R u82 Z910 82),(R (R Z1901 u97 97) u102 102),Z3574,Z4158⟩,⟨Z1141,(R u112 (R u110 Z2358 110) 112),Z3835,Z1141⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R u127 (R u119 Z2847 119) 127),Z3986⟩,⟨(R u15 Z630 15),Z1552,(R Z3199 u61 61),Z4073⟩,⟨Z963,Z2064,Z3619,Z963⟩,⟨Z1191,Z2513,Z3880,Z1191⟩⟩,⟨⟨Z300,Z1433,Z2932,Z4010⟩,⟨Z705,(R u34 (R Z1729 u2 2) 34),Z3318,Z4106⟩,⟨Z1023,(R u34 Z2125 34),Z3719,Z1023⟩,⟨Z1226,(R u119 Z2626 119),Z3906,Z1226⟩⟩,⟨⟨(R Z400 u80 80),Z1490,Z2968,Z4030⟩,⟨(R u16 Z791 16),(R u34 Z1802 34),Z3491,Z4127⟩,⟨(R u18 Z1081 18),Z2226,Z3787,(R u18 Z1081 18)⟩,⟨Z1274,Z2682,(R Z3925 u76 76),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1363 u31 31) u59 59),Z2768,Z3951⟩,⟨(R u15 Z531 15),Z1530,(R Z3094 u59 59),Z4057⟩,⟨Z924,(R (R Z1979 u40 40) u55 55),Z3579,Z4162⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 (R u110 Z2371 110) 112),Z3854,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z194,Z1401,(R u119 Z2855 119),Z3993⟩,⟨(R u15 Z634 15),(R u16 Z1623 16),(R u110 Z3222 110),Z4077⟩,⟨Z970,Z2077,Z3641,Z970⟩,⟨Z1201,(R u34 (R u18 Z2551 18) 34),Z3884,Z1201⟩⟩,⟨⟨(R u15 Z309 15),(R Z1446 u76 76),(R (R Z2938 u59 59) u61 61),Z4015⟩,⟨(R u16 (R u15 Z726 15) 16),Z1751,Z3333,Z4111⟩,⟨Z1038,(R u110 (R u98 Z2160 98) 110),Z3733,Z1038⟩,⟨Z1236,(R Z2644 u123 123),Z3912,Z1236⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),Z2991,Z4034⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 (R u98 Z1838 98) 104),Z3501,Z4131⟩,⟨(R u82 Z1107 82),Z2243,Z3803,(R u82 Z1107 82)⟩,⟨Z1283,(R Z2696 u114 114),(R Z3930 u76 76),Z1283⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,(R (R Z2802 u102 102) u114 114),Z3957⟩,⟨(R (R Z560 u76 76) u79 79),Z1535,(R (R Z3119 u123 123) u128 128),Z4062⟩,⟨Z938,(R u119 (R u104 Z1990 104) 119),Z3594,Z4166⟩,⟨(R u119 Z1168 119),(R u63 (R u15 Z2398 15) 63),Z3864,(R u119 Z1168 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1407,Z2874,Z3997⟩,⟨Z653,(R (R Z1654 u95 95) u128 128),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4083⟩,⟨(R u18 Z983 18),Z2097,Z3680,(R u18 Z983 18)⟩,⟨Z1211,Z2594,Z3896,Z1211⟩⟩,⟨⟨(R u15 Z318 15),Z1464,Z2958,Z4019⟩,⟨(R u16 (R u15 Z778 15) 16),Z1766,Z3341,Z4116⟩,⟨Z1057,(R Z2195 u59 59),Z3741,Z1057⟩,⟨Z1247,Z2654,Z3916,Z1247⟩⟩,⟨⟨(R u65 Z450 65),Z1504,Z2997,Z4039⟩,⟨(R u82 (R u65 Z864 65) 82),Z1860,Z3536,Z4147⟩,⟨(R u82 Z1114 82),(R (R Z2299 u46 46) u61 61),Z3826,(R u82 Z1114 82)⟩,⟨(R u18 Z1293 18),(R (R Z2721 u55 55) u61 61),(R Z3937 u76 76),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2840 119) 127),Z3981⟩,⟨(R u15 Z622 15),Z1540,Z3188,Z4067⟩,⟨Z951,(R u112 (R u104 Z2054 104) 112),Z3613,Z951⟩,⟨Z1184,Z2488,Z3874,Z1184⟩⟩,⟨⟨(R u65 Z237 65),Z1424,(R (R Z2884 u40 40) u55 55),Z4006⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z3269 63),Z4099⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3688,(R u82 Z1007 82)⟩,⟨Z1217,(R (R Z2619 u55 55) u59 59),Z3901,Z1217⟩⟩,⟨⟨Z332,(R (R Z1473 u31 31) u61 61),(R Z2962 u123 123),Z4024⟩,⟨(R u16 (R u15 Z783 15) 16),Z1789,Z3464,Z4121⟩,⟨Z1069,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3769,Z1069⟩,⟨Z1262,Z2665,(R Z3921 u76 76),Z1262⟩⟩,⟨⟨Z516,Z1513,Z3007,Z4046⟩,⟨(R u82 Z902 82),Z1877,Z3542,Z4154⟩,⟨Z1126,(R u110 Z2309 110),Z3830,Z1126⟩,⟨(R u82 Z1316 82),(R u119 Z2730 119),Z3942,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1332 82),Z2761,Z3947⟩,⟨(R u15 Z524 15),Z1527,Z3086,Z4053⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1911 34),Z3575,Z4159⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 (R u110 Z2359 110) 112),Z3837,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z146,Z1397,(R u127 (R u119 Z2849 119) 127),Z3987⟩,⟨(R u15 Z631 15),Z1606,(R (R Z3200 u46 46) u61 61),Z4074⟩,⟨Z964,Z2065,Z3620,Z964⟩,⟨Z1192,(R (R Z2537 u97 97) u114 114),Z3881,Z1192⟩⟩,⟨⟨Z306,Z1438,(R (R Z2933 u59 59) u61 61),Z4012⟩,⟨(R u110 Z707 110),(R u98 Z1736 98),Z3325,Z4108⟩,⟨Z1025,(R u34 Z2131 34),Z3721,Z1025⟩,⟨Z1228,(R u119 Z2627 119),Z3907,Z1228⟩⟩,⟨⟨(R u1 Z420 1),(R Z1494 u95 95),Z2969,Z4031⟩,⟨(R u16 Z794 16),(R u104 (R u98 Z1826 98) 104),Z3495,Z4128⟩,⟨(R u18 Z1089 18),Z2231,Z3789,(R u18 Z1089 18)⟩,⟨Z1277,Z2690,(R Z3926 u76 76),Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1364 u31 31) u59 59),Z2778,Z3953⟩,⟨Z554,Z1532,(R Z3096 u59 59),Z4059⟩,⟨Z934,(R (R Z1982 u40 40) u55 55),Z3589,Z4163⟩,⟨Z1156,(R u110 (R Z2380 u102 102) 110),Z3858,Z1156⟩⟩,⟨⟨(R u1 Z206 1),Z1402,Z2859,Z3994⟩,⟨Z637,(R Z1628 u31 31),(R u110 Z3223 110),Z4078⟩,⟨(R u18 Z971 18),Z2089,Z3661,(R u18 Z971 18)⟩,⟨Z1202,(R u34 (R u18 Z2557 18) 34),Z3885,Z1202⟩⟩,⟨⟨Z310,Z1447,Z2946,Z4016⟩,⟨(R u16 (R u15 Z729 15) 16),Z1763,Z3335,Z4112⟩,⟨Z1039,(R u110 (R u98 Z2161 98) 110),Z3735,Z1039⟩,⟨Z1239,Z2647,Z3913,Z1239⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),Z2992,Z4035⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,Z3517,Z4132⟩,⟨(R u82 Z1108 82),Z2276,Z3806,(R u82 Z1108 82)⟩,⟨Z1285,Z2700,(R Z3934 u76 76),Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1370,(R (R Z2805 u102 102) u114 114),Z3958⟩,⟨(R u16 Z572 16),Z1536,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4063⟩,⟨Z941,(R u112 (R u104 Z2042 104) 112),Z3595,Z4167⟩,⟨(R u119 Z1171 119),(R u63 Z2399 63),Z3866,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1412,(R (R Z2880 u40 40) u55 55),Z3998⟩,⟨Z654,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3265 63),Z4091⟩,⟨(R u82 Z997 82),Z2102,Z3682,(R u82 Z997 82)⟩,⟨Z1213,Z2598,Z3898,Z1213⟩⟩,⟨⟨Z319,(R (R Z1469 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨(R u16 (R u15 Z779 15) 16),Z1777,Z3349,Z4118⟩,⟨Z1058,(R Z2196 u59 59),Z3756,Z1058⟩,⟨Z1248,Z2655,Z3917,Z1248⟩⟩,⟨⟨(R u65 Z452 65),Z1507,Z2998,Z4040⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,Z3538,Z4149⟩,⟨(R u82 Z1115 82),(R (R Z2300 u46 46) u61 61),Z3827,(R u82 Z1115 82)⟩,⟨(R u18 Z1297 18),(R (R Z2722 u55 55) u61 61),(R Z3938 u76 76),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2841 119) 127),Z3982⟩,⟨Z625,Z1541,Z3190,Z4068⟩,⟨Z952,(R u112 (R u104 Z2055 104) 112),Z3614,Z952⟩,⟨Z1186,Z2499,Z3875,Z1186⟩⟩,⟨⟨(R u65 Z238 65),Z1425,(R u119 (R u104 Z2891 104) 119),Z4007⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1666 1) 34),(R u63 Z3271 63),Z4101⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),Z3704,(R u82 Z1009 82)⟩,⟨Z1222,(R (R Z2620 u55 55) u59 59),Z3902,Z1222⟩⟩,⟨⟨(R Z348 u79 79),Z1478,(R (R Z2964 u123 123) u125 125),Z4026⟩,⟨(R u16 (R u15 Z785 15) 16),Z1790,Z3465,Z4122⟩,⟨Z1072,(R (R Z2220 u108 108) u123 123),Z3773,Z1072⟩,⟨Z1265,Z2673,(R Z3922 u76 76),Z1265⟩⟩,⟨⟨(R u15 Z518 15),Z1515,(R Z3015 u114 114),Z4048⟩,⟨(R u82 Z903 82),Z1898,Z3543,Z4155⟩,⟨Z1129,(R u110 Z2311 110),Z3831,Z1129⟩,⟨(R u82 Z1319 82),Z2733,Z3943,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,Z2762,Z3949⟩,⟨(R u15 Z525 15),Z1528,(R Z3092 u59 59),Z4054⟩,⟨Z917,Z1958,Z3577,Z4160⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 (R u110 Z2367 110) 112),Z3841,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z173,Z1398,(R u127 (R u119 Z2850 119) 127),Z3988⟩,⟨(R u15 Z632 15),Z1617,(R (R Z3201 u46 46) u61 61),Z4075⟩,⟨Z966,Z2067,Z3632,Z966⟩,⟨Z1197,(R (R Z2538 u97 97) u114 114),Z3882,Z1197⟩⟩,⟨⟨Z307,(R Z1441 u76 76),(R (R Z2934 u59 59) u61 61),Z4013⟩,⟨(R u110 Z717 110),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z3327,Z4109⟩,⟨Z1027,(R u110 (R u98 Z2148 98) 110),Z3722,Z1027⟩,⟨Z1231,(R u119 Z2632 119),Z3908,Z1231⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),Z2977,Z4032⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z3496,Z4129⟩,⟨(R u18 Z1094 18),Z2233,Z3792,(R u18 Z1094 18)⟩,⟨Z1280,Z2691,(R Z3928 u76 76),Z1280⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1366 u31 31) u59 59),Z2781,Z3955⟩,⟨Z558,Z1533,Z3112,Z4060⟩,⟨Z935,(R (R Z1983 u40 40) u55 55),Z3591,Z4164⟩,⟨(R u119 Z1159 119),(R u63 Z2394 63),Z3860,(R u119 Z1159 119)⟩⟩,⟨⟨(R u1 Z207 1),Z1403,Z2870,Z3995⟩,⟨Z650,Z1643,(R (R Z3225 u125 125) u128 128),Z4079⟩,⟨(R u18 Z972 18),Z2091,Z3665,(R u18 Z972 18)⟩,⟨Z1208,(R u34 (R u18 Z2560 18) 34),Z3886,Z1208⟩⟩,⟨⟨(R u15 Z314 15),Z1453,Z2947,Z4017⟩,⟨(R u15 Z735 15),Z1764,Z3337,Z4113⟩,⟨Z1048,(R Z2191 u59 59),Z3738,Z1048⟩,⟨Z1241,Z2652,Z3914,Z1241⟩⟩,⟨⟨(R u65 Z447 65),Z1500,Z2994,Z4036⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,Z3519,Z4143⟩,⟨(R u82 Z1109 82),Z2294,Z3808,(R u82 Z1109 82)⟩,⟨Z1286,Z2707,(R Z3935 u76 76),Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1375,(R u127 (R u119 Z2834 119) 127),Z3959⟩,⟨Z618,Z1538,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4064⟩,⟨Z948,(R u112 (R u104 Z2045 104) 112),Z3596,Z948⟩,⟨(R Z1176 u95 95),(R u63 (R u15 Z2401 15) 63),Z3868,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1413,(R Z2881 u55 55),Z4003⟩,⟨Z663,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3266 63),Z4093⟩,⟨(R u82 Z998 82),Z2106,Z3684,(R u82 Z998 82)⟩,⟨Z1214,(R (R Z2615 u55 55) u59 59),Z3899,Z1214⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1470 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨(R u16 (R u15 Z780 15) 16),Z1780,Z3462,Z4119⟩,⟨Z1063,Z2211,Z3763,Z1063⟩,⟨Z1251,Z2656,(R Z3918 u76 76),Z1251⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z1509,Z3003,Z4044⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,Z3539,Z4151⟩,⟨(R u82 Z1119 82),(R Z2302 u61 61),Z3828,(R u82 Z1119 82)⟩,⟨(R u18 Z1299 18),(R (R Z2724 u55 55) u61 61),(R Z3939 u76 76),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2843 119) 127),Z3984⟩,⟨Z627,Z1542,Z3195,Z4069⟩,⟨Z960,(R u112 (R u104 Z2057 104) 112),Z3615,Z960⟩,⟨Z1189,Z2511,Z3876,Z1189⟩⟩,⟨⟨Z244,Z1427,Z2912,Z4008⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R u63 Z3273 63),Z4103⟩,⟨(R u82 Z1010 82),Z2117,Z3716,(R u82 Z1010 82)⟩,⟨Z1223,(R u119 Z2621 119),Z3903,Z1223⟩⟩,⟨⟨(R Z352 u79 79),Z1479,Z2965,Z4028⟩,⟨(R u16 Z788 16),(R Z1795 u97 97),Z3467,Z4123⟩,⟨Z1076,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3774,Z1076⟩,⟨Z1268,Z2678,(R Z3923 u76 76),Z1268⟩⟩,⟨⟨(R u15 Z519 15),Z1516,(R Z3016 u114 114),Z4049⟩,⟨(R u82 Z906 82),(R (R Z1899 u97 97) u102 102),Z3547,Z4156⟩,⟨Z1130,(R (R Z2328 u111 111) u125 125),Z3832,Z1130⟩,⟨(R u82 Z1323 82),(R u119 Z2739 119),Z3944,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
