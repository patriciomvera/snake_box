import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136354877866086) (lf 548871) (lf 548871)) (lf 8707709976289488486540) (lf 1990875) (lf 3162419)) (node (lf 113811198697611) (lf 12685058227) (lf 106390194929471084095471648) (lf 3457387)) (node (lf 121508719763613) (lf 33539064504349) (lf 1062978719843958954) (lf 15369175064)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 13872528070710125199416) (lf 12214640694))) (node (node (lf 11208302727) (lf 3288719377) (lf 53332287332377) (lf 3408193)) (node (lf 3422740499) (lf 101167352135846) (lf 827491) (lf 3539315)) (node (lf 18143888220177) (lf 4228309039) (lf 1974447) (lf 15369207836)) (node (lf 7046832169) (lf 14027432139) (lf 16376365244) (lf 133053390143546))) (node (node (lf 2885804043) (lf 1080961228892078224) (lf 1810525) (lf 3490127)) (node (lf 101165808427156) (lf 136901614297269) (lf 15504007335) (lf 3473791)) (node (lf 88521223381137) (lf 1745097) (lf 16175177937) (lf 14630469667)) (node (lf 32438747488267) (lf 53331750412365) (lf 3227907) (lf 128656685744206))) (node (node (lf 1171471) (lf 133603213631667) (lf 15101305037) (lf 3539297)) (node (lf 120409073885339) (lf 11584834534455803985946) (lf 136905372803273) (lf 126453501706256)) (node (lf 1417385) (lf 5973286921) (lf 66528306159669) (lf 11677491246)) (node (lf 3288703019) (lf 132506252353743) (lf 3195173) (lf 131956428636256)))) (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 11142112670088899674126) (lf 1744981) (lf 3408183)) (node (lf 7600842263877932630150) (lf 12416622741) (lf 15101296800) (lf 3342701)) (node (lf 8117288054694580748428) (lf 11658617006051033448476) (lf 13429734148748914294828) (lf 133051108442136)) (node (lf 100616656707719) (lf 981897982156300426) (lf 16712106216) (lf 131953610063926))) (node (node (lf 1368199) (lf 7583703085) (lf 66526963769369) (lf 3522881)) (node (lf 1220755) (lf 1515577) (lf 1876195) (lf 3342709)) (node (lf 53328528777233) (lf 11806195463340117327904) (lf 1892559) (lf 133051376877596)) (node (lf 11342766217) (lf 15906611405) (lf 1056831) (lf 15033172035))) (node (node (lf 9597722763) (lf 63225878454323) (lf 53332555767837) (lf 3391835)) (node (lf 50029725442067) (lf 136901614280857) (lf 62129454243913) (lf 85771570872336)) (node (lf 319523) (lf 125358554317000) (lf 1990771) (lf 15435874339)) (node (lf 90068884478223274941366282) (lf 62128917192783) (lf 3482023) (lf 123159932829786))) (node (node (lf 43433863536651) (lf 8929061901273753084066) (lf 14832738461) (lf 3359079)) (node (lf 14698111115) (lf 103916399583387) (lf 8855486620552901755048) (lf 136349106503696)) (node (lf 1876141) (lf 15638077641) (lf 136905641320629) (lf 11677769774)) (node (lf 4094042157) (lf 132505178579089) (lf 3326245) (lf 15436914790)))) (node (node (node (lf 1335443) (lf 96218744414351) (lf 7852499029) (lf 3359035)) (node (lf 82209907429036952849072136) (lf 16443154581) (lf 1859683) (lf 3457393)) (node (lf 10805797007) (lf 12685107357) (lf 16175177933) (lf 95667980976156)) (node (lf 127005875298439) (lf 5436448843) (lf 16712007864) (lf 113262180548666))) (node (node (lf 92919001391241) (lf 97318524526737) (lf 1558297154291458122) (lf 3227973)) (node (lf 15944596496403) (lf 8120639543) (lf 1892455) (lf 3449251)) (node (lf 6509830169) (lf 11806492702015035408416) (lf 1974385) (lf 12214255651)) (node (lf 15637815465) (lf 1695823) (lf 8658034785) (lf 16107044931))) (node (node (lf 11476787339) (lf 63225878437907) (lf 123709890977997) (lf 3539291)) (node (lf 50031738707979) (lf 1116994424628740248) (lf 66528037642313) (lf 100065222246416)) (node (lf 1368227) (lf 1892559) (lf 1666395641519816754) (lf 16107044899)) (node (lf 129205167038635) (lf 53331750395921) (lf 3293449) (lf 128657491050586))) (node (node (lf 113809185431691) (lf 3825639475) (lf 6376087631) (lf 3506535)) (node (lf 1286173) (lf 103366643826842) (lf 59930564976683) (lf 95667712540696)) (node (lf 30239724216359) (lf 58829174317131) (lf 16712114357) (lf 131953073193006)) (node (lf 11879686315) (lf 132506252353681) (lf 3162411) (lf 16108003440)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 16443482325) (lf 3506491)) (node (lf 7674638256168252850316) (lf 11437260579666835947542) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 10738679950) (lf 516155) (lf 8855504637150434525356) (lf 113260167282716)) (node (lf 3288670247) (lf 7315529805) (lf 16443482301) (lf 15369453626))) (node (node (lf 900812294652502150) (lf 797232803100295312) (lf 14832853195) (lf 3244363)) (node (lf 954862087519248530) (lf 3825541145) (lf 196819561537574) (lf 3359103)) (node (lf 15100813469) (lf 630851) (lf 13577380161132188991536) (lf 548899)) (node (lf 8560118009301034123400) (lf 1504253957890457614) (lf 1056865) (lf 123159127523406))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 14832853197) (lf 3440993)) (node (lf 14698127515) (lf 33539064487979) (lf 108807751488355205353373736) (lf 119856431841296)) (node (lf 10773348927599370633250) (lf 1646665) (lf 16309313715) (lf 16643981347)) (node (lf 6862972516324592599178) (lf 62127843385361) (lf 3375389) (lf 15033213024))) (node (node (lf 11745239183) (lf 3825639445) (lf 53332555735073) (lf 3309929)) (node (lf 88521223397517) (lf 1548349) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 56628540203047) (lf 58829979607051) (lf 66528306077753) (lf 12214362166)) (node (lf 11879686285) (lf 1794261) (lf 3440943) (lf 16644874360))))) (node (node (node (node (node (lf 548883) (lf 131957099724906) (lf 548883) (lf 548883)) (lf 1433647) (lf 1794195) (lf 3195187)) (node (lf 11745222791) (lf 12148170901) (lf 106390194929471083827036192) (lf 3506539)) (node (lf 121506572181645) (lf 33539064438813) (lf 1941613) (lf 126454038577176)) (node (lf 88859811120682653817520134) (lf 120410282221707) (lf 13872528070710125068344) (lf 15369420854))) (node (node (lf 1122439) (lf 7583703087) (lf 66526426865689) (lf 3440961)) (node (lf 3422773267) (lf 12349530290) (lf 860261) (lf 3228021)) (node (lf 2214830105) (lf 4094107697) (lf 1925351) (lf 126454307012636)) (node (lf 7046897705) (lf 14832738507) (lf 15839494332) (lf 136351925076026))) (node (node (lf 5033287691) (lf 1466419) (lf 53332555817045) (lf 3539279)) (node (lf 101165338624136) (lf 101717107875993) (lf 1892519) (lf 3506559)) (node (lf 123705863938193) (lf 1876169) (lf 16175145169) (lf 14631067738)) (node (lf 58827831894059) (lf 62127843434573) (lf 3293443) (lf 131955220676686))) (node (node (lf 25839664226315) (lf 133602945163411) (lf 123709890863261) (lf 3162467)) (node (lf 12550627475) (lf 11584834533905444192282) (lf 136905372803241) (lf 128652524994576)) (node (lf 1482921) (lf 1712329) (lf 13724904574675183108148) (lf 113261375242286)) (node (lf 4094009387) (lf 123709085573265) (lf 3227941) (lf 133055940280416)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 11142112670088899641358) (lf 6241853525) (lf 3424567)) (node (lf 1187857) (lf 16443187381) (lf 123709823778976) (lf 3285391)) (node (lf 8117414157133615939732) (lf 12685107381) (lf 16175177963) (lf 136349643374616)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 136905574121656) (lf 133053121708086))) (node (node (lf 9740205152083657170950) (lf 3288670225) (lf 12691900403601361141784) (lf 3547567)) (node (lf 12013756563) (lf 3825655861) (lf 1908965) (lf 3252619)) (node (lf 6509830173) (lf 11806492702015303909424) (lf 1892527) (lf 136349911810076)) (node (lf 15637749927) (lf 14832738445) (lf 778303) (lf 827459))) (node (node (lf 10403029131) (lf 32439284424723) (lf 53332555702301) (lf 3440987)) (node (lf 50029725442059) (lf 136901614182553) (lf 62129454243881) (lf 9663963152)) (node (lf 352291) (lf 1695945) (lf 203417436708962) (lf 15436374118)) (node (lf 90068884532266470469812234) (lf 53331750412305) (lf 3514795) (lf 14630559834))) (node (node (lf 43433863536647) (lf 8929043885775664726162) (lf 8265136760400524181660) (lf 3408231)) (node (lf 14698373275) (lf 102816351084699) (lf 9150634525732254580904) (lf 85772107743256)) (node (lf 1876149) (lf 15638012041) (lf 16443662549) (lf 15369355310)) (node (lf 3288702989) (lf 132506252353737) (lf 3162407) (lf 15704342629)))) (node (node (node (lf 89070240874630) (lf 11745452199) (lf 1810645) (lf 3391803)) (node (lf 82209907429036952849055752) (lf 1499191) (lf 63229100089443) (lf 3482023)) (node (lf 10738679950) (lf 12685058205) (lf 16175177901) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 136905574121656) (lf 119859250413626))) (node (node (lf 110511187435657) (lf 132503030849709) (lf 1558297154291458074) (lf 3260741)) (node (lf 86321931657363) (lf 66524279136281) (lf 57731273482279) (lf 3187075)) (node (lf 6509830161) (lf 11806492700915523780640) (lf 62129722695761) (lf 12215148598)) (node (lf 12416524425) (lf 1504253957957607498) (lf 1056889) (lf 16241279043))) (node (node (lf 13624270987) (lf 92484965266054652776169490) (lf 15101305051) (lf 3244381)) (node (lf 10537361555) (lf 1116994424628641944) (lf 66528037642281) (lf 102264245534736)) (node (lf 1400995) (lf 1695879) (lf 203417369460786) (lf 16107462768)) (node (lf 102816082649227) (lf 62127843418129) (lf 3375377) (lf 131956025983066))) (node (node (lf 9731956871) (lf 4094074931) (lf 1843297) (lf 3539303)) (node (lf 33537319477275) (lf 103366643761306) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 56628003282983) (lf 58829979623499) (lf 9150688575524852891828) (lf 133052584837166)) (node (lf 12684992683) (lf 8265082710607389065360) (lf 3309867) (lf 16241279077)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 14832803989) (lf 3522875)) (node (lf 7674638256168252850312) (lf 11437260579666835849238) (lf 133606435250403) (lf 3391859)) (node (lf 1310862) (lf 516151) (lf 1974507) (lf 119857237147676)) (node (lf 3825541159) (lf 5436448781) (lf 15906611389) (lf 126456320278586))) (node (node (lf 1138699) (lf 1080961229026328744) (lf 14832853147) (lf 3359055)) (node (lf 1253401) (lf 8120639529) (lf 196819494387750) (lf 3383707)) (node (lf 10805780625) (lf 696387) (lf 13577380161132188794928) (lf 1335363)) (node (lf 1400875) (lf 1712335) (lf 3162371) (lf 13825253454))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 14832853149) (lf 3473761)) (node (lf 102814874558611) (lf 32439015923739) (lf 136905372803303) (lf 123154966773776)) (node (lf 1384611) (lf 5973352521) (lf 134156727894194) (lf 16644333688)) (node (lf 8633859947400709554314) (lf 62128917192721) (lf 3391773) (lf 15369764960))) (node (node (lf 13892722831) (lf 7852204085) (lf 53332287299617) (lf 3342697)) (node (lf 103914654638235) (lf 4094124085) (lf 15906726115) (lf 119856968712216)) (node (lf 56628003266567) (lf 99739700883462732043010058) (lf 66528305946681) (lf 113261912113206)) (node (lf 15906250925) (lf 1990869) (lf 3457327) (lf 128658296356966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133056611369066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 1990803) (lf 3277107)) (node (lf 13892706439) (lf 16443154611) (lf 123709890896033) (lf 3178861)) (node (lf 121508719730837) (lf 4094074909) (lf 62129722712109) (lf 128653061865496)) (node (lf 100617059377319) (lf 120410416439435) (lf 13872528070709319761976) (lf 126456051843126))) (node (node (lf 11208351879) (lf 62125695688721) (lf 66526963769417) (lf 3473729)) (node (lf 10403094675) (lf 12349530278) (lf 893029) (lf 3277173)) (node (lf 53328528777241) (lf 4094107681) (lf 1925327) (lf 128653330300956)) (node (lf 11879653543) (lf 14832771277) (lf 134156258083004) (lf 13825065027))) (node (node (lf 2885902347) (lf 32439284441139) (lf 53332555817037) (lf 3211609)) (node (lf 101165808427144) (lf 136901614297257) (lf 1908841) (lf 3539327)) (node (lf 123705863905425) (lf 1745101) (lf 132507057856721) (lf 15033172003)) (node (lf 58827026554891) (lf 53331750412361) (lf 3350935) (lf 133054732320846))) (node (node (lf 25839664226311) (lf 133603213598867) (lf 15101304989) (lf 3309923)) (node (lf 14698111123) (lf 103916399648939) (lf 136904835670185) (lf 131951059927056)) (node (lf 1876137) (lf 1908937) (lf 13724918087123332661300) (lf 119858445107246)) (node (lf 3020251149) (lf 132506252353741) (lf 3260709) (lf 136354475212896)))) (node (node (node (node (lf 1204363) (lf 136355683172466) (lf 1204363) (lf 1204363)) (lf 11142112669538808283150) (lf 7852466261) (lf 3473719)) (node (lf 44533509398541) (lf 12685058197) (lf 15101198496) (lf 3375473)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 15906726093) (lf 10469269532)) (node (lf 100617059360903) (lf 1053962173398212746) (lf 16712106168) (lf 136351656640566))) (node (node (lf 92918464454791) (lf 7583703081) (lf 1794139) (lf 3178821)) (node (lf 1269907) (lf 3825655849) (lf 1941733) (lf 3375481)) (node (lf 2214797329) (lf 11806492702015303909408) (lf 1695919) (lf 11677319203)) (node (lf 12416589993) (lf 15906480269) (lf 210015311609918) (lf 15435874371))) (node (node (lf 13624254603) (lf 63225878470707) (lf 12839352759550854397980) (lf 3473755)) (node (lf 50031738724379) (lf 833265998702641304) (lf 66527500755017) (lf 10939924496)) (node (lf 417827) (lf 1892553) (lf 1666395641519816754) (lf 15704342563)) (node (lf 102816082665643) (lf 62127843434513) (lf 3547567) (lf 15369715802))) (node (node (lf 9731956875) (lf 8929061900174174208146) (lf 6510338139) (lf 3424615)) (node (lf 120409073868939) (lf 846779546229620890) (lf 1925227) (lf 10200834072)) (node (lf 1026919682631073954) (lf 1663051) (lf 16443662517) (lf 126455514972206)) (node (lf 7315267629) (lf 123709085524113) (lf 3211559) (lf 15705350250)))) (node (node (node (lf 1105927) (lf 11745452175) (lf 2007253) (lf 3440955)) (node (lf 7674566190327676371080) (lf 31339772796967) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 10738679950) (lf 12684992669) (lf 132507057627309) (lf 102265050841116)) (node (lf 8486322021408760414342) (lf 7315497035) (lf 16443613405) (lf 123157785346106))) (node (node (lf 900803498022609030) (lf 97318524493969) (lf 12765570287955624935450) (lf 3293509)) (node (lf 117108525703317) (lf 3825639449) (lf 196819561537634) (lf 3219847)) (node (lf 10805813401) (lf 614467) (lf 62129454063665) (lf 12482723875)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 8657969249) (lf 16643981379))) (node (node (lf 11476885643) (lf 92487031301390908245950482) (lf 123709890977949) (lf 3318163)) (node (lf 10537361547) (lf 1116994424494424216) (lf 108807456308923179341512744) (lf 9664225296)) (node (lf 1466531) (lf 1892487) (lf 16443662563) (lf 16241279011)) (node (lf 129205167055019) (lf 62128917192777) (lf 3490065) (lf 133055537627226))) (node (node (lf 96216999387271) (lf 7852171315) (lf 53332555800657) (lf 3211625)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 56628540153895) (lf 58829979639883) (lf 2039929) (lf 136351119769646)) (node (lf 15906218155) (lf 8855378520966094717072) (lf 3359023) (lf 16242221170)))) (node (node (node (lf 2617434119) (lf 3288719405) (lf 16443416725) (lf 3277117)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 1053968771944571042) (lf 3424627)) (node (lf 1261710) (lf 516143) (lf 1974503) (lf 123155772080156)) (node (lf 7046766631) (lf 7315628109) (lf 16376496348) (lf 128655343566906))) (node (node (lf 2885787659) (lf 1080961229026328720) (lf 14698504347) (lf 3408207)) (node (lf 48932092846089) (lf 8120639513) (lf 1908967) (lf 3408255)) (node (lf 15100813465) (lf 11953940565911115726914) (lf 13577380161131920359472) (lf 13825064995)) (node (lf 32438747504683) (lf 1695887) (lf 3187075) (lf 15369617486))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 15101305045) (lf 3490145)) (node (lf 102814874558603) (lf 11584834534455804051498) (lf 136904835915977) (lf 9664503824)) (node (lf 1417379) (lf 7047094345) (lf 2007157) (lf 100067235512366)) (node (lf 8633913990596238000266) (lf 123709085573325) (lf 3490077) (lf 126458870415456))) (node (node (lf 11745222795) (lf 7852236853) (lf 106390194929471084095537232) (lf 3391851)) (node (lf 121506840682651) (lf 4094124077) (lf 15906726059) (lf 123155503644696)) (node (lf 56628540137479) (lf 99740291233316286277107722) (lf 66527500640313) (lf 119858981978166)) (node (lf 12684992653) (lf 1745043) (lf 3506479) (lf 131956831289446))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 11142112670088899674150) (lf 133055538430098) (lf 3359031)) (node (lf 13892968591) (lf 12685090997) (lf 15101296848) (lf 3244397)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 13429720636300764741676) (lf 131951596797976)) (node (lf 96218610196615) (lf 129207314768011) (lf 136905641238713) (lf 128655075131446))) (node (node (lf 1171591) (lf 3288702993) (lf 53332287234073) (lf 3506497)) (node (lf 12013707411) (lf 12282380454) (lf 958565) (lf 3309941)) (node (lf 2214830097) (lf 3825606689) (lf 1925295) (lf 131951865233436)) (node (lf 12416524455) (lf 15906513101) (lf 1056863) (lf 14630469699))) (node (node (lf 5033385995) (lf 63225610018867) (lf 53332555816989) (lf 3359067)) (node (lf 1269787) (lf 136901614297241) (lf 66528037642343) (lf 83572547584016)) (node (lf 1008894837687255184) (lf 1876181) (lf 1085497268139327664) (lf 15033720928)) (node (lf 90067113590792198824411146) (lf 62127843434569) (lf 3449251) (lf 136353267253326))) (node (node (lf 43433863553039) (lf 6863008549520194945170) (lf 14832803997) (lf 3342691)) (node (lf 12550627467) (lf 103916399648923) (lf 9150666052579048063176) (lf 133050571571216)) (node (lf 1482925) (lf 1646729) (lf 16712114419) (lf 123156980039726)) (node (lf 7315234859) (lf 123709085556881) (lf 3309861) (lf 15435874405)))) (node (node (node (lf 1335435) (lf 11879702699) (lf 5973385237) (lf 3522871)) (node (lf 82209907429036952849072140) (lf 16443220149) (lf 123709823778976) (lf 3441009)) (node (lf 8117414155484147122316) (lf 12685107373) (lf 15906726061) (lf 10940022812)) (node (lf 127005875364007) (lf 1679437) (lf 136905574121656) (lf 12482797626))) (node (node (lf 110511187370119) (lf 7583703057) (lf 51133398212635) (lf 3195205)) (node (lf 1466515) (lf 3825655833) (lf 2007269) (lf 3424633)) (node (lf 53328528744465) (lf 11806492702015303843872) (lf 1080992568866095278) (lf 11678277678)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 8658034801) (lf 15704342595))) (node (node (lf 10403045515) (lf 63225610002451) (lf 123709890978005) (lf 3490139)) (node (lf 50031738707987) (lf 1116994424628740264) (lf 66527500754985) (lf 95667175669776)) (node (lf 811043) (lf 1646727) (lf 203417436708914) (lf 15704809578)) (node (lf 102815948431499) (lf 62128917192781) (lf 3383707) (lf 126458467762266))) (node (node (lf 96216999387275) (lf 1482805) (lf 6510338127) (lf 3457383)) (node (lf 8043618171440365453450) (lf 103366643826858) (lf 59930565173323) (lf 10939990040)) (node (lf 1368103) (lf 50033081294923) (lf 16712114389) (lf 128654538260526)) (node (lf 7315365933) (lf 132505178546321) (lf 3260711) (lf 16107044965)))) (node (node (node (lf 2617319431) (lf 11745419407) (lf 1745045) (lf 3473723)) (node (lf 7674638247921714299016) (lf 11437260579666835947558) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 1310874) (lf 851282596235411612) (lf 15906480301) (lf 10469531676)) (node (lf 1384489) (lf 6241787981) (lf 16443613373) (lf 12483076154))) (node (node (lf 900812294115631238) (lf 132503030833297) (lf 1558297154224209946) (lf 3342661)) (node (lf 954862087250813074) (lf 8120639541) (lf 1612345848116297766) (lf 3416479)) (node (lf 10805813393) (lf 811075) (lf 13577380161132188991568) (lf 12483584058)) (node (lf 15637749897) (lf 1504253957957607438) (lf 1056881) (lf 119860592590926))) (node (node (lf 13624500363) (lf 102816619602099) (lf 14832853205) (lf 3375457)) (node (lf 12550643867) (lf 1531963) (lf 108807751456828358694338600) (lf 113259361976336)) (node (lf 1859747) (lf 126457663258758) (lf 16443662515) (lf 16241680498)) (node (lf 129205167022219) (lf 53331750363153) (lf 3522833) (lf 136354072559706))) (node (node (lf 113809185431687) (lf 4094107701) (lf 53332555800609) (lf 3228009)) (node (lf 85837127663781805736280076) (lf 102816283967642) (lf 1630362445917274154) (lf 10201096216)) (node (lf 30239724199943) (lf 50033081278475) (lf 66528306077785) (lf 102266795671606)) (node (lf 12685025453) (lf 8855446076609906933904) (lf 3408175) (lf 16643981413)))) (node (node (node (lf 9597689991) (lf 3288719401) (lf 66526963769429) (lf 3375425)) (node (lf 1204243) (lf 101167352135846) (lf 1089997568963535010) (lf 3506547)) (node (lf 1318945) (lf 4228341807) (lf 1974479) (lf 10469810204)) (node (lf 3825606697) (lf 6241755149) (lf 16376496316) (lf 131953878499386))) (node (node (lf 1812062219) (lf 1080961229026295952) (lf 120960977551514) (lf 3457359)) (node (lf 87971199090824) (lf 101717107974297) (lf 15638257831) (lf 3441023)) (node (lf 15100813457) (lf 1679561) (lf 16175177961) (lf 13825761358)) (node (lf 58827026571307) (lf 1712209) (lf 3219847) (lf 126457662455886))) (node (node (lf 918820095555379338) (lf 102816619585683) (lf 123709890928797) (lf 3514795)) (node (lf 120407060603019) (lf 11584834534455804051482) (lf 136904835915945) (lf 15369109520)) (node (lf 1482915) (lf 7047159881) (lf 66528306159701) (lf 102266258800686)) (node (lf 1417261) (lf 123709085573321) (lf 3178789) (lf 128657893703776))) (node (node (lf 13892706443) (lf 12416622771) (lf 106390194929471084095537184) (lf 3441003)) (node (lf 121506572230805) (lf 4094124061) (lf 15772442795) (lf 10201374744)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 13872528070710125199448) (lf 123157516910646)) (node (lf 15906349229) (lf 16309248213) (lf 3522863) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x89636d82250ecd 0x1b3a407c4a50a0d 0xeca408c22f0446 0x12d2409c3c908de) (w 0x155c1514815866e 0x5240a784b6902f 0x206e408853c9033 0x187c334c6bb0cd1)) (q (w 0x207e35885f8903b 0x20863ee84c70fc9 0x187a411c4290e05 0x10a438348258d76) (w 0x18a2413c80b0fc2 0x208c3ee46298b9a 0x1ac435748239002 0x20ae11783309053))) (q (q (w 0x1d72416c6bb0be9 0x1962417c31d0636 0x1abe24186af0d62 0x16b2418c4c70afd) (w 0x195a2e7c5cf0d72 0x1aec35c48338d76 0x20de2d68657106b 0x1aec30848398906)) (q (w 0x1ff41ed86e08c23 0x18d432a85e69077 0x20fe19e883d82b2 0x12ec420c5c90cdd) (w 0x21160d382a29087 0x16b441ac8350d59 0x17d641285f4908f 0x1a32424c2a90545)))) (q (q (q (w 0xd22425c6b90d76 0x1aac34343af875e 0x213e28385e3109b 0xcf4283884d0c61) (w 0x175632f85d48a0f 0x5e4103484d8d2a 0x214e111833090a3 0x21563e984470e4d)) (q (w 0x1caa361c6c30b59 0xbfc393485785fe 0x216e0b782a690b3 0x217618c831b0eed) (w 0xc7418c80870ebd 0x1ff40c5878890bf 0x206e263881a90c3 0x1d7a431c1c30411))) (q (q (w 0x14f2432c31d0632 0xcc424188678afa 0x21a630f86570d1a 0x21ae0aa82650025) (w 0x1802436c13f0235 0x56412a85df0d66 0x21be15882968c03 0x99a438c0210071)) (q (w 0x7d42cf487384fe 0x184430f487583e6 0x16fc322842a90ef 0x16fe18882f08857) (w 0x1dea322c13d022d 0x4a43cc75d010e 0x21ee3ae873300fa 0x197243ec319065d))))) (q (q (q (q (w 0x2206313887f8cbe 0x123231fc6930c7d 0x197c320488387d6 0x182a2fec5fd0c83) (w 0x1aec32348858b8e 0x1862444c657110f 0x1adc30945cb8b96 0x172e2e5864e9117)) (q (w 0x1f22446c5b90f29 0x1d0c009488f8b72 0x1d1e3a380128e87 0x35439bc7370025) (w 0xf7c1a4489181a6 0x1224246846108ba 0x1afe35f85ac9127 0x118444ac45d0691))) (q (q (w 0x11641bf843e912f 0x1d0c03f87b686ff 0x226e22984889133 0x82c44ec5c90bf5) (w 0xc5c2cf489f8c4a 0x5a40b584ad095e 0x1d1c03f87b89143 0x22961ee83489147)) (q (w 0x229e3ed846d0f99 0x1672303c6bb0c0d 0x1a5a454c4ad095e 0x4a455c53d0b9a) (w 0x1a4c36047338e66 0x17ee2d685fb115b 0x17342ff48af8416 0x22ce0c782a69163)))) (q (q (q (w 0x1f9245ac4590691 0x22e63bf88b78562 0x22ee073807f0231 0x167a45ec62d0679) (w 0x17a245fc4ad095e 0x20f22e2c1590b8a 0x45a2f4c33d04f2 0x159c2c6483d81c6)) (q (w 0x230e257855a9183 0x14417b48c58952 0x1d1c2368742918f 0x232e075811c9193) (w 0x233603f807d0ec5 0x233e0a88155054d 0x3ac07380e30e85 0x234e03e811c91a3))) (q (q (w 0xc6c43c48d581ce 0xc6c3994879863a 0x1dfa46bc0e701c6 0x21c08e48d98636) (w 0x213e427815891b7 0x45a46ec5670ab5 0x1aec31d48df81ca 0xedc470c6570c77)) (q (w 0x23961f5889691c7 0x121a324c6b70c91 0x138444b834907ca 0x239e2c685910ade) (w 0x23963c188e50f11 0x1f92474c5670b11 0x1f92475c5af0b6a 0x182a476c5b90b66)))))) (q (q (q (q (q (w 0x10ac317460b903e 0x41405c442b867a 0x1ae2082c28d0836 0xa362d6832f104a) (w 0x106e3cd82ff0e45 0x18be39482ff0f41 0x4a40fc4c70971 0x233c00948ef8e5e)) (q (w 0x1cfe39f8012919f 0x2e2478c4930fbd 0x5440c942838506 0x1f842d8880a91e7) (w 0x12bc2c548eb91d6 0x97c15148f58956 0x23e62e4869091ef 0xb46169816305a1))) (q (q (w 0xcc2169c2210661 0x16ac2d38221113e 0x23f6358869c91f7 0x45a34cc6bb0d31) (w 0x59c16748ff826a 0x6b411c490182c2 0x1df40bc87ce9207 0x241e0bc88fa920b)) (q (w 0xbba484c3f90691 0x34c08b490b8486 0x243e3568584921b 0x244613f828705e1) (w 0xb7a489c61f0659 0xa5a48ac32d10ee 0x9340e1820d0c16 0x11c43e4460b8b56)))) (q (q (q (w 0x1acc2dd49178f72 0x56400285df1233 0x7160df81c51237 0x1b4a48ec55f0b05) (w 0x1b6248fc79100f6 0x248607588d100e6 0x832491c6b70d35 0x1adc33549258386)) (q (w 0xac4403469b8d36 0x8242fa832e924f 0x5bc121829e8beb 0x16f42dd8004853f) (w 0x16f6445866a8b77 0x17da335c0e50e8d 0x1c2a309c6130d6e 0xb82494c2af0562))) (q (q (w 0x24ae196887790ee 0x24b63d181c30ee9 0x1f12497c2b10eb9 0x1dea498c7e308de) (w 0x1f1a499c77f08de 0x1eda49ac7e508de 0x245e48b846d08de 0x24de2d5824d05c5)) (q (w 0x186a49cc1790419 0x5e425d45cd8b9a 0x55c254849e8c37 0x12ce2598296893f) (w 0x161249dc2b10661 0x1724312493d898e 0x24fe2ae859c8b93 0x16ac2d382ff1229))))) (q (q (q (q (w 0x17262e48690922b 0x1574348c2f90b41 0x250e12685529283 0x24e245ac4571169) (w 0x5e430549398b56 0x152c281893e8c17 0x11042ae85a0928b 0x25263498680928f)) (q (w 0x168c2ce828f0ae5 0x12ec2de89369297 0x253e12682de929b 0x19f24a8c1c309ed) (w 0x11bc39f467d8d6e 0x140c2d149538e8e 0x1a74358867e92ab 0x255e2a584f30d3b))) (q (q (w 0x1e524acc5cd05b9 0x22624adc79108de 0xec404288a308da 0x11b43e74899922e) (w 0x10642d148a38fba 0x1f7423787be92bb 0x2586158893492bf 0x23ba4b1c3e1090d)) (q (w 0x20aa4b2c085010e 0x1b92415c5ab0b4e 0x88c4b3c7710442 0x20444b349698406) (w 0x24f62d3893c92cf 0x17e42e3866d0975 0x16ac24981c3041a 0x19b6358866c8b8f)))) (q (q (q (w 0xd22358c84511e5 0x39408e445188a2 0x25ae09c848a908b 0xd224b6c0ad01dd) (w 0x25be24383a106c6 0x11424b8c16105a9 0x58411e444f889e 0x2514279423d847e)) (q (w 0x11462ae8588847f 0x251615484c50b21 0x13a24b9c27f0599 0x25d62c4858d036a) (w 0x22924bbc94909ed 0x22ac2ff48a587be 0x22ae0d388f28bff 0x4a4bcc6b1054d))) (q (q (w 0x11c43e646ef8dde 0x2464316497b8f7a 0x1272316c33d000a 0x246a48cc52b0a4e) (w 0x1f5a122c2450496 0x12224bec7c708e2 0x56c009497f8826 0x1d0c238873e82b7)) (q (w 0x260e1f583489303 0x1dea4c2c06d0231 0x1bea4c3c77d08e2 0x156a4c4c6f908e2) (w 0x984153498b8922 0x12341d28488931b 0x264615482a0931f 0x151a4c9c26105ed))))))) (q (q (q (q (q (q (w 0x8843b149958436 0x265e4b3851f0dae 0x462272c4e50b11 0x266e0368999827e) (w 0x1f7a24ec4a90939 0x1d9a4cec7c108de 0x120a4cfc76308de 0x197c34a49a187b6)) (q (w 0x11641c0843e9347 0x269e22985a0934b 0x26a62c481b50b19 0x26ae1d283ab012d) (w 0x20d62d688350b05 0x1af24d6c83708fd 0x16b421889af8c92 0x26ce0ff859c9363))) (q (q (w 0x26d614285570ae5 0x121c244814307e9 0x260a4dbc3450682 0x1a4c326498387ca) (w 0xdd427c84310d02 0xa1414782ee8d03 0x10a435785848d27 0xfe41c446af898e)) (q (w 0x7c01c49b98692 0x1a7a00fc09d0132 0xe6327854b0cbe 0x46a34fc8110661) (w 0x268c32e49bb8276 0x268e130855a8cbb 0x26f626483d50a6d 0x44a4dfc0d90231)))) (q (q (q (w 0xeca089c06d0276 0xbca4e0c48311c2 0xf2429b49c385f2 0x271e1e28482938b) (w 0x1b3a4e4c42908fd 0x1af42d649cb8796 0x111c18887108d7b 0x273e22085a1139b)) (q (w 0x1bc231bc6370679 0x22b433749d18182 0x1dc426384b50b5a 0x22b61df84868cdf) (w 0x16224e9c07f0239 0x47c08b49d58a8a 0x1ae4419847c93af 0x27661df83b29067))) (q (q (w 0xb8c4edc5cd0d89 0x18ac30749dd8b5a 0x277e09889ac8c1f 0x16424f0c0290549) (w 0xf2429d49e3858a 0x211e423883093cb 0xd22444c8890901 0x1dac28689e787f6)) (q (w 0x27ae1d3848693d3 0x10544ba49ed8752 0x212e42585ac93df 0xa924f8c4c70969) (w 0x18c419e49f3835a 0x27d620a85888c63 0x21924fbc5670b39 0x225c4fb49f9931a))))) (q (q (q (q (w 0x27ee3b585b50ece 0xcf24fec1ab09d1 0x11042ce46358c6a 0x28060f6850693ff) (w 0x12d425d819d09b1 0x20ce41985ac89b3 0x46c06980730025 0x45c38886cf01aa)) (q (w 0x1cbc08f812b0266 0xed447084809407 0x238e4718482940b 0x16b2327c65f0c9d) (w 0x209432349db93b6 0x209642387708c8f 0x1db2337c66f0ed9 0x9844174825904a))) (q (q (w 0x276c16f4a0790ca 0x2826075886493b7 0x15ac505c45d0b39 0x283e41b8480941b) (w 0x10ca508c3bf0a79 0x3344d7c5ad135e 0x285644b859c9427 0x45c50bc04f0235)) (q (w 0x27a42aa8a149433 0x1a3440d45558ed6 0x206e2d686b90d76 0xa8c15381a70325) (w 0xe8c1d084868327 0xd242aa89e90a02 0x64a1d1c76b07f6 0xd220c9c2a70052)))) (q (q (q (w 0x15563b583fb08c2 0x281c1df83e71035 0x25d43ba8471090e 0x1d943b8876d0aae) (w 0x206e3b583fb0692 0x20bc50dc029054d 0x1cbc43281d70026 0x287e1578330943b)) (q (w 0x1d7409e88110de2 0x187c08f872f0326 0x28742d686b90d76 0x1dc4243848907ce) (w 0x1d8c3b284710a36 0xe8c2aa881b0a4a 0x1dac1fd84050692 0x100429287630a36))) (q (q (w 0x27ec2d787748327 0x146c3b881930747 0x6a4438419393d2 0x29e05382828aab) (w 0x9b2141c1570939 0x12bc2b9426d82aa 0x9ae0aa826a893b 0x7720ecc15303b1)) (q (w 0x54c0ed41dd82a6 0x6560a8819483b7 0x99a134c15504d1 0x12b428c426782aa) (w 0x139e25584e68a33 0x13aa274c4ab09d1 0x55443944eb8956 0x1ae603f89648ae7)))))) (q (q (q (q (q (w 0x26d235dc1571231 0x52c0e4472f895e 0x206e2d788308393 0x158a26ac4a309a9) (w 0xcd41be4563894e 0xdee19a837a86fb 0x135a0e5c14b0395 0x129c2b244d78946)) (q (w 0x9560a682548acb 0x5fa129c14d04a5 0x1294284417f8292 0x71e0a581c68a13) (w 0x6020c1c1490305 0x53c24b41818292 0x12560a78494892f 0x21ba24cc14f0931))) (q (q (w 0x16d44d048318636 0x18060a6860090df 0x712438c45f136d 0x11bc4e041c58296) (w 0x239e47a88e690e7 0x21a2357c5b10d5d 0x170c00248698b66 0x162e080048b87)) (q (w 0x5622e0c5df02b1 0x178c0ac45df8bc2 0x178e2f281588bc3 0xcf20acc5e702b1) (w 0x1b142d6433d8c66 0x16b636085ac8bcb 0x17722edc6b70bb5 0x18ac2eb45dd8cbe)))) (q (q (q (w 0x179e35986628baf 0x17c22f5c6b30bd5 0x1ad430145f18d66 0x177e35a85de8c07) (w 0x1a8a315c6ab0ced 0x1aac00246338d56 0x178635585e0800b 0x17ba318c6ab0c61)) (q (w 0x1a2c2f145ef8d16 0xcf6345833c8bc7 0x170a2e8c6550ba1 0x195431a45c38caa) (w 0x5460a880128c6b 0x4a0afc15f0025 0x54c009415782ae 0x5560aa801282a7))) (q (q (w 0x4a0aec15d0025 0x1d2c00946558e76 0x198e3ab80128cbf 0x4a33bc7530025) (w 0x1d6c009468b8e1e 0x1aae3a780128d47 0x5b2009c6cd0025 0x3c0b6400b8016)) (q (w 0x46008816c801f 0x12520b6c337092d 0xcdc24c4495866e 0x5b6250816c892f) (w 0x125a24ac4a10929 0x12a435d44978942 0x1ace20a872e8933 0x16220c9c5230325))))) (q (q (q (q (w 0x1dac4f346b58a86 0x8601088f28d6f 0x55235dc025054d 0x2452360c00f0016) (w 0xbfc19646c5819a 0x1c3e32486bc8d9b 0x121a397c3751361 0xf74297473b912e)) (q (w 0x133c41f474b87ca 0x1540ed44cf899a 0x1d4e00489788e9f 0x1d2c3abc76b0e75) (w 0x225a3a5c1930d6e 0x7cc0ed475b8ed6 0x2b448cc2f705e2 0x173c30f4965801a))) (q (q (w 0x26c6425853a9343 0x1dd24dac5c90a75 0x5bc15249b78b66 0xf941d187709383) (w 0x10542ad43a3874e 0x184063811893f7 0x2886117853a943b 0x1684511c1ff0a31)) (q (w 0x122a505ca0b144b 0x1440ed4a278286 0x26d64da832e9453 0x1d8a515c9a10661) (w 0x2c4774a2d8a52 0x27e2517c00f0022 0x46c50c80890322 0x4f424583e7105e)))) (q (q (q (w 0x1d3a4fcc52908c2 0x168c17882ef0a2e 0x62c16a4a3188c2 0x28c4185898d0546) (w 0x27e44178865140e 0xa324fcc74b0326 0xbe44c7811f1022 0x28c600480ee940f)) (q (w 0xf942d18a070ee1 0x27e423083e7074e 0x1adc23084870d6e 0x27e44f589f693f3) (w 0x262a35bc6b708c2 0x98c151498b8486 0x27ae121884884c7 0x10043b284711459))) (q (q (w 0x282a35bc74b0d6e 0xd2422e856b0326 0x64e3a5851d0ed6 0x1adc0c983a30ead) (w 0x10c432786948327 0x1ade4d0832c8747 0x22523a5c63f0771 0x4fc1fa47578ed6)) (q (w 0x22563ab8489090e 0x274615482bd13a1 0x1d5c24383bb1129 0x27e62ae854a912b) (w 0x1504503c4150b39 0x135251ac4871467 0x1db226ac5df0cea 0x28d41a446758a3a)))))))) (q (q (q (q (q (q (q (w 0x1d5e44a87570ed6 0x46a44ac0730235 0x140c2d24a35827a 0x3a407288ee946f) (w 0x150e2a189f49473 0x15bc512ca250b39 0x28f62b7859c9477 0x28fe19885c90a79)) (q (w 0x252a3a9c0af0ea5 0x1dac2438a41874e 0x1d6c3ab83450326 0x290e147849c8eb7) (w 0x10c2522c8fd0c95 0x290c2d140398072 0x27a45114a438b3a 0x15ac22089ff0b42))) (q (q (w 0x1dcc419876b0692 0x204a4f4c7710792 0x1dc4511c6c30c82 0x204a523c76506ea) (w 0x1dba524c6570c76 0x20945238a4b8a46 0xed2523c7630eea 0x259c1ba809900c2)) (q (w 0xe9c29d876f0436 0x27fc28183ad0a1a 0x190443f868d08fa 0x1dc41e486c30b9e) (w 0x1d8c4f48a470aba 0x205c49740998eca 0x11f6154851113fe 0x1924218876b13ce)))) (q (q (q (w 0x205e1ba86bd106a 0x1dca497c76b145d 0x146c3b74817902e 0x279a40bc775102e) (w 0x279e3b589ff0a22 0x19243b783750861 0x279c4f4c6bd0a36 0x26440b855d0ec6)) (q (w 0x2663b987650ec6 0x205e22089cd0b45 0x1d7c17c81e105c1 0x15844e785a102b2) (w 0x110439687690aba 0xdd421784950a96 0x134431a86651026 0x14dc29d84c709a6))) (q (q (w 0x110c22287610ed2 0x23f42f285cd0792 0x1a3436186410d7e 0x274441a44d38b9e) (w 0x27fc521893f083a 0x15242698503139b 0x19d24f3c4410eea 0xdd428184f30926)) (q (w 0x1dd42a489cc8ceb 0x19d43b749cd8882 0x19f44e686758a16 0x1d9c4f387710d7a) (w 0xf2441949cd8ec6 0x279e4f487709067 0x1d8c3b389cd1066 0x2663b287670132))))) (q (q (q (q (w 0x107417c89d10659 0x1dd44ff8a430b46 0xdd41d949cd8882 0x1dc4285876f13a3) (w 0x19044e6850309a6 0x15242f286c30c52 0x273623b84750eea 0x18d433284950a95)) (q (w 0x131c397843106de 0x1d843b485370aee 0x1afc47e841f084a 0x173c34686bd0c92) (w 0x11a41a44a2f8792 0x18408a4a4788ce 0x10cc50e83b6949b 0x1af432483c9143b))) (q (q (w 0x2872527c6c30c82 0x293c4f34a1d88f6 0x280c2404a4f8ec6 0x293a529c3c914a3) (w 0x27363b28763139a 0x190443f8a1d0901 0xf2435e86c30c92 0x27a43b14a1d8eca)) (q (w 0x1d943b18a1d0ee2 0x1dbc1ba8a22943b 0x125c291866e9447 0x18a43214a4f89da) (w 0x1dc45278a2294ab 0x1da422286350cca 0x1996212841f0ec2 0x168c17c847d0659)))) (q (q (q (w 0xd244d084410a22 0x287423b866507f6 0x1dac04c89cd0ee6 0x1d943b187750ece) (w 0x11f62e286888133 0xeca332c3751495 0x4c437849cd88ea 0x4c41964a1d865a)) (q (w 0x11cc1d880989447 0x20444344a4b885a 0x10a438886f10282 0x47c2408483088e) (w 0x131c1a6876c949f 0x1a1c40781ed0a7a 0xd643b087690c62 0x295c1b7881294af))) (q (q (w 0x1cbc3ba841f0792 0x173c5278a4b0c82 0x28bc1e486c310fe 0x1dd42d688f91066) (w 0x290c28184d286df 0x293c52583410a92 0xf242e786c310fe 0xdbe3ba836f0882)) (q (w 0x1dbc269c51b0ee1 0x279e1b789e6945f 0x1dac33a8a071295 0x110435e867d0a92) (w 0xdbe1b7877113ce 0x19d6361887f14a5 0xcc24f3c9e90ee2 0x280c4d64a078436)))))) (q (q (q (q (q (w 0x1db433289cc9497 0x190447c8537098e 0x140c23a86c30b5a 0x31c09a811494a7) (w 0x19041da8061086e 0xdd435e86c30c92 0x294c3b8850b0ede 0x1bc423a84470e22)) (q (w 0x33c12a4a538852 0x5640f082e105ba 0xcb419782b70562 0x65c2f286290b9a) (w 0xc54189875f125e 0x294c2d1881705f2 0x111c38884410e5a 0x181431a836f08ee))) (q (q (w 0x1da43ba8425067a 0x279c22184450ec2 0x1db433283b283c3 0x158a12ac7710792) (w 0x206c13dc58504f6 0xcf43528255098e 0x21fc527809906b2 0x1b0c2e788290c82)) (q (w 0x1da43b883c90d7e 0x11cc3ba83b10ec2 0x279c2218445085a 0x15fa12ac1e106de) (w 0x9f4196427b84f6 0x179431488350ac6 0x50401980c48ccb 0x206e15482bd0de2)))) (q (q (q (w 0xf2c23c86cf0cca 0xd6419e86a50766 0x1dbc1ba83fb0692 0x1da43b5850b0a22) (w 0x110c22287730ec2 0x1b0c32084470e22 0x26440d86ce88f3 0x11cc3ba811f0266)) (q (w 0x19961df89948133 0x131404c8483065e 0xbe42ae88350afe 0x21fc23c85a313fe) (w 0x1afc36186291052 0x1dd41d882550bca 0x111c3888441085a 0x2660f0836f13ce))) (q (q (w 0xeca0f0c56d0ab5 0xdbe1cb82558726 0x18d223cc2bb02b1 0x1054521481b878a) (w 0xc4c49749958b3a 0x18c4329844c93cf 0xecc021837c889b 0xd3c51c437d876e)) (q (w 0x124c279836d087e 0xfe41a4851d0eda 0x140c28585110ede 0x19f4220876b132a) (w 0x152404c87650d7a 0xc9e193853a8c63 0x1344095844d073a 0x1d843b488350afe))))) (q (q (q (q (w 0x16b447c86bf1052 0x194e361887f0906 0x134409582550899 0x194c49f85030a6e) (w 0x190422087610ed2 0xf2424185ad11f2 0xc9a12ac6c310fe 0x102448e8a430a06)) (q (w 0x1dc41e4848304aa 0x11043ba85490c62 0x1b0c43f86bf1052 0x95604c85ad11f2) (w 0x9543b284010ee5 0xd5451c42558132 0x11044e6836d087e 0x9543b686c30c82))) (q (q (w 0x2802193c0990eca 0x131c29b853d073a 0x1da427684d309a3 0x12d2318c7750ec2) (w 0x1dd42bbc54b0aee 0x13ca329c76f0926 0x194a48ec39d0726 0x18c435f88fd0cda)) (q (w 0x10942d688f9064e 0x1dd412a8475083e 0x2643b284010ee6 0xc9e315868684ab) (w 0x1c42315c5c50cf5 0x95452546318256 0xcb4440847e8ca7 0x24fe0f981d88cf7)))) (q (q (q (w 0x14743b684930aed 0x1dbc35f866d11fa 0x1dd432987730a36 0x26604c87650802) (w 0x2643b882550ce9 0x3b41c3843e8133 0x29e05380c284ab 0x15de179828104d5)) (q (w 0xd3c1a4465385ee 0x37606e82f28ceb 0xa8a4cac61f0661 0x2bc4b249cd8156) (w 0xfac1f2875692cb 0xd8c24643e5890e 0x1dac244889713ff 0x1d9a500c0990ece))) (q (q (w 0x26c23adc0990eb6 0xd0452185031022 0xfb41f28771077e 0x2643b3875b090e) (w 0x6ec4e1832c8eb7 0x124c37884f9057a 0x3343b6875f027a 0x18a421a834d018e)) (q (w 0x1af42f2864f0cfa 0x47c3ba83750d86 0x28043b588970882 0x114c3b284650e22) (w 0x1dcc04c87670eb6 0x292e117853c9363 0x4fc3678a4f879a 0x23e41a6876d098e))))))) (q (q (q (q (q (q (w 0x1dbc28d87710b5a 0x28043ad88971362 0x1dd404c87670ed6 0x20d44a0832c8eb7) (w 0x64c1b184869363 0x1d6e04c87670eb6 0x259a529c72f0edd 0x1bc415e833113d2)) (q (w 0x47c3ba813d027e 0x18a422987650882 0x1d9c500875b0bca 0x29341da40998132) (w 0x1c4406c843f06da 0x27a608f875b8256 0x23ba500c2a90659 0x26e61c389b9069e))) (q (q (w 0x26e252bc3c9141d 0x1dac21f89a50806 0x14128854e9373 0x25d402186390aba) (w 0xd3c40983b706fa 0x1c44075844b0ebe 0x26e451c80d9002a 0x146c3b883c90902)) (q (w 0x1b0c47e863f10fe 0x1dac29186bf0b5a 0x1dcc1d8872d0ec2 0x1604c84ed0eca) (w 0x146c3b883c913d1 0x1d9400285ad0c7e 0x561e484d2800b 0x541bec12b0901)))) (q (q (q (w 0x116c38886c310fe 0x1d943b380050882 0x5609b8116800b 0x14442ce44d381b2) (w 0x10fc1b6823e9373 0xa8c15486cc847f 0x3ac3af824d0eba 0x90c2698711047e)) (q (w 0x23f433e86290aa6 0x124c35f86bd0bca 0x1dc4367851d0eda 0x27a63b783c90796) (w 0x1dc421f836d1025 0x9b252cc7650a3a 0x296e15382a504fe 0xd7c41f4a5d8322))) (q (q (w 0x140c29b853b0342 0xbe418183010b46 0x29743ae824d05be 0x3643af87110896) (w 0x31c0758a3901ca 0x102c28e877114b2 0x23e443f84810906 0x16b4361888b0c7e)) (q (w 0x1cb43b087690d7a 0x1d72180c7650ee6 0xc0e121824d1436 0xc0c16f89410a99) (w 0x31c0758a390ebe 0x23f4445867d047e 0x1db424986bf0d7a 0x1dbc3b989e90602))))) (q (q (q (q (w 0x36431843018eca 0x1dc41e4875a8607 0x47c2d6863f0a3a 0x19f4181823e8eb7) (w 0x124c35f86bd11fa 0x1dcc180875b0eda 0x143b787650ece 0x1b0c43f837c800b)) (q (w 0x281c2a343018792 0x16242c885950552 0xefc1e4877109c2 0x21fc04c84410902) (w 0x4ac2f286290d86 0x1445a845b0e22 0x163b287670ed6 0xc0e08e8061076d))) (q (q (w 0x24ba0ecc05503b1 0xb042c5437d850e 0xc3c2d1475b8ae2 0xc2c2d049418a1e) (w 0xba428049e98ae2 0xe044d2850d0b46 0xbcc055826a940f 0x148c24f4a5985de)) (q (w 0x17042f881c694bf 0x7cc24f8500838f 0x3ac51c831706aa 0x168c2b880fb0702) (w 0x122428689a50b3a 0x143b284530132 0xe061b1875681f7 0x1d94229848701f6)))) (q (q (q (w 0xd5429740fb800a 0xec41d0843f1472 0x1d9422983e5090e 0x152a07dc0fb000a) (w 0xe021f2c6bf11fa 0x14229848701f6 0x97c15340058eca 0xe06160858c81f7)) (q (w 0x143c530c3150b45 0x16844d489e694c7 0x1d6c162892e93cf 0x143c29b84c50b22) (w 0x137c4f14a658a06 0x9cc259854c94cf 0x4c4114832d02b2 0x164415482cb0de2))) (q (q (w 0x14dc3ae8635098a 0x140c53289bd0a76 0x65c39687610ed2 0xb82259c51b0ee2) (w 0xddc21785f10392 0x14dc40788130d0a 0xaa41148591098a 0xf24222832d065e)) (q (w 0xb2c01880c48393 0x4c409986f10d9e 0x1d7c17c81c9023e 0xf2425988170b46) (w 0x15c4497851b0ee2 0x1c4453189e70aba 0x11042228443088e 0x187c04c876709da)))))) (q (q (q (q (q (w 0x1b0c32085cf0d1a 0x222c35f88fd110a 0x1db43b980050d7a 0x195c52841c98a46) (w 0x72428d87710792 0x8e20e4c7670b9e 0xd143ab423983e2 0x172c21943778682)) (q (w 0x1a161b685008967 0x1b3c2e7868d1495 0x1dc424383bf07ce 0xd9428d8757112e) (w 0x26f60e4876b098a 0x168c08f82f90659 0x1d5c44b850d131e 0x1a7a3abc2a90ed6))) (q (q (w 0xd8c246811f027e 0xaa42e7861f0eae 0x146c3b880990b22 0x24ba0e4c1c9137a) (w 0x1dc234fc313062a 0x26426d87579026 0x1b0c320876706ea 0x26f600281c90ede)) (q (w 0x26f43b684930969 0x1dbc3b986bf0cda 0x1d5a4dec4c50392 0xb1c50e47578a3a) (w 0x153416c824d0eba 0x16242c8855d0552 0x13e428188170ebe 0x1d5c3b6849309e6)))) (q (q (q (w 0x187c32088fd0cfa 0x173c36186bf0d7a 0x7243b783750ee6 0x26f404c8767000a) (w 0x1b0c3208756902f 0x140e4876f06ea 0xbdc3af47578ece 0x15742a6824305b6)) (q (w 0x13e406381bb0b12 0x193c47e867d086a 0x124c36186bf0d7a 0x26f440b87570eda) (w 0x1dbc1ba87730132 0x121a3abc0050392 0x19041a6889713b2 0x1dbc1ba876b0d86))) (q (q (w 0x1d5e3ab80050392 0x79c26c83270a11 0x13e41ae83990a66 0x19f41d984b509e6) (w 0x1afc35e86410cda 0x1d5c3b684930d86 0x1da40e4876f06ea 0x1dcc00280990aea)) (q (w 0x7260638116800b 0x27da193c5690701 0x8dc2a34381916a 0x120228ac51509b3) (w 0x140c2cf47578cba 0x18c634f8630902f 0xbc24dec3a50691 0x18c440b49d984c2))))) (q (q (q (q (w 0x195c34684810a6e 0x26a43b383c90b9e 0x142b38589098a 0x144c2cf46318132) (w 0xd2428889f6902f 0xffe1ff88b513cf 0x146c1ff8a530ec9 0x1dac318877109c2)) (q (w 0x26400285670b12 0x16840ff837c8c63 0x1634318844113ee 0x26400285671352) (w 0x18c6425853c86fb 0x159c425c3650b11 0x2640028193143b 0x4dc08c400586fa))) (q (q (w 0x31c066871100f6 0xdf603d811a8133 0x27ba525c07b0231 0x14d41984a518682) (w 0xd2c4fc89748a6b 0x147c3b7876d0926 0x1afc47e85250a52 0x1dcc00287630ed6)) (q (w 0x298e20a834894a7 0x1c603b807111dd 0x152c2a982750ac9 0x50402d810680ef) (w 0x28b60028a2c820f 0x12d251dca3b0691 0x28f41a44a658cda 0x197429d4a3d916a)))) (q (q (q (w 0x14292876294d3 0x1d8c28f866e94d7 0x1dd43b68493000a 0x29ac516876f0ee6) (w 0xd042354a5394a6 0x8a411685c494db 0x9c6138860094df 0x1ac613086b11319)) (q (w 0x1624516836512e9 0x294c3b587750ace 0x10c4277866e94e3 0x1dc43b684c70a6e) (w 0x1b0c32785cf0d1a 0x19be063811c89df 0x1b3c202843300e2 0x29ac3b784ef07b6))) (q (q (w 0x1d8c361864f0ee2 0x10043b28a2d000a 0x1c6529876714e2 0xbda277c28104cd) (w 0x147c038426584ca 0x1a9a038c0050ec6 0x10942684a2d8c6a 0x2644084a6b88ea)) (q (w 0x187c327887d086e 0x143b185cf0d86 0xd142888a428133 0x137c165859094e3) (w 0x137c162858a94e7 0x159c412877494eb 0x19a425a48258aba 0x29ac24b868d14ef))))))))) (q (q (q (q (q (q (q (q (w 0xadc2e24497898e 0x1a7c2ae81970b02 0x140c28285a30b3a 0x173c414868d0a6e) (w 0x1dc426384970d7e 0x294c2a484410e5a 0x18dc23a84470e22 0x109445e85e70eda)) (q (w 0x111422187690ec2 0xb7a0cbc0710ece 0x1af404c888b085e 0x156c17c875f0486) (w 0x294c22085a1139e 0x1dc4141876700e2 0x20940cb877480e3 0x146204cca530ace))) (q (q (w 0x2640384197868a 0x1d8c29285290a3e 0x1612038c765000a 0x20a430f84830a6a) (w 0x1b0c35f85cf10fe 0x1c42008a528133 0x125e32e853c80e3 0x1c229ac3db10de)) (q (w 0xbc2038c7671406 0x172c170453790d6 0x1a7e1a588968b97 0xddc396c8a5090e) (w 0x1c400287630ed6 0x1c62298486800b 0xd223b4c5710b19 0x16e43b348258832)))) (q (q (q (w 0x280e2db8004939f 0x16542c44a538ee2 0x11742a2859c94d7 0x16243b589830ade) (w 0x29e63b589830ade 0x159c3b984930071 0x1dbc2c483750aba 0x147428d84e10eda)) (q (w 0x225c2208a030ee2 0x144e784870ed6 0x144db87650ec6 0x280e2e682e08edf) (w 0x1dbc53c85b70ee1 0x144db8005139e 0x26de2dc80048edf 0x1dbc2db851f0ee1))) (q (q (w 0x1c43b3476f800a 0x163b780050b72 0x260a038c9b70ecd 0x1dac0388a5307f2) (w 0x167a002c0050ede 0x29a4437407183f6 0x334219476b87b6 0x26de45c85808edf)) (q (w 0x17c62e085f10395 0x10ca4e7c1d305e5 0x17a2529c657110e 0x67c0f5839b081e) (w 0x1cca0cfc0f701ea 0xaf43c641eb81a6 0x7ae06a81ea8737 0x19ea207c1d705ed))))) (q (q (q (q (w 0x17022f4c429057a 0xd2233dc21d043e 0xcb2534c46308be 0x56253cc2fb056a) (w 0xbda53dc21d043e 0x1cca53ec2f30502 0x2c3c18011001e 0x2a0618882f294ff)) (q (w 0x462541c0ad087d 0x2a1e06b8a858272 0x2a2607380e30e65 0x29fa13dca2d04f5) (w 0xdac00f4a2d8f06 0x46a00fc09d036e 0x2ac177436b804e 0x248c11f4a7f85e6))) (q (q (w 0x1a6c2a5423f8cfa 0x2a2e2ae858e8d37 0x18e2546c28504d5 0x22c410446398bc2) (w 0x17fe2ff820a951f 0xfca548c5250fbd 0x21dc43e4a938742 0x10fc20989bc90ef)) (q (w 0x2a5e16382a2952b 0x1f404188df12a5 0x254a54cc9170236 0x245c03e80830806) (w 0x3a408e4a9b8a5a 0x245c4228953153b 0x1f8a54fc52d1536 0x154a550c24d0802)))) (q (q (q (w 0xbfc16f4aa38926 0x2a962a986a10b9a 0x2a8420089310926 0x2674295895f0b56) (w 0x3ac3ca80c70a4e 0x2a6c08e80d90e3a 0x2452550c52d122e 0xa9412189158552)) (q (w 0x24cc0c68aa7854e 0x31c54c811f1542 0x36438e80eb0f2a 0x245c54d8a9f023a) (w 0x10041364a998a5a 0x16ac5524a9f854e 0x26744988493049a 0x14ac293840112be))) (q (q (w 0x3ac06c87910e32 0x11bc041811d018e 0x1cfa550c9171532 0x2a8454d8845153a) (w 0x2a6654c846f122e 0x245c07480e512a5 0xa9413f8a9e953b 0x3ac54e818d054e)) (q (w 0x245c54d8845023a 0xa92422ca991266 0x14b44224a99831e 0x46c0568898908b) (w 0x2ac4bc4899822e 0x184e30982e09537 0x2a7e17f812710f9 0x19aa550c12d1055)))))) (q (q (q (q (q (w 0x21408d466b81d2 0x19ae44c81170cd6 0x2a9608b80271539 0x17d2335c66b0236) (w 0x1cdc34581c305fe 0x4cc08b80eb01b2 0x169c35c80130d56 0x18433588990b56)) (q (w 0x237c042807b00fe 0x211403d8525132e 0x2a94335846f1132 0x3a408c466b8236) (w 0x70c249894c9133 0x5e429286ab129b 0x233c39985290cbe 0x28e439b84010cc6))) (q (q (w 0x31c07580e901ca 0x25360bc894c9473 0x58c0d3826d0545 0x1df2552ca5b11e6) (w 0x1f444518aa5129a 0x31c2a485250a52 0x39c23687930eca 0x25364228a391192)) (q (w 0x70c2d582ff05c1 0x2aa6422846d0eca 0x2274555c223040d 0x70c0bc8aa90c2e) (w 0x14a43e887d31146 0x31c2d585250a3e 0x1c6c422846d0eca 0x28e4236879301aa)))) (q (q (q (w 0x2a9a556c0e7108a 0x2abe0638aa7823e 0x5bc55485bd0971 0x16f6063866b155e) (w 0x131c3eb856712e9 0x1f4c453834b0b7a 0x14a43e8846d1146 0x2ab43be85250a3e)) (q (w 0x1c6c3c9894d0faa 0x232407380d508da 0xa922dec8451472 0x208425c816f122a) (w 0x31c08f855712ea 0x90c25887e10cd6 0xb8c30b88410696 0x1d9c0e185ab0486))) (q (q (w 0x2a944bc80c7108a 0x12c406a871d114e 0x232407385bd0f2a 0x1d9a30bc8451472) (w 0x1602453c8450446 0x159c3f288b71042 0x1f8c2d3855b0aba 0x20a41718243126e)) (q (w 0x81c2fb85f91116 0xa0c30b877f02f2 0x31c2d584ed0386 0x232407387950ece) (w 0x1f8445388451472 0x16f454884b10b7a 0x5ec0b9891a8b7b 0x228c28f85bc8bf3))))) (q (q (q (q (w 0x2b44228a390a52 0x167c1d4846a8b7b 0x124c2a546178b42 0x16f61a985bc9147) (w 0x81a45bc9230a9d 0x93414b48c99162 0x253629487e8922b 0x246a50fc223143d)) (q (w 0x47248dc3370942 0x11bc3ed45bd8b7a 0x10044984a398f7a 0x184416f824d1523) (w 0x169c17f832f0c3e 0x31c335811f0b56 0x36438e80eb0f2a 0x16f408e88a7122e))) (q (q (w 0x147428d8282914f 0x5e42e38a909553 0x146c28e899d12be 0x1e54422899f122e) (w 0x3ac422899f00ce 0x24aa2e3c7b9122e 0x4ec37e82ff055e 0x16ac2d385c70db6)) (q (w 0x1e54063866b023e 0x245c06c871d01d6 0x2a4628d899c8b8f 0x229c3f085c70386) (w 0x3ac3ca8845133e 0x171e2de8917023a 0x1682453caa70cd5 0x82a553c281050a)))) (q (q (q (w 0xa44534aad80ce 0x171c4998795114f 0x3ac54e80c70e3a 0x16f448b811d01b2) (w 0x2abe422852e8b8f 0x31c23788a70f21 0x11bc38c80eb153a 0x245c08e80d90b8e)) (q (w 0x14744af48a78b7a 0x185447e85530926 0x21144cf81c3126e 0x10044988a91049a) (w 0x24cc2378791122e 0x168c49f85008c2b 0x28e41a783490a1a 0x100424f83f90876))) (q (q (w 0x31c54e8615155e 0x3a42e388a7087a 0x16f448b811d01d6 0x257a21ec4b1108a) (w 0x47454e843d06aa 0xa1c166443d8b7a 0x1f0a2dec58d1352 0x154a2e3c7e108de)) (q (w 0x124c49c85f71246 0x2a940128a5a8bef 0x146c40f85c68c2b 0xa5c4ce860d1082) (w 0x16ac49a89610c16 0x267c4af817900c2 0x100c30a8933049a 0x10f42008931108a))))))) (q (q (q (q (q (q (w 0x1142453c95b122e 0x248c1a4854f06ca 0xa5c4ce8609134a 0x44403085ab0c16) (w 0x257c0bc83f91472 0x1854499824d133e 0x100449888450806 0x256c48b843d0cd6)) (q (w 0xd942c84609914e 0x70c2fb460b8692 0xaa430589a5133a 0x24cc12688a70c12) (w 0x444030895b0c2a 0x257c51c8845133e 0x1004498840307f2 0x17de48b843d0cd6))) (q (q (w 0x265c110846f0db5 0xbe44a98073065e 0x8fc2d180530c42 0x169c22c8511087e) (w 0x267c088811f0b56 0x8fe3358917108a 0x14421f859905e5 0x1624013895300a6)) (q (w 0x28e4088834906ca 0x10f4335840307f2 0x8fa304c5f7122e 0x26944ce852f0926) (w 0x257c08888450c12 0x19ac20089310806 0x14ba11fc917087a 0x4444d2845914e2)))) (q (q (q (w 0x10f43358401108a 0x10f2304c23f122e 0x1acc2cf460b804e 0x13f617982f109fa) (w 0xe642af8561107d 0x153c0b984a503ce 0x82c40a85390a7a 0x19a434c88f90486)) (q (w 0x187c31282f7105a 0x17d4197814b0376 0x2abc27e82f90446 0x16ac2d385c7098e) (w 0x267c0888061023e 0x1004498895f108a 0xd6411f89350bee 0xfe451c86090692))) (q (q (w 0x8fe335843d122e 0x3c48181af0185 0xa0418781470a8e 0xbcc22d81050b36) (w 0x14c028843f05ee 0x2114305895300da 0x8fc2fb84030222 0x18241a4836506c6)) (q (w 0x10f448b83f91472 0xd3445a41af8cd6 0x14c0d7843f1472 0x19ac21e89170222) (w 0x100c1aa8952847f 0x6be48b81af047e 0x6ba11fc36509cd 0x10fa0d7c43d077a))))) (q (q (q (q (w 0xb721dec0d908b6 0x22c42e68207053e 0x139e0bc87dc887b 0x171e246845f1149) (w 0x1f4228bc5170b45 0x2c407a45f78926 0x124c2a640b18192 0x182e2b389a28c13)) (q (w 0x1b04287830f0b3d 0x16242b9827f0956 0x156c057858d1352 0xf3429e466b8ace) (w 0x229e2fd820c908b 0x1dfa457c179115d 0x35c08b44e789ce 0x245e11185389207))) (q (q (w 0x1792498c5b51389 0x222421a493392b2 0x22262d585a9088e 0x1fd4007800b0cc5) (w 0x3c0058736926b 0x20c08d49378f32 0x86429581949273 0x24fe1ba8888832b)) (q (w 0x101a4a9c0e705e5 0xa9a4acc43b0826 0x38c08e495b831a 0xdd41e5888892bf) (w 0x28124cec12912c3 0x16ac2d483cb06ea 0xa9c0558116933f 0x195c31d8302934b)))) (q (q (q (w 0x159c13549c58902 0xbba502c2ef0b3e 0x4ec44a4a39850e 0x2a7622387569523) (w 0x21e6030899f10f1 0x12724cfc30f14b1 0x148428c495d92ba 0x16842cf81db0752)) (q (w 0x14840ed487590ea 0x10642d181f50a32 0xa9a52cc875068a 0xd440444aaf815e) (w 0x2ac60068009023a 0x2ace17b81d112c9 0x23cc08b813b1561 0x2ac655780090586))) (q (q (w 0x2ad617b821112bd 0x12dc24985270f39 0x8bc29e868d0cd2 0x1e84290879f098e) (w 0x1e8c2d483cb080a 0x47255bc3190f36 0x2adc3ca485f90be 0x1e43698117027a)) (q (w 0x2ad442f8791023a 0x5bc14e8ab1031e 0x217e1638319155e 0x474041807d119d) (w 0x10fc3b24aaf90be 0x2714558c441088e 0xf2c01388ef00a6 0x4f438886cf0ece)))))) (q (q (q (q (q (w 0x45c08f81350276 0x1ae43b185ab0b52 0x474557831d10be 0x21e4293878690bf) (w 0x21e618d882f088e 0x21ec43c84030ef9 0x4ec04187130da2 0x45c08e811f026a)) (q (w 0xc6c42f882f063a 0x21e4322877e90f3 0x28e242fc31b10be 0x14b43bd487984fe) (w 0x31c0ea878712c2 0x236454886d1023e 0x2a244178939027a 0x3ac3be80d70e26))) (q (q (w 0xc6c42f83190eee 0xc6443c8776938b 0x86251cc9c50636 0x2812557c1ad034e) (w 0xccc29d82f90a06 0x198432d862911f2 0x1e2411783db0902 0x28e455782cf0a42)) (q (w 0x1b4446c8447138a 0x24e4548811f027a 0x35c041877d0e26 0x1ddc54480eb01c6) (w 0xaa42d585a9105e 0x196e42f831b0632 0x27161e583db0f85 0x2634502c95d0b3d)))) (q (q (q (w 0x11042ae85a49473 0x21fc41484810b02 0xf6c29e86950d1e 0x1e6c3698795098e) (w 0x4f451c87a30f3e 0x7ec1188939023e 0x864295821b03ee 0x16ac2d4818d0a42)) (q (w 0xb1c15f83190552 0x25843c946958cb6 0x1e743c886d30e2a 0x31c07380e91473) (w 0x38c0728a38956b 0x25844684a39818e 0x1aac39f868b0e6e 0x31c55a8a390026))) (q (q (w 0x39c071874692c3 0x4f44b08a398f2a 0x46c08f81350276 0x14f24b0c5270a5a) (w 0xf6c09984470eae 0x1b4c38a8793098e 0x3943d1879f0f36 0x16ac2d480e301a6)) (q (w 0x2a743c947578632 0x354074853d0e2a 0x1cdc26383db0266 0x1e8c3cf879b0da6) (w 0x1d5c18c85ab0b52 0xc6434a89608eaf 0x2b442f469590be 0x1a54041807d02ba))))) (q (q (q (q (w 0x39c01388ee8d2b 0xc7442f886501c6 0x272c24049618d2a 0x10cc44386571522) (w 0x1d8a4e5c5ab0b52 0x111c09589cb06a6 0x1c444b08a350ece 0x39c07180d711de)) (q (w 0x1a5450488650eca 0x1a5642f80c7063a 0x63410c85210481 0x4ec49b80e7119e) (w 0xb0c15f811b015a 0x38c3cc801092c3 0x258404188ce9397 0xb0c4e5893701ce))) (q (q (w 0xc6434a892f057e 0xb0c15f885f063a 0x286c0a946958cb6 0x154071896185d6) (w 0x4d420080ee9397 0x244ad893904da 0x2b44674a09857e 0x272c4328a09153b)) (q (w 0x217c32d869500aa 0x1a5624c855a8cb7 0x101c47482d50516 0x196c1ab834106ca) (w 0x21940c781a7001a 0x14b454e80e9053a 0x10a4375485f90ca 0x10a437d4ab58e56)))) (q (q (q (w 0x7dc0384ab78fae 0x8642ab8319126e 0x296c13f8865155e 0x13c02a885f054e) (w 0xa9a038ca9d001a 0x1f446780af042e 0x238a038c071023a 0x217e2d585a90796)) (q (w 0x2192471c3db0d5d 0x149c0ee407180e2 0x69c43280830432 0x24de0038161035a) (w 0x1d9c3b8812f11c5 0x1dd437886cf0eda 0x7d41fb83ae91c7 0xfec0ee838d02d2))) (q (q (w 0x86429085270a5a 0xfec1c683ae9573 0xfdc0b481fb0a4e 0x3e41a78ab90482) (w 0x1c0a380fd01b2 0x4dc041811b023a 0x14b420080ef0272 0x296c08e811b0a42)) (q (w 0x24dc432818d0106 0x196c03880070012 0x1e54223871480e3 0x1c6038885c81f3) (w 0x20c03c807d0025 0x1c441e811b0483 0xebe1e4893e871b 0x21d21fbc3c91111)))))))) (q (q (q (q (q (q (q (w 0xa2c143887903aa 0x1c4120811d01ce 0xdd41fb877e90eb 0x1df43c38789027e) (w 0xc6c368877b0e26 0x2abc29681d50a42 0x47c32d8875059a 0x47406b80eb018e)) (q (w 0xfde1c680710482 0x1fb437182310d81 0x1fc41d787da90eb 0x1b043de87cd0e42) (w 0xebe08f813f0462 0x1b7c1a789ef080d 0x14b416a8875075e 0x86429585210a4e))) (q (q (w 0xa9c13f82eb155e 0xfdc467818d131a 0x31c07380eb01ae 0x1c432d8241023a) (w 0x84417b438d871a 0x1b421d7c25f054e 0x1e41d783f78636 0x1c41c680e3023a)) (q (w 0xebe041811c871b 0x3ac1d7840302a5 0xc6c3c3487583a6 0x10c43a5864c9113) (w 0x24de10a811c8e97 0x235e07188cf11ad 0xf34326863f0765 0x14841ba8789086e)))) (q (q (q (w 0x22243be852d0ef6 0x21d40ea838d0b56 0x235c4ad831b00e2 0x24dc17580c703a6) (w 0xc6c43d41d580e2 0x46c1c6c2030106 0x21e41664875907a 0x1c40ea838d155e)) (q (w 0x27d4203438d8cb6 0x14ac290834f09d2 0x2abc075826105aa 0x20c1d7895b10f2) (w 0x75446a838d119e 0x1df21c6c65b00e2 0x2bc17b487b8636 0x7541c680e3126f))) (q (q (w 0xc7449741d580e2 0x38c01488ce871b 0x1c414e82f701ce 0x51a497c1d5105e) (w 0x27be32d893f8622 0x27bc243851d07e9 0x233c036807f06ae 0xd041a28413004e)) (q (w 0x45c07d898d080e 0xa9c03882e7023a 0xe324f7c1d5105e 0xa9c13f82c5061e) (w 0x25bc21f4ab9905e 0x2ae416a816508a6 0x196c15382e704fe 0x1cc4674ab9905e))))) (q (q (q (q (w 0x2ae449f4abb80da 0x2aec08b89ef07f2 0x3ec15382e7023a 0x75441780710cb6) (w 0x27be01388ce927f 0x24bc49f811105e5 0x39c4f74ab980e2 0x24bc07d8ab9022e)) (q (w 0x2ae603881d5105e 0x3ac203831d06ed 0x474417898d01f6 0x24bc0ea80711572) (w 0x124c1e48a2e86ef 0x23f432b85530902 0x111c219864b110e 0x1dcc3b187110ece))) (q (q (w 0xd5418e876d0eca 0x3ac06b88cf06a6 0x47408f80c701ce 0x26342d585a90236) (w 0xa9c121807101f6 0xddc0ea882f125e 0x45c08781468ecf 0x9c46780e70092)) (q (w 0x28be55d84170826 0x101a55cc0eb05e5 0xddc3b38ab9145e 0x24bc4c680fb127e) (w 0x754417865b00e2 0x1d9e02889ee86ef 0x97c55989110719 0x38c07d81a7105e)))) (q (q (q (w 0x24be03881d5105e 0x20bc1bb87670239 0x25823b3c92f03aa 0xddc497876701ce) (w 0x1c60ea8071105e 0xbc20eac0270239 0x22408e437784d6 0xdde48883768ecf)) (q (w 0x39c08c805105e5 0x24fe13582f6925f 0x1e124b0c5670b3d 0x83c43c49ef8926) (w 0x2ace1d48518945f 0x1bba55ec30b05dd 0x21d44174abf907a 0x2b0618d878490eb))) (q (q (w 0x1c4a561c31b1459 0x2acc2d04ac58636 0x1d410c4ab38b3e 0xd2203ac235030e) (w 0x26f20c3c3e707da 0x37c21f42358832 0x5c0154419870e 0x17440ac402b86c2)) (q (w 0x23c04881e50056 0x7962b384068057 0x12022e8c34507e5 0x131c29c49bd8792) (w 0x151a564c223158f 0x8d42d14acb89c2 0x147427542358b3e 0xc6c4ef4acd8a8e)))))) (q (q (q (q (q (w 0x2b3e23981af0b72 0x121a568c1ad0a8d 0xa1c2c54ad39306 0x169256bc57115ab) (w 0x10d256ac57115aa 0xfbc1a44ad986ea 0x1a6e34d84b495b7 0x2b76203800906ad)) (q (w 0x13d256fc3130b41 0xc542d24ae18386 0xabc5154ae3948e 0x16b2572c1310b72) (w 0x2092421c4931086 0x12344c7848906d2 0x2b9e057826c904b 0xfd2574c2850aae))) (q (q (w 0x233a575c341068a 0xebc151807d015e 0x38c4674aed823a 0x1dea577c11d01ce) (w 0x39c46b4af18636 0x14b457848d7823a 0x1e241e4877a95e3 0x2bd622a848895e7)) (q (w 0x27f24acc0ad12b1 0xfa428a49fd8956 0x1b0600886c08a2b 0x246a53cc31914f1) (w 0x16d44de491b829e 0x2b262d78ac8937b 0x2942511c5b91445 0x2452e4a51868e)))) (q (q (q (w 0x287e18d8a1e94bb 0x2b8a412c4ab1049 0x16bc4234ae382d2 0x1a062388680908f) (w 0x17a2419c5b51065 0x16d43b545e98b62 0x17d618e85f48ed7 0x17e248bc5b5122d)) (q (w 0x128c26745f98292 0x238e0d788e2899f 0x277a572c31b15c9 0xc7c21e49df8b72) (w 0x10f623789bc863f 0x287a4dec459140d 0x11bc4194a078b6e 0x1cbe238872e9067))) (q (q (w 0x28222f4c1310bd1 0x16bc2684a09800e 0x287e0668a5289a3 0x296a529c2ff0519) (w 0x7bc41f4af7831a 0x2bee24984b695f3 0xa8a518c0071461 0x244794afd80e2)) (q (w 0x20c33b4aff84da 0x2c0e08d8a191603 0x462582c9cd022d 0x2c2603e8b0781aa) (w 0xd1420983f5090d 0x18ac26b4b0b8682 0xa940c681508c57 0x1b6c1e687b8961b))))) (q (q (q (q (w 0x2c4603c886c961f 0x2c4e3ff84c71019 0x2c563fd84c7100d 0x2c00780110d45) (w 0xdd427c4b178ff2 0x2c6e28985a29633 0x2576289895d102d 0x55a426c84d0121)) (q (w 0x12a4005800f0022 0x2c7e12b86c0963b 0x3c590c01102a1 0x18762f1861c9647) (w 0x10fa592c4c70b01 0x297c2804b2781c2 0x2ca613082ee94bf 0xa8a595c0db05d9))) (q (q (w 0x2c7c1514b2d84c2 0x25642d04b2f8312 0xbe41774b318d66 0x28140cb849c9667) (w 0x15bc2c641979566 0x2cde01282a4966b 0x28121b4c3690b21 0x2c7a59cc19703f6)) (q (w 0x2cee15182a50316 0x2c7259ec3f915a5 0xbc259fc2c1058a 0x184c1044b418616) (w 0x6bc380869e8c27 0x1a7c22989888d3f 0x44377469f835e 0x1c040058701001e)))) (q (q (q (w 0x26ce4d985a09687 0x2d16008800b02a5 0x44007800b0e7d 0x5e43bd4b478f7a) (w 0x21940024b498f7e 0x2b8434e854c9697 0x162a34ec24d0926 0xdd43e44b4d8ace)) (q (w 0x225c2444b4f8f72 0x210424984ba96a3 0x5e412682970c1a 0x19c3e2460d8642) (w 0x1ddc0e1878696a7 0x2d5e2d88a0e96ab 0x1c242d884291359 0x1d0a5acc1af0fc6))) (q (q (w 0x2d6e3458747088e 0x3c008800b0e8d 0x2d7e2d8883896bb 0x4a48ac3191229) (w 0x1f6c5ae4b61801e 0x44005865e96bb 0x24d25b1c7e9001e 0x17f41da49358022)) (q (w 0x23242f245fd8412 0x1e340bc88009193 0x276e18c89da96cb 0x20c425b855d1315) (w 0x20a4442866d0b02 0x2d9e12e81e09317 0xcba5b4c1d11651 0x2cbc1524b6b8446))))))) (q (q (q (q (q (q (w 0x2db62b888ec965f 0x20962c688250b21 0x12ac2c44b6f827a 0x6b411d4b71895e) (w 0x16dc2d9880a8477 0x28ae1588a2a96e7 0x2dd616482cb168d 0x14044de852703b1)) (q (w 0x26f609e848c83b3 0x10d24b8c16712e1 0xaf451145cb8b96 0x2de653786a896ef) (w 0x271a5bdc053119d 0x6c0c149c7884a 0x6020c1c2070412 0x17ac0c1401d803a))) (q (q (w 0x1e408c41818b82 0x141e1ce85068307 0x26125bec94909e9 0x280c2f24b7f81aa) (w 0xf8e1f1848c9407 0x1234244845f030d 0x2e0618c85ce88bf 0x17025c1c4470edd)) (q (w 0x15742a745eb8bd6 0x253e18c894e970b 0x253a5c3c5670b41 0x2c925c4c61f0c22) (w 0x111c5074b8b8b5e 0x7c2a34b8d8632 0xc640e18932803f 0x2ab60bc8aac9267)))) (q (q (q (w 0x17042f384950aa5 0x126e24d866a892b 0x16822f3c1bd040d 0xfc42454b8f8ad6) (w 0xfc45134b91827e 0xfa61f48ada944f 0x9c256dc1c305b9 0xc6417082dd0146)) (q (w 0xa2c143859e8147 0x2e4e12d81e084e3 0x16042c2840d0ac5 0x11f623e8508972b) (w 0x14225cbc3950a11 0x25425ccc3950d12 0x614152495186ea 0x2e760a284889737))) (q (q (w 0x1c4a309c1c30c25 0x88449d4b9f8562 0x3760e980dc9743 0xcc25d1c2331011) (w 0x2e96156822b8456 0x1b92184c61d0611 0x18764e286d70792 0xe6e494839b0de5)) (q (w 0xa324e2c31d0de1 0x3c5a24ba78446 0x15c4164858c968b 0xd2428885a29753) (w 0xc2c5ae4bab948e 0x142c3714bad861e 0x1fd449a4baf8dca 0x17d603385f4926b))))) (q (q (q (q (w 0xc3c58d4bb18442 0x1ba415886d09637 0xcbc19682211767 0x279611189e4976b) (w 0x23ba5dbc1510541 0x197421e4bb9863a 0x19744984bbb93ca 0x107405c465d887a)) (q (w 0x125c21e40a5814a 0x2684169441d8792 0x10f44408852892f 0x112c2248636977b) (w 0x1e9c39787ae977f 0x2f0e15485909783 0x2f163db80cd0e31 0x15fe25384a30afd))) (q (q (w 0xadc15d82fd02b1 0xf5c169828d0c6a 0x5bc15482a4978f 0x2f2e10583311793) (w 0x10d25e6c0b90181 0x1af450786490722 0x26844294bcf888a 0x16e02d810c9343)) (q (w 0x2d060078b1f1681 0x2d86005801116c1 0x802142c2850d81 0xc5402d4bd185f2) (w 0x2ede0aa8bb680b7 0x201a5e9c445107d 0x138c2c8492d925a 0xd5a5ebc2cb17ab)))) (q (q (q (w 0x9cc4184bd9800e 0xc3c5b44bdb8612 0x2f7e17f86c897bb 0x2f86287831512c1) (w 0x2f8e2d982231455 0x276a5d3c5b7174d 0x4cc3644be5849a 0x6440ab4be78256)) (q (w 0x15a42c64be98506 0x255427b45698592 0x16e4099828c97d7 0x2e7c3954bed863a) (w 0x1dec15887c6973f 0x28b41588b1697df 0x2c008868a97e3 0x137c2c54bf3801e))) (q (q (w 0x44c33b42cb8596 0x4ac21e4bf592ce 0x2fe606a811297ef 0x19da5fdc45b0b45) (w 0x2ff6007800b0022 0x1b5a5ffc12b0e31 0x4ac5294c01846e 0x1e9c41f4c038b72)) (q (w 0x20fa602c7cb0e82 0x301e3a887ef0f62 0x15ca010c1a90041 0x170a0d4c55b015e) (w 0x2d12067c0cf01a2 0x5e457d40d183e2 0x200c59288069813 0x70c4034b258ff6)))))) (q (q (q (q (q (w 0xa3c2ad4c0b8f46 0x1e7c0e18802981b 0x29e05382a2981f 0x1d0a608c1310e0d) (w 0x304e008800f0016 0x1f1a5fec7f117f9 0x20e260ac6f90852 0x1f346094c178792)) (q (w 0x306621487a29827 0x2d8260dc2c10ed1 0x306437a4b618dbe 0x30541e488269833) (w 0x3076239847f0902 0x19c36c4837906e 0x49438c4c1f8f6e 0x4943934c218df2))) (q (q (w 0x1b0446e4c238e0e 0x9ee208827a984b 0x309e3e283cb0dcd 0x30a652d8191119d) (w 0x1d4c52d80291549 0x3c0058b209857 0x243e2e7890e9643 0x30b63db84470e31)) (q (w 0x1272617c4c7121d 0x30ce2d08c31882a 0x9ea07cc0f90f25 0x211c35683cf07aa) (w 0x131c2e78b5f135a 0x23ce01488f284f7 0xa92318c4c70c61 0x2fca57fc2a315fe)))) (q (q (q (w 0xe145db4bf38e42 0x2cde59b8bb6986b 0x30de08b811b01aa 0xa9244cc06d1131) (w 0x46a61ccbb70322 0x20cc6104c3b9576 0x1d9a419c9ad1846 0x29746148351015a)) (q (w 0x308e4868c3a9843 0x30a637480670f8d 0x2925a9cb530dcd 0x2bc441740a58522) (w 0xb7e18c82de8523 0xb8a170c31905c1 0xc6416e42e38632 0x218e18c886285bb))) (q (q (w 0x293a4e8c47113a1 0x11b45c14a4f8b6e 0x2bc609b8b7e88db 0x271a429c5b710a5) (w 0x16bc563446f88de 0x184e18c8612938f 0x2e92169c31d05a5 0x11745054ac78636)) (q (w 0x2c0e2908b029417 0x2572315c4a30c55 0x52c0e3495d82ce 0x172e18c85ca838f) (w 0x2e82283c4a50a0d 0xc844574b83863a 0x2e861908be2915f 0x277223ec4a508f9))))) (q (q (q (q (w 0x16d429a49dd8632 0x28ae18d8a2a8a6b 0x2ef2122c14d0489 0xc645014ba58b72) (w 0x294e18c8a529407 0x214a015c14b0055 0x16c42374853863a 0x2b662388ad888df)) (q (w 0x282a56dc31915b5 0x16d420e456b8ad6 0x27962db89e4883b 0x28aa505c5b31705) (w 0x16dc5dd4a2b8b66 0x2e9618e8ba49707 0x10ca0ecc50d03b1 0xf2c1da4bbb88e2))) (q (q (w 0x17461a085d0977b 0x2f8e1d483a50a8d 0x30f6088802915dd 0x20fa61fc4c70a69) (w 0x30d421f455f8abe 0x2b9e57382a2986b 0xb7a620c0cd0e49 0x2c1459b4c438b9a)) (q (w 0x2cde08b811b009e 0x30e2622c4c50a8d 0x2bc43a34c47960a 0x297c29283889893) (w 0x1c8c06687ce9897 0x313e12f8154989b 0x1e6c3698c3f0f29 0x18d261fc3190f3e)))) (q (q (q (w 0x1f457743d987b2 0x97c1528b0d031a 0xf62628cafd00e2 0x2ad438e43d987a6) (w 0x45c50c80ee956b 0x25fe4bf818698a7 0x121a62ac1c313b9 0x111c3eb4c578776)) (q (w 0x316e0b7881e98b3 0x238a62ec071166d 0x2714239831d057a 0x906099824091c7) (w 0x269262fc1310de9 0x25e2455cb051156 0x235433b49a584be 0x46a630c65b11ee))) (q (q (w 0x1dc2631c11f0482 0x4ec41e4c65863a 0x31a603c89ba98cf 0x296a635c90d18c5) (w 0x30fa636c2a7015e 0x197a61fc6d3045e 0x1c8c37088ab15e2 0x31c6578867698df)) (q (w 0x31ba639cc690c39 0x11ec09581330c62 0x2ee223dc223023e 0x31be08e806d134a) (w 0xf243b1807b15dd 0x4c415e88e30d5e 0x238e18e876d138a 0x14d640885350d9d)))))))))) (q (q (w 0x2ee463ac0e7022d 0x14d263bcc670276 0x238c63b86cf0266 0x14d618e876d098e) (w 0x204420e8ab10e21 0x13c029811f026a 0x31744678c77119a 0x10a44e289a515de)) (q (w 0xc743b684c70a6a 0x1c461308afc8a6b 0x1db6179830f1681 0xc44471c079028d) (w 0x38c178811d022e 0x1563 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,95663820357678),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,10537353361),(14,10847144907794660253719),(15,596758433233548811791408177292),(16,126455515504777),(21,24846642993039092099235815724867576661325478240270),(28,35063091961365645966925898),(45,8117346603139205382289),(56,1515583),(58,788223404620783751),(59,13726043988680449474644),(76,2596448044912654372142095236792352),(81,52174511276858908223245567086349860904),(82,134700644655253),(83,7822248250200070234248),(88,703177750965524787600633831443),(103,122407096840672632358789126),(104,1026919682966642856),(110,846779546028187787),(124,8265123232005697019962),(125,102816619479187),(130,121508719665298),(131,56825896802486888877424785),(137,84672664182923),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(182,194621209362531),(191,10846928735012546469894),(192,3367551376800435427685103380448792050972033058),(193,96218006110353),(195,1026944424327389329),(201,1094498417932353582),(202,55012618834602977764950150),(203,74962330121231250302075052),(207,212523165492200682788326650029407069528578917757329434),(212,9003105606937009922230),(215,1835103),(226,2170465435547780508135207559380998),(227,247605539200129040543652315146),(228,1310747),(229,10994736881380184383498),(234,1261703),(236,71032730817081812624703643),(237,1053937981860438154),(238,1053944578930204810),(240,133605830860978),(242,1121531012021125266),(245,819741454247182390),(274,8264925050529462878257),(277,96718788214907169595981841),(282,1062974870412394684),(284,797232803033186448),(285,1080965627274182828),(286,131953275027600),(287,136355549880550),(288,788210208736026657),(290,2028404386284037923462673126735878),(297,11289668611578937106450),(298,1058466873409495179),(305,133603012305043),(306,1094477525197996179),(307,837769598330101906),(308,1089973376620331187),(309,1089971177462849682),(310,1089973376486105234),(312,15839207605),(317,1427412408315340722540740887767088166741721120),(321,15705358563),(322,1103507265045233832),(326,4722789855323505426464),(328,12214452287),(335,101167351095335),(357,1121530463137374361),(360,136351858475160),(361,11806492698715896414225),(366,1414163272303001642),(367,1414163272303001626),(368,1414163272302936090),(369,1414162721943142426),(384,316946805790553202895824076829),(385,1504286944245973071),(388,247606446115881701997610811420),(399,1072111691360620170398830813226),(403,136905506611381),(414,14794739153262386675778),(436,136903225057464),(437,1310855),(439,1504253958830022733),(443,73146948904731627220058258),(445,12175256455500821782538),(446,13892845713),(447,120410416455834),(448,9187573053174482428104),(454,810743601982406719),(461,136351656902713),(465,1661879945720979530),(471,11745312903),(478,14698496157),(492,122407908650548009959440401),(497,123708950970513),(498,4722888963654916227134),(500,1085492868750647441),(507,100065222320144),(511,9187573055923261497544),(519,1058448728715903115),(524,1058466873409249419),(525,1035930179346415677),(526,34155991763780352463994912),(533,297135835857880420980431011864),(542,12987016787981905813536),(550,247616118703174372530829410332),(551,1026944424931451080),(552,16712007797),(559,1026944420837302417),(566,1558298803491528733),(567,12987052816778052313120),(572,122105972343534686665277474),(573,21011126791676189543546032812552753416047190990881),(574,33853944681719847509622818),(586,61479127544630898690383651207710572578),(587,38689094494807957363228689),(588,1859759),(589,1121529913650503862),(590,1117027414004367540),(591,16242229475),(601,1418685565842972698),(615,2454431560583041301546289728946210),(616,500915750973232424705161973518060919259202),(617,14698127505),(618,2271889873848535090615370251567138),(619,13282196222757367775272),(620,8892393620597372199057),(626,136905573867689),(627,8486511180284925698087),(628,1080992019110232232),(629,1117020816129196200),(631,851282596369686674),(638,1117021912822145178),(643,32947139713123221101887532),(644,1639371844329504812),(650,1085495067303846033),(651,120960037912749),(652,1080994218401956012),(666,2765619113909139513026215709660088863443107903),(667,8965964399367460831366),(673,136905372639441),(682,109962371203209),(687,164716107881897286110960904074880293863458),(689,1675403390463148084),(690,1675405039931916340),(692,136905506594969),(693,8966198612391372693708),(697,837771247731761298),(699,73146911988722182323912850),(703,1693423836756484184),(726,233105055793214),(733,14351864145614343323654),(734,1121530460318908568),(735,102816283861146),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089887040847405711394),(739,8412728729037641613469),(740,3023169),(741,232760536037143348928926007322),(742,3547451),(743,227057741840446),(744,1008923428546789520),(746,3514641),(747,3547409),(749,3416349),(750,3514653),(751,14499591230488700059682),(752,14647165183078376472610),(753,14794739135668052885538),(754,237503102304318),(755,91276187042908412123127846),(756,36573585135081778856820761),(757,10884029392041627942946),(759,3285287),(760,2150183023526277184971203076702218),(762,316936528555820226768978313233),(763,8634058074443668545626),(764,2089335797133173826439968242941962),(765,166584602312766),(766,1906744597028558015456429025345550),(767,2596428235151315378489095767769102),(768,282280554095039643588122443794),(769,3219763),(771,3383607),(772,13651113095330943262770),(773,1121529913046163639),(774,34760565381055563587575855),(775,3547447),(776,3383611),(777,32340979549718945017839630),(778,73148498426729119146459279),(779,9003020034147788226716),(781,1612345298024587311),(782,1080977169931051089),(788,3547457),(789,297137347494716228791800496162),(790,2028448957264014187361744988487686),(791,1089973374874959933),(792,316949224232528776009104212016),(793,3252597),(794,14942313105852063088706),(795,15052993570294320398402),(796,12212194965348715659298),(797,3383631),(799,3481935),(800,3514703),(802,15100756121),(803,2842945),(804,3416411),(807,3514715),(809,8929066404872709161106),(810,80273610948675),(813,12416393279),(814,34156139369260889183739936),(815,1035908187906162790),(817,1089951383434608754),(818,1085497268138287153),(820,3383655),(821,1121529913650462902),(822,3449191),(823,1163291),(826,125358554316935),(827,1080944184179867760),(829,14315123789751940145186),(830,3416427),(832,3948044635120968785962),(834,1062978719843696715),(837,702641815480746012),(840,16376365117),(841,134702725243050),(842,134156727500975),(844,3383667),(845,522480785673740386),(846,287236849716500806075570118703),(847,121506236194840),(849,1116972981198831736),(853,1053922586415644778),(855,2454451367624149564049094705676313),(856,8966153550553756844166),(857,16645005491),(858,136905574195409),(859,4722789855323505492000),(860,113809252540462),(861,100617260490887),(862,228707009282110),(863,230906032537662),(864,1026919683100868776),(865,235304079048766),(866,28715345789012025733808157),(870,96718788214908819870056477),(887,684627416971264024),(903,190773858123838),(904,133603213631551),(918,125359426797775),(919,4722848418613416288318),(921,819735405792378934),(923,837749804301860922),(925,125359426765000),(927,927821796849270862),(929,981864992377716826),(931,1008886590141939808),(933,3468402267056195059726),(935,1053937981860438171),(937,126456119541907),(939,41210936217145907301946027789311795248),(941,136904768413877),(947,7600842269375557877894),(948,16711614645),(949,279807093454717274161278091281),(950,68915671624569631903269003),(951,12765570287955624812573),(1031,1639370194860736556),(1032,95667176218673),(1033,1504264404458922058),(1034,196819561537603),(1035,134156593365165),(1036,196819561537571),(1037,1002761658545695085601533558850),(1038,2941249),(1039,1612355194636263462),(1040,9150621011627119288416),(1041,9150621011629736509529),(1042,136904298660000),(1043,9150666047626010296409),(1044,3449209),(1045,11806425166162566578193),(1046,3383599),(1047,12215238719),(1048,1396182408629731366),(1049,39881018436209064592208930336062242878),(1050,38690090862203211029659704),(1051,41210936157714508550445179092798521376),(1052,38689205319405182097276960),(1053,8855473062466563088465),(1054,12550668435),(1055,2028448957264014187371642338213922),(1056,3481959),(1057,38689869460746878073684006),(1058,111225898279992691517685777),(1059,36574286196931022201487422),(1060,12282380345),(1061,16712106185),(1062,111526358554691710335696904),(1063,269902968788123804504984715298),(1064,91277699689437103546294314),(1065,1441214006924009504),(1066,8855419025868775497821),(1067,1116978477548412987),(1068,1080949679992578107),(1069,12282380327),(1070,12483739711),(1071,29319698108430737693876238),(1072,8855198355534348337206),(1073,11142315338119512449038),(1074,12483674175),(1075,911162559004888571988586995760),(1076,8356652372349728772538716555444256),(1077,1094477525801844870),(1078,15100682382),(1079,106389641527148872540094481),(1080,1080987619922919581),(1081,38689205292379186219532320),(1082,102816552321087),(1083,316931390621136404740642701338),(1084,102816753819818),(1085,119858981978175),(1086,11806492700915725107232),(1087,3514721),(1088,2892097),(1089,132506252288160),(1090,3449143),(1091,3383643),(1092,128655075131455),(1093,3416379),(1094,123157785616442),(1095,123159933100122),(1096,837755852756664378),(1097,125359426756768),(1098,10738606215),(1099,125359426871496),(1100,120407261847691),(1101,15101288608),(1102,3481903),(1103,11843088944889862602766),(1104,15369453724),(1105,1666395641519890535),(1106,1026944424327389391),(1107,38689094494803009225408526),(1108,1876188),(1109,8486326528306452783238),(1110,15101296721),(1111,38689426680315922522431502),(1112,3547439),(1113,127005875388591),(1114,125359158419656),(1115,229255959961650),(1116,1117015865104793657),(1117,113812004143243),(1118,14315123807345938333762),(1119,1876156),(1120,16712097976),(1121,133606032556210),(1122,16309330098),(1123,842270997189091467),(1124,38689094494803559316799526),(1125,14698373262),(1126,78624410157102),(1127,100615112966278),(1128,102814740168794),(1129,11745312907),(1130,12550791307),(1131,102813867753535),(1132,123157516910655),(1133,13892968602),(1134,136905506963634),(1135,14698152083),(1136,2892111),(1137,8264929563477825224847),(1138,8302030243598126940214),(1139,136905372737720),(1140,16712098024),(1141,136355549806721),(1142,16644833409),(1143,783706608773414958),(1144,8634085096041432768608),(1145,126455515512999),(1146,16711983288),(1147,102816686727315),(1148,3481969),(1149,28714054462873773724016654),(1150,3449203),(1151,10537353369),(1152,136351858475181),(1153,12550668445),(1154,8486484158686758821927),(1155,255044362147287244147764895758),(1156,125359024079048),(1157,103366643761203),(1158,10738704531),(1159,38690090808160015501213752),(1160,102816753819802),(1161,15200693611577861406752),(1162,11437499272096421175334),(1163,13577312604388730871855),(1164,8633918497494601515146),(1165,29922832695026112912244742),(1166,1630361895557636173),(1167,837748151007264784),(1168,842258352066740240),(1169,3416435),(1170,91277847263391892178780174),(1171,1117021357562339383),(1172,136349642858551),(1173,316931390621136409138689212442),(1174,9150639005139001606187),(1175,103366643679371),(1176,13577312604388730871887),(1177,38689574254271261716135983),(1178,1089970077414260850),(1179,102815746965651),(1180,11745362055),(1181,96718788480622847085379616),(1182,113643491664804369251631160),(1183,73146911988722732079726738),(1184,129207381745837),(1185,1666395090622832695),(1186,16710967353),(1187,12617424989),(1188,3481963),(1189,9150675061427435962580),(1190,15369625702),(1191,11585073225236054728730),(1192,109411771653779054783848495),(1193,103366643761291),(1194,14765490285),(1195,4280162598438572933194),(1196,16242155675),(1197,100617260753031),(1198,1117025764669620397),(1199,12550561934),(1200,136905507045564),(1201,132506252443855),(1202,128655411232915),(1203,131953073455153),(1204,131951059410991),(1205,123709823778973),(1206,981886983818403978),(1207,1026944424864284875),(1208,136351858401432),(1209,833265998635532440),(1210,9187577558973267345608),(1211,1914089222441615402),(1212,1035928531555958918),(1213,125908712800351),(1214,1117012568180719711),(1215,1026944424125661329),(1216,8043708237934213775455),(1217,1085492869623087313),(1218,87971266175115),(1219,981897980679020598),(1220,981897978665754648),(1221,8539496120686536751460354921783334),(1222,133603213631654),(1223,15101173920),(1224,100617260679225),(1225,1094477526070542490),(1226,15200693611577592905760),(1227,95667175931953),(1228,123705394077838),(1229,123705394077835),(1230,264948488215860274008162517009),(1231,8929066404873380405418),(1232,38689795615201245541031968),(1233,1099011914909311159),(1234,8486344547653704114310),(1235,134155519877308),(1236,16712106153),(1237,8154384215269987958920),(1238,38689205319407381657403424),(1239,4722789871818260332570),(1240,6490915805475910866104794973929504),(1241,16376365229),(1242,316946806196318505628701425696),(1243,7626800096939074717809861051875424),(1244,134156593627341),(1245,10268844174),(1246,15101198489),(1247,120407261945998),(1248,12349530151),(1249,102815746965565),(1250,95667712679960),(1251,13577348635934797389872),(1252,871548477747684348347361263641),(1253,102816619520155),(1254,101167351947411),(1255,846779546028163211),(1256,1504261105521393743),(1257,13892796555),(1258,1121530463809020113),(1259,1261601),(1260,1094478076094898330),(1261,4722789854223926706202),(1262,4722789853673566847002),(1263,3579091739248066805785),(1264,12349530247),(1265,136904768413865),(1266,13577312604388260962351),(1267,75264598474123358255087816),(1268,136903963140277),(1269,12281389107),(1270,15906644173),(1271,8486321992267675230262),(1272,1612355194636263522),(1273,100617193595046),(1274,16712007893),(1275,136905507045596),(1276,203426093752418),(1277,133605831123122),(1278,1080992019110232231),(1279,15101141152),(1280,11806749443478081994784),(1281,4722789854223926640666),(1282,1117025764334076084),(1283,11806425144171730042905),(1284,56221876731642478637293703),(1285,11806461172968749006865),(1286,133606502310101),(1287,38689205319407381120532512),(1288,13577744960948678754352),(1289,38689094629935188644683805),(1290,1099008066753142984),(1291,10738688139),(1292,1310859),(1293,12282380423),(1294,16712097993),(1295,13023824704987558535197),(1296,13577380161132188794897),(1297,11806353090426855424025),(1298,1099010266179010764),(1299,1085491220019650705),(1300,1053937981860438159),(1301,544987235649716256),(1302,819754099772031030),(1303,842274847292006575),(1304,981886983818403975),(1305,132505916842193),(1306,15100747918),(1307,134155184078957),(1308,1008891537675518010),(1309,75264487762133718606119112),(1310,9187541523578440220872),(1311,316946806048744553038756577312),(1312,74962330067180359803085005),(1313,1117025764334338260),(1314,3039579),(1315,125359158263965),(1316,1589832797378961482),(1317,113810192154769),(1318,10738679823),(1319,1657386792259280913),(1320,136905305669845),(1321,4722789853673432547357),(1322,2744641),(1323,316946805790553202895824076832),(1324,1053959423410921610),(1325,1089973376687325330),(1326,1089998115900416135),(1327,1090000867967975594),(1328,129757137445021),(1329,134705476894920),(1330,231454177812578),(1331,136904701305001),(1332,1026944424931295389),(1333,136905104359645),(1334,8265136760399987286172),(1335,15089945614031377539106),(1336,1117025764669882573),(1337,136904701190297),(1338,1121530463137489065),(1339,227056131301474),(1340,11806492700365566509081),(1341,14905419600110645796898),(1342,102816485294234),(1343,103366643761299),(1344,102815746990234),(1345,120960977551507),(1346,123705595478158),(1347,123707608768654),(1348,842273196279382070),(1349,136904768422005),(1350,1103514961828012178),(1351,15975159617400802197518),(1352,10268844167),(1353,8265082710607321956496),(1354,8412701700842472407194),(1355,136901480038553),(1356,127005942538415),(1357,8486326528306117238918),(1358,100615716946054),(1359,11806492700365230940177),(1360,11806425166162566520849),(1361,1666395091227172914),(1362,73148498426729119146459270),(1363,14765433011),(1364,1974499),(1365,11142342361366476963878),(1366,747746916483089579803117215761),(1367,833262149740863630),(1368,8264983616020477575315),(1369,1099010266178748588),(1370,9150593952648576835612),(1371,9150566928848098377817),(1372,120409141239978),(1373,100615113023631),(1374,102816485359786),(1375,6899802943079897415704),(1376,126456051843135),(1377,819754099772031039),(1378,100066027626524),(1379,11806492698165737947153),(1380,13577348635934797389871),(1381,9187564045973885362352),(1382,74962293209714411527602344),(1383,436899747295846425),(1384,8892393620597372297385),(1385,1085492869623152852),(1386,1121526065158389941),(1387,136904768463029),(1388,12765628834750780792858),(1389,11585037196439035723823),(1390,8929260079450714390728),(1391,134155184021661),(1392,13355929156955920621615),(1393,1099008064873668765),(1394,436900844592824345),(1395,1089973376754573492),(1396,16443195571),(1397,1080981022584717456),(1398,101167352111258),(1399,102816619282566),(1400,10537279627),(1401,8855364996965891448886),(1402,123709756276893),(1403,8929061901823173083271),(1404,18112759891526742782501747786997104674),(1405,13208386729564038815782),(1406,12282380351),(1407,599232499111769452597506064552),(1408,8855225365589321138288),(1409,96218006044784),(1410,101167351988371),(1411,87971467477131),(1412,96218006134923),(1413,1080987619922919568),(1414,828762948495360138),(1415,8265069165717538734161),(1416,15100928145),(1417,9150675058121249792105),(1418,9150639029324163661929),(1419,1116991675178483832),(1420,13355924648408021327914),(1421,132505916629165),(1422,124806650757288),(1423,8412557571359201657000),(1424,1026919682631073959),(1425,8412526040113757872262),(1426,7626800101776696917023053826572344),(1427,990912328102273181),(1428,1094478076094898346),(1429,6936818042713054355603),(1430,133603213639863),(1431,8412557571909225906311),(1432,1117025761112776859),(1433,102816283967549),(1434,16711852216),(1435,12349530272),(1436,74962330121231250302075057),(1437,8523422685585540047020),(1438,1085492869623152859),(1439,1121521114201645228),(1440,68915671624570731414896779),(1441,810742502202212376),(1442,1026919682631098536),(1443,927840490828922958),(1444,8486430115490425069607),(1445,102266259095598),(1446,136905507012792),(1447,8265123242997524987979),(1448,125359426699424),(1449,8929151952371149299727),(1450,8633913996085943459883),(1451,36573585135081780064796704),(1452,599230684468377668925912498208),(1453,67707889381477186628796509),(1454,1008905284121591904),(1455,36573585135079581041541152),(1456,810742502202146832),(1457,1035926881885814886),(1458,9150620988537844391975),(1459,133605830910133),(1460,8966176069101918019757),(1461,96718788444594050401951776),(1462,134705208270977),(1463,136904298659993),(1464,2040037),(1465,16644964481),(1466,9187406391946964574286),(1467,11806461196059500052505),(1468,13761780040724289822754),(1469,914331339469217926),(1470,1914089222441812010),(1471,87971467501707),(1472,227057741840443),(1473,34156139337732942140399648),(1474,203426093752370),(1475,136905506914492),(1476,11843327642267988451354),(1477,13872496542763753201720),(1478,316941969976580762539573641245),(1479,133605428469948),(1480,132506252443793),(1481,133605830877365),(1482,931043344366741608341088698420),(1483,1639371844329496620),(1484,1837530227933798444),(1485,101167352111273),(1486,123709823328401),(1487,1116992773615460380),(1488,4464621024276342235168),(1489,8929021365028345757808),(1490,34155733486838174024327200),(1491,4169387533112218869792),(1492,16711590041),(1493,8892357580804700209309),(1494,1008910232930549856),(1495,1067432284041068560),(1496,38688541083473598684069905),(1497,1116992772810154000),(1498,6490985146439458115533167367938080),(1499,828762946549137542),(1500,783706608773414975),(1501,1558296054712623130),(1502,100948885029553636389298190),(1503,123314123386407213708361757),(1504,70730203804383279225266238),(1505,16712007737),(1506,8043708243427744768027),(1507,131646793079676198857823177819074536269907853872795504687259582481),(1508,12281389095),(1509,6491118844265341798450882200993806),(1510,64079857652130375701569682),(1511,316941969976580760890507526170),(1512,8707655931444491026493),(1513,136129065544313701107162930590431700123682),(1514,136905372401833),(1515,136905372278937),(1516,126457663258763),(1517,421970241583791948128575766526049615364124),(1518,1094503914618151085),(1519,702640710801121296),(1520,1121529913650028701),(1521,1085495068377850032),(1522,38689869402176441069002778),(1523,85771571437601),(1524,8634098644228005576842),(1525,13356433604645011144746),(1526,3579091721653196283921),(1527,1117005969499996217),(1528,9150404814659709632569),(1529,810742502202245148),(1530,594263812812422074039551262769),(1531,12987016787981905813533),(1532,86321931624587),(1533,129757070459037),(1534,1080962878159519856),(1535,927827291655487521),(1536,8892258482369631731728),(1537,3579091722753446117405),(1538,539769061058762446553242501160),(1539,594245071879327059109264850984),(1540,108203104088588605979025455),(1541,9150639005135377129515),(1542,1094498966950027442),(1543,8855491099955487432747),(1544,1080947480969617441),(1545,981883686357368922),(1546,9150512885652569923662),(1547,316946805790553200696800821280),(1548,9150422813660022513722),(1549,16711606453),(1550,58491062446391488167112047417361137696),(1551,8043708236831480209423),(1552,73148535320217266565546122),(1553,100616052646033),(1554,75264598415575460902961320),(1555,8929151952371149709393),(1556,9150512881256066572303),(1557,1089997566144602286),(1558,8043708243429020115022),(1559,316949224232528776009641082936),(1560,136355885498548),(1561,1117025763260334260),(1562,544759813611972031365770264710),(1563,828762947488817298),(1564,1040432681274458250),(1565,100616052555921),(1566,842273746840723611),(1567,2676402520823398807097901638982501593615122464),(1568,8633778846318163615771),(1569,1950091627960090650),(1570,1085497266528452713),(1571,1040432681274572938),(1572,8264848490437457002592),(1573,73148720008353628869181578),(1574,8486484144393913065499),(1575,842273747645841542),(1576,102816619552831),(1577,981886984086847634),(1578,38689574254270711356317722),(1579,15101296847),(1580,9150566911255912357917),(1581,1612380483940655207),(1582,12282232895),(1583,837753100084658209),(1584,594267742891346060899615899711),(1585,96217066119201),(1586,131953073193023),(1587,102814606057617),(1588,11745304721),(1589,788217906256945185),(1590,133053390708902),(1591,569508942105633952352500236351),(1592,8855144300796162654320),(1593,8855364993121358979153),(1594,12550668427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4229acc510a69 0xaf435783c90a5a 0x31de18c879b0dea 0x11cc63b8c69187d) (w 0x30fe18c853510ca 0x31a4369822f0ead 0xc6460c865b15da 0x318c06987148eaf)) (q (w 0x30fc08f812b022e 0xc6429a88650eae 0x19dc12f8ab08a6b 0xc743b88c6111aa) (w 0x11cc18c85350f3e 0x1d5e036811c8a6b 0x1db63b681cf1681 0x2e9a51bca371591))) (q (q (w 0x2a040a34ab185f2 0x47408b806d00a2 0xd2c1bf83489503 0x2a062398a8086ff) (w 0xbcc0dd89c11191 0xbc412f815295db 0x110451b4b4185e6 0x211c4d6868d0aba)) (q (w 0x2682423c2f90b9e 0x2ac41118aed0552 0x233a4d0c535000a 0x26840738a37934a) (w 0x1a2a558c9d71343 0x39c61fc0e301ae 0x26840958ab118c3 0x2bb417c8bec9343)))) (q (q (q (w 0x140898bf50dca 0x1db4161800d0a6a 0x44e54089a10fe2 0x268408989a50ced) (w 0x39c07186768227 0x44e4d081131503 0x21a2423c847174d 0x152455249a18b9e)) (q (w 0xadc2528af89563 0xf3c40a88190576 0x21a433688531592 0x1afc5d3861f0d1a) (w 0x109426382230b9e 0x2682423c847083e 0x211c0024ac98446 0x5441d89a095db))) (q (q (w 0x106c5d349a18446 0x44c57689a115f3 0x424d0c535000a 0x291c02d810b0626) (w 0x16e05980310066 0x214a085c9d71341 0x110c1ea863508f2 0x2f3c30f82fd05f6)) (q (w 0x173c5d389ad16be 0x1eb43a480c70f9e 0x42c423879b0fce 0xc4e0898535000a) (w 0x211c18980df15f1 0x14d400281130216 0xb8c25987ce81bf 0x2a940e182430802))))) (q (q (q (q (w 0x1efc29287fb12f2 0x37c56483c908ea 0x31c00288470f36 0x3429a81130216) (w 0x211c54d865e81bf 0x37c29a80050216 0xb8e07288ce81bf 0x37c189c11f0235)) (q (w 0x1223cc10b009e 0xa7c16f447b88f6 0x22c42e6891f0416 0x179415483250792) (w 0x4cc1118c2f0c62 0x34c391429f80c2 0x31c08d829f0cbe 0x11ec23c812b023e))) (q (q (w 0x44c08580df000a 0x25a45e340df8a6a 0x21542218af10dca 0x1d445af89ad072e) (w 0x173c30f87ef0f62 0x300c393410b8fa6 0x209c08b8bf5026a 0x14c08e429f88e6)) (q (w 0x26b40858441087e 0x343cf8005053e 0xa7e06f81130a6a 0x18d4196827914f5) (w 0x109417f8c0301ea 0x42c3938855083e 0x1fbc3d8875101aa 0x2f3c2e785d90c3e)))) (q (q (q (w 0x1e7c00280c70fa6 0x37c29a829f01d2 0xaf416940f58226 0x5409a86e50e0e) (w 0x11b4393410b822e 0x173c30f879f0216 0x100c3e986c30c9e 0x3d433b80ad0cee)) (q (w 0x37c0898535000a 0x1b944868c7081eb 0x47c09581330e4e 0x234c06fc0df01ea) (w 0x305c61689ac81eb 0x2de45ca410b8a5a 0xcb4198827d0227 0xa942a482a90b02))) (q (q (w 0x27c40b784a114b6 0x9e62638819103e 0x1a3c31486691052 0x9e214fc6970d1a) (w 0x1afc30f86ad0cda 0x287c24043258b9e 0x1f3c09d84471076 0xc943cd88230e46)) (q (w 0x354074810b0236 0x13c006847301ce 0xc9629687be8217 0x3d406f85350215) (w 0xaa447b8bb681eb 0x187c5a082f9065a 0xb0c151410b8b9e 0x101462d8c6c88f3)))))) (q (q (q (q (q (w 0x11ee35f866d119e 0x1b82192cc170649 0x1c8c11782f9020e 0x11b4198832d16c6) (w 0x187c32782a9057e 0x1b0c0c282a30f9e 0x2a405784030b9e 0xc94411840518da)) (q (w 0x42c23d865f0f36 0x3d406f853508e6 0x41e0a982f68153 0x2a605480f51539) (w 0x3463140f593ae 0x37c05480f5153a 0x1b0c320830281eb 0x236c03c87c30c3a))) (q (q (w 0x3d406f8535023a 0x176404680f68217 0xbfc2e78c03171a 0x17a43838c690dca) (w 0x1c9c3e9885505fe 0x39c06a80e90f3e 0x2b433b408d818e 0x37c29a810b011a)) (q (w 0xbf4267408d81ea 0xaf45bb8a79121e 0x280207bc5cf0c3e 0x1c9a085c8f705f2) (w 0x23408f812b18d6 0x201a046c0df01ea 0x9840eb880d1546 0xbe417882f30486)))) (q (q (q (w 0xc7435e8ba71246 0x37e40587751002 0x37e06f89a50d45 0x102c26584c917a5) (w 0xf6c437853d141e 0x3d62e7868d0cae 0x3d437481371309 0x1fdc3da87590fae)) (q (w 0x1cac5d382fb05fa 0xc7411187a31806 0x1f1a15fc7751016 0x10fc1b683851026) (w 0x190439582bf08b6 0x88c18e86c31806 0x20043d1880b0eea 0x1ba215fc08d01be))) (q (q (w 0x1ed43ac80f5002a 0x2e9c17d82fd0fee 0xc743d18c030e56 0x1f5a07ac7750446) (w 0xafc35180f50806 0x234400880b01be 0x8640c2876c81bf 0x86c11786e900de)) (q (w 0xbcc17c8c51051a 0x74c046880b0ff2 0x42c5a0406f81be 0x314435185cf0c3e) (w 0x1be06f808d00de 0xc64361864f08d9 0x1f1c1e4830281eb 0xc64361864111b6))))) (q (q (q (q (w 0x202c06f806f0f46 0x37e073806f811a 0x1e8c18c80c7135d 0x2343eb806f01be) (w 0x111c06a872a81bf 0x23403787d701be 0x1a8a06fc06f01d2 0x23403780df015a)) (q (w 0x38c07386a280df 0x243457886a281bf 0x4ac099872b0dd2 0x1be046806f023e) (w 0xd5a046c31d092d 0x1ac4085c4070682 0x3408e88d300fe 0x5340a7855283a7))) (q (q (w 0xc96290806e857f 0x28da23dc031012d 0x74e037852103a6 0x125e38c88ff0df1) (w 0x8aa259c8ff0e09 0x884431422b8576 0xbe42178bea8993 0x11040e1893313ba)) (q (w 0xa3415b8a7a885f 0x168431a82f90d6e 0x25e43c886b308de 0x1bc3c787350a3e) (w 0x15fc361887f1696 0x110c22086bf1052 0x14d643289ad088a 0x1ebc39280f70965)))) (q (q (q (w 0x25e4121842f0e9a 0x110c22384450a6a 0x2d2c35e867d135a 0x274207bc1d310ca) (w 0x147c3c8872f08ea 0x14d636186410f3a 0x1cbc259c4b30e49 0x1b0c327846d092e)) (q (w 0x125c21784b2892f 0x90c29a846d0a3e 0x193c037842912f2 0x2d2c35e867d0d86) (w 0x10ba24bc1d310ca 0x1e6c3fd89790486 0x19f424b89ad01ee 0x74c4328b4b0d7a))) (q (q (w 0x1ba07bc06f0a42 0x3de07b842f8a36 0x125e38284c90d8d 0x2a92259c753119d) (w 0x74c192c3250ea6 0x173c30f89b08993 0x24cc19188c88bb3 0xa8c152824302de)) (q (w 0x17a615481c30632 0x23430b8af10db1 0x1f4449985e905f2 0x25e428d82430d66) (w 0x1d0c03783fb08e6 0x17a63c98b4b080a 0x74c07b84c90a42 0x273c5a040f780de))))))) (q (q (q (q (q (q (w 0x246412f8bb883a7 0x233442f86ce8993 0x132408e8c6f00c2 0x2462264c51b063a) (w 0x11ec38446cf82aa 0xcdc2af447b8dce 0x11ec2a9854f029e 0x8841fc834906b2)) (q (w 0x90c146821b043a 0x13417982f705f2 0x1b3c3b6805300ae 0x259415b82bb057a) (w 0x29c445485d90afe 0xefc35688fd087e 0x173c35f8441072e 0x132400289ad1072))) (q (q (w 0x1bc28d806f01ee 0x29c1b383568993 0x196c47f83f90a3e 0x14408e455f938a) (w 0xa8a3bac2f30aff 0xaa42bd854f0486 0x187c3ba82f9065a 0x1dd635f88fd0b9e)) (q (w 0x22d41618033014d 0x1fd45ac8c270eda 0x1dd422d844108e6 0x10fc2098441141e) (w 0x150423d40a78a3e 0xfe43b6854f1296 0x8842bd84391152 0x90c146832d0436)))) (q (q (q (w 0x13417982f705f2 0x23f4053805300ae 0x28dc2e786bf0c3e 0x1324214855f000a) (w 0x1bc290806f01ee 0x29e05782a2809b 0x3dc02684031549 0xb0e1b380c2809b)) (q (w 0x100403785210099 0x39c467404d81ee 0x3de02680e3009a 0xc9221cc52110c9) (w 0x14844bc432581ee 0xb8e07482e288f7 0x1c92264c287062d 0x35412180f918aa))) (q (q (w 0x2d2c06384b312f2 0x219423989ad088e 0xc9402680f70bd2 0x1acc34889da81f3) (w 0x110423d85350486 0x13406389af00de 0xc9407b88650bd2 0xb8c037852101f2)) (q (w 0x1b1a026c42f009a 0x13207bc1330262 0x4ac61f40f993ae 0x47c50b432581ce) (w 0x10bc54d88ce885f 0x2c62026c0f9009a 0x148402640f98926 0x15fc55c404d80de))))) (q (q (q (q (w 0xcb44f582de885f 0x2252259c6270c32 0x8d229ac1af027e 0x157e0d7834913da) (w 0xa9a2bdc00914b5 0x2dc42af857b05ce 0xfe4014834f090e 0x15ee0d784010876)) (q (w 0x3bc2f4c1390235 0x18660048007035e 0x121c20a86b512e9 0x18644c68959080e) (w 0x2dc40148027069e 0x6bc00483550af6 0xfe433a457b83aa 0x1dd64f68a428d6b))) (q (q (w 0x114c45486b5068a 0x1ad6200857b035e 0x131c4158a770c3d 0xfec33a4819857a) (w 0x1ad430c811c8ceb 0x1f3c23887be8c33 0x20ee1a9852e9047 0x95c1758aaf0015)) (q (w 0x20ec586895b12e2 0x9c08e8a350c32 0x15ec0048007035e 0x211c1a9897a908f) (w 0x143450a48478d6a 0x11c43e1450d867e 0xa44c6485f8fa6 0x143248fc619119b)))) (q (q (q (w 0x247c01282a70d66 0x211c33a857b035e 0x1434292897a8a1b 0x101a286c8470d6a) (w 0x271c2818c4b068a 0xbac198862511f2 0xa9415389670552 0x186461e811f0a4e)) (q (w 0x217c08e811b0a6a 0xd4c013897d1046 0x16ac2d388470a1a 0x1ad42bd8009000e) (w 0x6242b6800a8a1b 0x2cb44c689a312e2 0x15ec0d78619146a 0x1ace23886d88a6b))) (q (q (w 0x14d2423c221132e 0x25ea29ac283004e 0xb9c598491f8a3e 0x46c30c8c3d054e) (w 0x247c29a8027023a 0x146c28686b50af6 0x10fa286c3550a1a 0x315c0d743838706)) (q (w 0x131c15e8a3e8a6b 0x6ba2bdc5ab0b4e 0xfec45246198e76 0x5a418b8ab28d6b) (w 0x96c2ab8487112e 0xd2c296852512f2 0x1fc08e80d515de 0x6bc2868405119e)))))) (q (q (q (q (q (w 0x6bc2428534923f 0x233c03f811b123e 0x1b4a29ac50d080a 0x4e4196882b17be) (w 0x286458888d5023e 0x6bc2d585a70a5e 0x252e55782d4923f 0x19a440f816f054a)) (q (w 0x25f415e891f0c3e 0x234c47480551726 0x26f4297869f00fa 0x217c41181af090e) (w 0xd5c1b28405119e 0x247e200850d0a6a 0xc5c0b789710549 0x140c334859f103e))) (q (q (w 0xa7c19889c70c3e 0xd94474897d057a 0x155c4c4896706ae 0x4f409c813f04b6) (w 0x28643588979023e 0x6bc2d585a70a4e 0x1014467885f1046 0x247c20085350a1a)) (q (w 0x265e1b18356923f 0x14d629a850d123e 0xa0c2ac852712f1 0x246229ac50d0a6a) (w 0x14b4552491f84be 0x26c629687529343 0x14640b381ff1865 0x6bc22983f91486)))) (q (q (q (w 0x105c05f47758eea 0x28060e182e0939f 0x47421f840316f5 0x6bc2298a1785c6) (w 0x26c44674a1f8a1a 0x2bbc4d049b18a1a 0x14344d8800d00fe 0x85c08e49a18a6a)) (q (w 0x2bc3a980ad054e 0x14d450f89a10216 0x14d628f82178a1a 0x6ba1c1c0e90705) (w 0x6bc22989a1890e 0x1e4423887929363 0x1c643628790946f 0xbfc2fa46c58f6e))) (q (q (w 0x1b6438d81c3108e 0x11c43e887930eca 0x16244be82bd0d8a 0x4fc4c4835706ca) (w 0x155c08f813d0272 0x26040858a190d62 0x148423d87530486 0x6bc10b85a70a36)) (q (w 0x85e50f85350a1a 0x114c0d7447b8a52 0x11c41e686d88a6b 0x1d8c23887648beb) (w 0x1ace35986d68d8b 0x211e00689651841 0x2bbc13080e7118d 0x28661a68896918f))))) (q (q (q (q (w 0x26c44d0897b035e 0x260223dc21708f6 0x45c08d80ad009e 0x1c64238871a9343) (w 0x29de28e82169487 0x148c4238aeb080d 0x6bc244852b027e 0x29dc10b8a1f08f6)) (q (w 0x268628689a0908f 0x6bc4d08485108d 0x85c1a88a1f08f6 0x1ad64a686b4908f) (w 0x130c1538ae91429 0xfec463834913da 0x25ec2028363119e 0x211c23d850d035e))) (q (q (w 0x6bc35a8217143e 0x85c423847b0962 0x260c3ba81ae842f 0x14361178a3e88f7) (w 0x20c235ac505107d 0x3ac08b477582f2 0x211e09386c6907f 0x225a4d0c4710fa1)) (q (w 0x1f0250fc1af12f6 0x26f41cd49a19342 0x20c253bc217035e 0x22a430c4a9b848e) (w 0x1232551c1af08a6 0x25ec30c4aa5823e 0x4b43644aa39546 0x1dd40c94ab98246)))) (q (q (q (w 0x90c30f852d0c0e 0x1b7c3f8855b1056 0x147c2578783129a 0x4f409f839b112e) (w 0xa0c0d78217023e 0x225c29487f9091a 0x1ff20c9caa3035e 0x121a4a6c7890eea)) (q (w 0x1b7a0c9c1af0326 0x4f409f87011032 0x124c24681af023e 0x14a428f87e90fe2) (w 0x18643fc87ed0fea 0x64e55181af0326 0x64a40cc8470dd5 0x2d4a0c9caa30a4a))) (q (q (w 0x5e448384bb0926 0x1f1423887d4908f 0xd0c19f867488e3 0x2ec45e282e08ceb) (w 0x28da170c2ff0386 0x184408e82e101ce 0x241c16980610c3e 0x146c29089a10d8a)) (q (w 0x290c10b89870b4e 0x16ec0be8296920f 0xbe42b180b104ea 0xf6445e859f0d4e) (w 0x271c211855d0a06 0x1cf43db893d0b02 0x20a447c87bb0f4a 0x17d41e986070bb6)))))))) (q (q (q (q (q (q (q (w 0x187c31086230c4a 0x8bc41584c70af6 0x260401d890710be 0x169c2a484050cea) (w 0x85c4c383590b56 0x211a01dc6b31486 0x268436282d3103a 0x261c2d3851b0a42)) (q (w 0x1f02058c6b3042e 0x2d2424986c50a4e 0x17d4334881f13e2 0x8bc415857b0c3e) (w 0xec23880b110be 0x4fc359834d1046 0x2624220811f0272 0x29dc4de8487091a))) (q (q (w 0x64c10b81af12fa 0xee4d881930696 0x1dc20c9c22f0af5 0x25cc2ad43d3929a) (w 0x23d21ecc58d1352 0x108e0b58165059a 0x59c27084fb0a31 0xf64166859f112e)) (q (w 0x23044d485890b7a 0x6bc09e842308c2 0x6bc2438567042e 0x228c4d044fb8076) (w 0x20ac30f86991046 0x4fc359811f10be 0x1a7c10b8987055e 0x28da28cc1af027a)))) (q (q (q (w 0x245412181bb05de 0x1b140bc8297040e 0x20b430385190a4e 0x217c117882b0c3e) (w 0x16242ae85990162 0x225c1a683651046 0x1acc4c38471055e 0x47c10b85ab12f6)) (q (w 0x6bc09e869f027e 0x1e7a058c1af08a6 0x14663698791149e 0x1dec3688a4f0f11) (w 0x13ec058803a8ac7 0x1862058c1af090e 0x4f421180b10696 0x123410b803b035e))) (q (q (w 0xd8c50f403b835e 0xefc0c940b18076 0x28cc4c141938076 0x13ee4bd803b035e) (w 0xc3c00784c30371 0x1b1411e82e1146e 0x1314521897b0a56 0xefc359822f147e)) (q (w 0x169c2d5885f0076 0xa3c1aa80351302 0x208c11a8a150c22 0x2a840c983a70c3e) (w 0x4fc35983f5080a 0x25ec01d811f0272 0xacc05d81af10be 0xb442448217130e))))) (q (q (q (q (w 0x85c05d81af09f6 0x29041fa400f92fa 0x25ec01d813f15d6 0x13ec0078489035e) (w 0x3e0d789a10162 0x262401ac13d0911 0x3e05881af001e 0x2e1a0c9c035035d)) (q (w 0x169211ec5670b7a 0x15bc2de84fb93aa 0x6bc01d82171306 0x176e4b289808b7b) (w 0xc5c2ed800d080d 0x4e41aa852b0b46 0xb340b08aeb047a 0x16441fa83a715aa))) (q (q (w 0x1acc1178a3f098a 0xec1df811f027e 0x217c4c38989055e 0x169c2d5897b0b7a) (w 0x2c400784890326 0x208a2edc217035e 0x16242ae85db1146 0x28fc30f84c50d32)) (q (w 0x16f442f822f1542 0x1acc157823d08e2 0x12244c4811f027e 0x16ac2d3800f0326) (w 0x268401d83bf035e 0x2c410b898712f6 0xea007c03b06c6 0x3e00780b18776)))) (q (q (q (w 0x22a420083f908f5 0x3c01d81af08a6 0xf7c1ee89088777 0x16421eec03b035e) (w 0x574166835509d2 0x1674147831702c2 0xe9c1c180eb046a 0xd8c4b78a3b087e)) (q (w 0x4fc2de8aeb0806 0x14d40c984890272 0x6bc1dd8b7107ba 0x3e007803b042e) (w 0x266a0c9c7f10691 0x21408e428f81ce 0xd5c0138a34810b 0x3c01d83630a46))) (q (q (w 0xa2405c43bb835e 0x25f205cc0bf018a 0x208c42f89670af6 0x148c28d8527047a) (w 0x262400783bf042e 0xec09f8485023e 0x2bac56e4289835e 0x3c28d852306c6)) (q (w 0xa240d7803b027e 0x1acc09688fa8513 0xec08d897f00c2 0x2624157828912f6) (w 0x261c29386c502f2 0x6bc2918823042e 0x12240d74217801e 0x85e1dd82168513)))))) (q (q (q (q (q (w 0x7cc52f43bb8802 0x2a542af83a703b2 0x2bac1b1896f07ea 0x22a4144813f0076) (w 0x6bc007821708a6 0x3c28d8523093e 0x2062007c0b10776 0x48c38a403b9572)) (q (w 0x3c2e740b18dea 0x7663878ad8835f 0x85e08e802706ad 0xa263dc81330dad) (w 0x1b8a1ddc1330db1 0x4dc36d43dd8266 0x11c6098870487bf 0x22223dc90d0d55))) (q (q (w 0xf743ef4535804e 0x1bf409686da87bb 0x35429a40f781ee 0x47c29ac1170236) (w 0x15ee1ba85ca8abf 0x229a29ac1350a69 0x1f7a2d3c00f02f2 0x76600787b903b2)) (q (w 0x1b8a2d5c4e313c5 0x3f41b545bd845e 0x1b435540fd86ae 0x3f607e82168bb7) (w 0x2e022facb7112e9 0x3c5074619801e 0x18965d38b4a8c43 0x48c15e81c31255)))) (q (q (q (w 0x1c6437c87c105fe 0x19d618c87c7178a 0xc64397876f0e49 0xc6435e8649001e) (w 0xb8436c4699801e 0x1a64445871b0fa2 0x47c09f82e18d7a 0x19d418c8441091a)) (q (w 0x119416b85211696 0x11744c189bd001e 0x19d616b84651142 0x1f0c36b822f14a5) (w 0xb8234fc00f0e32 0x14ac5a5800f0632 0x293a170c00f05ae 0x1f4c36c86a7898e))) (q (q (w 0x1a6434687d70f9e 0xb8400783190b9e 0x27fc08f813f0d3e 0x1a7e1b189bc85c3) (w 0x225c220867505c1 0xb8616b84651142 0x5161f681450919 0x15ea33ac5b30f8d)) (q (w 0x201c49680cd05fe 0x3c16b85b30e56 0x1ace2d987d68af7 0x1acc5b985210af5) (w 0x110423282e10cea 0x85c5ec80ee85c3 0xfec235833f01df 0x85e16b84050a3a))))) (q (q (q (q (w 0x1f7c40389c90e09 0x3c361872f10fe 0x30544ef86f88d8b 0x192421980c711fe) (w 0x11043dc87b70d7a 0x1c3e00788ed0632 0x277a362c4410d89 0x3c3e486fb156e)) (q (w 0x1cbc23887de8ee3 0x23b422087710d8a 0x4542ed86e288e3 0x291c06383cb069e) (w 0x1fb43ef84330902 0x1b0c397864910fe 0x1b1600784410d7a 0x14d609a8c3b0a69))) (q (q (w 0x12e410e82fb099d 0x28ac20f83c1065a 0x11fc24082b102f2 0x1f5c3e487cf0efa) (w 0x11045e086c50e82 0x179431486c310fe 0xc6447686bf0cda 0xd3c2ed4819801e)) (q (w 0x31c52383dd022a 0x110439784330fda 0x87412243dd801e 0xa5c0358069043e) (w 0xac40bc85a71192 0x1f443e7877d0386 0x20641ee87cb0fae 0x1af42f286490c1e)))) (q (q (q (w 0x11c409a85351782 0x2d2c10b851d0e1e 0xb5c18c84410a42 0x3c20282e111da) (w 0x1c6c09587c8842f 0x1edc2368718848b 0x2fdc3e945358f72 0x14d434c871b0f92)) (q (w 0x1af4361864910fe 0xb8447683190882 0x291a29ac00f042e 0x23fc60e45db869a) (w 0x1b439f4699801e 0x47c1448115069e 0x21fc21980c70d32 0x291c35e86c30c92))) (q (q (w 0xc6422087b90f7a 0xf72144c00f11da 0x3c35e86c50c92 0xc641448471026a) (w 0x85c20282e111da 0x1b404a42898a6a 0x2fc3a183bb0206 0xd8c1b3834f141e)) (q (w 0x1dc452383c9026a 0x1f343db87c90fa6 0x101410b85350512 0xb8447683190882) (w 0xf245ab4095801e 0xa2605980be842f 0xe6c42988590659 0xc642f286290632))))))) (q (q (q (q (q (q (w 0x9e439342e1801e 0x10cc3b78c4d0e56 0x19b428d869f05c2 0x1afc32486290d5a) (w 0x2d2c35e85e50b9e 0x117445085270692 0xb5c18c844108c2 0x3c04a8523080a)) (q (w 0xb86509871c84f3 0x3c18c844104f2 0xeee28d8b7284f3 0x44a13cc09504f2) (w 0xbec28d87e11042 0x1f6418c832d0662 0x30da089c7e50e8a 0x22e415e86fd026a))) (q (q (w 0x18a435681130552 0x101429185e50b9e 0x23b404a83190a92 0x9e400784650fca) (w 0x149c31287d28227 0xbfc16b83190a36 0x1f2400784650e36 0x29b2089c0950226)) (q (w 0x10140774279867e 0x254291827905ae 0x11c608983dd88e6 0x40c480823b0139) (w 0x30ec05f8527018a 0x307430e81350066 0x1b0c1df887f0a36 0x11cc4768441141e)))) (q (q (q (w 0x148c07e800f080a 0x11c408980950632 0x3c18c82e08207 0x44c45088968227) (w 0x27fa089c2d70882 0x40c0898279023e 0x1dfc0bc881e8227 0x10142938c3b1696)) (q (w 0xc6435f866d05ae 0x208452786db001e 0x173c346851b0fc2 0x1ee43f285230fba) (w 0x25418c811308ca 0x44e0078103023e 0x1c6c0c381270db1 0x1f2422e8465091a))) (q (q (w 0x47c1dd81130f9a 0xf74089c0950206 0x3f629180fc8477 0x1bba170c2230655) (w 0xd9c1a780ff017e 0x47c2af8af1022e 0x8ec07e84050262 0x25429381030226)) (q (w 0x3f61b28896812b 0x3fe2b3858916e2 0x3bc2b384bd0b11 0xb5c077c279080a) (w 0x291a081c09501fe 0x16245b8810306ca 0x17d204ac0950ace 0x200a081c2790a36))))) (q (q (q (q (w 0x1be2089c8070b5e 0x1fb211dc77b159e 0xcc21ddc7bd0e5e 0x3c14643dd8736) (w 0x11c6432872e851b 0x12f6007839b0d6d 0x49c377828f0d8d 0x266c55c428f8246)) (q (w 0xa3c375868b01ce 0x46c039803a851f 0x1ac2147c83d051e 0x28fa29ac98d0052) (w 0xc745b5455f879a 0x1a6646388ce8c4b 0x1ac637081790da1 0x8ea29bc0dd0a6d))) (q (q (w 0x17ea11dc7b9182a 0x21ac48c45fb801e 0x1b16007874a8d6f 0x1e72387c1911319) (w 0x1f7a3a5c79108e2 0x35c47f47718e5e 0x36c0a982ee8fb3 0x36e06e853710d6)) (q (w 0x98459f818b0541 0xa86111841c8317 0x262a29bc0d7075d 0x5e43c448198562) (w 0xabc5d2481d8ffa 0x16cc39748238262 0x217407f87a31057 0x211e3ce87930882)))) (q (q (q (w 0xcc428c81450161 0x88c40c86230d1e 0x5e428d879f098e 0x149c5a585230f36) (w 0x1ddc3d185b30562 0x225c50e800f10ba 0x1e4442384650f32 0x11043974847812a)) (q (w 0x21743c8879d10bf 0x2544238793111a 0x14f440c868e90bb 0x1e7c1e484c70446) (w 0x149c5a581790a36 0x1e6c3d185b10f22 0x1ddc00780950a46 0x254423879510ba))) (q (q (w 0x40e2b3810290d7 0x140c62f865d0f3d 0x9c416484c509c2 0x139458e88c10b12) (w 0x11040818a4717c2 0x19ac2b387950f32 0x211c42e886b0936 0x1b5a081c0950f22)) (q (w 0x1408f808d027e 0x1dec18d85211106 0x3cc195449b801e 0x145d082230866) (w 0x3ce007831b0a56 0x32c06483730c59 0x5f420684330862 0x30bc26388190b02)))))) (q (q (q (q (q (w 0x20a432480f30f7e 0x179435f86bd0c52 0xc6c1ac849b0f86 0x19d45f7877b112e) (w 0x1edc3e387190f82 0x1eec3d2873d0f7a 0xeea064c00f0882 0x32e3e687f90b66)) (q (w 0x3ce007808d0dc1 0xbc20bec00f0d7d 0x1cbc355859901ce 0x20c4121855b069e) (w 0x3cc0bc817d110a 0x3ce20282830882 0x5e4110889f1415 0x3cc60f87cf0db2))) (q (q (w 0x3cc04686e881e7 0x225c34f813f1252 0x3c08f84410196 0x225c44180050192) (w 0x1484417851d0196 0xdce00784410206 0x201c61483750d89 0xdcc359813f0b66)) (q (w 0x225c44180050192 0x1104290882f0196 0x20ac3c34373801e 0x20bc1b9877d0f1a) (w 0xdce06484410a42 0x20bc22080cb1431 0x4fc37143bb8a56 0x10361df83cd091a)))) (q (q (q (w 0x126e1f6813f0919 0x131c20681230a19 0x1fec40187050dc6 0x8bc2af440d8e4a) (w 0x1f4c36c84c7024e 0x1034397871b0f9e 0x1f5c42f8806881b 0x1a7c494849b081a)) (q (w 0x1104065889716e6 0x13960078a2a881b 0xeec06483730819 0x23e424d8562881b) (w 0x1e143c484c70b5a 0x32c44b840d0f1a 0xeec1b98b730882 0xe8c2b140cb801e))) (q (q (w 0xc6c3c68789098e 0x21d45608375027e 0xeec065888910f6 0x40c22080c906e6) (w 0x31cc3b140c9801e 0x8ec5ff8ba116ae 0x3c3dc87c70f86 0x8ee476872e8197)) (q (w 0x8ec4018ba50fbd 0x14ac002423b8562 0xdce00784410476 0x217c392812b0fbd) (w 0x1f921b9c8ed06e6 0x3c395880b0602 0x2e9429587648747 0x1c6c3e987c90256))))) (q (q (q (q (w 0x11041d182b106e6 0x32422080cb11da 0x85c3c443738a3a 0x1c4c3bf812b0a3a) (w 0x11041b9877b0f1a 0x206210bc00f0192 0x28ac35f821b188a 0x1dec3df8b4917fe)) (q (w 0x3c47687b90f8e 0x28420f862c86e7 0x133423f806b00d2 0x21fc10588310536) (w 0x189c41686071032 0x5e4198861f0c46 0x1aaa1d1c00f0562 0x444039806d04ca))) (q (q (w 0x5844d5809d1452 0x151c56686e3036e 0x11041d1821b0442 0xeac1d483a5071e) (w 0x3c3f5874d000a 0x110439787fb100e 0xeee09587248757 0x11043b883ab10be)) (q (w 0x99436743ab91da 0x2484514807300da 0x1b640db81611356 0x86c1108547159a) (w 0x1f3c3e4812b0746 0x1f2c3a0871b0fae 0x2f041c781030756 0x9e4290800506e6)))) (q (q (q (w 0xfec23583a50752 0x85c06488ed0882 0x1cbc3c341b7801e 0xdcc0db877d04cb) (w 0x11044768521000a 0xfec23583a9074a 0x6de00780c9042e 0x1dc2065c0cb0ef5)) (q (w 0x31a4371437391da 0x14357822f0e0a 0xac411d83c9083a 0x201c3fd8803098e) (w 0x3c47683730e5e 0x109420f8c048477 0x20a41968585060a 0x1964114822d0c52))) (q (q (w 0xac421e841d0cc2 0x1f3c3e987c9098e 0x23b411d871b0fae 0x217c1dd83728477) (w 0x8ec12288ed0882 0x32c1fd846b071e 0x11040648217036e 0x1dfc1808788842f)) (q (w 0x6dc06582170e26 0x3c06488ed0882 0x6de524843c8197 0xc6c3c4421786ea) (w 0x47c2908291042e 0x236443d882f10ea 0x110406480cb1112 0x206431140c98206))))))))) (q (q (q (q (q (q (q (q (w 0x1dec5a488530197 0x123210bc7bf098e 0x206408f868f1422 0x131c1118b49042e) (w 0x2fbc3bd87c30f7e 0xcc211dcb730f8e 0x2fc40bc84c70196 0x5a43f487f90446)) (q (w 0x225c0c9816b02ca 0x1b92065c45d08c2 0xeda0c9c7fd155a 0x3c37083cd00ce) (w 0xc062638818848b 0x5e41808c290415 0x20b431d8193048a 0x259c198861f0c46))) (q (q (w 0x2dcc34f849b1252 0x2dcc065800f000a 0x146c29380050476 0x32e00780c90a46) (w 0x126c1cd855f0da1 0x225c26382230d3e 0x1e343c187850f12 0x1411d8b730196)) (q (w 0x324291851b0a4e 0xb9c08b40cb801e 0x12a425788bf0ab6 0x1a7c1474193823e) (w 0x32c0c98897023e 0x324293882f0206 0x2fbc10b87c28197 0x9c4d541938f8e)))) (q (q (q (w 0x86c4b483570046 0x1ec43fe87e10746 0x110440587ef0ea2 0x85e4768193071e) (w 0x208431181791031 0xac45d288530fba 0x1844dd8c288477 0x24a433088b10416)) (q (w 0x1f945b28ba5087a 0x110410b82230476 0x85e476819304f2 0x1e24122c4c70541) (w 0x85c3c6877f0f0a 0x11ac002851b0326 0x148c22084130a4e 0x3c06588ed0192))) (q (q (w 0xa865ff87b8842f 0xc06393812b0fc1 0x1b6c5488a39022d 0x1c7409181270dfa) (w 0x5e43894373823e 0x26ec26380610bfe 0xf2439587230dd6 0xdcc095813117ce)) (q (w 0x1415083010446 0x25410b85270a36 0x32c47680c90a46 0x149c41740cb801e) (w 0x1f82064c0c90196 0x32e00787e51742 0x176a10bca571015 0x40c0648311117e))))) (q (q (q (q (w 0x183c5ed832c8543 0x179410f821d0c3e 0x2fbc5a48a2b0b9e 0x3c3dd873d0f8e) (w 0x45c09b80f286e7 0x1423288ed01ae 0x22fc523800f0562 0x201a079c5210622)) (q (w 0xdcc07987d70e5e 0x2542208521000a 0x32423288ed01e2 0x3ce00781030542) (w 0x64c3b1834f01b5 0x217c401419391da 0x85c220823b0fa6 0xd3c06d80050196))) (q (q (w 0x23b422080f30326 0xc4445f8a4708ca 0x3c15080c90206 0x1df4132877a8197) (w 0x119447684410196 0x35c27e40cb8192 0x32408180cb0622 0x32c08f89028197)) (q (w 0x20da065c0c90206 0x14dc06d40f3801e 0x32418880cb105e 0x6bc32b40c98206) (w 0x36e00789ae8197 0x64e08b88e30239 0x159c290852b0be9 0x85e06480ff04f2)))) (q (q (q (w 0x1b042718ad11699 0x8ee28e828311ba 0x2d0a132c5671351 0x28b45fe8b471046) (w 0x994187830b175a 0xc2c18783a50476 0x104c30b846b0b36 0x159c08184410846)) (q (w 0x85c00280c901fe 0x2c746124217801e 0x104c30b830f0477 0x2dc446089a90592) (w 0x159c08180ff042e 0x1c446042178192 0x225a10bc0c9042e 0x19ac25485671096))) (q (q (w 0x2c72150c0c9042e 0x185c185830f1352 0x159c08182a10826 0x85e06482170cd6) (w 0xc4445f8a1d148d 0x32608180c9042e 0x1e8c2d985210e95 0x131c24d85188207)) (q (w 0x214c5a5852b0f36 0x18a447c81030f3e 0xdd421886510c9a 0x3c3c8879d0f46) (w 0x1e8c05886f5057a 0x1e6422088970d3e 0x16cc29084708207 0x1e7a10bc7910f46)))))) (q (q (q (q (q (w 0xdd42208217036e 0x40c3ca812b0f22 0x2543ce87930e2a 0xd3c1a6804c8207) (w 0x1e5400787a30b66 0x1e640818465148e 0x2ca2081c0c9012a 0x268c2cc89d91396)) (q (w 0x15459441b79552 0x1c3c34c405593b2 0x233a10bc0c90206 0x268c4ad859900aa) (w 0x98410b82830a5e 0x10140648103036e 0x1464058829e8207 0x131c2d9849b0d3e))) (q (q (w 0x148c3cd851b0f3e 0x1e8c3cc8897080a 0x324081852710ca 0x9143cf40b1812a) (w 0x148c095879b0a36 0x149c5a580b10f2a 0x1e8c3c881030882 0x2c600780950e2a)) (q (w 0x1e54291834f0099 0x3240588465148e 0x1e8c2d987990206 0x14d2058c00f012a) (w 0x2c408185230a4e 0x3fc07740b18192 0x212c52340ef8162 0x1e64058856701de)))) (q (q (q (w 0x62c58e4095812a 0x55c02a830b061e 0x3be202860b0e1e 0xa0c5ee8b3f1181) (w 0x2c404a860b01de 0x104c56e40958192 0xd3453440b1812a 0x3be00784828193)) (q (w 0x10d207fc00f08fd 0x3c2194103801e 0x6de00784308317 0x10da10bc00f0901) (w 0x3c4344245801e 0xa8600783b4853f 0xeca164c00f076d 0x3c1dc4373801e))) (q (q (w 0xe8e00789ac871f 0x20d21d2c00f10dd 0x3c2f243ab801e 0xed600786bc8767) (w 0x16b21dbc00f0d85 0x3c01c43b9801e 0xeee00789dc8073 0xc0a1b7c00f06dd)) (q (w 0x3c0024303801e 0x1036007876a800b 0x1dba20ec00f1071 0x3c4214431801e) (w 0xf9600783e48867 0x294a21ac00f15c9 0x3c2fe4437801e 0x11fe0078b4a88e3))))) (q (q (q (q (w 0x172a240c00f13b5 0x3c5af4483801e 0x133600789328953 0x232227ec00f1719) (w 0x3c457450d801e 0x14d60078a028a33 0x2e822afc00f1805 0x3c5d34581801e)) (q (w 0x172e0078be48b5b 0x30ba13dc00f04f5 0x3c5de45cf801e 0x1796007890e8bb7) (w 0x1322fec00f1065 0x3c046404d801e 0x1be007806e811b 0x305a054c00f0151))) (q (q (w 0x3c04c45ff801e 0x181e00786308133 0x176207ac00f01e9 0xa1c49a400f801e) (w 0x15bc4d4858d0b42 0x1fd428885130692 0x182e22780b08bb3 0x17662b785d90b39)) (q (w 0xfae24683eb16a1 0x1e8431780cd0c25 0x18fc1c746138e52 0xbcc0638ad90c9a) (w 0x7c411b8b530c26 0x151c10d81ad126a 0xdd414585990b2a 0x13843ea88e70b12)))) (q (q (q (w 0x225c2298465090a 0x201428f87c50882 0xfac29087730a36 0xd042ec46138fea) (w 0x17663fa861315a6 0x2b4a309c8a913cd 0x188e2ec83fb16e2 0x225a241c0cd0905)) (q (w 0x159c5b8858909c2 0x17662ec86230c5b 0x188e21084270c6d 0x18c61ba81c308e1) (w 0xfd232cc88101dd 0xa8a32ec5a313da 0xe7429d468f84b2 0xf3c32b868d042e))) (q (q (w 0x16342708a62879f 0x77c49a469f8b22 0xf0422282168d5f 0x1afe1b284e88d7b) (w 0x81a361c25f1655 0x196416946c58336 0x1c3e06b80148cb3 0x2552315c1a30c55)) (q (w 0x1d06220871b85f2 0x2f2a0c0c6c50301 0xa92362c6291162 0xb1c2c8836513fa) (w 0x45c06986628e97 0x1dae5fc8a910ecb 0x56415582fb0655 0x5dc0de81c10b86))))))) (q (q (q (q (q (q (w 0x22c4105820902e2 0x198a0dec31b0c52 0x1b9a0e0c07300da 0x4ac39481330ed6) (w 0x1dae08f81310e12 0x1b9a207c0e7081d 0x225c3948127028a 0x1dac3f187f508ca)) (q (w 0x1dac24487e28edf 0xbb23b7c11f0ede 0x117c39442ed8376 0x1c2409681230dce) (w 0x47c3b587e30ede 0x149c002476b8fea 0x16b618e85ac8edf 0x240a3b8c1c30775))) (q (q (w 0x3ac21f47cb8272 0x1aee35d89788f9b 0xa8a186c30d0d85 0x23842ed46c3858a) (w 0xa922edc3cb042e 0x7f404e47e9987a 0x82c002482383ee 0x2b4c2a184869053)) (q (w 0x150e28f851d0c16 0x1f82305c5b916b9 0x1cb4415c5b90b6e 0x1cb628f8b7316e2) (w 0x20ce5b9852914a1 0x1f7c3f1860d0efd 0x20ca41ac5b90fba 0x182a396c72d0a3e)))) (q (q (q (w 0x20ce0b5816502d2 0x1e8a41bc5b90fbd 0x16cc40648398b66 0x211e2dc87dc9087) (w 0x1dfa425c5b71011 0x16dc5fe485d8b72 0x21a6126879e90bf 0x201a435c5b90fc5)) (q (w 0x16cc58b486f8b66 0x220606388da90eb 0x1e7a445cadb1881 0x222c3e8489f8b6e) (w 0x22862db87269117 0x1ee2451c5b70fa5 0x15ca453c72d0b72 0x9fc057860b058a))) (q (q (w 0x22322b9c8ed11ba 0x1a842e687cd1402 0xbe42ae84930a96 0x8d42ce8837018e) (w 0x2a4c419851b152a 0x184c43583f3074e 0x23b4415872d0ba2 0x1746290800487e7)) (q (w 0x21d2309c4e50dd1 0x21d60b5816502d2 0x1ff2457c5b31001 0x61c24548c98b6e) (w 0x16dc3e1448b827e 0x50c24448e18e5a 0x126c5a848e388ca 0x1dba480c13f11f7))))) (q (q (q (q (w 0x2744164880300ce 0x14ac2918964920f 0xdd42918802921f 0x243c44f80cd048a) (w 0x241c450863d0c92 0xefc24485a90272 0x16dc451882b090e 0x27dc203800906ae)) (q (w 0x2dcc1b183f513da 0x1cb457585b70dca 0x11c2483c82b090e 0xc3c42f490f80ce) (w 0x24865b989e90b42 0x28ec143850f10bd 0x26a45b985a10b3a 0xf9c0c3856f0b1a))) (q (q (w 0x121c3f88b7307da 0xf9e2db89071056 0xfb62b88287134d 0xc3c1368a1b05c5) (w 0xfd421f89ed0b46 0x1cb4201836312de 0x16dc24387f1030e 0xfb442f89b30ace)) (q (w 0x217e5b983e71056 0x122442f813d0599 0x2dcc41583e707da 0xe0c1aa8676859b) (w 0xfd427483a11506 0x1cb4166859106d2 0x1fc40c383e716e6 0xb362db882b090e)))) (q (q (q (w 0x1f3418b83630cb9 0x25bc41584870e5a 0x1fc40c3816102c6 0x122409c882b090e) (w 0xb342db882b07ce 0x26a449084c8859b 0x15bc4d389b30b1a 0x2dcc39682cd10e2)) (q (w 0x1a12166c3e71056 0x19c104838f0376 0x200c293800512ce 0x18fc47e854b0926) (w 0x1944326864b1162 0x75c3b343838dca 0xdd417988030a4e 0x10c40db80c7113e))) (q (q (w 0x11042d483830316 0x212c23288a11146 0xd3c1a6849f1192 0x16242cc85950aba) (w 0x114c396809506ca 0x24041668b73112e 0xb3641585b70fe2 0xe0e23281390911)) (q (w 0x9c65b682710b25 0xe860068057127d 0x211c2ae849312ad 0x20dc281851d0b12) (w 0xdb447688e910d6 0x162447643e78a16 0x217434e800487db 0x16ac4468521108e)))))) (q (q (q (q (q (w 0x165430587cd0a3a 0xf9c1f6855d0ae2 0x23b42d488e910d6 0x142c41b85130a06) (w 0xf9c270890887cf 0x20cc47682cd0a22 0x20dc249869a87cf 0x26e428d886b0aba)) (q (w 0x28f445a83ff108e 0x23b426284e109b6 0xfcc00243ed9066 0x7dc42385470a42) (w 0x116428a85a30a3a 0x151a1f9c5a9067e 0x168c0fb83ff86c6 0x20cc47683f3147a))) (q (q (w 0x127e2cc858887e7 0xaa441a86bb0239 0x146c2908591000a 0x23b447485a90a3a) (w 0x127c2cf8ae90993 0x23b447483f312b2 0x2564264449f911a 0x182c2d58269111a)) (q (w 0x23b413888e9093e 0xc5c06c84c889d3 0x16ac13484e90b46 0x9c4446849f0c16) (w 0xb341f383ed11d2 0x2a3448c426991da 0xe8428d852112ca 0xfcc3e6860b0b56)))) (q (q (q (w 0xfb413888e90b3a 0x3ac47683e7059a 0xd3c0aa427184d2 0xddc17885ab0eda) (w 0x16242c889650b32 0x22d4474851b0a42 0xfb413480eb04e2 0x20cc47682cd07ce)) (q (w 0x132448c888c84d3 0x3405785210a36 0x23a42098959080e 0x1324446427191da) (w 0x101c05780ad12ca 0x146c290859d0ade 0xb3413888ed11d2 0x15bc56e427184d2))) (q (q (w 0x1cb44fb859d06ef 0x9c426d84e104d2 0x136c05888ed059a 0xb34396827109c2) (w 0x2302138c26911da 0x19fa1d0c8ed0ae6 0x21ac24984f314ca 0xa0c20989e90742)) (q (w 0x136c1a4860b108e 0xb3426284e109c6 0x20dc1ba88ed1066 0x124c22889568743) (w 0x23b4474886b06ea 0xf9c28e884687cf 0x144428588370742 0xb3413885030a26))))) (q (q (q (q (w 0x1cea134c269111e 0x9c625684e10a8a 0x12b41388a6b15a5 0x9c44fa8269059a) (w 0x2b4a138c2cd04d2 0xe864fa8589095e 0x101a1f3c3750071 0x307c431879314fe)) (q (w 0x152c35088b107ce 0x17642a4872d0926 0x9a42298441059a 0x106a1f3c5990aba) (w 0x23f4194854f1216 0x6dc328864b0c52 0x16a41f387cf06ea 0x110416685d90706))) (q (q (w 0x16642ae826908a6 0x153c522818a87cf 0xbbc1798243018e 0x10c432383288317) (w 0x1f440c5879d05fe 0x6b411c83e70e4a 0x260c08f85470436 0x1428d890107d6)) (q (w 0x16a42c885210552 0x11044fa85d90706 0x1664257855d08a6 0xb3413482710742) (w 0x62e166851d0b12 0x285211cc58711cd 0x62c11c84e10956 0x62e166826904e2)))) (q (q (q (w 0x6ec121895905ed 0x124c41c86810aa6 0x147429088af0af6 0xb3413485490706) (w 0xdd40db864b11fa 0x146c220818b10de 0x8e60c586b3059a 0x8e424385410b39)) (q (w 0x2b4a11cc2cd04d2 0x124c01c8441082a 0x146c457886f06ea 0x1acc11c855d0a3a) (w 0x62c43a8269059a 0x89e11385c48073 0xe411cc4531679 0x9a4166818b10ea))) (q (q (w 0x21d41fd8ad28073 0xe44218269059a 0x114c04a42718316 0x210c134872d04e2) (w 0x151a01cc18b0072 0x144c530418b94d6 0x16742b78ad284d3 0x25e4055811c84e3)) (q (w 0xb3600680090112 0x19d445387bd04e1 0x275401c88e10e5a 0x19d42438ad30ade) (w 0x2384453872d0f7a 0x148447042718072 0x7c44cf43298072 0x15c43068b470f22)))))))) (q (q (q (q (q (q (w 0x239c2c482a9035a 0x16a43bd8329000a 0x225c27084850316 0x1524138851b0f82) (w 0x229c1f586750bb2 0xe43df88e10f7a 0xb3420341f18e5a 0x1d6c5a382370466)) (q (w 0x17642a481f10b56 0x12140c5845308ba 0x229c44b84e107d6 0x1cb433a82710f7a) (w 0x238428e803911c2 0x6bc4ca40398072 0x9c6073876c83e3 0x7c2194c8b50b41))) (q (q (w 0x1b3438e43a18072 0x244a1f3c0390f2a 0xfce01c83ed835e 0x186430f445185f2) (w 0x127e01c832c890b 0xfca264c82f0009 0x4b404644db823e 0x27dc1c0809489d3)) (q (w 0xc9c2708b470a26 0xc9e2d587bd11d2 0x1e441c0c0cd1401 0xbe418a830f0e32) (w 0x16342cf82c1168e 0xecc2e683e50aba 0x167427088b48a2b 0x13a460045418b12)))) (q (q (q (w 0xb1c2c386f90a8e 0x2d1c12182a30552 0x15042ae85710a9a 0x5f447e85150f6e) (w 0x1f043b18493063a 0x1efc3de851b0a42 0xc9e19387c50b56 0xcb430f86190f21)) (q (w 0xbe418787910632 0x1be438c8123102e 0x138415482c715c6 0x2d1c28985890b1a) (w 0x143228ac5ab1836 0xe5423e821f02e6 0x19f40e18ae109f2 0x1d8a2a0c319076a))) (q (q (w 0x15062a085458a42 0x1f04249854d0492 0xc640be88fd0a36 0x15ce0ef873d0a62) (w 0x62c12185870545 0x23f411b83e90a9a 0x124c274817d0dae 0x168c3de851b0f82)) (q (w 0x14843b1831d0a26 0x1f142b98791061e 0x14542ae856f0ace 0x16ac60d8b470f7e) (w 0x144c11a83268317 0x1ef42d58c1b168e 0x62c154859109c2 0xc9e28f80390a3a))))) (q (q (q (q (w 0xc9c18785410f21 0xad428d87c10926 0x1efc39e85310316 0x14542b387c503be) (w 0x16ac60d8b470072 0x5f20c5c51d0a3e 0x90c18e854d11fa 0x124c29082a30ec6)) (q (w 0x1be4163851b0f82 0x1f142ae87bf0316 0xe428e85150ace 0x15741f2418b8a3e) (w 0x62c3bd831b0072 0x15120efc51f0f8a 0x162426284b71692 0x5f433687bf03be))) (q (q (w 0x14740c5877b0636 0x99a0efc0390a3e 0x2dd40578817061e 0x159c1ec855b1752) (w 0xc9e28f818b1182 0xc9c3e2849303bd 0x147c3df84ed0506 0x146c3e041df8a3a)) (q (w 0x1be20efc51f03be 0x23e41dc4327857a 0x7c447c886687b3 0x22dc1da45158772) (w 0x15164bb83b88a83 0xee2059c0b30211 0x4f444941099292 0x15ee057826a8ae7)))) (q (q (q (w 0x225a2c9c3db042d 0x3ba2d4cb9d028a 0x15c455945d98792 0x68426a457182ce) (w 0x182e14a84ba89ab 0x1512306c641076d 0x1d3c177454586ea 0xfa42a3464785e2)) (q (w 0x2aa460686468c97 0x97612e81670a36 0x18da326c44f0911 0xa321e1c3c70786) (w 0x49c17f83c78072 0x7ae0f581168cbb 0x74a33ac453087d 0x2ff20e9c18d1502))) (q (q (w 0x74c33fc30b061e 0x1a0615281d3830a 0x74c55780fb1601 0x86c0f8468591aa) (w 0x65c17286848d37 0x1a0412b87f1163e 0xb960e9898d0a4e 0x2ce4342c0830431)) (q (w 0x149c17281cd061e 0x19dc12b81d3131a 0x1a12172c8d504be 0x2c0a342c1f10436) (w 0xe46288685023e 0xb145fe81cd0552 0x19dc12b868105ca 0xa9c0e988d504be)))))) (q (q (q (w 0x42427c41d383a6 0xb9615887a28213 0x15de20781d70aed 0xcd419b84f30f5d) (w 0x1a1603d89ba8d03 0x14322e4c5c913c9 0x1a763d088050386 0xbca2e4c5c90c49)) (q (w 0x254a350c31101ae 0x23c43ee46b383ae 0x1cb652888a48d77 0x145e230830f0a2d) (w 0xeda304c6090e49 0x188239dc039063a 0x1054203474f888e 0x73e0e782008eb7))) (q (q (w 0x187630e8b0f0fc1 0x20ae00380ed1869 0x30ea419c22303e1 0xf341644835827e) (w 0x20e61ae862a906f 0x210e0d389111689 0x1d7c12f86b90239 0x23ba35ccafd0632)) (q (w 0x1d7c07180e706a6 0x1ae43ae475f8632 0xc7418d87630ebe 0x1e423aec52d0d73) (w 0x1ae4148875d18a2 0x2918632 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,11677450286),(5,1026919682631073927),(7,66495642990271411838713888),(8,1026919682631073939),(9,657604719695413264),(10,10537353361),(14,10847144907794660253719),(15,596758433233548811791408177292),(16,126455515504777),(21,24846642993039092099235815724867576661325478240270),(26,15101296793),(28,129),(29,85772108693537),(38,74961887142613322904313953),(42,1094478076094898315),(45,564549020739889268130908872841),(55,74962256289190918019350625),(56,1515583),(58,788223404620783751),(59,13726043988680449474644),(66,13892796551),(70,576491541783379985),(74,133605495619790),(76,316949224232501751111597096992),(81,52174511276858908223245567086349860904),(82,134700644655253),(83,12349530259),(84,41210936217144999832746000981840109600),(88,1035949424961503432),(89,66496823744058005826723980),(92,7822140148965404983432),(100,1040456873349456029),(101,23690477630),(103,122407096840672632358789126),(104,1026919682966642856),(109,576511335945715738),(110,846779546028187787),(111,1116995522328051832),(119,12987084341976047943712),(121,5030631855189759344536764891512864),(122,576514084724760605),(123,123155504037921),(124,109412029908202684592807978),(125,102816619479187),(126,128108407300317),(127,12987084341976316444704),(129,1558296054712582170),(130,121508719665298),(131,6899884008973238616198),(132,4722848421910810181674),(133,8929260079450311245958),(137,1117024664687747178),(162,123708548259985),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(182,194621209362531),(190,28186771518),(191,10846928735012546469894),(192,3367551376800435435113348226649338853659590690),(193,96218006110353),(195,1026944424327389329),(197,136905372393550),(201,1008902534268666008),(202,55012618834602977764950150),(203,74962330121231250302075052),(207,212523165492200682788326650029407069528578917757329434),(212,9003105606937009922230),(215,27717009470),(219,190221686366282),(222,589390329183402363656569190938310137233422),(224,1089951383904444530),(226,2170465435547780508135207559380998),(227,247605539200129040543652315146),(228,1310747),(229,10994736881380184383498),(231,71333560175304735051579531),(233,1080966727188471920),(234,1261703),(236,4746638506656493238599231621021722),(237,1053937981860438154),(238,1053944578930204810),(239,16712081486),(240,133605830860978),(242,1121531012021125266),(245,819743103648841782),(248,576494840922374176),(267,12987084341976316379168),(274,8264925050529462878257),(275,123616354638624696366809105),(277,96718788480622846145724433),(282,1062974870412394684),(284,132506453811419),(285,9187573048773214306472),(286,1121529912643469464),(287,136355549880550),(288,788210208736026657),(290,190221619118106),(297,11289668611578937106450),(298,1058466873409495179),(302,1094507213153018030),(305,133603012305043),(306,16712097961),(307,837769598330101906),(308,132505916514461),(309,1089971177462849682),(310,1089973376486105234),(312,1026923531659968651),(316,1008927827197239452),(317,174244678749431240544524034147955868418080),(321,15705358563),(322,1103507265045233832),(324,720662262310920328),(326,576494841190809632),(327,8301877094271016960033),(328,639039),(335,1020099166546597742856253079584),(336,1504246261309063182),(351,24831221795),(353,110513267875988),(356,183623811194894),(357,1121530463137374361),(358,8486430116046624153744),(360,136351858475160),(361,11806492698715896414225),(366,1414163272303001642),(367,1414163272303001626),(368,96718788444594050402025519),(369,120408805433478),(370,1116994966062047287),(374,846779546229489707),(384,1080987066341130273),(385,183628777259087),(388,247606446115881701997610811420),(390,6899906537418346700947),(393,1163297),(399,1072111691360620170398830813226),(402,842258351462817825),(403,927825094242844729),(404,1099003668102447292),(414,14794739153262386675778),(436,136903225057464),(437,1310855),(439,183624683610189),(441,183623811194954),(443,75264672265604352098025672),(445,12175256455500821782538),(446,13892845713),(447,1026941125792489626),(448,94904624852840719457837085),(449,1843357),(454,810743601982406719),(455,183623744045070),(461,136351656902713),(464,34088618950688),(465,4722803382616941117472),(466,12987016787981636993041),(469,4722911482202137542712),(471,11745312903),(473,28992077886),(474,27918336062),(475,28723642430),(476,28455206974),(477,576493191252230170),(478,14698496157),(481,123314603015258981840576578),(483,34088887386144),(487,124524082295749764014538784),(489,767595368392434672892147269682),(492,24764219454),(494,792356585258758943290813710368),(495,1008894837753905168),(497,123708950970513),(498,576524531696156734),(499,792349331851433204911765389344),(500,1085492868750647441),(501,132506453811360),(502,576494841190875168),(505,34088887451680),(507,100065222320144),(511,1085497268139270320),(518,34156139337730741036646417),(519,129205167079563),(524,1058466873409249419),(525,1035930179346415677),(526,4722803380417380991008),(529,136904567079064),(533,297135835857880420980431011864),(535,986391685037768843),(536,1558296054712459293),(537,4722884455657577627686),(538,53330005327897),(539,576493191117930525),(540,16174759999),(542,12987016787981905813536),(550,247616118703174372530829410332),(551,1026944424931451080),(552,103908010033184),(559,1026944420837302417),(566,1558298803491528733),(567,12987052816778052313120),(568,198094285300995605387404460046),(572,100617260703897),(573,8633796888757374337130),(574,33853944681719847509622818),(575,12483674158),(576,576493741612089370),(577,27808651491857247890653213),(578,21542993979),(581,1026944424864284817),(586,61479127544630898690383651207710572578),(587,747786511497275891038583717902),(588,1859759),(589,15101141137),(590,1117027414004367540),(591,1441185969646010400),(596,4464548963385447268384),(601,1059731986707178623634243846170),(606,74960116115567355374305312),(612,12215238702),(614,4722848401019082522671),(615,2454431560583041301546289728946210),(616,500915750973232424705161973518060919259202),(617,14698127505),(618,2271889873848535090615370587144226),(619,13282196222757367775272),(620,8892393620597372199057),(621,88514847277112),(626,66524144861216),(627,8486511180284925698087),(628,576491541783322641),(629,1117020816129196200),(631,851282596369686674),(637,9187577559522351915196),(638,38689205305889983759122461),(643,32947139713123221101887532),(644,1639371844329504812),(646,4722645732437975711782),(650,316949224232465717916531556384),(651,123708816973997),(652,4722830383871055749134),(666,576493741612023834),(667,102816082534535),(672,576524531695861810),(673,1121528813669064904),(674,38689611206323248063561770),(682,109962371203209),(687,436883252675215389),(689,111230030769542853118722102),(690,1675405039931916340),(692,136905506594969),(693,8966198612391372693708),(696,1121528264315601077),(697,125359426756761),(699,73148682898672904771354763),(701,133053122248883),(703,11476877451),(704,544997681010171936),(713,106390195001530327400448017),(723,38689426536200734379425806),(724,125359426314385),(725,136905372393641),(726,62126433886240),(733,14351864145614343323654),(734,1053921485226065969),(735,102816283861146),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089887040847405711394),(739,8412728729037641613469),(740,316946806196395076168215552032),(741,4722884429816101527578),(742,3547451),(743,38690090848697359949873208),(744,16173744174),(746,3514641),(747,3547409),(748,106390195001530327132397600),(749,316941969902739739748860043278),(750,3514653),(751,14499591230488700059682),(752,14647165183078376472610),(753,14794739135668052885538),(754,4722911475605067776056),(755,91276187042908412123127846),(756,15100780686),(757,10884029392041627942946),(759,3285287),(760,2150183023526277184971203076702218),(762,1121530463741853896),(763,8634058074443668545626),(764,2089335797133173826439968242941962),(765,20335034430),(766,4868288383326301830103629057163326),(767,38689795628726339617931296),(768,282280554095039643588122443794),(769,3219763),(771,38690090848697359413002288),(772,916146356987535491015058538524),(773,13208332681417553535027),(774,22482518078),(775,3547447),(776,3383611),(777,9150233609146070204432),(778,73148498426729119146459279),(779,9003020034147788226716),(780,27717009467),(781,1612345298024587311),(782,1080987069696835665),(784,4722803382616404246560),(785,123314123386405014953541657),(786,11806492730052850343968),(788,3547457),(789,297137347494716231541116469282),(790,1121529914053107933),(791,1089973374874959933),(792,2170443156859309931684232843091982),(793,3252597),(794,14942313105852063088706),(795,15052993570294320398402),(796,12212194965348715659298),(797,3383631),(799,3481935),(800,3514703),(802,15100756121),(803,8633923006042299809964),(804,3416411),(805,72846488539944670788452497),(806,1026944424797077664),(807,3514715),(809,8929066404872709161106),(810,80273610948675),(812,316941969755170280864213106705),(813,12416393279),(814,279255615711453201),(815,1035908187906162790),(817,1089951383434608754),(818,1085497268138287153),(820,3383655),(821,1121529913650462902),(822,3449191),(823,1163291),(826,123709756620954),(827,1080944184179867760),(829,14315123789751940145186),(830,3416427),(831,1080967826968477808),(832,199027308986435),(834,13892788369),(837,702641815480746012),(839,101167352160403),(840,16376365117),(841,134702725243050),(842,134156727500975),(844,1094477526070345862),(845,797207506949963808),(846,4908922536241863292571459472711718),(847,1121528813668892856),(848,12550750365),(849,1116972981198831736),(851,13577348635934461648913),(853,1053922586415644778),(855,1089970077145382957),(856,8486322008206566809616),(857,129205234262155),(858,153825742750172195953045889649568328777762),(859,73450877460084016599351430),(861,8634112177563386011744),(862,106390194929469433955590176),(863,131957033582760),(864,1026919683100868776),(865,136901480038569),(866,1072111387100032419785360015374),(870,96718788214908819870056477),(871,70729060313450381449445510),(887,684627416971264024),(903,12550643857),(904,133603213631551),(909,14764843069),(918,75264487744119320432222415),(919,4722848418613416288318),(921,819735405792378934),(923,837749804301860922),(925,3506223),(927,927821796849270862),(928,7315628093),(929,981864992377716826),(931,1008886590141939808),(933,1121528264047124633),(935,38689205305889983960449053),(937,126456119541907),(939,10335953035),(941,134706416533650),(946,8928944793936727162994),(947,7600842269375557877894),(948,16711614645),(949,16241279009),(950,8412557571358463312011),(951,15771090990),(952,4722848400468722704410),(954,11437526317883374059567),(997,15101026461),(998,120960977551547),(1004,12550643865),(1012,842274297670279323),(1031,1639370194860736556),(1032,95667176218673),(1033,1504264404458922058),(1034,196819561537603),(1035,134156593365165),(1036,1042418960044743255793500348454),(1037,1002761658545695085601533558850),(1038,8855473083357954695207),(1039,1612355194636263462),(1040,9150621011627119288416),(1041,7674696810111240904840),(1042,136904298660000),(1043,9150666047626010296409),(1044,11142617080943813640206),(1045,544759813611985542716354347147),(1046,3383599),(1047,12215238719),(1048,1396182408629731366),(1049,4722875423716157022240),(1050,123707340243089),(1051,1504264403250454542),(1052,297137347494756763937762803746),(1053,1080992568865833095),(1054,12550668435),(1055,14698373280),(1056,3481959),(1057,68915671633577930871070874),(1058,111225898279992691517685777),(1060,12282380345),(1062,111526358554691710335696904),(1063,269902968788123804504984715298),(1064,91277699689437103546294314),(1065,1441214006924009504),(1066,8855419025868775497821),(1067,1116978477548412987),(1068,1080949679992578107),(1069,12282380327),(1072,8855198355534348337206),(1073,11142315338119512449038),(1074,12483674175),(1076,8855274888140710928435),(1078,15100682382),(1081,38689205292379186219532320),(1083,316931390621136404740642701338),(1084,102816753819818),(1085,119858981978175),(1086,11806492700915725107232),(1087,3514721),(1088,13892968475),(1089,132506252288160),(1090,3449143),(1091,3383643),(1092,128655075131455),(1093,52176945458194211648724393209652174875),(1096,837755852756664378),(1097,125359426756768),(1098,10738606215),(1099,125359426871496),(1100,120407261847691),(1101,15101288608),(1102,3481903),(1106,1026944424327389391),(1108,1876188),(1109,8486326528306452783238),(1110,15101296721),(1112,3547439),(1113,127005875388591),(1114,125359158419656),(1116,1117015865104793657),(1117,113812004143243),(1118,14315123807345938333762),(1119,1876156),(1120,16712097976),(1121,133606032556210),(1122,16309330098),(1123,1094477526070288518),(1125,14698373262),(1126,133603213631623),(1127,100615112966278),(1128,102814740168794),(1129,11745312907),(1130,12550791307),(1131,102813867753535),(1132,123157516910655),(1133,13892968602),(1134,136905506963634),(1135,14698152083),(1137,15100780689),(1138,8302030243598126940214),(1139,136905372737720),(1140,16712098024),(1141,136355549806721),(1143,783706608773414958),(1145,126455515512999),(1146,16711983288),(1147,102816686727315),(1148,3481969),(1149,125359426371729),(1150,3449203),(1151,10537353369),(1152,15302664337),(1153,12550668445),(1154,8486484158686758821927),(1158,10738704531),(1159,198094285300995605387404460049),(1162,11437499272096421175334),(1163,13577312604388730871855),(1164,8633918497494601515146),(1165,29922832695026112912244742),(1166,1630361895557636173),(1167,70729060353993773749002378),(1169,3416435),(1170,91277847263391892178780174),(1171,1117021357562339383),(1174,9150639005139001606187),(1175,103366643679371),(1176,13577312604388730871887),(1178,1089970077414260850),(1179,102815746965651),(1180,11745362055),(1181,96718788480622847085379616),(1184,129207381745837),(1185,1666395090622832695),(1186,16710967353),(1187,12617424989),(1188,3481963),(1189,74960226922158432969752718),(1191,11585073225236054728730),(1192,109411771653779054783848495),(1196,16242155675),(1197,100617260753031),(1198,1117025764669620397),(1199,12550561934),(1200,136905507045564),(1201,132506252443855),(1202,128655411232915),(1203,131953073455153),(1204,131951059410991),(1205,123709823778973),(1206,981886983818403978),(1208,136351858401432),(1212,1035928531555958918),(1217,1085492869623087313),(1218,87971266175115),(1222,133603213631654),(1223,15101173920),(1224,100617260679225),(1225,1094477526070542490),(1227,126457864634502),(1228,123705394077838),(1229,123705394077835),(1230,264948488215860274008162517009),(1231,8929066404873380405418),(1234,8486344547653704114310),(1235,134155519877308),(1241,16376365229),(1242,316946806196318505628701425696),(1243,7626800096939074717809861051875424),(1245,10268844174),(1246,15101198489),(1247,120407261945998),(1248,12349530151),(1249,102815746965565),(1250,95667712679960),(1251,13577348635934797389872),(1254,101167351947411),(1255,117108727029896),(1256,1504261105521393743),(1257,13892796555),(1259,1261601),(1260,1094478076094898330),(1264,12349530247),(1265,136904768413865),(1266,13577312604388260962351),(1268,136903963140277),(1269,12281389107),(1270,15906644173),(1271,8486321992267675230262),(1272,1612355194636263522),(1273,100617193595046),(1275,136905507045596),(1276,203426093752418),(1277,133605831123122),(1278,1080992019110232231),(1282,1117025764334076084),(1283,11806425144171730042905),(1284,56221876731642478637293703),(1285,11806461172968749006865),(1286,133606502310101),(1291,120960977395846),(1292,127008895672541),(1296,13577380161132188794897),(1297,11806353090426855424025),(1298,1099010266179010764),(1299,1085491220019650705),(1303,842274847292006575),(1304,981886983818403975),(1306,15100747918),(1308,1008891537675518010),(1309,75264487762133718606119112),(1315,125359158263965),(1317,113810192154769),(1318,10738679823),(1319,1657386792259280913),(1320,136905305669845),(1322,2744641),(1324,1053959423410921610),(1325,1089973376687325330),(1326,1089998115900416135),(1327,1090000867967975594),(1331,136904701305001),(1332,1026944424931295389),(1335,15089945614031377539106),(1336,1117025764669882573),(1337,136904701190297),(1338,1121530463137489065),(1340,11806492700365566509081),(1341,14905419600110645796898),(1342,102816485294234),(1343,103366643761299),(1344,1080966725309087856),(1345,120960977551507),(1346,123705595478158),(1347,123707608768654),(1348,842273196279382070),(1349,136904768422005),(1350,1103514961828012178),(1351,15975159617400802197518),(1352,10268844167),(1355,136901480038553),(1356,127005942538415),(1357,11437526324480443850790),(1358,100615716946054),(1359,11806492700365230940177),(1362,15101198369),(1363,14765433011),(1364,1974499),(1365,11142342361366476963878),(1367,833262149740863630),(1368,69520097640890996618215539),(1369,1099010266178748588),(1370,9150593952648576835612),(1373,100615113023631),(1374,102816485359786),(1375,6899802943079897415704),(1377,819754099772031039),(1378,100066027626524),(1379,11806492698165737947153),(1381,9187564045973885362352),(1382,74962293209714411527602344),(1385,1085492869623152852),(1387,136904768463029),(1388,12765628834750780792858),(1389,11585037196439035723823),(1390,8929260079450714390728),(1391,134155184021661),(1392,13355929156955920621615),(1395,1089973376754573492),(1397,1080981022584717456),(1399,102816619282566),(1400,10537279627),(1401,8855364996965891448886),(1402,123709756276893),(1403,8929061901823173083271),(1405,13208386729564038815782),(1406,12282380351),(1407,599232499111769452597506064552),(1410,101167351988371),(1411,87971467477131),(1412,96218006134923),(1413,1080987619922919568),(1414,828762948495360138),(1416,15100928145),(1417,9150675058121249792105),(1418,9150639029324163661929),(1420,13355924648408021327914),(1421,132505916629165),(1422,124806650757288),(1423,8412557571359201657000),(1424,1026919682631073959),(1425,8412526040113757872262),(1426,7626800101776696917023053826572344),(1427,990912328102273181),(1428,1094478076094898346),(1430,133603213639863),(1431,8412557571909225906311),(1432,1117025761112776859),(1433,102816283967549),(1434,16711852216),(1435,12349530272),(1437,8523422685585540047020),(1440,6936818045460759527558),(1441,810742502202212376),(1443,927840490828922958),(1444,8486430115490425069607),(1446,136905507012792),(1447,8265123242997524987979),(1449,8929151952371149299727),(1450,8633913996085943459883),(1452,599230684468377668925912498208),(1453,67707889381477186628796509),(1454,1008905284121591904),(1456,810742502202146832),(1457,1035926881885814886),(1458,9150620988537844391975),(1459,133605830910133),(1460,8966176069101918019757),(1463,136904298659993),(1464,2040037),(1467,11806461196059500052505),(1470,1914089222441812010),(1471,87971467501707),(1473,34156139337732942140399648),(1474,203426093752370),(1475,136905506914492),(1476,11843327642267988451354),(1477,13872496542763753201720),(1479,133605428469948),(1480,132506252443793),(1481,133605830877365),(1482,931043344366741608341088698420),(1483,1639371844329496620),(1484,1837530227933798444),(1485,101167352111273),(1486,123709823328401),(1487,1116992773615460380),(1489,8929021365028345757808),(1492,16711590041),(1493,8892357580804700209309),(1495,1067432284041068560),(1497,1116992772810154000),(1498,6490985146439458115533167367938080),(1499,828762946549137542),(1501,1558296054712623130),(1503,123314123386407213708361757),(1504,70730203804383279225266238),(1505,16712007737),(1506,8043708243427744768027),(1508,12281389095),(1510,64079857652130375701569682),(1512,8707655931444491026493),(1514,136905372401833),(1515,136905372278937),(1518,1094503914618151085),(1521,1085495068377850032),(1523,85771571437601),(1524,8634098644228005576842),(1527,1117005969499996217),(1528,9150404814659709632569),(1529,810742502202245148),(1533,129757070459037),(1539,594245071879327059109264850984),(1540,108203104088588605979025455),(1541,9150639005135377129515),(1543,8855491099955487432747),(1544,1080947480969617441),(1545,981883686357368922),(1548,9150422813660022513722),(1549,16711606453),(1553,100616052646033),(1555,8929151952371149709393),(1556,9150512881256066572303),(1557,1089997566144602286),(1560,136355885498548),(1564,1040432681274458250),(1565,100616052555921),(1566,842273746840723611),(1569,1950091627960090650),(1571,1040432681274572938),(1572,8264848490437457002592),(1573,73148720008353628869181578),(1574,8486484144393913065499),(1575,842273747645841542),(1576,102816619552831),(1577,981886984086847634),(1580,9150566911255912357917),(1581,1612380483940655207),(1582,12282232895),(1584,102814740168732),(1586,131953073193023),(1587,102814606057617),(1588,11745304721),(1590,133053390708902),(1594,12550668427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c225fc4bf13f9 0x3442a38587027a 0xa8c2ad8b2903ea 0x1ae6187826102c2) (w 0x6b40da85970a8d 0x191c5a382a30ab6 0x148412e851b0d72 0x98455489fb1306)) (q (w 0x260c246851f0f7a 0x147c55487bd13f6 0x10ec04a41b584c2 0xc3c28985a313b2) (w 0x16ac3e3443b8a3e 0xa440d7861f16ee 0x146c32382f90072 0x148412e843b168e))) (q (q (w 0x6d428f87b904c2 0x6d423c86f8836b 0x147c12e843b168e 0x26320dac2610a42) (w 0x2c74461425d804a 0x9844c981f31086 0xa9c4ec8287034e 0x2c720f9c2610546)) (q (w 0xa0c27f887917ba 0xa9c15181a70982 0xc3c005443b84c2 0x69c2ad828b095e) (w 0x11e613082a70546 0x2c23c8b691075 0x12bc15381a70322 0x984151855b0516)))) (q (q (q (w 0x2c8c187805488f3 0x10140da847902a2 0xa2c25782a7034e 0x984151843b0ab6) (w 0x2ca41878b22836b 0xa2c0da8213031a 0x69c21d855b095e 0x6d613082a70546)) (q (w 0x15c48c8aa704d5 0x3ac3e689650ca6 0xa2e0b3899e8427 0xca61a0856f0651) (w 0x884401864b0dc5 0x20ac5db43418446 0x11e62178b408877 0x62427fc2c50549))) (q (q (w 0x192e1118c0e8b2f 0x26922b5c3450ad5 0x116453846b98012 0x56069801488b3) (w 0x25aa312c5b70c49 0xc84428475d88ca 0x164e2da85928ebf 0x1762194c3470651)) (q (w 0x267414845d98b6a 0x1362d8804c8ec7 0xf3a2d8c007118d 0x3448f43cf8b6a) (w 0x1b3618c86cc9057 0x8aa41dc31d1555 0x22fc11a422b8b66 0x157e18c855e846b))))) (q (q (q (q (w 0xa3a421c0091155 0xc64318428f823e 0x197618c865c8c63 0x172226ac4a309a9) (w 0x16bc30345c98b72 0x10be073842e8c0f 0x15da423c31d1769 0x16d40544577801a)) (q (w 0x2662dc80988153 0x12ca1a0c21b0681 0x16cc40c44b38632 0x1b1618e86c49033) (w 0xf8a007c5b3001d 0xe419743e3827e 0x1362ba804c865f 0x169a2d7c5af0b9d))) (q (q (w 0x1fa459b45a78642 0x44e0898b248b67 0x2a22dac5b50bfd 0x1fb41a040a98aea) (w 0xdde2b383768683 0x2c7207ac5b901e9 0x8e22dcc30f0616 0x33438e42399152)) (q (w 0x1fd404a859c8b9f 0x7a2ffc4af095a 0x12fa00fc1fd03fe 0x19c37241fd86ca) (w 0x1bd415e87a2897f 0xace15983aa8fd3 0x1b020d2c1a513e5 0x23745c389f703fe)))) (q (q (q (w 0x214611785149097 0x1f843f28821136d 0xb943bb485d91d6 0x1e24158880a85cb) (w 0x1f942da880a90bf 0x7fc4fb48678f8e 0x50414441ff970e 0x21ae117828c8283)) (q (w 0x13522b6c56d15bd 0x4dc44a44cf899e 0x29bc15c833090df 0x10ac31a863702b2) (w 0x21c61a7815c8857 0x2f9c38e81270db5 0x21e61e4879e90eb 0x1f8a446c9670519))) (q (q (w 0x223e59b813d009a 0x201a0cfc35b033d 0x168a1adc7871276 0x3f244fc1f703f6) (w 0xe82450c89f02d2 0xaa4246811f00e2 0x22842c8889706c6 0x228644f81690436)) (q (w 0x1174450849d0b3d 0x59c0fd81f7113e 0x7ec1a5809483f7 0x227c2298169112e) (w 0x12761ba82a083f7 0x227e2328721112d 0x1c62451c4dd112d 0x70c3e048a785fe)))))) (q (q (q (q (q (w 0x22be0e185349157 0x1b9a45bc2650475 0x2882461c809149e 0x1d6c4d948c7879a) (w 0xc3c2d181f514fe 0x3b44388a3a9193 0x250428b81691192 0x7d41798a7f0a26)) (q (w 0x14ea438c30f0b46 0x21c461848c98446 0x101a438c9b302ce 0xc3c470ca7f08ba) (w 0x23ae438845303ea 0x21c422986b90eb5 0xc3c475859f0a5a 0x1acc62548eb8a52))) (q (q (w 0xc3c28b850f03a2 0x73a0e8c87108a6 0x73e187804b1142 0x2c4402f88a10401) (w 0x14bc0e682f3039e 0xc3c28b8167140a 0x23ac0e8887108ca 0x73c0fa88e0839f)) (q (w 0x73e187887108a6 0x21c40e781691431 0x225c4c18aca839f 0x257428988a108ba) (w 0xc3c0b48871039e 0x97451a8970839f 0x7d40a98961165a 0x73c5948055080a)))) (q (q (q (w 0xbfc29a41cf861e 0xaf437541d1819a 0x19ec2f385c083eb 0x12da12ec2ab055a) (w 0x141a2e0c1a30336 0x213429e450786be 0x8ea1b0c35f06c2 0x23041328b71050e)) (q (w 0x119c5c74287970e 0x6a60d4858c88cf 0x179e375812b0df9 0x179c09881230e39) (w 0x1e74249879a8d67 0x21c64f78786909b 0xa1a450c1c30ebd 0x35447f428783fe))) (q (q (w 0xf2c097841c91c3 0xf661ec853c825f 0xe540f7863906f5 0x259c0f8437b894a) (w 0x23ae0048af68c73 0x19720a1c14308bd 0x86c5e848ed845e 0x23ea478c331065a)) (q (w 0x193c08148fb96e2 0xc7428a84a8920f 0x1b141d945158446 0xefc243861c9213) (w 0x156c20284ee9217 0x1c92277cb870ace 0x1c443b9491188da 0x2a62388c31d10ca))))) (q (q (q (q (w 0x4e4486491380e2 0x60e09f8182923f 0x1c4618e87110991 0xec435c81d50215) (w 0x219418e84c90522 0x275a388c7110a92 0x39c3314921818e 0x2d4c2fd82089253)) (q (w 0xc6c628878a8bf7 0xc643d0831d0ee6 0x462499c3b31257 0x704548893b9252) (w 0x237c331493d907a 0x1936441864c927f 0xe43b9892b1065 0x32a4a0c2bd0262))) (q (q (w 0x133a065c0391256 0x9f40f4841106ba 0xfb40f883ab0bca 0x32c07f80ef072e) (w 0xe449587b30eaa 0x250421482bd0262 0xd741e084ce8197 0x107413e81e90822)) (q (w 0x2d640f883ab0bca 0x24ac3d9875507da 0xaf409884730072 0x1c22077c7090852) (w 0x116c59340cb8196 0x198c39487a1070a 0xd4c201830705fa 0xf3c1e4842b0f8a)))) (q (q (q (w 0xad421084270c3e 0x16b41d181af0c42 0x1ecc3aa82231066 0xe43b9892b0fe6) (w 0x1aba1aec7090262 0x16443b485c509c6 0x1d5415482b9056a 0x16408744118fe6)) (q (w 0x2c9c19f80b70716 0x38422d8bab0806 0xca413783050e52 0xfb40f882f914f6) (w 0x146c31186350822 0x188421084270782 0x1d5428f87c50746 0x24ac3fa87f30f66))) (q (q (w 0x1c2409880390ee6 0x32c1ae8809101a 0x29ec208833080b3 0x1ecc3aa86230c6a) (w 0xe43b9892b0fe6 0x109c210880d0262 0xe441cc84f6816f 0x146c40281c3016e)) (q (w 0x18844a4861f14f2 0x1e841d183b9035e 0x24ac1ae880900b2 0x1c2409880390ee6) (w 0x1a843d040598196 0x1ca427b81bb0386 0x2de1c9844b073a 0x1904150836d0f99))))))) (q (q (q (q (q (q (w 0x3864958039076e 0x1f1407080611195 0x10dc22640e18a3e 0x3843d08a7914f6) (w 0x109c23a80b70c6a 0x1fcc3d987550842 0x110421687090262 0x2524499862900b2)) (q (w 0x24ac3b988050772 0x2f243c540b78072 0x24ac21a83310d3a 0xe449986290262) (w 0xc8c05140e18ee6 0x306c1348934821f 0x16ac08783ed0c5e 0xe449587f30f16))) (q (q (w 0x10c27b426f85ae 0x92c00c847d1236 0xa5c2d3829b0976 0x1ffc13782af02f2) (w 0x38410e821f0a3a 0x183c40685310eaa 0x25240be866d0b9a 0x70c16b892b0772)) (q (w 0x24cc3148a79100a 0x92e01c81310ee6 0x84a070c2d701c1 0x2c6c49a84e313c6) (w 0x92c3d0880d13d2 0xe4495841d072e 0x16405b84410262 0x2de28d80cb0e12)))) (q (q (q (w 0x1f141a988f70875 0x23e4220874113ca 0xe449587730772 0x16d429287c48197) (w 0x38417e85c50c46 0xad43c580cb0f42 0x10d41e782a90572 0x88c41985ad035e)) (q (w 0x1ecc3aa80b71012 0xe43b9892b0fe6 0x16602c87090262 0xa5c3e282050a89) (w 0x87c18482730a3e 0x183c21a83ed043a 0x140c28588051266 0x1d5416b83110b46))) (q (q (w 0x111c39484410fe6 0x1dcc15788331012 0x2de01c81311256 0x18d431183c50839) (w 0x87c17d8a7b0b8a 0x4c421a83ed043a 0x147c40440cb855e 0x1dcc15780e19066)) (q (w 0x32c3e280391256 0x110c22280b70f42 0x1dcc3f987b30eaa 0x2de01c81311256) (w 0x17140bc8273052d 0x87c28e86370ffe 0x109c44283c1043a 0x188421a83ed0842))))) (q (q (q (q (w 0x1ecc3aa83a302fa 0xabc41988090fe6 0x1c24098892b0ee6 0x77c40640cb8072) (w 0x20cc404847316b2 0x4c44958773055e 0x1f5405b80cb0072 0x20ea05bc0590e12)) (q (w 0x1714065c1e31382 0x111444e83d50c6e 0xaa415c82b50886 0x16b41d183b9083a) (w 0x1d5428f88091066 0x1dcc49587f30f66 0x8163ea81310072 0x187c1e780cb0855))) (q (q (w 0x6bc15482b5113a 0x88c41985ad0772 0x24ac3f987b30eaa 0x108409880390ee6) (w 0x2022065c429084e 0x10a440680cb0316 0x16438483b1040a 0x205a0c5c0b70f16)) (q (w 0x81628985470b0e 0x18842b7844109f5 0xbe410283bf07d2 0xcc451189350436) (w 0x1fd415482c1058a 0x24ac0d7861f0262 0x1cbc40242138072 0x144c2d1851b0882)))) (q (q (q (w 0x1f1401c892b126a 0x9be02c87d50316 0x9ba194c5ab1019 0x203417c83291836) (w 0x62c3e2853101de 0x206a137c0b70f16 0x188c1d1841d0886 0xcb415a8a7b0b8a)) (q (w 0x1d5410e821f04de 0x6bc30f87f30f66 0x1dcc1db887f0d7a 0x1f5438481311256) (w 0xe40c587c500b2 0x78c4e0820684df 0x18da194c7731256 0xe8c20e8443078a))) (q (q (w 0xedc43f86bd0c46 0x874194828c865b 0x24ac1dc889d0ee6 0x9bc19843298072) (w 0x187c3aa85c5056a 0x1ecc3f9832d035e 0xe449582130652 0x14c4077880d0faa)) (q (w 0x2dc3c5818b0f8a 0x166384813100b2 0x3be10f82b903e1 0x16440480cb0b69) (w 0x1e2c0c587c501de 0xe43b9892b016e 0x1e2a02cc7090262 0xf6c21a841d0196)))))) (q (q (q (q (q (w 0x1c2409880391256 0x1dcc02c86e70442 0x188c1cf8092816f 0x1754310841d017a) (w 0x146c1254093876e 0xe8c22484410612 0xf441eb86230c6a 0xca42e281590126)) (q (w 0xaa415e82b50f16 0x1d540468435051a 0xe449587f30f66 0x1dcc37382210262) (w 0xaf421486588127 0x24c38440cb8262 0x24e05b880900b2 0xae4098808d0dcd))) (q (q (w 0x1dcc38480590126 0xe404640598072 0x1e2a05bc7730127 0x2d4c05b82af1212) (w 0x88401c892b0a4a 0x1c24373812d0ee6 0x146c4198808816f 0x1dac01c87731256)) (q (w 0x16b428d88088317 0x198c08c80e70c5e 0x2c1444a845f0382 0xaa4157878b027e) (w 0x1dcc3fa80b70316 0x1c2402c87e30ed6 0x17ec0a1862e816f 0x1e840e180a3021e)))) (q (q (q (w 0x24cc2e687f50fe6 0xca4495803901de 0x2dc40282af0f16 0x1f8c3b582a90ee6) (w 0x24ea051c70900b2 0x2d4c09f88f7112a 0x22c4495820b00c2 0x1f8c3b980391266)) (q (w 0x28c152816f00b2 0x1c24157878b0552 0x210c0e0809a8147 0xfc428e813f0042) (w 0x88c11088090dce 0x1e2c15280a30436 0x1c243b982a9055e 0x2b62010c0590fc6))) (q (q (w 0x4fc5c884410392 0xb4c41986e71012 0x18a43b583b10042 0x20141db864f1266) (w 0x24ac01c80b70ee6 0x38204dc0590fc6 0x1dcc01c876b1256 0x38609f88928147)) (q (w 0xbca087c7f51125 0x191c0dd825f1252 0xa940b781cf040e 0xbe408781390c5e) (w 0x3843738221051a 0xaa4157878b06a6 0x1f5404d87c50146 0x1f8c3b5892b0fea))))) (q (q (q (q (w 0x24cc458870900b2 0x26e3b98039016e 0x1e8417c80eb08f1 0x1ca41108437051a) (w 0x24ac09f81390dce 0x1643f1876b0072 0x1e2c1a9809b0ee6 0x43c38480a3055e)) (q (w 0x18ba051c0590fc6 0x4fc5c8883f08aa 0x20cc1f686e71012 0x26c051802105a6) (w 0x1643f1876b1256 0x1dcc01c89330c52 0xb4c2d486e68043 0x187c01087730fea))) (q (q (w 0x1dac01c892b035e 0x1fd409e83ea80b3 0x311c589409b8042 0x46c3e2804f1186) (w 0x16a42b9813d022e 0x26c40480210fea 0x23e440682b10f16 0xaa401c892b0772)) (q (w 0xaa45b7409b80b2 0x166010809b00b2 0x23241af81a30d69 0x26e1dc88f907b2) (w 0x2a4409d8af10ec9 0x226449f40a38042 0x2de010813b1522 0xa32070c2210cb9)))) (q (q (q (w 0x43e05b86e70442 0x24f439483810f41 0x24cc09d80a30b9a 0x88428d86e7100a) (w 0x20243ea80210072 0xa343b9876b0b5a 0x43c3b580391256 0x1dac01c87731256)) (q (w 0x102c0f78506821f 0x164c1d288c90a7a 0xf6c11086610d2e 0x15f42c8880c8287) (w 0x50c31482d30552 0x43c276851b1012 0x1dac01c87b30fc6 0x2dc373877300b2))) (q (q (w 0xe74427418b898a 0x1d540c5840d03de 0x68c13b82210fe6 0x20240a1862905a6) (w 0x1f8c08784ed0a36 0x1643b580390f66 0x188405b86e70ee6 0x146c40483db1256)) (q (w 0x1643b580390fc6 0x43a0a1c0b70dce 0xf620c5c4410e36 0x146c40483db0286) (w 0x1643f180391256 0x1dcc05b86e70442 0xe94205809a8287 0x8841ed83cf0b26)))))))) (q (q (q (q (q (q (q (w 0x26e0d78657011a 0x68e2d185110d3d 0x1e2c28e89e1111d 0x11040d1880d09ca) (w 0xbe401087f50c42 0x26c40482a90442 0x2014087808d04ee 0x1dac05b86e70286)) (q (w 0x1dcc01c80590fc6 0x1d543d987f31256 0x68c28f8c268347 0x23413b809b1012) (w 0x2dc3738143100a 0x24ac3f987b30eaa 0x1dac3f180390ee6 0x18ba05bc10f00b2))) (q (q (w 0x8409d80a3127a 0x2d4c24e4021821e 0x1643f187c5184e 0xedc32080210faa) (w 0x24ac01c80b70ee6 0x26c40488050a3e 0x1d54402808d04ee 0x1dcc49587f30f66)) (q (w 0x1643b587e30072 0x23601086e7021e 0x1884346818b1191 0x146c40483db035e) (w 0x1dac01086e7011a 0x1dcc01c80590fc6 0x16629380219256 0x1d92046c399109d)))) (q (q (q (w 0x8409a89391612 0x28e29088088137 0x8205bc5210041 0xe41db410f8a5a) (w 0xcb422f87e28287 0x4dc03c89bf0faa 0x7c41178a6f0dce 0x1fcc3d98755055e)) (q (w 0x18bc010892b0fea 0x26c384418b85ae 0x202401c862f0316 0xb5c08787c5016e) (w 0x4dc04f8c3a8137 0x8bc11686e70c02 0x62e3c582730fe6 0x18bc0c5884903e1))) (q (q (w 0x26c3c5803905fa 0xb5c404892b04e6 0x14d204dc0b70486 0x26e04d818b8072) (w 0x26e04d80390775 0x65c0c2c18509fd 0x2acc1778693163e 0x8bc58886e68347)) (q (w 0x16dc010892b03e2 0x81e095874e8383 0x1f12109c52d0f89 0x2014010852d13a2) (w 0x24ac1dc863f00b2 0x6ec10c40598072 0x1e84331809b0052 0x1dac01087cd01d2))))) (q (q (q (q (w 0x184541843f018e 0x18fc40982c906da 0x24ac31084410772 0x1643ea876b0072) (w 0x166010852d0f8a 0x16602c80b71011 0x2a6415280290099 0x13940f8878b0552)) (q (w 0x24ac02c821b0042 0x26e406876b0072 0x6c429e8ba31269 0x843b48591098a) (w 0x26c0f882a90436 0x1a343b580590436 0x1664958039035e 0x148440483c90425))) (q (q (w 0x13202cc0590042 0x8204dc18d031e 0xe41dc40b78a56 0x6c64e8863f031b) (w 0x8d2109c88314d1 0xaa417c850306d2 0x1dac0f8828d0a76 0xe40d7868d077e)) (q (w 0x29440c341f19256 0x1fd40f8822f0dce 0x14c405b80590fc6 0x1c2415e81c083e3) (w 0x203458988c30b52 0x1dac3fa853103e2 0x1643f181af0d1a 0x43c3e2892b0072)))) (q (q (q (w 0x7c601080a3016e 0x1643f1876b0381 0x230c2d487088383 0x1f8c3fa84c7057a) (w 0x1f1405b87ff00b2 0x164205bc531021e 0x2dc406848701fa 0x1f8c3fa81c10552)) (q (w 0x6bc34681f100b2 0x84051892b0072 0x16601c89088043 0x2742051c0670a31) (w 0xe439740b78c1a 0x110429089c501fb 0x146c38286f90df6 0x2b4c22988970696))) (q (q (w 0x7061fc810f8e02 0x1c1405b85211389 0xe40e086fb0a36 0x258c24386f9077e) (w 0x2712087c10f08ba 0xc6c37a86f318a2 0x190418141c18632 0x1be41e68039076e)) (q (w 0x2c4436388db03e3 0x92e0e0810f0e0e 0x1be438283cd016d 0x3ac37d852d0a4e) (w 0x1c1c58886c70496 0x2de01c81c1021e 0xe41a980a30df1 0x43c38386f30446)))))) (q (q (q (q (q (w 0x20ca051c3550e06 0x1c1c05185b30552 0x1bc401c81c1021e 0x1bbc06b828f016e) (w 0xd4435c40a381c6 0x92e01388cf0112 0x1c0a137c4530f99 0x2404483510a32)) (q (w 0x1c1c37882230072 0x92c3798061021e 0x2dc04580a3023a 0xad601386ee8117) (w 0x22e051811d0116 0x1b1c09f8895157d 0x148c382408b8116 0xae663a808a8147))) (q (q (w 0x7c6073807f03e1 0x70401c89c30519 0xa3608787070446 0x11c41ba826f0df5) (w 0x43c38383cd00ce 0x5e4286426f8382 0x9bc37c85290e06 0x6ec02b81d70e0a)) (q (w 0x7c457786f3051a 0x266c36382b9023e 0x88c045800701ce 0x43c38380b70de2) (w 0x1b1a02bc0390382 0xe0c48086eb0cba 0x43c38387010446 0x1baa045c0570dea)))) (q (q (q (w 0x60c54286c711da 0x43c383808b000a 0x22e02b86f50382 0x2de14388a311d1) (w 0x2540f8c997090d 0x1b1a137c52b0a5a 0x88c380865d1202 0x172c010826f0de2)) (q (w 0x3a406a86eb05fe 0xe4379808b018e 0x1c1c00380570dea 0x148c4bc408b821e) (w 0x26d427887050a4e 0x90c2208487077e 0x221c16f82450862 0xbfc30f88770c22))) (q (q (w 0x1bec375822f153e 0x3a406a86c7023e 0x47441a811b018e 0x15c37a80390116) (w 0x1c1c0e08007001a 0x1b14321408b821e 0x9be08b8303023e 0x1bac24b80c90831)) (q (w 0x1c041dc865d113a 0x146438186c70382 0x18c405140c98072 0x146438180c90df6) (w 0x259c1e6826f0de6 0x13c36386f90de2 0x184036807f00fa 0xe408787070116))))) (q (q (q (q (w 0x1bba045c0570dea 0xecc1aa81bd013e 0x1bdc37685190e06 0x222051c0390dfe) (w 0x30ac08b8529027e 0x70405186f3004e 0x18404580570dea 0x101415a40a38406)) (q (w 0x187c31d83028193 0x4e41e686eb153e 0x236c08b86c70df2 0x32405180050306) (w 0xe40e0810f0e0e 0x28e04580570dea 0x43c383822f023a 0x45411180a28193))) (q (q (w 0x1b1c588813f0de2 0x28e08787070192 0x1cc064c0ad0ddd 0x28c045813f0236) (w 0x1bac2428a9e822b 0x1bd401c811b0272 0x454363822f00ae 0x32202bc10f0e0e)) (q (w 0x22c0518057004e 0x22e232848880af 0x6ba051c0390979 0x140c4a840c98072) (w 0x3540698152821f 0x6be12e8914822b 0x2bc444a890d0ddd 0x7063358020837b)))) (q (q (q (w 0x47c07b81bd0bcd 0x9762008020837b 0xb22137c24d0a81 0x2d3c487428d8c86) (w 0x1b6c3f087b9044a 0x896002861d0fbe 0xa1201bc023006d 0x2c646094285895e)) (q (w 0xd9422742b5968e 0x2544fb42b9812a 0xca62ad802085bf 0xb821aec4050041) (w 0xe41ec42e18072 0xe0658a880286d3 0xe4635880671691 0xe8a1c9c4bf0f85))) (q (q (w 0xe421482b3128e 0x9b62a4826c8567 0x8212dc25b0041 0xe419843978ab2) (w 0xcce01c83328663 0x9aa195c0390655 0x1524203426b8a92 0x3fe01c80fe873f)) (q (w 0x160a1dbc5670041 0xe42c243b98072 0xf161fd80208777 0x14ea1e8c5570041) (w 0xe429c43d58072 0x85e01c821687af 0x14f2130c2610041 0xe443e43d98072))))))) (q (q (q (q (q (q (w 0xe8e01c83a287db 0x821fcc03910e5 0x263401043fb93ee 0x101650680208803) (w 0xeaa203c56b0041 0xe41d943ab8072 0x5f601c817c8767 0x29721dac0390769)) (q (w 0xe430c440d8a92 0x106601c8a788823 0x1072215c54914b5 0xe454f441d8072) (w 0x10c62a48614885b 0x10ca21dc54912b1 0xe41f244338072 0x112601c884487cb))) (q (q (w 0x82225c8dd0041 0xe421b444d8d2a 0x113e01c8620886f 0x8222ac54912b9) (w 0x784010445d92c2 0x117e2a48a0483c3 0x2cc20cbc549032d 0x2d3401044718a92)) (q (w 0x120601c848088f3 0x297a242cb670041 0xe426644978a92 0x12fe5c38020897b) (w 0x82266c8c10041 0xe45ca44cf9726 0x13de01c84fc89c7 0x2f0227dc0390a19)))) (q (q (q (w 0xe416944fd8072 0x13fe01c851885a7 0x172a283c039158d 0xe413d450b8072) (w 0x14362a48afe84f7 0x17f2288c54915cd 0xe403745198072 0x12ce01c84b280df)) (q (w 0x8222cc54908b1 0x1524636426384c6 0x42e2a4810a8a6b 0x8229cc5b10041) (w 0xe42d34095812a 0xf7601c83dc8a77 0x8202ac0550041 0x1a64010453d97ba))) (q (q (w 0x155e40c80208a8b 0x8206dc03901b5 0x1adc010423d847a 0x156e01c86c48ab3) (w 0x822b3c54915b9 0x18b4010456b91d2 0x13a601c84e88afb 0x1b322c1c5491519)) (q (w 0xe442345858072 0x42601c81088b0f 0x822bbc5490aed 0x7cc01041b5836a) (w 0x169e2a4865283e7 0x822a0c0390a81 0x15243ad45ab918a 0x16de46680208b63))))) (q (q (q (q (w 0x82145c5490515 0xe407941ff83fe 0x8ee11d802081e7 0x822e5c8b70041) (w 0x212c010456d8ada 0x179e01c888c8bcb 0x21aa0e8c03903a1 0xe442845fb8072)) (q (w 0x180601c89b48bfb 0x1dc2306c039118d 0x99401046118072 0xd8601c836084cb) (w 0x1a6a1adc03906b5 0x13bc01046158072 0x119e233802089df 0x22ba077c03901dd))) (q (q (w 0xe406546198072 0x76601c81d88197 0x18e2310c0391065 0xe42ed46238072) (w 0x145601c85148bb7 0x23aa196c0390659 0xa1c010462d8a92 0x18be01c88c8850f)) (q (w 0x15ea31cc03911e1 0x6a4010457b8a92 0x4be01c812e8353 0x68a329c03910ed) (w 0xe410341a38a92 0x2de05b8020840f 0x8201cc03904dd 0xb7c010426f8572)))) (q (q (q (w 0x862b480208573 0x1d7a16fc8111051 0x19e40ac84d703ce 0xf641ce835f0c6a) (w 0x1d6447c889d0c5e 0xe7611187f70f6a 0x293a26bc8590f3d 0x29c3a345499042)) (q (w 0x1e522b4c08300fa 0x18be004831911ae 0x18bc08d811f0741 0xf9c208861e8cb3) (w 0x5408f80e31472 0x198e004811b023a 0x1b6a335c2ff07e5 0x18bc32c822f0cc6))) (q (q (w 0x196629087e08c5f 0x18be05382a90c5e 0x28e40e6830d0325 0x19620c9c0090f2a) (w 0xaa436d83a1045e 0x3dc00881930632 0x15a416382c50582 0x64e3ed862f00f2)) (q (w 0x21ec4e88a550665 0x86c1d082911112 0x2c2d181b905f2 0xefc1fa851713da) (w 0x8c168823f0736 0x17fc11e8487069e 0x2c2c1cf8095090a 0x148424c811f0012)))))) (q (q (q (q (q (w 0x3ac293852d0a56 0x4fc51a8029075e 0x68a11ec0830236 0x73c17382eb117e) (w 0xebc11e840112b6 0x68e01485270a42 0x1b6211ecb0b073d 0x17d2162c9d1045e)) (q (w 0x241a78a5103ca 0x14ac29083af01d6 0x44c16283a083cb 0x215401180c30552) (w 0x18742ae80a510ba 0x50c32080c90d5a 0xd141cf844c8047 0x14842d08a2505ce))) (q (q (w 0x2e2c3e340a58a4e 0x215401187bf17de 0x24052855d10ba 0x324356852d0a42) (w 0x8e22085270a56 0x8c22781d90f91 0x148430e8527018e 0x1d8c43d40238a5a)) (q (w 0x222456288d907ee 0x8e29380c70046 0x100421d85b10149 0x240f281470046) (w 0x20c08d811f0a6e 0x68c01483af01d6 0x9fc175894a8047 0x2aca052c2a512b6)))) (q (q (q (w 0x86403a8231050a 0x2b0a061c2e705d6 0x86c11883a10616 0x44e10c82ef00ea) (w 0x2964005839f0909 0x68e0048007117e 0xba40d1802d0371 0x30c089820f039a)) (q (w 0x8fc05282d10736 0x14ac2908499023e 0xa41d780eb0a4e 0x20c08d802318d2) (w 0x2acc2d8844a805b 0x12640e682e90012 0x2a052c5270a42 0x1d411886bf15ae))) (q (q (w 0x3ac052821905de 0xa42958521075e 0x31a401680830846 0x28bc2c540a58046) (w 0x8c435f82850016 0x294175821900ea 0x14ac29083af0846 0x20c0118c690052)) (q (w 0x185410c4023805a 0x31444ad82a905d6 0xebc0148023054a 0x8e041811b023e) (w 0xed2016cc590fc9 0x151456182450c92 0x234439f8375018e 0x57c29685270d56))))) (q (q (q (q (w 0x39c011815d02b6 0x14b4085407581c6 0x8c071807501d6 0x55408340758a56) (w 0xfca011c02300ea 0x85449b40a5855e 0x8e03a8023023a 0xf1a03ac8cf0e65)) (q (w 0x235401140c38436 0x41e1df82168047 0x542089c0d511a5 0xe820d1c3af11a6) (w 0x124c5be41b98736 0x22c41d941cd831a 0x796064861e83b3 0x83e39284330e45))) (q (q (w 0x8563ce84330f35 0x92456d827d0a81 0x1caa10cc3b30b9a 0xf5a118c7e508da) (w 0x1dda11fc3d51072 0x9f63ce879b1812 0x2d74142c1310379 0xb4644a8746858b)) (q (w 0x3dc14288951891 0xf241fc42e9921a 0x1e542da879085d7 0x934308430d8f3e) (w 0x7ae54881ea8667 0x50c1fbc64f1775 0x10ee011882e8847 0x1b42226c5b50f11)))) (q (q (q (w 0x4f41cd446d8b52 0x145e1b18896890b 0x225c38981250efd 0x1b42092c783148e) (w 0x119438981210936 0x1bcc09281310efe 0x49c236877e824b 0x494236c7830256)) (q (w 0x1194099877e8937 0x1cca29bc49b0e26 0xcc0a08b7f069e 0x14dc3688783148e) (w 0x47c092849b0e26 0x50608f81ea824b 0x5060a0846d0e25 0x50437981230e25))) (q (q (w 0x4c4471877e83d7 0x5060f581410de6 0x1b4409983830efd 0xd43bf41eb8282) (w 0x1c4c09081290de6 0x4940a086d103d6 0x49606a81168243 0x1e0c244836314d1)) (q (w 0x2bd2094c139091a 0x171c24441418272 0x1644154863883d7 0xefc2a380d103f2) (w 0x5a40b08167089e 0x3461d9862909c2 0x144c2a38bc30c29 0x19c27f41f989c2))))))))) (q (q (q (q (q (q (q (q (w 0xa4c10d82330992 0x132415482d28467 0xfa436d85210b22 0x115c14980d103f2) (w 0x110422988b509c2 0xecc314851302d2 0xfbc26c40d18636 0xfbc43a80d087df)) (q (w 0x144c0b488b509c2 0x153a068c45b08a6 0x1484264827d049a 0x19b42ae8293098a) (w 0x146c18d817d11fa 0x34458d89b30a3a 0x12f41a0445784ba 0xf1a236c24d07da))) (q (q (w 0x132423686d30442 0xfa44c1852110ea 0xecc31484570a8e 0xbe40fb856f0a36) (w 0x168c1348b1b1366 0x144c0b4829301a2 0x1e52068c25d0636 0xfcc08f812b07d6)) (q (w 0x1fea22bc71505ca 0xb7425e892d0eea 0x183c2e68457049a 0x148428d84c90766) (w 0xbe418d81690526 0x34422a8315061e 0x117a068c51d04ba 0x2b3222bc167061e)))) (q (q (q (w 0x58400f88230066 0x105c060401f83ee 0x7c35983e9023e 0x47c289816910ea) (w 0x5840b382cf062a 0xce0938012803f 0x5a414983eb003d 0x227c2d2401f823e)) (q (w 0x168c28f809483ef 0x7c289845507d3 0x4ac3ca401f81a2 0x12f4445445f8e2a) (w 0xae4126850b0a36 0x13241d985cd08be 0x144c149851f0a42 0xc5417c831b01a2))) (q (q (w 0xfaa22fc01f061e 0x5a422f846d823e 0x168c13c80b088bf 0x34422f851f0a3a) (w 0x13841f7449b8a26 0xfbc523826887df 0xffa1f7c51302d2 0x15742a043ff89c2)) (q (w 0x9a452384e10b12 0x5a409986d3049a 0x47c481851308ba 0x126c18d845f07de) (w 0xd343ee445f803e 0x291c0ef83ff0466 0xfbc22f86db04d2 0x7c28981690936))))) (q (q (q (q (w 0x168a00fc16908da 0x8ce18a851308ca 0x7c0b481f9148d 0x1f7a0fcc2690636) (w 0x146c22787c90362 0x7e41df81df0882 0x8cc18d801f01a2 0x228440041df84d2)) (q (w 0xc5422a41f98f46 0x3441f441df83be 0x144c18a81df0467 0x8c611887d683bf) (w 0xc5638c866b0f21 0x3342c282ff1711 0xfa63e887250f3a 0x154a1f7c2ff0a15))) (q (q (w 0x186c26443ff8c16 0x5f433682930a42 0x147c3e0445f8636 0xd04270837688db) (w 0xec414581bb09f6 0x15bc264817908da 0x2134187859f0a42 0x144c149845f0926)) (q (w 0xd06068851b0636 0x115422b82e508a1 0x3f43e743778a26 0x114428f87be88a3) (w 0x1fec18785a30882 0xddc28d83410f36 0xc6c00f85130526 0xfbc391434181a2)))) (q (q (q (w 0x17dc1ff4377989a 0x16144a780cd0a36 0x1734314801f05fe 0x5f447e866d0766) (w 0x77c1a083770636 0x124c392445181a2 0x157428d860888ab 0xffa22bc5130b3e)) (q (w 0xbe41f9851b08aa 0x23f41bb845108ae 0xd04126817d0cda 0x34418d81df003e) (w 0xdde15883f28683 0x1f5a228c5cf0f91 0x14741a04455819a 0x115622a872a8683))) (q (q (w 0xedc22bcaa90351 0x117c1bb845488bf 0x77c00f80d10526 0xdde16b83410636) (w 0x146c30c892707e5 0x7c14985210992 0x115a1bbc3770636 0xa4c1bb83b705ae)) (q (w 0x30c5f143778682 0x9e420984eb08d6 0xb941f940c38636 0xa4c28e80c31636) (w 0x77c00f80d102c2 0x117a061c3770636 0xa4c061845d061e 0x1332061c3410a26)))))) (q (q (q (q (q (w 0x147c13740d18552 0x10140b489830a8e 0x77e1a080c30a26 0x86c18d801f078d) (w 0x10140b48ad303be 0x7e1a080c30a26 0x144c00f82f90465 0x7414b401f8682)) (q (w 0x149404a401d8532 0x2dfc48682d08187 0x4c4119c11f03bf 0x3de23281bd01ee) (w 0x6f638081230e41 0x3dc359803b1202 0x2d840938bf281ef 0x9e628b89bc84df))) (q (q (w 0x21d407b826f02ca 0xa640b582788533 0x9e214cc0f710ea 0x21d407b829902d2) (w 0x20c120874684f3 0x11343bf407d80fa 0x5f2120c1210ef6 0x4cc3a3429991fa)) (q (w 0xbf424a42d18026 0xdde158849e8683 0xcae1d986290655 0x39607280e90e6d) (w 0x12202c4531151 0x11563cc844d8046 0x2b0c1c68c510f31 0x5a40b581650632)))) (q (q (q (w 0x47c1548b36871b 0x88c1e382e108af 0x147428f80b088bf 0xecc314845f0fe2) (w 0xe3401180050686 0x12bc2cf82f91152 0xbfc0fb40b1895a 0x12b4257834305f2)) (q (w 0x187c15482e083ef 0x324002850d0fe2 0x594293851b0a46 0x117a235c38d02d6) (w 0x44c58641e583ca 0x1c84154811f121a 0x8bc32e832b078e 0x7940028b110dbe))) (q (q (w 0x2d820f2c1f7071a 0x86c110854707e2 0x12ac0b4816502d6 0x115c1e343f1895a) (w 0x17441c683f10656 0x7dc1c681e50fe2 0x1fc2058c0b10f32 0x17440f2c22307e2)) (q (w 0x23d45f843f1871a 0x5940b582a908af 0x24841f9445f82d2 0x1e0c22f81f70a16) (w 0x11b63cc838d0162 0x139408f883d073d 0x11b4011800503ca 0x1fe43c1838d068e))))) (q (q (q (q (w 0x652236c0b116e2 0x1e40c18895022a 0xcac10d81e5000a 0xe343e5879903ee) (w 0x4e4058816508be 0xd0c01b80c4822b 0x8bc3f8403782ca 0x1c0409683a107e2)) (q (w 0x4e408a86df006e 0x594167845f071a 0xde0588b7102d6 0x9bc505858508a9) (w 0x5a40b581650dbe 0x22fa08ac721071a 0x2c422f83f305f2 0xd745e64183871a))) (q (q (w 0x45409f8183037a 0xecc314846d006e 0xb3c22f838d068e 0x2dc43fc816b02ca) (w 0xde20280b10f06 0xad2058c895119d 0x124c22d83b50cfa 0x22fc4548b63062e)) (q (w 0x5940b5851d0a3e 0x1c0208ac38d02d2 0x1c84063813111fe 0x1f6c2af8619078e) (w 0x60e1c68005006e 0x146c3f681c30229 0x148416b838d000a 0x116c28f85fe822b)))) (q (q (q (w 0x4542ce88bf062e 0x5a4257816b05ae 0x19942274115895a 0xe3425684ab078e) (w 0x4ac454844105f2 0x1e6445f83110e42 0x45601b87db022a 0x116c06184bd0fd9)) (q (w 0x167445f82f9062e 0x5a4257816b000a 0x90c3cc838d095a 0x116c2ff40c38b56) (w 0x14b42ce88bf062e 0x12b40b484af02d6 0x18b403740c38186 0xb146348b60832b))) (q (q (w 0x5a40b581650266 0x10f20dec0370fb6 0x11ac22b41e58882 0x60c19587ed0552) (w 0x5ac0b280050446 0x4543f8838d02d2 0x22fc17c80c30f32 0xf240de844e8187)) (q (w 0x1104061852d0f7a 0xdc3ed838d1152 0x1c82061c1150fe2 0x4c409587010fb2) (w 0x4c606180370fb6 0x30a0c1c2c70b21 0xd4c05440c38046 0x163c29487f917e2))))))) (q (q (q (q (q (q (w 0x12ac257843d0f7a 0x188415480370fb6 0x4c40b4816b02ca 0x30c00280c90cae) (w 0xde1c681150fe2 0xbe401b84410b49 0x4c406180050b5a 0x1fc41c684ad095e)) (q (w 0x2a62d48037822a 0xcba061c6210f3d 0xedc2fa411592ce 0x59615783a08263) (w 0x2520b4c2310f45 0xe44547416b873e 0xd220dec4fb0766 0xdc44b41f7806e))) (q (q (w 0x9be01b88b48463 0x260a15ac0371149 0xdc00842c5806e 0x2e01b800a8023) (w 0x61a188c0370d81 0xdc58f4187806e 0xd0e01b8b3a862f 0x1db21a3c037165d)) (q (w 0xdc1bf4349806e 0xe3601b890086ff 0xfaa1c8c0370915 0xdc2a143eb806e) (w 0x9c601b827087e3 0x2c82202c0370ae5 0xdc3964455806e 0x8ee01b823a88af)))) (q (q (q (w 0x179222dc0370b95 0xdc326445f806e 0x2de01b80b688d7 0x16a109c0370425) (w 0xdc0f5405b806e 0x59c1608346806f 0x11b617c85ac83d7 0xcd423f81c30211)) (q (w 0x11fe3c78319066e 0x122e14c83371285 0x126e19a88810489 0x12ae25d88410319) (w 0x12be19b84ad82f2 0x14843b083210959 0x12b619b851d0f5a 0xcaa264c3370c35))) (q (q (w 0x1a9417c85e3055a 0x1eac2ba80770b3e 0x1574111833b0e72 0x23f42a9824707ca) (w 0xc8425687b102fa 0x2ccc19544d9866e 0xcae26c87b50562 0x281a26cc1e30be1)) (q (w 0x2a1c37b87170246 0x19c3d486d51376 0x1904105881300c2 0x19cc33886291162) (w 0x1eb43d281790992 0xc8419a85230a4a 0x12b43d887610446 0x12be19084ae8993))))) (q (q (q (q (w 0xe4444d844109f9 0x1ea436a8407027e 0x18fc1c7881300ce 0x1eb429487a5031a) (w 0x1ec41908335095e 0x140c1954391895a 0x25242a984f30486 0x6340dd81bf11fa)) (q (w 0x1ebc1c8810902fa 0xc8419b83350992 0x12b43d887610446 0x31c4cc86d4837f) (w 0x91403080670f52 0x18fc327838f1026 0xcd43d3818d0286 0x1ec43b0832104ba))) (q (q (w 0x1d84190848b095a 0x1eba190c1bf0f1e 0x1e940df847f0a4a 0xc8629681bf8642) (w 0xdcc29985270d01 0x19b431f8949096a 0xcdc19a817d031a 0xc6419087a5037e)) (q (w 0x1e3c25687b10f5a 0xc8401181be8643 0xa6614c85528643 0x6fe0df852b0641) (w 0x1eba190c5250f49 0xcae290847f0a36 0x1c5c19582610b7d 0x6dc1228447018e)))) (q (q (q (w 0x1e9c19a873b0c9e 0x1de4290876104ba 0x121a195c7a9037e 0xf1428f82c5012a) (w 0xa1a162c32b04ba 0x6d41d8832b812a 0xe4612e81bf0ef2 0x152203c4c10801)) (q (w 0x133c32a8455061e 0x69c0c8840706ba 0x1de420082610546 0x22b43d44191837e) (w 0x19c4320881306e6 0x2540c887ad13e2 0x1ed412e8337066a 0xb143d883b10722))) (q (q (w 0x6460df8779036a 0x91203fc07f0f49 0x1a0c32783918cde 0x70c32a84f900fe) (w 0xcd419087af06ba 0x1e9c0c8878f066e 0x1fe3d2835304ba 0x193c38b82ff0965)) (q (w 0x126c08980c7023e 0x6443c788d30236 0x1de43d2825d0f4e 0x20403f8761037e) (w 0x1fc3b0835d0caa 0x1eb203fc7a506a6 0x18a421640818a56 0x1c5c36a8651045e)))))) (q (q (q (q (q (w 0x31c09c813f048a 0x1ec419a811d0236 0x1e9c0c8878f058a 0x19241c8411384ba) (w 0x44c3d488130c7a 0x1fc12e87a7066a 0x45a089c2c50f62 0x33438b80c70272)) (q (w 0xe3c31e8649048a 0xcd403f811300c2 0x6443c7825d0f4e 0x10a414387b48643) (w 0x23fc37b828505d6 0x33438b83210f52 0x6dc1228441018e 0x1841c7863d0c92))) (q (q (w 0x6443c7807f0226 0x9743d382c50f62 0x1c4198407f866a 0x24426280bd0b22) (w 0x175c314822f0892 0xe3c31d868d0c86 0x15942a840bd866a 0x1a1c20c82db0c66)) (q (w 0x79c35085090f1e 0x91434084f90376 0xce419b83350f4e 0x285c3d7807f0676) (w 0x1de405e87b10a36 0x190c31487b5037e 0x18f4491867d0c92 0x11040138335071e)))) (q (q (q (w 0x1b541e585db07f2 0x18437b811f026e 0xcd408e88ff022e 0x10ac0148654817b) (w 0x1fc06b80d501a6 0xfe2089c1bf0ef2 0xcd405e83cb0852 0x1b5408f88ff0dee)) (q (w 0x2f60898117026e 0x21c3b0822100b1 0x18405e82910f4a 0x4dc36a811f023a) (w 0x6fc3bc8113022e 0x31443b040598f52 0x1de418c831d0f1e 0xcdc14c4087837e))) (q (q (w 0x21c12180bd80fe 0x64619b84aa8227 0x1d84310851d0f61 0x5bc0c887ad1166) (w 0x44c15182a70552 0x16438b812b010e 0x1663d481bf0ef2 0xcd41c786410e75)) (q (w 0x19c43686d4810f 0x21e02c808700c2 0x1d8404383510f49 0x19b442d84ba810f) (w 0xcdc05e817d0486 0x1d8404387ad063a 0xfaa043c1bf0ef2 0x177c12982fd09b6))))) (q (q (q (q (w 0x15e43d885ed0c06 0x20544f8819d02fe 0x5f413a866d0976 0x1eac19b80bd07ca) (w 0x6fc00180010e72 0x1fc043820300b2 0xc64628878e80b3 0x6fc3bc87ad00b2)) (q (w 0x21c29587b5010e 0x44e295808680b3 0x19b440a84c50b11 0x1eb41f2817d0aba) (w 0xcdc3c783190226 0x5fa02cc05900fe 0xcdc25d8815033a 0x21c10181bf0002))) (q (q (w 0x94c30285ef0102 0xf940be82750cda 0x6fc0018337017a 0x16416b808700fe) (w 0x6fc3bc808718a2 0x1654243400180b2 0x16609b811a8007 0x1e7a03fc5970015)) (q (w 0x158426a408183a6 0x85a043c3bb0772 0x1cc08e40bd8782 0x9aa095c0eb0227) (w 0x4dc611417f954e 0x1b9409984e48323 0x11f2099c80b0f12 0x6760f68223043e)))) (q (q (q (w 0x3400480150ecd 0x48c2c2401581a6 0x189442f83f2837f 0x79e18e80c90c3e) (w 0x7b63e18bef0c41 0x5145ce846103ed 0xf242b1840909ce 0x171430384c70786)) (q (w 0x78c27287810f0a 0x8240a4819b16ca 0x63444e88f90416 0x7b411181e704ee) (w 0x51600086210736 0x181c1e480a90efd 0xe6c111878d0f0a 0x94e054839a8337))) (q (q (w 0xf2421e840b0739 0xab412988b910ce 0x19c5d9819b0b02 0x6343108277028a) (w 0x7b40f3814310fe 0x1ac03485ba828b 0xbbc3cf40698002 0x834035c1bb05b2)) (q (w 0x284139867b00d2 0xa6c14b84e50486 0x1e2440e880b10be 0x7b40a287ef0ea2) (w 0x63444e817d110a 0x1aa0a2c1e705f2 0x1f82035c24305f2 0x1f4c09f810310aa)))))))) (q (q (q (q (q (q (w 0x16426b88cb0236 0x642dd8043007e 0x1ff403d806b0a76 0x2841da86490c46) (w 0x19ec40e885f0536 0x5f444283d304e6 0x80c27287ef03ce 0x43a8880b0f12)) (q (w 0xc640408c64807f 0x196c13f82d48087 0x31743bb406b854e 0x68a081c31b0632) (w 0xa9403a810b01d2 0x1c4316851104b2 0x1ddc14883b115fa 0x66e432831b0632))) (q (q (w 0x1ddc129c0710549 0x117a12cc31b0632 0x96c12e839702d6 0x2bf40388263078a) (w 0x1ddc0cd82910762 0x13320b5c31b0632 0x26c43242638336 0x1e8c3ca831b0eee)) (q (w 0xa9204dc31902d6 0x1ddc0b5809b00d6 0x207a035c31b0632 0x131c527868d0cd2) (w 0xa443d1825902de 0x40c09f86d30f36 0x1ddc03584390086 0x112a021c31b0632)))) (q (q (q (w 0x149c1418263053a 0x1ddc432819b0086 0x1ddc129831b0632 0x1ddc489831b0632) (w 0x2e6c432831b0632 0xc64432831b0eee 0x584138404380e2 0x10c47b83431872)) (q (w 0x9bc161814680d7 0x10bc082810108a6 0x9455d88ef142e 0xa9461e811d0e22) (w 0xc7462e802311ee 0x1fa012c06b0086 0x1c4012406b83d6 0xdca012c0430876))) (q (q (w 0x2af2021c1b708ea 0x50a038c00b062e 0x135c1f9407f804a 0x80c4bc409b804a) (w 0x940a2876e8203 0x200c0ec88628207 0x292082c025000a 0x124c40140a5804a)) (q (w 0x22cc54b806e82c3 0x4e430e830282d7 0x944b481648337 0x1f0c24e880282cb) (w 0x76601280c8836f 0x135a0f5c13b1495 0x4d408a808912be 0x34004811f0276))))) (q (q (q (q (w 0x187427b4115804a 0x47c09e87270fc2 0x31a43cf811711fe 0x100c3e988db0046) (w 0x187c08a811684a7 0x1e7a08ac25303b2 0x1944af85bb035e 0x2274442806100c6)) (q (w 0x20740c6817d09fe 0x27c1ae83510ffa 0x1e2400287ef0ea2 0x1b944b38001004a) (w 0x18e129811503d6 0x241a8874b00dd 0x19603186450fc2 0x135c06682431885))) (q (q (w 0x74c040816b0cc2 0x19430e8089042e 0x4743f0872710aa 0x191447f811f0276) (w 0x340048063022e 0x18e05684030fa6 0x2452032c0250745 0x14294881d055e)) (q (w 0xecc30780630e0e 0x20629680250f12 0x18403d89670ab5 0x2ac1d9811f023a) (w 0x1400489791086 0x2042968529004a 0x45608f890c8103 0x1202040c08106b9)))) (q (q (q (w 0x3340df816b93d6 0x187c16b872709ae 0x6fa0d7c0250192 0x89c19641d3855e) (w 0x1f8421a85070832 0x47c09b81390dca 0x1d44064861f121a 0x1f4c03187070fde)) (q (w 0x404087c30806 0x78416a41eb804a 0x6440cd41e18896 0x1e240a18641121a) (w 0x2043e180d303d6 0x6bc3834081804a 0x100c3e9808100c6 0x32430f81d28287))) (q (q (w 0x20439380630e0e 0x20601281430f12 0xf041828307180d 0x3bc0528421084e) (w 0x1c9c42a8519089e 0x243e180890e1e 0x100c0318707001a 0x8c00280e3023a)) (q (w 0x2043cf883d023e 0x1ec0b240c9804a 0x1f8403187070192 0x8c00280e3023a) (w 0x2043cf883d023e 0xbb410640c9804a 0xecc1f988b105f2 0x3ec154816f004a)))))) (q (q (q (q (q (w 0x3243c4825f11ee 0x474002811f00c2 0x1e7c0718023107a 0x202a064c0250102) (w 0xfcc3c482bd0d86 0xbc417c867f014a 0x1e7c07180630e0e 0x113207dc0250102)) (q (w 0x45c3c4813f02ca 0x3400480fb189e 0x1e7c07180630e0e 0x18e01280c90102) (w 0x1e7c031811f1079 0x9410540638102 0x32601282088103 0xcc2071c0250419))) (q (q (w 0x9419740fb804a 0x66e012829a8287 0xa7a0d7c025093d 0x9414b41eb804a) (w 0x71600081c48413 0xeca105c0250755 0x940be420d804a 0x89e01283b482fb)) (q (w 0x3f20c6c0250319 0x42e140fd804a 0x96600084d084a7 0x18d212fc0010679) (w 0x445e42638002 0xa46000863684eb 0x1214bc0010b75 0x9420e4005804a)))) (q (q (q (w 0xa6e00085f88533 0xf9214ec0250865 0x94227429f804a 0xb160128b768587) (w 0xf1a16dc0250951 0x9427d42eb804a 0xc0e0008bbe85db 0x9ea067c001019d)) (q (w 0x16ba13dc001004a 0x942da4307804a 0x2660128098862f 0xf72007c025001d) (w 0x9406d4319804a 0x606012818081b7 0xf9a18dc0250741 0x94115431d804a))) (q (q (w 0x42601281088457 0x3ca190c0250a81 0x942f340f3804a 0xcc601285fa865f) (w 0x17f219ac02507e5 0x40cf4337804a 0xce60128600833f 0x3ba19dc02506b5)) (q (w 0x9431040ef804a 0xd0e0128622867b 0x600080250659 0x4ba196c02506d1) (w 0x94103412f804a 0xd6e0128652840f 0x28a112c0250449 0x9401c40a3804a))))) (q (q (q (q (w 0x6c601281b08073 0xb8216fc02505bd 0x9415942e1804a 0x83e012820e8567) (w 0x6f20dcc0250371 0x9418a41bd804a 0xda60128376862b 0x108a186c0250619)) (q (w 0x940e64373804a 0xdde0128924839b 0x86210ac0250429 0x9400e4219804a) (w 0x9060128240803b 0x7b2061c0250185 0x940a241ed804a 0x96012803e828b))) (q (q (w 0x1c9c09183b70289 0x90c248870f0652 0x13a410484bb0dca 0xabc0118005103a) (w 0x83430787890ffa 0x151201fc17d0cda 0xfa091c35d06aa 0xfa1c7c5b706a6)) (q (w 0xf8c1a1403f8a8a 0x6d43c4852d055e 0x18c1c7803f0762 0xbe409f892e807f) (w 0x1e24157833502ca 0x19dc29580050e0e 0x1c1c01f83550246 0x2a44b3403f80c6)))) (q (q (w 0x202c3c484e50a56 0x154430867e8247 0x48c1498261054e 0x19dc01f84b1016e) (w 0x97404a81f100c6 0x14098802480ab 0xd441a581b50a5a 0x15602a80258762)) (q (w 0x1541a980950069 0x1c9a01fc25d007e 0x61c37287cb024e 0x123202ac11f091e) (w 0x47c02a8095056a 0xfe12e83c5007e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123314123386406114666217497),(1,134706081046736),(2,1425454),(5,98967590600839),(7,990858444381028384),(8,98967590600851),(9,657604719695413264),(10,113261375889555),(14,767611684168065468537604784168),(15,16174653495),(16,136901345615986),(17,1532079),(18,8855369503315438993440),(21,24846642993039092099235815724867576661325478240270),(22,9150593986731289845789),(25,5387097863744825597981),(26,15101296793),(27,123708950970525),(28,63779392413751),(29,85772108693537),(31,1080987618177335408),(33,104584406258605859199901770),(38,1035928528602734689),(43,15100739608),(44,10537279630),(45,48362825755862776908226697),(49,16107331696),(50,53332488683552),(52,14351922699557398528015),(53,1121499123834781831),(55,9150666050926625734753),(56,6899906536868590977159),(58,80273610948662),(59,13726043988680449474644),(62,1008902533597487137),(63,428),(64,1360113478899384334),(66,13892796551),(67,511804786755282129721090455014657052999714),(69,15100805277),(70,269902968788146322503121567778),(73,30789479956497),(74,121510666289266),(76,4464621025927824343072),(77,8855274910680699306016),(81,1116992773347049504),(82,32989040082969),(83,12349530259),(84,15100747921),(88,824246702538104970),(89,66496823744058005826723980),(91,136904701649010),(92,7822140148965404983432),(94,12986944727638216384544),(97,8855274856800871374880),(100,1360113478899417102),(101,4464548958985185861649),(103,14942272559708702466054),(104,16711041081),(109,6174760986),(110,846779546028187787),(111,1116995522328051832),(112,32438747373585),(113,1360112928808026126),(114,986390583378493498),(119,25841274978329),(121,74962256181087482048905248),(122,53332421337117),(123,14832304161),(124,109412029908202684592807978),(125,175925618933792),(126,58830046847055),(127,1585320401323098144),(128,1035928531555631151),(129,74962256311734759511736352),(130,72544183036792158325964814),(131,1585381974309830688),(132,58830449360938),(133,8486484171884657164403),(135,109416530913750071848165423),(137,10335953031),(138,10537295905),(144,12214255649),(146,10738704523),(148,123707273224246),(149,120409073787015),(151,436897547668365329),(152,1121528264047263858),(153,74962256072996693952176176),(160,15101288605),(161,175925887369248),(162,74962256289203565623631904),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(176,8855491060922825105507),(180,104581233990652159331631224),(181,824191721117523994),(182,194621209362531),(190,420),(191,990891985593319539),(192,411078048925822023393198867443441444667426),(193,136904768413849),(194,136901480013993),(195,123709286916241),(197,32989308600346),(198,424),(200,12282208401),(201,9187487455640946892896),(202,614090803521065538154591576161),(203,74962256307208068395270259),(205,1396146674501730326),(206,4021732510230953451554),(207,3166841946426044148029137236295895989476368410),(209,96218475872402),(210,12282372265),(212,9187577551273732784242),(215,175925887434784),(216,58829979648079),(218,102816619053134),(219,827016490425814930981164548110),(220,1116992773346951200),(222,69520835506133846121111594),(223,1441184320109912089),(224,1121525514999611506),(226,264949393471234821048244518918),(227,247605539200129040543652315146),(228,1310747),(229,10994736881380184383498),(230,517973337956999210),(231,123707608981677),(232,50031738830877),(233,1441184320042803225),(234,1261703),(236,413),(237,1053937981860438154),(238,1053944578930204810),(239,1008894287998492768),(240,8338761585115591278706),(242,12987503185538090393632),(243,9150666024530091565088),(245,124523824041332732282142752),(246,74962256181103973447884832),(249,102816619380850),(250,702645112874147868),(251,14228750536),(252,6125901788082387373775800200724527),(253,15100944557),(254,16108036263),(255,136903963025522),(258,75264524538506283131994285),(259,53332421509149),(260,1396146674501828646),(261,66528238829624),(262,432),(263,8634112140179990167580),(265,1085491220086784157),(266,8634112156672664748070),(267,1585320401323032608),(268,517972784979550255),(274,4868357728522676066388554661232682),(275,416),(277,1441218403963764753),(280,15101305032),(281,1008892637925343265),(282,129756399468732),(284,132506252443867),(285,1121495274805854322),(286,72543851193608898044100723),(287,61146921975065661993044060364001869858),(288,8855446074959027961910),(290,190221619118106),(293,6899906537966357569674),(297,1823976541990764550),(298,1058466873409495179),(300,61146942257474661218891842470466420808),(301,100617462112370),(302,1794162),(303,1805998431794724936),(304,102816619585650),(305,1824012830304206920),(306,16711491698),(307,837769598330101906),(308,132505916514461),(309,819754100241612915),(310,837768498751094899),(311,14832853192),(312,102816619495563),(314,1747451636638908488),(316,121506505031713),(317,299615948062349129859136684064),(318,7261682063565781206096727329161263),(321,15705358563),(322,123155503652897),(323,16711909490),(324,720662262310920328),(325,842273197487636595),(326,237499880955918),(327,1013412730965786657),(328,1837523629186318408),(331,1751918947952836614),(332,53332220182560),(333,255045873156951779398740230154),(334,63229100089382),(335,7785570402),(336,1504246261309063182),(345,6936520760599708434457),(348,1121526064218751090),(351,24831221795),(353,53332488618016),(354,1441218407722090521),(356,183623811194894),(357,1121530463137374361),(358,8486430116046624153744),(360,8264798949741574537249),(361,1441182670238515217),(365,544988887132012576),(366,1414163272303001642),(367,11142617126028152455182),(368,1441214007192518703),(369,120408805433478),(370,1116994974383554617),(372,1008894287998550049),(373,4026925088),(374,26391433527334),(384,1080987066341130273),(385,15052993577442286829597),(387,544997684231733304),(388,247606446115881701997610811420),(390,72543814246066556087255072),(392,98968060395688),(393,1163297),(394,7600896313666168094752),(395,508960090113040416),(396,11807033199947459985440),(397,3758489632),(398,96722330548270654896406560),(399,1072111691360620170398830813226),(400,7785570354),(402,842258351462817825),(403,927825094242844729),(404,134155586650226),(405,136903829078130),(406,62129386946608),(407,1080959577744703520),(408,62126433763345),(409,4243233054552609906714),(410,4026990624),(411,4464621021529240764433),(412,4169450593402606714912),(413,96723216208173269390852128),(414,62126165450784),(416,503637012845616322071954952623687146471458),(417,1080959577744670752),(419,842274297670369415),(420,842273746907775115),(429,2213875027614258954266),(430,1204338),(432,279801350429790208583092281358),(436,1441218405239021600),(437,1310855),(439,183624683610189),(441,50583642431514),(443,11142315338119445266446),(445,2211005499581924213504224828604426),(446,13892845713),(447,120410752016538),(448,9150666053128802877545),(449,1843357),(454,1843345),(457,8855364976076176875535),(461,136351656902713),(463,119860995702899),(466,12987016787981636993041),(471,11745312903),(475,16712114290),(478,14698496157),(482,1745010),(487,15200626076826045120544),(488,16443138162),(490,1657386792527724592),(491,1657386792527921200),(492,1657386792259289136),(495,1008894837753905168),(500,4746623645332425819207001845456928),(501,16175079584),(502,1441184870067208224),(503,517946396431851546),(504,136905372737736),(507,1932094823784374298),(509,136905037152370),(511,111838846701080563272851511),(512,102816619479154),(514,15101190297),(518,1040433780785995891),(519,129205167079563),(520,3383355),(524,1441184319908610073),(525,1035930179346415677),(533,837770147146121331),(535,120409141239947),(536,69520097640890996618289267),(539,32438814507037),(542,12987016787981905813536),(549,136904365719666),(552,8265123215508995792923),(555,9187559539076864024783),(556,1117025213437550707),(557,136901278662770),(558,136905036890226),(559,9187496483181502464114),(563,117110606110834),(565,132506252435616),(566,103911432511520),(567,12987052816778052313120),(568,1116996073694650483),(572,136904768422002),(573,8633796888757374337130),(577,27808651491857247890653213),(578,1117016414861140025),(586,61479127544630898690383651207710572578),(587,1062978718233084019),(588,1859759),(601,15791237118816493502490),(606,481918149437308975),(607,136903963148402),(617,14698127505),(619,1080966175620202557),(620,2150183024433192946639856491315210),(625,113652751966364216383176756),(626,66524144861216),(627,8486511180284925698087),(628,30789479899153),(631,9187496483181905231986),(639,463901001410535438),(646,569508639911113083534869594227),(650,4464621025927287398432),(666,102266863665267),(668,102816619257970),(669,463901001343385614),(670,1058448729051603058),(676,911198830801367131686362013713),(682,109962371203209),(683,127243907139973097386860582),(684,70729060313450380912541810),(685,15975704552955713945614),(687,53330273763357),(689,111230030769542853118722102),(691,8486484175187219120243),(693,16712007794),(694,120958427046002),(696,1121528264315601077),(699,8670811987839701573747),(701,100067639189619),(702,1121528813467705458),(703,11476877451),(704,544997681010171936),(705,1103481976277581939),(706,1441184320109936669),(707,96723215973965194959642656),(713,12987016787981905428497),(723,6899902032168378056819),(726,62126433886240),(728,134704805331059),(729,102816686727323),(731,102816619225202),(732,124807254859944),(734,1053921485226065969),(736,1612345298024603689),(738,15089887040847405711394),(740,34156139337725794039750688),(742,3547451),(746,3514641),(748,12987016787981637378080),(750,3514653),(752,14647165183078376472610),(756,15100780686),(757,10884029392041627942946),(762,1121530463741853896),(774,1657386792527716369),(775,3547447),(776,481917599077490714),(777,9150233609146070204432),(779,9003020034147788226716),(780,481918149437284378),(782,1080987069696835665),(786,1441214007192444960),(788,3547457),(789,297137347494716231541116469282),(790,837770147750010995),(792,264946674421302480245042307086),(799,3481935),(800,3514703),(802,15100756121),(803,8633923006042299809964),(805,8855491099951259574315),(807,3514715),(814,32438814482449),(815,1035908187906162790),(822,3449191),(826,123709756620954),(827,1080944184179867760),(829,14315123789751940145186),(830,3416427),(834,13892788369),(837,702641815480746012),(839,101167352160403),(840,16376365117),(848,12550750365),(849,1116972981198831736),(851,13577348635934461648913),(853,1053922586415644778),(856,8486322008206566809616),(861,8634112177563386011744),(863,131957033582760),(871,70729060313450381449445510),(903,12550643857),(921,819735405792378934),(923,837749804301860922),(925,3506223),(927,927821796849270862),(929,981864992377716826),(931,1008886590141939808),(933,1121528264047124633),(937,126456119541907),(939,10335953035),(942,15101198493),(943,11142297321521979711530),(1004,12550643865),(1012,1116994972370288697),(1031,1639370194860736556),(1038,8855473083357954695207),(1042,136904298660000),(1043,9150666047626010296409),(1045,8633918500243380584595),(1046,3383599),(1048,1396182408629731366),(1051,1504264403250454542),(1053,1360149213027319846),(1054,12550668435),(1056,3481959),(1057,1035928531287408787),(1060,12282380345),(1062,8634112156672665083962),(1065,1441214006924009504),(1066,8855419025868775497821),(1067,1116978477548412987),(1068,1080949679992578107),(1071,1117024661197946937),(1073,11142315338119512449038),(1076,8855274888140710928435),(1079,10537279623),(1080,8634112154473641828406),(1082,123155772473377),(1084,8855274878243026100282),(1087,3514721),(1090,3449143),(1096,837755852756664378),(1098,10738606215),(1100,120407261847691),(1101,15101288608),(1102,3481903),(1104,91277847448039477437923375),(1107,927827290380279867),(1109,8634004010904221769771),(1112,3547439),(1116,1117015865104793657),(1117,113812004143243),(1125,14698373262),(1127,100615112966278),(1128,102814740168794),(1135,14698152083),(1136,10537345163),(1137,15100780689),(1138,8302030243598126940214),(1139,136905372737720),(1145,126455515512999),(1148,3481969),(1149,136904298463377),(1150,3449203),(1154,8486484158686758821927),(1155,1932094823784333338),(1157,1080984870673580113),(1158,10738704531),(1160,104580717175511742178615355),(1162,11437499272096421175334),(1163,13577312604388730871855),(1164,8633918497494601515146),(1166,1630361895557636173),(1167,15100780691),(1171,1117021357562339383),(1176,13577312604388730871887),(1180,11745362055),(1185,1666395090622832695),(1186,16710967353),(1188,3481963),(1197,100617260753031),(1202,128655411232915),(1204,131951059410991),(1206,981886983818403978),(1208,136351858401432),(1218,87971266175115),(1223,15101173920),(1224,100617260679225),(1235,134155519877308),(1251,13577348635934797389872),(1254,101167351947411),(1255,117108727029896),(1257,13892796555),(1259,1261601),(1264,12349530247),(1265,136904768413865),(1269,12281389107),(1276,203426093752418),(1283,11806425144171730042905),(1284,56221876731642478637293703),(1291,120960977395846),(1298,1099010266179010764),(1299,1085491220019650705),(1304,981886983818403975),(1306,15100747918),(1308,1008891537675518010),(1317,113810192154769),(1318,10738679823),(1320,136905305669845),(1331,136904701305001),(1335,15089945614031377539106),(1337,136904701190297),(1338,1121530463137489065),(1342,102816485294234),(1344,1080966725309087856),(1348,842273196279382070),(1349,136904768422005),(1352,10268844167),(1357,11437526324480443850790),(1358,100615716946054),(1362,15101198369),(1367,833262149740863630),(1368,69520097640890996618215539),(1370,9150593952648576835612),(1373,100615113023631),(1388,12765628834750780792858),(1392,13355929156955920621615),(1397,1080981022584717456),(1400,10537279627),(1401,8855364996965891448886),(1405,13208386729564038815782),(1411,87971467477131),(1412,96218006134923),(1414,828762948495360138),(1416,15100928145),(1420,13355924648408021327914),(1421,132505916629165),(1434,16711852216),(1435,12349530272),(1441,810742502202212376),(1450,8633913996085943459883),(1453,67707889381477186628796509),(1458,9150620988537844391975),(1473,34156139337732942140399648),(1474,203426093752370),(1480,132506252443793),(1483,1639371844329496620),(1484,1837530227933798444),(1486,123709823328401),(1487,1116992773615460380),(1492,16711590041),(1495,1067432284041068560),(1497,1116992772810154000),(1505,16712007737),(1506,8043708243427744768027),(1514,136905372401833),(1515,136905372278937),(1524,8634098644228005576842),(1528,9150404814659709632569),(1533,129757070459037),(1539,594245071879327059109264850984),(1541,9150639005135377129515),(1543,8855491099955487432747),(1544,1080947480969617441),(1548,9150422813660022513722),(1549,16711606453),(1556,9150512881256066572303),(1564,1040432681274458250),(1565,100616052555921),(1571,1040432681274572938),(1577,981886984086847634),(1581,1612380483940655207),(1584,102814740168732),(1587,102814606057617),(1588,11745304721),(1594,12550668427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8418087d91821 0x1872012c02500ab 0x3f40d888550e1e 0x1f4c1ab85231006) (w 0x943e187e104ba 0x215407e4123807e 0x1417c880301ba 0x51431483690206)) (q (w 0x202c037820d0f12 0xd3414387c30fa6 0x1543f086770246 0xfc1ae8025012a) (w 0x10c00740dd84ba 0x217c081880306ea 0x190432781311016 0xd542db834f00fe))) (q (q (w 0x943e1809501ba 0x1543f0825d0fa6 0x14b40024025807e 0x10e2398284807f) (w 0x282202ac2130911 0xf8422b40dd8046 0x48e128861081fb 0x2eca093c1f50e55)) (q (w 0x18a417581af045e 0x104c1bf4131841a 0x5960748385087e 0x3220f8c29704e9) (w 0x632109c22100ce 0x11aa128cafb1082 0x14840024275827a 0xa5e2938004850b)))) (q (q (q (w 0x1afa15ac3510505 0x12180c56b04ca 0x21a43c4437f98d2 0xe3e154831a870b) (w 0x176413b835f0c55 0x187c32b814301f6 0xd7e220800e8287 0xf641ea81ef0285)) (q (w 0xe5e29580048723 0x20f451c89850e8d 0x82a1cec89505ae 0x47c1b5420b88ee) (w 0xe8e04a84888743 0x39434583ef0241 0x31c07480d905c6 0x97408f88df0742))) (q (q (w 0x45c4b680e593ae 0x1b408d43ab823e 0x47c43a83ab0767 0xf12119c2330757) (w 0x1f435580050666 0x46c48680c71122 0x4841d0811f022e 0x245a03ec3ab0322)) (q (w 0x76426286770d1a 0x140c08585890a3a 0x54c0af8501059e 0xc41fe841502ae) (w 0x2d405f80c1000a 0xe8408f8c69078a 0x10c1a283890322 0x8cc1d580e500fa))))) (q (q (q (q (w 0x47c1be83ab15e2 0x2d603d831280fb 0x36a059c0d30165 0x112c3518bf10416) (w 0xca205fc3a102ae 0x1d0c0c880bf0aba 0x5740aa815f02ae 0x47c02e80b302b6)) (q (w 0x1aaa05fc3a115e2 0x2fc08583330a46 0x1cdc0c8812101ca 0x2bc408f805d0166) (w 0x31a400280b50742 0x10c234811f0392 0x3941cf405d8756 0x31422f82ce8167))) (q (q (w 0x7dc0af815b06ce 0x4540ab80430166 0x2bc40c883a1023e 0x10e02e83ab00fa) (w 0x2cc069805b0511 0x2d4021809501ee 0x1f41d580e5023e 0x10e1d5811f03be)) (q (w 0x4941d0811505a1 0x10e1d58043023e 0xd8c02dc41303ed 0x25b202ec11f0912) (w 0xec51a8117009e 0x1224231805c80fb 0x1f402ecaa5023e 0x1f602180e5023e)))) (q (q (q (w 0xc461d815f059d 0x105c4e783fd0182 0x47c47d83a1030e 0x10a018c11f091a) (w 0xe7a021c07d071a 0x28d45a1407d815a 0x57c0ad815d025a 0x20f401180130112)) (q (w 0x2ce1d0811f0086 0x10c01888e3051d 0x47c0218c750166 0x1a2c01880328167) (w 0x2cc45d805d051e 0x47c021883d0742 0xe7419281168063 0x10c1d0811f10ea))) (q (q (w 0x1f6417440338062 0x47c02180310066 0x19dc28d86aa8063 0x13fc29d82230386) (w 0x18408d40338cbe 0xce48687370066 0x1fc32083c90591 0x10c28e86768087)) (q (w 0x14019805900c2 0x2bc41be873f0e66 0x64409b8895121a 0xcc03c811a8067) (w 0xce387813703be 0x42200dc01b0539 0xd22021c045008e 0x1374137404581da)))))) (q (q (q (q (q (w 0x192023c2870ad6 0xbf40c0405986be 0x19617e83ec80bb 0x1e1a059c2ff0669) (w 0x2d6084831b124e 0x20200ec5eb0039 0x6fa05fc0e30c96 0x63c29a40c1857a)) (q (w 0x1f241e48515000a 0x3163db87d70fa6 0x34e11783db03d5 0x1e8c17280990f29) (w 0xf240a183d88133 0x128c25283d681c7 0x2ce059871281cb 0x38a07bc2530be5))) (q (q (w 0x8b400e41158d1a 0x45208fc2fd05f6 0xe6a032c61f00ca 0xbfc0988335173a) (w 0x24c208ac7130f12 0xda2092c4a3094a 0x1244194411f823e 0x52441d8750825b)) (q (w 0x1f4448887de826f 0xe62ae80388287 0x171413183030179 0x120a05ec30502b2) (w 0x14d20abc44705fe 0x107c12c415b98b6 0xf2418b843d08de 0x6540024125824a)))) (q (q (q (w 0xac42c0811e82bb 0x1d243c2824d09ca 0x76430f87fd0fce 0x42208fc17d110a) (w 0x154c16c84f5172e 0xbec17e85c50d12 0x9420afc17d11fa 0xc6c0af81a10332)) (q (w 0x8e20c0c493066a 0x2e64084419588a6 0x124c0e185c515c2 0x1c94391870d0e3e) (w 0xf640f7808c8343 0xadc15d8323138e 0x1bb4381808d898e 0x72615e87070dfe))) (q (q (w 0x135c386871f0119 0x16b4046833c83bf 0x171435484e2811b 0x7de2b781f683d7) (w 0x1e4207dc22d01f5 0xab407d420b90f2 0x8ce160868e81f7 0x602068c0d10679)) (q (w 0xbaa11cc49307fe 0x9460ec868d0722 0x12da129c9f90be9 0x53c3a48915128a) (w 0x5f433688850292 0x98e0e1872484b3 0x99a144c55d0641 0x48a133c44b06ba))))) (q (q (q (q (w 0x8640ac829b019e 0x73427c850506f2 0x19f4398878110e2 0x1e140bd8173044e) (w 0xb0c634861c8247 0x15d403b40f381e6 0x94c1ac825f0d4a 0xc3421e840b123a)) (q (w 0x21fc3cb879f109a 0x19f40be88fd00fe 0x30640974173844e 0x4be37a86d30f22) (w 0x12017c02f0171 0x80c04440838106 0x2e610181da8113 0x120bdc18f0009))) (q (q (w 0x844002407980f2 0x76e101852e831f 0x2592108c4990009 0x80c558428f8406) (w 0xab610189188537 0x1215dc2030861 0x37400242c19272 0xb3e557800481bb)) (q (w 0x12168c95b0009 0x2c4400242d9961a 0xc0e101850c85d3 0x1b3a182c2031085) (w 0x80c2ac430d8406 0xc5e10187528627 0x20aa166c2030599 0x80c32343258406)))) (q (q (q (w 0xcbe101832e8653 0x23ca1a1c2030685 0x2c2400243458406 0xd7e1d780048693) (w 0x92a112c2030449 0x80c16f424b8406 0x68e0d1800485bf 0x120c9c1930009)) (q (w 0x80c00a40238046 0x4161018104802b 0x12079c0f30009 0x18b40024185830a) (w 0x237c548865e800b 0x7dc2c642039132 0xa4c08141f789ba 0x40e28d85250062))) (q (q (w 0x16041b3c37f0da5 0xc1c01880d31832 0x1e7c3cd879503b2 0xc1e14982e50f46) (w 0x8b411482fb03d5 0x76427283350d5a 0xcc04d41eb8562 0xac42c082298686)) (q (w 0xde601986e8845b 0x1b4a1bec2f905d5 0x4e402a43898066 0x119c0c386e880ab) (w 0x1cac17c822f0eba 0x187c2c283350636 0x2e142c6439183b2 0xa1c12e8094873f))))))) (q (q (q (q (q (q (w 0x1d7c02084d8850f 0xe8639a879b09fe 0xeae25384a10a99 0xe8434382590bc1) (w 0x12940f78399101e 0x2f0c262832d07ae 0x83445881d90d1a 0x3ec19e82770446)) (q (w 0x7be0ec861f0b5a 0x245412cc2a9073d 0x7bc3cf881d070a 0x23f4106860f0526) (w 0x13b4292828702fa 0x3da081c103052e 0x52c0f181cb0142 0x8240cd80410032))) (q (q (w 0x5e427f875f122a 0xbec0b884948033 0x1d2412682fd122a 0x88c17080190f36) (w 0x10601881028033 0x12e419084c51515 0xda07bc17d0cda 0x146c02040378272)) (q (w 0xbf40ba85c48083 0xabc0528419122a 0x183c0ec861f0002 0x5f447e83ab041a) (w 0x8bc18d4001849a 0x10629180408207 0xbec0cc81490039 0xcd418d891505fa)))) (q (q (q (w 0x23f41d5820d0c1e 0xd200ec24d02fa 0xcf20a4c0a904f2 0x25a409941718062) (w 0x5261c1814882eb 0x1b920ccc1f70b21 0x8c424341cb8066 0x82c111825083c7)) (q (w 0x7be39a879f0f22 0x16b407d82ab0681 0x5cc3c841f7867a 0xfc3ca80410f3a) (w 0x4943fd4173860e 0x1f7c40188070f82 0x4960ec868d0cae 0x82e0be88fd1285))) (q (q (w 0x82a13bc11f1001 0x9de13b82798926 0x5cc01f8293024a 0x134c39241258082) (w 0xaa418d85850b7a 0x76430f8803073e 0x80a170c17d11fa 0x8bc38186e10276)) (q (w 0x743df8065055e 0x82c0a784930ffa 0x82a0a7c57503b2 0x494170814f0d76) (w 0x5cc01f8041049a 0x4d4160847a824b 0x3d4382872511c2 0x1f043fd87d10002))))) (q (q (q (q (w 0x6c2000c7df0e9a 0x1efc3e780f58792 0x1ff20a7c00104f2 0x19f433687510472) (w 0x23f412683ab044e 0x1aec2a941b182fa 0x49400081b1029e 0x1040be88fd007e)) (q (w 0x60188173049a 0x1bd436982af0205 0x444d813d027e 0x5843fe41258f3e) (w 0x1c140e98724829f 0x74157870282c3 0x4f409c81610926 0x76430f889b0aa6))) (q (q (w 0x4020817d11fa 0x154a092c125049a 0x9120b0c17d11fa 0x58412381c70086) (w 0x3e41ba84f30a0a 0x1fc327803f0f22 0x1e6c3cb82270cfa 0x4943c9879d109a)) (q (w 0x76430f879f01f6 0x238c2de41618082 0xa4c493833b07d2 0x5ce02081d90c3e) (w 0xe7c1c182a907d1 0x23f412681730082 0xa4c13b417382fa 0x9e412c801c838f)))) (q (q (q (w 0x5f447e8173038e 0x40928161049a 0x40d888028003 0x601881610082) (w 0x6c0e2824f0aa5 0x132c15580bf1076 0x1e743cf80c302f2 0x1e5c3cd884d04fa)) (q (w 0x19b410688b10526 0x4020817d11fa 0x5e415480f68037 0x187c40187fb0032) (w 0x9341d5860f03b2 0x5f4000801b11fa 0x201c020820d1162 0x10400088030b02))) (q (q (w 0x228419189148033 0x7612684bd02f2 0x140c0678bfb1209 0x20ec11f815902ee) (w 0x106c111833d01f6 0xbf400e87fd023e 0x12f409b82f905f6 0xeac00c81c30666)) (q (w 0x187c149801b049a 0x183c45881d90d1a 0x40be88fd041a 0x661cb80018062) (w 0x7ba00dc14b026d 0x263a08fc4b10a52 0x66408f8795027a 0x1e7c42982e50552)))))) (q (q (q (q (q (w 0x281c37a81d90c3e 0x4149879f0b02 0x47e00c81d90c3e 0xcea01cc039134d) (w 0x7b2092c8030446 0x160445c80e30a52 0x187c258822310a6 0x22c400d81d90d1a)) (q (w 0xa4c0f382fd041a 0x1394019896881c7 0xbfc07187271016 0x200a071c29303ce) (w 0xeac0ec861f03ee 0x6c0be88fd049a 0x167a09bc20d1162 0x214c11f85030512))) (q (q (w 0x764346861f0446 0xbe410688b10036 0x93425e82fd05f6 0x1f0c10981ca82c3) (w 0xbfc0b087270a52 0x15d409b81c3097a 0x83445884b101c6 0x16040b040e3849a)) (q (w 0xefc1c981b682c3 0x1d7401b88e30fa6 0xbe417f87270072 0x38c09b84bd02c2) (w 0x1fc32080010962 0x47c12680410032 0xd9c60c40018062 0x1e543d1809901a6)))) (q (q (q (w 0xa042b8401983b2 0x104149844b04ce 0xe610880378002 0x66149879f0032) (w 0x8bc04cc38d0da5 0xa0a071c7a309ca 0x38c05bc037016e 0x38e3cf80410002)) (q (w 0x13943d140198032 0x47e3cf80190446 0x140c43f81e507f5 0x4de31285c90c4e) (w 0x117422085031705 0x4de09b82f9097e 0xdc14185290f22 0x1e7c0208001023e))) (q (q (w 0x6607187950032 0x19c1e684f10541 0x62071c2130c1a 0x131c0f540198062) (w 0xe040f58806823f 0x47a0b0c7eb0e9a 0x8bc37086dd0d96 0x1c7c13d417389ca)) (q (w 0xcc391871d156a 0xac42c2817306fe 0x1f1a0ccc1d90c3e 0x6643f287d701ea) (w 0x640b0825d007e 0x301a07ac0410002 0x110c372846f0456 0xcc3e987c3088a))))) (q (q (q (q (w 0x412e803f01e6 0x217c04d87e10cae 0xbec27281e90526 0x76430f880b06d2) (w 0x7e2079c0f50032 0x42c081610446 0x10410688b10032 0x8b440540f581e6)) (q (w 0x3ce01880f301ea 0x33c1bd40f5872e 0x5b430880b50086 0x5643338177052a) (w 0x1714032883b047e 0x1f9460582ab05fa 0x16b409280fb0fee 0x6c1118581067a))) (q (q (w 0x83430f868d1162 0x10414980f503b2 0x3cc25880190002 0x217c11483968087) (w 0xc407982930086 0xda01cc0390087 0x1960208043056a 0x1f0c58c80470fa5)) (q (w 0x19f40688803181e 0x12440008065044e 0xe402180370506 0x314a01bc0310082) (w 0xe609e825d06ba 0x4c2021c383006d 0x196149817310ae 0x2a4032885f0135)))) (q (q (q (w 0xa4c00c83970086 0x202a021c001006e 0x1c3408f40658722 0xe0c04d841b0e3e) (w 0xe6c19a858500ca 0xe5c0ec861f0086 0xdc14980010032 0xdc0008041016e)) (q (w 0xdc00080b68087 0x25a410986128003 0xa4c20280a903da 0x1c9a032c20d1162) (w 0xc6419e896911c6 0xbfc0e180650736 0x76430f81e7024a 0x10c01b80190526))) (q (q (w 0xc402080010082 0x289a00cc2850003 0x5e454d403788ca 0x1cd43cb879b0612) (w 0x245401986b08087 0xcd404982930086 0x874106860f0562 0x3c400c84e5043e)) (q (w 0x852021c0010a3a 0x10420d8179122a 0x83430782b1066a 0x1e5c05e871480cb) (w 0x1474032409b8e6a 0x10e00c80010086 0x168a032c51f0001 0x1b8c36b86d9021e)))))))) (q (q (q (q (q (q (q (w 0x104019825d012a 0x89c33e80650032 0x24c021838905f2 0x2d615883350032) (w 0x9cc33d806906ed 0x26c0a180a1029a 0xc540cd88310946 0x19412e81790aae)) (q (w 0xcd40be80410836 0x22c439d887f0c9e 0x87c10e820d0c1e 0x109420f801909ca) (w 0x187c05a831d00b2 0x147402182b103b2 0x8841bc40438002 0x74412e87d680cb))) (q (q (w 0x200400e80650e56 0x302c40387a303f2 0x83430788b10032 0x428e80410086) (w 0x2b84121812c803b 0x167417c8503097a 0xc400e40438b42 0x1b22032c099003b)) (q (w 0x1942c28383071a 0x76430f82b10126 0x1ba2032c019003a 0x22c40fc8221071a) (w 0x7400c8807041a 0x4032851d0082 0x213425d401d8062 0x1e6c0be866d02f2)))) (q (q (q (w 0xedc0d440658082 0x104149828300ca 0x400c851d003a 0x1b84019872280d3) (w 0x2454049858502f2 0x83430781d90c3e 0x3da04cc0690032 0x26e154824d02f2)) (q (w 0x106c43181351499 0x184425e80c70646 0xabc04d87fb0e06 0x22c4020824d0132) (w 0x6400e8069041a 0x117429f847880d3 0x112c133828104fe 0x104149828300d2))) (q (q (w 0x428e801d0002 0x4032828480d3 0x1b8401b841a80cb 0x641698179066a) (w 0x187c0348001122a 0x194106860f03b2 0x1a447380008033 0x6600e80190552)) (q (w 0xa0c00c857d09dd 0x7400080410526 0xc4000851d00d2 0x1b4c3f481028003) (w 0x3f40f140198f3e 0x2ac14d401d8696 0x1b4201bc11d0202 0x10143bf80d30066))))) (q (q (q (q (w 0x76417f839b0e26 0x1e243c681e7067a 0xfc00087770242 0x200c04687fa8083) (w 0x6c0ec868d0fd6 0x7d2032c20d1162 0x644b48343086e 0x46c2f48a35027e)) (q (w 0x31c121861080d3 0x201a046c11d0202 0x1a43ca406580ca 0x194037808d0f46) (w 0x196020803f0a4a 0x1ec034c9690ab5 0x104106806500c2 0x1060188353007e))) (q (q (w 0x334103819f01fd 0xbfc2af8585088e 0x187c03f887f0bba 0x24c364406583b2) (w 0x76430f82bd0182 0x1ba411080c8811b 0x147c02040999816 0x22c417d805c8083)) (q (w 0x88c10685ad067a 0x106294804080bb 0x16b204dc2ff06b5 0x286094871305fe) (w 0xa9418181ab13c5 0xaa401f80411836 0xfc00087770186 0xdb41de877c8157)))) (q (q (q (w 0xbb408487130246 0x2d543c38223086e 0xfc000878910e2 0x2fc0308036816b) (w 0xcf415482a502de 0x83445880b506a6 0x67418f4037807e 0xe5410c82a902be)) (q (w 0x73408481810b82 0x1ff46078803029e 0x19f400d80370fde 0x5f411388b10cda) (w 0x149405a803f041a 0xc0402040378156 0xde28f8529006e 0x43bb80a10f11))) (q (q (w 0xbfc131805c807f 0xde01880368083 0x10a4368837f0de5 0x1e340ec824101a6) (w 0x28601b80010f12 0x286050839702b9 0x2ae36880330e25 0xd6412f86a500ed)) (q (w 0x15d4438891d04a6 0x23f420587870f02 0x4113867d02fa 0x28412082c3072e) (w 0x401b8af3052e 0x6441b786d680ef 0x8bc537820f0522 0xd64250824905fe)))))) (q (q (q (q (q (w 0xc8419a831b042a 0x15741548357053e 0x102c15f85890b22 0xa64161864111fa) (w 0x2d601b807f02fa 0x2de20182e30345 0x47403c861d0169 0x5bc05b810b015a)) (q (w 0x2840c286bf0a6a 0x1dc0028037052e 0x2dc0854079872e 0xdc002842b02f6) (w 0x1e405ac0630143 0x56c3ee407780ee 0x19b41cb80010efe 0x2840c987e502fa))) (q (q (w 0x1dc3f080010efe 0xcf44a2832c80ef 0x2bcc28a878d0446 0x43c4803700ee) (w 0x2de1a282a480f3 0x58c261833d0552 0x18408e89cd04da 0xaa4424855b054a)) (q (w 0x88c03c833d041a 0x14c03a40bd80ee 0x2fe137843f0806 0x30e01b88ab0f21) (w 0x2f1406188a706b5 0xa32067c0370f22 0x1d6412840d38ab6 0x3c61e482230a2a)))) (q (q (q (w 0x18c215802900dd 0x1a2079c079017a 0x1c9a034c0611576 0xb8c06a80c500ca) (w 0x103433b8069023a 0x1fbc3a8807901e6 0x2f410680630f3e 0x1c1a062c03700ee)) (q (w 0x21bc5488859058a 0x1dc014829a81ab 0x1e405e80630856 0xb8c05f811c81e7) (w 0x21fc08340f58002 0x31c02584b3012e 0x64408e885910aa 0x18c10d89691576))) (q (q (w 0x18741c980d28097 0xfdc25940d38f86 0x47442c8855018e 0x12c0698abb0322) (w 0x1f4c0fe81830aaa 0x10341a6867701ea 0x1e7c03b842b01e6 0x2f401b87c300c6)) (q (w 0x1c72025c079018a 0xbfc0338b3707be 0xcf42d6855b0552 0x1ee43ca8223041a) (w 0x1e6000877f006e 0x12e03b804b0fc2 0x90410383370155 0x9743be803715e6))))) (q (q (q (q (w 0x43c680010096 0x2ae01b828680ef 0xb3a03bc04b00ee 0x3744b882d503ba) (w 0xa5c16882d904b6 0x1bc003808306be 0x972041c39706ba 0xdc041832b0096)) (q (w 0x51205ec04b00ee 0xdc000877b026e 0xcf415489e0818b 0x12c062806f017a) (w 0x31602580ab017a 0x457985150f19 0x97406740d3806e 0x1f1c28a861d0322))) (q (q (w 0x34c2918223006e 0x3c4062804b017a 0x34e06284b1017a 0x7fc2b68a750475) (w 0x4dc11180cf076e 0x1dc12e8523012a 0x31401b80bd01a6 0x30c02e40778096)) (q (w 0x1eec39e87910002 0x12c041405d806e 0x20e00080770f12 0xdc041804b050d) (w 0x25a41c9855a8107 0xdc3cf862901aa 0x1bc10680010f12 0x202c04180010f12)))) (q (q (q (w 0xe4c318406f80ee 0x1c9c0c8861d12d2 0x200c607837502ae 0x1e2412e85230fa6) (w 0xdc3e1879f0002 0x20c03b804b00de 0x1be01b804b050e 0x1bf203bc0e90ead)) (q (w 0x6441bf871d0182 0x23e431485490db6 0x1dfc3f2818d041a 0xdc3dc87950002) (w 0x1bc01b87e1050e 0x1bc3f080790096 0x26a041c39700f3 0x8940c8871d08a2))) (q (q (w 0x97429187df0386 0x1e404187e10446 0x12c037877f0f2a 0x158a025c0370002) (w 0x1044263868d071a 0x1ddc3c487850f1a 0x1be01b804b0002 0x1bc03cc4030141)) (q (w 0x6fc11786c88107 0x191402b80190636 0x29c056891f0552 0x12c00282e90216) (w 0x20c106862900de 0x1a9c3694005806e 0xdc3d187910f36 0x1bc00280b48033))))))) (q (q (q (q (q (q (w 0xcfc4fc8a24800b 0x114c0be88fd04a6 0x403c829710e2 0x1b42037c04b000a) (w 0xbfc175822f071a 0x43bb81290e26 0x20e174804a80f3 0x63c02f85990401)) (q (w 0x47419f84870006 0x159c2c4836303f6 0xff435f8535015a 0x3448f82330022) (w 0xe0c280370142 0xdc36b88a70661 0x3340b585848023 0x17e36c86c905fe))) (q (q (w 0x1403c80830005 0x1e22001c06f0096 0xe0008003016a 0x1104483400584ba) (w 0x45403f8375019a 0xa5c3be87870e26 0x43bb81290ef6 0x1be00280370096)) (q (w 0x247c1a482c1119d 0xba400c40798272 0x197415e872a8137 0x17c02b822f0636) (w 0x26c10686290072 0x14025818d11f2 0x1e4041806f0006 0x91201cc04b00de)))) (q (q (q (w 0x1f4c4018375019a 0xe4393879f0f86 0xa5c03f864f00f2 0x12c002806f006e) (w 0x1400180aa800b 0x16025803f0007 0x2c201cc03f0095 0xfe09f88df1132)) (q (w 0x1b4c34b80670ab5 0xdc3cf87910032 0x660018969000a 0x55433b89910679) (w 0x237c44c889502a2 0xc1461d405f827e 0xbfc093406f827e 0x1203cc5ad067a))) (q (q (w 0x1be025800300de 0x42c041c0290855 0x1e204dc037062e 0x8340348a350bd2) (w 0xc01b82cd0096 0x22a002c0050032 0x23e40e481df027a 0xc6c197865d09da)) (q (w 0x1b941c98105031a 0x143cf87fd1016 0xdc025806f12d2 0x2cd40c340058006) (w 0x6619e82a9091a 0x1b4c045c067106d 0x2092050c0370f22 0x22c00840a78272))))) (q (q (q (q (w 0x28417f80a70d92 0xcbc1a182a90096 0x14037818d0c7e 0xe0c26b40058006) (w 0x12c037832f000a 0x161cb80038006 0x13c62340118072 0xe609e86450236)) (q (w 0x13c02484650219 0x5409c8c39160e 0xaa401c87e900f2 0x12c2d6833d05f2) (w 0x140088003006e 0x12609f83b28073 0x25a41c985230209 0x13e3cf80370006))) (q (q (w 0x4fc44a80490ced 0xe4031804b009e 0x4fc00c4039800a 0x39402085ac8033) (w 0x1060c688f90446 0x10436980e30f39 0x64053852300ba 0x400d833d0552)) (q (w 0x190402580030962 0x63444e88f90e76 0x303a00cc0050072 0x1c9c3e981d10a46) (w 0x1e7c02788e300be 0x12c00280110032 0x1474001c0310006 0x461428002800b)))) (q (q (q (w 0x661638bd5016d 0x67201cc04d0d45 0x16142af8041856e 0xdb43be83bd0e26) (w 0x2b8427c80f9072a 0x146c438878716aa 0x10440c6861f1292 0x1dfc3bd87850f1a)) (q (w 0xc00087770e62 0x237c01c4049806e 0xe609d8a9100ee 0x1c12025c51b0005) (w 0x13e3ce87250182 0x1663f48c1900b1 0xbfc37580ef0341 0x184430c824905fa))) (q (q (w 0x44c063804f00b2 0xc298804d10de 0x6344a481d90c3e 0xdc40ce83ec80b3) (w 0x3bc20c84f902be 0x201c6058493039a 0x1d643e388010e16 0x14c402c87a30fee)) (q (w 0x25240ec861f0006 0xe601c8037031a 0x1c7418e8041086d 0xdc43a28795077a) (w 0x2b840e184f906da 0x1ee43f286bb0fbe 0x25240ec861f0f2a 0xaa020c037031a)))))) (q (q (q (q (q (w 0x84c04082db056e 0x8841e580930456 0x1e5c3c886d300ce 0x187c39d85d5006e) (w 0x16610688b103b2 0x17637180e10e49 0x17e36b80e10e31 0xbfc2c289eb05b9)) (q (w 0x70c02f82130d92 0x22c40ec861f00ba 0x1be01b820d0b9a 0x1bc09780bb00b1) (w 0x134003838b077a 0x1240208039006e 0x26202cc00308b2 0x164037c0371852))) (q (q (w 0x83445880410072 0x26c00880490096 0xc28e80110092 0x2f14453818a8073) (w 0xe2020c0370186 0xe6c0594049871a 0x12e00087770252 0x16601c81950005)) (q (w 0xd409e88e50919 0xc29880010096 0xe402a8002806b 0xdc19383148097) (w 0x1b4c3f482d280ef 0x22e10986c680f3 0xe401a809b0021 0x8842ad409980b2)))) (q (q (q (w 0xdc3c886d300ce 0x1b640e886c88143 0x29e10688b10426 0x29c0e1852300b9) (w 0x26402580a100be 0x440248037041a 0xc401c8059006a 0x19c1e582c8806b)) (q (w 0x1dec3bf80330da2 0xc02a8001006e 0xe6008818d0c7e 0x54001851d0535) (w 0x1260088039006e 0xaec08e80d90135 0xe400a8049081a 0x152a00ac0370022))) (q (q (w 0x16342ae851b10e2 0xaa40be88fd0006 0x5438982ff066a 0x409080350eee) (w 0xc5c041829a802b 0x1e4200ac011002a 0x5201ac0370082 0xac16d4005800a)) (q (w 0x84c17d80810196 0x19c110822b0796 0x1e343c086d10b0e 0x22c40ec85d30c3e) (w 0x1dec3bb8033041a 0x44000877f006e 0x1ddc032877c802b 0x97400087810e62))))) (q (q (q (q (w 0x143bf80150e26 0x9d405140158002 0x4a438982ff0006 0xae0008777002a) (w 0xac19a84850745 0x54094871305fe 0x1401b80010eee 0x56002825c8003)) (q (w 0x167402182d3175d 0xa9415383d10552 0x284026800b0312 0x15b4142826900de) (w 0x187c00185310a36 0x252410688b103b2 0x1400a8095031a 0xae0198001006e))) (q (q (w 0x1ee436d81c30425 0xac14287df0f2a 0x22c400180330a36 0x752015c037041a) (w 0x193c0b4804d1462 0xbfc0b5403380fe 0x1e5438e831d08a2 0x187c00a802b0066)) (q (w 0x22a00ac00103b2 0x1dc027808d0386 0x187c458806f00f2 0xfc0a081d9041a) (w 0x428d828504ea 0xe8a015c003002a 0xac01b80150272 0x70c0534033800a)))) (q (q (q (w 0xd410680a100ba 0xd404a8b90806b 0xdc01580330022 0x1400080150a36) (w 0xc4001851d0006 0x400282868003 0xe16b8001806e 0x2002c0250001)) (q (w 0xc2c000401184ae 0x960eb8000802b 0x2015c0ed0001 0x39c000403381d6) (w 0xde1738000806b 0x201cc0d70001 0xbcc000403f85de 0x10e17a80008083))) (q (q (w 0x2024c2f10001 0x984000404b85ee 0x13e1878000809b 0x202ac8d10001) (w 0x95400040598802 0x17e147800080bb 0x2032ca890001 0xc51c4067855a)) (q (w 0x1be41e80008007 0x203bc3470001 0x319c0004079861a 0x20e06f80008103) (w 0x2045cc610001 0x1f64000408d9502 0x26e18980008133 0x2050c40f0001))))))))) (q (q (q (q (q (q (q (w 0xc9400040a38b66 0x2ae1388000814f 0x2058c6a10001 0x15dc00040b38652) (w 0x2de0da8000816b 0x205dc5b90001 0x169c00040bd83e6 0x30e2db80008183)) (q (w 0x2062c28b0001 0x2c6c00040cb839e 0x33e29c8000819b 0x2069ca7d0001) (w 0x10bc00040d58a7a 0x366125800081af 0x2011c0230001 0x4ac000406b80d6))) (q (q (w 0x37e465800081bb 0x2038c0710001 0xe740004045808a 0x1f6528807c8003) (w 0x122070c44715b1 0xdc0cb40e385f2 0x34c18840118022 0x322025c04b018a)) (q (w 0x184062c18d113a 0x34e0bc829c8193 0x39e1c38025092d 0xac073859b0081) (w 0x15c2015c02500ba 0x1a440d74015802a 0xd3c15485b10462 0x176065810b00ee)))) (q (q (q (w 0x100c03bc1530181 0x1e206ec03301ba 0x39e011811900da 0x1cfc10383c90119) (w 0xd4074c0550116 0x1bc000889501ce 0x8c2bd80668003 0x9ac236804881d7)) (q (w 0x5401180eb001a 0x38c05240eb8a46 0x18c383878904d6 0x38e291801501d6) (w 0x2b41aa80e90005 0x233a074c0e3006a 0x299c055805f06aa 0x3ae29180230157))) (q (q (w 0x3ac074813b0001 0xac06e40e98a46 0xbe42d680628057 0x1da024c0af0092) (w 0x8c05a80490226 0x8c0ed802b00fa 0x37c03e402b81d2 0xac18b8abb023a)) (q (w 0x12a015c02301d2 0x474539808900a2 0x12e015802301c6 0x1c004826b00cd) (w 0x148c00a80230096 0x154103808a8097 0x187402583550006 0x8c29180ab0056))))) (q (q (q (q (w 0x12602480c08007 0x6ec024803300f9 0x54a024c969037a 0x51c0588025004e) (w 0xb343a5811d022e 0xdaa012c02303b6 0xd401c88cf028e 0x124166874b004a)) (q (w 0xe011802b0006 0x10408e81bb0191 0x9ac0b380b8804b 0x472015c0670182) (w 0x88c03140498112 0x474030855b00d2 0x14a4001404b841a 0x1e44e9800280d3))) (q (q (w 0x1f600180230a4a 0x10e0a981550085 0x102c00b803d03e1 0xe94048808f06c2) (w 0x1ac41e783db0b26 0x52c16f80e509ce 0x175443f88b10d1a 0x1fc10681d9018a)) (q (w 0x474030807b12d2 0xc0118063013e 0xc042807d00d2 0x1545ad80da802f) (w 0x2b401c8035018e 0xd4c001403d8066 0xc5a00bc017007a 0x8c4e988cf0a52)))) (q (q (q (w 0x5c0018353007b 0x1a601a8a9c80c3 0xc00b835300c2 0x3c445c40038062) (w 0x51425881ed067a 0x21c09d8826802f 0x2d44b4821d0002 0x202c33b846f0636)) (q (w 0x12c400b87e110be 0x1fc43f814503da 0x22c400d81d90d5a 0x60118003041a) (w 0x8c000801700c5 0x5c01140018006 0x5d2030c0030037 0xc00080230226))) (q (q (w 0x92000c0610fc2 0x274c02180630446 0xc01181e705f2 0x600080850002) (w 0x1f843e9885506e5 0x10e00b81ed004b 0x20c03285810119 0x85c28a802c80c3)) (q (w 0x21fc19e88b9173e 0x215410b402d80fe 0x1fc43f802d0fc2 0x10c1a98060805b) (w 0x406380330072 0x8a000c0030046 0x28a001c0010096 0x40118223071e)))))) (q (q (q (q (q (w 0x943e140438006 0xe401980c70086 0x2b446783530006 0xc40008003006a) (w 0x3042bf80768003 0x9628e810a8007 0x34057851b00cd 0x10e00080230006)) (q (w 0x12e3ee80d30fbd 0xac031c51b0001 0x10c00480070046 0xd8c1b285468013) (w 0x285c05f81a50b36 0x35c0228293023a 0xae011805f00f2 0x1c08980d90239))) (q (q (w 0x18c00480010056 0x29c08540078046 0x1c0ea851d0046 0x147c000800900c6) (w 0x8841be40078002 0x146c56c86aa8013 0x1cfc5ad807f0c9e 0xe401a80c700aa)) (q (w 0xd54015c033015a 0x1c0a021c001000e 0x185a022c70501a6 0x2cc2c1817f0826) (w 0x7c02280a505f2 0x1df4070878680bf 0x2a032c77b0e26 0x7c02f8bd71752)))) (q (q (q (w 0x17e032877e8017 0xacc1218b650411 0x11419a82f90166 0x116106860f0736) (w 0x161c17c84710165 0x83431480451522 0x2b4005801f0096 0x1fc327805f0056)) (q (w 0x10c06380330072 0x1c000802300c6 0x144c11a82048017 0xdc238402b80d6) (w 0xd403a8029054e 0x51a022c0ad0526 0x1ac00c802b046e 0xe40008023008a))) (q (q (w 0x9c08d834f0146 0x1d401482a7006e 0x1c0568293006a 0x428f80430016) (w 0x4fc52540018062 0x1bc09f8048800f 0x4001800b801a 0x147419740038046)) (q (w 0x19d4020810b05f2 0x233c02980511576 0x4001811d0016 0x740dc40038046) (w 0x14a4003851f12d2 0xf400080030046 0x432281d50006 0xe3400040038062))))) (q (q (q (q (w 0x4c004803e800f 0xd4011815502a6 0x8f2004c003015a 0xcc05680010a36) (w 0xd0a005c0070006 0x361cd80390076 0x1c00080ad0479 0xfc2009c0030066)) (q (w 0x4c0128001069e 0x4e0018033015a 0x7c059844102fd 0x1b6436882f915b2) (w 0x24c19a86e30dae 0xe6c39d864f001a 0x2c01980ad018e 0x1c01d80130046))) (q (q (w 0xa006c0030072 0x44153401980d2 0x18a402e40118196 0x624008851d041a) (w 0x32c05c801900e2 0x2b401a8001001a 0x4c011800b0066 0xc01c80070076)) (q (w 0x2bac01783f48017 0xfac4c7848d0012 0x2b401c80a90292 0x4005813d0006) (w 0x4294801c8013 0x25a418c400b8012 0x83431480070076 0xc00580390046)))) (q (q (q (w 0x1e28f80088007 0x1c00183530031 0x2400084050012 0x512001c2870003) (w 0x402340078a46 0x8c01880068013 0x1cc04d400b8006 0x27404b811100da)) (q (w 0x242c23c81b3035a 0xeb41d3833909be 0x7fc51282f90476 0xae404a85030b42) (w 0xc41db80150012 0x8c00080050446 0x2c01181db0016 0xe6c0b880228013))) (q (q (w 0x2600080050012 0x1684005c3d10165 0x360008023003e 0xcd417c825d012a) (w 0x3a008c0010062 0x44379878d0852 0x146c018825d012a 0x343bf400f8002)) (q (w 0xbe412e8095001e 0x4018851b066a 0x3e001839b0012 0xc28d80070045) (w 0x412e40078062 0x1b4417c800c8023 0x2541c684e9066a 0xe6c008802300ae))))))) (q (q (q (q (w 0x3c00480010006 0x20ea003c031000e 0x187c038882d0376 0x164429816f0312) (w 0x212418b8005119e 0x35402680a10046 0x2600385230002 0x2b45f481a703c1)) (q (w 0x33c03380590546 0x4003804d0046 0x1a004c009000f 0xc400440078a36) (w 0x3440114007800e 0xcf2004c001000a 0x8c00280090736 0x400383b1016e))) (q (q (w 0x26a003c0070a3e 0x8c0198165010a 0xc400340098002 0x2ec287845c800f) (w 0x4010826508b6 0x3600081c1000e 0x3600685250035 0x3600680010009)) (q (w 0xea42b584dd00b5 0x8ec0ff804f08ba 0x1c00a83b70596 0x4180400f8002) (w 0x141a880168023 0x3a002c0010046 0xc428e80050a46 0x1a007c011000b)))) (q (q (q (w 0x18407340118132 0x8c09d8a910102 0x140a24013800e 0x4ca002c023001e) (w 0xb445c8bb307b6 0x25a400280090686 0x3c008800d0026 0x26a002c0310046)) (q (w 0x401180331132 0x260038a910276 0x2d6c56c864f0e75 0xd402a86ab0e7e) (w 0x8c00880e7018e 0x1c0408a910276 0x1a14002851b0012 0x146c0024009800e))) (q (q (w 0x254066800a801b 0x161c17c825d0c2e 0x41e2820d0c52 0xc00680230012) (w 0x1428f8011000a 0x41d140038062 0xc09e84051136 0x30c4674003800e)) (w 0xc05e8035015a 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h55 h59 h61 h75 h79 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u35 := (R u99 Z1746 99)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4156,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1126,(R u107 (R u105 Z2102 105) 107),Z3553⟩,⟨Z342,(R u82 Z1319 82),Z2459,Z3806⟩,⟨Z713,Z1506,(R Z2751 u125 125),Z3933⟩,⟨Z940,Z1886,(R Z3093 u59 59),Z4042⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1190 32),Z2236,Z3615⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨Z788,(R u63 Z1571 63),(R u127 (R u119 Z2841 119) 127),Z3954⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4062⟩⟩,⟨⟨(R u1 Z206 1),(R Z1234 u96 96),Z2329,Z3686⟩,⟨(R (R Z614 u75 75) u108 108),Z1424,(R u119 Z2633 119),Z3884⟩,⟨Z814,(R u98 Z1736 98),(R u119 Z2888 119),Z3997⟩,⟨Z1037,Z2013,Z3321,Z4109⟩⟩,⟨⟨Z300,Z1274,(R u126 Z2369 126),Z3764⟩,⟨Z654,(R Z1471 u61 61),Z2690,Z3912⟩,⟨(R u82 Z906 82),(R u34 Z1814 34),Z2969,Z4020⟩,⟨(R u18 Z1077 18),Z2045,Z3489,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1153 u55 55),Z2117,Z3574⟩,⟨Z349,(R u82 Z1328 82),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3817⟩,⟨Z719,(R Z1525 u62 62),(R Z2779 u62 62),Z3937⟩,⟨Z951,(R Z1900 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R u32 Z1197 32),Z2242,Z3619⟩,⟨(R u105 (R u65 Z441 65) 105),Z1394,(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z792,(R u32 Z1627 32),(R u127 (R u119 Z2849 119) 127),Z3958⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R u63 Z3236 63),Z4085⟩⟩,⟨⟨(R u65 Z221 65),Z1242,Z2342,Z3735⟩,⟨Z625,Z1436,Z2653,Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,Z4005⟩,⟨Z1046,Z2019,Z3335,Z4124⟩⟩,⟨⟨Z316,Z1283,(R u126 Z2375 126),Z3784⟩,⟨(R u79 Z659 79),Z1481,Z2696,Z3916⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),Z2995,Z4026⟩,⟨(R u18 Z1087 18),Z2053,Z3496,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1167,(R u34 Z2134 34),Z3589⟩,⟨Z378,(R u82 Z1334 82),Z2488,Z3829⟩,⟨(R u79 Z752 79),(R u126 Z1536 126),(R u126 Z2793 126),Z3943⟩,⟨Z963,(R u34 Z1906 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4053⟩⟩,⟨⟨Z184,Z1211,(R (R Z2297 u41 41) u61 61),Z3635⟩,⟨Z460,(R u32 Z1401 32),Z2594,Z3861⟩,⟨(R u32 Z796 32),(R u32 Z1631 32),Z2859,Z3983⟩,⟨(R u82 Z1009 82),Z1958,(R u63 Z3270 63),Z4095⟩⟩,⟨⟨(R u65 Z232 65),Z1254,Z2357,Z3741⟩,⟨Z638,(R Z1443 u96 96),Z2664,Z3901⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 (R u99 Z1789 99) 107),(R (R Z2937 u41 41) u61 61),Z4009⟩,⟨Z1058,Z2026,Z3357,Z4128⟩⟩,⟨⟨Z330,(R u18 Z1290 18),(R u63 Z2396 63),Z3791⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),Z2710,Z3922⟩,⟨Z922,Z1855,(R u126 Z3004 126),Z4030⟩,⟨(R u82 Z1103 82),Z2057,Z3517,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),(R u98 Z2160 98),Z3595⟩,⟨Z403,(R Z1364 u59 59),Z2513,Z3833⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u63 (R u32 Z1557 32) 63),Z2802,Z3949⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),(R u126 Z3222 126),Z4058⟩⟩,⟨⟨(R Z191 u66 66),(R Z1229 u96 96),(R u105 Z2307 105),Z3665⟩,⟨(R Z510 u66 66),(R u32 Z1411 32),(R (R (R Z2619 u35 35) u55 55) u59 59),Z3880⟩,⟨(R u79 Z807 79),(R u34 Z1715 34),(R Z2881 u55 55),Z3989⟩,⟨Z1021,(R (R Z1984 u35 35) u55 55),(R u63 (R u32 Z3274 32) 63),Z4105⟩⟩,⟨⟨Z275,Z1264,(R u126 Z2363 126),Z3760⟩,⟨(R u79 Z648 79),Z1452,Z2673,Z3908⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R u105 Z2958 105),Z4013⟩,⟨Z1070,Z2030,Z3451,Z4133⟩⟩,⟨⟨(R u79 Z334 79),(R u18 Z1302 18),Z2450,Z3799⟩,⟨Z699,Z1500,(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨Z935,Z1872,Z3086,Z4036⟩,⟨(R u82 Z1114 82),(R u107 (R u105 Z2091 105) 107),Z3539,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4158,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1129,(R u107 (R u105 Z2103 105) 107),Z3555⟩,⟨(R u79 Z343 79),(R u82 Z1322 82),Z2460,Z3808⟩,⟨Z715,Z1508,Z2753,Z3934⟩,⟨Z941,Z1887,(R Z3094 u59 59),Z4043⟩⟩,⟨⟨(R u99 (R u65 Z118 65) 99),(R u32 Z1191 32),Z2239,Z3616⟩,⟨(R u1 Z423 1),(R (R (R Z1390 u75 75) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3845⟩,⟨(R u32 Z789 32),(R u32 Z1617 32),(R u127 (R u119 Z2843 119) 127),Z3955⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4063⟩⟩,⟨⟨(R u1 Z207 1),Z1235,Z2330,Z3688⟩,⟨(R (R Z615 u75 75) u108 108),Z1428,(R u119 (R u99 Z2639 99) 119),Z3885⟩,⟨Z818,(R u98 Z1737 98),(R u119 Z2891 119),Z3998⟩,⟨Z1038,Z2014,Z3325,Z4110⟩⟩,⟨⟨Z303,Z1277,Z2370,Z3765⟩,⟨(R u79 Z656 79),(R Z1473 u61 61),Z2691,Z3913⟩,⟨(R u82 Z907 82),(R u99 (R u98 Z1826 98) 99),(R Z2990 u62 62),Z4022⟩,⟨(R u18 Z1081 18),Z2046,Z3491,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1154 u55 55),(R u34 Z2128 34),Z3575⟩,⟨Z353,(R u82 Z1329 82),(R (R Z2485 u111 111) u128 128),Z3823⟩,⟨Z720,(R u126 Z1533 126),(R u126 Z2781 126),Z3938⟩,⟨Z952,(R Z1901 u97 97),(R (R Z3119 u123 123) u128 128),Z4047⟩⟩,⟨⟨(R Z165 u2 2),(R u32 Z1199 32),(R Z2247 u43 43),Z3620⟩,⟨(R u65 Z449 65),(R u32 Z1395 32),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u32 Z793 32),(R u32 Z1628 32),(R u127 (R u119 Z2850 119) 127),Z3959⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R u63 Z3246 63),Z4087⟩⟩,⟨⟨(R u65 Z225 65),Z1247,Z2344,Z3737⟩,⟨Z627,Z1440,Z2654,Z3898⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 (R u99 Z1777 99) 107),(R (R (R Z2933 u41 41) u59 59) u61 61),Z4006⟩,⟨Z1048,Z2020,Z3337,Z4125⟩⟩,⟨⟨Z319,Z1285,Z2377,Z3786⟩,⟨(R u79 Z660 79),Z1490,Z2697,Z3918⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),(R u126 Z2997 126),Z4027⟩,⟨(R u18 Z1088 18),Z2054,Z3498,Z4143⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u119 Z1168 119),(R u105 (R u98 Z2148 98) 105),Z3591⟩,⟨Z379,Z1341,Z2499,Z3830⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u126 Z1545 126),(R u126 Z2794 126),Z3944⟩,⟨Z966,(R u34 Z1910 34),(R (R Z3123 u108 108) u128 128),Z4055⟩⟩,⟨⟨Z185,Z1212,(R (R Z2299 u41 41) u61 61),Z3637⟩,⟨Z486,Z1404,Z2598,Z3866⟩,⟨(R u32 Z797 32),(R u32 Z1632 32),Z2871,Z3984⟩,⟨(R u82 Z1010 82),(R (R Z1979 u35 35) u55 55),(R u63 (R u32 Z3271 32) 63),Z4097⟩⟩,⟨⟨(R u65 Z233 65),Z1256,(R u126 Z2358 126),Z3745⟩,⟨(R u79 Z645 79),(R Z1445 u96 96),Z2665,Z3902⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 (R u99 Z1790 99) 107),(R (R (R Z2938 u41 41) u59 59) u61 61),Z4010⟩,⟨Z1063,Z2027,Z3392,Z4129⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1293 18),Z2435,Z3792⟩,⟨Z674,(R (R Z1497 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨Z924,Z1860,Z3015,Z4031⟩,⟨(R u82 Z1107 82),Z2059,Z3524,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R u98 Z2161 98),Z3596⟩,⟨Z404,(R Z1366 u59 59),Z2525,Z3835⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u63 (R u32 Z1560 32) 63),(R u127 (R u119 Z2834 119) 127),Z3951⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R u126 Z3223 126),Z4059⟩⟩,⟨⟨Z194,(R Z1230 u96 96),(R u105 Z2309 105),Z3680⟩,⟨Z565,(R u32 Z1412 32),(R (R (R Z2620 u35 35) u55 55) u59 59),Z3881⟩,⟨(R u79 Z808 79),(R u34 Z1716 34),(R Z2883 u55 55),Z3991⟩,⟨Z1023,(R u119 (R u99 Z1990 99) 119),Z3317,Z4106⟩⟩,⟨⟨Z287,Z1265,(R u126 Z2365 126),Z3761⟩,⟨Z650,Z1464,Z2678,Z3909⟩,⟨(R u82 Z901 82),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4014⟩,⟨Z1072,Z2031,Z3452,Z4134⟩⟩,⟨⟨(R u79 Z335 79),(R u18 Z1303 18),Z2453,Z3800⟩,⟨Z700,(R u32 Z1501 32),(R u119 Z2727 119),Z3930⟩,⟨Z936,Z1874,Z3087,Z4038⟩,⟨(R u82 Z1115 82),(R u107 (R u105 Z2093 105) 107),Z3540,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4159,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,(R u107 (R u105 Z2106 105) 107),Z3559⟩,⟨(R u79 Z344 79),(R u82 Z1323 82),Z2476,Z3810⟩,⟨Z716,(R u32 Z1512 32),Z2757,Z3935⟩,⟨Z948,Z1893,(R Z3096 u59 59),Z4044⟩⟩,⟨⟨(R u65 Z126 65),Z1192,Z2240,Z3617⟩,⟨(R u65 Z437 65),(R (R (R Z1392 u75 75) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨Z790,(R u32 Z1618 32),(R u127 (R u119 Z2846 119) 127),Z3956⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R (R u126 Z3229 126) u128 128),Z4079⟩⟩,⟨⟨(R u1 Z211 1),Z1236,Z2331,Z3726⟩,⟨(R (R Z616 u75 75) u108 108),Z1429,Z2647,Z3886⟩,⟨Z821,(R u98 Z1739 98),Z2897,Z3999⟩,⟨Z1039,Z2016,Z3328,Z4111⟩⟩,⟨⟨Z306,Z1280,(R u126 Z2371 126),Z3773⟩,⟨(R u79 Z657 79),Z1478,Z2693,Z3914⟩,⟨(R u82 Z909 82),(R u99 (R u98 Z1828 98) 99),(R Z2991 u62 62),Z4024⟩,⟨(R u18 Z1082 18),Z2051,Z3493,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4165,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1155 u55 55),(R u34 Z2131 34),Z3577⟩,⟨Z369,(R u82 Z1331 82),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3826⟩,⟨Z721,Z1534,(R u126 Z2787 126),Z3941⟩,⟨Z960,(R Z1904 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4048⟩⟩,⟨⟨Z173,(R u32 Z1200 32),Z2276,Z3632⟩,⟨(R u105 (R u65 Z450 65) 105),(R u32 Z1399 32),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u32 Z794 32),(R u32 Z1629 32),(R u127 (R u119 Z2852 119) 127),Z3981⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4091⟩⟩,⟨⟨(R u65 Z227 65),Z1248,(R Z2354 u62 62),Z3738⟩,⟨Z628,(R Z1441 u96 96),Z2655,Z3899⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 (R u99 Z1780 99) 107),(R (R Z2934 u59 59) u61 61),Z4007⟩,⟨Z1051,Z2021,Z3339,Z4126⟩⟩,⟨⟨(R u79 Z328 79),Z1286,(R u63 Z2385 63),Z3787⟩,⟨Z664,(R Z1494 u95 95),Z2700,Z3920⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,(R u126 Z2998 126),Z4028⟩,⟨(R u18 Z1089 18),Z2055,Z3500,Z4144⟩⟩⟩,⟨⟨⟨Z88,(R u119 Z1171 119),(R u105 (R u98 Z2151 98) 105),Z3593⟩,⟨Z401,Z1343,Z2511,Z3831⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u126 Z1546 126),Z2795,Z3945⟩,⟨Z967,(R u34 Z1911 34),(R u126 Z3220 126),Z4056⟩⟩,⟨⟨(R Z189 u66 66),Z1214,(R Z2300 u61 61),Z3639⟩,⟨Z498,(R u32 Z1406 32),(R (R (R Z2615 u35 35) u55 55) u59 59),Z3868⟩,⟨(R u79 Z804 79),(R u34 (R u1 Z1666 1) 34),Z2878,Z3985⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),(R u63 Z3272 63),Z4099⟩⟩,⟨⟨(R u65 Z237 65),Z1259,Z2359,Z3756⟩,⟨(R u79 Z646 79),(R Z1446 u96 96),Z2670,Z3904⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 (R u99 Z1792 99) 107),(R u105 Z2946 105),Z4011⟩,⟨Z1064,Z2028,Z3397,Z4130⟩⟩,⟨⟨Z332,(R u18 Z1297 18),Z2446,Z3794⟩,⟨Z694,(R Z1498 u125 125),(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨Z926,Z1866,Z3071,Z4032⟩,⟨(R u82 Z1109 82),Z2060,Z3536,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1184 32),(R u98 Z2163 98),Z3602⟩,⟨Z405,Z1369,(R Z2537 u97 97),Z3837⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u63 (R u32 Z1562 32) 63),(R u127 (R u119 Z2837 119) 127),Z3952⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4060⟩⟩,⟨⟨(R u1 Z200 1),(R Z1232 u96 96),(R u105 Z2320 105),Z3682⟩,⟨Z585,(R u32 Z1413 32),(R u119 (R u99 Z2626 99) 119),Z3882⟩,⟨(R u79 Z810 79),(R u34 (R Z1729 u2 2) 34),(R Z2884 u55 55),Z3993⟩,⟨Z1025,(R u119 (R u99 Z2003 99) 119),Z3318,Z4107⟩⟩,⟨⟨Z288,Z1268,(R u126 Z2367 126),Z3762⟩,⟨Z652,(R Z1469 u61 61),Z2681,Z3910⟩,⟨(R u82 Z902 82),(R u34 Z1811 34),Z2965,Z4017⟩,⟨Z1074,Z2039,Z3456,Z4135⟩⟩,⟨⟨(R u79 Z340 79),(R u18 Z1306 18),Z2456,Z3803⟩,⟨Z701,(R u32 Z1502 32),(R u119 Z2730 119),Z3931⟩,⟨Z937,Z1877,Z3091,Z4040⟩,⟨(R u82 Z1119 82),(R u107 (R u105 Z2094 105) 107),Z3542,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1151 u55 55),(R u105 (R Z2115 u97 97) 105),Z3572⟩,⟨(R u79 Z346 79),(R u82 Z1325 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3813⟩,⟨Z718,(R u32 Z1514 32),(R Z2778 u62 62),Z3936⟩,⟨Z949,Z1898,Z3112,Z4045⟩⟩,⟨⟨(R u99 (R u65 Z127 65) 99),(R u32 Z1196 32),Z2241,Z3618⟩,⟨(R u65 Z440 65),(R (R (R Z1393 u75 75) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u32 Z791 32),(R u32 Z1623 32),(R u127 (R u119 Z2847 119) 127),Z3957⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R u63 Z3235 63),Z4083⟩⟩,⟨⟨(R u1 Z212 1),Z1239,Z2333,Z3733⟩,⟨Z618,Z1430,Z2652,Z3895⟩,⟨(R Z829 u96 96),(R u98 Z1742 98),(R Z2911 u128 128),Z4000⟩,⟨Z1044,Z2017,Z3333,Z4112⟩⟩,⟨⟨Z310,Z1282,(R u126 Z2374 126),Z3774⟩,⟨(R u79 Z658 79),Z1479,Z2694,Z3915⟩,⟨(R u82 Z910 82),(R u99 (R u98 Z1829 98) 99),(R u126 Z2992 126),Z4025⟩,⟨(R u18 Z1083 18),Z2052,Z3495,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u119 Z1159 119),(R u34 Z2132 34),Z3579⟩,⟨Z377,(R u82 Z1332 82),(R (R Z2487 u108 108) u128 128),Z3828⟩,⟨Z722,(R u126 Z1535 126),(R u126 Z2788 126),Z3942⟩,⟨Z961,Z1905,(R (R Z3121 u108 108) u123 123),Z4051⟩⟩,⟨⟨Z176,(R u32 Z1202 32),Z2285,Z3633⟩,⟨(R u105 (R u65 Z452 65) 105),(R u32 Z1400 32),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨Z795,(R u32 Z1630 32),(R u119 Z2855 119),Z3982⟩,⟨(R u82 Z1008 82),Z1955,(R u63 Z3269 63),Z4093⟩⟩,⟨⟨(R u65 Z231 65),Z1251,Z2356,Z3739⟩,⟨Z637,(R Z1442 u96 96),Z2656,Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 (R u99 Z1781 99) 107),(R (R (R Z2935 u41 41) u59 59) u61 61),Z4008⟩,⟨Z1057,Z2025,Z3341,Z4127⟩⟩,⟨⟨Z329,Z1288,(R u63 Z2390 63),Z3789⟩,⟨Z669,(R (R Z1495 u95 95) u125 125),Z2706,Z3921⟩,⟨Z917,Z1854,(R u126 Z3003 126),Z4029⟩,⟨(R u18 Z1094 18),Z2056,Z3503,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u119 Z1174 119),(R u105 (R u98 Z2152 98) 105),Z3594⟩,⟨Z402,(R Z1363 u59 59),Z2512,Z3832⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R Z1547 u96 96),(R u126 Z2799 126),Z3947⟩,⟨Z970,(R u34 Z1916 34),(R u126 Z3221 126),Z4057⟩⟩,⟨⟨(R Z190 u66 66),Z1224,(R (R Z2302 u41 41) u61 61),Z3641⟩,⟨(R Z509 u66 66),(R u32 Z1407 32),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u79 Z805 79),(R u34 (R u1 Z1669 1) 34),(R Z2880 u55 55),Z3986⟩,⟨(R u82 Z1012 82),(R (R Z1983 u35 35) u55 55),(R u63 (R u32 Z3273 32) 63),Z4104⟩⟩,⟨⟨(R u65 Z239 65),Z1262,(R u126 Z2361 126),Z3758⟩,⟨(R u79 Z647 79),Z1447,Z2671,Z3906⟩,⟨(R u82 (R u65 Z866 65) 82),(R u99 (R Z1795 u97 97) 99),(R u105 Z2948 105),Z4012⟩,⟨Z1069,Z2029,Z3399,Z4131⟩⟩,⟨⟨Z333,(R u18 Z1299 18),Z2448,Z3795⟩,⟨Z695,(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3926⟩,⟨Z934,Z1867,Z3085,Z4034⟩,⟨(R u82 Z1113 82),Z2062,Z3538,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1187 32),Z2235,Z3614⟩,⟨Z406,(R (R Z1388 u75 75) u95 95),(R Z2538 u97 97),Z3840⟩,⟨Z777,(R u63 Z1568 63),(R u127 (R u119 Z2840 119) 127),Z3953⟩,⟨(R u18 Z981 18),(R u34 Z1923 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4061⟩⟩,⟨⟨(R u1 Z205 1),(R Z1233 u96 96),(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨(R (R Z613 u75 75) u108 108),Z1423,(R u99 Z2630 99),Z3883⟩,⟨(R u79 Z812 79),(R u98 Z1735 98),(R u119 Z2886 119),Z3994⟩,⟨Z1027,Z2011,Z3320,Z4108⟩⟩,⟨⟨(R Z295 u66 66),Z1273,Z2368,Z3763⟩,⟨Z653,(R Z1470 u61 61),Z2682,Z3911⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),Z2968,Z4018⟩,⟨Z1076,Z2042,Z3488,Z4136⟩⟩,⟨⟨(R u79 Z341 79),(R u82 Z1316 82),Z2458,Z3805⟩,⟨Z704,(R u32 Z1503 32),(R u119 Z2739 119),Z3932⟩,⟨Z938,Z1880,(R Z3092 u59 59),Z4041⟩,⟨(R u82 Z1120 82),(R u105 Z2096 105),Z3543,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
