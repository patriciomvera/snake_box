import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1035941177416278150) (lf 100066027552796) (lf 1138823)) (node (lf 954848893111279762) (lf 14564384979) (lf 136355683172466) (lf 954848893111279762)) (node (lf 100617059360903) (lf 127558852821190) (lf 100617059360903) (lf 100617059360903)) (node (lf 101167352135830) (lf 16712114389) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10403029131) (lf 128656552321162) (lf 1982578) (lf 10403029131)) (node (lf 6789122479188201341064) (lf 119311441666201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128655344099466) (lf 4501501008774590709802) (lf 128655344099466) (lf 128655344099466)) (node (lf 16711622809) (lf 4722911483302723125304) (lf 16711622809) (lf 16711622809))) (node (node (lf 113809185431691) (lf 132505178595533) (lf 131953878499386) (lf 113809185431691)) (node (lf 121506840682651) (lf 6510321693) (lf 121506840682651) (lf 121506840682651)) (node (lf 106114751783057) (lf 7584211047) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187741) (lf 16376365244) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638256168252850312) (lf 133605092909203) (lf 133055269191766) (lf 7674638256168252850312)) (node (lf 53330676293657) (lf 576514084523606048) (lf 53330676293657) (lf 53330676293657)) (node (lf 133603213631667) (lf 132506990543024) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054304) (lf 95667175669776) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 13355786375) (lf 14564335817) (lf 131951865233436) (lf 13355786375)) (node (lf 118207768879251) (lf 14430036119) (lf 118207768879251) (lf 118207768879251)) (node (lf 100067236438150) (lf 66528037642343) (lf 100067236438150) (lf 100067236438150)) (node (lf 35737953558553) (lf 8121147495) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 11476787339) (lf 15906513101) (lf 131953073193006) (lf 11476787339)) (node (lf 7969822190145161576584) (lf 136903762026649) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 495422350444249102) (lf 129207851638955) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 549472143847866394) (lf 136905573990584) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 113811198697611) (lf 132505178595473) (lf 123158187999296) (lf 113811198697611)) (node (lf 121506572181645) (lf 14832803997) (lf 121506572181645) (lf 121506572181645)) (node (lf 105564995960976) (lf 7449960527) (lf 105564995960976) (lf 105564995960976)) (node (lf 12685107357) (lf 1007735) (lf 12685107357) (lf 12685107357))) (node (node (lf 10403111059) (lf 14832804051) (lf 131956428636256) (lf 10403111059)) (node (lf 123705863938201) (lf 15101272225) (lf 123705863938201) (lf 123705863938201)) (node (lf 1466517) (lf 4501537041969656250418) (lf 1466517) (lf 1466517)) (node (lf 1745097) (lf 131951059927056) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355901063) (lf 15638012041) (lf 1523770) (lf 13355901063)) (node (lf 118209782145159) (lf 53332287348761) (lf 118209782145159) (lf 118209782145159)) (node (lf 58827831894059) (lf 136905372803273) (lf 58827831894059) (lf 58827831894059)) (node (lf 12953526455) (lf 7986896983) (lf 12953526455) (lf 12953526455))) (node (node (lf 7453250302387237781643) (lf 14027448523) (lf 123157516910646) (lf 7453250302387237781643)) (node (lf 102814874558611) (lf 9150593986187843240136) (lf 102814874558611) (lf 102814874558611)) (node (lf 96768768688270) (lf 129207784521898) (lf 96768768688270) (lf 96768768688270)) (node (lf 846779546229620890) (lf 8255332411) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 927837190347636870) (lf 132506252353737) (lf 123159127523406) (lf 927837190347636870)) (node (lf 8117414155484147122316) (lf 1843407) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 63225878470707) (lf 7449731119) (lf 63225878470707) (lf 63225878470707)) (node (lf 1548445) (lf 8658034801) (lf 1548445) (lf 1548445))) (node (node (lf 14161240211) (lf 16443449557) (lf 131956831289446) (lf 14161240211)) (node (lf 123705863905425) (lf 133606435250403) (lf 123705863905425) (lf 123705863905425)) (node (lf 2007225) (lf 134156727763122) (lf 2007225) (lf 2007225)) (node (lf 56630687948871) (lf 100065759117336) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 110511187370119) (lf 129206509478091) (lf 1835104) (lf 110511187370119)) (node (lf 963870385950048390) (lf 119311441764505) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 129205167022219) (lf 136355080093896) (lf 129205167022219) (lf 129205167022219)) (node (lf 136902151184567) (lf 7986667575) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 112160656171146) (lf 62128917192783) (lf 133053121708086) (lf 112160656171146)) (node (lf 102265051635850) (lf 67076383981594) (lf 102265051635850) (lf 102265051635850)) (node (lf 35737416622097) (lf 15906726093) (lf 35737416622097) (lf 35737416622097)) (node (lf 102816283967642) (lf 16443613405) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 97317584773257) (lf 1728595) (lf 136353267253326) (lf 97317584773257)) (node (lf 53328528777241) (lf 576514084792107088) (lf 53328528777241) (lf 53328528777241)) (node (lf 12550824083) (lf 132507057856689) (lf 12550824083) (lf 12550824083)) (node (lf 576496490189815840) (lf 8657969217) (lf 576496490189815840) (lf 576496490189815840))) (node (node (lf 117108257235091) (lf 1761367) (lf 133056611369066) (lf 117108257235091)) (node (lf 1008911880453062800) (lf 128108608643271) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1098981675520901268) (lf 16712114419) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 127008023109831) (lf 123155503644696) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1204359) (lf 1035945575462789254) (lf 113260167282716) (lf 1204359)) (node (lf 1237015) (lf 14564384967) (lf 1237015) (lf 1237015)) (node (lf 127005875364007) (lf 127558852821158) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352037526) (lf 2040053) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11476770955) (lf 14832738507) (lf 2031736) (lf 11476770955)) (node (lf 7969714099905612644488) (lf 136903762043033) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1433647) (lf 130307900334283) (lf 1433647) (lf 1433647)) (node (lf 136902151184537) (lf 136905641238745) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 96216999387271) (lf 132505178595529) (lf 133053390143546) (lf 96216999387271)) (node (lf 103914386186381) (lf 15101305045) (lf 103914386186381) (lf 103914386186381)) (node (lf 132504104607919) (lf 7584211023) (lf 132504104607919) (lf 132504104607919)) (node (lf 12953559227) (lf 15839494332) (lf 12953559227) (lf 12953559227))) (node (node (lf 7674638256168252833928) (lf 117661972979858) (lf 136353804124246) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 15101305049) (lf 53330676293649) (lf 53330676293649)) (node (lf 133603213598867) (lf 132506722107568) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115489988768) (lf 105562780467216) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 10134610055) (lf 15638077641) (lf 136349911810076) (lf 10134610055)) (node (lf 100615582834823) (lf 972895731106496662) (lf 100615582834823) (lf 100615582834823)) (node (lf 126455515504774) (lf 136905372803303) (lf 126455515504774) (lf 126455515504774)) (node (lf 66524816023607) (lf 8121147479) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 11476885643) (lf 15906611405) (lf 105565330604086) (lf 11476885643)) (node (lf 7969822190145161560200) (lf 136904298930377) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97318524510375) (lf 129758144512202) (lf 97318524510375) (lf 97318524510375)) (node (lf 549472143847800858) (lf 136904768684216) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 113811198697607) (lf 132506252353741) (lf 128655746220096) (lf 113811198697607)) (node (lf 6936696433977169445004) (lf 14832738461) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 131954281685166) (lf 7449960495) (lf 131954281685166) (lf 131954281685166)) (node (lf 12953559197) (lf 1007727) (lf 12953559197) (lf 12953559197))) (node (node (lf 12013723795) (lf 16443416787) (lf 133055940280416) (lf 12013723795)) (node (lf 106113677893777) (lf 1013430876934635680) (lf 106113677893777) (lf 106113677893777)) (node (lf 2007219) (lf 134706483716275) (lf 2007219) (lf 2007219)) (node (lf 1745101) (lf 136349106503696) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13356032135) (lf 8560262142083443769480) (lf 1572928) (lf 13356032135)) (node (lf 963853893275631750) (lf 66526426882073) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816082649227) (lf 1117024664621465800) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416639129) (lf 7986896951) (lf 12416639129) (lf 12416639129))) (node (node (lf 86321394720907) (lf 14027448519) (lf 126456051843126) (lf 86321394720907)) (node (lf 102814874558603) (lf 8265118743802991411352) (lf 102814874558603) (lf 102814874558603)) (node (lf 96768768655502) (lf 1941613) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643826858) (lf 1007723) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1187857) (lf 123709085524113) (lf 126457662455886) (lf 1187857)) (node (lf 8117414157133615890572) (lf 1761487) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12550856883) (lf 62129856716849) (lf 12550856883) (lf 12550856883)) (node (lf 1581121) (lf 8658034785) (lf 1581121) (lf 1581121))) (node (node (lf 14161436819) (lf 16443482325) (lf 133056342933606) (lf 14161436819)) (node (lf 123708011454617) (lf 15705358563) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548437) (lf 133605831098546) (lf 1548437) (lf 1548437)) (node (lf 127007486189767) (lf 105563317338136) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 110511187435657) (lf 129206509461643) (lf 1884262) (lf 110511187435657)) (node (lf 1253401) (lf 123709622509769) (lf 1253401) (lf 1253401)) (node (lf 102266259726474) (lf 136355549880520) (lf 102266259726474) (lf 102266259726474)) (node (lf 136901614297241) (lf 2039929) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 112160656195725) (lf 53331750412305) (lf 136351656640566) (lf 112160656195725)) (node (lf 102264984453258) (lf 67076383916058) (lf 102264984453258) (lf 102264984453258)) (node (lf 62126769446959) (lf 16175177933) (lf 62126769446959) (lf 62126769446959)) (node (lf 1548349) (lf 15906611389) (lf 1548349) (lf 1548349))) (node (node (lf 6493974569610265067656) (lf 7718232147) (lf 123159664394326) (lf 6493974569610265067656)) (node (lf 53328528777233) (lf 436899747296051232) (lf 53328528777233) (lf 53328528777233)) (node (lf 16308986035) (lf 132506789224625) (lf 16308986035) (lf 16308986035)) (node (lf 106115557105825) (lf 8657838145) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 10537345173) (lf 531473140380483654) (lf 136355146301546) (lf 10537345173)) (node (lf 1008911880453030032) (lf 128108608643239) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 531455546046693414) (lf 16443662549) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 127007486173319) (lf 131951596797976) (lf 127007486173319) (lf 127007486173319))))) (node (node (node (node (lf 1204363) (lf 14564270279) (lf 123155772080156) (lf 1204363)) (node (lf 47832447000599) (lf 14564384919) (lf 47832447000599) (lf 47832447000599)) (node (lf 127005338427527) (lf 127558852591782) (lf 127005338427527) (lf 127005338427527)) (node (lf 100617260679318) (lf 2007253) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13624254603) (lf 15906480331) (lf 105564793733166) (lf 13624254603)) (node (lf 7969822190145161576596) (lf 136904298930389) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 495422350444281894) (lf 130307900334251) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 1531963) (lf 136905574121688) (lf 1531963) (lf 1531963))) (node (node (lf 113809185431687) (lf 132506252353743) (lf 136351925076026) (lf 113809185431687)) (node (lf 121506840682645) (lf 15101305037) (lf 121506840682645) (lf 121506840682645)) (node (lf 132503030849681) (lf 7584210991) (lf 132503030849681) (lf 132503030849681)) (node (lf 12685107357) (lf 134156258083004) (lf 12685107357) (lf 12685107357))) (node (node (lf 10134659219) (lf 133055269986450) (lf 126458870415456) (lf 10134659219)) (node (lf 88521223381137) (lf 15101305041) (lf 88521223381137) (lf 88521223381137)) (node (lf 1515699) (lf 1085497268139327664) (lf 1515699) (lf 1515699)) (node (lf 106115221553312) (lf 113259361976336) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208351879) (lf 15638143177) (lf 1425454) (lf 11208351879)) (node (lf 118207768879239) (lf 1777753) (lf 118207768879239) (lf 118207768879239)) (node (lf 126456052375686) (lf 132506789404873) (lf 126456052375686) (lf 126456052375686)) (node (lf 66524279136281) (lf 8121147447) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13624369291) (lf 15906480269) (lf 113261912113206) (lf 13624369291)) (node (lf 1269787) (lf 123709622395033) (lf 1269787) (lf 1269787)) (node (lf 97318524477583) (lf 129758144512170) (lf 97318524477583) (lf 97318524477583)) (node (lf 549471593488007194) (lf 8255332459) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 927837190414786698) (lf 123709085556881) (lf 131954281152576) (lf 927837190414786698)) (node (lf 8117414157133615939732) (lf 1008927826794610844) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131953275027600) (lf 7449927759) (lf 131953275027600) (lf 131953275027600)) (node (lf 1581245) (lf 974959) (lf 1581245) (lf 1581245))) (node (node (lf 14161207443) (lf 14295916693) (lf 136354475212896) (lf 14161207443)) (node (lf 123708011454621) (lf 1859683) (lf 123708011454621) (lf 123708011454621)) (node (lf 1548473) (lf 134156727894226) (lf 1548473) (lf 1548473)) (node (lf 14228750536) (lf 85772107743256) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 7305658333200028598407) (lf 1663051) (lf 1687630) (lf 7305658333200028598407)) (node (lf 963870386017198226) (lf 66526963769369) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 129205167055019) (lf 136355549880550) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711622839) (lf 7986798679) (lf 16711622839) (lf 16711622839))) (node (node (lf 112710479126669) (lf 936862535504150670) (lf 128655075131446) (lf 112710479126669)) (node (lf 85772310036618) (lf 9150593986187708924056) (lf 85772310036618) (lf 85772310036618)) (node (lf 96218677297294) (lf 16175177963) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826842) (lf 8255266875) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 88520417992841) (lf 132505178546321) (lf 128656685744206) (lf 88520417992841)) (node (lf 1318945) (lf 15034138830) (lf 1318945) (lf 1318945)) (node (lf 12282388627) (lf 4722875450107926020144) (lf 12282388627) (lf 12282388627)) (node (lf 576496490458316832) (lf 8658034753) (lf 576496490458316832) (lf 576496490458316832))) (node (node (lf 86321931657363) (lf 14832803989) (lf 136354877866086) (lf 86321931657363)) (node (lf 123708011454609) (lf 16242229475) (lf 123708011454609) (lf 123708011454609)) (node (lf 2007229) (lf 2007157) (lf 2007229) (lf 2007229)) (node (lf 113812943986823) (lf 113259898847256) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 109960827576454) (lf 128656686547147) (lf 1917034) (lf 109960827576454)) (node (lf 88520954929301) (lf 136904298930391) (lf 88520954929301) (lf 88520954929301)) (node (lf 128655344124075) (lf 1925227) (lf 128655344124075) (lf 128655344124075)) (node (lf 12953526425) (lf 4722911483303528562776) (lf 12953526425) (lf 12953526425))) (node (node (lf 43433863553039) (lf 62127843434513) (lf 123157785346106) (lf 43433863553039)) (node (lf 1286173) (lf 67075712827418) (lf 1286173) (lf 1286173)) (node (lf 62125695688721) (lf 131957302051020) (lf 62125695688721) (lf 62125695688721)) (node (lf 35738222026781) (lf 16376496348) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7674638247921714299016) (lf 133605092925651) (lf 126458199326806) (lf 7674638247921714299016)) (node (lf 53330676293661) (lf 576514084792107040) (lf 53330676293661) (lf 53330676293661)) (node (lf 16308920467) (lf 132506990739664) (lf 16308920467) (lf 16308920467)) (node (lf 106115288670369) (lf 83572547584016) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 117108525703317) (lf 531473140380483606) (lf 133057014022256) (lf 117108525703317)) (node (lf 1368103) (lf 128108608413863) (lf 1368103) (lf 1368103)) (node (lf 531455546046595094) (lf 2007283) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 127008023044231) (lf 136349643374616) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 9799024774) (lf 15638012103) (lf 128653330300956) (lf 9799024774)) (node (lf 100615582834835) (lf 14430134423) (lf 100615582834835) (lf 100615582834835)) (node (lf 127005875298439) (lf 127008761233574) (lf 127005875298439) (lf 127005875298439)) (node (lf 1515577) (lf 8121147507) (lf 1515577) (lf 1515577))) (node (node (lf 10403045515) (lf 14832771277) (lf 128654538260526) (lf 10403045515)) (node (lf 7969822186296669536392) (lf 123709622493337) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 495422350444281870) (lf 130307900137643) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 549472143847866410) (lf 136905574121656) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 113811198713999) (lf 123709085573265) (lf 113262583201856) (lf 113811198713999)) (node (lf 121508719763613) (lf 15101304989) (lf 121508719763613) (lf 121508719763613)) (node (lf 132504104607889) (lf 7449960551) (lf 132504104607889) (lf 132504104607889)) (node (lf 1548475) (lf 1056879) (lf 1548475) (lf 1548475))) (node (node (lf 10403094675) (lf 14564368595) (lf 128657893703776) (lf 10403094675)) (node (lf 106113677893785) (lf 15101304993) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548467) (lf 1990771) (lf 1548467) (lf 1548467)) (node (lf 1679561) (lf 128652524994576) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208417415) (lf 14564270217) (lf 1490998) (lf 11208417415)) (node (lf 118209782161559) (lf 66526963769431) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400875) (lf 136904835915977) (lf 1400875) (lf 1400875)) (node (lf 66524816023577) (lf 7986896999) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 13624500363) (lf 1695823) (lf 117659958689846) (lf 13624500363)) (node (lf 3959660571) (lf 136903761928345) (lf 3959660571) (lf 3959660571)) (node (lf 96768768688294) (lf 129758144315562) (lf 96768768688294) (lf 96768768688294)) (node (lf 102816351084699) (lf 1007731) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 927837190414786694) (lf 132505178579089) (lf 136352327729216) (lf 927837190414786694)) (node (lf 8117414157133615939724) (lf 1843415) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1466419) (lf 7449927727) (lf 1466419) (lf 1466419)) (node (lf 12953559197) (lf 70376932425838) (lf 12953559197) (lf 12953559197))) (node (node (lf 12013756563) (lf 14832836821) (lf 128658296356966) (lf 12013756563)) (node (lf 106113677861009) (lf 63229100089443) (lf 106113677861009) (lf 106113677861009)) (node (lf 1515669) (lf 134156727894194) (lf 1515669) (lf 1515669)) (node (lf 1630279) (lf 1245208) (lf 1630279) (lf 1630279)))) (node (node (node (lf 84122371432583) (lf 7181295691) (lf 1753174) (lf 84122371432583)) (node (lf 963870386017198214) (lf 136903762043093) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 129204361715851) (lf 131957033582792) (lf 129204361715851) (lf 129204361715851)) (node (lf 106115288719513) (lf 7986798647) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 112159850864778) (lf 1712209) (lf 131953610063926) (lf 112159850864778)) (node (lf 102265051635858) (lf 67076383981642) (lf 102265051635858) (lf 102265051635858)) (node (lf 1450033) (lf 132507057873101) (lf 1450033) (lf 1450033)) (node (lf 103366643761306) (lf 1007675) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 97316510998665) (lf 8855446076609772716176) (lf 131955220676686) (lf 97316510998665)) (node (lf 35736342732825) (lf 1843297) (lf 35736342732825) (lf 35736342732825)) (node (lf 16308953267) (lf 132507057856721) (lf 16308953267) (lf 16308953267)) (node (lf 576496490458251296) (lf 8657969249) (lf 576496490458251296) (lf 576496490458251296))) (node (node (lf 10268876947) (lf 9003002018649834406036) (lf 131957099724906) (lf 10268876947)) (node (lf 1008894837687255184) (lf 16242262243) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 2007189) (lf 16712114419) (lf 2007189) (lf 2007189)) (node (lf 127008023060679) (lf 117657945423896) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 109961364447366) (lf 113263389532298) (lf 1966192) (lf 109961364447366)) (node (lf 119307817394327) (lf 136903762043081) (lf 119307817394327) (lf 119307817394327)) (node (lf 128654538793098) (lf 4501501009324950700106) (lf 128654538793098) (lf 128654538793098)) (node (lf 16711688377) (lf 4722911483303528431672) (lf 16711688377) (lf 16711688377))) (node (node (lf 96216999387275) (lf 62128917192721) (lf 128655343566906) (lf 96216999387275)) (node (lf 103914654638235) (lf 1810525) (lf 103914654638235) (lf 103914654638235)) (node (lf 62126769446929) (lf 7584211051) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953559227) (lf 16376496316) (lf 12953559227) (lf 12953559227))) (node (node (lf 7674638256168252850316) (lf 133604958691475) (lf 128657222615126) (lf 7674638256168252850316)) (node (lf 53328528744465) (lf 576514084792041504) (lf 53328528744465) (lf 53328528744465)) (node (lf 102816619585683) (lf 132506990739632) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115490054320) (lf 1179664) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 14295441557) (lf 531473140380385302) (lf 136355548954736) (lf 14295441557)) (node (lf 56628540203047) (lf 127008828350631) (lf 56628540203047) (lf 56628540203047)) (node (lf 101167352135846) (lf 16443662549) (lf 101167352135846) (lf 101167352135846)) (node (lf 963883583378350214) (lf 1277980) (lf 963883583378350214) (lf 963883583378350214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f609e813f0849 0x4f41f0813b07c5 0xd041a18452827b 0xf8610481ec827f) (w 0x11fc234829507f5 0x1096178830087c7 0xf3a241c2a103d9 0x8fc1ef4485876e)) (q (w 0xd041e74487883e 0x62c0bd44898712 0x123608a81348917 0x123e04581010305) (w 0x1042248c13b03b1 0x1172249c40d022a 0x11c224ac3890716 0x118a24bc33f068e))) (q (q (w 0x125624a8475072a 0x12661c583990875 0x1264231838d085d 0xe241c68432885f) (w 0x10ec1cb84748867 0x44409344338866 0x126e0b1800688eb 0xbf610382fd0631)) (q (w 0xeaa24ec33506b9 0xddc1b8449f8546 0x128e19a832a8943 0x129620c83db0825) (w 0x129e16282c303d9 0x2da14cc2990905 0x6a205bc0b9000a 0xe3421640b9829e)))) (q (q (q (w 0x1a404c448388b2 0x103c1cc84168953 0x12b615183a88957 0x12be20b838b0845) (w 0x12c6207838d0845 0x12ce20f83430829 0x6ca25ac3770751 0xcba25bc1b50056)) (q (w 0xe3422744b9822a 0xe34236442b8856 0x50c0ef44bb8862 0x12fe1bb836e897b) (w 0x130620c83d30845 0x130e1e883d708d9 0x113e22483d3089d 0x113c1ed83d508d9))) (q (q (w 0xecc1db843e889f 0x107c19f841c898b 0x13260818304898f 0x1052265c1030269) (w 0x1072266c41b069a 0x1072267c4150692 0x4c2177c42105de 0x82c18c44d18226)) (q (w 0x11da269c36106be 0x118226ac3470682 0x11fa26bc395071e 0x130e261846907a6) (w 0x1366043815f0301 0x136e104820d06c5 0x137623b834b0851 0x13741a2833f084d))))) (q (q (q (q (w 0x90c1868212884f 0x7a40f582568427 0x43c0a781b289bb 0x5940b681b489bf) (w 0x138e08781aa89c3 0x7620bec0fd02f9 0x62c1fe44e5826e 0x6341cf44e78312)) (q (w 0x13a612181ec873f 0x13ae015802d0661 0xef2276c1bd03a9 0x62c20944ef866a) (w 0xf0c0ba83bc89e3 0x13d60e683c089e7 0xd7227bc3330785 0x53c0bd44f9861a))) (q (q (w 0x13f60e183c089f7 0x4f4214813907d1 0x10a60f98300827b 0xd7227fc26f03d9) (w 0xaac0f645018632 0x141618b83a48a07 0x78a283c1170269 0x7b2284c1e502da)) (q (w 0x5840c2425184a2 0x14360b081b88a17 0x7fa287c2710779 0x8fc1704511840a) (w 0x6d40b681808a27 0x9cc1b6451582c2 0x146614882dc8a2f 0x60228dc16106e5)))) (q (q (q (w 0xe1c1e7451d82aa 0x148612d82b88a3f 0xea2291c2f106d9 0xf540ea452582da) (w 0x14a607381e08a4f 0xa9e15682a703d9 0x942152c2a50a05 0x85c190424b8496)) (q (w 0x5ac0ba81b284a3 0xc2414a83a0855b 0x140e1c483ce8743 0xdca295c16106dd) (w 0xdb2296c36d02d6 0x53c1b8437f86fe 0x14c60e681e08a5f 0x14ba13fc08504fd))) (q (q (w 0x5941d4452f86ea 0x14d60ce85308a67 0xb7229bc2c105b9 0xafc16e4539852a) (w 0x14f60ab83708a77 0x6740e0c1c10a51 0x15060e785288a7f 0x126a2a1c23705bd)) (q (w 0x66c1d445458232 0xe7e149839e8a8f 0x8d22a4c0f303c1 0x42a2a5c2d30406) (w 0x42e0bf8181001e 0x9ea2a6c33903d9 0x8e416c41f183e2 0x154603681808a9f)))))) (q (q (q (q (q (w 0xf022a9c2150661 0x4c0ff45258a4a 0xc1a2aac3010606 0xc6c180455783f6) (w 0x156e18583a48ab3 0xa2a2aec3770779 0xde429e455f8026 0xe241e8839c8a7b)) (q (w 0x59c1df43098612 0xedc05782ba873b 0x9de03e82768ac3 0xcb4195802f043d) (w 0x159625383bc8ac7 0x7622b3c30b06b9 0x3c0bf45698312 0x6641d4456b8302))) (q (q (w 0x4f60e9813c8adb 0x144a109c1f30425 0xf6c16e456f87ae 0xe861e983a08ae3) (w 0x122a13fc29104fd 0xe241d0448b871a 0x9fe1cc827e8743 0xada2b9c3b3079d)) (q (w 0x8ac1b04575842e 0x15e619d85648aef 0x2d22bdc02b023d 0x9f22bec1b50056) (w 0x9a428b457f810a 0xdbc13583728a2f 0x160e1a485728b03 0x98a2c2c18f03a9)))) (q (q (q (w 0x1cc131458780da 0x162e08381828b13 0xf3a272c4e506c1 0x6740f0458d871a) (w 0x6d42bd81b28b1f 0x164e0e183c28b23 0xae22cac393079d 0xebc1e74597815e)) (q (w 0x7840b883c08b33 0x16761d7851e8b37 0xf3a2cfc1c90781 0x3400345a18686) (w 0x16960df858e8b47 0xf3a0f8c25b03e1 0x61c0ec45a7875a 0x16ae1d883ce8b53))) (q (q (w 0xf3a2d6c16d0781 0xebc15b45af8722 0x16c60cb8528856f 0x13ca2d9c0dd0ae1) (w 0xafc27945b5866a 0xb2c0f645b7866a 0x16ee1e185b98592 0xefa2dec3b70b41)) (q (w 0x9bc28745bf83a2 0x73c0ce85288a1f 0x7dc18683008a53 0x170e0a381e28b83) (w 0x79c2b145c5839e 0x172617885c08b8f 0x172e1b0820b06bd 0xcaa2e6c1930301))))) (q (q (q (q (w 0x9741b645cf85e2 0xdf41b745d186f6 0xc0a2eac1570ba7 0x6da103c307040e) (w 0x88c2b145d78386 0x12722ecc2f10b9e 0xe82104c209041a 0x56c1b743a1831a)) (q (w 0x2cc0db45db86fa 0x98a2efc1190bbb 0xbd22f0c21f000a 0xcd424e8563061a) (w 0x178e0b0817e8ac7 0xb7a2f2c14703c9 0xcec1de45e78472 0x6140b28182877b))) (q (q (w 0xa7c14b81ec8bd3 0x17b618783008bd7 0x17be15782a903d9 0xf86137822707c1) (w 0x17c61c18195074d 0xe0c2f9c1c70781 0x17de0ca83a88beb 0xe0c2fcc1d10781)) (q (w 0x17f6125849c8bf7 0x7c22ffc3830749 0xde42fb41f1871e 0x15c607085708bef) (w 0x6d22c5c08b0b15 0x56c1b8460182c2 0x724166460386f2 0x18161bb855d077e)))) (q (q (q (w 0xdba303c16d077d 0x15fa2c4c36d0b12 0x24053457f8522 0xac2004c2030022) (w 0x80e19a82090a1e 0x782158c1e90599 0x6640f0460981d6 0x90612084e88c17)) (q (w 0xcd4104850f03d9 0x10a6186842889d3 0x155a287c1a10751 0x7ec182460d820e) (w 0x8342ac460f820e 0xcec27945598602 0x184e1c281ec8c23 0x9f22f6c1f30bd9))) (q (q (w 0x126c0da461584b6 0x185e1c183a88937 0xe9230cc3830781 0xdf41e0461b87c2) (w 0x187e1be83be8c3b 0xe9a15bc25b056d 0x1b4003462182ea 0x43c0934623801e)) (q (w 0x18960c7843a824f 0x6e2313c28d05c1 0xa5417041b9822a 0x18ae14882e08c53) (w 0x16ca316c53907e1 0x4b4084462f8582 0x59c1e04631801a 0xdb231ac3710c67))))))) (q (q (q (q (q (q (w 0x4ca138c27104ce 0x51409846378086 0x18ee08a81b68c73 0x1622133c26704c5) (w 0x48409a463d86f2 0x19060a281328c7f 0x6d2321c15b0365 0x2c4066464582c6)) (q (w 0xf6c1e746478392 0x33c03380d28c93 0x12fe0ad84be8c97 0x1be0db806f0365) (w 0x1852326c22b0a01 0x85c15d46158722 0x36e06d83fe8c9f 0xc1a094c0fd0251))) (q (q (w 0x444190417d82fa 0x194603580068223 0xc1a329c1030305 0x8ac16646558212) (w 0x19661e083bf0caf 0xd72093c127065d 0xce41ce465b8622 0xe742f58588873b)) (q (w 0x14cc138837706de 0xcc2138c37706de 0xf7a1cec32d044a 0x15fa299c415007a) (w 0x9c2d1457f8732 0x1bc013c131025e 0x22c0c245a3836e 0xbc4183465d8202)))) (q (q (q (w 0x19860b681b28cbf 0xdc4331c26904c5 0x19860b286608ccb 0x8fe11d823f08ad) (w 0x612333c33506bd 0x8ec1f546698202 0xddc1df466b88b2 0x19be115833c8cdb)) (q (w 0x19c61e083bf022a 0xcc2339c1710cc2 0x1c41b84675822a 0x19bc1e046458c8a) (w 0x70c0f1466f877e 0x6fc33981e08cef 0x10c01f80068ce7 0x93412981ec8cf3))) (q (q (w 0x2c0078132849b 0xb3233dc65104a7 0x9cc2dc8227094e 0x1034081841a8cfb) (w 0xc5a33fc34b068e 0xe9c340c3a9041a 0xab401581b48d07 0x103a342c16b02ea)) (q (w 0x105c25783990336 0x10402280068d0f 0x1a2600d80a28083 0x1082345c1c303bd) (w 0xf6c0ec468d875e 0xefc33e83c28d1f 0x165e1db85968cfb 0x1a461c181c7077d))))) (q (q (q (q (w 0xe3c349c6490825 0x12fc1d48421033e 0x106c179841d068e 0xecc166826f0ab6) (w 0x2f605e82d7083a 0xffc05e84a70831 0xe0c1b183110b72 0x1a4419a85f50456)) (q (w 0xd5e1ab861a817b 0x67c1f785710825 0xe941d3828d0bde 0xe922adc2bf0706) (w 0x156c20c84a70556 0x8ac1ab80bd06b2 0x2f61c185f50d22 0xffa155c4a70781))) (q (q (w 0x3841e085b909da 0xfbc155841907b6 0x5b40cf81a10826 0xaae1888383030e) (w 0xea21abc335077d 0x10441c185ff0556 0x15e415242ab817a 0x156e317841289db)) (q (w 0xf140e881cd07fe 0xf040e68692878b 0xcec2f58417072a 0x13b420c828d078a) (w 0x10741a383b50622 0xc2c20d83a309de 0x15e60e684bc878b 0xcec1df81cd0ab5)))) (q (q (q (w 0x16e413783ff03da 0xe8c2768419078a 0xa3405e84110622 0x5b41d340bd8556) (w 0xa942b884188747 0x104c15f828d0676 0xe9c0d083ef033e 0xaac1f0835d0706)) (q (w 0xf6c2b442ab817a 0xe0c1d183c0878b 0x7b205ec0bd0556 0x12c41e742ab84aa) (w 0x13b62f582668747 0x156e10682050849 0x173a2b4c2f104e1 0xf3a2ffc2190672))) (q (q (w 0xcd420f83d1068a 0x45c208840d076e 0x86c2e783310a8a 0xbc42c0825f000e) (w 0x12bc2ff81ed06fe 0x7ec0f985690846 0x16220f9c2f103f2 0x87c0f581f986fa)) (q (w 0xbc0ae800703fa 0x98a12fc2f103e6 0x1a1bfc1ff0006 0xdfa2a2c1fd04c2) (w 0xdcc2c085450b8e 0xbc4193802f04be 0x1784296425f83e6 0xe740f981e903ee)))))) (q (q (q (q (q (w 0x7fa1bfc2f104be 0x7b410f80010ba2 0xbc412f839d06fe 0xbc42e841ff83e6) (w 0x87e0ff85cf0a9a 0x87c2aa83350635 0x7fc2e781f305e2 0x7a40fb81f883e7)) (q (w 0x7ce2b482f103e6 0x408b85d50ca9 0x46a0fcc1f305e2 0x1cc0ad8007020a) (w 0xc1c1be836d06de 0x7e60fc81f305e2 0x5ea0ffc2bf0785 0x3c05383ef031a))) (q (q (w 0xc1c07e81230caa 0x12cc242418d881e 0x103408280070436 0x5a42588411031a) (w 0x53c0ab815b02ca 0xf44108837d06de 0x108c20f831b0ab2 0x10941838569066a)) (q (w 0x7e4196833103e6 0xbc42e9815d05e2 0xa3c1d58422831b 0x3841e241f3851a) (w 0x87e105831a83f3 0xfe212fc1910a61 0x11b21bfc28f0526 0xdfe1bf83fd0522)))) (q (q (q (w 0x118c22d829507ed 0xb042cb437f86fe 0x4be014812e873b 0x4ca1e2c10309a5) (w 0x8b401b412f825e 0x34c1e1802107ef 0x6342104545819a 0xe241c3854d8836)) (q (w 0xf7c07184188aab 0x13de27b835481c7 0x2aa2acc42f079d 0xd2c23a45c780f6) (w 0x17bc0d085c688eb 0x83410880aa8b9f 0x7ac15945d38632 0x38c20945d583ce))) (q (q (w 0x17fe121865a8bc3 0x179a30dc0910cd1 0xe641cf45e787ae 0x16861eb85a0873f) (w 0xb822c2c3d30b09 0xf54272462f87a6 0x5f61c6817c89cb 0x1360268001009d)) (q (w 0x13e04a8003012d 0x94204ac1630c89 0x79c2b140978692 0x946070858482c7) (w 0x169a2b1c3d90921 0x4042f445858722 0x19160e681de8bd3 0x6440ef46558322))))) (q (q (q (q (w 0x1a0e08186828cd3 0xac01346918306 0xc0c103831a804f 0x106407a83de8607) (w 0x8f611c823d0d27 0x46a28bc5170b11 0xbe196832b005e 0xe9a195c19103c1)) (q (w 0x96c15e46958616 0x1a660aa817e8d2f 0x116a34dc6150841 0x15e222dc46b0c2a) (w 0x91407b446b8322 0x8b401c42458492 0x176023805c845b 0x164a2bcc0690369))) (q (q (w 0x23c0c04593866a 0x1a7e00180b48d3b 0x2d2350c1030605 0xb603781b7005a) (w 0xcc20dbc1150b45 0x179c20f46a38436 0x1a9e02181348d4b 0x602354c1610365)) (q (w 0x1aae0b085e3001e 0x5fa356c37f05b9 0x19ba357c153032a 0x7f418246b182e2) (w 0x9bc1d446b385e6 0x7d411a43818702 0x15be2b783de83eb 0x602288c2850a21)))) (q (q (q (w 0x71c20846b580d2 0x1ae60a9817e8d6f 0x106a35dc10302fd 0xa3c16e46bd8682) (w 0x10840c6841c8d7f 0x1b0e0e381b48d83 0x1b161df8359074d 0x1b1e1a7834b08dd)) (q (w 0x7341c186c503bd 0x1b261bb83a68d8b 0x6ca365c21708a1 0x70c1df46cd8386) (w 0x1b460cf86c48d9f 0xeb61d883ad087d 0xda1d8c3d3079d 0x10fe06980cd0042))) (q (q (w 0xd8a369c0af07fd 0x43c09246d58492 0x22404680068daf 0x1a142bc80068db3) (w 0x5fc0c0800f02ea 0xf3a36dc16b02e2 0xd2c22a46dd869e 0x52c02f46df86a2)) (q (w 0x1b860a081e28297 0x60a371c16106e1 0x4142ab46e58116 0x1b9e0ac81b48aaf) (w 0x1342374c0b1000d 0x12c31f44d1807e 0x1bae10c832e8c7f 0x16041314337866e)))))))) (q (q (q (q (q (q (q (w 0x67c1d4458186e6 0x3f424546ed86f2 0x59c0b284bc8ddf 0x1bce1ea83ce8de3) (w 0x117237ac1d10c39 0xdd427746f7868e 0x1be61bb83c086eb 0x7b22a4c19d0a91)) (q (w 0x136e1b084db0456 0x8d237dc19f03c1 0xa608d802905f2 0xd8208dc37b0781) (w 0x9bc26d46fd866a 0x93e12782aa89b7 0x194c0bf812f0cf5 0x5c4303412f8206))) (q (q (w 0x60413485868557 0x161e0ab837d06e2 0x1182303c5cb0cf9 0x21c003467b870e) (w 0x1c061db86488dff 0x1b2437c820d0b71 0xe0c3404703896a 0x95427c45f18be2)) (q (w 0x1a0607e86d689f3 0x1c16186825506c5 0x19ba383c53b0785 0x13e42dd47098706) (w 0x59c0b6817e8b77 0x194c0b281848e17 0x64c2e3470d8206 0x125c26a846e8e1f)))) (q (q (q (w 0x13560c581d4892f 0x12061c583910901 0x17721fbc3f701a1 0x20c30a45dd8226) (w 0x16161a585848e23 0x131c20f818d0d79 0x1c4e2f384368d7b 0x10e61cc83910871)) (q (w 0x1336267818d0999 0x4d2353c1150d4d 0x5ac1d447158096 0xd2419f84568e2f) (w 0xf9411c83e8867f 0x3040da423f847e 0x83415940c7818e 0xace1d483a704de))) (q (q (w 0xf96273862507e1 0xf3a1f4c08507dd 0xc2c1d543f18dbe 0x139e1c1850e8757) (w 0x19b2287c5730839 0x1baa312c6f90cae 0xecc23c46eb8672 0x1c6e1e78719875e)) (q (w 0xf0a38ec6c7079d 0x1c7e2dc81ed0676 0xefa118c23109c9 0x1072390c33502d6) (w 0xd141a5841f066a 0xa3c29b84068e47 0x12460c584908e4b 0xefa393c57308f5))))) (q (q (q (q (w 0xcd4394c1c70db6 0xd1419a84568e57 0xb7a396c3510dbe 0xecc22a472f847e) (w 0xd441a284568e63 0x169e2d384208e67 0x107239ac3910b31 0x80414547378b06)) (q (w 0xc04480710403 0xa8c2734739816a 0x1cf619a861e8e77 0xebc1d98421083a) (w 0x103c26a84228e7f 0x64c0a9869c89ab 0x1d0e0a985cc8e83 0xd143a2c0bd083d))) (q (q (w 0x1d2609d87448e8f 0x10823a5c5ef09cd 0x1b0420d45af8b5e 0x1d362db82dc8d83) (w 0x10723a7c4c5079d 0xd141a5841f0e9a 0x12123a6c423051e 0x4a40c1475186a2)) (q (w 0x66c38b869c8253 0x10041c6840a8e2f 0x61c05c869c8803 0x22c3a140b983aa) (w 0x102e0ad859083ab 0x189625a82a90c49 0x1d2a3a9c6ab000d 0x2cc374474b8672)))) (q (q (q (w 0x118c2ce84608eab 0x1a7e000869e88c3 0x142a392c72508f5 0x1c5a340c6a90d02) (w 0x55c34e47178546 0xd4432447578326 0x12461ea84908eb3 0x1d6e25b856b000d)) (q (w 0x19f23aec1fd0515 0x140c232475f838e 0x9c419286428ec3 0xe6428747638cda) (w 0x166421047658e8e 0x1d1c3b287630ecf 0x15ca3b1c4170732 0x1da61cc87658696))) (q (q (w 0x6ca27dc18b09f5 0xd3c07f84fb0dae 0x105c1cc818d0836 0x16ec20d44fb883a) (w 0xd141a78723083e 0x13ec210859d0daf 0x37407183ff0ed2 0x1d8c211818b0d1e)) (q (w 0x1c6a27dc3db082e 0xc9428b468f8dbe 0x10323b1c3bf0782 0x19b227dc40f09f6) (w 0x13ec208466d8e96 0x1d6c0b0842089f7 0x66c26c84170722 0x120433d84628e97)))))) (q (q (q (q (q (w 0x169e0b085a68903 0x108233dc1610b21 0xf6c20e867b0b0a 0x1d1c2cc4585882e) (w 0x13643ad81610842 0x1bfa33dc74b0336 0x4642e686ff8116 0x16623a5c6a902c2)) (q (w 0x1d2c21087290e46 0xf6c2c2867b095e 0xbcc08380068b0b 0x10442c2840c8cf7) (w 0xecc3ac44fb89f6 0x16161698415083a 0x16143adc73b0961 0xe5c1c9854c8b0b))) (q (q (w 0xd443368766872f 0x103c1cb82d3082a 0x19b61cb87588a9b 0x3fc09284df0915) (w 0xebc210818d0836 0x16142a684230cda 0xd4420883db081e 0x108207fc2d3082a)) (q (w 0x108c3ac83870d02 0x104420e83b30e76 0x23c169841506a2 0x108c2aa83ce824b) (w 0x1d2c21083af0e76 0x10541a880ff024a 0xf6c27d82d30822 0x1d9420e40ff881a)))) (q (q (q (w 0x103c20b839907b6 0x6360d084b4824b 0x1bf419a82550cf9 0x4dc20f83df024a) (w 0x103407f81390276 0xcd4105867c824b 0x169a12ac6670dfa 0x1cac20e85910696)) (q (w 0x104420f8749095e 0x10341ed81250276 0xd44287412581fe 0xf6c3a484b104aa) (w 0x105409d841f026e 0x494208874105a6 0x179a07fc40d01fe 0xecc20e41258582))) (q (q (w 0x3fe35b80fe8917 0x135c22e839108e5 0x108c1c4841a88bb 0x137e06e840289af) (w 0xda60a8825b06d1 0x37407186d707fd 0x1c041ed87470e9a 0x13ee07f8417081a)) (q (w 0x1d3406e81d107fd 0x13ec38083db0e8e 0x13ee20680ff082e 0x1052287c16506dd) (w 0xf6c27d82d30ea2 0x162207fc0ff081a 0xea41d382a905f6 0xaa40ab817e8553))))) (q (q (q (q (w 0x12bc34383770956 0xe541c8841b0842 0x1082154c0ff082e 0x1d6c21183870eae) (w 0x3fc154875b0e2e 0x6cc1b583be81ff 0xc8418f810f0666 0x1062154c2ed05ee)) (q (w 0x1c40da40ff81fe 0x104a18fc3730b02 0xe4c20740ff81fe 0x11e21b5c4210643) (w 0xdce1d68443076a 0xf3a1c9c6d1083d 0xdac34743ad86e6 0xe4c26043b5881a))) (q (q (w 0x3fc1da839387ae 0xabc18b43b58832 0x68c36884b50d92 0x103436f874e8887) (w 0x3fc1da84430866 0xed407f84430982 0x13ee0e680fe8887 0x574003808d0eb9)) (q (w 0xa64018825d06e2 0x8ac01d82cd043a 0x4741be83c1077e 0x13ec29a80ef01ce) (w 0x1341f8842f016e 0x1b4429a80e701de 0x110c1da840d01fe 0x3fc27d858e8887)))) (q (q (q (w 0xfc625883f08a9b 0xfc40d186270969 0x153406a80ef047e 0xed420680ff0886) (w 0x73433743f1898a 0x3fc1c983f08887 0xfc600780a28727 0xed41c981c30815)) (q (w 0x5d41b7439381fe 0x10bc3a7417582ce 0xa1c14080a4876b 0xe4e1c984188a9b) (w 0x3fc1c981970c89 0xdf42c383c08aab 0x1a2c3c4810b0b 0xc413782690abe))) (q (q (w 0x8ac01d821d059a 0x5540b583c1077e 0x23c34e80b70306 0xf4c23a84448063) (w 0xf3c2c283728077 0x47401d80310b0e 0x10742aa813703b6 0x65c2a086df0da2)) (q (w 0x14d4077804d0a66 0xc607f840d0726 0x13ec01dc14d03bd 0x65c29a80ef0062) (w 0x1792018c39301fe 0x36c1ef404d81de 0x23e04782d481b7 0x4760e181530b21))))))) (q (q (q (q (q (q (w 0x3bc299808f0251 0x70c34581e1026e 0xe4c0cb840d0dbe 0xc620c803101fe) (w 0x3fa047c0ef0b49 0x88c09341298a62 0xf0c1df8385059a 0xcd4322813703b6)) (q (w 0x103a093c40d0a66 0x49c018421d872e 0x3fc09480ef01ce 0x4a61db8410824f) (w 0xc410ec21d079d 0xf5c20f43938252 0x49e0938393072f 0x103409383510829))) (q (q (w 0xe341d841278832 0x49a1c9c42d08b2 0x6d2093c0ff033a 0x1a1418583110e72) (w 0x127c15181bf02d6 0x6fe0e082d5095a 0xb7416d83d30cd5 0x15e400e80a7051a)) (q (w 0x1a7c16680b503ce 0x5dc0b580d5036a 0xafc20c8685070a 0xcd41e183bf03c2) (w 0x6fc0e0808f0386 0x67407f8031024e 0x3bc0a641bf81fe 0x70c0e0c1e103be)))) (q (q (q (w 0x6740df812701fe 0x1a7416a412781fe 0x3fc093819702ce 0x1a74390814c82cf) (w 0x784077803105aa 0x49c0cb816703be 0x140c211403181fe 0xd2c20e41278836)) (q (w 0x59c16983b482cf 0x3fc368840d0982 0x130c1e741bf8062 0x13142a081a3085e) (w 0x68e0d1855885b7 0x189421c43b583be 0xb4c0d183cf0932 0xe5c21380ff0062))) (q (q (w 0xb4c20b80ff05b6 0x109c27d8031098a 0xcda0d1c419037e 0xb3417a82190052) (w 0x1274017852906fa 0xf0c1df82730482 0x68c014c335039a 0x702017c03101fe)) (q (w 0xbc27d81a3833a 0x51c06d402f81fe 0xa3c39f83b505ba 0xb4c1ff84230582) (w 0xc429f86d10386 0x1b4426080ff005e 0x1cf422f41bf81fe 0xf4c1e784610766))))) (q (q (q (q (w 0x10bc0e181bf08c6 0xbc01882d30da2 0x10340b3841901fe 0x29c0f3801c82cf) (w 0x5dc34f84a9059a 0xefc0ce81b5070a 0x164c19a82030e42 0x1b440e182d3011e)) (q (w 0x3fc01881670a7e 0xdf4337401d805e 0x740e181a2811f 0xffa00ec02f01fe) (w 0xa43a7402f8582 0x1b4416981cd0b0e 0x3fc018801d032e 0x22c25b800682cf))) (q (q (w 0x59c26c874302a6 0x3fc00e8197039a 0x59e07f86d10982 0x68e0da84b70169) (w 0x734014872109b2 0x117a014c1970a82 0xf1c1a580290e4a 0x13420680db02ce)) (q (w 0xc42a082d30da2 0xec07f801d032e 0x65c0e681e101de 0x7620c80ff003a) (w 0xe0c014c2b30781 0x113201dc1d10063 0xfba026c3fb01c2 0xe3423f40e181c2)))) (q (q (q (w 0x1d1c35640ff886e 0xf7a0b3c2d3005e 0x78420f80eb0a26 0x105c14881990d8a) (w 0x65e16981cf07de 0xb4c0e781910b09 0x6fc2ce8420837f 0x48c00e81970846)) (q (w 0x354195419785ae 0x65e0e78197037f 0x14620e0c1cd0061 0x7420b83ef005e) (w 0xb5c0cb82d30246 0xfbc06c83fe805f 0x740cb802f0407 0x3da017c2d70246))) (q (q (w 0x65e0f081df028e 0x48c00e8167005d 0x48c00e820305ae 0x66401d416785ae) (w 0x1c1a01dc2d305ae 0x7401d837f0e46 0xbc16982d70246 0x73c0df8167039e)) (q (w 0x1162017c41302ce 0x195a01dc3f5052a 0x15b41e083bf052e 0xecc32741678706) (w 0x108c14a85368433 0xfba120c3ef0332 0xa5e16b801d0c52 0xa5c21181670061)))))) (q (q (q (q (q (w 0x65c0f0841f047a 0x9040e682d7003a 0x48c00e841507fe 0x48c00e820305ae) (w 0xa24180403185ae 0xdf40c0810b05ee 0xf042da835902d6 0xa541ee41678786)) (q (w 0xb7c01d823b07d6 0x4741b9424185ba 0x59c1be8587079e 0x90415f83c10b6a) (w 0x48c00e814d0da2 0x77c0f080eb05ae 0x59e0188191039e 0x1b442dd82bf0481))) (q (q (w 0x1ccc39684530b6a 0x59c1a783510dbe 0x73c16b8123003a 0xc40e781bf0062) (w 0x59e0ca86168063 0xbe01780310825 0xf8a018c22103e9 0xb7416f803b0472)) (q (w 0x37c1f741bf85ae 0x36420140df87be 0x364204428987ea 0x179c22640d987f6) (w 0xb6e0e78608852f 0x11ca180c00b0a15 0x1442195c3870712 0x21c28e43378022)))) (q (q (q (w 0xe5e1c8841686b3 0x25a1dac1d3005d 0x1ac2bc40978766 0xda61d783688767) (w 0xda2154c31d0551 0x534334431d8732 0xe442104369839a 0x115a1e3c4170723)) (q (w 0x4fe09f8471069a 0x1ac04943dd879e 0xf8e33f841c80d7 0xfae23c834708e5) (w 0x1062213c6f708bd 0x1224232442d81b6 0xd261a48452886f 0x86221cc56f0831))) (q (q (w 0x3842094445815e 0x44c0e386a888bf 0x6d40af800688c3 0x118e0b0858082bf) (w 0x11ce03a80e50141 0x11e624b86a3027d 0x32a12ec25d06e1 0xd4c0ec448981ca)) (q (w 0xffa1a9c3cf05c2 0x57a24ec41301ba 0x1ba424e449f8392 0x1ce03985508953) (w 0x11ba256c16b0c65 0xd3422a43498692 0x10721a4c349068e 0x10fa1a3c41b068e))))) (q (q (q (q (w 0x86420a40fb81f6 0x2cc254434d883a 0x47c330443f893a 0x79c19c856488df) (w 0x4f609e85a88953 0x104212ec37b04b9 0xfa420b437b88ea 0x69e0dd81a687d3)) (q (w 0x2a223ac3e503b1 0x10d2054c0a302de 0xd0c23b416f871a 0x1b4c10c438d867e) (w 0x1cdc20a4219883a 0x11641c48452886b 0x906120841888a7 0x1bea06fc0df0831))) (q (q (w 0x5bc23d41cb8396 0x11ee113857682df 0x115226cc2270c99 0x102219fc33f071a) (w 0x11c21c6c477088a 0x15d420e44098712 0x115622f82dc888b 0xae227dc1a50e9d)) (q (w 0x37420042b98da6 0x12ea215c4bb0856 0x49607f8401024a 0x119c20286cb0ac1) (w 0x3fc2f384ba8803 0x144e24e84188a23 0x13ea28cc44f09f5 0xfd228ec44f099a)))) (q (q (q (w 0x120c0de82510172 0x113c22384590806 0x147420c8219059e 0xb3c0d284c5057e) (w 0xb3c28c40b98da6 0x1d5c01d4219899a 0xafc228848305ba 0x4442064403859e)) (q (w 0xc342e084c905da 0x12c42dc821703ee 0xafc35283cd083a 0xb3c22784030832) (w 0x100e204847e8223 0x2e410c811109ad 0x172a088c1a5098a 0x2240514219828a))) (q (q (w 0x113c21a440980ea 0xb3c20c4459859e 0x117c3ab84b08993 0x44608884590992) (w 0xb3222cc3350b95 0x1764178822b0ba2 0xac60f382b08a33 0x147620a8239083d)) (q (w 0xafc19a85430a01 0xf74298c2d70562 0x113c16b8519076e 0x179c238453385ae) (w 0x179c23f43898712 0x14cc22985310712 0xb5c22782bf0a32 0x5a405381be8713))))))))) (q (q (q (q (q (q (q (q (w 0xdbc0b28211050e 0x7dc1dc84250a46 0xafc2ec82f10b92 0xb240f682d7089e) (w 0x44426483890596 0xcd41be85be86df 0xedc16b844f07ba 0x444264838909ae)) (q (w 0x165c202436f86de 0x86619a821887bb 0xbc41dc850f0b8d 0x4fc09344258bb2) (w 0x6c10c842508a7 0x132422f8129003a 0x144c16582c903da 0x354167844f0bc2))) (q (q (w 0x4460d2811106de 0x8661eb83db0899 0xdbe14381650941 0xa2c134816d0cb1) (w 0xe94167850f05f2 0xbe625a836f06ee 0xbe41b7c2f30a1d 0xdba17cc377096a)) (q (w 0x12d417c85b9061e 0xbe60888377074a 0x146428283350555 0xb3c1bb84b50562) (w 0x4fc1db821c86df 0xc3c2fb84190432 0xbe41b785b90622 0x4441bb83a5059e)))) (q (q (q (w 0x69426282b88223 0x108c1e8841e843b 0x130c39984848573 0xb34378825c85f3) (w 0xc3e167814308f6 0x13041b7c4b109f5 0xb3c187840d0dbe 0xf46179852c861f)) (q (w 0x19f2187c30f0221 0x146419a8501039a 0xb3c1588111061e 0x130c19f836e861f) (w 0x10cc261848486df 0xb3c1b78519027e 0x902187c30f027f 0x78c06a80eb01ce))) (q (q (w 0x73c16782bf0286 0xdc2073c111061e 0x3c08440eb8772 0xc340fb828b060a) (w 0x1052084c5b907a2 0x39c0848259088a 0x694262830f057e 0x37a073c2cf0982)) (q (w 0x130c0df80d50dc2 0xb3c073836e8213 0x11442de846881cf 0x7de26182bf0212) (w 0xafc0fb81090975 0x73c39e82cf0a52 0x77c16d814c83ef 0x176417883b90a1e))))) (q (q (q (q (w 0x7dc20682f90866 0x7de0e7873d059e 0x39e088830f01ce 0x90620c84c10769) (w 0xa2e167846b081a 0xbe61db86d30351 0x130c20c8203037d 0xa2c3ab82bf059e)) (q (w 0x1062145c11101ce 0xf460e9830f805e 0x39c235840d059e 0x109616784c10222) (w 0x16c415f81090831 0xa2c0e782cf01ce 0x1032145c4250222 0x4440e9828b061e))) (q (q (w 0xb3c21284c301ce 0x114c17886a081cf 0x39a145c3b70986 0x129a073c1110dda) (w 0x137c22341118536 0xac428c84d88537 0x111c2b883f4861f 0xc2429781a887eb)) (q (w 0x119405781bd04b2 0x1124202846907ba 0x10da0d4c3b708da 0x153c07f43098ab6) (w 0xe240d440ff8906 0xafc05c8519061e 0x144c13782cd051a 0x106205cc0e705c6)))) (q (q (q (w 0x113c14682bf08aa 0x2e4165829905c6 0x44420040b981ce 0x1062088c0e7057e) (w 0xc3a088c111058e 0x1d820d4c4e90596 0x130c23683b70a32 0x11440d484690686)) (q (w 0xe260738111059e 0x11a41c483090b71 0xb3c23681a90986 0x4461db80e70222) (w 0x2e400e814309b5 0xb3411382b1056a 0x44416b80e704de 0x6a43ab836e8353))) (q (q (w 0x39c13782b1056a 0x37a0d4c11105ae 0xb7406a83098b86 0xb5c0e7828d057e) (w 0x44416b80e70982 0xb2c14c80b90352 0xf3a1b7c0e70352 0x130c19f83b701fe)) (q (w 0x42420640ff85ae 0xdbc26180ff005e 0x6a416581cf0532 0x74c073828d057e) (w 0x3fe08882d70172 0xad41878757027d 0x39c13782b1059a 0x42607f811105ae)))))) (q (q (q (q (q (w 0x7dc017828b0819 0x42416584e90986 0x39c08882d701fe 0x100205cc0b903a6) (w 0x96410e40ff853a 0xafc2b382f306da 0xb34115822706ee 0x39c05c829d04de)) (q (w 0xa6c11c804c8213 0x42410c82dd05b2 0x2e407f82a3051a 0xb72026c2bf01ce) (w 0x8e406c41098512 0x36608482dd05b2 0x3641eb838d08ad 0xafc07f804d0da2))) (q (q (w 0x39c05c82a3051a 0x39c05c829f0b72 0xcbc36984e2809b 0x8ac11181bb076e) (w 0xa7413782cd0cb2 0x13407380b906ee 0x39c05c829f0b72 0xfbc06b83fe809b)) (q (w 0x13420840b98826 0x35e2ee849a809b 0xfd206cc13708e9 0x6d201dc4510076) (w 0x41431b40e782b6 0x41c048850a81ff 0x180401586e88213 0x41418341118d52)))) (q (q (q (w 0x1ba406b413f83fa 0x88c25c40d78bba 0x9cc37141a98456 0x9a430141f784d2) (w 0x8662c1844a83fb 0x876113822b09c9 0x88e166815b04b9 0x108c111818b0439)) (q (w 0xb3c02685130826 0x11443988392843b 0x179c2334239867e 0x113c15f858308ee) (w 0x101c06e84668513 0x86422782890b06 0x10ac28840dd889e 0xb3c15f823901ba))) (q (q (w 0x146206ec40f043a 0x179c2364219859e 0x1c4c218421d8922 0xcd43af85008473) (w 0x6a411142898562 0x103410e841e8353 0xa2411c82bf0352 0x86402682bf082a)) (q (w 0xb3c28982cf01ba 0xafc14482968353 0x6a42898449088e 0xb3c06e8219009a) (w 0x11b4248846881bb 0x1acc186808e8353 0x72406b8105027e 0x1c142b983e6827f))))) (q (q (q (q (w 0x76436f81370272 0x85c154413987ca 0x170409c83c902de 0x6fc0d441398dbe) (w 0x18b421841398272 0x7401d81390876 0x113c0e4813f081a 0x4e617985da8077)) (q (w 0x37416385b90076 0x4e201dc2bf009a 0x38420c4139827e 0xec09c801d027f) (w 0x37402685b9058e 0x72408a86428077 0x36606c845882df 0x4fc06c81bf0831))) (q (q (w 0xafc01d816f003a 0x1342dc82c7089e 0x1b3201dc41301ba 0x88a06cc1c30afa) (w 0x70c0cb81dd08f6 0x78c0a1840a81bb 0x23c16781c301ba 0x376026803b0386)) (q (w 0x70c09fc19d0979 0x70c06e801d011e 0x376167804d0076 0x13406e81390b71) (w 0x13401d81c30816 0x4e60ad86cc81bb 0xecc100416f822a 0x36415a869f04c2)))) (q (q (q (w 0x56c0e1825d036a 0x5bc00e82cf0562 0xb3c026803b0432 0xc9415540d981ba) (w 0x31c0f0816f8bb6 0x3640ad81c30d9a 0xee026803b01ba 0xddc0fe81c70cb1)) (q (w 0x31e01d804d059e 0xcf206cc2810941 0xddc2f583a50622 0x9c4192866081bb) (w 0x16e4165870301ba 0xb2416386050392 0x13401d80c70596 0x180401586a88077))) (q (q (w 0xb341158728818f 0x1340fb82cf01bb 0x186c08f41978076 0x72408886a9018e) (w 0xec0268161032e 0xec0fb80dc823f 0x5bc35540dd859e 0x3740e481110d52)) (q (w 0xee01d811f009a 0x1360a986610301 0x129a06ec3e9081d 0x3da088c3a50622) (w 0x16e4069411f8d3a 0x4002809282df 0x6160a98184832f 0x9a0d4c19d03c9))))))) (q (q (q (q (q (q (w 0xa9c1754027800a 0x40424641bf81e2 0x1c54024800683bb 0xbe017844883cb) (w 0x14920fbc25b0739 0xaac1d441fd8706 0x85c34b42018706 0x86605e8422842f)) (q (w 0x7f210ec3d50845 0xcec1dd8223854a 0x8ae2528413043a 0x87427982e30401) (w 0x80611584a50826 0xf0c172865b094d 0x8e616784168457 0xa9411183b90221))) (q (q (w 0x874100822b0676 0xf6420f8413094a 0x8061e781118826 0x19841d4421d8d8e) (w 0xb4420a42238706 0xb9c17481fc8457 0xa92138c1cd0c16 0x1d4a144c3a90952)) (q (w 0x14d2145c1610d6a 0x45415640f381e6 0xa6e1248360852f 0x10e021801700c1) (w 0x188214ec00b0145 0x1c4131429f82da 0x56c0ba831e8547 0x88e08a8222854b)))) (q (q (q (w 0x8ce17e823306c5 0x15ea154c18b0a4d 0xaac33084e1066a 0xdc404a8662856b) (w 0x56c33242d989fa 0xbf61e082e9812a 0x1082151c2690545 0x85e20a841d042e)) (q (w 0x15e00d805702dd 0x146a0b7c497079d 0x178c081862305e6 0xf3a187c113022a) (w 0xcc2188c111095e 0x1a2210dc21b022e 0x6c05540e581ca 0xa9e07884a7054e))) (q (q (w 0x13fa0bdc18902f5 0x62605080a5041e 0x15605380550149 0x18a107c3270469) (w 0xf8426d431f81de 0xcfe1eb8418864f 0x117c20c436d883e 0xe26346820086df)) (q (w 0xe443b3438d8722 0x35402d85e08727 0x74169809280b7 0x12dc1d98006874b) (w 0x70c0a9856b0302 0x125c1d843bb8322 0xcac17a832d06e6 0x5fc35d84bd0256))))) (q (q (q (q (w 0xdf4155865502d6 0xb4c01d432b877e 0x7341dd832a8077 0x22c04886ac8657) (w 0x97c0c180d507a6 0x6440bf84ad057e 0x141c024872e8123 0x3541e98091000e)) (q (w 0x97c34c86550282 0x73425e816b0886 0x6440bf84ad057e 0x5e41dc83f68123) (w 0x60407b806900ca 0x196003815506b2 0x152c24b823f06a9 0x79c19c8229044a))) (q (q (w 0x4040a0813707a6 0x1954048812d0206 0x7341998191097a 0x34408f41558656) (w 0x13ac10d82d5004a 0xdf40bb82f50662 0x27407b40258782 0x941dc8179018a)) (q (w 0x86c39740258302 0x55c25682f5057e 0xf4c0aa833d004a 0x4ac032810301aa) (w 0x5040488101097a 0x73412f81910caa 0x11e42d5409d8656 0x940ab82f508fa)))) (q (q (q (w 0x125c04783ac804b 0x2742208403004a 0x404081812b00ca 0x195425e81410122) (w 0x7341e9825f0322 0x9621183bb0656 0x92032c1570b99 0x604378816b0d22)) (q (w 0x1062048c1910832 0x27c0144025804a 0x940b38383050a 0x1954048819103b6) (w 0x1b44120402584be 0xb32014c025081a 0xf0416d83390702 0xe0c3848369077e))) (q (q (w 0x64401284c3039a 0xbec36440918052 0x304016409d832a 0x70c36685d7095a) (w 0x97c17385b4805b 0xf44206409f8052 0x31611580250122 0x4e00980110a15)) (q (w 0xbf2006c00d0601 0x25417980070212 0x1c6406381710a56 0x3461878180818f) (w 0x1c643548591018e 0x442063c4c5038e 0xec28b40918122 0x47e0c983588213)))))) (q (q (q (q (q (w 0xe92017c091005d 0xb14153415585a2 0x60e1ed835282ef 0x6460e9811103ad) (w 0xb620ebc1950be1 0x13c420742258386 0x8fe1be83708453 0xda412f80530d25)) (q (w 0x96012840d076a 0xdea014c0290986 0x50c206811d007a 0x27c20e8655026e) (w 0xa416b8693018a 0x4dc0ed84f6807b 0x8f411784b30caa 0xae417380c5083e))) (q (q (w 0x1312014c029007a 0x187201ec0c702c2 0xa412f4053839a 0x27e0a085088053) (w 0x242063c10f0aa5 0xa2422d409181ea 0xcdc0ab830705ee 0x1a4434186bb0106)) (q (w 0x75c146809106d2 0x31411783830c2e 0x9e41eb80290332 0x107c19f823904be) (w 0x31613880288123 0x9606280910049 0x24620d8395082d 0x9601486d10049)))) (q (q (q (w 0x106426085390845 0x10642f387450053 0x10641ff82c1082a 0xb4c1f784190406) (w 0xb4c26640c5859e 0x2dc01080d2823b 0x49424140218176 0x4960e480d6816f)) (q (w 0x66606a80cf0a25 0x108c1f783a1083d 0x75e20c841b081e 0x11ca0edc56308d1) (w 0xa64204422f8112 0x12b406c81fc8473 0xec27a40d98076 0x2540d1423d86fa))) (q (q (w 0x5b40b9854c812b 0xec25683c106e2 0x29a12fc37d0483 0x18d2053c281050e) (w 0x5cc1e042718076 0x16b401d8271014e 0x97c02c837d0076 0x16407c824080b3)) (q (w 0x1661be823d059e 0x56c0b8816d0129 0xb3c07c825e812b 0x2dc1e740f9847a) (w 0x1c08b83bd0916 0x6c00b813103da 0xa1c13080a700aa 0xdc40b681730502))))) (q (q (q (q (w 0x12b41e080d904ba 0x44408e803b05a6 0xb3c00e823d0a26 0x3141be80f900b2) (w 0x8601080cc80ab 0x15601d86f500a9 0x60402cc1710b59 0x1540ab803b050e)) (q (w 0xee02a8157047e 0x10b202ac1e50269 0x152053c0df0a52 0x40c0438651022e) (w 0x1a05bc6530d76 0x3160c9811f091e 0xc5a06cc4dd04c5 0x83419a829f0ad2))) (q (q (w 0x15740fe829f0916 0x63c21140f98df2 0x6f417c411d87de 0x72405c411f87fe) (w 0x6dc24541818386 0x12ac1e741e58302 0x184023843483fb 0x191c051836b07c2)) (q (w 0x1d41d98125093e 0x6dc2ee80030162 0x133c1e740a38392 0x140af836b05a2) (w 0x2e406b80b10222 0x57e00180d50dc2 0x168c20a810f012d 0x107425f82ef05a2)))) (q (q (q (w 0xdba04bc2f30836 0x25c093423d83c6 0x1b84088836f03ca 0x25e1a3818101aa) (w 0x1344003815f0479 0x25c07f80d70e32 0x1c6204bc18101aa 0x604001815f01ae)) (q (w 0x35e04b814106de 0xcc0d881690195 0x1c6a059c0b30226 0x131c0a9815b06d6) (w 0x25c0a08111028a 0xdac30d83c681ff 0x57e2458127879e 0x12ac257819501a1))) (q (q (w 0x57c167822b0b06 0x2cc00380ff0366 0x131c088836f01ae 0x107404b81450282) (w 0x5ea04bc18101aa 0x1a9c207836b01fa 0x104c0a7815302b6 0x50405881b3000e)) (q (w 0x124c0db863b0bbe 0xfbc0d28123012e 0x1b8405c40978302 0x25e06a8181012e) (w 0x7f2059c1410ced 0x122c16784d1018a 0x6dc26780b30222 0x2cc28982d1038e)))))))) (q (q (q (q (q (q (q (w 0x5da05cc0d5012e 0x198415685f302d2 0x69409184930366 0x23c1e3858281a3) (w 0x44416780d1083a 0xb4420a81450166 0x2cc28980b9038e 0x49a05cc0d5012e)) (q (w 0x346088817906fa 0x44406881930745 0x35e2458709098e 0x1c06b81530745) (w 0x177408880b10916 0x71438484c700f6 0x108438c851e81af 0x1c2421180d701ce))) (q (q (w 0x35e0e28111098e 0x1c050800f0d4d 0x48c249806f0cc2 0x51402b80d7034a) (w 0x1ec0e285dd0166 0x122c068875480af 0x1ec0b581710d86 0x19bc05981b7098e)) (q (w 0x1b6404c40d1836e 0x39438780430146 0x16e4193824f0036 0x1ec05981110592) (w 0x1c12780428147 0x28c2cf8647070a 0x177403d805701a2 0x35404b80b9038a)))) (q (q (q (w 0x25e2cb841080af 0x6ca051c1d30719 0x71c0ad808f0ec6 0x5a403b81a2811f) (w 0x3ac19740b38156 0x53c10a8421021e 0x96412d834d0356 0x2bc0de811f0576)) (q (w 0x104420981290b2e 0x68a057c2bf07fe 0x5cc05940b98766 0x59405c40ab8156) (w 0x2bc05580a902da 0xb1c16782d1082e 0x2ba055c2e305ce 0xb3c20b82c705a2))) (q (q (w 0x59404c81888167 0x71c0d1816902a6 0xb141738019000a 0x2cc25382c7059e) (w 0x17f425940b98156 0x160c210841d0e6a 0x13840b882a306e2 0x444161868702b2)) (q (w 0xb3c20b82110166 0x2e400382d1082a 0x34605584a70032 0x71c03b83b30311) (w 0xb1405c800701a2 0x129c00c80b305ce 0x25a00cc0f30156 0x1a6c1b8822504b2))))) (q (q (q (q (w 0x5940b884230526 0xfbc0e681e1033e 0x37420b82bf07fe 0xb9c1638019004a) (w 0x12cc0514019859e 0x23e1be808e80ef 0xd5c1be8163094d 0x104a04bc2e505a2)) (q (w 0x64168841700ee 0xb3c0e38097011e 0x105c267838c80ef 0x1dc00c82cf05a2) (w 0x1dc1be82e880ef 0x105a03bc2cf038e 0xb1c00c8077015e 0x1c2a00cc2cf05a2))) (q (q (w 0xd2203bc175013a 0x9340df408f8b6a 0x12bc03b86f8812f 0x16d426740778956) (w 0x64168809d8966 0xf1c03b80908147 0x1dc094820080ef 0x1de05182cf0032)) (q (w 0x105c09482d1042d 0x31c15e4091859e 0xb3c20b825b035a 0xbb418e40a382a2) (w 0x105c09480910146 0x103c2088421059e 0x1dc20886d3004a 0x1de03b801900a6)))) (q (q (q (w 0x94088809d079d 0xb443468391081e 0x24616784170032 0x24204ec0250401) (w 0x24600c80770dea 0x28e03b80190de9 0x12cc2678375073d 0x4441c483ef0846)) (q (w 0x2441cc801905a2 0x24605182cf082e 0x2440e780ed0b35 0x17e41c180770032) (w 0x25a048c0770032 0x640698545006a 0xe1403b809101d2 0x640e8807b0782))) (q (q (w 0x17d203bc0770122 0xd8a048c0770032 0x7b4103830d0256 0x6cc17b83850496) (w 0x12b40e385b50782 0x641688611011e 0x8ac1a8840d00ee 0xe4a047c2d10966)) (q (w 0xb3c04884170572 0x5c425e4097811e 0x6425640a38b22 0xf0404b80770146) (w 0x120434682010032 0x28e04782cf0122 0x1dc05181c30401 0x23c16784810d1a)))))) (q (q (q (q (q (w 0x164c10040a38122 0x120404780970146 0x1dc00c82cf0d1a 0x71c03b408f8122) (w 0x6600c808f0c3a 0x1de211829307dd 0x46a047c19b0b15 0xa3c13e40918592)) (q (w 0x28e00c82d4812f 0x1b92055c03b0d19 0x5c1f840af8336 0x2e601284128167) (w 0x5fc063c2b30959 0x34e012836e81a3 0xbe01282d1005d 0x3ea06bc04b03b9))) (q (q (w 0x9b404a870b03d6 0x1974168826304d2 0x9435581610dc6 0x25635581710202) (w 0x40f3820b0061 0x39e012821c8063 0x1032074c0250bc1 0xf434640e781ce)) (q (w 0x1172073c0e7007b 0x41c33d80e708c6 0x400181850202 0x39c00786ae81cf) (w 0xbdc23786aa81cf 0x1c72075c0010c1a 0x44420680eb092a 0x3b6073803d004a)))) (q (q (q (w 0x2741f58615084d 0xdfc24a803d0d56 0x9408885a90106 0x4040998185026e) (w 0x25417b409d83aa 0x3b4025809d0c1a 0x3a400180b901ce 0x185420b409585a2)) (q (w 0x7ec32f8421013b 0x35c00e837f020e 0x15aa073c2d1012a 0x20c07340ed82a6) (w 0x4f2073c107030a 0x183c07386b90616 0x2e40128111020e 0xb4404a80d701d2))) (q (q (w 0x3a60ca80ec81cf 0x1b8c1af80d90469 0x198436d83250652 0x58400985810292) (w 0x35c012800d0d56 0x36600182d1012a 0x44434686dd0835 0x7d2076c495004a)) (q (w 0xc5426982430646 0x3640a485810632 0x3a4076800d02c2 0x25406b840d01ce) (w 0x7d2006c003004a 0xc5433082430652 0x52a04ac2f30632 0xd7405a80bf0186))))) (q (q (q (q (w 0xca4191850d0d52 0xc0008025046a 0x76a009c013008a 0x4c11b824905c2) (w 0x34c1bf82f3012a 0xb4400e81870b02 0x9408886ab02c2 0x3402280030172)) (q (w 0x3b42064013881a 0x92410f40138026 0x25600680130c1e 0xca40a9866102fd) (w 0x183404a823501d6 0x114009810703f6 0xc418d4013801a 0x183c24a816e8063))) (q (q (w 0x1a9c320803d0062 0x9408880130202 0x342006c00d008a 0x4040ca817f02d6) (w 0x4e00e8101015e 0xb44009816b018d 0x4e16981950ad6 0x32018c3b70879)) (q (w 0x36009812905a6 0xf6038806d0a29 0x11600281710515 0xddc211811d0a4d) (w 0x6ec206802f06de 0x145430081b9010e 0xb4401286e3008a 0xbe01e81610916)))) (q (q (q (w 0x464026846102a9 0x34245802f000e 0xc12006c1290d1a 0x22c2f4402f8422) (w 0x11601d8420807b 0xa6a026c5490039 0x60a043c147066a 0xb4339408b852a)) (q (w 0x1232016c1150cea 0x1aea04ac00f0016 0x9a41b840af82ae 0x197c21040b584e6) (w 0x30e07083f8817f 0xf5c1fe86d107f5 0x7c02e40c787a6 0x6bc1be8224803f))) (q (q (w 0x77c2d1803b09c2 0xdf4338403b8386 0x70c01d81430272 0xb4415882568077) (w 0x15409682ff046a 0xc8c05182f5022a 0x454060806f005a 0x13f433783390c76)) (q (w 0x50401d81c30d9e 0x5ba016c1430ce6 0x4ac00c83030986 0xab41c1848b05ee) (w 0xe440a1802d052e 0x7a016c4170076 0x8b407b869f048a 0x138402c80c10562))))))) (q (q (q (q (q (q (w 0x70c0ef819d03c6 0x45435881130556 0x70c01681df0cc2 0xaca00fc0a305a2) (w 0x1a2c0f0814d01ea 0x70c1c1801f02ca 0x19c040402d8da2 0x67c0bc403b84ea)) (q (w 0x6d437d80c10076 0x17d40e18383005a 0xdf40ad8224805b 0x166012840e8077) (w 0x1a6a02ec53b0959 0x3d41bf80dd0076 0x19e0128417005a 0x1084016837f0139))) (q (q (w 0x1742c8406f8076 0x2b4346852080bb 0xd5c15f816b036a 0xec210805d0b26) (w 0x1bc04283f9018e 0x7c0e1841706fe 0x6406a8059005a 0x1064243862e80b3)) (q (w 0xdfc03380d50846 0x16602c802d0032 0x105c26187230e69 0xad401d8421081a) (w 0x78401682ab003e 0xb600c81c300b2 0xb400f81c30099 0x10640f98438803f)))) (q (q (q (w 0x1b44260402d883e 0xd8201dc0190222 0xec1b6404d8c0e 0xdf4221403b8032) (w 0x1762f5861680b3 0x1c9a033c03b079d 0x64289406f8076 0x21606183f28103)) (q (w 0x2b606a81cb0405 0x30600e804705a9 0xe42059c0b30219 0x1652061c4950c7a) (w 0xec2c640c78076 0x34e0ab842081a3 0x108206bc15d0841 0xdf421040d986f2))) (q (q (w 0x39e1b8842081c3 0xbda074c2f10841 0xec0ec40eb86ce 0x3ce01d82e081db) (w 0x99207ac03b05b9 0xec16f40f786ce 0x3f61b382f481f7 0x167207fc53d0841)) (q (w 0x162421041018076 0x4362fb8420820f 0x1082088c6030841 0xec26a41138d7a) (w 0x4661b38480822b 0x108208dc36708b9 0xec281411f8a1e 0x4b601d8434824f))))) (q (q (q (q (w 0x18aa099c2a50841 0xec2cc41398076 0x50e1748420827b 0x16ba0a4c03b0d7d) (w 0x108201dc3670076 0xd9c34641098212 0x5361b387188297 0x1082092c1250841)) (q (w 0x1bd4210405380a6 0x3e607c8420829f 0x1082048c0910841 0x2d421040af815e) (w 0x54e30f8420816b 0x108202cc0590841 0x1942104155831a 0xf0419d861280cb))) (q (q (w 0xd2c20641578786 0x576160814882b7 0x2ee32580bb019d 0x422067c2bf01e9) (w 0x6ec0c8415f81d2 0x29e05385e082c3 0x11cc20b828d0e21 0xaac0a9822f0b8e)) (q (w 0x58e0e8801b01aa 0xcd417980c30259 0x8e420b82c902c6 0x3542f085b90036) (w 0x8d2061c2cb06de 0x19020b1c2050182 0x2cc0b4c01d0182 0x8840b182130e1e)))) (q (q (q (w 0xb241278005066a 0xb2c00d823900ea 0xaac2e940b38b72 0x2cc27c835d0bfe) (w 0x178412785b901aa 0x2ce1b780750592 0x16ec1c583350259 0x7442e780c30846)) (q (w 0x16e400d8239082e 0x354165836f0bc2 0x6740c440b38166 0x1d406580690187) (w 0x73c2e280df006e 0x1406a82cb0166 0x7b400d831e806f 0x11ea034c147049e))) (q (q (w 0x18540734075828e 0x19440448417051e 0x9a413980c30106 0x1064101806900f2) (w 0x10b403a80390432 0xc00280370a26 0x6a4101403781aa 0x35421681470832)) (q (w 0x73c18440398a26 0x802034c0d50072 0x122c2f0814502b6 0x41a03ac209083a) (w 0x106c1dc841503e2 0x1c141b286d505e6 0x83420b84af00ea 0x2f414682090542)))))) (q (q (q (q (q (w 0x93c16581ed06de 0x1d601c85e10592 0x10433c829d00a1 0x18c03080c90066) (w 0x1c8c25880668083 0x5c415583570916 0x10340e8870f0b8e 0x2f403a8041028a)) (q (w 0x17841b7824f0036 0xb2c0f6803701aa 0x1a201bc0390592 0xde01c80370a52) (w 0x10c02f8033000d 0x19a020c1450073 0x4c03b40438682 0x9f2028c0070dfe))) (q (q (w 0x24c0288013095e 0x105c12c8083032e 0x12bc04b405180da 0x151c20c84170846) (w 0x99c131826b00a2 0x1b412c808305a2 0x474045405185a6 0x3c417540618846)) (q (w 0x64c0574063848e 0x8d416884dc80d3 0x47c053802c80eb 0x141438a83130652) (w 0x88405f82d1003a 0x4027841700ea 0x2640058011001e 0x7a407b826700a2)))) (q (q (q (w 0x1b4131826b03d6 0x1de04b8422805b 0xc1403cc2f30265 0x74129863f06b6) (w 0x3c0008221046a 0xb44277800b0022 0x14404c804f005a 0x9ac0f580f70cc6)) (q (w 0x5a2005c06d04c6 0x1e431f402d801e 0x55403b40018002 0x1194021846880ef) (w 0x404a80770062 0x554217831b060a 0x2c031802d003a 0x198c13180f703d2))) (q (q (w 0x13c007801104ce 0x9640418099082e 0x6169805100da 0x1b02005c1150825) (w 0x3e206815b069e 0x8a408e803d016d 0x460c3839b0826 0x38a016c01f0251)) (q (w 0x6ec12a403180ae 0x62c07682a9026e 0xac0118488807b 0xae0e286e68047) (w 0xfba022c04505a9 0xe2c03340298052 0x15e08d806680a3 0x3f201dc03b082d))))) (q (q (q (w 0x45c10d80490996 0x40c02386408093 0x1b6259806680c7 0x3541b7809f01bd) (w 0x107a03bc09b05ae 0x37c20e8415010e 0xd440ad809b06de 0xb5c03b840d068a)) (q (w 0x117c06a803880ef 0xb5c2f08679093a 0x104c0c380ec8073 0x103a03cc137004a) (w 0x5ac085408383f2 0x20c03c83ab0752 0x7420983ef0052 0x14741ef8145028e))) (q (q (w 0x3d407d828d0476 0xb3c20c82d3082a 0x4740764029826e 0x4dc25686190d3a) (w 0xffc0e880250826 0xa415f84190582 0x7441e08171059e 0x106416083ff057e)) (q (w 0x12ca03cc2cf0052 0x19c041c4cf066a 0xc8401480ab03fe 0xb3c169804500f2) (w 0xa416083ff03a2 0x132014c2cf0832 0x1e6259808302c2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14161666199),(4,569517707961641409315949715604),(5,1116998272918454304),(6,13893034107),(7,11677876335),(8,71032915230472205553836089),(9,136903090692231),(12,225),(14,15033811097),(15,14362878139),(16,66497856892333821558685842),(17,56825823015510043947835531),(18,1581239),(19,96768768565387),(20,14429855776),(21,102814874550419),(22,14362878075),(23,1040442028130091145),(24,1008909132612771873),(27,132506185343009),(28,62871226962414773035868193),(29,117655932395630),(30,8892389055965251952672),(32,4888575750432803563758522981294222),(33,67078129066087),(34,15034073202),(36,8670902060383414083699),(38,132506990379184),(39,117659959230615),(40,67078330368087),(41,14765531250),(42,932341341542989970),(43,1035945570227609710),(44,131957100388466),(45,67706930240855147390500897),(46,136903627735224),(48,5030413952354148459550161504567321),(49,8892371088853662294161),(50,100615582826610),(51,8188248174),(52,1040432130981830770),(53,963868736749756550),(54,131955220758646),(55,1117021358502363246),(57,116010826260627),(58,72543408422209337580191886),(59,61029405171737),(60,7600851252930010284064),(64,12886179873),(65,15906488431),(66,1008911879848075288),(71,1121523313090437255),(72,117110606110834),(78,117655462412310),(81,1753294),(83,15033565217),(84,972865490711134344),(85,1761403),(86,1121502420288675873),(87,1040432681274695794),(90,121510330515570),(91,581901641567992283501677453446),(92,1499200),(93,66497856892333821558620298),(94,2040049),(96,1008923974544007311),(98,100617059246218),(99,67077927714871),(103,121502545149984),(104,67078330368055),(105,12282388594),(107,12013690994),(108,16712114290),(109,85771571437601),(110,117659959230487),(112,2007154),(114,65289410557456870878118033),(115,134154512908402),(116,129208120270962),(117,15705333875),(121,53332220182560),(122,53332488683552),(124,136903962615922),(126,15436898419),(127,136903292018802),(128,8121114734),(132,134155587002482),(134,136903694671986),(136,136903292051570),(137,16107061359),(140,136353804116083),(141,126458199466099),(146,842269348122902642),(147,67078330368103),(148,1523835),(151,1040432681274704047),(156,436896997979717657),(158,7919788142),(159,1085473625686270105),(161,9003006521148272238706),(164,544988887400505376),(165,1007731),(166,15704481907),(167,14765236338),(169,15839232114),(170,136903694426226),(171,132505916735676),(174,544988887064510493),(175,1099007517198622834),(179,16711876791),(180,8892339567503420366993),(190,69823804902845401987997718),(193,302093037066712476841127903264),(204,67707963330606158870315041),(211,851247403742150698),(224,9187487472684585386136),(235,9150666050929377591448),(251,517967289300508701),(255,15839232093),(263,71637525718743957326094478),(268,1974392),(273,1121525514328563887),(280,596758433196776899387612135456),(281,9150670541882943471783),(296,544988885588344857),(298,132506923270320),(315,73752592536779443454320793),(319,436896997308817433),(332,119311441690777),(333,1085497266461343889),(337,121510397894811),(344,123160135016604),(345,75264635291046463315312792),(347,63228093325386),(385,1117024664487215270),(392,1117010368217956462),(398,517967839056322615),(400,12214788211),(419,15705358447),(427,134156593750204),(439,123158188458017),(459,14362271859),(462,53331817357341),(482,74962293209700666021634215),(497,128655142740079),(498,1116992773347090489),(532,1085494518957596873),(543,7084391982655930638369),(581,1917051),(585,129204092354606),(588,136351656632407),(593,132506923581642),(597,14362787959),(599,16644751479),(601,16107815023),(611,16108044399),(612,1761376),(615,15705161839),(624,12550873242),(626,72846488431799445993488416),(627,16711876761),(630,1121515618388508818),(644,12953452704),(649,123158188490785),(660,12953297049),(666,12953321625),(683,1040455772629491847),(703,436896998114123801),(720,549504033309335631),(722,106115422748825),(729,436899747295928349),(730,16175161564),(731,16175161437),(732,14832697501),(746,1008925627905581208),(750,846779546028187787),(752,123158188392481),(758,1121523315976560841),(759,136903761952921),(761,16376365243),(765,16711909533),(780,16711909564),(792,100067437764751),(796,1085463728873414798),(804,549504033108009025),(812,1099001468609331356),(816,12550873258),(828,96217066512527),(842,1121530463808970936),(861,1040432681274720431),(885,129206509478058),(887,752167662586880050),(889,549505682912428097),(901,12685074598),(902,127005875363990),(911,1085484071852146845),(913,15905710127),(930,2039920),(931,16711016495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xe1c14681670845 0xb0403385b30642 0xa403c841907fe 0xb4c16780450156) (w 0x1864165805c810f 0xe1c211819503a2 0x1e404380670642 0xb3c02280ab0052)) (q (w 0xc84033405d85a6 0x21e022802500f3 0x21c26781cd04a9 0x104c012832100da) (w 0xb4c022805d00db 0x17601482cf0156 0x4ba036c06d0089 0xe1c20d8423032a))) (q (q (w 0x1034033838f0642 0x11420f84b30276 0x2ac014805d00da 0x133a02ec2d3059e) (w 0x103c0808219007a 0xf6022821900da 0x1361e2870b0099 0x11410c838700cd)) (q (w 0xb4c16780ab00ba 0x20c026840c80db 0x2f401e806d06a2 0x105405582cf00ba) (w 0x4fa014c02905a6 0x16e40ab403d839a 0x10fc0da404d83a2 0xc06a85a502b2)))) (q (q (q (w 0x16a001c4c90052 0xa6400a80350256 0x28405486610506 0x1c03d808d002e) (w 0x29c2d286790a26 0xb3c00e802901aa 0x169428940038006 0xa406a80030bba)) (q (w 0x36a001c2cf003a 0x78c00bc1410a52 0x31403c405d81aa 0x107c1a180ab008a) (w 0x17420a85e1028a 0xa416782d3003a 0xe3c2d0406d8992 0x31c20781030836))) (q (q (w 0x1b4011803f026a 0x144c03d80ab008a 0x17840a2841f0686 0x132400e805d082a) (w 0x8e01482cf05a6 0x3940b8827703d9 0x1b60388299014a 0xa2038c5a1083d)) (q (w 0x2ac03882cf006e 0x31419084c9082a 0xb3c1698045003a 0xd4044806c806f) (w 0xdc05d8021019a 0x144c00180d500f6 0x132400e805d0bc2 0x7b2001c029059e))))) (q (q (q (q (w 0x664113801b00fa 0x9c01c805b0196 0xc0028033007e 0x17428985e10046) (w 0x74264802901aa 0x7442894003859e 0x5c06a85088037 0x1324001801b003a)) (q (w 0x342001c029059e 0x103c21183ef00ee 0xc1b780ad004a 0xb3c05580290992) (w 0x5c40b280e68007 0x6e0898066802f 0xc27082a30221 0x8e00184168043))) (q (q (w 0x9e20c83ef0522 0xa600181190279 0x9a01ac4ab00cd 0x8dc27240278032) (w 0xc1a01bc139066a 0x7bc2db80eb07c6 0xe612d814904f6 0xd1c25183350461)) (q (w 0xc16a803901fa 0x63c20f80250826 0x941e5841300c2 0x8c00181190846) (w 0xe620c80270052 0x37401380030139 0x106201cc0030072 0xa6014803900ee)))) (q (q (q (w 0x11400680030621 0x5a006c0250052 0x3c057870d0002 0x5e0c78036801f) (w 0xc20b841f068e 0xf2c0c783cd0306 0x108c05c8027001e 0x10640148045001a)) (q (w 0x5f2006c02506de 0x33c0a7400f81d2 0x94201cc027006f 0x104401c83ff037a) (w 0x104a01cc0290846 0x9c07a82bf00a6 0xe601c803f8052 0x9fc0f7800f03ad))) (q (q (w 0x374211840f002e 0xf9400184170052 0x1264037400f801a 0x5c2458050802f) (w 0x3c0068003082e 0x54017871e802f 0x244025810503f6 0x561ff81c9024a)) (q (w 0x139400a87230819 0xb0407982370226 0x13c21180f5068e 0xc0148027008a) (w 0x3c00683e50072 0x3e20c803f002e 0x1264033802d06dd 0x1dc001800d082e)))))) (q (q (q (q (q (w 0xfbc00c8419001e 0x3e00182d4801b 0x6542ea807309d9 0x34001810d01fe) (w 0x1c3403586ba802b 0xa600180a2802f 0x5a016c7470819 0x103a009c013032a)) (q (w 0x106401680130afe 0xebc033841704b6 0xc1cb802905a2 0xc02b4013801a) (w 0x5c1a08744802f 0x3400983af0836 0x3e401082b28027 0x3406c80030252))) (q (q (w 0xc00a80348043 0x44c05e800c802b 0xb440108014805b 0x4c01680290026) (w 0xc0cf81c08027 0x17ec1f64015801a 0x3407a82bf0582 0x2141fc80270026)) (q (w 0x3600c80150026 0x4e0a580030075 0xc0c07580490189 0x56006810300c6) (w 0x17ea010c4e70019 0x16d420f40278b72 0x3d415f80110306 0xf341e5800d003a)))) (q (q (q (w 0xa3c00784130026 0x4620c8003082e 0x177400380b10055 0x10440ae83ff038a) (w 0x3ac2ab8003082e 0xe7402683fe800f 0x3ac2638429000e 0x3400e84230022)) (q (w 0x3c12d84190026 0x1042003c003082e 0x1bac2f740118446 0x7409184930022) (w 0x23c05b4011801a 0x1a014c00d0336 0x69c0ff40218042 0x3d43758339021e))) (q (q (w 0x544010828d0bde 0x740088029081e 0x106400983cb001a 0x131a008c007001e) (w 0x4c0038011017a 0xbb42f68026800f 0x18e4119820e8023 0x51412481690536)) (q (w 0x3400e80470006 0xbb437783028043 0x103c0a88021063a 0xc42088423002a) (w 0x1784006801d0826 0xc0038417001e 0xc18e8416802b 0x540088029081e))))) (q (q (q (q (w 0xc42088513001e 0x1c006801d0826 0x17c0198120801f 0x51412480470262) (w 0xc400784c7099e 0x35428985e10826 0x3400e8013000e 0x16d415f82b6800f)) (q (w 0x3f401184a3042a 0x10c20f400f800e 0x52c001811b0836 0x5a007c007001e) (w 0xd1c003800f029a 0x482003c00f000e 0x18e41248041000a 0x640034005801a))) (q (q (w 0x3e01e800c800f 0x46006803d0039 0x14a420881f707fd 0xc00384170832) (w 0xc003801f001a 0x1a400640078032 0x36434a4013800e 0x56003800d0342)) (q (w 0x34c00080e101cd 0x6006800700ca 0x3400e80210009 0x104c0de800a800b) (w 0x2c01b83fe8017 0x3400e80070026 0x104420c8423051e 0x49a00bc003082e)))) (q (q (q (w 0xd5c1a3401f8226 0xffc07086f303a2 0x106c00f80010016 0x104c0038045002e) (w 0x108c25781290822 0x1400d40018006 0x35404085e10182 0xc00684af0002)) (q (w 0x60948007008a 0xc00984ab0c91 0x44c09484190826 0x3400e8001002a) (w 0x86418b4005800e 0x3640d082af074e 0x1c1cd800d02aa 0x57a000c001000a))) (q (q (w 0x1c02c805301c2 0x4006801d001e 0x1543188074800b 0x2d413780d70012) (w 0x1964191832500fe 0x42407781df02a6 0x14d40e680e10562 0x1c001805900a6)) (q (w 0x6742948025003a 0x1c0228011001a 0x17ca000c001000a 0xc0e380e10286) (w 0xc8001000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h31 h45 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h136
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z1795 u97 97),Z3944,(R u65 Z24 65)⟩,⟨(R Z507 u66 66),(R u111 Z2197 111),Z4165,(R Z507 u66 66)⟩,⟨Z960,(R (R Z2641 u119 119) u123 123),Z960,Z960⟩,⟨(R (R Z1390 u95 95) u123 123),(R u126 Z3003 126),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1903 u97 97) u109 109),(R (R Z3978 u15 15) u79 79),(R u65 Z225 65)⟩,⟨Z612,Z2258,Z612,Z612⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2726 u181 181),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1436 90),(R Z3096 u188 188),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨Z330,Z2040,Z4061,Z330⟩,⟨Z701,(R u45 Z2333 45),Z701,Z701⟩,⟨Z1216,(R u63 Z2811 63),Z1216,Z1216⟩,⟨Z1529,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1529,Z1529⟩⟩,⟨⟨Z404,Z2106,Z4121,Z404⟩,⟨Z796,(R (R Z2460 u47 47) u176 176),Z796,Z796⟩,⟨Z1274,(R (R Z2909 u119 119) u128 128),Z1274,Z1274⟩,⟨(R (R Z1655 u95 95) u128 128),Z3900,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1836 98),Z3957,(R u65 Z118 65)⟩,⟨Z542,(R u111 Z2214 111),Z542,Z542⟩,⟨(R (R Z964 u81 81) u84 84),Z2652,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1400,(R u63 Z3023 63),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1943 98),Z4030,(R u65 Z232 65)⟩,⟨Z616,Z2265,Z616,Z616⟩,⟨(R (R Z1154 u31 31) u151 151),Z2745,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R Z3120 u123 123) u128 128),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z342,Z2047,Z4070,Z342⟩,⟨Z715,(R u126 Z2374 126),Z715,Z715⟩,⟨(R (R Z1229 u84 84) u86 86),(R u63 Z2820 63),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u126 Z1536 126),(R u63 Z3237 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2148 98),Z4137,(R u65 Z443 65)⟩,⟨Z816,(R u111 Z2468 111),Z816,Z816⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2938 u185 185),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u98 Z1736 98),Z3914,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1841 98),(R (R Z3965 u15 15) u79 79),(R u65 Z129 65)⟩,⟨Z558,Z2230,Z558,Z558⟩,⟨Z1038,Z2690,Z1038,Z1038⟩,⟨(R u90 Z1421 90),(R u63 Z3030 63),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨Z244,(R u111 Z1986 111),Z4041,Z244⟩,⟨Z650,Z2270,Z650,Z650⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1494 u95 95),(R u63 Z3137 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z352 u79 79),Z2054,Z4105,(R Z352 u79 79)⟩,⟨Z722,(R u127 (R u111 Z2416 111) 127),Z722,Z722⟩,⟨Z1248,(R u63 Z2826 63),Z1248,Z1248⟩,⟨(R u126 (R u90 Z1545 90) 126),(R u63 Z3269 63),(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2157 98),Z4154,(R u65 Z450 65)⟩,⟨Z821,Z2525,Z821,Z821⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2961 u123 123) u125 125),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1763,Z3923,Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z176,Z1881,(R (R Z3972 u15 15) u79 79),Z176⟩,⟨(R Z564 u79 79),Z2253,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1069,(R (R Z2697 u84 84) u114 114),Z1069,Z1069⟩,⟨Z1427,(R u63 Z3037 63),Z1427,Z1427⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z2019,Z4047,(R (R Z298 u66 66) u86 86)⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R u45 Z2299 45) u47 47) u173 173),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1190,(R u126 Z2787 126),Z1190,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),(R u126 Z3220 126),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z396,Z2064,Z4112,Z396⟩,⟨Z790,(R (R Z2456 u47 47) u176 176),Z790,Z790⟩,⟨(R u90 Z1267 90),Z2898,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z1631 u31 31) u160 160),(R u63 Z3273 63),(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩,⟨⟨Z489,Z2170,Z4159,Z489⟩,⟨(R Z827 u79 79),Z2623,(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R u90 Z1337 90),(R u90 Z2995 90),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1789,Z3931,Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1796 u97 97),Z3949,(R u65 Z25 65)⟩,⟨Z512,(R u111 Z2201 111),Z512,Z512⟩,⟨Z961,(R (R Z2642 u119 119) u123 123),Z961,Z961⟩,⟨(R (R Z1392 u95 95) u123 123),(R u126 (R u90 Z3004 90) 126),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1936 98),(R (R Z3979 u15 15) u79 79),(R u65 Z226 65)⟩,⟨Z613,Z2259,Z613,Z613⟩,⟨Z1129,Z2732,Z1129,Z1129⟩,⟨Z1439,Z3111,Z1439,Z1439⟩⟩,⟨⟨Z332,Z2043,Z4062,Z332⟩,⟨Z705,(R u126 Z2367 126),Z705,Z705⟩,⟨Z1217,(R u63 Z2814 63),Z1217,Z1217⟩,⟨(R u126 Z1530 126),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨Z405,(R (R Z2112 u97 97) u109 109),Z4122,Z405⟩,⟨Z797,(R u111 Z2462 111),Z797,Z797⟩,⟨Z1280,(R (R Z2910 u119 119) u128 128),Z1280,Z1280⟩,⟨(R (R Z1656 u95 95) u128 128),Z3903,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1837 98),Z3959,(R u65 Z125 65)⟩,⟨Z546,(R Z2220 u123 123),Z546,Z546⟩,⟨(R (R Z966 u81 81) u84 84),Z2678,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1401,(R u63 Z3024 63),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1948 98),Z4035,(R u65 Z237 65)⟩,⟨Z617,Z2266,Z617,Z617⟩,⟨Z1156,(R (R Z2747 u119 119) u125 125),Z1156,Z1156⟩,⟨(R (R Z1471 u31 31) u157 157),(R (R Z3122 u123 123) u128 128),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨Z345,Z2051,Z4074,Z345⟩,⟨Z718,(R u126 Z2375 126),Z718,Z718⟩,⟨(R (R Z1230 u84 84) u86 86),(R u63 Z2821 63),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u90 Z1538 90),(R u63 Z3238 63),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2151 98),Z4138,(R u65 Z446 65)⟩,⟨Z817,(R Z2487 u128 128),Z817,Z817⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2947,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u98 Z1739 98),Z3916,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1850,(R (R Z3966 u15 15) u79 79),(R u65 Z130 65)⟩,⟨(R Z560 u79 79),Z2233,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1063,(R Z2694 u114 114),Z1063,Z1063⟩,⟨(R u90 Z1423 90),(R u63 Z3031 63),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨Z275,(R u111 Z1989 111),Z4044,Z275⟩,⟨Z652,Z2271,Z652,Z652⟩,⟨(R (R Z1180 u95 95) u119 119),Z2753,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 (R u45 Z3138 45) 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z353,Z2055,Z4108,Z353⟩,⟨Z723,(R u127 (R u111 Z2425 111) 127),Z723,Z723⟩,⟨(R u90 Z1262 90),Z2869,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z1606,(R u63 Z3270 63),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2160 98),Z4155,(R u65 Z452 65)⟩,⟨Z822,(R (R (R Z2537 u81 81) u97 97) u114 114),Z822,Z822⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2964 u123 123) u125 125),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z1778,Z3925,Z1778,Z1778⟩⟩⟩,⟨⟨⟨Z185,Z1894,(R (R Z3975 u15 15) u79 79),Z185⟩,⟨Z565,Z2254,Z565,Z565⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2699 u84 84) u114 114),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1430,Z3071,Z1430,Z1430⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z2020,Z4048,(R (R Z299 u66 66) u86 86)⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R u45 Z2300 45) u47 47) u173 173),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1191,(R u126 Z2793 126),Z1191,Z1191⟩,⟨Z1500,(R u126 Z3223 126),Z1500,Z1500⟩⟩,⟨⟨Z400,(R u45 Z2076 45),Z4115,Z400⟩,⟨Z792,(R (R Z2457 u47 47) u176 176),Z792,Z792⟩,⟨(R u90 Z1268 90),Z2904,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1646,(R u63 Z3274 63),Z1646,Z1646⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z2191 u47 47) u171 171),Z4160,(R u90 Z497 90)⟩,⟨(R Z828 u79 79),Z2624,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨(R (R Z1363 u31 31) u155 155),(R u126 Z2997 126),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨Z1791,Z3936,Z1791,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1827 98),Z3952,(R u65 Z28 65)⟩,⟨Z522,(R u111 Z2203 111),Z522,Z522⟩,⟨Z962,(R (R Z2645 u119 119) u123 123),Z962,Z962⟩,⟨(R (R Z1393 u95 95) u123 123),(R u126 (R u90 Z3010 90) 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1937 98),Z4019,(R u65 Z227 65)⟩,⟨Z614,Z2261,Z614,Z614⟩,⟨(R (R Z1151 u31 31) u151 151),Z2733,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1447,(R (R Z3118 u123 123) u128 128),Z1447,Z1447⟩⟩,⟨⟨Z333,Z2045,Z4063,Z333⟩,⟨Z710,(R u126 Z2369 126),Z710,Z710⟩,⟨Z1218,(R u63 Z2815 63),Z1218,Z1218⟩,⟨(R u90 Z1532 90),(R (R u126 Z3229 126) u128 128),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2116 u97 97) u109 109),Z4135,(R u65 Z434 65)⟩,⟨Z814,(R u111 Z2463 111),Z814,Z814⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2911 u128 128),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3906,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1839 98),(R (R Z3963 u15 15) u79 79),(R u65 Z126 65)⟩,⟨Z547,Z2223,Z547,Z547⟩,⟨(R (R Z967 u81 81) u84 84),Z2679,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1404,(R u63 Z3025 63),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1950 98),Z4038,(R u65 Z238 65)⟩,⟨Z618,Z2267,Z618,Z618⟩,⟨Z1161,(R (R Z2748 u119 119) u125 125),Z1161,Z1161⟩,⟨(R (R Z1473 u31 31) u157 157),(R u63 Z3135 63),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨(R Z350 u79 79),Z2052,Z4075,(R Z350 u79 79)⟩,⟨Z720,(R Z2377 u109 109),Z720,Z720⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z2823 63),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u126 (R u90 Z1539 90) 126),(R u63 Z3241 63),(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2152 98),Z4139,(R u65 Z447 65)⟩,⟨Z819,Z2488,Z819,Z819⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2959 u123 123) u125 125),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3918,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z139,Z1852,(R (R Z3969 u15 15) u79 79),Z139⟩,⟨(R Z561 u79 79),Z2242,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1064,(R (R Z2695 u84 84) u114 114),Z1064,Z1064⟩,⟨(R u90 Z1424 90),(R u63 Z3035 63),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨Z288,(R Z2007 u119 119),Z4045,Z288⟩,⟨(R (R Z666 u79 79) u109 109),Z2275,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2781 126),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3139 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z384,Z2056,Z4109,Z384⟩,⟨Z777,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z777,Z777⟩,⟨(R u90 Z1264 90),(R Z2883 u184 184),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z1629 u31 31) u160 160),(R u63 Z3271 63),(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩,⟨⟨Z486,(R u98 Z2161 98),Z4156,Z486⟩,⟨Z823,(R (R (R Z2538 u81 81) u97 97) u114 114),Z823,Z823⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2965,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1779,Z3928,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1899 u97 97) u109 109),(R (R Z3976 u15 15) u79 79),(R (R Z190 u66 66) u84 84)⟩,⟨Z592,Z2255,Z592,Z592⟩,⟨(R (R Z1071 u81 81) u86 86),Z2700,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u90 Z1432 90),(R Z3092 u188 188),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z310,Z2021,Z4056,Z310⟩,⟨Z671,(R (R (R u45 Z2302 45) u47 47) u173 173),Z671,Z671⟩,⟨Z1192,(R (R Z2802 u86 86) u114 114),Z1192,Z1192⟩,⟨Z1503,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1503,Z1503⟩⟩,⟨⟨Z402,Z2093,Z4118,Z402⟩,⟨Z793,(R (R Z2458 u47 47) u176 176),Z793,Z793⟩,⟨(R u90 Z1271 90),(R (R Z2906 u119 119) u128 128),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z1649,Z3895,Z1649,Z1649⟩⟩,⟨⟨Z498,(R (R Z2193 u47 47) u171 171),Z4162,Z498⟩,⟨Z917,Z2630,Z917,Z917⟩,⟨(R (R Z1366 u31 31) u155 155),(R u126 (R u90 Z2998 90) 126),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨Z1792,Z3938,Z1792,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1828 98),Z3956,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z541,(R u111 Z2209 111),Z541,Z541⟩,⟨Z963,(R (R Z2646 u119 119) u123 123),Z963,Z963⟩,⟨Z1394,(R u63 Z3019 63),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1942 98),Z4029,(R u65 Z231 65)⟩,⟨Z615,Z2262,Z615,Z615⟩,⟨(R (R Z1153 u31 31) u151 151),Z2736,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R (R Z1469 u31 31) u157 157),(R (R Z3119 u123 123) u128 128),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨Z336,Z2046,Z4067,Z336⟩,⟨Z713,(R u126 Z2371 126),Z713,Z713⟩,⟨Z1228,(R u63 Z2817 63),Z1228,Z1228⟩,⟨(R u126 (R u90 Z1533 90) 126),(R u63 Z3234 63),(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2145 98),Z4136,(R u65 Z437 65)⟩,⟨Z815,(R u111 Z2465 111),Z815,Z815⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2912,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u98 Z1735 98),Z3913,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1840 98),(R (R Z3964 u15 15) u79 79),(R u65 Z128 65)⟩,⟨Z548,Z2229,Z548,Z548⟩,⟨Z1023,Z2681,Z1023,Z1023⟩,⟨Z1413,(R u63 Z3029 63),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z239 65),Z1958,Z4039,(R u65 Z239 65)⟩,⟨(R u45 Z628 45),Z2269,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1490,(R u63 (R u45 Z3136 45) 63),Z1490,Z1490⟩⟩,⟨⟨(R Z351 u79 79),Z2053,Z4077,(R Z351 u79 79)⟩,⟨Z721,(R u127 (R u111 Z2414 111) 127),Z721,Z721⟩,⟨Z1235,(R u63 Z2824 63),Z1235,Z1235⟩,⟨(R u126 Z1542 126),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2154 98),Z4153,(R u65 Z449 65)⟩,⟨Z820,Z2499,Z820,Z820⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2960 u123 123) u125 125),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z1746,(R (R Z3919 u15 15) u79 79),Z1746,Z1746⟩⟩⟩,⟨⟨⟨Z172,(R u45 Z1866 45),(R (R Z3970 u15 15) u79 79),Z172⟩,⟨(R Z563 u79 79),Z2252,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1065,(R (R Z2696 u84 84) u114 114),Z1065,Z1065⟩,⟨Z1426,(R u63 Z3036 63),Z1426,Z1426⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2011,Z4046,(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R u45 Z2297 45) u47 47) u173 173),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z1182,Z2782,Z1182,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 (R u45 Z3140 45) 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z391,Z2063,Z4110,Z391⟩,⟨Z789,Z2435,Z789,Z789⟩,⟨(R u90 Z1265 90),Z2897,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z1630 u31 31) u160 160),(R u63 Z3272 63),(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩,⟨⟨(R u90 Z488 90),Z2166,Z4158,(R u90 Z488 90)⟩,⟨(R Z825 u79 79),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u126 Z2992 126),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z1780,Z3929,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1900 u97 97) u109 109),(R (R Z3977 u15 15) u79 79),(R (R Z191 u66 66) u84 84)⟩,⟨Z598,Z2257,Z598,Z598⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2721 u181 181),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u90 Z1433 90),(R Z3094 u188 188),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨Z329,Z2031,Z4060,Z329⟩,⟨Z700,Z2329,Z700,Z700⟩,⟨Z1202,(R u63 Z2808 63),Z1202,Z1202⟩,⟨(R u90 Z1527 90),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z403,Z2100,Z4119,Z403⟩,⟨Z795,(R (R Z2459 u47 47) u176 176),Z795,Z795⟩,⟨Z1273,(R (R Z2907 u119 119) u128 128),Z1273,Z1273⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3897 u15 15) u79 79),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z2195 u47 47) u171 171),Z4163,(R u90 Z501 90)⟩,⟨Z935,Z2636,Z935,Z935⟩,⟨(R (R Z1389 u95 95) u123 123),(R u90 Z3001 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1794 u97 97),(R (R Z3940 u15 15) u79 79),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
