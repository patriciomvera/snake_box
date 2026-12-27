import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677319203) (lf 90119) (lf 90119)) (lf 352291) (lf 13490512009) (lf 16712114357)) (node (node (lf 774704907479523466) (lf 15033172035) (lf 774704907479523466) (lf 774704907479523466)) (lf 58827831894059) (lf 123709085573325) (lf 3211559)) (node (lf 12013756563) (lf 1080961228892078224) (lf 53332555817045) (lf 3318163)) (node (lf 87421711769739) (lf 136901614182553) (lf 66527500754985) (lf 100065222246416))) (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 1876149) (lf 13826089098) (lf 1941725)) (node (node (lf 87420906365067) (lf 136353267253326) (lf 87420906365067) (lf 87420906365067)) (lf 90673421238059478307651596) (lf 8265082710607389065360) (lf 3408183)) (node (lf 17044108140551) (lf 7852171315) (lf 1008927826794610844) (lf 3211625)) (node (lf 10551960966121102983190) (lf 4094009373) (lf 59930565173291) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 11677769774) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 15906480269) (lf 3293443)) (node (node (lf 6420178585566483398790) (lf 15435874405) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899417102) (lf 2007253) (lf 3473729)) (node (lf 10671546515) (lf 31339772796967) (lf 123709823778976) (lf 3457393)) (node (lf 18144022437905) (lf 614467) (lf 1974385) (lf 10469269532))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (lf 7046897705) (lf 113813011087502) (lf 3490073)) (node (node (lf 7674638256168252833928) (lf 16643981418) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688721) (lf 15101239449) (lf 3490127)) (node (lf 1269787) (lf 3825655833) (lf 1892455) (lf 3187075)) (node (lf 88521357631633) (lf 13893181639) (lf 132506990543024) (lf 10603487262)))) (node (node (node (node (lf 9518817198302440800262) (lf 475171) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400995) (lf 1646729) (lf 1693423836756607080)) (node (node (lf 17043571204107) (lf 868419) (lf 17043571204107) (lf 17043571204107)) (lf 90068884478223274941366282) (lf 132505178595529) (lf 3391789)) (node (lf 15944596496403) (lf 63225878454323) (lf 51133398229021) (lf 3490145)) (node (lf 86871821664394) (lf 33539064422427) (lf 108807751456828358694338600) (lf 9664413712))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (lf 56628003282983) (lf 7315497035) (lf 25636634718)) (node (node (lf 96216999387271) (lf 15435874394) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 63228026183699) (lf 3277113)) (node (lf 30238650327047) (lf 7852236853) (lf 6376087631) (lf 3359083)) (node (lf 88521357615247) (lf 103915929829532) (lf 1630362445917274154) (lf 10201096216))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (lf 127005875298439) (lf 44535523139599) (lf 3482023)) (node (node (lf 1187857) (lf 16107044965) (lf 1187857) (lf 1187857)) (lf 97318524477583) (lf 1630359) (lf 3178821)) (node (lf 12282224791) (lf 1396146674501828630) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 53328528793617) (lf 1679561) (lf 62129454063665) (lf 10469457948))) (node (node (node (lf 13624500363) (lf 13825065018) (lf 13624500363) (lf 13624500363)) (lf 15637749927) (lf 53331750412361) (lf 3408159)) (node (lf 3422740499) (lf 7583703081) (lf 16711950489) (lf 3244369)) (node (lf 32437539397651) (lf 3825639449) (lf 1612345848116297766) (lf 3383707)) (node (lf 123705863954577) (lf 15503843527) (lf 64329148424243) (lf 10603675678)))) (node (node (node (node (lf 1204363) (lf 13825064995) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 58829979639883) (lf 16712114409)) (node (node (lf 43433863553039) (lf 13825163342) (lf 43433863553039) (lf 43433863553039)) (lf 95668988559498) (lf 132505178595473) (lf 3457327)) (node (lf 99516339658901) (lf 63225878437907) (lf 12839366271999003951132) (lf 3309923)) (node (lf 8117288054694580748428) (lf 1414163272303001626) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 56628003266567) (lf 14027432139) (lf 8657969249)) (node (node (lf 113811198713999) (lf 16643981402) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 14228807826) (lf 3473723)) (node (lf 10268893331) (lf 16443154611) (lf 70925010313297) (lf 3506539)) (node (lf 87971601793174) (lf 4094042145) (lf 62129722712109) (lf 10201374744))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 8486322024707295297670) (lf 12322848423588720590862) (lf 3162383)) (node (node (lf 97317584773263) (lf 16643981413) (lf 97317584773263) (lf 97317584773263)) (lf 96768768688270) (lf 1745049) (lf 3293509)) (node (lf 10330428900450345598996) (lf 828762948696850582) (lf 827491) (lf 3277173)) (node (lf 53328528777241) (lf 1876173) (lf 13577380161131920359472) (lf 123155772080156))) (node (node (node (lf 95117487743115) (lf 1876026) (lf 95117487743115) (lf 95117487743115)) (lf 12416524425) (lf 53331750412305) (lf 3522847)) (node (lf 5570453523) (lf 132503030849709) (lf 51133398278171) (lf 3342675)) (node (lf 50029859659795) (lf 8120639513) (lf 127558852821190) (lf 3506559)) (node (lf 123705863905425) (lf 1646665) (lf 1666395641519685682) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 99740291179273090748661770) (lf 136905574121656)) (node (node (lf 43432789794823) (lf 126457662455886) (lf 43432789794823) (lf 43432789794823)) (lf 7315234859) (lf 132506252353737) (lf 3162419)) (node (lf 954862087519273109) (lf 98968060313746) (lf 123709890863261) (lf 3424615)) (node (lf 8117414157133615890572) (lf 4094124085) (lf 136905372803241) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 11677491246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811120682653817520134) (lf 14832771277) (lf 3187075)) (node (node (lf 96217938911367) (lf 15033253984) (lf 96217938911367) (lf 96217938911367)) (lf 26941189349391) (lf 7852499029) (lf 3350935)) (node (lf 100615582834823) (lf 12685058197) (lf 106390194929471084095471648) (lf 3309933)) (node (lf 1318945) (lf 1441222253529727008) (lf 16175177901) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 12214640694) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 114363102478534) (lf 3211543)) (node (node (lf 7674566190327676371080) (lf 15435972710) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719405) (lf 2040009) (lf 3293515)) (node (lf 10268876937) (lf 100617260679318) (lf 1876195) (lf 3375481)) (node (lf 53328528744465) (lf 56630151028807) (lf 132506789224625) (lf 10469851164))) (node (node (node (lf 95118293082253) (lf 933946) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 62128917192777) (lf 3260709)) (node (lf 14161191059) (lf 132503030833297) (lf 12765570287955625000986) (lf 3473755)) (node (lf 50031738707987) (lf 101717107875993) (lf 66528037642343) (lf 86871082516496)) (node (lf 1008894837821472912) (lf 5436416009) (lf 66528306159669) (lf 10604068894))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (lf 417827) (lf 1712329) (lf 1117027413064843444)) (node (node (lf 918820095555379338) (lf 827459) (lf 918820095555379338) (lf 918820095555379338)) (lf 58827026554891) (lf 132505178595533) (lf 3162411)) (node (lf 14161240211) (lf 1466419) (lf 53332555817037) (lf 3375457)) (node (lf 86871888846994) (lf 1116994424494424216) (lf 66528037642313) (lf 9664151568))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 1679437) (lf 1941693)) (node (node (lf 96216999387275) (lf 15033172058) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 8855378520966094717072) (lf 3424567)) (node (lf 30238650343447) (lf 4094107701) (lf 6510338139) (lf 3260777)) (node (lf 10551960966121102983182) (lf 11658617006051033448476) (lf 58830516477995) (lf 95667712540696))) (node (node (node (lf 110511187435657) (lf 15369355310) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360903) (lf 8707854109071898132620) (lf 3326211)) (node (node (lf 7600770206283894702214) (lf 15436914790) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1360113478899384334) (lf 1745045) (lf 3506497)) (node (lf 12282159251) (lf 31339772796951) (lf 1859683) (lf 3482023)) (node (lf 2214846489) (lf 680003) (lf 62129722695761) (lf 10940022812))) (node (node (node (lf 13624270987) (lf 12214747190) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 1712209) (lf 3162395)) (node (node (lf 1204243) (lf 16107061360) (lf 1204243) (lf 1204243)) (lf 3288702993) (lf 16711852185) (lf 3539279)) (node (lf 17044376608779) (lf 8120639543) (lf 57731273482311) (lf 3219847)) (node (lf 123705863954589) (lf 127007486189767) (lf 132506722107568) (lf 10940039198)))) (node (node (node (node (lf 1138823) (lf 1335354) (lf 1138823) (lf 1138823)) (lf 1466531) (lf 1663051) (lf 13872528070710125199416)) (node (node (lf 17043571204103) (lf 16107044931) (lf 17043571204103) (lf 17043571204103)) (lf 96218878664843) (lf 114912858284177) (lf 3359023)) (node (lf 46731190542357) (lf 32439284424723) (lf 53332555767837) (lf 3514795)) (node (lf 1286173) (lf 32439015923739) (lf 108807751488355205353373736) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 56628540153895) (lf 6241787981) (lf 8658034801)) (node (node (lf 113809185431687) (lf 868442) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 12470404363979179180050) (lf 3359035)) (node (lf 10256632912558071889926) (lf 12416622771) (lf 6376087583) (lf 3391851)) (node (lf 88521357582479) (lf 4094107697) (lf 1630361895557480490) (lf 113259898847256))) (node (node (node (lf 1812062219) (lf 11677876270) (lf 1812062219) (lf 1812062219)) (lf 6715398561535624495238) (lf 44535523106831) (lf 3514795)) (node (node (lf 44533509398543) (lf 16108003440) (lf 44533509398543) (lf 44533509398543)) (lf 96218744414351) (lf 14094483606) (lf 3195205)) (node (lf 12282159239) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 6509830175) (lf 1745097) (lf 13577380161132188991568) (lf 10469531676))) (node (node (node (lf 7453250302387237781643) (lf 737338) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416589993) (lf 62127843434569) (lf 3440927)) (node (lf 5570224147) (lf 7583703057) (lf 16711753881) (lf 3162451)) (node (lf 50029725442059) (lf 8120639541) (lf 1612345848116068390) (lf 3408255)) (node (lf 88521223381137) (lf 13893165191) (lf 63228563054643) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 13825761358) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 50033081278475) (lf 136905641238713)) (node (node (lf 25840603750411) (lf 123159127523406) (lf 25840603750411) (lf 25840603750411)) (lf 1417261) (lf 132506252353741) (lf 3506479)) (node (lf 117108525703317) (lf 92484965266054652776169490) (lf 15101305045) (lf 3342691)) (node (lf 8117414157133615939732) (lf 1414163272302936090) (lf 136904835915977) (lf 9664544784))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 56628540137479) (lf 14832738507) (lf 1056881)) (node (node (lf 96217938911371) (lf 15033213024) (lf 96217938911371) (lf 96217938911371)) (lf 8707709976289488486540) (lf 1744981) (lf 3506491)) (node (lf 87421443301511) (lf 12685090997) (lf 53332555735073) (lf 3539307)) (node (lf 87971601793166) (lf 8657444897) (lf 13429720636300764741676) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 12322848423038629232654) (lf 3211535)) (node (node (lf 97317584773261) (lf 16644874360) (lf 97317584773261) (lf 97317584773261)) (lf 96768768655502) (lf 1843401) (lf 3342661)) (node (lf 10330428900450345598984) (lf 101167352135846) (lf 860261) (lf 3309941)) (node (lf 2214830097) (lf 1876181) (lf 132507057856721) (lf 10469810204))) (node (node (node (lf 112709673787531) (lf 15435874362) (lf 112709673787531) (lf 112709673787531)) (lf 15637881001) (lf 62127843434513) (lf 3178789)) (node (lf 10134659219) (lf 97318524493969) (lf 51133398212635) (lf 3359067)) (node (lf 32437673615371) (lf 94300641405253634983526424) (lf 127558852821158) (lf 3539327)) (node (lf 725166411895472272) (lf 5436416071) (lf 1666395090623021106) (lf 10604027934)))) (node (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (lf 1876137) (lf 99740291233316286277107722) (lf 2007277)) (node (node (lf 43433863667727) (lf 13825294414) (lf 43433863667727) (lf 43433863667727)) (lf 4094042157) (lf 123709085524113) (lf 3195187)) (node (lf 1237015) (lf 1482805) (lf 15101304989) (lf 3457383)) (node (lf 1302559) (lf 4094124077) (lf 8855486620552901755048) (lf 85772107743256))) (node (node (node (lf 13745036271623) (lf 113261375242286) (lf 13745036271623) (lf 13745036271623)) (lf 100617059377319) (lf 15906513101) (lf 3195139)) (node (node (lf 113810124955783) (lf 131956428636256) (lf 113810124955783) (lf 113810124955783)) (lf 26941189316623) (lf 6241820693) (lf 3375425)) (node (lf 10268893319) (lf 16443154581) (lf 12987084341976450596896) (lf 3342701)) (node (lf 18144022470681) (lf 1441222253529661472) (lf 132507057627309) (lf 10201481240))) (node (node (node (lf 11476770955) (lf 15369420854) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 936862535504150670) (lf 3277079)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719401) (lf 1646745) (lf 3359055)) (node (lf 12416458905) (lf 1515577) (lf 1908965) (lf 3424633)) (node (lf 6509830169) (lf 56630151012359) (lf 132506990739664) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 16643981370) (lf 112710479126669) (lf 112710479126669)) (lf 58827026571307) (lf 53331750363153) (lf 3309861)) (node (lf 10403111059) (lf 132503030800529) (lf 12765570287955624935450) (lf 3490139)) (node (lf 50031738707979) (lf 136901614297257) (lf 62129454243913) (lf 9663963152)) (node (lf 1008894837687255184) (lf 14027399367) (lf 13724904574675183108148) (lf 131951999451166))))) (node (node (node (node (node (lf 548871) (lf 12214255651) (lf 548871) (lf 548871)) (lf 811043) (lf 15638077641) (lf 2039929)) (node (node (lf 918828891648401546) (lf 1876035) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831861259) (lf 114912858316945) (lf 3244331)) (node (lf 14161436819) (lf 32439284441139) (lf 53332555816989) (lf 3440993)) (node (lf 86871888846986) (lf 33539064487979) (lf 66528037642281) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 868387) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 5436448843) (lf 134156258083004)) (node (node (lf 113809185431691) (lf 827482) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 1728595) (lf 3473719)) (node (lf 30238247673863) (lf 7852204085) (lf 6510338127) (lf 3309929)) (node (lf 10551960966121102950414) (lf 12685058205) (lf 1630362445917470794) (lf 100065759117336))) (node (node (node (lf 900812294115631238) (lf 126455514972206) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875364007) (lf 1695823) (lf 3350935)) (node (node (lf 7600842263877932630150) (lf 868453) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1360112928808026126) (lf 1728711) (lf 3522881)) (node (lf 100615985488007) (lf 31339772698647) (lf 63229100089443) (lf 3506545)) (node (lf 53328528793625) (lf 811075) (lf 62129722695729) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 12416524455) (lf 53331750412365) (lf 3375389)) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 7583703085) (lf 16711950537) (lf 3178833)) (node (lf 32437673631771) (lf 66524279136297) (lf 57731273252903) (lf 3416479)) (node (lf 88521357598865) (lf 113812943986823) (lf 1085497268139327664) (lf 95668115193886)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 50033081294923) (lf 1693423836756607032)) (node (node (lf 25840603766799) (lf 933955) (lf 25840603766799) (lf 25840603766799)) (lf 95669055742114) (lf 132506252353743) (lf 3408175)) (node (lf 86321931657363) (lf 63225878470707) (lf 53332555702301) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 11584825526706189451290) (lf 136905372803303) (lf 9664503824))) (node (node (node (lf 13355786375) (lf 933923) (lf 13355786375) (lf 13355786375)) (lf 30239724199943) (lf 7315529805) (lf 8658034785)) (node (node (lf 96217938927759) (lf 16107044954) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 12470512450370236071954) (lf 3391803)) (node (lf 87421443301523) (lf 12685058227) (lf 6375989279) (lf 3441003)) (node (lf 720663361889681550) (lf 4094107681) (lf 1941613) (lf 10201284632))) (node (node (node (lf 2885804043) (lf 136351119769646) (lf 2885804043) (lf 2885804043)) (lf 8486285992611741450374) (lf 12322848423588720623686) (lf 3547567)) (node (node (lf 44533509398541) (lf 933989) (lf 44533509398541) (lf 44533509398541)) (lf 792729753094504590) (lf 1843413) (lf 3227973)) (node (lf 6715326495144419672198) (lf 1396146124410372118) (lf 15302680738) (lf 3178869)) (node (lf 18143888220177) (lf 1876169) (lf 13577380161132188991536) (lf 113260167282716))) (node (node (node (lf 24740957921293) (lf 15033172026) (lf 24740957921293) (lf 24740957921293)) (lf 11879653513) (lf 44535523123217) (lf 3473695)) (node (lf 3422773267) (lf 91882494582086001678942224) (lf 1117015867118911640) (lf 3277139)) (node (lf 50031738724379) (lf 3825541145) (lf 1612345298024710182) (lf 3441023)) (node (lf 123705863938201) (lf 15503777927) (lf 1666395641519816786) (lf 113260301500446)))) (node (node (node (node (lf 1335443) (lf 737315) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 58829174300683) (lf 16712114361)) (node (node (lf 43432789794827) (lf 13825253454) (lf 43432789794827) (lf 43432789794827)) (lf 3288703019) (lf 123709085556881) (lf 3522863)) (node (lf 117110136348821) (lf 92487031301390908245950482) (lf 123709890928797) (lf 3359079)) (node (lf 8117414157133615939724) (lf 1414162721943142426) (lf 136904835915945) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (lf 88858040197222780681601030) (lf 15906480331) (lf 1056865)) (node (node (lf 113810124955787) (lf 15369764960) (lf 113810124955787) (lf 113810124955787)) (lf 1433647) (lf 6241820755) (lf 3522875)) (node (lf 100615985504407) (lf 12416622741) (lf 12987084341976450695248) (lf 3178861)) (node (lf 87971601760398) (lf 1441184869865881632) (lf 13429734148748914294828) (lf 126454038577176))) (node (node (node (lf 5033517067) (lf 12214550582) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 114912858300615) (lf 3244303)) (node (node (lf 114910844690577) (lf 15435907174) (lf 114910844690577) (lf 114910844690577)) (lf 96218677297294) (lf 2040033) (lf 3211591)) (node (lf 10268893333) (lf 101167352135830) (lf 893029) (lf 3342709)) (node (lf 6509830173) (lf 125358554317000) (lf 132507057856689) (lf 15369207836))) (node (node (node (lf 95118293049483) (lf 868410) (lf 95118293049483) (lf 95118293049483)) (lf 8560118009301034123400) (lf 62128917192781) (lf 3195173)) (node (lf 10403094675) (lf 132503030849705) (lf 50033349713947) (lf 3391835)) (node (lf 50029859659787) (lf 101717107974297) (lf 127008761233574) (lf 83572547584016)) (node (lf 1008894837821505688) (lf 7047028807) (lf 2007157) (lf 15369224222)))) (node (node (node (node (lf 1543626759) (lf 1876003) (lf 1543626759) (lf 1543626759)) (lf 1482925) (lf 113813212455051) (lf 2007261)) (node (node (lf 81605370651179753903570950) (lf 131955220676686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7315267629) (lf 132505178546321) (lf 3277107)) (node (lf 17044108140563) (lf 3825639475) (lf 14832803997) (lf 3506535)) (node (lf 18144022454287) (lf 4094124061) (lf 9150634525732254580904) (lf 86871619387416))) (node (node (node (lf 40133852274697) (lf 11677679662) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 14027432077) (lf 3227907)) (node (node (lf 113811198697607) (lf 15033319520) (lf 113811198697607) (lf 113811198697607)) (lf 25841409253391) (lf 1745107) (lf 3408193)) (node (lf 12282175639) (lf 9002857885867424759956) (lf 15101305041) (lf 3285391)) (node (lf 2214846493) (lf 1441222253261226016) (lf 15906480301) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 126456051843126) (lf 13624254603) (lf 13624254603)) (lf 3288670217) (lf 114363102478478) (lf 3375385)) (node (node (lf 7674638256168252850316) (lf 16107044970) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719377) (lf 2039961) (lf 3440975)) (node (lf 12416393353) (lf 3825655861) (lf 1941733) (lf 3449251)) (node (lf 6509830161) (lf 12027628456416746422278) (lf 132506990739632) (lf 10469916700))) (node (node (node (lf 112711552868493) (lf 13825065027) (lf 112711552868493) (lf 112711552868493)) (lf 58827831877675) (lf 62128917192721) (lf 3326245)) (node (lf 12013723795) (lf 797232803100295312) (lf 12765570287405265141786) (lf 3244381)) (node (lf 85232590831888008332066826) (lf 136901614297241) (lf 62129454243881) (lf 10939924496)) (node (lf 1335331) (lf 1646791) (lf 13724918087123332661300) (lf 10604134430))))) (node (node (node (node (node (lf 548883) (lf 12215148598) (lf 548883) (lf 548883)) (lf 1368227) (lf 1908937) (lf 66528306077753)) (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 90067113590792198824411146) (lf 123709085573321) (lf 3309867)) (node (lf 7748434236364146507923) (lf 63225610018867) (lf 51133398294557) (lf 3473761)) (node (lf 85772310036618) (lf 33539064487963) (lf 108807456308923179341512744) (lf 113259361976336))) (node (node (node (lf 4765048839) (lf 1335402) (lf 4765048839) (lf 4765048839)) (lf 30239724216359) (lf 6241755211) (lf 1056863)) (node (node (lf 87420906365063) (lf 1876058) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 63228026200147) (lf 3522871)) (node (lf 30238650327059) (lf 4094074901) (lf 6510338079) (lf 3342697)) (node (lf 88521357615255) (lf 12684992669) (lf 1630362445917470762) (lf 10201022488))) (node (node (node (lf 900812294652502150) (lf 11677810734) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338427527) (lf 44535523139655) (lf 3449251)) (node (node (lf 7600842271574514024582) (lf 1876074) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524510375) (lf 1728663) (lf 3547567)) (node (lf 10671546503) (lf 1396146674501828646) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 2214846481) (lf 11953940565911115726914) (lf 62129722499121) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 548922) (lf 13624369291) (lf 13624369291)) (lf 11342766217) (lf 62127843434573) (lf 3359007)) (node (node (lf 1812127763) (lf 16643981426) (lf 1812127763) (lf 1812127763)) (lf 3288670225) (lf 15101141145) (lf 3211601)) (node (lf 50029859676187) (lf 66524279136281) (lf 1612345848116297798) (lf 3359103)) (node (lf 123705863954585) (lf 15503794375) (lf 64329148555347) (lf 100066161770526)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 58829979623499) (lf 1693423836756508728)) (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (lf 94569476931722) (lf 123709085573265) (lf 3440943)) (node (lf 117108525670547) (lf 63225610002451) (lf 12839352759550854397980) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1414163272303001642) (lf 132506789404873) (lf 15369109520))) (node (node (node (lf 10134610055) (lf 1335410) (lf 10134610055) (lf 10134610055)) (lf 56628540203047) (lf 7315628109) (lf 1056889)) (node (node (lf 113810124972175) (lf 933978) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 14295916691) (lf 3440955)) (node (lf 100615582834835) (lf 12148170901) (lf 1843297) (lf 3457387)) (node (lf 720663361889681550) (lf 8657543225) (lf 62129722712141) (lf 123155503644696))) (node (node (node (lf 5033287691) (lf 12214288438) (lf 5033287691) (lf 5033287691)) (lf 8486322021408760414342) (lf 12322848423588720623630) (lf 3383707)) (node (node (lf 97316511015053) (lf 1876082) (lf 97316511015053) (lf 97316511015053)) (lf 96768768688294) (lf 2040021) (lf 3260741)) (node (lf 1253401) (lf 101717107859607) (lf 1876069) (lf 3228021)) (node (lf 2214830105) (lf 1745101) (lf 13577380161132188794928) (lf 10469720092))) (node (node (node (lf 86321394720907) (lf 827450) (lf 86321394720907) (lf 86321394720907)) (lf 15637815465) (lf 62128917192783) (lf 3490079)) (node (lf 5570256915) (lf 97318524526737) (lf 51133398278219) (lf 3293523)) (node (lf 32437673615379) (lf 8120639529) (lf 128108608413863) (lf 3473791)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 1666395641519816754) (lf 10603937822)))) (node (node (node (node (lf 89070240874630) (lf 1335386) (lf 89070240874630) (lf 89070240874630)) (lf 1417385) (lf 58829979607051) (lf 16712016057)) (node (node (lf 25840603750407) (lf 15369617486) (lf 25840603750407) (lf 25840603750407)) (lf 4094009387) (lf 132505178579089) (lf 3211569)) (node (lf 954862087250813074) (lf 100617462112403) (lf 15101305037) (lf 3408231)) (node (lf 8117414155484147122316) (lf 1548349) (lf 136905372803273) (lf 9664610320))) (node (node (node (lf 13356032135) (lf 11677417518) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 13758980237) (lf 3162371)) (node (node (lf 113811198697611) (lf 126458870415456) (lf 113811198697611) (lf 113811198697611)) (lf 26941189349415) (lf 7852433491) (lf 3277117)) (node (lf 10671562903) (lf 16443187381) (lf 12987084341976450695200) (lf 3244397)) (node (lf 87421510402190) (lf 1441222253529727024) (lf 16175177933) (lf 10201415704))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (lf 3825541159) (lf 114912858267791) (lf 3162391)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 1843353) (lf 3162443)) (node (lf 10268893321) (lf 101167352037526) (lf 958565) (lf 3252619)) (node (lf 2214797329) (lf 1630279) (lf 132507057660081) (lf 126454307012636))) (node (node (node (lf 112710479093899) (lf 16107044922) (lf 112710479093899) (lf 112710479093899)) (lf 1400875) (lf 53331750395921) (lf 3227941)) (node (lf 12013707411) (lf 132503030849681) (lf 12765570287955625001034) (lf 3440987)) (node (lf 50031738740763) (lf 136901614297269) (lf 1908841) (lf 85771570872336)) (node (lf 1008894837821505680) (lf 7047094345) (lf 66528306159701) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 1335397) (lf 2617368583) (lf 2617368583)) (lf 1876141) (lf 13691871370) (lf 2007229)) (node (node (lf 81605370723237347941498886) (lf 13825359950) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315365933) (lf 132506252353681) (lf 3359031)) (node (lf 30238247673875) (lf 4094074931) (lf 14832738461) (lf 3539303)) (node (lf 17044242358287) (lf 4094074909) (lf 9150666052578913616040) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 123156980039726) (lf 84122371432583) (lf 84122371432583)) (lf 100616656707719) (lf 15906611405) (lf 3260675)) (node (node (lf 113811198828687) (lf 136354475212896) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899417126) (lf 1810645) (lf 3440961)) (node (lf 100615985488019) (lf 1499191) (lf 15101206689) (lf 3375473)) (node (lf 53328528793629) (lf 581699) (lf 1080994217999302828) (lf 86871887822876))) (node (node (node (lf 10403045515) (lf 12214681654) (lf 10403045515) (lf 10403045515)) (lf 7046832169) (lf 114363102445710) (lf 3424537)) (node (node (lf 7674638256168252850312) (lf 933994) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703087) (lf 16711950549) (lf 3457359)) (node (lf 6789122479188201341064) (lf 3825655849) (lf 2007269) (lf 3539321)) (node (lf 88521357631641) (lf 12027736542807803314182) (lf 1085497268139327664) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 737347) (lf 112711552966797) (lf 112711552966797)) (lf 32438747488267) (lf 101553901283135817486237712) (lf 3162407)) (node (lf 14161207443) (lf 1080961229026328744) (lf 1810525) (lf 3277149)) (node (lf 87421711769747) (lf 136901614280857) (lf 66527500755017) (lf 95667175669776)) (node (lf 319523) (lf 15638012103) (lf 16712114389) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dfa474c5550b65 0x1132475c2eb05be 0x159a476c46f0a4a 0x15a2477c3bf078a) (w 0xf52478c1ff040a 0xfec22e48f38806 0xbac3cc48f588c2 0x23e647585d091ef)) (q (w 0x199a47dc7690e29 0x23f635d86678ed2 0x1a3e38c875d0d1d 0x23fe45b8579117d) (w 0x682480c7690d75 0x148c0e5890382ee 0x241645887ff10f6 0x241e058848508b9))) (q (q (w 0x1d6a362c64d0d89 0x242635f875b8eba 0x21b2485c2eb0779 0x136c1ea490d82ee) (w 0x24463b4868a921f 0x244e0e585270a75 0x21ca48ac5790c11 0x18a248bc8a902ee)) (q (w 0x1d62327c64f0ece 0x1da438149198ed2 0x24763b487669237 0x14ec48fc6290e06) (w 0x248e47d87589243 0x1e42355c7690d55 0x1de2492c8d708fa 0x19ea493c7fb08fa)))) (q (q (q (w 0xf1c10786d10e02 0x24ae324871a9253 0x9941aa492d8ada 0x247648e8758925f) (w 0x240434549318c52 0x246648c869e8d17 0x167a499c35b06a9 0x10c4479493584d2)) (q (w 0x1cfa49cc45f126f 0x24f63b3893b8ed2 0x24fe242848b07a9 0x1cda338c64d0ce1) (w 0x16ce2d986770eae 0x1cfa4a0c22f057d 0xb7c1de49439222 0x22b428287da928b))) (q (q (w 0x1dc63b88628928f 0x19b24a4c66f0c96 0x1f6a4a5c6910e86 0xe743e7494d873a) (w 0x8941ac494f8772 0x76429d49518ada 0x5dc0d1495388fa 0x11824abc1cb12ab)) (q (w 0x15e447c49399272 0x148c29387ee91f3 0x228c29587f092b3 0xa04160495b92b2) (w 0x257e3f287e912bb 0x25860e581c70f15 0x22a24b1c7030a75 0x7a40da496587d2))))) (q (q (q (q (w 0x19cc3b0869892cf 0x6da18ac20f062a 0xd8c1a346998292 0xffc2b7859c92d3) (w 0x25b620e845892d7 0x10ec2ee496f8906 0xac02349718bc6 0x1c5649d87148057)) (q (w 0xfbc4b9c48307a9 0x252c0d1497587f6 0x71409181a492ef 0x25ee35586ba92f3) (w 0x24da4bec48d0bb5 0x1d5c3664937897a 0x15ca4bfc3c70dfa 0x4dc0d84981848a))) (q (q (w 0x261609b81b49307 0x6ca4c3c9830fc9 0x79c4c14989817e 0x20d405f88529317) (w 0x263e3858708931b 0x1d0c36f49918d86 0x1b824c9c76f0dbf 0x265634986e18e16)) (q (w 0x1bca4cbc6470d45 0x266638186f38ed2 0x21b24cdc7650d59 0x18d4451499d8c6a) (w 0x205e40b8016933f 0x5a40dc81b002d 0x5fc0c0880b9016 0x144c24383d49343)))) (q (q (q (w 0xfa422c49a38a2e 0x1db63b68628934b 0x12042a046478c8e 0x139c27083d50a2e) (w 0x145c28983d4934f 0x243e268890e9353 0x26ae41e80bf1121 0x26b640b80b51121)) (q (w 0xb0c4d7c6490d21 0x2d444949b18d82 0x2fc41f49b39036 0x440c149b59126) (w 0x12041ea4183830a 0x22d429188a6830b 0x1a7e3b4869e936f 0x26ee1a589b98d76))) (q (q (w 0x5a4dec9970cd5 0x1d0c3b74807900e 0x1a463148691137f 0x193434a49c18586) (w 0x270e12283588d2b 0x22fa325c64b0cdd 0xb42337c85706c6 0x1b241e349c5817e)) (q (w 0x83c322867c938f 0x19f605981b28c8b 0x205a4e4c12d0361 0xeea4e5c81b0a46) (w 0x82c1ac49cd9322 0x2cc0db49cf840e 0x274e05f81b693a3 0x1b6a2d9c5b3041d)))))) (q (q (q (q (q (w 0x26a24eac7030ed2 0x1d9437a49d78932 0x276e31787fe93b3 0x17824eec6df0cd9) (w 0x18bc45f49df8b6e 0x18c06049e18c6a 0x1b724f1c45f08b2 0x91416a46dd8eba)) (q (w 0xeec480876693cb 0xe743eb49018c52 0xe7443c49e790e6 0x14ac45849e98fba) (w 0x15e42b549eb8ffe 0x27be401801693db 0x5a4e7c9cf002d 0x15143fc48139026))) (q (q (w 0x22e24f9c7fd13e3 0xe9c0cb49f58a8a 0x81c12649f78a3e 0x1774202859c849b) (w 0xcc418c49f98bc2 0x27f64a481a493f7 0x27fe2ad855f0c31 0x280620184070bc5)) (q (w 0x1ca2501c6490e81 0xb741de47298ed2 0xb744d883bc8ed3 0x250c2e649b18c4e) (w 0x28163ae874a9287 0x4dc503c1df0361 0xe61f580389413 0x2bc11789b10f11)))) (q (q (q (w 0x149429188911356 0x8bc4544a0b810e 0xfac2304a0d90aa 0x28460bf81b0941f) (w 0x5a509c7590c1d 0x117a50ac1470282 0x25ec1c84a1788c6 0x14a44514a198772)) (q (w 0x1d8431b4a1b9126 0x83c0048673143b 0x288613d8283143f 0x1e0a511c5f70c19) (w 0x289643487e9015e 0xb12513c7650e91 0x10240224a298502 0x28ae1b188e0808b))) (q (q (w 0x28b6112830306a1 0x18de31c86370011 0xa3a31cc99b0e2d 0x1d943464a2f8546) (w 0x1ef2356c6ad0d1b 0xe4a518c36106c6 0xa044264a3392f6 0xd8c41a4a3590f6)) (q (w 0x148c2928890946f 0x12241ea4a1b9436 0x28ee18683949473 0x1ad251ec22f0589) (w 0x2ec0da464d8c9a 0x178420284a08d6b 0xd8c1de4a3f8bba 0x290e2bc860e9483))))) (q (q (q (q (w 0x1b0236dc93b0db5 0xe7450c46498c92 0x19243a0493b8c4e 0x1d06186893a8c93) (w 0xb02522c30d0be5 0x130430149439286 0x1a363468748948f 0x1ac43a4c7430e5d)) (q (w 0xa9415482d08d63 0x292e13182d09493 0x18e62b686391475 0x16a251dc30d0721) (w 0x1ac41c94a4d8502 0x1cae3b2872a8d63 0x12440fd4a4f8d42 0x294e244845e94a3))) (q (q (w 0x16aa2ebc5d70b7d 0x1d743964a558a8a 0x1d2e2f685a50e96 0x176a52bc64d071d) (w 0x148c4d64a598b1e 0x286c22280bb1366 0x296e1178346935b 0x2976435852310d9)) (q (w 0x22a252fc2d70bc5 0x22aa530c8b70a46 0x299645c8a638a46 0x1b24375c7610dd5) (w 0x1b5e3b086d694cf 0x29a605d80bf13dd 0x1e52485c6271215 0xb7c535c84905ba)))) (q (q (q (w 0x23ac5354a6d856a 0x290e3138a4294d7 0x15b2537c75d0e31 0x24bc126468f8d1e) (w 0x29c61f48460925f 0x132a539c0650365 0xf5253ac035006e 0x15142b64a77897e)) (q (w 0x29ee05f845c94f3 0x17ca53ec3e108b1 0x9bc2ce468d8d1a 0xf5253fc5db0bc2) (w 0x134c1ea4a818982 0xaa41d44a83899a 0x2a161f584ca8753 0xf52543c1e30a81))) (q (q (w 0x85c1c14a8989ca 0x2a3649185689517 0x1c542b54a8f9486 0x16a238ac6270ba2) (w 0x121c0c24a918e92 0x121e05f8460830b 0x932549c48d08b1 0x24bc1ac4a9584ca)) (q (w 0x1e863d08016925f 0x2a5e44b8529114d 0xf1c0048a1d0d91 0x42401e803b0d93) (w 0x7340a881530216 0xc141858a1e8077 0x228429488b0807b 0x42e10880168213))))))) (q (q (q (q (q (q (w 0x73640b85291025 0x6ca108c49907a9 0x14a442943058142 0x14a43d6430b90aa) (w 0x100c2a044998f56 0x27364e68536943b 0x1d1254cc47d0a75 0xff426547458e16)) (q (w 0xd244dc83bc9537 0x2a7618b83549373 0x239254fc7650cd1 0x18d431788bb09aa) (w 0x18a448e860c9543 0x2a8e48f8536923b 0x13dc552c9d90ed5 0x104c3644aa78c52))) (q (q (w 0xe2c2f9440d881a 0x100402344138b56 0x9c6138802d805a 0x1bd2200c58d0bc5) (w 0x13841ea46f5953e 0x15dc2f14a9f89ce 0xef430782d71553 0x137c5444aab86e2)) (q (w 0x84624982109513 0x2ab6208816709f5 0x13dc39787430df1 0x88a37cc4110b56) (w 0x91c11e80170516 0x17742dd83d48e5f 0x5940d047439402 0x3740148046955f)))) (q (q (q (w 0xfa4265402981c2 0x292e52582d49563 0x278e22f803113c5 0x2ace033805f08b9) (w 0x266627c89990a6d 0x2ad63d183710c1d 0x1c2255bc1e50369 0x191c35147098e8a)) (q (w 0x7940d646478692 0x275422641ad8142 0x25240d046a38a76 0x2ae623785ca8e8b) (w 0x7443f281810f89 0x16442b941d1838a 0x11a429d4abb8482 0x2afe131824c957b))) (q (q (w 0x18a2560c1c50f45 0x1b4c1e3476b8ed6 0x18a44df871a8da7 0x1c6e42485790ace) (w 0x6da4dfc13d0f45 0x6e40d84ac3816a 0x1d9c48d8534958b 0x246e32687728ecf)) (q (w 0x1a9a563c629072a 0x76c55146a78d8e 0x117401984588d8f 0x2b2e0f381b09593) (w 0x2b363bf80af0fc9 0x932498c9311229 0x2b3e1a98355006a 0x18a2568c1930f89))))) (q (q (q (q (w 0x7c43d1493d927a 0x173430788eb06e2 0x159a569c73f0eb2 0x9ac1ab4ad58af2) (w 0x2b6607f835495af 0x165456dc2410ae5 0x1b3636683c695bb 0x24d62b889350ae9)) (q (w 0x4c4560cac10fc9 0x2b7e4018017142a 0x1dfa570c1770729 0x9a42cd4ae383ba) (w 0x2b9e0bb84fa95cb 0x2ba6265813d09d9 0x2b32368c6d1078d 0x18a2566c1cb03ba))) (q (q (w 0x29c00b47678ece 0x60450a81b502fe 0x261c3f287c50efe 0x6e40e581d503ba) (w 0x299c1e348039006 0x1bee38586fa942b 0x212248dc91b0c51 0x1c6c4224a679262)) (q (w 0x2bae04281968e37 0xe42533ca671089 0xdc44df491b9236 0x1b7438c49bf946e) (w 0x1c6648f85388dbb 0x247e3148aa509f1 0x27f251bc58d0bb5 0x264c3144aa5811e)))) (q (q (q (w 0x2bb604781a29327 0xaa577c3610779 0x82c18c402b84ce 0x92e103824a84cf) (w 0x180a128c20704a1 0x8342a643198abe 0xa36104828c8a9b 0x93a147c209051d)) (q (w 0x156c4b5424f840e 0xa4610482908c07 0x166a2dfc55d0b7d 0x156c2cf459b8ab6) (w 0x16762ad859c8b3f 0x256a4b5c20b13f5 0x2d453449ad935a 0x291e2af8a4693f7))) (q (q (w 0x2a82517c209145d 0x8041444a698c66 0x245631589148513 0x17ea2c3c5530b0d) (w 0x18d448945fb8aae 0xf7e1df83de9227 0x106220dc3c10835 0x154c2c444198782)) (q (w 0x162e2a9858a8b13 0xc4a2fec5570bf9 0x7fc11a43138406 0x16d62aa85b4846b) (w 0x12b2255c3c30955 0x80414344ad8786 0x8e60ff8238850f 0xf7211bc1ff046d)))))) (q (q (q (q (q (w 0x8142a443dd877e 0x151e10285468a93 0x25e22a5c2050a95 0x1fc4fb49798a4e) (w 0x175e2ae85d693ef 0x254a481c52b1205 0x18c454c49538c62 0x255e29389569533)) (q (w 0x1cba18ac2030629 0x282c4ac472f8412 0x282e1008a2092b3 0x2732206c3c10819) (w 0x149435149cd8c6a 0x266629189988d47 0x224b1c62f12c5 0x190c00446418c82))) (q (q (w 0x18ee31d80088c87 0x2231ec63d0011 0x19cc10740098c7e 0x19ce33a820e8c7f) (w 0x83a33ac677041d 0x19ec10746778cf2 0xa8634482a0841f 0xf1a33cc6cb078d)) (q (w 0x1dcc31443c78d9e 0x18a63b786288cf7 0x197a150c7650541 0x1c2c330465f8eba) (w 0x1a263b0870e8cc3 0x195a328c7610ca1 0x1d8433146578ec2 0x19fe3b0867e8cc7)))) (q (q (q (w 0x1a6a341c7610d05 0x1d8c31d469b8ec6 0x19ce3b186728c77 0x1d3a33cc7630cf1) (w 0x1d5c31e46cb8eae 0x19d63ab86748c7b 0x1c8a366c7570d99 0x1cf400446cf8e7a)) (q (w 0x19de39e86768013 0x1b621e3c73d078d 0x1c0437746d98e02 0x190638086408ddf) (w 0x190a368c7010da1 0x81c00b46438d72 0x85610a8016840f 0x5a106c20d002d))) (q (q (w 0x82400b41fd83fa 0x82e10580168413 0x5a109c213002d 0x207c00b46b9901e) (w 0x1c2e3f180168e03 0x5a387c823002d 0x20ac00b4723905e 0x1d3e3e180168e7b)) (q (w 0x5a3abc833002d 0x1df400b475d904e 0x3e0078222802f 0x88a009c0130445) (w 0xf142a44015802a 0x151e1e285468447 0x88a2a4c3c50a95 0x15442a342238aa2))))) (q (q (q (q (w 0x15262a885488a8f 0x180a2a5c5590a99 0x10ec2eb454d84d2 0x125431588f88baf) (w 0x135c55a460388c6 0x1d8e1eb84588ec3 0x1d961b8816d1275 0x1daa3b7c39d0771)) (q (w 0x1044553477393b2 0x1f0e21f85e08efb 0x24a23f1c2d70775 0x24ba407c57f0b02) (w 0x1aea40fc00d01fe 0x18bc42648238c9e 0x20ae2db8a7e904f 0x20be22989dd0345))) (q (q (w 0x107a419c1a30fc9 0x117c22c88f980c6 0x288617585ce9277 0x6540798339022d) (w 0x113a079c1b10322 0x7bc2a049939326 0x2a9e28c84951543 0xef255ac25f0c89)) (q (w 0x269441d4af19046 0x652579c40b0822 0x24243074af582c2 0x15dc57cc3bd15ef) (w 0x2bee2f085db05ae 0x4c00a800f13dd 0x2bfe006818695fb 0x27ba580c3031265)))) (q (q (q (w 0x1032581c1430296 0xf5c226440d8952 0x2c1e41183b8960b 0x1c92584c031040d) (w 0x1c842c34b0b8da2 0x29c0da4b0d8ce6 0x26160f38984961f 0xf52588c5ad0c49)) (q (w 0x1742589c843099a 0x20f2324c3bd0c92 0x207a58ac83b0a52 0x281437b481f820a) (w 0x65407a8116962f 0xcc2654b198332 0x24d430188449637 0x1b8439f844d07ae))) (q (q (w 0x104442487710c9e 0x211c2a584630926 0x145c42688430a82 0x180e41e883b1626) (w 0xb5c24b8ae30775 0x16d2571c5dd0bb6 0x16ac58ec5a50532 0x2bf64218afc963f)) (q (w 0x12b2590c1d51399 0x841ef4a15942a 0xf7e237844f11da 0x161a3b3c46f0ecd) (w 0x24743048b2384c2 0x1db43ad85450bce 0x1b343908737163e 0x10443be84a70cf2)))))))) (q (q (q (q (q (q (q (w 0xf523bec76b0e56 0x17ca28ec51d0a3e 0x158c2e54b1f8a86 0x1cfc2d283df11da) (w 0x1dc4327872b0dc2 0x191439d45638ed6 0x104e20984fc964b 0x104c25384a90d91)) (q (w 0x172c2d585af050a 0x21142bc854507b2 0x113c1eb8021126a 0x210c424846f11da) (w 0x213440088391082 0x5b45684b278822 0xdc448e4ad182c2 0x2b4427e85e71653))) (q (q (w 0xf5448784c30f46 0x188c31085b70b4a 0x20dc42388430b5a 0x212c3b5872b13b2) (w 0x11a4232877c8bcf 0x76c1dc477d8a6a 0x1e8c1cb837115a3 0x2cae26084d10c4a)) (q (w 0x6642bb843d0bb5 0x17d4523833b0c12 0x118c53f4b2d8c4a 0x200c571853b0b22) (w 0xe5c1d383a515fa 0x2cac1ea84ed165a 0x1df427f85050f8a 0x280c59385c10bce)))) (q (q (q (w 0x276439586e1131e 0x18a43628a050eb6 0x19ec3b6876b0ee2 0x211c2a588370822) (w 0x20e442088431096 0x20f441d884d107e 0x2b8e40187a28bcf 0x2c9e29784450bcd)) (q (w 0x83a595c1b90a75 0x15a42e885f904aa 0x16c42bc8545122a 0x29bc237856307be) (w 0x18a4501876d0eb6 0x1b4436a88470822 0x1d9c28185010cf2 0x263c5958b2707e2))) (q (q (w 0x210423787710dc2 0xf7e42688011072 0xfc61f3858f0ae1 0x1dc44c7877d108d) (w 0xf7c42688391082 0x7ac26d85e68ac7 0x200c29d84710efe 0x2aaa2f3c52f088a)) (q (w 0x1e8c0ed853b08c6 0x21343b8898f0bce 0x19ec3b686c50eb6 0x21242b185050f8a) (w 0xf9c2b843df87be 0xffc1fd85da87cf 0xf7e1ef884a87f7 0x158e2f084050bb9))))) (q (q (q (q (w 0x88c25686ef0e21 0x1bbe16b83bc8bcf 0x17ea3bec137035d 0x17ee304860f064a) (w 0x1832401c4690da1 0x143a591c6091646 0x132a593c6cd0dfa 0x10dc06c4b2b8276)) (q (w 0x51c09d8ac0965b 0x109c2d24ac195be 0xf7c41e4adf885e 0x2cbe322872687bf) (w 0x26461dc89910a6d 0x15ca13ac04104e9 0x2c82598c57507fe 0x1aec1de4b21873a))) (q (q (w 0x2cd608083549667 0x83a59bc2110a81 0x133459b4b3985ca 0x180e50e86029677) (w 0x180c59ec4d31351 0xf7c41f84451086 0x1b442fc8b388c07 0x160c511891d077a)) (q (w 0x210456983710b0a 0x193c0dc88011072 0x19ec362876d0eb6 0x1db43ad876095a7) (w 0x21342db85db0aee 0x2ce61ef883f0a7e 0xdc43b085c50779 0x135c3d181b915a6)))) (q (q (q (w 0x19ec362876d0eb6 0x108c59c88490ec3 0x212c1ef883f1626 0x20fc2698603109a) (w 0xbac2e843df87be 0x1a14144460388e6 0x7643bf4ad38cea 0x6cc56087a30142)) (q (w 0x6e43f281b1130e 0x2ce618885f0930f 0x92a59fc0870365 0x2d062b98571006e) (w 0xd641ab832b04cd 0x2d160a282491687 0xf525a3c59707a9 0x15c25a4c4d9099e))) (q (q (w 0x164c1f34b4b8b26 0x13ac27183d487cf 0x12fc21c88f289c7 0x18041bb861889d7) (w 0x18fc34182868b27 0x1db450285ec91e7 0xf2c1e78b12969b 0xe941d38afc969f)) (q (w 0xa14254864296a3 0x140436988370826 0x200441c88410a06 0x118c5824b538b56) (w 0x2c1642485db0ae2 0x1f92206c4a70819 0x10444234b5582ee 0x1f145a8862496af)))))) (q (q (q (q (q (w 0x172c27f85050b5a 0x212439f846f0ece 0x18442c685950c9e 0x1d9e1ef883d0aee) (w 0x2bf447685bd1609 0x164c2b88add07ae 0x1d9c1ef88431692 0x178a57ec7710dc2)) (q (w 0x23b4226884908c6 0x15cc5a083d704c6 0x1dc43708afd0ae2 0x20f45ab87670a96) (w 0x76c29b4767907e 0x1e8c3278703107e 0x2bf61ef88ed89ba 0x10441ed83d916a5))) (q (q (w 0x7c5a94b058a8a 0x1134229856d08d2 0x10442a28afd160a 0x29bc502872b108e) (w 0x1db43b586e10df6 0x20fc3b388450ee2 0xf7c26a884b107a 0x1d9e17c85e487bf)) (q (w 0x35a57ec1230341 0x24f42e84b0580f2 0x2bc0f081b296af 0x2d6e1f4857096b3) (w 0x7440578ac10369 0x7643f289870efe 0x20ca0e8c1b9038a 0x2d52419c08713f6)))) (q (q (q (w 0x129425784f913f6 0xbb43398696930f 0x1a5e2e483bc85db 0x27ee4e386d70831) (w 0x2d562cc858d0499 0x17b42f983210bf9 0x2d7e0258a1e96bb 0x183a5b0c06108b9)) (q (w 0x13dc37b875b1266 0x2c0c57484a5020a 0x107c4f7824b079e 0x2bcc20380630062) (w 0x23b442689a508be 0x15d41348577108e 0x20ec2a58b5b07d2 0x2ac237bc83d07be))) (q (q (w 0x20dc4c38933937e 0x24ca4c3c3df1076 0x118420584f7094a 0x1bcc3ad860f130e) (w 0x20fc29a87030e0a 0x118c41e8577109a 0xfa449a848307aa 0x2d6c37b840511da)) (q (w 0x210c1ef883b0a96 0x9c36a83dc8de7 0x11d42fb85690cf2 0x1c6c533857908f2) (w 0xf7c41c88411092 0x1bde3b68a6f108a 0x2b04382c4a50995 0x117c205806309ee))))) (q (q (q (q (w 0x2b3422e471b88b2 0x29fc2d685a50816 0x1bdc421871b07c2 0xf7c41d8aa30a6a) (w 0x1bec32787030a8a 0x21143b5872b0ee2 0x1bde425883d109a 0x1c0c37b84630a69)) (q (w 0xa542d346f78c9e 0x95c10785b10b9a 0x17e430785690da2 0x15e423c84750bee) (w 0x20e4420884914ce 0x1d6439f85451002 0x1cac3b68a6f0c9e 0x211a38dc8450ed6))) (q (q (w 0x19e436a46f78dee 0x20fc37986f69267 0xf2c29046f391da 0xb9417486448a43) (w 0x160411585688def 0xc7618e831491db 0x92a4c3c40b08b9 0x10cc53b49bf8062)) (q (w 0x29de043845c94cf 0x2694560c4350bb5 0x1f92566c4830b1a 0x120c51c4af392aa) (w 0x12262448a7c9607 0x117a0e8c1d115c5 0x23e61f489a511f2 0x29f623080670365)))) (q (q (q (w 0xc4a571c3e11275 0x1b443a9469d8d3a 0x172c384853a96c7 0x2d962c68b5a8b97) (w 0x16aa5b3c3f70acd 0x21c5794b69850a 0x118c3bf845f015e 0x1c0c325853b1532)) (q (w 0x20ec41b864f0ee2 0x12c23bfc84907be 0x2dae5588af3897a 0x117c03189ef005e) (w 0x1dfa4f7c3e9134a 0x20ec41f883d07d2 0x3e4574477f87be 0xc41e781970496))) (q (q (w 0x117c47c89ef086e 0x15c42ba8269134a 0x18925b6c3e90a96 0x120c2e983d50982) (w 0xfc41348b5116da 0x152c2ba857116ca 0x1f1427f88430efe 0x20fc379883d0a0a)) (q (w 0xfc61ef883b07d2 0x174e08180fb1561 0x19c3bfc431083d 0x1c34338883308c2) (w 0x174c4f784630a76 0x20fc1f483f102c2 0x159a1f8c3df1076 0x2d4c2e18569004e))))))) (q (q (q (q (q (q (w 0x1c6c5ae84ef0b4a 0x1dc437d88450a8a 0x29bc3b58a270e56 0x11e436887530eda) (w 0x140441c88411092 0x211c379883f0a06 0x20fc32787030a76 0x12a401386428e37)) (q (w 0xa142b485670e76 0x20dc2bb85b50826 0x16942d585db0532 0x116449d840b0b6e) (w 0x20f428188011072 0x200642385450b82 0x304264817f020d 0x44257810f0606))) (q (q (w 0x32422e88330be6 0x11fc20584f309de 0x16dc37385a507aa 0xfdc2ed86790b5a) (w 0xf841f585670aee 0x14ec231880107ae 0x1bec3958a2714de 0x1dac3b687030c96)) (q (w 0x211c2a2864f0ee2 0xfc4422871b0b82 0x140c41c88411086 0x14143e2884b0a02) (w 0x20ec379883f107a 0x101c49a410f87be 0xf8c5a543f18ae2 0x1b9e131824a8cf3)))) (q (q (q (w 0xf52379cb6316b9 0x1a5c307471b8876 0x263c3ad86bb0a76 0x1a5e3b8876d0c9e) (w 0x6ba384c7090ba1 0x744087480182fe 0x43e1ef883b107e 0x43a0e8c13f0361)) (q (w 0x1d84426483389aa 0x26a42a08b130846 0x20ec4218b4f030a 0x1d86425810f07be) (w 0x1d82420c30306a5 0x43c424883309a6 0x1e8c1b88afa8ec3 0x210c5a7818509ae))) (q (q (w 0x26a42db85410372 0x210c5a781851626 0x21341ef883b021e 0xf2457148339066) (w 0x2d3c0c287611066 0x210c1ef883b021e 0xf7e2db8b48821f 0x20fa3b0c6010c49)) (q (w 0x13944d448338c6a 0x135441944e58a82 0x842087c10f104e 0x1b843984827899a) (w 0x20ee32683929067 0x27be1ea843f0bb5 0x2a22589c9e30ae9 0x19043a94b4b8902))))) (q (q (q (q (w 0x2d4630885da969f 0x6d2384c7090a75 0x2bc0da4b53826a 0x2db60bf880696cb) (w 0x1e925b7c37110c9 0x1941044b71826e 0x2dd613b82d096e7 0x2a141f584bd1271)) (q (w 0x2de60a381b496ef 0x26425b6c18116d9 0x5cc3214b7b86e2 0xb6c31f4b7d82de) (w 0x14541ea4b7f85b2 0x14145904b818a32 0xe641b483b89643 0xb6416d820e9707))) (q (q (w 0x540098806970b 0x11c43c04b8790b6 0xc416486e69713 0x2e1e0078b868dcf) (w 0xb425c5c2f705a1 0x93c16a4b8d85e2 0x28bc16a4b8f9496 0x8f42b94b9185a6)) (q (w 0x2e560f181b29727 0x17ea5cbc0bf08bd 0x216c5c345fb96c6 0x2e1e247854096c7) (w 0x36406e826d0059 0x2e6e05882d29733 0x2be616f857915f1 0x15e430789230ad5)))) (q (q (q (w 0x3d40cc492386e2 0x9a41274b9d832a 0x2e8615485e0973f 0x20d44c680ad1711) (w 0x1e040578852931b 0x201a5c4c47d08de 0x68a5d1c0fb1566 0x1eba5d2c1670a56)) (q (w 0x2e9e1b0866f09ba 0x117a5d4c22505a9 0x15a25d5c3eb0156 0x17ba5d6c72d14de) (w 0x1ac42d54baf861a 0x85c17889f88d63 0x2eb61128bac9763 0x122622c848912e5))) (q (q (w 0x25ce4ad80bf1435 0x26e25d9ca330775 0x26ec1de49b986c2 0x2ede07e820a976b) (w 0xa3a5dcc14712b5 0x2e445c7824f042e 0x2ef65c780651777 0x117a5dfc37d06a9)) (q (w 0x2f06243877f8efe 0x241e0ad890703f5 0x1d645218a511175 0x22f42a2856d11f6) (w 0x11544838b49117e 0x29841eb8225116a 0x56c1ad8a1b07d2 0x5417780da9787)))))) (q (q (q (q (q (w 0x10dc276837703f6 0x2f0c22e841f079e 0x8ec1aa815b005a 0x81c5de817f0202) (w 0x2f041f583e907c2 0x6d40db8a1b116a 0x2f0e45c897312b6 0x18625e2c37d03f5)) (q (w 0x23fc5e2835512d6 0xb5c45d859b0e2a 0x25d426881fa978b 0x3541278a61178a) (w 0xb4452583d707d2 0x1942318403090e 0x440c08ab300ce 0x22d41128bc30016))) (q (q (w 0x256c0da81b71436 0x1945c84bc392e6 0x6dc5e18bc585aa 0x117a5e1c97312b6) (w 0x2a142438bc7926e 0xc3445e4bc987d6 0xef435d869f0692 0x1940d981b906c2)) (q (w 0x189c16982d505ae 0x215c09b87af0236 0x256c0a0881b0292 0x25cc4368bc31772) (w 0x298453c88bc9797 0x22e424383d707d2 0xef416b82d100d2 0x1a9434f892b0d76)))) (q (q (q (w 0x6cc0dc83610696 0x1ebc08d86270302 0x206c0a48857026e 0x2f0c5dc895b0282) (w 0x2f2c11289731436 0xd844dd83b894f3 0x6e44ddc627073a 0x215c09b87af0236)) (q (w 0x8944ad8bc30292 0x21b453c87d11796 0x121c1f48b8e94f3 0x2f2e0d9806700ca) (w 0x5240a0881b14f2 0x25cc50d8bc31772 0xff41f7497392b6 0xb3253cc4cb07df))) (q (q (w 0xa5c50f4bb985ae 0x26e631389b89787 0xb525e6c24506ad 0x2f225e7c209040e) (w 0x7ea5e4c0bf028e 0x10dc0ad827101b6 0x2eec20f8a2f06aa 0xddc458427188aa)) (q (w 0xbbc45680151246 0x56c0fd87ad05ee 0x2e3c168822506aa 0xf5c13882d51496) (w 0x4040818a610996 0x19c40b85d302fe 0x2fc0db81b50c4e 0x25cc29188a71792))))) (q (q (q (q (w 0x22b2138c95b1436 0x189c0fd89230922 0x25941eb8a7b036a 0x6dc0bf8271090e) (w 0x1eb44ad8a1b017e 0x2d2445889730a46 0xd54112815b120e 0x6dc0bf810106b2)) (q (w 0x2f240da8271102e 0x2fc4b98523114e 0xfa45de895b1436 0x229c5e48271090e) (w 0x256c50d80bf036e 0x7ea21bc9730a46 0x15e438a445581aa 0x137424188b1115a))) (q (q (w 0x25941eb8455121e 0x229c243818108c6 0xb5411289730a46 0x10dc03282d105ae) (w 0x6d41388a7b036e 0x9c64ad8a1b017e 0x46c4dc830d115d 0x21ac42a81370f5a)) (q (w 0x148c138895b0292 0x10de16b81b912e6 0x22ba22ac3611769 0x1a94495856d0a8a) (w 0x1eb408d83610696 0x22ac1128855026e 0x1a4243896507ae 0x10dc05f82d305a2)))) (q (q (q (w 0x286c4538bc9102e 0x256c13881490282 0x205c5e589730a46 0x2f2413881490282) (w 0x148c50d80bf114e 0x29f2138c95b12e6 0x50440b4437816a 0x174c4d64487828e)) (q (w 0x10dc24381b50362 0x1c5650d83e912b6 0x15c42ba82690495 0x241e08189ac8497) (w 0xd8c3d684dd1161 0x26ec3e7492386c2 0x121c3d6818110d6 0x6d40d9811b026e))) (q (q (w 0x13245b2448792b2 0x256624381dd0f12 0x121c4b9c1db0f59 0x241c2654487826e) (w 0x256424381b50362 0x286c4ad822f1246 0x2984138883d1146 0x40449744878e2a)) (q (w 0x6c44d680bb120f 0x9c44ad8149036a 0xe4a38ac7151436 0x121c42a46ad8d5a) (w 0x174c0d844878e2a 0x2de440d47158282 0xfa421b8715135a 0x121c2918a1b12b6))))))))) (q (q (q (q (q (q (q (q (w 0x1f440e789ba886f 0x1ebc42b8181045e 0x51c09b81491036 0x6d40d9886d0236) (w 0x148c41f895b135a 0x10dc5308271090e 0x8bc1ac88568e2b 0x1aec48882c3044a)) (q (w 0xb740e9839d0776 0x5fc080878b0fa2 0x6c404380af14ba 0x298438a8141036a) (w 0x286c4ad8627086e 0x9c42438523107e 0x121e5d38856886f 0x242a38ac4bd1509))) (q (q (w 0x150c2d5492383ae 0x26e60a081b092b3 0x15d24ddc1410f41 0xfa41254a2f87d2) (w 0xa042a286389497 0x20f44558639845e 0xd5253ec2710a46 0x93410c826504ce)) (q (w 0x29f442a8b659686 0x11841eb896507d2 0x148c435806702c2 0x9c421b81a71396) (w 0xb7c15f4a7d92b6 0x148c53e88ae96f3 0x2d9431c885694fb 0x10dc0d38161117a)))) (q (q (q (w 0x21b4138883f12b6 0x8c41148a1e974f 0xf5c5d388b8976b 0x29f45388a6108c2) (w 0x22f253ec9cb00ce 0x9c441f8a610c72 0x24bc0b088571172 0x69c26583d704e2)) (q (w 0x22ba5d3c43712b6 0x20f442a8a630c72 0x132c1eb8ba70a46 0x4040818a61125e) (w 0x9c453e85d314ba 0x10dc4ad81a702c2 0x298e1b88af88c73 0x2a1438a800d0961))) (q (q (w 0x256c0d386390e2b 0xb843c141a7886e 0x69c0db895a8c73 0x2e9e4ff88d294fb) (w 0x24ce1df893307b9 0x2eee11782df08a9 0x2f2e42b852310a9 0x2f464ad81a70d32)) (q (w 0xafa2f8ca270be1 0x148c3c44bd38d2a 0x46c5dd4bd58f16 0x10dc31381b917a2) (w 0x1ebc29187ac9777 0x20fc291883c97a3 0x9c45e88bbb107f 0xd1a5ddc95b026e))))) (q (q (q (q (w 0x2eec0db4bd7861a 0x230a5ddc1a712b6 0x2f662ac855b16b6 0x92a577c2df15dd) (w 0x1a640a38bdb8a96 0x9c41f4895b034e 0x20fa5eecbbb14c2 0x24dc558483f84e2)) (q (w 0xfa4538845f17ba 0x24de5dd8bd914c2 0xfa45388bc71561 0x12f426289389777) (w 0x22ec29188ac978f 0x1a2e34582be97bb 0x2f7e45e8523115d 0x25be22f896f1471))) (q (q (w 0x25d41ea841d08b9 0xf864b783e907c2 0x25be1e28551143d 0x28e64588523117d) (w 0x16aa5f0c54517bd 0xf5c14084610816 0x29842a2856d14ba 0x20fc2a58bdf16b6)) (q (w 0x152c5254be394ca 0x183c2bb8be297cb 0x1a7c49587490eb2 0x189c117834b0d4a) (w 0x28e41b3811b107e 0x2f444db83e1099e 0x69c34c8bcb026e 0x256c0a381411396)))) (q (q (q (w 0xf8649b8bdd14fa 0x9c41f08be514c1 0x29f40a381a70d32 0x101c2ed41a792b6) (w 0x69e0d38a1a87c3 0xfbe265803307dd 0x24de5b280311685 0x15d24e5c62714c5)) (q (w 0x2f42531c0310066 0x10dc0dc84d11396 0x26b40d349cb907e 0x8bc3478a3c935b) (w 0xf242018ae28d1f 0x9ac13985e294fb 0x28e44e5838317ba 0x29f44db8b4907aa))) (q (q (w 0x24bc0ad831708ae 0x26b41388a1b0176 0xf5c3478bcb06ae 0x6ac043883f14c2) (w 0x272e21b895b034e 0x7ec1bd89f70029 0x56c4e583cf09da 0x24bc1ab831701ee)) (q (w 0x9c41eb868f1796 0x2ec05781a9010e 0x298441f89b7135a 0x69c0d58a1b14fa) (w 0x1a32347c43712b6 0x24bc5e58a3d061a 0x1a3c26584a5020a 0x6ac043827117be)))))) (q (q (q (q (q (w 0x69c50d80bb086e 0xa0453089ad12b6 0x29845f08a65107e 0x15d2346ca5d14ca) (w 0x26b61f4868f8a96 0x2f6a346ca1b0d1a 0x2ec1f48271067e 0x26de0d3895b1436)) (q (w 0x2f2c1aa835b1361 0x6e45588105136e 0x1a341038225010e 0x10dc0d580bb016a) (w 0x286c0578bd5107e 0x29924d8c95b034e 0x2984112856d0a8a 0x41426583d717be))) (q (q (w 0x9c44d88251125e 0x2ec05a868d040e 0x286c21b895b0356 0x178c5ee49b7834e) (w 0x1c7c34a82c305c2 0x4142658457136e 0x934497826904c6 0x20fc5ea89b104a2)) (q (w 0x894057808704e2 0x2ec05a868d040e 0x256c0d381ab1436 0x89442041a7886e) (w 0x1a5432682bf071e 0xd4c0a28bb68357 0xf94529425186ae 0xf962c6857284e3)))) (q (q (q (w 0xa8221bc4631551 0xe8413d806d0b62 0xa86159801280db 0x250a1d0c5450bdd) (w 0x1de2346c63305be 0x1e1a41fc0910136 0x20fe41f87ed011a 0x1742420c4d5034d)) (q (w 0x1a44162494388e6 0x18c423785ca92b7 0x26c604d89fc8b97 0x43a4dbc22f1381) (w 0x5943e649c194b6 0x1f6a4e5c8690fda 0x286e43b87fb02ca 0x2ae251cc26b0c31))) (q (q (w 0x295c33d4a3d8c62 0xa1c320868694a7 0x4c007872294af 0x3c4054a5b919e) (w 0x6d252ec8710026 0x29960998a618172 0x3c1048207059d 0x17c5844aa98026)) (q (w 0x2aa255cc2d1059e 0x4c3854aa9802a 0x1fd400a87f5001e 0xd6408081d09613) (w 0x9ac13282ce9797 0x2f560f28b0e97a3 0x22725edc5b91761 0x18925eec47108fa))))) (q (q (q (q (w 0x21c400a4bdf8bea 0x9140624a5d94ba 0x101c2ce4be187de 0x2f9610885e297c7) (w 0x1f225f3c2431685 0xea5f4c86d0a0a 0x1044226403b824a 0x2fb6208844e97d7)) (q (w 0x6624dcc17f1371 0x2fbe28c8541087a 0x2e405680b3002d 0x2fce0a489ce97e3) (w 0x2d6a5fac24306b1 0x29c4e74bf78c2e 0x6da5fcc1490142 0x151442e4bfb818a))) (q (q (w 0x2a4051870a97fb 0x125424d83d497ff 0xbc01a82d2892b 0x18642038ae48937) (w 0x30061e784a095cb 0xa3a601c46f0a71 0x2f44602c2d300c2 0x2f461358265042e)) (q (w 0xb7c603c5790b99 0xbe417d8b089813 0x30362c685dc9817 0x264e29484111325) (w 0xf7a607c6351241 0x118c4904c118fea 0xa0420586b09827 0xbdc06987e50886)))) (q (q (q (w 0x1fbc3df81f302da 0xe5c1d28b370bc2 0x16dc31287f913e6 0x13a426f89a90926) (w 0x2a8a069c7f51512 0x1414358c63503aa 0x18941d287ef0f7e 0x1fc40d387f507be)) (q (w 0x1fdc308859701a6 0x1ac43df4c158b1a 0x1fc460a84ff0a3a 0x2c243fb80d3034e) (w 0x16642cb858d0c22 0x1862069c7e90fea 0x30442ed46b18666 0x304606987f509d6))) (q (q (w 0x176c2f1861b1471 0x1fc40ee8c0e9473 0x18642ff82111082 0x1fd4605826b0ef2) (w 0x1772420ca3908c6 0x2c243fa884107be 0x1ac4312484181a6 0x21041ef86b18c02)) (q (w 0x34e3fa80d31822 0xf52420c41109f5 0x101c2cf4a39893a 0x304630b8273181f) (w 0x15ca60ac2810b4d 0xd545cf4c178b2a 0x62207fc00d01fe 0x2c422e4c1980ce))))))) (q (q (q (q (q (q (w 0xe9c3124c1b891e 0xd845784c1d8a3a 0x18a260fc1db0c6a 0x167a496c545125a) (w 0x4fc5e54405880a 0xf2c1e784a29797 0x308e19883529843 0x99a612c061059d)) (q (w 0x3f61ab835301fa 0xf3c28985bf0c49 0x309661282d2984f 0xb4a614c3c9153d) (w 0x2f3a615c26f04d2 0x6ec57e4c2d8282 0x1de40ee87f08377 0x444276496192c2))) (q (q (w 0x4cc4034afd8986 0xab42eb4c2f825a 0x30be09a8c2e8baf 0x2f52573c52b15cd) (w 0x87c5ed4bd58266 0x2fd60a58bf497b7 0x2bb2556c5291559 0x14ac4aa4aed8a5a)) (q (w 0x172e29285ca92ab 0x300a4b7c20512dd 0x18ac6044c038c62 0x2b4631a8ad09813) (w 0x2d1250ac3c31429 0xf044fd4b45801a 0x295e1008a5693f7 0x3072572c9ff15c9)))) (q (q (q (w 0x18ac4984c1d843e 0x1be629486f89263 0x2dea3a1c21f0e85 0x7fc5da4b7b8c5a) (w 0x203e2a9880e976b 0x2f82363c6350d8d 0x18bc57d4be18062 0x2aae3178aaa95f7)) (q (w 0x2c82601c5251805 0x87c5d84b218a46 0x2bbe3198aee9763 0x2f025bdc1db16f5) (w 0x18cc57c4bc1817e 0x30c61ce890095f3 0x27a2dfc2a70b7d 0x2c6a619c63d0caa))) (q (q (w 0xd40da4b1b805e 0x30de14f8928986b 0x2bfa61cc5450ad1 0x24a257fc1b70016) (w 0x15bc5cf4c3b8b5e 0x11c43e6456f806e 0xa9c1474c3d8eee 0x30fa620c069187f)) (q (w 0x2a7261fc2cf184a 0x129453c4c43827e 0x156c2ae85dc988b 0x91411d89f8988f) (w 0x312e01783569893 0x2ae2626c17f03a1 0x2cc42cf4ab980ca 0x50c104459f8ae6))))) (q (q (q (q (w 0x310e6218014989f 0x314609f8b3503a1 0x2cc629c1810365 0x315e058845e98ab) (w 0x8d262cc1350361 0x2cbc2c44c5b8d02 0x2cbe2c686188b13 0x31760a489370d31)) (q (w 0x81a62fc0bb04e1 0x2f3a630c2510486 0x224a631c13f028a 0x259a632c78b08e6) (w 0x2edc1a94c67815a 0x31ae18b835298d3 0xd52636c1110331 0x1e72637c6190662))) (q (q (w 0x15e44734c71827a 0x545e74c7391b2 0x4c00a875698eb 0x2cd263bc8d3001e) (w 0x318c4e98b35827e 0x2f32631c0bf18c2 0x10442d54c798292 0x31f6059869898f7)) (q (w 0xb4c612802f0185 0x31fe05880da805f 0xd52640cbe30bc5 0x14645414c83827a) (w 0x4c00a820c990b 0x81a643c559001e 0x11cc44f4c89802a 0x19dc35b4c8b8f2e)))) (q (q (q (w 0x32362bc860a8d6f 0xd52647c1210c85 0x1bdc3694c918286 0x312e0188c4a9927) (w 0xd4a64ac67318b5 0xc341a44c97848a 0x1dc437084529933 0x1ab635682c09937)) (q (w 0x32760d387b31679 0x1e824ddc1471375 0x3c3d98013002a 0x3c3ae4c9f8f66) (w 0x328646380150026 0x328e00a800f0411 0x329644c822f10a5 0x2554653c1650f9d))) (q (q (w 0x15144544ca98346 0x224c20888a29957 0x329e0bb8ca6995b 0x8bc60a8a4f068d) (w 0x2c2a527c30d0a8a 0x97c2c58429096e 0x16ac2f985ef07ea 0x293c15f85690ada)) (q (w 0x24ac4d785450502 0x1a8451386a50e92 0x1a86117830d068e 0x227a352c58d1681) (w 0xa0442f4a4f8122 0x18b438c4b0b909e 0x22f43168aa2995f 0x3c40d4cb1834e)))))) (q (q (q (q (q (w 0x212659c013002a 0x2160cc819300b2 0xb4265ac62d1241 0x2c0188cb7851e) (w 0x5b40bb87be9973 0x14a429587ec9977 0x32fe0b387c8997b 0x2fb642f8bed10a5)) (q (w 0x3306160894b12a9 0x6d2661c013002d 0x22d46594cc58292 0x54007870e9967) (w 0x296a663c8c30026 0x26542274a5b802a 0x102c2d449958582 0x2346604cc98b5a))) (q (q (w 0x332e04386989983 0x236a5e9cbd30cf5 0x17ca666c865045e 0x12442f140ef81de) (w 0x20be296882e999f 0xb0c15f804d1785 0x334e0b281ba99a3 0xeea66ac8e90b99)) (q (w 0x12442ef4cd785be 0xd840e183b88bbf 0x336e04d889299b3 0xa8603080570541) (w 0x257442f822f11a9 0x18bc4724cdd8586 0x9b417f4cdf8c66 0x2bc2136c0dd01b2)))) (q (q (q (w 0x2b45c54af186c6 0x2a2e10e8a8a99c3 0x338e0bb808d0345 0x2b42660c2811981) (w 0x7c11c4ad186e2 0x8da672c2bf0582 0x30ac2cf4ce78046 0x1bc0c74c2b8ae6)) (q (w 0x33ae0bf89c899d3 0x33b631f867f19c9 0x169a677c0ad0365 0x169a678c3850b8a) (w 0x2dc1684cf38e92 0x33de0c0830499eb 0x305a67cc1730c6d 0x20ec33d423d847a))) (q (q (w 0x149c0e58b069077 0x2c1e5538a9e8a4f 0x2dd2400c12d1001 0x21c1694b75810e) (w 0x33ee11282cc982f 0x2a7a67ec1290c6d 0x11d46494cff8902 0x2e7e0188b9e9927)) (q (w 0x18fa680c4b70bf9 0x137c59b4d038cfe 0x341e26181989a0b 0x34262a084e10929) (w 0x342e35d86ab1475 0x3436386864d1475 0x2bb2687c62b1919 0x141438c4d119292))))) (q (q (q (q (w 0x15b41fa858a9a27 0x10fc1ea458b8ad2 0xd1a21fc5e11402 0xd321b2c365044e) (w 0x33e268ac2c5033e 0x345e31f8cf982de 0x294a67ec12719f9 0x14645444a538502)) (q (w 0x17fc58145198a82 0x17bc68085f29a33 0x1a243aa85471a03 0x17ba68dc63f0c8a) (w 0x1c4410785470bf2 0x25c04986409a3b 0x7a424f85409a3f 0x2a8624f8aa09a43))) (q (q (w 0x178a21fc4bf087d 0x16ec5a34d23891a 0x28e22ddc5e10bc6 0x2d1e2dd8a39892e) (w 0xc72692c281071d 0x3b61c9838f01da 0xd4c612849b176d 0x2aaa18ec245179a)) (q (w 0xe5c3124bb79826 0x101c2cd4c1389fe 0x9cc56d4d278b26 0x34a624e8a5895b7) (w 0x16d2592cb250b69 0x12742f14d2b8852 0x1cec2da4d2d8b1e 0x1d546804d2f8852)))) (q (q (q (w 0x162a699c3111a63 0xd4a69ac6450e4e 0x255269bc32d0666 0x347c5c24d398136) (w 0x29362088a4c9a77 0x342269ec23b01f9 0xa043564d0983e2 0x34fe1b187c68d5b)) (q (w 0x2e126a0c2dd1481 0xb4c0874d438c82 0xb5c04382250576 0x351e17383bc9a8b) (w 0x1adc1d14d4986be 0x65a35bc31f0747 0xd7431f4d4b80b6 0xabc1548c0c9a9b))) (q (q (w 0x21742c688609a9f 0x1e1c23787949aa3 0x11c44484bdd97ba 0x166417d85e29aa7) (w 0x2dbc3d24d558922 0x8ec1694b6f9462 0xb7c4804d5785e6 0x328e0098ca29ab3)) (q (w 0x19626adc5051545 0x21826aec12b0c76 0x296a6afc78108fa 0xd8c3c04a5b919e) (w 0xee416e8d618f32 0x81c1a94d638776 0x359e21c84a09acb 0x1cd2411c8230ed1)))))))) (q (q (q (q (q (q (q (w 0x142c3694d698c6e 0xd6c641450b8a1a 0x35ae0bb87448a1b 0x18226b6c24101f9) (w 0x83a6b7c5570aa6 0x1b441b5836f0736 0x11ec3b489011ae3 0x8941ad83569ae7)) (q (w 0x1b226bac2c3077a 0x109427d4d7782e2 0x140c3b5871913b2 0x35e603c8194884b) (w 0x330e00780151985 0x35ee005800d0311 0x35e26bec177109d 0x44c0c84d79874e))) (q (q (w 0x3606088815e9aff 0x3592660c2dd1981 0x28d44704d658416 0x23244458d429b07) (w 0x19640954d4385be 0x36161ce87768cb3 0x361e1df83c1105d 0x362631782df15e1)) (q (w 0x35626c5c29f0745 0xc3448d4d598c66 0x7540ee87769b1b 0x3646097870a9b1f) (w 0x103627d840d09f1 0x228269fcd3f0fbd 0x31da6c9c85306c6 0x29726cacb6306c6)))) (q (q (q (w 0x6b26cbc3a7074a 0x5439e41ad8302 0x1f326ccc013001e 0x7546184d9b83aa) (w 0x21fc4944c318c6a 0x24a26cec8a5102a 0x367e41488c91116 0x368616b808701b9)) (q (w 0x19026d1c5010da5 0x2b826d2c17902f6 0x16dc51b4ae18502 0x2ab62828aac9b4f) (w 0x1f22151c2a31945 0x30e2556c875155a 0x8945eb4da9845e 0x1fe467187929b57))) (q (q (w 0x323443d4dad90ea 0x2382646c87310ee 0x23726d7c87b0502 0x1fa26d8c8770502) (w 0x21da6d9c8690136 0x252465446398c72 0x36b66d688aa9293 0x1ee26dac5451829)) (q (w 0x76c3ce4db783b6 0x3c40b4db98396 0x36626ddc0150026 0x11bc4904d999196) (w 0x36ee4538dba9b7b 0x1e22661c78f1985 0xb0a6dfc8910122 0x22b43c48dbf05c2))))) (q (q (q (q (w 0x370e69b80fc9b83 0x1bd60d186f51081 0x1e0a2fdc4b90bf5 0x684046878902ee) (w 0xf3c2764dc5834a 0x227c23887969b8f 0xfa45ec83f09b93 0x8646b643f18ac2)) (q (w 0x46c1eb87049adb 0x4c0078c888e0b 0x284e3278a129913 0x26c6d981771121) (w 0x1f326e5c1a50342 0x13b26e6c8910a0a 0x284a6e7c4cb07fa 0xfa449c4dd18af2))) (q (q (w 0x2fa65f4886a9ba7 0x26942f084351275 0x11e42fd4dd587d2 0x2a8c498875908ea) (w 0x17ee2bc864f196a 0x21aa6ebc46f0f55 0x376e3e48dd982ce 0x250a54ec12f1539)) (q (w 0x2d5a49ec2e1127a 0x2ed45e94b578af2 0x2abc48187ce9bbb 0x37862a287b69bbf) (w 0x9424bbc9770581 0x2c3a124cd650492 0x2fe46624251828a 0x312e62589ce998b)))) (q (q (q (w 0x17c06285d3139d 0x378e0a481b1036a 0x1e5a6f2cc4d1989 0x4dc4dd4a4f949e) (w 0x2fae2948bea9377 0x2002301c6330c05 0x78467b480183be 0x31be1bb8c6e99ef)) (q (w 0x2af24a2c6331289 0x18ac60345258a4a 0x27e662389f8957b 0x23ca2c4c5530b11) (w 0x155459248f38402 0x149e31a8526964b 0x16ea01ec2030079 0x87c5a345bb843e))) (q (q (w 0x26c629689b0968f 0x3442603c5291935 0x148c6ad4c9b8a5a 0x30a61e68c288a47) (w 0x2102292c62d0a49 0x41407f48418a52 0x338e2958ce281ff 0x2bc2688c62f1a81)) (q (w 0x311c21f4af18c5e 0x2d1e17c8b46887f 0x148a206c5290819 0xf2c6004d41837e) (w 0x2c6e5798b1a9803 0x328a6f3cabd1159 0x2cfc4ae4de9854e 0xfbc57f8a78967f)))))) (q (q (q (q (q (w 0x2bfe0b687d887df 0x6d402f8c511895 0x1e4a625c1490362 0xb861408db105c2) (w 0x206a6f5cc510491 0x14546834ded99ee 0x37be2708b369a0f 0x37c63eb816d1151)) (q (w 0x1a726f9c2450b3d 0x9c499469d8012 0x15ec4944df58ad2 0x15447949298afa) (w 0x34f610c8d3c80ab 0x2c4a6fbc1650721 0x29c2589c3e9091a 0x379c4584a7180c2))) (q (q (w 0x24c43fb4de79152 0x1fe26fcc7fb0ffe 0x3014167495f92be 0x32ec65387ee980b) (w 0x37f61eb8ad49bf7 0x7d26ffc37115f1 0x7d606f80db00de 0x1e82700c1dd17e1)) (q (w 0x76c3d34e0383b6 0x381e0f081d09c0b 0x2a566288a951795 0x6e409a8e010369) (w 0x382e09e89ce9c13 0x382255bc0ad156d 0x4145a14e0d989a 0x33dc39e4e0f86b2)))) (q (q (q (w 0x384e05681fa9c23 0x140c23c80971aed 0x32d44fe87450bee 0x1ec43dd89311546) (w 0x35de3d687a90f3e 0xeea6c8c1351b21 0xdc43dd468b8d16 0xdc46bb879c9c2b)) (q (w 0x35ac4544af995f2 0x2be46bbc8730fee 0x46c024810f0292 0x193c4b14af9827a) (w 0x190c23c8da29c2f 0x368e08e853b0a6e 0xdbc1b58555186d 0x302423a88ef11e2))) (q (q (w 0x1cfc4b18a6f128a 0x193c3b68d590d76 0x14746bc4c378af2 0x36413680431c33) (w 0x4457c8b649c37 0x14746bf83d495f3 0x29470d848b090a 0xc143ba448b80de)) (q (w 0x2d5c3fb4d7f98b2 0x1fd424587ed08de 0x35fc6dc89610f7e 0x7540ee81cb03b6) (w 0x14bc57c81b905be 0x368c6ae4d7f821e 0x192c4aa80970126 0x193c3b884250e06))))) (q (q (q (q (w 0x24c26aec1771ad6 0x30dc2aa85fb0bee 0x29bc23c8c0911de 0x193c3b68b570e7e) (w 0x57a2fdc57905be 0x43a61bc10d03d6 0x249470b4da38bf6 0x35743fb4e179c0e)) (q (w 0x221c410833f1c2e 0x22a407188731182 0x35744f38d589abb 0x43c6bf8da30e1e) (w 0x5c5ac88129abb 0x523a7c70b0e9e 0x14746bc8193074a 0x30dc08680410086))) (q (q (w 0x25843fa87bf025e 0xd6c3a781d11b72 0x14bc5ab8a1308de 0x6c23a7c5790372) (w 0x368e3d0870b1b22 0x368c0e8874f0fed 0x7540ee81cb03b6 0x35fc16f8d5d0372)) (q (w 0x3ec497474f821e 0x17ec3878d5d8202 0x17ee57c810f0e9e 0x2be60c081350f35) (w 0x2d9457c813d1b71 0x442fd81db03aa 0x36443d04d7f8e9e 0x28b41c84d9181f6)))) (q (q (q (w 0x1a543268a250586 0x19ec1ad83ad08de 0x77416f8dd116ae 0x1f5a516c0870396) (w 0x6d4516870f02fe 0x36440ea81b902c2 0x27ea516c1cb03b6 0x1fbc27d84f9096e)) (q (w 0x1bec41d827f0502 0x14cc237847508f2 0x37445ab8771075a 0x1fdc3f487f31bf2) (w 0xb7c0b08d7f145a 0x1d3c2fd81cb021e 0x1e545368d728bf7 0x10ac4a3850119ee))) (q (q (w 0x222c4148cb51546 0x22b432786bb1192 0x37723a7c877021e 0xc7c074839b1a86) (w 0x23746d88ae10726 0x1934464888b1052 0x27ee43b81770cf6 0x27ea245c1eb0915)) (q (w 0x22b46b58957012e 0x192c0248877021e 0x235c3a787fb0ee2 0xdc43b4474f8bf6) (w 0x381c0ef87950f72 0x251c5514a2d83a2 0x193c35d8a2d1a87 0x25c04989fa945b))))))) (q (q (q (q (q (q (w 0x28b43fd8d6b12ae 0x1dc43258877115a 0x5fc4a349fb8e7a 0x284c1b8812a945b) (w 0x1b9432d847f0afe 0x25c04986370012 0x1d140d1808d0136 0x192c2158a2d0ff6)) (q (w 0x20a43b88cb51546 0x27ec0b080e31116 0x43c19f874f0e7a 0x3842004c5fb11ae) (w 0x1f6c3ca87fb189a 0x6e40ea81dd0396 0x31f4004c5fb0012 0x36f46e68aa28bf7))) (q (q (w 0x194632889c68cb7 0x2a6404f84790a02 0x1c0c6de8cb51546 0x30c43eb474f8c9e) (w 0xb4411282d713da 0x117c03483d705aa 0x196c5f480b708ba 0x2a8c3b68a6f0a5e)) (q (w 0x2af232dccb508c6 0x1bdc3228901053e 0xdbc1b584b90da6 0x23bc4788dd11262) (w 0x1db4537873f0af2 0x27b632787591ade 0x25543a7801d1aed 0x221c43987f71152)))) (q (q (q (w 0x35bc23a847913da 0x193c3ac8cb51546 0x1243a7c7710c96 0x11e4328809e93f7) (w 0x17ec15a89fa8ca3 0x60432d45fb8012 0x11d423c89ec8cb7 0x31c24f6ccb51546)) (q (w 0x27ea6b9c11b0e8a 0x17ec00482b50cb6 0x196e70587a08bf7 0x2b1c09585e91651) (w 0x271c0268a150cae 0x5ec280895709fa 0x1d3c4548d770002 0x2a8c43988c1110e))) (q (q (w 0x11d43b886fb0c96 0x102c3fb8cb508f2 0x226405889d308ba 0x32d46de8463124a) (w 0xcfc0a180e3056a 0x17ec00489ed0e1e 0x8540a783828257 0x53e32d8d650216)) (q (w 0x1a5a32bc9ed0e1d 0x195c0808c9106b6 0x1efa095c12b0bf6 0x33a42fdc1d50396) (w 0xcb419781b9060a 0x72c3f6465784ce 0x1d3e1ad8dd08cb7 0x2c2232bc65706aa))))) (q (q (q (q (w 0x136c0e587f51c32 0x14bc4b081b90476 0x195a492cdb90bf6 0x19f44b08db9027a) (w 0x1fda32bc52f0372 0x19f432b89ed8396 0x76c6d146578372 0x6e432b81cb13f7)) (q (w 0x2a7449283568caf 0x6e40e88db9025e 0x195c0e889ed0e9e 0x195e09581b90012) (w 0x6040ea81db0f35 0x1fa23a7c0111c12 0xc0c0e583ad1236 0x37446dc835b1906))) (q (q (w 0x1d3e0b0874f13da 0xfba022c04502bd 0x6d40818c4d017e 0x1d3c0dc8149029e) (w 0xfbe004812b0cae 0x3742492c1cb0e15 0x4044f68db90a1a 0x195c3a783ef124a)) (q (w 0x380a095c12b0012 0x2f7465a43ef9c12 0x4fc0db89d3015a 0x4ac0048c7d0e7a) (w 0x1994066818c8a1b 0xe743278c311a26 0x1ee409a8ab70f2a 0x22b44a3839d16f6)))) (q (q (q (w 0x5840c088770fb6 0x1cf45168aa2819b 0x4ac004850d019a 0x284c1cd880e819b) (w 0x1aec1b88ad11706 0x35c41de418d8c9e 0x1aec065847b1202 0xbcc6cc40cb8c9e)) (q (w 0x6446bc80dd0222 0x32c3ca806f03d6 0x1404231818d0f72 0x20a45518cb509fe) (w 0x350c04388c91116 0x22b40bb8957084a 0x143643b87710c96 0x235a021c04301b1))) (q (q (w 0x30da286c7fb0a1a 0x149c6cc835b0082 0x35e40c98397074a 0x1ee43ca810d03d6) (w 0x140408d818d0196 0x22b44a38d6b12ae 0x192c464888b1052 0x32d421584ff0ee2)) (q (w 0x143443b873d1546 0x4ac46b80cd0ff6 0xe5c636450d8012 0xb5c17789010026) (w 0x7ac06c80dd0082 0x63406587b90f2a 0x32d427f850108c6 0x232444588291546)))))) (q (q (q (q (q (w 0x109432589571196 0x22b40c188770ee2 0x17c02c81610ff6 0x4ac06688d70012) (w 0x57459646578a1a 0x320c53c845d121e 0x32c3dc879503d6 0x118c0d1818d010e)) (q (w 0x2a8c65a864b0a02 0x22b40c18771084a 0x232c464888b1052 0x4040b080cd0ff6) (w 0x1cf407d810310ee 0x4ac46b850d0cae 0x1f6c70687fa8197 0x6e46db81d50396))) (q (q (w 0x26004812b0196 0x193c065c7031531 0xdb45da8cd0819b 0x228424587bd023a) (w 0x24144aa809b012e 0x234444788310ffe 0x239442682df11a6 0x21ec1cc839b0092)) (q (w 0x784182412b9162 0x192c06687990256 0x356433d86950ee2 0xb7c43d8c310fbe) (w 0x239432786bb128a 0x4ae00488db109a 0xafc2be8a3519a9 0x347c5da8739041e)))) (q (q (q (w 0x5dc4aa84250126 0x3343cc8e070ffe 0x38c468888f1062 0x1dc4325864f0e7e) (w 0xe641cd867b0d2a 0x21ec61887df1ab2 0x1d5c458884d05be 0x2446d88e50256)) (q (w 0x102c07584fc819b 0x1bc32a806b0c7a 0x9dc0658799013e 0x741aa8303158e) (w 0x24140bb89550236 0x111405b86990ffe 0x192c02480cd056a 0x356c3ef87710df6))) (q (q (w 0xd6c418888f1162 0x239432786bb077a 0x24a2065c00910f6 0x300c2e885030a02) (w 0xe6406588a108de 0x223c41889010736 0x193c39f870311a2 0x22c443d88e511b6)) (q (w 0xc6c63b40cb8012 0xb4432a828b0cea 0x20c4222809f1aae 0x28c02482b511a2) (w 0x36f4450409f8f32 0x255400e809f0257 0x1e6467b87ff120a 0xb5c17582e505d2))))) (q (q (q (q (w 0x22c46ad87df0196 0x21ec3b8864b019a 0x194204fc00911ca 0xe6c32240cb88fa) (w 0x143609f89d28917 0x17ac322857d0acd 0x2b1c256839b0732 0x13437584fd1076)) (q (w 0x1b4c4e38933009e 0x1dc437d84790196 0x1404490876d14de 0x192c4aa801d1546) (w 0x20c43b88d6b084a 0x5dc07188d1111e 0x14343ff88b10197 0x4ac47282b5088a))) (q (q (w 0x33443d809f0eae 0x27e00488e511b6 0x36f449083f31265 0x15145a182250ada) (w 0x29bc47388d111c2 0x255400e811b0eda 0x21ec6b587710c96 0x1404472801111b6)) (q (w 0x1f7c0c087ff0a06 0x27c4588aa30a0a 0x46c58040cd8012 0x4ae3a285271236) (w 0x1f7c1ce85051321 0x12b659a817f06b6 0x240668d5d0ead 0xad4065463d813e)))) (q (q (q (w 0x111425687ff0c7a 0x236c47288b114f2 0x3343ab810301f6 0x27e004887b013e) (w 0x1ffc6268cf70ead 0x7740e587df0f32 0x2404f81b903aa 0x27e0ef8c588013)) (q (w 0x32e10182050be5 0x2e2a066c06916c1 0x5dc3ce42038146 0x4f45558d730f4e) (w 0x1aec3b6875b0292 0x2d9465a84630c9e 0x46c0a48d76895b 0x4425680088c7b))) (q (q (w 0x19465798a78895b 0x1f843f5818d0f39 0x2aac3d346558fd2 0x4f431e86551ad6) (w 0x1aec3b6875b0236 0x2a8c28185010c9e 0x1f5a31eccb508c6 0x65c3ec87dd125a)) (q (w 0xd6c1aa8267065e 0xb5c48083bd072e 0x117c168805d07ae 0x2dc066822508ba) (w 0x118c31e86511686 0x2a8c65a84ff0a0a 0x193c35d8c7d0022 0x195e1b78d468cab)))))))))) (q (q (q (q (w 0x12b625686550011 0xf5232ac2dd12b9 0x1d3e53e86659056 0x2aac33284d10f4d) (w 0x50c40f8a7914fa 0x1c0c35d853b08c6 0x24438864f0eb2 0x19543ba482b9016)) (q (w 0x1f5433246558f6e 0x2baa494c4d1013e 0xf3c53f85b90c46 0x24a46e781fb07a6) (w 0x50c34c81d1015e 0x24a6268866487a7 0x1eda499c7f50f3a 0x24cc57088c71252))) (q (q (w 0x3dc53e83d31556 0x207c4978a790606 0x1aec297814f0286 0x20ac33d864d0eb2) (w 0x141427f8009095a 0x1c0c29d84630a6e 0x29fa1e9c10f0c9e 0x11641e483d1086a)) (q (w 0x136c332482b9276 0x2aac3d3892989a2 0x248435d875908c6 0x264600488710c9e) (w 0x11742a68ac1083d 0x24cc4aa80871722 0x24ce286882b14fa 0x2f8c50aca5f0779)))) (q (q (w 0x383c648823b06b6 0x2aac4998a79020a 0x1d6432584630286 0x193c3b889210d76) (w 0xf4c004814f1322 0x120c33243d3895a 0xcb431244ad879e 0xb3a198c2670662)) (w 0x1eb2499c2f50476 0x118c5b2813d1556 0x193c3ac86bb1242 0x9918012))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,614090803521052000414520320094),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(20,515043509127709532471063355532),(21,109962371203209),(22,109412682498185),(23,62266173752288553118916752),(28,7637699726526800527495),(29,3122240453370060352856836095339397995703648263),(30,2028404386284037923462673126735878),(33,62871558931738411075223692),(34,455612715245090992391564951686),(42,247610677356250354299502420008),(54,1032476148866230692937556271121),(66,544755279439118145865691332752),(79,824246153520562329),(101,203417369329699),(102,114363102224523),(105,1121528809910419486),(118,52174511276858908223245567086349860904),(119,13651108582381641228307),(121,544757696257681158551681302668),(126,101167352152230),(127,8597218682273772396691),(132,136353267253343),(133,92918531571846),(135,11677712430),(149,3711997899438232128721751426457626),(167,1116993322700849286),(193,10604478619),(194,1026944424327389391),(198,1427412406487327687495065950492899007518736409),(211,1835103),(213,1072111691360620170398830813226),(214,5866771764703841624203),(221,86441664338046867269173273),(230,927821796849270879),(232,824246703410593939),(250,4543774787472882811956385713053832),(254,80273610948643),(257,1085463728873414795),(259,91819019944070),(260,94018043199622),(261,98416089710726),(262,124804368777350),(263,14905419600110310195234),(264,1085492869623087313),(265,95117554827398),(266,99515601338502),(273,194621209362531),(282,10846928735012546469894),(283,10847144907794660253702),(284,10847144912192706764806),(286,1121523315976298665),(292,8523224525001234464906),(293,8523413684433464967302),(294,1035923583082487942),(295,1035927981128999046),(296,824246703410520199),(307,12081062034),(310,594274089419844137426158207116),(312,1085481323139809415),(314,70124486732194071539032209),(323,10994520702001000833034),(324,10994736874783114616842),(326,11678351531),(327,11544125578),(328,11678343306),(336,584376614251204040031361687691),(337,1026919682966642856),(368,8855085706165807865899),(374,2271877479334687806636249575604240),(386,720663361889640587),(389,113261912252470),(393,11289668611578937106450),(394,282280554095039643588122443794),(396,136355885252788),(398,1040432681274704047),(408,129757137494162),(434,11437526291494759424041),(464,13651113095330943262770),(465,247606446115881701997610811420),(468,103915929870492),(483,14794739153262386675778),(489,337598327002512055591107048294147573899296),(494,1468216364308684806),(495,136905372836068),(496,132506990543049),(498,1121528813870399654),(499,136904701657289),(503,453138950749779537500002066465),(504,1117024664487215311),(509,132506990485703),(512,1121528813870252208),(514,1117024664621293736),(518,57491443542417847953778846112267059206),(521,503678057627796674783938580335646133010491),(524,12175328513094859710474),(525,12175328519691929477130),(530,38689205319406831163146266),(539,132502963167313),(543,132505983910064),(554,38687655585709916623675414),(579,123157516910649),(580,8892357580805170086086),(581,123616354679162591376637986),(586,1026944424327389329),(588,113259898986520),(589,96768768532615),(597,1522266157712302098),(598,74962293182703809349656776),(625,136904500150425),(626,1121521666642018464),(629,15302631633),(645,123314123386407213708361757),(646,7637776301465502171283),(652,9187505493131415257245),(654,125359158263965),(656,1008927826257715356),(657,576514084724539421),(658,12987052816778052313120),(659,53330340937759),(675,194620672491619),(676,194621209395299),(677,227),(678,136355079839911),(689,132506990485680),(695,128106460790951),(707,13282160193960348811304),(708,297137347494716228791800496162),(709,891425031574052344718489354278),(713,136904768413877),(717,1080992019110232232),(718,1117020816129196200),(719,9150666051479267508390),(729,269902968788123804504984715298),(730,1639371844329504812),(733,9187564032779745624237),(735,131957301805227),(741,4169450606599229530144),(745,127007485812883),(747,15906513073),(751,8892393620597305114769),(755,4206317070399232958482),(760,1878064824006098994),(765,86871888371745),(766,1675405039931916340),(769,1657386792259280913),(788,28455207006),(795,14351864145614343323654),(796,1080943079298834479),(797,14499438098204019736582),(798,328070420728735687272381575690431249473568),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,4722789852024635015190),(804,38689795660247137419395104),(805,3514655),(806,3547451),(807,27717009502),(808,1035941174060400774),(810,91279507839653695482691598),(811,11806492734449621663761),(812,14462490561363849658374),(813,927828391167115297),(815,3449113),(816,3514649),(817,3186971),(818,74962293182703809685225672),(819,3383583),(823,1117015865104793657),(824,3547423),(825,14499591230488700059682),(826,14647165183078376472610),(827,14794739135668052885538),(828,1121523315976560841),(829,28992077918),(830,788217906391629963),(831,3186983),(833,3186987),(836,3187043),(837,38687840053155602192711712),(838,4169450606595873783822),(839,15503769766),(840,20335034462),(842,3547439),(843,38690090848694061817593888),(844,100615985512590),(845,3219763),(846,1338782651207984607975840436797446),(847,3383607),(848,163354646046384696539016463816118745096239),(849,38689205256349839109177376),(850,75264524642109965081100456),(851,3547447),(853,3383611),(854,32340979549718945017839630),(856,1121526065158389941),(858,932333094467453063),(859,247606446115877198397983440924),(860,80273610948675),(866,3547457),(867,53332622934041),(868,2028448957264014187361744988487686),(869,3252597),(870,14647165200672710262850),(871,3285353),(872,14942313105852063088706),(873,15052993570294320398402),(875,3187019),(876,3318091),(877,3023183),(878,2941263),(879,3481935),(880,3514703),(883,100067437764751),(885,3187027),(887,1441249196128010272),(889,61479228978961233119319965065135325250),(890,2170450588126765901213887908495374),(891,15089945614031377539106),(892,32342381650910976496230442),(893,3514715),(896,80273610948709),(898,5570617367),(900,316946806048821131826218532896),(901,711649014735487006),(903,1035908187906162790),(906,13892763783),(908,4722803383716721328160),(909,1067478470241165512),(913,80273610948722),(916,3383659),(917,3416427),(919,69823878608786598065922194),(926,1080944184179867760),(928,284754923200821343185275166746),(929,1085495067773632685),(930,4722789838828884672534),(932,3481963),(933,35063092006408789468790858),(935,74962293182703809685225679),(939,1116972981198831736),(941,3449209),(942,80273610948714),(944,1121526064352821429),(945,114363102478407),(946,299610204852851035251579002905),(947,8892393620597372199057),(948,11806492698715896414225),(949,27918336094),(950,28186771550),(951,11806492700365767835677),(952,28723642462),(953,23287824478),(958,720663361889706126),(959,932356736584630410),(976,684627416971264024),(993,1085489020191482032),(1009,1441249196128043040),(1024,716158662683549838),(1025,1002761658545695085601533558850),(1027,819735405792378934),(1029,80273610948666),(1031,2454431560583041301546289728946210),(1033,927821796849270862),(1035,80273610948698),(1037,1008886590141939808),(1039,1035943925054292115),(1041,4722789852024097996817),(1043,132506453811409),(1045,9150670554527931424966),(1047,23879015370781403396653070),(1049,2974031),(1053,4722789854223926640666),(1055,927828394320977935),(1056,12765628834750780792858),(1140,1639370194860736556),(1141,95667176218673),(1142,13208413748962376736809),(1143,196819561537603),(1144,196819561537571),(1145,247605539200129040543652315146),(1146,113813011112078),(1147,1116971880479072305),(1148,127007553347788),(1149,3383655),(1150,2629919),(1151,9150621011627119288416),(1152,576512433376854048),(1153,10551947470165694996502),(1154,10552654589738923859990),(1155,69519986919883712622649478),(1156,3088705),(1157,11806425166162566578193),(1158,1008859099196284955),(1159,15302492313),(1160,3383599),(1161,193520556703775),(1162,1693419988130340967),(1163,126450682552347),(1164,3088695),(1165,4722789854223926706202),(1166,576527280542302264),(1167,4722789871818260496410),(1168,576514084926259232),(1169,11806425166162566520849),(1170,5829828728713110102049),(1171,8855148803293056737310),(1172,9150670554529273610393),(1173,3481959),(1174,38689869460746878073749542),(1175,8486326530506415587462),(1176,544999334170386526),(1177,1085468127255675049),(1178,74962256293719262832951494),(1179,8486326528305781686415),(1180,1026937277166174350),(1181,114363102494918),(1182,38689795660254835544285201),(1183,1026937277300465809),(1184,11142297321521979711530),(1185,111225898279992691517685777),(1186,1441214006924009504),(1187,1080949679992873053),(1188,47152829754824210172338190),(1189,2482463),(1190,1080949679992578107),(1191,96719821529831565643153440),(1192,108205613165563492789141574),(1193,12987016787982039588881),(1194,10551947470165694996494),(1195,10551974509357457203214),(1196,1630427866859126826),(1197,4722789847075960176654),(1198,11142315338119512449038),(1199,11142617133720371707918),(1200,123155906691105),(1201,15200662105624205197344),(1202,113812808974426),(1203,1013397337400287374),(1204,1396182408629731366),(1205,16443138194),(1206,936862535705477259),(1207,29922832695026112912244742),(1208,132506722082992),(1209,83569394008097),(1210,72846267160992591470190726),(1211,232747236229669978938445873166),(1212,10551974489564368805902),(1213,2629947),(1214,1085497268139466959),(1215,12876277769596593307714),(1216,1044962122311065775),(1217,87971601793177),(1218,123705729687694),(1219,114363101986891),(1220,932341340871843994),(1221,123705729695897),(1222,55011991501149145550733358),(1223,3514721),(1224,2765605494804984437306796562975189484209651744),(1225,4722848418062922276878),(1226,232756908816962640674497576974),(1227,3449143),(1228,38689205310399632243949594),(1229,3416379),(1230,15033442362),(1231,15033442394),(1232,716158662817660986),(1233,1026944424931369167),(1234,127007553347786),(1235,1026944423991443609),(1236,125359426871496),(1237,716150961873731630),(1238,15503843494),(1239,3481903),(1240,4722722293080878473238),(1241,67705712620638843091812430),(1242,8264857495984155508782),(1243,38689426680315922522431502),(1244,87971601817747),(1245,87421308977176),(1246,2547999),(1247,819750800968704143),(1248,93698170950993854387904562),(1249,1040432131183337622),(1250,932341891634380959),(1251,14315123807345938333762),(1252,720663361889706131),(1253,927828395126538267),(1254,3579091739246187642912),(1255,824241204979908742),(1256,788217356300238987),(1257,932341340804694166),(1258,2892111),(1259,1085492869623161041),(1260,3416411),(1261,136350046101534),(1262,2744607),(1263,132505111470256),(1264,16644833409),(1265,62871780463815627778539664),(1266,1040432130981970062),(1267,126454307012669),(1268,10469916733),(1269,136350046027871),(1270,1035914782559707169),(1271,72846340947973834312122568),(1272,711631969956159518),(1273,86868331618334),(1274,1008869545362612320),(1275,923333041904107668),(1276,9150670557827942449320),(1277,3712077144829858135273483486371870),(1278,4722789838828884639758),(1279,16711983288),(1280,16174882992),(1281,3481969),(1282,3449203),(1283,716158662750707862),(1284,87421711761561),(1285,2170465435547780508135207559380998),(1286,1035927975893524519),(1287,113813010628743),(1288,720663362091008147),(1289,576527279736995896),(1290,96722957944763333330010144),(1291,113812742193233),(1292,38687840102700146432933914),(1293,1080950782457413659),(1294,123709823721632),(1295,2028404384168011861222355525255174),(1296,13577380161132188794897),(1297,13872528070710057934904),(1298,644057631560024080),(1299,3416435),(1300,11142315338119445266446),(1301,136346555850807),(1303,127008761307302),(1304,136349642858551),(1305,1445688469694529562),(1307,1121528814205984976),(1308,1085492868750647441),(1309,11585073225236054728730),(1310,13577312604388730871887),(1311,72846488503903778604712080),(1312,11806492734450561318944),(1313,13872496541113814605880),(1314,13651108582383788974135),(1315,16645005492),(1316,103915594293390),(1317,8523413689381267292294),(1318,109411771653779054783848495),(1319,927820695726317583),(1320,72846045714492562034884760),(1321,38689574254271261716135983),(1322,13355960682153647882282),(1323,163425616307353245215308726278),(1324,1085497268072218825),(1325,98967590600818),(1326,98967590600762),(1327,132506722107441),(1328,788217906391597191),(1329,127008760782983),(1330,788217906391621767),(1331,125359158288584),(1332,1966209),(1333,131953073455153),(1334,131951059410991),(1335,3449191),(1336,1040445326933450891),(1337,770203507882049675),(1338,14094229639),(1339,114363102478351),(1340,1035943376841785478),(1341,936862535503962271),(1342,1695945),(1343,74962293209726508034818248),(1344,134705476894920),(1345,15302664396),(1346,115462613680263),(1347,1013430876397363357),(1348,136904500322508),(1349,136351858401432),(1350,1697914241036337190),(1351,299615645498852831775424970790),(1352,1914089222441615402),(1353,1085491219147604166),(1354,69519986919886462005698694),(1355,15369617503),(1356,12987016787982039646225),(1357,14094508182),(1358,828762948898070675),(1359,125359426732185),(1360,1085491220019650705),(1361,576514084926357536),(1362,38689094571355955815170065),(1363,123708816728209),(1364,8412526042313250930856),(1365,113650834045464184061427737),(1366,104577839217715617928265759),(1367,86441664356061815668711446),(1368,127007687565462),(1369,114363102093451),(1370,123616539322239865447612450),(1371,788217356233130129),(1372,792729752087707787),(1373,1085494518957400233),(1374,13577348635934797389872),(1375,1035925232752582790),(1377,932332544376094859),(1378,87421510402081),(1379,4722789853673566847002),(1380,114363102478471),(1381,1013397337668788374),(1382,1121528813870244045),(1383,8486331036855090659496),(1384,1441218407722090521),(1385,2150183021712667094620374800023562),(1386,13208413754460270772294),(1387,824256049930616982),(1388,950360688727310483),(1389,1040455771153162409),(1390,1121523315976364201),(1391,1630361895557636173),(1392,94904624852840169098043423),(1393,114363102494921),(1394,9187577558973266985127),(1395,12765561280205473407007),(1396,74961665912330613857763511),(1398,10551893412126692425745),(1399,11806425144171730042905),(1400,544987235649716256),(1401,1728658),(1402,8117414157133615824923),(1403,1445725857251131448),(1404,55314223010125689078906904),(1405,8892393607397393236000),(1406,9150593976839779360917),(1407,702619822093459483),(1408,100615380738099),(1409,1085492868750647503),(1410,53199119357155448965939336),(1411,1026944420635943057),(1412,810742502202261534),(1413,100059182391339),(1414,2271889873848535090615370251567138),(1415,720663361621205127),(1416,134155184078957),(1417,596756922740577782380224561296),(1418,113261375381550),(1419,3039579),(1420,544757697290793403921059741836),(1421,9799065735),(1422,901329760518984575619112189995),(1423,1666456664415027250),(1424,436899195593818141),(1425,931039717589282765553613455432),(1426,33853944681719847509622818),(1427,247616118703174372530829410332),(1429,115462009725063),(1431,1121530463808970936),(1432,127008761258150),(1433,1855553418979311648),(1434,828762947421692051),(1435,8892357587952868163744),(1436,13651113095329265180691),(1437,1085492869623152800),(1438,15302664413),(1439,747764146627912499816143650863),(1440,8560329705972183711912),(1441,100616455241874),(1442,127005875232903),(1443,1121528812594897041),(1444,16711975116),(1445,1121521666642026703),(1446,4722888963654916227154),(1447,13761568335255637671942),(1448,1121531013564825808),(1449,824246703410585742),(1450,9187564044322335940742),(1451,38690090848697360352673840),(1452,932332544577454225),(1453,127558852821199),(1454,112443752355270242096283730),(1455,16616688715104353167133541411229655046),(1457,819754099772031030),(1458,8486326528305781686406),(1459,13208332681419164295238),(1460,13355924648406880313355),(1461,127007485771922),(1462,6715331001493094449206),(1463,136351656902713),(1464,819742553489719320),(1465,94018647244934),(1466,96768767647759),(1467,1026934524561440903),(1468,1360149213027319846),(1470,123615100291544634567647238),(1471,14315123789751940145186),(1472,1026944424931295389),(1473,11806492700365566509081),(1474,14905419600110645796898),(1475,1013430876330262673),(1476,55011991501157942717718582),(1477,1085463728873414798),(1478,1085463729074946190),(1479,8486322025257252274310),(1480,96218408665226),(1481,1044962122311000233),(1482,1013397337870123150),(1483,936862535235526815),(1484,62871485144761566481203340),(1485,932341891634348177),(1486,8117414157133615882380),(1487,1049465169229701263),(1488,1085497266528559277),(1489,62871780391747587306209334),(1490,10551947455322220896270),(1491,15369437304),(1492,96218677100583),(1493,114363102011527),(1494,1634898480936575074),(1495,13651113095330338922551),(1496,9150670557827942441133),(1497,38687840102695747849551898),(1498,2089335797133173826439968242941962),(1499,7626978365440674266033266878578713),(1500,788223404419432497),(1501,1040456872140914830),(1502,8486322025256245641350),(1503,1121496924475826326),(1504,932353986262196362),(1505,16616688737389691836617105506075492358),(1506,96218408771726),(1507,125358487232654),(1508,1026934526239301767),(1509,824250002012627091),(1510,1040432681274695830),(1511,788210208669253766),(1512,12416573609),(1513,4722789847626051567654),(1514,87421443252359),(1515,11437499272096421175334),(1516,15369625702),(1517,1117025214175502509),(1518,1080977169931051089),(1519,129757137567861),(1520,519997082931830383448633237642),(1522,8892375604000980631728),(1523,824254949143756935),(1524,123155772055610),(1525,12322906976431257542726),(1526,827006212637382408263510179854),(1527,8301958174457740894356),(1528,788217355763310608),(1529,824246152782233734),(1530,100617260753031),(1531,1121523315976560825),(1532,824246152782291087),(1533,510083890325488161882828259462),(1534,8486321992267675230262),(1535,6457072074813548388382),(1536,1008923428546789520),(1538,96768768704678),(1539,4722776353871411855374),(1540,13577348635934797389871),(1541,8892141388778314014750),(1542,1121528814205984944),(1543,136355549880488),(1544,16108036281),(1545,134156257042493),(1546,13355929156955920621615),(1547,96768768655375),(1548,111611034689682),(1549,1013423729169260689),(1550,1099008064873668765),(1551,436900844592824345),(1552,1080981022584717456),(1553,1103483076057931942),(1554,96768768655499),(1555,9003092095590183960748),(1556,15101141145),(1557,74962256293718159898493070),(1558,6457076581161753460870),(1559,716156463526002742),(1560,436900844861259805),(1561,1582191371073917348503010435743750),(1562,752189109372567687),(1564,13208386729564038815782),(1565,153825742750172195952898288667683769876514),(1566,7600761199081552486428),(1567,130303940485286),(1568,15906463915),(1569,68915560944106289157628051),(1570,1035941174060302419),(1571,16175112368),(1572,614091105974070521880817033383),(1573,101167351988383),(1574,824246703410618515),(1575,824252750187544710),(1576,828762947488833683),(1577,720663362090942603),(1578,788217906391654539),(1579,936862535235526801),(1581,14462490573459618586630),(1582,8486326528306385731730),(1583,1085481323139948679),(1584,6789226074074862731402),(1585,7637780809464249835658),(1586,8265069165717538734161),(1587,1013406134097330321),(1588,6789226069126523469958),(1589,828762948898177171),(1591,1121523862846480534),(1592,824245603361079320),(1593,1117019159076413545),(1594,564555066033151200969620537478),(1595,1116991675178483832),(1596,1040432681274695839),(1597,13355924648408021327914),(1598,824254949747802251),(1599,62871780364736984255660168),(1600,9150670554527931170984),(1601,101167352135833),(1602,125359426871453),(1603,124806650757288),(1604,1026919682631073959),(1605,927820695726858321),(1606,931005871798895127404382470200),(1607,1012654900665982928595003260938),(1608,101167352135827),(1609,18777373921608059924081185396179214370),(1610,2028374673607142817089751238328326),(1611,1040432681274720431),(1612,11437499272096421175318),(1613,4722722284834474115089),(1614,121506236194840),(1615,810742502202212376),(1616,98967590600810),(1617,1026919682631098536),(1618,8486430115490425069607),(1619,85765866643483),(1620,86443951909967786085179406),(1621,1035891143395270746),(1622,1008919573410086987),(1623,4464548966684787605536),(1624,1008872844635635744),(1625,1008905284121591904),(1626,544988887534665760),(1627,792729753228525706),(1628,792729753228730503),(1629,711654509138894875),(1630,113260301639771),(1631,702611573541429275),(1632,32342123247850964247633937),(1633,810742502202146832),(1634,824246703410528401),(1635,1035926881885814886),(1636,1630433370859986986),(1637,100615985512463),(1638,9150620988537844391975),(1639,1085495067438088337),(1641,86441664356074460052430873),(1643,11806492730052850343968),(1644,11806492700915456532505),(1645,8265069139324829949967),(1646,91282385702865980080119822),(1647,16644964481),(1648,1085463728873529489),(1649,86441553675605619815735313),(1650,747804643539490373091471999016),(1651,10847144907794660253719),(1653,720663362091032723),(1654,411078048925814595148352666896638757109794),(1655,788217906391629969),(1656,7342512083313423121744144143638577),(1657,1914089222441812010),(1658,932341891634380939),(1659,87421711687819),(1660,117570471193471488694116358),(1661,792729753094307879),(1662,117570471175457090184601610),(1663,1026944424126046361),(1664,112443752355270242096021554),(1665,10884029392041627942946),(1666,9187564041576979857568),(1667,8301994203254759858316),(1668,1026944424863801489),(1669,11843327642267988451354),(1670,13023919262985399754778),(1671,13872496542763753201720),(1672,11806461172968749006865),(1673,38689205319406831364472861),(1674,6288294709540321106910483858055195),(1675,16616688732437931716369072554770653190),(1676,9187582063122516156623),(1677,503637843795665278203456558679590902759458),(1678,549957784193497929607120731413282958934050),(1679,122406174417886809864421391),(1680,1085491220019667089),(1681,1085495068646301872),(1682,11585037196439035723823),(1683,9187559539074045223080),(1684,1085497268072161425),(1685,1639371844329496620),(1686,1085494517279621265),(1687,1837530227933798444),(1688,123324084731801904668377138),(1689,1010270902122921203043815292947),(1690,487304290122605574901487157182466651111458),(1691,103916131229862),(1692,86441553765684210439553055),(1693,2028404384168196360188290884845583),(1694,101167352111273),(1695,1116992773615460380),(1696,576514084724531229),(1698,51680335159311),(1700,11806492698165737947153),(1701,66497856824778177679360139),(1702,117269494108169190139822114),(1703,1121528813870096557),(1704,9187527987483609186358),(1705,927794855592730641),(1706,1121528812259319953),(1708,508958438966288416),(1709,4722803383716653826077),(1711,8855256889684113629238),(1712,1116992772810154000),(1713,792356585258722914493660520480),(1714,828762946549137542),(1715,8265136755452319170704),(1716,13466420430076284846086),(1717,38689094625413994817773590),(1718,127005942538409),(1719,206716776947813),(1722,6491118844266153752427700827717646),(1725,10604470407),(1726,819705163584626715),(1728,55617266144289887205113992),(1729,136351119769643),(1730,702640710801121296),(1731,2914887322415409610766),(1732,4464621024276342235168),(1733,269901153960467280018316476444),(1734,38689869402176441069002778),(1735,85771571437601),(1737,1117005969499996217),(1738,9150404814659709632569),(1739,103915124400186),(1741,927827291655487521),(1742,27203930336646697224339496),(1743,594245071879327059109264850984),(1744,7674566190327541407759),(1746,122407096840672632358789126),(1747,1121528813870252237),(1748,108203104088588605979025455),(1749,11437733490063571353655),(1750,86444025922149904976044064),(1751,136347495292971),(1752,131948911910955),(1753,927828388549615631),(1754,109412029912708484048576559),(1756,86871619936289),(1757,98967590600794),(1758,4722875442960160907296),(1759,927820694115704847),(1760,91282754745880577390796838),(1761,103916198355110),(1762,86443509188103419986173974),(1763,1117015866649149592),(1764,927820695726727249),(1765,708163967980542162142658551830),(1768,4722911480553876996152),(1769,1040456872476926094),(1770,1085494517749637296),(1771,7600743167640612773912),(1772,31887917817883),(1773,85765799534619),(1775,86443951909967786085179414),(1776,684610372191936536),(1777,69822218374790119299350662),(1778,824246703410618513),(1779,111230326070596805665177648),(1780,1067478468093370536),(1781,8523224525001301680266),(1782,67705712670180088998838368),(1783,8892357587952867737753),(1784,1035913683047768091),(1785,74962256293718160435437736),(1786,59485062437019639940388342522091995207),(1787,11584825526706189361181),(1789,86871888060443),(1790,13208765039629923311714),(1791,4464621029223607566361),(1792,6457076578413041164321),(1794,83569393745953),(1795,6752224489640446550161),(1799,116010759012502),(1801,67706302984011993777897615),(1802,83571004817465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207c53c8a7d14fd 0x2449084630286 0x15142d385ad1322 0x1dac39588ab0502) (w 0x21ac45488a7021e 0x12b44874991915e 0x28b609e865114fa 0x1d645168bb70f59)) (q (w 0x229c004864f0d76 0x288c0c687ac945b 0x2a8c1ad837515be 0x15146dd831706aa) (w 0x2f6c14788ab1266 0x193c3b587590e56 0x21ac454881510fe 0x264451681430022))) (q (q (w 0x6361e98009115e 0x2d921e9c10515b1 0x2acc3284991903e 0x61c49084630292) (w 0x6040a74a35831a 0x19420a7c18d146a 0x3064004845d0c7a 0x118c0c6818900be)) (q (w 0x53e516814f1242 0x285231ecd530f11 0x32441ac835b0a9a 0x193c49086bb08c6) (w 0x3ec26581010012 0x53e0c6814f0206 0x1dd2042c1f90109 0xc140c6c1dd03b6)))) (q (q (q (w 0x6c44fd81b9026a 0xc160dc819b03a2 0x1fb453e849114fd 0xa042d685ab0822) (w 0x27cc3fc87e9182a 0x1dac39587ef0fea 0xc144b089ed0396 0x53c004852f021e)) (q (w 0x7540ed8af893f7 0x28560dc805f036a 0x28540a48907139d 0x2aca516c9fb029e) (w 0x258449286510922 0x241c6dc813d0a5e 0x27ec5168db9027a 0x1d3a483c14f0012))) (q (q (w 0x151463d474f8922 0x27cc63d87ec93f7 0x1cac0e587ef0ff2 0x9dc06e84910ed6) (w 0x6e4101806f0146 0x258417b89ed0bf6 0x12942094a2d8a5e 0x27cc3f68a790822)) (q (w 0x1cac268874f0ff2 0x1db43b58a0513b2 0x2494097852f12c2 0x1ff43fa87ef1b72) (w 0x27b451681cb0fd2 0x240a78907060a 0x6d40568d8e8827 0x28541f780fb02fe))))) (q (q (q (q (w 0x2ae449243ef8372 0x57405880de8e9f 0x132c53c84d112ea 0x177a4bac2f71922) (w 0x25d41ac854d0aba 0x40c17b84cb14f2 0xbdc3a7810101f6 0x104c1f78db912c2)) (q (w 0x241c0a781b90a5e 0x72c3fa414f8012 0x1d5c63e8c5c87df 0x360c1604413829e) (w 0x1f7a2efc84d05ba 0x177c3cc81e11ab6 0x22c4182867b0d2a 0x4fc0db808703a2))) (q (q (w 0x24822efc14f0826 0x2b4450879908e2 0x4fc0db85df0a1a 0xc16182814f0826) (w 0x23846c1840b14a9 0x1e64450849108ba 0x255c6718d39010e 0x1dac325872b10f6)) (q (w 0x72c00488b10ee2 0x236c42683050ffe 0x24b2209c14f11ce 0x2f1c11284cb07ae) (w 0x23846b5811b1686 0x1d5c46d88d3016e 0x23822efc87b11ce 0x1e64101827713f6)))) (q (q (q (w 0x1dac325872b15da 0x5dc2ef88a10ee2 0x72c46d88b110f6 0x104c3ab83050ffe) (w 0x177e0a788e70012 0x31dc4878afd0109 0x29f44998b8b095a 0x1f7c5ed8087051e)) (q (w 0xe5c1ce84ff12ae 0x1dc40958aa30c96 0x440e588d30a5e 0x104c004887b02ee) (w 0xc143ff88b10bbe 0x2c041c84085829e 0x1b0c35983b90257 0x13f420888e08827))) (q (q (w 0x29e4252887b02ee 0x22843b886fb0286 0x177c18287ff010a 0x6d2042c14f1162) (w 0x61c6bd830583c6 0x177e006800b034e 0xd6435583031a49 0x1a2c1dd82250d76)) (q (w 0x2242355c2810c4e 0x14b665e87ef0a5a 0x2e423a7c39d0d55 0x242a05ec243017a) (w 0xdc4313857915ee 0x22a429587f6920f 0x52c38a852c92eb 0x1fd429588a68e2b)))))) (q (q (q (q (q (w 0x52c2ef8698942b 0x22a429488988bbf 0x28d60068b1a945b 0x22722efc7150bbe) (w 0x1e2238ac8ad0a52 0x2fc5e74a558a52 0x1c2c29588169583 0x22b429587fa95b3)) (q (w 0x20f429587e495d7 0x1eb4295879c8fcb 0x2bde08b8196907b 0x21ec470874f0fbd) (w 0x242c6c2878295f3 0x14ac3fc4afd8772 0x14ac3fe4b1b9156 0xd6c5474b29915e))) (q (q (w 0x4147078355044a 0x13342bc84c70962 0x50c56c44c7834e 0x14b42ef896d0996) (w 0x1d641b88a4292db 0x25b41eb8ad511f6 0x28542968a83030a 0x69c26b883d099a)) (q (w 0x2ca458d8545098e 0xa041c944c792ea 0x131e2638aea907b 0x69c26384d513d5) (w 0xd6409a8382898f 0x42c103820b1aca 0x1d3c3d3410b842a 0x20da105cdff0f6e)))) (q (q (q (w 0x82c4d587a30eca 0x1e6c6ff87c48417 0x2be4426420b8416 0x279c35588448ecb) (w 0x2122355c8d510e6 0x237443b87db0e9e 0x11143b286ab0416 0x24bc18180af14d6)) (q (w 0x78c26381490bbe 0x14340e881b903ce 0x82e26381a70d32 0x8ec5458301196d) (w 0xd6426b80bf18ce 0x82c0808b35125e 0x5242ef89cf034e 0x82e0d384d5098e))) (q (q (w 0x19c5b2853f14f5 0x4405a8699036a 0x177c0d381490416 0x189c57e420b898e) (w 0x1afc3ad8a428d57 0x1d3c26a81088e9f 0x78c51681a70d56 0x319c1ad81d10372)) (q (w 0x194440f83d30206 0x82c38a814914f2 0x7462ef81a7098e 0x1334105c4d30cc9) (w 0x1234355c4d5098f 0x176a3b2c1a70e9f 0x1d3c3d1c55b0aba 0x7443e2c1a7091a))))) (q (q (q (q (w 0x21a4294886a906f 0x69c35581d09093 0xf82355c837152e 0xf860d389a90c42) (w 0x1aac2498a971505 0x7460d381d1106e 0x132c17e8a8b07a5 0x3441038b13027e)) (q (w 0x28bc55d82451baa 0x299c2a589351676 0x18c26a84d709a6 0x2f644d283e908be) (w 0x7442b085df034e 0x1b4413d820e840f 0x1e22355c87d1136 0x1aaa41bc52908e6))) (q (q (w 0x8042948a230bf2 0xb0c15f8dc1149e 0x160c2c28d6f0c1a 0x1aae38a86270c1e) (w 0x15cc5358225162a 0x1d6c30785771302 0x189c35d86bf1222 0x1e1a4b6c54b03a2)) (q (w 0x25b44854a5594aa 0x1264211837114aa 0x135c54181b903d2 0x14b454b87150a82) (w 0x81c0d384d50212 0x2a5c59e81a692db 0x1f3a4b6c96d040e 0x2bea53dc7cd0a52)))) (q (q (q (w 0x12641b88a8f8b6e 0x6e426a82070212 0x1e8c59d8a8303ce 0x1e8c1f081a712da) (w 0x81e103852d12da 0x15841f0cbd91505 0x81c296848103a2 0x2f2c0e6496d834e)) (q (w 0x6d46f1805f048a 0x133429f84950362 0x52410385df034e 0x177e54b81d112da) (w 0x69c2ef848107c1 0x74610381d10ac2 0x378a103cadb1ad9 0x48c3df43e1998a))) (q (q (w 0x10d437385e08bbf 0x26945178dd311f2 0x1f9c295885492db 0x2b661b1852b83a2) (w 0x25b62a5896d07e1 0x16ac13b86ef059d 0xf5c3f284590816 0x15a456a8225045e)) (q (w 0x1d6436288fb0e52 0x2bac52185790ebe 0x25b44ba85450eca 0x150426681b915b2) (w 0x2ca450a81d10c4e 0x2c6c0d3852b0a5a 0x14ae0d384d513d6 0x14b429584811505))))))) (q (q (q (q (q (q (w 0x2512295c1a7142a 0x234c1ea46ef8d76 0x23e2394c4d509a6 0x2b8a3afc9a50866) (w 0x14ac0d389a90a2e 0x69c4d18a150a5a 0x14ae50a852d0a56 0x238c3ed874110ed)) (q (w 0x69c29581e30372 0x15040dc8a8e8a5b 0x1d044344765834e 0x7441858c8b106e) (w 0x20602c80808e83 0x20422180670841 0x173c2d686251492 0x189c0b081a90e82))) (q (q (w 0x280c17581e314f6 0x29540dc890b0d82 0x69c295854103d2 0x20dc5eb88688103) (w 0x18942d685cf1916 0x73408381190672 0xc0c58a808113a2 0xfb411283470d56)) (q (w 0x24d42b984c9098a 0x2444175854b0846 0x1b0450186bb0d3e 0x183c2bb8a43145a) (w 0x1afc3ad860d0bea 0x78c3b287151216 0x6e42668a971506 0x42431381e914aa)))) (q (q (q (w 0x135c0e8830b1462 0x2060d3852b0a82 0x1dd201dc0010075 0x51c587410783a6) (w 0x69c54b89a88233 0x4dc55b40818102 0x73c0eb87768353 0x21dc0b6852c839b)) (q (w 0x74443087db115a 0x69c295854103c6 0x1b44036820e8673 0x160c2c28a230bf2) (w 0x20843c888d9108a 0x35bc30787d7110e 0x1afc3ad860d1486 0x189c53583bd0d7a))) (q (q (w 0x13245de89d280db 0x74405f8b9707d6 0x37fc423452d8a56 0x1b603687b711aa) (w 0x47c183857d1415 0x115415f83470ad2 0x236c666803b0a8a 0x239c3de87df0f32)) (q (w 0x20c444788d111c2 0x1a7c47d865f10ca 0x1afc036884d1222 0x14b453583bd0d76) (w 0x108c3e28b6f0672 0x6e40f181e912da 0x150426b84cd1506 0x7440d386271352))))) (q (q (q (q (w 0x1e3a01dc0810a56 0x79c0f487b3120e 0x1b629581a70372 0xd9c1178a8d0c1d) (w 0x135c2968c9d1086 0x15142bc806d0a82 0x23e43e288c31196 0x234c42d88c7119e)) (q (w 0x69c313803b07a2 0x1e6a01dc08103a2 0x4cc35a406d820e 0x227c29488ae8103) (w 0x69c269803a820f 0xce60eb80168077 0x214c3c0860310c1 0x69c26a803a87a3))) (q (q (w 0x69c54b88270077 0x1a7c6d5857288ab 0x192435d8a2d0aee 0x75c1758923120e) (w 0xd9c01d84630c4e 0x295442481d10616 0x152c08384cd092a 0x1c540848a970076)) (q (w 0x1262083c1a708aa 0x41e0d3810709ae 0x41a084c4d7034d 0x241a083c1a709aa) (w 0x232c3c787b303ae 0x1334541872917b2 0xec247848d0902 0xee0d38109020e)))) (q (q (q (w 0x41e0a380bb036d 0x1f22036c1cd00d9 0x193a084c7a7039e 0x1dcc42041a78076) (w 0x74661f85e0839b 0xc2e0e381bd0eed 0x115642d81230f65 0x126601d817709f1)) (q (w 0x22e227cc65b1125 0x7743c945298396 0xc5607483148a57 0x1fe2296c1cb0fdd) (w 0x7843c545298a52 0x1fbc0de87ce8b07 0x189e0e1879a8b0b 0x193e09b8a110eb9))) (q (q (w 0x1e2a295c52b1171 0x6360c687af03ae 0x196e01d822f12b5 0x1f0a296c52d1145) (w 0x73445c465f8872 0x1e4a0e6c03b1126 0xec38c469f85d6 0x189e0de86268d57)) (q (w 0x1ad6448846f1159 0x1af64518d390fe1 0x228235fc5790c05 0x18bc45846c18c5e) (w 0x1c6605080d88e2b 0x17ec3e881bd0fe1 0x1d0617b82d28bf7 0x1fea290c3c90a41)))))) (q (q (q (q (q (w 0xeda3b2c7ed08de 0x32ec1c8477385be 0x1f165b783bc8f87 0x1efa3f2c03b1201) (w 0x189e313879d039e 0x1e0241bc3610f59 0x1a42421c791045e 0xec37a46918076)) (q (w 0xfb412385748deb 0x21160e38aec848f 0x211e46b822f10c1 0x1db2424c3290745) (w 0xec578476d8076 0x1efc0e98778909b 0x23ee6cd88929187 0x240645f81cb0ffd))) (q (q (w 0x241e42b81cb0fcd 0x247a485c03b1545 0x384c0db491f8076 0xc2c46149238362) (w 0xb5c0438cfa8617 0x1a9c1de81a50696 0x230e01d86c50ce2 0x256e1ac8bf5189d)) (q (w 0xd641ad83031431 0x6824b6c245179a 0xec0d241a18076 0x14ee01d853a834b) (w 0x68a29bc03b0a6d 0xec4a941a38076 0x13ee01d84fa92a7 0x14e227bc03b09ed)))) (q (q (q (w 0xec29a45398076 0x13f601d84fc8a6b 0x113a4b1c03b12c5 0xec228444f8076) (w 0x113601d844c88a3 0x27f2229c03b08a5 0xec4e649758076 0x273601d8a989347)) (q (w 0x191a4f5c03b155d 0xec48e46478076 0x19ee01d867a923b 0x1dc23b5c03b0ed5) (w 0xec31447718076 0x27f601d8ac68c53 0x43a3a2c03b0e89 0xec490410f8076))) (q (q (w 0x270601d89c09243 0x2d32496c03b1259 0xec3634a118076 0x285601d8c1e8d8f) (w 0x6ea498c03b1261 0xec5f641bb8076 0x265601d89949433 0x246a511c03b1951)) (q (w 0xec669491b8076 0x290e01d8cb4945b 0x294a52ac03b195d 0xec6894a538076) (w 0x2a3601d8bd294f7 0x35124dbc03b136d 0xec2124a8f8076 0x20ee01d883a884b))))) (q (q (q (q (w 0x30c254bc03b1549 0xec6c44a998076 0x2a9601d8d589547 0x36b2557c03b1b19) (w 0xec4bb4ac78076 0x2b6601d8dd092ef 0x252249ec03b1279 0xec6ef49498076)) (q (w 0x2b8e01d8dc495b7 0x372a509c03b1425 0xec3844aeb8076 0x53e01d814e8e13) (w 0x22411c03b1045 0xec6de40098076 0x1a5e01d869695e3 0x35aa57cc03b16ad))) (q (q (w 0xec0424afd8076 0x21646789a88077 0x244587c2d1021d 0xc41274b13810e) (w 0xb3c5cf82d0962b 0x6844818cbe9637 0x104414089949653 0x2cb62498da6932b)) (q (w 0xb5c5a6c31d021d 0xeec66b83b906b6 0x2d86052845e96af 0x173a5bdc3171921) (w 0x140c29c4b9f885e 0xbac3cb4bb788ca 0x2f4e0b281a2979f 0x14ea5f1c26b1a79)))) (q (q (q (w 0xafa5f6c6670e06 0x3943644bf584ae 0x95c5e144bb8976 0xb0407380510046) (w 0x1a540d281a30586 0x296a364c3230ce2 0x16e45d04bc38b72 0x16441bc82749807)) (q (w 0xab420042758482 0x207c53c42ad946e 0xbe452d481f801a 0x23a614088e89833) (w 0x33b22c4c2610b11 0x1b241dd4c1f97ea 0x682364c6c5077a 0x39608e815101ca))) (q (q (w 0x30c636286951ae9 0x30de0d8817f0e45 0xeda0d6c1ad17aa 0x1904107835d0732) (w 0x89c116827904fe 0x1b1434a82c30582 0x29c0508722844f 0x7740d68796814f)) (q (w 0x76c3dd81d50fba 0x4dc0dc81cb0ffa 0x72c0ed87fd0f76 0x4cc0968722835b) (w 0x313e22c889e8267 0x2cea62cc6710cf5 0x2cc5c64c5d919e 0x31b627389a8971b)))))))) (q (q (q (q (q (q (q (w 0x32460d688bd119e 0x38255cc0111571 0x327603d819102b2 0x6b445e88cf1a11) (w 0x28243fe4ca99922 0x1e5c0e987dd038e 0x257446f4caf9952 0x18bc5278629135e)) (q (w 0x13a454f88e70902 0x6b445e88cf0a82 0x212c16e88791922 0x5fc0c0872314ca) (w 0x6e40e987dd195e 0x32a43cb81c70ffa 0xb3413b883a9923 0x21e40b08723006a))) (q (q (w 0x2b46338cef01f6 0x1ff40d688bd0372 0x1eec0eb87970386 0xec41d982d71922) (w 0xec628d8d20859b 0xb3442582df11c6 0x6b445e81c30ffa 0x73c3ee81d70f2e)) (q (w 0x2c42166cc910f76 0x1cfc1db85cf072e 0x239c0d383710d76 0x12542608a890c66) (w 0x34842a088e308c6 0x1ff40dc88cf0a36 0x6b445e8aa70386 0x73c3ee81d70f2e)))) (q (q (q (w 0xb361668c910f76 0x1024166806f0e31 0x73c3ee8b810a7a 0x70c3fe81d70f2e) (w 0x6b445e8c910f76 0x6421d9c8cf0372 0x130c166806f0302 0x1f741d98541092a)) (q (w 0x75c0e787fd0f2e 0x22f464887bb0386 0x6b646781b9035a 0x27f2166c409008d) (w 0x11c429c43b38502 0x13063bf84608813 0x14f62f98b1709f9 0x2ee238cc2450ae9))) (q (q (w 0x34c3ff477f844a 0x2ee66b485b4962f 0x68a648c2c3021d 0x31d2654c6e30ce2) (w 0x32ca63ac013001e 0x18cc45d4caf8c6a 0x1a8442b4cb58c6a 0x220445b88b9117a)) (q (w 0x206a350c6351166 0x50c49c848900c6 0x32de45a84c90296 0x189425880ff1b85) (w 0x176c24484cb14ce 0x2dec65740ff9606 0x122665a86251806 0x147c2198a771445))))) (q (q (q (q (w 0x1224198835494ef 0x159c38f867114ee 0x22f42a280ff07ae 0x2d2456688b709b2) (w 0x166430b86110aee 0x32dc45a8b030bb6 0x3fe26a84cf196a 0x22f448189bd1931)) (q (w 0x121c42b8123133e 0x22e43d787f101fe 0x258426a84dd0c6a 0x122419840ff89aa) (w 0x312c1aa81fb0a3e 0x176c30886170b32 0x13742678b491606 0xcc626a8cb50292))) (q (q (w 0x88410d821f195d 0x2ef426481b68913 0x1c7e5e48b97017e 0x178416b83af0d59) (w 0x22e21d7ccb50b6e 0x5841d786ad8c6a 0x116404384c90362 0x1894350843308ba)) (q (w 0xbf460e8c0303f6 0x1664198871f021e 0x17842ed80ff0c22 0x2d2458185b7159a) (w 0x136426e84cf0c0a 0x13542448cb50b82 0x1a3a07fc4d5133a 0x291c31243318592)))) (q (q (q (w 0xbf410e8c03075f 0x176c2c8833108b3 0xfa46e985b70bc2 0x1e8c33289a907aa) (w 0x337c24684cd09a6 0x21ea07fc0ff13c2 0x18bc47343318c5e 0x1a8631a88b68d1f)) (q (w 0x1c7e2dc82a50c49 0xe061c0837f1945 0x29de3d1848d0911 0x22f24bfc97f0a21) (w 0x18bc4704bbd8c6a 0x31de3178c769807 0x276c0f1862f0fbd 0x178265bc16d02ee))) (q (q (w 0x337c2ed859108b2 0x22ac6928afe88b3 0x17840688dd295ff 0x32d265ec3cf0b6e) (w 0x32fe07f8491091e 0xf7a666c4d519bd 0x334653489e114ee 0x159c04383d71271)) (q (w 0x1cb434a8a6f19ba 0x33c22e4cd38e66 0x334c2d5840b0886 0xcb45678b49079e) (w 0x43c31285450502 0x184430b86a1195e 0xb5c17c82f70aee 0x33442f085db146e)))))) (q (q (q (q (q (w 0x26743568bbd1aaa 0x29dc65f80ff13c2 0x29dc3a740cf94d2 0x23e2196c0cf14d2) (w 0x33c2a0832d197a 0x29a453b8cbf01fe 0x13743138976819f 0x2bc0698cbb0502)) (q (w 0x1ab44cf810f010e 0xbdc22e89e1133a 0x26a428e82d705f2 0x29f4067843f14ce) (w 0x3fc65f8a6914ee 0x33c31a8892819f 0x1b34236878a81ff 0x13f425a85310786))) (q (q (w 0xc6c680838b1082 0xbdc17886cb195e 0xa042da810f0e6e 0x289c5f58c7b04fa) (w 0x1c5c37086fb0e56 0x278430285670e3a 0x3fc2088cb50b82 0x13f2196c5550a8a)) (q (w 0x1ce431b8da50952 0xa1413e85b50e6a 0x1bec3958c7b0402 0x14c6208871d0e2e) (w 0x14f625483110a79 0x16d6142827d1771 0x1b2e1c98c131081 0x1ccc398864d0df6)))) (q (q (q (w 0x104429e85b518f6 0x281425c85ec8e2f 0x31ec253872d0df2 0x5e431b85b5138e) (w 0x14c4478871702f6 0xcb41df83d907b6 0x3fc65a85c10aaa 0x12e43a5432d8a8a)) (q (w 0x1cb450284f116ba 0x18d445945318b4a 0x5ec14286ca8df3 0x5e60bc853c82f7) (w 0x129c27e853109ed 0x5e432187550da6 0x159c01383d902f6 0x1bec47788f10ad2))) (q (q (w 0x1cb4398864d14de 0x166419685a50e66 0x17842ed85770c22 0x15145a484230b6e) (w 0x27843028489196a 0x2ef407f84110df2 0x267435086ad133e 0x5e41ef8a3682f3)) (q (w 0x5e62448cb513c2 0x3fc04886350f15 0x1ab44ca899e82f7 0xb5c231899d01fe) (w 0x133c51c432d82f2 0x32d424489e109ef 0x18444b8453182f2 0x20cc2d5453d8c4a))))) (q (q (q (q (w 0x15142088281089e 0x267c07f899d0d5a 0x10ec5de8c0d0d42 0x33c19685310942) (w 0x100c2318cb513c2 0x13dc0bd432d82f2 0x5e465a89e1065a 0xbc4657417b8912)) (q (w 0x1634606823d0d62 0x32ba196ccb513c2 0x176417882f50d62 0x15a227bccb513c2) (w 0x21c112844f0dba 0x1c7c52486cb859e 0x1b2e36582d08dbb 0xa3c63d8bad1849))) (q (q (w 0x104436e86cb04ee 0x18443568545133e 0x13dc29e85dd0aee 0x2ef42a5832d0d42) (w 0x43c29884a10876 0x118c275840302f6 0x32d424480ff02f2 0x1a3a07fc0cf13c2)) (q (w 0x133407f417989aa 0x18bc249872882f7 0x25da196c17b01fe 0x116469089db0136) (w 0x33c36082b50502 0x15040dc8c030662 0xcb42f082d701fe 0x189419b8c2288b3)))) (q (q (q (w 0x1e6219bc2451a6e 0x1442244c781109a 0x135c37e81f30316 0x113c25383f30d9a) (w 0x361c4ec86df09fa 0x19a4336882f0dea 0x14bc0cd8aed011e 0x7ce0dc841101fe)) (q (w 0xe7451d897b0769 0xed631787df10ca 0x234454381f313b5 0x1b045b7862f076a) (w 0x108c6018331019e 0x1e8c0bd8a5907aa 0x178416b82f70912 0x3fc19685410372))) (q (q (w 0xbc463b833709ae 0x176c1378459021e 0x3fc19687150bc2 0x145c2db8541196e) (w 0xcb43d180ff1506 0x1e8c10587150662 0x3fc0bc817b065a 0x1502067c0ff09aa)) (q (w 0x33320bcc1e9092a 0x1912067c0ff019e 0x277457640ff85c6 0x32a4227417b889e) (w 0x82e2cb85e283e7 0x16e460e85ff168d 0x24bc08081b6865b 0x4fc008800d018a))))))) (q (q (q (q (q (q (w 0xcde0d38b328663 0x337443989b7109d 0x8bc2a28862876b 0xcda22cc56b0ace) (w 0x69c35d4489819e 0x144606784f78772 0x1f42298c0cf034d 0x1a3e067886d0ede)) (q (w 0x1a8656d8b2910d5 0xee2356c55f1a31 0x6e428846c1819e 0x1bd600584c08d97) (w 0x20f237cc1d71045 0x4f45e646fd82da 0x1c5e50186288e2b 0x16aa2f8c5f10ed5))) (q (q (w 0x178238ec201040a 0x2a44314471f8922 0x30a45c08dee8e53 0x1cc62c885e28e5b) (w 0x1cce03d849701c1 0xbfa39cc10d0321 0x18a23a5c219043a 0x2c54167482f8e92)) (q (w 0x79c4d3483385a2 0x23c66368d08907b 0x2f924cec46f0a75 0x144e4d485130b1e) (w 0xb4a2c7c25f1619 0x153605f8bc10a9a 0x162a396c1ed0e59 0x1b843b843418682)))) (q (q (q (w 0x269e373845e933f 0x1ca24dbc0af08bd 0x104427e47298822 0x27760dc87e493b7) (w 0xb0c16282e10c71 0x18e6067894e85c3 0x13400e827d143d 0x192c3a281a30726)) (q (w 0x253e3b5899b0ee2 0x2aaa0bdc08f02f5 0x1b4a4f0c6bb0eb2 0x1f92235c46b08ce) (w 0x29a61ce8a59819e 0x2db40d84a7783a6 0xa6c1938a1e9523 0x3940a8825d0036))) (q (q (w 0x3960d28153077a 0x97623b847b138d 0x117c193c3fd14cd 0x6f43b743fd88ba) (w 0x299e16b8336943f 0x1daa072c0e50771 0x2b6e5138acf819e 0x21c4ba4b0d8bde)) (q (w 0x20be41785aa962b 0x18e2599c36310f5 0x21da31cc86b0b0a 0x27e25a3c8ad02ee) (w 0x28ca4fcc2170b72 0x27f2519c68f073a 0xa045464b5d861a 0x68a5d6c87911be))))) (q (q (q (q (w 0xd741af839b1a2e 0xcdc3f286710252 0x2ee6067867b12ea 0x33f41c883990c7d) (w 0x33e46a64391833e 0xf41c887450c8e 0xf6067867b0c9a 0xe6c1af80950132)) (q (w 0x1aec1dd83bd1772 0xee21c8c0cf034e 0x95412d8347070a 0x2af44734bbd819e) (w 0x2f960918afc9783 0x1502601c1e31439 0x114a609c51b03da 0xc0c48d4c238136))) (q (q (w 0x13ac21f4c6d86aa 0x32a62e587f098ef 0x32be3fd89430ef1 0x36e43d781c30fe1) (w 0x27d64fa88b6996b 0x139265bcaa71511 0x33c4ba4cbd9696 0xe861d088aa92eb)) (q (w 0x212a65fc0cf0ee1 0x33360d688e3154a 0x26c2654cca90ff5 0xfbc45a4cd1819e) (w 0x2f7463288ba87df 0x6e406b896099a7 0x33763a287f099ab 0x1ff43fb89f31619)))) (q (q (q (w 0x1ac21e845a93e7 0x2c365a4841d0992 0x7ca66fc2df066d 0x25520f9c8b90822) (w 0x2dec10a4ce398b2 0x31b608d8c6c842b 0x1622674c47308a1 0x3ec0da458987ee)) (q (w 0x2aca07dc0bf1312 0x301206acab901aa 0x117a554caa90476 0x2c32218c4610862) (w 0x29f44d44b0d814a 0x33ee24687a30a82 0xf52636cc6d0e89 0x16642f14d139402))) (q (q (w 0x8fc1bc83508b33 0x15746f4423f8272 0xde616f8db086a3 0x381a54ec3751539) (w 0x18cc66b4d1982fe 0x9d617d827499af 0x2e326a1c51b150d 0x18c44ce4b8d8516)) (q (w 0x53e316814e933b 0x31da317c62f0cad 0x1e8c53f4657988e 0x2bae0cd8aea94ff) (w 0x2a52384c6310e11 0x8045694a95801a 0x163e2a9858e95a7 0x2be2324c6330c91)))))) (q (q (q (q (q (w 0x16dc29e4af98c56 0x2d5e3198b568a7b 0x1a5a63bc1eb1939 0x8042da46978c6a) (w 0x23a614c88e88b6b 0x6d264ec1d50a45 0x2bc22d81e90992 0x33c1dd4d45891e)) (q (w 0x53e302814e9a8f 0x2bc256cc62b15b1 0x50c40f46318c62 0x18b63168d40903f) (w 0x43a31ac6351939 0xd8c3f34af1938a 0x305e16b8c16993b 0x298e5258a631ba5))) (q (q (w 0x1c6e47a871b08b9 0x1b4247ac16d0fa1 0x3762283c5090a0e 0x2443ca4509994e) (w 0x32b40bb817a9a83 0x1e2a0bdc4451146 0x5ec3c54d4d85ba 0x354e702886c82f7)) (q (w 0x355e3d6812310a9 0x6240c180590331 0x1e9c1b8887a8307 0x22440bb88689ab3) (w 0x5dc4ed4d5b8fda 0x1ebc5f2886c93b7 0x35763f888a310ae 0x288e5118ddb0345)))) (q (q (q (w 0x62256bc26315ad 0x5ec4364d6980be 0x5ee3f888931172 0x30a6b5c0630841) (w 0x68a6b6c00d0022 0x11c43554c5998b2 0x6542fd41c98392 0x32743ff4d718372)) (q (w 0x2cce599884e993b 0x35ce430836311c9 0x1fc445181f31125 0x22fc31888e483e7) (w 0xbac3bc4d759142 0x2fb40d14d778ff6 0x35e617587e497db 0x227266dccdb0fe1))) (q (q (w 0x25e26bdc7fb0136 0x35a40cb4d7f810e 0x60c0c94d8580ae 0x361e407858e8307) (w 0x3326c4c2dd0f11 0x13ac4f74d8d891a 0x74c3c544bf897e 0x1e0a4f7cd8f0fa2)) (q (w 0x12c0724d8f83c2 0x366623788769b23 0x1f922ccc2f50b31 0xdc43ff4d9b94d6) (w 0x320c0a48da38f3a 0x31c26d5c35b06aa 0xe743e14c718292 0xe6c0d547c38f7e))))) (q (q (q (q (w 0x2a026d6c2d904f2 0x2a0a540c51b143a 0x18842ed4db7954e 0x37066bb87e49b7b) (w 0x21aa6e2c7f51351 0x1fbc42a88910722 0x372e40a887f114a 0x26563fc89950fdd)) (q (w 0x290642f8a4111c1 0x20c44478c3b11c1 0x154c2bc857d0af6 0x122261dc5d10b9e) (w 0x10442274dcd8372 0x59c65d87c89b9f 0x146c3ea89a89ba3 0x329c6e8886a9bb3))) (q (q (w 0x37461ce87cc994f 0xf1a6edc2811075 0x35f442a4ddd8846 0x238c30187969afb) (w 0x37060678dc09bbf 0x6f63fd81bd0fb5 0x173a510c4731441 0x21c5dc4de385be)) (q (w 0x89416782d505ae 0x2b841a68277021e 0x19ac4cd8997072a 0x1f4c3e586a10cd2) (w 0x1efc65387cf0f82 0x1f243ee830d0fb2 0x19ae6fa85668cd3 0x1ef43cc88f1117d)))) (q (q (q (w 0x234c0e781d303aa 0x5b41ce883a8d43 0x30f4282863c9bd3 0x1e6a31ec90b1242) (w 0x95c2b44c3d86e2 0x10ec2004df584c2 0x2c0c1054df9981a 0x7543d7420b87aa)) (q (w 0x73c3e84dff8f36 0x21ca701cdff03b6 0x217a702c8750a8a 0xdc37a4bfd97fa) (w 0x1bd605f82d5171e 0x12ea703c2811281 0x2e0454343f987f2 0x2a1e5598ac28977))) (q (q (w 0x3384532812d16e5 0x1a92561cab719de 0x2dce1f28c0d04c6 0x38263ca81c70ff5) (w 0x2482705c1811411 0x17420ecc47103b2 0x23436447178e2e 0x22343fe8797011b)) (q (w 0x23616e808c9c1b 0xcda708c37115b1 0x27b447f4e1394d6 0x33c16f871715f2) (w 0x72c45d4e179202 0x19ea70bce170ff6 0x345f34e19811a 0x329c65b8ae297cf))))))))) (q (q (q (q (q (q (q (q (w 0x33c65f87450c96 0x52c5798a8495c7 0xdd46c04a85801a 0x386e581882a9b03) (w 0x1c2205ec00b0179 0x135c3134e1d85be 0x3340354e1f8bf6 0x294559841d00e6)) (q (w 0x15cc139859e80d7 0x9ce09c8be680e7 0x1502710cc310cf5 0x2bc5dd4cff99fe) (w 0x6040bf87569c47 0x322464383e49c4b 0x28bc2ec89a6990f 0x2dda4d3c3e916b6))) (q (q (w 0x28bc52589bf006a 0x26fe21883d4806b 0x6d2713cbd914c5 0x2b40f08cf7185a) (w 0xfa45ec89be985b 0x2f660f18c4c937f 0x79443684090f05 0x250a204c1b903ce)) (q (w 0x353c58d46db8db6 0x31ec4124943854a 0x1302102c201040a 0xb2e51783e90596) (w 0x36140cb805b05a1 0x2b1258dc0111572 0xb42714c11b02c2 0x4145f04e2b815a)))) (q (q (q (w 0x1d5c09f84f71b56 0xb3c16882430166 0x21ec1c480cf1c56 0x1ffc13b82d7138a) (w 0x2b2c45f41059b06 0x1904012845108e2 0x20c45b7835d041e 0x46c43288d1111e)) (q (w 0xd1c1a6825b01ce 0x5841678b13044a 0x219416b89c51142 0x18a436f867b0d4e) (w 0x1ffc13b8e2a938b 0xb5c4ee8cee9597 0xe240b087991596 0x33c6c187ff10f6))) (q (q (w 0x7745ca88be93bb 0x2b2e53b87e50fbe 0x2b140eb812d0f79 0x2e405987570fca) (w 0x1ffc16b8acb9596 0x1d5c09f8ac49627 0x271401880b3020a 0x2c4c56582cf05a2)) (q (w 0x9dc3ff80cf13ba 0x238413e8d83050a 0x21ec1c4838b02c2 0x6840458cf88063) (w 0xbac19b408b834a 0xb02082c0cf038e 0x25fa348ca4f0d22 0x13f42e884b507ea))))) (q (q (q (q (w 0x1bec5018beb1082 0x10443b886290dc2 0x21043148a03173e 0x309a1fac7710df6) (w 0x12545408d0700f2 0x25fe28d8541154e 0xbac21e8af507e9 0x22344bf87970946)) (q (w 0x111445788cf119a 0x33c471852f0316 0x146c2a08463143a 0x23c470a88e687eb) (w 0xee41758797196e 0x233c1fa83970776 0x19ec36281ad11c6 0x23c6e743f5819e))) (q (q (w 0x7bc3fe87971916 0x1dc437083f503c6 0x238c22288af019e 0x33dc4dc872287eb) (w 0x7bc5e744a38232 0x27765c18d16938b 0x287605c80b30e45 0x361a4c3c9870b51)) (q (w 0xa6c25c83f708ca 0x247450989210652 0x20b427b8cb1066e 0x76c29780cf111a) (w 0x3b2540c7bb06e2 0x2f0c38f4acb8756 0x11a44904af59aaa 0x13dc1cc8b850da2)))) (q (q (q (w 0x2c4e1b081db142a 0x1ff43a480af130d 0x237c1408be50c52 0x238c248871f0b5a) (w 0x33c425836119be 0x261c16b8a14930f 0x140c43c8b13113e 0x2334446882d0a02)) (q (w 0x1b1c06781db1096 0x296a4c3c7bb115e 0x239c2c682ad0b26 0x1b143b6875b1556) (w 0x33c2a5867b1576 0x306457a4b1383b6 0xa345864af59aaa 0x31ac1ab87231566))) (q (q (w 0x93457a821d06ee 0x2aac4738d55150a 0x1db40d3875b0d76 0x33c46784911626) (w 0xe6c43c424d83b6 0x11e436986451557 0xdb41b485010a06 0x337c552890b1242)) (q (w 0x2234416824d11c6 0x76c067884b119a 0x261c43187bb115e 0x13fc29e8b48849b) (w 0x239c06788cf1216 0x1704540839705ae 0x1eec126889f03b6 0x248428088028a7b)))))) (q (q (q (q (q (w 0xee41b48b851216 0x2334446882d0a7a 0x263c5db81a70d76 0x1eec0ed884b0ee2) (w 0x33c126889f115e 0x140423486d28a7b 0x263c5db890b1242 0x2aac3f248038ee2)) (q (w 0x261e067884b05b2 0x19141b4853d0779 0x200c0d386bb105a 0x33c4c3888d119a) (w 0x76c126889f115e 0xdb419b453d8f76 0x18c44714a8185b6 0x93444f8a810a7a))) (q (q (w 0x1eec0ed80cf1096 0x242c28088ae849b 0x248423b847b0da2 0x208c1b48987041e) (w 0x33c466888d105a 0x1eec425879703b6 0x208c3cb4477849a 0x93423b836d03b6)) (q (w 0x936067884b0f76 0x348223bc0cf1045 0x127c6a289b7064e 0x10fe21f8540864f) (w 0x2b2c3488cb713d1 0x233443c828101da 0x2a0433d864d119e 0x239c1b08987019e)))) (q (q (q (w 0x6b442588df06e2 0x3b63dd824d117a 0x6c40d98141014d 0x348427f884102c2) (w 0x337c3cb88e303d2 0x6b422280ed0ed2 0x1dc437d867b0d8a 0x22f4067884b11be)) (q (w 0xc9c47140a7849a 0x233c3b48cdf0f2e 0x1b1412688bd035a 0x3b642580cf0cf6) (w 0x32f2193c1e91979 0x78c4f4453d919e 0xb743f2853d0d23 0xdc447383270f2e))) (q (q (w 0x22bc053889f01da 0x93445e81ad119e 0x29e42580cf0f76 0x2dfc1b4839f09ed) (w 0x36dc3ee81630c6e 0x1b240d1811d0242 0x19c4467809b1362 0x29c3fe808d0f2e)) (q (w 0x19ec416888d119a 0x93445e81ad019e 0x2b8a076c84b0f76 0x178c5aa83570236) (w 0x218c16b88e7150a 0x33343f2835b06e2 0x1b1446783b919b2 0x1e5c076889f091e))))) (q (q (q (q (w 0x233405387fd011a 0x33c33d882d111a 0x22f442587bb035a 0x36dc4f440ed849a) (w 0x1ff4046879701da 0x22f40d6867b014e 0x2334446882d049a 0x236067884b119e)) (q (w 0x1da4053c8f10f2d 0x1aec046884b119e 0x3b60d680cf034e 0x212c46782dd014d) (w 0x1cb44f440a7811a 0x31ca0b1c08d119e 0x227c02f8ddf1bd6 0x20f40f3898316a6))) (q (q (w 0x233441688f11c1a 0x234067884b119e 0x1f940b188e3014e 0x239c1b18863014e) (w 0x33c3148a030cf6 0x13a40d680ed06b6 0xd1418a40a7811a 0x237c5d68ae104ae)) (q (w 0x21e457e884b119a 0x21e41cd80cf035a 0x2a94191876b1336 0x33c0d682df19be) (w 0x3ac27e40ed9096 0x3b445741638e8a 0x1bec0b8816281db 0x93645781638ee2)))) (q (q (q (w 0x29c0d689211179 0xa7c2d44315819e 0x159c15e8bb50a92 0xfdc1f488d90ad6) (w 0x1b9429b842b08fe 0x22f468f86370e22 0x29bc3b8898f0192 0x111431487490eda)) (q (w 0x117c1eb845d0816 0xc8c07688e30922 0x25c04983370fca 0x6b433d888d0d92) (w 0x33c466882d014e 0x6b412683151096 0x124422e840b019e 0x107a064c0ed11c6))) (q (q (w 0x7ac2db80dd00de 0x22f428287dd0bc2 0x234053849108ba 0x9345738878849b) (w 0x102c06482d7115e 0x33c3b886fb08ba 0x32607688e30922 0x192c45e895710f1)) (q (w 0x29c06480870ee2 0x243a064c8af019e 0x1b2416b88cf18ee 0x2334416867b111a) (w 0x212c04d81a302c2 0x2484231808d0c96 0x14dc27f80c9113e 0x33c3b8898f117a))))))) (q (q (q (q (q (q (w 0x22ba076c0a7035a 0x68c07687dd02ce 0x192c064889f0136 0x6b4067884b0ee2) (w 0x22344168e188193 0x1e5c0d680cf119a 0x30da064c84b0192 0x79467b80ed8266)) (q (w 0x3243fe808d17aa 0x59e16e8a768267 0x19343ee86fd10f1 0x1e5c46f867b0266) (w 0x212c45780cf05ba 0x9360d680cf0fca 0xaf64008c530e45 0x4ce126813313d1))) (q (q (w 0x227c6e48a4f1b9d 0x4cc45780a7117a 0x33c42587710dc2 0x21c04082bc814f) (w 0x21e44f4895d03be 0x93406487fd011a 0x1a54099879705ba 0x29c42580cf0cf6)) (q (w 0xeac307408d91be 0x32621685b2814f 0x48c3a283870691 0x128a099c67b0d4e) (w 0x78c45e424d83c2 0x31846458c511242 0xaf60d6808d18c6 0x1d408b861d032d)))) (q (q (q (w 0x17fc15e80110302 0x349c52d80fd15ca 0x1eec1b088631a7a 0xbac1de85c1011a) (w 0x6b40d386bb0f2e 0x299462a80ec80eb 0x1d12076c08d03be 0x4e43dd4117819e)) (q (w 0xaf61b1837110c6 0xe6431f825f0c1d 0x213427b875b0536 0x33c466882d0eda) (w 0xc9e1bf833c862b 0x21c05f81a30ff9 0x444193433d811a 0xd8447387bb0c02))) (q (q (w 0x1474312432786c6 0xdc447386010b2e 0xd6c4678c830f76 0x88a193c32710c6) (w 0x169c65c824f0ac2 0x2342d685b9187e 0x9a4602422391be 0x894602424f842e)) (q (w 0xbac63985d084d3 0x118c2478b4b0f2e 0x128e067883a86ff 0x25fa29ec0cf13f9) (w 0x27a42e088cf138a 0x18cc19b82eb0f2e 0xcac4e14549872e 0x16ce0ea8a7a8657))))) (q (q (q (q (w 0x1a623080690981 0x2482319c38512d1 0x1172372c0cf035a 0x227c20584f3067a) (w 0x1d240d687290b52 0xcf63b8864b0c52 0x17fc4e6820b11c5 0x1e431287971b92)) (q (w 0x27dc0cb82ab0562 0x874133810101ee 0x2c6a158c1ad119e 0x17546b28ab913a2) (w 0x349c19783170c4a 0xac452d86010b26 0x34f45e68be706aa 0x310c50e432f811a))) (q (q (w 0x9dc3fe85d505a2 0x173419e8afd11c6 0x18942bb85ad115e 0x233c52d86010b26) (w 0x13fc0d3873f035a 0x238a19ec08d11be 0x4fc03a8d65171a 0x3f412180ed049a)) (q (w 0x22ba03ac08d043a 0x325c03a87fd15fa 0xcbc08d833d0562 0x69c381808d1a7a) (w 0xd6c1cb86e508c6 0x27a448584ff066e 0x6b406787e510f2 0x285426e87ba80eb)))) (q (q (q (w 0x53a03ac07510c6 0x218c3dd82730e2a 0x1d4473884d06e2 0x33c19b835b011a) (w 0x90c0a74075835a 0x238a076c31d06ae 0x1a5c2bb824d8bc6 0x1db43ad81ad0c1e)) (q (w 0xb5c3728463019e 0xaf40a742b180ea 0xac41ad831d01da 0x239c03a82d7011a) (w 0x29e2e480a681db 0x93c11286330445 0x238c2f085e303a2 0x21e418a8689014e))) (q (q (w 0x1db44cb875b011a 0xb5c23186290e92 0x6b443183630772 0x33c07681a70d76) (w 0x29e47380750dca 0x118c1eb8447189d 0x2e6c3cb40ed8816 0x238c237847d113e)) (q (w 0x88e231808d03a2 0x11f444f8c570f2d 0xac6231808d08de 0xac447183df0bc1) (w 0x91446c856b07ae 0x2344678223044a 0x118c067876d14de 0x8940e842238dca)))))) (q (q (q (q (q (w 0x9dc2d480ed0ad6 0x16b446f88d91066 0x2342cc85e10802 0x18a43a4876d14de) (w 0x88c3728463019e 0x16a446f40ed85ae 0xb4422e82770816 0x171c44f87970162)) (q (w 0x3b4471846f08fa 0x33c3148749011a 0x3b616b86e508c6 0x3b42bb85c90499) (w 0xb5c3728463014e 0x9140a7407580ea 0x1c543dd40a78486 0x2341b1837110c6))) (q (q (w 0x135447340ed86b6 0x1d445e80ed0447 0xb5c0d680cf066e 0x135442688e681db) (w 0x93603a88bd035a 0x1b7c158c0cf0c51 0x319c64542bd97d6 0x2f9436f87fd17d6)) (q (w 0x1eec473862b0c52 0xf5c26b84d50992 0x2d6c2b88863113e 0x21e42a581ad1302) (w 0x22f446f88e3115e 0x303a18ac08d00ea 0x22f418a824f09aa 0xc56076808d00ea)))) (q (q (q (w 0x2cec541853f13bd 0x22f446783150a26 0x191a076c0ed00ea 0x33c3a284f7070e) (w 0x1d404288bc862b 0x1d462e88bc810b 0x31cc5b78a12865f 0x22f426f84e111ce)) (q (w 0xcf606780ed00ea 0xee63cb82eb0499 0xcbc471833d092a 0x1d445e88cf1352) (w 0xee4471432f867e 0x1eec5168878867b 0x7bc0f887fd0fba 0x19c403a88bd03d2))) (q (q (w 0x1a443fe43b98cf6 0x1d445e8a9707bf 0x111e0d684f7113e 0x13dc223812307bd) (w 0x22f40d687bb06c2 0x2e9445743df80ea 0x79c3ee87fd011e 0x123444f83df0e5a)) (q (w 0xcbc1dc8797067a 0x233c067867b0ce2 0xcbe03a88bd035a 0xcf603a84d71179) (w 0xcf43dd89e10445 0xcbc0d680cf034e 0x3642111c075117a 0x48c0dd81a506c2))))) (q (q (q (q (w 0x7a40f887fd0f76 0xbac4e287970fba 0x93435d865d0ce2 0x150406781a70cf6) (w 0x2334446882d010a 0xcbc03a88bd035a 0x13da042c22311c6 0x134c04241f18a92)) (q (w 0x25aa042c075117a 0x146c1938625062e 0xcdc52d839713d2 0xb5c17a82f10fc6) (w 0x1aec0d685e10bb6 0x1d445e848d034e 0x21443180cf011a 0x9362db8a828447))) (q (q (w 0x233c54f89e10f75 0xc5e03a88bd035a 0x22f4467824d0445 0x38443dd422380ea) (w 0x233c5448a9f11ce 0x3b446c8075117a 0x13541758bc0849b 0x93421a8c1b0f2e)) (q (w 0x23403a88bd0b5a 0x88c47181a70e7e 0x23606780ed11b2 0xe5c65d8c6d0ff9) (w 0x1eec3128c13107a 0xdc42fa8879115e 0x239c56c891506b6 0x69c3ac81ad119e)))) (q (q (q (w 0x23406780ed11b2 0x88c4718075117a 0x22f426a808510c6 0x168c27d408580ea) (w 0x21e456a816d1bd2 0x1bec46f893b07ae 0x23643b68a6f0ee2 0x22bc3ee84ff019e)) (q (w 0x88c47184d911ce 0x233c4d485170a36 0x3b403a88bd010a 0x238c0d3873f06fe) (w 0x1d445e88cf0446 0x27a2042c0cf01da 0x237c0d687e507ea 0x227c0678075117a))) (q (q (w 0x1252046c5c1010a 0x234175879709be 0x23603a88bd119e 0x23c43dd837103e1) (w 0x2344738c731bbe 0x1cfc0d688cf0b82 0x33c03a88bd034e 0x2360768085113e)) (q (w 0x233c046882711c5 0x7c2046c075117a 0x33c03a88bd035a 0x377c47887ba835b) (w 0x22f4467857906e2 0x227c07688d900ea 0x22f2042c5c1010a 0x239c03ac07509aa)))))))) (q (q (q (q (q (q (q (w 0x69c39f81ad010a 0x16dc53f4085819e 0x239c18b81ad8792 0x23404288e300ea) (w 0x1d607680cf034e 0x216067860709ed 0x2a2a046c245145d 0x3b61478213025e)) (q (w 0x2b520f8c6db19d1 0x18ac314892b0ec6 0x13343d987ab030a 0x12b2111c4d50f7a) (w 0xb3c087424d8f66 0x30ec16b82b7062f 0x9dc14c822507e6 0x20bc2b48ad50b4a))) (q (q (w 0x1cfc49587490cd6 0x18a42fc85f70816 0x15e44988223034e 0x151412687b90c56) (w 0x134c3d887b500ea 0x2a0c21184d50f7a 0x88e3db87b30f56 0x43c126c0cf1c41)) (q (w 0xb240a182d70372 0x1e846ea8b3b0dce 0x152c51a83f1145e 0x21c219841d09aa) (w 0x61411189a51ba6 0x1ecc54187ab099a 0x1e744b387748287 0x6160438c230122)))) (q (q (q (w 0x18a41eb86df17d5 0x17043158473126a 0xc9e1cb8bde8447 0xb5c2bb83bb0c12) (w 0x2cec2f085db0372 0x2dba197c2110b6e 0x1e741ce8a1f12da 0x43c3cd8cbb0c4e)) (q (w 0x301c0c28aa702f2 0x88c1eb84c90eea 0x1b8419787b9126a 0x69c3b886c50eb2) (w 0x1334541854b0cf6 0x10443d384d50f7a 0x26a43db81430f5a 0x5e606784d30f66))) (q (q (w 0x19142d8827d0b4d 0x1d2456a83d90da6 0x29bc1928df50bee 0x1db450989310c52) (w 0x15e403a85450f4e 0x1ea43cf87b90c56 0x1ecc54184230f62 0x5e43da81430f6e)) (q (w 0x131a0a1c4d50f7a 0x50c10884d502f2 0x113a0a1c7b3099a 0x267c5f5418589e6) (w 0x113429984fa834f 0x140428189c68447 0x4644dc87a0865f 0x1ec5cc433799ee))))) (q (q (q (q (w 0x381a19ec4850862 0xcdc6ff437f85be 0x6e40c687af1b72 0xeee0a187ae8773) (w 0xf7e3c0808f10a5 0xfd63ff8a430fe1 0x1fb2219c6e308a1 0x84428c44479952)) (q (w 0x2cf459d444d8a2a 0x30a44d48dee898f 0x137e091814289a7 0x386a270c48d08b9) (w 0xffe2ce83cb07fe 0x13de3cd85df0cd1 0x2c5228ac61f0c31 0x17642024533819e))) (q (q (w 0xe0a202c57108be 0x23dc4724549827a 0x1b345b381a68b47 0xa1c52b868507b6) (w 0x1db45378411105e 0x35dc24441a7819e 0x1f9230fcc9d0bbf 0x33c43b894d037a)) (q (w 0x30a46e28d088c53 0x33c04d8c588c57 0x197606787728c67 0x1dd2334c0cf0e2d) (w 0x1e72342c7790386 0x71e34281d7038e 0x1a1643b8ad510e5 0x2d02344cd411139)))) (q (q (q (w 0x33c1de46918a96 0xede06783b6877b 0x14da29dc0cf0a75 0x33c3064537819e) (w 0x183e067860e8c1b 0x182a304c0cf0c11 0x33c2e7460b819e 0x173606785cc8b9f)) (q (w 0x14d229cc0cf0a71 0x33c2e84535819e 0x1b6e067890a8ba3 0x191a351c0cf0d45) (w 0x33c4cc4647819e 0x1b96067891c8dc7 0x19ea37ec0cf1645 0x33c3b6467b819e))) (q (q (w 0x1c560678b828e23 0x264a38bc0cf1241 0x33c4964723819e 0x1d8e0678a108e8b) (w 0x246a355c0cf0d55 0x33c603476b819e 0x1dc60678a528edb 0x326a3b9c0cf14f5)) (q (w 0x33c5464797819e 0x1eee0678d6e8f53 0x10923b4c0cf0ed1 0x33c6a44425819e) (w 0x1f8e0678a968fbb 0x2aba3f2c0cf1919 0x33c49e4801819e 0x209e06789489047)))))) (q (q (q (q (q (w 0x22416c0cf1425 0x33c2094009819e 0x1a2e067868a8827 0xea419c0cf15f9) (w 0x33c32d403b819e 0x1f1606787c48cb7 0x247a41dc0cf1185 0x33c5db484b819e)) (q (w 0x1b2606786c890c7 0x89a43cc0cf1861 0x33c1da4227819e 0x1be606786f8876b) (w 0x2d72446c0cf143d 0x33c4a7489f819e 0x22f60678be4915f 0x358a3b7c0cf0edd))) (q (q (w 0x33c07248c3819e 0x20be067882e81cb 0x148a394c0cf0e51 0x33c66e4523819e) (w 0x233e0678c6c919b 0x17c246cc0cf195d 0x33c5f645f1819e 0x18f6067863c91bf)) (q (w 0x37a2471c0cf1b35 0x33c6bc48e7819e 0x242e0678a2091ef 0x338a1d9c0cf0765) (w 0x33c6ae4915819e 0x24760678a409237 0x102248fc0cf14cd 0x33c5404409819e)))) (q (q (q (w 0x24b60678e189243 0x73249ac0cf1bb5 0x33c66f41cd819e 0x25260678e12927b) (w 0x200a0e4c0cf0391 0x33c6f14803819e 0x259e06789dc929f 0x4ca0ecc0cf03b1)) (q (w 0x33c0b14133819e 0x25ae0678bb282c7 0x7c22d9c0cf0b65 0x23ac64840cf819e) (w 0xe3414a8d4683e3 0xd741a1863f0736 0xe3632686c506be 0x2de2475c94d10ed))) (q (q (w 0x21ac45688ab0502 0x112c49c889a92db 0x173433485a1010e 0x280c16f8b790586) (w 0x112e1eb82b1135e 0x184c32f86dd0c49 0x27d423184a10aee 0x17842b185dd116e)) (q (w 0x1d417885b9181a 0x2f82309c8b9195a 0x4fc05f835707a6 0x1b7605c80b31036) (w 0xd6c09f8dcd0369 0x261e09f81b7166a 0x9dc1ad8a330fa1 0x58459a886d02fe))))) (q (q (q (q (w 0x6d40db82d10372 0x261e09f898705ae 0x22ea4c9c39d0a21 0x1e2c24482eb0c26) (w 0xddc0c6801506b6 0x26d436e837d06f6 0xad44c380ad017e 0x2fc5dd4613916a)) (q (w 0x261e4cb87108dbb 0x9dc44f4999869a 0x26c60e78510933f 0x201a4dac3610a21) (w 0x118c29c49c597e6 0x27760c089d08a73 0x2f5a4efc4d70285 0x261c1a549e9930e))) (q (q (w 0x2ae44e8811b13fb 0x2846112848905ae 0x315409b89e90211 0x2cc50881b9036a) (w 0x373433e4109844a 0x309416a82d700ca 0x1222084c0b30212 0x30b43e34a1196de)) (q (w 0x2c42783d114d2 0xf4633e81b918fa 0x1ee43d7846f0cd1 0x1cfc1e883610286) (w 0x19f40dc85310912 0xd843d589d1026e 0x274409b85770212 0x1e9c186899887a3)))) (q (q (q (w 0x1eba4ccc11b026e 0x284e3d3879b1532 0xe7456982bd0f9d 0x102250ec89f1ba2) (w 0x154c50e886917d2 0x263c39f88eb0ba2 0xa4c65f853114b2 0x284c0d48cd30602)) (q (w 0xc0616b81b9056a 0xc04101863d090d 0x5840328ab90372 0x6dc0da89dd13be) (w 0xd7c1eb82251332 0x15cc5ad836106ba 0x12408485711726 0xf42101c33f0166))) (q (q (w 0xb5451782d700ca 0x261c1a68225184a 0x2cc101830d0b1a 0xd845b787a10f4e) (w 0x4dc0a0811b048e 0xc3432342038292 0x91c10181091016 0x352a084c1410236)) (q (w 0x1514679420380ca 0x226444d82478562 0x1ca465585a68603 0x20ca1e8c2b10e92) (w 0x22ac3fc87b70386 0x16b41e8440990ea 0x16b413b830104ee 0x6e40ca8e1e8603))))))) (q (q (q (q (w 0x32621e8c7f91066 0x4dc42f87b706c2 0x188408d83d118fa 0x1a9c45586510c46) (w 0x44032805b0cf6 0xa3c14688750016 0x217a180c2a70602 0x152c4e88c7d0212)) (q (w 0x1e864cf887487a3 0x91438c84c91685 0xa9c14680110a96 0x261c3d0885e930f) (w 0xc041e887f902ee 0x21d4153828d00ca 0x1e860bb889e87a3 0x19ea1e8c3d11155))) (q (q (w 0xf4414749998d2a 0x17542b943d1854e 0xd8c5eb4a13987e 0x22c442a86a7143b) (w 0x28863948a1f8cf6 0x28844298d9313d1 0x21a4394886a9443 0x16b4510ca210e53)) (q (w 0x91411283d104ee 0xa9c146854b1426 0x15742db8b490602 0x334c31e817a945b) (w 0x36c4e88e1f02f7 0xcd416684c90406 0x15742b886190702 0x18402d80650016)))) (w 0x8f41a8861b0c46 0xa3416383010a96 0x10ec31084d5054e 0x166ca2d0b7e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,9150666050926625734753),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(20,515043509127709532471063355532),(21,109962371203209),(22,109412682498185),(23,62266173752288553118916752),(24,1116958681171476507),(26,69823878815969773849264296),(28,7637699726526800527495),(29,9150620989089882620001),(30,1115127104275570395223909618900013957127421958),(33,62871558931738411075223692),(34,455612715245090992391564951686),(42,247610677356250354299502420008),(52,113812742430862),(53,936862535705043083),(54,85772108693537),(57,9150666051479267647654),(58,114),(64,932333094467477639),(66,544999883388977184),(69,7890565457472423925014783756255249),(70,1040455772629557423),(79,824246153520562329),(83,824254950284402785),(94,113811735830663),(100,269902968788146322503121567778),(101,203417369329699),(102,114363102224523),(103,34155991682703462462791694),(105,1121528809910419486),(106,7637740264971633303691),(114,3568508561317665513105349144517811958295216138),(118,74960226935667031553425542),(119,13651108582381641228307),(121,544757696257681158551681302668),(125,932341340871843987),(126,101167352152230),(127,123616354638624696366809105),(130,62126165319697),(131,113810125045895),(132,69823804799283507655237687),(133,9150409306712719835270),(135,1425454),(139,17594266632214),(140,87971601719431),(149,94907429023652301324623898),(153,18438295717155610491609113),(161,15100739608),(167,1035928528602734689),(177,409868250168680467),(179,32438747373585),(188,127008693747736),(189,72543814246051167488573472),(193,66497856775239131735425170),(194,100948737442090797922213902),(198,123155504037921),(208,1288047087694594070),(209,1288047087694594062),(210,1288047087694561294),(211,80076315231497168894443141128726043989931039884722186),(212,96217938993297),(213,1072111691360620170398830813226),(214,1117025214175772877),(221,10551785325185745502233),(222,1080950782457413665),(227,86871620321313),(228,436899746691670033),(230,8265069139327850340378),(232,1085481871218172070),(236,53331615752209),(248,11142617126028152455182),(249,554659403109164033396363706382),(250,4543774787472882811956385713053832),(254,80273610948643),(257,8117414163180929843339),(258,199017712181283),(259,127008761110697),(260,94018043199622),(261,75264524628591471295561904),(262,124804368777350),(263,14905419600110310195234),(264,1085492869623087313),(265,95117554827398),(266,828762948897947782),(273,7018540696129529389610611375349786),(275,71946493676244855658828510660783128590),(282,10846928735012546469894),(283,10847144907794660253702),(284,10847144912192706764806),(286,1121523315976298665),(287,824256599686324359),(291,517973337956999210),(292,8523224525001234464906),(293,8523413684433464967302),(294,6752183897313234911246),(295,128104917229737),(296,824246703410520199),(302,117269494288329120636485649),(307,12081062034),(308,96768768704551),(310,594274089419844137426158207116),(312,1085481323139809415),(313,100617059246215),(314,8892371075658583056529),(323,10994520702001000833034),(324,10994736874783114616842),(326,11678351531),(327,11544125578),(328,11678343306),(336,584376614251204040031361687691),(337,1026919682966642856),(342,1121528813870252205),(344,424),(350,481935193277063238),(357,8523413689380797505674),(358,616565776979148629422287970419),(368,11142914363599129722894),(374,2271877479334687806636249575604240),(384,1067479569349828723),(386,1013397337870090382),(389,86871888756769),(393,11289668611578937106450),(394,2176968032515577339926),(395,96768433111086),(396,136355885252788),(398,1040432681274704047),(403,129757136986173),(405,8523229028602338467990),(406,9187564026180326891665),(407,117269494288334069109948482),(408,69520835510653945872801936),(411,5903674262249672941592),(412,5387097863744825597977),(414,62569475050789542951002254),(416,59822521210098784730594229708680224808),(434,11437526291494759424041),(444,131944684052523),(447,91278068827006949986328623),(448,9187505471138766872729),(454,71952335094390630085134960507564015639),(456,2028436574840827119644608366379039),(464,13651113095330674720818),(465,247606446115881701997610811420),(468,103915929870492),(471,1117022464725450932),(472,1085491215926010001),(473,481917599077490714),(474,11142869348493644128270),(475,175925887434800),(476,123155503128600),(477,10201333784),(478,175925618933792),(483,14794739153262386675778),(488,1067466372861026410),(489,116010826260627),(494,1468216364308684806),(495,7600878292668978028559),(496,69822218374790119299367046),(498,1121528813870399654),(499,136904701657289),(503,125909115060257),(504,1117024664487215311),(506,9150593953743256158238),(508,136128400686889749762659555718424179056646),(509,132506990485703),(510,1026942225035681934),(511,74962293196215709152698536),(512,1121528813870252208),(514,614088083290492036487918715022),(516,86871620010006),(518,57491443542417847953778846112267059206),(521,129361814882669232803545114),(524,12175328513094859710474),(525,12175328519691929477130),(530,436899196801646618),(536,113813212414094),(537,1945599024791339022),(539,132502963167313),(543,1085491219214500000),(547,594278926303651137675430461470),(549,564564735152005570150455959590),(550,75264524628598619060306077),(551,1504246261309063182),(552,1504246261309030414),(553,1504245711217672206),(554,1031424380426772503),(556,108205575952294483059064879),(565,123314603015258981840576578),(571,30789479956497),(579,123157516910649),(580,3758489632),(581,123616354679162591376637986),(586,1026944424327389329),(588,12765561280206010277919),(589,96768768532615),(593,32989308600346),(597,1522266157712302098),(598,74962293182703809349656776),(605,8412728721890346262685),(607,1085495068847743176),(608,113812742193290),(611,132506453811360),(617,1085492869622661273),(623,1013393482733314071),(624,1085491219147604110),(625,136904500150425),(626,1121521666642018464),(629,15302631633),(635,5829873772400663068700),(636,1008919576832491553),(637,1558296054712582170),(638,1558295504352788506),(643,122407429003680743806222365),(644,85763987578907),(645,123314123386407213708361757),(646,7637776301465502171283),(648,4026990624),(649,8892371100401353334960),(650,136904768463032),(652,9187505493131415257245),(654,125359158263965),(656,123160135016604),(657,53332421115933),(658,12987052816778052313120),(659,53330340937759),(660,123155906379809),(661,123154966855713),(662,123155906248737),(664,413),(665,78617229123606),(666,193520556802128),(667,193520556802080),(668,1585381974309830688),(669,193520556703776),(670,32438948806682),(675,194620672491619),(676,9150418327108396056727),(677,227),(678,74961997931187249117126794),(689,132506990485680),(695,128106460790951),(705,8264866511983597060112),(706,86871888314401),(707,13282160193960348811304),(708,297137347494756763937762803746),(709,891425031574052344718489354278),(711,277330306866150144393750085666),(713,136904768413877),(716,1121528812326477993),(717,1080992019110232232),(718,1117020816129196200),(719,9150666051479267508390),(721,1117024658647875633),(729,53332421509149),(730,2271899778879121177442568313651206),(733,9187564032779745624237),(735,131957301805227),(741,4169450606599229530144),(742,1657386792527921200),(743,1657386792527724592),(744,1657386792259289136),(745,127007485812883),(747,15906513073),(751,8855148803290304872478),(755,4206317070399232958482),(760,63779392602162),(765,123155906789409),(766,1675405039931916340),(769,1657386792259280913),(772,206716307144808),(773,1693419988130267192),(774,206716307144760),(775,206716307046456),(777,75263897236610637752328288),(783,74962256073004392680521758),(787,86871888822305),(788,1080950782457413680),(789,8412728694399401336862),(790,544988887332937757),(791,1441218403963764753),(792,62128917176352),(793,355810211233259546),(794,6510305309),(795,14351864145614343323654),(796,1441238752646873144),(797,14499438098204019736582),(798,927827294809759776),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,30790016974870),(804,4169432579003828797472),(805,3514655),(806,3547451),(807,48362899556349870024474730),(808,1035941174060400774),(810,91279507839653695482691598),(811,16175046832),(812,14462490561363849658374),(813,463901001343385614),(814,1441214007192518703),(815,132505983885488),(816,3514649),(817,3186971),(818,74962293182703809685225672),(819,3383583),(820,62129386946608),(821,7261360160768999016160686343028808),(823,1117015865104793657),(824,3547423),(825,14499591230488700059682),(826,14647165183078376472610),(827,14794739135668052885538),(828,1121523315976560841),(829,432),(830,788217906391629963),(831,3186983),(833,3186987),(834,108207716328559133046915130),(836,8855364976076176875535),(837,2213825487468602114080),(838,4169450606595873783822),(839,11806925099258993901600),(840,1044962119358202024),(842,3547439),(843,544997683828817952),(844,100615985512590),(845,3219763),(846,1338782651207984607975840436797446),(847,79172421369905),(848,136347495178269),(849,3579028681705518579744),(850,75264524642109965081100456),(851,3547447),(853,53332488618016),(854,1121531013564604623),(856,1121526065158389941),(858,1080977166776877137),(859,247606446115877198397983440924),(860,80273610948675),(862,708169408146739452767197585440),(863,13577348635934461648913),(864,175925887434784),(866,3547457),(867,6510313497),(868,8782530966338077492384473463119886),(869,10805018680),(870,14647165200672710262850),(871,3285353),(872,14942313105852063088706),(873,15052993570294320398402),(875,3187019),(876,3318091),(877,6510313504),(878,8523422696580052148374),(879,3481935),(880,3514703),(881,3579082731498653351962),(882,8121122872),(883,100067437764751),(885,3187027),(887,1855545172642095136),(889,61479228978961233119319965065135325250),(890,8486434619096563007647),(891,15089945614031377539106),(892,30789479899153),(893,3514715),(894,113652309244507547402813512),(896,80273610948709),(898,5570617367),(900,4169432588351288246304),(901,711649014735487006),(903,1035908187906162790),(904,420),(906,1441184319908610073),(907,6510215200),(908,1040455772025577647),(909,8744783628215493673102),(910,199018785882147),(911,1085497266461343889),(913,481935193277063182),(916,927800904047345706),(917,3416427),(918,1085492869622636697),(919,69823878608786598065922194),(920,1085494517749383337),(921,72845344589573134576918664),(924,66496823744058005826723980),(926,1080944184179867760),(928,1085463728604979342),(929,1085495067773632685),(930,517972787932479526),(932,3481963),(933,131953543487662),(935,1085493969336148175),(939,1116972981198831736),(941,3449209),(942,80273610948714),(943,127008425771215),(944,1121526064352821429),(945,63779392733266),(946,8855364983771751915550),(947,8892393620597372199057),(948,1441182670238515217),(949,32989308665882),(950,409871001766641678),(951,1441184320109936669),(952,481918149437308975),(953,436899197002973213),(958,720663361889706126),(959,788223402808057895),(971,355801964828901393),(976,4243160996958571937823),(977,16175112400),(980,26391433527334),(989,25233924197),(993,94906506713487256041439262),(994,11807033199947459985440),(1006,1441182120080048145),(1009,355801964828868625),(1010,113648177709826064551198776),(1024,517946946456313882),(1025,123314123386406114666496032),(1027,819735405792378934),(1029,80273610948666),(1031,2454431560583041301546289728946210),(1033,927821796849270862),(1035,80273610948698),(1037,1008886590141939808),(1039,1035941176275222675),(1041,508963937799495697),(1043,702593979610554382),(1045,9150670554527931424966),(1046,8121024568),(1047,58830449360938),(1049,409860003831472150),(1051,83568923975735),(1053,1072108970797892674968132771862),(1054,1026944423991435417),(1055,927828394320977935),(1056,12765628834750780792858),(1057,8486322008206566809616),(1058,1288072926217846801),(1059,8855473083357954695207),(1060,289708194589033360018655952924),(1061,50583642456090),(1062,66524144861216),(1073,12986944727088460570656),(1084,130872972157180921396854798),(1094,1441184320109928477),(1103,517946396431958042),(1111,1193225992035504769351963476334033625973735442),(1118,3357573164031870754841),(1121,96723215973965194959642656),(1126,8264852966541709492246),(1127,55617339480852335115362330),(1132,911196410293036462894704099358),(1135,3579028655864109285390),(1137,1080959577744703520),(1139,50031738830877),(1140,13429720619805338624043),(1141,131951865233469),(1142,13208413748962376736809),(1143,196819561537603),(1144,125359426314385),(1145,247605539200129040543652315146),(1146,8264843959346414444571),(1147,62126433763345),(1148,127007553347788),(1149,1008919576698273825),(1150,2629919),(1151,9150621011627119288416),(1152,1117015863494377505),(1153,10551947470165694996502),(1154,10552654589738923859990),(1155,1008906382692761633),(1156,3088705),(1157,1657386792527716369),(1158,1008859099196284955),(1159,15302492313),(1160,3383599),(1161,193520556703775),(1162,409860003831472142),(1163,126450682552347),(1164,3088695),(1165,8264961087025680482336),(1166,11807033199944372977696),(1167,11878727712),(1168,25841274978329),(1169,67706302975003145121497238),(1170,5829828728713110102049),(1171,8855148803293056737310),(1172,9150670554529273610393),(1173,3481959),(1174,30225580672271335360290833),(1175,8486326530506415587462),(1176,66528239034471),(1177,1085468127255675049),(1178,481918149437284378),(1179,8486326528305781686415),(1180,1026937277166174350),(1181,114363102494918),(1182,62126165450784),(1183,1026937277300465809),(1184,11142297321521979711530),(1185,616566985941785177053134708909),(1186,1441214006924009504),(1187,1080949679992873053),(1188,1080959577744670752),(1189,2482463),(1190,1080949679992578107),(1191,1657386792527724591),(1192,108205613165563492789141574),(1193,1585329197751148561),(1194,10551947470165694996494),(1195,10551974509357457203214),(1196,1630427866859126826),(1197,6752310067930112245898),(1198,11142315338119512449038),(1199,11142617133720371707918),(1200,123155906691105),(1201,1855549573440340000),(1202,113812808974426),(1203,3568255355678995814374085643310471410817900550),(1204,1396182408629731366),(1205,2213875027614258954266),(1206,1360219034901405734),(1207,29922832695026112912244742),(1208,132506722082992),(1209,83569394008097),(1210,17594266599438),(1211,14508844018487257410519054),(1212,10551974489564368805902),(1213,2629947),(1214,1085497268139466959),(1215,72543961905588643027984529),(1216,1044962122311065775),(1217,87971601793177),(1218,123705729687694),(1219,1067480117562138763),(1220,932341340871843994),(1221,123705729695897),(1222,55011991501149145550733358),(1223,3514721),(1224,8486452634044761030790),(1225,32439351377949),(1226,391213233845423761867174821902),(1227,3449143),(1228,303),(1229,3416379),(1230,1585329197751590944),(1231,770178762158825498),(1232,716158662817660986),(1233,436899745416740896),(1234,127007553347786),(1235,8892371099300633428145),(1236,125359426871496),(1237,716150961873731630),(1238,15503843494),(1239,3481903),(1240,32989107167257),(1241,67705712620638843091812430),(1242,32989040082969),(1243,936862535235395729),(1244,87971601817747),(1245,87421308977176),(1246,2547999),(1247,8523350638987691802726),(1248,11437765008663691845682),(1249,1040432131183337622),(1250,716152614362857526),(1251,14315123807345938333762),(1252,720663361889706131),(1253,927828395126538267),(1254,1585329197751205905),(1255,824241204979908742),(1256,788217356300238987),(1257,932341340804694166),(1258,2892111),(1259,1085492869623161041),(1260,3416411),(1261,104576031409769848825667615),(1262,788217356501565579),(1263,1843224),(1264,15201202598604196544537),(1265,62871780463815627778539664),(1266,1040432130981970062),(1267,126454307012669),(1268,517946396499173414),(1269,10551803340134145040406),(1270,1035914782559707169),(1271,123155772473377),(1272,711631969956159518),(1273,1035914783498846238),(1274,1035951067315855456),(1275,923333041904107668),(1276,1117025214175510701),(1277,109412029908202684592807978),(1278,30790016876566),(1279,16711983288),(1280,16174882992),(1281,3481969),(1282,3449203),(1283,716158662750707862),(1284,87421711761561),(1285,2170465435547780508135207559380998),(1286,1035927975893524519),(1287,113813010628743),(1288,1116992773346951200),(1289,8892398123648451731622),(1290,53330005327897),(1291,113812742193233),(1292,100952906816085069752877070),(1293,1080950782457413659),(1294,11437526324480712302630),(1295,9150404778920077910054),(1296,614080525880391585920696270886),(1297,1288115257482665998),(1298,644057631560024080),(1299,3416435),(1300,11142315338119445266446),(1301,136346555850807),(1302,1085497816150007923),(1303,127008761307302),(1304,136349642858551),(1306,1171591),(1307,1121528814205984976),(1308,1085492868750647441),(1309,11585073225236054728730),(1310,13577312604388730871887),(1311,72846488503903778604712080),(1313,66526963695648),(1314,13651108582383788974135),(1315,16645005492),(1316,103915594293390),(1317,8523413689381267292294),(1318,109411771653779054783848495),(1320,72846045714492562034884760),(1322,544988887400448032),(1324,4026925088),(1326,98967590600762),(1327,132506722107441),(1328,788217906391597191),(1329,69823878815972524306120878),(1330,788217906391621767),(1332,32438814507037),(1333,131953073455153),(1334,131951059410991),(1335,3449191),(1336,1040445326933450891),(1337,770203507882049675),(1338,14094229639),(1339,32438814482449),(1340,1035943376841785478),(1342,1695945),(1343,9150670557827942711496),(1345,15302664396),(1346,13893034119),(1347,936862532618076299),(1348,136904500322508),(1351,3288653839),(1352,55012028466727876987764790),(1353,1085491219147604166),(1354,8486326528306452881555),(1356,53330273763357),(1357,14094508182),(1358,100617461899411),(1359,125359426732185),(1360,1085491220019650705),(1361,544997681010171936),(1362,62126433886240),(1364,8412539555311223431340),(1366,104577839217715617928265759),(1368,127007687565462),(1370,123616539322239865447612450),(1371,788217356233130129),(1373,1085494518957400233),(1374,13577348635934797389872),(1375,1035925232752582790),(1376,7637740263871517638790),(1377,8892118861434395500689),(1378,87421510402081),(1379,10552249258074939187232),(1380,114363102478471),(1382,1121528813870244045),(1383,416),(1384,1441218407722090521),(1385,262473513392659557448776220682),(1386,13208413754460270772294),(1387,100617193595030),(1388,66528037625912),(1389,371),(1390,1121523315976364201),(1391,1630361895557636173),(1392,94904624852840169098043423),(1394,9187577558973266985127),(1395,12765561280205473407007),(1396,74961665912330613857763511),(1397,10552465377525772836886),(1398,10551893412126692425745),(1399,11806425144171730042905),(1400,932341891298746414),(1401,1728658),(1403,4462655056206179551408873255616652),(1404,544997684231667760),(1405,8892393607397393236000),(1407,777473496689163775217479573531),(1408,100615380738099),(1409,1085492868750647503),(1410,53199119357155448965939336),(1411,1026944420635943057),(1412,810742502202261534),(1413,100059182391339),(1415,96768432914478),(1416,134155184078957),(1419,1085462078800461854),(1420,544757697290793403921059741836),(1422,901329760518984575619112189995),(1423,1666456664415027250),(1424,436899195593818141),(1426,33853944681719847509622818),(1427,247616118703174372530829410332),(1428,10552240221733660123158),(1429,115462009725063),(1430,1121528813870391501),(1431,1121530463808970936),(1432,127008761258150),(1433,136351656132665),(1434,828762947421692051),(1435,8892357587952868163744),(1436,13651113095329265180691),(1437,1085492869623152800),(1439,747764146627912499816143650863),(1441,100616455241874),(1442,127005875232903),(1443,131948911779867),(1444,16711975116),(1445,1121521666642026703),(1446,1040432681274703918),(1447,13761568335255637671942),(1448,1121531013564825808),(1449,824246703410585742),(1451,11806956639300933353504),(1452,932332544577454225),(1453,127558852821199),(1455,16616688715104353167133541411229655046),(1456,936862535235281035),(1457,819754099772031030),(1458,8486326528305781686406),(1460,13355924648406880313355),(1461,127007485771922),(1462,6715331001493094449206),(1463,136351656902713),(1464,819742553489719320),(1465,75264524664630714949877934),(1466,96768767647759),(1467,1026934524561440903),(1468,1360149213027319846),(1469,101167352160403),(1470,123615100291544634567647238),(1471,14315123789751940145186),(1472,1026944424931295389),(1474,14905419600110645796898),(1475,1013430876330262673),(1476,55011991501157942717718582),(1477,1085463728873414798),(1479,8486322025257252274310),(1480,96218408665226),(1481,1044962122311000233),(1483,936862535235526815),(1486,8117414157133615882380),(1488,1085497266528559277),(1489,62871780391747587306209334),(1491,15369437304),(1492,96218677100583),(1493,114363102011527),(1495,13651113095330338922551),(1496,9150670557827942441133),(1498,2089335797133173826439968242941962),(1500,2028404386284037909946376149786638),(1501,1040456872140914830),(1502,792375319070627035314632597536),(1503,1121496924475826326),(1506,96218408771726),(1507,125358487232654),(1508,1026934526239301767),(1509,824250002012627091),(1510,1040432681274695830),(1512,12416573609),(1513,10551803340134145040398),(1514,87421443252359),(1515,11437499272096421175334),(1516,1013410532143898771),(1517,1117025214175502509),(1518,1080977169931051089),(1521,100617193644201),(1523,100617059221639),(1524,123155772055610),(1527,8301958174457740894356),(1528,788217355763310608),(1529,824246152782233734),(1530,11142090152090762821673),(1531,1121523315976560825),(1532,824246152782291087),(1533,510083890325488161882828259462),(1534,1035927977571672118),(1535,6457072074813548388382),(1536,1008923428546789520),(1537,1013430875927601309),(1538,96768768704678),(1540,13577348635934797389871),(1541,8892141388778314014750),(1542,1121528814205984944),(1544,16108036281),(1545,123709018054809),(1546,13355929156955920621615),(1547,96218407903247),(1550,1099008064873668765),(1551,411078048925822023393198867443441444667426),(1552,1080981022584717456),(1553,12322780866295170981919),(1554,96768768655499),(1557,74962256293718159898493070),(1558,788217356501524614),(1559,716156463526002742),(1561,1582191371073917348503010435743750),(1562,752189109372567687),(1564,13208386729564038815782),(1566,702645112874147868),(1567,130303940485286),(1568,15906463915),(1570,1035941174060302419),(1571,16175112368),(1572,614091105974070521880817033383),(1573,101167351988383),(1574,824246703410618515),(1576,828762947488833683),(1577,720663362090942603),(1578,788217906391654539),(1581,14462490573459618586630),(1583,1085481323139948679),(1584,6789226074074862731402),(1585,7637780809464249835658),(1586,8265069165717538734161),(1587,1013406134097330321),(1588,6789226069126523469958),(1589,828762948898177171),(1591,1121523862846480534),(1592,100615447625752),(1594,8412526041763293757582),(1596,1040432681274695839),(1597,13355924648408021327914),(1599,62871780364736984255660168),(1600,9150670554527931170984),(1602,125359426871453),(1603,75264524642111064458494120),(1604,1026919682631073959),(1607,1012654900665982928595003260938),(1609,18777373921608059924081185396179214370),(1610,2028374673607142817089751238328326),(1611,1040432681274720431),(1612,11437499272096421175318),(1614,1116992773749678110),(1615,810742502202212376),(1616,98967590600810),(1617,1026919682631098536),(1618,8486430115490425069607),(1619,86871887831067),(1622,1008919573410086987),(1625,1008905284121591904),(1626,123155906756641),(1627,1121521666641600657),(1628,792729753228730503),(1631,428),(1632,32342123247850964247633937),(1633,810742502202146832),(1634,824246703410528401),(1635,1035926881885814886),(1636,1630433370859986986),(1637,100615985512463),(1639,1085495067438088337),(1640,355810211233259542),(1641,1080987069696835665),(1642,67706339863979995392180257),(1643,1441214007192444960),(1645,8265069173412978876431),(1648,1085463728873529489),(1650,747804643539490373091471999016),(1651,10847144907794660253719),(1652,12322933991431280402446),(1653,720663362091032723),(1654,411078048925814595148352666896638757109794),(1655,788217906391629969),(1656,7342512083313423121744144143638577),(1658,932341891634380939),(1659,87421711687819),(1660,117570471193471488694116358),(1661,132506252337312),(1662,117570471175457090184601610),(1663,8412728728487885799577),(1664,112443752355270242096021554),(1665,10884029392041627942946),(1666,9187564041576979857568),(1668,1026944424863801489),(1669,11843327642267988451354),(1670,13023919262985399754778),(1671,13872496542763753201720),(1672,11806461172968749006865),(1673,1085492868750606512),(1674,6288294709540321106910483858055195),(1676,824246153520504977),(1677,503637843795665278203456558679590902759458),(1678,549957784193497929607120731413282958934050),(1679,122406174417886809864421391),(1680,1085491220019667089),(1681,1085495068646301872),(1682,11585037196439035723823),(1683,9187559539074045223080),(1684,1085497268072161425),(1685,1639371844329496620),(1686,1085494517279621265),(1687,1837530227933798444),(1688,123324084731801904668377138),(1689,1010270902122921203043815292947),(1690,487304290122605574901487157182466651111458),(1691,103916131229862),(1692,86441553765684210439553055),(1693,2028404384168196360188290884845583),(1694,101167352111273),(1695,1116992773615460380),(1697,123709018071197),(1699,175925887369248),(1702,1008885487811043375),(1703,1121528813870096557),(1704,9187527987483609186358),(1705,123155503333409),(1706,1121528812259319953),(1707,819738701105192983),(1708,136349642866745),(1709,113260301500443),(1711,8855256889684113629238),(1712,1116992772810154000),(1714,828762946549137542),(1715,8265136755452319170704),(1716,86871821664399),(1717,13826089103),(1718,927828394523099279),(1720,67707963312575267686416417),(1721,1117024661197946937),(1722,9150666047629634240544),(1725,8855364983772758269967),(1726,100059182260251),(1727,10552181678238582693913),(1728,55315034689386229911437448),(1729,136351119769643),(1730,544750442628967482334200848523),(1732,79170877399087),(1733,269901153960467280018316476444),(1734,1085491219147350155),(1735,725166961717624848),(1737,1117005969499996217),(1738,9150404814659709632569),(1739,103915124400186),(1740,1080917242319331386),(1742,27203930336646697224339496),(1743,594245071879327059109264850984),(1744,7674566190327541407759),(1745,1116979579207491614),(1746,122407096840672632358789126),(1747,1121528813870252237),(1748,108203104088588605979025455),(1750,15975709130773181620269),(1751,136347495292971),(1752,131948911910955),(1753,927828388549615631),(1754,109412029912708484048576559),(1755,125359426347153),(1757,98967590600794),(1758,132506722214096),(1759,927820694115704847),(1760,8855148803290573307934),(1761,103916198355110),(1763,1117015866649149592),(1765,7600878300367975481376),(1767,12322906976431257542670),(1768,927827290380279867),(1769,1040456872476926094),(1770,1085494517749637296),(1771,7600743167640612773912),(1772,123709890822172),(1774,14795212040019890470978),(1776,684610372191936536),(1778,824246703410618513),(1779,111230326070596805665177648),(1781,8523224525001301680266),(1782,67705712670180088998838368),(1784,1035913683047768091),(1785,74962256293718160435437736),(1786,1612345298024603689),(1787,11584825526706189361181),(1788,1121528813870227632),(1789,86871888060443),(1790,13208765039629923311714),(1792,6457076578413041164321),(1793,123155772538913),(1794,126451555524666),(1795,91277847448039477437923375),(1796,1080950781652107297),(1797,87421711753355),(1799,116010759012502),(1803,614090803521236661190160408609),(1806,4169432588351288238112),(1807,10604478497),(1809,8523422696578978332817),(1810,9150301219222755262584),(1811,69823804965943084227870822),(1812,87413389221911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c6a885cb10ad 0x19f40dc810906a3 0x15bc26584dd029a 0x15842d684d5059a) (w 0xf3c25880650016 0x152c0088a2d0b7e 0xa9c1468301048a 0xd443d08728829b)) (q (w 0xb366b88dcb088e 0x135416684c913a1 0x15d42b982d7130e 0x9dc2d6814d187e) (w 0xf4418085610a96 0xa9c146805b00ca 0x53651686210c46 0x30ac11282451441))) (q (q (w 0x9dc2d68a2d029a 0x1841e883010a96 0x5ea0a6c2a7051a 0x16dc21d81f51ae2) (w 0x13240168b4913a2 0x80c510838109aa 0xf4413b85ad066a 0x15c4310806100b6)) (q (w 0x157439782251726 0x26042b982c70022 0xa34311854b0602 0x5342bb8065054e) (w 0x5ec30c8a2082f7 0x15dc4c08573044a 0x16b4146861b029a 0xc042a582a704ee)))) (q (q (q (w 0x536153828f07a2 0x1d20bdc5310d75 0x3104538414d829a 0x7d6153828f029a) (w 0x80e43688e70fa1 0xb1e3ec87450fad 0x21ca101c2030b66 0x65a166c8750e8a)) (q (w 0x1d144b243018986 0x7d418082031156 0x175c1eb8c25044a 0x3634230871b08c6) (w 0x19402d8061019a 0x1884147828d1882 0x9dc2ae80750c46 0xa3a02dc14d054e))) (q (q (w 0x16c2df843b019a 0x17c202dc2a7029a 0x19341848d250652 0x6240ca40618cf6) (w 0xd8c32340cd973a 0x1d44588855061a 0xdbc307414d90d6 0xc0c1d085f71b3a)) (q (w 0x1d407e83530636 0x6241ad860e8313 0x30e42e883f3044a 0x15e42d885af15aa) (w 0x37cc4548de70a8a 0x22ac2a582d717c6 0xac44958a03115a 0x1c443ad8acf144e))))) (q (q (q (q (w 0xb3a0c4c0751162 0x126c1a78c2501da 0x8946128c6881db 0xc7445485791872) (w 0x22ac0c4849b01da 0x22c4158892b115a 0x62608d814d00ea 0x12c2a280ef1769)) (q (w 0xc0c2cf83b31152 0x3f41a983990432 0x21fc2a58dad0356 0x8945678a27114a) (w 0x53416f82c112da 0x43c14088ad0236 0x19ec34a88ab0312 0x3672077c86b00ea))) (q (q (w 0x16bc56a83f30bee 0x151457c82291a1e 0x22a46f3839b0732 0x3bc1ad80730cba) (w 0x43c4b682df044a 0x22b4455854b0312 0x280c33d86950d8a 0x1c443ad82b11256)) (q (w 0x3be43580751162 0x152c0398ad91151 0x1ce1ad88b1115a 0x22a40c4c5791871) (w 0x21544b6810f1be6 0x1cc112826517ae 0x22b4455854b06b6 0x24ac33d86a70d2a)))) (q (q (q (w 0x21ac03a88b10562 0x9144b6810e80e7 0x287442a41f5844a 0x8940c488a903ea) (w 0x1a9c34a88ad1156 0x22c4158892b0cf6 0x287a101c86b00ea 0x1cc077820306ae)) (q (w 0x89a132c86b00ea 0x39c1cd82df16be 0x43c2fc83b31a4a 0x15dc137824f0c16) (w 0x22a42cf857304a6 0x994011834515b2 0xd5c42a814d061a 0x1d6c07780730406))) (q (q (w 0x22c433d87110c9a 0x205443f80750a96 0x21ac45688ab114a 0x2b140ce87ee80e7) (w 0x1b1416f89450582 0x1fba077c1610d2a 0x46c043819f036e 0x3bc1d9414d82c2)) (q (w 0x3be08d867b0502 0x1a041c783990ce5 0xb3c11b829304ee 0x205416b8255180a) (w 0x19ec326830d114a 0x43c112856100ea 0x33c3c4419d90d6 0x33e0db89ab015a)))))) (q (q (q (q (q (w 0x304c4b286b51145 0x33c3f78dfb1aae 0x46c19f8161029a 0x1744231810f07ae) (w 0x22b443582b11406 0x3ac5a785fc819f 0x17bc2f984b70652 0x227c40085a1050a)) (q (w 0x3bc0ce85cd019e 0x8c2b985750aee 0x152c5eb8349044a 0x22b4455881510fe) (w 0x1a9c18680730c0a 0x289c1588a030cf6 0x15844358075159e 0x173c2c485cc819f))) (q (q (w 0x1d3437584aa81df 0x340425b80eb033b 0x3bc2d085ef0be6 0x227c400827d0646) (w 0x289c1588a03061a 0x12dc0ce4203959e 0x16842f785f31a02 0x280c186827d01de)) (q (w 0x39c5678a270562 0x281c3f740e78406 0xe741d687cf1772 0x229440a887f106e) (w 0x5840a680e7071e 0x181445588150406 0x21ac33d864d061a 0x1d41ae811b0ac2)))) (q (q (q (w 0xa1467e87ee81cf 0x18fc3c4838f156e 0x20dc17282eb0756 0x21fc1ae80e704b6) (w 0xc3445588a5102a 0x21ac03a867b0c9a 0x5341d940e78236 0xd14073810f1452)) (q (w 0x19ec34a830d1156 0x36fa073c86b00ea 0x1f3c0d981e112ca 0x18dc67c81690fde) (w 0x12c2e685b10c7e 0x205443f8087151e 0x5841588a03114a 0x53416f895c829b))) (q (q (w 0x8b41d98d250646 0xd3412b864d0d2a 0xe3a0a6c67b0d4e 0xb5c16782770756) (w 0x5f444f416990d6 0xe741d6801f1772 0xc00085a1071e 0x19fc3aa82371a02)) (q (w 0x16c431f86450cc6 0x43c1ae81690b9a 0x15cc2ba8577029a 0x39c1a6822504ae) (w 0x21fc2a58561019e 0x22b445588a5102a 0x1a9c18680730c0a 0xac4501867b0c9a))))) (q (q (q (q (w 0x21ac03a8acf144e 0xe137824e8003 0x101c6d4859b021e 0x1cc45586190aee) (w 0xe842fa82b11256 0x289c18680011152 0x33e03a886b159e 0x12ac5a48ddd0dd9)) (q (w 0x3ac38285670af6 0x12dc067835b0692 0x22a42a283a10be6 0x1a9c4958a270002) (w 0xc3433d82b1159e 0x229443f88a700ea 0x1cc43588ad1156 0x1c5437b8d308003))) (q (q (w 0x32dc3c440cf877a 0x73c0eb88a30f9e 0x1eb406780e792e6 0x17d430c835b06fa) (w 0x229440a88a70742 0x1d42a2860510d6 0x229c073414d9156 0x33c428840e78f5a)) (q (w 0x5a61588749077a 0x4d42fd861d0305 0x186428a812f02aa 0x39c1be8bbf09d2) (w 0x142c593412f8372 0x1b1c38b842b096a 0x1aa41b984d51146 0x36ec14986770c8a)))) (q (q (q (w 0x1d8c4b6810f1a7a 0x186407e85f5044a 0xc24097816906b6 0x15ec2c9814d0606) (w 0x205443f85770afa 0x1cc30288ad114a 0x22ac2a2800110aa 0x19ec34a85310d76)) (q (w 0x21ac03a8acf144e 0x53610c8d26825f 0xef449e82551929 0x1eb407382930e2a) (w 0xd6c1bd837d1b76 0x894013814d01fa 0x24ac0978c390ace 0x14c42a282b10d76))) (q (q (w 0x229440a80750ac2 0x1cc43588ad1156 0x15ca097c00110aa 0x152c09788a91822) (w 0x2444377810e82d3 0x39c0b481f5048a 0x1cc456835b06fa 0x4bc454800110aa)) (q (w 0x13544ce88a282d3 0x18943088b5b1122 0x3bc3e785ad0a3a 0x1c541cb839b073a) (w 0x1eb4073894519ae 0x1cfc16f83e709ba 0x2444087898f0d76 0x152c0fa82450d26))))))) (q (q (q (q (q (q (w 0x21ac4568815114e 0x442a80730c0a 0xd5a073c12f1152 0x5a407385750992) (w 0x442a812f1152 0xc2cd40018a96 0x21c50b4003880e 0x213a073c3b50cd2)) (q (w 0x4be43a88731b52 0x2d0c31a8d190fad 0x11e464941698292 0x1c540cec50102fb) (w 0x76c3638a150e2e 0x21740fac67b0d8a 0x254c3c881690407 0x221c3da88d7116e))) (q (q (w 0x443988211182 0x32fc4c784d509ba 0x1b14701868e82d3 0x16f460e42278cf6) (w 0x43c1bf8856846f 0x22e44368bd106f6 0x6640dc80ce849f 0x1ac442b8441061a)) (q (w 0x32cc6938333066a 0x89c28e8237049e 0x22cc4fa87af07aa 0x22d443688bb1032) (w 0x28141ad860500ea 0x19ec34a86c50e22 0x94e0ed83b8849f 0x24f443b8db511b9)))) (q (q (q (w 0x18942d68c3f021e 0x95e16b839709fe 0x94c24485110db6 0xac43a48169049e) (w 0x135426e84d900ea 0x1854608835b099e 0x1b6c3a4825682d3 0x93c15884890a22)) (q (w 0xd6c26784d900ea 0x5a465a86151822 0x672127c4dd09aa 0x144438b86db0732) (w 0x235c45b819d8912 0x21cc41088c1110e 0x13740008cb5049e 0x5a60b4835b09aa))) (q (q (w 0x93e5b182370f8d 0x13dc0918237193d 0x20cc22a83d5049e 0x95e1298cb2849f) (w 0x94c132c1191bd9 0x380c0dc89b9031a 0x135426e826f996a 0x13bc36d891a851b)) (q (w 0x17d4300876301fa 0xb7c07342a780ea 0xf5c07e8853108e 0x30e42b38da90432) (w 0xa9c30c85770b36 0xa042a2882f18f6 0x137426c800100ea 0x29bc0b4828d09aa))))) (q (q (q (q (w 0xc0633d86950e22 0x2bbc08d835710bd 0xc7646e84090f6e 0x2bbc16f839b19d9) (w 0x235c38a892119ae 0xc0441088c10f6a 0xa3426e831d0502 0x1b14567872b02d2)) (q (w 0x235a180c67b0d2a 0x230444387b50406 0x22f43c042039042 0xf5403d87750ef2) (w 0xc7665f898f139a 0x1ee43fd88bd10c1 0x2c6407e891b063a 0x186428a861d0c02))) (q (q (w 0x4180810f0006 0x18140b48ba7051a 0x136426e84d5099e 0x3342bb8514863b) (w 0x1404035807b0cd6 0x21a43c1846308f2 0x273438b86db0846 0x21b41ea851d0c62)) (q (w 0x21bc43b88731c0a 0x13640008075063a 0x18145d384cf09aa 0x32fc4c78169051a) (w 0x1b6a18ec71114de 0x1f1a19ac86d17d2 0x246c36d850509ee 0xc30c860101fa)))) (q (q (q (w 0xc7419a8301021e 0x13540b4828d0002 0x1f2c0fa430189ba 0x1e6c3e087c70fa6) (w 0xb4a18ec505128e 0xd8416b89c117e2 0xd163888997142a 0x26e41a283370ee9)) (q (w 0xd363a88d00868b 0x1ee42a283c70e2a 0x11ec46488dd1116 0x1d41868345139a) (w 0x1c445028cbf131e 0x1c5c215867b0d8a 0xd1600086db0a02 0x6cc42981471745))) (q (q (w 0x21845c48631036a 0x80c231831d068a 0xd1600087170db6 0x1ebc42b830d019d) (w 0x206445989f5090e 0x281403a83451176 0x33e33d86c50e22 0x21a43c18a250679)) (q (w 0xcd41ea8631139a 0x263c067887710da 0xc040cd8c4b197e 0x18140b48ba7051a) (w 0x136426e84d5099e 0xc060a680fc819f 0x1e343bd878503e9 0x263c4e687810eea)))))) (q (q (q (q (q (w 0x15145d741f5997e 0x7840fa88dd10c2 0x281436d8203063a 0x2ebc42b41f58e22) (w 0x1c4450281f513ea 0xcd44e68d8e83eb 0x263c0fa887710da 0x172433541f5997e)) (q (w 0x213c3188479142a 0x21dc4398e050f4e 0x10ac3888a6f10de 0x378219ec6db0e2e) (w 0xc344f985ef117a 0x11e42e1866a868b 0x218415385a50c62 0xd1442f885917fa))) (q (q (w 0x10ac280833d0406 0x7d448d87170db6 0x135426e80010bea 0x281453780cf051a) (w 0xc0415887490e22 0x15aa067c07502d2 0x8bc46e85690896 0x1c4453780751b52)) (q (w 0x80e10188b683eb 0xb7c1eb80e71949 0x215c22c8c390c62 0x80c0fa885f10c2) (w 0x15dc001810f025e 0x29bc34a80cf0c32 0x137400087110cf6 0x18145d384cf09aa)))) (q (q (q (w 0x1d40b48301051a 0x21b431888688007 0x18c442940cf90ee 0x30b408740e790c2) (w 0x24f41138c650fe2 0x215c44982bd117a 0x22ec45c84870f5e 0x5a613780cf0002)) (q (w 0x78461682ff0051 0xb543a580da8053 0x93c44f808704ee 0xa43b28177122a) (w 0x141418e807b046e 0x1c5c36d846317ba 0x5a4073800100ea 0xf541ab826f019e))) (q (q (w 0xf5c01684c907da 0x156c2ca8c110c22 0xc2b98575145e 0x136426e84d5099e) (w 0xc341d940038a96 0x2f546178a908053 0x7643c0402d99ee 0x1b6c282885481cf)) (q (w 0x26c20b4c7c703aa 0x135426b814316de 0x1f1c1ce816910ae 0xf246e34169909e) (w 0x80e318886083eb 0x2182113c8f10f01 0x117c42e8bfd1bfa 0xf7c6e984810e9e))))) (q (q (q (q (w 0x1c4448a8a6f010e 0x1e040e08855109e 0x219454184cd1b6e 0x5a442d87a509aa) (w 0x3ca0e0c4d70fce 0x6d211bc3d5087a 0x2db40a3824f946a 0x8dc0e0816903c6)) (q (w 0x216c6018541099a 0x135c0b481c103c6 0x3620e0c1690a36 0x150c1f8415982b2) (w 0x191436984b50ec6 0x21744298d470736 0x2184498899d0b92 0x213c428880510b2))) (q (q (w 0x10ac29887030d76 0xfdc0e088570db6 0x2194303836f06d6 0x1b4c2458d46846f) (w 0x21520bec47902fa 0x9f41cd84a302ee 0x46c5dd892884df 0x255c4198853010e)) (q (w 0x1bfc369850f08d2 0x217c13786770c8a 0xdbc2fb817d10c2 0x183c3048b6f06d6) (w 0x216c428880510b2 0x219442781690316 0x32fc32587590d76 0x244c36d842b08c6)))) (q (q (q (w 0x1f9c0e585310e06 0x12220bec1c110ae 0x181c369839b156a 0x2162fb85f9010a) (w 0x12d42b08bfd0ec5 0x191439086d30dfa 0x214440288590ce6 0x9be2e085310eb2)) (q (w 0x9bc1cd8a5f1a8d 0x1b941b5836f046e 0x5f42bb83f7010a 0x244c36d84630856) (w 0x14c435d87030396 0x2144402885910ca 0x213c3f381c110ae 0x8de5a8862482fb))) (q (q (w 0x118c31885e110c1 0x9be0e088570e2e 0x7540e9822710ad 0x23c448341d390b6) (w 0x89e0dc802d10b6 0x74e11381d30f8d 0x215c113c1c100e9 0x74c3d281db051b)) (q (w 0x215c26b87a483a7 0x74c3c081dd03ae 0x75e0c0898283a7 0x213a153cb6f08ed) (w 0xbfe3f38855122a 0x1aaa180c07f1631 0xe3a18ec86d17d2 0x12743b340318062)))))))) (q (q (q (q (q (q (q (w 0xd1635087de867b 0x101c2018dbd0c49 0x291c2dc8c1d074e 0x243c701434f843a) (w 0x87c4f78ba1092e 0x87c26383a70b72 0x376431243518372 0x6e410f84c686a7)) (q (w 0xbe41a789ee86e7 0x195c10e83ae86ff 0xd441b985b906fe 0x1c453982b286a3) (w 0x1c62dc82f90142 0xdce3e481d510d9 0xc34400877115fd 0x19ec326837300ea))) (q (q (w 0xe5c4f78ce1021e 0x13921bfc2a5074e 0xe060dc8d0513ae 0xe9c1c0837f0bf5) (w 0x243a1bfc351043e 0x1c414882b300fa 0x380c2fd81b91586 0xdfc10f89ef05f2)) (q (w 0x165c19e40718b72 0x43a148c5b9065a 0xecc109833d94ca 0x2e740ca81610302) (w 0x1fc1058a3e8427 0x17fc29582130556 0x6e42dc821f0c4a 0x138a105c29112c2)))) (q (q (q (w 0x82e186820b0a3e 0x7740ed83b90f06 0xdfc1488075043e 0x632109c35100e2) (w 0xa44109886d0416 0xdfc03a821f00e2 0x87c1a8838106a2 0x17fc108823680e3)) (q (w 0x16e410f851b0c4a 0x381c45b420b874e 0x1c5c34a886d1172 0xbc408786910cf6) (w 0x8dc3a1846305ae 0x1c410b833f0c22 0x84e2dc86250bfe 0x85c60682f10d49))) (q (q (w 0x82c1d382128557 0x82c28f8b488417 0x236a105c34f043e 0xe8a1a7c87b1c0e) (w 0x197c312435186ba 0x87c10e831907aa 0x243a1bfc5b90ac6 0x7dc17c85e1092e)) (q (w 0x82c0fbc5b9043e 0x1c5c34742f989ae 0x1784231867b0d8a 0xe0610580710b72) (w 0x19ec362863d0d1d 0x14842758a7f0ebe 0x291c1c082a90c4a 0x87c17c81e703ca))))) (q (q (q (q (w 0x87410580710b72 0xe5c686853a85f3 0x1784600846306fe 0x87c1788bb10dba) (w 0x4dc03a80710b72 0xdfc014810e86ff 0x118c38b437f80ea 0x16e417885e10703)) (q (w 0xb5c15080c4875b 0x1a546f882c1006a 0x1dc433d865b072e 0x28d41d6810f0502) (w 0xdfc0b081b7010e 0x8740fb81e5026e 0x1c42dc821f042e 0x2ccc186854b0416))) (q (q (w 0xcfc26b866f00ea 0x21a201ac2f91456 0x28420fbc7cd1326 0x284210bc33f05ae) (w 0x15d41eb8451151e 0x87615886df044a 0x8745eb853f0639 0x1a9c19f8b6f0a96)) (q (w 0x294210ec4630cf6 0x178410e81f7091a 0x1c42dc821713f2 0xd45b780750416) (w 0xe746854035867e 0x1f6443a816d0ede 0x46c323421d9156 0x8944f442a18362)))) (q (q (q (w 0x43c13b82f1059e 0xa840b08029072a 0x874288839d09ee 0x1d418680710416) (w 0xa844cd8ace8543 0xa8619f8b6f006a 0x178423184c70639 0xd42dc821f042e)) (q (w 0x85e15080710416 0x247c2f084630639 0x87c19f8b3309a6 0xd410580710b72) (w 0x2a3c39142a1842e 0x1a9c1ce8bd70f9e 0x19ec288848903ee 0x22c42d988be83ef))) (q (q (w 0x7dc1b18d3f09a6 0x82c038821f067e 0xa8410b803500ea 0x37ec34a8b3e83ef) (w 0x43c014867b02c2 0x92a17cc2d705e2 0x6cc4c4808108ae 0xaca040c1611bf6)) (q (w 0x20e2a580830596 0x32720d9c28b19e9 0x192c4cb8bd71446 0x21c35986af044a) (w 0xa945248a3b059e 0x6cc2a68083072e 0x120c0408029021e 0x177423181f70e3e)))))) (q (q (q (q (q (w 0xa8417c89f90bc2 0x82c03885b9067e 0x85c01a80750a96 0xd4515821c806b) (w 0xd603a820b00e2 0x21d40b6839d1001 0x1d410588ab0fb2 0x124c32f82128103)) (q (w 0x20e2dc85e1006a 0x250c30884eb0c49 0x178419f8035043e 0x36a20d9c5b90bba) (w 0xa43888df114de 0x17742bb81b3021e 0x152c01a82ab0416 0x20419f85b900ea))) (q (q (w 0x37c411787a88367 0xbc408780290502 0xaac10581b305ae 0x16e403a854b006a) (w 0x3402040c081067e 0x19143a887270682 0x6ce1ae835f0cee 0x20c2d98a8910d9)) (q (w 0x14442f0839708c6 0x29bc50281b3123e 0x21ac4398e050e22 0x2043e4886f1012) (w 0x152c01a86050556 0x87c19f85c100ea 0x82c03885b90526 0x1c616d8d34806b)))) (q (q (q (w 0x228a040c66f0d1d 0x2424360408391ea 0xd1a0fbc3630c16 0x1782105c34919ce) (w 0x2d22109c5b70906 0x984244421790b6 0x74c237858704be 0x17846af42618ac2)) (q (w 0x10d453182c90162 0x214c4d28a2f137e 0xf24231856110b6 0x2c2c672428b879e) (w 0x219441a882d06de 0x178451b82d705ee 0x98443087810b6e 0x1c94145846f08e2))) (q (q (w 0x140419786d10cfe 0x15842a5885110b2 0x1b6c38b842b08c6 0x1a540e981c110ae) (w 0x21442442618cf6 0x1b9412f829b07ee 0x2dbc3e28ad1105a 0x1aec432890f0f4a)) (q (w 0x14c438b82170a06 0x201442c88550db6 0x62c42d81d310a2 0x2160e0885702d2) (w 0x5a40f5802d02f9 0xb604281c103ea 0x218442982610959 0x1e0423e847108f6))))) (q (q (q (q (w 0x216c0e98717005a 0x2141e481c110ae 0x281427786f282fb 0x1c44417847b0a02) (w 0x21645fe87170db6 0x85e42f81d310a2 0x24429d89d51431 0x1584713885308e2)) (q (w 0x74c2a58b0b042e 0x181421183cf106a 0x2d8c17d826e842f 0xcb42db8237074a) (w 0x215c0e9846f10c2 0x5a428f83c90382 0x2d8a137c463010a 0x16dc11b8d55074a))) (q (q (w 0x8de28f83c9065a 0x2c2c1308bfd105d 0x20d4042840b10be 0x217c585824684c3) (w 0x2694221885d0b5a 0x8dc430847904c2 0x1ec231826f10a6 0x21540be82170f02)) (q (w 0x21441a81690a3e 0x74c38b81c110ae 0x217a0bec1c110ae 0xe5427e85eb105e) (w 0x266c0bb804d009e 0x74c48a8acf13b2 0x200c12e8c32842f 0x47410b86430c6e)))) (q (q (q (w 0x245441985010242 0x201442c86db0e2e 0x70442b81d310a2 0x213c3f3817d056a) (w 0x8de42a84dd0f4a 0x118c016845d07bd 0x1f9c48a80870e2e 0x70442b8855109e)) (q (w 0x18da130c1d3046e 0x1e04205825d02c6 0x140400e802d04c2 0x215448a8833042e) (w 0x213c11b86db0e2e 0x214440288590fce 0xb60e0885703a6 0x28240ef8a6516d9))) (q (q (w 0x78407341f583ea 0x51c5e481b510a6 0x1e9442b885b0172 0x5f401681f509ba) (w 0x39e0b481c1010a 0x214c0db84c9172d 0x1c5c0ec8463131a 0x215c0e981e10f02)) (q (w 0x7d426e87a5056a 0x2db40e0808502fa 0x2160b4802d01ce 0x21462a89b91389) (w 0x5f4016816901ce 0x2e4700881a805b 0x80c42b40858166 0x206a073c1d310a6))))))) (q (q (q (q (q (q (w 0x346a00bc01703ba 0xd8c36041698736 0x19ec36283b682fb 0x6e41ad8c4a83eb) (w 0xb7c52c865d0407 0xe5c1ce8352842f 0x8de2ae855f079a 0x318210bc17b042d)) (q (w 0xd6c0dc8c4d13ba 0x29dc0fa8a590faa 0x43c633878f05d6 0x85e0a48237042e) (w 0xb742f2849f1985 0x87c10d822105ae 0x296212ec55d0ab6 0x311c16b81f50406))) (q (q (w 0x21c411b82171196 0xb7c12e88ca8407 0x15742ad897c842f 0x330c24f87a284bb) (w 0x86c12e8897108a 0xd6212ec21f0442 0x62411280fd0a92 0x29bc12e88cb118e)) (q (w 0xc0c65f864b0e22 0x331c46980750ed6 0x87c110821b046e 0x2c24453887102ee) (w 0x86c10f84d50406 0x8942b9425d8442 0x156c2ac809b0586 0x9845ad889684c3)))) (q (q (q (w 0x43c10b82b1135e 0x80c584825d1302 0x88410d855b0ab2 0x27fc6ca4203843e) (w 0x87c10d822106b6 0x8dc0bb8800842f 0x229c101885b10e2 0x38a4288425d80ea)) (q (w 0x85c11b88011932 0x19ec353825d0fea 0x1d4438820310b6 0x85e1ad88ce8407) (w 0x1eca11bc0bd029d 0x76c1f7885b013e 0x29643ea830d02c2 0x22d454c8771126a))) (q (q (w 0xb5c12ec10f0406 0x2962130c8c7188e 0xb5c17b878f03ba 0x80c45a8261188e) (w 0x14c4381853484c3 0x189427f8dbd08c6 0x156c2af8261072e 0x1d410188b50aba)) (q (w 0x52c5f3426190e2 0x2604145c00904df 0x80c45a855b0ab2 0x6a466142a184c2) (w 0x86c0ee83ef04ae 0x80c45a821f0442 0xaae542800884af 0x80c45a82570db5))))) (q (q (q (q (w 0xa846ca420389fe 0x95c360835b13fe 0x1aec1018625072e 0x86c2ae855f0a62) (w 0x212a101c21f0442 0x105c31b8da50952 0x8a4417863f041e 0x13fc00f8cc70a8a)) (q (w 0x894312895d0ae6 0xe5c1cc839b0d2a 0xa0412e867b0f52 0x231c101810f05be) (w 0x157c2ac80750002 0x20742ae855b0a9e 0x87c110821b110a 0x80e43882611196))) (q (q (w 0x249440d421b91e2 0x8864b080a5043f 0x95e052893f08b5 0x95a12ec93d10ed) (w 0x29ac6a342578406 0xa8603482d484c3 0x107402e804307a9 0x80c49f80a504ae)) (q (w 0x1fec64e893c8087 0x296140865a80bb 0x80c26484d11271 0xace1018db684af) (w 0x26a2165c20307a9 0x80c48742cf8406 0xc761018a8285f3 0x24e2108c2030421)))) (q (q (q (w 0x80c54443418406 0xd661018a9e86a7 0x4a00ac2030029 0x80c00740138406) (w 0xdfe1018b48801f 0x2cda1d6c2031675 0x80c27543af8406 0xede10184e2876b)) (q (w 0x14721dcc2031695 0x80c5bb43c78406 0xf461018bba879b 0x12521eac203178d) (w 0x80c58143ef8406 0x101e1018c4887ef 0x1462204c2031a11 0x80c583443b8406))) (q (q (w 0x111e1018ca28883 0x12b2225c2030cc9 0x80c64244558406 0x11661018b8088af) (w 0x31d222dc2031471 0x80c396447b8406 0xff610183fc8903 0x20f2245c2030a25)) (q (w 0x80c15144958406 0x125e101893e8547 0x322224dc2031551 0x80c531449d8406) (w 0x12fe10184be895b 0x321a269c203196d 0x80c25d44e38406 0x13961018e228977)))))) (q (q (q (q (q (w 0x25fa275c20319fd 0x80c68244ef8406 0x131e10184c689ef 0xffa282c2031a25) (w 0x80c31543ff8406 0x1136101844c8a1f 0x54a101c2030db9 0x546215815107f2)) (q (w 0xf040878281105d 0xbe21fcc867078a 0x10ae4d285e1086a 0x2912289cacd06fd) (w 0x145656d83c3078a 0x22221fdc3fb14fd 0x2b6c2f943f987f2 0x1d428a88668a33))) (q (q (w 0x1e1423886a28a2b 0xefc0d881b903c2 0x145442881490782 0x147e5798a748a3b) (w 0x6040bf8b430d72 0x148628a88510292 0xb74126451d8a3a 0x147443e80bf1072)) (q (w 0x1e140dc8699010e 0x52429081b103c2 0x936440851510a2 0x1d41e183c50a31) (w 0x219a28ec3030a33 0xd541ad8511073a 0x1f2c0ea81490a3a 0x220428a8851049a)))) (q (q (q (w 0x14761ce8df6849b 0x1c441818a6f12a1 0xe1c43345218a32 0x22043f581cb14b2) (w 0x20e2295c24d0a32 0x14ac16b82bb05a6 0x29bc043856d044a 0xefc3888975022e)) (q (w 0x9343f581cb078a 0x148408d88871102 0x21441e283bf110e 0x21c1e845218a2a) (w 0xad41fc452b8236 0x279408d85328a6b 0x20bc18182771386 0x72c1e283c10a32))) (q (q (w 0x1454428824d0fd6 0x14d441c85211102 0xef460b81a4849b 0x22221e0c6c50ce2) (w 0x13341a0424d849a 0x1b2c263434187d2 0x1a6c33983130736 0x8d4303888b0d02)) (q (w 0x15b44778ad504b2 0x1d8c388832114de 0x220c1e283bf0a32 0xf0c0038005101a) (w 0xfe415a824d0a2a 0x16447888700ea 0x3b41c184810751 0x18944e18c971a6e))))) (q (q (q (q (w 0x17b42f985f50606 0xb3c6f98a1315b6 0x9142a58b31040e 0x1d41e183c5000a) (w 0x145442883f9049a 0x1426a824c800b 0x2540ba81a2800b 0x1408e8c8e800f)) (q (w 0x1fc4091811681db 0x23f41de424d8f5e 0x17e42c742598346 0x71a167c60f0c1a) (w 0x32d4181c6270566 0xc862488baa8627 0x2c921d4c1e11bc9 0xefe14e82df05b6))) (q (q (w 0x440068d1917f5 0x19121e1c13f02fe 0x144449082d9063e 0xd8450a88030c8e) (w 0x1dba0edc00503b6 0x35cc28841cf839e 0xf1629886bb19ae 0xfe644e8d931279)) (q (w 0x1442263c11b07a1 0x33f41974217842e 0x1b6c3258469000e 0x14560028cbf0e2e) (w 0x68228ccc6b01f9 0x22ea1a4c349137a 0x1fec70481cb0882 0x148626e83f08883)))) (q (q (q (w 0x2f4a299c8eb0a21 0x128c32582b98572 0x21dc3fd8cbf0c52 0x14d60de88eb0fb6) (w 0x1ee229fc2b5125d 0x26644ae45438386 0x1ea22a6c8dd0a93 0xac44d78a291a76)) (q (w 0x11042a1454f800a 0x118c16b80e08883 0x15662a288dc8a87 0x2372273c4e708b1) (w 0x6ba2adc89d1b9e 0x9822aec1e5015e 0x6e40f281df11d6 0x22ec669877284c3))) (q (q (w 0x28240dc81e70fb6 0x22b44e98ab70362 0x9840d8455f825a 0x157c09685310d76) (w 0x14dc4c7841284c3 0x1f6c43b894703aa 0x135c45d41d591d6 0x9840b0817f03aa)) (q (w 0x200403a412d825a 0x5fc43b816111d6 0x4b6096886104c2 0x2c7a0eac1e119dd) (w 0x9865588a4b094a 0x984423836117ad 0x4b43dc800d021e 0x289c33d86a7061a))))))))) (q (q (q (q (q (q (q (q (w 0x2e3a130c861159e 0x2fc1018161133e 0x34430826113a6 0x6e41ad853284c3) (w 0x143407d8c6302fe 0x21e2286c2610022 0x1a6404380af14d6 0x2a54080867b0372)) (q (w 0x14ce087800d125e 0xf4c3ca835b0df1 0x43c2998ab109ca 0x4b43dc82610a1a) (w 0x6e44dc426180ea 0x73c580876a89cb 0x1aec3ed88eb02da 0xd840e7416d8a62))) (q (q (w 0x5060a082608a1b 0x1f7438a80ff1005 0x78c3ca88bb142a 0x1aec4dc81b903c2) (w 0x1ee446488290a62 0x50444e88ad025a 0x6e462640ff800a 0x334c38b88ba84c3)) (q (w 0x9844dc83a903c6 0x3fe0a080ff10c2 0x4b43dc813f02d9 0x143209fc8ad01fe) (w 0x4b43dc85310d76 0x4fc43080ff0fb6 0x139c27540ff90ee 0xc341a4412d83da)))) (q (q (q (w 0x137a09fc877168e 0x145c2a0414189ae 0x2c7463d416d863a 0x22423f41ed8822) (w 0x1b3467e86e9000e 0x9860028501065e 0x190223fc0051415 0x1432144e7800a)) (q (w 0x14360028b2689d7 0x271a28bc0050da1 0x143694533800a 0x157e00286368a83) (w 0x2df22b1c0050c75 0x145da4569800a 0x15c6002880e8adf 0x33f22bdc0051a3d))) (q (q (w 0x1467c4589800a 0x142e002850a8b1f 0x1b222cac0051b49 0x142da4597800a) (w 0x167e00288ae8b37 0x39201ec0050079 0x141c840e5800a 0x11ae002846a8723)) (q (w 0x30ca283c0050a0d 0x1449645a1800a 0x16f600288028b6b 0x1a722dfc00512cd) (w 0x1404545c9800a 0x69e00281a68117 0x672197c005065d 0x140a8419d800a))))) (q (q (q (q (w 0x5460c58508800b 0x94a284c19b194d 0x113427b42538a5e 0x13de65c8c04889b) (w 0x36120dfc1bf0a45 0xc441d9452f8022 0x351c1c482c08b97 0x1b1434a81a30713)) (q (w 0x173e65f867b0c96 0x257a2ebcc3d0fbd 0x1776087877905ba 0x3582251c1650945) (w 0x1b1452c86c105d6 0x24416045e58cf6 0x24ac15845eb85ba 0xd6c28845ff9872))) (q (q (w 0x91417b81d08c13 0x1836054874083a3 0x14d20a5c14b0799 0x10545b443cd9436) (w 0x604532873c8a6b 0x47c3dc8a0903be 0x16242af87fb01c6 0x21dc47583990c7e)) (q (w 0x6f208fc8291192 0x45a0dec7fb0882 0x6ca1a1c76b0686 0x15141cd892b140a) (w 0x296415887110912 0x20a446488dd109a 0xd84091813e8883 0x131e263813e8c2b)))) (q (q (q (w 0x24541cd804d15a5 0xd7c186876b113e 0x2ef401e461b86ba 0x245435d86a7050a) (w 0x1876298867b113e 0x20a446488d70882 0x18741c8462191ba 0x23243108521113a)) (q (w 0x18762a588dd1052 0x22b430e839b0a21 0x4fc09486150f72 0x1209fc877168e) (w 0x14dc29d801b02ea 0x263c0a981a112f2 0x48c0e286610c96 0x6e2af863e800b))) (q (q (w 0x1fa20a9cc351581 0xe9c0cc41a18396 0x1c0c4ce41c580f2 0xd9c09183488397) (w 0xcae1958bcc86cf 0xd9a29dc04d0b41 0x25ec0be4367861a 0x109c35546159476)) (q (w 0x32fc3708465089e 0xbee17d8730884f 0x10360d180990819 0x17f41b483290d81) (w 0x6160c28a548653 0x45c0d182610819 0x10362b1865884c3 0x1194234846f04c1)))))) (q (q (q (q (q (w 0x98665f86fb0c96 0xe641cd825505d9 0x11a60be884d12d2 0x19ea2fec633021d) (w 0xbbc4b0461d8b2e 0x9964dc82648c47 0x3ce266845701e5 0x71608681c50029)) (q (w 0x21b212bc25707a1 0x132a2a4c8b90a92 0x10f406b462995e6 0x6e412740d781be) (w 0x2e4408740df828e 0x93e4f688b6828f 0x25740d0c1a110d9 0x21c294867b0d2a))) (q (q (w 0x2a408780e105ae 0x1ec0dc803f01b2 0x135c4b085fb05f2 0x2a606f831301be) (w 0x71c070c4d712c1 0xfba31bc0df0c57 0xfc65a83ef899a 0x133605480df0c6e)) (q (w 0xa8a181c0df0605 0xa8e16982d504d6 0x43a181c4d70605 0x44400782f31c2e) (w 0x17ec65a81b902be 0x9ac007415f92c2 0x35c154815f0666 0x118c0dc803307da)))) (q (q (q (w 0xbe426e813b099a 0x258465a84d108b6 0xce06f80a90606 0x37c1818b2b1969) (w 0x334006803315e6 0x17ec1da82f9087a 0x37c0548303196a 0x25a2019c1b90016)) (q (w 0x158468e84e7045a 0xd143dd8a7906ca 0x14c43ac803309ba 0x1c44502867b0d4e) (w 0x80413c827f021e 0x4dc44f830d0052 0x61c08180e302c2 0x150c16140a9821e))) (q (q (w 0x19ec370869508a2 0xf5c24e807d197e 0x2ba4112824102ba 0x2a745e58c51152a) (w 0xdcc0dc80a903a6 0x21c09b8ab7021e 0xbe426884dd11f6 0x61c08180af09b6)) (q (w 0x6d403a8e0313de 0x6c470181370372 0x2a670181370372 0x4dc05480a10369) (w 0x2a60dc8e0313de 0x35e05481b904c9 0x1d74087802900e9 0x26e40b089a1010a))))) (q (q (q (q (w 0xcc0dc81b1036a 0x21605483a903a6 0x35c042813704a5 0xb2a042c0a919ee) (w 0x139400b40d79536 0x6340dc81d70066 0x3ca00bc0a9010a 0xce426b818100ee)) (q (w 0x6e44dc84d70286 0x135c03640778066 0x1b403b831c80db 0x6e40b6406d802e) (w 0x1b400b807787de 0x1b61598626802f 0x5c03b84d7038d 0x10f439c84b080ef))) (q (q (w 0x4a042c3cf0872 0x12c2009c3a7074a 0x14a2042c0850206 0x13e423183d7057a) (w 0x2a600b80770a5a 0x17ec0dc80850995 0x21665a82f909a2 0x35a40fa82d719a9)) (q (w 0x60c0c88363072e 0x4f4098815503a6 0x17ec0dc808502ae 0xed426e89010152) (w 0x1dc65a82f9087a 0x121417c4085802e 0x21400b8cb512c2 0x71c096830a8153)))) (q (q (q (w 0x5c04280a9091e 0x2a6058810e810b 0x8a41cd8ad51649 0x24d42a28247063e) (w 0x1d41408ae10e8a 0x29bc567899b0a52 0x1fc41eb81770e22 0x6840a78ae91032)) (q (w 0x134416584230a5a 0x2404087803309b6 0x37e00b84d7049e 0x14a47038da11451) (w 0x1a5406f81d3045e 0x6840dc810f0cf6 0x1344165807b049e 0x17ec042862b09b6))) (q (q (w 0x5206fc01709ae 0x10431180cd074a 0x2c406c80dd07fa 0x6e4035821f01be) (w 0x1344165807b0066 0x17ec042862b09b6 0x64206ec01709ae 0x87c0868103078e)) (q (w 0x1ec06e84c50086 0x134426d85fb0596 0x18ac01981b909ae 0x1b465a4043802e) (w 0x10e00b862b0086 0x2ea2036c0170625 0x6f422181891ad6 0xbe422583c700f6))))))) (q (q (q (q (q (q (w 0x16b408784d109b6 0x27ec2d282770502 0x17ec29485450822 0x1cac480852d12c2) (w 0x93c3888a6f159e 0x5c03b81a109f2 0x1d40368043010a 0x36402080128087)) (q (w 0x135426e8cb48083 0x179a021c0170086 0x13ec27e85a5096a 0x32fc56786fb0e56) (w 0x108420884430b5a 0x38c00885610a52 0x1b627c852d02c2 0x270c06385b704d9))) (q (q (w 0x6e4157880103a6 0x336a03bc3970066 0x1db437086fb0446 0x20040e940c7997e) (w 0x102c063810f1386 0xf5c03680770886 0x68429684cb09f2 0x40c08085d3072e)) (q (w 0x6440cc84d702c2 0x136c16583c700f6 0x4404280170372 0x43402184d10262) (w 0x5c70f801701c2 0x1b617b810e8087 0x35c40cc8d6902b1 0xf1c4b085fb0372)))) (q (q (q (w 0x87c03784db010a 0x25842fd80330086 0x17ea03bc01709ae 0x293429440c7878e) (w 0x1cac06384430b5a 0x17ec03781a1159e 0x28c27c810f12c2 0x14b4042822100c6)) (q (w 0x87c26884db0596 0x135c4b080330086 0x1bc03b8041002e 0x135c2fd8961043e) (w 0x5c01981b90086 0x5e00b8313010a 0x27f2019c1db102d 0x46c4dd822f06c2))) (q (q (w 0x292c08781b50e1e 0x8344038ac1015e 0xcc4dd40418232 0x7f438081b50236) (w 0xa043ae40339372 0xca021c70f0cb6 0x204c4058043010e 0xcc40940439372)) (q (w 0x26e41d488070082 0xce0f0811919ee 0x26e440b84110eb9 0x1b8412583d708a6) (w 0x10c0198087197e 0x204c1068807021e 0x4644dc8cf70082 0xd2a019c3a903c2))))) (q (q (q (q (w 0x285408d86a70efe 0xcdc0da867b06c2 0x82401981a9015a 0x26e41328cf7100e) (w 0xce1d481e10232 0x121c3d586310f71 0x7ca020c01709ba 0x4cc3fd404399b6)) (q (w 0xd844da8aef04ba 0x1872031c5310d76 0xf54265406f85be 0x19e033841e80ef) (w 0x15a2042c5151065 0x10dc41640a38132 0x5c408b40c78e2e 0x7c010874481b3))) (q (q (w 0x144029882e803f 0x14e12d8bf480a3 0x39206ec2f1021d 0xf5c38c404b8096) (w 0x3861cd8c1e81bf 0x198432586bb0095 0x14c408b8975106e 0x20544528855197e)) (q (w 0x3ce2cc810e8097 0x37ca086c90d1145 0x24645eb4119840e 0x1fea098c5770c1e) (w 0x4ce3ff8c9d0d2e 0x4de44c863111ad 0xb1209dc4790e2d 0x2f320aac20103fe)))) (q (q (q (w 0x340c10541578546 0xb141bc82c282b3 0x914195815682bb 0x1aac22484fa82af) (w 0x6361b881ce82bf 0x118c23881d10f05 0x4340bb8875057a 0x46c04381568323)) (q (w 0x32fc32581170346 0x152c06f81908333 0x7443c440df8332 0x22c4521846308e2) (w 0x37e0cc810d01be 0x12240c8c2d7018d 0x4340bb8b3310f6 0x21bc28a884e8353))) (q (q (w 0x234428a88648363 0x15440f688c4837b 0x162428a81c78e6a 0x1c4c78863005a) (w 0x81408b8cbf0c96 0x215c186846883a3 0x744459886d117e 0x17040d48aed040a)) (q (w 0x32fc3258acf0e56 0xad433d86a70d8a 0xa6c16741a981be 0xe441b1852502fa) (w 0x228c43588b110aa 0x37c0d48815114a 0x32fc4c785c10ac2 0x14c43ac867b0d8a)))))) (q (q (q (q (q (w 0x943b640df802e 0x1ca4208831b08fe 0x16b42dc887514ba 0x21bc22285e10e62) (w 0xb5c16d84630353 0x21bc43d8597030a 0x2bac4aa810d02e2 0x1b8432584450c66)) (q (w 0x43c04d8155197e 0x5c33d869501be 0xe640fb8238830b 0x2dfc34085870bee) (w 0x157c2b187270a82 0x8e16d802309d6 0x139c20d80251845 0xb141c58d1d0db2))) (q (q (w 0xb6c16c80231452 0x2bac1c4817302de 0x22c429284270c66 0x2294451852d10d6) (w 0x43c04d8155030a 0x263c362869501be 0x19ec513864b0dc2 0x15840cd8acf197e)) (q (w 0x8e03a84450b82 0x157a012c1b110d9 0x217c299841102c6 0x32fc325800710b2) (w 0x2142c481c681bf 0x6f4280852501be 0x8144c7886302be 0x68c04c8117000e)))) (q (q (q (w 0xf0206fccbf0c96 0x12043b68d59033e 0x66438c850907ae 0x1e0a0afc67b048a) (w 0x120426f87e30566 0x137c2048782830b 0x6142848b2915da 0x213c42682d70916)) (q (w 0x152c43a841102be 0x57e43d8cbf0c96 0x1e0c16b849f0351 0x16d42cb82db02e2) (w 0x43c04d863319a2 0x19ec404886f02be 0x504432415f8046 0x11a424087d28283))) (q (q (w 0xb418684df0a3a 0x55c04785c1040a 0x504087811b010e 0x1cac353810f02ae) (w 0x1aec08d80871336 0x2454567867b0c66 0x5dc01185311066 0xdc4206414182be)) (q (w 0x5c0a0415f8622 0xc9c305414180ea 0x1eb42bb83710a22 0x120428d89811426) (w 0x66412285090a96 0x355a0b8c5310eb2 0xd8c32386390902 0x21ac0cd8855061a))))) (q (q (q (q (w 0x10fa0c2c67b0d8a 0x1e2416b849f03de 0x26c2da8597104e 0x229440a8171021e) (w 0x1eb20b8c67b10d6 0x66c2c281c30902 0x6a40b881848353 0x8c0a088b100ea)) (q (w 0x5066b68b428047 0x5c6419852b1229 0x83c5c2836f0911 0xc44184839b0af6) (w 0x43c3268ae1126a 0x226c0cc867b122a 0x20444348d5b1142 0x616011819b112a))) (q (q (w 0x2d8403d80d10199 0x23e46ea875f080a 0x1e0c6cb849107d2 0x21b431685b50f92) (w 0x66c437880910f6 0x614046810f1576 0x3360c281710a96 0x278a0d4c21b0f05)) (q (w 0x28bc1f48dd501a2 0x33467d848d0682 0x66c2a58185011a 0x954142803c811b) (w 0x227c5eb81290736 0x20cc48a8615109a 0x228444d88531b26 0x225440888691ab6)))) (q (q (q (w 0x33633d86a70336 0x1c5c08682f90499 0xb46ea84630906 0x3462a5819b134e) (w 0x16dc2f086e70ae9 0x12341f4893b08be 0x2342a580cd01a2 0x2bea046c0750046)) (q (w 0x1234549893b086a 0x124416b8dd481a3 0xa0434a8789057e 0x894087867b0b6a) (w 0x152c4558a2f0e32 0x616452881507d2 0x117c11280871451 0x61443541b18aea))) (q (q (w 0x616011808d1122 0x28bc5ad82250261 0xd8c01188910a96 0x21ac0c288551162) (w 0x8e00b8075011a 0x5dc2fe81770331 0x4c62a58118811b 0x58a0c2c1770bfa)) (q (w 0x103436b82810832 0xe6c34a863f183e 0x25c1b8836b06de 0x20cc33d84250126) (w 0xb7c037893d154a 0x20444508131021e 0x15840c2889d112a 0x18ca0c2c177067e)))))))) (q (q (q (q (q (w 0x66408741bd82ee 0x61444981c38c66 0x18c4451418582ee 0x6140e3c891115a) (w 0x18fa0c2c023019e 0xe6402682e90b12 0xe4448a88330736 0x2394186876b0a7a)) (q (w 0x5dc468883110ca 0x20a4464808483a3 0x75e318802310c2 0x22744508d930d2d) (w 0x8c0c280cf03ae 0x76e174803c83af 0x4a448a884d012a 0xc3430a83490736))) (q (q (w 0x206445988bf1176 0x75c44988570cde 0x61401180cf02ee 0x362a0c2c023038e) (w 0x414317890b06d6 0x13ba0ebc5310e7e 0x75c3c181f383de 0x2024437850902a2)) (q (w 0x2d5c0e1839710ee 0x21ec43b867b0d8a 0x5460c2802310d2 0x66408782b3107d) (w 0x24543628b571ba2 0x22740bb819b0cf6 0x6140118151011a 0x137c1598b28811b)))) (q (q (q (w 0x192c3c181518436 0x2ccc43b8cbf020a 0x35cc09f4199909e 0x8c046813f90c2) (w 0x21341cd81da83af 0xf7c2f2877b0f1a 0x86c26f81c083b7 0x20cc04a809903b6)) (q (w 0x7440eb8797122a 0x614046819902ee 0x135c3d541c18046 0x704450885306ce) (w 0x8c046819902ee 0x1ce0118073030a 0x392046c47d12c5 0x21c12b87a71ab2))) (q (q (w 0x1984404886f12ea 0x19ec3628cbf0c96 0x43c058815681cb 0x39408d819f00de) (w 0x1e0c404886f02ea 0x39643d8531011a 0x39408b852b0345 0x21dc4368cbf0c96)) (q (w 0x24f426b8d5881cb 0x39443b8131021e 0x396039802310d6 0x5d6072817100e5) (w 0xb7c60f82811155 0xe64098810f127a 0x1b1434a8b570736 0x39419f85610cf6))))) (q (q (q (q (w 0x8c45688a5102a 0x7bc5c340e582ea 0x21c48a41318a36 0x218443b8d73098e) (w 0x5d607280730046 0x21ec599869710d9 0x3940398171030b 0xd8c34b417182ea)) (q (w 0x22b445188550333 0x39401181711162 0x1f7c0968a1082e3 0x67e43d82eb14d2) (w 0x86c5b784df0691 0x5dc186819f0f32 0xd020cfc87b10ca 0x4143c180b18162))) (q (q (w 0x213c5998aa3021e 0x3940b88175033e 0x21c1a0417580e6 0x5c40398175122a) (w 0x67e08288ac82eb 0x43c0cf80b10f11 0x22b442a83631546 0x3940b881751162)) (q (w 0x8e00b802300e6 0x43a039c08704ad 0x140428b40b182ae 0x8c03a40e5841e) (w 0x154c2aa85cc8047 0x5d61408c1e82e3 0x506122814102ad 0x55e14484e70d0d)))) (q (w 0x45c07585f71671 0x19142c7855f0a82 0x24c1cd8a270c7e 0xdbc23a8479012e) (w 0x1bc5528acf06d6 0xcfc93d1486 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,16712073382),(2,8701401337294232373236341236031513),(3,10551947481160811274251),(4,9150666050926625734753),(7,98967590600839),(9,103915124400267),(10,98967590600851),(11,33),(13,247603725516224686323537100806),(15,517972787932028935),(17,16644890655),(18,4543710388898251296408179635904535),(20,4243233054552609906714),(21,109962371203209),(22,12214755382),(23,62266173752288553118916752),(24,777501302499523745752365121563),(25,123155973906577),(26,16174653495),(28,7637699726526800527495),(29,9150620989089882620001),(30,136122750940485778154724214206602305159174),(32,75264487717085625153167384),(33,554659403109164033397370388506),(34,455612715245090992391564951686),(37,55011733008005595882790934),(40,58830448975883),(41,1360118426701742121),(42,247610677356250354299502420008),(45,1941675),(46,74962256073004386170961950),(48,4243233067197262110767),(49,8855148754361433456665),(51,13691871387),(52,113812742430862),(53,936862535705043083),(54,132503030603822),(55,34155843964615892427595790),(56,3991996744684384869592982791661288652735299618),(57,127007485796367),(58,114),(59,113812742258830),(64,96723216163137276472983584),(65,1008892084880891931),(66,2028481148238765653707132259008543),(69,963203790936997240536834424849),(70,15200662114420499152913),(79,824246153520562329),(81,123615579906890551015989263),(82,3948067134974747598862),(83,824254950284402785),(84,113809185431598),(88,1040432129304018990),(94,113811735830663),(99,8892123343589384585248),(100,269902968788146322503121567778),(101,203417369329699),(102,614080525880391576572901195807),(103,1080987069696131104),(104,72846082598968559711748128),(105,1121528809910419486),(106,7637740264971633303691),(107,116562327077014),(108,409845160357314579),(110,132503030833198),(111,4036905872939620912659543590555290826543718426),(112,3367551376800415157656411500290138221190660130),(114,16617317571327355797035062049118683170),(115,1080987069697146934),(118,15089589791725851959306),(119,61146921975065661993044060364001869858),(121,1121528812326428718),(125,932341340871843987),(126,101167352152230),(127,131952066846832),(130,62126165319697),(131,113810125045895),(132,69823804799283507655237687),(133,9150409306712719835270),(134,123151745015835),(135,1425454),(139,17594266632214),(140,9150666051479267631279),(143,39880389572545122177452735733134606342),(149,94907429023652301324623898),(150,123708950945945),(151,108207347177501578609770543),(152,123708950945937),(153,74962256073004389526405150),(155,8855473096551423549472),(157,62128917127200),(159,74962256072980751033040927),(160,69823066965558152855208080),(161,15100739608),(163,91268995694638),(165,113811735560327),(166,1121528264047124661),(167,1035928528602734689),(168,86446497790351132728754207),(169,512560072930688757814973808778),(170,166029410197518),(171,262457192598933338477446643718),(172,421967084667289578646179748031015021772834),(174,1360219032015650830),(175,20106906059445426340851278859343052806),(177,409868250168680467),(179,32438747373585),(180,4125801216374089959042716460785138797541392418),(182,15101198496),(184,202317723639856),(186,3367558182780851589346452151154772564425146402),(188,127008693747736),(189,321),(190,1441218405239021600),(193,66497856775239131735425170),(194,9150593966939610497056),(196,108203325485551235583762470),(198,1441218405171699737),(200,8891875632412988153888),(204,544997683828809760),(206,279804675603064518161664852000),(207,20106906193155948122689232095680921631),(208,123155905986593),(209,1288047087694594062),(210,1288047087694561294),(211,9774940824157369249809953751065154881345405730826),(212,123705326256144),(213,1072111691360620170398830813226),(214,1117025214175772877),(216,6125859696912937899834266526113839),(217,4126125166018348756271647798104106132606124066),(221,10551785325185745502233),(222,3357663238224448061471),(223,53332421107741),(225,8523219964218478682138),(226,544748025146276650297196699793),(227,1080987069696393248),(228,436899746691670033),(229,1855545175393820704),(230,8265069139327850340378),(231,1441184320109912089),(233,12214255649),(234,788217356501598353),(236,53331615752209),(246,901329760518984575620118863948),(248,11142617126028152455182),(249,1080987618244796561),(257,1040445325121413270),(258,199017712181283),(263,14905419600110310195234),(264,132506252378321),(265,132505044361392),(266,828762948897947782),(267,6751778579393078878234),(269,15100747921),(270,5755902123232402530336),(275,15100985398),(282,10846928735012546469894),(283,8486434619646318420065),(286,1121523315976298665),(287,824256599686324359),(291,517973337956999210),(292,8523224525001234464906),(294,67705675754146449611554842),(296,824246703410520199),(300,2066251526631850197006),(302,1080895800164605984),(304,156546506101198065766588267816342144671770),(307,12081062034),(308,96768768704551),(311,12282355847),(312,1085481323139809415),(313,100617059246215),(314,8892371075658583056529),(323,10994520702001000833034),(325,9150666050926626070625),(326,12214599734),(327,11544125578),(328,1121528809977520273),(336,932353986262253710),(337,833264898855452814),(339,9150404799258157121553),(341,9150666050928236748897),(342,1121528813870252205),(344,424),(345,15100780689),(348,708119535935069445070296178717),(355,8486204898674880069660),(357,14228750536),(358,1035891140911906854),(368,11142914363599129722894),(374,2271877479334687806636249575604240),(380,1671321),(381,1085494517749325969),(383,819741997224165390),(384,4462655061344409536269463927890072),(386,1013397337870090382),(394,2176968032515577339926),(395,96768433111086),(396,136355885252788),(400,132505043869831),(404,112441907680863969712799769),(405,1040432131384664214),(406,9187564026180326891665),(407,14315123814493904920648),(408,69520835510653945872801936),(410,123155771768864),(414,720663361822449710),(417,18136064266755552825303066),(422,120906233092572646318964786),(423,747790745615228557737144483887),(424,2028392006581487419746960189702172),(425,16711950540),(428,15101165721),(441,123155771768865),(447,2040012),(448,14026547232),(452,792372901218956279758641651726),(454,71952335094390630085134960507564015639),(456,247611886318976968973818789919),(464,13651113095330674720818),(465,247606446115881701997610811420),(468,100615985537169),(470,132506252443808),(471,1085491220020101280),(472,1085491215926010001),(473,481917599077490714),(475,16711778457),(476,136904298864847),(477,10201333784),(478,175925618933792),(479,4021732510230953451554),(481,7600882812768327278739),(482,9150666024530091565088),(483,14832697501),(486,1080950782457413679),(488,127007485771918),(489,116010826260627),(494,1468216364308684806),(496,69822218374790119299367046),(498,1121528813870399654),(499,136904701657289),(503,15101206673),(504,1117024664487215311),(506,9150593953743256158238),(507,132505379938511),(508,74962256181103973447884832),(509,9150670557827942711495),(511,9150670556178675261608),(512,1121528813870252208),(515,74962293209700666021634215),(521,129361814882669232803545114),(530,436899196801646618),(531,436892599731879950),(533,8892371089405028728985),(536,113813212414094),(537,1945599024791339022),(541,1121520016233332893),(543,1085491219214500000),(544,594245979606831028252195553312),(547,98967590625448),(550,1121528813467205789),(551,1504246261309063182),(554,9150670554527864299720),(555,15101304989),(556,123709890822301),(557,132505379938449),(564,3568541202006726980068712615176941253043683344),(565,15053052125886106181711),(571,30789479956497),(573,810744151738220686),(575,264949393471234821048244518918),(576,132506251927705),(579,123157516910649),(580,3758489632),(581,1085494518890602672),(586,123708950962329),(587,116562259992721),(588,12765561280206010277919),(589,824257699667894444),(590,98967590600871),(593,270248416054075421),(597,1522266157712302098),(598,8523413692131724148910),(605,1013424278790725789),(607,132506722214088),(608,113812742193290),(617,136904298438801),(623,1013393482733314071),(624,1085491219147604110),(625,9187564043223227007144),(627,1823976541990764550),(629,1841990940500246534),(635,96768768704647),(638,1558295504352788506),(642,132505379897520),(643,14942313110800872046621),(644,10469236763),(645,15052993577442286829597),(646,30226576990133590396829724),(647,1013396787845799966),(648,4026990624),(649,136905372786895),(650,2028481148238765635681188743208983),(652,101167352037523),(654,1414162721943052317),(655,11208376455),(656,1080990919330226329),(657,53332421115933),(658,12987052816778052313120),(659,53330340937759),(663,66497856766231382120849547),(664,413),(665,1747451636638908488),(666,13355924648407215857675),(667,193520556802080),(668,1585381974309830688),(669,193132550362018013742803050502),(671,8486326530504804843567),(672,1837523629186318408),(675,194620672491619),(676,1008859096310734862),(677,227),(678,8854941590977664901134),(679,17780452830676257372643791779796344850),(684,1080927140004552803),(685,100954161302780018669781006),(686,7637668203529170501777),(687,1751918947952836614),(689,1769933346462318598),(695,255045873156951779398740230154),(696,299613227610234533879222730786),(701,14942074387581001416719),(705,8264866511983597060112),(708,14351814606019314769930),(709,891425031574052344718489354278),(711,14351832620417824284678),(713,136904768413877),(714,14942272559708702466054),(715,1072086298937728802744458010638),(717,277331515976455218006417620998),(718,1117020816129196200),(719,145657469609199642671983077534381105168402),(720,193132550029904561722414415878),(721,1117024658647875633),(729,53332421509149),(730,3689560502618242146321),(733,9187564032779745624237),(734,15052993577442152669216),(735,435578046205519662110949182453532078579718),(740,143617366974359995321851920390),(741,4243233054552072863763),(742,1657386792527921200),(743,2176931999320511864846),(744,1657386792259289136),(747,1116978479695863836),(750,11142617133726814158862),(751,8855148803290304872478),(757,1360130521329647633),(760,63779392602162),(767,517972787999858726),(769,1657386792259280913),(772,12415631392),(774,1085463728604979335),(777,75263897236610637752328288),(781,156547503083042126614544292330372497399834),(783,74962256073004392680521758),(784,2676402502711166334977367992554899089035313158),(788,13288784018),(791,1441218403963764753),(792,62128917176352),(793,355810211233259546),(794,6510305309),(798,927827294809759776),(799,14315123789751604543522),(802,15089887040847405711394),(803,30790016974870),(804,4169432579003828797472),(805,3514655),(806,3547451),(807,48362899556349870024474730),(808,1035941174060400774),(810,91279507839653695482691598),(819,3383583),(820,62129386946608),(821,7261360160768999016160686343028808),(823,1117015865104793657),(824,3547423),(825,14499591230488700059682),(826,14647165183078376472610),(827,14794739135668052885538),(828,1121523315976560841),(829,432),(831,3186983),(833,3186987),(834,108207716328559133046915130),(836,8855364976076176875535),(837,2213825487468602114080),(838,4169450606595873783822),(839,11806925099258993901600),(842,3547439),(844,100615985512590),(847,79172421369905),(850,75264524642109965081100456),(851,3547447),(854,1121531013564604623),(856,1121526065158389941),(858,1080977166776877137),(859,247606446115877198397983440924),(862,708169408146739452767197585440),(863,13577348635934461648913),(866,3547457),(871,3285353),(877,6510313504),(879,3481935),(880,3514703),(881,3579082731498653351962),(882,8121122872),(890,8486434619096563007647),(891,15089945614031377539106),(893,3514715),(900,4169432588351288246304),(901,711649014735487006),(903,1035908187906162790),(904,420),(906,1441184319908610073),(907,6510215200),(910,199018785882147),(911,1085497266461343889),(917,3416427),(921,72845344589573134576918664),(926,1080944184179867760),(930,517972787932479526),(932,3481963),(939,1116972981198831736),(943,127008425771215),(944,1121526064352821429),(948,1441182670238515217),(949,32989308665882),(951,1441184320109936669),(952,481918149437308975),(958,720663361889706126),(980,26391433527334),(993,94906506713487256041439262),(1006,1441182120080048145),(1009,355801964828868625),(1010,113648177709826064551198776),(1024,517946946456313882),(1027,819735405792378934),(1029,80273610948666),(1037,1008886590141939808),(1039,1035941176275222675),(1041,508963937799495697),(1045,9150670554527931424966),(1046,8121024568),(1047,58830449360938),(1049,409860003831472150),(1051,83568923975735),(1053,1072108970797892674968132771862),(1055,927828394320977935),(1056,12765628834750780792858),(1057,8486322008206566809616),(1062,66524144861216),(1073,12986944727088460570656),(1084,130872972157180921396854798),(1094,1441184320109928477),(1103,517946396431958042),(1118,3357573164031870754841),(1121,96723215973965194959642656),(1126,8264852966541709492246),(1132,911196410293036462894704099358),(1135,3579028655864109285390),(1137,1080959577744703520),(1139,50031738830877),(1140,13429720619805338624043),(1141,131951865233469),(1142,13208413748962376736809),(1145,247605539200129040543652315146),(1147,62126433763345),(1151,9150621011627119288416),(1153,10551947470165694996502),(1154,10552654589738923859990),(1160,3383599),(1161,193520556703775),(1162,409860003831472142),(1163,126450682552347),(1165,8264961087025680482336),(1166,11807033199944372977696),(1168,25841274978329),(1169,67706302975003145121497238),(1171,8855148803293056737310),(1173,3481959),(1177,1085468127255675049),(1178,481918149437284378),(1179,8486326528305781686415),(1182,62126165450784),(1184,11142297321521979711530),(1186,1441214006924009504),(1187,1080949679992873053),(1188,1080959577744670752),(1189,2482463),(1190,1080949679992578107),(1191,1657386792527724591),(1194,10551947470165694996494),(1195,10551974509357457203214),(1196,1630427866859126826),(1197,6752310067930112245898),(1198,11142315338119512449038),(1204,1396182408629731366),(1205,2213875027614258954266),(1207,29922832695026112912244742),(1208,132506722082992),(1210,17594266599438),(1211,14508844018487257410519054),(1216,1044962122311065775),(1217,87971601793177),(1218,123705729687694),(1220,932341340871843994),(1221,123705729695897),(1223,3514721),(1224,8486452634044761030790),(1225,32439351377949),(1226,391213233845423761867174821902),(1227,3449143),(1229,3416379),(1230,1585329197751590944),(1232,716158662817660986),(1233,436899745416740896),(1234,127007553347786),(1238,15503843494),(1239,3481903),(1241,67705712620638843091812430),(1242,32989040082969),(1243,936862535235395729),(1247,8523350638987691802726),(1252,720663361889706131),(1253,927828395126538267),(1254,1585329197751205905),(1255,824241204979908742),(1257,932341340804694166),(1261,104576031409769848825667615),(1262,788217356501565579),(1263,1843224),(1264,15201202598604196544537),(1267,126454307012669),(1269,10551803340134145040406),(1272,711631969956159518),(1273,1035914783498846238),(1274,1035951067315855456),(1275,923333041904107668),(1276,1117025214175510701),(1277,109412029908202684592807978),(1280,16174882992),(1281,3481969),(1282,3449203),(1286,1035927975893524519),(1287,113813010628743),(1288,1116992773346951200),(1292,100952906816085069752877070),(1297,1288115257482665998),(1298,644057631560024080),(1299,3416435),(1300,11142315338119445266446),(1301,136346555850807),(1303,127008761307302),(1304,136349642858551),(1309,11585073225236054728730),(1310,13577312604388730871887),(1313,66526963695648),(1316,103915594293390),(1318,109411771653779054783848495),(1324,4026925088),(1326,98967590600762),(1328,788217906391597191),(1332,32438814507037),(1334,131951059410991),(1335,3449191),(1338,14094229639),(1340,1035943376841785478),(1342,1695945),(1343,9150670557827942711496),(1346,13893034119),(1347,936862532618076299),(1354,8486326528306452881555),(1358,100617461899411),(1360,1085491220019650705),(1361,544997681010171936),(1362,62126433886240),(1366,104577839217715617928265759),(1368,127007687565462),(1373,1085494518957400233),(1374,13577348635934797389872),(1375,1035925232752582790),(1376,7637740263871517638790),(1379,10552249258074939187232),(1380,114363102478471),(1383,416),(1386,13208413754460270772294),(1387,100617193595030),(1388,66528037625912),(1390,1121523315976364201),(1391,1630361895557636173),(1392,94904624852840169098043423),(1394,9187577558973266985127),(1395,12765561280205473407007),(1397,10552465377525772836886),(1398,10551893412126692425745),(1399,11806425144171730042905),(1400,932341891298746414),(1401,1728658),(1403,4462655056206179551408873255616652),(1404,544997684231667760),(1405,8892393607397393236000),(1410,53199119357155448965939336),(1412,810742502202261534),(1413,100059182391339),(1415,96768432914478),(1416,134155184078957),(1419,1085462078800461854),(1420,544757697290793403921059741836),(1424,436899195593818141),(1426,33853944681719847509622818),(1430,1121528813870391501),(1431,1121530463808970936),(1433,136351656132665),(1434,828762947421692051),(1441,100616455241874),(1442,127005875232903),(1443,131948911779867),(1446,1040432681274703918),(1449,824246703410585742),(1451,11806956639300933353504),(1452,932332544577454225),(1453,127558852821199),(1458,8486326528305781686406),(1461,127007485771922),(1462,6715331001493094449206),(1463,136351656902713),(1464,819742553489719320),(1465,75264524664630714949877934),(1466,96768767647759),(1468,1360149213027319846),(1469,101167352160403),(1471,14315123789751940145186),(1477,1085463728873414798),(1483,936862535235526815),(1506,96218408771726),(1509,824250002012627091),(1512,12416573609),(1513,10551803340134145040398),(1515,11437499272096421175334),(1516,1013410532143898771),(1517,1117025214175502509),(1523,100617059221639),(1527,8301958174457740894356),(1529,824246152782233734),(1531,1121523315976560825),(1532,824246152782291087),(1534,1035927977571672118),(1535,6457072074813548388382),(1536,1008923428546789520),(1538,96768768704678),(1540,13577348635934797389871),(1541,8892141388778314014750),(1545,123709018054809),(1546,13355929156955920621615),(1551,411078048925822023393198867443441444667426),(1552,1080981022584717456),(1553,12322780866295170981919),(1554,96768768655499),(1564,13208386729564038815782),(1566,702645112874147868),(1570,1035941174060302419),(1573,101167351988383),(1574,824246703410618515),(1576,828762947488833683),(1577,720663362090942603),(1578,788217906391654539),(1581,14462490573459618586630),(1583,1085481323139948679),(1585,7637780809464249835658),(1587,1013406134097330321),(1591,1121523862846480534),(1592,100615447625752),(1596,1040432681274695839),(1597,13355924648408021327914),(1599,62871780364736984255660168),(1600,9150670554527931170984),(1610,2028374673607142817089751238328326),(1612,11437499272096421175318),(1614,1116992773749678110),(1616,98967590600810),(1622,1008919573410086987),(1631,428),(1632,32342123247850964247633937),(1634,824246703410528401),(1636,1630433370859986986),(1637,100615985512463),(1639,1085495067438088337),(1641,1080987069696835665),(1643,1441214007192444960),(1645,8265069173412978876431),(1652,12322933991431280402446),(1653,720663362091032723),(1654,411078048925814595148352666896638757109794),(1659,87421711687819),(1661,132506252337312),(1664,112443752355270242096021554),(1672,11806461172968749006865),(1674,6288294709540321106910483858055195),(1676,824246153520504977),(1677,503637843795665278203456558679590902759458),(1680,1085491220019667089),(1681,1085495068646301872),(1682,11585037196439035723823),(1684,1085497268072161425),(1685,1639371844329496620),(1686,1085494517279621265),(1687,1837530227933798444),(1689,1010270902122921203043815292947),(1692,86441553765684210439553055),(1694,101167352111273),(1697,123709018071197),(1699,175925887369248),(1702,1008885487811043375),(1703,1121528813870096557),(1705,123155503333409),(1706,1121528812259319953),(1707,819738701105192983),(1708,136349642866745),(1709,113260301500443),(1714,828762946549137542),(1715,8265136755452319170704),(1722,9150666047629634240544),(1725,8855364983772758269967),(1726,100059182260251),(1727,10552181678238582693913),(1728,55315034689386229911437448),(1729,136351119769643),(1732,79170877399087),(1734,1085491219147350155),(1737,1117005969499996217),(1739,103915124400186),(1740,1080917242319331386),(1743,594245071879327059109264850984),(1745,1116979579207491614),(1747,1121528813870252237),(1751,136347495292971),(1752,131948911910955),(1753,927828388549615631),(1760,8855148803290573307934),(1761,103916198355110),(1768,927827290380279867),(1771,7600743167640612773912),(1781,8523224525001301680266),(1784,1035913683047768091),(1786,1612345298024603689),(1788,1121528813870227632),(1789,86871888060443),(1794,126451555524666),(1795,91277847448039477437923375),(1797,87421711753355),(1799,116010759012502),(1806,4169432588351288238112),(1810,9150301219222755262584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43a0e0c46f1485 0xba40ac41198232 0x21da0e8c39b0732 0x75e434886d0382) (w 0x2254408819f1139 0x154c2aa8a3c833f 0x7460e8817c83b7 0x2f4c4f580950b11)) (q (w 0xe3a0fac50d0a66 0x14646b241f784fa 0xe741a1888c83fb 0x81e29886bb02ca) (w 0x8260ff8b791051 0x28e4ba80a3022d 0x28c094812709d5 0x239404d806e8147))) (q (q (w 0x82e46888311142 0x202443b8db300dd 0x2dfa106c19b10de 0x68c1c481550b1e) (w 0x21a4556886c843f 0x734451422190d6 0x22e40df87d8839b 0x157c39a41bf9156)) (q (w 0x53c0f681630032 0x38144318411000e 0x21ec4368875109e 0x1c0c435880910d2) (w 0x6665f864b0a62 0x46c111cbe7021d 0x2384419814f1a72 0x192c45588b91136)))) (q (q (q (w 0x9bc0a74239997e 0x22c4451810f0497 0x1942127c90315d6 0x94e53c803b0206) (w 0x345798a751685 0x2642cd425784a6 0x245463d81630b4a 0x32b444981cd15be)) (q (w 0x95c4fa88a3021a 0x170411c824f0236 0x2b3c3958cbf0c96 0x35f406f40998046) (w 0x26442a885710a6 0x2b3c37d872b0032 0x662e08023197e 0x21204cc39d0945))) (q (q (w 0x374410087cf0fa6 0x20451d889f040e 0x1aec19f85090442 0x193465f86fb0a62) (w 0xa5435b40818cf6 0x5f44fd88ed0c8e 0x21cc7028025109a 0x21a443d88751666)) (q (w 0xcfc435886f1012 0x1c4453785310d76 0x62c0118acf0e56 0x5dc06f40258102) (w 0x7d2040ccbf0df6 0x17dc04781c9084e 0x22a41d084690a4a 0x20440a88a51162))))) (q (q (q (q (w 0x14c438186bb067e 0x28144cb8cbf0c96 0x2242042c30d0e22 0x26c05240cd819a) (w 0x20404288a91156 0x2bb42344081867e 0x206445988bf0d7a 0xc340668081021a)) (q (w 0x14c435d833f004a 0x1c444cb8cbf0c96 0x8c0cd8acf0e56 0x662e08019004b) (w 0x43c2da83210f05 0x2024437814f017a 0x644426408190f6 0x2044278b33010b))) (q (q (w 0x8c43d886d0032 0x16940b1859a8103 0x20cc48a801d105e 0x102c1c0845c814b) (w 0x1094043872b014a 0x5dc48a8545159e 0x8c45888db11c2 0x107c50740df8b82)) (q (w 0x646005827108aa 0x2ac4aa8d890b9d 0x32fc3258191010e 0x37c0a780bd021e) (w 0x64604080190046 0x1694573842f0149 0x8d433f85328393 0x159c660862f0afe)))) (q (q (q (w 0xf5c3c584b30e8a 0x1174230849107ee 0x1cac0e4840b081e 0x1b14043801d14de) (w 0x20cc3888acf0df6 0x22dc65f867b122a 0x228c45c88b3117e 0x290a0e4c5c113ea)) (q (w 0x294205845d08c6 0x21c56784250e56 0x35f442f8bfd05fe 0x72406f819110aa) (w 0x642e080230336 0xd8c04240a58102 0x204052801901be 0xf431785a081bf))) (q (q (w 0x49c13e82850d76 0x227c0148531003e 0x22fc45b89151066 0x43445c88191166) (w 0x8c05280df1146 0x660408019088a 0x22040c14b029d 0x2194087811b17ce)) (q (w 0x192c0cd820b120a 0x7045a340a5997e 0x67a06fc19b1ab6 0x2b6206fc0df0c66) (w 0x29e432883d306b6 0x37c0eb419184de 0xcfc052824b021e 0x2182052c0190046)))))) (q (q (q (q (q (w 0x3343188019004a 0x641554025814a 0x21da052c0250046 0x1f7401e40cd830a) (w 0x227c13e82850b42 0x245409481270052 0x2384482886502ee 0x66c46888311162)) (q (w 0x32fc32585310d76 0x102c0b185a081bf 0xad426084610092 0x57a0c2c087088a) (w 0x43c49e8ae10126 0x2b5400f83d7030a 0x21545fe82ff1066 0x66c42f885d100a))) (q (q (w 0x19ec326871114de 0x33406f813f011a 0x14c40128445014a 0x4fc0cc80190046) (w 0x111405280cd01be 0x14ca012c019004a 0x2b7c0b1855f094e 0x32b429a89db07b2)) (q (w 0x32fc37d8893039a 0x22cc40c88b91146 0xe64188856e814b 0x2a9457080930b62) (w 0xa8408740df9812 0x89405280df027f 0x6241eb8027010e 0x22dc45d8ad5122a)))) (q (q (q (w 0x22e443688b3117e 0x944fa88a3021a 0x1c4453785310e7e 0x2b3c395867b0c9a) (w 0x43a00cc0230032 0x20840ba40258516 0x742052c8d51182 0xc3442683631546)) (q (w 0x235c460882110ba 0x1c444cb85310d76 0xc242b7854e81bf 0x24d43b8817302de) (w 0x20c4468810f1b06 0x8dc087415f91c2 0x169c695882e82eb 0x1cec3aa8d01070a))) (q (q (w 0x28141cc839b0c8a 0x5dc45841858e22 0x17bc18883090b3e 0x1c44502883111a2) (w 0x9f414e85a68333 0x2f6c134858a833f 0x67c322815f0e4e 0x296416b8199064a)) (q (w 0x20c44688df5030a 0x236c47085450b82 0x57e43d871114de 0x97c0e0c2550bfd) (w 0x15142888489030a 0x2b3c395815f0393 0x20c446885c111c2 0x57e43d802311b6))))) (q (q (q (q (w 0x20bc00e804f09cd 0xe1c1c281170346 0x83c3aa8d010622 0x192c1cc839b0c8a) (w 0x13e3888a05197e 0x17a425c84991161 0x1d543de8d010652 0xc943cc86f70436)) (q (w 0x13c52c819905d6 0x1aec41888d11bea 0x29bc65f86fb0a62 0x6662a28711140a) (w 0x144424482e9009d 0x239447085450332 0x20c446d887b02be 0x57e00c802311a2))) (q (q (w 0x16fc27380890345 0xbb40458121023a 0x3262045c20f0c7e 0x23c511412189be) (w 0x6b41ac408f8902 0x23c4348199891a 0x32fc325821b0f06 0x91c02a85a4839b)) (q (w 0x101c61c85ad0b02 0x21d44378c05044a 0x36341474055856a 0xbb43f1883b1396) (w 0x213c47684df0376 0x66c3e4839f00aa 0x32fc325867b0b82 0x2024437871114de)))) (q (q (q (w 0x122414d82d70f4e 0x1520ddc2b51ab2 0x191a02ac49b0636 0x23b426f83a3063e) (w 0x6ec0c58055109e 0x21bc3888a6f17b6 0xb5c70288731012 0x7346ac84890536)) (q (w 0x66c6d98a228377 0x17fc15b824683a3 0x348c38f85770b5a 0xacc0e841f585ae) (w 0x43c2da878303ea 0x7346ac84890376 0x20244378cbf0c96 0x1520ddc87310ea))) (q (q (w 0x16d4171810f17b6 0x356416b821b0f06 0x6ec2888a591666 0x21bc40488731c0a) (w 0x1c44537801902be 0x1560118acf0e56 0x1ddc04781990f99 0x666240808f8436)) (q (w 0x8c65f864b0286 0xe7400c81bb86e2 0x22c2c081c0839b 0x1f5c3e087d30f36) (w 0x14bc06141c18fb2 0x178c69182d1093e 0xf2c08a859d00b6 0x16dc10c851b0a0a))))))) (q (q (q (q (q (q (w 0x13dc602840700b7 0x4840e082270936 0x14c435d85c10336 0x1c444cb8cbf0c96) (w 0x2f6c15a848905ae 0x30e65f864b0332 0x191460a8d2f105d 0x1f4c08ac5450502)) (q (w 0x6663ec87d70f82 0x1e443bd878d0229 0x66428d8aa10f26 0x30c08782dd05b6) (w 0xe641cd81cd0912 0x57c00c8397073a 0x8c567872b0b82 0xc442cf40c380aa))) (q (q (w 0x1ec43cf81650a3a 0x19ec3268c3d0f6e 0x14441b7837106d6 0x32fc325808e822b) (w 0x2645ba8bd2811f 0xb5c65f864b011e 0x66415c8098811f 0x454047810f05b2)) (q (w 0x296465f864b0b82 0x23e288836f06d6 0x23c00c818b0375 0x1cac02a80c30a22) (w 0x57c00c8023159e 0x174414f80c880ab 0xdac1b783ab157a 0xbac0d4408f8af2)))) (q (q (q (w 0x2662888a591ab2 0x1e0c2d885b51929 0xdbc1d5821b157a 0x1cfc6ac836306d6) (w 0x264404886f0a62 0x21ac0a882348133 0x17e43c186730d02 0x1f9408282e505d2)) (q (w 0x9c04c825d0912 0x21d470281890d0a 0x21bc404887310ee 0x1d6402a815f0032) (w 0x29bc65f864b0a62 0x277a04cc0230e22 0x9c62d40c386e2 0x15143398567004f))) (q (q (w 0x15e44a282e90312 0x279c3ec87c10fa6 0xb9c04540c991d6 0x1ee40f98a6d0f2a) (w 0x1e4208ac8291192 0x4540828ad903e6 0x14c435d81210192 0x29bc4cb8cbf0c96)) (q (w 0xe641ce83970e22 0x135c06184890736 0x19cc0138ad48187 0x15140c4819f05be) (w 0x1ee43d8879f0f6a 0xdc41b784d70f6e 0x144452c817d06d6 0x57c00c80990186))))) (q (q (q (q (w 0x29bc29886bb00aa 0x8c567872b0e22 0x96c1b4808a8033 0x3a4184859e804f) (w 0x24f202ac1170ed6 0x1d2045caa5011e 0xb9401e40198032 0x2661c8809505d2)) (q (w 0x41404485890719 0x43a044c1170cf6 0x86c3d340bd817a 0x5c00c40c38f06) (w 0xb0c4a58a228033 0x43c0fc883f1632 0x12746a782f109ba 0x10f416b82630d62))) (q (q (w 0x37e46d385b70872 0x16340cd837f079e 0x152c00c83e5044a 0xbdc2c986a48193) (w 0xab420082fb09c6 0x133c22d41058b1a 0x152c0648105820a 0x43412640c98032)) (q (w 0xb426e8717022b 0x1a540aa85968243 0x5562a5898082a3 0x227441488c904c1) (w 0x22720afc6b5168e 0x23a20b2cb470386 0xa0c5c6750e6e 0x62c07741a9848a)))) (q (q (q (w 0x280c13c836d06d2 0xb7c336897704b2 0x22ec1dd895508ce 0x22cc44988a3021a) (w 0x3be66d886d1032 0x1ad40af88bd1bad 0x45601680cf022a 0x4742af832f0a6d)) (q (w 0x25c333898f1206 0x96435d86c30126 0x21a44088d5b0f56 0x11e416f8945112a) (w 0x3920afc19b08de 0x3964b589a304f2 0x150425385010dc5 0xda4072839b0c8a))) (q (q (w 0x356c3d5815f06da 0xb7c44a88691022 0x66c237847508f2 0x43c07786b502ca) (w 0x1584302819b0352 0x45400c84dd0192 0x32400c819b09ba 0x10e086804281cb)) (q (w 0x66c5a38d7b11bd 0x307c39d88e881df 0x24c40887ab01da 0xa7c0a88db30136) (w 0x335c4a785530646 0x3bc16f8e1d128a 0x280c575837f0846 0x1c1c36286950ce2)))))) (q (q (q (q (q (w 0x13740cd89130e1a 0x66c0d4810f0086 0x1cfa021c33f0ac2 0x482076c1db0a62) (w 0x32407280430336 0xba41de40438032 0x3966cc88688193 0x1d2064c35f0191)) (q (w 0xf6c61140438086 0x1cd4341855f050e 0x1c2d281ed0532 0x1b84417872b10c6) (w 0x2b3c0b187030c96 0x21d42988cbf0822 0x202443988691c0a 0x4565f38c4481df))) (q (q (w 0x46c224810f09fa 0x20cc48a86330df6 0x152090c177197e 0x1cac0e48df5030a) (w 0x1c44567854514de 0x226444a88111136 0x1c5a0a8c0190c0a 0x3bc0bb81510242)) (q (w 0xddc5bd41218b82 0x10c090807482bf 0x9c26e87ac8243 0x205443585c1056a) (w 0x109c5924027914a 0x26c6928c150612 0x43a04dc67b0c9a 0x29640cf809b004e)))) (q (q (q (w 0x15140e48df5030a 0x21ac2e086051156 0x1aec44888a5102a 0x29bc65f864b0a62) (w 0x2b3c39588a90e22 0x1d409080430032 0x26e0728716804f 0x13ac4ed88c50b79)) (q (w 0x194453c80e3094a 0x46c00e8095040a 0x20cc48a86fb0e56 0x25604d8cbf159e) (w 0x13c1748df50911 0x1c4410b854514de 0x225444e88111136 0x181413780951132))) (q (q (w 0x25600c809b02ee 0x2a94072c545009d 0x2274408889b1242 0x6f43d58899112a) (w 0x26c04a810f09ba 0x9c00c80430c0a 0x48635a8716812b 0x9e03a8027012a)) (q (w 0x46c087811513b5 0x32fc46686330df6 0x228c449886d0336 0x10c01388b9021a) (w 0x1704077886a804f 0x34042a88514812b 0x28ec05183990eaa 0xb40038205061a))))) (q (q (q (q (w 0x18140bb883302a2 0x1c445028cbf0c96 0x2b3c395867b0c9a 0x1e04a85c10032) (w 0x1374093804b0f59 0x12dc37888550956 0x14d41d085f30146 0x2154455830d0a8a)) (q (w 0x1c45488151122 0x1cac3888a05012a 0x262003c019159e 0x28ec1cd862101da) (w 0x19ec326802d040a 0x2454419801d02ee 0x3240728a3a8097 0x227440888531136))) (q (q (w 0x5dc0258899112a 0x193429886bb0c0a 0x1c06781210cf6 0x10c00c8acf0e56) (w 0x246a003c075004e 0x66c013800709ba 0xdec69e40078032 0x159c2be804e804f)) (q (w 0x12e2a581048087 0x15140e4819f0365 0x25c1cd803c812b 0xa40378aa502e6) (w 0xf629886bb0192 0x1e9a04ac0950881 0x13740438d5712aa 0x26608d812307a2)))) (q (q (q (w 0x28e2b084cf137d 0x12f41fb842b09d9 0xfc2072ca011562 0xa5c0ab40ed8a96) (w 0x227c0938201009a 0x760d1801d1002 0x27604e85630ca5 0x2fc07d81531789)) (q (w 0x17d458840ef9312 0x13c427985f10b52 0x1b6c567872b09fe 0x1bd403280ee81f7) (w 0x13d41ca40659312 0x19ec326830900c2 0x15bc2ca85ca80c3 0x16c420b8061041e))) (q (q (w 0x21645fe82470b56 0x8a4567872b100a 0x19aa082c85d0462 0x15e428185010276) (w 0x224444e88a10a8a 0x1c445378899112a 0x1fb431887fa822b 0x1e0c0ec88688243)) (q (w 0x115c1d641238f4e 0x54611d810e8277 0x43a0a9c243021d 0xad406240b98172) (w 0x30615a80c0818b 0x43a0abc2d3021d 0xad417e416385ea 0x62e16a810e82cb)))))))) (q (q (q (q (q (q (q (w 0x43a0d4c245021d 0x2b408740b38166 0x6ee164810e815b 0x43a05bc0b7021d) (w 0xbbc08740bf817e 0x706524810e837b 0x24da0e1c2b516c9 0x2f6c08741cd856a)) (q (w 0x766612810e83a3 0x43a0edc9d3021d 0x101c08741ed98c6 0x8165c5810e83eb) (w 0x43a103cb97021d 0x319c087420b98fe 0x86e4c0810e8433 0x43a110cc79021d))) (q (q (w 0x2f44087423189ee 0x8de15a8990846b 0x43a11cc2b51529 0xad41f0423b9266) (w 0x91615a8abe8487 0x43a125c923021d 0x256c087423d847a 0x93e15a881e849b)) (q (w 0xcc212bc47b021d 0x3540874259856a 0x96e24d810e81ab 0x238a12fc2b50959) (w 0x2ffc0874261856a 0x99615a8b7284c7 0x43a134c2b51291 0x9cc087426b8dea)))) (q (q (q (w 0x9c662a810e84db 0x43a0f8c2b503e1 0x80c08740a7814e 0x426084810e8407) (w 0x43a139c613021d 0x277408742799582 0xa165e2810e84fb 0xf0a143cc05021d)) (q (w 0x7540874289856a 0xa2e15a85dc83ab 0x43a14ac2a3021d 0x1834087411f823e) (w 0xa76530810e8533 0x43a14fc32b021d 0x16c087415582aa 0x5060a0810e80b7))) (q (q (w 0x43a013c027021d 0xbc08741918322 0x3be077810e805f 0x43a032c065021d) (w 0xcc3cc410f84de 0xa861cb8a5884df 0x1fea151c0330f05 0x11cc32442a995b2)) (q (w 0x4ee0f1813a8557 0x1e0c2bc82eb0555 0xaae439887710d2 0x17ba157c0070fd1) (w 0x30a15ac5570aa2 0x21bc3f480630b6a 0x163c00e40639012 0xa6c1cc81290c7e))))) (q (q (q (q (w 0x19c42938489062a 0x1c4450282b50cf6 0x5842ae401d861a 0x1e0c4d081d48187) (w 0x354c1b981dd067a 0x10ea0eac1b910da 0x19120eec1e30772 0x1c545eb839b0456)) (q (w 0x1aec2de8361136a 0xad433d86a70a62 0xae61868711140a 0x77c19e8ceb0e1d) (w 0x4ce09987f0857b 0x1e2c15fc2eb0911 0x9540ff8158858b 0x12245eb839b0732))) (q (q (w 0xad433d86a70a22 0x5661868711140a 0xcf471289c90ead 0x173212ac1df1c16) (w 0x68415742c985be 0x6860ea81a0859f 0x2a94064835d02d1 0x640994169927a)) (q (w 0x4843f84133867e 0x1e9c1b080048243 0x32fc437880909ba 0x4cc43687e910d6) (w 0x22ac0bb861a800b 0xc3415a8825003a 0x20da0eac711140a 0x154288817709ba)))) (q (q (q (w 0xad43028545009e 0x3243888a05061a 0x14ea02ac5310d76 0x227c04481270252) (w 0x22a448b890312ae 0xad433d867100aa 0x7543888a05061a 0x22629886bb0192)) (q (w 0x1c7440a84f5113d 0x75404482010196 0x281429886bb0192 0x226567872b0e22) (w 0x2d1c0e483ab1001 0x20a446b88dd0882 0xc3415a8acf0e56 0x22e2065c711140a))) (q (q (w 0x22440c88b700aa 0x15630280cb088a 0x13740ce83610f39 0x1fc43fd87ef0fc2) (w 0xc3415a813300aa 0x163888a05000a 0x1402ac0070241 0x16cc1a84005802e)) (q (w 0x17142e18a590912 0x91c1eb85b10ace 0x21ac135827700d2 0x29bc19f80cf017e) (w 0x21cc43788090e22 0x21b400288751c0a 0x14c435d88770192 0x58426481da8113)))))) (q (q (q (q (q (w 0x9ac13b8069113e 0x226a034c33f017e 0x32e45c88dd0c62 0x6a06fc0df11b5) (w 0x8cc07582e50732 0x3264244851103fe 0xad433d86a717ae 0x3243888a05061a)) (q (w 0x45200dc5310d76 0x3ae2988703133a 0x17e4292819f1b3d 0x2394220889d11da) (w 0x1c0c36d8adf01d6 0x2b3c3958a6f0a62 0x15142f785f3096e 0x1c44502833f01be))) (q (q (w 0x14d400d40eb861a 0x3ac33788bb1126 0x32c06f85450be6 0x1cac3888a05067e) (w 0x193a065c30d159e 0x1f6470581df067a 0x22ac15c86350f6e 0x22e4412889b11aa)) (q (w 0x1c5c0198cd281d7 0x267444886350f9a 0x235a08ac5310e06 0x1cac5378829012a) (w 0x281418682b5159e 0x121c00d40958e22 0x224c4fa85f30a6a 0x3ac04a8115116e)))) (q (q (q (w 0xcfc03480cb0c0a 0x2b3c3958711140a 0x5c044830d000a 0x1e0c1b082be800b) (w 0x6200dc1e90f4e 0x156446b408989aa 0x125400d80648197 0x21dc19f80890fd2)) (q (w 0xa84312401b800a 0x210422784ff0b8e 0x17d40d38051009a 0x17cc2f784b70952) (w 0x281465f86fb0dc2 0x16c42d689fb0e22 0x1cac20885a50b5e 0x12d42354065959e))) (q (q (w 0x13442084fd089e 0xc1c479864500a2 0x10442d285b100ca 0x1b8400d886913f6) (w 0x2b3c3958cbf0df6 0x3814439886f1012 0x21dc064886b10ea 0x1f0a00dc5310d76)) (q (w 0x6430f87ef0262 0x193403484d5067e 0x6c18680050cf6 0x1ffc64e82a8809b) (w 0xcfc06f833f0032 0x146002801b09aa 0x87434f839703e5 0xcfc515891d0a22))))) (q (q (q (q (w 0x19626a85310d76 0x1a60f483ef02d9 0x1d44680836315b1 0x1aec06482b50cee) (w 0x1c4450285450a62 0x2261cd8399061a 0x80440a89fb1021 0x5f4018880081d7)) (q (w 0x19ec32685310d76 0x3ac0448031861a 0x2b3c395833f01be 0x6c026806509aa) (w 0x16028819b000a 0x14d464c8233023d 0x23b41b1817d12d2 0x227404a80cb033e))) (q (q (w 0x1446b88dd0882 0x19ec35385310d76 0x2b3c395871114de 0x5c026801b061a) (w 0x19dc187834c800b 0x2de414b801f08fe 0x15f466b835d02ba 0x21dc12e822f0af2)) (q (w 0x21cc702812f10ea 0x1aec19f880910de 0x29bc33d86950a62 0x6e0028711140a) (w 0x238400fc4dd0f6d 0x1aec46e8aa315de 0x2f5a026c0050a62 0x1dc41178e070756)))) (q (q (q (w 0x16545064051861a 0x3245bc820f045a 0xe641cd805111ae 0xa0401487710412) (w 0x6c18682b5009a 0x1a5429886bb067e 0x1c44502867b0d4e 0x332002c017000a)) (q (w 0x2134175878300d2 0xcfc011887b0fd2 0x1e9a00dc877000a 0xabc29080a31afe) (w 0x19c4002854b0fd2 0x33a026c86d0cf6 0xf9c02681090406 0x19600d80050a96))) (q (q (w 0x6e03284d50035 0x32741ce82550fbd 0xcfc01180311462 0x1962b0815906c6) (w 0x1ee405489cd0ee9 0xf9c29080a3090e 0x14c4381833f0082 0x152c2b0815906c2)) (q (w 0x1354002801b00ca 0x5c002801b00ca 0xb3c33c804c8037 0x143f480190a96) (w 0x8e011805c8083 0x13619f80991065 0x402685210f39 0x10433d86710a96))))))) (q (q (q (q (q (q (w 0x2bbc19f80050046 0x13600d85310d76 0x1c3f881cb0fd9 0x2026c531009a) (w 0x13446e87fb15c2 0x19ec3268041061a 0x18c00d40418036 0x804104404d8082)) (q (w 0xf4274879c80bb 0x2bbc1ae839b1a36 0x1aec0648945154a 0xc3415a86050a62) (w 0xa201ec711140a 0xf446e87fb168e 0x140118561009a 0x1a5402e8041067e))) (q (q (w 0x26a011c01b0cf6 0x2ccc1db83cf04be 0x14c435d8877128a 0xf4274886c807b) (w 0x1aec43b89451666 0x21dc57787a70a62 0x1aec002854b067e 0x247201ec01b0a62)) (q (w 0xfe2020c8dd05be 0x19bc0e58225145e 0x14c435d894516f2 0xa0419f867b0d2a) (w 0x21340198a6c809b 0x10402687db11ca 0x152c19f83c5073a 0x2372026c5310d76)))) (q (q (q (w 0xad429886bb02d2 0x1743888a05061a 0x2031c67b0d2a 0x2de4107822d0b2a) (w 0xad429886bb0192 0x1a5402e8711140a 0xe6401482810cf6 0x22618687710736)) (q (w 0x22445d80fb1159 0xa040148771072e 0x1584026860500c6 0x29b4426404d861a) (w 0x2243ed88e503e6 0xf140208397073a 0x10629886bb067e 0x22b423186890ab5))) (q (q (w 0x1f6c6a181dd03e6 0x1dc40448397073a 0x134020860500c6 0x32fc37080050ac2) (w 0xf418680230036 0x15c2002c075002e 0x9c4077401b8972 0xa140ed402383c6)) (q (w 0x214002403d817e 0x21b419f8b3310f6 0x124c1ac40418342 0x2102026c1e7087e) (w 0x113c0b5846d0a0e 0x21c434841510d6 0x1241478b0f15e2 0x1343d381250abe))))) (q (q (q (q (w 0xb9c1d1863f041e 0xc1c08d82190f06 0x8941a3834b061e 0x1bec16b829b050e) (w 0x213428886a70dc2 0xd433d8cbf002e 0x21d44378809000a 0x1fa419f8b3310f6)) (q (w 0xa1a020c0410032 0x2134024c22505ae 0x6cc0e4406392d2 0x238441888db0a8a) (w 0x1704018839b00c6 0x19ec3538019006a 0xad4567872b14de 0x1041868711140a))) (q (q (w 0x5c0208065000a 0x31c3ff404180ea 0xcfc64e848905ae 0x1fc400b8019000a) (w 0x146c55040638032 0x1dbc032c7790f7e 0x17ac03240859a22 0x33ec3f787ed11ce)) (q (w 0x1a5403180850372 0xa04298867b0d76 0x1fa464e87ff0ff2 0x1040028019067e) (w 0x1654019878880c7 0x8b415b820f113e 0xc345eb82b503fe 0x11dc03182a30732)))) (q (q (q (w 0x1c44502867b0d4e 0x10442682db05b2 0x1b6a032c3630a22 0x31c34740858a16) (w 0x14c435d836300ca 0x1d442682d7000a 0x22616e826e80cb 0x2563ef88e71161)) (q (w 0x21ec031834f0112 0x1a540208daf11c2 0x364a044c0650cf6 0x17ac508895d00e6) (w 0xcc3cc82dd08ee 0x18c19f867b0d2a 0x1046d788e110f6 0x1d2039c08900ca))) (q (q (w 0x1cc3ef839d0062 0x5c00c806510f6 0x18c034878280cb 0x3484421407380ca) (w 0xcfc0cc8bd70a36 0x1cac33d86a70b82 0x1dbc1cc8075159e 0x144423b806300e6)) (q (w 0xb6429886bb06c6 0x14032884d05b6 0x122c69040738082 0xec43c440898f06) (w 0x83c44f85950f9e 0xad40ff822d056e 0x19ec353830d17ae 0xe6403a8711140a)))))) (q (q (q (q (q (w 0xb6c03980890ede 0x144435d82d705b2 0x104298884d08ee 0xd8c002806500c6) (w 0xebc261819280e7 0x5843ef851b03c6 0xc40148397073a 0x1403280630032)) (q (w 0x10403988e110f6 0xdfa014c01700ea 0x180431280318b6e 0x13fc0798a5d1b2e) (w 0xd438b86db08c6 0x10643680050052 0xcd2031c3070745 0xb6c03140418082))) (q (q (w 0x144424483470536 0x2502031c67b0d4e 0x1c2032c27b05b2 0x14442448063073e) (w 0x142e08e050366 0x8bc43788090c0a 0x1943888a0514de 0x21cc014867b0d2a)) (q (w 0x992031c07510ea 0x18c018c54b0062 0xa4002833f0082 0x72400e88b88083) (w 0x2f5c0ac81ff0456 0x2b3c395867b0d4e 0x1c44502830d056a 0x741b0801e803b)))) (q (q (q (w 0x18140208035162e 0x18e00285c10052 0x13c032c1f70365 0x29bc33d864d0a8a) (w 0x1c44502830d056a 0x13743da407186be 0xd458b801d06c2 0x170401486050082)) (q (w 0x1b3c2c54073800a 0x1c468081ff0ea2 0xd7c03180730a8a 0x170458b801d06ba) (w 0x28145378605006a 0xc3401480050e22 0x124244401d8082 0x19ec353803517ae))) (q (q (w 0x7c0144049800a 0x614032406386c2 0x29bc33d864d0a8a 0xc3415a8acf0e56) (w 0x1961af8711140a 0x28ea038ce0b0579 0x1ed403889e71be2 0x193430285c100ca)) (q (w 0xd8400280290cf6 0x13743cf40658092 0x1241b0806300ca 0x1d40148041003a) (w 0x2f5c1ad8b2e803b 0x15cc27182250c02 0x163401a854b047a 0x19ec353801d00ea))))) (q (q (q (q (w 0x7601480050082 0xaec10f803301a5 0x8b43c887d70732 0x1dbc2888489045e) (w 0x1aec01a8bd708ee 0x1a9c33886950a62 0x281418682b50cf6 0x104002801d0e22)) (q (w 0x14400f40498052 0x14633d86a70d2a 0x8b4410896f0309 0x5bc0b98d150736) (w 0x235414083b30ee2 0x1a9c34a860500a2 0xad4567872b0cf6 0x18e3888a05061a))) (q (q (w 0x1df2028c36100a1 0x279c4ae81df010e 0xecc3b881610756 0x34c02888d50f6a) (w 0xd741b0835f00c6 0xd42e0830d0092 0x14020867b0d2a 0xc403a801d0052)) (q (w 0xa4002833f003a 0xd4a002c02909aa 0x5c002401d965a 0xa60f1844c800b) (w 0x51a018c0dd0b75 0x2fc0bf827902a6 0x5d43f8403583b6 0x6400287e70ffe)))) (q (q (q (w 0xf5c1c082068083 0x21745fe85790ace 0x14430885710ca 0x126020871114de) (w 0x159c11283d7027d 0x27d445c88ff0312 0x2445d88b7117e 0x10405f8049017a)) (q (w 0xd2024c71114de 0x12403a403584fa 0x146002802c8093 0x82a024c0ed0091) (w 0x2c640fc8497037a 0x89414a80fc80c7 0x19621883d7059a 0x7e41d383c70601))) (q (q (w 0x19404380a91446 0x13641bf84dd079e 0x1440a6802714ba 0x19633d86710092) (w 0xf3c1e3807f00c5 0x1f4c3e0804280c7 0x1f644f3854511d6 0x1dc02383d700c6)) (q (w 0x181426c837f09ba 0x46c3888a6f150a 0x21c12b81c11066 0xe74013814d122a) (w 0x1440008177042e 0x18a021c0650092 0x13641bf84dd008e 0xe9c0a68027150a))))))))) (q (q (q (q (q (q (q (q (w 0x1fc458486350f7e 0x40a680270086 0x82a000c0510092 0x7ec0de849700fa) (w 0x6d401a83cf008e 0x5241bf84dd09b2 0x2fc0a68257150a 0x1240288001004e)) (q (w 0x6a44d6400180ea 0x60008051006b 0x10e1bf83c90145 0x600b800100e9) (w 0x21dc3c18d59057d 0x141138000808f 0x368c09687be8093 0x2a46e085df073a))) (q (q (w 0x159c11283d7027e 0x15e42a28a6f1872 0x1fe43fb87fb0e22 0x400c87ff0fd2) (w 0x19626a800080c7 0x168c52c406380c6 0xf5c163839d031a 0xf403b8047044a)) (q (w 0x8c0a480690286 0x2fc032867b0d8a 0x403184950092 0x462011c01700ea) (w 0x8c02480638a96 0x1d2000c00109aa 0x16b41fd402380a2 0x138422f840b0b4a)))) (q (q (q (w 0x181c4f94049891a 0x351c1de8247070a 0x176c2b382d70b5a 0x20ac1ff83d71a46) (w 0x1ffc0e8828f0476 0x1fa429886bb091a 0x12405b871114de 0x1fdc2a28acf0e56)) (q (w 0x401180410ff2 0x57c4e740418032 0x11742648257083a 0x133c24184310062) (w 0x19605e800106fe 0x7f2038c37f0081 0x120c2ed81bb0c2e 0x2dc03885b70426))) (q (q (w 0x8c01380bd00ca 0x7ea020c0410002 0x1a6406a818105f2 0x1c605f8149036a) (w 0xdd40bf820503f5 0x1c40f68279051e 0x6d401e8151093a 0x2fc00081490d32)) (q (w 0x74453e8455017a 0x1324543403d8002 0x138410381ad083e 0x8c000803d091a) (w 0x192000c041017e 0x10405f8001004e 0x8c01a80750046 0x4040e14001802e))))) (q (q (q (q (w 0xd60a486990a7e 0x38c2b7403d8002 0x23401987808083 0x2dbc3e3849510ae) (w 0xf1449e8531073a 0x74c43088650fce 0x400c8005109e 0xfc09c803880cb)) (q (w 0x21c3f88009124e 0x1efc112895d1826 0x368c3d4869508c6 0xa0433d8af914d2) (w 0x1fe43fb82df127a 0x643fd87ff0fd2 0x235201cc0650002 0x1cfc46288dd0116))) (q (q (w 0x19ec34a805d0a62 0x19401e803880e3 0x21cc020880a807b 0xa5c4ae828310de) (w 0x9a413080710646 0xb8453682c11b5e 0xf404380af016a 0x433d86950072)) (q (w 0xe454280648073 0xf609a88788073 0x1de201cc0170071 0x12046d184770566) (w 0x135c3ce40418032 0x402087bf031a 0x14c435d87e90ffe 0x2043ff40418032)))) (q (q (q (w 0x1043f880050fce 0xa2a032c0190072 0x53c03280870156 0x19ec34a80410fe2) (w 0x400287e70ffe 0x1e02032c0390032 0x6bc0f081df054e 0x1e92038c00516da)) (q (w 0x63449a88c30186 0x213c03887c7073a 0x14c435d800510ca 0x27845b840718002) (w 0x14c44328a4308c6 0xe442f8071051a 0x15ba038c00500ca 0x38c16082c304fe))) (q (q (w 0x201c16e83990736 0x2bc05a87811186 0x1aec34a8071010e 0x213c03285310cf6) (w 0x4002885d10b2 0x2b246648a7e80e3 0xfac033846080e7 0x1cc24180bb020e)) (q (w 0x1cac62f8b0b10be 0x40028acf00e2 0x1f7a033c0650072 0x22c471280718a46) (w 0x1d201dc14f0076 0xe443a80491c0a 0x11dc24a8d588093 0x53c4368049144a)))))) (q (q (q (q (q (w 0x19400c844510f6 0x19c0008acf0e56 0x19401a80668093 0x35342a440738002) (w 0x63423b877680ef 0x1f629886bb06e2 0x36bc3cc82dd0581 0x1f426b865480ff)) (q (w 0x2bc03b807f0276 0x12401d8073010e 0x19401c867b0d2a 0x52a01cc00100ce) (w 0x19403380390176 0x10b44744039802e 0x17bc30382c90cd2 0xe14389873b0a8e))) (q (q (w 0x1a545028ced0c8a 0xe641cd836f0e7e 0x24f4298867b0e22 0x382024c2df154a) (w 0x2a9449e86950732 0x1fec032c2df0cf6 0xa043f987e10ac2 0x102c4ac40678ff2)) (q (w 0xa041f489a50362 0x290c34a872b08c6 0x1fa43fc867b159e 0x643ff80390002) (w 0x1cc02087f080e7 0x1401c800100ce 0x10600b80190fd2 0x77c5a98c4d1365)))) (q (q (q (w 0x1ce076803880cf 0xf4c2ec835b15f5 0x132c5b580e50baa 0x152c1f4814916b6) (w 0xe401180730082 0x2d64665807e80fb 0x19ec3ef86951c4a 0x403e88b10a46)) (q (w 0x8c0208039168a 0xb5c2bb8cce80fb 0x11dc244882d0f16 0x1f4403387af06e2) (w 0x19445d88a311ce 0x22cc40c88b90502 0x1403e886d117e 0x2d142b08001088a))) (q (q (w 0x19e01180410072 0xfa40bc837101a1 0x19c0208073092a 0x12ec04a40738072) (w 0x1fa03ec48d07c6 0x1f422f89b7010e 0x19434a88e5091a 0x23444188daf0cf6)) (q (w 0x4002807310f6 0x19c02080390ac2 0x1d4c6804039802e 0x25c049857b0b92) (w 0x12a407485f28083 0x289c191804101b2 0x21ac5678aa500de 0x21dc3f48e0504ba))))) (q (q (q (q (w 0x1814002880910de 0xf72020c0010072 0x15f42b5866907e6 0x1c44537856f041e) (w 0x25c2bd85630daa 0x14c439f81710126 0x45c08e801e80cf 0xe4188816f0766)) (q (w 0x19c052401f8002 0x24f42e783230736 0x111400282df154a 0x19e33d86950002) (w 0x724029804f0725 0x36c446e80cb168e 0x7c03388c911ae 0x266c395869500ba))) (q (q (w 0xe43028acf0cf6 0x15ba00fc0410002 0x289c20b86451a66 0x20bc191839b0452) (w 0x122452c87a9159e 0x1fbc3fc82df0502 0x1fcc3fd87f713e2 0x1814020801f0fc2)) (q (w 0x7e03a80010072 0x30427f807b032d 0x4407c8537072e 0x288c0868b5706fe) (w 0x46c5b58ab1168e 0x1aec0d181a502c2 0x1a4c488864b131e 0x28c112808702ba)))) (q (q (q (w 0x2a142a58679145e 0x8c00f80010072 0x16b43af86248083 0x1c24346839708c6) (w 0x15dc30880870d16 0x28bc5ad8043044a 0x1fe414082df0a96 0x1043f487fb0fe2)) (q (w 0x7e0008039003e 0xa042a28053009d 0xe2020c67b0d2a 0x5c00f804389aa) (w 0x16dc3b08a5c803f 0xcd41bf832d1b2e 0x13fc3c18d5514fa 0x21bc43686db0b6a))) (q (q (w 0xe400f80011012 0x1ac1bb8214809f 0x3554148837f1942 0x2a1456381bf0922) (w 0x32fc325801f0046 0x1892029c0010072 0x176c30b86111b86 0xdfc10985b7048a)) (q (w 0x1b6c38b84ff08c6 0x7c0008023150a 0x10449a40678072 0x206445b810d0392) (w 0x1cac02980671166 0x42e08605159e 0x1060278039003e 0xab46a786ad0c49))))))) (q (q (q (q (q (q (w 0x102027c49d0b72 0x1d400f80390a26 0x10403387f08083 0x135400f80390a26) (w 0x27200fc0170072 0x17b42f789cd01e2 0x15b42fa82830042 0x8945728b7902ba)) (q (w 0x66c222814d01fa 0x1a5465f898f003e 0x1c445028a6f0cf6 0x21d470280010072) (w 0x21cc436825d06b6 0x14404884f10ee 0x41442a40218002 0x2c2c42f82df0f52))) (q (q (w 0x106000800510c2 0x8940ae80870069 0x7c49e835b01fa 0x1a54020814d150a) (w 0x14e01c80010cf6 0xd6c0c283bf0355 0x7246fa842900c2 0x23740658247105e)) (q (w 0x232446b88ad1b62 0x29bc395805d00a6 0x19ec3888acf0d2a 0x8402080010c0a) (w 0x2ac2010c0750072 0x5245b540418292 0x14e00f80230042 0x1042a58bf707a5)))) (q (q (q (w 0xe4010802300a6 0x2b5c0b24021803e 0x40410981fb13ee 0x35c057823901ee) (w 0xd40e1853f046e 0x40a484dd099e 0x8c00f8039150a 0x12fc02740018042)) (q (w 0x16341f28add0b26 0x8453e854b0002 0x602180390046 0x200fc005044d) (w 0x8602a8001802e 0x39a003c001000d 0x92011c001000a 0x1c5a012c02300c6))) (q (q (w 0x40c34c80ad19a6 0x43c0008a790ca2 0xd601180210292 0xd411086170435) (w 0x152c01280230042 0x2d0c0d486508047 0x96000810f0292 0x64445b403581fe)) (q (w 0xe600288570002 0x2c41ad80ad0589 0x9cc45f80390442 0x1442b8149004a) (w 0x8e01080231176 0x35d409b8189011d 0x5c43888a6f154a 0x17416f85310e7e))))) (q (q (q (q (w 0xd5c112867b0d2a 0xe60a4893d06b6 0x290c0eb846f1ba1 0xe412481811b5e) (w 0x89434c8b79166a 0x1a5443c8357010e 0x24f4552867b06b6 0x8402881490002)) (q (w 0x374201cc02305be 0x92404d81cb0302 0x1a640808267029a 0x21e41ad808706aa) (w 0x19ec16f893d154a 0x52400080230a62 0xe601c802100a2 0x22020c8790865))) (q (q (w 0xe407f8b430a3e 0x2601080510292 0x21c5fc8a6d10f1 0x148c3ed40438292) (w 0x10c34c8181038e 0x1440048b450e7a 0xe433d802101fe 0x70a004c0010046)) (q (w 0x5245a180230a3e 0x84028803901fe 0x36c4c78538809f 0x251c0b080590826) (w 0x2fe41d48699129a 0x52407f82d714da 0x334c344804080a7 0x2c843ed4041913a)))) (q (q (q (w 0xac02980410752 0x22b431483d709ba 0x13c5a284d90e7a 0x21dc01181491686) (w 0xe4000802101fe 0x1f42004c0510012 0xe740488c4b0b06 0x24f4552887906b6)) (q (w 0x21b40a482df0cf6 0x1442b80011126 0x8c00488bb0042 0x644028400980ea) (w 0x1fec00087f70ffe 0xacc3df40218032 0x1de40108c71031a 0x15e435d873f0c06))) (q (q (w 0x1fa43f687fb0a62 0x400487f70ffe 0x1dda010c0510032 0x11c24481cf05d6) (w 0x2f641ad898b0286 0x86432883d30206 0x24087814914f2 0x19ec362802100a2)) (q (w 0x1afc3c140238002 0x443d886910e6 0x8401180348057 0x8600484d500a2) (w 0x23da011c1450445 0xd600087871ba2 0xa72010c02100e9 0x2f64138810b028a)))))) (q (q (q (q (q (w 0x7c004403983c6 0x410687e8803f 0x368c28787788083 0x1fec2bc893d1046) (w 0x643ff87f70fda 0x11e01080090002 0x4536883f0b9d 0x2a92027c0210082)) (q (w 0x37ec1e686331ba2 0x104004804f09a6 0x13e01080470002 0x23640f8856519d1) (w 0x1efc269883f0ef2 0x1fec16f8aa5073a 0x10402787f70fda 0xac450189af0dbe))) (q (q (w 0x840008009008e 0x3564048803c8083 0xac15587830e8e 0x443b887b10d2) (w 0x84536801f0082 0x7a411c8cc48057 0x24f41ce85d6808f 0x11c020404f954a)) (q (w 0x11e0048021003e 0x18a432880371685 0xde0008149049e 0x10c4c28305009d) (w 0x96400481490cf6 0xac01080410002 0x1a242a6402b803e 0xac029c8770087)))) (q (q (q (w 0x84000804714da 0x1562b288228057 0x24467485650585 0x21a443987830c06) (w 0xcec30c40598002 0x15dc5f7843d1632 0x100c33482cb08b2 0x10ec27484631842)) (q (w 0x1544f3405d83c6 0xd40488ce90586 0x1641ce805d0eee 0x29b450180410012) (w 0x9841cb826906b6 0x11c15889af0dbe 0x14c00080210056 0x84000804714da))) (q (q (w 0xae00f80630043 0x7c01081a90005 0x1243fe40038056 0x1f842b080650502) (w 0x143ff87e90fe6 0x17c6f5402b8032 0xd60f3898b16a6 0x17c02b851b0329)) (q (w 0xa240f1824918a6 0xd6c01a8d59009e 0x24552893d072e 0x7c01080010056) (w 0x6343dc40218006 0x33dc05087db16a6 0x29b4021402b83d2 0x1cf201ac8770002))))) (q (q (q (q (w 0xd40f482510056 0x21dc00485310d76 0x843fd88e501fe 0xe00f80030032) (w 0xe00184d50011 0x2668c8cf70215 0x2d4c628805f1ac9 0xa00fc37d1306)) (q (w 0x29c14c4003802e 0x3c0e68b048043 0x99c0018c0b047e 0xfc09c8d81001a) (w 0x53c01080050fce 0x12043f880050fce 0x3600c87ff0006 0x1e408080f7031d))) (q (q (w 0x111c152824d04c6 0xc5c0ab81d906ea 0x1ffc053806d169a 0x1400c87e704ea) (w 0x44c18c400f8006 0x4c0c186250222 0x712009c0190e16 0x34a41e38013153a)) (q (w 0x1fe43f78a4d0b5a 0x9d400087ed0fd2 0x1fc400780050fce 0x1cac00180190902) (w 0xbe2006c00d159e 0xfc6c08c0b0e66 0x1f9c001800d0272 0x6a006c019000a)))) (q (q (q (w 0x20b416c839908ca 0x14441fa86db0dca 0x1fc43f087ff0912 0x1fc4007c14f0042) (w 0x1ffc00187f70566 0x1fb43f480050fce 0x640068da30002 0x2a8406387f08027)) (q (w 0x122416b8d2d078e 0x4c00dcda30ffe 0x3600680190006 0x1ffc001800f0fed) (w 0x1fb43f480050fce 0x7bc3f88da30002 0x3e00681eb0032 0x7ac007801b0005))) (q (q (w 0x53a006c019001a 0x143f387f104da 0x1204007c0190ffe 0x16c3f840138006) (w 0xa1c12d814f03ea 0xb5c1cb89f90462 0x4c6d184890a22 0x143f387ff0006)) (q (w 0x11c41fa40138032 0x1de43f6801b8fe2 0x11da010c0190002 0x84240802b9b46) (w 0x343bc80030026 0x4f40a040138032 0x8600287e70002 0xd60098019001a)))))))) (q (q (q (q (w 0xef416b802f0281 0x143f381a90002 0x3401a8da302f6 0x6a009c0190026) (w 0x43f680030902 0xac00c800d0ef2 0x6400687790026 0x368c26b800e801b)) (q (w 0x1fa41ce80190a22 0x18245a6400f8032 0x1f9c010800300da 0x3c3f4839d000a) (w 0x3e00c800d0f7e 0x1fa40078da31325 0x3e00c800d0f7e 0x143c3f885250109))) (q (q (w 0xb7416c87790c8a 0x29644c7836b06de 0x1f843ff8cbf0a22 0x1fb43f4839d0fe6) (w 0x14446d180010032 0x1fa400687bf073a 0x3600b8019001e 0x1e00684d5000d)) (q (w 0xa4c0e48df50c89 0x16f406987f913e2 0x1f8430285c10fde 0x1c54158892b0fe6) (w 0x1cac03a85310d76 0x43f687e9159e 0xc26e879d0fee 0x1fc2007c007001a)))) (q (q (w 0x34003800f09aa 0x140aa802c801f 0x2652009c0030b1a 0x1de441f846305ba) (w 0xc069804b055a 0x4c00087ed0fd2 0x1d4003800d001e 0x53c40d4007802e)) (q (w 0x27c19e8c4d1c4a 0x3609a827d03be 0x3e000810f04a5 0x1a3c041839d0255) (w 0x34007886d0fa2 0x14c435d8051026a 0x6c67b0c9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,207),(1,240),(2,55),(3,158),(4,9150409306713458090118),(6,614087780985033959010499674144),(9,136904700747822),(10,98967590600851),(11,33),(14,136905372786913),(15,9187302795410767290502),(17,100615985356846),(18,100615985446958),(19,136901479964718),(20,1121528813467197597),(24,9187564032779745599534),(25,123155973906577),(27,126456119418927),(28,9150598471092081500206),(29,74961887142627067202117664),(30,1072111388244140379921442930702),(34,455612715245090992391564951686),(37,136905372786833),(38,1085491217066877081),(40,1491059),(52,15100797073),(56,9150287688079015370784),(58,114),(59,1008885487811026958),(79,824246153520562329),(89,87420772114478),(92,87420772081710),(98,7600707155339020124207),(99,8892123343589384585248),(133,9150409306712719835270),(145,927825095786504250),(157,132506251944093),(169,100616522227758),(170,127558852468782),(175,136901480063123),(177,132503030800430),(179,32438747373585),(197,93469629595694),(212,127005875298350),(221,97317987409966),(225,8486326515111373619247),(232,1117025214175485998),(250,74962293209700666021568558),(264,132506252378321),(272,1040432681274564654),(282,12416524334),(289,69822218311739173887852591),(293,67705712665680887887872046),(324,7600882804521855770671),(327,11544125578),(335,1040432131384459310),(342,1121528813870252205),(344,424),(395,96768433111086),(414,720663361822449710),(489,116010826260627),(580,3758489632),(625,9187564043223227007144),(657,53332421115933),(664,413),(677,227),(757,1360130521329647633),(798,927827294809759776),(829,432),(842,3547439),(844,100615985512590),(879,3481935),(907,6510215200),(932,3481963),(948,1441182670238515217),(1084,130872972157180921396854798),(1139,50031738830877),(1208,132506722082992),(1221,123705729695897),(1264,15201202598604196544537),(1274,1035951067315855456),(1277,109412029908202684592807978),(1292,100952906816085069752877070),(1300,11142315338119445266446),(1340,1035943376841785478),(1373,1085494518957400233),(1403,4462655056206179551408873255616652),(1413,100059182391339),(1441,100616455241874),(1442,127005875232903),(1449,824246703410585742),(1509,824250002012627091),(1529,824246152782233734),(1536,1008923428546789520),(1574,824246703410618515),(1591,1121523862846480534),(1600,9150670554527931170984),(1703,1121528813870096557),(1708,136349642866745),(1715,8265136755452319170704),(1781,8523224525001301680266),(1799,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x54c05c828f0315 0x16b40fa400b8016 0x9dc2d282d7062e 0xdc44fd84110912) (w 0x27d43d788a31172 0xec44988bf116e 0xc0e8800d0016 0xac43a4800700a2)) (q (w 0x27ec42a400d8002 0xac43a4885f1616 0x4002885310ba 0x1e4c0b387d8801f) (w 0x1e1c0b387cc8033 0x3401b800e8037 0x56c1c1400d800e 0x94110829f1796))) (q (q (w 0x6a42a58abb0292 0xc006800700a2 0x28a416e8792801f 0x2d0c043822510f2) (w 0x8634a81490d32 0x1e0404884711431 0x148c36f87c70066 0x215c42988550562)) (q (w 0x3c0038001000a 0xb5c1ad80c6800b 0x21c05088791bd6 0xc09a81e5036a) (w 0x1e6a015c67b000e 0x118c4f087ad0a46 0x14c4001802b0e2e 0x345a28009001e)))) (q (q (q (w 0x22c2015c007000a 0x2d14004802b00e2 0xae0068005000e 0x1f4447382811171) (w 0x24015886d1146 0x340028b45001e 0x840914009800e 0xa240858181013e)) (q (w 0x145a2800f0002 0x19ec0048007001a 0x1600480010c7a 0x224c3c5809100ed) (w 0x40078009000a 0x140348006800b 0x1c09d80028013 0xd6c022400d800a))) (q (q (w 0xb5c0b180f50912 0xcf4059804d030e 0x4d40f3898b16a6 0x3202007c003000e) (w 0x1a6411a82110376 0xf4c2578e0f0206 0x40a4802514f2 0x7440058003000e)) (q (w 0x1c00280510006 0x88414f83828017 0x3c0aa85910292 0x24001800b0072) (w 0x16003800500a2 0x2e3c18d590ed1 0x2c04882dd0079 0x2e00088690f06))))) (q (q (q (q (w 0x17ac3c488e70eed 0x62007c67b0d2a 0x2c00d800f0502 0x14c433d86bb001a) (w 0x14400280090002 0x7a002c017000e 0x3134012400983be 0x25c2005c00700a2)) (q (w 0xc420184a10c2e 0x383c00a86990376 0x57c0bf83d3095e 0x40a4802514f2) (w 0x14401180270026 0x78400280030052 0x2bda005c0070016 0xab46a78c011ace))) (q (q (w 0x6dc637805709c6 0x6042c684d90482 0x5245f981c31686 0x414480030066) (w 0x1400180290012 0x26005800700a2 0x1440048b45006d 0x12004c0070016)) (q (w 0x40c125400b89ba 0x40a4802514f2 0x1c00480510046 0x1354002400b8016) (w 0x2e00280130016 0x360038051006e 0x90c0da80110189 0x60a4800103f6)))) (q (q (w 0x14006804b0005 0x3c00e8000801f 0x1c0288b4509ba 0x2c0048003000a) (w 0x75001a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h31 h32 h55 h59 h61 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3981,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R u126 Z3004 126)⟩,⟨⟨(R Z294 u66 66),Z4085,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1038,Z2039,Z3500⟩,⟨(R u65 Z449 65),(R Z1234 u96 96),Z2330,Z3756⟩,⟨Z646,Z1440,Z2656,Z3901⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z914 82),(R (R (R Z1904 u97 97) u109 109) u117 117),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z328,Z4112,Z328,Z328⟩,Z1100,Z2059,Z3574⟩,⟨Z517,(R u18 Z1297 18),(R Z2377 u109 109),Z3794⟩,⟨(R Z747 u31 31),(R u32 Z1514 32),Z2707,Z3921⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,Z952,(R u98 Z1950 98),Z3325⟩,⟨⟨Z347,Z4141,Z347,Z347⟩,(R (R Z1153 u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3617⟩,⟨(R u107 Z551 107),Z1343,(R (R Z2485 u111 111) u128 128),Z3829⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),Z2859,Z3941⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4046,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3437⟩,⟨⟨Z405,(R Z4160 u117 117),Z405,Z405⟩,Z1192,(R u108 Z2262 108),Z3686⟩,⟨Z618,(R u32 Z1400 32),Z2594,Z3866⟩,⟨Z805,(R u107 Z1777 107),(R (R Z2909 u119 119) u128 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3985 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R u108 (R u98 Z1840 98) 108),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z302,(R Z4093 u117 117),Z302,Z302⟩,Z1046,Z2043,Z3528⟩,⟨Z460,Z1242,Z2338,Z3762⟩,⟨(R (R Z670 u93 93) u109 109),Z1455,Z2671,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4009,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,(R u34 Z1911 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z332,(R Z4127 u109 109),Z332,Z332⟩,(R u82 Z1113 82),Z2083,Z3585⟩,⟨Z529,(R u18 Z1306 18),(R u63 Z2396 63),Z3801⟩,⟨Z752,(R (R Z1547 u93 93) u96 96),(R (R Z2724 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,Z963,Z1962,Z3335⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,Z1161,(R u108 (R u107 Z2205 107) 108),Z3632⟩,⟨(R u107 Z557 107),(R (R Z1364 u31 31) u59 59),Z2512,Z3835⟩,⟨Z786,(R u98 Z1735 98),Z2878,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4053 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1000 82),Z2016,Z3462⟩,⟨(R u1 Z420 1),(R u32 Z1200 32),(R u108 Z2268 108),Z3691⟩,⟨Z624,(R u32 Z1406 32),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z812,(R u107 Z1789 107),Z2922,(R Z3965 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3993,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),Z1866,(R u108 Z3111 108)⟩,⟨⟨Z310,(R Z4104 u109 109),Z310,Z310⟩,(R (R Z1075 u93 93) u117 117),Z2047,Z3540⟩,⟨Z497,Z1254,(R Z2355 u62 62),Z3773⟩,⟨Z719,(R (R Z1470 u31 31) u61 61),Z2680,Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,(R u98 Z1932 98),(R u63 Z3272 63)⟩,⟨⟨Z336,(R Z4131 u109 109),Z336,Z336⟩,(R u82 Z1121 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3594⟩,⟨(R u107 Z542 107),(R u82 Z1323 82),Z2449,Z3808⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1620 32),Z2757,Z3932⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,Z969,(R Z1983 u55 55),Z3382⟩,⟨⟨Z387,Z4149,Z387,Z387⟩,(R (R Z1179 u95 95) u119 119),(R u108 (R u107 Z2253 107) 108),Z3639⟩,⟨(R Z588 u44 44),(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z790,(R u98 Z1740 98),(R Z2884 u55 55),Z3952⟩⟩,⟨⟨⟨Z276,(R Z4058 u93 93),Z276,Z276⟩,(R u82 Z1010 82),Z2020,Z3467⟩,⟨(R u1 Z426 1),Z1212,Z2283,Z3706⟩,⟨Z631,(R u32 Z1413 32),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z821,Z1799,(R (R Z2935 u59 59) u61 61),Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,Z3999,Z88,Z88⟩,(R u82 Z907 82),Z1875,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z318,Z4108,Z318,Z318⟩,(R u18 Z1083 18),Z2054,Z3553⟩,⟨(R Z511 u66 66),(R (R Z1286 u93 93) u121 121),Z2370,Z3787⟩,⟨Z723,(R u32 Z1501 32),Z2691,Z3916⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,Z941,(R u98 Z1942 98),Z3318⟩,⟨⟨Z343,(R Z4136 u117 117),Z343,Z343⟩,Z1132,(R u34 Z2134 34),Z3613⟩,⟨Z546,(R u82 Z1331 82),Z2459,Z3816⟩,⟨Z777,(R u32 (R Z1629 u31 31) 32),(R u126 Z2794 126),Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),(R (R Z2005 u111 111) u119 119),Z3424⟩,⟨⟨Z401,(R Z4155 u121 121),Z401,Z401⟩,(R u32 Z1184 32),(R u108 (R u107 Z2257 107) 108),Z3668⟩,⟨(R u108 Z606 108),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z795,Z1752,Z2904,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z4062 u93 93) u121 121),Z287,Z287⟩,Z1025,Z2028,Z3493⟩,⟨(R u65 Z441 65),Z1224,(R Z2299 u61 61),Z3738⟩,⟨Z637,Z1428,Z2652,Z3897⟩,⟨(R Z828 u96 96),(R u34 Z1812 34),Z2969,(R Z3976 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z838 1) 18),(R u108 (R u98 Z1836 98) 108),(R Z3015 u121 121)⟩,⟨⟨(R Z295 u66 66),Z4087,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1039,Z2040,Z3517⟩,⟨(R u65 Z450 65),Z1235,Z2331,Z3758⟩,⟨(R (R Z667 u93 93) u109 109),(R Z1446 u96 96),Z2664,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),Z1905,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z329,(R Z4124 u109 109),Z329,Z329⟩,(R u82 Z1103 82),Z2060,Z3575⟩,⟨Z518,(R u18 Z1299 18),(R u63 Z2385 63),Z3797⟩,⟨(R Z748 u31 31),(R Z1525 u62 62),Z2719,Z3922⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,Z960,Z1955,Z3327⟩,⟨⟨Z348,Z4142,Z348,Z348⟩,(R (R Z1154 u31 31) u55 55),(R u108 (R u98 Z2158 98) 108),Z3618⟩,⟨(R u107 Z554 107),Z1344,Z2488,Z3830⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1668 1) 34),Z2871,Z3942⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4047 u121 121),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),Z2011,Z3441⟩,⟨⟨Z406,(R Z4162 u121 121),Z406,Z406⟩,(R u32 Z1196 32),(R u108 Z2265 108),Z3688⟩,⟨Z620,(R u32 Z1401 32),Z2597,Z3868⟩,⟨Z807,Z1778,(R (R Z2910 u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3986 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z864 65) 82),Z1852,(R Z3093 u59 59)⟩,⟨⟨Z305,Z4095,Z305,Z305⟩,Z1052,Z2044,Z3536⟩,⟨Z472,Z1247,Z2342,Z3763⟩,⟨Z671,Z1464,Z2673,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,(R u34 Z1916 34),(R u63 Z3269 63)⟩,⟨⟨Z333,(R (R Z4128 u109 109) u117 117),Z333,Z333⟩,(R u82 Z1114 82),(R Z2086 u43 43),Z3589⟩,⟨(R Z536 u43 43),(R u82 Z1316 82),(R u63 Z2398 63),Z3803⟩,⟨Z755,(R u32 Z1617 32),(R (R Z2726 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4031 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,Z964,Z1965,Z3337⟩,⟨⟨Z363,Z4146,Z363,Z363⟩,Z1167,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3633⟩,⟨(R u107 Z558 107),(R (R Z1366 u31 31) u59 59),Z2513,Z3837⟩,⟨(R u32 Z787 32),(R u98 Z1736 98),(R Z2880 u55 55),Z3947⟩⟩,⟨⟨⟨Z244,(R (R Z4055 u93 93) u109 109),Z244,Z244⟩,(R u82 Z1007 82),Z2017,Z3463⟩,⟨(R u1 Z421 1),(R u32 Z1202 32),(R u108 Z2269 108),Z3697⟩,⟨Z627,(R u32 Z1407 32),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z814,(R u107 Z1790 107),Z2932,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),Z1867,Z3112⟩,⟨⟨Z314,Z4105,Z314,Z314⟩,Z1076,Z2051,Z3542⟩,⟨Z498,Z1256,(R u126 Z2367 126),Z3774⟩,⟨Z720,(R (R Z1471 u31 31) u61 61),Z2681,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,Z937,(R u98 Z1936 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z340,Z4133,Z340,Z340⟩,Z1126,Z2117,Z3595⟩,⟨Z543,(R u82 Z1325 82),Z2450,Z3809⟩,⟨(R (R Z774 u95 95) u111 111),(R u32 Z1626 32),(R Z2778 u62 62),Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,(R Z1984 u55 55),Z3384⟩,⟨⟨Z393,Z4150,Z393,Z393⟩,(R (R Z1180 u95 95) u119 119),(R u108 (R u107 Z2254 107) 108),Z3641⟩,⟨(R Z590 u44 44),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u32 Z791 32),(R u98 Z1742 98),Z2897,Z3953⟩⟩,⟨⟨⟨Z277,(R Z4059 u93 93),Z277,Z277⟩,(R u82 Z1011 82),Z2021,Z3488⟩,⟨(R u65 Z434 65),Z1214,Z2285,Z3733⟩,⟨Z632,Z1418,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R Z824 u96 96),(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z909 82),Z1877,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z320,(R Z4109 u117 117),Z320,Z320⟩,(R u18 Z1087 18),Z2055,Z3555⟩,⟨Z512,Z1288,(R u126 Z2371 126),Z3789⟩,⟨Z724,(R u32 Z1502 32),Z2696,Z3918⟩⟩,⟨⟨⟨Z146,Z4022,Z146,Z146⟩,Z948,(R u98 Z1943 98),Z3319⟩,⟨⟨Z344,Z4137,Z344,Z344⟩,Z1135,(R u34 Z2135 34),Z3614⟩,⟨(R u107 Z547 107),(R u82 Z1334 82),(R Z2460 u44 44),Z3817⟩,⟨Z778,(R u32 (R Z1630 u31 31) 32),Z2795,(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4043,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),(R Z2006 u111 111),Z3427⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,(R u32 Z1187 32),(R u108 (R u107 Z2258 107) 108),Z3680⟩,⟨(R u108 Z610 108),Z1394,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u32 Z796 32),Z1765,(R (R Z2906 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨Z288,(R Z4063 u93 93),Z288,Z288⟩,Z1027,Z2029,Z3495⟩,⟨(R u65 Z443 65),Z1227,(R Z2300 u61 61),Z3739⟩,⟨Z638,Z1429,Z2653,Z3898⟩,⟨(R Z829 u96 96),(R u98 Z1826 98),(R Z2990 u62 62),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z3071⟩,⟨⟨(R Z296 u66 66),Z4088,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1043,Z2041,Z3521⟩,⟨(R u65 Z452 65),Z1236,Z2333,Z3760⟩,⟨(R (R Z668 u93 93) u109 109),Z1452,Z2665,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4007 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u34 Z1906 34),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z330,(R Z4125 u109 109),Z330,Z330⟩,(R u82 Z1107 82),Z2064,Z3577⟩,⟨Z520,(R u18 Z1303 18),(R u63 Z2390 63),Z3799⟩,⟨(R Z749 u31 31),(R u126 Z1545 126),(R (R Z2721 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4028,(R Z190 u66 66),(R Z190 u66 66)⟩,Z961,Z1958,Z3328⟩,⟨⟨Z349,(R Z4143 u117 117),Z349,Z349⟩,(R (R Z1155 u31 31) u55 55),(R u108 (R u107 Z2198 107) 108),Z3619⟩,⟨Z555,Z1349,Z2499,Z3831⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2872,Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z998 82),Z2013,Z3451⟩,⟨⟨(R u1 Z411 1),Z4163,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1197 32),(R u108 Z2266 108),Z3689⟩,⟨Z621,Z1403,Z2604,Z3875⟩,⟨Z808,Z1779,(R Z2911 u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z866 65) 82),Z1854,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z308,(R Z4097 u121 121),Z308,Z308⟩,(R (R Z1071 u93 93) u117 117),Z2045,Z3538⟩,⟨Z486,Z1248,Z2344,Z3764⟩,⟨Z695,(R Z1468 u31 31),Z2678,Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4011 u121 121),(R u65 Z118 65),(R u65 Z118 65)⟩,Z934,(R u34 Z1917 34),(R u63 Z3270 63)⟩,⟨⟨Z334,(R Z4129 u109 109),Z334,Z334⟩,(R u82 Z1115 82),(R Z2088 u43 43),Z3591⟩,⟨Z539,(R u82 Z1319 82),(R u63 Z2402 63),Z3805⟩,⟨(R Z771 u95 95),(R u32 Z1618 32),Z2753,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,Z966,(R Z1979 u55 55),Z3339⟩,⟨⟨Z369,(R Z4147 u121 121),Z369,Z369⟩,(R Z1176 u95 95),(R u108 (R u107 Z2250 107) 108),Z3635⟩,⟨Z559,(R (R Z1367 u31 31) u59 59),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3842⟩,⟨Z788,(R u98 Z1737 98),(R Z2881 u55 55),Z3949⟩⟩,⟨⟨⟨Z261,(R Z4056 u93 93),Z261,Z261⟩,(R u82 Z1008 82),Z2018,Z3464⟩,⟨(R u1 Z423 1),Z1205,(R u108 Z2275 108),Z3703⟩,⟨Z628,(R u32 Z1411 32),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z816,(R u107 Z1792 107),(R (R Z2933 u59 59) u61 61),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3997 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),Z1868,(R u108 Z3113 108)⟩,⟨⟨Z315,Z4106,Z315,Z315⟩,(R u18 Z1077 18),Z2052,Z3543⟩,⟨Z504,Z1259,Z2368,Z3784⟩,⟨Z721,(R (R Z1473 u31 31) u61 61),Z2682,Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,Z938,(R u98 Z1937 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z341,Z4134,Z341,Z341⟩,Z1129,(R u34 Z2122 34),Z3596⟩,⟨Z544,(R u82 Z1328 82),(R Z2456 u44 44),Z3810⟩,⟨(R (R Z775 u95 95) u111 111),(R u32 (R Z1627 u31 31) 32),(R Z2779 u62 62),Z3934⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4040 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),Z1985,Z3385⟩,⟨⟨Z399,(R Z4153 u117 117),Z399,Z399⟩,(R (R Z1181 u95 95) u119 119),(R u108 (R u107 Z2255 107) 108),Z3644⟩,⟨(R u108 Z595 108),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u32 Z793 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2898,Z3954⟩⟩,⟨⟨⟨Z281,(R (R Z4060 u93 93) u117 117),Z281,Z281⟩,Z1021,Z2025,Z3489⟩,⟨(R u65 Z437 65),Z1215,Z2294,Z3735⟩,⟨Z633,Z1423,(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R Z826 u96 96),(R u34 Z1802 34),Z2965,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4002,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z910 82),Z1882,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z322,Z4110,Z322,Z322⟩,(R u18 Z1089 18),Z2056,Z3559⟩,⟨Z513,(R u18 Z1290 18),(R u126 Z2374 126),Z3791⟩,⟨Z726,(R u32 Z1503 32),Z2697,Z3919⟩⟩,⟨⟨⟨Z159,(R Z4024 u109 109),Z159,Z159⟩,Z950,(R u98 Z1944 98),Z3321⟩,⟨⟨Z345,(R Z4138 u121 121),Z345,Z345⟩,Z1141,(R u108 (R u98 Z2145 98) 108),Z3615⟩,⟨(R u107 Z548 107),Z1337,(R u108 Z2472 108),Z3823⟩,⟨(R u32 Z780 32),(R u32 (R Z1631 u31 31) 32),(R u126 Z2799 126),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4044,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z982 18),(R (R Z2008 u111 111) u119 119),Z3432⟩,⟨⟨Z403,(R Z4158 u117 117),Z403,Z403⟩,(R u32 Z1190 32),(R u108 (R u107 Z2259 107) 108),Z3683⟩,⟨(R u108 Z611 108),(R u32 Z1395 32),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u32 Z797 32),(R Z1768 u43 43),(R (R Z2907 u119 119) u128 128),(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z289,Z4079,Z289,Z289⟩,Z1032,Z2031,Z3496⟩,⟨(R u65 Z446 65),(R Z1229 u96 96),(R Z2302 u61 61),Z3745⟩,⟨Z640,Z1430,Z2654,Z3899⟩,⟨Z830,(R u108 (R u98 Z1827 98) 108),(R Z2991 u62 62),(R Z3978 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3984,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 (R u65 Z859 65) 82),(R u108 (R u98 Z1839 98) 108),Z3086⟩,⟨⟨Z300,Z4091,Z300,Z300⟩,Z1044,Z2042,Z3524⟩,⟨Z455,Z1239,Z2336,Z3761⟩,⟨(R (R Z669 u93 93) u109 109),Z1453,Z2670,Z3906⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4008 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,Z922,(R u34 Z1910 34),(R u63 Z3235 63)⟩,⟨⟨Z331,(R Z4126 u109 109),Z331,Z331⟩,(R u82 Z1109 82),Z2070,Z3579⟩,⟨Z524,(R u18 Z1305 18),(R u63 Z2392 63),Z3800⟩,⟨Z751,(R u126 Z1546 126),(R (R Z2722 u55 55) u61 61),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4029 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z962,Z1959,Z3333⟩,⟨⟨Z352,(R Z4144 u117 117),Z352,Z352⟩,Z1156,(R u108 (R u107 Z2200 107) 108),Z3620⟩,⟨(R u107 Z556 107),(R (R Z1363 u31 31) u59 59),Z2511,Z3832⟩,⟨(R u32 Z785 32),(R u34 (R Z1729 u2 2) 34),Z2875,Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4051 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z999 82),Z2014,Z3460⟩,⟨⟨(R u1 Z417 1),(R Z4165 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1199 32),(R u108 Z2267 108),Z3690⟩,⟨Z622,Z1404,(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨Z810,(R u107 Z1780 107),Z2920,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),Z1860,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z309,Z4099,Z309,Z309⟩,(R (R Z1074 u93 93) u117 117),Z2046,Z3539⟩,⟨Z492,Z1251,(R Z2354 u62 62),Z3765⟩,⟨Z718,(R (R Z1469 u31 31) u61 61),Z2679,Z3911⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4012 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,Z935,(R u34 Z1922 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z335,(R (R Z4130 u109 109) u121 121),Z335,Z335⟩,(R u82 Z1120 82),(R u107 Z2094 107),Z3593⟩,⟨Z541,(R u82 Z1322 82),Z2435,Z3806⟩,⟨(R Z772 u111 111),(R u32 Z1619 32),Z2756,Z3931⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4034 u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,Z967,(R Z1982 u55 55),Z3341⟩,⟨⟨Z382,(R Z4148 u121 121),Z382,Z382⟩,(R (R Z1177 u95 95) u119 119),(R u108 (R u107 Z2252 107) 108),Z3637⟩,⟨Z565,Z1375,Z2541,Z3845⟩,⟨(R u32 Z789 32),(R u98 Z1739 98),(R Z2883 u55 55),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z275,(R Z4057 u93 93),Z275,Z275⟩,(R u82 Z1009 82),Z2019,Z3465⟩,⟨(R u1 Z424 1),Z1211,Z2281,Z3704⟩,⟨Z630,(R u32 Z1412 32),Z2630,Z3884⟩,⟨Z818,(R Z1795 u97 97),(R (R Z2934 u59 59) u61 61),(R Z3971 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3998 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z906 82),Z1872,(R u108 Z3117 108)⟩,⟨⟨Z317,Z4107,Z317,Z317⟩,(R u18 Z1081 18),Z2053,Z3546⟩,⟨(R Z509 u66 66),Z1264,(R u126 Z2369 126),Z3786⟩,⟨Z722,Z1500,Z2690,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4018 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,Z940,(R u98 Z1938 98),Z3317⟩,⟨⟨Z342,Z4135,Z342,Z342⟩,Z1130,(R u34 Z2125 34),Z3602⟩,⟨(R u107 Z545 107),(R u82 Z1329 82),(R Z2458 u44 44),Z3813⟩,⟨(R (R Z776 u95 95) u111 111),(R u32 (R Z1628 u31 31) 32),(R u126 Z2793 126),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4041,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z972 18),Z1991,Z3422⟩,⟨⟨Z400,Z4154,Z400,Z400⟩,Z1182,(R u108 (R u107 Z2256 107) 108),Z3661⟩,⟨(R u108 Z600 108),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u32 Z794 32),Z1746,Z2901,Z3955⟩⟩,⟨⟨⟨Z282,(R Z4061 u93 93),Z282,Z282⟩,Z1023,Z2026,Z3491⟩,⟨(R u65 Z440 65),Z1218,(R Z2297 u61 61),Z3737⟩,⟨Z634,Z1424,Z2647,Z3896⟩,⟨(R Z827 u96 96),(R u34 Z1811 34),Z2968,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z912 82),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z323,(R Z4111 u121 121),Z323,Z323⟩,(R u18 Z1094 18),Z2057,Z3572⟩,⟨Z515,(R u18 Z1293 18),(R u126 Z2375 126),Z3792⟩,⟨Z735,(R u32 Z1512 32),Z2699,Z3920⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,Z951,(R u98 Z1948 98),Z3323⟩,⟨⟨Z346,Z4139,Z346,Z346⟩,(R (R Z1151 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3616⟩,⟨Z550,Z1341,(R u108 Z2479 108),Z3826⟩,⟨Z781,(R u34 (R u1 Z1663 1) 34),(R Z2802 u117 117),Z3940⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4045 u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3434⟩,⟨⟨Z404,(R (R Z4159 u117 117) u121 121),Z404,Z404⟩,(R u32 Z1191 32),(R u108 Z2261 108),Z3684⟩,⟨Z612,(R u32 Z1399 32),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨Z804,(R Z1770 u43 43),(R Z2908 u119 119),Z3959⟩⟩,⟨⟨⟨Z293,(R Z4083 u109 109),Z293,Z293⟩,Z1037,Z2034,Z3498⟩,⟨(R u65 Z447 65),(R Z1230 u96 96),Z2329,Z3746⟩,⟨Z645,Z1436,Z2655,Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R u126 Z3003 126),Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
