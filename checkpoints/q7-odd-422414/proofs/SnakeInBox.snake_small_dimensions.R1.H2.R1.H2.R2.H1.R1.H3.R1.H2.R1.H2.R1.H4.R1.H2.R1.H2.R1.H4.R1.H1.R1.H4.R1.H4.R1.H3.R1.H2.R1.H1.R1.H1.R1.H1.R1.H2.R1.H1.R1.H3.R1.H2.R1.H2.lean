import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2087616 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953460881) (lf 66526426882073) (lf 10201374744)) (node (lf 927837190347636870) (lf 549471593488007194) (lf 133606435250403) (lf 123157516910646)) (node (lf 2080595979) (lf 118210990497927) (lf 15839592656) (lf 128658296356966)) (node (lf 11745419399) (lf 53331750363153) (lf 3277077) (lf 11745419399))) (node (node (lf 13355786375) (lf 133053122240658) (lf 123709622395033) (lf 128653330300956)) (node (lf 10403111059) (lf 106115557187741) (lf 128108608413863) (lf 136351925076026)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 134156727894226) (lf 6936696433977169445004)) (node (lf 1908921) (lf 1728595) (lf 3260741) (lf 1908921))) (node (node (lf 9597722763) (lf 101717107957911) (lf 6510321693) (lf 16241279006)) (node (lf 30238650327059) (lf 106115490054304) (lf 1908937) (lf 15033983072)) (node (lf 53330676293663) (lf 6241787981) (lf 66527433523256) (lf 53330676293663)) (node (lf 4094009387) (lf 7852433429) (lf 3342709) (lf 4094009387))) (node (node (lf 25840603766799) (lf 106115288719513) (lf 1843297) (lf 11677491246)) (node (lf 3246879176145877778452) (lf 11953940565911115726914) (lf 129207784521898) (lf 133054732320846)) (node (lf 123705863905425) (lf 495439944778039310) (lf 16443613373) (lf 123705863905425)) (node (lf 97318524510351) (lf 14564384979) (lf 126453501706256) (lf 97318524510351)))) (node (node (node (lf 1138823) (lf 1466419) (lf 123709622509781) (lf 136349643374616)) (node (lf 114909770817679) (lf 102816351084699) (lf 827491) (lf 133053121708086)) (node (lf 85772310036618) (lf 7896134315035445444742) (lf 129757943038128) (lf 136355146301546)) (node (lf 15503515783) (lf 14027448521) (lf 3227941) (lf 15503515783))) (node (node (lf 11208417415) (lf 7852171315) (lf 8265118743802991411352) (lf 11677319198)) (node (lf 14161240211) (lf 105565801365660) (lf 1044962122311188646) (lf 117660629778496)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 2007157) (lf 8117414155484147122316)) (node (lf 32438747504683) (lf 133605092925651) (lf 3211591) (lf 32438747504683))) (node (node (lf 11476787339) (lf 101167352037526) (lf 15101305045) (lf 12482723875)) (node (lf 47832447049751) (lf 581699) (lf 4501501009324950700106) (lf 15436636262)) (node (lf 53328528777233) (lf 15906480331) (lf 136905574121688) (lf 53328528777233)) (node (lf 61026184060971) (lf 14832836821) (lf 83572547584016) (lf 61026184060971))) (node (node (lf 25840603750407) (lf 136901614297241) (lf 53332488618016) (lf 123156980039726)) (node (lf 119307817394327) (lf 1679561) (lf 15906726093) (lf 126458199326806)) (node (lf 1008911880453062808) (lf 14027448519) (lf 16376365244) (lf 1008911880453062808)) (node (lf 96768768688270) (lf 14564384919) (lf 85772107743256) (lf 96768768688270)))) (node (node (node (lf 1597579) (lf 92487031301390908245950482) (lf 136904298930391) (lf 102265050841116)) (node (lf 7674638256168252850316) (lf 102816283967642) (lf 61029942616135) (lf 13087752250)) (node (lf 1286173) (lf 5436416071) (lf 549502933931933778) (lf 1286173)) (node (lf 127005875298439) (lf 15101206733) (lf 3244331) (lf 127005875298439))) (node (node (lf 40133852274697) (lf 4094074901) (lf 67076383981642) (lf 548894)) (node (lf 86321931657363) (lf 35738154893344) (lf 1621353597059760200) (lf 128655746220096)) (node (lf 18144022470673) (lf 7181295691) (lf 136905641320661) (lf 18144022470673)) (node (lf 102816082649227) (lf 1744981) (lf 3211601) (lf 102816082649227))) (node (node (lf 13624500363) (lf 35737953558553) (lf 15101304989) (lf 14362001443)) (node (lf 118207768879239) (lf 1630403) (lf 130307900334283) (lf 16241942642)) (node (lf 53330676293649) (lf 14832738445) (lf 1121530463204868280) (lf 53330676293649)) (node (lf 61026049810447) (lf 14832803989) (lf 100065222246416) (lf 61026049810447))) (node (node (lf 96216999387271) (lf 16711622809) (lf 15101304993) (lf 133052584837166)) (node (lf 7969822190145161576596) (lf 1630279) (lf 7449960495) (lf 15033213024)) (node (lf 352291) (lf 13893197967) (lf 3162371) (lf 352291)) (node (lf 35737416622125) (lf 972895731106496662) (lf 100065759117336) (lf 35737416622125)))) (node (node (node (lf 4764803079) (lf 133602945163411) (lf 136904298930389) (lf 113260167282716)) (node (lf 5570453523) (lf 35738222026781) (lf 495453140528414758) (lf 12483076154)) (node (lf 86322065875085) (lf 7047028745) (lf 134706483716307) (lf 86322065875085)) (node (lf 1908903) (lf 123709085524113) (lf 3277117) (lf 1908903))) (node (node (lf 110511187435657) (lf 30790016974886) (lf 67075712827418) (lf 15033171998)) (node (lf 1237015) (lf 106115557171361) (lf 136904835915977) (lf 13826023502)) (node (lf 35736342749209) (lf 129206375243915) (lf 2039929) (lf 35736342749209)) (node (lf 102266259726474) (lf 5704933397) (lf 3211625) (lf 102266259726474))) (node (node (lf 112710479126669) (lf 66524816023605) (lf 1843415) (lf 16643981347)) (node (lf 819738705199775878) (lf 598083) (lf 129758144512202) (lf 123159127523406)) (node (lf 106113677893777) (lf 61028331806795) (lf 1007723) (lf 106113677893777)) (node (lf 495422350444281870) (lf 48384350765126) (lf 13087408144) (lf 495422350444281870))) (node (node (lf 113811198697607) (lf 67624059232307) (lf 1013430876934635680) (lf 12214362166)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 15906709713) (lf 136354475212896)) (node (lf 1368103) (lf 53331750412365) (lf 3293443) (lf 1368103)) (node (lf 1450159) (lf 53332287348809) (lf 13087473688) (lf 1450159))))) (node (node (node (node (lf 548871) (lf 1581233) (lf 66526963769429) (lf 126454038577176)) (node (lf 1187857) (lf 103916399648939) (lf 128658297348290) (lf 12214640694)) (node (lf 3959676955) (lf 127008023109831) (lf 15839592624) (lf 133056342933606)) (node (lf 15503581351) (lf 12396576851988690042896) (lf 3293461) (lf 15503581351))) (node (node (lf 10134610055) (lf 133053390676114) (lf 136904298930329) (lf 133051376877596)) (node (lf 12013723795) (lf 12953559227) (lf 127008828350631) (lf 12885450816)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 134156727894194) (lf 8117288054694580748428)) (node (lf 1908873) (lf 5839167571) (lf 3293509) (lf 1908873))) (node (node (lf 10403029131) (lf 100617327796375) (lf 6241755165) (lf 16643981342)) (node (lf 47830836371475) (lf 106115489988768) (lf 16712016073) (lf 827459)) (node (lf 35736342732825) (lf 6241755149) (lf 136905641238745) (lf 35736342732825)) (node (lf 4094042157) (lf 14564368595) (lf 3252619) (lf 4094042157))) (node (node (lf 43432789811215) (lf 136902151184567) (lf 53332555800609) (lf 13087653934)) (node (lf 3246879176145877778440) (lf 1646787) (lf 1941613) (lf 136353267253326)) (node (lf 123708011454617) (lf 495439394686681102) (lf 15906611389) (lf 123708011454617)) (node (lf 97318524477583) (lf 119311441748167) (lf 128652524994576) (lf 97318524477583)))) (node (node (node (lf 1204359) (lf 32439284441139) (lf 136903762043093) (lf 10469228572)) (node (lf 6493974569610265067656) (lf 103366643826858) (lf 860261) (lf 136351656640566)) (node (lf 102265051635858) (lf 8486430125394151096454) (lf 1990771) (lf 136355683172466)) (node (lf 100617059360903) (lf 114912858284177) (lf 3260709) (lf 100617059360903))) (node (node (lf 13355901063) (lf 4094107701) (lf 9150593986187708924056) (lf 12214255646)) (node (lf 14161436819) (lf 1581121) (lf 127558852591782) (lf 123158187999296)) (node (lf 8117414157133615890572) (lf 8560262142083443769480) (lf 13724904574675183108148) (lf 8117414157133615890572)) (node (lf 32438747488267) (lf 133605092909203) (lf 3227975) (lf 32438747488267))) (node (node (lf 13624270987) (lf 100617260679318) (lf 123709890928797) (lf 12885426211)) (node (lf 100615582834835) (lf 614467) (lf 4501501009324950700074) (lf 15704342595)) (node (lf 53330676293661) (lf 14832771277) (lf 136905574121656) (lf 53330676293661)) (node (lf 61026184060967) (lf 16443449557) (lf 85771570872336) (lf 61026184060967))) (node (node (lf 43433863667727) (lf 12953526425) (lf 53332220182560) (lf 11677769774)) (node (lf 119309428072601) (lf 1745097) (lf 1941709) (lf 128657222615126)) (node (lf 1008911880453062800) (lf 114912858267791) (lf 15839494332) (lf 1008911880453062800)) (node (lf 96768768655502) (lf 14430134471) (lf 10200793112) (lf 96768768655502)))) (node (node (node (lf 1597587) (lf 92487031319405306755432466) (lf 136903762043081) (lf 105563585773596)) (node (lf 7674638256168252850312) (lf 1548349) (lf 57731273252903) (lf 113262180548666)) (node (lf 3394471143134332141588) (lf 7047094345) (lf 549502933931933746) (lf 3394471143134332141588)) (node (lf 1450151) (lf 123709085556881) (lf 3162419) (lf 1450151))) (node (node (lf 84122371432583) (lf 7852236853) (lf 50583038410778) (lf 1597470)) (node (lf 117108525703317) (lf 35738154827808) (lf 16712016103) (lf 133053792796736)) (node (lf 35736342749213) (lf 5302214667) (lf 16443662549) (lf 35736342749213)) (node (lf 129205167055019) (lf 5973385299) (lf 3318163) (lf 129205167055019))) (node (node (lf 1155085) (lf 66524816023607) (lf 14832803997) (lf 15033172003)) (node (lf 118209782161559) (lf 1663171) (lf 130307900334251) (lf 16643981379)) (node (lf 88521223381137) (lf 15906480269) (lf 8255332459) (lf 88521223381137)) (node (lf 61026049777679) (lf 16443416725) (lf 102264245534736) (lf 61026049777679))) (node (node (lf 113809185431687) (lf 1116998273120780440) (lf 15101272273) (lf 136351119769646)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 7449927759) (lf 126458870415456)) (node (lf 417827) (lf 13893165199) (lf 3187075) (lf 417827)) (node (lf 35737416622097) (lf 1777753) (lf 102264782405656) (lf 35737416622097)))) (node (node (node (lf 4764917767) (lf 133603213598867) (lf 123709622493337) (lf 117658213859356)) (node (lf 10134659219) (lf 35738221977629) (lf 495452590436827174) (lf 126456320278586)) (node (lf 103914386186381) (lf 14027399367) (lf 134706483716275) (lf 103914386186381)) (node (lf 1515697) (lf 14027399313) (lf 3350935) (lf 1515697))) (node (node (lf 13490069641) (lf 30790016974870) (lf 1810525) (lf 827422)) (node (lf 30238650343447) (lf 106115557105825) (lf 16712016103) (lf 14362001475)) (node (lf 53328528793625) (lf 129206509461643) (lf 66528238960728) (lf 53328528793625)) (node (lf 128654538793098) (lf 7852466261) (lf 3309929) (lf 128654538793098))) (node (node (lf 112159850864778) (lf 66524816023577) (lf 1843407) (lf 100067235512366)) (node (lf 963853893275631750) (lf 630851) (lf 129758144512170) (lf 13825253454)) (node (lf 123705863938193) (lf 61028197556295) (lf 8255266875) (lf 123705863938193)) (node (lf 495422350444249102) (lf 48384350765078) (lf 113259361976336) (lf 495422350444249102))) (node (node (lf 927820697673220230) (lf 549472143847866410) (lf 1859683) (lf 13087719478)) (node (lf 32437673631771) (lf 127007486189767) (lf 15906709681) (lf 15704342629)) (node (lf 30239724199943) (lf 53331750412361) (lf 3326211) (lf 30239724199943)) (node (lf 106114751783057) (lf 66526963769431) (lf 113259898847256) (lf 106114751783057))))) (node (node (node (node (lf 548875) (lf 1450129) (lf 66526963769417) (lf 128653061865496)) (node (lf 2951695242168969052172) (lf 103916399648923) (lf 133056343859394) (lf 126456051843126)) (node (lf 102814874558611) (lf 127007486173319) (lf 15839396016) (lf 136354877866086)) (node (lf 12282290311) (lf 14027448525) (lf 3178789) (lf 12282290311))) (node (node (lf 11208351879) (lf 4094074931) (lf 136903761928345) (lf 136349911810076)) (node (lf 14161207443) (lf 12685107357) (lf 127558852821190) (lf 13087801408)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 134156727763122) (lf 8117414157133615939732)) (node (lf 1044936280432230536) (lf 7718232147) (lf 3342661) (lf 1044936280432230536))) (node (node (lf 13624254603) (lf 101167352135846) (lf 53332555767837) (lf 11677319203)) (node (lf 30238650327047) (lf 106115221553312) (lf 1925227) (lf 1597541)) (node (lf 53328528777241) (lf 14027432139) (lf 136905641238713) (lf 53328528777241)) (node (lf 4094009357) (lf 14832804051) (lf 3187075) (lf 4094009357))) (node (node (lf 43433863553039) (lf 12416639129) (lf 53332488683600) (lf 113261375242286)) (node (lf 119307280507029) (lf 1679555) (lf 1941739) (lf 123159664394326)) (node (lf 123708011454609) (lf 14027448523) (lf 16376496348) (lf 123708011454609)) (node (lf 96218744414351) (lf 119311441748119) (lf 133050571571216) (lf 96218744414351)))) (node (node (node (lf 1597575) (lf 32439284424723) (lf 119311441764505) (lf 95667980976156)) (node (lf 7674566190327676371080) (lf 103366643826842) (lf 958565) (lf 105565599039546)) (node (lf 102265051635850) (lf 8486466154191170060422) (lf 67627817787443) (lf 102265051635850)) (node (lf 127005875364007) (lf 15101206735) (lf 3309861) (lf 127005875364007))) (node (node (lf 13356032135) (lf 3825639445) (lf 8255152211) (lf 12482723870)) (node (lf 7748434236364146507923) (lf 35738222010417) (lf 127008761233574) (lf 12885729344)) (node (lf 1318945) (lf 1663051) (lf 13724918087123332661300) (lf 1318945)) (node (lf 58827831894059) (lf 963886882651390098) (lf 3293511) (lf 58827831894059))) (node (node (lf 11476885643) (lf 1515577) (lf 15101305037) (lf 548899)) (node (lf 118207768879251) (lf 680003) (lf 4501501009324950503466) (lf 15705071722)) (node (lf 53328528744465) (lf 15906513101) (lf 136905573990584) (lf 53328528744465)) (node (lf 61026184060943) (lf 14564368533) (lf 9663922192) (lf 61026184060943))) (node (node (lf 96216999387275) (lf 16711688377) (lf 15101305049) (lf 126455514972206)) (node (lf 6789122479188201341064) (lf 1745101) (lf 7449960551) (lf 133055269191766)) (node (lf 1008911880453030032) (lf 14027448463) (lf 1007727) (lf 1008911880453030032)) (node (lf 96218677297294) (lf 14430134423) (lf 10200834072) (lf 96218677297294)))) (node (node (node (lf 106662426919046) (lf 102816619585683) (lf 119311441666201) (lf 10469531676)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 61029808136231) (lf 117660227125306)) (node (lf 3394471143134332141580) (lf 7047159881) (lf 549502933931802674) (lf 3394471143134332141580)) (node (lf 1515687) (lf 14027432081) (lf 3277107) (lf 1515687))) (node (node (lf 10268778631) (lf 1499191) (lf 67076383981594) (lf 13825064990)) (node (lf 116558434312338) (lf 35737886392352) (lf 15638257865) (lf 136352327729216)) (node (lf 53328528793629) (lf 99740291179273090748661770) (lf 16712114389) (lf 53328528793629)) (node (lf 129204361715851) (lf 6241820755) (lf 3162467) (lf 129204361715851))) (node (node (lf 86321394720907) (lf 66524279136281) (lf 14832738461) (lf 15704342563)) (node (lf 118209782145171) (lf 1728707) (lf 130307900137643) (lf 16644595832)) (node (lf 106113677893785) (lf 8707854109071898132620) (lf 1007731) (lf 106113677893785)) (node (lf 216198623455920142) (lf 9003002018649834406036) (lf 105562780467216) (lf 216198623455920142))) (node (node (lf 113811198713999) (lf 1531963) (lf 15101206689) (lf 102266795671606)) (node (lf 7969822190145161576584) (lf 56630687948871) (lf 7449927727) (lf 128657893703776)) (node (lf 811043) (lf 936862535504150670) (lf 3227907) (lf 811043)) (node (lf 12953460911) (lf 53332287348821) (lf 105563317338136) (lf 12953460911)))) (node (node (node (lf 10134560903) (lf 102266796662930) (lf 136903762026649) (lf 123155772080156)) (node (lf 10403094675) (lf 35738221912093) (lf 128108608643271) (lf 128655343566906)) (node (lf 121508719763613) (lf 14564270279) (lf 134706483585203) (lf 121508719763613)) (node (lf 1450121) (lf 15101206673) (lf 3178821) (lf 1450121))) (node (node (lf 13490135177) (lf 30790016876566) (lf 6510321749) (lf 15435874334)) (node (lf 47830836387863) (lf 106115288670369) (lf 16712016073) (lf 14362894422)) (node (lf 35736342749201) (lf 927853687049044106) (lf 66528238960696) (lf 35736342749201)) (node (lf 128655344099466) (lf 5973385237) (lf 3285391) (lf 128655344099466))) (node (node (lf 112160656171146) (lf 11511308765289750364184) (lf 1761487) (lf 102266258800686)) (node (lf 963870385950048390) (lf 696393) (lf 129758144315562) (lf 126457662455886)) (node (lf 123708011454621) (lf 495439944778072134) (lf 1007675) (lf 123708011454621)) (node (lf 495421800352890894) (lf 48384350666774) (lf 117657408552976) (lf 495421800352890894))) (node (node (lf 927837190414786698) (lf 549472143847866394) (lf 63229100089443) (lf 113261912113206)) (node (lf 2080612379) (lf 113812943986823) (lf 15906513073) (lf 16241279077)) (node (lf 56628540203047) (lf 53331750412305) (lf 3350935) (lf 56628540203047)) (node (lf 12953460911) (lf 53332287348761) (lf 117657945423896) (lf 12953460911))))) (node (node (node (node (lf 9518817198302440800262) (lf 12953460881) (lf 66526963769369) (lf 133051108442136)) (node (lf 2951695242168969052168) (lf 103916399583387) (lf 133056612294850) (lf 128655075131446)) (node (lf 102814874558603) (lf 127008023044231) (lf 15570960560) (lf 133056611369066)) (node (lf 15503646887) (lf 114912858316945) (lf 3195173) (lf 15503646887))) (node (node (lf 13355835527) (lf 3557187605) (lf 9150593986187843240136) (lf 286750)) (node (lf 12013756563) (lf 12953559197) (lf 127558852821158) (lf 113262583201856)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 133605831098546) (lf 8117414157133615939724)) (node (lf 1400875) (lf 5839151123) (lf 3162439) (lf 1400875))) (node (node (lf 10403045515) (lf 101167352135830) (lf 53332555702301) (lf 12214255651)) (node (lf 47830836371463) (lf 1597507) (lf 61030076604459) (lf 15435874371)) (node (lf 35736342732817) (lf 14832738507) (lf 136905641107641) (lf 35736342732817)) (node (lf 1433647) (lf 16443416787) (lf 3219847) (lf 1433647))) (node (node (lf 25840603750411) (lf 16711622839) (lf 53332488683552) (lf 117659421818926)) (node (lf 88520954929289) (lf 1745091) (lf 15906726093) (lf 14362124374)) (node (lf 1008894837687255184) (lf 114912858300559) (lf 16376496316) (lf 1008894837687255184)) (node (lf 96768768688294) (lf 14564384967) (lf 136349106503696) (lf 96768768688294)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 123709622509769) (lf 100066027552796)) (node (lf 7674638247921714299016) (lf 103366643761306) (lf 1892455) (lf 12482797626)) (node (lf 102264984453258) (lf 1646665) (lf 64329148424243) (lf 102264984453258)) (node (lf 127005338427527) (lf 14027448465) (lf 3326245) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 7852204085) (lf 8255152203) (lf 12885426206)) (node (lf 10182981059645553156114) (lf 35738154893360) (lf 1908841) (lf 126456722931776)) (node (lf 18144022470681) (lf 5302231115) (lf 16712114419) (lf 18144022470681)) (node (lf 90068884532266470469812234) (lf 1089987672217763986) (lf 3342667) (lf 90068884532266470469812234))) (node (node (lf 13624369291) (lf 35737953558581) (lf 123709890863261) (lf 13825064995)) (node (lf 100615582834823) (lf 811075) (lf 4501501008774590709802) (lf 16241279043)) (node (lf 53330676293657) (lf 15906611405) (lf 136904768684216) (lf 53330676293657)) (node (lf 61026049810471) (lf 16443482325) (lf 95667175669776) (lf 61026049810471))) (node (node (lf 113809185431691) (lf 136902151184537) (lf 15101305041) (lf 128654538260526)) (node (lf 7969714099905612644488) (lf 116561924391106) (lf 7449960527) (lf 136353804124246)) (node (lf 319523) (lf 13893198023) (lf 999534) (lf 319523)) (node (lf 1450033) (lf 14430036119) (lf 95667712540696) (lf 1450033)))) (node (node (node (lf 2617319431) (lf 133603213631667) (lf 136903762043033) (lf 13087506460)) (node (lf 3422724115) (lf 35738222026797) (lf 495453140528414790) (lf 123157785346106)) (node (lf 121506840682651) (lf 5973286921) (lf 549502383035138098) (lf 121506840682651)) (node (lf 1368201) (lf 15101206729) (lf 3211577) (lf 1368201))) (node (node (lf 10268844169) (lf 31339772796967) (lf 67076383916058) (lf 14362001438)) (node (lf 116558702747794) (lf 292766964886405152) (lf 1908967) (lf 13825065027)) (node (lf 18144022437905) (lf 129206509478091) (lf 136355885498580) (lf 18144022437905)) (node (lf 129205167022219) (lf 7852433491) (lf 3178857) (lf 129205167022219))) (node (node (lf 112710479093899) (lf 35737953542169) (lf 1008927826794610844) (lf 16241279011)) (node (lf 118209782145159) (lf 1859779) (lf 129207851638955) (lf 117661569302606)) (node (lf 123705863938201) (lf 1695823) (lf 8255332411) (lf 123705863938201)) (node (lf 495422350444281894) (lf 1761367) (lf 9664225296) (lf 495422350444281894))) (node (node (lf 113811198697611) (lf 33539064487979) (lf 123709890896033) (lf 105565330604086)) (node (lf 7969822190145161560200) (lf 47834057990151) (lf 7449731119) (lf 133055940280416)) (node (lf 1315106070263595042) (lf 1712209) (lf 3285391) (lf 1315106070263595042)) (node (lf 11879702673) (lf 66526426882133) (lf 10201096216) (lf 11879702673)))) (node (node (node (lf 11208302727) (lf 133053390700723) (lf 136904298930377) (lf 126454307012636)) (node (lf 12013707411) (lf 11658617006051033448476) (lf 128108608643239) (lf 133053390143546)) (node (lf 121508719730837) (lf 15638012103) (lf 133605898215603) (lf 121508719730837)) (node (lf 1908913) (lf 8265082710607389065360) (lf 3195205) (lf 1908913))) (node (node (lf 1138699) (lf 30239925518358) (lf 6510321741) (lf 15704342558)) (node (lf 47832447000599) (lf 106115490054320) (lf 2040041) (lf 15033172035)) (node (lf 53328528793617) (lf 5436448843) (lf 66528238829624) (lf 53328528793617)) (node (lf 1053944579064422538) (lf 6241820693) (lf 3309941) (lf 1053944579064422538))) (node (node (lf 1171471) (lf 12953526455) (lf 15034138830) (lf 105564793733166)) (node (lf 1253401) (lf 827465) (lf 1062978719843958954) (lf 128656685744206)) (node (lf 106113677861009) (lf 495439944778072078) (lf 16443613405) (lf 106113677861009)) (node (lf 97318524510375) (lf 47834259308566) (lf 123154966773776) (lf 97318524510375))) (node (node (lf 927837190414786694) (lf 549472143847800858) (lf 106993846205060452603936802) (lf 117659958689846)) (node (lf 3959660571) (lf 127008023060679) (lf 15638077617) (lf 16643981413)) (node (lf 12282355879) (lf 53331750395921) (lf 3178773) (lf 12282355879)) (node (lf 11879702673) (lf 66526426882121) (lf 123155503644696) (lf 11879702673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x762386c32305dd 0x7cc15a470f80c2 0x1c4e0be849a8e23 0x129238ac3230855) (w 0x105417747178902 0x1c660a0846a882b 0x91a38dc55d0add 0x1c7e125871d832a)) (q (w 0x8e2390c2190029 0xb5c26c472384a6 0x11aa393c2d30e4b 0xe2c177472982a2) (w 0x6cc0f6472b870e 0x1cbe1bb846a8e5b 0xa2a398c51909b1 0x32c1234733842e))) (q (q (w 0x1cde05c82468e6b 0x177a39cc1ad03b1 0x5239dc141027a 0x17142c9473d8436) (w 0x1cfe1c282ee8b27 0x1d060f4804b09b9 0x140a3a1c4e50a01 0x63425347458966)) (q (w 0x19dc35784b30e8f 0x105c2a747498cbe 0x1d3629785248e97 0xb123a7c4e509b1) (w 0xa94346475183fa 0x12f42a44753854e 0x1d5e35e80148eab 0x1a5a3acc2030589)))) (q (q (q (w 0x1a9400a475b854a 0x1d7e36080148ebb 0x16923b0c6910029 0x1d8e2c782e10afa) (w 0x1d96226844905dd 0x42a20ac40d0829 0x52085c10d001e 0x94c377410d8cf6)) (q (w 0x92a3b3c6a90cfe 0xfec3454769831a 0x1be23b5c6810cfe 0x1db634086ab04a6) (w 0x5dc2cb85c70b0d 0x84c2bb85948b2f 0x167417045778b16 0x5dc2be858e8edf))) (q (q (w 0x6c403b81ec8afb 0x1dc602381ec8b1f 0x153a3b9c52f0a99 0xa8c14647758332) (w 0xa34026828a8eef 0x19a40d8875e8ef3 0x1df60d981e68ef7 0xafa3bfc1b309b9)) (q (w 0x14bc291478183fa 0x1e1624084da8f07 0x15223c3c3970ec9 0x12cc37447898a5e) (w 0x1e3627585048f17 0x60c3c7c4b70955 0xf4408f80b68f23 0x15642ae869c823f))))) (q (q (q (q (w 0x1e4e0c684aa87a3 0x1e5631e84f30c69 0x18fa3cbc3a50e05 0x187a3ccc63509de) (w 0x1a7a3cdc69b0532 0x523cec6230532 0x163e319862d0b1e 0x1e7e32f84f70d4d)) (q (w 0x1e8616882d70959 0xa3a12ec59704b9 0x1ba22cbc1b10ee2 0x523b8c6d709e6) (w 0x11f431f47a38d72 0x3f430e47a58c82 0x1ea60cc85068f4f 0x91a3d5c1f503d5))) (q (q (w 0x141a3d6c0cb042a 0x19ca3d7c323064e 0x1bd23d8c66707f6 0x8f23d9c66909e2) (w 0x100429f47b5817e 0x1ee6107827c8f6f 0x7723ddc4070a7d 0x6ec14847bd834e)) (q (w 0x1f062e285708f7f 0x1f0e0bb80070b0a 0x8f23e2c4af0a79 0x7cc0ec47c78176) (w 0x15cc2b880068f93 0x15ce104823e8ae3 0x8f23ddc2550f75 0x7bc15947cb84aa)))) (q (q (q (w 0x1f3e14982b08f9b 0xad23e8c1790479 0x94c30447d383de 0x94c32f47d584a2) (w 0x95429f47d78cb6 0x1f6e1c482ee8fb3 0x7723eec20f0501 0x13c27047df82fa)) (q (w 0x12c27047e1809a 0x94c15a47e38092 0x1f9e27284da8fcb 0x115a3f4c2990561) (w 0x83c11c47eb879e 0x14a414985688fdb 0x1fc627285648fdf 0x1b523f9c2530c5d))) (q (q (w 0x145a3fac6a504a6 0xf2c29b47f7841e 0x1fee0be81da8ff3 0x9543fec0bb0475) (w 0x2006107823a8fff 0x10ec401c5290ad1 0x201e0c981e8900b 0x17fa404c5290acd)) (q (w 0x97c15f480b8f96 0x203e149827e901b 0x1402194c3290349 0x82411c4811896a) (w 0x205614982b29027 0x14fa40bc3cf0ad5 0x12bc2a048198a52 0x207615185689037)))))) (q (q (q (q (q (w 0x207e190831f0349 0x1412410c2550d69 0xbba411c501033e 0xc741774825883e) (w 0x20a6104824a904f 0x1262415c3c505dd 0x1452416c4af02fa 0x93411d482f841e)) (q (w 0x132623d84c89063 0x1672419c5f90029 0x167617080070f82 0x82e105820d0f85) (w 0x836161819b0581 0x92a3e0c39705dd 0x85c14847c3842e 0x1d8e3b18176906b))) (q (q (w 0x159241bc2930ad5 0x14bc2b248398796 0x20f607f861a9077 0xc2201dc03b05dd) (w 0xddc1af483f863a 0x210e1e785209083 0x1522422c3fd08cd 0x1532423c4c30826)) (q (w 0x1742424c5490342 0x5da425c65b00c2 0x8a428685778aee 0x213e21d8466909b) (w 0x1672428c2170a4d 0x12aa429c32f0666 0x148242ac3250636 0x3ec13f48578902)))) (q (q (q (w 0x216e28e853690b3 0x141a42ec2030a05 0x554160485f8966 0x218e081843690c3) (w 0x16761d383a30b39 0x1086210841b05dd 0x15040f784af0a0d 0x2092432c25b056a)) (q (w 0xe443e048258832 0xcc407e84368f83 0xdf423548678ab2 0x2f41fe83dc90d3) (w 0x201e40381ec90d7 0x15ba436c3fb07b1 0x166c2d7486f89ee 0xcd600383350af6))) (q (q (w 0x141a2bdc2170a45 0x16be253859b8326 0x21c625281990959 0x81c16248738902) (w 0x21de05f83dc90eb 0x18c43cc37d06bd 0x21f61bb850690f7 0x11aa43fc0c907b9)) (q (w 0x102c42448818276 0x110423348838a62 0x221e230845e910b 0x129a444c1b71069) (w 0x22360c3888b896e 0xdec235488f8902 0x224e20384669123 0x148244ac4af092d))))) (q (q (q (q (w 0xbd41ee48978a66 0x226e13588749133 0x5042f785cf0cbe 0x2276096813b027e) (w 0x227e33684f30add 0x228622082a50c19 0x922451c24d0561 0x229e0c288a584ca)) (q (w 0x1f0a454c2a110c1 0x169417048ab830a 0x22b607885ee8b4b 0x17ba457c2a710c1) (w 0x53c15848b181a6 0x22d61bb84689167 0x11aa45bc4f90a91 0x12fc2a548b9827e))) (q (q (w 0x22f60db873c9177 0x18a245fc26b0589 0x53c23348c181fa 0x2316134854c9187) (w 0xafa3ecc4010fb1 0xc341ba48c78406 0xfcc233430d88ba 0x232e05e83dc9193)) (q (w 0x10d2466c4e705dd 0xbd41ec48cf8206 0x234e196843091a3 0x4b40a082c30cbd) (w 0x168c2d985be91ab 0x92246bc2e10a56 0x1ec423348d98336 0x129c0ca854e91b7)))) (q (q (q (w 0x61c25348dd8976 0x129c016830891bf 0xc1425648e1894a 0x1522472c18911c7) (w 0x53c23548e78966 0x18340a2846691d3 0x23ae41d843b08aa 0xb82476c2690491)) (q (w 0x50c15845a38b46 0x23c609d846691df 0xd7a479c3911045 0x23de2b788f5885e) (w 0x4fc03188f988d2 0x19a42e784f30c52 0xe143e083950cca 0x19b4272882306ee))) (q (q (w 0xd8247dc66305de 0xacc32f406380c6 0x197c10385ce91fb 0x197a47fc141027e) (w 0x32411d4901856a 0x218e2ae88629207 0x10da482c8b50a09 0x2122483c55d01fe)) (q (w 0x14c4272883b0792 0x2cc1ea453191f6 0x1364028833c87ab 0x96c458490989b6) (w 0x15923ebc65f0fae 0x242e29988b18892 0x1194486c43b0ac9 0x1ec4487c82306ee))))))) (q (q (q (q (q (q (w 0x23ec29888b10cd2 0x14c647d853309ca 0x22742b2843b08d1 0x22c6314882306ee) (w 0x22c2488c293057d 0x14c422c86690a66 0xa32298c4e511f6 0x1d942b248b18542)) (q (w 0x244e14181b891f7 0xbb402886630679 0x245e1b78870922b 0x120426c8785122a) (w 0x15aa48ac53109ca 0x1e1429380511226 0x198c48a82ef068e 0x14c4272848109b2))) (q (q (w 0x244e25985008a63 0x10d248ac25b0561 0x94415a491981fa 0x91c01482449237) (w 0xbbc1e388fa923b 0x23ee29884e50cc6 0x2da242c2d70909 0xb541d6491f813e)) (q (w 0xc261688308875b 0xcf21d7c2d5075d 0xb44185433d85a6 0x20fe168883e8617) (w 0x14aa258c48b0961 0x5c40d7452b891a 0x14b6246852c835f 0x842109c1730425)))) (q (q (q (w 0xb2417c421182e6 0x5d60ba847e85f3 0x1e1a23fc0cf114d 0x123442647878c66) (w 0xcd61658334909b 0x1672429c2cb10a5 0x15e4003459d859a 0x1e2ba80068af3)) (q (w 0x5da2bac58502ed 0x16240bb45858b0e 0x16262c581768b0f 0xb820bbc58d02ed) (w 0x1684170458b8b3e 0x16362e285b485c3 0x16122cfc5c50b4d 0x171c2c545858b8e))) (q (q (w 0x16862e185aa8b17 0x161a003c5c3000d 0x16f42c445878b86 0xb862de82e08b13) (w 0x16b22c1c5b30b05 0x16cc2bc45a78b66 0x168e2d985a28af3 0x5d624482cf02e9)) (q (w 0x216a244c2d70905 0xb5c00a45ab878e 0x16ce16380148b5b 0x522dac6330029) (w 0x1b4400a45bd8d92 0x171630b80148b87 0x522e3c6d50029 0x176400a485b8d9a))))) (q (q (q (q (w 0x21360b9884c8bb3 0x23ca434c13f10d1 0x168a453c8fb09ca 0x208a1fbc3ff07ee) (w 0x872479c4d9068a 0x2ac29148fb8482 0x15ba490c521075a 0x15642b7492389da)) (q (w 0x249e1988430924b 0x6ea494c34f0a09 0x29438f492b809a 0xa340268108925b) (w 0x24c6084828c925f 0x208a499c10304f9 0xf14421493589d6 0x148c1e385269087))) (q (q (w 0x248e491866c878f 0x15ba49bc4ef1249 0x24ee337893989de 0x156422d89390cc9) (w 0xeb2453c8a70cde 0x66c2a7493d814a 0x2506259885f127f 0xaca4a1c1910491)) (q (w 0x1f4c28249458286 0x25260bc84aa928f 0x24ae146892b0515 0x252e25987cd0a0d) (w 0x24424a6c2a30ad5 0x64c1224911849a 0x254625b8500929f 0x2462460c8c1086d)))) (q (q (q (w 0x11643338629074a 0x1554225860d0876 0x229c338866305de 0x143e28784349233) (w 0x197a4a9c4590ccd 0x2f41ed49558562 0x15a24acc40112af 0x96c456495b854a)) (q (w 0x22b632f824d0fae 0x25624abc9570c51 0x24ec332495d874a 0x2586012801492bf) (w 0x15ba39bc2090e6d 0x1f3c2b449638aaa 0x242427c88e092cb 0x25a6294851092cf))) (q (q (w 0x259c2b2896b88f6 0x13bc336866f09ca 0x1554331856f09e6 0x11643328667074a) (w 0x19c448c845b08f2 0xfcc4ab4919914e 0x229c3388667074a 0x2346468866c92cf)) (q (w 0x102420d89670bdd 0x102633182ef1232 0xf7c06380c310a5 0x3f42b7843906b6) (w 0x17bc0ab86290c1a 0x1914335840107fe 0x10e41ad83d88837 0x18a430680fd0ade)))))) (q (q (q (q (q (w 0x14fa322c41b02ae 0x17ba429c2b10fde 0xe9420d864512ae 0x106e22d86650aaa) (w 0x16162c285b90961 0xbbc1d8841b12a5 0x102445386710cc6 0x154c2b743b18ce6)) (q (w 0x191612682b48837 0x10e248cc5570add 0x67c162495381f2 0x24dc33749578a9e) (w 0x25b629a884892cf 0x15bc27989410cd9 0xbbc1d8841908ea 0x19c42aa84090cc6))) (q (q (w 0xec622d8665114e 0x1fc2204c0ab1259 0x1554218492d8a6e 0x250627583b08863) (w 0x25044b7c5370ac9 0xec422688a705da 0x25c61a384d89283 0x146445081b909b5)) (q (w 0x25ce21d890d0ad6 0x14c42728519121d 0xce44b988d2921f 0xe84487890909b2) (w 0x198c4af84e50a62 0x52c23348d38ce2 0x257e1a58950921f 0x1464411834b0fe1)))) (q (q (q (w 0x10ec450856a92e7 0x198c47989089143 0x20ac3f8497589ca 0x14c44ba851912e6) (w 0x234c2ac866f09ca 0xe7a415c6710cc6 0x12dc2818501040a 0x13944b788d385da)) (q (w 0x13cc277866d0cde 0x142c332843b12c6 0x141447f862892ef 0x1394232846706ee) (w 0x25dc4b184ef0cde 0x19a441586650cd2 0xa9c45689549057 0x25bc2b583d30526))) (q (q (w 0x183421d8673121a 0x13bc33784e50882 0x142c3d8846312c6 0x114c22a82ee88c7) (w 0xa9c47fc56b115b 0x4d40a0860d0cbe 0x8142e7490d8cc6 0x11a41bb837d0a0a)) (q (w 0x1394486862892ab 0x13bc33784e512aa 0x118e332846312c6 0x25d2264c4c90a41) (w 0x14c41d482ef12e6 0x156433784e512ab 0x19c43d886630ade 0x12044ba497788c6))))) (q (q (q (q (w 0x13cc277866d0cde 0xea41ea49798cca 0x25e44bb43d58a66 0x19a441584630ce2) (w 0x20ae0c388a488c7 0x1554452c4e51275 0x20e61e4883892ef 0x20e4177895f12dd)) (q (w 0x25dc4b184f30cda 0x13224afc6630a16 0x156419885330786 0x1394275866f05de) (w 0x14c2264c66309c6 0x1564337897512e6 0x132441c82ef0ade 0x198c4af867112f2))) (q (q (w 0x258a231c4630cca 0x20e44b744c989de 0xa9c29b856692bf 0x115c31481410cbe) (w 0x139417482eb12de 0x12924b9c46108c6 0x11a24bbc2ff096a 0x11a24b9c35712e6)) (q (w 0x19bc2858973025a 0x2304306497389de 0x173c25a846302a6 0xddc1ac837d0a02) (w 0x11841ab84e512e6 0x13bc33784f30cda 0x19cc20385ef12c6 0x25ce44e86289183)))) (q (q (q (w 0x118a4bcc2070585 0xddc0968501096a 0x1394230846508ce 0x19bc279866d06ae) (w 0x118e460896309de 0x234a232c2a70cbd 0x19bc272896f05d6 0x258c27984ef0cda)) (q (w 0xd5c28584630876 0xba4484446388c2 0x234e24089769183 0x25be18f831b0a01) (w 0x25de28283250a05 0x1364484834512a1 0x15bc279866d0902 0x198c49c866f114a))) (q (q (w 0x118e231867106ae 0x1362452c2070a0d 0x8bc295497b8902 0xea4290422f8a82) (w 0x8bc29d497d8a66 0x25fe258853a845f 0xac24c0c58b0b72 0xc7c25349838282)) (q (w 0x14741464985895a 0x1cc43f849878ad2 0x14644ba473189ca 0xd1c48449758fe2) (w 0x117a4c4c48112f6 0x2636230898b86ae 0x1d0a4c7c30105dd 0xad24c8c323064e)))))))) (q (q (q (q (q (q (q (w 0xfc40f787d78fae 0x25bc4bb89730cbe 0x15ac29882a31322 0x19cc1ab84e512ea) (w 0x1564337855d0cba 0x263423185550ce2 0x1394331895492e7 0x25d628c856692ab)) (q (w 0x6dc4c9c107051d 0x19c41ab8954932b 0x118c2ac866f0aaa 0x1f5c32f4955931a) (w 0xfc40f784c110ba 0x25bc4c88977113a 0x2634314867309ca 0x118c2ac866f12aa))) (q (q (w 0x13944ba89088faf 0xbac22b82a50fae 0x19bc4b9895505d2 0x15542ac865d0ce2) (w 0x198c23084630aba 0xe84468446386ae 0x242425a84848faf 0x24ec468c4e50e86)) (q (w 0x25041748663072e 0x118c334855506ae 0x85c12249098ce2 0x19bc25a87429283) (w 0x255627984ef0cda 0x3d407b809b016d 0xe5c4aa856e92e7 0x118c3348909114e)))) (q (q (q (w 0x19bc260874292ab 0x229c1cb89550ab2 0xe5e23186691212 0xd7a231c7ef0561) (w 0x13944a349098662 0x25d62be85c092ab 0x92a4a5c8b51295 0x66c281498d8446)) (q (w 0x266627384d8932f 0x102e209840b05dd 0x23824cdc4b90949 0xbba4cec4a5063a) (w 0x1c324cfc425083a 0x1402386c3c90696 0x24fc28149a189ce 0x269627284b31347))) (q (q (w 0x2644280890d0e5d 0x24361f984e50966 0xa2c14780a70441 0x26a610a824a934f) (w 0x153a4d2c9a5072d 0x12fc4d149ab84ce 0xdc07a49a389ca 0x13cc4b18670935b)) (q (w 0x227a4d2c9a50cda 0xbb41d849af8966 0x127426c43b185d6 0x26ce05f865a9363) (w 0x19c24dac7c10e85 0x13264d2866f0992 0xe5a4d2c4b3072d 0x243631484c9121a))))) (q (q (q (q (w 0x121c4ce83e70949 0xd5c33189a5121a 0x155444f86690992 0x15544d7490d8ce2) (w 0x26824d2c671072e 0x198c41283b10f82 0x26942648397121a 0x132633885551276)) (q (w 0xc744ce83e30a61 0xf8e33187170902 0x20ea486c48111b9 0x24ee33184e51312) (w 0x250a4cec52f1091 0x85c1464943819e 0xd5c1f1889e9343 0x23ac2f7489f8992))) (q (q (w 0x198c205841709d2 0x13241cb83f30cd2 0x24ec3eb853091d7 0x199c1f98357064e) (w 0x17bc10b89b28faf 0xe842988525084a 0x15741ec865d07ba 0x19b417a889f07e6)) (q (w 0x14bc1ab87d707c6 0x23ac33384c9072e 0x66c28343e392ce 0x13241f1899c8cbb) (w 0x19742a743e3872e 0x198c3e084bd0faf 0x1324453841f0762 0xf621cbc39707c6)))) (q (q (q (w 0xcdc17743b1874a 0x145c114852c87c7 0x14d417744c98a22 0x9341378900913f) (w 0xf6400d82f884df 0x20e4213401b87b6 0x2662453c4e51322 0x59c16248eb866e)) (q (w 0x16a62c585a89203 0xa2a49dc2eb08ad 0x119c33449678546 0x1f6e1c287da9333) (w 0x13944c8883905dd 0x1fc41e28530934b 0x26bc2418842935f 0xe1445b82ef1076))) (q (q (w 0x152425e88e70cc6 0xbb421348b78a5e 0x12dc42e49af85d2 0x26de46e89229367) (w 0x4fc2e7820111a9 0x15322e7c1410cbe 0x121413788eb113e 0x141425984bd03de)) (q (w 0x198c23483770e86 0x1ec427283970cca 0x119c1f983fd0bde 0x82428b489f8cce) (w 0xfcc4db87b091ab 0x227c337848708ce 0x117433186710aaa 0x9ba44fc3970cca)))))) (q (q (q (q (q (w 0x17bc282854d03de 0x1ec41fe88b70a5e 0x199c272899907e6 0x227c1cb866508ba) (w 0x824481426f8cd2 0x93413485230cb6 0x239c2a685ef0906 0x14bc23383f307fa)) (q (w 0x227c13788db0cc6 0x18a422e86670cd2 0x18a444e83970cca 0xc4c4c0426f8cd2) (w 0x12aa241c46b0a76 0x199a44ec191060a 0x227e1cb866508ba 0x136426d833b0371))) (q (q (w 0x23f2450c4e51142 0x1fc245bc293054e 0x155421d88a112d6 0x227c1d2866904de) (w 0x236e1cb86650ce2 0x16ba47ec193094d 0x121c334872f096e 0x19bc491866311b6)) (q (w 0x16be338855511b6 0x236e25d82710a9d 0x19a41cb88a10cc9 0x11f4264496b84de) (w 0x19b4242896b0cde 0x168c2f785bf11b6 0xfec3d883f907fa 0xf5c1d285af07e6)))) (q (q (q (w 0x10fc21e8555113e 0x9bc33486610cd6 0xbec4cd43f98ce2 0x13041c487428993) (w 0x22843f885190a62 0x19a413783f90876 0x8ba298c3970cca 0xbba117c5a30b7e)) (q (w 0x120c33945af926a 0x22dc2b485290a5e 0x11ac1bb850703de 0x1984335848f096e) (w 0x10f421f83f90876 0x19a413784410c1a 0x14c433785591246 0x267422e87b08907))) (q (q (w 0x19a424183f907e6 0xf6a1fcc3970cca 0x11942e74483874a 0x110430686290282) (w 0x9be33483f904de 0x120a1fcc73d0519 0x1d944964465817a 0x173e10482448a63)) (q (w 0x9bc1cb845b0cc9 0xe5e101850684df 0xafa2f7c3cb0a95 0x80c136854b0ac2) (w 0x159438685488c1b 0x19b627485648cd7 0x1402218c3a50861 0x19be27585650a86))))) (q (q (q (q (w 0x183625f860d10b9 0x153c29a87c10cb9 0x7bc15f465d8a92 0xa405280148ce7) (w 0x227e442860e8f63 0x1372450c5590d0d 0x69c0ec48b7836a 0x24b612d868a9247)) (q (w 0xa424b5c44108d1 0x120427049818366 0x266e1fe846a9333 0x183a4dbc1f10ae9) (w 0x50409a8677054e 0x113c22582ee9373 0x113e220890e8897 0x95e14a82570561))) (q (q (w 0x196a3c6c3950f19 0x1a1c3d784f103f2 0x243e19183270e86 0x26ee342859b0955) (w 0x13461ba84d10a01 0xad24dec14108cd 0x116c34049bf84b6 0x1a1c27689ba9383)) (q (w 0x1a1c2768685096e 0x7fc43485d09377 0x19f431584f70cb6 0x14c434088a708ba) (w 0x20e433d890f07e6 0x25c43f8453189ca 0x14c42598543090a 0x1d0c27289a50a0a)))) (q (q (q (w 0x1482298c9bb0cf6 0x26924b8c3cb0786 0x13cc33e867b066e 0xbb44d249c38d0a) (w 0x78426e49c58cf6 0x271417784e70a0a 0x19f432d89c306ea 0x19ec34284f309ea)) (q (w 0x196a4e1c9bb121e 0x1e1433e81df09ee 0xbbc27388eb0a0a 0x270c24084ad12e2) (w 0x26ec487867b0a62 0x14c6152856a83bf 0x26ee2f884210d01 0x18aa4e1c07103d5))) (q (q (w 0xe442e8868110d2 0x27160ef83f3072a 0xf2c0ef870d0fe1 0x19ec48789c505de) (w 0x19f41c681de938b 0x121427049c7938a 0x272e24089709393 0xfcc2b489b908d5)) (q (w 0xf2c33d870d06ee 0x77c31589c70d02 0x243c33d873e9373 0x26e44e2867d03be) (w 0x26e60b580ec8e7f 0x13fe24f84ff03d5 0x1a041bb83f31171 0x77c1c785d1071a))))))) (q (q (q (q (q (q (w 0x1cfc34384ef0cfa 0xf0c1d641df8c56 0x19ec1c285ae8e7f 0x269245cc90f05da) (w 0x7b245cc8b90cf6 0x116c21349c5837a 0x1c34177834f1226 0xc0c487867b0792)) (q (w 0x22e434384ed0d0a 0x116c4d7442783be 0x1a1c27686850606 0x141a4d7c1df1172) (w 0xacc0f789c7896e 0x22e434384ed0d0a 0x12841b981ea939b 0x15a2250c1fd0a0e))) (q (q (w 0x243c17783cb084e 0x19dc4e682930cf6 0x196c27686850942 0x77c45c868709e2) (w 0x4e40a089ba884f 0x18ac2508677084e 0x196c0ef867b135e 0x1a1c276868509e2)) (q (w 0xda40ef44279172 0x12cc0fc85068943 0x128421384ed0d0a 0x22e434384f10cb6) (w 0x12860ff81ea884f 0x19dc2e8837d0e51 0x1fc245cc1fd03fe 0x19ec17783c90796)))) (q (q (q (w 0x19f448784ef0d0e 0x60c25343cb884e 0x1a1c2738504921f 0x13dc32d88b909de) (w 0x22e44d88502935f 0x139c0ef89af068a 0x1a1427b865b0796 0x19f4277868709e6)) (q (w 0x25420efc3f3084e 0x1a04279868508e6 0x1394213867d03be 0x109c33e84ef0d0e) (w 0xf2e1e1893c83bf 0x138426d83490679 0x22e610d828c884f 0x49e093809d0255))) (q (q (w 0xa2a49ec18303cd 0x208a4d7c28f014e 0x12cc25549b1869e 0x273619884369377) (w 0x16fe11485bf0a55 0x132a0a4c1490c15 0x25a42a449cf835a 0x1f463e884ac92d3)) (q (w 0xac24e8c345073d 0x28c00a49d384a2 0x275e10e852693ab 0x177a4ecc18d0491) (w 0x12b24edc1f3071e 0x6e427049dd860e 0x278619384aa93bf 0xad24f1c3030959))))) (q (q (q (q (w 0xd3c22b49e58ece 0x27a62b4856713cf 0x141a4f5c523050a 0x1ebc17749ed8342) (w 0x173e0bc85ce93df 0x129a4f8c17d0de5 0x6542f749f38966 0xaca4fac4a711ba)) (q (w 0x11f426549f783e6 0x20a60bc882893f3 0x8724fdc4bd0a01 0x159c1a384df0506) (w 0x248226fc4e90aca 0x2ac26f82d50816 0x25c429785230a42 0x138226fc52f1092))) (q (q (w 0x17321a4c4db0692 0x176a4fec06500d6 0x27f64fe863500c2 0xf6a4ffc9f10d01) (w 0x25c44904a018192 0x18bc09f85d49407 0x66c2a54a058d56 0x1a9c035862e940f)) (q (w 0x17940fd86b29413 0x79c02389609417 0xa3c4d7896183d2 0x283e1d28514941b) (w 0x15ac2b383cf0a6d 0x284e1be84689423 0x12b250ac9850611 0x12042534a178902)))) (q (q (q (w 0x66c0ca81e69433 0x287617884ac9437 0x14da50fc3c50759 0x101c2f44817902e) (w 0x1f042834a218c4a 0x1a5c22086109447 0x289e2728502944b 0x159a514c18b0495)) (q (w 0x1941b04a2b8a5e 0xccc197859c945b 0x4941a8805a8667 0x6cc21341218242) (w 0x28be0d984e086a3 0xb12194c3270651 0x2a42924a3184da 0x6044e14a339172))) (q (q (w 0xe4c1cc82ee946b 0x8c01481ea8727 0x91451bc9d50733 0x1d9422b4a398492) (w 0x28ee1e788ad0696 0x13b4137818d0c79 0x14bc1d74a3d89e2 0x8c175845f07e2)) (q (w 0x7ac024807b0016 0x18a40f78a1b032a 0xc6c2a385cd03e6 0x1514281834d073e) (w 0xcc44a943af83de 0xfc41d089870ab2 0x8c29f83fb0c6e 0x7ac02481bd00f6)))))) (q (q (q (q (q (w 0x158431f8a1b032a 0x25dc51386290abe 0x18d42e681ef03e6 0x14e417585370a52) (w 0x254e0ca84aa8a8b 0x140a4c3c2ed073d 0xe7c2758a3f8342 0xc8c19285449483)) (q (w 0x18e415a81ef1482 0xadc0f78a40864b 0x13ac1a5856b0526 0xade192831b073e) (w 0xadc32183af0569 0xc963198764856f 0xebe0f580490379 0x15160cd81951436))) (q (q (w 0x1902520c2a3057d 0x28ec2b54a438aaa 0x52c4b54a3b8ace 0x17ac461862e948b) (w 0x29260cd8508948f 0x107c3aa854f0abe 0x12fc31987650f0e 0x153c2af8996883f)) (q (w 0x291a3c3c4bf1092 0x18e421d826d04e2 0x140220fc3f3083e 0x1c3420f854b0abe) (w 0x107e25f86330f0e 0xa4c31788b30bd5 0x15a4126826d04e2 0x1d8a3c3c4bf0a96)))) (q (q (q (w 0x70c1df82310682 0xad4070846b08ce 0x94405f814f0562 0xbbc31b85eb061e) (w 0x18cc275840b133e 0xfcc31d86310c4e 0x7bc28142318c56 0xa94305814b0566)) (q (w 0x8c6118856b0526 0xacc0f7872f0a11 0xa4c152860b0296 0x18cc4f743bf8ad6) (w 0x27be3d28512932f 0x129c122863d0412 0x121c2a989970326 0x18cc27284eb0c7e))) (q (q (w 0xfcc1df8641097e 0x14d411885470a52 0x12fc20f87870a5e 0xefe1018a408463) (w 0x1e1c2a382310c5e 0xe443374231883e 0x8c431c8787904a 0xada118c41f0c66)) (q (w 0x13ac3ed82ef0736 0x18e40a785030a0e 0x66c31785eb1446 0x14d4126826d04e2) (w 0x12fc11888490a9e 0x83c4f742318c66 0x99c253862b0c7a 0x268c2a78487032a))))) (q (q (q (q (w 0x155c29484bf0c66 0x8c4316852f0c82 0xe9428b42b79092 0x9b4459862e932f) (w 0x17ac31c854b049a 0xa4c275899f104a 0x22ce31985690aca 0x18a427687a5139d)) (q (w 0x129c27181f90c7a 0x121c28085070b36 0x18fc2ad88b30a5e 0x1e9631686330e86) (w 0x20e43e087290c71 0x18bc1bb83f30c66 0x81410184fd0b9a 0x9b42a547298f4a))) (q (q (w 0x18e429a88e90c5e 0x267c41282ef0bd6 0x18cc394850309d6 0x1e94191837707e6) (w 0x107c25f82b70462 0xade1cd82ee8463 0x60c10e800f13bd 0x18cc29388bd030e)) (q (w 0xe841ec43238902 0x12041a483f30646 0x272c17783370c6e 0x280c2a184a70c66) (w 0xc1418182f10902 0x23aa191c90d05f6 0x21b431c441f8902 0x225c31b83a108b6)))) (q (q (q (w 0xc8c321841f05de 0x1204319830305f6 0x60c44542fb85e2 0x14424081b90607) (w 0x107e0d082488647 0xc8c14189890ad5 0xc8e26a82fb0c66 0x1ca6184800b0759)) (q (w 0x1e9618383ab0b69 0xf1c3d288c10e51 0x135402883230a4e 0x1f9c17d84810c66) (w 0x7bc04742fb8902 0xbec272897a8647 0x135621d856a85f7 0x43a17dc2fb10e5))) (q (q (w 0x53c48d4729809e 0x1a8420085f28f4b 0x1a2c20085f09073 0xfec20085fe90e7) (w 0x18241fe86f89117 0x101c2fe488b9116 0x2ac11148978dca 0x225c37748b38a3a)) (q (w 0xff437b488b9116 0x1240f348978c0e 0x91405182228093 0x23a60bf88c18492) (w 0x1d024e5c17f0491 0x1240f54741836a 0x273e1a9805a8093 0x280e0cf819903d5))))))))) (q (q (q (q (q (q (q (q (w 0x2752523c1830911 0x292e146828f0362 0x1cec2e681510c71 0x293609a88848e77) (w 0x15ba527c0fb04f9 0x13c439c4a5189e2 0x294e0a582b28e73 0x295617482ed0851)) (q (w 0x1ec2243c2d7090d 0xf941e547b185aa 0xf9639d8a048797 0x16fa44dc15f1135) (w 0xe244fd450d8a1a 0x27ee06b8a288b7f 0x23421eac40d07a9 0x2403f440d85c6))) (q (q (w 0x14419e407d80fa 0xf5203fc4d909b6 0x86c51943d588a6 0x1036174840c91a3) (w 0x28b248ac14f1229 0x79a502c2f506fa 0x28a60bf83af875e 0xcf2516c17903d5)) (q (w 0x12fc2834a33868a 0x2966054852694af 0x296e25782f10f25 0x1364028c0510371) (w 0x1444bd4a5d89b6 0x20642b340518f0a 0x20660c988c08f0b 0x10e252fc4b30a95)))) (q (q (q (w 0x28542564a61874a 0x298e24186e4942b 0xcc42664a658dee 0x68423a850694cf) (w 0x29ae050810894d3 0x172536c17f0091 0x116c0b3405d86a6 0x29c6050828c94df)) (q (w 0x2532539c4e51421 0x80c4064a7589ca 0x29de0698246901b 0x141a53cc4d30a05) (w 0x61c2444a7b9036 0x29fe005810894fb 0x4222ccc5890b31 0x13e4d7828f009e))) (q (q (w 0x1212540c1b31419 0x5641614a83830e 0x25040148246950b 0x222c2334a87842e) (w 0x2a2e20084829513 0x2a3624483070955 0x18f2547c4b30a9d 0x12f42a749ef93de)) (q (w 0xbf617e83749523 0xa42549c1f903cd 0x8541238a958142 0x2a660bf8a92952f) (w 0x91254dc0d5048d 0x61c1244a9d831a 0x28560c38a14953f 0x2a4a550c1f51279))))) (q (q (q (q (w 0xfec2334aa38366 0x2a9e464854e954b 0x9ac554c1630589 0x1ed612a87b49557) (w 0x12cc46e89f5104d 0xc5c1fa8762904f 0x1c642348343038a 0x21604280870566)) (q (w 0x19f2043c2651395 0x1c020e2c6dd02fa 0x217218bc4f509e2 0x231c25f854b0ac2) (w 0x2176297854a8687 0x156c0d684f10999 0x272e19886d8899b 0x1ee24fac55b04fd))) (q (q (w 0x69c0f347b98aae 0x2ec2fe4aad82f2 0x224c2f94aaf8192 0x11043af4ab18d2e) (w 0x10c02d4ab38b8a 0x182a55ac12b024a 0x19fa07fc0ff0206 0x2abe55785f1017a)) (q (w 0x242634389090cf9 0x2ade09b813b0bbd 0x2ae6345817d0e09 0x2aee27881ad0e1d) (w 0xd8a55ec38f0a0d 0x13d417a8abf80d6 0x2b0e064823c9583 0x75a562c19303d9)))) (q (q (q (w 0x4e415841d7834e 0x52564c251158f 0x76a565c0cd01a2 0x8f2566c4f700d6) (w 0x2b3e2b7827f039e 0x1bcc568c4f50add 0x20be1d2882e95a7 0x1b7a56ac7db0e85)) (q (w 0xb0a56bc4f709e2 0x2b6e0b28ad983f6 0xd8256ec2170a49 0x38a56fc2f509e6) (w 0x6040f540198032 0x1b940a8881495c3 0x5461c785dd071a 0x2302448c4051121))) (q (q (w 0x1d9c1584ae38a16 0x2b9e082875695cb 0x7a2574c1050519 0x1e44e24aeb836a) (w 0x2bbe0c189f295db 0x2bc633f8ac90bf9 0x2bce273833709b9 0xeb257ac4bf0a9d)) (q (w 0x141a57bc527078e 0x55445f449f893e 0x9fc556823c95f3 0x2bf6527861a95f7) (w 0x17f457fc1f515f1 0x2c0609a813b0c36 0x9f2581c88b0a7d 0x7fc2ee4b05907a)))))) (q (q (q (q (q (w 0x20c415f4b07827a 0x2a160fd8a849063 0x1d9c584c4bf10b9 0x2c361588b0b849a) (w 0x22b2587c4b7144d 0x1ba2588c56b12ee 0x1bac1d784ed0306 0x1af45888b1389ca)) (q (w 0x7ac1b984ac9623 0x1f1629487c4962b 0x1dc42b285330fb5 0x140c4bb84b7115a) (w 0x1dc635e8b130a0a 0x1c6c34a4b1783f2 0xd2c2824b17962e 0x12244cf84e50fe2))) (q (q (w 0x14bc3c184b30a9a 0x1af4126876710ba 0xa640fc86a90562 0x1aa434a8b170c36) (w 0x19fc0f7891a962f 0x19fc4e985fc9237 0x14bc3dd86ee93a7 0x1b942fe867f0a52)) (q (w 0x2c6e52383ae9633 0x8ea58ec199075d 0x1dc44e9856f04f2 0x2abc48d867f04a2) (w 0x1aa458b85fd0c6e 0xa6456442798d2a 0x2c5c2fe82790c36 0x18dc354867f0d2a)))) (q (q (q (w 0x246e274848884f3 0x1bb21dbc3b70a59 0x2c4c2b2452d9232 0x2c5e25f850293a7) (w 0x1ba2588cb110ac2 0x2c444e94b1f89da 0x274e35482b10ece 0xa4c588cb130ad5)) (q (w 0x14b434a4b2193a6 0x2c8e4cf854e8a5b 0x9c42758b25897e 0x7e4590852c964f) (w 0xa645274b2184f2 0x18dc3548b210c36 0x9e4376820f0aae 0x1aa2527c6950cfe))) (q (q (w 0x2b943544b218f9a 0x2c844e98afc95cb 0x82431b86950ada 0x12ec48d49d3949e) (w 0x2ac42e899f0a42 0x20ec10e82711092 0x1af42968ae50a5e 0x273a296ca4f13a6)) (q (w 0x27c092812902a6 0x22cc4eb800f014e 0x87c2b4856b0a36 0x14b414982990c36) (w 0x87e3548695149e 0x82410782790dd9 0x18da296c67f0d2a 0x2004376491b95e2))))) (q (q (q (q (w 0x2c640ad89ce93a7 0x29c04f81250252 0x146c45989d7001e 0xa4c13c85690ad6) (w 0x1aa448d82990c36 0x9444e98695043e 0x1a5410f85fd155e 0x56e31b86a90cfe)) (q (w 0x87e31b855d1265 0x11a41d9833f0ec5 0x40c431843508ce 0x114418786e50aba) (w 0xa6414a861b115a 0x1b9c35d821f052e 0x18dc35486bd0ca2 0x1a54296815b0876))) (q (q (w 0x7dc3b8871a82b7 0x19fc34a820f0dda 0x4cc30d813d0bba 0x9f4354863702b6) (w 0x1a5431b855d0206 0x2c1c588856e843f 0x11442ae821f0526 0x50409986e50c36)) (q (w 0x1aa434a863702b6 0x87e29487f082b7 0x9e62ab820f1609 0x1512187c52f0ad1) (w 0x2c0a19fc1a1144e 0x2bfc15f824d1006 0xece0ad86ef054e 0x11042b78b131209)))) (q (q (q (w 0x2a22296c6950aba 0x14b23b8c6e50876 0xecc296c61b1602 0x18dc372815b03fa) (w 0x2abc12a8afa8767 0x19fc1498aab0bfa 0x22cc19f82be9167 0xecc31b81030aba)) (q (w 0x1bbc0ad869503fa 0x1dc457f852c8767 0x56c1d981fd1602 0x22ca296c6370dca) (w 0x18dc41e82c30aba 0x7f4296845108e2 0x56c34a86ef0766 0x14b625d885c8767))) (q (q (w 0x56e0ad860d0765 0xece29483f311cd 0x209a3b8c3310999 0x209e240871711d6) (w 0x14143d7834f05dd 0x1fb63f686ec907b 0x82a459c2071579 0x82e0d481ab02f6)) (q (w 0x1a54482c55d15a1 0x273e0ad86671237 0x1bac4e9c4e500a1 0x293e0ad866709e2) (w 0x19fc34a87ed0ade 0x2a260e582ae8fdb 0x56c33387ed0ade 0x50431b47ed8dd2))))))) (q (q (q (q (q (q (w 0x273c2ae87ec95cb 0x1fb634a86a90ece 0x19ac578c5350fb5 0x1e2c36b84e51226) (w 0x19ae37486bd09ee 0x5d428983b70a2d 0x15d42be858d0b82 0x1bac335856e82eb)) (q (w 0xede0ad866714a2 0x1bb4289c48109bd 0xedc2ad85570dd6 0x1a544e786e90fda) (w 0x22b425a8ad4876f 0x1b5c272856b08a6 0x1af427884f70dd6 0x2b44374856f0b1b))) (q (q (w 0x186c149815b0cce 0x1aa434a83b70532 0x1baa1dbc6950aba 0x1632335c4f10cd6) (w 0x293c3768279054e 0x56c333867f0d2a 0x2b44374856f076e 0x1a542ae815b0cce)) (q (w 0x1a4033857884f3 0x1a6055821c80cf 0x2ae0ad8ad10ccd 0x13c45278a730dd5) (w 0x9e4149815b0cce 0x9e6299856882b7 0x2ac374815b0add 0x2ac30683b68157)))) (q (q (q (w 0x1412055c6950aba 0x2abc31b415b89ca 0x15e61e4883c876f 0x1ee23c5c38d0a0d) (w 0xe5415b47ed8526 0x9140248a36856f 0x7aa41ec18d13b2 0x7e419f49cf86da)) (q (w 0x28de0248a38867f 0xcfc35e81f902fe 0x25dc51d4a398156 0xc9c4564a4f8a0a) (w 0x2b563b9885d061e 0x1f4a51cca390ccd 0x6845134afb849a 0x1f3c51d4afb95f6))) (q (q (w 0x237e0d088de95fb 0x246e51c891b0dd1 0x2062580c39b1021 0x71c4e980ab15f6) (w 0x15bc27b86d69033 0x2bea0a8c15115f7 0x5440f985dd071e 0x20640ad89771476)) (q (w 0x246c4e986ed0aae 0x71c34a86bd09ca 0x14aa0a8c6a91472 0x206629e85410776) (w 0x1bac34a855b14a1 0x12d41cd85069237 0x213e427856a9607 0x54651c81511235))))) (q (q (q (q (w 0x246e2b38989102d 0x153a47fcb0111fd 0x12e613484b9084a 0x1aa43728ae502a1) (w 0x2c061f987729473 0x19aa582c4c105dd 0x258c376466b89ea 0x11e449a8420960f)) (q (w 0x17742fe8451073a 0x4cc09e81390c36 0x28e435486bd0c6e 0x18da0a8c151025a) (w 0x28e630d89358266 0x21d4055825f02a1 0x94c158487582a2 0x1c1c27786e09623))) (q (q (w 0x2c660bc85729627 0x28da590c1f30fc9 0x264a594c00d0316 0x12dc55e49938362) (w 0x2cae03a845e957b 0x23a3dec1790f79 0xddc02380430f9a 0x39c06784690b8e)) (q (w 0x1e40f5408f825a 0x18418b81da8f9b 0x5e40c381b703e6 0x1eb4122875f0ef6) (w 0x1dee148826508fe 0x2cb616482cd07bd 0x2cbe23383f315e9 0xa7a598c4f104dd)))) (q (q (q (w 0x16a417c429f8b32 0x119c21683da8b33 0x2cce03b88068b53 0x3a459ac1990491) (w 0x9140748774966f 0x16c41c14b39848e 0xbec3ca43838b16 0x252c31e45b18f32)) (q (w 0x284c2e8494b89ea 0x28d60fb8a349677 0x2b8259ec19f0a01 0x15ba59fc07903f2) (w 0x9a459c4b418f3e 0x2d160d88b329687 0x1bcc28a852914bd 0x1bdc1d2856f09ea))) (q (q (w 0x1d7a5a3c209042e 0x1dec1238107019e 0xfec2f34b498f5a 0x13d436e4b4b88ce) (w 0xfec2414b4d89ee 0x2d4635a86b3169f 0x2d4e06482530475 0x47608e81170519)) (q (w 0x12fc5aac2050a0d 0xf5c22f4b57871e 0x1f5449685f096b3 0x1f5441085f4925b) (w 0x2abc05f85ea8fab 0x2b5c2b7482187ae 0x5fc0f54b5b84de 0x23640f54b5d83ee)))))) (q (q (q (q (q (w 0x12cc4134b5f82fe 0x45c1878220904f 0x2cba5b0c2a5020a 0x9c457a4b2f84e2) (w 0x29c4ce822096c7 0x4a4274805a96cb 0x88400780b10376 0x18fa094c30f0ad6)) (q (w 0x10ec5974b67924a 0xa940a9828f0252 0x28c0794b69825a 0x1dcc29a8221123e) (w 0x2dae01b82711092 0x2db61d285550a29 0x5aa5b7cb6116d1 0x2dbe1f98b6f16d6))) (q (q (w 0x14bc42e849d13d5 0x227c43f83b10c82 0xe1c186837505e2 0x24008806f133e) (w 0x13c212841d01d6 0x2d845b2810902d6 0x4b41448285014e 0xa162978920809f)) (q (w 0x28aa1bac4e50375 0x267a1c3c30f13ce 0x12ec16b848915e6 0x1174297885d1242) (w 0x2d5c0b543b1883a 0x2dbc0278b69084b 0x14a45b686f6809f 0x1276104854d0ee6)))) (q (q (q (w 0x12741f9852d14c9 0x93411f817d0de6 0x18e434080c91206 0x9bc22e8209009e) (w 0x1de41ba856a809f 0x1276152811d0516 0x14b62aa85590e0d 0xf8e26c82d307c5)) (q (w 0x10924f3c0c90905 0x15ba027c04f093a 0x26542e149eb862e 0x15bc532c5550a5a) (w 0x2bd61348af496cb 0x2bd25b4cb6d0c81 0x15545a34b6d87e6 0x2db40274b478dee))) (q (q (w 0x15a42a1859a96db 0x119c235843b06ee 0x4b457a80e90492 0x2d1a074c2a504d2) (w 0x9a413780e9042e 0x2da2074c04f16da 0x2ce22a1c54d0a52 0x1094027826901d2)) (q (w 0x3a627a87fa809f 0x7cc5b08923051d 0x1096152866b00c2 0x10942cdc217160d) (w 0x9bc0a985dd0cd6 0xcdc14184dc884b 0x10744cf838709d2 0x156437686eb0ee6))))) (q (q (q (q (w 0x15bc22e86bd0aaa 0x2daa19bc45d0cd6 0x19ac2cd833701d6 0x18dc137842502d6) (w 0x3ae22e804f0d52 0x258c37688c90ee5 0x1174220826f0cd6 0x127430d8271066f)) (q (w 0x3ac22e86e5025a 0x2d4c382404f809e 0x10961b2894681d7 0x178c12984e512f6) (w 0x2044456459b8bce 0x21427283770ad6 0x1b4c37f86590e12 0xad412987f5049e))) (q (q (w 0x3ac2cd81f300c2 0x1792075c4f509e2 0x14522cdc5e7169e 0x1c2c27283a51012) (w 0x7cc15a82530e12 0x15bc27880eb0b36 0x2612075c2a50192 0x120408683e30312)) (q (w 0x45c2298a111172 0x1a1c27289950ad6 0xa9427a84f10d0a 0x9bc09680eb0ade) (w 0x7040ec40eb8412 0x27dc481824f053e 0x19642f381f300c2 0xf8e2b68b530dfe)))) (q (q (q (w 0x22b43ed8b3d12ed 0x13942b3856b0a66 0x86c4ca810d001a 0x15641f186890d0e) (w 0x9d409680eb0aaa 0xa94088820904de 0xdfc1c0859881d7 0x11ac0bd817d0746)) (q (w 0x32411f83db07ba 0x1ad42ea867707f6 0x4b407586ad0d46 0x3ae104826f06ae) (w 0x166629f880508cd 0x166e3218b210b99 0x54c075862f0c56 0x3ae137804f025a))) (q (q (w 0xe94196897b0e15 0x110407e8435086e 0x1c24312870509ca 0x13c44818253100b) (w 0x2662404c56f09ea 0x12b41b78305117a 0x8fc0bc8ab90902 0x2d4c38586d50e12)) (q (w 0x32440485550ab2 0xa740bb436f8412 0x227a404c2b304b2 0x11741b789238ed6) (w 0x26661fd888486df 0xdbc57ac6b50c26 0x190c4cc860a86df 0x9bc09680eb06de)))))))) (q (q (q (q (q (q (q (w 0x139438440eb809e 0x15bc59cc4f106df 0x178a59ec70b0aaa 0xb3400d4b4789ca) (w 0x16dc2dc859f0b16 0x14a429d897f0916 0x10fc21e83810ad2 0x2d1c23387190876)) (q (w 0x6e1fd84f509e2 0x162e2b7847f14c9 0x28441378b3d0036 0x139435845b7854a) (w 0x200c28a45b989e2 0xe942aa84670876 0x1ad4359880387f6 0x13c4272863e92ff))) (q (q (w 0x190c401864094cb 0x54c152897f0b6e 0xe3c4a845b7825a 0x254619d84dc9007) (w 0x13944bfc8850c41 0x2d3e1b78b3d87f6 0x52401c8030e09 0x137416b833b08fe)) (q (w 0x200c1fd897f09b6 0x13c45a78a110506 0x2da610a821709ea 0x188a5b5c9630e15) (w 0x2dac1fd8963110a 0x9bc0968b69042e 0x85c10a85b702d6 0xd5c027820901d6)))) (q (q (q (w 0xa2c3bc837481d7 0x94c1c7894686eb 0x201640286428b6f 0x2cf25b4c3fb12fd) (w 0x245c4bd4b3d89e2 0x94c44f49178902 0x20141fd8b3d128e 0xe3c2b684f509e2)) (q (w 0x245c5a8497b84de 0x16e435786b10192 0x13c44bd862f0cee 0x56a59ec26f09ea) (w 0x2db63848b51840a 0x15bc234855906ee 0x18825b7c6250882 0x22142b7855909ca))) (q (q (w 0x16dc44f4b7187f6 0x2dbc2dbc3fb16e2 0x5ac59e8af5113f 0x3ac027812d093a) (w 0x25460db895096df 0x149a00dc01b14c9 0x1de408480a909a6 0xa425b9c28d0516)) (q (w 0x134c2048247011e 0x15842918add04ca 0x1c22047cb730526 0x2dac0478409924a) (w 0x9bc59c86250882 0x2dae27a8802811f 0x99423f87ad0b8d 0x15bc2ac870912a2))))) (q (q (q (q (w 0x23e137808f16d6 0x2dae13784f1169d 0x18825b9c265048d 0x2dd61fd8885124a) (w 0x25fa5b5cb6b16e1 0x17124bfc26f09e2 0x17165b980cf0196 0x25fc5b8c951110a)) (q (w 0x25fc5b88b7492ff 0xe3c5a8497f87f6 0x2dde278863f16e3 0x2de606780cb0029) (w 0x4b40478b6b12fd 0x2dbc24e816b15ea 0x23e027812d01d6 0x15bc075c5590de9))) (q (q (w 0x276c0e5815b093b 0x1db456182b503de 0x25fe355812d0d02 0x15bc57ac4e50f65) (w 0x85c37b8a110aaa 0x2dbc1328b4896df 0x9d40a9875b0bbe 0x2dee5b887b29693)) (q (w 0x2df610b86f712c6 0x15bc2ac84e50de9 0x2de45b94b7f95ea 0x15bc2ac86f512a2) (w 0x5ac5be8b7f16f6 0x18e4355897f1692 0x13c137808f0d82 0x2de659085dc811f)))) (q (q (q (w 0x25525bdc6a9025a 0x13c43758955871e 0x2dfe5b886ea96fb 0x2dec5be856f0ab2) (w 0x1aa4096867f0ece 0x9bc027808f0dde 0x1634374404f88ba 0x1d5a5bdc2a509ea)) (q (w 0xa343bc810508fe 0x2dec4b186ed042e 0x9bc047816b054a 0x2dfa5bdc04f08ba) (w 0xc8a5bec45d09e2 0xa4c08a82b300a6 0x1d5c1bb877900de 0x39c06780cb08d2))) (q (q (w 0x186c07e8441025a 0x2dcc22e863702a6 0x2df44b186ed042e 0x1b94354804f16f6) (w 0x13e22e826f011e 0x1b82029c1290519 0x140a047c6df0aa6 0x117a08ac4bf040a)) (q (w 0xc8e1eb8129809e 0x122416b84e9133d 0x217420e84bb1242 0x2dee29782711092) (w 0x1b7a5bfc4e515ad 0x10ec4644b818ab2 0x2e161bb815a9707 0x4525c3c9630bc9)))))) (q (q (q (q (q (w 0x2c842ed4b89964e 0x2e3633e8b8b8dc6 0x21f25c7c4c10a0d 0xddc38c4b91895e) (w 0xb9c00a4b938a0a 0x92410b81850a6e 0x8145874b95848e 0x13dc56b84f50dba)) (q (w 0x2e6649b863e972f 0x17521e9c3d3123d 0x11c0844b9b9426 0x2e7e14989f6973b) (w 0x1d2a5d0c30b07e1 0x117c5d1c271097e 0x1a9a5d3c04f174b 0x2b5a5c5c67d1716))) (q (q (w 0x13945154ba99346 0x15bc2aa8b810dc2 0x2ea6152826f1752 0x15642f28b471455) (w 0x284c5d5c56f0aaa 0xa3a5d6c26f09ee 0xdd2029c2a500a6 0x10ec2b5805316c2)) (q (w 0x5ac1528ba9175a 0x13c0968129082e 0x1d0c3e2856680a7 0x15641bb85e3168e) (w 0x179c129856f08d2 0x13dc1528b3b1426 0x9bc5c5826f1736 0xcc43f2836e86eb)))) (q (q (q (w 0x13dc1be81f306be 0x2cee4928b468f8b 0x10ec2b584f70f8a 0x13dc27289088f8b) (w 0x15ac3e285d106fa 0xdf447b47c58876 0xdd427b87c50baa 0x5ac4fe82a51716)) (q (w 0x1bba1bac26f025a 0x14c1ba47c59642 0x1b045934053809e 0x12f449f897686eb) (w 0x105c1ba856b115a 0x1b940b582a50d82 0x1be2191c32300a6 0x1a042ef83231642))) (q (q (w 0x9bc09680530d56 0xc8e220886680a7 0x169225ec29b0561 0x15aa222c447088a) (w 0x2dfc36e84479236 0x242635c8ad709ea 0x115c102839502b5 0x13942b58567079e)) (q (w 0x24242b78b811237 0x1b8c12987cf02a6 0x24fe096867d0d4e 0x1faa5b0c9370c41) (w 0x56c2b58567072a 0x7bc5b087eb89ca 0x2e2e3128253056a 0x1104433891b0e11))))) (q (q (q (q (w 0xa3c4d781089737 0x12f42ba4ba98376 0x1234245853c897b 0x12f62b884bc975b) (w 0x7725d7c9370d95 0x12f25d8c17102de 0xfc5d68bb1175e 0x8ec06080c51752)) (q (w 0x7c43f5892b0412 0x2e6c12982b503de 0x9bc03584f71716 0x219c48d8686818b) (w 0x316062860f0882 0x15bc2ac891b0c7d 0x31613784f7018a 0x15bc2ac891b0d61))) (q (q (w 0x31613784f7018a 0xdec25ec3790ec5 0x119c11683bd03e2 0x44c15882b308d2) (w 0x1964312844101fa 0x12f248dc6d30dfe 0x119c11683bd03e2 0xac4159889108d2)) (q (w 0x183c22080fd0226 0x2c4434186470cf2 0x2c4432141139236 0x2d42089c1130c56) (w 0x1564358846906ee 0x44c309856f0882 0x9bc27b80c50526 0x7bc3f586f4818b)))) (q (q (q (w 0xac415a85590526 0x314355876d0ade 0x54c5d2893f09ee 0x13c096826f00a6) (w 0x1d2c0698b3480a7 0x8b622f811384d2 0xef639987bd0f85 0x29da25ec1050029)) (q (w 0x258c12686e1042e 0x176c0f98909056a 0xdf459d47bd84de 0x29dc10b84691422) (w 0x1fae27b82b5049a 0x2e1a1dec0d30779 0x13dc1de87eb03e6 0x1fae13789fd0f7a))) (q (q (w 0xbac01681870615 0x16ac3fc853707e2 0x9940698a770492 0xef43f5843b0ad2) (w 0xa943de84f713fa 0x2d2431c45ab84de 0x2e9c029812d0b56 0x16ae027812902d6)) (q (w 0x85c3dec9630d65 0x13c2d5879f16e6 0x16ae029812901a6 0x1b843f5c21716e5) (w 0x9bc5cb89631237 0x34c3f5493f81a6 0x2cee4b18622966b 0x258c4338a270e0d))))))) (q (q (q (q (q (q (w 0x9240cc81931676 0x2cea5a4c4f704ca 0x2cd40698b490882 0x258c37b4b3b89ee) (w 0x9bc27b8b351676 0x8143d482489693 0x258c32047a984ca 0x13dc5a48b351717)) (q (w 0x4a4137804f127e 0x13e2d5815300a6 0x12cc388824d0a9d 0x1792029c69b0ba6) (w 0x178c08185130fba 0x1840e885d30bc2 0x13c427a856d1096 0xfcc241869e8253))) (q (q (w 0x1a7406480530a26 0x239a029c6750d36 0x13ac18b86cd133e 0x2cbc21d883b0fe2) (w 0x74613784f10a5e 0x93c3a183770109 0x1c1c0f987110966 0x195c36786fd0e06)) (q (w 0xa022d5c5e50d12 0x324107823f039e 0x77c5b141cf8ada 0x40c0e885ab039e) (w 0x13d4278812900a6 0x1c6c2e9412984de 0x14a0e8c26f00c2 0x15bc0ed855902fa)))) (q (q (q (w 0x1c6c33a85d303e6 0x544137812903a2 0x244c2df8a3a80a7 0x3a457a82930de6) (w 0x1842ae856f13ee 0x1a042ef869703e6 0x9bc09680530d82 0xaca094c231009e)) (q (w 0x7462b6827f0392 0xe3c2dfc4e51225 0x24fe34d869d0fbb 0x73c31085130f39) (w 0x13d40e882990f36 0x1d0a3cdc10309e2 0x1f74343479d871e 0x13c449f879b0d0a))) (q (q (w 0x11ec416479b89ea 0x144c26f85490d36 0x1a7c1f983d10a5e 0x18444b188850ade) (w 0x9bc3cd871b0cea 0x9345808a008f37 0x14bc2928ac30742 0x9fc37b82090416)) (q (w 0xa642ae87b904fa 0x1a0430e87a70d2e 0x1e6c37886530d7e 0x15ba3cdc15104de) (w 0x157414c84411296 0x1e6c31c860b0c5a 0x9bc096812902a6 0x2a9a094c45f009e))))) (q (q (q (q (w 0x15f434d84450966 0x76c15a817d049a 0x1e6e34c868f0c92 0x19d43508b210ba5) (w 0x1c2448b870a905b 0x13c427a8b390e0a 0xad40e58ac2922f 0x73c48b8253127f)) (q (w 0x166e2cd871b0206 0x10fc21e83810ec5 0x119c38c8295052e 0x17443b581f30566) (w 0x1a0c32386790c56 0x25fc31c49178b36 0x9bc096882d122e 0x252e02781510252))) (q (q (w 0x117a227c44f0c1d 0x2664308494b9296 0x2cf42b7497f8d42 0x2b3a4bfc97f0aba) (w 0x18743d3855d0532 0x3244bf876d0d2e 0x1dac227497f84de 0x113e0a8897f0d02)) (q (w 0x18ac31682991621 0x113e227860b0c86 0x117a426c0991099 0x4a44a58153089e) (w 0x1c6a094c04f025a 0x144359494b8f3e 0x16e40e786af0d62 0x15742b784f509e2)))) (q (q (q (w 0x1a34137862f0206 0x13c09481510cee 0xd9439287da80a3 0x1394094c7430a6a) (w 0x1a6c34e84b314be 0x2172392c4f509e2 0x155434f8773166e 0x117c13487250ade)) (q (w 0x1c96027826f00a2 0xad414d829d04b9 0x12cc094425d8566 0x17842f18b4714be) (w 0x25fe2b68a0e8253 0x9dc4bf84b30e05 0x2304159817903aa 0x153c2a687730a52))) (q (q (w 0x1b3213bc4f504d2 0x19bc2b5899f09ca 0x1c6423383770876 0x9dc1f982b30526) (w 0x13c409481f300c2 0x9a4137812d09ea 0x107416b892084ef 0x19be3b9852f15aa)) (q (w 0x10ec507c4e50ad5 0x54413b871a954f 0x2d5c3928051009e 0x244a13bc23108be) (w 0x2bd43798a5f15e2 0x1bda392c6c109ea 0xacc48c82930cde 0x4b42ef816b03e6)))))) (q (q (q (q (q (w 0xdd42824acf84d2 0xa6415981ef13b6 0x1c9456781530c3a 0x144134826f025a) (w 0xdd602782770d2e 0x24641498ad50ded 0x177c0b581f30566 0x267a48cc6c1025a)) (q (w 0x1bd43b9815b072a 0x15bc2ab855b0dee 0x187414c82b303de 0x1b6427b891902a6) (w 0x9a4137812d06ea 0x9dc34b86c100a2 0x9944604277809e 0x1a6c34e89d3030e))) (q (q (w 0x9bc27a84f106eb 0x2b3e0cf87429233 0xf441bb8af182b6 0xfec48c856f0e32) (w 0x14402781510d42 0x61c460491984ee 0x1784597c9d31603 0x2cbc3844b378bc6)) (q (w 0x2cbe27884f50e0a 0x1b2c32a86fb0ec5 0x10f41c0856b09ca 0x119c38c843b087e) (w 0xa5c59b8b2f07f6 0x13d41598293052a 0x1d8e322826f09e2 0x179c5a383fb1725)))) (q (q (q (w 0x4b43b181ef03e6 0x54413b891900a2 0x2cbe027826f09e2 0xfec59bc4e5109d) (w 0xa4c14c86250c42 0x2cbc0a9810303a2 0x9dc48c812d09e2 0x2cbe027826f02a2)) (q (w 0x139459ec3d10add 0x2cbc38d4b498a0a 0x191458049199232 0x13d437989d3025a) (w 0x2cbe027826f0f66 0x276e0f789db02b5 0x15bc13787b3165e 0x13c48c86970aba))) (q (q (w 0x1114233491980a2 0xa6c14e8b2f8afa 0x9645974b938566 0xa640e84b2f8562) (w 0x22464488b2e9737 0x1882597c15b0dbd 0x122c29d4ba582b6 0x246422f4ba7891a)) (q (w 0xa4c4518b009233 0xbec233843b0ad6 0x13c4532863d0c7e 0x2ea632183fb09ea) (w 0x4b4316855d0ade 0x144027815104de 0x1c6a13bc91904ee 0x9dc31c4bad89ee))))) (q (q (q (q (w 0x1dcc46042779232 0x2bcc0ed899f02f2 0x1c3c55d81a70dea 0x1c3e360826900c2) (w 0x1c3a48cc6c11711 0x64c281470f83e6 0x267c0d38af29713 0x12cc104854f0502)) (q (w 0x1a9427a86af1686 0x1ac42b7855d04d2 0x1842ae81030e72 0xa040e4856e95e7) (w 0x17545798b430412 0x1ac20e4c55d0206 0x13d427886af0fba 0x9bc22f81c90e36))) (q (q (w 0x13c13b868d00a2 0x72625b874280a3 0x13c41bb86af0d62 0x4b42b7846b09ea) (w 0x1a34137855d0d56 0x54402886b507f6 0x18bc13b86ab009e 0x2a0c460405184ee)) (q (w 0x56c4bb89d084ef 0x284a3eec4e509ba 0x23de1be84f711ee 0x27f409686930ba6) (w 0x11745c649d188ba 0x2c02579cbad1507 0x15ac3888989049a 0x40c0e8829316fe)))) (w 0x13d435c85db0dba 0x2d0e22e84f715ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(12,26598987721399481596559367),(13,322618923619917206852910524898474774093856),(29,954875284208885897),(36,96768768655499),(39,8265006138966349717657),(40,8265105220906930938009),(41,2776734090828391782132949952382820901072404511),(46,130302598029450),(49,4058644027621698166801),(51,122406174417886809864421391),(52,116010960470195),(62,113261375783055),(63,1062978719843991756),(66,9135466937891829281239810894720436752733215793166),(67,100617059246230),(71,1089999766509543502),(85,117660227911766),(98,337597330264138621888467332835227780898848),(116,463901001410535438),(117,128657893843040),(127,10469466139),(133,12483526811),(134,819735405792378934),(137,136903627563161),(138,16712040593),(142,995398333932773533),(143,121508719665298),(144,56825417187140972093505674),(147,8117414157133615882380),(148,75263270051798685267574800),(164,702614870398582801),(168,117660630597718),(173,15772287152),(186,20273161109630654595677361829501567010),(187,1819509228529090594),(215,10994736881380184383498),(226,8486430115490425069607),(228,15772475600),(231,284759759937130980629597642778),(232,33550089841283958229434394),(235,770176012641493030),(239,119309226336310),(261,2028404386284037923464322595741730),(262,12953551008),(264,11289920813158069854226),(265,11289920815357093109778),(271,15772385397),(278,1121519466343489689),(279,2454453843806570243158346656448578),(280,2039838),(299,292766414929133593),(302,2434136760093094560217810658893848),(311,1425454),(315,1089995916877168823),(316,133605428469948),(322,1121529913046384852),(335,30225396254380090575831068),(347,116562259886225),(368,14794739153262386675778),(380,12027736546106405347334),(381,133606435250206),(382,7674777890850203615367),(385,15503999151),(388,963883583378350214),(389,1035941177416278150),(390,569515289851756770775348134022),(391,136905506914492),(395,128658296397871),(401,481938491744444445),(402,123709890822174),(404,977391632407462054),(409,247614305056168015007240699910),(410,262466865186225991416331452422),(411,616556708264469932751917940765),(414,113263389532298),(415,12483764399),(417,16711688376),(420,129207784546474),(424,8670987641421523443850),(439,136355347628138),(442,56221802904121689236095034),(449,247613398288011824690650169360),(451,9187573046576338665628),(457,1013426478418247825),(459,15570960577),(460,96768768532615),(470,117661972979858),(471,1053944579198673062),(472,75264598366025419909841049),(473,136904700764249),(475,963870386016665623),(478,4929157904730662054951379100098574),(479,12953542840),(483,133605831123122),(485,14564352151),(488,15704998011),(489,134702188167317),(490,1094492921246490777),(497,2765488427699788895883719771656096277913133084),(498,123158188392481),(507,122408203798455938494070850),(508,73449401725068866288173190),(516,136355146301550),(517,1121515618656944322),(518,1090000316400255177),(522,977399330331181209),(525,7718420587),(527,128105386918038),(528,1013429226861772953),(530,8707795559518566809632),(531,1058470171071824010),(536,63228093325386),(546,123314123386407213708361757),(547,74962108737782719591235772),(549,1013431425616593053),(551,2765597333179606251873344597007912389539536928),(561,990856243814268960),(562,517962341497954329),(575,12282175623),(577,63227824889878),(578,16242229475),(579,16242262243),(580,15705358563),(590,128657893736544),(591,1040456322452422823),(592,96218408689806),(600,197919140266056),(604,1121523314298642585),(606,7158178960051690094726),(612,1121523315976560841),(614,486447588594638895),(616,71032952214041143761485966),(618,15839232093),(623,1121529913650462902),(639,8597223194671170576526),(646,1819521877275213875),(647,4501532538369625972762),(649,1121529913650503862),(661,1675403390463148084),(662,16242262139),(664,129757137559709),(673,75264561468021021969104926),(674,128655344214191),(696,14351864145614343323654),(697,98409981984790),(698,1747451634491162658),(699,282280554242613596177798807570),(700,995414828620726448),(701,1099011914909311159),(702,1842027226665943074),(705,3318037),(706,31738066351074601230237730),(707,1787984031137497122),(708,1805998429646979106),(709,599219805427552469243500052590),(710,69823362135971431585595439),(711,62568368273160669619503134),(713,3186995),(715,846779546028261515),(716,6936520760601923223584),(717,5030550132406417944934617371238432),(718,247614305056154502556540813318),(719,3187015),(720,3252551),(721,14942313105852063088706),(722,15052993570294320398402),(723,3318087),(724,4538335939680754991126),(725,186346027981870615795871497043259531289097916003901454),(726,124804368777350),(727,116562192826562),(728,133604488110110),(729,80273610948675),(730,80273610948638),(731,34397466175763683098010357289473024032),(732,1067458672252682287),(734,1035908187906162790),(735,136904970133712),(737,1089951383434608754),(738,6752310057483543592988),(739,1116972981198831736),(743,101167351095335),(748,657604719695413264),(759,1121523865128444088),(774,2040001),(802,101709188038688),(814,1121523865665339586),(821,1121513962409213999),(822,134156190974157),(823,75264598352504175667159193),(825,106115490054193),(902,121510599205058),(903,22747117196209120167835544620592000554874899259409),(904,292764765259038737),(905,4058747620858488348719),(906,9150593986187708997784),(907,1094503917638443206),(908,436897547735801887),(909,901179),(910,100617260687510),(911,12282380438),(912,8965991418767879520390),(913,544971292731129894),(914,616561847047798600645699436591),(915,15839617219),(916,111612913737874),(917,954878033860771985),(918,1058448728514674830),(919,114905475383328),(920,1094503916832973002),(921,1094478076094898346),(922,828762948696744083),(923,101167351095319),(924,481917598943272974),(925,123154966519841),(926,8965991420966902775942),(927,119311374639250),(928,1062978716488294539),(929,15772483792),(930,136905037242544),(931,1044962122311065775),(932,75263971064079190686351406),(933,1121523864993988761),(934,136905506832562),(935,15772434634),(936,106115221545120),(937,103914385440826),(938,136905573990601),(939,963850593868234838),(940,12953518240),(941,1008910230916694074),(942,864771402066083904),(943,1008886590141939808),(944,837749804301860922),(945,22655349597048064796086389838550660905331771834399),(946,123709890822338),(947,9150548936445525671993),(948,1040432131183337622),(949,9150593984536427307062),(950,9150593972441799458873),(951,14315123807345938333762),(952,486447588930183215),(953,136905506881720),(954,136903694680231),(955,106115422896282),(956,103366643826827),(957,37222177145713384563384185661644070929),(958,1058448728581857446),(959,1062978718233223343),(960,106115490054319),(961,136905506963634),(962,1062952874273341496),(963,1121520017039106242),(964,136905507012824),(965,127558450012336),(966,13758759057),(967,15503769766),(968,15503769775),(969,1044962120432017583),(970,126457662529566),(971,1089997560506671187),(972,128656685785118),(973,1526504750475257040275829137440370944053722151653155774478),(974,129208187216017),(975,927847088032440384),(976,15503745190),(977,927821796849270862),(978,436884901674221593),(979,1008892084880662555),(980,936849338075889809),(981,106114617491598),(982,842274297670213779),(983,14564270256),(984,116009685147786),(985,1053965469784858720),(986,544983387358937113),(987,544999332425170969),(988,517946946456313882),(989,544999333096251417),(990,133053792763968),(991,8633918497494601515146),(992,123709286916290),(993,1094477526070509718),(994,614082940190030743904358498321),(995,252231818252902425),(996,4058576456033222402062),(997,544965794031935510),(998,932341891634348167),(999,103908211359776),(1000,8523413684425008275478),(1001,97311141593120),(1002,1116998270905163831),(1003,136904768684240),(1004,544999332425162777),(1005,116562259992770),(1006,8670978634221530464400),(1007,4058747597217444741134),(1008,129207784136843),(1009,129207784038539),(1010,544971292731113504),(1011,15772434602),(1012,292766415130460189),(1013,1094477526070403222),(1014,851243555451494426),(1015,14764908605),(1016,16376488156),(1017,864757652734271518),(1018,1116999922856960055),(1019,4501523521823851372599),(1020,136355885498585),(1021,4058747597217511890958),(1022,252231819058208793),(1023,544965794837291033),(1024,517946396499173398),(1025,9150648023881182281830),(1026,614065412094059631109156380759),(1027,11745443982),(1028,8194393091590325737128096038125597),(1029,67705454253605976648499222),(1030,12953551031),(1031,851247403742085146),(1032,129757875929289),(1033,98410049232934),(1034,103908211294240),(1035,1117027414004564156),(1036,13724922589073960796212),(1037,128101225529400),(1038,134155184119995),(1039,905332938857906342),(1040,819738700904062999),(1041,1933520),(1042,1121520016837673154),(1043,9187573052624927842498),(1044,100615380688935),(1045,127005875183766),(1046,614074481251424093521228193824),(1047,4501528034769663123511),(1048,7121289985942547218454),(1049,684627416971264024),(1050,1094477526070542490),(1051,15839494205),(1052,9150422813659485626426),(1053,136905507045596),(1054,8523269561548874842287),(1055,977398780709625990),(1056,941312800562167822),(1057,133605831188693),(1058,436899747228549145),(1059,136905573982409),(1060,16712106200),(1061,6715398548333900587023),(1062,4538426008922577330220),(1063,1062952872662728736),(1064,1094498968359362743),(1065,8117112376369988698144),(1066,127007620407462),(1067,1099011915513651410),(1068,4501275802401184669725),(1069,1053922586415644778),(1070,136905507012792),(1071,136904701509808),(1072,869298094524833945),(1073,50582501416991),(1074,7674390518600959262745),(1075,481935742965375005),(1076,436897547668414481),(1077,436896997308620825),(1078,544988887064920134),(1079,8187928623),(1080,15503999174),(1081,9150404799260976144438),(1082,963872585577275478),(1083,396364600662482969),(1084,4058720588815631785998),(1085,4058720588815631900689),(1086,15570698321),(1087,396364600662482975),(1088,436897547735523353),(1089,136905506873557),(1090,53332219789341),(1091,14362984545),(1092,8966176068551893532811),(1093,1117015867252736089),(1094,15503999159),(1095,133606435250359),(1096,1349331213576545571999998492754861109274738717),(1097,544988887400054809),(1098,1049399193229869126),(1099,8929233021562488823895),(1100,463919145969901590),(1101,12953264273),(1102,1044962121035997319),(1103,41210266778777675712690397217735319584),(1104,128655075270710),(1105,101709188136992),(1106,127557309046929),(1107,1117021915238310102),(1108,869297544769020057),(1109,1094477526070378631),(1110,121509458231453),(1111,106115221397657),(1112,869297544366366874),(1113,127557241938065),(1114,114905475416096),(1115,1062978718233125003),(1116,1094478076094660755),(1117,16712106168),(1118,73450914385104509913620614),(1119,106114684551321),(1120,1089973376754573478),(1121,436899747295928345),(1122,1121530462130856089),(1123,12953551032),(1124,119303521927200),(1125,396364600662286361),(1126,1067482318531788994),(1127,549489737577488415),(1128,1099011912359174291),(1129,1094503917571203273),(1130,806211411226935378),(1131,289712427268365160154757873716),(1132,100617193570454),(1133,136904701575321),(1134,136904701657304),(1135,127008761127095),(1136,70126220951341723301773506),(1137,1040455772629418119),(1138,127008761307271),(1139,136905574113496),(1140,1089973376754573487),(1141,129207784562893),(1142,1121496923670519958),(1143,292766964886249497),(1144,436899747295649817),(1145,129758144512205),(1146,4538394489224220499982),(1147,3579024160510886158350),(1148,4058720589365723267086),(1149,837771247530205330),(1150,127558852821169),(1151,8707903640970076594321),(1152,67706967170390784600113296),(1153,391843957598208031),(1154,6912696367),(1155,50582501416989),(1156,9150512905444718657583),(1157,133606502310101),(1158,1121529913650503896),(1159,127558852821167),(1160,106114683740217),(1161,136905037242576),(1162,544988885588344857),(1163,2765597333179606227101846953855997553467056160),(1164,1121519462786408544),(1165,62266579616679824385261646),(1166,101167352135815),(1167,116560246309013),(1168,1099011914909532372),(1169,614085967227473240032035651616),(1170,901227),(1171,549497984585973839),(1172,121509995192496),(1173,1053945679448522926),(1174,1116992773347090489),(1175,6936818042713121456274),(1176,6936818042712114741386),(1177,549472143847866399),(1178,963817603619627037),(1179,876623),(1180,8188158031),(1181,1008927826257715356),(1182,127005405601962),(1183,274848985256260000613254037535),(1184,1094477526137757862),(1185,1040432681274515591),(1186,292766964349378585),(1187,1062963865631260704),(1188,127558852591655),(1189,927847088032055355),(1190,129757137608891),(1191,101167352135857),(1192,1062978718568767627),(1193,127558852591801),(1194,8670902039485310500896),(1195,1121515067424571552),(1196,544983389170819097),(1197,134155184070813),(1198,544998782669152281),(1199,1117025764334338265),(1200,7158129430352400441490),(1201,942190),(1202,1098999259719991328),(1203,106115422896298),(1204,75264192533105464797053010),(1205,53331682918429),(1206,16711876821),(1207,15839338695),(1208,133605831155925),(1209,65289816507427531120648328),(1210,1679897640080605218),(1211,15839338672),(1212,106115489857681),(1213,337594505451791288605611346778867823550496),(1214,133605831139541),(1215,522480786143371314),(1216,1058448728716075162),(1217,436884902009831455),(1218,127008761258150),(1219,8265100726655300206736),(1220,73450951463264434129584322),(1221,15034138703),(1222,8929061901822569136274),(1223,7933054826979652026503),(1224,15772360905),(1225,846779546028187787),(1226,1058449279075721355),(1227,549502383035179058),(1228,544988887064510493),(1229,436896997979717657),(1230,16712098008),(1231,1121515617918664857),(1232,1094478076094898330),(1233,16712032472),(1234,129207180558530),(1235,1089974476467519658),(1236,842273746773524627),(1237,136904768684215),(1238,7969822190145161576593),(1239,103366643761299),(1240,14832763085),(1241,15839584449),(1242,1058473470882119874),(1243,117269494144196338226946082),(1244,4543735175809403536546901261418632),(1245,136904701427878),(1246,436899747295928351),(1247,544971292261220377),(1248,113811668074550),(1249,792729752825897095),(1250,8633913992245169733770),(1251,15503851696),(1252,1090000317876617386),(1253,1008919573410086987),(1254,549497984585949210),(1255,941366133386502310),(1256,64986625718240449447542831),(1257,1094503917570965678),(1258,873796744135131270),(1259,8966135548799832473746),(1260,1040432681274695830),(1261,71032656976002389679415343),(1262,1040455773166289031),(1263,8670987639222433071242),(1264,1040450824424702118),(1265,1040455773166624934),(1266,614082944101267425730824110112),(1267,517962341498150943),(1268,1099001468609331356),(1269,128658296487983),(1270,13960159408),(1271,599233709660623285698221719582),(1272,8486511133003174240295),(1273,136904701657254),(1274,481918149437243418),(1275,292766964282294289),(1276,36876480744838482845556778),(1277,968374537145409671),(1278,113259361722383),(1279,8486511180284925698087),(1280,396364601467789343),(1281,15637799054),(1282,33249260505578484384784401),(1283,136905574121649),(1284,927847080649941007),(1285,8929021365024385925136),(1286,7158183480145401471146),(1287,15772385468),(1288,136355684122812),(1289,436899746691678225),(1290,8523413693231168675974),(1291,1094503917571063974),(1292,1094503917638443174),(1293,12416573610),(1294,127008760971335),(1295,121510397894802),(1296,9150287705671201398812),(1297,1044958822836748464),(1298,1008908581582118970),(1299,15772483760),(1300,1053944579668443311),(1301,136905507045564),(1302,96768768458791),(1303,1058470170803527855),(1304,136902151110816),(1305,114912791191690),(1306,11745239175),(1307,7158165463547868733606),(1308,963856087936147489),(1309,1062964424447901884),(1310,824250548479680542),(1311,15839207600),(1312,106115422945456),(1313,16241352734),(1314,53331683188765),(1315,128658095595687),(1316,129757943038137),(1317,58639839069350577686372486),(1318,53332219781149),(1319,129755392737456),(1320,8188157999),(1321,436884902009765917),(1322,1008925627905581208),(1323,16711811248),(1324,1094498966211616915),(1325,1040432130981437511),(1326,1062978719843827886),(1327,136905574113464),(1328,549502382296875034),(1329,8265105178570498179094),(1330,130299577360414),(1331,4501501009324950544426),(1332,123707474706593),(1333,85772310077578),(1334,100617126535307),(1335,932333644021956752),(1336,846779546229465235),(1337,136355684114620),(1338,129207381795003),(1339,968375087236792473),(1340,1058473471016042667),(1341,936845487637200952),(1342,128658095661223),(1343,85772309971079),(1344,8670843516337842946223),(1345,614083245963616306730040156192),(1346,869298093920854161),(1347,1094477526137757831),(1348,4095469951328406855719),(1349,544998782669103126),(1350,8634121186418619629703),(1351,136904701575352),(1352,136903694819512),(1353,11745444006),(1354,842270998262898835),(1355,842274297670353043),(1356,12282355882),(1357,968375087236792467),(1358,1040432681274720431),(1359,127005942538390),(1360,127006546452650),(1361,129205167055014),(1362,544988887400505376),(1363,15772123229),(1364,1013416031379914905),(1365,123708011577497),(1366,96768767647783),(1367,963870386016215063),(1368,67706708771828323725033504),(1369,8264843986837359870045),(1370,66498447197151379519078544),(1371,1008885483583037465),(1372,9150620988537844391975),(1373,3947868970543292342289),(1374,127007485984913),(1375,4058639521273291857951),(1376,3800421135787424604191),(1377,391843957598109727),(1378,97318524502158),(1379,292766964886265881),(1380,292766964819157017),(1381,968380582781444234),(1382,355810761995763743),(1383,15772287153),(1384,8188125231),(1385,1035951067785592879),(1386,9187573030082053603485),(1387,128656685785135),(1388,869298093920878737),(1389,1013416031648342161),(1390,1099011913835569335),(1391,463918595744325646),(1392,96768768458887),(1393,837770698042949747),(1394,963823652343128097),(1395,64684431138816591129526358),(1396,846779546229514387),(1397,1058442681200525451),(1398,70729798237268071574225031),(1399,136904701657263),(1400,1925328),(1401,614083245963616299582811922464),(1402,1067476268666970208),(1403,1094498968627724434),(1404,106114684526745),(1405,963883578142933039),(1406,71334334997112514364768288),(1407,106114617417881),(1408,1089998115900424375),(1409,127007083331729),(1410,128107333386434),(1411,133055269158998),(1412,16712097976),(1413,8966081495708430155833),(1414,601703543708413622981832966176),(1415,15772475568),(1416,544971293066715168),(1417,1089999766509469807),(1418,8523413689380864647334),(1419,16712040624),(1420,98417498316822),(1421,1053967119858139311),(1422,1053970418393022639),(1423,1035945569489346646),(1424,4464404830053214715921),(1425,9187523495984113320089),(1426,1121508470421913753),(1427,136905104048281),(1428,828762948562706567),(1429,1008923976020402319),(1430,5839020054),(1431,936861984002752590),(1432,11677851755),(1433,113811198918795),(1434,1094492919501873305),(1435,1058449273035358240),(1436,1117023007769747503),(1437,4361181109673914193995828025483295),(1438,15704997998),(1439,13892968583),(1440,927847088032530496),(1441,35726775368035473098413926975189286943),(1442,113812004266123),(1443,130301792436240),(1444,114361692979310),(1445,74958713915299984411197456),(1446,126457662529583),(1447,74962145275417769655590944),(1448,15772287121),(1449,4464503914743112024095),(1450,15570960529),(1451,16711803025),(1452,15034073175),(1453,128656686301306),(1454,100617059180686),(1455,100617059221646),(1456,128653330079772),(1457,16711876761),(1458,73146948904716231641186414),(1459,15704375326),(1460,70727916376600639638790176),(1461,614089894760530348848324468768),(1462,1117007066528940138),(1463,614085966268265081046186704992),(1464,15772278929),(1465,100617260572822),(1466,70727916376602838662045728),(1467,932324844908175390),(1468,529881862608148295450599219232),(1469,1121529913784582297),(1470,932324844908494895),(1471,130305953226799),(1472,128656685883470),(1473,121510598287392),(1474,15772024913),(1475,133050571538448),(1476,15839592615),(1477,16241246238),(1479,13960290480),(1480,11812020305),(1481,16617317558942212637571680940270551069),(1482,614092313091911058901106311306),(1483,113259429355567),(1484,15704121374),(1485,33550089836773760525639706),(1486,85772310036623),(1487,851216066855305233),(1488,569517707998579937309006938246),(1489,16711868569),(1490,936845489986158620),(1491,8121000024),(1492,41209840850638276919720558834623971358),(1493,1121499670972842000),(1494,5302083631),(1495,15704121411),(1496,60476293931022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087616,get4 s2087616 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087616 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad40bc824d0491 0x2d0c38d4b8d83b6 0x4b44e88ba315e6 0x2746028804f04de) (w 0x144c14a81750ded 0x5f410586f304fa 0x1afc32986f10d02 0x5d629c81a90dea)) (q (w 0x15740ba80d311d9 0x34c5c6417582f2 0x5d437c87e50d02 0x7cc55d81d903b6) (w 0x1b642ef84f70206 0x4b44fe89d10d2e 0x14422e804f04de 0x704115879a82eb))) (q (q (w 0x6a60ec82b50566 0x6a4105c1ef02b5 0x9720d4c46906ee 0x37c29c81a90416) (w 0x11a41bb86990c92 0x704115857c8353 0x7bc0ec82b50566 0x1a8420185a502b6)) (q (w 0xddc1bc837b0352 0x219c23484670d3a 0x184427b806b144a 0x192434786990d26) (w 0x18645cd871a8353 0x40c5d6820b88ba 0x13c137812d0352 0x5d40a9805108ba)))) (q (q (q (w 0x194e5d686d882eb 0x13c13781750d2e 0x18d20bac05108ba 0x9bc378c45d175a) (w 0x14402781750c5a 0x5d44a5868c82eb 0x13e027805108ba 0x2b0c028c24d0251)) (q (w 0x1764006882682eb 0xa3409080b10442 0x5d42ee4121932a 0x13d4425806103a6) (w 0x2d8a0bac26f09e2 0x3242d5848307e6 0x13c427a866b0cde 0x5041378711049a))) (q (q (w 0x1a140ef8a8e83a7 0x13d4388824d03a6 0x74e149814104de 0xe9424183f312d1) (w 0x209c25285e508f6 0x4142ec800d060a 0x32425989950242 0x17742f085e30ba2)) (q (w 0x13d42b6829303a6 0x4860ba826f09e2 0xacc15881f300a1 0x13c427a81410242) (w 0x1de42d6405184de 0x48610b8a8715ee 0x1e5c27284d50869 0x1b3459341758e02))))) (q (q (q (q (w 0x1c641bb89130e86 0x5d4259854f07e6 0xa4c27884f50ada 0x9a40f981410566) (w 0xa4c090866b04de 0x9a43d681410566 0x16f20bac26f03e6 0x20520e9c701132a)) (q (w 0x265438341df8282 0x25fc33545ab8b86 0x74c52f85290b56 0x484146820908fe) (w 0x7cc0ba80f903be 0x14413487ad0252 0x9bc02784f509e2 0x1b1456a86fc80a3))) (q (q (w 0xa4c2b78555053e 0x5bc0e0824d0456 0x76c0ec87110566 0x1840f981110282) (w 0xa945d540f984ea 0xaca07cc26f01f2 0x77e0f981758282 0x1a1a028c05101f1)) (q (w 0x204207cc76b166e 0x284429988ad0fb6 0xdbc38285670ad6 0x213a115c2a50daa) (w 0xa9411583fb0036 0x50413784f109ea 0x1ba4152858c8037 0x9bc02884f50036)))) (q (q (q (w 0x76c11b83e28037 0x1840f981410ade 0x15bc2ac80f88457 0x50415282b50456) (w 0x27940f9811104ea 0x2d1a07cc14103e6 0xa942b787850ab2 0x17442f383fb04a6)) (q (w 0x162a07cc0f90bba 0xad412687ad0242 0x7cc07c8141054a 0x4845c3422b84de) (w 0x8ac15282650f5a 0x9bc028801b01f2 0x283c310401b88be 0xfcc46488850876))) (q (q (w 0x3e60a0871080a3 0x13c45b18b9f00a1 0x119a028c26f0282 0xe0422285a307ea) (w 0x2142be817706fe 0x27dc14d8085853a 0xb7c17c83de8457 0x16840038587074e)) (q (w 0x42401f81af0b22 0x69c0e0828f135e 0x5ec2ac8b2d03b2 0x76c2b7816f02fa) (w 0x504064824f13ee 0x1e03081f304ea 0x1a0c323825d0c1d 0x2e7c003417b8282)))))) (q (q (q (q (q (w 0x7cc02880f902f6 0x6c0a0826f01be 0x24342f240078a72 0x10d42f085e3074a) (w 0x1462b684f509e2 0x15bc2ac89a30bc5 0x110444283f300a2 0x9bc00385cb01fa)) (q (w 0xcda003c01b0282 0x177430d8711049a 0x6c0a0826f000e 0x18640f9822a800f) (w 0x193c36d89fd0bb6 0x1460a086d70d6e 0x1bfc32c80850c49 0x94c12789f70da6))) (q (q (w 0x1840f9814101f2 0x3e60a087c5010b 0x5ee2f389990b95 0x1c49180f90bba) (w 0x6c0a0826f00a2 0x187c2df8620800f 0x119c38c844106ee 0x13d42788b6307e6)) (q (w 0x972028c14104de 0x258c32b86230dfa 0x1440ef82930242 0x9bc0f9823501be) (w 0x9a43d685390282 0x1c641c08b9281f3 0x2b3c5d241af87f6 0x18841fd871906ee)))) (q (q (q (w 0x21420e0c4f10c4a 0x1c2c38287090902 0x119c1d083a507f6 0x70407e8441086a) (w 0x5042b684f509e2 0x2dd44a885c48383 0x1894311821716d6 0x9bc0e089630282)) (q (w 0x1bfc32c825c8383 0x704220846707f6 0x9bc0f9823501be 0x202438841c18282) (w 0x1014201837f0b46 0x186c220846708d2 0x1aec37386510dde 0x9bc0f980f90382))) (q (q (w 0x13c409440f98282 0x1cfc56e412989ea 0x258c2f2852f0ee6 0x2d2c13487ad0252) (w 0x3e42ee85cb0882 0x97207cc14104de 0x193c11a80df0a72 0x50413781f30db6)) (q (w 0x4a40d786e28253 0x1b6c2ed861903e6 0x3e436b86b70c9e 0x504137801b000e) (w 0xb5c16884a4800f 0x3e60a0893e8037 0x4a6233842d1401 0x6be3b9841d070d))))) (q (q (q (q (w 0x1a0e0c3f31109 0x50415a41df96ae 0x139415288fe8457 0x94c3fa87050e12) (w 0x13d427881cd0456 0x15645b641cd84de 0x8de1fd838f0ade 0x8dc127c5a90add)) (q (w 0x7360648141039a 0x1c141528b3911fd 0x3e412987f509ea 0x7bc55c81da846f) (w 0xdbc1c7815b11fe 0xb7e36a8709054a 0x156416f83fb0251 0x9bc0e682370ade))) (q (q (w 0x2dc434341298282 0x2a9c4de41cd89e2 0x7342b785590d0e 0x9bc094876b054a) (w 0x8f2094c1df000e 0x2af20e6c2b50396 0x8ac27a86e903de 0x1bac1c7815a846f)) (q (w 0x15bc15a855903de 0x1d9c11b814105bf 0x77c003826f0252 0xcde0a0889e8253) (w 0x13c407c82531009 0x9bc19b856d09ea 0x1a2c4bd85b6866f 0xb7a19bc141066e)))) (q (q (q (w 0x4a419b8767046e 0x1c0a0826f03be 0x16b457b412988be 0x2d9211bc217150e) (w 0x99411b42df854a 0x1c1219bc107020a 0x2a942e3437f954a 0x2321bfc37f1286)) (q (w 0x2b9a1c0c38f006e 0x81455e4387820e 0x1394067885a87c7 0x10ec2b4856b172a) (w 0x41408382a506fe 0xfd627884f504ca 0x74c27284871119 0x85c10a847f1422))) (q (q (w 0xa945be83f5051a 0x2320e9c4f509e2 0xfcc08c846b06ee 0x33c03980f501da) (w 0x99408282df0066 0x2d92046c3370282 0xa3423f8217042a 0x9bc0e9808d054a)) (q (w 0x10c1c0408d8282 0x74e3d6810900de 0x74a16fc00914fd 0x77c046804f04ca) (w 0x74e02780070252 0x3d407683cd123d 0xcc067891d0703 0x1eb4559837e879b))))))) (q (q (q (q (q (q (w 0x2bdc4448a7c86ff 0x1c221fac2171282 0x2d3c4a8440396d2 0x13c45be837f0806) (w 0x258c2e1437f89ea 0x14b42b74237846e 0x100c27289508807 0xf341bf823707ea)) (q (w 0x2340a0826f0f5a 0x13c0ef81d304ca 0x1e22f8129000e 0x23614689950e79) (w 0x2474124801f0701 0x262c003401f819e 0x24005810e800f 0x74e5ab845e8253))) (q (q (w 0x14a0efc3cf1091 0x1c22f814116ae 0x8de053873480a7 0x1d8436681f31575) (w 0x4c16989df0bb2 0xdfe16b800d0022 0x23021c0c2691649 0xf362a787730332)) (q (w 0x23040c3872f0619 0x4a41e683f30762 0x43c023804d0e52 0x2172094c269046e) (w 0x91c12482230332 0x5402b812301ca 0x115413483cd08fe 0x9240cb80ec80af)))) (q (q (q (w 0x4a402b80b10196 0x5041bf838105d2 0x117c1378b5704d2 0x15e0298007009e) (w 0x174c30881f304b9 0x1c6c0a086490d32 0x14e413780df00a2 0x14c22f8b57046a)) (q (w 0x1a72028c00700ae 0x16a42b784f112aa 0x1a8406483fb04a6 0x14e0a0882d0cea) (w 0x1fd459c88ff0e09 0xa4c07c84f504a6 0x15e081814103a2 0x1a14343838f0391))) (q (q (w 0x245c27a84f100ae 0x504137815100a6 0x54413780530e36 0x2140bd405388be) (w 0x504137844f1246 0x14e22f805302a2 0x74202bc0b90f51 0x200c3b140858282)) (q (w 0x9bc27a8b390282 0x3e60a0876281cb 0x15c403381ab03a9 0x9242ba817702f2) (w 0xa5c14a82b5049a 0x10fc1c140678282 0xf7423383b50622 0x11ac5d38b2d07b6))))) (q (q (q (q (w 0xb34033412387f6 0x10fc19a8439174e 0xa0423381710356 0x31c06182470412) (w 0xad412681230172 0x3e4041810302ea 0x13c42b683570282 0xdd407283fb04de)) (q (w 0x14c13784f509e2 0x19e003815100a2 0x1c142f388ff0c49 0x39627a86d51672) (w 0xab407283fb0b31 0x40c04282930532 0x13c41ba806703e6 0x5440a0826f09ea))) (q (q (w 0x19e003805100a6 0x15bc2d480b91719 0x2161fd814100c2 0x1ea2072c141049d) (w 0x9bc04285d3071e 0x2161fd80e50172 0x7cc2e9838f1691 0x9bc350808503de)) (q (w 0x14c0a880670e36 0x1e22f800700a2 0x1b7425982710e95 0x117413784f709ea) (w 0x13dc22e890880a3 0x14e0a0881504de 0x14c0f98b970bb5 0x117413784f700a2)))) (q (q (q (w 0x19143b94051800e 0x19e5d1800680a7 0x2b32042c0510add 0xdbc2b589891572) (w 0x117437186d50526 0x1c2c2ac870904de 0x19c00380850aaa 0x28ea072c1410566)) (q (w 0x56c4bb80c5054a 0x7bc0f9836f0bce 0x2142ac870901ca 0x1174371814104de) (w 0x39600380670daa 0x1c2a07cc1411719 0x3940428555166a 0x8aa072c00700ce))) (q (q (w 0x139457e412384a6 0x7cc59785db0736 0x2e042ac812303de 0x1ae40a082530ade) (w 0x11742aa891a8247 0x9944d6412981a6 0x19f4094856e82e3 0x1742091c45d0246)) (q (w 0x23e41bb837d16a2 0x94c2b785590d0e 0x9bc0358141056a 0x23e45c8853c8253) (w 0x2d1c08880c482eb 0x14a41198567053e 0x5ee1498275091a 0x5d20d5ca730a59)))))) (q (q (q (q (q (w 0x1ac29c814102f6 0xab42b7855903e6 0x48c09481ef03e2 0x144072826f000e) (w 0x394091806b1762 0x4a6137800700a2 0x1fa0bac2d110e1 0xe5451d817b85ae)) (q (w 0x50458841c992ee 0x56c15281c883a3 0x156434380c509ca 0x7bc0f985d1010a) (w 0x50409481d10566 0x394091853908ba 0x316137800700a2 0x2cea094c3bd0355))) (q (q (w 0x3140428129054a 0x39429c812300d6 0x146003826f00a2 0x9bc27b8ba30dc5) (w 0x1c6c34940c588ba 0x1a82091c45d01cb 0x3140918067175a 0x19e137800700a2)) (q (w 0x1b742b78b7f11fd 0x2a0c081820b15a2 0x11740a086930d72 0x31643782930a72) (w 0x31443781d10cf9 0x8144bb40c588ba 0x115403f82d7115a 0x1f3c091c4e50ad6)))) (q (q (q (w 0x1ac47b82530ba6 0x157434981a90cea 0x50413780c507a2 0x21bc13740c588ba) (w 0x1ac2b680f88253 0x48c2e940f98d26 0xf4414980f903e6 0xe540bd82ee81f3)) (q (w 0x13940ad85d312ee 0x3e415981ef03e6 0x6a42aa869f07aa 0xf44069845d0282) (w 0x19c06280850aba 0x1e137800700a2 0x1c9446d85470acd 0x9bc27a86f315ea))) (q (q (w 0x117c37c856f0526 0x2d5c2ef4051800e 0x1be422f826f13ee 0x1be2028c00700a2) (w 0x1c028873b03a6 0x13d41f186f280a3 0x1c442ef80678ade 0x14e4003826f0eda)) (q (w 0x1dec19b8a10810b 0x15bc29c8af516de 0x1d7a062c26f173e 0x1eb400f8af512a2) (w 0x1ecc0628711049a 0x9bc02785df0ade 0x1c028845f010a 0x1d7c10a8ae8803f))))) (q (q (q (q (w 0x247400a4051932a 0x19c13740858ef2 0x7c062c45f00cf 0x31439d401f800e) (w 0x1d7a00fc007003e 0x2b52062c107020a 0x177a07cc6c104e2 0x9bc3b6871116e2)) (q (w 0x2dca091c5590dea 0x48c10b8051019e 0x1bdc13a875b01f2 0x1c2ac86f50aaa) (w 0x48c13881ae80a3 0x7c02885550dee 0x32c0844123800e 0x85c5b9828d0ef2))) (q (q (w 0x1442aa86f70246 0x276c40a8007003e 0x1c13785590dea 0xbf2028c45f003e) (w 0x135c2b588ad0716 0x31457b807309a6 0x1b04146828b020a 0x1a043b689028247)) (q (w 0x3e409182170412 0x15643ad86f70dea 0x117c13a86e50aaa 0x144099873b0c3a) (w 0x1bda00fc007003e 0x1ecc0e786f313a6 0x15bc34b810309ea 0x274c40b405184de)))) (q (q (q (w 0x1ecc57a86f30ace 0x1cea07cc56f09ea 0x144372406780ce 0x1a5a028c007003e) (w 0x24642ef41238e1e 0x9bc13487250246 0x9bc028868101f2 0xaca028c007003e)) (q (w 0x9bc2b787b313b6 0x19c0288293000e 0x173c0ee4051800e 0x14422f406784f6) (w 0x1c00f86970aba 0x117443786d8803f 0x146003826f003e 0xad2029c41700a5))) (q (q (w 0x129a029c0530eda 0x23207cc1a1032a 0x2772062c6c1018a 0x1bca091c4810312) (w 0x1d6c06281230ff6 0x13dc02981330c3a 0x9bc22e86d900d6 0x1bd42aa86f70d2e)) (q (w 0x1a0400f80510ab2 0x47c07b4053800e 0x1fc401b81a10436 0x28ec1d485330a4a) (w 0x56c4bb841505de 0x177c2728a270f1a 0x31636081ef03e6 0x1bd40628b3500a5)))))))) (q (q (q (q (q (q (q (w 0x1442aa85590dee 0x7c137804f0d2e 0x11743294051800e 0x144003801f04de) (w 0x7e01b80ec800f 0x28aa028c5530c81 0x13c4492405396f6 0x5ee1298812818b)) (q (w 0x5f40bd81d70515 0xbec31e84f502f7 0x23fc31e41a98c7e 0x6ae31984f514ca) (w 0x3140d4864112c6 0xad40a5873b0c16 0x18a4118864304a6 0x6a6003862b000e))) (q (q (w 0x28ac274899f1091 0x6a431641af8a5e 0xd3c2b441a9800e 0x267c28a85290ace) (w 0x19041048543074a 0x9a43d68085042e 0x85c49541c98c66 0x73c20d8640839f)) (q (w 0x7220e8c63f09e2 0x21410b86410aaa 0x18dc31982690f5a 0x33c06585b4810b) (w 0x1ccc10b81b716e6 0x28445328962819f 0x74404280cf0c82 0x6a431680070c52)))) (q (q (q (w 0x15644374085800e 0x6a631f845d0c6a 0x13dc31981af1715 0x18f20d7c45d0c6a) (w 0x155432082fb02f6 0x6a40d7864310de 0x18d427b862d0c56 0x13dc4b1417b88ba)) (q (w 0x33c320845d0c6a 0x214316817b0352 0x18fa042c0070c52 0xe6c51d40cf818a) (w 0x1734067815b09ca 0x2140f981ef0c66 0x1b8a042c0070c52 0x3da067c67d04a6))) (q (q (w 0x294c305417b8166 0x190c0a58b108353 0x18fa0d7c62b0c16 0x10402e41c98ab2) (w 0x10628280950126 0x8c414982a5035d 0x214003862d000e 0x6be3f1842680bb)) (q (w 0x1041c788910c69 0x7c40f985cd006e 0x190c1fd81a903de 0x18ec305814b0462) (w 0xa4c31b86270c62 0x13c0038629054a 0x106003862d010a 0x9240cb88c901e9))))) (q (q (q (q (w 0x182c0a5844104ca 0x104069862d054a 0x174042804f000e 0x18d41f2859a8083) (w 0x1c6c31584f70356 0x1fa2027c27502a2 0x94c027860b0296 0x18a431582310c86)) (q (w 0x244a027c041000e 0x6b44fa405d89ce 0x6a61078996810b 0x52c39d81ab0c15) (w 0x18a438d82311752 0x10413a8151000e 0x2a2411c404f809e 0x1cea0d5c253041e))) (q (q (w 0x6ac3158ba916ee 0x18fc32182fb0c82 0x13c411886350c7a 0xa4c13a84f709ea) (w 0x9d40a8804f0e36 0x13e00386290082 0x1a629080690a45 0x1c31486f1009d)) (q (w 0xb4c4ef40418082 0x1fa027c2d70022 0x74627281ab91e6 0x18e20e9c6c1088d) (w 0x197a003c0070082 0x1abc358855915a2 0x75656886ae8083 0x149c57b80a90519)))) (q (q (q (w 0x184c152823f0412 0x1ad41fd85a9026a 0xf5c0be86ab09be 0x1a3433b862f0192) (w 0x75e2aa86b30aba 0x184c09a81c11091 0xf5c029852f0ea6 0x1264257879c80a7)) (q (w 0x1ad41fd85a907ca 0x1acc0eb847b00a6 0x3245ac855d0aaa 0x5f427a862f0d56) (w 0x14e0ea86770d5e 0x12640f784af144d 0x28240e8847b03b6 0x13d402986a908ba))) (q (q (w 0x10433b86af02fa 0x1ac2029c0070cbe 0x706003865f018a 0x75e2568b190a4d) (w 0xd220f8c5730515 0xfac1778527117a 0x25f4091887105fe 0x1a942ae845f0d1a)) (q (w 0x2d042aa86b30902 0x82e0bc8a1c8247 0x70402980070245 0x8ae28986b28247) (w 0x239404681050eb9 0x4d43098753132a 0x144c35a83fb0b52 0x1574359868d0902)))))) (q (q (q (q (q (w 0x1aa406486a50aaa 0x267a046c67708ba 0x8ce35288dd11d6 0x11ec28883b307b5) (w 0x1aa406483a50466 0x18bc046867708ba 0x1aac02981c10246 0x14c0e0822b000e)) (q (w 0x279c33b408d800e 0x23435a83fb0c5e 0x1aac091845d0d52 0xbc40eb422b800e) (w 0x12041ed83dd0742 0x1ad41fd822b0d66 0x117435480c9011a 0x19dc35581c10246))) (q (q (w 0x14e02980070c5e 0x22ea046c1130d51 0x2494358411384d2 0x10600380408247) (w 0x75e560832d0e9d 0x197c35784f50f79 0x152a119c0070457 0x5e425782450a36)) (q (w 0x75c23d849b092e 0x18bc17a826909ea 0x1c32f808d0d4e 0x1fac346408d80a6) (w 0xddc02b41d78aba 0x281456f83dd0baa 0x1abc17a865f09ea 0x1ad435386ab07f6)))) (q (q (q (w 0x104119808d1412 0x1c32f80530d5e 0x15e0ea865e8083 0x10435480d303ae) (w 0x10600380530466 0x23630981350b51 0x44a02bc00700ad 0x4d430941138a5e)) (q (w 0x2e43a9808c83ab 0x1aa412387ad0242 0x9942ae868d042e 0x15c08986b507f6) (w 0x1174354862f0456 0x1c02986ab0082 0x15e11680528083 0x172046c4eb1225))) (q (q (w 0x153c20e899f0fb6 0x15c0e082690966 0x10402980070d4a 0x1acc3cf896280af) (w 0x250c50a405d800e 0x10402e848100a6 0x17602982650382 0x14c02e80d31055)) (q (w 0x1eb452e405d8082 0x16e426c833b0eba 0x44e4a1865f12c6 0xe9424187370a2d) (w 0xfec089847b0aaa 0x1acc35a845d0d52 0x1040e0805d04ca 0x1c355805700a6))))) (q (q (q (q (w 0x14c02081c1111e 0x1bb42a986ea800f 0xa8413588608083 0x15e306870880a7) (w 0xefa02ec26b1481 0x2b5c59e411384d6 0xfec1ee412184de 0x75e13587588383)) (q (w 0x23f2115c1ad10b1 0x8b613582c5033e 0x8ce09a813f0b95 0x1c0211bc5590e11) (w 0x44c090424f8ab2 0x1d640034121800e 0x9ee259848884bb 0xfc214ac2a10419))) (q (q (w 0x39c0d242ad87e6 0x39e0c3882b096e 0x52611981490b99 0x1ce2033c1ad00cd) (w 0x156c03382930ce6 0x1c6c4b5861080cf 0x4b4101815b06ee 0x1c090825d02aa)) (q (w 0x8ce2ae862c834b 0x1b7417dc4e51365 0x4840d284f709ea 0x203a0d2c00704de) (w 0x1f7415f82fd834e 0x76c0e989f0861b 0x157418681ef0576 0x1a5c340860d09ca)))) (q (q (q (w 0x18e407d86d909ee 0x27f40d286970c3a 0x48412e815502be 0x1c135800704de) (w 0x3ec089800681f7 0x44e098861c81f7 0x64c0d2c199144d 0x48422f80d30492)) (q (w 0x3ee00380fb04c2 0x1a090c3fb1499 0x110430541d38c1a 0x47c06e80f283b7) (w 0x6e43f88009001e 0x1f6c24284dd0a66 0x56c52e81a306ca 0x13944538b0f144e))) (q (q (w 0x2cf4027c45d009e 0x1c1358203057e 0x9ac1df81d301f6 0x48431040dd800e) (w 0xafa02bc0570c7e 0x9ac1018a41009e 0x9ac4578057009f 0x374306826f09e2)) (q (w 0x2aa02bc00701f6 0x3ec22e8057077e 0x21202bc00704d6 0xafc37a86970526) (w 0x80c306804f1482 0x18e413588af0f4e 0x1c13780fb00ae 0xa343bc8108809f))))))) (q (q (q (q (q (q (w 0x56c1bb896a80af 0x15741e88611010b 0x1cbc0ad40dd8ade 0x22bc0a480dc81f7) (w 0x187a06ec2611482 0x37427a8317010a 0x39c13088af0292 0x984101826f058a)) (q (w 0x216003889b009e 0x39c34b89050de5 0x98410181d71482 0x2143348007009e) (w 0x13e13088ae800f 0x2162aa855d0d3d 0x3760a0813b0be9 0x17aa073c71b0be5))) (q (q (w 0x17ca08fc141029e 0x155430341218aba 0x75e2ae867483a7 0x2f42b783fd0b51) (w 0x230215dc6a904bb 0x274c0c38b0f0336 0x2042186c56b054a 0x1ac418688ad0712)) (q (w 0x13d427885b90d5e 0xff444286130576 0x17d435486a501ba 0x11840e380070c5e) (w 0x98c1a142bb88ba 0xcd6153880c861b 0x230219bc2170e3d 0xd260c384bb10ba)))) (q (q (q (w 0x1d0a1bac8850c35 0x974073437f895e 0x39e230888b06ea 0xafc160820102cd) (w 0x39c151825f0583 0x117419a830d08c2 0x39e23081c7000e 0x18dc2f581db1089)) (q (w 0x11740e3800701ce 0x17a2073c461066a 0x182a0edc13b026a 0x5160ed85eb028a) (w 0x71c003833501ce 0xbec31040e788c2 0x13c427a88850c3e 0x1c073845d1116))) (q (q (w 0x5141868461038e 0x39e23081c7000e 0x39a0edc4e50f09 0x1b8a073c2bb066a) (w 0xb0215dc5fb080e 0x97c23081c7000e 0x12241f6852085f7 0x66425b82491182)) (q (w 0x1414283815b0ac2 0xa8c23583770406 0xbee443825f05f6 0x56c1b784070c09) (w 0x25ac1bb82030a0a 0xbec51082bb0646 0xc3423081c7000e 0x146028863e85f7))))) (q (q (q (q (w 0x22121bac5591399 0x98c1c0c643080e 0xe042f542638bd6 0x71c00382fb0c16) (w 0x182c131834308c2 0x11840e3800705f6 0x11840e38007028a 0xbee20386a084c7)) (q (w 0xdf42f384070b91 0xd0e23384690576 0x11aa131c33504c5 0x68435a840710fa) (w 0x3742fa82670336 0x18bc23081c7000e 0x2d021c0c0e704c6 0x8140ad86b10ab2))) (q (q (w 0x11ac1bb837d0baa 0x1c31780dd0d4e 0x1dcc3de438388c2 0xe0c1f984070d6a) (w 0x98c3cf85f50702 0x11840e3800701ce 0x1a5422e869281cf 0xbee17d85f284c7)) (q (w 0xe0609f814d0bd5 0xe042e6813b0b91 0xe0e12f87588703 0x1dcc4b884c30851) (w 0x139452e438b90ba 0xece01187c28763 0x39a1dac15910e9 0x35c2d643bd8556)))) (q (q (q (w 0xdf42f243bf81aa 0x157434943cd8dc2 0x29040c9824887ab 0x61c0cf84a687eb) (w 0xb4c19d8014880b 0x10b611a8820882f 0x29c21dac3b502a1 0x155441744458146)) (q (w 0x113e09e8710888f 0x6a21a4c2670691 0x13c403341a98aaa 0x8be5d3822e80cf) (w 0x261a24bc13512d5 0x97c1fa449985d6 0x129616a852087eb 0x1df226fcb2d0d75))) (q (q (w 0x85400a451182fe 0x6343d0883c8a2b 0x152e51e863e8a87 0x154e38384ed0e05) (w 0x1b622b9cb1f0dd5 0x18e22c3c6f309e6 0x44e0a485df0226 0x2c020a4c12f0c39)) (q (w 0x4bc311458b84be 0x7d441e458d8c0e 0x984162459184be 0x166e27786dc8b33) (w 0x168634b855b0de9 0x2a6a2d4c8290935 0x1b457545ab842a 0x37408f862e8b6f)))))) (q (q (q (q (q (w 0x1a340a785f28b73 0x171638e87c28b87 0x173e10a871d1351 0x1b8228ac5150519) (w 0x15743b045d98aaa 0x2c40a980ec8c4f 0x7560ea862e81db 0x149231dc25b0e21)) (q (w 0x157434643a98752 0x52c0a0860a8c93 0x16d20eac1d50ca3 0x50431a46538282) (w 0x50431e46578d4e 0x194c3ae46698d5e 0x19ae15285148ca7 0x19be11981410c91))) (q (q (w 0x1b82339c55d0d41 0x13b4358469585ea 0x13b442d46998d5e 0x1a5438146c58b7a) (w 0x29b234ac48307ba 0x13cc34946dd83f2 0xc84079469b8d36 0x166c3804321863a)) (q (w 0x130401d832a8b37 0x13b427986de8077 0x13b431f459b8b36 0x5b455a46e78c7a) (w 0x1bc60538a5882db 0x1aa21b3c3670679 0x139426e46fd95ca 0x1c660c888e28e1f)))) (q (q (q (w 0x7aa38ec18b15d9 0x130c4d547258336 0xea629983a88987 0x864394c3ab0a4d) (w 0x1cde12688008e6b 0x13621dbc42d076d 0xad239cc347069e 0x944388473b925a)) (q (w 0xb5400989d68e23 0x139403f473f85ae 0x1d663ea86768ea7 0x172e09e81330b95) (w 0x233a3adcb990c69 0x218c31c47618742 0x1dae37a89cb0ec7 0x2adc31c477b8686))) (q (q (w 0x1b621c0c3810bfe 0x50435846578cae 0x4e42ff477d8dea 0x1df63be863e8f0b) (w 0x184c2fa812f0c5d 0x18fc09986208f2f 0x1e7609c85e88f37 0x1ac23cfc2031461)) (q (w 0x24ca3d3c6a709de 0x6341d747ad8412 0x92c03887208f7b 0x5c606981708e43) (w 0x1aba3e2c34b1251 0x26c23f5c6a709e6 0x97c3c047f58696 0x1e7e096879e8ff7))))) (q (q (q (q (w 0x200e00580a31741 0x233c3ad4805843a 0x202605188fa8eb7 0x1e72407c26d12ad) (w 0x16e4233479d8266 0x204e0fa8a309023 0x1bd4198843b0ec5 0x23c431a47638db2)) (q (w 0x9ac3a848178bf6 0x208613a8b3c8ea3 0x1bd430e89cb120d 0x18740998638904f) (w 0x1d6a414c1d50d56 0x1bd2415c27507a2 0x27d2416c6d909de 0x9d41e88437098e))) (q (q (w 0x186436f829901fe 0x94c41e8686898f 0xa640ff82b1049a 0x284c31087090bc6) (w 0x9bc41684c709de 0x10ec41087a715ae 0x131e06980868533 0xc8c309482f800e)) (q (w 0x116414c43238d62 0xa642cd88208533 0x2e43b083f08533 0xf44067867d047a) (w 0x20f60bc863504ea 0x1b6400382bb08cd 0x12ac3c9883c908b 0x116442282ff096a)))) (q (q (q (w 0x20f42cd80e4907b 0x9d421d86a7115a 0x7fc58140e58532 0x284c2f188ad107b) (w 0x208456b84ef04de 0x11643b580e50532 0x166c2b740e58876 0x9d41e880e50533)) (q (w 0x16e441e800681cb 0x20f622c83e50ed6 0x3ba422c1ff12ed 0x275a425c0b1019a) (w 0x20ac1d0884b02e2 0x22b401c883d0912 0x9d421d876b0b72 0x39441483e5025a))) (q (q (w 0x116441740e588b2 0x20ae272897682e3 0x115a417c5870add 0x2624240834f12fa) (w 0x157c3b08856907b 0x20bc2ae843b1312 0x3942ae84590c72 0x20be174893a8ec3)) (q (w 0x10ec27288b51045 0x215e2ae88ce909f 0x213e072884f0ec1 0x211242cc06d0ca5) (w 0x1d842dc800709ca 0x20a422a845305de 0x394427845907ca 0xfb4404874c81cb))))))))) (q (q (q (q (q (q (q (q (w 0x3964ce80e48ec3 0x28c1f884a3075d 0x115c42183a9043a 0x202622c81fd0f8a) (w 0x20241378ad71041 0x200c293480984ea 0x9d4404848913ae 0x1dea401c459105e)) (q (w 0x81c0fe8113000e 0x200c1e284570f8a 0x200e22c80e50876 0x115c1e288050751) (w 0x9d4401883d0fea 0x1dea401c459105e 0xb0c096815902aa 0xa9c22c843b03fa))) (q (q (w 0x14920aac0e51006 0x36405189b30abe 0xbfc1f884ab0052 0x1dee22c8007096a) (w 0x157c051896f07e1 0x122429089d70a4e 0x1d6a3bdc8ad0ef6 0x10ec0aa877b0742)) (q (w 0x9d41e8880301ca 0x22b4101882a82ab 0x39440181550eb7 0x210c2c8848882ab) (w 0x11640fe87c508ae 0x9bc1de876a8b23 0x164622c843b0b22 0x8242ae80ff04f9)))) (q (q (q (w 0x115c51d83a90526 0x16443fa84e51046 0x5540728459105e 0x164419a81548b23) (w 0x1d92072c99d01ca 0x1fd422b4155881e 0xcd607283c902aa 0x103e35388c30bf5)) (q (w 0x10ec40889910ed5 0x1054456846d07e6 0x1646072833508aa 0x39421d8155104d) (w 0x554228876282ab 0x1d8e3fa89a482ab 0x15e20aac0e502aa 0x10ac2c8800703fa))) (q (q (w 0xf2422b834b105e 0x15e60aa846101ca 0x4b43b5c9790701 0xa9c1f9843b08ce) (w 0x15e40aa80e508c2 0x15e422a84150b22 0x22b419a415581ca 0x39607281550826)) (q (w 0x157c26c83750d99 0x1ae429086330206 0x39416b82d505a6 0x219c31640e58876) (w 0x17ac0a1860a82ab 0x5520a1c7970f3a 0x184434e86930876 0x1f7c33b433581ca))))) (q (q (q (q (w 0xfe2209ca090d5e 0x7bc39d43f99326 0x1b6415d840e8af3 0x164649b86f4881f) (w 0x270a3bdca130b99 0x24dc34e4797831e 0x13425e479d8d26 0x1ac23e2c7331342)) (q (w 0x3a433b47df926e 0xaba074ca090d5e 0x4142d642af925a 0xc1c0c784ac9007) (w 0x264c25e83f89013 0x12f6083880287f3 0x170c5584803851a 0xa4c50645c38d2e))) (q (q (w 0x2b72408c2b103de 0x1b621e7c3c5079e 0x52c5c14817902e 0x1e72410c6970c22) (w 0xf24402479d81ca 0x1fd422b83c50752 0x1e7422c882f107a 0x20163e9882a878b)) (q (w 0xf14456862d0282 0x19d43ce868d04a6 0x39422c86970d42 0x209e09f8a128ceb) (w 0x1e7433a875b0789 0x13943e78a2a878b 0x20840a58773049a 0x52e34686970c22)))) (q (q (q (w 0x1154456840b0ea9 0x1834297814b0ceb 0x39422c879d078a 0xd2c1a789468297) (w 0x12dc546873c878b 0xa4c50681b10306 0xea415a82b103de 0x19941e284571086)) (q (w 0x1a9c067856f15ae 0x11640a588291702 0x125e1bb8496878b 0x178c10284b70a0e) (w 0x24dc31f86f51426 0x11644148b610876 0x2e042b743c5878a 0xd2c41785ae8ccb))) (q (q (w 0xf14244897d08ae 0x51c2e643c588b2 0x16da0a3c5cb0c16 0x1dfc24c833d03fe) (w 0x22a2e5c4e51046 0x68c19e80450096 0x1c51384dd02d2 0xea42e582050506)) (q (w 0x208c51d84570932 0x11641784e50fea 0x52a045c8110569 0x11622c83c5008a) (w 0x5a634081410c55 0x63c40484b51519 0x178a1e2c2a507f2 0x7bc0f98b03124a)))))) (q (q (q (q (q (w 0x1c49682b515ae 0x16421e2c3c504de 0x7e4283837708d2 0x166c332843b0982) (w 0x11422888ad078a 0x5f43e344b58296 0x24dc31f87010c0a 0x172c49b86868b97)) (q (w 0x9bc003892d081e 0x114421d83c5096a 0xf16022814b115a 0x103e1528a3507f1) (w 0x12d608f87850c71 0xf141f2840f000e 0xf16022814b08a2 0x20aa207c4e50efd))) (q (q (w 0x103c00384b50af2 0x11541e28995067a 0x52c15288ad08a2 0x1f7c353433d808a) (w 0x7dc41385d4878b 0x17d225ac1b3141a 0x1c0be87590f8e 0x234c35784b504de)) (q (w 0x19dc355862f078a 0x10ec456833d0d4e 0x52c02282a508a2 0xcf62ac8604808b) (w 0x12d6151892f12cd 0x205a2bcc3ab0a3a 0x16422e5c6d90576 0x18fa1a1c5cb0686)))) (q (q (q (w 0xd841ae806b0662 0x7ac1378ad70cca 0x12ac1bb808905e2 0xaf425b8195114a) (w 0x83415182c102ce 0x52c02284590546 0x115c1a585ae8113 0x20bc044848912fa)) (q (w 0x9ac3c0408988b2 0x11404480070546 0xd0a044c4590296 0x10ec106812d02b2) (w 0x114151808908b2 0x52c04480530296 0x28ec4114053808a 0x1ce422b408989ca))) (q (q (w 0x20bc04442bd92fa 0x11640a580450546 0x114029875b00a6 0x14e1e481de808b) (w 0xd2c25f8a4910b9 0x14c4f484570ac6 0x19d402284590a5e 0x1ea2022c0450a5e)) (q (w 0x174c1cd85c301a6 0x13bc350862d10f6 0x1a7419886970d3a 0x1a4c19a8451115a) (w 0x14e02280e50876 0x1cca0a5c559124d 0x16ba0efc9a1009a 0x20bc22b834b079e))))) (q (q (q (q (w 0x11402983cf08b2 0x77c4fd81ba8583 0xb0415287c50e66 0x14e0228053042e) (w 0x18b427284971045 0x116434b80530c22 0x147c1f842c181ca 0x96c2f980d314ee)) (q (w 0x1d8c4b7807f049a 0x1a8402284e5100a 0x116434b862d0282 0xb0422a88ad01ca) (w 0xb0602980e50d1a 0x13740db83bf066d 0xaf422b834f068e 0xaf622c8045079e))) (q (q (w 0xa943e280d71155 0x11402982c1057a 0x17cc17d88f080a7 0xaac073826f098e) (w 0x14c22c86970c5a 0xaae21d80e5008a 0x1224251842b07e1 0x35439a89a904c2)) (q (w 0x20bc25a85790b56 0xa8c1e7821713d2 0xb0408e83828583 0xaac10b805308b2) (w 0x35c1fa411d808a 0xa8c08e82bd0f8a 0x14e02280530556 0x52a08ec1550d25)))) (q (q (q (w 0x1d8418f83f10742 0x22b420587730a92 0x1a7408e861108aa 0x1a4c029852f0876) (w 0x14bc33a411d81ca 0x14c27281148297 0x1a5c3288a130ba6 0x1a3408e814b08b2)) (q (w 0x14c072843b0d26 0x1dcc1e5824681cb 0x14bc10b8add04ce 0x45430680e4822b) (w 0x1b32022c04500a6 0x14842af893709b2 0xb5c16a82d30d72 0x13bc3844045808a))) (q (q (w 0xd6423440538dc6 0x286c12440e5886e 0x8c0f6411582fe 0x47610a8243002a) (w 0x18aa0a5c2d70949 0xf6c0aacaaf076e 0xaae16b87c083db 0x1b5c33e89030c69)) (q (w 0x18f44818684857b 0x240c2f842c18dd2 0x6640f342fb8bd6 0xcd615189a6863f) (w 0x2a3a046c3910119 0x1ac1b0434384d2 0xd2e0cd88e8868f 0x1bda1acc1410c81))))))) (q (q (q (q (q (q (w 0x1c303436188d6 0xf2e22e86ec876f 0x19021e7c53511cd 0x21bc37043f58276) (w 0x1acc09e8640886f 0x96c23187b688af 0x125e272853088c7 0x11e2251c14f076d)) (q (w 0xd9a0b0c1610842 0x2c3c2424367868a 0x56c1ca838f00fe 0x7bc0f985e509ca) (w 0xa9431144798a5a 0xe6c2348a3b0882 0x13945a886d106ee 0x6542f782ee894b))) (q (q (w 0x131e25d84a70992 0x181a264c45b0ded 0x117400386ed04ba 0x183438545318dee) (w 0x91408e82488a6b 0x1aca08ec1b302fe 0x7bc0fa8597102a 0x14440bf8a1b023a)) (q (w 0x179208ec1b30da2 0x14440fb81f508ae 0x476042852d023a 0x1d9222bc4e50a59) (w 0x1bda261c46d0986 0x12e424244a38946 0x1d94296807f0b1a 0x28442b5844d08a2)))) (q (q (q (w 0x1b4422b864108b6 0x4cc3118085054a 0x128e08e84a30c82 0x1b4450884c30ad5) (w 0x4743388479102a 0xd7222bc4a308ae 0x62c39644a386ee 0x130e1d08adc8973)) (q (w 0x130a2a4c2151529 0x39c35544c38a52 0x8fc10583de81cf 0x12fc50385068417) (w 0x163610789028af3 0x1e1a2c8c4bf0cb9 0x2d8a2c8c59108da 0xe442d745ab8846))) (q (q (w 0x26d21c8c2e905da 0xcc453045c3960a 0x15e423988488b97 0x1736118864288e7) (w 0x9ba2e9c1f904dd 0x12cc00d44cd899a 0x194649687588bdf 0x244a32ec7270d99)) (q (w 0x6c47046658f82 0x268c24344b38966 0x19d625f878911ba 0x1992380c1030871) (w 0x12fc3eb43cf879e 0x117414284028ccb 0x13b426282e705ae 0x106c36844038cba))))) (q (q (q (q (w 0x13e436686c50f12 0x4c364840309ca 0x1f6a201c00d0022 0x19d4332840312da) (w 0x1a0456485fe8807 0x13b437a441b8d56 0x13943938a3a89f3 0x13641a2807e8ccb)) (q (w 0x15bc4d1859a80ff 0x23a1a2c4030cea 0x100c1a289a3133a 0xd160d9808a811f) (w 0x1a9a39ac1650589 0x80439a40cf819e 0x11b433688248e6b 0xd14137454d8a9a))) (q (q (w 0x1ce60fc893c8cdb 0xcc04947558366 0x684076475980e2 0x264c5258757006e) (w 0x1d641c385070d7a 0x1aa451c812d03fe 0x186a076c12d15b2 0x1aa449a875b854a)) (q (w 0x7fc09680ed117e 0x5442cc80aa81db 0x1bf40ff88be8b33 0x1664076839d0dca) (w 0x18da076c1ff025a 0xa8c4bc45998272 0x4b42cc86a90dfb 0x2aa076c0ed0bfa)))) (q (q (q (w 0x4b407681510706 0x17f4097863681db 0x186c1628261025f 0x54405583b5040e) (w 0x9ac0974261825a 0x25e416282a10c36 0x4be130812d040e 0x98609785990d51)) (q (w 0x3b4003839d13d9 0x1aa21dac2610bfa 0x252097c12f126a 0x5822ccc055006e) (w 0x24c1a980390896 0x166404040398122 0x1af4003803908b6 0x3d41a984208103))) (q (q (w 0x2040198023012a 0x1c1ce85050072 0x17f41da812f0c36 0x3b409686bd04c2) (w 0x66c4544039840a 0x20402780aa8103 0x4dc30d85fd15f2 0xe42ee86370262)) (q (w 0x1aa409e8636809f 0xe601c85dd009e 0x24c08c802301dd 0x252019c033012a) (w 0xc22027c059072a 0xe44f24081804e 0x3b601c896a812b 0x12a208cc50b1391)))))) (q (q (q (q (q (w 0x60c0f5850706d6 0x4de0fc812f896e 0x1f9a130c0390fc9 0x98433f43098366) (w 0x1ba42b989f884c3 0xd4e02086eb0dda 0x1043758a670dad 0x1af450681a70612)) (q (w 0xa8c0fe8a1109c6 0x1b5a1b5c1370a72 0xd4c1b584ef026e 0x28340d38a1109c6) (w 0x1aa40fe83538546 0xc2437586bd04c2 0xd4a130c5390156 0x2ac18486eb0d7a))) (q (q (w 0xd4e13081ef0a72 0x4be13081ef025d 0x1bac09789390dad 0x4be05583090082) (w 0x69c26584e3149d 0x11f4158808b0526 0x1d9c09786e90ae6 0x9840f783530d52)) (q (w 0x1bb401c86bd0a72 0x2ac18480410dd6 0x132c2718b16825f 0x267c2a84261834e) (w 0x94427585610bfa 0xc7c0458a1b0a06 0xe435e8261141a 0x183435480ab0cfe)))) (q (q (q (w 0x1ba42b9847d03f2 0x4bc3778aef0dd6 0x2ac37683090082 0x4be2b9856e8083) (w 0x10424387550909 0x1c3433a40418156 0x1d0c272856b1422 0x9862438485096e)) (q (w 0x1aa401c86bd102a 0x121c2428b0f03de 0x18341518a1086a7 0x121c05584e506a6) (w 0xdae0ae820c86a7 0xe560208afb0ccd 0x1bac1ca83890cc9 0x104333856f09e2))) (q (q (w 0x2ac076875a8713 0xe541c686e506ee 0x3b637685550712 0x199c36b84f7160d) (w 0x25435443898082 0x25426388dc812b 0x1ba437588eb072e 0x7bc58384f509e2)) (q (w 0x10433386bd0a0e 0x12dc1c480ed06a6 0x1ba427a8b06812b 0x1060208667012a) (w 0xe4372888b08d5 0x288c23b8278812b 0x1af42838377012a 0x68413582c30c1a))))) (q (q (q (q (w 0x1041518203057e 0x234450f40958156 0x299a076c81d0a4a 0x1b5c1a9c4ef0ab2) (w 0x1d5c57080790713 0x7e450681a70362 0x234427184e50dd6 0xe221cac6bd0ace)) (q (w 0xbbc26085070fb6 0x69c29984e309d6 0x7e450681b30dd6 0xe540fc8a4f0d7a) (w 0x2ae05580410d7a 0xe26424870d0af1 0x1aa402080391619 0x2ae0558293012a))) (q (q (w 0x2de21cac0390f9d 0xe435e8947056e 0x7bc15b8506876b 0x130459082b50bba) (w 0x1d9c1da84eb05de 0x1af429785330dde 0x1aa4020867f0072 0xed60558667012a)) (q (w 0x159c27280c50dd5 0x25435483950cce 0x25402083b51616 0x1bc41d640418156) (w 0xadc28440958a4e 0x93415082be8157 0x7ac42a8080818b 0x1902040ca470f22)))) (q (q (q (w 0xe5631a863f0b96 0x1a2a1dac5550d65 0x194415a44219516 0x11de2ce83d88897) (w 0x214223ec1330fd1 0x25040c687b10912 0x1a22254c1b10366 0x1aaa263c64110fe)) (q (w 0x100443b40dd81ba 0x14264d289a28997 0x181c385899f151d 0x1b44126825104a6) (w 0xcec0da84e08a73 0x159e09c84628aa3 0xf342b688f508d1 0x21425285550bb2))) (q (q (w 0x14b42ec806b0aaa 0x7a40c9872c879b 0x11bc20644a58366 0x116c368852d0eca) (w 0x1036042852d14ea 0x1374196884115e1 0x11e40ec84e5034e 0x116c2ec856d00d6)) (q (w 0x10341da852d1486 0x24f424281ae83b3 0x4cc25282b303de 0x269c14982a50c46) (w 0x115c0ec86710366 0x116c521840d076a 0x29120d7c52d010a 0xa94578862306ee)))))))) (q (q (q (q (q (q (w 0x14b404284e50ad6 0xed20ecc1af0dee 0x21429681d914ea 0x11a45c2852c83b3) (w 0x76421d81af0dee 0xcb6415866483b3 0x14c41e6440d82b6 0x6bc37b856d1486)) (q (w 0x7660ec81f904de 0x1bdc00383f503a5 0xed20e9c1d9035e 0x6cc08e833506b2) (w 0x6bc37b81d903a6 0x2162aa852d010a 0xd9a053c0a71739 0x116c003404b8096))) (q (q (w 0x13b4272865c823b 0x198a0d7c5bd0d8a 0x74e36284f5145e 0x74c0ecc0850add) (w 0x90c10b87a10b7a 0x85400a82d30b5a 0xcd6042886e83a7 0x9040e981f91651)) (q (w 0xd9e4128a9086b3 0xed60e9800d0b21 0x18f4379813b0c05 0x18e409c80dc879b) (w 0x27aa06ec5b90bfe 0x14221fac217010a 0x85c242800d11d6 0x74c06b845f07ea)))) (q (q (q (w 0x26ec1ac826f076a 0x74e0e9802b0486 0x2a621acc4830d51 0xfd413743b58362) (w 0x121c4f981d3076a 0x2a3a121c243042e 0x13742428339134a 0x90c0db87e709ca)) (q (w 0x9040e98011042e 0x1c22e80da83a7 0x190402889ee81b7 0x906151880c80a3) (w 0x112121c1b309b5 0x97c51b404588ba 0x6f219cc1f502fe 0x1240f38a370e4e))) (q (q (w 0x9040fa817f04be 0x23a40a58a36837b 0x15840fa817f04be 0x9040de87fb076b) (w 0xfd62ae8696837b 0x162a22bc3bd0c71 0x69437a4479911e 0x9fc10481ad048a)) (q (w 0x97c15f829304fa 0x115c081855d040e 0x9040de826f0d2e 0x1bd423c8ad2835b) (w 0x1a5c2ae825f00ce 0x115c0d685df00c2 0xef412081bd04de 0x25020d6c1bd04de))))) (q (q (q (q (w 0x19c59741bd9146 0x1cd4137847513fa 0x1ae419c825f0706 0x80c0d6845b0d26) (w 0x74e0e9824880cf 0x1f0a033c24100cd 0xeca015c02d0056 0xb544284025804a)) (q (w 0x1114120c0150b5a 0xece5828a228673 0x178a0e9c1d30489 0x2ae36681f30156) (w 0x7ce0c2826703a5 0x18821dec4a9048d 0x99430282a511de 0xa4c0c38941049a))) (q (q (w 0x2bda22bc6b10a5a 0x3c19b847987da 0x115c29684890f7e 0x2ac4a24457850e) (w 0xa942b085330c42 0x9940cd81a10c0a 0x214424481871282 0x14b4358845715ba)) (q (w 0x2ae151826f0526 0x93413288ef0c09 0x122423c885088af 0x250412381870a92) (w 0xa94358862108ae 0xa4c29680ab0546 0x14b40bf89408157 0x2ac1438a1b0156)))) (q (q (q (w 0x1ac45638604850f 0x93412f82650c7e 0xa1c19b88350952 0x2ae29682930156) (w 0x1f0c19c80250e49 0x1ccc0ef83bd02fe 0x2ac495852d0156 0x2ae0ef8338804b)) (q (w 0x920efc2b10c5d 0x10ec42940258ab2 0x9601283d084bf 0x184c31781310ba9) (w 0x15643be4131828e 0x28d442d414788c2 0x1643bc892b024e 0x18142f1839302c2))) (q (q (w 0x15a409c813d0a66 0x14b415284510c7e 0x1e6c36683d1025a 0x15640a380eb0d62) (w 0x49e0fe81ba80b3 0x259c161828d009a 0xf4409680590546 0x51e27b834680b3)) (q (w 0x6ba143c4f7157d 0x17bc1e741af801a 0x36e22d80da8673 0x16121a3c2a30769) (w 0x54c01943938916 0x97609d825c8067 0x104a01dc2eb0075 0x440d742eb8fd6)))))) (q (q (q (q (q (w 0xb961728390835f 0x14fa01dc39b0075 0x2b821c8c3db109a 0x1564358439b80f2) (w 0x1a3a1dec2b1076b 0x1ed21e7c6cb0ab6 0xa8c076441382fa 0x1ec56d845e81db)) (q (w 0x1eac255802706e6 0x290449581950342 0xa340268489024e 0x2541eb89670546) (w 0x3b429982a3051a 0x1b3204ac52d07ae 0x2541e844578ab2 0x1e0c13d8788812b))) (q (q (w 0x11e61f982370a5a 0x943218a010d15 0x7b2254c4790742 0x122425d885d04e2) (w 0xe8423c84a90f06 0x11e61eb80250a5a 0x14b423c874d046d 0x1f603e802e88f3)) (q (w 0xbe2254c7f30c55 0x2641ef45318926 0x206410980010a62 0x15d42d385c10b26) (w 0x89414e81770afa 0x32456189030562 0xa741c8400184a6 0x240c00082b107fe)))) (q (q (q (w 0xa7a000c0c904a6 0xac415a82250386 0x142c00081c39206 0xf4413a80590a5a) (w 0xed401288a104a6 0x19540e48479012a 0x70a000c5590df6 0x94c1e8827500b2)) (q (w 0x72423c8095076a 0x1bec32a80251142 0xe9c21941c38ab2 0xfdc1098443065e) (w 0x16240bb83910b2a 0x240c158829b053a 0x1b2c00081c301fa 0x142c2ac86550df6))) (q (q (w 0xf4413a80590a5a 0x11e404a83b504a6 0x9445081c90192 0x123c16e83928003) (w 0x148c2e084890a56 0x150429f85290afa 0xa6c14e852d0a16 0x2565d380590562)) (q (w 0xc5414d829d0725 0x123c0bbc53d0562 0x149429385290912 0x70e04a852d00b2) (w 0x12341dd89750a55 0xac414d829d02ee 0x164296850b091e 0x1244984095812a))))) (q (q (q (q (w 0x5de0bc817d04de 0x7bc24585770e46 0x14f4149829b053a 0x16428582b1056a) (w 0xf4413a88a10222 0x14a412781c30756 0x10404a84890a46 0x30429680250002)) (q (w 0x5da060c0251142 0xac415a829303de 0x25412780c1047a 0xf4445081c30756) (w 0x94000804100b2 0x191a04ac1110a5a 0x2540b9816f0e46 0x94c4504095804a))) (q (q (w 0x2540e440c1804a 0x156431040958182 0xa94401852682df 0xa320b9c3d10a5a) (w 0x5cc1d5885b020e 0x14b401280010082 0x178a083c3d1054a 0x209a0b9c37d146a)) (q (w 0x1c41af85e3085e 0x5de2ac856d00be 0xbbc2f1834d0065 0xbc418087d300c6) (w 0x34401a8177005e 0x14fc1f98407067a 0x1564366856d02e6 0xbe22e8b810302)))) (q (q (w 0xbc019c45901d5 0xa342b585690a52 0x1041d480590376 0x30429680250002) (w 0x41c00483d1054a 0x2540e4816f0ab2 0x5bc1e882a50516 0x40208045012a)) (w 0x17c0250a5a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128654806835287),(3,15033811097),(12,26598987721399481596559367),(13,15571148995),(15,6789122479188201341073),(18,128655142830203),(21,1094484123408851079),(23,1053940177594949697),(25,128657289863264),(28,14362001441),(29,7969912284680717615249),(32,14362787926),(34,16309264599),(36,96768768655499),(37,14027415695),(39,7563957791726800871560),(40,8929278100439849910302),(41,1117021364273741935),(43,846779546229506194),(44,128654806835233),(46,106115422879897),(51,12953509966),(52,1099011914909302966),(62,510091144433862215064691474567),(63,1062978719844016334),(64,579425762227426408184814108847),(66,1982587),(67,100617059246230),(68,129206039625916),(69,58639802121816479986286624),(70,136904701649101),(71,16711876686),(83,98416760938639),(85,8965964399369407094918),(98,869297544232149049),(103,9150512907648506642489),(109,932340790511943814),(110,123158188458017),(114,36876333112330300040675354),(115,1008911881928704047),(116,69520835551190734189494319),(117,128657893843040),(118,9003105600340409934002),(124,15503999161),(125,1058442675965591584),(127,10469466139),(133,12483526811),(134,819735405792378934),(137,123155772473377),(138,100617059385494),(140,1058472369826644083),(142,13892960409),(143,83569393803297),(144,102264782938136),(145,128655746252864),(147,1053948427556446346),(148,11677941839),(151,1053968771004186710),(152,105563586428961),(155,127008761307311),(161,105563586494497),(162,85772108308513),(163,360331405596942367),(164,8264843959342521901081),(165,16376553667),(168,117660630597718),(170,117659959230487),(173,15772287152),(176,68010194857576208979402897),(180,1008906376451637281),(182,4543804506497560939118584090755216),(184,14429905049),(186,15503999171),(189,65289853400915678606860424),(210,15772024999),(212,517967839056322615),(213,129758144512206),(214,15033966775),(215,126456924618863),(222,73449143448122285372178464),(224,544988887064821782),(226,8486430115490425069607),(228,15704481822),(230,33550089823267360696696854),(231,8966171565502290649262),(232,15772434638),(233,1121499123901980838),(234,105563586043937),(235,102266796204086),(236,1982574),(237,1058449274645971000),(239,864724117562327070),(246,7896026202248659525714),(248,6936818038307289350166),(249,136901748514951),(261,69823804402924402805981206),(262,12953551008),(264,11289920813158069854226),(265,11289920815357093109778),(271,15772385397),(277,36876185371726380062203933),(278,1040455771689844889),(279,299615947730240173740451758146),(280,2039838),(281,12483256350),(283,136355146326136),(288,8965959893568273334406),(289,1062978719843836079),(299,292766414929133593),(302,495449291163426841),(303,4464530948985931104288),(304,133056142262460),(305,102260353384506),(311,1425454),(315,1089995916877168823),(316,133605428469948),(317,136904903041251),(322,1121529913046384852),(323,355825057190502431),(330,106115422748829),(332,128658297176186),(341,124809670983889),(342,968389381894357081),(343,9150404799259365310512),(347,116562259886225),(349,9150512885652569923662),(350,7896134305131719491634),(352,8486466144289054720050),(367,10470252679),(368,14794739153262386675778),(370,1843405),(373,69520835551190734189486122),(380,12027736546106405347334),(381,6715299437806151417880),(382,851274346004963354),(385,15503999151),(388,129207784399023),(389,1035941177416278150),(390,16711688375),(391,136905506914492),(395,128658296397871),(399,128104917229738),(400,7416487435122425118868),(401,70729244699794984674000927),(402,123709890822174),(404,977391632407462054),(406,129206643556528),(409,247614305056168015007240699910),(410,16240992303),(411,133603213631638),(412,1121526065091322072),(414,128653062004760),(415,12483764399),(417,1121523315305275545),(418,71031550081329405268262944),(419,1067459227243962543),(420,136904701329591),(421,1089973376687415471),(424,8670987641421523443850),(425,59380809195562),(428,7896071217903967928342),(432,8929233000670022991904),(435,9187491970787191570616),(437,123708011675805),(439,136355347628138),(442,58830046748698),(447,15772287081),(448,123155504037921),(449,12953510048),(451,7896048723000072126550),(452,136905574031554),(453,75264598406567164418392216),(458,73148646090720160426213402),(459,15570960577),(460,96768768532615),(461,113811266068615),(468,133605092925618),(470,117661972979858),(471,1053944579198673062),(472,129207784390830),(473,1013426478082703536),(474,128655746359360),(475,1089994266803847192),(478,8633940985248517390368),(479,1022435325195247754),(482,128656686448704),(483,133605831123122),(485,133054799429718),(486,1035951069798907937),(487,128655343706179),(488,15704998011),(489,134702188167317),(490,113262180917326),(497,15503843473),(498,123158188392481),(506,123157785567328),(508,73449401725068867697614982),(513,16711876815),(514,127008761110705),(516,136355146301550),(517,1121515618656944322),(518,15772123312),(519,129206173786287),(521,4464575984431777832985),(522,977399330331181209),(523,1058459725509836934),(525,67706930267882239759450143),(527,128105386918038),(528,74960115948911628636069910),(530,8707795559518566809632),(531,1058470171071824010),(534,83568722632727),(536,63228093325386),(539,1089984367709536303),(546,103366643605651),(547,522480784532529207),(549,74960485185570012727214112),(551,292764765259030545),(555,15705071739),(561,8117112375820232687641),(562,517962341497954329),(569,16712106209),(571,2028458864109022075338154135601158),(574,292766415130451997),(575,12282175623),(577,63227824889878),(578,16242229475),(579,16242262243),(580,15705358563),(587,129207381745821),(588,1008923428546789520),(590,128657893736544),(591,1040456322452422823),(592,96218408689806),(593,941312800562167878),(594,129205167054990),(596,864791192133902366),(600,197919140266056),(601,9187519004480456212680),(602,869297544366358674),(604,8670811988390866698375),(606,1022419930287661190),(609,1094477526070108243),(611,8929043849485673488454),(612,133054799429728),(613,544983388365709337),(614,783685715971620923),(616,71032952214041143761485966),(618,15839232093),(623,14361845782),(636,1053965465556934752),(639,8597223194671170576526),(644,136904969912514),(646,1819521877275213875),(647,4501532538369625972762),(648,1058448729051627695),(649,1121529913650503862),(650,58639839069354975732777094),(662,16242262139),(666,133053859954802),(668,73148535401244119391477815),(673,1040432681274704047),(674,128655344214191),(677,1053942929326727198),(678,9187577556224152453304),(680,1058470171138973835),(681,1089999768120082543),(691,8117112375820232679449),(696,14351864145614343323654),(697,1053968771004096598),(698,1747451634491162658),(700,16712106192),(701,1099011914909311159),(702,1842027226665943074),(705,3318037),(707,1035951073422860384),(710,4243142982560129671199),(711,62568368273160669619503134),(712,16711950530),(713,3186995),(715,846779546028261515),(717,128658297176175),(719,3187015),(720,1053965470590263392),(721,14942313105852063088706),(722,15052993570294320398402),(724,55313890766043988045119539),(725,16711950489),(726,124804368777350),(727,116562192826562),(728,133604488110110),(729,80273610948675),(730,80273610948638),(731,1058442681200550027),(732,105563317608481),(734,1035908187906162790),(735,136904970133712),(737,1058469621718941890),(738,1094477526070608022),(739,1116972981198831736),(742,983070),(743,102816619348115),(745,1450030),(759,16711999683),(774,2040001),(787,837749804301860987),(797,4464404825654161514513),(802,101709188038688),(804,105565599522880),(808,1116998272919207993),(809,7084207325725359611937),(811,1008919579114192929),(814,15839289450),(818,129206643654844),(820,1035933474257379361),(821,58639802157838136153030790),(822,71031550081268931524673568),(823,864793391291703329),(825,136351925100664),(826,16711999704),(842,8929260072845322149910),(844,1053968769527701568),(845,1035941176476033082),(866,8634112134683976319087),(878,12282355851),(883,128658296397854),(888,133605830647955),(894,106115422748817),(896,549484239482478623),(903,15772237994),(904,2398324453402418028561),(905,4058747620858488348719),(906,9150593986187708997784),(907,1094503917638443206),(908,1040455772629557383),(909,901179),(910,70729798237272470224715911),(911,12282380438),(912,4929105909737411996040937256116362),(913,544971292731129894),(914,101716570980494),(915,15839617219),(916,1094498968694833299),(917,954878033860771985),(919,114905475383328),(920,1094503916832973002),(921,1094478076094898346),(923,833229156942012438),(924,15503581354),(925,9150404799259365212192),(926,8965991420966902775942),(927,133603750527158),(928,1062978716488294539),(930,136905037242544),(931,1044962122311065775),(932,75263971064079190686351406),(933,1121523864993988761),(934,136905506832562),(935,15772434634),(936,106114617442457),(937,129207784554700),(938,129208119943343),(939,963850593868234838),(940,62870636662092568835793031),(942,864771402066083904),(943,1008886590141939808),(946,123709890822338),(948,1040432131183337622),(949,8265010643114793304097),(950,9150593972441799458873),(951,14315123807345938333762),(952,486447588930183215),(954,136903694680231),(955,106115422896282),(956,103366643826827),(957,5313099192975042543646),(958,1053965470992777249),(959,1062978718233223343),(961,136905506963634),(964,136905507012824),(965,127558450012336),(966,13758759057),(967,15503769766),(968,15503769775),(969,1044962120432017583),(970,126457662529566),(971,1040428282691068039),(972,128656685785118),(975,16711688225),(976,15503745190),(977,927821796849270862),(978,436884901674221593),(979,1053955575388168256),(981,106114617491598),(982,806211407535628319),(983,14564270256),(985,1053965469784858720),(986,544983387358937113),(987,544999332425170969),(988,517946946456313882),(989,544999333096251417),(990,8634116660276856488111),(992,123709286916290),(993,1094477526070509718),(994,73449401725068868234485894),(995,252231818252902425),(996,4058576456033222402062),(997,544965794031935510),(998,932341891634348167),(1000,8523413684425008275478),(1001,97311141593120),(1002,1116998270905163831),(1004,544999332425162777),(1005,116562259992770),(1006,8670978634221530464400),(1008,129207784136843),(1009,129207784038539),(1013,1035941176878686272),(1014,851243555451494426),(1015,14764908605),(1016,16376488156),(1019,4501523521823851372599),(1020,136355885498585),(1022,252231819058208793),(1023,544965794837291033),(1024,517946396499173398),(1027,11745443982),(1029,67705454253605976648499222),(1031,136903694753952),(1033,136902151102624),(1034,103908211294240),(1037,128101225529400),(1038,134155184119995),(1039,905332938857906342),(1041,1933520),(1042,1121520016837673154),(1044,123158188490785),(1045,15772229808),(1046,1053965471932342368),(1048,7121289985942547218454),(1049,684627416971264024),(1050,1094477526070542490),(1051,15839494205),(1052,9150422813659485626426),(1053,136905507045596),(1055,977398780709625990),(1059,136905573982409),(1060,16712106200),(1061,65289927079803932852248712),(1064,1094498968359362743),(1067,50583038287903),(1068,475421870977296535680889659425),(1069,1053922586415644778),(1070,136905507012792),(1071,136904701509808),(1074,7674390518600959262745),(1076,436897547668414481),(1077,436896997308620825),(1078,544988887064920134),(1079,8187928623),(1080,15503999174),(1081,9150404799260976144438),(1084,4058720588815631785998),(1087,396364600662482975),(1088,436897547735523353),(1089,136905506873557),(1093,1117015867252736089),(1094,15503999159),(1097,544988887400054809),(1098,1049399193229869126),(1099,8929233021562488823895),(1100,463919145969901590),(1101,12953264273),(1102,1044962121035997319),(1104,128655075270710),(1111,106115221397657),(1112,869297544366366874),(1113,127557241938065),(1115,1062978718233125003),(1116,1094478076094660755),(1118,73450914385104509913620614),(1119,106114684551321),(1122,1121530462130856089),(1123,12953551032),(1125,396364600662286361),(1126,1067482318531788994),(1130,806211411226935378),(1131,289712427268365160154757873716),(1132,100617193570454),(1135,127008761127095),(1140,1089973376754573487),(1141,129207784562893),(1152,67706967170390784600113296),(1157,133606502310101),(1159,127558852821167),(1160,106114683740217),(1162,544988885588344857),(1168,1099011914909532372),(1170,901227),(1173,1053945679448522926),(1174,1116992773347090489),(1176,6936818042712114741386),(1179,876623),(1180,8188158031),(1182,127005405601962),(1184,1094477526137757862),(1187,1062963865631260704),(1188,127558852591655),(1190,129757137608891),(1191,101167352135857),(1193,127558852591801),(1196,544983389170819097),(1197,134155184070813),(1198,544998782669152281),(1199,1117025764334338265),(1200,7158129430352400441490),(1201,942190),(1202,1098999259719991328),(1203,106115422896298),(1208,133605831155925),(1209,65289816507427531120648328),(1214,133605831139541),(1216,1058448728716075162),(1217,436884902009831455),(1218,127008761258150),(1222,8929061901822569136274),(1223,7933054826979652026503),(1225,846779546028187787),(1226,1058449279075721355),(1229,436896997979717657),(1230,16712098008),(1232,1094478076094898330),(1234,129207180558530),(1235,1089974476467519658),(1236,842273746773524627),(1239,103366643761299),(1241,15839584449),(1242,1058473470882119874),(1243,117269494144196338226946082),(1244,4543735175809403536546901261418632),(1247,544971292261220377),(1248,113811668074550),(1250,8633913992245169733770),(1251,15503851696),(1255,941366133386502310),(1258,873796744135131270),(1260,1040432681274695830),(1263,8670987639222433071242),(1264,1040450824424702118),(1265,1040455773166624934),(1268,1099001468609331356),(1269,128658296487983),(1270,13960159408),(1275,292766964282294289),(1277,968374537145409671),(1278,113259361722383),(1279,8486511180284925698087),(1281,15637799054),(1285,8929021365024385925136),(1286,7158183480145401471146),(1287,15772385468),(1291,1094503917571063974),(1292,1094503917638443174),(1293,12416573610),(1297,1044958822836748464),(1299,15772483760),(1300,1053944579668443311),(1301,136905507045564),(1302,96768768458791),(1303,1058470170803527855),(1305,114912791191690),(1306,11745239175),(1307,7158165463547868733606),(1311,15839207600),(1312,106115422945456),(1317,58639839069350577686372486),(1318,53332219781149),(1319,129755392737456),(1320,8188157999),(1322,1008925627905581208),(1323,16711811248),(1325,1040432130981437511),(1327,136905574113464),(1329,8265105178570498179094),(1332,123707474706593),(1333,85772310077578),(1335,932333644021956752),(1338,129207381795003),(1340,1058473471016042667),(1341,936845487637200952),(1344,8670843516337842946223),(1346,869298093920854161),(1347,1094477526137757831),(1349,544998782669103126),(1351,136904701575352),(1353,11745444006),(1355,842274297670353043),(1356,12282355882),(1358,1040432681274720431),(1359,127005942538390),(1360,127006546452650),(1361,129205167055014),(1362,544988887400505376),(1364,1013416031379914905),(1365,123708011577497),(1366,96768767647783),(1367,963870386016215063),(1377,391843957598109727),(1378,97318524502158),(1380,292766964819157017),(1381,968380582781444234),(1384,8188125231),(1387,128656685785135),(1389,1013416031648342161),(1390,1099011913835569335),(1393,837770698042949747),(1400,1925328),(1403,1094498968627724434),(1407,106114617417881),(1409,127007083331729),(1412,16712097976),(1415,15772475568),(1416,544971293066715168),(1417,1089999766509469807),(1418,8523413689380864647334),(1421,1053967119858139311),(1422,1053970418393022639),(1425,9187523495984113320089),(1429,1008923976020402319),(1432,11677851755),(1433,113811198918795),(1438,15704997998),(1439,13892968583),(1442,113812004266123),(1446,126457662529583),(1448,15772287121),(1449,4464503914743112024095),(1450,15570960529),(1453,128656686301306),(1454,100617059180686),(1455,100617059221646),(1457,16711876761),(1459,15704375326),(1471,130305953226799),(1472,128656685883470),(1476,15839592615),(1479,13960290480),(1491,8121000024),(1495,15704121411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087616 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa34026812700b9 0xd61e889670546 0x149429487bb0065 0x4020885b0756) (w 0x13401288a10a5a 0xf444b382a3051a 0xed42ac8035067a 0x101c4344033805e)) (q (w 0x5640ae85e301d6 0x11745c081c905be 0x156401a833d051a 0xf44151820d0066) (w 0x4020802f076a 0xa8c1de402f804a 0xce12683d10526 0xcc187845513d1))) (q (q (w 0x1e2442e840b0822 0x14bc16b84890976 0x16401782370f06 0x9400080410752) (w 0x11d457840018a5a 0x12bc1cb402f835a 0x1812019c4010a76 0xcc19e80359272)) (q (w 0x2dfc137403380ce 0x15a41e883470ade 0xcc2948565103a 0x11d40b1806706ae) (w 0xce01781ad08e2 0x19c01989370dd5 0xce01781ad08b2 0x13611b80530add)))) (q (q (q (w 0x85c1e8405986ae 0xcc02c4025804a 0xc341c18067005e 0x5140a485fe805f) (w 0x18e444986428067 0x18e430584410462 0x11642f58639028a 0xd443f184a480b3)) (q (w 0x18e0c684ac80bb 0x4b433487510799 0x1143f840678de6 0x9c1cc82ac812b) (w 0x280c03d851908d6 0x1d041bb807f056e 0x7e45788067144e 0x1bcc22e84e50a66))) (q (q (w 0x9bc27986c908b2 0xc0a033c09509ee 0x13dc13780670902 0x14841f0884880cf) (w 0x1cf41d482ee80ff 0xc1c1d7804909d6 0x1e440c1850305fe 0x1b3404ac4b703f2)) (q (w 0x13bc13780670b36 0x166a033c45d09ee 0x9bc03386b9012a 0x1372060c45d15ae) (w 0x40c272856b05fa 0x68415f404b8096 0x12e0258af0820f 0x12c0fc8a03144d))))) (q (q (q (q (w 0x16c403380c10d26 0x12e22e80450ada 0x6cc0fc831f144d 0x6aa025c0c10096) (w 0x12040e8406789ce 0x304025826f169a 0x1f84147404b88ba 0x3641f840c1884e)) (q (w 0xb439280f2824f 0x3441f88021004e 0x165c0c98a0c8043 0x12c2b7402d8362) (w 0x42c021812a8293 0x2e242534043821e 0xbfc17784eb096e 0x42e4be887105a2))) (q (q (w 0x24f2087c2a507f1 0x1a5a0aec90f033e 0x1ca405b416f8e36 0x86c293417387a6) (w 0x64c46c41778756 0x2c007807a8357 0x2d404f8728835b 0x70e1e88148816b)) (q (w 0x72617782b7171d 0x70a112c4a90c85 0x1fa0e1c45d03a2 0x1ff42fa407f8a5e) (w 0x164158824f8cee 0x117402e80070ca2 0x1fc2bd85230412 0x15a415288290526)))) (q (q (q (w 0x11640e18045103a 0xa764c1824e8537 0x16420d89830789 0xa7e22c845d0ca2) (w 0x3cc078803702d5 0xa6c14f80071436 0xa4c1528283016e 0x148c2bd8569103a)) (q (w 0x5dc4be804508b2 0x2de1f6807f0386 0x4240238ac512c1 0x40a440f18522) (w 0x70c22c800700ba 0x52605b851d08ba 0x19dc35a87bb0be9 0xa3414982b10836))) (q (q (w 0x194407881b10212 0x260c17540f19052 0x1944149841b0537 0xab6000856e853f) (w 0x158414f81a709b6 0x164078826f00ae 0x11740258459096a 0x1fc29481c302ee)) (q (w 0xec0b640f18216 0x15ac01dc4eb05de 0x67403e416d854a 0xab203ec1f50326) (w 0x1f415f81a1144e 0x540b6820d02b2 0x2d407882a50ef2 0x12c02284590292)))))) (q (q (q (q (q (w 0x70c0bb845d12fa 0x14741f583ed05aa 0x2dc28e85c5016e 0xe7a03ec1c307da) (w 0x141c27582b70636 0x1a05bc2d10a06 0x253414182731436 0x116405b40f18ad6)) (q (w 0x15ba0a4c45d12fa 0x74411d81599142 0x149c104845d0096 0x2e412681c310a2) (w 0x66c0d0814907e2 0x5ac4b9414980fa 0xa9415181f7033a 0x5b600385970092))) (q (q (w 0x11743d1893710b5 0x5aa14fc1c302ee 0xa8c0f4897300da 0xb40c98197054a) (w 0xa7c00881b102da 0x117400380d100ba 0x5240e1897d08b2 0x5ae14e841a81a3)) (q (w 0x116414982a500b2 0xec535416d8412 0x15ac0e881bb051e 0x29040f5865102da) (w 0x149c22e804508b2 0x2d41f7814900fe 0xa4006800912fa 0x214406880d90046)))) (q (q (q (w 0x8e0e1817700fa 0x25f427e832b0b5d 0x341f780450ad6 0x214406880d9003a) (w 0x8c0cf81c302ee 0x19440b6401d80fa 0x149c00e80238546 0x1fc0e1807d10a2)) (q (w 0x130405b401d81a2 0xb4427581f905de 0x93c31740298ad6 0x2d619e856e8077) (w 0x2d40ac87fd16cd 0x263c45e40d18ca2 0x11744be80c109d2 0x1142b582d10386))) (q (q (w 0x30446380d08183 0x149c104804b0046 0x52403f81c310a2 0x8e03e801d07e2) (w 0x8c00380450051 0x1f400e83f108b2 0xc2a014c97d08ba 0xa940b983210042)) (q (w 0xfc401180070052 0x1f42908149003a 0x1174085897d08b2 0x1b44dc401d8386) (w 0x860f381e9032e 0x8e0ce81f71371 0x79c0108181053d 0x5cc15183e90046))))) (q (q (q (q (w 0xa0c26d897d054a 0x2144290856101e2 0x1fc00e83e10a4e 0x8622c80450386) (w 0x10ac38a83270a01 0x84003402388b2 0x25f422c85610046 0x741f0852100fe)) (q (w 0x424008802c8043 0x3427584148047 0x1142b58029853e 0xa3c0d8845d00ba) (w 0x840bb801d0046 0x264c01440238386 0x842b5801d0046 0x11740e1805d008a))) (q (q (w 0x10ac0fc87ae8043 0x1fc4be84590042 0x1ebc2154021803a 0x1fc4be8021000e) (w 0x342011c01d08b2 0xba401189a50406 0x84003842b05c6 0xf8429388510412)) (q (w 0x25f40258459003a 0x21ba00ec07f0386 0x15ba010c26f07a2 0xefc39040238466) (w 0x7416b817f16ba 0xb640f830a8053 0xb41f883290855 0xb622c845d04e6)))) (q (q (q (w 0x5bc235866f0add 0x105408d835506ee 0x2c442580ad07e6 0x1164016803702a6) (w 0xb62b581f7146a 0x75c3248ac90241 0xb406680230ade 0xa4c154851b0a66)) (q (w 0x135c2b5883b0aca 0x1140f381b309a6 0xeac01484810096 0x7416b8a35002a) (w 0x7dc0d281f70b6e 0x141c269831e8047 0x211c46640298a0a 0x114297883b1106))) (q (q (w 0x2502016c01d05ae 0x1b60bf85110336 0x2a6451b84d3147d 0x1f60fc82d702fe) (w 0x1cc41f883f308d5 0x5bc22c83e5008a 0x135c03d8399004e 0x79c02481eb0366)) (q (w 0x69422c804b08ba 0xddc011801d03f2 0x8e00e81f90052 0x1a042ff89ff0f8d) (w 0x1fc328829a80ff 0x3743ee81a703be 0xadc578407f8ca2 0x1fc4149853300fe))))))) (q (q (q (q (q (q (w 0x117451384c10112 0x7424082d7008a 0x8c1378459000e 0x22628d87f080ff) (w 0x289c0cc81a1048a 0x1fe03f801d008a 0x2260cd8089129d 0x15ac14982af01d1)) (q (w 0x1fc0f7808909ca 0x74240804508ba 0x8c1378459000e 0x25940734023805a) (w 0x146c514826f049a 0x6ac12587c30492 0x8c2448187008a 0x11640b880dd003a))) (q (q (w 0xb41f7878e805b 0x740118489030e 0x18bc19186aa805b 0x22623586d880ff) (w 0x24aa056c2091255 0xa944ad80b18a36 0x336102877a8183 0x1c02280c100b1)) (q (w 0x7424482d7012a 0x1cea02cc4590046 0x12dc0f7819b10ba 0xb422c800701ba) (w 0x7424482d7012a 0x86c09340d18046 0x1ebc0c482ad0a3e 0x13ac05b82ef0956)))) (q (q (q (w 0x34428385030932 0x116400384b708ba 0xb5c04a804b005a 0x12e00e80230912) (w 0x8242b4829302d5 0x220c1d485330ca2 0x814581878d05de 0x164060807f0096)) (q (w 0x254003802d008a 0x8c00e848905ae 0xb5c04a802108b2 0x12e011801d0912) (w 0xadc44182bb0111 0x176c102850706ee 0x1a9c2fd8251089e 0x12c31a86d90cfa))) (q (q (w 0x254003826f01ba 0x8c244802d096e 0x7416b845908ba 0x17ec15d88808047) (w 0x2c2016c6350db2 0xb2025c81d0546 0x1c1bb804b0042 0x11742448095138e)) (q (w 0x1834101804508b2 0x86011801d05ae 0x2bc441582a70cc9 0xadc480402d8406) (w 0x289c01685330342 0x11422c8af10fe2 0x8c101801d05ae 0x11ac37c402d8042))))) (q (q (q (q (w 0x9c1f883f30a76 0x12bc5018acb00f6 0x289c3a085290a32 0x11422e84e50fe2) (w 0x226c08982d70c1a 0x1c014837715fe 0xb400e802108b2 0x2c6a00ec0230406)) (q (w 0x10c092402183ea 0x1b8c27987048047 0xb600e80848053 0x1fc2021c1e3093d) (w 0x8243b440458876 0x142c23d84850a2e 0x1a14064863c8097 0x544017804080b3))) (q (q (w 0x14bc0a5838880ff 0x1d441f24089810a 0x7e452b4095825a 0x30627283d08163) (w 0x22604280891076 0x96c32140d18ce6 0x2a1c3e240d98bd6 0x2541c040e9854a)) (q (w 0x3c60fc8542812b 0x1314272865d0b85 0x116c22684490b36 0x15e22280568217) (w 0x29e14780a70515 0x11c4224845112e5 0x1b32089c19b08da 0xb5c35c83750ea6)))) (q (q (q (w 0x11bc4f6411b81fa 0x11c4224811312e6 0x1842089c45108da 0x1d92093c0fd01fe) (w 0x1d920a4c4510c2e 0x113421d845b0236 0x44c01e8149064a 0x8342b18822807b)) (q (w 0x2b5a089c46f08e2 0x170c243411b95e2 0x60c3d08765130a 0x116c085811b04de) (w 0x764237844d0892 0xecc0fc8b5a8217 0x116c411855f0296 0x42c237844d0892))) (q (q (w 0x2943e1411b87a2 0x52656e8187075a 0x24ac104844b0075 0xecc2b181ef03f2) (w 0x12240a486511046 0x1134224814b1242 0xf4089814308de 0x267408d845908a2)) (q (w 0x208a01dc46d0216 0x2bc4237803b0abe 0x23c371403b88de 0x10e41ef83f306b6) (w 0x116c1d284831516 0x74201ec50b010a 0x141a085c59b090a 0x12dc48781f90102)))))) (q (q (q (q (q (w 0x20656b859b04de 0x13941e881138ade 0xec22d82a90ad6 0xe740b0411b88b2) (w 0x5460b1822c8293 0xbc0a881550415 0x83c22c807f074a 0x54423d81a882a3)) (q (w 0x18b4320845900fe 0xe520a8c02f0c56 0x116c0a8848503a2 0x46c119845900fe) (w 0x2bc207fc62d01fe 0x546272890b0f82 0x8426641538c66 0xbc2b2806909c6))) (q (q (w 0x208a0acc63f0c5a 0x18cc0b0c5610f82 0x7d42a282be82d7 0x5ce27583b282db) (w 0x18d40b6877104dd 0x138c31f862d08b6 0x14cc0b5803b0ad6 0x54c31f833102b2)) (q (w 0xec22d863501fe 0x29a415f40ff8236 0x46c101811b0586 0xbc39f853302c2) (w 0xbc44a941538236 0xddc23a8147058a 0x9bc10189c7096e 0xbc03484810042)))) (q (q (q (w 0x51c0a88488828f 0xbc034873f01fe 0x271a0a3c11b02a6 0x8ac13741598406) (w 0x1a4c27280210dbe 0xa4c0a3861907aa 0x54c2b2856900d2 0x46c017803b08b6)) (q (w 0x24443dc402181fe 0xbc21081479002 0xbc425b894882a7 0x95426386951586) (w 0x54c344870b0802 0x51c3034153805e 0x1fc22d81530be2 0x55401080ff024e))) (q (q (w 0x18345558459005e 0x20e423241278236 0x183409385f30d3e 0x8407f845900fe) (w 0x46c101811b1556 0x1ee43f784468043 0x15bc01e8b1281ff 0x116403f808508b6)) (q (w 0x9bc03e81d08237 0x116c01e86e109ee 0x1a22093c45900fe 0x116403f8127007a) (w 0xa9c1b5403d8236 0x21401e856e8237 0xd6c1ef403d8206 0x40c1d2856f0872))))) (q (q (q (q (w 0x116c01e85fb0c0e 0xf622c807f010a 0x1814137804b03a1 0x17ec2b784ef09ee) (w 0x55405e8607074a 0x21422d803d0172 0x18a201ec45900fe 0x1e6427b81d100fa)) (q (w 0xf4315856f0c6a 0x15ba01ec45b010a 0xf422d82330b62 0x3442b381208097) (w 0x116403f803b0c92 0x12e010811b0096 0x248425d854d0911 0x15ba093c85d0296))) (q (q (w 0xaac578404b8096 0x116c3f8853303a2 0x116422d80810076 0xf601e804b028f) (w 0x12e272890b0b85 0x51c0a8c1511679 0x54e01e82350e7e 0x2b220b0c8010c0d)) (q (w 0x1acc58984e5106e 0x58401d845b0b1a 0x10b40a987d503b2 0x58601e845900fe) (w 0x190c3cc821f0fb1 0x116c0ec81610bd6 0x116403f803d0076 0xf6010811b02a6)))) (q (q (q (w 0x7645bf833f04dd 0x5ae01d8a0e82c3 0x121c0ec84b30b35 0x54c22c845b02d6) (w 0xba41b3416b807a 0x15ac0b0816b05c6 0xf40a9803b08b6 0x17bc412833882d7)) (q (w 0x15840ec810b011a 0xf40a9845b02d6 0x58452f810a82d7 0xf401d816b0aca) (w 0x2142b7845b02a6 0x2242b7403d82a6 0x13944d283388113 0x1a6c277869d011a))) (q (q (w 0xf434986910112 0x118c350408988b6 0xec34681390112 0xf431685f300fe) (w 0xf6010811b08b2 0x28402d803701dd 0x8c092812b001e 0x14dc3fc82ed0166)) (q (w 0x8c0a3856e8047 0x8401e81570ad2 0xec2b580c10076 0x16e313856e8047) (w 0x18cc34887ad0a4d 0x4c31382d705aa 0x51c0a8800d0022 0x764011c0230526)))))))) (q (q (q (q (q (q (q (w 0x66c0ce817a8113 0x2c3c00d89b512be 0x42c04084b709ca 0xec22c845b0112) (w 0x8c010803d02ae 0x6c2d5803c8037 0x19d4085856e8037 0x864ce808508b6)) (q (w 0x49a011c54708e5 0x76401ec4590a5e 0x74a044c0230832 0x42c044408d830e) (w 0x8c01e85910bde 0x8622d80210832 0x116c22c84e50101 0x176c4fb826e8047))) (q (q (w 0x4cc587839d03f2 0x1a9c30c80811046 0x15ac4a68293054a 0x116c31a810b0046) (w 0x8e00d803b08b2 0x20401ec1f9161d 0x9bc22c845b0216 0x8e0ec802309ee)) (q (w 0x2260a181490261 0x116c02582d70ea5 0x30622b856e8097 0x8c025845b0225) (w 0x2c4411b40ef88b2 0xa4c07780251142 0x116c04080c10112 0xa8c15280230096)))) (q (q (q (w 0x1164010803b0036 0x12c22d80810246 0x6c15184590046 0x684255404b85ca) (w 0x283a044c1871282 0xf14077c03b0096 0x6b4498410b88b6 0x8ec3d585970412)) (q (w 0x46c15f824d032a 0x12c22d8adb03ea 0xbc02080c90036 0x80c418411388b2) (w 0x12c089892b0412 0xbc02080c90036 0x80c1d9411388b2 0x684511411b89d6))) (q (q (w 0x44c1018633057e 0x8c02585690a66 0x19ec08d41138076 0xbc299856b0226) (w 0xec011804b0ad2 0x44e01d801b14ea 0x15e10b80570e3d 0x1c2431f8b530d0d)) (q (w 0xa2c1048041124a 0x116c02580810216 0x6c010811301de 0xd4c2f1411b88b2) (w 0x14cc0b9856a8247 0x12c2b480810182 0x8c077845b0076 0xa24156412588b2))))) (q (q (q (q (w 0x6c077845b0102 0x492093c11b08b2 0x1f24091412b840a 0x48c06782bc8247) (w 0x7e409240cf93fa 0x82409580cf04de 0x46c0d38127051a 0x204085856b09c6)) (q (w 0x3bc22d803b0096 0x116400d80210226 0x1f140cd83988043 0x1c7c0e7805701d2) (w 0x2040608021042e 0x116c011804b01de 0x15fa00dc01b08b2 0xc405782f90b3e))) (q (q (w 0x38407183b9044e 0x6420089590132 0x95420080bb0ffa 0x183c01786128033) (w 0x862f4825504b6 0x6cc16b82d309c1 0x1d141a6885e8047 0xee22982788063)) (q (w 0x15ba025c4f50e25 0x1cf44c040578f4e 0x2660c584a08103 0x33e0e982230489) (w 0x3a6017845b01cd 0x1e4077c1f903d5 0x42e017875d0316 0x42e08580e904dd)))) (q (q (q (w 0x2a1a089c0790971 0x46e0c580790e4a 0x10ec22084970c3d 0x1c1437983fb08ce) (w 0x49601783e48247 0x13d418b81230dd1 0x9601280848247 0xc1438c8089090d)) (q (w 0x226012826f13d6 0x15bc2a984830ae5 0x2e44458025150e 0x7ac5af81ef0c8a) (w 0x121a093c47f0316 0x1e409387190236 0x2c08581f30112 0x22622d81250012))) (q (q (w 0x6f208dc4b71139 0x61453c87330526 0x66c005821715ee 0x116c0928089150e) (w 0x42e004800b0216 0x1c0c31e84650c05 0x222c0428ad10dd2 0x2a1c0d0810a824b)) (q (w 0x1c08d81f3024a 0x116c044811304de 0xac03984d08113 0x2bdc24481a1071e) (w 0x2240058a87042e 0x42e12e86428057 0x1c2c30484650c85 0x19a409141138dde)))))) (q (q (q (q (q (w 0xbc0ec84f50de6 0xf8c22d802b04de 0x22403980990112 0x2c067402b83e6) (w 0x1ce13381851612 0x6e2044c0090e39 0x136426e809980fa 0x2400e802b09ca)) (q (w 0xd945784009810a 0x260128009019f 0x2bdc08dc0a5066d 0x173a091c21710a2) (w 0x42c30441258142 0x49e2b686ef0df2 0x96c0108a4d0bfd 0x222c09382b101b2))) (q (q (w 0x3a433580dd0a5e 0x2604065829304de 0x2b7409283371342 0x422d8009005e) (w 0x7409182d7042e 0x36a010c11b001e 0x4010833700da 0x860428009042e)) (q (w 0x2431382190e3d 0x482036c0850042 0x8cc2b6800704ba 0x7403f845b07ea) (w 0x6d438740d9810a 0x1b4012833b01b2 0xcec45b406d8042 0x29403e852681b7)))) (q (q (q (w 0x1c9c06d862713aa 0x1b400480d909ca 0x260108025010a 0x1cca010c0d313b1) (w 0xcd43704025854a 0x95425f870a80db 0x58c3c586070ffa 0x1f6101802f0d12)) (q (w 0x37c3fe80c502cd 0x80c036807d076e 0x1904104802f0d12 0x1ff4303407d8ce2) (w 0x80c162824d04d6 0x82403e802f0d12 0x9ac00f407d8c82 0x804520401f82be))) (q (q (w 0x7c30387fd049a 0x1a24051809f00fa 0x8843208209005e 0x2aa4003401f805e) (w 0x1c0a03ec26b0406 0x29bc0ec84f507c6 0xf2a04fc67100fa 0x45c53a40a3912e)) (q (w 0x15bc27887071162 0x19c400f8085013e 0x28c526401f852a 0x7c31186410dee) (w 0x21421b845b00fa 0x2944383401f8ce2 0x116c370407d8a5a 0x1a7c38d809f89ee))))) (q (q (q (q (w 0x1c0a051c671003e 0x97427a88b3096e 0x1c22e86070dda 0x1b8405186f70ce2) (w 0x6429a40a58c82 0x1bb444b886b149a 0x1a24003845d0c0e 0x1c6c27a86e1005e)) (q (w 0x1bdc05285e5027e 0x190400f869f0146 0x214338886f0ce2 0x19c45a8807c803f) (w 0x2143388437071e 0x28e0a7863a80fb 0x1c2c2df83850a11 0x13d438387030146))) (q (q (w 0x181c33886d109e2 0x1f42f2801f0d66 0x1c4434440a38dc2 0x1b84051856f0012) (w 0x1f42f28607029e 0x7e338801f0d66 0x132400f83350ce1 0x19c200fc67100da)) (q (w 0x7c00381d9013e 0x121c09b8b12803f 0xf2a036c01f0366 0xfcc047870b07f6) (w 0x13bc1c686f708d6 0xddc19687071626 0x23e58e850680fb 0xa4c00f807d02b6)))) (q (q (q (w 0x27e0fc801e80fb 0x1f613a827f00fa 0x7c29c8a9d0d11 0x1f42b740a3849a) (w 0x282c45f40a5810a 0x50409f86070d66 0x31600f812d0276 0x7c0d9806d0aa5)) (q (w 0x1214517855280db 0x1b40f4893d06e2 0x40c34f81d9003e 0x6cc49e870280db) (w 0x1b43708b1309e6 0x76400f81030d3e 0xdc4270406d813e 0x1f434f40d383d2))) (q (q (w 0x27c06981a70366 0x1b8422d86f7018a 0x1c0c242855309e6 0x1b40ec856d003e) (w 0x6cc052869e80fb 0x314036801f034e 0x10a036c45b0dee 0x7a40f380d306da)) (q (w 0x10e03e801f00da 0x10f421f8311045d 0xfec55283dd08d6 0x217c283870b095e) (w 0x188a036c0c50d9e 0x110444b86b3115e 0xe1423483610146 0x8fc104806d06ee))))))) (q (q (q (q (q (q (w 0x1a24064823d049a 0x121c58a8179031a 0x1bdc37680c50086 0x1f400f845b08ba) (w 0x2c4c587807c803f 0x190404f81d9003e 0x67c0c984aa803f 0x1b627d831e8087)) (q (w 0x28640cf81a10a85 0x1f63aa834b031a 0x79c024809911bd 0x6343aa807d0a86) (w 0xeba03ec02f0cbe 0x197c03e818d03c2 0x8d43a44099805e 0xbc03e8487091e))) (q (q (w 0x116c0e086aa813f 0x1ad402b89e30d52 0x263405c809f00af 0x63404c89c5001e) (w 0x121c03182f10a5a 0x266017865f00fa 0x107c52584050731 0x1a9404c82830512)) (q (w 0x1f42438747031a 0x15a04cc02f0cbe 0x2643b480b90a5a 0x1f4243806305e2) (w 0x27c017865f031a 0x1f4243815c80af 0x15e017865f00ae 0x10042a08a5b07b9)))) (q (q (q (w 0x9342fa82670d6a 0x2a7435480b90196 0x1d7410c801d0ed2 0xbc32f807900ee) (w 0x1b7403d406380ae 0x197c0d08793004e 0x197c078802f00c6 0x197c0c680ef005e)) (q (w 0x7fc32f4063805e 0xab204cc063005e 0x1d43ae87a70432 0x2640f580490f2e) (w 0x63403e805700c6 0x7a02bc02f0cbe 0x10fc3b74063942e 0x47c2ff407d887a))) (q (q (w 0x2dc3c882988133 0x6842838a230fb6 0xafc00e80ed0a66 0x2a0450682890002) (w 0xbd4160409f8546 0x1ff443987911196 0x10410482fb04da 0xa8c15f824d003a)) (q (w 0x8ec31540a3805e 0x1f3401382bd0146 0x27c3bb82090e7a 0x28340d8824d03ca) (w 0xbc0aa82a3057e 0xafc0ca81eb003a 0x6c22f40278546 0x6544e78506813f))))) (q (q (q (q (w 0x7f415182bf0342 0x6c003809f813e 0x7740d381f08147 0x832052c17d09ea) (w 0xbc0aa40b78546 0x27fc4058680818b 0x6c306826f0df2 0x34e062809f005e)) (q (w 0xbc020841304dd 0x41c45940d9813e 0x178206dc2a3040e 0x183406d85e701b2) (w 0x7143da86e281b3 0x104306826f01b2 0x173206cc09f005e 0x5f405280610f96))) (q (q (w 0x1c1400c88ca81d3 0x59c08880e90c7a 0x4b415180d90106 0x183444580b704de) (w 0x27c01780410036 0x2b411d4019818a 0x1c1412a81db0107 0x222c00c88990546)) (q (w 0xbc020801b0c1a 0x172200cc0c5013e 0x1ac03085fb01b6 0x6430185eb014a) (w 0x31404f826f0546 0x17c412e862a8033 0x104137868509ea 0x6401780d3013e)))) (q (q (q (w 0x11ac1bb81588033 0x642e8814d00c3 0xbc2f8804110e6 0xbc33e80db0c1a) (w 0x296017867d1382 0xbcc34186470665 0x6c34040ad85ee 0x25640568879016f)) (q (w 0x104439862b1196 0x13dc2f8860d0d16 0x27c017865b00ca 0x19601785d1014a) (w 0x18434040a58dfa 0x194052812d02ca 0x1834017804110e6 0x2c3c04140658032))) (q (q (w 0xa8c10182bf049a 0x20e00c8065013e 0x20c05f80610bfd 0xbc30680411116) (w 0x6c09680650032 0x6605182a3041a 0xe9407f843b10ad 0x1963a6801e80c3)) (q (w 0x7a041c01d003d 0x148c00f406980d2 0x2961e3801e8147 0x1ad4056c815135d) (w 0x3160f381ef03fa 0x189409a845b0df1 0xfcc079888a81a7 0x3145268a1b032e)))))) (q (q (q (q (q (w 0x28422e845b0df2 0x189432180d3013a 0x7bc056409d820a 0x79c0fa86b5027a) (w 0x190c59980790b8e 0x28640380750bce 0x8fc064845d0ddd 0x5e432182910412)) (q (w 0x201c03c85c7013a 0x2840bf868b1666 0x32400e86ee813b 0x190c1488209047e) (w 0x2a4c41a81790d16 0x27401481d88143 0x28cc57840298142 0x2860d9809d081e))) (q (q (w 0xa60d987390051 0xa601480470141 0x2c000873d0a59 0xa4026400f801e) (w 0x1c12026c373008f 0x1342b784ed0f22 0x1e42e386d5001e 0x11c014870900ee)) (q (w 0x1ad45b185f4801f 0x29341f983fb07fa 0x1aac35486130c5e 0x1a00ec01b003a) (w 0x130c3db40299656 0x1ae2023c01f12b2 0x7a026c63300d6 0x120400f406b8a4a)))) (q (q (q (w 0x28639e801e80ef 0x7a056c50b090d 0x14cc00f40c58a5e 0x36610b801e81a7) (w 0x7a06dc21b003d 0x142c24240e98432 0x3ce38b801e81db 0x7a07fc971003d)) (q (w 0x28ac00f41059172 0x45e56e801e820f 0x7a08dc85d003d 0x144c00f411f861e) (w 0x49628589a68243 0x9da093c38b003d 0x142c474412b8a16 0x4ce378801e8263))) (q (q (w 0x7a09cc7c5003d 0xa1400f41438e7e 0x5260a5801e828f 0x2120a5c50b04c1) (w 0x90400f40858a16 0x2ae055801e829b 0x1420a7c50b0a59 0x43c00f40518a16)) (q (w 0x5464ce801e821f 0x7a01dc03b003d 0x142c0894025804a 0x206040801e8227) (w 0x7a091c123003d 0x7400f4027804e 0x1a4c277869c803b 0x18ac09a80b6803f))))) (q (q (q (q (w 0xa9c5428006826b 0x54e00d81690cee 0x4d60a981350c1d 0x17c4315813b016d) (w 0x4fc05b4135826a 0x2de09a85d10c56 0x289a09ac12d0ea1 0x194c360413f8406)) (q (w 0x1daa006c00d0022 0xc744f04011854e 0x5160a2863882a7 0x15ba02bc0e700ad) (w 0x40c3dc41578012 0x57615082c282b3 0xf9403786530ebd 0x57e27c86f280df))) (q (q (w 0x19a0b0c5a10add 0xa8c161406791d6 0x7f4162854503fa 0x13b4520816082c7) (w 0x5860fe86f50de6 0x5845208183075d 0x5962a2816183fa 0x138c0d383530db1)) (q (w 0x9c527812508ba 0x1b040b2826b013e 0xae401781fd0dea 0x18e2013c16302c2) (w 0x12ec08d82710836 0x63c087409f8526 0xc742b78b310956 0xd3c4f4827b05de)))) (q (q (q (w 0x27c08f81070792 0x1bd406286c10032 0x8ca04fc12101d6 0x32426f41078032) (w 0x1c04318411f8d76 0x1ada090c2cd0596 0xa1c3184125926e 0x18c20b0c2cb0592)) (q (w 0x59622e8163823e 0x117408f4125824a 0x24f453c890e82cf 0x7e42064169896e) (w 0x1a3a0b5c1250d96 0x117c041875502b2 0xa4c0b381250d96 0xa1c330412582d6))) (q (q (w 0x59c35b812502b3 0x47a092c2cb0592 0x103208fc12508b2 0xad458881ef0526) (w 0x155c3fb412584a6 0xa1a0b3c2cd059e 0x18c20b5c2cb0592 0xb24436411f823e)) (q (w 0x20c0b1416d859a 0x18c409e808a82c7 0x7f40ff86a30bae 0x6cc121806d0a0e) (w 0x1a3a036c0ed058e 0x58c08f806d02ce 0x28bc1b2805c80db 0x58c07681670d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1982036c06d023e 0xb3c164806d0096 0x17da025c11f0d8e 0x94c12886d31646) (w 0x14040fe84e70d46 0x12c12682c70a0e 0xb3c16488948097 0x1b608f86c709e6)) (q (w 0xb2403684a30095 0x47c36384f30596 0x1b638986608097 0x59435b84f30096) (w 0x47c36382cf0592 0x282045cbaf0097 0xb1c000814f167e 0x22c35b8b450096))) (q (q (w 0x126c0bc8a928003 0xb2400084cf034e 0x1b2c27682cf0596 0x608f86c70096) (w 0x13b400083cf0add 0x47c363804b0d96 0x12c36584ed00da 0xb3c164811f0d8e)) (q (w 0x12e0b086b68003 0x1b600081570cf1 0xfcc1fe88c50bed 0x31423b80010cf2) (w 0xb6c164816d0da6 0x14001864d0d86 0x6c35f86bb05b2 0xb3c28b40038106)))) (q (q (q (w 0x17da002c003059a 0xfcc1fe86d30686 0xb2435d83d902da 0x22e0008679059a) (w 0x198438083090d1d 0x15b427684f50d96 0x1b1c31882cd0596 0x15bc08fc00301da)) (q (w 0x4f401684de827b 0x1a3c0d98114827b 0x433c8557029e 0x16a400241158006) (w 0xb2409e80b9022a 0x1b1c0008679059e 0x1b435b4005823e 0x18c4002866102d6))) (q (q (w 0x4843474005823e 0x4564ca851480db 0x10ec22084970c29 0xb2c22e86bb0862) (w 0x1adc03686bf0006 0x2cc42b7411f82c2 0x47e08f81c70d96 0xc16682cf11a9)) (q (w 0x16cc3e980488243 0x93404589fb01aa 0x5040908769153a 0x1afc01786a30c62) (w 0x19840008679031a 0x175a045c005023e 0xd8c1be805f0942 0x63416582c906ba))))) (q (q (q (q (w 0x2435b856d0d7e 0x433c808b000a 0x22c00486b702b2 0x19e416582c90c62) (w 0x116c02540058002 0x12025c661000a 0x634551400588b6 0x13cc27786c70d96)) (q (w 0x15bc00086790096 0x21400286b700da 0x4cc08440018006 0x8bc06286b48007) (w 0x12441d1843f008a 0x11ac1ed84670622 0x1aa41fe83dd06b2 0x1c6c34c87eb08ba))) (q (q (w 0x3ba002c0010d5e 0x20c22f40458306 0x6dc0c280148097 0x1e7c00d80dc80bf) (w 0xa4037807a80db 0x1c02481eb0732 0x3dc07a809b0036 0x1dd42a781a3033e)) (q (w 0x9c40968083101e 0x4c006402980da 0xdc03a80930e56 0x4b4025809503ee) (w 0x108c0038813000e 0x4b40368029083a 0x9c4501811a8053 0xdb40584049800e)))) (q (q (q (w 0x16ac003804b0092 0x2e412481548093 0x1be5a685d280db 0x1ee093827b0235) (w 0x2c10e846b013d 0x15e41bb8369107e 0x54c21483c300ca 0xfcc01480f90956)) (q (w 0x68413380c502a2 0x12400d807b032a 0x3fc0a340298106 0xa424440658106) (w 0x5244d2815100ca 0x20c0a880c514aa 0x235a014c01b0092 0x126000843f087a))) (q (q (w 0x19606481cd0add 0x3b41ab81d10b35 0x2160f78a2c80f7 0x119c11483130091) (w 0x11ac11d853f0a82 0x22e00082e08093 0x1692049c0010b45 0x42b8409b8002)) (q (w 0x2c6000822e813f 0x1fa000c00100f9 0xbc073407d870e 0x15e0178056818b) (w 0x29ea019c0330289 0x10fc28740e786ee 0x22c28682130202 0x16042c18593013e)))))) (q (q (q (q (q (w 0x25c1e080af0afe 0x38c0708319002e 0x150411e82290276 0x101c05d87fd0f76) (w 0x1b8c12a85fa802f 0x26cc269890e8117 0x7f416281a11542 0x13cc13786050c06)) (q (w 0xb1204bc4f709de 0x1e62057c1fd13da 0x7ac03a879502d2 0x60c3ca407583f6) (w 0x38e1c780ae81c3 0x3741c0807501c2 0x4ec06f8461025a 0xe3c103815a80eb))) (q (q (w 0x3741c0863f0c6a 0x9bc27b8b3101be 0x1d6230813b00ea 0x216206fc4f504dd) (w 0x154329407180e2 0x16e409680910eb2 0x11841f2807103aa 0x1c60fc8a2680ab)) (q (w 0x2cc17389a501ed 0x2440d080708123 0x7542dc8037009e 0x4b423083e503f2) (w 0x3415b805480e3 0x722006c46107ca 0x13c038800d0026 0xf942dc81d5006e)))) (q (q (q (w 0x36230812d03f2 0x77201bc9df037d 0x16b40ba404d809a 0x13d44b1404f802a) (w 0x15602785bd04de 0x4340be84f50099 0x5340d3835704de 0x16b400a82d3006e)) (q (w 0xde02785bd00aa 0x1d5c419825d0b69 0x116c3af8083023a 0x13d402a80370d72) (w 0x13c2de801504de 0x16c01180c0806f 0x13c0d78037002a 0x1e943154023802a))) (q (q (w 0x11740668634806f 0x2b8a026c4590c72 0x13e152819b0326 0x18e4220860b09aa) (w 0x8244ca805080ab 0x91457180150956 0x67c06a80d707de 0x117402581ab0326)) (q (w 0x15a4294863308b2 0x18e4220860b009e 0x13421d845d0096 0x17aa026c19b08b2) (w 0xad401b82250e96 0x7bc0cf82030c5e 0x1164026819b0c72 0x136016856e806f))))) (q (q (q (q (w 0x1343ca8b0f0f31 0x74201bc03708ba 0x3b402e404f81da 0x243c2cd405182d2) (w 0x12fc513805b815a 0x17622c845d0096 0x2d3435c80310a11 0x9ba018c4f715ae)) (q (w 0xc622e803100ba 0x1bc54783e70955 0x11740cd8193033e 0x5a42c340318062) (w 0x1b6441684f704de 0x17fa02ec45908ba 0x93412d876d0042 0x7bc0fe86ab056a))) (q (q (w 0x161c27b826f00ba 0x116422e86f90db2 0x83c3ff40218062 0x26fc02b867d00bb) (w 0x13dc5a685fb0dc6 0x7bc0fc826f000e 0xdc22c845d0096 0xaec07d406f8062)) (q (w 0x9bc00384f715ae 0x20e1bb886480e3 0x17ec15d809188d6 0x5c401786a70dc6) (w 0x166a059c0310042 0x5a402740cd8f7a 0x1c413a804b019a 0x1164018802100de)))) (q (q (q (w 0x2bfc302404f88ba 0x3360b487a70c42 0x3563918aad0501 0x13bc107805d019a) (w 0x40c072844100f6 0xc4037802d00e2 0x117422c804b006e 0x5a4343405d8042)) (q (w 0x1740b48052819b 0x13c277807b019a 0xc4010806f00e2 0x14e22e84590096) (w 0x83c37180d50d4d 0x5e411c405d8cfa 0x69c15f81e7049a 0x83c3dc82810526))) (q (q (w 0x40c029867d00ba 0x12c0378071009e 0xdc016845908ba 0x16a027c0210062) (w 0x14e49e81b3096e 0x14602980510b35 0x98c22c845d0096 0x2d32029c3d7009e)) (q (w 0x14c1378ad7161e 0x144137405388ba 0x1164025805309ee 0x5a400f405b88ba) (w 0x13dc137805b0d36 0x7e027845d00a6 0x14e00f84f70ba5 0x2ca00fc1f9003d))))))) (q (q (q (q (q (q (w 0x5a02dc45d00a6 0x17ec15d808b149a 0x16c33e801f000e 0x14c36d864f0dc6) (w 0xc401b845908ba 0x23200fc04f0042 0x7c2b7402184ce 0x841a4401f805a)) (q (w 0x1b640fd81288043 0xb1439b86968063 0x2dc05d803102ba 0xcc2ff8381005e) (w 0xc631c812d01ba 0x40c22e87ed0095 0x20b201bc4590c72 0xb401b856f081a))) (q (q (w 0x15ba01bc45908ba 0x1c01b869700a2 0x12c016801f0062 0xc201bc45908ba) (w 0x12c016801f02e2 0xdc340845d08b2 0x7dc04a403788b2 0x7c0188037000e)) (q (w 0x116422e804b005a 0xde09a80068063 0x195c277800d0ef9 0x1c025803712c6) (w 0x117422c801f0062 0x17ec04b804c801b 0xc4096845d0276 0x116400f800d01ba)))) (q (q (q (w 0x17ac03a856e806f 0x7c018800d006e 0xac044400d805a 0xb617884ca803f) (w 0x222c1f9840308bd 0x15ca018c01b001a 0xa940a58115111a 0x3403f807d0d7a)) (q (w 0x18dc0158a4d0c36 0x34372807f08be 0xc40068112806f 0x16002868c809b) (w 0x266c2728377128d 0x1460188482809f 0x14e2728055161d 0x14c056854b0959))) (q (q (w 0xe9455283d905e2 0x1d3c272842480a7 0x117c02980ed0dce 0x96c017862f001a) (w 0x14405e802f0c5e 0xc44b18037009a 0x251c1b4804280a7 0x163a021cb0f09ca)) (q (w 0x18fc2a58b311352 0x156006802b04ea 0x251c07683650e9d 0x18e2021c4e50086) (w 0xdc026805312ba 0x10201bc03112c6 0xdc0aa804d80a2 0x2f45314037801a))))) (q (q (q (q (w 0xdc01c80750c72 0xde018800d12c6 0x12a01cc2a50271 0x251a028c03702ae) (w 0x15f2029c4e50e5e 0x26c108827d052e 0xe8c1d383410b26 0xf6c12b84670002)) (q (w 0x40c435846b0622 0x196437f82350d42 0x190c05e802f0d6a 0xe601580388003) (w 0x190c52686250002 0x1b5400686ef0096 0x2f400240018ada 0x1fc01780570c5e))) (q (q (w 0x20c4cd4005801a 0x1762a280f080b7 0x3403f803100b5 0x13e12d804e80df) (w 0x144000806f0009 0x45a002c031006e 0x14fc21a85290742 0x2452037c44101fa)) (q (w 0x1bc30d81390526 0xbc354863704b6 0x11a037c12305ae 0xa4c055404784b6) (w 0xac0278055122a 0xac0378047001a 0x156006856d0096 0x9bc01281b30d31)))) (q (q (q (w 0x154062801d00ae 0x144000802f000a 0x172000c031006e 0x11c31c400581b2) (w 0x1b9401b816f004b 0xbc35586f9001a 0x206c07940478002 0x14605e83dd05e2)) (q (w 0x96c00686e50c72 0x15601786ab0df2 0xf7402bc4910a81 0x1b943798639017a) (w 0x1743d9406f801a 0xdc018806f00aa 0xbc35586f904b6 0xdc0128001008e))) (q (q (w 0x1aac37c800d0dca 0xbc06e802f0002 0x96068856e8003 0x942b7812503ad) (w 0x42c02040258002 0x4fa023c00d0002 0x9540188541095e 0x1be03b87d080ab)) (q (w 0x15bc324805503ad 0x2cf40008025008e 0x12540318704804b 0x21fc11e82f102f2) (w 0x7bc1d740478c86 0x2cc411e873b02f2 0x1a2c05f80470e12 0x3402080370062)))))) (q (q (q (q (q (w 0x11e000892d004a 0x11a00bc111002d 0xc4006804100b6 0xdbc2b540478002) (w 0x1894233843b054e 0x1ad432184c5149a 0x16ec24884b080ab 0xe8c21f80930162)) (q (w 0x11ac18883db08ce 0x954341862b10d6 0x21ac02b868480b7 0x14602d862b00a2) (w 0x280a024cba70091 0x15e0ad8a2706da 0x104028805b0091 0x154006803102aa))) (q (q (w 0x9400080370062 0xbc43c84051808e 0x13b4598870510fe 0x10434587090c86) (w 0x7f40734055801a 0x19dc3438b3108d6 0x34020805b0092 0xdc018815500aa)) (q (w 0x11c012800d0002 0x13c085402580a2 0x11e000800d0082 0xd1411e81cb04dd) (w 0x24b436a868b0e76 0x34027804080a3 0x94006815500a2 0x9ba023c0470002)))) (q (q (q (w 0x97c233404f8612 0x449680310812 0x21411e4051808e 0x1c24598800f0e76) (w 0x340aa892d0d16 0x401280310122 0x19da007c051008e 0x5c31740478032)) (q (w 0x95432586ad003a 0x7600c86b4802f 0x11c00e8019002d 0x9d40068001006e) (w 0x1502007c00f004a 0x1bc379823d0926 0x3ac00bc4cb05e2 0x1ba00ec0bf04aa))) (q (q (w 0x2fc00b4025805a 0x1a0412a800d0082 0xa4c01d87da802f 0x11f456488650c3a) (w 0x20b401386ab0c72 0x1b0434b80170f66 0x1a0412a801d0ade 0x13a00bc00d0082)) (q (w 0x34020807700ca 0x1bcc27a866c805b 0x1a043608639005a 0xb400c86aa805b) (w 0x12aa016c00d0ade 0x5e41b687d109fe 0x21fc11e886505e2 0x1aac31c80bf04aa))))) (q (q (q (q (w 0x1ecc0af882d004e 0x742b78017005a 0x3c37c868104aa 0x402080370062) (w 0x41c06e400f801a 0x4ec03a800d0ade 0x6406e4017801e 0x9ba00ec00d07ea)) (q (w 0x1bca016c4f501c6 0x3741c0802d004a 0x742b7812d0096 0x5c37c8255017e) (w 0x4020800f016e 0x372000c037001a 0x424e87b3004e 0x600d800f002e))) (q (q (w 0xc400684830bf9 0xdfc058400f8002 0xf6c23383a3087e 0xf74235831106ee) (w 0x17f4304800f002f 0x3e0008031001a 0x7609581310761 0x2a7c20b805f0231)) (q (w 0x91c00e802b042a 0x2e42fc824d00da 0x10c00681550002 0x9ba00ec0010bea) (w 0xa5c159817f136e 0x17cc2f686010aea 0x37c301402581b2 0xfc41981910316)))) (q (q (q (w 0x3a42b78025013e 0x93412c806d048e 0x55405c86090bda 0x17f42f580c70186) (w 0x74029800d0002 0x2400085f50062 0x117c007800d02aa 0x17d400685ff0132)) (q (w 0x117a004c01b0002 0x18400b400f801a 0xc42f581550206 0xbc2f886090bfa) (w 0x642f9801b0bfe 0x5e000800d0012 0x5c09680110065 0xd2004c0090036))) (q (q (w 0x460008009029e 0x13b459881370c05 0x181400885fb0ade 0x4004814f015a) (w 0x2c42578b548023 0xdf41bd843d0b92 0x11ac233837706f2 0x17fc00886090062)) (q (w 0x42fa801b0132 0x400480b4802f 0x3401c805c8033 0x7600480010bf2) (w 0x742f886510091 0x18240188a4d0bd2 0x6c04c85ff0022 0x5c2fd85eb0bea)))))))) (q (q (q (q (q (w 0x6427686031662 0x5e00080090c0a 0x2e40aa80050ed1 0x13b45988603002e) (w 0x24302800d0032 0x122002c0110002 0x182415382bf049a 0x55459881fd0022)) (q (w 0x116c2ff8a4d0bd2 0x17ec00685eb0062 0x24302801909de 0x4002802f0be2) (w 0x116c1c783808023 0x13bc59885fb015e 0x400486050032 0x6008812d000a))) (q (q (w 0xa400040058042 0x1194014400992c6 0x4018800d00fe 0x154454b87568023) (w 0x1ba427a826f0366 0x1cc006857304ce 0x660bf81d2802f 0x40188465002d)) (q (w 0x14076800d08be 0x1600d80110012 0x340028aaf0099 0x2002c0010052) (w 0x7b2002c0050462 0x17f400080310042 0x17f41d28005001a 0x1422004c005001a)))) (q (q (q (w 0x258c276860500ce 0x180c07685f90002 0x401480050012 0x1605681368003) (w 0x14000803d000d 0x160078001000e 0x1c00082650261 0x33c3a740098002)) (q (w 0x3e00280ed001e 0x46007814f0add 0x4ba00bc14f0531 0x6c404e401d801a) (w 0x9a400c40218b8e 0x21c06583fb0042 0x21c05c84830002 0x53c00b801d003e))) (q (q (w 0x5e0008007001a 0x2400b815f0add 0x26007814f000a 0x1c2200bc1f9011d) (w 0x1a1a00cc70509da 0x1b9c02c80c909da 0xfec5b18018803b 0x3c0af800107e6)) (q (w 0x2402080050022 0x4400e8483001a 0x3400280090082 0x8a002c01b001e) (w 0x11fc36e8a990196 0x40038001010e 0x1141b987908013 0x140258001000e))))) (q (q (q (w 0x1a406987da801b 0x7e402b8b1b002e 0x400380050286 0x2600480050096) (w 0x1dfc054856100d5 0x29c00a80810142 0x6cc252807906e2 0x2d1400282d70912)) (q (w 0x1b140608014801f 0x1f6c2b088228023 0x36c08280a50146 0x7e41cd80110026) (w 0xc0028309168a 0x140258b45001e 0x340048001000e 0x1e425e80808007))) (q (q (w 0x3e16b8489094a 0x3c1848b3f0021 0x34001804b168a 0x400380050012) (w 0x2c009810e801b 0x240018005001a 0xd8001000e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h45 h59 h64 h79 h84 h90 h95 h109 h119 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2087616 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u84 Z1225 84),Z2233,Z3932⟩,⟨(R Z352 u79 79),(R (R Z1473 u31 31) u157 157),Z2525,Z4041⟩,⟨(R u45 Z633 45),Z1781,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4153⟩,⟨(R u84 Z949 84),Z2029,Z3417,(R u84 Z949 84)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1285 u81 81) u90 90),Z2267,Z3956⟩,⟨(R u65 Z443 65),Z1529,Z2630,Z4063⟩,⟨Z718,(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z718⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2064,Z3637,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1370,(R u45 Z2333 45),(R Z3978 u79 79)⟩,⟨Z524,(R (R Z1655 u95 95) u128 128),(R u120 (R u84 Z2692 84) 120),Z4086⟩,⟨Z787,(R u34 Z1916 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z787⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),Z3849,(R u18 Z1081 18)⟩⟩,⟨⟨Z308,Z1426,Z2435,Z4020⟩,⟨(R Z588 u140 140),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z4111⟩,⟨Z821,(R (R Z1983 u47 47) u167 167),(R u126 Z3221 126),Z821⟩,⟨Z1158,(R u111 Z2197 111),Z3912,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1235,Z2250,Z3938⟩,⟨Z388,Z1490,(R u34 (R u18 Z2551 18) 34),Z4047⟩,⟨(R (R Z666 u79 79) u109 109),Z1794,(R (R u120 Z2911 120) u128 128),Z4160⟩,⟨(R u84 Z953 84),(R u120 Z2043 120),Z3491,(R u84 Z953 84)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),Z2271,(R Z3963 u79 79)⟩,⟨(R u65 Z450 65),(R (R Z1547 u86 86) u90 90),(R Z2643 u119 119),Z4068⟩,⟨Z722,(R u98 Z1840 98),Z2965,Z722⟩,⟨Z1025,Z2093,Z3644,Z1025⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1392 u95 95) u123 123),(R u126 Z2367 126),Z3985⟩,⟨Z531,(R u34 (R u1 Z1663 1) 34),(R Z2721 u181 181),Z4092⟩,⟨Z792,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z792⟩,⟨Z1133,(R u98 Z2154 98),Z3895,Z1133⟩⟩,⟨⟨Z317,Z1430,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4025⟩,⟨Z598,(R u98 Z1735 98),(R u126 Z2787 126),Z4118⟩,⟨(R Z826 u79 79),(R u111 Z1989 111),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z826 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 Z2203 111),Z3918,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1259,Z2255,Z3945⟩,⟨Z403,(R (R Z1499 u95 95) u125 125),Z2600,Z4052⟩,⟨Z671,(R u34 Z1800 34),(R (R Z2933 u59 59) u185 185),Z671⟩,⟨Z963,(R u120 Z2051 120),Z3521,Z963⟩⟩,⟨⟨Z159,(R u18 Z1305 18),(R (R (R u45 Z2297 45) u47 47) u173 173),(R Z3967 u79 79)⟩,⟨Z486,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2670 u20 20) u56 56),Z4074⟩,⟨Z779,(R u45 Z1866 45),Z2994,Z779⟩,⟨Z1063,Z2117,Z3690,Z1063⟩⟩,⟨⟨(R u65 Z239 65),Z1400,(R u126 Z2371 126),Z3995⟩,⟨Z547,(R u98 (R u65 Z1689 65) 98),Z2732,Z4098⟩,⟨Z797,(R u98 Z1949 98),(R Z3123 u128 128),Z797⟩,⟨Z1145,(R u98 Z2161 98),Z3901,Z1145⟩⟩,⟨⟨Z332,(R u84 Z1440 84),(R u111 Z2465 111),Z4031⟩,⟨Z614,Z1746,(R u63 Z2821 63),Z4133⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 Z1999 111),Z3317,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1184,(R Z2220 u123 123),Z3923,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1277,Z2261,Z3949⟩,⟨(R u1 Z426 1),Z1503,(R (R Z2616 u59 59) u179 179),Z4057⟩,⟨Z702,(R u34 Z1815 34),Z2946,Z702⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2055,Z3602,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z185,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R u45 Z2302 45) u47 47) u173 173),(R Z3972 u79 79)⟩,⟨Z512,Z1644,Z2681,Z4080⟩,⟨Z783,Z1888,Z3071,Z783⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2126 34),Z3794,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z288,Z1407,(R u127 (R u111 Z2414 111) 127),Z4013⟩,⟨(R Z559 u79 79),(R u34 Z1714 34),(R (R Z2747 u119 119) u125 125),Z4105⟩,⟨Z817,Z1961,(R u63 (R u45 Z3138 45) 63),Z817⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3905,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z345,Z1454,(R Z2487 u128 128),Z4036⟩,⟨Z618,Z1769,(R u120 Z2897 120),Z4139⟩,⟨Z917,Z2013,Z3325,Z917⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2228,Z3927,(R u120 (R u84 Z1215 84) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 (R u84 Z1226 84) 120),Z2235,Z3934⟩,⟨Z353,Z1478,(R (R Z2537 u81 81) u114 114),Z4042⟩,⟨(R u45 Z634 45),Z1789,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4155⟩,⟨(R u84 Z950 84),(R Z2034 u56 56),Z3418,(R u84 Z950 84)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1286 u81 81) u90 90),Z2268,Z3958⟩,⟨(R u65 Z446 65),(R u126 Z1530 126),Z2636,Z4065⟩,⟨Z719,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z719⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u45 Z2065 45),Z3639,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1381,(R u45 Z2338 45),(R Z3979 u79 79)⟩,⟨Z525,(R (R Z1656 u95 95) u128 128),(R u84 Z2693 84),Z4087⟩,⟨Z789,(R u34 Z1923 34),Z3111,Z789⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3854,(R u18 Z1087 18)⟩⟩,⟨⟨Z309,Z1427,Z2448,Z4021⟩,⟨(R Z590 u140 140),(R u98 Z1730 98),Z2753,Z4112⟩,⟨Z822,(R (R Z1984 u47 47) u167 167),(R u126 Z3223 126),Z822⟩,⟨Z1161,Z2198,Z3913,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1236,Z2252,(R Z3940 u79 79)⟩,⟨Z400,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z4048⟩,⟨(R (R Z667 u79 79) u109 109),Z1795,Z2912,Z4165⟩,⟨Z960,Z2044,Z3493,Z960⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),Z2275,(R Z3964 u79 79)⟩,⟨(R u65 Z452 65),Z1606,(R (R Z2645 u119 119) u123 123),Z4070⟩,⟨Z723,Z1850,(R Z2990 u62 62),Z723⟩,⟨Z1037,Z2106,Z3645,Z1037⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1393 u95 95) u123 123),Z2368,Z3987⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),(R Z2722 u181 181),Z4093⟩,⟨Z793,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z793⟩,⟨Z1136,(R u98 Z2157 98),Z3896,Z1136⟩⟩,⟨⟨Z320,(R u84 Z1437 84),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4026⟩,⟨Z610,(R u98 Z1736 98),(R u126 (R u120 Z2793 120) 126),Z4119⟩,⟨(R Z827 u79 79),Z1991,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z827 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 Z2207 111),(R Z3919 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1260,Z2257,Z3946⟩,⟨Z404,Z1500,Z2604,Z4053⟩,⟨(R Z694 u142 142),(R u34 Z1811 34),(R (R Z2934 u59 59) u185 185),(R Z694 u142 142)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2052,Z3553,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨Z172,(R u18 Z1306 18),(R (R (R u45 Z2298 45) u47 47) u173 173),(R Z3968 u79 79)⟩,⟨Z498,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u120 Z2678 120),Z4076⟩,⟨Z780,(R u45 Z1867 45),(R u126 Z2997 126),Z780⟩,⟨Z1064,(R u34 Z2119 34),Z3756,Z1064⟩⟩,⟨⟨Z247,Z1401,(R u126 Z2374 126),Z3999⟩,⟨Z548,(R u98 (R u65 Z1692 65) 98),Z2733,Z4099⟩,⟨Z814,(R u98 Z1950 98),(R u63 Z3135 63),Z814⟩,⟨Z1148,(R u98 Z2163 98),Z3902,Z1148⟩⟩,⟨⟨Z333,(R Z1443 u90 90),(R u111 Z2466 111),Z4032⟩,⟨Z615,Z1751,(R u63 Z2823 63),Z4135⟩,⟨(R u18 (R u1 Z838 1) 18),(R u111 Z2002 111),Z3318,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1190,Z2223,Z3924,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1280,Z2262,Z3950⟩,⟨(R u65 Z434 65),Z1512,(R (R Z2620 u59 59) u179 179),Z4059⟩,⟨Z705,(R u98 Z1826 98),Z2947,Z705⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u120 Z2056 120),Z3613,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2329,(R Z3973 u79 79)⟩,⟨Z518,Z1646,(R u84 Z2682 84),Z4081⟩,⟨Z784,Z1894,(R (R (R Z3092 u59 59) u64 64) u188 188),Z784⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2131 34),Z3799,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1413,(R u127 (R u111 Z2416 111) 127),Z4017⟩,⟨(R Z560 u79 79),(R u34 Z1715 34),(R (R Z2748 u119 119) u125 125),Z4106⟩,⟨Z818,Z1970,(R u63 Z3139 63),Z818⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3906,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1469 u31 31) u157 157),Z2488,Z4037⟩,⟨Z621,Z1778,(R u120 Z2898 120),Z4143⟩,⟨Z934,Z2016,Z3327,Z934⟩,⟨Z1216,Z2229,Z3928,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u120 (R u84 Z1227 84) 120),Z2240,Z3935⟩,⟨(R Z377 u136 136),Z1479,(R (R Z2538 u81 81) u114 114),Z4044⟩,⟨Z650,Z1791,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4156⟩,⟨(R u84 Z951 84),(R u120 Z2040 120),Z3488,(R u84 Z951 84)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1293 18),Z2269,Z3959⟩,⟨(R u65 Z447 65),(R u126 Z1536 126),(R (R Z2641 u119 119) u123 123),Z4066⟩,⟨Z720,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z720⟩,⟨(R u84 Z1021 84),(R u45 Z2076 45),Z3641,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1389 u95 95) u123 123),Z2342,Z3981⟩,⟨Z529,(R (R Z1657 u95 95) u128 128),Z2700,Z4089⟩,⟨Z790,(R u98 Z1932 98),Z3112,Z790⟩,⟨(R u18 Z1093 18),(R u98 Z2148 98),Z3866,(R u18 Z1093 18)⟩⟩,⟨⟨Z310,(R u84 Z1428 84),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4022⟩,⟨Z595,(R u98 Z1731 98),(R u126 (R u120 Z2781 120) 126),Z4115⟩,⟨Z823,(R u111 Z1986 111),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z823⟩,⟨Z1167,Z2200,Z3915,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1247,Z2253,Z3943⟩,⟨Z401,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z4050⟩,⟨(R (R Z668 u79 79) u109 109),Z1796,Z2919,(R (R Z668 u79 79) u109 109)⟩,⟨Z961,(R u120 Z2045 120),Z3495,Z961⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1302 18),(R u45 Z2282 45),(R Z3965 u79 79)⟩,⟨Z455,Z1617,(R (R Z2646 u119 119) u123 123),Z4071⟩,⟨Z777,Z1852,(R Z2991 u62 62),Z777⟩,⟨Z1038,(R Z2112 u109 109),Z3649,Z1038⟩⟩,⟨⟨(R u65 Z237 65),Z1394,(R u126 Z2369 126),Z3989⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),(R Z2724 u181 181),Z4094⟩,⟨Z795,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),Z795⟩,⟨Z1139,(R u98 Z2158 98),(R Z3897 u79 79),Z1139⟩⟩,⟨⟨Z329,(R u84 Z1438 84),(R u111 Z2462 111),Z4028⟩,⟨Z612,(R u98 Z1739 98),(R u63 Z2817 63),Z4121⟩,⟨(R Z828 u79 79),(R u111 Z1993 111),(R u63 Z3238 63),(R Z828 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 Z2209 111),Z3920,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1273,Z2258,Z3947⟩,⟨Z405,Z1501,Z2613,Z4054⟩,⟨(R Z695 u142 142),(R u34 Z1813 34),(R (R Z2935 u59 59) u185 185),(R Z695 u142 142)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u120 Z2053 120),Z3559,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1341,(R (R (R u45 Z2299 45) u47 47) u173 173),(R Z3969 u79 79)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R Z1631 u31 31) u64 64) u160 160),(R u120 Z2679 120),Z4077⟩,⟨Z781,Z1875,(R u126 Z3003 126),Z781⟩,⟨Z1065,(R u34 Z2122 34),Z3765,Z1065⟩⟩,⟨⟨Z275,Z1404,(R u126 Z2375 126),Z4007⟩,⟨Z554,(R u98 (R u65 Z1694 65) 98),Z2736,Z4100⟩,⟨Z815,Z1955,(R u63 (R u45 Z3136 45) 63),Z815⟩,⟨(R (R Z1150 u31 31) u151 151),Z2166,Z3903,(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z336,Z1447,(R u111 Z2470 111),Z4034⟩,⟨Z616,Z1763,(R u63 Z2824 63),Z4136⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2007 u119 119),Z3321,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1213 84),Z2224,Z3925,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1282 u81 81) u90 90),Z2265,Z3952⟩,⟨(R u65 Z437 65),Z1514,Z2623,Z4060⟩,⟨Z713,(R u98 Z1827 98),Z2948,Z713⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u120 Z2057 120),Z3632,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2330 45),(R Z3975 u79 79)⟩,⟨Z519,Z1649,(R u120 Z2690 120),Z4082⟩,⟨Z785,(R Z1900 u109 109),(R (R (R Z3093 u59 59) u64 64) u188 188),Z785⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2132 34),Z3823,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1418 u20 20),(R u127 (R u111 Z2425 111) 127),Z4018⟩,⟨(R Z564 u79 79),(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125),Z4108⟩,⟨Z819,(R (R Z1979 u47 47) u167 167),(R u63 (R u45 Z3140 45) 63),Z819⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3907,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1470 u31 31) u157 157),Z2499,Z4038⟩,⟨(R u45 Z622 45),Z1779,(R u120 Z2901 120),Z4147⟩,⟨Z935,Z2020,Z3328,Z935⟩,⟨(R u120 Z1217 120),Z2230,Z3929,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u120 Z1228 120),Z2242,Z3937⟩,⟨(R Z378 u136 136),Z1481,(R (R Z2539 u81 81) u114 114),Z4045⟩,⟨Z652,Z1792,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4159⟩,⟨(R u84 Z952 84),Z2041,Z3489,(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1296 18),Z2270,(R Z3961 u79 79)⟩,⟨(R u65 Z449 65),(R u126 Z1542 126),(R (R Z2642 u119 119) u123 123),Z4067⟩,⟨Z721,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z721⟩,⟨Z1023,(R u45 Z2077 45),Z3642,Z1023⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1390 u95 95) u123 123),Z2344,Z3983⟩,⟨Z530,Z1659,Z2716,Z4091⟩,⟨Z791,(R u98 Z1936 98),Z3113,Z791⟩,⟨Z1129,(R u98 Z2151 98),Z3868,Z1129⟩⟩,⟨⟨Z314,(R u84 Z1429 84),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4023⟩,⟨Z596,(R u98 Z1732 98),(R u120 Z2782 120),Z4116⟩,⟨(R Z825 u79 79),Z1988,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z825 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 Z2201 111),Z3916,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z2254,Z3944⟩,⟨Z402,(R (R Z1497 u95 95) u125 125),Z2594,Z4051⟩,⟨(R (R Z670 u79 79) u109 109),Z1799,Z2922,(R (R Z670 u79 79) u109 109)⟩,⟨Z962,(R u120 Z2047 120),Z3496,Z962⟩⟩,⟨⟨Z139,(R u18 Z1303 18),(R u45 Z2284 45),(R Z3966 u79 79)⟩,⟨(R Z484 u2 2),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2647,Z4073⟩,⟨Z778,(R u45 Z1854 45),(R u126 Z2992 126),Z778⟩,⟨Z1048,(R Z2115 u109 109),Z3670,Z1048⟩⟩,⟨⟨(R u65 Z238 65),Z1395,Z2370,Z3993⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),(R Z2726 u181 181),Z4097⟩,⟨Z796,(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),Z796⟩,⟨Z1142,(R u98 Z2160 98),Z3900,Z1142⟩⟩,⟨⟨Z330,Z1439,(R u111 Z2463 111),Z4029⟩,⟨Z613,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2820 63),Z4122⟩,⟨(R u18 (R u1 Z833 1) 18),(R u111 Z1995 111),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u64 64) u191 191),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R u111 Z2214 111),Z3922,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1274,Z2259,Z3948⟩,⟨(R u1 Z414 1),Z1502,(R (R Z2615 u59 59) u179 179),Z4056⟩,⟨Z701,(R u34 Z1814 34),(R (R Z2938 u59 59) u185 185),Z701⟩,⟨(R u84 (R u82 Z999 82) 84),(R u120 Z2054 120),Z3582,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1343,(R (R (R u45 Z2300 45) u47 47) u173 173),(R Z3970 u79 79)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1632 u64 64) u160 160),(R u120 (R u84 Z2680 84) 120),Z4079⟩,⟨Z782,Z1881,(R (R Z3015 u90 90) u114 114),Z782⟩,⟨Z1069,(R u34 Z2125 34),Z3793,Z1069⟩⟩,⟨⟨Z282,Z1406,(R Z2377 u109 109),Z4011⟩,⟨Z558,(R u98 (R u65 Z1695 65) 98),Z2745,Z4103⟩,⟨Z816,Z1958,(R u63 Z3137 63),Z816⟩,⟨(R (R Z1151 u31 31) u151 151),Z2170,Z3904,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z342,Z1452,Z2476,Z4035⟩,⟨Z617,Z1764,(R u63 Z2826 63),Z4138⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2011,Z3324,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1214 84),Z2226,Z3926,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1283 u81 81) u90 90),Z2266,Z3955⟩,⟨(R u65 Z440 65),(R Z1525 u62 62),Z2624,Z4062⟩,⟨Z716,(R u98 Z1828 98),Z2958,Z716⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2059,Z3633,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z194,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u45 Z2331 45),(R Z3976 u79 79)⟩,⟨Z522,(R (R Z1654 u95 95) u128 128),(R u120 (R u84 Z2691 84) 120),Z4085⟩,⟨Z786,(R u34 Z1906 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z786⟩,⟨(R Z1075 u81 81),(R u34 Z2135 34),Z3848,(R Z1075 u81 81)⟩⟩,⟨⟨Z300,(R u84 Z1425 84),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4019⟩,⟨Z565,(R u34 Z1721 34),(R Z2751 u125 125),Z4109⟩,⟨Z820,(R (R Z1982 u47 47) u167 167),(R u126 Z3220 126),Z820⟩,⟨Z1156,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3909,Z1156⟩⟩,⟨⟨(R Z351 u79 79),(R (R Z1471 u31 31) u157 157),Z2511,Z4039⟩,⟨(R u45 Z628 45),Z1780,(R u120 Z2904 120),Z4149⟩,⟨(R u84 Z948 84),Z2026,Z3412,(R u84 Z948 84)⟩,⟨(R u120 Z1218 120),Z2231,Z3931,(R u120 Z1218 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
