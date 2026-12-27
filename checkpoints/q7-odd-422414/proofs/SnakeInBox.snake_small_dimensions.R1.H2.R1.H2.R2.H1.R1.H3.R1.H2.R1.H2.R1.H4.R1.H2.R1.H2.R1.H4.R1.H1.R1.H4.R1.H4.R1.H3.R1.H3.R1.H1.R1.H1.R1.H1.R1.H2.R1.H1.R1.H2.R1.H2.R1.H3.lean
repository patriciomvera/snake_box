import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524816023577) (lf 66527500754985) (lf 123159664394326)) (node (lf 936828446616682632) (lf 127007486189767) (lf 16712114419) (lf 936828446616682632)) (node (lf 102264984453258) (lf 123709085524113) (lf 3350935) (lf 102264984453258)) (node (lf 97318524510375) (lf 136903761928345) (lf 15033172003) (lf 97318524510375))) (node (node (lf 13355835527) (lf 549472143847866394) (lf 130307900334251) (lf 136354877866086)) (node (lf 10537345173) (lf 15638077641) (lf 7986896951) (lf 10537345173)) (node (lf 532509) (lf 14832804051) (lf 3178869) (lf 532509)) (node (lf 132504104607919) (lf 6510321693) (lf 105565330604086) (lf 132504104607919))) (node (node (lf 11476787339) (lf 1548475) (lf 7584211023) (lf 11476787339)) (node (lf 118209782161559) (lf 14027432139) (lf 8255332459) (lf 118209782161559)) (node (lf 1315106069726691362) (lf 119311441748119) (lf 136349106503696) (lf 1315106069726691362)) (node (lf 102816619585683) (lf 576514084792107088) (lf 128655343566906) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 811075) (lf 1085497268139327664) (lf 96216999387275)) (node (lf 972878684850667668) (lf 1712209) (lf 1056887) (lf 972878684850667668)) (node (lf 32438747488267) (lf 66526963769369) (lf 100066027552796) (lf 32438747488267)) (node (lf 31339772796967) (lf 1892455) (lf 14362001475) (lf 31339772796967)))) (node (node (node (lf 1204363) (lf 106115288719513) (lf 136904835915977) (lf 131955757547606)) (node (lf 1812127763) (lf 127008023109831) (lf 2007283) (lf 1812127763)) (node (lf 121506572230797) (lf 1728595) (lf 3350935) (lf 121506572230797)) (node (lf 96768768688294) (lf 8255152211) (lf 11677491246) (lf 96768768688294))) (node (node (lf 7305658333200028598407) (lf 103366643826858) (lf 129758144512170) (lf 133057014022256)) (node (lf 3691192343) (lf 8560262142083443769480) (lf 2039929) (lf 3691192343)) (node (lf 794649) (lf 16443449557) (lf 3219847) (lf 794649)) (node (lf 131954281685166) (lf 123709890863261) (lf 123157516910646) (lf 131954281685166))) (node (node (lf 86321394720907) (lf 12953559197) (lf 7449960495) (lf 86321394720907)) (node (lf 963853893275631750) (lf 15906513101) (lf 8255266875) (lf 963853893275631750)) (node (lf 30239724199943) (lf 14430134423) (lf 102264782405656) (lf 30239724199943)) (node (lf 1515699) (lf 123709823844560) (lf 12885450816) (lf 1515699))) (node (node (lf 113811198713999) (lf 1859779) (lf 4501537042520553046066) (lf 113811198713999)) (node (lf 3959660571) (lf 53331750412305) (lf 974959) (lf 3959660571)) (node (lf 129204361715851) (lf 123709622509769) (lf 113260167282716) (lf 129204361715851)) (node (lf 531455546046595094) (lf 4353927053985891008550) (lf 15436636262) (lf 531455546046595094)))) (node (node (node (lf 1105927) (lf 16711688377) (lf 136355080093896) (lf 126458870415456)) (node (lf 14161207443) (lf 8486430125394151096454) (lf 16712114389) (lf 14161207443)) (node (lf 990878240020267148) (lf 7718199315) (lf 3293509) (lf 990878240020267148)) (node (lf 1450033) (lf 8255004699) (lf 123156980039726) (lf 1450033))) (node (node (lf 109960827576454) (lf 1548349) (lf 62129722712109) (lf 109960827576454)) (node (lf 5838659603) (lf 5302214667) (lf 136905641238745) (lf 5838659603)) (node (lf 6509797401) (lf 1761367) (lf 100065222246416) (lf 6509797401)) (node (lf 32439284424723) (lf 1008927826794610844) (lf 133053121708086) (lf 32439284424723))) (node (node (lf 1171471) (lf 106115557171377) (lf 1974385) (lf 1171471)) (node (lf 1253401) (lf 1695823) (lf 16443482301) (lf 1253401)) (node (lf 127005338427527) (lf 1777753) (lf 117657945423896) (lf 127005338427527)) (node (lf 1548473) (lf 106994141352965631956762658) (lf 123158187999296) (lf 1548473))) (node (node (lf 927837190347636870) (lf 1745097) (lf 134706483716275) (lf 927837190347636870)) (node (lf 221195) (lf 132505178595529) (lf 8658034753) (lf 221195)) (node (lf 128655344099466) (lf 119311441666201) (lf 126454307012636) (lf 128655344099466)) (node (lf 101167352135830) (lf 127008828350631) (lf 16644595832) (lf 101167352135830)))) (node (node (node (lf 4764917767) (lf 33539064487979) (lf 4501501009324950700074) (lf 136354475212896)) (node (lf 7748434236364146507923) (lf 14027399367) (lf 8121147479) (lf 7748434236364146507923)) (node (lf 1812127759) (lf 963886882651390098) (lf 3162467) (lf 1812127759)) (node (lf 35737416622097) (lf 67075712827418) (lf 131953073193006) (lf 35737416622097))) (node (node (lf 2885902347) (lf 12953559227) (lf 16175177933) (lf 2885902347)) (node (lf 100615582834835) (lf 129206509461643) (lf 136905574121656) (lf 100615582834835)) (node (lf 6509764625) (lf 531473140380385302) (lf 117657408552976) (lf 6509764625)) (node (lf 16308953267) (lf 15034138830) (lf 113262180548666) (lf 16308953267))) (node (node (lf 3154239495) (lf 12953518256) (lf 132506990739664) (lf 3154239495)) (node (lf 119309428007061) (lf 495439944778039310) (lf 16376365244) (lf 119309428007061)) (node (lf 126456052375686) (lf 66526426882121) (lf 133051108442136) (lf 126456052375686)) (node (lf 2007229) (lf 133056343859394) (lf 131954281152576) (lf 2007229))) (node (node (lf 114908697043081) (lf 47834058006599) (lf 134156727763122) (lf 114908697043081)) (node (lf 102814874558603) (lf 132506252353741) (lf 3162371) (lf 102814874558603)) (node (lf 495422350444281894) (lf 136903762026649) (lf 136349911810076) (lf 495422350444281894)) (node (lf 35737953558553) (lf 127558852591782) (lf 128656685744206) (lf 35737953558553))))) (node (node (node (node (lf 1138823) (lf 12953526455) (lf 66528037642313) (lf 14362124374)) (node (lf 936845489248256140) (lf 113812943986823) (lf 136905641320661) (lf 936845489248256140)) (node (lf 1286173) (lf 132505178546321) (lf 3178789) (lf 1286173)) (node (lf 97318524510351) (lf 8265118743802991411352) (lf 100067235512366) (lf 97318524510351))) (node (node (lf 11208417415) (lf 549472143847800858) (lf 130307900137643) (lf 131957099724906)) (node (lf 117108525703317) (lf 15638143177) (lf 7986798679) (lf 117108525703317)) (node (lf 794653) (lf 16443416787) (lf 3277173) (lf 794653)) (node (lf 132503030849681) (lf 15101305045) (lf 13087719478) (lf 132503030849681))) (node (node (lf 11476885643) (lf 12685107357) (lf 7584210991) (lf 11476885643)) (node (lf 118209782145171) (lf 14832738507) (lf 1007731) (lf 118209782145171)) (node (lf 1368103) (lf 14564384967) (lf 85772107743256) (lf 1368103)) (node (lf 133603213631667) (lf 15101305049) (lf 131953878499386) (lf 133603213631667))) (node (node (lf 113809185431691) (lf 1630403) (lf 1990771) (lf 113809185431691)) (node (lf 972878684850667656) (lf 53331750412365) (lf 1056879) (lf 972878684850667656)) (node (lf 58827831894059) (lf 123709622509781) (lf 102265050841116) (lf 58827831894059)) (node (lf 31339772796951) (lf 4353927054535982596166) (lf 14362894422) (lf 31339772796951)))) (node (node (node (lf 1597579) (lf 136902151184567) (lf 136905372803273) (lf 133055269191766)) (node (lf 10403094675) (lf 127007486173319) (lf 16443662549) (lf 10403094675)) (node (lf 121506572181645) (lf 5839167571) (lf 3178821) (lf 121506572181645)) (node (lf 96768768688270) (lf 6241804315) (lf 13087653934) (lf 96768768688270))) (node (node (lf 84122371432583) (lf 103366643826842) (lf 129758144315562) (lf 136355548954736)) (node (lf 5838675991) (lf 1663051) (lf 4722911483303528562776) (lf 5838675991)) (node (lf 532497) (lf 16443482325) (lf 83572547584016) (lf 532497)) (node (lf 131953275027600) (lf 15101304989) (lf 126456051843126) (lf 131953275027600))) (node (node (lf 112710479126669) (lf 1548445) (lf 7449927759) (lf 112710479126669)) (node (lf 963870386017198226) (lf 15906611405) (lf 1007675) (lf 963870386017198226)) (node (lf 56628540203047) (lf 118211661586583) (lf 105563317338136) (lf 56628540203047)) (node (lf 1548467) (lf 1859683) (lf 13087801408) (lf 1548467))) (node (node (lf 113811198697611) (lf 11953940565911115726914) (lf 4501537042520552914994) (lf 113811198697611)) (node (lf 237595) (lf 62127843434513) (lf 70376932425838) (lf 237595)) (node (lf 129205167022219) (lf 136904298930391) (lf 117658213859356) (lf 129205167022219)) (node (lf 531454995955236886) (lf 128108608643271) (lf 15705071722) (lf 531454995955236886)))) (node (node (node (lf 1543626759) (lf 16711622809) (lf 136355549880520) (lf 128657893703776)) (node (lf 12013756563) (lf 8486466154191170060422) (lf 2007253) (lf 12013756563)) (node (lf 990895282651873428) (lf 133605092925651) (lf 3342661) (lf 990895282651873428)) (node (lf 35737416622125) (lf 67076383981642) (lf 11677769774) (lf 35737416622125))) (node (node (lf 1812062219) (lf 35738222026797) (lf 16175177963) (lf 1812062219)) (node (lf 3691175943) (lf 7181262859) (lf 136905641107641) (lf 3691175943)) (node (lf 4362313745) (lf 531473140380483654) (lf 102264245534736) (lf 4362313745)) (node (lf 63225878470707) (lf 1843415) (lf 136351656640566) (lf 63225878470707))) (node (node (lf 3154255887) (lf 106115490054320) (lf 132507057856721) (lf 3154255887)) (node (lf 101715094462601) (lf 44535523139655) (lf 15906611389) (lf 101715094462601)) (node (lf 127005875298439) (lf 66526426882133) (lf 123155503644696) (lf 127005875298439)) (node (lf 1515669) (lf 106994141370980030466244642) (lf 12885729344) (lf 1515669))) (node (node (lf 79724190736521) (lf 1745101) (lf 133605898215603) (lf 79724190736521)) (node (lf 483355) (lf 114912858284177) (lf 8657969249) (lf 483355)) (node (lf 1053944579064422538) (lf 136903762043033) (lf 128653330300956) (lf 1053944579064422538)) (node (lf 101167352037526) (lf 127558852821190) (lf 117661569302606) (lf 101167352037526)))) (node (node (node (lf 11208302727) (lf 33539064487963) (lf 4501501009324950503466) (lf 128658296356966)) (node (lf 86321931657363) (lf 14564270279) (lf 8121147447) (lf 86321931657363)) (node (lf 1745010702) (lf 1089988771729391762) (lf 3309923) (lf 1745010702)) (node (lf 62126769446959) (lf 1810525) (lf 133052584837166) (lf 62126769446959))) (node (node (lf 5033517067) (lf 106115557187741) (lf 131957302051020) (lf 5033517067)) (node (lf 118207768879251) (lf 927853687049044106) (lf 136905573990584) (lf 118207768879251)) (node (lf 6510092313) (lf 531472590289027094) (lf 123154966773776) (lf 6510092313)) (node (lf 12550824083) (lf 1843297) (lf 117660227125306) (lf 12550824083))) (node (node (lf 5301723143) (lf 581699) (lf 132506990739632) (lf 5301723143)) (node (lf 119309428007049) (lf 495439394686681102) (lf 15839494332) (lf 119309428007049)) (node (lf 7046832169) (lf 66526426882073) (lf 136349643374616) (lf 7046832169)) (node (lf 2007189) (lf 133056612294850) (lf 133053792796736) (lf 2007189))) (node (node (lf 114910844559501) (lf 56630687948871) (lf 133605831098546) (lf 114910844559501)) (node (lf 85772310036618) (lf 123709085556881) (lf 3187075) (lf 85772310036618)) (node (lf 495422350444281870) (lf 136904298930377) (lf 11677319203) (lf 495422350444281870)) (node (lf 66524816023607) (lf 127008761233574) (lf 131955220676686) (lf 66524816023607))))) (node (node (node (node (lf 1204359) (lf 12416639129) (lf 136905372803303) (lf 126458199326806)) (node (lf 936845489248256136) (lf 127008023060679) (lf 16712114419) (lf 936845489248256136)) (node (lf 86322065875085) (lf 132506252353681) (lf 3309861) (lf 86322065875085)) (node (lf 97318524477583) (lf 9150593986187708924056) (lf 102266258800686) (lf 97318524477583))) (node (node (lf 13355901063) (lf 549471593488007194) (lf 129207851638955) (lf 133056611369066)) (node (lf 14295441557) (lf 14564270217) (lf 7986798647) (lf 14295441557)) (node (lf 204817) (lf 14295916693) (lf 3309941) (lf 204817)) (node (lf 132504104607889) (lf 123709890928797) (lf 113261912113206) (lf 132504104607889))) (node (node (lf 13624369291) (lf 12953559197) (lf 7449960551) (lf 13624369291)) (node (lf 118209782145159) (lf 15906480331) (lf 8255332411) (lf 118209782145159)) (node (lf 30239724216359) (lf 14564384919) (lf 95667712540696) (lf 30239724216359)) (node (lf 133602945163411) (lf 15101305041) (lf 133053390143546) (lf 133602945163411))) (node (node (lf 96216999387271) (lf 1663171) (lf 64329148555347) (lf 96216999387271)) (node (lf 972878684850651272) (lf 53331750412361) (lf 1007735) (lf 972878684850651272)) (node (lf 102816082649227) (lf 136903762043093) (lf 105563585773596) (lf 102816082649227)) (node (lf 531455546046693414) (lf 4353927054535982596134) (lf 15033172035) (lf 531455546046693414)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 136355549880550) (lf 136353804124246)) (node (lf 10403111059) (lf 127008023044231) (lf 16712114389) (lf 10403111059)) (node (lf 121508719730829) (lf 7718232147) (lf 3195205) (lf 121508719730829)) (node (lf 96768768655502) (lf 8255152203) (lf 113261375242286) (lf 96768768655502))) (node (node (lf 110511187370119) (lf 103366643761306) (lf 129207784521898) (lf 136355683172466)) (node (lf 47832447000599) (lf 5302231115) (lf 4722911483303528562744) (lf 47832447000599)) (node (lf 794641) (lf 16443416725) (lf 85771570872336) (lf 794641)) (node (lf 131954281685136) (lf 14832803997) (lf 128655075131446) (lf 131954281685136))) (node (node (lf 112159850864778) (lf 4362575921) (lf 7449927727) (lf 112159850864778)) (node (lf 963870386017198214) (lf 14832738445) (lf 16443613405) (lf 963870386017198214)) (node (lf 100617059360903) (lf 14430036119) (lf 13087473688) (lf 100617059360903)) (node (lf 1466517) (lf 63229100089443) (lf 113262583201856) (lf 1466517))) (node (node (lf 113811198697607) (lf 1646787) (lf 4501537041969656250418) (lf 113811198697607)) (node (lf 3959660571) (lf 132505178595533) (lf 8658034801) (lf 3959660571)) (node (lf 102266259726474) (lf 123709622509721) (lf 123155772080156) (lf 102266259726474)) (node (lf 100617327796375) (lf 128108608643239) (lf 16107724912) (lf 100617327796375)))) (node (node (node (lf 4764852231) (lf 136902151184537) (lf 1925227) (lf 131956428636256)) (node (lf 14161240211) (lf 8486466157489704943750) (lf 8121147507) (lf 14161240211)) (node (lf 990895282651873420) (lf 133604958691475) (lf 3211591) (lf 990895282651873420)) (node (lf 35737416622121) (lf 67076383981594) (lf 126455514972206) (lf 35737416622121))) (node (node (lf 2885804043) (lf 35738222026781) (lf 132507057873101) (lf 2885804043)) (node (lf 5838659591) (lf 129206509478091) (lf 136904835801273) (lf 5838659591)) (node (lf 6509797393) (lf 396364601467912214) (lf 105562780467216) (lf 6509797393)) (node (lf 12550856883) (lf 1843407) (lf 105565599039546) (lf 12550856883))) (node (node (lf 5301739535) (lf 12953551032) (lf 132507057856689) (lf 5301739535)) (node (lf 119307280507017) (lf 495439944778072134) (lf 16376496348) (lf 119307280507017)) (node (lf 100067236438150) (lf 66526963769431) (lf 128653061865496) (lf 100067236438150)) (node (lf 2007225) (lf 133606435250403) (lf 126456722931776) (lf 2007225))) (node (node (lf 97316511015053) (lf 116561924391106) (lf 134156727894226) (lf 97316511015053)) (node (lf 3959644171) (lf 123709085573265) (lf 8657969217) (lf 3959644171)) (node (lf 4094042157) (lf 136904298930389) (lf 131951865233436) (lf 4094042157)) (node (lf 100617260679318) (lf 127558852821158) (lf 123159127523406) (lf 100617260679318)))) (node (node (node (lf 10134610055) (lf 32439015923739) (lf 4501501008774590709802) (lf 131956831289446)) (node (lf 117108257235091) (lf 15638012103) (lf 7986896999) (lf 117108257235091)) (node (lf 237593) (lf 1744981) (lf 3342691) (lf 237593)) (node (lf 62125695688721) (lf 6510321749) (lf 136351119769646) (lf 62125695688721))) (node (node (lf 10403029131) (lf 12953559227) (lf 7584211051) (lf 10403029131)) (node (lf 100615582834823) (lf 1053954476615417994) (lf 136904768684216) (lf 100615582834823)) (node (lf 6510092305) (lf 14564384979) (lf 131951059927056) (lf 6510092305)) (node (lf 16308986035) (lf 6510321753) (lf 123157785346106) (lf 16308986035))) (node (node (lf 43433863536647) (lf 614467) (lf 132506990543024) (lf 43433863536647)) (node (lf 828746454143238280) (lf 14027448519) (lf 134156258083004) (lf 828746454143238280)) (node (lf 1400875) (lf 66526963769429) (lf 10469269532) (lf 1400875)) (node (lf 1098981675520901268) (lf 827491) (lf 136352327729216) (lf 1098981675520901268))) (node (node (lf 114910844559497) (lf 47834057990151) (lf 2007157) (lf 114910844559497)) (node (lf 102265051635858) (lf 132505178579089) (lf 3293443) (lf 102265051635858)) (node (lf 495422350444249102) (lf 123709622395033) (lf 12885426211) (lf 495422350444249102)) (node (lf 66524279136297) (lf 1908841) (lf 133054732320846) (lf 66524279136297))))) (node (node (node (node (lf 1597575) (lf 16711622839) (lf 132506789404873) (lf 128657222615126)) (node (lf 936845489248239752) (lf 118210990497927) (lf 16443662549) (lf 936845489248239752)) (node (lf 121506572230805) (lf 8855378520966094717072) (lf 3326245) (lf 121506572230805)) (node (lf 96218744414351) (lf 6241804363) (lf 105564793733166) (lf 96218744414351))) (node (node (lf 13356032135) (lf 103916399648939) (lf 129758144512202) (lf 136355146301546)) (node (lf 1237015) (lf 15638012041) (lf 7986667575) (lf 1237015)) (node (lf 532505) (lf 14832836821) (lf 3187075) (lf 532505)) (node (lf 105564995960976) (lf 15101305037) (lf 117659958689846) (lf 105564995960976))) (node (node (lf 13624500363) (lf 1581245) (lf 7449960527) (lf 13624500363)) (node (lf 819738705199775878) (lf 14832771277) (lf 1007723) (lf 819738705199775878)) (node (lf 56628540153895) (lf 14430134471) (lf 100065759117336) (lf 56628540153895)) (node (lf 133603213598867) (lf 15101272273) (lf 136351925076026) (lf 133603213598867))) (node (node (lf 113809185431687) (lf 1728707) (lf 4501537042520553046098) (lf 113809185431687)) (node (lf 1269787) (lf 62128917192783) (lf 1007727) (lf 1269787)) (node (lf 129205167055019) (lf 119311441764505) (lf 13087506460) (lf 129205167055019)) (node (lf 531455546046693398) (lf 4353927054535982366758) (lf 15033983072) (lf 531455546046693398)))) (node (node (node (lf 106662426919046) (lf 12953526425) (lf 131957033582792) (lf 15033213024)) (node (lf 12013723795) (lf 7896134315035445444742) (lf 2040053) (lf 12013723795)) (node (lf 846763051944411276) (lf 5839151123) (lf 3260741) (lf 846763051944411276)) (node (lf 96218677297294) (lf 8255070235) (lf 117659421818926) (lf 96218677297294))) (node (node (lf 110511187435657) (lf 102816283967642) (lf 1941613) (lf 110511187435657)) (node (lf 3691175955) (lf 7181295691) (lf 4722911483302723125304) (lf 3691175955)) (node (lf 794689) (lf 9003002018649834406036) (lf 95667175669776) (lf 794689)) (node (lf 1466419) (lf 14832738461) (lf 131953610063926) (lf 1466419))) (node (node (lf 112160656171146) (lf 576496490458316848) (lf 7449731119) (lf 112160656171146)) (node (lf 963870385950048390) (lf 15906480269) (lf 16443613373) (lf 963870385950048390)) (node (lf 127005875364007) (lf 972895731106496662) (lf 113259898847256) (lf 127005875364007)) (node (lf 2007219) (lf 106993846205060452603936802) (lf 117660629778496) (lf 2007219))) (node (node (lf 927820697673220230) (lf 1679561) (lf 134706483716307) (lf 927820697673220230)) (node (lf 221203) (lf 114912858316945) (lf 8658034785) (lf 221203)) (node (lf 128654538793098) (lf 136903762043081) (lf 10469810204) (lf 128654538793098)) (node (lf 101167352135846) (lf 128108608413863) (lf 16241942642) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 1531963) (lf 4501501009324950700106) (lf 133055940280416)) (node (lf 14161436819) (lf 1646665) (lf 8121147495) (lf 14161436819)) (node (lf 990895282651824268) (lf 133605092909203) (lf 3318163) (lf 990895282651824268)) (node (lf 62125695688745) (lf 67076383916058) (lf 128654538260526) (lf 62125695688745))) (node (node (lf 5033287691) (lf 33539064438813) (lf 15906726093) (lf 5033287691)) (node (lf 5838921751) (lf 129206375243915) (lf 136905574121688) (lf 5838921751)) (node (lf 6510092317) (lf 531473140380483606) (lf 113259361976336) (lf 6510092317)) (node (lf 12282388627) (lf 1761487) (lf 13087752250) (lf 12282388627))) (node (node (lf 3154239499) (lf 12953551024) (lf 132507057660081) (lf 3154239499)) (node (lf 119307280490633) (lf 495439944778072078) (lf 16376496316) (lf 119307280490633)) (node (lf 126455515504774) (lf 53332287348761) (lf 131951596797976) (lf 126455515504774)) (node (lf 1548437) (lf 128658297348290) (lf 128655746220096) (lf 1548437))) (node (node (lf 97316510998665) (lf 1630279) (lf 134156727894194) (lf 97316510998665)) (node (lf 102814874558611) (lf 132505178595473) (lf 8657838145) (lf 102814874558611)) (node (lf 1433647) (lf 123709622493337) (lf 133051376877596) (lf 1433647)) (node (lf 1515577) (lf 1044962122311188646) (lf 126457662455886) (lf 1515577)))) (node (node (node (lf 11208351879) (lf 549472143847866410) (lf 130307900334283) (lf 133056342933606)) (node (lf 10537312403) (lf 14564335817) (lf 7986896983) (lf 10537312403)) (node (lf 237585) (lf 14564368595) (lf 3285391) (lf 237585)) (node (lf 106114751783057) (lf 6510321741) (lf 102266795671606) (lf 106114751783057))) (node (node (lf 10403045515) (lf 12685107357) (lf 7584211047) (lf 10403045515)) (node (lf 118207768879239) (lf 1679437) (lf 1121530463204868280) (lf 118207768879239)) (node (lf 811043) (lf 119311441748167) (lf 133050571571216) (lf 811043)) (node (lf 16308920467) (lf 8657838169) (lf 126456320278586) (lf 16308920467))) (node (node (lf 5301985295) (lf 680003) (lf 132506722107568) (lf 5301985295)) (node (lf 972861642219094152) (lf 936862535504150670) (lf 1056891) (lf 972861642219094152)) (node (lf 32438747504683) (lf 66526963769417) (lf 95667980976156) (lf 32438747504683)) (node (lf 1499191) (lf 958565) (lf 13826023502) (lf 1499191))) (node (node (lf 792713258540826760) (lf 98531217821732469624815622) (lf 1675403390463279188) (lf 792713258540826760)) (node (lf 102265051635850) (lf 132506252353737) (lf 3326211) (lf 102265051635850)) (node (lf 495421800352890894) (lf 136904298930329) (lf 14362001443) (lf 495421800352890894)) (node (lf 66524279136281) (lf 66528037642343) (lf 136353267253326) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c317c44105a9 0x10fc22085f68c63 0x18d614f82748c67 0x165231bc49707c5) (w 0x166231cc61d0886 0x18e631c843f089a 0xfca31dc05302f5 0xdc413a463d87aa)) (q (w 0xffc24b84aa8c7f 0x190e26584ea8c83 0x191624b843f09d5 0xf92323c1fb03c9) (w 0x109a324c1ef0286 0x9d2325c26504d2 0x63a177c2ef05e6 0x5340f9464d82ce))) (q (q (w 0x29c0f8464f817a 0x194e1fe84aa8ca3 0x195624b84990c09 0x195431084a30c19) (w 0x167424c858e8cab 0x126425385b28caf 0x183424d85a68cb3 0x126c2d5465b8cb2)) (q (w 0x129431045ab892e 0x5ea2d5c5ab0b66 0x4ac29d465d82c6 0x71c007465f825e) (w 0xa741f784108cc3 0x198e1ff84ae87df 0xfd2332c43308b1 0x16842ea8405029e)))) (q (q (q (w 0x199e2ee85d90b0e 0x11e2334c3730979 0x10cc213466b8902 0x92412185b48cdb) (w 0x19c620584b68cdf 0x16f2339c5e3001d 0x13dc2de46758486 0x172c00746778b6a)) (q (w 0x19ee2f3800e8cf3 0x9d233ec5b7001d 0x1a061d3867f8746 0x62231fc3670c7d) (w 0x2407e4683829e 0x126c2d240fd81fe 0x129c2d040ff8bfe 0x168c00746858b9e))) (q (q (w 0x169c0fd860c8d0f 0x53c0fa46898b9e 0x17440fd86188d17 0x126430c468d8b52) (w 0x142c135468f8c02 0x50428085068d23 0x141e24084ba8a03 0x1a4e2ee84950bb5)) (q (w 0x1a562d0849b0bb9 0x1a5e2d4849b0c31 0x1a662e7849f0bb5 0x11da34dc1a104a5) (w 0xf54214469d8902 0x1a8618683948d3f 0x1772351c481096d 0x1812352c4ed09ea))))) (q (q (q (q (w 0x1862353c609080a 0x1772354c4ed09e6 0x1862355c5d109de 0x1aae35584f709e2) (w 0x1ab62ca84050b31 0x9541bf81d90975 0x72c0f746af8412 0x131c26585c08d63)) (q (w 0x17a421f85ec8d67 0x1ac60a786b08d6b 0x63a35bc14f07f1 0xc342ed46b9829e) (w 0x161c22785cc8d77 0x98c13483fa8d7b 0x1b062c5800e8d7f 0x1042361c5df001d))) (q (q (w 0x1b1622e845b0542 0x1b1e251849d0c15 0x1aa430a84ef0c55 0x2e40e081f08d53) (w 0xa7c151845e8d93 0x163c1aa859c8d97 0x164422486128d9b 0xbc420382a88d9f)) (q (w 0x1b4e11585bc8da3 0x8aa36ac1b30441 0x7aa36bc1c903a2 0x149c27c46d98366) (w 0x50400085030db7 0x1b7e1fe84ac8dbb 0x2370c19102f9 0x88a27cc4fb09f2)))) (q (q (q (w 0x6bc0f344fb82ba 0x1b960a181e88dc7 0x7e60fc81fb0ab5 0x1b9e2e381630b39) (w 0x5fa374c2f104e9 0x52c0be46eb8296 0x1bbe21984288ddb 0x1362378c47d08d1)) (q (w 0x1352379c47d0462 0x2a40f346f58866 0x1be60d981e68def 0x1bee26d81d909a9) (w 0x116237ec24709b1 0x8f426c46ff880e 0x12be1ad84ae8e03 0xfca381c1ff0bb9))) (q (q (w 0xc9c13a47058502 0x1c2620884588e0f 0x175a385c37b04e9 0xc8413a470d8856) (w 0x1c460d9846a8e1f 0x105a389c40f096d 0x55c0fa47158796 0x15362a6800e8e2f)) (q (w 0x1c6612c81d104ad 0x1b6c285471b8356 0x1b7236dc26b0002 0xbfc13a471d8362) (w 0x1c861e584768e3f 0x8ba391c1c303e9 0xca426a47258386 0x1ca6076856a8e4f)))))) (q (q (q (q (q (w 0x11d2395c29b051d 0x70c23d472d8656 0x1cc60db81f08e5f 0x1a82399c49509d5) (w 0xac436d47358996 0xa641fc4737855a 0xf5423a47398542 0x1cf60e884ba8e77)) (q (w 0xb5a39fc47d0955 0x117a3a0c44105ce 0x3cc1cb4743880a 0xc3c18586da8e8b) (w 0xdf41bb82748e8f 0x1c2e1ba870a8e93 0xe5a38fc2f90e3d 0x1d2e26382af01d6))) (q (q (w 0x8a220ec2af0839 0x13aa3a6c1cf03b2 0x125c275474f889e 0xad421b84268ea3) (w 0x11d40e7847a8ea7 0x1d5e24584748eab 0x91c12a475987aa 0x1d7624584788eb7)) (q (w 0x4bc3afc75b0b0d 0x2b419c47618b22 0x1d961ad83388ec7 0x1d9e1bb80a501c1) (w 0x1da60ea81c908f1 0xd3c19486e308f1 0x9ec3b2476b8152 0x31c054876b0b1e)))) (q (q (q (w 0x126c3ac85950012 0x31e2c1854503fe 0x48c07280a30abd 0x1dae09785868ecb) (w 0x1db62c88765041e 0xd3c1d980d30ec1 0xa442c680c706ce 0x14ba069c58b0eb2)) (q (w 0x34c3b64761825a 0xa4406383b306ce 0x34e2c6858b0eb2 0xee406787690ecd) (w 0x162c14880c70012 0x31e3ac858d01a6 0xce2069c1c90975 0x15123b3c583094a))) (q (q (w 0x9ec3b38379015a 0x34c1a883650b1e 0x16542c1848308f2 0x1da621985988ecf) (w 0x2dc19c476d89da 0x1d9c063859c8edf 0x1512063c7590b1a 0x11e406983790252)) (q (w 0x16423b3c5910906 0x3723b8c3b50252 0x96405182df00fa 0x161c2af8063041e) (w 0x4b409781230a5e 0xed42c887710a8a 0x1da6279876880c7 0xedc14980cf00c5))))) (q (q (q (q (w 0x1d64004858b018e 0x31e124825480c7 0x161c2af8773841e 0x1dc42a2812f0246) (w 0x1d6a3b8c3b50b22 0x161c2a28775841e 0x1dde2c8812f0252 0xd3a3bcc3bb0771)) (q (w 0x4a42a280c106ce 0xedc031858b0522 0x1612148c3b30b22 0x70c3ae477b8c86) (w 0xa463ac82908efb 0x31a3bfc1230abd 0x161c2af87818412 0x4a409781230a8a))) (q (q (w 0xed43c2c5910f07 0x1df63be877a8f0f 0x163c2c6844b0946 0xa443c387590b2a) (w 0x1da42c8406380c6 0x120c23c80d30e16 0x18c148c76d0b3a 0x1d5a031c2730b16)) (q (w 0x18e0318757883e 0x162c139870b0ecd 0x1d9e241847901a6 0x198423d8421045d) (w 0x163422586428ed3 0x162c3b485850ee2 0x1da62ca859d0936 0x3c3b480930eb9)))) (q (q (q (w 0x1da63b3858b00c6 0x11ec216866102d9 0x9cc2c582908edb 0x160c0e2875c8523) (w 0x1db41ea82910ed2 0x18e2c58063001e 0x16543aec44b09d5 0x18e3ab80628ed3)) (q (w 0xe843abc2430abd 0x1e1e0dc84788edb 0x1d923bec4970ef9 0x161c1b3802b041e) (w 0x4b409785450a5e 0x18c1d985910252 0x144e289826a86cf 0x2041e483a5009d))) (q (q (w 0x14402a852f0056 0x1cdc16a82db05c2 0xd641ad830f0a8a 0x2dc19c833b06a2) (w 0x1de42c8877d0b06 0x112c1b3858f04f6 0x167424b87710b1a 0x164c2bd85890ece)) (q (w 0x44001831d04e6 0xfd2008c59500c6 0xa440084063804e 0x19042cc40118eb2) (w 0x18e41ff86368523 0xf2c31b43678b32 0xd9e1b385948c83 0xf8a3acc453096d))))))) (q (q (q (q (q (q (w 0xd9a3b2c44b07fe 0x128c27547678796 0x1de610782588ee3 0x1632148c2910b29) (w 0x12ea3bec36704f6 0xd441e04789841a 0xedc14982de8f17 0x7c401181568527)) (q (w 0x2ac19c478d83de 0xb9c1e0478f8a8a 0x4421b82748f23 0x3cc1ca40118b16) (w 0x1e5619187128f27 0x1e523cbc27b0665 0x142a3cac2750e16 0x142e13585190a4e))) (q (q (w 0x1c4a3ccc2ab0725 0x163c2ce833d090a 0x165400884a3092e 0x132c12085848f37) (w 0xc8c19084d909d6 0x162c279843704ea 0x1e6c31c85990022 0xb5417083c88f3b)) (q (w 0xd6405a80b10e6e 0xc842ce83330676 0x9d43ca831d063e 0x164c2bd8589086e) (w 0x18e400883090b16 0xed42c6827b0f36 0x1e742c883b30b1e 0x6943bc431d8b2a)))) (q (q (q (w 0x4a42c3852f0a8a 0xc723cac12f025a 0x2440f8431d8866 0x1cf639e84d88f37) (w 0x120413a831f0642 0x1e762c58011086e 0xfcc1fa8027051d 0x1e8614583fa8f3f)) (q (w 0x88a3d1c41307e5 0x1b3419947a581e6 0xc241a3858f0cae 0x1e743d182770022) (w 0x423d3c31d07aa 0x104c3cf4011868e 0x1e8c2c58011076a 0x164418e83d50f3a))) (q (q (w 0x101425b40118f4e 0x462198010863b 0xf021a3c2e70f15 0x120426a478b8736) (w 0xebc098855e8f3b 0x3cc11247a78f3a 0x1644340879c8f53 0x1e1a3d5c58b09e6)) (q (w 0x10414947ad890a 0x1e440b6858d0006 0xd442158591044e 0xe6c16182c7074e) (w 0x1e7426b84790e26 0x9d400887ab0902 0x9aa3d7c5990b16 0xf2c23a47b18a22))))) (q (q (q (q (w 0x1ed613d86368f67 0x13b41e5873f08e9 0x16642ca83ff092e 0x1ede2c6827b06ce) (w 0xffc24b84ed0955 0x1e2e3c584da8f73 0x16143c5876d0781 0x125c17384eb0996)) (q (w 0x166427686390b2a 0xadc0b5842a8f17 0xd3c05f80bb001e 0x146c1e9863704ee) (w 0x151413585110a2e 0xd441b0835f06ba 0x13ac26585850f16 0x162c2c9857b0b12))) (q (q (w 0xffc24b84ed08c6 0x165415f85990c72 0xedc2c8858d082a 0x135a3c5c59d0766) (w 0x1dec39f8479044e 0x125c27682b50856 0x165436687b707fe 0x163c2ce86390b32)) (q (w 0xf4c31b42278f16 0x9ac28885170a36 0x11f43dc835906a6 0x163413d868109aa) (w 0x16241138591076a 0x105423185930af6 0x16741ff8639057e 0x1e2c2c785950b32)))) (q (q (q (w 0x442c582750f5e 0x144617c8708844f 0x11e431bc1cb09ad 0x161239fc0110902) (w 0x1d5e07980eb0eae 0x16423bdc4ef0781 0x1c2438f82fd0ec2 0x162c13a80110e7e)) (q (w 0x6942974227844e 0x1cfe097812d0b0e 0x1d123b0c0b703cd 0x9ec1f147458996) (w 0x132c07683968f17 0x11e400886368f5f 0x1d923dbc2270906 0x28c1974765892e))) (q (q (w 0x109c02382ba8f77 0xe8c26a47bd8852 0x9ec3b384748f7f 0xe6c26a47678b2a) (w 0x1c24170877b0f83 0x164436687670ef7 0x163c2ce858d0f7e 0x13541d6877e8ecf)) (q (w 0x1d9c1da85910eff 0x121c00882270f6e 0x1cfc3624767844e 0x1644243877e8d8b) (w 0x4411387670766 0x1d9e11d822a844f 0x194a3bfc68109a9 0x162c32b879f0d9a)))))) (q (q (q (q (q (w 0xf543aa46538b3a 0x101422c4227844e 0x1f0e240859c8f6f 0x7ba3e2c0eb0729) (w 0x16123e3c1f10046 0x13b42ce47c98446 0x82c25d47ab8f56 0xf6613483d88f97)) (q (w 0xa5218cc2670631 0x98c147429584c6 0xaee13282ba851f 0xaf218dc2670635) (w 0x98c39542bd84ca 0xf7e1ef847e8e57 0xf4212dc25b04fd 0x4fc1e7427f827e))) (q (q (w 0x4fe09f83d2879f 0x1ac2140c2810da1 0x97439b425184a2 0x97e12f874684bb) (w 0x1d8a1e8c4a70edd 0x129c27543d386ae 0x13f627e800088ff 0x502000c4ff0001)) (q (w 0x14140a044ff8a06 0x140e286826a8283 0x1462135c50f04d5 0x14a428145058a4e) (w 0x9ae28f826a8a07 0x1ec227ec51709f9 0x1424000450d8a2e 0x9fe130827e8003)))) (q (q (q (w 0x4fa1e7c261079d 0xf7413f413f84c2 0x9fe1ee83ce84c3 0xf5a09fc3dd027d) (w 0x9a400743cf84d2 0x14262f4800e87bb 0x3a287c5ed001d 0x17ac00745178ace)) (q (w 0x147e24d86468a33 0x89c13a83230efd 0xd9a293c58b0022 0xff425b859d0a22) (w 0xf2c19983e306a2 0x149c184801108ee 0xd9e2ca84a3044e 0xd4e1ac83530a19))) (q (q (w 0xecc2c783b50ef9 0x146c09f43598b2a 0x16643dc835306b2 0xecc2c785890b26) (w 0x1204384859d0b2a 0x11f423784270582 0x4420a846306ce 0x9cc18c8097057e)) (q (w 0x9ec22582270a4e 0xecc2c783b50b1a 0x2dc19d43538b2a 0x7540f843598b06) (w 0xa3c23b83fb02aa 0xc640028091012e 0xecc1da82bb04e6 0xf5434f8427008e))))) (q (q (q (q (w 0xd4e008822706a6 0x13aa1b3c44509d5 0xb2c22e4511898e 0x166421c877e8a4f) (w 0x1c22294c58b09da 0x10c0b745e98872 0x1404887168c8f 0x2540b7822e8d63)) (q (w 0x3cc11046d18012 0x1cde15783988e2f 0xb2417c87ab0b31 0x17a62f485988e8f) (w 0x11ea396c3210e59 0xd9a3b7c4770646 0x16541d9858f0946 0x1df61a98597098e))) (q (q (w 0xc2426c87570731 0x9d4396848708ea 0x1634157858b07ae 0xd4c2cb84c7076a) (w 0x12a427685e88f57 0x162c1eb84750f86 0x1df43d5874706a6 0x25c35883588bd3)) (q (w 0x9cc2f483090632 0x1634251827b0f56 0x16541d983b50b1e 0x17a6223851086b3) (w 0x13aa358c44709d5 0x1264275477d8cae 0x1ec621d87be8f57 0x1eca3e1c0b504bd)))) (q (q (q (w 0x10bc1cc84170612 0x121c26c87bf0eae 0x111c2c582750d02 0x131c1da858d055e) (w 0xc623d9c3530b2e 0x25c18c47bf8122 0x1f3e0a981f28f9b 0x1c523e8c20f04a9)) (q (w 0x11643cf87d3885e 0x191c11447d5880a 0xecc3be47d78456 0x165c22384c70efb) (w 0x1f661da858d06a6 0x157a390c1af0e41 0x161a3edc249023a 0xdfc2a287db024e))) (q (q (w 0x120426c82c90792 0x1ecc1d387d90f3a 0x12e41f681ee8fb3 0x1f7e14686c08fbb) (w 0x14a23f0c58b0d01 0x14a63ec87b30912 0x1f6c2a2837f0791 0x13d42c3848109b2)) (q (w 0x1f843ec87b30e8e 0x16623edc5290b3a 0x14a42ce87db0faa 0xecc1da858d055e) (w 0xd641a985970b16 0x1ecc3a384e309be 0xf2c23343538fb2 0x9dc053833a8a53)))))))) (q (q (q (q (q (q (q (w 0x1ece25084ea8e8f 0x19fa3eac3b30b1d 0x3b41ca467f8b16 0x1e2e222878a8fb3) (w 0xcda3edc4c309d5 0x1f8e1ad87e18156 0x13642af832d0225 0xcb6073875701d6)) (q (w 0x1f9612a81d509b1 0x11043f3c4c30e65 0x16741da858d0fd3 0x1fae1a9859b0b32) (w 0x16523f6c44109d5 0x12543f047ef8f46 0x1fce00f800e8fe3 0x198a328c1af0ca1))) (q (q (w 0x1f42100c5950402 0x11f423346638472 0x92408f855e8feb 0x19fc1e483050a5e) (w 0xc343f185450fa2 0x166c24a83b30b1e 0x4ac2c347f786a6 0xf24182852f0fee)) (q (w 0x1fae3f5859d0cfe 0x163c18683510fe1 0x16523f8c3530b36 0x1fc42a247f78f2e) (w 0x9d43f5836306ee 0x1ef21b1c59d0b16 0x1f842a247eb8866 0x1e5e18687968fe3)))) (q (q (q (w 0xcda3fcc3cd082d 0x130427547fb8612 0x9dc13d87ee8ffb 0x167424a87ec8fdf) (w 0x1fba400c5990fff 0x1ccc2ce48038796 0x20163f685988e67 0x1362403c5e90b2d)) (q (w 0x123439e480983a2 0x203626188049017 0xd8c1ba867f1015 0x13aa1b1c58b04ea) (w 0x10ec26a467f893e 0x1ac42cb480f891a 0xea43e2855e9023 0xc3426183630736))) (q (q (w 0x13523e2c3530b36 0x200c16c481388fa 0x154220881308ce 0xb2417c852f0b32) (w 0x1f141e482e105f6 0xd8c1d9858f061a 0x167424a84c30b1a 0x95217cc3530b36)) (q (w 0x200e11d87c58412 0x10e41ed87ef0665 0x167424a858b086e 0xc341b183530b36) (w 0xd4c2cd83b30b1e 0x16341b183a70df6 0x10ea17cc2f906a2 0x9d424387c10022))))) (q (q (q (q (w 0x166c1e087ef8b16 0x194a409c59905ce 0x195c2f4859707aa 0x96a329c58d0b36) (w 0x100c00a85030a2a 0x1104255863105ae 0x1e042a2440385ce 0x160c09781290b0e)) (q (w 0x157c20187818936 0x16242c9839d0742 0xa441f082bf0b32 0xf0415783310b3a) (w 0xafe409859905ce 0x109c3d182b70fbd 0x4411383d5062e 0xa4432982bf0b2e))) (q (q (w 0x1634409859b0b3a 0x157c124876a8523 0xafe1cd83a109b2 0x11f42cc82e70782) (w 0x1632148c58d0522 0x5b421444039022 0x1f0426d846f0eda 0x11bc3bd46538736)) (q (w 0x89c008859d07aa 0xadc32987988ed7 0xc243b587bd084e 0x162c2018011044e) (w 0x11d2201c6570b36 0x121c18987c10fa6 0x12243e0476b84ea 0x1dac3e9c4390ef7)))) (q (q (q (w 0x4dc2c3476b8b16 0x135c1d7855f048e 0x1f7e244843909aa 0x9d424383130f0d) (w 0x126c2c187df0f0f 0x204e2cd858b0d62 0x194c23782b7084d 0xb1c37a42b78f82)) (q (w 0x194e1ea846f0e12 0x194c3ccc799084d 0xc241898275056e 0x204c2cb8011044e) (w 0x100c2cd859d0b16 0x136a148c58d0522 0x1662201c39b0eda 0x122437a476d8f22))) (q (q (w 0x1ef421382c31027 0x1bd240ac0110b16 0x205423786530e1e 0x4411384030eda) (w 0x132c26385850b2e 0x166c2c6858b0522 0xe404480008523 0xe6157841b0732)) (q (w 0xccc1c982d30781 0x18c400a825a85a7 0x96e173844105ae 0x1b6a329c7e90b39) (w 0xb6c172803500b6 0xff41f9827705aa 0xe6418884650956 0x9d41e68595065a)))))) (q (q (q (q (q (w 0x10bc21c84170836 0x12542bd85890b26 0x10541ed82af0986 0x1cca188c58b08c6) (w 0x10cc37d432d8986 0x1b6e223859708cb 0xe6c3298599065a 0x130c358432d8b1a)) (q (w 0x1172387c4950ca7 0x1c3c2cb84330e7e 0x1fb42cc83c105c2 0xcb42ce84950986) (w 0x1fe2196c58d0b22 0x10bc2198597055e 0x164419682908e1f 0x10cc1cd86fa8523))) (q (q (w 0xeb41d78274865b 0x92439fc4db0e67 0x48c097855f0b0e 0x76c26b47e98b16) (w 0x1c3e261870e8ff3 0x157a40bc4330fd1 0x162c07587570e7e 0x205c2cb4757872e)) (q (w 0x1f9c22084470b32 0xe4a3f3c59d0b1a 0x30413b834f0612 0x1ac424d85830c5e) (w 0x15140088597055e 0x1e621c9c2e706c2 0x1e6611383d50612 0x1e642cb82af0ead)))) (q (q (q (w 0xe4e1c987e88eaf 0xc4c40bc71508e9 0x165c13a82af090e 0x162c21780110872) (w 0xe4c2cc858d0fd2 0x443f443938b1a 0xe4c26385971033 0x1f9c2cd859d0d9a)) (q (w 0x165c1ea88148727 0x110422385950b32 0x96a40ac58d0896 0x96e15784eb092e) (w 0xd7c0088597098e 0xadc113481b86aa 0x165a15bc59b0fde 0x161426582b704b6))) (q (q (w 0xd542cc881b0806 0xe7c28185150b36 0xd7c1ae85890b26 0x121c18987ba84b7) (w 0x140e3e98274856f 0xe842af825b056e 0x166c40a83930736 0x1b341b085450fce)) (q (w 0x16742c8858b0522 0xd1c2cc425b8b1a 0x20042c642918b22 0x1e0440242b78986) (w 0x16740088597098e 0xadc2cd877b0b36 0x164414883a10abe 0x10cc40842918b1a))))) (q (q (q (q (w 0x130c2ce8495056f 0x157c12584d6868f 0x161c255813708fa 0x117422c81a507fa) (w 0xf0417082e90a5e 0xc9c3934393892a 0x16441a383928a2b 0x205a1a3c3510b3a)) (q (w 0x131c1578487063e 0x4421c859704ea 0x9d2393c58b085e 0x162c39385150fbe) (w 0x16441a3859b102a 0xd1e12d82910b1a 0x10cc2cb84470621 0xc461a8859d0df6))) (q (q (w 0x166c40a87270b19 0x1c9c28a85028e4f 0xe7c1ce83110b36 0x96c14883470736) (w 0x96e2c685910b16 0x161a148c13b0a89 0x1bec1d8812f0ee6 0x96c219826f04e2)) (q (w 0x16741b085450776 0xc462cb859905a2 0xd1e142840707e5 0x1ffc24a86b10621) (w 0x10cc1c943118b3a 0x167424a83111022 0x8aa1c9c7ff0b32 0x69412b4503839e)))) (q (q (q (w 0x96a3bdc2490e4f 0x1c3c1ed8595068e 0xeec168858b0866 0x165a387c6fb08c6) (w 0x162421784330072 0x9e428986fb0af6 0xc3419b833304fa 0x16242c9870f0b1e)) (q (w 0xe7c1cd859d092a 0x1ffc2cc8393073a 0xe4c1cd86db0622 0x160a01cc7ff0b32) (w 0xe4e24d83118f06 0x144e01c87570b35 0xe4e2ce83931009 0xd1a36dc26f0f79))) (q (q (w 0xa6422c470f87aa 0x1c3c3624757853a 0x135212dc3bb04b6 0xb4412d47818912) (w 0xadc35885970b36 0x96e01c86cd0726 0xade22e82a108b5 0x1e1a358c70f0021)) (q (w 0x7c23c1c58b0872 0xd3c2398787840a 0x166c3c18347050a 0x16523c1c0c10b2a) (w 0x126c2c187830a26 0x15141c9825b092e 0xd44366859d06c2 0x8240d345138072))))))) (q (q (q (q (q (q (w 0x1164239830303e2 0xadc2038347069e 0x3043c185130eae 0x125c24d85950b06) (w 0x166c366835104b6 0x16741b085450072 0x1b6c3cc41a78726 0x1e4212dc58b07aa)) (q (w 0x69422f41a7834e 0x69c3ca859888e7 0xe5c01982da834f 0xfa400b825d09f2) (w 0x1a4428d813f0672 0xc3c1e082e30a1a 0x112c13d82d30616 0x4c16d40178b2a))) (q (q (w 0x165a171c27d0672 0xf5421345138c7a 0x1b6e12584da8d9b 0x11d21dec3bd034d) (w 0xd1c3b547578626 0x165c15784170796 0x165a1a3c42f0d62 0x13ac22388150e1e)) (q (w 0x201401c859b05a2 0x1c3e24387568d63 0x1da21efc3df0955 0xe1c31844ab8d62) (w 0x17a428946318666 0xff413d859b0b2a 0x9e4135852307be 0x16242c9863104ee)))) (q (q (q (w 0x1faa135c39d073e 0x13ac223859707aa 0xb442c585950fa6 0x163c13585990b36) (w 0x167401c83bd0956 0x106c2cb4279834e 0x1f22289c42f0866 0x144c26d84030462)) (q (w 0xb6c172825f006a 0xe1c1c582e305aa 0x9e4225827b0666 0x12ac2c7826b0b32) (w 0xe6c2ce857b0b26 0xef401c81a7073e 0x69c2748346806b 0xd432b84970b2a))) (q (q (w 0x1b6c01c859b0b3a 0x69c1d0855f0736 0xe62448476806b 0xe4a0d3c3d50372) (w 0xff41ef4035806a 0x98428283f30a42 0x1d7a135c3cb0b2a 0x83c2a24279826e)) (q (w 0x4dc09882790b0e 0xb56024811484f3 0xfd216dc47d0f71 0x8aa171c3fb053a) (w 0xf02172c47909a2 0x13941994347871a 0x1b3416187bc870f 0x11c426b438b87aa))))) (q (q (q (q (w 0xee21c9c22b071b 0x8b21dec3bb05a2 0x1992201c22f0396 0xf7a238c29f0546) (w 0xe7c1ce850d0a4a 0x142a1cec3ff0782 0x1d94317813f055a 0x11da1cfc27705ce)) (q (w 0xf541efc489037a 0x12412181148957 0x4b42af852f01f2 0x1346265858504f2) (w 0x1b02285c0110f01 0x151405d80bf09a2 0x83c2c344d186c2 0xb6016812f01c6))) (q (q (w 0x14bc33780f905a9 0x9e4096812f0abe 0x132c2c2802d0d82 0x130c2cd834f062e) (w 0xd842a284d1073e 0x16541ce835106ba 0xb9c28582970956 0x16242c988130b32)) (q (w 0x132c2c284e50b3a 0x130c2cd84c70b2e 0x135a13cc3bd006a 0x3e411642d588de) (w 0x166a0b5c16b073b 0x131c2cb84c31032 0x10cc362439f806a 0x2ec360446f8956)))) (q (q (q (w 0x26c04c44d1817e 0xa1c360866101ee 0xd842a284d1069e 0x166417383c106a2) (w 0xe6c2ce858b08de 0x5ac1de84c30b36 0xeec13783b10486 0x165c13c839f04e2)) (q (w 0xd42658585098e 0xa1e16a87bc8133 0xf041b0802d0a89 0xa1c219859905ce) (w 0xc5c1a4833d0d82 0xec4121816b0132 0xe6c1cf826f04e2 0x16142cd859704f2))) (q (q (w 0xef426584c3098e 0xb442c583bb006a 0xdf43f8402d8b3a 0xdf43c7403586a2) (w 0xc243fb409986a2 0xa1e04b86d084f3 0x165216ac6470455 0xabc13d85970c7a)) (q (w 0x14bc02a82d705b2 0xb8418082a10532 0x1ef420383d8862f 0x20441cfc4330cca) (w 0x167424a858b05fe 0x130c16882f904de 0x20142cd802d0b22 0x166c261859d092a)))))) (q (q (q (q (q (w 0xef60e181ee85f3 0x11be29781330b0d 0x6ae11e81ab04ad 0x1992100c2010b31) (w 0x111c2ca8597080e 0x9f432044d18896 0x97421383fd0b2a 0xaac219866504b6)) (q (w 0xe5c2cb830b061e 0x157c075874b072a 0x15ec2c9839b0756 0xecc2c7829705a2) (w 0x96e1a982ff09a2 0x10bc157826b082d 0x11642cb830b04f6 0xa8c23880350132))) (q (q (w 0x96c1e483510536 0x195c2c784630b3a 0xd4c17f84d10766 0xd6016859105f2) (w 0xff41e587b50b29 0x19941e487bd0716 0x131c2cb84710866 0x162c17f84d1006a)) (q (w 0xd4c137859d05a2 0x16441d9858f05f2 0xc5c1a94035805a 0xb43be859084b7) (w 0x9ae01a85990882 0x26212dc44104b5 0xa8c31e859504f6 0xf2204cc3530536)))) (q (q (q (w 0x71c18c425b84b6 0xf54266847508ee 0xd6c100427d8716 0x73417242018a8a) (w 0x9407d831901be 0xaa414a8003000a 0x8040e6c271005e 0x157c1e2858708de)) (q (w 0xb44138827d081a 0x26412d83ab0b16 0x167426585850b2e 0xd42cc826b098e) (w 0xd4c1d9858f0cae 0x806016859105f2 0x6ac0e6811d0a89 0x157c13e840d0402))) (q (q (w 0x26412d83ab078a 0x132c26385850b2e 0x195c01a859904d6 0xb442c583b30b1e) (w 0x164417c835304e2 0xabc16b402d805a 0x26624e875c806b 0x82c12941ab8b2a)) (q (w 0xfcc01381548403 0x7240f9402787ea 0x10d4213425b83ea 0x9f6205827484d7) (w 0xa561b7836504e9 0xb961f9829b0f3d 0xbe61c0837904e9 0xc2e19382c70c69))))) (q (q (q (q (w 0x1fa2187c48f0de9 0x12e218bc43308e2 0x13621b2c48f040e 0x11be24784178482) (w 0x166a268c4c30cfd 0x81c25d450b8fb6 0xd3a248c4910a1b 0x130c04c45138612)) (q (w 0x1486247831c8133 0x92c26c4523805a 0x2032317c48f0a4b 0xc42291c59b0a46) (w 0x16442cd85230942 0x1ef4161830e8623 0xc3e2c58433084e 0x6aa148c2910b0d))) (q (q (w 0x6ae2cd84c30622 0xc46138827306c5 0x148e22584410d59 0x1a0421b848f09a9) (w 0x12da1b1c58b06c6 0xd8c2048635891e 0x160a1b1c02d0356 0x81c2a28641815a)) (q (w 0xcec24784bb0426 0xc341b1859504f6 0xd8e016859b093e 0x1f52285c4410a15) (w 0x166a1b1c1ab06c6 0xd8e1b185970ca6 0x166c1b1849f0fa9 0xfb40f941ab8356)))) (q (q (q (w 0x194e202876c86c7 0x160a32bc1b503e1 0x19fe2cd84a10f0a 0x13aa1b1c4b506c5) (w 0xb42cd84c30a46 0x142c18b85988d5b 0xd0c1f943178356 0x1ab418b83db05ca)) (q (w 0x6ac168858b0cfe 0x12743cb43178b22 0xc5c04c85948a17 0xd443f040998b36) (w 0xc3424f837f0a8a 0xb404c836b0b1e 0x1e6204cc59b0356 0xcf42c741ab8022))) (q (q (w 0x6ae0d585950946 0xa6c172833f044d 0xc5e2c5863d07aa 0x6aa19fc4850a19) (w 0xa8c11380110f82 0xd942c141ab89ca 0x6ac18b8595094a 0xcfc0d5c48105a2)) (q (w 0x441c5879c8a1b 0x160a008c58b0812 0x442ca84a50a1a 0x120416881ab096e) (w 0x16520d5c02d0132 0xcf423a450d8ca6 0x194e09d8586867b 0xba42cc852f08e6))))))))) (q (q (q (q (q (q (q (q (w 0xba61e082e105ce 0xcf215fc2bf0a19 0xcf62c583e107ae 0x13642af82490ca5) (w 0xafc174839b0742 0xd441b98545067a 0xba604c802d0902 0x160c1b284a3057d)) (q (w 0x1204174858f094e 0x1644016809906a2 0x82c14842bf8356 0x1c5439642e9841a) (w 0x135c21782cb04ea 0x165420481d109b2 0x162c1748583094a 0x12ec15784e509d2))) (q (q (w 0xb404c8481096e 0x6ac2c882bf0b2e 0xafe05e87ce8357 0x5a174c1c30455) (w 0x10541138317052e 0xb442bd85890b26 0xb4c184809908c6 0x5e0d583510b22)) (q (w 0xb4e24281bd08f1 0xdcc21b87a70a89 0xb42c8858b052a 0x9e4113433d8132) (w 0xd4416882a30022 0x18c400b40118b1e 0x165413d83510b22 0xb40d58011062e)))) (q (q (q (w 0xcf42c782d10132 0x15140e1864084f3 0xc2411384790702 0x132c1c385850672) (w 0x1bd42cc422786a2 0x89c00b82790736 0x4418b859504f6 0xb424081ab05a2)) (q (w 0x201c19e858f0132 0x84c14840118356 0x90c1d840178422 0x6ae240879d09ae) (w 0x120425d80170b21 0x4601680990022 0x11da00bc1d109ad 0xf2c113c4750f9a))) (q (q (w 0x163c13d84a307c6 0x148c1fe83110766 0x120425b84090b2a 0x264008835306f6) (w 0xc341994011805a 0x2661e683e2805b 0x9d20abc40502ad 0x8340134279891a)) (q (w 0x203c13a4291897a 0xc5e26083668623 0x1bea199c0f30235 0x9aa19ec275086e) (w 0x9c41d8426b856a 0x10040a383e486cb 0xd9e1058254828f 0x89a1c3c2c30e0d))))) (q (q (q (q (w 0xbb437443d78962 0x11c428a827485db 0x101c38244018866 0xa46202829088e7) (w 0x12ea286c1af08d9 0x11f423545158426 0x148e21c86fa88d7 0x13aa297c30d066d)) (q (w 0x1984115457b8caa 0x1616055852e8b07 0x1a0419e4589893e 0x441da858c8b27) (w 0x133411340118eee 0x190624784ba8c63 0x91c329c48f09b1 0x91c16584d68cc3))) (q (q (w 0x162c15184b104ea 0x84425c467f864e 0x198433f8459099a 0x13bc2ce84f70b0e) (w 0x9e2330c4f30b32 0x91c26d84d90872 0x12fa33fc58b0816 0x135a356c211091e)) (q (w 0x1b0612386b1891e 0x1b0422a821104a5 0x1984356c6ad048e 0x13bc2ce84f70b0e) (w 0x136a330c4f30b32 0xca425c46c5848e 0x1b1421c82750422 0x162c14f830b0cfe)))) (q (q (q (w 0x13bc2ce84f70b0e 0x1b1633084f30b32 0xb1c26b832b04e9 0xa84229867f048e) (w 0x133c129458b8b16 0x1b0422b8211097e 0x161c33086c50b16 0x1664277859d09ee)) (q (w 0x12e222bc59109e6 0xc2c25b44bf891e 0x10dc26a458b89aa 0x19fe0d986f68cc3) (w 0x135a362c48909b1 0x1d2c2cb46d18912 0x15142c2859a8dd3 0x13841bd837f06a6))) (q (q (w 0x115c1d9858f06a2 0x75412a43538022 0x161c12387e48b0b 0xd4c37bc59d09e2) (w 0xd4e00884570786 0x161c22bc2110eb5 0x165a382c01109ea 0x9ec2cd830f0132)) (q (w 0x102c2ca835907b2 0x138c27083fd080a 0xecc2c783b50b1a 0x1ab42c384f70b22) (w 0x441a987050b32 0x135a04cc3530c6a 0x95c12a845503aa 0x16642788587048e)))))) (q (q (q (q (q (w 0x4404c859d09da 0x4404c86f6861f 0x1994374855e86a7 0xd4c1cd83c50756) (w 0x16641da858d061e 0x167427784ed0b22 0x12e2008c0110132 0xa8c209409983b2)) (q (w 0xd4e02f817a861f 0xd660c9819509fd 0x3be07780f109f9 0x3c61d483a504e9) (w 0x13621d2c23f0459 0xc7c23a44e38396 0x1940c6455f8652 0x165e0d1818a8b2b))) (q (q (w 0xc622ccc3d50abd 0x5640c7459d863e 0x1ba624282268d5b 0x63237bc171031d) (w 0xc7c3df47058346 0x1d5e0de82288e2b 0x10b421482c50575 0x1d760e3822a858b)) (q (w 0x27e04f80f70225 0x22e08a808b022d 0x1d7e11680930451 0x14ba3b2c2cb0e11) (w 0xabc1cb452f893e 0x10660b184188ed3 0xf923b5c7f5096d 0x1b941fd476d87fa)))) (q (q (q (w 0x143628681f48dcb 0x7ca3bbc08f001d 0x5541fd477d829e 0x16f40b186128f03) (w 0x1e160b6842c8f07 0x6bc0d9822f0b71 0xa2614483fa8f1f 0x136426b82cb0761)) (q (w 0x1e5e0c881788f2b 0xfea3ccc163043d 0x185a3d3c01f0042 0x102c22c47b588f2) (w 0x18de21b86368f73 0x18dc1338295044d 0x157c240847708ea 0x34e240847701a6))) (q (q (w 0x18de02f80530a6d 0x1ef605b84a7066d 0x197c2e8812d0a69 0x17323e0c0870f7f) (w 0x67c2ed47c980be 0xfc3f947cd8a7e 0x1d7c3e7c18b0312 0xa2c01447d3845a)) (q (w 0x1f7e171828e8fab 0x173a3f0c3d507f5 0x8a23f3c5d504f6 0x9dc1fd47e983a2) (w 0x1fbe05081128fd7 0x11e43f8c3210631 0x1fa60e487e88fe7 0x116a16cc2eb05b1))))) (q (q (q (q (w 0x97416b47f58866 0x1fde0a681f484bb 0x97a3ffc48109ad 0x10ea12fc2b1055a) (w 0x135c0b388018596 0x20160ea87e909b2 0xb12403c2410451 0x1fa412a480d82ce)) (q (w 0x59c216480f8472 0x1d7404a84789023 0x135c40084d88ebb 0x205611e82569027) (w 0x68411c880504a9 0x205e0a8818c900b 0xbee17d830104e9 0xc0600e80230319))) (q (q (w 0x1a041d848198eee 0x206e1958733058e 0x12ec40ec2a3081d 0x10c115481f8972) (w 0x20860e781d90e9a 0x136a411c02f01bd 0x116a40dc4d71036 0x132c3ec445b880a)) (q (w 0x123c12084d68fb3 0x209e21984d6904b 0x9d2414c30d08d9 0xa6c31e482b8606) (w 0xf54069482d8546 0x20c62038274905f 0x20ce2e3835b0a91 0x1d6a41ac2a10825)))) (q (q (q (w 0xd6c2a948378406 0xd5c30c483986aa 0x154241cc8390ab6 0xc1a1b0c60106c2) (w 0x1832183c27104e6 0x1f621b0c83906c2 0x73c0f743a18742 0x184c1ab85549073)) (q (w 0x63402081888aab 0xf4167804c9077 0x20f6089811709b6 0x1dda10ac21504a9) (w 0x20fe115822d02ca 0x392074c0e90441 0x112432e48418142 0xbe410988408cbb))) (q (q (w 0xa8c15380e49087 0x9a41ed44118822 0xd061a0871487b7 0x27a1c3c265070d) (w 0xbc43dc409f847e 0x1fde06287f68e2b 0xb20a3c49b028d 0x132420c402d893e)) (q (w 0x1fb627987ec8833 0x1b921cfc26d073d 0x12843b546e58936 0x32c00280cc908b) (w 0x10a402382ba8197 0x71c3ae40cd884e 0x106622484188ebb 0x1f8a423c4470839))))))) (q (q (q (q (q (q (w 0x9bc1cf47e38932 0xc5e24e8316873f 0x96a3fec49f0ff9 0x18c147414d829a) (w 0x5c2031c63d07aa 0x4fa424c1891076 0x72c0f8484b8a3a 0x213e00e81f2909b)) (q (w 0x11ea40fc14f103d 0x10c3e74851812a 0xfd417184128f9f 0x2156396822690a7) (w 0x109c42bc04702d9 0x215c36644298852 0x80c12a469f8d3e 0x216620284b890af))) (q (q (w 0x136242dc30d0731 0x1f7c1fd485d8756 0xaac157870c8fbf 0x217e29786008e1b) (w 0x7c2430c08d0455 0xf3423648638182 0x8b402280fa90cb 0x2b429740458ebe)) (q (w 0x1d7e0b387d281f7 0x63a117c1b5045d 0x70c11447d380ca 0xef401181f090cf) (w 0xa341fc48698386 0x7c427486b879e 0xa8414f84bc909f 0xa0e14182de853f)))) (q (q (q (w 0x7c2395c3450e55 0x53c0f7486d811a 0x21c6202802690df 0x1692143c28708f1) (w 0x12e2439c5f70296 0x1e2a43ac4d708aa 0x94a3c5c49d079a 0x21d6123848f10ea)) (q (w 0x106a43bc4810971 0x21e626481630892 0x88a43dc2af0be9 0x131436a487d8992) (w 0x21fe15787448dab 0x21d2440c23d0451 0x2a42a848758422 0x12840f34883816e))) (q (q (w 0x2ac2dd48858366 0x2ac2d348878a92 0x14ea441c8830a8e 0x13aa444c1250252) (w 0xd6c2c4488b89de 0x223617b845e8b13 0x223e005800d0201 0x1c82448c0b703d1)) (q (w 0x12b428f83e508fa 0x2240d881ea8e43 0x224e24786aa8113 0x3a44ac4890c2d) (w 0x8c0ec882110c2 0x73c0ea81ef03e2 0x225e02f85f49043 0x2266227805f02f9))))) (q (q (q (q (w 0xe6c1ca830d1129 0x2e433d8049022e 0x49c09085530ada 0x14c12a853b0ba2) (w 0x180426580f30236 0x29c0ed81d9076e 0x7540f781f10046 0x17c199489b839e)) (q (w 0x20842de889b0bea 0x73c2f381f1014e 0x186244dc59103aa 0x128424d8617090a) (w 0x22562618894913b 0x1b4e07380f30da5 0xf54013826b1061 0x113430a85f50c22))) (q (q (w 0x179c3678443089e 0x7642c248318b22 0x227444a84ea913f 0x227c449889b0b52) (w 0xc341968394912b 0x185436784e70c2e 0x73c0ec86d30886 0x113c2fa83b70c02)) (q (w 0x20c2196c8950b22 0x226c44a832d0916 0x122e1868710865b 0x182a369c2ed0cc9) (w 0x17e2388c4a1094e 0x18aa418c44f0892 0x1d2244ac4f509e2 0xdb42b583a90bc6)))) (q (q (q (w 0x226e0d4808286db 0x11e244ec19f04ad 0x21742b5489f8386 0xed42f9485d846a) (w 0x228e0af81789143 0x13aa3d0c1510f41 0x6ec11548a58892 0x14060fe8500914f)) (q (w 0x8aa454c0f70ce5 0xb8c13a48ab81ee 0x22be0b4818a915b 0x1bda458c7a70fbd) (w 0xdfc25d48b380da 0x4441b680e0916b 0xad421541038206 0xe6c1e448b7886a))) (q (q (w 0x6cc38b48b986a2 0x1dbc18c48bb8c16 0x3a42b548bd88f6 0x15ac3b9855081d3) (w 0x67c29c8125023e 0x121410884ba917f 0x17cc22086089183 0x180429c83b50346)) (q (w 0x13e2461c12f0256 0x196c27544f98166 0x72c0e4869a918b 0x1b7e23e86de8d37) (w 0x231e30283d50071 0x13aa464c01f02b1 0x92c36248cb89e2 0x233e38884ea919b)))))) (q (q (q (q (q (w 0x181420382f108bd 0x111c22282750be6 0x10e421986070926 0x131438b42f18bc6) (w 0xbe425e48d18366 0x235618283c891a7 0x169c0d988cd0c15 0x15ac09786010756)) (q (w 0x8842e785bb0242 0x235e2dd84cb01e6 0x1834304837f11a9 0x1b1246ac4f109ea) (w 0x15ac1d588d70462 0x173c09786010242 0x235446184ea91b3 0x49c2a8812b0a72))) (q (q (w 0x1822461c12f0c02 0x13ac26d844105e2 0x217446c87111186 0x132c46a88d70462) (w 0x15ac1da83ab0be6 0x48430085510a72 0x16ec09781270256 0x3a2178c5cf0b4e)) (q (w 0x1362074c4c50366 0x7dc12a485d8902 0x235608e85509187 0xbc617888bf0e31) (w 0x13aa45fc21104a9 0x236625288d7889a 0x22862c7844f1141 0x2260d880890441)))) (q (q (q (w 0x9d246dc42f0831 0x1b2e22e86cb0596 0x7a246ec2610831 0x5140f248df9106) (w 0x197430341e583fa 0x13e605784f891c3 0x5840a481450e39 0x13e408d48e382be)) (q (w 0x23960a286dc89f3 0x1c74000884b028d 0x6bc3cc40018362 0x34c34e81478c0e) (w 0x12e41fe83e50796 0x1294226814b0902 0x1fd4304484b8b4e 0x181c219869e91cf))) (q (q (w 0x163c22184490c12 0x4bc300469f85e2 0xbb2475c5cf11d3 0x10cc3db858b091a) (w 0x113c30486a70be6 0x1a9e30285e30886 0xf5423b86df07e9 0x1ccc20386d287eb)) (q (w 0x17cc21984db075a 0x112422786090c0e 0x181a36fc5e30886 0x1ca2353c4490d4e) (w 0x7a40fb82530492 0x5e40bf81910232 0x52c226822304a7 0xff41ff88e691db))))) (q (q (q (q (w 0x640be83e70322 0x1fd21f3c44d0026 0x54304817d0322 0xf941f483fd07fe) (w 0x7a4280851d027e 0x5840af800107ce 0x180c2f0860711da 0x60a5844d0afe)) (q (w 0x560b1825310f9 0x5840af83e70db9 0x178410f81e503d6 0x4fe0a5857f0c06) (w 0x181c09f81b30001 0x11340a58089002a 0x3a412486de8003 0x169c2dd869f0c16))) (q (q (w 0x5647582f10b1e 0x182439987390dfd 0x1064217843109b6 0x13f438e851b04c2) (w 0x181c394824901ea 0x78447183f50446 0x180c2f081af0362 0x181423185e30afe)) (q (w 0x2260a281490286 0x4302801509d5 0xbc42c785a70b76 0x1834277865b11d6) (w 0x4c38e40158c02 0x16ec265801481d3 0x22ec108884a802b 0x236c3ff40f58b4e)))) (q (q (q (w 0x181c34e83cb048e 0x9cc3968310827f 0x20bc0a341e584e2 0x4fc178858f0b76) (w 0x23ac07a8605105e 0x542dd82f10b1e 0x163c22185a7119e 0x21d430484f305e2)) (q (w 0x3d630088eb002a 0x15e02c805709f9 0x52c108876d10ed 0x34c41783cb0c0a) (w 0x132426286070c16 0x182422180f509ca 0x169c2dd801510ea 0x5647582f10b1e))) (q (q (w 0x183202cc1751145 0x13cc27540f59116 0x3d443a8609027f 0x163c2d384a5089a) (w 0x51e475860105e2 0x5b402083eb05bd 0xec445b826b056a 0x135c19586d305da)) (q (w 0x181c2f9843309b6 0x112422786df0c12 0xbc42c785e30886 0xe620b6c0150462) (w 0x12b40ad871d006e 0x11dc23d847d0612 0x15fc30185e107aa 0x7a40098179035e)))))))) (q (q (q (q (q (q (q (w 0xbc42c7817f0b4e 0x5b407a40138b76 0x180432d81470c0a 0x56e24384d881eb) (w 0x5b63ff880110b9 0x21d400a8231105e 0x51c30280f511d6 0x51c353813e802b)) (q (w 0x21d430482f10b1e 0x3d630088eb01ea 0x169c07a80150e21 0x117200ac5bb0996) (w 0xcc07440f58866 0x181c0b1887d02fe 0x182429c830501ea 0x66c0cc81950326))) (q (q (w 0x93c28f81e90322 0x13c42bf86030bc2 0x3d2019c14b089a 0x6643048539060a) (w 0x93c09fc1910336 0x5d62788607028f 0x4fe226813f02f1 0x7a401b819501d1)) (q (w 0xde20d817902fe 0x136c217813f0c0e 0x15fc30185e10432 0x8cc118814b089a) (w 0xcc11a856b0756 0x51a019c14b0a3e 0x10bc01b40e989e2 0x182429c830508ba)))) (q (q (q (w 0x6440cd81990326 0x3a43038163049e 0x13c42bf86030bc2 0x18140d9860b0d3e) (w 0x196c2e786890066 0xbc42c780150c1a 0xfd2074c5bb0b4e 0x236c22e413f89e2)) (q (w 0x14e4282830504c2 0x66c0cc83590c12 0x4fc303824f0322 0x6cc30580e90286) (w 0x13c42bf8603035e 0x173c34480330c0a 0x163c00a860d0cb6 0x3a62dd85a705e2))) (q (q (w 0x1a24074879902e9 0x163c00a860d0b9e 0x4a074c5bb05e2 0x10dc13a82e30286) (w 0x8cc27885e307aa 0x181434f82190436 0x183432d86890066 0x121c26d82f10b1e)) (q (w 0x8d42b583ab09b2 0x3a411880150b9e 0x16ec2d381b30c16 0x180c2f080368027) (w 0x141446e40378afe 0x181c01b814509fe 0x1a7c26d842f0026 0x180c0d982190c16))))) (q (q (q (q (w 0x1a2401986050afe 0xbc42c7860d0cb6 0xeac11982310b4e 0x16ec07482350ad6) (w 0x22b2009c0150b9e 0x182a01bc3d5090e 0x141413f803708d2 0x147c0a1814509fe)) (q (w 0x18142f1857f0c06 0x136421b847d0c0e 0xeac019860709b6 0x8d42b58013114a) (w 0x13c407482310466 0x169c2dd85cf0d12 0x183400a82f10b1e 0x1a7c30240138cb6))) (q (q (w 0xce178858f089a 0x5fc111811903d1 0x52c1fa8604806f 0x231a074c60b0286) (w 0x62d3860b0002 0x46621982470da1 0x6cc0d780010c0d 0x58c01b40018b4e)) (q (w 0x6cc044860a806f 0x169c00080370296 0xde19386ca8003 0x46430381630f49) (w 0x182c00084ed0c12 0x502000c5a70366 0x5fc0bc819700ae 0x15fc30185e100b2)))) (q (q (q (w 0x46430484ed01d2 0x169a02cc60b0b4e 0x8c43e8865b11be 0x1c7415987448113) (w 0xe6c1d5856b046e 0x1b142bf86030bc2 0x181c0448149028a 0x4118821900b2)) (q (w 0x6c40d7865b0c1a 0x62d381b30c16 0x1660fb879704b1 0x87438e805d0235) (w 0x178402c816102be 0x7840fe857f0c06 0x41da85f303c6 0x16ec0d9860b0066))) (q (q (w 0x54178858f0b4e 0x79a000c0130c1a 0x8c43e885a71106 0x1c5c11888c30e2e) (w 0x4009865b0b76 0x135c1e586f08003 0x58c30384330dde 0x4e118822502ba)) (q (w 0xce24082131169 0x173c01981270aa1 0x3cc00988d08067 0x6cc27584f50c12) (w 0xcc30587110b4e 0x163c2d385bb1142 0x173c000801505e2 0xe9c123885c8027)))))) (q (q (q (q (q (w 0x178c10885070e16 0x560098001002a 0xce07986d50b4d 0x85444188c30df1) (w 0xce2d380330462 0xca02cc2310da9 0x4c00a860b0e22 0x132c2d385bb0002)) (q (w 0xbf441540018b76 0x7bc41d88188027 0x5a00ac14f0efa 0x71418c401783aa) (w 0x182a019c4750abe 0x207443b405d892a 0xa8c39940898a0e 0x3a6283887710ba))) (q (q (w 0x117a08cc3030dfd 0x204a09fc4070606 0x46439f4141891e 0x10241c084bc828b) (w 0x7440f74147841a 0x7240fa41498396 0x5d60a7815f8efa 0x9f20cbc15d0f49)) (q (w 0x8144204199891a 0x1d2421c86da8363 0x15441d583050792 0x4ac093856b0a72) (w 0x23ac2e785e30242 0x7c406a808083c3 0x45c0a481cb030a 0x19ca0f1c2050142)))) (q (q (q (w 0x1840f881030126 0x36c01580d501ae 0x12c0f180870106 0x3562f183c90e92) (w 0x17c47085e30679 0x3541be83770b1e 0x17cc47580010792 0x14e4090856b0b76)) (q (w 0x173c09385510256 0x1e4125811681af 0xbec051820501ca 0x35a06dc5e3078e) (w 0x36c06a858f0336 0x49c2b585390aa2 0x41da81210256 0x78430488eb0b9e))) (q (q (w 0x35e090856a81ab 0x23ac2e780d50756 0x36e000820301ab 0x1d6a081c0d5018e) (w 0x17f206dc0d501b6 0x18b20f0c625088e 0xe720f1c499093e 0x29c29741e782ca)) (q (w 0x7f6036881683d3 0x63a10ac1670fa5 0x73c25d421980da 0x111c21e85fa8437) (w 0x113c22685f6843b 0x8d61aa852e843f 0x12e419382a30705 0xcc41dc42378976))))) (q (q (q (q (w 0x7e4381854a84a7 0x986198888283f3 0x189213ec48f0a29 0x1bb2159c4c3098e) (w 0x73c26b42b5889a 0x18ac219862685db 0x176421985d685e3 0xb2181c4430892)) (q (w 0x208426b431184ee 0x131c30943318482 0x110c2198614867b 0x13042fe43598d9e) (w 0x10dc17c439d8bf2 0x110c21985fa87cb 0x17e21f3c44f1062 0x110c2fd43e9898e))) (q (q (w 0x8fc28143f5889e 0x106e1b9827c8833 0xee2218c2130a0d 0xbf407a44698836) (w 0x11ee21986d085fb 0x1e1a256c1c30f0d 0x13fe06084c1836a 0x9f2280c1610e39)) (q (w 0x135c165850385f2 0x2162282c5cb09b2 0x1acc27545158902 0x147e0dc83d88a3b) (w 0x86e106821b10c5 0x15fe134826307e5 0xbe22f0c1bd0fad 0x44c08784bb059a)))) (q (q (q (w 0x284109823f0832 0x19c0a987d4859b 0x22a20a9c02b017a 0x9e425d460381f2) (w 0x9e642182f9005e 0x92c13c83af09b1 0x44213cc213091e 0x28406e46898096)) (q (w 0x28412581128d3f 0x1b2e37386268d4f 0x218a10dc3730435 0x9e2369c2050372) (w 0xd4429746db8bce 0x197c36d86188dbb 0x1b6e09781210ada 0x5ac33d81c11155))) (q (q (w 0x1b3c3088153047e 0x7720a9c4eb089a 0x28419684990dc6 0xb7c21286e48383) (w 0x3dc00780670516 0x5ac0e086d70fd2 0xbdc2d486010bce 0x1854308823f0d9e)) (q (w 0xee42758443089a 0x197c24c84f10022 0x16a405b81210ada 0x1b6c254868d0c02) (w 0x3dc33d416b825e 0x8143c641c181f2 0x54c32f428b836a 0x440b581210ada))))))) (q (q (q (q (q (q (w 0x180436d849909e2 0x12644654153825e 0x1b6c0a985f5089e 0x54e09786010022) (w 0x5ae2f3821301d1 0xa0a36dc32d09ad 0x109426d873305e6 0x70445e80670842)) (q (w 0x179c115822901ee 0x16a4346876085e7 0x5ac17981c3035e 0x131c33a86170c26) (w 0x139410b86010986 0x48432f856d0772 0x13620a9c12f02a6 0x179c28183af065a))) (q (q (w 0x13ac1ac86da82d7 0x440b586ab0d1e 0x4842b6416b825e 0x92c097816b05e7) (w 0x46a0b5c12f05e6 0x184a347c2210ca2 0x132c0b546db8cba 0x54e09781530b7a)) (q (w 0x17d20b5c41b0d55 0x1aaa36fc3b70e9e 0x197c2b686df04f2 0x1cca13cc5e70242) (w 0x15b423784b70812 0x185c09083730902 0x129425086190c22 0x16f42f382790936)))) (q (q (q (w 0x4bc00881530b52 0x7cc00d815684f3 0x13fc13c415781c6 0x9e609785bd02a6) (w 0x6f426b84210451 0x15b433a832d07be 0x130c30b85bd0242 0x4bc13c84c70c26)) (q (w 0x884059850084f3 0x20bc36d42218446 0x8cc0b088e48447 0x5ec0be80af0166) (w 0x183c346811b049e 0x5862d485e50b02 0x58411187b30c2d 0x17c22782b50c22))) (q (q (w 0x3cc26583b70bea 0x18420b0c16b0b52 0x50c12d416b8ea2 0x17d402f844f02fa) (w 0x440b080c1076e 0x586097815304f2 0x17c08d824d0441 0x6540c980f30996)) (q (w 0x64e2f285810c1e 0x16a412682050d1d 0xedc2fa805f0326 0x9e40b080f30996) (w 0x54e008812f02a6 0x1ffc06984210ead 0x20941f2827c82c3 0x65622485108327))))) (q (q (q (q (w 0x4f609b813d0a59 0x1760f1805d0c19 0x78e005800d0a11 0x8862d281fb0bfd) (w 0x1b1c302849f0c3d 0x4de09b85688447 0x93a119c1b31051 0x72423b424d8322)) (q (w 0xe361c6822884f3 0x109c13782c10e11 0x14121f2c433019a 0x13fe240869d0396) (w 0x176a280c21310ed 0x132c1e583d50466 0x160635e84ea8a0b 0x1014219858b0cc9))) (q (q (w 0x179633785648b17 0x130c307c82f0bb5 0x131c46c85868cbf 0x176233ac5d50bae) (w 0x23642ea468f8e82 0xf7c2da46c78b42 0x130c2ed86db8996 0x1b8e09185648dbf)) (q (w 0x5862da81610cde 0xe36212841f0719 0x46c170805105bd 0x9dc1c4838f0782) (w 0xe3405b83390f7a 0xd5409185650486 0x176c36f81610bba 0x94c26584c30b6a)))) (q (q (q (w 0x16842ea84a50ba2 0xd1c3a041618d8e 0x13e4348438985ce 0x1d0415682b10722) (w 0xe241ae835f071b 0x34c2ee83e50bb2 0x16842e4857d0ba6 0xe3e26185db0b9a)) (q (w 0xe4a0c9c5cb0325 0x48c07385650486 0xd1c16b43918236 0x11343b6866485af) (w 0xd1c17082d6868f 0x129422683890bb2 0x2cc12e42d78296 0xd1c1c882e1015e))) (q (q (w 0x174c1c685d90866 0x129422685c90afa 0x176c26585b50296 0xd741af83cb0986) (w 0xf2c0c985dd05ae 0x1f2426585b5071e 0x5842e783b70b9a 0x1b1c2d085d50ba2)) (q (w 0x54c2d085870cea 0x2ce23486aa815f 0xefc29784ff0bb5 0x168405b85d10d56) (w 0xf3c05983b70b9e 0x2ce05980ae82c3 0x64e2e5826b0a05 0xf643ce87330dc5)))))) (q (q (q (w 0x10cc05987150326 0x1aac27985d902c2 0x54c2e585d1015e 0x1734148868e815f) (w 0x120418e868e8167 0xee41b980b307b6 0x175c05785d1055e 0x54c2c387c90b9a)) (q (w 0x50c37080848167 0x1e041fd87a70036 0x161c0ca85d68037 0x2ce0a980b30d2a) (w 0x25c2ce829103c9 0x120434e8475044e 0xedc342851082c3 0x161c2eb84490166))) (q (w 0x128430740b382a6 0x2bc32f85a10b02 0x16020cac1530166 0xf5436d41e58d2a) (w 0x79412ec4c30bb6 0x3cb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(8,1425454),(9,1085484072456175761),(10,8523269561548874842287),(11,1933497),(13,38386042717902775993800908333983850510),(19,1044962122311057582),(22,63227824889926),(25,73753441132045029659304115),(26,495454788252196878),(27,8892326058356624605360),(28,16309305522),(34,914334090999971996),(43,14942159963120948363279),(44,851243555451494426),(46,136355683942519),(49,73450914556265487358607560),(68,1121529913986039992),(69,990895282651816076),(76,136904768463032),(79,120958829699219),(87,8486511185788256239769),(89,70730425453592024290893952),(99,12953518237),(101,117659959230615),(102,1062978719843991756),(105,136905507037410),(106,117660630597718),(107,117658213859393),(109,14362820694),(116,9187573030082053603485),(119,1823994135250690054),(120,1013431425616593053),(122,132506923434160),(125,517962341498150937),(126,12483526811),(127,1117005969500332110),(129,117660227706966),(140,1085497268072161425),(155,927827291655487553),(158,85771571437633),(159,1085494517279621265),(160,136905305702588),(162,72846488535422377852641425),(163,1121523314298642585),(164,12685074598),(166,100617059221639),(169,1008911881325453377),(171,5050916748836100303610307329335446),(173,133605428469948),(175,1040432130981937302),(176,5050921700899042491525503628198041),(181,69521499345714030058520672),(182,1121529913986072764),(186,127005875363990),(201,616566986015738800279154532416),(202,616561847010941145697574133888),(203,94016431947835),(204,9187582063122851659970),(211,133606435250359),(213,75264598451603160558043323),(216,972878135363313800),(224,8264983604474263158880),(230,22199143316502619494680201824810320253914600120465),(240,1089999766509469807),(241,126456924520550),(242,5030619483347145399962519773118528),(243,846779546028187787),(244,83020846137431),(252,1116998270905163831),(254,1040445325188653191),(256,1121502422705299632),(266,8670811983992216232071),(268,932341341542989959),(269,136903627563161),(270,131955220668523),(271,126457662529583),(272,9150512902143969075257),(273,133056343752823),(275,1099011914909532372),(279,102816619511962),(281,36876591447815424339042359),(282,544998783340699670),(283,75264635291046463315312792),(294,797207507151323192),(296,8523265060698026549423),(297,15034073175),(301,12282282134),(302,1058472918910984256),(303,247614305056168015007240699910),(304,100065759387671),(309,1085496717980852429),(316,134156727894201),(318,16711876761),(319,194620672491619),(320,8892371093803075444872),(321,7674777890850203615367),(323,73753441168057331587858579),(324,1040455773166624934),(325,1035930730914758809),(327,963883583378350214),(328,75264524642109967362801817),(329,569515289851756770775348134022),(330,1121515618656944322),(335,136903225057464),(345,16242262139),(346,463901001410535438),(347,132506990485680),(349,113263389532298),(350,128656552321162),(351,1040432681274515591),(354,1058470171071824010),(358,9187352349849941131417),(361,136905506832571),(362,8633923006042299809963),(364,4169459600052776476686),(365,1103448436743397464),(369,127008761258150),(370,70126220951343373106135234),(372,1094478076094898330),(374,15839232179),(375,954878033860771985),(376,1117023007769755754),(377,123155772080193),(380,1121515617918664857),(381,1013426478418247825),(382,1085496716571312273),(384,96768768532615),(385,1067458672252682287),(387,1080981022584717456),(389,121510599205058),(391,136355549880537),(392,109409125204055),(395,70376462573671),(396,117661972979858),(397,133055269986450),(398,1121530463808970968),(406,134705208213600),(408,129755392729271),(409,3959603214),(414,128657893843040),(415,136905506881719),(416,14564352151),(425,495439392941662250),(428,8744765592919819943983),(432,1117015867252736089),(433,75264229494205337832972438),(434,1008927826257715356),(435,136902151209143),(438,8302030247994227081244),(451,121510599155912),(453,73450951463264434129584322),(462,1089999766509543502),(463,8929309628392195866825),(464,53331817357341),(466,102815746990234),(478,1094477526137757862),(487,15705358563),(488,48384350666807),(489,4353868498392762998809),(491,75264598438093461523185876),(492,16242229475),(493,16242262243),(494,124804368777350),(495,16309305531),(499,130305953226799),(500,128656685883470),(503,136355079839911),(506,131955220668463),(512,1085496717376848066),(513,12550750362),(520,9150634525729301405844),(523,16376365243),(524,134702725046426),(525,16711868569),(526,4501501008774590750762),(532,1062978719843827886),(536,136905506881689),(555,2040001),(557,1121528814205984944),(562,16175161564),(565,9039454100151123722290),(567,16711909563),(568,132506923507913),(569,1085494518957596873),(573,133606837936316),(575,576527829895405623),(581,36876591452328369815248951),(584,136903694917815),(597,133606435250363),(598,1094477526070403222),(599,38690090871215907775381529),(607,16712007864),(608,102816619372694),(616,70376462598231),(625,16376365235),(637,770182610516664346),(638,14942159955973048975366),(640,136905507012761),(641,136902889455769),(642,4766938253769916739641706660978743),(643,136905506881720),(644,1035908187906162790),(645,517970587902730319),(646,453136230334535913870138818642),(647,1080944184179867760),(648,70376663924843),(649,972895730300797011),(650,1121529914053157048),(651,702641815480746012),(652,1053922586415644778),(654,1053944575976980590),(655,126459072405683),(656,136905372786904),(657,16175038669),(658,16376365213),(659,1085489020191482032),(660,8375371313497647243346),(663,63227824889878),(678,684627416971264024),(682,8634085116382599127127),(687,133605831155925),(701,9150621006130567921774),(703,15571148995),(705,73449401725068866288173190),(706,16443252924),(708,66528171712537),(709,9187577559523358728386),(713,1058469621718909122),(714,792729752825897095),(715,1085463728873414798),(716,1094503917571219669),(718,119311374639250),(725,136354878374007),(752,1094503364929478830),(754,864795036599402524),(756,70376663900239),(769,7896048723000072126550),(775,9187537021626267615296),(791,16711909533),(792,8966185097194175643860),(793,126457662546031),(794,16712007896),(795,113259361722383),(796,131956831797359),(797,495422350444281873),(798,1094503917638443206),(799,977399330331181209),(800,16711876792),(801,70376663924795),(802,576527830633816167),(803,128654538793115),(804,455617249380839685924370309218),(805,15839617219),(806,1058448728514674830),(807,828762948495417479),(808,101167351095319),(809,16711909564),(810,136354878636151),(811,102816686727318),(812,136351656632407),(813,136353804632183),(814,481917598943272974),(816,134156190974157),(817,12953542809),(819,559606930624056423382736355374),(820,1121523864993988761),(821,136905506832562),(822,132506923581642),(824,1121530463808848073),(825,963850593868234838),(827,1008911882130563130),(828,864771402066083904),(829,1008886590141939808),(830,837749804301860922),(831,4353949547791953354777),(832,123709890822338),(833,1040432131049119914),(834,963875885588340800),(835,819735405792378934),(836,8117490716677812420753),(837,1040432131183337622),(838,9150593972441799458873),(841,1117025761380720704),(842,1116998272918937664),(843,1117015865104982112),(844,1089988770453708864),(845,132504104624303),(847,828748653367836808),(848,549502382632525850),(849,136905507012824),(850,136352327802993),(851,120956816408729),(852,136355549806721),(853,136354475802753),(854,8486322025257252274310),(855,1121520015226888345),(856,16712040636),(857,15704998011),(858,131956831969391),(859,1044962120432017583),(860,1040432130981970062),(861,1089976668779077696),(862,927847088032440384),(863,15503745190),(864,16712040641),(865,927821796849270862),(866,16309256380),(868,842274297670213779),(869,9150639005139001606187),(870,1094504467595583690),(871,1053965469784858720),(872,16309387452),(873,133605092679833),(874,517946946456313882),(875,12550873242),(876,4353949547791886106646),(878,119304729845782),(881,105563586043968),(882,69823804902845401987997718),(884,1121529913046384852),(885,4058747597217444741134),(887,132506923581610),(889,14764908605),(890,134156593750236),(891,8633913992245169733770),(893,1933532),(894,16376365249),(896,134155184119995),(898,1085463728604979342),(899,995414828352340162),(900,9150670557827942711496),(901,1121520016837673154),(902,8707727987383154073664),(903,133605831139541),(904,133055269232695),(905,9187577558973267247304),(906,1121528814205788361),(908,1581232),(909,131954348769424),(911,1085491219483205826),(912,330775730749548494280787476455270182740006),(913,1094477526070509718),(914,1094477526070542490),(915,132504104698001),(917,977394382192959622),(919,1094498968359362743),(920,101167351906451),(921,121509458231453),(922,517964540521439258),(923,549497983914860570),(925,1099011915513651410),(926,136905574023384),(929,1121528813870252208),(930,6174621755),(931,896299346894184530),(932,1013429226861772953),(933,58830046748701),(934,16443203754),(935,576527830432210991),(936,576527830633791591),(937,129207784562893),(938,16309305554),(939,133603280773290),(940,9187577559523492823249),(941,1581240),(942,1099011912359174291),(943,8670843516337842946223),(945,4353827965996116664345),(946,74962293182699961126068424),(947,869297544366366874),(948,549497984585949210),(949,616564265231199969267866681426),(951,133605831123122),(952,576527829895536727),(953,12953297049),(954,1581209),(955,873796744135131270),(956,12953452697),(957,132504104444049),(958,1040432681274695830),(959,1099008066551611586),(960,8523413684433464967302),(961,8634085135073625366571),(962,8670987639222433071242),(963,100617260572822),(964,1121530462130856089),(965,4243233079294843084879),(966,1035929081647349934),(967,62265952296756033513513011),(968,4722875442960026763343),(969,67076383981627),(970,1099001468609331356),(973,950360688727310483),(974,136905507045596),(975,70126220951341723301773506),(976,1040455772629491847),(977,9150666051479267770566),(978,67074236309546),(979,127008760782983),(980,67074169126954),(981,576527830633791575),(982,136905506832567),(983,50582501416989),(984,9003092100538791796940),(985,576527830231138359),(986,9003020029747459407968),(987,1121528814205984976),(988,1121528814205796553),(989,73752592536779443454320793),(990,48384350765111),(991,15033958544),(992,8265078199309300760712),(993,247614305056154502556540919818),(994,106115490046105),(995,101167352135815),(997,1121530462130938039),(998,8929021365024385925136),(999,7158129430351393734795),(1000,12953551001),(1003,1053945679448522926),(1004,50583038287901),(1005,70376663965806),(1006,75264635322574957228515506),(1007,8523413693231168536710),(1008,1094503917571063974),(1009,66526292623385),(1010,14765531324),(1011,8486466149785069477952),(1012,12550873258),(1013,127008760971335),(1014,549504033309335631),(1015,990895282651873433),(1016,121510397894802),(1017,9003105604190109843602),(1019,968374537145409671),(1020,15839232149),(1021,950324398467506198),(1022,576523981604872279),(1025,869297544701911193),(1026,106115422888111),(1027,12550815914),(1028,16376365241),(1029,136903963377877),(1030,8670987641421523443850),(1031,12953542826),(1032,1058470170803527855),(1033,134156526633148),(1034,12953542832),(1037,1062964424447901884),(1039,75264635363083714307678375),(1040,134703195054263),(1041,7969898747490334834833),(1043,134156593750204),(1044,4501537041969656291378),(1046,1094503917571219657),(1047,136905507037415),(1049,9150422813659485626426),(1050,136355549880529),(1051,1581239),(1052,134702523932838),(1053,96768768655499),(1054,990895282651824272),(1055,58639839069350577686372486),(1056,972878685119127688),(1057,9187397389694505525384),(1058,616564265231199967617458257975),(1059,549497984988602410),(1060,1053944579198673062),(1062,103916198355094),(1063,101167351849095),(1064,1094498966211616915),(1065,1117024664487215270),(1066,1099011914909589718),(1067,12953551031),(1068,1121530463808970936),(1069,549502382296875034),(1070,136905506914492),(1071,8265105178570498179094),(1072,846779546229465235),(1073,968375087236792473),(1074,36876591447820373215297586),(1075,1094478076094898346),(1076,1094477526137757831),(1077,8634121186418619629703),(1078,828762948696760467),(1079,1040432681274720431),(1080,9187564043226314096814),(1081,8486430115490425069607),(1082,16712081601),(1083,136905507012792),(1084,486447588594638895),(1085,1008919573410086987),(1087,58830046748731),(1088,106115422896298),(1090,517946396499173398),(1091,963872585039691799),(1092,15033565209),(1094,1085495067438088337),(1095,13087752347),(1096,531472588544073766),(1097,134705208361089),(1098,136355549028417),(1099,1008919572671488015),(1100,43433930907686),(1101,72543223887199209354543244),(1102,106115489980561),(1103,1099011913835569335),(1107,103366643630227),(1111,1058442681200525451),(1112,8523413693231168536719),(1113,70729798237268071574225031),(1114,1121530462734844057),(1116,123709017530457),(1118,1094498968627724434),(1119,16711688380),(1120,136905506881729),(1122,9150548930944343949422),(1124,126456052375695),(1126,16309256349),(1128,63225945612343),(1129,9187523495984113320089),(1130,117657945423901),(1131,576527830432407599),(1140,123159664312385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dba013c407004d 0x50c3f542d7837a 0x54c0ca81e485c3 0x21120cac0b3015e) (w 0x11641e5843505f2 0x1764202887105ee 0x161c186847f0886 0xedc2e785a10b96)) (q (w 0x14bc2e741e58c1e 0x33a1aec3b7068f 0x72407280e10056 0x16643b780a5037e) (w 0x1764135802704ea 0x176c1ea84eb0886 0x7942ee835506ba 0x173c05b86850b96))) (q (q (w 0x14c29a85a1076e 0x9ac17c40538b0e 0x11fc22185d90522 0xedc2e785cb0b0e) (w 0x39c1668564814b 0x172c2e8811b0246 0x16d41db85cf016e 0x173c34280a50a0a)) (q (w 0x97402985a1076e 0x174405780b3032a 0x2dc29740a582a6 0x2942ee83550b42) (w 0x17440ca83b70b9e 0xbdc41a41bf82a6 0x1efc13b863d0036 0xcca00dc3d507a2)))) (q (q (q (w 0x7961db85cf016e 0x172c01382d704e9 0x7942da83d504d6 0x176c00d84430bb2) (w 0x2942ee8355037e 0xedc2e7825d00a6 0x161c2e880b3032a 0x6e05781530b42)) (q (w 0x162a013c4050a01 0x9c43883db1126 0x6c35584f30bb2 0x54c2e585d1015e) (w 0x9e1b985068037 0x1e32029c44d0ea1 0x12743ed40a5841a 0x17540a98587089a))) (q (q (w 0x161a057c1530bb6 0x9c2e740b391ae 0x6c0a9820d04a6 0x132c25685b4804f) (w 0x161c02985d4832b 0x94c2e780c1032a 0x6c05780270bba 0x1d4c281402782a6)) (q (w 0x173c25180b280a7 0x54c01383b70baa 0x132c14585b4804f 0x9e0a9801b004e) (w 0x141c2408379044d 0x3040ab8668815f 0xee4059c20d06e6 0x54c2e884f30bb2))))) (q (q (q (q (w 0x55e00d80270d56 0x20a20cac1630f51 0x138426f85d5079a 0x2940d780b30b9e) (w 0x1aac2e884f30bb2 0x6fe0a9801b004e 0x176c28384810065 0x8342eb83cf037e)) (q (w 0x13cc2ec80a50166 0x6c01386ab0ba2 0x147c0c9403382a6 0x17640ab80a50066) (w 0x174401386ab09e6 0xee2013c01b02a6 0x1f72019c01b0436 0x296236847d035e))) (q (q (w 0xa441f983510621 0x1d1c0f940b3880a 0x7a4426415787f6 0x123c13e881306a2) (w 0x176c1ed80b3041a 0x1eb2059c21b0b9e 0x21dc0b083630682 0x86c10680b30a0e)) (q (w 0x54c00d80270b96 0x14e2e580528167 0x14c1e580a508cd 0x176c34c84c3061a) (w 0x14e10d85cf041a 0x83402983d5015d 0x54c01980b30436 0x16d2019c0270036)))) (q (q (q (w 0x131c2c381950cae 0x6c0608863035e 0x6c1dc820502a6 0x1442029c1530bae) (w 0x14c1db85cf0932 0x1aac2c385d70892 0x14e0a980330bba 0x176c35e86ab0fb5)) (q (w 0x2960a980330d26 0x9c05281a70035 0xec0bf40a580a6 0x3bc27e80570732) (w 0x6bc236827f0a36 0x6405380b103e2 0x55c016852f0286 0x66261830d07c2))) (q (q (w 0xae433c86c90851 0x15f400c8303084e 0x173c20a85870b92 0x11b200cc2bf076e) (w 0x130c186852f0ca2 0xd5424c80190796 0x176c2ee83b70b9e 0x3e433c4019840a)) (q (w 0x14c00c80a48077 0x1744019801b004e 0x9c02981a702a6 0x46a00cc7750036) (w 0x4b4296401b81ce 0x8c06f40278246 0x72c0ec84768067 0x16e432e85f880a7)))))) (q (q (q (q (q (w 0x170c0b1862280af 0x17ec0ce8536814b 0x2c61048258815f 0x15b2059c4cb0f49) (w 0x12642ff40ef823e 0x55e3b9802682a7 0x17620b0c4891025 0x17120bfc5570276)) (q (w 0x152a0c9c4c30996 0x69e09781958252 0x18aa0dfc4cb0a91 0x15620f2c5af0936) (w 0x132c2cf41f38986 0x94e00c81a68437 0x150a12ec3bb02ee 0x6413fc1290246))) (q (q (w 0x215a145c3bb02ee 0x97414582918492 0xa2e263876884bb 0x14aa166c2070c81) (w 0x17ca16bc12d0252 0x12642b5415382a6 0x4c42b443038af2 0x4c42ba43118a9e)) (q (w 0x3141ee41318aae 0x125c30f43418186 0x1274316435d892a 0x16e21aec35d0c42) (w 0x132c2e1435f8996 0xe26012872a86c7 0x8021c6c0b90e61 0x114216438f83b2)))) (q (q (q (w 0x155c1ab8608808b 0xe4e2aa86068723 0xefe2b884a30ad5 0xf462a483570b75) (w 0x1642130c1df04c1 0x131c423435986b2 0x23e047886087cb 0x122a212c4a71121)) (q (w 0x71c14344298986 0x8ce2618232838f 0x10a2143c4870f61 0x129c1194429894e) (w 0x10d628585f48467 0x17ea224c26708e9 0x11a6319861d0896 0x11de0a786bf0029))) (q (q (w 0x122e308844b0be9 0x3be01380ef0a75 0x1842256c1a10e31 0x67431d44f98c8a) (w 0x156408e8576833b 0x13fe0a1885289fb 0x16fa280c4470bed 0xc243f145058996)) (q (w 0x147e076828a8a37 0x1852295c061115d 0x131c2eb455589f2 0x159407b803a8b03) (w 0x130c2fe403b8246 0x1646265867c8b17 0x15922ccc09b01b9 0x11e21d0c5b50742))))) (q (q (q (q (w 0x132c2da43138626 0x16ee09786e28b3f 0x17522e4c12f0b99 0x1cdc2e64607825e) (w 0x4bc01d460f8bae 0x187609786788077 0x171a31dc02f0101 0x9ec2fe45c78996)) (q (w 0x142422285188c8b 0xce4322861e8ca3 0x25c3cd43398a5e 0x138e0e784e2812f) (w 0x186a322c7e70b99 0x112c2fc45018a02 0x2142280c501088a 0x4bc2e740938126))) (q (q (w 0x176c18683a08caf 0x159409a85348743 0xb6c26c4135827a 0xb6e093854e827b) (w 0x197613784370efd 0x2212189c4870625 0x9e425d465f83ee 0x37c0e980e28ccb)) (q (w 0x19a621980cc83a7 0x188a337c49b0b59 0x14b233ac21d0882 0x17a2296c12b0242) (w 0xc243c9468f8936 0x184c43d87448d23 0xb5c44485528d27 0x17262e485f48d3b)))) (q (q (q (w 0x184c35ec12f0bad 0x1b1e09385528d7f 0x152a364c245117d 0x1b7e2b286db823a) (w 0x150a370c1210ae5 0x19bc3134543824e 0x173422385d68c4f 0x149e16385268cdf)) (q (w 0x1b8e2e6844b0ba9 0x1752373c2c70ec9 0x17e224bc5dd092e 0x153a10ec21d0cea) (w 0x15d233ac5f50252 0x169228fc6230a3e 0x218a311c5f7094a 0x4842a146ed841a))) (q (q (w 0xabc1cd87448a87 0x155a378c5f50c26 0x147237cc7ed0252 0x4ac29b451d842e) (w 0x22542ec46ff8b9a 0x21ec3d746a58d4a 0x1742381c6130ada 0x1e4a179c5bb05e6)) (q (w 0x184a38bc2170d66 0x4fa38ec5f5088e 0xc243aa47298346 0x582395c3cf0e2e) (w 0x6417987290496 0xecc3df8693034e 0x26c05d80de8e53 0x1ccc394872a8e5b))))))) (q (q (q (q (q (q (w 0x1ca61d982f30736 0x5aa15bc433056d 0x1c3c1d8472b8916 0x1c3e1c583d50596) (w 0xe2c26686910e75 0x186439584cb0736 0x1ca426583b30d56 0x9be13783648e57)) (q (w 0x144c1b2c4cb0f25 0x1cc60d182b68a27 0x13aa39bc0610c39 0x210224bc4cb092e) (w 0xe2c1ea84cd04f2 0x11a409784968e73 0x6401787310e72 0xeb413a872b034e))) (q (q (w 0x1aac3df82f3075e 0x176224bc7290766 0x19aa394c4f309ee 0xd261a4866b8392) (w 0xd3c19081d10f29 0x12dc1d9827907d6 0xfae28383490902 0xfac395c3cf04f1)) (q (w 0x1caa1f5c4810a0e 0x141c1f587330812 0xfae24b8481096e 0x1c3c3898433002d) (w 0xecc240850704de 0x1ccc14e85128813 0x12dc1a483eb0812 0xe6c24b84810a0e)))) (q (q (q (w 0xd2643f80fe853b 0xfae2ff84ed0bf5 0x58c36584ef0c25 0xc4a0b1c2170022) (w 0x68429383b10d36 0x9fc34943138766 0xe6c18980190813 0xf3c3aa43138766)) (q (w 0xc4e189829c892f 0x10cc38482471035 0x9bc14e83130e1e 0x1dd420443138766) (w 0x13b635486428813 0x16ac1d9870f08d2 0xecc1cd84090e1e 0xc4e14e83130a27))) (q (q (w 0x924321c1a104ad 0x55234dc29d0626 0xa141a783f90046 0x1a443998497080e) (w 0x1acc189839b0d36 0x227434e4217842e 0x874354851c850b 0xd3c1a48626869f)) (q (w 0x85e1d9839b042e 0x9241d987730509 0xd3e1fa84ec8693 0xf542668279018d) (w 0x441a785ab0716 0x92423d83b30692 0xa741898217018f 0x15b408e8552842f))))) (q (q (q (q (w 0x85c369827984fe 0x1f1414243138766 0xa4418943498492 0xa74460829d042e) (w 0xa461b48680842f 0x1b9a09bc1370b99 0x13e214ec26f0e1e 0x1e440f24313905a)) (q (w 0xf0c17940ff81fe 0x20b42aa41e5842e 0x1aac30c869308e2 0xf0c1cd81a70996) (w 0x7941d7863f0e66 0xa4438141e5842e 0x1bc2148c2170736 0xa72148c2910756))) (q (q (w 0x5aa1a7c401075e 0x1aa430c84cb0e1e 0x17d41a786150882 0x5ae10b82910766) (w 0x18540b583130e65 0xecc30c834f0d52 0x5ae26582170522 0xeec0f2839b0811)) (q (w 0x1c9c34e429182d6 0x5ac1dd83138492 0xebc31f81e50522 0x19d21a7c2170522) (w 0x1aa426580ff0df2 0xa1400840ff8776 0x18fc1a780ff04ba 0xe6c14883af0492)))) (q (q (q (w 0xeec0f2821706a2 0x1b4c28940ff82d6 0x9bc1d88385053a 0xeec0f28217064e) (w 0x42137c0ff02d6 0x9bc063825d0692 0x7940b583bb01fe 0x3fe1b58702818f)) (q (w 0xf3c23a83090e2d 0xb1c240839b0f6e 0xdac19383b10596 0x5fa0b5c217018e) (w 0x1ca41e0813705ce 0x3fc1b9835102d6 0x4de1cd8217018e 0xc441e082e70261))) (q (q (w 0x13cc28f85fa8263 0x3fc09b88750262 0x31c1b983510736 0x31c1b78733042e) (w 0x65c21540ff842e 0xb2c16182310996 0xdac19383b10f2a 0x3fc10b80c70902)) (q (w 0x85c063836f0e66 0x109c14585ea818f 0x177c23a80f3099a 0x31c134826704ca) (w 0x1d2c2b240c78736 0x4c62a186de81ff 0x17042dc839b0e95 0x153a09bc0c70ac6)))))) (q (q (q (q (q (w 0x5fe2b4816b823a 0x16520cbc1e70b05 0x3dc00741e582a2 0x85a137c0f9042f) (w 0xa1643382e90086 0xa2e2da812f0b79 0xfea148c03b0381 0x65a146c28d02a2)) (q (w 0x1b0a0cbc1e7042e 0x3a07bc0f901ee 0x7ec39040f982ca 0xc84195889e842f) (w 0xb9e19082d2853b 0xa2a188c1290a91 0x158a1a4c0c70766 0xda62de834f8246))) (q (q (w 0xc421b5c0c70766 0x4b4299889d0032 0x16f41a4836b0492 0x175a188c0c70766) (w 0xecc179436b8a22 0xf060978618870b 0x582200c12f0b51 0x544146886b080e)) (q (w 0xf7a0cbc243032e 0x1b1a0cbc197079e 0x65c146c019025e 0xe1418887330756) (w 0x10260b38756832f 0xeac0cb828d0486 0xdaa0cbc3850622 0xa3634a86ab0cde)))) (q (q (q (w 0x1744146840904a5 0xe1412183ab032e 0x6842f041978622 0x8f40b0823d04ae) (w 0x2202129c311032e 0x5a146c167037a 0x9541b5c3df0842 0x94c0de823d1102)) (q (w 0x1e520cbc311032e 0xecc24082e70482 0x10ea129c1970622 0x120414a84b70816) (w 0x34c21087e885cf 0x1ccc1d780e905ce 0xeb41d581ab0486 0xc440cb8253075e))) (q (q (w 0x4dc1d5828a81d3 0x10c4334137818e 0xb2c198419785d2 0xa741d981ab8762) (w 0x5ba129c0e9026e 0xa1443381970fee 0x4dc0e182530486 0xa740d5413781d2)) (q (w 0x21a20cbc3b301d2 0x90c142886706d6 0x3a409b8349032e 0x1a3a074c0e9106e) (w 0x109c2f5413789de 0x17c41d985e7026e 0x11d434384cd0902 0x9942ef85b70e5e))))) (q (q (q (q (w 0x1c133800b001a 0x31e06380e904d2 0x3a624d84a10c59 0x3a42d884950b65) (w 0x1fdc061800e826f 0x21d4314419783ea 0x18d20fac4f30357 0x9d2129c37b0816)) (q (w 0x1bec2f784391016 0x16c2142c5ef0d02 0xce405380ad03e2 0x12c425a84dd0396) (w 0x10e42ac84590f6e 0xa141a8870b06fe 0x94c34083b30c16 0x94e1da85ef09c2))) (q (q (w 0x12343ac824b09b9 0x1c7c1ba82ff01e2 0x47c29f42858bde 0x94c1428577060a) (w 0xa16134844884a7 0x1e74240843904ea 0xb2e134871e853b 0xa72173c37b0539)) (q (w 0x1a8a14ec4810ce2 0xb9c14e42e98816 0x12ec0e8885c853b 0xa7614e83750906) (w 0x94a173c1250a69 0x1c2c174429d853a 0x120414283a70d02 0x12dc205868085d3)))) (q (q (q (w 0x94c174829c85ff 0x624464818a84a7 0x1160b380448317 0x3a6074841b0e21) (w 0x1c441d981290c2d 0x88a074c0e90ab2 0x124417d429d8766 0x51c1bf80f10792)) (q (w 0x49c09085590aee 0xba607485b10bde 0xba6174812b0a7d 0xc4610388390975) (w 0x17bc00a81250f99 0x3a42d885db0416 0x6440a188988663 0x82c1b382590292))) (q (q (w 0x1abc2ac83310b36 0xba407485b10bb6 0xa7614e83b50bfa 0x172174c1f7049d) (w 0x12f214ec29d0766 0x73c3764331881e 0x156219cc0e90b62 0x185c19c83498252)) (q (w 0x16c42ed87cb053a 0x53c188433981d2 0x97400883390446 0x3a42d8829d0c2e) (w 0x5412883668673 0x185c12e80110bde 0x16c42ed820b053a 0x4e43e6425181d2)))))))) (q (q (q (q (q (q (q (w 0x440ec820106cf 0x3a42d885db04ba 0xdcc2ac829d0c2e 0x103c25c82510446) (w 0x1144128822306de 0x3a42d885db0416 0x4b43e642018672 0x974008835d002a)) (q (w 0x16c42f7829d0c2e 0x176c101820101d2 0x52100c0e90b62 0x6842f7835d0406) (w 0x97400882010c52 0xa7430b80e90b62 0x8040d540158bb6 0x32200ac5db002a))) (q (q (w 0x52074c0030012 0x5614e8617025e 0x4c31d41ab89d6 0x17f2100c3ad0e66) (w 0x17c08d42038e9e 0x80e00a820284a3 0xf2214ec0090f9d 0x110c0ce43398e92)) (q (w 0x13bc0fa862c833b 0x59c0da880683eb 0x166a1aec1930566 0x13621aec35d04ba) (w 0x15dc12183ab1042 0x185c41b85db0242 0xd762f7819306ba 0x86610c806b001d)))) (q (q (q (w 0xdae13b86b70fcd 0xd21b7c30d0675 0x31433c403585d6 0xbae13b833a818b) (w 0x17421b9c14f07f5 0x1a842ed425d84ba 0x3341d384da8763 0x79c0224409876a)) (q (w 0x1aaa022c3b5101a 0xcea20dc72910b2 0x1aaa170c1eb05c2 0x1b542ed443b8d62) (w 0x3b411883cf00a6 0x10aa224c24b0aca 0xe1c076844909f6 0x92c37d84bb0aca))) (q (q (w 0x1edc3dc81d903a2 0x174439486ab09be 0x12ea076c43b0462 0x7640e886fb0616) (w 0x10ec2e586ab0857 0xd1414983b88893 0x1f1c3c681f1030a 0x3b41c385a10292)) (q (w 0x72c37d85b50976 0x1ee412081d903a2 0x10ec224845d0f6e 0x1aac2e585d10e52) (w 0xc2418687b481db 0x72c1cd86010fb2 0x1a4a0c2c4f70ada 0xedc06383d9084e))))) (q (q (q (q (w 0x74425d8387030a 0x9041cd87330cee 0x1edc2f384d709aa 0x13dc27a86150f72) (w 0x1aac24786ab01da 0x224c21584d6830b 0x3b427b85e70d56 0x179c28140ed830a)) (q (w 0x13d430a84390d8e 0x61607686ab0ba2 0x6143558213034d 0x157c12583a08527) (w 0x8dc13a84d908de 0xbe420583cf0b9e 0x12ec25c841b052a 0x10e435588930526))) (q (q (w 0x3b439484330b96 0x1f9a076c18509ee 0x17920c2c27707e6 0x176a149c0f301d6) (w 0x72c149847910b6 0x9d4194831f09b2 0x11742eb8439055e 0x173c2e584df01ea)) (q (w 0xf0c1da85cd0766 0x1bea149c0ed078e 0x3b41e1829308aa 0x4742b242938546) (w 0xdfc26c854b0496 0xf0c14986a50962 0x123c39e429381da 0xca63528293063f)))) (q (q (q (w 0xeac2b2827d0db5 0x1a9414980ed0652 0x123c00b84ba8653 0x3940eb87f8870f) (w 0x1a0415380170262 0x172c07686fb0756 0xeac07f42a78526 0x3b41da85cd0736)) (q (w 0xca415384330bae 0xe86184860e81ff 0x3fc22983c901d9 0x3fe1498329054e) (w 0x1daa149c41909b1 0x1982153c4e109be 0xa9c1e1870b0966 0xf2c2e5846307b6))) (q (q (w 0xed407f85cd030a 0x183a153c0ed0766 0x137c15385db0c7a 0xed4322827701fe) (w 0x176a153c0ed0766 0xa9c184830d0cd6 0xa9e07683b30b9e 0xca6076837f0261)) (q (w 0x12041b7c36f0bb5 0x13841538329096e 0x3fc07683b30b9e 0x152c10685a0854f) (w 0x173c15380ab016e 0x1bea153c0ed0766 0x3fc0768459078a 0xe5e1cd83968653)))))) (q (q (q (q (q (w 0xabc0e881d509b2 0x1a9419484330bae 0xed42e684df054e 0x137c1cb42a781da) (w 0xca421985d7055e 0xe5e07683b50b9a 0x21bc1e7805306dd 0x16d443c858706d6)) (q (w 0xecc2e784e10482 0x175c157842f01fe 0x3b41da85cd0866 0x138c15381f1014e) (w 0xcea1b5c329072e 0x176c1ed830d030a 0xdac26c8489030b 0x173c27081f1014e))) (q (q (w 0x3b41da85cd0766 0x138c21982a701fe 0x6121b5c329072e 0x17341d985cf09c2) (w 0x61607f80ed076a 0x61424483a108f1 0x138c1b585a1016e 0x137c1948433072e)) (q (w 0x3b41da83b30b9e 0x12f41bf86da86d7 0x1594153836b0d4a 0x2022153c0ff01da) (w 0x12fc18f83ab0966 0xa9c07683ab01fe 0x2dc0f885a081ff 0x12240ea8185014e)))) (q (q (q (w 0x10cc12584e309b2 0xeac07f86a50652 0xa9c07683b30b9e 0xeac125829281ff) (w 0x3cc07585b50aca 0x3fe07680ff01ce 0x61627084df08cd 0x188420382e50791)) (q (w 0xc341ed8185079a 0x18b438f841504ea 0x1834178862b0a46 0x123c24484930be2) (w 0x1bec12584d908fa 0x3b41da83b30756 0x61607f84f509e2 0xa4e27881210af1))) (q (q (w 0xa9e15784df10b5 0xc7a157c46f01a9 0xed42ef82e58e16 0xa9c2f582e485e3) (w 0x10cc26982af05e2 0xa4c12983b30872 0xb9607680ff030a 0xca637d83c3070d)) (q (w 0x3b407f81850526 0xdac07582e486d7 0x2164285857085cb 0x133c18f81d106a2) (w 0x15a42b5832909a6 0x94c1da83b305ca 0x3b407f81850526 0x78c3c5851885cb))))) (q (q (q (q (w 0x342f185df0812 0xf641fe80070016 0x1ee43db84590d02 0xed41d984db078a) (w 0x1e2c2f541e388c6 0x12dc1fe840b0d02 0xca621983c3099a 0xa4a153c0eb054d)) (q (w 0xa9c2b8436b8ca6 0x1334194831d0c36 0x78c219836b0786 0xbfa153c29304a6) (w 0x178c38582af091e 0x133417f42af8766 0xed42ef870b05e2 0x10e415782a70872))) (q (q (w 0xa4c12982e503c6 0x78e0c280ff01da 0x9f4129c11d0aad 0xdfc12942938786) (w 0x15d43528293063e 0x13d4076818503c6 0xb0c15d40ed81fe 0x616202857e81ff)) (q (w 0xcba0f1c64b0bd5 0x49c2e842538636 0x1ccc0984293834e 0x18d4205827d063e) (w 0xabe30e85e6854f 0x1c005800d076a 0x111430942a7854e 0x10cc325881a8577)))) (q (q (q (w 0xb9624086648587 0xa9c166862309d5 0x141a166c0ed0a42 0x10cc178c3d9002e) (w 0xa9c29082cd0a02 0x109c07f86f485ff 0x1bbc0b4848f0866 0x140410f858d05fe)) (q (w 0x3fe29082a7059a 0xbc4069c0d30b15 0x3fc29082a70866 0xf3c172839c859b) (w 0x148415380ff059a 0x34e06983e881ff 0x5c21087e906bd 0xfa406983d90a0e))) (q (q (w 0xfa4417858a81a7 0xb6c2e640d381a6 0x12ec3e582a7841a 0x54c00a85a50906) (w 0xbec275849f094e 0x17cc2ef83f5078e 0x6a166c3b50766 0x5743918725014e)) (q (w 0x1b340a1817b00ae 0x18dc16482c102fa 0x177c17d8275015e 0x128c2fb83f50542) (w 0x129c2d2849f002a 0x15e1da83b30be6 0xed402b82cd060d 0x15e1da83f509d6))))))) (q (q (q (q (q (q (w 0x53c2d282210849 0x8860a1846902f7 0x130c2fe8487082d 0x2dc0ba85a48543) (w 0xfca160c5f3014e 0x1932166c79f0532 0xfc414c828f0042 0x88611085cc851f)) (q (w 0x59c14783f9101e 0xb341fa858d0be6 0x8741d985df106a 0x1692147c3b508d2) (w 0xbac2fe86b70466 0xc3414785b90582 0xb341e583d50bfa 0x54c2f985df106a))) (q (q (w 0x1634234821d0766 0x13aa119c3b507ea 0x1f6c2fe428f86be 0xb061f484ea8533) (w 0x8cc1f5829907aa 0xb6e1da83b302a6 0xecc16d88350599 0x17f2166c3b50bbe)) (q (w 0x13ac1af84c307be 0x8cc1f583b302a6 0xa3437f42db876a 0xecc0a984eb06be) (w 0xf3c1da823307d6 0xa3616682db07b2 0x57409588810b99 0xd7c43981c3033a)))) (q (q (q (w 0x2bc31b875102fa 0xfac29b828d0022 0x17fc2fd85f70466 0xb3416d83d9076a) (w 0x13ac150835e815f 0xf1411980af05f6 0xfac1d981530bbe 0x50c0bd40af876a)) (q (w 0x53c21285a482f7 0xe8c318417d8286 0xf541d983b50716 0xd7c25583e8833b) (w 0xecc0a984eb076a 0x54c14c83b507d6 0x17dc1da83eb0766 0x7340b541c3876a))) (q (q (w 0xf0c1d586810ad2 0x5ae1da83b30bbe 0x1734119c1210ad1 0x4f2146c23d0486) (w 0x5aa09ec3c906a2 0x17f4146813d081a 0xf84275835f0986 0x54c2ff85fb0386)) (q (w 0x2bc1da83eb0766 0x227c23f85a4827b 0x47c1d5856882d7 0x70e1da813d0a6e) (w 0xecc1f58153051d 0x10dc160428d876a 0xecc0a9824309b6 0xf241da85df0e92))))) (q (q (q (q (w 0x15a408f8536851f 0x153c0e1828d051e 0xed409e80af07d6 0xed409e8537024a) (w 0xf540298044827b 0x85407b822e808b 0x3de40186ff02ce 0x3dc2b480eb0235)) (q (w 0x29c28640f780a2 0x53c45883cb01ee 0x17cc18681670d72 0x20a400d878e81ef) (w 0x193402888b10796 0x2dc0b385fd02a6 0x8820e1c5f30b4a 0x8be1fa858d0472))) (q (q (w 0x70c11787d10441 0x17f42c4854f01ee 0x54c2ff85f3008a 0x11a410e84e70766) (w 0xed409e83f50b1a 0x14bc45c8792808b 0x17cc05b80f7861a 0xb120e1c3b50766)) (q (w 0x22f400482590302 0x7ac2e681f7035e 0x2dc0a9817b02fa 0xf541da83b30be6) (w 0x17f41ea88530286 0x139c05785a50386 0xfd42c68469043a 0xed402285b9027a)))) (q (q (q (w 0xf5407b85fc82a7 0x5ee1da83b30be6 0x214c0bd80a702bd 0x1142dc8153029e) (w 0xfd410e84690b1a 0xed4057813d09ce 0x2be103886e808b 0x6bc05781b30b49)) (q (w 0xc3424f83cb08da 0xc7a09ec5f30bfa 0x16940e183c5078e 0xfec3ef802504b6) (w 0x16e41af8045027a 0x4f61da83b30bfa 0x16940a9c0b70db1 0x16e409e8143029e))) (q (q (w 0xecc2f985fd093e 0x127c0a9413d876a 0x207c1c780ec82a7 0x10b40c0820709d6) (w 0x57c43285f882bf 0x3cc02283990556 0x54c2d2830d093e 0x17cc1af85b90286)) (q (w 0xcc20afc3b50766 0xa9a0bdc3c7053e 0x29c07b417d8416 0x6bc0be81f102f6) (w 0x50c0a985a502be 0x17cc2dc835f008a 0x17dc2fd86330766 0xdec2074153876a)))))) (q (q (q (q (q (w 0x7bc0e783110972 0x17cc21485b882bf 0x12ea0bdc3b50766 0x1140bd847d0dba) (w 0x2dc1da83b30be6 0xecc2f9815f0b4a 0x4f41ec8153008a 0x3b20a9c3b50bfa)) (q (w 0x5ee275815f8422 0x17ec09e863302a6 0x17f424f835f008a 0x4f61da83b30be6) (w 0x3dc1e380570979 0x17f42dc835f008a 0x4f400883b30be6 0x11ac45a4057876a))) (q (q (w 0x2ac0f8854f035e 0xd7c0228057014e 0x17cc2fe830d093e 0x3b207bc3b50766) (w 0x3b207bc0f7106e 0x169405b80570eb6 0xed41d985f301ee 0x4f400883f502f6)) (q (w 0xecc2f985fd093e 0x15e1da835f008a 0x173207bc15f0089 0x84c2a781270422) (w 0x5fa09ec3b5008a 0x4f41da8255048a 0x121445a40d181a2 0x54c068854e82a7)))) (q (q (q (w 0x4f402b8045076a 0x34409385cc81a3 0x54c2a740d1876a 0x4f402b804501a2) (w 0x18cc2754057876a 0xecc2f985f70946 0xed42fd80d1876a 0x1a8c32e870a827b)) (q (w 0xed42ef83e90902 0x4f407b887682a7 0x22fa09ec04502a6 0x6be076817f847a) (w 0xdfc29780ab0a9d 0x6bc06841c386a2 0x17ec09e85fd0986 0x34602b8045076a))) (q (q (w 0xbac1f983cb1089 0xdfc10685a5016e 0x17f4186849f0986 0x4f61da83b30be6) (w 0x17f424f82eb07e5 0x127c23e85290be6 0x12da0d7c5f30bfa 0x153c05581af0386)) (q (w 0x17f4261830d027a 0x1141da83b30be6 0x71c2ce413d81a2 0x169413b889f0d6e) (w 0xd442f987bd066a 0x6bc184816a835f 0x153c03180ab043a 0x17cc1bf837b0966))))) (q (q (q (q (w 0x34402b83b50766 0x4f407b804502a6 0x18e022813d0d46 0x12f40e188770bf9) (w 0xed41d985f300c6 0xb4c02b4063808a 0x2ac1a887fb008a 0x17cc022837f0a9e)) (q (w 0xef2068c3b50766 0x129c2fb85a507da 0x34428340f78946 0x15c03180f7008a) (w 0x3461da83b30be6 0x141c1d9837507ad 0x346031804501a2 0x12ea07bc48f0089))) (q (q (w 0x17f402280f70386 0xed41d985f301a2 0x441fa84ea81a3 0x59c07680d3094e) (w 0x81c3f482110b4a 0xecc02285f3096a 0x15c1da806301a2 0x1694253817a80af)) (q (w 0x11406883b30be6 0xed402b821d07d2 0xed402280d102fa 0x15e1cd8394808b) (w 0x11e2031c0931179 0x1d32049c1d90396 0x2272068c70102ce 0xbdc22e40d38476)))) (q (q (q (w 0x194015808481ef 0x19cc30188a6827b 0x35c0d181e7027a 0x15aa0a9c89d0b9e) (w 0x8e42e781210486 0x2c4000415382a6 0x8e439340b181aa 0xc14300865702d7)) (q (w 0x2c60d180b102a6 0x1544093816b0b9d 0x2352058c0db0162 0x6942b582590412) (w 0x606a80010206 0x173a081c1a50e31 0xce20a9c103024e 0xac17e80870212))) (q (q (w 0x7440e486030fae 0x178c00c83050dae 0x54c2a880010162 0x5ae08185cf01ae) (w 0x40c0bdc1210b9d 0x20c02083a482fb 0x3c419c40418092 0x20c04282cf005e)) (q (w 0x180c0208070835f 0x178c00c81af076a 0x38c16787488083 0x104015801d010e) (w 0x64182845d035e 0x15440b5817d0ad6 0x405885e302a6 0x45c1e180de8083))))))))) (q (q (q (q (q (q (q (q (w 0x1d60158075003a 0xce442081090dad 0x204058c04b0e92 0x28411f802b00ea) (w 0x43c03b80b080eb 0x154405080750c06 0x40c2e785e3024e 0xc140008041047e)) (q (w 0x608185cf11d2 0x6000817d0ad5 0x1fa40ae83530089 0x67c2c784430322) (w 0x95400086090e32 0x1802020c0db0472 0x83c2a880410252 0x10606d823904aa))) (q (q (w 0x1cc06f407582f6 0x178c11f883f021e 0x1d42b5804101aa 0xf0c344874880e7) (w 0x26c039807080ef 0x15ac09385510ce6 0x1c602085cf00ea 0x43a039c3a90d11)) (q (w 0x20fc06f40b1847e 0x27c078810d005e 0x178c03b80d50162 0x49c2a886730136) (w 0x1d42b580410b9e 0x1e417480e4813f 0x178c08983390462 0x37a039c09b00e6)))) (q (q (q (w 0x3c4086802f011e 0x1dc06a80ed00e6 0x49c2a886730136 0x66c2f180750ad6) (w 0x173c04f858f0c12 0x226a039c0010082 0x27c0398111078a 0x19cc04d807700e2)) (q (w 0x403a856b0bc6 0x173c0938551076a 0x12405840718082 0x10406a80750ad6) (w 0x1d42b580710142 0x1042e781270aa2 0x169c15a860480e3 0x1ce187884f07f2))) (q (q (w 0x20404380650351 0x1c4015800100f3 0x49c2a880a305f6 0x1d42b580410b9e) (w 0x42c19c408f8bc6 0x28c17d808f0096 0x154403a856b0bc6 0x23e02085cf024e)) (q (w 0x23c03b86d701c9 0x49c2a880710056 0x1042e780d50bc6 0x45a038c0750ad6) (w 0x44180807b047e 0xf1c06f80a704a2 0xac000804501ce 0x180c2e781270aa2))))) (q (q (q (q (w 0x35403a856b00e2 0x12c03c40778082 0x42f180770672 0x173c09385510056) (w 0x1d42b580710c06 0x20203bc04101aa 0xf1408480df003a 0x1544015807706da)) (q (w 0x1c430185cf024e 0x10406a80750ad6 0x364039858e80ef 0x8400f819106fe) (w 0x21c1e4805100ca 0x41408382fb0102 0x154401580770146 0x178c0388603024e))) (q (q (w 0x1042e780d50002 0x173c47480750ad6 0x1dcc2e740018082 0x7e00085390256) (w 0x14e400f811f0ad5 0x4942a8401f8002 0x60008539003e 0xaa200fc0690771)) (q (w 0x74404c4021804a 0x1c600c83828083 0x6f402980630455 0xfbc16e845e80c7) (w 0x1b5c219864680e7 0x1fc203ac0170fd2 0x1de38084790eba 0x1e63ae81bd0fe5)))) (q (q (q (w 0x1ee15986bb0c1d 0x62047c4c30bb5 0x15d42ab85d901a6 0x48c094812f0a7a) (w 0x1ae204cc615025a 0x1840d6409f8f4e 0x158a058c83b031e 0xd6c3b140d38e8a)) (q (w 0xae40b4842c81ab 0xeac090857681b3 0x83c08e81f281b7 0x36c047823d04aa) (w 0x36e0c983ab0aee 0x38e11e85850e01 0x1362082c19301b6 0x90c3f741098e9a))) (q (q (w 0x156409080e70aee 0x36c0c981270236 0x23c1ae85b1016e 0x17c1d9860b020a) (w 0x422082c3b50b16 0x4142cd81670482 0x36e159819301b6 0x4162f782410ebd)) (q (w 0x185c00c812903e5 0x4ec1b3410d81b6 0x1dd4097808e8223 0x43408281110ab2) (w 0xacc0c980db0c2e 0x3841528706811f 0xdf42c940db81ba 0xed400c410586ee)))))) (q (q (q (q (q (w 0x44621182de821b 0xda047c4c3011d 0x10cc0f140378616 0x142435a8651088a) (w 0x5ae04784ea82a7 0x5ee0d382930aa5 0x176a00ac49f0029 0x3b40b5417d868e)) (q (w 0x66e1c886148327 0xfea0b5c01502d5 0x1efa0d4c7df069a 0xedc064407f80fe) (w 0x6f61db80c6835f 0x16f20e1c1b90f0d 0x58e365816309de 0x17b20e3c2070a29))) (q (q (w 0x10cc2e141d9830a 0x14ec277854083c7 0xf74133872e83df 0x13242eb41f3801e) (w 0x47c29a42098b6a 0x1afa105c52d0aca 0x1b12110c3bb098e 0x1acc15982430756)) (q (w 0x88419e85d70dc2 0x20140b74221898e 0x220412b822b0086 0x8863598221047a) (w 0x3fa0fac1f501d9 0x21d407640ff90ea 0x8e60de8854845f 0xe32128c273050d)))) (q (q (q (w 0x2c14e4273840a 0x54e0038152850f 0x1baa146c44105b1 0x13c410b428f889a) (w 0x31e06381cc842f 0x85a0a9c00b02a5 0x8f403b41cd894a 0x85e26385ea80ef)) (q (w 0x1b12149c4c70ae5 0xf408b4299848e 0x40201ec10101fa 0x454179403f807e) (w 0xa761e085dc81fb 0x62a14fc0bb0b31 0x1cb2150c45d0842 0x52c0e642a58c7e))) (q (q (w 0x12240de86fc8297 0x44a0e6c3b305e6 0x23340e6403d807a 0x8640c741bd837a) (w 0x1a743b980ee839b 0x1ddc0b481cc8433 0x1df4437814f0172 0x9cc327800e839b)) (q (w 0x13142f742a7840a 0x13941e942a98b6e 0x104417840e8557 0xad61c0827c8567) (w 0x15b42e881330a75 0xf543594133826a 0x4d604784810472 0x6fc15a8733069d))))) (q (q (q (q (w 0x16e41da85bd0252 0x409a85bf04f6 0x4d604785b7037a 0xdc43a81a30265) (w 0x1c443b8733081e 0x84c193838106fe 0xf542db81bd04fa 0x23c24082390d66)) (q (w 0x81c155821a80e3 0x6f400085bd046e 0x1c40df808f0902 0xeac46081308267) (w 0x23c03881330786 0xaca038c4cb026a 0x10411082a30866 0x21743ce831f09c6))) (q (q (w 0x1062e3808f00e2 0x86a038c1690161 0x139c0bb878d0296 0x2c602083ff07c2) (w 0x86c0c581fb0499 0x192402083e109be 0xf2c21080b10022 0x138c26c80390462)) (q (w 0xffc27284e70912 0x1364123859f0082 0x138c01c40418912 0xd8c020850507aa) (w 0x3cc39a40418866 0x4ce1da84688163 0x68c0d0852d0dc5 0x4433482cb01ea)))) (q (q (q (w 0xe8c1d5821f0a02 0x4ce09983b5074e 0x97a09ac3b50bf9 0x16c1b2814b852e) (w 0x15a42b180d30d02 0xe6c1da856f0aba 0x62e1d980010756 0x52e3ec814b0e89)) (q (w 0x17342da868100b6 0x62c09085d30afa 0xecc000839b076a 0x144040804f0016) (w 0x16e1e283a70756 0xab414b87c30235 0x1a041b280f30562 0x159c2b4856301a6))) (q (q (w 0xe6c1da856f0aba 0x2061d980010756 0x16d405a814b0d01 0x172c2e9857d0b9a) (w 0x20407581210236 0xecc1da800100b6 0x1334066405b8736 0x2061f183cb044e)) (q (w 0x175432283fd0946 0xed40ce8133018e 0xf141d383a30756 0x1a041d985cf0786) (w 0x23c1d840b58b96 0x3ac3a585d7016a 0xed42b285cf0b9a 0x2d61d5839b0766))))))) (q (q (q (q (q (q (w 0x1a04220839f0ae9 0xf141d585670ad2 0x111c2b940cd876a 0x13ac0908569019a) (w 0xeac1da808f002a 0xc0c0a38560819b 0x111c27584a7077e 0x15a42b982930d02)) (q (w 0xeac1d983b50ace 0x9ec04040d381da 0x31c1df857107fa 0x34c340819d0266) (w 0x33409085670ad2 0xe8c1d583b3076a 0x3b41e183c5074e 0x2d406b805b016a))) (q (q (w 0x16e02d83ab0766 0x3ac07986d70ac5 0xeac105408181ce 0x3cc2b1405b80b6) (w 0x172c34040b581d6 0xeac2b38680818f 0x82c01780c70242 0x16e3ba805b0756)) (q (w 0x402b830d09f9 0x23c1d983ab00b6 0xeac12382550102 0x33608e8562818f) (w 0xc2402b84cb037e 0x204063847900ee 0x7540e483ab00b6 0x4c41d9824704aa)))) (q (q (q (w 0x169202bc3ab00b6 0x1194214850110de 0x138c1da80450bfa 0x21bc2d6405b80ae) (w 0x20631285010852 0x11a4214886f0b5d 0x110404084330c52 0x138c0ea805b088e)) (q (w 0x136423e83b30002 0x136c1da83e70022 0x78c2e0405b80ae 0x16c2dc84470882) (w 0x16e02b84db076a 0x402d80150325 0x5ac000405b8766 0x1402040c0ed0766))) (q (q (w 0xed411940c788ca 0x35e23286e081a7 0x16ba075c14f0291 0x11a431480eb0daa) (w 0x111c220801101ae 0x15c1da80d3089e 0x20402d8231016a 0x170423285c281a7)) (q (w 0x34c2dc84470882 0x20602b83b50102 0x133c0eb827304a5 0x16841cc82fb0e1a) (w 0x1b5429a815d0792 0x1ec082811f0166 0x17342da85db061a 0x8c404085cb0aca))))) (q (q (q (q (w 0x15c1da808f00b6 0x4c405a83b30002 0x1bec0e8804080b7 0x22d41ea857a8083) (w 0xecc24481d100a6 0x4c407680570082 0xf54029404180b6 0x16c1da804108d2)) (q (w 0x22d413988c48083 0x122404981d10632 0x1acc09880ed0766 0x10410e805b04a2) (w 0xbec19c4041876a 0x15c02086c480a7 0xc1419c404180b6 0x1224142820b00f7))) (q (q (w 0x16c09880570872 0x10602b86fb0082 0x16e02080570531 0x102040c0cd0a91) (w 0x1bcc21440938eea 0x24c04040b38daa 0x15c05984fc8103 0xecc000805b016a)) (q (w 0x158202dc0810126 0x24c02d8547023a 0x1682020c041106e 0x95401e811310da) (w 0x92c26c81d503b6 0x10402b812709c6 0xf4046811280b7 0x13640ea81db03e2)))) (q (q (q (w 0x16c2a384e30496 0x233202dc04100ae 0x1562040c04100ae 0x129c33f4093910a) (w 0x2cc09385da8167 0x98404081f90126 0x16e02d83b30002 0x15c02d82490fc9)) (q (w 0x15c292848f0082 0x15c317405b8082 0x2042e240938082 0x404988330a5e) (w 0x16e1d9805b110e 0x45c41e804b00a5 0x124c020805b00ae 0x1a9c05084d9111e))) (q (q (w 0x10402d80570496 0x10402b846e8083 0x101c0c0845e80a7 0x124c38f827505c6) (w 0x90426c822900b7 0x10cc00883db09c6 0x148c2ef804107ce 0xed402b8045018e)) (q (w 0x16a040c0570df6 0x136411483db0bd6 0x31c271824108ca 0x10402b83b50a46) (w 0x2042278011088e 0x90c090857480b7 0x3440b385d90212 0x113c008805b043a)))))) (q (q (q (q (q (w 0x15c1da80810882 0x14c02e81930082 0x10402b80e30766 0x1b14120804080a7) (w 0x2029c05700a6 0x83415f4057802a 0x116c164874280b7 0x714046868a80bb)) (q (w 0x24e1d6815a8103 0x2ce05d80bf0cf1 0x175205ac355066d 0x16042e780ed0ee2) (w 0x23a063c2d10dc6 0xac01940cd837a 0x346092854a8067 0x174400882a70329))) (q (q (w 0x20dc2e583b504ba 0x35e0d6818c81a7 0x16f2071c2050d3d 0x20dc1c240eb8996) (w 0x19e40908516820b 0x45e05e814c8213 0x95208fc1b91179 0x1d9a098c1c90396)) (q (w 0x16c405484fd0036 0x198c0988559106e 0x4a402286168037 0x15642cd801b00be) (w 0x8ec12b401b8cc6 0x69408e85770263 0xb5c30b411d8ab2 0x6c331811d076a)))) (q (q (q (w 0x6c04782028037 0x14c30b401b8b36 0x6e020801b03ea 0x6c30b80190691) (w 0x10607681aa8037 0x47600d813b0bb5 0x6c2cd844f0081 0x10608e85588037)) (q (w 0x6e047801b0269 0x62020c0410c2e 0x6aa00dc0410036 0x1932020c08f03ea) (w 0x234a08ec023003a 0xadc16141338426 0x14c0208616826b 0x176c3e687788083))) (q (q (w 0x4a4097812d0ab2 0x51e30b813b8036 0x112c2fe8149876a 0x1ea0a5c0410c3e) (w 0x14fc17e813f01e2 0x49c09585770ab2 0x185c38c85db0242 0x78422086290276)) (q (w 0x1042f781490bfa 0x4ac2ed407b8296 0x6c0d1853f0342 0x1140a3401b80f6) (w 0x10400d86290882 0x10609a80f48037 0x20ec0a783b7019d 0x852022c1fd0012))))) (q (q (q (q (w 0x1fa4437407b82a2 0x16d2078c167036a 0x14405380f10666 0x3c641b868b0d72) (w 0x173c2a5835b02f9 0x81c0ea85dd0e76 0x65c33c80910172 0x53c2e580f102d2)) (q (w 0x21bc34580a7106e 0x81c25785dc81e3 0x152c2e7869907fa 0x2f43fb87e107f2) (w 0x21bc0fb80f1004a 0x53c41b80ed0d16 0x2ac297801a81e3 0x177207ac8370b9e))) (q (q (w 0x3d41a8835b0622 0x3d641b85cf029e 0x20dc2c381b701e1 0x72c41380708243) (w 0x172c09081cf001e 0x152c08b80f1029e 0x1c641b858701ea 0x152a07ac1b901e1)) (q (w 0x304030811785ce 0x72412d884f0eee 0x20dc078814f0b96 0x31412d41218d72) (w 0x20dc0908169036e 0x3d403880f1029e 0x2122038c8370b0e 0x161c038814f0306)))) (q (q (q (w 0xe2418840c5906e 0x173a078c373029e 0x10f407882890ffa 0x3b40ef84a90cce) (w 0xf6c00d85d707c2 0x20dc2c3814f00e2 0x3d61da87be81e3 0x3d43ef80c101a1)) (q (w 0x3c442981a30a6a 0x63437b800304b6 0x1c41ed814f018a 0x3160da88370b0e) (w 0x17742a5835b0059 0x65c10382050b9e 0xb641b85cb02ca 0x20ec0d18205022d))) (q (q (w 0x21bc016885302e2 0xf6c1b98277018a 0x161c0a7801b00e2 0x1a4173402d906e) (w 0x161c06280ae81e3 0x6a2016c02d106e 0xf6c04f86b900d6 0x161c0a7802d00e2)) (q (w 0x2e406840af906e 0x14d4057800f018b 0x6242e588530346 0x1c41ed809f029e) (w 0x2be41b8587005a 0x2e43ef80f10a95 0x2e60a788370186 0x1842e6828d0a69)))))))) (q (q (q (q (q (q (w 0x199c05c867900d6 0xf840ef80af0952 0xf6c04f837304ee 0xb435c805100e2) (w 0x161c0ba88370b0e 0x314345402d906e 0x1b40358679038a 0x14601688370b0e)) (q (w 0x1bc10281bd01d1 0x1eac2e7406d803a 0x1c8c10481bd00df 0x1c433780ed00da) (w 0x53c016853500a2 0x1b641b85dd0b0e 0x1b204fc1b910dd 0xb42c3809f038e))) (q (q (w 0xd42ec406d906e 0x1c433785d70a6a 0x14d402885cd00da 0x53c06b8035906e) (w 0x6ba028c8370b0e 0x1072036c0090006 0x17441d987df0796 0x1b433785cd0272)) (q (w 0x57429a85d70006 0x8142a580710442 0x1ae40dc868b013e 0x161c016814f006a) (w 0x146c2e740af906e 0x2bc37b8197113e 0x75410285dd0a96 0x14404f81b9038e)))) (q (q (q (w 0x161c0a785cb006a 0xd641b802d00e2 0x34c028c0550b99 0x81404f4055906e) (w 0x15400480030192 0x161c01a802d0a6a 0x6e43454055906e 0x15441b8587005a)) (q (w 0x65c036805080ab 0x1540dc86d30d16 0x53c2e58535006a 0xd601688370b0e) (w 0x5741db83e50b99 0x175c1a080610d72 0x214c1e5868b00e2 0x6e44378207029e))) (q (q (w 0x20dc2c381a3005a 0x81c2ee806f006a 0x10f40dc886f0442 0x161c07681a30bb2) (w 0xb441b80710bae 0x1b5c0b84051806a 0x19e4038808108ee 0x53c0c4883b005a)) (q (w 0x161c01a805103ca 0x11042ab402d906e 0x1460de801a806b 0x154a02ac1a31119) (w 0x21d42ab406d825e 0x1be27784f30ab6 0x22742ab84430a89 0x14c2d440718e4e))))) (q (q (q (q (w 0x9a413288108103 0x2be4028814813f 0x2e62d784f30b51 0x952037c06f0aa5) (w 0x1dc0b540c38392 0x7540e486a90c72 0x8f4000825500ea 0x1de0bf8053015e)) (q (w 0x5e4038812906b1 0x13fc12b81910022 0x1d438d815d00ee 0x10c057816f0842) (w 0x5fc00b87e90dae 0x198c029823d04aa 0x29427987828087 0x3b4008816310ea))) (q (q (w 0x203c076407582ee 0x1d60ae805300ea 0x3b2037c06f01d9 0x1a7203bc1cb0186) (w 0x40c02981770032 0x91c07640a581da 0x30e16a8880815f 0x3162e184f30b79)) (q (w 0x5dc03b80c301e6 0x6cc11280a501da 0x6c03a84df018a 0x1dc06180a502da) (w 0x1d602980ed02ee 0x20dc05280530171 0x179a03ac07501da 0x1d203bc5ed09e6)))) (q (q (q (w 0x1aa203ac0ed048e 0x1d603a80a500a6 0x10dc0af82950c81 0x14c117807700ea) (w 0x2960af864080ef 0x1de07680770d81 0x1ba044c82f0111 0x29400c835101f6)) (q (w 0x2e40bb80890036 0x1dc41b800100ea 0x14c117815f01da 0x49400c806e80ef) (w 0x1040d281ef02ee 0x1dc35480ed015e 0x3b2037c07500a6 0x1aa403780110c86))) (q (q (w 0x3b2037c15f00a6 0x3b4123806f04aa 0x17a203ac4eb00df 0x14c179407780de) (w 0x97401685d48113 0x173c34284a3005b 0x1b6036854a814b 0x62057c6c904fd)) (q (w 0xcc0ac401f803e 0x195437480148067 0x2e603787b2802b 0x6a02fc05f0bbd) (w 0x121400d40c38372 0x346244801a818b 0x6a06bc4790035 0x118c1ed40ed87aa)))))) (q (q (q (q (q (w 0x3d6037824e81e3 0xc6a07dc3150035 0x118c1ec410388c6 0x4863d6801a822f) (w 0x6a092c2270035 0x157c00d4127867e 0x4d603783168257 0x6a01cc0390035)) (q (w 0x22f400d41398eaa 0x51e23182228277 0x6a0a4c1610035 0x118c09b414b8e76) (w 0x1be03784d0826f 0x6a0a6c8c10035 0x1e400d406380c6 0x56611c801a80f3))) (q (q (w 0x6a047c463011d 0x118c02b415b83e6 0x57e466801a80af 0x6a0b0c4630551) (w 0x47c00d40938126 0x58e368801a823f 0x6a0b2c4310035 0x127403a401b8386)) (q (w 0x22c080811482d7 0x45609180808117 0x1684124889d0031 0x1582091c0530802) (w 0x20208ac123022a 0x45608a85470252 0x454298812d0101 0x45607681588103)))) (q (q (q (w 0x1c005800d055d 0x4b610c87be8247 0x1e003800b055d 0x1664000835103d1) (w 0x5c0b1829f1082 0x1afa0b6c24b005e 0xa920bac5c900ee 0x540ba4177801a)) (q (w 0xeb40b68433079e 0x1ccc01781770002 0xebc0bd87bf001a 0xa6c00f82de802b) (w 0x6400f870482db 0xa040d8803302f3 0x2421982bd02da 0x5dc04d83ad0026))) (q (q (w 0x3439983af005e 0x1c5400b84108067 0x1ccc019811908b2 0xeb400687bf0026) (w 0x5d2019c17b0136 0xa740a284990866 0x41258843002a 0x34399802f02ee)) (q (w 0xcc1d7817b0f7e 0x3410780da802b 0x26c087808d0067 0x9243bd869d009a) (w 0x5600483af002a 0x4c13a802f010d 0x2c406b404d834a 0x2360d28526810f))))) (q (q (q (q (w 0x4021808706d1 0xcac01987770176 0x9e4026809d0642 0x13c00680050736) (w 0xbcc00480ef011a 0x1de413c4015802a 0xce17980ef034a 0xc4c019404d8ee6)) (q (w 0xdc4063404d809a 0x19c00e85c91046 0x21408580490c3a 0x5409f82b70f82) (w 0x1efc0bd802f0066 0x68c00c404f825e 0x1efc0bd804f00cf 0x37c05f867a809f))) (q (q (w 0xfa043c10b0092 0x74c08780bf0382 0x21c100824b0142 0x4c027817b005e) (w 0x5400382750f7e 0x13401983ad075e 0x33c22a8020807f 0x6c40e98841002e)) (q (w 0x5e019802f002a 0x12406f801d0cf5 0x5c3e080850216 0x13c0bd802f007e) (w 0x1c13a87bf0026 0xcc1d683af002a 0x10d40924017809a 0x22341e78611099a)))) (q (q (q (w 0xa8c1a8813f08c2 0xdc4000806708e2 0x9d4009804f002e 0x1343df817b000e) (w 0xcc1d783ad002a 0x5603880748027 0x17200bc2471139 0x124007401d8346)) (q (w 0x860d1813d0106 0xd441ab832d0975 0xfe15d86108067 0x19ea026c3b502f5) (w 0x4bc02680bd076a 0x13641b809101a6 0x1f4027c20501c9 0x1141e7811e80bb))) (q (w 0x3a400c805d0a56 0xc40274045876a 0x9c42ce8003008a 0x2440818319064a) (w 0xc602683b701d2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(3,123158390112402),(8,1425454),(9,16175071453),(10,58337607456804438612557848),(11,12953444497),(12,15033811097),(13,100615582826610),(14,9187564043224904753297),(15,1008923974544007311),(16,4888575756175754609250222847697038),(19,10470162529),(22,1008911881929015360),(24,950374434233311383),(25,75263897241113682925772825),(26,1080947480902361112),(27,1085489020795371696),(28,15168061554),(29,864793943195304033),(30,8117414171427267051666),(31,1053968771675185248),(32,132506923270320),(33,14362878139),(38,950373333110808714),(40,1761394),(41,225),(42,1085495067438080145),(43,14362271859),(44,851243555451494426),(45,1121523313090437255),(47,113262784274447),(49,124259176767602),(54,123158188458008),(55,7718420567),(57,9150670541882943471783),(58,8188248174),(59,7919722575),(60,9003006521148272238706),(61,8671010148973494280327),(63,8265006132916888109192),(64,1490998),(68,1573020),(69,8117414171427266986122),(71,1007731),(73,117110606110834),(75,116010826260627),(76,131956429250672),(79,129205704024239),(82,1008923977161039936),(87,136902150914145),(89,7932964726946336424000),(90,4464643543925894299670),(92,67077927714871),(97,12282388594),(98,16712114290),(101,117659959230615),(102,1761403),(104,2007154),(106,4464643538427195088921),(107,134154512908402),(108,1058470171138973835),(113,824245053740466312),(116,117657945956491),(117,123157785567328),(118,129208120270962),(120,15705333875),(122,35738154893360),(123,1085497266461343889),(124,7158178969948368552070),(125,117112149532786),(126,8265132242505634627724),(127,136905372663886),(129,117661905338483),(130,14429905052),(132,864776900161126534),(134,13892960409),(136,71637525718743957326094478),(138,1099007517198622834),(139,15436898419),(142,1058448728514551943),(144,136903292018802),(145,15033983168),(146,1099002568255373426),(147,136903694671986),(149,124259378307186),(150,1835152),(152,106115422879901),(153,1121523864255873177),(154,7718396007),(155,136351656632435),(156,15168323698),(157,1017931175476478066),(158,7674638264415126954119),(160,136905305702588),(163,126458199466099),(164,131957100347506),(165,1099007517198532722),(166,136903694753906),(169,126456924618863),(171,106113140916321),(172,134155587002482),(173,6899906522572792053874),(175,14765236338),(176,107214866964595),(177,15839232114),(178,136903694426226),(181,67077927714919),(188,8892339567503420366993),(189,15033958552),(194,136905372786883),(203,64986920965243517535568010),(204,9187582063122851659970),(205,8855446079355061403737),(211,12886147169),(223,102264782938136),(230,4766938247725361725835215040094342),(233,118757524684936),(236,136904701403248),(243,846779546028187787),(267,15705071739),(272,15704932475),(282,544998783340699670),(309,1085496717980852429),(311,873801142584434822),(313,12282175635),(316,15033663640),(321,7674777890850203615367),(323,96768768565387),(325,123158188736570),(327,463901001343385614),(328,8265006138965208817798),(334,136354475802744),(336,596758131813980357348623253679),(339,873798944769122442),(368,571996606812477373198469840918),(374,15839232179),(375,954878033860771985),(377,15033958556),(380,1121515617918664857),(384,96768768532615),(392,136903694672038),(396,117661972979858),(399,16711909592),(414,128657893843040),(432,1117015867252736089),(434,6174687291),(441,1040455772025577647),(457,8634085150470546735193),(487,15705358563),(488,7896044216647773003834),(494,124804368777350),(513,12550750362),(523,16376365243),(555,2040001),(567,16711909563),(569,1085494518957596873),(571,1040432681274704047),(581,1035951073422860384),(598,16174817455),(608,102816619372694),(644,1035908187906162790),(647,1080944184179867760),(652,1053922586415644778),(678,684627416971264024),(703,15571148995),(712,837749804301860987),(715,1085463728873414798),(718,119311374639250),(733,12886179937),(740,123159128309838),(771,126456722931809),(782,864771402066083937),(799,977399330331181209),(812,136351656632407),(813,136353804632183),(815,833229156942012438),(817,12953542809),(822,132506923581642),(825,963850593868234838),(829,1008886590141939808),(830,837749804301860922),(833,1040432131049119914),(835,819735405792378934),(838,9150593972441799458873),(843,1117015865104982112),(846,15033630864),(854,8486322025257252274310),(860,1040432130981970062),(862,128655746220129),(863,128657894408298),(865,927821796849270862),(868,16711688349),(871,1053965469784858720),(875,12550873242),(882,69823804902845401987997718),(893,1933532),(898,1085463728604979342),(908,1581232),(910,1053965471932342368),(921,121509458231453),(923,58034896359533268515733601),(941,1581240),(943,8670843516337842946223),(953,12953297049),(958,1040432681274695830),(960,8523413684433464967302),(962,8670987639222433071242),(963,100617260572822),(964,1121530462130856089),(976,1040455772629491847),(977,9150666051479267770566),(989,73752592536779443454320793),(991,15033958544),(1012,12550873258),(1014,549504033309335631),(1016,121510397894802),(1019,968374537145409671),(1034,12953542832),(1041,7969898747490334834833),(1051,1581239),(1065,1117024664487215270),(1071,8265105178570498179094),(1099,1008919572671488015),(1107,103366643630227),(1113,70729798237268071574225031),(1128,63225945612343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1160f683cf0275 0x64035803105bd 0x1341da83b701d2 0x1ae4022818e8063) (w 0x1ac01882b9008e 0x13407483b50032 0xc604883b70206 0xa72022c2f50791)) (q (w 0x126419188370f12 0x9dc2ce80450676 0x1fc418c80010612 0xed441b87be808f) (w 0x9406480a7008e 0xc6018834b0122 0x4b2023c22100e9 0x4bc2ee404d80a6))) (q (q (w 0xf3c031404f816a 0x18e011817880bb 0x176001805d1165 0x640b2819f009d) (w 0x8c4089404f808a 0x1a342e880f505e6 0x17408e8101009e 0x59432d841307f2)) (q (w 0x641808191033e 0xc94026804500c6 0x1fc418c810304e2 0xc01180250b3a) (w 0x29c06780010196 0xe01880910612 0x8e2de823111a1 0x11a001c3b70005)))) (q (q (q (w 0x184c30a843d0392 0x1d6c22b88370d2e 0x4ac0924025895a 0x128402880a48063) (w 0x168424e802c808b 0xb6052804500a2 0xee2022c23f114d 0x59c201404780a2)) (q (w 0x13e07d8274809b 0x5ea02ec0530031 0x144018406380a6 0x8b402280f88063) (w 0x19e068814a808b 0x1854038c12f0bb1 0x21624c80d480fb 0x5aa043c2a1079d))) (q (q (w 0x25c2ce408d811e 0x2460938121040e 0x36403586b9022d 0x1a4382406b82d2) (w 0x51c03a4097829e 0x113c25680108137 0x1b0c220850e813b 0xeec3b9869c814b)) (q (w 0x9e1dd87bf004e 0x1872032c0650e6d 0x69c041813d0092 0xeec3df80650b76) (w 0x29e0b387808107 0x3c13383dd0271 0x3c0b080b88163 0x19ec05b8234816b))))) (q (q (q (q (w 0xedc1da85f10ce6 0x111c21e85df03b2 0x2ee28c800f016a 0x12840a180b703d5) (w 0x98c1fd40bd8366 0x2c400783dd017a 0x2f60ef867d0d0e 0x2ec1db866d0149)) (q (w 0xf7405e8001016a 0x5ca052c00f04ca 0x168c1b980b58f0a 0x99413183dd014a) (w 0x422052c0b1001e 0x99433640bb906e 0x41c0ee40bd87ba 0x1e8c237848f040e))) (q (q (w 0x2ec11f822b017a 0xf741b9816f036a 0x294007826304da 0x61405381408177) (w 0xfda053c24104c6 0x59c33681550826 0x31e0378672817b 0x177a064c3dd0f45)) (q (w 0x98c229807705be 0x4c37d407784ca 0xfec029818700ee 0x1a1c25080c90afe) (w 0x29c05e816f0a32 0x9b413182650176 0xe405283dd001e 0x1dc176401387ba)))) (q (q (q (w 0x15fc1fd87a3030e 0x126c009826304da 0x17c405e851902de 0x9b41ee8241014e) (w 0x1a1c007826504c6 0x232009c0a50176 0x4c2848011089a 0x44168805e8073)) (q (w 0x56c343828f001e 0xe41ee8265016a 0x3c00985090022 0x4a42a6403982ba) (w 0x177c1da867b021a 0x54a01cc00f0072 0x31a02fc00f0026 0x177c058805f076e))) (q (q (w 0x144339405f801e 0x164404f821680a3 0x128c24e805080ef 0x17c22580750a12) (w 0xe403b80130a12 0x65c3fb800d001e 0x53c23b81690392 0x33403a400d8d06)) (q (w 0x1df41a283108027 0xecc00c820d029e 0x14605c85a88073 0x1160a8823f0089) (w 0x39c07986d70b79 0x225c122811b04aa 0x16f202fc19f0022 0x17c09882590cbe)))))) (q (q (q (q (q (w 0x1a7441b80810152 0x17e0bd82790aa6 0x8e40a802304ad 0x3cc1db8059008d) (w 0x10430a40598766 0x2e42fa871d0882 0xedc02380cd00b2 0x1c7402840418766)) (q (w 0x17c00c85e70ebe 0x1042de823f008e 0x3340ef802305e6 0x8e1d983b7008e) (w 0x6438e800d0915 0xedc1d9804700be 0x33401185a900ea 0xe430c400d8766))) (q (q (w 0x128424a86110b52 0xecc023805f093a 0xbc3994023876e 0x28407181cb007a) (w 0x1efc26082730f0e 0x179c41b81050182 0xecc1db804700be 0x20406680b88073)) (q (w 0xecc1db80470072 0x17d40d186150882 0x8c0068019025a 0xecc1db804700be) (w 0x6ec01d822a801b 0x1600680050cc6 0xa4025818100fd 0x74c3f483430c7e)))) (q (q (q (w 0x28405f802b01ba 0x194179861d000e 0x64006812d0cc6 0xbca002c0050766) (w 0x6400281e70cc6 0x67c0ab40058766 0x1d2011c257000f 0x1c4220812f005a)) (q (w 0xedc2e480cd0346 0xecc00c80230f7e 0x1eec13a4029801a 0x18fc070882303aa) (w 0xf4089804b012a 0x2843df80050116 0x8c05985cb05e6 0x161d9800d0032))) (q (q (w 0x2843df88230e65 0x8c2e580b305e6 0x4bc00283b30032 0x1fb4038402b801a) (w 0x172c002802b006e 0x1724066812f005a 0xedc00680190046 0x9d2002c0290766)) (q (w 0x3f4163802f0146 0xa1c041807f021e 0x2c004804900c2 0xbcc3df8029000a) (w 0xecc00c800d0046 0x2e12582f2800b 0x2c00c80070e31 0x161d9800d000a))))) (q (q (q (q (w 0x11c41b81370025 0xedc1d9817b015e 0xd2003c005001a 0x4a42a78007013a) (w 0x140bd800d076e 0x9dc04240058766 0x140378550800f 0x1424783608017)) (q (w 0xe4c0b387e8801b 0x66c221843d0022 0xb441b280ff07a2 0x12ec2a9800b0772) (w 0xc341a88361001a 0xc7c1cd80050aa2 0x2e1a8800506c2 0xd84005814d00d9))) (q (q (w 0x2005c351000a 0x360058357000a 0xca009c0050771 0x1a7438c819f0422) (w 0x1804005836102f6 0x2e0298005001a 0x409480ab10bd 0x1d2005c00b000a)) (q (w 0x20dc0bd400d867a 0x1c07686e48047 0x3ac021817a800f 0x12b430a4029800a) (w 0x46226843f0022 0x5ec00880070c21 0x7fc056802900ea 0x196404081290c32)))) (q (q (q (w 0x2c00280230002 0x1b3c012817a800f 0x19640948007001a 0x14c00280230002) (w 0x2e029806d000f 0x9e434e82490029 0x12640298043037e 0x2c00285510ab6)) (q (w 0x140484007800e 0x36002809a8017 0x18c00386c904f1 0x15c03a400780a6) (w 0xa9a008c08f000a 0x25c42980f100d6 0x73200ac007029e 0x8e003820d00b6))) (q (q (w 0x6403d82910099 0x963df82f3000e 0x6cc23683cb05c1 0xa6040830d016e) (w 0x941458013002a 0x13a427380070032 0x1efc00280010022 0x9bc02240138246)) (q (w 0x64002809902f2 0x6cc170402b800e 0xc3405b802b0516 0x172400a87a10102) (w 0x1afc0788447087a 0x13a400380190026 0xbcc00280010022 0x4ca009c1230f7e))))))) (q (q (q (q (w 0x1c400ac405003a 0x5430a401d800e 0x642e48441003a 0x5609187bf000e) (w 0xa2c00a80230051 0x139c0038019004a 0x14000801109d2 0x152000c0130246)) (q (w 0x10f42e4807d080a 0x4c00086bf088e 0x1efc00880070032 0x165c03981108003) (w 0x68c17b817901ee 0x1c00c8069000a 0x4cc0cc84ba8023 0x4e00382f90426))) (q (q (w 0x1af400081350c0d 0x840048170802b 0x26003859705ee 0x36000808f0019) (w 0x4e13580130021 0x112c21f85c900e2 0x3401386070246 0x5600a8001022e)) (q (w 0x122c21f80130c29 0x18443df800d007e 0x408b80150bce 0x5c096400180a6) (w 0x1740298001001b 0x34406b4001800e 0x400d80c30006 0xe0008047000e)))) (q (q (q (w 0x1e84239804f001d 0x3b403380d904d6 0x4540a4400f8002 0x40af824b01a2) (w 0x4c00780088027 0x404480470032 0x1c3df801f0246 0x44004400f800a)) (q (w 0x1ab2004c0070032 0xbbc20f82830842 0x24c0b1873302b2 0x40af824b01a2) (w 0x24000824b0292 0x11c00c8003001e 0x7c09180010112 0xe00380050f7e))) (q (q (w 0xbbc20781a3010d 0xe041bc80310972 0x2c0b280c50426 0xc0078001000e) (w 0x1c00c87bf0246 0x62001c001008e 0xe0018007001a 0x9040688079082d)) (w 0x14c0018001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1413,Z2656,Z4115⟩,⟨(R Z401 u80 80),Z1778,(R u126 Z2992 126),(R Z401 u80 80)⟩,⟨(R (R Z670 u79 79) u109 109),Z2055,Z3328,(R (R Z670 u79 79) u109 109)⟩,⟨Z1156,Z2269,Z3999,Z1156⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1470 u31 31) u157 157),Z2733,Z4156⟩,⟨(R u90 Z497 90),(R u98 Z1837 98),(R u63 Z3031 63),(R u90 Z497 90)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u98 Z2148 98),Z3842,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1217,(R u45 Z2333 45),Z4035,Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R u126 (R u90 Z1533 90) 126),(R u63 Z2814 63),(R u65 Z232 65)⟩,⟨Z548,(R u98 Z1932 98),(R u63 Z3135 63),Z548⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2200,Z3916,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1273,(R (R Z2456 u47 47) u176 176),Z4060,Z1273⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),Z329⟩,⟨(R Z614 u80 80),Z2011,(R u63 Z3233 63),(R Z614 u80 80)⟩,⟨Z1037,Z2242,Z3944,Z1037⟩,⟨Z1343,Z2594,Z4081,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1426,Z2681,Z4120⟩,⟨(R u1 Z417 1),Z1789,(R u126 (R u90 Z2998 90) 126),(R u1 Z417 1)⟩,⟨Z706,Z2064,Z3613,Z706⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2282 45),Z4020,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z4162⟩,⟨(R u15 Z518 15),Z1850,Z3071,(R u15 Z518 15)⟩,⟨(R u16 (R u15 Z784 15) 16),(R u98 Z2157 98),Z3868,(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2370,Z4041,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨Z275,(R u126 Z1542 126),(R u63 Z2821 63),Z275⟩,⟨(R Z560 u79 79),(R u98 Z1943 98),(R u63 Z3139 63),(R Z560 u79 79)⟩,⟨Z934,(R u111 Z2209 111),Z3924,Z934⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2487 u80 80) u128 128),Z4065,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z336,(R u98 (R u65 Z1695 65) 98),(R Z2934 u185 185),Z336⟩,⟨(R u15 Z621 15),Z2020,(R u63 Z3241 63),(R u15 Z621 15)⟩,⟨Z1065,Z2254,Z3949,Z1065⟩,⟨(R (R Z1366 u31 31) u155 155),(R Z2620 u179 179),Z4092,(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1433 90),(R (R Z2697 u84 84) u114 114),Z4135⟩,⟨(R u65 Z447 65),Z1795,(R u90 Z3007 90),(R u65 Z447 65)⟩,⟨(R Z719 u80 80),(R u45 Z2083 45),Z3639,(R Z719 u80 80)⟩,⟨Z1182,(R u45 Z2296 45),Z4025,Z1182⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1500,Z2757,(R (R Z190 u66 66) u84 84)⟩,⟨(R u15 Z525 15),(R u45 Z1867 45),Z3111,(R u15 Z525 15)⟩,⟨(R u16 Z790 16),Z2170,Z3901,(R u16 Z790 16)⟩,⟨Z1247,(R Z2377 u109 109),Z4047,Z1247⟩⟩,⟨⟨Z300,Z1643,Z2859,Z300⟩,⟨Z565,Z1958,(R u126 Z3222 126),Z565⟩,⟨Z962,Z2223,Z3929,Z962⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2512,Z4070,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1736 98),Z2947,(R Z352 u79 79)⟩,⟨(R u45 (R u15 Z633 15) 45),Z2043,(R u63 Z3271 63),(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2258,Z3955,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2636,Z4100,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1452,(R Z2722 u181 181),Z4139⟩,⟨Z455,(R u98 Z1826 98),(R u63 Z3024 63),Z455⟩,⟨(R u15 Z735 15),(R Z2112 u109 109),Z3765,(R u15 Z735 15)⟩,⟨Z1190,(R (R (R u45 Z2302 45) u47 47) u173 173),Z4030,Z1190⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1527 90),(R u126 Z2793 126),(R u1 Z211 1)⟩,⟨Z541,Z1894,(R (R Z3119 u123 123) u128 128),Z541⟩,⟨(R u16 Z795 16),(R (R Z2195 u47 47) u171 171),Z3907,(R u16 Z795 16)⟩,⟨(R u90 Z1265 90),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4053,(R u90 Z1265 90)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2906 u119 119) u128 128),(R u15 Z317 15)⟩,⟨Z607,(R (R Z1983 u47 47) u167 167),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z607⟩,⟨(R (R Z967 u81 81) u84 84),Z2231,Z3937,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2538 u81 81) u114 114),Z4075,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z392,Z1751,(R (R Z2961 u123 123) u125 125),Z392⟩,⟨Z652,Z2051,Z3317,Z652⟩,⟨(R (R Z1151 u31 31) u151 151),Z2265,Z3959,(R (R Z1151 u31 31) u151 151)⟩,⟨Z1400,(R (R Z2645 u119 119) u123 123),Z4109,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1421 90),Z2664,Z4116⟩,⟨(R Z403 u80 80),Z1779,Z2994,(R Z403 u80 80)⟩,⟨Z671,Z2056,Z3488,Z671⟩,⟨Z1158,Z2271,Z4017,Z1158⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1471 u31 31) u157 157),Z2736,Z4158⟩,⟨Z498,(R u98 Z1839 98),(R u63 Z3035 63),Z498⟩,⟨(R u16 (R u15 Z781 15) 16),(R u98 Z2151 98),Z3847,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1218,(R u126 Z2367 126),Z4037,Z1218⟩⟩,⟨⟨(R u65 Z237 65),(R u126 Z1536 126),(R u63 Z2815 63),(R u65 Z237 65)⟩,⟨Z554,(R u98 Z1936 98),(R u63 (R u45 Z3136 45) 63),Z554⟩,⟨Z917,(R u111 Z2201 111),Z3918,Z917⟩,⟨Z1274,(R u111 Z2462 111),Z4061,Z1274⟩⟩,⟨⟨Z330,(R u98 (R u65 Z1689 65) 98),Z2912,Z330⟩,⟨(R Z616 u80 80),Z2013,(R u63 Z3234 63),(R Z616 u80 80)⟩,⟨Z1038,Z2250,Z3945,Z1038⟩,⟨Z1344,(R Z2615 u179 179),Z4082,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1427,Z2690,Z4121⟩,⟨(R u65 Z437 65),Z1791,(R u90 Z3001 90),(R u65 Z437 65)⟩,⟨Z715,(R u45 Z2065 45),Z3632,Z715⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2283 45),Z4021,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z172,(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4163⟩,⟨(R u15 Z519 15),Z1852,(R Z3092 u188 188),(R u15 Z519 15)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u98 Z2160 98),Z3895,(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u126 Z2371 126),Z4044,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨Z288,(R u126 (R u90 Z1545 90) 126),(R u63 Z2823 63),Z288⟩,⟨(R Z561 u79 79),(R u98 Z1948 98),(R u63 (R u45 Z3140 45) 63),(R Z561 u79 79)⟩,⟨Z935,Z2211,Z3925,Z935⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2488,Z4066,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z342,(R u34 (R Z1729 u2 2) 34),(R Z2935 u185 185),Z342⟩,⟨(R u45 (R u15 Z622 15) 45),Z2021,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1069,Z2255,Z3950,Z1069⟩,⟨(R (R Z1367 u31 31) u155 155),Z2623,Z4094,(R (R Z1367 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u90 Z1436 90),(R (R Z2699 u84 84) u114 114),Z4136⟩,⟨(R u65 Z449 65),Z1796,(R u126 (R u90 Z3010 90) 126),(R u65 Z449 65)⟩,⟨(R Z720 u80 80),Z2093,Z3641,(R Z720 u80 80)⟩,⟨Z1184,(R (R (R u45 Z2297 45) u47 47) u173 173),Z4026,Z1184⟩⟩,⟨⟨(R u1 Z205 1),Z1502,(R u126 Z2781 126),(R u1 Z205 1)⟩,⟨(R u15 Z529 15),(R u45 Z1872 45),Z3113,(R u15 Z529 15)⟩,⟨(R u16 Z791 16),(R (R Z2191 u47 47) u171 171),Z3902,(R u16 Z791 16)⟩,⟨Z1248,(R u127 (R u111 Z2414 111) 127),Z4048,Z1248⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1654 u95 95) u128 128),Z2897,(R u15 Z308 15)⟩,⟨Z599,Z1959,(R u126 Z3223 126),Z599⟩,⟨Z963,Z2226,Z3931,Z963⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2513,Z4071,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z380,(R u98 Z1739 98),Z2958,Z380⟩,⟨(R u45 (R u15 Z634 15) 45),Z2044,(R u63 Z3272 63),(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z1075 u81 81),Z2259,Z3956,(R Z1075 u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z4103,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1453,(R Z2724 u181 181),Z4153⟩,⟨Z486,(R u98 Z1827 98),(R u63 Z3025 63),Z486⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R Z2116 u109 109),Z3773,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1191,Z2329,Z4031,Z1191⟩⟩,⟨⟨(R u1 Z213 1),Z1529,(R (R Z2802 u86 86) u114 114),(R u1 Z213 1)⟩,⟨Z542,(R Z1900 u109 109),(R (R Z3120 u123 123) u128 128),Z542⟩,⟨(R u16 Z796 16),(R (R Z2196 u47 47) u171 171),Z3909,(R u16 Z796 16)⟩,⟨(R u90 Z1267 90),Z2435,Z4054,(R u90 Z1267 90)⟩⟩,⟨⟨(R u15 Z318 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),(R u15 Z318 15)⟩,⟨Z611,(R (R Z1984 u47 47) u167 167),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z611⟩,⟨(R u18 Z983 18),Z2233,Z3938,(R u18 Z983 18)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z2539 u81 81) u114 114),Z4076,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z395,Z1763,(R (R Z2964 u123 123) u125 125),Z395⟩,⟨(R (R Z666 u79 79) u109 109),Z2052,Z3318,(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2266,Z3981,(R (R Z1153 u31 31) u151 151)⟩,⟨Z1401,(R (R Z2646 u119 119) u123 123),Z4110,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1423 90),Z2678,Z4118⟩,⟨(R Z404 u80 80),Z1780,(R u90 Z2995 90),(R Z404 u80 80)⟩,⟨Z702,Z2057,Z3495,Z702⟩,⟨Z1161,Z2275,Z4018,Z1161⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1473 u31 31) u157 157),Z2745,Z4159⟩,⟨(R u90 Z501 90),(R u98 Z1840 98),(R u63 Z3036 63),(R u90 Z501 90)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u98 Z2152 98),Z3848,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1228,Z2368,Z4038,Z1228⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1538 90),(R u63 Z2817 63),(R u65 Z238 65)⟩,⟨Z558,(R u98 Z1937 98),(R u63 Z3137 63),Z558⟩,⟨Z922,(R u111 Z2203 111),Z3922,Z922⟩,⟨Z1277,(R u111 Z2463 111),Z4062,Z1277⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1692 65) 98),Z2920,Z332⟩,⟨(R Z617 u80 80),Z2016,(R u63 Z3237 63),(R Z617 u80 80)⟩,⟨Z1063,Z2252,Z3946,Z1063⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z2616 u179 179),Z4085,(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R (R Z2695 u84 84) u114 114),Z4122⟩,⟨(R u65 Z443 65),Z1792,(R u126 Z3003 126),(R u65 Z443 65)⟩,⟨Z717,(R u45 Z2076 45),Z3633,Z717⟩,⟨(R (R Z1180 u95 95) u119 119),(R u45 Z2284 45),Z4022,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z176,(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4165⟩,⟨Z522,(R u45 Z1854 45),(R Z3093 u188 188),Z522⟩,⟨(R u16 (R u15 Z786 15) 16),(R u98 Z2163 98),Z3896,(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u126 Z2374 126),Z4045,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u16 Z1620 16),(R u63 Z2824 63),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z563 u79 79),(R u98 Z1949 98),(R u126 Z3220 126),(R Z563 u79 79)⟩,⟨Z960,(R u111 Z2214 111),Z3927,Z960⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2499,Z4067,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z345,(R u98 Z1730 98),(R Z2938 u185 185),Z345⟩,⟨(R u45 Z628 45),Z2040,(R u63 Z3269 63),(R u45 Z628 45)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2256,Z3952,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1381,Z2624,Z4096,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1439,Z2700,Z4137⟩,⟨(R u65 Z450 65),Z1798,(R u63 Z3019 63),(R u65 Z450 65)⟩,⟨(R Z721 u80 80),Z2100,Z3644,(R Z721 u80 80)⟩,⟨Z1187,(R (R (R u45 Z2299 45) u47 47) u173 173),Z4028,Z1187⟩⟩,⟨⟨(R u1 Z206 1),Z1503,Z2782,(R u1 Z206 1)⟩,⟨(R u15 Z530 15),Z1881,Z3117,(R u15 Z530 15)⟩,⟨(R u16 Z792 16),(R (R Z2192 u47 47) u171 171),Z3903,(R u16 Z792 16)⟩,⟨(R u90 Z1262 90),(R u127 (R u111 Z2416 111) 127),Z4050,(R u90 Z1262 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2898,(R u15 Z309 15)⟩,⟨Z600,(R (R Z1979 u47 47) u167 167),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z600⟩,⟨(R (R Z964 u81 81) u84 84),Z2229,Z3935,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2525,Z4073,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z382,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2959 u123 123) u125 125),Z382⟩,⟨(R u45 Z638 45),Z2046,(R u63 Z3273 63),(R u45 Z638 45)⟩,⟨(R u18 Z1087 18),Z2261,Z3957,(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4105,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1464,(R Z2726 u181 181),Z4154⟩,⟨Z489,(R u98 Z1828 98),(R u63 Z3029 63),Z489⟩,⟨(R u16 (R u15 Z778 15) 16),Z2117,Z3774,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1192,(R u45 Z2330 45),Z4032,Z1192⟩⟩,⟨⟨(R u65 Z225 65),(R u126 Z1530 126),(R u63 Z2808 63),(R u65 Z225 65)⟩,⟨Z546,(R Z1903 u109 109),(R (R Z3122 u123 123) u128 128),Z546⟩,⟨(R u16 Z797 16),(R u111 Z2197 111),Z3914,(R u16 Z797 16)⟩,⟨(R u90 Z1268 90),(R u16 Z2448 16),Z4056,(R u90 Z1268 90)⟩⟩,⟨⟨Z319,(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z319⟩,⟨(R Z612 u80 80),(R u111 Z1989 111),(R (R u126 Z3229 126) u128 128),(R Z612 u80 80)⟩,⟨Z1023,Z2235,Z3941,Z1023⟩,⟨(R u90 Z1337 90),(R u34 (R u18 Z2551 18) 34),Z4077,(R u90 Z1337 90)⟩⟩,⟨⟨Z398,Z1764,Z2965,Z398⟩,⟨(R (R Z667 u79 79) u109 109),Z2053,Z3325,(R (R Z667 u79 79) u109 109)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2267,Z3987,(R (R Z1154 u31 31) u151 151)⟩,⟨Z1403,Z2647,Z4111,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u90 Z1424 90),Z2679,Z4119⟩,⟨(R Z405 u80 80),Z1781,(R u126 Z2997 126),(R Z405 u80 80)⟩,⟨Z704,Z2060,Z3496,Z704⟩,⟨Z1167,(R u45 Z2281 45),Z4019,Z1167⟩⟩,⟨⟨(R u65 Z130 65),Z1478,(R (R Z2747 u119 119) u125 125),Z4160⟩,⟨Z512,(R u98 Z1841 98),(R u63 Z3037 63),Z512⟩,⟨(R u16 (R u15 Z783 15) 16),(R u98 Z2154 98),Z3866,(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1229 u84 84) u86 86),(R u126 Z2369 126),Z4039,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u126 (R u90 Z1539 90) 126),(R u63 Z2820 63),(R u65 Z239 65)⟩,⟨(R Z559 u79 79),(R u98 Z1942 98),(R u63 (R u45 Z3138 45) 63),(R Z559 u79 79)⟩,⟨Z926,(R u111 Z2207 111),Z3923,Z926⟩,⟨Z1280,(R u111 Z2466 111),Z4063,Z1280⟩⟩,⟨⟨Z333,(R u98 (R u65 Z1694 65) 98),(R Z2933 u185 185),Z333⟩,⟨Z618,Z2019,(R u63 Z3238 63),Z618⟩,⟨Z1064,Z2253,Z3948,Z1064⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z2619 u179 179),Z4086,(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1432 90),(R (R Z2696 u84 84) u114 114),Z4133⟩,⟨(R u65 Z446 65),Z1794,(R u126 (R u90 Z3004 90) 126),(R u65 Z446 65)⟩,⟨(R Z718 u80 80),(R u45 Z2077 45),Z3637,(R Z718 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2295 45),Z4023,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z185,(R (R Z1499 u95 95) u125 125),Z2753,Z185⟩,⟨(R u15 Z524 15),(R u45 Z1866 45),(R Z3096 u188 188),(R u15 Z524 15)⟩,⟨(R u16 (R u15 Z787 15) 16),Z2166,Z3900,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1235,(R u126 Z2375 126),Z4046,Z1235⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1628 u31 31) u160 160),(R u63 Z2826 63),(R (R Z298 u66 66) u86 86)⟩,⟨(R Z564 u79 79),(R u98 Z1950 98),(R u126 Z3221 126),(R Z564 u79 79)⟩,⟨Z961,(R Z2220 u123 123),Z3928,Z961⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2511,Z4068,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1735 98),Z2946,(R Z348 u79 79)⟩,⟨(R u45 (R u15 Z631 15) 45),Z2041,(R u63 Z3270 63),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2257,Z3953,(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2630,Z4098,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1447,(R Z2721 u181 181),Z4138⟩,⟨(R u65 Z452 65),Z1799,(R u63 Z3023 63),(R u65 Z452 65)⟩,⟨(R Z723 u80 80),Z2106,Z3756,(R Z723 u80 80)⟩,⟨Z1189,(R (R (R u45 Z2300 45) u47 47) u173 173),Z4029,Z1189⟩⟩,⟨⟨(R u1 Z207 1),Z1508,(R u126 Z2787 126),(R u1 Z207 1)⟩,⟨(R u15 Z531 15),Z1888,(R (R Z3118 u123 123) u128 128),(R u15 Z531 15)⟩,⟨(R u16 Z793 16),(R (R Z2193 u47 47) u171 171),Z3906,(R u16 Z793 16)⟩,⟨(R u90 Z1264 90),(R u127 (R u111 Z2425 111) 127),Z4052,(R u90 Z1264 90)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2901,(R u15 Z314 15)⟩,⟨Z606,(R (R Z1982 u47 47) u167 167),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z606⟩,⟨(R (R Z966 u81 81) u84 84),Z2230,Z3936,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2537 u81 81) u114 114),Z4074,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z391,Z1746,(R (R Z2960 u123 123) u125 125),Z391⟩,⟨Z650,Z2047,(R u63 Z3274 63),Z650⟩,⟨Z1129,Z2262,Z3958,Z1129⟩,⟨Z1394,(R Z2643 u119 119),Z4108,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1469 u31 31) u157 157),Z2732,Z4155⟩,⟨(R u90 Z491 90),(R u98 Z1836 98),(R u63 Z3030 63),(R u90 Z491 90)⟩,⟨(R u16 (R u15 Z779 15) 16),(R u98 Z2145 98),Z3823,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1216,(R u45 Z2331 45),Z4034,Z1216⟩⟩,⟨⟨(R u65 Z231 65),(R u90 Z1532 90),(R u63 Z2811 63),(R u65 Z231 65)⟩,⟨Z547,Z1905,(R Z3123 u128 128),Z547⟩,⟨(R u18 (R u1 Z840 1) 18),Z2198,Z3915,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 Z1271 90),(R u16 Z2454 16),Z4059,(R u90 Z1271 90)⟩⟩,⟨⟨(R u15 Z320 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),(R u15 Z320 15)⟩,⟨(R Z613 u80 80),(R Z2007 u119 119),(R u63 Z3232 63),(R Z613 u80 80)⟩,⟨Z1025,Z2240,Z3943,Z1025⟩,⟨Z1341,(R u34 (R u18 Z2561 18) 34),Z4080,Z1341⟩⟩,⟨⟨(R Z400 u80 80),Z1770,(R (R Z2990 u26 26) u62 62),(R Z400 u80 80)⟩,⟨(R (R Z668 u79 79) u109 109),Z2054,Z3327,(R (R Z668 u79 79) u109 109)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2268,Z3995,(R (R Z1155 u31 31) u151 151)⟩,⟨Z1404,Z2652,Z4112,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
