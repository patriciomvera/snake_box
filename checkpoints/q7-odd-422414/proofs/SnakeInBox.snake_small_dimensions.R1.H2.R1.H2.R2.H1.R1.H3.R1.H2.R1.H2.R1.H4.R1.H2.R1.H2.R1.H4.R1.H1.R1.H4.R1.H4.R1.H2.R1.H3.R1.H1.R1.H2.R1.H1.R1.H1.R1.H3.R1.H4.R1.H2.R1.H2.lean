import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 12282380438) (lf 12986944728738600517664) (lf 95667175669776)) (node (lf 1237015) (lf 15503843527) (lf 110016824868412175078228012) (lf 16241279011)) (node (lf 87971601760398) (lf 12322848423038629232654) (lf 3350935) (lf 15436914790)) (node (lf 128655344107691) (lf 15101272217) (lf 3342673) (lf 128655344107691))) (node (node (lf 13490135177) (lf 103366643826858) (lf 133606435250403) (lf 1245251)) (node (lf 972865490711134356) (lf 15638012041) (lf 1990771) (lf 13825917006)) (node (lf 123705863954577) (lf 6510223433) (lf 3490079) (lf 123705863954577)) (node (lf 15906250925) (lf 120960977551514) (lf 3539297) (lf 15906250925))) (node (node (lf 9961593105863934074890) (lf 139100906021021) (lf 1612345848116068390) (lf 113260167282716)) (node (lf 120407194837147) (lf 128657491853515) (lf 7852679253) (lf 128655343566906)) (node (lf 1876149) (lf 16309199059) (lf 3522863) (lf 1876149)) (node (lf 96218677297294) (lf 105181121517887267174711324) (lf 3375473) (lf 96218677297294))) (node (node (lf 7674566190327676371080) (lf 1876169) (lf 1630361895557480490) (lf 123155906297886)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 1711436585662906428) (lf 128656685744206)) (node (lf 11879653513) (lf 16443449557) (lf 3195205) (lf 11879653513)) (node (lf 1378133375235407890) (lf 139103053652125) (lf 3187075) (lf 1378133375235407890)))) (node (node (node (lf 1630345) (lf 1531963) (lf 15101305041) (lf 113259361976336)) (node (lf 10671562903) (lf 5973286983) (lf 1135037413930598604) (lf 11677491246)) (node (lf 53328528793629) (lf 114363102478478) (lf 3514795) (lf 16242221170)) (node (lf 7315234859) (lf 1008925627771322520) (lf 3391835) (lf 7315234859))) (node (node (lf 2885902347) (lf 1548349) (lf 1876069) (lf 1245285)) (node (lf 1269787) (lf 58829979639883) (lf 1666395641519816754) (lf 1876150)) (node (lf 123705863905425) (lf 114912858316945) (lf 3227941) (lf 123705863905425)) (node (lf 26941189349415) (lf 53332555817037) (lf 3359079) (lf 26941189349415))) (node (node (lf 113810124972175) (lf 499761) (lf 127558852591782) (lf 15369207836)) (node (lf 119857371906203) (lf 6241755211) (lf 139104664576181) (lf 14630469699)) (node (lf 161635054706722) (lf 5973385299) (lf 3391803) (lf 161635054706722)) (node (lf 401455) (lf 123709890977949) (lf 3506545) (lf 401455))) (node (node (lf 7674638256168252833928) (lf 125358554317000) (lf 129758144512170) (lf 128653464518686)) (node (lf 1302559) (lf 15906480269) (lf 16980484317) (lf 14630559834)) (node (lf 32438747504683) (lf 14564253847) (lf 3162439) (lf 32438747504683)) (node (lf 133603213615283) (lf 9298167940976811278492) (lf 3416479) (lf 133603213615283)))) (node (node (node (lf 1368215) (lf 32439015923739) (lf 15101272225) (lf 133050571571216)) (node (lf 12282224791) (lf 14027399367) (lf 7315726417) (lf 11677769774)) (node (lf 2214830097) (lf 53331750412365) (lf 3244303) (lf 138553901154406)) (node (lf 7315365933) (lf 50033349713947) (lf 3244381) (lf 7315365933))) (node (node (lf 112161730035853) (lf 68723570860077) (lf 958565) (lf 16241590386)) (node (lf 32437673615379) (lf 99740291179273090748661770) (lf 134706483585203) (lf 16912924796)) (node (lf 417827) (lf 123709085556881) (lf 3211559) (lf 417827)) (node (lf 1360113478899417102) (lf 68725718605901) (lf 3506535) (lf 1360113478899417102))) (node (node (lf 13892968591) (lf 581699) (lf 7047274569) (lf 138548935098396)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 958569) (lf 15704342595)) (node (lf 12282306727) (lf 5973385237) (lf 3350935) (lf 12282306727)) (node (lf 97318524526737) (lf 121510733389981) (lf 3424627) (lf 97318524526737))) (node (node (lf 5570224147) (lf 1468229558448218178) (lf 1941613) (lf 1490979)) (node (lf 10551960966121102950414) (lf 44535523106831) (lf 2064608) (lf 138553095848026)) (node (lf 58827831861259) (lf 14497136790) (lf 3195211) (lf 58827831861259)) (node (lf 133053390684339) (lf 6510338079) (lf 3408255) (lf 133053390684339)))) (node (node (node (lf 1122313) (lf 1414162721943142426) (lf 63229100089443) (lf 1245219)) (node (lf 119307280490633) (lf 14564335817) (lf 202317388120144) (lf 133052584837166)) (node (lf 88521357631633) (lf 6510223439) (lf 3391773) (lf 88521357631633)) (node (lf 11611234445) (lf 12765570287405265141786) (lf 3440993) (lf 11611234445))) (node (node (lf 43433863553039) (lf 103916399665309) (lf 2007269) (lf 95667980976156)) (node (lf 50031738740763) (lf 129207314784459) (lf 134156727763122) (lf 123157785346106)) (node (lf 1482921) (lf 63228026183699) (lf 3408175) (lf 1482921)) (node (lf 96768768688294) (lf 68725987057741) (lf 3506539) (lf 96768768688294))) (node (node (lf 114908697059465) (lf 630857) (lf 1925227) (lf 102265185058846)) (node (lf 103914386186389) (lf 14832738507) (lf 2072701) (lf 123159127523406)) (node (lf 15503581351) (lf 14832804051) (lf 3506497) (lf 15503581351)) (node (lf 97318457376912) (lf 139103322218701) (lf 3424633) (lf 97318457376912))) (node (node (lf 99516339658901) (lf 15503794375) (lf 68726792478797) (lf 15033172003)) (node (lf 87421577519247) (lf 52232104501263) (lf 3227907) (lf 128657893703776)) (node (lf 129204361732267) (lf 6510288969) (lf 3359055) (lf 129204361732267)) (node (lf 12685058197) (lf 1843297) (lf 3539327) (lf 12685058197))))) (node (node (node (node (lf 1171593) (lf 100617260679318) (lf 12986944728738600452128) (lf 12214992912)) (node (lf 18656452626) (lf 1892551) (lf 139104127639757) (lf 16912449571)) (node (lf 87421510402190) (lf 114912858300615) (lf 3416479) (lf 15704342629)) (node (lf 1417261) (lf 14564270233) (lf 3162451) (lf 1417261))) (node (node (lf 110511187435657) (lf 103366643826842) (lf 128658297356515) (lf 13825671246)) (node (lf 972861642219094152) (lf 8560262142083443769480) (lf 64329148424243) (lf 14631223386)) (node (lf 88521223381137) (lf 6510223377) (lf 3522847) (lf 88521223381137)) (node (lf 15906349229) (lf 120410617757850) (lf 3162467) (lf 15906349229))) (node (node (lf 10671497359) (lf 139100905971869) (lf 1612345298024710182) (lf 119857237147676)) (node (lf 120409073885339) (lf 128657491869899) (lf 8389566549) (lf 133053390143546)) (node (lf 125356406571176) (lf 16309248211) (lf 3162419) (lf 125356406571176)) (node (lf 1450033) (lf 123709890978005) (lf 3441009) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 1745101) (lf 130307900137643) (lf 10604027934)) (node (lf 8117414157133615939724) (lf 14027432077) (lf 1711436585126035516) (lf 133054732320846)) (node (lf 15637815465) (lf 16443482325) (lf 3227973) (lf 15637815465)) (node (lf 1378164161560985618) (lf 9298167940976811344076) (lf 3219847) (lf 1378164161560985618)))) (node (node (node (lf 1237135) (lf 33539064487979) (lf 15101304993) (lf 119856431841296)) (node (lf 12282175639) (lf 5973352521) (lf 1135037413930598572) (lf 113261375242286)) (node (lf 2214846481) (lf 114363102445710) (lf 3547567) (lf 16912449637)) (node (lf 4094042157) (lf 1794139) (lf 3473755) (lf 4094042157))) (node (node (lf 5033517067) (lf 4094124077) (lf 827491) (lf 1876120)) (node (lf 32437673631771) (lf 50033081278475) (lf 1666395641519685682) (lf 15436529766)) (node (lf 1008894837687255184) (lf 123709085573321) (lf 3309861) (lf 1008894837687255184)) (node (lf 26941189349391) (lf 68725987057755) (lf 3408231) (lf 26941189349391))) (node (node (lf 113811198713999) (lf 499745) (lf 127008761233574) (lf 126454307012636)) (node (lf 119859250954395) (lf 7315497035) (lf 1103514964915290292) (lf 15033172035)) (node (lf 100617059377319) (lf 6241820755) (lf 3473723) (lf 100617059377319)) (node (lf 3288719377) (lf 139103053766869) (lf 3539313) (lf 3288719377))) (node (node (lf 5570207763) (lf 1630279) (lf 129758144315562) (lf 133051511095326)) (node (lf 17044242358287) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 15369715802)) (node (lf 58827831877675) (lf 14497235142) (lf 3211591) (lf 58827831877675)) (node (lf 133603213631667) (lf 9298154428528259072156) (lf 3539325) (lf 133603213631667)))) (node (node (node (lf 1630359) (lf 1414163272303001642) (lf 15101206689) (lf 138548129792016)) (node (lf 1302679) (lf 14564270279) (lf 7315726385) (lf 15369355310)) (node (lf 6509830173) (lf 5436465229) (lf 3457297) (lf 133056611369066)) (node (lf 7315234829) (lf 12765570287955625001034) (lf 3318163) (lf 7315234829))) (node (node (lf 1171471) (lf 68723570860061) (lf 1876195) (lf 16912679036)) (node (lf 50029859659795) (lf 99740291233316286277107722) (lf 133605898215603) (lf 12482797626)) (node (lf 811043) (lf 123709085524113) (lf 3244331) (lf 811043)) (node (lf 1360113478899384334) (lf 68725718605853) (lf 3359083) (lf 1360113478899384334))) (node (node (lf 113811198828687) (lf 614467) (lf 7047274569) (lf 10603487262)) (node (lf 85837127663781805736280076) (lf 7315628109) (lf 958553) (lf 16241279043)) (node (lf 127005875314855) (lf 7852499029) (lf 3375425) (lf 127005875314855)) (node (lf 97318524493969) (lf 139103053766813) (lf 3309941) (lf 97318524493969))) (node (node (lf 3422773267) (lf 13893181639) (lf 8389501035) (lf 12482723875)) (node (lf 88521357615255) (lf 52232104534087) (lf 3162371) (lf 15033213024)) (node (lf 90067113590792198824411146) (lf 14094483606) (lf 3244363) (lf 90067113590792198824411146)) (node (lf 12685058227) (lf 6376087631) (lf 3441023) (lf 12685058227)))) (node (node (node (lf 10268844169) (lf 103916399648939) (lf 106993846205060452603936802) (lf 11678187566)) (node (lf 119307817394313) (lf 15638077641) (lf 202317388120112) (lf 138550143057966)) (node (lf 123705863954589) (lf 53331750412305) (lf 3490077) (lf 123705863954589)) (node (lf 15906218155) (lf 120410684874907) (lf 3473761) (lf 15906218155))) (node (node (lf 25840603750411) (lf 139100906021045) (lf 1892455) (lf 12215091228)) (node (lf 50031738707987) (lf 129207314800843) (lf 133605831098546) (lf 12483076154)) (node (lf 1876137) (lf 12470404363979179180050) (lf 3440943) (lf 1876137)) (node (lf 792729753094504590) (lf 53332555702301) (lf 3244397) (lf 792729753094504590))) (node (node (lf 114910844559503) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 10603749406)) (node (lf 121506572230805) (lf 15906480331) (lf 68726792364093) (lf 13825253454)) (node (lf 15503646887) (lf 16443416787) (lf 3522881) (lf 15503646887)) (node (lf 97318323159184) (lf 123709890863261) (lf 3449251) (lf 97318323159184))) (node (node (lf 117108525703317) (lf 1646791) (lf 68726792478765) (lf 1876003)) (node (lf 720663361889681550) (lf 12322848423588720623686) (lf 3260675) (lf 133055940280416)) (node (lf 129205167038635) (lf 15101272277) (lf 3408207) (lf 129205167038635)) (node (lf 16443154581) (lf 53332555800657) (lf 10201726992) (lf 16443154581))))) (node (node (node (node (lf 1237129) (lf 12282282134) (lf 12986944728738332016672) (lf 102264245534736)) (node (lf 10671562903) (lf 1646665) (lf 139104127639725) (lf 12215238702)) (node (lf 1318945) (lf 114363102478534) (lf 3449251) (lf 15705350250)) (node (lf 3288703019) (lf 123709622493337) (lf 3277139) (lf 3288703019))) (node (node (lf 2885804043) (lf 103366643761306) (lf 133056343867619) (lf 14630977626)) (node (lf 972865490711134344) (lf 1663051) (lf 63228563054643) (lf 15033876576)) (node (lf 123705863938201) (lf 101553310987325458780586000) (lf 3178789) (lf 123705863938201)) (node (lf 15906218125) (lf 1810525) (lf 3309923) (lf 15906218125))) (node (node (lf 11745239183) (lf 139100905906333) (lf 127558852821190) (lf 123155772080156)) (node (lf 120409073901723) (lf 1679437) (lf 13724936101522781798484) (lf 138550948364346)) (node (lf 1368103) (lf 133055538430163) (lf 3277107) (lf 1368103)) (node (lf 3288719405) (lf 123709890977997) (lf 3457393) (lf 3288719405))) (node (node (lf 7674638256168252850316) (lf 1876173) (lf 129207851638955) (lf 15369224222)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 16980549853) (lf 138552290541646)) (node (lf 15637749897) (lf 14564352199) (lf 3293509) (lf 15637749897)) (node (lf 102816619602099) (lf 8265136760400524181660) (lf 3375485) (lf 102816619602099)))) (node (node (node (lf 1368207) (lf 33539064487963) (lf 15101272273) (lf 123154966773776)) (node (lf 1253527) (lf 7047094345) (lf 1067481769849749676) (lf 119858445107246)) (node (lf 53328528793617) (lf 113813011087502) (lf 3383707) (lf 16913309820)) (node (lf 3288702989) (lf 51133398278219) (lf 3490139) (lf 3288702989))) (node (node (lf 112710479126669) (lf 4094124061) (lf 860261) (lf 15436284006)) (node (lf 50029859676187) (lf 58829174300683) (lf 1666395090623021106) (lf 15704965226)) (node (lf 319523) (lf 114912858284177) (lf 3326245) (lf 319523)) (node (lf 25841409253391) (lf 53332555816989) (lf 3424615) (lf 25841409253391))) (node (node (lf 11745353871) (lf 401441) (lf 1908841) (lf 128653330300956)) (node (lf 119859250970779) (lf 6241787981) (lf 1135041811574325428) (lf 1876035)) (node (lf 11745435815) (lf 6241853525) (lf 3506491) (lf 11745435815)) (node (lf 401453) (lf 121510733455517) (lf 3359091) (lf 401453))) (node (node (lf 1812127763) (lf 56630151028807) (lf 1062978719843958954) (lf 138549069316126)) (node (lf 10551960966121102983190) (lf 1695823) (lf 3129438) (lf 126458467762266)) (node (lf 32438747488267) (lf 118761350283414) (lf 3293511) (lf 32438747488267)) (node (lf 102266796671155) (lf 6510338139) (lf 3359103) (lf 102266796671155)))) (node (node (node (lf 1630375) (lf 1414163272303001626) (lf 1013430876934635680) (lf 10470227996)) (node (lf 12282224791) (lf 15638012103) (lf 7315529777) (lf 126455514972206)) (node (lf 6509830161) (lf 53331750412361) (lf 3211543) (lf 138554169589866)) (node (lf 11879686315) (lf 12765570287955625000986) (lf 3375457) (lf 11879686315))) (node (node (lf 25840603766799) (lf 8389107757) (lf 1908965) (lf 86871887822876)) (node (lf 32437673615371) (lf 120410416455883) (lf 134156727894226) (lf 113262180548666)) (node (lf 160535408902178) (lf 1728595) (lf 3309867) (lf 160535408902178)) (node (lf 1360112928808026126) (lf 68725987057749) (lf 3391851) (lf 1360112928808026126))) (node (node (lf 1187857) (lf 680003) (lf 860233) (lf 95668115193886)) (node (lf 121506840682651) (lf 7315496973) (lf 860249) (lf 16912449603)) (node (lf 12282355879) (lf 7852433429) (lf 3408193) (lf 12282355879)) (node (lf 97318457409704) (lf 139103322218709) (lf 3252619) (lf 97318457409704))) (node (node (lf 5570256915) (lf 127007486189767) (lf 7315742797) (lf 13825064995)) (node (lf 88521357615247) (lf 43435743043599) (lf 3187075) (lf 15369764960)) (node (lf 90068884478223274941366282) (lf 1777753) (lf 3293515) (lf 90068884478223274941366282)) (node (lf 12148170901) (lf 6376087583) (lf 3473791) (lf 12148170901)))) (node (node (node (lf 11342585993) (lf 103916399583387) (lf 106994141352965631956762658) (lf 1491096)) (node (lf 720660063086346376) (lf 15638143177) (lf 202317387923504) (lf 12483739706)) (node (lf 88521357598865) (lf 5436465169) (lf 3359007) (lf 88521357598865)) (node (lf 12685025453) (lf 120960977617098) (lf 3490145) (lf 12685025453))) (node (node (lf 43432789794827) (lf 103916399599773) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 50031738707979) (lf 119860593524939) (lf 2007157) (lf 15369453626)) (node (lf 1482925) (lf 12470512450370236071954) (lf 3457327) (lf 1482925)) (node (lf 96768768688270) (lf 68725987057693) (lf 3342701) (lf 96768768688270))) (node (node (lf 114908697043081) (lf 1679561) (lf 1630362445917470762) (lf 113260301500446)) (node (lf 121508719730843) (lf 13758980237) (lf 1711436585663037532) (lf 15369617486)) (node (lf 11879653543) (lf 14295916693) (lf 3547567) (lf 11879653543)) (node (lf 1466419) (lf 139103322218653) (lf 3473785) (lf 1466419))) (node (node (lf 116560313385109) (lf 15503843527) (lf 8389501005) (lf 15435874339)) (node (lf 87971601793174) (lf 12322848423588720623630) (lf 3293443) (lf 138553498501216)) (node (lf 129205167055019) (lf 14564368537) (lf 3457359) (lf 129205167055019)) (node (lf 100617260679318) (lf 53332555800609) (lf 85771570872336) (lf 100617260679318))))) (node (node (node (node (lf 1368201) (lf 100617260679318) (lf 15101305049) (lf 9664225296)) (node (lf 100615985504407) (lf 5436416071) (lf 130307900154029) (lf 102266258800686)) (node (lf 2214846493) (lf 936862535504150670) (lf 3482023) (lf 16241279077)) (node (lf 4094009387) (lf 123709622395033) (lf 3359067) (lf 4094009387))) (node (node (lf 5033287691) (lf 102816283967642) (lf 133056612303075) (lf 15033630816)) (node (lf 972865490711117960) (lf 50033081294923) (lf 1666395641519816786) (lf 1491045)) (node (lf 123705863938193) (lf 123709085573325) (lf 3195173) (lf 123705863938193)) (node (lf 1433647) (lf 53332555817045) (lf 3342691) (lf 1433647))) (node (node (lf 13892722831) (lf 1135011022429913260) (lf 127558852821158) (lf 10469810204)) (node (lf 102265185861787) (lf 5436448843) (lf 139104664576213) (lf 13825065027)) (node (lf 161631296610338) (lf 1744981) (lf 3359035) (lf 161631296610338)) (node (lf 3288719377) (lf 139103322218715) (lf 3482023) (lf 3288719377))) (node (node (lf 7674638256168252850312) (lf 1876181) (lf 129758144512202) (lf 126454441230366)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 16980549821) (lf 123159932829786)) (node (lf 1400875) (lf 14564352151) (lf 3342661) (lf 1400875)) (node (lf 133602945179827) (lf 9298167940976811344028) (lf 3391869) (lf 133602945179827)))) (node (node (node (lf 1630351) (lf 33539064422427) (lf 123709622460577) (lf 15369109520)) (node (lf 12282175639) (lf 7047159881) (lf 1135037413527748780) (lf 123156980039726)) (node (lf 6509830175) (lf 1712209) (lf 3211535) (lf 128658296356966)) (node (lf 7315267629) (lf 51133398212635) (lf 3539291) (lf 7315267629))) (node (node (lf 112161729937549) (lf 8389107771) (lf 893029) (lf 15704719466)) (node (lf 50031738724379) (lf 99739700883462732043010058) (lf 134706483716307) (lf 16241836146)) (node (lf 352291) (lf 123709085573265) (lf 3162407) (lf 352291)) (node (lf 1360113478899417126) (lf 68725718605909) (lf 3457383) (lf 1360113478899417126))) (node (node (lf 13892837519) (lf 175925887369248) (lf 860263) (lf 133051376877596)) (node (lf 1286173) (lf 7315529805) (lf 7852597337) (lf 15435874371)) (node (lf 127005338443943) (lf 7852466261) (lf 3522875) (lf 127005338443943)) (node (lf 401425) (lf 139103053766861) (lf 3391859) (lf 401425))) (node (node (lf 3422740499) (lf 1468216364308684866) (lf 129207784521898) (lf 11677319203)) (node (lf 10551960966121102983182) (lf 44535523139599) (lf 2072801) (lf 128657491050586)) (node (lf 58827831894059) (lf 14497235094) (lf 3162443) (lf 58827831894059)) (node (lf 133053122248883) (lf 6510338127) (lf 3383707) (lf 133053122248883)))) (node (node (node (lf 891803995751956616) (lf 1414163272302936090) (lf 1859683) (lf 10604445726)) (node (lf 1499287) (lf 13490512009) (lf 7047094321) (lf 128654538260526)) (node (lf 88521357631641) (lf 5436465225) (lf 3375389) (lf 138554706460786)) (node (lf 12684992683) (lf 12765570287955624935450) (lf 3408225) (lf 12684992683))) (node (node (lf 43432789811215) (lf 8389107741) (lf 1941733) (lf 10469269532)) (node (lf 50029859659787) (lf 129206509478091) (lf 134156727894194) (lf 119859250413626)) (node (lf 1417385) (lf 63228026200147) (lf 3359023) (lf 1417385)) (node (lf 97318524510351) (lf 53332555767837) (lf 3457387) (lf 97318524510351))) (node (node (lf 82209907429036952849072136) (lf 811075) (lf 128108407095464) (lf 12215107614)) (node (lf 86322065875085) (lf 14027432139) (lf 206715971502168) (lf 119860592590926)) (node (lf 127005875364007) (lf 14564368595) (lf 3473729) (lf 127005875364007)) (node (lf 97318457409680) (lf 123709890928797) (lf 3375481) (lf 97318457409680))) (node (node (lf 5570453523) (lf 13893181639) (lf 7315742765) (lf 14630469667)) (node (lf 88521357582479) (lf 52232104534031) (lf 3195139) (lf 126458870415456)) (node (lf 102816082665643) (lf 6510288981) (lf 3342667) (lf 102816082665643)) (node (lf 16443154611) (lf 6375989279) (lf 3506559) (lf 16443154611)))) (node (node (node (lf 13490069641) (lf 102816351084699) (lf 106994141370980030466244642) (lf 12483493946)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 202317119488048) (lf 1491011)) (node (lf 123705863954585) (lf 6510223437) (lf 3408159) (lf 123705863954585)) (node (lf 11879686285) (lf 120960977617050) (lf 3514795) (lf 11879686285))) (node (node (lf 43433863667727) (lf 139100906021037) (lf 1612345848116297766) (lf 10469531676)) (node (lf 102815008792731) (lf 128656686547147) (lf 8389566579) (lf 126456320278586)) (node (lf 1876141) (lf 14698586323) (lf 3506479) (lf 1876141)) (node (lf 96768768655502) (lf 105180088500219139439820828) (lf 3285391) (lf 96768768655502))) (node (node (lf 6493974569610265067656) (lf 1745097) (lf 1630362445917274154) (lf 119857371365406)) (node (lf 121506572181645) (lf 14832771277) (lf 1711436585663037500) (lf 126457662455886)) (node (lf 15637749927) (lf 14832836821) (lf 3178821) (lf 15637749927)) (node (lf 63225878437907) (lf 139103053717661) (lf 3506553) (lf 63225878437907))) (node (node (lf 116560313417877) (lf 1695943) (lf 8389500973) (lf 15704342563)) (node (lf 87971601793166) (lf 12322848423588720590862) (lf 3326211) (lf 15435874405)) (node (lf 102266259734699) (lf 15101272265) (lf 3490127) (lf 102266259734699)) (node (lf 12282380454) (lf 12986944728738600517712) (lf 86871082516496) (lf 12282380454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120238cc34306d5 0x724300471b885e 0xfbc17d471d839e 0x95c21e471f8632) (w 0x12c41b7472184a2 0x4cc21f47238402 0xa641344725825a 0x1ca604683708e4f)) (q (w 0x6c2395c71d093d 0x17bc2d4472d806a 0x14762f7851c8b53 0x154a397c44f0ded) (w 0x2e407647318bde 0x1cd619483088e67 0x88a2adc50b0ab5 0x176c2e147378152))) (q (q (w 0x1ce624f85c38bb2 0xe2239dc0b90d71 0x1084222473d8532 0x1d0600583708e7f) (w 0xe0c13447438616 0x1d1e2f785368e8b 0x16662ec85db0b31 0x176608783f10809)) (q (w 0x16523a4c44f09ad 0x17dc276474b8a3a 0x14843a6c5090bef 0x13b23a8c0f10e9f) (w 0x175c3a9c50d0bda 0x1d5e2f785948eab 0x17b23a5c74b0bb1 0x1d6627685950bde)))) (q (q (q (w 0x16a42eb475b880a 0x1d762278749087a 0x17fa3afc5ef0a8d 0x164c29547618646) (w 0x1d8e12d81350aca 0x3b23b2c5070b5d 0x1cc429b474b8e96 0x1d9e15d839c8a6f)) (q (w 0xe723b4c15f08ad 0xb5c393476b8686 0x17023b7c30b0edb 0x127c3b8c5ed0bde) (w 0x9a23b9c44f09da 0x148a194c329065a 0x17542dd45238a16 0x1dd624085290b77))) (q (q (w 0x96c24085bb0ac5 0x16ee0be81c08903 0x8123bbc1eb0401 0x7ac110477982aa) (w 0x1df604082008ef7 0xc323bfc0b901dd 0x54c0ff476f8ede 0x1cae227872a8f03)) (q (w 0x1e0e1f683f10cbd 0x1e0c37383f50cc1 0x1e160b781b08f07 0x1e1e087810b0c19) (w 0x10143c4c4d5093d 0x11223c5c5950b82 0x17842a1478d82b2 0x78e09a81e30a4a))))) (q (q (q (q (w 0x12d22a1c0950205 0x1e3e1a0836f06c2 0x1e46148829906e1 0x154a39bc2290e6d) (w 0x17542b147938ebe 0xefe1df825b0b22 0x18ca3cac157088d 0x22407e479789de)) (q (w 0x1e6e04481008f33 0x15643cec59f0b39 0x15f62e3857c8ab3 0x14fc2bfc59f0afd) (w 0x179c2f485548a7f 0x161a3d0c24f0f3f 0x1e962ca87a38bde 0x15222a6c5090a99))) (q (q (w 0x15342c647a78bd2 0x1ea608b87988a9b 0xc123d5c32b04d1 0xf143d547ad84fa) (w 0x1ebe2f984ec8f57 0xf561ec83d504d1 0xf661e782b50741 0x14f23a2c37d0e89)) (q (w 0xc9c13447b18a0e 0x1bd41f686ea8f67 0x1ede0ee82148f6b 0x14f43dcc5c70be9) (w 0x142c2a0453d89da 0x1eee0ab82068a83 0x179a3dec3cf04d1 0x142429047bf8bd2)))) (q (q (q (w 0x14342a382148a13 0x96a290c24f0aa6 0x1c340a145478abe 0x4d4280852c8f83) (w 0x10cc21c84b68a03 0x1f0e3ac84028a5b 0x11aa2acc559049d 0x1dd409a47c582fa)) (q (w 0x1f1e21084688eeb 0x16542bcc5ef0af1 0x1f2e2f485888f93 0x19523e6c27d0615) (w 0x7023e7c68b07ee 0x8b432847d182ae 0x1cc42f647d3845e 0x8dc398c4ed049e))) (q (q (w 0x18e411b869a8fab 0x1f6622784408faf 0x1bd23edc4190df1 0x3823eec66507e2) (w 0x10e425a47df87a2 0x141c2e247e18866 0x16ca3f2c49f0fc7 0x1f9e2eb85b38bde)) (q (w 0x17322e8c5db0ba1 0x9fc18545cd8bde 0x1fae13f80168fd3 0xc2a2e6c5cd0b81) (w 0xfcc37347ed861e 0x178427947ef8db2 0x4d400085250fe3 0x314021860a8fe7)))))) (q (q (q (q (q (w 0x173e2f485ce8feb 0x19b23fbc16f0369 0x14dc12747f9897e 0x7740fe45378362) (w 0x13cc00041fd828a 0x12fc25544f389ea 0x6060ca818089eb 0x1b8a3c9c793042d)) (q (w 0x1a823fdc6fb07de 0x1b5a3fec6a507de 0x1fbe3f783ed07de 0x153a1b6c26b06d9) (w 0x10cc212450b8a16 0x1ffe0278100884b 0x155a400c2bb0619 0xfc432e45078a0e))) (q (q (w 0xfdc330480387de 0x702401c8030db2 0x5f40de480582ce 0x141e28385c4900f) (w 0x171630b83f10c4d 0x202635283f10cad 0xe741e5c3cb0f79 0x16de2e385b68f7b)) (q (w 0x6740de454b8a96 0x5740de480b832e 0x117c2a58216901b 0x203e2f485b48a97) (w 0x1ff2408c50b0425 0xfbc36f4813809e 0x17842c148158dee 0x15ba40bc55f0b07)))) (q (q (q (w 0xabc2af856f8bc2 0x12fc372481984b6 0x1eae1e187aa9037 0xdc240ec47309c5) (w 0x20861bf881f84e6 0x110a411c00d0615 0x16d42d6846105e6 0x14e429d85030a0a)) (q (w 0xbce20c816f036a 0x1272281c4110201 0x176c2d6450588e6 0x14ee20880fc8a73) (w 0xe822dac27d0619 0xf141344825878a 0x20a61e2839c904f 0x44415c01506e5))) (q (q (w 0x20be1af8268905b 0x20c60068015060d 0xe7a419c01506e1 0xdec1b8483585b2) (w 0xdec1bf8268906f 0x20ee13f83729073 0x75a1e1c3c3104d 0xdaa0ebc1d9026e)) (q (w 0x16dc22f41d98606 0x1ece19587b2904f 0x138a41ec0530619 0x157a286c50d0bca) (w 0x157e12d80010fe2 0x1fc635183f30d41 0x20fe31183f30c49 0x89a420c1eb040d))))) (q (q (q (q (w 0x10cc211484383d6 0x1b841f786f88847 0x1a2c1f7868e908b 0x15662ac8400908f) (w 0xf9e1f3826307d1 0x17221f4c3230809 0xae41d045c98b3e 0x1d143944849879e)) (q (w 0xd8e1b184b49097 0x180a426c2bb0609 0x64c3b1484f806a 0x1384271835505aa) (w 0x145c2f280d101a6 0xb5641a83a28327 0x10021aac5e90a3d 0x1f2c2f845178eb2))) (q (q (w 0x21462768393106b 0x157a429c3ed0756 0x64a153c2a70556 0x64e0838237015a) (w 0x132a155c2bf0739 0x12b2258c1f70962 0x161a108c4610422 0x157e1c9850d8a1a)) (q (w 0x16222c3c47308b5 0xe14134435586aa 0x2b41cb4385870e 0x2ac07643878552) (w 0x9a419f82bc8b13 0x1a4001806490ab 0x216613e837290af 0x70242dc3ab072d)))) (q (q (q (w 0x120c233480d901a 0x12408e810090bb 0x17262e4859c8093 0x4d242fc2b50e69) (w 0x8d43b148618a56 0x1374271834f10c7 0x7ac25b434f8bca 0x1144190849890cb)) (q (w 0x126044804888a3 0x12e2433c3430d19 0x1f2417d486983ba 0x12f443447c9880a) (w 0x21b618c849890d7 0x1012437c3150809 0x17b42f785950632 0x1d3c399487189da))) (q (q (w 0x165e2cb840090e7 0x145a43ac5f109d9 0x5441024877877a 0x21ee1d5851690f3) (w 0x17c243ec5c90931 0x13b42f3c5e70bd2 0x96a43fc4dd0be3 0x28430d45678ace)) (q (w 0x220e2f284de9103 0x16ba3a6c74d0b19 0x113c21e84ed0f72 0x1ee6047861a8b5f) (w 0x13b23cfc79f09c5 0x16bc34a45f58bea 0x2216277869a8b5f 0x1d5e2f6875707fd))))))) (q (q (q (q (q (q (w 0x13b410c850b0bf1 0x1d242e184988433 0xdac009836e910f 0x22241be861a9113) (w 0xc2400783049117 0x9fc005830c911b 0x179c26f488f9076 0xd7c44445e789da)) (q (w 0x12642e483fe9123 0x225611086869127 0x17041ff8451069d 0x13b42f685ef0b2a) (w 0x1a54348866f0d12 0x8121a7c68b0632 0x802009c0150026 0x17a443a4897812e))) (q (q (w 0x195408c80e29133 0xecc05480b90c72 0x126c27182150e3a 0x15742e085e50a9e) (w 0x13b42f685f90bde 0x7ac3438247045e 0x774227868503ce 0xfcc34d869505d2)) (q (w 0xb84243888d0d16 0x9a416d848305ca 0xba6238888b0d26 0x1a122a7c7550e91) (w 0x1a32174c2e9112e 0xb9416d82e9073a 0xba6349888b04d2 0x12d425d81f70999)))) (q (q (q (w 0xba444dc4210abb 0x1a4c44582690906 0x11c4446834e85d3 0x1e963d28402869f) (w 0x227605c810f072a 0x2256114822f1129 0xb8434d83ab069d 0xd3e1f682c50906)) (q (w 0xd3c241c34104d1 0xd3e34782e90d26 0x1a4c1a782db0905 0xd3e174886705d2) (w 0x4023b8c77109d9 0xe0430d48678086 0x2286094861a913f 0x170424d88a38e3a))) (q (q (w 0x229e4198206914b 0x13b42f685ef1149 0x1a2c1f9889f082a 0x113c1a1868d111a) (w 0xb6c17282e10d2a 0x120c1a782e908e2 0x10f2174c2e90d26 0x158c12d434f889e)) (q (w 0x2296140844a8ac7 0x1da622287690895 0x85c2a4c8990a91 0x22a614187689133) (w 0xba634982e90842 0x223a455c1150c01 0x6c030488f856e 0x20a615c8828915b))))) (q (q (q (q (w 0xe5a457c4170879 0x23c1c448b18172 0x9a2459c36b06e6 0x96a447c693111e) (w 0x164c13685658aca 0x4d420b852b087a 0x1d2425e84c3096a 0x16742cf85df0b62)) (q (w 0x113c44983ff08fe 0xae41ce452b8632 0xe941d5868d0b3b 0x211c44483750a56) (w 0x1a24347888f0d16 0xb1434a86910cde 0x12d2295c69304d2 0x1d2421e84bd082e))) (q (q (w 0x17bc2ed85d70b5a 0x16b622785ed0be6 0x14ae295889f1111 0xfb434a85ad09d9) (w 0x1d4c2ca85d88b5b 0x9ac1b980890caa 0xc641ba83890b5a 0xfb4447868b1112)) (q (w 0x14ac34d84ef0d1e 0x176e15c87bc8b5b 0x1a6c2ed85ad0d19 0x14ae34982690a56) (w 0x135a2d6c18f0901 0x1d5c27645998b32 0x177e04988668bb7 0x43c08a86550c02)))) (q (q (q (w 0x205c12d45ed820a 0x16362cf858c8bdf 0x22222f9c54f0d29 0xaf4233475786f6) (w 0x15262a48214902f 0x14aa447c7450c35 0x1ee4342452b9116 0x224e05483949117)) (q (w 0x20d627688350729 0x65e10d819702fd 0x22a245ac27d06d5 0x14ac454c4210d26) (w 0x22de0a2843e8a57 0xbfa45cc03701dd 0x10e426548bb84d6 0x133621c84cc8997))) (q (q (w 0x115a246c4370919 0x10dc2474457886a 0x122621b8488891f 0x12c2245c4370915) (w 0x4bc0ba44b18872 0x131621884c482eb 0xaca138c25104e1 0x94c15842b384a6)) (q (w 0xabe12982ae8563 0x51a0f0c13103c1 0x95419d4147825a 0xcf612a833c8677) (w 0x5220b9c12f02e5 0x9441374149825a 0x1076099841c84df 0x107a20dc1330835)))))) (q (q (q (q (q (w 0x204c404441f8266 0x1cce1fa87329027 0x216a43cc08b10f1 0x4c40f1485b87da) (w 0xa9e12982a683c7 0x21ea3e4c3ef0f91 0xfc43a5487b87da 0x13f627e80008e97)) (q (w 0x227fc4ff0001 0x13e400044f789ee 0x627d800089f3 0x4d227dc5250269) (w 0x14a409a45258a4e 0x96e2b0825a826b 0x1462276c5f909d9 0x171c28945198bd2))) (q (q (w 0x146e2cf851a8a27 0x15a2293c5e10b45 0x178429745298bc2 0x15862f185708a5f) (w 0x149227bc5e309ed 0x178c12d45258bc6 0x13e62ea84f884b7 0x158a09ac5d50269)) (q (w 0x16fc00045638baa 0x15a62c9856c8003 0x13f22b6c5930ae9 0x164c2b244fd8b26) (w 0x13fe2a884fe8acb 0x106a20ec2570839 0x95c20f441b84ae 0x1076215841c883f)))) (q (q (q (w 0x107a20dc42b0835 0x10cc213441f8856 0x12c61ad84b0884f 0x120e29586930905) (w 0xc9c15b804f0611 0xfcc1fa868b0caa 0xc3c198872a8aa3 0x3940fa807c8ae3)) (q (w 0xecc0548639024a 0xe4c1cc8197082a 0x11a415282dd05b2 0x98c19a84b308ce) (w 0x222c1b840e58aa2 0x105c2d7826b032f 0x21d43e580e5096e 0x15442fa87e30ae2))) (q (q (w 0x9ac18240e58d2a 0x39644f80e483eb 0x39444587230d09 0xba4277869b113e) (w 0xd0c34684830a56 0x56c0f640e58a56 0x39645480e485d3 0x1efc24d824909bd)) (q (w 0x120e2fa88750fc6 0x9a4211888b0f1d 0x1d8a295c0e50d26 0x1d4c2a945518516) (w 0x164e3b8849c8aeb 0x8022cfc5070939 0x51410245a386ce 0x1104342888b0b7f))))) (q (q (q (q (w 0x7342808567050e 0x1d9426184990936 0x1d4c2fa84830b82 0x113c33786890d22) (w 0xc9c02787e88883 0xfcc1fa868b0caa 0x13bc34d84730882 0x39434b86950d1a)) (q (w 0x1572220c52b058a 0x98c22084ef0686 0x39421186930a56 0xd8e1ac83628883) (w 0xd6e25b835b0975 0x17d2295c0ef0ca9 0x171e34b85870b6e 0xdec2eac88b06dd))) (q (q (w 0x178634982690682 0xc3c197871d0939 0x17a611a85008bc7 0x17e638e87d7049d) (w 0x105c17d826b0ed1 0x1a4c2fb85c70afe 0x1e3e1d983868e47 0x116c13584170ed1)) (q (w 0x17042bc85b305f6 0xc3c198871d093a 0xc9c02787cc9153 0x16cc20b845a917b) (w 0x138c19a85e50aba 0xe941ed87d70abe 0x22fe26c82630d26 0x1f5c1d9850d070d)))) (q (q (q (w 0x186a286c4d90c72 0x1c7412748c1824a 0x19542f581210ab6 0x1f5c28683b309c6) (w 0x105408288c10c72 0xaa423988a9117e 0x1a5c2f084410d26 0x1eb2286c4d901ca)) (q (w 0x21622f5c32705b2 0x1e8c1ca888b066a 0xecc05684e30bca 0x230426c86390fae) (w 0x1e7c12748a98caa 0x1c7431c87d70766 0x41445481210236 0xc9c23985eb082a))) (q (q (w 0x1784220850d0d16 0x143626c80e50d2e 0x14322cfc59f049d 0xcd425c450d913e) (w 0x143628688848bd7 0x171a2c9c4730b25 0xe742ae82a5082e 0x1a4c277869b0686)) (q (w 0x1a341e2826301ca 0x1952072c5e10a1a 0xfcc1fa868b117a 0xa0c1b9450d8d1a) (w 0xad43e780930f3f 0x14341e28343073a 0x39622085e101ca 0x11062fb850901d9)))))))) (q (q (q (q (q (q (q (w 0xe5c286c339054d 0x22422f0c3f3072a 0x1a4c134888586b2 0x11cc154855e9123) (w 0x16c62c685b08abf 0xecc11b87a109c1 0x3b432a47a1897e 0x22f62f884e09153)) (q (w 0x123c0cd889509bd 0x77420b881708e2 0x1a6c1c584ab094e 0x225419a85d4912b) (w 0x1d4c43a85e50b9e 0x1a64277869b097e 0x4443d045d581ca 0x22fe0cd848e912b))) (q (q (w 0x231623388c388de 0xdac45a8303084a 0xd7444588808607 0x9a420a85d50606) (w 0x39427788910d26 0x41445187a08607 0x175446086388bab 0x13bc34d83030f43)) (q (w 0xdc2181c0e50d32 0xaa439148818102 0x178c34a868b0e47 0x1d4c24185c1089e) (w 0x12fc4488415061e 0x1a6c23980e50d32 0x1e84181869709de 0x39434c84ef0d36)))) (q (q (q (w 0x178e0ee877c8607 0x1a4c134837b0605 0x1d243f385868607 0x22223bec4bf0832) (w 0x1a4c13487a1867e 0x22461cd888c8fcf 0x179e34b84730bcd 0xdec18187e70d19)) (q (w 0x1e6a181c69304d2 0x24c08047e7823e 0x18e2463c04f1147 0x1a6c463811b0baa) (w 0xfd4345865509de 0x1a643d0868d07e6 0x9a4072830306f6 0x11f43b143038d26))) (q (q (w 0x1dc424c45d588fe 0x231e23984988ee3 0xdba464c2bb1189 0x1f407348cb866a) (w 0x233e0078372919b 0x1562468c6930285 0x17bc19e45598226 0x234e15483928bdf)) (q (w 0x176a428c2a910a1 0x2241b745db8632 0xf7c1f0826891ab 0x236619a839291af) (w 0x96c17d856b04e1 0x137246dc37907f6 0x17b420148dd88e6 0x1012470c31911bf))))) (q (q (q (q (w 0x73443048e38bda 0xde41fe85650f16 0x23841d483a711c6 0x17dc3ce87530632) (w 0x238634886890cde 0x12a2472c34506d5 0x1d6446f48e7882e 0xcf62c2833c91bf)) (q (w 0xbea2c2c08906e1 0xa0c39448e984e2 0x23b62f6851691d7 0x119a477c08901f5) (w 0x1e7447148f18842 0x12d2471c3190bee 0xd861b088f38682 0x135a479c4c711e5))) (q (q (w 0x23c1b844c5898a 0x79c26484b691eb 0x222c0a9820491ef 0x23e6122824311a2) (w 0xbea47dc4af1165 0xafa47ec2cd0592 0x77447348ff85b6 0x158c2c883c091cf)) (q (w 0x129c03b833a8783 0x9c15940778952 0x182159c2ff05f6 0x25c3cf433b85ba) (w 0x186c47586948b23 0x9ac394479f86ea 0xfec3cf84190566 0x1a2434885630ae6)))) (q (q (q (w 0xdd430d837906ee 0x17442bf80770772 0x151c2c187af0bee 0x1a2434883b9097e) (w 0xaca394c37706f2 0x158c2b5857304e2 0xfec1bb837904b6 0x158e135884a84e3)) (q (w 0x116413882c511fa 0x186c34486910d26 0x20404488a884e3 0x22a614183708f3f) (w 0xa941d080a90f3e 0xe94344869111b6 0x186c1fe837706ea 0x17dc2bf84ed0a46))) (q (q (w 0x61443043fd8d2a 0x1274474845f0ad2 0x1a5c1fe82d30592 0xde4337869104e2) (w 0x15fc43a880f07f6 0x238c2fa87e30bee 0x16b2138c8e10d1a 0x113c24c849f05a6)) (q (w 0x1a24348845907fb 0x23ae135837091b7 0xb2616982c908b5 0x133c24c847710c1) (w 0x15942a3858300ee 0x236c34b84190592 0x174440787e304e2 0x1ca43d788750bea)))))) (q (q (q (q (q (w 0x238433786890d22 0x238c1fd837706f2 0x9c61a1888880ef 0xdd413880770d31) (w 0x1de470868d11c6 0x237a2c1c27906d5 0x237203bc31900ee 0xa542234729897e)) (q (w 0x30c11148dd8896 0x1566116855891bf 0x108447882d9102d 0x8940f981ee91c3) (w 0x9ec1b848e3844e 0x240e13d82689203 0xe7c25c80a90f6d 0x241e1178730920b))) (q (q (w 0x138246cc2a511b1 0xecc0c9490989a6 0x18e408885f88327 0x17522fcc8a10c02) (w 0x138c27088a18986 0x24360bd848e9217 0x10522fcc8c10bf1 0x119a487c29d0536)) (q (w 0x1262486c46f121a 0x1052189c31308fa 0x105c1c0846705c2 0x20a419a84a70c36) (w 0x1ebc2e884bf0572 0x111420b84a69223 0x1cac1b58695066a 0x105418783330522)))) (q (q (q (w 0x24441818839121e 0x156c2e887e30bf2 0x1a4c27687af0bea 0x1a6425f80770d1e) (w 0xa94474472b8d36 0x218406185690742 0x113c22a830f0d0e 0x105411787d7046a)) (q (w 0x11cc2fc84df0906 0x156c3df857f113e 0x1a5c27688750bee 0x1a3c33786910e56) (w 0x1a6c34c84bf00ee 0xf243eb88bc8ad3 0x1dc3478569074a 0x15a634d8699097e))) (q (q (w 0xcdc1c8838d0bc1 0x105c17d8455094e 0x1c74233826b093e 0xcc417082d711ca) (w 0x1a64337869104c6 0x23921c6c30f0d1a 0x1a5a2f0c25f0522 0x15c41c686950e46)) (q (w 0x105418785e10606 0x1f2c2bf87e30bf2 0x17d444f855b0ba2 0x13b43d788750bee) (w 0x1a6425f80770d1e 0xe362b4868d0d36 0x15c612f827911c9 0xc0c2b88425102d))))) (q (q (q (q (w 0x1a5c3eb847107b6 0x1efc39484e109ba 0xe341d28875113e 0xbb434c84bf0ad2) (w 0xe3603b868f0d36 0x15a620a85750bf1 0x3941bf888b1201 0xe3603b868f071a)) (q (w 0x129a2bac0811195 0x7ac0ff45e18836 0x1a1e1bf80e48bf3 0x1dc34784ef0719) (w 0xf441e6826880ef 0x3fc00580fc871b 0x11bc17288be81ff 0x14cc0ba43cd88ce))) (q (q (w 0x24c4544533826a 0x9ec04983708e47 0x222e18c87c28e57 0x77c25548bf874a) (w 0x244618c8402921f 0x1db2489c3750809 0x121c0bf491586ae 0x22a248bc46708de)) (q (w 0xb7c3934919812e 0x43c3e1472786be 0x2476117824e9237 0x88242ec2b910b9) (w 0x1744253491f83de 0x113422249218f5e 0x249619a88d49247 0x249e12f82630605)))) (q (q (q (w 0x90e121824511a1 0x3f2286c3370a19 0xb7c13448d18152 0x24ae18c88c69253) (w 0x7d244bc1eb112d 0x9f422241f5854a 0xae0158818925b 0x14aa40cc3570ecd)) (q (w 0x23b2295c033009e 0x5fa476c68f06ea 0x9fc3a1492f8336 0x1654201830f0e87) (w 0x1dc34585ed0ea6 0x14aa2f6c8ed0d1e 0xe341d0452b8152 0x97c13988e491db))) (q (q (w 0x20661af881891cb 0x65a498c4b109d5 0x14ac1d0419786ea 0xaec44649338576) (w 0x1d9c44883a0926b 0x9f441148918576 0x24de25f84e09047 0x96e12d856b04dd)) (q (w 0x11dc24d818508b9 0xc7c260856510c2 0x1a442f9844f0642 0x170420c866f0d12) (w 0x1a5443a880f0ea6 0x15ae12f83e484df 0x40a2f9c1cd0a01 0xb644174939809e))))))) (q (q (q (q (q (q (w 0xa6c14e87429277 0x1a4c210873f0ed2 0x1ee442c493d84fa 0x1cd615b87348f73) (w 0xc1249fc3650609 0x12bc4964941856e 0xb043d64943916a 0x7862a281e0928b)) (q (w 0x12da2a2c5650ba5 0x1724202494783ba 0x208c18784991293 0x9f4496844b089a) (w 0x1174228802a9297 0x17d42e3880f0fc6 0x1a24348841910ea 0xae34b847300ee))) (q (q (w 0x168418685231265 0xaec187840504fe 0xeac34683a51122 0x1dc345868f0bda) (w 0x11cc4a5869488a3 0x114434b84270056 0xee41da80770d16 0x1a6434785ed0756)) (q (w 0x109448b88c888a3 0x9fc186800b1152 0x171e15d83a10186 0x9f41b880110895) (w 0x171c213802b0d2a 0xed41d2845106ea 0x1a341de86390772 0x1a3c2f6869b0756)))) (q (q (q (w 0xae34c80770d16 0x1d2a0b8c17108c1 0x20ec00580810fda 0x2a4060865504fe) (w 0x9c41a18375073e 0x1a2c1de8639074a 0xeac346802b00ee 0xae34785ed0d36)) (q (w 0x1c721dec15b1149 0xd5c1a2432d865a 0x171e02387e888a3 0x10141f4830f0c02) (w 0x1a2c34787530b2a 0x9f40cb460180ee 0xfec1bc83fc8e97 0x1d2c34a87530b82))) (q (q (w 0x1364344869108b2 0x17b4347868d074e 0x1da23a5c0770d16 0xdd4349827d0ae2) (w 0x1a5420c85ae8fd3 0x1fb4144825a8fdb 0xe9c1d486890d22 0x1fa403b868f0bda)) (q (w 0x18043a58697084e 0x1a6401580770d16 0xa743b446018d1a 0x1664202474b888a) (w 0x165448988a88b33 0xc34499851d0016 0x1a3c44882bb061e 0x1a2c13e85ed074a))))) (q (q (q (q (w 0x14ac18647e980ee 0xcfc13482b507b2 0x14ae13e8693105a 0xdd43f6c01106e1) (w 0x14ac28e8595080a 0x112c411830f0536 0x9f43f48427125a 0x1a2c01586010d1e)) (q (w 0x11c443e452b80ee 0xaec1878467080a 0x9bc3ad47e99122 0x1a2c22787e90d2e) (w 0x17b41d2868f00ee 0x14ac34a84250c02 0x148c3cf426f8d32 0x9a42e580a90f22))) (q (q (w 0xaec42e88db0742 0x13641d286931122 0x65a3c8c0770d16 0x1a5c20c85af04d6) (w 0xde43d0861b0f22 0x1a5401586010d32 0xfec1ba852b084a 0x17b4137834d0d1e)) (q (w 0xb8416d87ac84df 0x12cc3c0824309d6 0x97413187691166 0x1272121c27d0d26) (w 0xd042388269065a 0x1f8c47c87b909d6 0x251418784050b36 0x18e41d286930486)))) (q (q (q (w 0x1a3c2f6868d075a 0x1dc345826f127a 0x23ec3b442438056 0xa6414d8942865b) (w 0x131c196825d128a 0x24f413e86930486 0x1dc345802b04de 0x1a2c13e81970d0a)) (q (w 0x1d54262419780ee 0x101419085650ba6 0x136434486910eb2 0xe9c1d4826f0942) (w 0x113c34785ed0d1a 0xae01581970d2a 0x159c3a985f30f15 0xe9c1d483fb06f2))) (q (q (w 0x1a24348868d0056 0xae2f6868f0cde 0xd0c1ce82b5111d 0x17b41d2869304e2) (w 0x1dc345802b04de 0x65e2e4849e8057 0x1612121c32307d2 0x113c24f426f8e8a)) (q (w 0x186c0248654865b 0x1a2c347802b021e 0x1a3c01588ab00ee 0x131e34386988057) (w 0xc0a295c89f0055 0x14ac20a83db11ca 0x1a2c49387b30942 0x1616015869300ee)))))) (q (q (q (q (q (w 0x1a643a186870055 0x1a2c49387b30b0a 0x2304015869300ee 0x14ac20a45858056) (w 0x1a2c49387b31182 0xf24015869300ee 0x22f2295c02b0b0a 0x1f5c31c868d0766)) (q (w 0x161634d84bf0a56 0xf3418182750849 0x224415d83c5060a 0x1f5c25f85850bce) (w 0xac49387b30942 0x1a6c34980770d16 0xac26385858a56 0x1ecc1f58568898f))) (q (q (w 0x1a4c03b868b124e 0x161434c80e504ba 0x14ae263852b0056 0x14ac2b4c2730e31) (w 0x39403b868b098e 0x13bc01585850d32 0xdfc1ea402b8056 0x131e0ef84f280ef)) (q (w 0x14ae14e816308ad 0xe52017c2dd005d 0xd7403f4585815e 0x16be210876880ff) (w 0x1aaa2e4c0930205 0x9fc1b845d3865a 0x1ac4120863a8bcf 0xe522f6c3ab075a)))) (q (q (q (w 0xd443b14601924a 0x34c068818d05a2 0x1874021879a81a7 0x45408786030cae) (w 0x11ac356418d820a 0xdc2168c47108e6 0x40400783518702 0x5f4356461b810a)) (q (w 0x3d430d861c8cdf 0x3c29d83708c37 0x1d6a29dc61b0016 0xdd40c6c31b031a) (w 0x3c1b886a10c06 0x204c005804f0086 0x1f9229dc53b0d4a 0x1014355859b089e))) (q (q (w 0x22241b983750506 0x5643f185d28c37 0x26c20280170b36 0x26e082837506ca) (w 0x76c09c807f0145 0x240e081bf032a 0x186c04d8371002a 0x1fe29d8101020a)) (q (w 0xdd42bc88bb06e1 0x1a1401c818d0f16 0x1a9409581cf00fe 0x14ec080810509de) (w 0x187203fc4f100aa 0x14ec080807f023e 0x1fc08b861c80ff 0x1ac203fc53b0202))))) (q (q (q (q (w 0xecc352809b89de 0x47430e412b875a 0x180c29d80930202 0x9fc1cd830c831b) (w 0xd5c3b741db9076 0x174e41d827f06e2 0x1a14239866f05a1 0x19be18c86a08c37)) (q (w 0x14ec35485d30ff9 0x174c350468787f2 0x1a82345c6a90636 0x14ec35485d300fe) (w 0x63429d868b031a 0x14ec45180f30d0e 0x1a1e22a85d480ff 0x1272345c0930ba5))) (q (q (w 0x222418e839b05a2 0x4042e984110d42 0x1ac429d86a90126 0x59c0c681cf09de) (w 0x155c3af87e3042e 0x18ec116891d0aa6 0x2a406280c10d3a 0x6340e784ef0d62)) (q (w 0x12e2346c07f0d4a 0xcd425e82d1043e 0xe5427084e3054a 0x1abc3d187bf072e) (w 0x93c44a85530aaa 0x8dc09581cf0152 0x13bc35880cf0196 0x1a8c03f86a5031a)))) (q (q (q (w 0x46c451412b8d1a 0x1a9429d812b0c76 0x1a2c3f8407f80fe 0x14ec354868d00fe) (w 0x404042861c80ff 0x172429d807f020a 0x141c282407f8a76 0x2cc05b84fc8257)) (q (w 0xf6c1eb8268831b 0x141e0e2886085a3 0x7ce11281f3044d 0x6fa29dc0c30449) (w 0x5f41124555808a 0x1a3621083608d17 0x6060df81810381 0xb02347c07f0cad))) (q (q (w 0xb6c15e469185ae 0x131234ac46f08d2 0x1aa40a144c58a8a 0x1a5e00480608a8b) (w 0x1a6e47884211185 0xdc23aac4cf09b9 0x6e23acc101001e 0xfd4077414f829e)) (q (w 0x814404475f815a 0x200c13f830d001a 0x1e4604b88088f03 0xe7a3cdc3cb073d) (w 0xdca3cfc26906be 0x12623c8c27f0f22 0x2c3c045cd8b9a 0x15ca3c0c803061a))))))))) (q (q (q (q (q (q (q (q (w 0x9fc3c04135826a 0x212c2e245739006 0x15cc15a826904e6 0x15ce40187dd067e) (w 0x11722e2c7911005 0x16dc24d843f0352 0x17123c0c7e30eca 0x1e7a2b9c7830ae6)) (q (w 0x1342b945c585aa 0x1e463c9824e8f07 0x7040e18167045a 0x1ff23c9c105037e) (w 0x24c080879302aa 0x31406086b90c8a 0x15cc3c187ef0152 0x1e7e2b987830b92))) (q (q (w 0x17262b987830b91 0x174c3dcc0930ae5 0x1e0e3cf87830dea 0x15ca3cfc45106e1) (w 0xd6449447d79146 0xa443eec3a30742 0x12d40fb81ec8523 0x1a4418547e58976)) (q (w 0xc2c48a83708d23 0x9fc41d883d0fd3 0x11ee23d84de8fe3 0x200e2b9804d0fad) (w 0xd0c25a81f70975 0x20260c387f283ef 0xd0c0fb81ed0975 0x73c095891c8977)))) (q (q (q (w 0x19040aa87928257 0x31406080f50d6a 0x1e0c1f785730152 0x3d63fe88030fde) (w 0x1ff407a804d0a85 0x55c10240f58ae6 0x20ec1cd883c8f27 0x3d42e487b904fe)) (q (w 0x24c3f845c98ae6 0x3d42e486eb00a6 0x14e2b9878307da 0x3d61168111049d) (w 0x9fc41d835706e1 0x11bc49784668b93 0x34102807e8f07 0x15ca07cc57301f2))) (q (q (w 0x3e600580f901fa 0xa4618682910611 0x1f5a3f8c27904d1 0x1ed42e940f981f2) (w 0x1ed607c857301e6 0x1ed23ebc419094d 0x3e42b980f303b6 0x76e128825a81e7)) (q (w 0x6ba12dc5cf0955 0x1ee408144ab8a82 0x1c02079c0f30ae6 0x1ed62198435125a) (w 0x9f42da87e910b1 0xd5c1b2876e8f73 0x95c21587f28fd3 0x118440785aa8857))))) (q (q (q (q (w 0x106417c82f70886 0x20b41a187fb05e6 0x14c42387ef028a 0x1094029878285e7) (w 0x8140ad882d0686 0x5bc17942f78fde 0x20541cd82f7108a 0x1ff4102815b105a)) (q (w 0x14c42386b90db2 0x1fbc2b98103018a 0x7243c842f381e6 0x414422816f045a) (w 0x1e0c029884701f2 0x20b41a1842500a6 0xfbc35a820502b6 0x814416839b0fde))) (q (q (w 0xfbc32080c50152 0x1fbc08180c105e6 0x3cc3fe857301e6 0x123a029c5730126) (w 0x3410240f38346 0x3410287fc8347 0x14c07c857301ee 0x34007844a81ef)) (q (w 0x14c02780f681f3 0x24410240538ae6 0x11a416d846e81ef 0xe401f85fe85b7) (w 0x197401a860885e7 0xc7424f42f385e6 0xbe601f875085ef 0x12d2221c2b91049)))) (q (q (q (w 0x2ac32044b58686 0xbf22b9c6b50cba 0x3cc11245ab8632 0x13b2079c2db08d2) (w 0x13f429a47919022 0x134080417382e6 0x6f400681b88fdf 0x1ff61ac83448ff7)) (q (w 0x112a401c6650285 0x47443348118842 0x204e11f891e823b 0x11a2010c021013d) (w 0x89240ac179090a 0x402405c1771016 0x169c20e411f823e 0xaa417d48238a02))) (q (q (w 0x20b400a879e904b 0x81c10f81c0907b 0xe8c16a82be908b 0x211e0aa8206857f) (w 0x1e7e007879f119d 0x1aaa43ec81b0dc5 0x5f434a488f8832 0x17ae25e85ea8d2b)) (q (w 0x224612e825f07d5 0x6fa44ac4730cd1 0x5342aa489f82b2 0xcc41998268829b) (w 0x2c00881be9147 0x62c16685509157 0x126c26f84dd0932 0x1546227849a8317)))))) (q (q (q (q (q (w 0x90429d48b38392 0x22ee15483968a77 0x1dc2460c0c3073d 0xa4c39f477188e6) (w 0x5640bf48c3853a 0x185a46dc4b703d2 0x7ec003874b0146 0x4f446d86650022)) (q (w 0x28e21082830896 0x7ee25b835b0999 0x200c26c817b05d2 0x1084225815f0146) (w 0x112a1adc2830e7e 0x13bc33042e985d2 0x170424f832311b7 0x17fc0e581af0e8e))) (q (q (w 0xa6c15080f900c6 0x19541ad866d08ae 0x200c0ca819902f2 0x51422681670146) (w 0x1cfc210844b02be 0x79c32b40638506 0x121440184c9096e 0xa0c39f844b02be)) (q (w 0x28e210806308d2 0x666210828305d1 0x12dc0cc81eb0cad 0x57c22b825f099a) (w 0x4f4141873f0896 0x11a405182db091e 0xc22031c42100c6 0xa6c22b40a38576)))) (q (q (q (w 0xa6e09a82b08333 0x812174c1f103fd 0x234052435b811e 0x1326031866a890b) (w 0x19560b1815f037d 0x1e1c2ff81150cc1 0x1d1e3a280a68e7f 0x1a821e2c3c51071)) (q (w 0xec27f4787807e 0xfd445848f98ace 0x476042811c9163 0xe1a423c097108d) (w 0xfdc45c438787e6 0x1e3e1f9878e9173 0x17da3bfc3f50efd 0x4cc21548fb87e2))) (q (q (w 0x15763f0855c8857 0x5ca2f7c2550bdd 0x2c4674173825e 0x175621785d4919f) (w 0x2282343c42d0d0d 0x4b43f948a1885e 0x16ae1f785aa9227 0x176a488c3ef1221)) (q (w 0xfcc42845db87de 0x2456116873090a3 0x1020cdc19b0919 0x105227cc4f90a22) (w 0x106421f45119146 0xa4615d8290923f 0xc6e2fe831b0c81 0x205a493c2d70579))))) (q (q (q (q (w 0x2c1024929886e 0x111c46e8456925f 0x24f622787109267 0x3f24a1c04b0615) (w 0x5fc2344945810e 0x253629881469297 0x1b624a7c15501ed 0x185a4a8c60d063a)) (q (w 0xb6c2474953811e 0x2543c942db88d2 0x255e154846092ab 0xaaa4acc08f0401) (w 0xf6c41c42ab867e 0x1c2425f870c92b7 0x50a4afc14312bb 0x7940a149618866))) (q (q (w 0x258e15a883883cb 0x1fea2dac0510b69 0x30c1d0496582fa 0x25a611b881c92cf) (w 0x89c112823d03c9 0x25b604b820492d7 0x440a881e50401 0x25c62f9856692df)) (q (w 0x20ba4b9c0510381 0x20be1b783730526 0x11224bac2290441 0x3449749778506) (w 0x25e613b8306925f 0x25ee16d81a108d1 0x25b24a6c5251299 0xa941d1497d82aa)))) (q (q (q (w 0x25fe0ab81fe8747 0x804102815303c9 0x24de2f889369303 0x17ae1ca85eb09c1) (w 0x17dc3a9858d0bca 0x19ac03186689307 0x14c203874280c7 0x261e36e8142930b)) (q (w 0x152a4c4c0ab0c85 0x1064376454b82de 0x1b6415486e69317 0x262605c8988931b) (w 0x263e34e816f0d59 0x264605780b90c69 0x264e1f983f50cb9 0x13b24cac7010285))) (q (q (w 0x20bc1cf44ab8956 0x1c624cbc34305aa 0x9c214ac295053a 0x9ac00b499986ea) (w 0x233c41685ba9337 0x724127499d8686 0x268601f86d8933f 0x7524d1c7850d59)) (q (w 0x586032806102c2 0x1924d2c1eb0971 0x159a0d0c1a50342 0x251a0d2c3b9076a) (w 0xde44374947897a 0xd6e0ad835a90df 0x2292411c4bf1045 0x5240d749a782b2))))))) (q (q (q (q (q (q (w 0x1d563aa83fe8293 0x1952402c80508b9 0x55c2258933001e 0x134426f46558f2a) (w 0x46c07f49a98936 0x14bc0a449ab817e 0x12c051414989f6 0x14be02387cc8147)) (q (w 0x1172240c2d30901 0xde42ea47cd8b6e 0x1440c049ad86ee 0x24bc0aa81be935f) (w 0x26ce00688409363 0xbda4dac0b509e5 0x1f2c2f542f7839e 0x59c0dd45eb8f7e))) (q (q (w 0x26d605889b48377 0x16124dbc31f12e1 0x1d3c45c49b9875a 0x26ee1d687c28e9f) (w 0x1e421ffc37907fd 0xec27e479182de 0xeac05c85ea937b 0x78a2f5c0b90f6e)) (q (w 0x1ce10b821300e6 0xc1a3dbc8ab0f25 0x72448349bf854a 0x270e01f877e9383) (w 0x19424e2c9bd0a0d 0x15124e3c64f097e 0x6fa4e4c239047a 0x14444f49cb80a2)))) (q (q (q (w 0x121e243846a913f 0x121a4e6c2370c81 0xc6430449cf82f6 0xeac45e46098646) (w 0x7460e881bc917b 0x1e1c32b49d182ee 0x274e0e487308f0f 0xce41a482c711f1)) (q (w 0x148c1ca83970ebe 0x13b428b87cb0516 0x2b41d688750f86 0x118e23188fe8673) (w 0x65e18c81971221 0xeee1dd83b70acd 0x19023afc1dd0a91 0xba247cc6d7015e))) (q (q (w 0x6ac3bf42e982a6 0x17dc48388990a12 0x135a47fc0b9045e 0x6ca4eac431085a) (w 0x7744ac49d78b7e 0x25d60b3897493b3 0x1f0c3e582c7072d 0x3ba163c3a910ea)) (q (w 0x17a40d249db831a 0x277e05c869c93bb 0x20a070c02d01c1 0x4542fe40838a2a) (w 0xc541ff45158226 0xe5c286839487ff 0x278601284fc8a1b 0x29a4f1c4730dc1))))) (q (q (q (q (w 0x44c32049e580f6 0x27a6089891493cf 0x1ba433b86c90ec5 0x27b6019806493d7) (w 0x27be38a83ab0ddd 0x27c605d80bd09f9 0x248e135892310d9 0x19b20cac1950285)) (q (w 0x19624f9c6c50efe 0x16224fac6b5007e 0x43c30b49f78212 0x27ee375814293f3) (w 0x188a4fec60f0285 0x1b924ffc4030632 0x278c2714a0193c6 0xd4c26249e38dca))) (q (q (w 0x280e005884086a7 0x1572415c82b0409 0x27cc3784a0586c2 0x1b1405c86f093e7) (w 0x28263a58370940f 0x2822505c2630711 0x192a504c27d0f6a 0x1c524e3c9c70e92)) (q (w 0xc2a506c6c502de 0x4449941998332 0x282621d8a088023 0xba2507c0150409) (w 0x10d422242e98272 0x284e13e83709423 0xdbc1b982930711 0x285e13e876e942b)))) (q (q (q (w 0x175c18f832106a5 0x1d4c3ad85170a9e 0xaec3c14353889e 0x162439986429433) (w 0x2876239887e9437 0x54e0a98163088d 0x17f250fc6490285 0x24bc0804a218646)) (q (w 0x28960ad80f69447 0x122c24482e10341 0x122e04888668343 0x2092433c343119d) (w 0xfb44dc482587e6 0xfc61f889f69373 0x208a437c3ef10dd 0x10bc24048238266))) (q (q (w 0xbe61fb82f88903 0x13123a7c3f70e9d 0xfb42f544c593aa 0xce61f683388bd7) (w 0x22ea1f7c3ef07fd 0x10c441143ff87e6 0xfb61f688bc9047 0xce21f9c3f30a19)) (q (w 0x31441e43398212 0x9ac151450d812a 0x22ee04a8a22907b 0x1d2245ec0af0ca1) (w 0x24ca2e1c5510b86 0x40f0493382ae 0x275625f863283c3 0x22024fbc4c30acd)))))) (q (q (q (q (q (w 0x20e4444488184d6 0x62a513c3431052 0x57c008418b8baa 0x4649688a51412) (w 0x1e120afc0ab0429 0x160c134492d8a82 0x28261ba88ca8b07 0xffa514c3630ab9)) (q (w 0x4341f44a2b815e 0xc14135834e821b 0x5de0bb8142945b 0x9a20d7c1c9035d) (w 0x3fa517c27307b2 0x252424f4a31817e 0x28ce18c87729293 0x254e040844112a5))) (q (q (w 0x28d6089810f0c69 0xe7a51bc10f0cb9 0x43c3334a3987a6 0x3bc4f088609477) (w 0x27a444c8509030a 0x25c24f0c22d0bee 0x145c16383210692 0x27a405789bb1372)) (q (w 0xd262fb858d075a 0x14024b8c0710bdd 0x28241ca49bb8456 0x2042fb858d0a2e) (w 0x45c4a24a098882 0x4c409984ac928b 0x28f620c89568263 0x199251fc36307c5)))) (q (q (q (w 0x8bc2f54a41821e 0x48424545eb8f4e 0x402522c0531487 0x32c0668a478236) (w 0x1f744264a4980a6 0xfdc36b4a4b8576 0x10924c9c9930cbe 0xaec40087830502)) (q (w 0xdec27784cc8f07 0x14c13881f7096a 0x1336277805283ef 0x106423987810bb9) (w 0x1c344ae844f0e92 0xc0c38087050e12 0xc0e1ba80531072 0x1b722eec155135d))) (q (q (w 0x240a3c0c66507ee 0x20e44448371067e 0x7242e1490380a6 0x1b8443e86e508e6) (w 0x1b7a2e1c61707ee 0x170a43ec66707ee 0x541a8837106ea 0x25c02987cf040a)) (q (w 0xc1a2e1c77910fa 0xc0c19382b5125e 0x2084266842303ee 0x25c13f837100a6) (w 0x1f3e206830a8607 0x9fc1b8830300a2 0x13342e1809700a6 0x7de21181f7012e))))) (q (q (q (q (w 0x150c207839b060d 0x20ec02787ff06e2 0xc0e04b805304fe 0x25c02981a30a05) (w 0x25c0fb82051066 0xd0c213844a83ef 0x7dc0ad85910506 0x20a43f0890283ef)) (q (w 0x11b2183c0530686 0x10dc3c0817f0576 0xae448b440f827e 0xc1c212840f1206) (w 0x2322207c09703ee 0x14c481878109de 0x25bc10f848688db 0x99613280970402))) (q (q (w 0x273c103821f05b5 0x110c15c84ef04ca 0x1094029840f08da 0x1de404b81f7060e) (w 0x15044eb4207812e 0xe417b85cb043f 0x1c0430786dd089e 0x25f438e83030d26)) (q (w 0x9961038a45012e 0xb6e30f87d30a41 0x41416d81dd0401 0x283c0d183510202) (w 0x13bc05480c50182 0x1c7413289030886 0x14c1038a4512fa 0x7c20d1c09703ee)))) (q (q (q (w 0x4e409b82031302 0xdfc103c43508ae 0x56c48c82830892 0x25c0fb83070346) (w 0x343f441a380a6 0x9fc1b8883b12da 0x7de0d18993012e 0x7dc33283f50dd5)) (q (w 0x225c52441f78346 0x68c02782658a86 0xd4441f42db812e 0x25c1328053001e) (w 0x7dc16d81a303ee 0x17241a2883a84cb 0x14c08f883e85b7 0x7dc0d1809705b6))) (q (q (w 0x25c0d182650f3e 0x7de25982028347 0x1d720ecc1d90739 0x257420c877d03ea) (w 0x221a0fac7090e0a 0x1c14386895d08e6 0x17343eb4203889e 0x28443a5426588e6)) (q (w 0xd9421387688607 0x103e0e4849a860f 0x1a82236c33f0f65 0xfde0d1865707ee) (w 0x121e13c87ed11b9 0x1c02266c3351111 0x7d438642038406 0x14c1ba89630e02)))))))) (q (q (q (q (q (q (q (w 0xe720fac4270022 0x13bc1fb81f5127e 0xd943b341f580a6 0x1d0c1fb81f5109a) (w 0x4410141f587ee 0xdd441c84331192 0x113c132420380a6 0x1c244ae87050e02)) (q (w 0xcd419f87b30e1a 0xcfc21987b284cb 0x140e19387671192 0x109c008826503b1) (w 0xc9c18782030a06 0x13bc02983f703ea 0xfd435141d980a6 0x7640fac1a30cae))) (q (q (w 0xfdc4b1827083b3 0xd0c1ce87e100a6 0x11dc3b141d983b2 0x7660ec81f48407) (w 0x7d60ec898507ed 0x7d4029840903b1 0x1a7418e812a80a7 0x1ac435086ad0c06)) (q (w 0x14c0d1807e8257 0x4ec09f854480a7 0x1fc438c41a38282 0x181417b86b483b3) (w 0x1a8417b860283eb 0x1b044b486c484cb 0x3c3f3439d8c7a 0x1d621fac08906a2)))) (q (q (q (w 0x24c49c43f78126 0x148617084668a07 0x1c5437283ff0de1 0x173645e86f08b87) (w 0x1d02307c81d0ddd 0x41c2fe4693801e 0x214433445fd8216 0xe523a0c65f0cba)) (q (w 0x150a3a5c0530172 0x2e4504475d8d26 0x1d9e51b86d88ec7 0x182a3bec10f0df1) (w 0x43c32f4781822a 0x1df63be86688faf 0x190a3f8c1190c19 0x2072410c65f020e))) (q (q (w 0x179422f83ff041e 0x17dc3a985b70b1a 0x20ce02984730bea 0x145a41fc22f0c1d) (w 0x474302487d80a6 0x14c3af8982910f 0xb941b183ea8ebf 0x24a245ec8e10842)) (q (w 0x14c48348dd8866 0x97412f83e29207 0x24fe19a88509253 0x242207fc10501fd) (w 0x14c43a85170f7e 0xfbc23c85ee9213 0x10841728a3e88f3 0x2e43af495d91c2))))) (q (q (q (q (w 0x130c23c84e292c7 0xfb43df879d0176 0x21d42fb87410ebe 0x14c33486630942) (w 0x85a23cc22f0cc2 0x153605c874b0a9a 0x2ec26183ef054d 0x1d7c1f688530f3a)) (q (w 0x198c329865d0bee 0x14c117854d0cc2 0x214e20b8a288a9b 0x278a4c0c74d0b85) (w 0x8bc3af4983845e 0x20ce1548832930b 0x241c38e89550255 0x22a2095c0530412))) (q (q (w 0x484245861d0112 0x20cc326412b8256 0x2a407f812a8e3b 0x19a207fc3a5130a) (w 0x1efc4c180ff1066 0x3fe02983a510ea 0x157a095c7e10b05 0x2e44c2455f80a6)) (q (w 0x3fe1d280ff0b07 0x20ce16882851215 0x1c1433f8703045e 0x260c38e82530552) (w 0x1f2c3df80af0726 0x14c1d28875130a 0x241e065875c8e3b 0x251e10a894709c1)))) (q (q (q (w 0xd8c2ae83350e39 0x20fa07fc0ff0846 0x14c1d280ff0be2 0x1c7606a875881ff) (w 0x1d7a07fc0ff09e1 0x1d02119c233015e 0x133c3b847598e96 0x14c18c85db143a)) (q (w 0x1efc4198640907f 0x1b6c1d288750466 0x8bc36e86750d8e 0x10ac21e483380a6) (w 0x2f405d847f04da 0x1d7c271890b089e 0x18dc31f822f0c96 0x3fc41988bd0c8e))) (q (q (w 0x21d43df83a50466 0x10ae02987af0a72 0x19f416882850ba9 0xd3a2eac7010d9e) (w 0x140413685a7083e 0x113c39287211216 0x11fc21783a50baa 0x138423884c311c2)) (q (w 0x116425083a509c6 0x1ebc29c88750f7e 0x236434d45d580a6 0x175234dc0531136) (w 0x10ac07f8833045e 0x9ac20b834e8857 0x1c8634980fa8bab 0x228214dc6750535)))))) (q (q (q (q (q (w 0x20ce37b867d07de 0x113c39289f110c1 0xe4c129829b1066 0x10bc05e8889066a) (w 0x1384029847d08fe 0x1efc3e5875f09c6 0x14e42fb879d10ea 0x2f611780530f5e)) (q (w 0x2f214dc0890e41 0x11641d2842b12ba 0x10cc0fd40bd81fe 0x9b415941fb8282) (w 0x238443086ed0ada 0x96418b847108fe 0x1efc2bf890b09c6 0x11641d288750bee))) (q (q (w 0x1b5c33b86e90d92 0x2f407f8053045e 0x3fe2c1865c817b 0x96604a871d0eb9) (w 0x22b2159c0530f85 0x17344c0442b8d26 0x14c05e83a5117a 0x1f2c34d871489c7)) (q (w 0x14c386887510a2 0xf6c09583350adb 0x1b941d284e307ae 0x22c2271c0bd0de2) (w 0x160e029810f0f4a 0xaa42c187230cd9 0x1bf44ae83190e2a 0x1bc437283a509c6)))) (q (q (q (w 0x1d342c244e3817a 0x194444483350b07 0x14c05e86f1074a 0xf342ea836a8b9b) (w 0x22c42e18335054a 0x1cac33680b90e96 0x21d43d787cb0a72 0x14c38886f1074a)) (q (w 0x138c38685cd05a2 0x2a414d43cd817a 0x1f2c08283950c66 0x14c1d288750f86) (w 0xa6c44e866c8537 0x1bf44448319066a 0x1b9437883a5079a 0x185205ec053017a))) (q (q (w 0x101c05e429b820e 0x3f40548984879b 0x2422271c1170112 0x8bc36c84e30ece) (w 0x3e400681f68b87 0x2e423c41f7919e 0x170c2718479930a 0xe244ae83e7074a)) (q (w 0x2f41e6892906be 0x4040fb86a289c7 0x24220fbc1170112 0x1b9c11781f70fae) (w 0xf9c1d2838909c6 0xf3405e835f1252 0x261408b88d083ef 0x3fe36b80ff09c7))))) (q (q (q (q (w 0x3ea23cc4e308f1 0x1e044a380a90086 0x1e9c3df81050fae 0x1b9c11788750a2e) (w 0x15741b380ff08f2 0x14c1c483750846 0xe94468875e81f7 0x3fe08b8089045e)) (q (w 0x19743b385eb0b2d 0x14c1d286d901fe 0x36c001809c81ff 0x22408b80fd0202) (w 0x11e61af838901b7 0x1532271c9630cc1 0x10c426183ef0bde 0x1d7c1f6879d0176))) (q (q (w 0x14c25084e30bee 0x11e42358167045e 0xb141ba83a501fe 0xd7c1c482d905ca) (w 0x36c3eb85168177 0xe2407d80bb0dce 0x24a41f38375074a 0xf3405e835f07c6)) (q (w 0x19a205dc05303ee 0x35408040fb91a6 0x161a06ac0950a86 0x270c33040ff8552) (w 0x36c33641f78dce 0xe941c48517021e 0x24a437e83e706ea 0xf3405d80bd06be)))) (q (q (q (w 0x161432640bb80a6 0x1f9205ec05310a2 0x2f206dc36f012a 0x2f602988750f96) (w 0x286a1e6c44f05ed 0xcd4334836f0102 0x1f2c4c880bd07fe 0x14c2fb850910ea)) (q (w 0x11e613d884a87db 0x18ba271c4ef0175 0x153631283a510a2 0x2144382827b11ad) (w 0x44c1a44597874a 0x1b1c33a86d70c82 0x170e02986d90db6 0x1be42e6ca2b0c89))) (q (q (w 0x17dc3e5879d13fe 0x2f22eac05310ea 0x170c2ea88d5066a 0x17ae44586e68bab) (w 0x175602985c30baa 0x2bc135871f0c89 0x15fc19a83ff06d6 0x21d42fb80bd0f96)) (q (w 0x18ba34dc0530552 0x2f434d833511aa 0x190c08986e6817b 0x2f62e185d5017a) (w 0x1b6436b89b90c81 0x138c1d280bc8b87 0x9e41378622817b 0x17561f086dd11ae))))))) (q (q (q (q (q (q (w 0x235c13c826f0c5d 0xf841d288510e0a 0xf841ef812b066a 0x9bc31245d58baa) (w 0x175437588d704f2 0x175605d80bd07c2 0x188c137c27b04dd 0x1a6e1f086dd11ae)) (q (w 0x1534044859706e1 0xcd405e80bb0d36 0x8242ea842301b6 0x189413788d681b7) (w 0x2f41f080db0dd6 0xe1c33040bd8176 0x28d43e586f90c8a 0x36e02983ed10ea))) (q (q (w 0x19d432087670691 0x14c36c86db0d8e 0x1914083866084df 0x36c1374349946a) (w 0x36c2f586d681b7 0x2f427183a50692 0x22c433040db80a6 0x1f92137c6f9131a)) (q (w 0xfb619a836f011e 0x4ac04784230fc9 0x27fc3ac833506de 0x17dc3e5879d04de) (w 0x1536029820910ea 0x3ee029874b01f5 0xf7c1f083a50a99 0x1d3407d454d8176)))) (q (q (q (w 0xf841d2812b066a 0x27e207dc05307be 0x1f2c137875907da 0x108c029820910ea) (w 0xe942a6876701f6 0x36c05e84e30176 0x1b9c3eb888a81b7 0x138c05e80db0dae)) (q (w 0x152205ec053074a 0x8b44f0844100de 0x13a447040db80a6 0x23e4300862281f7) (w 0x1ac0f1426f80a6 0x1f2c0c280d10b0a 0x152444c87310a32 0x1914057822d10ea))) (q (q (w 0x12841d284e30de6 0x254c32b406b80a6 0xcd41b7808110e6 0x264443a87cb072a) (w 0x45c51140d180a6 0xf7435280950c4e 0x232c3a543df8176 0x21d422087cb0102)) (q (w 0xf741ef86610172 0x14c05d83a500d6 0xb9447983e480d7 0x1b9a1efc8e10842) (w 0x2ec03583ed89de 0x1e74488826e80d7 0xe9443a85f70f96 0x9742b5426f80a6))))) (q (q (q (q (w 0x241c13786a289c7 0x36a137c06b0412 0x19dc321865f1312 0x9bc06886c90dd2) (w 0x12da068c06b074a 0x504219843903da 0x29206dc25911ae 0x182408b80890046)) (q (w 0x1f0c2fb879d13fe 0x82406d8053074a 0x34605d80d100d6 0x1d8a12cc0fb0175) (w 0xc6432e426f80a6 0x14c3e1826f0a33 0x1b5c02988be84df 0x1ac06883a504de))) (q (q (w 0x34604b890080d7 0x9be02985830c89 0xe94444833509de 0x122c352454d8176) (w 0x9ac45787e48ad7 0x189c1b7836b011e 0x15ac330874b066a 0x14e439782f70c1a)) (q (w 0x17dc3d785c10b1a 0x1b6412c86f70ea6 0x8241d2854d07ba 0x1ac08280bd0176) (w 0x96605d83ed00a6 0xddc43685ad093d 0xfbc18c85db089e 0x170c323863f0c96)))) (q (q (q (w 0x16542e0858d0b0a 0x14c1fc87530bee 0xfb4089864287db 0xcd41ac83e5058a) (w 0x13641d280fb1112 0x2ec05e806b08b2 0x29021f6c25907f2 0x1cac06dc8d701b6)) (q (w 0x1ac12c83ed0412 0x158c1a7454d8176 0x1ebc40b8539082e 0x15344fc8a3b09d2) (w 0x36c07d826107c2 0x1ac12c83ed0412 0x1ae02980bb017a 0x1c1205ec145002d))) (q (q (w 0x36e36e87e1127e 0x1f2c37c85cd0db1 0xe9406d887500ee 0x1de05d806b00a6) (w 0x14c28b85db13cd 0xdd41d2807701b7 0x21ac2a4407780d6 0x2bc11683350a9e)) (q (w 0x14c322826f0dee 0xe9403b83df01b6 0x1ac05d840706ea 0x1a8c047877880ef) (w 0x190c2ac81c90056 0x138c1c480770dce 0xd7c1ba83a5080e 0x189a03bc05300d6)))))) (q (q (q (q (q (w 0xf7403586f50e8a 0x36e05d807707c2 0x3ee1ba85db0c45 0x3ec3a285db0db9) (w 0x1ac1d280db06ea 0x1ae05d807707c2 0x157403bc41701fd 0x179419a80bb8b66)) (q (w 0x18f411b839d0abe 0x36e35a86c10d8a 0x193207dc29b0c2d 0xe54056864110a2) (w 0x14c3a088750f96 0x9be4e686e484b3 0x1ac06d88970c39 0x102c1f340db874a))) (q (q (w 0x14c2f889e28537 0x222419a825886bf 0xf9c06d83f50702 0x23c45340db874a) (w 0xd661ac875684b3 0x3f206dc3e701b6 0x3ba1cec0950196 0x148c0e1860513da)) (q (w 0x2b427687310e9e 0x1ad434e839d0cb2 0xe76029863d046e 0x41c08888870cb1) (w 0xb7c173839d0c3e 0x1ac31e86c507d6 0xe761f383590536 0x187404a89b30201)))) (q (q (q (w 0xfb61f383f70702 0xbcc0e4853d0361 0x273c0b3869302c2 0x39417382df08d6) (w 0xb641ce87c50536 0xf9c1ac83eb05ca 0x101c02980db1122 0xa6c1f3839d07da)) (q (w 0xa6e083865081b7 0x1f9c04487f501f9 0x41c088865f0c4a 0xe942f8860e8113) (w 0x36c3788643046e 0x4144e940fd80a6 0x2244e942df80a6 0xb643e280e505be))) (q (q (w 0x3f41ac83eb05ca 0x1bc435b8643046e 0xf9c448806b01b6 0x7a40bb408980a6) (w 0x211a06dc2250446 0x5642aa40e583d6 0x21441ba892481fb 0x1ad4360861f0a2e)) (q (w 0xdb20bbc0530d72 0xddc2f742df866a 0xd660ad85f885cf 0x13721b6c0bf0f51) (w 0x16dc2f280ff1046 0xe4c11a858b0f46 0x14c23982a90abe 0xf6c4ad812a873b))))) (q (q (q (q (w 0x1d54495412b87ae 0x16cc3ce85c10bca 0x14c18c84730b72 0xf9c42980fe87cf) (w 0xe7419a812b0d72 0x1af435a86c10d8a 0x224a1f3c43b074a 0x8a443a82230f96)) (q (w 0x242a1afc05306be 0x1f2c3df83950e6e 0x1b4433f870310ea 0xa141af856d10a2) (w 0xe9421984b305a2 0x14c19a83db07ae 0x101c24382d086bf 0xe541ce8704872b))) (q (q (w 0x4aa1cec6a10ada 0xe721afc43306be 0xcd41ed843b074a 0xd641eb835f0aba) (w 0x1ac04483e709e2 0xe76141878c86bf 0xf9e14181590895 0x1efc22e89750c1d)) (q (w 0x105c2598875101e 0x1bbc23983a5072a 0x14c375812b0de2 0x4ac41f86e68257) (w 0x1bbc35b86f1074a 0x224035835f0dae 0x1ad442886c08257 0x2144356435f874a)))) (q (q (q (w 0xd7c1d288970d42 0x108c1b1855d066a 0x1a8a095c06b0256 0x1ac09586b7112e) (w 0x35602680d48257 0x1a721afc06b0d39 0x2244ad82d101a2 0x19621cac06b0d7a)) (q (w 0xd7c18c80d51236 0x2241d283950d72 0x356029806b0d6a 0x1ae435f81c91465) (w 0xac095839512ba 0x14c03586b501aa 0x2224259869481ab 0x22221cac17d0442))) (q (q (w 0x37407982270966 0xf6c46e8839072a 0x376095817d0112 0x3ce17282d90f89) (w 0x374079888507c5 0x218206ec0d50256 0x8d401f824b13b6 0x19c435386571216)) (q (w 0xe9435086b10d3e 0x1efc01582d1050a 0x3742fb850910ea 0x102c51880530112) (w 0x4ac46e808901aa 0x6ec08907b6 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(8,15503999183),(9,1630391),(16,7969898751338826875028),(21,11677712430),(23,111611974123661),(36,113810125037713),(41,95),(49,1040418382992457758),(53,1094496220117319739),(57,94904883147790148037869610),(59,13356465095207786602575),(63,1491103),(65,26306863122),(68,9298253509369731334300),(77,15100985468),(81,8670956117324985655441),(93,8377259161538005623649387558953039),(94,891795199122014247),(104,14497161399),(105,25942769225122153660684405521167819130019365756954),(106,9298253509369731334330),(109,73450656103665879947215002),(110,623995230345403495819062460507),(112,66498483964537087903039633),(114,133603213631663),(122,1441184319573041169),(123,12282282143),(124,15503999119),(125,86871888822305),(126,127005405601937),(127,13356005718149586182223),(134,12986944728738331615249),(142,10671562897),(143,1013397337601654926),(152,203417369329699),(154,181975885643810),(163,19730382887),(164,747746615026334872448526532642),(166,96768768680081),(167,1040428282691272873),(169,1040455771018895529),(175,11584825526706189361181),(176,62870562861605474578579596),(184,13355924648406880313355),(185,19949416053143706691321866),(186,10994736874783114616842),(187,4746638506658633344638558453317664),(192,1053944579131490446),(197,517290344743221004575817049299895194239010),(198,14942272563556993196059),(201,8356662271940812681817596153290781),(202,1026919682966642856),(203,3837359667078278545440),(204,1049452525919731854),(205,130307833036971),(208,9298226494914899878030),(209,1876150),(210,123315045737123898500644930),(215,166029410254886),(221,792729752825872427),(232,788225053955334286),(235,11879694480),(236,73450766964291902237212876),(237,3689727159996663791687),(240,2435231454547876659210),(241,513465336524537874),(242,8412557571359201657000),(249,102816485294234),(250,13577731482037714223162),(251,5801323809674264364125649811922976),(253,138554774429874),(254,100615380688935),(257,269903271019614750155316150306),(259,73148609309864891088421014),(264,7505387856700126030729720984199195),(268,423370803921633306),(271,15975704609030874193934),(281,8965680620359905665053),(289,31435650401717404901310481),(300,118759538180249),(301,1878064824006098994),(306,1657437924784996456),(311,1135020366264647741),(312,16309248216),(328,8670996655768945770638),(330,133606300934345),(333,1134992876326101023),(339,247615514018881117783834509330),(341,8634067138824910782668),(343,12175256455500821782538),(344,12175328513094859710474),(345,53332488618016),(351,1053962723422486682),(355,3579091738697572548634),(356,1630361895557636173),(360,1026944424931295389),(362,120410617782426),(365,133055538389142),(367,118757322809415),(371,282280555681626284707690381330),(372,1089998115900416169),(377,927828394320977935),(379,202317119479825),(380,355810211233259542),(385,127008761389254),(387,73148646203368433952383176),(393,1657393389329047629),(397,7600761199081552486428),(404,1026937277300465809),(406,202317052379184),(412,2332724721747607905148502559416349),(413,62871706699349633019265160),(414,1801502528748806162),(420,123155906789409),(423,196819494387782),(424,123708346933398),(425,2515301072315293840064426126360608),(426,2842911),(428,133606166454455),(429,15503646873),(431,8966113035201084342454),(432,133605831155925),(433,133605831188693),(438,102815008792729),(450,1026944424662892697),(451,104576031414278396255133725),(454,1026942225773822109),(462,15571148975),(465,120410617364555),(477,123314123386407213708361757),(478,127008761307319),(479,2028478672963555933725056765018140),(480,2515266406971510306941989988876316),(481,1026944424931451080),(482,1026944424931451097),(485,1139536064883155144),(486,202317052370961),(490,1139536065151606984),(492,1139531116141191322),(495,5132051339615880619121600573849756),(499,15503999151),(500,12986944728738331623441),(503,1585320401323024457),(504,10551974491763392094230),(505,7017998479299053705295269300813850),(510,61147003087371404818831084904031780930),(511,12765628834750780792858),(519,202317388120111),(525,194620672491619),(526,194621209362531),(527,194621209395299),(529,15705358563),(530,16242229475),(531,16242262243),(533,7969930276536218427532),(544,423355959239458838),(545,1058469622188712090),(552,133055538471123),(555,15638003880),(561,130305953980587),(566,8412728727938398822607),(572,125358017421465),(573,14020088509751536091181),(576,307042076882487431396084695084),(577,563013732344332382),(578,118757994471560),(580,138554371817676),(581,100616052662417),(582,130307833036972),(583,138554371571884),(597,423364756406353958),(600,16443400371),(602,134156727894235),(605,1094498968963334326),(610,7626493054560994031859556330045506),(611,117572279005929654859350026),(612,1058472916629209118),(613,134706416484532),(614,1769555),(630,3539038),(633,1751936541212688394),(634,1666400589322010674),(635,1769950939722170378),(636,193138595101796551330933891082),(637,213311967035426),(638,1823994135250616330),(639,1842008533760098314),(640,224856839127074),(641,13892837530),(642,1657393389530382384),(643,1819509228327788578),(644,3514655),(645,3547451),(646,8929066405422263689371),(648,68917073743777711762178193),(649,3481873),(650,85771571437601),(652,927828391167139870),(653,3514653),(654,3383583),(656,1058470171273437386),(657,3547423),(658,216060746104866),(659,3187043),(660,3187015),(661,15638143153),(662,16309330098),(663,127007553347729),(665,32040223775792190040850442),(667,2213825487468602064910),(668,3449191),(669,1139531114798727325),(671,2744623),(672,3547439),(673,100615985512590),(674,100067639132328),(675,14315123807345938333762),(676,423371354281492506),(677,32644945066126123295170586),(679,63778587394136),(680,202317388111920),(682,96768768655505),(685,3547457),(686,1135040711928479954),(687,37782879880570134554337340),(688,3219787),(690,14942313105852063088706),(691,15052993570294320398402),(692,1094495120471482569),(695,3187019),(696,1089998118048170185),(697,7600896314770914394139),(698,14496194583),(700,3383631),(702,3481935),(703,3514703),(707,1630371791766306890),(708,86441664356061815668711446),(710,3514715),(712,15503868087),(713,563008783602286640),(716,35062686128492424460894240),(718,1058466873409683661),(719,486432744248049696),(721,119311173083314),(724,3383655),(725,1504255607157899278),(727,8966176092744169619654),(728,2941275),(730,127007486197935),(731,3481963),(733,1058448728514674830),(735,12282150951),(738,8412701705241055789210),(739,13960339601),(740,14295883926),(743,3416435),(744,3449203),(745,125358218330254),(748,1585320401054597151),(750,1053956124741918895),(751,10738720913),(752,111838699131638170830815314),(753,12281339927),(755,14497210518),(756,1842040973782655010),(758,6973711533054597242971),(761,224856839168034),(762,3473502),(763,3506270),(764,133603213631654),(766,85771570913311),(772,113259362132049),(781,7453326878972924764206),(810,127008761110703),(823,113261912268881),(835,4612176968516769431586),(837,1058449279075868826),(838,1094503917571219669),(839,1490974),(840,8634058125027915120782),(841,1769615),(842,8670987648019868377263),(843,7674741838959682371724),(908,133605361385670),(909,13429788191944845393964),(911,1504255607157899334),(914,196819561537571),(915,125359158403281),(916,1711436585595920476),(918,11142049619144025038865),(919,126458870440032),(920,51681073430560),(921,10551947470165694996502),(922,1058459725644046478),(924,207264921813040),(925,8264979067335235330075),(926,1008925627771396248),(927,123155906691105),(929,14497218767),(930,125358889861273),(931,8412634119906738208904),(932,206715971493976),(936,423355959239426062),(937,3383390),(941,436900846807679008),(944,711647912471961630),(946,3481959),(947,1008919576832491553),(948,1040456873416392902),(949,133605428519114),(950,1026940026280878283),(951,8412692695292820635790),(952,563008784273490000),(953,56631157719088),(954,37480722275698114281439266),(955,133603213631638),(956,12282355862),(957,1094478076094898346),(958,1053965468711075873),(959,10551947470165694996494),(961,73148683042801838890270862),(962,11142315338119512449038),(963,927841589400035343),(964,202316112855088),(965,15200554017582941077536),(966,127558852591791),(967,104576695564619044209549341),(968,3948026603128125538351),(969,127005875363990),(970,1044962122311065775),(971,15100739708),(972,87971601793177),(973,9335079442422691332250),(974,3514721),(975,133055537922191),(976,14698610901),(979,3416379),(980,87421711761561),(981,8412728729038447321295),(982,127007553347786),(983,3440734),(984,3481903),(985,1026944424327389391),(986,15369625702),(987,127005875372207),(988,1040456872140914830),(989,1040432131183337622),(990,9335079442422691348680),(991,3416445),(992,1135006073687965820),(993,436900847076114464),(994,1062978718233223343),(995,1094504467595583658),(996,29319698112943136233275424),(997,3416411),(998,1914089222441812010),(999,1013429227063132302),(1000,1040432130981970062),(1001,138548934582331),(1002,563001633689305117),(1003,981871586695659553),(1004,196819494158374),(1005,8634085096041432768608),(1006,8412701700842472407194),(1007,66196252509633430609363084),(1009,3481969),(1010,1094498968359354550),(1011,123705729687694),(1012,1026940026213752974),(1013,932336392398291080),(1014,14497136807),(1015,96218006151318),(1016,8264866511983597060112),(1017,3689646076508854435850),(1019,11142315338119445266446),(1020,1134993975368638494),(1021,11812593834),(1022,133055739805907),(1023,113810192195734),(1024,1058466322848465038),(1025,810742502202261534),(1026,109414243783225349371682914),(1027,1058448728581857422),(1028,30225580735326678079913994),(1029,842269349196808334),(1030,96218677321870),(1031,3416427),(1032,1094503917571063974),(1033,76473487157030168680571050),(1034,1139539913509036205),(1036,1058466323519676623),(1037,1135020363647705166),(1038,1711436585058926652),(1039,118761148981398),(1040,981871590655082529),(1042,12322906976431257542726),(1043,1914089222441615402),(1044,1058469622188753101),(1045,14094360726),(1046,1720487),(1047,1026942225169875094),(1048,114363102478503),(1050,423388948615282714),(1051,123709353934998),(1052,125359426838732),(1053,14094557334),(1054,8560262142083443261511),(1056,1094477526070509718),(1057,1094477526070542490),(1058,56524034363536096271450254),(1059,12282380463),(1060,1139539913039519898),(1061,125358017396889),(1062,1058466322915647686),(1063,819734300173000719),(1064,481935743771099215),(1066,8412665670396320243912),(1067,936845490254913676),(1068,127007687565462),(1069,12765709902292852490266),(1070,1139539913509396685),(1071,986402131606118542),(1072,222108060057634),(1073,309515236066230751995881824290),(1074,1099011914909311159),(1075,16309248143),(1076,134156727762995),(1078,1657384043480358991),(1079,1585320400450560032),(1080,436900846807670816),(1081,3468397745861227175958),(1082,3407966),(1083,4612122919274195189789),(1084,12282306713),(1085,563003285842886688),(1086,53332488683552),(1087,563013732344250460),(1088,14496096279),(1089,1855551773738893372),(1092,1769682),(1093,436900847076106272),(1094,13960339658),(1095,1035927977571737699),(1098,1053929182612791326),(1099,16308986039),(1100,423371354281426970),(1101,76171292811814382176207058),(1103,127007485984943),(1105,1026944424327389329),(1106,127008761307302),(1108,15503917206),(1109,11812593815),(1112,12765561280205473407007),(1113,202317388111919),(1114,127008090243279),(1115,1612380482799722594),(1116,10551893412126692425745),(1117,12282232991),(1120,990912328639144093),(1121,1094503917571219657),(1122,1135036313881903306),(1123,1657393389530579024),(1124,9298217483321558556876),(1126,544757697290793403921059741836),(1127,1720463),(1130,118761349963929),(1131,1139536064882999453),(1133,139098824900638),(1135,986391685037965469),(1137,1089973926376063130),(1138,1089990971088298185),(1139,1666456668710273139),(1140,827042477460491789297842208840),(1141,14496743495),(1142,8412701696994047139994),(1143,720663361889706126),(1144,1094504467595583690),(1145,139104530219221),(1146,118760544854169),(1147,1139544311555612853),(1149,28723388447),(1150,12322848430735546228806),(1151,37782400260703023943385119),(1153,68723436552224),(1154,777500098112323837167787278395),(1156,563003285909766176),(1157,940872212478515151579520663586),(1158,9298217483320551882939),(1159,13651113095329265180691),(1160,1585320401323024416),(1161,3689646076509189980170),(1162,423370803787333661),(1163,8670987640872774353070),(1164,15503917239),(1166,1441220604195110944),(1167,13208386729564038815782),(1168,522480785271013458),(1169,111229698818180833809653831),(1171,119860794867915),(1174,15975362285431414972430),(1175,1499279),(1176,9335115471769533120691),(1177,1040455771018879144),(1178,129207314809039),(1179,563013181648896060),(1180,113810125045910),(1181,1026942225639629000),(1182,138553901154409),(1184,1058460275534569670),(1185,936862535235526801),(1186,824246153520562329),(1188,31435650401717407048925216),(1189,8707921672960638042284),(1190,450385254457597986),(1191,12282355871),(1192,1008919575893114961),(1195,13355924648408021327914),(1196,12282380441),(1197,1026944424931434653),(1199,9298248983227028275317),(1200,124806650757288),(1202,129205167063215),(1203,990912328102273181),(1204,1711436585058926621),(1205,68915671624569631903293594),(1206,1499302),(1207,1026923531660001447),(1208,34458075586179676921987095),(1209,113811198918822),(1211,15571148966),(1212,936862535504175246),(1213,1135036313881682090),(1214,1499311),(1215,127005875388591),(1219,927840490828922958),(1220,981870484633411611),(1221,8486484121854260568154),(1222,8265123242997524987979),(1223,1053944579600277547),(1224,711654509138894875),(1226,1035926881885814886),(1227,1094500068474699926),(1228,16309248089),(1229,747680011046158407),(1230,1094503916765667503),(1231,175925887361056),(1232,8265069139324829949967),(1233,91282533276818569756532750),(1234,1099011913835569335),(1235,127008761307311),(1236,14021182889408856555568),(1237,123707608785053),(1238,4612176964119058464802),(1240,12282364079),(1242,14351864159359312584731),(1243,247617327407619545277181337634),(1245,1842027227270045730),(1246,122406174417886809864421391),(1247,936862535235256395),(1248,563001634427625504),(1250,247607956941092303461008162831),(1251,113648325292785856166952988),(1252,851283146125410461),(1253,113811266068646),(1256,842269349196734606),(1257,51681073422368),(1258,138548666605683),(1260,12282175539),(1262,309515236545922659105995464738),(1263,837769592356200475),(1266,7969952794534623781000),(1268,436900844861259805),(1269,8043185786288417079340),(1271,9298212975316300472413),(1272,14942272563558670942235),(1273,708177872841491411418101317646),(1274,7600896314764337471503),(1275,123315045813686740292534338),(1276,86871619936289),(1277,981883686357368922),(1278,810742502202146832),(1279,106393072869246211692658720),(1280,1135035762783133774),(1281,1094477526070509711),(1282,1135040711928520914),(1283,9298140900131283918875),(1285,1008925627301560472),(1286,9298212957725321977899),(1289,127008090218646),(1290,1008922878857642134),(1291,8523422702080093708430),(1292,8670987648569691291822),(1294,563013732277141596),(1295,810742502202245148),(1296,702640713217220636),(1298,15503646879),(1299,1094503917369958619),(1302,13208805619311542329442),(1303,76472970792327787375550618),(1304,102815075917981),(1308,1139531116342124698),(1309,1035914782559707169),(1310,109412029908202684592807978),(1312,125904685375521),(1313,123707340349585),(1315,1013397337870090382),(1317,71032804604059206840533146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec4ad80d105a1 0x35404480dd03d6 0x225c351808989e2 0x226044806b0d6e) (w 0x5dc32c40d189de 0x163435c8113070e 0x14c35a86c10bee 0x100418882e681ab)) (q (w 0x235432c810f0806 0x35431e83e10e8a 0x16341f783ff00ea 0x17dc30f83350b2a) (w 0x1af41d288510ea6 0x1ad436086b90d76 0x1adc04484a100a6 0x1f0a03ac06b01a2))) (q (q (w 0x222a06ac3190226 0x35435240dd80a6 0x3441d286a10c76 0x4442ff40d180a6) (w 0x43c32b40d58c6a 0x222c35240f38d4a 0x3441ee83a50d42 0x3ca095c0530112)) (q (w 0xd7c09581051462 0x34604480d107ba 0x119a095c0531069 0x23cc1f282d905ca) (w 0x21941ac842282ef 0x344044807509ca 0xac0a2855480eb 0x70c0e4843f03ea)))) (q (q (q (w 0x166c0cb85a90fc6 0x1afc488844f0b2a 0x1ae41ef84170226 0xe9431e84ef02ee) (w 0x1ac35a80750112 0x11e430f407580a6 0x22403a83e111ae 0x34444b806b0d7a)) (q (w 0x1d62fe80d480d7 0x226168895b0ae1 0x3c2068c05301d9 0x14c20240d580a6) (w 0x3c6029840081db 0xe5a077c05301dd 0x14c1c9417780a6 0x7d60298402832f))) (q (q (w 0x1e2a0fdc0530731 0x14c17e42e580a6 0xbf602982fe85cf 0xc0217dc05305f5) (w 0x14c3a842ff80a6 0xd6602987d48603 0x16221afc05307d1 0x14c3a9438780a6)) (q (w 0xe5602984828727 0x1eba1cbc05309d9 0x14c43a439980a6 0xf8602985f687bf) (w 0x23a21f1c0530be9 0x14c10c43e580a6 0xfa602984408433 0xaa1f5c05311f9))))) (q (q (q (q (w 0x14c3ad402b80a6 0xfbe029877087db 0x16621fac0531241 0x14c48a43f780a6) (w 0x100e029854e8803 0x24da202c05310fd 0x14c121440b80a6 0x110602985488487)) (q (w 0x164a241c0530f21 0x14c4e0448780a6 0x138e029873089bb 0xb1a255c0530955) (w 0x14c44c42c780a6 0x13a602989fe89cb 0x23fa276c05313d1 0x14c4e9451780a6))) (q (q (w 0xd4e02983528a7b 0x21da2a4c0531439 0x14c4a4454d80a6 0x155602988708a9f) (w 0x21ca2acc0530ee5 0x14c086456380a6 0x4362c683e080a7 0xaa0dec1bd0055)) (q (w 0xa940cb456b837e 0x15b601b80d4832f 0xbf22b8c00b0f3d 0xf2404445839102) (w 0x16163db802a8113 0x1626127899f0386 0x12722c9c1c90d31 0x16542e081f505a6)))) (q (q (q (w 0x25c2f34597863e 0x166e05580ee8b33 0x3b22d4c0c312d5 0x20222d6c51d0b2a) (w 0x3bc0d8806d0052 0x16ce291854101aa 0x16e60b7891d0e35 0x16ce2ad85b3049d)) (q (w 0x18c408a811d0c21 0xe5a08ac10f0cd6 0x13bc37d45c38a46 0x179448545cd822a) (w 0x1e622eac22f0726 0x175436180bf817e 0xe9434086d30e0e 0xa14085866b0e2e))) (q (q (w 0x44432782d10b9a 0x45437d81050e12 0x242a2edc11d0c22 0xa141c985e50496) (w 0x19ac083864f05a2 0x1b4c38387090bb6 0xe9408a86fb0d02 0xf7a125c5cd0e2e)) (q (w 0xe0420a45cd8f7e 0x45437d824b020a 0x176e11784e48497 0x193c03d801b014d) (w 0x228c08e866b020e 0x1c24082824b081a 0xe5a08ac1150df6 0x814357424b8ab6)))))) (q (q (q (q (q (w 0x19ac0428101001a 0x41408a86110216 0x5f440640858c62 0x179e0b78218822b) (w 0x17ae14c82931099 0x14320e5c1cb0e59 0x1a44186450d912e 0x112e0ab844a8bdf)) (q (w 0x1436049850d0409 0xaf21aac35503f5 0xd543bf42bd85b2 0x268c34e43558172) (w 0x17d62e883988be3 0xf8a2fbc08f0f25 0x73c24e45fd8fc6 0xf8c3f187888bff))) (q (q (w 0x8ce1d982328c03 0xf7a0bcc17903a1 0x209c1f141d184b6 0x3861ed80e084b7) (w 0xf6e09c813d03a9 0x220a307c5b707c5 0x7d2321c4730726 0xc6407646918646)) (q (w 0x1b462bf83e08d37 0xaca12dc2a904b5 0xaa40fd47038756 0x940b587f28e37) (w 0xf8428480ef042e 0x10020b5c3df0f4e 0x12fc202471d8222 0xc2c149893a8e43)))) (q (q (q (w 0x183c23042938612 0x67c16880308e47 0x6c185806104ee 0x105416c832f008e) (w 0x2232018c32f0702 0xcea018c031065e 0xf4c4b3427785ae 0xb6612e847885af)) (q (w 0x15aa19dc03f05fd 0x243223cc1c30392 0x27e4313472b884a 0x1cc63ed86f68e5b) (w 0x1cde33688950935 0x25423a0ca410de9 0x5f423446098c12 0x1d362e1877e8e97))) (q (q (w 0x110217ec31d05f9 0x280a2f1c3e90bc6 0x1d941f1474f801a 0x87610e87fa8ea3) (w 0x66c246813d1025 0x9fc15a830c8337 0xcfc3cd42b580a2 0xcbc155425f84be)) (q (w 0x90446f42ab9146 0x38609380e0867f 0x97a018c1290061 0x4bc299425f84ce) (w 0x66e0cd8488891b 0xb62244c1890b71 0xa7410342d984c2 0x8fc11d8960840f))))) (q (q (q (q (w 0x58c02881988477 0x666140878d113e 0x1fb211fc4ef0de9 0x229407c827d142e) (w 0x8c6118847a81f3 0x197436b80b90d69 0xa7605c871a8503 0x17e223dc5ad01dd)) (q (w 0x2684330414b8296 0x18f411b86c48a67 0x9fc2f745ad8fa6 0x105415e84668b73) (w 0x1914088860c857b 0xcc17f45158a2a 0x3b418a81a48bf3 0x61424640ed81e2))) (q (q (w 0xa610a82130052 0x8044ac80950c2d 0x34e14580d2834b 0x201a109c4ef0691) (w 0x4341ff428b808a 0xc5615482e6821b 0xbf422680191079 0x144c2be82f700ae)) (q (w 0x660e7831d0fc6 0x15e05689910c79 0xbde1ee864907a9 0x15e4c480570d6d) (w 0x139217ec22d0c81 0x42c30143d582de 0x144e4ef86a287bb 0x183631d81070cad)))) (q (q (q (w 0x12722ffc31d0bfd 0x24bc08147538392 0x1840eb47558122 0x76c21e41d7833e) (w 0xd041be836e8eaf 0x185408986268eb3 0x1b0420c86be8eb7 0x1d7e44786ac8ebb)) (q (w 0x9a23b1c0150bdd 0x195a3b8c8190bd6 0x230c13443dd87ba 0x7e4071468d8d1a) (w 0x1dce05c81fa83f3 0x1c422fec5fd093d 0x4d4157478188e6 0x4d621782cb0322))) (q (q (w 0x1844157c0350b65 0xaba165c6d30cd6 0xd5c04f42af838e 0x75c09d81d486af) (w 0xcbc09480670062 0x156451d872e83af 0xe5a3c4c1c90bfa 0x137437e42af855e)) (q (w 0xd741ab478b8d72 0xd7604b883a86af 0x199633281070c91 0xcc4134800906ad) (w 0xdbc03a83510666 0xd241c08105011e 0xdba1abc66501f6 0x105404783c30ffa))))))) (q (q (q (q (q (q (w 0x3ec1c083570cca 0x1aa3c6c349020a 0x19941e1878d0e86 0x3ec1c08357082a) (w 0x2921abc349020a 0xd441c08357052e 0x3ec1a48105011e 0x6c0188066852f)) (q (w 0xaa1abc32f008e 0x25f4015478d82aa 0x1e7e18586408f23 0xc6451085c70c81) (w 0x22ac01547a3861e 0xd2408e875a8f4b 0x7240de475b8a2a 0x18041f641bd8386))) (q (q (w 0x281444447af8392 0x107c3a8843e8f6f 0x120c0c184fb0a4e 0x7740f3802b143e) (w 0x8040a28155089e 0x21e4102863d0c96 0x18ec44b835b0116 0x128431b86470c2a)) (q (w 0x65443c86148307 0x55432481bf0382 0x225c2d688f7125e 0x18ea0cac63b0306) (w 0x60e0c185ad112e 0x19143ad87a30f5d 0x654015818309de 0xc3c18c879e8307)))) (q (q (q (w 0xa840b28456832b 0x6fe102863a82cb 0x108c30a835b0c75 0x6fa0f3c18308b2) (w 0x51430a863b0116 0x113c1cc8539087e 0x79c32684210c96 0x6fa0c1c183082e)) (q (w 0x18ea0f3c371002a 0x79e1ba81e7012e 0x62a14bc2970c75 0x2114081418b89aa) (w 0x136048804d02aa 0xfb2150c50d0ea9 0x200432285150636 0x34009864d023e))) (q (q (w 0x77406585e7023a 0x79c30a81bf0402 0x1d54054863d0122 0x18ec150894f0c72) (w 0x79c0ca83ec837f 0x271a0cac63b0026 0x6542eb864509de 0x185431d835b0726)) (q (w 0x18ea0c1c1e70306 0x6fc14b8183125e 0x4cc4ab867e8307 0x43436c4133825e) (w 0x26b41fb410d8df2 0x177a0cac493092a 0x25ec4b241bf8242 0x9ac05e41e782fa))))) (q (q (q (q (w 0xa5e1248072817b 0x16cc01f83570dc5 0x49405f866b0596 0x247411b86c30c9e) (w 0x164c27184ef0e2e 0x1c2438386d30d02 0x154c1cb86310d32 0x29a05fc0850726)) (q (w 0xc3c3d742a181be 0xfc37186fb0b8e 0x72436983970b66 0x1c1c34080bf010a) (w 0x1c40fd42cb8d32 0xf842c680b307d2 0x1b4c34082ae8637 0x184404286990e0e))) (q (q (w 0xa9442d42cb8596 0x1d4c147820286af 0x80e1f187e30bfa 0xb2c335811d0c61) (w 0x1b0c1b6864e851f 0x19ac318822f046e 0x71c27142cb8596 0x21434c828f0c22)) (q (w 0x1202165c2cb07ef 0x1bec369819106f2 0xd341fb82cb017e 0xd7c1a682028597) (w 0x71c19185970d22 0x1a0438983930b2a 0x1bec34c87070da6 0xa3c30880bf010a)))) (q (q (q (w 0x17041658752838f 0xc8c1c982b307da 0xa3c30881c708b2 0x1a6405f86fb010a) (w 0x2fe0e180fc810b 0x177a07ec2cf0ee9 0x22c31841198232 0x1de435741c78d5e)) (q (w 0xc32042c1c7010a 0x71e15d827f00a2 0x58e0b1815d0891 0xc1a101c3271281) (w 0xdfc06188c10886 0x15b401b8582851f 0xe8415282108597 0x84651c83d3066a))) (q (q (w 0xc1e27789d50805 0xf8c20b87650879 0x2143cb84d90aba 0xd94316844f060e) (w 0xadc4a087ad04d6 0xdec315883906ea 0x1774015430d8c46 0x1f6430e81a9112e)) (q (w 0x6144308565050e 0xfbc24d845f0986 0x186422784730806 0xb141ba86290c42) (w 0x16dc3b283930b82 0x188c152862f07c6 0x18cc316862b1072 0xd942ae432789de)))))) (q (q (q (q (q (w 0x13bc193830506f6 0xdec31586230f66 0x1d9451643058846 0x18ac31187b307c6) (w 0x6e4015432786f6 0xcb40e181a90373 0xd3c0b38145050e 0x1d943ab8723087e)) (q (w 0xf8c26082a50b82 0x113c20183270726 0x18b418280850832 0x20e416283750c52) (w 0x1e5a0d4c62f0c56 0x16dc18184170b0e 0xa9413e862f07c6 0xdec3d981a90f5a))) (q (q (w 0x1ecc186862b0c46 0x6a61bd862b0c46 0x2692182c3070109 0x12e2183c77706ce) (w 0x8bc10a81dd0b46 0x185c183861f0172 0x142c25e861d1176 0x104431983970806)) (q (w 0xc14513862509de 0xc16316862b06ea 0x13ec19b85270bc1 0xc1e25f81910d0e) (w 0xc1c39083af10c5 0x174431486210c32 0x1a1a183c4550732 0xc1c27084df075e)))) (q (q (q (w 0x179425f86210c32 0x105c18143078726 0x20a419a8365094e 0x174426b83070c4a) (w 0x12fc1c983990bae 0x20e41628375010a 0xc1421d84590c56 0x16bc1b2889a861b)) (q (w 0xdfc31584d9061a 0xc163cb830506f6 0x2092186c3431209 0x1da41f1826b0afa) (w 0x16dc03b4327863a 0x1a5a03bc3e3064e 0x105c181826b0bf2 0xaa42be85b701fe))) (q (q (w 0x3fe319802d07c6 0x179419a80bb0109 0x8dc4b4855f0e42 0x17ea05dc4730766) (w 0x2ec30a80ff00ee 0xdec315883906fe 0x18cc208840d0352 0x1de182862f09de)) (q (w 0x2ee4608343051d 0x152c07fc1810055 0x1714054882d10ce 0x18ac3b58343054a) (w 0x190a147c61f0c5e 0xa3c0428327897e 0xdfc05d861f045e 0x11cc203862b1072))))) (q (q (q (q (w 0xc1431784ef0c66 0x116a05dc0770c4a 0xa942ae84170c1e 0xc9c042876b0686) (w 0x189405d8183046e 0x101c319847300ee 0xc14317837b09de 0x159c2f9855080ef)) (q (w 0x100c18b85c10986 0x186423983ef0726 0xb141ba86290c42 0x6a4317862b1072) (w 0x1dc316844f060a 0x7744bf40778f2e 0x6a636888248177 0x40a147c50d0c39))) (q (q (w 0x24c03b828f0d26 0x46c38e86148207 0x40c049861f0202 0x1a4c0df85fb039e) (w 0x42c481410380ee 0x26c430e41bf839e 0x14f4271802b0386 0x93424f428f845e)) (q (w 0x115418383be860b 0x228c1a38305089e 0x4140838415061e 0xe9426f847d051e) (w 0x102c3f185fb0bca 0x12fc1f181bf0726 0x13bc319822f064e 0x18ac3148621010a)))) (q (q (q (w 0x40c30b807707f2 0x12cc0ff428f8c3e 0x9ac21f836b028a 0x107c316834f089e) (w 0x59c2d387c708d2 0x18a430c80730a02 0x11c423f862f0942 0x8bc126861d1352)) (q (w 0xa3c1f187650fc6 0x187c1ef87bf0f4e 0x1ce03b84ef0c66 0x2e41a088690881) (w 0xc3420a86251146 0x190c40e84bd074a 0xf7c3d387bf00e6 0x8bc3158105051e))) (q (q (w 0x42c2fd84ef0c66 0x187c08180770c2e 0x1894040856280e7 0xa3c03982711152) (w 0x1dc08186170c3e 0x1dc2cc861c83ff 0x190c2f989f6849b 0x231c189822f062e)) (q (w 0x13bc22786331206 0x187c31486210c32 0x17040ff862d00e6 0x7fe1c9824d0c46) (w 0x73401e848d042d 0x240c3a6822f0f4e 0x13bc31984dd07be 0x93431180730c52)))))))) (q (q (q (q (q (q (q (w 0x7fc13886250172 0x40c30b8077051e 0x1dc13840738c3e 0x1894266812a83ff) (w 0x7fe1d2807703fe 0x21431983a50815 0x25e20ffc1ff049b 0xf84349858d032e)) (q (w 0x9cc195836b066a 0xf24168862500d6 0x65e1d280770c56 0x185405682710c49) (w 0x65c03b81030c2e 0x18520ffc1ff049a 0x18cc0ff8237032e 0x9361a28888832f))) (q (q (w 0x1634430818d07e5 0x214472862307c2 0xb443128285032e 0x8dc11a86150792) (w 0x188430c863303fe 0x185c03b862b0c52 0x65e27783a50206 0x9ac31687ed0891)) (q (w 0xfbc0d4844d089e 0xcc431182ab0c4a 0x1dc0cb862b065e 0x7fe277863308b2) (w 0x72404280e50055 0x8dc2cf861d064e 0x105408281270c2a 0x18cc039847303fe)))) (q (q (q (w 0x39603b819709de 0x70c0e4828b0055 0x18540ffc23709c6 0x18cc0398105024e) (w 0xa2e072862f09de 0x24641a088550e55 0xcc430e862b1112 0x105419788a30666)) (q (w 0x18ac072862f0516 0x13bc0cb807300ee 0x7fe0ff863281cb 0x137c3f184d10935) (w 0xa2e12785cd0aae 0x724147c8470055 0xc9c04281eb0516 0x18740ff862f08e6))) (q (q (w 0x4140938615046e 0x1cc072830f082a 0x1dc0cb84ef0c66 0x1864157879080e7) (w 0x42c30e86290c42 0x40c30b80730bf6 0x1de408808480e7 0x3961d383a90a8d)) (q (w 0x1a82081c02d0d2d 0xe7a0cbc603006e 0x255c4fd41ff878e 0xa541e1428b930e) (w 0x12dc042429580d6 0xc1e2e180ee8557 0xd22186c1070305 0xc4e13880fb0702))))) (q (q (q (q (w 0x8cc32c88970c19 0xc3433683131042 0x8ce1a4818309de 0x1ad2183c03f060d) (w 0xc1c37286d70a2e 0x67c0ce88cc861b 0x17ec0858616833f 0x2e411782148627)) (q (w 0xec423e8404842b 0x85e1178216862f 0x7c2195c3430109 0x7a404241f18942) (w 0xcb6210808483d3 0x109a199c4a10995 0x12cc04243418942 0xd7e25780848687))) (q (q (w 0xd120f7c4a103dd 0x7ac04243458942 0xdfe250842483d7 0x2121d4c55d0109) (w 0x23cc04243af9082 0xd8e1b180848763 0x2121dfc8f10109 0x225c04243c78e32)) (q (w 0xd861b0808487e7 0x2121fbc5690109 0x9c404244058976 0x104625a808484e3) (w 0x21220fc4a112bd 0x1dec042442190ca 0x109e3f28084884b 0x21221fc99d0109)))) (q (q (q (w 0x289c0424443932e 0x11562508570889b 0x81a16dc4a105b5 0x12843c142078942) (w 0xba625082e888af 0x212035c06b0109 0x36c042445f8ed6 0x7660ec808481b7)) (q (w 0x66a23ec8430109 0x1ddc042419b8942 0x124e25088e288ff 0x212228c4a108a1) (w 0x14b404244958e9e 0x12be4cc8084894f 0x2120a5c14b0109 0x1d6404244b38d1a))) (q (q (w 0x12de3db8084896b 0x22225cc8670109 0x128412640898942 0xa5614a8084849b) (w 0x29a042c2330109 0x29e03d80a1000a 0x6ba119c1230fbd 0x128635b86ef02de)) (q (w 0xe241b2829f002d 0x139c155429f942a 0x13403f423b8476 0x12ee228882c809b) (w 0x130e1f184190f99 0x1172265c6df0dc2 0xf8c2db825b1316 0x1ab412d86a0899b)))))) (q (q (q (q (q (w 0x1386227891e84b7 0x5140ab84a10055 0x139e19089b68943 0x1a3a28ac3190f91) (w 0xe0435241098212 0xad4351452d8c3a 0x21f42aa83ad0d42 0x1d141c086a506ea)) (q (w 0x13432b81070d52 0x180a1d6c61d0c76 0x155419186a10a5e 0x4241ba83ed061e) (w 0xe0403941098c76 0x426084852c8a5f 0x152e35487450c39 0x16cc351803310bd))) (q (q (w 0x12432b83970672 0x153c30183190d42 0xe240e4844f0486 0x44c2a5825d04c6) (w 0x424355852f0d4a 0x19c435383ad0056 0x12631d83750d3e 0x21f41f683b709cd)) (q (w 0x13bc352811309da 0xdd434f86710d4e 0x1ac4024869d0c76 0xdd4089854c8093) (w 0x12629680490c76 0x1872084c25d1415 0xc9c35842438702 0x38c11482410673)))) (q (q (q (w 0x23b415c82dd0d5a 0x1aa43a2838307a2 0xb7630e80490186 0xe26121810f0d49) (w 0x39c023809900c1 0x14c3508603005a 0xc3c1d285ed0d36 0x1e741c483ed10fa)) (q (w 0xdd4354874507c2 0x195c12186a50092 0x14e16e861d0d46 0xd2c1fa84170021) (w 0x93c11585010ace 0x1a6c24b86ab0d42 0x1a7c33886a70806 0xe4c2ca85530d3a))) (q (q (w 0x90c352887d059a 0x39e268828d06ea 0x139c2b389bb049d 0x39c26b84c10642) (w 0x1a7434f86710d4e 0xb341c985d70aa6 0xdd412186a510fa 0xe4c2ca810f0bb2)) (q (w 0x195c12186a506ea 0x13bc352405380a6 0x18ec083868e81cf 0xe141508414820f) (w 0x4143548746851b 0x35c47780f28543 0x184016828d0542 0x35e08381050d52))))) (q (q (q (q (w 0xa36451840d13c9 0x35c146811d01e5 0x35e08381050d52 0xe04079400b8016) (w 0x35c021800b014a 0x674123400b820a 0x2e00d800a8087 0xb4403d80990a21)) (q (w 0xe1420a40998046 0x8c168802d00ba 0x2c03f83dc8047 0x2724345400b8c3a) (w 0xabc342405d822a 0x11cc3a586ac81af 0xe54342869d08e2 0x19c435382af037e))) (q (q (w 0x113c32b800b0d3e 0x26405240f380fe 0x180c30e808d0142 0x90c35484bf01e6) (w 0x187204cc6ab06fe 0x1ac404c80a1824a 0x784256409989de 0xe440c685a50836)) (q (w 0xc54173806d016e 0x65c2b688b90e9a 0x2c34f86710c06 0xf842bf85090d42) (w 0x13d2079c3990ba2 0x1b405b839103c2 0xc043a680ef05ce 0x1a8c005869f0ce2)))) (q (q (q (w 0x17441f0857f0a12 0x176c34e41078732 0x123c23587c502ce 0xa9415486ad02f2) (w 0x23ac17d411d8d62 0xcc04080eb023a 0x1ab40e68486823b 0x2a40c6805d10c2)) (q (w 0x4742b183e90d3a 0x41c01987870d0a 0x3cc27783310d62 0x1a7c33886a7061e) (w 0x10ec12186570016 0x15fc35186a10132 0x105202ec07f07c2 0x90c35481270112))) (q (q (w 0xc7407940898132 0x222079c6a10c06 0x195c35180f300ba 0x17604c843b00fe) (w 0xf2412180a10829 0xb2c301408980ba 0x1a8403f86570016 0x228a04cc57f0a12)) (q (w 0x1aa41f080990f42 0x224187805d0486 0x104c053861c80bb 0x1aa402e87b30486) (w 0x176121805d0e86 0x22628e85790595 0x175204cc3c900d5 0x10541d282d1050a))))))) (q (q (q (q (q (q (w 0x180a050c125065e 0x1a9c1c080a1037e 0x195c354869f0ce2 0x13bc358869d00fe) (w 0x59c0de40a18c3a 0xcc117890309ca 0x195c00580b90efe 0x20e2053c69d00fe)) (q (w 0x49c1b9840d0206 0x180c040803304e2 0x2a445c80d101de 0x2c354832b073e) (w 0x1741e4807f0cae 0x28435080a70d46 0x59c02c81bc814f 0x7343018297051a))) (q (q (w 0x2641c08415039e 0x154c48e861d024a 0x29c28f851d0f4e 0x17400586a90d4e) (w 0x16604d869d0142 0x1aac1df8271124d 0x141422784710d5a 0x10542e082650bfe)) (q (w 0x195c00583810112 0x13bc358805d00fe 0xc7417681cf00aa 0x259a02ac61d024a) (w 0x641f140898572 0x15416884070812 0x195c00586a9006e 0xcb40f3401980fe)))) (q (q (q (w 0x640cc86a0806f 0xe4c2e0849a80ab 0x26635886ad08e6 0xe6429c88b712e5) (w 0x1a140be81e7082e 0x1a9c22782af0132 0x73c005869f0ce2 0x1aac02a80d68137)) (q (w 0x1a9c00c86a10136 0x195c005869f0ce2 0x6602c84ef00fe 0xf9c0ac84171009) (w 0xdc3568473008a 0x1aac00c86030d62 0x16427783df101e 0x8c032403780ba))) (q (q (w 0xc40eb832f00ab 0x16cc30e80330f0e 0xe5c01b86850392 0x1aa434f86710d4e) (w 0x49c03f86570016 0x75a01bc0190c06 0xcc3c3803100aa 0x15642d9861d061e)) (q (w 0x19c435381a70392 0x195c00586a90d3e 0xe5c00c8603024e 0x258202ac07f006e) (w 0x79c08a822103d2 0x93c04c822902fa 0x1c03340998016 0x201c35683ef061e))))) (q (q (q (q (w 0x274404c81c308f2 0x15434280450d62 0xdc22783930aa6 0x49c02e805909de) (w 0x13aa00cc0190c06 0x1d3432b403785ee 0x1cb202ac69d0d46 0x44450f40598706)) (q (w 0xb542a5409993fa 0xea204dc2710656 0x2861b0832b09de 0xdcc053c08d0c39) (w 0xcac1d440d78656 0x20406840f386c6 0xf3c2d0882f0a46 0x28435280f301e2))) (q (q (w 0x31432b827106ea 0x1aa4202832b0016 0x26e04d80a9074a 0x1a84068c5150d49) (w 0x9c413f83750142 0x117c06b82a504d6 0x34204dc00b0136 0xa0c3508423089a)) (q (w 0x2c1b9883b04d6 0xa9404d832b0d52 0x26e138837508be 0x2c04983e90cad) (w 0xe7c054809b0102 0x1554352409b8656 0xdd435083c50143 0x346354809b0016)))) (q (q (q (w 0x1aa439384b90525 0x26e13880d10136 0x124091807f00a5 0x180c2a582430212) (w 0x2c1ba83ed0646 0x1a82024c2430d4a 0x87a029c00b0142 0xfe411f40a18102)) (q (w 0x35e23984c281a3 0x3ce11b89ab0305 0x40e27181051175 0x40a079c1c901e6) (w 0x3cc3e041038392 0xac09f81410276 0x1c32079c4ef009a 0x8a4117822d006e))) (q (q (w 0xde21b843904c2 0x40c083c94f0055 0x3cc081c6bd006e 0x11040ee82aa81e7) (w 0x44605c84390866 0x1f0408ec3270e09 0x13940b384ef08d2 0x1af401b80b90222)) (q (w 0x200c37584370866 0x50409d813f01e6 0xd1404b882a81e7 0x10e4079842104ce) (w 0x2562079c6a90866 0x10e4208862b03e2 0x4460a080f30866 0x724015874b0239)))))) (q (q (q (q (q (w 0x3443e0843709c6 0x3cc21c84110222 0x4fc09d81410866 0xcd40ee81d0823b) (w 0xf2406188c10446 0x47411482370c92 0x44406887c1083e 0x104409f81410276)) (q (w 0x1aa421980f30872 0x13602681028223 0xe04182830f0829 0x19941e4862b089e) (w 0x68c3ca8995009a 0x10d421983e30fc6 0x41409f81410276 0x962026c0f30222))) (q (q (w 0x108427a81dd0702 0x40e19a84390866 0x6c04583810149 0x1aa408881050c56) (w 0x4fc07983a1005e 0x40c12380e2805f 0x41431587990cca 0x4ec06887c10222)) (q (w 0xe7c0178141027e 0xe642e886a901e6 0x13ec26382aa805f 0x13940ee816d02d2) (w 0x30c35e80370882 0x19ec21484390866 0x26201bc0a90d9a 0xdc04cc6650916)))) (q (q (q (w 0x3cc09f81410276 0x1340158111020a 0x262017c02f0d52 0x41409f813b0282) (w 0xf2401740378222 0xbe07986a9006e 0xde0a081ed094d 0x1d0435489450c55)) (q (w 0xf5427186490152 0xac01786f509da 0x21844f886ea809b 0x8ac32484eb07a6) (w 0x120c27685e70452 0x10e4219894b0e0a 0x1b3433d84370852 0x77435e802f0dea))) (q (q (w 0x4fc01581c9094e 0x2644be80368133 0x2664be86a8806f 0x1aa4068c09705b5) (w 0x10641ef880f0516 0x5bc09f81410276 0x14fc41240f38056 0x5141358319035e)) (q (w 0x1ed422384450dba 0x10cc37580f30e02 0x5bc01786f5086a 0xf4c27540f38056) (w 0x13b402686490452 0x252c0e4870501e6 0x10e421980990056 0xbc37a813f086e))))) (q (q (q (q (w 0x13c201bc0370d7a 0x192201bc037005e 0x44c3a0862b06da 0xde01b802f0dea) (w 0xdd436e85990a89 0xbc37a887d1222 0xdc09f81410276 0x2772026c3930b2a)) (q (w 0x10a426d87530642 0xbc37a86cd0cf6 0xe4c2e080370a7a 0xbe02680990056) (w 0xe9401784eb0e19 0xac29e8229009a 0x10dc21c80370132 0x29c1b38598805f))) (q (q (w 0x13650681ca806f 0xc2a04cc0330bdd 0x1dba053c02f08da 0x3ce017836906fa) (w 0x9a2081c03706d5 0xbc3b64111805e 0x47601787448227 0x212a09dc02f0795)) (q (w 0xbc41c413f805e 0x5a6017876e8283 0x1c9a0a1c02f0285 0xbc1c6416d805e) (w 0x63601785d282f3 0x1f720cbc02f0f71 0xbc3de41a3805e 0x72e017879a837b)))) (q (q (q (w 0x228a0e8c02f0fd1 0xbc3d541d7805e 0x79601781e483db 0x110a0f8c02f12dd) (w 0xbc226423f805e 0x96601788ec8487 0x28ba130c02f1495 0xbc06d4265805e)) (q (w 0x76601781d881b7 0x256a133c02f0785 0xbc1684269805e 0xa2e01785a8850b) (w 0xca2018c02f0061 0xbc07c428d805e 0xa46017829081f3 0x1dc2149c02f0965))) (q (q (w 0xbc14a4297805e 0x8e0178022852b 0x284a017c02f0789 0xdd401bc8b5006e) (w 0x95412987728543 0xae619584b68557 0xcb401b836101f1 0x6f42f583f681f3)) (q (w 0x5a20dec32b0576 0x6320b4c05104fe 0x14e41a742cb80a2 0x1b3c12b82510732) (w 0xb462fa84ac859b 0x1642101c2030281 0xb3434f82d58656 0x25c23f869e859b))))))))) (q (q (q (q (q (q (q (q (w 0x284c36742dd8d3e 0x18841a7808f0702 0x162c08787650d96 0x94c12882ab06aa) (w 0x1b2434f825504ae 0x1b1c16e86b3059a 0xb9c027865a85cf 0xd3a173c6c70066)) (q (w 0x2a436781fb0b62 0x94404a8543032e 0x1a7c12a825704a6 0xb9c36382cd0d92) (w 0xc1604b819685ef 0x162c3b2834f0d9e 0xb9c17b865b0556 0x1a7c12b82510d8e))) (q (q (w 0xb7435982cd0d92 0x1b540b3821685cf 0x142c05c84ef0fa2 0x1a2438f86cb0b1e) (w 0xaac2c5857d0676 0xb7435982cd0d92 0x1a7c129825105ce 0x85c1a786ce842f)) (q (w 0x944155858b0eca 0x1acc16686c904ae 0x156c07a421785ba 0x18fc303858f039e) (w 0x2a408d812103f6 0x94c04a85430202 0x1b2416e86b304aa 0x85c32d869f059a)))) (q (q (q (w 0x7ec054854281eb 0x1b2c38f857b0f96 0x954129825101ea 0xb9c16686c90d3e) (w 0x188207ac2170cb6 0x2bc32d863f0f52 0x1f2c0fd82ab0152 0x3d401982ff0af6)) (q (w 0x1b2416e86b305ce 0x9541298251059a 0x95412b82d0815f 0x2be10081dd015e) (w 0x65a07ac22d02bd 0x1a7a090c0810066 0x2be34f8097015e 0x57e13e87cf006d))) (q (q (w 0x1dc19683030fd9 0x9d415b811080ef 0x1de1418076842f 0x94601e80b701dd) (w 0x94e42b819d03a9 0x30c22a84950c39 0x4e409b824702c2 0x49c01681a704a6)) (q (w 0xf6c42b413789de 0x69c0938137119a 0xeba093c02d04c6 0x8f40a18151012e) (w 0x12b209bc4250472 0x105209cc43d05be 0x148449a41618792 0x14020d3c8c90576))))) (q (q (q (q (w 0x5ec0f841c5838a 0x7c60eb841482f7 0xe8211cc4ef0d71 0x7cc0a140c7818e) (w 0x4560be81151016 0xdca11ec0330319 0x22a414183030686 0x4b435385b2848f)) (q (w 0x1ec41cb803f0366 0x1a3c0d9c0af07c6 0x135a129c6a10392 0x956229843d0512) (w 0x6a212bc2c50221 0x2bc1fd80e50512 0x1fdc4e284aa84eb 0xaae05783e30f62))) (q (q (w 0xc4033802300c9 0x2bc0c94023865e 0x605780008063 0x13fa0c9c0af09f9) (w 0x2bc1fe42b7815e 0xb4605783c0859b 0x159a16ec0af0a8d 0x2bc27942df815e)) (q (w 0xbde05784f685cf 0x13120b9c0af02e5 0x2bc48942ff815e 0xca605789bc863b) (w 0x1202197c0af1369 0x2bc1dd4331815e 0xd1605783528677 0x5aa1a9c0af0b65)))) (q (q (q (w 0x2bc27c416b815e 0x34e05780d286ab 0xaba076c0af01d9 0x2bc0c542af815e) (w 0x65605781948317 0x27720f0c0af03c1 0x2bc0724361815e 0xe7c0178270815f)) (q (w 0x3960b4802a805f 0x67a02bc0e900ad 0x83c0d8413d827a 0x15040778169849e) (w 0xf841cb85090ab6 0x83e05584e4833f 0xd8e27181cf0c05 0x9da1b3c32b073d))) (q (q (w 0x7c430942778036 0xe0414d810b050a 0x97433681050c66 0x43c37e410b84c6) (w 0x442085c66d0216 0x27a03dc07b04f6 0x1bf41a8807b0012 0x19b4082829b021e)) (q (w 0x1ee0858633023a 0x255c22d818902e5 0x8d427d409f8552 0x25c0c6410b89c6) (w 0x5c6156817082e7 0xa5a0c4c10f0cb1 0x34a0f8c0370212 0x21f415984e30a36)))))) (q (q (q (q (q (w 0x158c0f040d391f6 0x7861f0850904a2 0xbec14482e7015d 0x2be12880b3071e) (w 0x292041c2f70105 0x98e046825d8036 0xa2620583b30305 0x3ce0cb80f3006d)) (q (w 0x861c1808d0041 0x1be435c892d072d 0xa6e102800a852f 0xdca156c093001a) (w 0x17a17bc37108a2 0x40202fc06705c6 0x19e0498105055a 0x90c189812701fd))) (q (q (w 0x12e413883810282 0x2144608367105a 0x47207fc32b00ce 0x3fc396873f04ee) (w 0x9c4033810508be 0x1640bc40ff8972 0x21413880ff04d2 0xb640bc405980ce)) (q (w 0x216033872d0692 0x3ec13d808d06a1 0x19c04283c904ce 0xb40fc80e0810b) (w 0x414297841481ff 0xdfc48b41f9810a 0x814224839b0be2 0x3c0068033119e)))) (q (q (q (w 0xe5c2a0808d0056 0x70c02280c300b2 0x474016806900c2 0x1cb400d81050692) (w 0x14ac03381f90e7e 0xd2408e802d00d2 0x1cfc396801b020a 0x1ea121c06703f2)) (q (w 0x224120877d064e 0x19c396808d0692 0xa942d5407b8452 0x21242bf8259052e) (w 0x1e403d804307c2 0x1d9c121823301c6 0x11402381c30056 0xb403080690066))) (q (q (w 0x1640828383023a 0x1cfc00d8349010a 0x10e03381f90e5a 0x29202cc69300c1) (w 0x1cfc046801b0086 0x19c08281f90e5a 0x1ee082842a8087 0x1cfc20a82d90509)) (q (w 0x1ee033810500f6 0x1054142801f00b1 0x41403d872d0626 0x93414a405980ce) (w 0x9ec00f82a30e86 0xc4c20a83d7050a 0x10c03381050e5a 0xa1406f8020803f))))) (q (q (q (q (w 0x97439f4021882a 0x16400f808d0042 0x1d200fc067020a 0x41400f80fb04c6) (w 0x28ec37b401f80ce 0x34046829a8043 0xb4082801b00c2 0xe0439f8349023a)) (q (w 0x1ae2006c067003e 0x1f407040598312 0x11401583db024e 0x9a41bd806100d2) (w 0x7c0a08313005a 0x3407d81050e5a 0x684175404580ce 0x3fc06685bb0586))) (q (q (w 0x215c09e81d50286 0x11400e80070006 0x504134802d0b8e 0x3ec18984ef06f6) (w 0x10c00f800d0e5a 0x1cfa001c067020a 0x24033831306a2 0x20dc0eb4007800a)) (q (w 0x14003801b0e5a 0x1600180670012 0x1408283810909 0x414052400780e6) (w 0x1c396808d000a 0x1e24015400980ce 0x15fc18a87d6801b 0x11ac3be83e10d4a)))) (q (q (q (w 0x53402f817f0066 0x21e43b3873f020a 0x57400b401d8e5a 0x68c0a1801d00b6) (w 0xc3c06c8241048a 0x1cfc27882e1051a 0xd24082809d00f2 0x100c010401d8e5a)) (q (w 0x12f4199835f0606 0x27403c801d09d6 0xd24002810506ca 0xa640b68375011a) (w 0x13c408e82e10226 0x1cb4004800306fa 0x1ce200ec00700ce 0x13ac25e8749089e))) (q (q (w 0x13c41708375061e 0x233c02f81c302da 0x84082811d000a 0x23400e83730506) (w 0x1c39f872d0012 0x3200fc00300ce 0x27403c814303a6 0x1cfc1a4872d020a)) (q (w 0x17c141801f048a 0x13c400e88cf06e6 0xd24002830f020a 0x2408e873f011a) (w 0xc03380070e5a 0x16117840a8007 0xb7a003c04b0055 0xd4c1cb40098a02))))))) (q (q (q (q (q (q (w 0x7441b9400d8392 0x15d4095401d86e2 0x23441d401f87d2 0x10e405802a8043) (w 0xaa022c22b0291 0x1cec373405b822a 0x186054847a80bf 0x1b7a033c2e91265)) (q (w 0xc841f640698aaa 0x182c0df86b680eb 0x6d203cc65f0de2 0xd1203dc12f025a) (w 0x5da03ec6ab0d4e 0x1e4a042c2b305de 0x2361f480898102 0x3bc04283ab0d61))) (q (q (w 0xb9a042c3e10a12 0x1ab416e82a90636 0xf8428482510d4e 0xd2c000833c813b) (w 0xaa414e83ff0636 0x1e9c05d82148003 0x22604487330a3e 0x2962b181210e99)) (q (w 0x22628b80890055 0x15fc01580af0119 0xf843d782b30a12 0x1ad435c83190aaa) (w 0x2ee35b86bb0ce6 0xaa066c0b90119 0x2e406680d9860e 0x37e04b8792819b)))) (q (q (q (w 0xac418d40d981b2 0x20c2b7816f01c3 0x8ac2a084fb0292 0x158c1cb82c70076) (w 0xac0e4800d0a7a 0x33436d867501be 0x1b62071c0b90876 0x38e05c80e301b2)) (q (w 0x1ebc31285f70055 0x38c36b86e70632 0x243c15340bb8176 0xcc4436842d099e) (w 0xcd40d4871f0262 0x7341b8836f04d6 0x15fc2e085cf0102 0xdd41bc83770c02))) (q (q (w 0xe4c1ef85630566 0x136418c855507c2 0xf842c6808481c7 0x1a7435080b901c6) (w 0x1a8c05d86a50176 0x105c03340858176 0xbe40f0802b0952 0x1eea071c0d90166)) (q (w 0x34015806711ce 0x12fc071808101d6 0x173c06c84ef0d8a 0x1aec33986b507be) (w 0x13bc37240e3810a 0x38c06680898112 0x8bc35840cd810a 0x17414486b081c7))))) (q (q (q (q (w 0x33434e84ef01c6 0x13bc37840cd810a 0x3ee2c480e3845e 0x1a8c1cb855b0d6e) (w 0xb92042c085019a 0x187a066c1cf0646 0x3fe180803301e6 0x3ac00687930055)) (q (w 0x19cc35d80ff0102 0xfa409080ee81d7 0x3ae1f0850901d6 0x16b207fc4650fa1) (w 0x8e27781290046 0x158a075c0eb0109 0x29404241058242 0xd1c10b411381d6))) (q (q (w 0xc244f586ef022b 0xc3c190816f0616 0x1ebc01981490b2e 0x37c015800d0392) (w 0x156c2a085890456 0x21421d83970726 0x1b9c374867701d6 0x156c07d41218226)) (q (w 0x48408980fb872e 0x29434e40eb81d6 0x3ac35180eb010a 0xdc13e8202810b) (w 0x44e019815e81d7 0x1952042c0030109 0xdd448c4121865a 0x4cc04e41278aaa)))) (q (q (q (w 0x24441a6886f00ee 0x165405c8555058e 0xf7c40786a50726 0x1a8404280bb0d3a) (w 0x27605d86a30176 0x169c29385f30215 0x13bc3628587083a 0x2e435d86c10552)) (q (w 0x1dc21d80d90266 0x2ec04486b48177 0x21404e83df101e 0x5bc07185368113) (w 0x37c01581c9007e 0x22436b86b70dde 0x226042809d00ee 0x1a7405c80010d59))) (q (q (w 0xe5c29182510266 0xf7c40783e10b1a 0x27604486a28003 0x22404e80010d41) (w 0x1172000c08500ee 0x1404248841d030e 0xb7c17f85890a4e 0x156c2eb880f05ba)) (q (w 0x21ec18f8321074e 0x21f41cb839307be 0x1ae415086c107da 0x22621d86bb0ce6) (w 0xac0e48105033d 0x21403b80890bba 0x8c30240898002 0xd4c01a861f0066)))))) (q (q (q (q (q (w 0x16242ee802b0392 0x1aec33983970ab6 0x214000808900ee 0x10b4217849a8047) (w 0x724089819e806b 0x8c05c808d0056 0x27aa011c0010112 0xc841858309022a)) (q (w 0x8ac019830f063e 0x14f40e4819f0f5e 0x602044c1210056 0x5bc0a4404b8096) (w 0x12c01581c9011b 0x1624250860b0456 0xe4c2ad8541019a 0x10ec04486ef072e))) (q (q (w 0x1ba433b8001010a 0x1b9a025c0230d6e 0x8c35b804b01f6 0x2025c69d0047) (w 0x8c351804b014a 0xee40fa40018006 0x240c35840238622 0x5d40c985348097)) (q (w 0x1ad409386b8810b 0x3fc03340898d3a 0x276019803f0056 0x73419884d510d9) (w 0xde41bb86010b82 0xc642aa82b30726 0x243a052c4d908b2 0xb7c1f480710982)))) (q (q (q (w 0x13ec280832f05ce 0xc8401d822b0b9e 0x3429e83df063e 0x37c35040718f5e) (w 0x1b6c33a80710056 0x1eba052c089014a 0x62c35840bb8632 0x37e26986a70ce2)) (q (w 0xaa052c0a509e1 0x27420b800d00ce 0xf4c19a83a1095a 0x83437e86451472) (w 0x364117822d0152 0x154c37986790b12 0xf7c2e786a50726 0x404480a50db2))) (q (q (w 0xa4c1d881d88113 0x13c4000832d10ba 0xc3c03040898112 0xdd41c182610066) (w 0xdc13e83050f5a 0x115a030c2bb03e2 0x22204ec00d0066 0x272030c00100c2)) (q (w 0xac03086790de6 0x18600080890332 0xc3c2da87af0055 0x18435282bb126a) (w 0x2862030c0010112 0x224030832d134e 0x14bc48c40618002 0x27634e808980c2))))) (q (q (q (q (w 0x1424246803d0b35 0x12c1f084e5039a 0x16b405583070d4e 0x18422c805d0306) (w 0x18404e84ef0d42 0x18407580770112 0x37435c403d8006 0x2444322404b8d6a)) (q (w 0x34a02ec0d90156 0x1b64320857305fa 0x165402e86db0cea 0xe9402580e90726) (w 0x16b420586b080bb 0xfc431d40618276 0xf8428483710102 0x1dc13c806080ef))) (q (q (w 0x165435280f106ea 0x402e804b0726 0xe0c47a405d874a 0x112c015878b09d2) (w 0xd041c9859504f2 0x244439486fc80c3 0x16542f286a10d5a 0xf4c0bc80610726)) (q (w 0xe9401e800100ba 0xf4c00286fc80bb 0x17402c8349021e 0x1600080e9074a) (w 0x16635a80bb0d71 0x17601f81c9033d 0x18636d867500e1 0x14cc006405d80ba)))) (q (q (q (w 0x17433c86f300e3 0x3a4033802b00b2 0xaa044c03d0682 0xd0402c809d87ce) (w 0x1c7c15280c6814b 0x15fc074807704d6 0x1de2aa837507c2 0x31e169892307d5)) (q (w 0x366216842f10d9 0x136403b80cf05a1 0x1654488834d0716 0xe4c2e080d90aaa) (w 0x15541a680c701be 0xd04000886f1222 0xe4c2f285c10b2a 0x1a8401e83e10afe))) (q (q (w 0xf404480a50d4a 0x3b2002c003000a 0x8c43782df06ee 0xf41a083bc8047) (w 0xf41a0801080ef 0xb540004005800a 0x25c42c4011800a 0x26c00040898656)) (q (w 0x6ba002c011000a 0xfc0064011825a 0x19cc4fa800c814b 0x12063c0e90d76) (w 0x137437240cf89de 0x7240b440dd807e 0x31c06780dd01de 0x14242a080670056)))))))) (q (q (q (q (q (q (w 0xe4c1f083970aa6 0x416a803d0682 0x22403b80678006 0x1a74000c00100ce) (w 0x19c4037816a80cf 0x2ac07a83870d4e 0xf8428485ad0c76 0x19c00c83970a16)) (q (w 0x1401e80cf0d5a 0x1b9a000c0030002 0x1de40154005821a 0x19e26684ca807b) (w 0x191203bc22d041d 0x22605480ab0422 0xe9c300818f0661 0x1a6c436886f0632))) (q (q (w 0x165435c86b50096 0x5ca067c3930b82 0x1814067869d008e 0x1adc2278393019a) (w 0x136400086b90d7e 0x2ec14040cf88b2 0xc1c03040dd81d2 0xc64166406181ba)) (q (w 0x14c488886f06ee 0x25f435586a10d4e 0x165426c80610056 0x37600083930b82) (w 0x37e015897d0d49 0x3a406e86d903ee 0x1d5a06ec3e10a12 0xe9c25284a304aa)))) (q (q (q (w 0x9445881fb0432 0x16341c985d7004e 0x9e1cc853907c2 0xc6c28785610561) (w 0x1dd2020c3550082 0x10429e88b30456 0x1d3416380cd004e 0x19c43518513089e)) (q (w 0xe4c2e086ab0d4e 0x9e17680d10002 0x7413585bf0fb1 0x1a9401983990a72) (w 0x1bdc3a685630102 0x406e80270dce 0x9e067845909b2 0x17041bb83790599))) (q (q (w 0x1aec1c9804b0aaa 0x116426c86b50632 0x28a020c0010d7e 0x33424c8605061e) (w 0x119c23883930b82 0x113c0208a190576 0x4013837f0d7e 0x21bc1bb82cc8083)) (q (w 0x36418c85551222 0x28e35586a10097 0x136402e802b12fa 0xe4c2e0859508b2) (w 0x24d2020c0010082 0x2862067c499061e 0xdfc02080e3838e 0x1c2020c001004e))))) (q (q (q (q (w 0x1c6379867901d2 0x33a06fc04101be 0x37c15d846708e2 0x1bdc1c9844f0b82) (w 0x9c000837f0082 0xac0308058804f 0x7344a6404192fa 0x1384300812d00c3)) (q (w 0x36418c85550d56 0x94c350869d01ba 0x14e41c985c10082 0x344020c0010732) (w 0xd3c1358098819f 0x3a4355875f00aa 0x10406783990a72 0xb72020c001004e))) (q (q (w 0xb2418d82e7066e 0x26340b8829d04da 0xf842c686d9000a 0x1bcc33c86f90dce) (w 0x1d3413580330bde 0x17c35c86f7069e 0x14e402087310dce 0x9c1ef880f0732)) (q (w 0x1643c840058002 0x10402e87908083 0xc6403085fc8083 0x1ab435086a709c2) (w 0xe6429c844f0e4a 0x9c02082530d56 0x4d439140418002 0x138429e803b035a)))) (q (q (q (w 0x1afc3ae800d1166 0x170435d86730d82 0x41cc85390726 0x1bfc33e808c80ab) (w 0x77c10c40598e1e 0x16f419782e70912 0x1c94217850109f6 0xec02c844f1166)) (q (w 0x724115819f0b2e 0x177401580550a7a 0x14e41c985c10aa6 0x41cb85410732) (w 0x8f202ac2ed0716 0x1661f480ef0102 0xd1c1bc82c903b5 0xc3c14683ed0566))) (q (q (w 0xec09a405d85da 0x14f400688b30e46 0x1744a1802b131e 0x180c3af834f04d6) (w 0x203c2e086ad0d4e 0xe4c06682ed07be 0x14e4355844f0e4a 0x10402a80010732)) (q (w 0x106002838b004e 0x127c23081c30375 0x1c417882f50056 0xcc1c985c10db2) (w 0x5140408033003a 0x1cbc1f480ef04d6 0x1bdc044834f09c2 0x10439886f90d72)))))) (q (q (q (q (q (w 0x14e42e8880f000a 0xf841cc83df0a12 0x1ac2002c001004e 0x3a44f9803302e6) (w 0x62a00ec3e10a12 0x17941bb802786f2 0x12fc1c984030b82 0x1aec33986c50d7e)) (q (w 0x1b94071801c8083 0xe4c2ca85c10096 0x7622c837f0e22 0x10400e84dd0f21) (w 0x9a02ac0050002 0xed420186a70ce2 0x242435585c10bca 0x15425f822f0726))) (q (q (w 0x140008041003a 0xa44ec8626803b 0xe5c48186a50a16 0x1bcc37e878b045e) (w 0x1422c801d0d72 0x9e18e82aa803b 0x1561ba88f50c65 0x11c00d808b002d)) (q (w 0x1542aa86e50c66 0x184c0a2826b0d62 0x106406684e1069e 0x14e41c987110e2a) (w 0x19fc0ca40558732 0x240c25f84df064e 0xe4c2f28055045e 0x7400280010082)))) (q (q (q (w 0xb241a580088083 0x203c20582550462 0xfd42eb85e50a72 0xe4c1cc83df045e) (w 0x1bcc37b86fd097e 0x1cc437c86b90cf2 0x4002801d0082 0x127c0c880fc800b)) (q (w 0x7622782490aa2 0x61401281df0109 0x166c07a812f0356 0x142c1f0850900ee) (w 0x13bc0024041872e 0xe4c2e0801c80ab 0x1a0c385871100bb 0x1e44358407788b2))) (q (q (w 0x15400080770a7a 0xc1c026832480ef 0xcbc23a8287028e 0x154424f85810a62) (w 0x924280852509f6 0xe5c2a083930b82 0x8ac38a86830e16 0x10641a784e10d8a)) (q (w 0xe6429c87110e2a 0x138c29e8060809b 0x1dc38a84e1009a 0x1c443858683127a) (w 0x41cc853900aa 0x13d2026c00507f2 0x9ac19a87d903fa 0x187c04788f506de))))) (q (q (q (q (w 0xdd429c85d10d3a 0x12fc35f84030732 0x13744ec802880ab 0x142c02081830032) (w 0x179426f842f072e 0x240c25f822f0726 0x179426f807308e6 0x15411784bf0726)) (q (w 0x160268001000a 0xa618c80af1221 0xa435a85990d39 0x19cc35d834506ea) (w 0xe4c2ca86b70d7e 0x141f0857f0a12 0xa650382390002 0xb7425a82d904ad))) (q (q (w 0xddc1bc8625011e 0x1ba433b832f068a 0x10605c86ed0a26 0xa402084ef00bd) (w 0xa60028001140e 0xe9413289110d69 0xdd41b383c704be 0x8e436286bb068a)) (q (w 0x1b1435f83930b2a 0x1912020c0050002 0x13619581ff1472 0x15637e83c906cd) (w 0x24441ba83f70c81 0x28e40e583a510fa 0xe4c2ca832b06ce 0xa405480410156)))) (q (w 0x104055804d000a 0x13600280290152 0x1c2c38884af0689 0x2ac026865100aa) (w 0x1400080290082 0x298152 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15503671327),(1,33),(2,102262299164703),(3,113809185431598),(4,3689727158896883499042),(5,1490977),(6,3689560502618242146318),(8,166029410254883),(9,1630391),(12,15100985501),(14,111225750674514356103258146),(15,7969407821038171185178),(16,14094557337),(17,123323420671525002857275424),(19,17780452830674746104688806851845963786),(20,837737702559571995),(21,1425454),(23,1013430326775726194),(24,1020100374992774985571289522205),(26,24696889392),(27,15503917263),(30,12282150958),(33,842268248410013742),(34,6125540270296214944489640691056674),(36,14564114547),(37,911230258961435938164958683168),(41,123159128227928),(43,981886983817388059),(44,1288143295029174298),(45,1058448727105191982),(46,4575269968472030289954),(47,8265123232001669980187),(49,1040418382992457758),(51,579425459663894030720105799722),(52,8486430071511235362848),(53,121510666289266),(56,8265069139324829958175),(58,53332220125216),(60,9298140900133566546010),(61,166029410197518),(62,69519949801193040289398816),(63,1491103),(65,18693241323530),(77,14698332274),(78,15503999022),(79,7342497225312352008643822783447050),(80,15975704552955713871886),(81,7464798313452307129848972354265120),(82,3689704624953277808671),(83,8302021237500062253198),(93,53331615932448),(94,675618018558533671),(95,127005338247217),(99,7600896259788017762335),(102,226505905143825),(104,119860660461683),(105,2028481148540296019733353320390682),(106,1288047087694561294),(107,563013182521401386),(108,202316918300751),(109,6936818041063652671602),(112,6693457639999320171120349900070922),(114,119311240388654),(115,16980033632),(119,1288047087694594062),(121,127007485796494),(123,12282282143),(124,129208120107122),(129,118761148956823),(131,12282224686),(132,123159866613912),(133,14315236406130836258848),(136,14228750536),(140,10671595665),(142,14564294809),(143,1013397337601654926),(155,842273747042017394),(156,7505377983706775189520537713655858),(159,13691830425),(161,12081004712),(164,747746615026334872448526532642),(165,842273747377660018),(166,96768768680081),(167,1040428282691272873),(169,1040455771018895529),(176,8302021240248908120221),(177,127006882013353),(178,1908873),(185,13893034126),(189,1058448729051586727),(193,1277980),(198,13892763790),(203,127007485771918),(205,8744810645413869043827),(210,12282380318),(211,1135036313882026191),(215,166029410254886),(217,6714970653592272502815),(220,96768433111086),(222,1139539913039536242),(226,1842027226464641058),(235,123709286916241),(241,513465336524537874),(242,842273747646120104),(243,1135036313881764015),(244,102816485367922),(245,102816619585650),(246,1013431426891784399),(247,100067639189619),(249,102816485294234),(259,70428452365695938834120819),(265,139098825392161),(270,851283145722814619),(271,15975704609030874193934),(284,139100703948858),(285,9334903784442890092658),(287,120406859235442),(291,127005606723698),(293,321),(296,10551947481160811274251),(297,113261911859232),(301,8634004068082115108906),(311,1135020366264647741),(312,14698610802),(314,960673812940915499691307376719),(320,8043708259925788049435),(325,8080516178031825715357),(327,12282380334),(328,1058466322848104590),(335,67707852740201614398374030),(343,3689560502618242146321),(346,120410416455855),(347,224852409729034),(348,138553633497202),(350,4787230566592869173743951543910560),(351,1053962723422486682),(355,436899196801646618),(357,13892968598),(363,1139531115805499549),(365,119860660191347),(367,1837523629186318408),(370,1855536378159693856),(371,213857293451274),(377,927828394320977935),(379,119860056211571),(380,355810211233259542),(384,17594266599438),(387,355810211233259546),(390,623987673857896909578877263898),(395,68727262109773),(397,409868250168680467),(398,450384154610253834),(404,14942074387581001416719),(405,14698569842),(412,1135007169373888572),(413,15052993577442286829597),(415,1139531114798792861),(416,15705333875),(417,124808731189362),(418,37480906729628053904490528),(420,123155906789409),(423,196819494387782),(425,1072086298937728802744458010638),(427,12766061198457352970266),(428,68722698223645),(429,15503646873),(430,14094557367),(432,37782621648672199597858850),(433,100065222295584),(447,15436898419),(457,413),(459,432),(460,420),(462,15571148975),(465,120410617364555),(472,139103389261938),(486,202317052370961),(490,481918149437284378),(492,1139531116141191322),(496,428),(497,424),(498,100957333674368742474727496),(500,17594266632214),(502,53332220182560),(505,12550856818),(512,32438814507037),(519,202317388120111),(525,194620672491619),(529,15705358563),(530,846779546565165170),(531,1017928976990388338),(543,1058466321506099314),(544,32989308665882),(554,14630903923),(561,130305953980587),(572,11141234737),(574,842273747041992818),(580,7383589410300383433029353218596896),(585,842273197286178931),(597,26391433527334),(599,14697775193),(600,16443400371),(602,117108257243250),(605,119861331419251),(612,1058472916629209118),(613,70730646877534465519370282),(622,68723436544032),(624,1612351895698726950),(625,4026925088),(626,32989308600346),(634,1666400589322010674),(640,224856839127074),(641,13892837530),(643,1819509228327788578),(644,3514655),(646,102816619421851),(649,981886985562218523),(652,927828391167139870),(657,3547423),(660,3187015),(668,3449191),(669,1139531114798727325),(670,4026916896),(672,3547439),(673,100615985512590),(676,68727262240860),(682,53332220174368),(684,6912868400),(693,96768164479022),(703,3514703),(706,127005875372078),(708,1441278886632980512),(710,3514715),(716,14497210551),(718,1058466873409683661),(726,138550948626493),(731,3481963),(732,128657491878030),(733,1058448728514674830),(740,14295883926),(744,3449203),(753,6751778579393078878234),(755,481917599077490714),(756,1842040973782655010),(758,6973711533054597242971),(761,224856839168034),(766,6979977264),(772,123159127916625),(781,7453326878972924764206),(823,113261912268881),(841,1769615),(842,8670987648019868377263),(845,1585320401054588960),(897,563003285842821152),(909,12765628834200420999194),(913,58830449360938),(920,8634112177563386011744),(922,1058459725644046478),(923,111230473617488214889988126),(926,1008925627771396248),(932,206715971493976),(933,1062978719843836079),(934,409860003831472142),(938,12282224794),(943,1053968768856645731),(944,711647912471961630),(945,1053962173465026702),(946,3481959),(956,12282355862),(960,1135033557250302054),(962,11142315338119512449038),(963,927841589400035343),(966,12282290222),(967,104576695564619044209549341),(968,1499182),(974,3514721),(978,11812397102),(983,53331683041312),(984,3481903),(1011,123705729687694),(1013,932336392398291080),(1014,14497136807),(1015,96218006151318),(1016,8264866511983597060112),(1020,1134993975368638494),(1021,11812593834),(1023,113810192195734),(1030,96218677321870),(1034,1139539913509036205),(1037,1135020363647705166),(1039,118761148981398),(1042,12322906976431257542726),(1045,14094360726),(1048,114363102478503),(1063,819734300173000719),(1072,222108060057634),(1078,1657384043480358991),(1085,563003285842886688),(1113,202317388111919),(1116,10551893412126692425745),(1117,12282232991),(1122,1135036313881903306),(1127,1720463),(1133,139098824900638),(1153,68723436552224),(1160,1585320401323024416),(1164,15503917239),(1175,1499279),(1176,9335115471769533120691),(1177,1040455771018879144),(1180,113810125045910),(1206,1499302),(1208,34458075586179676921987095),(1211,15571148966),(1213,1135036313881682090),(1222,8265123242997524987979),(1229,747680011046158407),(1231,175925887361056),(1247,936862535235256395),(1253,113811266068646),(1271,9298212975316300472413),(1274,7600896314764337471503),(1280,1135035762783133774),(1298,15503646879),(1308,1139531116342124698),(1310,109412029908202684592807978),(1313,123707340349585),(1315,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2092020c097047d 0x12c0aa801b1336 0x8e435f83190c3e 0x31c45c802b0c0a) (w 0x17042ca86c50d6a 0xfa4040857f0726 0xf8428480ef0066 0xdd42cc404d8d6e)) (q (w 0x1aec0268239068a 0x1434e86c50d7e 0x9a026c0010052 0x179c01d822b00de) (w 0x19d4077816f07aa 0xc1c28486e10db6 0x1a82013c3e107d2 0x15635186ad0e36))) (q (q (w 0x1b7c36d86750039 0x17042a98307133e 0x18622c87910726 0xac1f480810ef1) (w 0x1340008061004e 0x12c35540278052 0x1a841c985c10b2a 0x109c19a805480c3)) (q (w 0x116421183e10b1a 0x401380e700c2 0x162000c029000a 0xa400083e10a12) (w 0x9e165802a8003 0x1de401581730619 0x1d3401983e90102 0x4014804d0de2)))) (q (q (q (w 0xd72000c0010d62 0xcac415404d8656 0x141f4808100b3 0x2014c0010052) (w 0x601480050136 0x5ca014c4af0d35 0x1ce07780618066 0x1e4203bc2b70045)) (q (w 0x1e2042c2ed018e 0xe04092841503ae 0x189402f808f096a 0x1ba41c9859500ee) (w 0x2e405a80b10cee 0x3a4176806b010a 0x1e4202bc05709b2 0x1aec3398061001a))) (q (q (w 0x17e07480570502 0x5cc019808301a9 0x2c433b83e10a12 0xa0402f80b9016a) (w 0xf202bc0e900ae 0xf61f483070102 0xf202fc22f0bc5 0xf6002800100ae)) (q (w 0x1ad41f0850900e5 0x15c01e805f00ae 0x20a01ec0050002 0x1394338806f004a) (w 0x3bc34e822f0882 0xf84284851307d2 0x7a012c001007a 0x7e1d5887b06ea))))) (q (q (q (q (w 0x1401280a90081 0x1344fa8790807b 0xb9c283810a8083 0x3ba02bc03b0652) (w 0xf84284803d0082 0x1060748025000a 0x78c218842f09bd 0x13942f2806f030a)) (q (w 0x240c1c983e90882 0x14020803d045e 0x14012809b0002 0x1602881728003) (w 0x9608e881f0221 0xd4a000c0030001 0x162201ec54100f6 0x56c4bb40418496))) (q (q (w 0x18605f802a80bf 0x92035c37900e9 0x444139811d0206 0x9d429483e4804b) (w 0xcd41d1872280df 0x1ce1cc85d1095a 0xaa03ac17d0055 0x564015405180a2)) (q (w 0x1e60e0802a80ef 0xaa03dc1570055 0x74c0154085836e 0x236406802a8113) (w 0xaa04cc14f0055 0x1a54015409b8ff6 0x2be2dd802a8157 0xaa058c43f0055)))) (q (q (q (w 0x36c01540b59266 0x2fe1ce802a8173 0xaa063c74b0055 0x87401540cf902a) (w 0x36e15a802a81ab 0xaa06ec14d0055 0x79c01540df8296 0x39e4e5802a81c7)) (q (w 0xaa075c7ef0055 0x12d40124005800a 0x3b60a280788057 0x4fa078c4dd0cd9) (w 0x12c38740f584fe 0x17042ca86f90dc2 0x4bc008404b8726 0x43c886568023))) (q (q (w 0x3f6083807e81f7 0x1432b40ff81f6 0x14f2081c0fd0002 0x41626e805d80ba) (w 0x19c4353800b0d56 0x41e22c81030d3a 0x194c33181050ccd 0x41a082c0010cb2)) (q (w 0x1164082804f02e6 0x180a082c0030206 0x13bc35280cd0232 0xe4c11686b10c76) (w 0x2c32b853d09ba 0x41e08180010d3a 0x1d8400d808b0fd5 0x1e1427780330cc2)))))) (q (q (q (q (q (w 0x185c2558541028a 0x3c40b783970ab2 0x196433486670392 0x41c08281030002) (w 0x72420086148217 0x291c08f861f021b 0x1ae42008644821f 0x20c418783ed0392)) (q (w 0x3dc06083750736 0x40c068859906ba 0x40c08780911272 0x42c0838091009e) (w 0x346043821e8183 0x1cf414f82c11061 0x32c08b811b0212 0x1ffc2cc85c9009a))) (q (q (w 0x304048804f1272 0xc08381050216 0x17f41678488809b 0x106c25484d1081e) (w 0x140410585a70b7a 0x17042a085d10292 0xe5c1cc822b0aa6 0x3060e4853d0726)) (q (w 0x194c33184590992 0x13432c81030876 0x150402240f78002 0x1160e483970a7a) (w 0x5bc33186530876 0x13408180f70cd2 0x3de00180010cb2 0x41c04a804f032d)))) (q (q (q (w 0x632026c0f7009a 0x1972027c04f0126 0x3ec00086610176 0x3de03f80bb809a) (w 0x138400e40fb8f22 0xdc41ba806909ea 0x14f44158015066a 0x7741cc85d10a72)) (q (w 0x170401a80e9034a 0x150400881c90726 0x2541028145072e 0x2ec07b804d144a) (w 0x72410f40e981f6 0x191207bc0950066 0x8b401c88bb0fe2 0x7241cb853d043e))) (q (q (w 0x13436c86b9012a 0x3a4081c0bb0d4a 0x155431140e981f6 0x41e0268252820b) (w 0x41202cc09500b1 0x32c1b8811706ea 0x3dc2a181010026 0x2ec04a804d072e)) (q (w 0x3a4083805901f6 0x3ea02cc0fb0176 0x181202cc0590206 0x13435a86bf079a) (w 0x46c04880ea8177 0x18ec116853c8123 0x16407f869d0032 0x196427780f08197))))) (q (q (q (q (w 0x3a607f80590002 0x172c30f803901a1 0x13435a80bb0c0a 0x3fc0e480cb01d2) (w 0x32c52180e88073 0x291c086404d80b2 0x2541cb80f70fce 0xe407f80e900b2)) (q (w 0x10201cc04d0196 0xe404884ef0b5a 0x10602c80e900fe 0x1140b780c100c5) (w 0x196433186530876 0x32c01c8a250002 0x824000c0030082 0x21b426a85548073))) (q (q (w 0xe4c2e086a10d4a 0x11c429d82bb0692 0xdfc06380e308de 0x1a82020c00100ea) (w 0xd2435281bd0052 0xe4c2ca80750a76 0xd2427140458002 0x8a406a80c30386)) (q (w 0x403a8221044e 0x13c40208044809b 0x127404486088083 0xe4c02685c103ca) (w 0x6e415d80010386 0x38c23780cf08e2 0x1d41bf80c70f1a 0x13c2022c0010082)))) (q (q (q (w 0x109406f81eb0476 0x403a8041008a 0x12c40cd84ea8083 0xcfc1e98a3907b2) (w 0x11600080c30482 0x13606d80f50c39 0xf4c51c84631261 0x30c12082d7067e)) (q (w 0x1a4c23c40598002 0x155418c83750bfa 0x113c27081450d42 0x1a9435583e30eca) (w 0x10426c804d0096 0xd240228058809b 0x3b2022c041009a 0x1ab430184e1000e))) (q (q (w 0xe4c35280cd0d56 0x1e1a483e30eca 0xb9419d86710be5 0x36418c839300d6) (w 0x60c35286a11222 0x11429d8349000e 0x1041c985c10b2a 0x2022c4f10002)) (q (w 0x1064388404d8926 0x18e0f4800080b3 0x203ac0750001 0x894000407f818a) (w 0x25611180008123 0x205dc2410001 0x7ac00040c1844e 0x31610d80008187))))))) (q (q (q (q (q (q (w 0x2063c3f30001 0x2ac00040cb8bda 0x2be05780008157 0x2021c0430001) (w 0x2c400040cf8c36 0x2e605c80008163 0x2068c47d0001 0x143400040d58516)) (q (w 0x37e071800081b7 0x2071c1f30001 0x5ec00040e9826e 0x602d800081d7) (w 0x50a01cc039013d 0x372021c043011a 0x394138405b8112 0x11402084230762))) (q (q (w 0x10421182b88113 0x1a92020c089008a 0xe4c2ca86a10052 0x1e440018041008a) (w 0x10603a804c8053 0x104028876301cd 0x2142dc40458052 0x1160148041008a)) (q (w 0x11404880bb000d 0x12ec3f640078082 0x11542b58015802a 0xc6417240418052) (w 0x1040e186a50d42 0x13c400180070726 0x1aac06b86b0800f 0x19c23986b08083)))) (q (q (q (w 0x8a404840458d5a 0x32c05680d2810b 0x19c435386a30c76 0x22611480bb0cae) (w 0x180a046c0510b71 0x22405c80cd00b6 0xc00380290726 0x10a003c4f10d4a)) (q (w 0x1b6a02dc0e300a2 0x204013408981b2 0x1c054865707d2 0x28f435040278006) (w 0x136402586ab0d46 0x16dc0b38075008a 0x116013802907c6 0x3bc019801500f1))) (q (q (w 0x2a432b83970a46 0x560148007008a 0x17042ca84590145 0x9c27884d90726) (w 0xddc1638970808b 0xfa402986a300aa 0x170404483e10b1a 0x9c32b806b0726)) (q (w 0x1c0548045002a 0x1e35280030052 0x1a00aca010995 0xdfc0558005800a) (w 0x3a406440278052 0xa403a802701a2 0x77409c4027800e 0x113c04b828f06ea))))) (q (q (q (q (w 0x1b5c37685550832 0xe642e883e30eca 0x14e04b82f6808b 0x1d9420c834f04d6) (w 0xc64037405587c6 0x1b7c03482a91222 0x15fc2ca806b00aa 0xe4c2e0808907c2)) (q (w 0x13640258045808a 0x1b844f7891080ab 0xe4c2ca8055008a 0x9c00380290006) (w 0x94401c4045800a 0x263436c80030636 0x198437386f90e62 0xf8c29185b7008a))) (q (q (w 0xa40138005072e 0x9e061828e800b 0x1607e8007000a 0xc2c05381ed073d) (w 0x1e002805104fe 0x77403984f500b1 0x1ab419c8229012a 0xcd427783990ba2)) (q (w 0x1340b38075057e 0xae2003c005000e 0xcac017402989de 0x38c021402f800a) (w 0x1e003802e8073 0xbe1bf84ef01bd 0x1bba021c4ef0009 0x11637686f101ae)))) (q (q (q (w 0x14003802f0119 0x19c51e878080a3 0x59c00a80450d5a 0x14401783e30b6e) (w 0x5600280070086 0x13bc35680850671 0x56002802f002a 0x93a017c0cf04b5)) (q (w 0x6431d86b1046e 0x1d4003808c808b 0x1a8c01786b080a3 0x10c02882c302ce) (w 0x233a017c00700ea 0x427780df0686 0x5401780c1000a 0x1ac43c786a08003))) (q (q (w 0x1a8c00c86ad0c76 0x16c00283e10b1a 0x1400084ef0cae 0x1ab2000c02f000e) (w 0x1427780078082 0x25ea00ac07502ce 0xbe1bf809b0086 0x51435584e10d59)) (q (w 0x1424077803300f2 0x1061f1876507c2 0x104333844f0e6d 0x26c0e183930b82) (w 0x400a802f0152 0xbe05880158086 0x10600280190191 0x112017c02f0002)))))) (q (q (q (q (q (w 0x108c01440438496 0x1040028015005e 0x1e4407e80030002 0x161a0809d0003) (w 0x8a4271806106c5 0x560018001012a 0x1e92002c0750009 0x2e4123828302c6)) (q (w 0x5400080c5000a 0x26a014c04d000b 0xbe0028091033a 0xe404c800f02c5) (w 0x54031802f0286 0x1600280010052 0x2040778033002d 0x195c1f083e90a12))) (q (q (w 0x1dc05f828302ca 0xc00080050152 0x2d40a98584800b 0xd0449780ae801f) (w 0x4002807b001e 0x607e8005004e 0x8a405d82130a7a 0x3e1298000800b)) (q (w 0x1aaa00ac1ef0129 0x724008803500ba 0xf8c3d883930b82 0x160028014802f) (w 0xdfc0d3800b001d 0xca418b80e08017 0x218401d84bf0aee 0xd40d886a30a02)))) (q (q (q (w 0x4400b81c9046a 0x1ec41c985c10a7a 0x195c12982ed07c6 0x422c800b0006) (w 0x140b3800702ce 0x4042853c800b 0x72002c003000a 0x1e353867109b2)) (q (w 0xa940d7831b0639 0x38c462823502ce 0x1cd435180070d62 0xec3c3884f0522) (w 0x195c29e800d0066 0x116433886a70d56 0xe4c2e0800506fe 0x1600083e30f62))) (q (q (w 0x9ac18789bf0e45 0x13841a78559035a 0x1e01983e30eca 0x1ab400681c90f0e) (w 0x1a9c35586570ebe 0xc00080050ce2 0x1a8c1ab88c4800b 0x1140d387350d4a)) (q (w 0x7240198787109e 0x1a9c32b86b1001a 0xe4c2c685530ce2 0x2a41bf800107c2) (w 0x116402e400b800a 0x1aac353867109b2 0x1a005c00b0002 0x1ab4355875f0392))))) (q (q (q (q (w 0x2a407783070d42 0x41cb8523000a 0x2002c6570016 0x1e1c3538671001a) (w 0x12401b86570002 0x7140d94005800a 0x2464103805e800f 0x188a005c15b012e)) (q (w 0x2c002401586b6 0xe5c05082f88017 0xa60e48027807e 0x4401a801d0dbd) (w 0x7242a085c1004e 0x41cb83930a7a 0x1364005800508b2 0x1b405b8082803b))) (q (q (w 0x3ac0a880d4805f 0x4c4b6826f00a6 0x429e81c9004e 0x292009c005003a) (w 0xe4c2e081c9006a 0x2c2ac8666803b 0x4c28c80010392 0xd600988db004f)) (q (w 0x11c41ba81610579 0x22cc3a48125061e 0x175c3fc86170ab2 0xd641c986350b82) (w 0x9c33080350cda 0xdfc00986670392 0x52005c0010016 0x2f421e40138052)))) (q (q (q (w 0x1384227808b0036 0x188c01982f30832 0x44052800d0dbe 0x15042e085390112) (w 0xe5c1c9839900e2 0x400280130096 0x1522006c4d90016 0x1b8429e806b06c2)) (q (w 0x19d437286d91036 0x400280290db6 0x12006c00d0016 0x2802009c0010026) (w 0x7436f88b309de 0xe4c2a085c10022 0x2c0008013072e 0xd6c30b400d801a))) (q (q (w 0x87a008c00d000a 0xd3c2ac82f1011e 0xe5c1cc85390c2e 0x72400886670832) (w 0x2c006865d0cd2 0x5ca005c0050002 0xc002800b125e 0x2e04982da800b)) (q (w 0x360028503001d 0x3403f800b04a5 0x12005c0050002 0x2a006c00b0eaa) (w 0xc002800d01b6 0x1874005c0c7000b 0x460028270801b 0x4408e83cf0b39)))))))) (q (q (q (q (w 0x13c400680050656 0x407c82528023 0x116400b4013800a 0x4e26c80130002) (w 0x14f418f85e905bd 0x21ec381837906ee 0x1a9c35286a30d62 0x4400980010ce2)) (q (w 0x8a008c005018e 0x1ac41f080070f3a 0x19c435386a50d42 0x1ac411b853c800f) (w 0x400c863b09de 0xc00280c70022 0x3402380f28023 0x1ebc33783230c06))) (q (q (w 0x3a009c0010d4a 0x34002832b0042 0x3bc0178300802b 0x2200bc6710f0e) (w 0x1f4459837708ee 0x5c01282c500d6 0x108c00680050762 0x1ab4353867109b2)) (q (w 0xe4c2e086ab0d46 0x1a941f085090002 0x2600a80130022 0x204032802d0055) (w 0x15c01e83010386 0x7c31d80b30246 0xde41878031008e 0xabc43d87030c06)))) (q (q (w 0x1a9435886a3000e 0xe4c1cb86710d4e 0x1400080150012 0xc0058657001a) (w 0x10a004c4ef000f 0x1c00480010392 0x600280c70006 0xc000804f001d)) (q (w 0x30c04382008007 0x3400280010006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h95 h96 h107 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2458 u64 64),Z3900⟩,⟨Z512,(R u67 Z1791 67),Z2778,Z4011⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1984 u55 55),Z3328,Z4142⟩,⟨(R (R Z1074 u69 69) u81 81),(R u107 Z2256 107),Z3696,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u67 Z176 67),(R (R Z1495 u95 95) u125 125),Z2525,(R Z3926 u12 12)⟩,⟨(R Z614 u92 92),(R u98 Z1841 98),Z2912,(R Z4038 u27 27)⟩,⟨Z812,(R u56 Z2028 56),Z3465,Z812⟩,⟨(R u82 Z1115 82),(R (R Z2326 u111 111) u125 125),Z3764,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z323 u3 3),Z1536,(R (R Z2619 u55 55) u59 59),Z3949⟩,⟨Z648,(R (R Z1903 u69 69) u97 97),(R u60 Z2968 60),Z4060⟩,⟨(R u82 Z914 82),(R u107 Z2093 107),Z3543,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2354,Z3826,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z401,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3972⟩,⟨Z719,(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64),Z4109⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3633,(R u82 Z1008 82)⟩,⟨(R (R Z1256 u26 26) u27 27),Z2375,Z3866,(R (R Z1256 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1447,(R u128 Z2475 128),Z3906⟩,⟨(R u107 Z545 107),(R u34 Z1801 34),(R Z2800 u120 120),Z4020⟩,⟨Z781,(R (R Z2008 u111 111) u119 119),Z3337,Z4148⟩,⟨(R u18 Z1083 18),(R Z2275 u124 124),Z3735,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1500,Z2541,(R Z3932 u12 12)⟩,⟨Z618,Z1866,(R (R Z2934 u59 59) u61 61),(R Z4043 u27 27)⟩,⟨Z821,Z2041,Z3491,Z821⟩,⟨Z1130,Z2331,Z3784,Z1130⟩⟩,⟨⟨Z335,(R u32 (R u28 Z1617 28) 32),(R (R Z2645 u119 119) u123 123),Z3954⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 Z1910 34),Z2998,Z4083⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),(R u34 Z2119 34),Z3591,(R (R (R Z941 u3 3) u20 20) u27 27)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2359,Z3831,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z405,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2748 u119 119) u125 125),Z3976⟩,⟨Z724,(R u98 Z1950 98),(R u128 Z3217 128),Z4125⟩,⟨Z1025,(R u107 Z2205 107),Z3642,Z1025⟩,⟨Z1268,Z2379,Z3875,Z1268⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1464,(R u128 Z2480 128),Z3915⟩,⟨(R u67 Z555 67),(R u98 Z1826 98),(R u56 Z2871 56),Z4026⟩,⟨(R u32 Z791 32),Z2013,Z3385,Z4157⟩,⟨(R u18 Z1094 18),Z2294,Z3745,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1509,(R u34 (R u18 Z2561 18) 34),(R Z3937 u12 12)⟩,⟨Z630,Z1875,Z2948,(R Z4049 u27 27)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2052,Z3500,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2337,Z3791,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u67 Z345 67),(R u34 (R u1 Z1663 1) 34),(R u56 Z2653 56),Z3960⟩,⟨Z694,(R u34 Z1918 34),(R u60 (R u28 Z3086 28) 60),Z4093⟩,⟨(R u67 Z951 67),(R u34 Z2132 34),Z3613,(R u67 Z951 67)⟩,⟨Z1211,Z2364,Z3837,Z1211⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1770 u3 3) u43 43),Z2753,(R Z3983 u27 27)⟩,⟨(R Z749 u31 31),Z1965,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z4132⟩,⟨Z1043,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3663,Z1043⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z2392 63),Z3882,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1473 u31 31) u61 61),Z2499,(R Z3920 u12 12)⟩,⟨Z606,(R u98 Z1836 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4031⟩,⟨Z805,(R u56 Z2019 56),Z3452,Z805⟩,⟨(R u82 Z1108 82),(R Z2302 u61 61),Z3760,(R u82 Z1108 82)⟩⟩,⟨⟨Z310,Z1532,(R u98 (R u82 Z2587 82) 98),Z3943⟩,⟨Z634,Z1886,(R (R Z2961 u123 123) u125 125),Z4056⟩,⟨(R u82 Z907 82),Z2083,Z3538,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2343,Z3808,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z386,(R u34 Z1719 34),Z2700,Z3965⟩,⟨Z703,(R u98 Z1936 98),Z3177,Z4105⟩,⟨(R u67 Z962 67),(R u98 Z2148 98),Z3618,(R u67 Z962 67)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2369,Z3860,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z497,(R u107 Z1780 107),Z2761,Z3999⟩,⟨Z761,Z1976,Z3321,Z4136⟩,⟨Z1053,(R u60 Z2240 60),Z3680,Z1053⟩,⟨(R u82 Z1331 82),Z2435,Z3886,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1391 u92 92) u123 123),(R Z2459 u64 64),(R Z3901 u27 27)⟩,⟨(R (R (R (R Z536 u3 3) u12 12) u27 27) u43 43),(R u107 (R u67 Z1792 67) 107),Z2787,Z4015⟩,⟨(R (R Z776 u95 95) u111 111),Z1985,Z3331,Z4143⟩,⟨Z1076,(R u107 Z2258 107),Z3697,Z1076⟩⟩,⟨⟨Z185,(R (R Z1496 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),(R Z3928 u12 12)⟩,⟨(R Z615 u92 92),Z1850,Z2922,(R Z4040 u27 27)⟩,⟨Z814,(R u56 Z2031 56),Z3467,Z814⟩,⟨(R u82 Z1120 82),(R (R Z2328 u111 111) u125 125),Z3765,(R u82 Z1120 82)⟩⟩,⟨⟨(R u67 Z331 67),Z1545,(R (R Z2620 u55 55) u59 59),Z3951⟩,⟨Z654,(R (R Z1904 u69 69) u97 97),(R u60 Z2977 60),Z4062⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u107 Z2102 107),Z3553,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1182,Z2356,Z3828,Z1182⟩⟩,⟨⟨Z402,(R u98 Z1739 98),Z2736,Z3973⟩,⟨Z721,(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64),Z4111⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3635,(R u82 Z1009 82)⟩,⟨(R (R Z1259 u26 26) u27 27),Z2376,Z3868,(R (R Z1259 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1452,(R u128 Z2477 128),Z3908⟩,⟨(R u67 Z546 67),(R u34 Z1810 34),(R Z2801 u120 120),Z4022⟩,⟨(R u32 Z785 32),(R (R Z2009 u111 111) u119 119),Z3339,Z4151⟩,⟨(R u18 Z1087 18),Z2276,Z3738,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),(R Z3933 u12 12)⟩,⟨Z621,Z1867,(R (R Z2935 u59 59) u61 61),(R Z4044 u27 27)⟩,⟨(R Z829 u96 96),Z2042,Z3495,(R Z829 u96 96)⟩,⟨Z1132,Z2332,Z3786,Z1132⟩⟩,⟨⟨Z336,(R u32 (R u28 Z1618 28) 32),(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 Z1911 34),(R Z3015 u124 124),Z4085⟩,⟨Z948,(R u34 Z2122 34),Z3594,Z948⟩,⟨(R u56 Z1192 56),Z2361,Z3832,(R u56 Z1192 56)⟩⟩,⟨⟨(R u1 Z415 1),Z1746,(R (R Z2750 u119 119) u125 125),Z3978⟩,⟨Z735,Z1955,(R Z3228 u125 125),Z4126⟩,⟨Z1032,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3644,Z1032⟩,⟨Z1274,Z2380,Z3879,Z1274⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1469 u31 31) u61 61),(R u128 Z2481 128),Z3917⟩,⟨(R u107 (R u67 Z556 67) 107),(R u98 Z1827 98),(R u56 Z2872 56),Z4027⟩,⟨(R u32 Z793 32),(R u56 Z2014 56),Z3395,Z4159⟩,⟨(R u18 Z1095 18),(R Z2297 u61 61),Z3756,(R u18 Z1095 18)⟩⟩,⟨⟨Z300,Z1510,(R u98 (R u82 Z2577 82) 98),(R Z3939 u12 12)⟩,⟨Z631,Z1877,Z2958,Z4051⟩,⟨(R u18 (R u1 Z840 1) 18),Z2055,Z3521,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2339,Z3801,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z346,(R u34 (R u1 Z1666 1) 34),(R u60 Z2655 60),Z3961⟩,⟨Z695,(R u34 Z1922 34),(R u60 (R u28 Z3087 28) 60),Z4097⟩,⟨Z952,(R u34 Z2134 34),Z3614,Z952⟩,⟨Z1214,Z2365,Z3848,Z1214⟩⟩,⟨⟨(R u1 Z423 1),(R u107 Z1777 107),(R u56 Z2755 56),Z3985⟩,⟨Z751,Z1969,Z3317,Z4133⟩,⟨Z1044,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3665,Z1044⟩,⟨(R u82 Z1319 82),(R u63 Z2396 63),Z3883,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1478,Z2511,(R Z3922 u12 12)⟩,⟨Z609,(R u98 Z1837 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4033⟩,⟨Z807,Z2020,Z3456,Z807⟩,⟨(R u82 Z1109 82),Z2320,Z3761,(R u82 Z1109 82)⟩⟩,⟨⟨Z314,Z1533,Z2594,(R Z3944 u27 27)⟩,⟨Z637,Z1892,(R (R Z2964 u123 123) u125 125),Z4057⟩,⟨(R u82 Z909 82),(R Z2086 u43 43),Z3539,(R u82 Z909 82)⟩,⟨(R Z1178 u119 119),Z2344,Z3813,(R Z1178 u119 119)⟩⟩,⟨⟨Z389,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3967⟩,⟨Z704,(R u98 Z1937 98),Z3197,Z4106⟩,⟨(R u67 Z963 67),(R u98 Z2151 98),Z3619,(R u67 Z963 67)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2370,Z3861,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z498,(R u107 (R u67 Z1781 67) 107),Z2762,Z4002⟩,⟨(R Z772 u111 111),(R Z1979 u55 55),Z3323,Z4138⟩,⟨Z1058,(R u107 Z2250 107),Z3682,Z1058⟩,⟨(R u82 Z1334 82),Z2446,(R Z3895 u12 12),(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2460 u64 64),Z3902⟩,⟨(R u67 Z543 67),Z1799,Z2788,(R Z4017 u27 27)⟩,⟨Z777,(R (R Z2005 u111 111) u119 119),Z3333,Z4144⟩,⟨(R u18 Z1077 18),Z2262,Z3703,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1497 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),(R Z3930 u12 12)⟩,⟨(R Z616 u92 92),Z1852,Z2932,(R Z4041 u27 27)⟩,⟨Z816,Z2033,Z3488,Z816⟩,⟨(R u82 Z1121 82),Z2329,Z3773,(R u82 Z1121 82)⟩⟩,⟨⟨(R u67 Z332 67),Z1546,(R (R Z2641 u119 119) u123 123),Z3952⟩,⟨Z660,Z1905,(R Z2990 u26 26),Z4064⟩,⟨Z917,(R (R Z2115 u73 73) u97 97),Z3559,Z917⟩,⟨(R u32 Z1184 32),Z2357,Z3829,(R u32 Z1184 32)⟩⟩,⟨⟨Z403,(R u98 Z1740 98),Z2745,Z3974⟩,⟨Z722,(R u98 Z1948 98),(R u128 Z3215 128),Z4113⟩,⟨(R u82 Z1012 82),(R u107 Z2198 107),Z3639,(R u82 Z1012 82)⟩,⟨Z1262,Z2377,Z3873,Z1262⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1453,(R u128 Z2478 128),Z3909⟩,⟨(R u107 (R u67 Z547 67) 107),(R u34 Z1811 34),(R Z2802 u120 120),Z4024⟩,⟨Z786,(R (R Z2010 u111 111) u119 119),Z3341,Z4152⟩,⟨(R u18 Z1088 18),Z2281,Z3739,(R u18 Z1088 18)⟩⟩,⟨⟨Z288,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),(R Z3934 u12 12)⟩,⟨Z622,Z1868,(R (R Z2938 u59 59) u61 61),(R Z4045 u27 27)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2044,Z3496,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1141,Z2333,Z3787,Z1141⟩⟩,⟨⟨(R u67 Z343 67),(R u32 (R u28 Z1623 28) 32),Z2647,Z3956⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 Z1916 34),(R Z3017 u124 124),Z4088⟩,⟨(R u67 Z949 67),(R u34 Z2128 34),Z3595,(R u67 Z949 67)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2362,Z3833,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u1 Z417 1),Z1752,(R Z2751 u125 125),Z3980⟩,⟨(R Z747 u31 31),Z1958,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4127⟩,⟨Z1037,(R (R u107 Z2218 107) u111 111),Z3649,Z1037⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z2385 63),Z3880,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1470 u31 31) u61 61),(R Z2483 u111 111),(R Z3918 u12 12)⟩,⟨(R u107 Z557 107),(R u98 Z1828 98),(R u56 Z2875 56),Z4028⟩,⟨(R u32 Z797 32),Z2016,Z3424,Z4161⟩,⟨(R u82 Z1103 82),(R Z2299 u61 61),Z3758,(R u82 Z1103 82)⟩⟩,⟨⟨Z308,(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3940⟩,⟨Z632,Z1880,(R (R Z2959 u123 123) u125 125),Z4053⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z2064,Z3524,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2341,Z3803,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1668 1) 34),(R u60 (R u56 Z2664 56) 60),Z3963⟩,⟨Z701,(R u34 Z1924 34),(R u60 (R u28 Z3091 28) 60),Z4101⟩,⟨(R u67 Z960 67),(R u34 Z2137 34),Z3615,(R u67 Z960 67)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2367,Z3854,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z1778,(R u56 Z2756 56),Z3993⟩,⟨Z752,Z1971,Z3318,Z4134⟩,⟨Z1046,Z2223,Z3668,Z1046⟩,⟨(R u82 Z1322 82),(R u63 Z2398 63),Z3884,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1481,Z2512,(R (R Z3923 u12 12) u27 27)⟩,⟨(R Z612 u92 92),(R u98 Z1839 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z4034 u27 27)⟩,⟨Z808,(R u56 Z2021 56),Z3460,Z808⟩,⟨(R u82 Z1113 82),(R (R Z2323 u111 111) u125 125),Z3762,(R u82 Z1113 82)⟩⟩,⟨⟨Z315,Z1534,(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨Z638,(R (R Z1900 u69 69) u97 97),Z2965,Z4058⟩,⟨(R u82 Z910 82),(R Z2088 u43 43),Z3540,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2345,Z3817,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z392,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3969⟩,⟨Z707,(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64),Z4107⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3620,(R u82 Z997 82)⟩,⟨Z1235,Z2371,Z3862,Z1235⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u107 Z1789 107),(R u56 Z2767 56),Z4005⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1982 u55 55),Z3325,Z4140⟩,⟨Z1064,(R u107 Z2253 107),Z3684,Z1064⟩,⟨(R (R Z1388 u92 92) u95 95),Z2448,Z3896,(R (R Z1388 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1393 u95 95) u123 123),(R u128 Z2473 128),Z3904⟩,⟨Z544,(R u34 Z1800 34),Z2789,Z4018⟩,⟨(R u32 Z780 32),(R Z2006 u111 111),Z3335,Z4147⟩,⟨(R u18 Z1081 18),Z2267,Z3733,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1499 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),(R Z3931 u12 12)⟩,⟨(R Z617 u92 92),Z1854,(R (R Z2933 u59 59) u61 61),(R Z4042 u27 27)⟩,⟨Z818,Z2039,Z3489,Z818⟩,⟨Z1129,Z2330,Z3774,Z1129⟩⟩,⟨⟨(R u67 Z333 67),(R Z1548 u96 96),(R (R Z2642 u119 119) u123 123),Z3953⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z1906 34),Z2997,Z4079⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2117,Z3589,(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨(R u32 Z1190 32),Z2358,Z3830,(R u32 Z1190 32)⟩⟩,⟨⟨Z404,(R u98 Z1742 98),(R (R Z2747 u119 119) u125 125),Z3975⟩,⟨Z723,(R u98 Z1949 98),(R u128 Z3216 128),Z4124⟩,⟨Z1023,(R u107 Z2200 107),Z3641,Z1023⟩,⟨Z1265,Z2378,Z3874,Z1265⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1455,Z2479,Z3911⟩,⟨(R u107 Z548 107),(R u34 Z1813 34),(R Z2805 u120 120),Z4025⟩,⟨(R u32 Z787 32),Z2011,Z3384,Z4153⟩,⟨(R u18 Z1089 18),Z2285,Z3741,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),(R Z3935 u12 12)⟩,⟨Z628,Z1874,Z2946,(R Z4047 u27 27)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2046,Z3498,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2335,Z3789,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u67 Z344 67),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u60 (R u56 Z2652 56) 60),Z3958⟩,⟨Z671,(R u34 Z1917 34),(R u60 Z3085 60),Z4091⟩,⟨Z950,(R u34 Z2131 34),Z3596,Z950⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2363,Z3835,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1768 u3 3) u43 43),(R (R Z2752 u119 119) u125 125),Z3981⟩,⟨(R Z748 u31 31),Z1962,(R u128 (R u127 Z3293 127) 128),Z4128⟩,⟨Z1038,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3661,Z1038⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z2390 63),Z3881,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1471 u31 31) u61 61),Z2488,(R Z3919 u12 12)⟩,⟨(R u107 (R u67 Z558 67) 107),(R u98 Z1829 98),(R u56 Z2878 56),Z4029⟩,⟨Z804,(R u56 Z2017 56),Z3451,Z4166⟩,⟨(R u82 Z1107 82),(R Z2300 u61 61),Z3759,(R u82 Z1107 82)⟩⟩,⟨⟨Z309,(R u32 Z1516 32),(R u98 (R u82 Z2586 82) 98),Z3941⟩,⟨Z633,Z1881,(R (R Z2960 u123 123) u125 125),Z4055⟩,⟨(R u82 Z906 82),Z2070,Z3536,(R u82 Z906 82)⟩,⟨Z1158,Z2342,Z3806,Z1158⟩⟩,⟨⟨Z378,(R u34 (R u1 Z1669 1) 34),(R (R Z2699 u120 120) u124 124),(R Z3964 u27 27)⟩,⟨Z702,(R u98 Z1932 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4104⟩,⟨Z961,(R u98 Z2145 98),Z3617,Z961⟩,⟨(R (R Z1232 u96 96) u120 120),Z2368,Z3858,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z426 1),(R u67 Z1779 67),(R u56 Z2757 56),Z3997⟩,⟨Z755,Z1973,Z3319,Z4135⟩,⟨Z1051,(R u60 Z2235 60),Z3670,Z1051⟩,⟨(R u82 Z1323 82),(R u63 Z2402 63),Z3885,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1490,Z2513,(R Z3924 u12 12)⟩,⟨Z613,(R u98 Z1840 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z4036 u27 27)⟩,⟨Z810,(R u56 Z2025 56),Z3462,Z810⟩,⟨(R u82 Z1114 82),(R (R Z2325 u111 111) u125 125),Z3763,(R u82 Z1114 82)⟩⟩,⟨⟨Z320,Z1535,(R (R Z2616 u55 55) u59 59),Z3947⟩,⟨Z647,(R (R Z1901 u69 69) u97 97),(R u60 Z2966 60),Z4059⟩,⟨(R u82 Z912 82),(R u107 Z2091 107),Z3542,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2351,Z3823,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3971⟩,⟨Z715,(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64),Z4108⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3632,(R u82 Z1000 82)⟩,⟨Z1254,Z2374,Z3863,Z1254⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u107 (R u67 Z1790 67) 107),(R u56 Z2768 56),Z4007⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1983 u55 55),Z3327,Z4141⟩,⟨(R (R Z1070 u69 69) u81 81),(R u107 Z2254 107),Z3686,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2456 u64 64),Z3897,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
