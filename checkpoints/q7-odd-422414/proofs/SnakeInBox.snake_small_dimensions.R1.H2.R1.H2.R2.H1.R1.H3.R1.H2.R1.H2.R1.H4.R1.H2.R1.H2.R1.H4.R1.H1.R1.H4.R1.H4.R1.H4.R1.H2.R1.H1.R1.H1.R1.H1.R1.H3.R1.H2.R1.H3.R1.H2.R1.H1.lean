import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2523274 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7583703087) (lf 66526963769429) (lf 3539287)) (node (lf 11745222791) (lf 101167352135830) (lf 15705358563) (lf 133050571571216)) (node (lf 12550643867) (lf 47834057990151) (lf 1990771) (lf 136353267253326)) (node (lf 12416589993) (lf 6510207049) (lf 3383707) (lf 12416589993))) (node (node (lf 13355835527) (lf 1080961228892078224) (lf 136904298930329) (lf 3408231)) (node (lf 12013707411) (lf 136901614297257) (lf 66527500755017) (lf 1245208)) (node (lf 1269903) (lf 598087) (lf 1675405039931916340) (lf 1785946)) (node (lf 96218878664843) (lf 50033618214931) (lf 3244331) (lf 96218878664843))) (node (node (lf 11476770955) (lf 837769598330101906) (lf 14698504347) (lf 3424627)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 1925227) (lf 123156980039726)) (node (lf 1482925) (lf 113813212455051) (lf 136905641107641) (lf 136355548954736)) (node (lf 3288702989) (lf 5973385237) (lf 3391803) (lf 3288702989))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 6510338139) (lf 3441023)) (node (lf 118209782145159) (lf 103916332482716) (lf 132507057873069) (lf 117660227125306)) (node (lf 127005875364007) (lf 15906480331) (lf 25636634718) (lf 127005875364007)) (node (lf 1360113478899417102) (lf 12617969311018801217558) (lf 3342661) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 7583703057) (lf 66526963769369) (lf 3473755)) (node (lf 7600842263877932630150) (lf 3825655861) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 14698111123) (lf 118211393167559) (lf 1666395641519685682) (lf 126458199326806)) (node (lf 15637881001) (lf 7584096333) (lf 3375389) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 32439284424723) (lf 9150593986187708924056) (lf 3539303)) (node (lf 14161207443) (lf 833265998702641304) (lf 136905372803303) (lf 117658213859356)) (node (lf 1286289) (lf 14564270279) (lf 136905641074869) (lf 133055940280416)) (node (lf 129205167055019) (lf 118211795902611) (lf 3457327) (lf 129205167055019))) (node (node (lf 13624270987) (lf 4094074931) (lf 53332555817037) (lf 3342709)) (node (lf 10268893331) (lf 12550824107) (lf 1630361895557480490) (lf 102266795671606)) (node (lf 56628540153895) (lf 129206509461643) (lf 136905573990584) (lf 2031736)) (node (lf 12684992683) (lf 16443416787) (lf 3350935) (lf 12684992683))) (node (node (lf 9731956875) (lf 31339772698647) (lf 6376087631) (lf 83572547584016)) (node (lf 12416393367) (lf 175930450870328) (lf 130307833036972) (lf 128655343566906)) (node (lf 1035923583082487942) (lf 15906480269) (lf 1056881) (lf 1035923583082487942)) (node (lf 97318524510351) (lf 119311441748119) (lf 3293515) (lf 97318524510351)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 123709622509769) (lf 3375457)) (node (lf 11879456911) (lf 66524279136281) (lf 128108608643271) (lf 117657945423896)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 16443662515) (lf 136353804124246)) (node (lf 58827026571307) (lf 6510157841) (lf 3178789) (lf 58827026571307))) (node (node (lf 900812294652502150) (lf 11289920813158069854226) (lf 12765570287955624935450) (lf 3457387)) (node (lf 7748434236364146507923) (lf 1116994424494424216) (lf 136904835915945) (lf 131951865233436)) (node (lf 1843345) (lf 15638012041) (lf 2039929) (lf 131956831289446)) (node (lf 1053937981860438154) (lf 1089990970954121427) (lf 3326259) (lf 1053937981860438154))) (node (node (lf 7453250302387237781643) (lf 7852204085) (lf 121510733455517) (lf 3449251)) (node (lf 14429659287) (lf 1548349) (lf 15772442795) (lf 123157516910646)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 1990891) (lf 56628540137479)) (node (lf 15906250925) (lf 14564368533) (lf 3473729) (lf 15906250925))) (node (node (lf 96216999387271) (lf 1396146674501730326) (lf 15101305049) (lf 102264245534736)) (node (lf 14564139161) (lf 178126521466952) (lf 62129722695729) (lf 1523770)) (node (lf 3825541159) (lf 12322848423038629232654) (lf 3293443) (lf 3825541159)) (node (lf 96768768688294) (lf 972895731106496662) (lf 3490127) (lf 96768768688294)))) (node (node (node (lf 11208302727) (lf 132503030800529) (lf 136903762043033) (lf 3539297)) (node (lf 1812127763) (lf 8120639529) (lf 127558852591782) (lf 128653061865496)) (node (lf 10537361549) (lf 1035945575865450695) (lf 2007157) (lf 128657491050586)) (node (lf 58827026554891) (lf 1728595) (lf 3309861) (lf 58827026554891))) (node (node (lf 5033287691) (lf 102816485367955) (lf 121510733439131) (lf 3285391)) (node (lf 954862087250813074) (lf 32439015923739) (lf 1117024664621465800) (lf 100067235512366)) (node (lf 123155772539024) (lf 12175256455500821782538) (lf 13872528070710125068344) (lf 131957099724906)) (node (lf 3288703019) (lf 1089990970954113170) (lf 3473719) (lf 3288703019))) (node (node (lf 95118293049483) (lf 12685090997) (lf 1008927827197329612) (lf 3416479)) (node (lf 118209782145171) (lf 103916399665309) (lf 62129722712141) (lf 133053121708086)) (node (lf 127005338443943) (lf 761933) (lf 1925307) (lf 127005338443943)) (node (lf 1433647) (lf 1761367) (lf 3178821) (lf 1433647))) (node (node (lf 113811198713999) (lf 101717107859607) (lf 194620672491619) (lf 123154966773776)) (node (lf 50031738707987) (lf 14228750536) (lf 16175169768) (lf 126457662455886)) (node (lf 11879653543) (lf 13893189774) (lf 3449251) (lf 11879653543)) (node (lf 1450033) (lf 1777753) (lf 3408215) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 53332287332377) (lf 3359067)) (node (lf 13892706439) (lf 101167352037526) (lf 16242229475) (lf 136349106503696)) (node (lf 14698127515) (lf 56630687883271) (lf 64329148424243) (lf 1687630)) (node (lf 11879653513) (lf 7584096335) (lf 3293455) (lf 11879653513))) (node (node (lf 11208417415) (lf 1466419) (lf 136903761928345) (lf 3424615)) (node (lf 14161191059) (lf 136901614297241) (lf 66527500754985) (lf 100066027552796)) (node (lf 1237135) (lf 7047028807) (lf 136905641320661) (lf 126458870415456)) (node (lf 129204361732267) (lf 63227757748243) (lf 3359023) (lf 129204361732267))) (node (node (lf 13624254603) (lf 1089971177462849682) (lf 990912328639266970) (lf 3506547)) (node (lf 47832446984211) (lf 12685107379) (lf 1630362445917470794) (lf 131953073193006)) (node (lf 12081004712) (lf 120410282221707) (lf 136904835801273) (lf 1966192)) (node (lf 7315267629) (lf 7852499029) (lf 3473723) (lf 7315267629))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 6510338135) (lf 3473791)) (node (lf 7896026202252887867526) (lf 4094107697) (lf 132507057627309) (lf 119859250413626)) (node (lf 127005338427527) (lf 13758980237) (lf 8658034801) (lf 127005338427527)) (node (lf 1360113478899384334) (lf 12617996333166656798742) (lf 3162439) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3490139)) (node (lf 1187857) (lf 3825655849) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 12550627467) (lf 127007486189767) (lf 1666395090623021106) (lf 128657222615126)) (node (lf 15637749897) (lf 6510190609) (lf 3391773) (lf 15637749897))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 51133398212635) (lf 3211625)) (node (lf 12013756563) (lf 1116994424628740264) (lf 132506789404873) (lf 123155772080156)) (node (lf 1843357) (lf 15638012103) (lf 136355885498580) (lf 136354475212896)) (node (lf 129204361715851) (lf 133605361377491) (lf 3522863) (lf 129204361715851))) (node (node (lf 11476885643) (lf 7852171315) (lf 53332555816989) (lf 3252619)) (node (lf 118207768879251) (lf 12550824091) (lf 15906726091) (lf 113261912113206)) (node (lf 30239724199943) (lf 1053962173398221003) (lf 1121530463204868280) (lf 30239724199943)) (node (lf 15906218155) (lf 14295916693) (lf 3375425) (lf 15906218155))) (node (node (lf 96216999387275) (lf 30239992635415) (lf 6376054863) (lf 85771570872336)) (node (lf 14563877015) (lf 175930450870320) (lf 131957301805228) (lf 131953878499386)) (node (lf 1035927981128999046) (lf 1062970472097464460) (lf 1056865) (lf 1035927981128999046)) (node (lf 97318524477583) (lf 119311441649815) (lf 3342667) (lf 97318524477583)))) (node (node (node (lf 2617434119) (lf 132503030849705) (lf 136904298930391) (lf 3440993)) (node (lf 11879456909) (lf 3825639449) (lf 128108608413863) (lf 119856968712216)) (node (lf 1286173) (lf 118211393151111) (lf 16309313747) (lf 1753174)) (node (lf 58827831877675) (lf 7583899665) (lf 3195173) (lf 58827831877675))) (node (node (lf 1138699) (lf 102816619602099) (lf 12765570287405265141786) (lf 3178861)) (node (lf 99516339626131) (lf 1531963) (lf 136905372803273) (lf 133051376877596)) (node (lf 10537345169) (lf 1044953874296258696) (lf 66528306077785) (lf 133056342933606)) (node (lf 1053944578930204810) (lf 981902380739747986) (lf 3359031) (lf 1053944578930204810))) (node (node (lf 1155085) (lf 12416622771) (lf 121510733389981) (lf 3539321)) (node (lf 118209782161559) (lf 4094124085) (lf 15772246187) (lf 126456051843126)) (node (lf 10847144907794660253702) (lf 1679437) (lf 1990875) (lf 10847144907794660253702)) (node (lf 15906349229) (lf 16443482325) (lf 3506497) (lf 15906349229))) (node (node (lf 113809185431687) (lf 1396146124410372118) (lf 15101296856) (lf 113259361976336)) (node (lf 7969822186296669536392) (lf 1679561) (lf 7584161841) (lf 117661569302606)) (node (lf 3825606697) (lf 113813078204559) (lf 3326211) (lf 3825606697)) (node (lf 96768768688270) (lf 118761685926038) (lf 3539279) (lf 96768768688270)))) (node (node (node (lf 13355786375) (lf 797232803100295312) (lf 136904298930389) (lf 3162467)) (node (lf 3422740499) (lf 8120639513) (lf 127008761233574) (lf 131951596797976)) (node (lf 14832345243) (lf 963883583378350214) (lf 66528306159701) (lf 131956025983066)) (node (lf 10994736874783114616842) (lf 50033618231379) (lf 3326245) (lf 10994736874783114616842))) (node (node (lf 2885902347) (lf 102816619585683) (lf 14832853195) (lf 3375473)) (node (lf 954862087519273109) (lf 1414163272303001642) (lf 1080992019110232232) (lf 113261375242286)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 13872528070709319761976) (lf 136355146301546)) (node (lf 4094009387) (lf 5973385299) (lf 3506487) (lf 4094009387))) (node (node (lf 774704907479523466) (lf 12416622741) (lf 1008927827197329564) (lf 3359103)) (node (lf 12282159239) (lf 103916399599773) (lf 1639370194860736556) (lf 136351656640566)) (node (lf 100616656707719) (lf 893005) (lf 1794235) (lf 100616656707719)) (node (lf 26941189349391) (lf 12617996333166656897094) (lf 3195205) (lf 26941189349391))) (node (node (lf 11745222795) (lf 100617327796375) (lf 194621209362531) (lf 126453501706256)) (node (lf 50031738707979) (lf 1630279) (lf 16175169712) (lf 128656685744206)) (node (lf 12416524455) (lf 13893157006) (lf 3482023) (lf 12416524455)) (node (lf 3288719405) (lf 66526963769431) (lf 3424599) (lf 3288719405))))) (node (node (node (node (lf 1204359) (lf 7583703085) (lf 66526426865689) (lf 3391835)) (node (lf 113811198697607) (lf 100617260679318) (lf 16242262243) (lf 1179664)) (node (lf 102814874558603) (lf 12027664488512367419398) (lf 1666395641519816786) (lf 119861129461846)) (node (lf 15637815465) (lf 6510206993) (lf 3162391) (lf 15637815465))) (node (node (lf 13355901063) (lf 63225610018867) (lf 8265118743802991411352) (lf 3457383)) (node (lf 10403111059) (lf 136901614280857) (lf 13282160193960348811304) (lf 102265050841116)) (node (lf 10335993998) (lf 729161) (lf 136905641320629) (lf 128657893703776)) (node (lf 102815948431499) (lf 120410953392339) (lf 3408175) (lf 102815948431499))) (node (node (lf 10403045515) (lf 1089973376486105234) (lf 1810525) (lf 3277173)) (node (lf 47832446984199) (lf 12685107371) (lf 1630362445917470762) (lf 136351119769646)) (node (lf 1368103) (lf 129207314800843) (lf 136905574121688) (lf 136355683172466)) (node (lf 7315365933) (lf 14564368595) (lf 3506491) (lf 7315365933))) (node (node (lf 43433863553039) (lf 1499191) (lf 6510338127) (lf 3506559)) (node (lf 48929945346069) (lf 175925887434800) (lf 131957302051020) (lf 123157785346106)) (node (lf 127005875298439) (lf 15906611405) (lf 8658034785) (lf 127005875298439)) (node (lf 1360112928808026126) (lf 12617996332616565440534) (lf 3211591) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 136903762043093) (lf 3539291)) (node (lf 1140973577) (lf 3825655833) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 14698111115) (lf 113812943986823) (lf 16443662563) (lf 131955757547606)) (node (lf 1400875) (lf 7583932433) (lf 3490077) (lf 1400875))) (node (node (lf 756688309946753158) (lf 63225610002451) (lf 12765570287955625001034) (lf 3342697)) (node (lf 14161240211) (lf 1116994424628740248) (lf 132506789404841) (lf 126454307012636)) (node (lf 1253521) (lf 13490512009) (lf 134706416484532) (lf 1835104)) (node (lf 837765199746654346) (lf 120410953375891) (lf 3211569) (lf 837765199746654346))) (node (node (lf 13624369291) (lf 4094107701) (lf 123709890978005) (lf 3375481)) (node (lf 10268893319) (lf 12550758555) (lf 15906726059) (lf 117659958689846)) (node (lf 56628540203047) (lf 981897982156300426) (lf 136904768684216) (lf 56628540203047)) (node (lf 12685025453) (lf 14832836821) (lf 3408193) (lf 12685025453))) (node (node (lf 113809185431691) (lf 1396146674501828646) (lf 1843297) (lf 95667175669776)) (node (lf 119309428007061) (lf 175930450837552) (lf 1974385) (lf 133053390143546)) (node (lf 1035927981531652230) (lf 1695823) (lf 3162371) (lf 1035927981531652230)) (node (lf 96218744414351) (lf 118211661586583) (lf 3440975) (lf 96218744414351)))) (node (node (node (lf 4764917767) (lf 132503030849681) (lf 123709622509721) (lf 3490145)) (node (lf 792713258540826760) (lf 8120639541) (lf 127558852821190) (lf 123155503644696)) (node (lf 10478164998020038606868) (lf 127007486173319) (lf 16309182643) (lf 123159932829786)) (node (lf 32438747488267) (lf 7584096273) (lf 3227941) (lf 32438747488267))) (node (node (lf 1812062219) (lf 100617462112403) (lf 121510733439179) (lf 3244397)) (node (lf 99516339658901) (lf 33539064487979) (lf 136905372803241) (lf 136349911810076)) (node (lf 15100780697) (lf 1663051) (lf 66528306077753) (lf 136354877866086)) (node (lf 1053944579064422538) (lf 1089988771796639890) (lf 3408183) (lf 1053944579064422538))) (node (node (lf 95117487743115) (lf 12685058227) (lf 123709890928797) (lf 3187075)) (node (lf 12282159251) (lf 4094124077) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 10847144912192706764806) (lf 630859) (lf 1990843) (lf 10847144912192706764806)) (node (lf 15906218125) (lf 16443416725) (lf 3522881) (lf 15906218125))) (node (node (lf 11745239183) (lf 101717107957927) (lf 1859683) (lf 117657408552976)) (node (lf 1269787) (lf 1745097) (lf 13577380161132188991536) (lf 119860592590926)) (node (lf 7046832169) (lf 13893189830) (lf 3350935) (lf 7046832169)) (node (lf 96768768655502) (lf 118761685827734) (lf 3244369) (lf 96768768655502)))) (node (node (node (lf 10134610055) (lf 1080961229026328720) (lf 136903762026649) (lf 3342691)) (node (lf 3422773267) (lf 101717107974297) (lf 1908841) (lf 133051108442136)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 66528306159669) (lf 133055537627226)) (node (lf 10994736881380184383498) (lf 63227623530515) (lf 3162407) (lf 10994736881380184383498))) (node (node (lf 5033385995) (lf 133603213631667) (lf 120410684874907) (lf 3482023)) (node (lf 1237015) (lf 1414163272303001626) (lf 1117020816129196200) (lf 117659421818926)) (node (lf 1417385) (lf 120410416455883) (lf 136905641238745) (lf 1917034)) (node (lf 7315234859) (lf 6241820755) (lf 3522871) (lf 7315234859))) (node (node (lf 918820095555379338) (lf 16443187381) (lf 1008927827197264028) (lf 3383707)) (node (lf 14429642887) (lf 103916332548268) (lf 1639371844329504812) (lf 1490998)) (node (lf 127005875314855) (lf 630797) (lf 133056612221114) (lf 127005875314855)) (node (lf 26941189316623) (lf 103366625961301253300994070) (lf 3227973) (lf 26941189316623))) (node (node (lf 13892706443) (lf 828762948696850582) (lf 194621209395299) (lf 128652524994576)) (node (lf 10537361555) (lf 56630687899719) (lf 16175136944) (lf 131955220676686)) (node (lf 11342766217) (lf 113813011087502) (lf 3514795) (lf 11342766217)) (node (lf 3288719401) (lf 53332287348761) (lf 3473751) (lf 3288719401))))) (node (node (node (node (lf 1204363) (lf 7583703081) (lf 53332287234073) (lf 3440987)) (node (lf 13892968591) (lf 1515577) (lf 1892455) (lf 85772107743256)) (node (lf 12550627475) (lf 12027736546106405347334) (lf 1666395641519816754) (lf 123159664394326)) (node (lf 12416524425) (lf 7583948817) (lf 3522841) (lf 12416524425))) (node (node (lf 13356032135) (lf 63225475784723) (lf 9150562459341049888920) (lf 3506535)) (node (lf 12013723795) (lf 136901614182553) (lf 13282196226605859799080) (lf 113260167282716)) (node (lf 1286297) (lf 860233) (lf 134706483601589) (lf 131956428636256)) (node (lf 102816082649227) (lf 133605092925651) (lf 3440943) (lf 102816082649227))) (node (node (lf 11476787339) (lf 3825639475) (lf 53332555817045) (lf 3309941)) (node (lf 10256632912558071889926) (lf 102816351084699) (lf 1630362445917274154) (lf 1425454)) (node (lf 56628003282983) (lf 120410416439435) (lf 136905574121656) (lf 1982578)) (node (lf 11879686315) (lf 14832804051) (lf 3522875) (lf 11879686315))) (node (node (lf 9961593089371192508422) (lf 31339772796967) (lf 6376087639) (lf 3539327)) (node (lf 10330573028832560988168) (lf 1441222253529727024) (lf 131957302050988) (lf 126456320278586)) (node (lf 819750800968704134) (lf 14832738445) (lf 1056889) (lf 819750800968704134)) (node (lf 97318524510375) (lf 119311441748167) (lf 3342663) (lf 97318524510375)))) (node (node (node (lf 2617368583) (lf 132503030849709) (lf 119311441764505) (lf 3318163)) (node (lf 9731956873) (lf 8120639543) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 14698373275) (lf 127008023060679) (lf 16443662547) (lf 133055269191766)) (node (lf 32438747504683) (lf 7584096329) (lf 3522845) (lf 32438747504683))) (node (node (lf 900812294115631238) (lf 11289668611578937106450) (lf 12765570287955625000986) (lf 3391851)) (node (lf 14161436819) (lf 1116994424628641944) (lf 136904835915977) (lf 128653330300956)) (node (lf 1843353) (lf 15638143177) (lf 136355885252788) (lf 128658296356966)) (node (lf 1053944579064430763) (lf 133605092909203) (lf 3162419) (lf 1053944579064430763))) (node (node (lf 13624500363) (lf 3825639445) (lf 123709890977997) (lf 3424633)) (node (lf 12282175639) (lf 846779546229620890) (lf 130307900137643) (lf 119858981978166)) (node (lf 56628003266567) (lf 1053955576194228362) (lf 1121530463204868280) (lf 56628003266567)) (node (lf 11879686285) (lf 16443449557) (lf 3440961) (lf 11879686285))) (node (node (lf 9731956871) (lf 1396146674501828630) (lf 12987084341976450695256) (lf 100065222246416)) (node (lf 12416393353) (lf 630857) (lf 7584194665) (lf 136351925076026)) (node (lf 3288670247) (lf 52232104534087) (lf 3187075) (lf 3288670247)) (node (lf 792729753094504590) (lf 118761685926086) (lf 3457359) (lf 792729753094504590)))) (node (node (node (lf 9597689991) (lf 132503030833297) (lf 136903762043081) (lf 3514795)) (node (lf 1204243) (lf 3825541145) (lf 127558852821158) (lf 126454038577176)) (node (lf 10478164998020038606860) (lf 127008023044231) (lf 1099011914909499570) (lf 126458467762266)) (node (lf 58827831894059) (lf 12396716463577138528272) (lf 3260709) (lf 58827831894059))) (node (node (lf 2885804043) (lf 133602945179827) (lf 14832853203) (lf 3342701)) (node (lf 954848893111279762) (lf 33539064422427) (lf 136904835670185) (lf 1277980)) (node (lf 15100780689) (lf 58829979639883) (lf 13872528070710125199448) (lf 1884262)) (node (lf 1417261) (lf 1089990970819895442) (lf 3424567) (lf 1417261))) (node (node (lf 112709673787531) (lf 16443154611) (lf 123709890863261) (lf 3219847)) (node (lf 14429642899) (lf 4094124061) (lf 1941613) (lf 131953610063926)) (node (lf 100617059377319) (lf 7315497035) (lf 1925339) (lf 100617059377319)) (node (lf 8707709976289488486540) (lf 9003002018649834406036) (lf 3547567) (lf 8707709976289488486540))) (node (node (lf 13892722831) (lf 101717107957911) (lf 63229100089443) (lf 119856431841296)) (node (lf 50031738724379) (lf 1745101) (lf 132507057856689) (lf 123159127523406)) (node (lf 7046897705) (lf 113813011087502) (lf 3416479) (lf 7046897705)) (node (lf 96218677297294) (lf 118211594469526) (lf 3359063) (lf 96218677297294)))) (node (node (node (lf 11208351879) (lf 1080961229026295952) (lf 136904298930377) (lf 3359079)) (node (lf 10134659219) (lf 136901614297269) (lf 66528037642343) (lf 136349643374616)) (node (lf 1269911) (lf 1035945575462789254) (lf 1675403390463148084) (lf 136354072559706)) (node (lf 102816082665643) (lf 63228026216531) (lf 3162411) (lf 102816082665643))) (node (node (lf 10403029131) (lf 133602945163411) (lf 14698569883) (lf 3391859)) (node (lf 47830433718291) (lf 1414163272302936090) (lf 1117024664621220008) (lf 119858445107246)) (node (lf 1482921) (lf 129206509478091) (lf 136905641238713) (lf 133057014022256)) (node (lf 4094042157) (lf 7852433491) (lf 3359035) (lf 4094042157))) (node (node (lf 918828891648401546) (lf 12685058197) (lf 995415378645057692) (lf 3408255)) (node (lf 14429905047) (lf 103916332548252) (lf 132507057873101) (lf 113262180548666)) (node (lf 100617059360903) (lf 14832738507) (lf 1056863) (lf 100617059360903)) (node (lf 1360113478899417126) (lf 12617996333166656897046) (lf 3293509) (lf 1360113478899417126))) (node (node (lf 113811198697611) (lf 101167352135846) (lf 133606435250403) (lf 131951059927056)) (node (lf 10537361547) (lf 56630687948871) (lf 132506990739632) (lf 133054732320846)) (node (lf 15637749927) (lf 6510207053) (lf 3547567) (lf 15637749927)) (node (lf 3288719377) (lf 66526426882073) (lf 3490135) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19b23a5c3ab07dd 0x1a0a3a6c2090402 0x197430f474f8412 0x169a3a8c5cb0c3f) (w 0x11c1bc47538ca2 0x1d5e32e85ca8eab 0x193a2eac57f0ba9 0x1d662e7864f8ca2)) (q (w 0xbb23adc01d06f5 0x19742d1475d8412 0x1d8624f85368ebf 0x16062c0865b0ac1) (w 0x18443b1c65d0cb5 0x187c32647658ac2 0x16fe32e85be8ecf 0x4ec2ef860f0b31))) (q (q (w 0x18923b5c2f10ed3 0x1dbe247876d8af6 0x19323b8c17b0501 0x1dce2b087638ec6) (w 0x1d5c2d147618ec2 0x1dd617d83748b47 0xdd23bbc2870501 0x5fc25f47798622)) (q (w 0x1df602283788ef7 0x136c2ca864b0c69 0x1e060d481f68eff 0xbb23c1c14d03bd) (w 0x19942b047858402 0x1e2616b86b08f0f 0x1c123c5c2fb06f5 0x1c523c6c46108c6)))) (q (q (q (w 0x1e363c6870708ce 0x19ea3c7c19703c1 0x16ba3c8c6750622 0x4ec11885910caa) (w 0x16be06f81248463 0x12f23c9c28f04d9 0xdd23cac32b0926 0x97429747978682)) (q (w 0x6600c80308a5f 0x172a120c2530481 0x58424b47998b7e 0x1e7620c854c8f37) (w 0x1e7e363807b0011 0x174c30ac6170c29 0x17be31e85ee8ba7 0x16da2f8c6170be1))) (q (q (w 0x197430147a18af2 0x182c2be85c48c07 0x1c8423387128f47 0x198633085608f4b) (w 0x1e9e234846b0e09 0x78c3d4c57b0b51 0x1f437b45d18ba2 0x11ac38347ab8012)) (q (w 0x43400447ad88ca 0x118439047af8212 0x19742d947b18e5a 0x9c43d9c5cb0b67) (w 0x15f62be85ba8f6b 0x17da2ddc6510bf5 0x18f433145f78cba 0x78c2d4c5610b52))))) (q (q (q (q (w 0x16ae2bf85aa8bf7 0x1b6a32ec1610509 0x1ede36886cd07f6 0x1ee6368828f0e55) (w 0x7ca3ddc0870249 0x176417847bd810e 0x4ec2ba859a8f7f 0xbc412787688aeb)) (q (w 0x166e2e982ea849f 0x174e37284630dc1 0xfca3b4c1a70011 0x41c00447c1875a) (w 0x4923e2c10b0f87 0x1f2608587c780f6 0xbaa3bfc77f0275 0x42400447cb8ba2))) (q (q (w 0x181632c86048f9b 0x1f4621787cf8bf2 0x1f4e39b84a90e85 0x17f23eac31106f5) (w 0x1f6624687d78eda 0x17b22dbc7530b6d 0xd041bc45ed8ca2 0x1f6e0b081f68ea7)) (q (w 0xdec1bc831f009e 0xe7c38b47dd80fe 0xb5c35b47df8e66 0xbac3ab865a8fc3) (w 0xb5c356465b8ac2 0x69c0fb47578dce 0x1f9623b87248fc7 0xfca3f3c1a703e5)))) (q (q (q (w 0x103e20787e98752 0xa02332c6170cc9 0xcbc27e47eb8476 0x1fbe18a837a8fdb) (w 0xab23f8c49d09f9 0xbb2156c2af027e 0x174417642af83fe 0x19022e8c55f03fe)) (q (w 0x135c27d46418ca2 0x1fd6189837a8fe7 0x1c5a3fbc1810435 0x17423fcc6cf029a) (w 0x941bd47fb829a 0x1ffe3cc82bc8ffb 0x1644400c6550ad9 0x664401c13b0002))) (q (q (w 0x1dc33848058322 0x102429c48078dbe 0x18fe32c863e9013 0x792405c1f909f5) (w 0x15b4000480d832e 0xd1c1bc456d8ade 0x203e013837a8adf 0x6ca408c56f0011)) (q (w 0x19642d24813838e 0xa3c34f45c18b82 0x1e6415f4815851a 0x1bbc0cb86c48f33) (w 0x1c0c232872c902f 0x20660a681e488cb 0x20222bfc57f0b8d 0x20c3fa42918522)))))) (q (q (q (q (q (w 0x202605e81248b8f 0xde240dc08706f1 0x534247481d8106 0x15ee2bd85b8903f) (w 0xde2410c18d057d 0x118c3794823868a 0x1eb43c683450dee 0x1eb614782ec8f1b)) (q (w 0x14ea412c3950df9 0x1ecc1374827893e 0x18f431847b385d2 0x7240e681f28c63) (w 0x18f60bc81f28393 0xaf22bdc57b0c49 0x196431746258456 0x13222dac5b51053))) (q (q (w 0x15fc15d482b88ee 0x1b8c23086e4905b 0x20c61ca873e905f 0x1c5a419c1f909f9) (w 0x1c6241ac72308c2 0x122241bc72508c2 0x1f3438f4839893a 0x20ee04180088f9b)) (q (w 0x19fa3aec55f0eb9 0x804361c6c303fe 0x1d34361483d83b2 0x209e2af88268d87) (w 0x20fe04180230249 0xfcc184840b05f1 0xc241fa484187ee 0xf1c23948438822)))) (q (q (q (w 0x210417c8845878a 0xdbc24748479086 0x15e431786230992 0x7942d285a70aee) (w 0x4921b7c477032e 0x19443114577887e 0x18be3b881688af3 0xfda328c44f05f1)) (q (w 0xbe23b8c023004e 0x9c1bb4849879a 0x424092484b803e 0x213e0a08220909b) (w 0x13e427d81850979 0x102c20882f890a3 0x215618983f690a7 0x215e13885b703bd))) (q (q (w 0x202a42cc41f05f1 0x4f4158480b89ae 0x21761e382f890b7 0x15142a6825d0a59) (w 0x2186226865090bf 0x872431c43707e5 0x9c210ec21f027a 0x153210fc48d0af6)) (q (w 0x62425d457b893a 0x1532432c5450a92 0x6841108181030a 0xdea433c1f503ee) (w 0x18c426348698246 0x21b6043837c90d7 0x9c2437c62f0509 0x20042ec45b78b6e))))) (q (q (q (q (w 0x1c7a2ecc2f10002 0xa12400c70108d2 0x119c3794871847a 0x1c2a439c7a70dea) (w 0x19ca43ac6fb08d6 0x1af243bc67508d6 0x1bf235dc6bb08d6 0x1c5a35ec70d08d6)) (q (w 0x1a4a43cc70908ce 0x1c6a43dc69108ce 0xc6a43ec70d08ce 0x166c237487f8652) (w 0x116c17b845c8b37 0x11763ff82ea88b7 0x1522440c34506e9 0xa02441c5450312))) (q (q (w 0x1d8c29c4885846a 0x1d9423747638ac2 0x221e302865e8ecb 0xfca444c561085a) (w 0xd94274488b8826 0x6c1968030911b 0x13f2196c1870037 0xe6c2ec488f8952)) (q (w 0x7e43f8439b8742 0x176614d82ed0a76 0x22323f8c41b10b1 0x216627e84f903a2) (w 0x7da448c31107ed 0x1343be463d8c7a 0x15cc2e485ea8efb 0x19b219dc0010676)))) (q (q (q (w 0x15f42ff45eb872a 0x12b424b457d84de 0xe04178466d82ba 0x11143b248938bc2) (w 0x225e0bc8168912b 0x19962b086650bfd 0xbc232fc65f0ac1 0x1f409245e18bc2)) (q (w 0x17fe30b85fe9133 0xb0444dc57f0ccd 0x175c2de42c18ac2 0x158413786670b7b) (w 0xfbc01283f2913b 0x22861518548913f 0x227e44f831d07dd 0x228e1ba881d063d))) (q (q (w 0x11ca452c41310c9 0x8c0b448a78826 0x11ca454c27f0502 0x2a414048ab86ca) (w 0x22be0ae8496915b 0x177417848b18962 0x125c013831a8bbb 0xc5424d48b3892a)) (q (w 0x12543bd849a916b 0x22de25485448ef7 0x12ea45cc33f1145 0x177c17848bb82fe) (w 0x198e33185608bbf 0x182a45ec413113d 0x226c2b0460b8c2e 0x17b4311489b857a))))))) (q (q (q (q (q (q (w 0x1584443842e8bdb 0x221e18883ee8c47 0xbb245fc4a909f1 0x5f400c48c1851a) (w 0x5f603e883a8033 0xa42065c0cb081d 0x15ac2cd42918aca 0x166e03d8866881f)) (q (w 0x22b8c5710001 0x164409d40018ae6 0x16462c9813a8ae7 0x4ea2c9c5950275) (w 0x166409d45958b2e 0xbc62ed82f08277 0x162a2b0c6670ac1 0x185c2c6458b8cb2))) (q (q (w 0x161e2eb85868b1b 0x186a2c7c5d70b1d 0x19542f145978caa 0x161632a85848b33) (w 0x167a2cec6550b39 0x195c2c8459f8caa 0xbc632b82f08b23 0x17722c9c64b0b25)) (q (w 0x18e42ca45d78c96 0x160e30785828b2b 0x15c22edc60f0bd1 0x183c2ef45718c1e) (w 0x16c62e485b08bbb 0x1e52000c5c90001 0xc3ee45c982fe 0x178e3eb84888bbf)))) (q (q (q (w 0x74409e84bd09f9 0x183e42885e989d2 0xba230bc01f0509 0xcdc444461b85ae) (w 0x192e1b284fa8c73 0x128625084a30ed5 0xa0413f80db112d 0x14054886e8947)) (q (w 0x195e2c085ca8cab 0x10ca32cc33d1145 0x1241a846678f9e 0x1e561bd83750ed7) (w 0x13e427e81d109d1 0x1f7629188b68faf 0x1872433c0a90765 0x11c0d848898002))) (q (q (w 0x231632b82ec9187 0x231e17687590a75 0x13ec27c81f9093a 0x232e00281109193) (w 0x233611f80d50501 0x1dda467c4a910b1 0xebc1fb48d18446 0x235618b83f691a7)) (q (w 0x189a46bc5d505d1 0xbfc244842d0c16 0x195c17448d9866e 0x237618f837a91b7) (w 0xd4446fc0490006 0x238e06083de91c3 0x1292472c01f0011 0x17f2252c5910c56))))) (q (q (q (q (w 0x11dc1ed84c30c62 0x18ae1cf833705fe 0x239e001807d11b9 0xfca474c41b08e5) (w 0x2bc32a48eb8732 0xfda476c3b70cab 0x3441f948ef8042 0x23ce2ba863691e3)) (q (w 0xfd41f780a9076d 0xdc247bc30f11eb 0xc0618083e3001a 0x14dc29d82510a3d) (w 0x147e1b0834e84a3 0xfd246ac0e111a9 0x15d431648f985f6 0x126c195849691f7))) (q (q (w 0x23fe2e582ec91fb 0xf6a480c0ab0501 0xbd447b490385fe 0xbcc25587d691ef) (w 0x241611e827e8957 0x1146229845105f1 0x66e2c985a10335 0x59a229c32b10bd)) (q (w 0x164e24b8495004e 0xa1414182530489 0x241e06d81650b43 0xbe2484c4df09f1) (w 0x103417c490b8966 0x12bc24a440d882e 0x125419488b2921b 0x108c20e82f8921f)))) (q (q (q (w 0x108e1e9885e883b 0x217a488c4a9116e 0x1412489c2f50966 0x13f248ac6610c82) (w 0x8ec14249178302 0x246e14f85489233 0x153248ec2610a59 0x71c10d491f8542)) (q (w 0x248e1af88a69243 0x249625d813f0a59 0x1994481c39f1205 0x246e292891a924f) (w 0x13fe271821709fd 0x151a494c33f06e9 0xc4424a492b8a32 0xdd419488a2925b))) (q (q (w 0x179c1778306925f 0xf404c80010676 0xf6c216842f002a 0x14a42a4400187be) (w 0x82c2c885ac807b 0xc4c3ad83f48133 0x12d425481688417 0xcee1fe88e285df)) (q (w 0x153a2c8c2070ae9 0x54183454f8a32 0x2183c3df07b6 0xc2447a4001873e) (w 0xbc42f245ad85ea 0x816102859085e3 0x1222118c2470461 0xdd2277c4ef05f6)))))) (q (q (q (q (q (w 0xd241bc45918656 0xebc06c83f28bcb 0x1d6e1b084f88bcf 0x1f5a471c4a90ef2) (w 0xfca498c2f90966 0xbcc45c4933875e 0x1de43b5837a9173 0xd842f4476b8622)) (q (w 0x1d6e3ad87d68bd3 0x1f5a2f4c5e910a1 0x154c2a887950656 0xd7c42e493585e6) (w 0x1dce3b9853a90bb 0x18442fb86030001 0x1774323400188de 0xfdc1b984428c8f))) (q (q (w 0x110c1b98124926f 0x24ee03b837a9273 0x221a49ec3c5076d 0x24fe18883f50152) (w 0x250605680a51121 0x250e24a832f0ef5 0x1532321c5ff0c85 0x2432153c4b1054e)) (q (w 0x5e40b3490d8616 0x251e1b08374928b 0x172c29d84f305d9 0x252633085810c9e) (w 0xf7a4a5c30d06f5 0xe7c1ed494d873e 0x10b43e783e4929f 0x1e8e3d182be92a3)))) (q (q (q (w 0xc2c4a9c43b06e9 0x8bc2d885e092ab 0x16c61e982f8845f 0xafa4abc1310fed) (w 0x12a424a49598afe 0x25761e7852c92b7 0x9124afc2610a8d 0x258613f828301aa)) (q (w 0x10ba1c4c3890bc1 0x2a4004496381ee 0x167c0ce49658046 0xe54337419d8ae6) (w 0xd741e0824e8b3f 0x45c08a81730382 0x93e07e80088383 0xd7636583870cdd))) (q (q (w 0x1b6a1e0c3850da1 0x93409d49678536 0x93a4b4c1c50532 0x167c36b424f81fe) (w 0x7f42b9459f8da2 0x115417c496b83f6 0x115e239845588ae 0xba24b6c35b09b9)) (q (w 0x4ea4b7c2d30526 0x15324b8c1fb03fa 0x25ce00d832d0316 0x7ae00f81eb1289) (w 0x4924a2c20f03e5 0xeca4bac1090192 0x5ac0fb4977878a 0xe7c3e849798c7a))))) (q (q (q (q (w 0xf3432847d1929e 0x7d440981f68ca3 0x25f60d981f092f7 0x125a4bfc9090fe1) (w 0x133427d498182b2 0x2616043837a9307 0x219a1e0c3c10cdd 0x199c4814867878a)) (q (w 0x1f3c1ed4667873e 0x1d4424547cf8866 0x94632382508ea3 0x191e100849f118d) (w 0x127c29d87670919 0x5fc0b547678536 0x240e0a281f6918f 0x110a211c4230a89))) (q (q (w 0x249443249878efa 0x95c121492590be 0x262e2d581e09313 0x25ea426c0d71099) (w 0xa343d9498d8aae 0x206a3d9c2d70abe 0x1ed4176498f868e 0x264649e83f48f6b)) (q (w 0x224c9c31310aa 0x1e344bd4995814e 0x374012802310da 0x4f40d9478d8006) (w 0x265e4bd897902d6 0x21b24c6c2b31319 0x26364c680270882 0x25ea4ccc77d0249)))) (q (q (q (w 0xc724cdc1f70096 0xfdc1f9899d8652 0x19e24d0c3ad133f 0x6ec40149a3870e) (w 0x269e0b08282934b 0x1c4a4c7c98f08c9 0x26ae39689a988c6 0x26ac4d6c84d0011)) (q (w 0x1ff42328087131e 0x263e2328087024a 0x424004898d0ba5 0x21c4c7810f021a) (w 0x10f443645d388ca 0x1e342e9831310aa 0x43c08681090012 0x10f62328087131e))) (q (q (w 0x4e22e9c0870fe9 0xd8c078832d012a 0x265c1a888130502 0xa7c3e6432d89a6) (w 0x83438d81430ece 0x3c409c8693042a 0x25e40f981450502 0xfe419681f70c7a)) (q (w 0x20d41fb83f305f6 0x250407e80ab015a 0x1f142af804d0012 0x1c142e98087024a) (w 0x1cb4230843d08c6 0xcb6232881b08ca 0xde4188804f12f1 0x35c004876786f6)))))))) (q (q (q (q (q (q (q (w 0x1c142e9832d01be 0x10f4232808708c6 0x1ed2196c72d08c2 0x35c004443d851a) (w 0x59a3e6c0dd0f1b 0x215624a849b02fe 0x26c115888908f9 0x123c0cb8195001a)) (q (w 0x77c0f1827104da 0x172c3af85b30c3e 0x360a6855f05da 0xbe204dc5c1057d) (w 0xbe2436c4851252 0x7fc00648898ea6 0x11d4264400d851a 0x17062e082ba9283))) (q (q (w 0x151a4c6c3110935 0xc4442a498f8976 0x5ec1228280932f 0x26ae2d08169027e) (w 0x224d7c99107ed 0x80436049b18efa 0x51c40149b3865a 0x1ebc3d84803829e)) (q (w 0x80c33847f58fea 0x26de1158508936b 0x1ed24dcc7f50249 0x1b440a689b30abe) (w 0xcb436087f50b5e 0x34434a828d017a 0x4943fa85af0da2 0x10f434947b58fea)))) (q (q (q (w 0x157c05e820101a2 0xcb435f814d08c2 0x1fd409287b508c2 0xbc61788304887b) (w 0xc1606e80d71021 0x10f4408c7f5024a 0x118418286ce887b 0x1fd42d7843d0f6a)) (q (w 0x142221ec7f5024a 0x16ac0ef47b58c7e 0x19e423086769367 0x1a5423086929377) (w 0x1b0423086be937b 0x2706115826c937f 0x23024e1c3470011 0x118436748c18402))) (q (q (w 0xcb44df49c58da2 0x20443ea8834937f 0xf9c1bd443d887a 0x1c9c230871a9023) (w 0x168e2d181de938f 0x272639484610e39 0x22261bd83091111 0x65c0ef880b098d)) (q (w 0xde419a8349106e 0x18842d58829137e 0x20d40a6848d0c52 0x16bc4e282fb0622) (w 0x10f44e389bf0fea 0x26e406e80d70012 0x9c2405c37b093a 0x1db42dc89cb851a))))) (q (q (q (q (w 0x20d40a684770916 0x20dc24289c9132e 0x202c41785590aaa 0x16bc4e2832d093a) (w 0x26f405e89bf0fea 0x16e64dc80dd01a2 0x202e38f84610e55 0x222417b85e50fad)) (q (w 0x10f44e380d70012 0xc144dc80dd0b72 0xfd2182c7f5024a 0xaa221ec32f0656) (w 0x16e62a4888304b2 0x7560e581d500a1 0x2672182c30508c9 0x1fd61fb83f30042))) (q (q (w 0x220e4d5801f0b41 0x23e22e0c5c103c9 0x8424d488987f2 0x262c31448f9803e) (w 0x267603e80089317 0x5f6182817d08c9 0x1ca434088591061 0x123c2468477093a)) (q (w 0x65c40c85a70af2 0xc14232807700c6 0x169e2a9873d029a 0x7e410184fb0dd5) (w 0x123c31485ab03c6 0x1bb417c847706ca 0x5342d386e9100e 0x11941b6830500c6)))) (q (q (q (w 0xcb436385530ab6 0x48449b83cd0e6e 0x11941fb830905f6 0x48c0be83ad07e6) (w 0x262c24445a7860a 0x216427d849d03f2 0x11dc1b283950dae 0x1b6436882f9032e)) (q (w 0x19bc36986d50d92 0x1dc031832d0d72 0x24dc1e685530ab6 0xfdc18482fb0242) (w 0x5f41d683f308ca 0x169e2d383050246 0xa0c07884510271 0xfdc1f983090b4e))) (q (q (w 0x48c09083ad126e 0x5f4182846500ee 0x10a621483f282fb 0x13ea0bec17d0f61) (w 0x7e410189c7128e 0x1fb417c45a7937e 0x7e410185a7138e 0x119403b89bb137e)) (q (w 0x48c1fa83f7078a 0x155c3d845a7860a 0x10f4436417d82fa 0x12641fa83c50a26) (w 0x5f418888910936 0x5f618284650246 0x169e23283110b4d 0x142c1158559105d)))))) (q (q (q (q (q (w 0x99442a8475090a 0x27241cc8311065a 0x1f40048891075e 0x18fc09184650106) (w 0x5142d381e30b4a 0xc1403189bf02fa 0xa0414385d08b4b 0x224405785a5138a)) (q (w 0x5f4004814500c6 0x26fc091808300fa 0xc1423280771376 0x202c29685468b4b) (w 0x271c275849f05ee 0x11dc41b84d509fa 0x20d40a2848f091a 0x5e40bf817b046a))) (q (q (w 0x5a409e823b035a 0xbec11f89c90906 0x21bc05783f706e6 0x2419685a502da) (w 0x48c041807d02fa 0x271a2d3c30508ca 0x16ac0f1820309fa 0x5fc0bc85a70c52)) (q (w 0x26fc4dd85a502d2 0x51403b8063065a 0xc14232808302fa 0x1b941ca88068b4b) (w 0x1d7c2e582eb0fc2 0x1d0c361836d0abe 0x24dc27e830908a2 0x5a40bf83f702f2)))) (q (q (q (w 0x16942ad83ad1122 0x20c03e817d0012 0x119403b81230242 0x1b02228c32d060a) (w 0x1d0c22881e30bd6 0x5fc0bc84fd0d86 0x16941d6889102d2 0x20c0be81450012)) (q (w 0x48c232807d00ee 0x5f6196830500c6 0xc1606d80d50011 0xcb6001800701c5) (w 0x26a2228c3050249 0x26520bec72d02fa 0x1196141827f01b6 0xdea2d2c14d0e45))) (q (q (w 0x125a2d3c7d70656 0x20c3f745eb8952 0x1b6623387208d83 0x1eca376c1ff0f95) (w 0xd7c1a847b18456 0x1f2e195831e8f67 0xc7a3a9c7530fe1 0x1d6441347ed8652)) (q (w 0x157c14d83ff05da 0x202e23b85068fdf 0x79240cc4b309f1 0x5342fd45a98b52) (w 0x16962d286d08bf7 0x6b21e0c3c10d95 0x4fc4c7482f8282 0x20d62b487429063))))) (q (q (q (q (w 0x46e239811b08bd 0x2392416c82d0ac1 0x20de0f981f1008a 0x21b636f83850ce1) (w 0x90e16785550485 0x239621c83c7076d 0x251e06481070249 0x224c5c2cd03ed)) (q (w 0x23c24c7c07b0102 0x21c0b4499581e2 0x23f418d49a9803e 0x6040bd81f08637) (w 0x26ee1e383b29373 0x26f60fb81a312f5 0x20924dfc0810249 0x112c35b4825870a))) (q (q (w 0x271e3e286e4938b 0x272609c84130561 0x27363fa81610111 0x2296452843d0a89) (w 0x12fa4e7c43d0979 0x112c35249d189f6 0x9c4c846a58dca 0xe0c33f49d38ee2)) (q (w 0x26fe06e89be8cff 0x24b24eac15f0509 0xbe24ebc93f0a86 0x1bc00449d98752) (w 0x47409c49db80d2 0x277e164828493bb 0x278606e80210249 0x1cda4f1c9c50e41)))) (q (q (q (w 0x26ba4f2c51d0942 0x29c12149af8aaa 0xe1c34749e7859e 0x1bdc4d1872693d3) (w 0x27ae1c286749347 0x268c412867f0ce5 0xbcc17a845e8cff 0x268e4f1872c904b)) (q (w 0x27b647c816303e9 0x15642aa8485092d 0x7401181f493df 0x13542a8848293e3) (w 0x152419788ba93e7 0x22ec2a649f58a8e 0x27d429683cf05ea 0x7d402381b293ef))) (q (q (w 0x6040bd813d1372 0x27e624f84f49373 0x12d427e49fb8402 0x27fe10984fc93fb) (w 0x11ca500c3370861 0x17b42444a03904a 0x23d4002831c8bdb 0x65c2624a05876e)) (q (w 0x28262588496940f 0xb7e16f814105c1 0x228c18f835f0f29 0x282e2b5872c85c3) (w 0x28362b5828d1189 0x1dbe23b876f0cc5 0x1a2a4a8c39f12a1 0x13ea507c6db07fe))))))) (q (q (q (q (q (q (w 0xffc34a41d383a6 0xff43954a1187f6 0x1a42508ca110d3e 0x11ca509c7070812) (w 0x284c3884a158846 0xcdc39e4a139422 0x1a3c1fe86f2942f 0x286e12b827e9433)) (q (w 0x287622783430885 0x287e1f7832b113d 0x1d9a510c04703e1 0x28840fa476780fe) (w 0x2534321850a9443 0x5fc0fa4643873e 0x1f142d74a23830a 0x289e3e5837a944b))) (q (q (w 0xde22d3c2f30b4d 0x1faa514c2f306a2 0x1ec3f347eb81aa 0x219e1f488668fcf) (w 0x2392515c3d31239 0x119c4a648e5815a 0x28b60d18944929b 0x23da4eac0e113a9)) (q (w 0x158c4fd4a2f882e 0x28c62b582e893f7 0x249a483c005120d 0xc3b3492788d2) (w 0x1d862b187608ecf 0x1962180c46b0601 0x11a4333465985e6 0x1f3e23387ce8ccf)))) (q (q (q (w 0x27924e4c0f11391 0x15ac3b2451b8a36 0x273600f89cc93cb 0x232246cc46b11b1) (w 0x159c2ec48c98ace 0x623080008bb3 0x253a19dc4630675 0x105c2d6446388ce)) (q (w 0x26be2ad89ae929f 0x18e2460c5691181 0x119c3e8463988d2 0x254623389508fa3) (w 0x191a315c46b0c55 0xb5c32d46478ad2 0x23be00e88ee9467 0x202251ac15f0b41))) (q (q (w 0x4840f94a3780c6 0x28ee23b848a9473 0x231a465c0031195 0x1a12463c0270926) (w 0x28fe3818a3d870a 0x7c451081cb0365 0x290e17984e89483 0x2212522c2ff0919)) (q (w 0x134c0f9488581aa 0x9140028168948f 0x1c0c17f87369493 0x293612a82809497) (w 0x13ea527c31d07e9 0x741414a419482 0x290e52184bc94a3 0x2614529ca29063d))))) (q (q (q (q (w 0x295e027837894ab 0x121241bc04b106d 0x23f425f44d189a2 0xe1c37c44bf892e) (w 0xe1c3414a598cf6 0x22140a14a5b8e02 0x1cdc24f8748910b 0x297e254854694bb)) (q (w 0xe6a4a5c0831295 0x221cdc30305fa 0x22530c46502be 0x95c1404a6381b6) (w 0xc6c24d4a658a8e 0x240606a89008637 0x299e53083050f76 0x1c1a534c0d50249))) (q (q (w 0xc6a535c715129a 0xcdc2644a6d9036 0x13e41b487d694df 0x149e293851686d3) (w 0x7c2538c88d09f5 0xcc40184a738346 0x1e603c809494eb 0x29de0fa85c906f5)) (q (w 0x75a178c40505e1 0x1bfa02ec4e500ba 0x1cfc202c681070e 0x29e6119814289cb) (w 0x98a53dc3c90a59 0x283c3664a7d816e 0x29fe1e98924941f 0xde22c8c5910975)))) (q (q (q (w 0x8540f94a8183d2 0xb6411982ce9507 0x2a1e0128282950b 0x8f448280230501) (w 0x56c53c8280920b 0x8142f040238046 0xfdc19488489513 0x7c528484987e6)) (q (w 0x8f4119852c94a3 0x4160828a849517 0x13f2542c1e709f9 0x3641404a439486) (w 0xa0c0ae8a78951b 0x19944a64a8f8502 0x2a4625684fc8ccb 0x2a4e2a3895d0a99))) (q (q (w 0x29b254ac0df134d 0x21c3ed897b009e 0x121448381610636 0x2a5e115826e94db) (w 0x10d621a812306ed 0x10441bd812307e9 0x21c53b4a998612 0x1be40a686ca94ef)) (q (w 0x164e25485929537 0x2a7637b83370e29 0x1b5210fc14d043d 0xfca54fc6c9032e) (w 0x6cc0f94aa1817a 0x2a8e0b58003003e 0x2a960a781471009 0x1cd24d9c9b30ac1)))))) (q (q (q (q (q (w 0x2692553c6db029a 0x26960f181df006e 0x14ba554c08103ed 0x8041754aab879e) (w 0x8a61148272955b 0x153445f84df0839 0x26de1cf89b6955f 0x1e3c36a814d0e5d)) (q (w 0x20d41734ab183c6 0x15a42b3874085cf 0x2ad614788c49567 0x2a0a55bca2108c9) (w 0x50442d4ab980ea 0x1e8e3d1843090b7 0x28c255dc5bd0f25 0x58c45a4a318536))) (q (q (w 0x7840078154916b 0x4c0a9415583be 0x15cc2ce81548027 0x556102838882a7) (w 0x7ca102c6310989 0x23e418d438980fe 0x2140af81f4957b 0x25961a38964957f)) (q (w 0x13ea560c3451039 0x5645044ac389be 0x25664ac85609413 0x208a562c3830e19) (w 0x9c4c24ac7810e 0x1bca564c1f712f2 0x112c4b14acb870e 0xefe1df8520959b)))) (q (q (q (w 0x13f2290c59d0ae5 0x8ac44d459d8966 0x2b4603a81f2959f 0xc8c2534ad3831a) (w 0xbe256ac48b091e 0x12ac17c4ad786ca 0x20b60cb882c95b3 0xefe28383bf0a15)) (q (w 0x15d42cb864908f2 0x63c0ef4adb8ae6 0x2b7e3af88fe95bb 0x13ec27e84e31215) (w 0x2b860cb82ba9217 0xafc15d809d0461 0x27d412b89f6813b 0x27d623b850a8463))) (q (q (w 0x25b615a896d0989 0xbb24beca2112f9 0x6244574ae39066 0x23ce47984dc915f) (w 0x1322572c63709b9 0x2b9e23b865f1052 0x1e3a574c15712c1 0x78204dc1970136)) (q (w 0x7fc3d64aeb80ca 0x2bbe3f9874095db 0x27f2578c07f0c79 0x2140fb4af38432) (w 0xbe198802e95eb 0x2a2a198c4b10931 0x28ac2a444b187a6 0x16042e582ae9457))))) (q (q (q (q (w 0xf34197842495ef 0x19a257cc5490a8e 0x7ca57dc66f051a 0x2bfe0cf8afd841a) (w 0x1d0c580c3830e05 0x20544b3868a9607 0x8440ab81f492cf 0x2c1e100865a960b)) (q (w 0x86610b82190285 0x1dba584c2fb08c5 0x13e2585c14d05fe 0xa3c3374b0d896a) (w 0xba40ff8b0f8d06 0x133c28f4b1185d6 0x15b4319451f809e 0x2c560ae89609627))) (q (q (w 0x51458bc2870505 0x153258cc1e305da 0xd542184b1b8952 0x10c6224865f0c0a) (w 0xe5a58ec1ff0cdd 0x1cea1cbc5d70bea 0xb5c33545f5902e 0x2c1e2b48b06902f)) (q (w 0x15320c7c18f03c1 0xe7c28548399072 0x14644db4b1f8456 0x28ce2b58a32936f) (w 0x15c2590c52514bd 0x24aa07cc0f901f6 0xfe4584492b850e 0xa8c2548aae9613)))) (q (q (q (w 0x2c8e0e38142955f 0x1d8a592c14d1475 0x65c39d4b2787f6 0x65c39c4b298dde) (w 0x65c2e04b2b8dd6 0x26d64da86ea8b83 0x1c0c3a183870d09 0x1a842048748965b)) (q (w 0x11b44d187648813 0x1a841fe8712965f 0x1bd403286769663 0x2ccc10181e29667) (w 0x109259ac71b0cee 0xe543424b378a52 0x193c1e182509673 0x127c3b0838f06b2))) (q (q (w 0x252128c7650cc2 0x250c1fa476180aa 0x36407080089677 0x2cfe00d8094967b) (w 0x1cf259dc3111675 0x1de25a0c6f1032e 0x1dec44388f712ca 0x221e25f83111286)) (q (w 0x19542d080271355 0x259609f8b1491ef 0x1e52352c6a50dc5 0xc443bc84fb06c2) (w 0x941f5887e962b 0x27de4fb89609687 0x25864548a4912c1 0x1c3244ac3f91129))))))))) (q (q (q (q (q (q (q (q (w 0x1b82524c69b07fa 0x1192370c68d07fa 0x26625a2c00902ca 0x1f43ea499980fa) (w 0x7c28a8284968f 0x29d60c58a749693 0x2992230c4611599 0x15a43c24a65853e)) (q (w 0x27e62b189f88f0b 0x2c2a526c2591499 0x11a45004acd88d6 0x2bb62b38aec9403) (w 0x2ad2233c4670c85 0x274c51246438ace 0x274e06f8121021e 0x264647780211321))) (q (q (w 0x9f255ac1cb0285 0x71c0d84b0b828a 0x2d3607b86ae9697 0x1a6a5a7cacb0e19) (w 0x19d24f4c66913d2 0x12c42394b4f969e 0x20ce254883296a3 0x65c59582030cf9)) (q (w 0x2d4e23b84668407 0x1dca5aac0f70d6d 0xbfc38b4b5794ba 0x1a625acc3e3129a) (w 0x1c5a5adc70b07fe 0x225aec6ad01ee 0x58425f4b5f8476 0x290e52184fa96c3)))) (q (q (q (w 0x1d0a5b1c07f0bc9 0xfec3894b5796ae 0x74c5214b658e5a 0x290c0bf897c96cf) (w 0x296c3a04a4389fa 0x2da606f828094b7 0x27ca410c82103e5 0x4fc5744a819502)) (q (w 0x2cec0bf888695d3 0x23aa0bfc92d131a 0x113c56c488787f2 0xb02475c557089a) (w 0x2964398492d832e 0x2cee28e84a095b3 0x28825b5c23b1519 0x8fc5464b6d82ae))) (q (q (w 0x2d5e2048b5696df 0x191a3e0c0d90f81 0xa6c3504b718536 0x21c25abcb5716e7) (w 0xdea5bac23d0c5e 0x3644374a5394a6 0x4b459c4b778476 0x16825abc74316ae)) (q (w 0x24625bcc285015e 0x19da317c23b0c5e 0x199634086750cca 0x1c4a2d1c5a305d5) (w 0x1a061fc83fb07e6 0x1f3a5bdc0a50011 0x2df61bc83350f16 0x1282410c57f1041))))) (q (q (q (q (w 0x28c44b7877305aa 0x2dfe2c085cb0536 0x1ad41ca81290d05 0x2d5e5ab87489703) (w 0xe3c1dd82471511 0xba43b284311136 0x112c51980f708c2 0x182c2c085cb05ae)) (q (w 0x1ec2d742478f0e 0x10c606a87ba8777 0x182c3b28887085d 0x3b415844618f0e) (w 0xa14058815704b6 0x8fc1d78b6f0bce 0x2aac28b40ed81b2 0x2a260858008910f))) (q (q (w 0xbec1f185d90d21 0xdec2ea85f70c9e 0x11bc30c86110c26 0x49405e80cf1426) (w 0x27aa309c46d00fa 0xfec50986f3025a 0x184e23686130eca 0x184a4f5c0cf0271)) (q (w 0x118c348461393c6 0xdec14d82fb0d3a 0x19942ea85bb055e 0x284c36385610cc2) (w 0x1f40928127017a 0x472332c12908da 0x4140a143d587aa 0x13c5788105841e)))) (q (q (q (w 0x1f41bc86650fce 0x28fc5ab85550c26 0x19965ab86130252 0x412555c20f0285) (w 0x69c03d87e70c7a 0x41457b86be820b 0x199434986770536 0x2d5c3098129024e)) (q (w 0xbd41e28a4e820b 0x2dd43fa8613876e 0x16bc1dd80df00fa 0x1d52082c105000e) (w 0x1ac5414665809e 0x1afe5bb800880d7 0x142c190851d045d 0xe7c1ed8097122a))) (q (q (w 0x1d1c39b800908ee 0x111c224873d0e26 0x19043c385ff0eca 0x994117cb650cc2) (w 0xe7c4fa475588da 0x1afc159875493eb 0x8ba35fc559020a 0xacc082855908da)) (q (w 0x6fc174422f84ca 0x11243a3851b05da 0x1d943b987630b96 0x195c57147558b02) (w 0x55c4e78b6b050e 0x8bc00480d91232 0x15540828b570d7e 0x49c34e41058e42)))))) (q (q (q (q (q (w 0x7142158958845f 0x11dc50384c911e6 0x1cf439b82950532 0x1bc45a087470eaa) (w 0x1d94224865f1052 0x1c06f89aa8857 0xf8c1cd83de8caf 0x1afe00389aa8737)) (q (w 0xe6e4a6839b0e65 0x11241cd80bd0d7d 0xcc3c387650bfe 0x267a35fc71307f6) (w 0x195c35f46138c26 0x2f43e346bf820a 0x1d942ff84490736 0x1c4c1fd80330f0e))) (q (q (w 0x1e3a019c6bf0776 0x49c350439b83fe 0x1bc435fc9a316fe 0x112422383fb08da) (w 0x1cdc38983fb0eca 0x111c23686be8e67 0x1d8e3b286f10892 0x14544374a4f820a)) (q (w 0xcc39980df0d02 0x293c39b4033820a 0x112435f40338066 0xfec39b8765088e) (w 0xeec38946bf88da 0x41401986f10d7e 0x1afe1098b6c8067 0x1efc2c285d9018d)))) (q (q (q (w 0x253423180150642 0x1acc2ec822e818f 0x1a641cd8668845f 0x2d5c276842a8737) (w 0x1a02215c1050d8e 0x1c4c06f83f511ee 0x10ac1fc83fb0b0b 0x414399442b820a)) (q (w 0x195444385e68d67 0x1cce0048b6f047e 0x10ac24080330d66 0x15d4031818e8857) (w 0xdec2f085dd12e2 0xc8452582950532 0x1bc4231875505f6 0x16ac22384490e8e))) (q (q (w 0x1e1c2b087650bfe 0x1d8c39b418f87f6 0x1b1c0c785848eab 0x1544082875507f2) (w 0xd84428442b8856 0x16163ca837505e6 0x8bc04b8265018d 0x111c22584490012)) (q (w 0x1d942e5864d0bfe 0xfec5ab85810f0e 0x14ea063c0330e26 0x147428d85750532) (w 0xa1c4e78ae2845f 0x2bc5bc8a8d02ae 0x172c06c8431133e 0x31c5ab80090b02))))) (q (q (q (q (w 0x31e08280330856 0x31c35980ed0011 0x7c2019c0330856 0x1c82063c21302ae) (w 0x3b62ad80338066 0x22082c3df0e25 0x1cf2215c7c10776 0x1cdc3a38b411056)) (q (w 0x2f406f81048a37 0x110c1cc86551356 0x1d9422287870bfe 0x41419a851a820b) (w 0xcc2ab865f1052 0x1022082c0ed0d8e 0x1c4c3e089ab01a6 0xcc08283f907f6))) (q (q (w 0x2bc456410581da 0xf6c1d687128a37 0xdd403f82fb0012 0x8ba28ec39906f2) (w 0x8542f08a43036e 0x14743818a3f0702 0x110c1cc89150786 0x193439b873d08ee)) (q (w 0x11143c385ff0b02 0x8bc572438186b2 0x132424e81bd0a6e 0xe0419a875b0986) (w 0x11dc326882906b2 0x1cf42c0865f0eca 0x13b42ab87370e8e 0x2d5c01980ed020a)))) (q (q (q (w 0xfec215871281db 0xcc08280ed07f2 0x42c019c0330aa6 0x1574076c0330f86) (w 0x8be06f8612820b 0xe0600480fd165d 0x412215c77d147d 0x1564082c0330f5e)) (q (w 0x1b1c0358a3e8a3b 0x1c4c39085e5031e 0x4145ab804b008a 0x195a022c51d0066) (w 0x8ba0c7c0450a3a 0x1c022818f16c6 0xcc1c08045820a 0x1a040568008831f))) (q (q (w 0xcc022818f16f6 0x278a022c1050aae 0x1aba082c00901fe 0x88c07f86a5125a) (w 0xfec0828764831f 0x1ddc59341058e26 0x29405685170a32 0x1c4c24081050156)) (q (w 0x21ba052c0450066 0x3d406f8733031e 0x118422586c70902 0x29401980f501be) (w 0x3b4022872108da 0x12c035842a81db 0x2d5c07680330012 0x3b64438a8c80d7))))))) (q (q (q (q (q (q (w 0x1ac05580ad0bce 0x12040228033014a 0x1142a880450aa6 0x11623b8a6e8067) (w 0x2c2a035c0330e91 0xfe41f940a5850e 0x168400e897a820b 0xc2a9855b0aae)) (q (w 0x4ac088418f800a 0x63e0af818e845f 0x1721bec44106f9 0x9c1be405d85be) (w 0x36c04180050b42 0xe062af845c86fb 0x21d21bec55306f9 0x7fc2d181970aae))) (q (q (w 0x1a9c36f867305ae 0x1c4c0a2846b0262 0x140be855f0b42 0xdf435d810301b6) (w 0x10ae098817c86fb 0x43c0c7855306f9 0xdf600285a0831f 0x104c1f98439114d)) (q (w 0x63e0be818f01c2 0x8bc0be44398f4a 0x229a22ec0050006 0x9c22e887111ca) (w 0x38420983f307ea 0x63e0be818f0872 0x49400f85530b41 0x10e60c7800501b6)))) (q (q (q (w 0xa142df822315c1 0x168c17581450b96 0x1fc2230c1970abe 0x156c21c446d867a) (w 0x1476239817c8873 0xc439808308a1 0x114221cc439031e 0x38420983f50042)) (q (w 0xc0be818f0872 0x1b7c16b8460831f 0x4ac0ff846b0d4e 0x21d40af86bb0e26) (w 0x5f42a985570b42 0x10ac43b80db000a 0x1fbc39c44398ab6 0x14de39d872f0d32))) (q (q (w 0x1ad435887ef0d0d 0x1186230875705ae 0x1bac37387ef0d19 0xdf2230c4610dde) (w 0x4940878553101e 0xdf606d84390106 0x1a8221cc1810441 0x25ea2d1c7490fde)) (q (w 0x16ba32bc15f010a 0x57c04085a1021e 0x16ba340c0e1000a 0x220c358c771087e) (w 0x1a0407080050b42 0x1a062a9855b06fa 0x1c0c342806506dd 0xdbe3a386f10e7a))))) (q (q (q (q (w 0xeac359c4850935 0x1a040b288d5062e 0x1f841c0437d86fa 0xdf62ab837c8703) (w 0x193c24482f10a75 0xe4c2e585cf0c3e 0x157c24f875d071a 0x252c2f442f18536)) (q (w 0x11dc178887d103a 0x2c43c85550e1e 0x19d40c787110f4e 0x5f4097887b0856) (w 0x114422e85590e16 0x1b6400188730106 0xb2c142400b86fa 0x11740058165031f))) (q (q (w 0xc14439808308a2 0x16ba005c37d0006 0xb2e005837d08ba 0xe3638b84690df1) (w 0x63a1c9c0051325 0x144c8418f93a6 0x11762aa82ca8857 0x1a0638d84690df9)) (q (w 0x38422e8b4911dd 0x11a4390445d8016 0x63c16544698e06 0x1422e842b0b5e) (w 0x2e00580e106fa 0x22620c7c7e115c1 0x8dc29342cb821a 0x154c06f87a486fb)))) (q (q (q (w 0x2e605c811c8857 0x145c209840b0a5d 0x8fc1d785e716de 0x1df42d7440b82fa) (w 0x102c22ec00900fa 0x1e9400585510902 0x205c33845278aa6 0x2292297c2e90eba)) (q (w 0x8840a0885b1392 0x4bc07f804b03e6 0x1ec09887c71372 0x1454287886f0502) (w 0xebc00485550aa2 0x1e942158527133e 0x10ae005817d0aa6 0x149e42189d91081))) (q (q (w 0x1b0a2d6c4110b59 0x1a3a35dc1f903e6 0x118436347338fde 0x4c438986c30a6e) (w 0x424218812f0256 0x156c2ab817d01aa 0x14de03e856e88c3 0x118600584610012)) (q (w 0x19543e08471126d 0xb2c3dd81250012 0x118406f87558f5e 0x1c02230c00b02fa) (w 0x2b2c23586f90e66 0x4bc09888770412 0x1af623086bd02fa 0x241dd855b1355)))))) (q (q (q (q (q (w 0x1ebc4cf83ad0e67 0x2c23086bd01be 0x2c00444618856 0x1740a146bd8a6e) (w 0x8d44fb82a10cb2 0x4ac09881b5043a 0x424218862f10de 0x2c35e800701aa)) (q (w 0x5f423085570856 0xb2c3e0800880bb 0x5f402e80df0826 0x1c0a02ec4610016) (w 0x1740dac71308d6 0xe94229831c843b 0x37c209899f07ea 0x5f4230805d043a))) (q (q (w 0x1e9402ec42b0016 0x1a845b886c6843b 0x1ad407b83808597 0x1d0a1c0c71f0dde) (w 0xfe41c087370596 0x4ac361822307e6 0x2ddc4378655025e 0x5f42d7843100ee)) (q (w 0x87406f805d0016 0xde426981b28597 0x55c42d822103e6 0xa1420a80870262) (w 0x2ac48083f310de 0x5f41658107015a 0x87406f800b0012 0x21941e489248597)))) (q (q (q (w 0x37c165841307e6 0x10ac10e805d0b5a 0x206c4d542cb82fa 0x1f42d78a25009a) (w 0x87406f82cb000e 0x14ba10ec42b0016 0x222441342cb8abe 0x172c30f849f091a)) (q (w 0x24921c0c5cf0c9e 0x5f42098a15087a 0x96416782ca874b 0xe9440082b10702) (w 0x55c0f6812f0256 0x4c414385af028a 0x195428d80ad050a 0x267c30983a9015e))) (q (q (w 0x21cc1c6868101be 0x5f4215805d043a 0xd94307405d8016 0x8762c2830910a2) (w 0x1d6a1c0c2170ec1 0x24bc1a285e9065e 0x10ec23987f1071b 0x155c3eb87cb06ea)) (q (w 0x1740be800b0cb2 0x2c3aa43a58f4a 0x10ae1d280df02fa 0x245bb840b0ab9) (w 0x120440d837900fa 0x214c42884df06c2 0x210c215800b0826 0x1741d2817d01be))))) (q (q (q (q (w 0xde432a899c80bb 0x11cc1f9885d1036 0xe9406f884300ba 0x5f202ec17d0016) (w 0x1740da43a588e2 0x10ae06c89a08817 0x155c21b8a1f10b1 0x10f6195831c8863)) (q (w 0x1ebc21583ab0e65 0x102c00580df133e 0x17602e846900ba 0xed421380f10a35) (w 0xd1c4c343ab878a 0x3540848938868f 0xc2c1d583470012 0x1b1a229c9430817))) (q (q (w 0x172c3af846183c6 0x2de4143814505da 0x48422183b50a36 0xde436180630246) (w 0x4c42af846d1036 0x11cc229841b0ab6 0x154c242800b02fa 0x1702229c05d0aae)) (q (w 0xa6c2e8452f8fc2 0x14bc338868d0b5b 0x16b433e452f8e92 0x88c297873b0d32) (w 0x48c0a280090162 0x1b1c1a3844100c6 0xdd41bd849b07a2 0x2c20584270756)))) (q (q (q (w 0x156c536813108e6 0x155c2558553090a 0x114c095812f00ba 0x74410d434782fa) (w 0xd1c45f84a909fa 0x155c53684850cda 0x114c098855b0aa6 0xbe21a3c05d02fa)) (q (w 0x17421d83750616 0xd1c0be844d089e 0xeae03e85e4868f 0xd1e0da83470f49) (w 0x234a205c93f0011 0x114e2428009167a 0xfdc10d885b0a35 0x2c54048800901aa))) (q (q (w 0x1dec4c6866d02c2 0x214c19e892908a6 0x102c20984150822 0x1de4188837b0092) (w 0xd1c02e800b02fa 0x2a544dc8b6088a7 0xf9c22180490112 0x156c2ab84851286)) (q (w 0x5f409884730aa6 0x114c1a387af0b5e 0x218a297c00b00ba 0x5f406f852f08e2) (w 0x1d2c211452f868e 0x113417c830f095e 0x14bc20988a7089e 0x11a41a3805d02fa)))))))) (q (q (q (q (q (q (q (w 0x114c234452f88a6 0x1b1c3f086ec8b5b 0x5142af86f10d0a 0x37c003807b0b42) (w 0x154c2ad812b0262 0x1ebc2d7806302fa 0x17061a3800b0b5a 0x2a5414282531391)) (q (w 0x19b42e0808902c2 0x1ebc2ab84850b5e 0x11cc09585ad0aa6 0x37c229800b0262) (w 0x14bc0be805d068e 0x2c47585ac8017 0x2e02e852f02fa 0xfd428a84930509))) (q (q (w 0x22bc4b2405d87e6 0x114e19e8852868f 0x1dac1b081eb09f5 0x14be3bc898d0faa) (w 0x214a2d6c33f10a5 0x14bc0bf45c189be 0x16d4261452f890a 0x16d60a2847504e2)) (q (w 0x1de43b583410815 0x1de41a4840a8ba3 0xd7c3b543498416 0x214210ec21d0ef2) (w 0x17961af83650ef2 0x6b232cca7f10c9 0xd942ac84d50cca 0x14b417c814106be)))) (q (q (q (w 0x1ebc221468187a6 0xd0c04489ac8d7b 0x2c42a83e70d7a 0x5f442984850262) (w 0x1a2c14d88c88687 0xfda376c00b0db6 0xc5c47c80dd0aee 0x1b721a1c4850686)) (q (w 0x5341b745778016 0x1cdc363817d0262 0xd0e1a1855b0aee 0x10fc004877112f5) (w 0xdbe092884d021a 0xfa606e83e90d79 0x20435e83ad0f3d 0xdbe0ec83e906de))) (q (q (w 0x1bb440a88c90e91 0xd0c2ad836f06c2 0x5f4429841507f2 0x1cdc3fd86848687) (w 0x1b1c1b7c17d0262 0xd761ae86d687d3 0x5f421fc1311659 0x209c3ac82ca8ddb)) (q (w 0x5f4098812b0e86 0x19416b809a8e67 0x1b5433786b90d92 0x1bb235cc6cb0d46) (w 0x16a1a1c5530686 0xd0c234403f807e 0x5f42e088c88687 0x1ccc39b45c187f2))))) (q (q (q (q (w 0x11a42ab83428ddb 0xfe42e086ec8687 0x14741d283428b83 0x6d4234817d10c2) (w 0x1b1c04389788687 0x3dc15f818d1682 0x82c37885d10fc2 0x1adc390800b0aaa)) (q (w 0x1a143ae85cb0b7e 0x5f422a813108e2 0x1d0c00586dd051e 0xe963a48343043a) (w 0x250c09185131121 0x32289c3110faa 0x1bc439b86c705f6 0x15543bc881b06ea))) (q (q (w 0x214c1fc88c906c2 0x1054350800b0dba 0x5f4098868508e6 0x14ec2898a5c801b) (w 0x1d0c3ae85cf0c9e 0xd0c2af8685001a 0x10544b3813107f2 0x2c0be83a508e6)) (q (w 0x544245400d8e92 0x11dc2e582f10c3e 0x1d0c39b875d14ba 0x1d1c36e873d0d0a) (w 0xdb410e86a102fe 0x259c098848507b2 0x546005817d025e 0x1b1c031836f0aed)))) (q (q (q (w 0xd0c2f4881b06f2 0x2c0be812f12ce 0x17543ae8684843b 0x8743a188270ca6) (w 0x11cc1fc852f0e6e 0x4bc098896702a2 0x341a1800b02fa 0x35c499400d8e92)) (q (w 0x1cd43fd86c482a3 0x1e341f9421d8d06 0x25e2178c3ab0416 0x261440d8313099e) (w 0x1bc21b7c00b010e 0x27040318125020e 0x240a687fb01ae 0x172c2d987470e6e))) (q (q (w 0x3741f843a595da 0xe9436e43138626 0xf1c1b786c70626 0xeac2f2885105f2) (w 0x259c1a186850692 0x11cc098800b025e 0xc4e006855102fa 0x21c40d84d312f1)) (q (w 0x784363436f8016 0xde426a8063031a 0x5f4239835f1156 0xd24105836f0906) (w 0x1d7c17883c708be 0xdbc36182ed0b96 0x4ac239855f0416 0xe961a4817d0262)))))) (q (q (q (q (q (w 0xe921ecc7e10de1 0x4bc00589670626 0xd0c006855102fa 0x15642e043138e92) (w 0x259c1a185ad0ef2 0xe96005817d082a 0x259c1d2821d0db5 0x206c3bc84150016)) (q (w 0x16b41bc807700c6 0x34189834302fa 0x8764308472801b 0x1af2189c00d02fa) (w 0x19441ba881d07ce 0x341a1817d08a6 0xc4e3d2800d8626 0xe960be847310c2))) (q (q (w 0x4921f3c00306a1 0x154c18943f1865a 0x1754157868488a7 0x14ec53b86530d8e) (w 0x23243ad849d09ee 0x155c09883f90abe 0x259c1d283430626 0x133e005817d025e)) (q (w 0x125c0a282710db9 0x16cc327853b093a 0x4942e585cf017a 0x1dec3a183730596) (w 0x157c2ad8441099e 0x2c4b381310256 0x1b0435e8557090a 0x114c0068427078a)))) (q (q (q (w 0xc4c1a18861025e 0xb2e1d283f902fa 0xe3439b855b0e65 0xe9400683f90596) (w 0xd0c005812f12ce 0x1bba165c17d0626 0x1ad406087b10ab6 0x1c4436d87450d3e)) (q (w 0x4ac09784530596 0xc4c006800b02fa 0xb2e0958824801b 0x34439841108e6) (w 0x340be8a9902fa 0x10dc1f743138f4a 0xc3e0be8411061e 0xc3c09884311659))) (q (q (w 0xc4c0be841108e6 0xb2187c1b5001a 0xd0e27e83330306 0xdce354846b0d4d) (w 0xe36387846b0dfd 0x11ca1d2c5530625 0xc4c42183ef086a 0xc3c184817d0822)) (q (w 0x8242d14411801a 0x32213c7370e86 0x10c6189830f12aa 0x3442c832b12a5) (w 0x1c4a195c313061e 0x4bc0988685084e 0x10c42ab832b02fa 0x1a32195c4110626))))) (q (q (q (q (w 0x1252208c6890736 0xcbe1948485065e 0x18c19783e90aed 0xca4440898506f6) (w 0x341d2832b08e6 0x4bc4b3830f0626 0x1b2a006c00b02fa 0xc3e00586cd08d6)) (q (w 0xc4e347846b0d21 0x145a194c55308d1 0x148c1d385490482 0x248c4ce83788483) (w 0x4ac005824108be 0x82c2e8848102a2 0x5f4238800d0652 0x1b6438985550aa2))) (q (q (w 0xca445387128653 0x154c006817d0db2 0x12bc21b8a1e8653 0x11c4234842310c2) (w 0xca400681b502fa 0xcae254890e836b 0x11ac06087b10dbd 0xe342ad830f0e26)) (q (w 0x229c43983730626 0x4bc095800d036a 0xd420dac32902fa 0x5f440d87671246) (w 0xaba187c00d0016 0x1b1c23b814d0ea2 0x1a143a3873d0e6e 0x244424e81310abe)))) (q (q (q (w 0x11c4194800d0846 0xc4e00586dd02fa 0xc4c197c28d0db9 0x4bc0da86a1061e) (w 0x1352187c17d0016 0x22ac1548559105e 0xf1c340845f0a92 0xeac178836f10ba)) (q (w 0x244425a8483061e 0x253c211820b0256 0x34005812f036a 0xbc60be84710652) (w 0xbc432c83490ba1 0x6d4194820b129e 0x1c4c006817d08e2 0x10ec2c842f18db2))) (q (q (w 0x108c43084af096e 0x155c49884710652 0x5f4178844f089a 0x1e92178c00d036a) (w 0x5f400682f1114e 0xc4e0bc89fc861f 0xd262c984a9092e 0x17dc1f080c10821)) (q (w 0x1f84346436f8ebe 0x172c17682eb051a 0xe641a486c306de 0x18c09085770886) (w 0xdd41bc871305f6 0x11b440d855b1146 0x4bc095800b0abe 0xfe445381b50262))))))) (q (q (q (q (q (q (w 0x341788473083e 0xc3c194848502fa 0x2c2ab87a48017 0x5f400682f1114e) (w 0x1f741d388bc8017 0xf4c28b400d8826 0x69c4bc417d878e 0x7e43218748836b)) (q (w 0x2312178c00b09f6 0x20541788ab30d76 0x7dc35c42f18016 0x13ec02e88c703f2) (w 0xfd42aa855110b2 0x180c2178b34861f 0x51417685cb0ebe 0xa0414286c7050e))) (q (q (w 0x2acc1ae86bb0fb6 0xe6422282f1061e 0xbc600583f30a2a 0x1bc438c8b330f1d) (w 0x172c3af8603085e 0x1e143a1430f8016 0x20f4187c30f0653 0x174463859b0d8e)) (q (w 0x22dc2a48545050e 0x12c455831d05e2 0x143c088845f0006 0xfd41cc83af078e) (w 0x48408f882507e6 0x1114095812f0262 0x44607a85550aa2 0x1a12178c3d905c9)))) (q (q (q (w 0x7cc363836f83fe 0x190c36a437383f2 0xe960058580871b 0x1a1438180650135) (w 0x158c3a1409b8e7a 0x1c0c5008720874f 0x8400443e18e7a 0xfcc1fa8125075e)) (q (w 0x1e621f4c1110f9a 0x1440fc82f1031a 0x22ac1b3835f09f6 0x1ffc17844118fc2) (w 0x5f4510822303f2 0xf1c1f784910b92 0x288c25e841108be 0x154442c88250aaa))) (q (q (w 0x7540d7417d8fc2 0x7e41b984fb009e 0x1f840be86c70136 0x155437885550aa2) (w 0x5f65aa87208137 0x1bc20eac35f0695 0x259c04d834b82fa 0x1f8446d409b8aaa)) (q (w 0x26c378800b1566 0x155406f812312ce 0x1d2204dc12f0262 0x172c3af878f071a) (w 0xdce00587e105ca 0xdcc36486430ddd 0x13ec41e43738016 0x259c1b9838d83f2))))) (q (q (q (q (w 0x78c1d38ade86e7 0xa1c0a28a5b107a 0x174140828510b2 0x1b1c22f88ab06e6) (w 0xf1c28a831d00c6 0xfcc1fa81250f8e 0xc2aa85510136 0x26e09788250262)) (q (w 0x172c2df817d057d 0x63437887e105ca 0x13ec028828703f2 0x143c45583670a92) (w 0x233c006889f08be 0x26c412855103aa 0x362aa811107d2 0x7cc31e81cf0441))) (q (q (w 0x182c1f0436780a2 0x5f41b9c2bf0b8a 0xd9e3f08367031a 0x1443578053022d) (w 0x1f841b9818d032e 0xb9c2e6858b02fa 0x1f841b386c70d86 0x27a2029c6f10262)) (q (w 0x341ae8053051a 0x15440ea8555088a 0x4441f4812f0262 0x20f41a5830e801b) (w 0xc742a488b7050e 0xfd436383990a1e 0x34091807b07e6 0xc2aa8551088a)))) (q (q (q (w 0xfa404d88250262 0x1742a2400d8222 0xfcc1fa850f063a 0x44404d800d01be) (w 0x4ac41283e90006 0x14e51f872c801b 0x36006845b0252 0x19c202ecb030e59)) (q (w 0x11c4006409b8252 0x15ac44a41118e5a 0x36088800d0016 0x28fa088c3830dc9) (w 0x5342d441178252 0x12d448f41d58016 0xc3e09586b485cf 0x279218ec3830e59))) (q (q (w 0x8540fa43678016 0xe9e005876486e7 0x11ba1f4c96705d9 0x2c32d44118016) (w 0x10c62b38748884f 0x19ba21ac00b160d 0x1baa226c67b029a 0xcc2088c6df0222)) (q (w 0x58c24d433182b2 0xf3444f4317862e 0xc7438143cd878e 0x1cc40a686d6889f) (w 0x11a6005866088a7 0x188a235c00b0c85 0x219c140446f8016 0x227c1e68a048907)))))) (q (q (q (q (q (w 0x36400443cd801a 0xf6a24ac28513aa 0x2c21743db8016 0x10b6005842c885f) (w 0xf921f1c00b07c5 0x2c1ef43e58016 0x10ce005843287bf 0xdc21eec00b07b9)) (q (w 0x2c20743718016 0x12de005889c881f 0x197a267c00b0ac1 0x2c3c3450f8016) (w 0x145600586628a27 0xc1a160c00b0581 0x2c4b143078016 0x14be005876e8a3b))) (q (q (w 0x28322afc00b1229 0x2c44d45618016 0x159e00587a28ac7 0x2b9a2bbc00b1059) (w 0x2c4d945818016 0x164e00585fa8b17 0x28ca2cdc00b12b1 0x2c56745a38016)) (q (w 0x94600582508b53 0x1dca2d9c00b16b1 0x2c01945bf8016 0x17060058af68067) (w 0x25222e2c00b16ad 0x2c12345c98016 0x2e005806a848f 0x13ec451836111c1)))) (q (q (q (w 0xf3643083cc80d7 0x2a922e6c1f30d8d 0xb940f081e30526 0xe842f985d50b56) (w 0xbfc19b87cf06e2 0xb962ff83e28527 0x292c39b85e307b5 0x104c236892e8743)) (q (w 0x73c08c803e8b9f 0xfe27d836b0126 0xf6a08cc57d07bd 0x120c28b457d8fb2) (w 0x17460138a868907 0x242f1ca5106f6 0x1e0a2f2c483047e 0x1b1c2d585f3832e))) (q (q (w 0x9c1f18af50c02 0x86a2fdc2fb063e 0x180e1bc80911036 0x16d619585b50931) (w 0x1f3c056811d02f9 0x292c28b839912ee 0x1b7406085b50902 0x964129825b053e)) (q (w 0xda426b84e30286 0xa1c2a1818109f2 0x1554378871307f2 0x154439e8703066e) (w 0xdc21b4c5530e42 0x17bc34280e7011a 0x18042fe82150b0e 0xa3410f83e30d8e))))) (q (q (q (q (w 0xa4a046c3370182 0x4ac03287e102fa 0x86410786850d8e 0x1b7424182370286) (w 0x1f4c2408a4b011a 0x151c52f849d096a 0xfe427681f906d2 0x154c39084130e26)) (q (w 0x1a842a8873d0fe2 0x1c0c2aa86f10842 0x39e11b8482811b 0x87c3638aa31481) (w 0x39c36e80c1051a 0x1f4c0a184811496 0x242c24e84a90a86 0x39e27684fd13fa))) (q (q (w 0x22fc4bd84e312ad 0x84013800314be 0x39c046887f0632 0x1fc42a984130e26) (w 0x155421086a10aa2 0x138c301408d883e 0x22fc27e875b0302 0x86a073c4a914be)) (q (w 0x16dc5584293930a 0xa4c10786c7029a 0x17ec1bd80630122 0x179436e80c1051a) (w 0x7e440984b50a86 0x24bc03588df0eb6 0x23407384810e6e 0x1fc439e86a10de2)))) (q (q (q (w 0x154c2a885550e26 0x107c210841307f2 0x3041468856811b 0x65c39b86dd029a) (w 0x5e4363849704fe 0x7e427181430426 0x1bc43f884fd09f2 0x104c39e87130d42)) (q (w 0x1554288850d0842 0x150429e85250aa2 0x17b41b8408d811a 0x23423940e785fe) (w 0x2b5a046c74711d2 0xa4e2a284f90a46 0xb8445180030f65 0x1234031890286d3))) (q (q (w 0x17bc3b686c706e2 0x159c304818d1682 0x5f419b82d707c2 0xbfc39e86b70de2) (w 0x127439b83690e06 0x15442aa8293119e 0x234222874708aa 0x23416587130e42)) (q (w 0x22165c08d08e2 0x1a121b4c1510756 0x18c0f081ff0262 0xcd42e183790f52) (w 0x1f8407b8567057e 0x15442aa86f11682 0x1d1c00684450226 0x44e1658721011a)))))))))) (q (q (w 0x4d425983090685 0x4de2098455026e 0xd0e1ba885d07dd 0x37c2aa84810481) (w 0x117c105815106d2 0xa4c2548923108e 0x104c1058137104a 0x2341658747001a)) (w 0x1adc08986c71036 0x34209820b026e 0x3604682cb0e8e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,21269980672137193424543189720009203790),(5,9150620989088540393569),(6,1121528813467680882),(9,10847144907794660253719),(12,109962371203209),(13,109412682498185),(17,6899911046515666509959),(23,1049431081818857606),(25,74961887142613322904313953),(30,1121515068766748853),(31,8892393614000101343387),(34,109412029908202684592807978),(41,15034073232),(46,16107962574),(53,596757829582484924594896044208),(60,7637744776267170939016),(70,1121528813467697266),(76,33851841631294956146851856),(77,102265117949968),(78,6368958884011645846577117779017768),(82,824256598410469415),(92,4462655056206179551408873255616652),(99,1085468127255675049),(101,118211795427475),(115,31435871780660140250316814),(118,5030639288877022623496438497558675),(124,1824007880823758854),(130,118211594076249),(136,1080987069697179706),(139,13825712225),(140,26599578134316626766872598),(141,8302016736649549545627),(157,222104838832168),(168,133605160050835),(169,6125540256393235927987932551790632),(170,4169401056006534234161),(190,119857236893723),(191,74962330121229603585056975),(199,11585257898659300130863),(205,32038452888361113923944458),(206,32038674276311596202786826),(218,69520134529876093897367686),(224,5760432135305558998191031128924186),(228,103915594293390),(233,132503836164269),(234,4722830383870988599310),(245,100067437764751),(257,594281947880267333963476230187),(258,1914089222441812010),(261,118761685901447),(268,132503232192657),(270,123709756735688),(271,31435871654542306642878486),(276,11437247068317056942099),(279,8302016720153049448586),(280,75264561576132708304052391),(289,56826413423925238221193362),(291,4722875442959959416861),(295,10537361542),(296,38690090853206458142302296),(328,13872496542762679066649),(339,1121523315305160857),(342,136351858475160),(343,1441222253261217809),(352,576493191252230170),(367,12685099164),(368,579425459774628592790361669766),(370,1932092624492609558),(371,1121528812863414441),(375,9187564044322335940742),(376,1441254145809383472),(384,103375480398456633684475911),(386,12282159242),(387,846849518089030855946956030024),(391,136354542321692),(393,136905372278951),(395,1040455773166362759),(397,8523413693231168536710),(398,15033311311),(404,175937967030319),(405,75264524642109967430238414),(406,963870386017198219),(407,12214280217),(408,1121523314097250473),(413,12618009843415447429145),(417,8154433776310527000774),(419,8929264587446643253417),(420,9187564043226314096814),(421,119859250954267),(430,1080977172481572918),(435,6510313560),(439,9664077871),(440,1504245711217672206),(441,1085463728604979342),(446,8966135550450710536373),(448,8892109845987662585992),(452,932341891634380939),(454,129752036155439),(457,8929206034605582499975),(459,4132449017765693030416),(461,747786511497275891038583717902),(464,69520835154827789103456338),(466,3383424),(467,70375254491224),(469,15772278923),(477,968374536943911051),(479,112443752355270242096021554),(480,1008919578443644982),(486,69521536658088626178605256),(490,74054823978158554413744268),(492,12483526717),(493,1540279456911474758),(494,12617969311018801217558),(495,1540279456911474710),(496,12766200861180407021594),(497,1540279456911376406),(498,1540278906820018198),(499,1053962173263995015),(500,11807033199947460640816),(504,7896026203352466571403),(514,1089984369185931377),(516,136349643186265),(517,8523368657784717525126),(518,136903762043084),(519,436899747295887408),(520,1585337444088905816),(526,136903761952921),(529,1121529363693281496),(531,8590426160),(532,614085967264501865862002835606),(533,69521315270132644193656966),(534,1558296054712647754),(535,1558296054712647706),(536,2031745),(537,1558295504352788506),(538,7583793199),(540,1080965627274166416),(542,1049465170840576134),(543,16107970766),(550,8486322008206566809616),(551,15034073201),(552,100615649869962),(553,8855473083357954695207),(555,123709555277981),(557,123160135155868),(558,968387731620249734),(560,1360182748199043086),(561,12618090910408166268998),(562,101167352037514),(563,34760233285634986286137366),(564,3440768),(565,8120623152),(566,9187491979034602627275),(567,576511335945879578),(577,604188189753717388217981264050),(586,7932924208295196278922),(592,36573880323514957748928556),(593,8486331036855090684078),(594,33853797224871843798024232),(597,132506856513737),(600,1103503417291497651),(603,576491542320398358),(607,9150666051479267508390),(615,3539072),(616,16242204843),(626,1090003065044598898),(631,13208765035231608365154),(639,1085495067303846033),(647,3408000),(649,3506304),(650,3473536),(653,116010826260627),(654,12765561280206010277917),(655,130305953980587),(656,162181455118376),(659,8302003220902327795859),(663,4722884455657577693222),(667,14698537099),(679,1121523865061097589),(687,576524531696156754),(688,53330005327897),(689,576493741612089370),(694,213856219643910),(695,120410415939723),(696,222652312666118),(697,213308745809960),(698,224853617901608),(699,4722848401019082522671),(700,3449191),(701,136903694680169),(702,31435871735624144177905702),(703,3547451),(704,4722884455657577725994),(705,3318031),(706,74962293200719308108980422),(709,576487143736950822),(710,3514653),(711,3547421),(712,8855486620551492485288),(713,4722830383871055749134),(714,220455571390504),(715,3187043),(716,3187015),(717,576493741612023834),(718,136905372541104),(719,1080987068086222902),(720,8929061901822569136274),(721,53330273763357),(722,8486511180284925698087),(723,1085496166949920910),(724,4722884429816101527578),(725,3547439),(726,8670983143871089336523),(727,118209782169742),(728,134705007132872),(729,846820508149126327687409426454),(732,9187577545776375971992),(733,3449175),(734,3547447),(735,576527279736946744),(736,70372502659089),(738,1117024664419303521),(739,14430101639),(740,576527280340926520),(742,96768432914478),(743,9187514500331408662735),(744,109413756493959),(745,118211392954503),(746,3547457),(747,218258695880776),(748,13873392827809613414425),(749,3318091),(750,222656742391880),(751,7896138818633998917771),(752,224306009833544),(753,113811803005063),(755,1094493471136735379),(756,9150670556728431042760),(757,1121528813870399654),(760,3514703),(761,91277847448039477437923375),(762,9150639005139001606187),(763,3383639),(767,3514711),(770,3416411),(773,3514715),(775,9150670556728431050952),(777,599232500292500697545736077446),(778,3514721),(779,824256598411174023),(781,1441222253462618141),(786,11585073225236054728730),(789,284758853980834210783664201807),(791,69520134534379144305860742),(792,3481963),(796,4722848418613416312911),(798,96218677321870),(799,3416435),(800,3449203),(803,4464621029226359226415),(805,132505983885488),(807,3449209),(808,1013431426891849928),(810,1035943925054292115),(811,70729798237272470224715911),(814,1040432131183337622),(818,13892935819),(819,284757342233196325944452268058),(822,1085494518957400233),(831,131956429406352),(850,8265123232005697019962),(856,8080642278821190549639),(857,1089999768187879590),(863,1085468127255666827),(864,15503843463),(865,131953073455153),(880,7896044216647773003834),(934,95667176218673),(935,1116971880479072305),(937,9187491977934419378315),(941,132506856521931),(944,6494033116405420875912),(947,968387731553378443),(948,842269349062525062),(950,3481959),(954,13893189703),(956,127008023109834),(958,13892804747),(959,4021867631414115401768),(960,1058448728514674830),(961,11142297321521979711530),(962,175929444204591),(964,1080949679992578107),(965,13892698183),(967,11142315338119512449038),(968,7637848342013284106256),(969,1396182408629731366),(970,1053962173465329862),(971,113813212414091),(973,1044962122311065775),(974,1121523864993988761),(976,3449143),(980,3481903),(981,8264798949191549976654),(982,1441222257623359536),(983,14698111110),(986,1878064824006098994),(987,9150593984536427307062),(988,1117015865104793657),(989,113811198787734),(990,113811266068650),(991,213310893555784),(994,12550627462),(995,96217603424395),(996,102816082477195),(997,1049465171377447046),(998,14429642890),(999,27506309415048039130251290),(1000,34760011924706101771681818),(1001,136904834941030),(1002,127008023109774),(1003,132506856521932),(1005,1040432130981970062),(1007,8929260079443331440723),(1008,10469482555),(1009,842269348726947979),(1010,8634085096041432768608),(1011,102816149790859),(1012,972895731307430035),(1013,102816686727315),(1014,1035947225669755014),(1016,136904298930380),(1017,16174678125),(1018,8486470663288824971407),(1019,833263249520951440),(1020,8486484158686758821927),(1022,113809588076679),(1025,31131758528153741401669642),(1026,32340684347767820887670790),(1027,837748151007264784),(1028,10335928343),(1029,13651113095330943262770),(1030,11142315338119445266446),(1031,113810661818503),(1032,977399330801049742),(1034,136349642858551),(1036,136905372827849),(1037,13893189807),(1038,13893189767),(1039,13208332681418425950255),(1040,130872714015405558066536474),(1041,129207314800782),(1042,121510666248348),(1044,3416427),(1048,75264635363109004216041653),(1049,136905372786737),(1050,1966209),(1051,792729752087707787),(1052,108208048306936699987705926),(1053,113809252540554),(1054,131951059410991),(1055,113810661916807),(1058,15101239507),(1059,1013428127551553686),(1060,995413729243398294),(1061,113813010833543),(1063,1080963428250878096),(1066,8523413684433464967302),(1068,132506856521949),(1069,136351858401432),(1070,121510196502728),(1071,1121529363693240532),(1072,123709890977992),(1075,119861331779735),(1076,13893157015),(1077,1914089222441615402),(1078,927843787484176442),(1079,8486326530506415587462),(1080,1094477526070509718),(1089,599232499111764944048062873743),(1090,828762948294213779),(1093,1121520016703504534),(1094,130307833176236),(1095,136905372786864),(1096,1040449725517127830),(1097,1837521979918901324),(1099,1035925232752582790),(1100,113809789468811),(1103,8486475169637500305608),(1104,1121530462130856089),(1105,1035945575932575944),(1107,136904298954967),(1108,8486331036855090659496),(1109,130307229155533),(1112,1121523315976364201),(1113,8560329705974331457736),(1114,1040455772629491847),(1115,1121530463808970968),(1116,1058472370632253645),(1117,1080992019110232231),(1119,136905372827879),(1120,1441214006856900633),(1121,1053937981860438159),(1123,128106460790951),(1124,1085497260689260600),(1125,981886983818403975),(1126,133603012305043),(1128,100615380738099),(1131,238052857839672),(1132,2170475350252355925755882562535503),(1134,8486466158039527440518),(1135,8486466158039729242251),(1137,9187564043225576104141),(1139,1035945575932559499),(1141,1085494518890602715),(1142,73148498570860252624249006),(1144,118761685926041),(1145,4132561606655254822952),(1146,8929206035155875692742),(1148,127008760782983),(1149,198465338834984),(1150,127008761258150),(1151,226507985715248),(1152,101167351947411),(1154,1094477526137757831),(1155,1089998115900416135),(1156,132506923630797),(1157,1121528812594921645),(1158,1121523315976560841),(1159,8560329705974532849870),(1160,9187568552323835470040),(1161,1121529364297220297),(1163,132506721919145),(1164,842273746773524627),(1165,1121529912375042229),(1166,134706416484541),(1168,797232803033186448),(1169,1121520016703463627),(1170,75264561576132710451806408),(1171,38689869442725882091987023),(1172,129206509478086),(1173,136904767873081),(1175,1035947225669820618),(1178,133606837706953),(1181,13893157009),(1182,1089990971155439762),(1184,1630427866859126826),(1185,9150666051479267909830),(1186,1085463729074946190),(1187,102814606057614),(1189,13893181575),(1190,12618090910408166268950),(1191,9187568539678377894089),(1192,34760011924705551143452694),(1197,1121528813870399686),(1198,134706416525492),(1199,1121523863249158325),(1200,599232499111769452597506064552),(1203,136351656902713),(1204,1819520777226526777),(1205,213308745850927),(1206,7383693398171521643463519716663340),(1207,1441222253462593561),(1208,222104838873135),(1209,1121515067826962569),(1210,120406792102030),(1211,981904030141407378),(1212,8486322025257252274310),(1213,8633913992245169733770),(1214,8633913992795529773222),(1215,9187564045425740357849),(1216,1044962122311000233),(1217,132506923172011),(1218,13893157039),(1220,1103514961828012178),(1221,842269348727054478),(1222,1040455773166624934),(1223,11745247375),(1226,118211594363033),(1227,69823804979453883109982342),(1228,13892763787),(1229,8633913992245169840270),(1231,8486470663288824971398),(1233,123159933321309),(1234,6125438744705404038538038238920710),(1235,1040432681274695830),(1236,1035941725024346255),(1237,599232499111764944048062873734),(1239,968382784086392978),(1240,113809856544902),(1242,8855274904080005603375),(1243,111834677736913307106238519),(1245,995415378779332754),(1246,6862977020473640075402),(1247,118209245298823),(1248,11437499272096421175334),(1249,986402131471908998),(1250,85768417288283),(1251,1008891537675518010),(1253,1396146123604959254),(1254,4361238061868040971532107659731082),(1256,9150648038178524889256),(1257,73147945028910507017592978),(1259,75264155684704447117074579),(1261,9799082127),(1262,554663635456598577389639958668),(1263,842273747109200022),(1264,118210855911559),(1265,119857237205085),(1267,56826413423925238221193367),(1269,1008906932315152528),(1270,1040455770549117063),(1271,127558852501670),(1272,96768768532615),(1273,1062978720112394410),(1274,111829881547431942942285874),(1276,13577348635934797389872),(1277,13577348635934797389871),(1278,136905372336297),(1279,132506721837225),(1280,12765628834750780792858),(1281,1013429777422950556),(1282,4908912642396202648349303235002568),(1283,13355929156955920621615),(1284,1121523315976298665),(1285,1835137),(1287,9150548930945954291766),(1288,1117015863091470423),(1289,1117015867252736089),(1290,1121529363693314264),(1291,128648968003659),(1292,7896134288640320413774),(1293,1103483076057931942),(1294,8302021236950171861131),(1296,96768768655499),(1297,128104850071694),(1298,968376736503939206),(1299,8597218683924583137414),(1300,8634058125027780444298),(1301,9187568541327712297144),(1302,1085496714558021774),(1303,9187568546825404866761),(1304,1441218407722090521),(1306,73146875099735434166681735),(1307,10334953487),(1308,96768768688283),(1309,13208386729564038815782),(1310,9664471119),(1311,13825605729),(1314,13208337187767973437478),(1315,1058457524674879630),(1316,8855401009271242760281),(1317,126457662332999),(1318,103916131229846),(1320,101167351849095),(1321,579425459663930110096941596806),(1322,4746653365566915461932287771361414),(1323,113810930253963),(1324,1035941173657477222),(1327,1121530463808970936),(1328,828762948495360138),(1329,100615448576138),(1330,1121523862846480534),(1331,932346290217803914),(1332,100615649910926),(1333,846818694760842776950768074774),(1336,1085496167889240236),(1337,1058442681200779430),(1338,128103306305670),(1340,842273747646120104),(1341,134706416476340),(1342,4949432886693967323635782427803794),(1344,71335294362919492103053487),(1346,1085495065290563751),(1348,102814740267142),(1349,1103498469489172659),(1350,968375087236792467),(1351,8523238036351483216022),(1352,132506654736553),(1353,1121529363692978356),(1355,11437499272096421175318),(1357,8486430115490425069607),(1358,8265123242997524987979),(1359,8633913996085943459883),(1360,118761685925911),(1363,9150620988537844391975),(1364,96218677297287),(1365,1085466478122492072),(1366,1441222257086529583),(1367,9187564045425672904857),(1370,130304208887976),(1371,828762948562706598),(1372,132502896590993),(1373,1950125162796302374),(1374,8523413693231168536719),(1375,932345739992227975),(1376,129207314800775),(1377,132506923409584),(1378,1080981564823355471),(1379,129207314800815),(1380,8486434619096563007630),(1382,316947410622438421332469669935),(1384,96768768688273),(1385,96768768483371),(1386,891425031574052344718489354278),(1388,1080990368231719014),(1389,7504788693721075031186426613301288),(1390,11142099159290017587238),(1392,11585037196439035723823),(1396,8929061902373466005673),(1397,11142189231282564972561),(1398,1441218404903411729),(1399,1116989472665108589),(1401,136905372278929),(1402,932341341542989959),(1404,75264635291046463315312792),(1405,819738704729284624),(1406,788225053955334286),(1407,842269349196734606),(1408,13825351777),(1409,16107815009),(1410,824254950418817166),(1412,12618550336945597931607),(1414,136905372827817),(1415,1116992772810154000),(1416,96723215973965199523151919),(1417,200662080110598),(1418,72846414748459278966317232),(1419,100616455241785),(1420,792372905794208221731897073678),(1421,1121528813870317752),(1422,819734300642910255),(1423,111829881506892948957519927),(1424,9187573055923462537397),(1425,98967926169768),(1426,108203104088588605979025455),(1428,9150639005135377129515),(1429,8855491099955487432747),(1432,117657945514073),(1435,616568194535689516738900566168),(1436,9664602209),(1437,299616854830509825973505589292),(1439,60150553536430057217704076),(1440,128655343083563),(1441,119310837670039),(1442,1040432681274458250),(1443,127008023109771),(1445,1053939631262097546),(1446,8633778846318163615771),(1447,1080981572138696790),(1448,9039918024793645310131),(1449,284758551601751309691830812694),(1453,8634040080387332194393),(1454,8486484144393913065499),(1455,842273747645841542),(1456,74962256293718160435437736),(1457,129206509232267),(1458,123159664599129),(1459,74962293200719306162569384),(1460,118209849516210),(1461,968376736571383955),(1463,1094492919300546707),(1464,4464621029226359152665),(1465,10201538617),(1467,69521167570066619963170950),(1468,8929174493463661822102),(1470,62567150450249943745183770),(1472,1116958685869645852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523274,get4 s2523274 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523274 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20640c081d10285 0x15142a685250b3a 0x34430841f0966 0x462006c08d0e8e) (w 0x7c0b5408d8182 0x4662e7821c8227 0x117a09bca2b08e5 0x29ea10ec4730c96)) (q (w 0x90645b8b1b04ba 0xa4e20184070bc1 0x27ba165c25d0551 0x23b2189c4a90626) (w 0xfcc42e83c71036 0x286c2a4436981be 0x15643594403853e 0x2a32203c165062a))) (q (q (w 0x3643f44235846a 0xa7c50d8a5e88ab 0x5c60b881de88bf 0x74645f81d1111d) (w 0x11c60028655133d 0x54a26dc19709b5 0x16ac58c417182e2 0xbec1f145118baa)) (q (w 0x159e03d89448a7b 0xb3a2c3c007106d 0x7e421345b5831a 0x170e0cb82c08b6f) (w 0x274a2f2c61710dd 0xa8414045ed920a 0x17ee0f6831a8bdf 0x492301c1610935)))) (q (q (q (w 0xc544c246179316 0xec405d80b08c3f 0x41c2f682828177 0xe7c23745ed81ba) (w 0x188e48b854c88df 0x2362321c39f0865 0x25fc45b465388ee 0x121448746558952)) (q (w 0x4ac505465992fe 0x49401287ca8cb7 0xa34046465f86f6 0x73416786dd0446) (w 0x48c10d89210506 0x1bc432f80871352 0x1a841fc80f502fa 0x22fc098865b0842))) (q (q (w 0x12d42a1836109f6 0xe7c3f8833f0eb6 0x104c389846d0e42 0x282c2188835001a) (w 0x2fc1258804811b 0x141428586c7028e 0x261424584c9129a 0x1db431885bb0c82)) (q (w 0x182430382fb0606 0x11dc04684330f9e 0x1c8424e87d3073e 0xcfc236873d0eb6) (w 0xfe4276800d066a 0x108435084130e26 0x20d450584310fe2 0x151c09f895c811b))))) (q (q (q (q (w 0x74444787f70436 0x234451881b0952 0x104c00685010262 0x20d45058431083e) (w 0x2fe2ac873c811b 0xe840be84770de2 0x1cdc525849d0fa2 0x1c8445f84f9073e)) (q (w 0x34222865106ca 0x104c389841f07f2 0x282c41a84310fe2 0x15f2125c08d0cb6) (w 0x110c0a28721073e 0x1ec02083b503ee 0x24c02d821b000e 0xdac24e84b5039e))) (q (q (w 0x140427c803f09f6 0x1c4c20d83f9001a 0x20d421887f10826 0x28e4363403f9416) (w 0x3d415f8a07031a 0x1884221857f1052 0xe8424483990c52 0xb5c23b849d09ee)) (q (w 0x18ac390855b0de2 0x343f884df0e7a 0x292c01f84d7106a 0x282c21884130e26) (w 0x1c0c1fc824b0e6e 0x16e32d86b7011a 0x1b74049ca610d8d 0xbc43128a07050e)))) (q (q (q (w 0x18842ea857f1052 0x1adc37882d70c52 0xa40c1821a839f 0x73c247814503ee) (w 0x47c08481b30012 0x3d4098810d0242 0x18ac39084770cb6 0x3420987130e7a)) (q (w 0xfe45058431106a 0x4360fc808d0e06 0x18fc178892b0a09 0xf6c30085f90baa) (w 0x7e408684430732 0x1c842ad805b09fa 0x138c39e862b08ee 0xc6401f84d709be))) (q (q (w 0xfe400687371496 0x196c2098713083e 0x1fc4125808d0e06 0xfe50588350862) (w 0x140401f84a90cb1 0x10c42098835001a 0x137201fc08d1416 0x13240de80371626)) (q (w 0x17fc41483010986 0xe8c31386210be2 0x12741d0848901ce 0x3439e847709f2) (w 0x1c0c1a983f909da 0x22fc5258737066a 0x20d43f8803f06c2 0x282c21884130e26)))))) (q (q (q (q (q (w 0x1564378405b811a 0x1c84333817d01cf 0x22fc39b805b0aae 0x1c0c01f833506c2) (w 0xfe4006865b011a 0x10c43f884130e26 0x119201fca0b106a 0xd04041854305de)) (q (w 0x26141ba837b0eb6 0x236043821a80b7 0x34280803f1429 0x4365058431106a) (w 0x15642a4828705e1 0x115c0fc8431007e 0xbe41e988df06a2 0x10b430685d506be))) (q (q (w 0x140448888a3066a 0x1c84006839f088a 0x1c4c08684b310c2 0x20d450584730862) (w 0x132c27d411f807e 0x237c1af8351023e 0x43425988611146 0x3428084731222)) (q (w 0xfc5058431106a 0x47e1af834c821b 0x304090c12f0d41 0xd2c21741839416) (w 0x60c1f285f90c0a 0x6b40f384030dba 0x15644f981c70286 0x1114455864b161a)))) (q (q (q (w 0x140401f84731222 0x20d40068721073e 0x1a820d6ca0b0862 0xf9407286dd1142) (w 0x15fc2dd81150c4a 0x1f4430686070b1e 0x1f8435b817d0a3a 0x34390839f007e)) (q (w 0x3965058431106a 0x6b417c83d301ce 0x1cdc17f8445023e 0x43438185011222) (w 0x1c4c01f8473104a 0x282c2188835001a 0x1bc44db80e481cf 0xf942fc863f0ab2))) (q (q (w 0x34390839f0306 0x4565058431106a 0x95c4f981ab0945 0x14b4455864b06be) (w 0x3941e9853f05f2 0x1b742ac84230de2 0x111441280e7022a 0x11cc488873705fe)) (q (w 0xfc505800d0a02 0x4343818431106a 0x244c43040e58e26 0x34280847301ca) (w 0x10c441a803f1416 0x1cf2072ca0b0256 0x2184390839f0ca6 0x1c4c42c849d0966))))) (q (q (q (q (w 0x1cdc222810d0e06 0x3428084731222 0x10c441a803f1416 0x28b40a140e581ca) (w 0x4363b386c681cf 0x35c36e821f0012 0x127439b886106d2 0xd0c17d820b0846)) (q (w 0x14044898911079a 0xfcc05e8835001a 0xf4c2a48287078e 0x10c40728a0b08e6) (w 0x21c3fb4115807e 0xaa208fc0910282 0x23208fc11f025e 0x2442a4852d0282))) (q (q (w 0x2341b4811e811b 0x87417c892306f2 0xf3422b8861022a 0x11cc21184b51222) (w 0x3428080e51226 0x20d4218803f1416 0x6c44618a56801b 0x22fc45c403f9036)) (q (w 0x2d32046c81905f2 0x2b8415e871915c2 0x1fb41f3892e81cb 0xdc208ac795081a) (w 0x7fc341411f85f6 0x6b650283b08307 0x23fa0e3c4a91165 0x7e414381cf874a)))) (q (q (q (w 0x87e1cf83e4843b 0x34372861b0d55 0x1406d85a08497 0x68e0d18afc857f) (w 0x73a178c5ff07c9 0x1ed428743018402 0xd0e00684268633 0x14521a5c8d7099d)) (q (w 0x9644af435390d6 0x1514165854c86bf 0xd9631885148597 0x44e0f9811303e1) (w 0xda6245876d0a29 0xe92180c5690601 0x58c57a436b801a 0xe8e0ba84a48743))) (q (q (w 0x2c6a1e9c26715a9 0xd4a1edca5f12ba 0xb640a14353866e 0xcdc21942d985b6) (w 0x1b3c36586d5073e 0x79410189b487cf 0xd5419c420383c6 0x172c32685d88673)) (q (w 0x3dc16b859a86ab 0x10b616b83428843 0x10be17f82e50a25 0xe2e1c583910f7d) (w 0xf3645384130799 0x23c00b80ef0059 0xccc24c837b02f6 0x107c257830b0a9a))))))) (q (q (q (q (q (q (w 0xb60fc81ce802f 0x10bc2bc83f91071 0x23e17f847708d2 0xb02077c3650991) (w 0x8040ef417b8456 0x23626f808c83bf 0x8cc0638aab03e1 0xcce5a885488617)) (q (w 0x1bec37c89f50de5 0x1c8a1b2c6f50dfe 0x12c457c441f8fca 0x1c1c23387148863) (w 0xf142a444338e52 0x19a2222ca7b076a 0xbfc10f445787fa 0x75e27181d6843f))) (q (q (w 0x119e38e880b0e31 0xf5625883d51515 0x109421883d10239 0x37c16d80590256) (w 0x12cc182810b019e 0x8f454984b50286 0x2521e8c23304ee 0x8cc09181390432)) (q (w 0x33c53a841b019e 0x8cc54983050006 0x10c61e8823d04ee 0x123e21787df07bd) (w 0x16ec32083650e26 0x109450e805b08d2 0x16e1fc800d05f2 0x106c21880550271)))) (q (q (q (w 0x2f411183d100b6 0x8ec222810b019e 0x37c00187cb0966 0x12d40a183050ab2) (w 0x9dc11983db1526 0x1641ea4055847a 0x1a43b0405985b6 0xc0678a750432)) (q (w 0x27aa02dc2330286 0x12c402c805b08e6 0x12d40a180550a92 0x9dc119823d1526) (w 0xdea02ac3050216 0x107c219405980fa 0x1fb402c405b8e52 0x16606f83050006))) (q (q (w 0x153216dc07d0fc5 0xc13b837b0f96 0xc1406f805900fa 0xf46006851280b3) (w 0x1c9a1eacb310e59 0x9dc19943db9492 0xcce182807d0ea6 0x1c4c172c2e507a1)) (q (w 0x126c17d833307aa 0x37c13d80bd00b2 0x16611e8485019e 0x19041b2848f1589) (w 0x16c1e884690bfe 0xc741ed405b801a 0x16c234864106ca 0x2f400684850636))))) (q (q (q (q (w 0x16406780df0006 0x8f413d830500aa 0x11dc33e405b8446 0x17f43b683870912) (w 0x1bea18ec5b305fe 0x101418e86f516a6 0xe7c233431d94b2 0x16cc37a43338a12)) (q (w 0xccc31f850e87ab 0x8f4111800d0a32 0x15241fc831c880b 0x2a4c24e8ad9080a) (w 0x16402d81310466 0x8f405e827700aa 0x23c37e431d8446 0x2b64006831d0e72))) (q (q (w 0x15402c805b0262 0x4c427280bd04ee 0x8f402a805900b6 0x16424280030636) (w 0x8f413d830501be 0x16402d8131169e 0x156c2ac80df00aa 0x1661e483b680ab)) (q (w 0x152202dc2010e85 0x2862047c93d00b2 0x2c8213bc3db0706 0x120c48d431d853e) (w 0x8de14f82370a4a 0x13f21edc2c503e5 0x212c1414405918e 0xc7c17a811a884b)))) (q (q (q (w 0x2d8c182411b8fda 0x10ce2a885a08863 0x25f2222c3eb0fd9 0xd42233c14302ae) (w 0x120e45d859105e6 0xfda247c0550505 0x126618883af01b2 0x1042251c4b513fd)) (q (w 0x123c13f44a587f6 0x12c60418124891f 0x123a20ac41508e5 0x2caa0adc15b0542) (w 0x145bb44b38402 0x10ae002842a8987 0x159a272c5691559 0x159401945058342))) (q (q (w 0x1426002862e8067 0x295228ec0af07e5 0x15ac2e4452d810e 0x6f60de84da8a7f) (w 0x1112175c00d05d5 0x14c40194445804a 0x29e053851c8067 0x91a06cc0d908e1)) (q (w 0x1ef436342478ad6 0x265c47c87d488e3 0x14760ff867889b7 0x1c8c394841f06d1) (w 0x18fc19987de86d3 0x5e454843338632 0x1a8414886dc8a8b 0x1bba148c72d0e92)))))) (q (q (q (q (q (w 0x59a2b2c68d0536 0x285c39041678a8a 0x1b5c14787408a8b 0x1a841aa87428acf) (w 0x15ae1098aaa8ad3 0x6e04a81330035 0x25fc00b85b108e5 0x5e25489090caa)) (q (w 0x2c32099c0eb0f75 0x1b0c213457d89be 0xec0dc819a8b1f 0x2da201dc2bd0576) (w 0xc940e0419b850e 0x2dbc2a085168373 0x120407685e7047e 0x179c11f83af0932))) (q (q (w 0x1b543d6873a81db 0xaf6006846e8383 0x10b2192c00d039d 0xffc1aa43af83fe) (w 0x1266146869288df 0x3417484e50acd 0x1ce44fa87308a83 0x159e386873f0e36)) (q (w 0x1de41bd80490815 0x134424d420b8416 0x1d1417f852e8817 0x9f44668711028a) (w 0x35400682870336 0x164614d86868337 0x15ca2cdc5011225 0xa24145896b15ba)))) (q (q (q (w 0x30e06182288b63 0x1b9a046c2f70119 0x2b22114c6e908ee 0x62c01745b3810e) (w 0x62e06d84b0805f 0x8cc15845c9821e 0xa14141802b030e 0x17a41bc40298052)) (q (w 0xddc01284248057 0xdde2aa8406830f 0x12ec179830d0f29 0x12ee2ac8350880f) (w 0xc179830d06ea 0x13ec2718350861b 0xb41a8c003103a 0xa7c2ac84e38286))) (q (q (w 0x1724006830d097a 0xc361bb8189050e 0x17241868559080d 0x120a0c4c3770312) (w 0xc0ad848f0ab2 0xc344a584b8861b 0x123c528880e861b 0x12f40c2806a880f)) (q (w 0xddc18684071452 0x120e2e481890006 0x101c24180210b09 0x17240c48377061a) (w 0xc3632187208313 0x73a0c4c5590311 0xa1c203c00d107a 0x7d40cf84388907))))) (q (q (q (q (w 0x1b1c042815f15ea 0xccc28744398906 0x61c00e84248667 0x62c07a830d066a) (w 0x144c30584390e26 0x15543a385c9001a 0x7600e87fc830f 0x207427c83610975)) (q (w 0x61c0c485c90006 0x62636181ce830f 0x109639586470e4d 0x109221ccb710d29) (w 0x109639586950536 0x1cfc0df83c31675 0x2dc451881cf0a72 0x133c2ea829b0a76))) (q (q (w 0xe9c1ac83a50c9a 0x112c09486b4837f 0x61c0df871f0907 0x6fe2e4800d074e) (w 0x14fc1c785dd12d1 0x1a6c223843513f6 0xd640df86930d3e 0xe9431d8425074e)) (q (w 0x6fe50985c9001a 0x1c8c34b829b0a7d 0x284c0df87350e62 0x155436381870262) (w 0x10960988186837f 0xbf41ac8447072d 0x284c34a8463074e 0x1a741e885ff084a)))) (q (q (q (w 0xdb434986910d2e 0x17240c3808b001a 0xe941aa42fd89da 0xbf617e800d1426) (w 0x1c7c3958483074d 0x6fc2128a1305fa 0x15542e48187001a 0xa20dfc187025a)) (q (w 0x6fc0b2831501b6 0x9f2014c18700e6 0x340e7828714f2 0x2c140fa81f915fe) (w 0xa40af837b004a 0x9f2014c18700e6 0x6fe5918a79053a 0x8662ac821906a1))) (q (q (w 0x9f60c385d11275 0x88c3c285590acd 0x143c31f84cf0baa 0x864363823d001a) (w 0x50c14381870b92 0xa40ad827d053e 0x13ec27083508433 0x36c1424217842e)) (q (w 0x18b456a8145047b 0x1ce412484770aea 0x14543b6834b0ace 0x1cc4287863f03fa) (w 0x340e782010e7e 0x86410b85550ab2 0xa1c14f8143036e 0x56c29885c904fa)))))))) (q (q (q (q (q (q (q (w 0xddc0c380290d8e 0x7d410e848e842f 0x1cc014821702be 0x50a014c00d030e) (w 0x57c0018029137a 0x6045304073810a 0x7d4001800500e6 0x2982039c08502be)) (q (w 0xc039829f000a 0x1bac094878880e7 0x6241a581cf0402 0x178c14386c7001a) (w 0x28d2039c02900e6 0x8bc0c54085800a 0x62a0c3c0050006 0x138a0c4c81d0882))) (q (q (w 0xa1c14f82a10aa2 0xdec01385d1057e 0x624014800d0106 0x171c03941898b8e) (w 0x3426740738312 0x85e00186568313 0x1fe001807f0369 0x57c0cf820f03e1)) (q (w 0x15c3328050836b 0x146036877d0682 0x1f5202bc13f109d 0x12d4311406d80ee) (w 0x944ef85a08433 0x1344205831b000a 0x9430b8906843b 0x584301831b0042)))) (q (q (q (w 0x14bc17f8712845f 0x23340578745139a 0x3541a582870336 0x57c03d87350012) (w 0x7c40f9814502c2 0xadc39d800d15a2 0x7e43de87010dde 0x1caa0cdc5f5031a)) (q (w 0x9b44b38385025e 0x1ef438081f1028a 0x133c2de86db03f2 0x1a0c2db8ad283e7) (w 0x342fa86ef056e 0x109c0cd81f284fb 0x17d40c6800d04fa 0x66e37782b70572))) (q (q (w 0xa120f9c1631551 0x123c122427d860a 0x15240b480a704ae 0x224a053cb1b1152) (w 0xdfc14983a7088e 0x7f414b81ce848b 0xa4e1ad877e839f 0xa5e2548a850bd5)) (q (w 0xade0fa840506f5 0x197215cc52907ad 0x13c51442bf84a6 0xe8a17ec31f06f2) (w 0x58448c4327864e 0xd5641e878e86a3 0x175c113839d0a15 0x23cc31986350ada))))) (q (q (q (q (w 0x70c0ba84f109ba 0x162c19180390022 0x133c2d58a3b03ca 0x143c31f85150eda) (w 0x3be23b80ef06ae 0x19a20e1c5510e8d 0x154c3a342278262 0xdde2aa874686af)) (q (w 0x19a2105c3110415 0x11243df437f8412 0xffc38f4397888e 0xf8c1f2839f0d26) (w 0xe8e3fa8124873b 0x1c4a1d2c2fb0935 0xe9e1fc8413129a 0x2bba1ebc74f0e81))) (q (q (w 0x1cec38f8353070e 0x8544474405801a 0x8ac144803a8817 0x83c539403b82e6) (w 0x109e2928746884b 0x1d1a220c5170e8d 0x1404295444988fe 0x120e280848488ff)) (q (w 0xbb2242c50d0e8d 0x14041db42ed801a 0x10460068410876f 0x14ea25cc00d0a71) (w 0x14041d844bb801a 0xed628083b48763 0x13d21dcc5010771 0x14042ae44bd801a)))) (q (q (q (w 0x13462918746899f 0xba211fc23f0e8d 0x140442f42e9801a 0x12de00684b689bb) (w 0x23d2270c8710e8d 0x3423444e38a02 0x13c6006850e88d3 0x18e227ac00d0a29)) (q (w 0x23343a344f9801a 0xb0600682c08a1b 0x28ba287c501120d 0x3449345138a02) (w 0x145e280894e8a2b 0x1d1a291c00d12dd 0x340004525926a 0x14ae28089aa8003))) (q (q (w 0x249229cc5010b41 0x140448e453b8a02 0x154e28088828aa3 0x14ba211c5010845) (w 0x342af452f801a 0x157600685628aab 0x8c22afc00d0aed 0x342c042318a02)) (q (w 0x159e006858a8ac7 0x164a157c00d055d 0x345664577801a 0x161600685a88b03) (w 0x5fa128c00d04a1 0x14044b0417f8a02 0x164e00685be8b17 0x17022d0c50115d1)))))) (q (q (q (q (q (w 0x342e245a9801a 0x16fe2808b788b6f 0x184a1c9c5010725 0x3400545c18a02) (w 0xd1e28083468017 0x7521bec37d0e8d 0x341f441d5801a 0x5460a8874687d3)) (q (w 0x1442120c5010481 0x140409b4511801a 0x6b628081ac826f 0x262205dc5010175) (w 0x340bd45c58a02 0x1726006861a82f7 0x10ba2e8c00d1621 0x341a9442f801a))) (q (q (w 0x129600684a486a7 0x2a4a18ec31d0e8d 0x140404745d78a02 0xd962808364811f) (w 0xda22ecc5011279 0xc621b4c00d0a02 0x140402c4319801a 0x8de11b874680b3)) (q (w 0x10822c7c00d0b1d 0x341a54421801a 0x170e00685c28697 0x702076c0ed0e8d) (w 0x3401641c1801a 0x73e00681ce805b 0xcce280800d0665 0x212122c00d0489)))) (q (q (q (w 0x140411740858a02 0x29e28080a6845f 0x3ba10ec5010439 0x1d34230400d801a) (w 0x11863c486ea81df 0x1c6c38c819703bd 0x1e8423445018dc6 0x185c01389ae8bbb)) (q (w 0xeda2f1c0dd000a 0x2042f145e7908a 0x17a6204872c8bc7 0x17d608385e31511) (w 0x222fcc28d0695 0x15141b845fd8bc6 0x104c1fa82fb0e06 0x130409280630cfe))) (q (q (w 0x181e1e885f10ab6 0xea4271841300a5 0x181c25483a3087a 0x10f61bb855b01ae) (w 0xfe42a2811f07e9 0x13041e885f10b26 0x1d241478703023f 0x1eec2f1849d087a)) (q (w 0x156c092807500c6 0x1c0a21ec5f501ae 0x138e2fa80d70f76 0xdc427e83370e35) (w 0x18c1fa82fb09e6 0x15a2279c1f9024a 0x1a140298209025e 0x11ac2f884f307f2))))) (q (q (q (q (w 0x138c08f836b07a2 0x49403a80630f76 0x10f42fa80d70ab6 0x104c27e867e823f) (w 0xfcc1d484dc89c7 0xc940fc84e289bb 0x1eec08f874909ba 0x35c1bb812500ea)) (q (w 0x1a8208fc43d0bea 0xa3c14687490f3a 0x2fc21e811f050e 0xb441a540bf8bfa) (w 0xa1c0f682cf023f 0x1b745b5823b1232 0x2fc00480d7024a 0xd0a05fc5f50bc6))) (q (q (w 0x2fc3f3843d83f2 0x17d41dd86dc89bb 0x177413943bb817e 0xb4416782230776) (w 0x2f40fb814509ba 0x2fc0d3807b0f92 0x8340a140bf8bea 0x3fc3e3420d8422)) (q (w 0x7e4410861881ff 0x22108c40f0822 0x9c21ddc9bf0f8e 0x1f1c05e840f8bba) (w 0x51419281f90b0e 0x13740168a2089bb 0x13764b38324805b 0x344271c28d0d41)))) (q (q (q (w 0x13cc016800889e7 0x872016c0d7062e 0x11dc102421d82c2 0x11dc39b420589ea) (w 0x135c27a8631098a 0x6b444f4317831a 0x133418b873c835b 0x110c17b83b4862f)) (q (w 0x72c266888d09d2 0x2d82262c04b000e 0xfac55a84f70806 0x180c1a381f50a72) (w 0x1c24181610f36 0x13340e581af008e 0x100e2d5818887d7 0x872279c4cd0e79))) (q (q (w 0x47210ec161092a 0x2a1424b40b38166 0x8ac55d8188892b 0x51437886dd0e92) (w 0xa5c24a84f71442 0x133c27384c507d6 0x6bc18b84830a3e 0x2a720d7c4cd0396)) (q (w 0x2d0c09243eb8256 0x23c459f8138898b 0xab453e44c5898a 0x11fc1db84c5082a) (w 0x1c042028682876f 0x2a7423983f90b26 0x2d400d8967147e 0x131c2ad83b7023a))))))) (q (q (q (q (q (q (w 0x13dc55a84f50c62 0x125c18d849d095a 0x135c1a4816710aa 0x13cc18b8483031a) (w 0x10402580070006 0x69c16482c5008e 0x139c27482f7111a 0x6e0e584cd035e)) (q (w 0x2ad414e80cf151d 0xc5c241801b0cda 0x72c26681af09ce 0xc6c13c8124853b) (w 0x11fc1318a250906 0x29c5a18a64876f 0x12a44ad81c7053e 0x2dc1db40a78cda))) (q (q (w 0xb14023804b053a 0x29c00382f70592 0xbcc00d866d156a 0x69c0e584e709d2) (w 0x120c18b8003035e 0x28fc1f540a7899a 0x7e43188095098e 0x1b1c0a2856709ea)) (q (w 0x96c018827f0ab6 0x2ad4053811d016a 0x139c179801b0cda 0xb240d3888d09d2) (w 0x10402381af058a 0x63426b80030096 0xc5c26684830396 0x41425d400389e6)))) (q (q (q (w 0x4940f687490636 0x259c13180a3013e 0xb144f682c9055a 0x17ec4a3401b859a) (w 0x11a4327801b017e 0x87414b82f708fe 0x27b4004849d0592 0x12542568ab509ee)) (q (w 0x139c18b84830362 0x133400181b309d2 0xd4c38140038396 0x13340c684d70e7a) (w 0xe00183570e42 0x6e18e8481046d 0x13342748361007d 0x1ab2018c0030396))) (q (q (w 0x1b1a01fc6af0a5e 0x1060a281610a02 0x552025c5ff07a1 0x1a941b34095871e) (w 0x19141df40a38dca 0x26e1ca809a814f 0xb7205ac04b1299 0x259c2d440b7839a)) (q (w 0x556254835c820b 0xaea0d7c2d105d5 0x1db427a419b8336 0x87603185768397) (w 0x78213fc1cb0915 0x6841c4429783fe 0x18b41e983be8343 0xa2c2ca85750c8a))))) (q (q (q (q (w 0x67c089429d8512 0x4c13642c5827a 0xe7c183401384de 0x3ee07d817a8593) (w 0xd9a166c3c50761 0x2d4390427784ee 0xa940a142dd8182 0x6a60d48482862f)) (q (w 0x120a18ec0bd07c5 0xb5456d43538f02 0xe2622b867886bb 0x50a1d8c29b0b51) (w 0x83c58d88b704ba 0x9dc396425d8426 0xe7c19d42779346 0xf4e14782e8876f))) (q (q (w 0xfa21f1c61f0f89 0xf944a386010baa 0xbec18a839f0ed2 0x49405e89850e3e) (w 0x12c1ce43e387c6 0x1b72025c98505f6 0x268c19289510932 0x4a440d83350ab6)) (q (w 0xfa60fc82210262 0xfa4254855b07c5 0x41c4a38125017a 0x240fc818505f6) (w 0x7dc0fa84970936 0x120c45a808705b6 0xb2c1fc82e4830b 0xbc41e842cb82b2)))) (q (q (q (w 0x49405e82ca85e3 0xbec0438107128e 0x3a42a642cb8926 0x1f24085832d0266) (w 0x124c3a482cb0012 0x26140c28483116a 0xd443b440e98ab2 0xa43ed82db060a)) (q (w 0x12a099c08702c2 0x2f429889470ab6 0x3a40438107024a 0x22d2025c1330e26) (w 0x1f5a074c3a10352 0xde41bd83410926 0xcb42ac812d0442 0xb6c3f387c90c7a))) (q (q (w 0x12c07480090ed2 0x492025c133010e 0x156424140e98f8a 0x204025831b0267) (w 0xb3c11c898e830b 0x6a60f680810f8a 0x32413880b50931 0xb3400480b1017a)) (q (w 0xd7c2a4815507f2 0x5143e284690f42 0x9542ad825f0e26 0x1b72058c25904c2) (w 0x1d240c485d507a6 0x50c0d482d10162 0x1d40c2815902c2 0x2c6025808100f6)))))) (q (q (q (q (q (w 0x326168843d07b5 0x11fc17a89d11165 0xb3c13181e70062 0x251c11c809f055a) (w 0x120c07487c50012 0x27e0b1813f0ab2 0x11a43d082730781 0x2f4097812d0446)) (q (w 0x1f24085832d059e 0x27e0a2809f034e 0x5564a380cd0011 0x55450983a505c9) (w 0x69c2ac84830e26 0xe941ce415583ee 0x1c4c23485bb0ab6 0x15642418155025e))) (q (q (w 0x1c0c19b871e82ab 0xf9c0e0846b061a 0x181409280f5021e 0x5660c485d509e2) (w 0x1c4c0ac80bd02a9 0x27c0fa81f90ab2 0x50c5118980813f 0x3242ac8483013e)) (q (w 0x9da04fc0b10096 0x4a40988125021e 0x126c1108025025a 0x12c0fa85eb0636) (w 0x3a2064c4831412 0x272c35040e982c6 0x2c6c11041558dba 0xcb4152812d01d6)))) (q (q (q (w 0xcac2cd41598fce 0x251c0aa4185838e 0x51423487a10012 0x58c07480bd02b2) (w 0x120c50481430192 0x326058809f0ab2 0x3240b08353045d 0x12e363804b0162)) (q (w 0xd0a058c2fb0f29 0x38404240c98412 0x3860708392810b 0x1baa074c2a30f39) (w 0xbd42ef41558602 0x58e36182ea82b3 0x16920d4cb650e91 0x4bc07141c7872a))) (q (q (w 0xfb443441e78152 0x79e00e81e7045f 0x2a423984371375 0xd5a12ac1e701be) (w 0x9544bb83c5076a 0x79e0f380df0152 0xeca12ac0df0e25 0x240acc1590ade)) (q (w 0x37c06d80a9010e 0x47441e81ae84b3 0x184420889a30252 0xf7430085f70baa) (w 0x26ec02183cb1662 0x1df41bc82fb0766 0xe6405e837b0a6e 0x1b1c12a80cf03ce))))) (q (q (q (q (w 0x96405480df00fa 0x2a400481e70e5a 0x2a4531411d81b6 0xbec59883dc835f) (w 0xe642e585f706f6 0xf2c4ee425980fa 0xde41d989bb0086 0xb4403e85370efa)) (q (w 0x22c0ff825905d6 0x96609486848117 0x17dc30884111346 0x239c45b8a1107ba) (w 0xecc17d82f50792 0x2f429b837b10ce 0x33c0f380a90732 0x1f408e825501be))) (q (q (w 0x564363411d835e 0x33c0f380bd0116 0x37c0d7807d04aa 0xbc2045c11d0152) (w 0x95408ec399017a 0x22c3d5837b05f6 0x79c054836d01b6 0x2a400e80e28117)) (q (w 0xcf41d9408b8116 0x8bc045415985ee 0xd141dc81c28117 0x6be04580d10152) (w 0x2f41cc80b105e1 0x22c06881590e26 0x3344e181af0152 0x472045c08b0152)))) (q (q (q (w 0xdd41f6871305f6 0xe54229408b8116 0x1132054c44d0b4a 0x120422040b1838e) (w 0xb7436e411d8386 0x8c24741598d42 0xc92011c141053e 0x103410541af84d2)) (q (w 0x6720f3c8e3038f 0x70c076419d8376 0x9562d68778845f 0x56e011815b0285) (w 0xbe2099c13306ed 0x1bc092425f8a52 0x11641e3884880df 0x98e59c874284c3))) (q (q (w 0x73c0fd82490ae9 0x158412284b70696 0x172c2a04249851a 0x73c2ba426986d6) (w 0x2fc36341cf848a 0xab6188894284ef 0x21ba165c4610695 0x9ac1f242cd83b2)) (q (w 0x100c3c7426b8a5e 0xabe14682ae85b7 0x7920e7c523039d 0xd2c2d582d10b6a) (w 0x114c20742dd8312 0x5b2178c6d70d8e 0x2fc04f416782ce 0x82c2ec8890813f))))))))) (q (q (q (q (q (q (q (q (w 0x5ae09e816a817f 0xd0c1748209161d 0xda20b6c1890baa 0x14bc33d42e98b4a) (w 0x1b1a17ac67d089a 0x7fc575433792f6 0x108409486b6868b 0x58422f43518e42)) (q (w 0x72e0e58a3a86a7 0x9ba1afc2870695 0xda614784b90a06 0xdca12ec25d111d) (w 0x6040a1407180e2 0x10ca1b9c1f50506 0x57c0408781000a 0x1a8414d874886eb))) (q (q (w 0xdd606d83748743 0x8121d2c80904e5 0x5ac4bd400d801a 0xafc4d3416b8366) (w 0xb540b780988367 0xf4c235879305a6 0xafe05e82708133 0x1b921d9c14504e5)) (q (w 0xfda16dc72505b6 0x2c8a1dac3f50bb2 0x6060fa81f70302 0x82a1dcc3d90b09) (w 0x2ae436343c187f2 0xf1e06b87e8878b 0x1b1a0f7c1ef0d8d 0x172c0e74215842a)))) (q (q (q (w 0x20441fb41cf86d6 0xc427d43c987ea 0x9be2de826e8797 0x3e00780110a5d) (w 0x1b1a008c20f0d8d 0x6d4363419f833e 0xcc619886c6836b 0x1c7a1edc5150e45)) (q (w 0x145436943dd929a 0x5c21f1c6cb0d9e 0xda41ef417185aa 0xda632787a10b76) (w 0xf7e52f8b371635 0xc841648599072d 0xf441b385ff08c6 0xc8605a83d48593))) (q (q (w 0xf8c23480c10b76 0xf5625186c6872f 0xf7201dc2e30075 0x2d821b4c5bb06d2) (w 0xd7417543dd868e 0xf6e1ed871487c7 0x269a107c20f0589 0x94436d41818302)) (q (w 0x5f41f042518da6 0x4e2908012858b 0x78a1f2c22304d9 0x6020f2c1e50966) (w 0x17220c0c1610366 0xf641a541b38536 0x8ac04c43e7850e 0x95612a820a8133))))) (q (q (q (q (w 0x20321e0c3c10e25 0x126c1bd814500c6 0xfec105871287d3 0xe7c5be43eb87f2) (w 0xab6156820a87ef 0x100e36887b70a7d 0x1b1a202c46b0db9 0x26436e43dd87ba)) (q (w 0x64e0c982ba8133 0x18dc324896d077d 0x190416982d50aea 0x5bc0e543bf88d2) (w 0xd2c19283bf02ea 0x714149440f88ee 0xa5414c82e313f2 0xa6c34d8697038b))) (q (q (w 0x10d40e283008527 0x85e10b86c6852b 0xaa20acabf0d8d 0x1fdc58d402b8b4e) (w 0x744195888f04ba 0xa2c10382ec84bb 0x8d614f8234840f 0x68e0d18b050285)) (q (w 0x166a195c1d10285 0xa842d04417882e 0xd9c25283c08843 0x19c21e0c3d10c2a) (w 0x206c3634433825a 0x1a841db8720886f 0x55e0ab86c6876f 0x1b1a0d5c1ab0d8d)))) (q (q (q (w 0x204363415f82be 0x2260ec80888103 0x1b1a0fac1f50d8d 0x7640d842138426) (w 0x86e0ec821a8363 0x1b1a0fbc1f70d8d 0x58436341a7834e 0x1ee03d86c682c3)) (q (w 0x1b1a03ac0750d8d 0x21c36341ed83da 0x7a60f486c6810f 0x1b1a0b4c1d902d1) (w 0x7643fb44418bbe 0x7260e486c688a7 0x14aa22bc9790d8d 0x174c363445f83b2))) (q (q (w 0x11fe4c286c688c3 0x154a245c1d910a9 0x7644cb449583b2 0x12964c586c68947) (w 0x1b1a259c9bd0d8d 0x1e0436341f183e2 0x12e64c786c6896f 0x1b1a25dc7bb0d8d)) (q (w 0x76417744c594ce 0x131e4f886c685df 0x1b1a03cc0790d8d 0x1f6c36344cd8fce) (w 0x139e29686c689af 0x1b1a274c79b0d8d 0x76445444f3956e 0x140657f86c689ef)))))) (q (q (q (q (q (w 0x1b1a281c1d90b15 0x764261451f9502 0x31e06386c68987 0x1422290cb630d8d) (w 0x291c363450983b2 0x14ae3e386c68a53 0x1b1a296c6bf0d8d 0x76444b453f8f92)) (q (w 0xd260ec83488a83 0x24822a2ca090d8d 0x39c363455383b2 0x15be0ec85e481cf) (w 0x1b1a06cc1d901b1 0x44c36345058a0a 0x161e0ec8b4a8227 0x1b1a233c4670d8d))) (q (q (w 0x76426d430b8616 0x10c621886c689b7 0x59a2c5c1d90b1d 0x15ac363416783b2) (w 0x163e4f686c68ad7 0x1b1a2d0c5b30d8d 0xadc363407f80fe 0x109621286c6856f)) (q (w 0x1b1a077c1d901dd 0xeec36345ad8ed2 0x84610886c68777 0x1b1a0b1c1d902c5) (w 0xb436345b3916a 0x83610686c6805b 0x1b1a107c20f0d8d 0x684363440b8816)))) (q (q (q (w 0x7ce0f986c68343 0x1b1a04fc09f0d8d 0x266c36340ff81fe 0x7660ec82f08b6b) (w 0x1b1a178c3530d8d 0x5ac363435386e6 0x1c603886c682d7 0x1b1a1b9c3750d8d)) (q (w 0x68c3634375958e 0x108621086c68347 0x1b1a0c0c1810d8d 0x2c7c2244085810a) (w 0x7e40fa444988ea 0x16f44e08325028a 0x49c40a45d38312 0xd0a2ecc0870ba6))) (q (q (w 0x9c23f45dd85a2 0x9c405e84bb049e 0x16f41ec81f5028a 0x11ac0c4834b03f2) (w 0x842127c087051e 0x5443f089a307f2 0x2407a80fd0212 0x21c3e684610976)) (q (w 0x187423e881e82a3 0xdec2ba89c105f6 0x7f42de857905a6 0x11a41a5807703f6) (w 0x534342846b0312 0xa3c37887370b52 0x2620fec4c1049e 0xdac2e58265070a))))) (q (q (q (q (w 0xf6204cc1890b7a 0x7f4147834b022e 0x19c208bc7490e5a 0x84610481fd8262) (w 0xd2c127c12b07b1 0x177e08b828f08fb 0xdac2e585c9061d 0x178c09788148bc7)) (q (w 0x45e2ef86ef022e 0x9cc06180c51349 0xdc0ce45df829a 0xde37385770f06) (w 0x8ac16a85df15b5 0x81c180824d006e 0xdac2e58201086a 0x19040c485bd0b56))) (q (q (w 0x53413f419d88d2 0x81c144803684ff 0x1bac0aa8201086a 0x6242d5836b0b96) (w 0x556097869a806f 0x123418c849d0a9d 0xfd41f982fb0732 0x6242de8273017a)) (q (w 0xf6218cc4690af2 0xa343508343024e 0x123604385d30076 0x153e0c4857f0982) (w 0x177e02e85d38de2 0x1c4c18cc4190631 0x1cdc0ce86a1029a 0x14c418088c1050e)))) (q (q (q (w 0x1d0c115836b0b96 0x177c08b84c1006e 0xf642fc86a0806f 0x1a320cec12b025e) (w 0xda2efc28d025e 0x4d41ec4037833a 0xa3409041358686 0xde01b81c28bc7)) (q (w 0x12360c4857f0919 0x3142b6819501f5 0x1a8418c87130186 0x9cc2d88287051a) (w 0x1cdc390814d1382 0x8ac0c485bd0b56 0x1bc424685570187 0x3160e181170982))) (q (q (w 0x137c19f851f09f5 0xa34060826e81f7 0x3061db86a10c02 0x65600e88cb0961) (w 0x30e2ab80c30de1 0x19c410a89830789 0xdc37286df070a 0x5242ba4037818a)) (q (w 0x17e429189c105aa 0xdac2e58245051a 0x28f20a4c1890b7a 0x1c840a486a1025a) (w 0xdc381872d0e6e 0xde0e180c50aae 0x45a062c5610d41 0x6740e180370186))))))) (q (q (q (q (q (q (w 0x30e1fd82c8806f 0x4a08bc2090649 0x270416a82d302de 0x6242de834b064a) (w 0xec1f140138456 0x4c147828b0512 0x11a42e5857f0c82 0x1bc4115836b0312)) (q (w 0xee01b84870982 0xf620a4c12b0595 0xec1e98aed04b2 0xee3a4836b0b96) (w 0x70a0b7c12d0659 0x2c24153403b8076 0x80425e42458662 0x152c24883ee84b3))) (q (q (w 0x142c14385190732 0x11d41158a970a0e 0x11a432081890b7a 0x9ce08484ba84df) (w 0x15342a484af04bd 0x10741228143054a 0x1c4c1cf833b0d1a 0xec37286e3038e)) (q (w 0x153c2ff8557006e 0x304396424587a2 0x1034550826e8183 0x8ac23a850b0732) (w 0x1c8212fc4690c82 0x142c12f8713073e 0x11a4320803708ea 0x23a12fc03b0456)))) (q (q (q (w 0xbe41f98287078e 0x1034289802d0026 0x5bc110402d890e 0x12402685cd0a56) (w 0xe92024c34d09a6 0x163c18d814503da 0x3d41ec81290442 0x13540c6817b0576)) (q (w 0x97c2a2802d0092 0x9940c485bd0afe 0x8ac27580370076 0xb612285570222) (w 0x174016833f086d 0x10d404d83d8805b 0xa241ae40498dd6 0x1d0c1808435040e))) (q (q (w 0x11a42e586410456 0x121c260804d86d6 0xdc39680490a62 0xb601680498076) (w 0x107458d82a7062d 0xb420580528137 0x5be01d85d3006e 0x1c4c115809b0181)) (q (w 0x155c0f3808d0de2 0x26e01b803b005a 0x1064068824107e5 0x3140fd81ce8183) (w 0x11240c241cf8d42 0x19040e780c10e26 0x1cb4381872108d2 0x155c01d80370de2))))) (q (q (q (q (w 0xb604d816f005a 0xec0e880490ba5 0x74402e802d006e 0xb601680370076) (w 0xb42ef82110649 0x178c00940498dd6 0x1304024804d0137 0xb401b8531090e)) (q (w 0x108c23940498076 0xec01b84a912fe 0xb60e1802d0092 0x6341bd84ef0409) (w 0x99408880870b42 0x8a437384690af2 0xde01686eb0dd2 0x9417e810d02d5))) (q (q (w 0xdec0bd80f50976 0xee201dc5a1031a 0xeca024c0f50206 0x14dc25d8337017a) (w 0x2c0c026c02d010e 0x8ac02481890b7a 0xea060c72d006e 0xdc0168265010e)) (q (w 0xde3968b030182 0x13201dc28d0d2d 0x8ac0c485bd0092 0xde0ce80368093) (w 0x172c1e9819b0b09 0xb40c4857f06d6 0x8b4053404d8456 0x2702053c8050b2a)))) (q (q (q (w 0x157c0a685f305c6 0xb439e40c18456 0x30606087368207 0x16f401b86f10206) (w 0x19e201bc1890b56 0x133a081c695025a 0x1d0c227802d0092 0x121c378809b0de2)) (q (w 0x49c0624037806e 0x16c2bf818f0e5a 0x624378873d0456 0x23040908037005a) (w 0xdc1b585cb0e86 0xd641e184a0806f 0x99408681508093 0xbaa04dc6f1006e))) (q (q (w 0x4b41ec86850412 0xef404a410d824e 0x2cc41b385230676 0x1c4c08680c50d42) (w 0xdac2e586f10136 0x2c043a183d10bfe 0x1cda04ac72d0e86 0x1d0c100873d0be6)) (q (w 0x25437881890b56 0x3e419c409b805a 0x11ec16084c9006a 0x176c2cb814b04ce) (w 0x1e3c09d857303be 0xb54145873d1682 0x16ac414838305a6 0x62427884350602)))))) (q (q (q (q (q (w 0x121c01686f1006e 0x1d0c04a82010136 0x12ea01ac19d0e5a 0x2201bc0870b6a) (w 0x21c29b89750b66 0x26e0fc82b6812b 0xc92062c8fb094d 0x64c14e40f99066)) (q (w 0x6242bf8477077e 0x8ac27888290af2 0x43614584690c82 0x1d2404c85d90e05) (w 0x1bc402683d90e5a 0x1bc2026c03509da 0x16ac39e804d0182 0x13601681890b7a))) (q (q (w 0x44c0c687f30409 0x26619281f913fa 0x21b41a180870135 0x1a34096812707b2) (w 0x1b943738099051a 0x13401682650dd2 0x43439b4099806a 0x20a420780128137)) (q (w 0x26439e809b09e2 0x14c4016803509da 0x30439e404d809a 0x16ac2de804d0de2) (w 0xf4a026c02d0312 0x6740264099849e 0x26e008890a809b 0x3061ea83cb0225)))) (q (q (q (w 0xa442c9804906cd 0xf6416981270812 0x1d2414783d305aa 0x172c132872d0e6e) (w 0x126378836b0c9a 0x99419281f90181 0xd9a024c0350092 0x27140be83430372)) (q (w 0x1a8409383d90d6e 0x1cb43908049051a 0xd5c378836b0b12 0xd5a024c19d009a) (w 0x7fc3428351009a 0x1cf45a087370be6 0x1bc401681890b56 0x4bc11340498092))) (q (q (w 0x43617d847e809b 0x49c20483270b25 0x101416a83d905a6 0x1cb43a4828f07a6) (w 0x12424384ed04ca 0x1bc401a836b0b96 0x172c04c87488223 0xd204cc11106d6)) (q (w 0x3e604c804901f2 0x614267833d06f1 0x1a840f5879d083a 0xa1c1468b1b111e) (w 0x121c13286f10026 0xb424185eb0952 0x4e04c8049006a 0x297c213856b111d))))) (q (q (q (q (w 0xd404c80f9050e 0x297a009c0130092 0x120c07c8287090a 0x12401a80130692) (w 0x4e016809904ca 0x15c1a9402d8dba 0x240af84150966 0x12ec043812901fa)) (q (w 0x1262db872c806b 0x60201ac0ff0069 0x15e043802d0862 0x25436740998092) (w 0x1edc20182c912ce 0x1b5c36886db0e26 0x26424183dd02fe 0x124243836d0026))) (q (q (w 0x2663328336812b 0x21c016816109ae 0x12404a80f98386 0xa7c0d181388093) (w 0xd429084c50546 0x124043802d0862 0xc141398008806b 0x1cc26780958a6e)) (q (w 0xd60248035005a 0x16ba07fc1a108cd 0x446043822f1362 0x116405c411380e6) (w 0x9ec08e813909a2 0x8340fb808b019e 0x10c1a084bb016e 0x1c3be80ff009e)))) (q (q (q (w 0x8dc089837909ce 0x1cc04a81c30902 0x12401a8087005a 0x21c04c81f68087) (w 0x2660b081c30093 0xd6021803501f1 0x1bac3388565022d 0xde421e85288087)) (q (w 0xd4043812b07b2 0x11b421d8472816f 0xd405b84cf06f2 0x6cc1eb83428173) (w 0x51417d803f05ae 0x1a8401b83c90086 0x175409580df0262 0x2dc04380b90312))) (q (q (w 0xde01a812f005a 0x12ec05e810d0739 0xdc38984e70efa 0x85c04a8035025e) (w 0x21c05c83d10bfe 0x11c201bc0b7005a 0xde4273804f087a 0x4ac04a83d90222)) (q (w 0xb410b8037010e 0x12201ac0b7006a 0xd40168161016e 0x103401e82f8806b) (w 0x115417c4037882e 0xbe201ec417081a 0x20642a3854d079e 0xdc1bc84cb144e)))))))) (q (q (q (q (q (q (q (w 0x3ec03980e7053e 0x18410a80788093 0xa1400c885b0272 0x2405580cb01fa) (w 0xc2417c84bb098a 0x38404384310792 0x6621884bb0efa 0xb4027c00b0e59)) (q (w 0x284c1fb872080c3 0x1c4c03088cb024e 0x12ec1ba80f5010e 0x10a2030c02d0862) (w 0xc2405682f7132a 0xf240048019098a 0x21c01a806101c2 0x10c425d877d06ea))) (q (q (w 0x211c08d4019805a 0xdcc1bc847f067e 0x10c425d83750032 0xd40158087005a) (w 0x1242674019810e 0x640398421012a 0x660168035010e 0x14b40a1801101fd)) (q (w 0x3b40044049806a 0xdf417c406194a6 0x12ec1a085250116 0x184024877d06f2) (w 0x70c10b8481012a 0xb400c8087006a 0xcda01ac0570033 0x263447e8441010e)))) (q (q (q (w 0x640b080350906 0xb400c8099005a 0xdac31d81c48033 0x1b6c36982690602) (w 0x130400c80130dae 0x1bc09488ca806b 0xa54391404981b6 0x16dc1b5863b0e4e)) (q (w 0x2e0202bc0190982 0x1d0438f872b048e 0x15e2ab80570dde 0x16bc16680ab08bd) (w 0xa4c180406181be 0x18ec3a1812f086a 0x29a203cc01906d6 0x1c7c004864301ea))) (q (q (w 0xeac1bc833500f2 0x182c2ab80610e26 0x130401a805707a2 0x155c01a81870032) (w 0xc14288405780ae 0x18c03b807d107a 0x6401a818900ae 0x35411f82cc806b)) (q (w 0xd601a81c280af 0x100401c856304a1 0xe3c1ca85e100ce 0x1e3c26c85830da2) (w 0x9642ba813b025e 0xb544b3863b0b56 0x127c0a7814705a6 0xc042b3836b0312))))) (q (q (q (q (w 0x1b4c36a82690402 0x1b2436b8a9f0db6 0xd400c836d0026 0x1ce414a872e8073) (w 0x1642033c36b0c76 0x10c41e8407085a 0x1e6095812f0262 0xc3a04acb730601)) (q (w 0x77a04cc201085a 0x170a052c301014a 0x2de16680f50446 0x49205cc0df0b5e) (w 0x1dc1aa40b7816e 0x19c39d40cb80c6 0x1bbc03c86e480cf 0x1c8c509843880f3))) (q (q (w 0xa6c0a440e78e4e 0x2e407380950d36 0x16dc03c80b7019e 0xe400c803500ce) (w 0x1d0404c872a812b 0x642db8079012a 0x10c0678510812b 0x18c03b80cb107a)) (q (w 0x19c0c485ab012a 0x10e00c80350072 0xc041ca84330ac9 0x1d0a03cc6eb00f2) (w 0x65c2e18223014a 0x19c0c485ab00f2 0x36c25880f501b6 0xe401a80190086)))) (q (q (q (w 0x49c082866e806b 0x104201cc0130252 0x172422580f70372 0x18542c682d70b46) (w 0x10e1b585cb07a2 0x6cc2e8812d0d15 0x1b2401c86a305ae 0xdac2e580130db6)) (q (w 0x4d42b240398032 0x19e40385a903fe 0x280a027c04f0071 0x4ac030831f0fda) (w 0x208c02781c306f6 0x1442027c0390032 0x2c01c407983fe 0x7fc06a8510812b))) (q (q (w 0x2dca04cc6790012 0x4ac1ec834b025e 0x1f404a8099014b 0x624027806300ee) (w 0x13e3a480190072 0x159204ac02b0069 0x19c04a4099825e 0xdb437780330dca)) (q (w 0xce01c8019009e 0xb6a033c04f0129 0x16a433540958a3a 0xdac2e5829b0366) (w 0x2ca414b8682816f 0x2dc097839a8173 0x1dc04a80b90256 0xcc005806700c6)))))) (q (q (q (q (q (w 0x13c01c81890b56 0x8bc22e40338032 0x1a141d886a0809f 0x4a409380678e92) (w 0xcc00c8ac1032a 0xcc01a80830056 0x9641ad81bc8067 0x18dc23c85070a6a)) (q (w 0x54c2ba82b50c3a 0xa6431d85ab0c82 0x62423482d305aa 0x80421a830106d6) (w 0x16ac1698170806b 0x8040c484350602 0xfa419a89408107 0x2560cb83110ef2))) (q (q (w 0xac402f8a4d0165 0x3c4130813910b6 0x146c056815d1252 0x2d1c03680bf0b7e) (w 0xc4410580df1122 0xc1a02fc5570066 0xe2c2e585990bee 0x7fc14d82ed0722)) (q (w 0x4a409386850d42 0x41cf84471346 0x121c00c836d0e42 0x17c38985570982) (w 0x1cb4016803307d6 0x80a000c1c30e92 0x29a42d5806300ee 0x240c481450f5e)))) (q (q (q (w 0xd1c2878019097e 0x17e29b80330906 0x18c03b836f0a21 0x1b606a810914d2) (w 0x143c00c81890012 0x2b629b802d0066 0x2b60568001099d 0x2f429e40b386ae)) (q (w 0x2de03e899906f6 0xa1c05cc5a90d09 0x242868129017f 0x1b0404a8713016e) (w 0x17fc2d588291346 0x62427886f10782 0x641f5873d07a2 0x2b401680330002))) (q (q (w 0x639687490166 0x3b45a3883b0fa9 0x1bc401a8742812b 0x130424380190026) (w 0x1dd423140358066 0x23242fb84cb0e42 0x1a8414d83ff08de 0x155c12a8713025e)) (q (w 0x70c0198001006a 0x1bac04c8300806b 0x65c04181548133 0x118c0978b5b07fe) (w 0x794031837b05f6 0x17fc2d580410132 0xf440c48713028a 0x4c02f82ad097e))))) (q (q (q (q (w 0xd1c00084870032 0xe401980350906 0xfe41b585688083 0x13b409788eb08e6) (w 0x133c00080410066 0x65c0414041806a 0x4c04c87430e7a 0xcc01a84870032)) (q (w 0x7fc026405f8002 0xf641b5834308de 0x254389805f0256 0x6401c80350082) (w 0x63a480010066 0xde2019c4830691 0x166c08c40358eb6 0x4a459c40398b9e))) (q (q (w 0x172c3a184e507b2 0x106396801906d6 0xa1c031890114d1 0x2242026c3010a22) (w 0x1340c4405f81be 0x146a026c20101aa 0x25402f848313ae 0x13ec2a989f280bf)) (q (w 0xf419f84df0afa 0x37c030845f00ee 0x70c039801903ce 0x18c03c40618002) (w 0x2ac0948a690d0a 0x62402182cd0d6e 0x1cc390800901aa 0x401685570756)))) (q (q (q (w 0xb22041c6f10032 0x121c1b687211662 0x1c4c2ab8083155e 0x10401681c300c2) (w 0x22041c72d0002 0x4267853700e6 0x624036802d0106 0x20c01684cf0032)) (q (w 0x13e039804e80db 0x149402788e70011 0x104016807300da 0x1cc00c80570002) (w 0x15e0368001005a 0x1cc004807d0069 0x15c254802d0106 0xcaa01ac0010082))) (q (q (w 0x15c01a850d0542 0x10403683570036 0xd60418001005a 0x4ac1ec813102c5) (w 0xd400c836b0b96 0xd0c0988b1c8083 0x4c36486a305ae 0x15e01a812b0032)) (q (w 0xb9c0b4835f08c9 0x1841ec808d0fe2 0x1cc09580190756 0xd4020800100ae) (w 0x1040008039099e 0x150c2324039806a 0x1ac3ad84730a82 0x13c45188e705c2))))))) (q (q (q (q (w 0x1cc0e183570a4a 0x64020803900ae 0x86a01cc001006a 0x120c01988b10262) (w 0x223c00b81d10032 0x1040008039006a 0x5e424285ea802f 0x4c4229821b14be)) (q (w 0x1040e8888f002e 0x400c80350072 0x57c06d85388003 0x45804017800a) (w 0x10ac3d783ba8033 0x14e40b085c101be 0xce000808501be 0x24c03d81ab0b99))) (q (q (w 0x1d0a01ac1f9050e 0x1c0a00cc72d0032 0x20400440398002 0x7e458b83248083) (w 0x15e1f38282809f 0xf641a182090d09 0x1d0c00c81310256 0x170401385388033)) (q (w 0x406f80d9076a 0x1b7c52286e680c3 0x166c1e6406b8002 0xe00184fa80db) (w 0x104c00c800100d9 0x120c21281428107 0x13a417881610842 0x21600c84a9005a)))) (q (q (q (w 0xf1410a83cb0031 0x4029408d8032 0x28fa046c08d012b 0xebc35740998002) (w 0xebc35340ab8cfa 0x234415d40ad8ce6 0xd1433582d70b92 0x172c0558197015a)) (q (w 0x6242bf85ab06d6 0x4b435040ad8002 0xf643a4834b0536 0x26639680990252) (w 0x117c24a86b10a71 0x29404c40b381be 0x4ac04a40998e92 0x26c0a140a58252))) (q (w 0x1a4c10f86968137 0x17fc19040cb8d1e 0x145433b40e787a2 0x1e2076c67b0712) (w 0x1eba032c0ed00ca 0x3cc02d002e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1695930),(1,132504977014955),(5,1117019163707097185),(6,34760565381062160053256230),(7,517972787932028935),(8,132503030833198),(9,1523767),(11,837770145065492526),(12,1966266),(13,75264524655616365983866994),(14,13892771975),(17,1121499123834855559),(20,963884132261617799),(21,9150670556728431075470),(22,1523894),(23,128102769434758),(24,1941675),(25,7932937721840910884910),(26,8670793953643472494638),(27,75264524570040276549542003),(28,1523790),(29,1035911484024496183),(30,75264524570040276482154611),(31,70730646652354481600380956),(32,80273946525742),(33,53332421337117),(34,109412029908202684592807978),(36,981886985630261383),(37,8523359635189950996526),(38,100615179870255),(39,100617193570454),(40,113813211979915),(41,15034073232),(42,1121499123834839191),(43,837770147146203286),(44,1103501769634365555),(45,16106528815),(46,16107962574),(47,75264266387686887511220371),(48,69521278376633501658013743),(50,4828424432482253073932108910392565890112151599),(51,136349643571247),(53,108207347195509928664449062),(54,616566985831266860891777908851),(55,84672462856327),(56,1085458779393286190),(57,136903090692231),(58,9731956782),(60,986390583378337838),(61,9597706286),(63,8486434621845811585070),(64,9597673518),(65,9187514500331139973235),(66,1121523313291452462),(67,13892706350),(68,7600707155339020124207),(69,14161666199),(70,15033909294),(71,9187460449436949430387),(73,828762946549137454),(74,15033909392),(76,2031802),(77,9187564032777866510382),(78,6368958884011645846577117779017768),(79,74961924054142260064706606),(81,8265123232005696979002),(82,1523869),(83,4125801216374110231535199050606415046567591942),(84,72544035688058038629294119),(85,8633778867209891176495),(86,579412160188381023902015905839),(88,69521499588920504027045927),(89,569518614692836549241823191087),(90,517963990832963606),(91,1540344881343037527),(92,9664135215),(93,296761785104262134830914751935056557793395),(95,12416319535),(96,9187564042673605443630),(97,36574249253899980145090638),(98,36271907132028932963270696),(99,1085468126920122414),(100,7583793169),(101,6937153602761000472082443011293206),(108,8486470661088258187311),(112,8043748803868984664179),(114,777497074875149279111913291823),(115,69521278336062065973321750),(116,1121523864993980569),(118,4665508871869549675648294427680784),(119,11142482000992471924750),(129,123151744958480),(138,75264266383184937822576844),(143,1548344),(144,1843224),(153,1859771),(155,9187491977383455948915),(171,100616656707630),(172,8043600154840147886167),(173,1121499123834781831),(175,100616522227758),(176,127005875298350),(179,1085467576962695215),(180,1035920284480225327),(182,1116992772810612796),(191,74962256293718162583183475),(193,1116971880478548015),(194,75264524642109967228846195),(196,432),(197,113811735658631),(207,102815948431406),(211,102815813951534),(212,136354475982937),(214,569518312498405754068088193139),(215,30239791308823),(216,1053936882281431087),(218,8892172917275247042606),(223,3793263735438554786575352534868118),(224,11807033228536776048688),(225,1925234),(227,1121523315238363340),(228,103915459821614),(229,517972787999858726),(232,136905372786861),(233,132503836164269),(234,463901001343385614),(235,72845344643625127272333452),(236,72544035498868365467181078),(239,1360149213027319846),(244,97318255845422),(246,94019452526638),(247,792727004046802990),(248,96768433111086),(249,127005002620974),(250,96768164479022),(251,93469629595694),(254,123707540848656),(259,175929444196393),(263,8892366574258851520558),(265,132503030800430),(268,136905372663977),(269,797231703320035375),(270,644071375254192175),(280,75264487744095128089059443),(282,1121514516997644435),(286,100617260679303),(289,56826413423925238221193362),(292,29319808788890782911373334),(293,11806925115755695177784),(302,75264524642109967228846224),(305,16107307105),(309,6936868843000473018281953585455155),(315,14429937710),(318,100617260679306),(319,468430992672481327),(343,1441182120482643985),(348,75263749811297729922900116),(350,517964540790104090),(351,1396198901371297830),(354,104580717454789898616406075),(358,8486326530504804843567),(364,103916399558813),(366,56523849801459286612951054),(367,12685099164),(370,48384350666774),(371,1121528812863414441),(372,579425459885146873213295001647),(373,21475328048),(374,21475295280),(375,9187564044321865908271),(378,579425458335449234233570484240),(384,7583760431),(386,12282159242),(389,72844680538322124657705006),(390,12766128746953534160922),(393,1121528813870080169),(397,8523413693231168536710),(398,1540314091594899526),(402,458800),(404,175937967030319),(405,1121528813870022824),(406,963870386017198219),(407,12214280217),(409,70730646931578211273465906),(417,491568),(420,9187564043226314096687),(421,491576),(427,1794162),(431,1515580),(434,7505070978810781986970028349177906),(435,6510313560),(436,1042420474522404676952757035030),(437,413),(439,9664077871),(440,1504245711217672206),(443,1532018),(447,684626315781218328),(448,8892109845987662585992),(454,129752036155439),(457,8043748803866770071667),(459,569518312129322200471960215577),(462,846825948315481241548315213846),(464,16644243513),(465,8486470663288825004182),(467,103372345069028722682322966),(472,66523607801873),(474,8043748798918967836787),(475,103371201042077303591067703),(488,428),(489,175929981108279),(490,136905372278830),(492,12483526717),(493,569520125960471728564357226575),(495,5050916748231932676825507436077208),(496,12766200861180407021594),(498,1396214294534086694),(504,7896026203352466571403),(515,131951059468335),(518,136903762043084),(519,896304860460459356844454273080),(523,1121528812796452979),(527,8634112177563386011744),(528,9187316318854703898670),(535,463919145969901590),(538,7583793199),(542,1450044),(543,16107970766),(546,126458401448087),(550,8486322008206566809616),(552,100615649869962),(553,833263249386504239),(554,972895731307700371),(555,8486322022506594091054),(557,123160135155868),(560,118211392626734),(564,420),(565,8120623152),(574,15101018168),(575,13893156910),(577,15705333875),(581,8523413684433464639535),(583,1121499123901980838),(588,981868287690743863),(593,69823804979453883109654575),(594,842264400186425390),(597,132506856513737),(600,113809789468807),(603,1058448727910498350),(604,9799065646),(605,113809789468718),(607,9150666051479267508390),(609,8486470650642897723439),(611,96767157788718),(614,102816149495854),(615,128657491705971),(619,1040432130646196270),(621,8523413693780991590447),(622,136351656902704),(624,842273746773524594),(625,10201014327),(632,416),(633,828762948562632750),(634,424),(635,8486331036855090610223),(636,481935743771099215),(639,1085495067303846033),(640,842268247806033966),(641,569508639911113083534466506799),(642,132502762119214),(644,8486344547652093501487),(646,101167351881842),(648,15975704609030874193934),(650,4243215057748501389391),(651,9187460451637516640371),(653,116010826260627),(659,8302003220902327795859),(661,84672462807086),(662,1085468126852767790),(663,517972787932479526),(667,14698537099),(669,75264487744112722489966707),(671,102814404665390),(680,134704403030131),(682,63779392733266),(686,32989308665882),(691,26391433527334),(695,8486326530504804917295),(696,222652312666118),(699,463901001410535438),(700,3449191),(701,136903694680169),(703,3547451),(704,34760565381070958293868591),(707,1053939631060500527),(709,131951059501103),(713,66527433523256),(717,1121528812863561843),(718,136905372541104),(719,1080987068086222902),(722,8486511180284925698087),(723,1085496166949920910),(724,3758481425),(725,3547439),(726,842267148361449518),(727,118209782169742),(731,136355549855841),(732,9187577545776375971992),(733,3449175),(734,3547447),(736,569518312461471699435135221875),(738,1103481976277581939),(739,14430101639),(740,175925820325917),(742,96768432914478),(744,11807033199946923212847),(746,3547457),(747,1121523862913581171),(750,1548336),(753,15099961399),(755,1013429777086955635),(756,136354475475033),(757,1121528813870399654),(758,7932942225992777425031),(759,1121496924475957398),(760,3514703),(764,4026982425),(767,3514711),(773,3514715),(775,9150670556728431050952),(792,3481963),(800,3449203),(801,12765664862997775466522),(818,13892935819),(822,1085494518957400233),(831,131956429406352),(880,7896044216647773003834),(941,132506856521931),(950,3481959),(965,13892698183),(968,7637848342013284106256),(969,1396182408629731366),(970,1053962173465329862),(971,113813212414091),(976,3449143),(980,3481903),(988,1117015865104793657),(994,12550627462),(998,14429642890),(1013,102816686727315),(1016,136904298930380),(1020,8486484158686758821927),(1025,31131758528153741401669642),(1038,13893189767),(1044,3416427),(1048,75264635363109004216041653),(1054,131951059410991),(1055,113810661916807),(1069,136351858401432),(1072,123709890977992),(1090,828762948294213779),(1093,1121520016703504534),(1095,136905372786864),(1100,113809789468811),(1103,8486475169637500305608),(1105,1035945575932575944),(1109,130307229155533),(1113,8560329705974331457736),(1134,8486466158039527440518),(1139,1035945575932559499),(1148,127008760782983),(1158,1121523315976560841),(1164,842273746773524627),(1172,129206509478086),(1181,13893157009),(1187,102814606057614),(1190,12618090910408166268950),(1203,136351656902713),(1208,222104838873135),(1209,1121515067826962569),(1233,123159933321309),(1234,6125438744705404038538038238920710),(1250,85768417288283),(1251,1008891537675518010),(1253,1396146123604959254),(1261,9799082127),(1264,118210855911559),(1265,119857237205085),(1267,56826413423925238221193367),(1274,111829881547431942942285874),(1280,12765628834750780792858),(1287,9150548930945954291766),(1289,1117015867252736089),(1291,128648968003659),(1307,10334953487),(1310,9664471119),(1311,13825605729),(1314,13208337187767973437478),(1317,126457662332999),(1318,103916131229846),(1321,579425459663930110096941596806),(1330,1121523862846480534),(1332,100615649910926),(1333,846818694760842776950768074774),(1336,1085496167889240236),(1357,8486430115490425069607),(1358,8265123242997524987979),(1363,9150620988537844391975),(1374,8523413693231168536719),(1377,132506923409584),(1398,1441218404903411729),(1401,136905372278929),(1405,819738704729284624),(1418,72846414748459278966317232),(1426,108203104088588605979025455),(1432,117657945514073),(1442,1040432681274458250),(1454,8486484144393913065499),(1455,842273747645841542),(1459,74962293200719306162569384),(1461,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523274 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x104c11a84550135 0xb421080190066 0xd8c0eb40338132 0x146c4308443069e) (w 0xa1c0f6859d110a 0xd0c1a5805703f2 0x1e429581250012 0x23400b84210002)) (q (w 0x641ec82df0aae 0x5e0528099005a 0xd0c0fc80030b99 0x41ec80170246) (w 0x2d72001c0a50032 0x88c035855d148a 0x13f41408145093a 0xd2c0fc828709e6))) (q (q (w 0x29401683d90686 0x13d43b687130032 0xc01c808d0066 0xce20786ae802f) (w 0xf641a180350695 0x294016801701aa 0x2640428003099e 0x1a9c02186f48007)) (q (w 0x5e00086df0dee 0x152427b82570a05 0xf6a01ac01905ce 0x5c01a83f906ce) (w 0x184389834b050e 0xe62ab89a307b2 0xc01680d90165 0xcc35640438002)))) (q (q (q (w 0x18c41b585cb0b92 0x10bc39b403389ea 0x15e1438283017a 0x1cdc39e8a4b0a5d) (w 0x1ab417f803e80f3 0x15c0a28078807f 0xa1c01a83f90e06 0x10c38983d90696)) (q (w 0xc01680390002 0x39a021c099014a 0xd414183f9017a 0x1b8412540578002) (w 0xa1c15180330146 0x172c298801909da 0x88c072403386d6 0xfc05e82d70502))) (q (q (w 0xfe40a280a301ce 0x6242bf803500ae 0x1c4c00b80330002 0x29401c804300c2) (w 0x5e01680990006 0xc72019c0830131 0xd417f80ad07f2 0xa1c33d86730ce2)) (q (w 0xf641a1834b03fe 0x4c42ab80330e26 0x17fc00b802d014a 0x4001809907a2) (w 0x1ac02480ac8067 0x14642a3849d05de 0xa041118ac30666 0x1fc40a280e7017a))))) (q (q (q (q (w 0xa1c01a805707f2 0xf641a1834b03f2 0x1db401980610e26 0xc052801909ea) (w 0x5c01680990002 0xf6421e888e8007 0x26405280030032 0x25200bc3570007)) (q (w 0x4a451e40338252 0xf4430582c4806b 0xcc4d181c30002 0x600186f1002e) (w 0x5e282852d0285 0x11f2019c50d0125 0x6c00b8033050e 0xb41ab80010386))) (q (q (w 0x6600c80990006 0x7ec2bf81970139 0xd0c0c480ab02e6 0x7fc0fe401b8696) (w 0x4ac1ec80190686 0x4c400d402d8002 0x640e18013005a 0x409583d90006)) (q (w 0xe09880888003 0x2009c2b30001 0x8cc00040198ab6 0xb611c80008037) (w 0x2019c5590001 0x42c0004039821e 0x10e1638000807f 0x2024c1010001)))) (q (q (q (w 0xb3c0004057820e 0x1ae1bb800080c3 0x203cc19f0001 0x8ec0004083834e) (w 0x2361618000810b 0x204ac1a50001 0x138400040998f8a 0x27648c80008137)) (q (w 0x2009c013138d 0x251c00040a3894a 0x2ae4f38000814b 0x2056c2430001) (w 0x133400040b3896e 0x396280800081b3 0x2073c4c30001 0x142400040f196d6))) (q (q (w 0x3e629f800081ef 0x207dc7eb0001 0x17b400040fd8626 0x40616c800081ff) (w 0x2082c48f0001 0xc2c000405580aa 0x1fe03f8000820f 0x2084c1bf0001)) (q (w 0x6d400040298052 0x4362d680008217 0x2087c20f0001 0x27c000411184ee) (w 0x12e0258000813f 0x2011c0230001 0x56c000411396be 0x4660998000822f)))))) (q (q (q (q (q (w 0x19ba000c2dd0001 0xa2064c6d70192 0x55c082411b88c2 0x8c4082411d8542) (w 0x1b3c02286ca8267 0x46c00541358da6 0x51e2d388e68277 0x7b40a1829f0209)) (q (w 0x43208ec11d00f2 0xaf208bc079022e 0x28c25d41498896 0x11fc5298027004a) (w 0xcc013c08700fe 0xeda051c1110032 0x1cf427c89a3024e 0x1c0c390839f0dba))) (q (q (w 0xcc23485bb0e26 0xe7c13541278222 0x1c9437b82ff13ea 0x49c36887230e2a) (w 0x28c23485bb0c82 0x44400c80330e26 0x112c500412780d6 0x53e50983668297)) (q (w 0x2f40678a130169 0x1c5438380130976 0x44408d806b0276 0x36c04081248027) (w 0x1aa2005c00b016b 0x1c2c38286f30296 0x1bd40a486a68237 0x4e410981088277)))) (q (q (q (w 0x42c03881f703ea 0x46c09d83830e86 0x26c05983d10c16 0x2406d808102be) (w 0x3d4024803f00ae 0x2e00981110016 0x145424485330aa9 0x1ac23b876d073e)) (q (w 0xbfc38a872509ea 0xcc038c7070e46 0x4c005872b0dee 0x2e09381110032) (w 0xcc23f802514a5 0x444043807f0976 0x961fe83968027 0x1fe05e80cd0196))) (q (q (w 0x26e02a80f90225 0x2ce041811d08a1 0xd7c049c0fb0125 0x2cc089806105a2) (w 0x4262ee806081f7 0x3e406c805503f2 0x36405a80fa81b3 0x3ee00581270166)) (q (w 0xc940fc80410b99 0x45c1438057007e 0x10601f80570126 0x2e005812701f6) (w 0x1b5207dca7108e5 0xa34176410b826a 0x9e0888026822f 0x2c00c8033087e))))) (q (q (q (q (w 0x13740fc80fa8237 0x3ee019810f025e 0x3ec1fc83970241 0x1c4c00580270236) (w 0x1ac08880190066 0x4e00c8012804f 0x3e207dc5f906fd 0x1b7208dc111065a)) (q (w 0x131c06581f9022e 0x1c4c0928009017a 0x6242ea83d10bfe 0x46c08880130032) (w 0x2c009843e822f 0x4bc08b806a8237 0x1c8208bc4b90016 0x1cf439b8703008a))) (q (q (w 0x13d43188457031a 0x7a40168108823b 0xf54060814303f2 0x45c002811d021e) (w 0x4c00c811b00d6 0x190a009c033004e 0x1c0c3908027942e 0x3d438983d10c16)) (q (w 0xcc00980390146 0x22009c06b0222 0x7e45b340a382be 0x272060c2d10686) (w 0xc14086812503da 0x20e00980b50106 0xd2c175829b06fd 0x4bc3a1806105a2)))) (q (q (q (w 0x6242ea800b0262 0x7da005c0830e92 0x44c07c807b04f6 0x4c05a80830016) (w 0x28c021827c8017 0x2c021c03f00ae 0x13c0f740f98026 0x3e404c80db0102)) (q (w 0x2c01f80570146 0x304030400b8026 0x2c04180c70066 0x5c089404f8026) (w 0x4c05a804f0036 0x4c02180178016 0x41c11e80988037 0xfc02b80a30036))) (q (q (w 0x2e009800b002e 0xd2c06c82870125 0x2c059806105a2 0x26c00940178026) (w 0x4c05a80170016 0x2e009800b0082 0x4e36b83d30e81 0x5e00580fd0655)) (q (w 0x1e400dc09f00d5 0x50400d40418016 0x12ec0e480aa8087 0x12c02e804f810e) (w 0x5b400940818222 0x1b72009c36b0b96 0x88c097896704da 0x51400982d100c2))))))) (q (q (q (q (q (q (w 0x120c23487a1097e 0x4f404081310066 0x2c02081110096 0x4e005804300d6) (w 0x2c03c81f30011 0x6c020c057007e 0x392009c00b0026 0x106c09b401b80ea)) (q (w 0x9c41d384988087 0x154405d8549017a 0x2409782a90086 0x2340e480c900f6) (w 0xc6c0a2801905a2 0x1e841e885ff0906 0xcc33f812b08d2 0x6c00981f3009e))) (q (q (w 0x50409e80790082 0x4e00581110096 0x10e06480fb0685 0xb8c104826d0cdd) (w 0x1b742f1832480eb 0x1d0c097804300ea 0x19fc00980610446 0xc6c23481450f42)) (q (w 0x13c0f980330906 0x6c0a080790082 0x1ac00581110096 0x127450785928027) (w 0x18411188b304da 0x12ac0978967023e 0x120c0c485bd00a6 0x504027801b0066)))) (q (q (q (w 0x440f881450e92 0x5c088804b00f2 0x2c02581410082 0x4603580130222) (w 0xcc04384831579 0x444025807909ae 0x1ac005801102c2 0x894144826c8017)) (q (w 0x5d40c880c48023 0x782009c57703aa 0x14ba00bc4f50f52 0x5dc053400d801a) (w 0x3c0ed846b064a 0x11a42bc8b250c82 0x534008800d0322 0x15c2007c1890b7a))) (q (q (w 0x1e4c138822d002a 0x8044b88013051e 0x16ac008800f03c6 0x340cc81890b7a) (w 0x11a42bc8b250646 0x2692006c14d0a5e 0x172c21a82070402 0x3e0c485ab06d6)) (q (w 0x2532008c1af03c5 0x412009c7210352 0xfd200ac2a102ba 0x106407480d30926) (w 0x10613a80608037 0xbbc0b4813f0bad 0xa8c0824043820a 0x13e06885c08097))))) (q (q (q (q (w 0x1d6096806907e1 0x144203cc5810e49 0x16bc03180df00b6 0x12a03dc18900b7) (w 0x1bc33f401b8036 0x71c49484828103 0x20e00584a30622 0xbec3968b3105c9)) (q (w 0x49405e81190916 0x21e389812d00ee 0x20c04382630e59 0x126a041c05d0016) (w 0x20c18a883f0232 0x138c194408380ba 0x2360548566810f 0x4b4049c0870db9))) (q (q (w 0x2b42e288308137 0x634046409f80c2 0x101c1688287013e 0x145c04d883d0b16) (w 0x2c0c485d50032 0x22046c08300ba 0x15ec13f409f80ea 0x1cdc39e84770b3e)) (q (w 0x2264019832d01d6 0x27c20382870012 0x20c02e800b011a 0x16ac05880ee811b) (w 0x49403180770312 0x3a04fc74301ae 0x1b44392852f0606 0x1cdc04d82630b4a)))) (q (q (q (w 0x10d4180824d0066 0x27c38981890baa 0x25c041805d0016 0x12c2007c08d0e86) (w 0x174007801d803a 0x20e06e8392801f 0x1c4c4d182bd0e41 0x3d402e8083011b)) (q (w 0x3c04c80390092 0x39c019805e801f 0x2c06f88990012 0x634030405f80e6) (w 0x22640a2827b03be 0xb441438009020a 0x2c21a8301009a 0x1d0c0c485ab00e6))) (q (q (w 0x1cc04c800f00ba 0x292007c05d001e 0x1ce003812d0112 0x259c251830103b1) (w 0xcc05e80d10906 0x4b413140839132 0x80418084dd0f72 0x26e007800b0e86)) (q (w 0x1c0437a80c30de5 0x27e2db84870706 0x1cac14d83870205 0x1ec180809f0dee) (w 0x6404d800f0016 0x134004407b8e86 0x4a44e2404d8016 0xdec05b87910e0a)))))) (q (q (q (q (q (w 0xd9c1ca85b7090e 0x2f40678a1314d6 0x16c026889900fa 0x2c1e881890bfe) (w 0x26c03d8019001e 0x16dc24380c2809b 0x1c9c3a0871b0e1a 0x640c4804d00b6)) (q (w 0x3c005807b06da 0x12c4040400f8136 0x3e04d800f01b6 0x2402e80e10051) (w 0x3c01f803900ae 0xd24005400f8136 0x1c5c12486968053 0x2a6c4e5868e809b))) (q (q (w 0xa34022869880b7 0x1340a682710932 0x6242de810b00b6 0x182022c4f11052) (w 0x23c2dc82a904a6 0xfe444f821900b2 0x278a026c41706ce 0x6340268703006a)) (q (w 0x272a01ac033008a 0xd436886950b4a 0x2f406881890b7a 0xcc24180290b82) (w 0xd600c800f0016 0xd4004807500a5 0xfe41b382e8806b 0x268c27e81ad093a)))) (q (q (q (w 0xeb41d48033082e 0x244094888f0746 0x1c06b81250112 0x9601286a0808b) (w 0x1bdc36880790e45 0xcc2418029004a 0x1cc02287130032 0x96007800b006a)) (q (w 0x4a44d185e906cd 0x4b40294035947e 0x1160128019006a 0x1a40ee82bf0249) (w 0x2bb454e867906e2 0x1b44004872508d6 0x11437b872b0f72 0x17c4005848b05f6))) (q (q (w 0x6242de85d507a2 0xcc24180250032 0x640278034808b 0x1c92026c045004a) (w 0x1b44391841f001a 0xcc0058045009a 0x1160b3831a801b 0x1cf436e85810e6d)) (q (w 0x3438980450e06 0x3c00580330906 0x1cc00c8034801b 0x2c012800d0e5a) (w 0x3744f083b4801b 0x284c0ac4025800a 0x4b451f40358e26 0x64012404d806a))))) (q (q (q (q (w 0x1fc0378052804b 0x3c01483d10bfe 0x9438980190906 0x94026800d0066) (w 0x492026c00d0032 0x61447c8035019a 0x9438985810e46 0xcc24187250032)) (q (w 0x3402686f70da2 0x1caa006c00f0016 0x175a01ac6f700e2 0x4e453281010082) (w 0x6c2f584a9008e 0x170400489db002a 0x50a00ac0df0b5e 0x2242f784a909fe))) (q (q (w 0x2140738235007a 0x3c0058015000e 0x14a00ac5af01be 0x2934030401b93b6) (w 0x19b40d88143007b 0x1cc07380f110b6 0x5400d8007010a 0x120c00580df0b5e)) (q (w 0x3c00680330032 0x1840e681d2802b 0x1541828143012a 0x1942d486748037) (w 0x88c089806906ca 0x6c16682a3024a 0xa840c484690c82 0x6140218287053e)))) (q (q (q (w 0xcc00c84830016 0x6e00a800f001a 0x4b44d1814f0e59 0x5400d80530252) (w 0x3b433a40158032 0xa1c19281ff0ce6 0x120c0c281050096 0x23e451f80348037)) (q (w 0x8400f83b50036 0x1406d806f024a 0xcc2418019002a 0x16007800b001a) (w 0x50c01b825b0571 0x183c57989730702 0x14dc028845b05f2 0x11141f680d70012))) (q (q (w 0x4b449d81250612 0x120c251812900ee 0x1994030400d8016 0xa1c16885490b8a) (w 0xbd40ff85a90686 0x128c17d84450012 0x5606b800b0906 0xfbc20687970f99)) (q (w 0xcc007800d002a 0x2e200dc0050116 0x34400d802192ce 0xcc007800b001a) (w 0x15dc39b401b800a 0x120c251836f0dba 0x201ac12500c6 0xb8c337844d07ca)))))))) (q (q (q (q (q (q (w 0xde0c485bd03fe 0x2c006801b0069 0x36019800f000a 0x48c00dc5a711b9) (w 0x86c0e68060806b 0x12d4020c4fb0b0e 0x1e54451875b06c2 0x4542cd4047863e)) (q (w 0xa401a404b85e6 0xcc007800d0906 0x2f400c8013000a 0x3438983d10bfe) (w 0xd602580468027 0x1cf439b81991005 0x5c0f181b7049a 0xe340a183250686))) (q (q (w 0x1e543ad8361096a 0xd418f88a3005a 0x3c00580290096 0x18c0c485ab0906) (w 0x1dc00480970032 0x340098899024a 0x13ea014c0050066 0xda2018c0310b0e)) (q (w 0x3cc36e83f90022 0x1a1415581ff09ba 0xc4030802d0142 0x59c24b84ad005e) (w 0x175424185d105a2 0x226423481890b56 0x46092807700c6 0x1fe455388030185)))) (q (q (q (w 0x1ee412681bb0332 0x704192801703c6 0xa400885d1006e 0x1dc00c8009012e) (w 0x4c44c812500c6 0x1c4c0c485d50b56 0xdb4007800b001a 0x1400e8033000a)) (q (w 0x9e41ef85d6801b 0x462f5890d0952 0xf442ff80b70e25 0x440a340139426) (w 0x33c182807d0026 0xcc241800f01be 0x2007c00d000a 0xa141408145050e))) (q (q (w 0x2264092811300c6 0x14006800b001e 0x6002800d0316 0xf4430589a307c1) (w 0xe402480f50066 0x26400040058002 0x232002c0050b8e 0x401c804901ea)) (q (w 0x160988001800a 0x21a001c0030249 0x360c486dd0baa 0x17ac036400f8016) (w 0x4209800f02ce 0x8400580330906 0xea007c00b000a 0x2bec0ff86dd0aee))))) (q (q (q (q (w 0x11404940118172 0x4c42ea80110027 0x38c092818900c6 0xcc2418001001e) (w 0x35c001400f8016 0xcbc05c4003800e 0x1c4c1e885ff0196 0x49405e8013002f)) (q (w 0x6242ea80050112 0x3c00380190006 0x2c01984830002 0x222c00c85e6801f) (w 0xa6c0c1401381be 0x4c0c480b90a22 0x16bc001806313b6 0x1a42001c6a101be))) (q (q (w 0x4e38886750762 0x634092805500c1 0x5140f1856700c6 0x16ac1688287020a) (w 0x20f40c4858b064a 0xb605f80428053 0x2c2418029030a 0x3c001813100ce)) (q (w 0xe00580010066 0x4c4209801507dd 0xc04580330002 0x3c0158082801f) (w 0x136c004889900fa 0xc01984830016 0x38c44c8008801f 0x102007c003001e)))) (q (q (q (w 0x2bc455853b0432 0x222c28b85270752 0x6401080070826 0x120c00580d709b6) (w 0x400181310066 0x87439b400f801e 0x2bec0ff86dd0036 0x2c04980b90692)) (q (w 0x400181310906 0x3c01981890baa 0x4098800b0042 0x216c2298b14801f) (w 0x2407b80f102fe 0x2c06f805f1132 0x6400081310906 0x744336821a802b))) (q (q (w 0x120c014802d111e 0x6e000800b0262 0x1f405e878b0739 0x17fc00c80091132) (w 0x5400d801307a2 0x40018131001e 0xf2001c00b0066 0x57442d82b10362)) (q (w 0x35404e82810ade 0xc003808514d2 0x2c019800f0036 0x5a003c0250007) (w 0x3412e8011146e 0xcc00c801d0906 0x400181310016 0x4c405c4007800e)))))) (q (q (q (w 0x2c00389670013 0xa1c00440078002 0x36c092801f020a 0x341d08008801b) (w 0x40058003000e 0xa02001c001025e 0xabc35040078266 0x175405c8afb0dba)) (q (w 0x26002800b0312 0x15c01f8b45000d 0x26406d80bf0006 0xa003c00b0006) (w 0x5942f5400d8132 0x1c2c0e58708801f 0x1c640e587168023 0x12741b28011004e))) (q (q (w 0xa042eb81450446 0x1904143810501fe 0xf4423480b90c16 0xe407a802301b6) (w 0x24003800d001e 0xcc2418003000a 0x1403340078016 0x4097800b000e)) (q (w 0xf44305830c8003 0x20742e383350e26 0xc01c80f50132 0x6b0002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h40 h55 h59 h61 h62 h79 h80 h95 h96 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2523274 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1191 32),Z2235,Z3724⟩,⟨(R u79 Z343 79),(R (R Z1390 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3915⟩,⟨(R u79 Z647 79),Z1764,Z2912,Z4112⟩,⟨(R u82 Z1007 82),(R u40 Z2016 40),Z3341,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1234 u96 96),Z2268,Z3786⟩,⟨(R u65 Z440 65),Z1429,Z2655,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u40 (R u34 Z1800 34) 40),(R (R Z2991 u50 50) u62 62),(R (R Z4132 u62 62) u126 126)⟩,⟨Z1052,Z2077,Z3521,Z1052⟩⟩,⟨⟨(R u65 Z226 65),(R Z1282 u81 81),(R u125 Z2322 125),Z3837⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),Z2700,Z4025⟩,⟨(R u82 Z910 82),Z1882,Z3113,Z4163⟩,⟨(R u18 Z1088 18),(R u34 Z2132 34),Z3591,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),(R u63 Z2385 63),Z3883⟩,⟨Z558,(R (R Z1550 u96 96) u126 126),Z2783,Z4054⟩,⟨Z961,(R u98 Z1937 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z961⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2194 u59 59),Z3641,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1202 32),Z2242,Z3738⟩,⟨Z349,(R u32 Z1395 32),(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨(R u79 Z657 79),Z1777,(R (R Z2935 u59 59) u61 61),Z4118⟩,⟨(R u82 Z1011 82),(R u40 Z2025 40),Z3451,(R u82 Z1011 82)⟩⟩,⟨⟨Z139,Z1247,Z2275,Z3792⟩,⟨(R u65 Z447 65),(R Z1441 u96 96),Z2678,Z3950⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1827 98),Z3007,Z4138⟩,⟨Z1064,Z2094,Z3540,Z1064⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),Z2331,Z3849⟩,⟨(R u79 Z539 79),(R u125 Z1491 125),(R (R Z2726 u55 55) u61 61),Z4034⟩,⟨Z926,Z1894,(R (R Z3120 u123 123) u128 128),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3613,(R u82 Z1107 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1349,(R u63 Z2396 63),Z3895⟩,⟨(R u80 Z597 80),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2804 u114 114) u126 126),Z4060⟩,⟨(R Z966 u81 81),(R u98 Z1950 98),(R u63 (R u32 Z3273 32) 63),(R Z966 u81 81)⟩,⟨Z1158,Z2200,Z3668,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,Z2254,Z3758⟩,⟨(R u80 Z387 80),Z1404,Z2623,Z3929⟩,⟨Z669,Z1789,(R u125 Z2945 125),Z4122⟩,⟨Z1027,(R u40 Z2029 40),Z3488,Z1027⟩⟩,⟨⟨(R Z191 u66 66),(R Z1259 u17 17),(R Z2300 u61 61),Z3806⟩,⟨Z455,(R Z1446 u96 96),Z2682,Z3957⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1841 98),Z3071,Z4154⟩,⟨(R Z1072 u81 81),(R Z2111 u97 97),Z3561,(R Z1072 u81 81)⟩⟩,⟨⟨Z244,(R u18 Z1303 18),Z2362,Z3861⟩,⟨(R u79 Z545 79),Z1500,(R u125 Z2744 125),Z4041⟩,⟨Z937,(R Z1903 u97 97),(R u127 (R u125 Z3161 125) 127),Z937⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3617,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,(R (R Z1366 u31 31) u59 59),(R u80 Z2474 80),Z3902⟩,⟨(R u80 Z610 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2872,(R (R Z4064 u62 62) u126 126)⟩,⟨(R u18 Z972 18),(R Z1984 u55 55),Z3325,(R u18 Z972 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z3686,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1227,Z2259,Z3764⟩,⟨(R u1 Z417 1),(R u32 Z1412 32),(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨(R u80 Z699 80),(R Z1793 u97 97),Z2965,Z4128⟩,⟨Z1039,Z2064,Z3495,Z1039⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2309,Z3823⟩,⟨(R Z509 u66 66),Z1464,(R Z2694 u114 114),Z4017⟩,⟨(R (R u80 Z829 80) u96 96),(R Z1874 u33 33),(R Z3094 u59 59),Z4158⟩,⟨(R u18 Z1077 18),(R Z2116 u97 97),Z3577,(R u18 Z1077 18)⟩⟩,⟨⟨Z281,(R u82 Z1325 82),(R Z2376 u126 126),Z3875⟩,⟨Z554,Z1532,Z2756,Z4047⟩,⟨Z950,(R u40 (R u34 Z1916 34) 40),(R u127 (R u125 Z3165 125) 127),Z950⟩,⟨Z1129,Z2170,Z3632,Z1129⟩⟩,⟨⟨Z336,Z1375,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3909⟩,⟨Z637,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4108⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3333,(R u82 Z997 82)⟩,⟨Z1182,Z2223,Z3718,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,Z2236,Z3733⟩,⟨(R u79 Z344 79),(R (R Z1392 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3916⟩,⟨(R u79 Z648 79),Z1766,Z2922,(R (R Z4113 u62 62) u126 126)⟩,⟨(R u82 Z1008 82),(R u40 Z2019 40),Z3388,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2269,Z3787⟩,⟨(R u65 Z441 65),Z1430,Z2656,Z3944⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1802 34),Z2994,Z4135⟩,⟨Z1053,Z2080,Z3536,Z1053⟩⟩,⟨⟨(R u65 Z227 65),(R Z1285 u81 81),(R Z2324 u111 111),Z3840⟩,⟨Z528,(R u125 Z1480 125),(R (R Z2721 u55 55) u61 61),Z4030⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1887,Z3117,(R (R Z4164 u62 62) u126 126)⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3594,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1337,(R u63 Z2388 63),Z3884⟩,⟨Z562,(R u32 Z1617 32),Z2795,Z4055⟩,⟨Z962,(R u98 Z1938 98),(R u63 Z3269 63),Z962⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2195 u59 59),Z3642,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1205,Z2250,Z3739⟩,⟨Z353,(R u32 Z1399 32),(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨(R u79 Z658 79),Z1778,(R (R Z2938 u59 59) u61 61),Z4119⟩,⟨(R u82 Z1012 82),(R u40 Z2026 40),Z3452,(R u82 Z1012 82)⟩⟩,⟨⟨Z172,Z1248,Z2285,Z3794⟩,⟨(R u65 Z449 65),(R Z1442 u96 96),Z2679,Z3952⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1828 98),(R (R Z3012 u114 114) u126 126),Z4139⟩,⟨Z1065,Z2102,Z3543,Z1065⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2333,Z3854⟩,⟨Z542,(R u125 Z1492 125),(R u125 Z2734 125),Z4038⟩,⟨Z934,(R Z1899 u97 97),(R Z3121 u123 123),Z934⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3614,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,Z1355,(R u63 Z2399 63),Z3896⟩,⟨(R u80 Z598 80),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2805 u114 114) u126 126),Z4061⟩,⟨(R Z967 u81 81),(R Z1955 u104 104),(R u63 (R u32 Z3274 32) 63),(R Z967 u81 81)⟩,⟨Z1161,Z2205,Z3670,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1215,Z2255,Z3760⟩,⟨(R u80 Z393 80),(R u32 Z1406 32),Z2630,Z3930⟩,⟨Z671,Z1790,(R u125 Z2955 125),(R (R Z4123 u62 62) u126 126)⟩,⟨Z1032,(R u40 Z2030 40),Z3489,Z1032⟩⟩,⟨⟨Z194,Z1262,(R Z2302 u61 61),Z3810⟩,⟨Z491,Z1447,Z2690,Z3958⟩,⟨(R u80 Z814 80),(R Z1850 u104 104),Z3085,Z4155⟩,⟨(R Z1074 u81 81),(R Z2112 u97 97),Z3572,(R Z1074 u81 81)⟩⟩,⟨⟨Z247,(R u82 Z1316 82),Z2364,Z3864⟩,⟨Z548,(R u32 Z1501 32),(R u125 Z2746 125),Z4044⟩,⟨(R Z940 u17 17),Z1905,(R u127 (R u125 Z3162 125) 127),(R Z940 u17 17)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3618,(R u82 Z1120 82)⟩⟩,⟨⟨Z333,(R (R Z1367 u31 31) u59 59),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3906⟩,⟨Z615,(R u98 Z1735 98),(R u40 Z2878 40),Z4103⟩,⟨(R u18 Z981 18),Z1997,Z3327,(R u18 Z981 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3688,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1229 u96 96),Z2261,Z3765⟩,⟨(R u1 Z420 1),(R u32 Z1413 32),(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨(R u80 Z701 80),(R Z1794 u97 97),Z2968,Z4129⟩,⟨(R Z1046 u17 17),Z2065,Z3496,(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),Z1273,(R u125 Z2310 125),Z3826⟩,⟨(R Z511 u66 66),(R (R Z1469 u31 31) u61 61),(R Z2696 u114 114),Z4022⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),(R Z3096 u59 59),Z4160⟩,⟨(R u18 Z1081 18),(R u34 Z2119 34),Z3578,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1328 82),(R Z2378 u126 126),Z3880⟩,⟨(R u79 Z555 79),Z1534,(R (R Z2778 u50 50) u62 62),Z4048⟩,⟨Z951,(R u40 (R u34 Z1917 34) 40),(R u127 (R u125 Z3166 125) 127),Z951⟩,⟨Z1132,(R Z2191 u59 59),Z3633,Z1132⟩⟩,⟨⟨(R u79 Z340 79),Z1381,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3912⟩,⟨Z638,Z1746,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4109⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3335,(R u82 Z998 82)⟩,⟨(R u32 Z1184 32),Z2229,Z3719,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1197 32),Z2239,Z3735⟩,⟨Z345,(R (R Z1393 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3917 u62 62) u126 126)⟩,⟨Z652,(R Z1768 u33 33),(R (R Z2933 u59 59) u61 61),Z4114⟩,⟨(R u82 Z1009 82),(R u40 Z2020 40),Z3422,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1239,Z2271,Z3789⟩,⟨(R u65 Z443 65),Z1436,(R Z2670 u50 50),Z3945⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u40 (R u34 Z1810 34) 40),Z2995,Z4136⟩,⟨Z1057,Z2091,Z3538,Z1057⟩⟩,⟨⟨(R u65 Z231 65),(R Z1286 u81 81),Z2329,Z3847⟩,⟨Z532,(R u125 Z1482 125),(R (R Z2722 u55 55) u61 61),Z4032⟩,⟨Z917,Z1892,(R (R Z3118 u123 123) u128 128),Z4165⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3595,(R u18 Z1094 18)⟩⟩,⟨⟨Z310,Z1341,(R u63 Z2390 63),Z3885⟩,⟨Z569,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2800 u114 114) u126 126),Z4056⟩,⟨Z963,(R u98 Z1948 98),(R u63 Z3270 63),Z963⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2196 u59 59),Z3644,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,Z2252,Z3741⟩,⟨(R u40 Z360 40),(R u32 Z1400 32),(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨(R u79 Z659 79),Z1779,(R u125 Z2943 125),Z4120⟩,⟨Z1023,(R u40 Z2027 40),Z3456,Z1023⟩⟩,⟨⟨(R Z188 u66 66),Z1251,(R Z2297 u61 61),Z3800⟩,⟨(R u65 Z450 65),(R Z1443 u96 96),Z2680,Z3955⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1829 98),(R (R Z3016 u114 114) u126 126),(R (R Z4140 u62 62) u126 126)⟩,⟨(R Z1070 u81 81),Z2103,Z3546,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),Z2356,Z3858⟩,⟨(R u79 Z543 79),(R u125 Z1493 125),(R u125 Z2735 125),Z4039⟩,⟨Z935,(R Z1900 u97 97),(R (R Z3122 u123 123) u128 128),Z935⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3615,(R u82 Z1113 82)⟩⟩,⟨⟨Z330,(R (R Z1363 u31 31) u59 59),Z2435,Z3900⟩,⟨Z607,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2859,Z4062⟩,⟨(R Z969 u81 81),Z1958,Z3317,(R Z969 u81 81)⟩,⟨Z1167,Z2211,Z3683,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1218,Z2256,Z3762⟩,⟨(R Z402 u104 104),(R u32 Z1407 32),(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R Z694 u16 16),Z1791,(R u125 Z2957 125),Z4124⟩,⟨Z1037,(R u40 Z2031 40),Z3491,Z1037⟩⟩,⟨⟨(R u1 Z205 1),Z1264,Z2307,Z3813⟩,⟨Z497,Z1452,Z2691,Z3959⟩,⟨(R u80 Z816 80),Z1852,Z3086,Z4156⟩,⟨(R Z1075 u81 81),(R Z2114 u97 97),Z3574,(R Z1075 u81 81)⟩⟩,⟨⟨Z276,(R u82 Z1319 82),Z2368,Z3866⟩,⟨(R u79 Z550 79),(R u32 Z1502 32),(R Z2749 u119 119),Z4045⟩,⟨(R Z941 u17 17),(R u40 (R u34 Z1906 34) 40),(R u127 (R u125 Z3163 125) 127),(R Z941 u17 17)⟩,⟨(R u82 Z1121 82),(R u98 Z2163 98),Z3619,(R u82 Z1121 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1369,Z2488,Z3907⟩,⟨Z618,(R u98 Z1736 98),(R Z2881 u55 55),Z4104⟩,⟨(R u18 Z983 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3328,(R u18 Z983 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3691,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1232 u96 96),Z2265,Z3774⟩,⟨(R u1 Z423 1),Z1423,Z2647,Z3937⟩,⟨Z722,(R Z1795 u97 97),Z2969,Z4130⟩,⟨(R Z1048 u17 17),Z2074,Z3498,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),Z1274,Z2320,Z3830⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R Z2697 u114 114),Z4023⟩,⟨(R u82 Z906 82),Z1880,Z3111,(R (R Z4161 u62 62) u126 126)⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3579,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1329 82),(R Z2379 u126 126),Z3881⟩,⟨(R u79 Z556 79),(R (R Z1548 u96 96) u126 126),(R (R Z2779 u50 50) u62 62),(R (R Z4049 u62 62) u126 126)⟩,⟨Z952,(R u40 (R u34 Z1918 34) 40),(R (R u125 Z3175 125) u126 126),Z952⟩,⟨Z1135,Z2192,Z3635,Z1135⟩⟩,⟨⟨(R u79 Z341 79),(R Z1388 u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3913⟩,⟨(R u79 Z645 79),Z1754,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4110⟩,⟨(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),Z3337,(R u82 Z999 82)⟩,⟨(R u32 Z1187 32),Z2230,Z3721,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1200 32),Z2241,Z3737⟩,⟨(R u79 Z346 79),Z1394,Z2594,Z3918⟩,⟨(R u79 Z656 79),(R Z1769 u33 33),(R (R Z2934 u59 59) u61 61),Z4115⟩,⟨(R u82 Z1010 82),(R u40 Z2021 40),Z3439,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1245,Z2273,Z3791⟩,⟨(R u65 Z446 65),Z1440,(R Z2673 u50 50),Z3949⟩,⟨(R u80 (R u79 Z804 79) 80),(R u40 (R u34 Z1811 34) 40),Z3001,Z4137⟩,⟨Z1063,Z2093,Z3539,Z1063⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2330,Z3848⟩,⟨(R Z533 u15 15),Z1490,(R (R Z2724 u55 55) u61 61),(R (R Z4033 u62 62) u126 126)⟩,⟨Z924,Z1893,(R (R Z3119 u123 123) u128 128),(R (R Z4166 u62 62) u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3596,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z322 u15 15),Z1343,(R u63 Z2394 63),Z3886⟩,⟨(R Z590 u16 16),(R u32 (R Z1628 u31 31) 32),(R (R Z2801 u114 114) u126 126),Z4059⟩,⟨(R Z964 u81 81),(R u98 Z1949 98),(R u63 (R u32 Z3271 32) 63),(R Z964 u81 81)⟩,⟨Z1156,Z2198,Z3651,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1212,Z2253,Z3756⟩,⟨(R u80 Z384 80),(R u32 Z1401 32),(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨(R u79 Z660 79),Z1780,(R u125 Z2944 125),Z4121⟩,⟨Z1025,(R u40 Z2028 40),Z3458,Z1025⟩⟩,⟨⟨(R Z190 u66 66),(R Z1256 u17 17),(R Z2299 u61 61),Z3803⟩,⟨(R u65 Z452 65),(R Z1445 u96 96),Z2681,Z3956⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1839 98),(R (R Z3017 u114 114) u126 126),Z4153⟩,⟨(R Z1071 u81 81),Z2106,Z3553,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1302 18),Z2357,Z3860⟩,⟨(R u79 Z544 79),(R Z1494 u95 95),Z2736,Z4040⟩,⟨Z936,(R Z1901 u97 97),(R Z3123 u128 128),Z936⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3616,(R u82 Z1114 82)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1364 u31 31) u59 59),(R Z2458 u16 16),Z3901⟩,⟨(R u80 Z608 80),(R u34 Z1719 34),(R u40 Z2871 40),Z4063⟩,⟨(R u18 Z971 18),Z1969,Z3318,(R u18 Z971 18)⟩,⟨(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3684,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1224,Z2257,Z3763⟩,⟨Z406,(R u32 Z1411 32),(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨(R Z695 u16 16),Z1792,(R Z2962 u123 123),Z4127⟩,⟨Z1038,(R u40 Z2034 40),Z3493,Z1038⟩⟩,⟨⟨(R u1 Z206 1),Z1265,(R u125 Z2308 125),Z3817⟩,⟨(R Z507 u66 66),Z1455,Z2693,(R (R Z3960 u62 62) u126 126)⟩,⟨(R u80 Z818 80),Z1866,(R Z3092 u59 59),(R (R Z4157 u62 62) u126 126)⟩,⟨Z1076,(R Z2115 u97 97),Z3575,Z1076⟩⟩,⟨⟨Z277,(R u82 Z1323 82),Z2370,Z3868⟩,⟨(R u79 Z551 79),(R u32 Z1503 32),Z2753,Z4046⟩,⟨Z948,(R u34 Z1911 34),(R u127 (R u125 Z3164 125) 127),Z948⟩,⟨Z1126,Z2166,Z3620,Z1126⟩⟩,⟨⟨(R u79 Z335 79),Z1370,Z2499,Z3908⟩,⟨Z628,(R u98 Z1739 98),Z2898,Z4105⟩,⟨(R u18 Z985 18),(R (R Z2006 u104 104) u111 111),Z3331,(R u18 Z985 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3716,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1233 u96 96),Z2266,Z3784⟩,⟨(R u65 Z434 65),Z1424,Z2652,Z3938⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1796 u97 97),(R (R Z2990 u50 50) u62 62),Z4131⟩,⟨Z1051,Z2076,Z3517,Z1051⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R u125 Z2321 125),Z3835⟩,⟨Z516,(R (R Z1471 u31 31) u61 61),(R Z2699 u114 114),Z4024⟩,⟨(R u82 Z907 82),Z1881,Z3112,Z4162⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3589,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1331 82),(R Z2380 u126 126),Z3882⟩,⟨(R u79 Z557 79),(R (R Z1549 u96 96) u126 126),Z2782,Z4053⟩,⟨Z960,(R u98 Z1936 98),(R u63 Z3235 63),Z960⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2193 u59 59),Z3639,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z342,(R (R Z1389 u95 95) u123 123),Z2525,Z3914⟩,⟨(R u79 Z646 79),Z1763,(R (R Z2911 u104 104) u128 128),Z4111⟩,⟨(R u82 Z1000 82),(R u40 Z2013 40),Z3339,(R u82 Z1000 82)⟩,⟨(R u32 Z1190 32),Z2233,Z3722,(R u32 Z1190 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
