import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2564807 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 11437260579116744491030) (lf 106993846205060452603936802) (lf 113259361976336)) (node (lf 50031738707979) (lf 4094042145) (lf 7315742765) (lf 15369355310)) (node (lf 30239724199943) (lf 113813078204559) (lf 3293443) (lf 128657491050586)) (node (lf 11142112669538808283150) (lf 53332287348761) (lf 3424599) (lf 11142112669538808283150))) (node (node (lf 112161730035853) (lf 136901614297269) (lf 1892455) (lf 113259898847256)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 132506990739632) (lf 131953610063926)) (node (lf 3825606697) (lf 7584096329) (lf 3227941) (lf 16241279077)) (node (lf 7583703081) (lf 1794139) (lf 3342691) (lf 7583703081))) (node (node (lf 1466517) (lf 103916399583387) (lf 62129454243881) (lf 113260167282716)) (node (lf 53328528777241) (lf 7047028807) (lf 7852679253) (lf 14362001475)) (node (lf 58827831894059) (lf 16309215443) (lf 3408183) (lf 58827831894059)) (node (lf 12550840499) (lf 53332555816989) (lf 3457393) (lf 12550840499))) (node (node (lf 12282175639) (lf 4094074909) (lf 1630362445917274154) (lf 14630469667)) (node (lf 319523) (lf 129207314784459) (lf 208914994790492) (lf 131955220676686)) (node (lf 3288702989) (lf 1761367) (lf 3506497) (lf 3288702989)) (node (lf 12416622771) (lf 6510338139) (lf 3416479) (lf 12416622771)))) (node (node (node (lf 2617434119) (lf 101167352135846) (lf 128658297356515) (lf 15369109520)) (node (lf 12550643867) (lf 1441185969645944864) (lf 132507057873101) (lf 133052584837166)) (node (lf 88859811084653856798556166) (lf 13893157006) (lf 3482023) (lf 15033213024)) (node (lf 96768768688270) (lf 123709622509781) (lf 3359067) (lf 96768768688270))) (node (node (lf 43433863553039) (lf 136901614280857) (lf 1612345848116068390) (lf 10201374744)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 63228563054643) (lf 113262180548666)) (node (lf 12416524455) (lf 50033618231379) (lf 3162407) (lf 131956831289446)) (node (lf 97318524493969) (lf 12765570287955624935450) (lf 3457383) (lf 97318524493969))) (node (node (lf 1728663) (lf 103366643826842) (lf 132506789404841) (lf 10469810204)) (node (lf 2214797329) (lf 15638012103) (lf 136905641320629) (lf 15435874371)) (node (lf 90068884532266470469812234) (lf 7852466261) (lf 3522871) (lf 90068884532266470469812234)) (node (lf 133603213631667) (lf 6510321741) (lf 3424627) (lf 133603213631667))) (node (node (lf 118209782161559) (lf 499741) (lf 130307900137643) (lf 15704342563)) (node (lf 434217) (lf 128657491853515) (lf 778303) (lf 123159664394326)) (node (lf 12684992683) (lf 12617996333166656798742) (lf 3260741) (lf 12684992683)) (node (lf 12416622741) (lf 6376087631) (lf 3408255) (lf 12416622741)))) (node (node (node (lf 109962438312073) (lf 1515577) (lf 827491) (lf 133050571571216)) (node (lf 120409073885339) (lf 614467) (lf 1080994217999302828) (lf 113261912113206)) (node (lf 127005875314855) (lf 6510207049) (lf 3211535) (lf 131956428636256)) (node (lf 3288719405) (lf 136904298930391) (lf 3375457) (lf 3288719405))) (node (node (lf 11745239183) (lf 1116994424494424216) (lf 128108608413863) (lf 131951596797976)) (node (lf 10403111055) (lf 118211393167559) (lf 1666395090623021106) (lf 12483076154)) (node (lf 15637815465) (lf 120410953392339) (lf 3359023) (lf 133056611369066)) (node (lf 1466419) (lf 120960977617098) (lf 3342697) (lf 1466419))) (node (node (lf 945853788618670228) (lf 1548349) (lf 9150634525732254580904) (lf 131951865233436)) (node (lf 10805813401) (lf 1663051) (lf 16712114409) (lf 2031683)) (node (lf 129205167055019) (lf 14564368595) (lf 3440955) (lf 129205167055019)) (node (lf 3825639475) (lf 123709890977997) (lf 3309941) (lf 3825639475))) (node (node (lf 14429905047) (lf 516155) (lf 1062978719843958954) (lf 100067235512366)) (node (lf 1876137) (lf 630797) (lf 1974497) (lf 128657222615126)) (node (lf 15906250925) (lf 118211661586583) (lf 3162443) (lf 15906250925)) (node (lf 1499191) (lf 6510321697) (lf 3539327) (lf 1499191)))) (node (node (node (lf 5033385995) (lf 3825639449) (lf 1876195) (lf 95667712540696)) (node (lf 14698373275) (lf 11953940565911115726914) (lf 7584161841) (lf 12214640694)) (node (lf 126456052383911) (lf 6510206993) (lf 3375389) (lf 15704342629)) (node (lf 62125695688721) (lf 136903762043033) (lf 3514795) (lf 62125695688721))) (node (node (lf 113261375783055) (lf 11584834534455804051498) (lf 127558852591782) (lf 95667980976156)) (node (lf 10738647182) (lf 117661570236615) (lf 134156727763122) (lf 131953878499386)) (node (lf 32438747504683) (lf 14698586323) (lf 3522863) (lf 16644980850)) (node (lf 11289920813158069854242) (lf 120410617757850) (lf 3457387) (lf 11289920813158069854242))) (node (node (lf 47830433718279) (lf 499771) (lf 59930564976683) (lf 12214255651)) (node (lf 15100813465) (lf 99739700883462732043010058) (lf 16711884985) (lf 13825253454)) (node (lf 1417261) (lf 16443449557) (lf 3350935) (lf 1417261)) (node (lf 3825639445) (lf 123709890928797) (lf 3187075) (lf 3825639445))) (node (node (lf 6789122479188201341064) (lf 4228341807) (lf 1941613) (lf 117659421818926)) (node (lf 125356406571176) (lf 15906611405) (lf 3195139) (lf 123159932829786)) (node (lf 25841409253391) (lf 118211594469526) (lf 3457359) (lf 25841409253391)) (node (lf 30239992635415) (lf 15101272225) (lf 95667175669776) (lf 30239992635415))))) (node (node (node (node (lf 1543626759) (lf 101717107957927) (lf 106994141352965631956762658) (lf 117657408552976)) (node (lf 1270046982634954762) (lf 3825606689) (lf 7584194637) (lf 126455514972206)) (node (lf 56628540203047) (lf 13893189830) (lf 3326211) (lf 131956025983066)) (node (lf 97318524510375) (lf 53332287332377) (lf 3473751) (lf 97318524510375))) (node (node (lf 1171471) (lf 101717107875993) (lf 57731273482279) (lf 117657945423896)) (node (lf 121508719763613) (lf 1876173) (lf 1990771) (lf 133053121708086)) (node (lf 7046832169) (lf 6510157841) (lf 3260709) (lf 2031717)) (node (lf 7583703057) (lf 51133398278219) (lf 3359079) (lf 7583703057))) (node (node (lf 1728661) (lf 102816351084699) (lf 13282128667113555558440) (lf 117658213859356)) (node (lf 2214830097) (lf 729161) (lf 7852679221) (lf 14630469699)) (node (lf 58827026554891) (lf 16309248211) (lf 3424567) (lf 58827026554891)) (node (lf 133603213615283) (lf 6241869853) (lf 3482023) (lf 133603213615283))) (node (node (lf 14429659287) (lf 499765) (lf 1630361895557480490) (lf 15033172003)) (node (lf 352291) (lf 129207314800843) (lf 208914994790460) (lf 133054732320846)) (node (lf 7315267629) (lf 48934106587207) (lf 3522881) (lf 7315267629)) (node (lf 12685058227) (lf 6510338135) (lf 3539325) (lf 12685058227)))) (node (node (node (lf 4764917767) (lf 101167352135830) (lf 133056343867619) (lf 126453501706256)) (node (lf 14698127515) (lf 1441185969377509408) (lf 132507057873069) (lf 16644423726)) (node (lf 88859811120682653817520134) (lf 113813011087502) (lf 3514795) (lf 15369764960)) (node (lf 96768768655502) (lf 136903762043093) (lf 3391835) (lf 96768768655502))) (node (node (lf 43433863536651) (lf 136901614182553) (lf 1612345298024710182) (lf 15369175064)) (node (lf 10805797015) (lf 56630687948871) (lf 1666395641519816786) (lf 117660227125306)) (node (lf 11342766217) (lf 63227757764691) (lf 3162411) (lf 133056342933606)) (node (lf 132503030849705) (lf 12765570287405265141786) (lf 3539303) (lf 132503030849705))) (node (node (lf 1466523) (lf 103366643761306) (lf 136904835915977) (lf 15369207836)) (node (lf 53328528744465) (lf 13490512009) (lf 134706483601589) (lf 15704342595)) (node (lf 102816082665643) (lf 5973385237) (lf 3211577) (lf 102816082665643)) (node (lf 16308953267) (lf 53332555702301) (lf 3506547) (lf 16308953267))) (node (node (lf 1499287) (lf 103916399665309) (lf 129207851638955) (lf 16107044899)) (node (lf 10773348927599370633250) (lf 630859) (lf 25636356158) (lf 14362124374)) (node (lf 11611234445) (lf 12617996332616565440534) (lf 3293509) (lf 11611234445)) (node (lf 16443187381) (lf 6376054863) (lf 3441023) (lf 16443187381)))) (node (node (node (lf 1812062219) (lf 3825655861) (lf 860261) (lf 16644177936)) (node (lf 1532059) (lf 680003) (lf 1974385) (lf 117659958689846)) (node (lf 127005875364007) (lf 7583948873) (lf 3162395) (lf 133055940280416)) (node (lf 3288719401) (lf 123709622509721) (lf 3408225) (lf 3288719401))) (node (node (lf 13892722831) (lf 1531963) (lf 127008828350631) (lf 133051108442136)) (node (lf 87971266216078) (lf 127007486189767) (lf 134706483716307) (lf 15369453626)) (node (lf 12416524425) (lf 133605092925651) (lf 3408175) (lf 16644915306)) (node (lf 32439284441139) (lf 120960977617050) (lf 3359083) (lf 32439284441139))) (node (node (lf 12147990677) (lf 4094124085) (lf 9150666052578913616040) (lf 133051376877596)) (node (lf 10805813393) (lf 50033081294923) (lf 16712114393) (lf 117661569302606)) (node (lf 102266259734699) (lf 14832804051) (lf 3473723) (lf 102266259734699)) (node (lf 4094074931) (lf 123709890977949) (lf 3342709) (lf 4094074931))) (node (node (lf 31337759301653) (lf 516151) (lf 129758144315562) (lf 102266258800686)) (node (lf 1482925) (lf 14832738507) (lf 16644964576) (lf 131955757547606)) (node (lf 15906349229) (lf 118761685926086) (lf 3342667) (lf 15906349229)) (node (lf 31339772796967) (lf 6510288929) (lf 83572547584016) (lf 31339772796967)))) (node (node (node (lf 5033517067) (lf 3825541145) (lf 1908965) (lf 100065759117336)) (node (lf 1286173) (lf 1679561) (lf 1657386792527921200) (lf 15369420854)) (node (lf 126456052433063) (lf 7583948817) (lf 3490077) (lf 15705350250)) (node (lf 3288702993) (lf 136903762026649) (lf 3539297) (lf 3288702993))) (node (node (lf 1187857) (lf 11584834534455804051482) (lf 127008761233574) (lf 100066027552796)) (node (lf 10335993998) (lf 126457663258823) (lf 1099011914909499570) (lf 133053390143546)) (node (lf 58827026571307) (lf 16309199059) (lf 3162419) (lf 58827026571307)) (node (lf 11289920815357093109794) (lf 1810525) (lf 3244397) (lf 11289920815357093109794))) (node (node (lf 47832447000599) (lf 4094124085) (lf 58830516477995) (lf 12482723875)) (node (lf 15100813457) (lf 99740291179273090748661770) (lf 1121530463204868280) (lf 15369617486)) (node (lf 3288703019) (lf 14564368533) (lf 3375425) (lf 3288703019)) (node (lf 7852204085) (lf 123709890863261) (lf 3219847) (lf 7852204085))) (node (node (lf 7969822190145161576596) (lf 4228309039) (lf 7584194667) (lf 119858445107246)) (node (lf 1368103) (lf 1695823) (lf 3227907) (lf 14630559834)) (node (lf 11142112670088899674150) (lf 1777753) (lf 3490127) (lf 11142112670088899674150)) (node (lf 11437260579666835947558) (lf 123709823844512) (lf 100065222246416) (lf 11437260579666835947558))))) (node (node (node (node (lf 2617368583) (lf 101717107859607) (lf 106994141370980030466244642) (lf 119856431841296)) (node (lf 1270064574820999178) (lf 1441185969646010416) (lf 7584194605) (lf 128654538260526)) (node (lf 56628003266567) (lf 113813011087502) (lf 3350935) (lf 133055537627226)) (node (lf 96218744414351) (lf 53332287234073) (lf 3490135) (lf 96218744414351))) (node (node (lf 25839664226315) (lf 136901614297257) (lf 1612345848116297798) (lf 119856968712216)) (node (lf 121508719730837) (lf 125358554317000) (lf 64329148555315) (lf 16644489270)) (node (lf 7046897705) (lf 7584096273) (lf 3309861) (lf 2031845)) (node (lf 97318524526737) (lf 12765570287955625001034) (lf 3408231) (lf 97318524526737))) (node (node (lf 1269911) (lf 846779546229620890) (lf 13282160193960214593576) (lf 119857237147676)) (node (lf 53328528777233) (lf 860233) (lf 13724904574675183108148) (lf 15033172035)) (node (lf 90067113590792198824411146) (lf 5973385299) (lf 3473719) (lf 90067113590792198824411146)) (node (lf 16308936883) (lf 6510321749) (lf 3359091) (lf 16308936883))) (node (node (lf 12282175639) (lf 4094009373) (lf 130307900334283) (lf 1876003)) (node (lf 417827) (lf 119860593524939) (lf 208914994659388) (lf 16644685902)) (node (lf 7315234829) (lf 12617996333166656897094) (lf 3547567) (lf 7315234829)) (node (lf 16443154611) (lf 6510338127) (lf 3359103) (lf 16443154611)))) (node (node (node (lf 4765048839) (lf 101167352037526) (lf 133056612303075) (lf 128652524994576)) (node (lf 12550643867) (lf 1441184869865881632) (lf 130307900154029) (lf 102266795671606)) (node (lf 100617059377319) (lf 6510207053) (lf 3547567) (lf 126458870415456)) (node (lf 96218677297294) (lf 119311441764505) (lf 3490139) (lf 96218677297294))) (node (node (lf 43433863536647) (lf 1116994424628740248) (lf 128108608643271) (lf 126454038577176)) (node (lf 10805797007) (lf 47834057990151) (lf 1666395641519816754) (lf 119859250413626)) (node (lf 15637749927) (lf 63228026200147) (lf 3244331) (lf 16644882534)) (node (lf 132503030849681) (lf 121510733439179) (lf 3211625) (lf 132503030849681))) (node (node (lf 1728667) (lf 846779546229620890) (lf 136904835915945) (lf 126454307012636)) (node (lf 6509830169) (lf 15638143177) (lf 1103514964915290292) (lf 16107044931)) (node (lf 129204361732267) (lf 7852499029) (lf 3359035) (lf 129204361732267)) (node (lf 16308986035) (lf 6510321693) (lf 3539315) (lf 16308986035))) (node (node (lf 1761431) (lf 103916399599773) (lf 129758144512202) (lf 16241279011)) (node (lf 1417385) (lf 761933) (lf 2040049) (lf 15369683030)) (node (lf 15906218155) (lf 119311441748167) (lf 3342661) (lf 15906218155)) (node (lf 12685058197) (lf 1843297) (lf 3473791) (lf 12685058197)))) (node (node (node (lf 2885804043) (lf 3825655849) (lf 893029) (lf 85772107743256)) (node (lf 1794203) (lf 811075) (lf 7584194665) (lf 119858981978166)) (node (lf 100067236446375) (lf 5302198289) (lf 3244315) (lf 16644833376)) (node (lf 3288719377) (lf 136903762043081) (lf 3440993) (lf 3288719377))) (node (node (lf 113811198713999) (lf 33539064422427) (lf 127558852821190) (lf 16644243480)) (node (lf 10738679958) (lf 127008023060679) (lf 134156727894226) (lf 126456320278586)) (node (lf 15637881001) (lf 14430150867) (lf 3440943) (lf 133057014022256)) (node (lf 63225878454323) (lf 120960977551514) (lf 3391851) (lf 63225878454323))) (node (node (lf 954862087519273109) (lf 4094124077) (lf 1925227) (lf 16644276252)) (node (lf 15100813469) (lf 58829979639883) (lf 16712114361) (lf 119860592590926)) (node (lf 128654538801323) (lf 16443416787) (lf 3506491) (lf 128654538801323)) (node (lf 7852171315) (lf 121510733455517) (lf 3252619) (lf 7852171315))) (node (node (lf 119309428072601) (lf 516143) (lf 1062978719843958954) (lf 11677491246)) (node (lf 1876141) (lf 15906480331) (lf 3162371) (lf 133055269191766)) (node (lf 1433647) (lf 118761685926038) (lf 3408207) (lf 1433647)) (node (lf 31339772796951) (lf 12986944728738600517664) (lf 85771570872336) (lf 31339772796951)))) (node (node (node (lf 112711552868493) (lf 11511025036863824265240) (lf 1941733) (lf 102264782405656)) (node (lf 51131384602653) (lf 1745097) (lf 16175177905) (lf 126456051843126)) (node (lf 3288670247) (lf 7584096333) (lf 3178789) (lf 16107044965)) (node (lf 7583703085) (lf 136903761928345) (lf 3162467) (lf 7583703085))) (node (node (lf 792713258540826760) (lf 11584834534455803985946) (lf 1908841) (lf 102265050841116)) (node (lf 1318945) (lf 126458200129735) (lf 133605831098546) (lf 16644522042)) (node (lf 58827831877675) (lf 133605361377491) (lf 3277107) (lf 58827831877675)) (node (lf 102816619602099) (lf 53332555817045) (lf 3285391) (lf 102816619602099))) (node (node (lf 47832446984199) (lf 4094124077) (lf 1630362445917470794) (lf 13825064995)) (node (lf 88521223381137) (lf 120410416455883) (lf 7852630077) (lf 126457662455886)) (node (lf 4094009387) (lf 16443482325) (lf 3408193) (lf 4094009387)) (node (lf 7852236853) (lf 1008927827197329612) (lf 3375485) (lf 7852236853))) (node (node (lf 1269787) (lf 4094107697) (lf 62129722712109) (lf 123156980039726)) (node (lf 30239724216359) (lf 43435743043599) (lf 3260675) (lf 15369715802)) (node (lf 11142112670088899674126) (lf 53332287348821) (lf 3359063) (lf 11142112670088899674126)) (node (lf 11437260579666835947542) (lf 1859683) (lf 102264245534736) (lf 11437260579666835947542))))) (node (node (node (node (lf 4764852231) (lf 828762948696850582) (lf 133606435250403) (lf 123154966773776)) (node (lf 1286299) (lf 1441185969646010400) (lf 110016382146554406048989228) (lf 131953073193006)) (node (lf 56628540137479) (lf 13893189774) (lf 3449251) (lf 16644784218)) (node (lf 96768768688294) (lf 12691792317210304249880) (lf 3178841) (lf 96768768688294))) (node (node (lf 25839664226311) (lf 136901614297241) (lf 1612345848116297766) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 1630279) (lf 64329148424243) (lf 12482797626)) (node (lf 11879653543) (lf 1728595) (lf 3326245) (lf 128658296356966)) (node (lf 132503030849709) (lf 12765570287955625000986) (lf 3424615) (lf 132503030849709))) (node (node (lf 1466519) (lf 103366643826858) (lf 132506789404873) (lf 123155772080156)) (node (lf 6509830173) (lf 14564270279) (lf 136905641320661) (lf 1876035)) (node (lf 90068884478223274941366282) (lf 7852433491) (lf 3506487) (lf 90068884478223274941366282)) (node (lf 12550856883) (lf 53332555767837) (lf 3391859) (lf 12550856883))) (node (node (lf 14429659287) (lf 499757) (lf 130307900334251) (lf 15435874339)) (node (lf 811043) (lf 128656686547147) (lf 208914457788476) (lf 119861129461846)) (node (lf 11879686315) (lf 12617996333166656897046) (lf 3178821) (lf 11879686315)) (node (lf 12685090997) (lf 6376087639) (lf 3383707) (lf 12685090997)))) (node (node (node (lf 109962438246537) (lf 100617260679318) (lf 1876069) (lf 131951059927056)) (node (lf 14698127515) (lf 581699) (lf 1067481769849749676) (lf 12214362166)) (node (lf 127005338443943) (lf 7583948877) (lf 3383707) (lf 128657893703776)) (node (lf 1450033) (lf 123709622509769) (lf 3318163) (lf 1450033))) (node (node (lf 9961593089371192508422) (lf 1116994424628641944) (lf 128108608643239) (lf 128653061865496)) (node (lf 10805764239) (lf 98531217785703672605851654) (lf 1666395641519685682) (lf 123157785346106)) (node (lf 12416589993) (lf 63228026216531) (lf 3326251) (lf 131957099724906)) (node (lf 1080961228892078224) (lf 121510733373595) (lf 3309929) (lf 1080961228892078224))) (node (node (lf 1728691) (lf 102816283967642) (lf 8855486620552901755048) (lf 128653330300956)) (node (lf 6509830161) (lf 14564270217) (lf 1117027413064843444) (lf 16241279043)) (node (lf 129205167038635) (lf 7852433429) (lf 3391803) (lf 129205167038635)) (node (lf 1089973376620331187) (lf 123709890978005) (lf 3277173) (lf 1089973376620331187))) (node (node (lf 14429905047) (lf 103915929829532) (lf 129758144512170) (lf 2031651)) (node (lf 1482921) (lf 893005) (lf 2040033) (lf 126458199326806)) (node (lf 12685025453) (lf 119311441649815) (lf 3342663) (lf 12685025453)) (node (lf 16443220149) (lf 6510321753) (lf 3506559) (lf 16443220149)))) (node (node (node (lf 2885902347) (lf 3825655833) (lf 958565) (lf 10200834072)) (node (lf 14698373275) (lf 630857) (lf 7584194609) (lf 123157516910646)) (node (lf 126455515512999) (lf 7584096335) (lf 3277083) (lf 15436914790)) (node (lf 7583703087) (lf 119311441666201) (lf 3490145) (lf 7583703087))) (node (node (lf 13892968591) (lf 32439015923739) (lf 127558852821158) (lf 10469269532)) (node (lf 10738679950) (lf 127008023109831) (lf 134156727894194) (lf 128655343566906)) (node (lf 1400875) (lf 133605361361107) (lf 3457327) (lf 16644964464)) (node (lf 63225878470707) (lf 990912328639266970) (lf 3441003) (lf 63225878470707))) (node (node (lf 1237015) (lf 4094124061) (lf 59930565173323) (lf 11677319203)) (node (lf 10805780625) (lf 50033081278475) (lf 16712016057) (lf 123159127523406)) (node (lf 128655344107691) (lf 14832836821) (lf 3522875) (lf 128655344107691)) (node (lf 4094107701) (lf 121510733389981) (lf 3449251) (lf 4094107701))) (node (node (lf 119309428007049) (lf 4228341815) (lf 129207784521898) (lf 113261375242286)) (node (lf 1876149) (lf 13758980237) (lf 3187075) (lf 16644751446)) (node (lf 26941189349415) (lf 118761685827734) (lf 3440975) (lf 26941189349415)) (node (lf 31339772698647) (lf 15101304993) (lf 9663963152) (lf 31339772698647)))) (node (node (node (lf 112161729937549) (lf 101717107974297) (lf 2007269) (lf 10201096216)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 16175145137) (lf 128655075131446)) (node (lf 3825541159) (lf 6510190609) (lf 3195173) (lf 16108003440)) (node (lf 3288670225) (lf 9150593986187708924056) (lf 3309923) (lf 3288670225))) (node (node (lf 792721505079361672) (lf 11584834533905444192282) (lf 62129454243913) (lf 10469531676)) (node (lf 2214830105) (lf 598087) (lf 2007157) (lf 13825065027)) (node (lf 32438747488267) (lf 14698602707) (lf 3359031) (lf 32438747488267)) (node (lf 12282405043) (lf 6510321755) (lf 3375473) (lf 12282405043))) (node (node (lf 1253527) (lf 4094124061) (lf 1630362445917470762) (lf 14362001443)) (node (lf 1008894837687255184) (lf 129206509478091) (lf 7315628093) (lf 128656685744206)) (node (lf 4094042157) (lf 14832803989) (lf 3473729) (lf 4094042157)) (node (lf 7852171285) (lf 1008927826794610844) (lf 3391869) (lf 7852171285))) (node (node (lf 50031738724379) (lf 4094107681) (lf 7315742797) (lf 11677769774)) (node (lf 56628003282983) (lf 12322848423038629232654) (lf 3285391) (lf 126458467762266)) (node (lf 11142112670088899641358) (lf 53332287348809) (lf 3408215) (lf 11142112670088899641358)) (node (lf 11437260579666835849238) (lf 63229100089443) (lf 9664225296) (lf 11437260579666835849238))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cee0d181970bf1 0x1cdc38a83170dc9 0x168e2f385a28e7b 0x156a29ac5d70a69) (w 0x114124473f8bce 0x1d0e01a83068e83 0x9222b1c50d0ac5 0x101c21a474580fa)) (q (w 0x19f40a886ae8e8f 0xa923a4c27504e2 0x179c2984397872e 0x9d413986708e97) (w 0x16562eb85948e9b 0x13aa3a7c5ef09d5 0x1d4e28787518bca 0x13ac2c885e70bc9))) (q (q (w 0x15362f3854c8eab 0x3ac2b5858f0a49 0x16a23acc2990eaf 0x1d6e21585a98a12) (w 0xec2298c73f0a61 0xa9c181475d85c6 0x1d86108820a8ebf 0x114a3b1c2b70605)) (q (w 0x9c43a84765825a 0x5440c647518a1e 0x1da6081817a8ecf 0x19423b5c1970515) (w 0x19423b6c7030782 0x11405b476f84ae 0x24c12447718172 0xdc0c54773839a)))) (q (q (q (w 0x9c4139868c8eeb 0xf841f186e68eef 0x1dee04a83b28ef3 0x1de437483e70df1) (w 0x1df60a0817c8ef3 0x1dfe13a82710ce5 0x14ea3c0c0db0171 0x3ac0dc851d0bb2)) (q (w 0x1e0e03880ba8a77 0x1146164843108a1 0x133a3c2c2590509 0x9443a2478783d6) (w 0x1e262a6855a8e8b 0x2d23c5c113086d 0x1e3e33c878d80ce 0x2d403280670d25))) (q (q (w 0x1e4e01b80b68f23 0x1e5633880370d21 0x165a3cbc2710511 0x1e662b085978b32) (w 0x15ea2bcc5c30af1 0x141c2a1457b8b32 0x177c2f0855c8a0f 0x1e762f385888f37)) (q (w 0x142c2aa479f8b22 0x1e862f0854e8a17 0x1de2285c50b0b19 0x14142b6478d8f1a) (w 0x13aa3d1c5270532 0xe341cb47a58bd6 0x19ec01b86d4872f 0x1ea628485368f4f))))) (q (q (q (q (w 0x1ba23d5c55f02fe 0x19f23d6c3e507d6 0x19e23d7c6d7006e 0x1ebc1f186d3006e) (w 0x19e41f1867c8f63 0x1c2c1f086fc8f67 0x14fe2f3853e8f6b 0x1ee60ff87b78ab6)) (q (w 0x15f23ddc5d70b01 0x170c2f6457d8bce 0x5fc29bc4eb0a6e 0x14e628685388f7b) (w 0x83a2bbc7bb0aed 0x17842ef47bf8226 0x1f0e01b81888f83 0x148c0dd84ff0a79))) (q (q (w 0x13fe37680f88377 0x149a3e2c5670531 0x1d5a282c0eb0a0a 0x91a0ecc29903b2) (w 0x52c293c24b0096 0x1f1e02f80b48eaf 0x107c25b47c98126 0x1f363cc82888f97)) (q (w 0x1aaa3e7c0970175 0xdd23e8c6af07c6 0x9cc3ca47d3867e 0x9cc34b47d584ea) (w 0x1f6601b80ba8faf 0x80411d87a10a81 0x1f6e203846e8a83 0x2d23eec7ab0511)))) (q (q (q (w 0x17842c547df812a 0x12f22bfc57f0fc3 0xadc18447e3880e 0x43c22484388fcb) (w 0x14d629a85428fcf 0x17922a1c1130319 0x1fa627582890e7e 0x9a431c47eb84d2)) (q (w 0x1fbe134864e8fdb 0x12d23f8c3ff0e1d 0x11c23f9c419083e 0x11c616f814d091a) (w 0xe361c6833506e9 0x82a2f7c5990bdd 0x1fde03087f5838e 0x1be2284c5090b81))) (q (q (w 0x11ca2e0c6470786 0x16ca3fcc16902e6 0x50411e45b38bce 0x3bc11647fb84be) (w 0x654145422d845e 0x6543d5828a845f 0xc9c1dc47fd89d2 0x1722400c2d10fff)) (q (w 0x179c2e245c98bae 0x19c06880b48b8b 0x40c3fe86049007 0xf8436a87a70066) (w 0xa1a3d3c02307ca 0x1ff2402c4e50f36 0x16cc2ee48078206 0x21c05a480988ba)))))) (q (q (q (q (q (w 0x123e20e848e9017 0x20360f081e70491 0x1be2407c24f0d55 0x13d2408c6d707d2) (w 0x428e88138bb2 0x4ec0a1881581d6 0x1aa401985fc8277 0x171e2f085c6902f)) (q (w 0x3a40cc1410301 0x14c4144400f859e 0x65412c82cf82fa 0x13d4000481b89d2) (w 0x59c0ab44f589ee 0x207610b863489ef 0x1a2a40fc7890479 0x1a42410c6bd0282))) (q (q (w 0x1b92411c69707ca 0xeca412c71507ca 0xf9436a4827812e 0x602408c81107c2) (w 0x14342ab48298206 0x155e10b86228a1b 0x102a415c1030855 0xb8c183440b8832)) (q (w 0x1b5c1f186d2905b 0x1eb43bc82e3105f 0x20ce19286e09063 0x5f241ac1510311) (w 0x2b418348378046 0x20ee0db84b09073 0x20ba41ec0950771 0x13a4414482f8f5a)))) (q (q (q (w 0x20fe02480b49053 0xa1c420c7b703f9 0x16e62e185b89087 0x170e0b4816f0311) (w 0x8ea422c1270311 0x17842da4847836e 0x212615983088b6b 0x8e2425c3ff08c5)) (q (w 0xf84357484d8a1a 0x254049884f8d5a 0x1c341f086fe90a3 0x1c3c1f0870090a7) (w 0x15c62ec85708e03 0xb6614c82d90ace 0x1c1a42ac05b0c4d 0xb8c1dc4857812a))) (q (q (w 0x1a1c0ca860e90b3 0x21760ba819710b7 0x139a39dc73b10b5 0xd6c02a485b88f6) (w 0xa920f4c05103d2 0xde41ba82b10712 0xe3c158837686b7 0x21862eb85a690bf)) (q (w 0x82a431c3f90169 0xa92432c1170252 0xd5c152486787a2 0x21ae01b830690d3) (w 0x2ea436c2f30ef5 0xe3c152486f812a 0x3b411848718712 0x219e1e7886690e7))))) (q (q (q (q (w 0x1182404c80909cd 0x45421b48758b72 0x21e6094811690ef 0x12c43dc865041d) (w 0x21fe035887d816a 0x143e28785dd09cd 0xa6400088130acd 0x204e0d988148acf)) (q (w 0x1c1a440c1ef099d 0x83a441c6e507d2 0x72412748858392 0x180c1f58600910f) (w 0x1bcc1f586e09113 0x19e41f3867a9117 0x223e06d80b6911b 0xae2204c4190811))) (q (q (w 0x1f341fa4891858e 0x224e19e83748f9b 0xcdc1d9835d0969 0x225e06c87c8912b) (w 0xa2a44cc2e30605 0x3aa44dc1fd0f6e 0xbcc1d941bb8376 0x72425e489d8772)) (q (w 0x2286219840a913f 0xfd20dfc1bf0415 0x1f842f448a38eaa 0x229e27583a5114b) (w 0x159a454c3e1077e 0xec2455c2d305ae 0x9a414348ad85ce 0x22c604b8248915f)))) (q (q (q (w 0x1622459c74d09d5 0x93a287c3a50a1e 0x11ec22e48b588d6 0xb2e165801088bb) (w 0xca42b341338266 0x22e60698770916f 0xde245dc011007d 0xefc1d448bd856e)) (q (w 0x2116422818c917f 0x23061d3879f07e9 0xb6c28185590ae5 0x35c05c45738002) (w 0x231602f80331187 0x3ac22081a10935 0xa642b5858f0a4a 0x139c1a481dd04ce))) (q (q (w 0x231e2df85dd09c2 0x2ea464c1c9096d 0x233604a88cb80da 0x233e1f186790066) (w 0xcc0698089016d 0x17e43bf87ed11a3 0xc94145828d0cee 0x68424d8125062e)) (q (w 0x19ea469c5bf0ab6 0x1e8a467c3e1119e 0x234c1fa80eb0692 0x164433f86570cea) (w 0x17742708321063a 0x19dc19285f9119e 0x22c05b47a3862e 0x1e8c13184e6919f))))))) (q (q (q (q (q (q (w 0x16541fa47a38bba 0xc5c34345818b02 0x44422484368b2b 0x15b4188829891a7) (w 0x235e1df88a291ab 0x17be27585ef0b09 0x228a46cc5e909d5 0x17842f448db879a)) (q (w 0x237e27588dd8bbe 0x15b414c48e189c2 0x238e2ee84e28adb 0xdd2472c06f06e9) (w 0xe2c25c88e7808e 0x17b427548e9898e 0x23a6474868a8bdb 0x23a4475c2bd0605))) (q (q (w 0x23b605e80b491d3 0x19f22cac4ed0b29 0x16562ca88ef89de 0x139a2c2c5990b09) (w 0x1a2a46ec4eb11ba 0x23a433b85958b2a 0x8fc28685f091d3 0x131c345423f89d6)) (q (w 0x23a423288f1896a 0x23a618b867688cb 0x1522479c0bd016d 0x7f42f885498aca) (w 0x97c11d456589d6 0x23de06c80b491eb 0x23c247cc5490401 0x119623288f1880e)))) (q (q (q (w 0x17e247dc04b1129 0x1a1c19288fd8066 0x1a1c47488ff860e 0x240e47588e89203) (w 0x2402482c06f0415 0x1194152848905ea 0x13bc34544658d02 0x1196232867d1203)) (q (w 0x23a4232834111d5 0x1a2a483c6870cfa 0x241e483890989da 0xa92485c1c90efd) (w 0x1a0417a890d8676 0x1a2c277890708ca 0x243e024820a920f 0x1324152848d01f1))) (q (q (w 0x54c23b491186aa 0x123615282f5091a 0x244e2268111086d 0x12da48ac3430cf5) (w 0x17a44594917809e 0x138448985df0bc2 0x101c23c84bf1222 0x11941df83e1120e)) (q (w 0x13c23245df8d02 0x15a418e82989167 0x77426285cf0b7a 0x12da488c5dd09c2) (w 0x241c20385df1166 0x177e232891511de 0x10ea459c2b90869 0x23623b2c4350eca))))) (q (q (q (q (w 0x8f42a7c54f0bc2 0x133c0f782489227 0x1234026804f096e 0x241c340840708ca) (w 0x1196232833b0bbe 0x123619288fd060d 0x1a1a2efc2df11fd 0xa942ef88ff91d2)) (q (w 0x23aa2efc8ef0d02 0x4b422748eb85be 0x23be3af8424889f 0x133a2b5c56b0531) (w 0x241e25a84bd03ca 0x177e27685df0d15 0x1a2a47ec0cf11f9 0x21c31c45df8bbe))) (q (q (w 0xd8405e80c70f1e 0x1e3e1c588e686c3 0x1d322c6c5990b19 0x240c343490b9216) (w 0x231a481c4ed0cfa 0xd8c18e8425092a 0x17942f388a306fe 0x13ac2f585d70b4e)) (q (w 0x186446282e48b4f 0x169c06780cd0bf2 0x162c48182d1074a 0x242c27585e90bc2) (w 0x19f42768687077e 0xa8433f86570cea 0x1a0c33c83a1111a 0x12d41fe878f09de)))) (q (q (q (w 0x162e2ef84c70972 0x1f4121823f0ce5 0x6c423983b9026e 0x90c17188e88487) (w 0xf8c26384b91216 0x19f4343878f0cf2 0x162c33d84ef09da 0x177c26384b908ca)) (q (w 0x162639f85888487 0x3542c5c06b0169 0x175e172846c8b4f 0xc1a2efc54f0475) (w 0x90c34545e191fa 0x13ac45283a68487 0x3b422988768bcb 0x131c0e681530396))) (q (q (w 0x1a0427884bd096a 0x179c27789068bcf 0x90c3ed84070d02 0x23ec25e45e788ca) (w 0x17ae15b83728bd3 0x241a39fc8f10485 0xa9416f88ff09da 0x1a042f3867d0e7e)) (q (w 0x1194121840708da 0x179e10b828a8487 0x1332008c12b0021 0x106c228412b883e) (w 0x133620f878688a3 0x114a267c41f099d 0x107424844538836 0x1cfe1ae88808923)))))) (q (q (q (q (q (w 0xb6a0a3c0e3028d 0x38c0a442db8522 0x110e20984428293 0x1312222c4130889) (w 0x3940dc44c5882e 0x121e20a84868373 0x42a0a2c0e30289 0x384084410b81c2)) (q (w 0xabe14782ae8213 0x1002201c0e70805 0x39c202440181ce 0xe36031838c880b) (w 0x1e123c3c3e1117d 0x39429d478584e2 0x15ce14885728a77 0x4ea2a0c2770a81))) (q (q (w 0xa44455413b81c6 0x22061f088d68f1f 0x2302446c293116d 0x140400048a587c2) (w 0x140e28180008a03 0x227cc4f90001 0x13f400044fb89f6 0x13f628e80ea8003)) (q (w 0x3aa28ec51f01d5 0x148c075451f8a42 0x3ae29280ea8a43 0x13aa14cc5690531) (w 0x166428d44eb8be2 0x148e2ec859c8a37 0x14a2289c5d90a25 0x176429545258bb2)))) (q (q (q (w 0x13e62ed84f88a53 0x13ea28ec5db0a39 0x175428f44fb8baa 0x62de80008a3f) (w 0xa62290c5bd0a41 0x163c28042998b7a 0x14ae2c7856a8a03 0x140a297c5590a5d)) (q (w 0xa5420145038ab2 0x100614a84008807 0x100a202c2950809 0x104420044038822) (w 0x101620884048803 0x1142206c4190819 0x107c39f4451825a 0x15a63d687b08ab3))) (q (q (w 0x83a2b5c2790ff5 0x1f842ba458f90f2 0x166603f88f48aeb 0xa1a2cec3370bd1) (w 0xb0c3ac45bd84ae 0x1766024887a8bab 0x9242edc16902a9 0x17c602685e9849e)) (q (w 0xe9a39fc7530ab5 0x17743f084e50e8a 0xbfa3a2c75311b2 0xd5425e45778aee) (w 0x1f405b47b1896e 0x21e617483028ff7 0x159a455c2670a09 0xa2a2b3c2ad0552))))) (q (q (q (q (w 0x140c2d048b78e7e 0x230619384b8917f 0x1d62462c0570165 0x11ec46e48d7827a) (w 0x82a46ec6850d0e 0x23c60e588e980d6 0xde23b0c1b10ec1 0xadc03688f58682)) (q (w 0x15d62ba83a491f7 0xa1a2d2c7c10b49 0x1cfc14348ff8ac6 0x178c2b1828c9207) (w 0x166425383a69217 0x129c272491589ca 0x171c0d884ae894f 0x12423a2c8d90e8a))) (q (q (w 0x246e23b891982da 0x16c1b3491d88da 0x248619c83b2923f 0x1d62491c2e30769) (w 0x2472242c4850906 0xc9c1ba491d85c6 0xf0c03f8914924b 0x176602785d8922b)) (q (w 0x1f32493c68101f1 0xb544534929818e 0x24ae0338374914f 0x1862496c0cd050d) (w 0x1241b9436186c2 0x16ec243492f86ee 0xd860668360890f 0xbfa2ddc407120d)))) (q (q (q (w 0x24c615683690006 0xeca499c40708d9 0xb842364935907e 0x23c1d949378912) (w 0x16c628285b0811f 0x12423ccc79907e9 0x11dc232816d0536 0x10da232c4071266)) (q (w 0x24a249cc43b0592 0x7bc267492984ae 0x24f60e6824e9277 0xed249fc55b0515) (w 0x12c1054941809a 0x13924a2c0451287 0x1cfc3cb48df91be 0xd924a4c259128f))) (q (q (w 0x13c2f8494b8556 0x25361a083748be3 0x22b402682e70769 0x253e0e48208915b) (w 0xf5e1eb83d50549 0x11b423b82f91231 0x147c29681469233 0x22c06989348a5b)) (q (w 0x254e244846c92a3 0xe2e1ca838b0549 0xa921cac44b0869 0xec21cdc39d0736) (w 0x96414349559282 0x256612c879692af 0x139a4adc0210079 0x14a40a2495d892e)))))))) (q (q (q (q (q (q (q (w 0x1724255414589fa 0x71c10744ab8f4a 0x25860f7812a92bf 0xea24b1c5b308b9) (w 0x252a4b2c3f50f3e 0x1f405a494b865e 0x17be2f7894a92cf 0x9224b4c3430979)) (q (w 0x70c25c496b8392 0x24405b496d8992 0x25be05e80c70c72 0xc0a48bc9170969) (w 0xb443af497185be 0x25ce19788a906ca 0x2da48ac25f1229 0x25524bac03301a6))) (q (q (w 0x15c4b349779232 0x16142c68367074e 0x16144b94979817a 0xadc21a49738e9e) (w 0x25f601980b692f7 0x32c31c85f90116 0x228a065c0bd0182 0x25524bcc74f12f2)) (q (w 0xcbc4bc497f85ba 0xdec1b0888092f3 0x15bc14b82ae9303 0x2c00c85030ae6) (w 0xd9c1b283a5074e 0x26044bc8678852f 0x2542157c68906f6 0x18e42fc839d07ae)))) (q (q (q (w 0x32c06380cf0c32 0xabc33d88a30d02 0x19f42ca867706f6 0xabe0b681528197) (w 0xb6e3e2857105b5 0x24ba1cec381123d 0x11c124456f856e 0xc9c03e83750ae3)) (q (w 0x137416887450752 0xa24236867304a2 0x11ec24b868512b2 0xc8418e88c708f2) (w 0x22043a987e10ac6 0x1a0c20588d909d6 0x19d433f83610ade 0x19f42ca86770cae))) (q (q (w 0x1a2427686870196 0xc7416d40cb8cf6 0xdfc1be83a70032 0x23644b988a90fc2) (w 0x165433b86750cfe 0x13b43438455065e 0xb442f087a285b7 0x11ec3a988a904ce)) (q (w 0x19dc16d868511ba 0xcbc27686870b2a 0x19f433d80cb0cf2 0x123433b40cb8d12) (w 0xb8c4bb42db8b2a 0x19dc17182da86c3 0xb6e27686870b2a 0x19cc3d188fd12dd))))) (q (q (q (q (w 0x11ec3a9825904ce 0x165433b868511ba 0x13b406582db0d0e 0xf5c1da40cb8cfa) (w 0xa5e197829685b7 0x1d72246c2df12a5 0x1a2a2b9c2e31282 0x68428240cb8196)) (q (w 0x74429d45e1833a 0x1d1615882428a77 0x1a04159890d0485 0x125415384248ebb) (w 0x23f445c86388f47 0xfd42ca8677018e 0x1d5434383250bf2 0x174426247558cfa))) (q (q (w 0xb8c23245d18a56 0x1d7e171875e9173 0x231e3a7858d0751 0x112c12183271151) (w 0xb7c33d875d0e8e 0x90e23288b905a2 0x11ec46e87531221 0x19d433f82430d0a)) (q (w 0xdf41bf86870946 0xdec345856f0cf2 0x1742121c5950cee 0xc74232c1dd0692) (w 0x1d7619084e709c2 0x12d245cc34111c9 0x119427044c7898e 0x1d141b9446589ce)))) (q (q (q (w 0x165433b86790682 0x13863aa837b0196 0xb4417188a90cf5 0x109415383630606) (w 0x14ac24a859f080a 0x19d433f831d08ca 0x21841be837f08aa 0x128c3a987a50bba)) (q (w 0x165433b86830d0e 0xd0c04c83b886c7 0x90c1b184e0884b 0x90e33e80cb0eaa) (w 0x11ec3a985dd0eb9 0x19d433f82430d0a 0x1a1c06584a30cfa 0xc0a065c4ed0eaa))) (q (q (w 0xa6c475424386da 0x32e065868a86c7 0xa5a270c25909c9 0xfd42c8857d0f3a) (w 0x19fe1928686852f 0x18e4045833f0765 0xefc33d83bb079a 0xd9a341c67d0196)) (q (w 0x161401980d3118a 0x19dc33f874f0bf2 0x242433d808b0b2a 0xecc19386830cf2) (w 0x18e433d83bb0116 0x19f406583bf079a 0x32e33e80cb07de 0x17aa047c343011d)))))) (q (q (q (q (q (w 0x11445e45958092 0xb343b245eb809a 0xacc1ca45f9886a 0x19de1978366872b) (w 0x23433fc1cd0491 0x32e48080ca8d07 0x15fe1d2857f06d5 0x2e2342c50b0479)) (q (w 0xcc05c474580ca 0x1d7618e856c8eab 0x19e2462c07f074d 0x3cc24848dd8702) (w 0x14a40a448e5899e 0x17c30d48eb89fa 0x92c34648fd819a 0xc942fd490984a2))) (q (q (w 0x7440ea8804921b 0x1a4c29e832f0372 0xc9c1a2892b0532 0x8ec1d483a705d6) (w 0x1a64347854d0f3a 0x7620dcc2c306f6 0x4840b082f10696 0x1e5c0b0c0a1013e)) (q (w 0x6e42ad8519050e 0x1a6432c868f00fe 0x23f440541b98586 0x75605e80c70c76) (w 0x76614489591211 0x1a5c278831b0d41 0x4dc0be42998632 0x158c29c81d905d7)))) (q (q (q (w 0xd2e18c869683b3 0xed41dc83f7107d 0x23f627786a48a7b 0x8c0ecc1d909d5) (w 0x7541f1819504ea 0x251a484c8fd0d2e 0x18ec346891184ae 0x75448480870126)) (q (w 0x65447e869707c6 0x13b4352490984ea 0x65c497c6a1123f 0x247c18b86a09283) (w 0x17ec48fc0330d22 0x23f434b49099212 0x1e52484c909128f 0x19c401885fb0532))) (q (q (w 0x17ea484c9090533 0x19c43ca80310632 0x964124868c8f2b 0x2540ec495184a2) (w 0x8c3ea88810d2a 0xec01c82fb032a 0x21c31d495382ea 0x31605e80c5016a)) (q (w 0xcfc1bc83010771 0xf8434a809512df 0xec01c80c512a6 0x2424349806d02ea) (w 0x9d44a087cc818b 0x34c31d8269079a 0xf3413c88a29283 0x21c049863b0d1a))))) (q (q (q (q (w 0x208c0ea8941016a 0x1b406285fb0066 0x3161f689090d26 0x65417d87d503b1) (w 0x5d401185fb0072 0xcfc34a83e1017a 0xdec1ba804d016a 0x314484869300da)) (q (w 0x93a062c947123e 0x31414c41d982a2 0xa662038476818b 0x622411c25f09cd) (w 0x2426338823d026e 0x1a9427686a1032e 0x1ddc0c7807d0a1a 0x34c31d868d04ae))) (q (q (w 0x17ec06280450172 0x125c1e684e6923f 0x1e0434b84ed0d42 0x34c31d868d04ae) (w 0x17ec06280450172 0x24c352891f0bc6 0xe041ba86928bc7 0xf841e1892906f6)) (q (w 0x13434a868d0eee 0x1e0434b80950126 0x34c31d80d70c36 0x17ec06280450172) (w 0x25434a45e38bc6 0x1434484491f87c2 0x24a42cd818f032a 0x95c0dc825707ea)))) (q (q (q (w 0x1a5434687770786 0x254049863b01be 0xec03e80c5010e 0x1dc448f83ed0bc6) (w 0x18ea0dcc947018a 0x178c0dc80870186 0xf8c03686928373 0xefc3bd86948b37)) (q (w 0x12447e86970776 0x178e06281b90176 0x1a4a484c1b912a1 0x17c036861b0702) (w 0x6e42cd80ba923f 0x166e47e8697018a 0x1d4c3a681d90eed 0x178c1fa8591008e))) (q (q (w 0x2dc05e80bb123e 0x1a5c2cd80c50372 0x216c34f492991fa 0x1f0402389091252) (w 0x247c2f183f50b26 0x6e405b80bd0176 0x23f434b859b018a 0x123c250459b925e)) (q (w 0x6440c984fc8bc7 0x207e40f89589213 0xf661ed83d90549 0xf6e1298219050d) (w 0x247e0c8819301d5 0x93a494c2df0e85 0x3e2497c24b03c6 0xd448649418d36))))))) (q (q (q (q (q (q (w 0xd4425a490d8ce2 0x25c4152494786b2 0x254e0a8824a92a3 0x2ea4b9c1a70311) (w 0x260604a897980be 0x260e42281190319 0x13de0c584f70319 0x2da4c2c10f086d)) (q (w 0x2626044898781aa 0x17ea4c5c0370611 0x1e7c1d2434b8696 0x15dc4a5479f87ea) (w 0xbd417245778556 0x263623b894b88de 0x29e029808d014d 0x246a4c7c12d0231))) (q (q (w 0x25a248dc933080e 0x132425b4969839a 0x1fc2b549918386 0x264e15982a48ad7) (w 0xeca4cac0fb0319 0x1c524cbc2a506ae 0x239c3d849998716 0x13b438a4947928e)) (q (w 0x204419f883c9337 0x20f60ba8569006e 0xde4163886d132d 0xcfc04a806d06ea) (w 0xdc40881750ad2 0x207a41ec83d0e16 0x6340c7813704ae 0x207e05e84e90316)))) (q (q (q (w 0x20f440888cd105d 0x13a410b884290db 0x26760f1826e9087 0x95c421499f82de) (w 0x11ec0d687109343 0xb44051846101be 0x62c02483b90766 0x4dc38781ff01f6)) (q (w 0x9240ec853f0b66 0xa1c0d8855b049e 0x2f427482171086 0x2ec02f862700ae) (w 0x268e41e86af012e 0x2ec4d1806b0b35 0x268e357883d012e 0x269603688510175))) (q (q (w 0x268e41e89a30ef2 0x226a4d2c83d1349 0x15c405d489b842e 0x26943bc8097134f) (w 0x1abc41e89a304a2 0x1ee63dc828a9347 0x20f44d18851016d 0x46407681569347)) (q (w 0x21b24d2c4f71306 0x25624d4c83d0612 0x118409b8189031e 0x156c4cd871108f6) (w 0x8042a2853f0b72 0xa9444a8713036e 0x26944d482b30866 0xb7438784f701f6))))) (q (q (q (q (w 0x1c2c27482d11062 0x1ac34b806d00ae 0x8cc02280b7017a 0x21ac41e886d1346) (w 0x151641e886f10da 0x37c07c81a50079 0xa8417b839f0442 0x1d4165830705d2)) (q (w 0x134086820b06ea 0xac44d280870096 0x21b43858309056e 0x15143bc89a30466) (w 0x13dc41e80b90176 0xb2e41e89a30466 0x1d406f89291331 0x1344c1820b06ea))) (q (q (w 0x1c2c2f580870096 0x2ec2a2877910da 0xbde41e82cb0172 0x84008803d01bd) (w 0xac418382df072e 0x60c0a6837906ea 0x2ec17b8087009a 0x15143bc82cb0172)) (q (w 0xb2e385883d10da 0xb2c043881f0c8d 0x20f405d80b900fa 0x120427142cb9346) (w 0x1de403682ca85ef 0x233440842cb8a8a 0x20f603687de8a8b 0xaea436c82f1022)))) (q (q (q (w 0xaee1bc8375058e 0xc6c303486f867e 0x266e19e84bc9333 0x1b4a44dc4e91135) (w 0xb2c1f183e5119a 0xe6441249a39022 0xf8c1f286d301be 0x20941eb83b2904b)) (q (w 0xb1c1f286db1022 0x2bc19f837906ea 0x1b4c4d18031015a 0x204416583e307ca) (w 0xb1c4cb482590da 0x268e1bc8375113a 0x8324cbc89d132d 0x1ac05d49a98226))) (q (q (w 0x20944d6c0371357 0x96412486aa935f 0x129423149b184a2 0x54416884e50de2) (w 0x93c1dc83bb026e 0x1aac2d987c1104e 0xa1c0db855b0aba 0x155c27489b11086)) (q (w 0x1a4c02b80b7017a 0x188c0248047135e 0x209401b80bb00be 0x210e16583e30dea) (w 0xeec2ab89b11009 0x210c25c83b3097e 0x1a4c023804900be 0x2ec16583e309d2)))))) (q (q (q (q (q (w 0x209401b80b7017a 0x209401b88cd135e 0x136442b4557812a 0x17ac02589830416) (w 0xf8c373804d06ea 0x2ec16583e10aae 0x256a402c825006e 0x8c406f82a101e6)) (q (w 0x136403a8133073e 0x215a421c20b021a 0x210c4d282df0716 0x2e440f88050306) (w 0x12c04986ad00fa 0xac404386450bd6 0x1bf4026837506f2 0x1b9c41280370176))) (q (q (w 0xb2c1f183e10aae 0x1b9c036882510d6 0xb2c1f0855707c6 0x155e10b87b88597) (w 0x204403685eb0169 0x4b408a47b98ef2 0x101221ac4350876 0x4fc00181b7117e)) (q (w 0x7fc0fd842b0282 0x14fc2d1817b02fe 0x13a4145855b0e96 0x13405940038206) (w 0x189401980671256 0x168e06780cd0c0a 0x1e341cc804d06e9 0x85c312870700ce)))) (q (q (q (w 0x1b405c478d8ef2 0xdbc3aa47a78f4e 0x1e9c06785a30c0a 0x1e9c06686248b47) (w 0x1341bc475580ce 0x1e342d18755016a 0x214c37c87791022 0x1c443e45a38f72)) (q (w 0x1d563dc87790596 0x168e3aa85a30d29 0x1a5a3aac1410e1d 0x5fc07d8103041e) (w 0x95c3cb855b0e96 0x181c32381950186 0xcc42880870096 0x1b405c80b50046))) (q (q (w 0x204427487b910a6 0x168c1f0867d0ef2 0x30c3cb45a38596 0x324001478d84ae) (w 0x162a001c217032a 0x1ee62d187a7812a 0x93c17187550d5d 0x1d2c0be81370772)) (q (w 0x85c064828b0ab6 0x17c02380490c4e 0x1a5c2d184e9016a 0x181c0ca80230f72) (w 0x2dc165867d0066 0x1d5404a85a28eab 0x1ee603680b48eab 0x1c323aac75510d9))))) (q (q (q (q (w 0xabc2364805886a 0x1b431142af88ee 0x2096058858a903f 0x5f409b8141101d) (w 0xa2c378855b0e96 0x180c1dc819505c6 0x85c03680490ad2 0x1d541f184e9019a)) (q (w 0x2c402380330046 0x21b4412859b0b46 0x2c402f881e8163 0x168a058c75507c6) (w 0x2da058c0b10fbe 0x2c62d180b1012a 0x19f22b4c2b70869 0x20522d1c2cb032e))) (q (q (w 0x139207fc10501fe 0xff425f842b0b4a 0x7ea2d2c4bd0972 0x141c313809f00e6) (w 0x15542a883990a36 0x6dc2cc85410e2a 0xf0c12f85a50e26 0xdd403e80bd09d2)) (q (w 0x2c40558379054e 0xb2c33e81030df2 0x21ec42986470d2e 0x1ce05880ab0596) (w 0x59416281250eb1 0x139c0ef834f05e2 0x27c05081fb09ca 0x146c28385dd0852)))) (q (q (q (w 0x15542a8854d0b52 0x1c140db823b0aa6 0x13a41e6825f0b4a 0x1bec058807d017a) (w 0x19ec08186c30cc2 0x191434a82cb07c2 0xde4153807307c2 0x12c026885310f6)) (q (w 0x2542f58851010e 0x1ce05880ab0596 0x11ca04fc1990bf9 0x59616880a188f2) (w 0x11d20efc52909f9 0x1cc46542f188f2 0xd3e2e384ae80e7 0x181223ac53902f5))) (q (q (w 0x1892257c60707c2 0x19ea2a0c62707c2 0x7ea2a8c67d07c2 0x25ec38b4553836e) (w 0x179a2d2c4190836 0xf8434a45e7832e 0xb2c2a846618d2e 0xdb61b683088aa3)) (q (w 0x1c12298c53102f5 0x1c1a37dc71307c2 0x20523aac71507c2 0x10e23efc2950822) (w 0xdbc184480f856e 0x1b6c1f2870a902b 0xb34164837687cb 0x156c29f81fa859b))))))))) (q (q (q (q (q (q (q (q (w 0x1ce0398544903f 0x171c23188010961 0xffc41485330b6a 0x2c4057886e8a8b) (w 0x1242400c81100e6 0xad44cb482582e6 0xcfc414c37906ea 0x2b440883e51002)) (q (w 0xf960588073015e 0x200609b8251059d 0x25ba408c3410819 0xf9405880af015a) (w 0x6542a8484380e6 0xe64027837490a3 0x213c12885410492 0x201c4ac8289042e))) (q (q (w 0x5fc3a5855b0eaa 0x8c05e84e90206 0x154405880af015a 0xf9401984af10a2) (w 0xaba2a0c84300e6 0x13c20583790602 0x31443d81c70396 0x2bc16588530a82)) (q (w 0x1cc42183e50162 0xd4416689508eab 0xadc45e856f0872 0xf9405880af0eaa) (w 0xb3642180730f6a 0xadc45e88110875 0x213c0a0881a86a3 0x1504062887b038e)))) (q (q (q (w 0xb34380835110a6 0xb2c4218551095e 0x2c40578023017a 0x31603983e50066) (w 0xa22166c39f06e9 0x12ba1a8c19504b2 0xf94039803310a2 0x93c4008248873f)) (q (w 0xff425881b7109e 0x2f416581f1086a 0x13c19382b7015a 0xf9445e83410df6) (w 0x14cc2e380b1015e 0x31407d839f02fe 0x1cc01184e90aa2 0x82c10887fc873f))) (q (q (w 0x22f4027839f0cc2 0x31407d8023017a 0x12bc2a880b1015e 0xe7e03983e50066) (w 0x10ac1ff82af0e01 0x102c0e3885301f6 0xc0415381cb0df6 0x46c43d804f06f2)) (q (w 0x2bc06282cb073e 0x46e03983e50162 0x16ac29c885102fd 0x13a42a884af0236) (w 0x31407d80330046 0xf944b7807307ca 0x2c403980ad015e 0x1cc16587b280e7))))) (q (q (q (q (w 0x25402480ba818b 0x84407d87fc8237 0xee4027820b041e 0x20c4183439f817a) (w 0xb3c0a086f107cb 0x2c405e84e904ae 0x3140cb8073105e 0x1cc1f2882e895f)) (q (w 0x1d2c175824e87cb 0x179c44d855b0362 0xb3a175c19709d2 0x1ac3494533826e) (w 0x25c05d805705d6 0x188c32184af0d56 0x180c01980d701a6 0x20bc05880bd064a))) (q (q (w 0xf8c06280730ef2 0x2ec2ed8570895f 0x11c1274541812e 0xb2c04b80bb0a82) (w 0x1de4257802307ca 0x2543bc454180e6 0x11f43ef455180e6 0x1407e80130366)) (q (w 0x8f411c846108c6 0x1d2c2a685b302f6 0x1a4c12c87970ab6 0x13a418382d11356) (w 0x50432f882f017a 0x8c2a883e50de2 0x65c2a087d1095e 0x1cc05880c507c6)))) (q (q (q (w 0xec04d80de88fb 0x144428b802f010a 0x627c800100ca 0x12be0398307105d) (w 0x12bc28bc137106d 0x11ec387883108e6 0x31403984e908f2 0x1742257c47d0b46)) (q (w 0x3a410a80fd0aa6 0xb1429585af0886 0x138c24d834d05da 0x13a421084af09ce) (w 0x1d2c38486c5018a 0x15743e0855b0a7e 0x168c3cb855f0a12 0x11f412c80b1017a))) (q (q (w 0x8c1f2870e81d3 0x13a40bd817f0282 0x1e5c2ad874b018a 0x2c405e847d0b46) (w 0x3a438644af84b2 0x11f406284af0206 0x2ea074c47d0d2e 0x4c002807d0002)) (q (w 0x5f40bd823d0046 0x1de41d087ad09d2 0x198c36280c500e6 0x156c2a6874b01d2) (w 0x2f423e85a30f2e 0x181a000c2590162 0x2b40578033073e 0x1c3c41883070046)))))) (q (q (q (q (q (w 0x20bc05880010282 0x11f406280730ef2 0x11c104400181d2 0x5521cfc20d01d3) (w 0x5a4167802307ca 0x9241278251026e 0x2f416584e9038e 0x11f42d180c50162)) (q (w 0x1de400087d1012e 0x1514402415580e6 0xb8c180870f081a 0x13c09b87130772) (w 0x92412581b1039a 0x1f4404b80c50596 0x55434b87790002 0x11f4039882f0046))) (q (q (w 0x150623d8808895f 0x103421a870d07fe 0xb8c18083bb0e1e 0x1c4c1dc83b305a2) (w 0x25c16581cd009e 0x5543bc80010fa2 0x94423e8073105e 0x14cc1274155895e)) (q (w 0x8c257825102aa 0x31405880bd09d2 0x1f4404b847d0b46 0x2c603987790002) (w 0x11c04b85db049d 0x2c405d83e50596 0x1de400087d1012e 0x2c405d857100e6)))) (q (q (q (w 0x1de400087d1012e 0xf8c388400180e6 0x600080730de6 0x1c52058c1030e19) (w 0x31600084ed07c6 0x13f20aac0490971 0xb2e27a80fd0366 0x427680c50ded)) (q (w 0x96c11c400180e6 0x1c1a039c2770366 0x3161f3800109de 0x212dc1b71341) (w 0x24c05d427789de 0x11bc17a847687cb 0x12be18d85fc88fb 0xc6430745338d52))) (q (q (w 0x2c434b45458e22 0xd2e1a586908163 0x1b6a2a8c2690c8d 0x22405a455f862e) (w 0x16ae18b87288b47 0x1b4a2d7c48b08dd 0x209412545db862e 0x13aa330c47d08de)) (q (w 0x1c0612c86fb909a 0x1f1a3aac097049d 0xc642fe4779812a 0x5bc3ab47ad8d52) (w 0xf0c485885a82df 0x13323d9c2690186 0xf923dac4b70f62 0x1d405c47d180be))))) (q (q (q (q (w 0xdc08b47fd9256 0x922400c0b9022f 0xee2402c24f02d2 0xc643ea4809809e) (w 0x204649c82b88fab 0x206e107804b0b15 0x10da412c4070875 0x79c123482f880e)) (q (w 0x4bc09481869063 0x210e153843a906f 0x17f435783190d51 0x2ec06b80d9006e) (w 0x21363bf8271016a 0x17c2427c20f038e 0x249a428c24f029e 0x87c13a877f100a))) (q (q (w 0x88e42782030446 0x213412781850fa1 0x88e42782030446 0x20160a585c30495) (w 0x88c13a87950175 0x23dc34b479584e6 0x17c13982230f2a 0x1e560f088308447)) (q (w 0x6e613981b90445 0x17d2418c3191065 0x21363288833864a 0x1ae42fe83250d5d) (w 0x214e04986ae909f 0x17f2436c0d90171 0x1ff243ec6b9064a 0x24c3bf47fd80ca)))) (q (q (q (w 0x24c35980f89137 0x6e411386bc917f 0x61410741b984e2 0x88c04981b89217) (w 0x17ac45d80388373 0x54c43d816b02ce 0x12c10780ad030a 0x1341bc8375058e)) (q (w 0xe4411840ad80e2 0x2e4094822381be 0xf40798071041e 0x83c0c1813302d6) (w 0x88435e413380e2 0x1acc09980f902d7 0x6e405682710efe 0x12c1078129010e))) (q (q (w 0x1c4026837906ea 0x9c40b588be815b 0x1c4025820f0252 0x3cc0d282228267) (w 0x21c0dc81890266 0xdd4025820f0252 0x1c405c80ad009a 0x44c01c40ad8efe)) (q (w 0x22f408b41338576 0xaec089877e822f 0x83c09480ad022e 0x2b6038804b009a) (w 0x1c0a0b5c3170c81 0x1ae20c1c6d5062e 0x1abc27882238a66 0x17f401b86a90632))))))) (q (q (q (q (q (q (w 0x9c405687830062 0x21c3dc40ad8efe 0x22fe1a082ba9177 0x1ee2056c0ad0eed) (w 0xc5c30747b98126 0x256e0c2824e92a3 0xdd24b7c1c7041e 0x227417341e983d2)) (q (w 0x9cc2fd42e78772 0x1b405d803112de 0x8b24b7c0ad0126 0x7a40e3837509b2) (w 0x25ee056806d0372 0x52c406826f0491 0x24c056897b009e 0x1f543eb497b815a))) (q (q (w 0x2bc0c2895f0fab 0x25ec06a80891196 0x2b43dc80ad12de 0x232e099895e815f) (w 0x232c11683910fa9 0xdc4b7803b06ea 0x1b405680930176 0x13c127403b8372)) (q (w 0x2b405780930076 0x2be19a82a48077 0x92a116c275124d 0x34c0994335812e) (w 0x7a405d8129022e 0x24c3dc81c712be 0x2034116411780e2 0x4a43a681c710a2)))) (q (q (q (w 0x45c038809312be 0x6e4056803b0e9a 0x2b601c80ba8077 0x45e274857505fd) (w 0x184a0f4c3170c41 0x1f5637285758632 0x21461df83cd0c89 0x232e349827b0cf1)) (q (w 0x22322c0c5810ced 0x1882493c2d705a6 0x11c05a496f8636 0x26360a8898c92f7) (w 0x18ea4a0c2731281 0x9cc2cd499784e6 0x26be0a884769343 0x1c42460c4bf1181))) (q (q (w 0x18024ccc6d71332 0x2664418c83112a2 0x2666139869492a3 0x16ba2e0c8510b81) (w 0xb541d445af829a 0x26ce04883b29363 0x21da4dac44d086d 0x3b40a689b788a6)) (q (w 0x26ee27686609373 0x26f624484470549 0x22da4dfc1750869 0x17b245bc0cd042e) (w 0x15fa3adc3ff0eb6 0x1fc463457f865e 0xe0438a427984f2 0x1ac40d48c78c6a))))) (q (q (q (q (w 0x231e46386f69037 0x270631083810da5 0x270e38783810c5d 0x62a4e2c4090979) (w 0xc1a4e3c131025a 0x1fd24e4c29b05d2 0x9cc34949cb80d6 0xeec1d985c0939b)) (q (w 0x25861ae8960939f 0x14f2227c41b089d 0x9ac053453d812a 0x19de1f38676814f) (w 0xf6a4e8c14d12e5 0x39c3ef43db84e2 0x26f620e89bc8fbf 0x17423f9c7f3120d))) (q (q (w 0xfa42f745d1882e 0xd4613a83508bdf 0x96a2f3c2730bcd 0xfac498425b817e) (w 0x121620a8484920f 0x2522167c275059d 0x9cc2ab493184e2 0x1c0613887008aaf)) (q (w 0x22da07fc0e101fd 0xf8414b48b784e6 0xe761f1839c852f 0x15da1f1c3e9114d) (w 0x68c3d9457787d6 0xf9e1f3857e8f67 0x12da174c3af05d1 0x1d0a1d7c7b1099e)))) (q (q (q (w 0x13bc35e457f85c6 0x25261dd83b2914f 0x19024e9c2b90e8d 0x82a4eac5f50632) (w 0x21c2c541e383c6 0x1ac0e5820e93af 0xaf64e482bc93b3 0x24e422949c99316)) (q (w 0xc6c3094939886e 0x181a4eec6e513b7 0x250c2c549df862e 0xd4184494380d6) (w 0x278e03280b493c3 0x110a4f2c15308dd 0xf044b244438b62 0x259601887808b63))) (q (q (w 0x279e237847d0921 0x10ea4f4c72501f1 0x25143ec48119022 0x13a42d849eb80d6) (w 0x27b601d820a8b63 0xf24f7c14d030d 0x1144184403d806a 0x7243da44518316)) (q (w 0x27c620c80f88f6b 0x4aa0dec1bd01f1 0x5740a2435586aa 0x202412449f38036) (w 0x54429348098132 0x27de04883b493eb 0x9124fcc1ad0311 0xb1c434408d811a)))))) (q (q (q (q (q (w 0x15b2122c37506f2 0x71c12342c7861e 0x279c0b8846e861f 0x21a60e3824882e3) (w 0x25224fdc2d10771 0x4440de4949864e 0x13924fec20b041a 0x16342ee83a71182)) (q (w 0x26a2460c74f0ea6 0x6dc0fe49ff80e2 0x1e5441b89f09403 0x88411289f0906f) (w 0x4d407489fc9407 0x209ac111086e 0xb444354a0589e2 0x9de13b8634940f))) (q (q (w 0xa12228c03708a1 0x40c34847ab8f56 0x1dfc0654a098dba 0x1b5c16a86f89417) (w 0x154e1388552941b 0x118238bc71701f1 0x11d42754a0f85a2 0x1a94081872c88eb)) (q (w 0x268e19e89a29423 0x177a509c2710bd9 0x135446445df84e2 0xd6426647b58f6a) (w 0x285609b817a86b3 0x11ca50bc1970511 0x12740b84a1985c2 0x5c0a3449d88de)))) (q (q (q (w 0x51e13882390476 0x286e0e581550415 0x12e20aac04702a9 0x21042f34a1d8392) (w 0x13c4734841842e 0x27e601889f891cf 0xea2439c0f310e5 0x43a946858d0a)) (q (w 0x72438086aa943f 0x11b43784a218362 0xb441fe847908ae 0x12dc26a890e88af) (w 0x41fe8a21097a 0x11dc3784a2189de 0xb441fe813708b6 0x1b4c1b1891c88b7))) (q (q (w 0x1a4c081847486c7 0x13bc000845b1442 0x9d427686f3032e 0x1bcc18b83629443) (w 0x11d2511c6e706c7 0x13b400086f3032e 0x40c0ba88cb09de 0x2f443f48cb8d26)) (q (w 0x9644fa86aa944b 0xf142954a2784a2 0x28ae17186e69453 0x8c2455c2631155) (w 0x272c08687950372 0xc43b84a2d830e 0x28be05e80cf0c06 0x2d2518c7f70c45))))) (q (q (q (q (w 0x28d60448a338ae2 0x149a511c3bf1445 0x54423789e702e6 0x28e609b8460946f) (w 0x6241838137141d 0x17842e94a0f806a 0xc5c50786d29477 0x31c51a8642941f)) (q (w 0xa141458251017a 0x52251ac7850d56 0x439f4149802a 0x28fe37b84ef147b) (w 0x29060bf80230ee1 0x1a4c08184eb0a72 0x2f45178679144a 0x1212512c42112b2))) (q (q (w 0x22a410d8219065a 0xc843fb86e70c46 0x1b0424d845706c6 0x84437484210cbe) (w 0x1d4c2df86f507fa 0x13bc00084ed0de6 0x1e1c515432d8dee 0xc5c03e86d308af)) (q (w 0x4dc22d84771376 0x13bc374842302f6 0x13b451b86790de6 0x232a211c3fd0dee) (w 0xcb423c846f026e 0x14e42c684230936 0x1d4c2df84eb0e9e 0x19e437984ef0002)))) (q (q (q (w 0xff437b84ed146e 0x4dc44f88ca865b 0x11e4454846f064e 0x108c1b1849b0dce) (w 0x1d3c2df85390b1a 0x1bcc210875309d6 0xcb451b86791442 0x13b40008a250d56)) (q (w 0x1ba451f8a3507fa 0xcb637886f709de 0xd8e3a985dd12b9 0x1ba400084211446) (w 0x65c33c8a2709de 0x1bdc27686f3065a 0x216a196c3fd0de2 0x156c12c895907e2))) (q (q (w 0x9fc44044238bba 0x11ec1df885b08ca 0x116c4b486e688b7 0xc8418e84230d56) (w 0x1d4c2ad85dd146a 0x41fe86eb0d82 0x13b437984ef0dd2 0xcb41ff86f50dee)) (q (w 0xf140ed85d088b7 0x216c27182870792 0xf142b6489f88f6 0xd242e848cb8792) (w 0x232c47088a3063a 0xc8444f82630bc2 0x11ec3a9855b0bba 0x76c51d84c4913f)))))))) (q (q (q (q (q (q (q (w 0x19e4517889e92bb 0xcb41ff845b032e 0x432f86eb0d82 0x13b437984ef0dd2) (w 0x1ed44e5432d8dee 0x1bc41ff86f508b7 0x9d43558679146e 0x13b41968271139a)) (q (w 0x279a196c3fd0dee 0x28860ac889f826e 0x3a608980e91351 0x5260bd814902fd) (w 0x28a2511c4ef0ded 0x8543c84a258792 0x177c09c807d0a0a 0x96426184a50e02))) (q (q (w 0xefc3bc86e68f23 0x245c37a4a2989ca 0x177451484bf0f22 0xff432f86eb0ea6) (w 0x419684010b42 0x188c33c82590dd2 0x256405e80cd145e 0x288c3748a3d146a)) (q (w 0x28ae4eb86928f23 0x287a3c8c7910d55 0x1f243114a3b9446 0x1a4a51ec0bd019a) (w 0x141410a821b1462 0x844144826304ce 0x28f432f86eb146a 0x1ba43c88a3f1463)))) (q (q (q (w 0xcb420085a11446 0x28dc0cb86788f23 0x153c0a34a438de6 0x19e4517828703a2) (w 0x1bcc0cb819d0bc2 0x13bc27680010dd2 0x964297865f0dd6 0xcb420085a10dee)) (q (w 0x1bda0a3ca3f0f22 0x1aac521819d89da 0x1e4437883fd028e 0x7465158642828f) (w 0x1ba2297c4ef143d 0x153e277852f0846 0x232a3c8c1470dee 0x76c2f08a1f8642))) (q (q (w 0x28bc42d84e3050e 0x13bc29786e90bba 0x11ec32f86eb0d82 0x1bdc515c1970cf2) (w 0x28fc0a386f30f22 0x7423c8c6ab04b2 0x1e420e8c0bd018e 0x28ac1444791833a)) (q (w 0x13b437486f3147a 0x3b409a4a4389de 0x1bda09ac1131272 0x1e4451f81471486) (w 0xc8409284428f23 0x197c3758a350936 0x283c3014a4588f6 0x63c0cb81a30cf2))))) (q (q (q (q (w 0x11ec2f685b9148a 0x437486f30b7e 0x283e27784ed0a5e 0x5ec0be80050215) (w 0x42e2248984800b 0x98c1338a0f0ded 0x51c1968a3f0f22 0x260048108828f)) (q (w 0x4260bd8a210291 0x1e2c08984d7073d 0x273413a86790f23 0x51c19686ef07fa) (w 0x9d409a8678941f 0x1bbc1fe86ed139a 0x51c13886ab065a 0x204209ac493141e))) (q (q (w 0x1e2c089849f08a2 0x1bcc4e682750cf2 0x1bbc0a38a0f026a 0x1fa209ac3fd065a) (w 0x1ba45178001144e 0xc5c16c414789de 0x6c1df83c9078a 0x117422f885b0642)) (q (w 0x108c2ae85b30f82 0x11ec16cc25912b2 0x110400d8144865b 0x117422f826304ce) (w 0x16fc2dc82890936 0x11ec3a985ed0ab6 0x1bc43c886ef065a 0x43748a2f028e)))) (q (q (q (w 0x197c37586c109de 0x6e37b8175026a 0x124c51b89310d55 0x13bc3748a2f0002) (w 0x1bac36082d8828b 0x11ec27786e9026a 0x85410989f2828f 0x28d4144845d08be)) (q (w 0x1d4c2f6855b0b72 0x11ec09a865f0dd6 0x28bc0a286f1028e 0x5d427780010dd2) (w 0x6e00d86f70d26 0x6c40a2c4ad0de9 0x84426e8209129e 0x5ec51a828901f6))) (q (q (w 0x1d4c3d485c70ab6 0x1aac09a85ed11b2 0x1ba40e880011262 0x11e4237813703e2) (w 0x228a0a3c4ef0cf2 0x2894295821d0706 0x99c28e80eb0a96 0xb1418e812504c6)) (q (w 0x156c24d8a350512 0x1b042f687530a12 0x744000865f0dd6 0x51c10ec4ef0dd2) (w 0x1e1c373414783e2 0x26ec168807d0122 0xb6627786e908ee 0xcb604480d51465)))))) (q (q (q (q (q (w 0x51e00d81470ded 0x1f418b89750da5 0x245c37a81b70476 0x180c3218a29097e) (w 0x28f406780c70d56 0x17742868289017a 0x1d4c27586230ab6 0x1ba40008693116e)) (q (w 0x3ec50a89e68847 0x110643b843701da 0x512211c4ef0845 0x126c27f84dd1322) (w 0x1bbc220843d089a 0xb6408181f3029e 0x14e43f085c70212 0x1a4c09a84eb11b2))) (q (q (w 0x14bc2df84ef0002 0x124c33c86f10d56 0x28d410a84fd0a52 0x197c375852f0ab6) (w 0x98c27786e90d26 0x9a4321825904ce 0x24449141098846 0x51c08486f6828b)) (q (w 0x1bda00dc01b0de2 0x7c400d847b043a 0x23841a488a28213 0xc840758a250a56) (w 0x8541098267063a 0x156c51e8a351486 0x14bc00086e90d56 0x1bac36084ef0a9e)))) (q (q (q (w 0x1bdc0a3c47b0cbe 0x6e08486930036 0x12084c0870f8d 0xc1a002c4fd0a4a) (w 0x51432142d988d6 0xeec1df83cd0dce 0x1b4c2bf8602828b 0x108e3738317064a)) (q (w 0x115a220c14d1405 0xb44235824b00fa 0x8c080817e88a3 0x1f407580b70a02) (w 0x1c042ef813f0272 0x13ac29c8259036e 0x1bbc0818a4088af 0x14e422b86f5080e))) (q (q (w 0x19e4109821509d6 0x43748a2f03a2 0x25643c280bd1446 0x6c32f86eb0d82) (w 0x12aa0e8ca3b0ab6 0x232c26088a3068a 0x28c418e83210ada 0x1b0400086e9147a)) (q (w 0x1bd451181350dd6 0x28ec2ad801b080e 0xd1637881d10d56 0x1f8424a845111dd) (w 0x17b446c84650b52 0xc7409a86eb0d82 0xc5c36981450642 0xc5c369814507ea))))) (q (q (q (q (w 0x1ba451e828904a2 0x128c37b84ef0002 0x1aac1a286ef0816 0x16442ad801b03a2) (w 0x6e3788a3b0bba 0x1bdc23d81470439 0xefc211401b8036 0x1ba4000825906c6)) (q (w 0x6c0cb867909de 0xd42ed41458de2 0x51435581510312 0x19e40c784ef0dd2) (w 0x6c0d18603032e 0xc405b41458de2 0x5160a286f6828f 0xf34373808f0c85))) (q (q (w 0x27ca0e8c3bb077e 0x117422f826304b2 0x17b42ad85b91456 0x13bc000847b0a5e) (w 0x65c09a865f0dd6 0x6e0a2801b0342 0x1bda0a2c5e10eb9 0x16e422f401b8036)) (q (w 0x6c0ce86f2843b 0x72404981d88037 0x19e44e682710d56 0x257a1a2c01b04ea) (w 0x108e089836380d6 0x19e413886ab139a 0x28b2228c01b04ea 0x102c51b849d09da)))) (q (q (q (w 0x1aac0a8834508a2 0x9d433c89cd04e2 0x1ac44243458036 0x115e0e3824e88a3) (w 0xc5c168886b0da5 0x216c2ee85b308ba 0x1bc413a8679026a 0x674379801b068a)) (q (w 0x1ac48589aa892b 0x1bd425881b1049e 0x11742db81d10b92 0x26cc1da832705a2) (w 0xf3437386430122 0x1bcc24a83bb077e 0x9c43558135033a 0x6c13a8679139a))) (q (q (w 0x1ba209ac3450de2 0xf9209ac1351446 0x273400d419d830a 0x190c044886883a3) (w 0x6c13886ab04d2 0x6e0e8813504a2 0x26d209ac3430971 0xd1620381d1821e)) (q (w 0x284a243c51f090d 0x286224ac47b043a 0x1f43ec44898912 0x14be01b882c8a3f) (w 0x116627384590751 0x1b4a1e8c3d112fd 0xf04462454b8636 0x149629284fc8a9f))))))) (q (q (q (q (q (q (w 0xaba2bfc271108d 0xc4422245b785c6 0xb0422245db8852 0x126a160c4270856) (w 0x404165444588f6 0x1bea165c139027e 0x10aa301c2710282 0x156c142465f880a)) (q (w 0x1b4e09c817a8d27 0x8e2373c1410471 0x12c229dc2710a76 0x16d423146eb87fe) (w 0x24c2376c3ff11b2 0x4341cf46f5832e 0x1d761df87068df7 0x924127816904dd))) (q (q (w 0x14ac17784e68f23 0xdaa295c213123e 0x15b2423c28f0526 0xc7e1bf837d063e) (w 0x67e10a819f0515 0x20aa477c2690c81 0x113421c490b8556 0x237e1df88de923f)) (q (w 0x52c491c1a50311 0x25fe40e86a4929f 0x62a4dac2750c31 0x1fa24ddc1a9021a) (w 0x40c3de49cd832e 0x27ce0ca86128f7b 0x9d433e4a0f8512 0x28661df8604942b)))) (q (q (q (w 0x15b2510c2690ca1 0x13d2511c3cb078e 0x177a016c02d0056 0x8441064a278362) (w 0x28a60bf828b01f6 0x288218fc505063d 0x232a515c2870ed6 0x63c01f4a2d9156)) (q (w 0x20864108732807f 0x1742517c3111195 0x6dc2ef4a31858a 0x13ec28a8082946b) (w 0x31c06785f48107 0xf0419785e489f7 0x145637b86550e72 0x10aa51dc3170d71))) (q (q (w 0x11ec3704a3d87fa 0x28ec3544a3f8dbe 0x1f7613a87dc9483 0x12c2521c0c70c81) (w 0x2442522c1b7065e 0x1b343ac4a47818e 0x7fa3acc66b0e3a 0x2042804a4980ae)) (q (w 0xede1dd83b69497 0x1cca0b3c16701f1 0x1c1a526c6bd0282 0x1af439986550ad6) (w 0x1ae40a0872e8ad7 0x27e04f86b8949f 0x18c2528c8810d29 0x1c7c07c4a53819a))))) (q (q (q (q (w 0x295e155872894ab 0x195252cc60901f1 0xf343204a5b879a 0x297e1c0862c94bb) (w 0x298631080c10c81 0xc5c31880c10ca1 0x28fc27340c194c2 0x16ae2d586dc947f)) (q (w 0xadc2d285f906ed 0x16942fc85948dbb 0x1b722cac421056e 0xadc1bb45f98842) (w 0x298619286088dbb 0x1b7a0dfc061037d 0x11ec4704a63862e 0x299e32580f894cb))) (q (q (w 0x29a631883810de5 0x1aaa378c9c30de1 0x190a355c61d0702 0x228a321c6150702) (w 0xbcc17440c18182 0xbce03889ec85d3 0x8ea4f6c0d10211 0x9c411e423b84e2)) (q (w 0x8e61388238847b 0x1df22ccc2710b31 0xf842a7477d84e2 0x1d0602387408a9f) (w 0x67a117c275045d 0x79c0f1419f84e6 0x110e209844283c7 0x121a342c2710d09)))) (q (q (q (w 0x3941654487882a 0x1ef613d87bc8597 0x1eaa11fc271047d 0x9ec42047ab84ea) (w 0x204e07288129083 0x1602489c2711225 0x9c448a458187c2 0x24461388910922b)) (q (w 0x280225ac4070969 0x9d43b54a0184e2 0xfa61f489b08ed7 0x237a373c2710dcd) (w 0x11ec38743e187c2 0x1be4506857691bf 0x66430645778dae 0x1bfa0ccc141149e))) (q (q (w 0x1bfe1b486770556 0x1b024b7c96f0be5 0x276c39b4847908e 0x276e0e382f29363) (w 0x1df22cac5950bf1 0xdec49245f98a72 0x29ae09b8238924b 0x3e2536c1c71209)) (q (w 0x72c4824a6f8296 0x1f4e03787d294e3 0x1872539c19702f5 0x21944424a75819a) (w 0x34c2c548858392 0xaf615e830894ef 0x1f22343c2750d0d 0xc44614a7981ae)))))) (q (q (q (q (q (w 0x29ee027820e9187 0x257a53ec3ed09e5 0xb3a432c1c710ca 0xeca167c13704a2) (w 0x14c41444a7f8bb2 0x2a0606b86308a63 0x115a541c06f12bd 0x3c03c4a8582a2)) (q (w 0xc42ba400f80f6 0x1f6405d80798dca 0x24941d3407b80d6 0x1c43a7858d1146) (w 0x249606889e28aeb 0x1cfe13a873f045d 0x1baa543c06b10c9 0x4340c346eb865e))) (q (q (w 0x13c4874a898356 0x12c02684bc921f 0x33c06685f29517 0x2a3e05e858a951b) (w 0x1a2a3fbc1b90fed 0x1452548c6bd06a2 0x19541e0807f0aea 0x1af4548861301a6)) (q (w 0x2a3c3a9855b10ca 0x9d4035858b0e0e 0x163c47845158d16 0x145603585150396) (w 0x2ec28a89ad00f1 0x288c451407980d6 0x1b441f688c70622 0x64c282886f0e46)))) (q (q (q (w 0x1b9452383db0322 0x35c01986550c6a 0x156c548861301a6 0x19bc54386bd0ea2) (w 0x1e43d38a8f0e46 0x1a2c13a806b0176 0x1d8411d407980f6 0x1ee2b08555050e)) (q (w 0x2e228ac0c50035 0x6c4373455581aa 0x3ec2ad820f0a9a 0x50427485310512) (w 0x1e2411e457584ae 0x6340978a6e8b1f 0x96437347898316 0x2a1e27787f29447))) (q (q (w 0x1af439985750ca9 0x217c057835a8aeb 0xd6e04a8920815f 0x1b9217ac2f512a9) (w 0x217e37b83eb87d6 0x248604a89ad14fd 0x248453fc3f70f4d 0xfac2a549218002)) (q (w 0x43d380db1112 0x21ba1f5c9211116 0x24841f5854b80e2 0x14541f5c00109de) (w 0x218c473887a90df 0x2002444c071135a 0x21ec10783f9021a 0x2224026804b06ea))))) (q (q (q (q (w 0x1a2a400c0710002 0x200443745758aea 0x21be27788829003 0x13c41f588010002) (w 0x17c42ba43eb8002 0x35406d873b05c6 0x26b44aa877b017a 0x13bc03580950f4e)) (q (w 0x15d600084f10002 0x14542ba8a7f0001 0x4277885e8a2b 0x1bc47a45158a2a) (w 0x1d92400c40d0aeb 0x21c44b8880109e2 0xadc2b78391071e 0xfac21080010b4a))) (q (q (w 0x65c24d43918a2a 0x443187d287d7 0x21bc28a809500e2 0x2d21c8c0010722) (w 0xb744384515809a 0x90e12183b08b4b 0x1fca1d8c2df10e1 0x1f4e20487658686)) (q (w 0x1f722cec59d0ec9 0x195434582691422 0x25c51947658722 0x1fce06185f28fbb) (w 0x220c00083f91079 0x2ae05583b29003 0xfec27880db1361 0x1b9439288670002)))) (q (q (q (w 0xcfc055837490df 0x20f2438c3fb0157 0x21bc0004889817a 0x19c46148019002) (w 0x19c28a892a90df 0x217c40088829117 0xd6e1ad82a49003 0x239e05f80c90be9)) (q (w 0x2f406c897f115d 0x13a61c8800109d2 0xdbc3ec80931349 0xdbe1c880371316) (w 0x1cda47ac06d1299 0x1ccc32a86130f66 0x36c40e87b38e0e 0x166c27880d501b2))) (q (q (w 0x218a490c0010722 0x17ae000806d0bd6 0x17ac2048341150d 0x440088f50712) (w 0x2dc17483068713 0x207401987b285d3 0xfec1ec888b05d2 0x200449083910b36)) (w 0x174c00109e2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835103),(1,17115737447974693725267195275279278097),(2,3367551376800435427685103380448792050972033058),(4,10847144907794660253719),(7,55616786528941771532173456),(8,109962371203209),(13,1753174),(22,14351922710003631538191),(29,14429921343),(30,7637744776267170939016),(31,720655664368648241),(57,1414162722278776874),(60,9150620989089882316894),(61,1059731987518835362877464117274),(65,19949415999091713996046342),(70,846779546229620893),(71,133605428519069),(79,8855274904080005603375),(80,129206173646957),(83,990894734506721437),(85,990912329042026657),(86,927837191085932688),(87,8412728725739107090582),(88,8486511180284925698087),(96,4868288383326301690490391341236286),(98,14630510679),(101,95663820357678),(116,127005942538415),(117,14905419600110310195234),(127,255045873673483133110347685898),(132,10738704537),(133,1085494518957334697),(139,227808473316528056540720521230),(141,14698569870),(149,134706416484532),(153,532377693099126095157727985807),(154,134156727836850),(157,264949393987766175309473579014),(162,2292159902540046336915620455915554),(163,96218006110353),(164,6126025544605040431963892701560870),(170,16376553623),(176,25942769225122153478127861994331950864809295323162),(178,129204025663563),(179,1026919682966642856),(181,927827292729384988),(183,102816216899757),(184,1080993118353236138),(193,1080983771161567322),(204,594281947880267333963476230187),(206,842269349062697110),(207,1441182120080048145),(220,12416393279),(221,282280554242613596177798856738),(222,8412557571359201657000),(223,101167352160409),(232,1121523315976298665),(234,100062068129825),(236,1058448728716075162),(239,11031603344631304355874),(241,103916131229846),(244,927825093706129432),(270,1914089222441812010),(273,1080977172750008378),(278,810743601982406719),(279,1441182670238515217),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,423370803921633306),(289,8117553800062038565066),(290,8412710711340798935190),(301,34760122461037210118594582),(315,10201325592),(316,28413151371721600143843357),(331,1282437145588709876344517400990511179273355296),(332,1094503917571096746),(343,1058470170803519662),(349,1035946125889749142),(350,8634112174271495790734),(352,108816532138533191453835302),(355,123314603015258981706301506),(357,247607957310063223079140941863),(358,614085967264501865862002835606),(359,6973639401789924311054),(364,1058470720894754958),(365,8412701696994047139994),(371,1053962723422486682),(372,614088990058693273248694075487),(373,31073828172354533782437102365253484558),(376,1058470170803388525),(377,118209782366271),(378,130306893635789),(379,1711431637256339501),(391,103366643867818),(399,16617317561422626187907447355697545233),(406,123707676123293),(410,120409141239978),(418,9187573052624927580329),(421,1008919578443644982),(423,1878064824006098994),(424,1441184319505956881),(426,134706416476340),(428,136355885293753),(429,1026941676018041032),(432,1080993118353580239),(433,12550856870),(438,977399330801049742),(439,70730646927129043646406751),(452,9150679563926679126111),(453,1121521666105204940),(454,14430150809),(456,1499231),(458,1121523315976560841),(459,1026940026482163865),(461,1121521666105114777),(462,12618009843415447429145),(463,12349530278),(471,1117026313418735794),(472,71032804631086303169601739),(475,986403780672307293),(488,123709756661965),(491,1026942225773822109),(493,1441184319908610073),(496,522470889196339260),(497,3948017612972844769342),(498,12550586510),(499,34760011924705551143452694),(500,12765628834750780792858),(501,1657386792527921199),(512,194620672491619),(513,194621209362531),(514,194621209395299),(516,15705358563),(517,16242229475),(518,16242262243),(529,127006143865007),(530,133605361270971),(538,1040455772025569454),(544,75264303263144142135746731),(545,31738066224962816010682402),(546,1657386792460812336),(551,1080992019110232231),(552,133603213631654),(553,1117024664621220008),(555,102816619511962),(556,7708172336237054321208571025776666),(557,133605830910135),(558,1630365194696540234),(562,7707597932361278720592461202784322),(568,8670987641972487217325),(570,3468267135425726201894),(574,129207784546474),(578,279807395206457740615961870370),(579,277331515939561726010775109666),(580,1085496717511073962),(582,1085496717980852429),(583,130307833036972),(584,131957301805228),(586,4169446099700865785898),(590,129207784317098),(595,14020043460559512240179),(597,4280162592940142247998),(599,837748703112060986),(602,1099011915513651410),(610,1675403390463148084),(611,1121529913046376658),(614,136355885252793),(615,136355885252788),(624,208914994659387),(628,1441288231005708317),(629,28991799358),(634,1751936541212622854),(635,1053944579131490446),(636,1769950939722104838),(637,85771571437601),(638,14315123789751604543522),(639,963869287847886934),(640,1823994135250550790),(641,1842008533760032774),(642,15089887040847405711394),(643,3449143),(644,3481969),(645,2842939),(646,3547451),(647,32644465531862044113453116),(649,3186971),(650,14161281174),(651,11142603614676092059695),(653,3514653),(654,14499591230488700059682),(655,113811198754843),(656,14794739135668052885538),(657,3187043),(658,10884029392041627942946),(659,12617998506),(660,3186987),(661,4237277715955412624493726247339979386374184994),(662,2150183021712667094620374800023562),(663,129207314800815),(664,18740564029514220810059808),(665,927843787484307514),(666,2548015),(667,20334755902),(668,3547439),(669,52174511276858908223245567086349860904),(670,15101288650),(671,3383607),(672,4169446099700731691068),(673,1040432130981970062),(674,1080987065535823951),(676,3547447),(677,1035948325248549047),(678,3383611),(679,12765583798204147130397),(680,123155772080189),(681,11437499272096421175334),(682,123705595445390),(683,2029358041783033077782),(684,136355885326525),(687,125907906732129),(689,3547457),(690,3468267139824309649430),(691,2028456387322359838346025126608906),(692,8523413693780991590574),(693,94909827478771122207686703),(694,15052993570294320398402),(695,127008090284239),(696,103366643630231),(697,129207382008015),(698,133605092802743),(699,37222805957337297256416767353769615374),(700,3481935),(701,3514703),(702,3383639),(703,11585073225236054728730),(704,284755528881373903497283764246),(706,3514711),(708,2842945),(709,12282232986),(710,3514715),(711,1445688469694529562),(714,9150666051479267893455),(715,3514721),(716,1414180314733232157),(717,1490998),(718,136355751149787),(721,102815075901590),(722,68917073739274662092333259),(723,123707340333210),(724,3481959),(725,1080990368231374945),(727,1085496717980590253),(728,240187873930720264126225162266),(729,3383659),(730,3416427),(731,8670987648569691291822),(732,3481963),(733,74962366992199753001500882),(734,11806195462790361382941),(736,123159933321309),(737,103915594293390),(738,3383667),(739,3416435),(740,3449203),(744,35365286459720864111280180),(746,2028461339082406254356239355281442),(747,8707921672962785788108),(748,126457998663854),(749,7302553856236453100279238557499430),(751,423371354281492506),(752,15089945614031377539106),(753,8892384613397849047212),(754,3468402267056396288026),(755,11806425144171730042905),(756,1053945129088696474),(757,1040450825364299871),(758,28454928446),(759,34760417753075723381891134),(760,128657021952174),(764,15975362285431414972430),(769,3948026603128125538351),(801,7895909108658951888924),(815,108211921663782136048042022),(816,8855495625550381531290),(827,12618090910408166268950),(831,133603280773274),(833,133603280773277),(834,232760536037143348928926007322),(835,131953073193023),(841,1855517135364096048),(853,7896044216647773003834),(873,91276187042908412123127846),(878,1040450275608486038),(883,11585037196439035723823),(885,111829881547431942942285874),(886,34760565381074806249078826),(888,8634085150470546735193),(890,508958438899179552),(893,101167352111273),(895,6937153602757642903437406078885910),(896,51681006338090),(907,1035926881885814886),(925,131953073455153),(926,136355549806798),(927,423369154452783121),(928,12617998487),(929,113813010899089),(930,100616052613262),(931,1094503917638443206),(932,1058469069210779711),(933,3383599),(934,12215238719),(935,28723363902),(936,27716730939),(937,27716730942),(938,120409074057386),(939,103366643802285),(940,594245071879327059109264850984),(941,34760565381074805980643366),(942,136354072371293),(943,129207314800711),(944,100615380738099),(945,127008023109834),(946,614087779140346008950328786958),(947,1058448728514674830),(948,91277699689437103546294314),(949,1441214006924009504),(950,8855419025868775497821),(951,1080949679992578107),(952,1310862),(953,16308994235),(954,113811266068646),(955,12483739711),(956,14698152089),(957,14765744338),(958,11142315338119512449038),(959,12483674175),(960,123705125642382),(961,118209782169742),(962,175925820325936),(963,1558298803491651610),(964,68915671633582329186009230),(965,1044962122311065775),(966,1441184319573041169),(967,247615514018881117783834509318),(968,842272098311438490),(969,113811198836890),(970,102816753819818),(971,1441184870067208224),(972,11843246596168608317472),(973,3121473),(974,3383643),(975,240188780772735502628699062304),(976,3416379),(977,13208765035231608365154),(978,28186492990),(979,14698340512),(980,3481903),(981,2213861516815712436238),(982,927843787484176442),(983,1008884938055467054),(984,133605831123122),(986,1094498966815842487),(987,2629943),(988,14429937824),(989,3449175),(990,3800452647788931833870),(991,1040432131183337622),(992,3416445),(993,113811266068650),(994,14315123807345938333762),(995,10738679961),(996,12550668441),(997,133606032556210),(998,240188780772721977534689181728),(999,120409073827982),(1000,12550611086),(1001,9150679563927685914836),(1002,136353267449953),(1003,123157516910655),(1004,113811198787734),(1005,1094504467595583658),(1006,120409141239968),(1007,3652689537967054733318),(1008,3416411),(1009,1094503917571162290),(1010,127008023109774),(1011,1085494517078286505),(1012,423372453860212768),(1013,423372453054775325),(1014,95667981099054),(1015,128653330300989),(1016,8634085096041432768608),(1017,684626310412345368),(1018,102816686727318),(1019,102816619372607),(1020,129206173802669),(1021,10738581531),(1022,7933045809333962743950),(1023,120410080493651),(1024,136353267908703),(1025,118208037339289),(1026,842269349196808334),(1027,255044362147287244147764895758),(1028,120410080772283),(1029,10738704534),(1030,102816753819802),(1031,1044962121573064870),(1032,1040455773099507878),(1033,2028404386284037923462673126735878),(1034,977399330532155534),(1035,837748151007264784),(1036,91277847263391892178780174),(1037,12282282144),(1038,136349642858551),(1039,11843088949288446083110),(1040,1117021362932006955),(1041,1711427238203187229),(1042,1094503917571063974),(1043,120960977617083),(1044,69823878784448976383066262),(1045,13208332681418425950255),(1046,129207314800782),(1047,1094503917638443174),(1048,131955220938849),(1049,702640714291093532),(1050,1058448728581857422),(1051,8375664084311025746090),(1052,113813010784411),(1053,13651108582383788974135),(1054,14698602656),(1055,14161281178),(1056,34154183771167204275593238),(1057,127008760971335),(1058,96218677321870),(1059,1540348726613663766),(1060,127007486189710),(1061,13355960682153647882282),(1062,1080949682140356636),(1063,1080987068354658362),(1064,119857237205085),(1065,123155704971322),(1066,8264825944947636494359),(1067,16644268122),(1068,1058466323049865370),(1069,1711429987989159996),(1070,131951059410991),(1071,136353804828767),(1072,3449191),(1074,1035930730914758806),(1075,1026944424931451080),(1076,103366643867802),(1077,13893189807),(1078,123705327009934),(1079,118209245290641),(1080,1013430877136027863),(1081,136351858401432),(1082,1914089222441615402),(1083,8560329705972183711912),(1084,1053962173465329862),(1085,1035928531555958934),(1086,1080966174814773306),(1087,126456119541920),(1088,436899197540089888),(1089,136354073264223),(1090,8966153550553756844182),(1091,1094477526070542490),(1092,14698602529),(1094,2028466291749516060052333485178886),(1095,123705394077838),(1096,119311374598343),(1097,1094495120471548054),(1098,1094498968963555482),(1099,15101026457),(1100,129207314800838),(1101,11678212159),(1102,120410617782426),(1103,1080993118353195051),(1104,133056142303399),(1105,3579091739248066805792),(1106,29319845736440270149648410),(1107,15101018170),(1108,436899197137535038),(1109,1842027227269890082),(1110,1053963273782280396),(1111,1441185969377378333),(1112,120409141239986),(1113,8560329705974331457736),(1114,8670992143371883397274),(1115,436900844592824345),(1116,133605160050871),(1117,14429716637),(1118,1040449725517127830),(1119,1094501167718318230),(1120,601692659760069931654302892058),(1121,96217536315537),(1122,104575551798932480008347677),(1123,1117015867252736089),(1124,1099011914909311159),(1125,15052993577442286829634),(1126,14698602638),(1127,120407261945998),(1128,113812004118673),(1129,1085494518957400233),(1130,123314123386402266375880770),(1131,145657470096019569166547312004427082432546),(1132,27918057534),(1133,3579091737047298474013),(1134,7895990143215137570841),(1135,1053965465691201632),(1136,522476936711864382),(1137,226507180834876),(1138,9150688574425945243852),(1139,85771570913305),(1140,12349530290),(1141,2150183023526277184971203076702218),(1142,10335993889),(1143,113260167282749),(1144,16308961463),(1145,10335928353),(1146,16309223639),(1147,123705394143382),(1148,15975159621249294188566),(1149,133606166683855),(1150,15100985398),(1151,1950092727538876448),(1152,15100919854),(1153,423372453860278304),(1154,118209849516210),(1155,103375480398456633684475911),(1156,14315123789751940145186),(1157,108202661326189092844003375),(1158,62568626423976765698785326),(1159,14161477815),(1160,423370803787333661),(1161,423371354281426970),(1162,940939013525358918276846411805),(1163,16376553698),(1164,1080993118353596618),(1165,8966198612941531087050),(1166,8855495625552529318092),(1167,1121523314097201318),(1168,1117021365079384159),(1169,788225053955334286),(1170,100615851294873),(1171,2028466291749516073564784185065478),(1172,1058459725644292241),(1173,118761685926041),(1174,11806353090426855424025),(1175,102816485294234),(1176,51681006321696),(1177,1094504467595583690),(1178,120960977207450),(1179,1085496717980950733),(1180,9150666051479267508390),(1181,136355885252797),(1182,133603213525146),(1183,1855517135095595040),(1184,819754099772031039),(1185,12349530272),(1186,12349530267),(1187,1094498968695120082),(1188,120406858768467),(1189,8670987648019868508330),(1191,842269349196734606),(1192,131956429406352),(1193,1058449279075868826),(1194,14765744330),(1195,1441185969578901536),(1196,175925820260384),(1197,6899884020519520125071),(1198,289712427748052568062283882530),(1199,102816619479190),(1200,134706416558269),(1201,1860048775692435530),(1202,123706803404945),(1203,10738647067),(1204,133605831172283),(1205,1094478076094898330),(1206,1121529911972421813),(1207,927825095786635288),(1208,129206509478086),(1209,1085463729074946190),(1210,113809990828177),(1211,1080993118353580234),(1212,10336018574),(1213,12013797530),(1214,113810192154769),(1215,136351656902713),(1216,14698094734),(1217,1035927981598785678),(1218,1044962122311000233),(1219,123705595478158),(1220,123707608768654),(1221,13893157039),(1222,8670987648019868377263),(1223,128108541165735),(1224,1121529913046163637),(1225,8523422699330979070151),(1226,96218677100583),(1227,100066027626524),(1228,119858981978175),(1229,1094498968963571890),(1230,103915862720668),(1231,103915862761628),(1232,1491007),(1233,8966144560948835467414),(1235,103366643630222),(1236,1040432681274695830),(1237,12282183822),(1238,113811735830682),(1239,1058470170803527855),(1241,990912328639144093),(1242,95667712679960),(1243,614090803558139179633424580776),(1244,5030631863957386563715866889134251),(1245,824254950418817166),(1246,8892398125847945208020),(1247,1040455772025569327),(1248,7896134288640320413774),(1249,8634085116382599127127),(1250,1094503367748239538),(1251,128104850071694),(1252,70730646931632093517963406),(1253,12550865079),(1254,4169387533112218869792),(1255,1008921775722152029),(1256,1085496714558021774),(1257,73450914556265487358607560),(1258,927827294809759772),(1259,12282232989),(1260,16308953254),(1261,118210050842687),(1262,136353267449969),(1263,1008885488952139792),(1264,113812742463633),(1265,100616052621465),(1266,8707921672960638042284),(1267,1080993118353195178),(1268,136351522848936),(1269,113811803005103),(1270,1286297),(1271,1058442681200779430),(1272,124806650757288),(1273,136349105922095),(1274,129205234262191),(1275,990912328102273181),(1276,132502896590993),(1277,120410617364555),(1278,69823878640316744065187990),(1279,1040449723772100783),(1280,11437499272096421175318),(1281,1121521114201645228),(1282,1974367),(1283,13892968523),(1284,8486430115490425069607),(1285,102266259095598),(1286,8265123242997524987979),(1287,96723215802783329142824992),(1288,1117019163639275559),(1289,28454928443),(1290,123156980039743),(1291,11806425148020893278240),(1292,981863890114289680),(1293,134156727550135),(1294,1099011913835569335),(1295,15053052125886978695234),(1296,131951865233469),(1297,1414189110826254383),(1298,14942313113000029519938),(1299,806196014372839450),(1300,6491118844266153455190125421264910),(1301,96722920708921345050009632),(1302,247617327739620402908436430882),(1303,15052993577442286886978),(1304,35365286554300854601007156),(1305,103366643679386),(1306,4243174508307478405146),(1307,1080993118353318063),(1308,1630397080600928330),(1309,1080966171660509242),(1310,1612413468081176614),(1311,114856808354500720858873916),(1312,1080977172749623354),(1313,927827291655487521),(1314,111829881506892948957519927),(1315,3579091722753446117405),(1316,11437661403332273954854),(1317,122407096840672632358789126),(1318,1117021362930966571),(1319,8855491099955487432747),(1320,65893172220737666826027040),(1321,1080947480969617441),(1322,1080962878159519856),(1323,8855473044873370263623),(1324,810742502202146832),(1325,136349911621725),(1326,927827291655610446),(1327,8486186877131357364311),(1328,125903745982561),(1329,1053955570086527073),(1330,4280153590688689913918),(1331,810742502202245148),(1332,8855401009271242760281),(1333,1414224295265525810),(1334,118210050850999),(1335,8412557569709665771688),(1336,133605092688055),(1337,11142342361366476963878),(1338,837753100084658209),(1339,100615851294865),(1340,12550611089),(1341,116010759012502),(1342,16644964449),(1344,1080952430986657816),(1345,118210050842790),(1346,1058448729051619482),(1348,1085468127255675049),(1349,16309305499),(1350,83572548182049),(1351,12282183713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564807,get4 s2564807 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564807 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c21ecc7f30c29 0x2e21fdc60f0192 0x32440347b3902a 0x18d4309872d0d16) (w 0x20743d980230066 0x1654174839306de 0x13c44008389081a 0x248400083910b36)) (q (w 0x1b405742e98e4a 0x443582df015f 0x2be057800086df 0x8c019873b0ec9) (w 0xdbc05782df060e 0x13405a80d5017a 0x13c42b7806d06ea 0xdbe39280af8002))) (q (q (w 0x18d430980030e59 0x1ee435e866f0da2 0xcc15380011202 0xec43d9886b0606) (w 0xdbc1c985eb07f2 0xe442cd880105d2 0x21c2001c7250002 0xba6000800310ce)) (q (w 0x219c17485a50485 0x200400080030e4a 0x90e41c83b48007 0xd6a174c3430ef5) (w 0x2004000886707a2 0x1c94001801b018a 0xac405788788007 0xa6c000801b071e)))) (q (q (q (w 0x220c0628003053e 0x2bc1fb80aa815f 0x20f40008003071e 0x31642f80ab815e) (w 0x2bc00083f705d1 0xacc4c5843486b7 0xdbe06280030722 0x13a41ff89630ab5)) (q (w 0x195439687330e6e 0xd6c206836f0e72 0xfdc12182d105c6 0x35406280af09e2) (w 0x1de405742438002 0x9a42a0435b8486 0x13c432a87330e6e 0xd0c1d983bb07a6))) (q (q (w 0xc0c1fe82d1012a 0x4159836f1132 0xdbe05780c50006 0x2bc001829d0fa5) (w 0xb8c29e400386de 0x31405780010006 0xdc175868a8007 0x1af404b80b70046)) (q (w 0x195402d825b017e 0x1bdc35287390e6e 0x90c05580c50722 0x41e98003140a) (w 0x24d2001c277015e 0x90c0578003012a 0x600084ef06b6 0x18f2001c8e707b1))))) (q (q (q (q (w 0x1812055c61d017e 0x9c44ab40af819e 0x90e27686bc818b 0x191212dc07d07d1) (w 0x18ba13bc625017e 0xc5c52942eb819a 0xdbe18b86ae86b7 0x41388a271181)) (q (w 0xe3e00089308713 0x2a3431380c90c0d 0x40c29b81808723 0x68c30643d18002) (w 0x97c03f838887b3 0xfde46f87108713 0x1c3a1fcc0310ff5 0x6b40c542eb85d6))) (q (q (w 0x14f6063864489d3 0x19422a0c1970509 0x228c5218317018e 0x25fc14545958002) (w 0x44bf89028b4b 0x1d9613a8a168bd7 0x40c2fd479b8f36 0x70c53747b38c16)) (q (w 0x14de00085368387 0x9223e9c7d50e29 0x17a20e1c24b0386 0x22440147f3839a) (w 0x93609b824c8ff7 0x2006354836f0d71 0x179a401c10f123d 0x1a4431080cd0f32)))) (q (q (q (w 0x1e6600086d70dc2 0x149a3cdc79b10b5 0x28ea403c28704a2 0x40c350481589da) (w 0x31c32748398e52 0x218e52186d690bf 0x219e32880c70e21 0xd922f2c0010bc9)) (q (w 0x41fa43658002 0xea600083a887eb 0xe921d3c001074d 0x41b443a58002) (w 0xdae000836a86d3 0xeaa1b3c00106cd 0x417f43ab8002 0x1fae00087ea85ff))) (q (q (w 0x228a287c0010a1d 0x43e648718002 0x159600085648f9b 0x13aa3a9c0010ea5) (w 0x43d244eb8002 0x220e00088d88f4b 0x17b23a7c0010e9d 0x411f45ed8002)) (q (w 0x222e0008914847f 0x32a3a8c0010ea1 0x438040cb8002 0x9e600082788e03) (w 0x1d6a451c0011189 0x4255475b8002 0x22de00088b68957 0x2382460c0011221)))))) (q (q (q (q (q (w 0x450548c58002 0x177e00085de91b3 0x284a342c0010d09 0x424a48df8002) (w 0x11660008458892b 0x1bd2301c0010c05 0x43f446f58002 0x1bb600086ec8fd3)) (q (w 0x1ef223ac00108e9 0x448947bd8002 0x239e0008a4691c3 0x28d2480c0011399) (w 0x453249038002 0x1bfe00086fe9223 0x30246dc00111b5 0x442340c18002))) (q (q (w 0x1cfe000873e908f 0x1e23cfc0010f3d 0x16343a740018002 0x244e277871280f3) (w 0x3e248ac58506d1 0x32a48fc9170992 0x1fc34249218316 0x228e28588a28d0b)) (q (w 0x15b2498c98f030d 0x233a49ac383070a 0x3a4065494d81a6 0x255e3b282870422) (w 0x82c1ba81e506a9 0xd561dd885a83cb 0x258e2b0859707e9 0x1282046c1c70119)))) (q (q (q (w 0x47c0bd446788ce 0x5ee2768738823f 0x263e04480d30169 0x12092c1250885) (w 0x14e45144005823e 0x79426d411f8ac6 0xb24227820c83cb 0xe64113837703ca)) (q (w 0x84c129828483cb 0x4e409f850101d6 0x5fc0be80fd0202 0x83613985630a72) (w 0x2f4063880b0ca5 0xa16066863300be 0x2e2050c0a11045 0x13bc39c42c9808a))) (q (q (w 0xa14227c7130887 0x202e3a9855a850b 0x1a4a4d2c7c11105 0x9d448046938ea6) (w 0x26c60a0823e9203 0x168a3b2c2690ec9 0xefc1d245a381aa 0x26402482e6939b)) (q (w 0x282e0c28308940b 0x2321aac25106a9 0xf4c137408d84da 0x21a40b484569427) (w 0x8941054457812e 0x289e089843a942f 0x198208bc2d5022d 0x1792245c46f0916))))) (q (q (q (q (w 0xcbc1d54661865e 0x27464e880f89453 0x28d6115822901f1 0x28ee0c787c30e75) (w 0x1a92521c1b70d71 0x13d2523c63500b6 0x66c2824a658026 0x24fe3a9893e94df)) (q (w 0xdaa53fc32f074d 0x16f43234a87865e 0x1d340654a8d8d5e 0x2a462e487a48e9b) (w 0xe22403c151100d 0x53449143898786 0x2a4e2c2836a9247 0x13aa1a7c34f1105))) (q (q (w 0x21d42f648ff91fe 0x2a561df83f490eb 0x238a54bc5b90bd9 0x61a471c47b0ea6) (w 0xb744c94a998232 0x226216ec3070612 0xb5443a49938566 0x9b413580f890eb)) (q (w 0x2a764d284e69537 0x5fc0c08199013d 0x120423f85d4813f 0x139427388710982) (w 0x15b20ccc7530bba 0xb1a23fc37d06fe 0x95c3f442c78626 0x24543a743138186)))) (q (q (q (w 0x2a722b6c2ab0983 0x22341b245d584b2 0x1014082842a922b 0x2a761ff8728820b) (w 0x6f452a81e70415 0x6620dec10d0e3e 0xc9c2618711139e 0x1cdc25884ad09de)) (q (w 0x48c108820b0362 0x17242b18427050e 0x1e9427587eb10c2 0x19ac366872f07fe) (w 0x94439480fb0e3a 0x183a091c7350ca2 0x194443380c312ca 0xf0c19781168333))) (q (q (w 0x115c37087030556 0x2ec3ec86f30046 0x1cbc0cc812313b6 0x221c39a840b08de) (w 0x5a413686510126 0x44c39481bd02e6 0x91c0258869022f 0x1cda08bc1170296)) (q (w 0x45c52a87f50442 0x45e035895f021a 0xd94091c5850e9d 0x6f654b84628333) (w 0x3e41ff81d10e19 0xff40aa80a70e26 0x117c25f83bb139e 0x5a409b88e310b6))))))) (q (q (q (q (q (q (w 0x92412785e904a2 0x12402280470e16 0x1f042f685b90e22 0x13b41fb870f1106) (w 0x85c02f8626814f 0x5543898a01048f 0x15c12c88e3097e 0x1f5c27585490e22)) (q (w 0x109e276870f03e2 0x85c30380dd0c4d 0x216c14381a3139e 0x29c12880bd0512) (w 0x1c3c21386af0492 0x1c440248045008e 0x1f04275856309da 0x29e0f887d71106))) (q (q (w 0x5f405e8023016d 0x13ac0cb89010a72 0x94409b87490196 0x11c124824f03b2) (w 0x3762768711008a 0x65c30381470195 0xa1c3c280bd0346 0x13b43888045048e)) (q (w 0x9c4275856304b2 0x1a5a06ec0dd0d5e 0x37606e824780d6 0x1c5406e80a7048d) (w 0x37647c84ea814f 0x91e54682570b1d 0x131211fc1b7047d 0x9642ea84e3069a)))) (q (q (q (w 0xb9a213c7530bba 0x1d9a22bc0990be2 0x163e0a88189024e 0x24823a4c05b1081) (w 0x3e23ebc18f032e 0x1fc438647f5834e 0x21c44a483668fe3 0x2a1a47cc7a50f76)) (q (w 0x53c23949218556 0x285413a88dc950f 0x9d43a748dd936a 0x2a365348710936b) (w 0x216a0f4c0cd03d1 0x5442374a97934a 0x2a3418b89c0953f 0x126c16281249543))) (q (q (w 0x4a440680f8824b 0xe0402d83689547 0xdc164879286d3 0x2a9603586708593) (w 0x1a2a553c11112bd 0x93c0b480f9142e 0x2a9443481c703c6 0x19c434082710ce6)) (q (w 0x19c613a82731136 0x9c403583e5114d 0x19ce33889a1006e 0x1f6244dc06b1341) (w 0x6e44f54aa5810e 0xdc05c8aa501be 0x19cc33889a11136 0x16c417986aa8ce7))))) (q (q (q (q (w 0x214c31e86ad0096 0x1f413883e5012a 0x1f6405c80bd05a2 0x230c4b2886b006e) (w 0x1ac01b80b901a6 0xbce4d086710ce6 0xbcc13880930d51 0x256c33845b18176)) (q (w 0x83c17982710d52 0x1aa42d88093038e 0x1ac4d0827105e6 0xadc2ba42f39342) (w 0x286c551820e8aeb 0x221c0b481c902aa 0x16c650e804d12d6 0x16c2338c5a90bd9))) (q (q (w 0x23a436d86e509aa 0x27c43e546738392 0x221c0b48aa30d57 0x79e0f381290392) (w 0x79a36dc7e310f1 0x724107820b0126 0x133415086da8f97 0x264442843309aa)) (q (w 0x27c43e5896b0eae 0x10642d881eb0966 0x724107820b0252 0x1ac0e4820b0f6a) (w 0x79c4b540998ce6 0x7260e4820b041e 0x2d20f3c1c70411 0x1aac07c420981ae)))) (q (q (q (w 0x13360cb8a4e8967 0x29da0dfc21f037d 0x9ec3b4421f810e 0x16c618c82f289ab) (w 0x16f217ac2f905e9 0x9d453942f984e2 0x19ce13888e68b7b 0xc4a296c0e30a59)) (q (w 0x9c42ea431384e2 0x1aae01b89c88bab 0x283a298c2750a61 0x9d451546db84ea) (w 0x1ee138807a8ed3 0x14aa08fc275023d 0x9ec1e8452b84fa 0x1a603481e487a3))) (q (q (w 0x123a0f2c1510915 0x97417b417382e6 0xbde014860e84bb 0x1abc37c83890c8d) (w 0x122e0ca86068713 0x175a247ca750d5d 0x73425e47cb8922 0xfdc43a48798682)) (q (w 0x221637c86d70e1e 0x221e12c82690c79 0x1fd244dc3bf0da9 0x73409a47f58356) (w 0x239e1558364826b 0x1efa4adc02307a1 0xff420584b10362 0x295c370496b8946)))))) (q (q (q (q (q (w 0xd6e1ad83f49393 0xd9c34e805b0c59 0x30c30348e791ce 0x233a507c4fb0c8e) (w 0x1cec3f44a1b81a2 0x28ae51783f4943b 0x8e400b815b0a59 0x844482415b8476)) (q (w 0x58616181608a5b 0x72c1a085751389 0x24160e681d88aeb 0x23824e2c07907d1) (w 0x85c3124a2f8282 0x1cbc375872894af 0x29ce37987350e06 0x29de03f825711c1))) (q (q (w 0x2a9638a80cf0c25 0x3ec39c82ab0eb5 0x14b410388f10dee 0x13f2296c06b0422) (w 0x84c10a89090da6 0x4fc01583d08da7 0x1bde2038a8a87a3 0x24b2199c333128d)) (q (w 0x1e124a3c635103a 0x180c23a855b03e6 0x2aa612c81410ea6 0x2aae30a80c70c4d) (w 0x1ad2556c0bf0c8d 0x260a557c6b707fe 0x17c4614ab1806e 0x2ad6278885c9567)))) (q (q (q (w 0x238206ec0fb01b9 0x1f32165c5df0596 0x21c41f47cd818e 0x2ade54884b0907f) (w 0x1fc422e4ab98362 0x191255dc7110e1e 0x24fa3f5ca290fd6 0xb7c1574abd8e76)) (q (w 0x1abc37a8710957f 0x2b0e553840a9583 0x2b16024804510b1 0x136653884d91171) (w 0x94444387570195 0x202c3abc2870ed2 0x71c04987909017 0x33440582710c7a))) (q (q (w 0x884112861514ce 0x202e2768211044e 0x9c44cb89cb0c79 0xe3c24b85d494e3) (w 0x18f42768651158f 0x13bc4e78a8f1396 0x2ea564c945121e 0x153411e807d1492)) (q (w 0x85c143855b0a7e 0x4dc3b880d70c2a 0xc40c5818901f6 0x65c0d180cb0bea) (w 0x29c42768651031e 0xe3c12c8ac90c76 0x65c10684ea8a9b 0x1dc401180310196))))) (q (q (q (q (w 0x19242a680bd141e 0x1944277863f0c6e 0x2b2431d8a7109da 0x3343e48aaa8a9b) (w 0x273c4b14637817a 0x190c0248963850e 0x28cc3dc80b504a2 0x13bc32386370126)) (q (w 0x1241288962939f 0xcc0b549638e82 0x258c524c0bb02d7 0x24c27686510c86) (w 0x273c06f86470c6e 0x2b2431d8615042e 0x29224b1c4ef14e2 0x273c06f896300da))) (q (q (w 0x13b43288615042e 0x24c564863b14e2 0x21324b1c4ef0c8e 0x13bc323896314f2) (w 0x15362a6863d09da 0x258e0ec899d12a5 0x13bc323880b132d 0x21ac320480b8a9a)) (q (w 0x19442778647062e 0x37c4e7499789da 0x8ac09487890062 0x844277864b14ce) (w 0x193a115c80b0a9a 0x94413787f910b6 0x8c0be81370a4e 0x15743a587c1060e)))) (q (q (q (w 0xc5c3b586410ab6 0x153410884ef0c8e 0x202c4cb80cb032e 0x191c31b84ed0ca2) (w 0x203c321478989de 0x13541fa80fb0c9a 0x19043a585970b7a 0x179c18b855b0ac2)) (q (w 0x4dc31d8615019a 0x1e243ca82210452 0x191c4cb80cb032e 0x135c276865109de) (w 0x32a114c80b0a9a 0x4dc011803502fa 0x213424b8473060e 0xc5c32784790c82))) (q (q (w 0x1d2c3e0885b09ce 0x191c143855b0aba 0x844276865109de 0x8a4443880b0a9a) (w 0x65c16587aa89af 0xc405a80cb00fa 0x18ec3b8805f0046 0x3345078aab044e)) (q (w 0x221c31e84d7017a 0x18fc324880b0452 0x13b432884ef0c8e 0x2142114c54d0422) (w 0xeec277864712aa 0x1e43c342298452 0xcc41940798c8a 0x18ea165c3170c82)))))))) (q (q (q (q (q (q (q (w 0x2ec02b81c703fa 0x25c3c881b10596 0x14fc3ce87870c8a 0x194427786470ab6) (w 0xb442a6821109da 0x8ac06542cb8452 0x13b416587690eae 0x1e2115c54d0422)) (q (w 0x191c115880d012e 0x8a4168854d09de 0x13bc31b864680f3 0x8ae0cb893e8453) (w 0x32c3ec803113a9 0x191c02380bb0456 0x844276865109de 0x1e403e880d0f22))) (q (q (w 0x1e62a6880b0452 0x221c2a6821111fd 0x1e603c863d04e2 0x2f4507816b0ee1) (w 0x1944277864700f2 0x237a03cc65509da 0x20343c8416b8b52 0xb2e05e893e8453)) (q (w 0x1f9226bc11f09d5 0x1f4476454d8066 0x190626984b48c6f 0x1f92321c4ef12a1) (w 0x297c3864645806e 0x1d2e08988108c93 0x1d5e08989d90819 0x5440c3816f106d)))) (q (q (q (w 0x1d5c20386bb073e 0x5be4d082710226 0x1a2420380930fe5 0x5be13a816f0efe) (w 0x9d43bf845b0d11 0xbcc17d88108eaf 0x27fa3c4c1130ee3 0x44c408803b8076)) (q (w 0x26840b787570f2b 0x1e520b7c2f305f6 0x8a23abc2f305f6 0x1dc4114c2030126) (w 0x1dfc4e587570efe 0x1d5c3bf89db0eae 0x8a6114877e8ee3 0x1a2c23c8a871405))) (q (q (w 0x17741d284e705a2 0x12c42e585c50b1a 0x272c114820f0362 0x18e41e187ed07fa) (w 0x276c33c832f081a 0x9d425187710efe 0x61a114c06b02de 0xa340c786bd0882)) (q (w 0xcbc4b585cd0ac6 0x9c4443801b0156 0x103403581b90422 0xe7c035895f0946) (w 0x1dc411481130076 0x5be139859b02de 0x1144114c40d0ead 0xa360898089150a))))) (q (q (q (q (w 0x8a608989d90451 0xdaa220c4070f11 0xb5c04182ad00b2 0x16142c683a5074e) (w 0xcbc035896b0b96 0x187422086bb0eae 0x6c114839f0372 0xec146865b0d4e)) (q (w 0x26c17982710226 0x16416b80828077 0xcbc2c0879f114a 0x35450a88dd00b3) (w 0x72405a8689017a 0x19d404d82f304e2 0x22449286190cae 0x1ac13a86790efe))) (q (q (w 0x5bc01d877f13b6 0x2242d3403b9342 0x20e13a877f0cfa 0xa3435780d51035) (w 0xec1df80830226 0xee138816f1342 0x275a041c0871355 0x16c4357816f81aa)) (q (w 0x9c404180310bfa 0x23407c40838eee 0x231c50b8221030a 0x15dc0e389cb12be) (w 0x1c3c37487130e16 0xe0402c408d8046 0x17cc2fb85ff00b3 0xbcc13885b10c22)))) (q (q (q (w 0x276c04d801b077e 0x2d405e898f124a 0x23404180890392 0x2d420580d5131a) (w 0xbcc17d81c90176 0x24941d0803b13b6 0x23603580830112 0x257c0cec19d049d)) (q (w 0x72439541b9838e 0x1ac1df80cd00b2 0x1bbc17982710e1a 0x5bc01d86670d92) (w 0x276c04689250c5a 0x26c04180891342 0x36c0a340598076 0x23606c89e28107))) (q (q (w 0x203410381850175 0x24c0e3824f0f22 0x9cc2cd806b00b2 0x72606d84ae80b3) (w 0x13b4103c2710d79 0x9c440a82f28453 0x9c402c86bd00b2 0x13bc02c8206851b)) (q (w 0x9c402c828d0d5e 0x9d4432874c80b3 0x1ac3a642078efe 0xec103805904ea) (w 0x271436b403b80b2 0x174c21340598e1e 0x1c042f084a5040f 0x16e423d807308be)))))) (q (q (q (q (q (w 0x238c275850d11be 0x81a146c27104b2 0x126a103c2710bc2 0x1c0414684a51462) (w 0x16e4284807308be 0xd34275850d11be 0xbb4138825911c6 0x235a1cfc47b0baa)) (q (w 0x854176839f058a 0x237c28487850936 0x238c1a684eb0ac6 0x11ec2ea827104b2) (w 0xb1c3e186e4858b 0xa342f080cb026e 0x19bc162818f032e 0x238c1a687230da2))) (q (q (w 0x11ec2ea827104b2 0x18da146c6bd0e66 0x3140fe85df00ae 0x158c14682130366) (w 0x96413884eb0a92 0xc40c4428d8d7a 0x1d6c155801a858f 0x23c402787390266)) (q (w 0x1ac47f82110a5a 0x62407d81130e5a 0x1ccc13882c7030e 0x1f0c37286bd046a) (w 0x4ce4108137031e 0x25fc18c88f70e29 0x3ec0fd820100ae 0x1f0c372807d030e)))) (q (q (q (w 0x13ac2a486a5031e 0x1c52176c6bd04e2 0x4dc163439f8632 0x9c405e87e8858f) (w 0x184c163818f028e 0x208435e823500fa 0x32402f8634858f 0xe9e13887e911da)) (q (w 0xe9c1768a8f0265 0x1f44108137058e 0x4ce35e8235046e 0x6e211ac4f10e6d) (w 0xec38282e70092 0x9cc35182f305f6 0x1aec13a868903b2 0x9c435d809304e2))) (q (q (w 0x9c40e386ba8373 0x9cc35141b98372 0xb1e27581b98372 0xbb604880d31465) (w 0x3ec23a8137061d 0x1a24128819703ce 0x1bd435d41e78372 0x22dc10886a303ce)) (q (w 0x1cd40cb822b1202 0x33434481b902f6 0xef446a41e78c66 0xc3e186893510e2) (w 0x86e0c9821b127d 0x244a163c563058d 0x4220f3c73903ce 0x1de21d3c1e701ae))))) (q (q (q (q (w 0x109e0f383bd81ae 0x194c04480d10f8d 0x79c12c82690d76 0xb1e16382888883) (w 0x114614281b90882 0x1a241d38611032a 0x18440ca82c6874f 0xa1434481b9084e)) (q (w 0x146c0b042c78882 0xf343a788db11fe 0x35c3e486bb00fe 0x1c1422881950c22) (w 0x11041d38653058e 0x6e439086cf0cda 0x110c14287130d12 0x85c49f41e783ce))) (q (q (w 0xe9e10b88fe858f 0x1efa213c2270415 0x76c47f444183c2 0x110e2f088ab11c6) (w 0x6e440380c50d75 0x1cc2228c28503ce 0xc74232847b13ea 0x79c39086cf0e6a)) (q (w 0x1aec3f482510bba 0x6e43a9855b12b2 0x13b41f782c3050a 0x28e439843ef8e72) (w 0x24416889530496 0x1c141dd84df13ee 0x1aec1f7888110e2 0x79c13489590ca6)))) (q (q (q (w 0x17b42dc87530ab6 0xa140dc87e904a2 0x1b8c4f08610850b 0xfbe0f38317064a) (w 0x1a8c10982070d75 0x1cc40898451146e 0x4dc21484610e56 0x62416880fb1142)) (q (w 0xa9c01a83070316 0x12641f786e30c22 0x1cd418b8325092e 0x19b4142818f02f6) (w 0x1e9443081e70e42 0x17b42dc87530ab6 0x16243c340358372 0x49c21c417b92b2))) (q (q (w 0xd422741278262 0x1d4c2df8444806b 0x79e42e877c8373 0x4dc1da83550495) (w 0x11ec22e845f05a2 0xd562778634850b 0xd21f7c8b90069 0x7a43184429904a)) (q (w 0x10e61f9856c83d3 0x249a222c6d30aa5 0xb417f82d5020a 0xc4418687c50a46) (w 0xcbc13a85ed0b52 0x10e2082c2ab0652 0x2e4247805704e2 0x2aac0a380310112))))))) (q (q (q (q (q (q (w 0x10e605e83910c4e 0x18644da857b0209 0x18a430f86170872 0x22ec31141058c4e) (w 0x41605e8aab020a 0x10e605e88bb1555 0x204106828111c1 0x1f8a015c02b027e)) (q (w 0x29d404487f3039a 0x187c30b81750056 0x21c0a3402b8c52 0xc34446802b0c32) (w 0x18a430b82a9055a 0xcbc01a8327017a 0xfc400983a88057 0x2452009c2d705fe))) (q (q (w 0xc4418683f3120e 0x11e425f88c4889f 0xe8c3178933096a 0x4c22782d105aa) (w 0x15ec2c2858d0056 0x186c4d084eb0e9e 0x189c55586290c2e 0x41431683270722)) (q (w 0x10e4311832f006a 0x16141f983668027 0x2d431180570e9e 0x2f44eb89a11176) (w 0x2aac4eb8013010e 0x25d2009c0bd0c4e 0x4c310802b810e 0x25d2009c3911556)))) (q (q (q (w 0x2aac00986250116 0x5dc11c40138722 0x7a2082c1b70aa6 0x4c313863509da) (w 0x7a64cd80348027 0xe8e318805b0d41 0x1c1a1f9c8550d2d 0xd221cc36b065e)) (q (w 0x204c11c444f897a 0xff4254844e88a3 0x11c3ec4499864e 0x12be01880ba8953) (w 0xc6c39b84f1073d 0xc430980370dca 0x12f649e8034873f 0x19fa26fc8bf0069))) (q (q (w 0x2a2c25b87b11276 0x17742534509839a 0x129e3a985df0bca 0x4a296c8ef147d) (w 0x9ac4f8456d80b6 0x16ec26584b48aef 0x6dc109815a896b 0x69c4f744cb8242)) (q (w 0xbde17b86e08b03 0xd22c4c7db0069 0x71401a433d867a 0x13262648034838b) (w 0xd225bc4b70069 0x12ec01a44b98972 0x101e20380348977 0xd2095c4a30255))))) (q (q (q (q (w 0x128c20641cd839a 0xcde19b8034881b 0xd219dc33b0069 0xd0401a43438686) (w 0x73e25181ce8683 0xd20e5c1cb0069 0x128c20545a78ee6 0x16c644a80348817)) (q (w 0xd22ddc5bb0069 0x23c401a45c58e8e 0x17863d880348b97 0xd22f9c9330069) (w 0x109401a45f7922e 0x23e0478034884b 0xd2308c91b0069 0x25a401a46199322))) (q (q (w 0x18ce25189608c47 0xd231bc67f0069 0x274c01a43af875e 0x194e46480348c73) (w 0xd232bc96d0069 0x268c01a46679126 0x19e63da80348cdb 0xd20aac1550069)) (q (w 0xd1401a42998532 0x19f65458034868b 0xd233fc6830069 0x23d401a41c38386) (w 0x1a263f980348d07 0x1a2174c2e90069 0x247c01a40698946 0x1a8e3f180348d17)))) (q (q (q (w 0xd235dc82f0069 0x12cc01a40998132 0xe261c480348967 0x29ca263c4c70069) (w 0x15d401a46cf8946 0x1b8e43c80348aeb 0xd209ac1350069 0x23ec01a46e98dee)) (q (w 0x128e2518ac28def 0xd2382c9050069 0x136401a43338666 0x116e22d803489b3) (w 0xd22cec59d0069 0x276401a46418c82 0x142628480348e27 0x1ae201ac4b50069))) (q (q (w 0x13b438844b58ede 0x5d43d786070636 0x9c41f286ae8e43 0xb2c05c472b80d6) (w 0x2514108872b00d6 0x191a165c06b0176 0x21c09b8211048e 0x1f4049894510a6)) (q (w 0x2e405d8189017a 0x1cac03582cb031e 0x91c0188720848f 0xcc0438a0e848f) (w 0xb2e05e80b9016a 0x1abc04d888b0711 0x220c3e087e10f42 0x266204dc6f90076)))))) (q (q (q (q (q (w 0xec37c43898076 0x1cae01d86948e43 0x190a398ca0d1575 0x254239ac39f09da) (w 0x1f6439a473989da 0x24c03680bb0062 0x97c22c823c8e6b 0x166222cc07f0786)) (q (w 0x2fc03c45999146 0x1d5e05e88ba8e8f 0x8762f683ff0439 0x19ea029c0530151) (w 0x1ab233dc0cb0076 0xd3a3b8c2710076 0x14340da86e703ba 0x153c32a41b589d6))) (q (q (w 0xc840a241dd8e2a 0x153e0db8564828b 0x1b9e31886a1042e 0x19823b9c1b71361) (w 0x48c33b477780fe 0x6a4018818a8247 0x75434b41a9821e 0x101c51b41d591fa)) (q (w 0x6e60dc869e8cef 0x12b2099c1330471 0x31c357477f83e6 0x52c54c47898c7a) (w 0x1fc383479581da 0x240fd479d8caa 0x334556400983fa 0x40409d479f8026)))) (q (q (q (w 0x1c34063864c8277 0x184c06186548c9b 0x19f4023866c8f57 0xd3425541e983d2) (w 0x271c07c432b8656 0x4dc4ca81fa8cfb 0x141c2bf823f04fe 0x6dc44187a10f4a)) (q (w 0x26e04d86468f5f 0x22ca323c7211109 0x1caa14fc29f0836 0x2a84438472184f6) (w 0x16c09187068e57 0x1ed63b3840c8f63 0x1b5a14fc419053d 0x85c39f47bf9382))) (q (q (w 0xe4431386970c0e 0x170439588848fb7 0x1f8e3ae87148e57 0x24c2938185134d) (w 0xf9c52b81b88fcb 0x288445885c1127e 0x21ac16887e904a2 0xbcc0d780db12ea)) (q (w 0x127c05e818f05f6 0xb240e080bb00ae 0x4c415380930fa2 0x10ec21e841b0cfa) (w 0x103401b818b086e 0xa1c12888b0835f 0x14fc2c2855b0872 0x2f44bf81ff0a8e))))) (q (q (q (q (w 0x2dc0e087d100ae 0x1a9404989e90176 0x6e617d82f3006e 0x7bc26d837b0981) (w 0x29521f3c791101a 0x9ac54d86090346 0x9443f483e701a6 0x43c27687e5017a)) (q (w 0x2a4c3a743e78126 0x15c02383e6893f 0xdc04982c90176 0x10c415382fb05e6) (w 0x43c07d82a70372 0x24ba0d7c98b035e 0x12744f881b98126 0x6bc0a888350b1e))) (q (q (w 0x6be211801b006e 0x5441f3c40d1021 0xa7409584da8847 0x35444882b909e6) (w 0x1fd405a8131024e 0x24bc4b1804713e2 0x1034049883703b2 0x61c0d7829f1022)) (q (w 0x3e2093c1af0846 0x61414f81318372 0x49e0d78127021e 0x23fc0dcc7d112fd) (w 0x2dc17380bd0712 0x6241f282410092 0x1a4a120c251106a 0x944120818f0372)))) (q (q (q (w 0x23fa120c1af1342 0x26840dc809311e6 0xe263f287668373 0x1f4446388430981) (w 0xe2420689a10036 0x22c442184388847 0x25fc35285650362 0x10c600d87a50f76)) (q (w 0x10c406c8093016d 0xe2420689a10846 0x23bc16a87068847 0x22405e87330fd6) (w 0x2ec05c807d012e 0x108a218c8830fc2 0x268400d843100ae 0x1f940c5818f0712))) (q (q (w 0x49c0d782410372 0x10340d788108373 0xe2606b89508483 0x35c395442381b2) (w 0x4dc277826b12a2 0x2684049892f0fca 0x2dc17384ed017a 0x9041f280930092)) (q (w 0xa7c20681d101f2 0x163c09841d1835e 0x6e414f81d102a2 0x1d2a098c127035e) (w 0x49c09881130f6a 0x2a9c1164131835e 0x32c03589fd101a 0x19ec04b874d0d02))))))))) (q (q (q (q (q (q (q (q (w 0xf0c53f41318262 0x22b4509886883a3 0xa7e01d86fc8483 0x1c7c2d987c10509) (w 0xfd427685910b26 0x18ac39280cd0702 0x25c45687f70776 0xbec151870b053e)) (q (w 0xffc4ed84ff05e6 0x194c20e8a9f0e36 0x1c5c13886b3083e 0x3d420c841b0f16) (w 0x9021f2c0f701e2 0xbcc17d82a3012e 0x1acc20e8419153e 0x250411683e504e2))) (q (q (w 0xa7c07a80f701e2 0x9062778724845b 0xa7e20f84190bed 0xf9638d8a9f0195) (w 0x24aa20dc05711d9 0xf4c4d943938726 0x10c648e855e883f 0x3dc07a84ed13d1)) (q (w 0x2494315443981e2 0x6dc03e80cd0d36 0x180c51787e90c96 0x32c120870b0ce6) (w 0x22c0a3449d845a 0x31c067864b14b2 0x3d407b80f1017a 0x1c2a260c2410e16)))) (q (q (q (w 0x10e438f82410abe 0x103c2218a1e89ff 0x1c2c11686c70cca 0x10e438f81a10482) (w 0x110c218871a8887 0x2b1c4ac83bf0dfa 0x90438582a30832 0x10c621c871f0d66)) (q (w 0x1bf41df83f9094d 0x96411680311436 0x192c066862b017a 0x10c40678a59018e) (w 0x1c2c35987510ab6 0x3dc07a80f10482 0x3d420c89e481e3 0x65c24e871b083a))) (q (q (w 0x1c7c11680f10196 0xa7c35982590872 0x1fa40ed814481e3 0x1b1c332840f11fe) (w 0x1c2c1e2871f045a 0x238c26084390482 0x107420c8a9f0e36 0x3c421c871f045a)) (q (w 0x90438583bf0dfa 0x3344f6862a81ef 0x8b407b80cb1202 0xf3432584390e3e) (w 0x2a207bc2410e16 0xbb4413801f0086 0x94404882a301ea 0x1bf41e6864b01ee))))) (q (q (q (q (w 0xeec120870b077e 0x24041f2404381e2 0x192c0638269152e 0x1c2c116841d0832) (w 0x3c421c871f0482 0x234453040438086 0x1c7c07884ff0086 0x10e120870b0872)) (q (w 0xa22048c22b0d71 0xc9441c40a98e76 0x1a5a078c7b30162 0x18d43d881d514a2) (w 0x10c15240f58e42 0x516021839681ef 0x3e20edc0430b75 0x10c1c540f98086))) (q (q (w 0x90602183d6845b 0x20a2144c0430735 0x10c122429f8086 0xa8e021866c848b) (w 0xec2152c04305b5 0x10c0e142db8086 0xbb602189d08387 0x1a2a1c5c0431469)) (q (w 0x10c0b343978086 0xe6e0218aa282cf 0xb721d8c0430fe9 0x10c01a42dd8086) (w 0x7a602181e8806b 0x2572021c0430cf9 0x2a5c47f87e9069a 0x5040de434d91c6)))) (q (q (q (w 0x9c414a829111b2 0x13b436843c58d4e 0xf96116856e87af 0x1b0a1fcc8a90d89) (w 0x103e03e83ab012a 0x20ea20cc3190bfd 0x1b0a20ec293052a 0xa444e644319152)) (q (w 0x147c1d544398526 0x20aa221c2930522 0x117224ec295051e 0xa5414885ed0b72) (w 0x129e1eb86cd04f6 0x20b2260c4ef0d89 0x1b0c35f87550a2e 0x13bc3628439062e))) (q (q (w 0x14e42c684b10362 0x1e94275874f0b92 0x1b3413d8293052a 0x1b340cb86d107ae) (w 0x19d425386cb07ae 0x145e0ae88ea89ff 0x11e42c4814f01f1 0x186421e844d0936)) (q (w 0x227c23a443d880e 0x1aec43b80fb01da 0x1d4c2df86d1087a 0x19d413d819703e2) (w 0x1b2c20383d70d9a 0x1b24338849c887b 0x129c27f843d0937 0x1b1221ec67504f6)))))) (q (q (q (q (q (w 0x4dc23e44a7862e 0x1f444785fe89ff 0xeac01180290d8a 0x15e42c682ff062e) (w 0xa3c36185ed0e9e 0x127228fc2930522 0x7a420386c902d6 0x1b3433a827b0a3e)) (q (w 0xf1436586a707ae 0x2a4420e416b887a 0x19d413d816b083b 0x10720b5c43d0d4e) (w 0x10f4353867504f6 0x1b143c085fe883b 0xbfc18b80230052 0x17b424f857900ae))) (q (q (w 0x9ec1498291051e 0x1b041eb86cd0cea 0x9ec3a7416b82d6 0x15a228fc5850cea) (w 0x9ec0f8849b080e 0x10740b586bf0cea 0x126e21e83c50d96 0x16dc36189670755)) (q (w 0x163424e86c9080e 0x36446f874f0b52 0x211c02b805b0c3e 0x147c365849b0d82) (w 0xa4c14883c5083a 0x10f4353867504f6 0x10c224dc16b0d7e 0x127436484070b6e)))) (q (q (q (w 0xa4c14887a510c2 0x5ac35f867504f6 0x10f41e286cb083a 0x110a0b5c49b0d8a) (w 0x1b0c3a7858d00da 0xbcc0b58037119a 0x15c221427b85f6 0xa3c3a7849f0b1a)) (q (w 0x1b0c17d82f30526 0xf160b5827b0d82 0xa3c3ec8057093d 0x1b0417d82f30526) (w 0xbe220ec16b04f6 0x10ac05c81f7017a 0x127c430856300ae 0x18fc35387a509d6))) (q (q (w 0xf1420e808b012e 0xa4c14a828f006e 0xbec179816b0d92 0x1b420fbc27b0d82) (w 0x1afc13dc3170982 0xf5c36681f7078b 0x12402386a283ef 0x9cc3a7441d8fb2)) (q (w 0x15c20787d88857 0x5ac1498291108e 0x1914215858d0b0a 0x1b420b5c16b03ee) (w 0x5ac1e241f789de 0x6620b5c3d70d9a 0x2620ccc293051e 0x1b140b5868f062e))))) (q (q (q (q (w 0x72c21343c583ee 0xe04368861f07af 0x127c3dd805706ca 0x1b14149828f0f4a) (w 0x9c40b5868f03ee 0x1b3436083c50d4e 0x9ee13d86cc878b 0xf1419e809510b1)) (q (w 0x1afc2ba827b0d7e 0x5ac34783c504f6 0x62a13dc6d109da 0xec1fc43c58356) (w 0x1b0c149829109e2 0x13bc253403b84f6 0x1a3c01d86cd0132 0x1b1201dc6d102d6))) (q (q (w 0x220c3f084ef0872 0x1b0c01d86a704e2 0x106201dc6d104f6 0x1a3c03880b501a6) (w 0x135a13dc08702d6 0x1afc01b8675032a 0x1e0c011827b05e6 0x2d406985ff017a)) (q (w 0x5ac3478071010e 0x5ac4eb868e84f7 0x16141c0836487f3 0xbcc068874f0c3e) (w 0xa4c14782fb07f2 0x1b021fcc27b0d82 0x109a207c27b0332 0x1b4430f80651572)))) (q (q (q (w 0xa4c14a840f0702 0x9ec360816b0d1e 0x1fdc30f427b8076 0x1a3c13886a70702) (w 0x34c0a3440f82d6 0x22418c85ff0833 0x9c413a86a70cea 0x1b141fc86bf04f6)) (q (w 0x54423186ca84f7 0x17fc2dc89f9026e 0xc5c18c85830d9a 0x276c360840f06ca) (w 0xbcc13a86a70cea 0xa54148828f04e2 0xa3e0b5868f0526 0xa5455b41998332))) (q (q (w 0xee0d8803b0526 0x1b4430f8065084e 0x1a3c14781990702 0xa3c01d419982d6) (w 0x9a447f403b8d8a 0x1c401d820b0422 0x31c14781990d82 0x5ac347827b0c7e)) (q (w 0xb6c3b1403b8d8a 0xee0fb803a82d7 0xb944728a0b08dd 0xa6c14e86110bee) (w 0x4b427884ef08a6 0x101c21a84290b8a 0x72c07983ae825b 0x44c203845b02a6))))))) (q (q (q (q (q (q (w 0x6662778429025a 0x17da0fbc1cb0bc1 0x162423e89bd11ca 0x4b40fb84ef0332) (w 0xb92096c4070b8a 0x11f414c80f70566 0x26da0ccc12d080e 0x12440b8818901da)) (q (w 0x72c172830109e2 0x4b423e82990b12 0x101c0cc85e1053a 0xb7c07b417189de) (w 0xd0415c41998566 0xa6c0fbc4ef03b6 0x4b420381990bae 0x10c4c241998be6))) (q (q (w 0x7144dc815301f2 0xc040e684ef0396 0xa842f085d709e2 0x101c2f98199053a) (w 0x1842021c171025a 0x11a4150819989e2 0x4b2105c1710086 0x662096c20b03ee)) (q (w 0x5c402184690536 0x3bc27784ce8333 0x61455f845b022a 0xc1c20385f701ee) (w 0x10c2348199025a 0x133a08ac20b02e2 0x24e20fbc0ef089a 0x17dc21b81f7072e)))) (q (q (q (w 0x3dc096848d022a 0x10c0b6820b0332 0xf12021c40702e2 0x15dc0e14115821e) (w 0x5b644d8798825b 0x3e20b8c1170d71 0x5442c78805125e 0xf741a982448333)) (q (w 0x82e440869683ef 0x9ee313805b0ac9 0x1ac043821f0159 0x6440e98504815b) (w 0xc3c2b288ff0436 0xec0668217116e 0xa3e05f82f883a7 0xdd2064c0c9045d))) (q (q (w 0xccc0ed42918682 0x1902149c4070682 0xa4e14982910682 0x17b43d48a1102fd) (w 0x262432a4295832e 0x1cf437a87650d7a 0x1d4c2ad82950046 0xb601d802c852b)) (q (w 0x2e214ac2950e6d 0x5c4343429d81a6 0x1e9c346417184e2 0xb6e3b8827304e2) (w 0x8a40b881c905e5 0x9cc138868d05b6 0xbcc114817106de 0x5c613882730d1a))))) (q (q (q (q (w 0x5c20e4c8e9038e 0xd8c0b842298126 0x9ce127817084e3 0x9c410282030339) (w 0x67611481710392 0x19ec45881690735 0x9c4101819d04e6 0x5c413a81c90452)) (q (w 0x29942c341719342 0x1e3c1c382ff0756 0x1924377419d8076 0x80e01d85668393) (w 0x81607681ab0bc5 0xe8c114c0d912a1 0x9ce0b888a884e3 0x9d6136814f0a4d))) (q (q (w 0x32c17b873b02f9 0x12d447f42db82e2 0x5d443d42df82e2 0xbde1cc866685e7) (w 0x1e5c14381210a75 0x4860b885630a1a 0xa8a18cc1170bd1 0x23e2151c09500da)) (q (w 0x1bcc04a83a314d2 0x1c02199c1710546 0x6f41fe844f0362 0x1f6439780cb149e) (w 0xd4e0b886b910b2 0x17c1a982091061 0x1c4419983b905a2 0xcce2778343012a)))) (q (q (q (w 0xecc1dd84bf09c1 0x12e21a9c343012a 0x220c3e0835312f6 0x2f435c80950686) (w 0x1392199c33302e2 0x12e412c84bf134a 0xd4e0b883430396 0x1ae2199c3330e6d)) (q (w 0x2541d983bb06a6 0x113a199c3430666 0xee419981cd116a 0x12ca1a9c0950686) (w 0x17a425e88030296 0xd7407b82b30cae 0xb9c44e83b30972 0xd0c22783530812))) (q (q (w 0xd4e04a8333039a 0xecc1a985590cfd 0xccc0e680950972 0xd7444e83df0686) (w 0xecc19981cd0972 0x1cda199c343012a 0xcce199835389de 0x2543d3808d0711)) (q (w 0x230c114800e86c7 0x78407780470082 0x8221b7c333039e 0x1942104c047012a) (w 0x3c068885d0f1a 0x1d4c2ad82090c1e 0x3bc0f0836f0196 0x11c0208363039e)))))) (q (q (q (q (q (w 0x3e0b883330d72 0x1063888a8d06b5 0x16441d983bb06a6 0x1b8402780950ea6) (w 0x152a007c171001e 0xa7c15d41cf853e 0x13c0238095001e 0x227412283b2801f)) (q (w 0x8260278095008e 0x180a14fc7d90195 0x1cbc35c835b84b2 0x216402381b1053e) (w 0x5c40278095001e 0xa7e04a84a8801f 0x5f40bf82130275 0x183c42e873f033e))) (q (q (w 0x1c743e780230066 0x17b43d487530ab6 0x32c47681710076 0x11c42c872f053e) (w 0x13c00781c70d42 0xa1a09dc171012a 0xd5c26d8211103e 0x3ec21784ef07be)) (q (w 0x6c44cf81870e6e 0x5c420582510d42 0x61c13a8126830f 0x6644a98a370816) (w 0x2d20c3c8ed113a 0x2a447f82171502 0x1a8404a852704a2 0x61c0b887530ab6)))) (q (q (q (w 0xb9c0e388270666 0x3c09d820911da 0x61e04a8047009e 0x2d406b80db0081) (w 0x17b42cb87a905b6 0x4dc0a880cb136a 0x209c1dd8047030e 0x13c09d82e70dc2)) (q (w 0x5c4104800f012a 0x1d6c0fc836a801f 0x281c376418782e2 0x102c1b0872f0bd2) (w 0x93c09b83330e52 0x4c20fcc171012a 0x2540ba824f0296 0x136a104c00f0666))) (q (q (w 0xdec39b842d0716 0xdac1b289190746 0x17a40b48303054e 0x13c31980370eaa) (w 0xed44048307064e 0x1bcc19980950772 0x1f642f842758b0a 0x18cc2b8429f8092)) (q (w 0x209c19982090fb2 0x25413a82e3053e 0x82409d85e88413 0x82604a827505c6) (w 0x11cc12f850d14d5 0x12c432882f50b9a 0x264c1fe82a501ee 0xc9c19986b90b6e))))) (q (q (q (q (w 0x9d604a83ad0672 0x6414fc4dd08c1 0x57c07e81010fbe 0x171c3be88190962) (w 0xd3c0da87a90b72 0x1dcc30185ed1106 0x8c13a872f149e 0x6dc19383ad060e)) (q (w 0x5c406583330d72 0x2164206843481fb 0x2541dc83010666 0x6d60e3831882bf) (w 0x10ec07d88190d72 0x32c011830102be 0x1ea4206872f0772 0xccc04a88590bda))) (q (q (w 0x1294272415f82e2 0xeec1ea88871446 0x17743d082dd0d72 0x293c3a98883037a) (w 0xb441d980cb02be 0x6d4199872f0772 0xa960b8809510b2 0x6f452789ad0195)) (q (w 0x2164397872907fe 0xb6e0b88333012a 0x289c089830109ed 0xb440da82db054a) (w 0x25442c840d0772 0x9043b742a58666 0x2541d9815f1092 0xb4414f415f8d72)))) (q (q (q (w 0xc9c07e834f076a 0x180c2f685b902be 0x6dc04a872f149e 0x5c406583330d72) (w 0x15cc13a885881fb 0x1ae40db809501fa 0x109c39b40fd8666 0x12404a87d882bf)) (q (w 0x22c41288a1d0483 0x1f3a13ac171009e 0x9d214fc0490066 0x12404a829f11da) (w 0x3f43de872884eb 0x5c413a82410196 0xb6e011811a853f 0x32c39785370ef9))) (q (q (w 0x10cc44c430182e2 0xa7c20586a1041e 0x12442e83010b6e 0x1ae412080cb009e) (w 0x5c416d833304ea 0xb740118818853f 0x12410785d901f6 0x5c4065804f0672)) (q (w 0x17b43d486b90e5e 0xb6e0b882750482 0x6dc07e8a9d0961 0x220c2e382db0d42) (w 0x1ae412083270e5e 0x3f60b8833304ea 0xa7c07e80331059 0x1c02120c2a501fb)))))))) (q (q (q (q (q (q (q (w 0x293c12086a1036e 0x3f442c83330196 0x9060b886b9012a 0xdc02b80dd09ed) (w 0x25407e88590fb2 0xccc35c81b70482 0x5c444140dd82e2 0x37415286a08483)) (q (w 0x2f416440dd81fa 0x91213ac17111fe 0x6bc0fc406380c6 0x9d410b863100c6) (w 0x924127825102d2 0x1a84413889d0666 0x25407e8859036a 0x17a2031c13b01ba))) (q (q (w 0xcd409dc633001e 0x82439486ed026e 0xb440da88270e5e 0x18c3a780dd0772) (w 0xccc04a80fd10b2 0x4ec41341af82e2 0x37442c833300c6 0x4dc12580fd012a)) (q (w 0x15a439483ff037a 0xee41688063035e 0x1cbc20680dd036a 0xccc04a80fd10b2) (w 0xd74095406382e2 0x3c0278333104e 0x37604a82490382 0x29401c8a7900a9)))) (q (q (q (w 0x1443e781ed06be 0x5c41d34051904e 0x17c350863100ab 0x374128805100d6) (w 0x1460ba809500c6 0x2fc388841f0ca1 0x2f43e4863114a6 0x764173405180a2)) (q (w 0x25403180510196 0x18cc1d9405182e2 0x263c2d18544814b 0x2724138849e81fb) (w 0xccc01c8117024e 0x18c19f86f3064e 0x46c0248095016a 0x3743aa816900a2))) (q (q (w 0x86c3ac411782e2 0xf1c0c88219057e 0x5f4496830d06ca 0x18c43888a8d0082) (w 0x12bc53c80db0196 0x2f407e8651022e 0x1d5405a8023026e 0x16442c287a90236)) (q (w 0x1d4c3a785ed0ab6 0xc9c024833f0de6 0x18c370809500a2 0x1460b880dd04a2) (w 0x14402780a5001d 0x3e199809501ba 0x18c04a806f039d 0x108c05a4051867e))))) (q (q (q (q (w 0x1be04a805f00c6 0xf2c0c883110eb1 0x1c440208673078e 0x2b410d80db0ca2) (w 0x18c37080cb0072 0x1ac04a80bb0b22 0x156c3d380bd07b6 0x18c400786b90ea2)) (q (w 0x1060b8805100de 0x1e9c037835301bd 0x1ac04a8041095e 0x29606a895080a3) (w 0x1e9c02084af00a2 0x106031809500d6 0xb1a028c0d30149 0x20f2052c17110ba))) (q (q (w 0xa3c379865100a2 0x1a8437382170746 0x156c03786310082 0x3c35c80630ea2) (w 0x582007c1710666 0x2d2020c6730a32 0x18e3ec88c30452 0x5c43a9406f80be)) (q (w 0x35c01980b281bb 0x84c132831e81fb 0x8bc054819f07ea 0x1c74335855b0b22) (w 0x5c401d860f0196 0x1944388876d01ba 0x1f1c05e80d101b2 0x1a8402f800f01fa)))) (q (q (q (w 0x1f4425a41178de6 0x35c06880a90072 0x156c05a8171017a 0x17c08b80a981ba) (w 0x2a2031c05f00c6 0x1ae2054c06f00be 0x9c3e884f5088a 0x1ea42838023004a)) (q (w 0x20e42f687a50f7a 0x19ac34186dd0e52 0x1a84065805f0e3a 0x1cda012c03b02e2) (w 0x183c39d80250732 0x18c03780a901fa 0x29b425a402580be 0x19441bd80750f9a))) (q (q (w 0x18e0b8800f0eda 0xfbc36e806914f9 0x1ae2031c71100c6 0x72c0e3832f0b32) (w 0x3c38184270362 0x1cec03186f30e6e 0x162c06b805f0fb2 0x1c44492876d0ca2)) (q (w 0x25440078025011a 0x942c5808d01ae 0x94025815e804b 0xf0c381406380be) (w 0x940438651001e 0xff425f84ba80d3 0x32c485825f09ca 0x197a037c1711186)))))) (q (q (q (q (q (w 0x1f144938523020e 0x1ca4037860f062a 0xb4c39782030dd2 0x16a41d483e905ae) (w 0x17b419485dd0b1a 0x1ddc2f287530e9e 0x19ac37083930de6 0x1f402f87030e3a)) (q (w 0x24c35c804d0096 0x940438651001e 0xec03480630d42 0xb44050406382e2) (w 0x9e409b8a4f0bba 0x1f438188e10ea6 0x5c435c825f001e 0xb24037c1710196))) (q (q (w 0x194404980d900c6 0x18e0348025010e 0x28ea050c17110e1 0xb44342817b026e) (w 0x12d403788c310d6 0x24c35c807d0e06 0x21c4338651001e 0x1a4031871100be)) (q (w 0x5c4330406f804a 0x1d4c02082de8153 0x1bc25a88670b2a 0x194403480630e22) (w 0x1f404980870d72 0xec38e866b004a 0x44c389402582e2 0x18e03682928083)))) (q (q (q (w 0x14a034c2170191 0x13641ac405383c6 0x1a0c2e581cb0972 0x1d842ef406f8682) (w 0x194425a807f051e 0x5c43a9855b0466 0x32c011811e8193 0x1f6405d80bd0e76)) (q (w 0x32404389d7043e 0x1c0c012863109d6 0xa3a083c171001e 0x156c3288117842e) (w 0x18c408386a10ea6 0x292093c171004a 0x32c4ba80b5017a 0x1a8409380870fb2))) (q (q (w 0x5c40128631020e 0x32c0c78774820f 0x183c1fd80690516 0x7fc32880fb12ea) (w 0x5c43188217022e 0x156c0228057004a 0x1a8427585490ea6 0x1a60b8810700d6)) (q (w 0x80c3c780810f0d 0xc3419482a9055a 0x19ac388839d06d2 0x161437086310e3a) (w 0x5c4379874f0b1a 0x3c381806906a6 0xc3a040c0251176 0x22dc0cf83db14de))))) (q (q (q (q (w 0x34c06a860f0e22 0x1d4c2ad8081017a 0x94318871d0cd6 0x1a4370800f0e06) (w 0x142040c1710076 0x20435089d700d2 0x18c403580c880a3 0x3c3818051004a)) (q (w 0x1d4c2ad811680d3 0x14432880250c62 0x1460b880690d42 0xc3413082650eb1) (w 0x86c02a8383070a 0x263c328876d0182 0x9431886e10072 0x1b404980bb001e))) (q (q (w 0x1ee405e87350196 0x1a60b880510d72 0x18c403480330149 0x24c05d8711004a) (w 0x2f439a80cb00da 0x5c402886b90f72 0x944126818080d3 0x5c427588ff0a72)) (q (w 0x29b4541821101f6 0x8c03486a1038e 0x1ee405d80cb017a 0x1ae4049806d0e6a) (w 0x2202028c17100a2 0x1c44007870314a6 0x5c40128051151a 0x1841eb402586a6)))) (q (q (q (w 0x1860b8817e80a3 0x602034c17102f9 0x5c4145408182e2 0x3060b881fc814b) (w 0xa1a064c17103fd 0x5c40fd410782e2 0x49e0b88200822f 0x2202095c171115d)) (q (w 0x5c42b2413b82e2 0x5a60b884ea82bf 0x1d3a0bdc1710f49 0x5c42f6417d82e2) (w 0x6060b883e282ff 0x140a0cfc03b0a01 0xec27a41af8076 0x70601d84f8836b))) (q (q (w 0x17420e7c03b08c9 0xec24241ed8076 0x7ee0b885ee83f3 0xa5a065c1710195) (w 0xec07f41fd8076 0x7fe0b884aa81ff 0x28920a4c1710291 0xec46542018076)) (q (w 0x8260b887e88407 0x1bb2114c03b1025 0x5c423a422f82e2 0x9360b883e0848b) (w 0x292a12fc03b0a55 0x5c448842618076 0x9c60b888da84cb 0x1213ac1710b49))))))) (q (q (q (w 0x5c44ab400582e2 0xa1e01d893484f3 0x832145c171127d 0x5c404f420d8076) (w 0xa4e0b888e2813f 0x6f214bc03b08fd 0x5c443a41bd82e2 0xa960b888f8853f)) (q (w 0x23fa154c1711439 0xec0b042ad82e2 0xafe01d8a2a82c3 0x86a163c1710da5) (w 0x5c402c421b82e2 0x8ae0b8822a80b3 0xb12169c1711579 0x5c44a342c58076))) (q (q (w 0xb6e0b88aa885af 0x28b216ec1710fad 0xec22842df8076 0xc060b885ea8077) (w 0x127a187c1710a81 0x5c42a7431182e2 0x48e0b88122862b 0x2a5a18cc1710f5d)) (w 0x5c410e431f82e2 0xca60b88818843b 0x22199c1710d25 0x982e2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019163707261025),(1,85772108693537),(2,411078048925822023393198867443441444667426),(4,767611684168065468537604784168),(7,16107921520),(8,109962371203209),(9,123155503128600),(13,1753174),(18,1966192),(21,13892821137),(22,1751943688910815247),(26,9150643533480057020530),(29,52174227224088951577941800193437548550),(30,7637744776267170939016),(31,720655664368648241),(32,127005875363954),(33,1058472921126355058),(40,136901479833714),(41,66497672402373436857565324),(42,32989040082969),(44,70730425516595134570651674),(48,1360113478899384334),(49,129208120172658),(52,1360113478899417102),(55,14429905010),(57,1414162722278776874),(60,1277980),(61,129361814882669232803545114),(64,1360112928808026126),(65,123706803437713),(70,123707340308633),(71,120960977182834),(72,72542411644928236928229408),(76,102816619053134),(77,1008926175781945440),(79,747788327911460538984306098190),(80,53332488683552),(82,175925618933792),(83,15033622624),(84,517964540790104090),(85,837755302798901281),(86,113261980008605),(87,981863890114265121),(88,8486511180284925698087),(96,1396146674501828630),(98,175925820325920),(100,1396146674501730326),(101,1425454),(110,413),(116,127005942538415),(117,14905419600110310195234),(120,72544035688058038629294119),(122,5030592244736386583952564610064431),(123,14228750536),(124,12081004712),(126,932329795529916561),(127,31133529438104465258635274),(130,6369444173129812637842476311650351),(131,175925887434784),(132,10738704537),(133,1085494518957334697),(138,1085494515534733454),(139,1396146674501828646),(141,14698569870),(143,130872972157180921396854798),(144,8782565638935489725668479102959648),(145,517963990832963606),(146,7464206541237453734074509424951330),(147,1396146124410372118),(149,175925618802717),(150,562081301574764766021884788850),(152,8523359635189950996526),(153,777501306705948848661551530011),(154,134155116961906),(157,53332421574688),(162,119311441690777),(163,96218006110353),(164,747805852612901954708832616486),(170,16375799922),(173,52174349017582079009859655311515041832),(175,30790016974870),(176,386577386038335460941741772061737450971162),(178,129204025663563),(179,98967926169768),(180,432),(181,8671010169867034353871),(182,39881383673102817684724572557071204399),(183,15100993693),(184,63),(185,130307833036989),(189,420),(190,428),(191,424),(192,481935743771099215),(193,1080983771161567322),(195,6936868843000473018281953585455155),(204,1058448728514576526),(206,258938448018291339841239269359849318492178955393761286),(207,222653386407942),(212,127005338443921),(215,224852409663494),(218,213857293385734),(220,614088082847680097930114859123),(221,282280554242613596177798856738),(222,58830449360938),(223,12282405017),(224,216056316641286),(225,6936818041063652671602),(226,12148170866),(228,8486511197880870289497),(229,12282388594),(230,12550824050),(231,940868888227695156322321924168),(232,12765664862997775097882),(233,16617317566371968345849299055015043094),(234,12214255649),(236,1058448728716075162),(237,9150643533480191475826),(238,104581233990618068095221819),(239,11031603344631304355874),(241,103916131229846),(242,8670987630975357657242),(243,91282754466637057448337422),(244,124259512541298),(246,4317051569790144544820),(251,8265136760400725508246),(252,34156176172663297475412002),(253,4243215057748501389391),(254,156547503123621811077211596800599508926496),(255,63779392733266),(256,1824012831176761416),(257,1837523630058872904),(258,8892384613397849039017),(259,282284485096417928274269052962),(260,4026925088),(261,67706560923138012823863328),(262,1072086299343593208860675162126),(269,25841274978329),(270,517973337956999210),(271,12282208401),(273,1080977172750008378),(276,247605841542286926641138581510),(277,62126165450784),(278,136903762043084),(279,517972787932512298),(282,16644841584),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,517946396431958042),(288,416),(289,16174759994),(290,26391433527334),(291,1121519464799920224),(294,63778184716348),(301,12765845015779298992207),(302,1711431637256331309),(303,63140358268550226457282989915346690082),(304,14942272559708702466054),(306,63779258589276),(312,53332219789341),(313,53332421525578),(314,11807033199947459985440),(315,981870490875019297),(316,11806956639300933353504),(317,554643080323162428471880638514),(322,940943845724080294948726726754),(323,15052993577442018426905),(324,136903761952921),(325,3758489632),(326,1117021362931507255),(327,1441184320109912089),(328,118761685434482),(329,63779258589244),(330,614090803521155609589799313440),(331,15052993577442018517068),(332,1058472919582457970),(334,86321730297998),(335,486447589735653418),(337,14698602610),(338,66194370657973198062354454),(340,1080959577744703520),(342,4026990624),(343,1058470170803519662),(349,1035946125889749142),(350,8634112174271495790734),(351,123323420558933362301591584),(352,108816532138533191453835302),(354,279806791333785190817610465314),(355,7870322672225898957079418149060642),(356,13892968608),(357,123159195074593),(358,614085967264501865862002835606),(359,6973639401789924311054),(361,1080959577744670752),(363,11807033183451094679607),(364,1058470720894754958),(365,481917599413043247),(366,91268995489841),(367,30226724577590380878692386),(371,1053962723422486682),(372,14765744242),(373,1053965468308422689),(374,8892389088408227872910),(376,1058470170803388525),(377,1035928531555762223),(378,15906595021),(379,9187464955233519714418),(380,1441184320109936669),(383,1504245711217672206),(384,1116992773347049504),(391,1441214007192518703),(392,47834259308566),(393,32438814482449),(394,517946396499173398),(396,52895744001403356337938458),(399,62129588371516),(404,11142315338119445266446),(405,4243192540849809039422),(406,123707676123293),(409,4026990640),(411,120410819158130),(413,14295916658),(414,120410953375858),(417,14698569842),(418,9187537021625127215218),(421,1008919578443644982),(422,282284485059524441776654139424),(424,1441184319505956881),(425,16107970672),(426,15100739608),(429,58827831918639),(432,1080993118353580239),(435,1540279456911474710),(438,977399330801049742),(453,136901614207129),(454,14430150809),(455,3959816224),(456,123155504037921),(457,123709488251033),(458,1121523315976560841),(459,1121520563573293170),(462,12618009843415447429145),(463,16644432015),(465,8855256894083166822423),(466,1558296054712647754),(468,1558296054712582170),(472,132503232192687),(475,986403780672307293),(478,14698094737),(488,3800385095994014294027),(492,1053921485226065969),(498,1121523315238363340),(499,8634116675671562698867),(501,1657386792527921199),(505,8264961083723387428887),(506,1585320401323098144),(507,1080992568462647392),(512,194620672491619),(513,194621209362531),(514,194621209395299),(515,129208120270962),(516,15705358563),(517,15436898419),(518,15705333875),(524,96217804783761),(525,10335035415),(526,8671010159968610631794),(530,120410080764018),(544,8523229028602338467990),(551,124258908258418),(555,1053962723153895598),(556,114860719424477891580616733),(558,1630365194696540234),(563,8892389116999019921579),(568,8670987641972487217325),(579,277331515939561726010775109666),(580,1085496717511073962),(581,1008885487811043375),(582,1085496717980852429),(583,1008908581313396769),(584,131957301805228),(586,508965588342104106),(588,97863179329587),(593,8375664083211111284851),(599,96217603424401),(603,134155586650226),(604,134154512908402),(606,102815746965618),(610,1675403390463148084),(611,1121520566325100658),(612,136905640812658),(613,52174531574135881641439197620817240110),(614,8855491099951259574315),(618,11142297321521979711530),(623,1035946125620854898),(628,1085463728604979342),(635,1053944579131490446),(637,85771571437601),(638,14315123789751604543522),(639,129207784546347),(642,15089887040847405711394),(643,3449143),(644,136354609979506),(645,2842939),(646,3547451),(647,3984911101120263831612),(649,3186971),(650,14161281174),(651,2150183024433192946639856491315210),(653,3514653),(654,14499591230488700059682),(656,14794739135668052885538),(657,3187043),(658,10884029392041627942946),(660,3186987),(662,114856808354500725153955918),(663,129207314800815),(664,2213825487468602114080),(665,927843787484307514),(666,2548015),(668,3547439),(670,981870487184031777),(671,3383607),(673,1040432130981970062),(676,3547447),(678,127008023109777),(680,123155772080189),(681,11437499272096421175334),(682,123705595445390),(683,2029358041783033077782),(689,3547457),(693,94909827478771122207686703),(694,8264825939997686505495),(695,127008090284239),(696,103366643630231),(698,1053960524197716082),(701,3514703),(702,3383639),(703,11585073225236054728730),(704,1085496714558021798),(706,3514711),(708,1062978720179241074),(709,12282232986),(710,3514715),(715,3514721),(717,1490998),(718,136354610241650),(723,12617998450),(725,1080990368231374945),(727,1085496717980590253),(728,1017933926604423282),(730,3416427),(731,8670987648569691291822),(732,3481963),(734,1360149213027319846),(736,123159933321309),(737,103915594293390),(738,1058473471284658290),(739,3416435),(740,3449203),(741,12349530226),(746,7248511035),(747,8707921672962785788108),(749,7302553856236453100279238557499430),(751,32989308665882),(752,124259109585010),(755,11806425144171730042905),(756,1053945129088696474),(763,16376414322),(764,15975362285431414972430),(769,481918149437308975),(780,1121520564580032626),(785,124259512311922),(795,103366643630194),(796,71032952232058840738758770),(801,136905305473168),(803,72544183262030423676157994),(806,1035951070067343393),(825,53330273763357),(827,8855495628299160641650),(828,1017916332539568242),(833,14497276018),(836,1053945128820097138),(849,1058472920119394418),(853,8634112174271495790767),(861,1058473471284396146),(871,7505085835300621971024521898885170),(877,11807033179050565034016),(881,124259243876466),(884,129208119681138),(885,111829881547431942942285874),(888,8634085150470546735193),(890,62126366777376),(891,127008023109746),(893,101167352111273),(895,846820508149126327687409426454),(896,3959832618),(898,1058448728514576498),(905,12282282098),(920,60152435166997779535108069646391926880),(922,14429937839),(924,136904231731344),(927,30789479956497),(928,12617998487),(929,113813010899089),(930,100616052613262),(931,10469253145),(932,34155364385307570097881113),(933,8523413693231168676015),(936,3383355),(938,120409074057386),(939,14429691937),(940,594245071879327059109264850984),(942,136354072371293),(943,129207314800711),(945,127008023109834),(946,1441214006319906845),(948,11806997156850347401248),(949,1441214006924009504),(956,14698152089),(957,14765744338),(958,11142315338119512449038),(959,111829918476946136319320103),(961,118209782169742),(962,175925820325936),(964,1008908581581832225),(968,842272098311438490),(969,113811198836890),(970,8486344547104082747565),(973,4169446096400049102880),(974,1117012564824776731),(975,123155772538913),(976,3416379),(977,13208765035231608365154),(979,14698340512),(980,3481903),(981,136349912006689),(982,927843787484176442),(985,8486322008206566809616),(987,2629943),(988,14429937824),(989,3449175),(990,463901001410535438),(991,8265105228602035347534),(992,3416445),(993,113811266068650),(996,12550668441),(997,72544220164525770350887084),(1000,12550611086),(1001,136354475917456),(1002,136353267449953),(1004,113811198787734),(1005,8264961083726608728111),(1006,120409141239968),(1007,3652689537967054733318),(1009,136354476015709),(1011,1085494517078286505),(1015,128653330300989),(1016,8634112177563386011744),(1021,118210050629785),(1022,7933045809333962743950),(1023,120410080493651),(1024,1080987069697179706),(1026,842269349196808334),(1032,1040455773099507878),(1035,837748151007264784),(1037,12282282144),(1038,136349642858551),(1041,1711427238203187229),(1045,13208332681418425950255),(1046,129207314800782),(1048,131955220938849),(1052,8855473083357954695207),(1055,14161281181),(1056,34154183771167204275593238),(1058,96218677321870),(1061,13355960682153647882282),(1063,1080987068354658362),(1067,16644268122),(1068,1058466323049865370),(1070,131951059410991),(1071,1053928081825996833),(1072,3449191),(1073,1008919576698273825),(1075,1080987066341130273),(1076,103366643867802),(1078,123705327009934),(1079,118209245290641),(1081,136351858401432),(1083,8560329705972183711912),(1086,1080966174814773306),(1087,126456119541920),(1091,12483526717),(1092,14698602529),(1093,114860719424482289627127837),(1099,15101026457),(1100,129207314800838),(1101,981897974974750798),(1102,120410617782426),(1107,15101018170),(1109,1842027227269890082),(1112,120409141239986),(1115,53330005327897),(1117,14429716637),(1118,1040449725517127830),(1120,32438814507037),(1121,96217536315537),(1123,1117015867252736089),(1127,120407261945998),(1129,1085494518957400233),(1136,32989308600346),(1139,846820506821127387566534443087),(1142,10335993889),(1143,113260167282749),(1150,15100985398),(1152,62126433886240),(1153,517946946456313882),(1156,14315123789751940145186),(1157,108202661326189092844003375),(1158,62568626423976765698785326),(1159,14161477815),(1168,103367400792108542871592982),(1169,1058442131310518414),(1172,1058459725644292241),(1173,118761685926041),(1175,102816485294234),(1176,8597218666330316988586),(1179,1085496717980950733),(1181,136355885252797),(1185,12349530272),(1186,12349530267),(1188,120406858768467),(1189,8670987648019868508330),(1190,120407060521102),(1191,842269349196734606),(1192,131956429406352),(1193,1058449279075868826),(1196,175925820260384),(1197,644071375254183978),(1199,102816619479190),(1201,8670811983992618975386),(1202,123706803404945),(1207,927825095786635288),(1208,129206509478086),(1209,1085463729074946190),(1210,113809990828177),(1211,1080993118353580234),(1212,10336018574),(1214,113810192154769),(1215,136351656902713),(1216,14698094734),(1217,1035927981598785678),(1219,123705595478158),(1222,8670987648019868377263),(1235,103366643630222),(1236,1040432681274695830),(1237,12282183822),(1239,1058470170803527855),(1242,3506223),(1245,824254950418817166),(1247,1040455772025569327),(1249,8634085116382599127127),(1253,12550865079),(1259,12282232989),(1262,136353267449969),(1263,1008885488952139792),(1265,100616052621465),(1266,8707921672960638042284),(1267,1080993118353195178),(1269,113811803005103),(1270,1286297),(1273,136349105922095),(1277,120410617364555),(1279,1040449723772100783),(1280,11437499272096421175318),(1282,1053962723153895575),(1284,8486430115490425069607),(1287,123155772473377),(1288,1117019163639275559),(1292,981863890114289680),(1293,120407060586638),(1300,12765664862997775466522),(1303,481918149437284378),(1305,103366643679386),(1310,1612413468081176614),(1312,1080977172749623354),(1313,8855274888140710928435),(1314,111829881506892948957519927),(1315,1116992773347270679),(1318,1117021362930966571),(1321,1080947480969617441),(1325,136349911621725),(1326,927827291655610446),(1329,1053955570086527073),(1339,50031738830877),(1340,12550611089),(1341,116010759012502),(1342,16644964449),(1343,12765664863547799822362),(1346,1058448729051619482),(1348,1085468127255675049),(1350,8855446079355061403737),(1354,1585320401255989280),(1362,136354475409441),(1367,8634112156672665083962),(1368,1035941725963935914),(1369,11745304721),(1370,123704722202671),(1373,896341132625904374340834295882),(1375,8670987641972487307438),(1376,8855446063958139985952),(1378,129207314800791),(1379,62128581468192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564807 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242195c1710655 0x5c41a6409182e2 0x82e0b8820a866b 0x74a13dc17104f5) (w 0x5c414a41d382e2 0x5a42a480c882e3 0x1a840658839052b 0x219c3fd8a528673)) (q (w 0x4ec381433f8e22 0xcfc388800f0683 0xa46148837b06a6 0x11437187050811) (w 0xa9c51e433f8522 0xe640d88373089e 0x141c4308631024e 0x20e40bd82170e6e))) (q (q (w 0x1ca419f80cb0672 0x1a84148804900ae 0x55219cc2fb0132 0xd4c279433f89a6) (w 0xa4419c856f067e 0x74c03386308673 0x19ac38e83530e22 0xa4402b800f0e06)) (q (w 0x1b8439a80cb0d42 0xa4614880710672 0x6e219cc0930331 0x6541c741b98e6a) (w 0x4660768118867f 0xd3610481a30c25 0x32a19ec33d0765 0x5c11d434f89ee)))) (q (q (q (w 0x25241fa43578472 0x15842be859706ce 0x6d427e43598ab6 0xc401b860086bb) (w 0xa7602f829c86bf 0x8f611e850b14fd 0x13da14fc47b053d 0x1a8208cc1570232)) (q (w 0x11044d441579486 0x3a607480ca86c7 0xd960e284c90971 0x7860f581e10971) (w 0x12b40da841709f9 0x38c0db8139027e 0x4e409f822883d7 0x5a4286823b11c2))) (q (q (w 0x8ee05880c88453 0x21da1b3c5350191 0x3ec0934369880e 0xad615a80f686d7) (w 0x5a2100c20101d5 0xdbe38786af0bf2 0xe0e30580cf0e19 0x62c0c6812f02cd)) (q (w 0x6364438902825f 0xfc030438580fa 0x3e400e81690a72 0x21fc07d811100ee) (w 0x7540df881b1286 0x32c3c480bd070a 0x51401180671186 0x1e7c507804d1256))))) (q (q (q (q (w 0xbfc16a885e803b 0xde4153817d0af6 0x218c00e84df0dd2 0x19c50780230066) (w 0x222429e804d0f3e 0x1e7c03380bd0172 0x24ac1cc8714803b 0x2d43cf804d003a)) (q (w 0x1d5c3cf8067017a 0x19c28a8392803b 0x22ec3a3403f817a 0x7401f8355017a) (w 0xfe0cb82da803b 0x1de481827f0629 0x720d6c1ad0195 0xa5200ec0bd0f72))) (q (q (w 0x34c45d41bf842e 0xa5610b80c881a7 0xbfe1bb836d06f1 0xbac06381090c9d) (w 0x32a175c0bd07da 0x640de42c98592 0x52c0654017802e 0x52e40280ca8033)) (q (w 0x126218ac25900a9 0x40c48581270362 0x1a540fd869c86db 0x95400243798d22) (w 0x6660cc80ca800b 0x4b6096826d0385 0x322136c6770195 0x1bfc36a438581f6)))) (q (q (q (w 0x5ec02d87bb0246 0x25cc065412386f2 0xe1e4d780ca86f3 0xe260db832f0d59) (w 0x1e5213ec27d0995 0x55c36741a7834e 0x3120abc2410b8e 0x3742ad838f04fa)) (q (w 0x1bd413ec2410f42 0x4be09789a88727 0xae21ccc2590669 0xe64350439b8536) (w 0x1a6432c868d0d3e 0xb1610382c48733 0x1682004c5250011 0x32a0d7c405035e))) (q (q (w 0x133403041898312 0xd8c09740818102 0x221c156412f8226 0x252c14c43a78422) (w 0x1a9412c857e8533 0x5ae0b5856e8757 0x3dc15984470b89 0x101c24681cb0bc2)) (q (w 0xeb612c82ac8567 0x32a1d7c56f0035 0xa3439b412f825e 0xa1e14382be851b) (w 0x86618682190a0a 0x1c8c35283930e6d 0xee637a86e0876b 0xf0e20386e90b61)))))) (q (q (q (q (q (w 0x76e1e1834303b5 0xafa1a1c37114f5 0xc8416f4371852e 0x139417781ec878b) (w 0x3742ee82590baa 0x7b412e850485df 0x3842de866a83db 0xf1e0cb806084bb)) (q (w 0x82202cc0590df1 0x120422f43cb831e 0x58c22f43d5827a 0x26ec07c413d827a) (w 0x105427141639246 0x78407c43d7882e 0x1cb4490870687b7 0xea40b284e687bb))) (q (q (w 0x8540d080a482cb 0x68611286fa814b 0x19a2112c71904f9 0xea607180e7092a) (w 0xdd41bb83310569 0x113a0a2c145056b 0x1c3a198c049008e 0xc9c1db42eb85d6)) (q (w 0x39e07381ae86ef 0x14420d7c3171411 0x9ca017c02f0382 0x1de446341c1865e) (w 0x1741b68310876f 0xaac48583d101ce 0x21840b4854908aa 0x116432840e782f6)))) (q (q (q (w 0x163418b8a410306 0x17740b4850d02fa 0x15bc396418381ba 0xf34411436d86f6) (w 0xc9c4fd81bc879b 0xf7e0bd85c90962 0xf861ce88e70c41 0x1c1a1b6c36d118d)) (q (w 0x32a1f1c6bd1116 0x534065410d821a 0x5460a880ca829b 0x32a01cc1750071) (w 0x6ac065418b8316 0x54e0ba81528357 0x32a089c1130195 0x61406540318062))) (q (q (w 0xde01b80ca830b 0x32a087c10f0195 0x11c406541a5834a 0xfb62e180ca87d3) (w 0x32a1f7c7430195 0x1f9c06543f9908a 0x103e49480ca87f7 0xaba20fc9830195)) (q (w 0x263406542af82ea 0x109e2d780ca8847 0x32a214c7d90195 0xf4065442b93d6) (w 0x10be2a180ca807b 0x32a218c9650195 0x27fc06544358d56 0x42e08580ca886f))))) (q (q (q (q (w 0x32a21cc17513c9 0x253c0654345868a 0x11060ba887e887b 0x32a221c1750b6d) (w 0x2a1406544459512 0x70e0e180ca888f 0x1a22228c1750bd1 0xbb4065445382ea)) (q (w 0x116649880ca85db 0x32a0a3c1470195 0x764065445b92a6 0x7960f280ca83b3) (w 0x32a22fc7c30195 0x5d422b44638f26 0x119643780ca88af 0xaa2234c8c30195))) (q (q (w 0xec406542a982ea 0xce619c80ca8763 0x32a169c17505a5 0x1d2c06544719562) (w 0x11f655980ca88eb 0x32a23fc4e90195 0x5d455f44858e0a 0x12564b180ca891b)) (q (w 0x32a041c0830195 0x12bc065439f873e 0x126e2c080ca8933 0x32a18cc3190195) (w 0x69c06541a98352 0x91e12380ca834f 0x32a24ec7350195 0x107406541b98372)))) (q (q (q (w 0x45608a80ca883b 0x2b2096c12d0195 0x81406540ad82ea 0x10602080ca840b) (w 0x32a20cc4190195 0xd8c06541198232 0x5d60ba836886c7 0x32a1afc35f0195)) (q (w 0x58c06543698a5e 0x32e0d080ca82c7 0x20aa0d0c01d0035 0x2914203449f8ebe) (w 0xe6c17244a587fa 0xeba1cdc2af137e 0x8e21d7c37b0702 0x34416444a783d6))) (q (q (w 0x12ae01889508953 0x13ea257c0bd0591 0x334009847d0212 0x63c22f44b3817a) (w 0x21c21444b5826e 0x1306202882a8977 0x2ca265c3ad0d5d 0x8a403e823712b6)) (q (w 0x4260848a0e8453 0x51a11bc0bd08fa 0xe44266c79f010e 0x6a11bc0bd046e) (w 0x11541bd827d0d06 0x1af438a84b30e46 0x66c191820086f7 0xdec191c38f0142))))))) (q (q (q (q (q (q (w 0x85410984650c26 0x19bc00d83ad103a 0x1c5425986bd0e46 0x1f8c0478a5a86f7) (w 0x115413e82ef0776 0xdf41bf87230e2a 0xc450d408f8e2a 0xc8c32a87070c26)) (q (w 0x1c8c33782710276 0x854109808f04e3 0x12cc1bd83ad103a 0x1b92047c6bd0e2a) (w 0x1f7c07e800b0bb6 0x49c1ab807d00ae 0xb0420281b71206 0x644291851d0b5a))) (q (q (w 0x1b6c10a8213058e 0x1c8c33782ad071e 0x14e406e855b04b2 0x21840b4850d0a92) (w 0x64c114400b82f6 0xccc08b805700ba 0x8a60b485490192 0xb063de80230539)) (q (w 0x31c32a82290506 0x2c05e81a1154a 0x284406e855b05ae 0x1c8c3968259011e) (w 0x13cc24986bd0e2a 0x10c2005c45503e2 0x7c41a6830100be 0x20a047c2590e6e)))) (q (q (q (w 0x68c3098431008a 0x2d404387aa808b 0x1e1440e805f0862 0x1cdc04780bd008a) (w 0x1012047c0dd0ab6 0x1c093882b036e 0xb1c29181b500ba 0xc3c030813f0342)) (q (w 0x28440cb85bd0dea 0x15244308259011e 0x5a40bd855b0a72 0x2c22a81f101ba) (w 0x1cb4391866f0d7a 0x2e00584f10e6e 0x15c02d84690c39 0x62c2fe80fb0192))) (q (q (w 0x1524145818f0346 0x5428b408f82d2 0x196c35a87bd09aa 0x105c20884ac802b) (w 0x68c01885fc85df 0x52047c28b011e 0x65c48080a50426 0x156c35886b90122)) (q (w 0x560b4853901ba 0x6c0d180d30bf9 0x4ac047828b0c7a 0xb22047c0dd0ab6) (w 0x290443e809181ae 0x1ae404782170c3a 0xbbc13e43238d5e 0x115413ec17b0b92))))) (q (q (q (q (w 0xeb6191837b836e 0x18c402b807d01f9 0xc5409382a91206 0x7c437a883904b2) (w 0x152422a8015036e 0xefc04240fd82d2 0x144c24385d5079a 0x240c0c881930426)) (q (w 0x314163830d07a2 0x20e43708259071e 0x3f437a866b0e52 0x177429c85c905de) (w 0x5a40bd81b70ab6 0xeb4560801501ba 0xbc2042c45503e2 0x21c20c40fd85a2))) (q (q (w 0x1abc3c480cf0bfa 0xc6603e831885e3 0xeb605e803708c6 0x51c05a805f0721) (w 0x964481807d079b 0x2141e8c0bd05e2 0x65c16085fc880b 0x123c3c486b9019e)) (q (w 0x101404286af0d6a 0x84c080835c8583 0x106c0af8127042a 0xd5c071813900fa) (w 0xbbc12c87011206 0x14342e482c1036e 0x10140b4817b0a92 0x21600584ef010a)))) (q (q (q (w 0x6d213ec1b704f9 0xb1c093805d06ae 0x85c048861c8583 0x1abc35c808f10fa) (w 0x10a416c8330811f 0x117c09b88e100fa 0x23c12c838f031e 0x81a047c085006e)) (q (w 0xf5c1c78091892e 0x9406e85dd04b2 0x854109815b01ca 0x9641c780c507ae) (w 0x1774286808f1002 0x115406e81690ab6 0x127c394408f810a 0x218422183fd0dea))) (q (q (w 0x1154047801502f6 0x6c03382f685b3 0x1ca4370863101ce 0x21416c86f5062a) (w 0x1154005808f002a 0xd24161825e85b3 0x1c0c126813b077e 0xe3c062866b0e3a)) (q (w 0x17742ad86f504b2 0x121c2ea42f781ba 0x5416c82f68663 0x13bc22a808f1582) (w 0xc446740158016 0x2f43bc83910f3e 0x1e44f68012811f 0xb72063c0c7019a)))))) (q (q (q (q (q (w 0xc43c280c901f6 0x4c2b68391042e 0x31c388809b13da 0x540d082f1011e) (w 0x5a42a480dd0ab6 0x17f440b829c8137 0x123c3c480cf05b3 0xb7600a82fb0d5e)) (q (w 0xbc29180070981 0x1ef4071813f058e 0x40c114828309aa 0x5a429c81a1017a) (w 0xa72003c17b10c2 0xe0c326802f8066 0x33c0668013000e 0x9641eb82fb08aa))) (q (q (w 0x6d214ec0dd0bba 0x1841638027027e 0x1c0cb830f0b7a 0x198c38687110162) (w 0xb7412c83d7053a 0x2140f8845505f6 0x3742ee855b002a 0x9e04d81690a72)) (q (w 0x39c00340619002 0x33c2d581a108aa 0x3742ee825907ae 0x1c3407386d6800f) (w 0x26c0138061000e 0x13bc00a81a1010a 0x11e428740078016 0x5623b846f05a2)))) (q (q (q (w 0x1e00584ed000d 0x2542005c05d0035 0x10644a8402781a6 0x1af40f883b480c3) (w 0x20fc1d9408588aa 0x26e06a83d30116 0x94c08e80e10011 0xab4145855304aa)) (q (w 0x172417781690a92 0x51a004c1b702f6 0x2f455280310632 0x106a06ac08505e2) (w 0x3413040e7810e 0x39c03b81270622 0xcbc52284010b3e 0x115404d866f0e0e))) (q (q (w 0x5a42a481a10842 0x360db817b0b92 0x1eac1d5807d0105 0x7c40b4850d001a) (w 0x1af406a8085000e 0x115413e86bc801b 0x283c23e879e81ab 0x35611b80d481cf)) (q (w 0x3606a84f10019 0x8fc14081790419 0x384476807d0bbe 0x172402b855305de) (w 0x5a40bd815f0a92 0x4143c240d5836e 0x9642b185490a1a 0x49c080819e81c3))))) (q (q (q (q (w 0x1f409c841b01d6 0x14342ef823906ae 0x9fc10a82130a92 0x1c8c0db80d502d2) (w 0x214075c6bd0cde 0x4162788085801a 0x19c3ce84890289 0x2c0f5406781a6)) (q (w 0x49c2d080670802 0x84c09b81770a0a 0x184c16b81910326 0x9644ac80c50e02) (w 0x19bc38a83ab06a2 0x152428685c905de 0x1d440b4817b0ab6 0x11540f886bd036e))) (q (q (w 0x21400680070842 0x404093400b820a 0x4e41ae406780ba 0x2c075800c810b) (w 0x3607081688017 0x12405d81850531 0x3e420e80351022 0x42c03186e90b3a)) (q (w 0x10a01ac407084e 0x101c01a84f30b3a 0xdfc1be825e806b 0x4ec1c782ad0bba) (w 0x10a075c25901ba 0x12fc2fb410583b6 0x1c543838259049a 0x2c20381db0d7a)))) (q (q (q (w 0x1c0058105000e 0x12b41c481fe8017 0x221a082c17b0b92 0x8fc11c807d00c2) (w 0x4dc1b08801036e 0x5a428684ed13ce 0x13b424884390016 0xb844bb40618016)) (q (w 0x1ffa030c061126e 0x6dc11f84b100fa 0xdca085c17b0b92 0x12fc19384db085a) (w 0x280425684b10422 0x5a42a483fd036e 0x184400817b0b92 0x8b415a805707ca))) (q (q (w 0x42a08ec0070016 0x42e1fe813708d6 0xda4047827d1001 0x54c239412788aa) (w 0x64c0f5413f85c6 0x156c26189590e02 0x5a42a4806701ba 0x5ec2e481b7095a)) (q (w 0x84c10a84a6828b 0x5a428680d504fe 0x5140db817b0b92 0x4fc40081b700ce) (w 0xff40b48549024e 0x10a2093c01b00c2 0x474093413f812a 0x47600584ed0922)))))))) (q (q (q (q (q (q (q (w 0x4741708763024d 0x42c4004127800e 0xb840308473024e 0x13b408e82f5023a) (w 0x70435640618016 0x12bc1bd410b8d5e 0x136c2168302823b 0xa241c58105097e)) (q (w 0xe74236861d07fa 0x1ab4085832f05a2 0x5f42c2811d0d5e 0xf9400d849100c2) (w 0x2002082c00b000e 0x49e082811d86f6 0x175c25280c70df1 0x5ec2e481a1000e))) (q (q (w 0x49c178849100c2 0xdec42740c7820a 0x283a082c0c7081e 0x103c08283910952) (w 0x1f42ef4105818e 0x14f412c80af0832 0x13fc38040af8df2 0x5ec2e480af094a)) (q (w 0xbc4093c1b70342 0x1c0638105023a 0xb6430e40c780c2 0x240410b8887064a) (w 0x41617d86b90456 0x172417783930e05 0x920a2c1b702f6 0x41656081050dea)))) (q (q (q (w 0xc2c02b82a70621 0x42c03e82d10166 0xefc19788170152 0xbec35786ad019e) (w 0x212059c1a1017a 0x85411c835701c6 0xbbc006827f0426 0x152428685c900ce)) (q (w 0x6dc0d0816902f6 0x2ce08280b3010b 0x4e40c982130661 0xe3c07083bf0cd6) (w 0x51437a830d0e02 0x2b0440081b70772 0x416059816908aa 0x414042c0851001))) (q (q (w 0x13b403080c70166 0x69422f40618016 0xdec030814d109e 0x52426e877e818f) (w 0x14e42e48529024a 0x5a40bd84fd0b7e 0x2404109821501ba 0x1ac435c822b032e)) (q (w 0x1c21084550cb6 0x42c37a800e8217 0x31c059844307fa 0x2c276806102b2) (w 0xaa41de8630801f 0x9641bd86f5062a 0x472063c00f1002 0x13b400780c7020a))))) (q (q (q (q (w 0x254476400f8016 0xd72063c00f158a 0xd5c177823901c6 0x9fc109821500ce) (w 0x342a4850d0b92 0x684047816902f6 0x1840ac8801036e 0x2c27680c7001e)) (q (w 0x3c1d682f0801b 0x19c27680b280cf 0x3f2033c00d0016 0xcbc27383a5094a) (w 0x16342e48259077e 0x5f40bd80af0bba 0x23e0db81a101ba 0x172417284a508ed))) (q (q (w 0x23c37c817b024e 0x184003814d05e2 0x19c006800f0342 0x13b4033800f010a) (w 0x3600584ef0016 0x3da007c33b098d 0xd14007839707d2 0x492030c407072a)) (q (w 0xc842df837d03f2 0x4ec1318267042a 0x65c480822b01ba 0x108432d86b90d5a) (w 0xefc0754067800e 0x1bd41eb866b0e06 0x19c06e85dd04b2 0x184031801b1582)))) (q (q (q (w 0x1c005840706c2 0x2164008067801a 0xe5c23c814d0b11 0x56c0728025040e) (w 0xf5c0628213042a 0x17742868259071e 0x115406e81690ab6 0x2c0428407068a)) (q (w 0xdc2042c00d000e 0x6440c982130a0a 0xe3c06283d70cd6 0xee418682590dea) (w 0x156c2c885dd1482 0x18c00d8ac101ba 0x1c0068067010a 0x3da033c00b09de))) (q (q (w 0x10e2007c00f091a 0x3c03040858922 0xf32007c407072a 0x2f400680070dd2) (w 0x18600584ef00ce 0x112c0ba80ed0109 0xf0c15782e101ee 0x101c1cd4085880e)) (q (w 0x740078061010a 0x7c4003800b00ce 0x1e00584ed001a 0xc9416883ef0bf9) (w 0x1adc35c86af08ba 0x2e12085b5155e 0x130c1ea83210401 0x1e8c10e400d958e)))))) (q (q (q (q (q (w 0xdc23881370612 0x5ec43081f11002 0x1ae435b8aaf0d6a 0x464238400f800e) (w 0x18600381f1006e 0x19e03e808b0319 0x10a41a7805706d5 0xdda042c007006e)) (q (w 0x12b2045c4b105a2 0x9042da83ff001a 0x5ec2e481b705de 0x16ac06e855b014a) (w 0xafa006c2250752 0x14141a387590586 0x12c42568213042a 0xffc062813d061a))) (q (q (w 0x19ac394838f0dc2 0x3742c8855b001a 0x172417782410b6a 0x1524042822502f6) (w 0x1c0db806702d2 0x22c2ea400d801e 0x341fb87f11576 0x16d40bd85c900ce)) (q (w 0x3c0db80070482 0x170403e8418801b 0x9645638a191206 0x19e007800d064a) (w 0x55c37080270305 0x18411281f100ce 0x1cc40078007001a 0x3c0068061044a)))) (q (q (q (w 0x3600382410b6a 0x2dc03e805700ed 0xb2425580bd0172 0x3600680bd05e2) (w 0x240a007c0070519 0x1c0b4850d0266 0x13bc0074027836e 0x1aa2006c00d001f)) (q (w 0xb4417e8023060a 0x20ac22e8081054e 0x2abc35b86b90206 0x21840b485390d6a) (w 0x1c12085b502f6 0x1bd43974061801a 0x184006800700cf 0x2060db835a80ef))) (q (q (w 0x96408182c10341 0x19a4393807701c2 0x1840db82ef0102 0x152428685c9001a) (w 0x1c0b4817b0a72 0x95c4f68654801b 0x10840048027103a 0x18623486068013)) (q (w 0x1de05e81090721 0x229c19140818062 0xc44ef835e810b 0x63c0d181370312) (w 0x940db838f0e02 0x13bc004408b810a 0x21600680850116 0x216042800f07a1))))) (q (q (q (q (w 0x492045c0e304b9 0x84c047c47b04ce 0x1ae40cb876b1202 0x34210865b0d6e) (w 0x21406e85bf0ab6 0xe4c397400d800e 0x5ec2e481b705de 0x21400681b706b6)) (q (w 0xbc2fe400d800e 0x123c3c480cf1482 0x229c006802f8d5e 0x341ad82ea815f) (w 0x2bc0db8085000e 0xd24262400d801e 0xf1413280a1010b 0xcd413188ab0ba6))) (q (q (w 0x229c358865b0d5e 0x1ae406e855b014a 0x29600680070d6e 0x84c13385bf0249) (w 0x65c115890101ba 0xb7c0e780a0815f 0xc8418e82150bba 0x11ec115890101ba)) (q (w 0x15c1c2834e8167 0x229c01780a4818f 0x20406380b8805f 0x1c42052c0bd000e) (w 0xdf40f6403f807e 0x242063c29706fe 0x17741eb838f0752 0x84c012825901ba)))) (q (q (q (w 0xbc0068259055a 0xfc418f4091800e 0x33e175802504b2 0x9ec0d1805700c1) (w 0x84c0d9878502be 0x1c2438883f7058a 0x3742ad80cf0cc6 0x322030c1a105d6)) (q (w 0x33c01740e18202 0x18401f8091000e 0x34003809105d6 0x193a006c00f005e) (w 0x382007c60d0186 0xb4194402f80ba 0x824301890903e6 0xb610981690a72))) (q (q (w 0x3540db827f0c05 0x1af412c8026807f 0x18600684ed004f 0x32048c4f10019) (w 0x64c0dd40cf8486 0x41c145811704c6 0x5a42a480dd0ab6 0x7a4063801a81ab)) (q (w 0x93427287070792 0x66c29085cf010a 0x85423e82710c26 0x19bc38a82d70426) (w 0x9641eb838f018a 0x156c03084090e66 0x33c00380dd0bba 0x31e048800d09da))))))) (q (q (q (q (q (q (w 0x1f406b83b70549 0x28bc38a863503ea 0xc5406287010db6 0x10240f4801b04b2) (w 0x156c399814100c2 0x31c067800701ba 0x34c075801a80c3 0x19bc2b587e30e0e)) (q (w 0x9641eb86db0e2a 0x3742ee855b00c2 0x33c00381690a1a 0x13c400684ed018e) (w 0x11f45524061801a 0x1524052c0a5103a 0x8a2063c06102d2 0x1cb40d080bd0206))) (q (q (w 0x9641eb82db0506 0x3742ee86bd018e 0x13b4030800705d6 0x18600684f1001a) (w 0x139438383bb05d1 0x31e06e85dd049a 0x184c2e7819b0a41 0x9c4063847d010a)) (q (w 0x19bc16b8213042a 0xf5c1c780c50e2a 0x3742ee855b04b2 0x13c403086bd0012) (w 0xb440de4009801a 0x148c0198403060e 0x1b6c01689090dca 0x9641c780c500e6)))) (q (q (q (w 0x50401387230cde 0x143403084210d7a 0x3742ad873302d2 0x292004c009000e) (w 0x5a4004854909e2 0xbc01d4027801a 0x28bc2918403002e 0x242414181910326)) (q (w 0xb6c12c8073007e 0x1af4391866f149a 0x1524030842105d6 0x68400381690a1a) (w 0x13b404880270012 0x8442654007801a 0x1c2cd842b14fa 0x1a541df8ac68013))) (q (q (w 0x1c34686a10d2e 0x5e003859a801b 0x17ea013c06b025d 0x1a84171832507de) (w 0xb60038697001a 0xbe110816301bd 0x2e425d842b044e 0x2401b802d00d6)) (q (w 0x82425a88e0805b 0x1e0c25d807d110e 0x4fa01dc03700e2 0xec21a403f80d6) (w 0x5c01f802d0016 0xe64416800c8017 0x1a5c48680070016 0xba006c0070d42))))) (q (q (q (q (w 0x14421582c90976 0x10d2016c03700d6 0x3401f802d00de 0x3a2005c0090016) (w 0x10bc0c581670442 0xdc00b81130196 0x2e2004c0090016 0x2f4040800b80d6)) (q (w 0x26003800903aa 0x16342ee83e300f1 0x5a40be80dd0a1a 0x1ac2aa803f001b) (w 0x13bc00b80370012 0x4a41ed402d8012 0x10ac389804d10e6 0x10a4436802d09de))) (q (q (w 0x2400b803700d6 0xb601b800a8013 0x52013c037004d 0x6b401e4015826e) (w 0x4443980df0042 0x12c1c68087041e 0x3dc214802d0856 0xdc03582ff0562)) (q (w 0xcbc00a823c8023 0x21c44385c10e0e 0x6c035842900fa 0x5c20583690d7a) (w 0xa843fe82cc802b 0x4421582b1009a 0xdc004801505fe 0x13c400b806b0852)))) (q (q (q (w 0x21c1d340118012 0xfc15e87830856 0x13b401b80170022 0x15d415e40118012) (w 0x78408682ec802b 0x10a4215804d0e26 0x52010c03700d6 0xdc0048021007e)) (q (w 0x5a004c0170022 0x262578009004e 0x1c43c1804b05e5 0x28a403e89aa8023) (w 0x6c18382d10e0e 0x163420584430022 0x46004801702fa 0x217400ac06b023d))) (q (q (w 0x5a400880230066 0xbca008c009002e 0x5c004806b0396 0x2f422040118022) (w 0x2400b80110043 0x9e37a86a08023 0x24003868d03aa 0xbe03386b6805b)) (q (w 0x195401dc087130d 0x1af439b81971182 0xf653e80090e2a 0x50c35880ff0d69) (w 0xbc0eb815d0efa 0x217403482d30552 0xf40118033013e 0x240b485390022)))))) (q (q (q (q (q (w 0x8c01981e6805f 0x2e05e800a807b 0x2c01989d7001d 0x2c017400f817a) (w 0x275c31e400b805a 0xcc01e85fd0186 0x14e405e800f0016 0x44016802f02d2)) (q (w 0x5841fa400b8012 0x19cc17c83c100fe 0x5f42cb851b04ae 0x1954007c0dd0ab6) (w 0x19bc38380870023 0x172a016c0010e46 0xb438a402f8422 0x13c400b86bd105a))) (q (q (w 0x65408f403d8016 0x240168613158a 0x8c35e801702d2 0x5201fc03d0066) (w 0xfc2788607032a 0x5a401e80230066 0x5600b800b0012 0x8c01989f30ef9)) (q (w 0x1ccc1d088571356 0xf60b48539005a 0x8bc12c84810241 0x50418382d108c2) (w 0x5a4387870d0e12 0x1c27882410b6a 0x5435e803d0016 0xdba01fc009002e)))) (q (q (q (w 0x654034404b8916 0x12a028ca4d0c26 0xfc011803309e2 0x5c00586bd007a) (w 0xb2a00ac009002a 0x754278803d80d6 0x2e003800b002a 0x8ac29c82530009)) (q (w 0x160cb81691202 0x226442c843314f5 0x24221806b012a 0x7c02940158016) (w 0x7dc06f88730462 0x44405a897100ea 0x153453d890f009a 0xadc2b78071117a))) (q (q (w 0x275a00fc0150016 0x163403d403f81a2 0xfc0ee879d0097 0x9640fe836d00ca) (w 0x19bc38a875d065e 0x7c00d86bd0e0e 0x115421082fb002a 0x2a00fc00b002e)) (q (w 0x5c00f803f8566 0x14e4028401f89e6 0x26ac0b480230066 0x7c00483a110ae) (w 0x8c4d54053802e 0x14e4043897500a2 0x1c1c00781690caa 0x14c35e87230cde))))) (q (q (q (q (w 0x1c5400b801f0012 0x1e7402581d0801f 0x1c1c035816f0caa 0x96439b803f002a) (w 0x240b5801b0dea 0x1a9400586bd001e 0x1411a4015800e 0x1c8c3378015149a)) (q (w 0x108400480070d7a 0x18d2002c00f0016 0x1eac05f80330e8a 0x75405e89d70caa) (w 0x23a002c007000a 0x9c346400b83ae 0x56004800f800e 0x84401189451355))) (q (q (w 0x5a40cb822b023e 0x54004806b004a 0xf2004c00509da 0x2400381d509de) (w 0x253452e4005800a 0x254456380311136 0x2600283171482 0x9200ac06508d1)) (q (w 0x91c38a80098012 0x2600380090d2e 0x2400283b90d51 0x245608025062e) (w 0x7e00282228013 0x11430983130ca9 0x7e00f80090136 0x7c013c06b0861)))) (q (q (q (w 0x17d200fc0170012 0x1af4145828f0346 0x5bc108808d06aa 0xaec218890f009a) (w 0x158c00b800900e2 0x14ca01ec00502d2 0x144ee403f800a 0xf7437240458862)) (q (w 0xf400d804500ae 0x2400f817d0b0a 0x242778025000a 0x221c01782ac803f) (w 0x7c004816f005f 0x3e007801f802e 0x110201ec0db0f4d 0x2400f800f01b6))) (q (q (w 0xfc37a801e801f 0xfc1c786b8807f 0x3e00f800f10ba 0x221c06e855b04f1) (w 0x2400b800f02de 0x3e06c89428013 0x1c52004c0090049 0x9c0ea401f94fa)) (q (w 0xfe00f80070012 0x1c004802103a9 0x5bc3d54021807e 0xe0b78002807f) (w 0x754010803f003d 0x1d1200fc0070012 0x8605e80050072 0x133201fc0870f3d))))))))) (q (q (q (q (q (q (q (q (w 0xf1a00ac0bd002a 0x1d14011881b01f6 0x1ea400381d5017a 0x543cf800902fe) (w 0x1c00481d5043e 0x87c0068042802b 0x75400f8015007a 0xcca006c0070012)) (q (w 0x3e0078211110e 0x1ccc03c814114ed 0x65c00780ab04ee 0xf40068027043e) (w 0x1c00481d5002a 0x3e4eb8a0e801b 0x1c00481d5017a 0x44c40d4015801a))) (q (q (w 0x75400f8021017a 0x7e0068009000e 0x1c0ea80030029 0x9400f800d0012) (w 0x3611389428007 0x2f4006821f0f3d 0x754006c0bd001e 0x2400184ef000e)) (q (w 0x862004c4f10007 0x3e1c780c50322 0x126200ac30d050d 0x1af200fc09500d6) (w 0x7c38a8021805a 0x1c1a5401f802e 0x143e94027800a 0x3a00fc01f005b)))) (q (q (q (w 0x19bc37286350436 0x165c1de86bd0e46 0x1406e855b136a 0x1eb41a88612801f) (w 0x3742ad8715001e 0x7e00f800f800a 0x5a01ec0050f59 0x7e00f87150042)) (q (w 0x1a92010c0750461 0x1c018847f0226 0x119c46940458006 0x3e41d884450892) (w 0xc24d806b06c6 0x8440d404b8226 0x10dc1a1837506c6 0x234c21d847500e2))) (q (q (w 0x9c089804b081a 0xc00f8005008a 0x8606b87a6803f 0x181a007c00f003d) (w 0x1c1a013c6af067e 0x46391866f0022 0x3c00b821f0d7a 0x1405640458e2a)) (q (w 0x12e00b801f000b 0x3c02580110079 0x7c0228027008a 0x752007c00309e2) (w 0x39c05e800713ae 0x3c00184f10023 0x1c00781d5000a 0x1c54054853c800b))))) (q (q (q (q (w 0x283c0d080210b82 0x2f43cf89e300fa 0x14007800703aa 0x248431640058012) (w 0x12004c6210c4a 0xb2002c00309da 0xbc007c017043e 0xc2788017000a)) (q (w 0x221c51782ea802f 0x278c03e84410dd2 0x44007879f0f12 0x5c0ea8005017a) (w 0x13b400184f1000e 0x1611980038006 0x102c00182e30849 0x1e00182e3070e))) (q (q (w 0x1cca007c4850005 0x13c1734011845e 0xa00bc003049e 0x53c001401f84d6) (w 0x9e0a880028043 0xa016c1cd0005 0x224001402f812e 0x1160498002807b)) (q (w 0xa025c24b0005 0x93c001404d8492 0x6600c800280a3 0xa029c1c70005) (w 0x225c00140618f92 0x19e25e800280cb 0xa037c6190005 0x257c00140718c46)))) (q (q (q (w 0x1d6519800280e7 0xa03dc7d10005 0x108c001407f8c6e 0x2160a580028103) (w 0xa043c5710005 0x140a440898e82 0x23e33c8002811b 0xa048c43d0005)) (q (w 0x111c001409390d2 0x25e53c8002812b 0xa04dc9cb0005 0x70c001409f865a) (w 0x2a63c88002814b 0xa055c4510005 0x116c00140b988a6 0x30e0ec8002817f))) (q (q (w 0xa062c1e50005 0x1f7400140c7940a 0x33e22b80028197 0xa04cc0990005) (w 0x22c400140d1934e 0x36609a800281af 0xa06fc3390005 0x125400140e18946)) (q (w 0x396142800281c7 0xa073c5090005 0x1d5400140e9925e 0x3b60d3800281d7) (w 0xa07bc49d0005 0x4c400140fd8372 0x406136800281ff 0xa081c12d0005)))))) (q (q (q (q (q (w 0xa4400141058332 0xe2d380028213 0x3e2002c00501a9 0x216074808507f2) (w 0x3e444e84590409 0x3a4028804f0762 0x9441e540d581da 0x4dc013864681d3)) (q (w 0xc7423d81ce81db 0x42e34c86a10d3e 0x1e2040c40b0101 0x28c071410d84d2) (w 0x13c023877b016a 0xbc06280c3017e 0x4dc008872c8147 0xc1c16884f301aa))) (q (q (w 0x102c051802f006e 0xb9c1cf811a8023 0x102c051802f0022 0x20401b80de8023) (w 0x3dc00884350147 0x1ccc16a8272817f 0x6c3728707065e 0x61a061c0f70146)) (q (w 0x1b5c15586eb065e 0x1a5c38686f90e1e 0x5ec3dd85c90186 0x44051801b017e) (w 0x25e416b401181ee 0x4403f8251073e 0x166c02280dd0ab6 0x2f41e640118e2a)))) (q (q (q (w 0x1c5402280008147 0x212c0e440118022 0x5fc15285b90de2 0x4dc4c0844f0036) (w 0x102407b841f008e 0xc1c1688057000e 0xbc2148049006e 0x31427689e6800f)) (q (w 0x44013800f0816 0x1ce40084027805e 0xbc0638499017f 0x189a003c007004e) (w 0x21c02f825100aa 0x61a061c02f0852 0x4dc1ef82e7064e 0x1a5c01780170fe2))) (q (q (w 0x6c36b82ab0e1e 0x3dc0be85850e1a 0x3161288334802f 0x5c276807f0e22) (w 0x198c384802f0022 0x1a5c06180270e1e 0x41415e4007800e 0x3a00bc0f7006e)) (q (w 0x2fa007c0170102 0x2ec0188007002e 0x2fe1c08122804f 0x9c02b805f0011) (w 0x5c05f817d0b0a 0x2607b801b000e 0x9425f829314c5 0x944276802d096e))))) (q (q (q (q (w 0x1024008800900fe 0x1140038017001e 0x1c02280168013 0xb0c195819c802f) (w 0x15ec2c6805d00b6 0x5f43f883110302 0x20419781fb0e1e 0x1be433187090d2e)) (q (w 0x9e38686d70556 0x3c02580c50e1d 0x3b438886630e12 0x3dc00d802709da) (w 0x1c00480170022 0x1642a88164801f 0x3c03e803d0b82 0x5f406e858d0bba))) (q (q (w 0x1be400b84ed01da 0x28c00880070012 0x84404d4007808a 0x9440494009855a) (w 0x3402280070012 0xeca003c011000e 0x12a004c3cf066e 0x6a006c251026e)) (q (w 0x944083400f948e 0x1a9406081b1009a 0x1524032897f001e 0x1c07b81690ac6) (w 0xe7c05b400f808a 0x13bc022800f017a 0x6140394007800e 0x144003806b0176)))) (q (q (q (w 0x1e022800700a6 0xf64300829f0c09 0x212007c60d01ca 0x5cc2504011873e) (w 0x9e1288300802f 0x9bc279839f0075 0x1c00c80fd00fe 0xdc1f6804a805b)) (q (w 0x4601680108077 0x1cda016c0490851 0x55405a4049869a 0x7bc0418049017a) (w 0x3f405284f304a2 0x1c00880ef01e6 0xc40484011808a 0xec32180108093))) (q (q (w 0x3fc0248019008a 0x21a01dc00701ee 0xdc214818b01d2 0xe444a88007021e) (w 0x6a403f826f13da 0xec00884ef01f2 0x2ea024c019000e 0x3a018c03102aa)) (q (w 0x16e406e85dd0346 0x3e018802502fe 0xc605e8147141d 0xb4128800f0412) (w 0x132405283fd0206 0x124077806f06ca 0x40400884ef026e 0xec03380070076))))))) (q (q (q (q (q (q (w 0xe7c1bc400f808a 0x13b407b80ff0032 0xa008c00f000e 0xdc15c829b002e) (w 0x45422481ab07f6 0xd407b801901f2 0x3c003801109da 0x5c0228066802f)) (q (w 0x11f43ea40178022 0x944156897f0e2a 0x7140f784b9005a 0x5c07780a509e2) (w 0xc4007801109da 0x4427880a5003e 0x11400b80ef001e 0x25401b83e6801f))) (q (q (w 0x3fc00c8045085e 0x1c007811301ee 0x1e003800f0082 0x77c046400f82e2) (w 0x1dac10a85bd02ba 0x1a2008c1971202 0x240200bc17f0f52 0x158c0cb876b0016)) (q (w 0x6606e85bf02d2 0x8ac48085bf0015 0x7e36f800b81ba 0x64c10c88ab020d) (w 0x164400ac0150322 0xfac38e402d8ab6 0x2aa018c413082a 0x1c1a01ac00700a6)))) (q (q (q (w 0x5a01bc715152a 0x8c00b403b832e 0x14c40d780b08083 0x3ac167804c8093) (w 0x1260cb804880b3 0x12c06881370081 0x65c480804184a2 0x10602082088097)) (q (w 0x85c31887650c29 0x12c003405d8ed2 0x29a025c045004a 0x2d40308013019a) (w 0x1140258065817a 0x25c01c807a80cf 0x196022806480d3 0x1882039c4ed00cd))) (q (q (w 0x195203dca09052a 0x25fc3ea80d30256 0x154203ec1690ac6 0x1a403e407f81a6) (w 0x1f42a882ac80fb 0x1b405d803901a6 0x35a03ec06912fe 0x41c3bd8251009e)) (q (w 0x5a405085630776 0x1cc03e88c712fe 0x6c07a800700d2 0x1a4039807d118e) (w 0xc9c3bd404f800e 0x1c52034c3bb07c2 0x2a2027c073009e 0x24c03580ad03c6))))) (q (q (q (q (w 0x13e027800700a6 0x9e02f80270111 0x2ec0ca80330c25 0x1c03980270082) (w 0x4245405f809e 0x3e407088d3002e 0x78c02881370042 0x24c02980230066)) (q (w 0x1c276806b0176 0x17c027803500ce 0xcc03b4001808a 0x200bc0bd016e) (w 0x13bc013400180ca 0x406d80b5004f 0x2ec01380008067 0x9e00380330072))) (q (q (w 0xce00080db0b15 0xcc03580390175 0x25f2013c007004e 0x2ad4020403381b6) (w 0x9c0008033000e 0x13c401d8352804f 0x8c0038051026e 0x2d405b8001008e)) (q (w 0x60228027017a 0x186a013c40701cd 0x5634c8697002a 0x155c064853f0059) (w 0xa2c0c880048067 0x1a8c047890e806b 0xe600081cb080e 0x1201dc3170211)))) (q (q (q (w 0x22da002c05504ce 0xea016c0dd005a 0x4031403b8002 0x1e7c01e80b88083) (w 0xb3a027c001000e 0x2ec02680510046 0x10426f4023800e 0x1c2020c06d0002)) (q (w 0x1a026c001080e 0x33400940498092 0x3ac09b804900a3 0x16f2024c0d704a2) (w 0x1a5c058821706ce 0x3ac09b80490c4e 0x11e02b8047000e 0x92019c2170065))) (q (q (w 0x1d2434b4025808e 0x8c0d883170c4e 0x2f400d8007032e 0xca011c02f016a) (w 0x1c7433583a31072 0x8c35087110c62 0x1c01280b5017a 0x179a011c02f0036)) (q (w 0x1b8402d80cd06b2 0x1b5c31086910f7e 0x1c017804d0046 0x18e2012c0410036) (w 0x1f2c07c829b089a 0xa64203806f0042 0x2c40df4021880e 0x1c18b86270d2e)))))) (q (q (q (q (q (w 0xcc18b83f28067 0xe8c0e987028067 0x1c44318871d0cd6 0xce00380330d42) (w 0xcc36b87bf02d9 0x10400d80250042 0x9a010c0070002 0x14400740258002)) (q (w 0x3e01080250e2a 0xeec2e0802f0679 0x181c06985510f36 0x1c01d870f0636) (w 0x3c0008109003a 0x34c52e852c8043 0x179c2ae87c11062 0x8436b86210d22))) (q (q (w 0x4084801d001e 0x2c3874021800e 0x7a013c1970cc6 0x65c01383170cba) (w 0x1c74335802c803f 0x1b8435087110c62 0x10840118032805b 0x3c027802d003e)) (q (w 0x7e010801b000e 0x197436b80b30dbd 0xb42cd801f0db2 0x3c0038001009e) (w 0x7e01782a4801f 0x1a5c05882170009 0x1c33187090c4e 0x13b400740058002)))) (q (q (q (w 0x1f54069810c801f 0x8403f87da8043 0x3c4bf801d055a 0x1a41fa401d800e) (w 0x231c00d871500a2 0x5f42c280dd0b22 0x86007801d004a 0x196434880150515)) (q (w 0x156c4bf802103aa 0x1c00780dd0b22 0x3742c88036802b 0x15b4066823a8043) (w 0x6c4bf80210026 0x940b48549118e 0x54003800f003a 0x291c0af40138b36))) (q (q (w 0xab412880d70362 0x13c007897f0036 0x842cd801d0026 0x744638013009e) (w 0xa402c400f801e 0x1ec06481b10f66 0x4e01780070182 0x561d1805b12dd)) (q (w 0x4a00ec4ef001d 0x217400a82750f6e 0x362009c00712fe 0x36c06580159276) (w 0x6c01780090026 0x7401280010546 0x4e00784f1001e 0x4003804302e1))))) (q (q (q (q (w 0x4c00e800f09e2 0x32c00480148027 0x2605e8001005e 0x5a42a48a110191) (w 0x18d400381a100b6 0x4c004804312fe 0x166c00e800f0002 0x4e00380cf0013)) (q (w 0x23bc3f7825b00e9 0x8ac1a9401584a2 0x744bf800f000e 0x1e404e80148043) (w 0xc3c128809f04ee 0x5f42ad858d06a6 0x3c01080bd01ba 0x25fc00980070012))) (q (q (w 0x2600784f1003a 0x72c00380450155 0x1ac179400f8002 0x400381cb0072) (w 0xd82004c009001e 0x185c005400f880e 0x2a340cb8027075e 0x2e00d84211386)) (q (w 0x3ec25b84d10d75 0x65c42085570362 0x4e0008407000e 0x5654683410e21) (w 0xa5a009c05b0025 0x4ec24182151156 0x1894057822b1202 0x4c31486170c4e)))) (q (q (q (w 0x1084003800f002a 0x3e000801b09da 0x8ac388801f0029 0x4e003821700b6) (w 0x185c31880190c5d 0x1084007800b0026 0x1bdc00d84ed09de 0xbec04c859b000e)) (q (w 0xa005c0010012 0x4156800384a2 0x417d809912fe 0x18c2005c0090016) (w 0x3c410b82130022 0x22c01e897505a6 0x16fc29c805d0062 0x115406e81690ab6))) (q (q (w 0x417d80990b36 0x13bc004800b000e 0xbc05c400f89da 0x460078001000e) (w 0x2174154800d0489 0xf44ba84ef01e2 0x13b417d809900ba 0x2406e855b0002)) (q (w 0x42a006c00b000e 0x14105843f0406 0xcd447e83eb1156 0x1a7c350821b08f6) (w 0x3430d869d0d2a 0x177429c80310116 0x26406e81690b7e 0x4276800705f6)))))))) (q (q (q (w 0x3c004800b0022 0x19bc5088034800b 0x25fc00080070e46 0x2417d8099000a) (w 0x18ea005c00b0002 0xab42fd82690056 0x144bf800b0e7e 0x2417d8099000e)) (q (w 0xfc00b40058002 0x2400284ef0017 0x2f40228074801b 0x13c41a9400f800a) (w 0x156c0078251061e 0x2c006897f01ba 0x2417d8099000a 0x184002c001000e))) (q (w 0x1604b80048013 0x3742ad80030db5 0x13b40028001000e 0x2f400440018096) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h32 h40 h55 h59 h60 h61 h62 h67 h69 h73 h79 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564807 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z1367 u59 59),Z2511,Z3906⟩,⟨Z638,(R u32 Z1620 32),(R u62 Z2762 62),Z4027⟩,⟨Z934,Z1997,Z3325,Z4128⟩,⟨(R Z1155 u55 55),Z2230,Z3719,(R Z1155 u55 55)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1424,Z2594,Z3928⟩,⟨Z695,(R u98 Z1739 98),(R (R Z2908 u104 104) u119 119),Z4046⟩,⟨(R u18 Z981 18),(R u40 Z2028 40),Z3491,Z4147⟩,⟨(R u32 Z1200 32),Z2276,Z3774,(R u32 Z1200 32)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1481,Z2654,Z3949⟩,⟨Z790,(R u34 Z1802 34),(R u62 Z2971 62),Z4081⟩,⟨Z1038,(R u73 Z2106 73),Z3574,Z1038⟩,⟨(R u73 Z1267 73),Z2333,Z3829,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 Z541 73),(R u32 Z1512 32),(R (R Z2724 u55 55) u61 61),Z3997⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4110⟩,⟨(R u18 Z1088 18),Z2170,Z3618,(R u18 Z1088 18)⟩,⟨(R u82 Z1316 82),(R u63 Z2385 63),Z3875,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1389 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3911⟩,⟨(R u79 Z647 79),(R (R u32 Z1630 32) u64 64),Z2782,Z4031⟩,⟨Z940,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3335,Z4133⟩,⟨(R (R Z1179 u95 95) u119 119),Z2250,Z3733,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z310,Z1436,(R (R Z2619 u55 55) u59 59),Z3932⟩,⟨Z722,Z1751,Z2932,Z4053⟩,⟨(R u82 Z998 82),Z2065,Z3498,Z4154⟩,⟨Z1214,(R Z2300 u61 61),Z3789,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1496 u95 95) u125 125),Z2680,Z3953⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),Z2995,Z4091⟩,⟨Z1048,(R u34 Z2131 34),Z3579,Z1048⟩,⟨Z1274,(R u62 Z2343 62),Z3837,Z1274⟩⟩,⟨⟨Z548,(R u62 (R u32 Z1516 32) 62),Z2736,Z4007⟩,⟨(R u18 Z891 18),(R (R Z1903 u69 69) u97 97),(R u63 Z3246 63),Z4115⟩,⟨(R u82 Z1107 82),(R Z2195 u59 59),Z3637,(R u82 Z1107 82)⟩,⟨(R u82 Z1328 82),(R u63 Z2396 63),Z3882,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1394,(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R Z2805 u126 126),Z4038⟩,⟨Z952,(R u40 Z2016 40),Z3384,Z4137⟩,⟨(R u32 Z1184 32),Z2255,Z3758,(R u32 Z1184 32)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1446 u96 96),Z2630,Z3936⟩,⟨(R u79 Z761 79),Z1777,(R (R Z2938 u59 59) u61 61),Z4057⟩,⟨(R u82 Z1009 82),Z2091,Z3536,Z4159⟩,⟨Z1235,(R (R Z2323 u111 111) u125 125),Z3800,Z1235⟩⟩,⟨⟨(R u73 Z455 73),Z1500,Z2697,Z3957⟩,⟨(R u79 Z804 79),Z1852,(R u128 Z3108 128),(R Z4099 u60 60)⟩,⟨Z1064,(R u98 Z2145 98),Z3593,Z1064⟩,⟨(R u18 Z1290 18),Z2357,Z3848,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z557 79),(R u63 (R u32 Z1557 32) 63),(R Z2749 u119 119),Z4017⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1918 34) 40),(R u128 (R u127 Z3298 127) 128),Z4119⟩,⟨(R u82 Z1115 82),Z2211,Z3661,(R u82 Z1115 82)⟩,⟨Z1341,(R u40 Z2450 40),Z3886,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u32 Z1406 32),(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨(R u73 Z663 73),(R u34 (R Z1729 u2 2) 34),(R u40 Z2878 40),Z4042⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 Z2020 40),Z3451,Z4143⟩,⟨Z1192,Z2259,Z3763,Z1192⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1469 u61 61),(R (R Z2645 u119 119) u123 123),Z3943⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z1794 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),Z4061⟩,⟨Z1025,(R u73 Z2097 73),Z3543,(R Z4165 u60 60)⟩,⟨(R Z1259 u9 9),(R (R Z2328 u111 111) u125 125),Z3806,(R Z1259 u9 9)⟩⟩,⟨⟨Z521,(R u62 (R u32 Z1504 32) 62),Z2710,Z3983⟩,⟨(R u79 Z810 79),Z1874,(R u128 Z3116 128),Z4106⟩,⟨Z1076,(R u98 Z2157 98),Z3613,Z1076⟩,⟨(R u18 Z1302 18),Z2368,Z3866,(R u18 Z1302 18)⟩⟩,⟨⟨Z612,(R u63 Z1568 63),Z2753,Z4023⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1948 98),Z3319,Z4124⟩,⟨Z1141,(R (R Z2222 u111 111) u123 123),Z3684,Z1141⟩,⟨Z1355,(R u128 Z2480 128),Z3900,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1369,Z2512,Z3907⟩,⟨(R (R Z639 u9 9) u15 15),(R u32 Z1623 32),(R u62 Z2767 62),Z4028⟩,⟨Z935,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3327,Z4129⟩,⟨Z1156,Z2236,Z3721,Z1156⟩⟩,⟨⟨Z300,Z1428,Z2598,Z3929⟩,⟨Z713,(R u98 Z1740 98),Z2912,Z4047⟩,⟨(R u18 Z983 18),(R u40 Z2029 40),Z3493,(R Z4149 u60 60)⟩,⟨(R u32 Z1202 32),Z2281,Z3784,(R u32 Z1202 32)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1490,(R Z2671 u60 60),Z3950⟩,⟨(R u32 Z791 32),(R u40 (R u34 Z1810 34) 40),(R u62 Z2972 62),Z4083⟩,⟨Z1039,(R u73 Z2109 73),Z3575,Z1039⟩,⟨Z1268,(R u62 Z2339 62),Z3830,Z1268⟩⟩,⟨⟨(R u73 Z542 73),(R u62 (R u32 Z1513 32) 62),(R (R Z2726 u55 55) u61 61),Z3999⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4111⟩,⟨(R u18 Z1089 18),Z2172,Z3619,(R u18 Z1089 18)⟩,⟨(R u82 Z1319 82),(R u63 Z2388 63),Z3879,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1390 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3912⟩,⟨(R u79 Z648 79),(R (R u32 Z1631 32) u64 64),Z2783,(R Z4032 u60 60)⟩,⟨Z941,(R (R Z2010 u111 111) u119 119),Z3337,Z4134⟩,⟨(R (R Z1180 u95 95) u119 119),Z2252,Z3735,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z316,Z1440,(R (R Z2620 u55 55) u59 59),Z3933⟩,⟨(R u79 Z751 79),Z1763,(R (R Z2933 u59 59) u61 61),Z4054⟩,⟨(R u82 Z999 82),Z2067,Z3517,Z4155⟩,⟨Z1215,(R Z2302 u61 61),Z3792,Z1215⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1497 u95 95) u125 125),Z2681,Z3954⟩,⟨Z795,(R u98 Z1829 98),Z3001,Z4093⟩,⟨Z1051,(R u34 Z2132 34),Z3582,Z1051⟩,⟨(R u73 Z1277 73),Z2344,Z3840,(R u73 Z1277 73)⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),Z1532,Z2745,Z4009⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1906 34) 40),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4116⟩,⟨(R u82 Z1108 82),(R Z2196 u59 59),Z3639,(R u82 Z1108 82)⟩,⟨(R u82 Z1329 82),(R u63 Z2399 63),Z3883,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),(R Z3916 u60 60)⟩,⟨(R u79 (R u73 Z656 73) 79),(R u34 (R u1 Z1668 1) 34),Z2859,Z4039⟩,⟨Z961,(R u40 Z2017 40),Z3441,Z4138⟩,⟨(R u32 Z1187 32),Z2256,Z3759,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z335 79),Z1447,Z2636,Z3937⟩,⟨(R (R u79 Z772 79) u111 111),Z1778,Z2946,Z4058⟩,⟨(R u82 Z1010 82),Z2093,Z3538,(R Z4160 u60 60)⟩,⟨Z1236,(R (R Z2325 u111 111) u125 125),Z3801,Z1236⟩⟩,⟨⟨(R u73 Z491 73),(R u32 Z1501 32),Z2699,Z3958⟩,⟨(R u79 Z805 79),Z1854,(R u128 Z3109 128),Z4103⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2148 98),Z3594,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1293 18),Z2359,Z3849,(R u18 Z1293 18)⟩⟩,⟨⟨Z568,(R u63 (R u32 Z1560 32) 63),(R (R Z2750 u119 119) u125 125),Z4018⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4120⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3670,(R u82 Z1120 82)⟩,⟨Z1343,(R u40 Z2453 40),Z3895,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u32 Z1411 32),(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z4043⟩,⟨(R (R Z969 u67 67) u81 81),(R u40 Z2021 40),Z3456,Z4144⟩,⟨(R u32 Z1196 32),Z2265,Z3764,(R u32 Z1196 32)⟩⟩,⟨⟨Z353,(R Z1470 u61 61),(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1795 u67 67) u97 97),(R Z2963 u125 125),Z4062⟩,⟨Z1027,(R u73 Z2100 73),Z3553,Z1027⟩,⟨(R Z1260 u9 9),Z2329,Z3813,(R Z1260 u9 9)⟩⟩,⟨⟨Z522,(R u62 Z1507 62),Z2719,Z3985⟩,⟨(R u79 Z812 79),Z1875,(R Z3121 u123 123),Z4107⟩,⟨(R u18 Z1077 18),(R u98 Z2158 98),Z3614,(R u18 Z1077 18)⟩,⟨(R u18 Z1303 18),Z2370,Z3868,(R u18 Z1303 18)⟩⟩,⟨⟨Z614,(R u63 Z1571 63),(R u62 Z2755 62),Z4024⟩,⟨Z917,Z1958,Z3321,Z4125⟩,⟨(R Z1151 u55 55),Z2223,Z3686,(R Z1151 u55 55)⟩,⟨(R Z1363 u59 59),(R (R Z2483 u104 104) u111 111),Z3901,(R Z1363 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1375,Z2513,Z3908⟩,⟨(R (R Z640 u9 9) u15 15),(R (R u32 Z1628 32) u64 64),(R u62 Z2768 62),Z4029⟩,⟨Z936,(R (R Z2006 u104 104) u111 111),Z3328,Z4130⟩,⟨Z1167,Z2241,Z3722,Z1167⟩⟩,⟨⟨Z303,Z1429,(R (R Z2615 u55 55) u59 59),Z3930⟩,⟨Z716,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2921,(R Z4048 u60 60)⟩,⟨(R u18 Z985 18),(R u40 Z2031 40),Z3495,(R Z4150 u60 60)⟩,⟨Z1211,(R Z2297 u61 61),Z3786,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1494 u95 95),(R Z2673 u60 60),Z3951⟩,⟨Z792,(R u40 (R u34 Z1811 34) 40),(R Z2989 u60 60),Z4085⟩,⟨Z1044,(R u34 Z2119 34),Z3577,Z1044⟩,⟨(R u73 Z1271 73),(R u62 Z2341 62),Z3833,(R u73 Z1271 73)⟩⟩,⟨⟨(R u79 Z544 79),(R u32 Z1514 32),Z2732,Z4002⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1900 u69 69) u97 97),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4112 u60 60)⟩,⟨(R u18 Z1095 18),(R Z2191 u59 59),Z3620,(R u18 Z1095 18)⟩,⟨(R u82 Z1323 82),(R u63 Z2390 63),Z3880,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1392 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3913⟩,⟨(R u73 Z650 73),(R (R u32 Z1632 32) u64 64),Z2789,Z4034⟩,⟨Z948,(R u40 Z2013 40),Z3339,Z4135⟩,⟨(R (R Z1181 u95 95) u119 119),Z2253,Z3739,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z319,(R Z1443 u96 96),Z2623,Z3934⟩,⟨(R u79 Z752 79),Z1764,(R (R Z2934 u59 59) u61 61),Z4055⟩,⟨(R u82 Z1000 82),Z2070,Z3521,(R Z4156 u60 60)⟩,⟨Z1218,Z2307,Z3794,Z1218⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1498 u125 125),Z2682,Z3955⟩,⟨(R u32 Z796 32),(R u98 Z1839 98),(R Z3016 u126 126),Z4095⟩,⟨Z1053,(R u34 Z2134 34),Z3589,Z1053⟩,⟨(R u73 Z1280 73),(R u62 Z2345 62),Z3841,(R u73 Z1280 73)⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),Z1534,(R (R Z2747 u119 119) u125 125),Z4011⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),(R u128 (R u127 Z3295 127) 128),Z4117⟩,⟨(R u82 Z1109 82),Z2198,Z3641,(R u82 Z1109 82)⟩,⟨(R u82 Z1331 82),Z2435,Z3884,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R u79 (R u73 Z657 73) 79),(R u34 (R u1 Z1669 1) 34),(R u40 Z2871 40),Z4040⟩,⟨(R (R Z964 u67 67) u81 81),(R u40 Z2018 40),Z3445,(R Z4139 u60 60)⟩,⟨(R u32 Z1190 32),Z2257,Z3760,(R u32 Z1190 32)⟩⟩,⟨⟨Z336,Z1455,(R (R Z2641 u119 119) u123 123),(R Z3938 u60 60)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1780,(R (R Z2959 u123 123) u125 125),Z4059⟩,⟨(R u82 Z1011 82),(R u73 Z2094 73),Z3539,Z4162⟩,⟨Z1242,(R (R Z2326 u111 111) u125 125),Z3803,Z1242⟩⟩,⟨⟨(R Z511 u66 66),(R u32 Z1502 32),Z2700,(R Z3959 u60 60)⟩,⟨(R u79 Z807 79),Z1866,(R u128 Z3110 128),Z4104⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2151 98),Z3595,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1297 18),Z2362,Z3854,(R u18 Z1297 18)⟩⟩,⟨⟨Z610,(R u63 (R u32 Z1562 32) 63),(R Z2751 u125 125),Z4020⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3317,Z4121⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z3682,Z1129⟩,⟨Z1344,(R Z2458 u64 64),Z3896,Z1344⟩⟩⟩,⟨⟨⟨Z289,(R Z1418 u60 60),(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨Z687,(R u98 Z1736 98),(R u128 Z2900 128),Z4044⟩,⟨(R u18 Z971 18),(R u40 Z2025 40),Z3488,Z4145⟩,⟨(R u32 Z1197 32),Z2269,Z3765,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z402 u104 104),(R Z1471 u61 61),Z2647,Z3945⟩,⟨Z777,(R (R Z1796 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),(R Z4063 u60 60)⟩,⟨Z1032,Z2102,Z3559,Z1032⟩,⟨Z1262,Z2330,Z3823,Z1262⟩⟩,⟨⟨Z532,(R u62 Z1509 62),(R (R Z2721 u55 55) u61 61),Z3993⟩,⟨Z814,Z1880,(R u62 Z3195 62),Z4108⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3615,(R u18 Z1081 18)⟩,⟨(R u18 Z1306 18),(R Z2376 u126 126),Z3873,(R u18 Z1306 18)⟩⟩,⟨⟨Z618,(R u32 Z1617 32),Z2757,Z4025⟩,⟨Z922,Z1971,Z3323,Z4126⟩,⟨(R Z1153 u55 55),Z2224,Z3716,(R Z1153 u55 55)⟩,⟨(R Z1364 u59 59),Z2488,Z3902,(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z1388 u95 95),Z2525,Z3909⟩,⟨(R u79 (R u73 Z645 73) 79),(R (R u32 Z1629 32) u64 64),Z2776,Z4030⟩,⟨Z937,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3333,(R Z4131 u60 60)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2249 u60 60),Z3725,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z306,Z1430,(R (R Z2616 u55 55) u59 59),Z3931⟩,⟨Z720,Z1746,Z2922,Z4051⟩,⟨(R u82 Z997 82),Z2064,Z3496,Z4153⟩,⟨Z1212,(R Z2299 u61 61),Z3787,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1495 u95 95) u125 125),Z2679,Z3952⟩,⟨(R u32 Z793 32),(R u98 Z1827 98),Z2994,Z4088⟩,⟨Z1046,(R u34 Z2125 34),Z3578,Z1046⟩,⟨(R u73 Z1273 73),Z2342,Z3835,(R u73 Z1273 73)⟩⟩,⟨⟨(R u79 Z545 79),(R u62 (R u32 Z1515 32) 62),Z2733,Z4005⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u69 69) u97 97),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4114⟩,⟨(R u82 Z1103 82),(R Z2193 u59 59),Z3632,(R u82 Z1103 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2394 63),Z3881,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1393 u95 95) u123 123),Z2541,Z3914⟩,⟨(R u73 Z651 73),(R u34 (R u1 Z1663 1) 34),(R Z2804 u126 126),Z4036⟩,⟨Z950,(R u40 Z2014 40),Z3341,Z4136⟩,⟨Z1182,Z2254,Z3756,Z1182⟩⟩,⟨⟨(R Z322 u15 15),(R Z1445 u96 96),Z2624,Z3935⟩,⟨(R u79 Z755 79),Z1769,(R (R Z2935 u59 59) u61 61),Z4056⟩,⟨(R u82 Z1007 82),Z2076,Z3525,Z4158⟩,⟨(R Z1234 u96 96),Z2311,Z3799,(R Z1234 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1499 u95 95) u125 125),Z2696,Z3956⟩,⟨(R u32 Z797 32),(R u98 Z1840 98),(R Z3017 u126 126),Z4097⟩,⟨Z1058,(R u34 Z2137 34),Z3591,Z1058⟩,⟨(R Z1283 u81 81),Z2356,Z3847,(R Z1283 u81 81)⟩⟩,⟨⟨(R u73 Z554 73),(R (R Z1552 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),(R Z4013 u60 60)⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),(R u128 (R u127 Z3296 127) 128),Z4118⟩,⟨(R u82 Z1113 82),Z2205,Z3651,(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),(R u40 Z2446 40),Z3885,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨(R u79 Z660 79),(R u34 Z1719 34),(R u40 Z2875 40),Z4041⟩,⟨(R (R Z966 u67 67) u81 81),(R u40 Z2019 40),Z3446,Z4142⟩,⟨(R u32 Z1191 32),Z2258,Z3762,(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z346 79),Z1464,(R (R Z2642 u119 119) u123 123),Z3941⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1789,(R (R Z2960 u123 123) u125 125),Z4060⟩,⟨Z1023,Z2096,Z3540,(R Z4163 u60 60)⟩,⟨Z1248,(R Z2327 u125 125),Z3805,Z1248⟩⟩,⟨⟨Z512,(R u32 Z1503 32),Z2706,Z3981⟩,⟨(R u79 Z808 79),Z1867,(R u128 Z3115 128),Z4105⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2154 98),Z3596,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),Z2364,Z3861,(R u18 Z1299 18)⟩⟩,⟨⟨Z611,(R u63 Z1566 63),(R (R Z2752 u119 119) u125 125),Z4022⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z3318,(R Z4122 u60 60)⟩,⟨Z1130,(R (R Z2221 u111 111) u123 123),Z3683,Z1130⟩,⟨Z1349,(R u128 Z2477 128),Z3898,Z1349⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1423,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z694,(R u98 Z1737 98),(R u128 Z2903 128),Z4045⟩,⟨(R u18 Z972 18),(R u40 Z2026 40),Z3489,Z4146⟩,⟨(R u32 Z1199 32),Z2275,Z3773,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z405 u104 104),(R Z1473 u61 61),Z2653,Z3947⟩,⟨(R u32 Z789 32),(R u40 (R u34 Z1800 34) 40),Z2965,Z4079⟩,⟨Z1037,(R u73 Z2103 73),Z3572,Z1037⟩,⟨(R u73 Z1264 73),(R u62 Z2332 62),Z3826,(R u73 Z1264 73)⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),(R u62 Z1510 62),(R (R Z2722 u55 55) u61 61),Z3995⟩,⟨(R Z829 u96 96),Z1881,(R u62 Z3197 62),Z4109⟩,⟨(R u18 Z1087 18),(R u98 Z2161 98),Z3617,(R u18 Z1087 18)⟩,⟨(R u18 Z1308 18),(R Z2381 u126 126),Z3874,(R u18 Z1308 18)⟩⟩,⟨⟨Z628,(R u32 Z1618 32),(R u62 Z2761 62),Z4026⟩,⟨Z924,(R Z1984 u55 55),Z3324,Z4127⟩,⟨(R Z1154 u55 55),Z2228,Z3718,(R Z1154 u55 55)⟩,⟨(R Z1366 u59 59),Z2499,Z3904,(R Z1366 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
