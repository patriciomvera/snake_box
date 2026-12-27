import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483076154) (lf 90119) (lf 90119)) (lf 133602945179827) (lf 14564368533) (lf 1056889)) (node (node (lf 10035389090457605750792) (lf 16241279082) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1414163272303001642) (lf 68725718605853) (lf 3211591)) (node (lf 51129237069845) (lf 127008023060679) (lf 136904835670185) (lf 3449251)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 68727329415221) (lf 868380))) (node (node (node (lf 4765048839) (lf 16241279043) (lf 4765048839) (lf 4765048839)) (lf 12416622771) (lf 12617996333166656798742) (lf 3522841)) (node (lf 12013756563) (lf 33539064504349) (lf 1859683) (lf 3473751)) (node (lf 1859747) (lf 7047094345) (lf 68726792478797) (lf 3506559)) (node (lf 7315267629) (lf 62127843385361) (lf 9298262528114529304756) (lf 14362632278))) (node (node (node (lf 2885804043) (lf 126458199326806) (lf 2885804043) (lf 2885804043)) (lf 1396146674501730326) (lf 66526426882073) (lf 3391789)) (node (lf 47830433718279) (lf 175930450870328) (lf 57731273482311) (lf 3457383)) (node (lf 10846928731713944436742) (lf 58829979607051) (lf 62129454063665) (lf 16107044880)) (node (lf 792729753094504590) (lf 63227757748243) (lf 136905573990584) (lf 16912769148))) (node (node (node (lf 13691363466) (lf 868453) (lf 13691363466) (lf 13691363466)) (lf 66524279136281) (lf 12765570287955624935450) (lf 3277117)) (node (lf 10330573028832560988168) (lf 1876173) (lf 62129454243913) (lf 3441009)) (node (lf 7046766631) (lf 7315628109) (lf 64329148424243) (lf 15435874328)) (node (lf 131953275011240) (lf 1089990970819895442) (lf 14020102025498824769596) (lf 12214362166)))) (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133602945163411) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 12685107379) (lf 14832853197) (lf 3408207)) (node (lf 1269911) (lf 127007486173319) (lf 59930565173323) (lf 3219847)) (node (lf 96218878664843) (lf 114912858267791) (lf 112434528969722038816768052) (lf 16912449564))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (lf 12685090997) (lf 119311441649815) (lf 3178789)) (node (lf 1220629) (lf 8389107765) (lf 126459139874978) (lf 3391835)) (node (lf 1482915) (lf 14564270279) (lf 110016382146554406048989228) (lf 1335312)) (node (lf 11879686315) (lf 132505178595529) (lf 66528306077753) (lf 1876131))) (node (node (node (lf 10403029131) (lf 136353804124246) (lf 10403029131) (lf 10403029131)) (lf 101717107859607) (lf 136903762043093) (lf 3326259)) (node (lf 14429642899) (lf 581699) (lf 1612345848116068390) (lf 3228009)) (node (lf 100616656707719) (lf 120410282221707) (lf 13577380161131920359472) (lf 229400)) (node (lf 96218677297294) (lf 120410953392339) (lf 2072795) (lf 13825851470))) (node (node (node (lf 43431850270727) (lf 16241279077) (lf 43431850270727) (lf 43431850270727)) (lf 8120639529) (lf 14832853203) (lf 3440961)) (node (lf 50029725442067) (lf 47834058006599) (lf 66528037642313) (lf 3359091)) (node (lf 7046766601) (lf 15906480331) (lf 1666395641519685682) (lf 16643981336)) (node (lf 32439150206995) (lf 7852433491) (lf 16980549821) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 13825065027) (lf 1204363) (lf 1204363)) (lf 1482805) (lf 48934106587159) (lf 3350935)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 12550824091) (lf 1135028616763703500) (lf 3539279)) (node (lf 10335993998) (lf 1035941177416278150) (lf 1630362445917470794) (lf 3441021)) (node (lf 837764100167843978) (lf 114363102445710) (lf 136905641320629) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 13825294414) (lf 13356032135) (lf 13356032135)) (lf 16443220149) (lf 118761685926038) (lf 3309861)) (node (lf 46731190542357) (lf 95509714816837451367415836) (lf 860261) (lf 3539291)) (node (lf 1482925) (lf 15638143177) (lf 132507057627309) (lf 548880)) (node (lf 11879686285) (lf 1080978823360118984) (lf 13872528070710125068344) (lf 1335402))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 101167352135830) (lf 16711885013) (lf 3424567)) (node (lf 14429905047) (lf 598083) (lf 127558852821190) (lf 3391851)) (node (lf 127005338427527) (lf 119860459298954) (lf 132506990739664) (lf 12214255640)) (node (lf 3288670225) (lf 120410819158163) (lf 1794235) (lf 1876142))) (node (node (node (lf 11745222791) (lf 16912449637) (lf 11745222791) (lf 11745222791)) (lf 101717040857256) (lf 14698569931) (lf 3547567)) (node (lf 50031738707987) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3506547)) (node (lf 15637749927) (lf 15906611405) (lf 16309313715) (lf 12214255644)) (node (lf 63225878470707) (lf 7852499029) (lf 139104664395965) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 1876035) (lf 1105927) (lf 1105927)) (lf 4094107701) (lf 47834326425623) (lf 3547567)) (node (lf 14161191059) (lf 4094124085) (lf 1810649) (lf 3342675)) (node (lf 811043) (lf 5436416071) (lf 1941613) (lf 3383707)) (node (lf 4094009387) (lf 62127843434569) (lf 139104933028021) (lf 1335363))) (node (node (node (lf 40133852274697) (lf 138552290541646) (lf 40133852274697) (lf 40133852274697)) (lf 31339772698647) (lf 66526426882133) (lf 3424553)) (node (lf 1237015) (lf 138551150149804) (lf 1908965) (lf 3309923)) (node (lf 1368103) (lf 58829979623499) (lf 1135037413527748780) (lf 827408)) (node (lf 97318524510375) (lf 63228026200147) (lf 136905641107641) (lf 16241680498))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825655861) (lf 52233044189267) (lf 3359035)) (node (lf 48929945346069) (lf 1679561) (lf 127558852591782) (lf 3342701)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 1085497268139327664) (lf 14362001432)) (node (lf 132503030849705) (lf 133605092909203) (lf 68727329366077) (lf 16241770610))) (node (node (node (lf 927837190347636870) (lf 133056342933606) (lf 927837190347636870) (lf 927837190347636870)) (lf 1531963) (lf 1810525) (lf 3260741)) (node (lf 12550627467) (lf 98531217821732469624815622) (lf 136904835915977) (lf 3252619)) (node (lf 12416524425) (lf 52232238784587) (lf 68727597867123) (lf 14362001436)) (node (lf 92487031301390908245950482) (lf 16443416787) (lf 8658067577) (lf 12482797626))))) (node (node (node (node (node (lf 548871) (lf 15369453626) (lf 548871) (lf 548871)) (lf 102816485367955) (lf 16443482325) (lf 1056881)) (node (node (lf 1204243) (lf 16643981418) (lf 1204243) (lf 1204243)) (lf 1414163272303001626) (lf 68725718556701) (lf 3490121)) (node (lf 10478020865789331144716) (lf 118210990497927) (lf 8855486620552901755048) (lf 3473785)) (node (lf 10994520700901422022666) (lf 12322848423038629232654) (lf 68727597867093) (lf 16107044892))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 12685058227) (lf 12617996332616565440534) (lf 3375389)) (node (lf 14161240211) (lf 68723570860085) (lf 63229100089443) (lf 3490135)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 68726792478765) (lf 3539327)) (node (lf 7315365933) (lf 14027448525) (lf 9298276040562678857908) (lf 14630469667))) (node (node (node (lf 2885902347) (lf 14362165334) (lf 2885902347) (lf 2885902347)) (lf 1396146124410372118) (lf 66526426865689) (lf 3162419)) (node (lf 47832447000599) (lf 175930450870320) (lf 56631493189671) (lf 3506535)) (node (lf 10847144904496058220550) (lf 99739700883462732043010058) (lf 13577380161132188991568) (lf 16241278992)) (node (lf 96768768688294) (lf 63228026183699) (lf 136904768684216) (lf 12215238710))) (node (node (node (lf 13691617421) (lf 1876074) (lf 13691617421) (lf 13691617421)) (lf 3825639449) (lf 12765561280206010400794) (lf 3350935)) (node (lf 10330573028832560971784) (lf 1876181) (lf 62129454243881) (lf 3457393)) (node (lf 3825606697) (lf 7315496973) (lf 63228563054643) (lf 868376)) (node (lf 1466419) (lf 1089990970954113170) (lf 14020102025498287898684) (lf 113261912113206)))) (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 6863008549520194945170) (lf 1761367) (lf 3285391)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 12685107371) (lf 16980353243) (lf 3440975)) (node (lf 1269903) (lf 127008023044231) (lf 59930565173291) (lf 3375485)) (node (lf 102816082649227) (lf 113813078204559) (lf 112434676557187076642734132) (lf 1425443))) (node (node (node (lf 13355835527) (lf 13825253454) (lf 13355835527) (lf 13355835527)) (lf 12416622741) (lf 118211661586583) (lf 3195173)) (node (lf 15944596496403) (lf 4094009373) (lf 133056209641634) (lf 3440987)) (node (lf 1417385) (lf 15638012103) (lf 110016824881924623227781164) (lf 1425424)) (node (lf 12684992683) (lf 16174948559) (lf 66527500640313) (lf 15435874339))) (node (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (lf 100617327796375) (lf 14564384969) (lf 3391797)) (node (lf 118209782145171) (lf 614467) (lf 1612345298024710182) (lf 3309929)) (node (lf 127005875314855) (lf 120410416439435) (lf 132507057856721) (lf 286744)) (node (lf 1450033) (lf 133605092925651) (lf 2072763) (lf 14362722390))) (node (node (node (lf 11745222795) (lf 16242221170) (lf 11745222795) (lf 11745222795)) (lf 8120639513) (lf 121510733439131) (lf 3473729)) (node (lf 32437539397643) (lf 56630151028807) (lf 66528037642281) (lf 3391859)) (node (lf 89464347826477860678582280) (lf 13758980237) (lf 1666395090623021106) (lf 16912449560)) (node (lf 63225878454323) (lf 6241853525) (lf 16980484317) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (lf 3825639475) (lf 52232775721031) (lf 3449251)) (node (lf 10134659219) (lf 12550758555) (lf 6376087639) (lf 3162451)) (node (lf 319523) (lf 1035945575462789254) (lf 1630362445917470762) (lf 3473789)) (node (lf 837765199679471754) (lf 113813011087502) (lf 139104664576213) (lf 12482723875))) (node (node (node (lf 7305658333200028598407) (lf 131955220676686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9002857885867424759956) (lf 118761685827734) (lf 3326245)) (node (lf 12080816274) (lf 103916332548268) (lf 893029) (lf 3318163)) (node (lf 1876141) (lf 8560262142083443769480) (lf 1135039063399366860) (lf 13825064976)) (node (lf 15906250925) (lf 1728595) (lf 13872528070709319761976) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 14630600794) (lf 11476885643) (lf 11476885643)) (lf 101167352037526) (lf 16711885001) (lf 3473719)) (node (lf 118209782145159) (lf 630851) (lf 127558852821158) (lf 3457387)) (node (lf 127005875298439) (lf 119860593516682) (lf 132506990739632) (lf 12482723864)) (node (lf 7583703081) (lf 133604958691475) (lf 138554707230906) (lf 15436464230))) (node (node (node (lf 13892706439) (lf 16913309820) (lf 13892706439) (lf 13892706439)) (lf 136351858475188) (lf 14698569883) (lf 3178821)) (node (lf 50031738707979) (lf 56630151012359) (lf 136905372803303) (lf 3277173)) (node (lf 12416589993) (lf 14832738445) (lf 16309182643) (lf 12482723868)) (node (lf 63225610002451) (lf 7852433429) (lf 1139544861982818492) (lf 133053121708086)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 7852204085) (lf 12617996333166656897094) (lf 3383707)) (node (lf 10403111059) (lf 4094124077) (lf 1810641) (lf 3359063)) (node (lf 1368227) (lf 5973286983) (lf 68727060930667) (lf 3408255)) (node (lf 3020251149) (lf 44535523123217) (lf 136905641074869) (lf 13825064995))) (node (node (node (lf 11275411590) (lf 119861129461846) (lf 11275411590) (lf 11275411590)) (lf 30239992635415) (lf 48934106603545) (lf 3162411)) (node (lf 30238247673875) (lf 4094107697) (lf 1941733) (lf 3359079)) (node (lf 30239321546759) (lf 58829979639883) (lf 1974385) (lf 1875984)) (node (lf 97318524510351) (lf 63227623530515) (lf 136904835801273) (lf 16643981347))) (node (node (node (lf 15944059559947) (lf 138553095848026) (lf 15944059559947) (lf 15944059559947)) (lf 3825655849) (lf 51133398278219) (lf 3391803)) (node (lf 48932092846103) (lf 1745097) (lf 127008761233574) (lf 3285391)) (node (lf 1384489) (lf 7315497035) (lf 1990771) (lf 14630469656)) (node (lf 97318457409704) (lf 1089990970954121427) (lf 68726792364093) (lf 16644423800))) (node (node (node (lf 44531361898505) (lf 136354877866086) (lf 44531361898505) (lf 44531361898505)) (lf 33539064487979) (lf 51133398294557) (lf 3293509)) (node (lf 14698111115) (lf 118211393167559) (lf 136904835915945) (lf 3375481)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 66528306159701) (lf 14630469660)) (node (lf 92487031319405306755432466) (lf 14295916693) (lf 8658067569) (lf 113262180548666))))) (node (node (node (node (node (lf 548875) (lf 126456320278586) (lf 548875) (lf 548875)) (lf 102816619585683) (lf 14832803989) (lf 3162371)) (node (node (lf 3422724115) (lf 16912449642) (lf 3422724115) (lf 3422724115)) (lf 1414163272302936090) (lf 68725718491165) (lf 3342667)) (node (lf 10478164998020038606868) (lf 127008023109831) (lf 9150634525732254580904) (lf 3539321)) (node (lf 10994736873683535806474) (lf 114912858300615) (lf 68727597867061) (lf 16241279004))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 12148170901) (lf 119311441748167) (lf 3391773)) (node (lf 14161436819) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 1384611) (lf 99135754527527676485877768) (lf 68727060930637) (lf 196624)) (node (lf 7315234829) (lf 132505178595533) (lf 2039929) (lf 14631067738))) (node (node (node (lf 5033517067) (lf 131955757547606) (lf 5033517067) (lf 5033517067)) (lf 101717107957927) (lf 66526426767385) (lf 3195187)) (node (lf 47832446984199) (lf 175930450837552) (lf 1612345848116297798) (lf 3539303)) (node (lf 100617059377319) (lf 120410416455883) (lf 13577380161132188991536) (lf 16643981328)) (node (lf 96768768688270) (lf 102157552558725185994768402) (lf 1121530463204868280) (lf 12483674170))) (node (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 8120639541) (lf 12765570287405265141786) (lf 3375425)) (node (lf 1269787) (lf 125358554317000) (lf 66527500755017) (lf 3482023)) (node (lf 7046832169) (lf 14027432139) (lf 1666395641519816786) (lf 16107044888)) (node (lf 32439284441139) (lf 1744981) (lf 16980549869) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 8929043885775664726162) (lf 52232775721043) (lf 3293443)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 102816351084699) (lf 16980353237) (lf 3457359)) (node (lf 1237135) (lf 1035945575865450695) (lf 59930564976683) (lf 3391869)) (node (lf 837765199746654370) (lf 114363102478534) (lf 139104933028083) (lf 1425571))) (node (node (node (lf 11208417415) (lf 15369617486) (lf 11208417415) (lf 11208417415)) (lf 16443187381) (lf 118761685926086) (lf 3227941)) (node (lf 46732801122323) (lf 8389107757) (lf 1876069) (lf 3473755)) (node (lf 1482921) (lf 14564335817) (lf 139104396091597) (lf 12214255632)) (node (lf 15906218155) (lf 16174948557) (lf 13872528070710125199448) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 14630559834) (lf 10403045515) (lf 10403045515)) (lf 828762948696850582) (lf 16711885015) (lf 3359031)) (node (lf 12282159239) (lf 680003) (lf 128108608643271) (lf 3342697)) (node (lf 100617059360903) (lf 119860593524939) (lf 132507057856689) (lf 1335320)) (node (lf 3288702993) (lf 118211795902611) (lf 1990875) (lf 14631157850))) (node (node (node (lf 13892706443) (lf 16643981413) (lf 13892706443) (lf 13892706443)) (lf 136901614297269) (lf 14832853195) (lf 3506497)) (node (lf 50029725442059) (lf 43435608825863) (lf 108807456308923179341512744) (lf 3424627)) (node (lf 11879653543) (lf 14832771277) (lf 16443662547) (lf 1335324)) (node (lf 63225475784723) (lf 7852466261) (lf 16980484285) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 14630469699) (lf 1335443) (lf 1335443)) (lf 3557187605) (lf 48934106488855) (lf 3482023)) (node (lf 10403094675) (lf 846779546229620890) (lf 6376087631) (lf 3277139)) (node (lf 352291) (lf 1035945575865442438) (lf 1630362445917274154) (lf 3539325)) (node (lf 1417261) (lf 1712209) (lf 134706483601589) (lf 12483584058))) (node (node (node (lf 13745036271623) (lf 133054732320846) (lf 13745036271623) (lf 13745036271623)) (lf 1499191) (lf 118211594469526) (lf 3162407)) (node (lf 14228299922) (lf 138551150198964) (lf 958565) (lf 3514795)) (node (lf 1876149) (lf 1663051) (lf 1135039063399366828) (lf 14362001424)) (node (lf 15906349229) (lf 50033618231379) (lf 136905641238745) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 100617260679318) (lf 1117012018962530504) (lf 3506487)) (node (lf 963870385950048390) (lf 630857) (lf 1044962122311188646) (lf 3178861)) (node (lf 6715398561535624495238) (lf 1679437) (lf 132506990543024) (lf 548888)) (node (lf 7583703057) (lf 133605361377491) (lf 2072701) (lf 1425514))) (node (node (node (lf 113811198697607) (lf 15435907174) (lf 113811198697607) (lf 113811198697607)) (lf 136351858475176) (lf 14698504347) (lf 3195205)) (node (lf 12550627475) (lf 56630687883271) (lf 132506789404873) (lf 3309941)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 548892)) (node (lf 63225878437907) (lf 14564368595) (lf 1056863) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 868419) (lf 2617434119) (lf 2617434119)) (lf 7852236853) (lf 12617996333166656897046) (lf 3457297)) (node (lf 12013723795) (lf 4094124061) (lf 1777873) (lf 3408215)) (node (lf 1400995) (lf 7047028807) (lf 62129722712141) (lf 3441023)) (node (lf 7315234859) (lf 62127843434513) (lf 9298276040563618513108) (lf 13825761358))) (node (node (node (lf 13423149193) (lf 14362124374) (lf 13423149193) (lf 13423149193)) (lf 1396146674501828646) (lf 66526426882121) (lf 3244331)) (node (lf 47830433718291) (lf 175925887434800) (lf 2007269) (lf 3408231)) (node (lf 56628540153895) (lf 50033081278475) (lf 62129722695761) (lf 15435874320)) (node (lf 97318524477583) (lf 63228026216531) (lf 136905574121688) (lf 16644333688))) (node (node (node (lf 24740957921293) (lf 15435874405) (lf 24740957921293) (lf 24740957921293)) (lf 3825655833) (lf 12765570287955625001034) (lf 3506491)) (node (lf 10330428896601853558792) (lf 1876169) (lf 1908841) (lf 3375473)) (node (lf 3288670247) (lf 6241787981) (lf 64329148555347) (lf 827416)) (node (lf 131953275027628) (lf 981902380739747986) (lf 14020102025498824900700) (lf 16912859260))) (node (node (node (lf 44533509398543) (lf 138553901154406) (lf 44533509398543) (lf 44533509398543)) (lf 33539064422427) (lf 68725718605901) (lf 3342661)) (node (lf 14698373275) (lf 127007486189767) (lf 136905372803273) (lf 3408249)) (node (lf 1400875) (lf 12322785372643846045710) (lf 66528306159669) (lf 1875996)) (node (lf 102816619602099) (lf 14832836821) (lf 1056893) (lf 117660227125306))))) (node (node (node (node (node (lf 548883) (lf 12483117114) (lf 548883) (lf 548883)) (lf 133603213631667) (lf 16443416725) (lf 3187075)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 1414162721943142426) (lf 14832853205) (lf 3359055)) (node (lf 10478164998020038606860) (lf 118211393151111) (lf 9150666052578913616040) (lf 3187075)) (node (lf 102816082665643) (lf 114912858300559) (lf 66528305913909) (lf 16643981340))) (node (node (node (lf 10134610055) (lf 117661569302606) (lf 10134610055) (lf 10134610055)) (lf 16443154611) (lf 119311441748119) (lf 3522845)) (node (lf 7748434236364146507923) (lf 4094074909) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 1417379) (lf 14027399367) (lf 68727060930605) (lf 229392)) (node (lf 90673421238059478307651596) (lf 14027448521) (lf 66528306077785) (lf 1335397))) (node (node (node (lf 9597722763) (lf 133055269191766) (lf 9597722763) (lf 9597722763)) (lf 101717107957911) (lf 14564384981) (lf 3277107)) (node (lf 12282159251) (lf 1441222253529727024) (lf 1612345848116297766) (lf 3211625)) (node (lf 127005338443943) (lf 113813212455051) (lf 13577380161132188794928) (lf 16912449552)) (node (lf 96768768655502) (lf 102158438002440724053245970) (lf 2072819) (lf 1425475))) (node (node (node (lf 43431850270731) (lf 16108003440) (lf 43431850270731) (lf 43431850270731)) (lf 3825541145) (lf 121510733439179) (lf 3408193)) (node (lf 32437539397651) (lf 1630279) (lf 66527500754985) (lf 3539313)) (node (lf 7046897705) (lf 14832738507) (lf 1666395641519816754) (lf 16241279000)) (node (lf 63225610018867) (lf 6241820755) (lf 16980549853) (lf 119858981978166)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 8929061900174174208146) (lf 48934106587207) (lf 3326211)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 12550824107) (lf 16980353229) (lf 3490127)) (node (lf 10403111055) (lf 963883583378350214) (lf 58830516477995) (lf 3416479)) (node (lf 783720904639398026) (lf 114363102478478) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 12685058197) (lf 972895731106496662) (lf 3260709)) (node (lf 29139004497941) (lf 8389107741) (lf 827491) (lf 3490139)) (node (lf 1876137) (lf 15638077641) (lf 139104396091565) (lf 12482723856)) (node (lf 12685025453) (lf 16174948553) (lf 13872528070710125199416) (lf 868387))) (node (node (node (lf 11476787339) (lf 15369715802) (lf 11476787339) (lf 11476787339)) (lf 101167352135846) (lf 136903762043081) (lf 3408183)) (node (lf 14429642887) (lf 811075) (lf 128108608413863) (lf 3359083)) (node (lf 127005875364007) (lf 113263389532298) (lf 132506789224625) (lf 1425432)) (node (lf 7583703085) (lf 133605361361107) (lf 1990843) (lf 1425509))) (node (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 136901614297257) (lf 121510733373595) (lf 3522881)) (node (lf 50031738724379) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3473779)) (node (lf 12416524455) (lf 15906513101) (lf 16309313747) (lf 1425436)) (node (lf 32439284424723) (lf 5973385237) (lf 139104664527069) (lf 12214681654)))) (node (node (node (node (lf 89070240874630) (lf 827459) (lf 89070240874630) (lf 89070240874630)) (lf 7852171315) (lf 52232641470535) (lf 3514795)) (node (lf 12013707411) (lf 1548349) (lf 6376054863) (lf 3293523)) (node (lf 417827) (lf 1646665) (lf 1630361895557480490) (lf 3359103)) (node (lf 3288703019) (lf 62127843434573) (lf 139104933028053) (lf 548899))) (node (node (node (lf 22541666230281) (lf 136353267253326) (lf 22541666230281) (lf 22541666230281)) (lf 31339772796967) (lf 1777753) (lf 3211559)) (node (lf 14228553877) (lf 138551150198956) (lf 1876195) (lf 3162467)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 1080994217999302828) (lf 14630469648)) (node (lf 8707709976289488486540) (lf 63227757764691) (lf 136905641238713) (lf 16241279011))) (node (node (node (lf 13624500363) (lf 133055537627226) (lf 13624500363) (lf 13624500363)) (lf 1515577) (lf 1794139) (lf 3522871)) (node (lf 31337759301653) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3244397)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 132506722107568) (lf 13825064984)) (node (lf 132503030849709) (lf 120410953375891) (lf 68727329366109) (lf 16107552880))) (node (node (node (lf 13892968591) (lf 131956831289446) (lf 13892968591) (lf 13892968591)) (lf 136351858458792) (lf 990912328639266970) (lf 3227973)) (node (lf 14698111123) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3342709)) (node (lf 15637815465) (lf 1695823) (lf 2007157) (lf 13825064988)) (node (lf 92484965266054652776169490) (lf 14832804051) (lf 25636634718) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 93091568025198314593337364) (lf 12617969311018801217558) (lf 3424537)) (node (lf 14161207443) (lf 8389107771) (lf 14765719760) (lf 3424599)) (node (lf 1466531) (lf 5973352521) (lf 62129722712109) (lf 3473791)) (node (lf 4094042157) (lf 62127843418129) (lf 9150688575524852891828) (lf 14362001443))) (node (node (node (lf 1138699) (lf 15369683030) (lf 1138699) (lf 1138699)) (lf 1396146674501828630) (lf 48934106505241) (lf 3309867)) (node (lf 30238247673863) (lf 1441222253529727024) (lf 1892455) (lf 3424615)) (node (lf 56628540137479) (lf 58829174300683) (lf 62129722695729) (lf 868368)) (node (lf 96218744414351) (lf 50033618214931) (lf 136905574121656) (lf 16912449571))) (node (node (node (lf 11543879818) (lf 15436914790) (lf 11543879818) (lf 11543879818)) (lf 8120639543) (lf 12765570287955625000986) (lf 3522875)) (node (lf 10330573028832560988180) (lf 1745101) (lf 66528037642343) (lf 3408241)) (node (lf 3825541159) (lf 7315529805) (lf 64329148555315) (lf 1875992)) (node (lf 131953275027624) (lf 1089988771796639890) (lf 14020102025498824900668) (lf 102266795671606))) (node (node (node (lf 10035244958226898321416) (lf 16107044970) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 32439015923739) (lf 51133398229021) (lf 3162439)) (node (lf 981886983751221386) (lf 113812943986823) (lf 136905372803241) (lf 3424633)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 68727329415253) (lf 15435874332)) (node (lf 100617462112403) (lf 16443449557) (lf 8658034801) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1312449c1d50e55 0x131a44ac2c9059e 0xb9244bc1130232 0xc9c1c74899865a) (w 0x7543a2489b8726 0x227e4498548913b 0x199235dc7190d75 0x186433748a18e32)) (q (w 0x228e38086fe8cdf 0x1c0437048a58cd2 0x75416248a78dfe 0x22ae26f85ac9153) (w 0x22b630d87170bed 0x1bea457c7190e2d 0x22ac26288b18d76 0x1c6432c48b389be))) (q (q (w 0x19ec3598630916b 0x1b0245bc2d70246 0x22ee26588b98c2a 0x17dc457c8af0df5) (w 0x16ba45fc8ab117b 0x95c12848c18df6 0x23160b885069187 0x2262463c0270721)) (q (w 0x232e1c888c986ca 0x1c5c466c7190db9 0x234639085f6919f 0x234e2fb86190e45) (w 0x94246ac29d0f05 0x1dc0e348d78172 0x232e465839291b3 0x152246dc4df113d)))) (q (q (q (w 0x1c1c32148dd8b56 0x190e09181f90c52 0x8f246fc0d10221 0x133c28248e184be) (w 0xa7c15f48e38656 0x239e11685a291cb 0x23a62ab836f0aa5 0x137c2d988a70a89)) (q (w 0x154a453c5f90a36 0x146428d885503ae 0x82e110820a91d7 0x154a476c8b50cc9) (w 0xfd446448ef89e6 0x23c60a784d29193 0x5a479c077104d 0x1dc3f148f58f42))) (q (q (w 0x1ac00b48f78f86 0x23ee3e1879111f3 0x23e63e088f90fb9 0x1a3a47ec6e50d19) (w 0x184c328468f8d6a 0x1c3438786668ca3 0x1a9a480c2c311ff 0x185c32e46a78e32)) (q (w 0x196e387865a9207 0x5a481c9030d5d 0x1a9c38547a58f4a 0x216c249884a920b) (w 0x24263e08016920f 0xb923cac795002d 0xc141c6490b874e 0x242e244890a921b))))) (q (q (q (q (w 0x195a38ec71d0bed 0x123417248d391a6 0xf54216490f891e 0x1f3403b88289223) (w 0x125424b883a9227 0x245e1d182e4922b 0x24663f284930fcd 0x246e41f8493109d)) (q (w 0x1ea617287a9002d 0x16c248ec7190c99 0x2474332491f914a 0x1952491c2411243) (w 0x1c0434f46178c2e 0x1a6e38c869a8d3f 0x1c7a3c8c791002d 0x1a7c34549258dca))) (q (q (w 0x24a60c481c4924f 0x1f94495c25f1091 0x24be0a78254925b 0x4da498c70f0e19) (w 0x1dc088493382e2 0x24de03b81c4926b 0x18bc0fd860b0c8d 0x20fc3d0813683f7)) (q (w 0x191e33982d68c17 0x1e8643987c1026d 0x184609186110c65 0x170c25e85911265) (w 0x10c2319c11b0b82 0x47c12a47c187ae 0x3d43d249338236 0x44249cc0fd01f2)))) (q (q (q (w 0x24f607c893b80d6 0x1a1a49fc0f7002d 0x1c3c35449418e32 0x127a4a1c69d0d53) (w 0x13f448782e5075a 0x25162e085c30b2e 0x251e43e84f31115 0x222a4a4c6011091)) (q (w 0x16f24a5c8390756 0x14b42aa494d8b1a 0x254645c86a0929f 0x1c0434549538992) (w 0x255e0a784d892ab 0x15c4acc14f0391 0x1bc1c8838f0626 0x25761de885092b7))) (q (q (w 0xa743c4495f90f2 0x228438b4961853e 0xabc38bc5f70586 0x201414e877e9143) (w 0x1e1414e880a92c7 0x259e0c581c892cb 0x25a63b782af0fb9 0x25ae3c082af1109)) (q (w 0x5a4b6c78d002d 0x1e7400b49339266 0x25be1e684308f3b 0x14120abc11b02ad) (w 0x25c62aa8553065e 0x16fa390c6b50e41 0x9424b9c4b9097a 0xcc42ab4975840a)))))) (q (q (q (q (q (w 0x18543714977865a 0x1b3e38c86ce92f3 0xc241c8497b8df6 0x9d4096827292fb) (w 0x9d638086ec84e7 0xe4c376c36506a1 0x1ba24c0c39112ff 0x5cc0ed46e98e32)) (q (w 0x260e47f82c08e33 0x23fc2f049858bc2 0x262637486dc930f 0x1bfc2f086130e21) (w 0x1bfe25d85388c27 0x16bc2ee89310df9 0x263633282c09317 0xb044c7c8ed0505))) (q (q (w 0x264e38386049323 0x265609180090c52 0x1baa4cbc57b0b61 0x1ba437d49998e1e) (w 0x1bac38786bc9337 0x267612f88828dd7 0x181630386050011 0x1b7a303c3270625)) (q (w 0xbc1c846df9262 0x26862bb85de933f 0xe3a4d1c5790ad1 0xd2c303c3930c0e) (w 0x269e47682c2934b 0x904326861b1319 0x26a60d481908c9b 0x7224d5c1c9038e)))) (q (q (q (w 0x26ac4d6c11b023a 0x97412f87689357 0x26c64768284935f 0x26ce2fa829f0582) (w 0xb924dac25f0f85 0x186432f49b78752 0x197e2bc85e08c33 0x4424dcc2a50bc1)) (q (w 0x5f414249bb8172 0x186e30d81c90cb2 0x16ca32cc25f0589 0x233434349bd89be) (w 0x185630a866a8d0f 0x233609c817d0391 0x26462fa829d1321 0xb1430ac6150dc5))) (q (q (w 0x26fe0f889908dc7 0x15aa4e0c2610eb5 0xffc2cf49c383e2 0x271e490823e938b) (w 0x1b9436949c98582 0x6b40d981c49397 0x6ac0d781c4939b 0x27460b681c4939f)) (q (w 0x274e4d580530391 0x1e3600b89ad0f19 0x1b424d6c1f10505 0x193e32786d18e1e) (w 0xa024eac3a90721 0x13d42a849d78c32 0x276e28c855093b3 0x19cc349c7070d25))))) (q (q (q (q (w 0x277e16b83c513bb 0x21624f0c5791071 0x121c485493f927e 0x278e1d5849e9217) (w 0x2796039807712d9 0x16ca454c5f51151 0x224c3eb49e78882 0x26f62fa89bc93d3)) (q (w 0x178a4f5c1390481 0xf4423b49ed8a36 0x27c634d86dc93df 0x10c417d844705c9) (w 0xca418849f3886a 0x27de21a843113eb 0x27e622582fb0865 0xfdc24f83850865))) (q (q (w 0x27e44f982e507ea 0x27f628d854693f7 0x9424ffc7010d7d 0xe4a500c15702de) (w 0x12241724a03860a 0x281e243849e940b 0x282601680310869 0xe3a505c3fd05c9)) (q (w 0xbec1c64a0d80ee 0x284607b8110941f 0x10ca509c13103c1 0x5dc28248c99192) (w 0xb9250ac5510aaa 0x10d250bc4470896 0xc9c1724a19860e 0x286e24f843306ca)))) (q (q (q (w 0x10ba50ec45305c9 0x78c12a4a1f942e 0x288e09582769443 0x287e1b38467143d) (w 0xb92512ca170865 0x8b42d04a2787ee 0x2812514c5bd0b86 0x11a42184a2b890e)) (q (w 0x28be22085b0945b 0x7760ef812b03b9 0x16f20efc17304e1 0x170a518c4dd0aee) (w 0x28d612b8a3389ba 0x16f42e0817b0a05 0x5cc0bb85c2946f 0x71c0e4818903c2))) (q (q (w 0x28ee4e585149473 0x245a51ec10d071d 0x1dc1c94917874e 0x29061d5838c947f) (w 0x290e3d2849311e9 0x5a522ca0104a9 0x1254427474d8e9a 0x12543e64a47905a)) (q (w 0x244c986729493 0xe401a867385ae 0x37c07080b10156 0x264e52487c8806b) (w 0x29260f281ef1329 0x292e41b849510b1 0x1e72092c125002d 0xb92526c7a5092a))))))) (q (q (q (q (q (q (w 0x12f45144a4f875e 0x12543f14a518b7a 0x12543ad4a538fce 0x124c4134a558eae) (w 0x20b252bc9151052 0x1f2a52cc83f092e 0x23d252dc7c9092e 0x210a52ec79d092e)) (q (w 0x1cca52fc831092e 0x20ca530c735092e 0x1ffa531c845092e 0x1de2532c7fd0926) (w 0x2142533c83b01de 0x1f32534c8410926 0x1d6a535c7cb0926 0x1d3a536c7590926))) (q (q (w 0x178a537c7c304ba 0x29c62fa851b0902 0x29ce422849310a9 0xc3a254c4b70951) (w 0x81c12a4a758652 0x29e64c782c294ef 0x29ee280844f0b79 0x29f62de817b0b81)) (q (w 0x248611f89210589 0x22da0fdc1fb0245 0x9a41f98363034a 0x41c2f085e304ca) (w 0x188c38582c1020a 0x7fc12841a58cca 0x17dc45785b086c7 0x1c6a53fc579115f)))) (q (q (q (w 0x17dc22e8a818d52 0xcdc19e86729507 0xcf62268430866f 0x2a162fe82af0581) (w 0x247e300891f0581 0x15aa29cc3710a71 0x1442543c51704fe 0x13cc2ab4a898a36)) (q (w 0xefc1da86729517 0x72c26e8556876b 0x2a3613582c50b66 0x293a50ec4511439) (w 0x6cc29c4a4f875a 0x1ab2547c5570aa2 0x145c22e86d30dca 0x154c29882e48da7))) (q (q (w 0xc1421a4a9192ee 0x27464e881c89527 0x2a5602a804d071d 0x1a8a469c8d3047d) (w 0x17da30bc23f0c2e 0x1a34372871f8e3e 0x2a5e061874e8d1b 0x2a660a584f709a5)) (q (w 0x1c862fb87210d45 0x1c6a54dc71b0bed 0x17dc386c70d0e1e 0xb5a54ec5dd0e37) (w 0x2494360467d8cfa 0xe5424f46c18bee 0x2a7e0368110924b 0x16f247fc8ff0bc5))))) (q (q (q (q (w 0x11043a74aa18a96 0x1a8e35a86a29547 0x1c362fb870d0bc5 0x1c8a552c39506f5) (w 0x17dc1438aa78c32 0x195e3388656850f 0x10c2554c3950a85 0xe32555c42d005e)) (q (w 0xa0a556c38f0056 0xeac5564aaf854a 0x2aac188842c9563 0xe3455683129567) (w 0xc40178252956b 0x2ae613785c2956f 0x127a55dc44d146d 0x10dc24f4abd889a))) (q (q (w 0x2b061fc8a36957f 0x2b0e1b8836f093d 0x2b061728a1d1581 0x17da562caa1093d) (w 0x137c26248cf919e 0x2b2604f8250958f 0x13ec269816f0b85 0x2b360a584d29597)) (q (w 0x19dc16b4acf89f6 0x134c018830e8cef 0xc2426d4ad189a2 0x134446284da95a7) (w 0x2b5627985bc918b 0x170c56bc1710a05 0x2b6e2bb85e095b3 0x1d3a33dc67b05ad)))) (q (q (q (w 0x9ac1604add84d6 0x132c0b084f095bf 0x11345594ae1898a 0x2b961d68a1495c7) (w 0x1aba4eec9dd05ad 0x2a9c2fb46af8d6a 0x1f4c45f87d6954f 0xec2574caa315cf)) (q (w 0xeac50a4aeb85be 0x296c2238ab295db 0x2a9e553828295df 0xdea35fc9550d7d) (w 0x2a0422f49558d1a 0xbbc1bd4a818bee 0x2bce182842c95e3 0x131a57ac4f30aa1))) (q (q (w 0x9ac48f4af78272 0x2bee018825495f3 0x236a57ec2e70701 0x48425448db872a) (w 0x83e08f820e8953 0x16720aac11b02a9 0x12f42cf459d897a 0x168625e85a08b3f)) (q (w 0x832255c1210955 0x4740c6420d823e 0x64608e8190831b 0x5620c7c11d031d) (w 0x12e447141598236 0x239e25e88e691c7 0x64a2d1c4bd0b45 0x12ec29b4193823a)))))) (q (q (q (q (q (w 0x140e25c85028a6f 0x14ca283c4b90a0d 0x12ec29a45338976 0x141625c85048a6b) (w 0x2792105c11f0415 0x12f44e249e580da 0x26a608e89a8938b 0x22aa0c2c1150309)) (q (w 0x12c427648ab8bfe 0xbe616482f889db 0x13ba1a1c2cb0685 0x12c427844ef8962) (w 0x162e25a858a89e3 0x7e22c4c4b50b11 0x45c0fb41f9822e 0x506089814083ef))) (q (q (w 0x14a2295c4b30a55 0xb341e245298966 0xf1e16683c6878b 0x50a0c1c1150305) (w 0xb2417b41438226 0x129e08c84a685ef 0x22ca252c1190949 0x1ef449f48b38bfe)) (q (w 0x190e08b8642927f 0xed219bc2cb066d 0x25cc4a243b5859a 0x22862fe88a0928b) (w 0x2251cc06b1471 0x183c004460d8c1a 0x2630480088c1f 0x48a304c6290245)))) (q (q (q (w 0x18b409146298c56 0x18b631781228c57 0x5aa091c6310245 0x19040d3416b8c72) (w 0x87e325821e834f 0xb5a317c67505ad 0x1a0c19242d78cf2 0x17de39185f6864b)) (q (w 0x69a312c70f0c49 0x1c3c10f41a78e1e 0x187e380861e843f 0x18720b5c70102d5) (w 0x1ad4192461d8dca 0x18863388620864b 0x1ada313c6710c4d 0x1c1c33f46318e0e))) (q (q (w 0x18d638386348c73 0x191231dc7070c75 0x1c2400446418e12 0x18a638486288013) (w 0x1b22317c7090c5d 0x1be431546458df2 0x192e37c86768c57 0xb5a316c6db0c59)) (q (w 0x1acc34b42d78db6 0x1836359860c8ce3 0x192233ac6b30cf5 0x198c30746498cc6) (w 0x46e08d80168c1f 0x5a094c129002d 0x47400b41218242 0x47e08f8016823b))))) (q (q (q (q (w 0x5a093c127002d 0x1e9c00b46638f32 0x19e63d680168cef 0x5a33dc7b9002d) (w 0x1db400b467f8f6a 0x1a5e3de80168d07 0x5a359c7b1002d 0x3c09b40178e52)) (q (w 0x4e0098136801f 0x129a00ac015026d 0xb3c2524137859e 0x4de2578136894b) (w 0x12aa252c4af0949 0x5c447144a7896e 0x1ad62fe88e48957 0x131235bc00b12b5))) (q (q (w 0x10e433a46c992a2 0xb9c1c64439887a 0x1b6e19d8af0887b 0x150c28d85c70fb9) (w 0x2b043ed87d509be 0x1aa434446e58fae 0x3bc1528aa68df3 0x1b6c3e447018ede)) (q (w 0x155a383c3950756 0x1bfc0d9812b0a0a 0x2aba387ca150e13 0x29ac380472381de) (w 0x1f740f187cd0e53 0x1464576476d8f8a 0x1c2c53885e30fae 0xa0c32d88b51536)))) (q (q (q (w 0x11e43b780ef054a 0x89405947998fa2 0x78c3ea87990812 0x91c1054225813a) (w 0x2acc04e82250b82 0xb943b684470862 0x1f742ba87cd0fa2 0x12a42e787c50b8e)) (q (w 0x8962e387dd0bfa 0x1c7c47e870715d1 0x1f4c3e687cb14d6 0x1db624f87dd0bf2) (w 0x1e662d780d11369 0x146c2a186e11146 0x2acc4f187d709be 0x17e41ca876d0862))) (q (q (w 0x100c3ee87db093e 0x15dc1ff85930b1e 0x1f4417287d3044a 0xaec2d742258faa) (w 0x24c437d85450bbe 0x1c7c54d88ad12f2 0x25e438386e48b27 0x1f2c3ea871f11fa)) (q (w 0x1f4c3e882e50796 0x17f43ee46e1872a 0x1b843b6c5c70dcb 0xfd41fb87cd093e) (w 0xb9411283cb14d6 0x47a112c5cd0fa2 0x2642370c013001e 0x1dbc3d3c26b01de)))))))) (q (q (q (q (q (q (q (w 0x1f743e2874f0e02 0x15d42e385cf03c6 0xb02380c7cd0952 0x3bc3b747ad853a) (w 0x1dbc1358a848f63 0x1f6c2fb866f0e9e 0x10ac1b38a1a8f6b 0x27941c8838f084a)) (q (w 0x29ac3e483d90746 0x171c3ee87b5092a 0xb7c3e887db0e02 0x269a380c7cd044a) (w 0x1dbc0e58723054a 0xeb424f83710aaa 0x1ca23dac7d1146e 0x1f743e287b5089a))) (q (q (w 0x15d42e385cf03c6 0x1c043e682250952 0x1ed63548a9a8e53 0x178a3dcc33b1505) (w 0x24c414284630a1a 0x199433388b50d4e 0x72c15280ef0586 0x1f742e785550f8a)) (q (w 0x11e41b8890f0ede 0x1f4451b83ad093e 0x1ef61d987d5044a 0x10740618a450f85) (w 0x27c05288d10d46 0x29ac1ee874f001a 0x1ef421b844d0f96 0xb7c38087290766)))) (q (q (q (w 0x1552380c7cd044a 0x1db4380472986e2 0x58c18f88b68e03 0x16bc2d683ef0336) (w 0x41c14285430a8a 0x18644bc88a3020a 0x1c5438987110c4e 0x3bc26f851b0bc2)) (q (w 0x2a3c3b787d7054a 0x1f3c3e8847906da 0x1f541aa878b0f8e 0x2ba43e5431f8fba) (w 0xe8c3e48ab3092a 0x141418f849f075a 0x168c3e2812d0422 0xb7c3e985c70b9e))) (q (q (w 0xc7e3ed8577044a 0x1d3c449826b0589 0x1f5c45587050cde 0x28521f7c4370fa6) (w 0x139c45b47138a5a 0x76c47447bd89ca 0x4b4098850507de 0x1f6c18f85c70b46)) (q (w 0x15dc3e6822505be 0x1a3436d431f8e02 0x1f2455984950f96 0xfbe24f83950746) (w 0x29ac3e48a3d0861 0x178438588ad092a 0xd9c1b6876f054a 0x1f4c1f787cd08f2))))) (q (q (q (q (w 0x15dc3ea87cd044a 0x1c0418f858d0fba 0x26e21f7c5cf0f8a 0x22b4385876f0902) (w 0x1f141f7844d14d6 0xc7c2c687dd0b9e 0xc7e38085770f9a 0xfbe006809f1489)) (q (w 0xc7e380856d063d 0x151a2d1c8ad0cc9 0x14b4572468d919e 0x17e42ff87dd0fae) (w 0x89611287d10fb6 0xc7c112858d0dc9 0x2ad2112c5cd0e02 0x249c1c1431f868a))) (q (q (w 0x1c064a184648dcb 0xe441c6805106a1 0x239657987c891c7 0x15442ab81b30dfd) (w 0x2a244e5871e92b7 0x151a4c8c7d50fae 0xb9c4aa49a783aa 0xf2c5354955885a)) (q (w 0x224c2a349b5879e 0xab430849b9872a 0x224c4b482c29437 0x2a0e3da8460947b) (w 0x1f1423c876f01de 0x24142304aaf8676 0xa9424080ef0bc6 0xdec17388c4920b)))) (q (q (q (w 0x23444c8868f0942 0x24143b74ac18fa2 0x1f143eb851b15cb 0x17343e687c90676) (w 0x1f542e785c70fba 0x120407781a495d3 0x1a3c1bd876f05d2 0x1f3c3ed88d1115a)) (q (w 0x1f2c14f878b0f8e 0x2bb62c78ad4834b 0x2bb40d283cb12a9 0x2a320d2c49f072a) (w 0x22b433286fb093a 0x10dc50e874f0fb6 0xcec5578ae9034a 0xb9411287d50f92))) (q (q (w 0x1f142e387dd0fa2 0x6962e687cd0b9e 0x25563eb851b0e19 0x2a9a557c7d5054a) (w 0x256c266857503c6 0xcd455783ab1482 0xa941fb840308f2 0x29063b780ef0fba)) (q (w 0x1554557c1cb0585 0x1ac43eb866f0756 0x241423085190a36 0x1dbc15280ef1482) (w 0x29063ee87d508f2 0x2ba614f86150585 0x2bc628d88931372 0x127c57fc9e30fae)))))) (q (q (q (q (q (w 0x29063ee87d51482 0x22b4332829f15bd 0x173c3e285c70fba 0x2874580c74f0fb6) (w 0xb9411281a51482 0x173c3e285c70fa2 0x23920d2c5cd0f9a 0x26d45358495088e)) (q (w 0x8942e687cd034a 0x150a0d2c7d105ca 0x25e42a349b5919e 0x11e44b4870c9483) (w 0x23fc161470d8baa 0x2c1604f83dc9607 0x1192583c6df0bbd 0x168c1624b098df2))) (q (q (w 0x2c3633282c29617 0xcd419d890d0f91 0x2c460b18642961f 0x137416288a50b65) (w 0x2c4e2aa85510396 0x25b258ac17f0c85 0x2c5e0098015001e 0x3fa58cc0d10865)) (q (w 0x5fc45b4b1b801a 0x25564aa87d4963b 0x1c3432d850d0509 0x3bc3b782a51536) (w 0x3bc23c8a830ede 0x171c3ee87d50ede 0x2b02386c5cf0f8a 0xeb41d187c90676)))) (q (q (q (w 0x1f540d28225072a 0x1152541c5c70fba 0xb7c11287d5161e 0x1c34541849f034a) (w 0x2a0e240876e8e1b 0x199435387b108c2 0x1d3c14f826b0582 0x171c3ee87db0e1a)) (q (w 0x942386c5cf0f8a 0x2b923d8c209018e 0x1f5c3e4851b0676 0x1f743ea83ad0746) (w 0x6942e385cf0f8a 0x2b962798a8e9583 0x19bc39581d50585 0xa9428d85e30e2a))) (q (q (w 0x2c7e0f188c2961f 0x155c28c81cb1605 0x1f5a590c4f30aa2 0xa7c2408b21161e) (w 0x2b043ee87d50ede 0x171c2e787c50e1a 0x17343e6470d844a 0x1a32386c70d1583)) (q (w 0x27a438b468d8a36 0x10d2590c969161f 0x27940648b2387b2 0x1f241d183050722) (w 0x2c963e68a6b092a 0x2c92593c30b0869 0x8940d2870d0b9a 0x8962288aec834b))))) (q (q (q (q (w 0x1a2a0d2c76d0349 0xe02386c56504ea 0x11723b6c06905e6 0x12541de87070df2) (w 0x1c1e1d587c90676 0x1f34535849511c9 0x117435786c291cb 0x2c9619d82ef098a)) (q (w 0x1552594c5a30581 0x72c2f18b2b8a32 0x2a6c4508931165b 0x177428d87d4965f) (w 0x1f5c599c71b1663 0x6943ec87db0af2 0x9842d74b3588f2 0x34426f874f0f86))) (q (q (w 0x239457789f30fa6 0x1c444518b3514d6 0xff423c87d71662 0x1f6c2bc848707ee) (w 0x12343ee81a50fb2 0x1412598c7d105ca 0x28544ad85390256 0x14242ee4b358756)) (q (w 0x1ba4498845d0aca 0x15e437d86fd0d4e 0x142455185ac8a13 0x1f5424d895b09ba) (w 0x1f3423c87cb077a 0x1f643ed8579090e 0xb9424687dd034a 0xe0a284cb310fa2)))) (q (q (q (w 0x1bec3cc46fd91fa 0x126c4ad84dd115a 0xfdc1fe85090862 0x6943ec87db0af2) (w 0x1f44172848d0fba 0x2cd457745099662 0xff4598850911ca 0xb9424383f7091a)) (q (w 0x19bc16345098fa2 0x178c44982c78e2a 0x146c12b87dd12d2 0x1f7423c87d70faa) (w 0x2c18983908f33 0x2cc61a88aa380a2 0x2c943e48b35956a 0x1f4c3ea84a30e0e))) (q (q (w 0x1f2c1de879915aa 0x121c3e6848d08f2 0x13742e081a50fb2 0xff420185090b7a) (w 0x117a383c7d105ca 0x1c8e2f087230ac2 0x1e662a1868706f5 0xcec3cc839d0e55)) (q (w 0x2bcc3e487d50a36 0x13743e887d7146e 0x1e6621682e70b7a 0x1f5425186c10989) (w 0xb9c3cc8ad50fa6 0x1f741fb8707085a 0x1f6424387cd091a 0x14242de84dd034a))))))) (q (q (q (q (q (q (w 0x1f4417283fd0806 0x8a414a85d28e0f 0xe3c13880570442 0x3444f2896d0212) (w 0x2aac51b83ab0192 0x29ac4728aef0862 0x142453e85c10e0e 0x121c24683f70806)) (q (w 0x1f4417281a507fa 0xabc48085e08a13 0x46a383c5790902 0x184c2d847998052) (w 0x184e2bc8481055e 0x1b32472c5770ac9 0x1b1c276496d8c1e 0x12044c34aef8c52))) (q (q (w 0x15e43b78969150a 0x1a824c3c26b0baa 0x128c20d85111396 0x2cde1de833b05de) (w 0x2ce61c8806d06a1 0x128c455897b1511 0xec424f497b8af2 0x2ca259ec5091677)) (q (w 0x9ac3714b3f853a 0x127c3a788db1126 0x12543e489e30fae 0x172c59f87c48dc7) (w 0x1dbc30988db8fba 0x1d3c2208b3f84d6 0x2c3c14e87c49683 0x261c46d4b0f8b96)))) (q (q (q (w 0x1f6c3b7874f04d6 0x2c2a46dc1a50fb2 0x1f5c449874f04d6 0xa7c56e82c0930f) (w 0x1f745a1c8ad0cca 0x1f342e885c90f8a 0x22da46dc7db11b6 0x247a293c5270a4a)) (q (w 0x2d162bc826b053e 0xc145a3c4a71189 0x1f2437189e30fa6 0x1f345358495088e) (w 0x14243e882e5034a 0x296a371c8db0fb6 0x7c44e34b4995fe 0x1dbc56e87c3150a))) (q (q (w 0xf2421880b901a2 0x2be24e3c49f1692 0x1d3c3b78af9855e 0x1f742bc89c7086e) (w 0x17442e487d50f8a 0x1f643ed88db0dc6 0x14243e882e5034a 0xb942288b3c8dc7)) (q (w 0x2b4246dc6e30fa2 0x15dc2e049c789e6 0x2a1459ec5e104ae 0x1c2c3b78481055e) (w 0xb9422888ad0cca 0x2ca25a4c6e30fa2 0x236c55085f3052e 0x1f742cb85c104ae))))) (q (q (q (q (w 0xb94228849f1692 0x2d2637185090fa2 0x1c8a5a5c29f0e2d 0x26e2391c48101de) (w 0x1f5c3ea851b119e 0x26e630a8548919f 0x13744498b4d858a 0x165c2e085bd04ae)) (q (w 0x278c3eb88cf0fba 0x142424f83951692 0x1b8c3e882e508a2 0x1f2c17784c4919f) (w 0xfe43e98ae30946 0x170c2e084dd09e6 0x19944ff82c104ae 0x236c14f88ad0e3a))) (q (q (w 0xb9422887c90faa 0x6943ec86e30fa2 0x17443e285c90fba 0x1f7457f88cf0f9a) (w 0x17442e487d50f8a 0x142424f88cf0f9a 0x1f4417286e308a2 0x3440aa84d2919f)) (q (w 0x2aac25384f31596 0xec41e48ab30862 0x1f2452d84950f9a 0xb94228849f034a) (w 0x240453848db8fa2 0x28c42a44901855e 0x19ac49889790bc2 0x25a424082c30cce)))) (q (q (q (w 0xb0a518c76f0fba 0xa7426e89b99372 0x172c2cb87c50b7a 0x1f343b788931462) (w 0x278c3eb849f072a 0x2bc43ee4a3188a2 0x17442e487d50f8a 0x11444f187d7093e)) (q (w 0x1b8c46788db1462 0x14263e882e50a12 0xf841f7c0a507dd 0x233e0e587068dc7) (w 0x154246dc02b0869 0x228c2d68a3189ba 0xbe2578c45d0d56 0x2bc217cc62f0d02))) (q (q (w 0x2c5a578c33506ca 0x27741e34aff8fa2 0x2c5e30886d8878f 0xf825a4c51b0bb9) (w 0x2d3e219842d013e 0x1b5c2944b518602 0x276e26e89da8a53 0x13425a9c4a709a1)) (q (w 0xc9c2a84b558602 0xcbc2a94b578656 0x6c1c14b598aaa 0x1342178c2f10842) (w 0xda41a74b5b85ce 0x2d7e2e487dc96bb 0x159c2b280910789 0x2c9e0698b2696c3)))))) (q (q (q (q (q (w 0x14425b1c2e70865 0x1b5a1b0c36106b2 0x19c30746458c8a 0x2d9e30886cc96cb) (w 0x2d224eec9dd16c1 0xcac2694b698af2 0x28c42624b6b89b6 0x2db618584329463)) (q (w 0xb125b7c30305c9 0x2841284b718cca 0x1f745a187da96e7 0x9a435a4b438f8a) (w 0x17445a14b7583a6 0x2ddc5a087cc96ef 0x2d063ec87cb0fb6 0x2d0a5bcc2ef0835))) (q (q (w 0x127a5a0cb410b9e 0x2b7453f4b438922 0x2b7e4b48ade96f7 0x14225bdc43716f5) (w 0x2df624f83af075a 0x2dec5be8a3d0fad 0x1f743ec85f70cde 0x2b7c3a74a3d8fb6)) (q (w 0x25a42f087150cde 0x1f642bc8a3d08f2 0x2d3a51ec7db0fba 0x2d4256fc2db064e) (w 0xb6c2484b5185b6 0x2df45904b7b85b2 0x28f40d2844b16ff 0x13d44ad4b419682)))) (q (q (q (w 0x2ddc2484b8185b2 0x28f40d282db05b2 0xecc2b44a3d9682 0x2dde2e48a3c9683) (w 0x2e0e28482df08a9 0x2df421b8b3f0e9d 0x2ddc3e689870fb6 0x1f124c3c7db0fb2)) (q (w 0x1abc23080ef0b96 0x1dbc23c833b11a2 0x28f44c3848b0f9a 0x1bda4c3cb010faa) (w 0x15dc2df4a3d8c22 0x18f40c24b0184ae 0x33c5b641858c56 0x2dde0678432967f))) (q (q (w 0x5525bec32b1451 0x2e1626984d10062 0x9541298221041d 0x2e260668153170f) (w 0x444219806515f9 0x2e2e12b85be95fb 0xb925c6c4fd05c9 0x13425c7c44f0892)) (q (w 0x13e45aa4b9189f2 0x2db60698b6c96ab 0x2e4e268832915a1 0x2b545cac4031451) (w 0xdb444c4b9789e6 0x13f4514489987fa 0xa7c1604b9985b6 0x2e7614f82c29737))))) (q (q (q (q (w 0xb40b7824902a9 0x16fa26bc43309ae 0x22825cfc59904da 0x28a25d0c76f1126) (w 0x1f5a5d1c2db065e 0x1f743e88b991742 0x1f345bf84890a12 0x18ec0c14b7f930e)) (q (w 0x9d42b2463b8c12 0x17245bf4ba18e3a 0xe41924b7f8f9a 0x19f426e839b05d2) (w 0x98c24188e90c22 0x2cbc0e581cd03a2 0x2c8415788a1150a 0x1f1c3e7876f0e56))) (q (q (w 0x22b433283550f16 0x10dc24e87dd11a2 0x1f2c3a787d1143a 0x17245bf8987089a) (w 0x81412a43258f9a 0x2dfe13685c0965f 0x2ae25d2c2310b41 0x6a40ed4ba789f6)) (q (w 0xb6c16f85089753 0xd941b38abc9757 0x2ba65748548975b 0x2ebe281812d0b41) (w 0x2a0c3dc855d0bb9 0x1f6445689910e16 0x1f5c28d83250676 0x1f4451484f30faa)))) (q (q (q (w 0x2ec63ee8bab130e 0xb9c1778b4f0f95 0x144428c8a311767 0x26444ff86d1149e) (w 0x1f4c251871d1536 0x115c3e887dd1762 0xc943ea833b0fb2 0x249444f49919756)) (q (w 0x1b743e88991121e 0x13cc27c87d7115a 0xdea44fc98709ba 0x1ee423c892516b6) (w 0x1f64468868f077a 0x1f54192833b113e 0x2a9455e4b5b894e 0x2d5426b890f05ce))) (q (q (w 0x23443478b5b0f96 0x1f5419d84a70fa2 0x227c2e18991064a 0x191429544d7930e) (w 0xd7c29e819d15c2 0x131428885170642 0x1a3c4ff86d106f6 0x2ecc468871d1536)) (q (w 0x175426b87d30946 0x1f5419d8bab1322 0x115c4c385a50f9e 0x2de226bc7d9064a) (w 0x1916390853d877a 0x1dbc076847b0ce5 0x106c23280bd05d2 0x1a8c35782f1083a))))))))) (q (q (q (q (q (q (q (q (w 0xcec3dc88d10d1e 0x1f2c3a783bd0faa 0x10dc50e844d06aa 0x1f443ec832509ae) (w 0x261c3c587c70f9e 0x135e2c88b7e864b 0xb02390c4e30a4d 0xb645a1489f8552)) (q (w 0xcbc5d58457034a 0x261c19281a508a6 0x2a962d18a849323 0x264619289911581) (w 0x26442de85771665 0x261c19281a508a6 0x13f44ad49918fba 0x26443eb8a4f1583))) (q (q (w 0x69416c8bab0fa2 0x1f324c3c987064a 0x17344c387dd1506 0x171c1924987864a) (w 0xcd421e4325930e 0x1c8e1528722930f 0x1a9c20d898708b9 0xc1426849878d36)) (q (w 0xe341948ab49323 0x2cce25184c49507 0xe3448682e70fa6 0xc1c46384329687) (w 0xb6c2cb8a36918f 0x2d6e1fc82e496ab 0x162a5bcc0e50221 0x2dfe2b2856b042e)))) (q (q (q (w 0x2d3a5d8c59705c9 0xe3a5d9c2db05f6 0x18bc3404bb5809e 0x73c0e986108d03) (w 0x84e1098642976f 0x190e33a86f50b11 0xe325dcc3671415 0x32c2184bbb8656)) (q (w 0xda42a84bbd87b2 0x26de1d289b6977f 0x2b0617283a91581 0x10c2507c3a9141d) (w 0x2ce44864bc187b2 0xbec4714b39860a 0x1c261b487089787 0x28525dfcbbf12b5))) (q (q (w 0x2f1655a87098e12 0x1734471832b12b5 0x289a5e3c3a905b2 0x22f42d94bc986ce) (w 0x2f2e2798990917b 0x2f3621a838b08ed 0x27225e7c3210989 0xe2c0884bd183e2)) (q (w 0x60428b4bd388ee 0x2f5e1fa83e097ab 0xc14219809f15e5 0x1bb602a86ec97b3) (w 0x2f6e26883311189 0x15a25eec6a30de1 0xbf45c84bdf8aee 0x2f8607b89e49723))))) (q (q (q (q (w 0x10725f1c16d02a9 0xef420d4be5877a 0x2fa62bc8ae697cf 0x108a5f5c579123d) (w 0x2d1a5f6c45d1286 0x28545f44b4785b2 0x245c22683050fb6 0x1f4419287c91756)) (q (w 0xc145a34be9886e 0x1f4419287c915ce 0x4345494ae78fb6 0xda43848af10766) (w 0x2a72578c391071a 0x2b9c5788be90a32 0x112c50b87db0af2 0x1f245d58917089a))) (q (q (w 0x12042ad87d1064a 0x10dc3b787dd0f9a 0x14642aa89e895cf 0x25a416185e30396) (w 0xef44c386650e16 0x245c21b8ae70f96 0x1f4419287c91756 0x1dbc3ee87cd0902)) (q (w 0x1f6c26e8a28930f 0x24c43ea8b691686 0x1f5c38e8a9b13fe 0x1dbc3ee87cd0902) (w 0x127c24883670ab6 0x1f445d58917130e 0x2d0a573c3250f92 0x154426e87d50d82)))) (q (q (q (w 0x12441b38ac315ce 0x2eac48b8987093e 0x1b0619287c90fa2 0x2552481c9030509) (w 0x1f743e6848112d2 0x233c3ed49558ede 0x2ad44aa8b970aaa 0xb6456183670d82)) (q (w 0x1f344c3849f0922 0xc943e48bab122e 0x1f742ad876f0fa2 0x10945f084768d83) (w 0x12241a2838d071e 0x1f245d58917142e 0xe32467c7d1064a 0xcc44ad495588da))) (q (q (w 0x1f445d589170a12 0x14c40b681da930f 0x13cc2a8855709a6 0xb6418f84a708aa) (w 0x245c4678b21130e 0x1f4419287c91756 0x287a467c6c10ab6 0xbec1c8838d021a)) (q (w 0xc943e48bab122e 0x261e24485090fa2 0x287e2ad87d11731 0x13142b2840f0b59) (w 0x1c744ff82751146 0x2a3c3e984dd0946 0x1f6c2bc87d51702 0x2c844c387cb143e)))))) (q (q (q (q (q (w 0x233c24f84890a12 0x1f245d589170d82 0x1b063ee87d1064a 0x127c467c32911c5) (w 0x1f245d589170922 0x69416c87d1064a 0x1f642e686c10fb2 0x2c3c3b746c18d82)) (q (w 0xa5c38b49878d82 0x15440e585b50be6 0x2874487852d0aaa 0x1f445d5891708a6) (w 0x287e19287c90d82 0x10dc3a7826b1625 0x14b43e88bab122e 0xc943e486c10a12))) (q (q (w 0x233a50fca1f0fb6 0x261c50f88cf85b2 0xc943e48bab122e 0x192433e49878fa2) (w 0xfb411d821703ee 0xce42b2856b0996 0x117404384a301de 0x2f9c21187d308be)) (q (w 0x1a8c35789ff04ea 0x234438e82e705fa 0x1f2c1de87d511c6 0x1f343e387cf1766) (w 0x243c18b848f08f2 0x261c24f876f0fb2 0x1f243e88bab122e 0x154211dc6c1064a)))) (q (q (q (w 0x8ea192c4fd0bd6 0x1b042e486c10b8e 0xce62cc85c08477 0xfb63ee85fd0475) (w 0x1b063eb86030475 0xbbc29e84a30d91 0x137427987d30faa 0x14b43e587d90aa2)) (q (w 0x114c50e844d034a 0x17124c3c7d1086e 0x155c29785ef0e32 0x243c50fc4fd0aa2) (w 0x1f343e88987093e 0x18043ed49878f92 0xfb411d898715cf 0x2bec18849878d82))) (q (q (w 0x3441e68433041e 0x2c2436d4af19566 0x9c457887cb077a 0x1f14114833b01de) (w 0x172c3b789450faa 0x1f242a584ff0be6 0xebc0d287d9072a 0x165c56a87d3091a)) (q (w 0x165c2de87d1149e 0x127457387d1149e 0x1f341f686c1130e 0x186414246c18476) (w 0x17cc0d781da930f 0x2bc62a881770b6a 0x180c3eb852d0aaa 0x114c50e890f0746))))) (q (q (q (q (w 0xfb4360823b0fa2 0x1f5a57dc23b15ce 0x1f444878603143e 0xfb411d8afb093e) (w 0x1f5a1f6c23b15ce 0x8ec1f683ab0c06 0x13cc26843ed8d82 0x8ec2fe8b5e8d83)) (q (w 0xe8c50e423b87da 0x287e2e68a2887db 0x1682573c60d0de9 0x8c42df4afb87fe) (w 0x94c063820e9613 0x5dc2834b0f849e 0x160c2934b218662 0x27c08d4b438b0a))) (q (q (w 0xc1c2194b47805a 0x2da613587f496bf 0x178a5f0c2af0fed 0x7243e14be9854a) (w 0x185630a89fc97df 0x2e7244fc265113d 0xb025f8c29f1362 0x2c325f9c29904c6)) (q (w 0x1e42586c8ad053a 0x2fd63f580150026 0x15925f0cbe10ee1 0x6f45f14bf78af2) (w 0x3c5fa4be38052 0x2fe60eb81c497eb 0xe3a4e6c9cd0aa5 0xfd41ee4bfb8756)))) (q (q (q (w 0x27440ac81c897fb 0x28161fe8a0497ff 0x642600c1910385 0x51c2694c038b96) (w 0x301e03b8390980b 0x301a582c3f51609 0x1b9429e497f92fe 0x1c0429e46e585de)) (q (w 0x250c20d4701877a 0x1fac5fa494388ca 0x16cc45884c897eb 0x562458c26b09be) (w 0x51c0e14c0982e2 0x30360d785549817 0x722607c3711429 0x22e45184c118272))) (q (q (w 0x2e565ca85bc9463 0x2ebe5148baf146d 0x15924c4c9890a85 0x2d1c21946eb8dd6) (w 0x75c4b84c13885a 0x153c0e24c158256 0x28460648a10982f 0xb0a60cca091355)) (q (w 0x9744e44c1b9362 0x307614e89c98bea 0xb12490c25d1241 0x2f5c21949239246) (w 0x307e1838a1917af 0x642610c09d023d 0x26ac5ff81590256 0xe42611cbff00a6))))))) (q (q (q (q (q (q (w 0x286451f88c99192 0x9743264a19860e 0x27da612c5f5053a 0x17d44904c2787ae) (w 0x75430a8b9c9243 0x30a61a784768c2b 0x1932615c14f04a5 0x722326c5f5135e)) (q (w 0x2862616c11d0236 0x28fa50cc077019e 0x5bc02b8159060a 0x30be03b81c7038a) (w 0xe3c182805717fd 0x9744914c318722 0x136c0b881549867 0xa74161415589a2))) (q (q (w 0x27260f889c8986b 0x136a61bc0c31849 0xc140aa4c39860a 0x30f610782509877) (w 0x2e1c0ab812d02de 0x31065eb8434987f 0x15a2621c4a30ac9 0x2c1c2a24c4583e2)) (q (w 0x170c2e084dd0aee 0x311e4b9886e960f 0x1a06164868105ed 0x8f2624c9990ad1) (w 0x264442f4c4b83e2 0x2a4a626c4b70972 0x23261828a031192 0x313e1fa84251195)))) (q (q (q (w 0x314616784af1329 0x219a629c30509b1 0x315625c84bb0aa2 0x15445ab83310865) (w 0xcc4195843298af 0x316e0be89b298b3 0x170453e822904e1 0x317e2f88ba498bb)) (q (w 0x10d4218802b13e9 0x30fc0148b8693eb 0x318e21b8b6298c3 0x3196014802b09b5) (w 0x23d2633c9990ad5 0x352634c0cd018e 0x442635c00b0022 0x3346104c6d98d2))) (q (q (w 0x2752637c253049e 0xcac1c842ff85fe 0x134a4eac3a912b6 0xa8c1404c7189e6) (w 0x30c61942a383ca 0x1cc4be4c738bea 0x3340638a4292fb 0x215c2bc885a98eb)) (q (w 0x31e617e890e98ef 0x215c63dc1f11839 0x31fe1b3835098fb 0xc4a4f3c5f513cd) (w 0x6dc0094c818656 0x321619483129907 0x127c5398af508a9 0xd9c1b4851b0626))))) (q (q (q (q (w 0xd4428a82d905be 0x4e40e4817d10a6 0x199448e86cf0482 0x2e41c78335150a) (w 0xbc63a891904ba 0x244c52b8a6b0722 0x124c3bd8a6d122a 0x171c63e8a64990f)) (q (w 0x29b4249877b0b96 0x31d448c8c87120e 0x186c3324c7d8172 0xa7461b82c10272) (w 0x215a30dc25d0bea 0x1b3c28b85cf0946 0x72c42982c50cca 0x29a40e481c702fa))) (q (q (w 0x299449c897d0062 0x1dec2fa825d0c36 0xe3c19a839114da 0x31f408880e514ae) (w 0x29ac48a84931226 0x30de14981c88c37 0x4441c889390062 0x17d446182c0990f)) (q (w 0x2843bd8a65053a 0x186c3f38c8701fe 0x244c63e811114ae 0x230e53589150926) (w 0x53c18982d906a1 0x22d4142817d0392 0xa7400688c30cca 0x1f9c6438a6501fe)))) (q (q (q (w 0x31f408880e50c36 0x29ac1c8838f0ef6 0x2454249891314ae 0x11044588a728c37) (w 0x12442f5885916ae 0xb6c194849f0b86 0x53c35b8a691902 0x72463581390492)) (q (w 0x1541a380570222 0xe44173861b0016 0x245448985f5071e 0x29b42498a5714d6) (w 0xb1445289bc8c37 0x22c62fa826b0882 0x15240f584e10e41 0x25e453282830bbe))) (q (q (w 0x39449c88b51262 0xabc33286670cd6 0x216c162811110ae 0x95c12485770b1e) (w 0x21642e185bd16aa 0x53c2818a691162 0x31cc3f38145029a 0x1e8c42685f50272)) (q (w 0x29ac48a8913102a 0xe9c1ca8a6d0ef6 0x246c48b83e5093a 0x186c1d58a7303aa) (w 0x1c86249873714ae 0x5dc0b9849d0b85 0xeac0e481a903c2 0x29ac39081c70c36)))))) (q (q (q (q (q (w 0x2454249891314ae 0x17cc2e582b29187 0x15dc28c8b43120e 0x279c2d8854709d2) (w 0x19a433588a312f2 0x21641358441058a 0x784096815b1186 0x1c840e481c70352)) (q (w 0xeac24d8a7303aa 0x1cdc536861b072a 0x1e8c40a8a6b1226 0x24542fa8493109a) (w 0x1744ca461b94ae 0x2ac082472180b6 0x128c2b348c381d2 0x2d0e27e855094cb))) (q (q (w 0x222a639c39d0a91 0x275c2fb4c7d8c06 0x183431f49d7853e 0x3c33d463f8306) (w 0x70a643c86b0026 0x46c009800f023a 0x712644c013001e 0x1e62645c18b00d6)) (q (w 0x1e660e281c3009a 0x83614a85cf0419 0x3222646c18b0239 0xfdc1f04c89802a) (w 0xb1c4f64c8f88d6 0x1bfa163c2af0902 0x32462a9855706de 0x4a2649c0f50221)))) (q (q (q (w 0x47264ac06b00e2 0x70c0e3818900e2 0x1dc0ab4c9783ae 0x2dac1874c998052) (w 0x5cc0b781c29937 0x327e17384da993b 0x30521eec3f707b9 0x5bc0e04c158a5e)) (q (w 0x172c3fb4ca182e6 0x32960a681c89947 0x1e2653c44d04ed 0x32ae4fa8ca9829e) (w 0x32b655d8c590b79 0x155a657cc590a09 0x129c2694cb1949e 0x1c40b781589967))) (q (q (w 0x64265ac1c50386 0xdea65bc1c700d6 0x1ac00b4cb98676 0xc45eb4cbb80e2) (w 0x1c40884cbd9412 0x9c2660c0cf197f 0x1bf43564cc394fa 0x24ca37ec45d05ce)) (q (w 0x53412a4cc581a2 0x33261e682e4998f 0x952665cbab07c1 0xac0884ccd851e) (w 0x334603c8110999f 0x20d2667c0cf199d 0x15e44404cd393c2 0x1d1c2bc874299ab))))) (q (q (q (q (w 0x33662bc885699af 0x832620c5cf1881 0x1fb266dc295013a 0x27946164cdd8946) (w 0x337e03881c893cb 0x12dc16e84b915a1 0x31940a881c699c3 0x32ce2e78cb299c7)) (q (w 0x3396013802d038d 0xcc456b4ce79842 0x2b6256bc5bf0b82 0x2b5c2d083ff05b6) (w 0x33a60dc824e95b3 0x5bc0958cb71939 0x137c2a24cb782e6 0xb6c5278b8099d7))) (q (q (w 0x2344347837e99db 0x712677c4950676 0x293c24f4cf180ca 0x17cc11485be99e7) (w 0xcec2304cf58b32 0x33e635f84c499ef 0xc42375c6eb0989 0x33ee1f08b4f001a)) (q (w 0x26d62fd851b1369 0x5ec67ec3310a0d 0x13ec2694cff8b76 0x340e27c82e49a03) (w 0xad615a8131056d 0x2ad4189836711c5 0x341648789e2856f 0x22ee25188bb0e3d)))) (q (q (q (w 0x1d425f6c3bd17d9 0x304a683c7f50882 0x141a684c00b0062 0x5340194d0b865e) (w 0x31ba686c071019a 0x2941074d0f8236 0xcbc60b85029a23 0x2bae16d8aea982f)) (q (w 0x2e545148d13893e 0x3dc07d811a9a2b 0x346619d88849a2f 0x11da68dc227049d) (w 0x2aca68ec4890692 0x70a68fc42d0656 0x14dc2f94d21809e 0x30c2691c2df091a))) (q (q (w 0x34840e34c3180de 0x2f945ee856a9a43 0x5c40e34bdd877a 0x3d44994d2582ee) (w 0x349e06888df01f2 0x34a66408c170721 0x226a4eac2d913a9 0x3242695c2d906a2)) (q (w 0xcac2e14d2d89fe 0x25d606389749a5f 0x324c08d80f90221 0x78c2bb82329927) (w 0x41414185e10152 0xa94312865b1262 0x186e205861a9a63 0x317a582c4271609)))))))) (q (q (q (q (q (q (q (w 0x28c6474c5f8806 0x14e625d8538991f 0x2e72634c0d118d1 0x17ec4fe4b9d8bfa) (w 0x1b8600a86e093fb 0x197a1d4c3a91685 0x17ec4f6465f8bf2 0x2f962498be493db)) (q (w 0x331a60ac1331829 0x125436d4cc781a6 0x2b7e1968ade8db7 0x2e6229ec4950a79) (w 0xcb44674b9985ba 0x227e2fc889e919f 0x3142636c8df18d9 0x17e43094c518232))) (q (q (w 0xf1e16683c68c27 0x2e225aac2e316a9 0x12d43214b89801a 0x191624a86448c87) (w 0x30c2617c00b185d 0x180c30a4c318016 0x18fe08a863e8c2b 0x34b256bc97315ad)) (q (w 0x17fc45f4d2d8256 0x29fe2fc8a7e917f 0xbc2548c1331521 0xb6418f42f1892e) (w 0x1c1e2fc8706863f 0x2612480c5fb1201 0x17ec57449858bfa 0x149e259852695d3)))) (q (q (q (w 0x250a380c4950e01 0x12c43de49438926 0xb1e30182c68f7b 0x2c92655c0291955) (w 0x17e42c94b25892e 0x2c4e3008b128b27 0x2a32583c5fb160d 0x124c5f34a8d8c02)) (q (w 0x113e2278bb297cf 0x287a620c5d11881 0x17f45f84a1f8b92 0x1ee624a87b897e3) (w 0x25fa372c4970dc9 0x17f45a5497f80ee 0x275e2fe89d69697 0x2fb2163c1d5058d))) (q (q (w 0x125c59b4bed8926 0x34a64e88d28966f 0xd4229bc1ad0a6d 0x236a237c05508de) (w 0x5345c348db804e 0x34d615789849a67 0x71269bc0651375 0x128c2634d398216)) (q (w 0x2c6e0058b1a9a77 0x147c69ec51d116d 0xc42678c089a7f 0x350e6448afe9a83) (w 0x6426a2c0210281 0x351e0e18d21035a 0x13226a4c2d90dfd 0x31c1b14d4b85de))))) (q (q (q (q (w 0x353668b811086c7 0x83a6a7c4dd1921 0x12ec2a9420f8142 0xbbc43e4d518972) (w 0x4341294d539072 0x355e18884329aab 0x35660a7814512e1 0x27b26a4cd490a09)) (q (w 0x35540e34d5b9262 0x944113820e9aab 0x34ac189420f8222 0x181a6afc97f1abb) (w 0x1bb451f4d6180ae 0x14c3cc46ed980e 0x134c5b585069ac7 0x359e063811c9acb))) (q (q (w 0x22426b4c3630029 0xc4a6b5c87d09be 0x14c1c9889b11be 0xfdc59d4d6d80ae) (w 0x50259dc2db05be 0x27f43ea4d6f8c6e 0x13be5b384ee9ae3 0xbfa6b9c4f30b7d)) (q (w 0x33461e42ff80e6 0x2c3c0b68157001a 0x31bc0a6811a82af 0x31c0668c2c987b) (w 0x35de610824e9aeb 0x35e643c84df1119 0x35ee43a84df1105 0x9326bec0151859)))) (q (q (q (w 0x1a5a6bfc14d019a 0x21bc0078013002a 0x326e64d84da9b03 0x24d45b9c0c716e5) (w 0x360e03b8c3d1aea 0x361642385791095 0x134c64d854f1419 0x362619d85169b0f)) (q (w 0x34326c5c5770ae9 0xe4201ec30d007a 0x15926c6c1c70956 0x110c3404d8f877a) (w 0x21ac2bc88729b23 0x1840db4d9390de 0x5409045338a66 0x365625b800f0026))) (q (q (w 0x1b826cbc14f1ac9 0x5408d4d9983fa 0x36761fc85a09b37 0x367e3a1839d1069) (w 0x36864458579110d 0x368e3c3848110b1 0x36963c2848110ad 0x1146d3c1990c75)) (q (w 0x18b43304da9822a 0xfec1fc82328cc3 0x1fcc2bc87f487f7 0x341e68387e49b57) (w 0x2eea6d6c403175d 0x16ba5ddc503065e 0x2bc3904daf89be 0x36c608381050156)))))) (q (q (q (q (q (w 0x27f26d9c3d51555 0x27f236fc9ed0dbe 0x36641284db592f2 0x282a6dbc02d0292) (w 0x282e21884350652 0x36e6197832d0b85 0x36ee10381fd0b41 0x293c6dec5310aa9)) (q (w 0x9426dfca1d08a2 0x370610282950136 0x35926e1c6291add 0xef45924dc582ee) (w 0x35266a48c909b8f 0x93a6e4c0cb04a1 0x1c6c32f4dcb829e 0xeac2ab471b8bf2))) (q (q (w 0x16fc57d85c29b9b 0x37460688c2a9b9f 0x71c4d580571b0d 0x53c64d807712b2) (w 0x8fa6c3c4a71712 0x1dc3a74dd383e2 0xabc0ea8b029bab 0x27543b287250a36)) (q (w 0x17d423c87631baa 0x1d7c24382e50e92 0x2c0e245876b0912 0x30c26eac1d51201) (w 0xd9c237835111be 0x29b43a78077141a 0x17d4491446f9606 0xabc0ea89b89247)))) (q (q (q (w 0x126c23749b98bea 0xabc4d7898488df 0x444035874e9607 0xb94181842b0e9a) (w 0x11ac3af8489090e 0x125c3ac8a5507ae 0x2c0a235c46f0eae 0x26e26ebc7690af2)) (q (w 0x2e6426e8765073a 0x1d443928dd71452 0x1d9c235843301a2 0x121c172874907aa) (w 0x122450b848b0ed6 0x125c3ac875f14aa 0x11ae23c846f0eae 0x170c2bb82571a69))) (q (q (w 0x17343b34dd78b7a 0x375c3b48b030af2 0x10c419580d10ea2 0x285c3b5846b085a) (w 0x122c3ac874905ca 0x295424b84870912 0x11e43af846f0eae 0x11be03b8d8c88d7)) (q (w 0x54009800f0d65 0x3c08e4b0390c6 0x3c3ce4d8d802a 0x375e41680150026) (w 0x2e126e3c4a31b8d 0x128c4284dd989e6 0x37762cb8a4e9bb7 0x377e09c817d0385))))) (q (q (q (q (w 0x201a513ca271555 0x6440e24de183e2 0x379600580291bc7 0x3c33c4de782b2) (w 0x37a642f8013002a 0x2442643c015190d 0x24426f5c32b0662 0x1c7a6f6c327065a)) (q (w 0xffc4734def8bf6 0x31161de8c449be3 0x7e42c486490ded 0x160409141f9842e) (w 0x1834420813d14ca 0x21c021817f09b6 0x26fc1408139003a 0x1de40f88c4b1ba6))) (q (q (w 0x204c41e879f108e 0x22d437488ad092e 0x17f41608665123a 0x1c464d8314810f) (w 0x2e4072811114b6 0x312c6e982830272 0x199448e88b5115a 0xa7c1bb82c1010e)) (q (w 0x1d62043c1f10bfa 0x211c043864984ba 0x12f425c85bc810f 0x13c0238c829be7) (w 0xbbc19d8874808f 0x2212641c38106fe 0x17f447f4df58d6a 0x180444448ff8d6a)))) (q (q (q (w 0x97c5854df78c06 0x322c4ba8c3c9bf3 0x37f617783809bf7 0x1182511c1311445) (w 0x195c47049039206 0x286e1548a1a9bff 0x86c2c48bb70ded 0x380e2ad8b0e9c03)) (q (w 0x19f2569c15115a5 0x53c6e24e0589d2 0x740a14dc591e2 0x134c6928d649c0f) (w 0x11641f389de9c13 0x2b1c6a284c688b3 0x182435d863509be 0x9ec29f851293bf))) (q (q (w 0x382e4e585129a8b 0x326a706c06f0389 0x1d44d54e0f98ca 0x2d1e1a58b469c23) (w 0xe3a4eec6e913b9 0x3d447a4e138696 0x385e1d685549c2b 0x170450e84530a06)) (q (w 0x51c6804e198b7e 0x14a631585289a03 0x18ae47781ad1921 0x182a4c3c9870bed) (w 0xe4270dc1d903ae 0x1ad270eca1516ae 0xf142b54e1f8396 0x388e07289349c43))))))) (q (q (q (q (q (q (w 0x22d46e982830172 0x25fa712c1f1123a 0x7245ff800b0062 0x38a60ea8c729c4f) (w 0x22b2715c1cb19c9 0x1622716c07714ae 0x3641d585191626 0x21142f085e307e6)) (q (w 0x29c424081050dee 0x1d6405f87790c1e 0x7bc0e481390482 0xa0c0be818103ca) (w 0x22b452b8a671366 0x247441d879f1026 0x24c43128665116a 0xa7c2fe82c10cce))) (q (q (w 0x178c286846081b3 0x199471680d89c5f 0xa7c2fe87e50582 0x17342ad87e50c92) (w 0x21a06cc7fd1086 0x38944138843094e 0xa7c2fe82c10cca 0x3643f28649108e)) (q (w 0x89452740878ffa 0x38961d1831e81b3 0x2b6a716c057147d 0xa46044adb88f2) (w 0x38c648b849e9813 0x1822719c3e90b15 0x14bc3054e358c6a 0x377e6ef82809c6f)))) (q (q (q (w 0x32c25a0c5771681 0x171c4254e3989fa 0x17245334e3b810e 0x212c71d8847135a) (w 0xaf433288b5010e 0xa743ac87e504ba 0x38f60e587fd0ef2 0x211c0f88ddf1895)) (q (w 0x199448e88b51c76 0x1f943ac825d0582 0x38f43fe8779053a 0x38ee2e48a569bbf) (w 0x8a465a81ab0565 0x154c47784ff1c32 0x15522f4c5ed0bd2 0x2b122f6c5f31bba))) (q (q (w 0x17b42f2852d143a 0x180c42488450bd2 0x21c425883f0c02 0x26aa2f4cddf1c7a) (w 0x22d44d64ac580ae 0x293c1924cb58cca 0x2114192c90f091a 0x377c30086031092)) (q (w 0x17a4043884b107e 0x17a62f785bc810f 0x26b26eeccb71c6d 0x14644d04ddf8c32) (w 0x132c18e84f09343 0xdc41724e19898e 0x25de2aa89771c6f 0x19c61f386710789))))) (q (q (q (q (w 0x15aa043c0870f95 0x25da719c5671c66 0xa743bc497787fa 0x24c471782849c7b) (w 0x199433388b50d4e 0x9b4137860a9c7f 0x155c2988b8c9c83 0x26842ac4b8d8aaa)) (q (w 0x2c142ba49a18b7e 0x8041284e438496 0x182c31985911c86 0x84a721c1c50312) (w 0x84e1428281011a 0x30ac1278d2119cd 0x89c56c4ce7829e 0x128c2b5422795ae))) (q (q (w 0x30066908c0095af 0xa5c2f94e45828a 0x140c19885c09c8f 0x2b32724cb9f0b32) (w 0x2c5c2954acd82f6 0xd6e1ad852a962f 0x145a725c6f71c65 0x39362518a9b0da2)) (q (w 0x393e1118229049d 0x3946160826b0eb1 0xa7c2fe88ad0cca 0x394e42487fd1096) (w 0xb040e5825719cd 0x395614f85fd173a 0x95272bc0771355 0x2f1c5e24e598ae2)))) (q (q (q (w 0x20fc2e68a570756 0x131418d85ac978b 0xd8429187bd08b2 0x177c1f3809103d6) (w 0x228c6218a650cbe 0x1aec36786e91262 0x128c33286670cd2 0x211c6c28e510123)) (q (w 0x1e7c41e8813178a 0x1ff4425829f0bfa 0x210c4208e531092 0x25e40e58cea88b3) (w 0xb040be866b038a 0x1d64533826b1366 0xa7c2fe8a5700ee 0x73c4ef4bc58ffa))) (q (q (w 0x227c5ce8b750e16 0x361425180910bbe 0x146c5e285cd108e 0x21044218459108a) (w 0x8d43cf883d1026 0x1ff4425829f0bfa 0x1f2c72980871092 0x25641358c5a8123)) (q (w 0x295c03b875914ce 0x211222cc0870ffa 0x36142ef851b1b0e 0x24c442184590b9a) (w 0x394c0488e550cce 0xa7c2fe80870f96 0x24642487fd1096 0x1ff222cc51b1089)))))) (q (q (q (q (q (w 0x12043bc489f94ce 0x277e14f85fd1c7e 0x30f40a2806b1c85 0x95c25487b11aaa) (w 0x2e741608e550396 0x17f42e9889f13be 0x2443fe884b053e 0x1f2c41d8843010e)) (q (w 0x351c26e8af693bf 0x168a4d0c5551342 0x177a2d1c84b0bfa 0x28742bb88e908b2) (w 0x131c26e85c30b7e 0x4e438e870b13fe 0x21046aa84a3115a 0xb0472a81cb04ae))) (q (q (w 0x173442385a3173a 0xa7c2fe883f0f96 0x21c04887fd1096 0x7e222cc9df1086) (w 0x230c08285e107e6 0x22d431289310506 0x7e624086650cce 0x7146c1814d1ad9)) (q (w 0x39540e58257038e 0x1de40fc8b9d0582 0x227c03b87590ab6 0x8d441d8a570ba6) (w 0x1ff4425829f0bfa 0x21c04884590b4a 0x31b406689a483f3 0x127a1f9c077126a)))) (q (q (q (w 0x34722d1c5c115b6 0x287422889df87be 0x153c2d14adb907e 0x35a461e8adb0b86) (w 0x20fc0eb81d91c82 0x2a241bc89fc8b47 0x19ac4bc86650d9e 0x36fc5038b8c86f3)) (q (w 0x23d41a789ee940f 0x2bdc035892895ef 0x293c1d68487007a 0x39046df8b99140e) (w 0x34b41f985cd107e 0x131c2288a32807b 0x35544d08139149e 0x21142d1803d807a))) (q (q (w 0x20fc1f9882706f2 0x24c433286bb1096 0x210c42084a30cce 0xde604385cd108e) (w 0x3ec6348d3311e9 0xf21f9c08701ee 0x1aec1f9884b107e 0x128c33389310cca)) (q (w 0x173442388431082 0x75439a403d810e 0x72c01e88450b47 0x212c14f85fd06f2) (w 0xf62e683f30ffa 0x31b40638adb1471 0x361c64d8077126a 0xfcc253814f1712))))) (q (q (q (q (w 0x19c21bcc0870b9a 0x310c2f0812303ea 0x266449881cd14ca 0x15dc26386bd0e6a) (w 0x20f42e185c109ba 0x1ff414f85fd0f3e 0x2b6c61e46718946 0x35a46df8ad89253)) (q (w 0x2fcc338892906c6 0x355409c81450eb2 0xb040e5825702c6 0xde4420803d173a) (w 0x115c2e6884707e6 0xa7c2fe883f03f2 0x21c04887fd1096 0xf63e584591086))) (q (q (w 0x1de2048c3ab1c39 0x22ea0fcc601161a 0x1dc09c882705e6 0x18240e281c30c0a) (w 0x5f40c0817f03ea 0xa14141826904ca 0x7e40e58e3d0582 0x20f44098a9b0cb6)) (q (w 0x71a0fac6010f3e 0x326c6c380771b8a 0x7d4420814f1712 0x180444f88ad0cca) (w 0x210c3fe88471092 0x21c01e85c7094e 0x7d63e5803d0b92 0x386c305852f0aa5)))) (q (q (q (w 0x128c26384dd173e 0x4e40a781451082 0x9540358c6883f3 0xa0c0be81e30392) (w 0x7e471e889f050a 0x22d404385c7108e 0xf442187fd0d76 0x22b430188450f96)) (q (w 0xde601e85c903ea 0x31c0e281d51975 0x7e4128817d108a 0x18644ff81e3050a) (w 0x35542fb871d154e 0xb0c16081cb04ae 0x211c3fe8e3d113e 0x1994421803d0b8e))) (q (q (w 0xfce04381f506f2 0x145c288817f162d 0x209c35e833b0da2 0x30f472786b703f2) (w 0x386c2da83630be6 0x14b41d685550aa2 0x251450e845306aa 0x20f412b826304ce)) (q (w 0x211c3fe85d50f3e 0x211404387590b8e 0x1afc1bf4459907e 0x1940e1833b03f2) (w 0xe544e781ab104e 0x36fc2aa85ed13c6 0x20fc1368e411bba 0x14b470b41f9810e)))))))))) (q (q (q (w 0x72c0fc8945143a 0x38f441f8459057a 0x361c42084a30ffa 0xde43328843108a) (w 0xf42e3884703ea 0x180c4228325010e 0x7d401e883f07e6 0x39044a241f59076)) (q (w 0x20fc296852f143a 0x17240fa87ca83f3 0x51458741f5807a 0x361c03b809086f3) (w 0x171c41f85c914ae 0x23342634091810e 0x199445a86bb050a 0x210426f84a30582))) (q (w 0x22d4142817d12b2 0x9ac71e82c10cca 0x295c44f80770eb2 0x17d43fe85c91086) (w 0x21c2e388471092 0xf40fa8091108a 0x918f96 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14499438098204019736582),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(26,3122240455364105195389349438561857214248787978),(30,138552827920470),(35,584376614251204040031361687691),(67,117660227911766),(72,1117022464322781270),(108,9187573055923462897873),(141,91819019944070),(142,94018043199622),(143,98416089710726),(144,124804368777350),(145,14905419600110310195234),(146,92918531571846),(147,95117554827398),(148,99515601338502),(155,194621209362531),(160,1324087979945549830),(161,1324114368224616454),(170,8523413684433464967302),(171,599232499111769452597506089134),(172,1035927981128999046),(181,127243279689435022388150280),(193,1342104577746755594),(194,262473513392650549699564290058),(198,102266259734699),(199,95669055742090),(200,102266125508746),(201,102266259726474),(210,16309092526),(211,126034501461787381667807244),(238,16107577518),(239,101717040857265),(250,117660227190870),(251,11289668611578937106450),(252,76473745654671819343847510),(253,2312442300355490579888528234397714),(261,837771247731761298),(262,56826413423925238221193362),(263,74055635513298410416554126),(265,52174511276858908223245567086349860904),(271,126034796609696959604080660),(274,1121529914053157077),(275,5111783787408652626005323712716967),(285,1425502),(313,16644513974),(314,3449203),(323,4722789853673566847002),(337,11585118260682304167978),(346,16912982202),(347,569519219266552935536223912070),(355,37783101309053011734274065),(363,14794739153262386675778),(376,103375480398456633684475911),(379,12027664488512367419398),(380,2069053393575331976329668780900358),(383,132505044328583),(399,8486488679886492393677),(402,1139547611097497821),(411,2028466290842674116885172300431366),(412,1139547609419415733),(414,136903627784342),(417,12175256455500821782538),(429,13429788193594314154028),(432,1630361895557636173),(433,101167352160403),(444,73146875104243433854066857),(468,1121528814205788361),(474,2028466291749516060052333485178886),(482,12470404365078758055954),(483,282280555275775397087943393298),(494,995415378779332754),(502,1121521666105155791),(503,1035943925054292115),(509,7859263338288086687922),(540,122408203798455938494070850),(542,114363102478407),(551,9187568539678377894089),(565,14831837208),(567,9150634513636217192623),(594,194620672491619),(595,1982691),(596,1884387),(597,136355079839911),(619,1121529912375042229),(630,13282160193960348811304),(631,2434149150677748454006948261855266),(632,13282196226605859799080),(641,1080992019110232232),(642,1117020816129196200),(643,1117024664621220008),(644,112163609231488),(659,2535581007851665260734022372622370),(660,2271899778577775211286597128749090),(661,13429788193594314162220),(665,623994322876126891871718162570),(666,138554573168812),(667,131957301805227),(668,138554371711148),(670,103367400792108542938767439),(708,13724918087124272185396),(709,13724936103172250435636),(713,37783396497502685851615326),(718,1135043461982863572),(719,1117027414004367540),(720,1135041812513849524),(721,117655328178225),(756,9335174027911947329752),(763,28992077918),(770,14351864145614343323654),(771,8486466158039661658246),(772,14315123789751604543522),(773,963869287847886934),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,37783396492986990253768733),(778,4612194984014522048529),(779,1544765462205054998),(780,3547451),(781,14630510679),(782,3481873),(783,3449113),(784,3547417),(786,3416349),(787,3547421),(788,14499591230488700059682),(789,76171514199765414411894955),(790,14794739135668052885538),(791,14499591248083033849922),(792,3187043),(793,9187573042176412975271),(794,3186983),(796,3187015),(797,247605539200120032794440384522),(799,19949416044135956002979846),(800,3219763),(801,297140974714950986839901093940),(802,38689869442725882091987023),(803,14315123807345938333762),(804,117653516001335),(805,14647165200672710262850),(806,9150012935513577930774),(807,2974007),(808,3449143),(811,3547447),(812,1441222257623359536),(813,3416379),(815,14020088512500852293692),(816,11695686131284848214050),(817,80273610948675),(823,3547457),(825,2028448957264014187361744988487686),(826,14942313105852063088706),(827,80273610948709),(828,1035908187906162790),(829,1089951383434608754),(830,15052993570294320398402),(831,1080944184179867760),(832,247614002861602096447494873094),(833,80273610948636),(835,3023183),(838,38690238422652149052342320),(839,3514703),(841,3187027),(843,1116972981198831736),(845,3383639),(847,3449175),(849,3514711),(851,3383643),(852,3416411),(855,3514715),(857,80273610948714),(858,1441220604195176496),(859,64685206127272410331078795),(861,3383655),(863,2941263),(864,1121528813870399686),(868,1544791853705740358),(871,3383659),(872,3416427),(873,264948790558054204299589271594),(877,100949254004974105169363023),(879,37783101309053563100954672),(880,1026919683100868776),(881,73148498570860252624249006),(882,284757342233196325944452268046),(884,3383667),(885,35063091988392191936053318),(886,981898531509231771),(892,2842959),(894,492728548786953075409384194062),(895,138554371571884),(896,284757342233196325944452268058),(899,4612231017210325631005),(900,623996742093014362358575358152),(902,1508769654561849426),(903,623996742093014362358575366344),(905,626472622171585122908373622984),(907,70375052902448),(908,101716705263788),(909,4612231017210527318076),(910,28186771550),(911,28455207006),(912,16616688715103144019930474951534026758),(913,63145348290971402350547985950191345693),(916,1085489020191482032),(934,80273610948632),(950,100949106390483070995275783),(966,80273879416966),(968,819735405792378934),(970,837749804301860922),(972,792729753094414482),(974,927821796849270862),(976,1135006073687965820),(978,981864992377716826),(979,36573511334576542389084185),(980,7822338331537795268742),(982,1441222253462618141),(984,133603012305043),(986,23287824478),(988,4722848418613416312911),(990,2454431560583041301546289728946210),(992,986407080079573139),(1097,11677868081),(1098,196819561537603),(1099,196819561537571),(1100,125359158403281),(1101,113813011112078),(1102,136347495833649),(1103,981902378993893403),(1104,68725785362461),(1105,3449209),(1106,3088705),(1107,309521583996834513706558095408),(1108,1441214009541328913),(1109,13872496542763753201752),(1110,27717009502),(1111,4722911482202540408888),(1112,36574175471426185153871897),(1113,36574286196931022469922886),(1114,3383611),(1115,2028448957264014187371642338213922),(1116,3481959),(1117,38689869460746878073749542),(1118,4722911475605470642232),(1119,4464634545523806421080),(1120,15200693644017212915768),(1121,85837127803408787347546131),(1122,74962256293719262832951494),(1123,972895730972352647),(1124,8523422700980246069390),(1125,8412692695292820635790),(1127,119861331747017),(1128,28723642462),(1129,4722789852024635015190),(1130,131948912025659),(1131,101167352135703),(1132,113811266068646),(1133,118211594018951),(1134,911162559004888571988586995760),(1135,118209782169742),(1136,1396182408629731366),(1137,981899081869263046),(1138,1666466560019808338),(1139,1135043461982617785),(1140,132506722082992),(1141,574470071142725062103885766746),(1142,2629947),(1143,1121528814205984944),(1144,1044962122311065775),(1145,963866537121988686),(1146,963850593868234838),(1147,100065155334198),(1148,1134987380043858044),(1149,819735406127923254),(1150,3481935),(1151,37782916774041237999517744),(1152,37783101309055213106495517),(1153,232760536037143348928926007322),(1154,316950432973840415854866948125),(1155,1135026967227105375),(1156,1134987379708313724),(1157,1026942225773895887),(1158,1040449725382910154),(1159,139103523545288),(1160,1094495120471548102),(1161,119856364732494),(1162,119861129502799),(1163,125358554357967),(1164,981902378725531702),(1165,125908712865887),(1166,3383607),(1167,544999332492312632),(1168,3505129099475332309014),(1169,3505133605823738855446),(1170,14765719633),(1171,2810191),(1173,1117010361103884343),(1174,1117010367546572857),(1175,1040432131183337622),(1176,3416445),(1177,824241204979908742),(1178,113811198787734),(1179,113811266068650),(1180,102814740168794),(1181,96217603424395),(1182,102816082477195),(1183,9150283194377475915866),(1184,3383631),(1185,27506309415048039130251290),(1186,1139547611097399480),(1187,9298280537558256320614),(1188,136353804197974),(1189,1135022013384884302),(1190,1139547611231748312),(1191,1139543210836205744),(1192,2941271),(1193,1544791853705510950),(1194,995415928132460742),(1195,1044962120432017583),(1196,1040432130981970062),(1197,1135039612819472588),(1198,8486484121853924925523),(1199,8929260079443331440723),(1200,16911933499),(1201,126456320278589),(1202,133053390143549),(1203,842269348726947979),(1204,16912859197),(1205,16912302141),(1206,13318846477486608433158),(1207,972895731307430035),(1208,74962293209726508034556072),(1209,16711983288),(1210,102816686727315),(1211,8892357585753643548848),(1212,3481969),(1213,309521584070648513799190675530),(1214,127007553347719),(1215,981898531509231754),(1216,981898531508961418),(1217,209465555517496),(1218,563013731270230072),(1219,4722789854223926640666),(1220,13688060625574446301264),(1221,316950433453554850310979813432),(1222,226507985748024),(1223,1445688469694595098),(1224,1044962122311327951),(1225,119860593279071),(1226,2028404384168011861222355525255174),(1227,113643749955256794804297784),(1228,3416435),(1229,3088755),(1230,136346555850807),(1231,936862532081139847),(1233,13651153631026661179442),(1234,69521315265629591570571398),(1235,13577380161132188794897),(1236,102266461053066),(1237,837765749099577482),(1238,11585073225236054728730),(1239,16643465271),(1240,1445688469694529562),(1241,4612113892831339560986),(1242,4612194984016132948048),(1243,1085492868750647503),(1244,37783101295544413486030865),(1245,10335928343),(1246,113643491664804369251631160),(1247,34760122461037761619271706),(1248,981851245260513335),(1249,13651108582383788974135),(1250,1117027414004408500),(1251,75264524642109967228846280),(1252,34760122465543010514051094),(1253,3481963),(1254,8892375575410322546830),(1255,103915594293390),(1256,96218677321870),(1257,837765749099683982),(1258,1135039611141693582),(1259,563001634427650090),(1260,1085497268072218825),(1261,132505110683753),(1262,562165746292053944971454513336003915743298),(1263,599229175598909293377459732619),(1264,9298086821201158496334),(1265,132505916866767),(1266,932341339932147846),(1267,113643491624267574021652505),(1268,16107552817),(1269,1396207697464320022),(1270,14020088508102268911676),(1271,8117553797862142460051),(1272,3023191),(1273,8412683686994054316182),(1274,8486470663288824971407),(1275,8486470663288824971398),(1276,118211393167510),(1277,8412683685344585539734),(1278,13577366650333239574576),(1279,3449191),(1280,69519986937908557633470598),(1281,1040449725315760270),(1282,1026942225773961416),(1284,118211594215559),(1285,8412710711340798935190),(1286,114363102478511),(1287,1085485721589465289),(1288,120410952851598),(1289,131953543487656),(1290,74962293209726508034818248),(1291,125358889951436),(1292,1026938926433427591),(1293,15089999657227509891106),(1294,136904500256972),(1295,9187523509179930837204),(1296,100616455241779),(1297,16644513965),(1298,1026938926232289430),(1299,68916926151810173283926151),(1300,76171514204269013838266580),(1301,125359158419656),(1302,995415928669397142),(1303,113643749955257344492765209),(1304,128457260727661745998151750),(1306,136903694032953),(1307,75264635363109006095352008),(1308,9187559531376926834827),(1309,1914089222441615402),(1310,13761721467540317995042),(1311,113813011087535),(1312,15680308985535077679152),(1313,8043744266731232739423),(1314,8486326530506415587462),(1315,125908712800351),(1316,16616688732438838669006218255830958086),(1317,1117012568180719711),(1318,8043708237934213775455),(1319,132506453704913),(1320,9298280542513307254996),(1321,981897980679020598),(1322,119860592631832),(1323,119861130412127),(1324,125908444364895),(1325,117661570023519),(1326,7896134285344537362527),(1327,117661569466463),(1328,117661569376272),(1329,1080981572138434655),(1330,13651113095330943262770),(1331,981902372282785819),(1332,1035947775424774239),(1333,119861130149983),(1334,119861129502744),(1335,12215238713),(1336,940872212958198064136441004061),(1337,1080983771698561119),(1338,977398780709625990),(1339,1094477526070509718),(1340,4722636731286236299290),(1341,1121530462063894697),(1342,136905573990569),(1343,4612231017210527285304),(1344,4722789871818260496410),(1345,8486479672687237652682),(1346,175930249510941),(1347,7505387856700126030729720984199195),(1348,13356005721448725102666),(1349,1121528813870252208),(1350,113650834045464184061886489),(1351,9298244508218461757648),(1352,8892375597952793968813),(1353,1040449725517127830),(1354,114363102093451),(1355,95663350538263),(1356,1085494518957400233),(1357,27918336094),(1358,4722929496601989464156),(1359,113809789468811),(1360,9187577559523492823249),(1361,69521130771167260804972683),(1362,576529478088851485),(1363,4722789854223926706202),(1364,13577744960948678787176),(1365,118761685926023),(1366,114363102478471),(1367,175933739761724),(1368,132505044336775),(1369,8486475169637500305608),(1370,8486466158589753508040),(1371,109413756493959),(1372,1121523865061089449),(1373,75264635363109006095343816),(1374,136903963369680),(1375,14765654105),(1376,76171514199763214113824972),(1377,15906570445),(1378,7490215859675513274510),(1379,13208413754460270772294),(1380,950360688727310483),(1381,1121523315976634537),(1382,1040455771153162409),(1383,1121523315976364201),(1384,8560329705974331457736),(1385,1040455772629491847),(1386,1121530463808970968),(1387,13651108587333000773682),(1388,5111783787408652626005323712725159),(1390,11677933625),(1391,1089990971021205705),(1392,7302553858654636807934968194465862),(1393,9187514494833246453960),(1394,76171514199764864455123152),(1395,13761568335255637671942),(1396,4612194982365254606896),(1397,131955691233486),(1398,9187573055923462799573),(1399,2271889873848535090615370251567138),(1400,5132066196709925222530982016852142),(1401,1040450275608510671),(1402,1121528814205984976),(1404,4612231017759879962649),(1405,1135041812513890484),(1406,827009236169686802115452338255),(1407,98967724851368),(1408,136904767873081),(1409,98967590600810),(1410,119861331779735),(1411,616559428347343398083389521968),(1412,1121523863249158325),(1413,70375052869680),(1415,8929061902373466046630),(1416,2312442300053332916468614301057042),(1417,8892393607397393498168),(1418,18943669405368483423012558906721632274),(1419,2515296122368525333366585419956258),(1420,118761685827767),(1421,119859250946183),(1422,145657470096019569166547312004427082432546),(1423,100615380738099),(1424,1117024664621359281),(1425,1094492920239800467),(1426,2170475350252355925755882562535503),(1427,1040449725516931207),(1428,70375052902456),(1429,132505111232621),(1430,940907275311942854472238596145),(1431,842273746773524627),(1432,569518312424587249826945130696),(1433,13208386729564038815814),(1434,69521278372141998269890760),(1435,284758853980834210783664201807),(1436,8523377664984039940300),(1437,1080982672120635598),(1438,940909693458729988909940834361),(1439,127008090284167),(1440,1666466566462398514),(1441,1121528814205796553),(1442,4612231017210124394521),(1443,8080624277619236724887),(1444,114852675792886373922201692),(1445,68725785452592),(1446,4722875446807511892016),(1447,8929206035155875692742),(1448,8929264583050610270409),(1449,133056478109894),(1450,9335174029561080512725),(1451,132506990485703),(1452,132506990485680),(1453,1103507267192979656),(1454,130305953980554),(1455,972895730904776839),(1456,916177787583101432530488442964),(1457,118761685434439),(1458,1012658830855501803807421095942),(1459,13318999609771288756258),(1460,1116992766971658265),(1461,127008761258150),(1462,1040450275608289415),(1463,8412683688093364576391),(1464,226507985715248),(1465,101167351947411),(1467,118761685827719),(1468,10067492891),(1469,138553297944777),(1470,623997044361353740367232049351),(1471,921139219441970303187357958226),(1472,1135039612752363721),(1473,9150562459340244369536),(1474,8560329705972183711912),(1475,8929061901822569136274),(1476,1089998115900416135),(1477,136905574121529),(1478,75264524628591471362441389),(1479,1121521666105204940),(1480,1121523315976560841),(1481,8560329705974532849870),(1482,76171514204269013838307544),(1483,623997044361412295409798979800),(1484,9298280542513911234761),(1485,1441222257891827768),(1486,175930249535536),(1487,1139547610493149365),(1488,4722888963654916227154),(1489,76171514204266814009647305),(1490,1135041812513849533),(1491,1121523315305275561),(1492,97318457401512),(1493,14295613568),(1494,136903627743435),(1495,5111783787408652626005325860470984),(1496,9335174032309725266120),(1497,8929206035155875651785),(1498,936862535503929483),(1499,15089945614031377539106),(1500,1026942225639629000),(1501,8855486620551492485288),(1502,1094493471136735379),(1503,1135039612819472587),(1504,1094493471136465043),(1505,8043748804420351656137),(1508,1026942225236975816),(1509,9187564043226314367183),(1510,544759813907237043329574289551),(1511,13208332681419164295238),(1512,38689869249053503781265430),(1513,66499000698578623949652118),(1514,13355924648406880313355),(1515,73148055835491134084399250),(1516,1040450275608486035),(1517,74962256293719262833090758),(1518,284755831186615783449415794710),(1519,1666466560019677234),(1520,138550679412790),(1521,100067437764751),(1522,12618090910408166268950),(1523,12618090910408166268998),(1524,114852675792881974466011165),(1525,4612231017210124402744),(1526,34760011924705551143452694),(1527,819748601811025974),(1528,562982392235900954),(1529,1441222253462593561),(1530,819754099772031030),(1531,13651153631026661310546),(1532,1085463729074946190),(1533,132505044336782),(1534,981904030141407378),(1535,8486322025257252274310),(1536,837766299459616934),(1537,139099765039242),(1538,1044962122311000233),(1539,114363102445743),(1540,1049465169229701263),(1541,1040428282691272873),(1542,1085497266528559277),(1543,614091105752709613889171071176),(1544,96218677100583),(1545,972895730300936330),(1546,9335169526511208620205),(1547,70428415436174596618125454),(1548,64987511274563023641067655),(1549,4722636731286102032410),(1550,28714165179373609868795926),(1551,73148055835488931839885447),(1552,98416425255046),(1553,69520097636387947350704262),(1554,28714165179367012799029270),(1555,69521315270132641979064454),(1556,66499000698578074529382538),(1557,1040432681274695830),(1558,788210208669253766),(1559,64987400589598832329089163),(1560,7933036814229268979851),(1561,4722614207239979999254),(1562,1441222253462552605),(1563,842269348727054478),(1564,1040455773166624934),(1565,69823804979453883109982342),(1566,828762948495360138),(1567,599232499111764944048062873734),(1568,968382784086392978),(1569,13651113095330943262802),(1570,111829918476942290041921591),(1571,15369437304),(1572,1878064824006098994),(1573,11437499272096421175334),(1574,125908511481958),(1575,8412692696942356586638),(1576,29922832695026112912244742),(1577,1044962121573064870),(1578,15369633904),(1579,8892393611251523592342),(1580,128107534688406),(1582,1121530462130905270),(1583,134706416558269),(1584,599232499111764944048062873743),(1585,118207567044679),(1586,127008760782983),(1587,1878064273109434418),(1588,100615448510550),(1589,117659959222411),(1590,824243403734728790),(1591,101167352037514),(1592,1121528813870399654),(1593,111225898279992691517685777),(1594,8043744287073070301279),(1595,9298249004114326233178),(1596,9335092958170114023623),(1597,34760122461037210118594582),(1598,138554572284028),(1599,121510666264714),(1600,1049465171377447046),(1601,827013462945659626067772170254),(1602,1035947225669755014),(1603,8929251051358054056050),(1604,8412526042313250930856),(1605,102816149790859),(1606,842269349062525062),(1607,133055739748507),(1608,1135039612819210412),(1609,842264949606695046),(1610,99517547561103),(1611,1085463729074913426),(1612,1035941725024346255),(1613,8523413693231168536710),(1614,101716571013289),(1615,127008760971335),(1616,833262149740863630),(1617,102816552026166),(1618,824254950485901447),(1619,977399329055998120),(1620,69823066965553753801965702),(1621,532377693099126095157727977610),(1622,616567892894588977933123772566),(1623,9150634525731381903510),(1624,1085495068847669424),(1625,127558852501670),(1626,11843327642267988451354),(1627,102266997956777),(1628,100949253964441708053258310),(1629,96217066496016),(1630,73148055835466941607329927),(1631,96217603424391),(1632,118209245298823),(1633,9187577545776107536564),(1634,968374534997622918),(1635,968374537145409671),(1636,8412683687543608770707),(1637,8929206032404344619136),(1638,842273747109200022),(1639,118210855911559),(1640,7600842269375960531078),(1641,9298248997517256466510),(1642,1089939837421527146),(1643,1135040155125456912),(1644,8929205985121787617370),(1645,56826413423925238221193367),(1646,8486321992267675230262),(1647,96218677297287),(1648,127008962691278),(1649,1040455770549117063),(1650,96768768532615),(1651,1040432681274704047),(1652,6789226075725338370219),(1653,111225898316026438285582384),(1654,1135039612752527561),(1655,4722848418062922276878),(1656,96768768688143),(1657,1085492869287575764),(1658,9335174027362191507637),(1659,104576031423286146071388186),(1660,1508763056686776390),(1661,4908912642396202648349303235002568),(1662,1117024664621359272),(1663,131957033476281),(1664,1121523315976298665),(1665,9187528014429429596364),(1666,9335137994166052184264),(1667,1117010367546597430),(1668,118761685573767),(1669,1117024664621293736),(1670,891813343278465159),(1671,828762946549137542),(1672,1089987120784113843),(1673,1080984871345234126),(1674,623997044361407792359927382222),(1675,120407731691654),(1676,1134975281925840971),(1677,1103483076057931942),(1678,986403780873633931),(1679,8597218685024632193230),(1680,96768768655499),(1681,9335151511561802580140),(1682,128104850071694),(1683,968376736503939206),(1684,576949579437753854169768378502),(1685,981898531710288010),(1686,1135044011469701289),(1687,1121515067961565368),(1688,69289822828910869462437631637948964890),(1689,73146875099735434166681735),(1690,563013731270197277),(1691,10334953487),(1692,96768768688283),(1693,13208386729564038815782),(1694,153825742750172195952898288667683769876514),(1695,18777556488058129388781529378379333666),(1696,128106460790951),(1697,1026919682899542184),(1698,7342512083313423121744144143638577),(1699,1067455378080784550),(1700,623996742093045888653330841768),(1701,13208337187767973437478),(1702,986380137682550918),(1703,1135039609061081193),(1704,16175112368),(1705,9298194954321929101383),(1706,828762948562706598),(1707,69521204589668203077222534),(1708,614091105974070521880817033383),(1709,15385147569556775731260),(1710,569518312424582741825109966982),(1711,569518312424582728630970433670),(1712,69521130766643865874161798),(1713,792729752087707787),(1714,9150666051479267508390),(1715,824252750187544710),(1716,8412544060559849750675),(1717,9298276032309361516649),(1719,1765440743427858438),(1720,13577587333312453148720),(1721,1121530463808970936),(1722,824254949210833034),(1723,6789226069126523469958),(1724,9150675058121249792105),(1725,1117019159009247337),(1726,564555066033151200969620537478),(1727,828762948696924295),(1728,1116991675178483832),(1729,932346290217803914),(1730,9298249001915302977622),(1731,73148904457777767224107183),(1732,13355924648408021327914),(1733,1094498968359288949),(1734,8412526040113959207050),(1735,13651113095330339184727),(1736,20106601897586539520666268628722851846),(1737,1135043461781430389),(1738,124806650757288),(1739,74962256293718160435437736),(1740,8412557571359201657000),(1741,68915413320611904489603206),(1742,1135041812513841332),(1743,1089984367172657233),(1744,9298249016208954138736),(1745,1117012562744901725),(1746,1089990964980629597),(1747,247606446115881701447854997514),(1748,30225912776728252397215784),(1749,9150675031733708955702),(1750,41875732793879927379801613684080050376),(1751,113643749955257346237980728),(1752,3166841946425577600608726120151796729356886022),(1753,1094495120471548039),(1754,15680295474736128458800),(1755,68915671629080378624761991),(1756,136903225057464),(1757,9298262511619103187123),(1758,1085481873164337325),(1760,6936818046012461760659),(1761,247604330274300416515931127814),(1763,284758551638698843234070356047),(1764,968375087236792467),(1765,1040432681274720431),(1766,132506722099376),(1767,9298280542513306992820),(1768,1040449723772100783),(1769,11437499272096421175318),(1770,37783101309055213106339857),(1771,927840490828922958),(1772,75264524642109965081100456),(1773,8486484121854260568154),(1775,15975398314778928013338),(1776,837732759723499571),(1777,6862981525173181726858),(1778,6862981525173181931655),(1779,569508639837294579293726507175),(1780,1035926881885814886),(1781,1094502817254269129),(1782,1094495120404390089),(1783,233104854622302),(1784,1135043461982658745),(1785,16711983320),(1786,11807051172558286553136),(1787,16644964481),(1788,576527279065587760),(1789,842274297670402223),(1790,100949106390486919353589774),(1791,1950125162796302374),(1792,2434178864865948503441732438204450),(1793,6863017558368784269427),(1794,1010195646232350740450671951938),(1795,1324114368224616471),(1796,74962256293718159898493070),(1797,1914089222441812010),(1798,932341891634380939),(1799,8523413693231168536719),(1800,7637789812264853913735),(1801,986402681496125579),(1802,7896048721899419648086),(1804,891425031574052344718489354278),(1805,8892294512816187367510),(1807,1441249195926708280),(1808,7505328435577908255056601729613842),(1809,113811198754843),(1810,1035948325181448397),(1811,69521278340602505079373966),(1812,13577380161131920351249),(1813,96217401974833),(1814,932353986262294667),(1815,517286689427102108695301729244003095109658),(1816,1026941675816779983),(1817,921139219441970303187357696050),(1818,10884029392041627942946),(1819,1067478470845169864),(1820,9187564041576107286704),(1821,139102583898207),(1822,117653516034107),(1826,6863013050920530706601),(1827,1139544861982818365),(1828,626472924366146514227314466984),(1829,1010270902270517682980094640178),(1830,38689869460746878073782314),(1831,103916131229862),(1835,932347389192487050),(1836,1094499516303065238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278c50688cf1661 0x17ac6c3852d0756 0x72c675884087e7 0xa140be81c512b2) (w 0x199433588b512f2 0x38f404387fd0582 0x17d43fe83f3108a 0x21c2e380910a32)) (q (w 0x212401e875904d6 0x7d452b8077113e 0x24601e85c90f96 0x2a0c1a38d830f95) (w 0x2bd42a88a1d0b76 0x7e41d483ab1a0a 0xf40438091107e 0x245a0fcc1f514ae))) (q (q (w 0xd1c6038a1d16aa 0x132c6af860705ce 0x210409c814d0946 0xa140be89590392) (w 0x199403b88b50d76 0x21140ea82c30f96 0x211c421873503f2 0x295c71e85c714ce)) (q (w 0x17d401e87fd107e 0x1724043809103ea 0x36d4335403d807a 0x1e142bc87888123) (w 0x7e6595888883eb 0xfce16482cd0845 0x19409c81c70475 0x13fc2ab44598396)))) (q (q (q (w 0x19c60e882c48bdb 0xac23fec1c90475 0xabc3bb42b18cc2 0x6d40d788ee8cc3) (w 0x233603a81c8913f 0x233e3f684f30fe1 0x1362494c18b0235 0x100c6dd49a189f6)) (q (w 0x26bc5b48750940f 0x299e0098d8c9467 0x321a56dc2e717cd 0x97c3964af790d6) (w 0x15c5ae4b0d8e8a 0x1e0c157888a9657 0x2da630286d496bb 0xb3440a87b91039))) (q (q (w 0x2f1609c8d4a96eb 0x2f1e41480ef0eed 0x170a62dc14b161d 0x165c2e04c8789e6) (w 0x35b600583109a0b 0x190a6c6c29d0e4d 0x36ec2e046438642 0x36fe0f88aa69b6b)) (q (w 0x132a6e2c33b0f01 0x146c4194ddd85de 0x97c41b4e179062 0x97c6c04e1d8fc6) (w 0x5433f4bf597ea 0x15aa71ec013001e 0x22da71fc1f1077a 0x390642687a3102a))))) (q (q (q (q (w 0x19ca721c139193d 0x10dc56d4e51876e 0x394e2968af495b7 0x220a72ac1a914cd) (w 0x36be43a887f1b5e 0x1e9272dcbc70ff5 0x397600a8013001e 0x21da71ec8671c79)) (q (w 0x213c72e4e5f85de 0xce613683389cbb 0x27da730ce171071 0x398e12984350062) (w 0x3996124842b09b5 0x482733cbdb0865 0x399a734c0cb01a6 0x2432733c305189a))) (q (q (w 0x342c5798b51168e 0x31344c88bdb118a 0x2d1e6b284bf060a 0x39ae5c381531265) (w 0x316a733c4bf1ccd 0x12e42684c5b825a 0x2bcc1fc8b4e9cdb 0xc142194e6f860a)) (q (w 0x4c0078d9a9ce3 0x39ce26f88bc9b37 0x238a73ac3051195 0xc14486855506d2) (w 0xbc2148a749cef 0x25cc56c8b0e9cf3 0x21fc6d08a6495b3 0x146c66a4b0f910e)))) (q (q (q (w 0x39ee28d8a9c99ab 0x52c73ec17709a5 0x3a064f688549cff 0x3342741c06d1191) (w 0x2e247358bd90146 0x287a668c0d10862 0xb746764a1f9be6 0x37f624b8dfc99db)) (q (w 0x38a265cc4951971 0x17fc6754e298c06 0x25c66a8897099d7 0x13ba5d1c2dd1745) (w 0xfd459d44ef8962 0x18ee08a863a9677 0x14a26d3c1151b4d 0xb6c71c45298966))) (q (q (w 0x2c5e2598b169c73 0x2922641c4931905 0x4cc5c64a49822e 0x89e4b98226971b) (w 0x2e8a67bc49519ed 0xa7c47f432d865a 0x124e2498bdc91ff 0x1a325d1c6011bf1)) (q (w 0x35444bb468d8bf6 0x2f760668d6692ef 0x2c3e4448b0f10ed 0x28ba6b3c06d023d) (w 0x1d9444488451b42 0x3f465e8d269bf3 0x2f5a65ec0d10216 0x215246dc8db0056)))))) (q (q (q (q (q (w 0x6b45334bd799d6 0x9446888e629cd7 0x398e245849e9a23 0x124a742c4791249) (w 0x3bc3c444938946 0x1ffc24087729d0f 0x3a2e17788509d13 0x37f2746c42117ca)) (q (w 0xfcc4094e8f873a 0x210c22087629d23 0x1dfc07788509d27 0x3a5e102811e9d2b) (w 0x1d8274cc4410ec9 0x25c274dc8410882 0x25c40da8d499a92 0x177c24081f4836b))) (q (q (w 0x33662ef8cd90bc6 0x300274ec3a10ce9 0x32446a48e9f82e2 0x131c01086809d43) (w 0x3a8e06882508d03 0x385c1ca8e130d65 0x33ac63985490a36 0x11431d4e1389be)) (q (w 0xfc42c088b6808b 0xa945f485df06c2 0x3a761cf8e9c9d4b 0x2d1a1bcc12d06f1) (w 0x264461c8e6702e2 0x2d1e240882882e3 0x121c2448ced05c9 0x21445eb88589ccf)))) (q (q (q (w 0x3a9e0be828097af 0x3722057c0af043d 0x61c5334ea9840a 0x3ab602b81c49d57) (w 0x3722757c1451a41 0x32c3e04eb18412 0x8140658a448f83 0x25d449e867e9d67)) (q (w 0x3ade14b82949d6b 0x149e3d7881d0a4d 0x3ae612a80a5170d 0x28061028a01165d) (w 0x1a0a75dc5cb1011 0x31a44994ebd81ea 0x31c49a4ebf81ee 0x3b0e03588de9d83))) (q (q (w 0x37c62ba85c71be1 0x3b1607a80f90d2d 0x355a763c2ef1069 0x355e1f082db07ea) (w 0x3b2608b81190ad5 0x2b5a5dac0571769 0x3b1c43c4ad7877a 0x27da763cbe50842)) (q (w 0x2e449d4d579aae 0x19c613486709d97 0x3aba389c71305c9 0xda450a4eaf83b2) (w 0x238c1c682d905c2 0xb7c1d287129d9b 0x3b461358a2e9d9f 0x3b4e0ec81450385))))) (q (q (q (q (w 0x2b2276ac10d1ae9 0x24d41a74ac9814a 0x354276bc0b91276 0x3afa76cc13303b6) (w 0x238c4144ebf81f6 0x15402686069db7 0x3afe2058ebe809b 0x39426f8cdf11b91)) (q (w 0x2c7c1414e518782 0x19b6336865d0582 0x26aa76ec4370861 0x17342e88b87004e) (w 0x2db276fc00d0016 0x53476f4ee1889a 0x3b8e23a83929dbf 0x3b8a299c2b50a65))) (q (q (w 0x1cc0068b870062 0x17d453c4ee3819a 0x296c2e68ee294f3 0x10c276fc0fd1dbe) (w 0x3b7c069844d08e6 0x3b9601889809dc7 0x1cc01e829104aa 0x186c0058a5718ea)) (q (w 0xa4412a4ee79dc6 0x10cc0188b1b0523 0x3b8c77380d3089a 0x1c40398a5a9dc7) (w 0x3b9e77180cd0222 0x2eba774c3451439 0xb942448cf30b92 0x10cc6f983c90606)))) (q (q (q (w 0x113477084311b66 0x31b2181cee701a6 0x34c22684330056 0x3b8c181861b1dce) (w 0x1c452d43038016 0x3b8607e8db38222 0x72c0be89b11869 0x53403881c70392)) (q (w 0x1fec3bb829d14b6 0x3942fa803d092e 0x33477080cd1b66 0x1d8c458887e9b67) (w 0x442770c88310ea 0x3346d980731dbe 0x2244458876a9b67 0x103420986ea9dbf))) (q (q (w 0x104e2fa8508881b 0x3aaa708c14d1c21 0x3aae0e381c902e6 0x1c45c380fd11bd) (w 0x3b8e069800d029a 0x3184504847311bd 0x3b8c069800d170e 0x28262e685d11b66)) (q (w 0x2faa771c2af17d5 0x3b9e3ec87dd12d2 0xf54775c4a709b5 0x28240a98b270616) (w 0x36442d94a099b66 0x19a435d88a3098a 0x22a41cf83a10cca 0x17d426f81d5169a))))))) (q (q (q (q (q (q (w 0x3b3c384439f84d6 0x2ac417f83ab06a2 0x211c251839f14e6 0x246c00c8a690b9e) (w 0x20f41818849122a 0x2c6c4218a6d0e6a 0x2c52b807318da 0xa4217fca090c36)) (q (w 0x31b458d82ff02a6 0x31d452b80730c36 0x2dba17fca090016 0x285c55584330796) (w 0x2ac658d88de922b 0x20ba5b7c2ff1412 0x2ac26c8c851092a 0x6940a6807114ee))) (q (q (w 0x34c504891505b2 0x3460f491585fe 0x346308b6e94ef 0xa42558c2ff01a6) (w 0x34c00688df197a 0x236a148cab105fe 0x328400748db801a 0x331c51181fd051a)) (q (w 0x237c5b78291187a 0x34005891511b6 0xbfc0698a090606 0x29dc2e78b6e8523) (w 0x28241488a4700e6 0x20ca148c2ff01a6 0x1cda181c855092a 0x125463b48db892a)))) (q (q (q (w 0x15bc26d491599a6 0x2db4185844707c2 0xbfc1488153164e 0x2a7a0a9c00d1412) (w 0x173c01e429181f6 0x1441c842ff8c36 0x137c1358b4c9413 0x163c55d4a778bea)) (q (w 0x173406882fe9563 0x2db6487849e964f 0xe8c48b83cb13e5 0x113422388e696df) (w 0xf645de8eb10aea 0x28340d248e78412 0x360413582c6983f 0x1cec6f9886310e6))) (q (q (w 0x213c433875f0efa 0x127409a812f0266 0x1b446f8a9516de 0x171c25488e71266) (w 0x173417f8b2702a6 0x22a46c6872e98ef 0x329c6564ca18582 0x7140f081311446)) (q (w 0x1ac49d8cb700a6 0x15cc2b68a4504a2 0x27dc1ec89330b9e 0xbfc5938c77148e) (w 0x27ca593c1530b9a 0xcca4f9c9f91992 0xecc6214c778076 0x32f61e48ab2995b))))) (q (q (q (q (w 0x2db2664c44b1765 0x2aa26c6cb55122e 0xcd43818a8312f2 0x17d421b897b1156) (w 0x2eaa381c4df0a36 0x5a455c1390392 0x7144f440178c2a 0x26246214aa98396)) (q (w 0x1d5a4c4c5f50a36 0x125c3ab4c439162 0x3bb624b88369b67 0x19e433d85790e05) (w 0x242433f86970d66 0x49413b8d0e8e07 0x105c4c44d0f8252 0x127c20688b3072a))) (q (q (w 0x1c0c2bc84df0946 0x1a5c35986790cf6 0x1036484867f11ea 0x1f6c3ee897b0fb1) (w 0x3b8424f84370fa6 0x1f5c4f48335070e 0x4441f7803d08ee 0x172406380f71d82)) (q (w 0x269220bc5d1164e 0x105c206870380da 0x103659385c902a6 0x1f6c220826b1dcd) (w 0x181c03b803d08d6 0x54c20685d108da 0x2f32206c5c9164e 0x24cc1f787c10932)))) (q (q (q (w 0x3afc14889350222 0x54c20680d1082f 0x20bc6218836881b 0x174401e48b3892e) (w 0x298453181d51166 0x174461f48b3881a 0x27dc1eb8d0f1d86 0x103445980d11d7e)) (q (w 0x2bfa206cb2702a6 0x49c09481251daa 0x46c5c3412582a6 0x2c9c0a985d1024a) (w 0x2bfa092c1530e06 0x2b641378e250a66 0x29140c981dd03fe 0x31c07b8ec11402))) (q (q (w 0x2c9c0a981250022 0x24ca092c40d0b92 0x34422682910f82 0x4962068153024a) (w 0x15140bf84e31d49 0x1b3c49889790a26 0x1994333866b0742 0x128c70b8b9d0c2a)) (q (w 0x20d441c87770ff6 0x20ac408879b105e 0x174401e8a5f092e 0x298453181d50bea) (w 0x64e09285c9164e 0x10cc1e48b7d0621 0x34422689f71be6 0x172420681250326)))))) (q (q (q (q (q (w 0x241a092cb2702a6 0x7542e587791202 0x20ec4218735007a 0xa4653981938c36) (w 0x1e9c3e2440d824a 0x1f6c3b789130e9e 0x29140f18377024a 0x3acc20680d102a6)) (q (w 0x10340a988df1d82 0x288c0f08de28a67 0x291412a8077028a 0x14cc07a80a116e6) (w 0x103406881531266 0x28dc1fc8bae8a67 0x11346f984311b1a 0x49466480d10a66))) (q (q (w 0x174a299cb27081a 0xf840d983f90be6 0x1e6421881e1035e 0x28344e8849d0936) (w 0x349c02a8053187e 0x14cc008806d11be 0x2c9c0a9840d01a2 0x17d4650440d824a)) (q (w 0x132463189bc8a67 0x228c33286bb09be 0x179c2de47038cd2 0xc9c195849f0f4f) (w 0x292c22684330622 0x295c2e585330e06 0x31645d748b39b22 0x14ca480c44d1a2a)))) (q (q (q (w 0x9dc3818229052a 0x6fc45989011496 0x95c46f8139028a 0xfbc56480a304aa) (w 0x27dc6ab83cd014a 0x295c6c8830301a2 0x2c9c092840d148e 0x112c389412582a6)) (q (w 0x12e45df440d888e 0x12e438747038e12 0x1134206470992b6 0xdc4384470f8756) (w 0x1c2676682fb142a 0x2a0c3818331177d 0x11b44f18a1d1167 0x256c25c8c81071a))) (q (q (w 0xeac0a98e250b92 0x172c01e4901824a 0x2696480861b1313 0x320418982d912b5) (w 0x9ac3094ad99d9a 0x2c9e30d883b0ef2 0x4941d5815315b1 0x280256cc9a51202)) (q (w 0xd1c6038a4318ea 0x54c50e8a83190a 0x240448d81250756 0x2e6415b4a0195b2) (w 0x54c2e98a0113c6 0x240417f81250756 0x105a17fcad9134a 0x105e17f80d102a6))))) (q (q (q (q (w 0x240625c84bb0aa1 0xeac480870f16d9 0x3acc47385d28e1f 0xe3c522806d023e) (w 0x28541b484a9141a 0x105c0a9844d142e 0x27e438783ab1202 0x105e09282ff01a2)) (q (w 0xe3c52283ef1acd 0x278c2188bc9141a 0x3444fc8901082e 0x4940a983ab05fe) (w 0x247a1f7ce3b05ff 0x15e457c4417855e 0x20e441b87570eee 0x239e01e8497106a))) (q (q (w 0x75c0ab49a5886e 0x29742aa83631ad2 0xd241b484ff0b76 0x269452c8153177e) (w 0xfbc52b85cd0ba2 0x155a0abc12505fe 0x2b2475c85bb037a 0x3dc088847700f2)) (q (w 0x55c0a98a5d018e 0x114c52c845105ca 0x295c2e685d1134a 0x55e09282ff07de) (w 0x55c00880fb13bd 0x11442298a5905ca 0x295c2e685d1134a 0x114c50282ff07de)))) (q (q (q (w 0xfbc2e685d1134a 0x55e17f8a5914ae 0x239c01e84411dd9 0xccc55c803a91cf) (w 0x14e42aa49a589fa 0x17342e888e693bf 0x121c23582e5134a 0x55c24f848b0912)) (q (w 0x296418a8a57024a 0x36ca0abc15305fe 0x295a473c03d11ce 0x27ba4d2c2ff0ba2) (w 0x121c52e834f01ee 0x9242e149ef94ae 0x296c75781c9182e 0x3ec02880570222))) (q (q (w 0xfbc4d288e713de 0x2964527849d0b9a 0x54c0928157075a 0x296a500c2ff14ae) (w 0x4c0888249192e 0x29f42a7826d008e 0xfe455085bd0b82 0x4407d8a0108ee)) (q (w 0x269415a88e713de 0x121c24e85cd07de 0x29640ab83ad149e 0xbfc092815314ae) (w 0x55e0658c26808f 0xfbe2348d1f151d 0x31824d2c32b0621 0x237c499806b0ba2)))))))) (q (q (q (q (q (q (q (w 0x27dc75f815707aa 0xbfc023815301a2 0x1fec24a87fe87ab 0x216c24a883893df) (w 0x1fec2408be89403 0x2fc2521c8290eee 0x214c3ff8e4102fe 0x13942c18a43092a)) (q (w 0x228c2d885b309ce 0xb1433386691262 0x39400981cb0422 0x291449d8eaf1d42) (w 0x174c1ec8573149a 0x54c06889f70bea 0x9ac1aa84371b22 0x14c428c8a4b14aa))) (q (q (w 0x1c4c5008a17142a 0x112c55e8a47088e 0xf540238125093e 0x6fc75b44e585fe) (w 0x3acc5978205123e 0x173c620810b122a 0x9ac38984e51a4e 0x111c225842514aa)) (q (w 0x2af424f8a4b086e 0x54c06889f7024a 0xbfc1ea8a47008e 0x243c2f58c5689cb) (w 0x10cc5bd831094b3 0x112c6078a1694bb 0x139452c8a5d089a 0x54c06883d5148e)))) (q (q (q (w 0xf5602382ff024a 0xc44068849d0865 0xbfc02383d5075e 0x1152023c153024a) (w 0x2a5423b412587ea 0x3dc5e942ff8696 0x49417f8d0f018e 0x39b45ed412585fa)) (q (w 0x1fa092c12505ff 0x13bc307816900b6 0xe841f885810cfa 0x27f447f85df0a8a) (w 0x1f744b480c10a36 0x1e2c3b787c70f8a 0x1d3c3ec872b0f9e 0x25e430e841f0faa))) (q (q (w 0x19ac0ca869b1262 0xb1400a86650cce 0xd54041825704da 0x28741d983df1592) (w 0x42c17387d708ee 0xe3c1c689e900ca 0x12fc2fa8ee9141a 0x174401e84370b92)) (q (w 0x49456784510b4a 0x17342538153093e 0x23c43e8405b808e 0x1734253805b0972) (w 0x17d45c1405b808e 0x17342e88d8713c6 0x16c02385c91702 0x155c0d981da80ff))))) (q (q (q (q (w 0x2a6403f8af509e6 0x17442e68d87094e 0x142202dc04700b6 0x11b4506838d05fa) (w 0x16c24480470bea 0x76a03fc19300b7 0x28742ab88f10a62 0x2c9c4248af509e6)) (q (w 0x129c42389071532 0x29b401e85cf0b96 0x11c48d849f086e 0x16c30d807f108a) (w 0x361469a8906824b 0xf413585cf0b96 0x64e30d8a6d0ef2 0x16c1eac61b1092))) (q (q (w 0x256a272c12508f2 0x13cc3c5c3710bd6 0x211409284e515ea 0x11c02d861b00fe) (w 0x326c0a78a5a80b7 0x295c02385cd094e 0x30e202dc05b02a6 0xc145ec8c130242)) (q (w 0x4847348b2280ff 0x288c5644121894e 0x46c063843503b6 0x30e454c814f1cee) (w 0x285c1a28121118a 0x14403f844d0896 0x313448683050722 0x16c02384bf02a6)))) (q (q (q (w 0x374465b8d968243 0x109423b805100f2 0x17342e884a705fe 0x16c75f88df093e) (w 0x4960a980470242 0x34409284991459 0x24445ca412580b6 0x121c172830109f2)) (q (w 0x37cc55e848b0912 0x16c0238125089a 0x12541ce8736824b 0x1374478899289cb) (w 0x17d433488a30b66 0x1cca3e7c4a7008e 0x385c52147d191b6 0x214c30a87fe91b7))) (q (q (w 0x236e46d8495073a 0x1f3c2e785c71402 0x1f4445486671262 0x127c21b8a5504d6) (w 0x2af452583030bea 0x1f3e090812500b6 0x237c47fcca904a9 0xc0c2fa88da9237)) (q (w 0x4405288fe91b7 0x323c1fb83e111be 0x11c0a984990862 0x16c090812501a2) (w 0x19bc29948ff8f9e 0x94446d82570e2a 0x243c50085730b9e 0x1f4421884330602)))))) (q (q (q (q (q (w 0x34452383030932 0x49447f87cf00b6 0x1dea092c0470242 0x23c23e7c777092a) (w 0x13740d2814f1cb2 0x19a448a88a30b66 0x1f3c1578a85123e 0x9ac589852d1402)) (q (w 0x4842fa8a4b14aa 0x112c21b8abd01a2 0x240402d849f142e 0x3b9a47fc125008e) (w 0x1ac4adc7db15ba 0x172424f8437157a 0x23fc75f88df0b9a 0x329a4b4c05b02a6))) (q (q (w 0x53c6e882550442 0x237c54c896900f2 0x23fc2e68ebf094e 0x3440908153093e) (w 0x23fe092804700b6 0x292c48a826b1309 0x1f3c2358b97055e 0x48450084790932)) (q (w 0x23fc0688a591cce 0x11c02d81251202 0x15cc26782548243 0x12644b4c4310866) (w 0x23fc52c8121151e 0x11c480805b01a2 0x39942e0405b824a 0x2bca090caf302e2)))) (q (q (q (w 0x245c50b81258796 0x33ca47fc4bf189a 0x2e743e24a2d9db2 0x1b9c6b847c58cde) (w 0x28b43eb89e90f8a 0x17445c3814b0fba 0x24cc1e48ec30b92 0x127424d87c10862)) (q (w 0x16c1ca81531d7e 0x1c620a5c04701a2 0x9442a988f11446 0x78c250851909ba) (w 0x268c2b285df0b5e 0x215c37489311146 0x120433286670cd2 0x24541358985150a))) (q (q (w 0xfe41578ad51496 0x10c43e78a550766 0x17d41d68a4f142e 0x291c02380d100b6) (w 0x16a3e0c14b1402 0x29448d47c5893a 0x2bac1f080110146 0x10c402d81530f82)) (q (w 0x11c068814b0f8a 0x33440088cca87c3 0xf842e58eb9029e 0x11c3e284310bea) (w 0x28920a5c0d10296 0x52c1d18c4d060a 0x16c02384bf01a2 0x1ddc4dc88388297))))) (q (q (q (q (w 0x1374279849714c6 0xcb45688a61007a 0x17242e888e7094e 0x295c02d8395008e) (w 0x2b3462d43e18296 0xe8c1d384128f83 0x365a209c3e100b6 0xeac209814f1472)) (q (w 0x129c3e087c500b6 0x104e02383e10ba2 0x1acc3ca80171211 0xe540a984130cfe) (w 0xf842e4805b0756 0x12e448b40178ba2 0xe2423b84d107a2 0x31c07b8111070e))) (q (q (w 0xf8402d84a7002e 0xa4402d849b008e 0x16c0a583e10756 0x236a0a5c5cd002f) (w 0x293c15782571306 0xf2c3e787d104a2 0x280406884310ae6 0x17d45238a570f8a)) (q (w 0x171c2e7814b00b6 0x31345b74153802e 0x173c0a9803d01a2 0x186c00b805b097e) (w 0x30a200bc0470296 0x2f42023c0110136 0x260c2ef405b8bea 0xd1450b414b8bea)))) (q (q (q (w 0xe1e0ea8b4c82a7 0x2ce41b48be30aa9 0xf464868c391cea 0x5c21f0c1cb0385) (w 0x14421e8c4a707a2 0x4e425082410c9e 0x2ce41a3807e8827 0x78c6c5464f921a)) (q (w 0x1f162fa823f0b5e 0x203a3e1c0170f85 0xd9c59c48db98f6 0x1c26384891b921a) (w 0x262a4c1c2fb121d 0x36b451b498b8bea 0x28965a2874c9347 0x24fc3ca867b1212))) (q (q (w 0x11dc2e880f701f6 0x9ac589493f88ae 0x28b600b87f50ea2 0x1f6a47dc01711f5) (w 0x10dc4ad4a439dce 0x30b252cc5c912b7 0x284407d84731832 0x109c49f4a118222)) (q (w 0x19ea52dc437019e 0x23e43ca8697144a 0x1c4035893f07ae 0x23e621b8a5b1422) (w 0xe6c07180b10cf9 0xb9c304837d006e 0x1814307817f00ca 0x3ac1408111086a))))))) (q (q (q (q (q (q (w 0x7c405c80bf0176 0xa9463d89bf0422 0x203445a89410c3e 0x36043b488830e8a) (w 0x208c43688910f0e 0x19a441b888d0f76 0x26bc1628b130cca 0x28b427b81cb03ae)) (q (w 0x2efc23884750aaa 0x23e419a870306d2 0x10dc2fa8a590ba2 0x2c650b85c906aa) (w 0x21e43bf8ee310f9 0x2c648080b09423 0x19ec484897b0cf1 0xd2433f86970d66))) (q (q (w 0xe7430a4349866a 0x1fbc39687df144b 0x28b63f887f70fc6 0x29666d08b5d123d) (w 0x334c66b839d06f9 0x19a44a088a30b62 0x17d452c85330cca 0x2034512888894b7)) (q (w 0x20dc44888830e8a 0x19451689af14b6 0x11d421a811105ce 0x174447c833508e2) (w 0x172421b801712b6 0x11dc17f834891f3 0x109c08484290b92 0x10dc47c80c9019e)))) (q (q (q (w 0x14ca1a4ca17094e 0x109e52c89bd114a 0x221c3c189bf1011 0x1dfc4df8804914b) (w 0x17246c948f990f2 0x22a433488a30b62 0x219c437873b17ea 0xd2409a812f0266)) (q (w 0x10dc00b85f50162 0x245420b40b18b9a 0x14b458943499402 0x13944df87fa92b7) (w 0x296e00b8a531b3e 0xd4a024c04900bd 0x273c024837500aa 0x296c2a385190be6))) (q (q (w 0x17d4072810b0b96 0x19ac4bc81d50f9e 0x1fea1a9c7d11152 0x151c6cf84e51896) (w 0x2dc11785f30a32 0x24ec52685cb014e 0x8f40f1899306a6 0x10a4212830b0272)) (q (w 0x75425388c509a6 0x19ac4bc8665123a 0x16cc26e89bd1b22 0x19a445185b10aee) (w 0xd244ad83031152 0x111c5238a170f9e 0x292c2fa84370fa2 0x5c0588a53135e))))) (q (q (q (q (w 0x38c01b8a4886a7 0x8cc01a80a9017e 0xa140f1818102fe 0xe4339495b94f2) (w 0x40401a80e3017e 0x3a244ad80e701d6 0x76472e85cf056a 0x20543d18853034a)) (q (w 0x14c40e585e30902 0x294c58985570a32 0x12d41aa87d1002e 0xabc48f85830aee) (w 0x199c4988665116a 0x228c2d984dd0c3e 0x1f3c5008a850cd2 0x2d1a01ac5c70bea))) (q (q (w 0x17d42a385e309ca 0xe428d85268073 0x75415785830b0a 0x171c50040398fa2) (w 0x13ac274803901c7 0x228c4bc85b30b62 0x199c334866b1262 0xd4c01a83031152)) (q (w 0x29543e889af142e 0x294c5238a4b0f9e 0x5c2fa82730162 0x7545204035886e) (w 0x334c66b866b073a 0xe62fa891f0582 0x21cc6c984170ef9 0x40624a88528163)))) (q (q (q (w 0xd4e1818e170a36 0x105e2fa8b751021 0xd2080c1011061 0x5c51940358932) (w 0x247c66a803889cb 0x15f469f4527855e 0x13a42d889970a8e 0x2d34451897909d6)) (q (w 0x22a41ce86690cd6 0x21c43a3883903aa 0x223c44287bf104a 0x256e2fa8a590a4e) (w 0x146c2528b611101 0x191c0a586310d26 0x129625885a709be 0x33542bc8d9f0a85))) (q (q (w 0x1292318c5f50b5e 0xe7404844a5903a 0x1c9c3c081d51152 0x1a4e3c187890eee) (w 0x26124cbc035093d 0x1734520c2af1b26 0x121c17288730efa 0x13944cb84790912)) (q (w 0x38a466b4a498b92 0xe40a585a719a6 0xf1c28684628073 0x1fec4618bc71366) (w 0x261425a88291062 0x178c31286650d4e 0x17d454286671262 0x18121e3c7cf055e)))))) (q (q (q (q (q (w 0x397469880e701d6 0x5ac09d81a503ae 0x1ffc2918123006e 0xf1c24a87a310a6) (w 0x5c52986470cea 0x261425a8669082e 0x199c49885e306a6 0x1f3c15785f5150a)) (q (w 0x137427b84450396 0x2c4c50a8555056a 0x9cc20585cf0aa2 0x15e448a87d108d6) (w 0x14644c285850b06 0x178c080852106a6 0x97c54286671262 0x17d4525801714a6))) (q (q (w 0x1f3c157899708f2 0x291c01a8b6d1402 0x75445840359492 0xd42e68a5681cf) (w 0xf1e24b883882d7 0x172420bc5d111cd 0xd60b5803514ae 0x1fc20b5c4410ead)) (q (w 0x118e3b8872d058e 0x143601a8367183d 0x24843f384630fdd 0x30840f18c3113d2) (w 0x289c21885750172 0xb8c1fb84030e12 0x143459c84910952 0x5c24c846b1466)))) (q (q (q (w 0x1dc5ff4463806a 0x3bc142817d0fba 0x231c407864f12c2 0x1e2442d80170b9e) (w 0x22c650687dc8a1b 0x22a433288b50a19 0x1fdc12f84990e8e 0x21cc384888b002e)) (q (w 0x2a12231c03508c6 0x19bc286c0171466 0x1c5615789ed0e2a 0x220c38488890f0e) (w 0xd4231886f1122 0x307a231c5c708f2 0x28cc21b8b1306d2 0x118c24f8a17002e))) (q (q (w 0x15bc54948c3806a 0x39d417f88e7821a 0x5fc0d34997860a 0x1ef429181cd00ba) (w 0x21fc3a0880910ee 0x17615787b3103e 0x26f44288a7110e9 0x24c445185b300ba)) (q (w 0x199c33485830b0a 0x17d4157850d123e 0x1dfc0ea88a680bb 0x1743c187270f02) (w 0x111c21b85cf132e 0x285c1aa80171466 0x118c24f80351186 0x2c4c1b488b080bb))))) (q (q (q (q (w 0x69e24f8a17086e 0x228c2d989971ad5 0x69c44588a90cd2 0xd42fa805d0e8e) (w 0x127c5198447086e 0x315202ec01708c6 0x21cc3be873b058e 0x1f6a0d3c84f10c6)) (q (w 0x146450a8305180e 0x199c44489310bc6 0x1204157850d058e 0x224444187870e8a) (w 0x17d40d3805d10b2 0x171c00b8a33006a 0x2204163885680bb 0x7d42bc8cd71b42))) (q (q (w 0x146c26f898a88c7 0xabc5ae87810efe 0x131a231c463130a 0x19941cf86bb027e) (w 0x21f44548d6b0946 0x1fdc44287471116 0x5c4231888f10e2 0xddc23c870908d6)) (q (w 0x5c51984a70816 0x1c0c5068ee68b0b 0x5c519805d006a 0x25ec3a148a7886e) (w 0x22a419a873f0e8e 0x1c14773866f141a 0x28444538a59137a 0x127c21b844707a2)))) (q (q (q (w 0xd400b8a330b0a 0xf4450a458580ba 0x178c24f8519088e 0x199c44489310e12) (w 0x26bc157850d058e 0x17d43c38da30e8a 0x1fd442c805d006a 0x16144418891002e)) (q (w 0x1fac4d781a68b0b 0x22920d3c585002e 0x21542e5880901de 0x161600b87f10f06) (w 0x19a445189bd0fa5 0x1c262fa89e9058a 0x30b449a80f51845 0x301c61883070852))) (q (q (w 0x1f6a452c01700ee 0x28cc2c288a50e12 0x10dc22383d10e1e 0x17401a801716da) (w 0x2fc61943d1834e 0x1cec0ea839f027e 0x1fac25685f50ebe 0x1616251839f802e)) (q (w 0x2ce4387885f10ce 0xb84437886310d6 0xddc02e81a707a2 0x2f0202ec0350816) (w 0x120423141a78192 0xf463c1888b10aa 0x1c262fa82af19b1 0x335c3a38d350e4d))))))))) (q (q (q (q (q (q (q (q (w 0x229e4b0880e8e1f 0x2902458c0c913e5 0x1df43f58873135e 0x127c23c8a2b0b9a) (w 0x230e02e80171cc6 0xe345568425127d 0x28142e485cd086e 0x230c02e803502a6)) (q (w 0x76c2ab886682a7 0x218c45284a3073e 0x4cc097840b06ee 0x12dc25c899110be) (w 0x54c43785cd10d6 0x17602e80351186 0x54e24f847907aa 0x21bc22085cd0161))) (q (q (w 0x54c7318a2b107e 0x5c24f8a3308d6 0x173c043415380ba 0x5c02e861b073f) (w 0x24ac309877887ab 0x24640a984371092 0xf5442380171076 0x4421eac05d0c36)) (q (w 0xd441c58a9518d6 0x21a212c01711c6 0xf5448386138b96 0xf5602e861b002e) (w 0x11bc28448a58b9a 0x17d45898bbf0a9a 0x17422a82df086e 0x5c5198153006a)))) (q (q (q (w 0x9046d587f688df 0x16cc26e84d30272 0x2e448e88a30b62 0x14cc08886650cd2) (w 0x11bc4628a590716 0x28cc2fa85d108ea 0x25f449f84a7002e 0x229402e845507ea)) (q (w 0x10dc1ea80351456 0x1744213446f82a6 0x10dc23788b31422 0x5c519815300ba) (w 0xd61ea8035114a 0x30c63d85d11019 0x1fd444687690f0e 0x5c45280351092))) (q (q (w 0xf542e483d500ba 0x1741718454806b 0x367a01ac03502a6 0x199453b86bb1666) (w 0xc0c45481d509be 0x4046c882e716ae 0x171c2f58b51169e 0x1f4452b844b05b6)) (q (w 0x20d424a885680bb 0x295402e8b7a82a7 0x112c52584e5093e 0x27e202ec03514ae) (w 0x17417d8391021a 0x301c53543d5806a 0x212423c8192884f 0x109a0c9c61b07aa))))) (q (q (q (q (w 0x1740c9849f0652 0x10b202ec3d5006a 0x64e225830108d2 0x258c1ce81d50dbd) (w 0x1cf443b887d10ea 0x36842f043d5905e 0x20e2237c88b16ba 0x11bc26f8e131c52)) (q (w 0x199c335893112f2 0x202224ac5f5058a 0x1b7a272c88718f6 0x2244441839d055e) (w 0x1a4c0ea8495106e 0x1d1224ac0171466 0x139424a85098e1e 0x2e4064810d07aa))) (q (q (w 0x28b45058aab0d26 0x17342e8846907de 0x28cc73182dd05b2 0x64c2358479002e) (w 0xd402e844b093e 0xabc2bc89848327 0x177415781f487ab 0x29da0fac5f50bc6)) (q (w 0x173420b43ef83aa 0xf1e1e3884a882f 0x64e0c9841700b9 0x105e3bc84970eed) (w 0x64e02e85c90325 0x12565318d5b0ccd 0x1b7e42384971069 0x5c3b88dab1a69)))) (q (q (q (w 0x10bc233849e914b 0x1741c68391021a 0xd40c982fb0896 0x27604e8934885f) (w 0x2d743bc80e70efd 0x39e1578727055e 0x21f444581d51dbd 0x22ce2e6805c88cf)) (q (w 0x335428d8e930b61 0x27b20fac5f503ea 0x1e1c44188c3855e 0x228c6fc87dd03ea) (w 0xb1433386691262 0xbf46038ced13d2 0x10bc0c980350bea 0x122c23c80171466))) (q (q (w 0xcac4aa41f580ba 0x64c01a82dd151e 0x279a17ec05d0916 0x36146d088a31af2) (w 0xb044c286690af2 0x5c51985f501ce 0x39c233884a81cf 0x39e00b8a330e1e)) (q (w 0x1e1c44187151111 0x7d417e80e71122 0x17423c848b08d6 0x290a073c8b3085e) (w 0x10dc1948c070b92 0xd445980e7093e 0x5c519819300ba 0x176157814a806b)))))) (q (q (q (q (q (w 0xd4a073c0c31241 0x52e52b844d15aa 0x7bc09e813f1329 0x2e401f89211866) (w 0x84425a8a5d185a 0x199435d8895112e 0x36440e585bd09ba 0x28dc2aa8719192a)) (q (w 0x178c28c8b7b148e 0x17d416086671262 0x170453e82710262 0x2af423c89850aee) (w 0xabc5298a5504ba 0x295c2268a010f9e 0x26aa0c9c017006a 0x148c0c9800b1a12))) (q (q (w 0x173c64a810113de 0x14640d385550e32 0x170453e82710262 0x2dec523844d146e) (w 0x199c49885e30296 0x26142bb85f50582 0x294c52a825d08f2 0x2af43e782af002e)) (q (w 0x52e01a8a0114ae 0x16f412b85771309 0x125c3f141938b86 0x1d620f7c0170fca) (w 0x52a0fac757092e 0x82c2ba414b8b9a 0x82e2c783cb0b82 0x82c2488bad183d)))) (q (q (q (w 0x12a40d38b7b002e 0xd40a588c70c9e 0x1e020a5c5cf0932 0xabc5ae89311692) (w 0x17d416289850cce 0xc1e1838b7685fb 0x186c00b814b073d 0x52c55e839e8297)) (q (w 0x173401a80170c36 0xabc28d8b068297 0x9743f787710fe2 0xbf600b82fd04ae) (w 0x4d4097827112e5 0x52e2e3814a873f 0x13141fb82e7169d 0x2e5c6c88ae30946))) (q (q (w 0x28040a9810106a6 0x291c52b8b9509ba 0x17d433389310bc6 0x199435d8479055e) (w 0x9743e78a01150a 0x12645bd801714a6 0xcac3d3435388d6 0x1234487842f969e)) (q (w 0x12645238a5706a6 0x119e714873e86a7 0x28ac27c84691a3d 0xd4c245839f172a) (w 0xb02387c0170932 0xabc12e8b99092a 0xf1c0f78a5f1456 0x11e42fa870f082e))))) (q (q (q (q (w 0xd4c245846b0932 0x1fc21a9c017073e 0x11ae3f1872d1c52 0xd4e0a583530069) (w 0x1fea24ac4f31725 0x21c24b80c318f6 0x1b7c2e881ef002e 0x2af452b841703ea)) (q (w 0xd4e0a5803506a6 0x28346188bad06a1 0x155220bc035002e 0x9c428c81310e32) (w 0x15dc49885c10bc6 0xabc54289850cce 0x11e401a80170bea 0x13fc3b787dd0932))) (q (q (w 0xd400b839f172a 0x105c53784990296 0xd4c0a5844f16da 0x126400b8035073e) (w 0x105c32789a2882f 0x52c183844f16da 0xd41cf849906a6 0xd9c2124417802e)) (q (w 0x172c5bd8b97156a 0xd4c1cf84990296 0x186c20b8087006a 0x105e20b8291002e) (w 0x13e4280846d1775 0x12640a58b951456 0x121c00b839f1582 0xd4c20b848b0912)))) (q (q (q (w 0xb9c2134417806a 0x29a426e84a3098a 0x178c28c8af50aa2 0x199c53986bb1262) (w 0xabc54282c70cca 0x20ec1a985f50902 0x1cd43bc814b108e 0x5c48c825d0c36)) (q (w 0xd420b8abd14da 0x109e2e5884a884b 0x186c0438843084a 0xd420b8abd002e) (w 0x5b60b68d2c884b 0x121e6ec84f309a6 0x107e34d8a97083d 0xb0c12e89610ea5))) (q (q (w 0x27a420f8665058a 0x1f0c23b83b3090e 0xe3c04382e70216 0x17242e88ab5071a) (w 0x17d41cf8ee9141a 0x10dc55e8353002e 0xd420b849f08a6 0xd6212814b094e)) (q (w 0xe541f7414b8936 0xdc7204353806a 0x3742908523088a 0x3bc054851301be) (w 0x26cc2ca82330942 0x153c0be801309a6 0x71c0e48c9703b2 0x307409c81e303ca))))))) (q (q (q (q (q (q (w 0x293405c810d184a 0x2aac21889ef056a 0x69c1e585cf1566 0xeb450b801714a6) (w 0x293c1f287d114ae 0x29543e78035148e 0x19c30240379402 0x248c0408089017e)) (q (w 0x48c0b0816911c2 0x72c0ec8e5d0422 0x23ac2a986470cea 0x137440a87a31052) (w 0x148429184450902 0x197c2d785190966 0x54c48a87090692 0x294c1ca85f5006e))) (q (q (w 0x293c1f287d1002e 0xabc52a8035148e 0x18744c987cf1402 0x1b3c49888a30c3e) (w 0x199c334866b123a 0x292c500850d0cca 0x294c4d782730f9e 0xf345264037802e)) (q (w 0x10c4219893b199e 0x31ec4df80b901ca 0x5c52985cb13de 0xd41d68a17149e) (w 0x54c4c98a57148e 0x29544d780370b8e 0xde00b8a530f9e 0x2460ea80911151)))) (q (q (q (w 0xd41ca87d1135e 0x242054c01714a6 0x2802048c035072a 0x40401b83030152) (w 0x4e462589ee81bf 0x137448e84d30b96 0xd4c5a686651b22 0x17d43e881d51152)) (q (w 0x9841818035072a 0x54c525801714a6 0x40401b85c7094e 0x388201bca5501be) (w 0x183c33286990dd2 0x3ac16088150f46 0xa7405d80bf01de 0x17d40f88c7b137e))) (q (q (w 0x33c52640df8c36 0x2b8a0f2ca570192 0xd262268aed0796 0x13cc2cd82710b85) (w 0x7921f7cad51596 0x4e421989931a42 0x153c26284c705ce 0x128c1fc85bd09ba)) (q (w 0x54c1f78d9115c6 0x1aec5278349094e 0x2a1404886650606 0x1f3c5238101006a) (w 0x2954226825d0fa2 0x5c5298a57006e 0x105e55085f283cb 0x5c527859718ba))))) (q (q (q (q (w 0x129c565441f806a 0x33d413885c7084b 0x13742e183b106de 0xe543e881d5169a) (w 0x294c52a825d006a 0x794500841f0606 0x295c22685f5148e 0x121e00b814b006e)) (q (w 0x121c6c88cad15c5 0x137437485bd0aee 0x7544548b4d0cca 0x171c0a9841f0606) (w 0x1f4412e81e51402 0x17d401b844d14aa 0x40452b8035072a 0x52c00b8a53148e))) (q (q (w 0xebc0548302806f 0x295c56f80e3006a 0x2a601a80370202 0x95c2e380911401) (w 0x1f440548db915be 0x40401b83af0606 0x21d201bc03514ae 0x100c2ba40a986a6)) (q (w 0xf4444440e387ee 0x40601a80370756 0x35ac04884631105 0x40428481d5169a) (w 0xe5400b85f51466 0x52e01a80370756 0x54e01a83a311fd 0x4fc09e86251b61)))) (q (q (q (w 0x193424080ef0cce 0x215443b88090a1a 0x1e0c3a0888b16ba 0x1fc43d9881f10ca) (w 0x2a444141e5802e 0x7545a68d6b0122 0x28cc01a83950bea 0x137c3e240a9802e)) (q (w 0x2a439687450e7a 0x1994334891d1146 0xeac2e781e50a66 0x28cc2548035006e) (w 0x2dbc1e580b9002e 0xdc0a98035122e 0x1cec130809083cb 0x1fac431887310ce))) (q (q (w 0xeac00b81e510de 0xe1a048c035006e 0x1c943b28a3309be 0x5c2fa87690ec2) (w 0x54c01a83ab072a 0x1c9a048c0370122 0x2a439b87470902 0x5c51981010296)) (q (w 0xeac04884a702e2 0xb1a048c035006e 0x1d443928765135e 0x1d243b5875b0ec6) (w 0xd401b83ab002e 0x128c06f40918122 0x21dc3c188090153 0x5c44387f110fe)))))) (q (q (q (q (q (w 0x37e01a80370756 0x1dfc40280ef11f1 0x2a4406410190a2 0x35e426f88830f0e) (w 0x1cba0a5c10101be 0x1cfc3a187270152 0x4040a58b4d03aa 0x37c01a83950bea)) (q (w 0x1fb41a9872c8153 0x5c06f80a90fea 0x1d2407789be8153 0x1d4c3ad87510ece) (w 0x5c41f285cb0152 0xdc1d585c7094e 0xd400b80911466 0x1cec1a9875e8123))) (q (q (w 0x245c4378c4d10ce 0xdc01a83ab0122 0xd41d582908123 0x19fa048c091006e) (w 0x1392054c0f501f2 0x2e40848057052a 0x54c7418a030442 0x29f462e8abb04e2)) (q (w 0x97469a85770b82 0xe9c3c187650902 0x19fc03680170fe2 0xe8c6f988b10756) (w 0x37e2268307006a 0x172c74180b909c9 0x1e0c4a585c71b1a 0x215433f876501be)))) (q (q (q (w 0xc1c1bb80170fe2 0xe9c6f983a31162 0x113401b80350756 0x72c5a640df8122) (w 0x170461784dd04ae 0x129c7378c3b09a2 0x17d4182815300fe 0xd41838395002e)) (q (w 0x37c048844d006e 0x52e15787488203 0x19bc45482c304ba 0xe542fa89fd0dce) (w 0x2eaa0a9c1d5006a 0x1dac61981391472 0xbf20f2c5f51212 0x1d8c42987810902))) (q (q (w 0xc1c0ea81e502a6 0x15dc06f83a31162 0x28dc1fc84310172 0x245c1d583a70202) (w 0xdc048844d1be6 0x97402e41e5806a 0x1d1c39287270a36 0x15dc06f81e50e7e)) (q (w 0x37cc1d38101146e 0xd401b83ab089a 0x62c5ff40df8122 0x37c3e1879103cb) (w 0x22c418380170ba6 0x10c40868ab10746 0xe9c0808a3707f2 0x11346f989170756))))) (q (q (q (q (w 0x2d5401a80370122 0x11346f989170202 0x24401a80370756 0x210c6ea883a8123) (w 0xd439a83ab14e6 0x24430d80370ef2 0x186c0488087084e 0x22ac3264037802e)) (q (w 0x16a048c5f5055e 0x2443b9878512c2 0xdc2e680171466 0x181405580dc8123) (w 0x844091806902d2 0x19d4323837d0b5e 0x2504451861f0026 0x19a40eb8523088a))) (q (q (w 0x17448f84850cca 0xabc28681c513a2 0x1dc43e18dab114a 0x1fa43f187f50ea2) (w 0xfc04887e10f1e 0x11dc19a834f00ae 0xb9c05c8109021a 0x173421684310ba2)) (q (w 0xeb452783e50792 0x126c24e83950bea 0x5c5198037006a 0x2ae2e680368123) (w 0x20405d80bf16c9 0x5840e881690c9a 0x19d433e86cb09da 0x111422185af090a)))) (q (q (q (w 0x18744ad8da108de 0x19a433589311146 0x2d743b2850d0cce 0x1ecc40f88650f06) (w 0x24441987f11112 0x5c51983950bea 0x20601a80ab097e 0x174405c805b0e5d)) (q (w 0x1742ed83c90862 0x335c2848727149e 0x1cb43a287430e82 0xd424e80ab0102) (w 0x17600b8a33006e 0x12741d78cbd149d 0x12144ee4081806a 0x11142218d350cca))) (q (q (w 0x256c6d0850d0946 0x1e0c3b2888710ee 0x204444881f10ca 0x102c01b845700ba) (w 0x17605580171466 0x174405c805b100d 0x293c15783c90862 0x1fbc440887f0f02)) (q (w 0xdc01a849d00ba 0x17605580171466 0x345c5f189bb0c99 0x2cfc26981610aa6) (w 0x2d84251885f09da 0x228c36586950b5e 0x111433a82d70dd2 0x120c24286650cd2)))))))) (q (q (q (q (q (w 0x34d4157850d0162 0x21ac6c9877d0ebe 0x21bc3f5886310ce 0x12b425c84bb1032) (w 0x28cc05584a700ba 0xd400b85f5093a 0x176205803708ae 0x1dac2e880b911b5)) (q (w 0x285c1e484310f12 0x2ac1d68a4f111e 0x17443987f71116 0x17601b8035002e) (w 0x202a040c3270859 0x2463a188810c2a 0x149428d84830949 0x149c01c865f09d2))) (q (q (w 0xabc01b84570c62 0x1d1201cc53b0d26 0x24401c888302a6 0x1ba401a8395145a) (w 0x228c33389310cca 0x143433589790cd2 0x14ec00b8a330d26 0x17420580370ba2)) (q (w 0xa9c05740398156 0x147433e861103ce 0x13ac2d385470a3e 0x199c3358b4d12f2) (w 0x22a422281d50886 0x1e243b5874712b6 0x14ec01a83950bea 0x21c441287bf110a)))) (q (q (q (w 0x5c3fb825f111e 0xe444880ab00ba 0xd201cc0370b92 0x42423b405d9216) (w 0xf24218842d070a 0xe9c1d182e5142e 0xdc02ec05d006a 0x161442f40ab8072)) (q (w 0x219c2e68af71322 0x4cc25c886f10c6 0x2ac09a84b7025e 0xd401c83770756) (w 0xcb201cc40b006e 0xd42458a2b1bda 0xb92055c44d1be6 0x11dc5d683b107de))) (q (q (w 0x5c57184310212 0x2ac6f9805d006a 0x24ec3eb40ab889a 0x3ec2e884e50172) (w 0x1fc43c187650cfe 0x2ebc59f83d7002e 0x2ac1e48df3149e 0x17342538035065a)) (q (w 0x2be01c844d006e 0x16e12e829f00b5 0x1d22058c7250e5e 0x2c40ea89b91866) (w 0x136c0488a2d0272 0x17d405c842b0ba2 0x2ebc02e8395002e 0xf2451484dd149e))))) (q (q (q (w 0x129c01a832d0156 0xdc2e6844d1be6 0x2ba202ec0af0072 0xe543978cbb1126) (w 0x54c3c040bb806a 0x174447d80bb1372 0xe5402e84730222 0x2cfc51484dd07ae)) (q (w 0xf246f98a4f175e 0x129c01a832d0156 0xe422680370b9a 0x9745a6405d815e) (w 0x1fdc3a3876b03aa 0x28a426e80af00ba 0x17d419680ab0792 0x37cc01a8395002e))) (q (w 0x113401b85cd094e 0xe601b85c90072 0x1c9202ec86705c9 0x30c02d40ab82a6) (w 0x7d41e387fb0dbe 0xe4043849703de 0x16e01b85cd002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14499438098204019736582),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1499231),(26,1704031),(27,1785951),(28,1761375),(30,14362820694),(34,30225912763214154443350056),(35,66499000698578074529357971),(36,11543994509),(38,8486466158036507517062),(45,138552291049567),(46,1080980472493310064),(63,8523368657784717525126),(64,972895731106586825),(67,117660227911766),(72,8929061869933241966672),(78,932343540901691539),(84,1080966725309087856),(85,4612194984015528648728),(88,56219662816064871652835344),(108,9187573055923462897873),(113,1094498969097773234),(115,3505273217412321640473),(141,91819019944070),(142,94018043199622),(143,98416089710726),(144,40546362808845060489775204407403012247),(145,14905419600110310195234),(146,8966158070098450620623),(147,95117554827398),(148,99515601338502),(155,194621209362531),(160,1324087979945549830),(161,1324114368224616454),(165,8389107736),(169,4612194984015528648721),(170,8523413684433464967302),(171,69521315270132644193656966),(172,1035927981128999046),(181,927808049665204302),(182,1135044011469643943),(184,74962330121229603585056975),(193,1342104577746755594),(194,262473513392650549699564290058),(198,102266259734699),(199,95669055742090),(200,102266125508746),(201,9187523502576551821372),(210,16309092526),(211,133605160050835),(218,76171477306276164662591656),(238,16107577518),(239,101717040857265),(242,69520134529876093897367686),(251,11289668611578937106450),(252,9150521906047507890285),(253,2312442300355490579888528234397714),(261,5050921698480637400433887798542482),(262,56826413423925238221193362),(263,74055635513298410416554126),(265,52174511276858908223245567086349860904),(271,126034796609696959604080660),(274,1121529914053157077),(275,623997044361407791257462661287),(285,1425502),(313,16644513974),(314,3449203),(323,4722789853673566847002),(337,11585118260682304167978),(344,2515266397298923014271456770277404),(346,16912982202),(347,569519219266552935536223912070),(355,37783101309053011734274065),(363,14794739153262386675778),(376,103375480398456633684475911),(379,12027664488512367419398),(380,2069053393575331976329668780900358),(383,9150666051479267909830),(399,8486488679886492393677),(402,1139547611097497821),(406,1135044011537080521),(411,2028466290842674116885172300431366),(412,1139547609419407541),(414,136903627784342),(417,12175256455500821782538),(420,75264598474116210959696072),(429,13429788193594314154028),(432,1630361895557636173),(433,101167352160403),(444,8929061902373466005673),(463,16711983286),(468,1121528814205788361),(474,2028466291749516060052333485178886),(482,12470404365078758055954),(490,4612231017210392805405),(494,995415378779332754),(496,96218677297201),(502,1121521666105155791),(503,75264524642109967363121334),(505,1540282755446235158),(509,7859263338288086687922),(518,626472622171585122908977684688),(521,562075254473510201339326947350),(523,626472924513770026206316077244),(530,1121529363626131625),(535,5132066197011603266104679483474121),(540,122408203798455938494070850),(542,114363102478407),(551,9187568539678377894089),(556,51680335159311),(563,1657386792393703503),(565,13577884615422711234614),(585,284758551601751309691830812694),(586,75264524642109967430238414),(595,1982691),(596,1884387),(597,136355079839911),(619,1121529912375042229),(631,297137347494716228791800496162),(632,13282196226605859799080),(641,1080992019110232232),(642,1117020816129196200),(643,1117024664621220008),(660,277331515939561726010775109666),(661,13429788193594314162220),(666,138554573168812),(667,131957301805227),(668,138554371711148),(670,103367400792108542938767439),(708,13724918087124272185396),(709,13724936103172250435636),(713,37783396497502685851615326),(718,1135043461982863572),(719,1117027414004367540),(720,1135041812513849524),(721,117655328178225),(756,9335174027911947329752),(758,1121528812326486185),(763,28992077918),(770,14351864145614343323654),(771,8486466158039661658246),(772,14315123789751604543522),(773,963869287847886934),(774,14942159955973048975366),(776,15089887040847405711394),(777,139102583701590),(778,4612194984014522048529),(779,1544765462205054998),(780,3547451),(784,3547417),(787,3547421),(788,14499591230488700059682),(789,76171514199765414411894955),(790,14794739135668052885538),(791,14499591248083033849922),(793,9187573042176412975271),(794,3186983),(796,3187015),(797,30225285546889652440727562),(799,19949416044135956002979846),(800,3219763),(801,2434178864865653283477311055216692),(802,38689869442725882091987023),(803,14315123807345938333762),(804,117653516001335),(805,14647165200672710262850),(808,3449143),(811,3547447),(812,1441222257623359536),(813,3416379),(816,113258086907965),(817,80273610948675),(822,129361814882706616266219546),(823,3547457),(824,1441222257623244817),(825,2028448957264014187361744988487686),(826,14942313105852063088706),(827,80273610948709),(828,1035908187906162790),(829,1089951383434608754),(830,15052993570294320398402),(831,1080944184179867760),(832,487301631484064890391735115939970007236679),(833,80273610948636),(835,3023183),(838,4612194984015461744688),(839,3514703),(843,1116972981198831736),(847,3449175),(849,3514711),(851,3383643),(852,3416411),(855,3514715),(857,80273610948714),(858,1441220604195176496),(859,64685206127272410331078795),(863,2941263),(864,1121528813870399686),(868,1544791853705740358),(872,3416427),(873,264948790558054204299589271594),(877,100949254004974105169363023),(880,1026919683100868776),(881,73148498570860252624249006),(882,284757342233196325944452268046),(884,3383667),(885,35063091988392191936053318),(886,981898531509231771),(892,2842959),(894,492728548786953075409384194062),(895,138554371571884),(896,284757342233196325944452268058),(897,76171477306276165937881288),(899,4612231017210325631005),(902,1508769654561849426),(905,626472622171585122908642083016),(907,70375052902448),(908,101716705263788),(909,4612231017210527318076),(910,28186771550),(911,28455207006),(912,16616688715103144019930474951534026758),(913,63145348290971402350547985950191345693),(916,1085489020191482032),(934,80273610948632),(950,100949106390483070995275783),(965,1085497817895248080),(966,80273879416966),(968,819735405792378934),(970,837749804301860922),(972,792729753094414482),(974,927821796849270862),(976,1135006073687965820),(978,981864992377716826),(979,1139547610493460696),(980,7822338331537795268742),(982,1441222253462618141),(984,133603012305043),(986,23287824478),(988,4722848418613416312911),(990,2454431560583041301546289728946210),(992,8929264587446643253417),(1022,93469629595742),(1098,196819561537603),(1099,196819561537571),(1100,125359158403281),(1101,113813011112078),(1102,136347495833649),(1103,1121528813870096557),(1104,68725785362461),(1105,3449209),(1107,138550948364349),(1110,27717009502),(1111,4722911482202540408888),(1114,3383611),(1115,2028448957264014187371642338213922),(1116,3481959),(1117,38689869460746878073749542),(1118,4722911475605470642232),(1119,4464634545523806421080),(1120,15200693644017212915768),(1121,14020088508102268911645),(1122,74962256293719262832951494),(1123,972895730972352647),(1124,8523422700980246069390),(1125,8412692695292820635790),(1126,932341341542989959),(1127,9187527987483609186358),(1128,28723642462),(1129,4722789852024635015190),(1130,131948912025659),(1131,101167352135703),(1132,113811266068646),(1134,911162559004888571988586995760),(1135,118209782169742),(1136,1396182408629731366),(1137,981899081869263046),(1138,1666466560019808338),(1139,8966158076145764524175),(1140,132506722082992),(1142,2629947),(1143,1121528814205984944),(1144,1044962122311065775),(1145,963866537121988686),(1146,963850593868234838),(1147,100065155334198),(1150,3481935),(1152,16175112400),(1153,232760536037143348928926007322),(1154,316950432973840415854866948125),(1156,1134987379708313724),(1158,1040449725382910154),(1159,139103523545288),(1160,1094495120471548102),(1161,119856364732494),(1163,125358554357967),(1165,8523391177432659263695),(1170,14765719633),(1171,2810191),(1172,6899870507521614692486),(1174,1117010367546572857),(1175,1040432131183337622),(1176,3416445),(1177,824241204979908742),(1178,113811198787734),(1179,113811266068650),(1180,102814740168794),(1181,96217603424395),(1182,102816082477195),(1184,3383631),(1185,27506309415048039130251290),(1186,1139547611097399480),(1187,9298280537558256320614),(1188,136353804197974),(1190,1139547611231748312),(1191,1139543210836205744),(1192,2941271),(1193,1544791853705510950),(1195,1044962120432017583),(1196,1040432130981970062),(1198,8486484121853924925523),(1199,8929260079443331440723),(1200,16911933499),(1201,126456320278589),(1202,133053390143549),(1203,842269348726947979),(1204,73450840764777346622742678),(1205,16912302141),(1206,13318846477486608433158),(1207,972895731307430035),(1208,9150670557827942449320),(1209,16711983288),(1210,102816686727315),(1211,1085489020795486384),(1212,3481969),(1215,981898531509231754),(1216,981898531508961418),(1217,9335079443522538561735),(1218,563013731270230072),(1219,4722789854223926640666),(1220,16980295766),(1222,226507985748024),(1223,1445688469694595098),(1224,1044962122311327951),(1228,3416435),(1229,3088755),(1230,136346555850807),(1231,936862532081139847),(1232,1121523314097201318),(1234,1049465170840576134),(1235,13577380161132188794897),(1236,102266461053066),(1237,837765749099577482),(1238,11585073225236054728730),(1239,16643465271),(1240,1445688469694529562),(1242,4612194984016132948048),(1243,1085492868750647503),(1248,981851245260513335),(1249,13651108582383788974135),(1250,1117027414004408500),(1251,75264524642109967228846280),(1252,34760122465543010514051094),(1253,3481963),(1254,8892375575410322546830),(1255,103915594293390),(1256,96218677321870),(1257,837765749099683982),(1258,1135039611141693582),(1259,563001634427650090),(1260,1085497268072218825),(1261,132505110683753),(1263,9298244502169805258924),(1264,9298086821201158496334),(1265,132505916866767),(1266,932341339932147846),(1268,16107552817),(1269,1396207697464320022),(1270,14020088508102268911676),(1272,3023191),(1274,8486470663288824971407),(1275,8486470663288824971398),(1277,8412683685344585539734),(1279,3449191),(1281,1040449725315760270),(1282,1026942225773961416),(1283,9298262516566905512115),(1284,936862535571259531),(1286,114363102478511),(1287,1085485721589465289),(1289,131953543487656),(1290,74962293209726508034818248),(1291,125358889951436),(1292,1026938926433427591),(1293,15089999657227509891106),(1294,136904500256972),(1295,1121523865262686420),(1296,100616455241779),(1297,16644513965),(1298,4612194984014454939665),(1301,125359158419656),(1302,9298239990322364334134),(1303,113643749955257344492765209),(1304,128457260727661745998151750),(1305,16644489273),(1306,136903694032953),(1307,75264635363109006095352008),(1308,9187559531376926834827),(1309,1914089222441615402),(1310,13761721467540317995042),(1311,113813011087535),(1314,8486326530506415587462),(1319,132506453704913),(1320,9298280542513307254996),(1330,13651113095330943262770),(1331,1026919682631098536),(1338,977398780709625990),(1341,1121530462063894697),(1342,136905573990569),(1343,4612231017210527285304),(1344,4722789871818260496410),(1345,8486479672687237652682),(1346,175930249510941),(1347,7505387856700126030729720984199195),(1348,13356005721448725102666),(1349,1121528813870252208),(1350,113650834045464184061886489),(1351,9298244508218461757648),(1352,8892375597952793968813),(1354,114363102093451),(1357,27918336094),(1358,4722929496601989464156),(1359,113809789468811),(1360,9187577559523492823249),(1361,69521130771167260804972683),(1362,576529478088851485),(1363,4722789854223926706202),(1364,131952805003313),(1365,118761685926023),(1366,114363102478471),(1367,175933739761724),(1369,8486475169637500305608),(1370,8486466158589753508040),(1371,109413756493959),(1373,75264635363109006095343816),(1374,136903963369680),(1375,14765654105),(1377,15906570445),(1378,7490215859675513274510),(1379,13208413754460270772294),(1380,116010826260627),(1381,1121523315976634537),(1384,8560329705974331457736),(1385,1040455772629491847),(1386,1121530463808970968),(1387,111829881547431942942285874),(1389,12618550336945597931607),(1391,1089990971021205705),(1392,7302553858654636807934968194465862),(1393,9187514494833246453960),(1394,76171514199764864455123152),(1395,13761568335255637671942),(1397,131955691233486),(1398,9187573055923462799573),(1399,2271889873848535090615370251567138),(1400,5132066196709925222530982016852142),(1401,1040450275608510671),(1402,1121528814205984976),(1403,1089970077414260850),(1405,1135041812513890484),(1406,827009236169686802115452338255),(1407,98967724851368),(1408,136904767873081),(1409,98967590600810),(1410,119861331779735),(1412,1121523863249158325),(1413,70375052869680),(1414,136351656124432),(1415,916151800548492188689950965810),(1416,2312442300053332916468614301057042),(1418,18943669405368483423012558906721632274),(1419,307042983687456028022492430370),(1420,118761685827767),(1421,119859250946183),(1422,145657470096019569166547312004427082432546),(1423,100615380738099),(1424,1117024664621359281),(1426,2170475350252355925755882562535503),(1428,70375052902456),(1429,130305953980587),(1430,940907275311942854472238596145),(1431,842273746773524627),(1432,569518312424587249826945130696),(1434,69521278372141998269890760),(1435,284758853980834210783664201807),(1437,131955691249870),(1438,940909693458729988909940834361),(1440,1666466566462398514),(1441,1121528814205796553),(1444,114852675792886373922201692),(1445,68725785452592),(1446,4722875446807511892016),(1447,8929206035155875692742),(1448,8929264583050610270409),(1449,133056478109894),(1450,9335174029561080512725),(1451,132506990485703),(1452,132506990485680),(1453,1103507267192979656),(1454,138554572144701),(1455,972895730904776839),(1457,118761685434439),(1459,13318999609771288756258),(1460,13466420430076284846086),(1461,127008761258150),(1462,1139536064547520712),(1463,8966144558749409992854),(1464,226507985715248),(1468,10067492891),(1469,138553297944777),(1471,921139219441970303187357958226),(1474,8560329705972183711912),(1475,8929061901822569136274),(1476,1089998115900416135),(1477,136905574121529),(1478,9187564032779745624237),(1479,1121521666105204940),(1480,1121523315976560841),(1481,8560329705974532849870),(1482,76171514204269013838307544),(1483,623997044361412295409798979800),(1484,9298280542513911234761),(1485,1441222257891827768),(1486,175930249535536),(1487,1139547610493149365),(1488,4722888963654916227154),(1489,66526762164272),(1490,1135041812513849533),(1491,1121523315305275561),(1492,97318457401512),(1493,14295613568),(1494,136903627743435),(1496,9335174032309725266120),(1497,8929206035155875651785),(1498,114363102224523),(1499,15089945614031377539106),(1500,1026942225639629000),(1502,1094493471136735379),(1503,1135039612819472587),(1505,8043748804420351656137),(1506,13208620915095327400015),(1507,981897973699403803),(1508,1026942225236975816),(1509,9187564043226314367183),(1511,13208332681419164295238),(1514,13355924648406880313355),(1515,911198831170329092483483123760),(1518,100616790794378),(1519,1666466560019677234),(1520,138550679412790),(1521,100067437764751),(1522,12618090910408166268950),(1523,12618090910408166268998),(1525,4612231017210124402744),(1526,34760011924705551143452694),(1527,819748601811025974),(1529,1441222253462593561),(1530,9150404814659709632569),(1531,13651153631026661310546),(1532,1085463729074946190),(1533,132505044336782),(1534,981904030141407378),(1535,8486322025257252274310),(1536,837766299459616934),(1537,139099765039242),(1538,1044962122311000233),(1539,114363102445743),(1540,1049465169229701263),(1541,1040428282691272873),(1542,1085497266528559277),(1544,96218677100583),(1545,972895730300936330),(1546,9335169526511208620205),(1549,4722636731286102032410),(1552,98416425255046),(1557,1040432681274695830),(1558,788210208669253766),(1560,7933036814229268979851),(1561,4722614207239979999254),(1562,1441222253462552605),(1563,842269348727054478),(1564,1040455773166624934),(1566,828762948495360138),(1568,968382784086392978),(1570,111829918476942290041921591),(1571,15369437304),(1572,1878064824006098994),(1573,11437499272096421175334),(1574,125908511481958),(1575,8412692696942356586638),(1576,29922832695026112912244742),(1577,1044962121573064870),(1578,15369633904),(1580,128107534688406),(1582,1121530462130905270),(1583,134706416558269),(1586,127008760782983),(1587,1878064273109434418),(1588,100615448510550),(1589,117659959222411),(1590,824243403734728790),(1591,101167352037514),(1592,1121528813870399654),(1593,111225898279992691517685777),(1595,70125667467947571359842438),(1596,9335092958170114023623),(1597,34760122461037210118594582),(1598,138554572284028),(1599,121510666264714),(1600,1049465171377447046),(1601,100953791849970842697588750),(1602,1035947225669755014),(1603,1121528813870317752),(1604,8412526042313250930856),(1605,102816149790859),(1606,842269349062525062),(1608,1135039612819210412),(1609,842264949606695046),(1610,99517547561103),(1611,1085463729074913426),(1612,1035941725024346255),(1613,8523413693231168536710),(1614,101716571013289),(1615,127008760971335),(1617,102816552026166),(1618,824254950485901447),(1621,532377693099126095157727977610),(1623,9150634525731381903510),(1624,1085495068847669424),(1625,127558852501670),(1626,11843327642267988451354),(1627,102266997956777),(1628,12322906976431257542726),(1629,96217066496016),(1631,96217603424391),(1632,118209245298823),(1633,9187577545776107536564),(1634,968374534997622918),(1635,968374537145409671),(1638,842273747109200022),(1641,9298248997517256466510),(1643,1135040155125456912),(1645,56826413423925238221193367),(1646,8486321992267675230262),(1647,96218677297287),(1648,127008962691278),(1649,1040455770549117063),(1650,96768768532615),(1651,1040432681274704047),(1652,6789226075725338370219),(1653,13577348635934797389872),(1654,138554640228553),(1655,4722848418062922276878),(1656,96768768688143),(1657,1085492869287575764),(1659,12765628834750780792858),(1660,1508763056686776390),(1661,4908912642396202648349303235002568),(1662,1117024664621359272),(1663,131957033476281),(1664,1121523315976298665),(1665,9187528014429429596364),(1666,1139547609419653304),(1667,1117010367546597430),(1668,118761685573767),(1669,1117024664621293736),(1670,891813343278465159),(1671,1116993322700849286),(1672,4908912641489139218137072927146134),(1673,1080984871345234126),(1675,120407731691654),(1676,1134975281925840971),(1677,1103483076057931942),(1678,986403780873633931),(1679,8597218685024632193230),(1680,96768768655499),(1681,9335151511561802580140),(1682,128104850071694),(1684,576949579437753854169768378502),(1685,981898531710288010),(1686,1135044011469701289),(1687,1121515067961565368),(1689,73146875099735434166681735),(1690,563013731270197277),(1691,10334953487),(1692,96768768688283),(1693,13208386729564038815782),(1694,153825742750172195952898288667683769876514),(1696,128106460790951),(1697,1026919682899542184),(1698,7342512083313423121744144143638577),(1699,1067455378080784550),(1700,76171477306276163790143656),(1701,13208337187767973437478),(1702,986380137682550918),(1703,1135039609061081193),(1704,16175112368),(1705,9298194954321929101383),(1706,828762948562706598),(1707,599232500292500697545736077446),(1708,614091105974070521880817033383),(1710,569518312424582741825109966982),(1711,569518312424582728630970433670),(1712,69521130766643865874161798),(1713,792729752087707787),(1714,9150666051479267508390),(1716,8412544060559849750675),(1718,1035941177416278155),(1719,1765440743427858438),(1721,1121530463808970936),(1722,824254949210833034),(1723,6789226069126523469958),(1724,9150675058121249792105),(1725,1117019159009247337),(1726,564555066033151200969620537478),(1727,828762948696924295),(1728,1116991675178483832),(1729,932346290217803914),(1730,9298249001915302977622),(1731,73148904457777767224107183),(1732,13355924648408021327914),(1735,13651113095330339184727),(1737,1135043461781430389),(1738,124806650757288),(1739,74962256293718160435437736),(1740,8412557571359201657000),(1741,1026919682631073959),(1742,1135041812513841332),(1743,1089984367172657233),(1745,1117012562744901725),(1746,1089990964980629597),(1747,30225396254380090508771338),(1748,30225912776728252397215784),(1751,931005871798895127404382863416),(1754,623997043402050974995499638963),(1755,68915671629080378624761991),(1757,9298262511619103187123),(1758,1085481873164337325),(1759,38689869402176441069002778),(1760,6936818046012461760659),(1761,247604330274300416515931127814),(1762,50033081278492),(1763,284758551638698843234070356047),(1764,968375087236792467),(1765,1040432681274720431),(1766,132506722099376),(1767,9298280542513306992820),(1768,1040449723772100783),(1769,11437499272096421175318),(1771,927840490828922958),(1772,75264524642109965081100456),(1773,8486484121854260568154),(1774,13208332681419566997542),(1775,15975398314778928013338),(1776,837732759723499571),(1778,6862981525173181931655),(1779,569508639837294579293726507175),(1780,1035926881885814886),(1781,1094502817254269129),(1783,233104854622302),(1784,5030639288877022623496438497558675),(1785,16711983320),(1786,11807051172558286553136),(1787,16644964481),(1789,842274297670402223),(1790,12322888959833724805134),(1791,1950125162796302374),(1792,2434178864865948503441732438204450),(1793,6863017558368784269427),(1794,1010195646232350740450671951938),(1795,1324114368224616471),(1796,74962256293718159898493070),(1797,1914089222441812010),(1798,932341891634380939),(1799,8523413693231168536719),(1800,7637789816663504404615),(1802,7896048721899419648086),(1803,1080977168656080974),(1804,891425031574052344718489354278),(1805,8892294512816187367510),(1806,1117005969499996217),(1807,1441249195926708280),(1809,113811198754843),(1810,1035948325181448397),(1811,69521278340602505079373966),(1812,1657386792259280913),(1813,96217401974833),(1814,932353986262294667),(1815,517286689427102108695301729244003095109658),(1816,1026941675816779983),(1817,921139219441970303187357696050),(1818,10884029392041627942946),(1819,1067478470845169864),(1820,1121528813668868272),(1822,1080962878159519856),(1823,111829881506892948957519927),(1824,539769061058762446553242501160),(1825,127008760193063),(1826,6863013050920530706601),(1827,1139544861982818365),(1828,626472924366146514227314466984),(1829,1010270902270517682980094640178),(1830,38689869460746878073782314),(1831,103916131229862),(1832,19109680895795185690677187267669344262),(1833,9335174030110903369933),(1834,1026919682966642856),(1835,932347389192487050),(1837,981897980947316763),(1838,981883686357368922),(1839,8855473044873370263623),(1840,1135039061318017102),(1843,9298244507668705943771),(1845,1067478468093370536),(1848,1040450275608486038),(1849,38690090848697360352739384),(1850,69823878775441777262977166),(1851,72846304009446391815987376),(1852,119310837670039),(1853,38690238436166247341867100),(1854,1040455770616176806),(1855,1040455771018895529),(1856,940906973449409311594649436220),(1857,8523422700980246069387),(1858,14496276561),(1859,1134975281925677083),(1861,8486484108109022879815),(1862,6937153602757642903437406078885910),(1863,100949475365900790123339790),(1864,1540348726613663766),(1866,1035947767908229147),(1867,842273747645841542),(1868,1080930438539321431),(1869,1035945570160394329),(1870,122407908650548009959440401),(1871,8597020504648110669993),(1872,623996742093014339266683461804),(1873,118209849516210),(1874,19084608424911073897227272737965378333444705984738815713230877),(1875,1414224295265525810),(1876,968376736571383955),(1877,68915671633582329186009230),(1878,914327493124669579),(1879,1085468127255666827),(1880,1094492919300546707),(1882,594267742928275589939755794544),(1884,8929174493463661822102),(1885,139104327958586),(1886,842258351731556380),(1887,986406528176316550),(1889,968374536943911051),(1890,1116995522328051832),(1891,6937183316948720518830955654995990),(1892,203417369329699),(1893,96217603334167),(1894,74962293182698311858643142),(1895,626472622171585122908306514120),(1896,13872528070710125060121),(1897,1085468127255675049),(1898,100617059229834),(1899,918845936159113239),(1901,8043717277023331893326),(1902,118211594076249),(1906,8043712753078981705863),(1908,9187505489833484738763),(1909,133056410730662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7444380c31391 0x5c3f887651012 0x2ae0558762815f 0x7540a98de101cd) (w 0x21c05580c30162 0x1f7a055c0170072 0x2ac3f7872d0c2a 0xd41ca80170122)) (q (w 0x1e240618c7a8123 0x1fdc3b5880f111e 0xe404380af0122 0xeac01b85cd002e) (w 0xdc2e8803500b6 0x5c2e48036802f 0xd60398110802f 0x8d45478d410ff9))) (q (q (w 0x2aa45854037802e 0x5c4d780371bee 0x25a46a08bee806f 0xe621985c7151e) (w 0xe451689590475 0xb8421985cf006e 0x171c21883f70922 0x28e411d4037802e)) (q (w 0x2b542de89691a82 0x2c0298311006e 0x10cc1ec856d01fe 0x42c0848b7b0862) (w 0xde00b85cf0b8e 0x258401cc5fd101d 0x216a02dc2bd058a 0x1ce442883919ee)))) (q (q (q (w 0x8ea01bc49b006d 0x43406480cf185a 0x17f43dc4091802e 0x1e743d286b31212) (w 0x4441d983d90056 0x171c04884310866 0x26c2048c03708f2 0x1640e5805b02fa)) (q (w 0x2b0c1b983670aaa 0x16a055c9610936 0x34840f181cb131e 0x10b426684ab01c6) (w 0x1414055849107ee 0x2a3c5bd85cf1a4a 0x171c4b0849b1202 0x1ed202dc0170476))) (q (q (w 0x201c4078cf70bfa 0x11e402d87ff0ff6 0x16e00b85cf0b8e 0x3a9a055ce8710b5) (w 0x2be119805903c6 0x124405a837306ce 0x18c05740b18022 0x2c416f8405069a)) (q (w 0x18e69281d70026 0x162057c3670699 0x76c058c1b10352 0x14642aa817700c6) (w 0x199c45a89310bc6 0x261416085770cca 0x11e44b080ab0bfa 0x18e4808a8f015e))))) (q (q (q (q (w 0x203c3b985fd1549 0x126c519805b00c6 0x9cc2e785c7056a 0x2584594405b802e) (w 0x2022031c0171bee 0x1cbc4078773058e 0x18c05ac7ff100e 0x3440868a3300b6)) (q (w 0x69202dc5cf0b8e 0x171c5bd805b1276 0xa145a580aa80b7 0x258415e8665116a) (w 0x22843b94063802e 0x72c0be8063101e 0x17042aa805904ae 0x12442b68ac306e6))) (q (q (w 0x2bc57283491566 0x37cc24d85c716f6 0x173c01b809100b6 0x6c40f04063802e) (w 0x16602c81c513a2 0x199403985fd0581 0xa1432e88b50d5e 0x37674088528177)) (q (w 0x37422e80ef1b89 0x199433386a71262 0x10b42fe83b30582 0x2ec2678bc70156) (w 0x9c40ac85910b7a 0x5f40c4863302de 0x25840058a3900b2 0x16605a81a5002e)))) (q (q (q (w 0x1d943928a250ea5 0x9743b1876b0eae 0x11e40318a2d00b2 0x171c5bd80af0b9e) (w 0x16601b809100b6 0x2dec02c806b0349 0x16f202cc0910b8e 0x10cc2b6831112d2)) (q (w 0x16c02c80d10862 0x2dec048800b006e 0x351c2aa40378b8e 0xac013843280b3) (w 0x17e42fd888880b7 0x10cc02d831080c7 0xda02dc0d111be 0x5c3da40378932))) (q (q (w 0x5c5a5409199ee 0x2d61b68728815f 0x22b205dcdf3146d 0xcec54440dd802e) (w 0x38e26f8e2881bf 0x2162073c601106d 0x35b421941018c02 0x16e02d80d101fe)) (q (w 0x263207fc1cb1aa1 0x218419b4153853a 0x99430441698f5e 0x220c2ff887e83df) (w 0xa4651982c483eb 0x224211dc0170475 0x20e2163c5fd0c02 0x17f442d42fd8cc2)))))) (q (q (q (q (q (w 0x10cc1d986fc8607 0x2682183c0170862 0x54426d4311828e 0x17f463e430b8616) (w 0xfdc1fe8ab2869b 0xdb600b8a8086a7 0x33ea1b9cb0504a1 0xd4e01b8ab306a6)) (q (w 0x4721beccd3106d 0xe1612a8cc70196 0x11821c3c0170835 0x5c22f43b1802e) (w 0xf4600b845c878f 0x108a1fec0170841 0x5c20e4405802e 0x107600b84648837))) (q (q (w 0xe021bfc01706fd 0x5c1bd4381802e 0xe0e00b838286f7 0x29fa20fc0171141) (w 0x5c4694421802e 0x109e00b88ae8847 0x17da221c0170b25 0x5c38e4445802e)) (q (w 0x117e00b8a9a88bb 0x1c7a230c01711a1 0x5c1434463802e 0x119600b8722850f) (w 0x1db2237c0171209 0x5c57e4473802e 0x125e00b86d2890f 0x26d2252c01713ad)))) (q (q (q (w 0x5c45d44ab802e 0x133600b8ba0895b 0x2a72272c017117d 0x5c38d44e9802e) (w 0x13b600b8aa689d7 0x2e8a284c0171205 0x5c6f7450d802e 0x149e00b8e2e8a4b)) (q (w 0x1c5a299c0170d19 0x5c726456d802e 0x116600b84588b0b 0xfca2c9c017130d) (w 0x5c6df43f3802e 0x169e00b8e728b2b 0x3a322fac0171cf5 0x5c45e45f7802e))) (q (q (w 0x185600b8e908c1f 0x329200bc0171d8d 0x39420e461b804e 0x187e27e85e88c3b) (w 0x2cc2312c86b0649 0xeac2aa8ab506d2 0x18ce2fe888e8c63 0x18ca326c86b121e)) (q (w 0x35040e4464f8a5a 0x25fc03b865d9b06 0x172c0d789a903b6 0x2a8c2fe888f0be6) (w 0x16d42dd8a83063e 0x15442aa8af509fe 0x278c55e8a1d0c9e 0x19361d5886b0c9a))))) (q (q (q (q (w 0x13f45cc85e913c5 0xeac32684531686 0x114c312849e8c9b 0x193e4358b6c8c4b) (w 0x132412e815f1629 0x22e415e8283050a 0x1a94350866f0c32 0x30c12887f28cbf)) (q (w 0xefc32f80170172 0x88c3c280ef1286 0xa5c0d78af70422 0x21e419d85f305de) (w 0x13fc2da85bb0396 0x215c440880b09ba 0x172c2a8855515ea 0x287429687670b92))) (q (q (w 0x2af4423864f086e 0x21a44358625121e 0xefe319864d106a 0x8ea1a9ca2b06a5) (w 0x193e0328625838a 0x347c0e18bc5108d 0x27fc20e83b30476 0xdfc344868b0d52)) (q (w 0x2bdc07781ab0c9e 0x172c114833b1016 0x153c2e485f310ae 0x29f42e08aa109ba) (w 0x2b5443c88810b7a 0x193441a890f0b2e 0x293c22883af072a 0x18cc1df878510d6)))) (q (q (q (w 0x19360eb81a4877f 0x212a32fc6a307f9 0x1b241c346618bfa 0x122335cd5310fa) (w 0x1262aa83750362 0x106a346c5fd0fed 0x17f43b546178c2e 0x1a6e2fe887c8d27)) (q (w 0x15d235dc953070d 0x17f4439437386e6 0xc446681a48d93 0x1dc11d46cb8626) (w 0x76a369c3910d9f 0x104c26c46df941a 0x2ac4a14413892a 0x12a46a985750766))) (q (q (w 0x9b434680c30826 0x146429887a10442 0x95c2dd81730aa2 0x173c4078661086e) (w 0xc0c44288390676 0x1ec1c144138b9a 0x23f43a380e10db6 0xff435286a10c42)) (q (w 0x1ee19d80c304ba 0xdcc100864d0f41 0x12a46a9807b0fee 0x16fc6b984ff128e) (w 0x114c21b853b0826 0x1734181844d0cc2 0x1dac44286c9143a 0x8041b940e19072))))))) (q (q (q (q (q (q (w 0x8ec6f380588827 0x16ec3d084a90826 0x155c6968b8d09e6 0x2c4d581a48c43) (w 0x38453a802b0062 0x293c2e6844d0c42 0x171c2e786c90bfa 0x14c436f40e188a6)) (q (w 0x2bd46588bbf02e6 0x1b2452784f31ae6 0x193460381da8c43 0x2efc4d484ff0d96) (w 0x188454186311546 0x1b245278a1d01c2 0x171c22685cd0b9e 0x7640d240e188a6))) (q (q (w 0x154429885fd0f42 0x114c5278a1d1962 0x16d42c884bd0b8e 0x37cc52740e181c2) (w 0x75c11d41a581c2 0xbbc67c83828c43 0x19362fe88388c63 0x38607081a5093d)) (q (w 0x6960708451093d 0x10242ba80970165 0x2bc22c8dfc812f 0x1b6c2648807110a) (w 0x1b2e17788fd1172 0x1a3c36d816906f5 0x95409c84c90d86 0x2e406080bd087e)))) (q (q (q (w 0x1b2c3508405070e 0x12a404b83b30ae6 0x13741f284d70b9e 0x1a6c177858f0b7a) (w 0x1a8204bc4510d26 0xecc2e784050d96 0x9c4061822b0812 0x29f434980970d1a)) (q (w 0x16f41ca85c109ba 0x1934112869b05de 0x163c0d285c70cc2 0x114416d89e30692) (w 0xc0a04bc3bf01c2 0xefc2e380970b9a 0x15442c78e36812f 0x77c2ac40e18b7a))) (q (q (w 0x17f445382bc82d3 0x2ad40058c7e834b 0x19460841df856e 0x22e411d83830992) (w 0x1424356817d11fa 0x2ac19d829d00e6 0x17f44428789101e 0x1a6c0ef864d05de)) (q (w 0x173c0708ae509ba 0x1b2404b8479077e 0x2a3a039c6610606 0x17f4442422589fa) (w 0x25c1128072856f 0x1ec34640738d92 0x1e8425488850826 0x1a4c21b830303ae))))) (q (q (q (q (w 0x198434d864d05de 0x16d42dd823b0bfa 0x25dc2a88a8309fe 0x2ee450e837115ea) (w 0x25c1df807308a6 0x12a410540738d92 0x12440d380d10b9e 0x3842798bad13f6)) (q (w 0xefc01b844d16f6 0x283404b86c900e6 0x1cc1df80370476 0x1ce04b849b012e) (w 0x5cc0d985fd0f41 0xebc3648e391686 0x33418a8c7680f7 0x164403d40e181a2))) (q (q (w 0x114c27e85bd0b86 0xefc36480731456 0xefc2e38073812e 0x25e061861680f7) (w 0x5620d3c2ef1bd1 0x1702014c1c50052 0x30240e2420b893a 0x320c42142258386)) (q (w 0x2d424843158676 0x68c277434999e6 0x3672209c5490a8e 0x132656a8c87045a) (w 0x32ca284c22d04e1 0xfba0b6c4f302da 0xeb47294573894e 0xfdc50686e28d97)))) (q (q (q (w 0x1b7e06884311792 0x95c0e58ce70475 0x1b9e16182c10dc7 0x1bf61368d1b0b81) (w 0x114c615802f061d 0xc3e5d3826f0622 0x6a430d84a71935 0xc460a78c2b19ce)) (q (w 0x25ba0ffc1ff1b91 0x34c5af47098196 0x170427e8b5a8e1f 0x316428147158b86) (w 0x1c6e0b983788e2f 0x1c761f3808f0ce5 0x2b5238fc52f1819 0x6cc54547238b2e))) (q (q (w 0x59c277472995ea 0x2fe23acc5450e83 0x24c422f476d80d6 0x1ed60088d628edf) (w 0x47a3e1c66f0889 0x107208fc8cd00de 0x46a3e2c6890d52 0x94c128814d040a)) (q (w 0x37f4493853c8f9f 0x1f760a784da8fa3 0x4423fec1511925 0xc244bf4819986e) (w 0x217e1d587288613 0x21c61ed80b7014d 0xdb2449c579145d 0xef420e436d877a)))))) (q (q (q (q (q (w 0x22962518b249143 0x229e27984a71725 0x232c088802f1901 0x78c12e80969153) (w 0x94c0d782950d1a 0x326408681db1752 0x2ac40788a900ee 0x1a4c228843701ca)) (q (w 0x16ec1b4855515ea 0x28741d68bbf09fe 0x1b247748303077a 0xd34039844d0cc2) (w 0xb9c3694097858e 0xc0c1de80971286 0x10dc03983351dd2 0x28741d6844d0cc2))) (q (q (w 0x25e1a686c9058e 0x76c2df812d15f5 0x13cc42f8a8b0e32 0x156c04b8ab5141a) (w 0xeb4229844d00e6 0xd3436482c7143a 0x19ac2518884812f 0x15441de887d09ba)) (q (w 0x28141b8830315ea 0x1984229843700e6 0xb1c50e83ad089a 0x2ae04b834d0d92) (w 0x4e418183bd0d75 0x12c1ef81c908ee 0x17c0ed801100d6 0xdd426e84ff0362)))) (q (q (q (w 0x156c2a880490aaa 0x1984228843700e6 0xb1c50e83ad089a 0x8ea024c34d0d92) (w 0x394142817d1a72 0xecc36284770c32 0x13742a6866b098a 0x1744407829d0946)) (q (w 0x1cc4428b370606 0x354c0248519069a 0x21f4163844d0cc2 0x25c32684370156) (w 0x30f411d404b8f12 0x26b412b87f700bf 0x1b143378619034a 0x6c63c4880f053a))) (q (q (w 0x724019817503b5 0x24240d884cb0272 0x42c08480f70322 0xc0c25180e501f6) (w 0x11343308885166e 0x10dc163834d00e6 0xce0e580970c9a 0x26640d28b010ac9)) (q (w 0xe1c352869d0cde 0x72c01984770766 0xc0c2e8804b11d2 0x14c44428b370946) (w 0x354c18680490a32 0x114c21b807310fa 0x25c326844d0cc2 0x1b241638a1d0156))))) (q (q (q (q (w 0x1cc2ad88a7069a 0x25c163844d069a 0x1045b4852a8067 0xbc42888517033a) (w 0x1af434786a30da2 0x131431883c10d86 0x128c2a884dd0cd6 0x10dc29d8073110a)) (q (w 0x193441287bf06aa 0x2bd46a9887d066a 0x28741d6803306d2 0x1134330834d0d92) (w 0xce2fe8097058e 0x278a024c07703b5 0x156c01986c9172a 0x12e163834d00e6))) (q (q (w 0x2ad45518a2b18fd 0x156c36489e3172e 0x13f41d5803300e6 0x12e1a682c70096) (w 0xc0c1de88a5056d 0x2a3c26e84fd1456 0x11e4025864d0cc2 0x1b2424f8b970d36)) (q (w 0xd3401980730ab6 0x3c6be4097858e 0x1b0434d40ab8026 0xb1c1a682e705de) (w 0x42e025864d0cc2 0x11c64b80131da9 0x7c409c868d04aa 0x27fc2b384cb03c6)))) (q (q (q (w 0xeb4344868b1332 0x2e5415b84a30216 0x16f41fc859b0aee 0xe43648a4f0066) (w 0x1a6c11d85d1196e 0x1cc2ad84a7138e 0xb1c0258097075e 0x75c4e64175869a)) (q (w 0x5d41c080650156 0xe5432685d1196e 0x156c253823b0216 0x16f42cd804b00e6) (w 0x25c52782c70066 0x32e20bac6c9069a 0x5d418183bd0e1a 0x198401985bd0aee))) (q (q (w 0x128c08583950c9a 0x156c25389c70d36 0xadc0258097075e 0x5d6163834d00e6) (w 0x1a340a682491a99 0x71c01c81391896 0xe0418180650ba2 0x1b0c32b868f1972)) (q (w 0x13742a784c50d8a 0x193412b823b02ea 0x1a6c251810b072a 0xebc2ad84a7138e) (w 0x1cc15b804b012e 0x1a320bac2c7069a 0x7c40c480f7187a 0xe411d8a6708ee)))))))) (q (q (q (q (q (q (q (w 0x159c2e8864f066a 0x2664181838106f6 0x1b0c35e83bd0d1e 0x100c2cd84c50dd6) (w 0x137427f854f0aee 0x5d42e187150b82 0x42c4e3869b0946 0x12c32686610066)) (q (w 0x293c1d783ad072a 0x156c25380970d92 0xadc163834d00e6 0x342449485d28073) (w 0x19411d81c70c9e 0xf341e480730ab6 0x293c1fc85bd0a9e 0xcc16380390d92))) (q (q (w 0xbcc31f404b869a 0x2a1c021819d011a 0x14442b584c5112a 0x26644ff841d1b12) (w 0x1a2434586a90da2 0xdfa046c33b0946 0xe5419d808d0096 0xc0c1d9869b0c9a)) (q (w 0xfe42de84dd0792 0x1cc2ad8b9915c6 0x1b241a68a4f0756 0xadc01982c70072) (w 0x10c406885728097 0x1cc2ad804b0992 0x293c16380330072 0x8ea025c34d0d92)))) (q (q (q (w 0x32413881291862 0x2e5427f8a2b0dbe 0x1b245cb8353118e 0xd34039855b1732) (w 0x100c2e083f70862 0xb1c01c804b093e 0x1dc38c408d8066 0x12204bc2710262)) (q (w 0x1262e085a10262 0xe3c02486df012d 0x2341a482e5175a 0x13fc5cb83531456) (w 0x1b24025849f172a 0x1cc2ad80391732 0xce1a682c70066 0x122c2478bc3121d))) (q (q (w 0xcc1d589e31202 0x1266188e568073 0xe3402886030cfd 0x10cc04f88c70722) (w 0x37dc6f98917085a 0x37cc48b849f1306 0x12e01980391bee 0x9c462e81311a45)) (q (w 0x29f4253812100e7 0x165c2e08af30796 0x37dc0198b551ce2 0xca01cc04b0072) (w 0x113401c404b8b96 0x6f42e38eea811b 0x1c7c4e285f2812f 0x25c0ed85c70262))))) (q (q (q (q (w 0x14b42aa855109ee 0x243c17283051cea 0x111c22589010e26 0xe40468df70756) (w 0x180440640398066 0x2d5c4ec8ecc811b 0x122c1d58901121e 0x25e0198df713c6)) (q (w 0x25a085c6011119 0x37dc01989e30bd6 0x486301805c812f 0x300a094c5970b79) (w 0x6a40198175976a 0x17142cb8120834b 0xe8c0dd8d2502e6 0xeac0ee81e1074e))) (q (q (w 0x25c01981a9034a 0x29f40d58a66834b 0x14dc2f985c10452 0x4841718597091a) (w 0x6a601983a70746 0x644005806f1ac1 0xeac0d441b1831a 0x6ac2f941a9812e)) (q (w 0xd4455a41db8a5e 0x155c5da852d09fa 0x221a15bca8b0aaa 0x16f404b42c78c06) (w 0x21141de885485e3 0x744b643038c06 0x1a8c2658ae1080a 0x1bbc37883411172)))) (q (q (q (w 0x21dc2518565092e 0x207c432885510fe 0xc0c30188450f66 0x253416382f10aee) (w 0x320408e83170106 0xd441738aad156a 0x5f42d28bb511c6 0xadc24f848f08f2)) (q (w 0xe404b81a50352 0x31e447141a58066 0x123c0d28df3056f 0x25c01981a9093e) (w 0x6a61d58900834b 0x8ea178c2250475 0xa40e1430d926e 0x14b427e8b348053))) (q (q (w 0xd262aa8a8b0aae 0x15342db81df0be5 0x77e1a484fd09e6 0x278c487861f0751) (w 0x6a601980970352 0x243a1a6c5ef093d 0x127c24788e31a5e 0xdc601980970266)) (q (w 0x170a1bac6031c79 0xdd4097890f0a02 0x127c019809706e2 0x78418643718352) (w 0x6941b8812d0262 0xcac36941a58352 0x25c2cc83718b7a 0x180c246848f00ba)))))) (q (q (q (q (q (w 0xe360d48033093e 0xcd41d4ca0d0475 0x30c17382c717da 0x1fc43b28333129a) (w 0x38f4137817902f6 0x211442a805d071a 0x11e404b80390c06 0x6a424f848f091a)) (q (w 0xdc202ec1a50066 0x174099890f0bce 0x17604b8033093e 0x6960e5893713d1) (w 0x165c53e80730b81 0x7c440440738066 0xe360a7823a86e3 0xe41f1809f1d72))) (q (q (w 0xfe649a823a8783 0x10240598093012a 0x172c039826d0782 0x2d542e0848d0b8e) (w 0x48404b80330b2e 0x6a402e83a3074e 0x220a02ec0330b92 0x18046c040738c02)) (q (w 0xb6c36788ca812b 0x25e02e832905ba 0xea20d4c5c90065 0x171c01943298756) (w 0xf060d7830c874f 0xea4201c3a30241 0x25c6fb805d08a2 0x2bc41a443298652)))) (q (q (q (w 0xe401983a50a5a 0x2cc2229c1a900ba 0x388a24bcecf0756 0xb9c6428943005e) (w 0xef4280c437180e 0x37dc43784968ae7 0x6a404b80390066 0x15ca24bc6010652)) (q (w 0x1741948989066a 0x301a2b9c0390066 0x26a42b989130cba 0x114c2a885cb0b76) (w 0x6a41bb807b0692 0x25c5dc80391546 0x17450e83690066 0x8ea1a4c329092e))) (q (q (w 0x215416383bd0a02 0xcc2e38349108a 0xca419a81a90072 0x180c62a805d0c06) (w 0x100e1d584028693 0x25c02e84510692 0x18043c34349892e 0xef44a1845381de)) (q (w 0x12e025803d011a 0x12c24bc5c70215 0x1441d5839105ce 0x11441a88df70202) (w 0x10dc01c803305be 0xca419a81a900ba 0x17401c84548097 0x552280c04b012e))))) (q (q (q (q (w 0x6440f0893706c6 0x171c25385cb0262 0xd8e301880882ab 0x55400a81ab0781) (w 0x33fc27d811b0be6 0x319426884db0b6a 0xda42e384a70716 0x17450e86cb068e)) (q (w 0xcc28083490652 0xe2e301878282ab 0xf061de80ef1285 0xe2a27dc60310a9) (w 0x232c17384fb0782 0x1b2c163836302aa 0x6a402e8437143a 0x12c1a48329066a))) (q (q (w 0x172c01e85c70a02 0xdd201cc0390066 0x4d409781331202 0x25c20140398072) (w 0x240409041558096 0xe40198bb9091e 0x25c194804b02aa 0x180c3b2403980ba)) (q (w 0x17630188448097 0x1a8204bc6af19ed 0x2cdc29e85191462 0x1ca090c4a305de) (w 0x28740734155943a 0xefc08541a98072 0x180450e887a8217 0x1da406187f48653)))) (q (q (q (w 0x172c04643498c02 0x1aa420e837588a6 0x5540d4833b0d3a 0x25241d3810b077a) (w 0xb8c2e48101088e 0x556228803305be 0xd24173838d09b5 0x14f45f28be70652)) (q (w 0xe9c08584a702aa 0x6a44a485c90202 0xb8c16f844708a2 0x346a0aac4370066) (w 0x53c72785f3045a 0x26b447682bc8353 0x18043c387f5053a 0xf061738382877f))) (q (q (w 0x72c0468a33077d 0x2540d4849d0aaa 0x15440bb823b03ae 0x127401985cb0aaa) (w 0x285c1988b928353 0x114c0d443bf85ca 0xe41df848f0a5a 0x23424e890102aa)) (q (w 0xcc2e481010b96 0xca409089488353 0x6a438982d90896 0x240403984a70202) (w 0x127421b80330b92 0xe4073810b02aa 0x4bc099809482ab 0x18043fa4095826a))))))) (q (q (q (q (q (q (w 0xca650e81548353 0x1d843f6825d0579 0xefc46b8016877f 0x1ac4355866f0d3e) (w 0xcec1118e95083a 0x214443a880512be 0xa5c01c882f1bd2 0x393c4d687ee877f)) (q (w 0x1a9407781390c32 0x14f440387810d76 0xbbc14b8121077a 0x2e412887e68807) (w 0x1a8c15e83fd04ba 0x131436286c30cde 0x100c429875b0946 0x100e111829705de))) (q (q (w 0x2e42638951002d 0x88c72782510272 0x9740f886168a03 0x128c28087e30186) (w 0x20c43ab87fb077a 0x100e01c84031052 0x375c58181211cb9 0x17cc38f83bf0806)) (q (w 0x13740bb85b50b76 0x14b42aa85510396 0x129c1948495091e 0x172c2e48901007a) (w 0xcc0858155089a 0x48624e84370072 0x4820aac60110f5 0x16ec4784121874e)))) (q (q (q (w 0xca643b87f11856 0xefe2e580ef06c5 0x100e09080330716 0x107224ac60310ed) (w 0x106c34e86a90806 0xe9c16383bd086e 0x37dc226805d0676 0x1945bc44038242)) (q (w 0xca2280c6e50e02 0x2e406185010c06 0xe9c16384a70806 0x12c226805d086e) (w 0x8ec19d81211bee 0xca42e484fa8653 0x20ca194c0330242 0x21fa201c0390c06))) (q (q (w 0x48420183290c06 0xca601b842e8243 0xf42217c8f10475 0xbbc1de837b0df2) (w 0x14f619d887e8a03 0x1fc22b9c4fb0c06 0x10740a786b11bbe 0x129c14e83bd09b6)) (q (w 0x172c2e38363058e 0x15cc11d86030066 0xbbc24a82e709f6 0x172c1b145738716) (w 0xe2c1df85728b43 0x21fa1dfc4fb0066 0x171c16345739972 0x13ec01983bd0b77))))) (q (q (q (q (w 0x3b423f86728b8b 0x10ec19b841d07a2 0xe1c05e80c1087e 0x1aa434f85c5080a) (w 0xe2c2b986890d16 0x219440f87b3077e 0x48424f83950c06 0x10721dfc04b09f6)) (q (w 0x172c1b180ef0a7a 0x15cc1c586890d52 0x48424f83950066 0x10c41d9860309f6) (w 0x48430183bf108a 0xb1c6e985a086c7 0x1fc42e3865704ba 0x2e42b980d10d22))) (q (q (w 0x127c1ca803306c6 0x211402584fb0242 0x2d3a1b1c603077e 0x2bac1b182e70b8e) (w 0xe401983bf108a 0x1724090849f0c06 0x25345a943638066 0xb9c177849509f2)) (q (w 0x219c4878df70242 0x17401983630c06 0xcde0608336877f 0xf44202843b0112) (w 0xc0c5f3804b0ad2 0x25342de82c70aee 0x11e443287b30242 0x180c433890f062e)))) (q (q (q (w 0xcc1b1848b09f6 0xcda29ecdf700ba 0xf1c202843b01d2 0x1ecc1818be70a02) (w 0x243c18b847910ca 0x122c27d860310ce 0x17401983630716 0x13e424a804b0b76)) (q (w 0x1aa44cc869f0a7a 0xefc2b986890d16 0x122c27d890f1bee 0x180c019886706c6) (w 0x1374452887e862f 0x122c27d84790c06 0x1254163803306c6 0x122c16383030f4e))) (q (q (w 0x4846fb805d074e 0x1fc2181c03306c6 0xcec5f680c3085e 0xc0c27c887f094e) (w 0x11e46fb83a7058e 0x12c02e848b09f6 0x219c0198363121e 0x9401d404b8c06)) (q (w 0x170c19984d902f2 0xb9c177849509f2 0x48418b83950096 0xcc1b1890f1bee) (w 0x9602e860310ce 0x123424580390651 0xd8c6fb8025121e 0xcc090860310ce)))))) (q (q (q (q (q (w 0xee2f78168804b 0x2b54025cd1f0b79 0x165c2f38cf280bb 0xe40198df300ba) (w 0x3a1467b41698242 0x195447e86af1972 0x1cc5198dd30ca6 0x3440b481a9011a)) (q (w 0x10b421882e70172 0x48401985cb007a 0x5e61de83b3004a 0xea163c3750065) (w 0x25145278cf30b6e 0x165c2cc81211be6 0xcc4a28cc30066 0x2624019403b8242))) (q (q (w 0xef40bc82c702d2 0xca0b4c3b3004a 0x940b4807b092e 0xcc2e4810082d3) (w 0x131435f8dfc82f3 0x6ac25182c78c9e 0x20ec42982ef1cba 0x8ac2f984dd0a9e)) (q (w 0x16f453e805d10a2 0x1c8c20483951542 0x37cc679849f0b2e 0x13f43d3422b928a) (w 0x37cc2e4822b121e 0x1ec01981210072 0x941d9816902f2 0x5e667d83da82d3)))) (q (q (q (w 0x12ec27e854b16d9 0x8ac2f48cf28457 0xcc09080250976 0x484012822b0252) (w 0x12f4679422b8066 0x1542181c1290b7a 0x179c1814317949e 0x16f40198121004a)) (q (w 0x16dc4a243038242 0x2cc1f184088653 0xbbc163405b80b6 0x1f1464140b38946) (w 0x2144077864f0676 0x2ce059877f100a 0x1a7c20e83370809 0x1a24345843f0d52))) (q (q (w 0xbbc3278dfd0fa2 0x21d43b1880701de 0x21843d7878110a6 0x20c384803d0166) (w 0xec15981db00b6 0xf942e585c90452 0x33cc2f983950a9e 0xe42e0890f093e)) (q (w 0x13f425c84dd0ab6 0x8ac181832909e6 0x484012816900f6 0x22944a4403b8066) (w 0x15440aa8b4f09ba 0x243c24d89d916ae 0x5a423c848d0bd6 0x4040398121012a))))) (q (q (q (q (w 0x171c085803b0b92 0x90204ac0250066 0x2ce0d48a330692 0x4e40598d870475) (w 0x2524177815509b6 0x1ac432b85c7094e 0x127c1ca8cb905ce 0x107435688fd012a)) (q (w 0x172c04684530676 0x48401285c90202 0xec019807302d2 0x6a45198dd28167) (w 0x2cc21980b901a2 0x127c1ca8cb905ce 0x1ab432b88fd012a 0x114c19d841d0d62))) (q (q (w 0x23403981010216 0xec2e585c90b8e 0x94090803302d2 0x13fc4a68424804b) (w 0x105c11489448077 0x442039c599093e 0x3403c8a450142 0x28f203cc0c70022)) (q (w 0xa0c5bf81d103d6 0x19bc30c8999057a 0x4e426386c50d7a 0xf41de80790386) (w 0x2f1c178805b0e12 0x1fec0ca81db04ae 0x20a42e58dd7128a 0x172426e84ff0a9e)))) (q (q (q (w 0x1e6c41585d50252 0xebc039855b0c02 0x105c14b873307ca 0x165c41884a3093e) (w 0x20b46798723105e 0x39c03d81210066 0xc9401284030072 0xe40738033105a)) (q (w 0x1f22012c0250806 0x375c29788ef03ae 0xce56a85990076 0x3c2968b910f51) (w 0x2bd46ca80150026 0x166401989b70e52 0x2b54391803b097a 0xe606e8b708067))) (q (q (w 0x16e2a885e50b79 0x2404297854d1a85 0x301a039c05b09fe 0x11744ff84c505ce) (w 0x2bdc25184dd004a 0x3c3598aff0b8e 0x240427f8013002a 0x1e612b8038801f)) (q (w 0x16c27f800f1bd1 0x3e03985550c42 0x231c0ac80490475 0x172413684ff03be) (w 0x3c2cc85c10452 0x8ea007c5cb00b6 0xef4202404997fe 0x3e019800e80b7))))))))) (q (q (q (q (q (q (q (q (w 0x3a039c7c30581 0x344218400f8756 0x1ee1d983bd104e 0x172c3fd80dd02a5) (w 0x2362e082570eee 0x20a4251807b0999 0x163441a85c91062 0x20bc012808d0aee)) (q (w 0x209a03dc033001e 0x38fc2bb83b300ba 0x117413a85670ad6 0x20a441a81f10946) (w 0x17242e387fb1062 0x1ec3f1882f0b96 0xce0128033001e 0x134202ec26b0ead))) (q (q (w 0x1b7203dcad1064e 0x2372046c54901ba 0x256231803912f2 0x177a059c6a30809) (w 0xc541bf40e78ede 0x42e624845e8203 0x2c22090ca3b08c5 0x14242e141538452)) (q (w 0x272c23141558b7a 0x146c2fd80e682d3 0x51c73e8c0a81cf 0xaa404481fa8353) (w 0x195c160823d0482 0x11140e981cf0cde 0x19243f240898072 0x77e26e8e2883b7)))) (q (q (q (w 0xe20fdc1511199 0x76e01281db0b46 0x71c2ab838909a9 0x182c70d84f7028e) (w 0x123427a8cb08457 0x59457742b3921e 0xa5407c8e14857b 0x54c1108c910372)) (q (w 0xe240e242c78262 0x386c1158a8b030e 0x8ae42484f309a2 0x16fc56a8b93058e) (w 0x13cc26984d10062 0x8ac4e342c79092 0x21242dc822d1732 0x2efc5f1838e8457))) (q (q (w 0xffc09889b71922 0x8ac6438b9315f6 0x184c41f8087058e 0x211442484f309a6) (w 0x2a143bc422b83b6 0x24b42d787050cde 0xb1e42585f90b4a 0x155c268838900f5)) (q (w 0x21140e282c709ba 0x1c1c3bc42c783b6 0x174441d82c70396 0x32ca163c84b010e) (w 0x19a445185af09ba 0x72c0dc892d058a 0xc0e2fc85a5010e 0x169449680dd1181))))) (q (q (q (q (w 0xc0c18acc9109ba 0x17e46c282c7030e 0x211404388470456 0x8ae309884b03b6) (w 0xa4112812b1921 0x21c0c38314858f 0x212c2fc81db108a 0xb1e0ed8845058e)) (q (w 0x1f9416381cb0a19 0x3862163c22b0c26 0x159c3668237846e 0x22e413a825b1436) (w 0x118c22e80390ada 0x1e7c41e88430946 0x1182181c1cb1082 0x34b401443158d1e))) (q (q (w 0x23ca192c1db108a 0x71c091860d067e 0x4e409e852303e6 0x131c28985670042) (w 0x272c13a84c50422 0x117426e860b1172 0x34b4251858508c6 0x5f40c388431922)) (q (w 0x20f40128303064a 0x211c3f288130f3e 0x212c0ed8845010e 0x212411588410c26) (w 0xeac41342c7858e 0x1554308867d05d6 0x4f428c85230a42 0x272c26284c70a26)))) (q (q (q (w 0x128c23184dd1172 0x5f40c388431922 0x1e7c41e8087064a 0x76c42287e51026) (w 0x942bf85811082 0x76e42585791092 0x17642888da90a25 0xe42b689cb04b6)) (q (w 0x72c42184a308c6 0xb1c2c0802503b6 0x184c425822b1082 0x21c13c87e5107a) (w 0x321a0edc4a7108e 0x1f2a115cd7315f6 0xcec09041db83b6 0x21c2e781da8243))) (q (q (w 0x76e19d841c810f 0x1f9c3f187ef077a 0xc0e3b785e2858f 0x2a32192c3150db5) (w 0x19f2194c6650df6 0x15b2199c399072e 0x942b6433783aa 0x11821b1c29d0693)) (q (w 0xe2e17783758cbe 0xc0a1cbc1d5015d 0x15e42744303853e 0x7340e881ee874f) (w 0xe1a0f7c2c30582 0x179c5bd43b5876a 0xefe16d8a1f0b7a 0xf1e55e844d06a5)))))) (q (q (q (q (q (w 0x9440f18227161d 0x9d433782c104ae 0x173c14b845d088a 0xffe2e5814f004a) (w 0x61c14a82451d69 0x442201c3ff029a 0x100c6cc8295037e 0x2a41ff814510ce)) (q (w 0x6bc71e43ff829a 0x100e11481c3193a 0x9541028cdf0cfd 0x19fa204c93d07fe) (w 0x24f4102828d197e 0xffe1ff840904aa 0x31c0668c8b0cfd 0x38f40b9840987fe))) (q (q (w 0x10be0f08d20884b 0x19fa229cd7507fd 0x10bc2298027018e 0x109409683ff0492) (w 0x100c0878294884b 0x91c12488671d56 0x10940c3813107fe 0x92c0548294821f)) (q (w 0x1ac1ff861b0392 0x186c0878dc10cfe 0x6bc0f040a987fe 0xa2412781450812) (w 0x2f72054c10f0152 0x2a605483ff0316 0x43e44284810f01 0x20320b4c1690a2d)))) (q (q (q (w 0xabc2b643ff84be 0x280c2a78eac8807 0x1ac0688c311322 0x10960be84a48813) (w 0x10be095852f12e1 0xd42143c1f1050d 0x144440e44538b92 0x162224ac2cb059e)) (q (w 0xa7c18185df07e2 0x90224bc0dd0e16 0x22644bb449b84ba 0xb6c1988db489ab) (w 0x7f41038dcf0a06 0x13ee0eb86e089eb 0x13fe0fe8ed30386 0x17045038d131b75))) (q (q (w 0x1b8427a8311089a 0x25cc27f81fd040e 0xc46125818b048e 0x209a27ac28f0391) (w 0x20d4418882f15ae 0xfd42e045019052 0x16a284cd9d07be 0x2a43eb405b85de)) (q (w 0x15ce0668e968a7b 0xfb648b83ed16a9 0x6da2bfc18b09fd 0x299442945318a62) (w 0x1f322c6c8570b0b 0x1f2c3ea87d30926 0x10dc1728d1d0fb2 0x3e405c81e308a2))))) (q (q (q (q (w 0x15fc27e82050a12 0x373c2b980d10496 0x91c0fe822b12e6 0x2eac6dd422b840e) (w 0x15fc012822b0b82 0x15cc125824712e6 0x1b44b3422b8b96 0x92c2b9823b00db)) (q (w 0x15fe4f88e288a13 0x2144417873d17ca 0x128c39f45a190f2 0x25e445c8e29098a) (w 0x168e2fb82ef0d42 0x168c41484931061 0x1d0c2bf80168927 0x1684249883510ae))) (q (q (w 0x15a41de858c8927 0x16362e58dce8aff 0x1b742e086e917bd 0x257c2d08e29086e) (w 0x21dc43c882f0e7a 0x5dc2e583108b43 0x15cc125818b0382 0x1cac71487c88623)) (q (w 0x43437789790622 0x163426e85770afe 0x78c0fe82470a12 0x10dc24945a3840e) (w 0x13742d085a30b82 0x8ac28481fd0b1a 0x78c10380b9048e 0x1b6a249c22b0a7a)))) (q (q (q (w 0x1d0c6cf8e290d0e 0x220441a8857110e 0x163426e85a10926 0x2e4123822b0a12) (w 0x326c0f1820703fa 0x34428484a70016 0x124e103824b0ae6 0xdfc03283110f95)) (q (w 0x38a41ce86dd1282 0x209c41d87350676 0x13742498843108a 0x7f410385090b1a) (w 0x1744068822b048e 0x91e2288d048457 0x36609980d90e51 0x1d02188c39d0701))) (q (q (w 0xf8411d44938642 0x9b42c88d7287c3 0x16441b984d68a13 0x26aa1b9c26d0402) (w 0x53c64d800b18ca 0x15ce2e8898089af 0x170a2c6c28b0389 0x2c02645a1943a)) (q (w 0x168e2148c84809b 0xe422ddce451911 0x94a2e2c39306ca 0x32c21a45d98456) (w 0x8ea2f3c30507b2 0x176412745e98316 0x5260a4826f0bb3 0x3e1bb8b8f001d))))))) (q (q (q (q (q (q (w 0x3af22f7c4bb1cd5 0xb7471c461381f2 0x55e00681568c2f 0x1db230dc5fd1735) (w 0x1144094461f8312 0x18c62fc88928253 0x19c20b6c5cb02d9 0x354426a46018c02)) (q (w 0x19264808a1489ab 0x399a326cdf31729 0x27c02346538916 0x61608a8184808f) (w 0x357a15ec4b10579 0x17ec2fa465d80ee 0x17ee3018b4c8beb 0x1c72301c6030dcd))) (q (q (w 0xb34728465f859a 0x19a601282c28cc3 0x169a2d1c02f0b45 0x17e41d345a78bfe) (w 0xc0e2fe8302874f 0x36ba2fec26d1c91 0x36f450b41f583ea 0x11ec33a466b8266)) (q (w 0x3a2c41d447b88fe 0x2142080c1010702 0x20ec39b88551d1e 0x1a2618a8e8e8ce3) (w 0x42c4cc857f12bd 0x3441e584308217 0x1a2e12e80728aff 0x1a363a9826b1019)))) (q (q (q (w 0x252348cd1910b5 0xffc3ef469383aa 0x1fc412f888887ff 0x1a8612f861a8d37) (w 0x25843b982af101d 0x1dac194888a8d57 0x13ee0ec84fa8d77 0x72235ec2ef070d)) (q (w 0xeac5da411f823e 0x1924225849e8d7f 0x1b0e2e889aa8d83 0x20ca362cda5111d) (w 0x7642f646c99cbe 0x10c0cb81848bdb 0x3a8a0c2c2830502 0x282450746df84ae))) (q (q (w 0x154217dc2fb136e 0x16e42ba46e18f16 0x37c45de82091d62 0x8241ec85e70952) (w 0x1c2c59643d9977a 0x16e615780dd083e 0x179e197854f0a05 0x1b96279817703c1)) (q (w 0x1b9e3c183631011 0x9423189790a92 0x135a374c15509ba 0x4ac2f385b71ba2) (w 0x135c03c85c289af 0x72c01281dd0dd2 0xe5425385cb0256 0x171c2f982df0b3e))))) (q (q (q (q (w 0x6cc24f83a30262 0x2ec468543a3835e 0xcbe099812b065e 0x135e33780250521) (w 0x72c2dbc025088a 0xe8c19781290dd3 0x6bc0d9849f0be6 0x1fbc32c88828dd7)) (q (w 0x167c13885a08cb3 0x4cc09581310dd6 0x127c1d1832f0b8e 0x1bae0d781b30be6) (w 0x4c42cf80790b41 0xe203cc0250266 0x34f4441459f804a 0x138c27087bb1046))) (q (q (w 0x15242a384b109be 0x184428e8e048ddf 0x206c3d5887510f6 0x151c37784b102ce) (w 0x15b410c86e70a92 0x4a423189790b3e 0x774478807907ca 0xe8c19786eb004a)) (q (w 0x17cc2e581950396 0x127c1ca85c7094e 0x1e631081af0366 0x123c24681331a05) (w 0x238c72d412980f2 0x11e4012836d0b96 0x6ce03c848b091e 0x940e58c730e79)))) (q (q (q (w 0xf44356897910ee 0x13740d9833b1b8e 0x243c19584fd0bce 0x1e409584790252) (w 0x201a0d9c3bd0266 0xdb20eec0ef0b96 0x1e040ee832f804a 0x6ce03c84790366)) (q (w 0x22e426282ef1db5 0x123c26e802508c6 0x4ac487832b0bce 0x4a442884a30266) (w 0x1e424581b310a6 0x3bc2e5880a8367 0x1b6a0eec6ad0762 0xcec0ee88fd1b3e))) (q (q (w 0x215c443847906ee 0x77603c87850916 0x123c0ee88e31069 0x21e444080790916) (w 0x13f42f381b30b8e 0x4ac094890f0656 0x2622094c13300f2 0x243c1958129169e)) (q (w 0x122c2e3848d0266 0x4a603c87a700f2 0x38468841b39446 0xcac222866f0522) (w 0x2d3c56f8b511766 0x122c09581cb0b96 0x94099890f0366 0x4c403c848d0252)))))) (q (q (q (q (q (w 0xcec1bf40798b8e 0xbbc2518ac681c3 0x7763be890e8367 0x1dda1b6c5c710d5) (w 0xd5416b43a3853a 0x12c612e875a85af 0x1d6a27ec1b30cf1 0x9441d88591da2)) (q (w 0x1ab64e585108bcf 0x21da373c39d134d 0x221c42a887f15ae 0x6cc42846eb908a) (w 0x1be642c88531076 0x24341c8805100fd 0x1a042624051918e 0x21410a8b108d03))) (q (q (w 0x41416082c30336 0x216313866f020e 0x416077829d0b25 0x4e444682ef0959) (w 0x1b7c12687b11092 0x41e063802504ae 0x2fe20cdc26b0e91 0xd7c2884215830e)) (q (w 0x57c263424d86ae 0xdbc545415f82ce 0x128c402435791de 0x33743f7435f900e) (w 0x1b7e03b8e268c4f 0x902380ca95153d 0xbcc339470d9466 0xf0c1dc8d890086)))) (q (q (q (w 0x33dc1c1824d0632 0xcec07087b90946 0x1abc23189cb11fa 0x33401a467388c2) (w 0x9ac2d3471381fa 0x21f4157877e8e2b 0x21a46c7883c8e33 0x1c7625a84af109a)) (q (w 0x228442d841f0ef5 0x42e085845e8e3f 0x260401784f504a9 0x2c11d8075029a) (w 0x2c4d584f58e26 0x1c4e11d8075029a 0xd8a395c00d1a65 0x9c4cf473583aa))) (q (q (w 0x1d064db8ecc804f 0x7923b6c00b1c21 0x284a0f2c00b00de 0x79411d476f825a) (w 0x134c0bd8d6483cb 0x15e42fa878082f7 0x1a4c39345f58f0e 0x11e424f83950bfe)) (q (w 0x66c21084370bea 0x18c43a445f58f0e 0x3bc45046938336 0x1d9c3a987738676) (w 0xe5455e47798eb6 0x1e7e0ea873e8f17 0x1e9e6cd8d9518e1 0x4923d4c91b006d))))) (q (q (q (q (w 0xdc3d489b71132 0x2060408ab2824b 0x1f0e25b88e71ce9 0x340178ccd170d) (w 0x1f162538eeb1936 0xac01788191711 0xae0a787dd1936 0x276a3e4c4810e91)) (q (w 0x1a1c63947cb872a 0x6ac44f82248d0f 0x4646c487ae8357 0x1bdc24b4225822a) (w 0x12945db855f092f 0x272c28d82a30a26 0x39c22286190a4a 0x2edc24b47af853e))) (q (q (w 0x157c3218544892f 0xa8c28984a50f5e 0x186429289cb12f2 0xa7c07383f1088a) (w 0xa8e28d830306ba 0xd7415183211639 0x1ad4299854504b6 0x1114337852512f2)) (q (w 0xc0c14f80e707e2 0x5c401e42a38a36 0x15741bd8387106e 0x156c351868f0a1e) (w 0xe0400d83fc8643 0x23c1a183c50c1a 0xc842b58a8908b6 0xc7419184e110f6)))) (q (q (q (w 0x21b441187bb0cfa 0x272c23086a30d1e 0x18c22f89990a4a 0xa7c07383f10a76) (w 0x20340c0851b0606 0x13ba00dc6990d0a 0x6c16a83610946 0xc0c29289cb0a82)) (q (w 0x18c28d8497176e 0x73c091880d0a76 0x6e43681d30f76 0x12ac1998937106d) (w 0x7c44d684a70036 0x125c11d817d0ab6 0xa8c0e587af176e 0x186443688230f76))) (q (q (w 0xfc429d8063088a 0x146c181829f01ce 0x186a00dc80d1106 0x1114337801b04b2) (w 0x6e406853b00c6 0x32ac25682ef0079 0x41c3d880a5111a 0x1a5c063807304ae)) (q (w 0x53c0a6806b10f6 0x940e181c50272 0x20dc406827d1106 0x1f6c0be81cb126e) (w 0x4e4519823c80c7 0x195c3fa81cb0386 0x72c2b6408f888a 0x15b4031808e820f)))))))) (q (q (q (q (q (q (w 0x9fc3ed817d004a 0x1a5a031c80d04fa 0x1b14048408f80de 0x222048c8570c66) (w 0x1fcc09c825f0c36 0x35e43ec88f109a6 0x21a43db84ab09ba 0x1114337888d094e)) (q (w 0x84c2858e188113 0x202c43c85df0272 0x37ec67385891aaa 0x18443ec86cd0dee) (w 0x9743f98743039a 0x95c133826b04c6 0x1e1424182af150a 0x19bc0e588690f6e))) (q (q (w 0x118c45c84450c32 0x18cc447845f1262 0x82c2aa42138ece 0x9ac28c8577111a) (w 0x24c42f185e104ae 0x18cc22f821300e6 0x1e1415787670396 0x1d0c0ea8887111e)) (q (w 0x84e0a88cde8417 0x9f6038806b0cf5 0x1f6213fc1b91921 0x100c3c242a39916) (w 0x72c2e5888f05ab 0x172c31942a38546 0x1a2c3f942a38546 0x172c31980c70ece)))) (q (q (q (w 0x26c6108295052e 0x1152190c2a30cf6 0x38c42d1842909e6 0xd445df82df06ce) (w 0xcce69583ab071e 0xe3c3a18395134d 0x221c28d8515066a 0x220443589810666)) (q (w 0x223c190817d0546 0x272c06e86dd0ba2 0xcce2e5863308c6 0x191c35c82eb026d) (w 0x19c03486050c1a 0x38465c874307ca 0x20843db8395149e 0xb52033c86b10d2))) (q (q (w 0x221c03385550396 0x48428c851b0a42 0x220419988351b12 0x5f4151867b0106) (w 0x174442b888f0642 0x118c4e584610d1e 0x19e08685cb0c66 0x1f6412e8e2b0071)) (q (w 0x34343b387f3004a 0x19c011802f0fb2 0x44407280908047 0x19e42b80e100ca) (w 0x97c041cce70fe5 0x2bc03981cb04ae 0x223c14f86330fb2 0x82c16140919016))))) (q (q (q (q (w 0x2204222866f0c66 0x1e1415282a38c66 0x259216ac88f1016 0xc86012859304f2) (w 0x306a199c12b1d3d 0x940e5827912ca 0xd766bc85488687 0x24ba1b0c1d50e85)) (q (w 0x15c4c043678442 0x13cc31543878726 0x100e0a78b2e8727 0x2a2c279838909a1) (w 0x1156286888c8713 0x321a22dc26b0ecd 0x95c22d888d089a 0x72c42380250072))) (q (q (w 0x72c057880a8907 0xe643ac4497911e 0x1b7415482ad08b6 0x15b401c85330a36) (w 0x12fc3db888101ba 0x223c44381cb106a 0x13621ccc4830c66 0x39c40de844d1642)) (q (w 0x8c1cc83051192 0x211c3ec886b092e 0x4a437243998906 0x129c4c88171089a) (w 0x2d44372850688b7 0x2c8224bc5c900f2 0x115224bc497089a 0x1dbc57b4455889a)))) (q (q (q (w 0x23c43f9845500f2 0xd0c0be81a9092e 0x202c42b878501de 0xe642e584a70b92) (w 0x211c3ec81cb0906 0xe6601284628687 0x120e65c845591fa 0x367c65c4497924a)) (q (w 0x22342ff846311fa 0xc044878497089a 0x2644268883505ce 0x172442b84a710d6) (w 0x13664408887108e 0x2d3a277c44d19f9 0x125c173842d1676 0x243c42b8881106a))) (q (q (w 0x13bc43585c916a2 0x1f641a185cb0666 0x383224bc84709b2 0x125c182807f1c5a) (w 0x172c26c833309de 0x1f642538ce3108e 0x3bc3c2407f8686 0x712190c17d0642)) (q (w 0x10b404f832104fa 0x215c2e5880b0866 0xd0c3ec88470b92 0x9f4173848284fb) (w 0x278c24f8835072a 0xacc2e488571102 0x9f603f886b0686 0x9f450b849d129d)))))) (q (q (q (w 0xd0c423886b00fe 0x95c130808280ff 0x23a444684dd0c1e 0x10dc50b844d0ece) (w 0x1fc319834310d6 0xe02041c7d9108e 0x6b417388fd0c9e 0x129c37f84d108c6)) (q (w 0x20d403f86330686 0x33cc16f89e30a96 0x21ac041849f072a 0x174c011806684c3) (w 0x18cc23188fd1102 0x19c2e8809080cf 0xe5413088ef111a 0x20c4f1849f106a))) (q (q (w 0xb52033c07f0686 0xb941fb84310046 0x194c05a84d516a2 0xd0c423886b00ce) (w 0x1ee441a406780fe 0x10c473888810766 0x18cc42382d50046 0x20e03f86c510ae)) (q (w 0x1fc04185d105a9 0x5c46cf80888107 0x18cc44784a71102 0x1134033888700fe) (w 0x33c8470106 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,14499438098204019736582),(7,76473745654666871608828108),(9,1026919682631073931),(10,1026919682631073939),(11,846824135369716858559388114966),(13,9150422798818159239223),(17,133053457555570),(18,129),(19,114363102060679),(20,8486322025807343861928),(21,73148535500378296238399663),(25,1139547611097399374),(26,113809789468807),(27,1094496220117393614),(28,8590393392),(29,9335174030110903435433),(30,14362820694),(34,30225912763214154443350056),(35,8117553794013985955987),(36,1035927981263011974),(37,75264635318065312367788238),(38,1035945575932190859),(40,8523368657784785199302),(44,8892267494516890919078),(45,103367400792108542871592982),(46,113257818472505),(47,101167351873674),(49,1116994970222682139),(51,133056410042454),(54,932347938948300939),(57,8590426168),(60,1139529467410391213),(61,8560329705974331482318),(64,8486475169637500330190),(66,589390329467440288004186489017489974075418),(67,14362787926),(70,576522881690370096),(71,74961038556363733322481784),(74,4722911480552937357360),(75,15827788350986566361114),(78,932343540901691539),(84,1080966727188471920),(85,8412526041763293757582),(87,8389091376),(88,7453281838030795161739),(89,1932092074401251350),(90,132505983885488),(93,9187577558973267247304),(108,1121529914053157037),(110,3383424),(111,109412398870107956041179215),(112,12322906976431257542670),(113,13577348635934461648913),(115,563013732679901244),(127,16175112241),(128,100953792421997814362005518),(130,576510784042254365),(131,11879317564),(133,599232500292108834897782300722),(135,138545579401307),(141,91819019944070),(142,94018043199622),(143,7637758287067730985106),(144,4722852930459380867114),(145,14905419600110310195234),(146,73451135912689123448275159),(147,95117554827398),(148,1139547609419358381),(155,194621209362531),(160,1324087979945549830),(161,1324114368224616454),(164,1121499123834757255),(165,8389107736),(169,136904768463029),(170,1121523865061081256),(171,8486488680436113793171),(172,1035927981128999046),(175,1612345298024603689),(180,576519582752784426),(181,927808049665204302),(182,1121528813870080169),(184,74962330121229603585056975),(186,1139525068826968235),(188,599232500292505204447992463560),(189,9150666051479267647654),(193,1342104577746755594),(194,6368939089060312379133258705018920),(198,102266259734699),(199,95669055742090),(200,102266125508746),(201,9187523502576551821372),(205,8120639516),(210,131955288260657),(211,69519876230419213707763783),(212,1040455770481967273),(213,616566985941785177053134708909),(216,8486466158038588162219),(217,886401642377635721902182555727),(218,76171477306276164662591656),(237,12765628834200420999194),(238,139103053611036),(239,1657452763560927249),(242,1035941726299537547),(247,960738189273935737059862134801),(250,113648177709826064551591992),(251,11289668611578937106450),(252,9150521906047507890285),(253,1040445325121503367),(255,968375087236817043),(261,1135040154655612977),(262,56826413423925238221193362),(263,74055635513298410416554126),(265,127005338452103),(266,1085470326278955150),(271,126034796609696959604080660),(274,199017712181283),(275,623997044361407791257462661287),(277,1121499123834839191),(283,59822521210098784730594229708680224808),(285,174),(291,139104932765880),(294,1630361895557537869),(313,16644513974),(314,3449203),(319,76171219011296498371879079),(323,4722884429266077171738),(328,1441288232415264816),(337,138554706378812),(344,2515266397298923014271456770277404),(346,16912982202),(347,626467483757195876923728322764),(350,277330306866150144393750085666),(355,856720401243530424248489656346),(363,14795212040019890470978),(376,1049465169229775018),(379,12027664488512367419398),(380,2069053393575331976329668780900358),(381,72846193315469501341966475),(382,138552290164797),(383,9150666051479267909830),(385,68726725247035),(387,534855082268526168386226962446),(388,8523377660583778271367),(389,1040455773166362759),(390,13892976810),(391,75264155630656302175609001),(392,12322933991431280402446),(394,2744448),(395,1085497268139491540),(399,8486488679886492393677),(402,38689574294820702671994959),(404,15201202598604197003289),(406,1135044011537080521),(407,517964540790104090),(409,1049440979571302569),(411,70376327970833),(412,1139547609419407541),(414,136903627784342),(420,491568),(422,1139545411805708496),(425,69521647338553068435914952),(427,1121528813870227632),(429,13429788193594314154028),(430,7464540825551798430111341952499760),(431,1035930176594927674),(432,133048558297137),(433,3959816221),(435,8523229028602338467990),(438,16980418674),(440,8855274888140710928435),(441,9187573047676252905653),(442,576509136654090262),(444,8929061902373466005673),(445,1504246261309063238),(446,9298276038911934242894),(447,1504246261309063182),(448,1504246261309030414),(449,1504245711217672206),(450,64986515114354248252702858),(451,981898531509198990),(452,75264524642109966758838415),(453,4722830402015615115286),(454,15503646887),(457,9298280541963484004523),(459,68727060520977),(460,424),(463,16711983286),(465,113254932652091),(467,563016481593196636),(468,13960339658),(472,1558296054712582170),(474,465522895143708307142464802077541291606022),(479,1121523865396904137),(480,1504311682250915854),(482,12470404365078758055954),(483,75264118800223499019993288),(488,1558296054712647754),(490,4612231017210392805405),(492,1094492920844050579),(494,995415378779332754),(496,11409866801),(502,76473745650164372365517007),(503,75264524642109967363121334),(505,188022327369750),(508,13892796566),(509,7859263338288086687922),(510,1540279456911376406),(511,1116994974383554617),(513,8523238035801190350995),(514,1540278906820018198),(516,596756922740532746384017907851),(518,626472622171585122908977684688),(521,4103511361042210280158765329497078970909524002),(523,626472924513770026206316077244),(525,1540279456911474710),(526,1558295504352788506),(527,8389001245),(528,563016481593032760),(529,576491542320398358),(530,94016633266226),(531,576527280542253112),(535,9335169526511208628397),(540,122408203798455938494070850),(542,114363102478407),(545,4612231017761558331496),(546,3539072),(551,9187568539678377894089),(553,139101912785034),(554,335),(556,3288653839),(557,76473487395747889315176625),(558,3440768),(559,3408000),(560,3506304),(561,3473536),(562,7708172398800220013494626989596701),(563,1657386792393703503),(565,13577884615422711234614),(567,38690238400125353480118301),(569,12322888955985366491143),(573,122407429003680743806222365),(577,481935193277063238),(579,100953275899619970961244239),(585,297137347494756763937762803746),(586,24294293571),(589,1396146123604959254),(594,68723436568618),(595,1982691),(596,1884387),(597,563012083009781840),(598,4722884455657577693222),(600,119852807692343),(612,76171514204273961841918163),(614,576524531696156754),(619,238060911902768),(626,544999334170386520),(628,576529479565672540),(629,563016481593065532),(630,576493741612089370),(631,1080992018237939880),(632,13282196226605859799080),(634,113812004331655),(637,8892357563211104788655),(638,487322567697236210098364656279447784841295),(639,596756014607177867081553363110),(640,916148777569752264777151397938),(641,1080992019110232232),(642,1117020816129196200),(644,9187573055923462529205),(646,8120623152),(659,63145347830456800377835441619514777626),(660,277331515939561726010775109666),(661,13429788193594314162220),(664,72845344643625127272333452),(665,563012083009585200),(666,138554573168812),(667,131957301805227),(668,138554371711148),(670,131953946189936),(694,8590426160),(697,932353987067363466),(703,1094493471136981175),(706,111833681617250121631350834),(709,13724936103172250435636),(710,851283145722814606),(713,576493741612023834),(714,4722884429816101527578),(718,1135043461982863572),(719,458800),(720,1121523865866567864),(721,126458401448087),(723,544997684231733304),(731,16644489264),(732,8892267462627630481437),(733,68915634731086982579347628),(738,113813212414094),(748,1121499123901980838),(755,13873068555998300373082),(756,12550758539),(758,1121528812326477993),(759,130304208887976),(762,1116961434783064092),(763,846820508149126327687409426454),(765,508963937866678320),(766,76473745650164369345388712),(768,175929980952593),(769,1441278886633414716),(770,14351864145614343323654),(771,8486466158039661658246),(772,14315123789751604543522),(773,963869287847886934),(775,576527279736946744),(776,15089887040847405711394),(777,102814740168732),(778,188030850195478),(779,136905372541104),(780,3547451),(781,175930249535544),(782,1558330689328922698),(783,132502896615563),(784,16174686381),(786,11812552846),(787,1035927977571672118),(788,14499591230488700059682),(790,14794739135668052885538),(791,14499591248083033849922),(792,113643639274792352479641625),(794,3186983),(796,3187015),(797,30225285546889652440727562),(799,19949416044135956002979846),(800,3219763),(802,38689869442725882091987023),(804,9150670557827942711496),(805,14647165200672710262850),(806,9298280542513307295960),(807,11812552719),(808,3449143),(809,1085494519091929307),(811,3547447),(812,11807033199945849847856),(813,3416379),(814,69521278372141446366052486),(815,2028471242300489109506482273075206),(816,2332724718724998253256490438705158),(817,80273610948675),(820,21475328048),(821,8892308042858603348141),(822,129361814882706616266219546),(823,3547457),(824,827016490278295077662042480654),(825,174243681686432774924282416076835116040206),(826,14942313105852063088706),(827,80273610948709),(828,1035908187906162790),(830,15052993570294320398402),(831,1080944184179867760),(832,59485062437019639940397353020015870024),(833,80273610948636),(835,101252260268172000826359825),(836,38689795655747387625971726),(838,136351924568121),(839,3514703),(840,1135026961186938955),(841,13872514559911175839772),(843,1116972981198831736),(845,1117024661197946937),(847,3449175),(848,1441220608355950647),(849,3514711),(851,3383643),(852,3416411),(853,16912957501),(854,1914089222441812042),(855,3514715),(857,80273610948714),(858,1441220604195176496),(859,64685206127272410331078795),(861,124528657516136854943826008),(862,12618036865563303231567),(863,132505044082827),(864,74962293209726507498004688),(865,986384536802803850),(868,8855473096552094556231),(869,1139547611097522381),(871,1695887),(872,3416427),(873,13960339654),(877,100949254004974105169363023),(879,8486484172436829233322),(880,132506722214096),(881,127005874397233),(883,13577380161132188786705),(884,16644489393),(885,916148777938741191646431281202),(886,981898531509231771),(887,61149518160634641779709352876397953068),(892,7261716725888061932480330596040783),(894,1121515066753458342),(895,138554371571884),(896,114363102052491),(897,76171477306276165937881288),(899,4612231017210325631005),(900,972895731307700371),(902,11438098318466759311382),(903,972895730905047175),(905,13893034119),(906,544997684231733273),(907,8855486620552029077654),(908,138553900974141),(909,8929061901823307538601),(910,1666464917665529957),(911,856730677555417249796434821146),(912,16616688715103144019930474951534026758),(913,9335174030110903435477),(916,1121528813870252205),(917,8929061901823173116039),(922,62126366629905),(928,614091105752709612240172081350),(934,80273610948632),(950,932347389729431687),(951,16107610289),(953,856689267750810177992959418397),(956,7018312951735811930464504282062872),(965,136903963369553),(966,80273879416966),(968,819735405792378934),(970,837749804301860922),(972,792729753094414482),(974,927821796849270862),(975,7584170033),(976,1135006073687965820),(978,981864992377716826),(979,75264524642111064458494120),(980,8966158072847431033040),(982,1441222253462618141),(984,133603012305043),(986,96768768565387),(988,4722848418613416312911),(990,2454431560583041301546289728946210),(992,8929264587446643253417),(993,73450766959787203031105743),(994,73148535446330701119840422),(996,68725718605848),(997,132498466873425),(999,6899911046515867697290),(1006,1040455772025577647),(1022,8523238031402606968974),(1036,842269348727013518),(1080,4908882930626186248010804323598483),(1098,196819561537603),(1099,196819561537571),(1100,125359158403281),(1101,113813011112078),(1102,136347495833649),(1103,1121528813870096557),(1104,12765664862997775466522),(1105,3449209),(1114,3383611),(1115,2028448957264014187371642338213922),(1116,3481959),(1121,14020088508102268911645),(1122,74962256293719262832951494),(1124,8523422700980246069390),(1126,932341341542989959),(1127,9187527987483609186358),(1130,131948912025659),(1132,113811266068646),(1135,118209782169742),(1136,1396182408629731366),(1137,981899081869263046),(1138,1666466560019808338),(1140,132506722082992),(1143,1121528814205984944),(1144,1044962122311065775),(1146,963850593868234838),(1147,100065155334198),(1150,3481935),(1156,1134987379708313724),(1158,1040449725382910154),(1159,139103523545288),(1160,1094495120471548102),(1161,119856364732494),(1163,125358554357967),(1175,1040432131183337622),(1176,3416445),(1177,824241204979908742),(1178,113811198787734),(1179,113811266068650),(1180,102814740168794),(1181,96217603424395),(1182,102816082477195),(1186,1139547611097399480),(1195,1044962120432017583),(1196,1040432130981970062),(1198,8486484121853924925523),(1201,126456320278589),(1202,133053390143549),(1205,16912302141),(1209,16711983288),(1210,102816686727315),(1212,3481969),(1215,981898531509231754),(1216,981898531508961418),(1224,1044962122311327951),(1228,3416435),(1229,3088755),(1230,136346555850807),(1234,1049465170840576134),(1237,837765749099577482),(1239,16643465271),(1243,1085492868750647503),(1248,981851245260513335),(1249,13651108582383788974135),(1251,75264524642109967228846280),(1253,3481963),(1255,103915594293390),(1256,96218677321870),(1257,837765749099683982),(1258,1135039611141693582),(1263,9298244502169805258924),(1264,9298086821201158496334),(1265,132505916866767),(1266,932341339932147846),(1268,16107552817),(1269,1396207697464320022),(1270,14020088508102268911676),(1274,8486470663288824971407),(1275,8486470663288824971398),(1279,3449191),(1281,1040449725315760270),(1291,125358889951436),(1292,1026938926433427591),(1294,136904500256972),(1296,100616455241779),(1297,16644513965),(1301,125359158419656),(1305,16644489273),(1306,136903694032953),(1308,9187559531376926834827),(1311,113813011087535),(1319,132506453704913),(1320,9298280542513307254996),(1330,13651113095330943262770),(1331,1026919682631098536),(1341,1121530462063894697),(1346,175930249510941),(1347,7505387856700126030729720984199195),(1348,13356005721448725102666),(1349,1121528813870252208),(1352,8892375597952793968813),(1365,118761685926023),(1367,175933739761724),(1369,8486475169637500305608),(1371,109413756493959),(1373,75264635363109006095343816),(1374,136903963369680),(1375,14765654105),(1377,15906570445),(1378,7490215859675513274510),(1379,13208413754460270772294),(1380,116010826260627),(1381,1121523315976634537),(1384,8560329705974331457736),(1385,1040455772629491847),(1386,1121530463808970968),(1387,111829881547431942942285874),(1389,12618550336945597931607),(1391,1089990971021205705),(1392,7302553858654636807934968194465862),(1395,13761568335255637671942),(1397,131955691233486),(1398,9187573055923462799573),(1401,1040450275608510671),(1402,1121528814205984976),(1405,1135041812513890484),(1409,98967590600810),(1414,136351656124432),(1419,307042983687456028022492430370),(1420,118761685827767),(1421,119859250946183),(1423,100615380738099),(1429,130305953980587),(1431,842273746773524627),(1438,940909693458729988909940834361),(1440,1666466566462398514),(1444,114852675792886373922201692),(1447,8929206035155875692742),(1448,8929264583050610270409),(1452,132506990485680),(1454,138554572144701),(1457,118761685434439),(1459,13318999609771288756258),(1461,127008761258150),(1463,8966144558749409992854),(1471,921139219441970303187357958226),(1474,8560329705972183711912),(1475,8929061901822569136274),(1477,136905574121529),(1478,9187564032779745624237),(1479,1121521666105204940),(1480,1121523315976560841),(1483,623997044361412295409798979800),(1484,9298280542513911234761),(1486,175930249535536),(1487,1139547610493149365),(1490,1135041812513849533),(1494,136903627743435),(1498,114363102224523),(1499,15089945614031377539106),(1502,1094493471136735379),(1509,9187564043226314367183),(1511,13208332681419164295238),(1514,13355924648406880313355),(1515,911198831170329092483483123760),(1518,100616790794378),(1520,138550679412790),(1522,12618090910408166268950),(1523,12618090910408166268998),(1525,4612231017210124402744),(1529,1441222253462593561),(1530,9150404814659709632569),(1531,13651153631026661310546),(1532,1085463729074946190),(1533,132505044336782),(1534,981904030141407378),(1535,8486322025257252274310),(1536,837766299459616934),(1538,1044962122311000233),(1539,114363102445743),(1545,972895730300936330),(1546,9335169526511208620205),(1557,1040432681274695830),(1558,788210208669253766),(1561,4722614207239979999254),(1562,1441222253462552605),(1563,842269348727054478),(1564,1040455773166624934),(1568,968382784086392978),(1570,111829918476942290041921591),(1571,15369437304),(1573,11437499272096421175334),(1574,125908511481958),(1575,8412692696942356586638),(1576,29922832695026112912244742),(1577,1044962121573064870),(1583,134706416558269),(1587,1878064273109434418),(1588,100615448510550),(1589,117659959222411),(1590,824243403734728790),(1591,101167352037514),(1592,1121528813870399654),(1593,111225898279992691517685777),(1600,1049465171377447046),(1602,1035947225669755014),(1603,1121528813870317752),(1605,102816149790859),(1606,842269349062525062),(1608,1135039612819210412),(1610,99517547561103),(1613,8523413693231168536710),(1615,127008760971335),(1617,102816552026166),(1623,9150634525731381903510),(1624,1085495068847669424),(1625,127558852501670),(1626,11843327642267988451354),(1627,102266997956777),(1628,12322906976431257542726),(1629,96217066496016),(1632,118209245298823),(1634,968374534997622918),(1643,1135040155125456912),(1645,56826413423925238221193367),(1648,127008962691278),(1649,1040455770549117063),(1650,96768768532615),(1651,1040432681274704047),(1652,6789226075725338370219),(1653,13577348635934797389872),(1654,138554640228553),(1655,4722848418062922276878),(1656,96768768688143),(1657,1085492869287575764),(1659,12765628834750780792858),(1663,131957033476281),(1664,1121523315976298665),(1667,1117010367546597430),(1671,1116993322700849286),(1675,120407731691654),(1679,8597218685024632193230),(1680,96768768655499),(1682,128104850071694),(1684,576949579437753854169768378502),(1686,1135044011469701289),(1690,563013731270197277),(1691,10334953487),(1693,13208386729564038815782),(1696,128106460790951),(1698,7342512083313423121744144143638577),(1699,1067455378080784550),(1700,76171477306276163790143656),(1701,13208337187767973437478),(1703,1135039609061081193),(1704,16175112368),(1705,9298194954321929101383),(1706,828762948562706598),(1707,599232500292500697545736077446),(1708,614091105974070521880817033383),(1710,569518312424582741825109966982),(1714,9150666051479267508390),(1716,8412544060559849750675),(1719,1765440743427858438),(1721,1121530463808970936),(1722,824254949210833034),(1723,6789226069126523469958),(1725,1117019159009247337),(1727,828762948696924295),(1728,1116991675178483832),(1731,73148904457777767224107183),(1732,13355924648408021327914),(1737,1135043461781430389),(1739,74962256293718160435437736),(1741,1026919682631073959),(1742,1135041812513841332),(1745,1117012562744901725),(1747,30225396254380090508771338),(1755,68915671629080378624761991),(1760,6936818046012461760659),(1761,247604330274300416515931127814),(1765,1040432681274720431),(1766,132506722099376),(1768,1040449723772100783),(1769,11437499272096421175318),(1772,75264524642109965081100456),(1773,8486484121854260568154),(1774,13208332681419566997542),(1778,6862981525173181931655),(1780,1035926881885814886),(1781,1094502817254269129),(1786,11807051172558286553136),(1790,12322888959833724805134),(1791,1950125162796302374),(1792,2434178864865948503441732438204450),(1793,6863017558368784269427),(1795,1324114368224616471),(1796,74962256293718159898493070),(1797,1914089222441812010),(1798,932341891634380939),(1799,8523413693231168536719),(1803,1080977168656080974),(1804,891425031574052344718489354278),(1806,1117005969499996217),(1807,1441249195926708280),(1809,113811198754843),(1810,1035948325181448397),(1812,1657386792259280913),(1816,1026941675816779983),(1817,921139219441970303187357696050),(1818,10884029392041627942946),(1823,111829881506892948957519927),(1824,539769061058762446553242501160),(1825,127008760193063),(1827,1139544861982818365),(1829,1010270902270517682980094640178),(1831,103916131229862),(1834,1026919682966642856),(1838,981883686357368922),(1840,1135039061318017102),(1848,1040450275608486038),(1850,69823878775441777262977166),(1851,72846304009446391815987376),(1852,119310837670039),(1855,1040455771018895529),(1857,8523422700980246069387),(1866,1035947767908229147),(1867,842273747645841542),(1868,1080930438539321431),(1869,1035945570160394329),(1870,122407908650548009959440401),(1872,623996742093014339266683461804),(1874,19084608424911073897227272737965378333444705984738815713230877),(1876,968376736571383955),(1879,1085468127255666827),(1884,8929174493463661822102),(1885,139104327958586),(1887,986406528176316550),(1889,968374536943911051),(1890,1116995522328051832),(1892,203417369329699),(1893,96217603334167),(1895,626472622171585122908306514120),(1897,1085468127255675049),(1898,100617059229834),(1899,918845936159113239),(1902,118211594076249),(1906,8043712753078981705863),(1908,9187505489833484738763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc5458dcd00f5 0x20e12e876680ff 0x195c12080c30ecd 0x940338139088a) (w 0x1dc64d40898106 0x1f6404481c700e2 0x22625380670816 0x1fcc0a788d90055)) (q (w 0x19c20587d90112 0x30ac3f94067894e 0x259412b80830046 0x72c3ec856d0072) (w 0x2592011c02500ce 0x1cc10580678b96 0x22043b3825d0072 0x19c5574083804a))) (q (q (w 0xeac06e86650aaa 0x285c6424089804a 0x17ac471876d13c6 0x14b41d585c90b96) (w 0x10dc19487668123 0x21ac04880888417 0x20c3f987d90046 0x223438a87668113)) (q (w 0x21e44358a1d0123 0x21e2130c4370046 0x127c21b80230122 0x1972048c089110e) (w 0x2af4389831f0d6e 0x127c13082d90122 0x221c04187f30fb2 0xefa048c0230112)))) (q (q (q (w 0x1c4c22788e31902 0x41428783b084fb 0xb9c4058ac701de 0x1abc44088e30b96) (w 0x21e422e89ff08c2 0x215c3c28479004a 0x221c130827d111a 0x243c247848b0112)) (q (w 0x20c3f9809110d6 0x21414140918046 0x202c4b280ef020a 0x94222861910d2) (w 0xd72042c7850106 0xe543a181d507da 0x221c06e86dd0122 0x94011886b0112))) (q (q (w 0x94033856c8113 0x285c58c406786c2 0x1b6c65c884705ce 0x221c1d685c910ae) (w 0x2204230868f00ce 0x20c3f9802510d6 0x8c43c8089106a 0x11e40424023872a)) (q (w 0x17242e5849f10ae 0xb6429686488107 0x20e0118082810b 0x154455785b51c8d) (w 0x21ac50e852d0aaa 0x9406e86650046 0x22603388870106 0x374011820b1119))))) (q (q (q (q (w 0x19c4438083004a 0x8c24c80888047 0x2adc6ab40238106 0x19e75484330ba2) (w 0x223c3c282af0545 0x288c0c840238046 0x22634383108107 0x372c673820109f5)) (q (w 0x7b41dd856a8123 0x1b5436b86050c96 0x8ea0f6c52b162e 0x3a74392420b837a) (w 0x160c0b181970246 0x12ac2a285150436 0x137c28d84e50b4e 0x10dc3ae87550e96))) (q (q (w 0x118c4e580dd0dba 0x11343b487630bf2 0x19243b24261866a 0x112c226836904c2) (w 0x1d7c3ab8917142e 0x171c3b58761088e 0x1d5c48b83a884c3 0x98613084470ebe)) (q (w 0x118c45c843d158d 0x1d7c3ab89170bfe 0x9f62268769088e 0x144c10c81990f79) (w 0x1c2c4e585ad0bbe 0x37423183e70df6 0x17e421083a7099a 0x19243b585190af2)))) (q (q (q (w 0x1d7c3aa874b1d9e 0x1d84251876906aa 0xc641f086ee8333 0x14440be819d0272) (w 0x1a040b484c7158e 0xcd436e88b91396 0x374231857d0af6 0x17fc26f84e504fa)) (q (w 0x8c25181990eca 0x102c3ae876104c2 0x11343b4844b086e 0x1d5c48b8a1706aa) (w 0x6663b184470ebe 0x5c461c820b1ced 0x39d4226855b094e 0x245c0cc890d068a))) (q (q (w 0x1d7c50b8757088e 0x173c057875282e3 0x39dc2e3876b0396 0x24341a281710046) (w 0x1d5c22389170332 0xbfa130c75f142e 0xc1422682610f86 0x8c3ab84470332)) (q (w 0x171c3b5417182e2 0x8ec4788a328333 0x37437d85ad09ba 0x1dac2bc84210bf2) (w 0x173c2e58023094e 0x9862268769086e 0x13743b28519062d 0x1d7c2d680e70bbe)))))) (q (q (q (q (q (w 0xa8e2e6802284fb 0x111c21b827d0af2 0x1c2c37d844d0ed2 0x1d2213ec76301ba) (w 0x9843a9827d054a 0xace2e4876a84fb 0x17e4159427d84fa 0x9f6226876904fa)) (q (w 0x118c17388fd1971 0x14ec2ff839d118a 0xa5c2bb85f28567 0x72c26e82c30b5a) (w 0x293c29685550aa2 0x1d9415987248587 0x37433786fb0586 0x10dc2e384a7088a))) (q (q (w 0x11343b48447142e 0x1d8c0b8827d0eb6 0x94225875f121e 0x15543378aae8567) (w 0x3bc1d885190d62 0xb0e14f848108de 0xcec13087530e92 0x1d8c0b8827d0eb6)) (q (w 0x1da4159876b0bf2 0x1d7c2238a4f089a 0xbfe15284ea85ab 0x1d9428d846f0e91) (w 0xacc3b585f905aa 0x1d4c13e875b0676 0x1d8c226876904c2 0x15e4073426182e2)))) (q (q (q (w 0x12ac1ce872484fb 0x1da426f81710ec6 0x6641308761089a 0x172c3b541998eca) (w 0x1d9421b84e50af2 0x664011844d0ed2 0x144a159c2610ec2 0x19f4308851f02fe)) (q (w 0x15ec4e58ac705d6 0x118c4ff821b02be 0x1d4c22e860f09ca 0x66401184a30566) (w 0x1d2c3b285ff09be 0xd5421b875d0eaa 0x5c43b1875f142e 0x11343b482610ec2))) (q (q (w 0x352419985568333 0x2e740e5823b0cd6 0x1dac2fc84450cde 0x111c52787530ed2) (w 0x11343af82610332 0x11341308a17010a 0x1d7c2238199149e 0x1134130840c8437)) (q (w 0x1d7c2238199149e 0x128c19d86ac8567 0x8c3ad84630a32 0x1d842e785d10c92) (w 0x1da43b585f90ec6 0x293c13081710896 0x86c3af84470332 0x8a0b8c44d0566))))) (q (q (q (q (w 0x1da42bc81998b9e 0x11e40a585e08437 0x19a0a5c76b0bf2 0x95c51980d10b9e) (w 0x52c4f18749150a 0x111406e866f0e16 0x1da42fc821b02e2 0x28cc30d40678ed6)) (q (w 0x17e4222866f0297 0x19c3a987690ed6 0x33cc1e580808437 0xbea130c9e3093e) (w 0x15fc24842b385b6 0xacc3248a2b1586 0x1c3c3af8bbd0e9a 0x86e1d5821b02e2))) (q (q (w 0x1da410d84eb0045 0x19c3a9876b053e 0x37ac2ac421b88f2 0x8c2b680370396) (w 0xebc18184eb0a32 0x1d7c23c821b06a6 0xa7c3b485f902e2 0x86e03387530ed6)) (q (w 0x99425185290bbd 0x744266847d0e16 0x13ac2b68073039a 0xecc3ad857901ba) (w 0x2041e480230e4a 0x278c24f8cf304c2 0x19c3a9829f0436 0x1d7c3a587690bf2)))) (q (q (q (w 0x1d843b5853b02e2 0x1f243dc876280cf 0x941e483b30eb6 0x1d7c55e8cf30102) (w 0x1d5c033876b02e2 0x2e642e680368103 0x5c43af808106a6 0x11e42dc403780ce)) (q (w 0x5c41d5802513c6 0xde3b580370e92 0x1461d5830500a1 0x2d3a033c9110249) (w 0x10b41fb80670ca6 0x72c3834067893e 0x28ca092c5570103 0x16bc10dc25719ce))) (q (q (w 0x1774388823b1146 0x137404085550a32 0x1da42fc8579024a 0x1d6c3d48023172e) (w 0x19c1808a2b0e92 0x1dac3af849f08f2 0x34d2033c171006e 0x20424085790436)) (q (w 0x1dac01b87690046 0x32e2040c7490e9e 0xb9c3b18125862a 0x204264842d004a) (w 0x5c401b80510eae 0x1e9a040c067072a 0x8b41248b850c3e 0x321c56a8c711596))))))) (q (q (q (q (q (q (w 0x52a10dc43109e6 0x1d4c222866f01a2 0x2aac3a6821b0ba2 0x10c402883ad008e) (w 0xf2425383af1456 0x19c52780810eb6 0x1dac3af8171006e 0x1d3410d87690bf2)) (q (w 0x1443b584a7008e 0x10c41d78a2b075a 0x2043ad83c91556 0x5c43af8067149e) (w 0x4943ad4047806e 0x17e43ab87630b9a 0xf2c3b4842d05ce 0xe54527804715da))) (q (q (w 0x1dac01b805100ce 0x171c01bc1710ebe 0x2d3c19586e0808f 0x122c0238a4f121e) (w 0xdc3af817119e6 0x2062e4803680cf 0x12344f182db1565 0x86e0b8803700ce)) (q (w 0x1804288819d03d9 0xbac179847f0082 0x33bc33782751396 0x117423181250f72) (w 0xcec2518169088a 0x11ec37a8b7e83db 0x1ee40f6827505d6 0x86c1d9845d024a)))) (q (q (q (w 0x2043ad87630946 0xe543928749004a 0x12344f1849f0eae 0x1d2c3b0806707ca) (w 0x175429d875d0eaa 0x11c0118171006e 0x4e4386875080cf 0x10cc26d80b901a2)) (q (w 0x129c22282e70cae 0x1c8c3b18025024a 0x115c5a8890f19e6 0x1d5c023875f006e) (w 0x1d6c0b8806700a2 0x2d44487849f072a 0x19c0b880370ebe 0x167a01bc0470102))) (q (q (w 0x7543e7804784ae 0x24f401b87650e4a 0xa42028c75101a2 0xe5426e849f0c9a) (w 0x19e28d85330a8a 0x19c040c1d50e49 0x111406e866f0dba 0x172c2e7876b0ec6)) (q (w 0x9401b876502e2 0x1463a78051046a 0x1d9439287350e91 0xde0288753006e) (w 0x19e0128a3300e5 0x5c614f8b3d0c35 0x129206fc4a301bd 0x122c15b41ed83e2))))) (q (q (q (q (w 0x1d6c22088588437 0xace1fe8405077a 0x1d0215bc9f50221 0xb5628282db0656) (w 0x8a17dc5cb1005 0x7ac14143018b8e 0x2f9404342838542 0x2602181c437089a)) (q (w 0x7ec762431581fa 0xa5c08381c483f7 0x28fa083c077004a 0x57c6d38517066a) (w 0x220c25684a305ce 0x272c6e08697007e 0x118c12b82191172 0x53443d80390ada))) (q (q (w 0x7244ac81cb0272 0x8c13c886d038a 0xe601281070b9e 0x1a5c07a82050529) (w 0x41c01c806f00ea 0x41c04e82948073 0x90c32b8444813b 0x1fd404e811f0272)) (q (w 0x41c14a81e30072 0x3b94466409d804a 0x6f418a407580ea 0xc400580f50f32) (w 0x6f40fd8bff013a 0x27407a87990072 0x233404781c88073 0xe604e80f50072)))) (q (q (q (w 0x3d403b81110172 0x1d603a8696811f 0x1d401c80b91279 0x216201cc5d1011e) (w 0x1d6012888319de 0x1332047c89d1111 0x272c28887b90bae 0x276012833b08c6)) (q (w 0xbcc3258bcf0249 0x5a40c1863f0c7a 0x9422e89ff0676 0x11e41ca86c0820f) (w 0x10c0208cf700ea 0xef41dc8849020e 0x1484291809d0786 0x37c28888890a32))) (q (q (w 0x118c0b486af1396 0x224442c833b08c2 0x220c2e585d10946 0x208c43d85cf0046) (w 0xe441b827910da 0xc6417c4043804a 0x402080750706 0x216419d886d1046)) (q (w 0x4941cd87448003 0x18fc31e864b05da 0x208c29080010306 0x674230868f10da) (w 0x272c6c4833b0a22 0x6012885908c6 0x9414b8da30bc1 0x1941ca80748083)))))) (q (q (q (q (q (w 0x146427d8bf90aaa 0x368c5a484e91112 0x374385886f1b02 0xa42083c0250352) (w 0x1d41ca85550396 0x96c11e411f804a 0x1a40e48c510272 0x22243a2811f00ca)) (q (w 0x224428c851b0a46 0x1a601f87f50422 0x1a5c0348da309d1 0xa5408381fd0406) (w 0x42ae85630082 0x129c18585cb1122 0x156c01c883704f2 0x1c2c22286570cde))) (q (q (w 0x21241dc83c301ba 0x10c25f8859077a 0x368c3dc4001804a 0x173c01188830002) (w 0x9442c8039106e 0x1060388ec48073 0x4841ca839d03f1 0x220c2e8885900ea)) (q (w 0x6ec0be8837004a 0x1a63a2807700ca 0x1ee42e58da31121 0x8c2e888590002) (w 0x10444180690b9e 0x60128077106e 0x1182020c48f0435 0x940464069804a)))) (q (q (q (w 0x41e6bd887e811b 0x58c0f882590309 0x4961008022823f 0x8a0afc5910045) (w 0x156c2ce41838aea 0x6762ad84a6830b 0x8a0dec56f0045 0x9416241c58ae2)) (q (w 0x7ee01282be83f3 0x16ca100c0250b61 0x942d7421b804a 0xafe1e580228523) (w 0x8a162c3cf0045 0x156c1ed42ed87a6 0xbe62ad83de85e7 0x151a18ac55b07c5))) (q (q (w 0x942a14317804a 0xc8601285dc863f 0x1512194c0250bc5 0x942ef432b804a) (w 0xd1601285e08687 0x8a1a9c55b0ba5 0x163c0114207840e 0x826104802286bb)) (q (w 0x1522160c0250581 0x156c5284361804a 0xebe01284228753 0x3721d8c55b169d) (w 0x9421340dd804a 0xeee01284448773 0x117a1dfc02508b9 0x943dc43c3804a))))) (q (q (q (q (w 0xf3e3d880228797 0xcb21e9c02508c9 0x156c56f432d8ab6 0xf7e012864487b7) (w 0x2e1a1f0c02517e5 0x9461943e38ab6 0xf9e2ad8ba487cb 0x317a1fbc0251869)) (q (w 0x9425643fd8ab6 0x108e01284cc881b 0x335a213c02518e5 0x156c6c9443d8ab6) (w 0x83e2ad820e888b 0x13b2223c55b1b0d 0x156c57d444b804a 0x11760128526889f))) (q (q (w 0x164a113c55b044d 0x942ca445f804a 0x118e0128ea488c3 0xde2232c0250c1d) (w 0x156c00b43798ab6 0x11be012866c802f 0x8a23ec55b1d71 0x156c6ab447f96de)) (q (w 0x12462ad87c0891f 0x104a1bec55b06f9 0x156c38d4413804a 0x5e62ad8178892f) (w 0x367224cc55b10e1 0x9414344a78ab6 0x12ae01287ac850f 0x7ba04ac0250129)))) (q (q (q (w 0x941c541ef804a 0x5a601281688717 0xc92090c0250241 0x941ba4325804a) (w 0x12b6284802286eb 0x8a264c55b0a01 0x9434440d981b2 0xdce1b98022899b)) (q (w 0x41226ac55b0dd5 0x9419b4105804a 0x1ce0128072866f 0x8a26cc0250dcd) (w 0x9432c43d987b2 0x13a6012867289cb 0x42e2ad80250215 0x1caa276c55b0e39))) (q (q (w 0x156c01544fb8ab6 0x14062ad87788057 0x116a282c55b0f89 0x94044445b8ab6) (w 0x24604880228113 0x8a161c0250585 0x940b8402384c2 0x5c646a8808804b)) (q (w 0x2322130c29d00e5 0xc4620450780ee 0x1426067800d1032 0x1422287c4dd08d5) (w 0x128c6c4450980e2 0x149606e870a8a2b 0x25e240809700d1 0x39404b85cb1211)))))))) (q (q (q (q (q (q (q (w 0x1e7435989390c26 0x3d428480f913ca 0x14ae04b86828a4f 0x18fc12d813b0479) (w 0x15742b081690c76 0xf2c1a285230b02 0x120407680e90652 0x24242958683055e)) (q (w 0x19dc33182790b96 0xefc32880dd0e16 0x14244f2879d0676 0x3a42e887a481d3) (w 0x142435981990a12 0x100411780b681d3 0xe205bc431014e 0x1d8c12e844d17d6))) (q (q (w 0x13ac01c413b886e 0x4ec6098d410326 0x8d458181af0386 0xa5c44281990a4e) (w 0x1744429810f0516 0x97c1ea40398b96 0x16fc27785c08277 0x8a409d88831ae6)) (q (w 0x214c08787810072 0xf341f388850ba2 0x149c0648289016e 0x6640ce81a90b96) (w 0x34b443f40398516 0x72c3cf88830052 0xe4039834904be 0x3a411a82970516)))) (q (q (q (w 0x29ec55d40398b96 0xa4205bc8631a5a 0x97c2bc81f51a9e 0x2da09dc8850002) (w 0xc4205bc12d094e 0x1cfc3cf84270982 0x26942da83b08327 0x108c0c9887f1922)) (q (w 0x1b7443a88310aee 0x64e034868f01ba 0x8cc12b896b00e5 0x4ec05b8a670326) (w 0x1bec14a81870376 0xecc1e68099014a 0x19428482b701ba 0x32449a88630222))) (q (q (w 0x15e414840b78a4e 0x31c4000825f0277 0x32cc26e8e2910fe 0x22140cc819d0e7e) (w 0x64e37d86dd0b96 0x238422785bf1105 0x10d421882571a82 0x78c10180a5047a)) (q (w 0x64c09c81bf052a 0x8d406e83bf0ca2 0x32449a88310222 0x6642e580b70a4e) (w 0xe607480390ba2 0x11e442a88c30ef5 0x121c1c1878b0676 0x10cc173811100ca))))) (q (q (q (q (w 0x2de12e8072814b 0x294348419385fa 0x10cc17381930706 0x444032844d006e) (w 0x37438585cb0ba2 0xec2052c0690d1e 0xadc4d283cd089a 0x174406480a509e6)) (q (w 0xdf414840a58332 0xf0421941939c3a 0x11942bc84370d22 0x1a3c06e86fb0522) (w 0xbf416041a980d2 0x6a40c987050cde 0x1374052800104be 0x44403289350a12))) (q (q (w 0x3242e581990ba2 0x1bea052c527046a 0x128c15e41af81ba 0x108c0e681d50552) (w 0x10c41d9850d00e6 0x64c10084370646 0x1ccc41c837d035e 0x172c0cc89350f36)) (q (w 0x169429382350192 0x155c19d88548327 0xb9c1ca85410706 0x4440328433090e) (w 0x127435d41f58396 0xee4210843d03aa 0x143434781f5086e 0x64c0d480dd00d2)))) (q (q (q (w 0x6642e8811100ca 0x29429380c90b96 0x10c41e683a88327 0x64c0d4c001089a) (w 0x3242e581990222 0x6a20c9c0a50a4e 0x172c052819304be 0x149c06481110332)) (q (w 0x1e4201cc0e90072 0x113418340a5998a 0x1dc42408ca281d3 0xcec03280e90fce) (w 0x1f9c293811111ee 0x1dc4157807281d3 0x1fbc2e880e91466 0x3a606485cb0fee))) (q (q (w 0xa540c9c29700e5 0x8145978257037e 0x32408880e91d52 0x149c2848039014a) (w 0x27b446781548073 0x199c3fa8931089a 0x1dc433487070902 0xf943f787e70fee)) (q (w 0x274449e80b900a2 0x72c2e885cb0332 0x3b0c5ff84bf1916 0x72409c85090a4e) (w 0x29601c806b0316 0x2e402883e517c1 0x322c0e585cb127a 0x3b0c03581c90272)))))) (q (q (q (q (q (w 0x149c01c818b014a 0xa9422e828480a3 0xeea052c0ef0902 0x62e62580e98cae) (w 0x6a6660893b0235 0x280c4f28057126d 0x72c2cf41f580ee 0x1ca102cd210403)) (q (w 0x3a412042a98d56 0x72c3da893b0172 0x116a074c1390b3e 0x313474181f50812) (w 0xade008800b097e 0xda074c0e90409 0x7c41d7420584ba 0xc2c10280e90f2a))) (q (q (w 0x3a602880c90172 0x3ec3f383d30ee1 0xaf609087e2840b 0x382a183c14f0a09) (w 0x20c4185c3990946 0x376c2894311905e 0xc8e1cc89cb0242 0xc8a194c4371585)) (q (w 0xd0a1d8c17d0a32 0x21f4252829f0abe 0x272c28984a306be 0x172406e83990e16) (w 0x5f428c83b10ba2 0xec628c817d0622 0xe9a1dcc1791565 0x12ec1e38883021e)))) (q (q (q (w 0x172c42988850a32 0xdbc16c83b10ba2 0xe9e0d685cb0dfe 0xe9c421832907bd) (w 0x172c2e886ff10a6 0x14640be8311035a 0x16a194c3b110ea 0xbe21d3c8531d96)) (q (w 0x14e437f847705be 0x14c00881ad0b92 0x63401e83a70783 0x1a8c0d6819100a6) (w 0x3b0c3f743a780d2 0x172444284a503e2 0x6b40c88053031a 0x21d419483a7100e))) (q (q (w 0x2cac28c817d0622 0x3bc3c043c78762 0x214c76187ef050e 0x201c02983a7078e) (w 0x21d41948191031a 0x5f428c83110762 0x1fba194cb2b035a 0x67449d8ec301d2)) (q (w 0x153437e8d9681d3 0x71c1f184290bde 0x53c47887dd0922 0x6340278011033a) (w 0x3a419443a7835a 0x172c0d6818d00a6 0xc1c635893a8763 0x63402983290762))))) (q (q (q (q (w 0xd4a1d8c1ad0b96 0xc1a1d8c3b10bd2 0x326a183c14f070a 0x134c2a68ce30072) (w 0x6442e58535033a 0xca41d881ad031e 0x228c12f82908073 0x15e408783210e22)) (q (w 0xe4c648888309ba 0xc1c3f780390372 0x172c1478535110a 0x214c1d88191031e) (w 0xe619481ad0a32 0x63402980e90781 0x6b401c85d10322 0xe4a01cc3291656))) (q (q (w 0x1fd2074cc710372 0xa420f6c80d03da 0x1c2c1a141af835e 0xc861ff829f01ba) (w 0x6ba13fc27f09a5 0x6be0f685790642 0x22440f88dff0775 0x4e40d7880f0fee)) (q (w 0x9fc26e854d1a42 0x14d41e083a701d2 0x2cac0be851906a6 0x6b40c68329033a) (w 0x351c2a684d2835f 0x195c12f8c4a83db 0x4841dd88590fce 0x1f8c70e818a8643)))) (q (q (q (w 0x4843ff418b8642 0x62e0c583218ff6 0x172401c817d0a32 0x7b40a78139035e) (w 0xca40d6818d033a 0x2b545c7807a870b 0x6e41c284f31516 0x67425d852d03da)) (q (w 0x17940d6818d0652 0x3b2c121407b835e 0xaf43f341b983e2 0xc841dd86570372) (w 0x5f428c8139029e 0x63402980390652 0x6e60d785c9035a 0x24ec21480470b81))) (q (q (w 0x351c26d8c9b0396 0x2c194819d0372 0x17940d6818d00a6 0x53c0c54053835e) (w 0x1ec0298e090272 0xca40ce817d0a32 0x6b40c6804f0072 0xe62f481af0b92)) (q (w 0x464d8edd0435 0x2640498111037e 0xa3c1398a330466 0x228c149828b19c6) (w 0x3a416f8185077e 0x47426e828f060e 0x13dc2f7854d19c6 0xca40ce818f04fe))))))) (q (q (q (q (q (q (w 0x6442e586ff0a6a 0x216201cc1ad0072 0xc84403404f8242 0x255c73c849e80a7) (w 0x53c4978d470a9a 0x1ec1008d4880f7 0x88437f836f0a6a 0x32dc2f783010a72)) (q (w 0xe40cc81ad031a 0x494674407b84e6 0x3abc04885ef1a92 0x6640c681910976) (w 0x2660d683010a6a 0x216c35a81cb1d41 0x10cc01e411d8ffe 0x10e421b80b9024b))) (q (q (w 0x350435c821b0482 0x7b409b84dd0272 0x128408e84bf04fe 0x1bec32b89cb0a26) (w 0x3741dd83990cca 0x205442688530fce 0x14d40c6817d0a32 0xc040d686ff06aa)) (q (w 0x1ec04c81990546 0xaf43f7407b8072 0x137455f821a823b 0xc0437f836f0a72) (w 0x4de37d8039035a 0x37d409086b51071 0x32440e5805380a6 0x5f428c8665026e)))) (q (q (q (w 0xc0429a81990546 0x37403d8039035a 0x146412f811c80f7 0x1ec12b809902fa) (w 0x27043f3411d8072 0x1ec12b8099023a 0x220a03dc0390546 0x146403d8837009e)) (q (w 0x13e01c82a302fa 0x1ee25684a906e5 0x14c04cc0dd0cc9 0xe4c6b981cb04ae) (w 0x6342f685ef02be 0x14d402786ff06de 0x6641518301035a 0x47628c817d0072))) (q (q (w 0x72c2a68b8b00a5 0x5641dd8d470cde 0x2c0be8519023a 0x17bc03d815f0322) (w 0xdbc0cc818d0bda 0xc0429a804f0dfe 0x14e01c82a3035a 0x72c2a68b8b03f5)) (q (w 0x3a40ac8d47053e 0x19bc4e585130942 0x216c3ff83bb0732 0x57c03d805310a6) (w 0xdbc02785ed0bde 0x63437f85350016 0x66415183010322 0x6b40be85190072))))) (q (q (q (q (w 0xe3c03b818e8073 0x1bfc1d28369176a 0x1dfa027c039035a 0x2012029c781081a) (w 0x64208ec807081a 0x6b402785cb0d7e 0xdbc0ba404f8072 0xe402785370a6a)) (q (w 0x272c1cc404f835a 0x57e2e58c00826f 0x1f9c0f889c1075d 0x172c3ff830110b2) (w 0x10b401e41758b92 0x9a410d8437081e 0x15ac2bd83b31c82 0x93c10881e30b0a))) (q (q (w 0xc0425185cb1c06 0x11c17385c910a6 0x34ec1b083190272 0x137c28f851d158e) (w 0x365c4288bd70946 0x214c0ce81cb092e 0xe6445c897910aa 0xefc45183c31332)) (q (w 0x17242e5830110b2 0x348404181c2808f 0x35da041c5cb0492 0x137c69d81391a42) (w 0x33940418ce710a2 0x22e442a8853008e 0x172418088590732 0x11e11d80b902ea)))) (q (q (q (w 0x10542b58a2102e9 0xb9c219803d081e 0x128c2d38ac7086e 0x214c0ce817b10a2) (w 0x26641cc88b910aa 0x172c18088590786 0x20e12b80470b92 0x21440bdc4df1a75)) (q (w 0x312c3f3823b1b2e 0x95c041813902de 0x195c42a8853033a 0x21641cc88b90776) (w 0x17242e587ff0602 0x1f9c4e08c4a8107 0x4e40bd8851071a 0xeec32b885510a6))) (q (q (w 0xc0442c83991172 0x5be2e485cb0ffe 0x4ac0bb815f0475 0x5ec4288d6509a6) (w 0x22e442a8853033a 0xc040b788590732 0xb9c092418b8b92 0x2b1c2b584370822)) (q (w 0xc042e584a30b4e 0x5dc199823a824b 0x21446b284d3031b 0x7c40c58239024a) (w 0x5bc12987e702ea 0x22e44cc80470106 0x67442c83990786 0x1ffc42a88530602)))))) (q (q (q (q (q (w 0x34da023c5c90b96 0xa843bd408381ca 0x5f431b82810c52 0x57c0e18143032a) (w 0x21343d181cb02ba 0xc041dd861903e2 0x1ffc11d8139097e 0x1cda092c5c90b96)) (q (w 0x20c08889130112 0x215417380b901ca 0x2b9c2c540838b92 0x15ac1f4821d0116) (w 0x118428581810ace 0x4941958083050e 0x7426984db09ba 0x1754625823f0272))) (q (q (w 0x214c3d18815033a 0x7c402385a510aa 0xe644bc83bb0cae 0x1ffc18083c31332) (w 0xcaa041c5c90b96 0x12c2044c3170926 0xcca041c0830b92 0x634281412582ee)) (q (w 0x11c2df85c10662 0x20c42885850aee 0x1ffc1e1899903e2 0x50e18085c90b96) (w 0x1c5c26284190079 0xf20afc0b909ba 0xecc1738419086a 0xb5c34a416f8172)))) (q (q (q (w 0x5d601e83c5171e 0x13840ba80c30eb5 0x57c2de816f098a 0x8fc045823b196e) (w 0x15dc1f4814304ae 0x214425185850ad6 0x195c45c89990106 0x7c41dd83990786)) (q (w 0x213440a884f0602 0x172c3ff885510a6 0x392a041c0470b92 0x1d6c0fc83e1176e) (w 0x16142bb85bf04ae 0x1ffc42687a30baa 0xc0425185a50b96 0x1ca0a1c5c910a6))) (q (q (w 0xe644e581f91a8a 0xf41db867482bf 0x48c2d0844d06aa 0x8ec1bc8e5d032a) (w 0x170c2df85770846 0x50c0f5815f04ae 0x137427184e1173e 0x21343d18815109e)) (q (w 0x20c3f3804710aa 0x37433288530946 0x1ffc18083c31332 0x17f20a1c5c90b96) (w 0x5746e1412d825a 0x1d6c0ca83e103f2 0x380c12b826f1cba 0x131409c8021025a))))) (q (q (q (q (w 0x199445c81431a76 0x12fc06e84a30732 0x214c42687a30602 0x1f9c02385cb0ffe) (w 0x1dea0a1c5c90106 0x172c3ff8073053a 0x1f9a0afc2570b92 0x50c4288083071a)) (q (w 0xdd401e416f8b92 0x2e437e84370852 0x136c1298e0305ce 0x50c428815f02de) (w 0x172c02380830fce 0x20e180819d0b92 0x1a20a1c8990be5 0xb9c5f3815f8d46))) (q (q (w 0xc0421b819d09b6 0x5be04185cb007a 0x172c19881250a05 0xef41af8422824b) (w 0x42c0f8862682eb 0x16640ba8e030846 0xef42e485cb0aee 0x49411d41758602)) (q (w 0x20c0b781750b7e 0x24d2092c5cb007a 0x20141ef87fb0dda 0x106c05c8be705ce) (w 0x130c3b0416f877a 0x95c71f80c31896 0x2f9c1df82750ca2 0xef403486a30836)))) (q (q (q (w 0x172c01e84370602 0x23dc1c386de82eb 0x1fb41ef87e30b92 0x1a43518be705ce) (w 0x8ec0b781750602 0x10dc04180690d46 0x172418085cb007a 0x1cf40ea81f882df)) (q (w 0xf7c49a883082eb 0xf8c05081750946 0x9540f1856b0b96 0xc041de841b0172) (w 0x9540f184d50476 0x19bc20d80b902de 0xefc1dd86a304ea 0xef421b85c900d2))) (q (q (w 0x95c04185cb007a 0x6740928cff09a6 0x32dc11d40a18602 0x28622680a0824b) (w 0x19a0b7c0510475 0x1f7c3b8829d089a 0x1c84081417582de 0x12ac1f0826701ae)) (q (w 0x172c3ef829d01de 0x19943f0878f0fd2 0x2f9c00f80dd0c46 0x2f943a880bd0ee2) (w 0x10dc3f380690d46 0x17243968175010e 0x2bd428784d0803f 0xd943f1838b0fda))))))))) (q (q (q (q (q (q (q (q (w 0x1fac50e84371dd2 0x198417487e2817b 0x8ec0c08019147e 0x81407b82850f22) (w 0x1e3c3f4847701ca 0xa943f783b305ce 0x2f200cc7710fbe 0x6742e8801906d2)) (q (w 0x1fac50e83550912 0x1abc06e870b0dba 0x1f9c20d83bb0c32 0xb9c03486a317ca) (w 0x7c3fb843706ea 0x386200cc175010e 0x1b1c3f686270282 0x18a41d68a8b0c6a))) (q (q (w 0x73413187f10c12 0x2a140e581d503a2 0x1e3c3f4872d083e 0x27fc06e86650ee2) (w 0x1d4406085a5077e 0x1fdc3f58019143a 0x660ba8087003e 0x1fdc3fa8a330841)) (q (w 0x6600c8437003e 0x7ea00fc15f17c9 0xa7c03940bd8132 0x11aa060c7df0fee) (w 0xd0a06bc4dd09e6 0xa02081c6671262 0x7742f9406380c6 0x16d43108a9082eb)))) (q (q (q (w 0x60629785f30b2e 0x20120c5c3db0771 0x7c440387ff064a 0x8d40c580870216) (w 0x37620c5c39506ee 0x63609588ef03ae 0x63e3bb82610ff5 0x9020d6c5010e91)) (q (w 0x6b406182b31c86 0x10bc2aa83ab031e 0x195c34f86a90c42 0x21c1dd83bf0786) (w 0x6742e585c90a5e 0x6b611a8a330602 0x1ffc2cf845901c1 0xeec32b8dd30482))) (q (q (w 0x16da070c39911fa 0x136c173838108b2 0x6be1cc88fd0272 0x1ffc241849d16c5) (w 0x38405c81af1896 0x195c11a8a33033a 0x63a070c3950776 0x10bc2aa80e10756)) (q (w 0x172c2e4852f0c42 0x6b411a8a330602 0x12ac14e8cb481c3 0x214c3c0880701de) (w 0x8d451980e1035b 0x38618085cb0b92 0x1d8a0d7c1891c19 0x17240d681b984ba))))) (q (q (q (q (w 0x62a0eec3010b96 0x6042f980330aee 0x172c2e482df016a 0xc040ce80e1031a) (w 0x2d62978555046a 0x128c14e8d890ef5 0x18644e58e950502 0x7c41dd8399050e)) (q (w 0xcc2da81428303 0xa40d5817d0302 0x6342e481330256 0x8d4180819d01c2) (w 0x14bc2a9855503ba 0x38ca0a1c6210476 0x184437986cd046e 0x60612c825b0c5a))) (q (q (w 0x165c2468a1d082d 0x155414b80b505ca 0x604310807316b2 0xd7c1df89ff04ea) (w 0x50c4008793100a 0x67407085a5031a 0x175429d85cb0602 0x14bc0ca8133046a)) (q (w 0x4ac0c38028816b 0x1e1c077885881c3 0x8fc703823c8287 0x63669280aa8317) (w 0xefa0cac3f505e5 0x8b43d341ab84ea 0x7640eb8c8715aa 0xee01d815483b3)))) (q (q (q (w 0x2284359833b0f39 0x39407a893903bb 0x81635483c283d7 0x97c16041eb83d6) (w 0x3f41848ec4843b 0x101426b86a48443 0x25fc42c82e7077a 0x174411081110172)) (q (w 0x72c0bb81e109e6 0x1dc03681c709a6 0x17441594177833a 0x28cc12086550d46) (w 0x1fd476281110172 0x10dc1ba422180ee 0x44405c814702aa 0x133c173807701ea))) (q (q (w 0x8b6635893c82ab 0x8840aa823793ca 0x4e40ce8ad305ce 0x153c3b7415582ee) (w 0x6342b98c071916 0x6740aa84d10972 0x100c646415580ee 0x13d44ac806d17ba)) (q (w 0xaca036c077029e 0x17444bf82e702be 0x44400880b90b4a 0x21c0aa807701ea) (w 0x674569415580da 0x5560368155046e 0x1c40aa819d1935 0xa54101811a82bf)))))) (q (q (q (q (q (w 0x6fc035807103d6 0x12c20bbc14f010e 0x29c05c8241003e 0x35c21b81950236) (w 0x19444bc81530b82 0x4e40f583bf0732 0x88c2e8822f010e 0x1a4a06bc2290462)) (q (w 0xefc45184eb0902 0x63610e87f682a7 0x6342bc81530bcd 0xefc1dd88a30cde) (w 0x174406b8001010e 0x33846cd8177052e 0x1ac0af8147029e 0x35e2e5815500e2))) (q (q (w 0x16340a3c1cb0691 0x9043fa4153852e 0xefc45186510522 0x61416d8ad109ba) (w 0x24c13982330aee 0x28cc05c811b0406 0x54409c819d0ffa 0x327c1594093845a)) (q (w 0x21c1df869f0ba2 0xcec42c415f833a 0x1394286871f05fa 0x44407280fd058e) (w 0xeec33783c30d52 0x5dc05c815e82ef 0x24c0e381cb010e 0x2ac157877c8127)))) (q (q (q (w 0x3494602415f8f42 0x674033809302be 0x172c06b815502a6 0x71c63881e080cf) (w 0xf2a049c19d1a02 0x902090c1210bb6 0x1daa0a9c7e70962 0x25aa0afc7f70936)) (q (w 0x57c1de82fd0242 0x21c1df865102a6 0x1ff42e880b90272 0x80c12187908243) (w 0x4840be829503c6 0x4e41df865103d6 0x21c3fe80b902a2 0xc6c08b88b68243))) (q (q (w 0x10142b481a107d6 0xef400f8343068a 0xb941aa815302be 0xefc13a869f0ca2) (w 0x166c09c83c31262 0x95c0b185c10aee 0x45e108834900e6 0x194421b801f02a5)) (q (w 0x4820a9c0b9077e 0x13e41d44121852e 0x54c090811705b6 0x185463585d109da) (w 0x24c09c87fd0172 0x340434f82750156 0x3384043819d077e 0x35c2e5806702aa))))) (q (q (q (q (w 0xae0ce802a8127 0x24e11d81550126 0x35e337870b0049 0x213a08bc52513d9) (w 0x146c1854121803e 0x48402a8ed682a7 0x13d421b86070cba 0x27441683a900ee)) (q (w 0x108c2e587a1088a 0x182c6f484a3077a 0x4d402888f110c6 0xb8c1708133025e) (w 0x12dc0cc884f0972 0x5d443940558476 0xb7414b829f053a 0x120a04ec4bb097a))) (q (q (w 0xe544168ce1034e 0x12ec25c85510756 0x4bc09a81330c16 0x45c240877c8243) (w 0x1e84431812110ce 0x4bc04e884f06da 0x1cea090c133026a 0x35420aac09d066e)) (q (w 0x2740aa8867028e 0x2fd202ac0551006 0x4bc09a825712e6 0x66440141558266) (w 0x27403941218242 0x5d602a815502bf 0x21ca0bbc6310ebd 0x55413c817705f6)))) (q (q (q (w 0xe7c43783bf1146 0x4cc305812100aa 0x31420bbc12f026a 0xa04062857d032e) (w 0x2f407880f302ba 0x7c46e98c451c7e 0x200c04e84611896 0x213c305812102ee)) (q (w 0x4cc09a812f02aa 0x9d41dd86190cae 0x1fac1cf886f077e 0x5d4401405580aa) (w 0x174402ac05502de 0x5540af8802817b 0x31602a85d1046a 0x4e4623817b10c5))) (q (q (w 0x27fc07f8e0310ce 0x1cc1df834904ae 0x12e425b88f11bd2 0x200c04e80c50fd6) (w 0x2f409781350266 0xa8c02a409d8476 0x34c27d4055813a 0x6642e88314813b)) (q (w 0x2ce0598068817b 0x722062c9e90cd1 0xadc1a940d3870e 0x28fc02b819d17fe) (w 0x14421583c9185a 0x1dc48b809f019e 0xb436140cf80aa 0xc5403b80d518d6))))))) (q (q (q (q (q (q (w 0x2602016c09f019e 0xb1406a8c6b005e 0x27c03b802d057e 0xb611d8055122e) (w 0x352067c9e50475 0x10ac36940d5813e 0x9c06a40f1805a 0xf72016c02d01e2)) (q (w 0x34404f849f08d2 0xbe415140d5805a 0x27c06a8bfd07ea 0x6c206ac02d01a2) (w 0x6940e381af029e 0x1aac1a440f18396 0x181c1a583150602 0x6f2079cc2d017a))) (q (q (w 0x28e40f08e09092e 0x25640a78189038e 0x30b405e80f101e6 0xeac1fa810d0476) (w 0x33406880d5122e 0xb602a809f005a 0x60a04fca3f0475 0x15417240bd8952)) (q (w 0x3c602a890e81ab 0x293a079c055122d 0x15450e40ff80aa 0x5602a80148243) (w 0x2e3a009c0550025 0x15450c412f80aa 0x4d602a8c4e8267 0x32c20aac055136d)))) (q (q (q (w 0x1546b4415f80aa 0x5de02a8d5882eb 0x299a0c1c0551b6d 0x15423f418580aa) (w 0x65602a8ee8831b 0x2aa0d2c0551455 0x15472a40ab80aa 0x6c602a85ba834f)) (q (w 0x13fa0dec0551b35 0x1541f641eb80aa 0x3e02a800e8443 0x1e9a111c0550b41) (w 0x154718422980aa 0x8e02a8022845b 0x242117c05505a9 0x154020409180aa))) (q (q (w 0x8c602a85068083 0x380202ac05503b1 0x45c039834907e2 0x60c2ec40e781ce) (w 0x2fda08bc13104da 0x20420c1c2cd059e 0xb473841d98906 0x3240fa423395e6)) (q (w 0x33c41c140c98462 0x1a40b4868f02fa 0x7d616782cb0592 0x14642868af51045) (w 0x1b441bd8495072a 0xb2403483c30d1e 0x8ec0fa81cb0596 0x85404941f59022))))) (q (q (q (q (w 0x6640fa840b00ee 0x60c4cd821a842b 0x10dc26e882304be 0x204c11989911796) (w 0x7d42e58825042a 0x60e11d8199033a 0x205210ac0c30ea9 0x274c20e81511a2e)) (q (w 0x54616682cb01ca 0x1d544d5825d13d5 0x1aa40a8893518d6 0xfcc352869d0cae) (w 0x8ec11a8077042a 0x1de20581f50306 0x314c3aa813907c9 0x301c0e5854f0172))) (q (q (w 0xc1409980c90462 0x7d411d80771026 0xb3416789c280ef 0x1de03b881c8193) (w 0xb341658e230839 0x54612e87548267 0x13141bd87cb0a21 0xe644ff88fd1396)) (q (w 0xb3c16582c9077e 0x19bc0a881f88307 0x13742a981cb0776 0xb241df89ff098a) (w 0xe644e585110a32 0x1dc40d881d059e 0x15e421140778596 0x3220a8c2cd059e)))) (q (q (q (w 0x113411940c98356 0x1abc05c81328357 0xb3416480690166 0x2a242e5882483eb) (w 0xb2c40e83991396 0x85603b881f059e 0x32610a80c90ff1 0xb2c20e80ef0ee9)) (q (w 0xc044124215859a 0x20741cc89cb1512 0x207c16782cb0192 0x10424f407780ee) (w 0x24c405287748083 0x199433388b50d4e 0x16412b81cb03f6 0xa7c3e3814f0122))) (q (q (w 0x1dc3f081990ff2 0x20741518815104a 0xb241d581d880b3 0xe5440e82a3102a) (w 0x204202cc30100b2 0x10dc23c818313c6 0x1a8c35783b507a2 0xb4c16582c900d2)) (q (w 0x140018797102e 0x205440e82d1059a 0x16440d88130546 0x1ac435380d6800b) (w 0x1134011847907a2 0xa8c40a82cd0596 0xc04412800500b2 0x1d541358072800b)))))) (q (q (q (q (q (w 0x208c1808825053e 0x160cc87f9000a 0xa8c40a81f50475 0x11ba011c8111026) (w 0x3943578775053a 0x1fe40688ec30266 0x204415188150332 0x1f1c03b87e10046)) (q (w 0x1f8438983d90cc6 0x8e011881100ee 0x1ac40ea866f07ed 0x39420e87750e62) (w 0x207c16682cb11be 0x20540cc87f9000a 0x1603b87e10546 0x2e4354861d0221))) (q (q (w 0x1440980b30786 0x205416682cb0592 0x11541c140058546 0xb24011800500ca) (w 0x319c1e140058596 0x8e00282cd059e 0x18a40fb829b00e5 0x5042d486370c82)) (q (w 0x27fc265889502c2 0x8c21183bf042e 0x1e5c40b82cf0592 0x1dc16680070006) (w 0xe411881b000a 0x1f84028806d0055 0xc3e3800500ee 0xae0a88004800f)))) (q (q (q (w 0x205437886af0429 0x393c13b40598b92 0x15dc0f185f31b96 0x7b402c85650ad6) (w 0x2dac24880f11b2e 0x1fe40158825033a 0x208c001814f000e 0x1f1c00282cd059e)) (q (w 0x1cc2001c0770fc2 0x380c12b85fb03aa 0x28424f86fd072a 0x31c426e80f1103e) (w 0x140ce88f116d6 0x1f1c03b87e1029e 0x207c09b8a88800f 0xb2c40e819d18e2))) (q (q (w 0x1f1c0a78005059e 0x1c41280770fc2 0x81410a40038006 0x95c70f40078ff2) (w 0x5f40f1824f0386 0x5a433280230272 0x207441280dd081a 0xb3c16582c90b92)) (q (w 0x1fe403b87e10f8e 0x205400280031036 0x175c24a4003800e 0x108c35486d107a2) (w 0xb3416782cb0786 0x172c41285d1102a 0x612001c0050006 0x2022002c1170292))))) (q (q (q (q (w 0x1f40fc40078152 0x23f419d84830706 0x8e1dd866f0732 0x44c08c8ddd0f55) (w 0x1660b880728057 0x162036c4a310fd 0x20c113407784ae 0x339c444825118de)) (q (w 0xfdc12b826b0396 0x115c008878300b2 0x174440480dd0cca 0x31c11d87650546) (w 0x1fc412e876480fb 0x1f62e8805900fa 0x3bc2558b1f0895 0x9e43c181710143))) (q (q (w 0x12aa054c0dd0cca 0x31c05440b384ba 0x2ca03ec07d10aa 0x1e0c3b280dd0cca) (w 0x3aec03ec07d0fe2 0x1fc400380c48153 0x2d7406e80b70cca 0x1e03e87650152)) (q (w 0x181203ec0030c5d 0xc00440a98006 0x2ce00184628013 0x13a2062c00308f5) (w 0x323411d40038006 0x3266f28c00818f 0x19a06bc3ab0441 0x256411d405180a2)))) (q (q (q (w 0x3c624b81e080cf 0x24d208bc12b02b1 0x2c32016c477005a 0x19bc1a482c103aa) (w 0x69401641198776 0xd2c037889b01f6 0x273c11d402d8476 0x3ee615823a80df)) (q (w 0xe62099c9ab0475 0x8ea09bcd3b1172 0x1c411d4149829a 0x59c14c841280e3) (w 0x2342cf83490dba 0x72411d408d81ba 0x54619f8bd4829b 0x161c05681e9043d))) (q (q (w 0x1f4314829904ca 0x260a086370012 0xa6c45c82750301 0xe641df859f0946) (w 0x21fc28680af0692 0x182203ec7b310ca 0x45c4d540ad8152 0xdc43f841178322)) (q (w 0xd5c0978ad482c3 0x60e1b38c2a82cf 0x8ea0ecc9570475 0x17d43c141e99976) (w 0x70411d41ed8f12 0x7d609c82428383 0x69a0e1c1c30475 0x5ce0e381c902e6)))))))) (q (q (q (q (q (q (w 0x1aac23041a78476 0x6e00d88908393 0x7020fbc0070cfd 0xd7405e41c18396) (w 0x10cc09a8434817b 0x17c41a28884826b 0x7ee14b84790aee 0x8ea102c6211719)) (q (w 0xa7c05b4187830e 0x1f9c1ef87ec842b 0x51411d42178fc6 0x86e6e5823a828b) (w 0x8ea10fc5ed0475 0x17dc41442218306 0x30c34f8227803e 0x8ea10bc217077e))) (q (q (w 0xa411d423197f2 0x47e15d811e8053 0x382119c4911b2d 0x58426a40e183ae) (w 0x186a0b0c3c31332 0x37433280af023e 0x30aa08fc3c30cb6 0xa7c073417382e6)) (q (w 0x62e71a818a81cf 0x53e0a7818302e5 0xaa20b9c26b0955 0x244180818384ae) (w 0x53c11d40918476 0x75e1308770829f 0x62a119c2330475 0x8de14d829903a6)))) (q (q (q (w 0x1ca11cc4fb0475 0x256211fc3490dc6 0x674119424f958a 0x8de11b821c8467) (w 0x1daa12cc17f0501 0x9f440742618842 0x99e40688071012 0x6e34d825f0035)) (q (w 0x8ea139c3230621 0x34c11d42798eda 0x143412f823681a7 0x21743d587ed03e2) (w 0x194406e866510ee 0xd6c0b44237877e 0x1bdc719827b0a26 0xa6414d86110db2))) (q (q (w 0x144a0b4c3bf04ea 0x4da0bfc17f0342 0x167c0b4816502ba 0x14420b2c4a300e6) (w 0x1464273830b008a 0x300409c81771a76 0x6c410888071002 0x16ac00e838a808b)) (q (w 0xbbc20684c50282 0x846b7401d8946 0x5ec0bf8629158e 0x1d743a587610946) (w 0xc7a0bbc7630eca 0xb020d0c24d0a3a 0x8ea081c5190206 0x1c0c5fd41c7838e))))) (q (q (q (q (w 0xd0a108c3ab13aa 0x2162126c4b50966 0x23c213dc87b00b6 0x7e213ec23b033a) (w 0x264301427f83a6 0x9fe12d827e8503 0x15520ffc26d03fd 0x129c218404f809e)) (q (w 0x4be1ab8167025e 0xde209bc4dd026d 0x6401d416784de 0x40c477428589e6) (w 0x15414f82570aee 0x643fb8c8715aa 0x5940bf818080ab 0x47c44241038946))) (q (q (w 0xecc472411f90c2 0x1f20bfcab30176 0x5ac41b407d8206 0x5ae1ac865e8207) (w 0x20143ff805b0ff5 0x20dc4f08a648517 0x2943c1428f905e 0x29439b42919116)) (q (w 0x2162052c7470e4e 0xa86406889107a6 0x354c42d839d0905 0xa9644587471072) (w 0x8ea035c06b0475 0x6ec11d41bf837e 0x6260c4823a8377 0x8ea15bc9d30475)))) (q (q (q (w 0x25fc11d42bd9472 0xb0660a823a857f 0x8ea162cc370475 0x348411d42c98f32) (w 0xb366ba823a8597 0x8ea167cd7f0475 0x325411d42d199ca 0xb56645823a85a7)) (q (w 0x8ea16bc65d0475 0x111c11d42db9a52 0xb7e6e8823a85bb 0x8ea170cd550475) (w 0x3b4c11d40c98192 0xb9649d823a85c7 0x8ea179ced50475 0x24f411d42f99d5e))) (q (q (w 0xc16187823a85f7 0x8ea055c0ab0475 0x6c411d43078c3e 0x7ae0f5823a8363) (w 0x8ea184cce30475 0x10c11d430b8dbe 0x6000823a8087 0x8ea0d4c1a90475)) (q (w 0x6bc11d40e181c2 0x3a6074823a835f 0x8ea109c2130475 0x300411d405180a2) (w 0x3c6078823a861f 0x8ea08bc1170475 0x11411d416782ce 0x93e127823a808b)))))) (q (q (q (q (w 0x8ea04ec09d0475 0x754397405580aa 0x199411a814a8477 0x2d0468f414b81ba) (w 0x167a18ac5c30b82 0x12bc2b3423b8476 0x9743a94317896a 0xda11dc23b0633)) (q (w 0xd218fc6ab016e 0x2da013c0271636 0xc863a980358d56 0x167a01ac0350ed5) (w 0x44c0c5432383aa 0x312c14d829902ba 0xeec32b80730b3e 0x7c41df8275062e))) (q (q (w 0x62e07b83f882bb 0x45c09c82bd1465 0x168c0178dd30486 0xa1c07283f90172) (w 0x1724185817d070e 0xeec32b82350d9e 0x8dc43d428783e2 0x73c14c80ac846f)) (q (w 0x1cc089813f0116 0x195c6258dd30b3e 0x9d40f883170776 0x374332827f077e) (w 0x21da056c1510117 0x1b444ff87b300fa 0x9d40f883170786 0x3940e4407d877e)))) (q (w 0x4cc05c81f48393 0x7d6367802d07f2 0x21da11dc23b1011 0x7240fa406d80da) (w 0x8ec0f883bb0cae 0x1c98b92 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351992373368),(1,2332742054721878788405404268511246),(2,9187320822454533054599),(3,16107331696),(4,38091735754146744303198525659444054403482143244294),(7,9335174030109829619916),(9,98967590600843),(10,98967590600851),(11,846820507706404471567714803734),(12,119309226369078),(13,76171477301748375308673079),(14,487333201014085295931335507339718292848680),(15,517963990832963606),(17,3948013102775342137361),(18,114859759901112008570535995),(19,981899081869115527),(20,1035927981665894568),(21,1612415116274950179),(22,14698537099),(25,1139547611097399374),(26,138550948364343),(27,1761304),(28,15906488491),(29,76473745654669071705899190),(30,14362820694),(32,1139537713814962383),(33,1117019163975827576),(34,270913263334214617152110642075950949786053757825925164),(35,139104865878106),(36,1035927981263011974),(37,75264635318065312367788238),(38,1035945575932190859),(39,132505111232683),(40,9150625494890412605555),(41,1035891140911743004),(42,623997044324473744320486662198),(44,131953878499384),(45,103367400792108542871592982),(46,113257818472505),(47,101167351873674),(49,777501304934764180010028122139),(51,127005875323022),(52,428),(53,1171595),(54,1080990362124550243),(55,12684992654),(56,1171591),(57,491576),(58,9150566911254771392526),(59,131953879097456),(60,1139529467410391213),(61,9187564036076602826866),(62,4868347794775600321280525593960503),(63,9187564043226314358960),(64,7583703064),(65,16980508762),(66,9335169526511208890573),(67,14362787926),(68,61146921975065661993044060364001869858),(69,284760364990444686893574971402),(70,297139765346391497843291848738),(71,136355548954673),(72,1085494516273045618),(73,1040449174217523315),(74,544997683292143664),(75,4612167953620597448730),(76,321),(78,968376186748067955),(79,13893189830),(80,96720817753091287584038941),(82,940939013525975979596590833680),(84,1751918947952836614),(85,98967590600846),(86,492747977246135538775141043829911769776183),(87,8389091376),(88,7453281838030795161739),(89,284382826427598206187929266003379983757773406944378909),(90,139104395567159),(91,4026982425),(93,9187577558973267247304),(94,9187514493733734596722),(96,1135009372893020214),(98,14942313110800872046621),(99,102815814008966),(100,102266393952391),(103,113809252499590),(105,981898531509158030),(106,14228750536),(107,1139547610359144655),(108,1121528813869965426),(110,413),(111,896306371617738378730550288463),(112,1085493966584332461),(113,13577348635934461648913),(115,309521281802300121994276331554),(116,9298280541963484414123),(120,8855274925528469307507),(121,14228791503),(125,127005942538390),(127,16174973137),(128,100953792421997814362005518),(129,1117005963258945614),(130,50031738830877),(131,1117024664419123305),(133,8486484122404553154610),(135,138545579401307),(139,69520097636385747455000710),(140,136351656583228),(141,91819019944070),(142,8486340006663701348390),(143,1134970335129985079),(144,16711885004),(145,14905419600110310195234),(146,12483764393),(147,95117554827398),(148,1139547609419358381),(150,9335174029561080242357),(151,5111783787106089062127956420378739),(153,102265722617994),(154,968387732626915470),(155,1049401942277414950),(157,13872514559911175979064),(160,1324087979945549830),(161,1117012562408857627),(162,12282306727),(163,1450044),(164,12282290311),(165,136347830935607),(166,11409866894),(167,127005875159182),(168,13355924648407215857675),(169,4612203994514123972650),(170,132505379938511),(171,8486488680436113793171),(172,1035927981128999046),(174,517970036200505399),(175,132506722140336),(176,594280740135354661853543161968),(178,492749472769627473792103545274663564673058),(179,1121498574078943347),(180,4036603680928788265304912132200573380002644002),(181,2028471242300452216018334853971974),(182,1121528813870080169),(183,1761467),(184,131953878499389),(185,1441218405171699737),(186,828762948294213779),(187,4036922205164978699870208932433886183424327704),(188,569518312498392242719450267763),(189,108203325485551235583762470),(191,61481845719324408449308839558192717922),(192,33801217365467661710479232388333880489371964375074),(193,16912957625),(194,98967590625448),(195,12550774955),(196,11611234443),(197,120410416005267),(198,968388832742522994),(199,113262180548664),(200,102266125508746),(201,1548344),(202,1121516718302814411),(204,1532018),(205,8120639516),(206,1859699),(208,111234531356220838533414989),(210,14832853192),(211,101716906524814),(212,968365739441569938),(213,136904701567183),(214,8043618148897088012343),(215,113811266052235),(216,837770148085891244),(217,886401642377635721902182555727),(218,76171477306276164662591656),(220,7114006583),(221,11879669903),(222,98967590600871),(223,11476983951),(224,93469629595697),(225,11812552870),(226,15235178610),(227,11812520078),(228,8855423557510915579959),(235,100059518009398),(236,127558852591799),(237,12765628834200420999194),(238,7018223798290547864202894191026202),(239,1657452763560927249),(242,1035941726299537547),(244,9799065616),(245,8892172917275649982630),(246,1135043461646278684),(247,117277610963816738579562513),(251,131950657454192),(252,21475295280),(253,1711502563407798378),(255,1121514516997644435),(256,1450040),(258,1121528812595183789),(259,102816619585650),(260,100617327632498),(261,11879637135),(262,56826413423925238221193362),(263,74053569468954403721560179),(264,9298276038363789779086),(265,15503540359),(266,68723436609561),(267,569518312129322200471960215577),(269,127005942538418),(270,175929981108279),(271,136905372598441),(272,127005875413142),(273,136904768585912),(274,199017712181283),(275,846820508149536170096974290966),(276,9187564043223227007144),(277,1121499123834839191),(278,120960776306895),(279,74962293196215708481609896),(280,132502762373262),(281,9150666051476583276659),(283,74962256289190366988255291),(284,837770146072289395),(285,131953878057015),(287,15503646780),(291,139104932765880),(294,208915598712892),(295,8523310095045032722574),(300,11585037196439035723821),(304,9297704011932350480408),(307,76171477301748370812403770),(313,69521278336062067315662890),(314,3449203),(316,113811937222791),(317,6937198172229634782358807857717270),(318,127558852468851),(319,175929444196393),(320,127005874855996),(321,11585073224685896048666),(322,76473745654668518660923446),(323,626470203914013918140998049847),(325,6937153602761000625204830342168598),(327,7505115550092805134704699698167858),(328,7708172398804795323937215912566843),(336,63145348291008883589319002928257589277),(337,1794162),(338,623994323835492708182821527639),(340,16912957496),(344,2515266397298923014271456770277404),(345,103372308143959300899389462),(346,16912982202),(347,102265722724494),(351,119860660584586),(352,1139547061341700269),(353,72845455040316057116434461),(354,102815478538382),(355,856720401243530424248489656346),(356,96768433021074),(357,11812520075),(358,100615448543370),(359,101167352135815),(360,11812397191),(361,12147900559),(362,12550799499),(363,8486484176286797348998),(365,70428415458710186940809350),(366,8892371092702154383475),(367,127008022921399),(368,101167352119462),(369,132503433461929),(370,10335993995),(374,117112149532786),(376,1049465169229775018),(377,12282159242),(379,12027664488512367419398),(380,132503433453707),(381,12550586507),(382,138552290164797),(383,4612231017210392829981),(384,2072690),(385,103372345032980684209872918),(386,9187518997882849386665),(387,16174653579),(388,127008761053319),(389,1035947774955667626),(390,13892976810),(391,102266393952422),(392,8486430078658799058986),(394,7505108117011886765905584742883378),(395,203417369485362),(396,102258474164279),(399,138552895029303),(400,138550947823671),(401,7583760401),(402,3948067152569081397327),(406,1135044009322422387),(407,517964540790104090),(412,1139547609419407541),(414,136903627784342),(417,1711436585663037500),(420,491568),(422,1139545411805708496),(425,138553096355955),(431,1035930176594927674),(432,1657386792259289136),(433,3959816221),(442,48384350666774),(446,9298276019114752237646),(447,1504246261309063182),(452,75264524642109966758838415),(453,463919145969901590),(454,15503646887),(459,68727060520977),(460,424),(465,113254932652091),(468,9298280537014675341427),(471,30790016974870),(477,432),(479,420),(481,416),(487,101167351881842),(492,968387731620257906),(495,4243215057748501389391),(497,6863013045421294633075),(499,1135041810500395123),(503,75264524642109967363121334),(508,13892796566),(509,7859263338288086687922),(510,134705007009907),(511,1116994974383554617),(518,517972787932479526),(530,94016633266226),(531,13577312602188029493265),(545,4612231017761558331496),(549,32989308665882),(553,139101912785034),(556,3288653839),(559,32989308600346),(560,517946946456313882),(562,66527433523256),(563,1657386792393703503),(569,12322888955985366491143),(574,7785363769252576936051),(577,481935193277063238),(583,569518312461471699435135221875),(588,4422095196012588364345445438349427),(594,68723436568618),(597,175925820325917),(600,119852807692343),(612,916145150349553544317935140914),(614,4169428079254035374094),(620,1657386792527716369),(630,1666451723256750181),(632,13282196226605859799080),(638,487322567697236210098364656279447784841295),(641,1080992019110232232),(646,8120623152),(650,109412029908202684592807978),(660,277331515939561726010775109666),(664,72845344643625127272333452),(670,131953946189936),(719,458800),(721,126458401448087),(723,544997684231733304),(731,16644489264),(738,113813212414094),(748,1121499123901980838),(756,12550758539),(763,846820508149126327687409426454),(768,175929980952593),(769,1441278886633414716),(771,8486466158039661658246),(772,14315123789751604543522),(776,15089887040847405711394),(779,136905372541104),(780,3547451),(781,175930249535544),(784,16174686381),(786,11812552846),(787,1035927977571672118),(790,14794739135668052885538),(794,3186983),(796,3187015),(807,11812552719),(808,3449143),(811,3547447),(820,21475328048),(823,3547457),(824,827016490278295077662042480654),(828,1035908187906162790),(831,1080944184179867760),(838,136351924568121),(839,3514703),(848,1441220608355950647),(849,3514711),(853,16912957501),(855,3514715),(857,80273610948714),(862,12618036865563303231567),(863,132505044082827),(868,8855473096552094556231),(869,1139547611097522381),(871,1695887),(872,3416427),(873,13960339654),(884,16644489393),(892,7261716725888061932480330596040783),(896,114363102052491),(899,4612231017210325631005),(900,972895731307700371),(905,13893034119),(907,8855486620552029077654),(908,138553900974141),(916,1121528813870252205),(922,62126366629905),(953,856689267750810177992959418397),(966,80273879416966),(974,927821796849270862),(975,7584170033),(978,981864992377716826),(1099,196819561537571),(1103,1121528813870096557),(1104,12765664862997775466522),(1116,3481959),(1130,131948912025659),(1135,118209782169742),(1136,1396182408629731366),(1140,132506722082992),(1146,963850593868234838),(1147,100065155334198),(1150,3481935),(1177,824241204979908742),(1180,102814740168794),(1186,1139547611097399480),(1198,8486484121853924925523),(1201,126456320278589),(1205,16912302141),(1210,102816686727315),(1212,3481969),(1216,981898531508961418),(1230,136346555850807),(1239,16643465271),(1251,75264524642109967228846280),(1253,3481963),(1263,9298244502169805258924),(1265,132505916866767),(1275,8486470663288824971398),(1279,3449191),(1305,16644489273),(1306,136903694032953),(1346,175930249510941),(1347,7505387856700126030729720984199195),(1374,136903963369680),(1379,13208413754460270772294),(1380,116010826260627),(1384,8560329705974331457736),(1387,111829881547431942942285874),(1389,12618550336945597931607),(1392,7302553858654636807934968194465862),(1397,131955691233486),(1431,842273746773524627),(1459,13318999609771288756258),(1480,1121523315976560841),(1487,1139547610493149365),(1494,136903627743435),(1518,100616790794378),(1533,132505044336782),(1570,111829918476942290041921591),(1573,11437499272096421175334),(1588,100615448510550),(1589,117659959222411),(1590,824243403734728790),(1602,1035947225669755014),(1608,1135039612819210412),(1613,8523413693231168536710),(1623,9150634525731381903510),(1645,56826413423925238221193367),(1653,13577348635934797389872),(1654,138554640228553),(1659,12765628834750780792858),(1667,1117010367546597430),(1671,1116993322700849286),(1675,120407731691654),(1686,1135044011469701289),(1693,13208386729564038815782),(1700,76171477306276163790143656),(1701,13208337187767973437478),(1710,569518312424582741825109966982),(1714,9150666051479267508390),(1790,12322888959833724805134),(1799,8523413693231168536719),(1803,1080977168656080974),(1810,1035948325181448397),(1812,1657386792259280913),(1817,921139219441970303187357696050),(1818,10884029392041627942946),(1824,539769061058762446553242501160),(1840,1135039061318017102),(1852,119310837670039),(1855,1040455771018895529),(1866,1035947767908229147),(1867,842273747645841542),(1868,1080930438539321431),(1869,1035945570160394329),(1887,986406528176316550),(1890,1116995522328051832),(1892,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457762 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7d643e83970e79 0x8d4147801b0159 0x128c2b583c30da2 0x2b60f883bf04ea) (w 0x1dac0a8825d0115 0x15ac1e186d11072 0x7c41df82750946 0x85404080ae851f)) (q (w 0x72408f81f5051e 0x1d920e4c23b0b92 0x17240e4888b042a 0xa1c11d41c98476) (w 0xc2c2128034850f 0x7c40e48235050e 0x113402542878476 0xa3e4ce81ac8097))) (q (q (w 0x113418a82570359 0x16c0618762835b 0x214c14781ad010e 0x1a8c11a883110ea) (w 0xefc13a81f100d2 0xc6c0a882f68187 0x2b1c2d3808b027e 0x1bcc719825f02f6)) (q (w 0x27fc304862d0c72 0x9fc18b83c30da2 0x128c2b580dd0cca 0xa640f883bf04ea) (w 0x14543cd413f8536 0x118208ac1150f46 0x374332821d00c6 0x18e0f883bb0c32)))) (q (q (q (w 0x102c56b86f90991 0x8dc08a8063027e 0xefc13a89ff046a 0x4560f883c30da2) (w 0x2b5c0a884b10115 0x15dc02580870992 0x128c2b585670766 0x1b441df8275046a)) (q (w 0x1d82025c1f10786 0x454025815d04ba 0x8ec14385d50186 0x5c410e408b8392) (w 0x1754045887f00fa 0x1f611d80dd0cca 0x22e11a80ad046d 0x47c045804b03e9))) (q (q (w 0x8ec03e81c9050e 0x12c18f81608097 0x12e11a81c900fa 0x20c443a84cd0e7d) (w 0x12fc4d7815c80fb 0x171456d80408117 0x1b3c07980d5010e 0x2b60ce8b910356)) (q (w 0x1d943ab8e290e49 0x31142bb85bf09ba 0x20c0568037010e 0x95c12e808b048e) (w 0x1a8c13a823b02ba 0x37403483bf0dba 0x2b602584bf046a 0x1894040806b03ed))))) (q (q (q (q (w 0x12940e5817d0612 0x57412e876b015e 0x12fc0ce823b03e2 0x222025c0ad0096) (w 0xc02044c51b055a 0x6c15440ad8096 0x39a00dc0ad046a 0x9343b187650e96)) (q (w 0x374385829f042a 0x1694056823b006a 0xfe200dc04b0036 0x33da025c6cf056e) (w 0xdfc076839b018a 0x1fec2e4833f0ffe 0x644312830d00ca 0x1d4c05f80a9007e))) (q (q (w 0x74415886090246 0x9040f981e70e5e 0x67c1878139047a 0x195c34786af0396) (w 0xeec034850d00e6 0x1e4c00d80b50baa 0xffc40688071002 0x72c187403f846a)) (q (w 0x238428680a98272 0x128c0c08164815b 0x2b444187bb10f6 0x175429d80630536) (w 0x27fc1dd8657016a 0x9d418b83c30da2 0x6c01f81f1077e 0xfe180803f0116)))) (q (q (q (w 0x8f40ad81e70561 0xc3c064813902b2 0x1cc2cf81cb033e 0x1e4c05a85d5046a) (w 0xeec32b801b1002 0xc745b384f08117 0x56408e8d3b02b6 0x72c18780c90272)) (q (w 0x1cc2cf82ab054e 0x1e4c2d280b50a76 0x27fc40288071002 0x6c01f8301077e) (w 0x9640c040ad846a 0x312c054859e817f 0x6c1dd8657016a 0x128c0b480be8153))) (q (q (w 0x1b444ff83bb0c32 0x9d40f883170786 0x1d8405ac25b077e 0xfc2d285d50a76) (w 0x2fe054825d0036 0x22e18c80ad0115 0x11344a240a98152 0x103420c8242815b)) (q (w 0x2fc0898ec90f56 0x8d405680870372 0x9d41dd86570036 0x7c40548257077e) (w 0x22e180803f0116 0x13cc36581210075 0xfc00d82350116 0x1efc05a887c8077)))))) (q (q (q (q (q (w 0x5f46968028807f 0xfc05784a50396 0x5743df8164807f 0x1b4406e86650c36) (w 0x9d40f883170786 0x87201fc03f077e 0xec190408b8d56 0xfe2d2803e8153)) (q (w 0xec031829f0069 0x2a40f8811f007e 0x6c01d853b046a 0x87c0278028807f) (w 0xd601d80348053 0xe541d583250ead 0x21c3b087630eb6 0x1da401b82a30052))) (q (q (w 0x1a8410a80af0396 0xfc00d8235006a 0xfe05480dd0cca 0x374332808b1019) (w 0xd601a814b0076 0x1fc0af844d07dd 0x2bc3b5404f89e6 0x72c2cf825d0ea6)) (q (w 0x8d40ce804f00c7 0x6c01d803f006a 0x3640318c90809f 0xd4279803b009e) (w 0x34a00dc01b007e 0xd6099809f0696 0x228201dc1170091 0x9d403486af150e)))) (q (q (q (w 0xef41e186d1077e 0x22143cf80ae807f 0xb340c5878c809f 0xd4c031c6cf005a) (w 0x22e0d781b080ff 0x2024397868d0645 0x2a60ea872c813f 0x1fc4056c77106c6)) (q (w 0x22a057c01b0fbe 0x2d609084530252 0x2d416c8bad0625 0x35c0558391071e) (w 0xcf205ac279025a 0x29a05fc0cb07ae 0x88c20382450492 0x8b419685030176))) (q (q (w 0x11d4238846d093e 0x2fc3038e25032a 0xd4c01681330f1a 0x29e0b38279016a) (w 0xa740b9808f0691 0x27c09c82e700a6 0x34401b804b026a 0x1b3c05383bb0cde)) (q (w 0x25446a4037815e 0x7c1ca83490286 0xb9c04186d31142 0x27c05c81cb0566) (w 0x13402b83f9061a 0xf430382d7066a 0x1a8c13c8063006e 0x1b3c05380690d5e))))) (q (q (q (q (w 0x9ac0bb401f815e 0xa841a4816304ca 0x1aac0f6826700e6 0x1c2c4ff86d1003e) (w 0xefc1e186190d5e 0x29c1dd806901ba 0x9e400d86cf00c6 0x35744c0401f815e)) (q (w 0x33c0c68700806f 0xc32025c3d901a2 0x181c16b8057028e 0x1b3c03186ab0096) (w 0x2bc13c801f0602 0x1f7c51981d6803f 0x2a41a4404b8036 0x71410d404d8fe2))) (q (q (w 0x3c40f08e7f024a 0x53409981c70312 0x7c057838d0d9e 0x170c09c8136803f) (w 0x30401682570266 0x64025803306a6 0x1fb43f7801f06ee 0xea016c01b0d9e)) (q (w 0xc2c1d586bf004e 0x7c367802d0546 0x1042368352804f 0x1b3c1d58bfb13c6) (w 0x9c00d801f0032 0x1dc419a82c2804f 0x1f9c3fb83ab17f6 0x9c36782a30602)))) (q (q (q (w 0x9e00f801b0fbe 0x8c416d8b9f0379 0xdc6428057006a 0x7c2e482790c0e) (w 0xd1c0ff8932805b 0x8141c785a30156 0x3c22483a50b8a 0x3e13c801f005a)) (q (w 0x168c2a885eb13c5 0xd4417c8701045e 0xeac5fd86d3010a 0x9c00f827900c6) (w 0x9e403f402d8d9e 0xca016c027005a 0x59c0318353001e 0xddc367802d0e26))) (q (q (w 0x22a007c027003e 0x7c17c80130c42 0xce17680bc805b 0x554102821f0029) (w 0xa8c03d82090066 0x7c18082108067 0x1ec01640358d9e 0x1c4c01982a3019e)) (q (w 0x9c00f800f006a 0x53435f8132801f 0x7c007838d0d9e 0x864044400f804e) (w 0x55c75f81a8803f 0xf8c1c6848f01a2 0x9e007809d01a2 0x53c038806b1265))))))) (q (q (q (q (q (q (w 0xce18087f6805b 0xd60078157004d 0x110a01dc457008d 0x6cc1be88391c2e) (w 0x1061cc88b909be 0x1043a283971121 0x27c01d81f5009e 0x12c01a803d001e)) (q (w 0x12ac0ea87268077 0x2b2412b809f0b3e 0x27406889f7091e 0xec1dd866f0096) (w 0x38c3974041801e 0x3c40687fb100a 0xd0417a8008808f 0x2b1c0d081a30742))) (q (q (w 0x33ac1a48361007e 0x75430084a302f6 0x6c39988311052 0x272c4bc83c3001e) (w 0x137c44b83bb0cde 0x119a004c3991172 0x25e426f80090366 0x1e1a004c3991172)) (q (w 0x243a281d506c6 0x7544b183488013 0x24029c73d007f 0x261cc8979008e) (w 0x5e4148103002d 0xbbc13d8e9b0bed 0x2200bc2b3002e 0x9d4020803d09da)))) (q (q (q (w 0x19fa004c03b077e 0x1c16581c700e2 0x167c12b82528077 0xe2a020c03b0396) (w 0x4e402080b91d32 0xf4364887f081a 0x3c419804b006a 0x11e004888910ee)) (q (w 0x9c01e8e9907bd 0x21dc444804710aa 0x12c00480071066 0x20c1964009801e) (w 0x9d4226817f093e 0x17243554047877e 0x18e129825700e6 0x11e424580250fed))) (q (q (w 0x37402386650e16 0x113401a87df0c4e 0x115c004800f0036 0x68c1318e34808f) (w 0x13642cf83490282 0x1cbc0ea839d08e6 0xd7c26284e30ea6 0x20043fd82ef023a)) (q (w 0x25e4007801b0f26 0x1fe1cc88b911fa 0x1ccc0ea83a30691 0x14fc0594083801e) (w 0x1ce4393874709c2 0x74c0e781d5098a 0x1aac02783490946 0x20c01582ef0b92))))) (q (q (q (q (w 0x272c45c803d00fe 0x11c06e870b0732 0x2b43ef404780a6 0x16c3ce40538036) (w 0x7ec0db407f8f4a 0xd3420681bf00c2 0x4e446f82d9157a 0x16f4173832700f2)) (q (w 0xea423e80a302f2 0x1c2419e87170866 0x34400881ff002a 0x374385844d004e) (w 0x167a030c167001e 0x7547148437146a 0x1fec3ff872f07be 0x1e606e86dd001e))) (q (q (w 0x282042c0cd0471 0x22639b8727053a 0x137412b820f0b7d 0x1334714859f00ca) (w 0x1b74332808903aa 0x22e03c808301ba 0x16c3bd87350e6d 0x1e4041808b0172)) (q (w 0x1a8c0298061007a 0x14e023800900d2 0x1fb4068803f0111 0xeec33788050036) (w 0x21d41748482807f 0x1cf40ea839d011a 0x20142d2803f007a 0x2144007882f0f56)))) (q (q (q (w 0xfe004804700a6 0xdd421b80770b85 0x4e426e80410172 0x21fc036840d098a) (w 0xe6401e88b90d92 0x1fc40038877004e 0x3c00d8009007e 0x29201fc2a30013)) (q (w 0x1aac027866903aa 0x1c2c1dd86190cde 0x1cbc03486af01ba 0xa4443f404183aa) (w 0xd24020880910aa 0xfc00483010d56 0x37438583bb0c32 0x8cc004c0690d5e))) (q (q (w 0x1aac140403f8096 0x12c004803f0602 0x1d941358058807f 0x3ea01fc03f1112) (w 0x95c0ec85c31cf2 0x754213859f09ba 0x25e400787fb0e5e 0x77c13e40418732)) (q (w 0xe644bc80830e4e 0x3743328603053a 0x11c18086aa808f 0x37433286030082) (w 0x10600480af007e 0xadc12780b103c1 0x34433f830500d6 0x1c01d802d019a)))))) (q (q (q (q (q (w 0xfc057838d0082 0x2012004c009001e 0xb600787fb1a96 0xa1201dc8e90445) (w 0x24279801b04fa 0x6c02a87de807f 0x13cc13e803f0012 0xc1c6a4403f8012)) (q (w 0x1c40c8814c8083 0x1d8a005c00b0292 0x11e403878102e6 0xd0c242801d0a51) (w 0x7342bc82ff0c6a 0x1c943b5803d03de 0x1d743b0874b0eae 0x9ac346819b006a))) (q (q (w 0xd2411f826504d2 0x22e42e486ab00e6 0x3741cc86650e16 0x12c29d800f0036) (w 0xe6c6fe401d8012 0x128c2068ae108b2 0xf417786cd1106 0x98c01a887b0c22)) (q (w 0x23f445c81d1039a 0xe641b18073047e 0x20dc3dd886d0a76 0xa743b48745001e) (w 0x2034004804b0f0e 0x734022401d803a 0x20141af859f0396 0x22e4004872f0d1a)))) (q (q (q (w 0x155a01ac3991396 0x49407f820b195e 0xf3423e80a318da 0x9c4fb80111592) (w 0x24007840b01a2 0x3c02e818e8023 0x1dec22083de808b 0x1cc25589630e92)) (q (w 0x13e02280dd0cca 0x9ac0cd87730eb5 0xd4008803d009e 0x199402382c10016) (w 0x37403486af008a 0xd4c00e804b0012 0x88413b400b803a 0xb7427b80d105be))) (q (q (w 0x12c004800b04fa 0xc1cd80c48017 0x193c091888300ea 0x5f40cb81cb02c6) (w 0xa0c08283630956 0x50c3c386650c32 0x203443d80dd0776 0x3c41b87bb10da)) (q (w 0x2c3a2801d10b2 0x1e1c14e823e8007 0x12c005880d0006 0x2e08d83e28007) (w 0x1d5c3ad805b0ec1 0x1a435182268023 0x84175816a803b 0x15942628517004a))))) (q (q (q (q (w 0x189c3f787f7098e 0x117c3f380eb0b92 0x1374178817d020a 0x9d42e085c30aee) (w 0x199438588b91396 0xe641df81cb04ae 0x1fb41a4807301ba 0x643b8803f053a)) (q (w 0x1f7c3c787e90fc6 0xf8a00cc00f0036 0x640428d1701ee 0x3fc10240218006) (w 0x11340ff8709002a 0x640b38009004e 0x34ec41840258006 0xb8401d813909ba))) (q (q (w 0x63c1a482570396 0x3c3fd882f0746 0xe6445c80090032 0xdac29840278006) (w 0x2b240d28477069e 0x95c0df861702ea 0xd2403980630396 0x8417281110016)) (q (w 0xad40428167001e 0x6400485c90d56 0xfec07f400b8006 0xe402b855508ee) (w 0x185c312824b034a 0x9b41a481cb05c2 0x42408683070156 0xad4355800b05e6)))) (q (q (q (w 0x59c004800f0b92 0x3a52005c0030032 0x78c016844b1a96 0xec128813909ba) (w 0x1cc0e5825705c2 0x2400c86ab0692 0xc1cc88b9007a 0x860058027004a)) (q (w 0xf7c17780db0045 0x20141458753100e 0x1a8c007872f0ffe 0x5943c0402380d2) (w 0x272c06e86650956 0x157435e402d8732 0x78c21b84cb0216 0x94c12889450272))) (q (q (w 0x14ec177802d04ae 0xac03486a30b4a 0xae2ea83991172 0x3a544ae81db10e9) (w 0x84011802b10a2 0x1abc01e80190012 0x2c276802700d2 0x9400183bf04ea)) (q (w 0x92408681a68043 0x10dc1a98339128a 0x2c01080b90bee 0x6403486a3004e) (w 0x9401e80030012 0xa8c001c003007e 0x17c0a280408017 0x72c12b82e1079e)))))))) (q (q (q (q (q (q (w 0xc04355834900e6 0x66001804b0012 0x1dc407780970065 0x1f8c00587e70fde) (w 0xc007801b0fbe 0x6400180908017 0x4a007c00b0012 0x17a009c30705f2)) (q (w 0x1ec0098183079e 0xc00582a30602 0x4ea001c009001e 0x220c4428107133a) (w 0x2606e86fb0fde 0xa005c5d10005 0x80c001400f83fa 0x6e07e80028033))) (q (q (w 0xa010c0f90005 0xa4c0014023851a 0x9e07a8002804b 0xa015c5cb0005) (w 0x664001402d852a 0xd610380028067 0xa01cc1870005 0xa24001403b8bd2)) (q (w 0xfe49c8002807b 0xa020cb2f0005 0x336c0014045858a 0x12e16a8002808f) (w 0xa027c2fb0005 0x3b14001405392ea 0x15e0b6800280ab 0xa02cc53d0005)))) (q (q (q (w 0x8ac001405d8bb2 0x18e0f5800280c3 0xa036c1e50005 0x400140438086) (w 0x1d606380028003 0xa03bc0e10005 0x144001407982de 0x1ee049800280a3)) (q (w 0xa041ce970005 0x8340014005800a 0x9bc0a2805c8007 0x1f9c28a87e2810b) (w 0x398418840898fda 0x1dc1788c908117 0x614136805c811b 0x1760428039037e))) (q (q (w 0x1601c800500e9 0xc4017804507f1 0x1b3c03682bf006e 0x11603c800b0063) (w 0x21606680710221 0xfe415f802f006d 0xbe03c86cf00da 0x20a01bc07f0cf1)) (q (w 0x442036c061009e 0x17601d805d17ba 0xd22029c05300bd 0x72c02fc02d052e) (w 0x12e027804b00c2 0x18603c871305ad 0x214442d815310a5 0xabc334407f90aa))))) (q (q (q (q (w 0x1fba047c7710fee 0x26404740898112 0x24e12e81f88123 0x7b2018c0790061) (w 0xac00482a5150a 0x19bc01880871466 0x2600580790776 0x25635984fd0f39)) (q (w 0x1cc032810105f9 0x1a434780b90222 0x72c4ef849e812f 0x5c04b85b7072a) (w 0xac03b80871466 0x1e401880690d46 0x94374808c802f 0x28cc13040258056))) (q (q (w 0x7405c81110002 0x9400b8437042e 0x21c01880090056 0x19fa004c0790016) (w 0x7a43ce8679099a 0xca00bc06500e2 0x2c01740098012 0x1e4635804e804b)) (q (w 0x72c0498090805f 0x1e3405c82d10022 0x1a435180870222 0x9400583bb0cde) (w 0x5c018c02f00f2 0x9403c8087005e 0x16c38c40178056 0x22403f808b016e)))) (q (q (q (w 0x12405c817d0022 0x272c03486a30222 0xbe03c80870732 0x19bc05b80810cd1) (w 0x37c338405b8776 0x13203fc71905fa 0xa9403f805b80b6 0x1c017806500fa)) (q (w 0x1a3c0158017001a 0x2c1cc89cb00d2 0xcc03c8087004a 0x1d415c8002802f) (w 0xac0188032805f 0x1c4169802e8063 0xac00b80770062 0x216c2908e40805f))) (q (q (w 0x9cc0f3813d033e 0xebc120859f0a2a 0x9744b5871905fa 0x22421f843b016e) (w 0x2e40be801d0022 0x1a8c04381110092 0x272c1dd865700d2 0x1d5a008c0790732)) (q (w 0x17a00ec2fd016e 0x540e581bb0032 0x5603b821f0052 0xe54080801d11ed) (w 0x340088065002a 0x5c019802b005e 0x9400580690d1e 0x43a004c00900f2)))))) (q (q (q (q (q (w 0x3619788a10676 0x216c3bd84b11509 0x1abc00e800d0023 0xac1dd866f00d2) (w 0x1abc0728087058e 0x2400d804500d2 0x46a004c03300f2 0x72c0da400d8292)) (q (w 0x10200ac2970692 0x2f7403a8111037e 0x5e00480850076 0x1cc334826b0101) (w 0x19bc02c802d052e 0x5c02180090776 0x1ac125814c8033 0x5c00c8083009e))) (q (q (w 0x71a00cc009010a 0xb3c03882570402 0x340118075003b 0x64011c021004e) (w 0x6c03040258012 0x25447a401b8042 0xa6013802100aa 0x6c01480710299)) (q (w 0x16403c83991172 0xd400e8d0e8053 0x9c00680250052 0x6600480190042) (w 0xb8c01580150059 0x560048019002e 0x5400780130105 0x3e00c8009010a)))) (q (q (q (w 0x23d2009c0090046 0x18c00e803f03ba 0x6c03486af0026 0x3940108027001a) (w 0x2400c8033001e 0x95c029400f80f2 0xb414b80730096 0x4e004800f00ba)) (q (w 0x4c007806d0011 0x31a2009c009010a 0x5605c80cd006e 0x20c2cf80710381) (w 0x1a4351801504aa 0x14c002800d04ae 0x4c01080270036 0x24007800b0066))) (q (q (w 0x1fc410e8888800b 0x1cb40ea87068013 0xb22006c7f70fce 0x271c09780470136) (w 0x1884118832d0712 0x15c1148729113e 0xac019819d01d2 0x144019400f800a)) (q (w 0x5600280390027 0x11a00bc1310025 0x6636783f900de 0x37433281190011) (w 0x411e800c8013 0x78c00381111466 0xa5c0168003008e 0x19446b281390012))))) (q (q (q (q (w 0x4ac0ce800b077e 0x1e403d802b03da 0x5c0198005002a 0x84c0934009800a) (w 0x9c01080050072 0x140048013001b 0x17041fe849e8013 0x12c2009caeb08a2)) (q (w 0x170405c82410606 0x9c400983e70932 0x1bc026806b024e 0x4e40058297007a) (w 0x1a4351819d1936 0x84c00c83bf0ca2 0xe400680090056 0x1e403d81310256))) (q (q (w 0x8f43964013800a 0x1daa00ac2bb03aa 0x4412e8225003e 0xbf400a808f0b3e) (w 0x78c003805b12d6 0x1944009802d0006 0x4e433286dd1396 0x326c06e8399077e)) (q (w 0x169425f819d0016 0x6410980090056 0x1ec0988039001a 0xe019800500f2) (w 0x8f426e8d0708c9 0x64c01681e315a2 0xeec32b8ced1466 0x4c400c819d0056)))) (q (q (w 0x70c09c82310002 0x1e403d80390c42 0x1ec098800d001e 0xcc0018079000a) (w 0x1b3c0ce8e0e8003 0x1e403d803900ce 0xcc0028001071a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h61 h79 h80 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4057,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1265,(R u98 Z2158 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z378 u16 16),(R Z4159 u117 117),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1469 u31 31) u61 61),Z2339,Z3644⟩,⟨Z678,Z1780,Z2693,Z3861⟩,⟨Z1043,(R Z1983 u55 55),Z2972,(R (R Z3956 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3439⟩,⟨(R u65 Z449 65),Z1506,Z2488,Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2761,Z3885⟩,⟨(R u18 Z1089 18),Z2030,Z3016,Z3996⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4118,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1366 u31 31) u59 59),Z2233,Z3528⟩,⟨Z521,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2597,Z3789⟩,⟨(R Z938 u23 23),Z1872,Z2878,(R Z3914 u72 72)⟩,⟨(R Z1176 u95 95),Z2080,(R (R Z3120 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z4143 u117 117),(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,Z1404,(R Z2300 u61 61),Z3602⟩,⟨(R Z590 u16 16),(R u98 Z1740 98),Z2653,Z3828⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z2922,(R Z3934 u76 76)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z2115 u97 97),(R Z3200 u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1277,Z2166,Z3319⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u125 Z1480 125),(R u112 Z2357 112),Z3682⟩,⟨(R u80 (R u79 Z751 79) 80),Z1791,Z2706,Z3868⟩,⟨Z1052,Z1991,Z2989,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1325 82),Z2205,Z3488⟩,⟨Z459,(R u32 Z1513 32),(R (R Z2537 u97 97) u117 117),Z3735⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2776,(R Z3899 u72 72)⟩,⟨(R u82 Z1103 82),Z2043,Z3086,Z4004⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4122,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1375,Z2252,Z3561⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3795⟩,⟨Z951,Z1887,(R Z2884 u55 55),(R (R Z3918 u76 76) u78 78)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2091,(R u127 (R u125 Z3153 125) 127),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z307,Z4147,Z307,Z307⟩,(R u32 Z1412 32),(R u125 Z2308 125),Z3616⟩,⟨Z625,Z1751,Z2664,Z3833⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),(R Z3938 u76 76)⟩,⟨Z1241,(R u34 Z2125 34),(R u125 Z3210 125),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1288,Z2174,Z3328⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u125 Z1492 125),(R Z2380 u78 78),Z3688⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨(R Z1074 u117 117),(R (R Z2009 u111 111) u119 119),Z2995,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4109 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z472,Z1525,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2795,(R Z3904 u72 72)⟩,⟨(R u82 Z1114 82),(R Z2060 u72 72),(R Z3094 u59 59),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2261 112),Z3575⟩,⟨(R u79 Z557 79),(R u34 Z1714 34),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨Z962,(R (R Z1903 u97 97) u117 117),(R (R Z2906 u119 119) u128 128),(R Z3923 u76 76)⟩,⟨(R u32 Z1199 32),Z2097,(R u127 (R u125 Z3166 125) 127),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4151,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1441 u76 76) u96 96),(R u125 Z2319 125),Z3620⟩,⟨Z637,Z1764,Z2673,Z3840⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R u125 Z2956 125),(R Z3944 u78 78)⟩,⟨Z1248,(R u34 Z2134 34),Z3222,Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u18 Z1299 18),Z2185,Z3339⟩,⟨(R u65 Z441 65),(R u32 Z1501 32),(R u112 (R u80 Z2474 80) 112),Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),Z2753,Z3881⟩,⟨(R u18 Z1081 18),Z2017,Z3004,Z3991⟩⟩,⟨⟨⟨Z159,Z4113,Z159,Z159⟩,Z1349,Z2226,Z3510⟩,⟨Z512,(R (R Z1552 u78 78) u96 96),(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨Z917,Z1860,(R Z2804 u117 117),(R Z3910 u72 72)⟩,⟨Z1156,Z2070,Z3113,Z4012⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,(R u32 Z1395 32),Z2277,Z3589⟩,⟨Z569,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨Z967,(R u34 Z1910 34),(R Z2911 u128 128),(R Z3929 u76 76)⟩,⟨Z1215,Z2106,Z3195,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4155,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1447,Z2329,Z3637⟩,⟨(R u79 Z658 79),Z1770,Z2681,Z3854⟩,⟨(R u82 Z1010 82),Z1960,Z2966,(R Z3950 u78 78)⟩,⟨Z1259,(R u98 Z2151 98),(R u63 Z3265 63),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4058,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1267,(R u98 Z2160 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z406,(R Z4160 u117 117),Z406,Z406⟩,(R (R Z1470 u31 31) u61 61),Z2348,Z3658⟩,⟨(R Z692 u16 16),Z1781,Z2696,Z3862⟩,⟨(R Z1044 u23 23),(R Z1984 u55 55),Z2977,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3451⟩,⟨(R u65 Z450 65),Z1507,Z2499,Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2762,Z3886⟩,⟨(R u18 Z1094 18),(R u112 Z2039 112),Z3017,Z3997⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4119 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1367 u31 31) u59 59),Z2239,Z3553⟩,⟨Z522,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2610,Z3791⟩,⟨(R Z940 u23 23),Z1874,(R Z2880 u55 55),(R Z3915 u72 72)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2083,(R (R Z3122 u123 123) u128 128),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R Z4144 u117 117),(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R u32 Z1406 32),(R Z2301 u61 61),Z3613⟩,⟨(R Z591 u16 16),(R u98 Z1742 98),Z2654,Z3829⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),Z2932,(R (R Z3935 u76 76) u117 117)⟩,⟨Z1235,(R Z2116 u97 97),(R Z3201 u61 61),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1282,Z2170,Z3324⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u125 Z1482 125),(R u112 Z2358 112),Z3683⟩,⟨(R u80 (R u79 Z752 79) 80),Z1792,Z2707,Z3873⟩,⟨Z1063,Z1997,Z2991,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1328 82),Z2211,Z3489⟩,⟨Z460,(R u32 Z1514 32),(R (R Z2539 u97 97) u117 117),Z3737⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2779,(R (R Z3900 u23 23) u72 72)⟩,⟨(R u82 Z1107 82),(R u112 Z2045 112),Z3091,Z4005⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4123,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1381,(R u112 Z2254 112),Z3564⟩,⟨Z554,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z952,Z1893,Z2897,(R Z3920 u76 76)⟩,⟨Z1182,Z2093,(R u127 (R u125 Z3154 125) 127),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4148,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u32 Z1413 32),Z2309,Z3617⟩,⟨Z626,Z1752,Z2665,Z3835⟩,⟨Z995,(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),(R Z3939 u76 76)⟩,⟨Z1242,(R u34 Z2128 34),(R u125 Z3211 125),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1290 18),Z2175,Z3333⟩,⟨(R u65 Z434 65),(R u125 Z1493 125),(R u63 Z2394 63),Z3697⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R Z1075 u117 117),(R (R Z2010 u111 111) u119 119),Z2997,Z3985⟩⟩,⟨⟨⟨Z139,Z4110,Z139,Z139⟩,Z1337,(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R (R Z1547 u78 78) u96 96),(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨(R u82 Z912 82),Z1850,(R Z2800 u117 117),(R Z3906 u72 72)⟩,⟨(R u82 Z1115 82),Z2064,(R Z3096 u59 59),Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4128 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2266 112),Z3577⟩,⟨Z558,(R u34 Z1715 34),(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨Z963,(R (R Z1904 u97 97) u117 117),(R (R Z2907 u119 119) u128 128),(R Z3924 u76 76)⟩,⟨(R u32 Z1200 32),Z2100,(R u125 (R Z3175 u117 117) 125),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4152,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1443 u76 76) u96 96),(R u125 Z2321 125),Z3632⟩,⟨Z638,Z1765,Z2678,Z3847⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R u125 Z2957 125),(R Z3945 u78 78)⟩,⟨Z1251,(R u34 Z2137 34),(R Z3229 u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3341⟩,⟨(R u65 Z443 65),(R u32 Z1502 32),(R u112 (R u80 Z2476 80) 112),Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2755,Z3882⟩,⟨(R u18 Z1082 18),Z2018,Z3007,Z3993⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4114,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1355,Z2227,Z3517⟩,⟨Z515,(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨Z925,Z1866,Z2859,(R Z3911 u72 72)⟩,⟨Z1158,Z2074,Z3117,Z4013⟩⟩,⟨⟨⟨Z249,Z4132,Z249,Z249⟩,(R u32 Z1399 32),Z2281,Z3591⟩,⟨Z575,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨Z970,(R u34 Z1911 34),Z2912,(R Z3930 u76 76)⟩,⟨(R (R Z1229 u72 72) u96 96),(R Z2111 u97 97),Z3197,(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z360,Z4156,Z360,Z360⟩,Z1452,Z2336,Z3639⟩,⟨(R u79 Z659 79),Z1777,Z2682,Z3858⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z2968,(R Z3951 u78 78)⟩,⟨Z1260,(R u98 Z2152 98),(R u63 Z3266 63),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4059,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1273,(R u98 Z2161 98),Z3317⟩,⟨⟨(R u1 Z414 1),(R Z4161 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1471 u31 31) u61 61),Z2349,Z3670⟩,⟨(R Z694 u16 16),Z1789,Z2697,Z3864⟩,⟨(R Z1046 u23 23),Z1985,Z2978,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1322 82),Z2198,Z3452⟩,⟨(R u65 Z452 65),Z1510,Z2511,Z3724⟩,⟨(R u82 Z901 82),Z1824,Z2767,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u18 Z1095 18),Z2040,Z3071,Z3998⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4120,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1369,Z2243,Z3555⟩,⟨Z532,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨Z948,Z1880,(R Z2881 u55 55),(R Z3916 u72 72)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2086,(R Z3123 u128 128),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,(R u32 Z1407 32),(R Z2302 u61 61),Z3614⟩,⟨Z618,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3830⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),(R Z3936 u76 76)⟩,⟨Z1236,Z2117,(R u125 Z3208 125),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1285,Z2171,Z3325⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1490,(R u112 Z2367 112),Z3684⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1793 u97 97),Z2710,Z3874⟩,⟨(R Z1071 u117 117),(R (R Z2005 u111 111) u119 119),Z2992,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨Z469,(R u32 Z1515 32),Z2541,Z3738⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2793,(R Z3901 u72 72)⟩,⟨(R u82 Z1109 82),(R u112 Z2051 112),(R Z3092 u59 59),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4125,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1388 u95 95),(R u112 Z2255 112),Z3572⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1668 1) 34),Z2623,Z3800⟩,⟨Z960,(R (R Z1899 u97 97) u117 117),Z2898,(R Z3921 u76 76)⟩,⟨(R u32 Z1196 32),Z2094,(R u127 (R u125 Z3162 125) 127),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4149,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1424,(R u125 Z2310 125),Z3618⟩,⟨Z627,Z1753,Z2670,Z3837⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R u125 Z2944 125),(R Z3942 u78 78)⟩,⟨Z1245,(R u34 Z2131 34),(R u125 Z3212 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1296 18),Z2179,Z3335⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),(R u63 Z2396 63),Z3703⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1798 u97 97),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨Z1076,Z2011,Z3001,Z3986⟩⟩,⟨⟨⟨Z146,Z4111,Z146,Z146⟩,Z1341,(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R Z1549 u78 78) u96 96),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z914 82),Z1852,(R Z2801 u117 117),(R Z3907 u72 72)⟩,⟨(R u82 Z1120 82),Z2065,Z3111,Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1393 u95 95) u123 123),(R Z2273 u76 76),Z3578⟩,⟨(R Z562 u76 76),(R u34 Z1719 34),(R Z2643 u119 119),Z3810⟩,⟨Z964,Z1905,(R (R Z2909 u119 119) u128 128),(R Z3926 u76 76)⟩,⟨(R u32 Z1202 32),Z2102,Z3177,(R (R Z4029 u23 23) u117 117)⟩⟩,⟨⟨⟨Z345,(R Z4153 u117 117),Z345,Z345⟩,(R (R Z1445 u76 76) u96 96),(R u125 Z2322 125),Z3633⟩,⟨(R u79 Z656 79),Z1766,Z2679,Z3848⟩,⟨(R u82 Z1008 82),Z1955,(R Z2962 u123 123),(R Z3947 u78 78)⟩,⟨Z1254,(R u98 Z2145 98),(R u63 Z3235 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4093 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3395⟩,⟨(R u65 Z446 65),(R u32 Z1503 32),(R u112 (R u80 Z2479 80) 112),Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2756,Z3883⟩,⟨(R u18 Z1083 18),Z2021,Z3012,Z3994⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4116,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,(R (R Z1363 u31 31) u59 59),Z2231,Z3521⟩,⟨Z516,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨Z926,Z1867,Z2871,(R Z3912 u72 72)⟩,⟨Z1161,Z2076,(R (R Z3118 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨Z261,Z4141,Z261,Z261⟩,(R u32 Z1400 32),(R Z2297 u61 61),Z3595⟩,⟨(R Z586 u16 16),(R u98 Z1737 98),Z2647,Z3826⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2920,(R Z3932 u76 76)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z2112 u97 97),(R Z3198 u61 61),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z363,Z4157,Z363,Z363⟩,Z1455,Z2337,Z3641⟩,⟨(R u79 Z660 79),Z1778,Z2690,Z3859⟩,⟨Z1023,(R Z1981 u55 55),Z2969,(R Z3954 u78 78)⟩,⟨Z1262,(R u98 Z2154 98),(R u63 (R u32 Z3268 32) 63),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1274,(R u98 Z2163 98),Z3318⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1473 u31 31) u61 61),(R u112 Z2356 112),Z3680⟩,⟨(R Z695 u16 16),Z1790,Z2699,Z3866⟩,⟨Z1051,Z1988,Z2981,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1323 82),Z2200,Z3458⟩,⟨Z455,(R u32 Z1512 32),Z2512,Z3733⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2768,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1100,(R u112 Z2042 112),Z3085,Z4003⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4121,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1370,(R u112 Z2250 112),Z3559⟩,⟨(R u79 Z550 79),(R u32 (R Z1632 u16 16) 32),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z950,Z1882,(R Z2883 u55 55),(R Z3917 u72 72)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2088,(R u127 (R u125 Z3151 125) 127),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z304,Z4146,Z304,Z304⟩,(R u32 Z1411 32),Z2307,Z3615⟩,⟨Z624,Z1746,Z2656,Z3832⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),(R Z3937 u76 76)⟩,⟨Z1239,(R u34 Z2122 34),(R u125 Z3209 125),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1286,Z2172,Z3327⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u125 Z1491 125),(R u112 Z2369 112),Z3686⟩,⟨(R u79 Z761 79),(R Z1794 u97 97),Z2719,Z3875⟩,⟨(R Z1072 u117 117),(R (R Z2008 u111 111) u119 119),Z2994,Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1331 82),(R Z2218 u111 111),Z3493⟩,⟨Z471,(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2794,(R Z3902 u72 72)⟩,⟨(R u82 Z1113 82),(R u112 Z2054 112),(R Z3093 u59 59),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1389 u95 95) u123 123),Z2257,Z3574⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1669 1) 34),Z2630,Z3801⟩,⟨Z961,(R (R Z1901 u97 97) u117 117),Z2904,(R (R Z3922 u23 23) u76 76)⟩,⟨(R u32 Z1197 32),Z2096,(R u127 (R u125 Z3163 125) 127),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z342,Z4150,Z342,Z342⟩,Z1429,Z2311,Z3619⟩,⟨Z628,Z1763,Z2671,Z3839⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R u125 Z2955 125),(R (R Z3943 u23 23) u78 78)⟩,⟨Z1247,(R u34 Z2132 34),Z3220,(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4087,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1297 18),Z2181,Z3337⟩,⟨(R u65 Z440 65),Z1500,(R u63 Z2399 63),Z3704⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨(R u18 Z1077 18),Z2014,Z3003,Z3989⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,Z1343,Z2223,Z3500⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R Z1550 u78 78) u96 96),(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,(R Z2802 u117 117),(R Z3908 u72 72)⟩,⟨Z1126,Z2067,Z3112,Z4011⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1394,Z2276,Z3579⟩,⟨Z568,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3813⟩,⟨Z966,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),(R Z3928 u76 76)⟩,⟨Z1212,Z2103,Z3194,(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4154,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1446 u76 76) u96 96),(R Z2324 u111 111),Z3635⟩,⟨(R u79 Z657 79),Z1768,Z2680,Z3849⟩,⟨(R u82 Z1009 82),Z1958,Z2965,(R Z3949 u78 78)⟩,⟨Z1256,(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1311,(R Z2194 u59 59),Z3434⟩,⟨(R u65 Z447 65),(R u32 Z1504 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2757,Z3884⟩,⟨(R u18 Z1087 18),Z2027,Z3015,Z3995⟩⟩,⟨⟨⟨Z194,Z4117,Z194,Z194⟩,(R (R Z1364 u31 31) u59 59),Z2232,Z3524⟩,⟨Z520,(R u32 (R Z1628 u31 31) 32),Z2594,Z3787⟩,⟨Z937,Z1868,Z2872,(R (R Z3913 u72 72) u117 117)⟩,⟨Z1167,Z2077,(R (R Z3119 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4142,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R u32 Z1401 32),(R Z2299 u61 61),Z3596⟩,⟨(R Z588 u16 16),(R u98 Z1739 98),Z2652,Z3827⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2921,(R Z3933 u76 76)⟩,⟨(R (R Z1233 u72 72) u96 96),(R Z2114 u97 97),(R Z3199 u61 61),Z4034⟩⟩,⟨⟨⟨(R Z374 u16 16),(R Z4158 u117 117),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1464,Z2338,Z3642⟩,⟨(R Z669 u78 78),Z1779,Z2691,Z3860⟩,⟨Z1032,(R Z1982 u55 55),Z2971,(R Z3955 u78 78)⟩,⟨Z1264,(R u98 Z2157 98),(R u63 Z3269 63),Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
