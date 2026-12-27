import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2545692 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133603213598867) (lf 136903762043081) (lf 3440993)) (node (lf 3422740499) (lf 1414163272303001642) (lf 15638257831) (lf 128653330300956)) (node (lf 1237135) (lf 113812943986823) (lf 133605831098546) (lf 138555109113976)) (node (lf 1053937981860438154) (lf 936862535504150670) (lf 3424537) (lf 1053937981860438154))) (node (node (lf 13356032135) (lf 12685058227) (lf 120410617757850) (lf 3539307)) (node (lf 3691175955) (lf 35738222026797) (lf 59930565173323) (lf 136351656640566)) (node (lf 30239724199943) (lf 14027399367) (lf 1117027414004367540) (lf 30239724199943)) (node (lf 15906349229) (lf 133605361361107) (lf 3506479) (lf 15906349229))) (node (node (lf 11476885643) (lf 100617327796375) (lf 139103053652125) (lf 3375481)) (node (lf 1261056277933621256) (lf 139100906021045) (lf 1062978719843958954) (lf 133053792796736)) (node (lf 3825541159) (lf 120410282221707) (lf 14020102025498824900700) (lf 3825541159)) (node (lf 35737416622125) (lf 14832804051) (lf 3506491) (lf 35737416622125))) (node (node (lf 9731956871) (lf 66524816023593) (lf 1585337443887546448) (lf 100065222246416)) (node (lf 14698373275) (lf 106115490054320) (lf 1695919) (lf 126458467762266)) (node (lf 32438747504683) (lf 14832738507) (lf 1056889) (lf 32438747504683)) (node (lf 864788446912544912) (lf 118211661586583) (lf 3440975) (lf 864788446912544912)))) (node (node (node (lf 9799024774) (lf 1089973376486105234) (lf 50033349713947) (lf 3408231)) (node (lf 10403094675) (lf 103916399648939) (lf 1044962122311188646) (lf 117659421818926)) (node (lf 1581213) (lf 118211393151111) (lf 68727329415221) (lf 1581213)) (node (lf 3288703019) (lf 5436465169) (lf 3195173) (lf 3288703019))) (node (node (lf 109960827576454) (lf 12685058197) (lf 8389369947) (lf 3482023)) (node (lf 5838921751) (lf 33539064438813) (lf 1630362445917470762) (lf 117660227125306)) (node (lf 10847144912192706764806) (lf 15638077641) (lf 13872528070710125068344) (lf 10847144912192706764806)) (node (lf 1360113478899417126) (lf 133605361344659) (lf 3326259) (lf 1360113478899417126))) (node (node (lf 112711552868493) (lf 101167352037526) (lf 1135028616763637916) (lf 3219847)) (node (lf 50031738724379) (lf 139101174472885) (lf 1639378441399271468) (lf 119860592590926)) (node (lf 11879653543) (lf 129207314768011) (lf 139104664395965) (lf 11879653543)) (node (lf 35737416622097) (lf 14564368533) (lf 3440961) (lf 35737416622097))) (node (node (lf 13892722831) (lf 106115288719529) (lf 133606435250403) (lf 119856431841296)) (node (lf 1286173) (lf 1745101) (lf 1666395641519816786) (lf 138553095848026)) (node (lf 58827831894059) (lf 15906611405) (lf 3187075) (lf 58827831894059)) (node (lf 63225878454323) (lf 118761685827734) (lf 3162451) (lf 63225878454323)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 12765570287405265141786) (lf 3178857)) (node (lf 12013756563) (lf 846779546229620890) (lf 1621353597059530792) (lf 1425454)) (node (lf 160532187676712) (lf 963883583378350214) (lf 139104933028083) (lf 160532187676712)) (node (lf 7315267629) (lf 1728595) (lf 3326245) (lf 7315267629))) (node (node (lf 1812062219) (lf 31339772796967) (lf 6241820701) (lf 3473779)) (node (lf 12282159239) (lf 35738221912093) (lf 15906726091) (lf 136351925076026)) (node (lf 127005875314855) (lf 50033081294923) (lf 136904835801273) (lf 127005875314855)) (node (lf 97318524510375) (lf 1089990970819895442) (lf 3424567) (lf 97318524510375))) (node (node (lf 25839664226311) (lf 3825655861) (lf 778319) (lf 3359103)) (node (lf 14698127515) (lf 9298023808193998979228) (lf 138554371817676) (lf 133054732320846)) (node (lf 12416589993) (lf 1679437) (lf 139104597278908) (lf 12416589993)) (node (lf 106114751783085) (lf 48934106587159) (lf 3547567) (lf 106114751783085))) (node (node (lf 13892706439) (lf 136902151184553) (lf 1892455) (lf 138548129792016)) (node (lf 10478164998020038606860) (lf 56630151028807) (lf 134706483716307) (lf 138553901154406)) (node (lf 102816082665643) (lf 44535523139655) (lf 3449251) (lf 102816082665643)) (node (lf 11289920815357093109778) (lf 8120901719) (lf 3473751) (lf 11289920815357093109778)))) (node (node (node (lf 11208351879) (lf 7852236853) (lf 120410684874907) (lf 3359083)) (node (lf 3557007381) (lf 846779546229620890) (lf 136904835670185) (lf 117659958689846)) (node (lf 12081004712) (lf 7047028807) (lf 139104664576181) (lf 12081004712)) (node (lf 11611234445) (lf 63227757748243) (lf 3359023) (lf 11611234445))) (node (node (lf 11476770955) (lf 1396146124410372118) (lf 139103053766869) (lf 3277173)) (node (lf 963870385950048390) (lf 106115557187765) (lf 15772442827) (lf 119859653066816)) (node (lf 819750800968704134) (lf 58829174300683) (lf 1121530463204868280) (lf 819750800968704134)) (node (lf 11745452199) (lf 7852466261) (lf 3359035) (lf 11745452199))) (node (node (lf 43433863536647) (lf 3825655849) (lf 12987084340327049003088) (lf 3473791)) (node (lf 12550627475) (lf 1441222253865271344) (lf 1925327) (lf 128657222615126)) (node (lf 15637881001) (lf 6241787981) (lf 25636634718) (lf 15637881001)) (node (lf 106114751766673) (lf 12617996332616565440534) (lf 3342661) (lf 106114751766673))) (node (node (lf 10035389090457605750796) (lf 1116998273120780456) (lf 1612345298024710182) (lf 113260167282716)) (node (lf 14832607389) (lf 56630151012359) (lf 134156727894226) (lf 1982578)) (node (lf 129205167055019) (lf 12322848423588720590862) (lf 3383707) (lf 129205167055019)) (node (lf 133603213615283) (lf 8120901705) (lf 3490139) (lf 133603213615283))))) (node (node (node (node (lf 1138823) (lf 837769598330101906) (lf 119311374647496) (lf 3490145)) (node (lf 5570224147) (lf 1414163272303001626) (lf 15504007367) (lf 1277980)) (node (lf 10403111055) (lf 127008023060679) (lf 2007157) (lf 10403111055)) (node (lf 1053944578930204810) (lf 1712209) (lf 3490073) (lf 1053944578930204810))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 1810525) (lf 3309933)) (node (lf 5838659603) (lf 35738222026781) (lf 59930564976683) (lf 138550679928886)) (node (lf 56628540203047) (lf 14564270279) (lf 1135041812513849524) (lf 56628540203047)) (node (lf 15906218125) (lf 133605361377491) (lf 3522863) (lf 15906218125))) (node (node (lf 13624369291) (lf 828762948696850582) (lf 1135028616763703500) (lf 3424633)) (node (lf 1269787) (lf 103916399599773) (lf 1941613) (lf 136352327729216)) (node (lf 3825606697) (lf 129207314800843) (lf 14020102025498824769596) (lf 3825606697)) (node (lf 26941189365777) (lf 16443416787) (lf 3522875) (lf 26941189365777))) (node (node (lf 96216999387271) (lf 8120705081) (lf 1585337443753328720) (lf 102264245534736)) (node (lf 120409073868947) (lf 178126521466952) (lf 128658297176238) (lf 128657491050586)) (node (lf 58827026571307) (lf 15906480331) (lf 8658034753) (lf 58827026571307)) (node (lf 864788446912512144) (lf 118761685926086) (lf 3457359) (lf 864788446912512144)))) (node (node (node (lf 1105927) (lf 3825639475) (lf 12765570287955625001034) (lf 3424615)) (node (lf 10403111059) (lf 103916399648923) (lf 1908841) (lf 119858445107246)) (node (lf 1581201) (lf 127007486173319) (lf 64329148440629) (lf 1581201)) (node (lf 4094009387) (lf 114912858316945) (lf 3227941) (lf 4094009387))) (node (node (lf 109962438189190) (lf 16443220149) (lf 6241869853) (lf 3359091)) (node (lf 12282159251) (lf 68723570860061) (lf 1630362445917274154) (lf 119859250413626)) (node (lf 100617059377319) (lf 15638143177) (lf 13872528070709319761976) (lf 100617059377319)) (node (lf 1360113478899417102) (lf 1089990970954121427) (lf 3424565) (lf 1360113478899417102))) (node (node (lf 918820095555379338) (lf 100617260679318) (lf 1135028616360984732) (lf 3375485)) (node (lf 10537361555) (lf 139101174472877) (lf 139104127639757) (lf 126457662455886)) (node (lf 12416524455) (lf 981897982156300426) (lf 139104127525053) (lf 12416524455)) (node (lf 35737416605713) (lf 16443482325) (lf 3473729) (lf 35737416605713))) (node (node (lf 11745222795) (lf 136902151184567) (lf 15705358563) (lf 126453501706256)) (node (lf 33537051025421) (lf 14228750536) (lf 1666395641519816754) (lf 128658296356966)) (node (lf 58827026554891) (lf 14832738445) (lf 3293443) (lf 58827026554891)) (node (lf 32439284424723) (lf 118211594469526) (lf 3359063) (lf 32439284424723)))) (node (node (node (lf 11208302727) (lf 3825639445) (lf 121510733439179) (lf 3211625)) (node (lf 14161240211) (lf 103366643826858) (lf 1621361843598065704) (lf 133052584837166)) (node (lf 1417385) (lf 1035941177416278150) (lf 136905641320661) (lf 1417385)) (node (lf 7315365933) (lf 63227757764691) (lf 3162407) (lf 7315365933))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 8389369933) (lf 3506547)) (node (lf 14429642887) (lf 68723839311917) (lf 15906726059) (lf 138550948364346)) (node (lf 100617059360903) (lf 58829174317131) (lf 136905574121688) (lf 100617059360903)) (node (lf 11879702699) (lf 1089990970954113170) (lf 3473719) (lf 11879702699))) (node (node (lf 43431850270727) (lf 35737953558569) (lf 6376087639) (lf 3383707)) (node (lf 102814874558611) (lf 1581121) (lf 130307833036972) (lf 136353267253326)) (node (lf 11879653513) (lf 5436448843) (lf 139104060407996) (lf 11879653513)) (node (lf 97318524526737) (lf 12617996333166656897094) (lf 3178821) (lf 97318524526737))) (node (node (lf 13892968591) (lf 864792845495992488) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 14832345243) (lf 56630687899719) (lf 134706483716275) (lf 1917034)) (node (lf 102815948431499) (lf 44535523106831) (lf 3482023) (lf 102815948431499)) (node (lf 102816619602099) (lf 729175) (lf 3490135) (lf 102816619602099)))) (node (node (node (lf 13355835527) (lf 7852171285) (lf 120960977617098) (lf 3391851)) (node (lf 116558702747794) (lf 102816283967642) (lf 136355080093896) (lf 119858981978166)) (node (lf 1368103) (lf 5973352521) (lf 139104933028053) (lf 1368103)) (node (lf 15906218155) (lf 63228026183699) (lf 3408175) (lf 15906218155))) (node (node (lf 13624254603) (lf 101717107957927) (lf 139103053766861) (lf 3309941)) (node (lf 3825393685) (lf 106115557187757) (lf 15772442795) (lf 126456722931776)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 136904768684216) (lf 1035923583082487942)) (node (lf 11745452175) (lf 5973385237) (lf 3391803) (lf 11745452175))) (node (node (lf 9961593089371192508422) (lf 8120639543) (lf 1585318752055656528) (lf 3506559)) (node (lf 14698111123) (lf 12953559225) (lf 1925295) (lf 1753174)) (node (lf 15637749897) (lf 7315529805) (lf 8658067577) (lf 15637749897)) (node (lf 106114751733905) (lf 119311441748167) (lf 3211591) (lf 106114751733905))) (node (node (lf 7674638247921714299016) (lf 1116998273120764072) (lf 15638257891) (lf 117658213859356)) (node (lf 121508719730837) (lf 56630687883271) (lf 134156727894194) (lf 2031736)) (node (lf 129205167022219) (lf 12322848423038629232654) (lf 3162383) (lf 129205167022219)) (node (lf 102816619585683) (lf 729161) (lf 3318163) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 1089973376620331187) (lf 136354006204616) (lf 3514795)) (node (lf 3422773267) (lf 1414163272302936090) (lf 15504007335) (lf 136349911810076)) (node (lf 10335993998) (lf 118210990497927) (lf 68727597867123) (lf 10335993998)) (node (lf 1053944579064422538) (lf 5436465229) (lf 3490077) (lf 1053944579064422538))) (node (node (lf 4899086345) (lf 12685090997) (lf 6241869909) (lf 3342701)) (node (lf 3691175943) (lf 68723839311931) (lf 58830516477995) (lf 105565599039546)) (node (lf 56628540137479) (lf 15638012103) (lf 1135043461982617780) (lf 56628540137479)) (node (lf 8707709976289488486540) (lf 120410953375891) (lf 3211569) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 101167352135846) (lf 995415378645057692) (lf 3449251)) (node (lf 32437539397651) (lf 139100906021037) (lf 68726792478797) (lf 138551351017536)) (node (lf 7046832169) (lf 120410416439435) (lf 14020102025498287898684) (lf 7046832169)) (node (lf 35737416622121) (lf 14832836821) (lf 3350935) (lf 35737416622121))) (node (node (lf 113809185431687) (lf 106115288719541) (lf 1859683) (lf 105562780467216)) (node (lf 120409073868939) (lf 1679561) (lf 1990771) (lf 1785946)) (node (lf 58827831877675) (lf 14832771277) (lf 1056833) (lf 58827831877675)) (node (lf 1466419) (lf 972895731106496662) (lf 3490127) (lf 1466419)))) (node (node (node (lf 1543626759) (lf 4094074931) (lf 12765570287955625000986) (lf 3457383)) (node (lf 12013723795) (lf 103916399583387) (lf 66527500755017) (lf 126455514972206)) (node (lf 12886179984) (lf 127008023044231) (lf 13724918087124272185396) (lf 12886179984)) (node (lf 4094042157) (lf 114912858284177) (lf 3260709) (lf 4094042157))) (node (node (lf 109962438246537) (lf 9002857885867424759956) (lf 68725718605853) (lf 3391859)) (node (lf 14429642899) (lf 35738221977629) (lf 1630361895557480490) (lf 128655343566906)) (node (lf 96218610196615) (lf 14564270217) (lf 136905641238745) (lf 96218610196615)) (node (lf 1360113478899384334) (lf 981902380739747986) (lf 3359031) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 1515577) (lf 778331) (lf 3391869)) (node (lf 10537361547) (lf 139101174472861) (lf 139104127639725) (lf 128656685744206)) (node (lf 11342766217) (lf 1053955576194228362) (lf 139104597410012) (lf 11342766217)) (node (lf 35737416572945) (lf 14832803989) (lf 3506497) (lf 35737416572945))) (node (node (lf 13892706443) (lf 136901614297257) (lf 16242229475) (lf 1179664)) (node (lf 51131384569883) (lf 1630279) (lf 1666395641519685682) (lf 1884262)) (node (lf 58827831861259) (lf 15906480269) (lf 3326211) (lf 58827831861259)) (node (lf 63225878470707) (lf 1777753) (lf 3408215) (lf 63225878470707)))) (node (node (node (lf 13355786375) (lf 7852204085) (lf 121510733439131) (lf 3309929)) (node (lf 14161436819) (lf 103366643826842) (lf 136904835915977) (lf 105565330604086)) (node (lf 1482921) (lf 1035945575462789254) (lf 136905641320629) (lf 1482921)) (node (lf 11879686315) (lf 63228026200147) (lf 3326247) (lf 11879686315))) (node (node (lf 2885902347) (lf 1396146674501828630) (lf 6241755165) (lf 3539315)) (node (lf 14429905047) (lf 68723839311901) (lf 130307900334251) (lf 113262583201856)) (node (lf 127005875364007) (lf 58829979639883) (lf 136905574121656) (lf 127005875364007)) (node (lf 11879702695) (lf 7852433491) (lf 3506487) (lf 11879702695))) (node (node (lf 43433863553039) (lf 4362543159) (lf 6376087631) (lf 3408255)) (node (lf 102814874558603) (lf 1441222253865304120) (lf 138554371571884) (lf 138552290541646)) (node (lf 15637815465) (lf 6241755211) (lf 1139544861982818492) (lf 15637815465)) (node (lf 106114751783081) (lf 12617996333166656897046) (lf 3195205) (lf 106114751783081))) (node (node (lf 7600842263877932630150) (lf 1116998273120780468) (lf 1612345848116297766) (lf 102265050841116)) (node (lf 121508719730843) (lf 56630687948871) (lf 134706483585203) (lf 136355146301546)) (node (lf 129205167038635) (lf 12322848423588720623686) (lf 3514795) (lf 129205167038635)) (node (lf 133602945179827) (lf 8120901719) (lf 3359067) (lf 133602945179827)))) (node (node (node (lf 11208417415) (lf 93091568025198314593337364) (lf 120960977617050) (lf 3457387)) (node (lf 116560313417877) (lf 1548349) (lf 128108541313192) (lf 126456051843126)) (node (lf 30239724216359) (lf 7047094345) (lf 139104933028021) (lf 30239724216359)) (node (lf 12685025453) (lf 12470512453668838203410) (lf 3440943) (lf 12685025453))) (node (node (lf 11476787339) (lf 101717107957911) (lf 139103053766813) (lf 3342709)) (node (lf 5973155863) (lf 139101174472891) (lf 15772246187) (lf 128655746220096)) (node (lf 1384489) (lf 113813212455051) (lf 1121530463204868280) (lf 1384489)) (node (lf 792729753094504590) (lf 7852499029) (lf 3440955) (lf 792729753094504590))) (node (node (lf 9731956875) (lf 4362543157) (lf 1585337443887579224) (lf 3539327)) (node (lf 12550627467) (lf 12953559217) (lf 1892559) (lf 136353804124246)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 1056893) (lf 8560118009301034123400)) (node (lf 864788446912544936) (lf 119311441748119) (lf 3359055) (lf 864788446912544936))) (node (node (lf 1204243) (lf 1531963) (lf 128108608643271) (lf 119857237147676)) (node (lf 1269911) (lf 12027736550504451858438) (lf 134156727763122) (lf 2064508)) (node (lf 837765199746654346) (lf 113813078204559) (lf 3490065) (lf 837765199746654346)) (node (lf 133603213631667) (lf 991321) (lf 3375457) (lf 133603213631667))))) (node (node (node (node (lf 1204363) (lf 1089971177462849682) (lf 1794139) (lf 3539297)) (node (lf 5570256915) (lf 1414162721943142426) (lf 15503777959) (lf 138548935098396)) (node (lf 1286289) (lf 127008023109831) (lf 66528306159669) (lf 1286289)) (node (lf 1417261) (lf 5436465225) (lf 3178789) (lf 1417261))) (node (node (lf 92918464454791) (lf 16443187381) (lf 6241869901) (lf 3285391)) (node (lf 5838659591) (lf 33539064504349) (lf 1630362445917470794) (lf 113262180548666)) (node (lf 10847144907794660253702) (lf 14564335817) (lf 2039929) (lf 10847144907794660253702)) (node (lf 1433647) (lf 133605092909203) (lf 3162419) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 101167352135830) (lf 1135028616763703452) (lf 3187075)) (node (lf 32437539397643) (lf 139100906021021) (lf 68726792478765) (lf 117661569302606)) (node (lf 7046897705) (lf 129206509461643) (lf 139104664527037) (lf 7046897705)) (node (lf 26941189333009) (lf 16443449557) (lf 3375425) (lf 26941189333009))) (node (node (lf 11745239183) (lf 136901614297269) (lf 63229100089443) (lf 117657408552976)) (node (lf 8043618171440365453450) (lf 1745097) (lf 63228563054643) (lf 136354072559706)) (node (lf 32438747488267) (lf 15906513101) (lf 3162371) (lf 32438747488267)) (node (lf 32439284441139) (lf 118761685926038) (lf 3539279) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 12765570287955624935450) (lf 3539303)) (node (lf 14161207443) (lf 102816351084699) (lf 66527500754985) (lf 128654538260526)) (node (lf 368681) (lf 1035945575865450695) (lf 13724936103172250435636) (lf 368681)) (node (lf 3288702989) (lf 114912656949392) (lf 3309861) (lf 3288702989))) (node (node (lf 1138699) (lf 1499191) (lf 8389369941) (lf 3424627)) (node (lf 118209782145171) (lf 68723839311925) (lf 15906726115) (lf 1523770)) (node (lf 100616656707719) (lf 1663051) (lf 136905641107641) (lf 100616656707719)) (node (lf 1360112928808026126) (lf 1089988771796639890) (lf 3408183) (lf 1360112928808026126))) (node (node (lf 25839664226315) (lf 35737953558581) (lf 778327) (lf 3416479)) (node (lf 12550643867) (lf 9298010295745849426076) (lf 139104127393965) (lf 1687630)) (node (lf 15637749927) (lf 1053962173263995018) (lf 139104597409980) (lf 15637749927)) (node (lf 11215841098488869093392) (lf 1761367) (lf 3522881) (lf 11215841098488869093392))) (node (node (lf 11745222791) (lf 136902151184565) (lf 16242262243) (lf 136349106503696)) (node (lf 10478164998020038606868) (lf 47834058006599) (lf 1666395090623021106) (lf 136354877866086)) (node (lf 10994736874783114616842) (lf 1695823) (lf 3350935) (lf 10994736874783114616842)) (node (lf 11289920813158069854226) (lf 5973401673) (lf 3424599) (lf 11289920813158069854226)))) (node (node (node (lf 10134610055) (lf 4094074901) (lf 121510733373595) (lf 3342697)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 136904835915945) (lf 113261912113206)) (node (lf 1482925) (lf 5436416071) (lf 139104664576213) (lf 1482925)) (node (lf 12684992683) (lf 63228026216531) (lf 3244331) (lf 12684992683))) (node (node (lf 10403029131) (lf 1396146674501730326) (lf 8389369885) (lf 3178869)) (node (lf 118209782145159) (lf 68723570810909) (lf 130307900137643) (lf 117660629778496)) (node (lf 127005875298439) (lf 50033081278475) (lf 136905573990584) (lf 127005875298439)) (node (lf 96218744414351) (lf 6241853525) (lf 3522871) (lf 96218744414351))) (node (node (lf 43433863536651) (lf 66524816023607) (lf 6241853521) (lf 3441023)) (node (lf 120409073885339) (lf 1441222253865304112) (lf 1925351) (lf 126458199326806)) (node (lf 12416524425) (lf 7315497035) (lf 1056863) (lf 12416524425)) (node (lf 97318524493969) (lf 12617996333166656798742) (lf 3293509) (lf 97318524493969))) (node (node (lf 44533509398543) (lf 1116994424628740264) (lf 1612345848116068390) (lf 105563585773596)) (node (lf 12684861589) (lf 47834057990151) (lf 133605898215603) (lf 138554169589866)) (node (lf 102816082649227) (lf 12322848423588720623630) (lf 3547567) (lf 102816082649227)) (node (lf 102816485367955) (lf 729173) (lf 3391835) (lf 102816485367955)))) (node (node (node (lf 13355901063) (lf 12416622771) (lf 120960977551514) (lf 3506539)) (node (lf 1237015) (lf 35738222026805) (lf 136355079848104) (lf 1490998)) (node (lf 56628540153895) (lf 7047159881) (lf 1135043461982863540) (lf 56628540153895)) (node (lf 15906250925) (lf 133605092925651) (lf 3457327) (lf 15906250925))) (node (node (lf 13624270987) (lf 101717107859607) (lf 139103053717661) (lf 3252619)) (node (lf 1261056277933637652) (lf 103916399665309) (lf 129207851638955) (lf 1572928)) (node (lf 3288670247) (lf 129207314784459) (lf 2072701) (lf 3288670247)) (node (lf 1450033) (lf 14564368595) (lf 3473723) (lf 1450033))) (node (node (lf 113809185431691) (lf 4362543145) (lf 1585337443887579216) (lf 85771570872336)) (node (lf 14698111115) (lf 12953526449) (lf 1892527) (lf 138552827412566)) (node (lf 1400875) (lf 7315628109) (lf 8658067521) (lf 1400875)) (node (lf 797232803100295312) (lf 119311441649815) (lf 3408207) (lf 797232803100295312))) (node (node (lf 1812127763) (lf 33539064487979) (lf 15638257863) (lf 126454307012636)) (node (lf 1269903) (lf 118211393167559) (lf 1099011914909499570) (lf 136355683172466)) (node (lf 1053944579064430763) (lf 13893165199) (lf 3375385) (lf 1053944579064430763)) (node (lf 133602945163411) (lf 136903762043093) (lf 3408225) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbaa381c3a307c5 0xbb41f14705864e 0x1c26322859c8e0f 0x194c2e3470b8c16) (w 0x1c3e1fe86fa8e1b 0x190a2e7c5770b9d 0x17262e487118c8a 0x1662389c3270809)) (q (w 0x191430045998ca6 0x14a423086430e2b 0x15e432885588c87 0x1c5e32985fc8af3) (w 0x17f438cc6530ca1 0x1c76230871b8ab2 0x17f42dcc6530b71 0x18362b9860c8e3f))) (q (q (w 0x52c123472188f2 0x1c6638c86408e47 0xbaa392c24d048d 0x15f21c5c38b071a) (w 0x48c0d4438d8c0a 0x1c9e0fe82928afb 0x1ca6372842b0d05 0x1a0a395c65b0ab1)) (q (w 0x4c434f472d8546 0x5a40d5472f8dda 0x1cce10080088e63 0x7bc2c386470b4d) (w 0x2d408241ef8222 0x1cd612b82328b4f 0xaa39bc2270a49 0xc9c1f447398026)))) (q (q (q (w 0x121c1f443218642 0x1cf610f82028e77 0x1cfe0cb819b0a9d 0x13f23a0c5b90b8d) (w 0x181430147438a22 0x117c3a2c5cd0c07 0x178e31485e28e8f 0x16842f2c6050bc9)) (q (w 0x15c62b885b08e93 0x17f42fac6530be9 0x1d362ba85c08e97 0x17e23a7c64f0b75) (w 0x15bc2ec474d8e9a 0x15623a8c59105c6 0xcec20f46578cae 0x15cc2cf47538876))) (q (q (w 0x172e2e581ad0ae7 0x1d5606d80df0011 0x14a23abc6530b59 0x1d5c2e345c98b92) (w 0x16d23adc2370eb3 0x19142f745758aea 0x17ae32985ea8ebb 0x15642cf86290cb1)) (q (w 0x168e2bb85a28b3f 0xbaa3afc1350495 0xfc435047618876 0x17ac2fe46998d32) (w 0x1d96327864c8ec7 0x4123b3c14f0231 0x174c171476980e6 0x4442b785908ed7))))) (q (q (q (q (w 0xb8c10985d90adf 0x164628885368427 0xa4a3b6c73b0495 0x1dbe15d82e1032a) (w 0x14dc29d85150ecd 0x1dc615e82948ecf 0x17f23b9c03d0535 0x1d1416b45998b32)) (q (w 0x1dde07081048eeb 0x223bcc06d0011 0x1df606e877b81b2 0x3743bfc06b0209) (w 0x1e0e3a785ae8f03 0x13ea3c2c2390506 0x172c16b47878a22 0x177632985dc8b97))) (q (q (w 0x193c2fb47898bfa 0x10343c5c5ed0bef 0x157c2ad86c28f1b 0x1e4628885328f1f) (w 0x1e4e2b285610d85 0x1a1a2d8c7090b61 0x1942384c2a50546 0x19462ac82d70e1a)) (q (w 0x1c3635c83970d81 0x1bea32dc6050cb5 0x7cc14947958ac2 0xba41c747978572) (w 0x194c30c438f85ce 0xaac0b482848c33 0x9e408a82748f33 0x44c08b827684eb)))) (q (q (q (w 0x1e6e0e482d884f3 0x16f4317c6450c5d 0x18aa3cfc4eb0f3b 0xd841a6462b8ca6) (w 0x1cc329c41d0842 0x1a6c09186e080e7 0x18b432785ae8f43 0x1c7e38f84628f47)) (q (w 0x1e9610f82250529 0xa5414d81970301 0x1ea632385668f4f 0x1eae08880010b0e) (w 0x14a20b1c16302d6 0x193c316416b87fa 0x1ebe0b481ae8f5b 0x159e2b485670001))) (q (q (w 0x8e22b4c74f0c11 0x18260f682810f06 0x16ec3d8c64f0b35 0x1ed612a82d48f67) (w 0x1072167c2cf05c1 0x48c0d747b781c2 0x15de2bb85c28f73 0x5aa2e1c5050a85)) (q (w 0x27c082416b84b6 0x1ef609184788f77 0x15323dfc44f0d8d 0xa742a847c18a06) (w 0x1e0c11947c38a06 0x1d8621c87608f07 0x10823dfc4510f7d 0x14823e2c0e3074a)))))) (q (q (q (q (q (w 0x1d6411a47c7878e 0x1f2611185508eb3 0x1f02316c7b10c59 0xa5a3d8c4e90986) (w 0x38c20e47c1882a 0x1876314861c8f97 0x12aa314c1ed0505 0x193c30d47cd82d2)) (q (w 0xeba3e7c5af0c37 0x130c2a947d18786 0x1f562bb82808fa7 0x8ca3ebc0e10535) (w 0xf2c2a947d98246 0x174c32385e88fb7 0x1f7603880088bd3 0x15423efc3430841))) (q (q (w 0x72433647e1857a 0x1b0a3f2c6910fc7 0xc8c18946c384b6 0x1fa61f583e70fcf) (w 0x182a3f5c3a30841 0x1c8c09d460b8c8a 0x1fb615586768e47 0x1fbe00e802107d5)) (q (w 0xe023f8c3c505d5 0xfa23f9c0190042 0xd8420e47f58042 0x1fe606d81048fef) (w 0x9ea3fdc30907d5 0x135c23647fd8226 0xf0417547ff8982 0x78c08981e09003)))) (q (q (q (w 0x78e3d884a683c3 0x12723d8c21f04e5 0x200e299853702b2 0x12aa402c3490841) (w 0x1c8c12548078c3a 0x202e1e083e29013 0xb8c00087a90ba5 0x1ea626d846a8ba7)) (q (w 0x7ac3d5480d89be 0x8ac29241e783ce 0x7f412541eb8a92 0x20460fe829a901f) (w 0x442409c2bb052d 0xf1c2a647518ea2 0x205e288854c902b 0x20662a4822b05a1))) (q (q (w 0x1b1240dc08f0171 0xc4240ec55d0aca 0x1dd422e43118646 0x111c17484488eeb) (w 0x11261d183e6888f 0x207e21d833f083d 0x14ca410c3cb09f1 0x14da411c4990802)) (q (w 0xf9a412c53302b2 0x1ea413c3eb0646 0x1082414c36506d6 0x7f428047f78fee) (w 0x156438c85289057 0x1172416c5050e33 0x17dc32a482f8e36 0x20ce2ac840b1063))))) (q (q (q (q (w 0x20d6226855d0852 0xcc619883370ba5 0x107420d80430699 0x88c27a8520866f) (w 0x158c2e482d4906f 0x20e607082948b93 0x118225fc4bf0535 0xa4a41dc3d70ec6)) (q (w 0xfaa41ec2230456 0x7f427d483f860e 0x15d62ba85f29083 0x17be2f7871508b9) (w 0x118238ac17b1021 0xff422e4843870e 0x211e0a4813a908b 0x196e2ac865b0be5))) (q (q (w 0x20ba424c6550ab1 0x10a4417484b886e 0x19343278654909b 0x19562a0864d8ab2) (w 0x14e22ecc5d905c5 0x1c5c2d6453984e6 0x1c5e03681048b5b 0x1cca2f9c6050be5)) (q (w 0x15dc32e484f82f6 0x16da428c559050e 0x8d432e85b78ba2 0x2a412d85d18ab2) (w 0xf8c00f83e690a7 0x215e155828290ab 0xf8a32cc6590ab1 0x14ea42cc8550626)))) (q (q (q (w 0x7409d485b84da 0xf5242ec245048e 0x91a300c6010eba 0x193c424485f811e) (w 0x193e14285bb8b76 0x922430c22b0529 0x14bc123486384d6 0x219e0a7849c90cb)) (q (w 0xf9a434c4030a75 0x175c171486b880a 0x21b619f841a8baf 0x13e428082230a49) (w 0x17a62f482e290df 0x106a2fcc6050bf1 0x3942104871878a 0x16ee2dd828290e7))) (q (q (w 0x103243ac71b08bd 0xf8a418c5591062 0x2cc1f44877860e 0x21ee03a810490f3) (w 0x91243ec2ed06f1 0xd2a43fc247003a 0x9ac29b48818086 0x5360a687389107)) (q (w 0x7aa39cc06d0fb9 0x15840b541eb8796 0x1f76227883a82d7 0x21323bac5650ee9) (w 0x15ac000483b889a 0x62b680008ad7 0x4422b6c5870221 0x162c08845878b12))))))) (q (q (q (q (q (q (w 0x162e2c681108b13 0x872088c58f0221 0x1754171421d8b56 0x156632e855885c7) (w 0x8722c0c6450b01 0x18142c1421d8c8a 0x161630285848b07 0x164a2bdc6470af5)) (q (w 0x19242c3458d8c8e 0xb8e32482e28b0f 0x162a2c4c63f0b11 0x17ec2b5458b8c4e) (w 0x163e2fd85d68ad7 0x16a22c9c5c50b29 0x171400045958b8a 0x16a61e188368003))) (q (q (w 0x177a2d5c55d1075 0x32442b45c58bee 0x175e11e873c8bab 0x92a2efc09509f5) (w 0x177c1d645fb8032 0xa8c16a45df89f2 0x189e2fb88488c0b 0x1d4231fc3351065)) (q (w 0x211a246c48d091e 0x191612382450162 0x2022323c0410301 0x1e9a324c005011e) (w 0x171a32ec0070126 0xd0420f48338af2 0x20861e08820906f 0x20ee27d83c30a01)))) (q (q (q (w 0x134a423c48307c5 0xa52426c5510342 0xacc2b74857819e 0xbdc17785d2910b) (w 0x2c405580088ba7 0x222641982d8910f 0x602445c08f0759 0xe4427e488d807a)) (q (w 0x14073488f83ca 0x7fc05582469123 0x1c960f287249127 0x107244ac2bd0aa5) (w 0x1e9a44bc0c30722 0xc341f5489983fa 0xde244ec0b31137 0xcc2029c05305f2))) (q (q (w 0x19342a142f98736 0xa4c06c82068737 0x11fc1f1489f852e 0x228e13881189143) (w 0xaac1cd48a584de 0x22a61e18550914f 0xcc2455c0a907a9 0x22b617b833185de)) (q (w 0x124230ac58f0c29 0x107a248c5870c26 0x22c00448af81c2 0x2136426854c9163) (w 0x1942459c39107cd 0x25432448b5854a 0x22de11585208c93 0x154a45cc01b07d5))))) (q (q (q (q (w 0xbf245bc54d116e 0x1104175400f801e 0x189245dc43f05fb 0xf1440a48bd8ade) (w 0xf8c04783b0902b 0x3c1ba48bf87d2 0xe7c27c400f86ee 0x146427d48c18a2e)) (q (w 0xd641aa83749187 0xf5c041839c918b 0xd8c1a6408387a6 0x231e1c3858e873b) (w 0x22de2a683c3116d 0x101244dc0b71135 0xfac1e388c98646 0x129a465c0af09fa))) (q (q (w 0x11721aac35f06aa 0x107a1afc2d50e8a 0xb140c047458692 0xaf414b48cd8536) (w 0x154427a8294919f 0x1806300845c91a3 0xfa2469c2a30ee9 0x88410348d5861a)) (q (w 0x236614d88d7852e 0xa5a46dc7330535 0x171c16c48dd81aa 0x107c04983ae91bf) (w 0x238e048824691c3 0x1972472c2f507a5 0x654323465d812a 0x5d414b48e7852a)))) (q (q (q (w 0xd3420f48e98576 0x23ae0fe8244869b 0x5be2c4859702dd 0xb822c4c0b311a9) (w 0xcbc0f1459784d6 0x78e20e841f0722 0x92c124821f0411 0x23be058813711db)) (q (w 0x23c6181840107d1 0x4141f4804d10f9 0x10041ff82ea90fb 0x23d6020817c91e7) (w 0x1c1247bc0b711a9 0x14da382c3c506ca 0x238420d48f98a46 0x23ee112811891c3))) (q (q (w 0xb5a47ec2a505a9 0x8fc09c48ff854a 0xfa4244801d0296 0x147413385348273) (w 0xc0c09c853a847f 0x133416285528273 0x147416085509203 0x154c14684c09207)) (q (w 0x241619f881f0996 0x241e32b862f09d1 0x2bc484c1fb0495 0x243611585229217) (w 0xbe2487c49710b5 0xe5c47242f9872a 0x23961f6882e872b 0x13ea1cac65b0729)))))) (q (q (q (q (q (w 0x5d4149486590ca 0x1d8440b491183fa 0xda41b1841a9227 0x245e21d8816922b) (w 0x100a48cc3bf0805 0x23ca48dc2e505d2 0xbaa48ec3a3122a 0x7f414a491f86ca)) (q (w 0x14540fc84fc9243 0x23cc48e89169247 0x153c1638444922f 0xb8248ec511102e) (w 0x55424e49258576 0x24a62818534924f 0x1692495c33b11c1 0x200a0e7c1cf0b0e))) (q (q (w 0x153a2d2c2e70a36 0xfcc455492d899a 0x24ae174892a9157 0x24be17382ff117d) (w 0x1112498c1e5048d 0x47c23a493385ce 0x82c0f7448f891e 0x163c31d850c8417)) (q (w 0x24d61b087f08a1b 0x24de10c83b90a19 0x24e61d380af07cd 0x15062a289370a81) (w 0x80a49bc3a707cd 0x80414d493b8442 0x20061b08800927b 0x12b249fc3f108c1)))) (q (q (q (w 0xefc1d8494182da 0x18ce2f986329287 0x251624b826d0a69 0xf524a3c2e909a5) (w 0xe5c1e94949872e 0x253639982949297 0x9124a7c74d0509 0x147429b495183ca)) (q (w 0x1534382853292a7 0x187e2f2861e8e0b 0x153a4aac2710a75 0xf1c2914957833e) (w 0x77a4adc53512b3 0x8ac29a495d8216 0x924055820892bf 0x45c4ae4961848a))) (q (q (w 0x324206495d822a 0x1efc3f586e492c7 0x23c00447bf88aa 0x4124b3c01d12cb) (w 0xc241f449698166 0x25b60bb829692d7 0x63c1ae83bb0425 0x3c607880ef0286)) (q (w 0x63e15a84370ee9 0xe941f5837d0841 0xd7613186a08427 0xeee214874711fd) (w 0x20ba3a3c17b0535 0x98c1af496f87fa 0x8542a1435f87fa 0x15b24b8c2af05aa))))) (q (q (q (q (w 0x13224b9c1c1038a 0x10ac469497586b6 0xa7c12e82d491a7 0x7040e2811092ef) (w 0x25ee070842092f3 0x25f614b82210535 0x13e206bc0d7052d 0xa5a4bfc3c7077e)) (q (w 0xefc1d64981858e 0x252c1cb878c9307 0xf141df841c8f1b 0x222e1df888a930b) (w 0x261e22e874b0815 0xdda4c4c1f90525 0x80414a498b8f12 0x263e0cf8552931b))) (q (q (w 0x26460fc851509f5 0x264e14b80910525 0xb24cac0070171 0x1941c0499782ae) (w 0x1d8420e49998612 0x267611182069337 0x93427487a3046d 0x1e8e299853b0a06)) (q (w 0x259e1f1896707d1 0x6aa4cfc3c50839 0x267c17549a18b46 0xf9c191899f8fee) (w 0x2b43fc49a387d6 0x269611082d08ff3 0xb624d3c2410535 0x250c1f4475b8eb6)))) (q (q (q (w 0x26ae04680089353 0x108420f83c1123d 0x13e41118202923f 0xe943f449ad8a02) (w 0x26c61d18500935f 0xe8c27c82230a01 0x26cc10185009367 0x114436749b38746)) (q (w 0x26de0bb88d8936b 0x1d6a4dcc4e11369 0xdfc1f5475b84aa 0x1fec1df83e89377) (w 0x1e0c14149bd8612 0xa6c15c82068f07 0x1ecc14049bf852e 0x1ee42d882388f67))) (q (q (w 0xc0c17547b98246 0x270e10482469383 0x23b409d81150296 0x271e22686e4938b) (w 0xda422249c98eaa 0xa2c4e5c5510a9e 0x1e7427449cd89f6 0x7b427644e9850a)) (q (w 0xa7428184e88f3b 0x1e62274c5530a9a 0x13a437e84370e3e 0xbac0b4846706ce) (w 0x1a4434186f90d5e 0xe0c19086f30dda 0x105426c84dd0702 0x38406883a30832)))))))) (q (q (q (q (q (q (q (w 0x30c4dc8557138e 0xfb43fd8391137a 0x3f44e4830907d2 0x13a623585008643) (w 0x13b238fc4670f45 0x168c0d447998f5a 0x27260f682328f47 0x96c23185ad046d)) (q (w 0xca438f86fb0e1e 0xf841c08383123e 0x1be4211839107ba 0xd143f5841f0842) (w 0x1a4400486f30246 0x27c2ab869f0dda 0x169c05680b309ba 0x271c4dc832109b2))) (q (q (w 0xfa2190c321020a 0x21c2231c32b064a 0xc844da45578972 0x16b615586828643) (w 0x209411282db04e5 0x1524486471f8a6e 0xf9c00d87e690e3 0xda426047e787d6)) (q (w 0x23b248fc33f083e 0x6ba4dcc9c50032 0xc0c4cf47b38f66 0x126a4e7c3eb07ce) (w 0x84c004449b88c6 0x1b408080ff138e 0x84e19089b500e2 0xc8606d808f0209)))) (q (q (q (w 0x107a4dac51109f1 0x26524e3c0d1087a 0x233414a49958006 0x274626e846a919b) (w 0x21cc1d783c1083d 0x2756443810493a7 0x6a4140811b12a1 0x26aa4a8c5a30aee)) (q (w 0x275e12482450162 0x13ea4ecc3c1075d 0x113c36d49db88d6 0xe844cd42138426) (w 0x22a44cd49dd85d6 0xb3a21cc2e70872 0x454167c1130292 0x91c12280b10276))) (q (q (w 0x277e1e385349153 0xc524f0c3250629 0x119c27543158646 0x2796288884093c7) (w 0x88426082890405 0x132c2a6854f06c2 0x104c14484c093cf 0x1f024f4c54d0a9e)) (q (w 0xa2c20f47c18a96 0x12c425987c10aa2 0x177c29a873d13d2 0x279c17588f30656) (w 0x144427d84f9012a 0xb142a7428b92fe 0x1cf410f8119099a 0x2541458537104a))))) (q (q (q (q (w 0xa2e28884fb09f2 0x8a258c2f506f1 0x167c0d747c1861e 0x2cc20f888a93cf) (w 0x1f9402681051052 0x157c2cf81a9035e 0x1bb437e87bf0246 0xbac367869f0d7e)) (q (w 0xcac24e815502b6 0x136434884f912fe 0x213c14482e1097a 0xa2c0af8179051e) (w 0x45410181550a62 0x13e404a832b093a 0x16ac37244bd89f6 0x16ac35c459f8dfa))) (q (q (w 0x247c1f6859e8f7f 0x25fc19582eb0516 0x247e06e80088b3f 0xf741ed80ff0046) (w 0x454101897f0bbe 0x27a627d84f9012a 0x1bf44f5c84b0d05 0x80c07089e893db)) (q (w 0x13ec27c8095022a 0x12742cf815b10ce 0x1a4225ec32b097a 0x157432b459f8fb2) (w 0x1f662cf85710dfa 0x228e10f88e91145 0x136c34f87d90dd9 0x12f429a824d0426)))) (q (q (q (w 0x12f627d81e50516 0x12f23ecc43708b9 0x2cc00444bd89ae 0x68414b80dd13d3) (w 0xaec13949ef8e7a 0x200c23189ef034a 0x46439e817509ae 0x2544128537043e)) (q (w 0x12f429984fb09f2 0x1304440829693df 0x22060ba819f033a 0x68c260803b0695) (w 0x13641d1888113de 0x5d426b880305ca 0x14dc10f81190e7a 0x13ec27c8095104a))) (q (q (w 0x228c139403b897a 0x25439e821f0832 0x220607082968347 0x177c0d184c10342) (w 0x135c40182e70076 0x1cf410f811902ea 0x25425e8537104a 0x156201dc4fb09f2)) (q (w 0x12f615281a38faa 0x228e0ea81d10231 0xa5a4f7c1970305 0xf041d849f181ba) (w 0xf2c29049f3882a 0x27de2a989f58a9e 0x1cde27d883b0e6d 0x1ada4fcc06f0011)))))) (q (q (q (q (q (w 0xa4a4fdc6bb05ea 0x27d448049fd844a 0x227a4fac2c5099a 0xf041d649ff858a) (w 0x1f6e3ed85209403 0x153c501c36909a5 0x281e39f8a058aa2 0x154c504c19b09a5)) (q (w 0x282e50382e90796 0x6f24fec21f13f9 0x147a506c1510296 0xe24367451f8fb6) (w 0x10a421586868fb7 0x283e40684fa8d0f 0x1b9a508c3fd0d09 0x13843f44a1387fa))) (q (q (w 0x8c2008996942b 0x14bc27c499787d2 0x137c50a4a1787ce 0x28662158674942b) (w 0xdd22eec5dd06ed 0xe9c3f44375866a 0x1fbc01089a89437 0x6de0db829a943b)) (q (w 0x41250fc1bb052d 0x1fe2510c0b300de 0x288400483a500e6 0x1ce0bc817701c2) (w 0xa6a511c1330495 0x1840044a25812a 0xa52514c05d144f 0x26ac0824a2b840e)))) (q (q (q (w 0x28be4d5887a945b 0xb9417483b110d5 0x28c60b9829690d7 0x11aa515c7a51455) (w 0x10dc3744a338976 0x153a51ac6870cfa 0x17bc4a44a378a22 0x28e60d989fc8bdf)) (q (w 0x15442a781791405 0x28ee16082929407 0x6f251ec2271409 0x18e0eb812d00c6) (w 0x22ec1b287610889 0xcac4334a3f8796 0x290e29a85371483 0xf1c17388670a75))) (q (q (w 0x35a522ca430a46 0xaf417040d7858e 0x153c51f8552948f 0x1474160854e947f) (w 0x84c2b2882e9493 0x29361388a469497 0xc4a527c335081d 0x29461d888bf000a)) (q (w 0x127a529c8f31305 0x56629881590656 0x6b224fc1690951 0x9ac49245318e92) (w 0x15742b0870094ab 0x2966135824494af 0x222252dc4dd0939 0x196252ec56504aa))))) (q (q (q (q (w 0x14ea390c4670e42 0x2541044a5f84d6 0x298e11184f514c3 0x1b761f983fd0db9) (w 0x912532c3f30d8d 0x6d41704a678446 0xf8c192885894d3 0x29a61158a6894d7)) (q (w 0x29b60e882cb05c1 0xe5c4a4863309dd 0x29be3be85a68c67 0x14ea538c0ad0209) (w 0x412539c3e3064a 0x6de05581fb036e 0x29d61f6853b0db9 0x21c2445c3dd1115))) (q (q (w 0x24c4f948718796 0x23fe2af88fe93e7 0x25222e1c55b0b85 0x2dc511494988a6) (w 0x27d608b89f49447 0x29ca53bc56505a9 0x144774a738802 0xe5622a839491df)) (q (w 0xeea416c55b1059 0x15841af43bb889a 0x25c62af897086bf 0x252a455c44f1155) (w 0x1004497494b88a6 0x241621d8904925f 0x26da469c44d11a5 0x115431f49b7800e)))) (q (q (q (w 0xeee2b283ba8c7f 0x22d23c6c4530f19 0x157c25e48b58abe 0x29e61518650897b) (w 0xbd41c4805506f1 0x9e44924a7b889e 0x10c20b834e94fb 0x20ec29284fa94ff)) (q (w 0x22e600b88b88a4b 0x6f2540c13311d9 0x1343dd49ef93de 0x2a16211841c9507) (w 0x2242543c46708e9 0x2a2608288918006 0x1172545c27905c1 0xb241704a8d8c06))) (q (q (w 0xe243384a8f84ca 0xe2433c46d58daa 0x9941704a918cbe 0x824002813a9527) (w 0x2a5e18983e8952b 0x290a54cc0170491 0x2a761248a9b826a 0x20de4ee8761106d)) (q (w 0x25824eec48509f5 0x2c44e14a9f8292 0x22550c13b000a 0x238a551c9d70266) (w 0xcd420848e38156 0x2a9e19a84ac954b 0xf9a554c0cd0219 0x22c14a4aab8786))))))) (q (q (q (q (q (q (w 0x191e3238294955b 0x2abe15c81170f2e 0x69239bc1fd0e6d 0x462025c4d10096) (w 0x7444924ab183e6 0x2ad61e185229567 0x141637e85050df1 0xae43cb81b105c1)) (q (w 0x9c40ea82e08363 0x2ade1d184f88f2f 0x90a55cc3a310a9 0xd244394abb825e) (w 0xafc0f98290957b 0x2b06045829a957f 0x7f4475801d048d 0x4bc55882469587))) (q (q (w 0x45c51e401d803a 0xfac19187f0947b 0x1c9c4fa4ac587ce 0x25224fac2bb02ea) (w 0x10541d64ac787ea 0x27dc4a385209593 0xf1429b4947940a 0x6454c4acb8a36)) (q (w 0xca4193853a8033 0xc061808380864f 0x2a660fe81f30a45 0x27da55fc0d5157d) (w 0x13aa566c947033e 0x2bc12349299252 0x2a161c88a84959f 0x91c12481311561)))) (q (q (q (w 0x2b4e14482e095a3 0x170e2ad864d0b85 0x14ea326c95b14bd 0x125c4acc53512b2) (w 0x9c429a495b84e2 0x2b5e0f6823495ab 0x14d456a826f0231 0x99c136811895ab)) (q (w 0x2b6e259818095b3 0x210256ec2c10529 0x1143f5486190c2 0x9cc29b4adf8082) (w 0x2b8e32e84fc95c3 0x1a5a572c2690231 0x116a573c6cb0246 0x262e02a83351316))) (q (q (w 0x2ba64e280b50805 0x18b6275862d0351 0x262a575c5110a69 0x1aac33186a70856) (w 0x1ab610986ad0cea 0x48c24f87cf0465 0xa4a3e7c1ed08ce 0xed430a498b857a)) (q (w 0xc640a2849306ae 0x11e425684ef09d6 0x5a43e781a908ea 0x1874306857308ce) (w 0x8cc2d787ad0b66 0x153a30ac12303da 0x1d8c22d47cf857a 0x1d8e05483f31292))))) (q (q (q (q (w 0x25be109856112dd 0xdda576c5610e39 0x15623a4c1ab0e92 0x48c37747a38f46) (w 0xe2435646a18d42 0x268a331c6630d4e 0xcac38146ad8746 0xd1453549a3864a)) (q (w 0x13f423e808d0012 0xf2c4108ab90e06 0x1fac4d182eb126a 0xe8c20e87f70d5a) (w 0x2bbe0fc88c29347 0x2a8a4aac49712a9 0xe5c3ce4af18156 0x2bce3f186be8f3b))) (q (q (w 0x222257ac15103b9 0x5cc393488984ae 0x136c47a4af78576 0x13f247ac4c1120a) (w 0x12ec0c04af983fa 0x45c3fe4afb901a 0x253e4a7840e8ffb 0x221257ec26314ed)) (q (w 0x10bc2ec42af855e 0xfe442148858866 0x4600881269087 0x912093c08103e1) (w 0x217c28041f19562 0x1874254485f83fe 0x27c061810495ff 0x140441d83ac9603)))) (q (q (q (w 0x10dc1c488749607 0x128c2074b058cf6 0x9bc29b44a38a8a 0xa943da4b078a2a) (w 0x1ed62af85590b9e 0x143a584c42b12c5 0x16342b64b0b876a 0x2c3610985588b1b)) (q (w 0x171c587c2130af1 0x14442a84b1185aa 0x2c560f685ba9627 0x21d258bc2a90ad9) (w 0x126429e4b198856 0x11e418c84929637 0x84c3da431988ea 0xfe61fc84588927))) (q (q (w 0x13ba0d1c1690345 0xa2a22cc4eb1616 0xd5c264446988d2 0x2b523dac4ad0952) (w 0x1d842a84ad5892e 0x2c7604a82029617 0x2c7e26b846f0911 0x22d2590c1690501)) (q (w 0x21410548b58426 0x2912105c2850502 0x153a591ca430446 0x13ba592c227044a) (w 0xcac4934b2788ce 0x22ea493c59115d6 0x16445758b130656 0x127419585369653)))))) (q (q (q (q (q (w 0x2812595c23f0a3a 0x2cb608b851d0442 0x1322597c1f51185 0x147450244c9917a) (w 0x212430d84ac917b 0xd642464b3188ce 0x8941224b33877a 0xcd43e64b358442)) (q (w 0x2cde09589608f9b 0x2ce60d6811b12c1 0x1b9a3dfc7bf0d89 0x237259dc7010852) (w 0xe2436948dd82ee 0x2cf622e845f07e2 0xa5414d819705a1 0x7360e682d8967f))) (q (q (w 0x13dc01d4b4184a6 0x126429d403b89ea 0xe1c3ee4b4385d6 0x19ba177c2ef07de) (w 0xfbe59e845d07e2 0x2cf63428a91127d 0x10dc38086d5127d 0x19b21f7c3ef167a)) (q (w 0x65440947db8fb6 0x3cc14a493f924a 0xf2c54c4b3d81f2 0x2d1e1c486c8968b) (w 0x2d2622e84610852 0x14d41e2832b0805 0x10a42f74b4b8a6e 0x2d36214839a8bdf)))) (q (q (q (w 0x1b0a1aec25506b9 0x14442ef46c384aa 0x191e32382928bbf 0xe7602284b70739) (w 0x199635a80550cc9 0x19c633884290cd1 0x2d3e34182b50df9 0x12c609185310961)) (q (w 0x922298c13112c1 0x6b416c811b049a 0x2d3e5a782d496a3 0x2b7608c8ab115b9) (w 0x1682518c2c31461 0x88c08c4a8d951a 0x69614e81a496a7 0x14da5aac0030625))) (q (q (w 0x4dc0044a999532 0xe1c1fc4b5788d6 0x103c17c840c87f3 0x95c1f8852a85f3) (w 0x7e414a4b598aca 0x29e62b28a7896b7 0x13e427d80950e79 0x2d0e2d28b4296bb)) (q (w 0x14d228ac5150a69 0x10ac33b44f389e6 0x2d86222855296bf 0x2a1a5b1c1950231) (w 0xaf44a34b658246 0x199c58286de96cf 0x2c1616581188ccf 0x4625b4c3f10e31))))) (q (q (q (q (w 0x28125b5c2cb0592 0x1bf25b6c1170592 0x5a43794b6f8aba 0x199c3634b718d5e) (w 0x45408b81de8d8f 0x1ece0b487b296e7 0x225bac11b02b9 0xbd43764b778692)) (q (w 0x2dee1fe86d296f3 0x19ba5bec3fd0d61 0x117c5bd838907fa 0x1f6c38e466f88ba) (w 0xff61fe870096ff 0x118422e84290da9 0x2e0e21b86829703 0xd3c1804b858dfa))) (q (q (w 0x19bc21483fc970f 0x1b7e1f986de9713 0x2e025c5c1d90231 0x23ac3264b819712) (w 0x9a408a814902aa 0x2e36387845c9713 0x33c14b471b8e36 0x2e460ec87da971f)) (q (w 0x296a5c9c4290dc9 0x2e5657585910656 0x16444bf84990805 0x12ec44c4b9795d6) (w 0x1924045893d1056 0x2dac5894899800e 0x1be249ec5111696 0x17be37e86e50bde)))) (q (q (q (w 0x9241f580210fd1 0x296424285009733 0x13ce23d84f29737 0x2e7652f847f0e05) (w 0x1222243c48707d5 0x2e74296824107be 0xe8c5cd84f3156e 0x222c2408a5e87bf)) (q (w 0x13ce135824714b2 0x14d41ee84810491 0x138c2798a631106 0x228452f44f384d6) (w 0x1ba45098b489143 0x19c63378b810ce2 0x14d25a4c26515c9 0x2e640a78b8194c6))) (q (q (w 0x11aa5cdc2470492 0x9ac39b8b9d890a 0x2e7e0fe8247101e 0x1be25d0c1690f45) (w 0x2712416c6fd105a 0x2e8e32488ed0042 0x2e961f683e707d2 0x2aba298c1150a61)) (q (w 0x12043264aaf83e6 0x2e9e26b826b155e 0xc3446a81590911 0x7ec11d81730012) (w 0x1bea5d4c295052e 0xcac47c482d905a 0x7cc326849d05ce 0x177247cc26b10ba))))))))) (q (q (q (q (q (q (q (q (w 0xfa22eec5fd0712 0xb243e44bab860e 0xf7c44547c98412 0x11ec49e824909f2) (w 0x2bac2c884970902 0x230420243df8a22 0xf9c1f583230906 0x255e4ab8a04975b)) (q (w 0x14442c8888b09f1 0x2ec6165892c975f 0x23261f388c907d5 0x1fca5d9c5111485) (w 0x101438982e5069e 0x1c4e001830912ce 0x9225dac24b1012 0x147c5d84bb78e76))) (q (q (w 0x2a8228fc2cb099a 0x14dc28e8961029e 0x28643554a5f94be 0x1f1c55585208d57) (w 0x9240a48ab08f8f 0x1cda50cca47048e 0x77a550c91108d6 0x8ac2cb4aab833e)) (q (w 0x29144b04bb996e6 0x2ef6010813a9777 0x2a5642e8a9512c1 0x1be4379850513c5) (w 0x1dbc55781188a0b 0x23ac09881fd09ae 0x2abc242852493c7 0x2efe26b81fd11d6)))) (q (q (q (w 0x15e42fe83ef0d8d 0x1b1e1938a3e87df 0x2752279c3a309e5 0x4ec001801901ce) (w 0x2d45cc82490746 0x238c51749d59126 0x2251fc209000e 0x10dc5484bc1868a)) (q (w 0x20bc38e86d58daa 0xff421b8a109787 0x15e42fe8bc30cde 0x2f1e26e8b7e978b) (w 0x16b60b485ad12a1 0x19b426381c703dd 0xa142a2820f010a 0xb8414e85431642))) (q (q (w 0x5a45c185ad037e 0x1abc2bb84e5045e 0x17fc3b286f30dfa 0x2163ed84610c0e) (w 0x2282107c3f30db5 0x2141f6820f09e6 0x69c08484d709ba 0x13ce1f986d8810b)) (q (w 0xfb436e80b5176d 0x21426e8bc30b5b 0x4244f640858212 0x2d45cd89d48bff) (w 0x199e1f986668db3 0x2992354c3f30d51 0x136436c85ff0cce 0x2f140d380850212))))) (q (q (q (q (w 0x138a2ffc10909b2 0x229c3414667834e 0xfcc33d445788ae 0x115c43a84370cf7) (w 0x1b7c35485370a06 0x4ea22bc9ed07da 0x290c53187fb059e 0x199c22b80b50492)) (q (w 0x69c08488a903ea 0x27b2167c5ff010a 0x1d342ea44578dba 0xe441d18a131612) (w 0x27ac1f68a1107ce 0x115c05a86fd0d5e 0x42445481e5059e 0xb82042c085034e))) (q (q (w 0x2eec4548b730442 0x17fe38789ec859f 0x2ee429a42cf859e 0x12044b0464d8c9a) (w 0x27b41f685371772 0x21408481a70c9a 0x12042d689ec8903 0x21408482cf0212)) (q (w 0x275a042c10b034e 0x19e2167c009026e 0x120633e86810f9a 0x25fa2d6c0df0d59) (w 0xe8c55c88c90aae 0x1a0626c8bc48aaf 0x22e236cc07109c5 0x4242ff474d8746)))) (q (q (q (w 0x29fa042c08504d6 0x35451845ff86c2 0x76e0ed8b8a8f9b 0xdd2450c2251479) (w 0x1134584437588aa 0x147e08b851e914f 0x256a454c08d1559 0x7cc430495b822a)) (q (w 0x210e228884290c3 0x6da1fcc56107f1 0x80457141b781b2 0x190e2b0864293ab) (w 0x2d32227c44f0ec5 0x158442147638aba 0xfe622883f89087 0x6c2228c455149d))) (q (q (w 0x114c31941b184ca 0x18ce2b1888888a7 0x23d2226c44d0ec5 0x115417c47638996) (w 0x11561c4837685f3 0x138a444c03f13a5 0x2438a80450702 0x144c2018323064e)) (q (w 0x2b0c3b389e31486 0xa5415d829b11d6 0x28cc292476783fa 0xa6c15c8767177e) (w 0x224c08080fd052a 0x2e7a3b3c1fd048e 0xb6c488829501fa 0x1d9e0fe87671692)))))) (q (q (q (q (q (w 0x7c64ad8ba703e1 0x2ddc47ac9d30011 0x278c51a887493c7 0x23d24f1c4d90fb6) (w 0x17bc36d48f59782 0x200c281839a8bdf 0x28d42f783ed0dbe 0x2ac4f184e311ea)) (q (w 0x92414e809f0162 0x2e240a784990b2e 0x193449f81f111f2 0x2143b3810b0212) (w 0x42422b41f1834e 0x1bb20f8c1f10737 0x1de222bc6fb0a0a 0x91c00c84e303f6))) (q (q (w 0xf04174834c8933 0x115a1a6c653075e 0x1b7422e85fd0c56 0x91c12481e51646) (w 0x38451a80fd0ece 0x7c40d38109010a 0x7c406c80dd059e 0x2c8c1f74505810a)) (q (w 0x135c123824909b2 0x4240f880fd0a0a 0x69c04287670216 0x7c4135839a83e3) (w 0x464098849883e3 0xf40f982491026 0x91c0fd80190012 0x29ba1cdc5a7016a)))) (q (q (q (w 0x2d407f80e1143a 0xda420f886a87df 0xe6c47487ff09aa 0x64004803d007e) (w 0x91c0fd83ef0b4e 0x29121cdc0b50492 0x9240f9839b174e 0x221cdc0b5048e)) (q (w 0xf40fd8ba90db2 0x2d414b8295111a 0x69c23784998b4e 0xa3c025811889ab) (w 0x3641f7886b0496 0x2d426a80e101ba 0x994134810b0212 0x1a0416d826b05be))) (q (q (w 0x424085839b04d6 0x12e0f88085034e 0xe6e45c801b1351 0x2a8414a81370ef5) (w 0x2d2413582bb15ee 0x12c0fe880f048e 0x12e04281f1016a 0x7cc5b384b313ed)) (q (w 0xaf44678295032a 0x67c5b340858096 0x7c615e8aaf13ee 0x3f40f889f51431) (w 0x12c52381a7010a 0x28242108b60810b 0xb944eb817b008a 0x14ec3e8851b0806))))) (q (q (q (q (w 0x7ec0a481550a6a 0x233c14a893f0232 0x7c65238109057a 0xb3c3ff87f309c5) (w 0x11141b083650012 0x67c0ca85531596 0x37406c8a190492 0x2dcc0f880fd01c2)) (q (w 0xaf40d38a47010a 0x21608581090096 0x20ba0f8c19b0231 0x7c444084d58e52) (w 0x99413589f70dba 0xaf4084808504d2 0x2dcc56640858096 0xb8408581a70a0b))) (q (q (w 0x14842a845ef8096 0x135441784390846 0x77c5b98a9e8873 0x69c17085ef0a3e) (w 0x148608580850096 0x1f6c3a984d3116d 0x20bc211841d0e3a 0x1b74085810909aa)) (q (w 0x148602585210596 0x108c20f834316fd 0x10e22f7c4d5105e 0x17bc290826505b6) (w 0x1b7408581090096 0x82455d80088873 0x45426a80df01b6 0x1f2426e885c8a43)))) (q (q (q (w 0x1c7406d84230fb6 0x69c29084d5105e 0x42c08480850096 0x10e621c80fd0dba) (w 0x1bcc24f84670dfd 0x1bb428184c316d2 0x15442a986db0d5e 0x108c30d87db09ba)) (q (w 0x12c41788490e3a 0x93436e810b010a 0x462290c43905b6 0x9a413285210a3e) (w 0x2f0221cc04b0872 0x1d5420f841d0c92 0x165c2a484e309aa 0x297c0a4812f07da))) (q (q (w 0x45429889611486 0x2f1a26ac26b0212 0x21426a8a950216 0x12c21c826b034e) (w 0x1aa45d084f28a43 0xb2c17081bf0a42 0x9ac4b0811b0232 0x12c042843909aa)) (q (w 0x2dcc54944d5834e 0xfb438e44f38592 0x135c26c8a5f0fb6 0x69c08584f309aa) (w 0x12c21c826b010a 0x2c0c25d8b9c810b 0x3f407080d90496 0xaf40fe8727052a))))))) (q (q (q (q (q (q (w 0x2c402380088873 0xd8c1b6810101fa 0x154c0a484d30492 0x11e089889305c2) (w 0x107a1b6c1a30de5 0x2c0c07e80b11782 0xa741b681e5048e 0x224c4178423008e)) (q (w 0x138c235811302fe 0x10e436e86af034e 0x42c5e3804b010a 0x263c17040478dba) (w 0x108c1b68119053a 0x21740f286af105e 0x12c0428439034e 0x42c5e380470dba))) (q (q (w 0x14a437d40478dba 0x108c38885510a06 0xb6c36e882f0cae 0x13cc0258047049a) (w 0x11e085804b034e 0x10e63768a7b0d9d 0x1b7402384d916fd 0x12bc23540478216)) (q (w 0x2d2c5cb881709ab 0x9ac1ef8511127a 0x11e0258085008e 0x2b12042c1950301) (w 0xb841b4849913e6 0x14144fb846f0aa2 0xaf427980b50f8e 0x4dc38984e28933)))) (q (q (q (w 0x282c07080d90012 0x203c39382950082 0x2d415e849903fa 0x24c41b644998216) (w 0x108c2a8829d05b6 0x2d43e3882f0d5e 0x11c24c810b09e6 0x28ba1b6c1a70096)) (q (w 0x1c0488095107e 0x1d2c5c645058412 0x1486509842b114e 0x2e8c47785050ed9) (w 0xdb41f683e907ce 0x126408584f3016a 0xdb60d3804b008e 0x1b408280c30b75))) (q (q (w 0xb6c12487130012 0x79427a89cb053a 0x23241d183a7176a 0x11ac35784e31182) (w 0x69c24c8109016a 0x1416025804706da 0x13d40988b051395 0x69c27982470492)) (q (w 0x18ae5d6839f0746 0xb9424084450fa5 0x1cec3728405114e 0xb6c4e585a90496) (w 0x17f42fa86190c56 0xe7c3ed866308c2 0x2eb426e83910746 0x42c08480b50a0a))))) (q (q (q (q (w 0x11c1b681a70932 0xe8c29044818096 0x28445be83e70722 0x12641b6848107da) (w 0x11c05a804b034e 0x2b9450c436d8212 0x238c4e1448193ea 0x42408c85ef04d2)) (q (w 0x2d408584f30902 0x11c1b6851f034e 0x135c2408ba50096 0x2d408584f306da) (w 0x12660d3804b008e 0x141637288a70d05 0x147e1d185570fd1 0x155e3f38a890fd1))) (q (q (w 0x11842fe85f50a09 0x2df2282c7db0d5e 0xe442828a110a42 0x120424c851f0aae) (w 0x13cc1b684d909ae 0x11c05a804b034e 0x2e621b6c10b0212 0x24fa240c24714c2)) (q (w 0x91c50c81fb07de 0x28ba24cc0b50492 0x24404a85a71376 0x12641048005000e) (w 0x13cc05a826b048e 0xf7c5d942098216 0xdb413582490412 0x11c05a804b034e)))) (q (q (q (w 0x12e2338452808f 0x8263ff84d90695 0x1b821b6c65b158d 0xf7e1eb894905ea) (w 0x1a0a24cc1fb0011 0x11c34845058212 0xa0c44789628a3f 0x2162290c5b90bea)) (q (w 0x45459b4557873e 0x14c613485308b53 0x22ca2dcc3a30835 0x208443745ef87da) (w 0x16a613485a88c57 0x2dfa326c0b50491 0x141c246465b8216 0x198e08587da891b))) (q (q (w 0x1c3c28f84e10cb5 0x196e0fd8ace8a3f 0x20b2340c1710231 0x7fc46546a98e1e) (w 0x107a36cc3a71272 0x90a370c34501be 0x6de0fd80ab036e 0x147c35f82630d51)) (q (w 0x23ac0dc883c8487 0x203450787370a4a 0x218429246a983fa 0x1bfe0fe871508d6) (w 0x1c4e0fe8723101d 0x226400480dd0dfd 0x90e12186a90e26 0x1aa61a4834509c5)))))) (q (q (q (q (q (w 0x1bf435782a515f9 0x15e42e386ff8d7e 0x2022121c51f0486 0x2239dc1fb015e) (w 0x24220dbc1b70f02 0x107a391c1fb0e46 0x1144208b030a92 0x1c5414a829b08d6)) (q (w 0xa5c1628adc8e97 0x1db6033810c8ecf 0x4123a5c1fd0e95 0x5cc56e47c780ba) (w 0x1c3a547678ece 0xf44c0810c8e97 0xa523e4c10500ba 0x171c53b47d38932))) (q (q (w 0x11414b8579053a 0x1be41b686e513a6 0x98c00386db0e96 0x90c3e4809f016a) (w 0x15321b6c51f0d7e 0x1ca4281841f096e 0x98c1af85c90846 0xa6c36e829d058e)) (q (w 0x7ec39d87d3119a 0x1afc121836d0012 0x1802121c77d0a3e 0x108420f83910846) (w 0xfc41f386da86db 0x98c3cd45c987da 0x2bf2300c1070cda 0x171c30086830546)))) (q (q (q (w 0x1abc28f86bf0af2 0x1806151835e8af3 0x20bc06d80cb0e51 0x15e434845c98b92) (w 0xe7c27e42438486 0x20b65af86b88af3 0x1ad2430c43d0839 0x21ae35e86b9154a)) (q (w 0xbd4447c4e10d9d 0x27c36d86dd07ae 0x1cac08285a70be6 0x1b72449c6ed00d6) (w 0x2bb42f283ed10fa 0x19c36787db0e56 0x2405581050ed2 0x1802121c2431126))) (q (q (w 0x37c35786830e52 0x180635f80dd019a 0x2404580930b91 0x22e28f82430c02) (w 0x1da2121c06b0b4d 0x22c37d45c98156 0x1806419879a8117 0xec417383bf152d)) (q (w 0x224e1cb8b269067 0x41244cc42b0cfd 0x1c8435e476d8eda 0x1fa2459c6bb0d82) (w 0x9840e648339066 0x7fc3248500839b 0x11400389d284c3 0x1f4a45bc8810fa6))))) (q (q (q (q (w 0xd244e947d392da 0x19244e248b9800e 0x232e4fd86b48c93 0x19a20f7c18903dd) (w 0x24c2804669968e 0xf42d348e38122 0x1ab201ec8b71102 0x1c9414148e9815e)) (q (w 0x23d62e685c105aa 0x1fea39bc7371585 0x23e600289bd0762 0x1c5a1cdc0050735) (w 0x5dc14d493181be 0x15e628b8578927b 0x23324b6ca0d04f5 0x263e071898183f6))) (q (q (w 0x26a600380e513a5 0x26ba20dc3410835 0xe943e549af815e 0xcde20d83369377) (w 0x29bc0fe80dd0ee5 0x1dce1a289a88837 0x1a7c37681230e69 0x24de05689368e6b)) (q (w 0x1d124e1c9950209 0x2343b4474581be 0x1cd639a869093a7 0x21e2381c9c10e05) (w 0x1ec427d48798612 0x13fa3d8c537104a 0xfa227fc3c10796 0x5ec00449c188fe)))) (q (q (q (w 0x27ae038810493c7 0x1b0c34a49ed8166 0x6c00b83e893eb 0x156e2ad86fa8037) (w 0x169c1f4801b0625 0x207422f49f7816a 0x189a4fdc2130212 0xb9c2214a1d8426)) (q (w 0x177422f4a3185ca 0x1776109838900aa 0x279e109812313cd 0xe141c389710a19) (w 0x21d42e787650772 0x1564424844d0b56 0x284c41743b98426 0x173c37f86fa8a1b))) (q (q (w 0x84c2ad827d0ab2 0x1bfe08484468ab7 0xe9c101455b8ab6 0xa9427283b892e3) (w 0x149c21186cf0d7e 0x2342eb43b98ab6 0xee42af86be8ab7 0x11f427c43b98dfe)) (q (w 0x9bc4b846ff8a66 0x220c29b84f909f6 0x1bfe37f83e29107 0x1b9243ac21310e9) (w 0x26b21dcc6fd0772 0x25c649b83e7016a 0x2d40738b5507d1 0x211437a40e793ee)))))))) (q (q (q (q (q (q (q (w 0x84c395863f0c06 0x1436109850c908b 0x1e4c38dc2130e35 0x1b244538678935b) (w 0x26b621189ac93ef 0x24ca519c2131719 0x258c341493385ca 0x28f6109872b0bf2)) (q (w 0x9ca4e0c0b51381 0x1cf42bc89cb044a 0x209429985911382 0x13ea4e0c9370a22) (w 0x270423580e70e7a 0x24cc2c88511126e 0x39e1dc89ad04fa 0x29ac27d83a70bad))) (q (q (w 0x22ec24a846308d6 0x14cc2c8827d01ce 0x39e1dc89ad0a22 0xa2c13984af1649) (w 0x200a2ebc463016a 0x270626b85111266 0x22ea2b2c5650d7d 0x164407389c10bae)) (q (w 0x26b42888533104a 0x120c4b840e78772 0x42407345d787c6 0x175e2eb885892e3) (w 0x189e109862713ed 0xe4431388450a19 0x9f421187950bae 0x28f22ebc9711266)))) (q (q (q (w 0x21641c886e50f2a 0x175c211893309ae 0xbaa2ebc0e70212 0xda424a847d1016) (w 0x2dac5d88a3708d6 0x2094441826f0232 0x175c28885910a66 0x39e1dc827d01ce)) (q (w 0x39c1e289330809 0x175e52586b488fb 0x84c211879311c9 0x84c417462781ce) (w 0x1cb639686be8f27 0x11f2405c35d05b1 0x117223ec6270212 0x1482313c2130aca))) (q (q (w 0x84c22e45218192 0x1a0c1098520905f 0xfb431385fd0a43 0x116a313c29d0a22) (w 0x14842fe82130cc6 0xa7428883ed0c4e 0x14441e289cb0dca 0x39c23e84230772)) (q (w 0xf1423e840105fa 0x1b12073c3b901ce 0xbf63c787010ac6 0xee640787f50e25) (w 0x11f61f184830c55 0x1a7a290c41b0011 0x48c330462784aa 0x23744a6462b8cd6))))) (q (q (q (q (w 0x175e5bd85d68cc3 0x203a335c7330f4d 0x2192380c137016e 0x13dc59e478f9116) (w 0x39c22386af08fa 0x11f41e2840488fb 0x21142eb447d9462 0x2084437839105fa)) (q (w 0x2217ec42308fa 0x11f646e866101a6 0x17f430c8aa70de5 0x35414b815f08ba) (w 0xfb4232881d0012 0x34c4c640d58426 0x227421186cf01aa 0x39c22386af108e))) (q (q (w 0x34c27b885681a7 0x34e07384470d5e 0x7f456c81310489 0x111c07c80d281ab) (w 0x6a41268b7481a7 0x181c2e785a305b2 0x46424b87db13f6 0x1ccc0af81730d7e)) (q (w 0xa5c0f08af30052 0x20740678107052a 0x1abc014c9910d22 0x78607c85890846) (w 0x6aa22ec7cd0231 0x4140af804d151a 0x41c059829715e6 0xa434880cf0426)))) (q (q (q (w 0xa61f6881d0846 0x16260fe878f1055 0x1abc0f080f90051 0xbf451884df01a6) (w 0x424372844701ce 0x33c4b44029888e 0x7860678a2081a7 0x1abc0f080f908f9)) (q (w 0xa427180e7088e 0xbf60bb80088053 0x39c358842312dd 0xf041e288588baf) (w 0x198600d80d28c33 0xa6c15f84bb0a49 0x198442742bf852a 0x216415f84f70982))) (q (q (w 0xd8430c80cf080a 0x111c30c844306d2 0xa426b8a310bae 0x198620283b8857f) (w 0x1e3e1e083cb15f1 0xa5a073c0e70d5d 0x22a23e6c0cf01f2 0x34c082800901f2)) (q (w 0x48c34f40d3819e 0x1340d787f58dda 0x57c0bd80d31043 0x15642d186910f9a) (w 0x200a069c81d0426 0x111a278c85909e2 0x135c07384db01a6 0x34e22381090052)))))) (q (q (q (q (q (w 0xf2c491882515c1 0x278c26045598782 0xee42788939016e 0x1c9c07a88108773) (w 0x111c1dc85890976 0x136c1b083691462 0x135c069878f0886 0xa60738029057e)) (q (w 0x18ca069c2130cad 0x1e5438d40f58426 0x29f21dcc423057f 0x110e15e8a0512ae) (w 0x249a223c2131061 0x222c3b644f182a2 0x230427c89cd1006 0x144407384df08d6))) (q (q (w 0x162601483b91266 0x1ea2acc3c50ab1 0x2bac57a81571452 0x289a319c47b0232) (w 0x273444581050f92 0x43438f863309f2 0x14444e582c50582 0x14442c489d509c6)) (q (w 0x1564222836b06ca 0xdae01483b901ce 0xfb457987750d7d 0x18446d45598426) (w 0x1626414805d01fe 0x56e211815b0ab2 0x2bac0ab85890219 0x1a4427884bb02b6)))) (q (q (q (w 0x2094222829d09b6 0x272c16082c50232 0x39c26b89330c32 0xa4288836b0516) (w 0xf0437f415b8772 0x23cc49989cb1006 0x56c15e87cf06d2 0xa41dc851101ce)) (q (w 0x125423587b082b7 0xdae28888f30a66 0x133425a89fd0231 0x2ca4411836b0516) (w 0xb1c45d85110882 0x7c407988ce86d7 0x2ca4411836b04de 0x10fc163891d1176))) (q (q (w 0xee4288815b0882 0x1c9a0adc02901ce 0x14821b5c9210082 0x10fe0ad85d70e02) (w 0x288c0f5836b0011 0x10fc23584e31082 0x1b640ad85d703fa 0x2d4330443f82b6)) (q (w 0x156616289108883 0x24cc26b84db0881 0x56c2eb843f0f1e 0xb1c0678920887f) (w 0xa40ad85d7087e 0xb1406a8118887f 0x1c04004836b0582 0x3562888af9074e))))) (q (q (q (q (w 0x2b642c8888b048d 0x2be406a846b0ab2 0x39c28889e503fa 0xa6014815b087e) (w 0xa442c861914a1 0x39e10983d281ab 0x103a0adc21308c1 0x84c20643d38426)) (q (w 0x102e109840a881b 0x116a207c21308bd 0x84c1eb443f8426 0xf6610983d887af) (w 0x10421eac21307a9 0x84c1bb44118426 0xde6109837886ef 0x1dd21bdc21306f5))) (q (q (w 0x84c2e844418426 0x117e109885288b7 0x2122230c2130e31 0x84c39545898426) (w 0x175e10986588ba3 0x2142007c213001d 0x84c04146338426 0x14e10980528107)) (q (w 0x21f232bc2131189 0x84c1af46598426 0x1986109871c86bf 0x63a25ec2130979) (w 0x84c4b1418f8426 0x1bfe10987208db3 0x190a380c213120d 0x84c52e46438426)))) (q (q (q (w 0x1c6e10987488e33 0x170a32ac2130ca9 0x84c2dd45c38426 0x1c76109894e8b77) (w 0x128a390c21315d9 0x84c0d144a38426 0x194610986508347 0x2cc2395c2131631)) (q (w 0x84c3d147498426 0x12c610984b08eeb 0x19ba327c2130c9d 0x84c53c466f8426) (w 0x1e8e1098b148f1f 0xf7a023c213008d 0x84c22a43df8426 0x1ec610987d888ab))) (q (q (w 0x212a338c2130ce1 0x84c28f47c98426 0x22e109808a8a3f 0x22ca300c2130c01) (w 0x84c43547cd8426 0xdb6109836c8fb3 0x1172109c213130d 0x17cc1eb445d957e)) (q (w 0xb60168022903b 0x1c72289c5131049 0x9bc44f471d8192 0x1a02411ca47057a) (w 0x291c526882304de 0xe6e00b839a8d03 0x20c61fb83fb0bb1 0x1c6a422c4df0d21))))))) (q (q (q (q (q (q (w 0x14da423c33502d2 0x1222424c26714ce 0xc4624b890f0622 0x103a244c0b712d5) (w 0x6f2425c385084e 0x213e0bb80e5134e 0x103a428c4630939 0x168c5a847898f12)) (q (w 0x3743a348538b9e 0x21660af82908e8f 0x2022432c1690c65 0x2b0c1f745fb8bf6) (w 0x21ae4a486b887df 0xdda437c1fb1581 0x23c32945c58b8a 0x4cc24c487d81c6))) (q (q (w 0x107a441c249048e 0x1d2c58182d101f2 0x1d2e49081fd08d6 0xc4244ec4db0ca5) (w 0x13642ff48b38262 0xfbc12445ff8702 0x16421f7c0b301b2 0x111a45dcbaf122e)) (q (w 0xbd437748c1872e 0xd2e1b0834a8ddf 0x103238fc71f0aa1 0x27f444f48c58186) (w 0x237614986ae91b7 0x26a2472c2c5052d 0x18b2483c181008a 0x1a52316c12303da)))) (q (q (q (w 0xd744fa490f8152 0x247623d846a86bb 0x14ca49cc4db0d21 0x29441d5494d94d6) (w 0x72c2b743ab8a36 0x5fe483817e8397 0x1d440480910209 0x241e0558007000a)) (q (w 0x1d9a46fcb0f11bd 0x265438b494f81ba 0x1405888ec92c7 0xbce179847292d7) (w 0x16221ecc5f307b1 0xbb458f47998f32 0x25c62f185d692df 0x20ba403c8070bad))) (q (q (w 0x8944af49878852 0x45408b81dc92bf 0x1456137851483bb 0x175a4d3c26f05c1) (w 0x25fc28949ad8c3a 0x270604a82068a27 0x4624f1c42b07a5 0x281411189470f2e)) (q (w 0x45c45e49e582e2 0x12460a28490917b 0x1182118c2310631 0xabc53b49f584b6) (w 0x201e19a8806855f 0xa5428088e31591 0x105404983ac93ef 0x10a443a49fb8782))))) (q (q (q (q (w 0x1c3638687d8944f 0x81a3eccb71035d 0x1622518c3a50746 0x10dc43a4a3d8e9e) (w 0x3244f14a4f8aba 0xbd440e85d093c7 0x294626f808a903b 0x2976099877d0fa5)) (q (w 0x297e16082c50231 0x6da52ec12b14ba 0x4cc0958119044a 0x896099877c836f) (w 0x91c0f28b2308ad 0x18bc2e782d5049a 0x136c14e80d3161a 0x159435f82251022))) (q (q (w 0x4d40db82bb032e 0x4cc3e941b794ba 0x6de099877d036e 0x6dc506890913f1) (w 0x1e5428f42258f02 0x218e0db88631213 0x2b34069862f08ad 0x220e3c0888293f3)) (q (w 0x89252ec1bf11bd 0x7cc55889470512 0x34c31784571106 0x136c26f88630aca) (w 0x8960f281b7101e 0x27e4530c06f0379 0x115c1128171058a 0x137c26d80d30c5e)))) (q (q (q (w 0x7cc0f281b7101e 0x15943c081fb0012 0x6fc530422590c6 0x218c35f856511be) (w 0x9b408c8171049a 0x240f98883044a 0x8960db878103f6 0x92a22bc8a1128d)) (q (w 0x24f20dbc1b7044a 0x2ac05880090efa 0x8960db823d036e 0x218e28f82bd14ad) (w 0x218c2b280b114a1 0x27c45514863836e 0x8940db886f10c6 0x218c0bb888690c7))) (q (q (w 0x2bc40db4863836e 0x8ac54d4883844a 0x4ac1488767148a 0x218c11281b70482) (w 0x137c001877d1022 0x1b923b3c88302ee 0x1f444388453066e 0x55429d853507da)) (q (w 0x119c14b819d0232 0x7940f986f309c2 0x1d9c12284db037a 0x204426f86f90dda) (w 0x2d43be806b0db6 0x218c11281b7013e 0x220c0bb80070006 0x8964d684ac836f)))))) (q (q (q (q (q (w 0xcde3a3817b11ad 0x18ca0f5c1eb0839 0x15d456b445383da 0xcac24e457587ae) (w 0x38c32e86528c67 0xb1c5c74767800e 0x227c02189d690c7 0xb1c42b4883852e)) (q (w 0x22860bd89f090af 0x8da46bc3c51395 0xcac54c493d84aa 0x7f44ac849d05ce) (w 0x18bc49449ad83e6 0x27c65a28b4a9253 0x2ad41d783bf0a6d 0x1e4c54283d4877f))) (q (q (w 0x6f24fcc0d30eba 0x1ada528c8a315a6 0x1b0636086b790d6 0x1a2a435c0b10931) (w 0x1a24347868d0096 0x1ca43c946898d26 0x1bb2345c565020e 0x1b6c37986e50096)) (q (w 0x7f404f81e50df2 0x11a025c0b507da 0x1594330468d96de 0xe3c486468f8706) (w 0x1a3c0858a4705c2 0xe3e193849d02aa 0x1942346c8cf0d19 0x159434586c115e6)))) (q (q (q (w 0x114441829d0d1a 0x1b40f9838f0702 0x14ec4f0853701ba 0x90427086890096) (w 0x8f40f281fd013e 0xe3e05a886b0006 0x2dba345c5650ba1 0x4640238155148e)) (q (w 0xe3c2f9868b127e 0x794344804b0a76 0x37411e809f03e6 0x7f405a886b09c2) (w 0x12c05a820e8097 0x24fc08c404b89ba 0x21ac06e823d03e6 0x40452884e2871f))) (q (q (w 0x22cc120823d03e6 0x11bc4358003071e 0x1e4a1c7c0b503fa 0x83c51a86898aca) (w 0x253c08c817308ba 0x2d400184e30622 0x21ac025838f08de 0x11760fe81f30482)) (q (w 0x75c4ac88630219 0x6760ce811902aa 0x5dc03581bd0fa6 0x7cc0fe838f08ba) (w 0x3740018241047a 0x1b22025c04b10d6 0x83c4a441d787be 0x1b9436d868b0be6))))) (q (q (q (q (w 0x1a3434843df8df2 0x12c0bd84db07be 0x37405a809f03fa 0x22e41c7404b90d6) (w 0x7f405a877301ba 0x1eda1c7c86b0096 0xc444a783bf13e2 0x8f40f981fb0d52)) (q (w 0x22e423780030482 0x2d43b989a901ba 0xc46435804b03fa 0xe3c188819d109d) (w 0x12c45b82891112 0x7ec0fe80b501ba 0x21ac001823d03e6 0x6761e183b08097))) (q (q (w 0x137c0de81551359 0x7cc0fe895900d6 0x21ac0bb8241047a 0x250c0ce85368483) (w 0x9245688b228513 0x7cc0fe811904da 0x13c44b043118096 0x1e9408c438f8292)) (q (w 0x2a41eb43bf8296 0x1eda22ec3f307bf 0x1fcc124468d8896 0x1a4e022874a8d1f) (w 0x255a023c0470d21 0x223c02346a98a22 0xb2c0ec85968d83 0x22ec28984028e97)))) (q (q (q (w 0xcac24b84d908d6 0x9244b08aeb0b22 0x1c72289c269022a 0x1b943948381065e) (w 0x40437083270646 0x1a0c357800915d2 0x1e7c59041018156 0x119c080824703ca)) (q (w 0x140c2a4851b0df2 0x216c5b8829d059a 0x1a441708a431766 0x524098814f0e5e) (w 0x1bcc289812b025e 0x8bc36786af09b2 0x2dbc360410184d2 0x40636087950202))) (q (q (w 0x165a134c7950d81 0x46454a82cb124e 0x138426e8b6f09e6 0x40408586c10d9e) (w 0x2a52080c26904d6 0x2db2134c4dd172a 0x290452c43238a3a 0x13ce0fa8b070a2a)) (q (w 0x1912289ca570a3d 0x7cc1328aaf09ae 0x6dc0804265951e 0x225436385fe8a2b) (w 0x4ec0cf893f0032 0x92450c8149177a 0x1b3c26e86450096 0x1b043ca826b0b2e)))))))))) (q (q (q (q (q (q (w 0x145608082bd0a2a 0x147e28a8b6f008d 0x91409581b10231 0x9ac28f8ab30622) (w 0x40608085150a26 0x29640d8c04b0491 0x2bc1f5431184d6 0x203a183c307074e)) (q (w 0x22a2289c021003e 0xefa28ac86f032e 0x221dfc811032e 0x2bec415451f9152) (w 0x1c437808f0a2a 0x92c1df89208a2b 0x1c4a1dfc1fd048e 0xefc471880d090a))) (q (q (w 0x7f400285150496 0x11ac26c86ce8a2b 0x19160fe824b090a 0xfa4360c0e11605) (w 0x145416287370a5e 0x89c08c8513077e 0x92c123814b09f6 0x7f436046c783fa)) (q (w 0x1224297827a8d83 0x1b1c48884e30d82 0xefc28a81370232 0x13ec113824b0296) (w 0x40448f81fd048e 0x191632283bf0a2a 0xefc3228133123d 0x191628a81fd0496)))) (q (q (q (w 0x2cfc06e80b10011 0x40408b82c50586 0x4ea161c51503fa 0x8ac59a8a0f13ba) (w 0x1d1c349413b822a 0x1b3a115c81103fa 0x8ac004469389ba 0x2d409d8693123e)) (q (w 0x14540fe81010162 0x147a09dc6450586 0x191409d836b0162 0x16c2bd86108277) (w 0x1d2423380330632 0x6bc36581c50392 0x92c08d81370352 0x57c293800b110e))) (q (q (w 0x2c342d186b50da2 0x4042b280d30c16 0xa5402086cd0ef6 0x202202dc29302ea) (w 0x293c33b422b9162 0xe2c5058b4f0dfa 0x173c579807b0706 0x4c0678b0d0eea)) (q (w 0x2c412585fb0236 0x137442e824d0456 0x5d40ca819900b6 0xa54149815f0082) (w 0x1a4409d81010aca 0x10ec49540138226 0x16e08b89fe8083 0xe020ccca0909a6))))) (q (q (q (q (w 0x146c585422b8676 0xfc441742c385ce 0x6c60d882448a2b 0x6c2122c007131d) (w 0x4122bdc12f04da 0x15743d845fb9152 0x1916002873a8c23 0x23f233bc005135d)) (q (w 0x15744c3455f8abe 0x147e1b5851e8d6b 0x106a360c0050e45 0x1c43e441b8006) (w 0x1b4600389808d8f 0x1d8a0e6c5630399 0xb9c30c433f867e 0x186604a83e68ac7))) (q (q (w 0x1f220ccc19909a1 0x37401e44d18aba 0x13fe27f89f6807b 0xeaa19bc007066d) (w 0x5e44f243ab8a5a 0xb4c2b282d68e47 0x1cbe2b287cc85af 0x2caa30cc08d0c31)) (q (w 0x14441d5473784ce 0x1cee24b846a8757 0x223b1c4e10d21 0x1ab41f580db061a) (w 0xf4a2d6c3a30b5a 0x9ac1c745c58b8a 0x14c21c7c1151212 0x2424135849715d6)))) (q (q (q (w 0x28fa1c7c38f0a63 0x67c51b848111de 0x4041b7811714da 0x242413580b5048e) (w 0x1a4451b8b388ee7 0x9ac08b8a6d033e 0x9223bdc1bf1212 0x2e5c2d4479f9176)) (q (w 0x2424135853108d6 0x1ec602a866c8f4b 0x291c348826503b6 0x24241358101036e) (w 0x4ac32687a48f93 0x462326c90904d6 0x29b426d864d0646 0x9ac08080550d22))) (q (q (w 0x1e92326c7c91212 0x11ac2d4812b0f3e 0x1e96085866c8f3f 0x14c43cf464d8c9a) (w 0x9ac53684db0232 0x22ec5cb479f9212 0x244c0148b4a8f93 0x138c3e484af102e)) (q (w 0x14442c88aeb0656 0x4041b7824912c2 0x12be298890904d6 0x42c2f18a7b0cd9) (w 0x1b6c17a83d70be2 0xfb4080809f016a 0xb940be82088be3 0x100c0038091083a)))))) (q (q (w 0x91c24089c50c92 0x152442d84e30be2 0x4bc0a7851b0a8e 0xdbc2578a431766) (w 0x1e7c348826b0202 0xe3c2cb85310dda 0x23820bec9090232 0x1b9421f82c30846)) (q (w 0x1bcc3b98847041e 0x2a541bb84d7065e 0x168451b85e50c06 0x1dec3ed8aab037e) (w 0x44c165874b05c2 0xdbc3cf869102fa 0x1934484826b0202 0x17d8d5e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(7,827042477460455760500823244872),(8,10847144907794660253719),(9,616550965977547804638369390670),(12,101167351849095),(13,118761685377159),(14,6899911046515666509959),(20,1094496220117393614),(22,495235863741076722881387413639),(29,9187573052623585460403),(30,73148092607368896418242694),(32,9335142492817743012045),(35,106115154428032),(37,1121499123834839191),(41,12322888955985366491143),(45,9335142475223409205418),(49,788223404620783751),(57,986406528444915883),(65,846853145309220565352855535686),(66,1053939631262097546),(69,1117019163707097216),(105,3440768),(106,69521389070625237620080840),(107,1139531114798727325),(115,1540279456911474758),(120,47189460052425859839010432891090083866),(122,66524816007216),(128,12953509966),(136,222104838832168),(147,11289920815357093109783),(156,616564265785070719723181252782),(157,133603213631566),(166,13423141001),(172,15638143161),(173,193522637144144),(177,32340684347767820887670790),(181,206716307144759),(183,32038452888361113923944458),(190,1139516821080563892),(191,73148646149317538956542123),(199,562998336295403549),(204,8929291613443661979830),(206,1103514964244193426),(209,4722848401019082522671),(210,8707655931444491026493),(216,1121499123901980838),(219,12550856879),(229,15089729414860783288337),(230,1441218405574451217),(231,1918682085339255078928),(235,6937153602761000305435512970862614),(237,106114953126033),(238,105565264421038),(240,968376735967191175),(241,7505387898412236316570225952514146),(243,17833685210871661313736710),(245,9150688562879261024410),(247,282266651374322594358569009170),(248,130304208887976),(261,6368958884011645846577117779017768),(263,1753177),(265,4722780864069048614986),(270,127243722429311588778786836),(274,576519582752784426),(277,8080610766820489085070),(280,7302553858654304744000000899833896),(287,1139547610493149365),(288,76171513956544093009338519),(289,968374536943911051),(290,76473192153242926384005267),(304,8966153571994233585811),(306,9334921798841735225518),(308,5132066186432210919250982914605224),(314,136352328261814),(316,136351858475181),(324,9187568539678109270162),(325,9335174031210683580598),(343,15090877872899011051560),(351,2031708),(359,1040432681274458250),(363,175926223011888),(369,216059672625224),(375,576508586361430038),(377,13208337187768711700553),(380,856689267197407851383156326406),(382,842269349062525062),(384,7674777890850203615367),(387,8966158069548157690003),(392,1121502422638190758),(394,1035947225669755014),(396,108816532174561988472799270),(400,120410684416142),(401,1139547610627449013),(403,136903225057464),(408,225331384385924658206408327174),(411,8929282580404407320715),(415,76473229078273864857125019),(421,995415378242396298),(422,599233709255209296722970951818),(426,1630361895557636173),(430,136352328237113),(431,66526628028476),(437,1094478076094898315),(438,66196141802131443239542806),(442,12322906976431257542726),(443,1504246261309063182),(444,1504246261309030414),(445,1504245711217672206),(453,116562259992721),(454,3514641),(455,9334921798291979378857),(458,38689869442725882091987023),(461,1089990971020664967),(462,130305953980587),(469,5132066197918740406717715165331656),(476,2031837),(477,4612095889978306289712),(479,1094477526070411414),(489,1558296054712582170),(490,1540279456911474710),(491,1540279456911376406),(492,1932092074401251350),(495,1540279456911376439),(503,7932942225992777425031),(508,1585333595462557769),(510,138555109113945),(517,1558296054712647754),(518,1558296054712647706),(519,193522637176912),(520,1558295504352788506),(525,1094492919501873291),(540,12323460982407812210705),(543,193520221225040),(544,414379548592275504),(545,76473708774692820130160822),(547,576511335945879578),(548,1094495120471548054),(550,68727262109756),(551,4243165518152533147703),(552,12765628834750780792858),(553,4722884429266077171738),(554,1504245711217238030),(555,76473708765685620539859116),(556,921139219441970303187357696050),(557,576491542320398358),(558,188022327394359),(559,576527278595825714),(560,576527280542253112),(561,128107534688406),(564,9335174031210683621558),(574,8965964399368870273158),(579,1040449725516800150),(580,972895730905047175),(582,299616854830509825973505589292),(583,13208413748962376736809),(584,3874275662226906292268),(585,68723839295543),(588,842273747645841542),(589,1117020816129319062),(591,13355929156955920621615),(593,63145347830456800377835441619514777626),(600,255041945181199821217651351566),(606,562985691509047338),(607,8670992143371883397274),(612,4575283464424284061736),(616,8389328925),(618,15906685155),(628,1094503367748239538),(632,9335174031210347634857),(633,9187573049873598439605),(639,73450582465323217091780786),(642,1581084),(646,1117012562945998938),(649,1094484123408851079),(650,1585337445699518551),(655,8965964399369407094918),(656,8966085996559346057350),(658,9298276039463032750258),(668,616567892599378002565496471720),(672,63140926257734053179022696360545189960),(683,73450730016758360065032392),(684,9335147005211651268781),(685,102266997989527),(687,1441220604597854264),(689,1035949424760234190),(690,1572993),(691,213856219643910),(692,2941243),(693,222652312666118),(694,213308745809960),(695,224853617901608),(696,3449143),(697,3481903),(698,284752808613717738307371589654),(699,3547451),(700,1139544310817661106),(701,1121499123834757255),(702,11142297321521979711530),(704,3449113),(705,3514649),(706,3514653),(707,216057524879400),(708,3408000),(709,220455571390504),(710,162181455118376),(711,222656742391880),(712,1139547611231617208),(713,3350823),(714,3350835),(715,1121502422705299632),(716,2892079),(719,11437765008663691845682),(721,3547439),(722,1139547610359202005),(723,118209782169742),(724,8929093428670369226921),(725,8389353560),(726,1094501717742641302),(728,2548015),(731,3547447),(732,1094495670428688586),(733,576493741612089370),(737,563016481593065532),(738,27808651518889292021841934),(740,932345739924947091),(741,38688024574640084908032014),(743,3547457),(744,3506304),(745,26297235985448724523532298),(746,11585118278274758623261),(747,3473536),(748,224306009833544),(750,4722780857471039037457),(751,76473745663672971553325268),(753,3481935),(754,3514703),(756,186372858675272),(757,3383639),(759,118207567044691),(761,3514711),(762,3383643),(763,3416411),(764,3514715),(765,846779544618819726),(767,8154397743114857177230),(768,576496490189807633),(769,3514721),(770,11806492703664504242205),(772,34758831188952051322503190),(773,3449191),(774,3481959),(776,193522435817501),(778,297140369993872321539377389615),(780,118761685672083),(781,3416427),(782,3481963),(783,2974031),(787,12214345785),(788,11585073225236054728730),(789,8486322008206566809616),(790,2353044271366085089298874074783786),(791,3449203),(793,128108541452456),(799,4722848418613416312911),(801,544999332492476472),(802,8486470650642897944723),(803,8633923006042299809964),(806,139101174423567),(807,576493741612023834),(808,70373106745392),(809,8634062630277010899082),(810,576529479565672540),(811,1504253408134668358),(812,100953275899619970961244239),(813,968376736571383955),(814,1053958323832209555),(816,8590655568),(817,13826007121),(818,7600923328665922953231),(819,128658297176111),(820,981897978128842833),(821,73450877460084016599351430),(823,12987624833858474606684),(824,106394770402113085169074304),(827,8486488680436113793171),(829,117658213883932),(832,626472924439766858985140256943),(835,138548934844507),(836,12885655640),(837,3506368),(838,76170407264504506205298844),(839,62871780481835524919836807),(841,1892430),(844,1117010367546597430),(848,9150620988537844391975),(852,9335174031210616160433),(853,981886983817895994),(854,1094495120403939478),(858,193522435842136),(859,846816881224440323224990384150),(864,8486344547653704138899),(865,136352327213111),(867,8634062628076712550547),(872,76473192009125538680750227),(874,9298086840444423741521),(876,12765561280206010277917),(878,16644751449),(879,138552827412569),(880,120960977592459),(887,9150620954450769600583),(895,4722884455657577693222),(896,576524531696156754),(897,73450766923757856256327884),(898,9335174031760506552529),(899,118761685925959),(900,1134992872366907451),(901,2941231),(902,7018312956572696246457826399485978),(903,2031705),(904,3449209),(905,73450729886136376067539078),(906,8966176068551893532811),(907,113809789468811),(908,4362526768),(909,24181431311148993462222862),(910,27808651491857247890653213),(911,9335174031759432679606),(912,8120893520),(913,626470807011779096162210275499),(914,100615380738099),(915,1094478076094898346),(916,14631010397),(917,70374851739677),(918,105563585749051),(919,73148646198845033249505318),(920,11142315338119512449038),(921,1094477525801844870),(922,93700237342158465247223858),(923,9335174024060367970472),(924,13892731023),(925,1121524965713928361),(926,837771247731761298),(927,139104596893867),(928,2629947),(929,1139547611231568050),(930,129207382007947),(931,129205167079563),(932,4722884455657577725994),(934,1094495120403849351),(935,3416379),(936,3099395317540793450536),(937,1139531116141191322),(938,14698111110),(939,3383607),(940,1445686270402904086),(941,4722659247085215596566),(942,3449175),(943,1040432131183337622),(944,139103053766856),(945,1695790),(946,3416445),(947,8634062628076712738963),(948,113811198787734),(949,213310893555784),(950,864787346192810134),(951,869297544769192109),(952,1139516821147631770),(954,576487143736950822),(955,120409073827982),(956,113809252540550),(958,12550627462),(959,96217603424395),(960,102816082477195),(961,18136064262251954405949466),(962,18136064257745605194104854),(963,1139547611231699122),(964,184176788340816),(965,2842967),(966,34760011924706101771681818),(967,35738087718941),(968,1139547611231748312),(969,8590688344),(970,2031745),(971,1121502422705234089),(972,576524531696025650),(973,11806492703664302841873),(974,111829918476942290041921591),(976,8486484158686758821927),(977,4722884429816101527578),(978,1581072),(979,8633918497494601515146),(980,15436898479),(981,1918659564040838266886),(982,3416435),(983,11142315338119445266446),(984,79170139185167),(985,32340979549720044529565710),(986,110025605586145804856688682),(987,120960977617083),(988,31131869222130632009891854),(989,10335928343),(990,13208332681418425950255),(991,1135026965750415424),(992,4665484109443757495728421985124487),(993,139102985822269),(994,986406529451647123),(995,84672462856331),(997,990912328639144083),(999,1139544861982597307),(1000,1103514963975757970),(1002,1950091627960090666),(1003,120409074057386),(1004,11142887365091109683214),(1005,13825605713),(1006,4722762847470978908182),(1007,1058466323049865370),(1008,1139544860908855483),(1009,79169199677487),(1010,95667175825457),(1011,8486470663288824971407),(1012,8486470663288824971398),(1013,1094495120404332698),(1014,7084252354570109820987),(1015,118211594215559),(1016,121510599164104),(1017,936862535503896711),(1018,126456051392551),(1019,120410617782426),(1020,120410952851598),(1021,968389382498336903),(1022,136352328261805),(1023,1090000867967975594),(1024,121510196502728),(1025,1121530463070650568),(1026,1058466323049431179),(1027,4722852930459380867114),(1028,8486326530506415587462),(1029,11807033199945849511984),(1030,1859759),(1031,1094477526070509718),(1032,1094477526070542490),(1033,869297544030929050),(1034,139104060383445),(1035,1139547611231781084),(1036,9039899997201130422428),(1037,963886330949066886),(1038,4722830402015615115286),(1039,1139539913039519898),(1040,11142869348500019470378),(1041,626472924439766858985140256938),(1042,136905573990569),(1043,118211594494102),(1044,8154384215269987958920),(1045,1094498968359362743),(1046,981890282352779328),(1047,193522637176920),(1048,27381145676),(1049,599232500292500697545736077446),(1050,68725584314442),(1051,9335146996416430424203),(1052,120409141239986),(1053,133605831123122),(1054,134702725243050),(1055,1040449725517127830),(1056,1099011914909311159),(1057,193522167308361),(1058,1892398),(1059,264946674421302480245042307086),(1060,1121515066753458342),(1061,1585337443686146125),(1062,1139544861848600780),(1064,1049465171444301974),(1065,1072111387911986405949902807054),(1066,118761685926023),(1067,139100771729565),(1068,846779546229489707),(1070,8486331036855090659496),(1071,1094498966614499475),(1072,1139531116342124698),(1073,139100771664029),(1074,4722848400468722704410),(1075,128108541313191),(1076,9187523501482879549624),(1078,1058466873409683661),(1080,134706416558269),(1081,986403780672577675),(1082,8590688336),(1083,1040450275608510671),(1084,118761685901447),(1085,62266099870727869073277062),(1087,101167352135815),(1088,120409141239978),(1090,224308761436232),(1091,12282159242),(1093,119861331779735),(1094,1053937981860438159),(1096,981886983818403975),(1097,111829881547431942942285874),(1098,1139540462862344379),(1099,120960976576539),(1100,1035913683048046683),(1101,1040449725516931207),(1102,8080619773467974385802),(1103,8929070911221921120426),(1104,129205234262155),(1105,106114953126063),(1106,136902151184556),(1107,1558295504352665629),(1108,103366643605651),(1109,188022327492663),(1110,27506272508047443628711954),(1111,120960977551547),(1112,85222285721734),(1114,68723839295536),(1117,76473745663672971351752855),(1118,1139547610627408053),(1119,8929206035155875692742),(1120,4722884447410435317786),(1121,1139544311555596466),(1122,1558330689396105298),(1123,1824004034009882700),(1124,1117010919316668566),(1125,8486466157489234174016),(1126,76473192009122789901680778),(1127,1139516821147566234),(1128,76473524199153047258488986),(1129,3357703773920434716701),(1130,1040450275608019079),(1131,76473561097148644541825180),(1132,8929066404872709161106),(1133,8929070911222122463402),(1134,103366039781434),(1135,70373106712624),(1137,133605830647955),(1138,1139513521673158810),(1139,70729097265498520244568235),(1140,8966104026351018393747),(1141,1094477526137757862),(1142,8929061901822569136274),(1143,1089998115900416135),(1144,1121523315238314134),(1145,136903762043084),(1146,1059731987519132603201716969498),(1147,1040450275608289415),(1148,8929206034605582499975),(1149,103916265373864),(1151,1441220604597854256),(1152,1139539913106481325),(1153,1139547609687875765),(1154,9335110971468977643707),(1155,8486430116046624153744),(1156,16644579511),(1157,968376736504135827),(1159,864791189852258327),(1161,9335174031210750632136),(1162,130306826453197),(1163,9335174031209609765079),(1164,119311374639304),(1165,14564376781),(1166,15705383139),(1168,1094478076094898330),(1169,1121529911972421813),(1170,869297544769175725),(1172,127248630037924704332562482),(1174,1139544861915447469),(1175,9187568539678377894089),(1176,120410416005259),(1177,121510666248348),(1178,121510599155912),(1179,133605160050835),(1180,1925166),(1181,851282596369686674),(1182,1396151622304055318),(1183,869297544769151130),(1184,13355924648406880313355),(1185,1089990971155439762),(1186,1121530463137489065),(1187,76473708765685620539818156),(1188,12618090910408166268950),(1189,12618090910408166268998),(1190,75264635318065312367788238),(1191,1139513522344231051),(1192,1072111691360620170398830813226),(1193,1139547609419415733),(1194,1121523315305357481),(1195,1139544861848338609),(1197,9298280542513239957673),(1198,106115020234926),(1199,136904768463029),(1201,963884131925835915),(1202,116008611299462),(1203,972895730300936330),(1204,118207835914375),(1205,1089973376687325319),(1206,74960485199096212155089038),(1207,1089998668675989575),(1208,2744448),(1209,1747432393037717551),(1210,1639378441399312428),(1211,1441222253865295925),(1212,1819489987075645487),(1213,120410617757883),(1214,102816485294234),(1215,133605831155925),(1217,981904030141407378),(1218,120411087610010),(1220,1094478076094881962),(1221,1139516821147631786),(1222,1094478076094660755),(1224,1121529913046163637),(1225,103366643761299),(1226,117659959222411),(1227,5050852365374812762992500056113287),(1228,7933036814230610911367),(1229,1139531116342476954),(1230,1103514961828012178),(1231,986407629500252314),(1232,1950085030084952078),(1233,1094502817254269082),(1234,9298023808193931870364),(1235,1121502422705283248),(1237,98416425255046),(1240,1094498968963571890),(1241,73450582456316567458594962),(1242,1139547611231699154),(1243,8929066404873044705419),(1244,599232499111764944048062873743),(1245,990912328974688403),(1246,968391031765778567),(1247,73147133372170714242826386),(1248,1089987120515678387),(1249,963870386151342219),(1250,599232499111764944048062873734),(1251,139102919409821),(1252,11437499272096421175334),(1253,9335151499467107565724),(1254,5132053817913626334644123978662043),(1255,8523382168583801094294),(1256,15705333967),(1257,932343540901691539),(1258,9003105611335123452051),(1259,101167352037514),(1260,1089992620221554834),(1261,1099011915446534322),(1263,1121523865128444088),(1265,1558295503815794717),(1267,4722830383870988599310),(1268,118207634620554),(1269,113809789468807),(1270,118211392782471),(1271,579413066993516285054074077322),(1273,133055739748507),(1274,576527280542253111),(1276,8080367529002049134614),(1277,121510397894811),(1278,102816753819818),(1280,995415378779332754),(1281,76473560948512811589664939),(1282,1139544861848338604),(1283,1139544861848338603),(1285,1139539362880913579),(1286,833262149740863630),(1287,134156727500975),(1288,136349911556124),(1289,136354072313945),(1290,968389380350853254),(1291,75264598406562216347639958),(1293,73450730012249808406995078),(1294,2842752),(1295,846779546028163215),(1296,118209245298823),(1297,968374537145409671),(1298,950362337122140307),(1299,70377133531216),(1300,9799082127),(1301,73146948904731627220058258),(1302,806229005225246854),(1303,62266284428242797739458694),(1304,8080642294215360282803),(1305,193530690535516),(1306,138553096110173),(1307,1139547611231781052),(1308,842274847292006575),(1309,1139513522210095274),(1310,2580608),(1313,1121530463070388391),(1314,76171514204267911373553831),(1315,1139516821147680944),(1316,1139547610761617589),(1317,6174736449),(1318,9335174003719671251113),(1319,8389263389),(1321,9187460452737296728210),(1322,9187347846252058771629),(1324,1121502422369714342),(1325,128106997809320),(1326,97315369525304),(1327,139100906021032),(1329,134704335896755),(1330,117661569327182),(1332,9039773892012980691111),(1333,8597218685024632193230),(1334,1139516820946280621),(1335,968376736503939206),(1336,118207835955342),(1337,1121514518809747640),(1338,127557711626329),(1339,175926223011896),(1344,73146875099735434166681735),(1345,10334953487),(1346,120406858768467),(1347,13208386729564038815782),(1349,9150454358654328373421),(1351,1139516820879220912),(1352,927827294809628700),(1358,9187577528183787217046),(1361,828762948495360138),(1363,13355924648408021327914),(1364,105563519320203),(1365,1067450430144184464),(1368,842273747646120104),(1371,1099011914909573335),(1374,1058466323049701515),(1377,1094477526137757831),(1378,995413729243398294),(1383,968375087236792467),(1386,9187577554022981533865),(1387,11437499272096421175318),(1388,136901614297260),(1389,1067448780742549642),(1391,1094495120404078731),(1395,8486430115490425069607),(1397,1139547611231748280),(1399,1139544311555645621),(1401,105562780344367),(1406,175929981149244),(1407,1914089222441812010),(1408,9529679895),(1409,8966135553199758000274),(1411,1121529912375124149),(1413,1139544860841803964),(1414,3539072),(1415,3383424),(1416,70373106745400),(1417,1139547611231649980),(1419,14314948153214964662301),(1421,9187577545777181294761),(1422,950361788171845811),(1423,1089998668676251814),(1424,11585037196439035723823),(1425,76171514204267911373545639),(1426,139104060121269),(1430,1139547610627350707),(1431,1139544311555612853),(1433,299616854461565931802300153900),(1437,1135043460169924701),(1440,11806492703664235683857),(1441,76473745605120677899600041),(1445,1121530462466654392),(1447,11807051200050707832888),(1449,134702188298408),(1451,8634098644228005576842),(1452,13872496536164938293303),(1453,1094478076094881946),(1454,9003105606937009922230),(1457,98967926169768),(1458,108203104088588605979025455),(1462,1139544861848379573),(1463,2064513),(1464,128655343083563),(1465,99517682008208),(1468,126449676312647),(1470,136351924822074),(1472,9187523499831867146419),(1474,16912711773),(1475,4746623651983399795855580090941575),(1480,927847637990088785),(1481,14630756445),(1483,76473745663672971284644009),(1484,69521167673662056447795350),(1493,1040450275608486038),(1496,1139544861915488429),(1500,75264672044902129350328464),(1501,623997044361362731071933178036),(1504,986402131471908998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545692,get4 s2545692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32419a86630b89 0x2c2c37986e50e52 0xb2439b832b09ae 0x45428e823f12a6) (w 0x9ac080836f02fa 0x1abc32680e91212 0x10fc1f5820e81d3 0x12c21189f305da)) (q (w 0x1dbc393889506f2 0x2d8c49f819f1722 0x179430182650232 0x6fc0a481ad0b42) (w 0x291c15e811b0d22 0x193407481b1036e 0x2424135810106de 0x1cda074c50516de))) (q (q (w 0x826484811509be 0x29542cb82b90231 0x82408c42c39212 0x3a4023420994da) (w 0x2a3c523817c8903 0x8220bec90904d6 0x5f41c7890904d6 0x253a023c0e9008e)) (q (w 0x5f413581b10292 0x4dc00480471212 0x6d41328b631326 0x242413581b10292) (w 0x82602382bd02fa 0x1ffc45084170695 0x67c44a820909c6 0x2d8c08c88cf0e4e)))) (q (q (q (w 0xaf40a481b504ca 0xdbc0be80470362 0x11e484826b0202 0x14d20bec4db0901) (w 0x16a411188490c66 0x137c023826b1776 0x24241888a590902 0x228c4f78596836b)) (q (w 0xc44135801902fa 0x120426f81b509e6 0x92404680091212 0x5f6484826b14b2) (w 0x24484826b10bd 0x137c235817d0266 0x29a452141338902 0x120426f8133148a))) (q (q (w 0x2424135804702fa 0x290a099c48109b6 0x9243f4817d94c6 0x4041b780b5048e) (w 0x4cc001890904d6 0x1b7c527867a836b 0x3a43ed82098cc2 0x6d4080836f008e)) (q (w 0xb7416140e98212 0x5dc120812b0522 0x9ac0d880470f02 0x6d609980dd1212) (w 0x2ee4522871509c5 0x6c452180dd036a 0x9ac080836f01d2 0x42c09980471212))))) (q (q (q (q (w 0x11c26f8480808f 0x198436a8792808f 0x4061f9815a81d3 0x11f2099c3910819) (w 0x80428041b5858e 0x68408c4241874e 0x205a132cb13102e 0xdda135cb130342)) (q (w 0xad435942918c3e 0x39a161c7090cea 0x2764210431185ea 0x2de4367438f883e) (w 0xf9c458841c881b 0x16e41d188550692 0x1b3c25886ec882f 0x12063f2865088fb))) (q (q (w 0x20bc0ad83871109 0xd40c4816e895f 0x3c201ac2830502 0x2b0c38940f18636) (w 0xe9c18384e882df 0x1444412418983fe 0x159450e870c860f 0x18a43e1879c8963)) (q (w 0x1ae2271c7ad0e9e 0xc1c08c44e984aa 0x1b9440386f289e7 0x15941ae82d48a63) (w 0x1bcc44986ec8a93 0x165e36d86f90dca 0xbee17d812508f1 0xe5c4a4878b0db1)))) (q (q (q (w 0x16e60028a1a8b53 0x1984548842b0cd1 0xd6c25345c58f26 0x50423a435386a6) (w 0xc1c47d4141828e 0x14da0a3cb130b22 0x157432a435b96ba 0x29605287aa894f)) (q (w 0xa5c20a80f31395 0x1e1c1e080950e7a 0x1be41358511136a 0x6840cd84d504f2) (w 0xf0420a84448343 0x19822f8c55109f2 0x5a42be461f87e2 0x51e13581468c67))) (q (q (w 0x2622324c2b916b5 0x13c4526464d8572 0x1982278c64d0232 0x11c35f43898712) (w 0x38405889ea8cab 0x19d61b7813a8cd3 0x9240ab81f304f5 0x7ce02380230496)) (q (w 0x19ee1c0801f0d1d 0xc1728329170d 0x159457988de8653 0x1d8c1268655008e) (w 0x19ec00b868e8d67 0x16243d68596802f 0x11c2b284dd0cf7 0x1a3e334836f0276)))))) (q (q (q (q (q (w 0x1acc34781e510fd 0x1f9446f468f89b2 0x123235cc24d0d67 0x14a437c818d077a) (w 0x98c2958afd11be 0x2c3c3208b0d0b9e 0x1236330879306b2 0x1b9c21581070d09)) (q (w 0x1e4c3478655091a 0x1b7433480470aca 0x7ca246c6750dda 0x123409b830b0162) (w 0x19ea0f9c68f00ca 0x19a4023856509b2 0x15ec42e81e51586 0x13642cb430b83e6))) (q (q (w 0x15942c487ad03ca 0x123633481fd008e 0x1234588829d0025 0xc2c12682670232) (w 0x15ec32a80470aca 0x138426e81f306de 0x7ce06882c28027 0x7cc51e82830d5d)) (q (w 0xfcc52541f38186 0x9a40f9841d0846 0x296c53182230652 0x11c2b2853b0a6e) (w 0x136400986db0caa 0x138442e81e50032 0x7cc20e430b89ba 0xc0429a834f14c6)))) (q (q (q (w 0x79400183270656 0x100c52d89de83e7 0x108c17281f28603 0x14d411182690f26) (w 0xc2c1f683010656 0x11c2b2801910ba 0x136427080130caa 0x41c396401989ba)) (q (w 0x15943598b110d5e 0x195400c824d008e 0x275a00cc4e10026 0xc00c812f04da) (w 0x5660ac82ce8033 0x2e020f9c0051501 0xc4eb824710ce 0x13644ed426989ba))) (q (q (w 0x9a44cb852f0476 0xc2433a84dd00e2 0x122420080b70ff6 0xcec175423b8032) (w 0xe0c00b823b11f2 0x122420080b7137a 0x11c2b286610032 0x1ae400c848907da)) (q (w 0x5e0d380470aca 0x19841c1822b05d5 0x26f447c83ed0802 0x159424480b70612) (w 0x6400b8065008e 0xb540df81a480cb 0x41c51a41a585b2 0x6942e68603105e))))) (q (q (q (q (w 0x2664400836304d6 0x464479838b0092 0x10041d184d9030a 0x1fec4de813b07da) (w 0x19400c8489016e 0xdbc126826704da 0x69c02385650006 0x5f41234017802e)) (q (w 0x137405b87fb0492 0x10ec2a940198032 0x2c8c47984cf058a 0x122405b88f9003a) (w 0x15ec56181b110ba 0x5c00c84dd0026 0x19542708691034e 0x6605b87fa802f))) (q (q (w 0x2c0c049808f077d 0x155a024c1fd1056 0xde2032c2e707fe 0x1574513417d92de) (w 0x10941c385d8830b 0x212c41887930cc2 0x237a0d2c5d10c06 0xdda115c1c504be)) (q (w 0x107419784230f12 0x1614078423b8842 0x17442688a4f1622 0xe742a9425f886e) (w 0x9ae1fa83de84d3 0x1cc216ac4230f25 0x25c41ba42d995e6 0xc2e14586f88603)))) (q (q (q (w 0x1e62193c9b10df1 0xca60f68453112e 0xc3a1efc0ff143d 0x225401184d305ca) (w 0xa3c47184ff0012 0x1f72187c105057a 0xc3c04f86430dde 0x1e5436e87db0d9e)) (q (w 0xf7c0de81770216 0x140c288814b02ae 0x93436d8a050232 0x138415e84db05c2) (w 0x55e26f880d15de 0xc3e58989fb1369 0xf7e4fd84f50fc1 0x5c4409830f04f1))) (q (q (w 0xb84023880d02ae 0x14645014157857a 0x7540e881190c9a 0x28120abc2bd02ae) (w 0x20f213cc2bd09b6 0x75408c82790366 0x236c0bc845683ab 0x75417080470d02)) (q (w 0x16a0bcc2bd02ae 0x11c0ab817902e2 0x5e62f3837882af 0x1a7c05487b90dd9) (w 0x1a4408284dd009a 0x22a40858a2f008e 0x1dc451581e5000a 0xb840b9815f0db6))))))) (q (q (q (q (q (q (w 0x11c02d82bd032a 0x113c37241d582ae 0x42c07087db0d3e 0x75421186f90db6) (w 0x11c02d819b112a 0xfcc3c686e484f3 0x11141b285ff05da 0x3cc13c80ff01c2)) (q (w 0x1b6c37c81d50186 0x1cfc44a83cb0846 0x16e023805b0336 0x1cfc0ca85111515) (w 0x2a2a0eac2bd008e 0x11c44a8b131556 0x1e4a13cc113057a 0x108c187c6dd0f2a))) (q (q (w 0x7640cf8279146e 0xaf402d8157148e 0x120c242802c833f 0x3fc07e89330012) (w 0x44c085888101ba 0x11ac40980f31326 0x2c4c28889b51762 0xa4c1ef819f04ee)) (q (w 0x44c02d81d51026 0xb615e8047022e 0x11a414584b509e1 0x11c2888a37140a) (w 0x26a02dc02d057a 0x8b2044c3cd0112 0xf1429e409b84de 0x272c526815102aa)))) (q (q (q (w 0x20e4044809b0232 0x22615e8109052a 0x12dc29e897b11ad 0x2704526815102aa) (w 0x4240238119113e 0x26e15e8a050f9e 0x87c523810b1555 0x1f3c044809b022a)) (q (w 0x26e3ef8a2e8113 0x60404d893310d1 0x27041478005000e 0x220cfc3cb133a) (w 0x24cc26b84d90f82 0x1d1c06c80ff01fa 0x67c14a86471072 0x5540a481530216))) (q (q (w 0x46444f8a4d02a2 0x11c08480890a3a 0x16c0168157057a 0xb425986468113) (w 0x240c44f889502ae 0xaf402d80470112 0x26740038ada8293 0x2254481889f0292)) (q (w 0x11c02d80890fc2 0x16e0168157057a 0x2c944fe84b31409 0x22601682bd044e) (w 0x55c044895d148d 0x3fc036866a8113 0xd8c1b3838100e2 0x225426c894709a6))))) (q (q (q (q (w 0xb540168157057a 0x16c04487950dba 0x17f4394882e80e3 0x1c417683d70bd6) (w 0x1b6c02d87950dba 0xd140c040718212 0x384440836d0686 0x1b7401682bd00e2)) (q (w 0x1b6c02d81570f2a 0x1c6054869e805b 0xb602386db005a 0x42c01687db0cc1) (w 0xb602d87950dba 0x15fa02dc56102b5 0x15423e40898eae 0x5261b7869f0cda))) (q (q (w 0x23cc2f8891d0f21 0x28dc589836901e6 0x233c45e889f0a22 0x2dbc3ca82bd005a) (w 0x57c079c565008e 0x119c18c415196e2 0x55e541823882a7 0x56e2be870b16c9)) (q (w 0x227c4ce80070109 0x15940238957117a 0x22f410240858d52 0x11c3ca86a9010a) (w 0x2165b781a70aca 0x2a436d88f307cd 0x12a431085b7046a 0x1cf404a89b508ca)))) (q (q (q (w 0x130c0f880f30ab6 0x7945898a3706d2 0x1a7c379821f049a 0x15943ca8271008e) (w 0x1cfc29783e6833f 0xb441181191152 0x67c10282071382 0x544023879504e2)) (q (w 0x2142b282e1043e 0x2b5408c408596de 0x14444da819f88d6 0xb2c49d8205012a) (w 0x11c3ca8b6f057a 0x214110c2210aca 0x8b628086f8810b 0x7b454385690501))) (q (q (w 0x9e615e864684ef 0x1e52148c2910955 0xb562b282e104e2 0x79c14380eb0501) (w 0x272a03cc33900f2 0x15e428887430746 0x272403886f90db6 0x11c34f8795046e)) (q (w 0x1e438d40eb8aca 0x1fd426e87db0d9e 0xe34075811d0242 0x16742d0874f0ae2) (w 0x2140a881ab0b36 0x11c34f86f3049a 0x19b4341856505c2 0x22f416a8119030e)))))) (q (q (q (q (q (w 0x142c3b540798f2a 0x264060821d004a 0x44441886f9054e 0x15ac2b380010b5a) (w 0xcd419c83330dca 0xa9c3d540018b02 0xa1c14080c7004b 0x422a85e70aee)) (q (w 0x27c03880a10db6 0x1594023869f046a 0x28dc26182908003 0x7b40f386f90672) (w 0xa0419c80248133 0x2842f085bd06ee 0x11c34f82350002 0x31401240018aca))) (q (q (w 0xddc14382810672 0x16cc2d785e30e9e 0x1f6c36780990002 0x54409087f509ba) (w 0x11c34f86f3049a 0xb5408c818705c2 0x19b40e38795117a 0x3aa000c5650216)) (q (w 0x1e400087d90b62 0x21408586830d5e 0x4242b282e1049a 0x3f41f340018aca) (w 0x154c29789f3004b 0x191c0cd873f03aa 0x4016898b0ee2 0x69c2b282e10f2a)))) (q (q (q (w 0x239c4c54001810a 0xfb43ed843e80f3 0x1b6c1f583e706fe 0x1a7c04f80a90f76) (w 0x2662118565008e 0x1a0c06382a90f55 0x47409082110212 0x16742b88239046a)) (q (w 0xa1c2b280470d3e 0x6ac2cd874f0502 0x107437240a182a2 0x42434180990192) (w 0x28406185650216 0xa1c2768391010e 0x1aa437c86af03da 0x140c02387950d3e))) (q (q (w 0x166c3d6874f12ae 0x6fc0d585a10c06 0x214000807902a2 0x65b78565034e) (w 0xe4423284e70459 0x1e1c48e8aea8133 0x1f6c0be86ce8143 0x42c37684dd092e)) (q (w 0x16fc08d81230bc6 0x1be40f682810f66 0x1abc08c82710142 0x54402386f30d3e) (w 0xb2c15e829d010a 0x15940008b6f0592 0xb742b240018f2a 0x3060ed85648143))))) (q (q (q (q (w 0x23e2075c10b0ac9 0x1dc441c877d01fa 0x1be430a86af005a 0x137423586ed0f0e) (w 0x149c33680550d9e 0x404282e1049a 0x3ac023869f0de6 0x4463ca856516de)) (q (w 0xa0424589290b79 0xb6c35781ed04ee 0x544088829d057a 0x119c02387f50d3e) (w 0x21423587870df2 0x1b3c26e86ed0de6 0x2dbc075866d00aa 0x44600087950aca))) (q (q (w 0x18b435782bd00f1 0xbb41c087050a06 0x12a423c832f0986 0x122c30d860b095a) (w 0x6a40ad859b0b3a 0x1be42338111037e 0x11ac3fa86ed0f0e 0x19b402a86cf09ba)) (q (w 0x1bcc34f8b6f01d6 0x11c000804d0f2a 0x2140a881a70aca 0x1e1c288819e8003) (w 0x21628c8b6c80f3 0x154419584cb0fe1 0xb2428e85350a9e 0x1be2088c56504de)))) (q (q (q (w 0x42449941518e86 0xb842a9852f01aa 0x135c26c82cb1762 0x3562b2800116de) (w 0x3ba0adc8a50ac9 0x2ec2e085850856 0x3243c287830506 0xa7416681ed0d06)) (q (w 0x56c52382e10d5e 0x1bb409186e501aa 0x1a7c0008b6f09ae 0x205a05dc565008e) (w 0x2ec37c40d58052 0x45b784d901aa 0xb842a385368177 0x1334265815b11e6))) (q (q (w 0x2dbc00085650176 0x14ec0aa81188177 0x56c47980ef92a6 0x2dbc00084cd0996) (w 0x56c0778b6e82fb 0x1684301843e81df 0x24d4260815f0352 0x1f6c05085530846)) (q (w 0xfb408884010182 0x48c0008b6f01de 0x6fc2b280470d3e 0xb7c53940a182fa) (w 0xd8400382eb033a 0x154c28d87ff0696 0x2841658bb1032a 0x2ec0be80d508da)))))))) (q (q (q (q (q (q (q (w 0x159426c84d70dda 0x208a050c00116de 0x2ec4288804702ea 0x3f440280088177) (w 0xe4442a83e7015a 0x27242d787ad09da 0x1be405d86af03da 0x2ec428185110a5e)) (q (w 0x2dbc170824d02b6 0x426b86ed0246 0x1594023869f0142 0x35619f881e8177) (w 0x11b2088c8f31685 0xb9426580d51226 0xb240ad81190222 0x135c5b785650596))) (q (q (w 0x2206ac0a10002 0xd2442a80750ff2 0x3bc0ca87ff0826 0x14743b080c10802) (w 0x5f42a78553146e 0x28426c80d50176 0x2860008b6f034e 0x7643ed81490d9d)) (q (w 0x11c05086db037e 0x83c21f40bb8aca 0x16d430180eb0fb6 0x2ec170824d1392) (w 0x1a7c376812309b2 0x28401686af008e 0x108c5d885110df2 0xb2c00084cd0aa6)))) (q (q (q (w 0x426b8b6f0aca 0x108c53a85a88177 0x2522060caeb0df2 0x30427185ed14ea) (w 0x5540548aeb0df2 0x42c34181df0192 0x1b6c34f81a70212 0x28401686af008e)) (q (w 0x2ec0ad856516de 0x17042fc88a68183 0x1b6c34f83970c52 0x1a0c064829d008e) (w 0x56c06082e1059a 0x28401686af0176 0x356372856516de 0xa0c0f2891909f9))) (q (q (w 0x48c23a860f0aee 0x1bb4232848b0656 0xa2c28884f315d6 0x32406a86f908d2) (w 0xa7416682c90d06 0x1a7c37280c105c2 0xb435780470002 0x56c2b28b6f0142)) (q (w 0x135448940c18176 0xa2c2c88aeb0656 0x2dbc023800108d2 0x30405d815b0aca) (w 0x117426c840c8177 0x8e42da85f30002 0x1be40f686db0152 0x28401686af0176))))) (q (q (q (q (w 0x1a7c376812316de 0x426b8565008e 0x22f408c40018f2a 0x1a440b880f28143) (w 0x4242b240bb8002 0x3fc32c86ce8183 0x2a408d86db037a 0x178c56b89c9013e)) (q (w 0x1a7c31a86310b6e 0x1a442708565008e 0x137c37640d58002 0x14bc06a84eb08ce) (w 0x1f6c536824d0a06 0x434881d109c2 0x11c34f81ed0216 0x2c2c4e540eb8aca))) (q (q (w 0x2a436d840107fe 0x18d406a85b715ae 0x29b412680c10d3e 0x74427087db008e) (w 0x42c3ca80010d22 0x10342ba40d58aca 0x133c47986db0152 0x11c34f84df0a9e)) (q (w 0x1a44536824d0f2a 0x13841f685650002 0x11ca077c0010d22 0x2b5c2d9860d081a) (w 0xe441f186db0152 0x1274233832509de 0x14cc24584df0dda 0x7b407580d501de)))) (q (q (q (w 0x1abc379869f0df2 0x1e5c2708a6d049a 0x43488795008e 0x20341ad40d58aca) (w 0x15940008691008e 0xea439e40eb8a22 0x272c4068a0f09f2 0x144458980eb078a)) (q (w 0x1e54060804701aa 0x1594000869114da 0x2b5c58082868183 0x13ac31a85b70aee) (w 0x6ec376850308ce 0x1be40f684df140e 0x3040af81f1146e 0x1e5c08b8a6d049a))) (q (q (w 0x11c34f80010d22 0x15943ca86af0de6 0x434887970142 0x462050c5650f2a) (w 0x1e5c05083230176 0x15943ca80010d22 0x2ee47989528143 0x434884db0141)) (q (w 0x30600089388143 0x2b5c31d82510a1d 0xfac178809f0b1e 0x11cc27082ed0d9e) (w 0x44429a83510916 0x16fc30685270a7e 0x13bc1da83910ae2 0x16f431784eb0a06)))))) (q (q (q (q (q (w 0x137c376846703da 0x1e437c86290de6 0x1a4414e80c10442 0x1e5408c815b0002) (w 0x159405082c90596 0x138419c86ce81ab 0x18dc2b3816d095a 0x2a456b825108b2)) (q (w 0x35436d82fb0732 0x18742b8862f09de 0x18a42df85bd0c1a 0x7b4293829d0a7e) (w 0x1a4426f86ed08ce 0x1e437c86f30002 0xb243ca82210596 0x3562b280c10142))) (q (q (w 0x11640b287d50c69 0x4942b386370ada 0x4f4293829d0a7e 0x137c376846703da) (w 0x1be437980010d22 0x884165811900f2 0x31406380c10592 0xb343ca868301aa)) (q (w 0x159a075c5650142 0x594307856d05f6 0x3ac11c86090b6e 0x119c0f6813d053a) (w 0x434884df0dda 0x88403c86f90de6 0x2a406280c70182 0x464166868301aa)))) (q (q (q (w 0x28416482cb0f2a 0xfb458d40eb8aca 0x1eb40f180bf0ec2 0x16d42d7861d0b06) (w 0x85410d8ad70b66 0x1bb4233815b01d6 0x1bcc000869109be 0x30411080790df2)) (q (w 0x2a406486e50186 0x464166868301aa 0x28416482cb0f2a 0x94407540ef8aca) (w 0x1be431a85b715ae 0x2a4060822100f2 0x28416482cb0f2a 0x140c07740eb8aca))) (q (q (w 0x119c0f680eb09d6 0x434884df0dda 0xb2c03c86f90de6 0x28416487950442) (w 0x2203cc5650182 0x1fdc20f83a50682 0x1b6c0888a210876 0x30c06486e500f2)) (q (w 0x1a0c08c84df01aa 0x4348879502b6 0x28416482cd0596 0x11c34f40018aca) (w 0x1abc000856500f3 0x2dbc2b280a1057a 0x7aa050cb0d0003 0x412060cab71462))))) (q (q (q (q (w 0x2543eb40d580ce 0x16e437c40eb8ca6 0x3ce00085d081df 0xd207fc8ad06ed) (w 0xd60a181ed049e 0x446000809f08b5 0x496315805515cd 0x2ea0a4c7b10d9d)) (q (w 0xc8c524802d0996 0xe8c37c40bb84de 0x5b60fa86f882b7 0x1be20bec1f90df1) (w 0x13f437c419589f6 0x67e27285228337 0x11ba0d4c7330df1 0x13dc37c41c789ca))) (q (q (w 0x756272820683a3 0x20ba0ecc4e50761 0x144437c41db8002 0x7ae28b86f883c7) (w 0x14aa0f8c0010a51 0xe7c37c41f58002 0x81e1d086f883f3 0xeca108c4e5075d)) (q (w 0xea437c421b89ca 0x8861d386f8843b 0x1512137c4f50df1 0x420742778002) (w 0xa0e00085428503 0x8120fec1fd0df1 0x80437c420589ca 0x7fe0ff86f88403)))) (q (q (q (w 0x1f42145c7eb0df1 0x1394236429189ca 0xb2600087928553 0x116a165c7150df1) (w 0x205c37c42cd8002 0xb6e40786f885ab 0x22fa178c00108bd 0x458742fb89ca)) (q (w 0xc8e00084608633 0x1622069c00101a5 0x42eb43258002 0xcfe000863e8667) (w 0x15021adc83b0df1 0x139447743618002 0xd9e48b86f886c7 0xe521b4c8d10df1))) (q (q (w 0x25fc37c43778002 0xe36272892e86ff 0x1be21cac00112ed 0x13944e243999366) (w 0xe8627288ec873f 0x1d6a1d1c0010cc1 0x264437c43a78002 0xebe27289be8753)) (q (w 0x1be21d8c4e5136d 0x13944dc43b3939a 0xf7e2728870878b 0x1bfa1faca170df1) (w 0x263437c43ff8002 0x103e2728a2a8807 0x1be2209c0010e01 0x149437c443b8f0e))))))) (q (q (q (q (q (q (w 0x113e41b86f8887f 0x1be222ac00110e9 0x23ac37c44579082 0x117646186f888b7) (w 0x1be222fc4e512b5 0x248c37c446195d6 0x11be56f86f888db 0x1be2239c0010b75)) (q (w 0x1ab437c44759346 0x120e57786f888fb 0x1ffa245c9d50df1 0x4251448d89ca) (w 0x68e00081a2892f 0x1be224ec0010ca1 0x164437c44a39626 0x12b659786f88957))) (q (q (w 0x1be225bcb030df1 0x4395446988d2 0x133e00087488983 0x1e6a269c0010ee9) (w 0x432744e38002 0x13b60008b4089cf 0x19ba177c00105dd 0x451944f18002)) (q (w 0x13de00085ca89eb 0x1e8a27cc4e5113d 0x433844fb8002 0x13fe5cb86f889fb) (w 0x1cba280c0010c01 0x98437c450b89ca 0x22e000808a84c3 0xdb2287c00111e9)))) (q (q (q (w 0x13941cd436d8002 0x144627288f88737 0x84a28bc4e51065 0x23a437c42138002) (w 0xf6272803c8a33 0x1be220dc41b0df1 0x42ee451b91c6 0xa601486f88a3b)) (q (w 0x1432291c00113cd 0x4405450d8002 0xdae1b586f88a4b 0x1be2294c5590df1) (w 0x1c0c37c45218a42 0x111e00084468a57 0x1be229ec9370df1 0x19ac37c403b8076))) (q (q (w 0x150e272896a8a83 0x2c7a2a2c0011181 0x204437c454789ca 0x5fe272817e8aa3) (w 0x237a1a6c4e50699 0x442945578002 0x156e2ef86f88ab3 0x1be22aec9b50df1)) (q (w 0x22ec37c45618f22 0x15a658386f88acb 0x1812229c00108a5 0x440e456b8002) (w 0x89600082248aeb 0x1c8a2bcc9210df1 0x139419b457d89ca 0x14560008514866f))))) (q (q (q (q (w 0x6622bfc00113f1 0x4080419989ca 0x4ee09d86f88203 0x822144c4e50511) (w 0xefc37c42098002 0x147e28f86f8877f 0x2362020c4e50081 0x13944a1458189ca)) (q (w 0x3a600080e88b07 0x2d3a2c4c0010f31 0x13940ce45918002 0x144e28986f8833b) (w 0x17121c7c4e5071d 0x139425845978002 0x6d60da86f88963 0x1be2279c4f30df1))) (q (q (w 0x99437c4417882e 0x1206000848084cb 0x14c22cdc0011621 0x443245318002) (w 0x168600089f48b3b 0x12ba183c3070df1 0x62437c44af8002 0x90612086f88313)) (q (w 0x29720b7c16f0df1 0x411545a98002 0x16b632486f88457 0x6922d7c0010d65) (w 0x13940f941a58002 0x51e0a386f883e7 0x8ea224c4490df1 0x13944e0423b8002)))) (q (q (q (w 0xe26000838889cb 0x1be212fc00104bd 0x12437c406580ca 0x16c63a686f88093) (w 0xc022d9c0010c3d 0x419443018002 0x21604286f88003 0x1aba060c0c10df1)) (q (w 0xb1414943298e5a 0x120c1d9826f0232 0x6e60fc81b9101a 0x7840dc8a350591) (w 0x1fbc2c183ed025a 0x259c51080e1000a 0x1152096c0030042 0x3840f081b9946a))) (q (q (w 0xece27087db1442 0x228c08c81710379 0x43415e80bb0f2e 0xecc096806f03c2) (w 0xf6c19680228177 0x6e2011c8c9080a 0x1f6c01183c70886 0xdd45094023808e)) (q (w 0x17942cb86cf0de6 0x8c1f482ed01e6 0x136c03780b303c2 0x1f6c0968a2101c2) (w 0x78408680bb09c2 0x87c147896c8047 0x6f205dc2491446 0x764241432d8b52)))))) (q (q (q (q (q (w 0x1450581191192 0xece51a82be86eb 0x9c0ae437586ea 0x6cc0b8828d06ea) (w 0x9d41ae86bf065a 0x20340f0849b0176 0x288407084db09be 0x2cc011810b025a)) (q (w 0xeac1f340bb80de 0x14bc42a42758a5a 0x10ec13a819d02ba 0x111a0aec005140a) (w 0xfb437283e70722 0x57213aca350592 0x4641f58027060a 0x281421d88bd033a))) (q (q (w 0x6cc0b8828d04ea 0x136c40680c3000a 0x462013c4e109be 0x18c0e9885112be) (w 0x78401381bd0526 0x4b426f8a2101c2 0x2cc01180bb00de 0x46451c8534804f)) (q (w 0x18c0e9885116a6 0x2884013828f037a 0x2cc011812d09be 0x6a2011c0bb00de) (w 0xaf43b881770afa 0xa5a013c023119e 0xeca031c40305fa 0x137c235843f0182)))) (q (q (q (w 0x11c01185ad00c6 0x2ee084802709b6 0x1cc1d783b101d5 0xecc039c4db008e) (w 0x2ec084802709c2 0x42403981b88177 0x1ce013810b0fb6 0x56c00483410d19)) (q (w 0x192a060c0230516 0x3ae28182830632 0x11ac12080c10371 0x1cc26f810900ca) (w 0x136c05d810b0fb6 0x8c3be84e1004e 0x1ce0118008804f 0x166a05dc0d901ba))) (q (q (w 0x8a404e40c184aa 0xf9c04b83c901ee 0x6ec5128a1481ef 0x8c03980ad020a) (w 0x88407b40238176 0x1ce05682010806 0x3de0df849d0d7d 0x34c2b882390d3d)) (q (w 0x9c07b81bd0236 0x7943c0809f00d6 0x5dc14b829d0536 0x8e05d80230486) (w 0x10b415584970509 0xe0c14040bb8192 0x28843bf800881ef 0x5760f682cc825b))))) (q (q (q (q (w 0x5c6199846715fd 0x2fa0bbc5a30141 0x8642c440898112 0x2842bb81e91642) (w 0x6ce4538684817f 0xb220dec1150e6d 0x1aac16441d38846 0x1a7c12a815c83c3)) (q (w 0x7b42ce415d8d7e 0x180c1fc82f88483 0x89213ac0f30bf2 0x1d74069428b82be) (w 0x1d64292428d9292 0xaae1f681da851f 0x1622196c42308a9 0x18341994341872e))) (q (q (w 0x6ce0d986e686eb 0x18e430b823108b1 0x93c129858b0ade 0x173430182808463) (w 0x9e013802c8757 0x4611a80110465 0x58a1d9c4d90051 0x23423e41638242)) (q (w 0x2361cc83270a36 0xc9e1c983bd0825 0xec2179c31d05e5 0x1c4166431d81ba) (w 0xe661cb88aa8727 0x95c53b43bd89d2 0xf261ec80f2878f 0xf6634d84e9046d)))) (q (q (q (w 0x1b121fcc93d0d45 0x166a202c2c30fda 0x2dc0f94413849a 0x2de05b851083e7) (w 0xe02216c08f0e71 0x1a9202fc05f0716 0x1a82161c4050586 0xf5434c823907e2)) (q (w 0x2840f285f30b6e 0x1a44235835b01e6 0x138426e84d91006 0x200a1adc2e70db6) (w 0xf0c401438b83c6 0x23c44583ad05ce 0x108c10782c8880b 0x22c20286e1087f))) (q (q (w 0x2405a80b109ba 0x2592202c0b1011e 0xa242b244438166 0xfe43624289811e) (w 0x9341ae88350512 0xe4404f823707b2 0x34c2b8869f0fea 0x1374202846b0ec6)) (q (w 0xcbc2218345068e 0x1b1409183a68513 0x15fa1a3c6a30de2 0x106404f86db07e6) (w 0x10141448995069e 0xba419d83ac869f 0xcec26c834e8677 0xf52144c08f0512))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c07985f3041e 0x2f0219dc391013e 0x1ac21a7c0b3011e 0x1b920b5c16b0366) (w 0x5ac0a38a350816 0x11ac0ca829b0a06 0x34c38880f30bf2 0x48c44c840a82d7)) (q (w 0x5ac0f282390f42 0x34c2b880f30bf2 0x137427086910d3e 0x11417581091266) (w 0x27c2218043067a 0xbec19784050722 0xcec1a783dd07c2 0x102c28640438512))) (q (q (w 0x17e44268803146a 0xf0408484dd01e6 0x10c17382e90786 0xa241978391069e) (w 0x10e26c833b07ba 0x5ae1c0838308a9 0x107c2118965003e 0x101440d41b38086)) (q (w 0x5aa0d9c1b30006 0x107c21181b307c2 0x25920b5c42d0086 0x8220d9c16b01be) (w 0xf541f686dd028e 0xe0c1c880f30be6 0xa4417388028513 0xfb436e82890422)))) (q (q (q (w 0x1b6c07985f307aa 0xe0426e81b30166 0x10c0478391013e 0x5ac06884150206) (w 0xf841e486da8207 0xe4404f810305da 0x7c1f0881a8207 0x2e4c1a3401f880a)) (q (w 0x28d4083810915e6 0x1c3a0b5c69108aa 0x11541d18423028e 0xe041c1816b1116) (w 0x7c27084dd00da 0x27c20281030086 0x9cc0d087ce80db 0x12ac18383a909e6))) (q (q (w 0xf0c1ad41a183c6 0x1b44b280b3075a 0x10140478391013e 0x5aa036c1031116) (w 0x101426e84e1013e 0xba40ce84d9109a 0x40c03681d90782 0x1de41c0416b811e)) (q (w 0x10c00f816b0706 0x40c036821b0166 0x4944d0401f811e 0x2c5a021c4d30142) (w 0x3140d18567054e 0x48412081ed018e 0x3fc1bc406d823a 0x99c00e81b0818b))))) (q (q (q (q (w 0xcf4529401d822e 0xf6c18a40c7868a 0x21dc00f8baa81ff 0x157c01a88fe8207) (w 0x15ec08c4035854a 0x7c42838490823b 0x3844b4412183ea 0x1860308104824b)) (q (w 0x676070816b8166 0x83c0d9c5ab0df9 0x13fc39d846083e3 0x8461c9869e83eb) (w 0x86e0c881c50991 0x1c002810710f5 0x15ba133c0ab0196 0x166c11581c1041a))) (q (q (w 0x95438c81a5059a 0xb2421586e48513 0xc642e385488523 0x16402b8566854f) (w 0x57c13f88dc80af 0x25cc02b81af05cf 0x3d40f28081041a 0x1bec1ae82370466)) (q (w 0x15c4367869f0fea 0xa74199857301a6 0xb9a02bc2d3054e 0xf4a173c1e5053a) (w 0xca43bb86e50e52 0x159c0198031020e 0x1a41738523001a 0xc942fb85af0dda)))) (q (q (q (w 0xd7411b809f0102 0x1cd410689730fea 0xb4c15380d30ae2 0x1bec34f81a701ea) (w 0x694115856e801b 0x11a4361828e8063 0xb4c2bc869f00e2 0x29c2c981288067)) (q (w 0xa340d2871909a6 0x33c42b81e50066 0x1bf435786830a62 0x704158818b0326) (w 0x1b6c08782b30542 0x83c14e8471080e 0x1c404482348067 0x33c1a085790d3e))) (q (q (w 0x85c10c86830d5e 0x974156829f041a 0x1b6c10780330062 0x7408e4031853a) (w 0xce2818194803b 0x3a2040c3f30dad 0xfc402d408987e6 0x264c233828a80b7)) (q (w 0x83c1b640a78806 0x28ea087c3cf00e2 0x84a08ec1191562 0xda2094c3ed0852) (w 0x1ca420882c70186 0x1bf4079833f0bf2 0xfac1c888d50252 0x1b9419a830d0166)))))) (q (q (q (q (q (w 0xdbc01484d70de6 0x14743d241298d26 0xcd434881090e52 0x8ca0c5c6e50de6) (w 0xa4c34881e50fea 0x5d434f82bb09b6 0x38c07280088327 0x1afc194859a81c7)) (q (w 0x84e0d38808841b 0xb5c53b81430415 0x1e9a105c5cf0aee 0x2b423e4217836e) (w 0x83c2bf421981b6 0x86436d80db00e2 0x66c15280ea8433 0x87402381ff0d7e))) (q (q (w 0xc3a075c6af0dfa 0x107421180eb02a2 0x8640ff80db0a32 0x12fc11640eb843a) (w 0x108407580050352 0x86600380db043a 0x8b423584df0f4d 0x3ac00281a90432)) (q (w 0x3ae00380db043a 0x14d429b832b133d 0x79406d82f10df6 0x87c36d869f012a) (w 0x76a102c0eb040a 0x36c44e4219841e 0x231a11ac095000e 0x25e40808431086a)))) (q (q (q (w 0xca424e83950432 0x180c2e382670d06 0x8d4348868b0632 0x1b6c10280470d7e) (w 0x19da102c6cf0d5e 0x1400389ab139e 0x1fe211ac0db012a 0xf94176837b009a)) (q (w 0x107419784230556 0x179406d86cf0842 0x81418c80f30bfa 0x25400280071356) (w 0x2dc43b48690840b 0x1c4d586ed099e 0x3ac3ef86f3000a 0x36c04a8421065e))) (q (q (w 0x54a102c20509ba 0x161c37687f50c26 0x1bec263850908be 0xa742e182770506) (w 0x4640c0813d09f2 0x1bf434883190c96 0x4f6199860d0de6 0x29c0a9c4dd0dd9)) (q (w 0x3ac003813d0576 0x1da406d87df0de6 0x1c4d581990f9e 0x1f2c21187f7000a) (w 0x7dc210832f03f6 0x25406d87df040a 0x36c4e940a781d6 0x6b41278162827b))))) (q (q (q (q (w 0x2bcc28084ed0356 0x1ddc02680690cda 0x15cc18c85c70d7e 0x29c09e86910666) (w 0x26ac03e87df0de6 0x7ec34f8005000e 0x29e06d8095040a 0x1f2c00289ab1589)) (q (w 0x36c04a80070fee 0x42c04d413d840a 0x36c04a8005000e 0x254003865309b6) (w 0x180c10c409b81b6 0x26c0ccc68b02c7 0x25405387cb0846 0x66204dc13d040a))) (q (q (w 0x29e04a87cb0846 0x4f604787690cb9 0x66600381fb042d 0x8945b885c90d21) (w 0x1f7c37986ed08ce 0x66426e80eb01b6 0x36c3ef8421065e 0x23c06d87688333)) (q (w 0x20e414e8481040b 0x11c0874217812a 0x4f41a182170d7e 0x43e1d286db01b6) (w 0x43c04780690eed 0x4f60268320821f 0x1a4437981770e61 0x8143488af309b2)))) (q (q (q (w 0x5de09e810f0d5e 0x15cc3d7806d0a09 0x1a7c26c86f30666 0x1a4409e8177008e) (w 0x3ac08786af040a 0x43c0348320821f 0x1afa09ec199021f 0x1bf425e81778212)) (q (w 0x66606d810f10c2 0x1a0c03681570f5d 0x4f434f81ed0332 0xccc06985730ae2) (w 0x1bcc075869116e2 0x1abc06d810f0fbe 0x26c3d3406d89c2 0x133c0af888107be))) (q (q (w 0x1bcc00384dd0dda 0x1b4210832f0f96 0x36c08787df09c2 0xb4053406d81d6) (w 0x3ac3e583cb033e 0x29e0fb809b012a 0x1c4d589cf0fd1 0x1b40538095000a)) (q (w 0x29e06d829501b6 0x8a41e680fb0139 0x10fa04bc7b7012e 0x29c3db8097015a) (w 0x83c1c4409781b6 0xf2204ec1070cda 0x6dc26f840d00e2 0xe44003800500ea))))))) (q (q (q (q (q (q (w 0xc8403683a50db6 0x8ac3a840fb812e 0x10c40e0825d062e 0x29dc080838501ce) (w 0x83c10c86bf0356 0x3ec06a810b0d22 0x1340af809d0d06 0x17cc2b983210fae)) (q (w 0x3cc19985c70bfa 0x23c1d286db0632 0x1b3c06d80970722 0x25e053829d00da) (w 0x25404d83df0f6d 0x25e07580a7012e 0x83204dc4670de5 0x2b3c3af824d04ce))) (q (q (w 0x25c03682350cee 0x1d42053c0ab008e 0x10c421a81c1070e 0x1a0c10c878f0202) (w 0x1b3c34882670456 0x171c1ca85fd00da 0x1afc04b86af0632 0x3ee05386db008e)) (q (w 0x3ec06a87db0201 0x36c05580a70db6 0x29e18c85fd00da 0x1b6c06ac3ed0cb1) (w 0x1f6c04f80710712 0x424083815d0cda 0x3ee07985e50d9e 0x1abc053806d01b6)))) (q (q (q (w 0x266a087c0eb012e 0x83c37e83a514e6 0x1bec3ed8389149e 0x1b3c06d824d04b6) (w 0x19b4053869f00da 0x1f6c1d2823a827b 0x1c43dd86db009a 0x1b3c06d813d15ae)) (q (w 0x34c2b886af00da 0x29c34f80eb012e 0x1c62087c10f0d06 0x43a09ec6bf15e6) (w 0x3ec341410f8216 0x43c35f82550ad6 0xc642e380a70d3e 0x25c357806d01b6))) (q (q (w 0x1ca40ed406d81d6 0x29e12a84e2812f 0x36e21483ab0abd 0x2f435f8109012d) (w 0x1fd44e4823904aa 0x17f40f6869109ba 0x1a7c05085b70632 0x156205ec4e100da)) (q (w 0x169c02680690fca 0x1440480910142 0x137434880470d7e 0x62205ec0bd09c2) (w 0x59c05240eb89b2 0x944291823902c2 0x167c02687f504b2 0x2443b481050d22))))) (q (q (q (q (w 0x1a7c376807d03ca 0x20fc07580a10b6e 0x6ca03ec0bd0442 0x140c2d086fb03c6) (w 0x14f41f6807d0336 0x2f411080eb0d3e 0x79a03ec06d0dca 0x18cc02780510386)) (q (w 0x19b426c86f30fb2 0x95412c86bf0216 0x9f43fa82370472 0x1d8c054822f0dda) (w 0x2842db85a30db6 0x1c94239404f80fa 0x1a0c19480c90ad6 0x1afc18c85c704fa))) (q (q (w 0x1342ac4051808e 0x32c08381050fca 0x1afc270869100a2 0x284027869f008e) (w 0x15aa027c06d0dca 0x1374027405184aa 0x19b40538762809f 0x5dc0288683020e)) (q (w 0x2ac34f83190b8e 0x83c04b4051809e 0xc642fe805100fb 0x13e036804f015a) (w 0x13b41ca81cb0349 0x42433686bf0e32 0x1b9418c85c7020e 0x14602786cf00da)))) (q (q (q (w 0x24621d845d04f5 0x276027809d0d9d 0x41c3ed80d50745 0x2ac07985e5013a) (w 0x1b3c06580510d3e 0x17bc453404f809e 0x1a0c372807d012e 0x276107829080a3)) (q (w 0x3cc2fe85f900a1 0x1a0c04e80ad0632 0x1d42027c06d009e 0xfec1c282ad0562) (w 0x115411580c107ee 0x1a0c39486bf0592 0x1b3c03a81070216 0x4140368007000a))) (q (q (w 0x8c34880ad01b2 0x1e9a028c04f0d5e 0x25c1f684d90c32 0x144034813d0212) (w 0x1b400383190bfa 0x1a4405680d9020a 0x14602786af0046 0x168c14e8859035d)) (q (w 0x93408d80a10b36 0x7ec32d890b0caa 0x1a4402680510d3e 0x3640568023020a) (w 0x1ca2028c04f0d5e 0x16ac16486fd10ae 0x1b437281fb013b 0x144107804f0d5e)))))) (q (q (q (q (q (w 0xa340d4809c814b 0x1b6c10780a500e2 0x1b94003800500a2 0x13e02786af00da) (w 0x14d40a7845b0c4d 0x181c2e78a77049a 0xaf439486bf03b6 0x78c14e82c714be)) (q (w 0x1440e984a280a3 0x1462d584070dfa 0x1bf4170829d0899 0x209418382710a06) (w 0x8cc0938236813b 0x1412052c751023e 0x20c42ca80a5056e 0x1a7c22684a7098a))) (q (q (w 0x16dc1fd83f7008e 0x118a052c4290142 0x200c29981e50222 0x1bf40528503032a) (w 0x64c379846b0342 0x9f437680a10b6e 0x9340c380470d3e 0x2964928051041e)) (q (w 0x137426b818b0d9d 0x29620380a509be 0x15a4052809d0231 0x2741f68050813b) (w 0xa5c012820e813b 0x1dbc13782dd16c6 0x15a429d81550232 0x1441f682df0a6e)))) (q (q (q (w 0x16dc11b4025813a 0x1a7c34887f50142 0x954052c023013b 0x78c02b40a78d3e) (w 0x119408381950b22 0x8cc23c866d03ca 0x8c34887f50a02 0x29c04f83e905da)) (q (w 0x171c34f86ed04aa 0x182c05085b70632 0x9427a40a781a6 0x2f637281090e52) (w 0x1afc065c0f30c06 0x27c05240d5814e 0x2f2052c0d50892 0x1bec29d8a6b02b6))) (q (q (w 0x1afc052824d04b6 0x1a7c0798603014e 0x1dbc13783e2814b 0x14ec29b811908fe) (w 0x1bec35f856912aa 0x29e126825b04aa 0x228414b846f0315 0x196205ec77d0046)) (q (w 0xb342f2809f0cc6 0x40c367877d01e6 0x29e023869f014e 0x80400482bd0179) (w 0xfb426886fc817b 0x35405e869281ab 0x7940848683014e 0x11bc14d40a78006))))) (q (q (q (q (w 0x9437d40bd81c6 0x11c34f809d04b6 0x42c3ed818481ab 0x1dc437286fd09ba) (w 0x243be80a7017a 0x35437240a7809e 0x158c22540bd8046 0x10743fb88cf068a)) (q (w 0x2f40ad846f10e6 0x4243be8009014e 0x11f2053c09f009e 0x1ca415f40bd81c6) (w 0x29c05e80ca81ab 0x32e07080ca814f 0x2cc4f680610b2d 0x32c012870f0212))) (q (q (w 0x11f2012c0a70dca 0x29c06580250166 0x29e2d88124804b 0x26941e581130a71) (w 0x27447985610a56 0x3e412a835f0df6 0x1f5c440897d053a 0x1fdc01286bf0046)) (q (w 0x108c05e809f08ea 0x154434f815b083a 0x38c036800908de 0x41c34140a7814e) (w 0x144c18480a4817b 0x29629080a48197 0x10a441a84a106c1 0x1441c5831f0dfa)))) (q (q (q (w 0x1364379800d0a4e 0x182c3fa847908ee 0xc9406986910eca 0x1bb417584e106a2) (w 0xdbc08182ff0276 0x9405386e50d7e 0x41c3ed40e385da 0xcfc180872901f7)) (q (w 0x1b9418984d70de6 0x38c36782ed014e 0xf9c1f4839103f2 0x43c18180a4821f) (w 0xe4411081f901c6 0x32a052c3e907ce 0x29c1f480a50252 0xa4405e87da814b))) (q (q (w 0xfb402886fb0e42 0x32e05386e5014a 0x1afc26e800d0ec5 0x144065836f0276) (w 0x29c37280a507da 0x138404e400d804a 0x27c01286bf04aa 0xdbc09d869f001a)) (q (w 0xa2435f405189ba 0x27c05386e5004a 0x8c348869f001a 0x3405a80510d9e) (w 0x9606c8402801b 0xdaa028c047075d 0x7c210403d807a 0x2961a280df1262)))))))) (q (q (q (q (q (q (w 0x29e23581d11135 0x1560e480550355 0x166a065c375150d 0x3ac07740e3853a) (w 0xce44a040eb8156 0x1834317823081df 0x34c2ab84670542 0x3d445a849d0666)) (q (w 0x2a140ed410f8de6 0x17342f5860307aa 0xc1c42841258b8e 0x97c24e41278ac2) (w 0x10341354129856a 0x53e1268556827b 0x66a0aac3ed0745 0x1bb20abc227043e))) (q (q (w 0x160c1f5415d8246 0x209c175416187d2 0x24e04981d882cf 0xb520bbc0c308a5) (w 0x2b41f341858996 0xbd40404189874a 0x158424a87608103 0x79404c418b828e)) (q (w 0x1a6c1bb869c8133 0x17a404141938d2e 0x178c32b842f070e 0xccc16483a30eba) (w 0xa340eb408381a6 0x64c06980a90eba 0x64e03680088153 0x1d3c18c85c70069)))) (q (q (q (w 0x16340084035864a 0x6660e0820a8023 0x66e1c284330501 0x15bc0cfc831095d) (w 0x1bea0d0c19b04ba 0xa940cc41b38a2a 0x1abc37e8b71116a 0xa8c38e41c38142)) (q (w 0x9fc3da41c98856 0x15bc312863d08b2 0x34c317829f0542 0x5940c884a88397) (w 0x51409f80ca82cb 0x119c2cd85570396 0x5162c786228197 0x51a0c8c2a509ed))) (q (q (w 0x9220c2c18511e6 0x1574136812b07ba 0x4e2095c14704ca 0x1ea42ae41398802) (w 0x78c1b3894c83a3 0x59411841d382b6 0x1bda0ebc4670196 0x75c0874035806a)) (q (w 0x213448a854c83af 0x13ac27785030722 0x79e24986fc83b3 0xa1a0fbc6b50dc9) (w 0x15dc0f480bf0812 0x1f6c19640bf8142 0x37c1a4838e83f3 0x7dc37e41fb800e))))) (q (q (q (q (w 0x8160d98b3b07e2 0x20a0f0cb7d03c1 0x175437240838b56 0x1a0c35781ed0dfa) (w 0x1fea10bc0a10aee 0x13c00483910166 0x1374376846709de 0x294069862f0de6)) (q (w 0x87e26c86af03da 0x140c275846702a5 0x1b741648423109a 0x1abc0f6821f0082) (w 0x1364069862f0de6 0x23cc0c4800882a7 0x30c3a989ed043f 0x88605287630482))) (q (q (w 0x140c16484231099 0x1bb423384eb041e 0x7b4110804109ba 0x18bc37981530d5e) (w 0x1d8a020c4d901a6 0x284c50880c90482 0x119c376415383c2 0x40c401850309d6)) (q (w 0x83c069862f071a 0xfb40a986af03da 0x3cc3018041012e 0x10608484d90de6) (w 0x2426883ed10f1 0x29402786830dfa 0x1bf410784d08207 0x85c08181538d06)))) (q (q (q (w 0xe8a020c1090082 0x1c7a081c7db0e1e 0xf9c1c885890a06 0x1d14023818913d2) (w 0x7b41f68423041e 0x11541d181030d5e 0x1ca4020810b0fb6 0x42c3ed810908aa)) (q (w 0x2e1422a41898082 0x42c3ed81090312 0x3b40d141898082 0x1b2c26f86910482) (w 0x130436481d908ce 0x424353867903da 0x108c069862f0de6 0x42c3ed818908aa))) (q (q (w 0x5dc20f40ed8082 0x176c007832f094a 0x19fc21a83fb05c6 0x17940ec846707e6) (w 0x108c069862f01e6 0x2007c1ed076e 0x1a440b481a30f86 0x1ca400781ed09be)) (q (w 0x1bcc08480ed0d5e 0x62422a84230746 0x2e14020810b0fb6 0x42c3ed810908aa) (w 0x42c08140018082 0x7e416a400f89b2 0x3c18584d50216 0x402384d909ae)))))) (q (q (q (q (q (w 0x1bf438784d0801f 0x105c51a40418d06 0x82422a83ed0846 0x42426c87db01d2) (w 0x3e000800f0216 0x1bec10180330b41 0x11c042804f0e1e 0x104007846b0002)) (q (w 0x137408140338212 0x1572019c0330216 0x1582020c43b163a 0x42c3ed847b02aa) (w 0x214020846b09ba 0x4019800f008e 0x83c04686e48067 0x1a0c37e84d10176))) (q (q (w 0x15dc32581090d5e 0x3cc05083190bf2 0x1f6a042c04708d6 0x1a0c37e8a4f09ba) (w 0xcc042810b0212 0x600786f30002 0x19e2007c3990dd1 0xce32f8a110712)) (q (w 0xcc1fe843709e1 0x10343de403381d2 0x2ee0f681d8810b 0x1d2037c06f0d21) (w 0x69c0c04075834e 0x40e09a869081db 0x1a42035c06b0d21 0x6ec348406780ce)))) (q (q (q (w 0x5560d381de826b 0x19720bbc80d0d21 0x69c1cf4181834e 0x6ee1d886908313) (w 0xf120ecc1a71199 0x283434841df834e 0x7e6511869083c3 0x1a42101caa30d21)) (q (w 0x69c2454217953a 0x8a60d38b728443 0x982118c1a71119 0x69c3224233834e) (w 0x8ee0d386c0846b 0x1a42120c2430d21 0x1db434842438f02 0x9460d387a68493))) (q (q (w 0x5fa12cc1a70a81 0x69c483417f834e 0x9760d386d084b7 0x1d9a0dbc1b70d21) (w 0x69c0ee425f834e 0x9160d3824483bb 0x5ba130c1a70901 0x69c2d7416f834e)) (q (w 0x6d60da869084cf 0x1a42135c1a704f1 0x4b4348427185fa 0x18e0318690825b) (w 0x1a42011c0230d21 0x9c3484277863a 0x2760d3809c804f 0x1a4209cc1a70271))))) (q (w 0x744348412b8256 0x7460f98690834f 0x1afc000c00100f1 0x8bc02b893880f3) (w 0x8320f9c4d900f2 0x4133c267020e 0x74c014425784ae 0x185830a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581242),(6,14429937778),(7,103372455717916840257314871),(8,6287799533827022899667315317899304),(9,963884132261617799),(11,136903090692231),(12,968389382498607239),(13,118761685377159),(14,1121499123834781831),(15,14161666199),(17,14429937710),(18,103366643572850),(19,139101174456366),(20,995415378846400626),(22,139102583791803),(24,69823361699079383689961519),(25,12987642871350889250960),(26,623992506203507668607664840750),(29,9187537010630480781426),(30,8080520683831348519046),(32,76473745587089785239273586),(33,69520835506133846121111594),(35,1581239),(36,8338910223695779127410),(37,1121499123834839191),(39,147),(40,7121285479051029528691),(41,12322888955985366491143),(42,11142189240628413808657),(43,9150621001736144822319),(45,193522167373904),(47,7822351843439678726283),(48,84672462856327),(49,6936818029516498550830),(50,9187514494833447780466),(51,9731956782),(53,9597706286),(54,1794195),(55,9597673518),(56,12214525975),(57,968376734557823090),(58,7600707155339020124207),(60,1523776),(62,193528677974172),(64,8486466093160757583943),(65,4612199477169258881094),(66,886434588963482601017181659183),(68,1135020366265188439),(69,136354878382214),(70,8338914727845095194738),(72,76472896883739457244954738),(73,981901281160552563),(75,193528677498968),(76,6644457523),(77,128650578813027),(78,1035927973611823126),(80,432),(82,14698537099),(83,70730536237639808068935794),(84,69521278336098901424799831),(91,8043748803868984664179),(93,7505118021741274460479367745593399),(94,1187868),(95,284758551158957378383563317290),(96,4362567735),(98,826971452515142071626267508750),(99,75263639108311990523805835),(101,7342539321923665289294697726435384),(105,420),(106,16644784284),(107,1139531114798727325),(109,4612095889978306289720),(113,12684107832),(115,1540279456911474758),(116,1135020366265188440),(117,1035946124077326450),(118,1053936882281431087),(119,13355924648407215857675),(120,5760432135305891039584357900853274),(121,428),(122,66524816007216),(123,23624032348),(125,13825712209),(127,1035947225468428422),(128,23623032912),(129,127005875298350),(135,70726403662499259624120368),(136,83016886444082),(142,9334894775044209459368),(144,7626485627222915987498670978637868),(146,11843796068308227907606),(147,76473745605120678637518962),(148,68723839049754),(149,5132066192175863080629072191963182),(150,968358592347521070),(153,1558361475721682970),(154,11476787246),(156,75264192600716640523984943),(157,102816619053134),(158,12618608887589447065655),(160,1612345298024603689),(162,200666509836360),(163,1139547609688113266),(164,113259361722383),(166,13423141001),(167,12415672368),(168,1139547609016713330),(169,16913186972),(170,797231703320035375),(171,115461137539186),(172,8597223189171867369610),(173,120410953375858),(174,126447528566823),(176,8043748798918967836787),(177,28791455836),(178,13355924648405873598509),(179,968390482211733654),(181,118207835938951),(182,100617462112370),(183,69520134538887691735285807),(184,517973337956999210),(187,1859630),(188,1945599024791339022),(190,102816485367922),(191,70730241085224981237751855),(192,1053958323831988271),(194,76473745627646373356224626),(196,569508639874070957905364803631),(197,9335174024612539990130),(199,562998336295403549),(200,37781330205425513399631886),(201,14697971846),(202,134155586650226),(204,8782565628357388804040474159865898),(205,193522435743821),(206,986406528444670087),(207,1837662170402906188),(208,106390084167925903277785128),(209,481918149437308975),(210,27381162063),(211,9335174024062179360814),(212,842271545871089778),(216,1121499123901980838),(217,193530690240599),(218,9334894760748007702574),(219,12550856750),(220,138553096110160),(221,6899902023371278147630),(222,1139547610358931637),(225,76170960549680341292859439),(227,15705333875),(228,3357640723525651480605),(229,60150082125198666049879645776956055592),(230,1441218405574451217),(231,1918682085339255078928),(232,7932937721840172687406),(233,76473745605122327905419378),(234,819754100241612915),(235,4126130650083166002346844410791903476083810359),(236,76473192009122788559372335),(237,23623073880),(238,105565264420911),(239,569508639874070957905968783407),(240,833259400894464046),(241,139104933027954),(243,138542827659319),(245,139104664330354),(247,282266651374322594358569009170),(248,16913186907),(249,1117021915640709175),(250,76473745623133975555154034),(251,193528677245016),(252,968374537145081902),(253,1058466323317743731),(254,102816619585650),(255,100617327632498),(256,102816350888050),(257,828762946549137454),(258,1585405623944298583),(259,120410819158130),(260,138552827674704),(261,1072090530805345312993221902378),(262,105565599793208),(263,1753177),(264,100061397057586),(265,8486326530504804843567),(267,9187577528183787012142),(268,23624073308),(269,37480722140570882396266543),(270,120410684416114),(271,9187464955236942168198),(272,9003065053097269018671),(274,58830449360938),(276,99517681762351),(277,4362461225),(278,124258908258418),(280,1053936882281472047),(281,8486520188037359353903),(282,8486470650642897723439),(285,8486344547652093501487),(287,1139547610493149365),(288,968374535534501934),(289,102814404665390),(290,76473192153242926383783983),(292,864776900698095662),(296,8633918497493259206703),(299,837736055506919471),(300,70729060223369592003510319),(301,8486430116044812189743),(302,76473192009125537338515503),(303,8634062628076712517679),(304,79169199767599),(306,9335174018562608398450),(307,864793387399053359),(308,9335043406478376927403),(309,76473192036149335736811567),(311,134704335839346),(312,842267148361449518),(314,36574249208860684530696198),(315,842273195205484590),(320,23623073872),(324,3357663241523519938582),(326,517963990832963606),(339,1116998272918495292),(340,15436898419),(343,15090877872899011051560),(351,2031708),(353,1135012671697158205),(356,753752),(357,8670811988389457387634),(359,1040432681274458250),(362,1139547610761887858),(363,175926223011888),(364,91280983579205981331382286),(365,842273746773524594),(375,47834058006550),(377,13208332681419567013961),(380,856689267197407851383156326406),(387,1139547609419292786),(389,9335174026812032729202),(392,12618036865563303231567),(396,413),(400,120410684416142),(401,66528238829624),(402,416),(403,517967839459205205),(408,225331384385924658206408327174),(409,424),(411,8670811987839701573747),(421,995415378242396298),(422,579422134970316159343226077299),(425,1630361895557537869),(426,1630361895557636173),(430,136352328237113),(433,1040433780785995891),(443,4243215057748501389391),(447,124259378307186),(455,8080637785666051260531),(458,175926223003701),(461,981902925864427635),(462,130305953980587),(464,6863013045421294633075),(465,720976),(467,292764215570382870),(473,1058467423098429554),(476,2031837),(477,4612095889978306289712),(478,103371201222221288014553143),(479,842273745968218226),(483,1441218405574606903),(484,47834259308566),(491,1540279456911376406),(503,7932942225992777425031),(506,75263971167721363864731762),(511,517972787932479526),(517,1558296054712647754),(518,126457662332999),(519,56826413437437135541125235),(520,1558295504352788506),(521,12415672380),(525,968376736503914610),(540,12323460982407812210705),(541,1139547610090455154),(544,414379548592275504),(548,986407080079573106),(551,9335038899576925937778),(552,12765628834750780792858),(554,753744),(555,1099002566443196530),(556,921139219441970303187357696050),(557,842274297670320242),(559,9298280536463375671411),(564,9335174026812368273522),(566,1121511768487010418),(569,32989308665882),(574,986406526230118514),(579,1040449725516800150),(580,972895730905047175),(582,1062978718233084019),(583,13208413748962376736809),(585,68723839295543),(588,842273747645841542),(590,4362567728),(591,13355929156955920621615),(597,1139547609419415666),(598,1139534962821079154),(599,1837662170402979919),(600,579421832443650278667359617050),(603,8338910223695174844530),(608,6107562013),(616,8389328925),(617,26391433527334),(618,15906685155),(626,950359589014364275),(627,32989308600346),(635,2398346971951317434382),(636,6936818044912748806259),(637,517946946456313882),(638,12987642871351694966928),(645,70730646814484068185931814),(647,129361814882671981649944602),(648,8043748803866770071667),(650,193522167414871),(651,569518312461471699435135221875),(655,6936818045460558168178),(660,9335110950026084720754),(673,837770147146031219),(674,517964540790104090),(675,1044962120431878259),(683,4362534960),(684,130872972157190267312922638),(685,76473745587107379573063794),(686,1139547610090717298),(687,1441220604597854264),(691,213856219643910),(693,1441187618846343197),(694,213308745809960),(695,224853617901608),(696,3449143),(697,3481903),(698,463919145969901590),(699,3547451),(703,986372986695770134),(704,6899902032168378056819),(706,3514653),(711,222656742391880),(712,1441290429693173816),(716,2892079),(717,4362567736),(718,481917599077490714),(721,3547439),(722,1139547610359202005),(723,118209782169742),(729,8120885328),(731,3547447),(743,3547457),(745,26297235985448724523532298),(753,3481935),(754,3514703),(761,3514711),(762,3383643),(764,3514715),(765,846779544618819726),(769,3514721),(773,3449191),(776,193522435817501),(781,3416427),(787,12214345785),(791,3449203),(809,8634062630277010899082),(818,7600923328665922953231),(819,128658297176111),(827,8486488680436113793171),(835,138548934844507),(836,12885655640),(837,3506368),(859,846816881224440323224990384150),(867,8634062628076712550547),(878,16644751449),(899,118761685925959),(903,2031705),(907,113809789468811),(908,4362526768),(916,14631010397),(918,105563585749051),(928,2629947),(930,129207382007947),(931,129205167079563),(936,3099395317540793450536),(938,14698111110),(939,3383607),(942,3449175),(944,139103053766856),(945,1695790),(952,1139516821147631770),(955,120409073827982),(958,12550627462),(967,35738087718941),(991,1135026965750415424),(994,986406529451647123),(995,84672462856331),(1003,120409074057386),(1005,13825605713),(1008,1139544860908855483),(1009,79169199677487),(1011,8486470663288824971407),(1012,8486470663288824971398),(1017,936862535503896711),(1018,126456051392551),(1019,120410617782426),(1022,136352328261805),(1033,869297544030929050),(1034,139104060383445),(1036,9039899997201130422428),(1039,1139539913039519898),(1040,11142869348500019470378),(1044,8154384215269987958920),(1046,981890282352779328),(1052,120409141239986),(1057,193522167308361),(1058,1892398),(1059,264946674421302480245042307086),(1062,1139544861848600780),(1067,139100771729565),(1073,139100771664029),(1078,1058466873409683661),(1091,12282159242),(1096,981886983818403975),(1101,1040449725516931207),(1104,129205234262155),(1111,120960977551547),(1118,1139547610627408053),(1122,1558330689396105298),(1125,8486466157489234174016),(1127,1139516821147566234),(1129,3357703773920434716701),(1138,1139513521673158810),(1144,1121523315238314134),(1145,136903762043084),(1147,1040450275608289415),(1152,1139539913106481325),(1154,9335110971468977643707),(1157,968376736504135827),(1159,864791189852258327),(1165,14564376781),(1174,1139544861915447469),(1180,1925166),(1186,1121530463137489065),(1188,12618090910408166268950),(1189,12618090910408166268998),(1190,75264635318065312367788238),(1191,1139513522344231051),(1192,1072111691360620170398830813226),(1201,963884131925835915),(1210,1639378441399312428),(1214,102816485294234),(1217,981904030141407378),(1218,120411087610010),(1221,1139516821147631786),(1229,1139531116342476954),(1235,1121502422705283248),(1237,98416425255046),(1245,990912328974688403),(1249,963870386151342219),(1251,139102919409821),(1252,11437499272096421175334),(1256,15705333967),(1265,1558295503815794717),(1268,118207634620554),(1269,113809789468807),(1270,118211392782471),(1277,121510397894811),(1280,995415378779332754),(1282,1139544861848338604),(1300,9799082127),(1302,806229005225246854),(1306,138553096110173),(1316,1139547610761617589),(1327,139100906021032),(1330,117661569327182),(1335,968376736503939206),(1336,118207835955342),(1339,175926223011896),(1363,13355924648408021327914),(1364,105563519320203),(1368,842273747646120104),(1374,1058466323049701515),(1387,11437499272096421175318),(1388,136901614297260),(1401,105562780344367),(1406,175929981149244),(1430,1139547610627350707),(1433,299616854461565931802300153900),(1445,1121530462466654392),(1451,8634098644228005576842),(1452,13872496536164938293303),(1462,1139544861848379573),(1464,128655343083563),(1484,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1abc3fa82551391 0x2842db822f00f2 0x1b6c04286ec84f3 0x9e41858465030a) (w 0x34c305822f09b2 0x1e2042c1f31272 0x1abc04286fd0926 0xa8408f856e810b)) (q (w 0x95406083951392 0x16dc18c85c7034a 0x135c042411f8142 0xa7c09f8010810b) (w 0x166c2ab89c90542 0x460f680a10b6e 0x19b209fc60309f9 0x18bc05d41a5820e))) (q (q (w 0x119c1dc80bb81a6 0x21435786f30dda 0xf4410a8ad683e7 0x253431d86db08b2) (w 0xd4c18d83ed0b1e 0x140c21184550592 0x13ac05d8391076a 0x186c05085b709de)) (q (w 0x34c31781ed064a 0x4205dc5270a7e 0x1bcc05d846704aa 0x21400086bf03e6) (w 0x1d42008c6af0ec6 0x123c283884302ca 0xd5437d810f0d9e 0x182c18c85fd057e)))) (q (q (q (w 0x13bc1da83250c36 0x18bc376846709d6 0x2ee37981ed01a6 0x1b34375811f0dc5) (w 0x182c0eb86ec823f 0x34c31783250c36 0x1afc05d8527023e 0x429f87630022)) (q (w 0x14a008c6af010a 0x73c2b384af0636 0x15bc1da80870ea2 0x13ec12782530ada) (w 0x66c27784eb01de 0x119c152855f02ca 0x1bb437e810f0d9e 0x179418c85fd0b8e))) (q (q (w 0x18bc192861b01e6 0x1d8c35f803501a6 0x214008800103da 0x26c37640118d5e) (w 0x4613c8010806b 0x1540d24053908a 0xa8c34184dd0d9e 0x168c37981690346)) (q (w 0x4403c81ed0142 0x46357808500a6 0x8bc21d8b2d0081 0x5dc020c011010a) (w 0x210c0e6875080a7 0x1b3c21384250cda 0x1d8c15f81070dca 0x17f42358011011a))))) (q (q (q (q (w 0x634117835d041a 0x1bec1e3829f01ea 0x1abc04283190b8e 0xc8a043c0010d7e) (w 0x145402d8b591666 0xa7c04386db0dba 0xd7407a83c7031a 0x8bc37686bf0df6)) (q (w 0x19042fe85c70d5e 0x1bea02dc0010632 0x402d86bf04ae 0xd74133884480b7) (w 0x16c000822f0d7e 0x102029c05300b7 0x21e042805b13a2 0x62c21183ed0d11))) (q (q (w 0x2a9c26186e505aa 0x1bcc5b886cf093e 0x404383250c36 0x11ac23280110d5e) (w 0x214029805b0082 0x440f386ae8023 0x10634f801180f2 0xe0c1d140538116)) (q (w 0x150c1f684190fe6 0x27ac05b84890032 0x5144ba40198162 0xd40b8832705e6) (w 0xa1415282a10dda 0x16cc1ac86af02d2 0x1bcc00c86db0a2a 0x15dc079860309b2)))) (q (q (q (w 0x1d8c069860b0142 0x10405889eb0186 0x6637d805300f2 0x84c06181e50b39) (w 0x21605a85a700b7 0xb6202dc05b0209 0x9ea034c04d00d2 0x91c0e1812f095a)) (q (w 0x1abc2ce81e50496 0x1bcc23580110002 0x2c44f580c30162 0x1d8c00c807900a6) (w 0x76a00cc04109b2 0x10ac06484c101e2 0x1614151878f0ad6 0xc642e380f30c06))) (q (q (w 0x21e105860680a7 0x181a046c5f90a1d 0x137400c409b8332 0x2ee1bf85a48033) (w 0x49c07f80c700bd 0x5c2ae80bb003e 0x260c500814680bf 0x7fc10e8150818f)) (q (w 0x3be00b80a50012 0x2ee07780bb0ab5 0x2405283f30d6d 0x16c36d809f0156) (w 0x435e8069010a 0x168c07985f3002e 0x3be00c87630142 0x10400b80a50325)))))) (q (q (q (q (q (w 0x86c4a840f18032 0xd5c05f824d0396 0x5c411280cb0282 0x1b945b886f3006a) (w 0x186c07780f10dda 0x28406983250c16 0x136402087630a4e 0xd629f80190d5e)) (q (w 0x29405fc1f10dc9 0x21402d80ab0012 0x2842d186f300d2 0x10400b87630002) (w 0xd400c86af09b2 0x1c5c02f8aa8806b 0x2ec11980b50012 0x6400b87630002))) (q (q (w 0x440e180788033 0x11ac02080190ec6 0x6626e803509b2 0x4b201ac4950271) (w 0x145c05a86770eaa 0x74405a83a10206 0x83c2ba405b8032 0x46c1d0805f813e)) (q (w 0x103449c86f307fe 0x1b6c00c86cf0dda 0x2114020804f00b6 0xe9401f800880b7) (w 0xfe3b0899b083e 0x2bf2034c55902f1 0x58406880798e5a 0x22c0ef80210b4e)))) (q (q (q (w 0x171c37d80010d7e 0xe84357805b0632 0x21602080b5009e 0x1345148af30ab1) (w 0x14c34140ab816a 0x169c3aa80cd0dca 0x2141b180090156 0x1abc00086bf0082)) (q (w 0x21602d80a1009e 0x1e635f810700f1 0x21436d85b30fb6 0x437d83190b8e) (w 0x1d42042c0190d5e 0xe1c24e84310382 0xb241a8872d0d06 0xfb447980d10746))) (q (q (w 0x8ac1ca83e902c2 0xc6401085a70b8e 0x1afc02d818903be 0x6436786af0002) (w 0x21402780b50742 0x64437e40218082 0x134514803f15e6 0x435f87550b4e)) (q (w 0x3da01fc04f0d5e 0xdc287807b0c06 0x169c39687290186 0x6fc3f18a29020e) (w 0xde05a804f0d7e 0x1b3c3ed814900d1 0x17e41fd82f880d3 0x13dc28788d300b2))))) (q (q (q (q (w 0x1cb434187290186 0x1a451481070b4e 0x584176814d006e 0x23c4004803f0dca) (w 0xe8408d802106c6 0x435f805b016a 0x64367804f0d5e 0x11ca010c041010a)) (q (w 0x1cb406183110132 0x41c0308479041e 0x17c1d081890236 0x1bb420684390cda) (w 0x1794367804f0d5e 0x182c000868b0be6 0xde00c86db01a6 0x7a421a84310ea1))) (q (q (w 0x50c10c82ef0382 0x83404f849d0346 0x41c082872d0d06 0x2dc402a866d00ba) (w 0x1afc0fd80df0de6 0xc642fe86cf0002 0x1b6c05085a30d5e 0xdc1b180090032)) (q (w 0x13c020805b0042 0x41c0188260807f 0xfc37280530d06 0x1abc3678021006e) (w 0x16c00080410d7e 0x60c0f040218032 0x80c0b687fd04f6 0xc037893903f2)))) (q (q (q (w 0x211400080eb0116 0x6f4235812a8063 0x29c0fc40379272 0x2e643f483f51272) (w 0x2314120403f82b6 0x2d43f480090722 0x14e3a08a768083 0x99421e84150491)) (q (w 0x1660f1821704da 0x16e0fa8b4b04c9 0x2540638059047a 0x6f40d3846b032a) (w 0x110202cc93903c6 0x11ac43682c30846 0xfd40b383ed01a2 0x56c224847d1732))) (q (q (w 0x19405a800103a6 0x61433340698032 0x11f444d8754810b 0x1e204ac0b502b6) (w 0x16cc05087db0b9e 0x437d80310db6 0x1a7c35780210032 0xc02040318022)) (q (w 0x9342fe82030bea 0x10621480db0502 0x1a0c061808d13c5 0x1f6c03381070b4e) (w 0xcd437e82a50082 0xfc01486e5006e 0xa6367804f016a 0x103437e820f0105))))))) (q (q (q (q (q (q (w 0x1afc01486db00b2 0x1a7c36786af0002 0x6401880210022 0xa642289390de6) (w 0x1e457981490ab1 0x1abc00086bf0b9e 0x4434f80b10032 0x4434f808b0142)) (q (w 0x211a018c6fb0052 0x41c3ed8af30292 0x2dc419a81c90d06 0x25426b86e50de6) (w 0x435f80110d3e 0xde00c86cf0d5e 0x98c2d980fb0419 0x1bec01880370db6))) (q (q (w 0xa400086bf0042 0x20a443640318032 0x59c0df87e3002a 0x1a41f587e90fce) (w 0xa400086bf02b6 0x194008869f016a 0x5600c80310042 0x643ed8af30775)) (q (w 0xa435780010d7e 0x1fa42fc8132807f 0x169c06488910a1e 0xfc0838a290d06) (w 0x2d402786e50852 0xc404286fd054a 0x8401480110d3e 0x435f86af0032)))) (q (q (q (w 0x2e6423583f4807f 0x2d401f815b002a 0x4434f80210032 0x37c3e340158062) (w 0x127405181ee807f 0xe542ba84e708e6 0x83c061872d0456 0x1afc0108061020e)) (q (w 0x1bb402f86af0002 0x2842e780110d9e 0xccc2f184390cda 0x6400a86db0052) (w 0x41c01f807c8083 0x10e433680410012 0xccc18c85e30bfa 0x1bb400a86db00be))) (q (q (w 0x6401486cf009e 0x5242ac80a0802b 0x1a7c00086bf15e6 0x10601480190022) (w 0x30c39680530509 0xb3c0308107049a 0x135c5b8803f0012 0x13c35780010d7e)) (q (w 0x5401480110d3e 0x72405e403f8082 0x135c3798b71066a 0x1afc020803f0dca) (w 0x6436786af0002 0x21a01fc0150052 0x108c08c8219030e 0x246c24a884d047e))))) (q (q (q (q (w 0x78c0c5844f128a 0x2dc435780010d7e 0xc400a803709ae 0x2406f80210052) (w 0x4434f803f0162 0x26c3084031809e 0x1a0c01886fd031e 0x1abc00086bf0e5a)) (q (w 0xdc26b8b71041e 0xa40108011002a 0x4042cc80548023 0xc636787db0cda) (w 0x4437283350391 0x2dc401881070d06 0xdc36d84d70de6 0x1abc3678029002a))) (q (q (w 0x8400c80010d7e 0x460a580908003 0x157200ac19b033d 0x13943294019818e) (w 0x44be829b0376 0xa60be80008043 0x2018c2b90001 0x5d400040378582)) (q (w 0x1060bd8000807f 0x2029c1a90001 0x384000405581ca 0x17e06e800080b3) (w 0x2032c0cf0001 0xa5c000406781b2 0x1e614c800080d3 0x2041c2950001)))) (q (q (q (w 0xa6c0004085858e 0x2360fe8000810f 0x2048c2bd0001 0x5cc00040958402) (w 0x26e16280008133 0x2051c77d0001 0xb6c00040a78596 0x2f60c080008177)) (q (w 0x2063c9050001 0x1ddc00040c99202 0x14602880008197 0x2066c8cf0001) (w 0x103c00040cf83b2 0x366409800081a3 0x206dca490001 0x2ac400040d781ae))) (q (q (w 0x37e55e800081bb 0x2070ca6f0001 0x116c00040e588ae 0x3be236800081d7) (w 0x2078c98b0001 0x8d400040f58442 0x3ee11d800081ef 0x207fc2430001)) (q (w 0x964000410384a2 0x47e4858000821f 0x2093c4f90001 0x1f84000412b8e8e) (w 0x4ce3638000825b 0x209cc8af0001 0x974000414187de 0x5164a780008287)))))) (q (q (q (q (q (w 0x20a5c8630001 0x97c000414d836e 0x59619b800082a3 0x20b3c8a10001) (w 0x4ec00041699376 0x5b652f80008277 0x20b8c1b10001 0x17ec000404b8096)) (q (w 0x5d61df800082e7 0x20bbc51f0001 0x215c00041798b02 0x5f641c800082f7) (w 0x20c0c2450001 0x1dc4000416f82de 0x12602480008307 0x2009c0130001))) (q (q (w 0x106c000402d805a 0x61e2948000830b 0x20c4c7d70001 0x6d4000403d807a) (w 0x63613580008317 0x20c7c2710001 0x1cc000406380c6 0x8e011800080e7)) (q (w 0x20c8c2770001 0x12640004027804e 0x7600e80008327 0x20cac7c50001) (w 0x23940004199833a 0x47608e80008337 0x2006c00d0001 0x10f41344001804a)))) (q (q (q (w 0x1a0a012c085138e 0x21635f86fd0252 0x24e1f385a50125 0x1643b1806d0699) (w 0x1b601189390322 0x1b9437683770d9d 0x8c36d86fb07e2 0x1b72036c06d0ec6)) (q (w 0x103407341298046 0x108c20e81290722 0x16401186db0366 0x34c18c875d0bfa) (w 0x38c04140e78ec6 0x4441eb81e51196 0x41436e835d013e 0x3cc2f986db00de))) (q (q (w 0xf1c41640e38046 0x62c37d829d0a2a 0x1b436d80e300c6 0x17f42e3802701ce) (w 0x8c3b1869f0632 0x3cc2f9813c804f 0x1a14215845080c7 0x18c37386f50da6)) (q (w 0x1a7c01380c300ca 0x8c36d80f30bf2 0x9e49c876301ce 0xc642fe82050db5) (w 0x53401180e7004e 0x194c09a8320804f 0x1640108191031e 0x2e2010c7631272))))) (q (q (q (q (w 0x18e01180cb0266 0x14c10e818f0311 0x84031806b0ca6 0x863b1893900b2) (w 0xf242bf808114c9 0x9406b40638db6 0xe4404f8062804b 0xc03786530196)) (q (w 0x8c3b189390042 0xfcc054402180b2 0x1b6c010876300c7 0x13c25b406b8046) (w 0x14e01180ff00a6 0x2e404a808f0459 0x11ac011806b00a6 0x1a1a029c0211272))) (q (q (w 0x1f6c37282c9020e 0x18c00c8101041e 0xc6402985fd000a 0x9c3b1893908d6) (w 0x8601080230db6 0x1152011c06500f9 0x82013c7db0e52 0x57c0344021829a)) (q (w 0xa740414053853a 0x1b61f6870680d7 0x134a010c8450041 0x88c5b6406f80a6) (w 0x6aa040c117031a 0x269a047c3330ae6 0x13404740318062 0xd24020848c812b)))) (q (q (q (w 0x9b409881708153 0x13341a5848c8173 0x32600e803f0192 0x154054854b00d1) (w 0x66a02ac0410e8a 0x121c08f403f807e 0x151a054c0af017a 0x22f2057c137061a)) (q (w 0x6841574037806e 0x17f400a81c1038a 0x11404340158b8e 0x40a06bc6530842) (w 0x38e01080a50326 0x102a073c09902fd 0x174c19880c506b2 0x66410f40c585ee))) (q (q (w 0x11409c40ff8db6 0x6643b081790012 0x406010805902a2 0x1a7c0ea806b0181) (w 0x1ae01b804f0d7e 0xc3405140c189ae 0x44607e806702c2 0x1b6c01a81010182)) (q (w 0xd626b81c70042 0x6041a681990011 0x582080c02100b2 0x1b6c0548009061a) (w 0x2e40a288870202 0xd601a84d70042 0x16440f805501fd 0x13c0b5800880ab)))))))) (q (q (q (q (q (q (q (w 0xfb404b40ff82ca 0x180c05180b30126 0x15407f809781e6 0xd401086db0cce) (w 0x26c4964055820e 0x504049801d0a5e 0x28a42d380e10196 0x199c36d80f7016a)) (q (w 0xd6010803500aa 0xc00281d5019d 0x30402c811080ab 0x56447b40938db6) (w 0x1b6c0548009015e 0x135c04980b9028a 0x13c0bc40938042 0x26c02c80968137))) (q (q (w 0x1b6c021815f0296 0xe6c004409795e6 0x4340a580250082 0x84333825b0b4e) (w 0x94032810c804b 0xd404980970db6 0x1744e140258042 0x8402a804f0012)) (q (w 0xd402c807c806b 0x3cc30183cf020e 0x23c1308664806b 0x5e4041815f053a) (w 0x28b2020caf303aa 0x1402ac02100ea 0x840208007019e 0x25e0a4808e8127)))) (q (q (q (w 0x98414e812702be 0x24c06180590962 0x26e010803515e6 0xf3c083810100f9) (w 0x2a605c814509ae 0x12c0af80950209 0x8408680cf0296 0x25605c814509ae)) (q (w 0x19c258814f059d 0x2bcc04a80c300b2 0x26c05c81450152 0x135c01b80f30c06) (w 0x2204ac0250042 0x2a60b2809b809e 0x83c12a812514ed 0x754041829d0d3e))) (q (q (w 0x27c35f839d01b6 0x140308179071e 0x18c01283cf0152 0xd2031c095004a) (w 0x1f201ac025006e 0x2be07980a98c06 0x41c01a806300b2 0x432012c025079e)) (q (w 0x10a01ac05502f6 0x14031c17902be 0xd60108165006a 0x25401a80370125) (w 0xd6010802515e6 0x9e02c8065004d 0x412012c025006a 0xd6095805d0096))))) (q (q (q (q (w 0xd404d80b100c1 0x8404a80250cce 0x16406480a2806b 0x98435f409380be) (w 0x199c04d8167053a 0xfc00e40b98042 0x199c04980350172 0x760108095004a)) (q (w 0x173c35f86270b21 0x96083801d0142 0x75401ac11701d9 0x1401fc10302f2) (w 0x1d453880088127 0x40a04ac1650042 0x25a05cc02100aa 0x1c0bc815f15e6))) (q (q (w 0x135c01280210172 0x5e401a8040812f 0x135c04b8003000a 0x54a012c021004a) (w 0x13c004816b020e 0x8201ac01d02ca 0x9401a80418cce 0x3c10781f6806b)) (q (w 0x1b6c30185f30d3e 0x21c0038054801f 0x94021815f02f2 0x10e010803515e6) (w 0x10c0028af300c5 0x960108025006a 0xd606180650109 0x2aa012c01d004a)))) (q (q (q (w 0x2842d386bf009e 0x1141c7807c8087 0x174082804b010e 0x26406e4055820e) (w 0xb5c14e80690106 0x180c02a8af30d7e 0x10c05085cf01e6 0x1342ac86be80bb)) (q (w 0x2c4030810515e6 0x46c0a481ac80c7 0x1541368af302e2 0x180c021800900ba) (w 0x28402785a301e6 0x2840318021004a 0x7401a80250042 0x1aa012c4dd003b))) (q (q (w 0x1efa01ac01d09b2 0x294285801f00da 0x24091871702ca 0x164202ac6bb0d2a) (w 0x1fd4269405d84aa 0x1a7c02e810715e6 0x840bc815f00c7 0x8402a80a10b9e)) (q (w 0xd601a8025003a 0x7401a89630011 0x15fc1de4035809e 0x17cc487823707e6) (w 0x1a5405085b701e6 0x15635d86950246 0x1364081803703a9 0x57c031805480d3)))))) (q (q (q (q (q (w 0x1a405085cf02f2 0xc00289ed0db6 0x740108025006a 0xd60598510804b) (w 0x3cc30180590046 0x8e00e80250146 0x1c5c00484dd01ed 0x9600b8021016a)) (q (w 0x180c025817b00f9 0x38c00480f30e2e 0x5c01084d90286 0x12e00e8023004a) (w 0x2fa02ac4d901c5 0x12c00b8055004a 0x5c0518023003a 0x48200bc01d0046))) (q (q (w 0x210c2ab81c10e1e 0x1b3c238835d0df6 0x3cc30186bf00ae 0x8400b83190c82) (w 0xd7426e809c803b 0x8404d8717013e 0x1ada011c01d002e 0x9607985f30afe)) (q (w 0xa7437281e502f9 0xa3401282a70422 0x27c36d83f306ba 0x7401189eb13da) (w 0x19406a401d802e 0x7600b801d00b2 0xf42e7829d15f9 0x13c37d80090142)))) (q (q (q (w 0x8e35f801d002e 0x104403f83730189 0x25244a5842506e2 0x1b740d985b3072e) (w 0x17e430180430db6 0x3cc01785e50be6 0x1b3c37d80090dca 0x5c0108023009e)) (q (w 0x13740454023803a 0x8e00e8023002e 0x1341308053011d 0x41435f806115e6) (w 0x7401080230162 0x1b9439482748047 0x16406186cf0df6 0x19c004800b00ca))) (q (q (w 0x2e00b802300be 0x2400580b70025 0x8c02f805900ce 0x4fc079400b803a) (w 0x2944d581028027 0x42c04a40178042 0x42c044401d808e 0x8e36d802d0212)) (q (w 0x76005801d0016 0x11c04081d50305 0x5540188118804b 0x1152018c45f005f) (w 0x4e4211810b0fb6 0x2c0288009008a 0xc604c8030807b 0x117c01880d9005d))))) (q (q (q (q (w 0xf408580b90026 0x2c00e8021004a 0xbe3ed81b88027 0x4e009801d0081) (w 0x2b4082810b00e9 0x2c0108013000e 0x1440738008800f 0x54400740318042)) (q (w 0x1c01680f30026 0x2c0238021003a 0x23cc06380e8800f 0x752007c01b07da) (w 0x60c06882e10452 0xca009c0470122 0x3cc0178603001e 0xaa4084816b0026))) (q (q (w 0xfc059810509ae 0x1c01080050006 0x822002c00b008e 0x14084802d0fb6) (w 0x42c013800b0216 0x1e26c80058016 0x57c012882102e5 0x2842d18091019a)) (q (w 0x3e00580470042 0x112c1be898507c9 0x2f40b481950fee 0x5c0848009020a) (w 0x4e4f68021014a 0x134c22a80770cd9 0x28d40af87f5035e 0x2842d1810902f2)))) (q (q (q (w 0x2c08580470042 0x1c26e800f0026 0x3e027800b000a 0x3c02c80350145) (w 0x11c4b1400f800a 0x28d41f982c88027 0x1c01680310212 0x13c005800f0db6)) (q (w 0x8400380130126 0x3c002800b008e 0x19f41f98610800b 0xc642a285fd0dd2) (w 0x30c02c8065146a 0x3c01686db000a 0x27ec03c40058016 0x153c01480ef096a))) (q (q (w 0xc1c0a3816d04e6 0x1e18581e30956 0xe9c11b87570029 0x3e0f1805a8017) (w 0x4e18c80150e31 0x5ba00ac0050019 0x61c26b8ad9110e 0x14046812b0042)) (q (w 0x1644438174802f 0x37c4f4401b800a 0x1640ad807308fa 0x108401d8188803b) (w 0xb540a5844500b2 0x135425d891b102a 0x11a418580070972 0x1bf412a800a800f))))))) (q (q (q (q (q (w 0x8434f80710fea 0x135c36786db0d7e 0x1e0028015000e 0x15a005c2890dc9) (w 0x1c01086bf09ae 0x108c0b185cc800f 0x246c14e884d14ee 0x9cc0898307140a)) (q (w 0x78c01b800f049a 0x1c00a80050d7e 0x1a7c00986fc800f 0x8435f80070d9e) (w 0x2c02c857e800f 0x1b74367869f00e2 0x8400380150db6 0x1c404e40078d7e))) (q (q (w 0x3e20980ea8017 0x4e00281450262 0x4540ee802b00f5 0x112c16882e506ca) (w 0x2064072846b0026 0x4e410380f9021a 0x8c401c829d01ae 0xc0538197008a)) (q (w 0x16400d818902fa 0x1c04686bf0042 0x28042aa4003800a 0x5b41138157096a) (w 0x3ec097827b023a 0x221c04580bb048e 0x5c26b80150092 0x234010812b030e)))) (q (q (q (w 0x4e0018005000e 0x91c0338b570021 0x61405a81030176 0x14003808d0042) (w 0x2340bd8013015e 0x460018005000e 0x9342c880a90b99 0x2340ba824700ca)) (q (w 0xc0088015000a 0x3a008c6bf000e 0xa74095846b090a 0x440588177110e) (w 0x23435f80150092 0xe0018005000e 0x2c36d400789b2 0x3e26e80028017))) (q (q (w 0x16405289eb0011 0x4400680188023 0x78c2ae80f5003e 0x36002846b0042) (w 0x1fd4579806f04c1 0x4ec02e8065020e 0xc642e3800506de 0x1c00186bf001a)) (q (w 0x4ec34f800f0042 0x1e001800506de 0xd7401080150015 0xdbc09d800f000e) (w 0xfaa001c0050006 0x2418280fd04de 0x7ac17580cd01e2 0x59c09684cb0966))))) (q (q (q (w 0x2441d980010aa6 0x6002801d0006 0x426c810b005d 0xc0028109003a) (w 0x136401180028003 0x137401140018002 0x199c003c003002a 0x8e2004c0010042)) (q (w 0x27ac0f2809f02ba 0x164052810f0206 0x400380d30ae2 0x2fc00280090042) (w 0x60018015005a 0x1b6c35183f309a1 0x43398015005a 0x180470212))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h48 h55 h56 h59 h61 h76 h79 h80 h95 h97 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2545692 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1280,Z2257,Z3760⟩,⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),(R u119 Z2627 119),Z3956⟩,⟨(R u80 (R u79 Z755 79) 80),Z1779,(R (R Z2964 u123 123) u125 125),Z4167⟩,⟨(R Z1072 u81 81),(R Z2006 u111 111),Z3434,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3809⟩,⟨(R u12 Z515 12),Z1502,Z2706,Z4048⟩,⟨Z934,(R u98 Z1826 98),(R Z3015 u114 114),Z934⟩,⟨(R u82 Z1120 82),Z2096,Z3542,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1381,Z2375,Z3858⟩,⟨(R (R u12 Z591 12) u16 16),Z1533,(R Z2751 u125 125),Z4076⟩,⟨(R u18 Z972 18),Z1887,(R Z3198 u61 61),(R u18 Z972 18)⟩,⟨Z1184,(R u98 Z2148 98),Z3595,Z1184⟩⟩,⟨⟨(R u79 Z331 79),Z1412,(R u48 (R Z2460 u16 16) 48),Z3901⟩,⟨(R u79 Z660 79),(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2852 119) 127),Z4127⟩,⟨Z1025,(R u98 Z1936 98),(R u63 (R u48 Z3270 48) 63),Z1025⟩,⟨(R Z1232 u120 120),Z2211,Z3683,(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1286 u81 81),Z2294,Z3786⟩,⟨(R u65 Z437 65),Z1478,(R Z2644 u123 123),Z4023⟩,⟨(R u80 (R u79 Z806 79) 80),Z1790,Z2972,(R u80 (R u79 Z806 79) 80)⟩,⟨(R u18 Z1077 18),(R u48 Z2020 48),Z3489,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R u82 Z1331 82),(R u48 Z2332 48),Z3830⟩,⟨(R u12 Z522 12),Z1508,(R (R Z2722 u55 55) u61 61),Z4054⟩,⟨(R Z941 u17 17),(R u98 Z1837 98),(R Z3094 u59 59),(R Z941 u17 17)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2109,Z3561,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z289,(R (R Z1392 u95 95) u123 123),(R Z2379 u112 112),Z3868⟩,⟨Z628,Z1539,(R (R Z2779 u50 50) u56 56),Z4104⟩,⟨(R u82 Z997 82),Z1898,Z3222,(R u82 Z997 82)⟩,⟨Z1190,(R u98 Z2158 98),Z3616,Z1190⟩⟩,⟨⟨(R u79 Z335 79),Z1425,Z2525,Z3908⟩,⟨Z671,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4132⟩,⟨Z1038,(R u98 Z1948 98),Z3318,Z1038⟩,⟨Z1242,(R (R Z2221 u111 111) u123 123),Z3697,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),(R Z2302 u61 61),Z3793⟩,⟨(R u65 Z449 65),(R Z1494 u95 95),(R (R Z2670 u50 50) u56 56),(R (R Z4030 u56 56) u120 120)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),Z2992,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1089 18),Z2064,Z3496,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1343,(R u48 Z2342 48),Z3839⟩,⟨(R u79 Z555 79),Z1514,(R u119 Z2729 119),Z4063⟩,⟨Z952,Z1854,Z3117,Z952⟩,⟨Z1156,(R Z2115 u97 97),Z3575,Z1156⟩⟩,⟨⟨Z306,(R u12 Z1397 12),(R u63 (R u48 Z2390 48) 63),Z3880⟩,⟨(R u79 Z648 79),Z1552,(R (R Z2800 u114 114) u120 120),Z4111⟩,⟨(R u82 Z1007 82),Z1905,(R (R Z3226 u125 125) u128 128),(R u82 Z1007 82)⟩,⟨Z1210,Z2174,Z3620,Z1210⟩⟩,⟨⟨(R u79 Z344 79),Z1438,Z2594,Z3917⟩,⟨(R Z695 u16 16),Z1752,Z2946,Z4157⟩,⟨Z1051,Z1959,Z3333,Z1051⟩,⟨(R Z1260 u17 17),(R u48 Z2229 48),Z3721,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1306 18),Z2320,Z3801⟩,⟨(R u12 Z471 12),(R Z1498 u125 125),Z2693,Z4039⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),Z2998,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1108 82),Z2080,Z3536,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1367 u31 31) u59 59),Z2361,Z3847⟩,⟨(R Z562 u76 76),Z1527,(R u119 Z2738 119),Z4069⟩,⟨(R Z964 u81 81),Z1868,(R Z3121 u123 123),(R Z964 u81 81)⟩,⟨(R u119 Z1168 119),(R u34 Z2131 34),Z3589,(R u119 Z1168 119)⟩⟩,⟨⟨Z319,(R u12 Z1402 12),(R u48 Z2456 48),Z3884⟩,⟨(R u79 Z656 79),(R (R Z1631 u16 16) u31 31),(R u127 (R u119 Z2846 119) 127),Z4119⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1011 82)⟩,⟨Z1222,(R Z2196 u59 59),Z3641,Z1222⟩⟩,⟨⟨(R Z377 u16 16),(R Z1445 u76 76),(R (R Z2620 u55 55) u59 59),Z3949⟩,⟨(R u80 Z713 80),Z1765,(R (R Z2959 u123 123) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨Z1064,(R Z1983 u55 55),Z3341,Z1064⟩,⟨Z1268,(R u48 Z2240 48),Z3739,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u81 81),(R (R Z2271 u76 76) u112 112),Z3762⟩,⟨(R u1 Z421 1),(R (R Z1470 u31 31) u61 61),(R u119 Z2632 119),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u79 Z761 79),Z1780,Z2965,(R u79 Z761 79)⟩,⟨(R Z1074 u81 81),Z2011,Z3437,(R Z1074 u81 81)⟩⟩,⟨⟨Z139,(R u82 Z1323 82),Z2329,Z3816⟩,⟨(R u12 Z516 12),Z1503,Z2710,Z4049⟩,⟨Z935,(R u98 Z1827 98),(R Z3016 u114 114),Z935⟩,⟨(R u82 Z1121 82),Z2102,Z3543,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1388 u95 95),(R Z2376 u112 112),Z3860⟩,⟨Z618,Z1534,Z2753,Z4077⟩,⟨(R u18 Z981 18),Z1892,(R Z3200 u61 61),(R u18 Z981 18)⟩,⟨Z1185,(R u98 Z2151 98),Z3596,Z1185⟩⟩,⟨⟨Z332,(R u12 Z1413 12),(R u48 (R Z2461 u16 16) 48),Z3902⟩,⟨Z663,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u119 Z2855 119) u120 120),Z4128⟩,⟨Z1027,(R u98 Z1937 98),(R u63 Z3271 63),Z1027⟩,⟨(R Z1233 u120 120),(R (R Z2217 u111 111) u123 123),Z3684,(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1290 18),(R Z2297 u61 61),Z3787⟩,⟨(R u65 Z443 65),Z1479,Z2647,Z4024⟩,⟨(R u80 (R u79 Z811 79) 80),Z1791,Z2975,(R u80 (R u79 Z811 79) 80)⟩,⟨(R u18 Z1081 18),Z2041,Z3491,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1332 82),(R u48 Z2333 48),Z3833⟩,⟨(R u79 Z550 79),Z1510,(R (R Z2724 u55 55) u61 61),Z4055⟩,⟨Z948,(R u98 Z1839 98),(R Z3096 u59 59),Z948⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),Z3566,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2381 u112 112),Z3873⟩,⟨(R u79 Z645 79),Z1541,Z2787,Z4108⟩,⟨(R u82 Z998 82),(R Z1900 u97 97),Z3223,(R u82 Z998 82)⟩,⟨Z1196,(R u98 Z2160 98),Z3617,Z1196⟩⟩,⟨⟨(R u79 Z340 79),Z1427,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3912⟩,⟨Z679,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2934 u59 59) u61 61),Z4153⟩,⟨Z1039,(R u98 Z1949 98),Z3325,Z1039⟩,⟨Z1247,(R (R Z2222 u111 111) u123 123),Z3716,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1302 18),Z2307,Z3794⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),(R (R Z2673 u50 50) u56 56),Z4031⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z2994,(R u82 Z906 82)⟩,⟨(R u18 Z1094 18),Z2067,Z3498,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2343 48),Z3840⟩,⟨(R u79 Z556 79),Z1515,(R u119 Z2730 119),Z4064⟩,⟨Z960,Z1855,(R (R Z3118 u123 123) u128 128),Z960⟩,⟨(R u119 Z1159 119),(R Z2116 u97 97),Z3577,(R u119 Z1159 119)⟩⟩,⟨⟨Z307,Z1399,(R u63 Z2394 63),Z3881⟩,⟨Z650,Z1606,(R (R Z2802 u114 114) u120 120),Z4112⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),(R (R Z3227 u125 125) u128 128),(R u82 Z1008 82)⟩,⟨Z1211,(R Z2191 u59 59),Z3632,Z1211⟩⟩,⟨⟨(R u79 Z346 79),(R Z1441 u76 76),(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨(R u80 Z701 80),Z1754,Z2947,(R (R Z4158 u56 56) u120 120)⟩,⟨Z1057,Z1965,Z3335,Z1057⟩,⟨Z1262,(R u48 (R u12 Z2230 12) 48),Z3722,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1308 18),(R (R Z2323 u111 111) u125 125),Z3803⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),(R (R Z2694 u114 114) u120 120),Z4040⟩,⟨Z917,(R u34 Z1810 34),Z3003,Z917⟩,⟨(R u82 Z1109 82),Z2083,Z3538,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1369,Z2363,Z3848⟩,⟨(R u12 Z568 12),Z1528,(R u119 Z2739 119),Z4073⟩,⟨(R Z966 u81 81),Z1880,(R (R Z3122 u123 123) u128 128),(R Z966 u81 81)⟩,⟨(R u119 Z1171 119),(R u34 Z2132 34),Z3591,(R u119 Z1171 119)⟩⟩,⟨⟨(R Z322 u15 15),(R u12 Z1404 12),(R u48 (R Z2457 u16 16) 48),Z3885⟩,⟨(R u79 Z657 79),(R u80 Z1644 80),(R u127 (R u119 Z2847 119) 127),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R u63 Z3265 63),(R u82 Z1012 82)⟩,⟨Z1225,Z2198,Z3644,Z1225⟩⟩,⟨⟨Z402,(R Z1446 u76 76),(R u119 Z2621 119),Z3950⟩,⟨Z716,Z1766,(R (R Z2960 u123 123) u125 125),(R (R Z4163 u56 56) u120 120)⟩,⟨Z1069,(R Z1984 u55 55),Z3382,Z1069⟩,⟨Z1273,(R u48 (R u12 Z2241 12) 48),Z3756,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1283 u81 81),(R (R Z2275 u76 76) u112 112),Z3763⟩,⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),(R u119 Z2633 119),Z3959⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1781,Z2966,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1075 u81 81),(R u48 Z2013 48),Z3456,(R Z1075 u81 81)⟩⟩,⟨⟨(R u12 Z159 12),(R u82 Z1325 82),(R u48 Z2330 48),Z3817⟩,⟨(R u12 Z520 12),Z1504,Z2719,Z4050⟩,⟨Z937,(R u98 Z1828 98),(R Z3017 u114 114),Z937⟩,⟨Z1126,Z2103,Z3546,Z1126⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3861⟩,⟨Z624,Z1535,Z2761,Z4078⟩,⟨(R u18 Z983 18),Z1893,(R Z3201 u61 61),(R u18 Z983 18)⟩,⟨Z1187,(R u98 Z2154 98),Z3613,Z1187⟩⟩,⟨⟨Z333,Z1421,Z2488,Z3903⟩,⟨Z664,(R u98 Z1735 98),Z2912,(R (R Z4129 u56 56) u120 120)⟩,⟨Z1032,(R u98 Z1942 98),(R u63 (R u48 Z3274 48) 63),Z1032⟩,⟨Z1235,(R Z2218 u111 111),Z3686,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1293 18),(R Z2299 u61 61),Z3789⟩,⟨(R u65 Z446 65),Z1481,Z2655,Z4028⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z1792,(R Z2989 u50 50),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨(R u18 Z1087 18),Z2044,Z3493,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1337,Z2339,Z3835⟩,⟨(R u79 Z551 79),Z1512,(R (R Z2726 u55 55) u61 61),Z4060⟩,⟨Z949,(R u98 Z1840 98),Z3111,Z949⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z3572,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1394,(R u63 (R u48 Z2385 48) 63),Z3874⟩,⟨(R u79 Z646 79),Z1542,Z2788,Z4109⟩,⟨(R u82 Z999 82),(R Z1901 u97 97),(R (R Z3224 u125 125) u128 128),(R u82 Z999 82)⟩,⟨Z1199,(R u98 Z2161 98),Z3618,Z1199⟩⟩,⟨⟨(R u79 Z341 79),Z1429,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3914 u56 56) u120 120)⟩,⟨Z681,Z1746,(R (R Z2935 u59 59) u61 61),(R (R Z4154 u56 56) u120 120)⟩,⟨Z1043,(R u98 Z1950 98),Z3327,Z1043⟩,⟨Z1248,Z2223,Z3718,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1303 18),Z2309,Z3799⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),Z2681,Z4035⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),Z2995,(R u82 Z907 82)⟩,⟨(R u82 Z1103 82),Z2070,Z3506,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),(R u48 Z2344 48),Z3841⟩,⟨(R u79 Z557 79),Z1516,Z2733,Z4067⟩,⟨Z961,Z1866,(R (R Z3119 u123 123) u128 128),Z961⟩,⟨(R u119 Z1162 119),(R u34 Z2125 34),Z3578,(R u119 Z1162 119)⟩⟩,⟨⟨Z310,(R u12 Z1400 12),(R u63 Z2396 63),Z3882⟩,⟨Z652,(R (R Z1629 u16 16) u31 31),(R (R Z2805 u114 114) u120 120),Z4113⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),(R Z3229 u128 128),(R u82 Z1009 82)⟩,⟨Z1213,(R Z2193 u59 59),Z3633,Z1213⟩⟩,⟨⟨Z349,(R Z1443 u76 76),(R (R Z2616 u55 55) u59 59),Z3945⟩,⟨Z707,Z1763,Z2948,Z4160⟩,⟨Z1058,(R Z1979 u55 55),Z3337,Z1058⟩,⟨Z1265,(R u12 Z2233 12),Z3733,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1311,(R (R Z2325 u111 111) u125 125),Z3806⟩,⟨(R (R Z511 u66 66) u76 76),Z1500,(R (R Z2696 u114 114) u120 120),Z4044⟩,⟨Z922,(R u34 Z1811 34),Z3004,Z922⟩,⟨(R u82 Z1113 82),(R Z2089 u33 33),Z3539,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1370,Z2365,Z3849⟩,⟨(R u12 Z575 12),Z1530,(R u119 Z2742 119),Z4074⟩,⟨Z970,Z1882,(R Z3123 u128 128),Z970⟩,⟨(R Z1176 u95 95),(R u34 Z2134 34),Z3593,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z328 79),(R u12 Z1406 12),(R u48 (R Z2458 u16 16) 48),Z3886⟩,⟨(R u79 Z658 79),(R u80 Z1646 80),(R u127 (R u119 Z2849 119) 127),Z4122⟩,⟨Z1021,(R u34 Z1918 34),(R u63 (R u48 Z3267 48) 63),Z1021⟩,⟨(R Z1230 u120 120),Z2200,Z3680,(R Z1230 u120 120)⟩⟩,⟨⟨Z406,Z1447,Z2623,Z3951⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1770 u33 33),(R (R Z2961 u123 123) u125 125),(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z1070 u81 81),Z1997,Z3397,(R Z1070 u81 81)⟩,⟨Z1274,(R u48 (R u12 Z2242 12) 48),Z3758,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1285 u81 81),Z2276,Z3764⟩,⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),(R u119 Z2639 119),Z3960⟩,⟨(R u80 (R u79 Z805 79) 80),Z1789,Z2969,(R u80 (R u79 Z805 79) 80)⟩,⟨Z1076,(R u48 Z2016 48),Z3488,Z1076⟩⟩,⟨⟨Z173,(R u82 Z1329 82),(R u48 Z2331 48),Z3823⟩,⟨(R u12 Z521 12),Z1506,(R (R Z2721 u55 55) u61 61),Z4053⟩,⟨(R Z940 u17 17),(R u98 Z1836 98),Z3071,(R Z940 u17 17)⟩,⟨Z1129,Z2106,Z3553,Z1129⟩⟩,⟨⟨Z244,(R (R Z1390 u95 95) u123 123),(R Z2378 u112 112),Z3866⟩,⟨Z626,Z1536,Z2762,Z4103⟩,⟨(R u18 Z985 18),Z1894,Z3221,(R u18 Z985 18)⟩,⟨Z1188,(R u98 Z2157 98),Z3614,Z1188⟩⟩,⟨⟨(R u79 Z334 79),Z1424,Z2499,Z3907⟩,⟨Z669,(R u98 Z1736 98),Z2932,Z4131⟩,⟨Z1037,(R u98 Z1943 98),Z3317,Z1037⟩,⟨Z1236,(R (R Z2219 u111 111) u123 123),Z3688,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R Z2300 u61 61),Z3792⟩,⟨(R u65 Z447 65),Z1490,Z2656,Z4029⟩,⟨(R u18 Z890 18),(R Z1793 u97 97),(R Z2991 u50 50),(R u18 Z890 18)⟩,⟨(R u18 Z1088 18),(R (R Z2063 u112 112) u120 120),Z3495,(R u18 Z1088 18)⟩⟩,⟨⟨Z194,Z1341,(R u48 Z2341 48),Z3837⟩,⟨Z554,Z1513,(R u119 Z2727 119),(R (R Z4061 u56 56) u120 120)⟩,⟨Z951,Z1852,Z3113,Z951⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3574,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z303,Z1395,(R u63 (R u48 Z2388 48) 63),Z3875⟩,⟨(R u79 Z647 79),Z1551,Z2799,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u82 Z1000 82),(R Z1903 u97 97),(R (R Z3225 u125 125) u128 128),(R u82 Z1000 82)⟩,⟨(R Z1205 u56 56),Z2170,Z3619,(R Z1205 u56 56)⟩⟩,⟨⟨(R u79 Z343 79),Z1433,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3916⟩,⟨(R Z694 u16 16),Z1751,(R (R Z2938 u59 59) u61 61),Z4156⟩,⟨(R Z1046 u17 17),Z1958,Z3328,(R Z1046 u17 17)⟩,⟨(R Z1259 u17 17),(R u48 Z2228 48),Z3719,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1305 18),Z2311,Z3800⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),Z2682,Z4038⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2997,(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),Z2076,Z3521,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1366 u31 31) u59 59),(R u48 Z2345 48),Z3842⟩,⟨Z558,Z1519,Z2736,Z4068⟩,⟨Z963,Z1867,(R (R Z3120 u123 123) u128 128),Z963⟩,⟨Z1167,(R u34 Z2128 34),Z3579,Z1167⟩⟩,⟨⟨Z316,Z1401,(R u48 Z2446 48),Z3883⟩,⟨Z654,(R (R Z1630 u16 16) u31 31),(R u127 (R u119 Z2843 119) 127),Z4118⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),(R u63 Z3235 63),(R u82 Z1010 82)⟩,⟨Z1214,(R Z2195 u59 59),Z3639,Z1214⟩⟩,⟨⟨Z363,(R Z1444 u76 76),(R (R Z2619 u55 55) u59 59),Z3946⟩,⟨(R u80 Z709 80),Z1764,Z2958,Z4161⟩,⟨Z1063,(R Z1982 u55 55),Z3339,Z1063⟩,⟨Z1267,(R u48 (R u12 Z2236 12) 48),Z3735,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3808⟩,⟨Z512,Z1501,(R (R Z2699 u114 114) u120 120),(R (R Z4046 u56 56) u120 120)⟩,⟨Z926,(R u34 Z1813 34),(R Z3013 u114 114),Z926⟩,⟨(R u82 Z1115 82),Z2093,Z3540,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1375,Z2374,Z3854⟩,⟨(R (R u12 Z588 12) u16 16),Z1532,Z2745,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u18 Z971 18),Z1886,Z3177,(R u18 Z971 18)⟩,⟨Z1182,(R u98 Z2145 98),Z3594,Z1182⟩⟩,⟨⟨Z330,(R u12 Z1411 12),(R u48 (R Z2459 u16 16) 48),Z3896⟩,⟨(R u79 Z659 79),(R u80 Z1649 80),(R u127 (R u119 Z2850 119) 127),Z4123⟩,⟨Z1023,(R u34 Z1922 34),(R u63 Z3268 63),Z1023⟩,⟨(R Z1231 u120 120),Z2205,Z3682,(R Z1231 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z1452,(R u119 Z2626 119),Z3955⟩,⟨(R u80 (R u79 Z752 79) 80),Z1777,(R Z2962 u123 123),Z4165⟩,⟨(R Z1071 u81 81),(R u119 Z2003 119),Z3432,(R Z1071 u81 81)⟩,⟨Z1277,Z2252,Z3759,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
