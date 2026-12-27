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
private def s2545692 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 15906480331) (lf 68727597867061)) (node (node (lf 9731956875) (lf 12885450816) (lf 9731956875) (lf 9731956875)) (lf 7852171315) (lf 14295916693) (lf 3490065)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 1135028616763703500) (lf 3162451)) (node (lf 88859811084653856798556166) (lf 1745097) (lf 58830516477995) (lf 3391869))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 13893198023) (lf 8121131113)) (node (node (lf 10035389090457605750796) (lf 16241279043) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1396146674501828646) (lf 991319) (lf 3359023)) (node (lf 120409073868947) (lf 33539064504349) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 3825606697) (lf 118210990497927) (lf 7315742797) (lf 102264245534736))) (node (node (node (lf 92368641532038) (lf 11677769774) (lf 92368641532038) (lf 92368641532038)) (lf 106114751783081) (lf 5436416017) (lf 1711436585663037500)) (node (node (lf 14161191059) (lf 128657222615126) (lf 14161191059) (lf 14161191059)) (lf 66524279136309) (lf 12765570287955625000986) (lf 3277113)) (node (lf 1286289) (lf 139101174472891) (lf 57731273482279) (lf 3359083)) (node (lf 58827831877675) (lf 13490512009) (lf 1695919) (lf 12214255640))) (node (node (node (lf 11476885643) (lf 128655075131446) (lf 11476885643) (lf 11476885643)) (lf 92487031301390908245950482) (lf 120410819158163) (lf 3260675)) (node (node (lf 47832446984199) (lf 16242221170) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719529) (lf 6241869853) (lf 3547567)) (node (lf 1482915) (lf 35738222010417) (lf 8121032807) (lf 3359091)) (node (lf 8633913990596238000266) (lf 129207314800843) (lf 1666395641519685682) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 14832738445) (lf 139104933028083)) (node (node (lf 96216999387271) (lf 12885729344) (lf 96216999387271) (lf 96216999387271)) (lf 93091568025198314593337364) (lf 5839151127) (lf 3277083)) (node (lf 10537361547) (lf 102816351084699) (lf 1135028616360984732) (lf 3490135)) (node (lf 100616656707719) (lf 125358554317000) (lf 1630361895557480490) (lf 3383707))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 3288719401) (lf 936862535504150670) (lf 136905641238713)) (node (node (lf 11879456911) (lf 119860592590926) (lf 11879456911) (lf 11879456911)) (lf 101717107957927) (lf 991317) (lf 3506479)) (node (lf 51129237069837) (lf 68723570860061) (lf 1089997568963535010) (lf 3260771)) (node (lf 11879653543) (lf 1035941177416278150) (lf 8389500973) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 133052584837166) (lf 1138699) (lf 1138699)) (lf 864788446912544936) (lf 114912656949392) (lf 139104127525053)) (node (node (lf 12013756563) (lf 14630559834) (lf 12013756563) (lf 12013756563)) (lf 31339772715033) (lf 121510733439131) (lf 3440955)) (node (lf 12886179984) (lf 139100906021037) (lf 1612345848116297766) (lf 3506539)) (node (lf 58827831861259) (lf 1663051) (lf 7315529777) (lf 13825064984))) (node (node (node (lf 1155085) (lf 105565599039546) (lf 1155085) (lf 1155085)) (lf 133602945179827) (lf 133605361344659) (lf 3350935)) (node (node (lf 118209782145171) (lf 16913309820) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184553) (lf 8389369933) (lf 3260741)) (node (lf 1482925) (lf 175926222979120) (lf 108807751456828358694338600) (lf 3539315)) (node (lf 4094009387) (lf 981897982156300426) (lf 133605898215603) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (lf 1360113478899384334) (lf 44535523139599) (lf 139104664576181)) (node (node (lf 11745222795) (lf 133053792796736) (lf 11745222795) (lf 11745222795)) (lf 12685090997) (lf 14430126278) (lf 3260709)) (node (lf 120407060603027) (lf 103366643761306) (lf 6376087639) (lf 3473755)) (node (lf 127005875298439) (lf 56630687948871) (lf 130307900137643) (lf 3506559))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 4362477613) (lf 5436465225) (lf 136905574121656)) (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 828762948696850582) (lf 991257) (lf 3277107)) (node (lf 12684861581) (lf 68723839311917) (lf 893029) (lf 3408231)) (node (lf 15637815465) (lf 7047028807) (lf 1135037413930598604) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 105565330604086) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 63228026216531) (lf 139104060407996)) (node (node (lf 29139004497941) (lf 133055537627226) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023605) (lf 120960977617050) (lf 3277117)) (node (lf 811043) (lf 139101174472877) (lf 128108608643271) (lf 3285391)) (node (lf 102815948431499) (lf 58829174300683) (lf 202317387923504) (lf 1875992))) (node (node (node (lf 918828892453732493) (lf 119859250413626) (lf 918828892453732493) (lf 918828892453732493)) (lf 133603213631667) (lf 1089990970954113170) (lf 3514795)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 1116998273120780456) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 30239724216359) (lf 106115490054320) (lf 136904835670185) (lf 3252619)) (node (lf 7315365933) (lf 5436448843) (lf 133605831098546) (lf 15369207836)))) (node (node (node (node (lf 2617368583) (lf 14631067738) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 12322848423588720590862) (lf 9150688575524852891828)) (node (node (lf 13892706439) (lf 14362001475) (lf 13892706439) (lf 13892706439)) (lf 9002857885867424759956) (lf 118211594469526) (lf 3309863)) (node (lf 14698111123) (lf 35738222026805) (lf 193520355475536) (lf 3375457)) (node (lf 8486322024707295297670) (lf 98531217821732469624815622) (lf 129207851638955) (lf 9663963152))) (node (node (node (lf 22541666230281) (lf 11677491246) (lf 22541666230281) (lf 22541666230281)) (lf 4362477585) (lf 5436465169) (lf 68727329366109)) (node (node (lf 5570453523) (lf 119861129461846) (lf 5570453523) (lf 5570453523)) (lf 100617260679318) (lf 51133398278171) (lf 3424567)) (node (lf 1269903) (lf 95509714830349899516968988) (lf 1941733) (lf 3539303)) (node (lf 8560118009301034123400) (lf 598025) (lf 1925327) (lf 10469212184))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 32439284424723) (lf 102158438002440724053245970) (lf 3162371)) (node (node (lf 30238247673875) (lf 15436914790) (lf 30238247673875) (lf 30238247673875)) (lf 94300641405253634983526424) (lf 1810525) (lf 3440961)) (node (lf 1859747) (lf 7084401006900703232156) (lf 15504007335) (lf 3457393)) (node (lf 129205167022219) (lf 120410416455883) (lf 64329148424243) (lf 16643981336))) (node (node (node (lf 43431850270727) (lf 128655343566906) (lf 43431850270727) (lf 43431850270727)) (lf 8929043885775664726162) (lf 958549) (lf 3211535)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 121510733389981) (lf 3359055)) (node (lf 56628540203047) (lf 811075) (lf 1925227) (lf 3449251)) (node (lf 11611234445) (lf 7315529805) (lf 66528306159669) (lf 136349911810076))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 14832771277) (lf 112434528969722038816768052)) (node (node (lf 96216999387275) (lf 113262583201856) (lf 96216999387275) (lf 96216999387275)) (lf 4094107701) (lf 16443482325) (lf 3522835)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 995415378645057692) (lf 3277139)) (node (lf 88859811120682653817520134) (lf 1745101) (lf 1630362445917470794) (lf 3416479))) (node (node (node (lf 10134560903) (lf 15704342563) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 113813078204559) (lf 8121131065)) (node (node (lf 10035389090457605750792) (lf 16643981379) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1396146674501828630) (lf 712729) (lf 3408175)) (node (lf 120409073868939) (lf 68723570860085) (lf 106994141370980030466244642) (lf 3514795)) (node (lf 7046832169) (lf 127008023109831) (lf 7315742765) (lf 105562780467216))) (node (node (node (lf 109960827576454) (lf 15369355310) (lf 109960827576454) (lf 109960827576454)) (lf 97318524493969) (lf 663569) (lf 1711436585662906428)) (node (node (lf 10403111059) (lf 133055269191766) (lf 10403111059) (lf 10403111059)) (lf 35737953558569) (lf 12765570287955624935450) (lf 3326265)) (node (lf 1581213) (lf 103916399665309) (lf 57731273252903) (lf 3391851)) (node (lf 32438747488267) (lf 15638077641) (lf 128658297176238) (lf 12482723864))) (node (node (node (lf 13624369291) (lf 133053121708086) (lf 13624369291) (lf 13624369291)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 3285391)) (node (node (lf 10256777027746147745798) (lf 16643981413) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136902151184567) (lf 68725718605853) (lf 3178821)) (node (lf 1417385) (lf 1441187618913452080) (lf 7047274569) (lf 3391859)) (node (lf 8633913991695749628042) (lf 120410416439435) (lf 1666395090623021106) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (lf 25841409253391) (lf 15906480269) (lf 136905641320661)) (node (node (lf 113809185431687) (lf 15369502784) (lf 113809185431687) (lf 113809185431687)) (lf 12416622771) (lf 5839052823) (lf 3178789)) (node (lf 12550643867) (lf 846779546229620890) (lf 778331) (lf 3211609)) (node (lf 127005875314855) (lf 1630279) (lf 15906726115) (lf 3408255))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 1712209) (lf 16712106216)) (node (node (lf 7674638247921714299016) (lf 13825253454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957911) (lf 696345) (lf 3522863)) (node (lf 51131384569883) (lf 35738221977629) (lf 1089999767986790562) (lf 3309923)) (node (lf 12416524455) (lf 1035945575462789254) (lf 110016824868412175078228012) (lf 119856431841296))) (node (node (node (lf 2885787659) (lf 136351119769646) (lf 2885787659) (lf 2885787659)) (lf 797232803100295312) (lf 1728595) (lf 139104597410012)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 66524279136297) (lf 121510733373595) (lf 3473723)) (node (lf 319523) (lf 139100906021021) (lf 1612345848116068390) (lf 3539307)) (node (lf 90068884478223274941366282) (lf 58829174317131) (lf 7047094321) (lf 14362001432))) (node (node (node (lf 24740957921293) (lf 12482797626) (lf 24740957921293) (lf 24740957921293)) (lf 102816485367955) (lf 981902380739747986) (lf 3416479)) (node (node (lf 12282159239) (lf 128658296356966) (lf 12282159239) (lf 12282159239)) (lf 864792845495992488) (lf 6241755165) (lf 3293509)) (node (lf 1876149) (lf 12953559225) (lf 136904835915977) (lf 3277173)) (node (lf 7315234859) (lf 1053955576194228362) (lf 134156727894226) (lf 117658213859356)))) (node (node (node (node (lf 1543577607) (lf 14362001443) (lf 1543577607) (lf 1543577607)) (lf 1360112928808026126) (lf 43435743043599) (lf 139104933028053)) (node (node (lf 13892706443) (lf 136352327729216) (lf 13892706443) (lf 13892706443)) (lf 16443187381) (lf 118211594469526) (lf 3309861)) (node (lf 102814874558603) (lf 846779546229620890) (lf 6376087631) (lf 3490139)) (node (lf 6715398561535624495238) (lf 56630151012359) (lf 15772442827) (lf 3539327))) (node (node (node (lf 13356032135) (lf 100067235512366) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 5436465225) (lf 16712007864)) (node (node (lf 5570224147) (lf 133054732320846) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 12691900401952093700120) (lf 3391797)) (node (lf 14832607389) (lf 68723839311901) (lf 958565) (lf 3424615)) (node (lf 12416524425) (lf 663625) (lf 1067481769849749676) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 63227757748243) (lf 1139544861982818492)) (node (node (lf 116558702747794) (lf 136354072559706) (lf 116558702747794) (lf 116558702747794)) (lf 35737953443865) (lf 120960977551514) (lf 3350935)) (node (lf 1368227) (lf 139101174472861) (lf 15638257863) (lf 3375473)) (node (lf 129205167038635) (lf 58829979607051) (lf 202317119488048) (lf 15435874328))) (node (node (node (lf 1171471) (lf 12483076154) (lf 1171471) (lf 1171471)) (lf 133602945163411) (lf 696403) (lf 3547567)) (node (node (lf 963870385950048390) (lf 133056611369066) (lf 963870385950048390) (lf 963870385950048390)) (lf 1116998273120764072) (lf 139103053766869) (lf 3342663)) (node (lf 56628003282983) (lf 581699) (lf 1117020816129425608) (lf 3375481)) (node (lf 7315234829) (lf 6241755211) (lf 2007157) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 1335397) (lf 4764852231) (lf 4764852231)) (lf 96218744414351) (lf 12322848423038629232654) (lf 9298262528114529304756)) (node (node (lf 13892968591) (lf 14630469699) (lf 13892968591) (lf 13892968591)) (lf 1499191) (lf 712789) (lf 3326247)) (node (lf 12550627467) (lf 35738222026797) (lf 1859683) (lf 3408225)) (node (lf 1384489) (lf 118211393167559) (lf 1062978719843958954) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 113261375242286) (lf 40133852274697) (lf 40133852274697)) (lf 91880723694654925561987088) (lf 663629) (lf 68727329366077)) (node (node (lf 82814444134824463330082835) (lf 14362124374) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1515577) (lf 51133398212635) (lf 3473719)) (node (lf 1237135) (lf 106115557187765) (lf 2007269) (lf 3211625)) (node (lf 1400875) (lf 7047028745) (lf 1925295) (lf 286744))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 63225878470707) (lf 120410953392339) (lf 3187075)) (node (node (lf 30238247673863) (lf 15704342629) (lf 30238247673863) (lf 30238247673863)) (lf 94300641436780481642561560) (lf 6241869909) (lf 3473729)) (node (lf 10773348927599370633250) (lf 9298010295745849426076) (lf 15503777959) (lf 3482023)) (node (lf 6862972516324592599178) (lf 113813212455051) (lf 63228563054643) (lf 16912449560))) (node (node (node (lf 43433863553039) (lf 133053390143546) (lf 43433863553039) (lf 43433863553039)) (lf 8929061900174174208146) (lf 7852499029) (lf 3244303)) (node (node (lf 32437539397651) (lf 138554706460786) (lf 32437539397651) (lf 32437539397651)) (lf 33539064422427) (lf 139103053766813) (lf 3457359)) (node (lf 56628003266567) (lf 630857) (lf 59930565173323) (lf 3187075)) (node (lf 15906218155) (lf 7315628109) (lf 68727329415253) (lf 138548935098396))))) (node (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 15906513101) (lf 112434676543674628493180980)) (node (node (lf 113809185431691) (lf 117660629778496) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 14832803989) (lf 3277079)) (node (lf 10404368996933625331722) (lf 1414162721943142426) (lf 1135028616763703452) (lf 3293523)) (node (lf 100617059377319) (lf 1876173) (lf 1630362445917470762) (lf 3506557))) (node (node (node (lf 11208302727) (lf 15704809578) (lf 11208302727) (lf 11208302727)) (lf 3288719405) (lf 13893197967) (lf 8121032761)) (node (node (lf 10035389090457605734408) (lf 16912449603) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1396146674501730326) (lf 8120885321) (lf 3440943)) (node (lf 8043618171440365453450) (lf 33539064438813) (lf 133606435250403) (lf 3539297)) (node (lf 7046897705) (lf 118211393151111) (lf 68726792478765) (lf 9664225296))) (node (node (node (lf 109962438189190) (lf 126455514972206) (lf 109962438189190) (lf 109962438189190)) (lf 106114751783057) (lf 114912858316945) (lf 1711436585126035516)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 35737953558553) (lf 12765570287405265141786) (lf 3359035)) (node (lf 1581201) (lf 139100906021045) (lf 56631493189671) (lf 3441003)) (node (lf 58827831894059) (lf 15638012041) (lf 7315726417) (lf 12885426200))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (lf 102816619602099) (lf 120410953375891) (lf 3293443)) (node (node (lf 12282159251) (lf 16644874360) (lf 12282159251) (lf 12282159251)) (lf 136901614297257) (lf 8389369941) (lf 3195205)) (node (lf 1482921) (lf 175926223011896) (lf 7047274537) (lf 3424627)) (node (lf 1417261) (lf 129207314768011) (lf 134706483716307) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 1360113478899417126) (lf 1695823) (lf 136905641320629)) (node (node (lf 11745239183) (lf 126456722931776) (lf 11745239183) (lf 11745239183)) (lf 12685058227) (lf 12617996332616565440534) (lf 3195173)) (node (lf 14698127515) (lf 103366643826858) (lf 778327) (lf 3359067)) (node (lf 100617059360903) (lf 56630151028807) (lf 15906726059) (lf 3441023))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 4362477615) (lf 5436465229) (lf 136905574121656)) (node (node (lf 1204243) (lf 15369617486) (lf 1204243) (lf 1204243)) (lf 101717107859607) (lf 991305) (lf 3309873)) (node (lf 51131384569869) (lf 68723839311925) (lf 827491) (lf 3342691)) (node (lf 15637749927) (lf 1646665) (lf 139104127639757) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 138550143057966) (lf 1812062219) (lf 1812062219)) (lf 864788446912544912) (lf 63227757764691) (lf 139104597409980)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 66524279136281) (lf 120410684874907) (lf 3506491)) (node (lf 352291) (lf 139101174472885) (lf 1612345298024710182) (lf 3178861)) (node (lf 90068884532266470469812234) (lf 58829979639883) (lf 202317388120144) (lf 14630469656))) (node (node (node (lf 86321394720907) (lf 113262180548666) (lf 86321394720907) (lf 86321394720907)) (lf 133603213615283) (lf 1089988771796639890) (lf 3449251)) (node (node (lf 14429642887) (lf 133056342933606) (lf 14429642887) (lf 14429642887)) (lf 1116998273120780468) (lf 8389369885) (lf 3342661)) (node (lf 1026919682631073954) (lf 12953559217) (lf 136904835915945) (lf 3309941)) (node (lf 4094042157) (lf 1053962173263995018) (lf 134156727894194) (lf 119857237147676)))) (node (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 97318524510375) (lf 12322848423588720623686) (lf 139104933028021)) (node (node (lf 113811198697611) (lf 138551351017536) (lf 113811198697611) (lf 113811198697611)) (lf 16443220149) (lf 14430126230) (lf 3326245)) (node (lf 120409073885339) (lf 102816283967642) (lf 6376054863) (lf 3244381)) (node (lf 8486285992611741450374) (lf 56630687883271) (lf 15772442795) (lf 9663873040))) (node (node (node (lf 7305658333200028598407) (lf 102266258800686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362477609) (lf 663631) (lf 136905574121656)) (node (node (lf 3422773267) (lf 136353267253326) (lf 3422773267) (lf 3422773267)) (lf 101167352135830) (lf 1794139) (lf 3359031)) (node (lf 8117414155484147122316) (lf 68723570810909) (lf 1876195) (lf 3457383)) (node (lf 15637881001) (lf 7047094345) (lf 1135037413527748780) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 63228026183699) (lf 1139544861982818492)) (node (node (lf 116560313360530) (lf 138553095848026) (lf 116560313360530) (lf 116560313360530)) (lf 66524816023593) (lf 990912328639266970) (lf 3375425)) (node (lf 1400995) (lf 139100905971869) (lf 15638257831) (lf 3408241)) (node (lf 102816082649227) (lf 99739700883462732043010058) (lf 1990771) (lf 15704342552))) (node (node (node (lf 25839664226315) (lf 15369453626) (lf 25839664226315) (lf 25839664226315)) (lf 133603213598867) (lf 7852433491) (lf 3383707)) (node (node (lf 1677910025) (lf 136355146301546) (lf 1677910025) (lf 1677910025)) (lf 1531963) (lf 121510733455517) (lf 3162443)) (node (lf 56628540153895) (lf 614467) (lf 1049465172316979368) (lf 3408249)) (node (lf 11879686315) (lf 7315497035) (lf 68727597867123) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 1876131) (lf 2617434119) (lf 2617434119)) (lf 11745452199) (lf 14027448523) (lf 9298276040562678857908)) (node (node (lf 7600842263877932630150) (lf 15435874371) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 31339772796967) (lf 8120885333) (lf 3162411)) (node (lf 14698111115) (lf 35738222026781) (lf 63229100089443) (lf 3440993)) (node (lf 3288670247) (lf 113812943986823) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 9740205152083657170950) (lf 117659421818926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751783085) (lf 5436448785) (lf 68726792364093)) (node (node (lf 10403094675) (lf 15369683030) (lf 10403094675) (lf 10403094675)) (lf 35737953558581) (lf 50033349713947) (lf 3522871)) (node (lf 10403111055) (lf 106115557187757) (lf 1892455) (lf 3309929)) (node (lf 32438747504683) (lf 14027399367) (lf 1892559) (lf 1335320))) (node (node (node (lf 11476787339) (lf 15369420854) (lf 11476787339) (lf 11476787339)) (lf 63225610002451) (lf 133605092925651) (lf 3195139)) (node (node (lf 47832447000599) (lf 15705350250) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719541) (lf 6241869901) (lf 3506497)) (node (lf 1384611) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 3506545)) (node (lf 8633913991695816810658) (lf 129207314784459) (lf 1666395641519816786) (lf 10940022812))) (node (node (node (lf 43433863536651) (lf 136351925076026) (lf 43433863536651) (lf 43433863536651)) (lf 3825639475) (lf 14832804051) (lf 3326223)) (node (node (lf 32437539397643) (lf 138555109113976) (lf 32437539397643) (lf 32437539397643)) (lf 32439015923739) (lf 139103053717661) (lf 3490127)) (node (lf 56628540137479) (lf 11953940565911115726914) (lf 59930565173291) (lf 3219847)) (node (lf 12685025453) (lf 7315496973) (lf 68727329415221) (lf 11677319203))))) (node (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 15906611405) (lf 112434676557187076642734132)) (node (node (lf 9731956871) (lf 119859653066816) (lf 9731956871) (lf 9731956871)) (lf 7852236853) (lf 1761367) (lf 3293463)) (node (lf 10537361555) (lf 103916399583387) (lf 1135028616763637916) (lf 3424599)) (node (lf 96218610196615) (lf 1876181) (lf 1630362445917274154) (lf 3359103))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 13893165199) (lf 1693419988130267192)) (node (node (lf 9731956873) (lf 117661569302606) (lf 9731956873) (lf 9731956873)) (lf 1396146124410372118) (lf 8120885273) (lf 3457327)) (node (lf 1286173) (lf 68723570860077) (lf 1053968771944571042) (lf 3162467)) (node (lf 7046766601) (lf 127008023044231) (lf 8389501005) (lf 113259361976336))) (node (node (node (lf 109962438246537) (lf 128654538260526) (lf 109962438246537) (lf 109962438246537)) (lf 106114751733905) (lf 114912858284177) (lf 139104664395965)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 66524816023607) (lf 121510733439179) (lf 3391803)) (node (lf 12953297041) (lf 103916399599773) (lf 1612345848116297798) (lf 3457387)) (node (lf 58827026554891) (lf 1044949476249747592) (lf 7315726385) (lf 548888))) (node (node (node (lf 7453250302387237781643) (lf 138550679928886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617462112403) (lf 133605092909203) (lf 3326211)) (node (node (lf 14429642899) (lf 16912449637) (lf 14429642899) (lf 14429642899)) (lf 136902151184565) (lf 6241820701) (lf 3227973)) (node (lf 1876137) (lf 175926223011888) (lf 8121032745) (lf 3473779)) (node (lf 3288703019) (lf 1053962173398221003) (lf 134706483585203) (lf 10469531676)))) (node (node (node (node (lf 89070240874630) (lf 13825064995) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417102) (lf 44535523139655) (lf 139104664576213)) (node (node (lf 13892722831) (lf 128655746220096) (lf 13892722831) (lf 13892722831)) (lf 16443154611) (lf 118211661586583) (lf 3227941)) (node (lf 102814874558611) (lf 103366643826842) (lf 778319) (lf 3391835)) (node (lf 127005875364007) (lf 56629748359175) (lf 130307900334251) (lf 3473791))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 3288719377) (lf 5436465229) (lf 16712106168)) (node (node (lf 1812127763) (lf 126457662455886) (lf 1812127763) (lf 1812127763)) (lf 100617327796375) (lf 598041) (lf 3162419)) (node (lf 14832345243) (lf 35738221912093) (lf 860261) (lf 3359079)) (node (lf 12416589993) (lf 598087) (lf 139104127639725) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 102266795671606) (lf 2885804043) (lf 2885804043)) (lf 864788446912512144) (lf 63228026200147) (lf 139104597278908)) (node (node (lf 15944596496403) (lf 128657491050586) (lf 15944596496403) (lf 15944596496403)) (lf 35737953542169) (lf 120960977617098) (lf 3522875)) (node (lf 417827) (lf 106115557073053) (lf 15638257891) (lf 3244397)) (node (lf 102816082665643) (lf 50033081278475) (lf 202317388120112) (lf 827416))) (node (node (node (lf 918820095555379338) (lf 117660227125306) (lf 918820095555379338) (lf 918820095555379338)) (lf 102816619585683) (lf 1089990970819895442) (lf 3482023)) (node (node (lf 14429905047) (lf 136354877866086) (lf 14429905047) (lf 14429905047)) (lf 1116994424628740264) (lf 68725718556701) (lf 3162439)) (node (lf 1368103) (lf 12953526449) (lf 128108608430249) (lf 3342709)) (node (lf 7315267629) (lf 1679437) (lf 134156727763122) (lf 10469810204)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 11879702699) (lf 12322848423588720623630) (lf 136905641074869)) (node (node (lf 11745222791) (lf 13825065027) (lf 11745222791) (lf 11745222791)) (lf 16443154581) (lf 14430027926) (lf 3162407)) (node (lf 12550627475) (lf 1548349) (lf 761937) (lf 3318163)) (node (lf 8486322021408760414342) (lf 98530627489893313900199942) (lf 15772246187) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 105564793733166) (lf 1122313) (lf 1122313)) (lf 3288670225) (lf 5436465169) (lf 2072701)) (node (node (lf 5570256915) (lf 138552290541646) (lf 5570256915) (lf 5570256915)) (lf 101167352037526) (lf 51133398278219) (lf 3408183)) (node (lf 1269911) (lf 95509714816837451367415836) (lf 1908965) (lf 3506535)) (node (lf 15637749897) (lf 860233) (lf 1925351) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 102157552558725185994768402) (lf 3129438)) (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 66524816023577) (lf 120410617757850) (lf 3408193)) (node (lf 1466531) (lf 139100905906333) (lf 15504007367) (lf 3441009)) (node (lf 129205167055019) (lf 99740291233316286277107722) (lf 64329148555315) (lf 16241279000))) (node (node (node (lf 25839664226311) (lf 126456320278586) (lf 25839664226311) (lf 25839664226311)) (lf 6863008549520194945170) (lf 761941) (lf 3326217)) (node (node (lf 3825410071) (lf 138554169589866) (lf 3825410071) (lf 3825410071)) (lf 33539064487979) (lf 139103053766861) (lf 3244363)) (node (lf 30239724199943) (lf 680003) (lf 1117020815994978472) (lf 3424633)) (node (lf 12684992683) (lf 6241787981) (lf 66528306159701) (lf 133051376877596)))) (node (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 11745452175) (lf 114912858300559) (lf 2039929)) (node (node (lf 1187857) (lf 15704342595) (lf 1187857) (lf 1187857)) (lf 31339772796951) (lf 712777) (lf 3244331)) (node (lf 14698373275) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3473761)) (node (lf 3825541159) (lf 127008023060679) (lf 8389501035) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 119858445107246) (lf 92918464454791) (lf 92918464454791)) (lf 97318524526737) (lf 663625) (lf 1711436585663037532)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 12765570287955625001034) (lf 3211577)) (node (lf 10335993998) (lf 106115557187741) (lf 57731273482311) (lf 3342697)) (node (lf 58827026571307) (lf 15638012103) (lf 1892527) (lf 11677319192))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 63225878437907) (lf 133605361361107) (lf 3227907)) (node (node (lf 47832446984211) (lf 16241279077) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 8389369947) (lf 3522881)) (node (lf 1417379) (lf 1581121) (lf 1908841) (lf 3539313)) (node (lf 8633859947400709554314) (lf 120410282221707) (lf 1666395641519816754) (lf 95667980976156))) (node (node (node (lf 9961593089371192508422) (lf 138550948364346) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4094074931) (lf 16443416787) (lf 3457297)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 139103053652125) (lf 3539279)) (node (lf 88858040197222780681601030) (lf 1679561) (lf 59930564976683) (lf 3375485)) (node (lf 11879686285) (lf 14832738507) (lf 68727597867093) (lf 11678277678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16aa47fc4630921 0x8e441b49018a62 0x8b43d14903845e 0x1052482c9030f3a) (w 0x242621a89078a1e 0x242e1b983790a8d 0x24360a581510a91 0x1cba487c38b0921)) (q (w 0x1de435249118f12 0x245622281489227 0x158448bc4b10fa5 0x246e3c486d49233) (w 0x23ba36fc6730dbd 0x1de43bb4917922e 0x247611c83688eef 0x195a48fc7890d41))) (q (q (w 0x1e1a490c6750f0e 0x248e32b87190f12 0x1eba492c7890d89 0x19bc39a49278886) (w 0xad2495c54d1253 0x246c350492d8356 0x24be25887ca8d43 0x1d4a498c2bb0569)) (q (w 0x24d63c389338f12 0xe2249bc6570ba6 0x1d3a222c445088e 0x16ac34789398ee2) (w 0x24e4373493b82b6 0x1a022d5c37d0b56 0x24e63ae86818e46 0x1d4a49ec1790419)))) (q (q (q (w 0x9c4186493f923e 0x250e11683689283 0x22e23c8c7910cad 0x83a4a2c50b0a1a) (w 0x12844974947838a 0x252e31285d29293 0x253636a875306d2 0x253e0ab8275001d)) (q (w 0x984345877b0d5d 0x3bc09f426182b6 0x254618f83628d5f 0x19024a9c2930c39) (w 0x173a4aac6010646 0x125a4abc2290ace 0x24cc3974959877a 0x24ce2ad84968e5f))) (q (q (w 0x19324adc28b04ed 0x1b524aec1f703f6 0x18242f7495f924a 0x258e40a800e92c3) (w 0x1b744b2c7230e41 0x1bea4b4c51912cf 0x1c8c37e496b8eb6 0x1ae24b6c6a90dfb)) (q (w 0x1e24386496f8cda 0x1b324b9c71912e3 0x1e0c36346718ce2 0x19c6338871292eb) (w 0x1dfa40cc819001d 0x20c4007497792e2 0x25ee405800e92f3 0x1bb2403c807001d))))) (q (q (q (q (w 0x25f634a837d0cd2 0x220a3c6c78d0cad 0xf64269497f87c6 0x24c454498189ee) (w 0x19bc35349839032 0x261e36d8211130b 0x20544538093001d 0x1dfa4c4c50f0a1a)) (q (w 0xaec152498b923e 0x263e2868884931b 0x3a4c8c50d1079 0x474007481d903a) (w 0x142c46549938232 0x265628588d49197 0x1b544cbc7890d69 0x192a4cdc2a51333))) (q (q (w 0x1c1a4cec5390a76 0x19cc3af47078ef2 0x200c007499f8ba6 0x26863ad878e9007) (w 0x844353c6570d4e 0x269633986aa9347 0xe220c7c18f0571 0x128443249a789ee)) (q (w 0x1e0c3c049a990ae 0x26b60d6816c9357 0x56c35f877d0d19 0x1afe04d813e8d1b) (w 0x20c4426823d02d9 0x198c35849af91d2 0x2132131c69104c6 0x5b2331c9af0482)))) (q (q (q (w 0xdf2358c8bd102a 0x14ec32648158dc6 0x20c40b649af8a72 0x19a434a483191d2) (w 0x1824317466982b6 0x26c649982b88d2b 0xcf41b881f50619 0x14ec30689ac9367)) (q (w 0x26b60a9862f0c66 0xc3a4dac53b0bd9 0x17418a49b78682 0x26ee28588189373) (w 0x21ba4dec11f027d 0x119424a49bf8a1a 0x270e049897a9383 0x27160a981570571))) (q (q (w 0x47c08d81171031 0x2726048813e938f 0x270c44149cb8236 0x27364ba86b69387) (w 0x1f224e7c6090bd9 0x261c1b349d18a1e 0x1be63c486f893a7 0x18aa387c7830e1d)) (q (w 0x244c35c49d58c12 0x275e15d862e9227 0x23324ecc3e3099d 0x1fea4edc8ed08a2) (w 0x1e1a4eec31f063a 0x1e1e32b83671236 0xc743f9491b8666 0xc7443d49df90ee)))))) (q (q (q (q (q (w 0x114444849e18fee 0xccc42649e3910e 0xccc47b49e58fbe 0x15842a549e78fea) (w 0x27ae39785d293d3 0x1a36471868d05b1 0x3a4f6c7ff001d 0x204400749c5938a)) (q (w 0x14d429d85ea9023 0x6560a9819493df 0x27c619d82650619 0x27ce29b853b0c59) (w 0x11224fac66f0eb1 0x1d024fbc3810706 0x71418147418f12 0x59417649f98652))) (q (q (w 0x5a417742ed85e2 0x8ac1b442f182c6 0x8ac4c3836893f7 0x27fe22584d693fb) (w 0x1de43b24a018792 0x1d863c487608ecb 0x134426b83ff07d5 0x1da2501c09b0f13)) (q (w 0x5e44664a058ce6 0x5e44fe4a0790b2 0x1d8c3c186b693fb 0x282e20185089413) (w 0x3a506c4b10f91 0xc3a507c0ed01ce 0x1dd2508c28b0522 0x257c18047759356)))) (q (q (q (w 0x244c1504a1386ca 0x285612d81c50426 0xc3c18a81f703bd 0x28663bd8658942f) (w 0x286e0ad80010d16 0x1d8a0dfc1bf038e 0x282415141c78f06 0x7141094a1d8bbe)) (q (w 0x177c50482a6943f 0x23d4163888e9443 0x289616287ca9447 0x289e10786a106cd) (w 0x2514c22b063e 0x1cc232cc65b0cb2 0x26ac3aa465b92ea 0x1744516c6451457))) (q (q (w 0x28c63c186a2945f 0x28941b24a338d8e 0x28de23e8508946b 0x28e616282c70fb1) (w 0xdc24afc95f0605 0x7144254a3b86b6 0x143c4594a3d90fa 0x29062878854947f)) (q (w 0x22da521c50f1169 0x47c2684a458a1e 0x142c28788a8948f 0x292e0bc82a49493) (w 0x84a526c25b0609 0x19cc3674a4f82f2 0x1b3e2fa86428ce7 0x294627683290c85))))) (q (q (q (q (w 0x1532529ca25131d 0x14d42944a5582f2 0x24943bf452982b2 0x2966276863e94af) (w 0xa8252dc66f0d75 0x28242f04a5d8a82 0x14344534a5f8542 0x298e163836894c3)) (q (w 0x2996221822f0ba5 0x192a533c66f0db5 0xc745094a698be6 0x1d6653387589427) (w 0x299e2f983170c9d 0x269a535c2cd0f95 0x143c53049a789e6 0x48423284d694c3))) (q (q (w 0xd944cc82a294db 0x28560bc8a1494df 0x29a23b1ca310ec5 0x269a534c5dd0b3a) (w 0x1d1a538c4cf0736 0x296c39a4a738eb6 0x153432d8a4c94b7 0x14740bc81c514eb)) (q (w 0x29e612d830094ef 0x204253dc7830e85 0x11fc2364a7d8a1e 0x2a062ce865094ff) (w 0x1d0a541c67305fd 0x1d0e2c4820f1462 0x28c633686b90541 0xc52542c50f10d9)))) (q (q (q (w 0x142c4c14a87823e 0x260e524840d0132 0x45c544c50b10e1 0x142c4664a8b8232) (w 0x2a3e28588ce951b 0x2742548c50f115d 0x1c02549ca43059a 0x2a5637187018ef6)) (q (w 0x1b8c37ac77b0de9 0x27b254bc37d07aa 0x135a54cc0990136 0x55450b4a9b87c2) (w 0xd043274a17862a 0x2a7e2cf8644953b 0x134c065811d12f5 0xb344494aa1899e))) (q (q (w 0x2a9628788829547 0x1742553c46309ad 0x1de43994aa98b3e 0x1de649681948e67) (w 0x1f92496c50b110d 0xcc24c4aab8652 0xcc2144aad805e 0x28142f14aaf8056)) (q (w 0x2816153851d0d7a 0x270e44180991385 0x178a558c033092d 0x108455247638ec6) (w 0x2ad61ff84d09567 0x221a55bc119027d 0x25fe285850f12fe 0x8342a4857d0b9d))))))) (q (q (q (q (q (q (w 0x2aee24c898e9573 0x144406584991109 0x2aea288c887024a 0x2acc0318511099a) (w 0x2ace1d284988a23 0x24b255dc10d1259 0x4fc55d8511023e 0x2aee489820c8a23)) (q (w 0x10942884abd854a 0x221c23289c28a23 0x58c1794abf8a16 0x14462888aa49583) (w 0x2a962cd85b70a51 0x134c1c4810d1229 0x220c4e1842912b2 0x1264287845b08ca))) (q (q (w 0x24b4288888b131e 0x256423e8388922b 0x245444584030932 0x10a455f8498922b) (w 0x143c2888883122a 0xa4c30d4511931e 0x161248ac62b0c66 0x1d1c2e7820d0a82)) (q (w 0x19ac33787530d46 0x1b1436386cb0cea 0x714194859f0606 0xd6614683588cd7) (w 0x93612781630499 0x264c09f8abf0929 0x142c443880b074a 0x263c288850f1106)))) (q (q (q (w 0x14460768aa0849f 0x13ec48a84b11125 0xe241e184470292 0x123c23e84290806) (w 0x2a9c3e280931116 0x283c4bf8511023a 0x93c28788831016 0x283c4bf811d09ae)) (q (w 0xc52127c24f1016 0x1474447451184a2 0x273415146c5911a 0x202e4058a0e8e8f) (w 0x18aa4bfca690b05 0x157c31949cd8be6 0x1cd455c4a698576 0x19b433787530d4a))) (q (q (w 0x1ad435c86bb0cea 0x5e41668561054a 0x19be14582ea8cdb 0x15d2127c24f1259) (w 0x1ae6315862f036a 0x1cbe2e9872f0a95 0x263a496c22f0cd9 0x29cc2c3424f849e)) (q (w 0x83c4c58644931f 0x1aaa4c5c1c50b3e 0x6ac0ca46ab933e 0x2a863bc82b8933f) (w 0x12423dec7bd001d 0x96c3a34ab988fa 0x1dfc3224747949a 0x28643714abf8cea))))) (q (q (q (q (w 0x149a371c37d0002 0x286a50cc5bf0b76 0x1522561c25304b2 0x27ae2b0817913d6) (w 0x2b1632382950c39 0x24520aec15d001d 0x28ba563c62b0a76 0x9c415c4a2f8b3e)) (q (w 0x2b2e13883149593 0x56a566c33d0621 0xae442b497d92fa 0x2b4618b8650959f) (w 0x234a569c6090c95 0x1f3446688cf0cda 0x3fc3f54ad5907e 0x5e44244ad79172))) (q (q (w 0xa8c152825b11da 0xda436a86750d6a 0x5e455d82a68ceb 0xb140bc87d28d6b) (w 0x191c14a835c9577 0x149e29a852695b3 0x20ea56dc50f1161 0x31c0794add8a1e)) (q (w 0x2b8626b8aa715bf 0x141628283830a0d 0x1252283c7230eb9 0xf74269475d88c6) (w 0x120c2f54ae389ee 0x2b9e22f84d115cb 0x18ba574c5710c55 0xda20dac62b036a)))) (q (q (q (w 0x21324ccc2a31332 0x98c0ad4aeb8c9e 0x7ce0f9897c84c7 0x17c255acab509ad) (w 0x99c15a4aed84e2 0x2bc6387878a95df 0x137c579c657097e 0x18c1f54af58a16)) (q (w 0xd9257bc4d1099e 0x179c30c4af98666 0x47c1874afb851e 0x162417e85e295fb) (w 0x12fc55f870c85fb 0x135c2cc83148e1b 0x167c2c14599823e 0xa3c14a830c957f))) (q (q (w 0xe2422d83e895ff 0x2c0e1d184989603 0x173a283c5070e41 0x9c42f64b05846a) (w 0x158c21f85cc960f 0x2c162b38b049613 0x1732585c3170621 0x7645654b0d886a)) (q (w 0x2c460d48194961f 0x1f7a589c78b0cad 0x137c270884d0696 0x136426f8aeb162b) (w 0x2c5e25887be95d7 0x1e063c087830f15 0x2c6631f878b8cae 0x1cd2376c6ed06f9)))))) (q (q (q (q (q (w 0x15842a386571342 0x2686049813e8e6b 0x1c2258dc4a30f7d 0x1e0432247098e46) (w 0x7644a747818cae 0xc143398792963b 0x295c3224b1f8cae 0x1af252bc3290602)) (q (w 0xa8c3c986bd8dc2 0x1ffc4c94b218cae 0x124401884949327 0x2c962dc883a9647) (w 0xc02593cb1b1079 0x1e3c32b4b298652 0x1912595c75b0f1f 0x1c8639087230f0a))) (q (q (w 0x1e1659183a90921 0xada596c4350a31 0x18ca597c0330062 0x10d42e84b3185ca) (w 0xad401781949667 0x1e0c5894b358566 0x24d649a8656966f 0xaca59cc5610a8d)) (q (w 0x31c15a4b3b85c2 0x1b9e373837c967b 0x28ae2e68a2b0c7d 0xc0c363cb370d8d) (w 0x2cfe14a830e966f 0x283a5a0c2e3056d 0x6b42ba47ff8ffe 0x1bae375837c941f)))) (q (q (q (w 0x18725a1c51b0bd5 0x2d162f585f1051e 0xdf20f7c1ef0b55 0x1c8c3894a95952a) (w 0x1c8e09184d68e27 0xc0239ac7351089 0x248c28c46c78d8e 0x1bee59586fa968f)) (q (w 0x2bc632b8af10981 0x2cae085833f061d 0x24225a4c3910829 0xe8c2484b4b8722) (w 0x2d3e0b78548969b 0x4fa5a8c0ed092d 0xe2c20c4b53813a 0x2d5e162836896ab))) (q (q (w 0x2d6615a802f0565 0x18ba5adc06307d1 0x5642934b5d85c6 0x9ee0ab827a8a4f) (w 0x6620c9c1530325 0x14ec30c419982a6 0x186e29d861a8c33 0x9e2295c1590a55)) (q (w 0x5540ed427982ae 0x7760aa81dc83b7 0x77a0f0c15503c1 0x54c0cb41df82aa) (w 0x9de0ab8276832f 0x18724a9c53b12a5 0x5540f1461d8a76 0x16ce29c85b283c7))))) (q (q (q (q (w 0x15d22b9c5370ae5 0x14dc2bb45758a6e 0x16d629c85b48aef 0x256a2d8c5390b61) (w 0xd7c482495b82ae 0x2a660498a9896bf 0x2bea50cc1591431 0x120c5624afb8a76)) (q (w 0x72e0a681ca958b 0xe62302c5330c09 0xdd41eb439986e6 0xf561ba83d487af) (w 0x15a20e6c14d0399 0x14cc30345698a5e 0x180e29986028c0f 0x115a0bfc14b02fd))) (q (q (w 0xddc22c445786ee 0x60e0a5818288b3 0xe5a0c0c14b0301 0x544290439786e6) (w 0x147e0a8851e8a43 0x2312291c1510a45 0x53c1304b6194d6 0x1a36415868c84c3)) (q (w 0x20dfc14d037d 0x199c00046658cca 0x197632e80008ccf 0x232fc65f0001) (w 0x1a0c05d40018cc2 0x1986345815a8177 0x56a341c68f02b5 0x1a4c0ad468b8d22)))) (q (q (q (w 0xa26359828882b7 0xdf2347c6e506f9 0x1e4c32b437d8dd2 0xa263c182888caf) (w 0x2ea33fc75b0cfd 0x1dec39340bb8dc2 0x1a4e3bd86ee8d23 0x1a7234bc77b0d2d)) (q (w 0x1df432e469d8ef6 0x1a3e3be868e8cbb 0x1a0a32fc7710cbd 0x1dc437346838ee2) (w 0x1b863a887288d67 0x1a2a000c7510001 0x1d441be468b8ea2 0x1a1e38b868686fb))) (q (q (w 0x1992372c7170e09 0x1c5c37546658e2e 0x19de36986768dcf 0x1a6a33ec6d30cf9) (w 0x1b4c361469b8da6 0x199e36986668d87 0x3a0a9c153001d 0x564007416182c2)) (q (w 0x5560aa800e82b3 0x3a0abc157001d 0x2034007415f82be 0x1ba640d800e8da7) (w 0x3a375c821001d 0x1f7400746ef9052 0x1c5e416800e8e0b 0x3a393c825001d)))))))) (q (q (q (q (q (q (q (w 0x1c0b6400f8f36 0x2e005816c800f 0x1482006c00d02d9 0xde428f416d86f2) (w 0x14861bc85228a3f 0x147a0b6c52d02d9 0x14b4290451f8a5a 0x148e29a852a8a43)) (q (w 0x2bea295c5351431 0x14ec562472988fe 0x129424e86e68ea3 0x12961e68b48893b) (w 0x256a3adc0ff1651 0xd8431347718556 0x26ac3b985cf0c82 0x1e3c589892113ea))) (q (q (w 0x1df606685ec8ef7 0x1e0e005800702ad 0x1df62f5877d08d5 0x2c4a3c9c31d06c9) (w 0xf34579479b8e1e 0x20361d9897c8fbb 0xad415980eb1621 0x208603081de9037)) (q (w 0x209600280c71541 0x285a414c1f703bd 0x1b52416c0090196 0x24d42e84a199242) (w 0x2bce3ac85d0958b 0xa8a57dc3df09a5 0x11f45724b118d7a 0x17b423f85f095cb)))) (q (q (q (w 0x2d262de883a9653 0x1e3a5b1c5570921 0x211c55f8b6594e6 0x2da610185b296cf) (w 0x42c1874b6b8c9e 0x2dbe198866896db 0x2dc607580e502b1 0x2d0a5b9c9350b99)) (q (w 0x28641b44b438896 0x5b4333872c96eb 0x1bee37d841696ef 0xd9a5bcc05d03bd) (w 0x1c4f64af395e6 0x17ba5bdc00b001a 0x3bc24b4b7d8896 0x2e06002812496ff))) (q (q (w 0x1e025c1c1c112f9 0x130a3c0c8470b3e 0x39415a4b858f36 0x9444984b8784e6) (w 0x2e261a086509263 0x1342562c59f1589 0x10625c5c0f90896 0x190a03cc0790726)) (q (w 0x45c13c4b8d8f16 0x1c325c7c311061a 0x1242386c59f079a 0x1c4c39b4b918aa6) (w 0x2e5650c83649727 0x106a5cbc3291719 0xaec1b84b9992d6 0x2e762f985dc9737))))) (q (q (q (q (w 0x2dfa39ec6e70e79 0x16f44224b7f8716 0x2e8608f84d2973f 0x125459180c313d9) (w 0x30c03189ec9747 0x125459184cf09a2 0x2e9e00d8a1a974b 0x2ea62d485a712f9)) (q (w 0x192a5d5c59f0b99 0x2ebe3098bad96d6 0x18ba5d8c6130c95 0x2ed615d8bb38be6) (w 0xc7c3c34bb78c86 0xda43ac85d29773 0x2ef606688249777 0xc3a5dfc2950c31))) (q (q (w 0x12625e0c0f904a2 0x2efc3284bc38716 0x112c2484bbf8c96 0x12fc5e3c38b178b) (w 0x2dee4218b7a9793 0x194222cca9508b1 0xe6254ac4d9162a 0xe6620b89090036)) (q (w 0xd9441b4b15886a 0x6c33386f29797 0x105c58a8455009a 0x10d425f84c31212) (w 0x13f427f83888de7 0xbf617e84c4979b 0x159c2e981a10c4d 0x2f3e2cf863e8acf)))) (q (q (q (w 0x212a5e4cbc91211 0x31c2374bd1962e 0x17b25e9c4970922 0xfcc20a4bd58c22) (w 0x5c3334bd787ee 0x2f6620c841500a2 0x13425edc40107d5 0xd545bd4bdd821a)) (q (w 0x1acc38a84f097bf 0x1ace22585ea89e3 0x177c2ee80b908ad 0x105402883d68e2b) (w 0x118c5ee43d78832 0x2f7627687df09b2 0x17342e983fb03dd 0x125a5f1c56117c3))) (q (q (w 0xfcc2c14be58716 0x118c5d24be787f6 0x2fa6334873e974b 0x134a0edc1f703b5) (w 0x2fb60918beb87ca 0x2fbe18a834903bd 0x125a5f8c3410621 0xa3413c4bf3874e)) (q (w 0xc545fbc31117eb 0x44e089831097f3 0x1b541b44bfb83b2 0x134c065846c97fb) (w 0x300606482b497ff 0x300e11a82d512a1 0x20b2602c5c70c4d 0x30262368c07819a)))))) (q (q (q (q (q (w 0x2ea416a823506c5 0x191432186010bfe 0xcf40e983109817 0x303e2d385cc981b) (w 0x112c2f04c11885e 0x30561f584d29827 0x1dba60bc2710565 0x13d41c44c198cd2)) (q (w 0x1a7c0e544f589f2 0x3b45f944f98d06 0x27b41d08b508d3f 0xf74580c3e51602) (w 0x43426884d308ca 0x259428c84ed0fbe 0x103442184350f22 0x10d45a34c1b909a))) (q (q (w 0x306c60fc4d9183b 0x205260dcb1b107a 0xfcc37ac3d70dea 0x10d45a5849f0722) (w 0x11945804c2188ee 0x210c26884d315c6 0x197c12f85e09603 0x1ae402886f70be6)) (q (w 0xe84484841907ae 0x20d424b844b0716 0x47c0768b2309d6 0x264c08680110fbe) (w 0x1464610883d1602 0x1d944b58965086a 0x21143c6878f0f22 0x20e442088430b6e)))) (q (q (q (w 0x20fc424840d0ffa 0x306c60f8bd10af2 0x1cf42b443d7907e 0xedc27284e90e7b) (w 0x17342e885190346 0x1e3c3c889f512ca 0x306e17183709603 0x14f421a859f1601)) (q (w 0x2f4430f88391082 0x160a580c84d108e 0x2edc57c46398c72 0x2c4c4d5884d13ca) (w 0x2ede3ef86570dbe 0x5045db8145106d 0x2f4421b879d0a2e 0xf2431c85dc976f))) (q (q (w 0x43426884d30896 0x146231cc4ed0fbe 0x259431c8bb7976e 0x2c4c3c8876514f6) (w 0x2c04422851d0f1a 0x18e64268847107e 0x13b419487210a31 0x2c060a087de8e43)) (q (w 0x18e61eb86391091 0x134c22583c912fd 0x16842e8497f89a2 0x5040a184f1120a) (w 0x308641c8841024e 0x20543498b1b1629 0xebc61087df09d6 0x210426983c91212))))) (q (q (q (q (w 0x20fc23b853d1072 0xadc145827a962b 0x3ac0c88c218572 0x68c1db897c9847) (w 0x19442ce85cd0ba2 0xc0418b83250642 0x13ac611883304b6 0x46408688350fbe)) (q (w 0x2c5407c811f1326 0x27d44b2851908ee 0x1e3c3c8897512d6 0x1ff441c88411626) (w 0x2c5641f86371092 0x153424b83911079 0x3ac15c816f0066 0x3096128825b1066))) (q (q (w 0x30941808a670bbd 0x3e408f8993106a 0x1d944ba8a7b12fe 0x14743c68b130e66) (w 0x212421a8b15108a 0xf5c31c883f108e 0x1e444b28bb687af 0xf5e60f83d68c73)) (q (w 0x4fc24b807316a9 0x2d560788bf2962b 0x18ba5dbc4831229 0x2ffc2674c1f8c36) (w 0x30961488b7a97ff 0x1cf2613c31f06c9 0x444268473d8346 0x30a618f83668223)))) (q (q (q (w 0xbc0d582ad0325 0x18b2156c4970aba 0x18ca615c61505be 0x30b61cf82ad855a) (w 0x30be2d783490ca1 0x30c630a83450c9d 0x30ce1c083c31229 0x191261ac3c917fd)) (q (w 0x1d942ee4c378b92 0x1c645964c398f1a 0x30f626f8c1c9877 0xae261fc84d07ae) (w 0x310e0748c4184de 0x18ba622c55f0a95 0xa5430d4c4785be 0x16bc1ab86509893))) (q (q (w 0x193c0da8bde9897 0x30ac1728b7a97bf 0x16bc2e6855f0c66 0x15b45984c4d8b3a) (w 0x9fc52e85de989f 0x20dc118836502b6 0x157c31982bb05d2 0x17442e688330dce)) (q (w 0x21042ce8c4d1612 0x29760cd87fd1072 0x12ec34e81cb0605 0x2404484874d079e) (w 0x157c5f085cd071a 0xd9c15d82310c66 0x137441c884106ca 0xd4c41b843509b6))))))) (q (q (q (q (q (q (w 0x2a543288835062e 0x18545bd843514ba 0x1f7c6258bdf0be6 0x136426e84db09c2) (w 0x30fc5e886370af2 0x1bf449087530daa 0x1e343b2896f0f22 0x21241eb8b1312ea)) (q (w 0x14620e5c5b7108a 0x72c61d43cf8e32 0x59430d41cb9242 0xd5c5bd4a5d8aea) (w 0x1f7c3288b7b86aa 0x1bca5efc4d909c2 0x2f7c3ee8451075e 0x10d448485cd0b3a))) (q (q (w 0x1ff441c853d0ada 0x157c61f83cd17a2 0x1c4c37e89210ea6 0xf5c0e588470f22) (w 0x115433346f39092 0x1bb441a82fd0392 0x210426e84db152a 0x16742c487fd1072)) (q (w 0x2f143ee42fd8b06 0xe4c1c6883d05fa 0x14742a3838b0722 0x1d9453d86f3108a) (w 0x1e3458987130e66 0x211c1e688490f22 0x157c61f83d70396 0x17341d8873c8de7)))) (q (q (q (w 0x167421a89090ba2 0x14f430f88391082 0x2f7c0d5855c8e7b 0x18cc39e89090716) (w 0x2f2a39ec4db09ba 0xbdc12d883305c6 0x18cc2f982bb0bbe 0x167454a88350c56)) (q (w 0x211428e85830b12 0x1bf43b28a7b0e7a 0x1e3458986d50ea6 0x148c42489210f22) (w 0xf5c0e58847079a 0x1bce3798bd1187e 0x1c4c2288bc91079 0x21243c887dd0dfa))) (q (q (w 0xf5c0e58847079a 0x183462341cb8de6 0x9c40e9830c87af 0x1cf623485f08de7) (w 0x193254ac2030c9d 0x10042674bc98b3a 0x100c1c44bcb880e 0x2f86138830e97bf)) (q (w 0x17ba5d5c4351755 0x213261dc60d04da 0x167c4234c3d987a 0x13645d28b26987f) (w 0x72c61e883f0c72 0x19341a585028c73 0x309261ec60915a6 0x1364569864f0406))))) (q (q (q (q (w 0x18240da862f183a 0x72e5e881cb0c72 0x2c0231cc33d06e1 0x15c54b4b0181fe) (w 0x18fc2c285fb00af 0x2c960e58b24983b 0x30961c5851d0a8d 0x17ec2fe819d12f9)) (q (w 0x2c242e683f103d2 0x15242c2863f0b9e 0x1e0428e859f16ce 0x16e42de8847108a) (w 0x1d4c3bf873314f6 0x2104490878d1626 0x72c41d87fd1072 0x18ba623c55f1092))) (q (q (w 0x311c42646178c2e 0x18fc2dc8c3e988f 0x72c41d89210efe 0x311c31585f3109a) (w 0xe0430986b8987f 0x312e0be8832988f 0x20dc1e982e30cce 0x172c2e283690b06)) (q (w 0x113c22a86ed0a32 0x17cc31985dd0576 0x1ae42af856307de 0xe6c2a3854d0712) (w 0x14746238bd30716 0x16e42de8847108a 0x1c64399876514f6 0x24843c68b130daa)))) (q (q (q (w 0x1ff441c88411086 0x212425a81cb1076 0x2144f64c3f987e 0xa043034c4d8116) (w 0x1932140c5dd0bc6 0x30fc5934c518b5e 0x2d260e58b48987f 0x30725d7cbaf0711)) (q (w 0x20e44208b670b3e 0x29ec490877f0396 0x1ffa60ec8471626 0x1194626842907c6) (w 0x151c1c58491092e 0x1ccc41e81cb1076 0x29c424847ff8f1a 0x17cc1e485dd0896))) (q (q (w 0x157c2e2862b0b06 0x1e7460e884d0ffe 0x10ac21d843f0886 0x1c643b28a7b0a32) (w 0x1474490878d1626 0x210c41e85b9108e 0x212441f81cb1076 0x269c5d883888fff)) (q (w 0x211458d87fe94e3 0x18c23ffcc3f1692 0x30762f98bb18576 0x2f4a27ac4f509a5) (w 0x1bc261fc3810736 0xe042814c538d1e 0x8c411a866898ab 0x1ffe3ff8bd098af)))))) (q (q (q (q (q (w 0x180a5e8c27d04c1 0x2b4a62cc6e70eda 0x18241ec84c716d6 0x316e60c860296d7) (w 0x3176143847918b1 0x317e23380e90929 0x318622e860b0bd5 0x31763228c5d0c7d)) (q (w 0x1dac2b281ed0d15 0x10ec30185cd0ba2 0x18fc62e8479050e 0x1e043a9877f1612) (w 0x2c94423859f1242 0x21044268b49108a 0x1ffc2ea87fd1072 0x2dac25f883e8f03))) (q (q (w 0x1e7462684290792 0x1e441e787130886 0x112c0e5883b1242 0xf0c2f585ed019a) (w 0x2d2435c8527077e 0x1e04304862b164a 0xf3e3ff88431096 0x1e062a48021072d)) (q (w 0x12521e7cb17079d 0x2c2402b47ff88ce 0x2d9c53d89f50b0a 0x210428e8b130f1e) (w 0x211c2cf81cb1072 0x72c41d8b25173e 0xf3c26f84e909ca 0x134202bc84d1092)))) (q (q (q (w 0x7242c4446188c2 0x20fc5ee80568393 0x15e1e7884d09be 0x2c9a088c4690221) (w 0x1004328405780ae 0x32c0618b0296cf 0x145c2568be296d7 0xbf40778c4a973f)) (q (w 0x177422584b7092a 0x157c1db862b0be6 0x1cd42a3854d1096 0x1c4c28e8057079e) (w 0x2c4c0e38a7b0f22 0xbf6422878d0e66 0x15242b08bc50501 0x1a4c3b683970042))) (q (q (w 0xe2c1d788150dce 0x18dc41c884105fa 0xf3c26d84dd00ae 0x71c28e81cb107a) (w 0x21143c687331626 0x20ec59288470b7a 0xbf641f88490396 0xd9c2628b011209)) (q (w 0x24843c886d50e26 0x2c6c17e44b7906e 0x2c0608c8a9885fb 0x151a58dc9d91745) (w 0x1ae442547818f02 0x17cc1c5839b0e6a 0x112c26685dd0852 0x72c41d88431636))))) (q (q (q (q (w 0x192c2028b688e6b 0x112c2ee85f30c9e 0x2c045938b1b0e6a 0x2c4c53d81c712fe) (w 0x21142dc88470a3a 0x20ec42482fd1692 0x15c1e784d90396 0x1cd62b2817e85fb)) (q (w 0x25fe2b682e50c59 0x14843a989110f01 0x158425684a1173e 0x189c16886688f03) (w 0xd4c2f9819b106e 0x168c328864b16f6 0x1ddc3a985cd0b3a 0x15843c0878d1242))) (q (q (w 0x18dc26c81cb0ffa 0x1f7c02b82fd0baa 0x2114376851709c2 0x12b440a86930d22) (w 0x137426d88411072 0x12ec1804781879e 0x94458984b712ea 0xc5c1a988350896)) (q (w 0x193c57585eb0bda 0x1f7c02b82fd09b2 0x12de29383cf09c2 0x15c30487811095) (w 0xe0c2d9405785fa 0x16f402b84b68f03 0x20fc0e5883b0b72 0xf3c26c8ba480af)))) (q (q (q (w 0x15e593805705fa 0xc3a0e5c5610ba5 0x19c418142fd929e 0x118c1cd8490879f) (w 0x2bae12882b2896f 0x193a580c6150c5d 0x18443274b1b8c2a 0x1da412d8b10964b)) (q (w 0x9e418785dd106a 0x35c07381370896 0x21241de89590922 0x80432643bd9066) (w 0x2c46111837092b3 0x9ea5a4c2950c59 0x2da615982b701ca 0x17fe30085ff1751))) (q (q (w 0x54a5bdc0ff0981 0x4fa5cfc02f018e 0xe9424b4ba381da 0x198434e81cc974b) (w 0x16662cc85f0978b 0xc425eec1410f3d 0x12c43e04c4b83aa 0x6ec1074c4d90ca)) (q (w 0x126421184d698c7 0xb5c4324c6588ca 0x137c4b48c2898cf 0x31ae194864498d3) (w 0x2aa2636c1d90629 0xcb41b24c6f8eb2 0xa143214c7185a2 0xd92639c32d06ca))))))))) (q (q (q (q (q (q (q (q (w 0x135a63ac319059e 0xa3418a4c77823e 0x32c2674c798622 0x9b41864c7b89a6) (w 0x46c08b880298fb 0x320613a830e98ff 0x17b2641c1ad032d 0x18fa642c26d0c1a)) (q (w 0xf2c2c346218c42 0x2d0e5a18abe8797 0x321e18880c90619 0x83a644c00901e5) (w 0xf1a645c1c5045e 0x135c1f58423083e 0x107e26889a709ee 0x18aa646c9a709a1))) (q (q (w 0x297435c4bb7976e 0x16742c24915922a 0x323e2f9863094bb 0x1bda648c28f04f1) (w 0x282415246f78d06 0x18cc2f982bb0bba 0x2e7c24b4a098c56 0x31424a4b9f8922)) (q (w 0x296e52d854c9927 0x84264ac9a5041d 0x39c55b46ab8d56 0x257e4af8366956f) (w 0xd72537c2c514dd 0x32660fe8c97851a 0xc5264dc31d14dd 0xb144cc4c9d855e)))) (q (q (q (w 0x327e4cd83689333 0x2f7a650c0c502ad 0x2f7e26b84d308fa 0x17c42f5828f04ed) (w 0x32962d286409947 0xc74162899b06c9 0x4ec4e08a7c9337 0x29845248091012e)) (q (w 0x118c2f84ca78b82 0x17ac14785f09953 0x2c8c5304cab88c6 0x32be0f48a1a995b) (w 0x126432783a1134d 0x178c2ef844b0be6 0x9dc2f84cb18a3a 0x9ea659c4631956))) (q (q (w 0x32d607682b90eba 0x1614658859f1489 0x1b2c3648a730eca 0x7dc28e825b149a) (w 0x2a4456d81e1147e 0x14ac2df85bb1966 0x14001829b115a 0x4fc08f886d01f2)) (q (w 0x25c28688a701da 0x32de0dd850f1492 0xc5c18e8371049d 0x19cc15083010576) (w 0x112c2f187690d7a 0x96c0b78219155a 0x17442648a80955b 0x1d9c2218cad13ea))))) (q (q (q (q (w 0x22dc0a28cb10f4e 0xc5c18e8329049e 0x1fa408f886d115a 0x229c076813f021a) (w 0x143c52480970a1a 0x112c6564cb18446 0xc0436487650bc6 0x96c55682211962)) (q (w 0x2a4456d8a3f0a3a 0x16fc2dd8cb71966 0x43443687e90a56 0x3b409f80f9023e) (w 0x143c4538005012e 0x2ab614d8a490a1a 0x177c15d8bb31525 0x32b64b787650546))) (q (q (w 0x8f412086150015 0x326c50e824f1526 0x13ec32687e90be6 0x2afc2c188b70b3a) (w 0x1f2426b84d10792 0x4fc06b8cad0e8a 0x329c55b8811023a 0x2b6c28e8a49155a)) (q (w 0x229c2df8a910b76 0x287628788ad0a1a 0x5142e984430f4d 0xb14319824f0abe) (w 0x1af415182bb1526 0x287422585e30ed2 0x6ec18b82210446 0x1d5c3e483050602)))) (q (q (q (w 0x4fc06b8cad0d92 0x329c55b8811023a 0x2b6c28e8a49155a 0x229c2df8a910b76) (w 0x56a64dc50f0a1a 0x110c33285d30466 0x5143f487a701f6 0x18cc127855f0286)) (q (w 0xb2415f82c502fa 0xa8c15382bb1526 0x112c2f187690d7a 0x35c40788971156) (w 0x93a658c50f0f92 0xbec50e8a6f06da 0xf2403285890442 0x12464d8cb109ae))) (q (q (w 0x32b43ab87450f92 0x204408e813f01ae 0x29245568ca7156e 0x2a442dd8adb0a3a) (w 0x143c28688a70b7e 0x1d5e0ea8bf88e8b 0x1d5c436825b0e89 0x329c55b8811023a)) (q (w 0x2924286850f114e 0x1d1651f8aad0536 0xfaa50ec0e71381 0x47c55a894f0b32) (w 0x4cc56c85ea87d7 0xc4429581fd06da 0xfac02f81d50442 0x118c08f8aa709a2)))))) (q (q (q (q (q (w 0x242958cb287d7 0x29f407384948b33 0xfac231829b0b32 0x229c5248aad0e8a) (w 0x29f21f5c50d0a1e 0x1666524811d0232 0x1d1611c8c6f1851 0x143c4538a1d02a5)) (q (w 0x2ab41f58a490a1a 0x326e2588a4298df 0x504441899b0fd1 0x18b464d499b828a) (w 0x6ac12d8a210be6 0x320c0cb8a3f0a3a 0x14ac2df8cb31522 0x2414d8a4915b6))) (q (q (w 0x143445387c910da 0x31bc048813f01ae 0x2ab42cc83eb02de 0x2b9a1f5c5bb0a1e) (w 0x93c1a085090a56 0x134455a8a6f0266 0xc442318251062e 0xfac0ea8757062a)) (q (w 0x24409f80d70f92 0x2ab42cc8c6f0012 0x143428788a70536 0xa2c65a43eb9492) (w 0x16640c682b9056e 0x329c55b813f023e 0xfac52080ef1492 0x1704286850f114e)))) (q (q (q (w 0x2ab62f888d087d7 0xa9a637c2c5193d 0x206252dc51d14b6 0x1262641c0ed01ce) (w 0x16e44674c9f884e 0x120414b80d4994f 0xae452040c18182 0x9e206ac25104b6)) (q (w 0xa5e18883150676 0xbfa240c4070b69 0x109426b4a339466 0x293c48982a6995b) (w 0x110c3d4491382f2 0x1f2c07387bc9963 0xc7427d87ea996b 0x7145148a27118e))) (q (q (w 0x135c26883e11182 0x5e43754a298456 0x71428e8a74996f 0x29d60bc85b90e4e) (w 0x12643b2844b0bc5 0x29d4526838b0d92 0x1c9c37581c50a3a 0x200c12d85b90b7a)) (q (w 0x271465986ef138a 0x4644c98159100e 0x264e07c811f023a 0xad2526c4ed14ad) (w 0x5940d58a5784f6 0x29da53acc21032a 0x2a3453a885917ca 0x17542dc85bd119e))))) (q (q (q (q (w 0x142c438883f01f2 0x4dc4c989bb0236 0x4dc24b4cb987d6 0x110c117872e9977) (w 0x51446987ab0ac2 0x26542f6824f0c12 0xc0c4fc8251063a 0x142c41f81c5060a)) (q (w 0x51412749f987d6 0x8bc11687ab197b 0x1b2c4c2820d197f 0x5e465d838b13f2) (w 0x233c2938a8d038a 0x20fc07c85b90b7a 0x4243f683eb0a16 0x4dc4c9850b10e2))) (q (q (w 0x1eaa660c11b07d6 0x93c4fa814514ca 0xaec1828a130d96 0x3e415c82b704a2) (w 0x152a509c50b026e 0x284c0b789f90cb6 0x142c41f81c501f2 0x182435c465b87d6)) (q (w 0xe6c32d856111a6 0x19ac4ca88cb0716 0x20fc54680f9197e 0x149c24b83eb0a16) (w 0x21642dc85bd119e 0x21c465c88d11982 0x46c084850b0fda 0xfac09b89931376)))) (q (q (q (w 0x5ec0b98a1a8cb7 0x26562858ca68cd7 0x15e453b85271559 0x142c41f8859132a) (w 0x2a3455084990716 0x2dac54580c90196 0x3e41f589930cb6 0x101c281465b826e)) (q (w 0x196a4c9c64f0c9a 0x1e8232dc137174a 0x6ec28849f9845e 0x6fa288c20d054e) (w 0x284e106821100ee 0x239253bc5270be1 0x167c4674a8b93e6 0x17cc2af8a2b0b72))) (q (q (w 0x13b4221862f0c66 0x50c0a287ed0f56 0x2aa46534aad8a16 0xaec15286bb13ea) (w 0x5143d58443155a 0x32fc3e68c6f049e 0x12c4469850b01ae 0x20fc46a87cd02f2)) (q (w 0x196c09f850b07d6 0xcd434e8660955b 0x17cc5288643039a 0x15942d480750c56) (w 0x1744108852f0abe 0x26144d58a651552 0x53435d86b713ea 0x5e42218abd054a))))))) (q (q (q (q (q (q (w 0xdcc6298396839b 0x14c42d38077066b 0x157c51586ab0e5e 0x12ac31786330be6) (w 0xaec2d3c443095e 0x20d234ec179039a 0x19140dd8329052e 0x1d543a089ab0b0a)) (q (w 0x14745548a2b8ea6 0x2a9c42488470b3e 0x121c34e89ed07c6 0x1a762dc8443081a) (w 0x17342af8bb709a5 0x2a9c424851d1456 0x27b442383e30b3e 0x16e434e822f1086))) (q (q (w 0x35c1f581270292 0x110c04f80ed01ce 0x56c2d485d08d3b 0x5d436d866513ea) (w 0x212412a825d02fa 0x26641628c6f123a 0xf8c1278903154e 0x1ff44f681430092)) (q (w 0x1ff642088390fbe 0x1d7c2d386bd1319 0x50c2dc87f51552 0x5e41178c6f049e) (w 0xfac221869d0ffa 0x39c06b840d090e 0xa5c3d045a781da 0x2e9a34ec1bb038a)))) (q (q (q (w 0x894114827d04ba 0x84c15382a50a9a 0x1a8c35b8731041a 0x147434e858514f6) (w 0x1ec4553859f0f66 0x3c2dc804907c6 0x5143d287ad0f32 0x8b4637469d82f2)) (q (w 0x5e434e824f0e63 0xc540ec88468ffb 0x1b5c41a89ab153e 0x212457c825104b6) (w 0x279455382c514de 0x5041f1824f0fbe 0x1ff43ce89ed028a 0x39c06b83eb0b4e))) (q (q (w 0x16742cd45a781da 0x2a7c32281bb0faa 0x1b5c48f89ab041a 0x1e7611683670daa) (w 0xc3c0dd82510d69 0xc5c18f87c30622 0x1e760bc822d0f3a 0x1f7e319855f0a91)) (q (w 0x14743a982bb1222 0x8bc3ea8aa9039a 0x1a743dc85b90886 0x1f5c3ce824f0286) (w 0xf8c0bc8aa70a52 0xfac2d38cb50f7e 0x39c06b853d090e 0x8bc63741cd81da))))) (q (q (q (q (w 0x93c4f681790ffa 0xf8c3de87050286 0x73426c84ed09a6 0x39c06b86af07d6) (w 0x2ab432d813f01da 0x116c5058428839b 0x50c2d3c4d7091e 0x5e42698731049e)) (q (w 0x21343ed869d87c6 0x39c06b83eb12f2 0x2ab432d813f01da 0x1f6434e884a8ffb) (w 0x39c06b83eb0e2e 0x2ab432d813f01da 0x134a0e6c7fd039a 0x24b400745a78b4e))) (q (q (w 0xf8c4f687bd0e4e 0x50c0a285a707c2 0x3b407380d707d6 0x734556865b027e) (w 0x20d625887bc8d3b 0x2c5c0bc87310f39 0x20d41f184d309b2 0x1a7412785b90a4e)) (q (w 0x3b455687fd039a 0xfac09f80d701ce 0x24520e6c53d0cb6 0x123c22d84291866) (w 0x14f4258886509ae 0x21641f18aa710ba 0x3b440187c10a16 0x196c35781cd01ce)))) (q (q (q (w 0x16220e6c65b027e 0x7142d084ab152e 0x27d4539884f0ba2 0x177413c8767061e) (w 0x18ac2f986150c8e 0xeb4431885b10a6 0x313442c885d134e 0xf0c223879f045e)) (q (w 0x123c28e84290856 0x135c43189a70896 0xf8c4308aa709a6 0x200c3e085b90092) (w 0x216409f80e701da 0xfac42e88330a16 0x73432d86af081a 0x6ec14b8a3c8d3b))) (q (q (w 0x96c4db887c8f3b 0x23e43ce86b504a2 0x12c43da479d8cda 0x28223cec79d045e) (w 0x8bc55e47fd8a3a 0x1ff443d87b3038a 0x191c15d8279061e 0x1e7431586330c2a)) (q (w 0x71c2f0479d82f2 0x21e435b825b0ffb 0xaec13c830f054a 0x18cc2f986150c8e) (w 0x23cc25888f50c56 0x51422483c30f3a 0x5e41f58731049e 0x1f6411789ea8893)))))) (q (q (q (q (q (w 0xf0c2238a090f2a 0x1f543eb89a70a3a 0x26040bc84490fa2 0xaec1de44498856) (w 0x18cc2f986150c8e 0xf0c258884b0c56 0x212442389a70a3a 0xfac22488430f7e)) (q (w 0x10a42dc80e701ae 0x134c26b844b091e 0x196c35783e3154e 0x2b521dec69d039a) (w 0x14f41f5850b197e 0x311c23744498af2 0x9744d28a128f3b 0x28842b2873904aa))) (q (q (w 0xe2c2f9872f0a9a 0x14f461f84910d72 0x23443ce851d02f2 0x226c46480d70a7a) (w 0xdac281864e8e5f 0x182435c862f06fe 0x1ce64658c470286 0x232c073850b0e5d)) (q (w 0x1e764d2820c8e5f 0x73434e84430e5d 0x1efe28587aa8e5f 0x14f422487390e5d) (w 0x5143df822f039a 0x35c0bc8731049e 0xef44ca83bd0d3a 0x112628587cc839b)))) (q (q (q (w 0x734397c50b107d 0x7361f583bd0892 0x1bbc12d81c50d69 0x32cc403822f0e4e) (w 0x51418a800f0b72 0x1cc412781551942 0x5644dd87bd02f2 0x39c07681cd13da)) (q (w 0x196c35783eb01ae 0x96c15041cd8d3a 0x196c0e6813e877b 0x11262de88d8839b) (w 0x1cec53284b10ad1 0x1aec07d865d13ea 0xa8c3a3817702e2 0x1a7612d822f157a))) (q (q (w 0xaec166863311dd 0x93c0a187f28e73 0x22740e286750d3a 0x211411788ed103e) (w 0xc3c12889988ceb 0x1a760a18133049e 0x16cc13c828f0c99 0xa5c1a081d1061e)) (q (w 0x21dc34e85a70292 0x1ebc11787390cea 0x2f7c1d683c3088e 0x23ac24784290806) (w 0x2a9c26985b909ae 0x21143e9804907c6 0x3b42de86eb10be 0xfac09f8ab701ae))))) (q (q (q (q (w 0x734224865b0d5e 0x11261168b56888f 0x73422385bd1519 0x111e2858858839b) (w 0x8322d3c3eb0e5d 0x142c468465b8d42 0xde42968a1a8ceb 0x1cbe28788ac8d43)) (q (w 0x308239cc3bf092d 0xfac2e1473b8eba 0x20d60198b9e8e8f 0x4742cc8a490e76) (w 0x734524813f023e 0x16b45268a448e77 0x76c2cd48418b3a 0xe2448a88410ca2))) (q (q (w 0x132439784970742 0x14a451f825b08b6 0x1fa42cc874708c6 0x125426680f9021a) (w 0x143c436873b1482 0x292409f811f023a 0x290a0edc3eb039a 0x143c29e81db141a)) (q (w 0x2fcc54841db839a 0x73409f859903b6 0x76e0e68a49156e 0x16661c4839f11fd) (w 0xa8c12885ef0906 0x290406b872f1526 0x292455a84d101de 0x1cee0ed8137039a)))) (q (q (q (w 0x120c2f7895b0c61 0x23fc2a8839f0712 0x16243a586bd0e76 0x1cbc659851b0a4e) (w 0xf2455a84d101de 0xfac56e81c505ea 0x4dc26b83e515b6 0x76c07380ed14fa)) (q (w 0x161a318c1cd1492 0xa8c35d8a730b3e 0xe24522848313ae 0x35c524839f191a) (w 0xfac56e81c5026e 0x3bc5208a3f04b6 0x734397849103b6 0x2a440bc8a5a8e77))) (q (q (w 0x2b74248838b0e76 0x28fc12d80d707d6 0x7340ed80ef1482 0x13444e886311936) (w 0xf9456d83c9156a 0x3b453e813709ae 0x73452481db01ce 0x23fc2ab85268c63)) (q (w 0x93c1a0850915ca 0xc5c099827914de 0xc541888251051a 0xf940328631150a) (w 0x292426b84d1156a 0x3bc520813701ae 0x274407380ed14fa 0x1ff2318c1cd03b6)))))))) (q (q (q (q (q (q (q (w 0xa8c52286b70bea 0x16cc5218a930c9a 0x290406b855d0ad6 0x76c247844b01de) (w 0xe242318523147e 0x2924318845b0e5e 0x5e4502473b839a 0xdfc31785768e97)) (q (w 0x1d2c548855d0e76 0xc440ec8adb0a46 0xa34145828f0326 0x94413c816502d2) (w 0x4dc06b83eb15ba 0x3b453e80ef1482 0x76c247844b01ce 0x29243188463147e))) (q (q (w 0x1b3c5224193839a 0x1b541b2824f0682 0xc5c35b89971356 0xd142b7800a8aef) (w 0x1dd4313456f934e 0x15bc52285f50d9e 0xa940b7855d0abe 0x29245218a930aee)) (q (w 0x15be26c83170e5e 0x6d4148836b05d5 0x191c624473b8c5e 0x15dc5258a908eeb) (w 0x2b745218a930ade 0x1dd439d84d907d6 0x1940e8852309a6 0x64c18a830f03b2)))) (q (q (q (w 0x3bc520813701ae 0x123c07380ed14fa 0x118c51f845b03b6 0x64e0e68a490c62) (w 0x19c27b835100e1 0xbfc36781bb148a 0xa8c35b89751356 0x1dd439d8a431526)) (q (w 0x50c52484d9098e 0xc5c537824f028a 0x27445208a3f04b6 0x2a4c2f9873a8adf) (w 0x25bc3b282a30bc2 0x2b6c0e282ff0d92 0xc5c2b784d307ca 0x112c1f58add1492))) (q (q (w 0x15be5208a3f04b6 0x2912156c56b0559 0x17842ce863b177e 0x25d40e3858705fe) (w 0xa8c35d86b714e6 0x1d2c54882ad1526 0xe2456d8523038a 0x134c1e483df07ca)) (q (w 0x35c39783eb15ba 0x39c0768a7d026e 0x96c22d848f0896 0x118c51f8193150a) (w 0x3bc5208a490c62 0x19a156c1cd03b6 0x16ca2bbc1fb040a 0x17842fa8a4509ee))))) (q (q (q (q (w 0x2a4c15186b7038e 0x2a1412d844b01ae 0x290c0778a410326 0x131c2bb8463147e) (w 0x29f45248631055a 0x4dc07381cd01da 0x143c4cd474b83b6 0x2a44033817900e2)) (q (w 0x15dc3a585b70b1a 0x27441f58add0c9a 0x3b453e845b0ade 0x17cc263813701ce) (w 0x17d452284fb09ee 0xa8c35b81c70bc2 0x96c22580d71526 0x3bc5208193150a))) (q (q (w 0x118c51f8a4303b6 0xab40e68a490c62 0x210618f8a6e8e97 0x1d941518bb50bc1) (w 0x143c3f4484392de 0x6ec17f8329108b 0x50c284840900ce 0x21065228841049e)) (q (w 0x5e4319856b1521 0x2b7415182a70576 0x1124127484787d6 0x19342bb800b05ce) (w 0x17842f9862f036a 0x269c42386b7038e 0x210c36c86c91082 0x15bc15684c70e96)))) (q (q (q (w 0x28fc0c98a8504b6 0x18c4225846308b6 0x1cbc1f58add1492 0x3bc520813701ae) (w 0x274407380ed14fa 0x21120c9c1cd03b6 0xc7c194824f0286 0x76e2cf8584839b)) (q (w 0x71417f86cb14e6 0xab60e683eb15ba 0x94406a802b1541 0x64c09d83eb055a) (w 0x28ca06aca910a3a 0x3545208a4f04b6 0x64c03981c5039a 0x35654883eb15ba))) (q (q (w 0x71c2c48a010bc5 0x147452786a314f6 0x9e42328c92855b 0x6ec18a8311051a) (w 0x4e40398a41055a 0x28fc1f58add0326 0x136454f456f9492 0x4e453e805f09a6)) (q (w 0xc5c5248a450326 0xdac1b2824e8c63 0x18c401582b70576 0xc54188826f062e) (w 0x354542856f0272 0x1dfc3b486df148a 0x125422585e30ec2 0x2a4428e81930276)))))) (q (q (q (q (q (w 0x6ec0ed456f947e 0x178c3b38a730ade 0x64c09d84950896 0x291451f8a910a3a) (w 0xc3c02e882883b7 0x2a140ed8251062a 0x4e41f58a3f01aa 0x3562bc8a450326)) (q (w 0x76e53e802d092d 0x94418a856f80ba 0x4ec24a84650272 0x15ba318ca490326) (w 0x64c09d849508ca 0x2fb40ed456f9492 0x1d843bf86cf09b2 0x119422585f50bc2))) (q (q (w 0xc5c3188a45147e 0x35456d856f0622 0x292409d849508c6 0x166a318c1930272) (w 0xf761ee84d3080e 0xf741c48739158d 0x15bc3188a4307bb 0x14a422d872f0272)) (q (w 0x125423180d515b6 0x15be52481930276 0x14a406a83dd15b5 0x116c397813908c6) (w 0x64c09d8a49092a 0x96c5498a5e81ab 0xf761f58add02f2 0x14a653a802b1841)))) (q (q (q (w 0xf7652185f507b9 0x3540dd8a330425 0x29040bc825b07ba 0x15bc54281cd0a52) (w 0xfac56e8073148a 0x28fc232844b1522 0x64c09d849508c6 0x2f942a540d59492)) (q (w 0x1aec49481cd8ac2 0x5e45218a930542 0x290412d8add1522 0x28fc1f584650a52) (w 0x64c09d849508c6 0x27321eeca851492 0x71c1c485e10e72 0xa8456d86b715c6))) (q (q (w 0x1cbc09c8073142a 0x2a440bc845b0896 0x14a4520825b15ba 0x118c51f83eb08ca) (w 0x29240c9813b092a 0x15be06a83dd150a 0x18c61c487390c65 0x2b6c156c1c50559)) (q (w 0x15bc15d863115c6 0x14a4520825b07ba 0x2b7409c8073150a 0x116c548872f07d6) (w 0x12542318a3f08ca 0x292406a81930276 0x134c3ba831087bb 0xb453e805f00ba))))) (q (q (q (q (w 0xe2439c84970c56 0x119422d872f0272 0x64c09d849508c6 0x170a294c3dd1492) (w 0x4e41f5852915c6 0x14a652480d50326 0x13dc269805f03b5 0x4ec24a84650272)) (q (w 0x76e52480d50326 0xc3c2c687290c99 0x17e44be44f78622 0x14c40f583f90bee) (w 0x173c2e985e102e6 0x27d412882111216 0xc5448f89110ec2 0x5340dd86d50db6))) (q (q (w 0x93c1168a2706ce 0x1d1c27b83170682 0x2b7409c80730ac2 0x28fc2258a9107d6) (w 0x290c1ee80d508c6 0x76c1c483ad0a52 0x292424a845b0e5e 0x189a06ac1930276)) (q (w 0x143c3d341db8bea 0x13de1888a8487bb 0x1cbc4d3839f092d 0x4e402f80d509a6) (w 0xe7e0c9813b1492 0x2a7c0e2831709ed 0x1d544d289ab041e 0xe7c5228aa90ebe)))) (q (q (q (w 0x134c26c85b715b6 0x354524813900e6 0x2b74117805d00be 0x2041ee844307d6) (w 0x2fcc53e439f8326 0x3541cf849508ca 0x3560c9813b1492 0xe7e0dd8317144d)) (q (w 0x8421eec7390ae5 0x2a240bc825b0ec6 0x2a84416851d088e 0x119c066822f0cea) (w 0x260c3df8a8f151a 0x23c03983eb0b4e 0x126422585bd0132 0x64c09d80d5084e))) (q (q (w 0xab612d82ac884f 0x1bac1568315100d 0x55454c88030e4e 0x319437789c502ae) (w 0x16f42128427154e 0x4ec09c80730b72 0x64c06a80990126 0x3541f5899081ab)) (q (w 0x64e2dc88c08277 0x109e06a8a610e8a 0xca4276898b0325 0x109c12781430fd6) (w 0x8bc28680d514c2 0x135a213c4430276 0x1944241860908da 0x2574004811d07c6))))))) (q (q (q (q (q (w 0x78e0ee81e303ee 0xc0c255827f12f9 0x111e26b80f9060a 0x17b43168771027d) (w 0x11b456986090992 0x464063813e89ef 0x14a462384f68a53 0x15be30485ea89ef)) (q (w 0xf243a1851d1186 0x167446284f7088e 0xe401d855f0ac2 0x29942e883fd00d6) (w 0x1a043a980a10146 0x1a8c354891f12ea 0x230445f81c5041e 0x1f2c2dc85bd0a4e))) (q (q (w 0x204c45e81430fd6 0x8bc28688bb1132 0x30409a40398886 0x16740348a290ca6) (w 0x161c050810d09f6 0xc7453d86810fd6 0x289c35186a9062e 0xf8446081c5041e)) (q (w 0x13ec269403b8792 0x7140c94069821a 0x30618e8a2700d7 0x93c01d80690fd6) (w 0x26fc21388c70072 0x143406a894514c2 0xe6221813b045e 0xee04f835f0291)))) (q (q (q (w 0x944138891310ad 0xd045f8830f0376 0x16f445f803b049e 0x134c29484f308da) (w 0x4ec530806909ae 0x251408f813f01ae 0x3ac42b403b81aa 0x94465088bf1226)) (q (w 0x2fc418785bd0376 0x27f21fec0d70682 0x93c09d80d514a6 0x3ac0728962884f) (w 0x13de2de88be888f 0xff42238857084e 0x4ec530803b07c6 0x3544a2811f027e))) (q (q (w 0xff60bc84f68077 0x1d7c4d284278422 0x169e1f088c11552 0x1f2c214869d1415) (w 0x14a423e89630062 0x29842d384d709a6 0x47c09f80d70276 0x169e06a88c7128a)) (q (w 0x3222318c1bb00cd 0x215c2d386758006 0x3544a2811f027e 0x2aa418b8a2c8b4f) (w 0x9c4460830f0b3e 0x136423e846d161e 0x111c1f1872309a6 0xec46385a701ca))))) (q (q (q (w 0x298401c811f027e 0x8bc28680d5128a 0x209201cc4430276 0x109426b80cd0b7a) (w 0x2fbc187403b8272 0x169c066841e8b4f 0x2aa401b855f118e 0x1a043a980a314ca)) (q (w 0x8bc45e86a9123e 0x109c28688c10886 0x4e42dc822f0a1a 0x262401d88570126) (w 0x251409d80390132 0x35428683eb14c2 0x3542dc8a60806f 0x230c15684f6884f))) (q (w 0x32b4460885708d2 0xec01b89bf084e 0xe409c80991312 0x3544a28a6107d6) (w 0x1bc50d0276 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(27,6375481358),(43,11677712430),(52,139102919409821),(53,7896138755953513586731),(60,100949106390483070995275783),(93,130869245464505973024653331),(96,4340948188352025082341398958809102),(106,1761375),(136,1094495670428213395),(137,846779545692643467),(157,778286),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(182,194621209362531),(191,10846928735012546469894),(192,10847144907794660253702),(193,10847144912192706764806),(199,1040432131183337622),(201,117661636575318),(202,1035923583082487942),(203,1035927981128999046),(204,1035927981531652230),(218,16712106153),(223,2170465435547780508135207559380998),(227,3416435),(228,13355924648406880313355),(229,1657391190238691376),(230,13208837113167416713254),(237,13872514559911175979064),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(241,42041886271067702530303195123021103275),(247,2515288693821595292415957181939761),(249,18112759891526742782501742838389424141),(294,105564995960976),(295,12885680192),(304,282280554095039643588122443794),(305,2312442300355490579888528234397714),(315,837769598330101906),(316,1089971177462849682),(317,1089973376486105234),(320,921139219441970303187357958226),(324,126034796609696959604080660),(331,73147133372170714242826386),(374,136352328261814),(376,136351858475181),(382,8965964399367460831366),(410,247614002861602096447494873094),(428,7084401006900636123292),(446,14794739153262386675778),(459,12027664488512367419398),(460,6775131975356348764950071230414920),(463,6973639411135840378894),(478,11437499272096421175334),(485,13355929156954645700650),(487,1562782060006162458),(490,12175256455500821782538),(491,136905506611381),(494,1117020816129319062),(501,1433695),(510,7896138755953245151271),(527,42041582025018314052216328232843165832),(531,1925215),(546,1026937277300465809),(547,963870935705796694),(548,1441187618577834009),(555,12470404365078758055954),(556,2312442308819152052944432278290450),(560,990912328840200339),(576,138554371711148),(590,14942407690241069121602),(594,826976288808761382545797021775),(603,1094495120404373705),(632,2515266406971510306941989988876316),(634,8412701696994047139994),(635,117661636542550),(636,2150183021712667094620374800023562),(642,138553297944732),(643,3023201),(648,6288294749438710112992674367979542),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,120410684416142),(661,1859759),(691,13873608934620693921833),(692,13282196222757367775272),(695,1139547611231699154),(697,136355080093896),(698,128108541313192),(699,8744666513181148037259),(716,73450766964291902170104012),(723,76473192009122789901680778),(725,2515288693821595292415957181939756),(728,138554371817676),(729,130307833036972),(730,138554371571884),(767,2535600817311067929355453626384418),(769,13724918087124272185396),(770,13724936101522781667380),(771,13724936103172250435636),(779,136903493353653),(780,1117027414004367540),(781,1135041812513849524),(782,1135043461982617780),(784,14020088512500382638172),(792,7453178238195995861035),(796,869297544769175725),(811,3539038),(812,14351864145614343323654),(813,1445681871819456550),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,9298028306845622304814),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,17115838850114959986196219847254360074),(822,299613832073013721411117850646),(823,864792845495984296),(824,2842939),(825,3547451),(826,117659959222411),(827,3350793),(830,3350799),(831,3481873),(832,3514641),(833,14647165183078376472610),(835,3318039),(837,14794739135668052885538),(838,614054529363309102598229131288),(839,14499591248083033849922),(840,3187043),(841,3187015),(842,139104933011640),(843,3186983),(845,3350823),(847,15503908999),(848,245127845437653925773738852358),(851,2482270),(853,3837283081693209870350),(855,118209782169742),(856,963869287847886934),(857,134156727894099),(858,31131869222131182101413910),(860,1121530463070748872),(862,3547447),(863,113811198787734),(865,3350841),(866,8634112159971199967296),(867,423371354281492506),(873,80273610948675),(879,3547457),(880,3285347),(881,2028448957264014187361744988487686),(882,3318099),(883,14942313105852063088706),(884,80273610948709),(885,1035908187906162790),(886,15052993570294320398402),(887,1089951383434608754),(889,8966176069101918019757),(890,3724368744495445259213762556098501381221564482),(891,12212194965348715659298),(892,3383631),(893,423382350740144142),(894,3514703),(896,3187027),(898,702641815480746012),(899,3449175),(900,3514711),(902,309517352055422027111600873532),(903,3416411),(905,3514715),(906,916177787583101432530488442964),(907,1116972981198831736),(912,4612172458869559615517),(913,986403780672577675),(915,1053922586415644778),(920,2398324453402820681750),(921,3449191),(922,88859922021831174867181574),(924,128107534688406),(925,136905573769398),(926,1094498968963268755),(928,3383659),(930,4612167947572344217617),(936,136355885326525),(939,73146911988719982226849931),(940,3023169),(941,11585118278274758623261),(942,133605361377430),(946,3449203),(952,837771247530205330),(954,1103514964445528253),(955,3449209),(956,69519986937908557633470598),(957,37783396497499936804028481),(958,9003105606939157643476),(960,130307833110700),(961,8412526043962317013138),(962,1035946125889749192),(963,51681409073200),(964,8634062630277010899082),(965,3121246),(966,3440734),(967,3473502),(968,3506270),(969,1441187618846343197),(973,2842718),(974,1950085030084952102),(990,80273610948632),(1006,3948026620722459328591),(1007,13208990254245236981798),(1022,1878064824006098994),(1023,133605092409491),(1025,819735405792378934),(1027,837749804301860922),(1029,968379483135492160),(1030,2028448958775319035842518483009570),(1032,927821796849270862),(1034,14315123807345938333762),(1036,981864992377716826),(1037,8486331036855090684078),(1038,125903880405126),(1040,1053937981860438171),(1048,1135006073687965820),(1050,118208708296839),(1151,133605361377478),(1152,13429788191944845393964),(1154,105564794388529),(1155,1504246261309063238),(1156,183623744045126),(1157,196819561537603),(1158,196819561537571),(1159,14430126151),(1162,76171514204267914326606024),(1163,16644882534),(1164,15436030057),(1165,563001634830286877),(1167,3383599),(1168,3383390),(1169,2891870),(1170,3383611),(1171,126453501706321),(1172,3481959),(1173,1914086473058533414),(1175,14362288214),(1176,100615380738099),(1177,127008022782102),(1178,3022942),(1179,57180913532976),(1180,3023121),(1181,2515288693821595256373964144181282),(1182,11142297321521979711530),(1183,3023151),(1184,1094478076094898346),(1185,175926222979119),(1186,14631485535),(1187,11142315338119512449038),(1188,1753209),(1189,1657391188694999088),(1190,1855549572299366448),(1191,1094477525801844870),(1192,11806479192865622130736),(1193,1135043461982617785),(1194,14020088512500382261301),(1195,1657391190573965353),(1196,1139544858761240749),(1197,837771247731761298),(1198,139104596893867),(1199,2398346977998698528794),(1200,1139547611231568050),(1201,963850593868234838),(1202,3514721),(1203,2892097),(1204,176477925245008),(1205,3481935),(1206,2744623),(1207,3449143),(1208,3383643),(1209,2892123),(1210,3416379),(1211,3121499),(1212,1134987379708313724),(1213,864771402066083904),(1214,2028448957264014187371642338213922),(1215,1121530463137489065),(1216,1139531116141191322),(1218,3481903),(1219,1445681871819423758),(1223,1914089222441615402),(1225,9335151499467107565724),(1227,3383607),(1228,2398324455052759212054),(1230,16980418780),(1231,1035929630799093894),(1232,113809789468811),(1233,423364756406321166),(1234,3547439),(1235,1139536064883155144),(1236,136353804632118),(1237,3416445),(1238,1121529910227468455),(1239,16980418748),(1240,1040449723704950934),(1241,869297544769192109),(1242,133606032556210),(1243,1139516821147631770),(1244,842270997189091467),(1246,120409073827982),(1247,117660227199034),(1248,120410952876179),(1249,864771402401169472),(1250,824241204979908742),(1251,102814740168794),(1252,96217603424395),(1253,102816082477195),(1255,1139547611231699122),(1257,2398346971951317434382),(1258,139104933011688),(1260,990912328639307915),(1261,8929260079443331440723),(1262,1134992872366907451),(1263,8486340029205837258813),(1264,8929061886975671803965),(1265,8929206021953145167936),(1267,9298212941231439749181),(1268,1612355193964904486),(1270,783706608773414958),(1271,16309330130),(1272,869297544702107818),(1273,16711983288),(1274,3481969),(1275,14295900304),(1276,837748699420827695),(1277,1441187618644942865),(1279,120410080493651),(1281,70730241067212230855090314),(1283,8486484158686758821927),(1287,1049465172316979367),(1288,102816753819802),(1291,8633918497494601515146),(1292,2629726),(1294,14698602643),(1295,11142315338119445266446),(1297,9150639008432972570679),(1298,963817603619823671),(1302,1661896989224960060),(1303,4612167954170420625456),(1304,1896046233139953702),(1306,11806880024777732882487),(1307,1135028616293875868),(1308,136343804387383),(1309,623980117333645621126086623388),(1310,9150422825756194070571),(1315,120960977617083),(1322,13208332681418425950255),(1323,73146875104243433853862034),(1324,1711436585663037469),(1326,1630433364417462314),(1328,14362984543),(1329,1441218405574565936),(1330,202317119217681),(1331,139102985822269),(1332,16710967353),(1333,963836846482595895),(1334,986406529451647123),(1336,76473745632148873740386504),(1337,3481963),(1338,599232499111764944048062873734),(1339,1094503367748239538),(1340,11585073225236054728730),(1341,3416427),(1343,1103514963975757970),(1344,139102986403949),(1345,1950091627960090666),(1347,120409074057386),(1349,15369437304),(1354,1139544862049927341),(1356,113809252540462),(1357,1058466323049865370),(1358,1139544860908855483),(1359,1711436585058926652),(1360,8486326530506415587462),(1361,9150449786876590481433),(1362,1090000867967975594),(1363,1094495120404332698),(1364,1657393389530382384),(1365,7084252354570109820987),(1367,936862535503896711),(1368,118208708395143),(1369,968389382498336903),(1370,120410617782426),(1371,120410952851598),(1372,121510465020102),(1373,8485795039221945589799),(1374,16926990832651539952484374),(1375,1630371791766306890),(1376,1116998273120764077),(1377,16616688732438838669006218255830958086),(1378,563008783602286640),(1379,1135044011537268948),(1380,1094477526070509718),(1381,1094477526070542490),(1382,869297544030929050),(1383,7896008195550892179510),(1384,139104060407869),(1385,1139547611231781084),(1387,8043744272225300602907),(1388,9039899997201130422428),(1391,963886330949066886),(1392,73450324125320197769977990),(1393,1139539913039519898),(1394,133605831188693),(1395,1094498968963555482),(1396,136905573867689),(1397,101167352037427),(1398,1094498968359362743),(1399,828762948898046099),(1400,423388948615282714),(1401,486432744583692336),(1402,68725584314442),(1403,8634067138824709456076),(1404,1441220604597829661),(1405,990912328303329419),(1406,120409141239986),(1407,134702725243050),(1408,139104932528309),(1409,1040449725517127830),(1410,1657391190574112809),(1411,1099011914909311159),(1412,202317388111945),(1413,102815746965565),(1414,202317388120143),(1415,8966176068551893532811),(1416,106115490054193),(1417,3407966),(1418,100953238731410043491188815),(1420,563013732344250460),(1421,1139547609687883957),(1422,8966176068551625236614),(1423,423370803921633306),(1424,423369154989801494),(1425,14430126215),(1426,1139544311153000629),(1427,14362722350),(1428,133605831123122),(1429,106115422896285),(1430,193520355475535),(1431,109413756493959),(1432,136904768413865),(1433,202317387915312),(1434,8486331036855090659496),(1435,423371354281426970),(1436,1612355193965133894),(1437,869295345343209638),(1438,950360688727310483),(1439,1103484725191131290),(1440,1121502422369616022),(1441,109416789780675346681192522),(1442,76171477315282266889027794),(1443,6308986960),(1444,1121523863249158325),(1445,1504258906229694538),(1446,127008023134415),(1447,1612380482799722594),(1448,14430027911),(1449,62266099870727869073277062),(1450,127008022913159),(1452,101167352135815),(1453,981897982156300443),(1454,136905573802167),(1455,95667175825457),(1456,1117010361103884343),(1457,127008828481746),(1458,2973790),(1459,1139531665762771132),(1460,8929061902373466046630),(1462,103366643826845),(1463,1012672734756945604285477224482),(1464,124806851911818),(1465,59380607991888),(1466,51681409040432),(1467,282281160218219458583758716934),(1468,1053937981860438159),(1469,104575551798932480008347677),(1470,134156727500883),(1471,14429904967),(1472,8043618171440365387911),(1473,145657470096019569166547312004427082432546),(1474,423388948615217178),(1475,133603012305043),(1476,1139540462862344379),(1477,120960976576539),(1478,563013731404709948),(1479,8929070911221921120426),(1480,128108608544978),(1481,2941275),(1482,51681409073208),(1483,4612208487667383885853),(1484,15680155844453767626766),(1485,106115489988665),(1486,1666466560019808338),(1487,118210788909194),(1488,120960977551547),(1489,118207835914375),(1490,118211392749703),(1492,2535571101611267883558907536539682),(1493,1657393389530579023),(1494,1139544861848600780),(1495,76473745623141674552754376),(1496,136905574121529),(1497,16711614581),(1500,563001634830377008),(1501,468418346074177584),(1502,1035943925054292115),(1504,103366642786331),(1505,118211594076231),(1506,2150183023526277184971203076702218),(1507,14429085767),(1508,139104597016685),(1509,130306826453197),(1510,1139536064882999453),(1511,1711436585663029340),(1512,282280554205729115229634494482),(1513,1089990971021230278),(1514,1139544311555596466),(1515,12322848430735546228806),(1516,67963555842068352477073370509482319890),(1517,1067481768373346442),(1518,100066094661648),(1519,8412701700842472407194),(1520,1094478076094898330),(1521,500916249595990120877827675837286534676546),(1522,14429634631),(1523,1630361895557636173),(1524,13318999609771288756258),(1525,1058466873409224843),(1528,1139516821147566234),(1529,127008022642823),(1530,1089975025887764626),(1531,73146911988722182323912850),(1532,8929066404872709161106),(1533,1058449279075721355),(1534,226503757856816),(1535,8929215044004330766538),(1536,828762947153215635),(1537,11806479223652350386217),(1538,13872496542763484381233),(1539,1053958323832209555),(1540,73148646126798443791212718),(1541,517282369375258673271751436169384236122146),(1542,1058452027854921882),(1543,1657393389329055821),(1544,1657393389329047629),(1545,1666447868389384242),(1546,70730278001249820706291850),(1547,1094477526137757862),(1548,13761721467540317995042),(1549,1121502422705299632),(1550,136904767873081),(1551,9298280542511964815540),(1552,8929061901822569136274),(1553,8929264565456209068167),(1554,13208765036330985783399),(1555,1441220604597854264),(1556,1441220604597854256),(1557,1139547610493149365),(1558,75264192600716640523985070),(1559,1139539913106481325),(1560,1139547609687875765),(1562,8929215044004330766411),(1563,14020088496555651727409),(1564,522480785271013458),(1565,1121529911972421813),(1566,626472924476854018960980017339),(1567,1089990971021189321),(1568,842273746773524627),(1569,968376736504135827),(1570,1612416766616059942),(1571,1139547610359300309),(1573,846779546028163211),(1574,16644489270),(1575,136904701305001),(1576,1139544861915447469),(1578,995415378108162204),(1579,15089887047994768236578),(1580,2434178864865468816033824912195636),(1581,2434178864865468816020628893401122),(1582,63140865398124028221031242143631999042),(1583,133605092679827),(1584,1121529913046393045),(1585,1360181098931675150),(1587,9150404751430072582169),(1588,37782400260714570023657520),(1589,14020088505352482938909),(1590,1058448728715903115),(1591,2398324453952576495638),(1592,1441220608355999797),(1593,14020966716625669070901),(1594,1441187618846318617),(1595,120410617757883),(1596,102816485294234),(1597,120960977551507),(1598,1094478076094881962),(1599,842273196279382070),(1600,1094478076094660755),(1601,981902926401323098),(1602,1121529913046163637),(1603,103366643761299),(1605,11142315338119445094414),(1606,9335079442422691332250),(1607,136904768422005),(1608,1103514961828012178),(1610,1950085030084952078),(1611,9298023808193931870364),(1612,9298023808193931911324),(1614,6899906535768877908119),(1615,968389382498336911),(1616,98416425255046),(1617,8966135548799832473746),(1618,14020088509751536091181),(1620,1094498968963571890),(1621,1094498968963571893),(1623,16616688737389691836617105506075492358),(1624,117657408553041),(1625,73450582456316567458594962),(1626,680119419028553752),(1627,69518621698681120282239015),(1629,14430027931),(1630,9731563584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545692,get4 s2545692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b406a80c114c1 0x318c18a40398276 0x266436a8251123e 0xc5201dc22d0892) (w 0x11b4138830f073e 0xf8c39184d308fa 0xec42b80e5088e 0x21bc08f813f01ae)) (q (w 0x1f2c3f5822d0072 0x23c0a28141049e 0x251453080370f52 0xde286813b01aa) (w 0x17b401cc5bd0a4d 0x9c4187813315b2 0x744269847d08da 0x39422383e30e46))) (q (q (w 0x83201dc11f027e 0xd9c36a891f07fa 0x26643e540c1862e 0x3041878251055b) (w 0x4fc06b803b10ae 0xab201dc35f023e 0x30608f813f01ae 0x1c8c236847d09a5)) (q (w 0x111c13883e3055b 0x31406083fd90ae 0x4fc01d831504a2 0x28bc463403b823e) (w 0x9c418783170682 0x134c26c847d08da 0x39422383e30e46 0x16f453040c1823e)))) (q (q (q (w 0x26cc0ef469d81aa 0x2af412882bb062a 0x19d427b81790d6a 0x1ea422180c110ae) (w 0xfac01d824f028a 0x109c460813b14c2 0x1cc09f80d70a1a 0x3544a2811f006e)) (q (w 0x3062218aa88077 0x5145f887a9118e 0x27d436a8367049e 0xc5c28686bb132e) (w 0xa9c1fe44f78622 0xc5412880c509ee 0x298401d81bb0416 0x143421388c10276))) (q (q (w 0xdc039813f01ae 0xee06a8945023e 0x8bc1168cbd0f51 0xff625888c48417) (w 0xd440ff837105c6 0x50c204850900e2 0x35428681450f96 0x78e0f183fc80e3)) (q (w 0x167c55483291459 0x7742bb81e3118e 0x136423e807100ce 0x111c1f184d709a6) (w 0x26fc4a28a6107d6 0x1fac09d820b0076 0x1ea422187cb0286 0x4fc06a850d028a))))) (q (q (q (q (w 0x1c62bc803700e6 0x2af446282bb0d29 0x22fc28481790cda 0xc421485bd0806) (w 0x14a423e80f308da 0x251453084d709a6 0x4fc06b87cb0286 0x26fc0e2803700e6)) (q (w 0x215c09d820b0076 0x77606a850d00e2 0x29ec0ad85a30b0d 0x94c35182c90cca) (w 0x1ad41068abd04b2 0xf2434e88bf02f2 0x714038885703ba 0x26fc45d88991026))) (q (q (w 0x1dc3e5820b0076 0x14340a287a900ea 0x4fc06b813b01aa 0x29840c9803700e6) (w 0x2b3a038c0d50a1a 0x1bb203ac16f02f2 0x168433480778956 0x29942e885650ac6)) (q (w 0x1d4106891f0ea6 0xc0c1288321064a 0x22ec44c8813060a 0x1d60e284430a1a) (w 0x5e44628b4110ad 0x2994106856102de 0x1d436589f5130a 0x14340e285bd117e)))) (q (q (q (w 0x1c407c81370326 0x5143f587cb0f52 0xec4df8a610286 0x35409d850d0416) (w 0x2494035830280e3 0x1fac18e83670daa 0x251453080f9021a 0x1434105803b137e)) (q (w 0x1c412780d50276 0x157c2ae88be80d7 0x174c0b7851b0a82 0x1d044fa820d0b12) (w 0x1d636a86db123e 0x5220c9c447027d 0x1fc082809f024e 0x197400086790d12))) (q (q (w 0xbfc00c804d016a 0x247c492820d0606 0x12d428783670daa 0x2264409813b128a) (w 0x215a082c24f01aa 0x110c0c980750892 0x1ea41e483e30842 0x231c0a080690f96)) (q (w 0x41418e831f0fd6 0x1ac21388c1038a 0xec4df8071049e 0x143401b80730416) (w 0x4ec06a894514c2 0xee26c84d2806f 0x83417f816f15d5 0x3282035c9a50ce6)))))) (q (q (q (q (q (w 0x1c615b82b301d6 0x83203ac47d08d9 0x6a451d40d582de 0x6540b2810582c6) (w 0x4ee15a82b301d6 0x776129832305fd 0x78e0e2851d0b09 0x19020ffc3bf0755)) (q (w 0x14742ef420b8b3e 0xeae3048b06849f 0x1e0c2d783490c99 0x18ac4ad828b0a6e) (w 0x17ac066862f036a 0x10621f5c6090bda 0x10d43d344098722 0x10e42e944218886))) (q (q (w 0x13de3538212884f 0x268a286c03700ad 0xba43c1457782f2 0x223232ec28b181a) (w 0x3b40ab466d8892 0x256c10183110236 0x81c19e82ea8cf3 0x16dc35c87390cf2)) (q (w 0xa2c3c1895b03a6 0x17ac06681b50c5e 0x19e631585370bda 0x7f42cd8b5b0621) (w 0xfa2344c1d30402 0x19e4102859b00b6 0xdfc2dc84630d12 0x256c0e985b70d72)))) (q (q (q (w 0x6d4317828b0f06 0x14dc2f685eb019a 0x10d420b405b8c56 0x133432e82ea840b) (w 0x3344ad85370516 0x10d411688828cbb 0xc4233cc5cd0b9e 0x166c1018689823e)) (q (w 0xe0402d877d0cba 0x1e0c0e985b70d72 0x18ac4ad828b0a6e 0x17ac066862f036a) (w 0x2a0c32b405b8bda 0x1bba34ec31f0cbb 0x1a8e470800b000e 0x1ad62ce84d91711))) (q (q (w 0x1ade120823d000d 0x1aee120823d0f05 0x201a364c1f703c1 0x1b3e43a800b000e) (w 0x65e11085bf032d 0x1b3a36cc5c115ed 0x46c18846cf801a 0x132423e846e8e53)) (q (w 0x193424186188e5f 0x25ea3a3c6510e87 0x754003874b801a 0x1d2a3aac88b039e) (w 0x1d2e44580070016 0x1d862f68b2912a5 0x1d8e048809712f5 0x1d9e08b811b12f5))))) (q (q (q (q (w 0x1da644683911109 0x30ba3dfc2910619 0x1d0e1a485af0e86 0x2096373823702b5) (w 0x11aa414c349171d 0x101c2d9482d88fa 0x210e327864d1083 0x7ec2d9484592ba)) (q (w 0x21141c184830ca2 0x211e54a864a908b 0x8823dfc28b0f7d 0x1fea426c1af0356) (w 0x17b2465c4df09c2 0x12c43dc49038a56 0x12c43e649118ff2 0x13843f1491391a6))) (q (q (w 0x249637c8416923b 0x19a4496c72d02d9 0x10561e68414928b 0x3a4a9c1450f41) (w 0x260e04b808d0122 0x4fa4c4c21b0629 0x2ada4c5c0ed012e 0x262c0aa84651406)) (q (w 0x26360eb81d5023e 0x12fc1c58b990e21 0x265607789c49323 0xc524cbc18d0571) (w 0x21c4e24999819a 0xc3a4cdc0ef0102 0x328409f49a384f2 0x26fe6508b529377)))) (q (q (q (w 0x27361c1846f0929 0x149a4d1ca111345 0x13b446a49d18b2a 0xc52465c8cb0fda) (w 0x182432649d784f2 0x27ae28e885e93cb 0x21024fec2170f7d 0x2106327864d03ae)) (q (w 0x2df2500c3450619 0xa4c4214a038be6 0x61c0448220940b 0x283c31940898486) (w 0x61e317861b0702 0x68414183f71019 0x190431f85cd03da 0x15842e742438b9e))) (q (q (w 0xdc2504c22d101b 0xf3437d4a0b8682 0xd1432646fb8a26 0x1d942f14a0d8c2a) (w 0x284e1748a0a941f 0x130a50ac6150c95 0x141d44a1b879a 0x2dca510c46f17a6)) (q (w 0xd543274a278b3e 0x28ae0e285849453 0x1942516c96d0421 0xb8c31c4a3389b2) (w 0x28fe17182b29477 0x1e3a520c2c516e9 0x2e12495c51d1256 0x129c3e14a4381fe))))))) (q (q (q (q (q (q (w 0x5fc2a44a4590fa 0x2926171863282ff 0x1f62525c15300e1 0x9ea526c4a10946) (w 0x293e14785e7019a 0x2934497c92f1189 0x294e1e688f694a3 0x296e3e484a3114d)) (q (w 0xdc252fc28f0565 0xefc3c24a618432 0x128c3ea4a6f8922 0x2a0e25187d694fb) (w 0xdc2530c29514c1 0x2712542c23d06a2 0x3bc357811b022e 0x2a36073813e9513))) (q (q (w 0x2a3e24883bf0c65 0x3941378989027d 0x2a463198a509313 0x2a4e29d85370c55) (w 0x2a5626c84d11195 0x2a5e26c8a810ba1 0x10d442a4aad8ea6 0x1dd62418774956f)) (q (w 0x111a397c0cb0e5d 0x343c1444781de 0x265e07889968f07 0x64a252c5130949) (w 0x54435041938d5e 0x1d0e0b487428d43 0x116255ec9ef1689 0xe1c623445986ee)))) (q (q (q (w 0x2b560028c22959f 0x1b6256dc53318b1 0x14c45d446d98b76 0x2bae2858c6895bb) (w 0x19aa2ffc5310bfd 0x143c102466b8296 0x143e2878b2c840b 0x1f723abc0090ead)) (q (w 0xc743c347dd8a26 0x2cb61788638962f 0x2d0603184cb07d9 0x17b2367c8750d9d) (w 0x30825a2cb290c3a 0x2f242e84b57831a 0x1b26364822096b7 0x20ca5b5c4d909a1))) (q (q (w 0x7c44be48338b76 0x2df628e854896e7 0xdc25c0c0031701 0x5143cf4b8585e2) (w 0x514221879e9733 0xb741a68370974f 0x2ed616e83709753 0x231a577c0e515dd)) (q (w 0x12525dbc7eb0e42 0x32413d4bbf819a 0x9ec00281949793 0x2fbe1d4849697db) (w 0x2f22611c029056d 0x2f2609f82b5051e 0x32619c0e502a9 0x158447e4aef95de))))) (q (q (q (q (w 0x2fa42b44c4791e2 0x31262ac85ec97d3 0x65400280eb14ad 0x1c40c6815294af) (w 0x23ac2b088f498a7 0x2c00686ea98b3 0x318e120823d0d6e 0x1c005800d0e2d)) (q (w 0x3946004c6591ca 0x31a6072813e9803 0x1312644c5c11169 0x11fc24a4c93879a) (w 0xf161e280449937 0xc3a653c2a90619 0x20841874cad8186 0xcec0b489f11043))) (q (q (w 0x32f613887609973 0x15722eec4510bb9 0x17d44744cbf8abe 0x1a8a474c8e511c2) (w 0x3438b89790bea 0x23a647480070016 0x1be2d8806f040d 0x28a103cca70441)) (q (w 0x340ac45b19272 0x14d629a80070016 0x54a49cc2650f05 0x33060058ca7801a) (w 0x186a661c23d0c71 0x138c4694cc588fe 0x8541b84cc78ff2 0x1b4210ac33b13e2)))) (q (q (q (w 0x9041b849f18d16 0x15843134cc985d2 0x333623185ea9997 0x3332667c4631645) (w 0xf943914cd18be6 0xc441a3893899a7 0x30c18a4cd5862a 0x305c01782b499af)) (q (w 0x24e415a4cd984e2 0x1bb2017c02f0312 0x5a45024cdb98ae 0x74c4a08742940b) (w 0x1e0430c4743867a 0x18ba3c0c8430e8e 0xac6114cdd8c26 0xe761ce84289847))) (q (q (w 0x186e13882650c35 0x1d1a517c439145d 0x135a66fc7810402 0x3a415a4ce18792) (w 0xadc0c5893899c7 0x280c3214ce5856a 0x15b43194a038982 0xba43164ce785d2)) (q (w 0x33ae12d82a299d3 0x18b467482e70a69 0xb7c172853499d3 0x33be2c681de99db) (w 0x2c1a678c345061d 0x1945534b3f967e 0xbac3174cf380c2 0x121c0768cb499eb)))))) (q (q (q (q (q (w 0x39407587bc996b 0x2c00687bc99ef 0x33e63e880070fa2 0x1c9a67dcc070bdd) (w 0x2374006800b000e 0x33f60e78c8691bb 0x33fe006800702a9 0xb8c17085351689)) (q (w 0x2c00388109a03 0x2152456c8ad001a 0x18b2681c8af02f2 0xd041864d058c12) (w 0x34261a0864c9a0f 0x2182685c07b1165 0x2062686c84f038a 0x1baa687c70509c2))) (q (q (w 0x2364005800d000e 0x1a8e00686a29a23 0x25b6107896d082d 0x23ba3cec79d0cad) (w 0x23fa689c86502f2 0xf8c53743bf877e 0x17bc2a880c502ae 0x120c5728ccf11fe)) (q (w 0x1d7455383bf0712 0x345623184d1156a 0x844106804f195d 0x345e1368bd4995f) (w 0xa9a68cc22d06cd 0x167c5154d1b84b2 0x2dd61638b749a3b 0x347e19e81d11281)))) (q (q (q (w 0x77a690c2710bdd 0x2b02691c52b0b2a 0x10e45624ac182d2 0xf3e1e784c29a4b) (w 0x2dba693c4e50dcd 0x10ec6074b6f865a 0x34a662b876e981f 0x189c25482870c0a)) (q (w 0x30dc5a34d2b86ca 0x13a427286ec986f 0xa1469486029a5b 0x13a62748d269a53) (w 0x2512693c5d516d1 0x60a300c5f50c02 0x60e106820f0032 0x240200ec01d0301))) (q (q (w 0x174c2e7843b03d6 0xb2c16086688303 0x29043e542c18b52 0x198434b81828597) (w 0x16a616a8adc8307 0x16aa697c9390565 0x2cf42f845ab87f6 0x29cc2c24b3d84e6)) (q (w 0x34ce26f85189a63 0xcfc54f84ed0fd5 0x34c43c7433f862e 0x3e435f4d358b3e) (w 0x35c07c813e9a6f 0x17c4594846a9a73 0x13b421b8b469a77 0x1c3c5014d3d8fd6))))) (q (q (q (q (w 0xb9c3174a039356 0x110c699460d8c1a 0x110c2768b469a67 0x50c3f54d3f806e) (w 0x1ea469f87ea9a83 0x23026a1c1450286 0x35162dd84430e8a 0xdc3e582c51729)) (q (w 0x221418f8b9590ae 0xc7c51a4d4790de 0x351a6a4c6570dbe 0xd5c3584d479a86) (w 0x16745194d4b86aa 0x27d44b285d10a32 0x2c82519c6db0dba 0x68c31342f985f2))) (q (q (w 0x35362708b7a8347 0x19826a7c4750c0d 0x16fc45f46978d2e 0x80c1ac4d518a3a) (w 0x304e2f98c1286b3 0x18244814d5389a2 0x1ea411c8a409aab 0x2c7a6abc141006e)) (q (w 0x355c3e54d598206 0x17426abc88510ae 0xdc32b4d5b8886 0x35541ac8ad29abb) (w 0x1fac18e8b9486b3 0x2e56442886f1aae 0x1b546aac0371241 0x354c3274d5786ca)))) (q (q (q (w 0x1e3407c8ad70eca 0x18243274ad78d8e 0x357e12d86c69aa7 0x2c6a6b0c3250cc1) (w 0x90411e86b1069a 0x358e2218b469637 0xa9a6b2c4e1168d 0x16fc06d88bf02fa)) (q (w 0x29e407e80fb0cce 0x1a5437688c304b6 0x25bc25784ab09d6 0x2c4c3c68b4712ea) (w 0x110c40988bb1132 0xba40a287cb0f52 0xd441a986b10fd6 0x2926b3c317069a))) (q (q (w 0x13ac0968321104a 0x3d433f84af0956 0x2c843c78b4715ae 0x1fac40988bb1132) (w 0x354c461825b0886 0x1ea435887cb03ca 0x33240a182bb05ce 0xdc6b38371028a)) (q (w 0x2e544978b1b10ae 0x2964378d47118e 0x1ea2096c3510d61 0x136401b81451ac6) (w 0x2965ca80a50cff 0x3522412c22d1771 0x231c42b886f006e 0x167c2e74ad7910a)))))))) (q (q (q (q (q (q (q (w 0x351e29085489637 0x2b5e56b8d43118d 0x230232ec1c50cb9 0x94432e4d498b6e) (w 0x146c1f589cf1182 0x1824316855f0a92 0x215c3c6873302f2 0x35a611682109acf)) (q (w 0x35ae2af82bb1a09 0x8326b6c1c51a91 0x353c2f14d6f845a 0x1dbc28f8d4f8bbe) (w 0x198433486911ae3 0x35d629283ea9ae7 0x115c33281c31ab1 0x177c2f185f70166))) (q (q (w 0x115e3728b13038e 0xb2e01b822d0595 0x22e42c384fb1501 0x1ea22fbc10300aa) (w 0x1cc69c46e5828a 0x4b61a6812c9503 0x177a69cc65d1a91 0x1cac0ad851f0bf2)) (q (w 0x273c2d785269a93 0x4b4358825113ca 0xaec17382e90542 0x1af40bc853d1ace) (w 0x1b926acc8570cae 0x2a041088d67845e 0x230c12d8a79054e 0x25d44d286bd1ab2)))) (q (q (q (w 0x215c0bc8b130cae 0x4b42b68ce894f3 0x16744f2412d86a2 0x182428d812d1456) (w 0xe0c5728bae825b 0x269c3274ce98702 0x9dc682834d0ad6 0x33a4066877d12b6)) (q (w 0x1b2c539812d0bd6 0x182445e825105fe 0x2b5c6ba88c1038a 0x1b2e052883d10de) (w 0x1b2c4e78b650259 0x29e445f8d751182 0x20f456b8037172a 0x1b2e497886f014a))) (q (q (w 0x1b2c461825b1a71 0x215c4378a79117e 0x24bc052883d006e 0x832365cb9515ae) (w 0x84a53cc1ed037a 0x1ac25b2cb1f1502 0x157c68282e705d2 0xfac2d7851b0a92)) (q (w 0x356606682769a73 0x16cc4e785eb02d2 0x1ccc69c85270b67 0x27946a984070f1a) (w 0xdc56b8a510c12 0x14f43658317172a 0x29441e885702f2 0x195c4d28b649a73))))) (q (q (q (q (w 0x1af45b083bc96cb 0x1a4c1cb4d778cae 0x60421a843f0e9a 0xb6a0c0c54b0ba6) (w 0x1a2c65786c101b2 0x84400b81810aca 0x714588828302f2 0xef415382bb16ca)) (q (w 0x1af4399875314f2 0x195c3c68921134a 0x230c12d8d770c3e 0x22ec44c81791a72) (w 0x20f442b886f1026 0xdc56b8637014a 0x1b2c18b8b9506be 0x2b0c2f981a28303))) (q (q (w 0x16242ce80510c9a 0x12c407141a39456 0x1cac16dc68701c7 0x16dc46081a302da) (w 0x88c5cd82a5002e 0x96417b8213041a 0xc5c40988bb1132 0x1ddc35e8b1314f6)) (q (w 0x195c4d28a790f1a 0x60445f8d77118a 0x20f401b8b950d96 0x2b5c4378857014a) (w 0x68c5b082a08347 0xdc32b86bd10ae 0x28ac0288b768347 0x7b40f889470b0e)))) (q (q (q (w 0x1b062f98c048d0f 0x1674028864d128e 0x1a440b68a2b0b12 0x23043438ac30cc2) (w 0x96417b829d0b6e 0x204c45d889904a6 0x5c40bb88bf062e 0x1b0432646878baa)) (q (w 0x1faa360ca2b0b3a 0x1b022fbc0fd0bee 0x2bc4a38667125a 0x204c44c82a31502) (w 0xce2360c3170bee 0x1b0219cc6d101f6 0x2c7c2db88c114d6 0x26945898a7b117e))) (q (q (w 0x1e343bb86570d7a 0x22fc3438d6d0baa 0x195c4d28b1314f6 0x1a1e0bb878d0eee) (w 0x83c0f682db1a91 0x204c45d8a81015e 0x195c4d28b13038e 0xbe216dc25b163e)) (q (w 0x2c7c2bc82db14d6 0x1a1407142db84b6 0x226467580af0002 0x29ac32b86bd1026) (w 0x2c7c16d88c10bee 0x96c5898a7b062e 0x17e433440019186 0x2cc28f85e10e5a)))))) (q (q (q (q (q (w 0x2c4c0e38d4908ae 0x2bc5b08b20815f 0x70c0de8d490cca 0x230c12d8001038a) (w 0x68c0bb81710d0e 0x22644628b13038e 0x215c43788131176 0xdc56b80a5107a)) (q (w 0x2302000c1810d96 0x230c6ba89cf025a 0x2be42b825104b6 0x2304203812d0b65) (w 0x35d430489e51aa6 0xc5c052883d10de 0x45ca8ad70d96 0x35c2071c181117e))) (q (q (w 0x5c03f412d8e5a 0x8442e984350886 0x19f433481a1034a 0x2d940e281c3025a) (w 0x29e415082a70506 0x2c4c0e388131176 0x1d4c32b86bd134a 0x359c10740179242)) (q (w 0xc946a041a39502 0xb6e40988bb0cd2 0x173c192c3b50ad1 0x115e0f681f10ba2) (w 0x115c34583390d41 0x1dbc0968d4f0bee 0xbe414182db0e7e 0x204c45d8b1f0346)))) (q (q (q (w 0xc5c1af863710ae 0x195c4d281c70c3e 0x29ec05789210ea6 0x33aa096c8bf1626) (w 0x1cb433382830166 0xa1c2ef85e10a3e 0x7140e181bd1ae6 0x5c0bb8171025a)) (q (w 0x1af405780e31186 0x2c4c32b8a7b038e 0x21bc40988bb1132 0x1b2c01b863710ae) (w 0x20f40c0861f117e 0x2e5456b8001014a 0x221451288568003 0x16dc291855c802f))) (q (q (w 0x2be3b082b4814b 0x38e347870b0965 0x2ee2096c1c505fd 0x2d45e84181806e) (w 0x1faa05ac30305fe 0x209441e41a38282 0x167c0a08bb685b7 0x229c46087a9086a)) (q (w 0xdc2e085bb1a8a 0xdc16d886f118e 0x34d216dc86f118e 0xb6c44242f98a3a) (w 0x18bc147818685b7 0xa4c148864c8607 0x115e28e85e28673 0xda2259c3170f0d))))) (q (q (q (q (w 0x5bc3ef451f9a56 0x1e34399800116d2 0xa34421455d917e 0x250a2b4c1690c2a) (w 0x9a45ea45b39432 0x189c23c86048bef 0x181611687868bf3 0x19a412f876f1a9d)) (q (w 0x8340cf80510cd6 0x26141b48589128e 0x1e3c36a8a7b038e 0x230c28e89211626) (w 0x71440988bb1132 0x354c27d877c80a3 0x14433ec60919d2 0xc6c18e83190fd6))) (q (q (w 0x22f445f85270f0e 0x2304116861f0c6e 0x1a1630a884280a3 0x1622343c561126d) (w 0x1a8628e8b1314f6 0xc5c4908aad168d 0x229c11684350f0e 0x1b062dd85b9107a)) (q (w 0x1d4c2ae861516b5 0x1a5446189211aa2 0x12cc51983690576 0x1a545b444b3886a) (w 0x352c1aa82e5030a 0x18542ae43558002 0x230c317855d9aa2 0x13641b283590576)))) (q (q (q (w 0x23044908b470daa 0xd5418b84350b7e 0x1b0452885c1114e 0xd5616d8885006e) (w 0x193c15d855d1185 0x1b5426c83651aa6 0x19f21acc921168e 0x2c24376455d917a)) (q (w 0x2f9c3288c570b3a 0x29ec26c84770632 0x2c4c5a383590ea6 0x226446189211aa2) (w 0x22fc43788131176 0xd946b58b0c86b3 0x1c9438f86df13ea 0x13643f5850f063a))) (q (q (w 0x27946a9855d0b3a 0x10d4259835506b2 0x14ac2df85c1114e 0xdc36088c110de) (w 0xd5644282db14a2 0xdc1aa86051079 0x21ba1acc317110a 0x3545b4405180a2)) (q (w 0x193c30a86a701ab 0x269406a44b3845a 0x143c2b587251856 0x1a5425984d9179a) (w 0x250c18e82bb0fd6 0x8b421a8a3306ce 0xd6402885bd114e 0x29441aa883d038a))))))) (q (q (q (q (q (q (w 0x21bc45e86c11182 0xb6c44280370002 0xa3414882b280a3 0xb6e0c28b6881ab) (w 0xd72089c1d50225 0xd56187831503ee 0x1fa219bc9f1066d 0xe4452a43598666)) (q (w 0x179c2f4805a8967 0x18e40fa8acc80b7 0x4cc097830e8abb 0x19f6241861a8c73) (w 0x2e32353c4a30f89 0x319c3e046c189be 0x2a8c3e246cb9472 0x2c67f46d19472))) (q (q (w 0x1d36304877c8e17 0xb54168832f02b5 0xcbe116894306ce 0x1a8a3b0c8210619) (w 0x136456846a391c2 0x1942c88bda8efb 0x1f7e1168b328b23 0x2086441807b0f45)) (q (w 0x24b63ef85070a1d 0x24de28785071619 0x27c63db84df0f55 0x259e28789671285) (w 0x139e27584e70dd9 0xddc44d87dd113d 0x5e451684089467 0x22a407f87e8945b)))) (q (q (q (w 0x29ae0c58b689473 0xda40b782bb056d 0xfc42614a798422 0x13745898b470e1e) (w 0x2a8e0ac8d3a9503 0x2ab6005893919e1 0x1e0a56bcb6f1a59 0x13744be4b11851e)) (q (w 0x28f651e88f49667 0x27925adc0030751 0x2b6a1abc5af06ae 0x8b45ba4b61876a) (w 0x2dde142864096cb 0x2b1230dc61b0c5d 0x6440ac4b95886a 0xe442a64b9b8a4e))) (q (q (w 0x2f46136830e976f 0x1ac25edc59f1161 0x343824c058686 0x1942615c00b000e) (w 0x137c4674c6789f6 0x40c3324caf91ee 0x112c26a41018202 0x113622686e28207)) (q (w 0x18fa26ac4e10fc9 0x7d438546e392ee 0x33a60bc8b7c92ef 0x231a67fc3410f01) (w 0x23d2695c7a91a7a 0x21f269cc8eb1996 0x14d269ec8771996 0x23d26a2c351069a))))) (q (q (q (q (w 0x31926a4c87d038a 0x210a6a5c351069a 0x92a6a8c169069a 0x1e9a6b5c16502d2) (w 0x5bc0dc4d6d845e 0x35de276850e9ae3 0x22d26bcc3e502b9 0x21f26bdc7c90962)) (q (w 0x12c43ca4d7d8962 0x14646bd84370f6a 0x36063858d069aff 0x23f26c1c9af1272) (w 0x1f0a6c2c7db0962 0x13b43fc4d7d9afa 0x1fa427688b69b0f 0xe761f6839c9b13))) (q (q (w 0x362e6bf84df1b09 0x36363ed84a3118d 0x1ee26c3cd8711f9 0x6c45244d779aee) (w 0x146421a8d7a9b1f 0x1f4a491c9231b23 0x1ec3d54d938946 0x8bc1084d959152)) (q (w 0xc426cac7ab1b2a 0x3545b44d978216 0x22dc5ed86449b33 0x366e545878297b7) (w 0x12626cec783139d 0x1554524455b8ab6 0x2d726d0ca3f1b3f 0x36862e18da1149e)))) (q (q (q (w 0x244a5c8cb911491 0x1e0c6804d8b9b16 0x293c3164da385ba 0xad415b8495035a) (w 0x340616e8d009b4b 0xb8c65e85590a4d 0x369e13882b51592 0x36a645984370f65)) (q (w 0x31926d5c1c50f39 0x71447b4dad8962 0x10fc03b4daf90fe 0x28f417c40778876) (w 0x23f447c88ef11ea 0x30840198a7485f3 0x125424b8db1977a 0x29ae0b28a6a9b67))) (q (q (w 0x1edc3d0859f03c5 0x32e20f1c7b10f66 0x2fcc4e24cb984ca 0xc4413781d117e7) (w 0xe0460f4db5861e 0x2cd41328a490aea 0x10dc4924c1f85c6 0xe8c24b49258e32)) (q (w 0x1e0c0038aa09b6f 0x2c0038ca69b73 0x25664ac8842994f 0x2e7a628c35118a1) (w 0xada5cfc003074a 0x6b452b4dbb9266 0x2924317861516d2 0x36f648e887094af)))))) (q (q (q (q (q (w 0x24e230ccc9b0c31 0x282c15a82b70352 0x36e264dc341135e 0x149c65e4db985c2) (w 0x8041254dbf8de6 0x35ac14a8c1a9b83 0x361c6b187b49b87 0x8bc49a84269ac7)) (q (w 0x27cc0c38b689b8b 0x29962b08a649b8f 0x2fb659a8bed16d1 0x23b447585f50415) (w 0x167c58c420b91e2 0x32e42ac8b449633 0x37262db8271182e 0x135a3f8c7f11855))) (q (q (w 0x1ed251bc4d3146e 0x4940c94c2b9ab6 0x118c0ca80031846 0x121c0778495056e) (w 0xf8c5254d5b970e 0x361427689109b97 0x35fe49087191afe 0xc5c1b882230ba5)) (q (w 0x1c6c4fa89ab0c86 0x4dc54a85190e3e 0x155415982b7149e 0x17cc6c68a910abe) (w 0x37346d08b909b9b 0x16dc2de84210c5e 0x1e5a5c8c2090286 0x29f44604da18886)))) (q (q (q (w 0x29440778dba9b9b 0x36946ad4b919722 0x128c6bb4d5b81de 0x36344908d2b0e32) (w 0x1f0c251886e9a57 0x356c6958a5a9aef 0x8245c881430b72 0x34ae0a185b91afe)) (q (w 0x36826adc2090b85 0x1faa5cbc517172e 0x13b46d2c7b90946 0x18bc2f98b97168e) (w 0x6525cbcd8d1aee 0x18bc5278ab3020a 0x356c5cb80ef056e 0x8240a1813b04d2))) (q (q (w 0x1e72082cd2b1722 0x2e5e3db8daf045e 0x244c6a686710eb5 0x244424a844b08c6) (w 0xadc0b78b971afa 0x9440828a5101de 0x2e4410481430276 0x128c3e641059a56)) (q (w 0x35ac14683708ce3 0x1e5209dcdc70276 0x245c4fa84b114ca 0x4ec5cbc78f1ac6) (w 0x50c08282090b6e 0x29cc53281e29a57 0xbe43c7891713ea 0x50c6958b910276))))) (q (q (q (q (w 0x4160a28209020a 0x4ee525819100e1 0x170a0f1c5b91afd 0x57c6d14b918132) (w 0x35fa40ec81d05c2 0x41417181430b7a 0x4141718143172e 0x342c3d94105828a)) (q (w 0x2d061ff8b40972f 0x24120dbc1b70789 0x14dc68a43c58412 0x236646c8c629a17) (w 0x2812204c5150811 0x144c20a45158522 0x28162858d4c882b 0x2cfa631c0c51959))) (q (q (w 0x142c6994b3f84ca 0x2fa62978be8995b 0x18024c4c1171311 0x9d467d460182a2) (w 0x16ae29885aa99f7 0x61a561c14f1585 0x27cc181418793e6 0x144e2898a1a8607)) (q (w 0x852300c5330c01 0x142c360421585ba 0x1b0621b84168a17 0xab250dc4370811) (w 0x26b460b4d1580be 0x26b6138830f067a 0x26b46e489d11689 0x4dc18783150676)))) (q (q (q (w 0x369a4d6c271056a 0xdac379830f026e 0x26b613889ad1a02 0x27466738d9f1a5d) (w 0x35e4695c2ad1495 0x34bc4658b469a5f 0x34aa697c5b90842 0x17cc5c64d2b9b96)) (q (w 0x232c6c68b8d8d72 0x39469785c31a56 0x306c15b831701d6 0x307c6c781ad0ae2) (w 0x2a4c524855d13a2 0x4144d681450286 0x167c52c49d18412 0x237441888e90fe2))) (q (q (w 0x20c64e88a508fe3 0x55a474c0eb1865 0x308c2e1826f0126 0xe0c60a49d1856a) (w 0x29263c4846d08fa 0xad415b830314a1 0x8240828137135a 0x45c08d813b1062)) (q (w 0x2942418c1051062 0x20c641889ad85c6 0x274252cc00b0275 0x50c56687f10316) (w 0x99438d89ab056e 0x9bc611815300ba 0x1abc07782b7056a 0x364401d8d8a93a3))))))))) (q (q (q (q (q (q (q (q (w 0x54c049805f13a2 0xadc0a286af1846 0xee07782b504de 0x3bc09c8ab11511) (w 0x101c26989cc93a3 0xec6068aa50b6a 0x308c0a9805d00be 0xad413789d10d5e)) (q (w 0x61a01dc0ef056e 0xadc132803b1b3e 0x271201dc0ef056a 0x1741378db51722) (w 0x3bc188830f16f2 0x2e4610485b58d5e 0xc240378dad19f1 0x45c4e889cd0572))) (q (q (w 0x3bc5c8811f0236 0xb7417081450286 0x78c1b582e306de 0x50c0a2803b05c6) (w 0xee41881050412 0xc3c0c881171039 0xb8c19e8d1f1b7e 0x9c456482b51a02)) (q (w 0x41441880ef0076 0x33fc2c687468077 0x2fc418781f504ca 0x33fa037c03b0682) (w 0xd0465c87470402 0x1eac2708796820b 0x4143a18c9a83c7 0x282c104806f026e)))) (q (q (q (w 0x6c4319406f8076 0x2fc42ae870b020b 0x20765058341135e 0x4ec5528aaf0b85) (w 0x140c1ff840302ae 0x8040fa865119ba 0x45c64d82b7056a 0x207409b811f0236)) (q (w 0x824505806f1ad6 0x5140a1803b0682 0x20760fd870a80df 0x3602037c9ad00dd) (w 0x29ac52b48318f06 0x2bbc52c49ad85c6 0x35dc6d58dcc939b 0x27341a883710446))) (q (q (w 0x27cc5b48bed02de 0x1bc52889ad05c6 0x2ed21a8c2090076 0x295a4d6c34d1ad6) (w 0x5144d683510b6e 0x2944171806f0412 0x162c293406f8076 0x2944171869486a3)) (q (w 0x77a037c03b00de 0x1cbc24a49cd83ea 0x3bc30c864f0b6a 0x170a2dac341135a) (w 0x45c4e28191173e 0x2b244a0830f00c2 0x3bc1a085b504e2 0x2c0c4df45b5828a))))) (q (q (q (q (w 0x9ec00480c9019a 0x28144b98d908c33 0x26c2397c91309c2 0x12546d88ad50c32) (w 0x5144d680ef092e 0x82401d806f0b6a 0x26c63cd8a048c33 0x125422584631226)) (q (w 0x16d430c89111afa 0x1bc077803b0412 0x36e464d45b58286 0x18661a089af0e86) (w 0x26b42da85b71b66 0xec03780ef028a 0x299446947438412 0x35f252bc8cd0f56))) (q (q (w 0x125422589110e5e 0x16dc30c87430eba 0x8244d685b50b72 0x50c03780ef0076) (w 0x27442ae45b5828a 0x157607782b71936 0x3343578c9f137d 0x9ec00280090192)) (q (w 0x3bc17182b50aba 0xb8c34a8145135a 0x1bc01d82090b6a 0x2fc40fd8cfe8077) (w 0x23ca037c3410e8e 0x2914437455d8b72 0x18662cf880c8b6b 0x255c4aa852d1289)))) (q (q (q (w 0x2332397c59f1a3a 0xd6a3a1c7f301fe 0x9bc0ab435b8286 0x4e404b830b10df) (w 0x25160e782070122 0x25565a28215182d 0x15a4abcb4f0565 0x8419a49ad8076)) (q (w 0x8bc3d740218a92 0x9940c287f0866b 0x291666182b5056e 0xdbc1b589450fe1) (w 0x50c52282dd05c2 0x2944490877f01de 0x186446e47f1935a 0x8f4120822311b2))) (q (q (w 0x32f413889548c33 0x26b42dd85270fe2 0x198c49a86188fe3 0x86461046198412) (w 0x1864528826701de 0x3bc15a42678fe2 0x29444d682670c33 0x1ed46928c8884cf)) (q (w 0x91413388fd11ea 0x152a133c9ad0446 0x5bc15780cd1786 0x9ee1468b6904f6) (w 0x1e3439985610c32 0xc5c490877f0416 0x1ccc13d89568417 0x23c4623851d0f1a)))))) (q (q (q (q (q (w 0x25f213dc8fb11ee 0x5bc2a485650ac6 0x17ec5f381c11b32 0x190432285850bfa) (w 0x14743bf892914e6 0x23d4490878f0b3e 0x228c47188ef10fa 0x9ec10588f91056)) (q (w 0x29443f88371062e 0x12c43eb420b84ce 0x1dcc31385f504cf 0x2dfc59c427b9242) (w 0x9ec47d88f70a3a 0x1e343998a510ac2 0x9ee48b820b0576 0x2f9c23d85fd12f9))) (q (q (w 0xa361948c6b0c82 0x56c38085fd0e29 0x2d1c5f384e9102a 0x1ed465684430956) (w 0x158c14687f9028e 0x238c451882b0aca 0x1c640f2851d0b3e 0x1e3c53989210efe)) (q (w 0x32220a3cb13038e 0x51c5138547081e 0x14744948a730b06 0xbe4632878f0b3e) (w 0x23bc3ec887d11ea 0xb8413d88f911fa 0x2944243820b05ba 0x232c54f41478fe2)))) (q (q (q (w 0x17cc6668143062e 0x88c1b883170c82 0x82e528859f101a 0x1f5213dc2690c31) (w 0x3614105828d8962 0x149c49087530efe 0xc9c035420b828e 0x2362035c1c50e5e)) (q (w 0x88c035805704f6 0x2332035c81f0baa 0x19042f98ccd09be 0x1ac1b88317153e) (w 0x24844fa8a730efe 0x23ac3c7859f0cae 0x294410588f110ee 0x1ae0a387f10a4e))) (q (q (w 0x2442105c7f11af9 0x167c0a188cb18d6 0x1dfc31385f3199a 0x294410589210ee6) (w 0x1ac15d81470a4e 0x245c6c2828d0ac2 0x19046688cc680d7 0x50c3fc832918d6)) (q (w 0x21f452889210efe 0x1ac47e88f50b3e 0x1ae3f88527028e 0x26b20a3c45d0f09) (w 0xb6a035c06b0b76 0x8f41b8420b82ca 0x16fc4d6427b869e 0x133a035c06b05b7))))) (q (q (q (q (w 0x2b9455e42f988c6 0x103e170820a869f 0x1bc40e8139040d 0x282c5da82e10e8e) (w 0xac2037c341135e 0x24e46788215026e 0xdbc11e824119be 0x1ac1a089af00de)) (q (w 0x1be4d685bb135a 0x8740e78b3b1b05 0x9c44a0852717aa 0xd044d6806f0b76) (w 0x1284632406f80d6 0x51421042e18d62 0x1f5c61287d486df 0x27a22fdc0ef092e))) (q (q (w 0x17ea331c38b02de 0x1e3439984b10ac2 0x26b452885bb122e 0x1dac275837c8bf7) (w 0x12ac2578281168e 0x1fe43ec844b0886 0x5140a184950f6a 0x71c47188a301de)) (q (w 0x23e447a851d1626 0x16ec31b85fb11de 0x17ee03589ad14a2 0x8ec2be807902fd) (w 0x1ab43138567016a 0x1b9c2f983170d32 0x16842d1864b0ca2 0x2c3426c85d30b3a)))) (q (q (q (w 0x1f3c6bd8d91086a 0x1ccc4fa890b0faa 0x1bf44b286730eee 0x1e4432b878d0f1e) (w 0x12c425484ad0f86 0x16ec104835f0536 0x158403585c10baa 0x1aec0dc878280f3)) (q (w 0xea454283bf0782 0x27bc24a82ab055e 0x118c6548ccf11fe 0x1fe205acc5f0bee) (w 0x234c21a8d650286 0x1e62e08079116a 0x5fe28789730a25 0x1e211dc0ff09c2))) (q (q (w 0x17ec2e08917016a 0x29442dd852700de 0x1ae16d806b135a 0x1c2a037c26f19c5) (w 0x167c6154079839e 0x76a05ac8fd11ea 0x36143b987d70ac2 0x76e49084b1122e)) (q (w 0x102216dc0e91381 0x47426943bf886a 0x262415843c187c6 0x2bfa158c26f01ca) (w 0x32f45a28c17043a 0x876138852b1206 0x2c3c2938b3f1689 0x1de4564440984e2))))))) (q (q (q (q (q (q (w 0xf8c2e1457d84e2 0xa0c2d445fb87ca 0x17d430281db0ef6 0x1eec3e387d70f8a) (w 0x12a42568d851232 0x16a603580570962 0x1f3c3ea859f0485 0x245c6c2890b121a)) (q (w 0x189431184b10952 0x76c3a9877f0e66 0x16a20edc9210f1a 0x2a820edc1db0b76) (w 0x76c138821d01de 0x31c462b41db94a2 0x1b5460786ed1772 0x1f143c7892113ea))) (q (q (w 0x24643e787bb0f8e 0x12a42568d7d1b0a 0x76e03581db0962 0x876411889f15b9) (w 0x90e15c80cd1841 0x16a613787791881 0x134a34cc4b10f89 0x1945838d3b0c8e)) (q (w 0x2c3c18783150a4e 0xc441a48aac8d5b 0xc5467887548ef3 0x1dee04681488eab) (w 0x2ab2356c2710d59 0x1ab23bcc77903a2 0x167432946ad8012 0x1f4c16b85b28ca7)))) (q (q (q (w 0xe6c4c083888b67 0xc3c13781548737 0x42c38247cf8622 0x196c1b347f1822e) (w 0xb442988b728cb7 0x10ec485890d05aa 0x253439989431412 0x1e3430286d50ea6)) (q (w 0x23662b0822d1242 0x236246ec06b0d31 0x8b4343843f0952 0x15c46e85b300ae) (w 0x128424a80508b67 0x237606187bc91b3 0x242e08c84471389 0x24448cc6af14a1))) (q (q (w 0x138428749358b66 0x175415d851e928b 0x5bc2968c21056e 0x158448689e91672) (w 0x1f944d888868a3f 0x1ccc28f494d90d2 0x24843c686d50ee6 0x112c1c5894d122e)) (q (w 0x14407788d9092e 0x46c084811d0942 0x76c31b800900d6 0x11742f7451f926a) (w 0x1284621888488bb 0x25ec1378755030a 0xaec0378a4a8eab 0x1f2c3e7831706ca))))) (q (q (q (q (w 0x1b543aa84a10962 0x90a3aac06b1242 0x317c46c84970cc6 0x12c402887bd01d2) (w 0x245c3c687330942 0x76c03587550cc7 0xc520edc51f0b66 0x55418a45b384de)) (q (w 0x584179475582ae 0x271246cca4b02ba 0x221a46ec4b111ba 0x45c46e44d589aa) (w 0x147c33181db0a3e 0xd2c3e741db80d6 0x221c64988828a3f 0xf243184663911e))) (q (q (w 0x22d455f8585010a 0x1b42cf8b950a3a 0x1fe45fd80b511ea 0x246c3a98a7b062e) (w 0x23e44908b130c0a 0x8b447788fd0812 0x353c2d18c1880db 0x23e447a851d0b0a)) (q (w 0x94413881bb03b2 0x250c18783110506 0x1b5453d81c7062e 0x20ac4908b130c0a) (w 0x18dc3bc819b11c6 0x212c47788e500da 0x181418b87ce80db 0x23f2036c84b00da)))) (q (q (q (w 0x158c59940b5904a 0x2d1c0cdc4770aca 0x24843a984430ba6 0x18c60a087b48813) (w 0x20ac46984098812 0xc6418d88e31146 0x21f458b87f90c0a 0x212c0358893045a)) (q (w 0x16242a2879c91bb 0x22d447a8a3d1212 0x134c1e483e307ca 0x29ec3fc88dd09f6) (w 0x1e445898b170dfa 0x1ac449884b045a 0x212c47780b510fa 0x1ac449806d10fa))) (q (q (w 0x20ac20440b583b6 0xc6418d88e31146 0x21f458b87f90c0a 0x1ac449884b045a) (w 0x23d451e86a08813 0x23145a588b507c2 0x4441e4846511f2 0x234c27d8c7b09a2)) (q (w 0x1bf43fc88fd0812 0x8b43c88b17104a 0x21f403588931096 0x23bc03680b50e2e) (w 0x1b603581db1126 0x6143bc8cd51b0d 0x22d4041850f0442 0x88c11c85c10f6a)))))) (q (q (q (q (q (w 0xc5c49087870e32 0x1ac44988e50622 0x20e03681d503b6 0xc5c1b282bb0561) (w 0x224c49086d50f9e 0x76c041871700d6 0x9f466d408380da 0x2a04363843f08e6)) (q (w 0x3fc6b28a0506ca 0x248436a831d162e 0x30da05ac7910e26 0x1dfc5dc831f09be) (w 0x25448c41119242 0x66c2e9409580da 0x25445a84350a1e 0x20ac3c3831b0632))) (q (q (w 0x1ac44988e31146 0x23bc49087530e32 0x76c469808310fa 0x25411c8630812b) (w 0x20ac46980b50ff2 0x1ac44988e31146 0x2560ed808310fa 0x1420cdc5c100d9)) (q (w 0xf2402f8b4b0d5e 0xd921f0c4d909a6 0xf84287440996ee 0x1bf404a819b116a) (w 0x1ac49087910e32 0x20e0ed808311de 0x1afa04ac0910d5d 0x9cc39e419b81ca)))) (q (q (q (w 0x22d421a8b1487c3 0x3a43c886fd0336 0x1b4041871714a2 0x20e08d806d83b6) (w 0x234c05a81090ff1 0x21f447188a31056 0x224c0368083023a 0x1c5a041c1db00d6)) (q (w 0x1b40ed8083022e 0x2d408387f88337 0x21f447188a31056 0x1c5c035889311a6) (w 0x76c0cd806d0106 0x76c04187170232 0x28644fd406d80da 0x11bc1c08bee8107))) (q (q (w 0x53c0a885e28337 0x76e2288456829f 0x4fa22bc4e10fe5 0x24ac44746318ef6) (w 0x1252350c88d1122 0x24156419b8336 0x1afe34487cf00ca 0x169a363cc4b0f9d)) (q (w 0x1da4441473d82ae 0x225427687e48ed3 0x121c08e890a8ef7 0x32406585f08f9f) (w 0x1a2402e86ae9097 0x114c22648dd8d7e 0xd944988300889b 0x2682229c6dd0d9a))))) (q (q (q (q (w 0x3bc24a46cd823a 0x1176307845c9217 0x169a48cc84d05e5 0x24d6090893184de) (w 0xab600481230559 0x11824a6c3df099d 0x47457d44618232 0x250c116898692ab)) (q (w 0x25364a68af692af 0x2a24138811b1371 0x26061f182ac92fb 0xc5210ec59f0439) (w 0x39c3ff4987931a 0x26b633a813e9313 0x2a7a4d8c11d17d5 0xe945a849b98666))) (q (q (w 0x6d433785ec9383 0xbac4f9466f8c5e 0x231a0b3c16b02ce 0x5ae3f588c11372) (w 0xa222a9c553092d 0x2eea068c0d104a6 0x26409f4253845a 0x23924dcc0ed0513)) (q (w 0x1b4442848e59526 0x22dc28988d493d3 0x2a7c46749ef91ee 0xb4014849693f7) (w 0x1abc24b83a91433 0xdc28c4a3d81de 0x296601b879a948b 0xdc07f8329079d)))) (q (q (q (w 0xbec54f43cf879a 0x1c4c3bf85870a26 0x1e3c3c8892114e6 0xbee1e680370b3e) (w 0x27ee443831f13f5 0x3282535c07b12d9 0xe042804a8981da 0x249428c4aad86fe)) (q (w 0x146601b843700f6 0x13de01b817909ed 0x10b42188c7315b5 0x2d1c36f89ab08f2) (w 0xdc32b8b130a16 0x142e28d834e8863 0x2496441831f17b5 0x1c3217dc2fb111d))) (q (q (w 0x1e2c4fd470d806e 0x23d42568c0a8f17 0x167c32285311046 0x28cc17d831f0c8a) (w 0x2c4c36f89ab124a 0x10524fdc0370cae 0x13644fd4ad58716 0x1e2e01b84d90f16)) (q (w 0x1e2c4fdc1430a09 0x2b6e25685fe8f17 0x243456d4aef903e 0x12fc1ba8aef0ac2) (w 0x243601b87850896 0x190c4868c030d31 0x1c3c32b86df0c8a 0x1e343998b131356)))))))) (q (q (q (q (q (q (q (w 0x18ec2b34657806e 0x12b458684a915ba 0x22044468561086a 0xc7c19188091106) (w 0x24843a987730cae 0xdc0884323806e 0x2ab42db83231126 0x9da088c78b09b2)) (q (w 0x50c088427788ce 0xa0c31341118a0a 0x6742ff8add0c86 0x205434885210a92) (w 0x2c3425685d30952 0x1dcc3998c11086a 0x24843c689ab0ea6 0x15e42ea84d91626))) (q (q (w 0x22a440b88c91136 0x1e2c2db88cd0ac2 0x44601b811111a6 0xbec18f85d50861) (w 0x2c4c4d589251466 0xdc088861f09b2 0xdc5c642fb8b6e 0xc7c28788828647)) (q (w 0x11f428083850646 0x1e444b284d90f0a 0xdc08882fb155a 0xbee2df80568223) (w 0xc8e2cf86e30a25 0x442218ca930d71 0x15442f5411193f6 0xb9c13b45678c56)))) (q (q (q (w 0x2d7431785eb0bda 0x17fe2b3849084ef 0x2d1a321c9650a1d 0x1a4626c8657806e) (w 0x44445486b9886a 0x44435c88b68223 0x1ace35987dc8223 0x2afa35cc4351151)) (q (w 0x3bc65146e3879a 0x21423c5c989092a 0x243601b89e91642 0x3bc0928b5b092d) (w 0xa3447a4125947a 0xdc491428d8fba 0x22a450287e89247 0x27ee26c8922924b))) (q (q (w 0x17c2519c0371b21 0x28f624a8ca3018a 0x174a56dc37f18a9 0x15842548b0d03de) (w 0x1f9c3f984ad086a 0x2dec49287f90fde 0x24843c887530e26 0x3bc2a941ef806e)) (q (w 0x264c14882ea8aa7 0x1a542a9895b08ba 0x262430481b50c56 0x4944ad85ec88bb) (w 0x18244c4845d0a4e 0x27ec17a8adb0d2a 0x119c3b841258222 0x1ce42938a6f0bda))))) (q (q (q (q (w 0xbd40928bcd0ad6 0x18243158a930d2a 0xce2092c11113f6 0x3bc1f582eb0b16) (w 0x2b6c218445d8e72 0x162e2db85538c12 0x4942c5845d1799 0x18ac0da8a930d2a)) (q (w 0x49608889fb0c12 0x117624885570f15 0x1e123b8c1430249 0x1e6c492445d88ba) (w 0xa34489478b806e 0x136422e844b0f16 0x11763b88adb05ea 0x51452b893f1b29))) (q (q (w 0x7bc42c88cd02f2 0x112c23e850307de 0x136456d85b70f0a 0x16ec02b85790c6e) (w 0xdc088812508ba 0x49403581250286 0x2ae41c441ef806e 0x149c203856b0aa2)) (q (w 0x14d46a28c5113ca 0x18ac0da827705ce 0x7bc30486951526 0x44608882f5024a) (w 0x2d0a092c359116d 0x2c643ee8a7b0be6 0x15f20f7c3cd1626 0x7ba1accac91562)))) (q (q (q (w 0x155c1a741ef806e 0x10e4535434f8922 0xf1444787a3079a 0x25f44e2445d806e) (w 0x5e43cf450381de 0x73c3c145518f5e 0x44c17e477184da 0xc443b8830e85fb)) (q (w 0x1e2e4a78a168ee3 0x125424b844b1321 0x3c4564479b806e 0x43c0aa47dd8322) (w 0x1fbe4a08be100c2 0x1b8c31f8b050c01 0x25c44fa8a730efe 0x1c3425f83310e22))) (q (q (w 0x180601b859f079a 0x1d4c3bf86211755 0x1b8a310c59f0e82 0x180422586210a16) (w 0x21e443f886910fa 0x142e29e84d910da 0x142c1a785e90c71 0x35ea1a7c1110a0a)) (q (w 0x2b9455e844b051a 0x1d22146c4d9069e 0x554186434f8c86 0x44c17e894f021e) (w 0x21fc1a786e2821f 0x1062089c86d10f2 0x2db217ec037086a 0x146c0898b630bd2)))))) (q (q (q (q (q (w 0x44e26c81110a0a 0x9c4676818b0565 0x14140998112869f 0x142e2cf892c8227) (w 0x21e443f886900ae 0x1122300c03710da 0x5043e4842112d2 0x20ec4418855006e)) (q (w 0x18843ee87ee8c43 0x35c2310c4d90266 0x26941b4820d0576 0x108452287250dbe) (w 0x74422e870b0ada 0xf14021894f0376 0x5041878311049a 0x321401b80570216))) (q (q (w 0xe1426c86010c42 0x2b9428081330d3e 0xa3455685bf0226 0x20fa021c5050222) (w 0x233c2cf85bf125a 0x10c45488d5110e 0x10e282814309b2 0x12fc38889f51755)) (q (w 0x21f443b83cd0ac2 0x1364436887910fe 0x42c5d14057806e 0x936085898a8227) (w 0x43e1268133021d 0x141455e844b00ae 0x10c2938ae50222 0x15e48980430b86)))) (q (q (q (w 0x21b443c84d903dd 0x7540aa41ef90fe 0x44408781ee851b 0x43e02185c30a0a) (w 0x289c4d5856318b9 0x167c464889b1626 0x14041f78037086a 0x187c57285d509b2)) (q (w 0x233446788d51152 0x10c2938057021e 0x15e0888d7c8087 0x44a087c47d0f09) (w 0x16545a241139432 0x7be18783150686 0x17a42cd81131639 0xffc085878503de))) (q (q (w 0x14140878501080e 0x10c2db8aad00ae 0xd0e22487da83df 0x21b41f7c4d90a1d) (w 0xdc08889210e32 0x764089815488bb 0x10c423385e50b36 0xb144b341138f0a)) (q (w 0x7bc08985048b37 0x140422e83ff080e 0x10c55685b7021e 0x30ec0da8cf48087) (w 0x1aca089c47d0906 0xbea0f7c8790a4e 0x136434a82bb12ce 0x18240f7803710d2))))) (q (q (q (q (w 0x21c402184d91afa 0x9da17dc11110da 0x13640f7862b0a9e 0x10c304886d10e2) (w 0x7be17d80570222 0xce42af859d126d 0x2ba429a86950c56 0x13642a98bcd06ae)) (q (w 0x35d41f5860910ea 0x44443681ef00ae 0xdc3c641ef8086 0xce601b8b7484ef) (w 0xd0442189591659 0x11766aa8718880f 0x1a52280c03715e1 0x1cec4c94505835e))) (q (q (w 0x27ec0f781130c12 0x14d46ce41138086 0x10c423e85fe8bcb 0x44c1a08adb1326) (w 0x10c4fd860903de 0x15ac293866e8227 0x14d22ffc6090c56 0xfac2d7858f0f7e)) (q (w 0x182434a8ae90bfe 0x17fe1a589af179a 0xb9c40e812f17e1 0x2f3434a8ae90bfe) (w 0x13f41a58c3d135e 0x27ec304811309fe 0x2502089c04303de 0x140a0f7cbe100c2)))) (q (q (q (w 0x13f608980570fba 0x265c3a881ef11b1 0x13f429385c3160e 0x317c089805704e2) (w 0x3bc1ac44fd8226 0x13fe1a486f286b3 0x13f42db85bb06b1 0x44a02bc11300ae)) (q (w 0x15e01b805700d6 0x10c02b858b05f5 0x2ba41eb86ce86b3 0x21d43048357179a) (w 0x44c08882fb06b2 0x14d2088c04300ae 0x7bc1a28349069e 0x119c1d587dd02b2))) (q (q (w 0x1a5217dc6091a42 0xbec29384ff19da 0x16ec29342fb8756 0xbec5ae8110869f) (w 0x10c08980570c12 0x1e140878a208087 0xdc26140578086 0x44601b84c0821f)) (q (w 0x1232089c037097d 0xdc26242fb806e 0xd6601b841686af 0x106a1ebc0370831) (w 0xdc48d4417806e 0x106e01b8b208833 0x1e42246c0371625 0xdc3c744bf806e))))))) (q (q (q (q (q (w 0xe6601b83988983 0x2c7a261c03717b1 0xdc5eb44c5806e 0x140e01b8b1489fb) (w 0x1bd22c5c0370e41 0xdc34e45ff806e 0x188601b8a428c03 0x24aa31cc037144d)) (q (w 0xdc61c463f806e 0x1a7601b8a408cdf 0x3492359c03712d9 0xdc69a46f3806e) (w 0x197601b865c8deb 0x2092386c0371589 0xdc3c34721806e 0x1d4601b8a028e83))) (q (q (w 0x1e723c3c0371ac9 0xdc2bb478d806e 0x1e3e01b8a2c8aef 0x2cda3c8c0371501) (w 0xdc58b479d806e 0x1fbe01b8b648fbb 0x357a302c0370c09 0xdc01d481d806e)) (q (w 0x209601b8b188077 0x1b0241dc0371b89 0xdc6c546c1806e 0x1ae01b806a907f) (w 0x20a036c03700d9 0xdc3504083806e 0x198e01b86628d43 0x2d2343c0370d0d)))) (q (q (q (w 0x3e41ab4037806e 0x21d615a8862816b 0xd230bc2e70c2d 0xca40964035808e) (w 0x225444787e510d2 0x246e1c882fa808f 0x282c1a082e7171d 0xb9c4d780789243)) (q (w 0x282c1a08a131242 0x12ac25786ec80f3 0x24de2df850c9257 0x1ace1e681c50d65) (w 0x24fe16f8a5f0c5d 0x1d4c52283fb0ba1 0x2e921fdc43b0e32 0x99c47c495981e2))) (q (q (w 0x10b426e8a4484cf 0x25b622180a292d3 0x7540918c9d0441 0x1ce639c85749313) (w 0x83208ac11519a9 0x2dbc2044991833e 0x1252204cd2d0cd2 0x6945f44a03977a)) (q (w 0x60e4c881829443 0x264636f89a514f1 0x1232513c11b18d9 0x7142624a2d9356) (w 0x290e1998d189483 0xda41b2819d16dd 0x29ae1378cd694bf 0x48453cc0c70f11))))) (q (q (q (q (w 0xd7409984d29503 0x9c429386ad1a76 0x16dc44746ad97c2 0x10a42dc8b40955b) (w 0x3b44e882b69563 0x32640b1819693a3 0x11442804197992e 0x2af622883569573)) (q (w 0x14321f4c3ff07d1 0x1cec3274ac58422 0x2bbe3df8b8e8e77 0x2142578c3490621) (w 0x27a257dc7c501ba 0xd2c6a946cb8d96 0x2c162dd850c93d3 0x18aa547c2bb151d))) (q (q (w 0x1944eb4b1394de 0x32409f49d78012 0x24002809d1542 0x35545fe4b1581ca) (w 0x2c6608d8778962f 0xbea58ec4510221 0x269c2304b1f88a2 0x19d44d044618712)) (q (w 0x140758c208ceb 0x2cb63b282769643 0x35543a94b338bbe 0x174259dc5d3166f) (w 0x27d44a54b3f8472 0x1d425a1c4c1162e 0x1c2417d475189c6 0x2d3e5168640968f)))) (q (q (q (w 0x12325adc22d162d 0x25ac26047fd8ffa 0x263e4c784c096bb 0x2d225b1c3471809) (w 0xd244f24b498522 0x2d962ce859f118e 0x2dce0b281690491 0x138446389e90fd5)) (q (w 0x1ac24f4c4d909be 0x167c5b288c7141a 0xb9c1b84b658b3a 0x2dde53984c096eb) (w 0xc3403085bf03bd 0x14941368169061e 0x2d22030c001190a 0x464280610a9e))) (q (w 0xaf42778c5a80c3 0x8d457c816b0c82 0x35543a086df0efe 0xd243f588c71aba) (w 0x1ac45b18b6503ca 0x187c2ea88131176 0xcf444288c1062e 0x16b82c6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,963875885588070457),(14,10847144907794660253719),(16,487301631484064890391735115939970007236679),(23,68915671629080378624761991),(26,495235863741076722881387413639),(27,30226503095060458000105501),(28,15705333967),(29,12953509935),(33,1094496220117393614),(35,6369300608055669179713394143805487),(40,117660630597718),(43,8486497689285240144072),(45,9187573052623585460403),(48,75264598429079662849597526),(52,139102919409821),(53,16644579511),(54,136354878382214),(55,968376736571383955),(56,101167352037514),(58,1089992620221554834),(59,1837523628984909849),(60,626472924439766858985140256943),(65,35737886384145),(68,788223404620783751),(74,968374536943911051),(82,1089998668676251814),(87,76171477315281164491440278),(90,1558330689328922698),(93,130869245464505973024653331),(96,1657393389530120209),(104,8458052024947925037261734990290969),(106,103916131229862),(113,297135835747199956538173702168),(128,122407096840672632358789126),(129,990912328102002771),(130,136901547139241),(135,1558296054712582170),(136,1558296054712647706),(137,1558296054712647754),(138,68916852234211894783967389),(146,9298086840439994327101),(150,11585037196439035723823),(157,1040432681274458250),(163,8966153565948933161160),(167,203417369329699),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(179,136904567161014),(181,41377150573759816790662897207110975543),(182,194621209362531),(191,481935743771074586),(192,68723839295536),(193,411078048925822023393198867443441444667426),(195,76171514204267911373553831),(199,1040432131183337622),(201,824243403734728790),(202,1035923583082487942),(203,41874576557865098696580131602163679366),(204,1035927981531652230),(205,599232500292500697545736077446),(209,117657475661852),(218,16712106153),(219,15637487750),(223,2170465435547780508135207559380998),(227,3416435),(228,13355924648406880313355),(229,1657391190238691376),(230,13208837113167416713254),(237,111829881547431942942285874),(238,11585118260682304167978),(239,1053937981860438154),(240,1053944578930204810),(241,981870490338172944),(247,1094478076094898315),(249,18112759891526742782501742838389424141),(255,1049465171377447046),(258,183623744045070),(259,465521978879489530049099808910),(261,8929061902373466005673),(266,7121285486199667286183),(270,70726772624412777812230184),(285,481935193209790493),(289,8929174493463661822102),(294,968376735967191175),(295,13651113095330943262770),(297,468418346074177583),(304,282280554095039643588122443794),(305,2312442300355490579888528234397714),(307,16644980850),(315,420),(316,1089971177462849682),(317,869295894897729693),(320,921139219441970303187357958226),(324,113809789468807),(326,842269349062525062),(331,73147133372170714242826386),(342,8929210537655118815371),(344,842274297670394003),(352,1012672735531907035205695103010),(357,963817603619807279),(365,120410953146515),(368,1117010367413059752),(374,136352328261814),(376,136351858475181),(380,1094495670428688586),(381,1540278906820018198),(382,183623744012302),(385,76171514204267911373545639),(401,37783211989518006096617498),(402,13282196222757367849000),(407,1000352270272718893990199705629),(410,1035907085977919535),(411,2515266397298923014271456770277404),(412,66524816007216),(415,940899114509532887178367819862),(417,11807051182454293848111),(423,15436898479),(424,15906685155),(426,76169411027718040785748122),(427,1558295504352788506),(428,1504246261309063182),(429,9298028311794029068460),(439,13826007121),(446,14794739153262386675778),(459,12027664488512367419398),(460,827042477460455760500823244872),(461,626466576730762747728709083290),(462,4746623651983399795855580090941575),(463,6973639411135840378894),(469,9335174031210079281335),(478,11437499272096421175334),(479,1504258906229694478),(480,120960977592459),(482,105562780344367),(485,13355929156954645700650),(487,309517351981630540618521722909),(490,12175256455500821782538),(491,1504246261309030414),(494,1117020816129319062),(496,1094498968963309715),(500,995415378242396298),(501,9335174031210683580598),(503,23624130639),(509,27649482800),(510,136353803845657),(515,76473708774692820130160822),(516,4237577169921855380117642524838988004265885730),(519,8929093428670369226921),(522,12322906976431257542726),(523,1504245711217672206),(524,68723839205405),(525,30790016974870),(527,42041582025018314052216328232843165832),(528,13825605713),(531,1657381842778980369),(536,136905574105288),(546,1026937277300465809),(547,100615448510550),(548,1441187618577834009),(550,19109680895795185690677187267669344262),(553,129361814882671981649944602),(555,1035913683048046683),(556,282280555275775397087943393298),(558,353),(560,9335079442422288679059),(576,138554371711148),(582,416),(590,14942407690241069121602),(594,100949254004974105169363023),(601,108202661326189092844003375),(603,1094495120404373705),(607,428),(608,424),(609,8296332496021207130562548075782162),(610,32438948806682),(618,981890282352779328),(627,15052993575241854238749),(628,14942425704639981224002),(632,2515266406971510306941989988876316),(634,8412701696994047139994),(635,463901001343385614),(636,2150183021712667094620374800023562),(638,1504253408134668358),(639,9335147005211651268781),(640,50583642456090),(641,12323393399830327459919),(642,1139547611231297705),(643,3023201),(645,4612167954170353557551),(646,1425454),(647,23623073871),(648,6288294749438710112992674367979542),(649,12765628834750780792858),(650,139103925903541),(652,414374601393823761),(655,76471457997153916479946886),(656,194621209395299),(657,16242262243),(659,15705358563),(660,120410684416142),(661,1859759),(666,124806650757288),(680,8486322008206566809616),(681,76473745663675170777940124),(685,1040449725516800150),(686,133054799429738),(691,9187577560622601748679),(692,1139547610627350707),(695,1139547611231699154),(697,136355080093896),(698,128108541313192),(699,463901001410535438),(702,73450729886136376067539078),(709,563009332418404381),(712,130305953980587),(716,73450766964291902170104012),(717,3394556729670939041817),(723,76473192009122789901680778),(724,69520134534379144305860742),(725,307042076882487431396084695084),(728,13614057440757258764296),(729,842273747041992851),(730,136353804664890),(750,13651113095330339184727),(754,76473745663674068514472104),(763,1139544311555612853),(764,931043344219167655751412285492),(765,1035948324442980491),(767,454634856505781752285016908601761049657410),(768,562985691509047338),(769,13724918087124272185396),(770,4362567727),(771,13724936103172250435636),(774,136905506693301),(779,136903493427381),(780,118209849516210),(781,76171514069136283052466355),(782,1135043461982617780),(784,414381198463688733),(792,864787346192810134),(796,68726658236496),(799,517972787932479526),(801,28790456399),(809,1139544860908814445),(811,753744),(812,14351864145614343323654),(813,2398346971951317467174),(814,481918149437308975),(815,14647012050793696149510),(816,14315123789751604543522),(817,856725237389638869256136818714),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,2089335797133173826439968242941962),(822,96722551936191447609761817),(823,63779392733266),(824,14630469719),(825,3547451),(826,963884131925835915),(827,3350793),(828,13577731485333833187375),(830,9298262516566905512115),(831,121510397747286),(832,3514641),(833,14647165183078376472610),(834,9335174026259726770348),(835,66527366348848),(836,120409141239978),(837,14794739135668052885538),(838,614054529363309102598229131288),(839,14499591248083033849922),(840,1810512),(841,3187015),(842,139104933011640),(843,10884029392041627942946),(844,12885893184),(845,3350823),(846,35737819283481),(847,15503908999),(848,73148646198845033249505318),(849,1089970077414260850),(851,12885614656),(853,3837283081693209870350),(854,22199165617246654666798821398578661615708828483723),(855,118209782169742),(856,963869287847886934),(857,264946674421302480245042307086),(858,1139516821147066461),(859,8412584591307564245127),(860,119860592590929),(861,68915892971992665942253714),(862,3547447),(863,599229175598801197092744413318),(864,1504245711217238030),(865,3350841),(866,8634112159971199967296),(867,6936818045462168944774),(868,579413066993516285054074077322),(869,136352328237113),(870,120410416005259),(871,837768498281513018),(872,136352327213111),(873,80273610948675),(876,990912328639283375),(879,3547457),(880,3285347),(881,13356005718149586182223),(882,117660696887312),(883,14942313105852063088706),(884,80273610948709),(885,1035908187906162790),(886,15052993570294320398402),(887,1089951383434608754),(889,563008782595391505),(890,68726658187306),(891,12212194965348715659298),(892,3383631),(893,481935193277063182),(894,3514703),(896,3187027),(898,702641815480746012),(899,3449175),(900,3514711),(901,1026919682631098536),(902,68726658039856),(903,3416411),(905,3514715),(906,916177787583101432530488442964),(907,1116972981198831736),(912,68723839295535),(913,986403780672577675),(915,1053922586415644778),(916,103366643761291),(919,4237642543515028428393852107909265964690407458),(920,2398324453402820681750),(921,3449191),(922,88859922021831174867181574),(924,1049465171444301974),(925,1139547611298758838),(926,626468388938715869480406302854),(928,4362567728),(929,8486484144393913065499),(930,4612167947572344217617),(931,9335169527061367193780),(933,864790096045736000),(934,76473745663672971553325268),(936,1032515441575152628214060523546),(938,842257802512646278),(939,8929066404873044705419),(940,3023169),(941,11585118278274758623261),(942,133605361377430),(944,8633923006042299809964),(945,864787345521631296),(946,3449203),(947,864793943195304000),(948,8486466157489234174016),(952,73450656103665879947215002),(954,134706416558269),(955,3449209),(956,76472970648196653763477643),(957,1135012669683376192),(958,139104059367485),(960,76473708765685620539818156),(961,1026919683100868776),(962,1035946125889749192),(963,6107562013),(964,8634062630277010899082),(965,73450877460084016599351430),(966,26391433527334),(967,255041945181199821217651351566),(968,6107537434),(969,1441187618846343197),(973,64985297241889629805297678),(974,32989308600346),(990,80273610948632),(991,102816753819818),(999,986406528176316550),(1006,35738087718941),(1007,1657384041802375215),(1015,66524816007215),(1016,842258351731556380),(1022,63779392602162),(1023,133605092409491),(1025,819735405792378934),(1027,837749804301860922),(1029,968379483135492160),(1030,1657391190574424112),(1032,927821796849270862),(1034,14315123807345938333762),(1036,981864992377716826),(1037,8486331036855090684078),(1038,517946946456313882),(1040,7600923328665922953231),(1042,68727262240860),(1044,76473487157030168680571050),(1046,995415378779332754),(1048,76472970675220451356410024),(1049,129204830519342),(1050,118208708296839),(1053,57179906629649),(1055,12987642871351694966928),(1056,76473560948512811589664939),(1057,1139544861848338604),(1058,1139539362880913579),(1059,139104597278893),(1061,133605830647955),(1062,833262149740863630),(1079,842273747645841542),(1082,8929052891873461289014),(1110,927840490828922958),(1125,138553096110173),(1132,9150449852303505703046),(1134,599229174639565999459250823302),(1138,1876088),(1140,100616790794378),(1151,133605361377478),(1152,13429788191944845393964),(1153,134156727500975),(1154,105564794388529),(1155,1504246261309063238),(1156,183623744045126),(1157,14430126263),(1158,9150449851748246241302),(1159,14430126151),(1160,16644276252),(1161,16644784218),(1162,76171514204267914326606024),(1163,16644882534),(1164,74960485199096212155089038),(1165,12618036865013211848726),(1166,837755298839748666),(1167,3383599),(1168,626472924439766858985140256938),(1169,16644685916),(1170,104580127104908851625443387),(1171,126453501706321),(1172,3481959),(1173,1837523628649365529),(1174,486439342593024047),(1175,16644751446),(1176,626468388938756412872705859722),(1177,127008022782102),(1178,626468390119366052937771147402),(1179,1892398),(1180,8412557571359201657000),(1181,2515288693821595256373964144181282),(1182,11142297321521979711530),(1183,136901480063142),(1184,1094478076094898346),(1185,175926222979119),(1186,193520154042397),(1187,11142315338119512449038),(1188,1753209),(1189,1657391188694999088),(1190,8634067138824709456011),(1191,1094477525801844870),(1192,11806479192865622130736),(1193,106115354804240),(1194,120960977576075),(1195,292764765259087886),(1196,118211393020039),(1197,837771247731761298),(1198,139104596893867),(1199,2398346977998698528794),(1200,1139547611231568050),(1201,963850593868234838),(1202,3514721),(1203,414374600789917743),(1204,193520154042445),(1205,3481935),(1206,1225005488064806920),(1207,3449143),(1208,3383643),(1209,2892123),(1210,3416379),(1211,1026919682966642856),(1212,1134987379708313724),(1213,864771402066083904),(1214,8966085996559346000006),(1215,1121530463137489065),(1216,8929210537655454359691),(1217,96217066496016),(1218,3481903),(1219,8080642281020952273050),(1220,542274261241364605049249054859),(1221,118209245298823),(1222,986406528444915883),(1223,59380809154602),(1224,130872972157190267312922638),(1225,9335151499467107565724),(1226,968374534997622918),(1227,968374537145409671),(1228,950362337122140307),(1229,968374534997680271),(1230,16980418780),(1231,1035929630799093894),(1232,113809789468811),(1233,73146948904731627220058258),(1234,3547439),(1235,1139536064883155144),(1236,136353804632118),(1237,3416445),(1238,963870386151342219),(1239,16980418748),(1240,129207382007947),(1241,869297544769192109),(1242,133606032556210),(1243,1139516821147631770),(1244,118211392782471),(1245,806229005225246854),(1246,120409073827982),(1247,62266284428242797739458694),(1248,14430101639),(1249,864771402401169472),(1250,824241204979908742),(1251,102814740168794),(1252,96217603424395),(1253,102816082477195),(1254,1053939631262097546),(1255,1139547611231699122),(1256,7932942225992777425031),(1257,2398346971951317434382),(1258,139104933011688),(1259,73147502307052189104947339),(1260,990912328639307915),(1261,8929260079443331440723),(1262,1134992872366907451),(1263,8486340029205837258813),(1264,8929061886975671803965),(1265,8929206021953145167936),(1266,1139547611231781052),(1267,9298212941231439749181),(1268,75264598352503619803897942),(1269,8486321992267675230262),(1270,783706608773414958),(1271,856730678146176996341057290266),(1272,1135026962529230864),(1273,16711983288),(1274,3481969),(1275,14295900304),(1276,837748699420827695),(1277,16644808910),(1278,842274847292006575),(1279,120410080493651),(1280,1139513522210095274),(1281,8486470648443270512787),(1282,1558295504352665629),(1283,8486484158686758821927),(1284,13577348633185682464815),(1285,1139516821147680944),(1286,1139547610761617589),(1287,1896078671618916402),(1288,102816753819802),(1289,9335174003719671251113),(1290,1139547610761887925),(1291,8633918497494601515146),(1292,14429577351),(1293,12322888959833657188366),(1294,14698602643),(1295,11142315338119445266446),(1296,297137347494716231541116469282),(1297,9150639008432972570679),(1298,963817603619823671),(1299,129205167079563),(1300,1139544860908757149),(1301,13355929156955920621615),(1302,381),(1303,37782879880563536007921681),(1304,1896046233139953702),(1305,193530691174492),(1306,11806880024777732882487),(1307,9298145413631751454874),(1308,8043708243427744768027),(1309,9187347846252058771629),(1310,8966135551550222188726),(1311,1121502422369714342),(1312,481917599077490714),(1313,1441220604597755933),(1314,23623073872),(1315,120960977617083),(1316,599233709255209296722970951818),(1317,828762946549137542),(1318,2031703),(1319,134704335896755),(1320,2031830),(1321,9298212923638247186507),(1322,13208332681418425950255),(1323,111230326025554214737625135),(1324,347),(1325,14362984526),(1326,1630433364417462314),(1327,1012731670813146649329471381538),(1328,9039773892012980691111),(1329,1441218405574565936),(1330,1657391190238421009),(1331,139102985822269),(1332,16710967353),(1333,842273747041968275),(1334,986406529451647123),(1335,1049465171444646094),(1336,76473745632148873740386504),(1337,3481963),(1338,599232499111764944048062873734),(1339,1094503367748239538),(1340,70730241049186287272222858),(1341,3416427),(1342,15704342615),(1343,1103514963975757970),(1344,70730241049204429214081162),(1345,16241279063),(1346,1139516820946280621),(1347,120409074057386),(1348,118209513709706),(1349,15369437304),(1350,118207835955342),(1351,1121514518809747513),(1352,15571009720),(1353,2040037),(1354,1135022565288525917),(1355,13577943152316289515568),(1356,113809252540462),(1357,1058466323049865370),(1358,1139544860908855483),(1359,1711436585058926652),(1360,8486326530506415587462),(1361,73450287285873046319087750),(1362,1090000867967975594),(1363,1094495120404332698),(1364,1657393389530382384),(1365,7084252354570109820987),(1366,127006478778432),(1367,936862535503896711),(1368,8154397743114857177230),(1369,968389382498336903),(1370,120410617782426),(1371,113261912137782),(1372,517964540790104090),(1373,8485795039221945589799),(1374,12765664862997775466522),(1375,1630371791766306890),(1376,136352328261805),(1377,2028404386284037923462673126735878),(1378,1360182748199043086),(1379,1135044011537268948),(1380,1094477526070509718),(1381,1094477526070542490),(1382,869297544030929050),(1383,139104932905173),(1384,139104060407869),(1385,1139547611231781084),(1386,12323321316393806856271),(1387,2535548816574497813508442351271970),(1388,9039899997201130422428),(1389,121510666248348),(1390,309517956149306867213540851746),(1391,963886330949066886),(1392,73450324125320197769977990),(1393,1139539913039519898),(1394,133605831188693),(1395,1094498968963555482),(1396,136905573867689),(1397,4612095889978306289712),(1398,1094498968359362743),(1399,8929070911222122463402),(1400,1139513521673158810),(1401,486432744583692336),(1402,68725584314442),(1403,8634067138824709456076),(1404,1441220604597829661),(1405,864791189852258327),(1406,120409141239986),(1407,134702725243050),(1408,139104932528309),(1409,1040449725517127830),(1410,1925166),(1411,1099011914909311159),(1412,202317388111945),(1413,102815746965565),(1414,202317388120143),(1415,8966176068551893532811),(1416,1103507265045233832),(1417,9187577553474702426318),(1418,8486430116046624153744),(1419,4362534960),(1420,9335079424828693086347),(1421,1657393389530578992),(1422,12765664863547799822362),(1423,12618090910408099020822),(1424,1089973376687325319),(1425,14430126215),(1426,1139544311153000629),(1427,14362722350),(1428,133605831123122),(1429,106115422896285),(1430,371),(1431,109413756493959),(1432,136904768413865),(1433,63779392733234),(1434,8486331036855090659496),(1435,369),(1436,1612355193965133894),(1437,6979977264),(1438,1094498966614499475),(1439,1657384041869484049),(1440,128657693171867),(1441,66525822722096),(1442,9298276039463032750258),(1443,1932092074401251350),(1444,136904768463029),(1445,1504258906229694538),(1446,127008023134415),(1447,68727262249020),(1448,14430027911),(1449,62266099870727869073277062),(1450,127008022913159),(1451,73146875099735434166681735),(1452,101167352135815),(1453,4362534959),(1454,335),(1455,95667175825457),(1456,2434178864865653283477311055216692),(1458,616567589703709694666426114134),(1459,1139531665762771132),(1460,8929061902373466046630),(1461,120410617364573),(1462,103366643826845),(1463,123617277192009961460531234),(1464,124806851911818),(1465,105565264421038),(1466,1121502422705283248),(1467,363),(1468,1053937981860438159),(1470,13208386729564038815782),(1472,981886983818403975),(1473,145657470096019569166547312004427082432546),(1474,9150454358654328373421),(1475,133603012305043),(1476,1139540462862344379),(1477,120960976576539),(1479,8929070911221921120426),(1481,2941275),(1483,8929151952371149299727),(1484,106115086336016),(1485,8634098644228005576842),(1486,1666466560019808338),(1488,120960977551547),(1490,118211392749703),(1491,106115086557238),(1492,1139516820879220912),(1493,1657393389530579023),(1494,1139544861848600780),(1495,76473745623141674552754376),(1496,136905574121529),(1497,16711614581),(1498,869298094457921712),(1499,13208332681419566997542),(1502,1035943925054292115),(1503,118209513701523),(1504,103366642786331),(1506,2150183023526277184971203076702218),(1507,14429085767),(1508,74055635513298410416554126),(1509,130306826453197),(1510,1139536064882999453),(1511,1711436585663029340),(1512,1094478076094881946),(1513,1089990971021230278),(1514,1139544311555596466),(1517,114857251076358489888112700),(1518,100066094661648),(1519,8412701700842472407194),(1520,1094478076094898330),(1521,500916249595990120877827675837286534676546),(1522,14429634631),(1523,1630361895557636173),(1524,297137347494716228791800496162),(1526,599232499111769452597506064552),(1528,1139516821147566234),(1529,8523364136589078970506),(1530,1089975025887764626),(1531,73146911988722182323912850),(1532,8929066404872709161106),(1535,8929215044004330766538),(1536,101167351947411),(1539,1053958323832209555),(1540,73148646126798443791212718),(1545,1666466566462398514),(1547,1094477526137757862),(1549,1121502422705299632),(1550,136904767873081),(1552,8929061901822569136274),(1553,101167351849095),(1555,1441220604597854264),(1556,1441220604597854256),(1558,75264192600716640523985070),(1559,1139539913106481325),(1560,1139547609687875765),(1562,8929215044004330766411),(1565,1121529911972421813),(1567,1089990971021189321),(1568,842273746773524627),(1569,968376736504135827),(1570,1612416766616059942),(1571,1135043460975263849),(1572,1099011915244781735),(1574,16644489270),(1575,136904701305001),(1576,1139544861915488429),(1577,828762948495360138),(1579,15089887047994768236578),(1580,1117021365884239977),(1582,63140865398124028221031242143631999042),(1584,1121529913046393045),(1585,103366643605651),(1587,1139540462795194525),(1588,100615649910926),(1589,14020088505352482938909),(1591,2398324453952576495638),(1594,1441187618846318617),(1595,120410617757883),(1596,102816485294234),(1597,120960977551507),(1598,1094478076094881962),(1599,842273196279382070),(1600,1094478076094660755),(1601,981902926401323098),(1603,103366643761299),(1604,136351186878542),(1605,11142315338119445094414),(1606,9335079442422691332250),(1607,136904768422005),(1608,1103514961828012178),(1610,1950085030084952078),(1611,9298023808193931870364),(1614,6899906535768877908119),(1616,98416425255046),(1618,14020088509751536091181),(1619,1026919682631073959),(1620,1094498968963571890),(1621,1094498968963571893),(1622,193522435842065),(1623,1135035763588415581),(1624,117657408553041),(1625,73450582456316567458594962),(1626,118207634554904),(1627,69518621698681120282239015),(1628,8633945524040772264110),(1629,14430027931),(1631,1040455772025438313),(1632,8412526040113757872262),(1633,869297544769167533),(1634,1135041812513841332),(1636,1121502422705234089),(1637,1693419988130259000),(1638,1099011914909573335),(1639,133605361377415),(1641,1058466323049701515),(1644,1094477526137757831),(1648,120410617364555),(1650,69823878640316744065187990),(1651,136904701386921),(1652,108203104088588605979025455),(1653,11437499272096421175318),(1654,1121521114201645228),(1655,1067448780742549642),(1657,1094495120404078731),(1659,100615448510488),(1661,9003105611335123452051),(1662,846779546028318867),(1665,8486430115490425069607),(1666,1139547611231748280),(1667,1139516821147631786),(1668,1139544861982597307),(1669,1094502817254269082),(1670,8633913996085943459883),(1671,8043483057952845250653),(1672,1035926881885814886),(1673,9150620988537844391975),(1674,599229175598796675348692066443),(1675,1139544311555645621),(1676,175926223011887),(1677,11437247068317056942099),(1681,124806113878154),(1683,6863017558368784269427),(1684,2434178864865468816027776591470626),(1686,15053106169082238533698),(1688,1914089222441812010),(1691,113811198754843),(1692,113648177682804466787369016),(1693,8966135553199758000274),(1694,113648177664765879021682744),(1695,8388845585),(1696,117660696887324),(1697,117660697206870),(1699,108211921663782136115421222),(1700,9150639005135377129515),(1701,9335169500120178032760),(1703,921139219441970303187357696050),(1704,1139544861848379573),(1705,1139547611231649980),(1706,413),(1707,4362567736),(1708,950361788171845811),(1709,128658297176111),(1710,432),(1712,960671695881713977011655163933),(1715,963876428901130287),(1716,1360122824748220430),(1717,99517682008208),(1718,927820693310414895),(1719,1360122824748253222),(1721,4125806661722910743014263376384913609589063714),(1723,14362820666),(1725,16644685902),(1726,16644522042),(1730,16913465468),(1732,1135020366264770638),(1734,16913186940),(1737,15435874391),(1738,91281943089141334170525734),(1739,103366643761309),(1740,8929075414271926919334),(1741,6789212565475876470904),(1744,85771571306524),(1746,14362574876),(1748,1089984369185931345),(1752,599232500034174211926862971030),(1755,127008023109782),(1758,981886983817895994),(1760,1067450430144184464),(1761,75264672044902129350328464),(1763,623997044361362731071933178036),(1766,15705227370)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3a19ec6051109 0x2d3e2f984ef8b3e 0xba41a0862d118e 0x1ac42b6833d062e) (w 0x20f42db88c102d6 0x442b83170b7e 0xb2c49b416b80c2 0x229a19ec857110a)) (q (w 0x23043d486f30b7a 0x16dc4638223048e 0xcf41748d0506e2 0x1b92123c16b0ada) (w 0x359c19ec70d0886 0x19fc6a946f3907a 0x5ac46086f3118e 0x1cfc192416b8b6e))) (q (q (w 0x27d416186690b9e 0x18142608b17065a 0x1a52192c22d0e1a 0x2d9419288c705d6) (w 0x5ac44285b71182 0x204c45d8001107a 0x79430f853d10ae 0x16fc03082470d62)) (q (w 0x259c03f406194a2 0x27c32f84e10cf6 0x52402787eb1172 0x4fc106810b023e) (w 0x35c06d80d9123e 0x11241628c6f0daa 0x1cc44c88130f96 0x215c0bc822d06be)))) (q (q (q (w 0x144203fc001107a 0x231a04fc9a50d7a 0x1364276859d1712 0x1c943af8a450ba2) (w 0x1ea41178443013e 0x4fc3f580d7028a 0x350204fc11f0286 0x11742218a4509c2)) (q (w 0x27c06cc8b90dca 0x5e4000807f110a 0x1fe039883d10ae 0x291204fc6bd1ab9) (w 0x28944ab407780ee 0x20f442b8179110a 0xf20b5c07f028a 0x25b435581a70776))) (q (q (w 0x84435486810886 0x19dc376403d845e 0xeec07a8477007a 0x25b43558a450026) (w 0x226445d844307f6 0x247c35489650d02 0x5e43d4822f0422 0x11dc0f94013907a)) (q (w 0x291405081a70776 0xfec4b686ab0ba2 0x1aa44b286810886 0x8bc108891f0ea6) (w 0x4c15282a704fa 0x8bc10886a512de 0x5e403f816b0f52 0x215c44c88131176))))) (q (q (q (q (w 0xb2c41e4013907a 0x25dc67383fc807b 0xd043e58d6b171e 0x18445e81451416) (w 0x4e0008013117e 0x215c009803d1109 0xf46a188848027 0x4e42b8013118e)) (q (w 0x291201ec0cd04f1 0xaec5ad407f8886 0x5ae41e801301eb 0x7d410089e515dd) (w 0x43488b88834f 0x1842a98d5283e7 0x7cc0fd89210d12 0x1ea40d381430886))) (q (q (w 0xba417386b1028a 0x5ac4428341125e 0xa820b5c0130002 0x359c3c641a7813e) (w 0x359c41e41f3907a 0x74c19e88c0841b 0x231417482e70e16 0x1841068aef1292)) (q (w 0x22f442b8179117e 0x5ac4638013107a 0x5ae0f980618002 0x215c1868251034d) (w 0x18400080130576 0x4c1b5816b0376 0x1845ad888480c3 0x4e41e80130576)))) (q (q (q (w 0xa9413f80b104c5 0x1b7c35e83650542 0x2c5c6ae82350462 0x289417a88131176) (w 0x186442800110ae 0xcdc13b827f1461 0xd941b481ed046a 0x22ec0938d550daa)) (q (w 0x49e31b82f51026 0x22e41e984e1021d 0x1f2c06d811f0cca 0x215c44c88130002) (w 0x94412e830f01f2 0x25bc38782a1054a 0x23040ad8277091a 0xc5c0f6832b046a))) (q (q (w 0x1b541b283690b76 0x49c3f588131176 0x4c4428061002e 0x1866aa800110ae) (w 0x8e43f581410f51 0x355436a8b1715f2 0x221400b8061118e 0x1865958000802f)) (q (w 0x22e406dc34115f9 0x49e27684e1118e 0x49e093807f0dc9 0x110c03f86b50ba1) (w 0x18409387ea82d7 0x215c00082a104a2 0x259413b896f002e 0x252c4624061897e)))))) (q (q (q (q (q (w 0x1ac43d486150886 0x210c1118241048a 0xaec66183411416 0x9146588aa8824f) (w 0x231c19f83710446 0x18415d88c1024e 0x13046aa89f50efe 0x5e00b80010026)) (q (w 0x47c45c89e90cad 0x24bc45e8cc90ee2 0x231c516833e80c3 0x16ec00b41278682) (w 0x16ec00940178026 0x408f80d8834f 0x4030801281b3 0x332430a897680c3))) (q (q (w 0x231c528884300f2 0x69c45e80611a7e 0x50c3f58311039e 0x3640a287a90886) (w 0x1c2a030c0130002 0x210c14787811992 0x49c03040d9839e 0x60d388c10002)) (q (w 0x221442b83171469 0x1a12030c0010daa 0x12bc273412782d2 0x8c4195866900ee) (w 0xb1434e8365046a 0x226440988bb0f96 0x1b54000888510ae 0x1fa0d1c1a30e32)))) (q (q (q (w 0x1ea411c8443152e 0x1c6400088850346 0x302030c0610ea6 0x12bc20440c18472) (w 0x297c11a823100ee 0x167c3e582c50d3a 0x204c45d8061118e 0x221400b88571132)) (q (w 0x1dfc38c86d50002 0x16ec46040019aaa 0x263a000c0130002 0x32c2354013879a) (w 0x195a00bc47d0992 0x278c331406189be 0x11441e6835680ef 0x68e42c885510c2))) (q (q (w 0x1bb20d3ca2d0c89 0x12920f6c49b093e 0x10bc37641f396ba 0x27dc4c9420d8866) (w 0x91e2768656848b 0x69a131c2390e81 0x35ac1b841a7863e 0xb2e1118b1684fb)) (q (w 0x1622174c5150f01 0x7645fb432596ee 0x96c262432b944e 0x1e5416687b4866f) (w 0xde42c1889e859b 0x11ec301433d86ea 0x1dfc18f81a70c82 0x1d643ef433f9aaa))))) (q (q (q (q (w 0x23cc0e2878c86d7 0x301c3c443bb90f6 0x3462090c0090242 0xd2c6cb436b86d6) (w 0x10261a58b6c87fb 0xa92217c1d90e51 0x81445b4433858a 0x15d41c0861a840b)) (q (w 0x1474599445d8c66 0x144621a870c894b 0x22c445781db114d 0x181228ac8a91166) (w 0x19f43174553862e 0x1916662862e8c37 0x2aa232fc4a30f29 0xe4458f4665845a))) (q (q (w 0x2ac0fc81de8cef 0x19ee075886e83f3 0x2344127c24f119d 0x19fe11584188cfb) (w 0x1a1631c85171049 0x10ac22283c50ba5 0x15c41c483db0852 0x1a146c68b19159e)) (q (w 0x37346aa87530126 0x14dc00181ff0abe 0xaac01d8bb30c66 0x3bc59380ef0cf6) (w 0x363229bc5bd0b82 0x2cdc52d8dcd1756 0x313c58c86330abe 0x19ec29b80ef0b86)))) (q (q (q (w 0x4143c145378556 0x88436381fd83fa 0x99429b81d50122 0x46c00182af0556) (w 0x14de15589f30cf6 0x19f62f084510cf9 0x10ba342c6051105 0x1782352c50d0aa6)) (q (w 0x114413b87651766 0x1a944488885110e 0x1a9601d850c8bc3 0x94429b85bb0bc2) (w 0x19ec07782ab04e2 0x191430d8a468a6f 0x27cc2fd8c4f1632 0x3bc15682ab04ca))) (q (q (w 0xab633d853704e2 0x27cc15681fd1311 0x46c29b86bf1a2a 0x994137827101de) (w 0x7f633d80030556 0x1172156c47f08dd 0x2442df82210362 0x75415782ab0c66)) (q (w 0x8b444a445d8cf6 0x1786156862e8a6f 0x1f543ed822d1635 0xadc67283028bf7) (w 0x994138878305ca 0x10d452d461b83fa 0x6a42828b688c8b 0x1aa621c83d68cf7))))))) (q (q (q (q (q (q (w 0x1c2a355c3b51441 0x291a358c1ab1422 0x2abc15b46b58a12 0x1ab603286ac8d7f) (w 0x170445b84ef1161 0x2a141b883170b76 0x17cc1478d9b047a 0xadc15a862f030a)) (q (w 0x1b9603582e30c3e 0x16ec4588b4f0c5d 0x2a141b888b7062e 0x1bce03582e3047a) (w 0x22b414a82191769 0x1ac17181850c5e 0x24fc35d47298de6 0x28fc06282e313e6))) (q (q (w 0x1a541ad46bb80d6 0x1aec1b880d51b32 0x1ac17186f30e52 0xd6e35285c10dca) (w 0x1aee2de869517d9 0x22b4372c6151aa1 0x206a379c2e3150a 0x99416e8cb90b6e)) (q (w 0x332437942659752 0xd042dd85c100d6 0x330216ec6a506b6 0xacc0c2818d042a) (w 0x27cc3528cc30c36 0xd6c16e806b05c6 0xb760fe82b6842b 0x12621adc2e3147e)))) (q (q (q (w 0xe8e1d1846701d2 0x186e01980311591 0x1bce53581f718c5 0x7dc35885351369) (w 0xa440d582711596 0x250463181548e53 0x1bcc6918aec8e7f 0x1bce0048a6b018e)) (q (w 0xad415c872917c1 0x15642be472984e2 0xae4394884b0a56 0x1bce13880050de6) (w 0x1fa43a8811f1151 0x13fc1a386d7116e 0x8b418b853506c6 0x165444189410f7e))) (q (q (w 0x156428685270b72 0x6ac15d82150a56 0x3e413882b9056a 0x47c69d43638e52) (w 0x186c39486f3092e 0x46c0a9459584e2 0xae439486f30b2a 0x2a8a1b1c27106c6)) (q (w 0x46c08f80eb01de 0x5a41a4834706aa 0x16563798271042a 0x3544818c490329) (w 0x1ab214ac165052a 0x186e5658271144e 0x16fc2de86850a19 0x552342c317042a))))) (q (q (q (q (w 0x2a8a30dcacb0c36 0x1a1430d811b023e 0x85407580ef052a 0xd8c2ca86f304e2) (w 0x7bc075873e852b 0x35ba14ac363052a 0x221a1b1c2b902de 0x2234442889103b6)) (q (w 0x129444841db911e 0x261a252c88f111a 0x5a44144595823e 0xb7616e82b28c37) (w 0x3232342c0091269 0x4fa356c38108b6 0x1bce08f809701d6 0x1d460c482e505b9))) (q (q (w 0x1fc23accc63027d 0x7bc39f47718236 0x16a600285a88e7f 0x25f23c0c9d91299) (w 0x138c1e747bf8006 0x1f2e0048a80879f 0x1ab23efc0091261 0xc840684387870e)) (q (w 0x13e60a684f881a3 0x2372356c06313ad 0xddc22647f18236 0xcae004832a889b) (w 0x362409ca931229 0xafc06840d983ae 0x206e16f8b0081a3 0x1432414c0e91405)))) (q (q (q (w 0x5c2f7483d8b82 0x212e1a0830f153a 0x14d61a483450a69 0x57a42bc2f11365) (w 0x22b65bc805d1432 0x192a45ec3271949 0x14ec29c88e10086 0xd361a68b248a73)) (q (w 0x20c61a089af1061 0x19ea462c16f05b9 0x19ee0b2806b05c6 0x2a2c6cd8ca70565) (w 0xace03582e30c3e 0x1ac1718695081d 0x1ac1718a850566 0x237640d806a881f))) (q (q (w 0x28ec60d833b0565 0x155431948e180d6 0x2a1446e82b28aab 0x282c20786a491bb) (w 0x103e03582e31752 0x19ec03582e311b9 0x2c6233dc6a5081e 0xb740d4861f1516)) (q (w 0x19ec035840f05c6 0x237401d89ec91bb 0x9944bb8c870322 0x6a430f8a8b0432) (w 0x103c03582e305ba 0xfa201dc67b0682 0x170c552842f0996 0x25041008b890076)))))) (q (q (q (q (q (w 0x9944bb82b317e2 0xb741a081a90432 0x854206840f0cf6 0x1ac171861f1516) (w 0x6a62dd86a48077 0xec171893f1b8d 0x1ac1ad86a50b7e 0x1adc3648c1a8433)) (q (w 0x187c5458c230352 0x864306835b05c6 0x314525806b0d4a 0x1ac1718a3f056e) (w 0x1ac1718b3c8353 0x10d42cf858a8433 0x1c9c403870504cb 0x9ec661821912f2))) (q (q (w 0xb8c10a860d0566 0x6340c2803b00d6 0x1a942df85270352 0x61c530862e8433) (w 0x6a435285bf0432 0x16ec03582e30076 0x293c31741a98d4a 0x3bc15a84950433)) (q (w 0x195a13dc06b05c6 0x91c6d242b38842 0x103e210835b9b1a 0x9ec10a840d0076) (w 0x2d7450d427b8286 0xc2c1b688e08997 0x272c0ea845d030a 0x1ac17182dd0076)))) (q (q (q (w 0x170a185c1a90236 0xc2c6e18187161e 0x9ec16e862f0236 0x1ac1718215081a) (w 0xee0a281a90076 0xee01d85bf0d49 0x1ff40e3867d13b5 0x363426f87cc80d7)) (q (w 0x6a62438a450946 0x21f210ac60b0acd 0x1eaa13dc7c305ae 0x1e843d187b715d6) (w 0x119c13a85f085af 0xc2e52988d485c7 0x2092102c8b7040a 0x80c3c1436d89be))) (q (q (w 0x11764e78d5315a6 0x224a2b3c2391685 0x80c569458b8d32 0xb1c613460d9aa6) (w 0xb5e21082d68cf7 0x1f2233ec4df116d 0x21fa34cc8550d3a 0x1a964ee87e30666)) (q (w 0x22a2364c6111451 0xb4c1b4467d8cfa 0x1b9c376815b18ae 0x1d426b48dd81c6) (w 0xe2c2a5407589a6 0x5e403985cb0852 0x238621584f7127a 0x240e08e811912f5))))) (q (q (q (q (w 0x248ac0dd0fa5 0x220a028c0510076 0x5043d04921886a 0x30c0ac85f0925f) (w 0xf9424a84d11942 0x24c617c84631646 0x241c1f983750bfd 0x25065af8740926b)) (q (w 0xbfc02981e709f1 0xaec30c41e78602 0x15f666c857c8c33 0x9cc23383a314ed) (w 0x218453188f488cf 0x72c4494949911e 0x18240da41cb911a 0x1fa418e8882836b))) (q (q (w 0x25360e288b09297 0x1e7203bca5900ed 0xb144434957838a 0x10e459f496d8f9a) (w 0x2ae45e087fc92ef 0x842a3445188a2 0x25f655380428043 0x1f60e1807d09ed)) (q (w 0x160a0e1c0df1a35 0x15221f8c3f107f2 0x174a2c1c1a5033e 0xee61db83b90b62) (w 0x259403f81290141 0x1792094c4430d02 0x1a540da8a930522 0x1b441b242919aa6)))) (q (q (q (w 0x147443b45b19126 0x27ac43046d190f2 0x3442f98846930f 0x1fdc273866909b2) (w 0x1fc2e882370286 0x2c240a287b30886 0x355438c8753091a 0x218c3eb88ed10f6)) (q (w 0x186c46f88271142 0x4bc4c940d183ca 0x3344ad83110992 0x18242b789cf08fa) (w 0xbac17880d10c1a 0x58c0b483510b3a 0x24f2068c20303f6 0x2efc18a41e5838a))) (q (q (w 0x25ec4d0819a846f 0x12d42ea8a19046e 0x245fc44e7827e 0x135438c850e908f) (w 0x220c04e81411aaa 0x2664581495b827e 0x139c423897b12b6 0x4fc25a85d51432)) (q (w 0x139c11b876289cf 0x16f44ad44e7827e 0x143427b888d108f 0x139c0dd805d043e) (w 0x1cc25a88511432 0x74c35844e7827e 0x86c423899e8d63 0x1740aa806f1886)))))))) (q (q (q (q (q (q (q (w 0x4fc25a84e71432 0xf3426f879a89cf 0x28ba3cdc88f110e 0x1fc426c8317078a) (w 0x1de444a879b1742 0x1ca4039888b02c6 0x25ec02f888f01de 0x1d8c28689c30056)) (q (w 0x1abc2d9899b0f46 0x3394574806c908f 0x325c1548939134e 0x1fc418a81330eea) (w 0x3bc394888b1742 0x1dd6357805f0056 0x1e6c0c587791129 0x268442387750336))) (q (q (w 0xac2d9897b1386 0x1cc07787291116 0x10e437d45b38d5e 0x270c4478073110e) (w 0x162a3bcc99b0f46 0x4540a4479b85ca 0x266c3bc879b022b 0x222c2d98c41056e)) (q (w 0x4522d9c0ef0d5e 0x1e6c445893903a6 0x31044cd82b70572 0x66a08ac6af01de) (w 0x103408a8a190b6e 0x1ca43578c411386 0x80c672411581de 0x103402f819b154a)))) (q (q (q (w 0x9bc15489c312f6 0x221c27383150622 0x3bc39488911116 0xaa635781150056) (w 0x1dd421782031549 0x1ca4357805d00be 0x17e154811501de 0x1bc13786b10629)) (q (w 0x454015805f12f6 0x22b202fc6af1116 0x221c4c68a1704de 0x17c2d9805d09ce) (w 0x3bc35787291122 0x2864265888480bb 0x1cc04389c30f46 0x17e2db888d000a))) (q (q (w 0x2f42037c60d0521 0xcec63e41158676 0x1e0c2828a128523 0xaa6304884b0522) (w 0xec442803b0d4d 0x139e0a087e48997 0xa22282c3c51551 0x1ac608f85b381d6)) (q (w 0xf523bac4d51571 0x14c41fa81f10dee 0x7e64e681f887ab 0x14340fc8b0b0c09) (w 0x23c419987f287eb 0x10a401886be8def 0x2c5c2e08b5e8ef3 0xe723cdc2bb0996))))) (q (q (q (q (w 0xe76001837f0786 0xe742b987510ae9 0x22ea1cec5b91846 0x14b446488df0bba) (w 0x16f41ce45738a66 0x231a1cec6b10f36 0x15d63d487eb0cfe 0x2af446a84190fd9)) (q (w 0x1ae035848c8833 0x15d40df8a5d0c99 0x16cc08585f308aa 0xc5c14185df0bc6) (w 0x20c302851d0b06 0x22fc44c88b91182 0x143426580110f52 0x15cc2608a731252))) (q (q (w 0x16f42e0848d038e 0x4620682950d62 0x193c5a082450ef1 0x16cc0858605062e) (w 0xa435f40838132 0x18b447e42458ef2 0x10ac2e886870c76 0x106437b83c9048a)) (q (w 0x16cc08580f90c0a 0x4403585f30106 0x2d7c286879b073a 0x1d4c25f87130996) (w 0x1ac42de85c11aaa 0x1272008c40d052a 0x23e4504832f0b42 0x16cc08587f70c66)))) (q (q (q (w 0x228447688c311e6 0x1e6c1ce8011104e 0x357436f84cb0a1a 0x71c2b98d550ea6) (w 0xa542de85c1091a 0x2d62008c6b1081a 0x16e43cd801104a2 0x20e5af8b168023)) (q (w 0xfd41f68ab116cd 0xd2430984450852 0x132c2dc83030c5e 0x2cbc008808b0006) (w 0xbc0128cd90d62 0x29443a88b3505ba 0x965ad850c8023 0x16f400882bb0996))) (q (q (w 0x445498a508023 0x128c2fd40118b82 0xa3c35d8d550ea6 0x132c319862f0abe) (w 0x16e4286801100a2 0x22e2de85c1166a 0x132c04582bb0049 0xb9403840258b82)) (q (w 0x9600180250312 0x232a038c00516ad 0x86415a408b8282 0x9601280f11566) (w 0x3d401289590021 0x132a012c5c10a1a 0x2aca012c02512b2 0x31c394421981e2)))))) (q (q (q (q (q (w 0x9c45768d3b0196 0x31c0618a9a848b 0x195c2e481a68607 0x8b45a1432f8302) (w 0x3b40738716873b 0x1ec411c888e87eb 0x51e1c081468833 0x115638c86f9120d)) (q (w 0x3b4073811d02b1 0x1276231875d156a 0x25ea2b9c2390f6d 0x44a2bac9790e42) (w 0x854248458392e6 0x1dbc19f42158712 0x180462b85d7067f 0x29cc2cf81dd0b0a))) (q (q (w 0x13bc6ae86730982 0x315c19f45b3863e 0x175c5b085ce867f 0x7742c286010b66) (w 0x19cc2608a7313ea 0xc7c277847b1aba 0x16ce2cf81a707ee 0xfdc2d983b51705)) (q (w 0x254438685cf0586 0x357436f84c113ea 0x69c18f84ef08f6 0xedc37643b58b3e) (w 0x13bc23d88e31146 0x21f42cf81a7063e 0x2f9c28e8be88b67 0x130453985b306f6)))) (q (q (q (w 0x167c19f8c57034e 0x8d4415823110fa 0x834644437b91c6 0x315c286837b0c72) (w 0x228c41583b5045a 0xc7c277847b11c6 0x21f447a859f034e 0x69c15e8c26834f)) (q (w 0x69e43e8d5d0dbe 0x9e4145814504f9 0x2a52106c03b17ea 0x6ec03f814317e2) (w 0x5143d9822f041e 0x12fc6ae8965134a 0x314066813f00e6 0x836424820d022e))) (q (q (w 0x1eca13ec17911d9 0x259403f837b828a 0x36c47d43b5897e 0x36e27084ed11a2) (w 0x36c2d9c1430fed 0x22ca06dc20d076a 0x1574459420d8b72 0x11cc12c8458876b)) (q (w 0x281421e84411482 0x1fdc3d980ff0f0e 0x218c46f8143028a 0xed425f87130076) (w 0x21ec4248a8311a2 0x5146d443b581b6 0x10340a187f70f0e 0x230a1dac8d1076a))))) (q (q (q (q (w 0x13641c584d31976 0x195c1eb83c91506 0x1ecc6d48b970d82 0x103425f86fd028a) (w 0x8341dac3b51092 0x16f413e83ba841b 0x83401d8863045e 0xed445980db1092)) (q (w 0xb145ad40db86f6 0x36c44887d71092 0x21ec4628d6e841b 0xfec46e831b03d2) (w 0xaec16789850daa 0x2d6c30284c11aaa 0x237c4508827045a 0x12ac06d88911092))) (q (q (w 0x2a0c25888f9095e 0x36e10688630fae 0x12fc4b289691255 0x89c1698b16841b) (w 0x9f62dd80da844f 0x1942167c3f91275 0x110c32b84d901a2 0x1a8c54281450f66)) (q (w 0xc5c664803b024e 0x34613e853d01b6 0x3b41bdca831185 0xeee2e080da876b) (w 0xed437780e706f5 0xc540fe806c86f7 0x2400185bf17f2 0x36c1bd81d50236)))) (q (q (q (w 0xed62e088b286f7 0x10f637780c314f1 0x1e72220c435048d 0x16ca22cc891063e) (w 0x116622c879d0652 0x94406b829f10e9 0x34447d429f8576 0x1eca068c8ed08b2)) (q (w 0x2c5c22cc2390282 0x1f5c17a89e1058a 0x2c5a068c0d11122 0x2c414f8261046a) (w 0x218c01d889111be 0xec22c88908163 0x246c461429f90c6 0xad413080ef0172))) (q (q (w 0xa7c58b82bb05a6 0x278438387d70162 0xec44882770636 0x237c13f80d110c6) (w 0xeec12882f51166 0x2c6262879d11da 0x2f4a05cc48b07ad 0x170456788b315aa)) (q (w 0x23e425a80db0b7e 0x1f5c54184b11186 0x137c47d827d11e6 0x34632b84c112d6) (w 0x2c401981bb0441 0x2e8408e887b0dde 0x31ec26980f901b6 0x24241eb83c900e6))))))) (q (q (q (q (q (q (w 0x1364260896b0716 0xce06888d10cae 0x13f45f3853f1619 0x96405d40b18b42) (w 0x12432c80fb019e 0x3bc0768863087a 0xe4c071881509e2 0x237c4508827075e)) (q (w 0x22cc468863708ee 0xdec43d80d71186 0x3b408e843c8093 0x12448483c909a6) (w 0xcc24b84910896 0x187c26c8d5d1186 0x23b42e088b30162 0x36c06888d10b7e))) (q (q (w 0x25ac539865711e6 0xce6aa87530982 0xcc2438c351695 0x17044768acf1166) (w 0x13044b580db0b7e 0x344468865709b2 0xa146ab403384ce 0x12662b8b6f09de)) (q (w 0x2b1c1c1847f0db1 0x234426c80db0c56 0x18e432b855f01a2 0x99c479803311f6) (w 0x2aa4479403384fa 0x167450a88fb04fa 0x8f412086a30ba2 0x13646aa875301b6)))) (q (q (q (w 0x99c01982230cae 0x18cc2af85d28163 0x224458b82bb0446 0xcc11182670162) (w 0xed2019cd550ea6 0xce01980db086a 0x17601d876700b9 0x2c601d85bf106d)) (q (w 0x251a05dc0ff0fc9 0x1a9c44240cf878a 0x36e01d840681a3 0x1b8a12ccb5d0829) (w 0x333402142618a3a 0x2052133c5c10a56 0xca13ec4db09ba 0x32a4019427f87d6))) (q (q (w 0xcdc5c587fc853f 0x1c640b542d384b6 0x1824528416b8ea6 0xbd61a085bb1086) (w 0xdee6a980170add 0xe4e00b85e71539 0x73c566837b05e1 0xdc401d852b05ea)) (q (w 0x184442042f18682 0x90411e88310522 0x210a11ec34105e2 0x2bfa148c3410b76) (w 0x9044188291042e 0x2bbc0eb82e88483 0x9041b8803b00f2 0x186a03cc341047a))))) (q (q (q (q (w 0xec11e8079039e 0x16f420f806a80f3 0x1044df8033027e 0x9440028c63028a) (w 0x40b189b71346 0x18a44d785f303a2 0x7d41b881690e8e 0x2e242418c090682)) (q (w 0x186c0e9895d03f6 0xaca020c0790076 0x19c20ebc4d9028a 0xcc020811f08a2) (w 0x2e2426c85f30002 0xec30d81fb12ba 0x18245c240418682 0xd0401d895d03ea))) (q (q (w 0x8044f28a5083eb 0x8061a080411416 0x5642ab85590069 0x46c09c813715b6) (w 0x321c0b181450d12 0x31442938acd025e 0xbbc6a986090ade 0x2b3418683930402)) (q (w 0x5a40b1804103ea 0xaa201ac3410076 0x279442183eb0b1e 0xd044d7803b0c12) (w 0x2f40694041806a 0xb9c14c40bd890a 0x6bc0d8863481a7 0x34c097c8311426)))) (q (q (q (w 0xd040a1830f017a 0x282c0a28dc0817b 0x2f409781650516 0x6bc08240bd9a12) (w 0x2f430a88311426 0x1d8205ec03500f2 0x2e2403c80350b1a 0xec05e8c31171e)) (q (w 0x33ba069c3410082 0x2e3c0698c910012 0x2f454e8b891862 0x1e41a0803b0082) (w 0x29943e94035806a 0x2942020c7d90f2a 0x14ec5884035806a 0x2f62f8803280f3))) (q (q (w 0xbfa069c3410ec1 0x176c05e41059586 0x3542097c44b0a36 0x95c18041638c22) (w 0x258401941f58642 0x8f60218ad28403 0x9063c480cd150d 0x2f6a148c7ff0065)) (q (w 0xaf40f34299824a 0x254a0d0c1a104b6 0x340a0f3c86d00f6 0x2c02154c55100f6) (w 0x311431942b385ce 0xba6231803285cf 0xca134c2690065 0x1844019426d84da)))))) (q (q (q (q (q (w 0xbc62f6803285df 0xca17ac5eb0065 0x149401943718bde 0xe4e4a7803286f7) (w 0xca1dac5d50a45 0x175413c43bb8bd2 0xfae2ea846e84f3 0xca20fc6090065)) (q (w 0x117c019443d8c1e 0x11662ea846c88a3 0xca22fc5d508e1 0x179c019446388d2) (w 0x9c6138803288d3 0xca236c60b0065 0x9cc019427584ea 0x11be553803284e7))) (q (q (w 0xca238c5d514fd 0x1754563447395c2 0x121657380328907 0xca262cb0f0065) (w 0x2b24019452395a6 0x14ee2ea8bd28a4b 0xca29fcb870065 0x2ca4019455d95ca)) (q (w 0x172663080328b67 0x2ffa2ebc8ff0065 0x12dc01945db8baa 0x17762ea8c3e896f) (w 0x29d22f3ccb30065 0x32ac01945e98baa 0x17b62ea8c208bd7 0x204a1d5c3ab0065)))) (q (q (q (w 0x175414b45ef8baa 0x17c62ea8756852f 0xca0c3c5d5030d 0x273c01946099902) (w 0x183e5a280328c17 0xca308cccf0065 0x33640194615999a 0x18d658380328c53)) (q (w 0xca31dcc170065 0x17545e4467f93ca 0x1ac65ea80328d47 0xca35dcd050065) (w 0x33cc01946bf9876 0x1b8e68580328db3 0xca377c75d0065 0x33ec01947179a2e))) (q (q (w 0x1d5e2ea8aa48e8f 0xca3aecd530065 0x17dc01946958d2a 0x1de669d80328bef) (w 0x2e3a057c0af0065 0x17545f6479b8baa 0x1ece2ea8db08f3b 0x1a82105c5d50415)) (q (w 0xf8401946a18baa 0x90e2ea824287c3 0xca0cdc5d50335 0x17544c047bf8f7e) (w 0x10e02180328faf 0xca3f8ca3d0065 0x7bc01942f985f2 0x13fe27f803283df))))) (q (q (q (q (w 0xca2ccc5990065 0x1e2c019405b80b6 0x1fde2ea8b208f17 0x2922052c5d50149) (w 0x1d3401947ff8baa 0x15be2b780328e9b 0x1ab2409c9d50065 0x175466246ad8baa)) (q (w 0x3662ea80d8904f 0xca195c5d50655 0x17540ed4295852a 0x17862ea85e083b7) (w 0x129228ac5d50a29 0x1ca401944a58baa 0x1cfe39f80328e53 0xab2420c5d517f1))) (q (q (w 0xe8c01942ad8baa 0x186e2ea861a8747 0xca03ac5d500e9 0x175403b460d8c1a) (w 0x17962f2803280ef 0xca423c9310065 0xd34019484992fa 0x1b263648032869b)) (q (w 0xca22ec45d0065 0x119c01941b5836a 0xb8e171803288cf 0xca2bec57d0065) (w 0x8540194115822a 0x1ae2ea806a842b 0xca038c5d500e1 0x175401e406f80de)))) (q (q (q (w 0x51e0a38032807b 0xca24ec49d0065 0x99c0194245848a 0x58e0b1803284cf) (w 0x2b12019c23d0065 0xc41a423d920a 0x20d646586568bab 0x10844c5811f049a)) (q (w 0x73c110484b8b82 0x26bc66486b71062 0x9340a483410566 0xace42585d5012e) (w 0x35ec69c84151225 0xbbc35b8a0b0576 0x101c4ce85f3055a 0x195c3b986fd1196))) (q (q (w 0xe8402b8d55097e 0xec24b84950716 0x16fc076824d000a 0x10844c5811f0b76) (w 0x9340a482b30b82 0xa2c184891880af 0x882159c2b7132e 0xfac38b42cb8596)) (q (w 0x26bc4228007092a 0x232c49142ef800a 0xfc0dc42ef85de 0x85c0e7830705de) (w 0xbb4365858b0596 0x14ac12683dd0566 0x47c2dd85c10b7e 0x15c0a285d51316))))))))) (q (q (q (q (q (q (q (q (w 0x2c8a01fc09701da 0x14421860b055a 0x12542258500842f 0x170446586570d72) (w 0x3e40e78307042e 0x1a10bc5bb0a56 0x22411f87391692 0x93410b8221061a)) (q (w 0x17542df898b023e 0xfc04b814502ce 0x18b210bc0ed00ae 0x1ce403c800713fa) (w 0xc241108089047e 0x16fc4c58167042e 0x3b402b81450baa 0x1d2a03cc03f012e))) (q (q (w 0x884111823f162e 0x1d4415d82df0612 0xfc03c82b7132e 0x262c2ea8057028a) (w 0xe4a01fc09701da 0x26bc4db81d501b2 0x15e01f8bf10682 0x1e6304828d0621)) (q (w 0x263414b85f10481 0x50c41a85bb0076 0x22602b81450842 0xba40ab83df0d69) (w 0x20d401f859508de 0x50c0a3852705c6 0x51421080890b7e 0x15e2e080570b76)))) (q (q (q (w 0x1e6a044c4e302fd 0x5841a0803b02aa 0x1dc407c808912f2 0x20442dd8727138e) (w 0x45c01f811b0b82 0x138c191408980ae 0x341c17889790be6 0x2044044828d02ae)) (q (w 0x271c0ac87270b82 0x3e408b811b0ee2 0x15e01f85bb00ae 0x2f42258a5906ad) (w 0x271c40883cd01f2 0x5642e085bb0e4e 0x45c08d803f02ae 0x3661628d568113))) (q (q (w 0x66c0778cb518fe 0x22408f85c10ece 0x45c08d8057062e 0x55c18685bf007e) (w 0x46c01f8117051a 0x51e17487888113 0x59e01f80890ea9 0x22dc18586c10f6d)) (q (w 0x4fc10f823682ff 0x59e044816701ce 0x99a10bc0e70521 0x291c09981970c8e) (w 0x24402b803f05d2 0xc4418a80950be2 0x8de044816703aa 0x6c431987411219))))) (q (q (q (q (w 0x98c3cf41b18446 0x9dc4b782a710a2 0x21340d8822102de 0x17041f383850016) (w 0x504098834700ce 0x35c0488057032e 0x94411b8c791396 0x7541888317062a)) (q (w 0x2240b380950b76 0x355c486403f807e 0x2c42686950d96 0x35c02b85c10a72) (w 0x94411b8c790be2 0x272c0488317062a 0xc4401f8349012a 0xfe044816703aa))) (q (q (w 0x272202bc4370cad 0xb143e140678212 0x262c4e481528113 0x130428e8d308213) (w 0x54e25088d28263 0x223c44183cf0fc9 0x1fd431f87f282cf 0x21e431f8876832f)) (q (w 0x4b414387fc8363 0x4b66ae867304ae 0x2df2110ca050ff1 0x1aac2e742378ac2) (w 0x33a4427423f8ba2 0x1292120c87910ee 0x2142126c85104b6 0x1dac6a7426399d2)))) (q (q (q (w 0x2234131888e84cf 0xa1e12d8a4084c7 0x1d02159c0ff1571 0x157c05242b7862e) (w 0x21f40f288ee8597 0xbbe49484c085db 0x1f4a110c22111a5 0x2ec4434307858a)) (q (w 0xa8c00e82a08177 0xa8e2dc8042803b 0x1aa42a180a51119 0x269437e855f047a) (w 0xf146ae84bf1676 0x14943d18439106e 0xac016802900e6 0xc264e180870ec6))) (q (q (w 0x285c1dd8cbf1675 0xc206811f0f12 0x1e8c21c802b005a 0x15dc446805f1386) (w 0x21c1e2807310a2 0x221a191c763106e 0x17c44783230df6 0x21c3d1843900e6)) (q (w 0xb2c59d405f9386 0x21442bb888d00be 0xf14015802d00e6 0x1e8c21c8763106e) (w 0xae18489c3010e 0x2ab2016c05d0995 0x83c2e883590afe 0x12fc4d287530dfa)))))) (q (q (q (q (q (w 0x20dc1e28d5d1aaa 0x25ec04087a30872 0x1cc4e187630056 0x17c2bb888c80bf) (w 0x2041e2802d10a2 0x1d8c41b802b12f6 0x314377402b80e6 0x2912016c5e7053e)) (q (w 0xe2c42a843508aa 0x13641e485d7096e 0x13442378ab50712 0x217429382e9090a) (w 0xb41748a4680bf 0x200c669805e8597 0xba455a86110b32 0x2174016829f04ea))) (q (q (w 0xc2608f802c80bf 0xb2c184855d00bd 0x184408c880280bf 0xba417c84d100c6) (w 0xc2608e88028597 0x2d342938a9b0606 0x1bbc308805f05d2 0x212406183088607)) (q (w 0xc0c2ab85270b26 0xb2c30885d70dde 0x1104436405f80be 0xaca061c87f0fc6) (w 0x1ee43e687c309c2 0xb2e08d85f08567 0x2912181c31b1ae5 0x1ec4c8430992e6)))) (q (q (q (w 0xd1e16383648647 0x36321b2cb47097d 0xa921c2cdcd104a 0x1f6a1ddc85912da) (w 0x201a1e7c8670866 0x225208cc119023a 0x2a7a1eec6a51556 0x167c09843df945a)) (q (w 0x101e15d8d5687cf 0x1c2219c0f90d5d 0x137c285407181e2 0x11562218b3e81e3) (w 0x12163e884b111c9 0x200c3de84a3088d 0x24c014807309ee 0x16f468844a59532))) (q (q (w 0x16e439381c5094a 0x5840ae83150d9e 0x2a64650815502be 0xa606380290126) (w 0x103414a87d708bd 0x12de2c18a44894b 0x149c34a82ab0c15 0x111421444e380da)) (q (w 0x2d6c4344085810a 0x216242808489ef 0x285c0ef816904f1 0x1a94434450b9082) (w 0x128468943dd87ba 0x12843bf8c5c8a73 0x1edc6aa859f09da 0x10ec22187a50f5a))))) (q (q (q (q (w 0x160e6d084430f62 0xa9a2c9c9f11489 0x94435e89a90a72 0x143429385b31aba) (w 0x17042de85b90862 0x283a29cc3810002 0x201c28e827704b6 0x200c2cac7270dd6)) (q (w 0x1f1425388928bab 0x1442528446894f 0xf02252c0ef018e 0x1b22f3c42b0d22) (w 0x11ac1c0847f0862 0x3ac06385bd0bce 0x128c67b45e781de 0x10c2252c5e7094a))) (q (q (w 0x11ac2f3c38108fe 0x17cc1c2462d818e 0x13640ff84e30c56 0x4741e080750852) (w 0x16f4036862d07c6 0x31c077809301d6 0x292a0ffc4a50b72 0x14340ff84cb01ea)) (q (w 0x3bc07580c70b82 0xe16263882c83ff 0x1bac28681790e61 0x16f465a85c11006) (w 0x7fc06380d71016 0x178434a43c181da 0xf3c44a44a5818e 0xaec3658af5094a)))) (q (q (q (w 0x112c06b82a50776 0x5e433687d28777 0x129443343bb8776 0x2d6c57a82bb0d96) (w 0x112c1dd885110b2 0x355436a827712de 0xeee2de81ff107a 0xf3e55485071959)) (q (w 0xf241e083e30775 0x1f6c0bc8c6e8777 0xf0643388f1112a 0x21843ea869d111d) (w 0x17ec3e244a58e1a 0x157c6aa87530946 0x11641c4806f078e 0x29442f384850002))) (q (q (w 0xe142e0841d0a1a 0x31c07980230062 0x131e0ff83bb0b7a 0xf661c183d908d5) (w 0xeec1ec85b9098d 0x10c452843bb818e 0x131e1c0847f0b7a 0x8bc2af85831675)) (q (w 0x143432f806f078e 0xeb452885c1083a 0x51426384590712 0xc401185b90286) (w 0x4079838507b2 0x12141dd81ff018e 0x200c50b85948047 0x13342de8a890b82))))))) (q (q (q (q (q (q (w 0x31c22582e907c6 0x352a1c2c0ed03fe 0x25e4328806f0962 0x320c1ff840115ea) (w 0x112c65a815d07da 0xe1407683c9018e 0x886110887c878f 0x10611084b10081)) (q (w 0x44c467882511a9 0x17cc020806f1196 0x1c4c29382f1062a 0x1066aa8753097e) (w 0x281c0bc84570225 0x1c4c0208251054e 0x10613b896f097e 0x21643f084e100fd))) (q (q (w 0x259402082218f3e 0x16f42e084bf0a1a 0xe240a2814315b6 0xf1c03183db00ca) (w 0xf240ff844b01ae 0x8c1c2848f0a76 0x244a020c4850776 0x2eb421888cb0226)) (q (w 0x50c2de84bf0e26 0xe041c1847f08fa 0xf2422583850082 0x8e2dc80230776) (w 0x112c401859508e5 0x1062de81ff018e 0x18e214842b0cad 0x134c26c80410062)))) (q (q (q (w 0x2942020c5b90046 0x10a45ef83c30c56 0xba43c584690062 0x31c020850b142e) (w 0x7fc01185c10b72 0x7fc56f4041890a 0x18a020c0410006 0x134c26c8041091e)) (q (w 0x25e2014c0290046 0xa7c17882e1083e 0x5843938287048e 0x464382815f02ba) (w 0x3e40638ca11006 0x4742e0850d021a 0x149c214842b023e 0x4f401185bd0b72))) (q (q (w 0xd6a020c1ff0052 0x18e2158a5100de 0x116423883810861 0x1040768a5100c6) (w 0x8c06384290b7a 0xa408684c9027a 0x123c1b280008053 0x112c06b80290716)) (q (w 0x123c56f402983fe 0x25e2018c1ff0062 0xfd415d869506da 0x9dc4b784b1054a) (w 0xbc43938cb50be6 0x1bac0bc85b90ef2 0x2064650880302b2 0xa40ff80c701ae))))) (q (q (q (q (w 0x1062de85c10a1a 0x50c1e284a50781 0x143432b88cb0282 0x44e0a282cc80c7) (w 0x9442a885b30889 0x8bc089841b054a 0x9dc4b785b90a4e 0x1d0c4ab4113890a)) (q (w 0xd4c34386251a7a 0x2e2417685f3062e 0x167462c864b0ca2 0x16e408985d11676) (w 0x1d4c13b87770856 0x44e6ae89a51aaa 0x72c2ce8ad10c09 0x50426a41198ba2))) (q (q (w 0x44c08c822d120a 0x13646aa87530a1a 0x1bc626842b0cae 0x10ac031865709b2) (w 0x16f404985b90852 0xa401180310b82 0x14e2089c0d703fe 0x104076846b08fe)) (q (w 0x7fc06380d70226 0x35c03140418052 0x2eb40ff85bd0b82 0x11f41c182ad0b72) (w 0x31c014804107d6 0x24c28585d480c7 0x18c2158429027a 0x7fc22585bd0b72)))) (q (q (q (w 0x3b401180310b82 0x31c014804108be 0xa622183ce8047 0x1bac39381790c7d) (w 0xaa464a40319006 0xe22020c78d1aba 0x12144d34063890a 0x36242800c8227)) (q (w 0x1a005c4850015 0x12145384007890a 0x4f62428bae8233 0x1e0a0afc4851799) (w 0x121449c4161890a 0xbe242802e8397 0x13d20ffc4850e15 0x12141cd42a9890a))) (q (q (w 0xb362428598855b 0x2c62170c48508c1 0x12142224353890a 0xe162428ca686db) (w 0x11721c4c4850bc9 0x121410a439b890a 0x19641908d60842b 0x96c07e80fb0cba)) (q (w 0x3ee0b88177050e 0x355c3a0847b1a51 0x1ba07ec4ef07be 0xbc16e417189b2) (w 0xc92017c16905be 0xde41ba850d038a 0x128c3e342df90d6 0x2d340118db68643)))))) (q (q (q (q (q (w 0x309c0d08c288777 0x34dc1ab41a1863e 0x15321e0c37706ea 0xdcc52a43c385de) (w 0x7a45e243c786f2 0xbbe17783c6879f 0xf1e260896b1211 0xbbc44e85bd112e)) (q (w 0xbbe41c837506e6 0xf1e1ba8373078d 0x227a1ecc5b9112d 0xfb616f83db8b72) (w 0xd9438980d70781 0xffe1bb8373097e 0xcf2200c5c105dd 0x151c48385c50b76))) (q (q (w 0x1304399896b14e6 0xde41ba837304ee 0x2274200889705de 0x100659685e2867b) (w 0xbbe17785bf0679 0x4f219ec3211131 0xba4485441b89e6 0xcf41778853083b)) (q (w 0xddc1ba84b6888b 0x137c03788a488af 0x226c021843508ae 0xbbc4298295081a) (w 0x1ca222bc33d088a 0x123406b870f016a 0xddc1ba837306ca 0x111444d82ef10a6)))) (q (q (q (w 0x22741bd889e816b 0x24a45398b39157e 0x2bc07c83570e22 0xde41ba83730e52) (w 0xbbc429827106ee 0x226c45284571146 0x2d444c80ef088a 0x214a057c2ef10a6)) (q (w 0x226205ac2ef01de 0xddc1b980b506ca 0x156429240b581ae 0xe141a481ee86f7) (w 0xdec17185f70da6 0xad40d580af0322 0x214c05a852504e2 0x1bf448440af85de))) (q (q (w 0x2bc44e8b390e6e 0x228c1bc837506e6 0x214c14a833d08ae 0xffc1f640af85de) (w 0x2264222889b015e 0x24c44b40b5912e 0x1c4c21983568323 0x1b4c2c481910e92)) (q (w 0xf6444f8467038a 0x21ac1bb837906ea 0x2d4222889b015e 0x225c1778853004a) (w 0x1f9c18e84528323 0xf0403380f90e26 0xec44080ef012a 0x111444d80af10d6))))) (q (q (q (q (w 0xbbc42980b5112e 0x2560c8883900cf 0x1b4a0f7c5bb08cd 0x64441c81ef012a) (w 0x225c1778853004a 0x2bc16f4095816a 0x19e033889707b6 0x1b4c13983a31541)) (q (w 0x214c077809b0132 0x19c05a889705de 0xd5c5c98b3880cf 0x1abc2de80f9113a) (w 0xddc1bc837506e6 0x111444d82ef10a6 0x25445180b5112e 0x1002033c3c700ce))) (q (q (w 0x944033837706f2 0xde41b983c280cf 0xec5ad8880812b 0x63c41c82ef10a6) (w 0xaec0b78095113a 0x3bc03382b50572 0xbbc42983211132 0xbc3a881fe80cf)) (q (w 0x26e2848af6812b 0x2ec310877d12ad 0x287a057c4b50fca 0x50441084170a8a) (w 0x26942ce80af016b 0x357419280130dfa 0x714446840d097e 0x269405a40bb879a)))) (q (q (q (w 0x12fc6ae83250dfa 0x103405d889502ce 0xf340e2888d0af2 0x22541e680ae816b) (w 0x10342bc81c502ce 0x2bc2ce8012815f 0x1d440034013838a 0x2ee03b8884815f)) (q (w 0x3b40b3c087027d 0x25e20c8c11f031f 0x197a0f7c0ed01ce 0x355438c81a90886) (w 0x140a08b528573 0x41e07281070012 0xd7c16fc6cb16b5 0xc8607286a285df))) (q (q (w 0xbc2017c02f015d 0x207a057c2510be6 0xcf60a58151176e 0x197a1abcd93117d) (w 0x9621afc35b086e 0x19c28b827d075e 0x1c0e58a0084fb 0xdce1048aa0800f)) (q (w 0xdd630586b105e5 0x199a0dfc067037d 0x19c5f1437780ce 0xdee03384f086f3) (w 0x1b9a1bec06706f9 0x19c40a438580ce 0xf0603386ec8747 0x19621e1c0670d1d)))))))) (q (q (q (q (q (q (q (w 0x19c26143c780ce 0xf6e0338c5c87b3 0x2b721f6c0670bfd 0x19c33543ff80ce) (w 0x105e03384e88803 0x16aa219c0671a59 0x19c080444580ce 0xde03380368203)) (q (w 0x38a229c0671255 0x19c0f640e380ce 0x836033820c83db 0x41222bc06715ad) (w 0x19c07d410580ce 0x3ee08b860880cf 0xa5a22ec03b174d 0xec46c42978076))) (q (q (w 0x118601d885688bf 0x135a12fc25f1481 0xf8c08e86cd0046 0x219c3a2879e87c7) (w 0x119e4308851109e 0x23d2235c07f0f3d 0x218444788790cf6 0xba4268447191ee)) (q (w 0x11ee1e383a288e7 0x81223ec2e30059 0x1ec107447f96ba 0x1cfc15a422b8456) (w 0x7b2242c2710c52 0x37c24583d909fa 0x1d4c2a085ce81bf 0xa421eccd550f1a)))) (q (q (q (w 0xf440e4429181ca 0xbfc02983008393 0x204c0da873885ff 0x122e1e386608603) (w 0x2c5a247c0d7054d 0xedc51044a58576 0xd9c1b48283096f 0x15042ef44c38daa)) (q (w 0xd641f98656898f 0xfce25f86fd085a 0x174c2e881f10985 0xa4c1458370885b) (w 0xdc60bc83348517 0x5e40e680d70549 0x133620b815a839b 0x13460ac81570c1d))) (q (q (w 0x23f2271c3dd1039 0x32c1f541a7834e 0x13a607c833687d7 0x2a1a278c5610cf1) (w 0xaec31944f39512 0x24845f283d689eb 0x141e25f86fd1106 0xb2285c787119d)) (q (w 0x15144844517807e 0x35c2f183c9054e 0x4744e4844b09a6 0x13ac1f645398f02) (w 0x43424b87f50716 0x12d446d898b01da 0x150450e87268a83 0xfc43c825b0a72))))) (q (q (q (q (w 0x12340e384bf0dfa 0x195c26c8d5d0d7a 0x23ac4588517086a 0x21842df85c10a56) (w 0x373425784ab0076 0x50c3fa45178faa 0x22c4285c4350a16 0xb9a28bc5c10a2e)) (q (w 0xa9424882bb0716 0x1c9a152c0d70046 0x125424b8465074a 0x5143d842e787c6) (w 0xe966aa8719195a 0x174443c81bd0889 0x5ac25584af0f1a 0x1ec4221807f045e))) (q (q (w 0x1f541d288f7028a 0x145c28688eb02f2 0x35543a9871910c2 0xb9a0b5c03b0b7a) (w 0x5ac4678dcd054a 0x357435e82770e66 0x23ac28b850d02f2 0x5ae01d85bd10c2)) (q (w 0x134c23986e50d59 0x143c22084d911ee 0x355438c869f0e4e 0x4840a187f5023e) (w 0x145c0b588b10076 0x145c0b585c31b9a 0xef407b82a6854b 0x23ac016817904b6)))) (q (q (q (w 0x1f5401d88610a4e 0x1af415288791b9a 0x3de28b850d1aba 0x2cec1ff82251ae5) (w 0xafc319855f161a 0x96c67582bb0592 0x474281847301ae 0x136450e869f0e4e)) (q (w 0x10d428784ab095e 0x71c35e80f70a7a 0x357438c87530dfa 0x208c6aa84bf091a) (w 0x1f5401d886111b6 0x14340b588b10c3e 0xa9443c8dcd0a2e 0x3de0b588b10a16))) (q (q (w 0x1f5407b84b111e9 0x6400d863e81ef 0x14c02a83248033 0x14e0e7850c8037) (w 0x44a02ac39106ad 0x5ae03788130ad6 0x12cc1538251025d 0xc6c1b3412f82f2)) (q (w 0x23d41e68b4a838f 0x54e2508153116a 0x25d46aa86d50341 0x73e39081a1891a) (w 0x3f2152c44d06c9 0x10d40f942c9863e 0x22d446988ef11ea 0x2c5c511886085cf)))))) (q (q (q (q (q (w 0x99443043a5864a 0x99642a884f0fc2 0x1cb200ec6970039 0x43a1bbc52106ee) (w 0x22da087c6570822 0x21b445a88550cf6 0x130c2e943ff9106 0x2f1c20a4411886a)) (q (w 0x14bc29885ce889b 0x10463a9841088cb 0xc6c18c82350039 0x1b540e384108987) (w 0x14bc2988b0c838f 0xd1e26183468823 0x17cc2c2851b05e1 0x130e0e088bd0b4a))) (q (q (w 0x22da285c14b1add 0xb1c0d345178e42 0x12a425683788a43 0x143a254c75306f3) (w 0xde6208843506f2 0xce416387ef068d 0x235c40f885f04b6 0x9dc4b78d550daa)) (q (w 0x7042d28584868f 0x174c0f882ce8383 0xb4416a8361101a 0xebc1e042cf8ac2) (w 0x18141678b5a85a3 0x1c4c270810e859f 0x1dbc2fc410f897e 0x55c14f42d58cd2)))) (q (q (q (w 0xf841f182e90432 0x2f43c081568433 0x143c26c884687c3 0x14cc29886408a73) (w 0x355425486568a83 0x16841fb85cc8953 0x153659b841087ef 0x21b21b4c23506d1)) (q (w 0xb0c1b44583886a 0x1616567853a86d3 0x13bc613855f1839 0xb322ccc31f0c72) (w 0x82a166c37f0702 0xd3c2b7420b85ca 0x149c30883e0869f 0xba4287853909b2))) (q (q (w 0xba420f8b1287c3 0x2d6c15d86948b4b 0xbe626c82f88b57 0x68646d81a111ed) (w 0x35543a9842d0e81 0x10c42258b9c885b 0x29a42a445b38f0a 0x52c0a8881f077a)) (q (w 0x170e13b873312de 0x112c5d68bcb0c95 0x17162ef85e30be6 0x54441186f5105d) (w 0x17cc3fe45d5829a 0x2961c580a48bc3 0x109c354816f0abe 0x109e4fc87a10422))))) (q (q (q (q (w 0x218468686f510cd 0x10ec1ed45e5930e 0x5460a883768bcf 0x125456788270861) (w 0xe5a1bbc3810c2e 0x21dc0d88b7d0762 0x9540df439790f2 0x17cc329425584ba)) (q (w 0x12e425d87fd0b0e 0xec62468a7b09b2 0x5e42a88cad11e1 0x1e84656887e8973) (w 0x12f418244bb90e2 0x35743398257025a 0x1004080825e825b 0x168c1e9812d02b6))) (q (q (w 0x216c4c381310b12 0x5cc2468a7b1002 0xa2096c85f02f6 0x104449a4131845e) (w 0x126c21a850f0722 0x10843484173893e 0x2044220870482f7 0x12b4010425f92f2)) (q (w 0x14742b084dd09b6 0x22bc45588a9116a 0xa02010c2770e66 0x18ac225855f0c72) (w 0x1c52182c61f1626 0xc142f9866f089a 0xe8c1be87010ed6 0x11dc5f385b3075a)))) (q (q (q (w 0x21cc36885830a1e 0x1d9425f89650dfa 0x121c2468a7b04ee 0xf4400c82a487a7) (w 0x143c24f80df09fa 0x160c1c88b4b077e 0x259437e887310ee 0x9dc399833d097e)) (q (w 0xf463498398854b 0x544070812f06c9 0xe44259807d0386 0x357435e857902f2) (w 0x28ca03ec2770e66 0xba424e8af709b2 0x232c28740e1805a 0x195a0a8c4bf12ca))) (q (q (w 0x18442c417182e2 0x5c425488648387 0xaca200c63710b6 0x1eaa159c0510946) (w 0x96c22187b70eb6 0x25943398da10976 0x232c25f8d5d0cae 0x126e1dd8916889b)) (q (w 0x79224ec4ed18d5 0x14345158ce90b8e 0x35744d2851d0b82 0x123453d82770e66) (w 0x35f407b849b0967 0xa9a24dca510b72 0x29541cb85d9003e 0x1bc4140871502f2))))))) (q (q (q (w 0x1b4441e87030ed6 0xeec1be83c310ee 0x11dc2758d77095e 0x1e843f1807f0946) (w 0x18dc20688730f86 0x357435e84bf12ca 0x12d413b87650e66 0x112c2ca401f8c3e)) (q (w 0x26e41568a1d0922 0x16f414380f9070e 0xd5a156c3e3107a 0x7c15685bd0966) (w 0x50c0a280f70936 0xa1c41e401f8b72 0x35f4489891101fe 0x36f403f87a0855b))) (q (q (w 0x1fcc4938786870f 0x17cc2ef851d119a 0x1d942ee83bb0862 0xe1c12d82b304ee) (w 0x12fc4b2801f055a 0x50c0a285b901ee 0xab62cf849c803f 0x21fc3d08d3f0fc5)) (w 0x25e41568704870f 0x1dfc1f18a1d1382 0x3979aaa 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,76471457997162163891142791),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,963884132261617799),(9,475416127140564098874016751663),(11,121510397894811),(12,517972787932028935),(13,58830448975883),(14,421967084667289578646179748031015021772834),(15,9334984852535254081591),(16,5030607100017743285593817534349390),(17,14161666199),(18,136903090692231),(20,563008783400697873),(21,864793942591397952),(22,8338914727845095194738),(23,1121499123834781831),(24,4746653354684074017435684610555951),(25,76473745632143375913828466),(26,139102583791803),(27,3689758678046088642589),(28,15705333967),(29,1581239),(30,950359589014364275),(31,14429937839),(32,69520835506133846121111594),(33,995415378846400626),(35,6369300608055669179713394143805487),(36,1012672735015357649503190843426),(40,14362820694),(41,102815948431406),(42,1035945567878504519),(43,6174662673),(45,9187537010630480781426),(46,968376736503873600),(47,986406528108871734),(48,8389353552),(49,14228750536),(51,2332742053813671624023010051375133),(52,139102919409821),(53,70730646931578211273465906),(54,136354878382214),(55,139104932823154),(56,7932937721842857205875),(58,8080637785666051260531),(59,579421832443650278667359617050),(60,6936818041062712983666),(62,581866276650408881920485548079),(63,23623073809),(65,95667175825464),(66,7822351843439678726283),(68,837705268711596087),(69,138553096020061),(74,9187320822454533054599),(77,623992510040907897224212086940),(79,311),(82,1044962118283976775),(87,124252666609715),(88,127005874454574),(90,569510450458629531428922548271),(92,12322816898391328612366),(93,579421832738861276574572347418),(94,124258908258418),(96,1657393389530259473),(97,1135020368278552634),(103,91280983579205981331382286),(104,14362869824),(105,76473192036149335736828076),(106,103916131229862),(108,35738154885145),(109,9335169528160744644795),(111,6774572423738250397493720118476823),(112,7140022269475114627593055988269170),(113,36271464324609369694601240),(120,4612167953620597743663),(122,12415672367),(123,15705055338),(125,103366643572850),(126,309521281802273096545872609314),(128,14942272559708702466054),(129,990912328102002771),(130,52174227224088951577941800193437548550),(131,927842140230492307),(132,7932888173449453944978),(135,409870998746382351),(136,1558296054712647706),(137,139103053766856),(138,869297544567668850),(140,9335174027361318961352),(144,8634062628076712738963),(146,9298086840439994327101),(147,1139547610627408053),(148,15827522603969639751694),(150,318542514434560524548827519485558183510055),(151,7261870192064704909931283600498710),(152,563008783400689681),(157,1040432681274458250),(158,9335174026261874442440),(163,70730241089747271422132338),(167,203417369329699),(168,138553096110159),(169,100954456576844269422960727),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,139103053611165),(176,98968060395688),(177,1139539361538678898),(179,84672462856327),(181,1139547610426335346),(182,194621209362531),(184,139104931954768),(185,911230266709068449122500665423),(189,14832746640),(191,827020117203327869744820748302),(192,68723839295536),(193,411078048925822023393198867443441444667426),(195,76171514150199426809127027),(199,118207835938951),(200,986406528444670087),(201,824243403734728790),(202,1035923583082487942),(203,70730646652354481600380956),(204,1035927981531652230),(205,569518312461471699435135221875),(208,623992506203507668607664840750),(209,7018293144695921571928420030791706),(211,76171477274726773383766071),(212,1585405621929959504),(216,70730646787462470421659686),(218,139104932405362),(219,15637487750),(223,264949393471234821048244518918),(224,13356005718149585920045),(225,981884782714159158),(227,1020098863909233396537518063650),(228,13355924648407215857675),(229,842273747646120104),(230,886458767811997354467439075375),(231,37783175091530655351660599),(235,14832746689),(237,7505070978810781986962331767668786),(238,11585118260682304167978),(239,1053937981860438154),(240,1053944578930204810),(241,981870490338172944),(242,91277847448039477437923375),(243,7600927855354891853839),(246,224307083665484),(247,1135025313731919996),(249,3948067152569081397327),(250,11585073224685896048666),(252,579418808948415062281202778248),(254,1121499123834839191),(255,98967590625448),(256,1139547609016713330),(258,100954604150796859099545614),(259,465521978879489530049099808910),(261,9187316318855106994291),(262,1837523629656104985),(266,75264155635162102235725938),(267,14429610098),(268,8338914727846504489074),(270,70726772624412777812230184),(272,12987489712676319395894),(275,35737282355225),(277,11142189240628413808657),(283,13208413755560050876454),(285,481935193209790493),(286,11142698207316199915534),(287,7464223872398003729398358012690466),(288,7261682063565781206096727329161263),(289,7785363769252576936051),(290,8338910223695779127410),(291,8389263389),(294,579425458704555253046377447483),(295,916146359274931756155043266610),(297,468418346074177583),(298,2332742053813524032056022133964806),(300,481935193277063238),(303,9298086840444558327942),(304,109412398879115155631464527),(305,7261682063566002567025611843829807),(306,70729761343783771774623798),(307,990463861641951598581708652594),(308,100617462112370),(310,102816485367922),(312,102816619585650),(313,100617327632498),(314,102816350888050),(315,420),(316,819754100241612915),(317,1116994966531817529),(318,14315155341340563955791),(319,9335174026812032729202),(320,921139219441970303187357958226),(323,4243233054552609906714),(324,113809789468807),(325,115461137539186),(326,842269349062525062),(328,118209782112370),(330,102816619053134),(331,7121285479051029528691),(332,940910600817528784348730998849),(335,1017933926738837618),(337,1058467423098429554),(338,4665464296355363619331330242199607),(340,986399382491603098),(342,1711436585058656285),(344,842274297670394003),(345,981902378994466931),(347,12684107824),(348,138553096011863),(352,1012672735531907035205695103010),(356,309521281802273096545872601122),(357,842273197621600371),(358,1040451924875878514),(359,7464233779847474707332663978876962),(360,1837523629186318407),(361,66499000275189672045895722),(362,511805285337479959051515517612377982173218),(363,623987673857924007600215949328),(365,120410953146515),(366,1121499123901980838),(367,1116998272918495279),(368,1139531115939823763),(369,1017931725836279922),(371,74962034928281279789989975),(372,120410953375858),(374,6125901788082387373775800200724527),(375,136351656189999),(376,134155586650226),(378,134155586912370),(380,986406529451049053),(381,1540278906820018198),(382,183623744012302),(383,1414163272303001611),(384,9335174024062515200114),(385,276878198151856822737083150989925393887339331652485154),(386,4148442266206909739517772379501776065274740816),(387,1035883993750773815),(388,23287529552),(389,9298212975317508284491),(400,74053569468954403520233587),(401,1072111387911765729568161652753),(402,58830449360938),(405,8670811987839701573747),(407,68725651284027),(410,1035907085977919535),(411,517946396431958042),(412,66524816007216),(414,1612415116274950179),(415,20771621605574722358410737808524582946),(417,11807051182454293848111),(419,69519949787682791498457147),(422,1139531664957284466),(423,9335174024062179860594),(424,15906685155),(425,1139513522344231051),(426,76169411027718040785748122),(427,15436791910),(428,1504246261309063182),(429,138552827674704),(431,9298122869241442656335),(433,91280651690958681792700458),(434,47834259308566),(436,175926222970921),(437,486432194827878447),(438,116562259992721),(439,13826007121),(440,8486150822492593578023),(441,8486326530504804843567),(442,76472896883739457244954738),(443,75264118741675603345457267),(444,111234162470886656959111247),(445,307039356319764441765379637276),(446,1805998431794724936),(450,1824012830304206920),(451,1135009371148910650),(452,9335173996571838972018),(457,842271545871089778),(459,76170407278013652598087739),(460,827042477460455760500823244872),(461,76473745587108476802629746),(462,66525822722095),(463,6973639411135840378894),(465,1747451636638908488),(466,5030616995679154220846051546759210),(469,9335174021861613166706),(472,5131915129939209256279175743225883),(474,15705333875),(476,360328105585418254),(478,11437499272096421175334),(479,1504258906229694478),(480,1837523629186318408),(481,1769969634775760968),(482,105562780344367),(483,1751918947952836614),(485,13355929156954645700650),(487,2150183024433192946639856491315210),(488,963218299633486819998076321864),(489,41376968022170166469985702307890323514),(490,2211005499581924213504224828604426),(491,1504246261309030414),(492,3984960645111929495594),(493,7707625170669437038700102800736328),(494,1135012671697158205),(495,68726658138172),(496,106393958614767799460839503),(497,14698537099),(499,563013182521401386),(500,995415378242396298),(501,981901281160552563),(502,55497419007053436558229603100800909382),(503,23624130639),(504,1630361895557537869),(505,5302231054),(506,1117010915222438008),(507,1657383493724512333),(509,27649482800),(510,139100771664029),(511,792357796619792005222221922382),(512,76471273218936764126330934),(515,12415672380),(516,139100771729565),(519,1135024767667241104),(520,24696889423),(522,12322906976431257542726),(523,1824026575273435208),(524,1053947875585507377),(525,76473745623136726280667336),(526,120410953146482),(527,139104933027954),(528,13825605713),(531,500951145502305123277099262134279519723534),(534,4427677988837111758882),(535,129205234262155),(537,1837537374155546696),(542,139104664330354),(544,8389255197),(546,37480722275694266527842348),(547,100615448510550),(548,1441187618577834009),(550,76170370253893077633490999),(552,120410819158130),(553,224307083575321),(554,202317387800593),(555,309515236398254127075517857826),(556,963886882650996851),(558,12952674358),(559,1116993322700849286),(560,1116998823010779309),(561,120410684416114),(562,24696889392),(563,623992509044666608256260112438),(564,134704335839346),(565,1585367134056972342),(566,136905641074802),(567,986406529451376754),(568,792357796619918106011788296298),(569,990912328974418034),(573,247613398103517339262421909510),(574,8338914727844826472562),(575,9298212975323011579918),(576,138554371711148),(577,1135044010866016371),(578,846779546632380530),(581,247603725516224686323537100806),(582,416),(583,1396198901304148006),(594,12415672368),(595,136352327458880),(596,4575337524115909935184),(603,36271648864092855810228258),(604,7140032171785137712140367245467687),(605,12987642854856872558650),(607,428),(608,424),(609,940943844211168035737010921517),(610,8670811988389457387634),(611,111829918476949987696984103),(613,14362796096),(614,309515236398254119927551426594),(616,76171477031510404481728626),(618,981890282352779328),(625,623979815102064580937245974554),(627,105562847576092),(628,698121168120897578),(631,68727262240828),(632,111228776327861908565450799),(633,8080642281020415205514),(634,16712007737),(635,864793386929291311),(636,262473513392659557448776220682),(638,1504253408134668358),(639,9335110950026084720754),(640,50583642456090),(641,12323393399830327459919),(642,111228259602857261540180015),(643,7933027798781528637454),(645,1360122824748253219),(646,1425454),(647,23623073871),(648,68726658031664),(649,12765628834750780792858),(650,7505070978810781986970028349177906),(651,9298086797558168379439),(652,414374601393823761),(655,76471457997153916479946886),(656,76171477274726769692713015),(657,1139547610761887858),(658,842273746773524594),(659,15705358563),(660,120410684416142),(661,1859759),(666,1139535512979595432),(667,1135012667535532079),(668,12987566294214908985423),(669,981902930495455347),(671,101167351881842),(672,208915598712892),(678,827471),(680,8486322008206566809616),(681,12684107823),(682,136904701313191),(685,1040449725516800150),(686,124259646742642),(691,66525822722065),(692,1139547610627350707),(695,1139547610090717298),(697,1134986279256596529),(698,76169410843047363365789743),(699,463901001410535438),(702,69520134538887693346193522),(705,113262180573242),(706,76473745605121778149539955),(709,16644571200),(712,130305953980587),(713,12987642854854053462032),(716,96723252610727823995838523),(717,3394556729670939041817),(722,76473745605122327905419378),(723,76473192009122789901680778),(724,8486344547653704138899),(725,1139547602573336623),(728,11807033205442870738999),(729,916150893189923075180876161122),(730,136353804664890),(737,9187514439847530389539),(738,916152102263339167538985320498),(740,1121520566459342962),(746,16913350691),(747,120410953269362),(749,8117553798412569755763),(750,981902930159935603),(752,134697892593714),(754,623992510446619157856239665199),(755,7707625170669437038700102800777288),(756,569508639874179046496250413171),(757,1017933926738862194),(758,6863013045421294633075),(759,9298280535914895179891),(760,6899902034917157068915),(768,562985691509047338),(769,13724918087124272185396),(770,4362567727),(771,13724936103172250435636),(773,1139547610090455154),(774,1139547609687761010),(778,1099002568590942322),(780,118209782366265),(781,9334894774494520754291),(782,1135043461982617780),(792,864787346192810134),(794,1099002566443196530),(796,68726658236496),(797,842274297670320242),(799,517972787932479526),(801,28790456399),(802,14362984529),(811,753744),(813,2398346971951317467174),(814,481918149437308975),(816,14315123789751604543522),(817,856725237389638869256136818714),(818,13577366647032892629039),(820,15089887040847405711394),(823,63779392733266),(824,14630469719),(825,3547451),(826,963884131925835915),(827,103367400792108542871592982),(830,1135026966689980494),(831,1139547610761625714),(832,3514641),(833,14647165183078376472610),(834,76473192153242926384005267),(836,120409141239978),(837,14794739135668052885538),(838,614054529363309102598229131288),(842,139104932528242),(844,927841584031473712),(845,3350823),(846,35737819283481),(847,15503908999),(848,70730646814484068185931814),(851,12885614656),(855,118209782169742),(857,264946674421302480245042307086),(861,1139547610493157490),(862,3547447),(863,1121511768487010418),(865,3350841),(866,8634112159971199967296),(867,6936818045462168944774),(868,1139531664151781490),(869,136352328237113),(872,8634112156672665083962),(876,986406527370879090),(879,3547457),(880,3285347),(881,1049459124130234482),(884,80273610948709),(887,120410952876146),(889,986391135013691527),(890,68726658187306),(891,9298194926832661831741),(892,3383631),(894,3514703),(896,3187027),(898,702641815480746012),(899,3449175),(900,3514711),(905,3514715),(906,916177787583101432530488442964),(912,68723839295535),(913,986403780672577675),(915,1053922586415644778),(916,842273745968218226),(919,4237642543515028428393852107909265964690407458),(921,3449191),(922,88859922021831174867181574),(924,1049465171444301974),(925,1139547611298758838),(926,626468388938715869480406302854),(927,6936818045460558168178),(928,4362567728),(931,9003065053099081228402),(934,76473745587107379573063794),(939,1062978718233084019),(940,846779544618819726),(942,1139547609687883890),(944,8633923006042299809964),(945,864787345521631296),(946,3449203),(947,864793943195304000),(948,8486466157489234174016),(952,102814740168732),(954,539799891323669417044549828634),(956,8338910223695174844530),(957,1135012669683376192),(960,1053963273782313099),(963,6107562013),(964,8634062630277010899082),(965,70729060313450380912541810),(966,26391433527334),(967,255041945181199821217651351566),(968,6107537434),(969,1441187618846343197),(973,6936818044912748806259),(974,569508639911113083534869594227),(985,569516196250901509626647462003),(990,80273610948632),(991,968376736503914610),(997,8634062628076712550547),(999,986406528176316550),(1006,35738087718941),(1007,76473192009125538680750227),(1015,66524816007215),(1016,8338896710697806643314),(1019,837770147146031219),(1022,63779392602162),(1023,579422134970316159343226077299),(1025,819735405792378934),(1027,837749804301860922),(1032,927821796849270862),(1033,139104932921458),(1036,981864992377716826),(1037,139104932520117),(1040,7600923328665922953231),(1042,68727262240860),(1044,1035946124077547667),(1046,995415378779332754),(1048,9334921798841533825192),(1049,129204830519342),(1050,138553096110160),(1053,57179906629649),(1054,1695790),(1055,12987642871351694966928),(1056,6899902032168378056819),(1059,1058466873409724530),(1062,833262149740863630),(1079,842273747645841542),(1125,138553096110173),(1136,7261850416460390495037289012781098),(1140,100616790794378),(1152,13429788191944845393964),(1153,986393881913376832),(1156,183623744045126),(1159,14430126151),(1160,16644276252),(1161,16644784218),(1162,1035883995227152407),(1163,16644882534),(1166,837755298839748666),(1167,3383599),(1168,113262583226432),(1169,16644685916),(1170,104580127104908851625443387),(1174,486439342593024047),(1175,102265117949968),(1177,127008022782102),(1179,1892398),(1182,11142297321521979711530),(1183,136901480063142),(1184,95667175825468),(1185,175926222979119),(1186,193520154042397),(1187,11142315338119512449038),(1188,96723216208178772049739824),(1189,7600923335263932358715),(1190,8634004010904221769771),(1194,120960977576075),(1196,118211393020039),(1198,139104596893867),(1199,2398346977998698528794),(1201,963850593868234838),(1202,3514721),(1203,414374600789917743),(1204,193520154042445),(1206,981890277923299383),(1207,3449143),(1208,3383643),(1211,1657384041802375185),(1212,1134987379708313724),(1213,864771402066083904),(1215,1121530463137489065),(1217,96217066496016),(1218,3481903),(1219,8634112154473641828406),(1224,130872972157190267312922638),(1225,9335151499467107565724),(1226,968374534997622918),(1227,968374537145409671),(1229,968374534997680271),(1232,113809789468811),(1234,3547439),(1237,3416445),(1238,963870386151342219),(1240,129207382007947),(1243,1139516821147631770),(1244,118211392782471),(1245,806229005225246854),(1246,120409073827982),(1248,14430101639),(1249,864771402401169472),(1250,824241204979908742),(1251,102814740168794),(1253,102816082477195),(1256,7932942225992777425031),(1257,2398346971951317434382),(1263,8486340029205837258813),(1267,9298212941231439749181),(1271,856730678146176996341057290266),(1272,1135026962529230864),(1274,3481969),(1277,16644808910),(1279,120410080493651),(1282,1558295504352665629),(1283,8486484158686758821927),(1286,1139547610761617589),(1291,8633918497494601515146),(1292,14429577351),(1293,12322888959833657188366),(1294,14698602643),(1299,129205167079563),(1301,13355929156955920621615),(1305,193530691174492),(1307,9298145413631751454874),(1308,8043708243427744768027),(1312,481917599077490714),(1313,1441220604597755933),(1314,23623073872),(1315,120960977617083),(1318,2031703),(1320,2031830),(1322,13208332681418425950255),(1323,111230326025554214737625135),(1325,14362984526),(1330,1657391190238421009),(1331,139102985822269),(1332,16710967353),(1334,986406529451647123),(1335,1049465171444646094),(1337,3481963),(1341,3416427),(1342,15704342615),(1347,120409074057386),(1350,118207835955342),(1351,1121514518809747513),(1352,15571009720),(1354,1135022565288525917),(1358,1139544860908855483),(1364,1657393389530382384),(1368,8154397743114857177230),(1370,120410617782426),(1371,113261912137782),(1372,517964540790104090),(1373,8485795039221945589799),(1375,1630371791766306890),(1376,136352328261805),(1382,869297544030929050),(1383,139104932905173),(1388,9039899997201130422428),(1393,1139539913039519898),(1397,4612095889978306289712),(1400,1139513521673158810),(1401,486432744583692336),(1405,864791189852258327),(1406,120409141239986),(1408,139104932528309),(1410,1925166),(1412,202317388111945),(1414,202317388120143),(1417,9187577553474702426318),(1418,8486430116046624153744),(1419,4362534960),(1422,12765664863547799822362),(1425,14430126215),(1431,109413756493959),(1432,136904768413865),(1437,6979977264),(1445,1504258906229694538),(1448,14430027911),(1450,127008022913159),(1453,4362534959),(1461,120410617364573),(1463,123617277192009961460531234),(1464,124806851911818),(1465,105565264421038),(1466,1121502422705283248),(1468,1053937981860438159),(1472,981886983818403975),(1484,106115086336016),(1485,8634098644228005576842),(1488,120960977551547),(1490,118211392749703),(1493,1657393389530579023),(1494,1139544861848600780),(1496,136905574121529),(1502,1035943925054292115),(1507,14429085767),(1511,1711436585663029340),(1518,100066094661648),(1523,1630361895557636173),(1528,1139516821147566234),(1529,8523364136589078970506),(1536,101167351947411),(1539,1053958323832209555),(1545,1666466566462398514),(1555,1441220604597854264),(1558,75264192600716640523985070),(1559,1139539913106481325),(1560,1139547609687875765),(1569,968376736504135827),(1571,1135043460975263849),(1574,16644489270),(1575,136904701305001),(1577,828762948495360138),(1579,15089887047994768236578),(1580,1117021365884239977),(1585,103366643605651),(1587,1139540462795194525),(1588,100615649910926),(1594,1441187618846318617),(1595,120410617757883),(1596,102816485294234),(1599,842273196279382070),(1605,11142315338119445094414),(1607,136904768422005),(1614,6899906535768877908119),(1616,98416425255046),(1622,193522435842065),(1623,1135035763588415581),(1626,118207634554904),(1627,69518621698681120282239015),(1637,1693419988130259000),(1641,1058466323049701515),(1648,120410617364555),(1651,136904701386921),(1652,108203104088588605979025455),(1653,11437499272096421175318),(1654,1121521114201645228),(1662,846779546028318867),(1665,8486430115490425069607),(1667,1139516821147631786),(1670,8633913996085943459883),(1671,8043483057952845250653),(1676,175926223011887),(1683,6863017558368784269427),(1699,108211921663782136115421222),(1700,9150639005135377129515),(1703,921139219441970303187357696050),(1704,1139544861848379573),(1706,413),(1707,4362567736),(1708,950361788171845811),(1709,128658297176111),(1710,432),(1716,1360122824748220430),(1718,927820693310414895),(1719,1360122824748253222),(1723,14362820666),(1725,16644685902),(1726,16644522042),(1730,16913465468),(1732,1135020366264770638),(1734,16913186940),(1737,15435874391),(1738,91281943089141334170525734),(1744,85771571306524),(1746,14362574876),(1758,981886983817895994),(1766,15705227370)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeee22182ad0f6d 0xe1c1cb835b1b42 0x355400f877f089a 0x50c0a285b901ee) (w 0x151415f83bc803f 0x112c3fe85e30c0e 0xdf41c5876b0926 0x1f641fa84af07da)) (q (w 0x244c48b89b106f2 0x1e1c27585b70a9a 0x35f44888a5104b6 0x1bf431b85791af6) (w 0x357435e84bf12ca 0x9dc3b28d550ea6 0x108432b847709b2 0xe2c5a88806872f))) (q (q (w 0x12bc27583ed143a 0x1f8c48e8d771362 0x21cc4368dbd0f86 0xfb623b84d90af2) (w 0x1ec11781790421 0xfd63f487970fe6 0x174402081eb0889 0x1d4c3e48d6d095e)) (q (w 0xa9a0f5c4771aaa 0x10c606b80ed196e 0x112c3fe85f30e75 0x28742868431092a) (w 0x357435e803b0b76 0xd5a222c9b10b6e 0x11140288a5b02e6 0x1d4c4b28579096a)))) (q (q (q (w 0x96c2db84d91aaa 0x12fc37e839707da 0x50c0a284210cae 0x1ec1eb43ed803e) (w 0x143429d81eb0716 0x15e401d85bb159e 0xacc25f86fd0c6e 0xe5c2db83ed03c6)) (q (w 0x51421081430cae 0x11046c241eb803e 0xe842f742b39222 0x10c412f8377092e) (w 0x16dc2dd8a1d0a1a 0x13646c489b10566 0x11346ae86570d7a 0x7ac061825b06b6))) (q (q (w 0x7c0a284210286 0xa1c095865c83d7 0x245c1bbc5bf0a1a 0x8ec48985c50a3a) (w 0x35f44888d7b04b6 0x9dc3b280f70286 0x10840f5865709b2 0x22ba1cbc01f028a)) (q (w 0x22a42e2851d06ee 0x21b43f4825b0f0e 0x9dc3b280f70286 0x10840f5865709b2) (w 0x35da1bbc01f028a 0x13a426943ed87a6 0x1bc41cc83c90b02 0x1f4c27584af0786))))) (q (q (q (q (w 0x171428e8d930fe6 0x9dc3b284bf0dfa 0xe6612d847709b2 0x369420a838b0b09) (w 0x112c58943c38fda 0x14420ac5e30be6 0x2334251851d049e 0xe641e1823b0f9a)) (q (w 0x12fc37e83ed04b6 0x104432b82770eca 0x109a127cd550ea6 0x1bf42df850d03ce) (w 0x1d4c6ae89a5097e 0x299c16941e79aaa 0x16fc28681c50cba 0x12bc1e842d384b6))) (q (q (w 0x1ee41e6827d0946 0x195c25f86fd0fda 0x14340338d9484fb 0x9f411d88170b7e) (w 0x93c29e81e705a6 0x269407b81430822 0x13646aa87531aba 0x51421081eb0cae)) (q (w 0x19e1bb8397003e 0x157c2d983810905 0x1fec3f986390a3a 0x1dac2f9830483cf) (w 0x12bc28e837d0bbe 0x91c27587db11e2 0x11dc13b876503ce 0x195c6c482b306b6)))) (q (q (q (w 0x114c15f866883cf 0xfdc3ed87b70466 0x18cc2af86391676 0x33ac15382bb033e) (w 0x97c08e850301ae 0xacc50e81e70d3e 0x362412d854d0baa 0x19c061835b089a)) (q (w 0x51421081430cae 0x1af425f86fd01ee 0x7c6aa87531aba 0x14e4489401f83d6) (w 0x12fc4b28d7b14a2 0x10840a189110f0e 0x19e00f85b9028a 0xd440a2817b0a45))) (q (q (w 0x16e42db806704fe 0x232a033c01f0076 0xd6c32b84d9108e 0x5140a185b90842) (w 0x2812033c01f00ce 0xb43f889130896 0x244425f871314a2 0x19c293803b1afa)) (q (w 0x244a061c01f0286 0x2944488823b01c2 0x12fc4b28d7b1afa 0x7c01d81430b7a) (w 0x30e061806701ee 0x3863058d590add 0x384293854f1025 0x30c033803b02c6)))))) (q (q (q (q (q (w 0xb402840c3803e 0xb43f6411d8946 0x1fec3cb8da5195a 0xd6c01688d482f7) (w 0x1dfc1dd8787055a 0x12fc4b2817b1aaa 0x5140a1838702f7 0x1fb20cfc03b0a4e)) (q (w 0x1fc1ad83c905f2 0x1e5c6d08abf195a 0x29ec25f89650ff6 0x155c2eb41e7891a) (w 0xeec1ad86571196 0xec0bd851b03ce 0x50c6aa877f070e 0x7c061819f028a))) (q (q (w 0x296a00fc06701ee 0x3384192406786be 0x9dc3b285e30896 0xef426386268187) (w 0x7320bdc25b0bea 0x357413b86bd0e66 0x73612d85c4833f 0x6620c2c1850a19)) (q (w 0x63428641998412 0x25e04b850c831b 0x77a04ec2090139 0x75428641df8412) (w 0x246048850c83ab 0x1432046c08d0a19 0x86c28641e7843e 0x86e104824883d7)))) (q (q (q (w 0x65210fc2090495 0x14ac28641958412 0x8ee1048c068467 0x17a2124c2091779) (w 0x17c4286424b8412 0x97e10485a6849f 0x143213ec7630a19 0x265c28642b3909a)) (q (w 0xb4e4c1850c857f 0x143217ccc530a19 0x8243a3430599fa 0xd6e104879c86a3) (w 0x14321afc2090f65 0x8245bc4207840e 0xe1e10485a886ef 0x1cf21cbc6c70a19))) (q (q (w 0x272c28643998412 0xac6158850c8777 0x285a1e1c6310a19 0x8243c543d18412) (w 0xfde104882887db 0x1f7a213c2091629 0x8243b044318412 0x4861048120888b)) (q (w 0x1432226c20916e5 0x82434244918de6 0x127610489408937 0x20a259c2090af9) (w 0x8240fc40838412 0x34e10480d283f3 0x143211ec2090479 0x424286428d851a))))) (q (q (q (q (w 0x1e603c850c8213 0x143201fc03f0a19 0x82408342cb8596 0x8261048c2c820f) (w 0x1432105c20b0a19 0x1c4286434f869e 0xec0b180e080e3 0x130c128865c82c7)) (q (w 0x19a2193c72f064e 0x4a40de867303ea 0x1046ae840108a6 0x159411783f3097e) (w 0x1ec2db885f1076 0x2c142dc8855086e 0x1f8442d8801109e 0x1f040a2879f0286))) (q (q (w 0x4a600f803b10c2 0x13b42dc805710a9 0x50c3f0812910ce 0xec43081450f3e) (w 0x27040184057803e 0x40b18543143a 0x128c43285d30f1a 0x343422e8a65045e)) (q (w 0xf8c6aa8753107a 0x217c3e081450f3e 0x15e4293803b003e 0x110c3c3412980ae) (w 0x50c3f0812910b2 0xec00f81450f3e 0xf7c02b41298b7a 0x4a443384ed0652)))) (q (q (q (w 0x7c42781430fc2 0x176438a41298076 0x1c044c382810b8a 0xe141d1805f0eda) (w 0x12c426c84eb0002 0x1d9425584af0946 0x1f8442d82770cae 0x15c2bc87c10286)) (q (w 0x1e7c0948855086e 0x12d401d801f028a 0x1ec64541638c6e 0x58c6ae89a5126e) (w 0x4a442a8057109e 0xec00f81450f3e 0x58c123886682c7 0x215421b81430fc2))) (q (q (w 0x7c0a2879f0252 0xc2428941638076 0x58c42c80ff09c2 0x15c0948855086e) (w 0x50c0a287e10f3e 0x7e01d801f109e 0x222444689210951 0xbbc5824057803e)) (q (w 0x15e402b80ff8536 0x224a02bc5b90c6e 0x15e00f805701fe 0x8d4118831905a9) (w 0x355419c8d570ee6 0x5cc00040ff858e 0xb040bd41298a72 0x1d9421985cd0a72))))))) (q (q (q (q (q (q (w 0x221438c87730d7a 0x9dc256865713ea 0x221c2508d551aba 0x220c2b080610982) (w 0x22244468921112a 0x15c00f88691012 0xde447841638b72 0xc7c38c8753116e)) (q (w 0xb1c6be8d571aaa 0x15c2bc85b902c6 0xc7c36a85b082c7 0x21f444988fd1aaa) (w 0x15e02b801f02c6 0x332c1de80af0541 0x357435e8d550ee6 0x15840bc85490a36))) (q (q (w 0x2be36582770e66 0x18cc3178c1314dd 0x1bc2d2804282c7 0x17745678062837b) (w 0x24f402783ce83eb 0x13e40288770aee 0x37c15d81630001 0x5e428782a1054e)) (q (w 0x2234441892104b6 0x7c43488091112 0x1af46aa87190536 0x1d9425f86fd1aba) (w 0x14b42ef424784ee 0x170c34142a18a66 0xfe4480804f0e9e 0x2cec2e7853103e2)))) (q (q (q (w 0x1d4c31b84f50abe 0x8b46ae89a51aaa 0x18141b48b5b0506 0x7c61238d550daa) (w 0x21a4446807d1105 0x42d5807d803e 0xa6c2dc81f1037a 0x7c602b8b050af2)) (q (w 0x18141b482bd009d 0x21cc43484f7045a 0x26946aa86d5003e 0x157c647404f9aba) (w 0xe2c225854b0ffa 0xa9c06b8497092a 0x9dc3998d5d0d7a 0x1b543908342848f))) (q (q (w 0x91c00042c19aaa 0x1841de81730576 0x2254441892102f2 0x1c6412d829b111a) (w 0x357435e8d550ea6 0x16e416084bf0dfa 0x15e400f8b05009e 0x133a02bc1f100ae)) (q (w 0x2aec15342478896 0xc2629c800085ab 0x15e44788129116d 0x1bf46aa87530e32) (w 0x220a094c4b5097e 0x15c14d807d0612 0x2c146aa8719003e 0x16e409487210b72))))) (q (q (q (q (w 0x13c02b829b03e2 0x221a02bc579160a 0x1f644a892100c2 0x1fec03d814113e1) (w 0x235401b85770a1e 0x239c4788537116e 0x1f46aa8719105e 0x15c2dc807d0e42)) (q (w 0x15e400f8b05009e 0x5d4334404f83e2 0x36463a83bd0636 0x355436a820d058a) (w 0x1d941508d5d0d7a 0x1f6c02bc25b04ee 0x1a743ed412991aa 0x16dc02741758302))) (q (q (w 0x6740a5801c809f 0x2c5c1de831b0632 0xa846ae86bd1aae 0x7612d82770eca) (w 0xaa20cec965107d 0x8b42e741f1821a 0x178c07c89fe841b 0x9dc3b2825b066e)) (q (w 0x21a40448b5a8553 0xaf41814089803e 0xc0e5ad860506d2 0x106a052c16f0149) (w 0x2c2426643098702 0xa941e980008653 0x13c43c829b10da 0x1712152cd7d107a)))) (q (q (q (w 0x2484362865709b2 0x23aa19bc2770eca 0x1c6447a88b106f2 0x7321bccd550ea6) (w 0x23ba0e6c2770eca 0x27ec0e643a3868e 0xa6c1bc83a30a3a 0x96c41e83370c6e)) (q (w 0xf3e00f804f054a 0x1e4c20c81410fe9 0x40b182bb162e 0x1b5445888eb02e6) (w 0x1bf46aa87530e32 0x12d413b8765097e 0x12241428cea82c7 0x2c4c3b680011a9e))) (q (q (w 0x195c1f883b3070a 0x112c23a85f309b2 0xa6c2f185df039a 0x123453d8d5d0d7a) (w 0x9dc3b2825b0542 0x720e6c61f0c6e 0x58c0e6851d060e 0xa6c00f8337079e)) (q (w 0xa9441e804f04b6 0x93420a81da82c7 0x9dc3b2858b0d8a 0x8c418c848a839b) (w 0x355c0a5817d0166 0x1af41de8ceb162e 0x1d9412d82a11aba 0x355436a836904ee)))))) (q (q (q (q (q (w 0x38c1c682588167 0x2cc31182c511a6 0xa8401084350392 0x1d942ef85e308ea) (w 0x29ec5f3825b04ee 0xa6c1d1851d091a 0x8425082e68043 0x1f52010c3791246)) (q (w 0x22c447588cf00ae 0x2c4c28a40579046 0x1db2126c2770eca 0x46a7849f070a) (w 0x2f9c0598b13057a 0x17cc126850f0392 0x178c2ef844b08ea 0x355438c829b0a3a))) (q (q (w 0x96c150848d14f6 0x2ce30f82770eca 0x25a412c84db05a1 0xaf421a850f18ae) (w 0x7445781c7119a 0x355438c80b3103e 0x9dc3b2825b0542 0x73401080570c3e)) (q (w 0x7c31b883d02c6 0xa9412d804f0536 0x3e408684e28043 0x13640814057803e) (w 0x2afc28785e30792 0x2254441888f0d8a 0x9dc3b28d550e32 0x69a059c48d14f6)))) (q (q (q (w 0x14846c283a302f6 0x1af46aa87730536 0x13c13b87651aba 0x1c645b5850e8207) (w 0x14742f1844b1aaa 0x58e12d82770eca 0x167c19785fd0651 0x177c0b188b70382)) (q (w 0x123453d87530a3a 0x9dc3b2825b0542 0x58e6aa86d506d2 0xaf45d58231096d) (w 0x7445788f1038e 0x35543a985d502c6 0x2cc081861f0342 0x7c12d8057107a))) (q (q (w 0x76152804f0042 0x15e4788129116d 0x304197808b13e1 0x35543a985d500ae) (w 0x7441e807d0342 0xa940278021003e 0x221c130888e803b 0x8644688951106)) (q (w 0x6fc345825d04cd 0x35a46b781e90032 0x15842b28d19057a 0x21e443484f702f2) (w 0x21cc43b86d10482 0x1b5414d801f100a 0x1ccc6ae89a51aaa 0x7402782770eca))))) (q (q (q (q (w 0x7942e38a2a80af 0x223444786c504c6 0x13c3ea408b8536 0x22c6aa86d50892) (w 0x123453d801d00ae 0x35744d282770e66 0xef2059c01f009e 0x19740bc81e506c2)) (q (w 0x319c503410384b6 0x56c0bb859d0202 0x2d6c1b48d6f047e 0x40c1a389df045a) (w 0x142c18b83190636 0x2cc0e282870cba 0x15c12d82a10116 0x1d4c36a829b003e))) (q (q (w 0x357435e89a51aaa 0x29ec13b87650e66 0x18dc00e804f091a 0x7c045886880af) (w 0x9dc3998d5d134a 0x74027848d14f6 0x1cc214886c8117 0xe2c1e484130856)) (q (w 0x295455f86651ad2 0x1b4443c887f02f2 0x26946aa875310ee 0x29ec13b87331aba) (w 0x22c00e804f091a 0xb0400e40b380ae 0x7605980570116 0xaa44434057926e)))) (q (q (q (w 0x9641e4857f0af6 0xedc1d78b0d1212 0x12fc37e8d550ea6 0x2ce0a6850a8117) (w 0x40e2cf8331047d 0xf2a094c08900ad 0xec4095837b0b42 0x2484287808b08ee)) (q (w 0x1c6400e85bd1106 0xa842468a7b1aaa 0x71431b82770eca 0x223c32e8317050e) (w 0x4a412d801f009e 0x8b44a4408b80ae 0x58e14d82ee8257 0xa846aa86d50605))) (q (q (w 0x2cc13b876504b6 0x19320bdcd5d134a 0x16741e380b70bc2 0x198411f8177009a) (w 0xda44a18d6f128e 0x35543a986d5045a 0x2cc13b87650542 0xa1c0e28d5d134a)) (q (w 0x197418d8319062e 0x58c30f817b04b6 0x7404586370a7a 0x141200ec12900ae) (w 0x504026c7a30886 0x19cc0238d550ea6 0x7444a825b1aba 0x13c094801f111e)))))))) (q (q (q (q (q (q (q (w 0x73c47b404780ae 0x9dc3b2825b0542 0x71430083428117 0x96c00e80470116) (w 0x15c6aa86d50252 0x15a4070401d809e 0x13c14d80478c16 0x22e1198057803a)) (q (w 0x11e430140b79afa 0xedc31c40e1904a 0x1dbc0708457087e 0x187c07e832d16de) (w 0x21a443988051afa 0x355436a8369003e 0x21fc00f8869003a 0x2de0278879016e))) (q (q (w 0x16744b283ef0a45 0x4a668c836b0dba 0x19fc26c859d1259 0x4a609483170eba) (w 0xd62044c089016d 0x25dc03d84390afe 0x158407f40b78456 0x5ee00f858a82c7)) (q (w 0x208c62c80ff11e9 0x1e640b141a191b6 0xce411c87af0f5a 0x58c0a0891082c7) (w 0x355436a82c70f26 0x38c11c869c82c7 0x9640a0838d0f6a 0x10d44b484db0ff2)))) (q (q (q (w 0x234c45a8923006e 0x58c47188ef1056 0x1c64000802d107a 0x149c0bd81a11aaa) (w 0x7404486370536 0x91c1b24037809e 0x2d2c26c80df0792 0x54c49184350722)) (q (w 0x238c477882b116a 0x1bf401b883d0942 0x224a01bc04f097e 0x2be14d888d015e) (w 0x1fbc0d0822d05d9 0x18dc044801d015e 0xdc0278d5d134a 0x2be49b8037803e))) (q (q (w 0xe9400d810107a9 0x5dc14e816d1482 0x35bc11f815b0e5a 0xaf418d8669038e) (w 0x4ac1b488e31a92 0x8b43f78b5b0c0a 0x1d4c4d2817b0166 0x2bc6aa8d5d0daa)) (q (w 0x22400e804f0536 0x6e01b853d003e 0x6a01bc92102e1 0xe402b408b8116) (w 0x6c01b804f0036 0x742d5801f003a 0x3fa00dc08b0036 0x69c61388e7188e))))) (q (q (q (q (w 0x1b542ea801d0a42 0xe6044804f1aaa 0x20f42b08bab07fd 0xe444688951126) (w 0x355436a875308e2 0x7c027801b0536 0xf244704057926e 0x167c31c84f10b0e)) (q (w 0x223444a88930ac2 0x35744d287530072 0x123453d82770e66 0x355436a8471038a) (w 0xa6c027801b003e 0x224a01cc0570112 0x2d6a045c895064e 0xe429e808b0a42))) (q (q (w 0x1dfc53d84710baa 0x355424686d50ea6 0x22400e829b00ae 0xe600f804f0036) (w 0x1f1441e811d00f9 0x13c00e829b0a4e 0x15e49b801f0036 0x1a2c20b876b01c1)) (q (w 0x774114822502b6 0x1d4c33983d91612 0x22346aa8d5d0dea 0x202401c861f003a) (w 0x6c44a859f1112 0x223c0448057038a 0x7c2045c01f009e 0x137c20b8887075a)))) (q (q (q (w 0x1f941e4876b01c2 0x7742c3872b0dc2 0x19cc53d816d055a 0x357424686f50efe) (w 0x7142cf88891aaa 0x22400e808b0a7a 0x13c44780390c3e 0x15c00f801b112a)) (q (w 0x5f41c7854a80af 0x41410e85c711d6 0xcfc16484e509f2 0x19cc2ea832f0462) (w 0x60413b87331aba 0xaf43bf831f0a82 0x355436a8c270586 0x5042b981748117))) (q (q (w 0x7414d802d02a2 0x13c29380570112 0x363400d883d116e 0xa746a3402d8036) (w 0xbfc2e3872d11d6 0x22c19f8c570592 0x1ccc6ae86730baa 0xc7c2a0818104ee)) (q (w 0x1b5461382bd0efe 0x22400e802d1aaa 0xe430f804f0036 0x22200ec93700ae) (w 0x15c116801b02ea 0x1c8447b401b803a 0xb600d8832803b 0x137c0308b090bcd)))))) (q (q (q (q (q (w 0x21fc438859f0073 0x1d4c439887910ee 0x221a027cd550efe 0xa644787a30052) (w 0x15e46780c10f55 0x119a044c3830611 0x6c00f879f0886 0x59c0a08b808117)) (q (w 0x299403687a301d6 0x2be00f888d1126 0x92a06fc721059d 0x3bc35783730192) (w 0x6c16f88508193 0x23aa070c83d003e 0x1d4c46d887901be 0x35744d280b31aaa))) (q (q (w 0x7c13d84f681bf 0x40603680e081ff 0x224c11b816f0fed 0x16e400f888f111a) (w 0x41607082770e66 0x476520825106c5 0x37c07fc0ff038a 0x20f46ae89a50b72)) (q (w 0x384075828901f2 0x23d2095c101020a 0x4ac43e8d49023a 0x3ac14480f9020a) (w 0x20f46ae89a50202 0x2902082c0e10b72 0x1abc1b980f904a2 0x23c067411d81de)))) (q (q (q (w 0x86405740cf80e6 0x20f46aa87530996 0x41407085b90a4e 0x37e06f88f4820b) (w 0x37c6ae89a501fd 0x3ac14480f901d6 0x16e441e81050202 0x13a06fc5bd01c2)) (q (w 0x37c30f883d0b56 0x15bc0118300809f 0x3fe141810281c3 0x802080c82d00dd) (w 0xbc2081c27308c6 0x40c082c15902ae 0x40e20f802507c6 0x40e0818acf0e99))) (q (q (w 0x349c1ad81ad1661 0x4ae41e80df1036 0x21fc1ee80c1125d 0x1d4c2dc88790256) (w 0x8b415d8d550e82 0x7c427886909ee 0x2162060c83d0036 0x1f8409683c900d2)) (q (w 0x8b43ee878d064a 0x261c2f28d0d10c2 0x20f400d801f10a2 0x4ae353805080d3) (w 0x7c44780cf023a 0x20f46ae89a5004a 0xc84393412d81be 0x35bc6b481c500e6))))) (q (q (q (q (w 0xaec693816f0c5e 0x206c01283e316b6 0x20f46ae89a500d2 0x324028415181be) (w 0x17cc17b807300d6 0x5bc3178d6f1ad2 0x2d6c30282bb1a4e 0x2694034881b004a)) (q (w 0x54406f883d1aba 0x3042dc8069025a 0x4743908d8c8193 0x4b44d2801d019e) (w 0x9441e801f1aba 0x37c06085b900d2 0x11c43340698192 0x7c428884f0e42))) (q (q (w 0x1a406f883d0036 0x40a023c5b90a4e 0x132060c0df01c2 0x223c44a82ad09ce) (w 0x32641e801f10d2 0x9402783e3100d 0x35543a9877f0192 0x1a429380c101be)) (q (w 0x3632027c5b9008e 0x743908093023a 0x324012804f0aea 0x37c6aa87530efe) (w 0x149c02380c1107a 0x14fc00f80690b72 0x1dfc0648b5b0576 0x30441e8d550ea6)))) (q (q (q (w 0x1a42dc8527008e 0x11e07a813a803b 0xaec0398c0118d1 0x72027cb5b1322) (w 0x13c6ae401d8b7a 0xf5a027c22d01ca 0x6f2034c211014a 0x822049c01d0b6e)) (q (w 0x240c33140a58ad6 0x1254281844b01f2 0x74441807101de 0x214425f87130dfa) (w 0x1cd2060c01f0036 0x1a842a3869b0032 0x1443b481ed077e 0x223c3628be70182))) (q (q (w 0x1bf43998a7b160a 0x12fc13b848d0cae 0x214449080b1111a 0x6c00f88891106) (w 0x6c6264019803a 0x63407585ec8163 0x2c449b806d000a 0x3060e188668163)) (q (w 0xa0458b844b151d 0xdf463a876b18ae 0x16cc1d680e30782 0x200430f898717ce) (w 0x11dc243886110b6 0x1d944278d550daa 0x6c2468a7b04ee 0x1b542cc8937003a))))))) (q (q (q (q (q (q (w 0x213c0588d550cae 0x7455b802d10c2 0x992064c01b0032 0x6c433808b0282) (w 0xf242ed408b803a 0x7cc5a58859019f 0x219c49b885f159e 0x1b5437e84d90b32)) (q (w 0x1446aa84bf0cae 0x2adc01688610192 0x7400d884f10aa 0x364a016c0b10032) (w 0x296c3ed806102e6 0x35543a987190946 0x3622030c4bf0dfa 0x108445b832f0282))) (q (q (w 0x32600e84350b06 0xf040a084fd0f4d 0xc7411c8c57032e 0x6c41d6852d04ae) (w 0x19bc3fe8d57162e 0x17cc15d838b0752 0x53c3158633092e 0x195c37e876508ee)) (q (w 0x125422584bf04ee 0x42206fc0ef003a 0x38607782db0f9e 0x1abc046842101bd) (w 0x5bc070819b0196 0x6424a87390486 0x7458280b10416 0x24dc01680ef00e2)))) (q (q (q (w 0x1c600e8a5a805b 0x33c3e640cb805a 0x37341ab81f31696 0x12fc37e8937159e) (w 0x122067c43500a2 0x1f6c2888433046a 0x127c26c80cf00c2 0xcf428784110946)) (q (w 0x1d4c39980cb086a 0x24dc6aa82770e32 0x74582802d00a2 0x2cea00cc0b10032) (w 0xb61168b5b14d2 0x6455b839d10ca 0x6c00f8851003a 0x90c499835e8093))) (q (q (w 0x1240778497092a 0x253443640b18032 0x252c4af40cb803a 0x7c4368a390196) (w 0x249443640cf803a 0x259424a850f0896 0x346436a86dd12e2 0x7400f88cb07ba)) (q (w 0x14400f86a681bf 0x35ea07ac0b101c3 0xc6c3464103803a 0x69414185b50946) (w 0x2d6c302839d1676 0x14400d8103086a 0x6407a822d0162 0xe74415842c8207))))) (q (q (q (q (w 0x2a42084c435045a 0x206c1ad8d27035a 0xaec00e886d0a2e 0xb6208ec01916b6) (w 0x10b40f685650d86 0xfec21a8b3b0946 0x11945ad86050506 0x4b61168d550ea6)) (q (w 0x14f42db80cb0305 0x4b4436811d0636 0x269414184650166 0x35745ad86050ea6) (w 0x8b4081861f1aaa 0x6c058805101ea 0x66024801d0032 0x195c03e810d0ef5))) (q (q (w 0x74490801902e2 0x9f4357817b003e 0x6c00f88510522 0x12600f812b0032) (w 0x1e1c2b38bdd0fc1 0x17c42c801d156e 0x124432801b0032 0x740de40b18036)) (q (w 0x2c4419808b126e 0xaca045c0190036 0x9a456082f303c2 0x25c58282bf05f2) (w 0x7c148806d0006 0x50425d40b1926e 0x143c1f081711196 0x64148886d0b06)))) (q (q (q (w 0x32e00e8d550e32 0x3d600c841d0115 0x8e458281810615 0x5041c589f11212) (w 0x195c33e88cb092e 0x3d4021806f0192 0x12425f86fd0196 0x22c00e80b101de)) (q (w 0x219a045c9370032 0x216c40082c902e2 0x20cc43084a110ca 0x7400d884f156e) (w 0x22c02880490032 0xc7408687f88163 0x12846ab887d05ce 0x4fc15d8b05003a))) (q (q (w 0x14075809705f2 0x144024806d0006 0x3d649b80b10116 0xe6c27d84c90785) (w 0x40e20f862f05ca 0x40408182ab0c5d 0xd3c29382f1019a 0x40e582841f1036)) (q (w 0x128c3ed85990f85 0x355406486d500c2 0x40c00e80510092 0x6404580b101ea) (w 0x219a024c937003e 0x21641778aeb0252 0x215455b805f045a 0x6c00f8851109e)))))) (q (q (q (q (q (w 0x1d4c0574061803a 0x22e0778d550dde 0x2d6c15d8b2f092d 0x1b4045804901de) (w 0x22e024801900c2 0x2d4447809300f9 0x21a4441841d110e 0x124030801d003e)) (q (w 0x145a049c08b0032 0xb5c0658d5d0646 0x6f407780df0282 0x22c20e801f003a) (w 0x24c116801900c2 0x24e528808b8092 0x145a057c08b01c1 0x6400e886d0b56))) (q (q (w 0x2694059812c8163 0x2c4059c01b1aba 0x144049861f015e 0x2192045c0490116) (w 0x7400d8ab7073a 0x50437780ce8127 0x7445a839d0842 0x24c07785b7045a)) (q (w 0x22c00c804902f6 0x14f4024817b0212 0x208435940938116 0x221c0098141078a) (w 0x24842db888f083a 0x7c434888310a2 0x122009c01d0036 0xe2200dc01900c2)))) (q (q (q (w 0x107c30686c912fe 0x21b40678721116e 0x15a030c22d003a 0x1d7c10284bb15d6) (w 0x1ec4c886ff0e4a 0x4a406f814105ae 0x16dc0218061086a 0x8b400d80ef083a)) (q (w 0x12400f80930026 0x4e00c808b003a 0x2934028401981c2 0x4c038401b8026) (w 0x6400d861f0166 0x4e024801300a2 0x1f4a00cc1ab06e9 0x6e3e487951436))) (q (q (w 0x1f243e686770fa5 0x135c1248074803b 0x126080856e803f 0xc54127803d0f11) (w 0x1152028c01318f2 0x1ec43a0807f0c7a 0x35543a987190832 0x9ac0094057911e)) (q (w 0x1c6136801280c3 0x4a045c33b0025 0x74c0094093868a 0x2c60ec8012815f) (w 0x4a059c3930025 0x47c00940b58246 0x32e08d80128193 0x4a067c10b0025))))) (q (q (q (q (w 0xc3400940df822e 0x3d6188801281c3 0x4a080c3130025 0xd2c0094103861e) (w 0x43618a80128217 0x4a08bc2710025 0x754009405380a6 0x4761a080128237)) (q (w 0x4a08fc2750025 0x744009412384de 0x4ae1a480128253 0x4a096c9c70025) (w 0x1494009414f898a 0x54e11d801282a3 0x4a0accc2f0025 0x31fc009415b9862))) (q (q (w 0x5b64de801282c7 0x4a0b8c3ab0025 0xa5c00941758e46 0x5ee5f8801282ef) (w 0x4a0bec25f0025 0x1d9c00941818d12 0x63656680128307 0x4a0cbca0d0025)) (q (w 0x334c009419b8396 0x69631a80128343 0x4a0d3c63b0025 0xc1400941ab8d7e) (w 0x6c66838012835b 0x4a0dfc3510025 0xe1c00941c1840e 0x7161cb80128387)))) (q (q (q (w 0x4a0e3c3990025 0xac400941c98776 0x73628f80128397 0x4a0e7c7710025) (w 0xd5400940db81b6 0x74e1e8801283a3 0x4a0eac3ed0025 0x1e6c00941d99886)) (q (w 0x786513801283bb 0x4a0f2ca9d0025 0x1f2c00941e9948e 0x7c65d0801283db) (w 0x4a0f9c9d10025 0xd4c00942018862 0x81e1fe8012840b 0x4a104c4450025))) (q (q (w 0x318c00941218242 0x86619580128417 0x4a10ec42f0025 0xa54009422598ee) (w 0x8ae29a80128453 0x4a118c4610025 0xb7400942358922 0x7f60fe8012846f)) (q (w 0x4a11dc7590025 0x1cfc009423f8e52 0x90e42080128483 0x4a123c4090025) (w 0x20c4009424995fa 0x93624d80128497 0x4a127c61b0025 0x12cc009425785c6))))))))) (q (q (q (q (q (q (q (q (w 0x45608a801284b3 0x4a12dc9b70025 0x440094245848a 0xd601a80128023) (w 0x4a12ec7bf0025 0x31e4009405d80ba 0x98627f801284bf 0x4a132ca870025)) (q (w 0xa3400940d381a6 0x1e603c801284cf 0x4a01fc03f0025 0xac00942698596) (w 0x9ae43780128057 0x4a04ac0950025 0x3274009402f805e 0x9be536801284db))) (q (q (w 0x4a0c8c1910025 0x1c009427195e2 0x9ce2428012800f 0x4a07dc0fb0025) (w 0x2c8c268401389e6 0x9d6174847d0bd6 0x9d430e855d0f01 0x9d62f5861505d2)) (q (w 0x8da13dc12b000d 0x219a0c2c2e5030a 0x30213ec85f07ce 0x2b3c1f540c1956e) (w 0x167c1ed4281892a 0xa0e42d88610876 0xa164588caf0a1d 0x14c0f5893f03fd)))) (q (q (q (w 0x25413341eb830a 0x4ac0d6428780a6 0x138455c400d801a 0x6b601f8a508257) (w 0x1fa2146c4e10a25 0x14a2095c8a90256 0x9a4133878903ce 0x20f458280c900a2)) (q (w 0x5b40f680f280a3 0x99c13241e7807e 0x2443c480b308c6 0x2c14064805103ce) (w 0x15452d4051907a 0x35c02ac00106ca 0x25c3c4816d0896 0x20f458280510006))) (q (q (w 0x6a028c0c9007e 0x1bf409f8073011a 0x441e84a3097e 0x35c00e401b807e) (w 0x128c25f87090036 0xfc0008051107a 0x17cc27782848037 0x23430582f102fe)) (q (w 0x72409f80b300e6 0x2f203cc079062e 0x1e4079811f018e 0x12fc38c86fd0036) (w 0x149c01f81ad1aaa 0x6e028883d160a 0x6a200ec4a30039 0x7402480798c8a))))) (q (q (q (q (w 0x1404b813f01ae 0x12fc00d87190e12 0x20f458285271aaa 0x14401f8001035a) (w 0x4b46878b1c8037 0x37c06580cf01f2 0x1ee44a287cc811b 0x2466aa8719019e)) (q (w 0x4aa00ec0d70039 0x128c06780f90122 0x8e415b81dc8123 0x195c26c81e302b6) (w 0x20f404840b38842 0xfc00080510036 0x232c32286568123 0x2c1429380910092))) (q (q (w 0x33c028803f035a 0x6e41e801b01be 0x46c0f588e902d9 0x7f40e4826a80a3) (w 0x14611a805104ca 0x3d4086827b04d5 0x81440d800d050e 0x360d6801b030a)) (q (w 0xb4c143826d027d 0xaec11c81cb046e 0x252048cd570e82 0xc5c07a81c500a6) (w 0x29cc01d80210122 0x149c122883d0982 0x6b40288b05007e 0xbe2006c00d0036)))) (q (q (q (w 0x2344b140218396 0xc5c11181c1012e 0x12fc6ab8b170e26 0xfc582883d0176) (w 0x37c06580f90076 0x8cc12240538576 0x37c010828700a6 0x14401f800d0196)) (q (w 0x2182006c1ad0036 0x6ec07a401b84fa 0x286c3d14021862e 0x1f2201fc88d1106) (w 0x582028c12501b2 0x14e086824f04be 0xa9a006c9370019 0x244a048c85115f6))) (q (q (w 0x25632b891109c2 0x95204bc4b9140d 0x18fc2b282a7072a 0x223c131817907ce) (w 0x2ee4468889112a 0x354205ec0210f19 0x3660b480d3051e 0x83a079c1790f19)) (q (w 0x2dd208dc4c1130a 0x4bc17d408b8116 0x4ae039811a823f 0x56e0a6850b1011) (w 0x157c48f86f900d1 0x8b44a182530daa 0xf94058875680d3 0x3d4101848082c3)))))) (q (q (q (q (q (w 0x26c405a80b102c2 0x16bc1f4875682ff 0x61601780af02b2 0x2d40b0864901e9) (w 0x9c205ac0b11362 0x155411b40af815e 0x1a621a80690576 0x3a40a9855b03b1)) (q (w 0x18143a980fe81d3 0x5864588d5516b6 0x432049c093024d 0x49e3c484d700ca) (w 0x6b629785310419 0x8dc0ca8165030d 0x61e0068b5b0576 0x6ec0aa820b06c5))) (q (q (w 0x34302831701c2 0x55412140e184d6 0x40c88a1d032b 0x1940f841c18192) (w 0x6440898243038e 0x71600680c90242 0x73c40884350f0d 0xf424a41c9825a)) (q (w 0x72e006817d1942 0x76644184d50a1d 0x9e408183170c0a 0x12fc4b281cb0012) (w 0x72e2db8093001a 0xed405281c5031e 0x7220e2c5b7001a 0x4dc06f8497074e)))) (q (q (q (w 0x71600081c50196 0x9343ff8191038d 0x2fca0c8c00d0192 0x300409d41c981d2) (w 0x259c03982bb0326 0x22e43f584e100d2 0x6440e488a7110a 0x346278205088e)) (q (w 0x7020c9c1c50b6e 0x181428341c1816a 0x3340398103062e 0x3360738495027e) (w 0x864066818f0329 0x11243de41c5801a 0x37c06581630306 0x78e07682808393))) (q (q (w 0x7266ae86df0392 0x46ad81c1038a 0x7060a08193001a 0x266c357816d0501) (w 0xb20e2c3f701de 0x7144538885086a 0x340a081930382 0x71c4aa80628327)) (q (w 0x3409080890226 0x341da80a50396 0x5f2044c0010b6e 0x44e001800504f2) (w 0x16dc049800d0112 0x4b43c381ce8113 0x19420e2c69f0383 0x2fc09a813d0816))))) (q (q (q (q (w 0x91c085815f04f2 0x405281c50112 0xed40c98421001a 0x1a2044c5b70126) (w 0x229c44287a900f6 0x3a45aa899480d3 0x224627820500d2 0x1a60c9800d0b6e)) (q (w 0x72203dc0cd0485 0x1040dd807b0192 0x55203dc3c50002 0x52410380b11432) (w 0x346ad84270d5e 0xb601688848113 0xb404480cf0291 0x64c210806900f6))) (q (q (w 0x2044d6402d801a 0x1ee00681c700d3 0x46c18b81bb03b9 0x1cc0ec822d0c0a) (w 0x4840be8ca1027e 0x2594006807b0012 0x340898141097e 0x29f414687b88113)) (q (w 0x2d6c224896d14b6 0x3e406480770346 0x121c00681410112 0x357436f84bf0e26) (w 0x46c24e88208113 0x90c08181bb062e 0x26ea052c3c504f2 0x14058c00d013a)))) (q (q (q (w 0x34052800902fa 0x3242168076817f 0xf1421080bf01f2 0x35744d2815b0112) (w 0x7f40b340e9801a 0x34100817d038e 0x4ec15d89428227 0x44c07c80df00ee)) (q (w 0x8142db800d0322 0x4ac09f4113989e 0x5f410381fd0376 0x8142db800d0292) (w 0x129409d4135989e 0x3e406480df00ee 0x81408983c5026a 0x357436f80e9189e))) (q (q (w 0x3429e85b70126 0x340a03bc02d0c3e 0x1364074c6dd0c86 0x7a40dd83670cb6) (w 0x82c0638265062e 0x31e006822d1942 0x44e132839f0205 0x274c15d89671a05)) (q (w 0x14c18b85710372 0x13642cb822d03ba 0x44c01e81e9044a 0x2a40898061045a) (w 0x31c09f8073014e 0x65417086a7045a 0x1dc016800d0332 0x196a01ecae30432))))))) (q (q (q (q (q (q (w 0x13641168d1901d2 0x40c22c831703d2 0x65c08c82790702 0x1d435381bb0b22) (w 0x2b8c01e80050486 0x1dc0168487001a 0x65400e8166807b 0x4aa00ec4bf0e12)) (q (w 0x14e07a823b0376 0x8b468c8061862e 0x259436f801d03b2 0x86401e84bf1aba) (w 0x50403b802d001a 0xb40498088807b 0x128c08787b88113 0x35bc08d8d03140e))) (q (q (w 0x29e1168d5d134a 0x29c0dd8b0103b9 0x34645ad83170576 0x3246ae86df0d4e) (w 0x504044803d01f2 0xf603b802d001a 0x22605882470291 0x29e12181bb0081)) (q (w 0x3410c8089000a 0x22404980be8113 0x3401e83c500ee 0x6ec05984d48113) (w 0x32406780410cae 0xf41e284210112 0x43201ec077001a 0x2d400f826b0b2e)))) (q (q (q (w 0x7f409f401f801a 0x762044c1e10102 0x35744b289a501c2 0x346ad801f097e) (w 0x2a407581668153 0x356c01684870112 0x5040068077007a 0x1c4c0c2808c8113)) (q (w 0x23606580c9097e 0x762054c1cd0151 0x87418b810b093a 0x7c25f89650152) (w 0xba00fc00d1ab6 0x234044801f015e 0x121c03b803d1ab6 0xbf200fc00d005a))) (q (q (w 0x126403981250716 0x54c09f81d91a32 0x340ca80e70242 0x1b7c25f89650dfa) (w 0x290c382402d9aba 0x86c055402f92f2 0x100c241856d036e 0x5d42698a3708b6)) (q (w 0x195c21a8050807b 0xf403e88cb0182 0x90c032812900b2 0x3401680810012) (w 0x16dc0c78141003e 0x110444a402d8002 0x3fc4f3403d9106 0x8b468c8b5b08fe))))) (q (q (q (q (w 0x50409f807d00e6 0x74c0ca80c50242 0x56c6aa87530dbe 0x187c0068d5d134a) (w 0x1a42db853d003e 0x77a028c02d090e 0x90c13c807782d2 0x144044c00503a6)) (q (w 0xb424385b700d2 0x2a340ca402d801a 0x14610c800d013a 0x23600680b103a5) (w 0x1e34410814b0859 0x6ec21083c50236 0x2429e861f0486 0x16dc016800d011a))) (q (q (w 0x90c03b80a48153 0x16dc0548003000a 0x1812016c00d005a 0x1a9c030c22d00c2) (w 0x1bda03bc0cd0002 0x1bf4302812502e6 0x35543a984bf12ca 0x504353801d096a)) (q (w 0x1dc0ca818f0002 0x7c00685790432 0x356c006401d805a 0x76016801d00ef) (w 0x1e6000896500f1 0x90c08680090161 0xf1401680410376 0x29a020c00d003a)))) (q (q (q (w 0x740208005078a 0x204200ec00d005a 0x32c0e789790882 0x143c092402d81be) (w 0x1f425f89650c0a 0x324020c0cf1196 0x7c006801d014b 0x3bc1168990803b)) (q (w 0x1abc039850700e6 0x25ea053cd5d01de 0x1f2023c00d008e 0x35403a816f1ade) (w 0x40c0e881bb00ca 0x20409f81fd021a 0x5fc02b40758282 0x1d4c03e8895009a))) (q (q (w 0x4a40cd404d9aaa 0xd9c18b80f50206 0x1b7c03a83c5009a 0x11c0538d5d134a) (w 0x3400e801f189e 0x250c01e87e4808f 0x39408382b50576 0x2644015403d8246)) (q (w 0x59c09f83c500e6 0x1b7c01e804701d6 0x7400f800d1aba 0x15e070897a808f) (w 0x15c03a81870099 0x1b7c01e89a5014e 0x7c00e80471aba 0xfc442403d801a)))))) (q (q (q (q (q (w 0x59c03983c51322 0x1bf401e80eb027e 0x11c25f8d5d014e 0x7c052801d001a) (w 0x7e2de801d801a 0x223442886c514a9 0x52404286050716 0xf8c00681f50706)) (q (w 0x7c13b8733003a 0x1e8c26a807e807b 0xc5c01e807b093a 0x9e44b282470206) (w 0x24c1f18065097e 0x342dc81c70486 0x8c487403d803a 0x5e44d082190d42))) (q (q (w 0xfe446885112f6 0xb143ed8a430f71 0x25c3c640479286 0x6c0238141078a) (w 0x90c10c83e30376 0x12fc4b2800d032a 0x402026cd5d0dbe 0xfa02bc15502ae)) (q (w 0x7c00e800d009a 0xf14014403f807a 0x25ec10c83e300d2 0x1a40174029912a) (w 0x19d402b402f8282 0x1b7c017849d062e 0xf401f80291aba 0x11ea014c01d001a)))) (q (q (q (w 0xee423b80150096 0x110c03f80a30142 0x8f4232855107f6 0x25944d28753029a) (w 0x35746aa811b0d02 0x1cc04783c5097e 0x5605680e7027e 0x135c029855303b5)) (q (w 0x1d940478425078a 0x9446508277027e 0x342dc817d02a6 0x2bec05d402f8012) (w 0x357435e88510b72 0xbc03082770e66 0x7400680150002 0x9e200ac029003e))) (q (q (w 0xa62dc81d30126 0xc1a00dc5b90035 0x5041e2808301e6 0x6ec353801b008e) (w 0xa46ae86df0486 0xc00289b90002 0x74006801f002a 0x113c34e80e2802b)) (q (w 0x1e44116843f1572 0x7043748d0f0a02 0x3e40b1812d0306 0x32406f80cf0196) (w 0x7e3ba88868037 0x19440fc80271561 0x77430981fb06da 0xc5c15d862f0412))))) (q (q (q (q (w 0x32c006860516b6 0x16e404982790132 0xa74235402781be 0x17cc3c684d900d6) (w 0x7ec4ae81bb0ca2 0x20c18b820903ba 0x7c01383c5093a 0x16f413c84bf12ca)) (q (w 0x33c07c85b90126 0x6c4e0800101be 0x54064800d0c3e 0xccc3f64027803a) (w 0x7c55c860511aa 0x270400080271196 0x32406780f9003a 0x3430f80150036))) (q (q (w 0x26542de83f6802b 0x9400680ef1342 0x35bc0dd81008037 0x8dc4d0816f055e) (w 0x13c18b82bb00ae 0x94006860516b6 0x6c0688d5d134a 0x258a00dc015003a)) (q (w 0x4b468789951572 0x32c06480cf01be 0x54012801b01f2 0xbbc2c54015803a) (w 0x7600680150037 0x17444984a11109 0x229a00fc01d002a 0x14f408488b50942)))) (q (q (q (w 0x5400680a700da 0x1b200fc01f003a 0x7400f80150b7a 0xc5c0dd8180803f) (w 0x1b7c4d28d19041e 0x1274010811a804b 0xac0b383c500e6 0x7c00280eb027e)) (q (w 0x195a002c01d001a 0x7ca00fc92109aa 0x341168a51094a 0x7406580df08be) (w 0x1406480cf003e 0x2564008401f802a 0x32c06f845f003e 0x1600a801d000a))) (q (q (w 0xd5c251812f0f81 0x1af4000805514b6 0x4613b87331aba 0x74a00ac19d097d) (w 0x7600683e31942 0x19c200fc391023d 0x51402840219572 0x51403340278076)) (q (w 0xec00080350286 0x1401380050053 0x36413c825a804f 0x22c0ff402b8076) (w 0x7c2017cce7043e 0x5dc0ca806503ae 0xba01ec0050076 0x22c005402f8252)))))))) (q (q (q (q (q (w 0x339c017818d043e 0xf40a2808d002a 0x14013800d0056 0xbe2108834802b) (w 0x5600a802700ed 0x39c09f81450139 0x1400680150012 0x5409080788013)) (q (w 0x9c0048035097e 0x26002803b001a 0x240768a19027d 0x50c01a840e8013) (w 0x2600281450012 0x55c0aa81b10059 0x2406f80cb000a 0x1a7c06481e2802b))) (q (q (w 0x295a013c009002a 0x9c6aa87530f0e 0x33c210822107ea 0x35744d284bf12ca) (w 0x2434f80c9001a 0x1400a81450076 0x2406480cf005e 0x8200ac005028a)) (q (w 0xd400080219196 0x3e406480cf002a 0x26002803b0012 0x147419a40158b72) (w 0xf8c0aa80c300a6 0x9440bd81bb001a 0x9e08e814504b6 0x1cc10983710441)))) (q (q (q (w 0x9c015823b00a6 0x4740bd81bb028a 0x12fc4b280090286 0x3407b8d5d134a) (w 0x124a013c0050076 0x4fc0a9826f0846 0xf8c00e81d302ae 0xcd2015c9b9001a)) (q (w 0x25c3c6865711c2 0x232c11080650376 0x25940a181950486 0x1ccc6ae89a5097e) (w 0x51401d800d04ee 0x9c01580050012 0x244dc80150b7a 0x195c2e58ce8805b))) (q (q (w 0x88404b8211066a 0x35744d284bf12ca 0x1cc46582770e66 0xb40a180e7027e) (w 0x16f4013802b028a 0x344dc801501ee 0x9e00480050076 0x343c0188bc70a01)) (q (w 0x33c06580f9025a 0x27042de80c901be 0xec0068027002a 0x19d2013c009000a) (w 0x128c3de402d8076 0x9c016803b0002 0x892018c0050012 0x740a9813f084a))))) (q (q (q (q (w 0xc40048015001a 0x51401a82b8803b 0x14013803b0002 0x540168089003a) (w 0x24002803b001a 0x33c0104009804e 0x400480f90192 0x1401d8027006a)) (q (w 0x163c00b8100800b 0xbac32680710356 0x1a540da806f0456 0x1f4a004c27f083e) (w 0x25bc00682c5003e 0x5aa00ac7330e0e 0x1401b4017800a 0x195c26c8472803b))) (q (q (w 0x74490807d0192 0x944247401d800a 0x8614f86ef003f 0x16dc6768b7104b1) (w 0x784006826102e2 0x8fa013c005022e 0x45c064826511d2 0x128c4424031800a)) (q (w 0x762c587c5003a 0x68407681550025 0x4e17482170dde 0x7bc40184df0b35) (w 0x39c0768819196a 0xdc2a9821c806f 0x434039839e806f 0x16c006813f0206)))) (q (q (w 0x3400e822d092a 0x3401b8041000a 0x4c2db81bd003a 0x741168699000a) (w 0x440064037801a 0x4201ec0d70023 0x1bfc00084350172 0x1cc006822d004a)) (q (w 0x296c00e803d02da 0x250a008c0370b6e 0x357438e86df002a 0x10d400680c10352) (w 0x15803a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(2,115),(3,9334876754598251790471),(4,76473745627637575719501938),(5,98967590600843),(6,46),(7,657604719695413264),(8,9187537015030138011830),(9,129207314866290),(10,5111736738432350314108009130352662),(11,139104932913371),(12,76472896883739457244946546),(13,136352328237103),(14,13825998912),(15,1396214300909428774),(16,93700089934861601302044710),(17,14161666199),(19,139104932946103),(20,14362984641),(21,1053962723758039194),(22,963884132664033419),(23,1135026966690496656),(24,14698340490),(25,76473745632143375913828466),(26,16980295873),(27,9187537012831114756278),(28,7708226811039908395986871307239515),(29,1581239),(32,9298140911130964615215),(33,995415378846400626),(35,11807051200046479892527),(36,76473745587107379572523122),(47,986406528108871734),(49,14228750536),(54,136354878382214),(72,93698835389561030740164646),(73,139104932937909),(74,136354072854608),(75,7140032171786466048879597231398951),(77,623992510040907897224212086940),(79,311),(91,911224825362293052977612972049),(94,693587880941314086),(96,1135026966690709558),(100,1794203),(101,1269899),(103,1286299),(105,9335106449724656681007),(109,1139547061543059649),(111,1269907),(120,4612167953620597743663),(123,15705055338),(125,12617670770),(126,309521281802273096545872609314),(130,1098958582689349746),(136,1558296054712647706),(138,106115020046450),(139,12282388594),(142,16980123837),(147,8634062630277011095706),(148,11611234443),(152,563008783400689681),(163,70730241089747271422132338),(167,1058446528081911922),(168,100616455241842),(172,139103993299117),(173,166039141081123),(174,92918531571846),(176,38884097362608422885964304792020181026),(182,14698070158),(189,139101174317210),(192,14698381482),(193,105563519238208),(198,106114483306650),(207,7932644943878626402351),(210,134155586691186),(211,101167352037490),(214,202316918038575),(216,139101174382762),(223,1099006961804787759),(225,1035928529676689455),(233,1053940179675463727),(234,8633769856713981050927),(240,15772041355),(242,139104597278913),(244,14765744338),(248,14765744330),(258,139100503212171),(262,1657384043480096815),(266,75264155635162102235725938),(270,15772123275),(275,35737282355225),(276,12281856078),(277,139103456174248),(280,136352395313325),(287,100615649935474),(288,846777345394131058),(290,1017933376915955826),(292,14698381490),(293,1139516820677820584),(299,124259243548786),(302,118209782046834),(304,1139539910623338610),(306,14698299562),(313,103366442541170),(314,623996741834741925980799418482),(315,420),(321,63143076334278716113283454875891990582),(324,113809789468807),(325,115461137539186),(332,940910600817528784348730998849),(337,1058467423098429554),(358,1040451924875878514),(362,767592339989897076615930044438),(372,120410953375858),(378,134155586912370),(422,1139531664957284466),(427,15436791910),(439,13826007121),(443,1053936882281472047),(452,9335173996571838972018),(482,105562780344367),(497,14698537099),(507,1035946124077326383),(515,12415672380),(527,139104933027954),(528,13825605713),(534,4427677988837111758882),(537,1837537374155546696),(542,139104664330354),(548,1441187618577834009),(550,105565264420911),(552,120410819158130),(564,134704335839346),(566,136905641074802),(567,986406529451376754),(569,990912328974418034),(583,1396198901304148006),(590,79169199767599),(595,136352327458880),(652,414374601393823761),(659,15705358563),(695,1139547610090717298),(713,12987642854854053462032),(725,1139547602573336623),(740,1121520566459342962),(774,1139547609687761010),(778,1099002568590942322),(780,118209782366265),(811,753744),(818,13577366647032892629039),(847,15503908999),(861,1139547610493157490),(862,3547447),(869,136352328237113),(876,986406527370879090),(881,1049459124130234482),(892,3383631),(942,1139547609687883890),(956,8338910223695174844530),(967,255041945181199821217651351566),(1042,68727262240860),(1046,995415378779332754),(1125,138553096110173),(1162,1035883995227152407),(1163,16644882534),(1167,3383599),(1185,175926222979119),(1202,3514721),(1203,414374600789917743),(1207,3449143),(1208,3383643),(1225,9335151499467107565724),(1232,113809789468811),(1234,3547439),(1237,3416445),(1244,118211392782471),(1248,14430101639),(1249,864771402401169472),(1250,824241204979908742),(1271,856730678146176996341057290266),(1274,3481969),(1305,193530691174492),(1314,23623073872),(1320,2031830),(1325,14362984526),(1354,1135022565288525917),(1364,1657393389530382384),(1370,120410617782426),(1388,9039899997201130422428),(1401,486432744583692336),(1453,4362534959),(1463,123617277192009961460531234),(1464,124806851911818),(1484,106115086336016),(1485,8634098644228005576842),(1490,118211392749703),(1494,1139544861848600780),(1496,136905574121529),(1511,1711436585663029340),(1622,193522435842065),(1623,1135035763588415581),(1651,136904701386921),(1706,413),(1709,128658297176111),(1710,432),(1719,1360122824748253222),(1732,1135020366264770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2545692 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x10d4060878f1229 0x5406b813f00e6 0x10400e800d045a 0x2400885b714b6) (w 0x3400280370002 0x4600d800c8013 0x21c0ea40098012 0x6bc05581390102)) (q (w 0x15b421086bb0366 0xe24205840515e6 0x193c3068bad062e 0x5c01980430b3a) (w 0x14116841f0126 0x2ec44b34015801a 0x2ad403184d908da 0xba416684730dc6))) (q (q (w 0x6e002800d0192 0x25940a080b70b25 0x232c48f86f913ea 0x1b5436d86dd195e) (w 0x9621a894312ce 0x1f32019c2c50181 0xcc3ed87d501e2 0x54006801b004a)) (q (w 0xa6200dc01d0012 0x2aa421081411b12 0x1b5c36d89ab13ea 0x215445b88b10892) (w 0x2400a801b0f92 0x56006801d045a 0x19404d81330301 0x11bc2398147156a)))) (q (q (q (w 0x356a00dc0c905d2 0x56004800d002a 0x74012c5ab0019 0x1eec2164033800a) (w 0xde11684350946 0xdc4078161116d 0x14f46ad4037845a 0x540008033006e)) (q (w 0x24006801d0c3e 0x565ad800c8013 0x51a004c0090021 0x4606481810db2) (w 0x62c019c407034d 0x2aa01bc005040a 0x100c0b2844d008a 0xdc284835d06fe))) (q (q (w 0x52456c81a50a4e 0x49c0f884510266 0x1941bb8059062e 0x924001814f03ee) (w 0x34064803104ca 0x140048117003a 0x247c0dd8d6e8007 0x5bc0c486d5000e)) (q (w 0xfdc4e281511286 0x78400680ef0c32 0x16dc0028261022e 0x163c41686548063) (w 0x1c11582930516 0xad40e1818905e6 0x9145b8806d02a2 0x98401385b70062))))) (q (q (q (q (w 0x45c00e800d03c2 0x1e00180050012 0xad406f8b9b0031 0x97407781d302a2) (w 0x140048117001a 0x9cc0c5822a8033 0x149c5ad82bb034e 0x340038019048a)) (q (w 0xc0028009003a 0xaec4658966800f 0x6611f82b5019e 0x8a408b800d01de) (w 0x640064027800a 0x1c0028229022e 0x6600e80090006 0x78429385590065))) (q (q (w 0x3ac1208b71062e 0x1c01382450032 0x140048117003a 0x1e2dc80038006) (w 0x122004c5bd0005 0x4fc0b68183174a 0x15bc0df80231386 0x14206800d083e)) (q (w 0x94404840198a4e 0xf8c01081d30002 0x8a4428800d0192 0x760028003081a) (w 0x1d4c44480050071 0x167c4438d550efe 0x6430f8895111e 0x27c00e4019911a)))) (q (q (q (w 0x2144446801902f2 0x149c006840d0452 0x140018009000e 0x7600280248033) (w 0xb54433882510c1 0x13646ae8b5b0d7a 0x8c17a81e90be6 0x74c144825101ae)) (q (w 0x8a406483e303aa 0x14293800d081a 0x240038019003a 0x2f424e40218006) (w 0x33c0a08097078a 0x142068229008e 0x846aa87190daa 0x340018019003a))) (q (q (w 0x10cc14140218012 0x19941068b6f0ac6 0x2184113859f01fa 0x843e0885f10ce) (w 0x1dfc4d281ad02b6 0x8a46aa8d5d0ea6 0x14006861f081a 0xc0048019003a)) (q (w 0x67c0004007800e 0x8a442886cb094e 0x224c0028003081a 0x34004888d000e) (w 0x1c36580148013 0x14001840d0452 0x5c02140038012 0x34a003c0050eba)))))) (q (q (q (q (q (w 0x26001800d0462 0xb341748ab50429 0x11a424c4015800a 0x6c40ae83a1026e) (w 0x10f4125806302f6 0xd340ac85ad0b1a 0x3ec328821d03ca 0x4c001811d0546)) (q (w 0x5140174017800a 0x50c00980170b72 0xa009c003000a 0x5e00985b90052) (w 0x1e2de811d000d 0x63200ac0c90029 0x1a7c0ea800b0252 0x1408a800d19ce))) (q (q (w 0x661b78a448017 0x112c11781110f55 0xe9c21084991552 0x17cc082814501da) (w 0x27d44d589ef179e 0x1c6438f871b12e2 0x3e406580df0032 0x16f407b800d0016)) (q (w 0x140a180151196 0x16f40144007800e 0x1e0018017000e 0x47420f86151325) (w 0xac00d400b8b92 0x356a00ac0050192 0x6600b800d000e 0x195c41284430f6d)))) (q (q (q (w 0x268401182f50be6 0x3dc4dc814503aa 0x50c4658527001a 0x514007401b800a) (w 0x95c32b84431382 0x149c00d80cb000a 0x64007c1431196 0x50c2e4800b002a)) (q (w 0x1c2938003000a 0x5e41ab4015802e 0xa2412880d7054e 0x3241f181d503a6) (w 0x1c00a827712de 0x1400c800d002e 0x25c00f82888037 0xb40a281d503a6))) (q (q (w 0xec01a8005001a 0x1f346568794803b 0x25c15380dd0fb6 0x37c3bc8251028a) (w 0x25bc00c801b003a 0x46aa82770e32 0x1c2938015006a 0xc00b803b000a)) (q (w 0x2a545194007801a 0x32400882e9023a 0x51421080948023 0x355438c81430022) (w 0x16f4008c0050006 0x5c0038010802b 0x12540bc848e8023 0x36c48b825108d2))))) (q (q (q (w 0x3413b896f0012 0xc00b8007002a 0x9d40074009800a 0x5429380110012) (w 0x5c003803b000a 0x1e0038a510006 0x21541e685191731 0x342db85bd01ee)) (q (w 0x1f8402f885909c2 0x2601d80050286 0x219c0a281310f3d 0x17c42c800d0016) (w 0x1601d80050286 0x149c00284b110c9 0x1f04004801301ee 0x1600380030076))) (q (w 0x1f0400284a30001 0x1803b000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h44 h48 h55 h56 h59 h61 h76 h79 h80 h95 h97 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2545692 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),(R u98 Z1937 98),Z2978⟩,⟨⟨(R u79 Z328 79),Z4065,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3397⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R Z2376 u112 112),Z3697⟩,⟨Z940,(R u98 Z1736 98),Z2719,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1176 u95 95),(R u119 Z1996 119),(R u44 Z3085 44)⟩,⟨⟨(R Z377 u16 16),Z4097,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1363 u31 31) u59 59),(R u48 (R u44 Z2229 44) 48),Z3536⟩,⟨Z663,Z1506,Z2512,Z3762⟩,⟨(R u18 Z981 18),Z1781,(R u56 Z2756 56),Z3902⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4026,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1213,(R u48 Z2029 48),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1398,(R Z2299 u61 61),Z3585⟩,⟨(R u80 (R u79 Z805 79) 80),Z1530,Z2598,Z3801⟩,⟨Z1032,(R u98 Z1829 98),(R u127 (R u119 Z2852 119) 127),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4045,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1259,Z2097,Z3323⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,Z1425,(R u48 Z2333 48),Z3620⟩,⟨(R u82 Z903 82),Z1617,(R u56 Z2652 56),Z3833⟩,⟨Z1074,Z1892,(R (R Z2935 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3987,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R u98 Z1949 98),Z2992⟩,⟨⟨Z332,Z4071,Z332,Z332⟩,Z1311,(R u44 Z2174 44),Z3446⟩,⟨(R u79 Z646 79),Z1490,(R Z2381 u112 112),Z3722⟩,⟨Z951,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1189 56),(R Z2006 u111 111),Z3112⟩,⟨⟨(R u80 Z387 80),Z4104,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1369,(R u48 (R u44 Z2235 44) 48),Z3542⟩,⟨Z680,Z1510,(R Z2538 u97 97),Z3771⟩,⟨(R u82 Z997 82),(R Z1795 u97 97),(R u56 Z2768 56),Z3907⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,(R Z1230 u120 120),(R (R Z2063 u112 112) u120 120),Z3223⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1402,Z2309,Z3593⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z1535,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨Z1043,Z1852,(R u56 Z2875 56),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,Z1265,Z2109,Z3328⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,Z1438,(R u48 Z2343 48),Z3637⟩,⟨(R u82 Z910 82),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2671,Z3841⟩,⟨(R u18 Z1081 18),(R Z1900 u97 97),Z2958,Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3994,Z88,Z88⟩,(R (R Z1154 u31 31) u55 55),Z1962,Z2998⟩,⟨⟨(R u79 Z340 79),Z4076,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1325 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3493⟩,⟨Z651,(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3738⟩,⟨Z963,Z1763,Z2736,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1197 56),(R u48 Z2016 48),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1388 u95 95),(R u48 (R u44 Z2242 44) 48),Z3559⟩,⟨(R u80 Z711 80),Z1515,(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u82 Z1009 82),(R u34 Z1802 34),(R Z2800 u120 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4035,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2076,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z471,Z4130,Z471,Z471⟩,Z1407,(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨(R u18 (R u1 Z840 1) 18),Z1541,Z2623,Z3823⟩,⟨Z1057,Z1868,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4055,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1274,(R Z2116 u97 97),Z3337⟩,⟨⟨Z558,Z4157,Z558,Z558⟩,(R Z1445 u76 76),Z2354,Z3644⟩,⟨Z922,(R (R Z1654 u95 95) u128 128),Z2693,Z3854⟩,⟨(R u18 Z1094 18),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1162 119),(R Z1983 u55 55),Z3015⟩,⟨⟨(R u79 Z344 79),Z4081,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨(R u79 Z657 79),Z1501,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3758⟩,⟨Z969,Z1770,Z2745,Z3898⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,(R u56 Z1202 56),(R u56 Z2021 56),Z3194⟩,⟨⟨(R u1 Z426 1),Z4114,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1393 u95 95) u123 123),Z2283,Z3575⟩,⟨(R u80 (R u79 Z752 79) 80),Z1526,(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨Z1021,(R u44 (R u34 Z1814 34) 44),(R u127 (R u119 Z2846 119) 127),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1247,Z2088,Z3317⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,Z1418,Z2329,Z3616⟩,⟨(R u82 (R u65 Z866 65) 82),Z1547,(R u119 Z2633 119),Z3829⟩,⟨Z1069,Z1880,Z2922,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z307,Z4060,Z307,Z307⟩,Z1285,(R u44 (R u34 Z2131 34) 44),Z3384⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,Z1453,Z2364,Z3680⟩,⟨Z935,(R u34 (R u1 Z1669 1) 34),Z2700,Z3861⟩,⟨(R u82 Z1108 82),(R u34 Z1917 34),Z2969,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),(R u98 Z1942 98),Z2989⟩,⟨⟨Z329,Z4067,Z329,Z329⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3410⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),(R Z2377 u112 112),Z3703⟩,⟨Z941,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,Z1997,(R u44 Z3087 44)⟩,⟨⟨(R Z378 u16 16),Z4099,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1364 u31 31) u59 59),(R u48 (R u44 Z2230 44) 48),Z3538⟩,⟨Z664,Z1507,Z2513,Z3763⟩,⟨(R u18 Z983 18),Z1789,(R u56 Z2757 56),Z3903⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4027,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1214,(R u56 (R u48 Z2031 48) 56),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1399,(R Z2300 u61 61),Z3587⟩,⟨(R u80 (R u79 Z806 79) 80),Z1532,Z2604,Z3803⟩,⟨Z1037,(R u98 Z1837 98),(R (R u119 Z2855 119) u120 120),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4047,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1260,Z2102,Z3324⟩,⟨⟨(R Z534 u15 15),Z4149,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1427,Z2339,Z3632⟩,⟨(R u82 Z906 82),(R (R Z1628 u31 31) u64 64),(R u56 Z2653 56),Z3835⟩,⟨Z1075,Z1893,(R (R Z2938 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3988,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1141,(R u98 Z1950 98),Z2994⟩,⟨⟨Z333,Z4072,Z333,Z333⟩,(R u82 Z1316 82),(R u44 Z2179 44),Z3488⟩,⟨(R u79 Z647 79),(R Z1494 u95 95),(R u63 (R u48 Z2385 48) 63),Z3726⟩,⟨Z952,Z1746,(R u119 Z2727 119),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2011,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,Z1370,(R u48 (R u44 Z2236 44) 48),Z3543⟩,⟨Z681,Z1512,(R Z2539 u97 97),Z3773⟩,⟨(R u82 Z998 82),(R Z1796 u97 97),Z2778,Z3908⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1231 u120 120),Z2064,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1403,Z2311,Z3594⟩,⟨(R u18 (R u1 Z833 1) 18),Z1536,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z1046,Z1855,(R u56 Z2878 56),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z261,Z4051,Z261,Z261⟩,Z1267,(R Z2112 u97 97),Z3331⟩,⟨⟨(R u79 Z555 79),Z4153,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1441 u76 76),(R u48 Z2344 48),Z3639⟩,⟨(R u82 Z914 82),(R u80 Z1644 80),Z2681,Z3847⟩,⟨(R u18 Z1083 18),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1155 u31 31) u55 55),Z1971,Z3003⟩,⟨⟨(R u79 Z341 79),Z4077,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1329 82),(R (R Z2218 u108 108) u111 111),Z3495⟩,⟨Z652,(R Z1498 u125 125),(R u63 Z2396 63),Z3739⟩,⟨Z964,Z1765,(R u119 Z2738 119),Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1198 56),(R u56 Z2017 56),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4111,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1389 u95 95) u123 123),(R u44 Z2247 44),Z3564⟩,⟨(R u80 Z713 80),Z1516,(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u82 Z1010 82),(R u44 (R u34 Z1810 34) 44),(R Z2802 u120 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2080,(R Z3228 u125 125)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4131,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1411,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),Z1542,(R u119 Z2626 119),Z3826⟩,⟨Z1058,Z1872,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z300,Z4057,Z300,Z300⟩,Z1277,(R u44 (R u34 Z2119 34) 44),Z3339⟩,⟨⟨(R Z562 u76 76),Z4159,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1446 u76 76),Z2361,Z3651⟩,⟨Z924,(R u34 (R u1 Z1663 1) 34),(R Z2694 u120 120),Z3858⟩,⟨(R u18 Z1095 18),(R u34 Z1910 34),Z2965,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4003,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,(R Z1984 u55 55),Z3016⟩,⟨⟨(R u79 Z346 79),Z4083,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1341,(R u48 (R u44 Z2224 44) 48),Z3506⟩,⟨(R u79 Z658 79),Z1502,Z2488,Z3759⟩,⟨Z970,Z1777,(R Z2751 u125 125),Z3899⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,Z1203,(R u56 (R u48 Z2025 48) 56),Z3195⟩,⟨⟨Z429,Z4116,Z429,Z429⟩,Z1394,Z2285,Z3577⟩,⟨(R u80 (R u79 Z755 79) 80),Z1527,(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨Z1023,(R u34 Z1815 34),(R u127 (R u119 Z2847 119) 127),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1248,Z2091,Z3318⟩,⟨⟨Z520,Z4143,Z520,Z520⟩,Z1420,(R u48 Z2330 48),Z3617⟩,⟨(R u18 (R Z900 u2 2) 18),Z1551,(R u119 Z2639 119),Z3830⟩,⟨Z1070,Z1882,Z2932,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z310,Z4062,Z310,Z310⟩,Z1286,(R u34 Z2134 34),Z3385⟩,⟨⟨Z624,Z4166,Z624,Z624⟩,Z1455,Z2365,Z3684⟩,⟨Z936,(R u34 Z1719 34),Z2706,Z3866⟩,⟨(R u82 Z1109 82),(R u34 Z1922 34),Z2971,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),(R u98 Z1943 98),Z2990⟩,⟨⟨Z330,Z4068,Z330,Z330⟩,(R u18 Z1303 18),(R u98 Z2161 98),Z3427⟩,⟨(R Z640 u15 15),(R (R Z1473 u31 31) u61 61),(R Z2378 u112 112),Z3704⟩,⟨Z948,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1186 56),(R u119 Z2000 119),(R u44 Z3091 44)⟩,⟨⟨(R Z379 u16 16),Z4101,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1366 u31 31) u59 59),(R u44 Z2231 44),Z3539⟩,⟨Z669,Z1508,Z2525,Z3764⟩,⟨(R u18 Z985 18),Z1790,Z2762,Z3904⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4028,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1216,Z2041,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1400,(R Z2302 u61 61),Z3589⟩,⟨(R u80 (R u79 Z811 79) 80),Z1533,Z2610,Z3805⟩,⟨Z1038,(R u98 Z1841 98),(R u56 Z2871 56),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1262,Z2103,Z3325⟩,⟨⟨(R u79 Z550 79),Z4150,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1429,(R u48 Z2341 48),Z3633⟩,⟨(R u82 Z907 82),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u56 Z2654 56),Z3837⟩,⟨Z1076,Z1898,Z2946,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1151 u31 31) u55 55),Z1958,Z2995⟩,⟨⟨(R u79 Z334 79),Z4073,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3489⟩,⟨(R u79 Z648 79),(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3733⟩,⟨Z960,Z1752,(R u119 Z2730 119),Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 Z1191 56),(R u48 Z2013 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,Z4107,Z406,Z406⟩,Z1375,(R u48 (R u44 Z2240 44) 48),Z3550⟩,⟨Z691,Z1513,(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R u82 Z1000 82),Z1799,Z2787,Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4033,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1232 u120 120),Z2067,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1404,Z2320,Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),Z1539,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z1048,Z1866,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z275,Z4053,Z275,Z275⟩,Z1268,(R Z2114 u97 97),Z3333⟩,⟨⟨(R u79 Z556 79),Z4155,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1443 u76 76),(R u48 Z2345 48),Z3641⟩,⟨(R u82 (R Z916 u66 66) 82),(R u80 Z1646 80),Z2682,Z3848⟩,⟨(R u18 Z1087 18),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1156,(R Z1979 u55 55),Z3004⟩,⟨⟨Z342,Z4078,Z342,Z342⟩,(R u82 Z1332 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3496⟩,⟨Z654,(R (R Z1499 u95 95) u125 125),(R u63 Z2399 63),Z3745⟩,⟨Z966,Z1766,(R u119 Z2739 119),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z139,Z4018,Z139,Z139⟩,(R u56 Z1200 56),(R u56 (R u48 Z2019 48) 56),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4112,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3572⟩,⟨Z722,Z1519,(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u82 Z1011 82),(R u34 Z1811 34),(R Z2805 u120 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,Z2083,(R Z3229 u128 128)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4132,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1412,(R Z2327 u125 125),Z3614⟩,⟨(R u82 (R u65 Z862 65) 82),Z1545,(R u119 Z2627 119),Z3827⟩,⟨Z1063,Z1874,Z2912,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z303,Z4058,Z303,Z303⟩,Z1280,(R u34 Z2125 34),Z3341⟩,⟨⟨(R u44 Z574 44),Z4160,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1447,Z2362,Z3661⟩,⟨Z926,(R u34 (R u1 Z1666 1) 34),(R Z2696 u120 120),Z3859⟩,⟨(R u82 Z1103 82),(R u34 Z1911 34),Z2966,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u119 Z1168 119),(R u119 Z1987 119),Z3017⟩,⟨⟨Z349,Z4091,Z349,Z349⟩,Z1343,(R u44 Z2226 44),Z3517⟩,⟨(R u79 Z659 79),Z1503,Z2499,Z3760⟩,⟨(R u18 Z971 18),Z1779,Z2753,Z3900⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4023,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1210,(R u48 Z2026 48),Z3197⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1395,Z2294,Z3579⟩,⟨(R u79 Z761 79),Z1528,Z2594,Z3799⟩,⟨Z1025,(R u98 Z1826 98),(R u127 (R u119 Z2849 119) 127),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4043,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1251,Z2093,Z3319⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,Z1421,(R u48 Z2331 48),Z3618⟩,⟨(R u82 Z901 82),Z1552,(R Z2644 u123 123),Z3831⟩,⟨Z1071,Z1886,(R (R Z2933 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨Z316,Z4063,Z316,Z316⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3390⟩,⟨⟨Z626,Z4167,Z626,Z626⟩,Z1464,Z2374,Z3686⟩,⟨Z937,(R u34 (R Z1729 u2 2) 34),Z2707,Z3868⟩,⟨(R u82 Z1113 82),(R u34 Z1924 34),Z2972,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,(R u98 Z1948 98),Z2991⟩,⟨⟨(R u79 Z331 79),Z4069,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1306 18),Z2170,Z3428⟩,⟨(R u79 Z645 79),Z1481,(R Z2379 u112 112),Z3719⟩,⟨Z949,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,(R u119 Z2003 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z384 80),Z4103,(R u80 Z384 80),(R u80 Z384 80)⟩,(R (R Z1367 u31 31) u59 59),(R u44 Z2233 44),Z3540⟩,⟨Z671,Z1509,(R Z2537 u97 97),Z3765⟩,⟨(R u18 Z986 18),Z1792,(R u56 Z2767 56),Z3906⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4029,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1225,Z2044,Z3222⟩,⟨⟨(R u65 Z447 65),Z4123,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1401,Z2307,Z3591⟩,⟨(R u80 Z817 80),Z1534,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z1039,(R Z1850 u108 108),(R u56 Z2872 56),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z244,Z4049,Z244,Z244⟩,Z1264,Z2106,Z3327⟩,⟨⟨(R u79 Z551 79),Z4151,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1433,(R u48 Z2342 48),Z3635⟩,⟨(R u82 Z909 82),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u56 Z2665 56),Z3839⟩,⟨(R u18 Z1077 18),(R Z1899 u97 97),Z2948,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3993,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1153 u31 31) u55 55),Z1959,Z2997⟩,⟨⟨(R u79 Z335 79),Z4074,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1323 82),Z2211,Z3491⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3735⟩,⟨Z961,Z1756,Z2733,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1192 56),(R u56 Z2014 56),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1381,(R u48 (R u44 Z2241 44) 48),Z3553⟩,⟨(R u80 Z701 80),Z1514,(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u82 Z1007 82),(R u44 (R u34 Z1801 34) 44),Z2788,Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1233 u120 120),Z2070,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1406,(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),Z1540,(R u119 Z2621 119),Z3813⟩,⟨Z1051,Z1867,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4054,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1273,(R Z2115 u97 97),Z3335⟩,⟨⟨(R u79 Z557 79),Z4156,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1444 u76 76),Z2348,Z3642⟩,⟨Z917,(R u80 Z1649 80),Z2683,Z3849⟩,⟨(R u18 Z1089 18),Z1905,(R (R Z2961 u123 123) u125 125),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1159 119),(R Z1982 u55 55),Z3007⟩,⟨⟨(R u79 Z343 79),Z4079,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1334 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3498⟩,⟨(R u79 Z656 79),Z1500,(R u48 (R u44 Z2446 44) 48),Z3756⟩,⟨Z967,Z1768,(R u119 Z2742 119),Z3896⟩⟩,⟨⟨⟨Z141,Z4019,Z141,Z141⟩,(R u56 Z1201 56),(R u48 Z2020 48),Z3177⟩,⟨⟨(R u1 Z424 1),Z4113,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1392 u95 95) u123 123),Z2281,Z3574⟩,⟨(R u80 (R u79 Z751 79) 80),Z1525,(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u82 Z1012 82),(R u44 (R u34 Z1813 34) 44),(R u127 (R u119 Z2843 119) 127),Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,Z2086,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1413,(R (R Z2328 u111 111) u125 125),Z3615⟩,⟨(R u82 (R u65 Z864 65) 82),Z1546,(R u119 Z2632 119),Z3828⟩,⟨Z1064,Z1877,Z2921,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z306,Z4059,Z306,Z306⟩,Z1282,(R u44 (R u34 Z2128 34) 44),Z3359⟩,⟨⟨(R u44 Z575 44),Z4161,(R u44 Z575 44),(R u44 Z575 44)⟩,Z1452,Z2363,Z3665⟩,⟨Z934,(R u34 (R u1 Z1668 1) 34),(R Z2699 u120 120),Z3860⟩,⟨(R u82 Z1107 82),(R u34 Z1916 34),Z2968,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4005,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u119 Z1171 119),Z1988,Z3071⟩,⟨⟨Z353,Z4093,Z353,Z353⟩,Z1344,(R u48 (R u44 Z2228 44) 48),Z3521⟩,⟨(R u79 Z660 79),Z1504,Z2511,Z3761⟩,⟨(R u18 Z972 18),Z1780,(R u56 Z2755 56),Z3901⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,Z1211,(R u56 (R u48 Z2028 48) 56),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1397,(R Z2297 u61 61),Z3582⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1529,Z2597,Z3800⟩,⟨Z1027,(R u98 Z1828 98),(R u127 (R u119 Z2850 119) 127),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1254,Z2096,Z3321⟩,⟨⟨Z528,Z4147,Z528,Z528⟩,Z1424,(R u48 Z2332 48),Z3619⟩,⟨(R u82 Z902 82),Z1606,Z2647,Z3832⟩,⟨Z1072,Z1887,(R (R Z2934 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4064,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3395⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2375,Z3688⟩,⟨Z938,(R u98 Z1735 98),Z2710,Z3873⟩,⟨(R u82 Z1114 82),(R u98 Z1936 98),Z2977,Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
