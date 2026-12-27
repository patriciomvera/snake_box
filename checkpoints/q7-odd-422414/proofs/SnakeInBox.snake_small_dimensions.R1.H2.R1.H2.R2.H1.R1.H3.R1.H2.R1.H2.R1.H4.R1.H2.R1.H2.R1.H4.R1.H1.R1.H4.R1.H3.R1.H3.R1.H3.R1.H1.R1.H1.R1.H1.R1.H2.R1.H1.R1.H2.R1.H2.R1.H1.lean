import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2521636 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123154966773776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 99739700883462732043010058) (lf 68726792478797)) (node (node (lf 112710479126669) (lf 2031651) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417102) (lf 132506252353741) (lf 16712114361)) (node (node (lf 30238247673875) (lf 123159664394326) (lf 30238247673875) (lf 30238247673875)) (lf 16443154581) (lf 136904298930391) (lf 3260709)) (node (lf 990878240020267148) (lf 4094107697) (lf 15101296848) (lf 3375457))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 100344827939109294114947084) (lf 9298240007368016167116)) (node (node (lf 13892722831) (lf 16644423726) (lf 13892722831) (lf 13892722831)) (lf 62125695688721) (lf 5839151123) (lf 14020102025498287898684)) (node (node (lf 14429905047) (lf 15033213024) (lf 14429905047) (lf 14429905047)) (lf 3825655833) (lf 51133398278171) (lf 3473719)) (node (lf 6509830173) (lf 1745097) (lf 2007269) (lf 3391851))) (node (node (node (lf 92919001391241) (lf 10469720092) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 12322848423588720590862) (lf 132506789224625)) (node (node (lf 82209907429036952849055752) (lf 113262180548666) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1080961229026295952) (lf 14295916693) (lf 1056881)) (node (node (lf 972878684850667668) (lf 16913309820) (lf 972878684850667668) (lf 972878684850667668)) (lf 1414163272303001642) (lf 68725987057741) (lf 3547567)) (node (lf 1417379) (lf 127008023109831) (lf 13282128667113555558440) (lf 3391859))) (node (node (node (lf 10403045515) (lf 13825761358) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 44535523123217) (lf 7852433461)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 14430036119) (lf 3326217)) (node (lf 12550627467) (lf 68723570860061) (lf 6376087639) (lf 3342675)) (node (lf 56628540137479) (lf 15638012103) (lf 1630362445917470794) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 113813212455051) (lf 110016382146554406048989228)) (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 123709085524113) (lf 136905641238713)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 136903762043033) (lf 3162411)) (node (lf 990895282651824268) (lf 1441184869865881632) (lf 7181492323) (lf 3162467))) (node (node (node (lf 13355835527) (lf 128653061865496) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 14832771277) (lf 1974385)) (node (node (lf 113811198697611) (lf 113261912113206) (lf 113811198697611) (lf 113811198697611)) (lf 7583703081) (lf 14228807826) (lf 139104127525053)) (node (node (lf 48930482233367) (lf 131956428636256) (lf 48930482233367) (lf 48930482233367)) (lf 101717107875993) (lf 12765570287955625000986) (lf 3359035)) (node (lf 6509830161) (lf 1876181) (lf 1612345848116297766) (lf 3539307))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 114363102478534) (lf 132506722107568)) (node (node (lf 792713258540826760) (lf 12483076154) (lf 792713258540826760) (lf 792713258540826760)) (lf 3691421747) (lf 16443482325) (lf 3195139)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 123709890928797) (lf 3260741)) (node (lf 1876137) (lf 1035941177416278150) (lf 132506789404841) (lf 3228021))) (node (node (node (lf 13624369291) (lf 1335386) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 62128917192781) (lf 136905641074869)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 48934106603545) (lf 3375377)) (node (lf 33537051025421) (lf 8389107757) (lf 53332555800657) (lf 3473751)) (node (lf 96218610196615) (lf 14027399305) (lf 130307900137643) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 1679437) (lf 132507057873101)) (node (node (lf 43433863536651) (lf 117659421818926) (lf 43433863536651) (lf 43433863536651)) (lf 96768768688270) (lf 8855378520966094717072) (lf 70926889558077)) (node (node (lf 10268893331) (lf 15033172058) (lf 10268893331) (lf 10268893331)) (lf 1396146124410372118) (lf 136904298930377) (lf 3408175)) (node (lf 1261710) (lf 1441222253261226016) (lf 1876069) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 10469269532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082665643) (lf 14832738445) (lf 62129454063665)) (node (node (lf 13892968591) (lf 12214640694) (lf 13892968591) (lf 13892968591)) (lf 97318524493969) (lf 7852433491) (lf 139104060407996)) (node (node (lf 84628054252200188107210760) (lf 15436914790) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116994424628740264) (lf 53332555817045) (lf 3522875)) (node (lf 417827) (lf 56630151028807) (lf 15638257831) (lf 3342701))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 114363102445710) (lf 7852417075)) (node (node (lf 936845489248256136) (lf 131953878499386) (lf 936845489248256136) (lf 936845489248256136)) (lf 3959873587) (lf 48934106587159) (lf 3350935)) (node (node (lf 10404224881745549475850) (lf 16644964464) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 103366643761306) (lf 139103053717661) (lf 3342667)) (node (lf 1026919682631073954) (lf 5973286983) (lf 132506789159081) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 1335397) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 132505178595533) (lf 2040023)) (node (node (lf 46731190542357) (lf 13825253454) (lf 46731190542357) (lf 46731190542357)) (lf 12685058227) (lf 53332287332377) (lf 3522841)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 53332287299617) (lf 3211609)) (node (lf 127005875364007) (lf 1663051) (lf 1062978719843958954) (lf 10939924496)))) (node (node (node (node (lf 4764852231) (lf 102264782405656) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 6241787981) (lf 139104396091597)) (node (node (lf 113809185431691) (lf 15369355310) (lf 113809185431691) (lf 113809185431691)) (lf 3288719405) (lf 6107603027) (lf 68726792364093)) (node (node (lf 12282159251) (lf 15704342618) (lf 12282159251) (lf 12282159251)) (lf 828762948696850582) (lf 8265118743802991411352) (lf 3522863)) (node (lf 2214830105) (lf 811075) (lf 958565) (lf 3228009))) (node (node (node (lf 9740205152083657170950) (lf 102265050841116) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167038635) (lf 44535523139599) (lf 13577380161131920359472)) (node (node (lf 44532435656719) (lf 131953610063926) (lf 44532435656719) (lf 44532435656719)) (lf 132503030800529) (lf 7852499029) (lf 8658067569)) (node (node (lf 119309428007061) (lf 16108003440) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 51133398294557) (lf 3408193)) (node (lf 1466531) (lf 56630151012359) (lf 1044962122311188646) (lf 3457393))) (node (node (node (lf 9597722763) (lf 12215148598) (lf 9597722763) (lf 9597722763)) (lf 4094009357) (lf 62127843434573) (lf 203416228479026)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 12617996333166656897046) (lf 3514795)) (node (lf 12550643867) (lf 4094124077) (lf 1135028616360984732) (lf 3440975)) (node (lf 56628540153895) (lf 7047159881) (lf 1925227) (lf 3375485))) (node (node (node (lf 95117487743115) (lf 15704342563) (lf 95117487743115) (lf 95117487743115)) (lf 26941189349391) (lf 114912858284177) (lf 1761463)) (node (node (lf 117108525703317) (lf 131955220676686) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 123709622509781) (lf 3490077)) (node (lf 103914386186381) (lf 139100905906333) (lf 106390194929471083827036192) (lf 3473755)) (node (lf 8486322021408760414342) (lf 58829979639883) (lf 1941613) (lf 9664225296))))) (node (node (node (node (node (lf 1138823) (lf 15369109520) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 99740291179273090748661770) (lf 68726792478765)) (node (node (lf 112711552966797) (lf 2031779) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899384334) (lf 123709085556881) (lf 16712016089)) (node (node (lf 47830433718291) (lf 14362124374) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 123709622509721) (lf 3309861)) (node (lf 990895282651873428) (lf 4094107681) (lf 15101264080) (lf 3490145))) (node (node (node (lf 13355786375) (lf 10201374744) (lf 13355786375) (lf 13355786375)) (lf 32438747488267) (lf 14027432139) (lf 8855504637150434525356)) (node (node (lf 113811198713999) (lf 138550143057966) (lf 113811198713999) (lf 113811198713999)) (lf 3288702993) (lf 6107586579) (lf 139104664527069)) (node (node (lf 7896026202252887867526) (lf 15369764960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825639449) (lf 52232909905947) (lf 3506487)) (node (lf 2214797329) (lf 1876169) (lf 1892455) (lf 3441003))) (node (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 132506990739664)) (node (node (lf 114908697059469) (lf 117660227125306) (lf 114908697059469) (lf 114908697059469)) (lf 1080961228892078224) (lf 14832836821) (lf 1056865)) (node (node (lf 7969822186296669536392) (lf 128658296356966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414163272303001626) (lf 68725987057693) (lf 3178821)) (node (lf 1482915) (lf 118211393151111) (lf 13282160193960214593576) (lf 3424627))) (node (node (node (lf 11476787339) (lf 14362001443) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 62128917192783) (lf 13724936101521842143284)) (node (node (lf 14161191059) (lf 15704342595) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 972895731106496662) (lf 3293453)) (node (lf 837755303000948874) (lf 4094074909) (lf 6376087631) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 13490512009) (lf 1630362445917470762) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 16644177936) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 129206509461643) (lf 110016824868412175078228012)) (node (node (lf 25839664226311) (lf 102266258800686) (lf 25839664226311) (lf 25839664226311)) (lf 96218744414351) (lf 132505178546321) (lf 136905641107641)) (node (node (lf 47832446984199) (lf 131955757547606) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501828646) (lf 136904298930389) (lf 3244331)) (node (lf 10335993998) (lf 1441222253529727024) (lf 106993846205060452603936802) (lf 3309923))) (node (node (node (lf 11208417415) (lf 131951596797976) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 15906513101) (lf 62129722695761)) (node (node (lf 11745222791) (lf 117659958689846) (lf 11745222791) (lf 11745222791)) (lf 7583703057) (lf 1744981) (lf 139104597410012)) (node (node (lf 31337759301641) (lf 16644833376) (lf 31337759301641) (lf 31337759301641)) (lf 136901614280857) (lf 12765570287955624935450) (lf 3391803)) (node (lf 1335331) (lf 125358554317000) (lf 1612345848116068390) (lf 3178861))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 936862535504150670) (lf 1085497268139327664)) (node (node (lf 936828446616682632) (lf 15369453626) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959857203) (lf 14832803989) (lf 3227907)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 846779546229620890) (lf 139103322218701) (lf 3293509)) (node (lf 1482925) (lf 1035945575462789254) (lf 136904835915977) (lf 3277173))) (node (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 62128917192777) (lf 1135043461982748852)) (node (node (lf 12013756563) (lf 117661569302606) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 53332287348809) (lf 3490065)) (node (lf 51131384602653) (lf 8389107741) (lf 53332555800609) (lf 3490135)) (node (lf 127005338443943) (lf 15638143177) (lf 129207851638955) (lf 3539327)))) (node (node (node (node (lf 4764803079) (lf 10939990040) (lf 4764803079) (lf 4764803079)) (lf 11879653513) (lf 5436448843) (lf 132507057873069)) (node (node (lf 43433863536647) (lf 11677679662) (lf 43433863536647) (lf 43433863536647)) (lf 96768768655502) (lf 8855446076609772716176) (lf 68727329366109)) (node (node (lf 10268893319) (lf 827482) (lf 10268893319) (lf 10268893319)) (lf 12282388647) (lf 123709622395033) (lf 3440943)) (node (lf 1228942) (lf 581699) (lf 827491) (lf 3457383))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (lf 96218878664843) (lf 15906480269) (lf 13577380161132188991568)) (node (node (lf 7600842263877932630150) (lf 15369420854) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849705) (lf 6241853525) (lf 1139544861982818492)) (node (node (lf 119307280507029) (lf 15704342629) (lf 119307280507029) (lf 119307280507029)) (lf 1116994424628740248) (lf 53332555817037) (lf 3277117)) (node (lf 811043) (lf 56630687899719) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 2885902347) (lf 11677319203) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 113813011087502) (lf 203417436569682)) (node (node (lf 936845489248239752) (lf 16644522042) (lf 936845489248239752) (lf 936845489248239752)) (lf 3691405331) (lf 48934106488855) (lf 3416479)) (node (node (lf 10404368996933625331722) (lf 138554572243056) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 102816283967642) (lf 139103053652125) (lf 3391821)) (node (lf 1368103) (lf 7047028807) (lf 8855486620552901755048) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 1876131) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488486540) (lf 114912858316945) (lf 2039991)) (node (node (lf 86321931657363) (lf 15369617486) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 53332287234073) (lf 3162395)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 106390194929471084095537232) (lf 3359067)) (node (lf 127005338427527) (lf 50033081294923) (lf 129758144315562) (lf 95667175669776)))) (node (node (node (node (lf 2617434119) (lf 113259898847256) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 7315529805) (lf 139104396091565)) (node (node (lf 9731956871) (lf 126455514972206) (lf 9731956871) (lf 9731956871)) (lf 3288719401) (lf 5704933395) (lf 14020102025498824900700)) (node (node (lf 14429642899) (lf 16107044954) (lf 14429642899) (lf 14429642899)) (lf 1515577) (lf 9150562459341049888920) (lf 3359031)) (node (lf 53328528777241) (lf 630857) (lf 1876195) (lf 3260777))) (node (node (node (lf 84122371432583) (lf 10469531676) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 43435743043599) (lf 132507057856721)) (node (node (lf 82208726765350394861289480) (lf 16644489270) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 797232803100295312) (lf 14564368595) (lf 8658067553)) (node (node (lf 119309428007049) (lf 2031717) (lf 119309428007049) (lf 119309428007049)) (lf 33539064487979) (lf 51133398229021) (lf 3473729)) (node (lf 1859747) (lf 56630687883271) (lf 1908841) (lf 3482023))) (node (node (node (lf 10403029131) (lf 12482723875) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 44535523155985) (lf 2007157)) (node (node (lf 5570224147) (lf 737347) (lf 5570224147) (lf 5570224147)) (lf 102816619585683) (lf 12617996333166656798742) (lf 3547567)) (node (lf 102814874558611) (lf 4094124061) (lf 6510338139) (lf 3457359)) (node (lf 30239724199943) (lf 5973286921) (lf 59930565173323) (lf 3391869))) (node (node (node (lf 112709673787531) (lf 15704809578) (lf 112709673787531) (lf 112709673787531)) (lf 26941189316623) (lf 132506252353743) (lf 136354878636214)) (node (node (lf 954862087250813074) (lf 16644685902) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443187381) (lf 136903762043093) (lf 3178789)) (node (lf 121506572230797) (lf 851282596235411612) (lf 123709890961617) (lf 3490139)) (node (lf 1384489) (lf 50033081278475) (lf 68727060930667) (lf 113259361976336))))) (node (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 99740291233316286277107722) (lf 68727060930637)) (node (node (lf 918828891648401546) (lf 16912449571) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360112928808026126) (lf 132505178579089) (lf 16711884985)) (node (node (lf 30238247673863) (lf 15369683030) (lf 30238247673863) (lf 30238247673863)) (lf 31339772796967) (lf 136903762043081) (lf 3326245)) (node (lf 990895282651873420) (lf 4094042145) (lf 123709823844560) (lf 3514795))) (node (node (node (lf 10134610055) (lf 15369175064) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 14832738507) (lf 9298226494919463764140)) (node (node (lf 11745222795) (lf 102266795671606) (lf 11745222795) (lf 11745222795)) (lf 7583703085) (lf 102157552558725185994768402) (lf 139104664527037)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 50033349713947) (lf 3522871)) (node (lf 53328528744465) (lf 1745101) (lf 57731273482311) (lf 3457387))) (node (node (node (lf 110512261243017) (lf 10469810204) (lf 110512261243017) (lf 110512261243017)) (lf 8633913991695816810658) (lf 114912858300559) (lf 132506990739632)) (node (node (lf 114908697059465) (lf 12482986042) (lf 114908697059465) (lf 114908697059465)) (lf 1466419) (lf 16443449557) (lf 3162371)) (node (node (lf 972878684850667656) (lf 131956831289446) (lf 972878684850667656) (lf 972878684850667656)) (lf 1414163272302936090) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 1417385) (lf 127007486173319) (lf 136905372803303) (lf 3473779))) (node (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 53331750412305) (lf 139104933028053)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 1777753) (lf 3162383)) (node (lf 1286173) (lf 8389107765) (lf 6376054863) (lf 3408215)) (node (lf 88859811120682653817520134) (lf 14564335817) (lf 1630362445917274154) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 113263389532298) (lf 110016824881924623227781164)) (node (node (lf 43431850270727) (lf 11677491246) (lf 43431850270727) (lf 43431850270727)) (lf 792729753094504590) (lf 132506252353681) (lf 1121530463204868280)) (node (node (lf 10256632912558071889926) (lf 16644751446) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1396146674501828630) (lf 123709622493337) (lf 3309867)) (node (lf 10335993998) (lf 1441222253529727008) (lf 126459139874978) (lf 3342691))) (node (node (node (lf 13355901063) (lf 16644243480) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 14027432077) (lf 62129722695729)) (node (node (lf 13892706439) (lf 12214550582) (lf 13892706439) (lf 13892706439)) (lf 97318524526737) (lf 5973385299) (lf 139104597409980)) (node (node (lf 48932092911641) (lf 138553498501216) (lf 48932092911641) (lf 48932092911641)) (lf 136901614182553) (lf 12765570287405265141786) (lf 3473723)) (node (lf 319523) (lf 1630279) (lf 1612345298024710182) (lf 3244397))) (node (node (node (lf 1812062219) (lf 131951865233436) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 936862535504150670) (lf 7852548179)) (node (node (lf 7674638247921714299016) (lf 126456320278586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 50031738707987) (lf 16644915306) (lf 50031738707987) (lf 50031738707987)) (lf 103366643826858) (lf 123709890863261) (lf 3342661)) (node (lf 1876141) (lf 1646665) (lf 136905372803273) (lf 3309941))) (node (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 62128917192721) (lf 1117027413064843444)) (node (node (lf 14161240211) (lf 13825163342) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 53332287348761) (lf 3522833)) (node (lf 51131384569869) (lf 95509714816837451367415836) (lf 70925010313297) (lf 3539287)) (node (lf 100616656707719) (lf 15638012041) (lf 129758144512202) (lf 83572547584016)))) (node (node (node (node (lf 1543626759) (lf 95667712540696) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 6241755211) (lf 139104127639757)) (node (node (lf 9961593089371192508422) (lf 123156980039726) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 96218677297294) (lf 50033618231379) (lf 68727329366077)) (node (node (lf 12282175639) (lf 1876058) (lf 12282175639) (lf 12282175639)) (lf 12282388631) (lf 136904298930329) (lf 3457327)) (node (lf 10335993998) (lf 614467) (lf 860261) (lf 3506535))) (node (node (node (lf 13745036271623) (lf 95667980976156) (lf 13745036271623) (lf 13745036271623)) (lf 129204361732267) (lf 1695823) (lf 13577380161132188991536)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 7852466261) (lf 1056863)) (node (node (lf 101715094462601) (lf 15705350250) (lf 101715094462601) (lf 101715094462601)) (lf 9150418326558640242840) (lf 68725987057755) (lf 3350935)) (node (lf 1368227) (lf 56630687948871) (lf 15504007335) (lf 3375473))) (node (node (node (lf 5033385995) (lf 11678277678) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 1712209) (lf 203417436569650)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 47834326425623) (lf 3449251)) (node (node (lf 10537361555) (lf 16913465468) (lf 10537361555) (lf 10537361555)) (lf 1548349) (lf 1135030266232471756) (lf 3359055)) (node (lf 30239724216359) (lf 5973352521) (lf 9150634525732254580904) (lf 3187075))) (node (node (node (lf 9887797121271134789642) (lf 15435874339) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1433647) (lf 123709085573321) (lf 1892567)) (node (node (lf 99516339626131) (lf 126457662455886) (lf 99516339626131) (lf 99516339626131)) (lf 16443154611) (lf 12691760790363645214744) (lf 3244315)) (node (lf 86322065875085) (lf 139100906021021) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 8486322024707362447522) (lf 58829174317131) (lf 1062978719843958954) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 5436448781) (lf 132507057627309)) (node (node (lf 96216999387271) (lf 128654538260526) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 6107619411) (lf 14020102025498824900668)) (node (node (lf 12282159239) (lf 2031706) (lf 12282159239) (lf 12282159239)) (lf 3825655861) (lf 9150593986187708924056) (lf 3408183)) (node (lf 2214830097) (lf 11953940565911115726914) (lf 1908965) (lf 3309929))) (node (node (node (lf 92918464454791) (lf 113260167282716) (lf 92918464454791) (lf 92918464454791)) (lf 129205167055019) (lf 12322848423588720623686) (lf 132507057856689)) (node (node (lf 82209907429036952849072140) (lf 138550679928886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1080961229026328744) (lf 14832804051) (lf 1056893)) (node (node (lf 828746454143238280) (lf 2031845) (lf 828746454143238280) (lf 828746454143238280)) (lf 33539064422427) (lf 68725718605853) (lf 3506497)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 62129454243913) (lf 3539313))) (node (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (lf 7315234829) (lf 53331750412361) (lf 8389566549)) (node (node (lf 5570256915) (lf 15033172035) (lf 5570256915) (lf 5570256915)) (lf 819754100241744018) (lf 12617996332616565440534) (lf 3383707)) (node (lf 102814874558603) (lf 8389107771) (lf 6510338135) (lf 3490127)) (node (lf 56628540203047) (lf 14027399367) (lf 59930564976683) (lf 3416479))) (node (node (node (lf 112710479093899) (lf 16107044899) (lf 112710479093899) (lf 112710479093899)) (lf 25841409253391) (lf 123709085573265) (lf 16712114409)) (node (node (lf 954862087519248530) (lf 138552290541646) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058197) (lf 119311441764505) (lf 3195173)) (node (lf 121508719730843) (lf 1135011022429913260) (lf 123709823844560) (lf 3244381)) (node (lf 3288670247) (lf 58829174300683) (lf 62129722712141) (lf 117657408552976))))) (node (node (node (node (node (lf 1335431) (lf 128652524994576) (lf 1335431) (lf 1335431)) (lf 3825541129) (lf 129206509478091) (lf 68727060930605)) (node (node (lf 918828892453707914) (lf 16912769148) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510375) (lf 132506252353737) (lf 136905641238745)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 119311441666201) (lf 3162407)) (node (lf 8117414155484147122316) (lf 3825606689) (lf 1859683) (lf 3539297))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 15906480331) (lf 9298240007367613317292)) (node (node (lf 13892706443) (lf 12214362166) (lf 13892706443) (lf 13892706443)) (lf 3288670225) (lf 118211795902611) (lf 139104664395965)) (node (node (lf 31337759301653) (lf 128657893703776) (lf 31337759301653) (lf 31337759301653)) (lf 11511025036863824265240) (lf 12765570287955625001034) (lf 3211577)) (node (lf 6509830169) (lf 1876173) (lf 1612345848116297798) (lf 3506539))) (node (node (node (lf 900812294115631238) (lf 15369207836) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 114912858267791) (lf 132506990543024)) (node (node (lf 114910844559501) (lf 123157785346106) (lf 114910844559501) (lf 114910844559501)) (lf 32439284441139) (lf 14564368533) (lf 3187075)) (node (node (lf 972878684850651272) (lf 16644882534) (lf 972878684850651272) (lf 972878684850651272)) (lf 1414162721943142426) (lf 139103322218709) (lf 3227973)) (node (lf 1482921) (lf 1035945575865450695) (lf 132506789404873) (lf 3506547))) (node (node (node (lf 11476885643) (lf 737315) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 62127843434513) (lf 139104933028021)) (node (node (lf 12013723795) (lf 2031683) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 53332287348821) (lf 3211535)) (node (lf 51129505521691) (lf 4094009373) (lf 1843297) (lf 3424599)) (node (lf 100617059377319) (lf 15638077641) (lf 1630361895557480490) (lf 3473791)))) (node (node (node (node (lf 89070240874630) (lf 85772107743256) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 128656552321162) (lf 139104396091627)) (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 8265082710607389065360) (lf 2072701)) (node (node (lf 10256777027746147745798) (lf 138552827412566) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1396146674501730326) (lf 136903762026649) (lf 3359023)) (node (lf 1261718) (lf 1441222253529661472) (lf 128658163130530) (lf 3408231))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 90068884532266470469812234) (lf 15906611405) (lf 62129722499121)) (node (node (lf 113811198697607) (lf 123157516910646) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849709) (lf 6241820755) (lf 139104597278908)) (node (node (lf 84628054252200188107210772) (lf 15435874405) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 833265998702641304) (lf 1810525) (lf 3506491)) (node (lf 352291) (lf 47834058006599) (lf 15638257891) (lf 3309933))) (node (node (node (lf 2885804043) (lf 16644276252) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 114363102478478) (lf 7852548147)) (node (node (lf 936845489248256140) (lf 128655343566906) (lf 936845489248256140) (lf 936845489248256140)) (lf 32439284424723) (lf 1761367) (lf 3326211)) (node (node (lf 50031738707979) (lf 138554169589866) (lf 50031738707979) (lf 50031738707979)) (lf 103366643826842) (lf 139103322218653) (lf 3162443)) (node (lf 1876149) (lf 5436416071) (lf 136905372803241) (lf 3342709))) (node (node (node (lf 15944059559947) (lf 1876003) (lf 15944059559947) (lf 15944059559947)) (lf 15906349229) (lf 123709085573325) (lf 2040039)) (node (node (lf 15944596496403) (lf 123159127523406) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 48934106505241) (lf 3162391)) (node (lf 85835946946058649289785356) (lf 103916399665309) (lf 70925010280529) (lf 3178841)) (node (lf 100617059360903) (lf 8560262142083443769480) (lf 129758144512170) (lf 85771570872336)))) (node (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 7315497035) (lf 139104127639725)) (node (node (lf 9731956875) (lf 11677769774) (lf 9731956875) (lf 9731956875)) (lf 1450033) (lf 5839167571) (lf 68727329235005)) (node (node (lf 14429659287) (lf 15435874394) (lf 14429659287) (lf 14429659287)) (lf 12282290327) (lf 136903761928345) (lf 3506479)) (node (lf 18143888220177) (lf 680003) (lf 893029) (lf 3211625))) (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431499) (lf 44535523139655) (lf 13577380161132188794928)) (node (node (lf 26940249612303) (lf 128655075131446) (lf 26940249612303) (lf 26940249612303)) (lf 132503030833297) (lf 5973385237) (lf 25636634718)) (node (node (lf 119309428007063) (lf 16107044965) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424628641944) (lf 53332555816989) (lf 3375425)) (node (lf 1400995) (lf 47834057990151) (lf 15503777959) (lf 3408241))) (node (node (node (lf 5033517067) (lf 12214255651) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 53331750412365) (lf 203417436438578)) (node (node (lf 1812127763) (lf 13825065027) (lf 1812127763) (lf 1812127763)) (lf 102816619602099) (lf 12617996333166656897094) (lf 3482023)) (node (lf 10537361547) (lf 4094124085) (lf 1008927826794610844) (lf 3408207)) (node (lf 56628003282983) (lf 7047094345) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 15436374118) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349415) (lf 132505178595529) (lf 1892535)) (node (node (lf 99516339658901) (lf 128656685744206) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 12691792317210304249880) (lf 3375389)) (node (lf 121506572230805) (lf 139100905971869) (lf 106390194929471084095471648) (lf 3440987)) (node (lf 8486285992611741450374) (lf 58829979623499) (lf 129207784521898) (lf 102264245534736)))) (node (node (node (node (lf 4765048839) (lf 10201284632) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 7315628109) (lf 139104127393965)) (node (node (lf 11745239183) (lf 131953073193006) (lf 11745239183) (lf 11745239183)) (lf 7583703087) (lf 50033618214931) (lf 14020102025498824769596)) (node (node (lf 14429642887) (lf 16912449626) (lf 14429642887) (lf 14429642887)) (lf 3825655849) (lf 51133398278219) (lf 3424567)) (node (lf 53328528777233) (lf 1679561) (lf 1941733) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 117658213859356) (lf 110511187370119) (lf 110511187370119)) (lf 129204361715851) (lf 12322848423588720623630) (lf 132507057660081)) (node (node (lf 82209907429036952849072136) (lf 12482797626) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1080961229026328720) (lf 16443416787) (lf 8657969249)) (node (node (lf 972861642219094152) (lf 16912449637) (lf 972861642219094152) (lf 972861642219094152)) (lf 32439015923739) (lf 68725987057749) (lf 3522881)) (node (lf 1384611) (lf 113812943986823) (lf 62129454243881) (lf 3359091))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 62127843434569) (lf 8389566517)) (node (node (lf 10134659219) (lf 1876035) (lf 10134659219) (lf 10134659219)) (lf 837768498751226002) (lf 14564384967) (lf 3293449)) (node (lf 12550627475) (lf 33539064504349) (lf 6510338127) (lf 3539279)) (node (lf 56628003266567) (lf 14564270279) (lf 58830516477995) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 132505178595473) (lf 16712114393)) (node (node (lf 1237015) (lf 14362034262) (lf 1237015) (lf 1237015)) (lf 16443220149) (lf 123709622509769) (lf 3227941)) (node (lf 846763051944411276) (lf 1135011022027194524) (lf 15101296856) (lf 3318163)) (node (lf 3825541159) (lf 58829979607051) (lf 62129722712109) (lf 9664413712))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fca4abc5970c15 0x10f24acc2ab053e 0x169a4adc4630abe 0x16a24aec3930732) (w 0xeaa4afc1ad0366 0xf74227496187ca 0x1f4c389496388a6 0x25963f087368e27)) (q (w 0x1cfa239c473089d 0xaac1c8473f8db6 0x25a63f0870e92cf 0x1b7636e87df0d6d) (w 0x1adc3c087e10fbd 0x1ca24b6c57912d7 0x1b5c3c947298fc2 0x1c3a4b7c5ad0f27))) (q (q (w 0x108c4b0470f92ca 0x25ce3f087b492e3 0x1f443d649758fbe 0x182e1ce860b0e8e) (w 0xa52375c7850dd5 0x77413f4977847a 0x25ee4b487b492f3 0x21324bec29f0721)) (q (w 0x1ada4bfc91b0a6e 0xeb422949818fd2 0x26161ad884c9307 0xa4a4c3c1130325) (w 0x157447f49898162 0x1584488498b8ab6 0xa024c5c98b1202 0x11f4228498d844a)))) (q (q (q (w 0x26460908194931f 0x19124c9c35d0715 0x1ab24cac6490856 0x1cda4cbc26104ca) (w 0x183c32149998e52 0x267630785ec9337 0x160a4cfc5130b05 0x45c0c749a188f6)) (q (w 0x269608b81929347 0x22aa4d3c9a31121 0x26a60c78115022e 0x45c4d5c0b111d5) (w 0x6424d6c18f0322 0x219400749af8162 0x4fa4d9c0a51363 0x22a24dac503022e))) (q (q (w 0x3a4dbc8890162 0x26e64448859014a 0x141e08b8507027d 0x1cf43c1c7850f05) (w 0x1d6a4ddc5770e7b 0x1454346475b8f76 0x26fe2438582937b 0x1c5c3aec7850eb9)) (q (w 0x1b5636a871e9383 0xe3c3ed87dd0e71 0x1dce3f087728e73 0x1b6439749c38f02) (w 0x27163ee872a8e5f 0x231a397c72f0ef5 0x1af449649c78d86 0x272e36189109393))))) (q (q (q (q (w 0xe3a434c869001d 0x158448749bb9376 0x221c00749cd923e 0x21b6436800e939f) (w 0x55c42ec85d001d 0x1b443a649d182aa 0xeaa4e9c705073a 0x27562a5854708ea)) (q (w 0x27662bf89d78b06 0x16023f2c7e50d6d 0xeac2a589db88de 0x27764ec85130a1a) (w 0x277e2a585470755 0x278644980b111d9 0x278e2b1856511fd 0x24144f2c9dd11d5))) (q (q (w 0x27a62b0856313cf 0x27ae43480a711d9 0xa0c4f6c6d70e29 0x11bc1d549ef8e76) (w 0x22ac2b088ac93e3 0x24142b0891493e7 0xeac439800e93eb 0x1c6e3f0871a90e7)) (q (w 0x1c8a4fbc30f0e6e 0x168435546d98db2 0x1f4c3b347238b3e 0x27e63f087628ecf) (w 0x1f9a4fdc859001d 0x1c5635b87150f76 0x1b6c38c49fd8506 0x27fe3b387588e33)))) (q (q (q (w 0xc42119c2330521 0x27e43c04a0185a2 0x280e3ee87da93f3 0x1bf23b1c9650ec5) (w 0x1c9e0de87270fae 0x584502c0a70321 0x28260588290940f 0x742505c161001d)) (q (w 0xe72506c90510ca 0x16843564a0f8e86 0x221c0e84a118b3e 0x1b4438248879282) (w 0xba43a686d1837a 0x1f0432b42e9873a 0x2940c847058da6 0x2856088818e9427))) (q (q (w 0x21945054a1782be 0x216450b800e90cb 0x1cf41c74859914a 0x5840af88688e7b) (w 0x286611e828e9417 0x3a50dc0a50329 0x17ca50ec16102be 0x2c40ca4a1f847a)) (q (w 0x288e4e2871c9443 0xb441a14a258686 0x1dd63ee8774944f 0x17144834a298eca) (w 0x1b0c4954a2b9216 0x28be3c98768945b 0x1602389c7130e3d 0x2c4237844f084a)))))) (q (q (q (q (q (w 0x112421283aa8e3f 0x28ce2378a318b02 0xa5251ac7d30eb1 0x127448b4a3783e2) (w 0xd741ad88509473 0xe3c4b287de9477 0x25961b587df8d6e 0x28f6466835b1091)) (q (w 0x28fe41a836b1145 0x2906425836b129d 0xc9e49d8727064d 0x3f2393c855001d) (w 0x290e07084cb02ee 0x249a430c861001d 0x8ec1484a458b12 0x6d40fb4a478152))) (q (q (w 0x19141f385d483ef 0x1e143f44a498c8e 0xf941f586488fd3 0x293636b87b89497) (w 0x210c496853d1221 0x167c2158626949f 0xe841d2849294a3 0x29561e2845094a7)) (q (w 0xcce19b81c70665 0xcd60e281cb0669 0xb14168834f118d 0x295e14e8390866f) (w 0x1ad414e89ef0721 0x29663e987c293df 0x1efa52dc423081d 0x72c19847bf8fc2)))) (q (q (q (w 0x140b147e1838a 0x297e10882ba94bb 0x298645681dd122d 0x298e3e087dd0e39) (w 0x3a532c155031d 0x1892533c11f0236 0xbdc1a74a698b3e 0x1cdc1c64a6b85de)) (q (w 0xe344cc834294db 0xd4c130824694df 0x29c0568a1d069e 0x29ce3ea86c494e3) (w 0x29d60de80010df6 0x1fda53bc21f044e 0x1ffa53cc8c10142 0x192253dca0b0136))) (q (q (w 0x1f743e04a7d888a 0x298e531830c94ff 0x1e3a538c2db14e1 0x24aa3e0c7c10fba) (w 0x2432540c98b0ce2 0x241a541c9470cea 0x2a0c542c66f0ce2 0x262c338891c9507)) (q (w 0xe3a4c5ca810ab6 0x2387c2810e1e 0xf2a362c6c70d8a 0x280c3db46c787ba) (w 0x2a1e01684509503 0x1b4c39582d10681 0x1b1c22746d38e22 0x97c12446c788a6))))) (q (q (q (q (w 0x1c463ee87109513 0x2a24149472b8e56 0xb441864a89852a 0x6d40db82949517) (w 0x20b2544ca89151b 0x26641a24a8f8642 0x7d60da81f49333 0x2a4646982251141)) (q (w 0xd1a549c4770755 0x1b6c3984a9585a2 0x1cc608f81928db7 0x2a5e475867111f5) (w 0x16b254cc3211039 0x166c2c64a9b83ba 0x2b40c94a9d8376 0x19c03485f6953f))) (q (q (w 0x191c1f3848e9543 0x1942fb4aa38c8a 0x183c2f74aa580c6 0x2aa632d8654954f) (w 0x1cea3aac9730ea9 0xbc14946d78dae 0x1ad41ad8a6e92e7 0x2aae11e829094df)) (q (w 0x1aba36bc6d70f71 0x2ab632d87b986aa 0x29ba557c60f0d55 0x19cc4954ab185a2) (w 0x22aa55ac8af1567 0x196255bc6730ce2 0x19bc2c64ab985a2 0x2af633b858c9577)))) (q (q (q (w 0x2b40588a1d0485 0x6dc0c7819300ce 0x2afe262866c943b 0x1cb4560c7bb0f49) (w 0xbfc355472d8bce 0x99c1484ac38d62 0x82c1484ac584c2 0x82c01581f8958f)) (q (w 0x19b2564c291052a 0x19c14a4acb85ea 0x1f743d04acd9512 0x1142568c71d159f) (w 0x18fc3114ad388ee 0x2b5e2c48a8295ab 0x17843e187d30f45 0x1b6c1a047c38ca6))) (q (q (w 0x2b6e2e3864295b3 0x16e24bdc97b0501 0x1c443d04add83a6 0x1e8608d818e8e23) (w 0x1ac256fc5f90c85 0x1f543a74ae18992 0x2b8e23d857c8e9f 0x259a4c3c0ad130d)) (q (w 0xa7440449678d6a 0x9d414f8ae5913e 0x25664ac8ae495cf 0x652572c5fb0d41) (w 0x18da574c0ad0056 0x1f4c3c84aeb8bf6 0x2bb6090818e8fa7 0xeaa577c0670321))))))) (q (q (q (q (q (q (w 0x2c42274af18986 0x2bd60e582c295e7 0x175257bc4bd0afd 0x2be63218647042a) (w 0xeaa57dc069081d 0x9fa57ec4f909fe 0xeaa57fc30f0e26 0xf7c1d54b018a22)) (q (w 0x2c1657e85829607 0xafe16081c5057d 0x12a2160ca230619 0x8fc14a44a9897a) (w 0x179656085e49447 0x112a4f8c47513e1 0x114a583c47d0142 0x15844d84b098162))) (q (q (w 0x204c0074b0b90d2 0x23cc2b189149027 0x2a5416882c0961b 0x453987428583) (w 0xdc01a8743873a 0x4bc09880f101de 0xb3c53a4035832e 0x158c48e4037858e)) (q (w 0x6fc00740ef91f6 0x4be24383aa81e3 0x15fa098c0970321 0x146c0dfc5830852) (w 0x23aa539c39f074a 0x2a564f188ed0ac2 0x64a225c3cb0895 0x2c460c88b0f81ca)))) (q (q (q (w 0x15fa4e9c9d30379 0x1aaa589c58107ca 0x15844624b15898a 0x52c41f4b179186) (w 0x158448b4b1991fe 0x15844494b1b920e 0x158440f4b1d9122 0x14f43504b1f903a)) (q (w 0x246a590c6b50bf6 0x15d2591c90b0ac2 0x11b42bc4b258e7a 0x2ca62418580964f) (w 0x1f8a595c96b0ae9 0x1adc2938b2d8eea 0x156c35d8535165f 0x163633a858c9663))) (q (q (w 0x2cce1f983fb0e85 0x2cd635e836b0719 0x1962312c42f0c49 0x178259bc5e7067e) (w 0xf8c0244b398bf6 0x17143244b3b8046 0x136c4fc8578967b 0x2cfe1ae88bc93f3)) (q (w 0x125624f84950e85 0x127e289850d0755 0x4ba580c50b1601 0x9ac312412f8902) (w 0x1de2312c6490c86 0x179c29387a50f76 0xd323ddc3f90f4b 0x1225a0c2f505fe))))) (q (q (q (q (w 0x2d0e06980cf0042 0x113a563cac70529 0x15d25a2c06900c2 0x11a4e1c5291386) (w 0x18542f64b47842e 0x2840c94b49880e 0x2d3604b818a9697 0x1b6618686d90ed5)) (q (w 0x1daa5a7c4630c65 0x1ada3f4c6b70fd2 0x150c5954b518fc6 0x228c1ba883496a7) (w 0x2caa5aac5350a6e 0x1f743f14b578a6a 0x1f8e35b87db8fb6 0x1d341ce4b598d36))) (q (q (w 0x2d6e3ec869c8e9b 0x1a823b5c7850ed5 0x1faa3edc6b70fb6 0x1adc1a38b5d8db6) (w 0x1c963a0872496bf 0x2d8635b830d0fd6 0x11225b1c1a71655 0xd0a5b2c44f0052)) (q (w 0xb42294b6786c2 0x11ec5b24b69832a 0x2db605087f296d7 0x2dbe2248b650795) (w 0x1ada5b8c4630c6d 0x1d1c1ce497592ea 0x2dce0d487f28e8f 0x27c45bac40716dd)))) (q (q (q (w 0x1d2c1ce4b778756 0x2de612b860a8e97 0x169c2d682010b85 0x2db60d48b6c8403) (w 0x64c0aa809b001d 0x20d43f9815714ce 0x21540d081a9134e 0x1e143bd4855899e)) (q (w 0x269e5ae86b68ef7 0x17bc2f6806b0819 0x269e4d3834294cf 0x14a23c8ca350f21) (w 0x2cb42944a358292 0x130c2c14b2d8d6e 0x16ec3224b5d8b02 0x2df61da843c96f7))) (q (q (w 0x190a4adc3b512b5 0xc841c84b7f8b8a 0xb7e0dc82de9703 0x163a336c5a10cd9) (w 0x6e416e458f8376 0x90e0db824285bb 0x922122c1b70489 0x6dc1234249836e)) (q (w 0x7e60da81f8848f 0x188a335c5a10cd5 0x16742e946238b3e 0x175e2ce85d68ba7) (w 0x1882313c59f0c4d 0x16742ea46218b3e 0x2afe2d08abe8bab 0x2af255dc1bb1575)))))) (q (q (q (q (q (w 0x16845654abd8376 0x16360dd858c9597 0x1012116c1af0459 0xe542014405872a) (w 0x10061ca84008807 0x1702117c1af045d 0x16542e145c18b2a 0x198e2cc86628b87)) (q (w 0x1822306c5970c19 0xe5c25246098b2e 0x8ae0d7822a894b 0x78a0f2c1ad03c9) (w 0x6cc2c541e3835a 0x2b562cf8ad48b17 0x2b22511c0a51445 0x1afc5934a8d951a))) (q (q (w 0xc9e44083269593 0x27e253bc1af14ed 0xe5459949f98aba 0x2c963618b24964f) (w 0x1252599c55b16ad 0x156c4e14495872e 0x28ce1cf8a329387 0x29c24b2c6bd12c9)) (q (w 0x1b340004a71801a 0x1b3e36780008d9b 0x2364c6c90001 0x1bec0de40018d96) (w 0x1bee37e81bc8d97 0x6f237ec6ff0379 0x1c0c0de46ff8e02 0x1c063a2839c837b)))) (q (q (q (w 0x10821cec7490739 0x1fac35b44218ea6 0x1ade3f386b68e07 0x1be2210c7dd0841) (w 0x1d0437646f98f0a 0x1bc63a086f08ddb 0x1b923a0c7d50f11 0x1f5437746e58faa)) (q (w 0x1bce3ea86f28ddf 0x1c22383c7d50e0d 0x1f5c36447098faa 0x1bee3eb86fa8d93) (w 0x1e62380c7d70e01 0x1f443e447458fa2 0x63e880008e93 0x1d1a37ec7d10df9))) (q (q (w 0x1ecc3cd47478fa2 0x1bfe3d986fe8ea7 0x1b7a1cec7b30739 0x1dfc37146df8efe) (w 0x1b363bf86cc8dc7 0x1b823a5c77f0e95 0x1cd436746e18e6a 0x6d60da800e8d9f)) (q (w 0x3a0e1c1c3001d 0x6ac00741bb8376 0x6de0db800e8357 0x3a0dcc1b9001d) (w 0x21c400741c18382 0x1dfe43b800e8e6b 0x3a3c2c87f001d 0x220c00747899066))))) (q (q (q (q (w 0x1e6e43d800e8f33 0x742007c7f1001d 0x2c0e84007800e 0x3600681d08017) (w 0x7462c983990b15 0x2b2a2c5c59b0b1d 0x10ac56a44bf897e 0x1ece35e89928b1f)) (q (w 0x28ca3e4c6bb1665 0x2c453847d1874e 0x1f5e51785a68fab 0x1d5a3eec3f916f9) (w 0x1f7444747e78eea 0x19223f5c45508f6 0x29a413581c50baa 0x1fc60a58b668bab))) (q (q (w 0x20ce00580070371 0x191a438c35b0719 0x940914877885e 0x21fe033824690f7) (w 0xd4c1a78261048d 0x264e36e87369107 0x110a517c9750c6d 0x186457c4a3393fe)) (q (w 0x2b2e514852c94e3 0x22456ac1490321 0x1124032840e9667 0x9ac5344b5788a2) (w 0x1ada5b3c6430c92 0x227444f8b391582 0x1abc137862296fb 0x2e160ac834e9707)))) (q (q (q (w 0x64a5c3c3690da1 0xebc3a14b89805a 0x1640c04b8b876e 0xe425c6c1570322) (w 0xbf407d4b8f9326 0x63c0c0818501be 0x2e4e367878c9723 0x91a5cac54d1651)) (q (w 0x1cdc1c74b9780c6 0x3400387269733 0x8844e94b9b8016 0x227c2fd87da973b) (w 0x171431247db913a 0x28be2fd8a2e973f 0xfc42228ad50a55 0x2e8644985ed14ce))) (q (q (w 0x2e8e3298a590eb1 0x23604683b90881 0x149a5d2c4a3164d 0x12743f587e78fce) (w 0x11ec44783f90ac6 0xeb407f84dc8fd7 0x57c16e4ba7831e 0x2e825d4c351069a)) (q (w 0x1f6c5a885f90eea 0x1f8c4518a3f0d42 0x151c54e8b5d0a5e 0x19bc44c83ab0a92) (w 0x19c458e47db9142 0x1f6e45087db0fc7 0x6745d0c9930719 0x18ec346831b147e)))))))) (q (q (q (q (q (q (q (w 0x1fac3f9889d14ce 0x224c41a847b091a 0x191a3f5c66f1136 0x1fac5ae4a3f8bf2) (w 0x151c29786711122 0x1f6c3378a9d0a92 0x22641d584c90986 0x1f6e45087e31142)) (q (w 0x149c32985db0d35 0xdac35045db9406 0x114234dc7b71406 0x1ede03280030796) (w 0x1fae5b787e3881e 0x1a7c3f886510a51 0x1fc62fc85ec8ca3 0x15fa5d5c2650c4d))) (q (q (w 0x9c0da47db8fb6 0x2ebe1d78b26975b 0x1d2c3ce4bb1876e 0x2ed6367879e9767) (w 0x7425dbc60f14cd 0x2b043b44b939726 0xed42c484d70bc2 0x64a5dcc49d07f2)) (q (w 0x3fc0c94bbb8136 0x181c30289d2977b 0x2f0607f818e977f 0x25d43194bc38292) (w 0x228428587da92eb 0x1aaa3edc8990756 0x1f7a5c1c6651706 0x52c3284bc586ba)))) (q (q (q (w 0x1b5c31c46518a7a 0xdac39c8b208daf 0x1b5e36b838e8e73 0x19b2590c2ff0d61) (w 0x29643bb42ff85fe 0x63c0998180978f 0x61407080fa9793 0x5645e44bcb8312)) (q (w 0x2f362dd86429793 0x1ac25e7c3f9165d 0x17b217fc6ab05fe 0x22645cd4bd1884a) (w 0x14bc5aa86b09737 0x149c21b857296ab 0x1d9c3ba878309ae 0x12743f28b511302))) (q (q (w 0x15442a983aa97a7 0x6325eac6b10aa3 0x1ec25ebc1490112 0x130c58a4bd98da2) (w 0x14b25edc2ff162b 0x69c1c64bdd966e 0x215642a881497bf 0x2b7a304c7ad0c11)) (q (w 0x69c42a4adf8b76 0xf841ee864290ab 0x191c1f3864497c3 0x136c00a844297c7) (w 0x105421e4be5876e 0x543674be78832 0x2fa6220843d00a2 0x15125f5c2670c89))))) (q (q (q (q (w 0x10122a2c7470efa 0x1016220843d00a2 0x18cc31c841f16f1 0x107c20a85e08c67) (w 0x1d163a287ac8efb 0x91a5bcc6d10f3d 0x169a5f6c35306e6 0x11543214bcd979a)) (q (w 0x2fc617882dc97df 0x2fd61a98bf386a2 0x2fde1f283eb1335 0xd425fcc7370721) (w 0x16020aec24102ba 0xed426b4bfb825e 0x17b411c862697fb 0x13e42bf4bff8bee))) (q (q (w 0x171c5b34c0197f6 0xedc59345c7873e 0x51c06f80fc9807 0x1b443e74c05828a) (w 0x302618d838c980f 0x17b42fb842f1755 0x1bf4385822c9757 0x25ae4b58576845b)) (q (w 0x1016202874f141d 0x1aaa605c0890321 0x17341d54c0d8c32 0x141427d83aa981f) (w 0x14fc27385728a0b 0x145c28783aa9823 0x130c21489608a2f 0x304e308864292c3)))) (q (q (q (w 0xe3a60ac35d0719 0xdcc3584c1786ba 0xdc43574c198c2e 0x1c241154c1b8cce) (w 0x29643294c1d8d96 0x2f0426e4c1f8fca 0x524337889b076a 0x26043b5877b0a52)) (q (w 0x224c29a849d1142 0x2282610c8951146 0x3084611c8910ce2 0x185c1bc86b09843) (w 0x309e33788a0984b 0x2fa408486731111 0x13742b484eb0e9a 0x225c24e83b509ae))) (q (q (w 0x14c42998853111a 0x30ae33888909853 0x1d7445088951852 0x226c44989810ed6) (w 0x16ec4cd4c29984e 0x115423185ab113e 0x1d345938be90036 0x13ac27380d707e6)) (q (w 0x2f4c294852709ba 0x223444b849d076a 0x1dec3b5875d10a6 0x224c3f287d31302) (w 0x30be3338b9a985b 0x226c6148c2d1855 0x228444a8c21184e 0x30a612f82ba9843)))))) (q (q (q (q (q (w 0x30b61d083a50fb5 0x15fc0c7852f1469 0x1dac3bd84dd01fe 0x19bc44d83b51302) (w 0x22846108893093a 0x17d251ac8a11856 0x4bc4cd45f587e2 0x30ce24e8c2a9863)) (q (w 0x22744508c35979e 0x225445188930a6a 0xde45cd4c37946a 0x128c3674b9b86ee) (w 0x1d344458bdd0452 0x225c299853116aa 0x17e42f38853111a 0xed46154c398bc2))) (q (q (w 0x222c6198bdc9857 0x16242f085f916aa 0x2964567866f1136 0x26043f28b510ef6) (w 0x224c51a889d07f2 0x30d44508c37112a 0x224c51a889d1142 0x17e46158bcc9117)) (q (w 0x1f4c567812f0bc2 0x16243f28b5116fa 0x22644518c271136 0x224c51a889d07f2) (w 0x222e4458c2d1142 0x94410087450c19 0x179c1eb841b0c56 0x2b3c21e85a70bc2)))) (q (q (q (w 0x1f945a8875d0fa6 0x226c2c48c2b1302 0xfe4445868f184e 0x228444b8a35113a) (w 0x12645d247459126 0x20540d387c89117 0x22845e988910a12 0x28d629a874509ca)) (q (w 0x14bc29b8c251069 0x2e960a4818e96fb 0x28d64498a351129 0x2ff25e9c1a70ae9) (w 0x2f4c44a4bdd893a 0x142440a86dd0f02 0x26043b58bdd1122 0x224c2728c271136))) (q (q (w 0x30e25e9c8a10e8a 0x16241fc83b90762 0x117400b8c3897fb 0x2ff421e84430b5a) (w 0x162451a88a317a6 0x2b3c610889d07f2 0x1d743bd87d314b2 0x226c4c087e516a2)) (q (w 0x28d64498895184e 0x2f725e9c12f1825 0x19bc44d4bfd8fd2 0x28d4280889117fa) (w 0x2284449874509ca 0x28d615b864a8e8b 0x14dc3578b9b1069 0x9bc3574b9b8a5e))))) (q (q (q (q (w 0x308630d86ac9827 0x642328c3610ca1 0x18441d54c2b8142 0x11241ef8b6e9867) (w 0x30de1328242986b 0x100a61dc11b14c9 0x1122201ca0f0e9e 0x17b23a7c149174e)) (q (w 0xb943314ba7953a 0x64261ec6530cb2 0x2244c14b6d96da 0x2e0e5c183aa9307) (w 0x1d3e1f8874f0a51 0x14a42bb814916d9 0x2d4436e87750f02 0x149a5b6c745111e))) (q (q (w 0x2d443b387750e9e 0x12743a2888f0fca 0x30fe32d868c8e9f 0x1d3e338874f1121) (w 0x1d3c22a849d16d9 0x225444986711122 0xeac30a82fe8e9f 0x3106031844e96db)) (q (w 0x310e15282a90da1 0x2bc23a7c74f1141 0x102c2274af1884a 0x11ce2038472988b) (w 0x2a4a623c4270c85 0xe7c5ba4a9388e2 0x2fdc58a83aa96eb 0x8443244c498c1e)))) (q (q (q (w 0x313603481909897 0x109c2ea4c4f88a6 0x31466238b668bab 0x169a2eac5d515f1) (w 0x8a42f34c5387ae 0x228c29a889298ab 0x90a62bc8950e9e 0x2d542f685ef0816)) (q (w 0x11425aac60f16fa 0x316e1d68c598142 0x2b2426b84550fe6 0x26043c0876b0af2) (w 0x2a745aa889f0dba 0x315c3a2888f184e 0x308c24e88950e9e 0x28422747f39126))) (q (q (w 0xe9430c82fe98bb 0x30e41ff86ce85ff 0x741d980d90e9a 0x29fc26c84d70cb2) (w 0x2d443b5877b159e 0x309c44d85891302 0x223444b87f3113a 0x14c42998c5710a6)) (q (w 0x308c24e88950e9e 0x30bc5cd43b39126 0x3cc39347f396fa 0x1b3c0258141130e) (w 0x137408480ff0216 0x30f433985a51112 0x1ed43b58a7f0c66 0x227c36e898116a2))))))) (q (q (q (q (q (q (w 0x17643f98b55065a 0x1a3c3a2888f10a6 0x315c24e8537106a 0x225c3a587cd0e9a) (w 0x22542998531111a 0x30f22d2c89b0e9e 0x22742c48b5114fe 0x19bc44d8a9d0b4a)) (q (w 0x13b43a588150f9a 0x13942b488a109d6 0x14c4611849d0766 0x223444b88930a66) (w 0x315c347874f112a 0x16961d286228767 0x1362319c3bf08a1 0x5540c64727893a))) (q (q (w 0x13640508bbc8fe7 0x20d642a8891093a 0x20d2429c49d09ad 0x22541d9874f0ad6) (w 0x26043b58745111e 0x22541d98b731126 0x30b44f885808767 0x22643a2888f0766)) (q (w 0x20d608c818e8e9f 0x160c42acb011141 0x30b44f8874f0a9a 0x22643a2888f0766) (w 0x149c51484dc912f 0x214a44ec49d1137 0x14044504b558fd2 0x2d544484b738766)))) (q (q (q (w 0x15643e883ad16e6 0x27c42c1858109ca 0x1d1444783b3185a 0x1f4644b88931132) (w 0x160244bc72f0689 0x2dce2888b5593be 0x1d144478c2d13e2 0x2df61d987d11132)) (q (w 0x2cba5b6c9df16d9 0x12741f8874f0a5e 0x13fc1ef88910892 0x223c61689f116da) (w 0xecc3e888990e8a 0x2d543e8474f96fa 0x223c44c8c2d13e2 0x2d5a3e8c3b30e8a))) (q (q (w 0x1f441cf8b2f87be 0xecc61689f10e9e 0x224c44c8745111e 0xf7c5fb8b568e9f) (w 0x1d3c2c147d1873e 0x1d144478c2d13e2 0x22521d9c3b31132 0x1af445147458d86)) (q (w 0x2dcc2c1474f8766 0x224e3a28899111f 0x15fa451c67f0d55 0x1f9c3ee4b7393be) (w 0x1b0444f47e787f2 0x224c450489f8766 0x2152449c74f0766 0x1e9a42ac8990902))))) (q (q (q (q (w 0x21542bf4b7d8eba 0x227c449812f0a8e 0xecc3a288990e9e 0x1d1636d83448767) (w 0x1d3e1d5842f0c85 0x144458089df13b5 0x224e2378b0090ab 0x190a44cc6cd0f99)) (q (w 0x1864355889f8d0e 0x2e6e13586ac93b7 0x64a039c0730841 0x52c2944421822a) (w 0x1b2c384822e9847 0x107425b82e8984f 0x5cc0b8820304aa 0x5ce0aa89fa82e3))) (q (q (w 0x1eca12ac067036d 0xd8435042e99326 0x5ce0ab8172883b 0x1b2a25bc24106a5) (w 0xeaa4c9c2990536 0xe32616c54d0a92 0x6f2617c3570646 0xd4a61cc2990536)) (q (w 0x2e6262bc35105e2 0x27ea5ccc6dd06b6 0x317e459800d0016 0x317a630c4650fe9) (w 0xad41484c5f800e 0x319611e835098c7 0xa42633c6410525 0x16c46334c69855e)))) (q (q (q (w 0x2b1c0fc82948b63 0x31ae17886ae98cf 0x2c02636c02f0529 0x6425e9c50b17a6) (w 0x2c42284c6f82b2 0xed45198bdc98e3 0x12745658bdc9467 0x14b451484d69597)) (q (w 0x5840af89fa9453 0x17bc213840c98e7 0x22cc62f4c758bee 0x31de23e858098bf) (w 0x113c22884251605 0x31e60ad81829607 0x32c06782131675 0x13b455b88ba98f7))) (q (q (w 0x31e607a8c7898fb 0x62263fc5b703f1 0x2d0a640c18501c2 0xfb6069821907da) (w 0xa3a5a1c20f03f1 0x3ac1a64c8383d6 0x99c3234c8586a2 0x32262178af8990f)) (q (w 0x22244db809f18c1 0x60c1368084936f 0x74c14a4c618302 0x2f363c98bcc9917) (w 0x32363d187d30b51 0x194a647c4770891 0xbd416e47c18f82 0x324e2fc86369923)))))) (q (q (q (q (q (w 0x325607380250371 0x29260e282af1491 0x323264bc7190501 0x8944bd4c8d83a6) (w 0x2ce4496497b95d6 0x326e178837e9933 0x6e264ec9f70721 0x7141244c9f81ce)) (q (w 0x32865448c6703f2 0x296e5848a5b08a1 0x2fd2651c24f14e9 0x6d414a4ca58476) (w 0x1ac6334ca7836e 0xf06228844f0782 0x313a64ec3211939 0x46c4344c4f814e))) (q (q (w 0x11fc3ff4ca9823e 0x32ae14f829d1236 0x207a656c2d10615 0x89413f4caf834e) (w 0x1cae39583449963 0x32ce1ad819d071d 0x20024b3c1a312cd 0xa7c14e892908fe)) (q (w 0x17dc61b85ec996b 0x207408d8812986f 0x32e60ee877e996f 0x32ee0ef81d714e9) (w 0x195a65ec7290685 0x2a742f84cbf85a2 0x330e38486ca9983 0x124a662c5bb0b51)))) (q (q (q (w 0x1c6413f44938852 0x2e0614f8b80998f 0x33261cc859314e9 0x16742cf86431271) (w 0x1cdc38d830a9997 0xc2c13b8340999b 0x334614e8c16999f 0x334e08e81191361)) (q (w 0xd3a036c21b00d9 0x240914bed97da 0x88c53a4cd58006 0x7744924cd7843a) (w 0x2b4e1df8ad299b3 0x11dc5b383e108a1 0x336e23b83ca96cf 0x68c35a81071939))) (q (q (w 0x160c2a489f099bb 0x262c28a8cdf8afe 0x444089886899c3 0x3e44f8858299c7) (w 0x3396671898b0282 0x127c4f8854d0b01 0x33964c58ce50a1a 0xa0c673c0890325)) (q (w 0xdac1c7873712d2 0x338c6728841033a 0x337440f89dd123e 0x2a544fa898b0d6a) (w 0x338c0c94cdd8ac2 0x2a1c4344ce58142 0x2d2c54a819101ca 0x33743ff80a108fa))))) (q (q (q (q (w 0x33762b08a951316 0x34422882191675 0x2c8c0508ce50c92 0xa7414f8cab0ffe) (w 0x158454a8cdd052e 0x2cee070818e8433 0x1602655c0ad14a9 0x187c3584cdd95e2)) (q (w 0x339601581928c3f 0x894674c5890bc5 0x160c5ae8b0299d7 0x28423e8c7719db) (w 0x19bc48e4cef9316 0x158410c81dd1636 0x33c605681908433 0x2762679c86902c6))) (q (q (w 0x33d64c5885590aa 0x32ca10cc21913e5 0x74c14189690e6e 0x3ac5058319162e) (w 0x2b44f588350232 0x2a544f186b50112 0x47408c8b0a81d7 0x210414e80ea99ef)) (q (w 0x63c05689eb02aa 0x1ffc10c8cf70326 0x2a544fa89e319de 0xa743ff40eb8ac2) (w 0x2a5467b81930142 0x77c0eb8cd68433 0xd6c4f782cb0e1e 0x1ad410c819d14de)))) (q (q (q (w 0xc6c46d88671226 0x1ffc0a4808901d6 0x282c58b80d50142 0x278c4f581551082) (w 0x63c54a8193015a 0x19dc58d856119ee 0x258459789de8433 0x188c58a49eb9316)) (q (w 0x27ac2c0847b13e2 0x276467a8a73066a 0x2a544fa898b13ba 0x27ae342891c866b) (w 0x21024f7c98b0afe 0xa842fd8aeb0d36 0x11ec4f88b230a92 0x14bc4f5858308aa))) (q (q (w 0x246419a891f13de 0x33bc3ff898b0d6a 0x17ba19ac9f5152a 0x1c8410d8a4d1926) (w 0x64c07f830f15fe 0x2eac58d844503ba 0xa8448e8abb0cde 0x1ad422a847b1646)) (q (w 0x2a5467787ff1316 0x30ca34dc56113ea 0x160a4f7c6471496 0xc6c4c5869b13d6) (w 0x127c199469b8ac2 0x15fc2c0868508de 0x2a544f9898b0d36 0x33d4199468593ea))))))))) (q (q (q (q (q (q (q (q (w 0x86419a868513ba 0x158454a89f51316 0x224c2c040eb81d6 0x112a10cc98b0afe) (w 0x262c58085110812 0x2a54053800313ea 0xcd62c489188667 0x160a1f0c3e10795)) (q (w 0x313a199c98b0666 0x19bc19984750796 0xcce54a80031316 0x3ae0758561123a) (w 0x642204c3df0795 0x16dc14a444b82ae 0x313c03383cb0b6f 0x6440c98ce30226))) (q (q (w 0x3ac58e89e313c2 0x2a544c584750ac2 0x335451b83ca8d0b 0x64c0018c4f00ce) (w 0x86448e469b8322 0x296c11e8cf30a92 0x21a4015802d052a 0x64407286850d36)) (q (w 0x3ac4f08b1d0326 0x27d42b089f113c6 0x1a1654a898b08ea 0x11445a2802d10d1) (w 0x64c0c880e50d0a 0x3ac4f1856113c2 0x1c453a40eb952a 0x162432a406f80de)))) (q (q (q (w 0x1a162e6864280e3 0x1a6e2f784270bed 0x18e24f0c3b50881 0x336445749eb88ce) (w 0x29be1b5884293e7 0x17ba57fc159031d 0x1b044a94b178c26 0x2d3e35f8b4e9637)) (q (w 0xd7456ccad90e05 0x8ac366870c9867 0x3450b88ca9927 0x1c0db828e99af) (w 0x2c00381b50016 0x2c003886899b3 0x33e6055819299e7 0x2941484cfb8226))) (q (q (w 0x14dc4564cfd8476 0xa3c0308bac99ff 0xb741a54bad8522 0x14f435888bc9a03) (w 0x8ec0db4d038a5e 0x341e0b083509a0b 0x3362684cc851759 0x34241a84cd9801a)) (q (w 0x1ab4264866c9a13 0x29a2686c6b11a17 0x29a632286490856 0x343e088815f0329) (w 0x344605280ab0385 0x63a689c2db069d 0xbdc1a64d15822a 0x844106828e9a2f))))) (q (q (q (q (w 0x185c6858c189a33 0xdcc5d44c1986e6 0x2b86570866c9a17 0xd42524c61b1491) (w 0x345a68dc231158a 0x2b8433542ef85de 0x119423688f88cd7 0x14d429b885095c3)) (q (w 0x5840af886c9a2f 0x4840c94d1d918e 0x348609786489a3f 0x10f2691c60f0c89) (w 0x2b340c84d2587f2 0x34a60338a8c9a4f 0x15342c0842d0311 0x1e860af87a09a57))) (q (q (w 0x2ac04f80a5001d 0x34be05581949a5b 0x345c4208543123d 0x64403183509a2f) (w 0x6fc2ac4d3182c2 0x32541a74d338afe 0x39c6804c958322 0x162445a4d358696)) (q (w 0x32566988c949a6f 0x12561fd83f30929 0xd32698c42f0c45 0x8341494d3986e2) (w 0x34f621880849a77 0x17da69fc23d18e9 0xe842ac4d41847a 0x345c5274d43873e)))) (q (q (q (w 0x35166a18b12949f 0x34c63568d310d5d 0xe2a6a3c1f30525 0x14542bf4ccd999a) (w 0x120c24483aa9a93 0x9401582929a97 0x10a44ef85569a9b 0x19126a7c4c90aa2)) (q (w 0x118c2bb4d518422 0xa4c03182489aa7 0x355e021813e9aab 0x356626b89ff0879) (w 0x11041ed80130071 0x4e23280bf0af2 0xf6e3078b21155d 0x1ac2590c5cd0c95))) (q (q (w 0x19126a7c6ad1a9e 0x1d7421f4d5b8b8a 0x35762b183f91302 0x1ab26afc0890521) (w 0x15f26b0c66706e2 0x183c3564d63825e 0x359e31d86aa9acb 0x1aaa5d0c1a71741)) (q (w 0xfe42954d698cce 0x35b624583aa9ad7 0x169a6b7c7910b4d 0x17ec4ba47c18f82) (w 0xfac2eb49758d72 0x35ce11285e29ae3 0x1ac24e0c9c10505 0x172c1d54d758a5e)))))) (q (q (q (q (q (w 0x11f4051844e8b97 0x272636189c89aef 0x35e62a883790d65 0x69c3618321171d) (w 0x16244b786b69af7 0x2c404f849092df 0x175e1f385d69afb 0x35fe41684ed1255)) (q (w 0x36061d083a50921 0x253a6c1cd7f1219 0x13b44754d8587f2 0x13b44144d879036) (w 0x18c1474d89924e 0x36361f480469b17 0x363e1d583e90b05 0xa4a1e0c0a90781))) (q (q (w 0x127c4df4d8b9b16 0x83c1494d91873e 0xe7c5b3420f842a 0xe7c207896296cf) (w 0x36562e78a689b27 0xb6c0ca828b06a5 0xed451c4d978232 0x22a26ccc4d909b6)) (q (w 0x17ca6cdc8b908c6 0x51a6cec2810436 0x6844dd4d9f81ee 0x44c4fd49bb86b6) (w 0x166c55d4da18222 0x2af62cd8abc9577 0x3aa2c6c59b0b19 0x9ac2c740eb899e)))) (q (q (q (w 0x12a607684a88b1f 0x31fa669c12119a5 0x4546d04c7f805e 0x27a64f4898a9b43) (w 0x2baa60bc6bd182d 0xdbc63c4aeb8d72 0x20ce006883298f3 0x2b926d1c4770d09)) (q (w 0x15843934ae58d72 0x36960898bba8e4f 0x31a2524c1cd1491 0x158c3ee4235846a) (w 0x30462ae8c108fbb 0x1f425eec56317b9 0x6cc66447d187ca 0x332635f8d5298d3))) (q (q (w 0x2f7a60cc1cb1831 0xe542014bdf8d86 0x2ff62b18bfc8807 0x2c0a1e0c0030781) (w 0x6bc6494b038986 0x354e0e68d789927 0x1eea6bcc1c51b29 0x15945f247bb8ac6)) (q (w 0x1ce635c873897cb 0x2b2a5dfc597177d 0x15845144acb8ac6 0x226e2b0889a9453) (w 0x356265dc1ad1975 0x1b0c5b14d598aca 0x4e2af801296c7 0x214a608c6bb1821))))) (q (q (q (q (w 0x157c66448538ac2 0x332635e8cd08abf 0x3292581c9611605 0x1b045c04ca58012) (w 0x2f3e2b18bce9703 0x1f9a519c5651465 0x2c452d47e78aca 0x2f1635e8bc499a3)) (q (w 0x2272619c6bd1865 0x15945dc489d8ac2 0x25ee35c897a9773 0x11026cac2650c45) (w 0x15741da8465011e 0x36a666a81629b4f 0x29726d5c5890b51 0x16cc5a14a5d8006))) (q (q (w 0x119440645b3805e 0x119441e4dad91fa 0x9941244daf8fde 0x36ce2f4806b1b63) (w 0x36c61478d8b1b61 0x16aa6dacb010b05 0x108c2064db7876a 0x2bcc66d8b089b73)) (q (w 0x16742cf864499b7 0x23f41da89489b77 0x71c33b81f69b7b 0x36fe0aa883483ef) (w 0x33446e0cd930795 0x371603586c69b87 0x6da6e3c0671759 0x2942254dc98232)))) (q (q (q (w 0x372e04f81928897 0x90a6e6c0650521 0x373e2f785ed00d6 0x2b4a6e8cb790b81) (w 0x4746534ad3815a 0x119c4774dd38232 0xb7c18c4dd59002 0x17bc34d862685bf)) (q (w 0x375e0068ca68c4f 0x1c005800d0f31 0x102c3634dd9927a 0x4640ca4ddb8006) (w 0x244439389009bbb 0x37861fc85e69bbf 0xd3a219c433010d 0x186c3584de381ca))) (q (q (w 0x379e24e86529bcb 0x37a630d866b1841 0x20ca6f5c54d15f9 0x14f448e42d785ae) (w 0x93c60e4ded909e 0x37c60d780571bdf 0x1a32399c6ff0e65 0x25cc2294df38b76)) (q (w 0x8f46844973815e 0x2b945408aea9beb 0x37de5268aea9503 0x1d3204ec09d0529) (w 0x12a43574df99886 0xbbc5d444bf897e 0x34342d2866c9bf7 0x2a944bb45a59a62))))))) (q (q (q (q (q (q (w 0x16941358d0c9bfb 0x189c13585ee8b4b 0x38061b8834e9bff 0x1b5a701c5831315) (w 0x1ad40ce836b0556 0x3816338882c8daf 0x47c65b4e07963e 0x4744094cb7899e)) (q (w 0x344094e098232 0x209400388250016 0x2c003879a9c17 0x3212706c935001a) (w 0x1c0db4e0f8462 0x1c4304e11801a 0x384e479800d0016 0x385647a81dd1151))) (q (q (w 0x245a70bc5170d19 0xfe44884e198b12 0x2b441854e1b91de 0xb442c481dd1ae6) (w 0x105c2588bb295a3 0x19541e982050b86 0x16a42d685e70cb2 0x16241128ad104fe)) (q (w 0x1c84560879313da 0xb44185871d14fe 0x86c147471d83ba 0x89445b472183a6) (w 0x14dc4344ad1914a 0x21b25d9c78910da 0x3876005800d000e 0x1c3c4819f001d)))) (q (q (q (w 0x1fb270fc00b001a 0xa42710c19f0336 0x388e00180270492 0x3872712c00b001d) (w 0x1c3bf4e1d9246 0x24c6498800b001a 0x32b2713c1dd1959 0x8940ee827f0e26)) (q (w 0x22bc4638927124a 0x331e66387028e27 0x38a645d81dd128d 0x1ada715c47f0c91) (w 0x13c6514e2d8d72 0xe3a651c28304fe 0xb3c1884e2f853e 0x28b2719c0d71c63))) (q (q (w 0x32fa71ac9c90cce 0x3140234cbf893a 0xfe44a140c587d2 0x38de220843f076a) (w 0x263445b81dd1285 0x1af41744e398506 0x38ee10882bc85d3 0x127a71ec6c112a1)) (q (w 0x140c482883f0a9a 0x32c10982bc9c7f 0xcb47094e41819e 0x27c6314e438656) (w 0x27c4056863298c7 0x225e44b852a9c8b 0x2e1a723c53f0e95 0x55c4d84b8786ca))))) (q (q (q (q (w 0x642725ccfb1c93 0x32540c74e4d9c92 0x8ba727c159192b 0x14fc3a64e51809e) (w 0x3944141453f8a82 0x15047234e5184fe 0xa0400b81e49c8f 0x27c63741e584fe)) (q (w 0x395616c834e9ca7 0x30aa0f1c01b03c5 0x55450a4e5782b2 0x1b2c38381e49cb3) (w 0x396e04f819083cb 0x178a305c41f0c15 0x2a41484e5d9582 0x398618d8cac9cbf))) (q (q (w 0x26c2731c1570261 0x1bf43044e658156 0x17ec72e8e2c8c13 0x1d163a287029ccf) (w 0x39a615982af1419 0x352a735c47d0b05 0x160c736c57f0a92 0x39c65ca849f1cdf)) (q (w 0x3fc739c1491441 0x1c6c3948a8b0686 0x5244d64e7585a2 0x39de15589ea935b) (w 0x67440e8e59107d 0x2943fe89b10346 0x26c273cc09f0156 0x2a340158e7b80ce)))) (q (q (q (w 0x1fca693c0e51a4e 0x39d454a4e7d8222 0x1af41c687370dba 0x2c2a73ac8ab06ba) (w 0x269c4c381930222 0x10d405889ad1bb6 0x17dc6e68c74935b 0x30cc5e2821b052e)) (q (w 0xd7435e89ad152a 0x86c14b8290935b 0x26b26e6cc33178a 0xccc65049ad953a) (w 0xcce0588dcd130e 0x110c36583b90d89 0x5340a782210112 0x269c6198dcd0eb6))) (q (q (w 0x23ac54a83f90d6e 0x240c46c88ff0666 0x230c1ae86bd10c6 0xb444d68909120e) (w 0xc8440e831d063e 0x243445588c31cea 0xb0467d8a988667 0x349c550821b1362)) (q (w 0x3fc546814901ca 0x22ac73c81930322 0xb0654e83331186 0x3fc0a48a251515) (w 0x168c54143338322 0x39ea160c2c1135b 0x289607282911a9a 0x2a6635085dd0a55)))))) (q (q (q (q (q (w 0x67440e8e4b107d 0x64c0c880e50346 0x2c644d34ca19cf2 0x373629e88fe9a4f) (w 0x392e47589e31a4d 0x283273ac46f093d 0x348a73cc37706f2 0x9c5a14e7b8b92)) (q (w 0x3a0629b8c229cff 0x1b2a741c4b10cc5 0xb4446147078e0e 0x17346904e859156) (w 0x64408889b29a43 0x1b1400889b3831e 0xc7c18e824d0d96 0x53c0a6838d0682))) (q (q (w 0x269c39f86db0292 0x23fc4f487030fbe 0x230c431890311b2 0x3a14160890f1156) (w 0x2a2c5e183429d0f 0x1cdc394871b1d0a 0x3a1c40e8321071a 0x15fa742c8c31156)) (q (w 0x242c743cbfb0a16 0x1b0c3608901121a 0x5244d34e89920a 0x23fc07b89e90306) (w 0x1cdc56a8cbc9d17 0x3a2c40e83210716 0xac473c8a0d05a2 0x27c7448297055a)))) (q (q (q (w 0x393265ecca10ffa 0x2b62726ce7d19f6 0x23fc4f482910436 0xc841998dca93d3) (w 0x32f416889e9103a 0x3a1465087fd013e 0xb0448788ab1186 0x5544d843339d12)) (q (w 0x33ec72689b3014a 0x5540ab8e6493d3 0x2a2c07f818f0326 0xa5c1c887370e36) (w 0x32f640e83211d12 0x28960c98a250321 0x63c0c981551cc9 0x86c0a78b5e9c9b))) (q (q (w 0x1b2c362828f11fe 0x41465681d303fa 0x2d846bd87250202 0x23644c589010e06) (w 0xb4419088631206 0x55406f81828203 0x2ac05289b11c9a 0x22ac4f48cbd144a)) (q (w 0x416461833306aa 0x352c06384c70311 0x69c480857f0b02 0x1ff448289e9103a) (w 0x1ff404f8a251942 0xccc1aa81051942 0xcce2368636820b 0x1cdc3948b19144d))))) (q (q (q (q (w 0xd6c455838f144b 0xa5c4618105107e 0x24046a4890c997b 0x352a65eccbd0d86) (w 0x35262bf85810a1a 0x6843fe8e4d9202 0x20fc4828cbd1942 0x28941c44cbd820a)) (q (w 0x20740cc88ab0642 0x41441f835b197a 0x349a512c2971186 0x71c0fc4cbd85a2) (w 0x9bc6d88e2306f6 0x262c4f189e49a4f 0x33ec4d98149134e 0x2ac44d349b3920a))) (q (q (w 0x26cc40e8b190642 0xb0448788ab05a2 0x230c082883f06b6 0x32b439083409367) (w 0x1a9433e86448e43 0x1aac5578d2693c7 0x358a4f1c66f13c6 0x278c35786650cfe)) (q (w 0x1b04480890d1216 0xb0448789050d86 0x20724f1ca25020a 0x6640d087fd1c9a) (w 0x24144f189b31942 0x269a082c105107e 0x267c6d449b385a2 0x372c244819101ca)))) (q (q (q (w 0xb04487890513be 0x2e3a4f1c09f020a 0x24040d3898b052e 0x27964f4881d0a9e) (w 0x402512c3211741 0x262c512835706b2 0x27944f4881d1202 0x153c4f4881d0642)) (q (w 0xb0448788ab1186 0x2c642954101820a 0x113c1f888c311fe 0x1ff423288eb0162) (w 0x262c4dd8455056a 0x1cdc3b981050a5e 0xd6c48081a1071e 0xa5c4618101107e))) (q (q (w 0x3945a281628ee7 0x23ac04f81930322 0x242c23684630ffa 0x24044dd84550ee6) (w 0x20fc082852f1316 0x1dce14b88c30202 0x26ee39b8729144d 0x278c58c87fd1966)) (q (w 0xd6c45582970ee6 0x1dce4618101107e 0x20fc4c5835b1979 0x279646181011156) (w 0x242c15589bb071d 0x6741ad89051a42 0x278c58c87fd107e 0x24344f289df0a8e)))))))) (q (q (q (q (q (q (q (w 0x230c48281010ee6 0x414160890f1156 0x277c28889be8203 0x2404486890b0ee7) (w 0x241408086c30d82 0x40608282c1121e 0x4164b18493089d 0x2f12160c53712d5)) (q (w 0x5547244493853e 0x20743fe8c2b1b4a 0x6840d381a9107e 0x11446d283ca92c7) (w 0x11fc050881d0b9a 0xa5c3fe83211c56 0xd745e28cc9071a 0x26ee35e87030e7e))) (q (q (w 0x2f144dd829f1215 0x11742e1496392c6 0x742d584411377 0xc447198279021e) (w 0x1e7c1688a271866 0xc844c986d10dde 0xe3414d8299063a 0xd744318903178a)) (q (w 0x1cfc4c0875d03ba 0x1f4c38186db0e4a 0x269a087c6bd0fca 0x1b1447f82cf029a) (w 0x88c10e80930d96 0x9fc141831f063a 0x218c48188d905d2 0x1c0c38c81dd06ba)))) (q (q (q (w 0xe1c71349e38d7a 0x1af4381872513c6 0x2f1414f810e93c7 0x241c4b188eb13c6) (w 0x16b41e985c2821f 0x38cc4d349638b52 0xb3e3818725059e 0x88c10e809314e9)) (q (w 0x9fc141831f063a 0xb3c381871905d2 0x278e35e835d03ba 0x243c08785a31509) (w 0xba4182827e821f 0x30cc35e87030e32 0x2404087890c85d3 0x224445588c31316))) (q (q (w 0xb44666410f8202 0x27960ee835d0d7a 0x12345ae89ef0b05 0xa7c14e890b0ffa) (w 0xeaa4f7c905052e 0x28963238a4b085e 0x39ac366808b0ff9 0x8744758283037a)) (q (w 0xba44f187190446 0x240c46c8703059e 0x7741ae86bd10c6 0xba6369827e8117) (w 0x1b5a369c9a11529 0x1ff441f84c91be6 0x24147358ce113e2 0x242c54a84550a2a))))) (q (q (q (q (w 0x160c2bf808b0da6 0xc74190881d0a2a 0x243c4f2831b063e 0x22e4558a8313de) (w 0x192a174c35d05d1 0x1454217843107da 0x12342c185811602 0xa7c14e890b0ffa)) (q (w 0x2a0a1f6c905052e 0xfb417486d383ba 0x24340458909044a 0x40444888ab021e) (w 0x2b62045c8c3121e 0x27c46da410f844a 0x864174c5490a9a 0x160c2a68b008433))) (q (q (w 0x53447f46d78b02 0x16ec691890a93c7 0xa0c2d58297053e 0x6f43668015003a) (w 0xc444848223043a 0xc74168810f0682 0x1c943e98e27063e 0x1f9416789c50e32)) (q (w 0x240c46c8b510e06 0x2404361898b10c6 0x224446188ab03ba 0xe2a167c08b0202) (w 0x1cdc1c549e584ee 0x292e3328a9293df 0x29d632a8e830cb1 0x1b443a087cf03a2)))) (q (q (q (w 0xc7c18e8a858d96 0x2ac44f2830a9563 0x1cfc3928341043a 0x2d4438189c514fe) (w 0x218c48182d1021e 0x40444888ab1186 0x1b0c4c5808b0d1e 0x270a167c2cf1202)) (q (w 0x198c47f84b50972 0x5436680db0cae 0xa0c3e78223067a 0xe040de86d104fe) (w 0x32b4188831f0706 0x29fc38c872505a2 0x23640ee8b510e06 0x262c34788631206))) (q (q (w 0xd5c1ac89010d86 0xe046588ab09387 0x279616883590616 0x1b32558c14f11fd) (w 0x8945af8ab113c6 0x1d043e78a7503a2 0x7540de86cb0da2 0x1c6439289e503b6)) (q (w 0xb445a8870314fe 0x218c48188d91386 0x2404361898b0d1e 0x230c167835706b2) (w 0x22c08088911156 0x270e10e827e859f 0x16024f1c60f0c8d 0x2afc2bf49e5891a)))))) (q (q (q (q (q (w 0x28962618a249563 0x68c447848d0ff9 0x148c2524abf920a 0x74432a86590cc2) (w 0x1b3c542878b0ec2 0x894111821d0d9a 0x2a2c513834101ae 0x1c6c39487bf0dba)) (q (w 0x1cdc0ee81db03aa 0x148e168838b199a 0x3204359866701f5 0x142c695842d0856) (w 0x1b5c2bf8b010a2a 0xd541ad883f0a9e 0x36445b94661920a 0x1b4c65647298a2a))) (q (q (w 0x2afc1c487370e36 0x1b044858729103a 0x241448188d90a46 0x22441f6868f10c6) (w 0x392a1f6c6611156 0x15fc485854f0d82 0x207428a89dd0e52 0xb4433083ed0642)) (q (w 0x40445588c3120a 0x22e48682cf0116 0x13d2080c5cf1419 0x17ca167c7010ee2) (w 0x303a1f6c25f04d6 0x13d632386490c3a 0x13d4291c4851ad9 0x1876112834089eb)))) (q (q (q (w 0x198615c82b71419 0x1b4e04586731219 0x1c0617d82f70d59 0x2a9a394c5890cb1) (w 0x14dc47f4771953a 0x14bc1aa86b28f7f 0x2afe2458ada9187 0x183256ccbd90c19)) (q (w 0x339c4c64adb882e 0x2afe55f8bd49633 0x179a58cc7191631 0x2e3e2c48b51159e) (w 0x2e86368879f12c5 0x1f8a2e8c5d10755 0x2c047364bd58fa2 0x15fa5eccb950dae))) (q (q (w 0x16042418c0f9602 0x32ce24489de9963 0x1b5a65ec1a31039 0x2632666c549025e) (w 0x1cea395c2250e56 0x12244cf473b9bee 0x349e0ce883e99c3 0x22b26b6c08f0501)) (q (w 0x1542014da98f92 0x15dc23288fa8807 0xd4c130837e9b63 0x28fc4a84df3869e) (w 0x2dee5bd8928947f 0x37de1c9839709b9 0x74c13d82930765 0x351a13dc2970112))))) (q (q (q (q (w 0xa9c1c84d47815e 0x1ccc1b642a7863e 0x1cce1b5883c86db 0x272713c3b51535) (w 0x99c6ad409d847a 0x11744fc4e3384de 0xa52724c3af09d6 0x36c44054e4b815e)) (q (w 0x213c2a189549b63 0x118c4044e4d9b62 0x295a570cae10ff6 0x24a2732c6dd0e6e) (w 0x11944764e798d72 0x1fd419087ec9d07 0x173c15c86489d0b 0xab41484e8988fe))) (q (q (w 0x2a3c45d42ad8462 0x3a3614f87de9d17 0x27f2708c00b1c21 0xed44b749fd83ba) (w 0x118c4b64e8f83ba 0xa74047870e9d23 0x3a561b98de49d27 0xe3c74bc29d1015)) (q (w 0x2dc614f8b709d33 0x3a6e40685350ffd 0x3a76426836b12a5 0x240274fc6c50f55) (w 0x27044f04ea18d86 0xde46f24ea383ba 0x23b40a5883c9bcb 0x1dd4209852a9d4b)))) (q (q (q (w 0x3a9e2998b5112d6 0x3a7203fc07f0309 0x3802754c38d12fa 0x24e2755c00b05ae) (w 0x347124ead9b76 0xde403f4e25800e 0x3abe023814680ff 0x3de07b83770305)) (q (w 0x2532758c53313a5 0x104c2014a919522 0x1c5638a82848807 0x3a32175c2eb0d39) (w 0x118c5174e8d8d82 0x3ad60d089649d67 0x54600086f502a1 0x3ade295888b0a51))) (q (q (w 0x3ae60d081a90fdd 0x70a75dcda7128d 0x7746db4ebd8226 0x3afe24e8b309b6f) (w 0x3b0626184cb027d 0x62a761c3b50b59 0x3b1e0898ec58136 0x3b2647b85fb11f1)) (q (w 0x1e22765c9610301 0x3b360058007001a 0x2e625a6c1571699 0x11744b64b998342) (w 0x68441e4ecf89d6 0xb4424e86589da3 0x2e6276ac5871da7 0x236c4e94b998d86))))))) (q (q (q (q (q (q (w 0xd024e9c91310ce 0x9bc5344ed7860a 0xb446674ed98c8a 0x5340a786cc999f) (w 0x3b7624b87429db7 0x384276fc61916fd 0x36aa770c21504be 0x8944a64ee383ba)) (q (w 0x1aec4a94ee591a6 0x8944a54ee78d7e 0x167c6e74ee991a2 0x3bb60d3882a9dd7) (w 0x2512679c00d19e5 0x24546794eef876a 0x38964018e2499e7 0x388440781a50fdd))) (q (q (w 0x36c429a89549c43 0x20bc276890e9b63 0x3bce27688269de3 0x213277acec911f9) (w 0x243277bc82b0336 0x1a8275dc80b1d76 0x373a764c8fd1d92 0x2a946ed4dcf8c1e)) (q (w 0x36c66d8891c9df3 0x1d3228ec3a50a39 0x3bee234846b09e2 0x34c277ec2410bed) (w 0x11b45754b9b9736 0x3c062fd8b589dff 0x2542766c8471d99 0x242a199c80b0666)))) (q (q (q (w 0x2812781c82b09da 0x25c6264f0582ae 0x3c1e08e8bba989b 0x23ea784c157031d) (w 0x652785c80b011e 0x109457d4f0d814e 0x9c6138843295f7 0x32da062c0210189)) (q (w 0x4547044433822e 0x27862b289e0996f 0x39da692c5631a49 0x156c7404e098d82) (w 0x378e0738de28ab7 0x37424bec6c112f9 0x72c6f44dd18b2a 0x30760d78c1c9bd3))) (q (q (w 0x365a6f7c1af1bdd 0x165c3044d9782be 0x34861d08d208c13 0x2b62305c5970c15) (w 0x158471b4ad98b2e 0xde0d880368ac3 0x3a3a27ac1cd09e9 0xe8472245658aca)) (q (w 0x15762ae8e4c9c6f 0x35aa6c8c3a31b21 0x1b045b84d6b8ac6 0x28be35c8a2e96e3) (w 0x13d2512cdbb1449 0x158c75b44f5856e 0x391675d88fa8ac7 0x3722726c465087d))))) (q (q (q (q (w 0x14dc3f74dc9823a 0x9947084e778ffe 0x3a3e0e983189d03 0x249a75bc14b1095) (w 0x29fc2ed4ebb8bf6 0x16ec32545db8eea 0x3c3e731886c8c97 0x3c462c18b5d0a35)) (q (w 0x2142789c11d153d 0x14f441c4f158296 0x7dc18c4f17918a 0x14345fd41f785e2) (w 0x2cbc78842f18afe 0x119c4f04b2f8b06 0x251c78588fb1e33 0x29cc5974f1b9016))) (q (q (w 0x37de6fb88d8965f 0x245a78ec26f0c4d 0x6e278fc8490296 0x2a46ed4f2185b6) (w 0x160c6c681469e47 0x3c96144844e9b1b 0x35541474f279982 0x3ca629b891c9aab)) (q (w 0x25544a685fb0665 0x6dc313433392a2 0x3cb623189e09e57 0x3cbe05281610321) (w 0xb6c08c8d970631 0x3cc60d48d2c9b2f 0x3aaa799c1a71031 0x65279ac35106e6)))) (q (q (q (w 0x8dc7554f378142 0xdd47274eab9e6a 0xd3c16d81b69e6b 0x5643c44f3986a2) (w 0x3cf60b08f3b82be 0x3cfe0b0815f0f09 0x1b2604c3551811 0x2ce42f1809907e2)) (q (w 0x17ec759858911f6 0x574199894d00ee 0x1ed45678355109e 0x1b745a88e8d1d6a) (w 0x254414f894712aa 0x29d42ff8c0680db 0x9044a685890bc6 0xd4417382c50436))) (q (q (w 0x29fc1aa897d069e 0x2d447468737159e 0x7ec49d88810dba 0x24f4036868f1d56) (w 0x1b64a888a1128e 0x1b474683551e71 0x3ac2036c9511142 0x25ac25985bf0b7a)) (q (w 0x1e042368ac90c72 0x202a04cc6dd0f6a 0x220448e80990262 0xd5c1ac893b11ce) (w 0x254414f88d31d1a 0x1b603689471142 0x1b603688350f31 0xb8c6fc40999426)))))) (q (q (q (q (q (w 0x3a9c4d3846b095a 0xb042ad838d1656 0xd6c29b8b990296 0x26043bd86dd0e6e) (w 0xbae175838c85c7 0x2882199c0a51321 0x2643cc806d0232 0x2c9c00a84dc80db)) (q (w 0x256c2af84e70a3e 0x3a4476783b513c2 0x247403688fb08c6 0x1e6406a893b1102) (w 0x1b743c0890d0132 0x251c4c0876b0eba 0x584036c67912a2 0xb8c0ab884e8133))) (q (q (w 0x24ec4738881123a 0x2544036809911a6 0x2640af87988133 0x554427455b80da) (w 0x24ec473888105c6 0x1e644a8891d11a6 0x1b62ad806d0132 0x2660af81610f31)) (q (w 0x36fc2adce630f31 0x6a4427880b1323 0x1962036c06d0342 0x3102603c1b10366) (w 0x29ac0fb4c4180d6 0x1ca624e872883ef 0x37a2535ca710755 0x29c66e78aa704c2)))) (q (q (q (w 0xe7c1d3842715f1 0x29aa6fccb570892 0x373a758c3a508e2 0x2fb2759caa704c2) (w 0xbd46354eb58372 0xf7c1f1814285eb 0x3b3e3e489ce98d7 0x1b1a741ce830ffd)) (q (w 0x1032034c06900c2 0x69c3f64f41888a 0x68479d4f438352 0x16246f04f3b82c2) (w 0x4546c187269e8b 0x3914053819501fe 0x1d6c33c8567121a 0x24743f286b70ece))) (q (q (w 0x1e6409888a10f32 0x360c3f487269143 0x286c48680ff022a 0x159c3cc88a10666) (w 0xc6c74747e9923a 0x1fa641a87e89143 0x2a7a50dc4a11db9 0x33de54a800319ee)) (q (w 0x39160f780af1511 0x3baa67bc67919ed 0x329a747c59b039a 0x1a40c84edd8162) (w 0x3d1e0538cf71dd7 0x26c441a815f0da5 0x19e47a380eb19ee 0x33dc33c8a9499ef))))) (q (q (q (q (w 0x13e427f8a6a99ef 0x17542ce8c5094d7 0x11ec2808a6a8bab 0x3d1e11e82ba94d7) (w 0x3d262ce859f0c85 0x31127a5c31506a5 0x19dc67b4c45814e 0x13fc49e83aa99ef)) (q (w 0x6743f64f4d8a02 0x2eee08f8bba9e9f 0x1fba254c4a9031d 0x31ea7a8c1990346) (w 0x2c1e4c58b070142 0x160c5ae84df1461 0x137e49e80ef1316 0x20aa518cf4f101d))) (q (q (w 0x138a63dc8090346 0x3caa7a7c3c3023e 0xc2074f2b8382 0x2d9405389b09ea7) (w 0x160450b8af1089e 0x380c077898b1e22 0x3ac67b808b13ea 0x13fc2c144df89be)) (q (w 0x262c26f8a951c07 0x137c701898a9eab 0xa740d1870e9c07 0x39c1aa83530436) (w 0x57c3fe818f192a 0x2c2c6778b1d0112 0xf7c6228c7108a2 0x2c7c2c18e37165e)))) (q (q (q (w 0x1ad44cf8e030116 0x137c1d18cf71316 0x2a0226fcf5501d6 0x6ec795470f8556) (w 0x2b961b58ae49503 0x3d1a585c1a3001d 0x17bc321821504be 0x71463f4b1f8c8e)) (q (w 0x243a622ca890492 0x20fc484890b15ca 0x32563378b7695cb 0x1ce2677c98b13ea) (w 0x2dbc5cf8b230542 0x33d44e6890911fe 0x1ff40cb8af3163a 0x2bc45808431160e))) (q (q (w 0x20fc28a8e070a22 0x16044fa8a9505d2 0x262c2c1850101d6 0x33bc54a49cd89be) (w 0x160c288850116ba 0x137e4e6898b09be 0x26d40a082170189 0x262c2bd8117134a)) (q (w 0x19c4077421789be 0x1cec4b340ef952a 0x1cee26f84550556 0x259e4c585030afd) (w 0x262c077847b12a1 0x1cec4a649cd89be 0x3a2c4e6880b12aa 0x262c077847d19ee)))))))))) (q (q (q (q (q (q (w 0x3d3239dc12509be 0x262c23789cd89f2 0x85c7034b0789be 0x24f44f884cb0e76) (w 0x262c0778b070afe 0x24f44ec473b89be 0x1c8c57e4b079316 0x137c2378b070af6)) (q (w 0x1cee077873b1316 0x2432583cafd13b1 0x19c439dc73b01d6 0x2e7e11d8c66963b) (w 0x1ce210cc2191315 0x242447f82ab033a 0x11f43fe847b1646 0x86441f84df1316))) (q (q (w 0x3ac077873b13ea 0x277c5c14739963a 0x2c744fa8739121e 0x11bc23d84750e76) (w 0x137c4c580eb01de 0x1c3e1b5870e8e73 0x1a3239dc9390755 0x7242d0859d065e)) (q (w 0x58409849f5839e 0x2a845528190963b 0x33d6056819499df 0x46c5404e03823e) (w 0x3d3c222840b0326 0x15fc4f884bd1756 0x137c4c5847b0e72 0x262c26f846f15fa)))) (q (q (q (w 0x46c08f88729c0f 0x189c2f68a1d0816 0x381c0e683a90b3e 0x11ec23787390b1a) (w 0x137c4c580ef08ea 0x33dc075808b1c0f 0x8f46ff8aaa9c6f 0x3ac703890c9e57)) (q (w 0xa840ee8c9c9e8f 0x64c79580ff0fb6 0x2ffc41f8445032e 0x3d1c55d82191506) (w 0x20744558b230ffa 0x1ad40758e07120a 0x11d423e846f19ee 0x137c4c5847b1c6e))) (q (q (w 0x85a10cc73901de 0x137c0978c010996 0x10345d542179316 0x1842c68967037e) (w 0x140c39c8193031e 0x2c3410b81171316 0x17b210bc219152a 0x290a35ac59b0b3e)) (q (w 0x63c09f814505f2 0x51417c80fc8fb7 0x281c5404967827e 0x261c703808b142e) (w 0x11ec39c821919ee 0x3ac26f898b042e 0x8661cc8b92842f 0x64408d834902c5))))) (q (q (q (q (w 0x17bc222840b143a 0x7342cf86ad0bda 0x153c4ec859b0b42 0x85c4c584df0af6) (w 0x2c1a39cc73901de 0x1ce439184df08de 0x1ce64c580ef042e 0x137c23a890516e5)) (q (w 0x1ce410b898b01de 0x224c486421781d6 0x3ac39c8905042e 0x3ae26f898b01de) (w 0x20e2077cf511461 0x1b7210bc8190332 0x35ac48f44df81d6 0x247a36ec94f11fa))) (q (q (w 0x1ae44a847399e2a 0x23bc0d487fa9317 0x28c60d487fe943b 0x2102540c1a9100d) (w 0x20a254ac81f0332 0x26fc6164b07834e 0xe7c1d08554961b 0x2a0654089269647)) (q (w 0x3d0c41081a31001 0x33de0d3886c9727 0x1c5607581dd0e29 0x322243bc42910ed) (w 0xfb443b4c898852 0x3aec4944877884a 0x23b4231891a9c0f 0x3aee1fc8b389c6f)))) (q (q (q (w 0x249a78ac4890b05 0xd6c44b4b07960e 0x210c70d82250296 0x2f8a795c0eb124e) (w 0x6743ff4f438c1e 0x3d360d088409e8f 0x277a7a7c29f0715 0x3a2c1c84f5589fe)) (q (w 0x3d6635e89549eaf 0x6744098b1d0fd9 0x4c47a84f5b8332 0x3d6c407878902c2) (w 0x64c04d80ee9eb7 0x3d6e3d08f5b023e 0x247a399c73311f9 0x7743fa4f5d8d7a))) (q (q (w 0x5644d14f5f900a 0x3d8e28185829ec3 0x2c6a703ce071259 0xd546844b1b8d7a) (w 0x22e27b2c38d052e 0x24b27b3c94503ba 0x1d0a73ccee71cf2 0x3d941c843f787ee)) (q (w 0x3b4676888ee9dcf 0x190a596c0eb1659 0x3ac26b4f658b9e 0x15e6075857889af) (w 0x14aa2bac0eb0ae9 0x3ac294452b81d6 0x149e07585268a53 0x15ca2bbc0eb0aed)))))) (q (q (q (q (q (w 0x3ac26d457381d6 0x137607584dc89b7 0x14b226cc0eb09b1 0x3ac21f452d81d6) (w 0x11060758440887f 0x110a21ec0eb0879 0x3ac4b2444381d6 0x2cae0758b2a92cb)) (q (w 0x2b22592c0eb1649 0x3ac5b04ac981d6 0x1c0e075870296c3 0x2d423f2c0eb0fc9) (w 0x3ac4c04b5181d6 0x1ade07586b69303 0x2d7a5f4c0eb17d1 0x3ac3284b5f81d6))) (q (q (w 0x236075808c8ca3 0x10125f3c0eb17cd 0x3ac1d9440581d6 0x1e9607587a48767) (w 0x25b25e2c0eb1789 0x3ac619496d81d6 0x308e0758c229867 0x25ba4bac0eb12e9)) (q (w 0x3ac60f496f81d6 0x2d8e0758b62983f 0x25aa6bdc0eb1af5 0x3ac5ac496b81d6) (w 0x269e07589a696b3 0x38b244bc0eb112d 0x3ac7334e2d81d6 0x2a660758a989ccf)))) (q (q (q (w 0x28ba087c0eb021d 0x3ac2494a2f81d6 0x1f7e07587de8927 0x2e3a160c0eb0581) (w 0x3ac6634b8f81d6 0x27f607589fc998f 0x9ea751c0eb1d45 0x3ac753427b81d6)) (q (w 0x1d1607587449d4f 0x3a325ccc0eb1731 0x3ac4d94e8d81d6 0x3c060758f009367) (w 0x39326ccc0eb1b31 0x3ac6d84e4d81d6 0x2d4e0758b529b63 0x176a6fbc0eb1bed))) (q (q (w 0x3ac73245db81d6 0x1b6075806c9ccb 0xb8a748c0eb1d21 0x3ac3f442e381d6) (w 0x1fa63bd898081d7 0x191c5b784270fc5 0x1a0c6234f6988f6 0x2dba623c47b1602)) (q (w 0x3db62178f6b96fe 0x23c7b7c2910765 0x1dac26d4f718112 0x3dd635e890e9ee7) (w 0x36f44a487d709ad 0x1b6636c84d88faf 0x25027bbc6bd1291 0x23c40649418d7a))))) (q (q (q (w 0x110a7bcc6bd11fa 0x23f26b7c3b51ade 0x1af44a74f7b8d7a 0x3dfe0a588969efb) (w 0x160a36cc1070db1 0x9c0fc4f818c82 0x2244f04f838522 0x120431d8a669f0b)) (q (w 0xd143978c229f0f 0x2f4e5e9868c8e5f 0x39fe1478e7f0521 0x3e261fc85611211) (w 0x3e2e48b89e111fd 0x18e431b825b1ba1 0x3e3e11882729f1b 0x1d3239ec73d0aed))) (w 0x3b7a278c4f109e6 0x28942c14edf8902 0x15dc20f8636944b 0x3e4623487810f6a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,32156760615999101144776266769758340247714883837966),(26,3122240455364105195389349438561857214248787978),(27,2028404386284037923462673126735878),(52,8486466158036507517062),(54,74962256289190918019350625),(55,16616688715103144019930474951534026758),(56,1666395640982986802),(57,1032474637155697984122497769489),(63,9335043388333347782801),(69,117660227911766),(70,12322888955985366491143),(76,136351992471686),(78,8670811983992216232071),(98,114910240563337),(117,74961887142624318423302241),(119,85772108693537),(120,92918531571846),(123,9335043392731394293913),(128,75264524651110567131840598),(130,72543814313632103021019278),(135,4722848401019082522671),(151,1085492869623087313),(152,10335953035),(168,163425615864559321056148537350),(174,1058449279075721355),(184,212523165492200682788326650029407069528578917757329434),(185,819741454247182390),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,15101264077),(224,95117554827398),(225,99515601338502),(232,194620672491619),(241,10847144907794660253719),(242,411078048925814595148352666896638757109794),(250,1035927981531660455),(251,467997858884264306003884032134),(252,1035927981128999046),(256,891425031278863905493223014470),(263,128104850071694),(267,837755302798901281),(268,32040297801453765893636102),(277,10994520702001000833034),(278,2150183021712667094620374800023562),(279,10994736881380184383498),(281,792729753295634571),(282,1085496714558021774),(289,837765199746654346),(290,1053944579064430763),(291,1053937981860438154),(292,1053944578930204810),(298,94018647244934),(312,130302598029450),(317,3288653839),(339,11806492698165737947153),(342,842269349196734606),(351,131953275027600),(352,4722803382066648186909),(359,247614909629780805311978291224),(363,8412557571359201657000),(366,100067639189650),(367,56221839838157080735432850),(369,21269940092461194271025220169612132381),(372,9187505493132288057501),(373,940931148645387671458032295968),(375,102816753819818),(376,1085492869623152793),(378,139102986346675),(383,1139547061341618381),(403,74955503988154381854113816),(409,968374536943911051),(410,128649773473882),(411,8264988106420663017523),(438,2515266397298923014271456770277404),(462,14794739153262386675778),(473,1425454),(480,7933036814229268979851),(493,1139543212648267957),(496,1049465171377447046),(502,129206173704365),(507,145657470238016244339653328211612732047366),(512,12175256455500821782538),(513,262473514573408822846990909467),(514,454634856505781752285016908601761049657410),(516,1035947225669755014),(526,114852675792881974466011165),(528,12282175630),(537,118207634554904),(542,1504246261309063238),(543,1504246261309063182),(544,1504246261309030414),(545,1504245711217672206),(549,11745337483),(569,1058459725644046478),(585,563012079788089376),(586,2028466291749516073564784185065478),(591,1026944424662892697),(594,12470404365078758055954),(596,14832787606),(603,1058448728715903115),(607,9335169510015715664027),(619,1540279456911474758),(620,1540279456911474710),(621,1540279456911376406),(622,1540278906820018198),(623,3383424),(632,123314123386405014953541657),(634,1121528812594897041),(642,1121521666105204940),(643,968384431072116872),(651,1121521666105114777),(654,9150593986187239162008),(657,1085492868750647441),(659,1558296054712647754),(660,1558296054712647706),(661,1558296054712582170),(662,1558295504352788506),(671,123315045737123898500644930),(674,2515266406971510306941989988876316),(680,1139536064882999453),(685,1116979029049745542),(686,58491143595836943550005854831098126368),(687,12987016787981905813536),(688,827014676888993628745944915982),(689,7017961338679986557122570189225990),(690,38689574294818503111663663),(697,12987084341976316444752),(698,12987084341976316444704),(699,12987084341976316379168),(700,12987084341976047943712),(709,1917155),(710,1859799),(711,130307833077937),(722,76473708756678421285077169),(728,8892380109248801398926),(729,128106460790951),(731,1040440927074992270),(736,1621353597059530792),(737,1621357445551554600),(739,9298244509318174605513),(741,9187528014429429596364),(744,8892380107599735521449),(745,1080992019110232232),(746,623996742093032377856596467912),(747,1117024664621293736),(749,1032480683002443312213669929042),(754,1914089222441615402),(762,1062978719843696715),(772,277331515939561726010775109666),(773,307042076882487431396084695084),(774,13429788193594314162220),(782,11585037196439035723823),(783,1139531665762648237),(784,1135039063399416012),(785,1080994218401956012),(786,76171219020335037466517712),(787,9298240006267967209642),(793,936862535436583047),(805,1085497266528452713),(808,940939013525417482114432458781),(816,8892294512816187121750),(817,1675407238955171892),(821,1117027413601517748),(822,136355885252788),(834,1121528814205796553),(845,129207784546474),(858,15772459210),(859,3473536),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14315123789751604543522),(870,14942159955973048975366),(871,15089733908562725388294),(872,15089887040847405711394),(873,14362820694),(874,3449143),(875,1121521666642018461),(876,26599578134316626766872601),(877,3547451),(878,104581381609634144050708506),(879,3318025),(880,3350793),(881,3318029),(882,3186959),(885,3514641),(886,3547409),(887,3186967),(888,3547417),(889,3186971),(892,3514653),(893,14499591230488700059682),(894,14647165183078376472610),(895,14794739135668052885538),(896,139104060121269),(897,3539072),(898,229255959691314),(899,10884029392041627942946),(900,3186987),(903,37783101309053563100700689),(904,2973999),(905,4746653367379271061052676632870959),(906,4722830383870988599310),(908,3547439),(909,3383607),(910,2271894825910923660022378473644079),(911,123708951339183),(912,6369444191570174142607773384761394),(913,16980418780),(914,3547447),(915,1540281106246066198),(916,13651072556336153288754),(917,32340979549718945017839630),(918,1418692713071067178),(919,227808473316442479899583946778),(920,14429569159),(921,1135020366264647741),(922,80273610948709),(924,1134992876326314011),(925,1080980472493310064),(926,38689205310393583453732896),(927,3547457),(928,3187043),(929,2028448957264014187361744988487686),(930,576493741612023834),(931,14647165200672710262850),(932,3252597),(933,14942313105852063088706),(934,15052993570294320398402),(935,72846340947973834312122568),(937,3285353),(938,3023183),(941,3481935),(942,3514703),(945,2810177),(947,3449175),(949,3514711),(952,1139543212648349866),(953,9335174030110702182621),(954,3416411),(957,3514715),(958,1630361895557636173),(959,1035908187906162790),(961,3514721),(962,1080944184179867760),(964,702641815480746012),(968,2941263),(969,3481959),(972,136349240868998),(973,1053922586415644778),(976,14429937811),(978,32342381650910976496189482),(985,1441220604195176496),(987,69521130771167260804972683),(988,139104597278781),(989,32342381650910976496230442),(991,963823652813062173),(992,4280113056093288677446),(993,4280131072690821414986),(996,563003285842886688),(1000,1139543211440201929),(1001,3449191),(1002,8634008574435555172495),(1003,5111736734802547192873086609973330),(1005,995414275173564552),(1006,100949254004974105169363023),(1007,70372771102752),(1008,136351858475181),(1009,579425459516329135913662243016),(1010,3440768),(1011,264950301641537240492568870991),(1012,2842752),(1013,70730646913614396473835720),(1016,129207784521837),(1017,86321730314382),(1033,684627416971264024),(1049,1026919683100868776),(1050,12282183827),(1065,1540281106246066246),(1066,1139547610225057999),(1068,6715303969448559853622),(1070,837749804301860922),(1072,927821796849270862),(1074,7896048721899956518998),(1076,80273610948698),(1078,1008886590141939808),(1080,11806492700365767835677),(1081,7822338331537795268742),(1083,1085496717645291693),(1085,7896026202252887867535),(1087,1053937981860438171),(1089,8633918497494601515146),(1091,1135006073687965820),(1093,247615513981987629636415406086),(1095,1139547610225058000),(1097,9187505493132019638479),(1099,27808651491857247890653210),(1100,13761568335255637671942),(1101,27808651550416138681237526),(1102,3394610784962370650134),(1103,9187582063123053093072),(1104,824256598410469415),(1105,1139547610761887961),(1121,1139544861981777981),(1176,1035926881885814886),(1184,16913309825),(1195,13429788191944845393964),(1196,131953073455153),(1197,100949475365906288218857546),(1198,196819561537603),(1199,196819561537571),(1200,125359158403281),(1201,108816532138533191453835302),(1202,68722698223645),(1203,65289816381322892860866696),(1204,3383599),(1205,576514084792041504),(1206,576514084523606048),(1207,576519583088295974),(1208,1026940026280878283),(1209,932356185352691847),(1210,563012083009781840),(1211,1058448728514674830),(1212,11142297321521979711530),(1213,309519165923712734181814820878),(1214,1441214006924009504),(1215,1080949679992873053),(1216,3506304),(1217,113813010046991),(1218,1080949679992578107),(1219,13892788359),(1220,113811266068646),(1221,136355549028477),(1222,11142315338119512449038),(1223,1013423728900579470),(1224,1116993323439104134),(1225,14315123789751940145186),(1226,132506722082992),(1227,139104596893867),(1228,1445688469694529562),(1229,1139543212648366288),(1230,1139543212648317130),(1231,123709018415257),(1232,132506252411087),(1233,14429667481),(1234,14429659278),(1235,576493741612089370),(1236,84672663699510),(1237,963866537121988686),(1238,1892438),(1239,13892968602),(1240,963850593868234838),(1241,576493741612130330),(1242,1013428123927216264),(1243,6715258910908740976686),(1244,6715272446999947296814),(1245,108807456308920429287432232),(1246,9187577554574884929689),(1247,132506252411081),(1248,1508732266602610702),(1249,11142099159290017587238),(1250,3416379),(1251,123157785616442),(1252,16913268865),(1253,15033442394),(1254,123709622509772),(1255,1134987379708313724),(1256,837755852756664378),(1257,27203930336646697224339496),(1258,9335079445721964486863),(1259,9335079445721964544207),(1260,1139536065151566031),(1261,76473745654662473696542925),(1262,1139536065151492249),(1263,1139536065151606984),(1264,12322888959833724805134),(1265,1139543212648169648),(1266,132506252443793),(1267,9335065928871204012110),(1268,963866538062061654),(1269,111225898279992691517685777),(1270,3481903),(1271,1855553419247812656),(1272,1026944424327389391),(1273,8486511180284925698087),(1274,1121522215793639576),(1275,1445686270402805782),(1276,316941969755201819257287737366),(1277,819735405792378934),(1278,4722830383871055749134),(1279,2810191),(1280,1396148323769171990),(1281,3416445),(1282,13892796555),(1283,13893066891),(1284,113811266068650),(1285,102814740168794),(1286,963869287847886934),(1287,14315123807345938333762),(1288,16980418748),(1289,11745312907),(1290,10336018579),(1291,12550611091),(1292,1058448728581857446),(1293,2028456387020017684960776139390982),(1294,1008919575892967457),(1295,1062978718233223343),(1296,113811198787734),(1297,129204361674891),(1298,1085491220087177392),(1299,1414163272303042586),(1300,27506309415048039130251290),(1301,9187528005075795230806),(1302,16644833409),(1303,563012083009585200),(1304,79171347496993),(1305,31133197558862717653696526),(1306,8892393620597372199057),(1307,1040432130981970062),(1308,126450683011155),(1309,138548934582331),(1310,1035930179346415677),(1311,1117007068609249389),(1312,1135035759427665981),(1313,121508115734677),(1314,1053965465020031072),(1315,932347939015483531),(1316,9335169526511208620205),(1317,76473745672688417816322255),(1318,3481969),(1319,138553498763357),(1320,1135039063399211180),(1321,1080987070167130256),(1322,1040445877024571527),(1323,11806492698715896414225),(1324,3449203),(1325,8634008580482332213386),(1326,102265051635847),(1327,833263249520951440),(1328,1035927975893524519),(1329,1670866251771428886),(1330,10537320595),(1331,1062978719843991756),(1332,9298244509318241452204),(1333,626470506145563418837789630671),(1334,1855553419247812640),(1335,1008892086827352125),(1336,76473708761182573218447534),(1337,1117016417008984216),(1338,13726043990878331502642),(1339,2170465435547780508135207559380998),(1340,837748151007264784),(1341,842258352066740240),(1342,8892375592454631850127),(1343,3416435),(1344,1053965467771551777),(1345,835670),(1346,61479310086317331555417466732972146722),(1347,936862532081139847),(1348,8633913992245169733770),(1349,1396148323836420118),(1350,8486322025257252348046),(1351,136349642858551),(1352,1117021362932006955),(1353,1085492868750647503),(1354,85772108251169),(1355,13825130574),(1356,63145347830456800377835441619514777626),(1357,13208332681418425950255),(1358,1884387),(1359,13892763783),(1360,129207784136843),(1361,72846488503903778604712080),(1362,129207784038539),(1363,1139543212648317098),(1364,203426093613106),(1365,1058448728581857422),(1366,139102985822269),(1367,1139544862318485724),(1368,1117027412863582388),(1369,15033884768),(1370,15033172022),(1371,16710811702),(1372,1666385743700254775),(1373,2040035),(1374,1859767),(1375,626470506366937860168507170961),(1376,3481963),(1377,139104060407989),(1378,103915594293390),(1379,96218677321870),(1380,12987016787981636993041),(1381,31133197558862717653696538),(1382,8633913992245169840270),(1383,3416427),(1384,8633913996085943459883),(1385,132505044328583),(1386,1163291),(1387,7181459542),(1388,307042983687456028022492430370),(1389,13429788193594314154028),(1390,1044962122311188519),(1391,132505110683753),(1392,1080977169931051089),(1393,1085491220020134095),(1394,940910601039015845912944279638),(1395,131951059410991),(1396,113810661916807),(1397,13577366650333239574576),(1398,14429905050),(1399,11476779147),(1400,1026942225639629000),(1401,114363102478511),(1402,1080963428250878096),(1403,123709555384531),(1404,74962293209726508034818248),(1405,128657693171867),(1406,1026944424662982860),(1407,12550643862),(1408,1121521666642092236),(1409,1026942225639661710),(1410,1026944424528707788),(1411,1053965468308422689),(1412,113813011087535),(1413,5387097863744825597977),(1414,8892357587952935305373),(1415,10403078286),(1416,1204366),(1417,15101296841),(1418,139104060383445),(1419,1085496717980573866),(1420,15975555966604409176111),(1421,16913399937),(1422,12550545547),(1423,72846488553454369890590864),(1424,9187564045973885362352),(1425,138553499295945),(1426,3579082729847909646368),(1427,2028466290842674116885172300431366),(1428,123709823754385),(1429,576514084792107040),(1430,576511335945879578),(1431,74962034905761082764812440),(1432,563003285842837578),(1433,221199),(1434,1441220603993653277),(1435,916185040805901156987932467227),(1436,13356005721448725102666),(1437,10067550355),(1438,1121528813870252208),(1439,1135007165749616694),(1440,134702725243050),(1441,1049465169229701254),(1442,114363102093451),(1443,900821639964467334),(1444,1139539913509298381),(1445,13892763793),(1446,86321730297995),(1447,13577312604388730871887),(1448,3408000),(1449,4722929486155286315037),(1450,1139536065151500488),(1451,1053956675907190982),(1452,576529479565672540),(1453,15200693646216236204092),(1454,15101239504),(1455,576493191252230170),(1456,576491542320398358),(1457,53332488683545),(1458,114363102478471),(1459,9298244509316563935374),(1460,932356183876026503),(1461,1085491219147604103),(1462,76473708734157127096631496),(1463,8486466158589753508040),(1464,13577312604388260962351),(1465,1139536065151566024),(1466,8671005660219488985293),(1467,581901340111485295569820836040),(1468,13318999609771288756258),(1469,8707872105871979651168),(1470,2974031),(1471,1121528814205984976),(1472,11806425144171730042905),(1473,626472924366164552817562976456),(1474,103366643826845),(1475,15089999657227509891106),(1476,13355827335),(1477,16617114724944771795730637837180223498),(1478,120956816359563),(1479,576519583088328746),(1480,8117522241875204046988),(1481,123155504037921),(1482,123708816728209),(1483,1053937981860438159),(1484,53330273763357),(1485,9335151511563211866289),(1486,145657470096019569166547312004427082432546),(1487,69520134529876093897367686),(1488,59485224696296469153607600217912557602),(1489,184175983083602),(1490,1228827),(1491,129758144544970),(1492,846779546498138282),(1493,9298240006267967611082),(1494,792729753094414482),(1495,16617195862012337906097615151594356742),(1496,2028466291749552967052931537059858),(1497,8264843986837359870045),(1498,13318846477486608433158),(1499,9335137998015013961932),(1500,32644945196747556865630287),(1501,14429593735),(1502,1163287),(1503,2535581007851665260734022372622370),(1504,1261591),(1505,221207),(1506,68723436552224),(1507,3039579),(1508,8117544776366216650892),(1509,66498742345067553988214924),(1510,128457260727661745998151750),(1511,4722848418613416312911),(1512,1062978719844114637),(1513,616567892931504986278508372152),(1514,42041724006837904160191692072566751435),(1515,10066550799),(1516,1121521666641600657),(1517,1139547061006074073),(1518,12618036867212637823055),(1519,1441205211099496473),(1520,132506990485703),(1521,132506990485680),(1522,103375480398456633684475911),(1523,1504253408134668358),(1524,8296332496021207130562548075782162),(1525,1085497268139172013),(1526,76473192009122789901680778),(1527,132506990739537),(1528,103916064104594),(1529,6899902037117254189202),(1530,842273197286178962),(1531,1139543212648243401),(1532,1855553418979311648),(1533,1085492869623152852),(1534,4722830403664949731407),(1535,76171182131347189529133243),(1536,1085492869623152855),(1537,16617195862012337906097615703833329682),(1538,65289816507438526236926088),(1539,24830951459),(1540,1441255797023572000),(1541,1261583),(1542,1139544862318362829),(1543,1121521666642116812),(1544,12987070831177098764368),(1545,1139544862049927341),(1546,11806492736649853075488),(1547,1441220604195110944),(1548,1139547060938694829),(1549,1139547609687875765),(1550,247605539200129040543652315146),(1551,70376529608786),(1552,1139544862318100653),(1553,12765561280206010277917),(1554,1139539913106366621),(1555,2150183023526277184971203076702218),(1556,797232803033186448),(1557,13892796561),(1558,1026944424931295389),(1559,11806492700365566509081),(1560,76473450479742294387597524),(1561,68723436568618),(1562,8486479672687237652682),(1563,8670987639222433071242),(1564,14905419600110645796898),(1565,14429692051),(1566,13726043990878331764818),(1567,1121523865061097589),(1568,114363102224523),(1569,15089945614031377539106),(1570,579416089308092343225110610058),(1571,75264524628598618792255691),(1572,9335137998015148269772),(1573,1085495067505270953),(1574,13624287371),(1575,13893157003),(1576,9298244509318241714379),(1577,13208332681419164295238),(1578,13355924648406880313355),(1579,102816485294234),(1580,114363102445713),(1581,114363102011463),(1582,114363102478481),(1583,819754099772031030),(1584,66498447057536491931697290),(1585,132502896590993),(1586,1058449279075868826),(1587,8486322025257252274310),(1588,29922832695026112912244742),(1589,7416487435122425118868),(1590,896312544523829383),(1591,12550643854),(1592,114363102445743),(1593,842273196279382070),(1594,1058470171071824010),(1595,123709823770769),(1596,990894734506696851),(1597,1080947483117223969),(1598,819708464468508697),(1599,109413622153383),(1600,990895282651816076),(1601,1040428282691272873),(1602,103366643761299),(1603,1085497266528559277),(1604,74962293182703810289180872),(1605,96218677100583),(1606,1634898480936575074),(1607,1085481323207401670),(1608,134702389682322),(1609,163425616307353245215308726278),(1610,616565172368750461553464697032),(1611,1950085030084952078),(1612,896344759033901351275193958474),(1613,1135011021960085660),(1614,38687655585709916623675414),(1615,98416425255046),(1616,963866533296349201),(1617,3367548648892260790728930442054176270729756678),(1618,842273197621723275),(1619,788210208669253766),(1620,118207634554970),(1621,127007553347719),(1622,1396148323836420134),(1623,83569394008097),(1624,1121521666642116753),(1625,9335079445721964486801),(1626,8265082711149895884847),(1627,100615448510488),(1628,69518621698681120282239015),(1629,2089335797133173826439968242941962),(1630,963853888912629777),(1631,13651113082135461191735),(1632,1062978720112394410),(1633,11031603344631304355874),(1634,1612416766616289318),(1635,576487143736950822),(1636,11806479189566281744401),(1637,15369633904),(1638,9187564041576979865757),(1639,777520038636113978410867761199),(1640,1053956125547159690),(1641,100615448510550),(1642,963870386017198219),(1643,6641602578040591900730),(1644,8412526042313250930856),(1645,72846267097939447437975686),(1646,8412728726838685819080),(1647,1026944424595808413),(1648,123708548259985),(1649,84122774093914),(1650,11208343687),(1651,1228815),(1652,1630362445917511722),(1653,13355929156956256165935),(1654,8412728729037709107342),(1655,15772434571),(1656,13892796551),(1657,98967590600794),(1658,113809789468807),(1659,8264798946442770391065),(1660,11745280135),(1661,11745304711),(1662,102816149790859),(1663,819708464736944157),(1664,56826413423925238221193362),(1665,71333560152741101678542877),(1666,842269349062525062),(1667,103366643761291),(1668,846779546095444138),(1669,9334894774494990540970),(1670,1139547061005811892),(1671,102814606057614),(1672,99517547561103),(1673,846779546565034131),(1674,12282183833),(1675,138548934877277),(1676,101716571013289),(1677,842269349196808334),(1678,1008891537675518010),(1679,14429905038),(1680,9187564041576979701936),(1681,1139543212648366256),(1682,12322906976431257542726),(1683,963856087935885329),(1684,69519950030899164897984651),(1685,1013422628717961364),(1686,96217066496016),(1687,96217603424391),(1688,9335151511563211866284),(1689,1135030815652741276),(1690,56826413423925238221193367),(1691,1035927977034801206),(1692,1139513522210095274),(1693,833262699832221838),(1694,995390085313699978),(1695,8670987641421523443850),(1696,1058470170803527855),(1697,138553297805468),(1698,138553566240924),(1699,1040445325188653191),(1700,1026944424863801489),(1701,1026944424327389329),(1702,96768768532615),(1703,9335115476167445512380),(1704,1085497268139139241),(1705,9335151509361906786461),(1706,8633913992795529773222),(1707,7969898747490334834833),(1708,26599578134329822517215302),(1709,1121528814205984944),(1710,4722848418062922276878),(1711,96768768688143),(1712,1139547610761617589),(1713,8892357587952868196564),(1714,1139544862318485692),(1715,9335151512112900833489),(1716,1139547610761887925),(1717,12765628834750780792858),(1718,11142189231282564972561),(1719,31435871780660140250316814),(1720,1117024664621359272),(1721,13355929156955920621615),(1722,139104060145757),(1723,1013423729169260689),(1724,9298280541963685331113),(1725,53330005327897),(1726,8855378519866314449039),(1727,1117015863091470423),(1728,1080981022584717456),(1729,1117015867252736089),(1730,9298212923638247186507),(1731,7896134288640320413774),(1732,8634085116382599127127),(1733,96768768655499),(1734,557138306461838821665126088838),(1735,8412728726289198448777),(1736,132506252288153),(1737,1053956125748215946),(1738,1080994218401956011),(1739,842274297670394003),(1740,12618608822715979259926),(1741,8855364996965891448886),(1742,91282607302564259926761486),(1743,7969822201690302128264),(1744,84122774093878),(1745,1121528814205788361),(1746,10268844167),(1747,100949106403997718168330257),(1748,6715177846115918069792),(1749,1612347497450889254),(1750,9298086833846011830353),(1751,7600761199081552486428),(1752,871585959134056316423593795616),(1753,130305752514731),(1754,1121521666642018508),(1755,108202698242195238399959087),(1756,114912791191690),(1757,16175112368),(1758,9298194954321929101383),(1759,12282208403),(1760,579425459516324627911827079302),(1761,579425459516324614717687545990),(1762,69521130766643865874161798),(1763,792729752087707787),(1764,100616790794378),(1765,11745280145),(1766,963839045975851037),(1767,76473450479738993033724076),(1768,31738066224962816010682402),(1769,824254949210833034),(1770,8265069165717538734161),(1771,564555066033151200969620537478),(1772,136351522848936),(1773,8671005660219421343883),(1774,100615649910926),(1775,12618581870388051640342),(1776,13355924648408021327914),(1777,103366643605651),(1778,1139543211641249949),(1779,1666395640378908759),(1780,1139547061341356205),(1781,8412728729038313152669),(1782,136349911851101),(1783,247606446115881703097323814922),(1784,247610677466957843638193053736),(1785,9298001285247925452954),(1786,1058449279075877039),(1787,188030850195478),(1788,74962293200719307437891782),(1789,846779546699481258),(1790,8670987630975357599883),(1791,9298240006267967250602),(1792,1139513522210095258),(1793,118211392782471),(1794,14429650968),(1795,9298240005718076661856),(1796,1657386792259280913),(1797,810742502202212376),(1798,1053941280395296874),(1799,846779546028318867),(1800,1026919682631098536),(1801,927840490828922958),(1802,8486430115490425069607),(1803,75264635327079107953885337),(1804,126451018653786),(1805,1008919573410086987),(1806,1008905284121591904),(1807,564555065922452715531917860897),(1808,702645114417979425),(1809,70729023428980979902242951),(1810,810742502202146832),(1811,108202661326189092844003375),(1812,1117019163639275559),(1813,1085495067438088337),(1814,28455182449),(1815,11806492730052850343968),(1816,11437247068317056942099),(1817,1121528813870096557),(1818,134705208270977),(1819,1080977166776877137),(1820,747786514375139103323181146126),(1821,1080965627274182828),(1822,16644964481),(1823,8302030247994227081244),(1824,72543223806133316550246540),(1825,9187406391946964574286),(1826,70729798237272470224715911),(1827,122408351372412926619615298),(1828,38689205287875036433350678),(1829,932341341542989959),(1830,12322861933837510909966),(1831,12617998493),(1832,747805852612901954708832616486),(1833,102816082534545),(1834,846779546430816403),(1835,113812004118673),(1836,10537345171),(1837,11745312913),(1838,1914089222441812010),(1839,932341891634380939),(1840,1396217593270296614),(1841,10537279627),(1842,576491541783379985),(1843,563012083009732650),(1844,8892294512816187367510),(1845,123709555335313),(1846,8412728726288996737169),(1847,1026944424595398801),(1848,1026944420635943057),(1849,113811198754843),(1850,8412728726838752960665),(1851,702640713217318928),(1852,138554573062273),(1853,9335137998015349260457),(1854,86321931640974),(1855,8597218666330316988586),(1856,1067478468093370536),(1857,927820694585819217),(1858,819738704729284624),(1859,1121528813669064924),(1860,1121528812259319953),(1861,136351656902713),(1862,62126433886240),(1863,129207985717422),(1864,4722875442959758254112),(1865,38688541083473598684069905),(1866,1139543211641364653),(1867,136349105922095),(1868,96723215802819613026541600),(1869,1134986277444886544),(1870,1135039057962598461),(1871,13466420430076284846086),(1872,123159664664662),(1873,255041945181199821217651351566),(1874,927827290380263451),(1875,4722803382066446860314),(1876,792357796324418884868403224608),(1877,76472970648196653763477643),(1878,15369371760),(1879,534850550051423518200243028102),(1880,626472622171585122908306514120),(1881,76473450479738993235148974),(1882,626468388938715869480406302854),(1883,8633778846318163615771),(1884,85771571437601),(1885,109412398870107956041179215),(1886,815235655328219274),(1887,563003285842878538),(1888,995412625906122888),(1889,13208332681419566997542),(1890,84672462856327),(1891,84672664182919),(1892,7707939643711617773674649356976188),(1893,68916778546300497022845068),(1894,810742502202245148),(1895,623965910684152492540360851488),(1896,1008919576698273825),(1897,13651032017342168522807),(1898,13651612981694099316791),(1899,94902890714780953148211239),(1900,9298244509318241558704),(1901,122407096840672632358789126),(1902,932341339932147846),(1903,9335174030110903509197),(1904,1049464069583937707),(1905,13208350699117684908079),(1906,1117021362930966571),(1907,96720965439677303217389600),(1908,8855491099955487432747),(1909,8486466158035635101830),(1910,1080947480969617441),(1911,8855473044873370263623),(1912,9298122867041077305433),(1913,8486186877131357364311),(1914,9298240005716868702286),(1915,8855139800492855271457),(1916,8671005666816961405067),(1917,1010193227901060130431339872281),(1918,1058470170803527819),(1919,111225787599529899735777297),(1920,4722929496602325114972),(1921,8855401009271242760281),(1922,13892821131),(1923,12282110087),(1924,10537320587),(1925,1117005966949605391),(1926,113809789468811),(1927,8264848490437457002592),(1928,9150598488137800417432),(1929,13893034119),(1930,123709555286161),(1931,837755300987248698),(1932,100949475365900790123339790),(1933,827018908129880225243500044335),(1934,76171182140359338062487722),(1935,1035913683047768091),(1936,842273747645841542),(1937,8671005660219421614219),(1938,7674777890848593273003),(1939,584378731421040985658298343599),(1940,136345952165917),(1941,4746638506657526256267359355887663),(1942,100949475365906288218857486),(1943,12550791307),(1944,788210208736026657),(1945,837753100084658209),(1946,16980074653),(1947,113809789468817),(1948,6936818045460759527558),(1949,842258351462817825),(1950,102814740168732),(1951,1080966725309087856),(1952,941364485930737802),(1953,1139543212648112304),(1954,13355924651156800397354),(1955,79170877267997),(1956,16175112400),(1957,842273747041992855),(1958,85768417263649),(1959,11806492730052850417711),(1960,85771570913305),(1961,128656552321159),(1962,9335079445721964552407),(1963,96723215973969597569564704),(1964,16913465473),(1965,968376734692081697),(1966,16912490586),(1967,8486322008206566809616),(1968,118210050629785),(1969,123709488234649),(1970,1121528814205796521),(1971,8855473083357954695207),(1972,596757829582516449792287637680),(1973,616566986052578245781808038088),(1974,5050916745209249165889712244211912),(1975,96768432914478),(1976,792726998207307791),(1977,1932092624492609558),(1978,138552827453526),(1979,138553901195366),(1980,9298086833846346965007),(1981,138552290582606),(1982,138554169630826),(1983,27808651491857247890653213),(1984,1085495618402189489),(1985,69519950035413760916914343),(1986,12323069112615382417487),(1987,72846451650959024357777614),(1988,6774904233079173723743311811403790),(1989,100953792403915246131601422),(1990,500916914047718826033879856722011572469794),(1991,71333560175304735186067596),(1992,124524082295749764014538784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521636,get4 s2521636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e4e22b85330aed 0xbaa0ffc1ff04fd 0xbae29f86d1170e 0x3742643c61b190d) (w 0x7fc0f24f958412 0xc741ab838a83cb 0x87411186cd037a 0xa0c14081d503b6)) (q (w 0x34a0ffc73f0e32 0x32a7cbc13f12c2 0x31c0c4417b82f6 0x15fc521813e818f) (w 0x12de0b084b68313 0x2d42521c42b0be5 0x246e34a039406 0x27be26f89ee9b8f))) (q (q (w 0x6027ccc73f0e05 0x17ca7cdc07702ae 0x8945af4f9d8c2a 0x138c33a83c89f3f) (w 0x3e861b58e2e8793 0x3e727a0c4231e81 0x7f45c34f9d880e 0x14b27d1c391071a)) (q (w 0x10fa7d2c659178e 0x2f723aacaeb0eaa 0x2cb24ffc9e113fe 0x17446184fa7893a) (w 0x3ea624e852c8ba3 0x34e133826d01a5 0x3eae3698c1b1419 0x3d6458084810dad)))) (q (q (q (w 0x3eb64e48b1b1282 0x14045fd84251ed9 0x2c04240850b0a22 0x272458d89411eb2) (w 0x16242f6894e9edb 0x252454e85bb0fae 0x3d745bf8643093a 0x14047ba84e5085e)) (q (w 0x25047ac8b010902 0x3ebe7b689c91636 0x3d6458084810b01 0x3ebc4e48b1b1282) (w 0x3a7e74f860c9f5f 0x17842f38251009e 0x1d743b58acf17ca 0x35bc25087950f1e))) (q (q (w 0x190c2dd87d70b4e 0x1394314894f0b12 0x3dec47488850822 0x2dfc6de894907e2) (w 0x2c042408faf084e 0x14047ba8b1b1282 0x1f5e7b689c91eb2 0x1ce446a89e5163d)) (q (w 0x2a743eb8f5d1596 0x109c5788b7f1292 0x3db47bd8faf07e2 0x3dd428884e51f5a) (w 0x3d6458084810a02 0x1af44e48b1b1282 0x23a61448c288faf 0x272458d87d71341))))) (q (q (q (q (w 0x35be212840c9853 0x36f63eb85831391 0x1d9c2948bc309b9 0x12743ab87590eea) (w 0x3ddc7ae83b513c2 0x3dd47ac852f0cde 0x1d6622a8c291ef6 0x27243eb80890afe)) (q (w 0x35340ca4f6d9b7a 0x8f410681f914ba 0x3de41d982910526 0x18fc3ac868d0ce6) (w 0x132454e8a671f0e 0x1f5c7ac866f185a 0x121c240848d1852 0x250458d8dbd025e))) (q (q (w 0x1f5c2bf8f6d1392 0x1c6eb44879392 0x8d611a800b8016 0x1dd4293852f0afd) (w 0x12741fc8d250eae 0x3dd43eb89c91eba 0x36f422a8c291ef6 0x3dda243c4871efa)) (q (w 0x3d6424383b50cde 0x19c46148f7b1eea 0x1b0c70e44879eb2 0x1f5e1ad88428eb3) (w 0x24a24a0c2670eb1 0x1c4a4e4c6c30d82 0x32d2389c6c3196a 0x1c744574b1b8d86)))) (q (q (q (w 0x248446e8925124e 0x321c15d471d8d86 0x7240e687589853 0x1b0c4934dbd839e) (w 0x1ab41b987589baf 0x17ba7acc4871ac2 0x183c2e88f4311d2 0x277c1de84511bf2)) (q (w 0x29ac57185470a96 0x28b471e847b1e92 0x121c2c686750ce2 0x38f44d08a2c877b) (w 0x103c79282468ba3 0x1cea474c25f1882 0x11ec23a873b8d82 0x121c2a3854b11d2))) (q (q (w 0x8443808e1094d7 0x18fc54986650d1a 0x3daa6fcc25f0c82 0x23a41cf8619084a) (w 0x29ac4e48dbd1bf2 0x19f46064a6b890e 0x23a44e486190c86 0x37e2792c4870afa)) (q (w 0x3d76243847b1b7a 0x84434686650e75 0x11d42378289041e 0x3d744e482bf0586) (w 0x121c12f8a6b1e4a 0x2e0a15fc5d1077a 0x11bc39d83a90a8e 0x2e0e24389c908ea)))))) (q (q (q (q (q (w 0x12741ad814b0e5d 0x271c397c6c31086 0x86c0e2861b1eb2 0x3c9629784870cca) (w 0x92400180a91b89 0x173c7ac4245848a 0x37127b6c6451ed7 0x37161238b970006)) (q (w 0x25cc363828b1311 0x9146e28a47081e 0x11c423b85511e4a 0x19bc4e583bd1d42) (w 0xafc6dd847b1526 0x3c962e88b83090e 0x1aca7bac6c31249 0x336a7bbc61b04c2))) (q (q (w 0x291c207897392e6 0x3c947bb82451b8a 0x36ec54986650cde 0xef42438b8308e2) (w 0x2dba523c2bf0ba2 0x310430c85cd081e 0x2e0e59e86470c92 0x121c4cb8af31b89)) (q (w 0x127448d4af3877a 0x2ed266dc6c11216 0x16b410084dd0036 0x1f1c1ff87930ed6) (w 0x162432987a50f8a 0x24dc48d894b128a 0x1b04485887d11ca 0x354579865b19b6)))) (q (q (q (w 0x2d945b781b7079a 0x31045ab840f075a 0x15f42a5852f0436 0xafc5238b831392) (w 0x19bc24383bd0ba2 0x160c4e4401b8ba2 0x1cec1d489d8857f 0x272415f847508de)) (q (w 0x2dfc5ba47a5890e 0x291e6d18a930756 0x271c58f8f5d1ed9 0x2aec2f683f11efe) (w 0x277c1aa88431396 0x2abc356852f0aa2 0x368c10d8a470cca 0x183c1de85d10d86))) (q (q (w 0x6e00d84870f4a 0x6c6dd8f5d1e91 0x36f200dc5d10f4a 0x353a3d2cf4908f6) (w 0x1a3410887011282 0x163e243858f0c82 0x39fc1d982250e5d 0x14bc6eb89cb0ce6)) (q (w 0x1aac3d284870aa2 0x271c32283bd1d42 0x6c24386651eda 0xeac332858f0cde) (w 0x1e9423b848708e2 0x27da397c47b0ba2 0x20841c481dd020e 0x1b0c5c98cb5156a))))) (q (q (q (q (w 0x1d6468c832d0766 0x18ec346831b05ee 0x6c1aa872f0c36 0x3dd433283bd1d42) (w 0x11dc23883ab0cde 0x11ec24385d10f4a 0x19cc6fd87128e5f 0x1c4e23d866f0636)) (q (w 0x19cc38e8dfb138d 0x18ec6a7471d8636 0x3e0c14749418d1a 0x282438983b293ef) (w 0x6c2c7872f1282 0x11dc23883ab0cca 0x121c2e8847b0f4a 0x1744243866f0ee2))) (q (q (w 0x173c625458f8036 0x18642e687ea8e27 0x278c3238b3d0c92 0x321c17b87588e5f) (w 0x1a243564771890e 0xa52344c72f0c7a 0x2d5c3398c7f0162 0x190c30d86190576)) (q (w 0x6c3b886891336 0x1c4c24383bd0e5e 0x319a344c5d10b1e 0x19bc1df86730162) (w 0x186c30782bb16ae 0x2b8c2a589df1b46 0x1e9400d87130d12 0xef42e8858f0e5e)))) (q (q (q (w 0x33a47ba4689890e 0x1fae4e38dd7044a 0x774579c6c3115d 0x1fac3d4871904fe) (w 0x3dd415983b3044a 0x15f44e387591bae 0x199c35186a51752 0x18f434686730cde)) (q (w 0xa5c2fc861b0c1e 0x321c3ac46a3890e 0x1fae24386b11586 0x2a9c20784250afa) (w 0x2dbc54e85cf0f6e 0x1a8c6d18b7f0c86 0x121c2c7872f0d12 0x6e00d85d1077a))) (q (q (w 0x163e65f8bc71845 0x256215fc01b057d 0x23422e8c2971412 0xfc47d4468985a2) (w 0xea44ec84868d47 0xafc23a846f0e76 0x1a3200dc01b1392 0x14444e442bf8656)) (q (w 0x1c4c3b8432b9c7a 0x1f441954713945a 0x121a3b8c01b090e 0x11ec3d2877116aa) (w 0x3b7c1d54b1f945a 0x2cf623d850b16de 0x1dc458f866f16dd 0x7444c4b55877a))))))) (q (q (q (q (q (q (w 0x13643b183889133 0x2ad441081070642 0x13943618b931636 0xef4750849d0036) (w 0xeca1c4c3551396 0x2c5431f838912e6 0x11c428b89610d5e 0x2d543378a93098a)) (q (w 0x1dc43d28b1f167a 0xe2624383bd0036 0x2724237c46f0e75 0x1cec1d3888e8ec7) (w 0x38f44e4850b0ec6 0x1dc400d84870712 0x40c00e8e9e8713 0x149c20f821f044e))) (q (q (w 0x17842f3872710a6 0x1f1c560876b0ef6 0x1aca113c49d0f8a 0x190c34385cf1852) (w 0x121c23886190e5e 0x27223b1c01b077a 0x312439d8e3d0a16 0x1dc400d8487080e)) (q (w 0xb473947c58712 0x31c41d684091452 0x25ce24e87c789ca 0x11ec3e28eb10fc5) (w 0x121c5168e3d127a 0x1f8e1c48771077a 0xe243f18c470035 0x194c32d86aa9453)))) (q (q (q (w 0x21f434783b3044e 0x1f1c24e894b11ca 0x20ac4a5849d0b12 0x28a4485891b128a) (w 0x2bc43e28b01084e 0x1dc427283bd090e 0x1454360838907e2 0x1b0466587e30036)) (q (w 0x11be23d846e844f 0x1dc400d850b044e 0x40c44c42278fc6 0x29643938853187a) (w 0x2c523e3c49d0ece 0x1f1c3d185e10bf2 0x103c410804b0b12 0x25c423884ab0a1e))) (q (q (w 0xfc427284870d1e 0xef475089c90fc6 0x21ac46e8f751396 0x1f14493801b0712) (w 0x143e11386c31b7a 0x1edc20789730ec5 0x272c57887c50a1e 0x89c4e48dbd1d42)) (q (w 0x1dc400d83bd0fc6 0x28b2113c38907e2 0x89e11383bd8cde 0x142c71e847b16b9) (w 0x3ada287c2270036 0x1b0446847638c3a 0x1d8e3b189188f8b 0x246a3e3c6c11099))))) (q (q (q (q (w 0x160411347e38d82 0x89c3b8846e9133 0x3d2439d446f8a1e 0x22642438af10a96) (w 0xe24113850f08de 0x20aa00dc01b0ee2 0x1b0448542278d82 0x14145ea8c348713)) (q (w 0x19bc30786190e46 0x272474484870fd6 0x11be2c08a2d0036 0x1a3431e86710e5d) (w 0x38d4357871308de 0x3a243f5861b0eb2 0x6c2c08a2d1392 0x11f44e4446f890e))) (q (q (w 0x1a32287c01b08fe 0x1aa431e8a6b0e3a 0xad41d986290c1e 0xadc3ac8e350cde) (w 0x3a24243850f0e5e 0x1c4e51689c90036 0x2a742078243154d 0x35845b787b7084a)) (q (w 0x1d6433787131b46 0x121c39782b7056a 0x2724744850f08de 0x28b43388a2d0036) (w 0x18643e883aa8487 0x90c2618dbd090e 0x1c4e4e4850f08de 0x90c38986830c85)))) (q (q (q (w 0x90e2878a2d1392 0x1e944ef87d11e29 0x143c23782430036 0xcac78a4713890e) (w 0x151c2a587130e76 0x6c243846f0486 0x3d4c61a401b8a1e 0x90e5ab85050812)) (q (w 0x23ba204c77b1ad5 0x1da2237c01b0d86 0x2ee45ee85f9179a 0x2002287c589076a) (w 0x15b41cb874708c2 0xcfc6b5852d095e 0x1d243ac82e114ea 0xecc3d682b5055e))) (q (q (w 0x378411082250c1a 0x1dec5678a7f1a4a 0x169c3ca878f0eba 0x272431484870d1e) (w 0x165c2c4846f07f2 0x3b6c251852c8adb 0x18343d587af0d8a 0x37840d782290442)) (q (w 0x1e543c7877b159e 0xb547d2471387f2 0x88474f471d8946 0x230c6b547498452) (w 0x1b6c3bd8771868a 0x1d246f087a90f4e 0x1e3e1fc868f0e3a 0x1eec52c84b90ca5)))))) (q (q (q (q (q (w 0x283c6f084990f46 0x53c0a686c50e92 0xee4389895f0f1e 0x165c2b683930762) (w 0x272431484870d1e 0x1f0a2b6c58908de 0x29642908c3d0972 0x2482290c5e10f46)) (q (w 0x8a43b846538d86 0x53438e4713829e 0x14b429085268e3b 0x1b3c3e7874d0932) (w 0x7c1d887130e3a 0x25744af85a90b4e 0x1e9c36d87d30ef6 0x15b42f087a90f46))) (q (q (w 0x190c2dd86870b9e 0x141420886190c8e 0x1a3c2c4850f1d42 0x36f44e484e5090e) (w 0x11bc1fc8653145a 0x143e7ba8dd71396 0x183c4ed8425174d 0x28b4243850f1892)) (q (w 0x3d62287cdbd1392 0x183c4cd8f650d0e 0x15b64e48a2d090e 0x28b432186871ed5) (w 0x2ee44e546cf9392 0x1c4e750846f09ca 0x1b3c2fc86190a0a 0x143c4e3856d1bae)))) (q (q (q (w 0x272451684871eea 0x143e516866f1b7a 0x11bc04786c31001 0x258431f88a28adb) (w 0x28b44e484871b7a 0x27fc4e546cf8a1e 0x27245168d5b1eea 0x3dd238ec45508de)) (q (w 0x375c38987498cde 0x17e424384851892 0x148c27d8ea10e3a 0x13946de86cf145a) (w 0x2652389c50f1392 0x179a38ec6b30d0e 0xfe4112843f16fa 0x271c7598dd70b12))) (q (q (w 0x9d423789c9090e 0xb2433c8af28ee3 0x19540d7821f15b2 0x2b3c53f85e70bc2) (w 0x16241fc843f0eae 0x1a1c0fd8d231bae 0xdcc35587590cb6 0x3a8438e877106e2)) (q (w 0x3dd454e89cb13fe 0x123c208842b1ab6 0x121c34786cf0e26 0x18a451684e50036) (w 0x258422a846f1392 0x1b3e28783e51b7a 0x13942fc8bb90e91 0x375c27d8ea108de))))) (q (q (q (q (w 0x148c2428c491396 0x28b46de89c90a1e 0x143c2918b15090e 0x12164e484871b7a) (w 0x1d6227dc6cf0ada 0x121c15782b31ad2 0x16a22b6c9c9145a 0x2240e9843f0f22)) (q (w 0x3ddc56286cf851e 0x1b3e36782908e27 0x9246f08c8d1b15 0xfe438986cf0436) (w 0x3db46eb85891396 0x19142dd8687155e 0xef47ba856d0e3a 0xecc242848f0856))) (q (q (w 0x11544b083e509f6 0x27246de846f0a1e 0x121600d8487145a 0x123e2428b011299) (w 0x121400d8b0111f5 0x1214580894689f7 0x121c58a8bfa8a1f 0x1b622b6c4850af6)) (q (w 0x3a2c45d882d05a2 0x15b66dd856c8d9f 0x15ec2438ac31bb1 0x1c8c58046d9890a) (w 0x15b415782b30db2 0x1214240857b090e 0x15b42cf8b008adb 0x234a36cc4850902)))) (q (q (q (w 0x7ac6ec83710d9e 0x12746ac83ad0b72 0x1abc5418677090e 0x115427284870b16) (w 0x186c2d184850af6 0xfe4262849f0c76 0x1b642bd8bfb123a 0x121c307848f09f6)) (q (w 0x1214240856d0b3e 0x143c5dc890c898b 0x1b6457e891d098a 0x17e430784fb091e) (w 0x1394243856d0b3e 0x10fa262c4850902 0x202c785829d1382 0x2ee428785b903a6))) (q (q (w 0x123400d85f90c76 0x35641d684c50766 0xfe422a890d093a 0x121c624848f09f6) (w 0x2f6c27284850902 0x142c624858b123a 0x15ec24383a909f2 0x1212247c4850902)) (q (w 0xaec6dd44fb825e 0x13ea2b6c1c9039a 0x1234262856d091e 0x41c45d448f890a) (w 0x2d7424244c5905a 0x152c2c044fb891e 0x2f6c29785268adb 0x12743b285f90eea)))))))) (q (q (q (q (q (q (q (w 0x24741fc8bdd1772 0x121c57e850f121a 0x6c47d848509ca 0x7346ec450f929a) (w 0xbfa2bdc1cf0392 0xc3c45d463b8a96 0x1314393876d0e4a 0x247433b81d31d16)) (q (w 0xfac1ef890d0b72 0xeac57e849f0b16 0x15ec31d8c490a1e 0x121427d84e5090e) (w 0x13147a4888e898b 0x123e2478485090e 0x1b044a286771171 0x1154605843e898b))) (q (q (w 0x142c39d854b0b02 0x1214247832b1c7a 0x251227dc149090e 0x13ec296450f8d82) (w 0x1da43b2875b0eea 0xfe424e84e509b2 0x121471e85010712 0x2f5c56544fb891e)) (q (w 0x3fc08384c51466 0x14041c484e509f6 0x121471e8515044e 0x1602262c3f9091e) (w 0x13143f144fb9a96 0x1b0447c44c5891e 0x185445146cf8036 0x1cec2a586c11296)))) (q (q (q (w 0x12141958e3d0a16 0x123c36784c5090e 0x12162a7857e8657 0x2e8a247c49d09b9) (w 0x131624e87dd0b12 0x1b66195857f1391 0xeca389cf1516e5 0x1f14044894b12ee)) (q (w 0x278469281d303ba 0x1c943ad830f1516 0x41c26e876d0ed2 0x1b0433988b90642) (w 0x1274337850f076a 0x1c7671e86710712 0x1dd42208b330a51 0x1cee3b487650eb6))) (q (q (w 0x3fc08387db1055 0xfa466d873b09ba 0x1b643f189df0a5e 0xcac4e489390712) (w 0x89a39dc6c1090e 0x277c39d899f0e3a 0x272449c86d90fc6 0x4fa38ec6c1090e)) (q (w 0x19bc28740fd81fa 0x22e438e873b876a 0x19cc36083891c7a 0x784593471d9c7a) (w 0xc3418784e905a6 0x1db43788725006a 0x336c44e84dd07f6 0x22e42878321020e))))) (q (q (q (q (w 0x21f471e86730cde 0xf34297893711ca 0xe242a787c70fc6 0xcac389880908b6) (w 0x1c7422a899f044e 0x24e424386d913be 0x38f439d89c90d82 0xd671e86710712)) (q (w 0x15ec113c9bf16e5 0xcac2438a2d0713 0x2414113445b806a 0xd419584871d42) (w 0x116e24e845b0ce2 0xd4243832b044d 0x116c4e5845b122a 0x143e159800a88b7))) (q (q (w 0x1f743a983d50401 0x3a843e58bb9076a 0x14b429386710a42 0x1e9c3e9875d0ef6) (w 0x1a3c2c485e10f46 0xfe432980350c52 0x1faa100c487145a 0x2edc21184251eca)) (q (w 0x28b400d84870bda 0x99c32587c08a43 0x3a8432d8759076a 0x19c435886ab1586) (w 0x375c2c4845b090e 0xef47ba8a9d0a42 0x1312325c035145a 0x19c43558ea10cb6)))) (q (q (q (w 0x121c3258455098b 0x14846eb8f751396 0xd451683bd153a 0x272c26284868c97) (w 0x2a742908dd71eea 0x2fbc01a8a2d077a 0xd4516864b0b9e 0x15bc1848ab4898b)) (q (w 0x296442985ad0cb2 0x1f9c44d87930ece 0x3a843bc8777076a 0x131429786710a4e) (w 0x14846eb83f90b12 0x2a747ba89cb08b6 0x131601a8a2d077a 0x17e430782011bad))) (q (q (w 0x272c1de8f75098a 0x80622d8035090e 0x89a1dec04d0d89 0xcac01a82010b3e) (w 0x151c35544c5890e 0x16846b145218cca 0x89a2b7c5210d56 0xcac01a82010b42)) (q (w 0x1f9c706464b890e 0x8445068cf31262 0x19145db8beb08aa 0x19c438086ad0c86) (w 0x14bc2a5864b0d1a 0x6c2438a9d0ade 0xd4100845b0656 0x89a22dc66f098a)))))) (q (q (q (q (q (w 0xd4100845b0b3a 0x8041c484870656 0xd601a832b090e 0x1922100cd3b19b1) (w 0x199427a43898b9a 0x131630d8d5308b7 0x1b3a2b7cd670d19 0xd4479846f044e)) (q (w 0x6e243801b0656 0x387201ac4df17f1 0x2292195c1a913b2 0x11be71c88cd13fa) (w 0x3c32243c49d0a51 0x2974510464b968a 0xa2422883e1005a 0x2a9c7088d611d66))) (q (q (w 0x10942a88c87081e 0x2dbc35586ad0f6e 0x17342e7867d0c7a 0x19c43978abb1e92) (w 0x32144f6846e8ca7 0x1a3407886b70d4a 0x2841d98a5f0576 0x22405880a7015a)) (q (w 0x64233ec2970036 0x19f4227840f168a 0x190c30d861911d2 0x19cc39786531336) (w 0x2172329c66f0ce2 0x19f63bf879b19d6 0x27ec007829d13f9 0x210a367c01b0efe)))) (q (q (q (w 0x1b6600d88c710e2 0x2a4c2a886650d5d 0x137c53646f188ee 0x32d238ec01b0e03) (w 0xe3c73f83b312d6 0x11ec22a8f99048a 0x168452542458c82 0x6a414b873c8e5f)) (q (w 0x200c6dd852f06aa 0x6c39189231422 0x173c6a8868c8e77 0x154470f896a8e7b) (w 0x25aa3a4c01b1c3a 0x1d6622a87538036 0x1d6471089871d5d 0x225a3acc47708fe))) (q (q (w 0x17b40a5821b07e2 0x6741228911154e 0x1d644008843118e 0xdc43468a9d0ce2) (w 0x1d2417b837705fa 0x19cc39d84770036 0xd5422a847f08f6 0x91635486a70e7a)) (q (w 0x231c488814b1365 0x1a9e00d88af1086 0x1a9c3a4ceb912d5 0xd54122837906e6) (w 0x11fc23d86730036 0x1d2465a424588aa 0x2b43678c8508de 0x1c6422a8089014e))))) (q (q (q (q (w 0x2da2353c01b0e06 0x19f6207867d02c6 0x1b1a3a4c0031dd5 0x1d24207867d000a) (w 0x19c456786a71bf6 0x353c4a085f916a2 0x6c1d9872f0aa2 0x11ec39d847108ee)) (q (w 0x2a9c339845508fe 0x353a33ec245153a 0x19f423b8a090c7e 0x115423f847b0e76) (w 0x183c6a7467d848a 0x83463f8a5a8d4f 0x37e44a082930e92 0x19cc05886710e5e))) (q (q (w 0x37123acc4770d4e 0x1d643978c210ce2 0x11dc122867d0d4e 0x115423f847b0e76) (w 0x11de39786ae848b 0x19f63638b8908a5 0x1b3c006832d1725 0x1c7433e8089015a)) (q (w 0x1cec238831b081e 0xbdc1aa845508f6 0x186c33884770ade 0x11fc339872f0d56) (w 0x29c3a4467d848a 0x19f6338867d0d9f 0x1d2605386710e91 0x1aac30d863f0401)))) (q (q (q (w 0x1cbc2b782f70d02 0x1cbc55742018162 0x11dc10083b30cfa 0x11fc23d873b048a) (w 0xcac732424588aa 0x6c0068007001e 0x1cdc5c9838c8657 0x186c195832d09be)) (q (w 0x15bc355831b05ee 0xd5410083b30e5e 0x91429784770e92 0x11fc22a801b0e76) (w 0xc52d420188f6 0x19bc1008652848b 0xcae0d18e648403 0x11de2f6842314cd))) (q (q (w 0x2a9c43b82610d61 0x1274476467d8c36 0x1964397ca970d03 0x22a43f28a5905a2) (w 0x1cee00d82010ce6 0x206a397c2010e5d 0xc6c721838d0332 0x384c41e85cf0d1a)) (q (w 0x306c1aa837306ea 0x1cf470947498d5e 0xd3c70086a906e6 0x1d242978fa70292) (w 0x1cbc32c82c511da 0x1cdc3f28a590cb6 0x1cec460801b09be 0x307a354c201152e))))))) (q (q (q (q (q (q (w 0x6c54b86a90d02 0x80447a85890402 0x35bc55746818cde 0x2a9c30785ed00d6) (w 0x1aa6100868111ee 0x148c14b8a1d0fbd 0x173c7b28d231862 0x1ac41aa82611c26)) (q (w 0x1aa433386651ade 0x23cc55385ed00d6 0x1a0447b860f0036 0x8063378a9d0402) (w 0x1a0631c84df0f69 0x23f2354c2ab0c6d 0x1dac26e472f8d72 0x187e1b9861e8e77))) (q (q (w 0x10fa39ec29f0069 0x1c145a847499f12 0x1d6600d87de8e0b 0x1ada3aac3f90ea9) (w 0x1da621f87658eb6 0x2b1c16183ed07e2 0x2ac00d823d175a 0x1b4c0af81611362)) (q (w 0x2f40b6852a87db 0x1cfc3768775071e 0xfe421f875f0eae 0x52400d83ed1212) (w 0x32844858467016a 0x31943698159107e 0x1c2411782810766 0xb9c12c82070d96)))) (q (q (q (w 0xe4405e80bf06aa 0x1cfc38c86ed071e 0xce400d88631206 0xfec36984670c52) (w 0x255a05ac3f91212 0x1b8c3d680751f42 0xe4417381bd0dfa 0x1bac10480bd04ba)) (q (w 0x25a439b838f0722 0x287c4488d9d0e2e 0x1ef44f586370bf2 0x6c4318903016a) (w 0xfcc1f886d308ce 0x1d61fc890907f6 0x44c4d88bf1096d 0x285c7278d15031e))) (q (q (w 0x68c41f881d02b2 0xfe44848075033a 0x119c3b440758da6 0x2f623f8646816b) (w 0x20fa0b6c66f1219 0x28944f242079ca6 0x285c4d84259891a 0x26c212ecda51cc6)) (q (w 0x207450b8da5163a 0x24321f6c6d30332 0x24145ca8e6f1602 0x1ada371c3ed107e) (w 0x97440e45e58bca 0x20fc3718901034e 0x24021f6c6d307da 0x1b8e1f687fd0352))))) (q (q (q (q (w 0x63c375c1590da5 0xfb43fe8d270226 0x1bf61f687fd197a 0xbc66c88c2d05e1) (w 0x23fc03ac0750169 0x23ac14e82f11216 0x26c404480a71122 0x20fc50b8c6f1942)) (q (w 0x1b4c0d1819d103a 0x1ff437186fd0036 0x1d205ac90507da 0x23ac04786b90542) (w 0x30b4487847511fe 0x22442c1857f090a 0x242c73887fd13d2 0x1b4a03ac90505e2))) (q (q (w 0x38fc2c0842d1792 0x5944828075093e 0xfb668a808a80eb 0x5fc14e83551649) (w 0x13940998b8d0a5e 0x1d44808891016a 0x1644f4825d0ffa 0x285c0c781131362)) (q (w 0x3402371c3ed0322 0xc6c1aa80331b3e 0x1bb452b838f017e 0x243a019c29d0e7e) (w 0x6141ba88ff0a6a 0xcc3c340bf8a5e 0x2fc05a801b0aee 0x18c47584650dc6)))) (q (q (q (w 0x2244d880a700b2 0x63c0c887fd0226 0xfb450b825d1a2a 0x1d448089e91122) (w 0x14d42ba40338dd6 0x1a2c17d833080eb 0x9760618eca817f 0x6021f6c5c90c91)) (q (w 0x2d44b545c981e6 0xe841f280fc8d17 0xf96019881c81fb 0x2d6a371cac10d6d) (w 0x1bae2fd86b909be 0x1bb640e8bbd1939 0xa7c35f8089016a 0x369443281908dfb))) (q (q (w 0x14dc34547099a1e 0x1ff423688ff0d7e 0x1bf4019883f0e12 0x22444888ab03ba) (w 0x3bec2bb468b8116 0x243c1b58e8c8dfb 0xcaa38bc83f016a 0x1c5c4ee881d0642)) (q (w 0x1ff40478c6f11d6 0xcae00d8089120a 0xcac05a87090dd9 0x1a2c480801b053e) (w 0x22ac0ee808b0112 0xa7c4fe432b9122 0xcac44888ab0036 0x1a2e00d89fc8657)))))) (q (q (q (q (q (w 0xf92195c32b1505 0x259401a883f0642 0x1bb645580b507cb 0x15da384cd7b1039) (w 0x33844ef471788da 0x1b0439e47579a92 0x1d7e23185788e7b 0x189a3b6c01b09bd)) (q (w 0x5b44fb46279576 0x72c0e28ba904ce 0xcac314823d0c4e 0x3312313c90d0116) (w 0x1dc63468a8315ae 0xf5c72386d71201 0x18d441f81bd08aa 0xe041b583690c6e))) (q (q (w 0x1dc432d8f010d3a 0x24242fd87e50fa6 0x236443189030c4e 0x243418d801b120a) (w 0x1ed4455831d063e 0xda6487876d0fb2 0x1454480807511fd 0x2d4487836909ca)) (q (w 0xc8440e890d0036 0xda63b687811156 0x3eaa313cad7183d 0x8f47ce8ac70aae) (w 0x12b415686271212 0xb3c05184ab096a 0x23ac23584690ffa 0x157c2bb87170aea)))) (q (q (q (w 0x236448189010f7e 0x243400d832b016a 0x1db43c088ab0642 0xab641f808b06d2) (w 0x158c01c81690181 0x14bc36f808d0b7a 0xd5435881bd1506 0x18dc3ef85f904b6)) (q (w 0x1d6c2338e090556 0x23fc5a887750d6e 0xe605a88631206 0x15f4357866513e1) (w 0x1ff401c89e68183 0x241441f82ad0eae 0x1ed4374831d063e 0xc8440e876d06d2))) (q (q (w 0x2074019801b1156 0x372a01cc8ab0642 0x1b54187816981fe 0xe4415587fd0fca) (w 0x6c01c80b50e6e 0x6c26f88ab0656 0xab66e68ae48073 0x20fc4828757121e)) (q (w 0x243c2a18ae486d3 0x162453a4469907e 0x11a4347866f120e 0x1f3c01983691202) (w 0xaac621881d0ffa 0x2434190831d060a 0x240c1aa838d071e 0x18a445580b510c6))))) (q (q (q (q (w 0x1f6439b85d90072 0x12b600d87e514b2 0x34c4483865b00e1 0x155e2ec81c50cde) (w 0x1f2c698824b0dfd 0x1a3c32a8a750cb6 0xd431785768ac7 0x155c35883050a5e)) (q (w 0x8c42f18a0d0bf2 0x22ac05a8ba90436 0x2b0401c832b0c52 0x22c3f28a590d6e) (w 0x199c69845578036 0x2b5c2ab457d8396 0x155e31485d90afa 0x15e2313c6fd16c5))) (q (q (w 0x2432279c46b09e6 0x155e25687810aae 0xbaa34ec2ab1dfd 0xaa4152862709e6) (w 0x20741908d7b1f46 0x243c23485fb0066 0x236443189030aae 0xe431488ab016a)) (q (w 0x1e0439b85d90036 0x2cd410342eb8fb2 0x22ac05a881d0642 0x20fa103c32b0116) (w 0x243c3148033055a 0x1f6439b85d9040e 0x1b5c41f4207921e 0x2bac486836b08aa)))) (q (q (q (w 0x81c3fe82ab071e 0x6c48280b5121e 0xbac48087b50e6e 0xc1456b8562840f) (w 0xaac1538391063a 0x22ac05a88631206 0x1cdc2ec80390c52 0x12b400d87e514b2)) (q (w 0xcc1b44207840e 0x18a44558321103a 0xda604f8292855b 0xa5c01c81d30656) (w 0x81c3fe82ad006a 0x6c05a82eb1202 0x6c26f87d90bb2 0xab61aa8758840f))) (q (q (w 0x8f41478297016a 0x242401c81d30116 0xb0a175c32b040e 0x26c40e381cb013a) (w 0x31946428ba900c2 0x8f414789770c52 0x242401c81d30116 0xe6175832b040e)) (q (w 0x191204ec23d154d 0x178c2fc8d610202 0x2072080c21b0462 0x186435282079c2e) (w 0x3b9c68c86450642 0x40468489f71cfe 0x22c48288ab016a 0x1adc56084df0e6e))))))))) (q (q (q (q (q (q (q (q (w 0x40601c890b0036 0xc8430c863d040d 0xe443338d610636 0x1cdc08082971cd2) (w 0x22c483858909be 0x242448288ab016a 0x19bc01c890b0036 0x242c045809d121a)) (q (w 0x145c384409d8072 0x18f45e9868d1202 0x1a6c2f782ef1682 0x4067348297120a) (w 0x1e7c103c30512c5 0x296418f8b870caa 0x1f9401a87df0f26 0x240c48485890d6e))) (q (q (w 0xb0e48380b510c6 0xa5c161823d0201 0x23aa161c90d1216 0x115422283f10ed2) (w 0x35e432480890bee 0x242c4fb8e7f0522 0xff44d542eb8072 0xb4c14981bd0d9a)) (q (w 0x7c0e981d90c06 0xb842d485e30caa 0x1e4c5608a590b4e 0x1adc3f285bb141a) (w 0x29a46bc8589171e 0x86c11e82311212 0x240c00d82c305d6 0x22c45588d910c6)))) (q (q (q (w 0x27448780391216 0xb0e48689ad120e 0x25ac475847b1201 0x1b443a684550762) (w 0x180c34986010c8e 0x16a42f181d90bf2 0x16ec3c98ac10b4e 0x242453485890d6e)) (q (w 0xbac10d823d0462 0x236443189030116 0xe448588ab016a 0x6c32e865f120e) (w 0x178a175c90f121a 0x1adc3ef8ac10d2a 0x86c11e89090b12 0x178a177c907016a))) (q (q (w 0xc7c34a85e11be2 0x1adc01a87df1582 0xbbc08089090b12 0x243400d82eb052e) (w 0x26b448382c30cbe 0x2d4481809d121e 0x242c04583391156 0x2a7204ec2750072)) (q (w 0x27604e810182da 0x1ab450686671219 0xdc401c890b0c1e 0x1bb20b6c08b141a) (w 0x2f7a161c649052e 0x207419084f1170e 0x15042a1883f0066 0x22ac46c88631206))))) (q (q (q (q (w 0x1abc604856e8067 0xbae487890d0cca 0x224405a829b0066 0x123448089050a46) (w 0x139429780391216 0xcc37682ea8067 0x241429184df0e6e 0x25b4272896b0a5e)) (q (w 0xe4485848d1202 0xce04e8455016a 0x1c541428add120d 0x24242fb8f870436) (w 0x1ff404788ff07f2 0x4a175c3f111d6 0x1b8414e82a71af6 0x12cc20a83d10e9a))) (q (q (w 0xbac480896b12da 0x23c21f8441075a 0x1c643ae80330ffa 0x260439b86e90f02) (w 0x240c47584df0e06 0x242c45580b511b2 0x40404e88910072 0x1bc4486401388aa)) (q (w 0x14dc487883f06ea 0x11ec48089050a6a 0x2d4045896b11fe 0x4c23d890108aa) (w 0x5b2009c0391216 0x278c4cd8239042a 0xe4485808b154e 0xec01840338202)))) (q (q (q (w 0xc4419080ff103a 0x35416989b10616 0xa6c14c87fd18d2 0x2240488093011e) (w 0x7d4170827f0b52 0x28340ee8715078e 0x173c51585c50b9a 0x242c45585bb121a)) (q (w 0x1c0c39287190072 0x224447586b70f26 0x8e41618031813a 0x242c045821b0482) (w 0x4c019890f0072 0x2a9402f80ce82db 0xa7432487fd0062 0xcc48786ed052e))) (q (q (w 0x2c5c009809d1122 0x5b42fb80391216 0xe0418540318202 0x10645ac86a10c9e) (w 0x9e461c843f0e96 0x1c0c39284df0fb2 0xec437689810eba 0xb842d585a90956)) (q (w 0x173450681dd0756 0x16ec48685cf1456 0x22ac46c88631206 0x1e4c01c890b120a) (w 0x243c04e88910d6e 0x192414b83e480bf 0x22ac05a803100be 0x4c4758033121e)))))) (q (q (q (q (q (w 0x1a6c01c890b162e 0x17bc2fc85f707e2 0x385a018c10102da 0x199c6b0842f0c7a) (w 0x27f454140339836 0xcc33087fd011e 0x243418d8321103a 0x241405a8297006a)) (q (w 0x28ac48640339216 0x192402fc5bb1dc6 0x242c455808b0066 0x1e4c48480130072) (w 0x224447580310d6e 0x17c4554033813a 0x1adc3c988910072 0xcc48782c3013a))) (q (q (w 0xe448580311212 0xb0c48540318026 0xce48780130072 0xc8432985171039) (w 0xcc30c8035121a 0xc448288ab016a 0x242c32482970c86 0x2432019c0130072)) (q (w 0xcc01c890b0b8a 0x27f404484508073 0x1ff202fc8911156 0xeb402f829d18b2) (w 0xc435b87930b56 0x22ac0ee80330b76 0x22440098039120e 0x1792009c01b013a)))) (q (q (q (w 0x21fc1a6403187f2 0xfe42964033869e 0x22a445b8039893a 0x280c350405f915a) (w 0x27610d8cc08117 0x40627384eb0e99 0x86c1a487451149 0x1f720b6c14906aa)) (q (w 0x11643a641f58eca 0x19bc45d42a788be 0x22b2170c8b50587 0x6c59542eb8e4e) (w 0x2c4639819085df 0x190410785d68657 0x14aa1e3c66f0b72 0xd743bd88bd1aea))) (q (q (w 0x5243a2816d1302 0x17a4452801b0436 0xc4568cd1047a 0xfc40158e4b135e) (w 0x64c058802d08a6 0x150c4b5416d8162 0x16dc63343e58d76 0x1ac62244458162)) (q (w 0x2c4228844f088a 0x31140338a1288b3 0x5b419580b1088a 0x108c627840e88d3) (w 0x2c422c846908a6 0x26ba195c16d0656 0x102c4fd8459961e 0x5b4058844508a6))))) (q (q (q (q (w 0x2c458744698656 0xcac234823f13f6 0x5b6058819102da 0xcae0a5835b0e89) (w 0x6c00987e900bd 0x2a342da86751542 0x64c0a48067052a 0x2c444fd816d0322)) (q (w 0xd6c4cc838e88d3 0x12b60a48837114a 0x17e44c08d030811 0xd2445b88ad0062) (w 0x6c0cc84ad12ee 0x6440a4816d1152 0x353414b8113102e 0x11a401582950436))) (q (q (w 0xaac3ef4409906e 0x1026204819288d3 0x674256c35b0eb1 0x27c3fa883709e7) (w 0x2944fd815f114a 0x22f22abc4090156 0x194445c84e5044e 0x22cc55b8f1917fa)) (q (w 0x89c31d8afc8ac7 0x15bc15588b88adf 0x2722b7c8b30cf6 0x17e445b85b787e2) (w 0x1a846b5852b0e8a 0x15bc45e853d06c2 0x1dec3ec86db0ac6 0x260426f87030eba)))) (q (q (q (w 0x22b40a488a9116a 0x229400d85570586 0x22441b816d02be 0x1fd405580a513f6) (w 0x2602161c409013e 0x26022abc3b51ee6 0x15be3b585638036 0x15bc26e849d1159)) (q (w 0x22ec33788b5076a 0x63c07f811b0026 0x2944fd816d1152 0xb0e16184090156) (w 0x10264598b011175 0x22e42e2c2ab1789 0x22cc0d18409161a 0x1fd42a788bd0a9a))) (q (q (w 0x63c6d088171cb6 0x602204c2c31426 0x10246308581085a 0x63c05589fb01be) (w 0xb0c0c88a131cb6 0xed41704409914a 0x1f92170c49d09ba 0x15bc17045e58036)) (q (w 0x3fc08f80130c03 0x5cc05588ad0326 0xb0c0b688a90812 0x1f943b382e08813) (w 0x3fc08d88ad0026 0x63c055801b13f6 0x10240ac8c6f1426 0xb0e0b688a90586))))))) (q (q (q (q (q (q (w 0x5b60b686011151 0x3e9a170c173031d 0x5240b988370a6e 0x18066d0818e8813) (w 0x64c0c780ab0811 0x6c456816d01fe 0x22b20b6c2c3115e 0x26dc3fa819f0582)) (q (w 0x5cc0c98dcb106e 0x9d44d4811719f6 0x4c16188af0036 0x180e67f82ee8813) (w 0x102440b8c7d0336 0x26e2161c2c3115e 0x10260c8818f0236 0x10240b982c3106d))) (q (q (w 0xb0e0b6801304ea 0xb0c204c0ab0e61 0x22a0b6c16d0026 0x19cc4a8408b86ba) (w 0x189e14b80348587 0x194e4a7853d1095 0x2a2a32fc6e30bcd 0xaf2330c7370e36)) (q (w 0x337215ec1c101e2 0x199e735847d0a26 0x199c34ac47d18b9 0x12dc1208bf28ccf) (w 0x1b7e337892a8d4b 0x2b047718b3916f5 0x22543f286b70fa6 0x24ac3398ab513ee)))) (q (q (q (w 0x24b436f89250b12 0xfc40e283730036 0x9841378267124e 0x894396861c8dc3) (w 0x2ad44fb82d1112a 0x24ac49285890ce6 0x74c5e083108dc7 0x5241d986ed851e)) (q (w 0x1c0c4d9810f0e4a 0x19dc457801b05a2 0x98437088c70dc6 0x249c0e2835504ce) (w 0x191473c46e187e2 0x2254771865f0b76 0x16242f387a30fa6 0xd0434886548dc7))) (q (q (w 0x3e3c46382d10cbe 0x1ea436d892d0dc6 0x16242f387a314b2 0x2bec19b86548d23) (w 0x1a444cb86b10cb6 0x179c3d18a59156a 0xfc410d826504c6 0x1b7c49285890dc2)) (q (w 0x1c947304263924e 0x1a4600d865e866f 0x2ea444a88c7044a 0x7140e5867313ee) (w 0x98c49589250b12 0x1b8449383f10dbe 0x381c15783b284c7 0x249c32f85e1044a))))) (q (q (q (q (w 0x2aa2371cb51159e 0x1b8c5a88b9b14fe 0x16241f882af0036 0xb44493866f124a) (w 0x72c3398ba9118e 0x24ac55a86e104be 0x1c444bc46e384c6 0x1b8c44a82250bce)) (q (w 0x2ea449288c70b12 0x24ac339866f156a 0x1b84131829704be 0x98e49381cb07e2) (w 0x1b860e58ab31751 0x1b7e2c486df1249 0x1b86133825f0dc1 0x2ad44808ed31221))) (q (q (w 0x1b7c53f892b0ce2 0x6c37088c716a2 0xb4461946df924e 0x6c5a846e1844a) (w 0x1954378ca7f0dc7 0x86c61946fd8cb6 0x24b437083b313ee 0x2ad416886730d5a)) (q (w 0x2b3c37146e18cde 0x9944fb88951ae6 0x162437e86e10bf2 0x19bc55a892505a2) (w 0x1b7c49581c50ce6 0x6c08746e1924e 0x27dc1688895021f 0x24ac339866f156a)))) (q (q (q (w 0x714370835504c2 0x23ba370c6df124e 0x159438a896f1306 0x86c118889503ba) (w 0x32d404489fc8dfb 0x23bc1d6844908a6 0x22540ee856512de 0x240400d86fd13ee)) (q (w 0x19bc3388ab5124a 0x231c49581c50ce6 0x249c13186df0dc2 0x1b7e1688b5e84c7) (w 0x260213fc29f04fd 0xacc64146b98d72 0x202c33987f48dc3 0x312410046fd8642))) (q (q (w 0x1c463088a468e13 0x1c6e4f182151335 0x8f4148820b12ed 0x1cb6272868c8523) (w 0x39ea398c0651e81 0x144c5b64769852e 0xdd45c2450d8a1a 0x1dde1208d068ee3)) (q (w 0x23aa3bcc2af1065 0x23b447b88f50e52 0x1e3e52289248f0f 0x123a3c8c29f15d5) (w 0x152c30f448f876a 0x1e562118a428c3f 0x212a3d1c0711231 0x3c0c494407180e2)))))) (q (q (q (q (q (w 0x195c24e87a28f4b 0x1c9c6cc88ec8f47 0x1f7a3d4c76b0f4f 0x1e9439347af92b2) (w 0x2b846ea89288f6f 0x1ef61b587ee8f77 0x1b5a3dfc23d0bdd 0x3e523e0c8a913e2)) (q (w 0x41c26d47c387ae 0xac54f47c589da 0x116605884588f8f 0x18ce4f8863316ed) (w 0x374c791823f146d 0x1a23edc0b10242 0x108c22840698006 0x1cbc47c442388a6))) (q (q (w 0x1f8e0a5891c8e5f 0x27642c087d113bd 0x246a3e8c47b1e92 0x1f9e4a589450e52) (w 0x342a3f5c2f505b9 0x365431188658396 0x173e2e786488c47 0x3a0243bcde30329)) (q (w 0xa7c774487f8b3e 0x25c04f82469123 0x22661d18d20912f 0x38ba44dc6bd1829) (w 0x153c2c0489d8d82 0x1c5e35f87169147 0x1d7a03ac6bb00e9 0x1b047d0475f8d7e)))) (q (q (q (w 0x22ae35f8f908d83 0x1892461c6731751 0x3d2457c46259e92 0x23a65088d4e91b3) (w 0x8b2482c39f1911 0xfa407e422d835e 0x143628a850c81fb 0x370a310c6230c41)) (q (w 0x1cbc76446238162 0x1aee35d8b528e5f 0x286a4a0c1170791 0x243524957872e) (w 0x1f0645987c08d4b 0xb8a4aecf2b1221 0x6c1c742e38342 0x24161d38904871f))) (q (q (w 0x3a42045c6bd0115 0x1b0c17146bd8d7e 0x1afe0898d2e85c7 0x7a605581e90519) (w 0x16a2146c0ff09b1 0x14e43a545a98b2a 0x1d247c545398a76 0x246c78c89168a77)) (q (w 0x3c623a4c8ff0ffe 0xa74400495f8eca 0x25ce3988cc092d3 0x1c1453f87a31471) (w 0x3bc429a881e8f47 0x133c2bc857709da 0x265679988c69307 0x20ca4cbcaa50521))))) (q (q (q (q (w 0x265c69f42f585ea 0x191c7708642932f 0x11de34d861108ee 0x247a34dcc130d55) (w 0x11dc5db49999b0a 0x266e35e895088ef 0x28ec41c836b11a9 0x1de615987789353)) (q (w 0x17da4d5c3b509ad 0x39aa2fbc5ed10fe 0x351423e869519ba 0x26b66b785ec90ff) (w 0x19124dbc47b1881 0x2c45558a091b66 0x17ac14383c69373 0xa542da85ee850f))) (q (q (w 0x2c244dc863f050e 0xa1e0588c710b62 0x1d3a1e3ceef11f1 0x209a2d8c4c312c2) (w 0x26ac26c88b5020e 0x210c0ce88008e9f 0x118c46849b99d72 0xace15985ce9383)) (q (w 0x10122e7c03b027d 0x10f44e3c415072a 0x15e422e853e9393 0x934116453f8aea) (w 0x15e61a1834100a6 0x51a0b8c3d502e1 0x3fc5b049cb8996 0x2c1457e8e6c93b3)))) (q (q (q (w 0xa8475149db972a 0x19042e949e7811e 0x9ac35845d387ce 0x7342e549e984ce) (w 0x172e4f4854b0a8e 0x7142e585d30b05 0x52c1a888ce8b97 0x12742c745d38292)) (q (w 0x23b4460883d1152 0xb445318cbe8b1f 0x203c4208837020e 0x27ae40788370642) (w 0x6642c18d4b0fd9 0x27ac1ad84f30fbe 0x153c197868d0cb6 0x3012197c01b0a8e))) (q (q (w 0xc6c4f749eb9b1e 0x7340e5829713d6 0x27a42a585470a9e 0x172c197801b06b6) (w 0x72c0e281cd13d2 0xb44382432f852e 0xcbc4208837093a 0x1ab432d89e90a9e)) (q (w 0x19cc00d826704d6 0xfe42f985d2865f 0x172e294852707e2 0x21922e9c8651071) (w 0x21542c749eb84be 0x7345a887750b96 0x27ac356865b0a5e 0x153c13585d3093a)))))))) (q (q (q (q (q (q (w 0x19cc133825f13d2 0x2194462458f8036 0x97c19786730b1e 0xcbc3398012865f) (w 0x163e00d8034865f 0x35aa197c671065d 0xd6c42545cb8fd2 0x1fa61fc843e8ba7)) (q (w 0xbe60a282f9027d 0x27a62a7884713bd 0x1d124f5c35b1079 0x2ab465f49ef844a) (w 0x27f653f89c5144e 0x14ea4ffc321103d 0x119c3544a038eca 0x187c0e68c0e8d53))) (q (q (w 0x1f9e3f3890a9437 0x2ac250fc29f0c6d 0x1a6e34d81cb1436 0x18dc22a8c350b05) (w 0x29343f386950ba2 0x19e43f286b714b2 0xd341628afb0036 0x17e4132837306a2)) (q (w 0x2c022e8c69b0cee 0x275c34d4a1b839a 0x17446868a1b039a 0x174630f83730396) (w 0x17444ebc6731831 0x72c3398d0c8ba3 0x1bf43f64a2986e6 0x23b47d388ea8dfb)))) (q (q (q (w 0x250c0ef888a9457 0x14ac141893310f2 0x29ec14f8b2d1ad6 0x1dec38c846708be) (w 0x260438183b31406 0x64c04481490036 0x3e9c48d445f8cf2 0xa3c515845f1216)) (q (w 0x6c33c83150626 0xd440a4834d0a5e 0xdcc514826b04ca 0x19dc2e889d70d36) (w 0x277c0978b2084cb 0x186c50d832f0a8e 0x73434d82651bd2 0x160a132c3730c3e))) (q (q (w 0x24aa135cd710bae 0x24aa189c8fb1336 0x684416880b0eae 0xc5649e8199033a) (w 0x117e49581a91015 0x25b46d785371d05 0x270c36545d19656 0x1a6e18e831f1326)) (q (w 0x264e11180910e29 0x32524cdc1091c61 0x1782285c50b0a22 0x1c42209c4130836) (w 0x2a4c1c4441b874a 0x2a3c5ef43898756 0x6844104511905a 0x6644214711901e))))) (q (q (q (q (w 0x23324e1c711034e 0x22da4ebc8cf0b12 0xbc1224a1b9a6e 0xbe058829518ce) (w 0x1c0a122c22512f1 0x30b42c04a298036 0x33ec08882549457 0x9566e58e5b18c6)) (q (w 0x1f942ef87d31c4d 0xed43b284430e2a 0x183c5e88bb6945b 0x14c1dc87429467) (w 0xf3c25184991bc2 0x16246b584430826 0x1d6c1fc87e9179e 0x26043bd86b71582))) (q (q (w 0x11f423d8ae68827 0x3ec17e81848e87 0x25b217ec00900ee 0x33d20d2c465034a) (w 0x12ec09f4a37823a 0x249c3c78c988977 0x1c8c17a4a3b9252 0x244c6f3890285eb)) (q (w 0x2d42481c5990b26 0x1ca440347a38f46 0x29163ff8a43900a 0xdf24acc9590069) (w 0x124c49640d381a6 0x2a1a1bec8c71252 0x130425d4a47804a 0x292e0018e448977)))) (q (q (q (w 0xefe1df803f07dd 0x2a600180a9173d 0x160c6a48431093d 0x25ac317808a87df) (w 0x71c57a4431978a 0x46408e878892d7 0x298e78e85ee94bf 0x29a62c08e750afd)) (q (w 0x29ae08f811b0f31 0x29b60ab81550f31 0x1e6253dcef31249 0x115456f4a878ce6) (w 0x44c52e818a952f 0x172c477418b8156 0x193c61945cb924e 0x38b456085fb0bc6))) (q (q (w 0x2e72327c35d0dd6 0xc7c20c864f07ae 0x29343d98a2f0c6a 0x12e4381873f1c5a) (w 0x17ec045835d0dd6 0x135c33a86d287af 0x136a326c76b0c9a 0x12943668441002a)) (q (w 0x2ce428f80dd0802 0x16f44a3864d0cb2 0x22043a683d307b2 0x1dac3ae893b11ce) (w 0x29fc7168ac11302 0x12e4314898b16a2 0x17ec045835d0dd6 0x1d843a888d30452)))))) (q (w 0x1df42c48dd081bb 0x2b0431880dd0736 0x17ec621808b1c5a 0x220415281bd11a6) (w 0x6ec93b0552 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(9,14362787926),(13,129),(23,8634112168222034092202),(24,4722852930459380867114),(25,8633923006042299809964),(26,70372502667296),(27,2028404386284037923462673126735878),(28,12765628834200756543514),(47,104580717400733504317603866),(52,1035945575932190859),(54,74962256289190918019350625),(55,16616688715103144019930474951534026758),(56,111834272093205015187308572),(57,1032474637155697984122497769489),(58,12987070831177367224352),(63,9335043388333347782801),(69,68726725247035),(70,12322888955985366491143),(76,136351992471686),(78,1062978720112394283),(84,8486434621845811880075),(90,14362001441),(94,1085497266461343889),(95,1103501218134016168),(96,626472923923402158253572481212),(98,114910240563337),(99,66498631664601462463430801),(105,76170001332538897415151752),(110,337591015072053962297689648183480328478747),(117,74961887142624318423302241),(119,85772108693537),(120,92918531571846),(123,9335043392731394293913),(126,63173790476715710720688274),(128,123314123386405015691821122),(130,72543814313632103021019278),(135,481918149437308975),(151,1085492869623087313),(152,10335953035),(168,163425615864559321056148537350),(174,1058449279075721355),(180,11745239063),(182,12215246902),(184,25942769225122153660669548427196984680334556897306),(185,819741454247182390),(189,66800826086393288456257672),(196,68010047157495888950247560),(197,837765748428578951),(210,4722803380417313579025),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,15101264077),(224,95117554827398),(225,99515601338502),(232,194620672491619),(241,10847144907794660253719),(242,411078048925822023393198867443441444667426),(244,792729753094529159),(250,38689574294820702671994959),(251,467997858884264306003884032134),(252,1035927981128999046),(255,589390329183402363656569190938310137233422),(256,1139547611097399374),(259,7302553856236453104770742550421544),(263,128104850071694),(267,837755302798901281),(268,32040297801453765893636102),(275,1139543212178546904),(277,10994520702001000833034),(278,262473513392659557448776220682),(279,10994736881380184383498),(281,792729753295634571),(282,72846451628415734097707150),(289,616564870211096046638890344652),(290,91277847448039477437923375),(291,1053937981860438154),(292,1053944578930204810),(298,132502896451729),(300,132506252083345),(302,564566249851293671611146838159),(305,128657894252640),(306,1139534413333717165),(309,1117024664621424808),(312,130302598029450),(317,3288653839),(319,1360149213027319846),(323,8892389116447922110639),(326,1540314091594899538),(328,1058448728514699406),(339,123314603015258981840576578),(342,12683968544),(345,1121528812326477993),(350,8855234388181939994758),(351,9187577554574280925337),(352,4722803382066648186909),(353,16107626608),(359,247614909629780805311978291224),(363,8412557571359201657000),(366,100067639189650),(367,56221839838157080735432850),(368,819741453911638070),(369,279804675603064522010156875805),(372,9187505493132288057501),(373,12618392649933865271318),(375,53332488683552),(376,1085492869622636697),(378,1139531664017686696),(380,972877035583225992),(382,544757696146978173362172469387),(383,1139547061341618381),(393,9150666047629633978400),(394,139104864182301),(403,74955503988154381854113816),(405,576510784042254365),(407,9335174021313803460781),(409,968374536943911051),(410,128649773473882),(411,1950160347436867622),(436,96768768655505),(438,2515266397298923014271456770277404),(446,76171182081785596146475040),(452,75264524628591471295561904),(455,175925887369248),(462,14794739153262386675778),(473,1425454),(478,117570471080877648846643206),(479,70125667467950870095929479),(480,7933036814229268979851),(483,8855473096552094556231),(484,65289927305010855409795206),(491,174245343343131867210388476601327115698210),(493,1139543212648267957),(496,1049465171377447046),(498,563003285104230429),(502,1085494517749383337),(503,8412728721887192031373),(507,145657470238016244339653328211612732047366),(513,262473514573408822846990909467),(514,454634856505781752285016908601761049657410),(516,14429839495),(521,21269818405432119328085758242747334670),(525,75264524660125465249964237),(526,114852675792881974466011165),(528,12282175630),(529,113813212414094),(536,38690238422646651359813664),(537,118207634554904),(542,1504246261309063238),(543,1504246261309063182),(544,1504246261309030414),(545,1504245711217672206),(546,7637848362908904669318),(549,11745337483),(556,13892968595),(557,9335174032310597427345),(559,136354475409441),(564,576522878737186833),(567,6125867125761287662362824324538382),(569,1058459725644046478),(571,76473450479740095229968564),(578,139103322177693),(579,1558296054712688666),(583,12618036867212570648598),(585,563012079788089376),(586,2028466291749516073564784185065478),(591,1026944424662892697),(596,14832787606),(598,32438814507037),(603,129205167079563),(605,959382729375531144),(607,9335169510015715664027),(610,76473745654651475627057297),(619,1540279456911474758),(620,1540279456911474710),(622,1540278906820018198),(623,3383424),(632,123314123386405014953541657),(633,32438814482449),(634,1121528812594897041),(637,1026944424864284817),(642,1121521666105204940),(643,968384431072116872),(645,75264303267669734277693647),(646,9335110972568892022937),(647,72846193157824270782791822),(648,11807033183451094679607),(651,1121521666105114777),(654,9150593986187239162008),(656,1139547610761928917),(657,1085492868750647441),(659,1558296054712647754),(660,1558296054712647706),(661,1558296054712582170),(662,1558295504352788506),(668,122407429003680743806222365),(669,100953940049993599566864398),(671,67797767510161627584789409332214644768),(674,2515266406971510306941989988876316),(680,1139536064882999453),(683,4722830402015615115286),(685,1116979029049745542),(686,58491143595836943550005854831098126368),(687,12987016787981905813536),(688,827014676888993628745944915982),(689,428),(690,38689574294818503111663663),(694,139103322112205),(695,343),(697,12987084341976316444752),(698,12987084341976316444704),(699,12987084341976316379168),(700,52174349017582079009859655311515041832),(701,2031845),(702,9335174029561348718773),(709,1917155),(710,1859799),(711,3758489632),(722,76473708756678421285077169),(724,1612345298226266150),(728,8892375604000712237256),(729,128106460790951),(731,1062978720111353899),(736,1621353597059530792),(737,1621357445551554600),(738,563012079787966481),(739,9298244509318174605513),(740,8117274542246364078220),(741,579423645832091459789945266202),(743,7969682573058819367047),(744,62265435742893121473282080),(745,1053928081825701947),(746,623996742093032377856596467912),(747,1117024664621293736),(749,1032480683002443312213669929042),(754,420),(762,1062978719843696715),(763,1058470170803470504),(768,84672664125494),(769,6715051740376267489309),(772,277331515939561726010775109666),(773,307042076882487431396084695084),(774,13429788193594314162220),(782,11585037196439035723823),(783,1139534414541709485),(784,8855504637148823773366),(785,70730646913613844569997446),(786,9298244509318241820880),(787,97315369451552),(793,4766935778193287541307972288364679),(797,1139547061341659341),(805,114363102052491),(807,563012083009413162),(808,940939013525417482114432458781),(809,9298212941231439978587),(815,576519582752784426),(816,1445687919737495574),(817,1675407238955171892),(819,1026944423991386257),(821,1117027413601517748),(822,136355885252788),(830,9335137998015013953709),(832,576522881690370096),(834,1121528814205796553),(836,1080966172666945587),(837,463901001410535438),(840,58830449360938),(842,123708951314577),(845,7870322672225898957079418149060642),(846,13577366650333239713809),(849,1558357077608030234),(850,1058448728984338571),(851,76473450479740094089068732),(852,13577380161132188786705),(858,15772459210),(859,3473536),(860,28723617905),(861,563003285641101341),(862,508960090113040416),(863,96217603448967),(864,11806479219253095694365),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14315123789751604543522),(870,14942159955973048975366),(871,126458200187019),(872,15089887040847405711394),(873,14362820694),(874,3449143),(875,1121521666642018461),(876,96722330548270654896406560),(877,3547451),(878,104581381609634144050708506),(879,576493191587774490),(880,1085494515534741673),(881,416),(882,3186959),(885,563013732679901244),(886,93698245062271110415310898),(887,3186967),(888,371),(889,3186971),(892,3514653),(893,14499591230488700059682),(894,83572547854352),(895,14794739135668052885538),(896,70372771168288),(897,3539072),(898,70376529477682),(899,10884029392041627942946),(900,76473745654670720771915854),(903,37783101309053563100700689),(904,1008892088638775320),(905,1139536065151565969),(906,4722830383870988599310),(907,12987016787981905428497),(908,3547439),(909,1139543212648169641),(910,4026990624),(911,123708951339183),(912,6369444191570174142607773384761394),(913,16980418780),(914,3547447),(915,1540281106246066198),(916,13651072556336153288754),(917,32340979549718945017839630),(918,1121530463204606041),(919,940910601039015841510602686524),(920,14027415695),(921,1135020366264647741),(922,80273610948709),(924,1134992876326314011),(925,1932092074401251350),(926,62126165450784),(927,3547457),(928,3187043),(929,1013424829015400495),(930,576493741612023834),(931,14647165200672710262850),(932,827016490278277024780626026510),(933,14942313105852063088706),(934,15052993570294320398402),(935,846820506821127387566534443087),(937,53332488618016),(938,309519165923762285324668370958),(939,1139536065151049873),(940,4026925088),(941,3481935),(942,3514703),(943,12987016787981637378080),(945,6369256018637028016050670523506715),(946,2744448),(947,3449175),(948,9335137998015349202993),(949,3514711),(950,413),(952,139100771729565),(953,9335174030110702182621),(954,3416411),(955,129205234262155),(956,8892357563211104788655),(957,3514715),(958,1630361895557636173),(959,1035908187906162790),(961,3514721),(962,1080944184179867760),(963,111834272426525270594928690),(964,702641815480746012),(967,1053968771675086944),(968,13577366650333239574575),(969,3481959),(970,129206643695786),(972,136349240868998),(973,1053922586415644778),(976,14429937811),(977,8634112124786894889010),(978,8855446079355061403737),(979,12618608887587232473110),(980,15828342356412694454294),(983,8855220860889174868000),(985,1441220604195176496),(987,6937178363375470057013415110172694),(988,139104597278781),(989,1080987069696835665),(990,702640715096104976),(991,1062978719843836079),(992,75263934260707022521090102),(993,31738066265497961972989986),(994,12618009843414642122777),(995,13892903047),(996,563003285842886688),(1000,139104395993295),(1001,3449191),(1002,8634008574435555172495),(1003,1008892084880908347),(1005,1058459724167897239),(1006,100949254004974105169363023),(1007,70372771102752),(1008,136351858475181),(1009,136343401504795),(1010,3440768),(1011,111834493805477350249201714),(1012,12322906976431257542670),(1013,1139531664219070610),(1016,129207784521837),(1017,86321730314382),(1033,684627416971264024),(1049,1026919683100868776),(1050,12282183827),(1065,1540281106246066246),(1066,1139547610225057999),(1068,6715303969448559853622),(1070,837749804301860922),(1072,927821796849270862),(1074,1139513522277163178),(1076,80273610948698),(1078,1008886590141939808),(1080,11806492700365767835677),(1081,7822338331537795268742),(1083,846779544618819726),(1085,7896026202252887867535),(1087,9298185957573605425297),(1089,8633918497494601515146),(1091,1135006073687965820),(1093,247615513981987629636415406086),(1095,1139547610225058000),(1096,8855491099951259574315),(1097,9187505493132019638479),(1099,1053936882281488527),(1100,1121528813467541680),(1101,1441220604195176480),(1102,1441214007192444960),(1103,9187582063123053093072),(1104,824256598410469415),(1105,139103322112157),(1109,15200626076826045120544),(1121,1121499673859096746),(1132,9150670557827942711496),(1140,1139540462124204220),(1153,24832032869),(1154,1117025214175879373),(1176,1035926881885814886),(1184,65289927305010855409819782),(1195,247614305056154502556540813318),(1196,8855220860889174835232),(1197,100949475365906288218857546),(1198,579423645832217560579511377967),(1199,38689795655747387625971726),(1200,125359158403281),(1201,108816532138533191453835302),(1202,68722698223645),(1203,65289816381322892860866696),(1204,1008885487811043375),(1205,131953543487632),(1206,576514084523606048),(1207,576519583088295974),(1208,1026940026280878283),(1209,8707921675161204768911),(1210,563012083009781840),(1211,1058448728514674830),(1212,11142297321521979711530),(1213,309519165923712734181814820878),(1214,1441214006924009504),(1215,1080949679992873053),(1216,3506304),(1217,871585955591930147659150131232),(1218,1080949679992578107),(1219,13892788359),(1220,113811266068646),(1221,136355549028477),(1222,11142315338119512449038),(1223,1013423728900579470),(1224,1116993323439104134),(1225,38689426612764127604891659),(1226,1008908581313396769),(1227,8670987641421523443881),(1228,1135035757279961163),(1229,11437373171306787553299),(1230,1139543212648317130),(1231,123709018415257),(1232,132506252411087),(1233,14429667481),(1234,14429659278),(1235,576493741612089370),(1236,138550948626493),(1237,12618036865563303231567),(1238,8707921672962987114634),(1239,13892968602),(1240,963850593868234838),(1241,576493741612130330),(1242,1013428123927216264),(1243,1085491219147350155),(1244,123155772473377),(1245,108807456308920429287432232),(1246,9187577554574884929689),(1247,132506252411081),(1248,8855274878243026100282),(1249,123155772538913),(1250,3416379),(1251,454634856505789181738788928763192979030086),(1252,55497419007054343473973257905663180870),(1253,8154433775209471484040),(1254,123709622509772),(1255,1134987379708313724),(1256,837755852756664378),(1257,27203930336646697224339496),(1258,9335079445721964486863),(1259,1053968769124950074),(1260,680113916235669554),(1261,1026944424528289937),(1262,1139536065151492249),(1263,1139536065151606984),(1264,12322888959833724805134),(1265,1139543212648169648),(1266,132506252443793),(1267,279805581928444819058503049233),(1268,1139534415615557660),(1269,927827290380279867),(1270,3481903),(1271,4722848401019082498074),(1272,1026944424327389391),(1273,8486511180284925698087),(1274,1121522215793639576),(1275,8486322025807343861928),(1276,316941969755201819257287737366),(1277,819735405792378934),(1278,1032518465439075042392178876442),(1279,83568923975735),(1280,1396148323769171990),(1281,70730646913570407484874766),(1282,13892796555),(1283,13893066891),(1284,113811266068650),(1285,102814740168794),(1286,963869287847886934),(1287,14315123807345938333762),(1288,16980418748),(1289,11745312907),(1290,10336018579),(1291,12550611091),(1292,1058448728581857446),(1293,1053968768856514614),(1294,1008919575892967457),(1295,13577380161132188794927),(1296,113811198787734),(1297,129204361674891),(1298,1085491220087177392),(1299,1414163272303042586),(1300,432),(1301,1026944424058880157),(1302,316944992623153177490748727310),(1304,79171347496993),(1305,9335137998015014084814),(1306,8892393620597372199057),(1307,113811735658631),(1308,126450683011155),(1309,896344759624742164817232265290),(1310,1035930179346415677),(1311,1117007068609249389),(1312,1135035759427665981),(1313,916146359717779701518425276432),(1314,111834272426486779701772304),(1315,114363102060679),(1316,9335169526511208620205),(1317,8634008573885799587975),(1318,3481969),(1319,138553498763357),(1320,1135039063399211180),(1321,1080987070167130256),(1322,1040445877024571527),(1323,11806492698715896414225),(1324,3449203),(1325,8634008580482332213386),(1326,102265051635847),(1327,824244503850336284),(1328,1035927975893524519),(1329,9298240006267967348906),(1330,10537320595),(1331,1062978719843991756),(1332,1026944424864243865),(1333,136353871487114),(1334,136349979205766),(1335,1008892086827352125),(1336,76473708761182573218447534),(1337,1117016417008984216),(1338,13726043990878331502642),(1339,2170465435547780508135207559380998),(1340,837748151007264784),(1341,8486511163792654278743),(1342,8892375592454631850127),(1343,3416435),(1344,1053965467771551777),(1345,835670),(1346,61479310086317331555417466732972146722),(1347,100615112966278),(1348,8633913992245169733770),(1349,1396148323836420118),(1350,8486322025257252348046),(1351,136349642858551),(1352,1117021362932006955),(1353,1085492868750647503),(1354,85772108251169),(1355,132498466873425),(1356,63145347830456800377835441619514777626),(1357,13208332681418425950255),(1358,1884387),(1359,13892763783),(1360,129207784136843),(1361,72846488503903778604712080),(1362,129207784038539),(1363,1139543212648317098),(1365,1058448728581857422),(1370,15033172022),(1371,16710811702),(1372,1666385743700254775),(1373,2040035),(1374,1859767),(1375,626470506366937860168507170961),(1376,3481963),(1378,103915594293390),(1379,96218677321870),(1380,12987016787981636993041),(1382,8633913992245169840270),(1383,3416427),(1384,8633913996085943459883),(1385,132505044328583),(1386,1163291),(1388,307042983687456028022492430370),(1389,13429788193594314154028),(1393,1085491220020134095),(1395,131951059410991),(1396,113810661916807),(1398,14429905050),(1399,11476779147),(1400,1026942225639629000),(1403,123709555384531),(1407,12550643862),(1408,1121521666642092236),(1409,1026942225639661710),(1410,1026944424528707788),(1411,1053965468308422689),(1412,113813011087535),(1413,5387097863744825597977),(1417,15101296841),(1418,139104060383445),(1420,15975555966604409176111),(1425,138553499295945),(1427,2028466290842674116885172300431366),(1428,123709823754385),(1429,576514084792107040),(1430,576511335945879578),(1431,74962034905761082764812440),(1432,563003285842837578),(1434,1441220603993653277),(1435,916185040805901156987932467227),(1436,13356005721448725102666),(1437,10067550355),(1439,1135007165749616694),(1440,134702725243050),(1441,1049465169229701254),(1443,900821639964467334),(1444,1139539913509298381),(1445,13892763793),(1446,86321730297995),(1447,13577312604388730871887),(1448,3408000),(1454,15101239504),(1456,576491542320398358),(1458,114363102478471),(1459,9298244509316563935374),(1461,1085491219147604103),(1463,8486466158589753508040),(1464,13577312604388260962351),(1468,13318999609771288756258),(1472,11806425144171730042905),(1476,13355827335),(1477,16617114724944771795730637837180223498),(1479,576519583088328746),(1480,8117522241875204046988),(1481,123155504037921),(1483,1053937981860438159),(1484,53330273763357),(1488,59485224696296469153607600217912557602),(1490,1228827),(1492,846779546498138282),(1493,9298240006267967611082),(1495,16617195862012337906097615151594356742),(1496,2028466291749552967052931537059858),(1497,8264843986837359870045),(1499,9335137998015013961932),(1501,14429593735),(1503,2535581007851665260734022372622370),(1504,1261591),(1505,221207),(1506,68723436552224),(1509,66498742345067553988214924),(1511,4722848418613416312911),(1516,1121521666641600657),(1517,1139547061006074073),(1518,12618036867212637823055),(1520,132506990485703),(1521,132506990485680),(1522,103375480398456633684475911),(1523,1504253408134668358),(1524,8296332496021207130562548075782162),(1526,76473192009122789901680778),(1527,132506990739537),(1528,103916064104594),(1530,842273197286178962),(1531,1139543212648243401),(1533,1085492869623152852),(1534,4722830403664949731407),(1535,76171182131347189529133243),(1536,1085492869623152855),(1537,16617195862012337906097615703833329682),(1538,65289816507438526236926088),(1539,24830951459),(1541,1261583),(1542,1139544862318362829),(1544,12987070831177098764368),(1547,1441220604195110944),(1549,1139547609687875765),(1550,247605539200129040543652315146),(1551,70376529608786),(1554,1139539913106366621),(1555,2150183023526277184971203076702218),(1557,13892796561),(1558,1026944424931295389),(1559,11806492700365566509081),(1561,68723436568618),(1562,8486479672687237652682),(1563,8670987639222433071242),(1564,14905419600110645796898),(1565,14429692051),(1567,1121523865061097589),(1568,114363102224523),(1569,15089945614031377539106),(1572,9335137998015148269772),(1574,13624287371),(1576,9298244509318241714379),(1577,13208332681419164295238),(1578,13355924648406880313355),(1579,102816485294234),(1580,114363102445713),(1581,114363102011463),(1583,819754099772031030),(1584,66498447057536491931697290),(1585,132502896590993),(1587,8486322025257252274310),(1588,29922832695026112912244742),(1589,7416487435122425118868),(1590,896312544523829383),(1591,12550643854),(1592,114363102445743),(1593,842273196279382070),(1594,1058470171071824010),(1595,123709823770769),(1596,990894734506696851),(1597,1080947483117223969),(1600,990895282651816076),(1602,103366643761299),(1603,1139543210836074669),(1605,96218677100583),(1607,1085481323207401670),(1608,134702389682322),(1609,163425616307353245215308726278),(1611,1950085030084952078),(1613,1135011021960085660),(1615,98416425255046),(1617,3367548648892260790728930442054176270729756678),(1618,842273197621723275),(1619,788210208669253766),(1620,118207634554970),(1621,127007553347719),(1622,1396148323836420134),(1623,83569394008097),(1624,1121521666642116753),(1625,9335079445721964486801),(1627,100615448510488),(1628,69518621698681120282239015),(1629,2089335797133173826439968242941962),(1631,13651113082135461191735),(1633,11031603344631304355874),(1635,576487143736950822),(1636,11806479189566281744401),(1638,9187564041576979865757),(1639,777520038636113978410867761199),(1640,1053956125547159690),(1641,100615448510550),(1642,963870386017198219),(1643,6641602578040591900730),(1647,1026944424595808413),(1648,123708548259985),(1649,84122774093914),(1650,11208343687),(1651,1228815),(1654,8412728729037709107342),(1655,15772434571),(1656,13892796551),(1658,113809789468807),(1659,8264798946442770391065),(1660,11745280135),(1661,11745304711),(1662,102816149790859),(1664,56826413423925238221193362),(1666,842269349062525062),(1670,1139547061005811892),(1671,102814606057614),(1672,99517547561103),(1673,846779546565034131),(1674,12282183833),(1675,138548934877277),(1677,842269349196808334),(1678,1008891537675518010),(1679,14429905038),(1682,12322906976431257542726),(1684,69519950030899164897984651),(1685,1013422628717961364),(1686,96217066496016),(1688,9335151511563211866284),(1689,1135030815652741276),(1690,56826413423925238221193367),(1692,1139513522210095274),(1694,995390085313699978),(1695,8670987641421523443850),(1696,1058470170803527855),(1697,138553297805468),(1698,138553566240924),(1699,1040445325188653191),(1700,1026944424863801489),(1701,1026944424327389329),(1702,96768768532615),(1706,8633913992795529773222),(1707,7969898747490334834833),(1710,4722848418062922276878),(1711,96768768688143),(1712,1139547610761617589),(1713,8892357587952868196564),(1714,1139544862318485692),(1717,12765628834750780792858),(1718,11142189231282564972561),(1719,121509860958346),(1721,13355929156955920621615),(1723,1013423729169260689),(1724,9298280541963685331113),(1725,53330005327897),(1726,8855378519866314449039),(1727,1117015863091470423),(1728,1080981022584717456),(1729,1117015867252736089),(1731,7896134288640320413774),(1732,8634085116382599127127),(1733,96768768655499),(1734,557138306461838821665126088838),(1736,132506252288153),(1737,1053956125748215946),(1739,842274297670394003),(1740,12618608822715979259926),(1741,8855364996965891448886),(1744,84122774093878),(1745,1121528814205788361),(1746,10268844167),(1747,100949106403997718168330257),(1748,6715177846115918069792),(1749,1612347497450889254),(1750,9298086833846011830353),(1751,7600761199081552486428),(1752,871585959134056316423593795616),(1754,1121521666642018508),(1755,108202698242195238399959087),(1756,114912791191690),(1759,12282208403),(1760,579425459516324627911827079302),(1762,70730646913613844503167147),(1763,96768768565387),(1764,100616790794378),(1765,11745280145),(1767,76473450479738993033724076),(1769,824254949210833034),(1772,136351522848936),(1773,8671005660219421343883),(1774,100615649910926),(1775,12618581870388051640342),(1776,13355924648408021327914),(1777,103366643605651),(1778,1139543211641249949),(1780,1139547061341356205),(1781,8412728729038313152669),(1782,136349911851101),(1783,247606446115881703097323814922),(1785,9298001285247925452954),(1786,1058449279075877039),(1787,188030850195478),(1789,846779546699481258),(1790,8670987630975357599883),(1791,9298240006267967250602),(1792,1139513522210095258),(1793,118211392782471),(1794,14429650968),(1797,810742502202212376),(1798,1053941280395296874),(1799,846779546028318867),(1800,1026919682631098536),(1802,8486430115490425069607),(1804,126451018653786),(1805,1008919573410086987),(1809,70729023428980979902242951),(1810,810742502202146832),(1811,108202661326189092844003375),(1812,1117019163639275559),(1813,1085495067438088337),(1817,1121528813870096557),(1819,1080977166776877137),(1821,1080965627274182828),(1824,72543223806133316550246540),(1828,38689205287875036433350678),(1830,12322861933837510909966),(1831,12617998493),(1832,747805852612901954708832616486),(1834,846779546430816403),(1835,113812004118673),(1836,10537345171),(1837,11745312913),(1838,1914089222441812010),(1839,932341891634380939),(1841,10537279627),(1842,576491541783379985),(1843,563012083009732650),(1845,123709555335313),(1847,1026944424595398801),(1851,702640713217318928),(1854,86321931640974),(1855,8597218666330316988586),(1858,819738704729284624),(1859,1121528813669064924),(1861,136351656902713),(1862,62126433886240),(1863,129207985717422),(1865,38688541083473598684069905),(1866,1139543211641364653),(1867,136349105922095),(1868,96723215802819613026541600),(1869,1134986277444886544),(1870,1135039057962598461),(1874,927827290380263451),(1875,4722803382066446860314),(1876,792357796324418884868403224608),(1877,76472970648196653763477643),(1878,15369371760),(1881,76473450479738993235148974),(1882,626468388938715869480406302854),(1884,85771571437601),(1885,109412398870107956041179215),(1886,815235655328219274),(1887,563003285842878538),(1888,995412625906122888),(1889,13208332681419566997542),(1890,84672462856327),(1891,84672664182919),(1894,810742502202245148),(1895,623965910684152492540360851488),(1896,1008919576698273825),(1897,13651032017342168522807),(1898,13651612981694099316791),(1899,94902890714780953148211239),(1900,9298244509318241558704),(1901,122407096840672632358789126),(1902,932341339932147846),(1903,9335174030110903509197),(1905,13208350699117684908079),(1906,1117021362930966571),(1910,1080947480969617441),(1914,9298240005716868702286),(1915,8855139800492855271457),(1916,8671005666816961405067),(1918,1058470170803527819),(1922,13892821131),(1923,12282110087),(1924,10537320587),(1925,1117005966949605391),(1926,113809789468811),(1927,8264848490437457002592),(1928,9150598488137800417432),(1929,13893034119),(1930,123709555286161),(1931,837755300987248698),(1933,827018908129880225243500044335),(1935,1035913683047768091),(1936,842273747645841542),(1939,584378731421040985658298343599),(1940,136345952165917),(1942,100949475365906288218857486),(1943,12550791307),(1944,788210208736026657),(1946,16980074653),(1947,113809789468817),(1948,6936818045460759527558),(1949,842258351462817825),(1950,102814740168732),(1951,1080966725309087856),(1953,1139543212648112304),(1954,13355924651156800397354),(1955,79170877267997),(1956,16175112400),(1957,842273747041992855),(1958,85768417263649),(1959,11806492730052850417711),(1960,85771570913305),(1962,9335079445721964552407),(1963,96723215973969597569564704),(1965,968376734692081697),(1967,8486322008206566809616),(1968,118210050629785),(1969,123709488234649),(1971,8855473083357954695207),(1972,596757829582516449792287637680),(1975,96768432914478),(1976,792726998207307791),(1984,1085495618402189489),(1986,12323069112615382417487),(1990,500916914047718826033879856722011572469794),(1993,106390194929469433955590176),(1994,31738066224965565326655522),(1995,4624936612328326437093035213947016),(1997,990878239617589387),(1999,4722848400468722704410),(2003,576511335945920538),(2004,1558295504688332826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d41538a0911f5 0x86c1688a2701ba 0xa7c3278c430766 0x239c44083d7052e) (w 0x262c38186db1276 0xd7437584b90c52 0x234c4a685fb0116 0xc345e189a681bb)) (q (w 0x1c9406e831d058e 0xd74314898b0e06 0xed436940dd91a6 0x7c44a3867912de) (w 0x253400d828f03a6 0x86c14b8a0911f6 0x52437641f19522 0x1c0c39288bb052e))) (q (q (w 0xa3e3f1884e8453 0x2a440a48e5b1015 0x68c088882c858f 0x2943cc87df031e) (w 0x8a21cdc1910156 0x6c163839b03e2 0xcfc0a48a910436 0x37d20f8c8d3067a)) (q (w 0x8a611e8a631bfe 0x25b4298845d0e99 0x1e0c7c984f11656 0xc9401a42c79302) (w 0x28942c040358536 0x1c0437c81708737 0x150c4c086bb07ca 0xac012897687af)))) (q (q (q (w 0x10067a186a68057 0x1296118826510c9 0x10f2266c6690999 0x134c22044db8a3e) (w 0xb02318c6bd08c6 0x1ac52d42c18342 0x1ac6c9464d88a6 0x1142327c3cb0d8e)) (q (w 0x278a2d9c2930b66 0x16cc32444018802 0x9c5a18a7c8b67 0x9e50c8aab1a82) (w 0x236231ec63d1cfd 0x263230cc39f0c32 0x126c32c466995ce 0x1eb43628747059a))) (q (q (w 0x18b43068ad90f56 0x14400c8257040a 0x36ac1428cc707a6 0x1adc3c987030e32) (w 0x197c20b8b5114fe 0x140441642cd8b12 0x18363b28d248937 0x63c031812117e9)) (q (w 0xaac3f646a78322 0x6c74587008d77 0x1bb62c48eba8dd7 0x183c5fb8b150a35) (w 0x1d863ba86e28ea3 0x1b6c39047659ad6 0x6da390c2d10e4a 0x11023d5c15702aa))))) (q (q (q (q (w 0x149c5938093076e 0x13ac2b884e70ad6 0x14c42998a0e8ae3 0x136e26d85728a67) (w 0x2eec7318c3b1025 0x1c4424e881d0f5b 0xbf47cd47df9726 0x7fc1c2874485fb)) (q (w 0x1f8e0488223029e 0x1dac3bd857109b1 0x204c4c080d50eba 0x64440e80ff0136) (w 0x208c40887ad031e 0x15ca40ace5b102a 0x1b142998527086e 0x136426b801d075e))) (q (q (w 0x1d743b5877b0ae2 0x137c4c087e30f02 0x20521d7c6c30e06 0x207221bce630d86) (w 0x15ac3d68193051a 0x1b0c4c08b2d0ed6 0x55c0aa88130136 0x1c443ef84370292)) (q (w 0x2cb2146cb931042 0xebe36183af029a 0x204c01686a308a5 0x64c0a48155103a) (w 0x1dec7318c2b0f5a 0xa3440d80a11302 0x2e4c41087110d86 0x3f221bc81f051b)))) (q (q (q (w 0x279c47744df8226 0x249445788011252 0x22e2299c7bb112a 0x27e22b5c82b020e) (w 0x24722b8c3b508ca 0x15d22b9c4dd093a 0x377a361cac91cee 0x4a381c821020e)) (q (w 0x8c0234711893a 0x11e271814318d6 0x113a0a1c4d50025 0x1c9c48e47ad88f6) (w 0x191c5f188e88fbf 0x223c6598cb08fc7 0x207652c8a84902b 0xd7e1af82cb0685))) (q (q (w 0x4a44ac52f13f9 0x236627285010e4e 0x31dc1d383a90ab1 0x2c4563497590fe) (w 0x262e0af89ae9303 0x2b1472f80af0381 0x315c1a88dd904ce 0xa52057c98b1302)) (q (w 0x2bc05880990f8e 0x25346ae891c815f 0x4740ca47c78036 0xd440028bf10156) (w 0x260464287989303 0x104c3bc8d5e9317 0x239c376869312a2 0x195449e88811276)))))) (q (q (q (q (q (w 0x178416287e514b2 0x1adc560858907f2 0x343c74546938036 0xc5420987010112) (w 0xdd4355884f0a5e 0x17842fc869312aa 0x220449d88e707f2 0x1e6416c82db11f6)) (q (w 0x2b044c583551302 0x162432a865b0d6e 0x2bc3f28a59128e 0x253448e801b058a) (w 0x1c0654e80af1a7e 0x2a944cb82350451 0x24f44aa8693129a 0x2be48e80af11f6))) (q (q (w 0x253439483331219 0x2bc75581e71bfa 0x24f448e87e514b2 0xb146528c57153a) (w 0x2be00d8701128e 0xee43a38c530c19 0x197c1158c930e16 0x6c3f287d307f2)) (q (w 0x2be057835283cf 0x315c1a883731bb1 0x247424e8a828457 0x376211ac0af0b46) (w 0x8f462b82911a36 0x197e64f818e8667 0x8f419983530156 0x262199c333014a)))) (q (q (q (w 0xcce19986938156 0xc422a8467147d 0x6c4a6891d0f8e 0x224144821b11f6) (w 0x27c40583330162 0x171c5158dec8e03 0x24ac370822b12aa 0x1154233846512a2)) (q (w 0x247411a87c7179e 0x24f40448701015e 0x2c447d8693129a 0x6c04f880b0666) (w 0x5fc69e8c78815f 0x72c0ad836f01ea 0x8ae083843681eb 0x1a0211ac01b1e9d))) (q (q (w 0x2ec421f45c78036 0xb4418e85788d03 0x44c0e045798406 0x1b8600d89d88d27) (w 0x1c067af808f1c29 0xe2a1c8c01b0721 0x6c2ba438b8036 0x18de00d86368aeb)) (q (w 0x18d2350c01b0d41 0x6c2bb46358036 0x1a7e00d869e8aef 0x18e21c6c01b0719) (w 0x6c5b046398036 0x1ade00d86b68e17 0x19423a3c01b179d 0x6c5fe46518036))))) (q (q (q (q (w 0x260600d8c2e8fcb 0x25ba4b6c01b12d9 0x6c60f496f8036 0x265e00d89a69317) (w 0x2e3a4d3c01b1531 0x6c66349d98036 0x279e00d8a5693c7 0x1d124fcc01b1d4d)) (q (w 0x6c74947458036 0x282600d8e4893fb 0x15922aec01b0ab9 0x6c4d945658036) (w 0x286600d8db09367 0x176a20ec01b0839 0x6c73245db8036 0x1b600d806c944b))) (q (q (w 0x1c52075c01b01d5 0x6c7ab47158036 0x28be00d8b2c9457 0x3e9a51fc01b1f25) (w 0x6c7c64a578036 0x7fe00d81fe94fb 0x1b7a237c01b08dd 0x6c43846df8036)) (q (w 0x2a4600d8e9890e3 0xc22abc01b0aad 0x6c0fa40318036 0x260e00d898283eb) (w 0x257a382c01b0e09 0x6c754495f8036 0x280e00d8a029533 0x1eba2e8c01b0ba1)))) (q (q (q (w 0x6c19547af8036 0x11a600d84688657 0x3e7a354c01b0d51 0x6c29f4aa58036) (w 0x264e00d89928a7f 0xd2313c01b0c4d 0x6c4f740358036 0x172e00d85ca93df)) (q (w 0x104a4acc01b12b1 0x6c21844138036 0x28b600d8a2c8863 0xb1a3d1c01b0f45) (w 0x6c50f42c78036 0x69600d81a4943f 0xb021ebc01b07ad 0x6c16642c18036))) (q (q (w 0x183600d860c859b 0x15c226dc01b09b5 0x6c36145718036 0x170412889788037) (w 0xf643a5879d037a 0x27b450f8639083e 0x24ec4738881149a 0x2614468441f853e)) (q (w 0x1e6c112885c8b83 0x64c0448061050a 0x1db439b46c3831e 0x2840aa89b88f3b) (w 0x17924c2c193031e 0x3ca44954a4d8daa 0x28ee70d8a3a9553 0x1d92555c5350ea5))))))) (q (q (q (q (q (q (w 0x19c404c47658a7a 0x6dc5fa4aad8812 0x1e842048303155a 0x2ac6190871c955f) (w 0x2abc3d0867913f5 0x2ab450944098812 0x293418844098812 0xd844d38344955b)) (q (w 0x319a1a2c14b0a7a 0x8fe00180a5047e 0x163a1b0c4550aed 0xb4438549a79d16) (w 0x1adc2c48e5c955f 0x2b0e47a88f71567 0x2b040188e190bc5 0xc8454540318d6e))) (q (q (w 0x233c4b788cc958b 0x187417687049593 0x187651486db0596 0x1f0e31b87c30c69) (w 0x233c4668ee31149 0xa360d3828c9597 0x3c3a56bcbbb10d9 0x1f2c53a4add9776)) (q (w 0x231c35e88c095bf 0xb445524ae191a2 0xb866d082e095cb 0x180a575c14b14ad) (w 0x22bc0cd860389ca 0x20dc28488170a02 0x6843014af39176 0xe7c28e4603906e)))) (q (q (q (w 0x2bd635e88b88a3b 0x205c57cc7570fe9 0x2bee4598199033a 0x109c35484491151) (w 0x2f6c45c85f90856 0x1d5c4ef87f50c76 0x22cc28a8513093e 0x214c1d6876d0f6a)) (q (w 0x4c27285630ed6 0x2bcc30188af115a 0x286c32d898a884f 0x3b7c240871b181a) (w 0x276445b44818a96 0x185410d80510f86 0x1ac45d486cd0bf2 0xd9c03781bd0176))) (q (q (w 0x1d64191812b06aa 0x120445c82ab0b1e 0x187c60d8c5f03f6 0x22c445d8b010a96) (w 0x127445988a710ae 0x2bec3b687b50dd2 0x180c4578853003a 0x109c40b8103106e)) (q (w 0x22b42b1876b0e4e 0x146579801309ca 0xc94093806f02dd 0xd6c0a588711302) (w 0x215c4588051114a 0x1db437b8737114e 0x22bc429801d15f6 0x205c08188370c06))))) (q (q (q (q (w 0x158c3b58727084e 0x2bcc00984e5115a 0x3a344f288b880a3 0x1be575835b0a5e) (w 0x64c0c7809b18e5 0x372c1d9806f114a 0x2bec07f80510fea 0x13942b1876b0e4e)) (q (w 0x180c45788ad0026 0xbaa028c83715e6 0x4c2b1876b09ca 0x2e9452b406f95e6) (w 0x3fc456853d0177 0x14445e883700de 0x22ea037caf30026 0x10b45c841278a2a))) (q (q (w 0x30c042412b8756 0x60c0c6826d00b2 0x2a7c45440598302 0x5240b98fa9175e) (w 0x7407f810300b2 0x1dac3bd84d709b2 0x131c0098563093a 0x22c41d284ab09f2)) (q (w 0x22b440b84e510ae 0x1660378581024e 0x4c042c56f0e4d 0x17b2081c0ff023e) (w 0x19bc45a416f8b1a 0x5bc009851b0fca 0xecc150872b116e 0x25c40c980890156)))) (q (q (q (w 0x1fd458983ab0856 0x22a45fd88b909f6 0x5242c0805913e2 0x5cc0818159114a) (w 0x1bc4598127115a 0x1acc59f410389ca 0xd546958bcb0602 0x49c0ac88a50206)) (q (w 0x1641d5842d0856 0x1bc2c08b131166 0x2c4c2c080590256 0x166093806f1166) (w 0x1644b086d71175 0x1aca02cc06f1166 0xac41b44103913e 0x38c4b3412783d6))) (q (q (w 0xf741f4850709c6 0x258424289df0a8e 0x66c45740e3822e 0x22cc2a889df106e) (w 0x1fd40288f148257 0x22bc2a78837032e 0x4ae40b812b034e 0x6840ce8af9115d)) (q (w 0x9b609581819166 0x20dc2a781a9115d 0x3cc4fd42a184da 0x3682158cb4d1aae) (w 0x154415882eb9cc6 0x5dc6ab42b19166 0x15441588ec70226 0x26c0bd42b19166)))))) (q (q (q (q (q (w 0x1dc6d0417b9d8e 0x1802192c18d0196 0x5ec0b98325012e 0x154402182b112c2) (w 0x20dc15087f51166 0x27ea095c12b04da 0x25c04d81730b92 0x5ca061c1910186)) (q (w 0x30e061817b9b4a 0x4f43578211017d 0x5d40bc8da10b9e 0x32c192807702e6) (w 0xb8205fc0c301a2 0x2fe05f80970136 0x5cc03f80f718bd 0x1fe05f803b0082))) (q (q (w 0x60441b40bf8256 0x14438940bf817e 0x22cc41b819b115e 0x1212061c0bf102e) (w 0x69c07bc8af00b2 0x2fe06180bf102e 0x2fc3fa81a901ed 0x22bc028857e8187)) (q (w 0x1fd40618837033e 0xe2a028c12b017e 0x3e5c39b80bf852e 0x4e409d83ef0eda) (w 0x22cc6a48961026e 0x1e741c540c38636 0xdac18d829701ef 0x4ae41b8051117a)))) (q (q (q (w 0x25c064805b0261 0x34cc6a48ec11b42 0x66440b88b30186 0x1fd402888bd06d6) (w 0x20dc0d088af033a 0x52452b405b8256 0x25040c680130257 0xec02080c5026a)) (q (w 0x160c69984bd00b6 0x14bc670836b0186 0x21fc45e88ad1a92 0x1fd40288199102e) (w 0x20dc0d088af033a 0x4ac0c8405b9166 0x2d744a080c50026 0x14bc67084c3097a))) (q (q (w 0x14443f88ad1a92 0x10445981a1115e 0x205c0ce87f50076 0x34ca061c8370332) (w 0x68445780c300b2 0x4f2061c051106e 0x26c6d089fb1676 0x1fd40cc8817012e)) (q (w 0x30c02d8837033a 0x25844e58d4a826b 0x4ec1f780ca8277 0x352402d80c3026a) (w 0x67445788170fea 0x22cc41b81a10332 0x30e6d0813c80b7 0x4d602d817b0321))))) (q (q (q (q (w 0x4ee04b809b13f5 0x5d609a813d81e6 0x4f409a80970185 0x38ea061c05b026a) (w 0x4f606480cb0a46 0x5fc12e82f701a5 0x4dc57f8155031a 0x16c02888b30272)) (q (w 0x99c06340d38186 0x324065813d12c2 0xe940698dcb0276 0x4e409b805b1166) (w 0x145c45d40c38186 0x30e45980c3018f 0x22cc0618081018d 0xbac02d408180b6))) (q (q (w 0x30c0ba813e8187 0x2852040c05b0102 0xec02d813b02e6 0x15fa040c1350102) (w 0x30e0d488af00b2 0x572063c0810fea 0x1ecc1c588a506aa 0x1d5445b876d0e6e)) (q (w 0xc6c2258889011e 0x115445481471b42 0xfa445682ab027e 0x22e4289899f08ea) (w 0x6a445782f1185a 0x16c02888bd1166 0x31e06380810fea 0x261c0b98a0513f5)))) (q (q (q (w 0x63c0bb80c28193 0x31c04087f51b42 0x1ed435440c380b6 0x1942f9876d0bf2) (w 0x22b43aa88b700c6 0xbc42c188b908aa 0x22cc0d4829d115e 0x1fd40478051117a)) (q (w 0x4cc22588890102 0x55c0c880c7031e 0x32445480c300b6 0x20602d80c701e6) (w 0x1fd2061c75b0d6d 0x16c4598e6f0346 0x16e02c8081102e 0x205c02d81a7115d))) (q (q (w 0x164737405b8102 0x23c4af40819166 0x1f0445c88b51112 0x333455b866f02da) (w 0x22ec02c857f0a92 0x20645980810fea 0x337a063c31b0b1d 0xd02064c6d71126)) (q (w 0x186c34240d383e2 0xecc047868a8267 0x28d209ac297055e 0xc5442741378916) (w 0x4ee1bc8de88273 0xdcc686413d8272 0x152c1d5415d8396 0x5de0ce800e82eb)))))))) (q (q (q (q (q (q (q (w 0x25c03c8aef04e5 0x231a03cc61b056e 0xeba0bcc8390342 0x20c4422883b093a) (w 0x1d8a0bdcf4d0342 0xb444d98eb3021e 0x28a436d8179153a 0xd544dc8c630766)) (q (w 0xdcc13083791c66 0x1dcc743417f827a 0x4f40e6817f0303 0x285c6d281c082ff) (w 0x67e33880128337 0xc0c297895d02f6 0x116c359417b9da2 0xecc0cd817902f6))) (q (q (w 0x2f44e1825500f2 0x7344dc82b70802 0x1e630d813d02fe 0x186c26285cd026d) (w 0x4de67d83b2817b 0x5240ab8aa50382 0x2a8a0bdcc81030a 0x5ec13480830712)) (q (w 0x1acc61286651502 0x20e05e861b039a 0x67a0bdcda31545 0x1ab432d8705093a) (w 0xc0c0d487f705a2 0x2f45188f350c36 0x61609e807902fe 0x249438286750e21)))) (q (q (q (w 0x1ab432d817b026a 0x154c2a885170402 0x231c5c982d10106 0x3cd40c288011222) (w 0x7341818079017a 0x60409e861b02fe 0x358a03cc1cd027a 0x1acc332812f0206)) (q (w 0xde430d81cd0a9e 0x73409985508107 0x1f740cf40bd9bca 0x1d6c4888927124a) (w 0x2a7451986b70ea6 0x19bc10084350a5e 0x1e418180bd08aa 0x1c0a05ecde50106))) (q (q (w 0x4c2f282ef0ece 0x2f427285050a2e 0x20c6f2852f0aa6 0x4ec03c81cd0606) (w 0x2f618e836c8107 0x1d4c081caa9109d 0x4ce1ad89b2825f 0x1f2c3cf820714e9)) (q (w 0xc7418f86ff0da2 0x1c741aa87e28277 0x232442d813b0c4e 0x186c125868f0c52) (w 0x179452c87d300f2 0x5ee14d8ba0827b 0x8c44fb417f83ba 0x16a40bf4181838a))))) (q (q (q (q (w 0x189c0c083b303ba 0x92c18186290b1e 0x16a20bfc5e50fa6 0xb240bf813b060a) (w 0x1ab432d86550362 0x1a3c314813d06e6 0x1f4c03c861b0496 0x1c2209ec5e514b2)) (q (w 0x73433e8bb7086a 0x1a1c6d185b082ff 0x73410088f7030b 0x4d4403419b8c36) (w 0x66c30d87e309ea 0xdcc35886ad0cca 0x186c09e858913ae 0x1c7209aca9d02fe))) (q (q (w 0x574469413d86aa 0x28e4541419b8c36 0x23d2103c9170e8e 0x14bc1038201030a) (w 0x250c1b986b10d5a 0x66c0bf8135119a 0x4d654e861b039a 0x61678f81331091)) (q (w 0x244c55383350275 0xd040a581af0436 0x18a41ad8871144e 0x2a7403c824b0d1e) (w 0x28a436d873f05a2 0x6142f28a590fa6 0x212a0cdc083026a 0x5fc03842078b12)))) (q (q (q (w 0x186c3568de90cb6 0x2a9c103813a80e3 0x1c41aa82610e3a 0x6140cd8831108a) (w 0xb442f287d314b2 0x1a3c3148a9d026a 0x1c604180790496 0x24aa041c66f1bd1)) (q (w 0x1aac2a3852f0ea6 0x19543ca865b0756 0x179452c85870b16 0x2a9c0f8413588aa) (w 0x289c1a08be3026a 0x38cc1338261190e 0xce4168808306aa 0x1c403c861b039a))) (q (q (w 0x5744698a290db6 0x1c630d80710cde 0x132c0a08b471d81 0xc7c14d838a80f3) (w 0xb4c1a68a7706aa 0x20e10d82c50592 0xc7418f84a314ed 0x234c041830b0cb2)) (q (w 0x165411283930772 0x3b8c0ee8de10b5a 0x28a4392873f0b12 0x2b042f28a590fa6) (w 0x78c18540838d6e 0x4b40424135861a 0x377a096ca8b13fe 0x2934096415d834e)))))) (q (q (q (q (q (w 0x23ba096c0b50456 0x5240a68c2b1806 0x1dec26e85290a4e 0x158c490886b0ed6) (w 0x13a4488849d1726 0x2d421b84ed09de 0x5720bfc54f0a5e 0x153c21b817f0ade)) (q (w 0x1f9433b892482bb 0x24445c98b4b11de 0x57407f8129034e 0x10dc4ca812d00b6) (w 0x4a679a854f016a 0x2b5a096c6e11699 0xc84168812d1876 0x19e402d412d834e))) (q (q (w 0x3cd44ca812d02bb 0x153c09484371726 0x20940cc88468253 0x270c6da8138825b) (w 0x270c0968d4b025a 0x270c2a3854b01de 0x2e5c0c841298252 0x58465284b717ea)) (q (w 0x267c26f80f0825b 0x5fe2a381c902ea 0x616712819d1d99 0x58468a82dd0259) (w 0x26e40948a1702fe 0x18dc468412d830a 0x1db438587b505a2 0x288c2fc83b315ce)))) (q (q (q (w 0x3f20cdcd310d5a 0x1154004819b01fe 0x6240c7419b86f6 0x66c0bf81e38222) (w 0x83419680510cda 0x3014096831b0652 0x144c4cf8d91008a 0x4a40c281c902ea)) (q (w 0x3632022c9b90a8e 0x4b60e382fb0602 0x44c09682bf0271 0x267c1f383e905f2) (w 0x151c0e781750a26 0x11609489b9008a 0x219407e82370d25 0x267c0e58265142e))) (q (q (w 0x72c0f181c0825b 0x66e00284de82ff 0x23440ea8a7d0469 0xc3c6fb89031976) (w 0x6c416482d105a6 0x1c943da876b14b2 0x158c2f2870b0e7e 0x78e5738a290eda)) (q (w 0x78c1d980a50465 0x45402887e1065e 0x2402580fd01fe 0xc6c096819b02fe) (w 0x115407183e9180a 0xf34289899f1b22 0x72c0e6824b02ea 0x26e42a38129008a))))) (q (q (q (q (w 0x202c0ce884e808b 0x132c02285588097 0x14542bf81bf0282 0x1dfa028c9b90096) (w 0x1446d280990cde 0x285c0c980610636 0x25b2028c18f02b2 0x22bc272805b08aa)) (q (w 0x16c6d440e380b2 0x16445784e501fb 0x2f7424b8544825b 0x229c45888b50e9e) (w 0x594272845d0cde 0x106402c88af00de 0x22cc28280130a2e 0x22b462d885282eb))) (q (q (w 0x22cc282801301c6 0x1d9c09681751152 0x22bc177896d0bca 0x5fe02d84e500b2) (w 0x262a0cdc8b30485 0x1fd20f1c4970972 0x16c4b6846d02fe 0x5fe02c88af09ca)) (q (w 0x5fc45c8c490335 0x22f40ba88a90cde 0xbbc07188b3025a 0x22bc272805b12da) (w 0x22ec2f2876700b2 0x5d679a806e81c7 0x195c4cb82ed0cc5 0x4340bfc2d5029a)))) (q (q (q (w 0x1d2c50787cd0dde 0x214c298801d079e 0x25b41778085093a 0x22b42f28a590ece) (w 0x14640928175114a 0x229c45884e50026 0xe7c02c88af00b6 0x38c45e8411074a)) (q (w 0x1bc2a9807e821b 0x1fe07180590a3a 0x1fd423682ff1171 0x16c272896d00fe) (w 0x1bc2a98059115e 0x22f4086867101c6 0x3f44574059825a 0x53c36f406f917a))) (q (q (w 0x86c645830a80ff 0x1b5451386df0706 0xb4437189c50bca 0x2ac798886c81c7) (w 0x2bd445740fd814a 0x2472086c05b1152 0x1bc0838125810a 0x4c6c1806f905a)) (q (w 0x231c0838a8a825b 0x5846524175915e 0x3c0d4886c8337 0x81e1ac8a8483e3) (w 0xa5201dc03b0289 0x23ba106c0ab03e6 0xc8451242119b0e 0x321414588768467))))))) (q (q (q (q (q (q (w 0xdc46ec424382be 0x7cc0cd81b50486 0x97633b866f03d6 0x974337833312ed) (w 0x1e6c1fc886084c3 0x57c50582679f52 0x1692134c7610292 0x9aa136ca110a1e)) (q (w 0x3bc4e185b9056a 0x9b4089802d038e 0x64c0ac834904d2 0x162c33b819b0322) (w 0x2472136c293052a 0x1e6435f81490072 0x1b8c4d387751a1e 0x66c13688fb129a))) (q (q (w 0x9840578293052e 0x19dc009825d0cde 0x190410a85d68073 0x85665583c50b72) (w 0x33441d6856f0ae5 0x34140af819501fe 0xa541498039042a 0x974130858b015e)) (q (w 0x19dc009819b0cde 0x7cc10a40398766 0x162c22c8edd1a8e 0x66e33b819b0cde) (w 0x11142da82870451 0x2c411e8977041a 0x158a0cdc19b0cee 0x116476e42158e76)))) (q (q (q (w 0x97633780ae8453 0x44c0c881610385 0x1d6474580511a1e 0x834653405181ee) (w 0x6440af81610692 0x1cfc025838e84c3 0x7ac14982971452 0x49e6ec8c6f024e)) (q (w 0x33f40f982690321 0x168c02882970526 0x90c10681b480a3 0x9a611e89770eee) (w 0x4c0cd8051024d 0x6d2028c26104d2 0x49e79781f30486 0x4920cdcd0f1d79))) (q (q (w 0x8ec009819b1b06 0x3e04135419b852a 0x13942b983ad0b72 0x4c2f28767024a) (w 0x71c134858b0336 0x49c0c980ff0526 0xdac6378846824f 0x3c20cdc8870016)) (q (w 0x8ec0c98de3005a 0x7ac1078ac70b72 0x162c02881270336 0xe412e826104d2) (w 0x295c34b87048073 0x146168849d1366 0x15425a83d107ed 0x21426e85270bb6))))) (q (q (q (q (w 0x24d448a849d14ae 0x78446583b30f7e 0xc3c54582d303ba 0x167c2c8859b0e16) (w 0x1c9444388df10de 0x1dd42f287671452 0x7340e481cf0dc6 0x3140c441278a5e)) (q (w 0x3fc0c78193018b 0x27d42c1857f024e 0x22cc33880131262 0x1674346831b0ce6) (w 0x7240e7866f0b42 0x225c0c84127839a 0x335c35a804517ea 0x149c4fa83f10e3a))) (q (q (w 0x1b8c0a488cb0eea 0x245424e8a5715d6 0x27a42a783550a5e 0xc6c09386ad0e46) (w 0x7241d181cf0d1a 0x167c2ce81cd0b42 0x49e33986710026 0x41c0cdc0851229)) (q (w 0x49c2728515104a 0x19c433980131166 0x7ae20483b2824f 0x3a3a093c1271279) (w 0xe9c2cd8a67135e 0x5f44d741f38b3e 0x1ab40e681cf06f6 0x83e391859f0b42)))) (q (q (q (w 0x396c0448e4d1005 0x83c47983f90322 0x1adc3ad81271246 0x5f448a81f3126a) (w 0x1ab40e681cf06f6 0x83e391859f0b42 0x263414b829f1d59 0x83c1d981910112)) (q (w 0x7cc49a8a290e32 0x73c465837b02fa 0x167c2d086ad039a 0xc6c396417d8e46) (w 0xd542ce871d05de 0x211c0d087230a5e 0x167c2d086ad06ea 0x15ec0be81271246))) (q (q (w 0x7ce2fd8ab282fb 0x17dc1f88ebf1229 0x221c09389230b36 0x7340e481cf02fa) (w 0x248c5558914841f 0x7340be8887024e 0x23ca121c1c9039e 0x2ce41f8846316de)) (q (w 0x24e410789350b12 0x221c09389230746 0x1b8c5678a0d1262 0x7340e481cf02fa) (w 0x90c22a8f4908aa 0x5f649e866f0ce2 0x36947318e5910e5 0x6840d488471c4a)))))) (q (q (q (q (q (w 0x7340e483a3039e 0x49c49183a9074e 0x13b40cd417d82fa 0x22cc0be8825020e) (w 0x24f43388673141a 0x248c0e681c9039e 0x396c1d94127824e 0x18da0cdc14902fb)) (q (w 0x1d5a0e4c46d0556 0x1cf446841cd824e 0x20dc29b8716839f 0x22bc45c87f5115a) (w 0x90e09389da841f 0x278c5148701192d 0x98609383aa84bb 0x277a134c12713b9))) (q (q (w 0x49c4f8426b824e 0x9ce0938b0084db 0x32143c127093d 0x49c003400d824e) (w 0xa2e0938c48800f 0x2fea150c1271801 0x49c4b042b1824e 0xafe093888e856f)) (q (w 0x2c0a170c1270a2d 0x49c41942ed824e 0xbee0938d4a85ef 0x2a4a180c1271ac5) (w 0x49c5784305824e 0xb5e09382d6861b 0xba2192c127157d 0x49c36b42e9824e)))) (q (q (q (w 0xcb60938e108653 0x37aa197c1271ea9 0x49c6164333824e 0x2e093800a866b) (w 0x39ba1b4c1270e25 0x49c113437b824e 0xbc609382f0844f 0x3021d1c1271609)) (q (w 0x49c38440c1824e 0xe9e0938854874b 0x14321d4c1270c65 0x49c1c443ab824e) (w 0xebe09385b08713 0x2f621dcc1270a15 0x49c3bc43cf824e 0xf9e093841a87bb))) (q (q (w 0x33b21f7c12708ed 0x49c33343f7824e 0x106e0938a688823 0x2052213c1271d0d) (w 0x49c6da442d824e 0x10060938400888b 0x275222dc1271999 0x49c0644475824e)) (q (w 0x49e34084408193 0x305a23bc66f11cd 0x12061ae889b0af2 0x1bc41cb83991571) (w 0xd54727883a8917 0x1fe42c780f7033a 0x18f43248297056a 0x122c45f823d0f7e))))) (q (q (q (q (w 0x125e23b8a9d0606 0x10f2245c48b117d 0x18fc01388d70186 0x2a741ca83930f7e) (w 0xc0c24b848b08aa 0x1e4c35b402788ee 0x22340ee85ad0917 0x23841cc8393004e)) (q (w 0x19c46fb402788ee 0x1f4c2d68307092f 0xe641c988e70bca 0x15bc24fc47711c2) (w 0x2a5c2f04027804e 0x1d6c56085a7087a 0xe4c2f286b70fa6 0x11dc4708399072a))) (q (q (w 0xe4225cc02711c6 0x1cfc3b3849f0352 0x1fe432282971452 0x190c23d88dd08fe) (w 0x17943e985a70b76 0x2b042f085f90726 0x9c47183990d6e 0x235c1ca847711c2)) (q (w 0xe4c54d40278972 0x19bc47044778732 0x239c2f287d308ee 0x93c6134477911a) (w 0x239c1848496893f 0x1f4c52c85ad0cb2 0xe641c985e50ece 0x37da1ccc8e1072e)))) (q (q (q (w 0x236a0b4c47702d2 0x3fc51081490a5a 0x11dc1cb83951bee 0x19d42b1877b0ed6) (w 0x19d40b443978732 0x235c21e84670ff2 0x23941ca8393072e 0x1dac3ae8399004e)) (q (w 0x19cc47340278ac6 0x3952013c027114e 0x315c005416986de 0x8f611e82911a36) (w 0x95c14f829b15b1 0xdbe59489cc8523 0x279a1c9c19910e1 0x14dc71b43958346))) (q (q (w 0x25421cbc2ef12da 0xe663b68737113a 0x1adc4f68e290505 0x31bc4274477853e) (w 0x255424986c111a6 0x107a24bce8b039a 0xc4c231855f0966 0x22ec18f84971256)) (q (w 0x11dc044808f1016 0x1e0c35b873d05ce 0xe643b687370ac6 0x244362441f91f6) (w 0x2542048c0270126 0x28cc1ed4093883e 0x107e1208aa687b7 0x110c29683bd0edd))))))))) (q (q (q (q (q (q (q (q (w 0xef60138b2709ee 0x6b40d98ec310e9 0x11de53d89068887 0x2e2a1edc3db07dd) (w 0xb5c69c43ef804e 0x1e940d24007800e 0x21c20d2c82b1252 0x73405942d78cc2)) (q (w 0x125e004800504d2 0x1b225cc5130669 0x295c48544bd8cee 0x28540a4891b0cf2) (w 0xcac04e8a028987 0x140c22a87310856 0x19dc2bf85811afa 0x9a424b8b1311f2))) (q (q (w 0x130c297853d12a6 0x12f449481930112 0x2344088891b0ce6 0x55442680051e7e) (w 0x1d74093409d942a 0xf8c271442b8ac6 0xf8e28189b51282 0x246a24bc5c11365)) (q (w 0x125c45c44c394ae 0x3cfc0aa88d1013a 0x2760028a150292 0x125e4bf8ef70ae9) (w 0xb5a1cac3210729 0x22e440481970642 0xb5e3388950832f 0x65a1c9c3210725)))) (q (q (q (w 0x242c426856b1696 0x27441582c305ae 0xa5c4c4419794ca 0x31ec1ca83910766) (w 0xc3c0e98c2b1012 0x125a262c82b0642 0x131224bc9290f4a 0x1cdc07280ff013a)) (q (w 0x22e451487250eda 0x1eda0cbc1970232 0x242c2b585630ed6 0xf3c4a844c58606) (w 0x27461d891b098a 0x135e042891a898b 0x254421584550651 0x64404484d709d2))) (q (q (w 0x15ac2628809034a 0x21f406a8c3b1216 0x246c04e882b126e 0xc0c0aa819711f2) (w 0x65c6df88b8832f 0x1db439b8392832f 0x65c426809d1056 0x23420cbc2c31172)) (q (w 0x25fa0d2c1970f42 0x1f2417789530ee2 0x234448d82db1dda 0x6943d28929032e) (w 0x15ac04242db813a 0x69448587a505b6 0x22e20d2c09d1236 0xd3c1aa8ab10586))))) (q (q (q (q (w 0x23440af809d1056 0x24002865f032e 0x6640cb88d102be 0xb0e426809d1056) (w 0x1154174812711f1 0x13a44a885830afe 0x21f406a808509ca 0x274415891b126e)) (q (w 0x242c637808901fe 0x158c3ae8aff0236 0x65c46881a50586 0x65e25c841a813b) (w 0x160c2bf854904d9 0xe8a0cbc197034b 0x9c53b42c38ada 0x6013800085b7))) (q (q (w 0xe72174c0270d99 0x9c3a54393804e 0x106e013874c873b 0x1b22215c0270d89) (w 0x9c5f444b9804e 0x10160138404898b 0x32ea26bc027177d 0x9c65144dd804e)) (q (w 0xde013803689bf 0x3b6a27ac0270c15 0x9c0a844f7804e 0xb8e01382e282a3) (w 0x7fa278c02709e1 0x9c16741ff804e 0x4060138100859f 0x14e2153c027054d)))) (q (q (q (w 0x9c0b844fb804e 0x1416013853e82e3 0xb1a209c0270825 0x9c1eb42c7804e) (w 0xb3601382cc87af 0xa32013c02703cd 0x2407a41e78ace 0xa3633883b881eb)) (q (w 0x35521dcc45b084d 0x1c0c480445b9c46 0xe620480388a0f 0xa0216ac2d51549) (w 0x7e2285c38f067a 0xaac40541c5838a 0xa746b6450d8eb2 0x122e2458daa8a1f))) (q (q (w 0xecc1f88d411331 0x2a740618da7087a 0x243c1da85a308ca 0xe4c3e5817e8a27) (w 0x13ac27384d1098a 0x17944b6810114b2 0x30c21e891f07e6 0x221449f851311aa)) (q (w 0x5fe48783b508ca 0x125420285d91331 0x854046843d17ce 0x15c427380c30ea6) (w 0x24fc1da817f1412 0x236232890f110a 0x134c2628be70201 0x55c4d440c38212)))))) (q (q (q (q (q (w 0x47467c417f82c2 0x10161fe8c548727 0x12561a080530685 0xd643c98a590275) (w 0x1adc2f2858f0b12 0x24dc4a58bc50eb2 0x10ac365451390fa 0x27c05887fa8a2f)) (q (w 0x146e6728edc8a33 0x8a678289870451 0x261c00781111309 0xd0228ec9b91e0a) (w 0x1b5436d8a8b0706 0x148e16885e51452 0x123a166c2cd1565 0x139c593452981fe))) (q (q (w 0x9240e28a888a73 0xdac1eb8758838b 0x14fe34488b887af 0x1d7c17383d91f29) (w 0x1cdc3c0838f0722 0x10fc20a87528a8b 0x10562b1875d08ae 0x15121f6c2b907d9)) (q (w 0x152631c863704b6 0x21b22a8cc3b15b9 0xce43d08d1d0262 0xcbc1b745539776) (w 0x1664365432f86d2 0x87411186550856 0x2e421b7c1af05a2 0xda27cc4f90666)))) (q (q (q (w 0xd0c3a2821d0446 0x2ab201bca290db6 0x140c0c4434393e6 0x20340d4892c8313) (w 0x26c338845e8ad7 0x63c01081890adb 0x140c2b64189823e 0x8408f818905f2)) (q (w 0x20140d489248313 0x47c0c4819285f3 0x138c254857e8313 0x10bc0b744a9823e) (w 0x5be4e684ff061a 0xa0410d800318e9 0x1c640b782a115ce 0x5be5c980891452))) (q (q (w 0x1ffc40380831009 0x19e40d1805b0ff6 0x3814254850102de 0xa40568b930766) (w 0x2a740c4809b0156 0xa608f81930cea 0x4e2041ca890765 0x10c4a0416f8a12)) (q (w 0x4fe08b8029027e 0x5244d9816f1351 0x28409f817902ba 0x26e40b180e101da) (w 0x270c08b81931386 0x4fe4e18117031e 0x45c09f80970325 0x154409fc9c31372))))) (q (q (q (q (w 0x1e6c57283b282bb 0x30ec0a489d101fa 0x16c014818f0326 0x32a20b7c13f0cf2) (w 0x31d20c4c11703ce 0x129c217c1bb036e 0xe8401484fd1282 0x14260f38cae8953)) (q (w 0x5740c4816f0952 0x14220b7c13f1cc6 0x502254c15d022e 0x28a427e80f9066e) (w 0x21a41d981dd03ce 0x1fcc76e877f13a2 0x12a45a68675031a 0xa40ae816f0142))) (q (q (w 0x3e609f867900b6 0x5765a58e630311 0x32c06782130091 0x32e0ab82fc8093) (w 0x155459184290091 0x25c03b80cb0252 0x1de01481170312 0x19d463a8cb90d85)) (q (w 0x6dc0dd8a290e32 0x30ec6e583b30052 0x2d340ae867900b6 0x154409f80f900ee) (w 0x30ec0f84077827e 0x2e4c08b8f090052 0x2b9a03bc13f00ee 0x1fda065c2970c8e)))) (q (q (q (w 0x68c40540cf8346 0x55c03e84f881f3 0x140c24d8b0b0a06 0xa42a68c3b0b0a) (w 0x4fe28180ee80fb 0x1f41d1415d8b06 0x3144d2407d82ba 0x381421985031346)) (q (w 0x3c0e180f10346 0x3e2062cc3b0052 0x55c4d18e050ce2 0xf8a062c07d018a) (w 0x3b407084e3088e 0x26940c7806102c6 0x31409f80ef022e 0x1f603b802900fa))) (q (q (w 0x10433c81c30661 0x130425d84a70282 0x11f424482fb1282 0x45c28186710052) (w 0x213a020c5030b06 0x14042c083330332 0x3160208e050b06 0x3c40cc837b1d99)) (q (w 0x38601481c30382 0x386070811b0325 0x3b608d84a70791 0x29444bd85f11c19) (w 0x3c44e78785053e 0x6dc42e81c30382 0x27c1d980ed0376 0xbec1b480e10112))))))) (q (q (q (q (q (q (w 0x123423e84550052 0x36e44e68e050912 0x104062847d0906 0x34a2062c07d00ee) (w 0x25c6e58e5b0cea 0xa7c07b40e18cf2 0x16c0cc8321109a 0x398c4d48e05091a)) (q (w 0x120c4e683690cf2 0x1f406280e10766 0x2bdc4a040e180ee 0x122417d89cd01c2) (w 0x1f403b80290906 0x273403d804881c3 0xa47b1858309fe 0x11f40704049812e))) (q (q (w 0x1dc03e80c50092 0x1de06e89548093 0x2aba03dc09d0f09 0xeca03ec9b30706) (w 0x1b4420d40c58146 0x38615a83b281bb 0x7040d189a51c15 0x3c05981c301e2)) (q (w 0xa402487a10812 0x1041218f5a81db 0x1a9a076c0ed0092 0x1243d080ed02c2) (w 0x395c585843281db 0x1e840768a0715fe 0x5da07cc0290092 0x3e47ad87890082)))) (q (q (q (w 0x1e8401480ed140e 0x3cec0c740418092 0x270c4dc81170aa6 0xa602080490052) (w 0x10dc5c981a70aa1 0x12402080291ec2 0x30ec33887988053 0x1372020cbbb1cc6)) (q (w 0x1cdc4f1850b009a 0x12651487190eda 0x63c0888e630f35 0x55c0aa879a81db) (w 0x3b5a076cda501da 0x244365869b043a 0xc7c18e838303fe 0x212a048c719070e))) (q (q (w 0x2c1c54081a101da 0x16ec61f40ed8ace 0x100c59840f98e0a 0x5c00c896e827f) (w 0x14c02a86908033 0x50611883b280a7 0x2ac20abcd1b0765 0x1f9445a415d86ba)) (q (w 0xe3a0b7c8a9115a 0x8f41d9417786b2 0x636745870a8313 0x179408387670f4d) (w 0xacc1d9416f82de 0x8c61c085788427 0xe3a11ec7670fbd 0x56c0b44207840e))))) (q (q (q (q (w 0x139c27589c682b7 0x256c1da855f08c6 0x233446088c915c2 0xabc0c0416991a2) (w 0x23d435e89448303 0x29fc29f87e6855f 0x1cdc24042b38dc6 0xad637189c50eda)) (q (w 0x6b414242fb8926 0x255c10a42fd835e 0x253423181f48663 0x23ec48e8951128e) (w 0x26ac1da84da866f 0x24744a8894708c6 0x157c47d437b91f6 0x4d638381348747))) (q (q (w 0xf2614288910505 0xf8e3a984390a55 0xc9433581c70575 0x183c6f484011aca) (w 0xe3c3b48dd88577 0xaec1aa837706f2 0x25541ae8a26864b 0xa2c11343779176)) (q (w 0x104440c43798c76 0x151431c44038fee 0x8940f2440988c6 0x115c2a0857683cb) (w 0x1b4427885048823 0x1c32191c4110646 0x176415a442985d2 0x10e64aa84339276)))) (q (q (q (w 0x1cdc0bb87b50811 0x10261d1895082ef 0x111e2ca8597169d 0x21f222bc2210681) (w 0x2542240c1ad04fe 0x172c488407780ee 0x244470d8fa88907 0xc60188ac28913)) (q (w 0x79224dc489124d 0x7964a1892f10ea 0x1a42046c08d1019 0x29d419d85e315b6) (w 0xd6436887b10f9e 0x129e2f28a5906ae 0x88611082570bc5 0x129c10281fd0915))) (q (q (w 0x95e2c4871d0b1e 0x12a642482f1104d 0x106a25dc3ab0909 0x27f440643d187a2) (w 0x1dec29b83e28837 0x292c1d943e38ac6 0x2d9c2ea87ac8983 0x123c48e44db88f6)) (q (w 0x73446a44e3928e 0xe42278c7f71032 0x2aac46a42a98552 0x27044604391918a) (w 0xaa618f82a889f3 0x2a9c6e7825f0801 0x88409d425f9d66 0x253a110c58904ae)))))) (q (q (q (q (q (w 0x252227ec933056a 0x15243ac44ff9866 0x144a280c76d0f6a 0x399c44242218442) (w 0x6ce0d781b310f2 0x23a2076c0ed124d 0x31b463345058bf2 0x28c2d9450988a6)) (q (w 0x7cc16640a388fe 0x142c1dd82da8a17 0x2b242df82d30592 0x23240ee8acb0622) (w 0x233c45288cd10b6 0xeee2f287d30daa 0x2334462848f1181 0x1892289c56f0a17))) (q (q (w 0x12e4373454187d6 0x151600a84b9812a 0x86608582191da5 0x152602680d70a89) (w 0x2b322a6c2230dbd 0x26bc05884590a36 0xeb462884488a37 0x2b2c4668a9b0b76)) (q (w 0x19c28d444993ae 0x3b72033c9af005e 0xd1a22cc459047e 0x1b6c165861d0a4a) (w 0x13dc16a42cb9452 0xffc16581bd09ba 0x286c55985e70bfe 0x1b8c56788571162)))) (q (q (q (w 0x75e45a81df03ae 0x157c1da84471391 0x77e27584e708c6 0x14e2165c4f90721) (w 0x1f24598810b0212 0xe4446a850b08ba 0x301c2b1876b1182 0xb562f28a59093a)) (q (w 0x1e621a3c4651555 0x6419843ff99f6 0x13ac0618be707fa 0xed44ad8f2d0abe) (w 0x23344688ae109f2 0x158c3c1875d1192 0xcc62f287d30886 0x1af21fec23f07fd))) (q (q (w 0xed43e2882b03be 0x158c3c1876b0eba 0x21321ffc76d0f6a 0x13e471b8953068a) (w 0x1dec68b87530abe 0x28a436d85630f06 0x10721a2c76d0fb2 0x74432c441d8a86)) (q (w 0x203c328881e8a4b 0x230423283e48a87 0x154646a87f71072 0x154e22c8a5d135d) (w 0x142a2aac89514ad 0x24722b6c819020e 0x15be46989550ca2 0xcd22b8c5f90be9))))) (q (q (q (q (w 0xa861508333137e 0xcce23d83e70889 0xfe089803f12cd 0xeca0f7c1ef0765) (w 0x9d405940ab8156 0xa4e14983b28167 0xeca123c275048d 0x8ec1d94295852a)) (q (w 0x29605283b28477 0xeca04fc09f0765 0xa241d940b18162 0xcd656683b28513) (w 0xeca222ca8d0765 0x288c1d945739612 0x15ee63383b28af3 0xeca2c2c275186d))) (q (q (w 0x33441d943c18782 0x163665383b28b17 0x2fb22c8cca50765 0x29241d9459784ea) (w 0x167669f83b28b37 0xeca2cfcd2d0765 0x362c1d945a19aee 0x16a651083b28b4b)) (q (w 0xeca2d6cdd30765 0x31c41d945b19a9a 0x170668883b28b6b 0xeca2e4cdcb0765) (w 0x116c1d945cb8c46 0x173670783b288b7 0xeca2e7c2751c81 0x3c9c1d945d59afa)))) (q (q (q (w 0x176e13a8b968baf 0xeca2f1c27514e1 0x9d475a45f19426 0x97e13a825e8beb) (w 0xeca0fbc27503ed 0x9d444145f79b2e 0x180613a8dc48bf7 0xeca005c00b0765)) (q (w 0x296c1d946039b8e 0x186e4d783b28c17 0xeca019c2750065 0x27dc1d9416d82da) (w 0xaf613a82bc8c3b 0xeca0f4c1e90765 0x1f6c1d9461f8d7e 0x189613a87ae8c47))) (q (q (w 0x25621eec3dd0765 0xbc1d9462784ea 0x95612a83b2805f 0xeca0c5c18b0765) (w 0x112c1d940a98152 0xae01583b28897 0x14ca252c4a50765 0x19341d9453384ea)) (q (w 0x2be05783b28c67 0xeca31ec7210765 0x34141d945b38b66 0x38e07183b28c7f) (w 0xeca0c0c1810765 0x8341d9423f847e 0xe601c83b2841b 0xeca07ec0fd0765)))))))) (q (q (q (q (q (q (q (w 0x7141d946419aaa 0x191667c83b2838b 0xeca324c71f0765 0x8a41d943938726) (w 0x146628c83b28453 0xeca192c2750649 0x9d415d40a38146 0xaee1fe83b284eb)) (q (w 0xeca1fec51b0765 0x14241d9445988b2 0x19e03383b28a13 0x2d21d9c5530765) (w 0x8c1f040b58052 0x29c6ed402381a2 0x146e72c877e87c3 0x4dc72c844b10b9))) (q (q (w 0xba40a4854c8aa7 0x153607f8109031e 0xa40c7887b0321 0x195e05882928c9b) (w 0x163c0e982970525 0x197e5148725195a 0x2c432f8229151d 0x2542fc81c88cc3)) (q (w 0x13c10d86e50bde 0x25e4188869b002a 0xa7c4be81dd0d16 0x1cdc16884350cc2) (w 0x1c9438c876d0f6a 0x13c2a240959452 0x1a2c4bc83111336 0x79c114829f03ba)))) (q (q (q (w 0x1c9404a80b50352 0xb8c514884f0e32 0x24744a8894705a2 0x234c49588811276) (w 0x202a04aca9d086a 0x163c32f82ab013e 0xd642de84f483cf 0x8c43ac85c70c6e)) (q (w 0x1d4c25981e70a8b 0x176418180930626 0x23ec23189471276 0x1db43da89511256) (w 0x1312189ca290db6 0x138c1f981010212 0x256c1da891d06f6 0x1d743b58313016a))) (q (q (w 0x1db423185630f02 0x24ec47d8951128e 0x254469892b1102 0x29ac0c940958d1e) (w 0x178c33d823f0162 0xf6c1818095153a 0x116204aca9d012a 0x3f42c64313826e)) (q (w 0x96e12d84f486f7 0x4dc75c8e5906f5 0xfce0d3843704aa 0x254449d85d905f5) (w 0x4421542fb92aa 0x9fc34d87990446 0x77411a8e7d1336 0x22041f082290142))))) (q (q (q (q (w 0x242262c9471276 0x77411a84f59336 0x3cb40448e7d0576 0x68442784c511f6) (w 0xbec01480b508be 0x1c9436d875d0a22 0x158c1ae87370e32 0x25544a3876d1452)) (q (w 0x24ac440893b12a2 0xbee04a830311a6 0xcfc0ca80890e29 0x8fc1f9433f8292) (w 0xde19f8036898b 0x21b419fce591371 0x10e22f1c13704aa 0x234c49582fb098a))) (q (q (w 0x110221cc303012a 0x7447d85ab1376 0x9e407f8c691e6e 0xc4424a814901ae) (w 0x258c16889b31866 0xc7414c86fb0f2e 0x1c745e28a91063e 0x1cdc1ae893b1102)) (q (w 0x28a436d87250eda 0x17943e985630eba 0x42c14d8036803b 0xc3c07b830b01fe) (w 0x1e6201bca290e4a 0xf8473e84b90022 0x278c47d80890446 0xdc1c380910d16)))) (q (q (q (w 0x6840d4899b109e 0x144400e8029016a 0x28a439b87250db6 0xd7421c8e290eda) (w 0x220449d8955128e 0xbec31488d31256 0x1fda00ec303012a 0xbc43a8409586d2)) (q (w 0x15ca07bc4850542 0xb42228b150bd2 0x1214451819304da 0x97a17dc4590162) (w 0x9441164439953a 0x9461fb8580845b 0x15621fbc47b0162 0x11ec2c08b5d120a))) (q (q (w 0xa4181867a8883 0xbee17d83b2888b 0x175223ec47d04a1 0xb0c0df814507d2) (w 0x2a3c53589a50a06 0xc0c0f3867b0636 0x79e181823f12a2 0x155c4f080ff19cd)) (q (w 0x228c47d84e508aa 0x2d409c82fb090a 0x234c00e830303ce 0x79e2b1875d128e) (w 0xb0e04982691455 0x115450f85f917b5 0x4e424288a30a9e 0xc0c0f3829f0586)))))) (q (q (q (q (q (w 0x1ed439b8951003a 0x44415d41e78eda 0xc0c28686eb0b92 0x1e62161c35d12a2) (w 0x17240be80e50b62 0xbee14b82ab1016 0x17240c781550095 0x1ecc54782bb0222)) (q (w 0xc0c11f82c305f6 0x5563b6873712a2 0x266c215810b1401 0x8d411180b50d36) (w 0x554714827f0926 0x1c940f3895506ba 0x1db451487370e32 0x24ec44088d30606))) (q (q (w 0xa3c099415592a2 0x234c00e80f7109e 0x2dc405413382aa 0xe6c22a848d13c2) (w 0x12a05bc0b5052e 0x1ecc547825505e2 0x158c39b875d016e 0x10cc1fb88fb0eda)) (q (w 0x234c00e813312aa 0x96205bc155128e 0xd745e28a91052e 0x23ec4ba804a8267) (w 0x266c547809105e2 0xd7409980b5006e 0x1c9436d843912aa 0x38a43b68a290e6e)))) (q (q (q (w 0x22044698303016e 0x740aa89471276 0x123a01bc671003b 0x3fc2e440918186) (w 0xa4c3fb81d3061e 0x1c942c782970556 0x8a41d940b79452 0x2dc190881902ab)) (q (w 0x5520f3c0b10606 0x42c04242598606 0x27fc080855509ee 0x22ac1ac86d1037a) (w 0x208c40882310eb2 0x197c190831d04b2 0x1cdc37182a903ce 0x4c51486db0eda))) (q (q (w 0x176400e83030ce2 0x8a442642598162 0xc84118882b1732 0x96449b88d10cbe) (w 0x2c42ec8a290db6 0x1d6411487d684b3 0x197c19082311042 0x2c412c88c71242)) (q (w 0x9662ec8a290db6 0x5a427c80910abd 0x233446888c115c2 0x1db43c0885b1192) (w 0x2462b1876b0eba 0xaac13d86310a31 0x163c5458cad0cbe 0x158c3ae8a290e4a))))) (q (q (q (q (w 0x63c3d58c7482d3 0x2244af877e84f7 0x4442c6859f10c2 0x16aa13dc13704f6) (w 0x139426984d101f2 0xc1c2e487bb12da 0xc6c2f287d301fe 0x27ac118875881f3)) (q (w 0xaee51486db11e2 0x1e0407c848f03bd 0x1dac3ae876d0f6a 0x5da07cc6bd0ac6) (w 0x111c07c84430462 0x8fc2ec827b0576 0x1b6c3b687b51576 0xb442f287d31452))) (q (q (w 0xc0c338801302d2 0x30c28f821481f3 0x157c1da895b07fe 0x204440d84630d7a) (w 0xc8407c88271046 0x19c400985d902d2 0x1d743b687810606 0x4dc41540c38ac6)) (q (w 0xf1c3c287c501f3 0x176404880c3013a 0xc0c3388013047e 0x24600e85630ed6) (w 0x5d436c827b1041 0x9ec3eb40c3847e 0xc8411888210eb2 0x231c49089290186)))) (q (q (q (w 0x1c9436d82590122 0x17643b68a290e6e 0x19c40098abb047e 0x62a048c303003a) (w 0x1f44ca40c38452 0x64c061814901fe 0xc0c05884590c36 0x17244dc40c38122)) (q (w 0xdec04e811104f6 0x2b144ca4169826e 0x30c0b484370456 0x2aec11f8a290e4a) (w 0xc0c00e86710026 0x42c26f40918122 0x25e4188899b035e 0x5a619d80c383ba))) (q (q (w 0x1a2c4bc804f093d 0x2a120efc85b119a 0xb441ac80c310ea 0xaa439e82e703be) (w 0x1db439b829f1d1a 0x296451487250e32 0x53c21540c38bca 0x266c34d85550022)) (q (w 0x3d9c48d8785195a 0x30c43e809d11a2 0x19c400983e11206 0x1b8c34785d90606) (w 0x296451487250e32 0x53e048801d0bca 0x8ae2cc85930ca9 0x16544978db711e1))))))) (q (q (w 0xc0c33880130186 0x9662f287d30d1e 0x266c161c10b0855 0x264c338801305f7) (w 0x14fc65683110d36 0x25144688f6711f2 0xc0c12c887d126e 0x53c51487250e32)) (q (w 0x53e00e80910bb2 0x93c11780d90851 0xc3c0278015035e 0x1a2c4bc8cad0616) (w 0xd983ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,76471457997162163891142791),(5,810742502202130478),(6,98967590600851),(7,657604719695413264),(9,14362787926),(12,58830784421895),(13,106391228158818840012849184),(14,1117021915640709175),(17,576949579437758370963937960078),(19,9774940824157369249809953751065154881345405730826),(20,1761313),(21,1058448726903808046),(23,8634112168222034051118),(24,8634112167667311665194),(25,8633923006042299793455),(26,25841274978329),(27,1058472370699190327),(28,9150625494890412605486),(29,7969822186296669511815),(31,65289816583986525561307271),(32,14429692049),(34,1139532212229767201),(35,4381532852081048213366829793575056),(36,140212951718164885283699897911573632737298),(37,136349912006689),(40,4612095893826194300954),(41,58830448975883),(44,14564114486),(45,12214255649),(47,104580717400733504317603866),(51,8634112168222302584878),(52,1035945575932190859),(54,9150666050926625734753),(55,76171477229688580234477655),(56,139104395567159),(57,1032474637155697984122497769489),(58,12987070831177367224352),(59,9298276037814302228535),(60,547234787217611050929297162374),(61,131950657454192),(62,265742616799428630),(63,409860005375066123),(64,123707273224246),(65,8633913987295756763182),(66,50033685356566),(69,68726725247035),(70,623986462644401837423509233696),(72,626470204098584962565008711726),(73,74962256289203565623631904),(74,9335065929972930002960),(76,136351992471686),(78,16107331696),(79,9731956782),(81,8892262988718240047150),(82,9597706286),(84,8486434621845811585070),(85,9597673518),(87,136351992373294),(88,13892706350),(89,7600707155339020124207),(90,704545),(91,460556615649983181824939376672),(93,82469546844247),(94,20605062326672777517428756394535043100),(95,175933739204664),(96,76473745582604879591497916),(97,38219077714045896365021880042576535584),(98,113809185431598),(99,12415533088),(100,136904298848413),(101,1062963870932803631),(103,837748699420696601),(105,777501306705948848661551530011),(108,6288294724956080724926911553601583),(110,247613398103517349159771635746),(112,132503030603822),(113,5239141059551184560154),(117,9150620989089882620001),(118,128657893703713),(119,85772108693537),(120,92918531571846),(122,842272646657892496),(123,9335169526511544574109),(124,1080938135120363544),(126,1008886590476763169),(128,15052993577442018517068),(129,136354475507805),(130,72543814313632103021019278),(134,8855446074959027961910),(135,481918149437308975),(146,136345348136982),(147,55497297290311987246705503494408912910),(148,139103053217825),(149,85218325913687),(150,9298276029016866996376),(151,9150593952644885774368),(152,10335953035),(153,792356587435803505111870070816),(154,421967084667289578646179748031015021772834),(155,10268762158),(156,139104865189921),(157,503677388511096421466243567391547475722274),(158,12684034080),(159,170158797759894530105953503904390208618523),(160,102815948431406),(161,963870381386031127),(167,626470204098584962565008711712),(168,17530678889124769464139782),(170,71032878336980760069873710),(171,842268248410013742),(173,102816485187731),(174,562982392705581081),(180,28319961776024174450385405958832147912972092923944),(182,12214255662),(183,8486430115491096485913),(184,3166841946426044148029137236295895989476368410),(185,819741454247182390),(186,767590531065842693005772259353),(187,8356632561984554134948547716726816),(188,1008908581581832225),(189,487302960712060675306353483506986502111266),(190,10335952942),(191,138548868112445),(192,8892366574258851520558),(194,6641602578040793202721),(196,1058448727105191982),(197,837755302866640942),(198,9150404799258694139926),(203,123708950945945),(205,9731162139),(207,16711598166),(210,123709555335325),(213,80273610948643),(217,138554169499683),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,15101264077),(224,95117554827398),(225,99515601338502),(226,4746653355894328151246808166744110),(228,1657386792527863825),(230,139103321661585),(231,8855274856800871374880),(232,194620672491619),(235,318542514434555572788670377964458587013159),(239,3367725615662392442782007001782409569388322856),(241,53882311598165),(242,411099983824577139094696388581190034382892),(243,4766935771844987687345184815038496),(244,792727004248072238),(245,14429937710),(247,100616522227758),(248,8264798949741574537249),(249,563012083009773610),(250,3948067152569081397327),(251,467997858884264295008499187759),(252,1035927981128999046),(255,8782530964222715566986650928168974),(256,1139547611097399374),(259,33800793651306563215945870898539434500508052897824),(262,127005002620974),(263,871582331471045677205097463840),(264,8265105228602035347534),(265,1121528812326428718),(266,47834259308566),(267,837755302798901281),(268,503635517382964187017044257030771962953738),(272,276899940642670960994690229169484727222601249844379680),(275,139104395993304),(276,113809990819886),(277,24831107122),(278,269902968788015714815325831178),(280,777458384895053158769477689390),(281,247723820176318481),(282,1441214007192518703),(285,102815813951534),(286,1896151788471115798),(287,1058472368484212782),(289,123709487816849),(290,91277847448039477437923375),(291,1053936882281431087),(292,1053944578930204810),(296,123709018464398),(298,132501419991086),(299,60150082105389207422109383430928351264),(301,37480722275694266527842365),(302,69520835506133846121111594),(303,9335137998015013797935),(304,14228750536),(305,128657894252640),(306,1139534413333717165),(307,7018293141066930305647749385347098),(308,139103322103961),(309,139103322218696),(310,123709286916303),(312,130302598029450),(313,136904298930380),(314,626472622171607642554435346479),(317,39050737890001906880415643682105647150),(319,1360149213027319846),(323,123709622419609),(324,97318255845422),(325,1139543212648243404),(326,1121525514932789455),(327,136349911310363),(328,37480722140563735369343010),(329,96768164479022),(330,93469629595694),(336,132506252402845),(339,15053052125886106181711),(340,1441214006856851488),(342,12683968544),(343,72544035606949261717733408),(344,132506252443860),(345,72544183289049821075652720),(346,37782843023093190155943968),(347,14832836817),(349,4178562647683913323585791899058208),(350,8855234372788240302127),(351,139104932864208),(352,53332421509149),(353,117571245938708185448857610),(355,123314123386406114666217497),(357,76171182000720802921005088),(358,2515283741154743727621145616498722),(359,30226429398166602210934808),(362,343042845339821709776010426131029416140832),(363,16107888752),(365,264949393471234821048244518918),(366,100067639189650),(367,56221839838157080735432850),(368,136903761952921),(369,34155844189827211689476125),(372,1823976541990764550),(373,707149264271319094),(374,121510599188622),(375,53332488683552),(376,132506251927705),(378,1139531664017686696),(379,98968060395688),(380,1035951069262037025),(381,7890624884941170270823672992423946),(382,166029410197518),(383,1139547061341618381),(384,1085491220020134100),(386,132505379938511),(390,121510599155912),(393,8671005656369453015086),(394,139104864182301),(401,479138343840596640478122039811007288967193),(402,6490997545790706143305672765595680),(403,74955503988154381854113816),(404,136904298856605),(405,50031738830877),(406,98967590625448),(407,139103322169489),(408,2676402520823804559272706141666931923820666912),(409,9187564045425270505679),(410,8633913987296629211182),(411,74962256307231159883669591),(415,1008890439036698657),(417,569520124632220564321810636822),(418,5111761493605620530935853606363168),(419,4612122917624323768337),(431,1414162722144362522),(432,1585381974309830688),(436,139103322177681),(438,2515266397298923014271456770277404),(439,61478782627287066269870273448305115142),(443,11585690321747351920666),(444,1139547061341741281),(446,76171182081785596146475040),(452,9187564032779678744752),(453,175925887434800),(454,175925887434784),(455,175925887369248),(456,9297996736011988058144),(457,12282028078),(458,1441182120482643985),(459,8855364950236042887197),(460,1117024653010133024),(461,132506252345520),(462,1824012830304206920),(465,106394622638951579467350048),(466,9335174030111171772494),(467,139104932864207),(468,581901340000755290431814746247),(469,1139539913442271385),(471,1085495068377948360),(473,71032878336980760069898286),(476,136905372737693),(477,4746653355894327890007787840069654),(478,2121223766165842655979432094595885617087930002585692553222),(479,70125667467950870095929479),(480,7933036814229268684846),(484,91282754872004453815599118),(487,136904298438801),(488,15052993573043636371527),(491,37782621648639761320222746),(493,1139543212648317134),(494,1085466478256726062),(496,1058472370632253579),(497,29319808788878137319702543),(498,563003285104230429),(499,9187564045424532250829),(502,1085494517749325969),(503,2028456387322359838346022978994186),(505,8892339525717347123233),(507,132506252337198),(510,1053956124741550126),(512,1139543212648005808),(513,8301967180550637813776),(514,13355924648407215857675),(516,106394622792125094088638496),(520,12987070831176561827872),(521,264950301936689651470370619406),(522,436892599731879950),(525,623965305704486132838482395168),(526,14020088505352818483229),(527,9335137998015013806219),(528,12282175630),(529,113813212414094),(531,136905372737756),(533,1751918947952836614),(534,139104932864145),(535,1058459171928752262),(536,4612194978517769216032),(539,123155503128600),(542,1504246261309063238),(543,1504246261309063182),(544,76171477306276167078764700),(545,1612415116274950179),(546,136354877333537),(548,3992176435210577874689199666199442556251988015),(549,10537230382),(555,11585037196439035723821),(556,8671005656369452859438),(557,8633913992795328143406),(559,136354475409441),(564,62126433763345),(567,747786514375157185341655736334),(569,1058459725644046478),(570,1139534415615631567),(571,8486511197880870289497),(574,123708950847630),(576,1360219032015683619),(577,8634085146068742012954),(578,139103322177693),(579,1558296054712688666),(580,104580348465810799044780058),(581,58830852251686),(583,12618036867212570648598),(585,563012079788089376),(586,1414163272303001611),(587,106394327572166722704310384),(589,104580717481811492354056218),(594,1139534413333635118),(595,60150082105389207311419912889129304098),(596,8892366595144202551320),(598,32438814507037),(603,129205167079563),(605,1139539913441779865),(606,1117024661265236065),(607,9335169510015715664027),(608,8634008573885799260206),(609,1080925489394802714),(614,75263749811297729922900116),(619,309519165997517732022256468002),(620,1540279456911474710),(621,623996742093032377857737351310),(622,255045873156951779398740230154),(625,12618689965574597500950),(632,8301872570873602572304),(633,32438814482449),(634,39555389699230481628396695913810458646689918238753),(635,14942272559708702466054),(636,8855364999164914704442),(637,14942313110800872046621),(638,76170960189362133862301728),(639,9298194897142962077738),(640,279805280065924796874930536480),(642,1139525618113151085),(643,103371422682249705900671031),(644,69520872489714884996612142),(645,103371644007168484489773078),(646,1116971880008876064),(647,1360130521329647633),(649,8486430117690052395030),(651,247603725516224686323537100806),(653,8486209423169792557158),(654,8265073674267048288272),(656,1139547610761928917),(657,265742617403465750),(658,13652184947094119399474),(659,1558296054712647754),(660,12618253046592022700111),(661,1558296054712582170),(662,1558295504352788506),(665,4868347825001918953385699486392367),(668,136129065503743931046655107892832507150342),(669,100953940049993599566864398),(671,1080966177365033011),(672,76171219020328989414260937),(673,940939013525543597749687509016),(674,2256068410177716639818894603649377374511435963127078174752),(676,2877845212730971258895),(678,1002757728134698165370878091270),(680,623984046342433248084826210336),(681,837755852621824046),(682,126039851157201787302633498),(685,1116979029049745542),(686,7140032177226189398194071995605024),(687,12987016787981905813536),(688,827014676888993628745944915982),(689,428),(690,3948067150369521066031),(693,1135030261064368161),(694,846820507706724260676295409719),(695,114860719424557616710762525),(696,1058470168655405131),(698,1585320401323098144),(699,1585320401323032608),(700,129203757473838),(701,8486322022506594091054),(702,9335174029561348718773),(706,8670987639222432776239),(709,1053956125546856494),(711,3758489632),(712,842273196212314158),(715,76473192009122788559372335),(717,9335169526511208603694),(718,8670987641421523140654),(719,80273945772048),(720,1013423729169014830),(722,96768164454446),(724,113809789468718),(726,824241754467287086),(729,72845455409661261185663022),(730,114363102445614),(731,1062978720111353899),(736,99515601379374),(737,1621357445551554600),(738,563012079787966481),(739,62129386946608),(740,10067517486),(741,70730646913613842086936622),(742,846779545893888046),(743,72543223797111273687187503),(744,7600761199081552543776),(745,1053928081825701947),(747,584378731421040985658298343470),(749,1053936882281472047),(753,72846045462253045388001313),(754,420),(760,10335903790),(762,626468388938625793089275478063),(763,842274297670164526),(765,8633918497493259206703),(768,70730646913613844368941103),(769,96767426256942),(772,277331515939561726010775109666),(773,8634008580480117588014),(774,481935193277063238),(780,9335169526511208890573),(781,13892796462),(782,8486322025807008301102),(783,84672664100910),(784,8855504637148823773366),(785,1058459724167700526),(786,1080943079433035808),(787,1080943079164600352),(793,8634008580482063777838),(794,1657386792527921200),(795,1657386792527724592),(796,1657386792259289136),(797,1139547061341659341),(798,130872713497445970917908526),(799,842267148361449518),(800,8633913992795328397358),(802,10067435566),(804,123708951339054),(805,114363102052491),(806,819739804778512417),(807,579425459516324627913773269126),(808,114860719424487787185266717),(809,9298212941231439978587),(811,113811265994798),(815,5239141060101544460320),(820,91282754466637057448337422),(837,463901001410535438),(842,123708951314577),(845,7870322672225898957079418149060642),(846,13577366650333239713809),(847,1711436585662906428),(848,1711436585126035516),(849,1558357077608030234),(850,1058448728984338571),(852,1657386792527716369),(859,424),(860,28723617905),(861,684626315781218328),(862,508960090113040416),(864,11806479219253095694365),(867,8486466158039661658246),(869,14315123789751604543522),(871,126458200187019),(872,15089887040847405711394),(873,14362820694),(877,3547451),(878,104581381609634144050708506),(879,32439284351002),(880,83016886444082),(881,416),(886,109412398870107956376723535),(889,3186971),(892,3514653),(894,83572547854352),(895,14794739135668052885538),(901,30790016974870),(903,37783101309053563100700689),(906,463901001343385614),(908,3547439),(910,4026990624),(914,3547447),(916,13651072556336153288754),(919,940910601039015841510602686524),(921,1135020366264647741),(922,80273610948709),(924,1134992876326314011),(926,62126165450784),(927,3547457),(928,3187043),(929,1013424829015400495),(931,481935743771099215),(932,827016490278277024780626026510),(937,53332488618016),(940,4026925088),(941,3481935),(942,3514703),(943,12987016787981637378080),(946,4612167953620597448730),(949,3514711),(950,413),(955,129205234262155),(957,3514715),(958,1630361895557636173),(959,1035908187906162790),(961,3514721),(962,1080944184179867760),(963,111834272426525270594928690),(967,1053968771675086944),(968,13577366650333239574575),(972,136349240868998),(973,1053922586415644778),(974,321),(976,14429937811),(977,1053968764427231282),(980,15828342356412694454294),(982,1085491219147604110),(985,1441220604195176496),(988,139104597278781),(989,1080987069696835665),(990,702640715096104976),(995,1117021355817689102),(996,563003285842886688),(1000,139104395993295),(1001,3449191),(1002,8634008574435555172495),(1010,463920795304517711),(1012,12322906976431257542670),(1013,1139531664219070610),(1016,129207784521837),(1033,684627416971264024),(1038,69953138559446170245179236742259343394),(1050,12282183827),(1068,6715303969448559853622),(1070,837749804301860922),(1072,927821796849270862),(1076,80273610948698),(1078,1008886590141939808),(1080,1441184320109936669),(1083,846779544618819726),(1093,247615513981987629636415406086),(1100,1121528813467541680),(1101,1441220604195176480),(1102,1441214007192444960),(1104,824256598410469415),(1105,139103322112157),(1109,15200626076826045120544),(1121,1121499673859096746),(1132,103372345069028727178616854),(1140,1139540462124204220),(1153,24832032869),(1176,1035926881885814886),(1197,100949475365906288218857546),(1199,4169428079254035374094),(1202,68722698223645),(1204,1008885487811043375),(1205,131953543487632),(1206,53332220182560),(1207,58830784872486),(1209,8707921675161204768911),(1210,1135030815048302737),(1212,11142297321521979711530),(1214,1441214006924009504),(1215,1080949679992873053),(1216,1441184319908610073),(1217,106394769969700992501547040),(1218,1008920126051999777),(1219,13892788359),(1221,7785431122),(1222,11142315338119512449038),(1223,1013423728900579470),(1224,1116993323439104134),(1225,3800385095994014294027),(1226,1008908581313396769),(1227,32989308665882),(1229,11437373171306787553299),(1230,1139543212648317130),(1231,123709018415257),(1232,132506252411087),(1235,1116992773346951200),(1236,138550948626493),(1238,8707921672962987114634),(1240,963850593868234838),(1241,32989308706842),(1243,1085491219147350155),(1244,123155772473377),(1246,9187577554574884929689),(1249,123155772538913),(1255,1134987379708313724),(1256,837755852756664378),(1257,27203930336646697224339496),(1259,1053968769124950074),(1265,26391433527334),(1266,132506252443793),(1267,1441182670238515217),(1270,3481903),(1271,481918149437284378),(1273,8486511180284925698087),(1276,436899196801646618),(1277,819735405792378934),(1279,83568923975735),(1283,13893066891),(1285,102814740168794),(1290,10336018579),(1291,12550611091),(1292,106394770402106483938172960),(1293,1053968768856514614),(1294,1008919575892967457),(1295,1657386792527724591),(1298,30789479956497),(1299,1414163272303042586),(1300,432),(1302,32342566095827116572925966),(1303,50583642456090),(1304,79171347496993),(1307,113811735658631),(1308,126450683011155),(1309,7342856270845887814182774099501152),(1310,1035930179346415677),(1311,12986944727088460570656),(1312,1135035759427665981),(1313,916146359717779701518425276432),(1314,111834272426486779701772304),(1315,114363102060679),(1319,138553498763357),(1321,1080987070167130256),(1322,1040445877024571527),(1323,50583642497050),(1324,3449203),(1326,102265051635847),(1327,824244503850336284),(1328,1035927975893524519),(1329,9298240006267967348906),(1331,1062978719843991756),(1334,136349979205766),(1335,1008892086827352125),(1337,1117016417008984216),(1338,13726043990878331502642),(1340,837748151007264784),(1341,8486511163792654278743),(1346,61479310086317331555417466732972146722),(1347,100615112966278),(1349,1396148323836420118),(1351,136349642858551),(1352,11807033179050565034016),(1354,85772108251169),(1356,96723363809133159824875552),(1357,13208332681418425950255),(1358,1884387),(1359,13892763783),(1360,129207784136843),(1362,481917599077490714),(1363,1139543212648317098),(1364,136354474991645),(1365,563003285842821152),(1368,32989040082969),(1369,59380809392170),(1370,15033172022),(1371,16710811702),(1373,2040035),(1374,1859767),(1376,3481963),(1377,8634112167667311427626),(1380,8634112156669644849190),(1381,886435798775119776134115835951),(1383,3416427),(1384,8633913996085943459883),(1385,132505044328583),(1386,1163291),(1391,14759061659006066393138),(1393,1085491220020134095),(1394,481917599413035034),(1395,131951059410991),(1396,113810661916807),(1398,14429905050),(1407,12550643862),(1420,15975555966604409176111),(1431,74962034905761082764812440),(1432,563003285842837578),(1434,1441220603993653277),(1435,916185040805901156987932467227),(1436,13356005721448725102666),(1440,134702725243050),(1444,1139539913509298381),(1445,13892763793),(1454,15101239504),(1458,114363102478471),(1461,1085491219147604103),(1463,8486466158589753508040),(1464,13577312604388260962351),(1468,13318999609771288756258),(1472,11806425144171730042905),(1476,13355827335),(1481,123155504037921),(1484,53330273763357),(1488,59485224696296469153607600217912557602),(1492,846779546498138282),(1493,9298240006267967611082),(1495,16617195862012337906097615151594356742),(1497,8264843986837359870045),(1501,14429593735),(1504,1261591),(1505,221207),(1506,68723436552224),(1517,1139547061006074073),(1520,132506990485703),(1522,103375480398456633684475911),(1527,132506990739537),(1530,842273197286178962),(1535,76171182131347189529133243),(1538,65289816507438526236926088),(1539,24830951459),(1541,1261583),(1542,1139544862318362829),(1544,12987070831177098764368),(1547,1441220604195110944),(1549,1139547609687875765),(1550,247605539200129040543652315146),(1557,13892796561),(1561,68723436568618),(1562,8486479672687237652682),(1564,14905419600110645796898),(1568,114363102224523),(1569,15089945614031377539106),(1574,13624287371),(1579,102816485294234),(1580,114363102445713),(1584,66498447057536491931697290),(1591,12550643854),(1593,842273196279382070),(1594,1058470171071824010),(1597,1080947483117223969),(1602,103366643761299),(1607,1085481323207401670),(1608,134702389682322),(1613,1135011021960085660),(1615,98416425255046),(1621,127007553347719),(1622,1396148323836420134),(1623,83569394008097),(1627,100615448510488),(1631,13651113082135461191735),(1633,11031603344631304355874),(1636,11806479189566281744401),(1639,777520038636113978410867761199),(1641,100615448510550),(1642,963870386017198219),(1649,84122774093914),(1651,1228815),(1655,15772434571),(1656,13892796551),(1658,113809789468807),(1659,8264798946442770391065),(1664,56826413423925238221193362),(1673,846779546565034131),(1674,12282183833),(1675,138548934877277),(1678,1008891537675518010),(1679,14429905038),(1688,9335151511563211866284),(1689,1135030815652741276),(1690,56826413423925238221193367),(1697,138553297805468),(1698,138553566240924),(1712,1139547610761617589),(1714,1139544862318485692),(1717,12765628834750780792858),(1719,121509860958346),(1721,13355929156955920621615),(1724,9298280541963685331113),(1725,53330005327897),(1727,1117015863091470423),(1728,1080981022584717456),(1729,1117015867252736089),(1732,8634085116382599127127),(1734,557138306461838821665126088838),(1736,132506252288153),(1740,12618608822715979259926),(1741,8855364996965891448886),(1744,84122774093878),(1746,10268844167),(1747,100949106403997718168330257),(1749,1612347497450889254),(1750,9298086833846011830353),(1751,7600761199081552486428),(1755,108202698242195238399959087),(1756,114912791191690),(1759,12282208403),(1760,579425459516324627911827079302),(1764,100616790794378),(1774,100615649910926),(1775,12618581870388051640342),(1777,103366643605651),(1780,1139547061341356205),(1783,247606446115881703097323814922),(1785,9298001285247925452954),(1789,846779546699481258),(1792,1139513522210095258),(1793,118211392782471),(1794,14429650968),(1797,810742502202212376),(1802,8486430115490425069607),(1811,108202661326189092844003375),(1812,1117019163639275559),(1813,1085495067438088337),(1832,747805852612901954708832616486),(1836,10537345171),(1841,10537279627),(1845,123709555335313),(1851,702640713217318928),(1854,86321931640974),(1858,819738704729284624),(1861,136351656902713),(1862,62126433886240),(1866,1139543211641364653),(1867,136349105922095),(1869,1134986277444886544),(1870,1135039057962598461),(1874,927827290380263451),(1887,563003285842878538),(1888,995412625906122888),(1890,84672462856327),(1895,623965910684152492540360851488),(1897,13651032017342168522807),(1898,13651612981694099316791),(1900,9298244509318241558704),(1905,13208350699117684908079),(1906,1117021362930966571),(1914,9298240005716868702286),(1916,8671005666816961405067),(1918,1058470170803527819),(1923,12282110087),(1925,1117005966949605391),(1926,113809789468811),(1928,9150598488137800417432),(1929,13893034119),(1931,837755300987248698),(1933,827018908129880225243500044335),(1935,1035913683047768091),(1936,842273747645841542),(1946,16980074653),(1947,113809789468817),(1948,6936818045460759527558),(1950,102814740168732),(1951,1080966725309087856),(1954,13355924651156800397354),(1955,79170877267997),(1957,842273747041992855),(1960,85771570913305),(1967,8486322008206566809616),(1971,8855473083357954695207),(1972,596757829582516449792287637680),(1975,96768432914478),(1976,792726998207307791),(1986,12323069112615382417487),(2004,1558295504688332826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521636 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32b41ab81d51509 0x233443a82d106b2 0x75614f823501b2 0x3440a380f30579) (w 0x173c02183bf04e2 0x1a34332851d04c2 0x18d422a80b90b76 0x17bc2fc8617143e)) (q (w 0x1a2c4bc80890436 0x10e5a482e1053e 0x2e61a0821d1509 0x10c466887505a2) (w 0xe0c18f831d086e 0x17640ea831b0642 0x1db43da87370d1e 0x28a436d87250e32))) (q (q (w 0x3be42f28a591206 0x24454e814f0052 0x15240ff4043803a 0x266c1888555070e) (w 0x14fc48d81a9195a 0x24a443e88d11ece 0x1b8c18189030086 0x179452c8a290e4a)) (q (w 0x53c05a80290122 0x36411a4043886a 0x15c44ad40d1853e 0x36646388c116e2) (w 0x8ac18882c30d95 0x364168899b043a 0x86c068831f063a 0x1a2c4bc804f035e)))) (q (q (q (w 0xa7c54e85d903ba 0xc7c18e80b881b3 0x24bc16881d50706 0x176406c88cd10ea) (w 0x32b205cc0b50d1e 0x3d9c47c80d989ea 0x21f449b88d101e7 0x1ed439b83030172)) (q (w 0x1b6c39287190eda 0x29642b1875d1452 0x53c05a80910bca 0x2c405b40438086) (w 0xc8413488188123 0x195a048c0430122 0x163c656829703a6 0x203a05cca290e4a))) (q (q (w 0x153c1358475133e 0x1d641aa835b0182 0x8ac05c83210462 0x296451486db05a2) (w 0x234205cc2730bca 0x17645a480b90122 0x24654e8043003a 0x2dc155809f0fed)) (q (w 0x17e44d640b78b1e 0x206435485150afe 0x8fc05b832109e2 0x10c34788d11182) (w 0x743b687b5153a 0x1fba05cc3030122 0x41c04f87ed04f6 0x2a2c438865f0556))))) (q (q (q (q (w 0x1db439b8a9d0b1e 0xc0c11f8a290e4a 0x299c2fc86a88183 0x9ec2a582bb0fde) (w 0x2a7428a857f039a 0xc0c11f876d0f6a 0x304118875906b6 0x179452c82d10456)) (q (w 0x51e2ec8a290db6 0x12142a7867f0d5d 0xd541ad8147101e 0x30419082310eb2) (w 0x8ac51486db0bb2 0x3062f28a5905a2 0x2ac32f832101f1 0x2e4060823f00f6))) (q (q (w 0xc0c04880370026 0x25201bc043003a 0x17e430a86a904e6 0xed421e83f10bda) (w 0x2d446688d11182 0x24615f8455074e 0x86c31b85f912e5 0x5244d986df070a)) (q (w 0x2a2c07f818f0326 0x18da04ac72508aa 0x8c424a8341045a 0x2541c1831f063a) (w 0xb4436d84550bb2 0x2ac56a80e2812b 0x8ac11f809500f6 0x1d7452c809105a2)))) (q (q (q (w 0x28a42b185e50f6a 0x2a7401b82bf0eda 0xde021801d0606 0x3a34154831d03bd) (w 0x232446881cf053e 0x28a438c876d0e6e 0x306061819e8173 0x179452c822b0606)) (q (w 0x9ac1f482be8187 0x20ac28a857f028a 0xc4418d832101fe 0xb440618f67195a) (w 0x1a3c2ec83030172 0xdc51487250086 0x24402140c3803a 0x158c3ae876d0f6a))) (q (q (w 0x2460618a9d003a 0x266c18880150855 0x2a1436581dd0d16 0x12541a081af043a) (w 0x7541c1831f063a 0xb4411580b5053e 0x5443e80f2802b 0x244168822b074e)) (q (w 0x176418180c3016a 0x1db439b80430d1e 0x28a436d87250e32 0x7401b85e514b2) (w 0x20640aa82ca806f 0x231c46880b70642 0x26a2021c0370606 0xc8441787590452)))))) (q (q (q (q (q (w 0x2c432f82b50462 0x1b6c01b85d90123 0x179452c822b1452 0x3ce02180c385a2) (w 0x197c155809f1019 0x12cc2a280f98b1e 0x23f423186bd0abe 0xad4496894912a6)) (q (w 0x1b6c52c822b01e6 0x28a42f287810f6a 0xb4401b85d90eda 0x124c06040438086) (w 0x179452c822b0606 0x52479b40f385a2 0x18944d980ff028b 0x254c7b3835d0622))) (q (q (w 0xb4401b830301e6 0x28a439285d90172 0x14d40a94147803a 0x182406b808b083a) (w 0xa6414d831d0de6 0xc4420889931366 0xd745e2889b0d36 0x21f44a28f6711f2)) (q (w 0x8ac0a380f312a6 0x1f6438c872514b2 0x179416887370f02 0xdf405c876d1452) (w 0x742ec83030086 0x27440be4043806e 0x5e40d481370fee 0x38a0a3c8c7132a)))) (q (q (q (w 0x38e058861b0292 0x21444e7809f1cf9 0x3f20a7c1370ad6 0x15ec0c781558222) (w 0x30cc4d9821b0292 0x10dc09b814f06ba 0xb4418181a1034e 0x6440aa8b92829f)) (q (w 0x26cc0a4817d031e 0x51c0a7892d06ba 0x10c01b8303047e 0xb84089803a829f) (w 0xee1f0847310ba 0x2dc460885bd09ad 0xec46084f91b6e 0xc7434580891cfa))) (q (q (w 0xa7c3fb831b063e 0x5e446881a901a2 0x231c46688d5132a 0xa401b85d910b6) (w 0x1e0439b8043016a 0x1c9438c876d0f6a 0x53c2f287d31452 0x544a9403b803a)) (q (w 0x1c9438c876d0e6e 0x179452c8a290db6 0x1e34250852482ab 0x5e636886cb0856) (w 0xc7c18e81dd03b6 0x5245e0870b0622 0x26cc24a81af043a 0x8ac0aa835d1866))))) (q (q (q (q (w 0x1b6c52c803b05a2 0x53c51485e50e4a 0xdc2ec8043016a 0x10e0f388d08077) (w 0x14542bf8d6f1755 0x2dc1908819029f 0xdc00e88d10086 0xc0c11f803b153a)) (q (w 0x20ba05bc0c30087 0x254c07c8321029e 0x179452c822b056a 0x8fc02182d1016e) (w 0xdc00e85d90606 0x692021c03b153a 0x2de32483b304e6 0x15fc0c7852f0255))) (q (q (w 0x144c2b680ff0a2a 0x1ae43b580b7118a 0xdc18188d511a2 0x10c05a801d0076) (w 0x1ec09b8c7a8187 0x8fc1e78329012a 0x123c67140958606 0x5f45e0818f01de)) (q (w 0x26cc0a48ea51e3e 0x158c3b580b51352 0x2964115809501f3 0x1db451485e50f6a) (w 0x8fc06182d1016e 0xdc00e83030086 0x125421540438076 0x1a6c188899b0216)))) (q (q (q (w 0x4c1ae889b012b 0x19c44a9887d1ece 0x1db439b830301e6 0x28a436d87250e32) (w 0x296405c82d10456 0x10c01b85d90bca 0x16f406e40b7803a 0x18e430386050cba)) (q (w 0x14bc22a86a10d3e 0x206428a857f0b06 0xc841c1831f063a 0x235446880d1053e) (w 0x1cdc42d88c9119a 0x1c643b687d90f6a 0x298205cca290e4a 0x30e0ed81bd09ee))) (q (q (w 0x1c2c188831f063a 0x6bc10e81491782 0x3461ae8c331366 0x2e4168822b02aa) (w 0x17943928a59016e 0xc0c01d80431452 0xde01b801d0bb2 0x1fda01dc5f90b6d)) (q (w 0x20e428a819d1cd6 0x2d241d24043842e 0x139c09f40b7886a 0x19c4009849d14ae) (w 0xe4429a87c907aa 0x232446388d5118a 0x2dc21a85d90606 0x2e600e8037153a))))))) (q (q (q (q (q (q (w 0x8ac51486db0121 0x2462f28a5905a2 0x42c215822300fd 0x1a6c33880131336) (w 0x247c0ee8cad0622 0x1c6418188851292 0xb441158a290e4a 0x67a03fc5e514b2)) (q (w 0x35c215812b8216 0x6bc13b86cb0622 0xa6c18e89b3092a 0x226c1ae8c330532) (w 0x8ac048807f178a 0x2a7405b80b905a2 0x1cdc01b85d90606 0x28a436d87250eda))) (q (q (w 0x24600e85e514b2 0x25e4173831f02d1 0x1c9438c87590b1e 0x175c32340b99452) (w 0x4fe3088471080e 0x28a0a7c3131725 0x2312051c14f01c2 0x53e46388d51d7e)) (q (w 0x1fdc53c847f089d 0x231c0a781a907e2 0x26ca0aac0b5086a 0x28c41ae8ce3028a) (w 0xec0454145995e 0x12741688c331662 0xf840a28535016a 0x2dc0aa807f0052)))) (q (q (q (w 0xdc04880a3153a 0xd0a01dc01d0606 0xec1ae89b31786 0x2dc0aa82d100fe) (w 0x7404880a3153a 0x33d201dc303006e 0xf2a045ca4714ba 0x16d46a1808b0ce2)) (q (w 0x2b8c1d2847b0192 0x7421a813f04e6 0xcca045c0370076 0xa7420140918052) (w 0x235441c89651562 0x14544d040a39352 0x1dec0ae8542827f 0x28a42b187d90db6))) (q (q (w 0x28c03f813f0eda 0x22c54e80b70192 0x7401b803b0122 0x8ac15a88fc8077) (w 0x22e16885e514b2 0x24646282d5033d 0x7418188c9118e 0xec01b8a9d07b6)) (q (w 0xd640ec86d08147 0xc845588981195a 0x1c943b68737058e 0x179452c822b1452) (w 0x19c404640b785a2 0x247c05b882f04aa 0xad4442892d1292 0x17940458a590456))))) (q (q (q (q (w 0x4dc28d408b85a2 0xf6c04580a2828b 0x2a7401d801d0bb2 0xc840ba408b806e) (w 0x1c941f985e3086e 0x22c05a83031452 0x22e01b8303047e 0x28e34d82fb0621)) (q (w 0x24618188c90121 0xc4406b812b05d1 0x88c13b89b31872 0xd745e2831d035e) (w 0x1fc115889b1866 0x1cdc181809105a2 0x296451487250eda 0x42c00940918bca))) (q (q (w 0x30e433884f70257 0x2f14188831d1366 0x27cc168889b06ba 0x21ac490892d1222) (w 0x1cdc1818091118e 0xec51487250eda 0xdc54e825f003a 0x54452b40918116)) (q (w 0x14d41fd810b0212 0x231446a814f0a16 0x1fa0a7c85b1182 0x240c0a782d101a2) (w 0x28a439283030342 0x179452c85630ed6 0x97c04880b50052 0xdc01d808b153a)))) (q (q (q (w 0x27cc06c40d1803a 0x231c435892111de 0xc0c04880b501a2 0x22c51486db0e4a) (w 0xa74345408b8076 0x233471388c08123 0xbc478b80ba81a3 0x2314285856d01fe)) (q (w 0x19c400983db11aa 0x22c01d80370606 0x742b1876b153a 0x26a439c89b28177) (w 0x8ac1ed82b50772 0x179452c80bb05a2 0x22c01d801d0bb2 0x1a7a05dc037153a))) (q (q (w 0x26a478b83bd0cba 0x42c08482f107b2 0x15b424e87e5020e 0x36dc1da88c50a16) (w 0x230433888d50026 0xc0c42d88c9119a 0xdc12f808b0ace 0x1d743b687d9153a)) (q (w 0x1f4c2b1877b0ed6 0x7401d80bb0bca 0x6bc13b80a281b3 0x2f14619889b092a) (w 0x19c4009807f06ba 0x296406c82d10456 0x1cdc38c87250db6 0x97c3b68a290bca)))))) (q (q (q (q (q (w 0x741818a9d0176 0x1e469940a3806e 0x62c07f851504aa 0xf6c285856d1a86) (w 0x7401b83b9084e 0x28c05a808b0076 0x8fc07c4079953a 0x158c3b580790606)) (q (w 0x28c01d8a9d07b6 0x7404583b9006e 0x12ac1de4079806e 0x42428a83d91a66) (w 0x1f9424e81070216 0x15b41dc83b51b6e 0x233446088c50a16 0x1dac3ae856710b6))) (q (q (w 0x17943e985630ef6 0x2f040ee83108177 0xb4451487251e3e 0xd741dc89b30292) (w 0x296448180bb00fe 0x2a741ed85e500f2 0x28c05a80290076 0x7600e80370116)) (q (w 0xd5c0fe81ad0269 0x1c742c78cad06b2 0x29641158a290e4a 0x81a01bc2d10bca) (w 0xc7c18e82311102 0x296411582b5006e 0x28a42f287370db6 0x20b201dc2d10eda)))) (q (q (q (w 0xec4694079820e 0xee00e85a30bb2 0x3fc5e0864514d9 0x85400f84f680ff) (w 0x1e2c03f807d0622 0x247424e8ed303a2 0x2d42d185d91102 0x179452c8a290e4a)) (q (w 0x66c1bb401f85a2 0x1b6c00f81390096 0xec00e83031452 0x1142bf401f91a6) (w 0x58a01dc3ab039a 0x17240be8cd501ca 0x273a03fc02901de 0x22e22581371cb2))) (q (q (w 0x29b4051ca150f31 0x210205dc44b026e 0x2fc31e40d99e8e 0xd6440e40bf8e7e) (w 0x3a342f2831f063a 0x24ec4a8873d0926 0x176446982d11102 0x39600f801d0b46)) (q (w 0x7fa01dc4bb0075 0x265c36f838504fa 0x8ac0d6818f0292 0x296407f8109195a) (w 0x28a42f2870b0e4a 0x1eca09ac2d1016a 0x1cfc39286db199e 0x128432c414f86ba))))) (q (q (q (q (w 0x1d040ed81d105d2 0x2f040de86cb0622 0xd0424a8149043a 0x1c9436d8a59132e) (w 0x17941c1831f063a 0x24ec16881351452 0x39405a88d31102 0x7c00e85a30bb2)) (q (w 0xc7414c8a8481cb 0x213c4388b99063e 0x168c2ec868f064a 0x2964115876d0e6e) (w 0x55644082d10bca 0xdba0aec041051d 0x35c0ae81d10256 0x9dc36883110f1a))) (q (q (w 0x202c14c829b063a 0x332460b889b1866 0x24ac0aa895506ee 0x1b6c52c822b1102) (w 0x28a42f287370e4a 0xc0c46982d10eda 0x7c00e85a30bb2 0xda454840d781ca)) (q (w 0x18ec427828b06b6 0x1cdc0998955064a 0x7406b88d30eda 0x316206bc0e5003e) (w 0x76c188412b88fe 0xc540a941338216 0x6bc09980010dea 0xd544cb8341092a)))) (q (q (q (w 0x1954250865b1aca 0x1b6c52c86591daa 0x2d451485e50e4a 0x7c12f858705a2) (w 0x607280d711a6 0xc7424a821d02f1 0x4d41ae8c33063e 0x4cc115888112aa)) (q (w 0x179439286db14b2 0xb4405a85d91452 0x742d188d30002 0x10a000c0d7003e) (w 0x52403e401f8192 0x7433780008087 0x2304198819e8003 0x231c00088cf0606))) (q (q (w 0x163c16080bc803b 0x169c316862b0eb2 0x18cc55983ad0bfe 0x2c4462802f0436) (w 0x1f4c181868f003a 0x2334464885b0bca 0x231c46988cf13ae 0x1db439b88d10552)) (q (w 0x142400e40bd8002 0x1fdc10d83f1013e 0x235434e81f31672 0x234c46888c7017a) (w 0xc0c46689d7119e 0x1b8c567876d0f6a 0xc0c033401d8002 0xd5c28b40bd8002)))))))) (q (q (q (q (q (q (q (w 0x6b40f080db054a 0x32b4545858f0e3a 0xb441158a290e4a 0x1cdc15485e514b2) (w 0xec430640d78eda 0x35c190891d059e 0x23ec3af8463080a 0x12c4115876d0f02)) (q (w 0x179452c86550cb2 0x1b8c567877d05a2 0x254419b89470b12 0x24ac3b687810812) (w 0x39643cd40db929a 0x20a4425844b026e 0x250c48c80b705c6 0x249c43c894b11ee))) (q (q (w 0x179452c82d10456 0x54e02087ba81cb 0x179452c86710f0d 0x13ac1ce87cc82ab) (w 0x19c418e801314ea 0x157c202877d01ae 0x195425881550ebe 0x1e0418185890cb2)) (q (w 0x8ac3718acf0eda 0x5562f28a5905a2 0x28fc306853107a1 0xc74231855f1886) (w 0xabc47a8177122e 0x1e040aa8875006e 0x2964168822b0eda 0x25120aac0e50bca)))) (q (q (q (w 0x2b3c3e9887d0442 0x2964168822b0dc6 0x1ca40cf415d8bca 0x5740aa89251222) (w 0x1a3c05e80db01ca 0x42f28a590606 0x3ea06dc01d05a2 0x294c082818712d6)) (q (w 0xf04035805d0526 0x193c0e281d30236 0x5f407f802d0622 0xd544d485a90452) (w 0x18cc36f83410292 0xc0c058802f0436 0x451486db0e4a 0xbe06d801d05a2))) (q (q (w 0xd1405b808b105d 0x13f44a488fd123e 0x66c4d9405d8002 0x1a741ae84311d36) (w 0x1db43da81b300ba 0x406d802f09fa 0x54c555405d803a 0x254c47c891b068a)) (q (w 0x13f4181805d0566 0x7400080db005e 0x36c01784fd1476 0x43718acf003a) (w 0x64407f8042803b 0x1eec29d402f8326 0x1e1c0178089013e 0x179452c85630eba))))) (q (q (q (q (w 0x51c03382d10052 0x760008303003a 0x2012021c3651bdd 0x1da02ec9490b8a) (w 0xab435940778002 0x35ac21f852f0c5e 0x196c0138053009e 0x196432a84b10946)) (q (w 0x29642b1877b0eba 0x17fc2fc8f450bca 0x2b3c1fc85e10bfa 0x12bc15340278dc6) (w 0x13c6b5852d087e 0xb2460e86d100a6 0xfe42f085ff004e 0x1d7405e88c11e8a))) (q (q (w 0x1b8c56785630ef6 0x275c46688c910b6 0x234415488c5119e 0x9e000876d0e6e) (w 0x168402184690fed 0x1bb41f880571182 0x9c46a81f31672 0x233c46888c50552)) (q (w 0x1cdc46488cd13ae 0x43718acf0eda 0x44a64027803a 0x15fc1e6826a8087) (w 0x42c27284b5077a 0x32fc3f281070212 0x4c1da848f093a 0x250c48c80430ce2)))) (q (q (q (w 0x1d74181887911ee 0x159c2b1877b0ed6 0x179452c82d10456 0x1bfc56f40438002) (w 0x1db439b82a90456 0xb442f28a590b12 0x217a027c35906ae 0x14e0d788671e8a)) (q (w 0x28a436d80d31365 0x13c045c2d10002 0x1b8c567894700a6 0x27fc2dd89bc809f) (w 0xed406b85a70636 0x4c3c38729080a 0x196432a865b0ce2 0x29643e983030b12))) (q (q (w 0xb443718acf0bca 0x28e4297874680a7 0x209c00985150afe 0x23d448b83210ce2) (w 0x10c0278053006e 0x9c05e868f0606 0x252a021c001003a 0x4347804302ba)) (q (w 0x66c0284043804e 0x4c4a4891700ba 0xc0c03b867100a6 0x10c05e84fd003a) (w 0xaca013c0270002 0x4181802705ae 0x7e00f88d2804f 0xc24564404381c6)))))) (q (q (q (q (q (w 0x144c46083b50e52 0x446688cf118a 0x1d242338a42809f 0x22404f80518a76) (w 0x13c1688787005e 0x1d7418182b30086 0x42f28a590ac6 0x9c05a8029003a)) (q (w 0x1bfc1698ade803b 0x93c00c802785b6 0x227418e83c904fe 0x23440e781dd0b7e) (w 0x23344eb8acb119e 0x1cdc181885b1192 0x1f4c51487190eda 0x7400085e514b2))) (q (q (w 0xc0c060894a80a7 0x14c52c82d10456 0x253400085e5003a 0xe04656405d8002) (w 0xb4408781dd048a 0xaa4061827e80ef 0xd5c1ac8077128a 0x894572810f0902)) (q (w 0x14c168822b00ba 0x1c643b687370606 0x179452c8a290e4a 0x262a029c68f003a) (w 0x135416d865905ca 0x16fc085810904fe 0x23441dd81dd1536 0x23344eb8acb119e)))) (q (q (q (w 0x28a438c83031192 0x42f28a590fa6 0x544a5405d803a 0x1c9438c876d0e6e) (w 0x179452c8a290db6 0x174347801d0002 0x148a00ac053016a 0x2de1128ae51786)) (q (w 0x14c05a805d002a 0x11344604015803a 0xfc421d84550112 0x2ce43c883c9075a) (w 0x234446a81dd1536 0x1ed446689d7119e 0x1f4c51487190eda 0x43718acf0bca))) (q (q (w 0x2532029c015003a 0x74000894b01e6 0x1dc27f405d80a6 0x2d2060c2d1044a) (w 0x53c1ae81dd012a 0x21e44a7894300ba 0x14c168822b0182 0x1b6c52c801d002a)) (q (w 0x28a42f287190e4a 0x234c33780158002 0xd6c05d884e803b 0x168c01b808b151e) (w 0x5400e866f00a7 0x134084815080bb 0x13943f484d917ca 0x59c2c0857f08aa))))) (q (q (q (q (w 0x12747d485270a5e 0x7c46088c507f2 0x2d442d88cf028e 0x158c3bd876b0eba) (w 0xcfc5c9401f8002 0x862026c09f01fa 0x3ea402b81090bbe 0x158c3bd86df00fa)) (q (w 0x2d424e8c071da6 0x63202bc5e514b2 0x15c0a48bc10146 0x15e1688303123a) (w 0xbc05580a50cde 0x17400a85a3003e 0x136026802e803f 0x6bc240405d828e))) (q (q (w 0xa7c605898c80fb 0x5244a88a290e32 0x54337894d15ca 0x5600e8001003e) (w 0x23c23385dd087d 0x212a00ec50f0d52 0x1fea00fc807033a 0x2122047c80503ea)) (q (w 0x23c0ce883d03ea 0x664426408f816a 0x8c62c40959056 0x1902011ce2b08fe) (w 0x95a051c1d3052e 0x22044a385890276 0x18a40458359129a 0x1b8c56787d30d1e)))) (q (q (q (w 0xb442f28a590456 0x14c00a800111a6 0x2ee469804d00a7 0x228a029c05311a5) (w 0x1e1c2b0801f08aa 0x3b4c02b85a30b12 0x2ac052809f123a 0xbc3ae8a590112)) (q (w 0xa416885630bca 0x2ec02983f7016a 0x14e00a800111a6 0x23c22a826b0b01) (w 0x73406c8d91003e 0x54000830300fe 0x1fe2a789e480af 0x251a011c0a10045))) (q (q (w 0x14c4a688d300ee 0x451487250e32 0x2a2c2a68c38811f 0x4cc440893b0b1e) (w 0x28a439283030026 0x13dc48e40bb85a2 0x4cc05d831f037a 0xd641ab86750026)) (q (w 0xc0c04582d115ca 0x22044a6893b11a6 0x4514872500a6 0xeb4095408f811e) (w 0x6a454d80d10fee 0x231c05dc8cd13ae 0x405a8015026a 0x3b405b88d28187))))))) (q (q (q (q (q (q (w 0x23e0298001011e 0x121415884c70305 0xd6c0a4884f0a9e 0x23c0458ae506aa) (w 0x44a688d3002a 0x33c40c405380a6 0x23e2a782f113ca 0x20e40cc819d09e1)) (q (w 0xdb2047c68f011e 0xc2c0fd80b78592 0x190422d81d303f2 0x1c742c7829704a6) (w 0x1c434780010606 0x1c9400a88c910b6 0x206419080cf9452 0x14c33781650aa6))) (q (q (w 0x35e5bc85c281a7 0x2b246d581fb07a6 0x190422d81d303f2 0x163c1b38363052e) (w 0x216c03886290e3a 0x1f4c46688cf1192 0xc0c00a80010bca 0x1d6415187f681b7)) (q (w 0x4ec40c836704aa 0x29644eb80db0642 0x446685e50fa6 0x232442d868f0c52) (w 0x19bc0698839002a 0xa6c05b40d380a6 0x1c742c7830b04a6 0x25e205bca290e4a)))) (q (q (q (w 0x5ea071c21f0532 0x1c742c780b706c6 0x5431489d70276 0x774464885b0d1e) (w 0x38c2f28a590fa6 0x233c4668a290e32 0x34c33780b78002 0x115c09d40d380a6)) (q (w 0x32b4051858e81cb 0x28a439280710002 0x3e142bd40a3802a 0x4dc12484650026) (w 0x8a422588f70ce2 0x2e6412a884b100e 0x249c4a182311052 0x1b6c03880010606))) (q (q (w 0x8ac2b1875d1452 0x14c2f28a5905a2 0x392079c321002a 0x28a436d8589094e) (w 0x8ac3718acf0fa6 0xc7c2f28a5905a2 0x3ee225814481cb 0x3ec51e8f1f144d)) (q (w 0x1a3c31480e5104e 0xc8400a8a290db6 0x19c40a140fb8146 0x301c43a896f0622) (w 0x28c07980fb035a 0x28a4392830305a2 0x14c06985e514b2 0x245a079c0530cde))))) (q (q (q (q (w 0x30e436f80fd89ee 0x7740ed835704ee 0x32b438e858f035a 0xb441158a290e4a) (w 0x34c07985e514b2 0x10ac1c08494820b 0x4c085899b0172 0xc4443c869b0ce2)) (q (w 0x1c6418181dd00ee 0x8ac51486db0e4a 0x1de2f28a5905a2 0x26344f1801701f9) (w 0x43c1ac8381037a 0x250c43a8225154a 0x41418e831f00ee 0x1c6400082d10456))) (q (q (w 0x34c2f28a591452 0x14c33780f300a6 0x115414b85b2802f 0x2dc06d80ce8173) (w 0x1d641b38838816f 0x13c440c82a305e2 0x233405b83210276 0x442d88c913ae)) (q (w 0x5c34780150c52 0x2de2f28a590fa6 0x1fc51e40a38146 0x279c0ee871d100a) (w 0x5c00a8cad0146 0x28a4392876d0e6e 0xbc42e9407f816e 0x1b6c11888290eb2)))) (q (q (q (w 0x2964168822b1452 0xc42051c3210bca 0x301c43a896f09aa 0x4c05180fb035a) (w 0x5c00a83030ce2 0x179452c8a290e4a 0x14c05b82d100fe 0xd6c08740a38002)) (q (w 0x28c03b89430952 0x2dc168807f0642 0x5c02980150002 0x4ea00bc0530cde) (w 0x275c46680c301c6 0x18a442d88c9028e 0x4076868f002a 0x29643e98a290e32))) (q (q (w 0x13203fc0170bca 0x5c2f287d30186 0x43c02640a380fe 0x1fc16880a30706) (w 0x13600b800101da 0x15c05f854f0f71 0x196c51481350086 0x2d404782d10f46)) (q (w 0x400b8015009a 0x228c22a853a80ff 0xa5402b87870112 0x158c3ae80010086) (w 0x2f0418881d30436 0x26cc0a486db0682 0x23c168807f0706 0x13401485e514b2)))))) (q (q (q (q (q (w 0x5c5148725002a 0x10c13e846e8087 0xd040a48bc10622 0x1fc1c383831366) (w 0x1c9436d808f05a2 0x41818a290e32 0x19bc00b8015009a 0xebc606401780a6)) (q (w 0xd744aa4043873e 0x5c469804d8116 0x1a641b0864680a7 0x187410d8ab30bf2) (w 0xe342c782971af2 0x15e3b687810e6e 0x1d6405880b907c9 0x154c4d485511072))) (q (q (w 0x15c190881904aa 0x233c46388cd11aa 0x14c00080170606 0x3944a44057802a) (w 0x35e430e407f910a 0x2f1461982970436 0x221412b407f80fe 0x1db439b889b006e)) (q (w 0xb4411586e3159e 0xde03f85e514b2 0xc0c02b82d109fa 0x400b80150c52) (w 0xd940bd405780a6 0x1db439b838d0b1e 0x2e8203fc5e50fa6 0x38c03f831d063e)))) (q (q (q (w 0x275c46688d503ba 0x18a442d88c9119e 0x1f4c5148719002a 0x1fe00080170bca) (w 0x1de4a18077029d 0x15c03f80c1129e 0x28a438c872500a6 0x51a02bc001002e)) (q (w 0x2d400a88c70176 0x42f287d300ae 0x30402e80568117 0x28a438c87250116) (w 0x402b80ed002e 0x15642658d8c80af 0x15fc12a8137037e 0xa5c40c8d790a2a))) (q (q (w 0x1c743ac8ab10636 0x15c46983b91352 0x17600a8001002e 0x13f401b80170099) (w 0x18a4181805d05a2 0xde00a8001002e 0xdc05e804f0169 0xda026c5e514b2)) (q (w 0xee407c404f888a 0x29402b80bd002a 0x13400b8037005e 0xde03f802f809e) (w 0x3044a780771299 0x28a43928719006e 0xde0178001002e 0x275c068847b0891))))) (q (q (q (q (w 0x1f4c00a80570606 0xbc00080170bca 0x10aa00ac037016a 0x77434d84951336) (w 0x253c4a1814f06ba 0x8ac09980c110f2 0xdc05a801505a2 0x1c9436d8a59005e)) (q (w 0x5c51485e50e32 0x3841cd40018002 0x19bc0004015891a 0x68c414400180a6) (w 0x2c40c94017900e 0xbe000816d0c46 0x24aa01bc0011175 0xdc260804d80da))) (q (q (w 0x40b6404f805e 0x13c02bc67700a7 0x433b88ba809f 0x19e017806680bb) (w 0x158c3bd8b371f51 0x1b8c56785e514b2 0x2c468f4077893a 0x19c339804e80ff)) (q (w 0x19c337804e80cf 0xff403485f0809f 0x18b42d340678052 0x263c1f883ad0bc2) (w 0xaac3fa85a1018a 0x1b8c25687d3159e 0x20dc45a85890bca 0x229445c88b70102)))) (q (q (q (w 0x13e017804f0002 0xc5c14a408b8cf2 0x1a403585a9011f 0x130404586c70b96) (w 0x13e017804f0162 0x13a045cdc10c15 0x13e02b802f00ce 0x1e3c4888077124d)) (q (w 0xfc403480eb118e 0x130436986c70116 0x19e058805780fe 0x103c4db808f0c95) (w 0x19c23d87ad0c32 0x2c4029804f005e 0xbc26d805680cf 0x2c4029804f00ce))) (q (q (w 0x14c33b80530ce6 0x13e23d8250805f 0x377202bc11d0325 0x24743cc8fa90292) (w 0x1b4c1f086c707e2 0xdc2b1877b0cf2 0x137202bc03700ae 0x251c3cc822301aa)) (q (w 0xb9c12788d31276 0x189c31282830502 0x2b405080a715ce 0x28a438c80570112) (w 0x4643cc4057805e 0x1a8c2c24067823a 0x2a7405a8dbf01b2 0x2a7c0c781490f32))))))))) (q (q (q (q (q (q (q (q (w 0x158c3bd80671696 0xa41f08037005e 0x29b40c8405780ae 0xa7c256884f00cf) (w 0x1a601788d312a2 0x2845738ee50501 0x1c6402b80690112 0x9fa034c02f1452)) (q (w 0xda03bc73d1142 0x1a6034807f9e26 0x23e04480a10cd1 0x1e6c051cc4d0d29) (w 0x64c2108119002e 0x7c6df879a802f 0x249c00b80a1014e 0x7e4e88216802f))) (q (q (w 0x2e4c4368e631085 0x3bc0518a5e816f 0x27bc1ad80b700ce 0x64408c8149003e) (w 0x1b400b81930842 0x15c01b8069005e 0x6746df883880cf 0x29c04787f710ba)) (q (w 0x1b400b80670142 0xdc0348a290e32 0xdc789802f00ae 0xb040b88574802f) (w 0x2e6443885370296 0x158c3c186f906b6 0x213c02bc76d0e6e 0x24ec440891d14da)))) (q (q (q (w 0x234c495806781d6 0x5c027803700d3 0x234c0338036809f 0x24b455e825e811f) (w 0x2552051c8011992 0x28c3e8880b1992 0x234c02780a1011e 0x5c017876d0e6e)) (q (w 0xa74140408f806e 0x284051cee51016 0x28a438c804f0112 0x13e03f802f011e) (w 0x6843cc8dbf109d 0x21b408c898480ff 0x36fc3cc408f9e26 0x1fc04787d10882))) (q (q (w 0xa400b83e11e26 0x2de000804f00b6 0x160461a85410619 0x23c23d89a10fa2) (w 0x2dc78986cf00fe 0x5c027802900b6 0x29b468a40178002 0x5e02e8016809f)) (q (w 0x20441b835b1d19 0x10d41f383a480ff 0x433988a4811f 0x53402440b7802e) (w 0x16141f88fa9067a 0xd6433886d307c2 0x158c3ac877b06ae 0x22e445a88ad053e))))) (q (q (q (q (w 0x2dc00b80011162 0x5c3398a9d005e 0x278c0eb88ac8093 0x22e456888b7053e) (w 0x124339802f0002 0x5a024c017016e 0x802024c0490cde 0x400b843500b2)) (q (w 0xa7401187f4816f 0x19bc3388bc5052e 0x5c01780b7117a 0x19cc0248001114a) (w 0x1fc45c4023802e 0x16a017c001114a 0x8c024c0010ce6 0x8e47d8017802e))) (q (q (w 0x7245e2825b0eb1 0x4542e4880b0556 0x360c46984e709d6 0x1ed41d180230d7a) (w 0x1b4c00b876d0f02 0x1fe2ec80370cf2 0xc0f780ab0105 0x2542041c67700da)) (q (w 0x1fe01b808300fe 0x1fc041c67300a5 0x22ba05bc92b00ff 0x1fc05b80010ce6) (w 0x433888ba80ff 0xd6445580dc816f 0x139c27582e70412 0x1cf474685c70eda)))) (q (q (q (w 0xa7c05b86d3021a 0x215c45888b91b36 0x5c03f8001114a 0xc9a05cc679016f) (w 0xb9c46984ed06b2 0x3a3435e85c70412 0x401184630e7a 0x1fc14f80b90da6)) (q (w 0xa7c44085008047 0x19cc011407f88c6 0x2dc3398951016e 0x213a011c001156a) (w 0x19e401b40b789e6 0x202c673895e8173 0x251c2e4801711f6 0x2f627188fa8177))) (q (q (w 0x2e436980bb01fe 0x2e600b85630ed6 0x169414980ab0f09 0xc6c16f40bb813a) (w 0x2ec14b896b0b1e 0x64a05dc09d0b92 0x2ec0f781b5014a 0x19e4369848f01fe)) (q (w 0x25142b1876b1236 0xdc05c809d11f2 0xda43fa40b9802e 0x19443ac88bd0556) (w 0x164456883706b6 0x1f6400088a50102 0x1dec51486db0eda 0x123c43040bb8ac6)))))) (q (q (q (q (q (w 0x19cc05d40bf90d2 0x22e205dc0230172 0x405c80bb0ce6 0xbe01780228173) (w 0x3c1c4c840bb8172 0x234c1ad884f0183 0x30e05c80bb1d1a 0x25c36985290325)) (q (w 0x251448d87850cf2 0x1dac061809d11f2 0x2ec78380170ac6 0x19e478d86d28187) (w 0x2e400b86b70eb6 0x2e606189510176 0x2e605c86730175 0x17240be86031b41))) (q (q (w 0x1c7428682971d16 0x20441b835b0eb2 0x8c00088a51172 0x2ee33b80b88047) (w 0xbc05c866f0046 0x3c1c02640238176 0xbc22f8022805f 0xbe011800100b6)) (q (w 0x17242d683170af1 0x366447d404d813e 0x2e605a836909ca 0x27c02683170669) (w 0x8c02d85c902fa 0x86c63a404d8002 0x22403082810177 0x1612030cd150842)))) (q (q (q (w 0x5c5398cef081a 0x27b403080230052 0x16c00b8a9d0d6e 0xbc14f80010046) (w 0x2c6400f4061809a 0x2e407f818f129a 0x402d8f07039a 0x5c2b1876b1452)) (q (w 0x5fc4e7401f8046 0x6440a489ef06ba 0x2c644c681190112 0x27b400f88d3129a) (w 0x16c78386b71452 0xbc14f80010046 0x12a00fc061009a 0x1e62017cd1514da))) (q (q (w 0x3bc6df804d8896 0x8c02d8393005e 0x3c6a017c01f0002 0x5c05a86b70eb6) (w 0x19dc00f802f0046 0x2544000802300b6 0xc8a00fc0230092 0x8e5e2889b0532)) (q (w 0xa4c01b81ef00d1 0xbe00f809f01c2 0x18600f801707b5 0x5c3c08a191255) (w 0x2a74030876d013f 0x92414a4061805e 0x1a400181ef0156 0x184029801f0b36))))) (q (q (q (q (w 0xbe017876d013e 0x14e00b8f0b0145 0xdc4698f0700cd 0x7c12f809e80c3) (w 0x24ac030876d153a 0x1c64495806100a6 0xbe02e802f1452 0x121c2b7832f0da5)) (q (w 0x234c48e828f109e 0x1f6436d877b0182 0x14bc3b68a290ac6 0x4246858300b2) (w 0x176017801f13ca 0x1366df83930099 0x1f1c209846109f5 0xf6c7b881bd129a))) (q (q (w 0x86c12682970406 0xcac27988710ade 0x1f6436d877b06be 0x158c147884f0e6e) (w 0x251c026876d1452 0x234c00f8037153a 0x5c47d88811276 0x19dc02e880b123a)) (q (w 0x3dc0294037806e 0x28a45e2871912aa 0xa74469802f003e 0x2dc01b805d1016) (w 0xdc469880b053a 0x398c67b402f80ba 0xde5c984371e0e 0x1084027809b08bd)))) (q (q (q (w 0xbc02d8dbf006e 0x3c1c2ad404d8002 0xbc441681a31016 0x16c00f8dbf009a) (w 0x3c42026c001005e 0x1b6c2b7404f9a8a 0x158c51487d90ef6 0x13409c884f0eda)) (q (w 0x136041802f805e 0x206c40f848f104d 0x1763d4856280a7 0x63a030c001156d) (w 0x1846d387f505d6 0x5cc00f83b9115e 0xbc35b875b116a 0x13400080171152))) (q (q (w 0x105c148875880cf 0x2b446b984a70bce 0x22f412f8a1b116e 0x205c01a89810046) (w 0x1cdc3c08ac100ce 0x18a454e876d0d6e 0x22c442b88a50092 0x7c01783b9115e)) (q (w 0x13400080171152 0x1ac2011c02f0cde 0x369c33781e50c1e 0xd541ac88bd0a5e) (w 0x1d4c38c875b05ce 0x1adc5128759178a 0xa7423280611452 0x22940248da50fea))))))) (q (q (q (q (q (q (w 0x7c01783b9115e 0x13400080171152 0x19bc0b740238046 0x8c40b806109da) (w 0xee400b8001115e 0xbc339802f003e 0x215c02b88ac802f 0x229400b88371162)) (q (w 0x160a011c00100b6 0x1fd401188af091a 0x20dc1ad8759053a 0x4452805b00b2) (w 0x19cc0268017003e 0x2344a44001805e 0x7e19c8000802f 0x2011c2d90001))) (q (q (w 0x8e4000402f86e2 0x1261208000806b 0x2026c1610001 0x57c000405782b2) (w 0x19e1a6800080c3 0x2034c3510001 0xdd40004083869e 0x27e1a98000811b)) (q (w 0x2051c34b0001 0x8ec00040b78282 0x30611b80008173 0x2061c3730001) (w 0x285c00040c58692 0x3465058000819f 0x2069c01f10b1 0x2d0400040d98faa)))) (q (q (q (w 0x37660d800081b7 0x2070cc730001 0x321400040e398de 0x3ce5ff800081cb) (w 0x207bc5910001 0x344c00040f98b2e 0x3f600f8d1c81f7 0x2082cd350001)) (q (w 0x1674000410d9a02 0x4ce0ab8000821f 0x209acd610001 0x7c72841398f42) (w 0x50670080008277 0xdb20a1c5cd0001 0x17d4000401f803e 0x51e0fb8000828b))) (q (q (w 0x20a5cf390001 0x264000414d8bee 0x53e79e80008133 0x20a8cdf30001) (w 0x17ec00041539e7e 0x55e77e800082ab 0x20accdfb0001 0x12dc000415d9752)) (q (w 0x5867a5800082bf 0x2019c0330001 0x1a9400041639bc6 0x59e461800082cb) (w 0x20b4c6210001 0x21dc00041718eee 0x5d65fa800082e7 0x20bbc2650001))))) (q (q (q (q (w 0x3a5400040a98152 0xae015800082f3 0x20bdc4a50001 0x315c00040f581ea) (w 0x2be057800082ff 0x20c1cf350001 0x60400041878c7e 0x62e0f580008303)) (q (w 0x201cc0390001 0x2bfc000418d940e 0x67679080008337 0x20adc15b0001) (w 0x107c00041898312 0x600380008343 0x1e45c84690fe9 0x24a44a983d71099))) (q (q (w 0x23f20d1c87d126e 0x24b200bc92d002e 0x324469841ad94de 0x22b47a288a8835f) (w 0x2a8408741b3916a 0x3940d78066836b 0x6d407b810e81cb 0xe5c35e883c81ef)) (q (w 0x6be77a8ac2821f 0x59a07bca9d01ed 0x20a06dc68d01b6 0x30c0a14167858a) (w 0x14dc52b40c3801a 0x162c5c4808a8287 0x6d60c580b10152 0x35aa0dec18b0cf5)))) (q (q (q (w 0xac22c41c58a6e 0x1d94430402b836a 0x1340a4814f01a2 0xac0c941b580c2) (w 0x2ac0ca402b8162 0x73e07581c9823a 0x23fc47581c5107d 0x50c41e41d19212)) (q (w 0xe4c3cc414391da 0x73c0e9c04d00c2 0x270a0e7c1bd1256 0xb40454037806e) (w 0x2a42d481890b16 0x5ba045c18b0162 0x2fc3bf40a989da 0x61c2bd80a50163))) (q (q (w 0x63c07f80530222 0x158c3b580130152 0x14a052c08b0316 0x65407f80bf8152) (w 0x2943b580ab0c3e 0x62c009808b0ac6 0x62601580f6814b 0x5240688bb3090d)) (q (w 0x756030804d00ae 0x17e452b80311231 0xc606e81350a5e 0x4d607f8113017d) (w 0x37415582ad02b9 0x1d4c2978e7712fe 0x4d432240dd8f76 0x158c3bd81d50ed6)))))) (q (q (q (q (q (w 0x62c00980a50056 0x207c6d287fe814b 0x78c1de41d788ca 0x42c083810907aa) (w 0x18343a3875d0ef6 0x249c2b1878f042a 0x22bc07b849d0fca 0xed4488886b1242)) (q (w 0x294015892511de 0x26c2052c18b0026 0x19cc05240f783aa 0x82c00540a5839e) (w 0x5fc0998f6f052a 0x22f41b5838e8017 0x22da084c081106e 0x1e7408441338366))) (q (q (w 0x59e1aa81668367 0x9cc341867f0085 0x1e14044895e839f 0x6442cf88610efe) (w 0x76606781370be2 0x70407882f10309 0x4c06781d90b82 0x186c052817d0316)) (q (w 0x6162f881910156 0x76e1c78ab10d75 0xc8455881670dc1 0x2ac0ca80ff00a6) (w 0x5d410d81870266 0x2b042b1876b0026 0x624045818b0d6e 0x14c558800682cf)))) (q (q (q (w 0x6540b980ff06aa 0x4ca003c5630ed6 0x20c10d835503b6 0x2b04514873f013e) (w 0x1443c341db8d6e 0x1c04481db058a 0x1d740be8167013a 0x7642f28a590ac6)) (q (w 0x62c009808b0312 0x61c1bf810c800f 0x187c11385f10386 0x1461dc8515019e) (w 0x3fc1aa8ab100a5 0x158c3b5819502e6 0x30c0118140821b 0x80429d84550426))) (q (q (w 0x158c3ae80a5039e 0x30e0c58189037a 0x209c41483070915 0x2ac41c685bb00a6) (w 0x20c14483551db2 0x1cfc2b1876b013e 0xf746bc41419452 0x30c0a0802305ee)) (q (w 0x59c0b6810d0112 0x144045818b0026 0x6f400381810312 0x2ac440d4007814a) (w 0x295c06840238e66 0x14542bf81370a5e 0x17f403940518292 0x246447687ff07ea))))) (q (q (q (q (w 0x295c00f89d31236 0x15fc2c7852f04a6 0x13bc2748ab10642 0x3fc02e805309ca) (w 0xafc216819308aa 0x1a3c2b1876b0dc6 0x7ec3d181b10592 0xc4698832d0cb6)) (q (w 0x1dec02f821b018a 0x296448181490ac6 0x62401580510bca 0x62c00981bd000e) (w 0x7a200fc0a502f6 0xe3c7058813052e 0x3941aa802f1562 0x7a018ca290e7e))) (q (q (w 0x5ec01881870156 0x1dec02f8061009a 0xac02881490ac6 0x4c0de80070312) (w 0x194a00fc0a50316 0xc652b8fa907f2 0x247c42089ff1669 0x1dec011803100e7)) (q (w 0x8e514873f0ac6 0x8c00f81cf044d 0x294009805f00a2 0x158c3bd80570292) (w 0x6f40c480070056 0x86c08240078316 0x1cbc0d780f506aa 0x14bc094853b1a86)))) (q (q (q (w 0x6fc2bf84550922 0x4c02e84e50b06 0x1db43ec85630eba 0x644326808901fe) (w 0x62c0be8185031e 0x6240158007014a 0x3fc46c857e803f 0x3bc52b85c90a5e)) (q (w 0x62c0098051152a 0x7c015c0570292 0x158c3b58007014a 0x614077401f837a) (w 0x7c1dc80150056 0x6f400385630ed6 0x218c4454007814a 0x14ac51783cd11d6))) (q (q (w 0x1dec297826b090e 0x4f407d40158ac6 0x66c0a680ef0636 0x345405c8dc9030e) (w 0x27c00381c902fa 0x7c2f8819c803f 0x1c0e980070392 0x34413389b0803f)) (q (w 0x1c339801e8057 0x2e057800a800f 0x7e48e8a4f090d 0x2c00380b70071) (w 0x2dc10681c08017 0xe4030804d000e 0x1c33780070016 0x4ea003c0070cee)))))))) (q (q (q (q (w 0xc2a005c24f1986 0x35a01cc2c9063a 0x1a2c38a8205043e 0xc7c005827e80a3) (w 0x2e14f8e8d12fa 0x22e35b89ed0501 0x22a052ca6302b9 0x2f8422880ab8112)) (q (w 0x132414b8261060a 0x1ab420084251ade 0x267410d80c50d62 0x1c553860f0342) (w 0xb344b740af953a 0x163c1048026816f 0x3b8c52c801904f2 0x2dc10f85e50fa6))) (q (q (w 0x28a439281dd0072 0xa0c14f80508033 0x1c9438c80390032 0x1f4c77183d31452) (w 0x660ee896f0bca 0x55a013c02f0af9 0x58c03b402f8816 0xd54033821b036e)) (q (w 0xe60ce80071d1a 0x24ac48e807512a9 0x49c20c852680a3 0x1d61db83ef175e) (w 0x5d203bc08d04e9 0x94059408d836e 0x51205bc191031e 0x2e60038191012e)))) (q (q (q (w 0x204a061c11f1d89 0x13407081531702 0x2e0441040c580c2 0x35e514873f021e) (w 0x3e2072c673033d 0x3d6001800505ba 0x3f406882c1029d 0x43605b800681f7)) (q (w 0x22c1aa821b02b9 0x654044829f1d1a 0x2404e80f9193e 0x1c07a80070172) (w 0x203c0e288208173 0x2e044ff82111b12 0x369424b873d01ae 0x2e40a4805f03aa))) (w 0x1dec26780070306 0x28a439f85630f06 0x173 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9334876754598251790471),(3,46),(5,435611610307816872533463741180366018592800),(6,98967590600851),(7,657604719695413264),(9,14362787926),(10,5132006769542598706350673698701318),(11,623991301299564728328202977312),(12,2515283741154743849222733937524768),(13,106391228158818840012849184),(14,911224825362320089969479507985),(15,104581381672694436585988122),(17,5111746638324042283702735799058458),(19,1139547611030438069),(20,1761313),(21,7018293143486995630733646770520090),(23,129207784562827),(24,856730678145897709939758587930),(25,1053945678844493871),(26,15772000427),(27,1008906932046676001),(28,11142657655127673806880),(29,1139539913441746977),(31,65289816583986525561307271),(32,14429692049),(33,9335151512112833700045),(34,1139532212229767201),(35,4381532852081048213366829793575056),(36,15771984011),(37,136349912006689),(38,1269899),(39,76171477234209775806546072),(40,12987642871352096653344),(41,103371644007149792791822358),(43,1286299),(44,14564114486),(45,12214255649),(46,1035941169899167766),(47,104580717400733504317603866),(48,1269907),(51,12617924778),(52,12617859226),(54,9150666050926625734753),(55,76171477229688580234477655),(56,139104395567159),(57,96723363430828594384265248),(58,31608697267856998721824394006034754561853567909898),(59,76473708761182573553754159),(60,1116976276310515735),(61,131950657454192),(62,166042362306595),(63,74957570239688160798171168),(64,123707273224246),(65,12617924762),(66,50033685356566),(69,26391433527310),(70,819739804375793798),(71,9335174030111171854543),(72,463901001343180814),(73,74962256289203565623631904),(74,1080949682677350433),(76,16644268166),(78,16107331696),(79,11946770586),(81,103366039781530),(82,76171182131347188052557994),(84,8486430115491700465689),(85,78618302996522),(87,1139543212648349851),(88,846820507706544108997773549590),(89,7600707155339020124207),(90,704545),(91,927826195298467887),(92,42041703724426486713819345974542917664),(93,1058470171071561771),(94,12618689965582583521302),(95,846820507706706246278457253910),(96,11611234443),(97,118207835938951),(98,792354167407133238030317772832),(99,12415533088),(100,136904298848413),(101,1062963870932803631),(103,1253523),(104,10402971738),(105,819739254083076150),(108,1053956124540297359),(109,9187523502580780433578),(110,344407132413691494811875076520136770592800),(112,100065961099318),(113,1286286),(114,2039894),(117,9150620989089882620001),(118,128657893703713),(119,85772108693537),(120,92918531571846),(121,9298240006267967471818),(123,104580348501865987698671750),(124,9335106441476708581423),(125,123155705282640),(126,123155705282656),(128,15052993577442018517068),(129,136354475507805),(130,6936795525814429106327),(132,96723363741593458931269664),(134,113260033605770),(135,72543149938059789604683808),(146,136345348136982),(149,132505044304017),(150,9298276029016866996376),(151,9150593952644885774368),(152,10335953035),(153,109416420787291612588195882),(154,846820507706706245731251658839),(156,1761427),(158,12684034080),(159,1121528813467590809),(161,7600761173242358120474),(162,76473191860486407596326959),(163,57128497300358411217584175),(165,846777345595490438),(167,10402971676),(168,1135006074090520730),(169,131951798304880),(170,1053940179675463727),(172,103366509641898),(173,12147990675),(174,103366308298922),(175,15772041355),(176,100616723710103),(177,12617703571),(178,129204831338635),(180,1080994218401956022),(183,8486430115491096485913),(184,15772123275),(185,103364428980366),(186,100066967896210),(187,139103321907373),(188,139104395952301),(191,12148097178),(193,2072733),(198,1695883),(203,123708950945945),(205,1286294),(206,100617327558790),(209,76171182081769104545677338),(210,123709555335325),(213,80273610948643),(214,1135030261869445181),(217,9298172423124954775584),(218,927826744383086699),(219,94018043199622),(220,98416089710726),(221,124804368777350),(223,15101264077),(224,95117554827398),(225,99515601338502),(226,104576031436796394391969818),(230,139103321661585),(232,856725237242064896876257919002),(234,1558368626775474263),(235,4981057798548893589528),(248,8264798949741574537249),(256,1139547611097399374),(263,871582331471045677205097463840),(264,8265105228602035347534),(266,47834259308566),(275,139104395993304),(281,247723820176318481),(286,1896151788471115798),(289,123709487816849),(291,1053936882281431087),(302,69520835506133846121111594),(305,128657894252640),(308,139103322103961),(309,139103322218696),(310,123709286916303),(319,1360149213027319846),(323,123709622419609),(326,1121525514932789455),(336,132506252402845),(340,1441214006856851488),(342,12683968544),(347,14832836817),(351,139104932864208),(352,53332421509149),(359,30226429398166602210934808),(366,100067639189650),(368,136903761952921),(374,121510599188622),(375,53332488683552),(378,1139531664017686696),(380,1035951069262037025),(382,166029410197518),(383,1139547061341618381),(384,1085491220020134100),(407,139103322169489),(417,569520124632220564321810636822),(419,4612122917624323768337),(436,139103322177681),(444,1139547061341741281),(452,9187564032779678744752),(453,175925887434800),(455,175925887369248),(458,1441182120482643985),(460,1117024653010133024),(461,132506252345520),(462,1824012830304206920),(467,139104932864207),(468,581901340000755290431814746247),(469,1139539913442271385),(487,136904298438801),(491,37782621648639761320222746),(493,1139543212648317134),(496,1058472370632253579),(497,29319808788878137319702543),(499,9187564045424532250829),(502,1085494517749325969),(522,436892599731879950),(525,623965305704486132838482395168),(529,113813212414094),(534,139104932864145),(535,1058459171928752262),(539,123155503128600),(545,1612415116274950179),(571,8486511197880870289497),(574,123708950847630),(577,8634085146068742012954),(579,1558296054712688666),(580,104580348465810799044780058),(583,12618036867212570648598),(587,106394327572166722704310384),(589,104580717481811492354056218),(606,1117024661265236065),(607,9335169510015715664027),(609,1080925489394802714),(614,75263749811297729922900116),(642,1139525618113151085),(643,103371422682249705900671031),(647,1360130521329647633),(656,1139547610761928917),(659,1558296054712647754),(665,4868347825001918953385699486392367),(668,136129065503743931046655107892832507150342),(669,100953940049993599566864398),(686,7140032177226189398194071995605024),(687,12987016787981905813536),(689,428),(690,3948067150369521066031),(698,1585320401323098144),(699,1585320401323032608),(739,62129386946608),(744,7600761199081552543776),(749,1053936882281472047),(754,420),(768,70730646913613844368941103),(786,1080943079433035808),(787,1080943079164600352),(797,1139547061341659341),(806,819739804778512417),(848,1711436585126035516),(864,11806479219253095694365),(872,15089887040847405711394),(878,104581381609634144050708506),(881,416),(894,83572547854352),(903,37783101309053563100700689),(906,463901001343385614),(908,3547439),(910,4026990624),(914,3547447),(916,13651072556336153288754),(921,1135020366264647741),(922,80273610948709),(926,62126165450784),(927,3547457),(929,1013424829015400495),(937,53332488618016),(940,4026925088),(942,3514703),(949,3514711),(950,413),(957,3514715),(959,1035908187906162790),(961,3514721),(962,1080944184179867760),(963,111834272426525270594928690),(972,136349240868998),(973,1053922586415644778),(977,1053968764427231282),(989,1080987069696835665),(990,702640715096104976),(1000,139104395993295),(1001,3449191),(1010,463920795304517711),(1013,1139531664219070610),(1016,129207784521837),(1033,684627416971264024),(1050,12282183827),(1072,927821796849270862),(1076,80273610948698),(1078,1008886590141939808),(1100,1121528813467541680),(1102,1441214007192444960),(1109,15200626076826045120544),(1140,1139540462124204220),(1153,24832032869),(1176,1035926881885814886),(1202,68722698223645),(1204,1008885487811043375),(1206,53332220182560),(1210,1135030815048302737),(1215,1080949679992873053),(1217,106394769969700992501547040),(1219,13892788359),(1232,132506252411087),(1235,1116992773346951200),(1240,963850593868234838),(1244,123155772473377),(1249,123155772538913),(1255,1134987379708313724),(1266,132506252443793),(1273,8486511180284925698087),(1276,436899196801646618),(1277,819735405792378934),(1279,83568923975735),(1292,106394770402106483938172960),(1294,1008919575892967457),(1295,1657386792527724591),(1298,30789479956497),(1300,432),(1302,32342566095827116572925966),(1303,50583642456090),(1307,113811735658631),(1312,1135035759427665981),(1314,111834272426486779701772304),(1315,114363102060679),(1319,138553498763357),(1322,1040445877024571527),(1323,50583642497050),(1324,3449203),(1328,1035927975893524519),(1337,1117016417008984216),(1341,8486511163792654278743),(1347,100615112966278),(1352,11807033179050565034016),(1354,85772108251169),(1356,96723363809133159824875552),(1358,1884387),(1364,136354474991645),(1368,32989040082969),(1373,2040035),(1374,1859767),(1383,3416427),(1385,132505044328583),(1393,1085491220020134095),(1395,131951059410991),(1396,113810661916807),(1398,14429905050),(1431,74962034905761082764812440),(1434,1441220603993653277),(1454,15101239504),(1458,114363102478471),(1461,1085491219147604103),(1463,8486466158589753508040),(1481,123155504037921),(1497,8264843986837359870045),(1501,14429593735),(1517,1139547061006074073),(1527,132506990739537),(1538,65289816507438526236926088),(1557,13892796561),(1564,14905419600110645796898),(1568,114363102224523),(1584,66498447057536491931697290),(1594,1058470171071824010),(1607,1085481323207401670),(1613,1135011021960085660),(1615,98416425255046),(1621,127007553347719),(1627,100615448510488),(1641,100615448510550),(1642,963870386017198219),(1655,15772434571),(1656,13892796551),(1658,113809789468807),(1674,12282183833),(1675,138548934877277),(1689,1135030815652741276),(1698,138553566240924),(1717,12765628834750780792858),(1719,121509860958346),(1725,53330005327897),(1727,1117015863091470423),(1728,1080981022584717456),(1729,1117015867252736089),(1746,10268844167),(1750,9298086833846011830353),(1751,7600761199081552486428),(1755,108202698242195238399959087),(1756,114912791191690),(1759,12282208403),(1764,100616790794378),(1774,100615649910926),(1775,12618581870388051640342),(1780,1139547061341356205),(1793,118211392782471),(1794,14429650968),(1802,8486430115490425069607),(1812,1117019163639275559),(1836,10537345171),(1858,819738704729284624),(1861,136351656902713),(1862,62126433886240),(1867,136349105922095),(1870,1135039057962598461),(1888,995412625906122888),(1890,84672462856327),(1895,623965910684152492540360851488),(1923,12282110087),(1926,113809789468811),(1928,9150598488137800417432),(1929,13893034119),(1933,827018908129880225243500044335),(1960,85771570913305),(1967,8486322008206566809616),(1972,596757829582516449792287637680),(2004,1558295504688332826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521636 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb7404183550c49 0x2cc64f819481af 0x3e400280f5800e 0x35e00380d70012) (w 0x4d424b89f304fd 0x23410d8ec51b4a 0x1dac267800702ea 0x28a438c85630f06)) (q (w 0x5cc10d80aa824f 0x4a61aa80ab80d2 0x49c04e829f113a 0x1c0b28a290e7e) (w 0x49e0c1866f01ca 0x2e607280270171 0x298405483e3101d 0x9fc04589f31c2a))) (q (q (w 0x2ec14f8a290e32 0x1e0c0ea8da5092e 0x52402685630ef6 0x1c0c180b9024e) (w 0x19bc54e80e5099e 0x5d410d825c8173 0x49e0b2810c8177 0x2e4093802701ad)) (q (w 0x97410d80dc81af 0x2b9c29980d700ae 0x19bc07280070172 0x72c12340b98ce6) (w 0x35e0aa817505ba 0x37600380f502a9 0x3a32072c0630321 0x49e04e829f0252)))) (q (q (q (w 0x232094c09b0321 0x4de00381270262 0x4da09dc565124d 0x2407a41378252) (w 0x97410d8175013e 0x1c09b8ae70cde 0x1457380ba8283 0x1c33781370282)) (q (w 0x1ccc2af81ac8177 0x158c0d187831d1a 0x2ec0a48057149e 0x27205cc0b9000e) (w 0xe43c240bb853e 0x2e633980b88073 0x203a09bc9ff1159 0xc84417882b0d82))) (q (q (w 0x6e405141419532 0xd540c680a3836e 0x5940608600829b 0x1c338808d02ea) (w 0x1c093866f0172 0xb3a060c0b919e2 0x295c17784991af6 0x28bc4fc829f08d6)) (q (w 0x54c07d87351766 0x52407e80e101a2 0x3ee0308057009a 0x115423c8505143d) (w 0x3ea409b4127800e 0xd540938b6507e2 0x369424b8e8d0e7a 0x158c3c1877b000e))))) (q (q (q (q (w 0x49e009876d0f6a 0x77423682c11091 0x2c4f98f5f14c2 0x2e51487190e7e) (w 0x1b4445581010035 0xb74019824b04c6 0xaa400585d9004e 0x28a439f80130eda)) (q (w 0x19c42f28a591206 0x189c31282e706aa 0x158c3c1820f0cde 0x24a44bf84c28017) (w 0x2e4093800a8037 0x1c6403e80fb00c2 0x4c00d829f1452 0x3040a480570ce2))) (q (q (w 0x1b04420400b800e 0x2c5278a57123e 0x28a4009873f0036 0x3040a480570ce2) (w 0x26c2005c673000e 0x33c046401b94ae 0x60c4dc89c30262 0x1f60c78191004a)) (q (w 0x22c05cc21b02e9 0x64404480c1853e 0x6a404b880881f7 0x9407d89290f0a) (w 0x249207dc18f0322 0xc3c0ee81a70cde 0x3ec06784370642 0x3fc02d8a290e4a)))) (q (q (q (w 0x3ee0058007031e 0x158c6d2877b03a9 0x2d402b89b91386 0x40433980fa8203) (w 0x1fc495400b8016 0x254404985a311f6 0x269a049c0070016 0x28c04e829f019e)) (q (w 0x1c1cc8355031a 0x246a07dc0930016 0x35fc74580850e7a 0x380c07f81130026) (w 0x1c04980fb19ea 0x2aa42bb40858016 0x158c3c1892b109e 0x3694236880a8127))) (q (q (w 0x254414f89a71256 0x21402b80990126 0x23ea042c00b000e 0x24ac03685a300fe) (w 0x1b6042800b000e 0x2c03684bd1251 0xd540a5406d810a 0x1a203fc0071d1a)) (q (w 0x377c4b684551882 0x3c3407f81151b06 0x1dac1aa867900fe 0x2c00385631d1a) (w 0x2c4a8808500da 0xd5410d806880db 0x2b9c04486250116 0x1b408e81951d8a)))))) (q (q (q (q (q (w 0x4ba036c085000e 0x43c6c18da50f76 0x1843cc86791256 0x1b402b8085009a) (w 0x3c4c00589510016 0x1b402680610f32 0x302036c00b010a 0x179411e8d830222)) (q (w 0x2c01480b5000e 0x644044818f01fe 0x2c4a8806d0202 0x20d468a80368017) (w 0x1b4080800b006f 0x1b61b58dae8017 0x259435085f90195 0x1d4c22a8daf06d6))) (q (q (w 0x1fe3b687d9149e 0x1fec4028565100d 0x216099825d053a 0x594098866f0172) (w 0x4c3718acf011a 0x149a049c0070ce2 0x1f9424e85350a72 0x207c417810b08ba)) (q (w 0x204440b881b104e 0x1dac05480bf1306 0x2e62b187830ef6 0x20844928107091d) (w 0x2e447788af1222 0x1dac3378abb07b6 0x159441440bf8ac6 0xd0a060c817104e)))) (q (q (q (w 0x30405488af020e 0x4c2f28a590f0e 0x22bc09d892481f7 0xb1407c80b911de) (w 0x240c05f866f01f6 0x4e400985e514b2 0x24c00480d5019e 0x232049c00b000e)) (q (w 0x2cd442740b982ca 0x3a2c50c804112aa 0x28a439f85630f06 0x5d4072808c8083) (w 0xbbc03b8102817f 0x4e46c1801300de 0x2fc06780930016 0xfb417a40e5800e))) (q (q (w 0x37422a852f02f2 0x25b4177806f02aa 0x360c009800901ca 0x33c049800b0272) (w 0x4e433d8007017e 0x24c49580bf0126 0x38541a38f5e80df 0x22400b828514c2)) (q (w 0x1c6409a81951d8a 0xf6c2b18a290ed6 0x19bc3388abb0026 0x5d410d800b000e) (w 0x3d7a00bc06f000a 0x24e0458285053a 0x30c0ca80890cea 0x140ba821b023e))))) (q (q (q (q (w 0x4ba05fca290e32 0x183c03b85af17de 0x1de005800707b6 0xc0968da5016d) (w 0xf6c03b8a9c8187 0x1c00b80bf0186 0x1c06b806f0016 0x5e03780050006)) (q (w 0x123c6c1866f08ed 0x3b146d280ff0a0e 0x1dac38c850f1002 0x2fc2b18a290026) (w 0x1c0ba821b1222 0x22bc477806f000a 0x19dc0754017802e 0xf6a037c0170ce6))) (q (q (w 0x1e0c50c80c3957a 0x1bc08e8ec50ac6 0x24ac00b800b0ce6 0x24aa037c0170ce6) (w 0x37633b867301d6 0x20143ff87290ff9 0x29643c3894d08ca 0x14ec339892b0bca)) (q (w 0x17943ae8a590f0e 0xb1404486790ac6 0x4747628155032a 0x1c33b80dd0006) (w 0x39674b875881bb 0x5e00b806f01b9 0x4440b18e8b0279 0xb147af830a80df)))) (q (q (q (w 0x2ac041829d0702 0x1c9439f8a9106aa 0x19c433a88bb1452 0x1c08d81950142) (w 0x1bf2041c0170172 0xe241d083cb0256 0x1c741c78297053a 0x1c088816306aa)) (q (w 0x28a439f800b002e 0x2ae15680aa81bb 0x19bc1f380dd031d 0x20c00580170172) (w 0xa74050880a8107 0x20c03780ab032a 0x33c400b80070172 0x13840ca4083802e))) (q (q (w 0x114a06ec0a10256 0x176c786806b09c2 0xd546f48069048e 0x1ae33880dd1522) (w 0x3ee7458a251015 0x1c06e81170ce2 0x3760c780170016 0x3e60038c9f01f1)) (q (w 0x63c0418017031a 0x42e03988ac8207 0x34c00780910efd 0x48c0c88089014e) (w 0x29e07381548123 0x1c33780910012 0x5c04180dd1856 0x1c0a68a908123))))))) (q (q (q (q (q (q (w 0x2446158a290e7e 0x360c02840d3802e 0x1e0c04880d30222 0x14608180dd0ac6) (w 0x28c048c29d0559 0x2912069c007001e 0x2ac16280dd853a 0x39e2f28a5902aa)) (q (w 0x35a028c051031d 0x20c0288003000a 0x19dc1f04051800e 0x19cc09081190f32) (w 0x22c07589688107 0x28404f821b0cee 0x3c340ca819d0112 0x20e00386730106))) (q (q (w 0x21b443484ed1d9d 0x1c6698cb7028a 0x5c041818d0232 0x14451b818f00a2) (w 0x35ac3cd4017802e 0x158c4e7877b07b6 0x2ecc39a81ab07ae 0x53c07e88610376)) (q (w 0x15c026814901a2 0x1b46d6405180c2 0x15dc0208da501ca 0x19d40578a4f1256) (w 0x1c33885630f06 0x2c00b805100ae 0x19bc03b892a80db 0x20e52b891c80ef)))) (q (q (q (w 0x5243378077003d 0x4c2b1877b00ae 0x210200fc01700da 0x219c48f807787ae) (w 0x3965278a571222 0x2964481801f015e 0x2c03680130bca 0x7e00b80570292)) (q (w 0x17946c180790479 0x14bc041406d8026 0x2a441aa80330fd6 0x1cfc038806d1b4a) (w 0x1dec009805f1452 0x36942ae406d8ac6 0x17c03680231256 0x1dec3c186750026))) (q (q (w 0x524003866f0ac6 0x5c028806100ae 0x6203cc01f0016 0x209c40880198b12) (w 0x22da041c8231052 0x22a441b88ad038a 0x38a418540eb915e 0x1c741aa8033058a)) (q (w 0x40e51487251d16 0x12fc0e382f3008d 0x1394019815d02b2 0x369454885d106aa) (w 0x28a439f80570206 0x11e0268247023e 0x248449380191249 0x19c4038804710d6))))) (q (q (q (q (w 0x1dec07580510d1e 0x11e0a480570ac6 0x19c403f8da50081 0x11c52786dd0906) (w 0x15c2b1877b00a2 0x10541ce40418292 0xe3c18e8c3904f2 0x11e514873f0e3a)) (q (w 0x14bc6db8a57122d 0x56406d87eb0b76 0x139c02383550066 0x2142e884e509d6) (w 0x2a422180c11b4a 0x2b3c2f287d30286 0x3ac03680710dc6 0x86c2f28a591206))) (q (q (w 0x2a40608da5010a 0x2b3c009849b0286 0x11e2b1877b0dc6 0x293c36e803100ed) (w 0x126c0a18443008e 0x296402080131206 0x158c2f2877b0fa6 0x1c028801f00f2)) (q (w 0x18402b81490016 0x369403f401f802e 0xbbc33c8d8312aa 0x19cc52787991256) (w 0x13400580070186 0x7c00b806100ae 0x11e33c801e8083 0x146030804d01ed)))) (q (q (q (w 0x295c0a184ed03ad 0x120c2bb857503a2 0x1b62b187830ef6 0x26c01e82b90199) (w 0x4bc22a85690ba2 0x249c2448900807b 0xbfc043803c80ef 0x5e433982470002)) (q (w 0x1b429780771a2e 0x11c2b1877b00a2 0x2c003801f0082 0x5c02b804d0292) (w 0x273c057879a803f 0x19d449883d70032 0x3c40e181c10356 0x3840a780fd0e6a))) (q (q (w 0x1340a4800b000e 0x24aa00cc01700c2 0x1e0c0578a4f0aee 0x11442b1840f08aa) (w 0x19c41e1842308a6 0x13400c80ad0cea 0x2c00f801700ae 0xd5454840198cf2)) (q (w 0x23c52a88e908fe 0x2b4c00380af0c1e 0x103c229403d815a 0x10652a83c508e2) (w 0xb841aa8ab10105 0x19fc17680430d5e 0x19ec100868300b2 0x1c347803d0082)))))) (q (q (q (q (q (w 0x28a439f8435009a 0x14448180e5015a 0x158c2f2877b14b2 0x15c0a4800b0026) (w 0x2e00c801f002e 0x3c4c0688bb30035 0x18400f80190016 0x5c0a4804d00ae)) (q (w 0x2e4067812c8017 0x644012802900fa 0x5e337800b031e 0x5a00cc0971725) (w 0x1c5453d40178cee 0x16c067843702de 0x27c10d8dc9036e 0x5c54e8cef193e))) (q (q (w 0x9404480b5000e 0x5e005818f0322 0x23400dc06302e9 0x1f4337812d0222) (w 0xa40c8818f004a 0x643cc401f8016 0x7c41a8d150cde 0x2c0c78191004a)) (q (w 0x287451682f88033 0x1594108401f816a 0x4c405880cf08ee 0x2d4014805b003e) (w 0x644012808901fe 0x6402e8037031e 0x5c07685630ed6 0x2d4003818f01fe)))) (q (q (q (w 0x5e00581010016 0x26e45c98e5903e1 0x63c0c880250142 0x2c00b8101031a) (w 0x5e09c80b88017 0x660018129016d 0x23f200dc01b01ad 0x2bb400b401f8836)) (q (w 0xda42728124802f 0x3fc009842d006f 0x2ea01ec00b031e 0x1d2020c52f13ca) (w 0x295c293821500aa 0x14c70a84e9093a 0x1bc337805d14c2 0xbf414289030082))) (q (q (w 0x1dac3bd871914b2 0x158c51485e50eba 0x3fc00980d50116 0x327c044809f0436) (w 0x2c003818f0322 0x1060b280b9002e 0x2a7412e83db15cd 0x10c337806e8087)) (q (w 0x13341804047800e 0x35bc3f886a080a3 0x139457380510a5e 0x19bc54e805d04ba) (w 0x2c3b6806f0fb2 0x7c06f80e901fe 0x86c0238151000e 0x6540b9809f06aa))))) (q (q (q (q (w 0x4c02080b301ea 0x5c00380b902ca 0x6746e4809e802f 0x5c200fc131031e) (w 0x28a438c8039055a 0xe600380c315ce 0x1060ce81b7013d 0x17cc03281610329)) (q (w 0x57c0b88c9b04de 0x7c01c80410092 0x46405981948073 0x5c00f80390012) (w 0xf3c0374017800e 0x1c05c81650166 0x5c005819b01c6 0x11e02481608073))) (q (q (w 0x66c01c8dbf0082 0x2b9c0554017802e 0x30ac00387d10073 0x184c64d40498016) (w 0x27c0ae85ef014a 0x86c049405182fe 0x28a438c804900a2 0x19d454e8c2b000e)) (q (w 0x12608d81950112 0x3a2c3e8873d0139 0xe2029c00b000e 0x30ac0038053011e) (w 0x15633780fa80a7 0x32c44c85e916dd 0x1c3a18ae7052e 0x2a7402880ab0cf6)))) (q (q (q (w 0x30ac003805300aa 0x5c05c80490016 0x66c064806e8093 0x2c00b80b90092) (w 0xbe55e802e8093 0x1f44028cae70115 0x86c044814702a2 0x27c6ee8dbf0232)) (q (w 0xbc0ce814b0082 0x1c00b8c2b0092 0x3d7c18740178016 0x19d40998395005f) (w 0x1b8c39f8725159e 0x3fc3388e8b1452 0x6c0ba81950436 0x38140038017065e))) (q (q (w 0xdfc08240418016 0x63c0e081b70386 0x1cfc0a040498262 0x14e5738a290366) (w 0x289438e87bd1019 0x1963388e8b00ab 0x10602080070092 0x289439e82431011)) (q (w 0x10404082a10642 0x106003800b1c0a 0x12657381410211 0x1060208123031d) (w 0x1c00480a7031d 0x2a1c020c0170082 0xb1406e875880db 0x18c034809f06aa)))))))) (q (q (q (q (q (q (q (w 0x243405e80ff032a 0x17943b58a590cee 0x4c400386730ac6 0x213c74b896480d3) (w 0x1a4036406f92aa 0x20d400b80410cf2 0x63406940418082 0xe2034c0411856)) (q (w 0x28a439f8c2b00d6 0x1c08d819b00ca 0x1a40208c2b002e 0x1c33780e68073) (w 0x1a400480411856 0xe601c8013002e 0xa5c57387430735 0x30ac0038039134e))) (q (q (w 0x377201cc00b0082 0x10401c806901b2 0x2fc0034017802e 0xa747424039802e) (w 0x432020c25d00aa 0x19600b81290006 0x28a439f85210091 0x291c229847b0bd2)) (q (w 0x33d406483a9005a 0x19bc0ba8065015a 0x5c0948005000e 0x1c06b800b0072) (w 0x1a600b80050006 0x16e42dd85c712a1 0x11ec3a185eb0cf6 0xb4523845308aa)))) (q (q (q (w 0x1940568ae919ea 0x14005800702ea 0x35c0348039002e 0x5c0028003000e) (w 0x47467a80188007 0xe00380170006 0x63c08980b90035 0x1c68a8191019e)) (q (w 0x2542001c003000b 0x6644244017803a 0xf3c3378715104e 0x16c0028089000e) (w 0x327c04f821b003e 0x644012800b0262 0xf200cc003031e 0x644012801f0052))) (q (q (w 0x22a00ec003031e 0x13a016c07b053e 0xe6c15c800d02b6 0x6400e802d091a) (w 0x27c326821b006a 0x2240148007003e 0x2c0988c9f000a 0xc0c78191004a)) (q (w 0x1c0988c9f02aa 0x160c78191004a 0x1c059804702c9 0x140c78191004a) (w 0x3247a88826801b 0x33c002800b0cde 0x372402d8715036e 0x63464f809f0436))))) (q (q (q (q (w 0x2240c7800d004a 0x6600380030322 0xfac64785e90c85 0x11ec4d08f1107be) (w 0x6dc067801900a2 0x63464f809f0436 0xa40058007001a 0x63c0c880250112)) (q (w 0x3352006c0050006 0x2cc031802902c2 0x644002818f004a 0x6a00cc003000e) (w 0x2cc00480191a2a 0x63c0c88025000e 0x9b2004c00d000a 0x2cbc15b8c61098e))) (q (q (w 0x3bc06481a514e6 0x63400280290016 0xe00680030012 0x7040e1837f0145) (w 0x3e400180cf032e 0x940068009031a 0xe005818f0322 0x6dc0e1837f00cd)) (q (w 0x15c02681b90382 0x3ca002c00300c2 0x160c0df848d1b72 0x4c07f805d09ca) (w 0x3c1c04d8bbb0326 0x19bc2168a9d000a 0x260058003009a 0xc030804d085d)))) (q (q (q (w 0x2eec01b8012801b 0x26c0c980ff1e0e 0x3a741cc40198016 0x29cc5ae85588037) (w 0x6c00ec9e5091a 0x2eec74580190e7a 0x15c003800d1e0e 0x36004800b0006)) (q (w 0x1340a781991025 0x5ac1c5401b80c2 0x28a452b829f0e7e 0x7405a8095109e) (w 0x3c1c00c8e8b152a 0x2400680290036 0x15c0a4800b000e 0x244033400d8006))) (q (q (w 0x1c0dc81b7001e 0x660018061009a 0x1343378a9d18e9 0x19cc021401b8006) (w 0x19bc003801b0436 0x7607780488037 0x13463a821b0081 0x6c003866f153a)) (q (w 0x34001805701de 0xde4313401f8ce6 0x15c077800b000e 0x7c745800d0006) (w 0x15c0778626804b 0x3c6c4a840299d16 0x158c3ae8679121a 0x1c01286770186)))))) (q (q (q (q (q (w 0x7c037801f001a 0x15c003800d01de 0x17c009400d8006 0x1cfc06281411776) (w 0x15c2b18a290ef6 0x14f447e401f8292 0x2a540188487107a 0x8c02c4025816a)) (q (w 0x123433885830026 0x158c3bd8025003e 0x273a016c0570292 0x3c1c018c79b036a) (w 0x2c003842d005a 0x340018061009a 0xc84083802e805b 0x4c02f8083072a))) (q (q (w 0x3bc347866f0ce2 0x1c9439f8057005a 0x342b1877b1452 0xbe00380030292) (w 0x8c1ca8e050025 0x154742829d0366 0x2c514873f005e 0x3bc003800d0292)) (q (w 0x19cc0018057005a 0x18402680308047 0x27940b48bda805b 0x4c48e8a570a5e) (w 0x3c1c015402f94e6 0xda42b1877b005e 0x1840268149065e 0x2c011800d0006)))) (q (q (q (w 0x1b745dd81b48057 0x29046a2852f1e22 0x7c38e89e5091a 0x3a2c2b1877b004a) (w 0x1200fc0570292 0x1c015801f1e0e 0x8c00680030016 0xcc29787ea803f)) (q (w 0x1fd41aa8d6b00e2 0x1c7440387fb0ffe 0x158c3bd8029144a 0x3403081491d16) (w 0x7c0778023000e 0x2a1a012c00300ae 0xa60018061009a 0x196c35780151239))) (q (q (w 0xd5418c82c50f46 0xa74512838f0636 0x19e448689031016 0x28a42f2873f14b2) (w 0x47400081ed0cee 0x5dc12380290022 0x1340a4800b004a 0x3bc0118007001a)) (q (w 0x60018057003e 0x402b80ef00dd 0xc0038023003e 0x26004801a8003) (w 0x44c0c980211d81 0x240028d33001b 0xc02b85150afe 0x1242004c00b0002))))) (q (q (q (q (w 0x160c00c8d81007e 0xeac01d8227037e 0xc0308057039a 0x1ba008c00b0002) (w 0x1400acda50096 0x15c00380090022 0x3012004c0010006 0x2b9c01383e9018e)) (q (w 0x89c2a3826b008a 0x15c28a82bf0afe 0x73400380090006 0x202a008c00b0002) (w 0x1d744a688fb002e 0x1ed451487190ac6 0x18ec14340178eda 0x5a00cc00b044e))) (q (q (w 0x2c0e680070012 0x4600080110032 0x18402681b50f35 0x14bc3bd86dd001a) (w 0x14542bf8d330ac6 0x400180570292 0x3600880090016 0x3402b80150059)) (q (w 0x1c00080090022 0xe9c00540018006 0x3c4c4d340098002 0x2b423e80ef15ce) (w 0x1c00487d10132 0x4005800300ae 0x27ec119800e8013 0x36030804d1026)))) (q (q (q (w 0x72008cf130051 0x2b4514847d0e7e 0x15c00380050ce6 0x2c00480010006) (w 0x25d40778052802b 0x295c085401780ae 0x2b8c3b6852f0e6e 0x19c4339828d0026)) (q (w 0x244ba80ef0292 0x5400180570016 0x3ea403940198002 0xa5c3bd873f0366) (w 0xfc400985631452 0x2b4c5b586711ed2 0x524003800d0cde 0x15c004897501de))) (q (q (w 0x400580150006 0x3c4c543400d8032 0x4030804d001a 0x2aec052400d8006) (w 0x1c00880168027 0x2400080030016 0xf0c789867a800f 0x140568cab08a2)) (q (w 0x1c23d800d0012 0x1e6a002c0010016 0x4c00784550e1e 0x4fc4ba858302a6) (w 0x6dc02b86730a2a 0x1844e7853d0386 0x3440a7804d04d2 0x40058005130e))))))) (q (w 0x144c380990006 0x30002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h60 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521636 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3909,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),Z1874,Z2761⟩,⟨⟨Z288,(R Z4013 u60 60),Z288,Z288⟩,(R (R Z1153 u31 31) u55 55),Z2051,(R u123 Z3101 123)⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u82 Z1334 82),Z2255,Z3493⟩,⟨(R Z719 u80 80),(R u32 Z1617 32),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,Z1929,Z2800⟩,⟨⟨(R u79 Z335 79),(R Z4032 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1192,(R u57 Z2080 57),(R Z3201 u61 61)⟩,⟨⟨(R u79 Z557 79),Z4133,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1400 32),Z2283,Z3577⟩,⟨(R u32 Z793 32),(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨Z184,(R Z3951 u109 109),Z184,Z184⟩,Z1069,(R Z1983 u55 55),Z2904⟩,⟨⟨Z379,Z4053,Z379,Z379⟩,(R Z1233 u96 96),(R u98 Z2152 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z614 u80 80),Z4152,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R Z1469 u31 31) u61 61),Z2343,Z3620⟩,⟨(R u82 Z902 82),Z1789,(R Z2671 u60 60),Z3835⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2018,(R u57 Z2975 57)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u123 Z2216 123),Z3359⟩,⟨(R u79 Z658 79),Z1510,(R u63 Z2394 63),Z3706⟩,⟨Z937,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3914,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),Z1882,Z2776⟩,⟨⟨Z300,Z4017,Z300,Z300⟩,Z1158,Z2055,Z3112⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,Z1355,Z2259,Z3517⟩,⟨(R Z723 u80 80),(R u32 (R Z1627 u31 31) 32),(R u57 Z2499 57),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3935,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,(R u98 Z1942 98),Z2859⟩,⟨⟨Z342,Z4038,Z342,Z342⟩,(R u32 Z1200 32),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3223⟩,⟨⟨Z572,Z4137,Z572,Z572⟩,Z1428,(R Z2299 u61 61),Z3589⟩,⟨(R u32 Z797 32),(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4057,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1239 57),(R u98 Z2160 98),Z3319⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,Z1481,Z2368,Z3637⟩,⟨(R u82 Z909 82),(R Z1795 u97 97),Z2680,Z3845⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3998 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),Z2025,Z3007⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),Z2227,Z3392⟩,⟨Z679,(R u32 Z1515 32),Z2446,Z3721⟩,⟨Z949,(R u98 Z1838 98),Z2736,Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R u82 Z1007 82),Z1905,Z2782⟩,⟨⟨Z316,Z4023,Z316,Z316⟩,(R (R Z1179 u95 95) u119 119),Z2060,Z3190⟩,⟨⟨(R u79 Z539 79),(R Z4124 u109 109),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1367 u31 31) u59 59),Z2266,Z3538⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u32 (R Z1631 u31 31) 32),Z2541,Z3787⟩⟩,⟨⟨⟨Z139,Z3941,Z139,Z139⟩,Z1051,(R u98 Z1949 98),Z2878⟩,⟨⟨(R u79 Z346 79),Z4042,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1214,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,(R Z1442 u96 96),Z2330,Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),Z1752,(R u123 Z2629 123),Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),(R u57 Z2922 57)⟩,⟨⟨(R Z404 u80 80),Z4061,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1248 57),Z2174,Z3328⟩,⟨⟨(R Z639 u15 15),(R Z4163 u60 60),(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R Z1497 u95 95) u125 125),Z2374,Z3670⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),Z2692,Z3854⟩⟩,⟨⟨⟨Z261,Z4003,Z261,Z261⟩,(R u82 Z1121 82),Z2040,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z472,Z4106,Z472,Z472⟩,(R u82 Z1319 82),Z2236,Z3439⟩,⟨Z694,Z1533,Z2453,Z3726⟩,⟨Z961,Z1852,(R Z2749 u119 119),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u34 Z1916 34),Z2793⟩,⟨⟨Z330,Z4027,Z330,Z330⟩,(R u32 Z1184 32),(R u57 Z2070 57),Z3197⟩,⟨⟨(R u79 Z550 79),(R Z4128 u109 109),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1388 u95 95),Z2271,Z3543⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3795⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3945,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1058,Z1962,(R Z2884 u55 55)⟩,⟨⟨Z362,Z4046,Z362,Z362⟩,Z1227,(R u34 Z2134 34),(R u63 Z3266 63)⟩,⟨⟨Z607,Z4146,Z607,Z607⟩,Z1447,Z2336,Z3615⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,(R Z2643 u119 119),Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3984,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1093 18),Z2014,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4081,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,(R Z2193 u59 59),Z3337⟩,⟨(R u79 Z647 79),(R u32 Z1502 32),(R Z2380 u109 109),Z3683⟩,⟨Z926,(R u34 Z1813 34),Z2700,Z3873⟩⟩,⟨⟨⟨Z276,Z4007,Z276,Z276⟩,Z1132,Z2044,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z498,Z4110,Z498,Z498⟩,(R u82 Z1328 82),Z2250,Z3456⟩,⟨Z705,Z1546,Z2460,Z3738⟩,⟨Z967,Z1866,Z2753,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3911,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),Z1875,Z2762⟩,⟨⟨Z293,(R Z4014 u60 60),Z293,Z293⟩,(R (R Z1154 u31 31) u55 55),Z2052,(R u123 Z3105 123)⟩,⟨⟨Z516,Z4116,Z516,Z516⟩,Z1341,Z2256,Z3495⟩,⟨(R Z720 u80 80),(R u32 Z1618 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3932,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,(R u98 Z1932 98),Z2802⟩,⟨⟨Z336,Z4033,Z336,Z336⟩,(R u32 Z1196 32),(R u57 Z2083 57),Z3220⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,(R u32 Z1406 32),Z2289,Z3578⟩,⟨(R u32 Z794 32),(R u98 Z1737 98),Z2594,Z3805⟩⟩,⟨⟨⟨Z185,Z3952,Z185,Z185⟩,Z1070,(R Z1984 u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z383,Z4054,Z383,Z383⟩,(R Z1234 u96 96),(R u98 Z2154 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z615,Z4153,Z615,Z615⟩,(R (R Z1470 u31 31) u61 61),Z2345,Z3632⟩,⟨(R u82 Z903 82),Z1790,(R Z2673 u60 60),Z3837⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3995,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),Z2019,(R Z2991 u60 60)⟩,⟨⟨(R u65 Z441 65),Z4093,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R Z2218 u111 111),Z3378⟩,⟨(R Z669 u109 109),(R u32 Z1512 32),(R u63 Z2396 63),Z3716⟩,⟨Z940,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3916 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),Z1894,Z2778⟩,⟨⟨Z306,Z4018,Z306,Z306⟩,Z1167,Z2056,Z3113⟩,⟨⟨Z532,Z4120,Z532,Z532⟩,(R (R Z1363 u31 31) u59 59),Z2261,Z3521⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u32 (R Z1628 u31 31) 32),Z2511,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3936,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,(R u98 Z1943 98),Z2871⟩,⟨⟨(R u79 Z343 79),Z4039,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1202 32),Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z573,(R Z4139 u60 60),Z573,Z573⟩,Z1436,(R Z2300 u61 61),Z3591⟩,⟨Z830,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,Z1076,(R Z2006 u111 111),(R Z2911 u128 128)⟩,⟨⟨(R Z401 u80 80),Z4058,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1242 57),(R u98 Z2161 98),Z3321⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R Z1494 u95 95),Z2369,Z3639⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),Z2681,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3999,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2028,(R Z3013 u121 121)⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),Z2228,Z3397⟩,⟨Z687,(R u32 Z1516 32),Z2448,Z3722⟩,⟨Z950,(R u98 Z1839 98),Z2745,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3921,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1008 82),(R u34 Z1906 34),Z2783⟩,⟨⟨Z319,(R Z4024 u109 109),Z319,Z319⟩,(R (R Z1180 u95 95) u119 119),Z2063,Z3194⟩,⟨⟨(R u79 Z543 79),(R Z4125 u109 109),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u123 Z1382 123),Z2267,Z3539⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3789⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z1052,(R u98 Z1950 98),(R Z2880 u55 55)⟩,⟨⟨Z349,Z4043,Z349,Z349⟩,Z1215,(R u34 Z2128 34),(R Z3229 u128 128)⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,(R Z1443 u96 96),Z2331,Z3602⟩,⟨(R u18 (R u1 Z840 1) 18),Z1754,Z2630,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3981,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R Z405 u80 80),(R Z4063 u60 60),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1251 57),Z2179,Z3331⟩,⟨⟨(R Z640 u15 15),Z4164,(R Z640 u15 15),(R Z640 u15 15)⟩,(R (R Z1499 u95 95) u125 125),Z2375,Z3672⟩,⟨Z917,(R u34 Z1802 34),Z2696,Z3861⟩⟩,⟨⟨⟨Z262,Z4004,Z262,Z262⟩,Z1126,Z2041,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,(R u82 Z1322 82),Z2241,Z3441⟩,⟨Z695,Z1535,Z2456,Z3733⟩,⟨Z962,Z1854,(R (R Z2750 u119 119) u125 125),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3928,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u34 Z1917 34),Z2794⟩,⟨⟨(R u79 Z331 79),Z4028,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1187 32),(R u57 Z2074 57),(R Z3198 u61 61)⟩,⟨⟨(R u79 Z551 79),(R Z4129 u109 109),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1394,Z2273,Z3572⟩,⟨Z790,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3797⟩⟩,⟨⟨⟨Z172,Z3947,Z172,Z172⟩,Z1063,Z1971,Z2897⟩,⟨⟨Z374,(R Z4048 u60 60),Z374,Z374⟩,(R Z1229 u96 96),(R u98 Z2145 98),(R u63 Z3267 63)⟩,⟨⟨Z611,(R Z4149 u60 60),Z611,Z611⟩,Z1452,Z2338,Z3617⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,Z2647,Z3830⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3985,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z2015,Z2965⟩,⟨⟨(R u1 Z421 1),(R Z4083 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1273,(R Z2195 u59 59),Z3339⟩,⟨Z650,(R u32 Z1503 32),(R u63 Z2385 63),Z3684⟩,⟨Z934,(R u34 Z1814 34),Z2706,Z3874⟩⟩,⟨⟨⟨Z277,Z4008,Z277,Z277⟩,Z1135,Z2045,(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨(R Z509 u66 66),(R Z4112 u60 60),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1329 82),Z2252,Z3488⟩,⟨Z706,(R Z1547 u96 96),Z2472,Z3739⟩,⟨Z970,Z1867,Z2755,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),Z1877,Z2767⟩,⟨⟨(R Z296 u66 66),Z4015,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2053,(R u123 Z3107 123)⟩,⟨⟨Z520,Z4117,Z520,Z520⟩,Z1343,Z2257,Z3496⟩,⟨(R Z721 u80 80),(R u32 Z1620 32),(R (R Z2487 u80 80) u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3933,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u98 Z1936 98),Z2804⟩,⟨⟨(R u79 Z340 79),Z4034,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u32 Z1197 32),Z2086,Z3221⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,(R u32 Z1411 32),Z2294,Z3579⟩,⟨Z795,(R u98 Z1739 98),Z2597,Z3806⟩⟩,⟨⟨⟨Z187,Z3953,Z187,Z187⟩,Z1071,Z1988,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z386,(R Z4055 u109 109),Z386,Z386⟩,Z1235,(R u98 Z2157 98),Z3317⟩,⟨⟨(R Z616 u80 80),Z4154,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1471 u31 31) u61 61),Z2354,Z3633⟩,⟨(R u82 Z906 82),Z1791,Z2678,Z3839⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3996,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2020,Z3003⟩,⟨⟨(R u65 Z443 65),Z4095,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),Z2223,Z3382⟩,⟨Z671,(R u32 Z1513 32),(R u63 Z2399 63),Z3718⟩,⟨Z941,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R (R Z1900 u97 97) u109 109),Z2779⟩,⟨⟨Z307,Z4020,Z307,Z307⟩,(R Z1176 u95 95),Z2057,(R Z3123 u128 128)⟩,⟨⟨(R Z533 u15 15),(R Z4122 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3524⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u32 (R Z1629 u31 31) 32),(R (R Z2538 u97 97) u121 121),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3938 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,(R u98 Z1944 98),Z2872⟩,⟨⟨(R u79 Z344 79),(R Z4040 u109 109),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1211,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z584,Z4140,Z584,Z584⟩,Z1440,(R Z2302 u61 61),Z3594⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R (R Z2620 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3957,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R Z2007 u119 119),(R u57 Z2920 57)⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,(R u57 Z1245 57),Z2166,Z3325⟩,⟨⟨Z637,(R Z4160 u60 60),Z637,Z637⟩,(R (R Z1495 u95 95) u125 125),Z2370,Z3641⟩,⟨(R u82 Z912 82),Z1799,Z2690,Z3848⟩⟩,⟨⟨⟨Z244,Z4000,Z244,Z244⟩,(R u82 Z1119 82),Z2031,(R Z3015 u121 121)⟩,⟨⟨(R u65 Z450 65),(R Z4104 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),Z2230,Z3399⟩,⟨Z691,Z1525,Z2449,Z3724⟩,⟨Z951,(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3922,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u34 Z1910 34),Z2787⟩,⟨⟨(R Z322 u15 15),Z4025,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1181 u95 95) u119 119),Z2065,Z3195⟩,⟨⟨(R u79 Z544 79),(R Z4126 u109 109),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u123 Z1383 123),Z2268,Z3540⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3791⟩⟩,⟨⟨⟨Z146,Z3943,Z146,Z146⟩,Z1053,Z1958,(R Z2881 u55 55)⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,Z1218,(R u34 Z2131 34),(R u63 Z3235 63)⟩,⟨⟨Z599,Z4144,Z599,Z599⟩,Z1444,Z2332,Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,(R u123 Z2635 123),Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3982,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),Z2011,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,(R u57 Z1254 57),Z2185,Z3333⟩,⟨⟨(R u79 Z645 79),(R Z4167 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1500,(R Z2376 u109 109),Z3680⟩,⟨Z922,(R u34 Z1810 34),Z2697,Z3866⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4005,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1129,Z2042,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z491,Z4108,Z491,Z491⟩,(R u82 Z1323 82),(R Z2247 u60 60),Z3445⟩,⟨Z702,Z1536,Z2458,Z3735⟩,⟨Z965,Z1855,(R Z2751 u125 125),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u34 Z1918 34),Z2795⟩,⟨⟨Z332,Z4029,Z332,Z332⟩,(R u32 Z1190 32),(R u57 Z2076 57),(R Z3199 u61 61)⟩,⟨⟨(R u79 Z555 79),(R (R Z4131 u60 60) u109 109),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1395 32),Z2275,Z3574⟩,⟨(R u32 Z791 32),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3799⟩⟩,⟨⟨⟨Z173,Z3949,Z173,Z173⟩,Z1064,(R Z1979 u55 55),Z2898⟩,⟨⟨Z377,Z4049,Z377,Z377⟩,(R Z1230 u96 96),(R u98 Z2148 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z612 u80 80),(R Z4150 u60 60),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1455,Z2339,Z3618⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,Z2653,Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3986,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1095 18),Z2016,(R u57 Z2971 57)⟩,⟨⟨(R u1 Z424 1),Z4085,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1285 u121 121),(R Z2196 u59 59),Z3341⟩,⟨Z652,(R u32 Z1504 32),(R u63 Z2388 63),Z3686⟩,⟨Z935,(R u98 Z1826 98),Z2710,Z3875⟩⟩,⟨⟨⟨Z282,Z4009,Z282,Z282⟩,Z1141,Z2046,(R u123 Z3099 123)⟩,⟨⟨(R Z510 u66 66),Z4113,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1331 82),Z2253,Z3489⟩,⟨Z707,(R Z1548 u96 96),(R (R Z2482 u111 111) u128 128),Z3745⟩,⟨(R u18 Z971 18),Z1868,Z2756,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z984 18),Z1881,Z2768⟩,⟨⟨(R Z298 u66 66),Z4016,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1156,Z2054,Z3111⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1349,Z2258,Z3498⟩,⟨Z722,(R u32 Z1623 32),Z2488,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3934,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R u98 Z1937 98),Z2805⟩,⟨⟨(R u79 Z341 79),Z4036,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u32 Z1199 32),Z2094,Z3222⟩,⟨⟨Z568,Z4136,Z568,Z568⟩,(R Z1418 u60 60),(R Z2297 u61 61),Z3582⟩,⟨(R u32 Z796 32),(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3808⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3954,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,Z1991,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,Z1236,(R u98 Z2158 98),Z3318⟩,⟨⟨(R Z617 u80 80),(R Z4156 u60 60),(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1473 u31 31) u61 61),Z2367,Z3635⟩,⟨(R u82 Z907 82),(R Z1793 u97 97),Z2679,Z3840⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3997 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2021,Z3004⟩,⟨⟨(R u65 Z446 65),(R Z4099 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2224,Z3384⟩,⟨Z675,(R u32 Z1514 32),Z2435,Z3719⟩,⟨Z948,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3918,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R (R Z1903 u97 97) u109 109),Z2781⟩,⟨⟨Z310,Z4022,Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),Z2059,Z3177⟩,⟨⟨(R Z534 u15 15),Z4123,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3536⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u32 (R Z1630 u31 31) 32),(R (R Z2539 u97 97) u121 121),Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1048,(R u98 Z1948 98),Z2875⟩,⟨⟨Z345,Z4041,Z345,Z345⟩,Z1212,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z588,Z4141,Z588,Z588⟩,(R Z1441 u96 96),Z2329,Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),Z1751,(R u123 Z2622 123),Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3959 u60 60),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),(R u57 Z2921 57)⟩,⟨⟨(R Z403 u80 80),Z4060,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1247,Z2170,Z3327⟩,⟨⟨Z638,Z4161,Z638,Z638⟩,(R (R Z1496 u95 95) u125 125),Z2371,Z3661⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),Z2691,Z3849⟩⟩,⟨⟨⟨Z249,Z4002,Z249,Z249⟩,(R u82 Z1120 82),Z2039,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z460,Z4105,Z460,Z460⟩,(R u82 Z1316 82),Z2232,Z3422⟩,⟨Z692,Z1532,Z2452,Z3725⟩,⟨Z960,Z1850,(R (R Z2748 u119 119) u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1010 82),(R u34 Z1911 34),Z2788⟩,⟨⟨(R u79 Z328 79),Z4026,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1182,(R u57 Z2067 57),Z3196⟩,⟨⟨(R u79 Z545 79),(R Z4127 u109 109),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u123 Z1387 123),Z2269,Z3542⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3794⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z1057,Z1959,(R Z2883 u55 55)⟩,⟨⟨Z361,Z4045,Z361,Z361⟩,Z1224,(R u34 Z2132 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z601,Z4145,Z601,Z601⟩,(R Z1445 u96 96),Z2333,Z3614⟩,⟨(R u82 (R u65 Z862 65) 82),Z1764,(R u123 Z2640 123),Z3827⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3983,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z2013,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4079,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1262,(R Z2191 u59 59),Z3335⟩,⟨(R u79 Z646 79),(R u32 Z1501 32),(R Z2377 u109 109),Z3682⟩,⟨Z924,(R u34 Z1811 34),Z2699,Z3868⟩⟩,⟨⟨⟨Z275,Z4006,Z275,Z275⟩,Z1130,Z2043,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z497,Z4109,Z497,Z497⟩,(R u82 Z1325 82),(R Z2249 u60 60),Z3451⟩,⟨Z704,Z1545,Z2459,Z3737⟩,⟨Z966,Z1860,(R (R Z2752 u119 119) u125 125),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3930 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u34 Z1922 34),Z2799⟩,⟨⟨(R u79 Z334 79),Z4030,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1191 32),Z2077,(R Z3200 u61 61)⟩,⟨⟨(R u79 Z556 79),(R Z4132 u109 109),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1399 32),Z2281,Z3575⟩,⟨Z792,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3800⟩⟩,⟨⟨⟨Z176,Z3950,Z176,Z176⟩,Z1065,(R Z1982 u55 55),Z2901⟩,⟨⟨Z378,Z4051,Z378,Z378⟩,(R Z1232 u96 96),(R u98 Z2151 98),(R u63 Z3272 63)⟩,⟨⟨(R Z613 u80 80),Z4151,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1464,Z2341,Z3619⟩,⟨(R u82 Z901 82),Z1779,Z2654,Z3833⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2017,(R u57 Z2972 57)⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1286 u121 121),(R u123 Z2204 123),Z3357⟩,⟨(R u79 Z656 79),Z1506,(R u63 Z2390 63),Z3688⟩,⟨Z936,(R u98 Z1827 98),Z2719,Z3880⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),Z2047,(R u123 Z3100 123)⟩,⟨⟨Z512,(R Z4114 u109 109),Z512,Z512⟩,(R u82 Z1332 82),Z2254,Z3491⟩,⟨(R Z718 u80 80),(R Z1552 u96 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3756⟩,⟨(R u18 Z972 18),Z1872,Z2757,(R Z3908 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
