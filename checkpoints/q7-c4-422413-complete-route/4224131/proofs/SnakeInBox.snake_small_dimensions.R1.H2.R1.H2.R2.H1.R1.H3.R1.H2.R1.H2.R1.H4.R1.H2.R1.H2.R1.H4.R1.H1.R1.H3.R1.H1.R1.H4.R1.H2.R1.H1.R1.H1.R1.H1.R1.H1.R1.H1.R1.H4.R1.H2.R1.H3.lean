import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2560127 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436374118) (lf 90119) (lf 90119)) (lf 3288702989) (lf 14832803989) (lf 1056881)) (node (node (lf 17043571204103) (lf 14362124374) (lf 17043571204103) (lf 17043571204103)) (lf 8929061900174174208146) (lf 63229100089443) (lf 3424567)) (node (lf 84023517438318590189256710) (lf 68723839311901) (lf 1630362445917470762) (lf 3178857)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 134706483716307) (lf 10200793112))) (node (node (node (lf 2617368583) (lf 15369355310) (lf 2617368583) (lf 2617368583)) (lf 1071953480082866318) (lf 8120885333) (lf 3383707)) (node (node (lf 44533509398543) (lf 16643981413) (lf 44533509398543) (lf 44533509398543)) (lf 170427993702422) (lf 2007269) (lf 3547567)) (node (lf 1269787) (lf 630857) (lf 1941613) (lf 3506545)) (node (lf 88859811084653856798556166) (lf 5436432399) (lf 112434676543674628493180980) (lf 138548666662936))) (node (node (node (lf 9740205152083657170950) (lf 133053121708086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524493969) (lf 14832787659) (lf 3490077)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 136351522816152) (lf 1071984270166999206) (lf 3457359)) (node (lf 12550627467) (lf 127008023060679) (lf 1080994218402152652) (lf 3187075)) (node (lf 7046766631) (lf 5436448785) (lf 8121131113) (lf 136349911810076))) (node (node (node (lf 11476770955) (lf 827456) (lf 11476770955) (lf 11476770955)) (lf 92484965266054652776169490) (lf 8389369933) (lf 3326247)) (node (lf 954862087250813074) (lf 103366643761306) (lf 136905372803303) (lf 3342685)) (node (lf 157232243359766) (lf 15638077641) (lf 132507192107185) (lf 10939924496)) (node (lf 58827831861259) (lf 16309199059) (lf 139104597410012) (lf 16643981342)))) (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 5839151127) (lf 3187075)) (node (node (lf 3154255887) (lf 131955757547606) (lf 3154255887) (lf 3154255887)) (lf 7852171315) (lf 133606435250403) (lf 3359035)) (node (lf 100615582834823) (lf 139100906021021) (lf 131407546245347) (lf 3391851)) (node (lf 1876137) (lf 6241755149) (lf 134156727894194) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 133052584837166) (lf 4765048839) (lf 4765048839)) (lf 35737416622125) (lf 8120885321) (lf 3178765)) (node (node (lf 79724190736521) (lf 128658296356966) (lf 79724190736521) (lf 79724190736521)) (lf 12282388631) (lf 56631493189671) (lf 3260741)) (node (lf 32437539397651) (lf 1679561) (lf 68726792478797) (lf 3424627)) (node (lf 127005338443943) (lf 1504246260973486094) (lf 136905641320629) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 97318457376912) (lf 14967005339) (lf 3473695)) (node (lf 10403111059) (lf 33539064422427) (lf 1071983720075411622) (lf 3277139)) (node (lf 10478164998020038606868) (lf 117661167575174) (lf 16175194343) (lf 3416479)) (node (lf 1384615) (lf 132505178579089) (lf 2072701) (lf 11677319198))) (node (node (node (lf 13624270987) (lf 16107044928) (lf 13624270987) (lf 13624270987)) (lf 100617462112403) (lf 16980353237) (lf 3326251)) (node (lf 30238247673875) (lf 35738222026805) (lf 136904835915945) (lf 3490145)) (node (lf 10805805208) (lf 1663051) (lf 1085498367919587536) (lf 9664200720)) (node (lf 102816082649227) (lf 16309182611) (lf 1139544861982818492) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 1360113478899417102) (lf 122609976533143) (lf 3285391)) (node (node (lf 25840603750407) (lf 15435874405) (lf 25840603750407) (lf 25840603750407)) (lf 12685058227) (lf 1876069) (lf 3277117)) (node (lf 118209782145159) (lf 1441222253865304112) (lf 130307900137643) (lf 3244397)) (node (lf 30239724216359) (lf 13758980237) (lf 68727597867123) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 12214337590) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 991305) (lf 3277077)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405017) (lf 1612345298024710182) (lf 3211591)) (node (lf 10404098780955983101962) (lf 1876173) (lf 68727060930605) (lf 3309941)) (node (lf 127005875364007) (lf 1712209) (lf 139104933028053) (lf 10469531676))) (node (node (node (lf 1006739467) (lf 126456320278586) (lf 1006739467) (lf 1006739467)) (lf 63225610018867) (lf 999920077649821850) (lf 3195173)) (node (lf 14161240211) (lf 1414163272302936090) (lf 62129454243881) (lf 3424599)) (node (lf 103914386186389) (lf 598087) (lf 16040911023) (lf 3408255)) (node (lf 1908905) (lf 1728595) (lf 14020102025498824900700) (lf 548894))) (node (node (node (lf 9887797121270329483274) (lf 14362001475) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 133602810945683) (lf 16980353181) (lf 3522863)) (node (lf 47832447000599) (lf 33539064504349) (lf 136904835670185) (lf 3260771)) (node (lf 352291) (lf 15772262603) (lf 1085497268139327664) (lf 15369109520)) (node (lf 837765199679471754) (lf 6241820755) (lf 1949918) (lf 524323)))) (node (node (node (node (lf 1543577607) (lf 11677466670) (lf 1543577607) (lf 1543577607)) (lf 131403384971407) (lf 118211594469526) (lf 3449251)) (node (node (lf 96216999387275) (lf 16107044965) (lf 96216999387275) (lf 96216999387275)) (lf 16443220149) (lf 958565) (lf 3440961)) (node (lf 1253401) (lf 581699) (lf 1071986469458690218) (lf 3375473)) (node (lf 56628540203047) (lf 15906611405) (lf 68727329415221) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 15369420854) (lf 13355901063) (lf 13355901063)) (lf 35737416572945) (lf 12691900401952093700120) (lf 3244315)) (node (node (lf 1543675923) (lf 138554169589866) (lf 1543675923) (lf 1543675923)) (lf 16711606425) (lf 131407143526567) (lf 3244363)) (node (lf 102814874558603) (lf 6912811079) (lf 139104396091627) (lf 3408249)) (node (lf 8486285992611741450374) (lf 925777) (lf 9150688575524852891828) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 136351925076026) (lf 5033287691) (lf 5033287691)) (lf 32439284424723) (lf 122059885199514) (lf 3326245)) (node (lf 10182981059645284720658) (lf 103916399583387) (lf 66528037642281) (lf 3211609)) (node (lf 8117414157133615939732) (lf 598025) (lf 13577380161132188991568) (lf 3539327)) (node (lf 58827831877675) (lf 12470386349580669698066) (lf 139104664527069) (lf 15435874334))) (node (node (node (lf 112159850864778) (lf 16107044931) (lf 112159850864778) (lf 112159850864778)) (lf 133603213598867) (lf 1827031) (lf 3309875)) (node (lf 30238650327047) (lf 35738221977629) (lf 1925227) (lf 3424615)) (node (lf 1400995) (lf 1679437) (lf 1666395641519816786) (lf 133050571571216)) (node (lf 4094009387) (lf 7852433429) (lf 8658067521) (lf 14362632278))))) (node (node (node (node (node (lf 548871) (lf 15704342563) (lf 548871) (lf 548871)) (lf 7315267629) (lf 1098999269653364884) (lf 8657969217)) (node (node (lf 1140973575) (lf 15369683030) (lf 1140973575) (lf 1140973575)) (lf 8929061901273685835922) (lf 106993846205060452603936802) (lf 3473719)) (node (lf 84023517546404981246148614) (lf 95509714816837451367415836) (lf 13355929156955920744490) (lf 3211625)) (node (lf 1384611) (lf 7315529805) (lf 134706483716275) (lf 10200834072))) (node (node (node (lf 4764852231) (lf 126455514972206) (lf 4764852231) (lf 4764852231)) (lf 1071953480082833550) (lf 712777) (lf 3211529)) (node (node (lf 10035389073414974177288) (lf 16644874360) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 170427993604118) (lf 1892455) (lf 3178821)) (node (lf 17044376608787) (lf 696397) (lf 68727060930667) (lf 3539313)) (node (lf 88859811120682653817520134) (lf 5436399631) (lf 112434676557187076642734132) (lf 10469228572))) (node (node (node (lf 84122371432583) (lf 136351656640566) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 14832787611) (lf 3359007)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 1531963) (lf 8781695141208057757862) (lf 3490127)) (node (lf 837755303000948874) (lf 118210990497927) (lf 1135037413930598604) (lf 3219847)) (node (lf 3288670217) (lf 7583965257) (lf 1693423836756607080) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 1876032) (lf 13624254603) (lf 13624254603)) (lf 92487031301390908245950482) (lf 6241755165) (lf 3162411)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 132506789404873) (lf 3318163)) (node (lf 157232243359758) (lf 14027399305) (lf 132507191877809) (lf 95667175669776)) (node (lf 90067113590792198824411146) (lf 16309215443) (lf 139104597409980) (lf 16912449566)))) (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 26941189349391) (lf 5839052823) (lf 3195139)) (node (node (lf 25840603750411) (lf 133055269191766) (lf 25840603750411) (lf 25840603750411)) (lf 7852236853) (lf 1053968771944571042) (lf 3391803)) (node (lf 118207768879239) (lf 139100905971869) (lf 131407546245323) (lf 3457387)) (node (lf 1876149) (lf 14027432139) (lf 134156727763122) (lf 102264782405656))) (node (node (node (lf 9597689991) (lf 136351119769646) (lf 9597689991) (lf 9597689991)) (lf 62125695688749) (lf 8120885273) (lf 3457297)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282290327) (lf 1612345848116297798) (lf 3293509)) (node (lf 32437539397643) (lf 1745097) (lf 68726792478765) (lf 3473779)) (node (lf 127005875314855) (lf 183623811153934) (lf 139104664576213) (lf 100066027552796))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 131953274978448) (lf 14966939803) (lf 3490079)) (node (lf 12013723795) (lf 32439015923739) (lf 1908841) (lf 3293523)) (node (lf 10478164998020038606860) (lf 126457260597382) (lf 16175194287) (lf 3539325)) (node (lf 15637749927) (lf 132505178546321) (lf 68727329366109) (lf 12214255646))) (node (node (node (lf 11476885643) (lf 16241279040) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 14832803997) (lf 3359023)) (node (lf 17044108140551) (lf 35738222026797) (lf 136905372803273) (lf 3514795)) (node (lf 10805805200) (lf 7181279307) (lf 1085498367919587504) (lf 9664225296)) (node (lf 129205167055019) (lf 1089988771796639890) (lf 1139544861982818492) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 1360113478899384334) (lf 122060220809414) (lf 3293443)) (node (node (lf 2080497671) (lf 15436914790) (lf 2080497671) (lf 2080497671)) (lf 16443154611) (lf 827491) (lf 3350935)) (node (lf 819738705199775878) (lf 175930450911292) (lf 131407411962027) (lf 3309933)) (node (lf 56628003282983) (lf 14832771277) (lf 66528306159701) (lf 10201374744))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 598041) (lf 3162391)) (node (node (lf 7674638256168252850312) (lf 131957099724906) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711606453) (lf 128108608643271) (lf 3293511)) (node (lf 10404224881745549475850) (lf 1876181) (lf 110016382146554406048989228) (lf 3342709)) (node (lf 127005338427527) (lf 663629) (lf 139104933028021) (lf 117658213859356))) (node (node (node (lf 1812045835) (lf 128655343566906) (lf 1812045835) (lf 1812045835)) (lf 32439150206995) (lf 122060556353690) (lf 3227941)) (node (lf 14161436819) (lf 1414162721943142426) (lf 66527500755017) (lf 3473751)) (node (lf 121508719763613) (lf 7047028807) (lf 1974385) (lf 3441023)) (node (lf 15637749897) (lf 63227757764691) (lf 14020102025498824900668) (lf 14362001438))) (node (node (node (lf 86321394720907) (lf 1876035) (lf 86321394720907) (lf 86321394720907)) (lf 102816619585683) (lf 139103053717661) (lf 3211569)) (node (lf 30238650327059) (lf 68723570860085) (lf 8855486620552901755048) (lf 3309923)) (node (lf 417827) (lf 13758980235) (lf 1990771) (lf 126453501706256)) (node (lf 1053937981793255562) (lf 7852433491) (lf 8658067577) (lf 1335360)))) (node (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (lf 792729753094504590) (lf 122060220711062) (lf 3482023)) (node (node (lf 96216999387271) (lf 16108003440) (lf 96216999387271) (lf 96216999387271)) (lf 1499191) (lf 1876195) (lf 3473729)) (node (lf 10268893333) (lf 614467) (lf 1071986469458493610) (lf 3408241)) (node (lf 56628003266567) (lf 14832738445) (lf 68727597867061) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 62126769446953) (lf 14967087315) (lf 3293467)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 16711590041) (lf 127008828350631) (lf 3293515)) (node (lf 10537361547) (lf 6912925767) (lf 132507057873101) (lf 3424633)) (node (lf 8486322021408760414342) (lf 663569) (lf 9298262528114529304756) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 63225878470707) (lf 1810525) (lf 3162407)) (node (lf 86321931657363) (lf 102816351084699) (lf 108807456308923179341512744) (lf 3178845)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 13577380161132188991536) (lf 85771570872336)) (node (lf 32438747488267) (lf 12470512450370236071954) (lf 139104664527037) (lf 15704342558))) (node (node (node (lf 112160656171146) (lf 16241279043) (lf 112160656171146) (lf 112160656171146)) (lf 6863008549520194945170) (lf 761937) (lf 3326259)) (node (lf 47830836371463) (lf 68723839311925) (lf 59930565173323) (lf 3457383)) (node (lf 1466531) (lf 5436448843) (lf 1666395641519816754) (lf 136349106503696)) (node (lf 3020251149) (lf 14832804051) (lf 8658034801) (lf 1876003))))) (node (node (node (node (node (lf 286739) (lf 16107044899) (lf 286739) (lf 286739)) (lf 7315365933) (lf 1761367) (lf 1056833)) (node (node (lf 25840603766799) (lf 126458199326806) (lf 25840603766799) (lf 25840603766799)) (lf 1482805) (lf 106994141352965631956762658) (lf 3506487)) (node (lf 100615582834835) (lf 103916399665309) (lf 1630362445917274154) (lf 3309929)) (node (lf 1482915) (lf 5436448781) (lf 134706483585203) (lf 10939990040))) (node (node (node (lf 2617434119) (lf 128654538260526) (lf 2617434119) (lf 2617434119)) (lf 1071952929991475342) (lf 991319) (lf 3293449)) (node (node (lf 10035389090457605750796) (lf 16912449637) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1396146124410372118) (lf 57731273482311) (lf 3195205)) (node (lf 17044376608779) (lf 827477) (lf 62129722712141) (lf 3359091)) (node (lf 100617059377319) (lf 5033746447) (lf 139104933028083) (lf 10469269532))) (node (node (node (lf 92918464454791) (lf 138550679928886) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 14832722075) (lf 3408159)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 33539064487979) (lf 1044962122311188646) (lf 3539279)) (node (lf 1286173) (lf 127007083520135) (lf 1135039063399366860) (lf 3375485)) (node (lf 7046832169) (lf 5436416017) (lf 16712114409) (lf 286750))) (node (node (node (lf 10403045515) (lf 15435874368) (lf 10403045515) (lf 10403045515)) (lf 92487031319405306755432466) (lf 8389369885) (lf 3195179)) (node (lf 1237015) (lf 102816283967642) (lf 132506789404841) (lf 3375457)) (node (lf 157232243326990) (lf 15638012041) (lf 132507057856721) (lf 100065222246416)) (node (lf 90068884478223274941366282) (lf 14430134419) (lf 139104597278908) (lf 11677319203)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 26941189316623) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 2080497675) (lf 136353804124246) (lf 2080497675) (lf 2080497675)) (lf 11363716799950764785684) (lf 1089997568963535010) (lf 3506491)) (node (lf 118209782161559) (lf 103916332548252) (lf 131407546245291) (lf 3178861)) (node (lf 125356406538402) (lf 14832738507) (lf 133605831098546) (lf 10201071640))) (node (node (node (lf 10134560903) (lf 138550143057966) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 991317) (lf 3490065)) (node (node (lf 7674566190327676371080) (lf 133056342933606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 100617327796375) (lf 1612345848116297766) (lf 3342661)) (node (lf 32437673615379) (lf 1876169) (lf 59930564993069) (lf 3539315)) (node (lf 127004935774343) (lf 183623811121166) (lf 139104664576181) (lf 102265050841116))) (node (node (node (lf 900812294652502150) (lf 12483076154) (lf 900812294652502150) (lf 900812294652502150)) (lf 1466419) (lf 14161633435) (lf 3522847)) (node (lf 14161207443) (lf 1414163272303001642) (lf 66528037642343) (lf 3342675)) (node (lf 10478164998020038557708) (lf 1646665) (lf 16040943847) (lf 3359103)) (node (lf 1450153) (lf 131955422757064) (lf 68727329366077) (lf 12482723870))) (node (node (node (lf 13624369291) (lf 16643981376) (lf 13624369291) (lf 13624369291)) (lf 102816485367955) (lf 16980353229) (lf 3457327)) (node (lf 30238650343447) (lf 35738222026781) (lf 136905372803241) (lf 3539297)) (node (lf 1335331) (lf 7181262859) (lf 1085498367919390896) (lf 117657408552976)) (node (lf 129204361715851) (lf 1744981) (lf 3129472) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 100067235512366) (lf 89070240874630) (lf 89070240874630)) (lf 1360112928808026126) (lf 999917328870719638) (lf 3326211)) (node (node (lf 3154239495) (lf 15704342629) (lf 3154239495) (lf 3154239495)) (lf 1548469) (lf 860261) (lf 3375425)) (node (lf 963853893275631750) (lf 1441222253865304112) (lf 129207851638955) (lf 3342701)) (node (lf 56628540153895) (lf 15906513101) (lf 66528306159669) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 991257) (lf 3211543)) (node (node (lf 7674638256168252833928) (lf 133056611369066) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282306713) (lf 128108608643239) (lf 3162443)) (node (lf 102814874558611) (lf 125358554317000) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 127005875298439) (lf 7583965261) (lf 136905641074869) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 131953878499386) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 122060556288154) (lf 3260709)) (node (lf 46732801122323) (lf 103916399648939) (lf 66527500754985) (lf 3490135)) (node (lf 6936696433977169445004) (lf 663625) (lf 62129722695729) (lf 3473791)) (node (lf 1400875) (lf 63227623530515) (lf 14020102025498824769596) (lf 827422))) (node (node (node (lf 112709673787531) (lf 15435874371) (lf 112709673787531) (lf 112709673787531)) (lf 133603213631667) (lf 139103053652125) (lf 3162419)) (node (lf 47830836371475) (lf 68723570860077) (lf 9150634525732254580904) (lf 3342691)) (node (lf 811043) (lf 15772246155) (lf 64329148555315) (lf 128652524994576)) (node (lf 1053944578863022218) (lf 761941) (lf 8658067569) (lf 1335363)))) (node (node (node (node (lf 4764803079) (lf 117659421818926) (lf 4764803079) (lf 4764803079)) (lf 1071953480082866342) (lf 999917328870719638) (lf 3514795)) (node (node (lf 79174434898054) (lf 16241279077) (lf 79174434898054) (lf 79174434898054)) (lf 30239992635415) (lf 1908965) (lf 3506497)) (node (lf 10805780629) (lf 680003) (lf 1062978719843958954) (lf 3457393)) (node (lf 56628540137479) (lf 15906480269) (lf 66528305913909) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 128655075131446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 14967087307) (lf 3326235)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 16711491737) (lf 131407143297191) (lf 3342667)) (node (lf 12550643867) (lf 6912794631) (lf 139104127639757) (lf 3449251)) (node (lf 1384489) (lf 7583965201) (lf 9298276040562678857908) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 548928) (lf 5033385995) (lf 5033385995)) (lf 63225610002451) (lf 8389369941) (lf 3211559)) (node (lf 99516339658901) (lf 103366643826858) (lf 108807751456828358694338600) (lf 3244381)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 13577380161132188794928) (lf 9663922192)) (node (lf 58827831894059) (lf 14430150867) (lf 139104664395965) (lf 16107044894))) (node (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 8929061901273753084066) (lf 193522637176912) (lf 3391797)) (node (lf 47832447049751) (lf 35738221912093) (lf 58830516477995) (lf 3506535)) (node (lf 1859747) (lf 6241755211) (lf 1666395641519685682) (lf 138548129792016)) (node (lf 7315234859) (lf 16443416787) (lf 1056889) (lf 1335397))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107462768) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433647) (lf 5839151175) (lf 3162371)) (node (node (lf 2080514063) (lf 128657222615126) (lf 2080514063) (lf 2080514063)) (lf 4094074931) (lf 106994141370980030466244642) (lf 3522871)) (node (lf 118207768879251) (lf 139100906021045) (lf 1630361895557480490) (lf 3342697)) (node (lf 1482921) (lf 7315628109) (lf 134156727894226) (lf 95667712540696))) (node (node (node (lf 4764917767) (lf 131953073193006) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 712729) (lf 3326217)) (node (node (lf 10035389090457605750792) (lf 16913309820) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282388647) (lf 57731273482279) (lf 3227973)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 62129722712109) (lf 3391859)) (node (lf 96218610196615) (lf 183623811153990) (lf 136905641320661) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 12482773050) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 14967005387) (lf 3440927)) (node (lf 12013707411) (lf 33539064487963) (lf 1071984270166769830) (lf 3162451)) (node (lf 51129237069837) (lf 127008023044231) (lf 16175194347) (lf 3391869)) (node (lf 11879653543) (lf 7583965201) (lf 16712106216) (lf 1335326))) (node (node (node (lf 11476787339) (lf 15704342592) (lf 11476787339) (lf 11476787339)) (lf 102816619602099) (lf 12839492372788570325020) (lf 3309867)) (node (lf 17044108140563) (lf 1548349) (lf 136904835915977) (lf 3408225)) (node (lf 88521223381137) (lf 1044949476249747592) (lf 132507057856689) (lf 102264245534736)) (node (lf 90068884532266470469812234) (lf 133605092909203) (lf 139104060407996) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 1360113478899417126) (lf 118211661586583) (lf 3260675)) (node (node (lf 3154239499) (lf 138552827412566) (lf 3154239499) (lf 3154239499)) (lf 1482931) (lf 1089999767986790562) (lf 3522875)) (node (lf 118209782145171) (lf 138551150149788) (lf 130307900334251) (lf 3195245)) (node (lf 1368103) (lf 15906480331) (lf 2007157) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 696345) (lf 3522833)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617260679318) (lf 1612345848116068390) (lf 3162439)) (node (lf 32437673615371) (lf 1745101) (lf 68727060930637) (lf 3178869)) (node (lf 100617059360903) (lf 183623408467982) (lf 134706483601589) (lf 10469507100))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 122060556353738) (lf 3178789)) (node (lf 12013756563) (lf 1414163272303001626) (lf 62129454243913) (lf 3359063)) (node (lf 121506840682651) (lf 5436416071) (lf 16040943791) (lf 3383707)) (node (lf 15637815465) (lf 114912656949392) (lf 68726792364093) (lf 524318))) (node (node (node (lf 13624500363) (lf 16912449600) (lf 13624500363) (lf 13624500363)) (lf 133603213615283) (lf 14832738461) (lf 3506479)) (node (lf 47830836387863) (lf 68723839311931) (lf 132506789159081) (lf 3162467)) (node (lf 319523) (lf 12175328511995280900106) (lf 1085498367650955440) (lf 9664503824)) (node (lf 129205167022219) (lf 696403) (lf 1958111) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 102266258800686) (lf 1105927) (lf 1105927)) (lf 131403519221931) (lf 122060220809366) (lf 3350935)) (node (node (lf 3154370575) (lf 15705350250) (lf 3154370575) (lf 3154370575)) (lf 2007221) (lf 893029) (lf 3408193)) (node (lf 963870385950048390) (lf 175930450911280) (lf 1071986469458690250) (lf 3285391)) (node (lf 30239724199943) (lf 14027432077) (lf 68727329415253) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 12214640694) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 8120770585) (lf 3293463)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 16711606441) (lf 131407277777063) (lf 3195211)) (node (lf 10537361555) (lf 1630279) (lf 110016824881924623227781164) (lf 3375481)) (node (lf 6715398561535624495238) (lf 663625) (lf 139104664330421) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 133053390143546) (lf 2885804043) (lf 2885804043)) (lf 63225475784723) (lf 120960373571738) (lf 3309861)) (node (lf 46732801187861) (lf 103916399648923) (lf 66528037642313) (lf 3539287)) (node (lf 8117288054694580748428) (lf 860233) (lf 62129454063665) (lf 3506559)) (node (lf 58827026571307) (lf 63227757748243) (lf 14020102025498287898684) (lf 1875998))) (node (node (node (lf 112710479126669) (lf 15704342595) (lf 112710479126669) (lf 112710479126669)) (lf 133602945163411) (lf 1135028616360984732) (lf 3277107)) (node (lf 47832446984211) (lf 68723570860061) (lf 9150666052578913616040) (lf 3359079)) (node (lf 1368227) (lf 128656552321162) (lf 63228563054643) (lf 131951059927056)) (node (lf 3288703019) (lf 958549) (lf 1056893) (lf 14362001443)))) (node (node (node (node (lf 1543626759) (lf 11677769774) (lf 1543626759) (lf 1543626759)) (lf 8781442908838841073806) (lf 712789) (lf 3547567)) (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 170427993702438) (lf 1941733) (lf 3522881)) (node (lf 720660063086346376) (lf 811075) (lf 1071985919098699946) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 5436432455) (lf 112434528969722038816768052) (lf 136349643374616))) (node (node (node (lf 22541129293831) (lf 131953610063926) (lf 22541129293831) (lf 22541129293831)) (lf 91882494582086001678942224) (lf 14967087259) (lf 3391773)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 136351657132200) (lf 1071984270166999238) (lf 3359055)) (node (lf 12550627475) (lf 98531217821732469624815622) (lf 139104396091597) (lf 3473785)) (node (lf 3288670247) (lf 7583965261) (lf 2039929) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 14362001472) (lf 5033517067) (lf 5033517067)) (lf 63225878437907) (lf 6241820701) (lf 3309863)) (node (lf 117108525703317) (lf 103366643826842) (lf 108807751488355205353373736) (lf 3293533)) (node (lf 17044242358287) (lf 13490512009) (lf 13577380161131920359472) (lf 9663963152)) (node (lf 58827026554891) (lf 133605092925651) (lf 139104127525053) (lf 16241279006))) (node (node (node (lf 1140973579) (lf 16912449603) (lf 1140973579) (lf 1140973579)) (lf 8929043885775664726162) (lf 1859683) (lf 3359031)) (node (lf 47832446984199) (lf 68723839311917) (lf 1630362445917470794) (lf 3539303)) (node (lf 827445) (lf 7315497035) (lf 1666395090623021106) (lf 85772107743256)) (node (lf 4094042157) (lf 16443482325) (lf 8658034753) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14d2463c3e30825 0x23262ac855f0406 0x2322465c3b9074d 0x5d425648c9892e) (w 0x8f43bd48cd82de 0x23463a786f6919f 0x1a54469c74f0c85 0x235e21a879691ab)) (q (w 0x1d3c34a48d9899a 0x22f421a879a91b7 0x1a7e30f869e91bb 0x235c45748df862e) (w 0xc5c30e869c91af 0x1cf439d48e18c96 0x170c471c6990e77 0x122425f48e5862e))) (q (q (w 0x23a63a7866a91cf 0x594475c8d30dc9 0x18843a685ec91db 0x1b943a7874c91df) (w 0x1d3c34448f18bda 0x1bee30d86fa8d13 0x1cdc2e148f38962 0x23de46d866a91eb)) (q (w 0x1d3447cc74f0e31 0x23f630f864c91f7 0x14d435387350e21 0x1bac3164535864e) (w 0x23fe0f582248c5b 0xb82480c199041d 0x58c108812103aa 0x190e31086430cd6)))) (q (q (q (w 0xb82335c8e90e31 0x8cc18b49038242 0x241e3ab85ec920b 0x19342f6861f0eb1) (w 0x19b438f86488c9b 0x242e17687bc9213 0x2436258818f055d 0x842487c10b0835)) (q (w 0x109442c491183ba 0xc5a48ac84b1227 0x9e400a49178d2a 0x1d0433a491982f6) (w 0x604131864f0ceb 0xc46177831084c7 0x174a48dc2970b79 0x24762f9859b05e6))) (q (q (w 0x1bda48fc35b0835 0x3b40b246f791f2 0x248e147827a9243 0x15a2492c6890d29) (w 0x6c426049278a72 0x21942a484e11253 0x21b443488191062 0x24b62d2858a9257)) (q (w 0x592497c5390a2d 0x24ce18a893191aa 0x24d64378309108d 0x1b9e3a387490dcd) (w 0x5249bc4eb0b8d 0x1bac37449398ff2 0x11f449ec69d1277 0x250638f86c0927f))))) (q (q (q (q (w 0x1e324a1c6050f9d 0x1bac36149458c0a 0x1a024a3c66f0d87 0x23ac23e49498c32) (w 0x1d1c3a4869691d7 0x4dc09d80149297 0x1a2e3a4868a929b 0x25324a7c605108d)) (q (w 0x524a6c13d0fde 0x1fcc00a49519026 0x1fbe3f780148fe7 0x196419386170d59) (w 0x25563a985ec92a7 0x84c4abc61b0cd9 0x1d3c33f49598d36 0x257630e868492b7))) (q (q (w 0x17824afc64b0546 0x1b424b0c49f0942 0x258e32386d18e7a 0x191a367c74f0d9d) (w 0x257415249659292 0x1fac00a495d8c96 0x19b438f87548fd7 0x259e109866d8bda)) (q (w 0xaba338c61f0ce1 0x11b419a49698362 0x25b621287e092d7 0x20d44b7c4251085) (w 0x25ce3a4874692e3 0x19da30ec61d0c95 0x184632a82650c22 0x1fe644187f90319)))) (q (q (q (w 0x178a4bac6a3064d 0x6324bbc49f0942 0x1962409c8a71026 0x162230bc1810c2e) (w 0x25e624d86598942 0xaba4bdc3e5082d 0x8724bec17702f6 0x16942c4497f83d6)) (q (w 0x260e24485189303 0x1afa4acc9590629 0x261e37289858e9e 0x262645884e1117d) (w 0x19224c5c5a50b8d 0x1384442498d9282 0x17f4436498f9112 0x154426349918c0a))) (q (q (w 0x6c411249938362 0xbbc17687c2932b 0xc5446d874c932f 0xbb43dc48db8bda) (w 0xbb442b499990a2 0x1334257499b8f7e 0x267e4708164933b 0x192430d86c10759)) (q (w 0x268e3f380149343 0x1f6a4bec97d0029 0x269e3ef89a58902 0x26a624d84a10b0d) (w 0x6e24d5c1e90441 0xd8427a41b982ee 0x1ee24d6c56d0ad6 0x26be42887d9024e)))))) (q (q (q (q (q (w 0x192e32586eb0ead 0x1c723abc64d02c9 0x1094415461b8c36 0x8c418b471d903a) (w 0x1ca639e87289363 0x26ce03080670155 0x922392c74f0e49 0x252c18949b5839a)) (q (w 0x26de1ee83349297 0xb7a4dcc49f0a85 0x1ce24ddc28f052a 0x1a54189473992e6) (w 0x249649282ce937b 0x1d0430349bf8626 0x604003864f1383 0x27160eb81df1387))) (q (q (w 0x1f824e3c4cb0b85 0x1d2439349c98b22 0x272e0ee82148e4f 0x1f8a4e6c18f0961) (w 0x23dc18a49c99392 0x181c00349cf8422 0x19fc15046078c12 0x25cc38d46098c42)) (q (w 0x19fe2c8857c8c43 0xc4a38dc3fb08ed 0x77441549d185ce 0x187c34749d390b2) (w 0x1a3e0cc84b08c3f 0x12360be849b0919 0x2756035806d0a3d 0x275e03380690a3d)))) (q (q (q (w 0x1afa4ecc5390a31 0x163c2f046bf91f2 0x276e29c85e091f3 0x11624b5c46912d5) (w 0x10524eec13f07ca 0x1d0432749df820e 0x23e24f0c1810d8e 0xb8247cc5790a42)) (q (w 0x4fc22949e38886 0x1c2e38f870a93cb 0xfaa384c7490e11 0x90411149e787fa) (w 0x27ae240850693d3 0xb324f6c5210bcd 0x19ac10849ef8c3e 0x1864340829e8cd7))) (q (q (w 0x1a060cc829e8c33 0x1b1a4f8c2270add 0x27ce35186c78e82 0x175a4fac7410d69) (w 0xf8c22c49f78a46 0x27ee291855c93f3 0x1eba37cc73d0df1 0xe3c1bb473d85ee)) (q (w 0x27fe036837693fb 0x16ea500c24d055d 0x219a501c5c7052e 0x13fa502c8650902) (w 0x163c2e348f991f2 0x13ca504c4cb140f 0x1572505c5c703a2 0x7240dc466b8cd6))))) (q (q (q (q (w 0x52506c2af0373 0x270435147858f0a 0x122a4e0c327000e 0x270a507c5510a9e) (w 0x16f2508c24f04b2 0x52509c5dd0532 0x128450141838306 0x9d41574a158b8e)) (q (w 0x286613a82e4942f 0x179a4a9c9530301 0x13c42e34a1b85ce 0x177414c830e89e3) (w 0x122e24d848a943b 0x12e0c4804b0669 0x287e2fb860510dd 0x105a390c6eb0e41))) (q (q (w 0xdc422a4a2187c6 0xffc2c34a2388da 0x289e1f08453144b 0x602514c1d10b8d) (w 0x15344c146118c22 0x11641c684529307 0x28b607781609457 0x1232517c2750b19)) (q (w 0x12242c34a318976 0x114c4ff844e9467 0xa844b2816493ff 0x17e41808312946b) (w 0xa4c2c285b8946f 0x150e1cc85429473 0x28ee28382cb0afd 0x13251ec52309fd)))) (q (q (q (w 0x15ba51fc02f06be 0x290e2f78a4189c2 0xb72522c5430ad1 0x582523c2930532) (w 0xac0264a49824e 0x58a525c0b50162 0x25c325c5ed0c96 0x293e29e8516949b)) (q (w 0x1622374c7210dd1 0xf0c2ac472184ea 0xdd428f4a51899e 0x29564c383a694a7) (w 0x6324b2c9650541 0x169c2c58a29051e 0x1c7252bc8210fce 0x156252bca5708f2))) (q (q (w 0x7bc50c4a598772 0x297627284c094b7 0x1d442f64a5f8356 0x1d1c3a4875094c3) (w 0x1d462e887478bda 0x174a356c6ad064d 0x6b452e4a638e8a 0x11f20d6c18d0a8a)) (q (w 0x1bdc2554a5d8762 0x1bde26683b90ab2 0x246236ac6eb0da9 0x3c0f841ef83de) (w 0x187c3ac4a6584f6 0x29a62f682d314cf 0x1a1a535c34b0825 0xa843ac86878d42))))))) (q (q (q (q (q (q (w 0xe420b4a6d8bda 0x14242f84a6f8826 0x295c22783ff0b0e 0x142428585f08a13) (w 0xb6c0f8450994ae 0x29ae5378a6a94af 0x295a538c3b90ab9 0x295e2c6851f00d6)) (q (w 0x132c3a986f90955 0x160c50547538bda 0xaf43c34a739042 0x16a40c68a75884e) (w 0x1bdc4158a730b16 0x207419d8a5708fe 0x113c22b85ef08f2 0xe641c785210fce))) (q (q (w 0x14f441688270bea 0x142419a853b1046 0x7bc53246f79042 0x12fc260803b0356) (w 0xa4c0c685bd09d2 0x15342c3858d0a3e 0xe3c29e86f70912 0x20843f38509066a)) (q (w 0x1bde15c87868a13 0x1e1c2d482bd0319 0x20843f384271416 0x20841f083350a76) (w 0x295e28483e3103a 0x1c72532c0fd02c1 0x295e28483e314ae 0x12aa47dc8fb0bd9)))) (q (q (q (w 0x7242604a73899a 0x6ac2604a7789d2 0x16a4135858894f3 0x1bde37b881494f7) (w 0x632353c6a7064d 0x109c53b87870576 0x20843f383e3103a 0x295c2a684890a12)) (q (w 0x156431085d094af 0x130401d83488c43 0xf8c38e4a7d897e 0x171a284ca570a12) (w 0x16942f04a5789c2 0x2a0623c8a6a94ff 0x1d343a786e508f9 0x1d3e1dc874d8bda))) (q (q (w 0x12aa541c96b14fd 0x1641b74a8588fe 0x1d0446583ad0d6a 0xc9c38f86a30d82) (w 0x17b4211841f0eaa 0x13e440f881b0772 0x208c19d88270c02 0x2074410833506f2)) (q (w 0x1aac19346a39502 0x163414985bc8d57 0x29ac38e46b58b0e 0x2a1e10185349503) (w 0x12ac25881c109bd 0x105c08387869513 0x13b40c64a8b886a 0x178c1c982910ad2))))) (q (q (q (q (w 0x151c2d28a7f0b16 0xeac4c3847c951b 0x17b2547c087130f 0x1d4c2b44a918eaa) (w 0x1c7c32481629527 0x21c1d68a958d82 0xf2422b87630242 0x17dc54983b10726)) (q (w 0x11e440e87c90676 0x1f9c546882d0be2 0xdc428b847f1042 0x27cc1934a8d8a8e) (w 0x2a4e2a385f093e7 0x109440e4a978d46 0x2a344158a9708f2 0x142441083350d46))) (q (q (w 0xc5440c46a39046 0x2a5e2a38a0a951b 0x17b254cc14108b1 0x2a5c2f84a6794ce) (w 0x2a5e35185a71042 0x178c1488a290319 0x20843f385f7105a 0xa8254dc5a70b16)) (q (w 0x1d4c2e34a9d81fa 0x2a6c23c881d0676 0x169c2c3847f152e 0x1a8e35188230a12) (w 0x299c16747539502 0x11e4351871c94cf 0xcec46546a38ea6 0x29bc06580148ea7)))) (q (q (q (w 0x1f9c38e8479082e 0x16342c385a700de 0x142424485171306 0xcd23f3c6a30a9a) (w 0x20843f3898386e2 0x1a8c244854d0a2e 0x13842b446a38a12 0x2a0604381628fcf)) (q (w 0x106c36083370759 0x1d5c3aa80e50e3e 0x5f424546c18bda 0xa060bd82808917) (w 0x16e20dbc177036d 0x12842dd45b98942 0x123e0be848e8b77 0x7c213fc17b04fd))) (q (q (w 0x5e40fa41f182f2 0x7ce0bc81f283eb 0xa0a0ddc1770375 0x5ec13e428382f6) (w 0x9ee0bd827a84fb 0x16f23aac4a11235 0x127c2a045bd8942 0x13ce24e84f28a83)) (q (w 0x151227bc49d09ed 0x127427a4545893e 0x246e0bd892289eb 0x283a491c47913f1) (w 0x128451c49f982fa 0x284e1ff8a12941f 0x136a0f2c17103c9 0x12642d044db892a)))))) (q (q (q (q (q (w 0xcfe18c833e8b43 0x79a1b7c31b06dd 0x125426e41e782e2 0x137e24a84de89bb) (w 0x167a2d1c4990b45 0x5cc132459f8932 0x9860b9826084cb 0x14da0cfc16f033d)) (q (w 0x125c2994537892e 0xf6e18e83da8a67 0x78a1ecc31d07b1 0x5bc0d141e382e2) (w 0x6860b781a08347 0x120a242c1750909 0x5d4243448382ea 0x98e0b98262890f))) (q (q (w 0x245a4e2c1711389 0x340d649178bfe 0x184e3098006835b 0x1a30ac615000d) (w 0x1834003460b8c16 0x1e30780068c1b 0x602307c64f0301 0x194c0c0464f8ca2)) (q (w 0x194e32a81808ca3 0xa320c0c6570301 0x1a94193428d8cfa 0xc9e35483268cab) (w 0x18fa2f6c7590bd9 0x1d24146463f8e92 0x18ae38f862a851b 0x18ba320c6eb0c81)))) (q (q (q (w 0x1d04377462f8d42 0x19f63a086ae8caf 0x196a319c7410c65 0x1d04331465b8e82) (w 0x1a863a1870e8cc7 0x1ada332c7430cc9 0x1d0c30546a58e86 0x193e3a1864e8c17)) (q (w 0x183232ac7430ca9 0x1cd4328460d8e6a 0x1a9e39a86a68ca3 0x1a354c7170de1) (w 0x1c5c32940078e2e 0xc9e38b83268ca7 0x18da312c6e30c49 0x1b8c31d46378dc6))) (q (q (w 0x1abe37186b28c77 0x1b2a359c6e30d75 0x1b8c36f46b78dc6 0x184e37186128d77) (w 0x189a355c6e30d55 0x1a4c31e46278d26 0x198634986608c7b 0x19ea334c6930cd1)) (q (w 0x1a4c30a467b8d26 0x5de0bb80148c2b 0x520c2c1850029 0x5b400a417d82fa) (w 0x5e60bc801482db 0x520bdc17b0029 0x1ff400a46938fea 0x1b7e3e380148d97))))) (q (q (q (q (w 0x52371c8010029 0x201c00a46eb9016 0x1bc63d380148ddf 0x52387c80f0029) (w 0x340c640158ec2 0x46008818c801b 0x1212009c0130319 0xc7c241418d863e)) (q (w 0x121618f84868907 0x120a0c6c4930319 0x124c24244838926 0x121e24d848e890b) (w 0x283a247c49b13f1 0x1284509471787fa 0xc462fc83108e3f 0x246a0d6c49f0359))) (q (q (w 0x23bc47a47358552 0x44006817a8e83 0x1d2617683128e87 0x1d6626984d512a5) (w 0xb923b0c06b03e5 0x23bc34a47a783e6 0x1fd647d855c8f8f 0x289233cc6130cf1)) (q (w 0xff42c647fd87f6 0x2a541d748018b12 0x202e2a485f0900f 0x209c51e870b1521) (w 0x3d430a480f904a 0x185a47ac16501f6 0x169c52b49f985fe 0x284e3e38316941f)))) (q (q (q (w 0x268a512c6150d99 0x28e60088013001a 0x291254aca950755 0x148c3fa4a4589c2) (w 0x2a5e09e88168feb 0x48454dc3d108a5 0x2a861a3841c953f 0x2a8e483861d02c1)) (q (w 0xc4a552c69f0625 0x37c0ac4aa78f8e 0x2aae0b087c89553 0x5da556c0e50835) (w 0x163c2bc4aaf8066 0x2ace35587049563 0x1c4a55ac7270af1 0x81455bc5330d56))) (q (q (w 0x193c38184da9573 0x29bc06489a29577 0x1b44d14abd882e 0x29bc22784530192) (w 0x2b061ee8abf882e 0x277e4ef810b1345 0x2b0e298852f12a5 0x1562562c8fb0ab1)) (q (w 0x15042f04ac78a46 0x1152565c5b11593 0x2b3e1b48acd8242 0x178237bca650ded) (w 0xda42274ad18b62 0x299256ac3d115a7 0xb640f84ad78242 0x2b6e2708a7c95b3)))))))) (q (q (q (q (q (q (q (w 0x105a56ec3d1082d 0x163c3104adf8556 0x179c14c85b88c43 0x1ac419f4ae18bc2) (w 0x28e64108a3895c7 0x2702572c023067d 0x11d419a4ae78126 0x185c38a447588e6)) (q (w 0x2bae1238a3895d3 0xeac1d386b115c9 0x2bb6218847b0caa 0x602577c5230ba1) (w 0x8142994af1837e 0x2bd62e885d515e7 0x12fa299c7110a65 0x2bde1a0854909c6))) (q (q (w 0x12fa57cc10d036d 0xd6c2b44afb8682 0xd842b54afd86ba 0xc5c40c43618ada) (w 0x2b941d34aff844e 0xd1c4874ae58756 0x239e2a688e69603 0x145a581c4890d69)) (q (w 0x2c1e2a68b058912 0x2c262d583df0b0d 0x1622585c10d0835 0xdf41d34b0d8b5a) (w 0x151c4ff4b0f8702 0x2bac1e74b118bde 0x1852589c5690ad6 0xeb41d38059003e)))) (q (q (q (w 0xcd41f086a2962b 0x1b742334b179042 0x3141ec46dd8d4e 0x2af258cc57b0af2) (w 0x11e4227845306ea 0x14ec1b88516957b 0x14e45608ae09637 0x4ec4d14b1d88f2)) (q (w 0x11e4227845507ca 0xe9c02c836e963f 0x151c4934b21875a 0x2bfe57f8570924f) (w 0x243a550c1111541 0xdd419a89a30682 0x2c8e23c882106e2 0x2bb41b48b01163d))) (q (q (w 0x101440d881f1046 0x10d43c3842d08f2 0xf944d14b0188b6 0xdd423c8abd121e) (w 0x2c940858b1e964b 0x209459083370836 0x11ec23c8b010902 0x206c40f86a70d72)) (q (w 0x10d43c38431085a 0x11943d4846108b6 0x241c39486c31632 0x16444ba86c712aa) (w 0x101440d881f08c2 0xcd2580c42d0862 0x2b84243853f15ee 0xcfa593c821163a))))) (q (q (q (q (w 0x1ae41b78b210002 0x19543538aed0d62 0xcfe23d842d0862 0x1ea419b890f163d) (w 0x2c8c19f8463161e 0x207c27c8abd07ca 0x10d43c384051036 0x116c23c88231582)) (q (w 0x2aae0728aaa867f 0x97c2bf84fd14d1 0x1f2440b8aa3162a 0xcdc1a389a30282) (w 0xf940908aab0836 0xda4227845507a2 0x206c40f86ad15da 0x11e4202845b0fca))) (q (q (w 0x23f423d842d0862 0x1b0c4aa87290bda 0x78a40bc823120e 0x15f4332818104aa) (w 0x1ac4357805703ee 0x14141e885c109b2 0x15642ae83ab15ca 0xde41c3837d13fe)) (q (w 0x209c19f8825102e 0x207c4118ac1164e 0x10c423c84050fca 0x1c244aa872908f6) (w 0x186c48386c314c2 0x20ac580882d1522 0xcfe22d871d0ae6 0x15642af8387150d)))) (q (q (q (w 0x114a357c4cd0ccb 0x14641fe837515b2 0x276c57085e70a2e 0x1abc41385470a72) (w 0x20ac40d881f09f2 0x128c246882d08b6 0x205e19b841a8d63 0x4842e08aab0956)) (q (w 0xda41e884550af2 0x148429f84ff13fe 0x11e44158ac115c2 0x2a1e41284810ae6) (w 0x2af61c3837d09fd 0x1be42f688fd150d 0x298438489550e52 0x157c2938af0950f))) (q (q (w 0x12b454388270ab2 0x1b1c58c85950b82 0x120455e86ab12ea 0x186c19f86b1104a) (w 0x2a4437c87290e12 0x2c04416895514c2 0x1f9440d881f0ae6 0x1c7423c840508b6)) (q (w 0x20ac23d842d0862 0x11e41f18abe867f 0x1ac419f88288d63 0x1c1a19fc45b0e3a) (w 0xdc458b4a878c2e 0x2bb623c880a957f 0x2c06491813b08ed 0x104a552caa50dd9)))))) (q (q (q (q (q (w 0x1ea2591c6a30682 0xcd4303846b0246 0x13c2298a2b0126 0x268c3e48121075e) (w 0x104c5378aab066e 0x206c4108a8b082e 0x17c2555c4790fca 0x1c4c57a4b2988f2)) (q (w 0xecc23e4af58d56 0x206c40f84f915ea 0x16442a9842d0862 0x14a44f98b1895eb) (w 0x174457a88250902 0x241c39489731276 0x2bb4411895514c2 0x206c40f88290b22))) (q (q (w 0x27ce21684250862 0xdd4194832b1601 0x2aaa57ac3e30d46 0x39423e81650742) (w 0x25d43e48479082e 0x206c40f85d10a52 0x17b447e842d0862 0x24ec3618a6112e6)) (q (w 0x11e42098341120e 0x162c1268a6c9557 0x1ff435a4b018b1e 0x20945808aab0916) (w 0x4344d1881515ea 0x2a2c20b8a6f01ca 0x17244f983e30d62 0x1c7423c833f1042)))) (q (q (q (w 0x27ce41584350f0e 0x106c26381c715f1 0xd042718361121e 0x11e44108b1d12d6) (w 0x179a555c5390a8e 0x105256cc45315b2 0x2b644b58afd13be 0x2b8220ac4791042)) (q (w 0xdd420a83dd0882 0x2aac24685170a32 0x2c9a20ac5470a72 0x208457b896b1582) (w 0x31451249df88f2 0x6742bc857b1632 0x12ac258804f0b82 0x43419b89a3102a))) (q (q (w 0x2a2c20b841314de 0x10b421287e51036 0x2a2e21a878708f2 0x183c1b5852d09fd) (w 0x13c30a86070d5a 0x20544d1825d032a 0xcf420d810d0216 0x165425584ad066e)) (q (w 0xf942bc857f0b82 0x206c40f8a8b07a2 0x11e421684310fca 0x208c24084350f0e) (w 0x1be4394870913be 0x2094243895514c2 0x1e1c38e8829082a 0x27cc416882b086a))))) (q (q (q (q (w 0x176434f8afe882b 0x249c24585870bda 0x25ac1ad835d0682 0x10541f186b10826) (w 0x11e441089f3105a 0x164457744158e3a 0x232c4b58ad28a5b 0x11e420983370682)) (q (w 0x27ce09d892293bf 0x1054545c74f104d 0x434510433f867e 0x2aae0468614882b) (w 0x115a569c54d0be1 0x151256cc14106ea 0x153458285090652 0x13241ae84c08a13))) (q (q (w 0x17942c282de95df 0x2bf609e82de95f3 0x9fa580c3470835 0xb941708b1d8522) (w 0x23423189c0964f 0xd0c20d4b2b82c6 0x2cbe4758160965b 0x268a598c13905c1)) (q (w 0xfaa085c10b020e 0x236a599c45501a2 0x1d8416f4b3585de 0x2ce64738822966f) (w 0xed61da852f0ab1 0x15f256ec0e515b9 0x115259dc24d07a2 0xddc22a4b3d86d2)))) (q (q (q (w 0xfac00780d1167f 0x11ac19a4b4193fe 0xe642a24b4388de 0x2a9423e4b458a2e) (w 0xd841138a8c954b 0x16c41738371066a 0x151c4ed85e70a2e 0x25d2546c8210a72)) (q (w 0xdf45a3cb2113ea 0xee43a984230676 0x2acc26e4b4987ea 0x7141ab845d08c2) (w 0x24ec2ac855d08fa 0x2ace54889070c36 0xbdc23e86e70bad 0xec0db46e788ca))) (q (q (w 0x2d2e29f85e08077 0x11541e8836911f1 0xec25f48f988a6 0xa3c140403b8982) (w 0x15245224b4d855e 0xec41dc8827148b 0xd0420d4b4f9042 0x171c2ec8afe96a3)) (q (w 0xec41dc882709d6 0x24ec19f845b08fa 0x2bfe2f6869f120e 0x2d4e1eb80f50819) (w 0x250427c8b4908f9 0xee4483893b1522 0x15f412e860696ab 0x10bc2e5881512ea))))))) (q (q (q (q (q (q (w 0xf944d1847d0222 0x104c20d878707a2 0xcf419c808d164a 0x101c2bc4b57866e) (w 0x195c4fa84831642 0x107c21185cb12ea 0x250449d852f08fa 0x2a444838ab30e52)) (q (w 0x2bea203c3b912aa 0x44458045cb89ce 0x29d653a8a3895f7 0x138452b8a030b6a) (w 0x209a580c81d1042 0x206c40f8b01080e 0x128c41684f90b7e 0x2b4c23c881d067e))) (q (q (w 0x2a4c41344079052 0x2c0640d881f16aa 0xdd41d58b57074d 0x1f9440d881f06d2) (w 0x1ea41688a9696af 0x11f409084650b9e 0x2d5c22a851d03aa 0x132c2ac83b50a42)) (q (w 0x1ca441688211406 0x2504530868b12aa 0x241c49d8a910c36 0x2a4c41383b91052) (w 0x2c0440e833f1582 0x101c411848d0f92 0x107c0468ae6952f 0xedc19d8b53075e)))) (q (q (q (w 0x1af41b74ae78766 0xe840b1805d11ea 0x206c40f83b315ce 0x11e440e84f90fca) (w 0x2c84230847c9603 0x234049860d0d72 0x1f9440d8b01075a 0x207419d8b5309f2)) (q (w 0x24ec54b8b0188f2 0x241c36889410c3a 0x101c41189551522 0x101e41687c91052) (w 0x138452b83ff1405 0x280a54bc33f1042 0x2a2a5abc32b09d6 0x2a2a5acc45b1526))) (q (q (w 0x2c02545c45b152e 0x1b444a0861d1276 0x208c4aa8a91120e 0x20b42038b591516) (w 0x28e2203c7c91052 0x13842b585b3039a 0x2a2e2a6853913b6 0x28e254bcb33089d)) (q (w 0xaf451c4b01852a 0x132c2e385b31667 0x109c21187870cca 0x206c40f847d07ea) (w 0x2d6623c881d0b92 0x241c30d893b15a6 0x209c1dc84f91522 0xcd2545c33f1516))))) (q (q (q (q (w 0x2ac42e34b5b8a7a 0x10bc33284cb094a 0x104c3c383d108fa 0xe9c19b8339164a) (w 0x13e440d881f06d2 0x232452846658772 0x27d4353870d06ae 0xcdc5878b210d72)) (q (w 0x11f407283f50836 0x115409083b902c2 0x207c5aa881d0cca 0x1ca42e484f91036) (w 0x2a4430d894112aa 0x209c483893b0c3a 0xcfc2f6869f151a 0x2a4430d84f916b2))) (q (q (w 0x209c1dc89071276 0xcfc2f6869f151a 0x20a45458823091a 0x25aa332c4070f92) (w 0x101c33288c995fe 0x11e456f44079042 0x29f4260803b07ba 0x13845ab8a771406)) (q (w 0x207c55946658a92 0x2a2e25185bf1036 0x114a546c2ef0625 0x268c1f28ab3826e) (w 0x268e23c8b1f06e6 0xee4545c5231515 0x20b44108665104e 0x2b7e4128487067e)))) (q (q (q (w 0x16d458889b91625 0x280c2e3832f07fa 0x181a57fc82116ae 0x1d5c55180c1011a) (w 0x165c589c9751623 0x3942bc857f06f2 0x2b0420d83d1066a 0xce440e84790826)) (q (w 0x12ac19b833b067a 0x20845ab8aff0996 0xcfc3f2881b103e 0x1ca437c8481105a) (w 0x20a456f882312aa 0x9542bd4aff904a 0x19a430b81e30b32 0x174258fc7e5103e))) (q (q (w 0x2c7c356845d0b2e 0x15642ae81f709a2 0xdb41b58a510a02 0x209c40783b90a46) (w 0x1c64240881b103e 0x255439488ef0e8a 0x203e4128a610e12 0x20b456f882315fe)) (q (w 0x2b7e20387c91052 0x29dc57fc5b31471 0xe9a58fc54914ae 0xcec36a86c315ce) (w 0x48451686f695cf 0xf44573836908ae 0x132c2e3858f0af2 0x206c40f833b0956)))))) (q (q (q (q (q (w 0x12aa37bc61d0fca 0xf4419b85791412 0x2a8c07284170836 0x207423c88f90242) (w 0x1be4483833f0dee 0x298438489550e52 0x2c7c37bc8230902 0x2bfc2f04a09867e)) (q (w 0x132c27485590a42 0x2cca58fc3b915ff 0xcfc58f85c7052e 0x1c6440e84270f0e) (w 0x121c56f8a09104e 0x209447788290f92 0xaac0db4b1f880e 0x106c26280370392))) (q (q (w 0x4841ab8b2a964b 0x11542ac87a904ba 0xda427d89a3102a 0x103c4658335055e) (w 0xcdc1a38341097a 0x15e42be824d164a 0x2bfc2e385f10b1e 0x1b044ef809307a2)) (q (w 0xfd458f84791582 0x206c40f882108fa 0x23bc38c86e50fca 0x1ca448386c30c3a) (w 0x282441383b912aa 0x101c412848715be 0x1bdc19f88290f92 0x101c41287c91052)))) (q (q (q (w 0x2a2c41346c195be 0xcfc4108b4f0cca 0x19964168825090e 0x107c35587051511) (w 0xcec573836b0846 0x12043f2881b103e 0x106c0728b108def 0x12ac4ba8337067a)) (q (w 0x165c2658379076e 0x15fc501833508fa 0x29ac1e883fb0af2 0x1bdc40e847916ae) (w 0x154c37286f90e52 0x203c477890712aa 0x208433288230902 0x16fc3f2881b103e))) (q (q (w 0x116c4128829067e 0x101c36088c9105a 0x293a203c7c91042 0xc1c2f2466586e2) (w 0xb6428e46c18b66 0xdc4511853d0bce 0xb84067827e8def 0x17bc37b47a985ba)) (q (w 0x153424646f78cca 0x23261b48a96901f 0x23404986150d79 0xcec5a983ad1642) (w 0x183c33181e29347 0x2554394857893bf 0x12fa527c4811413 0x9cc1574a8b8996))))) (q (q (q (q (w 0x171c26584ae9583 0x2b9e1d88a4295bf 0x2bfe182826705bd 0x15aa588c2990b75) (w 0x14e42a384ed039a 0x13cc0c385ba963f 0x2cae394895489e7 0x2cce351835d0825)) (q (w 0x28e24a5c94b0ba9 0x11e45994b55856e 0x2afc2844b3387c6 0xfa42c6450989ce) (w 0x2d66374847c957f 0x113a5aec0ed02c1 0x18825afc399071e 0x12cc41385870a46))) (q (q (w 0xd745358b4f09c2 0x116c41688250996 0xe4c19a46218826 0xb7a1c9c341148a) (w 0xee45634a4584ea 0xaa45368814958f 0x15c45758762969f 0x18823b1c3b10776)) (q (w 0x11e41f186b11666 0x10bc0ce8b128c43 0xa8415183b30f92 0x208c40a847d0f0e) (w 0x2c8c5aa810b069a 0x206c40f8af50d46 0x1ac44aa89490fca 0xf8c23c841701ca)))) (q (q (q (w 0x1b9431085c70b52 0x42e19f840711de 0x122c2c6824d169d 0x209429188270726) (w 0x163c2d385d10216 0x105c07286210b8e 0x1ac41f184790826 0x101c416833f1042)) (q (w 0x2c6a085c8ef0e8a 0x208c58b833b150a 0x132c27084eb0a8e 0xcec28488228727) (w 0x108c35386b91642 0x209c1dc83b5083e 0x206c40f84f90726 0x1c64203882d067e))) (q (q (w 0x1be448386c311de 0x132c085881d12aa 0x1a8e17d83128c43 0x101c2c4828f1471) (w 0x13b424585c50f0f 0x2094563882709c2 0x20b419f84cb0c42 0x2ce2310c8ef0e32)) (q (w 0x2d1a3f2c3370676 0x171c2c785d10a5e 0x207c1dc841f0846 0x1d14416833f1036) (w 0x13e448386c311de 0x42c40e86210fca 0x29742b4410b880e 0x171c2c785d10a42))))))))) (q (q (q (q (q (q (q (q (w 0xcfc08588270a8e 0x23bc3a286e5105a 0x281c2e8410b8c42 0x1d14416833f0a46) (w 0x42c412862111de 0x14843b1847c8217 0x171c2c785a90ba2 0x1d14310810b104e)) (q (w 0xcfc20388ef0dca 0x2d24411410b905a 0x154c56388250a12 0x1c64416881b103e) (w 0x207448386c311de 0xcfc085845b0d62 0x28e2284c4cb080e 0xe4c24587870b52))) (q (q (w 0x13b427089550df2 0x42c22d86b1103a 0xcfc2848827080e 0x171c2d48a748727) (w 0x116c358881d0726 0x42e203833f0216 0x2a921c9cb010bc5 0x2d642ac450985ce)) (q (w 0x206428485e30a42 0x16942e384cb0772 0x142619f810b080e 0x29fa1c9c5390725) (w 0xf844b583350a7e 0x13ac1c9848b0b0e 0x2084284882709c2 0x42c2d285c71452)))) (q (q (q (w 0x17921c9c33f080e 0x28a41c9845b1602 0xcfc203810b0b4a 0xcfe05d86128217) (w 0x8fe11f864f0ce5 0xe4e19585b11415 0x15e42bf82890b45 0x14265658334880f)) (q (w 0x18864b58ad10669 0x23d2339c0cb05bd 0xb7a358c163024a 0x2d0c22a47638532) (w 0x1664128857a8f0f 0x17a638b85e88fcb 0x185a40fc5910ba9 0x12b2410c2370476))) (q (q (w 0x592411c4d5032a 0xcdc255482581fa 0x20b60a08a5a904f 0x281e1f3810f082d) (w 0x161a51cc5a70b0d 0x3043034a7587c2 0xa4413d4a858c1e 0x2b2e13c82e4954b)) (q (w 0x141a568c67704c1 0xfa45594aeb83c2 0xcbc29f8ae09567 0x2c06197854095eb) (w 0xb42589c4cd0abd 0x1a1c1514b178c3e 0x42c30288189647 0x2cce0f482e08217))))) (q (q (q (q (w 0x147a59cc1eb05c9 0xbdc2eb4b498912 0x2d560ea8220969f 0x135e26b84d91585) (w 0x185247bc8f70421 0x183a561c12d025e 0x14da5acc229045a 0xba41894b618706)) (q (w 0x8a4116818096c7 0xb8414882e496cb 0x4c00887ea96cf 0x4f41704b699072) (w 0x2da60068b6896d7 0x17925b6c09b0445 0x15cc5184b6f8522 0x2dc60fa82249463))) (q (q (w 0x2dce22a80d1089d 0x2da25bac1a90981 0x9e416f4b699072 0x2de6302890696ef) (w 0x2d40e983651495 0xd960e581ba83a7 0x2afa525c5451609 0x16225bdc7eb1232)) (q (w 0x8725bec26f0b52 0x33c16e4b7f8352 0x25ac2294b8185c2 0x2e1612d857a9707) (w 0x13ce50184f31415 0x1152501c291061d 0x32c0bd4b8780de 0x161c149827a9713)))) (q (q (q (w 0xf8c2c64b8b8b1a 0x161c149858c971b 0x9ec2c64b8f87c6 0x2c9a5c8c3e3171e) (w 0x5dc1124b9383d2 0x72c0db4b9582f2 0xc520dbc4bf0992 0x7c428f4b9785da)) (q (w 0xbb423887b29733 0x2e761a083349737 0x270a5cfc1b91699 0x15e20c9c19b0326) (w 0x198c3074ba18902 0x2e96393857c9747 0xa7a5d3c671041d 0x124c4e14ba984b6))) (q (q (w 0x151c5cc49c3863e 0x2c462ee8b109733 0x2eae01980350991 0x15fa5d6c5910b85) (w 0xfec22a4baf8e4e 0x174a5d8ca9907d6 0xfec1f547398e72 0x2ed627084c09767)) (q (w 0xbce12782f30599 0x15ea500c18f1401 0x16943904bb78902 0x2eee27585689773) (w 0x178c22082d50a39 0x177c4f144418bc2 0x147c2f7845493c7 0x142c22385f0977b)))))) (q (q (q (q (q (w 0x179416b8bbc8a17 0x10ec2f249e393c6 0x278c28682d50be2 0x34c48d84410a16) (w 0x11062d285890b0e 0x142e28c838f0a3d 0x143604480970eb9 0x157a4f1c33b0759)) (q (w 0x25c3ab4bbd877a 0x2f0604b87d2977f 0x21543ee81270f79 0x2f1607e8a349787) (w 0x1274514828f0e85 0x16242c380d30b8e 0x2f262fa8558978f 0xeaa5e5c3e30b0d))) (q (q (w 0xcec1d74bcd8772 0x28dc3d14bcf9156 0x2f4e3008a5897a3 0xbbc4f7c9ef0bd9) (w 0x2f5e04b87ce97ab 0x2f660f186130ccd 0x227c008800d0dd5 0x4400687ee97b7)) (q (w 0x15440dd4bdd909e 0x8725efc2210436 0x44006817902ee 0x2f8e3eb801097c3) (w 0x1b7a5f2c7d70019 0x2aba5f1cbe517c6 0x2abe110821d00ca 0x2aba5eec01317b9)))) (q (q (q (w 0x4c5f04be59702 0x2f965f282e097c3 0x1e8a5f3c13f155d 0x4c5f14be9827a) (w 0xffc2dc4be38fae 0x170a5f5c5e70bc6 0x4c3f947398e72 0x218c0f4800d17db)) (q (w 0x340088bec97df 0x4241574bed90c6 0x20043aa4bf1835e 0x152c10e47558b12) (w 0x15bc1ca89b897e7 0xa9c15f4bf58ad6 0xd22153c1c9051e 0xcec42f4bf795de))) (q (q (w 0x12242604bf990ca 0x2ff614a82dc97f7 0x7345ffc1c90439 0x2ff61478bfc9803) (w 0x300e0e681c90435 0x1dfe3e084350efd 0x2f7a602c5390ad5 0x28ac1bb4bdf9806)) (q (w 0x6bc1574c0788b2 0x302e2a684c69813 0x1de2606c5911169 0x122a607c77d0b22) (w 0x178a608c5470a92 0x120441d4c138b4a 0x2cc1cb807a982b 0xe642a043978156))))) (q (q (q (q (w 0x305e18382dc8a83 0x5540ac839b00f1 0x23fe2a788fe8737 0x29f260cc1eb0a3d) (w 0x300260dc32d093a 0x3442c54c1d83d6 0x15042f24c1f96ee 0x308614b85418bc6)) (q (w 0x308e20b8a6f0225 0x30965d581b30445 0x86a613c1a716d9 0x30a612081a70136) (w 0x30ae01880370445 0x1152616c96b0bcd 0x102617c3750276 0x602618c3590036))) (q (q (w 0x29c0fd8c310c4a 0x109c3e941fb814a 0xaf43c084790c4b 0x1f4a618c29717c6) (w 0x30d623c8c33884a 0x1f8261bc6051425 0x11f2618cc351862 0x19c0fa4c358772)) (q (w 0x300461dc2231873 0x156a61ec1cd0392 0x91c5f1455b899a 0x3106024811e987f) (w 0x102621c30916d5 0x29c1d68359003a 0x15242b5401d8776 0x181455340a789c2)))) (q (q (q (w 0x3116036814286b3 0x311e2d983070bc5 0x152c5fe87611375 0x13ac4b54c498ade) (w 0x14e436087d71892 0x15942e34c49988e 0x312e2d985c68acb 0x311c2b28c490ace)) (q (w 0x2cac2bd45658b66 0x1f4a624c9a71657 0xcec626c3d10826 0x6642588579066e) (w 0x1f6437d8727134e 0x15245488a610f92 0x313e3ef85ef0a96 0x109c5048c311899))) (q (q (w 0x1f6419a89a706b6 0x15ac2b784c10a7e 0x1e043e58605189e 0x7343ef84870f9e) (w 0x16c40e482bd056e 0x2c7c514858f0b4a 0x1f5c2b28be309da 0x1f6412d8c488acb)) (q (w 0x72415b84c10f96 0x163c2768b1f090e 0x15943e685a50fbe 0x313a2b2ca291286) (w 0x28a42c785a51286 0xadc3e585650a8e 0x30c64b585e48acb 0x13ac2d987d7052a))))))) (q (q (q (q (q (q (w 0x313629c85e29893 0x15945f18c491895 0x31261ac87ce8acb 0x16cc625c2950bc9) (w 0x31461e58334989f 0x2b12629c22711bd 0x1792562c5f50a46 0x7742804c558616)) (q (w 0x316627484c098af 0x6a413d800f1731 0x2f8c27284c10356 0x153428f8a4b03de) (w 0x11e420b41ef8912 0x2bbc62ec34918b7 0x15345f181f10352 0x9c4065806f0912))) (q (q (w 0x2f8a138c00b01a6 0xf842c385af03a2 0xd1453e8371066a 0x1f5c13886df068e) (w 0x9c603784890a9a 0xd145f181d114f9 0x9c41378919068e 0x9c603784890a9a)) (q (w 0x317e1a383e70dbd 0x260c1a283e90dbd 0x1bc138858d1002 0x1b7a138c4890fae) (w 0x84a4c1c3e906ea 0x7245f14c61928e 0x260c2c3858d0526 0x12242a6834515de)))) (q (q (q (w 0x2c0658c5c98c7 0x31740d686de98bb 0xf842c385af0b56 0xcd4400851906ea) (w 0x1534138850b18c6 0x7ba138c4890fae 0xf7c58485870b5e 0x7be244832f1002)) (q (w 0x317c0f78b5b0d69 0x2c1c24487d7068e 0x16ac0d641ef84e2 0xcbc1f085870b5e) (w 0x108421486a6835b 0x1c644c28b210d72 0x2bc3ae83bd0ab2 0x1f7427b85fb039e))) (q (q (w 0xde458d839d072a 0x2eac01781ad066a 0x1f4c53e83490996 0x13e43ea87d10fae) (w 0x2c1c29087e1066e 0xbe244854d04e2 0xbc491806b03dd 0x12242a682710a3e)) (q (w 0x143411380ae805f 0xeb20d6c215041e 0x2bc3ae850d0776 0x1f8c2f98a9083df) (w 0xec13585890b5a 0x1b0c0f781c717c6 0x1f240d6866f12ae 0xcdc4eb81ed00c2))))) (q (q (q (q (w 0x9c428f81d50fc2 0x63c1af835d06b6 0x12242a6802f15de 0x33c2ec8456835b) (w 0xfa42c3858d0d6a 0xcac1a281ad0dbe 0x1f5c1388b07005e 0x29dc5f1402f8912)) (q (w 0xbc2d484890a9a 0xbe0178489178e 0x6b629d84e30669 0x6b427b83291495) (w 0x20042d481ef8b5a 0x6dc5f1826b0b12 0x2403781ed160e 0x153426481cb0fae))) (q (q (w 0x6de01788e70912 0x7c406981b30dbd 0x16a45be85870b12 0x1b7c0d981f084e3) (w 0x161c2c480d304de 0xd142d781ee868b 0x1f5c2888be304e2 0x12242a684c90396)) (q (w 0x7be0db802f11ce 0x2c140f8844d05bd 0x16bc35a829903de 0xd1414985ad0fae) (w 0xbc26481b704e2 0x260a1cac4890a9a 0x16b435a83950366 0x1f5c13883450b5e)))) (q (q (q (w 0x6dc01784890992 0x6de2a681ef160a 0x2f8a0f7c45b0bcd 0x153426481cb036e) (w 0x6de01788e70912 0x2f8c2d6828f0b11 0xbc47384c90396 0x1512138c54d0912)) (q (w 0x146413883458a16 0x9c62a68489036e 0x6b45f185af14e9 0x13240e587d704e2) (w 0x6dc28c802f11ce 0x2a42017c54d0912 0x1e7a0d6c48111e6 0x1e420dbc425084e))) (q (q (w 0x10d43c04271886a 0x16140698280872b 0x9c444644218526 0x43c36f41b7836e) (w 0x104c1ae8a6a8853 0x1516213879c8a77 0x17c22c2c0670439 0x11e420d466f8a9e)) (q (w 0x23ce08687d291cf 0x1e22c2c5850445 0xbc3ef439d873a 0x73c0e582229307) (w 0x292e2768bf48397 0x126c24581a917c1 0x128424e85c694eb 0xb840f48b88960b)))))) (q (q (q (q (q (w 0x15442f84b0785be 0x2d6e4a08a909613 0x196c32a80030345 0x70426e87010e06) (w 0x27b42ae4003892a 0xee441f4bc788b6 0x317e04b816298bb 0x2c422dbc5b70669)) (q (w 0x127c2a14b1187fe 0x231e23c88c68a87 0x1f9a58dc5471635 0x109413847e78a92) (w 0x27ee2fa89fa84e3 0x207a3a1c0130e85 0x17d44fb481f8be6 0x2dfe2a88b7e93ef))) (q (q (w 0x3022602c5471809 0xcb45ab4c098222 0x318e2f986a296af 0x30d24e1c1751385) (w 0x18141894c358c02 0x1ad64d486b498cb 0x2b1a1c9c3330725 0x5c45ec4ac78c02)) (q (w 0x252e2fc894a97b3 0x1a8a26bc49509ad 0x5bc0c946a38bf2 0x1d6624a87588327) (w 0x2942633c5f30e81 0x9e460f4a518c02 0x14b62fd852c983f 0x2e4a37bc46d0ded)))) (q (q (q (w 0x180c4824b93801e 0x1b9e2fb86e698d3 0x2f5259ac5f91669 0x17ec3574bd58bf2) (w 0x31ae17688da8d5f 0x16225eec84f17b9 0x2d32636c8010b7a 0x15444ca4c6f835e)) (q (w 0x252e180894a932b 0x1df2638c4810959 0xeec3ad4c738776 0x31de61d821c98eb) (w 0x15aa63cc3291371 0x22c263dc49d093e 0x31e427a4c7d8676 0x31e61358bec89eb))) (q (q (w 0x13de2608aef09ed 0x231263fc3b90759 0x7c2640c8b1099a 0x7c628c851700de) (w 0x23021a2c3450a31 0x22da641c8ad099a 0x1792642c8a9099a 0x4c5ca4c87861a)) (q (w 0x44009870e9913 0x32364518c8b801a 0x223a5fbcbf70991 0x2f92647c88b0b22) (w 0x11c42f24c9183d6 0x1614018809c9927 0x23cc3c04c958446 0x325e287856a91e7))))) (q (q (q (q (w 0x229a3aac2750ea9 0x229e451889f0b22 0x1c3c4a8859117b5 0x229c00680110026) (w 0x44009817c9933 0x1d0a64dc49b001a 0x4c0bb4c9d84ce 0x16ee1fe85ba993f)) (q (w 0x328645f85911175 0x1a42651c1f913bd 0x7ac5b546538ca6 0x2dae2c888428d23) (w 0x2f92652c4cd0b85 0x29ba653c1eb0a9e 0x48c30a4ca987c6 0x3ac30a4cab824a))) (q (q (w 0x32be09e8454995b 0x2a62658c14105c9 0x9141104cb386ea 0x32741724cb58a96) (w 0x32e604d8224996f 0x147628d880f0a39 0xb92038c0710299 0x2084356480f8192)) (q (w 0x32f61de89fa9977 0x174c12682e705b9 0x10a66048428997f 0x15045f58b010b71) (w 0x2c060d782248b73 0x275a660c54f0a3d 0x1e02661c8ff0a9e 0xda422c4cc5821a)))) (q (q (q (w 0x13d627a8bf4998f 0x1d1e2f98747103d 0x207e23285f70e9d 0x326a664c25b0541) (w 0x326a665cbfd1802 0xb7a666c2b3056e 0x1d8c3904ccf860e 0x334623c83488ec7)) (q (w 0x334e035806f1245 0x1e5400880130f09 0x309266ac795001a 0x18144704c258bde) (w 0x4c006817891c3 0x3366270803a99af 0xea66dc3c90669 0x151c4ec403b8a92))) (q (q (w 0xee270803a93b3 0x337607e80ed0f21 0x1e7266fc5fd0e99 0x7d41104ce1886a) (w 0x20d2671c0090066 0x337666e878901de 0x33960cc80ed0f2d 0x1b8a673c0110029)) (q (w 0x224c0088013001a 0x33ae0cc8ba899d3 0x17b25edc01317b5 0x6644574ba7974e) (w 0x15242604ced9086 0x33c623c8a2099df 0x231a679c35d118d 0x12cc29d4cf586b6)))))))) (q (q (q (q (q (q (q (w 0x33cc19a87fd118e 0xf8c23c84531456 0x23b604b88ec99ef 0x17d45484cf9986a) (w 0x33f604b83ae99f7 0x3f41514cff8676 0x340e11983149a03 0x2642682c2590549)) (q (w 0x592683ca1f0b66 0x2144cf4d09812e 0x129c5d44d0b8462 0x17b439b86870b86) (w 0x324c3d94d0d91de 0x148c62b4d0f911e 0x344e13a858a9a23 0x144e247851303e5))) (q (q (w 0x1f4a68ac1a70445 0x11743554d17810a 0x27e617d89f89a33 0x168468dc8210e65) (w 0xc4c2e1842d0516 0x347e02b81e69a3b 0x1ab2690c2410ff1 0x84a691c46108ba)) (q (w 0x346268fc20f1a3e 0x1bcc0c64d1988c2 0x349e22d8cae9a4b 0x682694c26d05bd) (w 0x72c27b4d2b804a 0x4d449c4d2d8982 0x183c32d81a0826b 0x14d61c385349a5f)))) (q (q (q (w 0x2bbc2648bab0691 0x26ae04c89aa9a63 0xf62699c70b0a01 0x66426d49e193c2) (w 0x1cec14f85c30862 0x34d634a869912b6 0x2a9a69bc12f0c0d 0x34e617785f98bf2)) (q (w 0x6a462c4d3b90be 0x14ce328853298b3 0x19462918d3319f5 0x212a58bcb170bd9) (w 0x90c3fc4d3d9a76 0x35061778aa69a7f 0x2d526a1c3bb0e99 0x2d560b182d100fa))) (q (q (w 0x17c26a2c07d0445 0x30ec5bf4d478a96 0x35260c7821a9877 0xcd26a5c0f90c0d) (w 0x290c1e483cb141e 0x4bc0498606941f 0xd544e04a43825a 0x1441fc80b9003e)) (q (w 0x58423e85d5070a 0x1d140a5814902c6 0x1a24320861d1276 0x49c23282cf0d1a) (w 0x1fe2028c5f705ee 0x16b464940b98616 0xfe6189885e8293 0x2e2346c4e51809))))) (q (q (q (q (w 0x5243fc4c05839a 0x14840f741498486 0x186c49d855d08fa 0x271a649c69b0d3a) (w 0x5244474d4d8b1e 0xf1c2ae41499a7a 0x90434d876d0c36 0x16b429087f9062e)) (q (w 0x180c11385e50bce 0x524444847110be 0x52669e888f180a 0x30162a581d10ad5) (w 0x14e463b8a750b11 0x34f44478c050bb6 0x223c05c830b0a96 0x180c55340b99a7a))) (q (q (w 0x22241738c0590be 0x1fe205cc1490172 0x179c2d68539187a 0x34f4447854b0bca) (w 0x52669e888f08e2 0x154444284cd0e81 0x6a42448aee9a9f 0x186c52c4d51910a)) (q (w 0x354426685c30e7e 0x1484441853d066a 0x22343fc85ab187a 0x22242f3858f0b4a) (w 0x34f444785e50b5a 0x163c2d2888d1a9e 0x180c69e888f0bca 0x32ea39fc85f1112)))) (q (q (q (w 0x10b43564a59877e 0x524238873e987b 0x2e669e888f0172 0x89c0a4c60518d5) (w 0x212c05c87b310be 0x177c1b0896a8e7f 0x1ecc1768c0498d7 0x3016444885f1096)) (q (w 0x2d521b2c03306c9 0xc4c34a88d30d12 0x1ecc09382ed0a96 0x301442f86051096) (w 0x2e639f87d30172 0x1814344c2e7154d 0x29b25aac85f0e7f 0xe144e04c05858e))) (q (q (w 0x353e30288da870b 0x183a6a8c3f30b45 0x6fc6974d538cb6 0x96c14f8cc9004a) (w 0x217a6aac2e905d6 0x1f41104d5786b2 0x284c6868d549ab3 0x217c3fb8881111a)) (q (w 0x1c9c2bd85ed0d0e 0x20d4445825b14c2 0x355615e87f89a1b 0x163c1038d0d0b66) (w 0x223c30282e70bca 0x355c425885f1a7a 0x49c1674d0d8172 0xe760b3839c9ab7)))))) (q (q (q (q (q (w 0xa4c0ac815d0bd6 0x9f400780cf018e 0xe740ae42838506 0x3c06780c702b2) (w 0x179c2c184211716 0x1ecc063c2830bca 0x34346ab82e705da 0x217c69e888f1096)) (q (w 0x96c05c888a8507 0x2e641a884b049a 0xa0c66e860514d9 0x2e43e9885f106a) (w 0xe7609389248507 0x1ecc1ce860507f1 0x2e6c3e9885f08e2 0x212c05c828310be))) (q (q (w 0x179205ccd3d111e 0x17642e342838b4a 0xfe62fd8ca4873b 0x2a02210c64d1501) (w 0x160e23e86ed11fa 0x223a2f5c2331669 0x1212492c84b1a76 0x9c10a84b103ba)) (q (w 0x195c3198101003e 0x2ea4127825916b2 0x2e2e0cc829f0546 0x12b4258835309bd) (w 0x271e39d89c69737 0xa92686c191053d 0x34da69dc21502be 0x6443078d37825a)))) (q (q (q (w 0xbcc69d82f5032e 0x1a1c3388a69059a 0x352a179c5ed0c3e 0x7744f74d3b81e6) (w 0x15ec6a8857e93df 0x22c21a8b8a9a7b 0x83c00f822d1422 0xa7c15182c5042a)) (q (w 0x255433886870df2 0xbac30281990bda 0x8b40478a109717 0xb1410a820f003e) (w 0x2204438829f0546 0x13026a5c2eb0fee 0x153424485891a9a 0x14dc11989109a9b))) (q (q (w 0x141c280837f00b2 0xb145088d4d110e 0x185c38a8871049a 0xba43fb82eb1102) (w 0x11d406381b69aa3 0x15342448d4d15de 0x1ecc17386051106 0x217c4258d5705da)) (q (w 0xcfa063c925111a 0x7742838a6900ba 0x354453680c7110e 0x6043078657031a) (w 0x352c0c781970322 0x1c2433886870e76 0x15cc53085ed12aa 0x221417482eb0c0a))))) (q (q (q (q (w 0x217c6ab888d1716 0x2e440e89250b92 0x22043fb884b106a 0x2fc1ec40c790e2) (w 0x1c9c2bd857f0b26 0x6da19fc6b714c2 0x34dc05d81010232 0xcfc24181dd14d2)) (q (w 0x60430786370cae 0x1a1c5d48d0d032e 0x222c12d85ed14da 0x22044388b8b018e) (w 0x2e440e88350fee 0x355c17482eb0c0a 0x31e446885f1096 0x343a19fc4710505))) (q (q (w 0x222a31bc57d0b1e 0x17b4343833f1752 0x1ecc17386050332 0x11c44f64b8b85da) (w 0x18da4f6c05d0a0a 0x29a44f686130186 0x1ccc69e848303ba 0x60430786170cae)) (q (w 0x1a1c5d481970322 0x29842f687090e4e 0x2e2c19f888b04b6 0x17243fb888110e2) (w 0xba417582e70c0a 0x31c2df82ed0f66 0x20d4425885f1aae 0x2e649280b9103a)))) (q (q (q (w 0x60424185950af5 0x34c48d40c78de6 0x18de1f989e0867f 0x22e048808b0c25) (w 0x15b2492c5ab0bc9 0x1f4a4f0c5390a8e 0x242410849ed99ba 0x2e2e2448bf69213)) (q (w 0x1fe2686cd1916c9 0x352e1598d0f856e 0x10e26a6c4ed0ff1 0x314221cc6550db2) (w 0x77416646d98792 0x354612387f898a3 0xe9a6abc22711b5 0x1ab41b78339076e))) (q (q (w 0x30ac49c4d5d8d7a 0x358623885e69abf 0x2e26b1c3611859 0x89c5094d4b9a96) (w 0x359e15a87f89acb 0xac40db4d698562 0x347418b4d6b8172 0x35b615a81b69a3b)) (q (w 0x35ae05c8d6b0ff2 0x245a6b7c1051271 0x35ce3028d7191de 0x276a6a5cd4b1ad5) (w 0x35ae23e858f08b6 0x241253cc1d114f1 0x9ac5864d758f8e 0x170c1fb85a0961b))))))) (q (q (q (q (q (q (w 0x345e68b876c8b43 0x245a574cae90a6d 0xdfc29b4d778466 0x138c1e5856e9af3) (w 0x35f60b3815a9af7 0x18826bfc23311b5 0x1c5429b4d818792 0x315c283861706fe)) (q (w 0x361617388da9b07 0x141a554caa90669 0x12046c3ca610e12 0x1d5c0128d369b13) (w 0x187404b821502c6 0x362e5488957120e 0x185c6c6c7071735 0xee464989049b1f))) (q (q (w 0x9dc55f4c938466 0x364622d8b3c957f 0x209233cc67904c9 0x8f446d4d93810e) (w 0x322c0e58bf5117a 0x8840f582e7060a 0xa9434385ec9917 0x23826cac18f049a)) (q (w 0xbfc17d86170472 0x1a5423e8d230626 0x238641288d30dca 0x7a45984d978776) (w 0x1a1430e8a649663 0xa9c16f8d010242 0x228c1118c8b031e 0x228443e8d969917)))) (q (q (q (w 0x234c56b4d97901a 0xc5c15f86951376 0x1c726ccc227039a 0x1f46cc80851916) (w 0x108c4b887e11b2e 0x1c7650f8405084a 0x1c7638e84251189 0x1c74645c42510d9)) (q (w 0x10943bd471d82d6 0xaba38ec71d1b2f 0x4c006801102ee 0x4f465b4d99993a) (w 0x36762128c8c9b37 0x1c746cfc2b1056a 0xc3e18782de8e3b 0x3686111807d0ead))) (q (q (w 0x61c120830f1b2a 0x183431c81329b2b 0x267a6d1c0c10c73 0xac46cc4da5812e) (w 0x26ec1874d99856a 0x36a63e38a369b4f 0x109443688c50f82 0x1c7650f871d02ce)) (q (w 0x36ae5b484ed107d 0x10326d6c3bb0ec9 0x2de26d7c319063a 0x88c0854db18c3a) (w 0x89c03e818f041a 0x5cc06086789b67 0x36d607e87568cf3 0xc5a6dbc3830ba1))))) (q (q (q (q (w 0x27e41894db98472 0x1d342118dbb9a46 0x23bc34a8db90776 0x36f63ea87d10f8a) (w 0x259607e896514c9 0x2da434a80fd0c11 0x1e2304c2e70626 0x57403087430662)) (q (w 0x36fe126860905c2 0x29946d1c0551b45 0x20946808daf0042 0x3f4469895b0d9e) (w 0xc4c5b481730d2a 0x36fc16f82e70c12 0x2f8c0a282c3027a 0x287c15d82bd023a))) (q (q (w 0xc0a08ec1670e3a 0x21449943038ca6 0x1c7415c811c8c13 0x194e07e8aa2823b) (w 0x1eac6dfc30106b1 0x1a3a6e1c6531b83 0x287c6e14dc58676 0x21126e1c11d0242)) (q (w 0x287c6e181210ca6 0x3d404683848ca7 0x5840b1814b08fa 0x1a74469863f1276) (w 0x108c20f86950d2e 0x11941808a37002e 0x1fa441987ab0fd6 0x34378414b906e)))) (q (q (q (w 0x234c34a8a370f6e 0x50409f814b14ca 0x36fc3d1414b8242 0x47432987e3070b) (w 0x23404986388c7f 0x1bc60f58cb88ca7 0x1a5451b87b70e85 0x93407e82a112b6)) (q (w 0x32e66d487aa8f6f 0xaf46e1c30f0f6e 0x47438e8a1f0576 0x4741c2463f8c7e) (w 0x11943d1411d8c7e 0xaec15e88128c7f 0x372604b8a349b8f 0x47638e811d1b8d))) (q (q (w 0x4726e3c05b0429 0x1d5a08ec71d0572 0x20c407e8dcb810e 0x59c50f87cf0ed2) (w 0x1d5a6e7c16b1b9b 0x37463e7810b17ae 0x24c1d9841f1381 0x1d5c3a681250246)) (q (w 0x1fc443084231546 0x21bc3d7846510ba 0x20c46e687cf01fa 0x1c7208ec11d143e) (w 0x182208ec11d0572 0x3f45df46098462 0x373621287c08e3b 0x374e1dd83b90eed)))))) (q (q (q (q (q (w 0x1b0c6eac40b0759 0x131a6ebc9070eae 0x36f43ae44e989d2 0x54c0a782de9b7b) (w 0x2843b88742829f 0x24ec34a847d062e 0x2f14150868512b6 0x373c5b4824d01fa)) (q (w 0xaec08e8a1f08b6 0x1edc5f640a1857a 0x54c65c883082a7 0x287c05081671026) (w 0xc3a050c2bd0576 0xaec050814f087e 0x2146cb40a1823a 0x2f1403e82230216))) (q (q (w 0x934202816712e2 0xa3c15f81cd054e 0x365408540858142 0x210c07e8bc5012e) (w 0x2140b58425087e 0x287c126828f057e 0x369a042c0a1023a 0x36f2050c14f087e)) (q (w 0xe143e787e302ce 0x28404287e30f9e 0xae4042ca1f023a 0x10941338c8c829f) (w 0x284042814f056a 0x1a544d84085823a 0x1dc19a40a191de 0x53e04b87ca823b)))) (q (q (q (w 0x101466e80f10f01 0x54e0778d0881e3 0x1e2187c01119ad 0x36c0f9815d0a7a) (w 0xa0c2f3827f001e 0xaec15e87428a7b 0x14fc2f347b7960a 0x259a65cc475066a)) (q (w 0x91c3a149678332 0x365634f89b099af 0x365e45e8539116d 0x1b0429ec53d05bd) (w 0x310c2388309027a 0xcec0d64da782d6 0x2cdc16e4dbd8332 0x1a6c30d8a70966f))) (q (q (w 0x20fa6e7c233062a 0x1a2459b4dd98e3a 0x1b0415e830e9bb7 0x127c16e82df087e) (w 0x26f646989bc9bbb 0x373c41f8097104a 0x376c29c8ddd05ce 0x17bc042810b0a42)) (q (w 0x10fc16f4ddb8f6e 0x91c2b54ddd8bce 0x2f6a6efc5ef09da 0x1c745b44bdb913e) (w 0x35fc6ec8ddf1bc3 0x376c6238ddd05ce 0x2140858da70f6e 0x1c7441847b78bde))))) (q (q (q (q (w 0x24123dbc10b0f6e 0xee42ae87230d3e 0x14842b287dd0466 0x376e15e8be29bb3) (w 0x1edc3e78dd9188e 0x21608585ef010a 0x1ede1188089139d 0x273e15e82bb17d9)) (q (w 0x7ca042c0850c0a 0x1c5c22b806f0a22 0x4f42f282df0bce 0x1c5e62184710612) (w 0x42c421871d0fc1 0x36c66d881629bb3 0x2144c884251bb1 0x1bc28889fc810b))) (q (q (w 0x29c61198a7093fb 0x2146cf82b90109 0x29c43748c34810b 0xeec49f89b08dd3) (w 0x1ef418088be927f 0x30d449e890494e3 0x3776303870c9bb3 0x377e3a1830f05c9)) (q (w 0xdf422e83510871 0x1bb41d583ad08fa 0x1db41dd8d950d8a 0xaec6aa4de3911e) (w 0x379e0428de588f2 0x217c6f4c0a10ed9 0x27026f5ca1f08f2 0x48c09280f90766)))) (q (q (q (w 0x24ec0b1816508fa 0x1a74216843111a6 0x25c51b84650d2a 0x223c3e9888d0f66) (w 0x22043fb885f106a 0x287c23c812390e2 0x2146f38deb02ce 0x369e6d38deb8216)) (q (w 0x14f6184853d05c1 0x369c6f6c71702d5 0x11e442f4da79bd6 0xc5c32186949bdf) (w 0x1684252818c8c87 0x1c2439d85730a06 0x2e04322864704fe 0xdb40f98163100e))) (q (q (w 0x34ec399804f024a 0x271430786170cae 0x93451a80f901e6 0x140e0858097166e) (w 0x32ac61ec3b31879 0x24ec0b1843108fa 0x37c634a869d11a6 0x3e428182f90626)) (q (w 0x221c59b824d146a 0x22242e485210a72 0x21c43fb88351926 0x25c32182291102) (w 0x37ce3fc81bd0216 0x19526fac5ef1ac5 0xc4c69a87030862 0x9342f282f90b1e)))))))))) (q (q (w 0x116c231845f0a06 0x14e46f98887166e 0x1fe40de8df50a42 0x324c44485c91aa2) (w 0x220443887f7106a 0x25c32182291106 0x7cc17045038216 0x179469d843f009e)) (q (w 0x2cdc1268293146a 0xa146fa860f0a72 0x8a42818227045a 0x21c464988890c86) (w 0x20d43fb88831102 0xf9c10b012e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,14794586003383372562438),(6,125356406538375),(8,125356406538379),(9,125356406538387),(10,657604719695413264),(14,827026162938464884109095346190),(23,133606435250206),(29,75264524642109965081100456),(37,954875282531164297),(40,309515235402071392051897032733),(56,47193029763942231168648880212066566154),(66,8228090125673095700567),(69,122406174417886809864421391),(80,70373106638865),(83,1121528814205984944),(92,117660227911766),(99,549957784193497929607120731413282958934050),(120,819738700904062999),(133,1425454),(142,8412670170694258139277),(145,623996741096673970008357519407),(154,64684431138816591129526358),(164,35738087718941),(165,254561454045015801171039364215320730935327),(167,100059182391311),(169,1288077325338140697),(182,80273610948643),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(192,14905419600110310195234),(193,92918531571846),(194,99515601338502),(198,194621209362531),(201,2089335797133173826439968242941962),(207,10846928735012546469894),(208,10847144907794660253702),(209,10847144912192706764806),(214,4722884455657577693222),(219,16644751512),(220,126455515504774),(221,1035927981128999046),(229,1071984816164249742),(233,70427603630808318149271692),(241,10994520702001000833034),(242,10994736874783114616842),(243,10994736881380184383498),(247,139104060145757),(248,8781713157805590397102),(249,189337448158801799528952435084173821635380817466482717),(250,128655344099466),(253,3033037473240267884638032850695814361452257294),(287,2271877479334687806636249575604240),(304,11289668611578937106450),(305,282280554095039643588122443794),(306,11289920815357093109778),(312,14362542201),(317,837769598330101906),(318,1089973376620331187),(319,1089971177462849682),(320,1089973376486105234),(321,1139547611231649980),(326,15385107008019447037972),(339,16644464807),(377,174245343079359018887799839951105105870879),(385,2515266397298923014271456770277404),(391,125356406562984),(392,1441220604597854256),(403,14794739153262386675778),(415,116010960470195),(418,9298240007917839073450),(428,532540),(432,1085498367919333552),(434,1049465169229701263),(439,1486246156249423882),(450,85770296107038),(457,1139547611030405333),(458,10201538590),(459,53198639723788536736989320),(461,56825417187140972093505674),(462,1139547610829095133),(474,13577380167729594302541),(492,1522263958689046546),(493,1522279351851835410),(508,1693419988130340967),(515,921139219441970303187357958226),(522,1094496769671618713),(528,70370824765457),(532,64986515114354246910296094),(540,297135835747199956538173702168),(544,9335174031210683580598),(570,1139536064882999453),(577,194620672491619),(578,194621209395299),(579,16242262243),(581,15705358563),(582,16242229475),(583,16040878255),(619,2535600816102142132265419658395682),(621,13282160193960348811304),(622,13282196222757367775272),(623,13282196226605859799080),(628,9187550532425552830630),(632,136905573867689),(633,623997044361407791260415721672),(634,5111781311226268844893320796045480),(635,74962256325246109491724454),(644,626472924366164552817562976456),(645,1071985919098724522),(646,9664061455),(649,131406874632330),(654,1090000867967975594),(662,114852565094406983399596124),(665,2271899778577775211286597128749090),(666,2515288693821595332952751874785324),(667,13429788193594314162220),(669,1049465171914449106),(670,344407132007951687922305863251728260079760),(672,1139544862251368636),(673,138554371817693),(674,133051108442199),(685,111225898316026438285582384),(690,139104932995102),(705,4722780858017908998161),(706,1071953480082833547),(719,13724918087124272185396),(720,931043344366755122988932988980),(721,13724936103172250435636),(731,9335156008563756302517),(732,76473708765688922161774772),(733,1135041812513841332),(734,1135043461982617780),(741,9187550532427432255689),(756,76473708738656327737770163),(757,563012080190840879),(758,3539072),(764,8389140540),(771,14351864145614343323654),(772,38688024574639534078345233),(773,14499438098204019736582),(774,14647012050793696149510),(775,14315123789751604543522),(776,2312442300355490579888528234397714),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,231450889044006),(781,3481969),(782,3514655),(783,3547451),(784,9335174027361922941128),(786,14361542681),(787,3350793),(789,3481873),(790,3514641),(791,3547409),(793,3186967),(795,2373289537630070031098943830769682),(796,163425615864559321056148537350),(797,3318043),(798,3350811),(799,85770296336414),(800,3514653),(801,465521976776029210512845955086),(805,70370824765454),(806,2351232),(807,14499591230488700059682),(808,563012083009732650),(809,163425615864572832405390508047),(810,14499591248083033849922),(811,3187043),(812,133606032556210),(813,3186983),(816,3350823),(817,3186987),(818,1139541563380875469),(820,3350827),(821,316946806196318497931247566862),(822,2482304),(823,15772401839),(824,3547439),(825,846779544618852499),(826,3186995),(828,282270278373146871828672757766),(829,3350835),(830,3187015),(831,13651153631026661179442),(832,1396172513025081391),(835,3547447),(836,12684623937),(837,3416379),(838,9335137998015349260457),(839,13208332681418425950255),(840,1058449279075868829),(841,80273610948675),(847,3547457),(848,3219821),(849,175930249584693),(850,3219787),(851,14647165200672710262850),(852,3285347),(853,14942313105852063088706),(854,15052993570294320398402),(855,4103505916690493054526937070523963172245274690),(856,1012721393541574235948121825294),(857,3318091),(858,9298276039463033012434),(859,3318099),(861,3318109),(863,3023183),(864,1139547609687875765),(865,3514703),(867,3187027),(869,80273610948709),(871,3383639),(872,3449175),(874,3514711),(876,1085492868750647441),(878,307039356319737415769300418588),(879,80273610948638),(881,1035908187906162790),(883,563009332418404381),(884,4722875449007340527663),(885,1089951383434608754),(887,1080944184179867760),(888,71939757079054428111249543),(891,1139539913509281979),(892,3449191),(893,3481959),(900,3416427),(901,3481963),(903,1116972981198831736),(907,1139547057717362845),(909,1135028616293875868),(910,576508584750604319),(911,136355885326525),(912,1099011914909311159),(914,3383667),(915,3416435),(916,3449203),(922,102266595106962),(924,38690238458685894813351996),(925,3449209),(926,702630265642000443),(927,1548353),(928,70376865300584),(929,125356406628520),(931,563016481593065532),(932,1441222253865295901),(934,8590688336),(935,8590860380),(936,576529479565672540),(937,1504264404861640778),(938,9298276039463032807607),(939,70370824732686),(940,2454431560583041301546289728946210),(944,128654538793115),(945,73450582312183786861117594),(959,136349912072220),(962,684627416971264024),(963,8412715207792929251482),(979,8633918497494601515146),(980,8929070911221921120426),(987,4722659249833927589905),(995,2629760),(1010,13651153627726985224245),(1011,1121528814205984976),(1013,819735405792378934),(1015,837749804301860922),(1017,80273610948672),(1018,4722929494952654798896),(1020,117659825143894),(1022,133605831188693),(1024,133605831123122),(1027,333304857412976654),(1029,16175128798),(1031,842270998262898835),(1033,138550546071676),(1035,122060220317767),(1039,8389533725),(1040,123616834470152191827386402),(1041,13208413748962376736809),(1042,1288077325875011598),(1043,1612398074985767010),(1046,1094503914618151051),(1107,1135043461781430389),(1123,16309215430),(1124,8929224051753341321291),(1125,183626025746502),(1126,196819561537571),(1127,9150233644884560453681),(1128,3383655),(1129,3383583),(1130,2629919),(1131,136354878128230),(1132,1035911485300023401),(1133,70373106745392),(1134,136355549216880),(1135,238052857880624),(1136,11693407031349535255176422597055053317331902144526),(1137,3088705),(1138,4722911482203211309104),(1139,14430027926),(1140,3383599),(1141,157788509274192),(1142,194066956673046),(1143,3383424),(1144,2891904),(1145,824241750708305944),(1146,1012721393541574235948121702410),(1147,1445681871819456526),(1148,7505387898412310108050120418091106),(1149,3022976),(1150,3547423),(1151,1058448728514674830),(1152,11142297321521979711530),(1153,103366643761179),(1154,1441222257086570543),(1155,3506304),(1156,1292559484488859662),(1157,8855139778499468304443),(1158,108205613165563492789141574),(1159,999917328065044615),(1160,11142315338119512449038),(1161,136351924805690),(1162,136353804664890),(1163,226507516026928),(1164,1094477525801844870),(1165,102266796662930),(1166,14020088512500382261301),(1167,999917328803635350),(1168,1288059732078305294),(1169,133605092835482),(1170,1139544311153205436),(1171,1139543212648366288),(1172,8781695141208057634991),(1173,68308736531263476317208622),(1174,1139547611231568050),(1175,9335137999664885547210),(1176,176473696813070),(1177,38688024574640083834159118),(1178,851266649557827642),(1179,136905574195401),(1180,963850593868234838),(1181,3514721),(1182,2892097),(1183,576511334200762385),(1184,3481935),(1185,1056798),(1186,10201604120),(1187,2744623),(1188,3449143),(1189,563013731270271005),(1190,86322065752122),(1191,12483305530),(1192,1134987379708313724),(1193,2028448957264014187371642338213922),(1194,3440768),(1195,3481903),(1196,38688024574640084908032014),(1197,3383607),(1198,1292563332980850710),(1199,157783609884694),(1200,16980418780),(1201,2810143),(1202,391843407506694170),(1203,4722830383871055749134),(1204,1040432131183337622),(1205,139103523545288),(1206,16643711006),(1207,136351656370230),(1208,136353804632118),(1209,3416445),(1210,14315123807345938333762),(1211,16980418748),(1212,16309330098),(1213,122060220317843),(1214,824241204979908742),(1215,8781708627814328426662),(1216,1139547611231699122),(1217,129208119345182),(1218,3383631),(1219,576511335207616526),(1220,9298280537558256320614),(1221,139104933011688),(1222,2744607),(1223,9187528005075795230806),(1224,2031745),(1225,1044962120432017583),(1226,1040432130981970062),(1227,1134992872366907451),(1228,8486340029205837258813),(1229,8929061886975671803965),(1230,13208413754460270542886),(1231,4722659243235783917582),(1232,157785287868430),(1233,465561775549407417096910745158920901509151),(1234,1053905541636317214),(1235,1089999759597133854),(1236,16309330130),(1237,8781492448984833335435),(1238,614091106047893552814687125672),(1239,1035930179346415643),(1240,1441222253865197585),(1241,6494024117452704669832),(1242,11879694480),(1243,1026938926702100680),(1244,138554371817676),(1245,12550840474),(1246,157788509052988),(1247,4722659249834732961818),(1248,2028448957264014187361744988487686),(1249,29922832695026112912244742),(1250,2170465435547780508135207559380998),(1251,1896143544818540660),(1252,1135043453391888414),(1253,11142315338119445266446),(1254,1612380482732572742),(1255,16711360576),(1256,175934545068097),(1257,9150422825756194070571),(1258,1071985919098314891),(1259,1071985919098216587),(1260,1139543212648317098),(1261,1139544862318485724),(1262,999917328333758611),(1263,2028384577127457100133599765872650),(1264,1139543212648169648),(1265,1504258906229702670),(1266,999920077649698963),(1267,1103514963975757970),(1268,8781438401940410212494),(1269,13355960682153647882282),(1270,963870386016665623),(1271,4722848401019082522671),(1272,1085498367650955313),(1273,1094492920508293259),(1274,3187019),(1275,14020088508102268911676),(1276,123617277192009961460531234),(1277,13577366650333239574576),(1278,15906463915),(1279,1053964373361049804),(1280,100615380688935),(1281,138551150141596),(1282,1053968764360220736),(1283,1094496769671618707),(1284,576524531696156754),(1285,9187577558973267345608),(1286,8486326530506415587462),(1287,616567590700032066023346012305),(1288,16616688732438838669006218255830958086),(1289,8590467120),(1290,1135044011537268948),(1291,1094477526070509718),(1292,1094477526070542490),(1293,139104060407869),(1294,134705007009948),(1295,2064513),(1296,133605562704022),(1297,1139539913240846490),(1298,12507189738243388162054),(1299,1094498969164882074),(1300,16712106153),(1301,122059885224090),(1302,1288077324264357913),(1303,1094498968359362743),(1304,124807925784691),(1305,1099011915513651410),(1306,247725469376626702),(1307,175930249584669),(1308,1121529913046376658),(1309,7505387856700126030729720984199195),(1310,13356005721448725102666),(1311,109412682498185),(1312,9187564047074940551344),(1313,117570471193471488694116367),(1314,1094478076094898330),(1315,134702725243050),(1316,1288061931101593622),(1317,76171514199768713148104873),(1318,70371898548250),(1319,4722888963655520280658),(1320,1657386792527913033),(1321,1071985919098437771),(1322,194069171617862),(1323,136905574195431),(1324,18777373889420711876228171802628988962),(1325,8966176068551893532811),(1326,193528073289820),(1327,8892402627248079167657),(1328,3408000),(1329,15200693646216236204092),(1330,1288077325875011610),(1331,576493741612089370),(1332,576493191252230170),(1333,1035949974516023496),(1334,70372435574806),(1335,122060220809351),(1336,9298239962829606625341),(1337,13208413754460270772294),(1338,71939720365713015237370023),(1339,1121527164602957993),(1340,1071983720075288745),(1341,1121529913046130869),(1342,8781695141208057888968),(1343,1139547611231781084),(1344,157232243359761),(1345,9335174031210750705864),(1346,16616688715106468934918845048620662790),(1347,13318999609771288756258),(1348,7302553858654636807934968194465862),(1349,1071983720075411561),(1350,1441222257891876923),(1351,4722780858020794720273),(1352,3473536),(1353,16175161566),(1354,360328654200455182),(1355,8929224051753341321418),(1356,999914579554689163),(1357,122060555894867),(1358,1396163716932059167),(1359,122060555313179),(1360,8523395679382683443335),(1361,70370824765462),(1362,851282596369686674),(1363,8590467132),(1364,4624934144912462768721202051760281),(1365,123615100178952993743429638),(1366,122060220710935),(1367,8781442908838840983698),(1368,1666466560019808338),(1369,1094496770006950035),(1370,1878064824006230098),(1371,2271899778577775247328590166507564),(1372,2271899778577775247328590166507581),(1373,2271889873848535090615370251567138),(1374,1630361895557636173),(1375,133605830877331),(1376,842273746773524627),(1377,123615100291544634567647238),(1378,563012083009781840),(1379,1657393389933256808),(1380,9335151511563212128460),(1381,1094477525197996179),(1382,122060556288027),(1383,122060555247643),(1384,14757656497436332810258),(1385,15772475614),(1386,122060555313227),(1387,1288114711418036255),(1388,1058466872805515403),(1389,75264524673637914204881096),(1390,122060219768855),(1391,13208990287230585585702),(1392,9335169527061367455956),(1393,14462706768234112671750),(1394,100957333674372041076719688),(1395,9187564043226112720977),(1396,2515296122368525333366585419956258),(1397,13355924648406880313355),(1398,16175128791),(1399,1071983720075436198),(1400,122105197364106410166902818),(1401,13429734148749316948029),(1402,9335169527061703000269),(1403,1085494518957662409),(1404,76473524199153047258488986),(1405,1040453574143172743),(1406,103366643826845),(1407,842273747780214938),(1408,8781474434036232470663),(1409,623996742166823858302160109778),(1410,2040037),(1411,6936818041062713122950),(1412,15503966383),(1413,999917328065290393),(1414,1139544311555612853),(1415,183624683593798),(1416,134706416558269),(1417,111225898316026437949849648),(1418,1012735900393173226457181380626),(1419,576493741612023834),(1420,111838108835827811588161620),(1421,132506923581645),(1422,1089975025887764626),(1423,1139547611097555113),(1424,12323911287394498347078),(1425,238047958712342),(1426,70126220951346121952247982),(1427,8929066404872709161106),(1428,1949911),(1429,576524531696156722),(1430,999917328266346631),(1431,4722780858017908998166),(1432,846779546028187787),(1433,846779546028163211),(1434,68723839295536),(1435,1053945679448522926),(1436,1058448728716075162),(1437,1666447872617250931),(1438,122060555894859),(1439,8634076146573316931722),(1440,73148646162831639058219212),(1441,125359158263965),(1442,76171182144862937690120394),(1443,6774587281134231325916529580097602),(1444,8966189605742276329642),(1445,1139544862318362829),(1446,8929061901822569136274),(1447,114852675792881974466011165),(1448,1040453574143320214),(1449,12618090908207934595091),(1450,14362845270),(1451,1135044011537342665),(1452,117269494144196338226946082),(1453,2744448),(1454,1288059732078313497),(1455,130307027779789),(1456,13429788193594314203180),(1457,1441222253865295925),(1458,122105197422654854925770786),(1459,102816485294234),(1460,100067639099446),(1461,9150404784419448447030),(1462,8781442908838572466311),(1463,1139544860908757171),(1464,71939720181062681064751242),(1465,122060556288147),(1466,8781695141208057569449),(1467,1094478076094660755),(1468,3506241),(1469,73450582312183234219262006),(1470,1121529913046163637),(1471,1040428282691272873),(1472,103366643761299),(1473,9335079444071958773914),(1474,13651113095330338922551),(1475,999920075032182923),(1476,98416425255046),(1477,73451025250240728497700998),(1478,133605831139506),(1479,133605831139509),(1480,8966135551548611543186),(1481,8929066404873044705419),(1482,8781438389294415822982),(1483,11806492703664504176669),(1484,72846451619420630209118346),(1485,891425031574052344718489354278),(1486,8523422700980582056135),(1487,599232499111764944048062873734),(1488,13651113095330943262802),(1489,11031603344631304355874),(1490,1878064824006098994),(1491,576487143736950822),(1492,1396179110363324454),(1493,1071983720074961031),(1494,13872528072909484089448),(1495,1878064273109434418),(1496,599230082293228958457462407307),(1497,1089992620221554834),(1498,9187564047074940698790),(1499,13651113095330943262770),(1500,9335174031210079281335),(1501,9187564047075276095689),(1502,13577380161131920097297),(1503,70371898548246),(1504,117653515919375),(1505,1080966175620202523),(1506,391843407506694158),(1507,911200340408682802216799174704),(1508,13577366650333306880080),(1509,134156727894231),(1510,183626025746446),(1511,100954161410866409458188302),(1512,1441237651054665758),(1513,202317723697256),(1514,562985691509047338),(1515,4295352335),(1516,163425616307353245215308726278),(1517,133052987932786),(1518,102266662355002),(1519,6715407572583371096198),(1520,8781677098768646135976),(1521,12080971806),(1522,8781496958631842013354),(1523,8781492448984833540251),(1524,102814739316764),(1525,9335169527061367193780),(1526,12080971840),(1527,6899893027719043416128),(1528,824256600088977543),(1529,1085464278964977830),(1530,9298244511517399384240),(1531,8781690634858845749382),(1532,126458199072832),(1533,8966189605742343676070),(1534,12550840490),(1535,1071953480082866345),(1536,130853629149353),(1537,96218677321870),(1538,4722641234886199042070),(1539,1053964372689502346),(1540,968374537145409671),(1541,1058473471284658342),(1542,8929278042715825545322),(1543,9298248963432396005392),(1544,16175194339),(1545,1139547611231781052),(1546,8486321992267675230262),(1547,1139513522210095274),(1548,8781708649256550097071),(1549,1071983720276967638),(1550,1071985916481233065),(1551,1099011912359174291),(1552,1139542662825083061),(1553,8191322758107861549202),(1554,8523413698176957669511),(1555,8781442908838773792903),(1556,788223404620783751),(1557,1071953480082710663),(1558,1139540463399272636),(1559,1058467972987986059),(1560,1139544861445783740),(1561,14362288158),(1562,23623245916),(1563,532528),(1564,128655344099471),(1565,589330189383521995011975880870),(1566,15053088154682923745346),(1567,1085466478122246174),(1568,7416311777694326096017),(1569,139100771664029),(1570,914332989407846546),(1571,1139547610761617589),(1572,491550),(1573,139104597278901),(1574,1139544862318485692),(1575,139104932823221),(1576,11585037196439035723823),(1577,238056146731073),(1578,1139544860908757149),(1579,13355929156955920621615),(1580,9187550532427431927977),(1581,14430126230),(1582,131953609809974),(1583,157233317142554),(1584,1508732266602610702),(1585,1441220608355999797),(1586,21475369020),(1587,68727597858920),(1588,175929444278319),(1589,76473450493250893776396464),(1590,9298276039463032750258),(1591,73146875099735434166681735),(1592,13208386729564038815782),(1593,138548129792081),(1594,85771571306524),(1595,8781704123664945242278),(1596,1094475326778835008),(1597,132507124932784),(1598,1135033558256771143),(1599,183626025713678),(1600,9298276032309361516649),(1601,9150675058121249792105),(1602,9150639029324163661929),(1603,9335151500564874297500),(1604,589328374113175133553677123718),(1605,16643711040),(1606,136351522816120),(1607,9298249001915302977622),(1608,8781708628364822446255),(1609,9334899248403306782767),(1610,8781442908838572515472),(1611,72846562340433964538658987),(1612,9298276038910189830261),(1613,15235186856),(1614,1026923531660058792),(1615,8412526037914667270278),(1616,9298249016208954138736),(1617,2028392006581302911773276692037642),(1618,13872528070710125273191),(1619,1058449279075877039),(1620,133605562704007),(1621,123615100178952994481725446),(1622,1012654900665982928595003260938),(1623,999920077112828061),(1624,102816283967627),(1625,1058467972317143179),(1626,1085463728873414798),(1627,8412557571358597644442),(1628,76473450448206100000374941),(1629,18777373889419200718953653516160606242),(1630,13577366650333239312401),(1631,940890953411425507378065145907),(1632,1058470170803429546),(1633,8670987630975357599883),(1634,968374535332282392),(1635,122059884806219),(1636,1396179110363324438),(1637,1071981518434721962),(1638,16711966903),(1639,1139513522210095258),(1640,122608969900166),(1641,133605092581515),(1642,98967322034200),(1643,8892357563211104788625),(1644,616566986126441793164238241960),(1645,8892357580805304287377),(1646,963870386016215063),(1647,8120926288),(1648,133051108499570),(1649,71939720181063231424749703),(1650,69518842685763405895426071),(1651,68915413302585409808678928),(1652,126455918166118),(1653,11437499296285878313007),(1654,9150620988537844391975),(1655,1085495069049110694),(1656,16309215382),(1657,133606300901577),(1658,133605092892873),(1659,1094502817858248858),(1660,508957338582114326),(1661,28455182449),(1662,1504242962169978911),(1663,12322888959833321889823),(1664,1396163716931960863),(1665,11806492730053185994799),(1666,11437247068317056942099),(1667,16443154561),(1668,157233317142550),(1669,4722659242686028103697),(1670,20771215905378286088261154794421739554),(1671,1121513967241822294),(1672,109412398870107956040917039),(1673,1099011913835569335),(1674,8781442908838773768327),(1675,963849490866233359),(1676,14942425704639981224002),(1677,112736502093620529255030818),(1678,511837851565378320655200560388491272790050),(1679,747805852612901954708832616486),(1680,7896017208799139078230),(1681,15053106169082238533698),(1682,222109000056931),(1683,999910180501299293),(1684,846779546430816403),(1685,10847144907794660253719),(1686,614090803816416128956676489358),(1687,2069053383298060412922936460328966),(1688,8781690634858845749391),(1689,1914089222441812010),(1691,117570471193471488694116358),(1692,8389140539),(1693,117570471175457090184601610),(1694,921139219441970303187357696050),(1695,8892294512816187367510),(1696,70377133318203),(1697,8590688273),(1698,1071953480082833423),(1699,16175055023),(1700,792729753094307879),(1701,14362820694),(1702,9187564044325020401750),(1703,4362567728),(1704,8892294512816187121750),(1705,10884029392041627942946),(1706,1121513967040274518),(1707,97315369525308),(1708,1071953480082866191),(1709,11584825526706189361181),(1710,8276050094276458866467115763253258),(1711,589324142725232520416308838486),(1712,139104060145821),(1713,76473450493255292292661424),(1714,11879317569),(1715,963870937652076630),(1716,117660026347606),(1717,106394807264085375810707536),(1718,136353804640425),(1719,64684283546847403920375894),(1720,70376864882736),(1721,8120705072),(1722,70376328011823),(1723,1855549574513958959),(1724,13429788193594314154028),(1725,8892402627246401388689),(1726,66497856761726133561598092),(1727,576522879072960559),(1728,626472924403067048163498590353),(1729,33067857343278268256500813882572209388418291269666),(1730,103912439291952),(1731,576519582752784426),(1732,4722884455657577725994),(1733,963156038625489477954127020063),(1734,1010267275345448851108805279782),(1735,487304290122605574901487157182466651111458),(1736,122056126210123),(1737,1288077325875011601),(1738,1950129011758063633),(1739,9335169524304802873450),(1740,1026923531659845782),(1741,8412557571358597644445),(1742,136351522816087),(1743,136351724019799),(1744,71937580309205584502317078),(1745,163425616491775641710397349894),(1746,4722659243236857733142),(1747,67404514345549944361001104),(1748,70377133318173),(1749,9187527987488172671030),(1750,100065222467638),(1751,188022327369750),(1752,35736208490510),(1753,130845172359183),(1754,576508584750473230),(1755,114852675792886372512702541),(1756,1441222253865148433),(1757,53171716289341138728220675284920500258),(1758,38689869460746877603864623),(1759,8389140509),(1760,819740902477537334),(1761,2810148456468903531634671504824420723065364511),(1762,13208332681419566800943),(1763,11142045110595588571147),(1764,247725470450442262),(1765,70370824732689),(1766,136349911539740),(1767,4722875449005528547375),(1768,95666102075414),(1769,16107307089),(1770,1504250109666451470),(1771,576508586428194830),(1772,576522880884940847),(1773,136901278507038),(1774,13466420430076284846086),(1775,1026923531458642074),(1776,55012766377007274868989983),(1777,2810185200649643208851814024219333172442365966),(1778,136904164188246),(1779,9187482954240275783833),(1780,7895855052268545515567),(1781,76170554725851710021181593),(1782,9335169496820636459152),(1783,14965981248),(1784,436943829228836723598377628701584485629958),(1786,76473450484243694655865008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2560127,get4 s2560127 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2560127 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e231845f0d59 0x32ac2818c3d08f9 0x5940b1843101f2 0x1a5434e88d31276) (w 0x25c0f982e70626 0x20d444687d30f66 0x21c444087f710be 0x185a0f9c9910216)) (q (w 0x11e40f94c3d85f2 0x37ac6d381671bca 0x181442f4d35810a 0x8c404486429b4f) (w 0x6f4315801c9bd7 0xc1418a87f90d36 0x348c3138deb05ce 0x1b14376843108fa))) (q (q (w 0x21c408c87d31b2a 0x8c404483bb1102 0x763b6885f02d6 0x264400e8ded111d) (w 0x2140858de7111a 0x189e6d4888e803b 0x365604b82e70c85 0x37c447480250425)) (q (w 0x365418a89330d2a 0xecc3554da9812e 0x2d9466f842d0862 0x1fdc440887105f2) (w 0x21c46d48aa70216 0x59c3d987f71102 0x140a6d4c10b0fa6 0x2ec09280250c2a)))) (q (q (q (w 0x23a40b182130862 0xc54499869511a6 0x359a6cac0971b2a 0x359a6f5c5e5052e) (w 0x36a422d8deb060e 0x740b387b30c4e 0x21469a885f111a 0x7623c8de71322)) (q (w 0x2161dd842311c1 0x375a313c50d1b69 0x181428686271b5a 0x7ec10946279a96) (w 0x19c41748db90422 0x17b446d862d0d3e 0x1d741dd8231120e 0x46428687c50faa))) (q (q (w 0x7408586270f9a 0x66463089e283f7 0x7ee30281fa8c4f 0x18b642d8dbf0f59) (w 0x18b6316899706b1 0x66423e8ae710a1 0x8b430b8d010a06 0x324c42a899f044e)) (q (w 0x1fb417382f905fa 0x3f4211884d1092 0x234c37286471292 0x1a541898097104a) (w 0x1eb404b882511a6 0x1f72470c82f0f9a 0x236c573c2330aca 0x318638e87a305da))))) (q (q (q (q (w 0x25c649c1271b61 0x238463087cb0f56 0x18140b3810b0c5a 0x238600e8d4b03f6) (w 0x58a630c9910e39 0x25c1768127137a 0x352c630882f0f56 0xbb45534c619322)) (q (w 0x59c63087a30f9a 0x42c470899103f6 0x3f46e841fb803a 0x31863e7883111c3) (w 0x264269ac18f1a01 0x7ec63089cf939e 0xae40fdc01d1a96 0x36a6093864a98c3))) (q (q (w 0x375a6d6c1dd162d 0x10943bd8db18776 0x42c6308d4b0a1a 0xbb46e64db5803a) (w 0x24546da8167154e 0x25b4630801d1a96 0x318600e8d4b18c2 0x31846dac2b91321)) (q (w 0x36c43b44c6183f6 0x59c6d487ae9b63 0x352c0858bd71b62 0x1f3c00e8c61108e) (w 0x11e40fd8db518c2 0x17541c18ab8803b 0xc3c16e41fb8ba2 0x326a55cc9770e86)))) (q (q (q (w 0x4e409a4c618576 0xc4c4828a70826b 0x4464e8cce8273 0x24e40428950920b) (w 0x1fac349816d0d96 0x378a00ac605002a 0x25c30288711102 0x109438e8842810b)) (q (w 0x14f26d4cde90c0a 0x4f438b84710d82 0x3f468587708a7b 0x42c5b4800d0e2f) (w 0x18243b84db18c0a 0x2da400982e701fa 0x181400a80db0736 0x14f409e810b012e))) (q (q (w 0x2da438b8010802b 0xaf40428db1002a 0x42c30281190b7e 0x36a409e89bb0a7a) (w 0x560858605003a 0x3782042c05b0c71 0x26ec15e87f90c0a 0x1c721cdc13d0216)) (q (w 0x42c4b8853d8c0a 0x2d0c55446098736 0x22242b783cb0792 0x18142f786430466) (w 0x7440e68689027a 0x26ec15f86090312 0x181400e80150736 0x5609e810b012e)))))) (q (q (q (q (q (w 0x367200ec9f91a45 0x359c15a813d15fe 0x4f400a8aff0572 0xafe3608ab8802b) (w 0xe6e006801319cd 0x204a304c3071bbd 0xc4c17382bf0296 0x10fc0b188d30d2a)) (q (w 0x370a0a5c6050242 0x2da215fc6050b92 0x25c16f824d178a 0x20e430488448c87) (w 0xc4c34a88d3104a 0xafc321860505ce 0x25c15d82bd0296 0x52e6f280150216))) (q (q (w 0x42a15fc2930e85 0x14f60a5896f0a7a 0x1db41188d95127d 0x48c44687b303e6) (w 0x14f443888810fee 0x5408586050296 0x546cf82b9002b 0x378200ac0151ad2)) (q (w 0x352c08582bb057a 0x55a091c605002a 0x48a0a5c46b01be 0x34e442241238572) (w 0x7ce4e988b682af 0x362a29ec2b517b9 0x23146fa8d9713a6 0xb9c17482ef16b2)))) (q (q (q (w 0x2284451887d0c0a 0x8cc45e8227101a 0x30dc3028aa70216 0x30404546099226) (w 0x48c21286088c87 0x302a00ac0151a96 0x18d40814123868e 0x5623c80148207)) (q (w 0x183a304c6031afd 0x299a31acd3716c6 0xaf4009471784b6 0x4f415d82df04fe) (w 0x24fe126829e8e3b 0x34c24b7cc35107d 0x2df45f149d38bde 0x283e3eb8a0f0916))) (q (q (w 0x121c6de8cd90fb1 0x17bc5258a0f0fbe 0x1d7411987dd044e 0x1f2c30287db0462) (w 0x25b2507c7d312da 0x283e3e98a0f15ce 0x12c423f8b7d1bb5 0xbc3ec81990676)) (q (w 0xbc38e8384805f 0x1f5c3028a910df6 0x1f4c3e487e30f96 0x283c3e9896d002a) (w 0x30b2017c0150f92 0xbc4f085390796 0x1f5c3ee875d141e 0x8c411982270f9a))))) (q (q (q (q (w 0xbe00a87c9186e 0x2d621c2c33b0961 0xae44b6471d8cae 0x11e401780150fa6) (w 0xc143fc402f8e7e 0x1f5e15a8be28f93 0x1f8a507c30b17b9 0xaec6ed4aa99a72)) (q (w 0x2b9e29c8d609573 0xb0c57fc4251a95 0xbc00a8ab90fc2 0x3400986ee802b) (w 0xcfc2c440138022 0x11e400a402f8b0e 0xcdc5458bd2802b 0x1f3c470885e867f))) (q (q (w 0x238600a84791062 0x2a2e1b4845b08ad 0x238600a89cf11c1 0x2fb21e9c3d31381) (w 0x238415a89cf8562 0x6646384015802a 0x2ae623c888a91c3 0x33225e2c12702c5)) (q (w 0x36743fc4cd981fa 0x22cc65288b699cf 0xa642c44d619152 0x7744594d678522) (w 0x25c3e64d6990aa 0x754290866a9aff 0x19b633682148cd7 0x29226c5c5ad0a81)))) (q (q (q (w 0x226c0094d9581ca 0x365e19d88aa8027 0x21626cec0ef177d 0x54c6f74d9f886a) (w 0x36a63e7878d0c9a 0x23121cdc7710735 0x1e2a3b8c7a1086a 0x109c4474d9f9b3e)) (q (w 0xee446e4db18f42 0x109c3cb4db588fa 0x81c00a8da89b73 0x36f63a189809b53) (w 0x7c62a3853903e1 0x11626e1c031142d 0x12ec20e4dcd8192 0x367c524877e9baf))) (q (q (w 0x43c088817c9bbf 0x378e1dd87789bc3 0x379642d81dd1171 0xefc1e1842f0d59) (w 0x440068c9e9bcf 0x37a61498280993f 0x2eda6f5c3b90fb9 0x2ede45d88b31942)) (q (w 0x23e2606c5231819 0x148c3a848f98902 0x6ac0e784c09bdb 0x37c6232852c8357) (w 0x37ce3cd84271111 0x212e3c584271095 0x33da654c4791951 0x152452f4cf7893a))))))) (q (q (q (q (q (q (w 0x2d262a68b4894bf 0x283a078c29b01e1 0x15444944a0f8612 0x308614a8c209253) (w 0x1d8a6bdc5491af5 0x17d41da476384ce 0x332e2478cca876b 0x26b22adc5fb0ab5)) (q (w 0x5c44ef49ad98f6 0x328e0b88ca293bf 0x2ada53ac48f14e9 0x125c2994ab7892e) (w 0x14d624b85348a67 0x1ce2574c49715d1 0x5cc50847398be6 0x37663028dd89423))) (q (q (w 0x26c2378c54f0de1 0x17d43fa45ff8bfe 0x1ba630186e88feb 0x278a6fac3bb0755) (w 0x2edc4554df78776 0xcbc59f4df9917a 0xfae60383eb07f6 0x25ac2f28af50b6d)) (q (w 0xcec3ec4b3f8316 0x113c13b8c449bf7 0x278a6fec58d08a6 0x36bc4384dff9282) (w 0x380e0668c069c03 0x38160d8855109ed 0x26b2568c00715a1 0x153c28c44f589ea)))) (q (q (q (w 0x381e2478754935b 0x2ab2704c425111d 0xf8c2274e0b866e 0x37f43fe86b49c1b) (w 0x10944444dfd87c6 0x63c4ce4e0f917a 0x28042584e11866e 0x106c1e883370afe)) (q (w 0x3245834a01882e 0x38562408a009c27 0x2eb270bc1a50b09 0x1cdc3ce8bad899a) (w 0x10d446b877111ba 0x5e41a24e1991de 0x3876087897a9c37 0x31b270fc3b913c5))) (q (q (w 0x9d452d848b0ec6 0x38860dc8a168ec7 0x2154711c2ef18c9 0x2832712c869117e) (w 0x1d8a713c273021e 0x10d43c28e298282 0x38660db8e19140e 0x1ab459a8c631041)) (q (w 0x23bc30d8695076a 0x1e0c3c7878d19f6 0x1dc446e88d90f26 0x10d421684311b3e) (w 0x6e4560461b9c32 0x1e0e0398d7c8373 0x28320dcc1050371 0x236608684171676))))) (q (q (q (q (w 0x21bc435885f0b22 0x42c2128d77141b 0x2cee530872711de 0x283267dc10d12f9) (w 0x23647074a0d884a 0x1c9c59d8ca11176 0x21aa46cc61b14c2 0x2cee432886f175a)) (q (w 0x21ec4568cbb0ab5 0x164460683b51012 0x10c421684990b82 0x22142668c66876b) (w 0x2eb66418c668ab7 0x35844108d230a59 0x5d418f8493062e 0x105c1e88bad0af2))) (q (q (w 0x318c1da855b021a 0x1c6434a8431084a 0x1c9c47787450e6e 0x43470a43b594c2) (w 0x22c44618e091172 0x1cdc3378b3b076a 0x1be4530872711de 0xf4452743b592aa)) (q (w 0x19bc08684171166 0x22ac65088bb1c1e 0xed630d88d9076a 0x38a42adc17d0ea9) (w 0xed42f88e070372 0x1a5463447558c36 0xc4c177885691b3 0x34c5a64b3b8b22)))) (q (q (q (w 0x13ec2554bad855e 0x109420a8d4a981b 0xed630d8755076a 0x1bc39085dd08a9) (w 0x296c16f82e50916 0xb946678bee882b 0x1d560f48cb08c37 0x1e3220ac2750829)) (q (w 0xad44824a5b886a 0x6e43f9814118cf 0x6e61da8a5b10c6 0x25c48b88d302c9) (w 0x39421a87810466 0xb7c13981789963 0x35d40854cbb85c2 0x4346b741b98372))) (q (q (w 0x35be39f82e09ac3 0x241415a81b911b9 0x35de0dc889b076a 0x35dc3778e271c1d) (w 0x4fc3774d778372 0x6e46bb8d7d8282 0x42c6588a5a8373 0x296c0868afe94b7)) (q (w 0x8cc6b84a5b8372 0x2f5c3618c7e9963 0x352c20d8337120e 0x42c52d8cb1084a) (w 0x4344bd4a5b8372 0x31fe21288d71a96 0x32c621284171a95 0x35c60648d610f09)))))) (q (q (q (q (q (w 0x25c10a84a9075d 0xdd44598d690a0e 0x82c58b44a986d2 0x1ef40b182ed0292) (w 0x11542388bc31aef 0x19c438487dd0952 0x17b4530861d0d86 0x2154434810b120e)) (q (w 0x296c45581b9076a 0x4ec6bb87dc8953 0x21a408589070c3a 0x296c254812110aa) (w 0xf9465844a98372 0x109446e8e0f1ac2 0x6e42548d778dde 0x2a6c2bf41b994b6))) (q (q (w 0x337c530845b0e4e 0x330c43383b90902 0x21945f6886b034a 0xb9413a848d049a) (w 0xb9c1838aa703d2 0x2d32254c1e905c2 0x33c452dc41b1c22 0x10d46a5878d021a)) (q (w 0x21944aa86f9084a 0x377c3c04cc3801e 0x16826efc0e5021a 0x15cc68e4d1b9a36) (w 0x29cc0c78493169a 0x267626688cd133a 0x1e643ce84811475 0xda41ba83d107c6)))) (q (q (q (w 0x11c4551845508a6 0x4346ef87811b3e 0x1c24483861d01ca 0x267268eca610e4e) (w 0x172468e841b066e 0x23bc39b8695001e 0x352c21a89550df2 0x36444654e07884a)) (q (w 0x43420d8337186a 0x10946a58e0711ae 0x23bc48386e50d86 0x294a254c4a91986) (w 0xed2529c54f03da 0x2672254c1b90952 0x255434a87370df2 0x2a8c479499d91de))) (q (q (w 0xf8c52d48f381ca 0x3942128cb11a96 0x1f3c4aa8aa30df2 0x267252dc00f10ca) (w 0x352c479841b066e 0xd624cec425086a 0x296c4ce813b1332 0x17240a0800f0242)) (q (w 0x2b02254c4a9076a 0x694212885f021e 0x186e3f982730c36 0x1a5430d89d11975) (w 0x1a2465d461b91de 0x106c7088bac933b 0x281e0878a071962 0x281c52dccfb0f09))))) (q (q (q (q (w 0x1be421284351a96 0x31fc3714a0792aa 0x6e41da861b140e 0x9cc172461b8952) (w 0x4641604ac183d6 0x296e52d8183030a 0x109421a8d7112f9 0x186c254813f18ff)) (q (w 0x4dc4cc8aa69987 0x281c432861b18fe 0x114a254ccc30952 0x7a46b7461b88e2) (w 0x10d468e8e0e9333 0x59c02480ac940f 0x120452988b298ff 0x33c424688bb1402))) (q (q (w 0x1be44cc8a071c1e 0x21a453089550e4e 0x1cfc65d49999156 0x26646bb84a910d2) (w 0x6e625481b9076a 0xbb41ac43b58282 0x4ec503c7bd1333 0x12a443483b510aa)) (q (w 0x4dc50343b58372 0xed4377813f10aa 0x6e60dc84a910d2 0x21b445e8d751055) (w 0x43c67843b58372 0x86c0d28cb68953 0x89c11e877b0132 0x228c17082e711b6)))) (q (q (q (w 0x7a40dc88bd10da 0x267443643b5876a 0x1f821dac1b9076a 0x352c19b841b1b2a) (w 0x11541b48753074e 0x116c1dc88590f82 0x2c3c54686dc9057 0x1b0c34a84230676)) (q (w 0x1b9461a83f5120e 0x2a34436499d91de 0x281e42c88ef0d2a 0xf8c45b88f91181) (w 0x231422a845306ea 0x5144ce8d4b140e 0x1c9c61a845b1056 0x1b9430e86c30e12))) (q (q (w 0x21f4477890714c2 0x22f4457886d1142 0x20ae0dc83b510b2 0x267247cc4710f81) (w 0x228443e888d1332 0x216445e88af10da 0x1c3c70e81b9076a 0x5041dac1b91056)) (q (w 0x21644cc87c09057 0x4ec503c86d133b 0x20ae1da81b91056 0x20ac546c13f0e1d) (w 0x267265bc3b50372 0x20ac3878cb7026e 0x6e61da81b910da 0xed60b981750afd)))))))) (q (q (q (q (q (q (q (w 0x42415c0991969 0x1e5403e8225034a 0x152c072810d0eae 0x10d4506878c8f2b) (w 0x283602380ae933b 0xb9265bce2714b5 0x2b0656081eb02f6 0x219443581ad10cd)) (q (w 0x33ee1218e169987 0x6140bd89d918d9 0x1de26b7c17d02f2 0x69410e4d71996a) (w 0x34326bbc54b0486 0x2cd463187470862 0x3646477869505de 0x2ec2703ca9310cd))) (q (q (w 0x32ea5d8c06f001e 0x293c4334b339666 0x105c1e88a9310ca 0x10d442f878d021a) (w 0x21ac4378591084a 0x355c1104a4f8372 0x32ec5d882e09c23 0x236a65dc6891763)) (q (w 0x318c17385d51a1a 0x1fdc4388881191e 0x10c42128e091762 0x2ec647787450d2a) (w 0x3384506c2471419 0x1dc270acbdb0ef2 0x19fc64c8c0f141a 0xec40508e150afa)))) (q (q (q (w 0x11541e8845b0e9a 0x19c126826708b2 0xb8416f806f00c2 0x293c4aa87290372) (w 0x1a545d88cb713a2 0x19e527810b11de 0x120422d8a9b1411 0x222c64788870e8e)) (q (w 0x378a506ce09110a 0x115422d874d0e8e 0x7a44158e1100d2 0x1ca45004a9b8a96) (w 0x1e54500c4810df2 0x230c45c826712aa 0x2a6c3f182e51162 0x283470e8a5b03d2))) (q (q (w 0x6e40338b3305ce 0x1e5621a8425149e 0x2b040f583751981 0x19e246879500ce) (w 0x381c0868a0112a9 0x2194435885f0f1a 0x120415a87988f2b 0x25dc1268c9d0afe)) (q (w 0x23bc34a89d105be 0x3382500c9550e52 0x235a506c89f18ce 0x2834500889318ce) (w 0x2a4c21a845907a2 0x28061d885709127 0x224c03789d105c1 0x32ec65b88ef0d2a))))) (q (q (q (q (w 0x19c21284350f2a 0x19e0dc8d470372 0x1e564aa87291339 0x22c41888c631a19) (w 0x214a449c7ff10a2 0xbbc42888571742 0x209a4cecb3b0baa 0x434504841b0b82)) (q (w 0x230c45c87a10902 0xf4422d899d1162 0x1d1434a845908aa 0x255439486f911de) (w 0x12046c88852904f 0x15e40b9831f0926 0x350442b4a0d8cfe 0xc7c2498892949f))) (q (q (w 0x26745278579141a 0x1d1434a84311676 0x224e4aa872911de 0x230c6f289eb1171) (w 0xbbc6cf499d9162 0x32c422d810d0e8e 0x293c44983d108a6 0x1c244138369133a)) (q (w 0x10946a5843514c2 0x4341ba8784904f 0x387421a8cb108b2 0x17423c2c4251a96) (w 0x17463a286951676 0x17443d08c7f18e5 0x11dc19a874d0762 0x18424f852108b6)))) (q (q (q (w 0x147c28b845513ae 0x2c6c2a384351732 0x3644375406191de 0x2544365816d0d26) (w 0xdd4030416d8fde 0x209c3c283dd02da 0x12342128d4b1c3a 0x6e403387950216)) (q (w 0x2dba030c1b91a8e 0x347446b416d8526 0x387452d8b9f021a 0x32c42388dde8527) (w 0x10946a5843508a6 0x10d41498d4a8ba3 0x351c0308067084a 0x1d8c2ad40618372))) (q (q (w 0xfa41f18aff00cf 0x344a149c06108a6 0x19c16f83e90e3e 0x11ac35a406784ea) (w 0x105c3c28ddf0916 0x10d430e8d4b07c6 0x1840338907084a 0x10543d340678526)) (q (w 0x1742149c2751526 0x18742128d4b07c6 0x19c0dc8293120e 0x1860dc8d4700c2) (w 0x12e277804b06cd 0xc5a033c4650e8d 0x109449c4293844e 0x4fc20ac14114b6)))))) (q (q (q (q (q (w 0xa54186455b80c2 0x351c4798b9e8ba3 0x109421a8d4b1c3a 0x156c0dc80610242) (w 0x2bfc20a80608ab7 0x33c068858c882b 0x1dfc0a4878c81a3 0x43411384351b3e)) (q (w 0x105c6798cf50ae2 0x113c6fe896b0bb2 0x26a40bd806d0276 0xf8c5c68bcb145e) (w 0x122c06881b9082a 0x6e2030c0610ab6 0x336a030c0611526 0x26cc0a580b10092))) (q (q (w 0x91441580730132 0x52e1eb83d28293 0x88c11281cd061d 0xf5e207845887a7) (w 0x2a5a20ac373089d 0xd2a1c7c32f071e 0xf944f2435d86ba 0x105620a89fe8ab7)) (q (w 0x1b2e5b8806b08a1 0xb9c1808be905bd 0x3c607889ec8ec7 0x27fa3bfc251053d) (w 0x386a3c2c32f07c2 0x1ec056479582fa 0x2b618089f680f7 0x223a3d0cb9d118d)))) (q (q (q (w 0x1ecc4438889015a 0x33bc0e38a4a904f 0x104a415c03b09c2 0x21c3ad489386b6) (w 0x2676043877c91e7 0x19b24d4c0871241 0x13b45f1466d8332 0x160a4d9c5470ade)) (q (w 0x170456245838776 0x1cd24ebc3b91bda 0x2c1450547358196 0x243e1a1890e93d7) (w 0x35ea4f6c2450445 0x151c1b04a0b848a 0x4445964a0d8a72 0x18043028868949f))) (q (q (w 0x242e48588688c03 0x296e3b981990ec9 0x2f5c432866d1061 0x2cb613787429537) (w 0xb7a547c3bb151d 0x6cc5b64b2d965a 0x24864c689209677 0x13a62a881a909d1)) (q (w 0x15441a381b30991 0x2dbe2a88c5896db 0xc4c11382e717c9 0xfee1fd8a6a9733) (w 0x2e760cc8ce50fb1 0x2e864558199107d 0x34225d8c1ed1bc1 0x2fa6076895f92be))))) (q (q (q (q (w 0x30b25cccb99062d 0x326c6de4c0f8a72 0x3024087817898b3 0x9344df4c67855e) (w 0x2c024dfc1b1055e 0xf4c0854b018062 0x31fe110810a98e7 0x3c666e80f10f95)) (q (w 0x6ea4b1c9630819 0xd941104c998066 0x21c0b2436597e6 0x2ad655a8644996f) (w 0xeb265dc4791611 0x8f44994cc19c16 0x10cc3564933810e 0x23540b14cdb885e))) (q (q (w 0x337604b87de91ab 0x22ea672c0970759 0x39c30a4cef8772 0x348c02e861499e7) (w 0x3872686c47d0756 0x24240b24d1388f2 0x2400781149213 0xfc406189c0822b)) (q (w 0x29062a48a409383 0x2ec012805b0c29 0x34240b182130422 0x347604b88d311d2) (w 0x252a6a0c5b114ad 0x774534494b88ca 0x191c4a48d009b23 0xc4c0df89f89bbf)))) (q (q (q (w 0x9cc4074dfd862e 0x380e09f8e02901f 0x21ba703c06110d9 0x6c42644e0b8b22) (w 0x36061e58d809c23 0x17bc03e809718e5 0x96c093896498e7 0xb7c2c5884710d6)) (q (w 0x11c421f843b0f5e 0x37bc50f85e50c0a 0x26441598831051e 0x1f3c68382950c0a) (w 0x109c42f49658c0a 0x1e3423c86051bdf 0x18144b28bed057a 0x15943f049659322))) (q (q (w 0x385e24088b69c2b 0x32226eecddd0a6d 0x32da644c011001a 0x2fb24d0c0871342) (w 0x62c0c48e198c0a 0xa54514830e9c37 0x389e30288649c3b 0x38a615e82bb061d)) (q (w 0x20c2715c60510cd 0x96c42a4e2d8c0a 0x38c6302886a9c5f 0x38ce15b82b31c31) (w 0x377271ac70d0a6d 0x2d020ecc1e103b2 0xb426eec5a50bb2 0x1fca168c20503fa))))))) (q (q (q (q (q (q (w 0x96c1524e378192 0x268607789a09c73 0x171a71dc0e3023d 0x38fe52b8e3d8a76) (w 0x390629f853913fd 0x42a721c6050ed1 0x250c04b8e459a8e 0x15c2723c60112ca)) (q (w 0x341c2e34e49873a 0x13ac72482471c32 0x386c2368469066a 0x341e50f86011322) (w 0xcd427589b51c91 0x264470d846d08d2 0x341e6838a1f0c02 0x341c2a5839d1775))) (q (q (w 0x11b4234833509d6 0x287c4c886011c36 0x3f448f8da6873b 0x25940cc895f01ca) (w 0xcec4d0491f9286 0xf4455a8cb69343 0x369c20d841301ca 0x38b415c89451342)) (q (w 0x389c0858481123e 0x15ac0538e2b0a96 0x38c44a18965141a 0x163c1ad8a1f1316) (w 0xec41e58e430b8e 0x247e4c8860109d6 0x176448f85630be1 0xcd4275839d0b8e)))) (q (q (q (w 0x259423684691c36 0xe7650f89910c02 0x279a2b1ce331321 0x2dcc2278a570b4a) (w 0xeac4f183691c4e 0x38b441286491282 0x18044b283b10ac6 0xe7450f8e471322)) (q (w 0x377248fc4051286 0x13843f389270a7e 0xeba4a2ca571a82 0x1b444a0840d15aa) (w 0x209407e86470c92 0x191c2b18e2c8c8f 0x247c4a28e270676 0x391c4c88601080a))) (q (q (w 0x250c50f839d12ca 0xcdc1b483ae8c8f 0x394090841b08aa 0x23f44a0816502c6) (w 0x3862368c72d0e56 0x287c2f282951452 0x2c7c2408e2a8e57 0x25944058e191c4e)) (q (w 0x18064c88601143e 0x28d448fcadd0af9 0xf444f28c22928b 0x180470c8579057a) (w 0x38b44a2825b129e 0x391c4a186d10ac6 0x38c42d9858f12ca 0x191c6d3872b0b4a))))) (q (q (q (q (w 0xe764c88a1f073a 0x152453b8b1f090d 0x284a2b1c4ed1316 0x116c23e460193e2) (w 0x1b4628787a88c8f 0x12fa395c1eb1731 0x130225fca7d06b6 0x17bc27b89d30396)) (q (w 0x250e36a840c8397 0x162a4a2cba514c1 0x141a14cc2990522 0x42a4a7c17102ea) (w 0x1cae1ce89b10e56 0x25963e98d1702c5 0x7ac69f8b7f0ff1 0x24e409a8d289323))) (q (q (w 0x554054811e9343 0x352a4d8cb070153 0x4f405c49e5827a 0x17bc0e4822293e3) (w 0x287e0c380151a42 0xb9c07289310625 0x24e406d89b1023e 0x287c03e809b0132)) (q (w 0xe740238167002a 0x1f4c4f880b910be 0x16446db86ac9263 0x11f41328431085a) (w 0x183c30b845b0cea 0xa1c0ff81590606 0x1a54372831305ce 0x191446980b712e6)))) (q (q (q (w 0x59451a899f022e 0xaf40728031111a 0x21c43fb8881023e 0x6f40a282c3106a) (w 0x1f4c05c885f073a 0x349c6ec49b180fa 0x2d440e86d91112 0x1cc04c8069039a)) (q (w 0x2e442f88830306 0x26c406d80df1262 0x24c60b3804713e2 0x47605a83670239) (w 0x34240b180f30109 0x245c474821111a6 0x47436c88890466 0xaf40e681d1111a))) (q (q (w 0x5c04d8035103a 0x1fdc4d880df1262 0xb0c41a888310e2 0x217c0238167028a) (w 0x1f43e989f10172 0x13942a4856e810b 0x1dc1e480b4823b 0x1541438a8486cf)) (q (w 0x59415082a30042 0x2cbc37688fd0d0e 0x7fc0ac845b08fa 0x23a618b831305ce) (w 0xa8415180211b45 0x234c4ad816502c2 0x2cc1d888e90d2a 0x220408f81cd01ca)))))) (q (q (q (q (q (w 0xb0c41a88710fee 0x11c0de8167028a 0x27c405c885f073a 0xf2498c0850fa6) (w 0x1dc0c1833506b6 0x7340e480ab00e6 0x37c02381670236 0x24c4042888301b6)) (q (w 0xf40e680b2807b 0xf60238167010a 0x2cb413f89bb0171 0xf43e4888305be) (w 0x2164f2800b0172 0x21459889a10ff1 0x21605c803d0f92 0x3740aa80731341))) (q (q (w 0x1f240b389e50ff2 0x23a2055c0b9007a 0x1bb434f8317045a 0x89c6d2411b88fa) (w 0x217c08d83b10166 0x20d443887f71102 0x116c072881d0fa6 0x1fe415d888d0bfa)) (q (w 0x27940ac80ab0086 0xf43e48167010a 0x3743fc40858172 0x21601e80850237) (w 0x10c042811b023d 0x2160b3803d0156 0xc409a8673022d 0x21405c803d0f92)))) (q (q (q (w 0x1f240b380a88157 0x2ac04280b9007a 0xf601e89f10236 0x38ea042c40101c5) (w 0x12cc2e340a98656 0x38e01a83488157 0x298a08bcc5f0fa5 0x46e29185f511de)) (q (w 0x23da09ac3b90fe9 0x60e1198c69012e 0x63c1118ccf1a41 0xa8c03e8121049a) (w 0x256c0b281610542 0x11242c644b391a6 0x19ce1378d6705be 0x29b23e4ca1310bd))) (q (q (w 0x326410e47f581e2 0x1bec54848e98442 0x24c65ff88e891ef 0x9fa4d0cde708f9) (w 0xf1c23e49b181a6 0x27c63018d7493cb 0x3c44af4a1f903a 0x287e50f885e92bf)) (q (w 0x257e41a895f0fa5 0xa1c51ac0bd0c21 0x1a1c189829f0546 0x17b411d82370d3e) (w 0xa1c3084a639426 0x7ac2a78b988c23 0x2554143861894ef 0xc5c0ff823b0606))))) (q (q (q (q (w 0x51447786950626 0x172416187f71102 0x58c0468d3a8c33 0x48443887f70fa6) (w 0xa7c151824d05be 0x255448389490c3a 0x7fc17c823b0c1e 0x1a54189831705ce)) (q (w 0x18643d987f71102 0x2e441a839d10be 0x29da30cc39d11de 0xf40784a778f8e) (w 0x1a1c3d9876d0546 0x284c2f68a37047a 0x186444788ef0d2a 0x186641a839d10be))) (q (q (w 0x209a542c1630fa5 0x209e3d9888f08ca 0xe7434a89d110bd 0x2b562d98540956b) (w 0x2b762a984f91aaa 0x1aac28183bf19bd 0x10c417c81810c2e 0xc4c11d8237085a)) (q (w 0x1fdc440888d1ae6 0x2c7e42f839d10e2 0x185c4d084330a05 0xc4c11d823705f2) (w 0x2c7c56e8791186e 0xe7443887f71102 0x2ad4372869510be 0xc0c14387f495bb)))) (q (q (q (w 0x30dc189823b046e 0x220456e87b3007a 0x2e416188350fee 0x172434a885f073a) (w 0xf1c5e389e48feb 0xe743fa876d047a 0x2ad438c86e510be 0x1fd611e8cbc878f)) (q (w 0x8ec4d084331b75 0xf43c88c371bfa 0x223c41387f50eda 0x21c43fb8881078e) (w 0x217c1ce86190aa6 0x1c64372869509f2 0xf1e1ce88ef0e8a 0x153c0f58d650439))) (q (q (w 0x217c1e38887031e 0x2e450f8619073a 0x18660908a84878f 0x1fd61838a470bc5) (w 0x217a413c1eb13b1 0x71455d49a19ae6 0x1aac578829e93cb 0x1d3428083b30aea)) (q (w 0x17942f1845b0a42 0x27942e1842d0b1e 0x1fdc44082850862 0x1a1c39b84a310e2) (w 0xb9c548870b0bda 0x23bc34a831303fe 0x130c1ad80e2943f 0x13940d4811d0446))))))))) (q (q (q (q (q (q (q (q (w 0x287c3fc40e38a96 0x1a545cc81d501c6 0x152c445883511de 0xf1c4448827110e) (w 0x17f44d082270172 0x14846b1435b90be 0x2e6417381d50a02 0x2a4434a870b0626)) (q (w 0xd6c442848111de 0x17f44d0822710be 0x221c2a5888b1106 0x2e41e38889104e) (w 0x311c6a6856a86b7 0x152c0ea85010a42 0x217c05c854b1732 0x2a4438588ef0d2a))) (q (q (w 0xa4c1e38889073a 0x221424088ef0d2a 0xa4e42f839d110e 0x2dbc3fc85b314ad) (w 0x209c1ad888d0526 0xf1c44480b91116 0x152c5ab8ada8527 0xf1c4448293111a)) (q (w 0x25cc65f829e86b7 0xc5c34a869712b6 0x15bc0c7822710be 0x146429088350982) (w 0x22242a580b903d6 0xb9c39c44c3878e 0x2e4265856717ca 0x14841e388890a96)))) (q (q (q (w 0x152c25f84c28acf 0x14642b383c71112 0x22242a580b903d6 0x2fd2261c5f3078e) (w 0x89c4d045678a96 0x1ce626587408d2f 0x130c34b89a197ea 0x152c1ad85f3191e)) (q (w 0xa4c44783c71112 0x130e0f589a086b7 0x2e234bc54b1261 0xf1c444854b0986) (w 0x2fd2261c88f0be6 0x2e4261836514ee 0x17cc1e388890a96 0x35ca261c85f111e))) (q (q (w 0x217c2618931844e 0xeaa261c35b0526 0x147c1d8836916b6 0x884525856f00fa) (w 0x22242a588e906ca 0x5943e949a1878e 0x12b42bd8db3053a 0x132c47e86fb0e52)) (q (w 0x12042f68a9112aa 0x7ac4438bf51426 0xe7442f8d651342 0x152c05c888b106a) (w 0x221414983c71112 0x130e261888d06b6 0x14a430b83390d59 0x12b428081950a56))))) (q (q (q (q (w 0x132c37d870b0956 0x221c5fa84811522 0x2e44d081d503d6 0x20d443887f71102) (w 0x22141e388890a96 0x22341ce85970b32 0x217c6b2888f0b22 0xa4c1ad84c3073a)) (q (w 0x2ff44c842939116 0x7ac1e38889091a 0xa4e05c8293090e 0x136c380867d15c9) (w 0x35ac1b485c306ae 0x261439d893b111a 0x1a5434c869d0ac6 0xe7442f83b1062a))) (q (q (w 0x1a341738927044e 0x1fe43d481bd09ca 0x147424684a30fea 0x222424385390172) (w 0x924506435b878e 0x2392124cc2d0db2 0x15b42b482270996 0x1fe42d9888d0492)) (q (w 0x163c42f839d1106 0x14e42f185e707fe 0x2faa124c3c71112 0x12340c385390ac6) (w 0xb9c3db44c3890e 0xe74123876d0986 0xc1c124424790be 0x1a32124c0b90ff2)))) (q (q (q (w 0xa4c40e8249048e 0x12341e388891822 0x91e243835b03aa 0xd6e2f88015036d) (w 0x18e2261c12112c9 0x3cc4b280a500a6 0x342c469862b01f2 0x1f4c68b86950d36)) (q (w 0xf43b682310bfe 0xb0c43887f704e2 0xe74149881d0172 0x252c3d9885f106a) (w 0x323c42f888f0762 0x24c408e4053848e 0x217c24680530ff2 0xb8a138c3c71112))) (q (q (w 0xa4c40e80b90986 0x143c4da80a68987 0x1c942bd824d0986 0x1db4395869511a6) (w 0x121c608847f1116 0x2e41498b5510be 0x22242468271111a 0x1b4405344c3878e)) (q (w 0x121c24684c31aa2 0x2e41e3888916aa 0x295a053c271111a 0x9c444680a70b1e) (w 0x29e24683c71112 0x1ce2138c9c70d31 0x323c0298601073a 0xf1c4448c11111a)))))) (q (q (q (q (q (w 0x14e42f839d048e 0x29c029829714ad 0x14e1e38889091a 0x336c053c9f918c9) (w 0x11943d9803d0f22 0x21c43fb888108c2 0x16c44e885e4848f 0x1ecc61e85028987)) (q (w 0x6dc2188313007a 0x91c44784c3111a 0x1fdc440822d0452 0x220c36c881d10e2) (w 0x284c22d83c71112 0xec43a688ef0d2a 0x30da123c85f0526 0x1db442f84c38462))) (q (q (w 0x143e149881d048e 0x278449381cf0491 0x147614983c71112 0xa7a2b1cc8f0e81) (w 0x8b411489c304ba 0x83c256808f012a 0x1fe40cc866d050a 0x158c44684ed131e)) (q (w 0xf1c44488350996 0x17b434386711116 0xa4c40e8a910df6 0x217c2cbc60110be) (w 0x14741e3888903aa 0x14742cb46018a1e 0x217c1e388890a1e 0x1d442ba829e8b2f)))) (q (q (q (w 0x2d941d586ab0702 0x1b0c2f686870416 0xfb419c8a13120e 0xcd414284af095a) (w 0x263c27587f90332 0x132c2b1888d09da 0x20d443887f71102 0x222c1e388891106)) (q (w 0xa4c40e8a910df6 0x15ba257c85f111e 0x165c257862b98a6 0x143c2f6851d10be) (w 0xda428583c71112 0x180428c85210a3e 0xc1c59f405380a6 0x263c08e84e30ff2))) (q (q (w 0x15bc26588e1110a 0x222441a80b91aca 0x221c287888b078e 0x20740298a910df6) (w 0x2232257c85f0526 0x132c2b188e1131e 0x207444583c7106a 0x18ac1498a910df6)) (q (w 0x221c2f6885f095e 0x143c1e3888900a6 0x221c47b88e080a7 0x150c1c744af9116) (w 0x22242a385ef1372 0x217a1c7c053078e 0xe3c2b88227062e 0x152444284af0996))))) (q (q (q (q (w 0x23bc34a8835103a 0xa4c1e388890a8e 0x1fd46a8438f80a6 0x83c04481d50eda) (w 0x664113856112ce 0x1152285c549110a 0x116c3a6450f8c32 0xda41d2839f0a1e)) (q (w 0x142c2b8852109fe 0x12042f780b9071e 0x222c0cc8887035a 0x152444284af0996) (w 0x23f43388835103a 0x151c548870b0bda 0x14c14983c71112 0x84c118885e871f))) (q (q (w 0xe3c123876d0112 0x22140cc85ed0ce2 0x222441a80530a92 0xe74149881d078e) (w 0x2cb4221858a80a7 0x6da044c18704de 0x11c4042816b023e 0x30ac68a809b0056)) (q (w 0x34fc5f281e91272 0x179460f80890ff2 0x2a2015c54b1106 0x115a042c36302d6) (w 0x357c042408995f2 0x6dc044813d027e 0x13bc2b786d906ee 0x220c29f85d9066a)))) (q (q (q (w 0x2f940f581e90b56 0x358c2a585ad1a7e 0xac2d687f91a7e 0x152c05c80531106) (w 0x2cb2015c3c71112 0xa0c6a38a29087e 0x2224441802b0b4a 0xae05c8053078e)) (q (w 0x32aa042c4ed1315 0x2260b1816501f2 0x2343b68d3b0965 0x25d43e98089010e) (w 0x118c22f84310d5a 0x21c43fb888108fa 0xb5440040a991a6 0x13bc1b2848b066a))) (q (q (w 0x4762a5856f023a 0x20d408e83b10151 0x1ecc2a580531106 0x2e41838d3f0612) (w 0x1a5444683c71112 0xe74189869d1276 0x276c5a5885f05ce 0xf1c4448053010a)) (q (w 0x177c52e856c810b 0x1a7449d808508b6 0x152c42f839d0626 0x2e41838d3f05ce) (w 0xc4a042c3c71112 0x176c446856b04e2 0x34fc042858f0b4a 0xac17383070ff2))))))) (q (q (q (q (q (q (w 0xf1c44480b90a96 0xae42f839d00a6 0x15ba042c5a506b5 0xc5c3b682270db2) (w 0x21402940a98bfe 0x220c05440858056 0x35441dd876c8153 0x24ec23e83b10ade)) (q (w 0xcd427780a90d3a 0x17941cc845b1106 0x1794234881d0bc6 0x2a4514888c8153) (w 0xf1c444839d16aa 0xac3fc808510be 0x333c3b082dc810b 0x61c13783070492))) (q (q (w 0xac05c8053010a 0x7545e08214810b 0x48408b40a9903a 0x255c30e80a905c2) (w 0x93414f86830d0a 0x207405c8835166e 0x1f4c04b850e8153 0x2e1c3d34117889a)) (q (w 0x163450e811705ca 0x256c14f824d0b12 0xc24189869511a6 0x22140cc80a905ce) (w 0x17bc2a485471822 0x20d4015881d010a 0x2e402983c71112 0x223a015c85f073a)))) (q (q (q (w 0x21642f802b0bf2 0x99424286a90ced 0xa7c15184ad017a 0x36fc44740a98332) (w 0x2161738084822f 0x45e42f802b022d 0xf43b687c70bfd 0x223c2fb81170f66)) (q (w 0x29b208bc85f0056 0x47655187570c86 0x2d9208fc0c10265 0x4766318317023a) (w 0x154010859b0cf1 0x59415082a30b86 0x234c4ad873b02c2 0x3c408e86950d32))) (q (q (w 0x20d443887f71102 0x17dc02985730586 0x132c05c802b111e 0x45c3e9885f111a) (w 0x192c3e94117911a 0x19cc25a822300fa 0x1fe409084f51612 0x152c5f28b2d03d6)) (q (w 0x14c44181170216 0x2224015888f0bee 0x74404280b9078e 0x1a7c5ac8316822f) (w 0x2a413286ff0cea 0x664151829f017a 0x47614287f88153 0x12b418b871d0909))))) (q (q (q (q (w 0x1a0c4ad86fb0d2a 0x1fdc440811d0152 0x13e40cc85f70586 0x132c08b84ed131e) (w 0x14c2b9802b111e 0x2e441a83c71112 0x24fc2c440a990be 0x1a1c2e28053106a)) (q (w 0x664054848b0bda 0xac44785f7106a 0x45c4c7888909c2 0x122c5be40a9878e) (w 0x42c2a58c910ff2 0x45c27684e10152 0x2e402983c71112 0x89c3e44085810a))) (q (q (w 0xac44785f7010a 0x223c2fb8d64810b 0x257a054c85f0056 0x17dc2f6403d807a) (w 0x84a08bc02b111e 0xf43b682311a2e 0xf633888350332 0x217c01e8a370f65)) (q (w 0x45c34f802b111e 0x45e24484be807b 0x22142a4856f17ea 0xac04280a9007a) (w 0xf61e3888900a6 0x2142b381eb0d2d 0x2a41e388890056 0x45c05c803d103a)))) (q (q (q (w 0x20742a5856f0ace 0xac04280a9007a 0xae1e3888900a6 0x219201ec30517c1) (w 0x108c356405394e6 0xf8c13f4085883e 0x11943a640a987ca 0x16443a840b98bee)) (q (w 0xf041e28974822f 0x113c6228452823b 0x17bc2a881b882d7 0x91e18380128463) (w 0x9260d282950025 0x35f412481af1665 0x31944344249835e 0xa54600801284cb))) (q (q (w 0x23bc34a826484df 0x2cca132c39d05ce 0x99613280090282 0x1a5446989031501) (w 0x8741378227062e 0x26c3bb87dd073a 0x226c133824907a6 0x21a413282730dde)) (q (w 0xa2c1bf8ae884df 0x140428385c90af6 0x8d45db84810626 0x22ac394869f0e16) (w 0x25542f68a911426 0x121c64e8bab037a 0x9bc0ea81eb1166 0x20141e9809b0eee)))))) (q (q (q (q (q (w 0x99c12688bb1136 0xe7413282730dde 0x92450b88bd10d2 0x99c4e885b884cb) (w 0x37e4477869510d2 0x15441ce89550e52 0x92450b82650a9e 0x2eac4ca4265849a)) (q (w 0xadc009426f8aa2 0x996133826504e3 0xac4149c2b50025 0xc1e61085b8860b) (w 0x9261248265055d 0x222410d81e918cd 0x1f743ab842b00fa 0x92415482ab01ca))) (q (q (w 0x1e6c45e839d039a 0x92a132c3050026 0xd6e2c282250132 0x22221b1c1e917f9) (w 0xd8c5fe8c670856 0xaa415588bd04ca 0x926182879b0492 0x92612482b304e1)) (q (w 0x99608781110ddd 0x1f3a138c39d14c1 0x114a1b1c39d1426 0x1c9c13843658e3e) (w 0x63c63b438f8af6 0xf0612d8a688733 0x241a107c233041d 0x90c5bf43c58bea)))) (q (q (q (w 0xc7c27f8876878f 0xba4307444d8636 0x29b40af8d3b059e 0xe742f6861f1422) (w 0x12be46a831488bf 0x3102259c471195d 0x71c47f44ef82ce 0x13d60f5854f0442)) (q (w 0x2092285c1091ac1 0x1162287c0fd12c6 0x24ca28ec4550e36 0x35dc3a145438c06) (w 0x153c60c456184ce 0x159e2408b2a8ac7 0x1f6c3ee8ac70fc5 0x165e11989fa8b13))) (q (q (w 0x15822cdc6150109 0x15245da456183d2 0x17161ce89068b57 0x17bc5fb84110991) (w 0x34244c68cfc8823 0x176e04b87d88bb3 0x1f7c3ec89a7071d 0x17e61ce8da8871f)) (q (w 0x161a300c1eb1359 0x11e467346198876 0x190e1dc8df28c57 0x216c3e18bc50fc5) (w 0xef61de83ac8c97 0x19ce0e489bb061d 0x19e63ab8a431545 0x1962019c0331b85))))) (q (q (q (q (w 0x9d450c86731936 0x28ba32cc2950392 0x3c40780cd0a26 0xabc32c8a448a27) (w 0x12e4710465984ea 0xabc32c80d1091e 0x34613a800b0a26 0x219c432856710d5)) (q (w 0x11b457a44b9873a 0x4fc0a086ea88db 0x159e2a5856e8a27 0x19f619585b11861) (w 0x2e0a341c2450add 0x159a342c32b07ba 0x293c19a456789da 0x1a5e0d7810a8d1b))) (q (q (w 0x2e341f18dd70915 0x1a6e1848afc8d33 0x3832354c54b19f5 0x16942c346d188f2) (w 0x1c6e2a68bfa8dff 0x340a2adc4790ab5 0x154459d471d8c06 0x19f6199867c8e4b)) (q (w 0x182395c55116e9 0x3c70140618bfa 0x8c62a582308e73 0x30b2342c3330d09) (w 0xcac1fd474192ee 0x1d861ce8e0687f7 0x373a3b6c49513c9 0x17d46f646058c0a)))) (q (q (q (w 0x12e195804a8beb 0xc4a3d9c5471911 0xc744e046038c06 0x38e12180e28f6f) (w 0x13ca0a5c31d0295 0x59c0a444f3960a 0x7660b881d88293 0x34322fec5fd13ad)) (q (w 0xe7418a47c78bee 0x59446986950f93 0x7ac2a782208fef 0x1862df80609003) (w 0x330a342c4790d09 0x2c1470e480f873a 0x45e2f98116903b 0x20aa025c3cb0095))) (q (q (w 0xe746e845f38a92 0x52609d81489057 0x42a41ac39d1535 0x2c240854881812e) (w 0x22161138d449107 0x1b9a46ac99d0fc5 0x1cd42c546e78a46 0x23de0b6874291cb)) (q (w 0x240e39581cf16fd 0xf9e1f382790b19 0x24c6005800f0139 0x24ce3ee823d0eb9) (w 0x17bc61349398f9e 0x25c3ee493f8482 0x122c53a8c3a9297 0xc0442d495b8bde)))))))) (q (q (q (q (q (q (q (w 0x31524afc9970f5a 0x90c3a149638b5a 0x11545d9845892cb 0x2bc0b38a3e931f) (w 0x9344b440b18162 0x15cc23f848d0afe 0x20ec07e87d89323 0x2676238830c932f)) (q (w 0x21a24d0c0fd1a95 0xdd44f949a78772 0x26d603e83ae935b 0x159a4dcc3b910a9) (w 0x5f42c645678486 0x105c2298b890192 0x1b441f18a6f06ea 0xc6c5a349c188f2))) (q (q (w 0x27461d389c786fa 0xd6a4ebc0fd1491 0xd5c691435b83da 0x364100814c93cb) (w 0xc9c35686310c2e 0x10946548d4a81b3 0x80649988da829b 0x21b2193c31710cd)) (q (w 0xe7443488651626 0x27ce2918bc88c63 0x31fa508c5a51451 0x28762f7807d012e) (w 0x3f430e8a810ec9 0x316250fcaa3120e 0x31cc3ab4a3f9422 0xe7410087ce9487)))) (q (q (q (w 0x291614b8c4a8403 0x140a4dec2ed1379 0x292e23e8a478846 0x19b2527c57316ad) (w 0x34120edc1db011e 0xe0c27f4a5d81ee 0xa5462c4a7586f6 0x28461418a11160a)) (q (w 0x29de13b80c912d1 0x1d42239c4731249 0x2ee418645f78bee 0x2142186cb0d0506) (w 0x20f2492c8530902 0x23a400a4a85982a 0x37fc3244a9b8bde 0x2ad665b83bb010e))) (q (q (w 0xeba55dc70709bd 0x199c0f34adb8d86 0x2b9630e85c495bb 0x212578c9191671) (w 0x39432c4af591ea 0x2be641281651062 0x238257ec3b70e99 0x19ac28f4b0d899a)) (q (w 0x23ec2af45178a2e 0x222c516879c8cd7 0xc043dc4a2d8fbe 0x11940564b139162) (w 0x23de4b088f6815b 0x127415781d11939 0x2cae0058c6e963f 0x2cd2596c24d0cfd))))) (q (q (q (q (w 0x6cc6964b31844e 0x74427b4b339756 0x4245954b3b8982 0x46c4fc87ae967f) (w 0x25543948b190906 0x1cdc2e18ca509b2 0x25d437986c711de 0x10942188d231a32)) (q (w 0x1e943da845d08c2 0x1f042c885fb0f62 0x135c14380c69697 0x17ec2e18ca509b2) (w 0x14bc35585310b22 0x25543a381170e52 0x17ec3d887a50f6a 0x23bc39b85910bea))) (q (q (w 0x1f042fd842d0862 0x22c69244d79696 0x13660ee89111202 0x195c045866d0319) (w 0x8ac117860f0302 0x6360ee8d1109b2 0x8ae552871f0b15 0x8be64f8c9b0b55)) (q (w 0x11e419583df14d5 0x13664498a6a87bf 0x5aa055c0ab0825 0x3842298c3e308f2) (w 0x1afc5de45ab8aa2 0x195e34f8e228bf7 0x5940b080811a6d 0x5c40ba85008103)))) (q (q (q (w 0x224e23c8a928d7f 0xd12552c9f9154d 0x1d3a1a2c1eb0a9e 0x2d9418b474f873a) (w 0x227440486a31697 0x2d56435839d1052 0x3841bb807302b9 0x32e42ad8caf0652)) (q (w 0xbe43df813d08e2 0xb9c5b2867d050a 0x2d544618aa71426 0x1a541d98a930d56) (w 0x23bc3a6842f0866 0x227c44e887b1012 0x21ac3ce839d1052 0x33843a788bb1182))) (q (q (w 0x384213888a81c3 0x367444540e18f3a 0xe7441484790fbe 0x20243558b4a96ab) (w 0xe74414889d10f6 0x2d2e219842f10d6 0x2d2c1bd83830a09 0x2d8c54988b503ba)) (q (w 0x23bc3a6870b0d2a 0x2d5407088571522 0xe74414874f1176 0x1f7a070c86b0f3a) (w 0xcdc20d80e5177e 0x241c3618829075a 0x20a45aa8cdd073a 0x1e742a2847b1116)))))) (q (q (q (q (q (w 0xc5c43540e181c2 0xe0e1ce85ed0d3e 0x20a223dc22d1425 0x1de4435839d0142) (w 0x20a2070c0e10143 0x1d3e435839d1aea 0x284e15882b517b5 0x2f6a5a5c68902b1)) (q (w 0x2cc19a80350096 0x59c44f804306ce 0x2d40238bda8087 0x1b6402186eb00e6) (w 0x227c06d80df01ba 0x2d0c5a5404382ce 0x227c0b3804309de 0x3943a788bb01c2))) (q (q (w 0x17b446f8227177e 0x20a404b81630242 0xe74483861d10d6 0x35c17c80708087) (w 0x1ab42818b650c52 0xecc65586130c0e 0x33f41d5834f004e 0x49405d8229012e)) (q (w 0x17541fb80d8808f 0x12c2025c6a30602 0xd62038c21509fa 0x22b4038819305f2) (w 0x25ac5068d7b116a 0xecc1cf804b1186 0x115422d874d15fa 0x1efc092804706d2)))) (q (q (q (w 0x8b409080bb0086 0x237c0b182270452 0x25cc34a8097177e 0x187436186f912ae) (w 0x298447785ed0c82 0x202448389551522 0x20a444f889d10f6 0x544358119073a)) (q (w 0x1d3c45d809f01c2 0xda422d89868087 0x113a023c45908a6 0x234c1b486e50c8e) (w 0x11c0908163152a 0x1f7c02180a0808f 0x346a025c66f0087 0x179a038c89d1012))) (q (q (w 0x2e2459c40a193fa 0x35e2a589ec816b 0x36659382a905c9 0x7a406c80090a25) (w 0x2c7206cc043001e 0xb9417080cb0552 0xe740728aa30242 0x38639c86ea81bf)) (q (w 0x91445d42a981b2 0x10c3a68de3186a 0xd3e1ce88ef0dca 0x14844358a1b0629) (w 0x116c22a83690a0a 0x1a543858121069e 0x3944778a911546 0x37c0ea88b5073a))))) (q (q (q (q (w 0xaa461582270fbe 0x236c43543158086 0x230c1b485050b9e 0x48422d831508aa) (w 0x2a44551834f0e16 0x10c1548c2b044e 0x75445a839d01ca 0x2ba154c7df01be)) (q (w 0x11541bb83910716 0x1de45518121005a 0x116c072839d1b96 0x22ec3728c3501c2) (w 0x85c10c854b11de 0xe7402180df0552 0x23fa016c0d90fbe 0x2ce201bc0370062))) (q (q (w 0xdc3758b890192 0xb602180d9005a 0xde07281650fbd 0x36609b813b0dd5) (w 0x179a06fcc6b13b5 0xbbc58b40e1888a 0x2a043bc4219873a 0xe7458b42a98fbe)) (q (w 0x86610c886a862b 0xaa21a7ca0d181d 0x241c30e8043048a 0x152c1b087408553) (w 0x36422a43618086 0x152c63b8ce308e2 0x1de21b3c0430a72 0xcd406d80cd09de)))) (q (q (q (w 0x28b41fe89e71502 0x11e42f284570fbe 0xd9c44f847101b2 0x338c29f89070c3a) (w 0xda4021854b18ee 0x148429c88b50a0a 0xaa4161899b06c2 0x8644618b1705ce)) (q (w 0xe744358a910e16 0x3661ce8d64819b 0x320c2af42a990d6 0x3e4046845e86c3) (w 0x30dc55181630476 0xe7443582eb0fbe 0x22ec44e887b1012 0x8ec1314367819a))) (q (q (w 0x2274551838301ce 0x21ac1ce80cd1176 0xbac15c879d0fbe 0xa1c1b3884110d6) (w 0x29a2131c31515ca 0x98e1318367873a 0x1c6403883b906c1 0x255447782870e76)) (q (w 0x22ec4608c83162e 0x864066826306ce 0x88c0d8886b073a 0x58c532807d1082) (w 0x17bc32682a90086 0x1c655c8857073a 0x3f43ce8d991081 0x39423c888b01de))))))) (w 0x227c0ea80711546 0x71873a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,14794586003383372562438),(6,125356406538375),(8,125356406538379),(9,131953476305008),(10,14966702233),(14,2535548816574497813508442351271970),(21,14362787926),(22,1089993168164937842),(23,1099011914909302966),(25,1094477526070321287),(27,1288162544469295118),(29,75264524642109965081100456),(30,589328374445270574476238848157),(33,16241770610),(35,8191300195022901862414),(37,133056679362674),(40,309515235402071392051897032733),(41,108207346902780901425987648),(48,1035949972367917177),(51,563016481592803357),(56,8929228528408221442074),(61,515044717463179285298995609736),(64,963203791195364248658964037649),(66,1837523629387644994),(68,1012721392766761445256419581966),(69,122406174417886809864421391),(80,1139531665628430507),(83,123624471534807940591845410),(84,968389930576674995),(85,75264635322574959778914514),(86,14020088508102268690461),(88,515043206896254627164032450700),(90,71031291772857638706036870),(92,8389263389),(99,549957784193497929607120731413282958934050),(104,1094506113641406611),(107,1085463728604979342),(108,1450049),(111,626471413245801540925850624176),(112,1139540461721452699),(113,8892371099301103132841),(120,117659959230487),(129,118477903405421912725274630),(133,1425454),(138,117657945956491),(139,563016481593196636),(141,563013732679901244),(142,14315123807346273828881),(143,10404224894390000377866),(145,8671014676765061988487),(154,68727060914224),(156,96723363809133164656861231),(164,72846193135295276053045387),(165,2332724718724998253256490438705158),(166,133603146129529),(167,100059182391311),(169,1288077325338140697),(171,1135007166018052150),(181,8191345276106266869906),(182,139102986346675),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(192,14905419600110310195234),(193,508942495175229471),(194,99515601338502),(198,18180337976085584042765346105809986261731377621192816791379986),(201,2089335797133173826439968242941962),(207,10846928735012546469894),(208,10847144907794660253702),(209,10847144912192706764806),(213,8781690634856765464745),(214,4722884455657577693222),(219,16644751512),(220,74962256289212361784475776),(221,1035927981128999046),(229,614090803558139192279955792038),(233,70427603630808318149271692),(236,20605305834445075151186452002658992134),(237,4722830386070548766731),(241,10994520702001000833034),(242,10994736874783114616842),(243,10994736881380184383498),(247,139104060145757),(248,9335137998015013798062),(249,9150639005139001606187),(250,128655344099466),(253,4237315833064222388369022851401518292576829506),(256,131951059501086),(263,11142342363015744405542),(277,614091709883496945490031198354),(279,9187564043226448298152),(280,9150661521487938240640),(287,2271877479334687806636249575604240),(291,9335133469124001595504),(292,1080966727188471920),(304,11289668611578937106450),(306,8855405529915917942896),(311,8523413676186657964167),(312,416),(317,837769598330101906),(318,1089973376620331187),(319,1089971177462849682),(320,1089973376486105234),(321,1139547611231649980),(326,15385107008019447037972),(329,1080964527963709552),(332,133604757184693),(339,16644464807),(340,16241795186),(351,134705476690088),(360,1414190210337841178),(377,174245343079359018887799839951105105870879),(385,2515266397298923014271456770277404),(386,131953677508720),(387,9335169527061636006076),(390,76473745663672971687288988),(391,125356406562984),(392,1441220604597854256),(394,32989308600346),(403,1441280532209811504),(415,111229957095180736140247111),(418,9298240006267967332527),(423,9335137998015148032176),(428,532540),(429,72544330885498967204085899),(430,128108541304966),(433,393246),(434,9150688564528528466074),(435,32438948806682),(439,1486246156249423882),(450,1612345298024849446),(455,8929278100439849910302),(457,1139547611030405333),(458,10201538590),(459,53198639723788536736989320),(460,8781704123664945242151),(461,98967321968656),(462,129),(474,203417369329699),(478,1504264402646474766),(480,4722884429266077171738),(482,28723617905),(483,1085494515534741673),(489,8781677098768578953358),(491,8191322753710955905175),(492,1522263958689046546),(493,1522279351851835410),(495,133606099574997),(499,1094498968694907027),(501,73148646162828336496263306),(508,1693419988130340967),(509,1035949974918717653),(515,921139219441970303187357958226),(520,8523413698176286384262),(522,1053964373361049739),(528,70370824765457),(532,64986515114354246910296094),(540,297135835747199956538173702168),(544,9335174031210683580598),(550,199027308986435),(559,1115127105272572548936901141727481802067623942),(566,1139547061408899277),(569,1139544310683238557),(570,1139536064882999453),(573,70373106638889),(577,194620672491619),(578,194621209395299),(579,16242262243),(581,15705358563),(582,16242229475),(583,16040878255),(596,133605092679827),(599,38688024574640083834191886),(601,1139532765072941213),(604,8929278100439850025010),(607,8781695141208057888977),(609,4362461201),(619,9150287690829002579996),(620,1035949974516023505),(621,13282160193960348811304),(622,13282196222757367775272),(623,13282196226605859799080),(628,1121523314097250473),(632,136905573867689),(633,76171514204273412018962632),(634,1058448728514699406),(635,74962256325246109491724454),(641,15052993575241854238749),(644,626472924366164552817562976456),(645,824242854582894678),(646,9664061455),(647,3210102802481504575502),(651,39549299800468058595195744286344077326),(654,9298158924430633566362),(662,114852565094406983399596124),(664,8966108529950847107218),(665,277331515939561726010775109666),(666,307042076882487431396084695084),(667,13429788193594314162220),(669,1049465171914449106),(670,837770148085702714),(672,1139544862251368636),(673,4169256927621567135761),(674,133051108442199),(685,120960708993171),(688,72846193189352766977728651),(689,1058470170803527855),(690,139104932995102),(691,1121528812326477993),(705,576511331918888977),(706,1071953480082833547),(708,13577938677313427013662),(715,111225787599529898595065903),(717,247614304797855028636538716166),(719,13724918087124272185396),(720,931043344366755122988932988980),(721,13724936103172250435636),(725,1040455772025577647),(731,9335156008563756302517),(732,76473708765688922161774772),(733,1135041812513841332),(734,1135043461982617780),(738,428),(741,9187550532427432255689),(744,12685099164),(748,333304858486759446),(749,126450682683407),(756,76473708738656327737770163),(757,563012080190840879),(758,3539072),(761,623997044324487282064853745838),(762,563013732679901276),(763,68727262249052),(764,14965801007),(765,12359895052267089690641),(766,563016481458970716),(767,1441218405574500369),(768,1062978719843836079),(769,175929444278332),(770,508966135883333679),(771,14351864145614343323654),(772,62126769537071),(773,14499438098204019736582),(774,14647012050793696149510),(775,14315123789751604543522),(776,2312442301262406305528384630046738),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,1099011914909606109),(781,1139532765609566362),(782,3514655),(783,3547451),(784,9335174027361922941128),(786,14361542681),(787,31133049948863736691679246),(789,136354408595624),(790,138550948626497),(791,3547409),(792,111230326070596803785916464),(793,3186967),(794,3568293472953451970434335979400704360897011718),(795,2373289537630070031098943830769682),(796,163425615864559321056148537350),(797,3318043),(798,3350811),(799,85770296336414),(801,131955757875281),(805,10552672619533012271118),(806,2351232),(807,14499591230488700059682),(808,563012083009732650),(809,163425615864572832405390508047),(810,14499591248083033849922),(811,238052656554043),(812,1094477526070411414),(813,3186983),(816,3350823),(817,3186987),(818,1139541563380875469),(820,3350827),(821,576522881690370096),(822,4722830383870988599310),(823,15772401839),(824,3547439),(825,1026923530854654106),(826,3186995),(828,117572758621275570166816790),(829,3350835),(830,139104932765884),(831,13651153631026661179442),(832,1396172513025081391),(833,8892402627796626956433),(834,139102651064474),(835,3547447),(836,12684623937),(837,3416379),(838,68916963040793071808077959),(839,13208332681418425950255),(840,1058449279075868829),(841,80273610948675),(843,100616522227758),(844,73450877617732545156538518),(845,139100771729565),(847,3547457),(848,3219821),(849,175930249584693),(850,3219787),(851,14647165200672710262850),(852,1085468127255666827),(853,14942313105852063088706),(854,15052993570294320398402),(855,4103505916690493054526937070523963172245274690),(856,1012721393541574235948121825294),(857,3318091),(858,9298276039463033012434),(859,3318099),(861,3318109),(863,199018853261347),(864,1139547609687875765),(865,3514703),(867,3187027),(869,323987697730849815110430316208361703784590),(871,3383639),(872,133605428486346),(874,3514711),(876,1085492868750647441),(878,307039356319737415769300418588),(879,80273610948638),(881,1035908187906162790),(883,4612194984014522048541),(884,508966137695313967),(887,1080944184179867760),(888,8670811983992216232071),(891,1139539913509281979),(892,3449191),(893,3481959),(895,1139547611231699154),(900,3416427),(901,3481963),(903,1116972981198831736),(907,4722884429816101527578),(909,1094503917638443174),(910,1441214007528095791),(911,136355885326525),(912,1099011914909311159),(914,1040428282691068039),(915,3416435),(916,3449203),(917,1044962122311000233),(922,12483715223),(924,1053964371145973907),(925,3449209),(926,702630265642000443),(927,1548353),(929,125356406628520),(931,563016481593065532),(932,1441222253865295901),(934,8590688336),(936,576529479565672540),(937,1504264404861640778),(938,102816284008587),(939,70370824732686),(940,2454431560583041301546289728946210),(944,9150621010532305518656),(945,6899883993024883564574),(950,277330306866150144393750085666),(952,138555109343356),(959,1396179110094872614),(961,66497856761726133561598091),(962,1094503367211450581),(963,8412715207792929251482),(970,76171182144862932320731270),(976,8966158076695520379084),(979,8633918497494601515146),(980,8929070911221921120426),(985,72846451628415734097707150),(987,2028471242300489109506482273075206),(995,3925385792954811919889318551163282780003090438),(996,175926223011888),(1003,100617394790430),(1010,13651153627726985224245),(1011,1121528814205984976),(1013,819735405792378934),(1015,837749804301860922),(1017,80273610948672),(1018,1139540460647653546),(1019,2398346971950243561486),(1020,117659825143894),(1022,133605831188693),(1024,1058448728581857422),(1027,333304857412976654),(1029,16175128798),(1031,8929278100436763017254),(1033,138550546071676),(1035,122060220317767),(1038,136905573769387),(1039,8389533725),(1040,123616834470152191827386402),(1041,13208413748962376736809),(1042,1288077325875011598),(1043,9335137998015013806255),(1045,11677466646),(1046,1094503914618151051),(1050,1035927974148694058),(1061,117660227665978),(1088,11677196303),(1089,15503966254),(1090,1071952929722081295),(1097,16175161559),(1107,1135043461781430389),(1123,16309215430),(1124,8929224051753341321291),(1125,183626025746502),(1126,196819561537571),(1127,9150233644884560453681),(1128,3383655),(1129,3383583),(1130,138548129792015),(1131,136354878128230),(1132,226506979156015),(1133,70373106745392),(1134,136355549216880),(1135,238052857880624),(1136,108203104088588605979025455),(1137,3088705),(1138,1099011913835561111),(1139,14430027926),(1140,71939572589096243238879400),(1141,157788509274192),(1142,194066956673046),(1143,3383424),(1144,2891904),(1145,702640708787601423),(1146,1012721393541574235948121702410),(1147,139102986330280),(1148,1139547059998621724),(1149,3022976),(1150,3547423),(1151,1058448728514674830),(1152,11142297321521979711530),(1153,1040455770481967273),(1154,76472970648196653763477643),(1155,3506304),(1156,1771099123350428106766),(1157,1080949679992578107),(1158,108205613165563492789141574),(1159,999917328266371207),(1160,11142315338119512449038),(1161,136351924805690),(1162,136353804664890),(1163,226507516026928),(1164,1094477525801844870),(1165,102266796662930),(1166,14020088512500382261301),(1167,111833829637059624978235415),(1168,1508736113819459598),(1169,133605092835482),(1170,8634112156672665083962),(1171,1139543212648366288),(1172,1044962122311065775),(1173,68308736531263476317208622),(1174,1139547611231568050),(1175,9335137999664885547210),(1176,9866182799),(1177,1080943079768596510),(1178,851266649557827642),(1179,136905574195401),(1180,131951059410974),(1181,3514721),(1182,2892097),(1183,1004398935513636999),(1184,3481935),(1185,1932092074401251350),(1186,576524531696025650),(1187,2744623),(1188,3449143),(1189,131948911910927),(1190,86322065752122),(1191,199018785882147),(1192,1134987379708313724),(1193,2028448957264014187371642338213922),(1194,3440768),(1195,3481903),(1196,38688024574640084908032014),(1197,579424553153906724231464738985),(1198,1292563332980850710),(1199,1135009371148263485),(1200,16980418780),(1201,1139544311152943261),(1202,8892357563211104788655),(1203,4722830383871055749134),(1204,1040432131183337622),(1205,139103523545288),(1206,16643711006),(1207,1585399022444314678),(1208,136353804632118),(1209,3416445),(1210,14315123807345938333762),(1211,16980418748),(1212,16309330098),(1213,122060220317843),(1214,824241204979908742),(1215,8781708627814328426662),(1216,1139547611231699122),(1217,129208119345182),(1218,3383631),(1220,9298280537558256320614),(1221,139104933011688),(1222,2744607),(1223,8929224048454000656530),(1224,111834013960417611940257874),(1225,1044962120432017583),(1226,1040432130981970062),(1227,1035927976699158551),(1228,4362559517),(1230,1139532214444703924),(1231,4722659243235783917582),(1232,963872578529910807),(1233,465561775549407417096910745158920901509151),(1234,1053905541636317214),(1235,16106790976),(1236,1288059732078305297),(1237,8781492448984833335435),(1238,1094503916496986251),(1239,1035930179346415643),(1240,1089987120515678387),(1241,75264524660114467851730974),(1242,183628039012422),(1243,1026938926702100680),(1244,131953878245434),(1245,12550840474),(1246,1292603466162069533),(1247,4685689757393953524971057843757082),(1248,133606435160279),(1249,29922832695026112912244742),(1250,2170465435547780508135207559380998),(1251,6774587281134563385326454086107206),(1252,1135043453391888414),(1253,11142315338119445266446),(1254,1612380482732572742),(1255,100616589484096),(1256,826975986466621506997858140230),(1257,8523413698179507732623),(1258,1071985919098314891),(1259,10551929455768729018397),(1260,1139543212648317098),(1262,999917328333758611),(1263,247605539200129040543652315146),(1264,1139543212648169648),(1265,1504258906229702670),(1266,15053106171831487537218),(1268,8781438401940410212494),(1269,1121530463741853896),(1270,8892402596457726746766),(1271,4722848401019082522671),(1272,7583834159),(1273,13577366650333239771216),(1274,3187019),(1275,14020088508102268911676),(1276,123617277192009961460531234),(1277,13577366650333239574576),(1278,15906463915),(1279,1053964373361049804),(1280,1085497268139065425),(1281,138551150141596),(1282,1053968764360220736),(1283,136351925371000),(1284,576524531696156754),(1285,1085494517279613073),(1286,1139543212648112304),(1287,1139514620849135674),(1288,139104933011676),(1289,133053189136498),(1290,1135044011537268948),(1291,1094477526070509718),(1292,1094477526070542490),(1294,1004399485335625743),(1295,6715263431551201042458),(1296,133605562704022),(1297,1139539913240846490),(1298,12507189738243388162054),(1299,1094498969164882074),(1300,16712106153),(1301,122059885224090),(1303,1094498968359362743),(1304,124807925784691),(1305,1099011915513651410),(1306,2312442300355490579888528234397719),(1307,175930249584669),(1308,1121529913046376658),(1309,7505387856700126030729720984199195),(1310,13356005721448725102666),(1311,1139547611231715508),(1312,1121528813870252208),(1313,68916999776629938400256022),(1314,16980345013),(1315,15052993575242860871709),(1316,1288061931101593622),(1317,1010265462251813282351566831645),(1318,70371898548250),(1319,1135044011469906035),(1320,1657386792527913033),(1321,129207784300683),(1322,194069171617862),(1323,136905574195431),(1324,18777373889420711876228171802628988962),(1325,8486322008206566809616),(1326,11437373171306787553299),(1327,1085494518957400233),(1328,3408000),(1329,2596430713752214926661806568292386),(1330,1288077325875011610),(1331,576493741612089370),(1333,1035949974516023496),(1334,70372435574806),(1335,122060220809351),(1336,9298239962829606625341),(1337,13208413754460270772294),(1338,1630361895557537869),(1339,8966158051953823932563),(1340,1071983720075288745),(1341,1121529913046130869),(1342,8781695141208057888968),(1343,1139547611231781084),(1344,157232243359761),(1345,9335174031210750705864),(1346,8634112154473641828406),(1347,13318999609771288756258),(1348,7302553858654636807934968194465862),(1349,115459056443467),(1350,9150427318911669158008),(1351,576511334804611089),(1352,3473536),(1353,16175161566),(1355,8929224051753341321418),(1356,999914579554689163),(1357,69521462695449952620183705),(1358,1396163716932059167),(1359,122060555313179),(1360,8523395679382683443335),(1361,70370824765462),(1362,123617387985083636124024866),(1363,8590467132),(1364,138542827659294),(1365,123615100178952993743429638),(1366,122060220710935),(1367,8781442908838840983698),(1368,1666466560019808338),(1369,1094496770006950035),(1370,463918592455524369),(1371,277331515939597768003812868140),(1372,133055873171542),(1373,15053083657681976754216),(1374,1630361895557636173),(1375,133605830877331),(1376,71031291808897980798419078),(1377,123615100291544634567647238),(1378,563012083009781840),(1379,1657393389933256808),(1380,9335151511563212128460),(1381,1094477525197996179),(1382,122060556288027),(1383,122060555247643),(1384,1338782651207984607975840436797446),(1385,15772475614),(1386,9335174029561348718773),(1387,1288114711418036255),(1388,1058466872805515403),(1389,235850210787342),(1390,14905446625006609326090),(1391,13208990287230585585702),(1392,9335169527061367455956),(1393,14462706768234112671750),(1394,287),(1395,1139543212648005789),(1396,307042983687456028022492430370),(1397,13355924648406880313355),(1398,16175128791),(1399,1071983720075436198),(1400,73450914353572713774268550),(1401,13429734148749316948029),(1402,5801016760949175596277551278964746),(1403,1085494518957662409),(1404,708175151614554991707700846606),(1405,1040453574143172743),(1407,14362820729),(1408,8781474434036232544391),(1409,623996742166823858302160109778),(1410,2040037),(1411,6936818041062713122950),(1412,15503966383),(1413,999917328065290393),(1414,886401642377635721902182293551),(1415,183624683593798),(1416,134706416558269),(1417,9298194926832661831741),(1418,1012735900393173226457181380626),(1420,111838108835827811588161620),(1421,132506923581645),(1422,1089975025887764626),(1423,1049441529796804758),(1424,12323911287394498347078),(1425,238047958712342),(1426,70126220951346121952247982),(1427,8929066404872709161106),(1428,1949911),(1429,8929061901823173116039),(1430,13651396827605965365330),(1431,4722780858017908998166),(1432,97315168198715),(1433,74962256325246109491781767),(1434,68723839295536),(1435,1053945679448522926),(1436,1058448728716075162),(1437,9150666055327894225062),(1438,122060555894859),(1439,8929061901823173140615),(1440,73148646162831639058219212),(1441,125359158263965),(1442,76171182144862937690120394),(1443,6774587281134231325916529580097602),(1444,1094503917571096746),(1446,8929061901822569136274),(1447,114852675792881974466011165),(1448,1040453574143320214),(1449,12618090908207934595091),(1452,117269494144196338226946082),(1453,2744448),(1454,1288059732078313497),(1455,130307027779789),(1456,13429788193594314203180),(1457,1441222253865295925),(1458,122105197422654854925770786),(1459,102816485294234),(1460,100067639099446),(1461,9150404784419448447030),(1462,1040455773166362759),(1463,1121523315976298665),(1464,71939720181062681064751242),(1465,122060556288147),(1467,1094478076094660755),(1468,3506241),(1469,73450582312183234219262006),(1470,1121529913046163637),(1471,1040428282691272873),(1472,103366643761299),(1473,9335079444071958773914),(1474,13651113095330338922551),(1476,98416425255046),(1477,73451025250240728497700998),(1478,133605831139506),(1479,133605831139509),(1480,8966135551548611543186),(1481,8929066404873044705419),(1482,8781438389294415822982),(1483,11806492703664504176669),(1485,891425031574052344718489354278),(1486,8486186851289478258711),(1487,599232499111764944048062873734),(1488,8855473083357954695207),(1489,11031603344631304355874),(1491,576487143736950822),(1492,1396179110363324454),(1494,8929174493463661822102),(1495,1878064273109434418),(1496,71032767692543465094471831),(1502,13577380161131920097297),(1503,70371898548246),(1505,1080966175620202523),(1506,1288061931101593614),(1509,134156727894231),(1510,183626025746446),(1511,100954161410866409458188302),(1512,1441237651054665758),(1513,202317723697256),(1514,562985691509047338),(1515,4295352335),(1516,163425616307353245215308726278),(1517,133052987932786),(1518,102266662355002),(1519,6715407572583371096198),(1520,8781677098768646135976),(1521,12080971806),(1523,8781492448984833540251),(1524,247723820579020825),(1525,9335169527061367193780),(1526,12080971840),(1527,6899893027719043416128),(1528,824256600088977543),(1529,1085464278964977830),(1530,9298244511517399384240),(1531,8781690634858845749382),(1532,126458199072832),(1534,12550840490),(1536,130853629149353),(1537,96218677321870),(1538,4722641234886199042070),(1539,1053964372689502346),(1540,968374537145409671),(1541,1058473471284658342),(1542,108202882727659721464569926),(1544,16175194339),(1545,1139547611231781052),(1547,1139513522210095274),(1549,1071983720276967638),(1550,1071985916481233065),(1554,8523413698176957669511),(1556,788223404620783751),(1557,1071953480082710663),(1559,1058467972987986059),(1561,14362288158),(1562,23623245916),(1563,532528),(1564,128655344099471),(1567,1085466478122246174),(1569,139100771664029),(1570,914332989407846546),(1571,1139547610761617589),(1572,491550),(1574,1139544862318485692),(1575,139104932823221),(1576,11585037196439035723823),(1579,13355929156955920621615),(1581,14430126230),(1582,131953609809974),(1584,136904432746649),(1585,1441220608355999797),(1586,21475369020),(1587,64986515114354248252702858),(1588,175929444278319),(1590,9298276039463032750258),(1592,13208386729564038815782),(1594,85771571306524),(1595,8781704123664945242278),(1596,1094475326778835008),(1597,132507124932784),(1598,1135033558256771143),(1600,9298276032309361516649),(1601,9150675058121249792105),(1602,9150639029324163661929),(1603,9335151500564874297500),(1604,8781677098768578969742),(1605,16643711040),(1606,136351522816120),(1609,292766413452713998),(1610,8781442908838572515472),(1611,72846562340433964538658987),(1613,15235186856),(1614,1026923531660058792),(1615,125356406538407),(1616,9298249016208954138736),(1617,247606446115881703097323814922),(1619,1058449279075877039),(1620,16309215367),(1621,123615100178952994481725446),(1622,1012654900665982928595003260938),(1623,999920077112828061),(1624,999914578480644217),(1625,1058467972317143179),(1626,1085463728873414798),(1627,157232243326993),(1628,76473450448206100000374941),(1629,15503909039),(1632,12323424958558125613070),(1634,968374535332282392),(1635,122059884806219),(1636,1396179110363324438),(1637,124807120543914),(1638,16711966903),(1640,122608969900166),(1641,133605092581515),(1642,98967322034200),(1643,8892357563211104788625),(1644,11437499287489785290783),(1645,1837523628649365529),(1647,8120926288),(1649,71939720181063231424749703),(1650,1504246260704862239),(1652,126455918166118),(1653,11437499296285878313007),(1654,9150620988537844391975),(1655,133057014022225),(1656,16309215382),(1657,1012654900665982928595003195398),(1658,133605092892873),(1659,133606300901530),(1660,508957338582114326),(1662,1504242962169978911),(1663,12322888959833321889823),(1664,1396163716931960863),(1668,157233317142550),(1671,1121513967241822294),(1673,14429905043),(1676,14942425704639981224002),(1678,124836680609126723541549087),(1679,747805852612901954708832616486),(1681,15053106169082238533698),(1685,10847144907794660253719),(1686,614090803816416128956676489358),(1687,2069053383298060412922936460328966),(1688,8781690634858845749391),(1689,1914089222441812010),(1690,1396207699544694815),(1691,117570471193471488694116358),(1692,8389140539),(1693,117570471175457090184601610),(1694,921139219441970303187357696050),(1697,8590688273),(1699,16175055023),(1700,792729753094307879),(1701,14362820694),(1703,4362567728),(1705,10884029392041627942946),(1707,97315369525308),(1708,1071953480082866191),(1709,11584825526706189361181),(1710,8276050094276458866467115763253258),(1715,133605830926517),(1716,8855491099955487432747),(1718,136353804640425),(1719,74962367019223544285446278),(1720,73148904205551995882192912),(1721,8120705072),(1724,13429788193594314154028),(1726,1080966725309087856),(1727,102258474082319),(1728,76473745654671270527770769),(1729,33067857343278268256500813882572209388418291269666),(1730,103912439291952),(1731,576519582752784426),(1732,4722884455657577725994),(1733,9335147007963584495797),(1734,1010267275345448851108805279782),(1735,487304290122605574901487157182466651111458),(1736,4722848400468722704410),(1737,1288077325875011601),(1738,1288112510515535901),(1739,1080990361923018823),(1740,1026923531659845782),(1741,8412557571358597644445),(1743,136351925338170),(1744,71937580309205584502317078),(1749,9187527987488172671030),(1750,4722848401019082498074),(1751,188022327369750),(1752,138552827641980),(1753,130845172359183),(1754,12987624852550709149788),(1756,126454038577239),(1758,76473745663674071601545384),(1759,8389140509),(1760,819740902477537334),(1762,13208332681419566800943),(1763,11142045110595588571147),(1764,247725470450442262),(1765,70370824732689),(1766,999914579554394259),(1769,16107307089),(1770,1504250109666451470),(1772,62128581517359),(1773,136901278507038),(1775,1292580925502439455),(1776,1022435325195247754),(1777,133050571571281),(1778,9298212957725321977899),(1780,1103514962096447634),(1781,16106790942),(1783,14361821209),(1784,114852565094406983399596061),(1785,131955757875312),(1786,183623408033806),(1787,1504258906229186574),(1789,126449676247070),(1792,188030850195478),(1794,74962256293718160435437736),(1796,138552827412601),(1797,1134973634403524672),(1799,136355549724784),(1801,6936818041062511763590),(1802,139104395132958),(1803,9150638968851158327395),(1807,1504264404861640718),(1809,175930249584699),(1810,1441290435331309680),(1812,136904499880089),(1815,8855274888140710928435),(1818,14315231909132372639788),(1819,698140964632444992),(1820,11437499272096353927190),(1822,9187577553475172229330),(1823,9187577559522486182098),(1824,9335137999114257268946),(1826,16175054894),(1828,76473745654669071034745008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2560127 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c5fe8c0117b5 0x2c3c04240cd8bde 0x250407a840b162a 0xee461a8a911546) (w 0xe7444e887b1012 0x2a0403e8d708433 0x98e326804302c6 0x22ea1b0c39d11e1)) (q (w 0xd841ce82630432 0x1c603884791116 0x210210cc0fd1571 0x230a10cc2191426) (w 0x56442b84711a72 0x48414a80dd1376 0x2f6c0e48da084c7 0x59c435821904c6))) (q (q (w 0x1c41ce85ef0086 0x3f452142198ef2 0x3344dd88410ce6 0x4841ce889f1426) (w 0x11e4445812710ae 0x1c610c87bf00e2 0x222c0438dd5196d 0x250430e84791bc6)) (q (w 0x27c1ce8a91120e 0x222a038c2a900e2 0x1c603884790a8a 0x325a066c3b91ba9) (w 0x17bc07183c709ca 0xa3c4b442198486 0x1c603887de84c7 0x2942154ccf319b5)))) (q (q (q (w 0xaa421c8357181a 0x4843ef809302c2 0x2c3c1b4836d08aa 0x202419b88cb075a) (w 0x255437c889d10f6 0x2a444a088ef0e32 0xfd422d89070c3a 0x16fc038839d0e9a)) (q (w 0x12945e94383915a 0xe462928b0f157a 0x25d41e3c6790fbd 0x227443d880906a2) (w 0xb442b80e507ea 0x2a8c3ef44ef80e2 0x232c1b484550242 0xe0c20d80e509de))) (q (q (w 0x22b41c8845b1116 0x22d402185f10aa2 0x250438580710e9a 0xe7447787191522) (w 0x101446487528707 0x154445683930706 0x2a444a080430be2 0xe74038874d08b6)) (q (w 0xdc20d43838aa6 0x13ec2558337074a 0xf1c42b403780e2 0xcdc20d80e5005a) (w 0x2f4c4ba80371196 0x20244568c830722 0x255437c889d10f6 0x1c2c4a088ef0e32))))) (q (q (q (q (w 0xfd4483861d1522 0x109444584310e9a 0x2c24038839d1182 0x1c41c188b50086) (w 0x348c552886a805b 0x71443d874d06ae 0x23bc38c89fb158a 0xe7445a802d1186)) (q (w 0x1c40258809113a 0x152c03885f0805b 0xb601688bb0086 0x1c40218d4719dd) (w 0xa2c4a9402d805a 0x170c0ff8355085a 0x1a544aa873b0626 0x6c4030403791de))) (q (q (w 0x30145534043835e 0x3272025c39d1546 0x154410e8863039a 0x1fca038c1eb0362) (w 0x332c0648b0113aa 0x7ac03889691672 0x19471b40718aa2 0x1f43ab87ce8627)) (q (w 0x25a4072839d132a 0x2fdc6668c8a8707 0x6c4633885f0aa2 0x21b21c1c38303da) (w 0x217c66683918856 0x42460484c90f1a 0x6c44b483830072 0x9a45f643838aa2)))) (q (q (q (w 0xf1e40c81cd0706 0x15ec39688fd196d 0x21b4437847f0b22 0xacc6268bf70ed2) (w 0x3941ad87cf048a 0xa045a6817b0522 0x6c40e683c71bd2 0xb41c1824d0aa2)) (q (w 0x1c46f7878d167e 0xad418742819032 0x1e34140821d051e 0x15440d888631bde) (w 0x31e2140c8190706 0x6c438d835b83a2 0x2eb462d43c78706 0xe0c1e382810e6a))) (q (q (w 0x1c640c81b100e2 0x10441eb42819872 0x16ac2a881b117ee 0x2440c8071090e) (w 0x3c035806f169a 0x15440d8828116e2 0x30aa140c81900e2 0x327458f8b070356)) (q (w 0x218c14082d505b6 0x121c49485510362 0x384a0d5c81900e2 0x7a45f78185052a) (w 0x23f465b87ce8503 0x9143b483838bda 0xe7459d81f50b0a 0x154453c828101ca)))))) (q (q (q (q (q (w 0x16ac0d589690072 0x20640d88071090e 0x218c159830e8073 0x1544038848714f2) (w 0xe0a01cc0391032 0x9143b480e5073a 0x1c4243890309ee 0x15440d88039043a)) (q (w 0x43c5fb41ab9032 0xef2087c5510362 0x1fcc04c87690bf6 0x6ac2df892b021e) (w 0x132c251839d0536 0x9bc2d583371252 0x265403e8071090e 0x6c401c821d044e))) (q (q (w 0x2fb2087c8190aa2 0x240c0878969051e 0x1c440c84870072 0xac467b81148073) (w 0xc4c431809d0022 0xd6c4b440318062 0x206401c81d10062 0x25a449181148063)) (q (w 0x194008826b0562 0xd404e86a900d2 0xe443180311326 0x23ec5de40319032) (w 0x1da4434839d0996 0x4565ad83bc821f 0x89c0878993066e 0xc44348819073a)))) (q (q (q (w 0xcc0fa40318ed2 0xc410e85850fe6 0xe449880710aa2 0x452018c8190362) (w 0x73c4c98337073a 0x88c3b488690496 0x20642a881b10062 0xacc21a886c8067)) (q (w 0x90c5f682b10f1a 0x6c401882230066 0x1f3a018c8190aa2 0x7344e74033810e) (w 0xc40198768821f 0x26466989948063 0x6c459d89691bc2 0x2fb401c826b0566))) (q (q (w 0x206412285510482 0x10ac42f40338062 0xacc3c6886d0066 0x20641208bed021e) (w 0x26ec16040338062 0x1c453b8ccd03ea 0x319c5fb8969020a 0x161401c87f304ee)) (q (w 0x1c942a881b1043a 0x1c640c80310066 0x1e3403882b70721 0x25a4633810510be) (w 0x161439287f304ee 0xe40188033043a 0xc640c81b10aa2 0x28ea019c54d1715))))) (q (q (q (q (w 0x11c41e8845506d2 0xf542bf40718c36 0x1c4430386a704ae 0x155429b8ae90e1a) (w 0x1640118203038a 0x31c410a8ba706a6 0x2a4437d85ed0ce2 0x361c1bf8a610e4e)) (q (w 0xbdc3a3410f8902 0x46e2c8811a822b 0x6ae0438cc1196d 0xb20e8c0c10afd) (w 0x824166424b8882 0xbca12bc25b1752 0x9640c6426f83ba 0x19c4385825b049e))) (q (q (w 0x6362f68a9104de 0x2512127cb8d0059 0x96612d83c1153e 0x1dea140c0870ec9) (w 0xc6c67e42c1810e 0x1c045cd42cd8632 0xafe25082be85e7 0xb2189cc5b0055)) (q (w 0x11fc2bb835b8b1a 0x954167438387a2 0x24b401642f185e2 0x3f4491888c8723) (w 0x21b445e8543077b 0x26403489650ef6 0xb9c1728225043a 0x228c5b387e105c2)))) (q (q (q (w 0x32da1e3ca191086 0xb9412683bd12ba 0x1a40c788430fc2 0x71c4d5877b0442) (w 0xf1c50c80090376 0x2f2c05483648443 0x300a054c48f0bde 0x32342a1877b0132)) (q (w 0x2a444680fd10da 0x28644218b6705ca 0x152c45e82e105ce 0x22f2054c7e10442) (w 0x86c5f9809b119e 0x69c6464221844e 0xb9c1ce88db0442 0x24644368b6705c2))) (q (q (w 0x3612054c2e50152 0xe7443681af0442 0xb8400580a9163a 0x69c5c0870e834f) (w 0x223454e87e08443 0x34c1268c0708f2 0x69c38782731086 0xd961ce85ed0d0e)) (q (w 0x116c2ef85d71189 0xebc19d888d0ab6 0x148464684f500fa 0xd942b1860106d2) (w 0x241c47786c30e8a 0x9b4054848d115e 0x88417381a70e1e 0x355c2c24221873a))))))) (q (q (q (q (q (q (w 0x228c48281a50462 0xe7443682e105ce 0x27dc5458a3c834b 0x8c42b088bc8463) (w 0x15fc1e881a5118a 0x2a4439487450e16 0x22dc240895511de 0xb845c982e714a6)) (q (w 0x228c12681a70442 0x2a4246802d115e 0x3232054c2e5073a 0x30020d2c1eb16ce) (w 0x6960f581a50a9e 0x1f840d281210841 0x1c3c04d839d0ef6 0x33e0d28065019e))) (q (q (w 0x2abc11384af10d9 0x153c03e87e11262 0xb7417381a50242 0x33e1ce81eb019e) (w 0x194067809b1519 0x36643cf40cf834a 0x39407e80ef1086 0x22343ab88a3034f)) (q (w 0xe7403e87e108f2 0x34c34482de8443 0x4fc4368221180e 0x33e1ce80cf001e) (w 0x88604d80990e1d 0x18746fa8acf1501 0x2a44483845b1282 0x11e41ce83bb0e9a)))) (q (q (q (w 0x8843bd87e100fa 0x69c6e54231819e 0x8843bd87e11146 0xe74118888d019e) (w 0x69e565802c819f 0x21bc433811b10d1 0x1f3c49983628443 0x3d455581628463)) (q (w 0xecc30e808501f6 0xe743a689071546 0x218442e87f10f9e 0x2be40498caa86c7) (w 0x241c1d9861d010a 0x48409388470e9a 0x21743f887cf06c6 0x291a1b1c39d10c2))) (q (q (w 0x166a1b2c0931956 0x24c1b28aa301ea 0x21743f887cf011a 0xe74231885f10c2) (w 0x211c32c883086cb 0x2f1441280e50242 0x18741b2875702c6 0xe7442f87cf120e)) (q (w 0x11e442f87af06c6 0xd961ce8a4c86c7 0xef62f782411911 0x22ca1e3c39d0cd5) (w 0xdfc3a843d5990a 0x185435e8b21161e 0xe9c1d680590126 0xf5e1ce89070d86))))) (q (q (q (q (w 0x28ca029c05310d1 0x32da208cb030b5e 0x10861ce83bb11d6 0xb21cac3950fc1) (w 0x9ac01643e387c6 0x10ae2d4802c84d7 0xb2220c5ad0059 0x162c01644af8b0e)) (q (w 0x1226244802c89df 0x121a27dc9190059 0x160401644878ae6 0xc5e1ce83168a27) (w 0xb213fc57304fd 0xe742e145438b4a 0xf861f0802c8a8b 0x15721f4c3e90059))) (q (q (w 0xe742ac4555873a 0x15761ce85d28ab3 0x175223ec39d08f9 0x9d40164561873a) (w 0x9f62b9827c84eb 0xb22bbc5a70059 0x9dc016427984f2 0x157e1ce855e84ef)) (q (w 0x267a2c0c39d0ead 0x248c0164587873a 0x12362b9848c8b17 0xb22c6c5731429) (w 0x289c01645a5945e 0x16a635a802c8b4f 0xb22d6c39d14d9 0x285c01645af94fe)))) (q (q (q (w 0x173e2b98ae08b87 0x17b22e9c39d11dd 0xe744aa45d5873a 0x177e1ce8a908baf) (w 0x2a8a2f6c7fd0059 0x231c01645fb873a 0x19062b98b408c53 0x2d8a323c573152d)) (q (w 0x2acc016464d873a 0x19ce5c8802c8cd7 0xb233cc573173d 0x15cc5a64689971e) (w 0x13ce2b984f28d4f 0x2e4a35acb7d0059 0xe745cb46eb8ae6 0x1c6e5bd802c8e23))) (q (q (w 0x6b2396c5731621 0x2ddc01641ad873a 0x1cee1ce8a088e6b 0xb23a0c9810059) (w 0x32a4016474f98da 0x1d5e5e5802c8ea3 0x2cba3a6c39d0e99 0x15cc4534769873a)) (q (w 0x1e762b98ca08ef3 0xb2390c7210059 0x15cc5f547bf9826 0x16e62b985b88fbf) (w 0xb23feccd30059 0xe7453348099506 0x20a667a802c9033 0x27ba420ccf10059)))))) (q (q (q (q (q (w 0xa0c0164857873a 0x218e53d802c8507 0xb22d0c39d0b41 0xe746c4486b9692) (w 0x222e1ce896690f7 0x2efa0fdc39d03f5 0xe746da489d873a 0x228e1ce8958913f)) (q (w 0xb23d4c5730f51 0xe7438b48a79ace 0x22b66c5802c8e2f 0x2d3a45aca330059) (w 0x15cc40748bb873a 0x6e61ce81b8901f 0x11b2460cabf0059 0x15cc5d6446d8ae6))) (q (q (w 0x231e6b7802c9187 0x26fa254c4a90059 0xe742c148c9873a 0x19b61ce866c8b07) (w 0xb23c2c7850059 0x1e8401646d18da2 0x233e1ce8a8e8f43 0xb246dc39d11bd)) (q (w 0x15cc1f548df9432 0x1bfe37f802c87d7 0x16ea475c98b0059 0xe743a445bb8ae6) (w 0xf061ce83c08e93 0x361a477c39d14c5 0xa6401648f1873a 0x186630c802c8533)))) (q (q (q (w 0xb225cc5730971 0x15cc59346598cb2 0x1a6634c802c91f7 0xb21c7c573071d) (w 0xe744a240d181a2 0x4e61ce81389207 0xb2483c9790059 0x15cc4c749199472)) (q (w 0x24ae1ce8a1e9247 0xb2496ca3f0059 0x258c01649339382 0x254e6de802c928b) (w 0xb24aac39d1b21 0xe74525414d829a 0x25764d6802c92b3 0x26f21f3c3e70059))) (q (q (w 0xe741934963873a 0x76e1ce81da864f 0xb2298c5310059 0xe7423d447388e6) (w 0x259e1ce8dac88f7 0x350a115c22b0059 0x15cc5954979873a 0x2396472802c9303)) (q (w 0xb24c3c573167d 0x2bc4016498b9422 0x20b6416802c931f 0x145a4cdca210059) (w 0xe7431a4517873a 0x267e2b989b08c6b 0xb2017c02f0059 0xf7c016430d861a))))) (q (q (q (q (w 0x11e1ce804687bf 0xda4d5c39d1549 0x15cc01c4037873a 0xce019802c8073) (w 0x9ba087c39d021d 0xe740c6426f873a 0x9661ce8258831b 0xb2183c573060d)) (q (w 0x1044016436386c6 0xe764858854805b 0x1512208c3e3180d 0x90400845738b22) (w 0x26b62a88d2c9217 0x179c2f2853f0b6d 0x120469945b78316 0xa2c48149b18bbe))) (q (q (w 0x175430f825518a2 0x26fe2668c70937b 0x12e24e0c3c314b1 0x20c24e7c83104b6) (w 0x276e432886711c2 0x1eaa4aac25b12a9 0x119408a49e79332 0x27be3268820822b)) (q (w 0xf8c1c5893313fd 0x122430c438b8da2 0x27ee711883093ef 0x6aa0abc157105d) (w 0x1a52504c8d3130a 0x1bec2ef4a118ba6 0xd8e1ac83629427 0x104a50ac1210e2d)))) (q (q (q (w 0x8b46c74a1788f2 0x15144718c649433 0xa84695829e91c7 0x93c06588409437) (w 0x335c05746738ce6 0xee41dd883f0eca 0x295423e40af9072 0xd7c0348063015e)) (q (w 0x1d4431487eb066e 0xcd422d83691052 0x169c229858b1456 0x9e434483e308f2) (w 0x20e42458673049e 0x1d443d087eb1966 0x9e41f184791456 0x2be41c8673049e))) (q (q (w 0x9e60a087510e35 0x17b4057435f8ce6 0x9e422940af86be 0xf8c23c8673015e) (w 0x1fac064899a815f 0x1b44229806d0ea2 0x25ba036c3e308f2 0x1b9445d8845124e)) (q (w 0x148432288d312e6 0x1f2c3d5851b1492 0x32cc4ae87fd105e 0x116c22280c90fd6) (w 0x266c072875100da 0x2bc24484d90a76 0x336a13cc3e308f2 0xecc049808d0c2a)))))))) (q (q (q (q (q (q (q (w 0x19244a083a7075e 0x30d421781fa86bf 0x7ee372874508fa 0x1eac23888450ba6) (w 0x20544c7882f1492 0x1fa441b835f1a12 0xcdc036845b1066 0xd2c1a684f901ca)) (q (w 0x2dc1b486290912 0x5f43e581070f12 0x2e24277858f015e 0x266c13c858b06ea) (w 0x9e61f1875108f2 0x1d2c47e8a490f95 0x266c072845b0ac2 0x2d0c3d582f708f2))) (q (q (w 0x122c1a0896b108a 0x1b441c8629015e 0x93402887ca85ef 0x20bc17b858f09de) (w 0xf8c41987e9106e 0x25ac4228b430f56 0x18a4057848b0682 0x14613c806d1072)) (q (w 0x1a42ec82251029 0x1fac54c87fd06d2 0x12ec02887390f96 0x2bc1f182790916) (w 0x39431483370ea2 0x1f2a028c4791336 0x123c41f881519f2 0x266c07280511822)))) (q (q (q (w 0x11e4057806d08b6 0x1b64a085de80a3 0x1d343618b0f168d 0x20dc20f84230b8a) (w 0xee4028802b1066 0x1444b840af89f2 0x175434f89fa84f3 0x24da17bc82f108a)) (q (w 0xd2e29c88090a86 0x2bc41f82f704f2 0x102c01540af9072 0x1faa057c0af00a2) (w 0x38a13cc1370276 0x306a17bc219090e 0x17e4018435f8936 0x17bc1af8be0885f))) (q (q (w 0x7ac24389d286bf 0x8762f7821d0446 0x90c52b8297045d 0xa5e2138788845f) (w 0x21ba222c22110d9 0x9c2247c95f0e7a 0xda41d344bb92e6 0x146e29189b089b3)) (q (w 0x14ee4d584d50a89 0x42a2d3c45b12c1 0x3f412285f9913a 0x15a463d8be3079e) (w 0x127c24e8331065a 0x6240c587570ff2 0x126c25087211072 0x33a44a486808e37))))) (q (q (q (q (w 0x152c2a485d70216 0x1c8412688390e36 0x62424d818b120e 0x1cfc59b44a18942) (w 0x1a060c5818917da 0x9342bd858d0ef1 0x12042eb87290d02 0x152c2a4889719d2)) (q (w 0x128424e83330a8e 0x18aa199c18b0312 0x2c142f8818b0312 0x9141e743338666) (w 0xcb42a5856918f6 0xcb624f849d0662 0x6244098b3517d9 0x213c63d82270316))) (q (q (w 0x353c5f643cf8666 0x2f52250c18b0312 0x12822b4c907049a 0x62c0c48bed05de) (w 0x15a45f644a1909e 0x213c0ee818b0312 0x272c04981308ad3 0x64c31d8613028a)) (q (w 0xda402e8b650a3a 0x19c406082550242 0x175442b896711e2 0x128411485690902) (w 0x152444b8ce903ba 0x42c1e785ef0a8e 0xccc42782ef065a 0x1fec24883311026)))) (q (q (q (w 0x62c0c48bed10e6 0x25dc4ce89608263 0x89c500432d8316 0x127c24e8d4f0e9a) (w 0x25dc4b0845b05ce 0x62c0c48bed0262 0xcc608889808263 0x27043a643338372)) (q (w 0x127622d8c34879f 0xcb44098e2317d9 0x62442785d30d2a 0x26ac4f2432d8316) (w 0x4d461a8ac70476 0x2fb443987fb0922 0x174c38c818b0312 0x30d2248c1311136))) (q (q (w 0x6245f68b791276 0x169c098889b0316 0x128424888128943 0x180444b8b791276) (w 0x6245f6849f0936 0x2fb2196c32d0316 0x42c0c5818913e2 0x4c6098889b065a)) (q (w 0x23120c4c9430b89 0x257c423418b9c12 0x27c43e7432d891e 0x5b413d448f8fba) (w 0x16f448d84ee8923 0x56c0aa840101ba 0x15142c8818a82ab 0xcd609883348803)))))) (q (q (q (q (q (w 0x26da24dc13112d5 0x4c4008449f8262 0x36098800c8023 0x1422250c1310c41) (w 0x4c45a145098262 0x11d609884748a3b 0x2e0a2b4c1310e85 0x4c45f045a78262)) (q (w 0x18860988c9c8c03 0x1e1a187c131061d 0x4c4482462b8262 0xf4e09883d28d03) (w 0x1e820a4c1310291 0x4c46c0471b8262 0x1ce609887b28e43 0x1b6239ec1311c51))) (q (q (w 0x4c464446d98262 0x1d2e0988d9a8e87 0x327a01ec1310079 0x4c434647798262) (w 0x1e1e0988d988d1b 0x254a3d0c1311259 0x4c465c47b38262 0x1fee09889648ff3)) (q (w 0x37a1a7c131069d 0x4c41de40df8262 0xb6098802c877b 0xd2a404c1311215) (w 0x4c4117434b8262 0x8be2e987188263 0xf6a34cc4790d31 0x6241f780c3144a)))) (q (q (q (w 0x17ec02a80930676 0xa640ac43db8b02 0x262a14cc13707d2 0x2e43f1481388b6) (w 0x1f4c4d58084902b 0x8e449c854b1652 0x11843e887d50f8a 0xeec3a68c370eba)) (q (w 0x1f3c2b287e30eba 0x1d8c1ac4239848a 0x10fc16d86c10fc6 0x17bc3e789bb17ce) (w 0x1b0c16687d08ec7 0x35641d742cd8b8a 0x171447886c303aa 0x20a618f831b0632))) (q (q (w 0x14846b987e710f9 0x1c241d3844d0762 0xc642e282710d86 0x113642e84f90636) (w 0x11323f3c47910e1 0x11362a48829044e 0x42a414ccfd0fa1 0xea2226c44d059a)) (q (w 0x21c1dd89a9131a 0x1caa41cc31b0632 0x15242728b7f192e 0xf601e8ca689cb) (w 0x1a5436784791c01 0x21fa367c0ed18ca 0x1b3c17382ef069e 0x914272803d1092))))) (q (q (q (q (w 0x21dc2a488390ed6 0xea201ec85d089a 0x1a5404383bb130a 0x89c12287c90ed6) (w 0x1f9a1d4c31b0632 0x1b3e18e83190a1e 0x36c28e813702b1 0x6cc0b38a0b0d26)) (q (w 0x2874111876b03da 0xea4367807d010e 0x1e3c42e854905de 0x21dc573887f007a) (w 0x1a44424403d889a 0xf62268877007a 0x143c03e82950e71 0xf423c88710432))) (q (q (w 0x113443b831d0632 0x29244008848807b 0x1b5c3b588fd048a 0x143c6d7807d010e) (w 0x1f9c18e831901fa 0x113443b803d0f62 0x33f4490878e807b 0xf440d8015012e)) (q (w 0xd3a01ec31b0632 0xc5c632822705ce 0x21dc01e8a9281b7 0x1daa01ec7d1089a) (w 0x21c1d884cb0d06 0x1bec1d783a70956 0x3f470086d31282 0x21c418f831b0632)))) (q (q (q (w 0x5663e8803d10ea 0x1bf4361831b1051 0xc7c40d81990962 0xf601e88750632) (w 0xf42a58b2902b1 0x177c4a088ca807b 0x56643c831b0632 0xae443e403d807a)) (q (w 0x20cc21384250f1e 0x11a42844219807a 0x113665a881a8753 0x160c3b58807012e) (w 0xc6c18c812100ca 0x1132032c7d102b2 0x1a4210876b0bb2 0x194420858b01ca))) (q (q (w 0x56418d83190fa2 0x2b640b540658ffa 0x19422d8415185e 0x1961f18479001e) (w 0x20cc3a88d130d25 0x21c2032c065007a 0x9c2032c0650432 0x19418e831f175e)) (q (w 0x5661768d5a80cb 0x175c12686f91219 0x30dc42e406580ca 0x75447888768433) (w 0x206c111821b0a9e 0x63c10c8227041a 0x160437c807d0962 0xc7c18d83190bae))))))) (q (q (q (q (q (q (w 0x19407288750fa2 0x20cc18f831910ea 0x127c2294065807a 0x22140b2421986e2) (w 0x88e34f88fd062e 0x1f443c89ed0ed5 0xe9c1d788cb0776 0x6c4036831b0632)) (q (w 0x206c2a8803d1066 0x5da01ec065059a 0x6bc5298ac1027e 0xf40738cac80cb) (w 0x28745b383bc81cf 0x281447841af80fa 0x1b642b642cd89f2 0xc6e15b800c8633))) (q (q (w 0x106218eca810ee5 0x15fc19b831f87a2 0xecc23e43718956 0x8a41168616874f) (w 0xf741fd8452877b 0x11545b9814287f7 0x1b7c5ca88808287 0x5a403d441980fa)) (q (w 0x10860b6827e80f7 0x7ac27a8b670e85 0x127c20b444d8a9e 0x13d62f78c1c88d3) (w 0xf3a287c5ef12fd 0x8b457443cf807a 0x181a2c1c2030466 0x25601e8095011e)))) (q (q (q (w 0xf41b2805b1a75 0x25410a87dd0d07 0x35cc05e828716b2 0x2e8445e82a3053e) (w 0x27c444c8805107e 0x177c4ab85d71292 0xd44255409586b2 0xacc18d44d389a6)) (q (w 0x125424984aa8637 0xb422088b48d23 0x1a4e12685ac805b 0x5bc0ba83850ffd) (w 0xf6c15e8ce8870b 0x1be41c282bb01fa 0x2da2367c03d0bae 0x376c36786d3857a))) (q (q (w 0x1b3e15d84790056 0xfa425782bf06b5 0x2ccc52984f702ee 0x160215fc5ef0912) (w 0x109450344af819a 0x18fa27bc4791a96 0x1b5e46a846511e6 0xe6e15e82bb0735)) (q (w 0x2f1453282b90501 0xeec3b3875d024e 0x4bc57a472b98ea 0x1ed43d687a502c6) (w 0x192c232863f08c2 0x352c395847d0dae 0x175447e84f708f2 0x188c020463f807a))))) (q (q (q (q (w 0x294051860b0386 0xe2405d812f01f6 0x1b740438a81196e 0x1ed43d687a50eb6) (w 0x18bc47e81190f46 0x11f431f85c90baa 0x11e46a5841f0846 0x1dbc2cd4041807a)) (q (w 0x3ec07a808d0ebe 0x49c5248bc51502 0x21c3584119807a 0x21343b387ed010a) (w 0x1f3a043c03d0232 0x1f1412a8617046a 0xae43e541198faa 0xfc00d8119054a))) (q (q (w 0x185405280a30032 0x262c094812b028e 0xf43e287cd08b6 0xb3c0fc82d28033) (w 0x1f543e281190c2e 0x6c0de8be28037 0x6c38887ce8037 0x262c15d801905e2)) (q (w 0x240a00cc7cd08b6 0x4a412f82f10b46 0x1fc04186150296 0x21435587310032) (w 0x1f343e287d50eba 0x262c0208463010e 0x11f4211841f08b6 0x13dc2df84791a96)))) (q (q (q (w 0x1a1c31788fd0d3e 0x18fc2e485d50c3e 0xeec1cd4019807a 0x661b084f70032) (w 0x6e4cb84790055 0xebc30583b715c5 0x160436180f90756 0x25ea01fc03d0b8a)) (q (w 0x1132020c10708f2 0x2094532807d0242 0x343108c1680ff 0x21e0368ce48107) (w 0x1a543de8a37117d 0x28e3ee816311a6 0x296434839d06b1 0x1e9a08cc137027e))) (q (q (w 0x11e420841298492 0x174c0fd88be8257 0x301c27c88dd0722 0x163c1ff8335069a) (w 0x41c065879b09de 0x28ac44c800f1082 0xfa408c845308b6 0x4de6f980cb807a)) (q (w 0x20601e80810239 0x2cc15d81cd0025 0x2043bb81670092 0x107c03e8bc30a3a) (w 0x16042fd861d0762 0x226440285c50e9a 0x3f43ee885508b6 0x114c06588890fba)))))) (q (q (q (q (q (w 0x20fc09b83e90232 0x32e0658e0e8103 0xbbc2c784bb0ac1 0xfa413b886909de) (w 0x204065411d917e 0x32e08e88548103 0x116c06583911c1d 0x9dc08c84a908a6)) (q (w 0xb92040c3e90102 0x2c27d835b0a2a 0x4641f484590102 0x4640078c07001e) (w 0x141c459408187d2 0x116c22b83690a2a 0x177c3a2870b0ac2 0x22fc0ea847f0ba6))) (q (q (w 0xb9c1ad81a70722 0x13bc2c781190e6a 0xfa4005800f09f6 0x145447888b28197) (w 0x32c38f845706d2 0x1cd4277847f03aa 0x2c27d835b034e 0x32e1f48119001e)) (q (w 0x1d142b082ef10d1 0x13a4009411d8ba6 0xca46b483490216 0x115c1b483770a0e) (w 0xe4445f811d08b6 0x464007800b0856 0x11fc065885508f2 0x177c38584ef0b1e)))) (q (q (q (w 0x2041ad848b1166 0x20423c8e0f07d2 0x17dc57985608197 0x1c0c38286a11a32) (w 0xf5c1d983b71512 0x383c2df8391117e 0x13e424488ab1b2e 0x177c3a286fb0196)) (q (w 0x13bc23f858f0ba6 0x226440280b706b6 0x1f7423c888907d2 0x1a4a065c03d0102) (w 0x9dc41f811d81fa 0x11e444487dd0196 0x4743ee40818102 0x37ca065c4791112))) (q (q (w 0x32c41f82690526 0xa3c13e40cb88f2 0x105c6f983050102 0x34c005800f1712) (w 0xb9c632411d8196 0x2c5c48416826f 0x51e06580d3001e 0x18743ee894b1049)) (q (w 0x70e08581a78b8a 0x20fa0fdc0fd0b01 0x19bc44482730386 0x464069800f180e) (w 0x32e0a3811d0196 0xb9416f881d1c1d 0x34e065811908f2 0x47600782730251))))) (q (q (q (q (w 0x22f2051cbc30145 0x41c20b4129884a 0x46406582de828f 0x1e6c15c81288387) (w 0x222407e8153107e 0x1f7444e80e518b6 0x1ab2094c5c50c3a 0xddc655841f06f2)) (q (w 0x108c22b80930ca6 0x2224396882514ca 0x301c3ee847901a6 0x42c1248b39107e) (w 0x3c2e2861d0252 0x20444c8805016e 0xf408c81c30586 0x1e6c15e8e0e801f))) (q (q (w 0x2ce408587dd02a6 0x187400783e51112 0x70a05bc1190b8a 0x2dc069c013052a) (w 0x4a651b87bc816f 0x1ddc2a881a913d1 0x160465b810b00fa 0x3f42e2861d034e)) (q (w 0x10346cb80d30fba 0x2dc08e883f01fa 0xf9444483d10fba 0x4642e286d5001e) (w 0x1204459400f8196 0xcec587874c816f 0x197c04281a10766 0x4bc04986130c2a)))) (q (q (q (w 0x1b0c44e85fb0b02 0x16b2065c03d0b8a 0x3c42a80d384b6 0x1f7444480fd0102) (w 0x474182883e823b 0x388c45f411d9be6 0x21a4052861b0343 0x1a5408e83e50232)) (q (w 0x46600788550ba6 0x11e46f982b91c1d 0x336441f411d8232 0x22242eb8949023a) (w 0x21543ee811908f2 0x17c2040c081001e 0xf44e240d181a2 0x47601e860c8233))) (q (q (w 0x184a003c03d000d 0xf430a41a7807a 0x8d601e88f48387 0x1b7212ac03d0d5d) (w 0xf43554269807a 0x9f601e897484e7 0x1952147c03d0d59 0xf43034293807a)) (q (w 0xbc601e860a852b 0x268a182c03d1629 0xf45614349807a 0xe2601e8bd886c3) (w 0x1d620c9c03d0325 0xf46554391807a 0xe7601e8ab68737 0x348a1dbc03d1a31))))))))) (q (q (q (q (q (q (q (q (w 0xf46ae43d7807a 0x22e01e808a87ff 0x34da206c03d1a75 0xf429a4411807a) (w 0x12ee01e85028857 0x194a274c03d0c71 0xf466d44f7807a 0x76601e81d88a07)) (q (w 0x347229ac03d0f8d 0xf422f459b807a 0x22601e808888bf 0x21221cc03d0871) (w 0xf44ac4085807a 0x17de01e86348b47 0x632303c03d15a1 0xf401b418d807a))) (q (q (w 0x43e01e810e806f 0xaa200ec03d0039 0xf413742a9807a 0xf601e83da84df) (w 0x1bba1edcb230ba9 0x20245ef460b8102 0xcdc2ec810b16ce 0x1f744678777142e)) (q (w 0xda4034845b11be 0x116422980e50ffa 0x1d446be88410dde 0x1a604083e308f2) (w 0x352a306c3a102c5 0x11e44ee46138586 0x61e0c3895a8c2b 0x2cca311cce318ed)))) (q (q (q (w 0x11e41fd462f8aa2 0x1f24164821087f7 0x1a7c33881630c6b 0x18e62e285d50c3a) (w 0x18fe42387171061 0x20bc3d586e71089 0x388c429464b907a 0x1e8a329c8b910ce)) (q (w 0x107c1344655902a 0x25043a68b0f0846 0x3940b246938bbe 0x216c025886e8d43) (w 0x1f8c447884501fa 0x1a1c54e46ab88f2 0x36c2356c5d504b6 0xaf447446af802a))) (q (q (w 0x17bc1a281eb048a 0x235439e81ae8d63 0x1f8c2fd85810242 0x36c43f1888f01fa) (w 0x11e435588450d5e 0x6bc15c8db0835f 0x6be23c818b08f2 0x19ca355c3e308a5)) (q (w 0x284c63843e787ce 0x1b5e09083648d5f 0x278a36ec0fd1569 0xeec04f88d500da) (w 0x2c3c042406d911e 0x102c373c305013f 0x26c06b470581ee 0xcec5a984f68e23))))) (q (q (q (q (w 0x9dc23f890c8e3f 0x273411242779182 0x106452981ed08fe 0x9de2a7807d04ee) (w 0xa3220cc36d15d5 0xba42ce80d504a6 0x197417882930c9e 0x129c2d040d5833e)) (q (w 0x160c39989b10a02 0x1c2c17782e90c2e 0x158429b419f8bbe 0x151425383f518ae) (w 0x64c386827d0b3a 0x215c4b380c1052a 0x177c38585d30e8a 0x183c20687dc84a7))) (q (q (w 0x201444c885505d2 0x160e23c8c2e851b 0x11a2cec2950c1d 0x43c4d845a18772) (w 0xcec56d85c48e57 0x1cc6717883e8e5b 0x151239ac695062d 0x11d42db47598eda)) (q (w 0x208414744758616 0xeac1be874c8b6f 0x1d6e2e286c30766 0x1d7e130828718c9) (w 0xa923b5c05d0385 0x1a1c12d8c371b66 0xbc408147778baa 0xbac0df823e8207)))) (q (q (q (w 0x31946b9829f05d2 0x6d41a384c88f1f 0x1ec6076889c868f 0x1ef23e3c1990545) (w 0x5aa26bc7c309ae 0x21041a081070936 0x5ae23c83e30c52 0x1d3a1b9c3730c55)) (q (w 0x2c2a3a7c17d02f6 0x86c08547d188f2 0x71c0e784c68fcf 0x47435c836e838f) (w 0xee412a8c34823b 0xd820e7c431085a 0x39442044c78126 0x16442f288b88d73))) (q (q (w 0x120a400c45b0b1e 0xc0c58c8ba9094e 0x185c35b86f50976 0x247c15044838302) (w 0x71400e848304a2 0x225440188010a8a 0x9c439385d30e6e 0x10b421885d50d0e)) (q (w 0x1094443847910ce 0xe42241c1ff05ce 0x42c45481990efe 0x15bc2a585490766) (w 0x151426585571166 0x129e1d882271006 0x22a429f8af708d1 0x15d407284ad0bc6)))))) (q (q (q (q (q (w 0x1a1c243829f0546 0x11e42eb86f90baa 0x17042c78425110e 0xda234c5911172) (w 0x22cc23481bf0766 0x129c2e08595079e 0xb9c0ff84830e9a 0x10b4433832706b2)) (q (w 0x1cdc34a88951006 0xde2ea86870ba6 0x8e01080230359 0xc9e02d805d11e1) (w 0xf3e2e385b50b19 0x11a607a840b0609 0x42c03e81c907a5 0x120e2f7889d0b02))) (q (q (w 0x335415b878101e2 0x11e46d881b70b66 0x28a46278cd4894f 0x13ac321874c8a7f) (w 0x14fc22d85c70936 0x11e40db8db1094e 0x1a54711878c894f 0xadc66a453f8ba6)) (q (w 0x155e23c81b70566 0x4844dd848319a9 0x155c3c480f114ca 0x171430e853f1096) (w 0x129c23c87910f02 0x129e34a8e228907 0x14fe23c82b30055 0x343a2abc1410d01)))) (q (q (q (w 0x6dc213802b0a7e 0x26ea241c48308f2 0x126a21fcc4f087e 0x14fe4c588eb09ce) (w 0xe0a2bac1211375 0x6646e282a5049a 0x16ce49e86028707 0xa8a2dac3e11231)) (q (w 0xd622e0c223031e 0xf8427745c7803a 0x88e2f7822287c3 0x217c0d880d90439) (w 0x87623c802b1a96 0xd7a277c1b10445 0x25a44c88e050ff6 0x39420482b504c6))) (q (q (w 0x120c00a842f09de 0x4dc16f45e388f2 0x1d0c0d9817704da 0xb0423c82f701ae) (w 0x6ce2f7812100fa 0x121c0d98d351359 0x1ddc48a807f0dd6 0x1a542f7842510da)) (q (w 0x1f407e86870ba6 0x25c45328121104a 0x175413887270bc6 0x11e410e85c50c3a) (w 0x8744b68483002a 0xd7a03fc483002a 0x39415a826301b2 0x5423c842f09de))))) (q (q (q (q (w 0x1d0a0d9c5d50906 0x1f424185ef0576 0x87624182bd0b02 0x2902136c1a70cbd) (w 0x17bc2708131097e 0x26ec3a1413188f2 0xaf4630813085ef 0x274461a435f8906)) (q (w 0x13e41af883f0772 0x1b9c61a435f906e 0x121c098883f0772 0x3d441b87e906be) (w 0x108c10e840b01fa 0x1b0c2e986e5083e 0x5423c802b0b8a 0x4c6241807f0366))) (q (q (w 0x120a0d9c5ef05ed 0x1d8c5f1421d8572 0x30dc1138cc90f9a 0xaf42ea8687002a) (w 0x8743e587cf0906 0x1d7217bc13100fe 0x37ac1dd8a41048a 0x1c1417b435f8762)) (q (w 0x8743e5835f0e9a 0x1f5403f8483002a 0x171436187d30f8a 0x1e1a03fc4790262) (w 0x120c23c8d4b0a16 0xbde29e84828263 0x1392217ca791c09 0x4c401544e58486)))) (q (q (q (w 0x27447f413188f2 0x7ac03287871602 0x120c2f782b105ee 0x1b743b342f794a6) (w 0x23ea277c851105e 0x158c225844d1262 0x1234277844d83d6 0x1234529813105ee)) (q (w 0xac415a873889df 0x120c4c3809d0906 0x20944b8450b94a6 0xb0229ec5c50c3a) (w 0x142c2f1c53d084a 0x294c09884ef0586 0x5403f848d08f2 0x13bc00a46438906))) (q (q (w 0xb044f144ef8906 0x171421286c3115e 0x190c6e984ef0c26 0x1132160c47900fe) (w 0x11e448a42f785ee 0x2f9c1538b3889df 0x9142f781eb0a1e 0xac415a860083d7)) (q (w 0x38e2153c4830bde 0x63c4b8850f81fa 0x175403e868701ae 0x11e424180150a7a) (w 0x13bc52981310a7b 0xb0412281eb054e 0x120c00a807f091a 0x112c37880b489df))))))) (q (q (q (q (q (q (w 0x120c2b180650f0e 0x120c00a891514a6 0x692032c479091a 0x24542b1844b084a) (w 0xac2468483002a 0x11e403f82c100ca 0xcec587834880cb 0x22bc05acc350772)) (q (w 0x1b0c1c284251c1e 0x175c37c85c50daa 0x184c2e986e5034b 0x13e403f84ef00ca) (w 0x914153406588f2 0xaf415d8bdc8583 0x1132277c4830693 0x120c41382b90d62))) (q (q (w 0xb04285444d891a 0x20ec6c987728583 0x1d941408df68a17 0x6543b780ca8503) (w 0xa0407e850f156a 0x1a1c37c83850a16 0x175c096861d0d86 0x32e49585c50baa)) (q (w 0x1ddc412428189de 0x17bc432883b132e 0x2a6a277c5c50c3a 0x142e24182bd0e7a) (w 0xb0428582450501 0x294c0328131089a 0x1fc2468483002a 0x107c21189c68503)))) (q (q (q (w 0x1d4c19d8c350772 0x143e42a8851109a 0x2d43988a9d107d 0x1b946a584ef070a) (w 0x171436a86c30ba6 0x175c37c85d50d0e 0x13e4287847900fe 0x1b0c2e986e51a96)) (q (w 0x194140821d0b8a 0x15a210ec07f08f2 0x10f43608b3909ea 0x8742b183450896) (w 0x120c00a80650502 0x25b4032c07f091a 0x6ba10ec4791a96 0xb042b2850b1662))) (q (q (w 0x19410e87cf0f9a 0x120c00a807f091a 0xa0616182f6843b 0x874140844d03d5) (w 0x1fc2468483002a 0x108c36189d083d7 0x37ac2e2874d083e 0x11e46a587d51bf6)) (q (w 0x1fc0f5806509f2 0x2ce427a88f680cb 0x158c1a2844b087a 0x120c00a81eb00ca) (w 0x3232032c07f091a 0x120c15882a7039a 0x7ae15a8482839b 0x11e46a584250399))))) (q (q (q (q (w 0xae40e6c483002a 0x18843aa421d8906 0x120c00a81310d52 0x7a40a080a88503) (w 0x109415c82a78e1e 0x543c381050212 0x1fc10e82810906 0x1f6427788508213)) (q (w 0x32a140c4790056 0xac48a87e10a7a 0xb0603f810908f2 0xb0415e82bb0021) (w 0x11e4084802b084a 0x2745b842f78906 0x3204ec5ef0376 0x23a4122809d0576))) (q (q (w 0x17bc21282c1057a 0xac03f8483002a 0xbdc0fa84790212 0x1ddc2c0409d80ca) (w 0x6b40c780d68377 0x22dc3f0833b0bc6 0x120c00a88af019e 0x2992067c4790056)) (q (w 0x1f6441d8ce90aea 0x6ca06bc4790056 0x5842c0812100fa 0xf3a0b0c5c50c3a) (w 0x2da4255843f0996 0x58420580fd150a 0x11e42eb86f90056 0x2f8c11c87628367)))) (q (q (q (w 0x33c15e80d70366 0xac2418015084a 0x1fc23c85c50c3a 0x27604e810900ca) (w 0x1d5407282ad0445 0x352c24181310f0e 0x11e442f87d308f2 0x2c3c0a540cf8baa)) (q (w 0x30d419d80930312 0x1b94707880d1142 0x10942e286c30ba6 0x16042fd80550846) (w 0x120c15c88ae80ab 0x11a404f8c3481af 0x22841dc840b013f 0x1b947078055101a))) (q (q (w 0x10942e286c30ba6 0x109406b82b900ab 0x11e403f809d0906 0x35e2418015019e) (w 0x278c61b8db30359 0x1f646f587db1bf6 0x171436185ef0f9e 0x5406780d70213)) (q (w 0x1fc032809d0906 0x20fc07e81ba819f 0xac2f7886910aa 0x125413e40d788f2) (w 0x120404984ab052a 0x2c3c5a9836d13c6 0xcec3a983b9016a 0x35c098c385186a)))))) (q (q (q (q (q (w 0xa04084841f0846 0x1b5436185d30dca 0x2742eb86f90b8a 0x33c015806500fe) (w 0xaf40b040d788f2 0x6e241801b115e 0x2340b0c2950e01 0x6b44128a89033a)) (q (w 0x22cc44c883f0902 0x6c19d813116a6 0x54212841f0846 0x18742e986e50906) (w 0x35c2e286d50d86 0x175c37c83850212 0x33c0158065013a 0x30da00dc07f08f2))) (q (q (w 0x5bc10a406596b2 0x1de45fb407f82e2 0x27623c85ef001a 0x1702067c2b10905) (w 0x27dc45640d78d0e 0x6c4a2830b0882 0x35e2f780d68213 0x11e4121818701c5)) (q (w 0x110430c85e481c7 0x30920c3c01b114e 0x21ac0bc862f048a 0xb4529844707d2) (w 0x120c00a801b0912 0x1b6447b83e08367 0x2fd42b7849b0882 0xd8a0ddc01b0bde)))) (q (q (q (w 0x88e19681f58036 0x31dc0dd84b5030e 0x542f78a0b048a 0x61e24180190366) (w 0x88a0ddc2e703e9 0x6cc0c381bb115a 0xaec24180190036 0x326c04e41878906)) (q (w 0x6ee6f58654813b 0x31da0c3c1870139 0x6a4120893f0066 0x5400d84790bde) (w 0x640c380338906 0x2c6c03c40198906 0x112421d82bf02ba 0xb40d988a714a6))) (q (q (w 0x37400a801b0912 0x11c44a2402d8906 0x178c6a540798036 0x61e067847902bb) (w 0x61c3e68d390f9d 0x1e600c8079035e 0x147431182990309 0x59c0a48a0b048a)) (q (w 0x6406e85ef00f2 0x1e600d8483002a 0x34043e68e230f9d 0x4d41138c77031e) (w 0x542f78e250ca6 0x1a7c4b881af0906 0x11e46a585d50d0e 0x33c01680790212))))) (q (q (q (q (w 0xb624182bb0032 0x352c4b881fb0461 0x1f3203cc07d08f2 0x352c645815d1a72) (w 0xb6016809c819f 0x11e424484e50395 0x120c00a81a90036 0xca42898ac881bb)) (q (w 0x4ec0378cd108ae 0x1e45b882250012 0xcc0f5801b08e2 0x11e407181cb0032) (w 0x6a406e8c77038e 0xb42f78483002a 0x6406781ae8033 0xb4019847903d6))) (q (q (w 0x66241802d057a 0x22ba016c0fd015d 0xce212880d007a 0x1e600d86cf0905) (w 0xcc057c0fd12e1 0x6423c8d4b0036 0x11e46a5896d039a 0x6410e8078819f)) (q (w 0x112446f4019819e 0x6c0be81790b4a 0x41409f8658819f 0x9d43aa8bf1019e) (w 0x6e24180150036 0x25c421280d710d9 0xac2ea8483002a 0x2bc00c801b08f2)))) (q (q (q (w 0x6400d84790056 0x11e44b6802a802b 0x33e6a98a1a815f 0x6400d8015015d) (w 0x2be15d86d2802b 0x27206bc4690109 0x5424182bb057a 0x376212802a813b)) (q (w 0x6400d809d00f1 0x377c4124015802a 0x12140e186f48033 0x6c413183d28037) (w 0x58c072807d00f3 0x2762e2861d0bf6 0x1d62071c25b0f1d 0xba4471410585fe))) (q (q (w 0xa3c5ac84db0b26 0x940e182950e0e 0x9c67e4109845a 0x31c35981a706de) (w 0x19ba063c2150596 0x10dc3b64149802a 0xd6461b854505fe 0x174c39b87ed0f16)) (q (w 0x1a9a0aec8590b22 0x21046a541859262 0x54549418781fa 0x2762a8809c835f) (w 0x6ce03c8bb11329 0x71e1b2809d0215 0x1e20e5c23d122d 0x1e60d881850aa2)))))))) (q (q (q (q (q (q (w 0x31a0c2c0151a8d 0x1b0c097812d0212 0x19c403f85810b8a 0xd94114822d0baa) (w 0x11f2063c4310eb6 0xaa40e6c3b308c2 0x3ac711869d1276 0x37c1fe85a683d7)) (q (w 0x11b41a78a0d066a 0xcb403340df802a 0x31a033c85b0f5a 0x118429940c7914a) (w 0x164463187470aba 0x8b411480c705de 0x19c434f807f0c6a 0x25c2e987450baa))) (q (q (w 0x7d66898914818f 0x7960f281a70ccd 0x171447e86c30355 0x31a0d5c0150baa) (w 0x31e1b282710e4e 0x1cdc21882fb0209 0x16443f685d306b2 0x18aa082c85910b6)) (q (w 0x42a0fdc0150432 0x542f842198292 0x371a111c54d043b 0x1b145e642398346) (w 0x8cc28b88db06d2 0x212120c3b91afe 0x24c3728361039a 0x90e2c085d30bf6)))) (q (q (q (w 0x8ec046809308bd 0x98e61b8581046e 0x19c24d8af71229 0x18e2033c48710b2) (w 0x12fc2b78227012e 0x126c0858af709c6 0x542a484871a8e 0x19e11180670c5a)) (q (w 0x216442a83b919bd 0x71c61a8bc28503 0x116c03385d30dca 0x25c44eb87c08533) (w 0x352c2e2861d084a 0xafe24d862c855b 0x39452480d30f55 0x542e2861d0836))) (q (q (w 0x34c1a082be81a7 0xa640338281055a 0x25c4e5406788b6 0x19c44898425116e) (w 0x24a40c7810b0baa 0x2bdc2718aef1a96 0x90a14cc549090e 0x210c46282ad81fa)) (q (w 0x245421288a1101a 0x121c57b82991a96 0x30d471242998446 0xa642e986950dca) (w 0x116c03384710a3a 0xff45228c8680cf 0x190457b83348533 0x121c23689ff0532))))) (q (q (q (q (w 0x19c31680150446 0x341ee8bf68533 0x152423a83350ef2 0xcac57b8640857f) (w 0x11b44ff82bf0583 0x1fba15fc015090e 0x1d9c1738afb0f06 0x4844bc874703ea)) (q (w 0xb2e00a8859038e 0xf44027811f0cfd 0x7d46588afb0fde 0x43416583d70c7a) (w 0x1ca40e3884d028a 0x245400a88590bae 0x1a7c631843102ba 0x128c42c885b0baa))) (q (q (w 0x121c52f82bf0aa6 0x114c1b9849e823f 0x40a0aec0150276 0x103c46141f5804a) (w 0x272c0f581f48597 0x6140858097113a 0x23140e3812f025a 0xa6c450880d116e)) (q (w 0x7d620285d50ce2 0xbde4ca806f16e1 0x6fc012826d0345 0x4b4488807f04db) (w 0x25c44e89cb025e 0xa6c25180c7038e 0xbda063c5d50ce2 0xb2c2288369136a)))) (q (q (q (w 0x16ac0d88121066e 0x7d4063810b013a 0xa6415f85490aa6 0x1b0c033848714be) (w 0x27600a82230b8a 0x57c063c2350109 0x71c12181cd025e 0x1b94450880d118a)) (q (w 0x10042e2861d0ba6 0x2746a58a7d0996 0xafc2a485d30e6e 0xa6408f848714be) (w 0xb0204ec22300ce 0x88c243809d0652 0x56204ec01500ce 0x216442187c104b6))) (q (q (w 0x11b424f89fe823f 0x5662438af7002a 0x21640face231189 0x35ca14cc5d30d2a) (w 0xeec0d54105820a 0x204445280e28357 0x2c62071ce23108a 0x1b2424c8493064a)) (q (w 0x4bc09680070212 0xd9403f875b004a 0x38c04b889d1396 0x174c34a84310356) (w 0x19c42eb87291292 0x4146b984050baa 0x128c0ac86530532 0x174c34a855300ce)))))) (q (q (q (q (q (w 0x179204ec223013a 0x19041fe80e38e7e 0x41600a846d13fe 0x352c08284250531) (w 0x2760338223013a 0x60a082c551085d 0x60e08588bd03e6 0x272a0f9c9f110a9)) (q (w 0x8cc44c88b30212 0x1fc3ad812f025a 0x71c44e84310c72 0x175433884a3012e) (w 0x414085818303e6 0x42604e8223090e 0xf941a0815d0e1d 0x352c5b684170836))) (q (q (w 0x47c13180e501fa 0x216442188bd0306 0x187c24388a1101a 0x208208fc0150baa) (w 0xdda14cc4bb05f2 0xde40ad845500e6 0x1eb41348167129a 0xb9c00e8b6d0532)) (q (w 0xfd408587670476 0x72c6b98c65122a 0xa040f984311b3e 0x121c42687ed10aa) (w 0x1ce00a85d30d2a 0x196c20883651435 0xba407c81bf0c1e 0x31940258ba905d6)))) (q (q (q (w 0x226441f87311ae6 0x25242e98695100a 0x12542db415b8bae 0x14840088bd3050a) (w 0x87c1da85cf0352 0x113c03583d107ba 0xda403e814308aa 0xcdc46583ad161e)) (q (w 0x1714361871901a6 0xfd41dc85d70e52 0x89c2e986e5186a 0x2c3a035c0150aa2) (w 0x2f4a069c387067e 0x9a20a1c495092e 0xfd42e4806b028a 0x1c640a186e5186a))) (q (q (w 0x388c134406b8ba6 0x50c035862d028a 0x352c085855101a6 0xfd421289f1122e) (w 0x1a542438431186a 0x1b0c2e987190dca 0x128c111815b0b8a 0x274084811f00e6)) (q (w 0x3652033c0670446 0xbbc09388c912c6 0x1174101839c80d7 0x244413689ca80e7) (w 0x2f5c44e812f025a 0x128c14d8039038e 0xe62ea86710fe2 0x126c3d7811510dd))))) (q (q (q (q (w 0x10946a58af70a3a 0x56457f409d908e 0x10c4216828e8213 0x70450d4115839a) (w 0x45433085451752 0x47e12d859104de 0x21bc243809d0211 0x252401c8831023e)) (q (w 0x174c37287370bae 0x2184423886d10ce 0x27625182230fe2 0x2f14524808d0819) (w 0x42a084c26904fa 0x34c5eb81598aa2 0x30d421681090eb6 0x20c408f809d10d2))) (q (q (w 0x121c25184310072 0x21b442388610fe2 0x1cdc38c86e510ce 0x1714361861d0ba6) (w 0x88c03385d71292 0x5cc5ea88108073 0x27600a880a80cf 0x88c04e8b090305)) (q (w 0xe2c2b640d3802a 0x541f184711c82 0x26543fe8b70823f 0x35fc08585510362) (w 0x541f1804700fa 0x27442a83b9122a 0x16a20adc0390446 0x1e14335841502fa)))) (q (q (q (w 0x545844173802a 0xee464987bc8307 0x6a600a8097008e 0x10540bd817d049d) (w 0x541f184710cd6 0xf8c55081a90383 0x60c0858aff002a 0x23b444f421f8446)) (q (w 0x116c20b80e5021a 0xf8c55081a902e6 0x60c08584251a96 0x34c01c8223043e) (w 0x56e00a809d02b6 0x12a0b9c1830215 0x59210fc0510d72 0x3f4025426d81f2))) (w 0xb0657f80d2857f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,1805962143481282566),(6,12080971911),(7,131953945895024),(8,12080971915),(9,131953476305008),(10,223),(12,391843406701387790),(13,34458297014635613919461382),(14,309515236398254127075517857826),(17,517972787932028935),(21,14362787926),(22,71031254910872694150127639),(23,1099002566376079474),(24,127005874454574),(25,9150620951152234323990),(27,1053908840976564279),(28,1117019713664081951),(29,75264524642109965081100456),(30,4206321567398434693142),(31,2069018727626384426508081032183818),(32,14429659283),(33,999899734335611001),(35,999914571366129678),(37,292766415063343126),(40,118209714733110),(41,108207716328559133046915136),(42,74962256217095938505367583),(48,1035949972367917177),(50,14315123796898967052322),(51,1134942844185034787),(52,1080982120619196528),(53,571983612963016467777990156317),(54,1135024762163879953),(56,503678055741797515926379177390889671024667),(57,309518863766161919103247908913),(60,69822329095795203936223347),(61,515044717315587318310809714824),(63,166029410197518),(64,16107331696),(65,9334894775044075225223),(66,224307083665484),(67,43985163116575),(68,123623216840922668260892686),(69,14942074387581001416719),(74,9150666050926558060591),(78,1974503),(79,58492806419148593299769212171674968087),(80,1139531665628430507),(81,76171181910632318705868814),(82,131953878859888),(83,123624471534807940591845410),(84,74961887160650264221007992),(85,75264635322574959778914514),(86,14020088508102268690461),(87,136901412724790),(88,515043206896254627164032450700),(90,58492969225599454308442043683210280991),(91,8855491060922825105507),(92,8389263389),(99,708131928826803644062587011082),(101,69519949891265581921296415),(102,1504264403787374606),(103,51509653890049695051188111275354030114),(104,999901933895573618),(105,9150625494336495165471),(106,2556293114248971299487121645913788682093845758162713526278),(107,826974172598218187941358067735),(108,1450049),(109,1441290985154633793),(110,14362787961),(111,626472622171621155551535382643),(112,1139540461721452699),(113,139104597278785),(115,15089589791725851959306),(120,117659959230487),(129,212942008510136900825406062598),(130,9150666051479267631279),(132,389303632819959511000851124335262520590367),(133,1425454),(135,168799163856272483143475468774585410043938),(138,1837662170403250276),(139,563016481593196636),(140,264949393471234821048244518918),(141,4612231017211802509372),(142,32039338462675541940060166),(143,76473450493243743930654834),(145,8671014676765061988487),(148,11806997156854978445377),(149,1053960520640577650),(152,3992312564940877937791402084827597144867799071),(154,68727060914224),(155,21476384833),(156,11807051246232075247663),(161,24696987749),(163,999917328870350995),(164,1925295),(165,2332724718724998253256490438705158),(166,102263642071154),(167,100059182391311),(169,1288077325338140697),(170,23021416366234767603445686192931508802038426337394),(171,1135009372893093942),(172,16040910894),(173,9150625494340723023903),(174,990910128944554123),(176,1625818158386462726),(181,76473081454763534049288306),(182,139102986346675),(185,1892398),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(192,14905419600110310195234),(193,1892527),(194,1974447),(195,6862864398039912800279),(196,47834259308566),(197,138555109851260),(198,2535581007247792588184223685558303),(201,255045873156951779398740230154),(207,18882263827961230059292719750666368625598926577099126337757218),(208,11807051246229122457659),(209,10847144912192706764806),(210,7140022271288909180830988584542239),(211,1823976541990764550),(212,72543297511985988451557407),(213,14428659729),(214,517972787932479526),(215,1974507),(217,589330491615161567695005409422),(219,16644751512),(220,9150666050929243381894),(221,138554572505118),(224,9335106461817874989170),(225,1841990940500246534),(227,127005874184218),(229,1855549574513958929),(230,23623344205),(231,911230258961503497657531555940),(232,13651108582383788711955),(233,70427603630808318149271692),(236,2515296122368783587787465577086982),(237,463903200903553035),(241,10994520702001000833034),(242,262457192598933338477446643718),(243,10994736881380184383498),(245,2535548808111537316726239490400266),(247,139104060145757),(248,9335137998015013798062),(249,1080966169512853551),(250,11807051250627705839675),(253,8670960624772433813658),(256,131951059501086),(263,11142342363015744405542),(268,1925166),(270,238),(271,7932919669503813967903),(272,76171182126785859567484988),(273,1925351),(277,614085060385566118166249226354),(279,369),(280,16107307038),(282,123623216985037856336625674),(284,50184320121860138040179832348880232454),(287,2271877479334687806636249575604240),(288,589330491430509423290174881839),(289,37782621603617509076099094),(291,9335133469124001595504),(292,1080966727188471920),(293,9335174026812032729202),(295,124259243802738),(297,18882263831703039659752950679929300712158738286652820352483334),(298,500916249596007452945182747866694723174472),(299,777520040665260331767813251119),(300,67103500078485134052352042),(304,11289668611578937106450),(305,279804674422328780055678017558),(306,8855405529915917942896),(308,37480390175749196260900892),(309,100617462112370),(310,1288059732078215175),(311,2535566149850188328264132368547871),(312,416),(313,1824012830304206920),(314,102816619585650),(315,59487719630770793872679081333079195663),(316,819741454247182390),(317,837769598330101906),(318,1747451636638908488),(319,819754100241612915),(320,1117024661466218554),(321,1139547609687883890),(326,39880612679051971493057484462653366282),(327,1837523629186318408),(329,1769969634775760968),(330,1751918947952836614),(331,100065759387702),(332,2292159901330677763915275879858205),(339,74961887160650262610231416),(340,247610978702166955280281190406),(342,37782621603617510485409823),(351,391848905669009439),(352,9150625509734087139359),(357,64987548226604016281632883),(358,8486020246692380016682),(360,1414190210337841178),(376,1769933346462318598),(377,960749673774033640112840310822),(379,4827792911430439417477007263711374),(385,2515266397298923014271456770277404),(386,123624987840963526472687634),(387,9335169525961721348211),(390,76473745587108477003858034),(391,12080996520),(392,1441220604597854256),(393,115460935958614),(394,32989308600346),(395,21475369008),(396,8892402629995918655633),(397,16711606407),(398,10552573517247841296410),(399,118210788769875),(403,58830448975883),(406,138550948626493),(408,7932937721842857205875),(409,5030631862445897198256961233477747),(410,14228750536),(419,8781690634858912997511),(420,136901681160250),(421,1139547611097555058),(428,532540),(429,124258908258418),(430,128108541304966),(431,1121523312552976414),(432,15089702383366206349318),(434,3154370586),(435,32438948806682),(439,1486246156249423882),(440,7505377983404543734616880419979314),(441,8191277716612352000139),(449,886458763679773548573985464342),(450,196828017123363),(452,17531121683048928624328710),(455,8634112118189757710366),(456,299613227610234533879222730786),(457,1139547611030405333),(458,16644243486),(459,53198639723788536736989320),(460,8781704123664945242151),(461,15089589791726120427526),(467,23623073869),(468,76473745650166570382098632),(474,203417369329699),(475,1824026575273435208),(478,123616354697173141394153506),(480,517946396431958042),(482,28723617905),(483,62129386946608),(489,1071955679106089102),(490,9150666053128802877545),(491,1837537374155546696),(492,1522263958689046546),(493,3691298838),(495,126458267345010),(497,14430134386),(499,1017931725500735602),(500,14161174642),(501,70730351765679526212878451),(508,1693419988130340967),(509,126458267345050),(511,1010260021273981795223036592138),(512,113648325319798655489564776),(515,921139219441970303187357958226),(518,14351814606019314769930),(520,14351832620417824284678),(522,1053964373361049739),(524,1630361895557357579),(528,9335043393282626437235),(532,64986515114354246910296094),(533,37480722275694266527842348),(540,36271464324609369694601240),(546,76171477301774759091503164),(559,136123747942639491146247041674447245361158),(564,123624987872494221422485527),(566,1139547061341495411),(569,1139527816330846322),(573,4362461225),(574,23623073872),(578,194621209395299),(579,15705333875),(580,129208120270962),(581,15705358563),(582,15436898419),(583,16106512414),(584,9335043395481851289746),(589,16980353224),(590,23624130673),(592,1139547610761756872),(595,226507784462395),(596,118209782112370),(599,1504264403787440142),(601,1139532765072941213),(604,8634112118189757825074),(605,1837523629790265373),(609,4362461201),(611,15089702383366206349327),(617,1612355193965133897),(619,9298276037809067155484),(620,183632065593414),(621,13282160193960348811304),(622,13282196222757367775272),(623,13282196226605859799080),(628,17530678889124769464139782),(632,136905573867689),(633,76171514195260713998024819),(635,17530678902636118706110479),(637,842271545871089778),(641,224307083575321),(644,76473745650166570851860680),(646,9664061455),(653,4612203994514123972650),(654,14832697501),(662,114852565094406983399596124),(664,8117535768617138929778),(665,277331515939561726010775109666),(666,479173070429054189439613936833512196915206),(667,13429788193594314162220),(669,8296436496586472306858337673682978),(671,139104932913266),(672,1139544862251368636),(673,139104933027954),(674,206716307144808),(682,1657386792527724592),(683,1139513522344231051),(684,1657386792527921232),(685,120960708993171),(686,1711436585663037500),(687,1657386792259289136),(688,1711436585662906428),(690,139104932995102),(691,1121528812326477993),(692,12081062056),(697,1693422187489157224),(699,136905641074802),(704,2080555022),(705,1058466873140813963),(706,1071953480082833547),(707,292760366138703886),(708,13577938677313427013662),(709,118211057238130),(710,1135044010866016371),(715,111225787599529898595065903),(717,15238852603523117629471),(718,247603725516224686323537100806),(719,13724918087124272185396),(720,999914573580722190),(721,15054128486197249048605),(724,9298276030116244635762),(725,1040455772025577647),(726,3691397142),(727,1139547610761887858),(729,194071386136636),(730,136904366006386),(732,76473708756678421285077107),(733,1135041810433212531),(734,1135043461982617780),(737,842273746773524594),(738,428),(739,37782621630646255746351138),(741,9187550532427432255689),(743,9335169523761758765171),(744,12685099164),(745,413),(746,432),(747,420),(748,333304858486759446),(749,126450682683407),(751,424),(756,76473708738656327737770163),(757,563012080190840879),(758,124259646742642),(761,623997044324487282064853745838),(762,563013732679901276),(763,53171148233307038469627069818869080070),(764,11677196310),(765,2080587798),(766,563016481458970716),(767,1441218405574500369),(769,175929444278332),(770,508966135883333679),(771,143617366974359995321851920390),(772,62126769537071),(773,131950657454192),(774,1288074028682305562),(775,14315123789751604543522),(776,2312442301262406305528384630046738),(778,118211057508499),(779,15089887040847405711394),(781,1139532765609566362),(782,3514655),(783,3547451),(784,102816619585704),(786,14361542681),(787,31133049948863736691679246),(788,14430027890),(789,999910181373714586),(792,111230326070596803785916464),(793,3186967),(794,792372901440366748789819793422),(795,2373289537630070031098943830769682),(796,2398342468351690006542),(797,3318043),(799,6863008513778348687386),(803,8191345278307035332723),(805,623992508823287650677504475190),(806,175926223003701),(807,14499591230488700059682),(808,563012083009732650),(810,138548934737950),(811,238052656554043),(812,842273745968218226),(813,3186983),(817,3186987),(818,1139541563380875469),(820,3350827),(822,463901001343385614),(823,15772401839),(824,3547439),(825,1017931725769457778),(826,3186995),(828,569508639874179046496250413171),(829,3350835),(830,139104932765884),(831,13651153631026661179442),(833,117570065311063619559219223),(834,139102651064474),(835,3547447),(836,124259243827314),(837,3416379),(838,8191322759208849825927),(839,13208332681418425950255),(840,196819494412358),(841,4575242938076830941212),(843,100616522227758),(844,8634044598283698094194),(845,139100771729565),(847,3547457),(848,157240296464398),(849,175930249584693),(850,3219787),(851,6863013045421294633075),(853,999920077984972914),(854,517961789863288863),(855,517972787999858726),(858,1121520564580032626),(859,3318099),(860,14429339671),(861,3318109),(863,199018853261347),(865,3514703),(867,3187027),(869,323987697730849815110430316208361703784590),(872,120960709116018),(874,3514711),(875,10402258975),(876,132505379938449),(879,80273610948638),(881,1035908187906162790),(884,508966137695313967),(885,6899902034917157068915),(887,1080944184179867760),(891,1139539913509281979),(892,3449191),(893,3481959),(895,1139547610090717298),(898,826974172819610644223696846871),(900,3416427),(901,3481963),(903,1116972981198831736),(904,1085463728604979335),(907,517946946456313882),(909,1040449725651320946),(910,1441214007528095791),(911,56826829551951517878076912556600156175),(912,9335174030111238922385),(914,1040428282691068039),(915,3416435),(916,3449203),(917,20605366676720917908702815054700265506),(918,56630687907854),(920,8855274924974552252467),(922,27649384496),(925,63779392733266),(926,16711508121),(927,1548353),(928,1139547610090455154),(931,563016481593065532),(932,175926223003677),(933,842273747042107549),(934,753744),(935,76171477031510404481728626),(936,14429511794),(937,1504264404861640778),(938,102816284008587),(939,134155586953330),(941,630798),(943,96725355269309309462667282),(944,9150621010532305518656),(948,414375148263784470),(949,15089774440959975768070),(952,138555109343356),(956,12080971943),(959,1396179110094872614),(967,3568541202006726980070526151502835984447586320),(970,76171182144862932320731270),(974,9298239943588489093232),(976,139104932495474),(979,8633918497494601515146),(980,6936818044912748806259),(984,30239724134425),(985,9335174021861143281778),(987,2028471242300489109506482273075206),(991,1139547610761625714),(995,1396172513025056790),(996,175926223011888),(1000,118210789040281),(1003,100617394790430),(1007,9335169523759611019379),(1010,13651153627726985224245),(1011,792727004046802990),(1013,819735405792378934),(1015,837749804301860922),(1017,80273610948672),(1018,1139540460647653546),(1019,2398346971950243561486),(1020,9335137985368885264541),(1031,8634112117636982112294),(1033,139104931954781),(1035,122060220317767),(1036,32989308665882),(1039,8389533725),(1040,123616834470152191827386402),(1041,13208413748962376736809),(1042,1288077325875011598),(1045,11677466646),(1046,1058448729051324530),(1050,1035927974148694058),(1056,14429634674),(1061,117660227665978),(1067,481918149437308975),(1073,1121520564311597170),(1085,517972787932512298),(1089,15503966254),(1093,463901001410535438),(1097,16175161559),(1102,3154370582),(1105,2398346971951317434382),(1120,124257096065138),(1123,74962293205176722878677106),(1126,196819561537571),(1128,3383655),(1129,3383583),(1131,136354878128230),(1132,226506979156015),(1133,29058670640),(1136,108203104088588605979025455),(1138,1098993770282803314),(1139,14430027926),(1141,139104932921458),(1143,282284484801112396558403682338),(1144,58830449360938),(1148,1139547059998621724),(1149,6899902032168378056819),(1150,3547423),(1152,11142297321521979711530),(1153,63779392602162),(1156,1771099123350428106766),(1159,999917328266371207),(1162,136353804664890),(1166,14020088512500382261301),(1169,8191318250108308570227),(1170,8634112156672665083962),(1172,1044962122311065775),(1175,9335137999664885547210),(1177,129207381975154),(1178,851266649557827642),(1181,3514721),(1184,3481935),(1187,2744623),(1188,3449143),(1189,131948911910927),(1190,86322065752122),(1191,199018785882147),(1192,1134987379708313724),(1194,4243233054552609906714),(1195,3481903),(1198,1058464120469282930),(1201,157784281145373),(1206,16643711006),(1208,136353804632118),(1214,824241204979908742),(1216,6863013050369096867955),(1217,129208119345182),(1218,3383631),(1220,9298280537558256320614),(1221,139104932823154),(1225,1044962120432017583),(1226,1040432130981970062),(1227,1035927976699158551),(1228,4362559517),(1231,950359589014364275),(1232,963872578529910807),(1234,1053905541636317214),(1235,16106790976),(1239,1035930179346415643),(1240,517973337956999210),(1241,75264524660114467851730974),(1244,131953878245434),(1245,12550840474),(1246,4243233067197262110767),(1247,108203325485551235583762470),(1249,29922832695026112912244742),(1252,1135043453391888414),(1253,11142315338119445266446),(1255,70730646769448624687939643),(1256,826975986466621506997858140230),(1258,1071985919098314891),(1260,1139543212648317098),(1261,886435798775101724901966872623),(1263,247605539200129040543652315146),(1264,1139543212648169648),(1265,1504258906229702670),(1267,819740898450956342),(1269,1121530463741853896),(1271,1012731670370424791560643551266),(1272,7583834159),(1273,13577366650333239771216),(1274,3187019),(1276,123617277192009961460531234),(1278,15906463915),(1279,1053964373361049804),(1281,138551150141596),(1282,1053968764360220736),(1284,15238010522204234833937),(1286,1139543212648112304),(1287,1139514620849135674),(1288,321),(1290,698121168188039223),(1292,32702437332454480851705718958408879864043574444066),(1297,1139539913240846490),(1300,16712106153),(1301,122059885224090),(1304,124807925784691),(1306,2312442300355490579888528234397719),(1307,175930249584669),(1310,13356005721448725102666),(1319,1135044011469906035),(1320,1657386792527913033),(1321,129207784300683),(1325,8486322008206566809616),(1326,11437373171306787553299),(1330,1288077325875011610),(1333,1035949974516023496),(1335,122060220809351),(1336,9298239962829606625341),(1337,13208413754460270772294),(1338,1630361895557537869),(1344,157232243359761),(1346,8634112154473641828406),(1347,13318999609771288756258),(1356,999914579554689163),(1358,1396163716932059167),(1364,138542827659294),(1366,122060220710935),(1368,1666466560019808338),(1373,15053083657681976754216),(1374,1630361895557636173),(1378,563012083009781840),(1379,1657393389933256808),(1380,9335151511563212128460),(1382,122060556288027),(1385,15772475614),(1386,9335174029561348718773),(1387,1288114711418036255),(1390,14905446625006609326090),(1391,13208990287230585585702),(1394,287),(1396,307042983687456028022492430370),(1398,16175128791),(1405,1040453574143172743),(1407,14362820729),(1412,15503966383),(1414,886401642377635721902182293551),(1415,183624683593798),(1417,9298194926832661831741),(1420,111838108835827811588161620),(1421,132506923581645),(1424,12323911287394498347078),(1426,70126220951346121952247982),(1428,1949911),(1430,13651396827605965365330),(1434,68723839295536),(1438,122060555894859),(1442,76171182144862937690120394),(1448,1040453574143320214),(1449,12618090908207934595091),(1452,117269494144196338226946082),(1454,1288059732078313497),(1455,130307027779789),(1456,13429788193594314203180),(1458,122105197422654854925770786),(1459,102816485294234),(1460,100067639099446),(1461,9150404784419448447030),(1462,1040455773166362759),(1463,1121523315976298665),(1474,13651113095330338922551),(1476,98416425255046),(1485,891425031574052344718489354278),(1486,8486186851289478258711),(1488,8855473083357954695207),(1489,11031603344631304355874),(1492,1396179110363324454),(1505,1080966175620202523),(1510,183626025746446),(1511,100954161410866409458188302),(1512,1441237651054665758),(1513,202317723697256),(1514,562985691509047338),(1515,4295352335),(1518,102266662355002),(1521,12080971806),(1524,247723820579020825),(1526,12080971840),(1528,824256600088977543),(1532,126458199072832),(1539,1053964372689502346),(1540,968374537145409671),(1541,1058473471284658342),(1547,1139513522210095274),(1556,788223404620783751),(1559,1058467972987986059),(1561,14362288158),(1562,23623245916),(1563,532528),(1567,1085466478122246174),(1569,139100771664029),(1570,914332989407846546),(1571,1139547610761617589),(1572,491550),(1575,139104932823221),(1579,13355929156955920621615),(1581,14430126230),(1582,131953609809974),(1585,1441220608355999797),(1586,21475369020),(1588,175929444278319),(1592,13208386729564038815782),(1598,1135033558256771143),(1600,9298276032309361516649),(1605,16643711040),(1606,136351522816120),(1610,8781442908838572515472),(1617,247606446115881703097323814922),(1623,999920077112828061),(1624,999914578480644217),(1625,1058467972317143179),(1629,15503909039),(1632,12323424958558125613070),(1634,968374535332282392),(1635,122059884806219),(1636,1396179110363324438),(1638,16711966903),(1650,1504246260704862239),(1652,126455918166118),(1653,11437499296285878313007),(1654,9150620988537844391975),(1660,508957338582114326),(1662,1504242962169978911),(1663,12322888959833321889823),(1664,1396163716931960863),(1668,157233317142550),(1673,14429905043),(1679,747805852612901954708832616486),(1687,2069053383298060412922936460328966),(1688,8781690634858845749391),(1692,8389140539),(1694,921139219441970303187357696050),(1699,16175055023),(1700,792729753094307879),(1701,14362820694),(1703,4362567728),(1716,8855491099955487432747),(1718,136353804640425),(1721,8120705072),(1724,13429788193594314154028),(1727,102258474082319),(1729,33067857343278268256500813882572209388418291269666),(1734,1010267275345448851108805279782),(1739,1080990361923018823),(1743,136351925338170),(1749,9187527987488172671030),(1756,126454038577239),(1759,8389140509),(1760,819740902477537334),(1762,13208332681419566800943),(1764,247725470450442262),(1766,999914579554394259),(1769,16107307089),(1772,62128581517359),(1778,9298212957725321977899),(1781,16106790942),(1784,114852565094406983399596061),(1785,131955757875312),(1789,126449676247070),(1797,1134973634403524672),(1799,136355549724784),(1802,139104395132958),(1803,9150638968851158327395),(1807,1504264404861640718),(1809,175930249584699),(1818,14315231909132372639788),(1822,9187577553475172229330),(1823,9187577559522486182098),(1826,16175054894),(1828,76473745654669071034745008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2560127 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5346cf81c102d5 0x34c01c8223122a 0x352c15f897082d7 0x56c01c816b043e) (w 0x6fc218801c82d7 0x23bc6b983590bfa 0x214c417885b10aa 0xb02192c84d0fda)) (q (w 0xe40b58325043e 0x88c04e815b01a6 0x5bc107880481a7 0x11c1f18d4a82b7) (w 0xe404e89a71916 0x54069803117ae 0x160426385fa82d7 0x3e407981c2843f))) (q (q (w 0x2af408442c1843e 0x2744348c35085a 0x11fc20c82c1022a 0x211c43087f10ce6) (w 0x171430e883110ce 0x1b9421882710e12 0x21b401c8aff0ba6 0xe6069816b0446)) (q (w 0x2d62069c9f11179 0x58c31a807f0822 0x215432b88be82d7 0x1aac6a543258baa) (w 0x123433781f08653 0x40a19fc0150072 0xd9419380bb086a 0x10146a3810b113a)))) (q (q (q (w 0x24940308915002e 0x1fb442c8853105e 0x66c1294103802a 0x7744e58431033e) (w 0x1f043da8229045a 0x1d6c03f86390f76 0x25c4d78127025e 0x174c39b803906ca)) (q (w 0x154c72285d50ce2 0x5401c833f0206 0x22dc4de8b58833f 0x9c03082951142) (w 0xda41bb8cfd0012 0x4bc096863908aa 0x22741b280970242 0x1ca41da85c50d86))) (q (q (w 0x27fc1e880150bae 0x11c40c2810b002a 0x11b419f8103033e 0x1d243d5419f8072) (w 0x38e2c780e284a7 0x11c44ff83d10af2 0x40c0cf8a8513ce 0x11b419f85d70e52)) (q (w 0x36a081c0150072 0x12ec1d3419f9422 0xbe40c0861704e6 0x1654143857a868b) (w 0x7fc21683450606 0x35cc63284311046 0x1fb442c8851124a 0x1b9434a85c9109a))))) (q (q (q (q (w 0x175c39486f90ba6 0x1064079859c869f 0xba41758195033a 0x319414f84810096) (w 0x1ee43dd87a50f6a 0x175c4a485d30d2a 0x15f21b1c99904b6 0x1ca44ff83d101c6)) (q (w 0xd8a071c0150bae 0xd3c12d80e308e2 0x67c138870908da 0x1152071c0390206) (w 0x54090812711f2 0xd3e6a4810a8207 0xd8e00a833100c1 0x58a199c0150665))) (q (q (w 0x10342088377811a 0x3e41ac82e90c1e 0x30dc13182370476 0x42c6a583331086) (w 0x203445080d3016a 0x1b9445e8859115e 0x1b54361861d0ba6 0x9521c5c4f90b8a)) (q (w 0xa0438c842d0862 0x21541dc884d0ba6 0x38c1c584f90b92 0x352a1cec03910a2) (w 0x19340b541a5834a 0xd8c085894b074f 0x174c34a8061002e 0x175433885c50c3a)))) (q (q (q (w 0xa321ddc0151132 0xbac0ca8a81025e 0x31940258ba90f1e 0xeec04a883f0e62) (w 0x201444c88ab034a 0x18742e986e50d2a 0xe42eb89490b8a 0x6961b181a4879f)) (q (w 0x8ec07c82e91a5d 0x98c632829f046e 0x1ffc41d825b1ae6 0x25242e986951122) (w 0x50c0e742638bae 0x42c0d28263039f 0x13e42e483cf13e2 0x1c6437280e30716))) (q (q (w 0x69601c839d0ba6 0x24541c5c3630215 0x352a1cec85903e6 0x34c085833300aa) (w 0xeec7074055915e 0x2bfa199c055073a 0xccc4f8810b06c6 0x156071803900aa)) (q (w 0x10b411b834504d1 0x2af46b98c651046 0x2494140882f0862 0x2164429885510a2) (w 0x1b9434a884d0fda 0xa062eb86f90ba6 0x2af423382c10dc1 0x30d41fa89990832)))))) (q (q (q (q (q (w 0x22dc45e88430902 0x174c372880d115e 0x1064175828c8667 0x120402583591046) (w 0x1be445588b3107e 0xe413887090bae 0x8ec01480d4851b 0x29cc20c8abd046e)) (q (w 0x10c41dc8c35078e 0x20f441b8a85137e 0x233438485d30dca 0xa62eb86f9099a) (w 0x39401b848106e1 0x96c21282a11a96 0xa3413184cd0052 0x15404a82810666))) (q (q (w 0x1ca437c89490b92 0x69413887090bae 0x452014c03901c6 0x216c42885910a76) (w 0x1b9442687ed10b2 0xe401485d30e6e 0x174c34a81f4806f 0x35671188b080ab)) (q (w 0xd8c388806d0ef9 0x1b600a80610086 0x1b40858097074d 0x19c42e2861d114a) (w 0x1754030801701aa 0x35600a85d30d2a 0x2cd42b080730ab9 0x3542c881cd05de)))) (q (q (q (w 0x1b942a984f90862 0x1ce02a85d30e8a 0x8fc30784111501 0xbac0ce81bf0332) (w 0x96c632829f05d2 0x22c442288a51022 0x1cc02a8d731c46 0x174c34a8553006e)) (q (w 0x175c4a485c50c3a 0x151201bc0390052 0x13342c885d30e6e 0x216442a885b10a2) (w 0x1b9438c81ce80ab 0x22c446288bf0ba6 0xe402a8d3909f2 0x45201bc0370052))) (q (q (w 0x29d43a640558cf6 0xbfc00e842d0722 0x98463288230a8a 0x134c2bd80c500aa) (w 0x1be4394870918c6 0x9c434f893b0e6e 0x171439d85d30bae 0x214449285d50b22)) (q (w 0x1fb442c885310b6 0x1b44584055909a 0x1c34114853680db 0xd9404b84110c72) (w 0x315c478837f00e7 0x5c036810b1bca 0x1204408855300c2 0x9c438488b11172))))) (q (q (q (q (w 0x3cc31b406d802a 0x15fc2bd82e905d6 0x319441185ad153a 0x1ca4036884504b6) (w 0x175c34f86870df2 0x204445c85d50902 0x15445888c5114a 0x34e401c8029006e)) (q (w 0xe4014803700aa 0x62c3e8877080db 0x1004072831e81ab 0x211412d85ad0afe) (w 0x3204539833701aa 0x231445c88bf0902 0x1be42e987371162 0xf5a06ac5d70e52))) (q (q (w 0x388c06a40e394a2 0x15403685d30d2a 0xa601b80290072 0xb142808d7911e1) (w 0x185c38a87331a7a 0x175c39482e905d6 0x7140df86ae806f 0x12041ac8c37006e)) (q (w 0x12040ee8d82806f 0x1eec3dc87a50f6a 0x29d4292855880ab 0x35600a8acc80db) (w 0x7f416882cd06d2 0xf44658419d908e 0xb142fd857f01ca 0x219442389b10592)))) (q (q (q (w 0x219c50285d70e52 0x9cc38941a5802a 0x29d41aa8b61085a 0x8140f781f58e9a) (w 0x218417381a50a42 0x9c4384886f0aa6 0x33220d2c867140a 0x9f41b18831081a)) (q (w 0x29d41aa842d1a96 0x21843f8874d084a 0x315c08585d71292 0x1c2427f805f108e) (w 0x17e43289b104e2 0x17ec03080e51301 0x17c22d80d50c7e 0x315c27f810b06d2))) (q (q (w 0x28141388709108e 0x1eba02fc01510ce 0xb440ce812708e2 0xfb42e740d5908e) (w 0x21bc423812708ce 0x97c0ec419d88b6 0xc5440c8163003e 0x1c4c35d819d0bf6)) (q (w 0x3540fa8abd0a6e 0x21840d2805f0a42 0x18742a9886d108e 0x1c242ea861f0b8a) (w 0x219c01c8a0504e2 0x17e014886f067e 0x219443681cf10d1 0x17c2e987190dca))))))) (q (q (q (q (q (q (w 0x35601484f90072 0x48409380710f5d 0x1c242eb8729108e 0x20c2038c01504e2) (w 0x42c1b1842d0212 0x2f5c5fc8c350862 0x1b9442388610fe2 0x1c64138870900da)) (q (w 0x21a426680530ba6 0x58c2eb86f910ca 0x21bc502886700e2 0x17c06a85c50c3a) (w 0x17e01c802910da 0xb0400b87611061 0x4bc09681150386 0x21b442388610fe2))) (q (q (w 0xa42e986e500be 0x1512036c0150072 0x118422e82f50722 0x1fc408b855d123a) (w 0x1d1439b8591108e 0x97c0e140d58ba6 0x7541b38115011a 0x7c06a85210a32)) (q (w 0x123403685fb02c6 0x219442388610fe2 0x174c372886d00be 0xe401485c50c3a) (w 0x1cdc1fc406d8a8e 0xe443288690ba6 0xa4436805f0b22 0x1edc3a3406d80da)))) (q (q (q (w 0x32c2084c12f058e 0x5c08485fb01ca 0x1fc406a80610a52 0xf44423886510c2) (w 0x134c43389cf002a 0x1cec43285d70df2 0x164403684b9140a 0xa4423886d00be)) (q (w 0x152c08540298072 0x540a6806080bf 0x122c339891480db 0x2164014806d01b6) (w 0x35601c85d30d2a 0x5448a849d0d55 0x174c37280d510aa 0x22ba06ac02910b6))) (q (q (w 0x4262e286c319fe 0x4240cec1850215 0x1b0c1b487528213 0x352c08488bd0b8a) (w 0x1f041b484710d56 0x48445788c50206 0x122a081c015024e 0x1b457f867301b6)) (q (w 0xa401c85d30d2a 0x51c4ae88c680db 0x16a43b8814d0916 0x541f186ab08d6) (w 0x1b43e181210316 0x48406a8103024e 0x1ef2036c0390052 0x1aac30d845b186a))))) (q (q (q (q (w 0x542e986e507c6 0x354081812715fe 0x1b401c80290242 0x8ac03181548213) (w 0x41c0dc895102ce 0xf8c35588410b16 0x62c3b8814d0efa 0x18e00a88bf0396)) (q (w 0x51e396815f0079 0x1b408480630f85 0x35409381030ba6 0x18e09080290072) (w 0x210400a811100c1 0xad41358c8c80db 0x8dc22f40d597e2 0x40e61b808d0476))) (q (q (w 0x174c34a8c691295 0x5402183d28213 0x44413582ae8223 0x42c2a780150086) (w 0x1f42fd80e50212 0x10e2e2861d02c6 0x546a383650215 0x44635c85fa8213)) (q (w 0x42c19d80d504ed 0x10c45780d30f3e 0x58c07285d70df2 0x17ec07785c50c3a) (w 0x2141b587528087 0x22dc45e808d0386 0x34e450880d115e 0x541ad841502f5)))) (q (q (q (w 0x10c21280d281ab 0x18740b1801f0d86 0x4446a580f50b8a 0x2bfa021c5fb0212) (w 0x17ec07280d39082 0xa401c80428213 0x61c421404380c6 0x39401480d301ca)) (q (w 0x10e03180430bf6 0x2682031c0150b41 0x116c49940d38ce6 0x5c0e14111986a) (w 0x55600a8061022a 0x216204dc09b0215 0x28dc274406d80da 0xf402e80bb01f6))) (q (q (w 0x51e2e98695028e 0xe4014806d1229 0x22c5b28c3680db 0x5ee2e9869518c6) (w 0xebc1bd805d0239 0x157208ec0fb13c6 0x1b20c3c499092e 0x13da036c0431a72)) (q (w 0x6962d685810182 0x1fb42e48477028a 0x28ac1fd80e5105e 0xe41f188410d56) (w 0x48403680290086 0x1ae42fd8915002a 0x10c69c89150052 0x1b64b181628087)))))) (q (q (q (q (q (w 0x4540aa82c11061 0x1aac57f415590de 0x1ebc0aa801508e2 0x484093812f025a) (w 0x1b9442388610fe2 0xa443681090ba6 0x952014c0390086 0x161a01cc3210702)) (q (w 0x32540d9822700fa 0x6c403c892901ca 0x121c49440438a9a 0x34c41e940438086) (w 0x154433781b1090e 0x119a03cc2b3002a 0x50a084c6e10eb6 0x8ec18b4155845e))) (q (q (w 0xd5c4f98b208397 0x766352829306a2 0x2f720f7c09304d9 0x4c20fac2b70566) (w 0x5920fecd4b0846 0x261437688fd1982 0x48a102c0150dca 0x33341204123836a)) (q (w 0x153442a81490216 0x2c92115c09d0052 0x33942af83370996 0x8cc46d86c50e46) (w 0x8be00a8b090216 0x165c11dc8db0e45 0x121c117423f8466 0x2744dc88550456)))) (q (q (q (w 0x8ac15c884a8457 0x218c5ee422b8052 0x42a117c489056e 0x14fc42d8183047e) (w 0x26e4115822f10a6 0x8ae014809d10aa 0x1d4113816903a5 0x394132890902ba)) (q (w 0x35a410e84b70d4e 0xec46e983b90102 0x2c2408580970572 0xa4273849b0a12) (w 0x31a40094075802a 0x342415988d30d2a 0x87425b86a701ca 0x25c03a804707ca))) (q (q (w 0x88c15b8b090216 0x1d600a8029013a 0x74e5e1806d0f79 0xee4009422f88e2) (w 0x90625e82ca847f 0x87412087790989 0x1d4159823f008e 0x25c1118487056e)) (q (w 0x2740148b090216 0x14740514075802a 0x57457d860a847f 0x54273823f0146) (w 0x25c0d9810a847f 0x8fe2a6823f00fa 0xdd44ea8b4508a9 0x20411f83470f2a))))) (q (q (q (q (w 0x16ca11fc0150a9a 0x116c28e8c35065a 0x8cc11d855e8483 0x8ec65d810a8477) (w 0xa4265823f0772 0x1bbc04c81b2847f 0x2662a683311252 0xd045a882ab1815)) (q (w 0x28c2c180150a3a 0x264051c10b012e 0x374c1dc80810dde 0x26402142558246) (w 0x48c04086ef0146 0xb2c03e80468087 0x6c449489930366 0x9f2023c0150a9a))) (q (q (w 0xdf41b783f513ea 0x33941d5847d06a2 0x1e5436286ed009e 0x18c24a83e511b6) (w 0x42c04b82330476 0x48c12a8043008e 0x13e403a809d047e 0x1f417b40438a9a)) (q (w 0x4ec28e87f708a2 0x161407287bd044e 0x1bbc35382ef00d6 0x139c25180811312) (w 0x11e00a81b10aa2 0x1b1420b88fd0d41 0x1ae00a83b9075a 0x1f44ca82f70d95)))) (q (q (q (w 0xb2c023824100d6 0x6c419885ab066e 0xa427384870aa2 0x14740e94047802a) (w 0x9940da86a680d7 0x132204cc0810c16 0x57404c40a38596 0xa4273806b03a6)) (q (w 0x10c023810b012e 0x1ae115809d00ea 0x42c03583b90475 0x27411584cb008e) (w 0x129a023c04300ea 0x13c0f58d0911a6 0x226445f80990f36 0xcdc592406b900a))) (q (q (w 0x8cc46d86c519ca 0x42c15c806b0772 0x11c00a84871252 0x8ac01480750086) (w 0xae43cd4043813a 0x22740a980cd008f 0x18740a4810b012e 0xa46a585c50d86)) (q (w 0x1d615c8df280d7 0x1ae021809d00d5 0x1a4c20580790bf1 0x172403a83b90286) (w 0x1d66a585d30e32 0x73407d83610109 0x201444c88bf0486 0xdac1c3850480f3)))))))) (q (q (q (q (q (q (q (w 0xbbc16482691172 0x30d40a1841f0846 0x1a5403a80790c06 0x49c2e987190dca) (w 0x1c240358d4b038e 0x8ac014804304e2 0x14fc0144043813a 0x5409d837280d7)) (q (w 0x42c4f8832480eb 0x10c04e806b0306 0x126c2758e488087 0x13fc1448ae880d7) (w 0xf441b485790afe 0x2494035845308aa 0xfec36c89e110a6 0x175c39487ed0aa6))) (q (q (w 0x21204cc0150b92 0x352c67f80fb0ed6 0x89c11682290132 0x1d6c09080bb0ece) (w 0xd9444e84c311b6 0x21346a3810b1afe 0x171436185d50fda 0x1e2a066c01510a2)) (q (w 0x1a8c30b85030572 0x8a442d87ed109a 0x61408588db045a 0x216c0e686950baa) (w 0x1c2406685d30dca 0x1b2066c02904e2 0x152036c7b9135e 0x1c24116822905d2)))) (q (q (q (w 0x9c431c83590e92 0x154c23885d30d2a 0x12340f8810b0b92 0x33f202ac0151a8e) (w 0x48e22a8369102e 0x2274361812101ca 0x33402a85c506ca 0x546a3810b012e)) (q (w 0x11c43da808480ab 0x22a40d189ca82a7 0x54c22a83690e5a 0xe1411a82f10cba) (w 0x4bc09680fb045a 0x1be43388121024e 0x227431c875b0c3a 0x17142eb85d506ca))) (q (q (w 0x25c0f880551a96 0x123414d8d470216 0x29aa02ac015019a 0x17da0c1c01507ba) (w 0x5c0c789cb112a 0x8a403f86790d4e 0x1a5433880e5045a 0x17541b2889d0c72)) (q (w 0x2c6c08580970ba6 0x293c0c18335030a 0x334014848d1a26 0x22920d9c04300aa) (w 0x174c34a80851c46 0x58c07d8361036b 0x171430e875b0b02 0x71e2eb86f9070a))))) (q (q (q (q (w 0xe8c0da8b530385 0x171436a874d0766 0x22c20e9c08d0126 0x1a4404241eb9a72) (w 0xcec5878b530386 0x24c04681d303d6 0x171436a86c3038e 0x71e2eb86f9070a)) (q (w 0x352a0e9cb3d0e59 0x33402a81b3038e 0x7440e140558086 0x5942fd80930f6e) (w 0x249455e850301ce 0x13c529843310a6 0xcc415c87ef0f16 0x1fb4426848d1a26))) (q (q (w 0x171430e89b90e9a 0x1c240fe85d70e52 0x1b9436186d50df2 0x175c138810b07ea) (w 0x7cc3a685d30b8a 0xa442888551372 0x1b6238806c809f 0x1604072801112f9)) (q (w 0x33615b83311a26 0x5e40bb80d90435 0xacc066807d0022 0xa415b83311a26) (w 0x174c34a81a08023 0x1e6c07585f6819b 0x8cc11682291132 0xd9444e807f0c72)))) (q (q (q (w 0x4408582b9012e 0x174c2ea86950ce2 0x10c02a804f0052 0x171436184ae8023) (w 0x5de15c8db881b3 0x3ec1b088990109 0x1d6c2c0816301b2 0x1a4a0d0c5c50c3a)) (q (w 0x29404281450766 0x1a4a052c33b1132 0x2941dc81430b46 0xcec2e987190dca) (w 0x7340c38084814b 0x2340e180a505de 0xcec5a981a10126 0x1b542e987450dca))) (q (q (w 0xe140bb80a58b8a 0x446a585d70df2 0x10c0148055009e 0x1bfc0a4848a8023) (w 0x122c3a880d4809f 0xf8c61a811108b6 0x12a4027832500ab 0x440c2804307c6)) (q (w 0x13e01485d30dca 0x2c3c07a83050109 0xcec04f803c81eb 0x213442888551372) (w 0x171436185d30dca 0x27e2eb86f9070a 0x1e41b4822f08a9 0x3640b18bcf0242)))))) (q (q (q (q (q (w 0x1b0c30e85d30dca 0x11a0a4c0150b8a 0xe14455803d01de 0x3be01485d70df2) (w 0x7ac19d80f50079 0x30d40a1845b1316 0xe1404f80ef0772 0x1b0c37c804f1a96)) (q (w 0x17142eb86e50e32 0x440c280430ba6 0x150c71f404f8052 0x18a2077c01507c6) (w 0xda407285d9066e 0x541f184591082 0xb4c1778de481eb 0x122c1ad824d059e))) (q (q (w 0x5de1f180ef035e 0xcdc368836919f9 0x994346841d08de 0x5dc0d4813b0c16) (w 0x1914324868b1282 0x18c07a812102c6 0x7d404b83e307be 0xadc3d940f5802a)) (q (w 0x1794245830d0616 0x1b62a1834b00da 0x1d6c036815303a5 0xd840da80150292) (w 0x48409380fb070a 0xd9444e875b0df2 0x7d407a8d4b0bae 0xa4027810b012e)))) (q (q (q (w 0x38f2008c0110086 0x10e00a83e30a86 0x17ea027c9f11105 0x1c844f0406d834a) (w 0x48404c40f58a72 0xd9411682290eb6 0x614113810b1afe 0x2660d58767186e)) (q (w 0x4ee52d89cb0ee9 0x4ec36c806b0245 0x89c09080e507f6 0x30dc1b2889d012e) (w 0x19c42e286c30356 0x42c0f880150baa 0x1ae2468099030a 0x70c0a583b30b45))) (q (q (w 0x2d4c0c4808d0e3e 0x209453281ef0846 0x2144417833b01fa 0x174c372884d0fda) (w 0x2662e286d50c3a 0x20f419d83990359 0x91407a86ad1076 0x1ca065c54b0196)) (q (w 0x22743ad8c5701f6 0x7c40a7883d150a 0xe1406586ad0216 0x17240358d4b0132) (w 0x1c242eb86f90aa6 0x4404e848d04e2 0x7dc6a7406b8052 0xdb40ca8ca313be))))) (q (q (q (q (w 0xa144d884ff0d5e 0x15bc5ee85210996 0x152c12285670632 0x1ce36c884d040e) (w 0x2274116868305e5 0x35fc0cc866d186e 0x214c49280730216 0xcd40d58b1b0ece)) (q (w 0x16fc3f68851105e 0x12342eb86f90aa6 0x388c3be40738306 0x22e2065c5d30d2a) (w 0x229401b40f59a72 0x3d471186bf1162 0x32c12283190a42 0x154c2df83351636))) (q (q (w 0x152c24685d30d2a 0xd7401a80b08197 0x163420d807709da 0x22e201ac0150f56) (w 0x2f5445840779c46 0x1dc0ee866d0163 0x4ec36c803504b6 0x25c113812701ca)) (q (w 0x42c61b8365113a 0x174c34a81ab0196 0x2c6c03985d50ce2 0x12345278183066a) (w 0xd841bb81c2806b 0x90c0428b5301f6 0x20dc422833b039a 0x1b941c286ad1076)))) (q (q (q (w 0x171436a861d0ba6 0x352c04c85d70df2 0x1c24035803500e7 0x44014809d04e2) (w 0x28a450785d0806b 0x199419a85b10cfa 0xd40f9817280d7 0x8f4504873480ef)) (q (w 0x5442e840cb802a 0x19f434283dd0806 0x3d624d83350b62 0x3d207dcad3090d) (w 0x48e2a686650b96 0x13e00a804f107d 0x163c1e880150155 0x2ae23f857b0afe))) (q (q (w 0x2043de80750ddd 0x40c1b0816280eb 0x4ee2e2861d03de 0x1b1c00283d90769) (w 0x119c36d86e10276 0x1d40aa8c3507ea 0x172c24d850906f2 0x10142e4855116da)) (q (w 0x2ac4cc85d30dca 0x162eb872904b6 0x8bc03f8b3d007d 0x8cc090812f025a) (w 0x42c61b8365012e 0x19c420284a3000a 0x2ac09180150baa 0x175c394804f04b6))))))) (q (q (q (q (q (q (w 0xa401a801100ee 0x352c0578296800b 0xa41a4884a807f 0x352c01f80fd0096) (w 0x160088029000a 0x1b345e984a51631 0x9a4410842b161e 0x30dc3a482e905d6)) (q (w 0x28a41a6858f06b2 0x153c3328b69066a 0x1a5424685c909f2 0x1ca42e286c30e32) (w 0x20dc41d84050bae 0x116c62783930fd2 0x174c372883f186a 0x27ac1e88ab0807f))) (q (q (w 0x87a027c01514d6 0xa3c03ac43901ce 0x2af420c804f069a 0xfd401f883d150a) (w 0x20fc4f88c350216 0x16fc41b882f0fd2 0x175c39485d30dca 0x3b4036403f880a)) (q (w 0xd6461b878b0532 0x1ac1a68bdd057a 0x313c3f6884d0a9e 0x1b9442a8c3508b6) (w 0x2d72035c0290ba6 0xa3c13484390736 0x249455e804f069a 0x42c1fa806b10a6)))) (q (q (q (w 0x21540f981ef186a 0x17242df884d0fda 0x171430e85d30dca 0xfc20285d70e52) (w 0x1424682710e12 0x1ae0148011006a 0x1bbc66483431559 0x542eb89490102)) (q (w 0xfd43ad826880ef 0x1dc0aa8c350206 0x7bc4cc85d30dca 0x1de1a685c50c3a) (w 0x175c4a4816f1751 0x199403b80f48157 0xa42e4854f14a6 0x2be5d08ba880ef))) (q (q (w 0x175c4a48c370466 0x4ec1fa810881eb 0x1b940aa8c350206 0x18740f789990ba6) (w 0xdc45941098b8a 0x1dc08488ab1132 0x17242df80f50216 0xa424682710e12)) (q (w 0x2b245af85e080ef 0x15ec2bf858f07a2 0x1ac055807681eb 0x9c43848035007e) (w 0xfe01480050022 0xafc41d87e90149 0x1401f8d4b0132 0x3ea002c0350022))))) (q (q (q (q (w 0x37340bc403f802a 0x28c411281ed0a2a 0x105c537841300fa 0x1ae00a848700c6) (w 0x30d41ab845d0005 0x181410288a30a5e 0xbbc04b823b0466 0x14741e6807a8007)) (q (w 0x41c2298a2b009a 0x18c20b807d0192 0x54529879507ca 0x114c1f287ea809b) (w 0x192c28e827902ba 0x172c5b78b6d009a 0xc0858551007e 0x20fc62e80cb0eca))) (q (q (w 0xd42df882f108a 0xa400884a3000a 0xf940be4003802a 0x121c2a6806b0e4a) (w 0x1eb422d8227185e 0x207c61a8c370216 0x216c42a81f30ece 0x6ac24385d30dca)) (q (w 0x394025403f802a 0x15fc1e88015082e 0x11fc2eb872904b6 0xd5c26e403f807e) (w 0x1c0c0268853158a 0x2dbc5b681d90b96 0x30d4085845d0aa2 0x7cc3b381cd0396)))) (q (q (q (w 0x213442d88551372 0x1b9434a84a30b7e 0x171436185d30e32 0x6ac01a8005007e) (w 0x2852026c0030052 0x22fc28e81fb05de 0x2044084406b8f7a 0x172c03580779a72)) (q (w 0x422035c9990a9a 0x1ee2e986951c46 0x5d440186511021 0x33403d809982e2) (w 0xc01f804d00d6 0xe0148035000a 0x317412181cd01ad 0x20dc41787e9108a))) (q (q (w 0x171436185d30dca 0x215440f806c807f 0x13607e87ed10b6 0xc6a5803f0d5a) (w 0xe00280350022 0x171c1a6818309e5 0x216c42a81cb186a 0x1b9434a884d0fda)) (q (w 0x1dc066406b8ba6 0xc039815700d6 0x440148035000a 0x1da422d85308007) (w 0x28ac090894d0192 0x39447285770e36 0x541f188410ea2 0x50c081406b9372)))))) (q (q (q (q (q (w 0x7bc06680630132 0x174c2e287190c3a 0x1ac244853f07c6 0x440288673013a) (w 0x94a035c0290006 0x14fc01f407388e2 0x5c4033403f9a96 0x13403c81430206)) (q (w 0x3f42fd85810126 0x14fc2e987190dca 0x1ac6a5809d007e 0xfe01480030022) (w 0x1bfc3a083e90921 0x2112026c82f00e6 0x1a54417804d1c46 0xf4016848b0ba6))) (q (q (w 0x20ec3f480511a96 0x33f424d8b3c805b 0x13600a83370682 0x1bfc3a083e904f5) (w 0x15ec1f983d880cf 0x3f401e406b8afe 0x1c364806a807b 0xf04240817103c2)) (q (w 0x29942eb872904b6 0x3e407985c50c3a 0xda443d40738bf6 0xefc01c874c80ef) (w 0x15c0fc81e48073 0x1c5c1e080f302e2 0x5d400d4079803e 0x1e603c81628037)))) (q (q (q (w 0x30d422d809f0651 0x48442a85d30dca 0x94408c407b802a 0x1604152809104ba) (w 0x20ba048c5d71292 0x2b72049c48b01a6 0x222c02d81f7034e 0x3cc07c815f0cda)) (q (w 0x174c38c803880b7 0x58c02e8bcc8073 0x43c347408d811a 0xcec0a189d08133) (w 0x108c20f83b9186a 0x29600a8e3c813f 0x387c21180230295 0x163c1e880a51a96))) (q (q (w 0x106455e857b0afe 0x1f7412d8c35134a 0x1f543e287cd0fb2 0x1ca42e2893b0d86) (w 0x29613887090bae 0x62204cc09918ad 0x297400d80ff0706 0x66419d8dc503b6)) (q (w 0x1be42ea868709f2 0x10462240ab8bae 0x352c35586d10382 0x10941ca814d08b6) (w 0x32600a87e10e9a 0x3d2065c8130e99 0x331c47840cd802a 0x175c394857f07a2))))) (q (q (q (q (w 0x5422a40d3802a 0x3d600a845881af 0x288a07dc015089d 0x5454c4103802a) (w 0x42600a8c06820f 0x18aa087c0151965 0x540304123802a 0x4b600a81b880c3)) (q (w 0x105209dc0150c35 0x544874143802a 0x52e00a8cae8293 0xfaa0a8c0150ec1) (w 0x543464153802a 0x55e00a892282ab 0x29ba0aec0150c8d 0x5412c415f802a))) (q (q (w 0x5de00a84b282eb 0xdc200ac01501a1 0x269412d8cc901ca 0x1ca437c85d50d0e) (w 0x365c34740d18bae 0x26944e48b8482fb 0x42a0c2c7cd0fb2 0x6c4085418783d2)) (q (w 0x69610b810a8343 0x1e9a0d4c6eb0215 0x30a408541b1840e 0x6d65f8810a8367) (w 0x42a0dccc090215 0x81c01d41c18b0a 0x71e214810a8077 0x17ca0e8c2071055)))) (q (q (q (w 0x92408541d3840e 0x76e3aa810a83b3 0x42a054c0a90215 0xa9c08541e186be) (w 0x416082810a83cb 0x602085c3310215 0xe413982370516 0xc5c0e5854518ca)) (q (w 0x1a5439b842d0862 0x1f3c3ea87c50ba6 0x1f8427c87dd099a 0xe62e480290fb2) (w 0xe4014819f0f9d 0xa43e687cf1552 0x44404f802a8073 0x211c6758864833f))) (q (q (w 0x15ea0f4c5d50d0e 0x7a20f5c4990926 0x2bc42a41e993e2 0x1754343829b03d2) (w 0x211c0558864815f 0x27c40be88aa8157 0x11fc021802b0156 0x1be414d80af0496)) (q (w 0xe601c82190bae 0x10e42380030f99 0x23422e82c107fd 0x1f3c055c1cd186a) (w 0x1fc4432886910de 0x174c372803909f2 0x171436185d511fa 0x96c2eb872903d6))))))))) (q (q (q (q (q (q (q (q (w 0x104403c40af8086 0x7fc17480f90c1e 0x23f41ac8c370096 0x175c39481eb0baa) (w 0xc3f1404b84b6 0xe405780799a72 0x17ac3f140af8086 0x444015417d8fba)) (q (w 0x187449d807b14ca 0x216c42a87cd078a 0x1ee057829b0072 0x1b9447e86c30155) (w 0x1f3c2e985d50b8a 0x2184432886910de 0x2ae01c84f90fe2 0x13e4458819f117d))) (q (q (w 0x1b0c2e987190dca 0x1a5414d8e230b8a 0x2ac05780390ba6 0xd43e6403980f6) (w 0x60c19a4035908e 0xab4437407b949e 0x22c2055c7f10f9e 0x1be41c287e3007a)) (q (w 0x6bc01c403d8bae 0x5bc06740398446 0x2ea417582e9037e 0x17543438359186e) (w 0x96c2eb872903d6 0x187c12b8310815f 0x33e177869f0d0e 0x1af414783511641)))) (q (q (q (w 0x23f404682c08223 0x60e2e286c30baa 0x3420cfc03f108d 0x25b43ee802b099a) (w 0xa43f087d90f9a 0xea2068c0390536 0x2943ed41bf8656 0x1ca052c0d10072)) (q (w 0x21944338a0500e2 0x10c05280030072 0x60c0718c3480e7 0x21a43e788670a46) (w 0x1b943f8886510de 0x1cc03c85d30e32 0x1ca4021825b03d6 0x22a2039c0390bae))) (q (q (w 0x1b9445988b7039e 0x22aa03cc5d30e32 0x33ac05840a5816e 0x239a058c25b03ba) (w 0x128c05740b7866e 0x1ce0b9807281a3 0x11c42f2858f02e9 0x49c43782e70f5e)) (q (w 0x6340ee895510ae 0x21a443387cf04b6 0x1cc42387f110c2 0x1cc4f880e38072) (w 0x49c00287dc824f 0x7cc071400581c6 0x9bc459412780e6 0x7ac4f88805117e))))) (q (q (q (q (w 0x14093825b02fa 0xe403985d70e52 0xa43e6400581c6 0x19c1488ad480e7) (w 0x1401c829b0e82 0x19c0cf848a80cf 0x38e3e6803900e6 0x49e2fa83f70b3d)) (q (w 0x741e183571589 0xbec4fc8733024e 0x1fb403985bf06b2 0x1a540e58847109a) (w 0x216c42380050ba6 0xe4429885501c6 0x24ec24e85ae81c7 0x1c74302869d0a42))) (q (q (w 0x116c29086e8824f 0x49c17382830f7e 0x5d601487ce824f 0xa401c8deb0191) (w 0x269c06540c9800a 0x67e0648005031b 0xe4033803f0915 0x32a0cfc19f0192)) (q (w 0x19c245819f03c2 0x19e06480050072 0x49e3e781270fb9 0x19c0648005033e) (w 0x11741ab828e80cf 0x30d456381cd0306 0x21a443087f101c6 0x1c64372886f10ce)))) (q (q (q (w 0x1f3c01c80670ba6 0x19cc01e802a8193 0x19c002803d8536 0x38c71180390916) (w 0xfc2e986950192 0x34e403387e30192 0x402002c0c901c6 0xbac3078633084a)) (q (w 0xa7c012802906b2 0x96c2d685d50d0e 0x6542bf80bf00cf 0xe3c3ec85950902) (w 0x16b43ea87c50fb6 0x1a1c14f85d70e52 0xa43f080390baa 0x10d4039825b02ea))) (q (q (w 0x1f84039817501a2 0x47c01540738052 0xbb421282270f46 0x1f8414d8359186e) (w 0x17c0ba80290f9a 0x19a02fc073000a 0x255466480bb086a 0x1a1c3ea87c50fc2)) (q (w 0x1f341ac82e90baa 0xa43ed8c37045a 0x19e0ba805f0072 0x19b40b3807d0165) (w 0x1b643ec83950092 0x19c239809d0ff2 0x1d743d182e7044e 0x17fc3a48359186e)))))) (q (q (q (q (q (w 0x1f340ee87e102ea 0x17c3ed85d30d2a 0x12601c8029000a 0x137a02fc2510605) (w 0x6740024067950e 0x7fc116805e80e7 0x1a1c1ac8c37053e 0x8a4480405f8baa)) (q (w 0xbe450c40b383ae 0x24941ac8c3700be 0x16fc2e480050aa6 0x1be40cc884d0fda) (w 0x175433880b30bae 0x214c42388510092 0x150c017405f8072 0xa6c245805f005f))) (q (q (w 0xea02fc0490072 0x13842a484c10392 0xec24388ea8077 0x1cc02f803b89c2) (w 0x12400280390536 0x65401b804a80bf 0x1a1c5d480af02de 0x7ac13887090baa)) (q (w 0xde2eb872904b6 0x28140ee81990131 0x1be43f8886710ca 0x96c0f582710e12) (w 0x1592025c5d70e52 0x65c174820d02d6 0x1a545d48359186e 0x1a1c47e86710ba6)))) (q (q (q (w 0x1ca412d81eb0baa 0x14039804b0bae 0xe42e4804900be 0xe414d848b005e) (w 0xa6c039803b0092 0xbe02480050072 0xee4368e0b0971 0x175c39480290309)) (q (w 0x12024c039005e 0x3941894035806a 0x96c14d8cc9153a 0x28143e7857f07a2) (w 0x1ca412d85d50d0e 0xdc3f1405f8bae 0x17c2e986951c46 0x1401a85bf0aa6))) (q (q (w 0xd60248039005e 0x319461b82fb1431 0x175c37c85d30d2a 0x66402fc0b3006f) (w 0x211c492885110b6 0x154c3f6884d10a6 0xbc2ea8671000a 0x173462b40738072)) (q (w 0x12e4502804b10ae 0x96c138870910ce 0x2c406788b88097 0x16fc01a80730096) (w 0xbc2ea86870092 0x51c01540358072 0xa6c04985fb0ce6 0x1fb401a80390916))))) (q (q (q (q (w 0xbc42d8851108e 0x8b451a40498f9a 0x30dc14f82a305f6 0x1a1c2e9869518ca) (w 0x2ac015404b8baa 0x122c14d88610ce6 0x12401c802f006a 0x122c017803c80e7)) (q (w 0x1a5471180350072 0x27403980490ba6 0xcbc0df4005800a 0x20c400187ca805f) (w 0xfc0164035800a 0x1441887cb0052 0xcdc4738d4a8073 0x74404380d901ca))) (q (q (w 0x269c01ecbd70f9e 0x12610c803f90d2 0x12400889f10fb9 0x4b2039c0350432) (w 0x5f2049c7e1029a 0x1f344c18093024e 0x1cc01c80490022 0xae43c640498432)) (q (w 0x17ec0b1801f0552 0xa443087f100e2 0x4c403a83d680e3 0x1c4437852314a2) (w 0x1be455e83f5011a 0x187436186d50e12 0x1c6413885d70e9a 0x28142e985c50dca)))) (q (q (q (w 0x21843f8803110ca 0x16fc4d3886710d2 0x269c01e87cf0052 0x124021803510d2) (w 0x4141c58d4a807b 0xa3a038c7e112da 0x2af4027834d13de 0x1f543e287d9134a)) (q (w 0x174c34a87db0fba 0x2e240e3407387ea 0x68405181c118b6 0x1c9c113807302b2) (w 0x9c43a68c370e12 0x121c03887dd0772 0xf400880430216 0x1e02021c049006a))) (q (q (w 0x10c6a584270572 0x121c01e801100e2 0x1f744f880350092 0xd601a803d0022) (w 0xf5c6a58469043d 0x24ec460835700aa 0x17143a68ac50d86 0x21a443087f1108e)) (q (w 0x21bc24589a710ce 0xd401c80490022 0xa40088031031a 0x2102018c0350072) (w 0x352c3f08435198a 0xd401c87e1084a 0x32c554403d8062 0x1f3c01e87dd0772))))))) (q (q (q (q (q (q (w 0xc601a80310f9a 0xd401c8011007d 0xc6018848f0062 0x3201ac36902b9) (w 0x1f5a01cc2b1056a 0x1401487cb0562 0xfe04e8030807b 0xa6014803d0729)) (q (w 0xb201ec19d0061 0xe00280110006 0x1400182b91061 0x4bc15440058052) (w 0x7441b2875b01d6 0x2f5c43087f1108e 0xf400180050f1a 0x159401840038052))) (q (q (w 0x1f3c3e68aa90052 0x73428140038006 0xe01f8002800b 0xa008c27316c9) (w 0x5b42dc40298586 0xc184869b08e2 0xdfc17c8ae8805b 0x26c463282fd11e2)) (q (w 0x1ef445980a51046 0x20fc40288ab117a 0x177c37d85d30d2a 0xe9404484ba8063) (w 0x14c218803d986a 0x1f3c50282cd0f5e 0x20c43f8886110d2 0x23f42e986e510da)))) (q (q (q (w 0xfe2ef86fb0baa 0x34c126873f05bd 0x30d2021c0030902 0x319421880498532) (w 0x22bc44887b91ae6 0x4241e883b50086 0x1ca42e986e50d2a 0xb6418340438bae)) (q (w 0x75401680310086 0xb401f80030b92 0xb62e4807903aa 0x11c409d89fd0bd1) (w 0x4f418481770d36 0x1246b940318006 0x61c10c802c8087 0x19a40f1402d8006))) (q (q (w 0x18c42ac84bb0406 0x23421884cd186a 0x21944d3803f0f5e 0x21b443088690f9e) (w 0x23f42e987190dca 0xa42ef89410baa 0x1fd439f87a8807f 0x13345e980030a42)) (q (w 0x3232024c5d30e32 0x116c0d98421182e 0x2a0461a81e50ef6 0x2a43f08121027e) (w 0x10c63240538006 0x1243ff88910f72 0x1b9434a80530862 0x310c2ea88fd0ba6))))) (q (q (q (q (w 0x10b41a240438006 0x3194411843105fa 0x22ac45e87bd014a 0x10c41f88051132) (w 0x1bec2e986e50d2a 0x172403c803f0bbe 0x86401680031886 0x22bc28d88c4805b)) (q (w 0x22e41ea85728087 0x1262e98737116e 0x21143f188110079 0x146c4788a73092e) (w 0x174c37284811362 0x177c37d85d511fa 0x207c458403d8862 0xe840444053807a))) (q (q (w 0x29408a80b911e2 0x201444c87dd117e 0x174c3728053107e 0x22f2029c5d511fa) (w 0xa7406940718086 0x22c424089bf00da 0x177c37d88450fc6 0x72c00e406d8052)) (q (w 0x14b408d88651122 0x1a54218806d0a36 0x1cea036c5d30e8a 0xed403680a50f3a) (w 0x135c09e810907a2 0x1c42eb872900a6 0x7540c380030092 0x319411040538006)))) (q (q (q (w 0x72c04689de80db 0xc0458987e3007a 0x135c01f81eb05fa 0x1ea409e824d050a) (w 0x1b417382e105ba 0x175447e85d30d2a 0x175c39485df1282 0xc014804900a6)) (q (w 0x4f440f84d6807b 0x14c01e80a9118a 0x4f4538403d8006 0x3c4348c6511f6) (w 0x1a540168053007a 0xb600182190ba6 0xf628d881f0f71 0x17ec203840d0e5d))) (q (q (w 0x35c07d812107a2 0x116c1fa88f106d2 0x22c461a808d0902 0x174c37288451022) (w 0x177c4a085d511fa 0xf401fc5d70e52 0x6a44cf8108807b 0x1260018b6705ca)) (q (w 0x2141cd80211a01 0x1ee42928a65104a 0x14144a7883b1122 0x175434388fd10f6) (w 0x8601585df0e16 0x3c455807702ad 0x146c3f1400f8006 0xa029c7dd0fb2)))))) (q (q (q (q (q (w 0x13ec001406d84ce 0x1ce0a0800280e3 0xa03ac13f0005 0xb6c0014077827a) (w 0x24e16b80028113 0xa04cc2dd0005 0xb8c00140a385c2 0x2ae16f80028153)) (q (w 0xa057c3090005 0xa40f340b185ca 0x32601482608167 0xa065c0290265) (w 0x61c00140cf84ea 0x38e16a800281a3 0x253207dc2d90005 0xa449a41018052))) (q (q (w 0x42e2e18002820b 0xa08dc6f70005 0x1ad40014107820e 0x4be0d88002823f) (w 0xa099c0290711 0x310c001413b988e 0x4fe4dd8002827b 0xa0a0c6210005)) (q (w 0xa468f410f821e 0x55e01484e8829b 0xa0a5c14b0005 0x1d2c00141598f52) (w 0x5ae0ec800282cf 0xa0b6c55b0005 0x1a6c001417583b6 0x60e32c800282fb)))) (q (q (q (w 0xa0c2c8fb0005 0xa43034187905a 0x65630a8002831b 0xa0bbc1770005) (w 0x91c00140838106 0x5600a8002833f 0x1d7a034c0690005 0x155c00141a18052)) (q (w 0x51e01481468007 0x184202dc02900b5 0xa402541a98052 0xe5c15e81688053) (w 0xc3c0be81a5008a 0x26c6278421043a 0x116068816d02f2 0x171c0a5833909b1))) (q (q (w 0x11445c80b90f76 0x221c22d81ab0eea 0x72c05a8c350772 0x200c3ed88a9112a) (w 0x1b9434a88671166 0x1b542ef89410ba6 0x12e01682190b8a 0x2bc0bb84710141)) (q (w 0x126c2ee84f08143 0x316a055c0d70156 0x17ec2f380e50886 0x9fc055812101f6) (w 0x572055c13b032a 0x4ec18780ab093a 0x26c4478852106d2 0x7542e986e50902))))) (q (q (q (q (w 0x11401a8020815f 0x116c61b823d0ee6 0x1b940578865186a 0xbc02581d50ba6) (w 0x8601680a10432 0xda42f380fb01ad 0x26c422d88f10a42 0x843ec8c350902)) (q (w 0x12c0ea85d30dca 0xac56b800e8043 0xda409d830f0156 0x2944d888f10a42) (w 0x23f441f88ab0fba 0x86401081d50baa 0x52a007c04b005a 0x141461a836908b6))) (q (q (w 0x1b9401e803f0a46 0x862ef870b0ba6 0x9743a681570c19 0x1dc0a580d308b6) (w 0x175447e81ef028a 0x4a4478836d06d2 0x201443488bf014a 0x174c34a8021107e)) (q (w 0x864025800f00a6 0x3e0ea802d0b7e 0x118c07981c30221 0x7bc04685fb07ea) (w 0x1240908c350772 0x200c3ed88950f76 0x174c372883d1166 0x177c4a085d511fa)))) (q (q (q (w 0xa74066402f827a 0x30d41d2845b035a 0x174c372848111e2 0x23f40b185d70e52) (w 0x12409085fb0baa 0x6cc15d8ce8806b 0xd4371831d0f2e 0x1cc2ea88fd01da)) (q (w 0x12409085fb00ea 0x239c1a1804e806b 0x1ca401a8a850fd6 0x39403a80730bae) (w 0xd602481210bf6 0x265c211841f0261 0x1bec4a085d30dca 0x17ec2e286d50bbe))) (q (q (w 0x15546a789a6807b 0x1c6429381f703f2 0x2a142bf403f8ba6 0x11607980bd017e) (w 0xfe02b803f0265 0xbc01e802b006a 0x175447e8163003e 0x12409085fb008a)) (q (w 0x13a017c5d70e52 0x3b4015879b0292 0x20fc05286ef14ca 0x175447e85fb005e) (w 0x1cc09085d70e52 0x802017c04900ea 0x56400682e70366 0x1b7c61a845b189e)))))))) (q (q (q (q (w 0x1cc03a802f0fba 0x362e986e50092 0xbe45c881f0f75 0x16fc017803f0041) (w 0x58c00f8077001a 0x17ec02285d511fa 0x175c39480490242 0x22fc6df87bc803f)) (q (w 0x7c0dd402190d2 0x3402480770042 0x3610c802d001e 0x3e12780890255) (w 0x25c44b680fd0065 0x344007801f8056 0x8610c848b001a 0x150c3a080e30a81))) (q (q (w 0xce04f88a8805b 0xcc29183a50a09 0xf440c48d9718fa 0x299441281210212) (w 0x174c38c86e501fa 0x1c2c4a085d511fa 0x108c00e40338bbe 0x20fc4228359186a)) (q (w 0xd641887e9106e 0xd6461a84cf0039 0x1f643f185890f9e 0xcc3ee87c50faa) (w 0x174c38c86e5006a 0x344007802b03aa 0xb408f830f037a 0x3410c80210916)))) (q (q (q (w 0x1a240af874e803b 0x152010c3e307ce 0x1a41f385d30dca 0x47c3d0402d8916) (w 0x122c016801f0067 0xd3a00fc00d0432 0x17b40a1402d80fa 0x1d5c1f180210b7a)) (q (w 0xaf42b440218d12 0x4ac42080090226 0x1cc3a88070806b 0x93c3448021006a) (w 0x3410c848b07ce 0x29940dd400d803e 0x209401682a48043 0xb634388fd01fa))) (q (q (w 0x414433813510d1 0xb9c1138a030f92 0xb41ac8830807b 0xb9c126803d1892) (w 0x20c2016c0a30162 0x1dc01088451b82 0x1a54015802d0242 0x342ea88fd0ba6)) (q (w 0x3610c801d003e 0x15fc15a848111ad 0x6e41e8824d0282 0x2c06881530212) (w 0x762eb8729025a 0x1e400e80fb060d 0x1f8b92 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,139100503212171),(2,1837662170403078169),(3,1805962143481282566),(6,131956831862830),(7,8634094158220832620658),(8,2028448957264014182868043046445090),(9,131953476305008),(10,12282126450),(12,391843406701387790),(13,4206335084793312657414),(14,41210936227062726833384107223425048622),(15,5132063720527541454907782179217454),(17,517972787932028935),(20,2535583481010959684515216002170914),(21,14362787926),(23,1135035759427723370),(24,139104865312925),(25,139104932872306),(26,5050899412234129723407016330936434),(27,170161124152290926953622081604503369728034),(28,12282175623),(29,76171477274750962304024626),(32,14429659283),(33,623996741686690534649171370026),(34,916146359717950851494646571027),(35,1121528260892426264),(38,827020419324088794313354764319),(40,118209714733110),(45,262474420197709230964178378775),(47,27587237364549848229505221950135216052069567086626),(48,126456119214201),(49,115456304472078),(50,14315123796898967052322),(51,2434166482744992814041768730624034),(52,131955824672880),(53,111838108831314865306353682),(54,12282405043),(56,98415552807026),(58,1269907),(59,1286299),(60,9150666053128803025002),(61,76171514199764313826754675),(63,166029410197518),(64,16107331696),(65,1139511322448560263),(66,224307083665484),(67,43985163116575),(68,12013887643),(69,14942074387581001416719),(70,1504359513288073227),(72,19109822904840388723010964683852341270),(73,12685041819),(74,9150666050926558060591),(76,12617924778),(77,79724190687278),(78,1974503),(79,111234163416638180660404311),(80,16979943581),(81,12617859226),(82,8855491124144945102947),(83,123624471534807940591845410),(84,103366039781530),(86,14020088508102268690461),(88,11946770586),(89,1342130966025822218),(91,14429634631),(99,708131928826803644062587011082),(100,1378131176279400466),(101,1270030489893355530),(103,12282388594),(104,11476754478),(106,70730499366684499979059314),(108,62128245694478),(109,1441290985154633793),(110,14362787961),(111,626472622171621155551535382643),(112,1139540461721452699),(115,15089589791725851959306),(119,1139547611097391218),(120,117659959230487),(122,14094516378),(125,12684976283),(128,10537361542),(129,139103993176218),(131,14094516363),(132,128656954572938),(133,100616455241842),(135,15772303499),(138,1837662170403250276),(139,563016481593196636),(140,264949393471234821048244518918),(141,139103993348301),(142,454634856566621549222798522286246581125134),(143,136904365744242),(145,111064097464474),(147,9335174029553294499870),(150,1117024664419754118),(151,1053940179675463727),(155,21476384833),(156,11807051246232075247663),(158,16979935389),(159,1482906),(160,12282388648),(163,309519468007625213744418906139),(165,14765605021),(166,91284894117780385517895718),(167,100059182391311),(168,1117019163707097152),(169,8634040081488521805939),(170,968390481808908423),(171,1254504712646430900230),(173,11142914320168420458531),(176,1625818158386462726),(179,100616723824797),(181,131953677172782),(185,1892398),(186,11946516526),(189,2535600812171509643803119872786447),(192,14905419600110310195234),(193,100615649935474),(194,819748601005752435),(195,129204898324594),(197,138555109851260),(198,16322417255883433553510406),(201,255045873156951779398740230154),(206,1974318),(207,1139542659805020272),(208,11807294344397840605202),(209,10847144912192706764806),(211,1823976541990764550),(212,282280554353289553171869614098),(214,517972787932479526),(215,1974507),(218,824256598612434990),(219,16644751512),(220,968374537145081902),(225,1841990940500246534),(229,175929444278313),(230,23623344205),(232,4295352342),(233,623997044324487282064853745711),(245,203417369485362),(263,11142342363015744405542),(268,1925166),(273,1925351),(280,16107307038),(284,50184320121860138040179832348880232454),(295,124259243802738),(312,416),(318,1747451636638908488),(330,1751918947952836614),(340,247610978702166955280281190406),(391,12080996520),(395,21475369008),(397,16711606407),(403,58830448975883),(428,532540),(434,3154370586),(455,8634112118189757710366),(458,16644243486),(475,1824026575273435208),(478,123616354697173141394153506),(492,1522263958689046546),(493,3691298838),(497,14430134386),(518,14351814606019314769930),(546,76171477301774759091503164),(573,4362461225),(578,194621209395299),(579,15705333875),(581,15705358563),(582,15436898419),(583,16106512414),(592,1139547610761756872),(604,8634112118189757825074),(617,1612355193965133897),(619,9298276037809067155484),(621,13282160193960348811304),(641,224307083575321),(646,9664061455),(653,4612203994514123972650),(665,277331515939561726010775109666),(666,479173070429054189439613936833512196915206),(674,206716307144808),(686,1711436585663037500),(690,139104932995102),(704,2080555022),(715,111225787599529898595065903),(717,15238852603523117629471),(718,247603725516224686323537100806),(726,3691397142),(730,136904366006386),(732,76473708756678421285077107),(733,1135041810433212531),(738,428),(745,413),(746,432),(747,420),(749,126450682683407),(751,424),(765,2080587798),(772,62126769537071),(773,131950657454192),(775,14315123789751604543522),(779,15089887040847405711394),(782,3514655),(786,14361542681),(787,31133049948863736691679246),(797,3318043),(807,14499591230488700059682),(810,138548934737950),(813,3186983),(817,3186987),(822,463901001343385614),(824,3547439),(826,3186995),(831,13651153631026661179442),(834,139102651064474),(835,3547447),(839,13208332681418425950255),(843,100616522227758),(844,8634044598283698094194),(847,3547457),(855,517972787999858726),(859,3318099),(860,14429339671),(865,3514703),(867,3187027),(875,10402258975),(879,80273610948638),(892,3449191),(893,3481959),(898,826974172819610644223696846871),(900,3416427),(901,3481963),(903,1116972981198831736),(910,1441214007528095791),(915,3416435),(916,3449203),(917,20605366676720917908702815054700265506),(922,27649384496),(925,63779392733266),(926,16711508121),(931,563016481593065532),(934,753744),(936,14429511794),(941,630798),(959,1396179110094872614),(976,139104932495474),(984,30239724134425),(987,2028471242300489109506482273075206),(995,1396172513025056790),(1007,9335169523759611019379),(1010,13651153627726985224245),(1011,792727004046802990),(1017,80273610948672),(1031,8634112117636982112294),(1039,8389533725),(1041,13208413748962376736809),(1042,1288077325875011598),(1050,1035927974148694058),(1056,14429634674),(1093,463901001410535438),(1097,16175161559),(1102,3154370582),(1128,3383655),(1132,226506979156015),(1133,29058670640),(1136,108203104088588605979025455),(1139,14430027926),(1144,58830449360938),(1150,3547423),(1152,11142297321521979711530),(1153,63779392602162),(1175,9335137999664885547210),(1177,129207381975154),(1181,3514721),(1187,2744623),(1188,3449143),(1189,131948911910927),(1195,3481903),(1206,16643711006),(1208,136353804632118),(1227,1035927976699158551),(1234,1053905541636317214),(1240,517973337956999210),(1241,75264524660114467851730974),(1249,29922832695026112912244742),(1252,1135043453391888414),(1260,1139543212648317098),(1261,886435798775101724901966872623),(1272,7583834159),(1276,123617277192009961460531234),(1282,1053968764360220736),(1286,1139543212648112304),(1307,175930249584669),(1310,13356005721448725102666),(1346,8634112154473641828406),(1373,15053083657681976754216),(1386,9335174029561348718773),(1391,13208990287230585585702),(1394,287),(1398,16175128791),(1414,886401642377635721902182293551),(1421,132506923581645),(1428,1949911),(1430,13651396827605965365330),(1452,117269494144196338226946082),(1458,122105197422654854925770786),(1461,9150404784419448447030),(1485,891425031574052344718489354278),(1486,8486186851289478258711),(1488,8855473083357954695207),(1489,11031603344631304355874),(1510,183626025746446),(1511,100954161410866409458188302),(1512,1441237651054665758),(1515,4295352335),(1521,12080971806),(1524,247723820579020825),(1526,12080971840),(1561,14362288158),(1562,23623245916),(1563,532528),(1567,1085466478122246174),(1572,491550),(1581,14430126230),(1582,131953609809974),(1585,1441220608355999797),(1586,21475369020),(1588,175929444278319),(1592,13208386729564038815782),(1650,1504246260704862239),(1652,126455918166118),(1654,9150620988537844391975),(1660,508957338582114326),(1662,1504242962169978911),(1663,12322888959833321889823),(1668,157233317142550),(1718,136353804640425),(1721,8120705072),(1734,1010267275345448851108805279782),(1749,9187527987488172671030),(1762,13208332681419566800943),(1764,247725470450442262),(1772,62128581517359),(1781,16106790942),(1784,114852565094406983399596061),(1789,126449676247070),(1799,136355549724784),(1802,139104395132958),(1803,9150638968851158327395),(1818,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2560127 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf4403c8b2d116d 0x54c084801d0372 0x1ca4096800b01a2 0x37c4021400b8bae) (w 0x6e426b802f0316 0x7c005808900ee 0x7540b585d30e8a 0x6d40db400b825a)) (q (w 0x2c067800f003b 0x864068848b025a 0x6e46b6400b801a 0x2b40c5400f825a) (w 0x20c22284d7005e 0x6e41738077001e 0x1d140b580990162 0x2812007c12d0ba6))) (q (q (w 0xb9c1e8857f06b2 0x175c39480a30212 0x26c0b18230803f 0x862ea88fd00fa) (w 0x16e411383170075 0x174c34a80210fce 0x1b400f81210126 0x2434b800f049a)) (q (w 0x74096400f825a 0x2c00780cf049e 0x2e10c800d0916 0x2c15b82b3061d) (w 0xd643f9400f801a 0x5d403a82e70636 0x2c00780990162 0x2c15b8141001a)))) (q (q (q (w 0x2dac2bc400b801a 0x2a006ca85108a 0x385c457400b833a 0x76030870e801f) (w 0xe3a00fc0a10279 0x5cc00540219392 0xa7c5ce85ac8017 0x2a016c5d71292)) (q (w 0x2c04a802f906a 0xf604a88688077 0x8cc10889010bb5 0x10e0ea803a807f) (w 0x20c4024c05b02c5 0x2540e88bd710ca 0x123c27c803b02e2 0xee00585c50c3a))) (q (q (w 0x2f5c024c0490b01 0x20c458688668097 0x28a027c86510da 0x1bec027835905ce) (w 0x2c01d803d0bbe 0x934054403d8086 0x187427c804a8087 0x21943f887cf0b8a)) (q (w 0xaa027c00b1062 0x24407280fd11ce 0x203c26883370e56 0x664027886713b6) (w 0x219441887f110c2 0x177c37d85c90f9e 0xfc005404f8016 0xfc0ea80a2807f))))) (q (q (q (q (w 0x177c4ab860905ce 0x2c4f8804e807f 0x14e5d1814c809f 0x1e6a02ac94b0091) (w 0x1f7401e8be90e7a 0x13c0058ba1107e 0x13e0278081030a 0x13e443287f10095)) (q (w 0xfe01f85c50c3a 0xfc025c9f11061 0x15c33180b2807f 0x84c17f82fb0c1e) (w 0x8cc30481cb041e 0x1f2c3f187cf0332 0xfc3e287d50fb2 0x174c2ef869512ae))) (q (q (w 0x1b34035403f89f2 0x3f408c81c304a2 0x77c048804501f2 0x28140cc851b09a2) (w 0x2184437886713b6 0x177c37d88650fe2 0x9c4393804b13e2 0x165c1cf8a3c80af)) (q (w 0x1f3c0cc89a5035a 0x1f643e587db0fc6 0x174c384871900ae 0x15201fc03f04e2) (w 0x1563ee880509f2 0x154052805f1165 0x17142ef861d12ae 0x22ac45f8ba110d2)))) (q (q (q (w 0xfc4028899107e 0xf42df800b009e 0x12e201fc1af007b 0x3e408c82510b2a) (w 0x6b43958091008a 0x219c4ed819909aa 0x21b441887f110c2 0x177c37d87cf10ca)) (q (w 0x1512027c5d70e52 0x10c4380859509b6 0x141402e840d1386 0x58c29080450a02) (w 0x83410487df0b02 0x35cc45482e70452 0x6640cb819118ca 0x171430e816f19da))) (q (q (w 0x1c2c2e987370d2a 0x2c2eb87290bbe 0x15e04b866c80ab 0x8b435784950231) (w 0x222c024804501f2 0x1ca42e2861d0b02 0x5c42eb89490efe 0x17e1058c3680b7)) (q (w 0x85202bc05700b6 0x2d9407c81190116 0x35cc0de82a304ba 0x22bc4548ce9053e) (w 0x1dfc02b87ff1122 0x177c4ab855300aa 0x15600585d71292 0x26c429081370fbd)))))) (q (q (q (q (q (w 0x236a02dc5d30d2a 0x6842bd406d8412 0x46400385950cee 0x82c2c08045004e) (w 0x175c39485d30d2a 0x12c441e81df0fd2 0x20dc03684ad09aa 0x177c37d8a850baa)) (q (w 0x20f402d8c371076 0x2c02a883b1086 0xb9c0ea804280ab 0x31240cc805b053e) (w 0x1543ec87cb0fb6 0xfc2eb8949009e 0x10e005803d0b92 0xbc61b82271419))) (q (q (w 0x2c6c29c81d50942 0x1034380402f93b2 0x6f404881df1736 0x6643478bed0e56) (w 0x1fc44308867140a 0x154c3e788651062 0x13e2ef86fb0b92 0x1e5a02ac19900ad)) (q (w 0x33a43d88057857a 0x38d202ac05500b7 0x23c40cd837f052a 0x177c4ab82151362) (w 0x2e6c19e816080db 0x8a40368209035a 0x30dc05d8327045a 0x20f41b2889d012e)))) (q (q (q (w 0x1543f4883b150a 0x1bec2df85c90aa6 0xbc0278e150bbe 0x123400580430b7e) (w 0x1fc024402f807a 0x177c4ab85c50c3a 0x208c24a81808087 0x75c24088e1034e)) (q (w 0x10c02280f903be 0x255c2c0807f0cda 0x1dfc39485df0df6 0x25c2eb89490332) (w 0x70c6c640498016 0x11407c81c503be 0x1ca42c0888b0cda 0x1bec0cc84ad0bae))) (q (q (w 0x22dc04b804f8bbe 0x154c024880d001e 0x1b1c1ec40498016 0xfbc1ab84db0e02) (w 0x64414e85451206 0x1562c885d30e6e 0x85408c81c50a89 0x3e402a877f0426)) (q (w 0x18742c08825008a 0x255c2e987370b8a 0x175c39489490bbe 0x25c2c888a91122) (w 0x2c02488af1162 0x1642ce40498aa6 0x26c447880230a56 0xcf408c40238cda))))) (q (q (q (q (w 0x15ec3bf825d0046 0x26940cc88230d1e 0x27243f087db0fc6 0x1243e287d50fb2) (w 0x1ca44a485df0df6 0x1eda011c00b0bae 0xa1c3a3855d070e 0x6b2024c0c5031a)) (q (w 0xc9c024819b004e 0x171430e858102c6 0x175c394857b0e8a 0x174c2ef86fb09a6) (w 0x2dac41e814f0093 0x344228a851086 0x1fa441b883b0f96 0xfc2eb87290046))) (q (q (w 0x36017803d0016 0x239c2dd833715bd 0x39407e802b18b6 0x1bec151800b0332) (w 0x6642eb89490bbe 0x3b402b40238016 0x8c02d403f8b02 0x8e006802f0016)) (q (w 0x147c1d883690755 0x19b411381d51366 0x1563ec85471116 0x1d3403d87050055) (w 0x143461f89b30762 0x1543ea87c51636 0x3401185c50d86 0x2c246803d005e)))) (q (q (q (w 0x2c4288812280af 0x15ac1d883cb0caa 0x9342868c3f1366 0x252402a8057054a) (w 0x13b42e285d70d86 0x8c3ec8be30332 0xbc246800b0a8e 0x13a011c03d001a)) (q (w 0x255c03f80430902 0x16fc2a980970bbe 0xfc67440438016 0xfe00580970086) (w 0x19b40e281d700cd 0xf2403d40439116 0xac27f85210ae2 0x14346fd8c3f074a))) (q (q (w 0x132c1a987e50086 0x1f8c4d288e10d1e 0x1f143ea87d90fb6 0x1bec3858729007e) (w 0x2c01185df0bae 0x342df802f0aa6 0x9c29a4023807a 0x15bc1d880870672)) (q (w 0x58c05d88db044e 0x1b0c30e85d50b02 0x20dc41885c51276 0x151c6d5814f0fd2) (w 0x2aea01fc7cb0aa6 0x9c1a981c50386 0x13e0d686af0426 0x2d9402ac2fb06b1))))))) (q (q (q (q (q (q (w 0x66c0d3883111b6 0x58c0228327009e 0x1fa42df85530b02 0x18742ea8845106e) (w 0x1ca42ef89570b8a 0x20f4542883b0bae 0x1f2c422803f029e 0xbc00680231076)) (q (w 0x3609f803d0016 0x32011c3650f95 0x14a017c00b0dae 0x1c7411981cb05fe) (w 0x1f3c3ee81990efe 0x1f143ea87d90fc6 0x174c34a84f9005e 0x175c4a485df12ae))) (q (q (w 0x20fa01ec00b035e 0x6bc01e803f8096 0x3ec070403d8016 0x151c4ec8539125e) (w 0x4841b2800a808b 0x31a406d87dc80a7 0x27a02bc5d30d2a 0x166361893b0e32)) (q (w 0x2c01780570f9d 0x97408c403d807a 0x10c2c888230af6 0x175c39487e50cda) (w 0x23840cc81ad06a6 0xa8a021c5df0df6 0x1f144a48043004e 0x6640d685d70faa)))) (q (q (q (w 0xe9402f85068087 0x269438585530086 0x1f6c0d685df0fc6 0x10e3e787d90332) (w 0x8cc51e83a51115 0x6b43e780430fba 0x1f6c4d287e30332 0x177c385802f0fb2)) (q (w 0x6b2017c00b007a 0x56c3f840438e56 0x17c021405782e2 0x9c0d3405b8332) (w 0x2d9414f82a304ba 0x19c43bf805b0426 0x10c0ef85d50d0e 0x1f6c3e78199035a))) (q (q (w 0x14c3ec87c50faa 0x2c006802f0b92 0x340908023007a 0x25c005400d8016) (w 0x239c026800a8047 0x3942e2802f8d86 0x175447e81630242 0x8c2c080fd0056)) (q (w 0x23640054023801a 0xf63ee85d30f9e 0x27400640238046 0x2a011c023009b) (w 0x8c026883f0096 0x12e111800c8047 0x13645f89f110dd 0x239c19b83b9010d))))) (q (q (q (q (w 0x55a029c00b10d2 0xcdc67e836d146e 0x30dc11988b311ce 0x3e407980e500fe) (w 0x58c34f86c300a6 0x1874412802b009a 0x19c42c080e50b8a 0x2c011804b0baa)) (q (w 0x55a026c00b012e 0x1b0c30e881f011a 0x46410a40538b8a 0x2094576802a80b7) (w 0x13404b85c50c3a 0xf4026c00b001a 0x1f845768c3280bf 0x121c006805f03a6))) (q (q (w 0x134011804b0016 0x116c0a587aa8097 0x2f3461a846506d2 0x3392026c6ed0d8a) (w 0x171402986c3004e 0x23f468481630176 0x2c3f48c5d009a 0x53c04e8845107e)) (q (w 0x12c3e5800d0016 0xc409e400d8046 0x21c07280b68047 0x21a4018c3b9113a) (w 0xe15b80028097 0x182a026c0310015 0x46c34281550006 0x123402683650242)))) (q (q (q (w 0xe005800d0446 0x14e1ac89f90a05 0x22fc3cd875b08f6 0x13444c88051296) (w 0x2c15c80030096 0x27c40254003801a 0x40c0aa404d8016 0xd9409681210d0a)) (q (w 0x88c001800b001a 0x318c1de811480bf 0x22fc45e8c3700cf 0x19c402b804d1132) (w 0x17142ea893b0d3e 0x2c001805f0096 0x2f5c06c885e8007 0x174063404b90d2))) (q (q (w 0x22245e7875b02c6 0x12c4f888991296 0x1874361867100ae 0x88c00585c50baa) (w 0xbe463240038006 0xe001803c809b 0x2c4f880310095 0x67c56a80128063)) (q (w 0xc4001800d056e 0x1604072802e8097 0x2c2e283650242 0x10b413e402f9c1e) (w 0x4b41938017052a 0x2ec218802f014a 0x22f43ad858106ca 0x20144a588b30096)))))) (q (q (q (q (q (w 0x2c00680311132 0x140c023402f8006 0xa1400940479132 0x201444c80470c2e) (w 0x21a41168229056e 0x22fc37681cd0016 0x11e0e680468027 0x75400081a30429)) (q (w 0x196c14d81670196 0x2ec5b28b590c76 0x4e40b2816305f6 0x19c447e8a3718ca) (w 0x201444c80130d3e 0x8b415b84a3117e 0x1cd2009c00b10d2 0x236c37680470b36))) (q (q (w 0x22fc402800b0026 0x39c281401390d2 0x16041b2879b064e 0x4c05282b90eb6) (w 0x22cc40288990016 0x1a7c49d80668027 0x22f42ea85c5186e 0x252c45f88690026)) (q (w 0xbc0188899100a 0xe001800b001a 0x123a009c0490e75 0x274001c00b0006) (w 0x1b24042806a805f 0xabc00381c3049a 0xc9c027818f0336 0x19c439480e50176)))) (q (q (q (w 0x175c44e83650eb6 0x219c4328a050baa 0x16fc5eb87f110c2 0xc609282a8800f) (w 0x1d6c075801f0f76 0x1ee2023c8950f32 0x1d6c075801f0062 0x824027401f8f2e)) (q (w 0x2ec240832700da 0xc62ea867100fe 0x11c0188891003d 0x17242df85530572) (w 0x19c403f889d06ca 0x7e04b81af0baa 0x1e5a023c33b0239 0x8a400f40498572))) (q (q (w 0x6bc0178007186e 0x2c00680030aa6 0x24ec0e68052803f 0x22c4024804b8b8a) (w 0x1fc61b822d1122 0x12604b85d50ce2 0x14e45c804b0f31 0xbec01b83270325)) (q (w 0x2ec02980310902 0x19c403f822d0452 0x63201bc3590baa 0x7ac3c9832701d6) (w 0x1ca4249817f112a 0xa6c01b80bb0bae 0x30dc1b2889d0b7e 0x25c2ea867100fe))))) (q (q (q (q (w 0x6bc2a980490572 0x1411680a6806f 0x16a002c6950dca 0x8b45ac865b0346) (w 0x154c01b80068093 0x2c017801f035e 0x8e2003c003001a 0x2d945ac81a70cb6)) (q (w 0x15ea00fc07f045a 0x32467e821509fa 0x12433a8027004a 0x2cc10a402796b2) (w 0x7c3318001004a 0x611480bb16b2 0x1ca42e286c3004d 0x1754338807f0bae))) (q (q (w 0x30433f401f812e 0x17ec2c0817b0186 0x240a012c5d70e52 0x842013c0bd017e) (w 0x217c1138cff128e 0x2ca41b481d501be 0x151c49789d9008a 0x164c25c40378016)) (q (w 0x4bc14a824d04fa 0x1d6c2188009002e 0x21b443087f102a2 0xd9419381210176) (w 0xdc4338a05113a 0x2194005848d10de 0x219c5028012802f 0x21b400b8591035e)))) (q (q (q (w 0x2f5c3f8886110ca 0x2c001800d0536 0x4200bc007005e 0xa008c5950b26) (w 0x8a40184037835e 0x227445b88af11b6 0xc62ea809706ca 0x7ac4818011186d)) (q (w 0x4bc084824d07a2 0x1843ad84310012 0x25c03f85d70e52 0xd9409085d50ce2) (w 0x2600585530062 0x30dc105820d0085 0x3401b80088063 0x5c003802f0006))) (q (q (w 0x236c63180008013 0x1fc34f8891115e 0x2ec02340018ce2 0x10c594888c8087) (w 0x2c04b854709f2 0x19c403f85c50d86 0x25c44e83650002 0x2c14d85d509f2)) (q (w 0xfc42998116808b 0x32433f83d90646 0x2d945ac86b70cea 0x1fc46d8229045a) (w 0x11e34f8c630ce2 0x10c02384950a89 0x1cdc2e286c30536 0x1fc2eb87290ba6)))))))) (q (q (q (q (q (q (w 0x2ec2ea8671012e 0x1142c8889d06ca 0x25c44e83650002 0x2c2ea85530536) (w 0x102433f400189f2 0x2d6433a80470192 0x318c2eb872911b6 0x9401385d50d3e)) (q (w 0x13c02a8192804b 0x3c46d83270452 0x1fc45088b7115e 0x2ec2ea8671012e) (w 0x236a007c89d06ca 0x175444888a9003e 0x7e44e83650176 0x1fc01284810025))) (q (q (w 0x4e2c885d50ce2 0x31c4193819b0319 0x1254249889503d6 0x1644631801f0026) (w 0xd9403f80bb001e 0x19c434f8097113a 0x175c39486f90baa 0xbc00b80090002)) (q (w 0x3414d800b000e 0x2c2000c0030aa6 0x1e08480f500de 0x1f3c003807717a1) (w 0xe3c39d824d07a2 0x15943f185d50d3e 0x6bc01787d9134a 0xd62003c0010006)))) (q (q (q (w 0x2e6c10489b10b9a 0x16fc2cc864f0e06 0x8b411485d70df2 0x15943f18007186e) (w 0x154c0d787db134a 0x1f3c3ea87c50006 0x401787d90016 0x19d45ac88da8007)) (q (w 0xe3c39d80c50192 0x26943ea87c50536 0x8c3d1804d0fb2 0x1e3e785d50d3e) (w 0x1f14218875b0021 0x1c3f087cf0faa 0x40178003006e 0x1f3c61b800b001a))) (q (q (w 0x1f143f180310002 0xdc3ed87cf0faa 0x401787d90016 0x32433a8064800f) (w 0x318c010873b018a 0x1a7c00385c90b22 0x1f8401b85d5134a 0x1f3c01787d90006)) (q (w 0x2c00087c50faa 0x62000c00d0536 0x4840c140039742 0x2c684816301ca) (w 0x1e00580970002 0x2661b82290051 0x2a006c08f0035 0x1f3c076800f913a))))) (q (q (q (q (w 0x2272008c78d1062 0x4e000800b0d72 0x4e00980f1001d 0x2c04e81270729) (w 0x30da00bc0130002 0x1f143f185d3000a 0x8a40d440058faa 0x11ec1ac8c37005a)) (q (w 0x1f640cc83db01d2 0x2c0008005002e 0x443e587d50f8a 0x49a002c0130f02) (w 0xe54000800b01de 0x142e2861d000e 0x187400387810c4a 0x1f8a008c0050b8a))) (q (q (w 0x1f3c23d80110096 0x1c3e287d50f02 0x1400585c50c3a 0xf8c04b8062800b) (w 0x1e82008c0690016 0x4e00280010576 0x39422d8cf90dbd 0x1040348933021e)) (q (w 0x2c3a883e31082 0xa00bc001000a 0x162001c7dd1296 0x376200cc6fd11a2) (w 0x371424286f3076e 0x1f8c3ec84230032 0x13e400787d50f9e 0x5c015800b0002)))) (q (q (q (w 0x3712009c2230026 0x8cc00c8627001a 0x3dc07f87cf1bd6 0x400980fd132e) (w 0xac111800b09f2 0xc005400d802e 0x88c00b802b001a 0x12001c00b007e)) (q (w 0x6bc001400d8572 0x88c01d4003801a 0x3f400740138006 0x4c449800f8056) (w 0x2600487e2802f 0x224c015801712d9 0x224c4b880030026 0x72009c0130006))) (q (q (w 0x4c0c380150072 0x1400082230006 0x4e00080328007 0x39407e88410055) (w 0x460008010802b 0x4401580fd1139 0x5e04e80118016 0x354083838d08ed)) (q (w 0xf8c020824f00e2 0x42da80050ea2 0x6408080348033 0x143a88041049e) (w 0x3c000848b023e 0xc00b848b0026 0x2c4f8883e802f 0xd9200cc831013a)))))) (q (q (q (w 0x20ec0098845028e 0x14401580190916 0x2c00b87e91062 0xf4009c0030002) (w 0x15940044017813a 0x5c3ec8199007a 0x1f143ea87cf0f96 0x26000800b0026)) (q (w 0x210c000805101b9 0x27400880090027 0x9346e4800a8023 0xc2458001049e) (w 0x3c0088001002a 0x1f1a007c0090026 0x27442087d901ca 0x175c4a484250056))) (q (q (w 0x1f2c000800b091e 0x26004800f0fc2 0x1e0048ae5000d 0x1408686990215) (w 0x1f846198001019e 0xc0048007001a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h31 h39 h44 h48 h55 h59 h61 h79 h86 h92 h95 h96 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2560127 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1088 18),(R u98 Z2161 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z305,Z4116,Z305,Z305⟩,Z1286,Z2499,Z3575⟩,⟨Z534,Z1516,(R (R Z2722 u55 55) u61 61),Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),Z2946,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4027,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1179 u95 95),(R u44 Z2226 44),Z3341⟩,⟨⟨Z363,Z4149,Z363,Z363⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3620⟩,⟨Z618,(R u34 Z1719 34),Z2753,Z3831⟩,⟨Z940,(R u39 Z1962 39),Z2990,Z3939⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4047,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1214,(R u109 Z2307 109),Z3456⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R u92 Z1446 92) u96 96),(R Z2642 u123 123),Z3684⟩,⟨(R u109 Z664 109),Z1780,(R Z2802 u86 86),Z3866⟩,⟨(R u18 Z974 18),(R u48 Z2026 48),(R u44 Z3085 44),Z3959⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4071 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1256,(R u48 Z2343 48),Z3506⟩,⟨(R Z509 u66 66),(R (R Z1497 u95 95) u125 125),Z2678,Z3749⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1837 98),Z2889,Z3899⟩,⟨Z1043,(R u109 Z2096 109),(R (R Z3224 u125 125) u128 128),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,(R u44 Z2174 44),Z3318⟩,⟨⟨(R u39 Z310 39),Z4120,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1297 18),Z2525,Z3589⟩,⟨Z546,Z1536,Z2727,Z3803⟩,⟨(R u82 Z909 82),(R u34 Z1923 34),(R (R Z2960 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1184,(R u44 Z2231 44),Z3372⟩,⟨⟨Z380,Z4153,Z380,Z380⟩,(R u92 Z1370 92),Z2610,Z3637⟩,⟨Z624,(R u98 Z1735 98),Z2761,Z3837⟩,⟨Z950,(R (R u39 Z1980 39) u47 47),Z2995,Z3943⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,(R (R Z1229 u86 86) u96 96),(R u109 Z2315 109),Z3464⟩,⟨(R u65 Z443 65),Z1455,(R Z2646 u123 123),Z3703⟩,⟨(R Z694 u16 16),(R (R Z1794 u97 97) u103 103),(R u127 Z2837 127),Z3875⟩,⟨(R u92 (R u82 Z998 82) 92),Z2053,Z3177,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4075 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1264,(R u109 Z2361 109),Z3525⟩,⟨Z515,Z1501,Z2682,Z3762⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1852,(R Z2906 u128 128),(R Z3903 u96 96)⟩,⟨Z1063,(R u109 Z2109 109),(R Z3228 u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1153 u31 31) u55 55),Z2214,Z3324⟩,⟨⟨Z317,Z4141,Z317,Z317⟩,(R u82 Z1319 82),Z2541,Z3602⟩,⟨Z558,(R (R Z1628 u28 28) u31 31),Z2736,Z3813⟩,⟨Z922,(R u98 Z1938 98),Z2966,Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4035 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,(R u48 (R u44 Z2240 44) 48),Z3417⟩,⟨⟨Z403,Z4157,Z403,Z403⟩,(R u92 Z1423 92),(R (R Z2620 u55 55) u59 59),Z3644⟩,⟨(R Z640 u45 45),(R u98 Z1740 98),Z2768,Z3848⟩,⟨Z961,Z2011,Z3003,Z3947⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4059,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1239,(R u109 Z2324 109),Z3489⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),Z2654,Z3719⟩,⟨Z703,(R u44 (R u34 Z1801 34) 44),(R u127 Z2850 127),Z3882⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2064,(R Z3198 u61 61),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4081,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1271,(R u109 Z2365 109),Z3543⟩,⟨Z522,Z1506,Z2693,Z3771⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z1886 109),(R Z2911 u128 128),Z3911⟩,⟨(R Z1070 u86 86),(R u34 Z2122 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4019 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1171,(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨⟨Z329,Z4145,Z329,Z329⟩,(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z3616⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R Z2748 u125 125),Z3826⟩,⟨Z935,(R u98 Z1948 98),Z2972,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1199,(R u44 Z2247 44),Z3445⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1430 92),Z2633,Z3665⟩,⟨Z652,(R u39 Z1752 39),Z2781,Z3859⟩,⟨Z966,(R u48 (R u39 Z2019 39) 48),Z3015,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4063,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1247,(R (R u109 Z2328 109) u125 125),Z3496⟩,⟨(R Z483 u2 2),Z1481,Z2665,Z3726⟩,⟨Z720,(R u44 (R u34 Z1814 34) 44),(R Z2880 u55 55),Z3886⟩,⟨Z1032,(R Z2086 u45 45),Z3220,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4095,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1280,(R u127 (R u109 Z2420 109) 127),Z3560⟩,⟨Z529,Z1512,Z2700,Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R (R Z2933 u59 59) u61 61),Z3915⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),(R u63 Z3268 63),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4007,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1089 18),(R Z2166 u108 108),(R u63 Z3273 63)⟩,⟨⟨(R u39 Z307 39),Z4117,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1287,Z2511,Z3577⟩,⟨Z536,Z1525,(R Z2723 u55 55),Z3794⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z2947,Z3920⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1180 u95 95),(R u48 (R u44 Z2228 44) 48),Z3352⟩,⟨⟨(R Z375 u16 16),Z4150,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2594,Z3632⟩,⟨Z619,(R u34 Z1723 34),Z2755,Z3832⟩,⟨Z941,(R u39 Z1965 39),Z2991,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,Z1215,(R u109 Z2309 109),Z3460⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1447,Z2643,Z3686⟩,⟨(R Z665 u79 79),Z1781,(R Z2804 u86 86),Z3868⟩,⟨(R u18 Z982 18),(R u48 Z2028 48),(R (R Z3093 u28 28) u59 59),Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4072 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1259,(R u48 Z2344 48),Z3517⟩,⟨(R Z510 u66 66),(R Z1498 u125 125),Z2679,Z3756⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1838 98),Z2895,Z3900⟩,⟨Z1044,(R u109 Z2102 109),(R (R Z3225 u125 125) u128 128),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1132,(R u44 Z2179 44),Z3319⟩,⟨⟨Z314,Z4121,Z314,Z314⟩,(R u18 Z1306 18),(R Z2537 u97 97),Z3591⟩,⟨Z547,Z1545,Z2729,Z3806⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1186,(R u44 Z2233 44),Z3395⟩,⟨⟨Z400,Z4154,Z400,Z400⟩,(R u92 Z1375 92),(R (R Z2615 u55 55) u59 59),Z3639⟩,⟨Z626,(R u98 Z1736 98),Z2762,Z3839⟩,⟨Z952,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2997,Z3944⟩⟩,⟨⟨⟨Z186,Z4054,Z186,Z186⟩,(R (R Z1234 u86 86) u96 96),(R u109 Z2317 109),Z3465⟩,⟨(R u65 Z446 65),Z1464,Z2647,Z3704⟩,⟨(R Z695 u16 16),(R (R Z1795 u97 97) u103 103),(R u127 Z2841 127),Z3879⟩,⟨(R u82 Z1000 82),Z2056,Z3194,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4076 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,(R u109 Z2362 109),Z3536⟩,⟨Z517,Z1502,Z2690,Z3763⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u39 Z1855 39),(R Z2907 u128 128),Z3904⟩,⟨Z1064,(R Z2114 u97 97),(R Z3229 u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2217 u108 108) u123 123),Z3325⟩,⟨⟨(R u39 Z318 39),Z4142,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3613⟩,⟨(R Z559 u79 79),(R (R (R Z1629 u16 16) u28 28) u31 31),Z2739,Z3816⟩,⟨Z924,(R u98 Z1942 98),Z2968,Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,(R u48 (R u44 Z2241 44) 48),Z3422⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,(R u92 Z1424 92),Z2623,Z3649⟩,⟨(R Z643 u45 45),(R u98 Z1742 98),Z2776,Z3849⟩,⟨Z962,(R u48 (R u39 Z2013 39) 48),Z3004,Z3950⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4060,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1241,(R (R u109 Z2325 109) u125 125),Z3491⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),Z2655,Z3721⟩,⟨Z713,(R u34 Z1802 34),Z2859,Z3883⟩,⟨(R u82 Z1012 82),Z2067,(R Z3199 u61 61),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z275,Z4088,Z275,Z275⟩,Z1273,Z2374,Z3546⟩,⟨Z524,Z1507,Z2696,Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1887 109),Z2912,Z3912⟩,⟨(R Z1072 u86 86),(R u34 Z2125 34),(R u63 Z3265 63),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1176 u95 95),(R (R Z2221 u108 108) u123 123),Z3335⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,Z1341,(R u98 (R u82 Z2577 82) 98),Z3617⟩,⟨(R u92 Z594 92),(R u34 (R u1 Z1666 1) 34),(R Z2750 u125 125),Z3827⟩,⟨Z936,(R u98 Z1949 98),Z2978,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1200,(R u109 Z2303 109),Z3447⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1436 92),Z2636,Z3668⟩,⟨(R u109 Z653 109),(R u39 Z1763 39),Z2782,Z3860⟩,⟨Z967,(R u48 (R u39 Z2020 39) 48),Z3016,Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1248,Z2329,Z3498⟩,⟨Z486,Z1490,Z2670,Z3742⟩,⟨Z721,(R u98 Z1826 98),(R Z2881 u55 55),Z3896⟩,⟨Z1037,(R Z2089 u45 45),Z3221,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4097,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1282,(R u48 (R u44 Z2446 44) 48),Z3561⟩,⟨Z530,Z1513,Z2706,Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),Z3916⟩,⟨(R u18 Z1082 18),(R u98 Z2148 98),(R u63 Z3269 63),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4009,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z1094 18),Z2170,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z308,Z4118,Z308,Z308⟩,Z1288,Z2512,Z3578⟩,⟨Z541,Z1532,(R (R Z2724 u55 55) u61 61),Z3799⟩,⟨(R u82 Z903 82),(R u34 Z1918 34),Z2948,Z3921⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1181 u95 95),(R u48 (R u44 Z2229 44) 48),Z3357⟩,⟨⟨(R Z377 u16 16),Z4151,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1367 u31 31) u59 59),Z2597,Z3633⟩,⟨Z620,(R u34 Z1726 34),Z2756,Z3833⟩,⟨Z948,(R u39 Z1971 39),Z2992,Z3941⟩⟩,⟨⟨⟨Z173,Z4049,Z173,Z173⟩,Z1218,(R u109 Z2311 109),Z3462⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1452,(R Z2644 u123 123),Z3688⟩,⟨Z671,Z1782,(R Z2805 u86 86),Z3873⟩,⟨(R u18 Z983 18),(R u48 Z2029 48),(R u92 Z3112 92),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4073 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1260,(R u48 Z2345 48),Z3519⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),Z2680,Z3758⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1841 98),Z2897,Z3901⟩,⟨Z1046,(R u109 Z2103 109),(R (R Z3226 u125 125) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1135,(R (R Z2196 u47 47) u59 59),Z3321⟩,⟨⟨(R u39 Z315 39),Z4122,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1311 u28 28),(R Z2538 u97 97),Z3595⟩,⟨Z548,(R (R Z1547 u86 86) u96 96),Z2730,Z3810⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,(R u48 (R u44 Z2235 44) 48),Z3397⟩,⟨⟨Z401,Z4155,Z401,Z401⟩,Z1381,(R (R Z2616 u55 55) u59 59),Z3641⟩,⟨Z630,(R u98 Z1737 98),Z2763,Z3841⟩,⟨Z953,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2998,Z3945⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4057,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1235,(R u109 Z2320 109),Z3467⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),Z2652,Z3706⟩,⟨(R Z697 u16 16),Z1799,(R u127 Z2843 127),Z3880⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2058 u103 103) u112 112),Z3195,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4077 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1267,(R u109 Z2363 109),Z3540⟩,⟨Z518,Z1503,Z2691,Z3764⟩,⟨Z830,(R u39 Z1868 39),(R Z2909 u128 128),Z3907⟩,⟨Z1065,Z2117,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4017,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1155 u31 31) u55 55),(R Z2218 u108 108),Z3327⟩,⟨⟨(R u39 Z319 39),Z4143,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u92 (R u82 Z1325 82) 92),(R u34 (R u18 Z2557 18) 34),Z3614⟩,⟨(R Z560 u79 79),(R (R Z1630 u16 16) u31 31),Z2745,Z3817⟩,⟨Z926,(R u98 Z1943 98),Z2969,Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1196,(R u48 (R u44 Z2242 44) 48),Z3424⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,(R u92 Z1428 92),Z2624,Z3661⟩,⟨Z650,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2778,Z3854⟩,⟨Z963,(R u39 Z2014 39),Z3007,Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4061,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,(R (R u109 Z2326 109) u125 125),Z3493⟩,⟨Z469,Z1478,Z2656,Z3722⟩,⟨Z718,(R u44 (R u34 Z1810 34) 44),Z2872,Z3884⟩,⟨Z1023,Z2074,(R Z3200 u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z277,Z4091,Z277,Z277⟩,Z1274,Z2375,Z3553⟩,⟨Z525,Z1509,Z2697,Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1898 109),Z2921,Z3913⟩,⟨(R Z1074 u86 86),(R u44 (R u34 Z2128 34) 44),(R u63 Z3266 63),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1177 u95 95),(R Z2222 u123 123),Z3337⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4147,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1355,(R u98 (R u82 Z2583 82) 98),Z3618⟩,⟨(R u92 Z603 92),(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125),Z3829⟩,⟨Z937,(R u98 Z1950 98),Z2981,Z3937⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,Z1202,(R u109 Z2304 109),Z3449⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1440 92),Z2639,Z3670⟩,⟨(R u109 Z654 109),(R u39 Z1765 39),Z2787,Z3861⟩,⟨Z970,(R u39 Z2021 39),Z3017,Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4065 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1251,(R u48 Z2341 48),Z3500⟩,⟨Z497,(R (R Z1495 u95 95) u125 125),Z2671,Z3745⟩,⟨Z722,(R u98 Z1828 98),(R Z2883 u55 55),(R Z3897 u79 79)⟩,⟨Z1038,(R u109 Z2091 109),Z3222,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z300,Z4099,Z300,Z300⟩,Z1283,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3564⟩,⟨Z531,Z1514,Z2719,Z3791⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3917⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4010,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1129,(R u44 Z2172 44),Z3317⟩,⟨⟨(R u39 Z309 39),Z4119,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1293 18),Z2513,Z3579⟩,⟨Z542,Z1533,(R (R Z2726 u55 55) u61 61),Z3800⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3922⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u48 (R u44 Z2230 44) 48),Z3359⟩,⟨⟨(R Z378 u16 16),Z4152,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u92 Z1369 92),Z2598,Z3635⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),Z2757,Z3835⟩,⟨Z949,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2994,Z3942⟩⟩,⟨⟨⟨Z184,(R Z4050 u96 96),Z184,Z184⟩,Z1227,(R u109 Z2313 109),Z3463⟩,⟨(R u65 Z440 65),Z1453,(R Z2645 u123 123),Z3697⟩,⟨Z680,Z1792,(R u127 Z2834 127),Z3874⟩,⟨(R u82 Z997 82),(R u48 Z2031 48),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4074 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1262,(R Z2354 u45 45),Z3524⟩,⟨Z513,Z1500,Z2681,Z3759⟩,⟨Z814,(R Z1850 u108 108),Z2898,Z3902⟩,⟨Z1048,Z2106,(R (R Z3227 u125 125) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1151 u31 31) u55 55),Z2211,Z3323⟩,⟨⟨(R u39 Z316 39),Z4123,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u92 (R u82 Z1316 82) 92),(R Z2539 u97 97),Z3596⟩,⟨Z554,(R (R Z1552 u86 86) u96 96),Z2733,Z3811⟩,⟨Z917,(R u98 Z1937 98),Z2965,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,(R u48 (R u44 Z2236 44) 48),Z3399⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3642⟩,⟨Z632,(R u98 Z1739 98),Z2767,Z3842⟩,⟨Z960,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3001,(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,Z1236,(R (R u109 Z2323 109) u125 125),Z3488⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),Z2653,Z3716⟩,⟨Z701,(R u34 Z1800 34),(R u127 Z2847 127),Z3881⟩,⟨(R u82 Z1009 82),(R (R Z2059 u103 103) u112 112),Z3197,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4078 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1268,(R u109 Z2364 109),Z3542⟩,⟨Z519,Z1504,Z2692,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1877 u45 45),(R Z2910 u128 128),Z3910⟩,⟨Z1069,(R u44 (R u34 Z2119 34) 44),(R u127 Z3260 127),Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,Z4018,Z88,Z88⟩,Z1159,(R (R Z2219 u108 108) u123 123),Z3328⟩,⟨⟨(R u39 Z320 39),Z4144,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2560 18) 34),Z3615⟩,⟨(R Z564 u79 79),(R (R (R Z1631 u16 16) u28 28) u31 31),(R Z2747 u125 125),Z3823⟩,⟨Z934,(R u98 Z1944 98),Z2971,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,(R u44 Z2243 44),Z3428⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u92 Z1429 92),Z2627,Z3663⟩,⟨(R u109 Z651 109),Z1746,Z2779,Z3858⟩,⟨Z964,(R u48 (R u39 Z2016 39) 48),Z3010,Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1245,(R (R u109 Z2327 109) u125 125),Z3495⟩,⟨Z478,Z1479,Z2664,Z3724⟩,⟨Z719,(R u44 (R u34 Z1813 34) 44),Z2878,Z3885⟩,⟨Z1027,Z2080,(R Z3201 u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,Z1277,(R Z2381 u112 112),Z3559⟩,⟨Z528,Z1510,Z2699,Z3784⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1901 u97 97) u103 103),Z2932,Z3914⟩,⟨(R u18 Z1077 18),(R u44 (R u34 Z2131 34) 44),(R u63 (R u48 Z3267 48) 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1178,(R u48 (R u44 Z2224 44) 48),Z3339⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3619⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1669 1) 34),(R Z2752 u125 125),Z3830⟩,⟨Z938,(R u39 Z1959 39),Z2989,Z3938⟩⟩,⟨⟨⟨Z147,Z4046,Z147,Z147⟩,Z1205,(R u109 Z2306 109),Z3452⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u92 Z1442 92) u96 96),(R Z2641 u123 123),Z3680⟩,⟨(R u109 Z663 109),Z1770,Z2793,Z3862⟩,⟨(R u18 Z971 18),(R u48 Z2025 48),Z3071,Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4068 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1254,(R u48 Z2342 48),Z3505⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),Z2673,Z3747⟩,⟨Z735,(R u98 Z1829 98),(R Z2884 u55 55),Z3898⟩,⟨Z1039,Z2093,Z3223,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4101,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1285,Z2488,Z3572⟩,⟨Z532,Z1515,(R (R Z2721 u55 55) u61 61),Z3792⟩,⟨(R u18 Z898 18),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3918⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),(R u63 Z3271 63),Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
