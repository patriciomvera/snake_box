import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 14027432139) (lf 66528306159669)) (node (node (lf 1140973575) (lf 128655746220096) (lf 1140973575) (lf 1140973575)) (lf 12416622771) (lf 16443449557) (lf 8658067569)) (node (lf 100065759912082) (lf 32439015923739) (lf 120960776274080) (lf 3350935)) (node (lf 106113677893785) (lf 12953551008) (lf 129758144512202) (lf 3375481))) (node (node (node (lf 79187223900077411688054791) (lf 15704809578) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218155) (lf 114912858267791) (lf 9298276040563618513108)) (node (node (lf 79724190736521) (lf 136353267253326) (lf 79724190736521) (lf 79724190736521)) (lf 12416639155) (lf 8120901705) (lf 3547567)) (node (lf 1269787) (lf 35738222026797) (lf 1908965) (lf 3440975)) (node (lf 1859747) (lf 5302198343) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 15436464230) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 114912858284177) (lf 66527500640313)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 66524816023605) (lf 14765670602) (lf 3178789)) (node (lf 103914386186381) (lf 95509714816837451367415836) (lf 15504007335) (lf 3514795)) (node (lf 10847144904496058220550) (lf 5973352521) (lf 62129454063665) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 102816485367955) (lf 16309199059) (lf 68727329366077)) (node (lf 954862087519248530) (lf 136901614297257) (lf 14832738461) (lf 3277107)) (node (lf 1288047087359016974) (lf 7084401006900703232156) (lf 132506789404841) (lf 3244397)) (node (lf 7046897705) (lf 12175202411205714526218) (lf 63228563054643) (lf 138548666662936)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 14832771277) (lf 68727597867061)) (node (node (lf 5301723143) (lf 138551351017536) (lf 5301723143) (lf 5301723143)) (lf 12685090997) (lf 16443416725) (lf 8657969217)) (node (lf 48932092846103) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3473729)) (node (lf 12953329821) (lf 680003) (lf 1941613) (lf 3539321))) (node (node (node (lf 13355835527) (lf 16241680498) (lf 13355835527) (lf 13355835527)) (lf 1062952877763674252) (lf 114363102445710) (lf 9298276040562678857908)) (node (node (lf 114909770817679) (lf 15704342629) (lf 114909770817679) (lf 114909770817679)) (lf 12282388647) (lf 66526426767385) (lf 3457297)) (node (lf 3959644179) (lf 68723570860085) (lf 57731273482311) (lf 3195219)) (node (lf 1482915) (lf 56630151012359) (lf 139104396091597) (lf 10939924496))) (node (node (node (lf 1812062219) (lf 16644423800) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 16174948557) (lf 13872496542763149099064)) (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 66524816023577) (lf 14094516378) (lf 3309861)) (node (lf 121506572181645) (lf 139101174472891) (lf 66528037642343) (lf 3342691)) (node (lf 100617059360903) (lf 14564270279) (lf 13577380161131920359472) (lf 11678187544))) (node (node (node (lf 15944059559947) (lf 12483076154) (lf 15944059559947) (lf 15944059559947)) (lf 133603213598867) (lf 1744981) (lf 14020102025498824769596)) (node (lf 3691192343) (lf 106115288604825) (lf 16980353229) (lf 3424567)) (node (lf 157231907782670) (lf 1581121) (lf 132506789159081) (lf 3441009)) (node (lf 12416524425) (lf 15772278987) (lf 1666395090623021106) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 15906480269) (lf 139104933028083)) (node (node (lf 113809185431687) (lf 16241279043) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 5570617367) (lf 3227907)) (node (lf 119309428007061) (lf 103916399583387) (lf 1089997568963535010) (lf 3178821)) (node (lf 864779649611399312) (lf 1679561) (lf 68726792478797) (lf 3391869))) (node (node (node (lf 13745036271623) (lf 16912769148) (lf 13745036271623) (lf 13745036271623)) (lf 11745443982) (lf 44535523155985) (lf 1990887)) (node (node (lf 936836693155233932) (lf 16241279077) (lf 936836693155233932) (lf 936836693155233932)) (lf 35737953558581) (lf 16711885001) (lf 3522841)) (node (lf 10537361547) (lf 35738221977629) (lf 1612345848116297766) (lf 3424599)) (node (lf 1482925) (lf 113812943986823) (lf 8855504637150434525356) (lf 105562780467216))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 63225878470707) (lf 14027399313) (lf 16712016089)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 94300641436780481642561560) (lf 1567303803253391388) (lf 3260711)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 66527500754985) (lf 3506535)) (node (lf 1384489) (lf 15638077641) (lf 16175169768) (lf 113259898847256))) (node (node (node (lf 112710479126669) (lf 131953878499386) (lf 112710479126669) (lf 112710479126669)) (lf 8929061900174174208146) (lf 6241853525) (lf 139104127525053)) (node (lf 188435) (lf 7084382990303170461848) (lf 14832836769) (lf 3178809)) (node (lf 4362346525) (lf 11806492703664571351088) (lf 1925227) (lf 3359091)) (node (lf 1400875) (lf 1053955576194228362) (lf 134706483585203) (lf 113260167282716)))) (node (node (node (node (lf 4764852231) (lf 1876131) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 1504246261309063182) (lf 139104933028053)) (node (node (lf 783705509597364358) (lf 126457662455886) (lf 783705509597364358) (lf 783705509597364358)) (lf 1396146674501828646) (lf 188021991850006) (lf 3350935)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 860261) (lf 3293511)) (node (lf 811043) (lf 1876173) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 1425475) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446957) (lf 132505178595533) (lf 2039929)) (node (node (lf 1812111379) (lf 16912449637) (lf 1812111379) (lf 1812111379)) (lf 66524816023607) (lf 14832787659) (lf 3440927)) (node (lf 837755303000948874) (lf 68723839311901) (lf 15638257863) (lf 3211609)) (node (lf 1368103) (lf 1646665) (lf 62129722695729) (lf 128652524994576))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 92487031301390908245950482) (lf 1728595) (lf 1121530463204868280)) (node (node (lf 86321931657363) (lf 138555109113976) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719529) (lf 1810589) (lf 3309867)) (node (lf 2214813711) (lf 106115557073053) (lf 108807751456828358694338600) (lf 3309929)) (node (lf 7046766631) (lf 15638012041) (lf 1990771) (lf 128653061865496))) (node (node (node (lf 918828892453707914) (lf 113262583201856) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852171315) (lf 14832804051) (lf 139104060407996)) (node (lf 3691175943) (lf 1531963) (lf 120960776274080) (lf 3506491)) (node (lf 18143888220177) (lf 106115557171361) (lf 1630361895557480490) (lf 3277173)) (node (lf 10994736873683535806474) (lf 7315497035) (lf 1099011914909499570) (lf 128653330300956))))) (node (node (node (node (node (lf 1138823) (lf 1425443) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 14832738507) (lf 68727329415253)) (node (node (lf 43431850270727) (lf 131954281152576) (lf 43431850270727) (lf 43431850270727)) (lf 12685058227) (lf 14564368533) (lf 8658067521)) (node (lf 100065759912070) (lf 11584825526706189451290) (lf 1859683) (lf 3375425)) (node (lf 10805813401) (lf 12953518240) (lf 129758144512170) (lf 3408249))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 113813078204559) (lf 9298276040563618513076)) (node (node (lf 88520417992845) (lf 138552290541646) (lf 88520417992845) (lf 88520417992845)) (lf 101717107859607) (lf 5973286937) (lf 3383707)) (node (lf 1946378259) (lf 35738222026781) (lf 1941733) (lf 3457359)) (node (lf 10773348927599370633250) (lf 6912811079) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 900812294115631238) (lf 15704899690) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 16174948559) (lf 13872528070710125199448)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 66524279119897) (lf 120960373571738) (lf 3195173)) (node (lf 103914654638229) (lf 106115557187765) (lf 15503777959) (lf 3162467)) (node (lf 100617059377319) (lf 7047094345) (lf 13577380161132188991568) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (lf 133603213615283) (lf 14295916691) (lf 68726792364093)) (node (lf 1237015) (lf 106115288703129) (lf 16980353181) (lf 3309875)) (node (lf 157232310468630) (lf 9298023808194401697964) (lf 128108608430249) (lf 3342701)) (node (lf 12416524455) (lf 13893214411) (lf 1666395641519816786) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 12482723875) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 15906513101) (lf 112434528969722038816768052)) (node (node (lf 96216999387275) (lf 1876035) (lf 96216999387275) (lf 96216999387275)) (lf 16443187381) (lf 9003002018649834406036) (lf 3162371)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3506497)) (node (lf 10805780625) (lf 811075) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 113813011087502) (lf 2040051)) (node (node (lf 114908697043081) (lf 15705350250) (lf 114908697043081) (lf 114908697043081)) (lf 12282290327) (lf 12691900403601361141784) (lf 3375385)) (node (lf 3959644171) (lf 33539064438813) (lf 57731273252903) (lf 3342675)) (node (lf 1417385) (lf 6912794631) (lf 139104396091565) (lf 11678122000))) (node (node (node (lf 2885804043) (lf 16912859260) (lf 2885804043) (lf 2885804043)) (lf 63225610018867) (lf 14027432081) (lf 13872528070709319761976)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 1810525) (lf 3326245)) (node (lf 121508719730837) (lf 103916399665309) (lf 62129454243913) (lf 3408231)) (node (lf 127005875364007) (lf 15638012103) (lf 111225898279994892218925104) (lf 100065759117336))) (node (node (node (lf 24740957921293) (lf 15369453626) (lf 24740957921293) (lf 24740957921293)) (lf 6863008549520194945170) (lf 5973385299) (lf 14020102025498287898684)) (node (lf 204823) (lf 136902151184553) (lf 14832738461) (lf 3473719)) (node (lf 1318945) (lf 35738222010417) (lf 8855486620552901755048) (lf 3457393)) (node (lf 15637881001) (lf 13893197963) (lf 16443662563) (lf 102265050841116)))) (node (node (node (node (lf 1006706695) (lf 13825064995) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 1695823) (lf 139104664576213)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 31339772796967) (lf 188022394601542) (lf 3285391)) (node (lf 119309428007049) (lf 102816351084699) (lf 1089999767986790562) (lf 3227973)) (node (lf 319523) (lf 1745097) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 12215238710) (lf 22541666230281) (lf 22541666230281)) (lf 11745411214) (lf 62127843434569) (lf 1990839)) (node (node (lf 936836693155233928) (lf 16242221170) (lf 936836693155233928) (lf 936836693155233928)) (lf 66524279136309) (lf 14564270233) (lf 3244315)) (node (lf 12550643867) (lf 68723839311925) (lf 1612345848116068390) (lf 3473751)) (node (lf 1876141) (lf 127007486173319) (lf 9298226494919463764140) (lf 113259361976336))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 63225610002451) (lf 132505178546321) (lf 16712016057)) (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (lf 106115288719541) (lf 1810645) (lf 3309863)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 66528037642313) (lf 3178857)) (node (lf 3288670247) (lf 14027399305) (lf 16175169744) (lf 10201374744))) (node (node (node (lf 112711552966797) (lf 133053390143546) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 7852466261) (lf 139104597410012)) (node (lf 3691175943) (lf 9150449853405433594024) (lf 14832771233) (lf 3211577)) (node (lf 2214797329) (lf 11806492703664571351072) (lf 1630362445917470794) (lf 3391859)) (node (lf 58827831877675) (lf 1679437) (lf 16309313747) (lf 10469810204)))) (node (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 1504246261309030414) (lf 139104933028021)) (node (node (lf 927820697673220230) (lf 128656685744206) (lf 927820697673220230) (lf 927820697673220230)) (lf 1396146674501828630) (lf 1777753) (lf 3449251)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 893029) (lf 3244363)) (node (lf 1368227) (lf 1876181) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 13825851470) (lf 110511187370119) (lf 110511187370119)) (lf 62125695672337) (lf 114912858316945) (lf 66528306077785)) (node (node (lf 3422740499) (lf 16913309820) (lf 3422740499) (lf 3422740499)) (lf 66524279136297) (lf 14832787611) (lf 3473695)) (node (lf 1286173) (lf 68723570810909) (lf 15638257831) (lf 3244381)) (node (lf 56628540153895) (lf 5436416071) (lf 62129722499121) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 128655075131446) (lf 13624254603) (lf 13624254603)) (lf 92487031319405306755432466) (lf 7718215763) (lf 2072701)) (node (lf 99516339626131) (lf 106115288719513) (lf 16980353237) (lf 3326251)) (node (lf 2214780943) (lf 139101174472877) (lf 108807751488355205353373736) (lf 3342697)) (node (lf 3825606697) (lf 1663051) (lf 64329148555347) (lf 131951596797976))) (node (node (node (lf 1171471) (lf 12885729344) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 16443416787) (lf 1139544861982818492)) (node (lf 100615582834835) (lf 33539064487979) (lf 14765719712) (lf 3522875)) (node (lf 35736342732825) (lf 106115490054304) (lf 130307900334283) (lf 3309941)) (node (lf 102816082665643) (lf 6241787981) (lf 2007157) (lf 131951865233436))))) (node (node (node (node (node (lf 1204359) (lf 1425571) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 15906480331) (lf 68727329415221)) (node (node (lf 5301739535) (lf 133053792796736) (lf 5301739535) (lf 5301739535)) (lf 12148170901) (lf 16443482325) (lf 8658034801)) (node (lf 100065692762246) (lf 1414163272303001642) (lf 63229100089443) (lf 3408193)) (node (lf 106113677893777) (lf 581699) (lf 129758144315562) (lf 3424633))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 114363102478534) (lf 9150688575524852891828)) (node (node (lf 114908697059469) (lf 15435874405) (lf 114908697059469) (lf 114908697059469)) (lf 12416639143) (lf 8120901657) (lf 3424519)) (node (lf 1946378251) (lf 68723839311931) (lf 2007269) (lf 3490127)) (node (lf 1384611) (lf 6912860231) (lf 139104127639757) (lf 83572547584016))) (node (node (node (lf 900812294652502150) (lf 16107552880) (lf 900812294652502150) (lf 900812294652502150)) (lf 11216124826914660876304) (lf 14027448465) (lf 13872528070710125199416)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 35737953443865) (lf 14765670554) (lf 3227941)) (node (lf 121506840682637) (lf 106115557187757) (lf 1044962122311188646) (lf 3260771)) (node (lf 96218610196615) (lf 7047159881) (lf 13577380161132188991536) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 105565599039546) (lf 13624369291) (lf 13624369291)) (lf 102816619585683) (lf 16309182611) (lf 14020102025498824900700)) (node (lf 1677910035) (lf 136902151184565) (lf 16980353237) (lf 3359031)) (node (lf 157232310468622) (lf 9298010295745849426076) (lf 136905372803273) (lf 3285391)) (node (lf 11342766217) (lf 129206509478091) (lf 1666395641519816754) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 12483584058) (lf 1335443) (lf 1335443)) (lf 8633913991695816810658) (lf 14027432077) (lf 112434676543674628493180980)) (node (node (lf 113809185431691) (lf 15435874371) (lf 113809185431691) (lf 113809185431691)) (lf 12685058197) (lf 5973368903) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 133606435250403) (lf 3522881)) (node (lf 12953329817) (lf 630857) (lf 62129722712141) (lf 3219847))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 1712209) (lf 2040039)) (node (node (lf 720655664502898824) (lf 16107044965) (lf 720655664502898824) (lf 720655664502898824)) (lf 828762948696850582) (lf 16711885013) (lf 3424537)) (node (lf 10404224881745549475850) (lf 68723570860077) (lf 56631493189671) (lf 3359063)) (node (lf 1482921) (lf 98531217785703672605851654) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 63225878454323) (lf 132505178579089) (lf 16712114393)) (node (node (lf 12013723795) (lf 138554169589866) (lf 12013723795) (lf 12013723795)) (lf 94298575369917379513745432) (lf 68725718556701) (lf 3162407)) (node (lf 121508719730829) (lf 139100906021045) (lf 62129454243881) (lf 3424615)) (node (lf 127005338427527) (lf 13490512009) (lf 132507057856721) (lf 102264782405656))) (node (node (node (lf 86321394720907) (lf 126456320278586) (lf 86321394720907) (lf 86321394720907)) (lf 8929061901273753084066) (lf 6241820755) (lf 139104664527037)) (node (lf 3691192343) (lf 136902151184537) (lf 16980353181) (lf 3506487)) (node (lf 2214830105) (lf 35738222010401) (lf 9150634525732254580904) (lf 3482023)) (node (lf 15637749897) (lf 129206509461643) (lf 16443662547) (lf 105563585773596)))) (node (node (node (node (lf 1543626759) (lf 13825761358) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 43435743043599) (lf 139104664576181)) (node (node (lf 113811198697611) (lf 16912449603) (lf 113811198697611) (lf 113811198697611)) (lf 31339772796951) (lf 188022394601494) (lf 3293443)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 1876069) (lf 3293509)) (node (lf 352291) (lf 1876169) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 12483674170) (lf 40133852274697) (lf 40133852274697)) (lf 96218677297294) (lf 62127843434513) (lf 1892535)) (node (node (lf 936836693155217544) (lf 16643981413) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737953558569) (lf 16711884953) (lf 3359007)) (node (lf 12550627475) (lf 35738221912093) (lf 1612345298024710182) (lf 3490135)) (node (lf 1876149) (lf 113263121064070) (lf 9298240007367613317292) (lf 15369109520))) (node (node (node (lf 80396297311661228071944203) (lf 12214640694) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 63225878437907) (lf 16174948497) (lf 136905641238745)) (node (node (lf 14161436819) (lf 136355683172466) (lf 14161436819) (lf 14161436819)) (lf 101717107974297) (lf 1810637) (lf 3162411)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 66528037642281) (lf 3211625)) (node (lf 3825541159) (lf 15638143177) (lf 16175136976) (lf 15369175064))) (node (node (node (lf 918820095555379338) (lf 136351925076026) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825639475) (lf 7852499029) (lf 139104597409980)) (node (lf 188423) (lf 9150418326558640242840) (lf 14564335777) (lf 3359035)) (node (lf 4362346521) (lf 11806492703664571285536) (lf 1630362445917470762) (lf 3424627)) (node (lf 58827831861259) (lf 5436448843) (lf 16309313715) (lf 15369207836)))) (node (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 1504245711217672206) (lf 136905641074869)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 1396146674501730326) (lf 8120901717) (lf 3482023)) (node (lf 7969822190145161576584) (lf 1548349) (lf 958565) (lf 3342667)) (node (lf 1400995) (lf 125358554317000) (lf 110016824881924623227781164) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 1425509) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 14027448521) (lf 66528305946681)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 66524279136281) (lf 14832722075) (lf 3490079)) (node (lf 33537051025429) (lf 68723570745373) (lf 128108608413863) (lf 3342685)) (node (lf 56628540137479) (lf 5973286983) (lf 70926084153425) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 102816619602099) (lf 7718199315) (lf 70926889558125)) (node (lf 117110136283283) (lf 136902151184567) (lf 14832803997) (lf 3211569)) (node (lf 1812127759) (lf 139101174472861) (lf 136905372803303) (lf 3391851)) (node (lf 3288670217) (lf 58829174317131) (lf 64329148555315) (lf 133051108442136))) (node (node (node (lf 1140973579) (lf 15369502784) (lf 1140973579) (lf 1140973579)) (lf 7852204085) (lf 14295916693) (lf 3129472)) (node (lf 100615582834823) (lf 33539064487963) (lf 14765654176) (lf 3277117)) (node (lf 35736342732817) (lf 12953551032) (lf 130307900334251) (lf 3342709)) (node (lf 96218878664843) (lf 7315529805) (lf 68727597867123) (lf 133051376877596))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 13758980237) (lf 68727597867093)) (node (node (lf 5301723147) (lf 136352327729216) (lf 5301723147) (lf 5301723147)) (lf 16443154611) (lf 14832803989) (lf 8658034753)) (node (lf 1253401) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3440961)) (node (lf 10805813393) (lf 614467) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 11208351879) (lf 16241279011) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 114363102478478) (lf 9298262528114529304756)) (node (node (lf 88520417992841) (lf 15436914790) (lf 88520417992841) (lf 88520417992841)) (lf 100617327796375) (lf 66526426865689) (lf 3457291)) (node (lf 3959660571) (lf 33539064504349) (lf 1892455) (lf 3539279)) (node (lf 1417379) (lf 5302181895) (lf 139104127639725) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 16241770610) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 132505178595473) (lf 13872528070710125068344)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 66524816023593) (lf 14765605018) (lf 3260709)) (node (lf 121508719763613) (lf 106115557187741) (lf 1908841) (lf 3309923)) (node (lf 127005338443943) (lf 14027399367) (lf 13577380161132188794928) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 113262180548666) (lf 13624500363) (lf 13624500363)) (lf 133603213631667) (lf 133055135768722) (lf 14020102025498824900668)) (node (lf 1677910023) (lf 136901614280857) (lf 14832803997) (lf 3408183)) (node (lf 157232310435854) (lf 9298023808193998979228) (lf 136905372803241) (lf 3375473)) (node (lf 15637749927) (lf 15772262603) (lf 1666395641519685682) (lf 11678220316)))) (node (node (node (node (lf 89070240874630) (lf 12885426211) (lf 89070240874630) (lf 89070240874630)) (lf 8633859947400709554314) (lf 15906611405) (lf 112434676557187076642734132)) (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 16443220149) (lf 5973270551) (lf 3195139)) (node (lf 101715094462601) (lf 103916399648923) (lf 1053968771944571042) (lf 3547567)) (node (lf 12953329809) (lf 11953940565911115726914) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745444006) (lf 62127843434573) (lf 2039991)) (node (node (lf 936828446616682632) (lf 16108003440) (lf 936828446616682632) (lf 936828446616682632)) (lf 1515577) (lf 14564368537) (lf 3490073)) (node (lf 10537361555) (lf 68723570860061) (lf 1612345848116297798) (lf 3408215)) (node (lf 1876137) (lf 127007486189767) (lf 9298240007368016167116) (lf 102264245534736))) (node (node (node (lf 2885902347) (lf 105565330604086) (lf 2885902347) (lf 2885902347)) (lf 32439284424723) (lf 16174948553) (lf 16712114361)) (node (node (lf 14161207443) (lf 133057014022256) (lf 14161207443) (lf 14161207443)) (lf 94300641405253634983526424) (lf 68725718491165) (lf 3211559)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 66527500755017) (lf 3457383)) (node (lf 8486322021408760414342) (lf 14564335817) (lf 132506990739664) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (lf 8929043885775664726162) (lf 7852433491) (lf 139104664395965)) (node (lf 3691175955) (lf 136901614182553) (lf 14832836817) (lf 3522871)) (node (lf 2214830097) (lf 35737953509409) (lf 9150666052578913616040) (lf 3539313)) (node (lf 1044936279962468488) (lf 15772246155) (lf 16443662515) (lf 10469531676)))) (node (node (node (node (lf 2617368583) (lf 1876003) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 1504246261309063238) (lf 134706483601589)) (node (node (lf 113811198697607) (lf 15369617486) (lf 113811198697607) (lf 113811198697607)) (lf 30239992635415) (lf 188022394503190) (lf 3326211)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 827491) (lf 3342661)) (node (lf 417827) (lf 1745101) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 84122371432583) (lf 12886327360) (lf 84122371432583) (lf 84122371432583)) (lf 35737416605713) (lf 14027448525) (lf 136355684073654)) (node (node (lf 1204243) (lf 16644874360) (lf 1204243) (lf 1204243)) (lf 35737953558553) (lf 1117012018828214424) (lf 3408159)) (node (lf 12550627467) (lf 68723839311917) (lf 128108608643239) (lf 3539287)) (node (lf 1026919682631073954) (lf 126457260597382) (lf 1974385) (lf 126453501706256))) (node (node (node (lf 9597722763) (lf 15369420854) (lf 9597722763) (lf 9597722763)) (lf 92484965266054652776169490) (lf 8855378520966094717072) (lf 136905641238713)) (node (node (lf 7748434236364146507923) (lf 138554706460786) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297269) (lf 2072797) (lf 3244331)) (node (lf 2214813719) (lf 139101174472885) (lf 108807456308923179341512744) (lf 3260777)) (node (lf 2751782921) (lf 14564270217) (lf 132506990739664) (lf 126454038577176))) (node (node (node (lf 918828891648401546) (lf 138550948364346) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074931) (lf 14564368595) (lf 139104597278908)) (node (lf 450583) (lf 9150449853405299277976) (lf 14765719760) (lf 3391803)) (node (lf 4362346513) (lf 11806492703664302850080) (lf 1630362445917274154) (lf 3178869)) (node (lf 10994520700901422022666) (lf 6241755211) (lf 16309182643) (lf 126454307012636)))) (node (node (node (node (lf 4765048839) (lf 15704342563) (lf 4765048839) (lf 4765048839)) (lf 12684992683) (lf 114912858300559) (lf 139104664330421)) (node (node (lf 82209907429036952849072140) (lf 133054732320846) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1396146124410372118) (lf 5973385241) (lf 3514795)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 1876195) (lf 3408207)) (node (lf 1466531) (lf 1630279) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 1876142) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 132505178595529) (lf 70926620893241)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 35737953542169) (lf 14161633435) (lf 3522847)) (node (lf 103914654638235) (lf 95507501207548606221221916) (lf 15504007367) (lf 3318163)) (node (lf 10846928731713944436742) (lf 7047028807) (lf 70926084153393) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 100617462112403) (lf 12470512450370236071954) (lf 68727329366109)) (node (lf 117108525703317) (lf 101717107875993) (lf 16980353229) (lf 3162419)) (node (lf 1288047087359016974) (lf 139100905971869) (lf 132506789404873) (lf 3457387)) (node (lf 7046832169) (lf 58829174300683) (lf 64329148424243) (lf 136349643374616))) (node (node (node (lf 43431850270731) (lf 126456722931776) (lf 43431850270731) (lf 43431850270731)) (lf 4094074901) (lf 14832836821) (lf 8658067577)) (node (lf 83573018345606) (lf 33539064422427) (lf 14497218720) (lf 3326269)) (node (lf 88521223381137) (lf 106115490054304) (lf 130307900137643) (lf 3252619)) (node (lf 129204361732267) (lf 7315628109) (lf 66528306159701) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x236e3d58243106d 0x23761c2838b0a5d 0x237e0c981990a61 0x109a470c3cf0739) (w 0x1722471c42b078e 0x1e6435a48e591b6 0x58c473c7030d6b 0x23ae3cc870291d3)) (q (w 0x1c2a386c6a10e19 0x1c2e35e83770d3e 0x1c1c476c7870f09 0x1da63c387688e0f) (w 0x152432147858f0a 0x1a8c3cb867c91df 0x23c63cc87968d47 0x1b2237ac7990de9))) (q (q (w 0xe3c0d187150e7e 0x23d634e874e91e7 0x23c43c048f78a6a 0x23bc47cc67d11e3) (w 0x23f61f484c091f7 0xe7247fc40111c1 0x1afa21dc43b0882 0x1dfc3b044418d42)) (q (w 0x166e0d1859b0d8a 0xc52480c2070469 0x1e8433e490384ce 0x19f435087a2920b) (w 0x1fea35fc6bf120f 0xe7c21449098646 0x23962a488e49217 0x24360cf8269001d)))) (q (q (q (w 0x1b7a487c4450851 0x68c12c86c10f16 0xf2c29e856c84b3 0x244619283708dbf) (w 0x244e11880610b09 0x245610f82210ce9 0x222248bc6f50e05 0x167c2e7491989ae)) (q (w 0x1fc41f487f89237 0x13f423b88fe923b 0x247e26384c509f6 0xe3c39d877f0e25) (w 0x167c2c0471389a2 0xdd447381668e77 0x248e17181b69243 0x1e7c492c76d0e45))) (q (q (w 0x13fa493c67d0836 0x1d043924929889e 0x1a6e34d86e88e4b 0x1ba63c887930e09) (w 0x1adc37bc7930ded 0x24b6418800e9257 0x3a408c811001d 0x10f41ce480d901a)) (q (w 0x13fc27484e5125f 0x1354497493189f6 0x1e763ce867c925f 0xe74274843709f9) (w 0x24ce49884b3095e 0xe72483c9070ddd 0xe0249ac4e909ca 0xba4491493786b6))))) (q (q (q (q (w 0x137c1f184c69247 0x24ee0e5822e9273 0xe7249ec4d7123d 0x21f443c893f886e) (w 0xe7440c800e9283 0x1b963cc86e49033 0x1c0a383c7070c8d 0x1a7c37649438dca)) (q (w 0x251e35e829d128b 0x252629185250ce5 0x1ae44a5c7870e61 0x1cb24a7c497129b) (w 0x254e3c089518f32 0xa7a4aac69b0d71 0x3a4abc6bd128a 0x252c39048099012))) (q (q (w 0x1e424adc49712b3 0x1a7c35e495d8f26 0x1af6475872c8d3f 0x68c379878d0d85) (w 0x22ec418892292bf 0x5824b0c3450692 0x1a4c3704161929e 0xe3a349c6c704b6)) (q (w 0x67c18a49638e22 0x149433a4965833a 0x259449189678a46 0x22ec41881b69247) (w 0xb8c17489231063 0x68c34c86ca9247 0x1b2e1a2837c8d33 0xc524b2c349062d)))) (q (q (q (w 0x81c117496980c6 0x1b9e37b86e692d7 0x57a4b6c44f1269 0x19fc443415f92aa) (w 0x25b442e496f8d06 0x221a4b6c85710c6 0x1aea4b8c6850d12 0x25d620d8973924a)) (q (w 0x25de3f086810fb5 0x3824bcc18d0705 0x38614684870296 0x121e41d897502cd) (w 0x10a421280610131 0x25f64a7816692f7 0x1302062c0c501c1 0xc8c400497f87d6))) (q (q (w 0x23ac3cb4981864a 0xce4475c67d06ea 0x21b419187f69307 0x1ff41918872930b) (w 0x1f9c19c884a930f 0x174c110822e9313 0x1524299498b8886 0x1c2e3858166931b)) (q (w 0xb3e45a895f059d 0x3a4c7c805001d 0x8141184815902a 0x15b24c9c0951323) (w 0x26562e985d107a2 0x1fda4cbc1c30465 0x1e824ccc86d024e 0x1afc0b347a18e82)))))) (q (q (q (q (q (w 0xd0c12e83149337 0x267e1ea85d4933b 0x1a743b549a1879e 0x26961d984289347) (w 0x269e0d581b105e9 0x1dc23bac7870ee9 0x102c2d947718f32 0x6bc0f585d50ba2)) (q (w 0x6ac0d882f29353 0x132420183f09357 0x1ba41b949ad898a 0xa241b246e98cd2) (w 0x26c629185b2935f 0x26ce1408289062d 0x1a2a3c1c95d0f05 0x436089b58f16))) (q (q (w 0x17fc32349b78346 0x1dce3c987728bff 0x22024dcc3d70085 0x15ca4ddc8cb0572) (w 0x1a2c00049bd87b6 0xf1c1db468b8d1a 0x26fe2fe85e68d1b 0x94418286e7053d)) (q (w 0x10ac34684268dcf 0xadc15c87de8d1b 0x270e1b2837c9383 0x20da4e2c1ab035a) (w 0xe724e3c8330572 0x1a8437d49c9887e 0x1bee2fe86688d43 0x272e0d0851f0a21)))) (q (q (q (w 0x273603180650b0d 0x161a4e7c3e90855 0x192a4e8c05f00c2 0x167c2c149d38a92) (w 0x1a7634e870893ab 0x8ca4ebc5fb0ce5 0x81c11849d9805a 0xddc34e876a93b7)) (q (w 0x19da4eec5c70d3b 0x19ca4efc5fb063a 0x18ac28849e18b3e 0x18d428849e38c5a) (w 0x24d426045118c66 0x279e240862493cb 0xaf4074815f0535 0x178c2c489d682bf))) (q (q (w 0x27a609a84c493af 0x8c23afc76d0ebd 0x18c11a49eb843e 0x27be128830693db) (w 0x119a3aec7930eb9 0xb641be49f188f6 0x27d62c4867893e7 0x173a4fbc6a10609)) (q (w 0x16242e749f98abe 0x27f6242867893f7 0x24ba4ffc5fd1145 0x13ec27f892f89a6) (w 0x280e22184f69403 0x7ba502c3490ced 0x21120f7c3cd0796 0x162c3354a0791b6))))) (q (q (q (q (w 0x282e15e88869413 0x25023a6c7870e99 0xe724a0c879087a 0xcbc3f64a0d89aa) (w 0x284623f839c941f 0xe72509c4d50981 0x110c2e94a158902 0x2866258839c942f)) (q (w 0x131250dc3c90739 0x283250ec31b01aa 0x12943234a0d89a6 0x21fc2828880943f) (w 0x275e4eb85729443 0x109249fc43d127d 0x1f1c0074a238886 0xe0c14483808f8f))) (q (q (w 0x44da8710944b 0x93c4db49b5871e 0xa3c3144a278492 0x69400746298cde) (w 0x28a6227839c834b 0x28ae27f840909f5 0x28b61c88397096e 0x13ea133c2670635)) (q (w 0x19ca517c4fd079e 0x11dc2604a318902 0x7be0f783b69467 0xe72287c51f0a1d) (w 0x1092020c1af0082 0x20ec49f8a3587d2 0x20fc2868841074a 0x135c33b450d873e)))) (q (q (q (w 0x1a4e34981a2946f 0x28e626484030989 0x13f251dc0eb02c5 0x191a51ec18f0896) (w 0x17f451fc67d11e2 0x290e49583089483 0xfc2522c1271476 0x291e26284c100ca)) (q (w 0x255614d895502cd 0x2926341833906e5 0x17c614385f10c49 0x292e343870706e5) (w 0x13dc27d818708ad 0x16ca526c3970726 0xc042f445b3881e 0x162c2b94a4f8af2))) (q (q (w 0x294e0c0837e94a3 0x1db43cfc79f0cf9 0xe723a7c74f14ab 0x175252bc4b3095e) (w 0x2966164864b0a8e 0x28a250cc4ad1431 0x49c0b14a298892 0x1e940b787c294b7)) (q (w 0x2c4011804494bb 0x1742134023816a 0x16942c040b180ca 0x29861f7858694bf) (w 0x1cd2483c9070535 0x29543914945928a 0x58a532c41d14c7 0x167c4254a678d7e))))))) (q (q (q (q (q (q (w 0x29ae042899a94d3 0x1a1433f8a691089 0x12544a6816694d3 0x253e4a7816294db) (w 0x1e6c33e4a6f81ee 0x29ce3c8879314e3 0x1ec4cd4a758cce 0x19f43d0873494ef)) (q (w 0x29e61d287a1892e 0xe0a53dca730cc9 0xd1c5294a7d85b6 0x1e443c9879a94ff) (w 0x1c5e38b838e8f23 0x14ba3c9c0f70f41 0x1d3e42285490e9e 0x24ca3cdc42d09ed))) (q (q (w 0x29543b54a81831a 0x1cd252ac5c30ed7 0x1e443354a838e82 0x62c27f47918cfa) (w 0x2a1e2168416950b 0x121a544c3a50f25 0x10b43d5808501ee 0x13ec27b816b0316)) (q (w 0x1a843d14a8b9076 0x2a3e33e830b151b 0x1bba548c4d30981 0xaf448346ef8e1e) (w 0xcbc3f34a9381da 0x2a5e52c8836952b 0x243441a832f0f21 0x137424287e70bf2)))) (q (q (q (w 0x2a2c3e44a998996 0x1e4c54dc49b094a 0x17e254cc8491532 0x136c30984c501a2) (w 0x3c1d28a991096 0x20cc1f483ef1076 0x2a442bd86330c56 0x2a664208589100a)) (q (w 0x2a7621380290849 0x105c25280ed12b5 0x13dc545842d0f92 0xf6c1f4883b074a) (w 0x210424084850982 0x18ac42486331066 0x2a7e157838292b7 0xdfa550c4431539))) (q (q (w 0xdf44e34aa3831a 0x1d04376829b055e 0xc3c07b84970e6a 0x1f22187c2471066) (w 0xa14549848b095e 0x131454d830f04d6 0x20ec12383a509a6 0x2a442bd83e90bf2)) (q (w 0x18ac419884912b6 0x210454c80050c66 0x2122187c631100a 0xc3e1878a690c56) (w 0x20162128a9d076d 0x12d43e480eb0f41 0x1014260495b8936 0xc3c1ce8a91881e))))) (q (q (q (q (w 0x3dc0b1430f907e 0x103c20584f69533 0x2a9e0c587c8954b 0xe3c3a1878b0e21) (w 0x14bc21986070a16 0x1e043a885c311de 0x1cd43cc87410ece 0xe942a484930e5a)) (q (w 0x1cb6230839c8e23 0x170a39ac5490a5d 0x124c21787310ed2 0x1c462a483a50e22) (w 0x1cb2398c18b0f55 0x3dc14d47518b42 0xe9454d87108ed3 0x102c402884b1076))) (q (q (w 0x20e420285a5081e 0x16242b8883d1006 0x21144248a691082 0x29a60c687c88e23) (w 0x271e41989c7057a 0x176441f87110e59 0x20cc318830f08b2 0x1252388c62b0c66)) (q (w 0x26241b94aa981ee 0xc3c3a887109557 0x1844339430f907e 0x1a0442589350e23) (w 0xf944024751907e 0x20da1f2c39d127e 0xf9c5094aad9312 0xe3e38a838e9427)))) (q (q (q (w 0x1c5633e88f10c95 0x23c6164817b06e5 0x14bc29a81d90ab5 0x1db435d8164955f) (w 0x21420d87238e46 0x2ace09b84c89563 0x2112546ca8d0cf9 0x1d3c4204ab591f6)) (q (w 0x2ad655a88408e9f 0x1e640c6876711c9 0x19f425287970f92 0x1e5e4228841156a) (w 0xc1a3ccc4db0ce5 0x1cc427c4a8d951a 0x1e62398c42d086a 0x19fc4258ab78c26))) (q (q (w 0x2aee1d2874e9573 0x2144934abd9076 0x2afe0d58994924f 0x2a22560c31d06f9) (w 0x18cc41984d31536 0x20ec1d2862b1092 0xe944934ac39082 0x13f423f84fe924f)) (q (w 0x2b1e26988fc958b 0xd1c18b4ac39586 0x2b2e0f5837c9593 0x19ca544ca891081) (w 0x28a42e94acd926a 0x10244028abc959f 0xf9c2c084c10a06 0x10242604abd9082)))))) (q (q (q (q (q (w 0xe7455e85d30802 0x2124187883f1586 0x2b3c4224abd8c56 0x212455e86851572) (w 0x2ae6187883f0c56 0x2ae22aec55d0b9d 0x63c3d54ab98c62 0x59255ec085106e)) (q (w 0x1a144244ac3810a 0x2143d547518ea2 0x143e0d0850e959f 0x1882138c19f04e1) (w 0x149431246218a4a 0x189e29286268c4b 0x9ba289c1a10a25 0x674105426f833e))) (q (q (w 0x8360ce820c8417 0x83a108c19d0421 0x66c0e7420f833a 0x1b7e29086de839f) (w 0x9b2311c5250c45 0x67c135426d833e 0x16c629185b084d7 0x15ba2b5c5210ad5)) (q (w 0x148c2da456f8a42 0x16be29185ae8b6b 0x281a2b6c5210ad9 0x14944f34a0786d2) (w 0x278e0d089e293cf 0x17c2288c1a10a21 0x121431445f18a4a 0x7e60ca81f88c53)))) (q (q (q (w 0x155a477c68511dd 0x147430645578a32 0xf861c383e08c1b 0x156a2acc5190ab1) (w 0x1474307455b8a32 0x182e28e860a8c1f 0x95a12dc19704b5 0x64c0df4257832e)) (q (w 0x167628d859c837f 0x117a2ccc51b0b31 0x6540fb445f8712 0x7060c981c083ef) (w 0x14221d6c3850759 0x66428345098332 0x142e0cc850a8a0f 0x962491c9611245))) (q (q (w 0x20ac1674259832e 0x25862738a4c859f 0x24c1c6831305 0x1a5c00046958d2a) (w 0x1a3e34780008d2f 0x82000c6910001 0x1a9c02a40218d4a 0x1a4636081a280ab)) (q (w 0x68a352c6c30345 0x1b1c0d146a78d8a 0x68e36481a28d83 0x1ab233ec7a30cf9) (w 0x1e1c01046ad8f0e 0x1aa63b686a88043 0x1aba02ac76d00a9 0x1c3c35846af8e82))))) (q (q (q (q (w 0x1b0e3c587428d63 0x1b52362c78b0d99 0x1e3439446c78f16 0x1a3e3c6868e8d93) (w 0x2352c78d0d49 0x1dfc35340018efe 0x1b363b287448d4f 0x1d5a368c7650da1)) (q (w 0x1d9436046d58eca 0x1c3e39f87188d83 0xe3a34ac73f0d29 0x1c0436d438f8e7e) (w 0x1bfe38086fe8db7 0x3a34bc7010d2d 0x6a4007419b8336 0x6860d0800e8353))) (q (q (w 0x3a0cec19d001d 0x69c007419f833e 0x1c0640e800e834f 0x3a38cc829001d) (w 0x1f940074729904a 0x1d06416800e8e7f 0x3a3a1c821001d 0x1c0db400f8f52)) (q (w 0x2e00581b6800f 0x1422006c00d036d 0xe2c28341b78716 0x14261c5850a8a0f) (w 0x141a0dbc517036d 0x145c28445078a2e 0x142e28f85128a13 0x17c2289c1e70dbd)))) (q (q (q (w 0x149431445f188f6 0x1b7e34189108c53 0x29123a2c68511c9 0x20fc396475782da) (w 0x12741c7472d9572 0x2a6c54447658942 0x20ec33f8403074a 0xf9442485811096)) (q (w 0x18ac2f98833159a 0x1cb41cb86330bda 0x2ae4187883f1082 0x2b34425430f8c62) (w 0x15242e185890b16 0x1cb61878843107e 0x26c40d5856d0ba9 0x1dfe1b586448edb))) (q (q (w 0x25743c085c50cce 0x1e7c53886a31346 0x2c003819e8f0f 0x112439688448f17) (w 0xc8c1b9478d885a 0x1ea620785d28f47 0xdda3f2c3c111e5 0x16a42e9481d8592)) (q (w 0x153c2a888f29043 0x20a654a8668904b 0xc6c18b821f041d 0x20b63518702841f) (w 0x25f2472c76b0b8d 0x1a543714911810a 0x191c4a984948dc7 0x29161f1880492a7)))))))) (q (q (q (q (q (q (q (w 0x102c22487511089 0x1ae4476864a8ea3 0x6343e48a3b094a 0x236c34e4a4d82d6) (w 0x271c52688370e8a 0xa6a34ec54902d6 0xaf4123876f0dde 0x1f242fc872d01da)) (q (w 0x1a7450084af0902 0x10b42218445108a 0xc3c2878841107e 0x18ac42486331066) (w 0x1a7c51d469d88c2 0x3b4123829b0dda 0x12bc24087c90bf2 0x2b1427b816b138e))) (q (q (w 0x18ac424850f0d3a 0x1314090830f148e 0x20fc1ce84d308c2 0x9aa34ec6331066) (w 0x17e41ab834901a2 0x212c41b86130cee 0x131434e867f0d0e 0x20fc1ce846109a6)) (q (w 0x2124319830f0a1e 0x2084422426b8c56 0x1d4433f86851096 0xc3e135862b1092) (w 0x13042f6876b0f19 0x135431588490802 0x1eac07b89108d3b 0x126c25b83a50316)))) (q (q (q (w 0x13f427b883b02d6 0xc3c26a869d148a 0x18ac419826b072e 0x1072135c8410c66) (w 0x18c4135430f8e46 0x29443af879e84d7 0x16c234ec843108a 0x1d4633b872d844a)) (q (w 0x236c2e3476b8f32 0x1e3619b86988edf 0x244646d898906e9 0xe9c526c3a11369) (w 0x2a561ac83809513 0x10b422a8acf0831 0xb2421a89dc9537 0x61c3e487ab11b6))) (q (q (w 0x27760b588370306 0x1eac55cc0eb14d5 0x1d22567c7c9159b 0x61c27e4ad18d2e) (w 0x2b56275844b15a7 0xdd256bc82d06ed 0x1a5c3954ad98e06 0x34003898e95b7)) (q (w 0xb1c4db4add8016 0x1f40788331066a 0x58c1ba8377002a 0x1a8c34f870302ca) (w 0x106256fca07120a 0xaf451f47238e46 0x21421a872295c3 0x2b9603d816495c7))))) (q (q (q (q (w 0x1e42573c1f311e5 0x2ba642188450b16 0x25f2571c17315c5 0xd2433c4aeb81d6) (w 0x2b061578ac095db 0x23aa472c58b11c9 0x4cc41a4aef940e 0x29241b987e7064a)) (q (w 0x1f22578c2c902ea 0x11642624af39476 0x130257bc12115eb 0x1afc51d4af98802) (w 0x2bf618e838095f7 0x20e04183a90835 0x2aaa1d4ca730cd1 0x134c1ce4aab8e1a))) (q (q (w 0x3b44a94aff907e 0xb941758adc92a7 0x20b41b94b01907e 0x19ac2c485d29607) (w 0x2624538895d160b 0x2c2621a87aa960f 0x18400183b70851 0x2c361a383809617)) (q (w 0x3ac24a86bd06ed 0x20dc3e484a50592 0x61c0c4818311b6 0x11ec33b46bd82d6) (w 0x2c4611085b4961f 0x66a589c5810b0e 0x2a0c24a4b15804e 0x2c660758905162f)))) (q (q (q (w 0x12524a9c2bd12a5 0x1e044a88b1b81d6 0x3ac0b98a6c963b 0x2c743234b1f894a) (w 0x191a58ec2c90bfa 0x1c343c0837313be 0x59a590c73712a2 0x1d542ab4b23810a)) (q (w 0x2b4428347558d4a 0xe94042816095a3 0x242e03d890a82c3 0x20f4262812115bd) (w 0x2c963d588031072 0x2bbe0b5833915dd 0x3d4078807d15a1 0x18ec0b181650bc6))) (q (q (w 0x131c3a285cb0242 0xfa435a87711346 0x16c438187090ae2 0xc74112858906ea) (w 0x2bbc4258a370ce6 0x1f9c592845908f6 0x20dc46d87ab08ae 0x1f240c6818b0306)) (q (w 0xe744018839094a 0x9ac4238aff107e 0x172e216816b108a 0x2aaa384c82d15e1) (w 0x116424a87371642 0xb2457d8121098a 0x62c41b87c901d6 0xe7422b8961031e)))))) (q (q (q (q (q (w 0x13dc2e5816b107e 0x1f9a3a2caff09f6 0x6340c1883715be 0x5ac4018839107a) (w 0x19f42208af30f56 0x11140b584c50242 0x59403d842a8ee3 0x131c2498121073e)) (q (w 0x1c0c1f486b512a2 0xc7411283750b62 0x2bbc4258a370ce6 0x5ac0c6883711b6) (w 0x116435e87e7088a 0x1f2235ec8450ee2 0x116423d86bd1632 0x13dc2e587450ee2))) (q (q (w 0x2bfc41f839d09f6 0x2c454e898e8b97 0x172c42444bf897e 0xa6c2ef86468b97) (w 0x23b431a8833138e 0x2c7c35c88410d36 0x3ac0428a3b02c2 0x5ac0c687c9094a)) (q (w 0x1d1635f8ac28d7b 0x2c7a3b8c12102d6 0x20b60c687c9010a 0x258648287251535) (w 0x1dc426383db1076 0x1eac27d8a031076 0x2bfc3b8c4f708aa 0x18d441945cb8b96)))) (q (q (q (w 0x17f455a8ae1131f 0x3ac0b68a669537 0x12c00c89b69557 0x155412a824d042a) (w 0xc1c1848419082e 0x1a8439285c30b8e 0x1a8c33e89050ece 0xc741a48589106a)) (q (w 0x2a6c4258a370ce6 0x21144018839107a 0xc740ba8b0295a3 0xb24384884b146e) (w 0x2b4421684fc8e13 0xf6c41d8709106e 0x2b7e26281210982 0x1eac577c1731475))) (q (q (w 0x19f422084fd088a 0x2b7e262812115be 0x20dc0c78b0915a1 0x13041ed883b0e12) (w 0x2b7c42284c50242 0x2b7c0b58afa8e13 0x2b4626281210936 0x13f40c786bd0f55)) (q (w 0x2bc235ec12112c2 0x1af441b82c90e0e 0x291c4f0884b0bfa 0x13041ed84c51076) (w 0x62455587e68d7b 0x1ae44768a588e0f 0x5ac38388371476 0x2b4435e844309fa))))) (q (q (q (q (w 0x120426287c90242 0x172c24d8477095e 0x212457f883f073a 0x2b0a2e5c26b108e) (w 0x1eac3f38707824e 0x25860b5818f0312 0x1cf4122870709a1 0x164435286990dba)) (q (w 0x76c10d82c10b16 0xdd41b986690cce 0x11044b08837064a 0x1a8c33e87030f1e) (w 0x17f40b58803107a 0x165c2ca88f29557 0x1e0454f864a95bf 0x199c18e837e95e3))) (q (q (w 0x2c261a2838095e7 0x172c2568aff09f5 0x266a58cc83f073a 0x1d443394b2181d6) (w 0x131a592c6190ea3 0x2ca61ed8b278242 0x1302595c6190ce5 0x126420b845907b6)) (q (w 0x24144a58725165b 0x2a2c3e480ed0f3a 0x13dc216883b074a 0x20cc3168841095a) (w 0xfa45894a8b8c5e 0x2cbe0908a989627 0x141434e83db098e 0x19f42208b131086)))) (q (q (q (w 0x82a598c16b0cb6 0x131c2c389cd0622 0x19cc11285b107d2 0x2cc442586190cee) (w 0x21044198a8b1406 0x2c64316862f13c6 0x12b457f826b108e 0x2a2e41f839d0b96)) (q (w 0x1f2257fc32511d5 0x60c41b88db103a 0x19e240ec16b0312 0xa3c3124b19851e) (w 0x48412383169663 0x2cd654d87c89667 0x2cc63398b310cf1 0x155a56ec83f15b9))) (q (q (w 0x155e51f864303c2 0x28c259bc5050ae5 0x2ce65988a3188fe 0x15542e481db0c89) (w 0x16663b085989677 0x17423b0c35d0701 0x1a5a59ec5d307a2 0x106c20b804d002a)) (q (w 0x2cfe2af85d4809b 0x2f422f804d0e55 0xfc2026c493092e 0x864333472b880a) (w 0x9d40d185970b8e 0xe3c3a385070bca 0x290459d86430aa6 0x1e7447687750bfa))))))) (q (q (q (q (q (q (w 0x1e7c4d18a7112ba 0x2d0431888469683 0x200c41c883d0ae2 0xa544c74b419082) (w 0xf9c2c0498f8bce 0xfdc2b94b438b42 0x263c24a4b4587fe 0x2d1e34c875a931f)) (q (w 0x131a31ec63d0bcd 0x10625a4c13707de 0xd2418c4b4b87b6 0x2d3e141826e969b) (w 0x246a5a8c31b0632 0x119a5a9c3cf07aa 0x284c5aac4c701a6 0x2d5e1cb84d507ce))) (q (q (w 0x126c25986bd0f91 0xe4c41f8a2909ee 0x25842ca876e8d7b 0x13dc27d8b4108a2) (w 0x1c243e48a570e62 0x268c33e8441107e 0x23b42fe88ef0f3e 0x172c35e88450f3a)) (q (w 0x263c22d84131092 0x252c2fe8ab5147e 0x172c35e879d0eea 0x199a384c4131092) (w 0x1d9434c8595065a 0x141c12687470e92 0xe9424685e30bce 0x1f2439884171676)))) (q (q (q (w 0x20e441e849b094a 0x1c24398c5fd1006 0x23b44ae87251346 0x29c4482879f0eea) (w 0xf6c35e88450f3a 0x15c442484130982 0xcbc1d447098b96 0x17f426584d90fce)) (q (w 0x20b43d543a99092 0x1f2458e8837031e 0x247c27b849b0966 0xe4c424883f1452) (w 0x2ad44c78a3e8edf 0x257439289a30e62 0x1e7c4a5877511da 0x21143ce8a71120a))) (q (q (w 0x34c26383db0ede 0xea4384845908ce 0x2d5c2e583930c42 0x212442588470bfa) (w 0x28a427e43a98ae2 0xe944c788408e13 0x126c22d85ff0926 0x112438484f71556)) (q (w 0x21242fe883f072e 0x1e7447687751296 0x119c069876e8e63 0x291c1c9876f88b2) (w 0x211c20987310b96 0x119c26045cb9086 0x100409783970e63 0x28bc27e891f1516))))) (q (q (q (q (w 0xc943f388370312 0x21142c58667065e 0x211c2fe883f0b96 0x210c538895d1092) (w 0x132c26c88288b97 0x212442385fd0b96 0x212c1d48a7112ba 0x258454b43a9906a)) (q (w 0x19f43ce844111da 0x13dc24d84b30f92 0x212441f87091452 0x281a2e5c26b0726) (w 0xdcc1ba82c9154e 0x5ac4b08837064a 0xb1c36f48299092 0x20a45174961847e))) (q (q (w 0x172c33e870d0882 0x162459e45cb84d6 0xcbc538895d0cd6 0x13643f384cb04d6) (w 0x20d442583a90b96 0x281e55d88409053 0xe3c3a385090c62 0x19ac33485950c0e)) (q (w 0x2ba42b88a7112ba 0x1f9c1978829108a 0x20f42e584cb09b2 0x20d442588491072) (w 0xea413583b90bb2 0xdac4fd86668753 0x151c3f388371306 0x190c51f8183031a)))) (q (q (q (w 0x13dc0b5849b096e 0x21242fe883f0e12 0x23b45458449072e 0x1354538895d0f3a) (w 0x1af22e5c8471516 0x211c42484130ede 0x29a235ec3930722 0x28fa3b7c837094a)) (q (w 0x13fc1bf849b055e 0x27ee0758b229053 0x63c3e48a698f56 0x20dc414816b031a) (w 0x1364334831d1312 0x211c2fe86bd0996 0xe4c310844f1092 0x19f4220884b0b96))) (q (q (w 0x1e822e5ca7112ba 0x124a35ec3a501da 0x267c27b4829874a 0x124a54bc26b089e) (w 0x1dbc3254aab88b2 0x17544e385471492 0x9ac227884b0c66 0x23b44cf84ff02d6)) (q (w 0x1f9c33e879d0e1a 0x113c4248a9709b2 0x1f222e5c5cb04d6 0x6345564a979572) (w 0x13f427b84b70306 0x131c09a8466955b 0x199c55684010982 0x13545ab88430b16)))))) (q (q (q (q (q (w 0x212442588470bfa 0x25741d48a8b072e 0xea62e5884514e2 0x13fc24d84b31669) (w 0x11645684aad9096 0x2ad452087c9131e 0x252c27b849b0966 0x2ae62fe879d0eea)) (q (w 0x6343e484a51535 0x13643348989106e 0x25745568ab90996 0x2a6e42585fd14e2) (w 0x5ac5208a490edd 0x1dbc31a89c68edf 0x28bc3cb881d0fce 0x1dbe42385fd108a))) (q (q (w 0x116c2ff898f1569 0x16540d18adf0eca 0x19943f3821d0676 0x1dbc26584d90cd2) (w 0x2a6c21684511676 0x21144018839107a 0x1dd44a5867d0e1a 0x29c44ae879d11da)) (q (w 0x211c2fe879f1346 0xe4c31083b91096 0xea642485cb0752 0x62c3f388db1305) (w 0x17fe0b588370306 0xdcc3f3866113b9 0x20dc1648a3f1492 0x5ac33e870d1092)))) (q (q (q (w 0x1dbc0c78acc8edf 0x5ac24d84b30f92 0x244648888368edf 0x2074488818d152d) (w 0x1dbc27b84510f56 0x212c4248a2f02d6 0x172c422867d0e1a 0x23c23b7c3a904d6)) (q (w 0x125a40ec7e71312 0x18c40768841074a 0x2ba2478c6331066 0x23c43e4498995fa) (w 0x252c27f849b0966 0x23c61d4826b0f3a 0x1f9c41b817d1221 0xfe43b249118f56))) (q (q (w 0x105c2e18af10e8e 0x281c1d285490a12 0x26242b886311082 0x23c421684511222) (w 0x212c4248839107a 0x1c9433e870d0d46 0x21143cf89a3120a 0xea413585d90b96)) (q (w 0xea63b784d90996 0x20dc488881d154d 0x6340c78ace91e3 0x13641d4816b11e2) (w 0x211433e870d1092 0xdc21d4c76f0b96 0x181c56f82c7047e 0xdc633586690c12))))) (q (q (q (q (w 0xdfc08e80c5023d 0xd141018318818b 0x10bc2ca85c28b97 0x23c622c85e68edf) (w 0x2a2c20583971661 0xea426b8a2f09fa 0x263e5aa84c09223 0xea459889dd880a)) (q (w 0x16a45984a07872e 0x281e5038a8a952f 0x236c0c689fb0f91 0x24144d1869f0b8e) (w 0x236e3d5816b0f3e 0x13dc422842d08a2 0x2cc42c489110ee2 0x27ee50383930752))) (q (q (w 0x34c553c3f1098d 0x2ab652384670012 0xdcc2fd831d146d 0x19f438682c9147e) (w 0x20dc0c78a68956b 0x2124482869f156a 0x1f24534c16b0752 0x27ec55ac49b0966)) (q (w 0xea426b8a071222 0x9ac26b8a2e9223 0x5a24fdc3a91222 0x277c1b94a07810e) (w 0x29a44fd49df947e 0x1dc425987c90936 0x1e5a534c91104d6 0x162433985fb0c62)))) (q (q (q (w 0x13dc216845111b6 0x244413583a91092 0x2ad4534884513f6 0x135c4fd891104d6) (w 0x1a643be43a98752 0x236e31688408f2f 0x138627084dd0739 0x16042c3840f1621)) (q (w 0x1a9c36b81f89223 0x27ee17680c48daf 0x275a534cb071095 0x1314263845907b6) (w 0x2ad62b285d493af 0x3c424c4abb908a 0x5ac1c14acd88ba 0x2b461768382959f))) (q (q (w 0x238623f840911c1 0xdca583c9a10739 0x4bc2624b11864a 0x2cd61928374963b) (w 0x7dc302824d0bc9 0x200c41e86db0d32 0x2d063ac8aae8db7 0x19e252fc3e714bd)) (q (w 0x9ba5aac5a706a2 0x2d6618a831901a2 0x263a5adc62d0751 0x2a2c20b839307b6) (w 0x1c945aecb57074a 0x10b45ad8841120a 0x180c2f14b5f89ee 0x85436d84590e2e))))))))) (q (q (q (q (q (q (q (q (w 0x15d4260854b0a9a 0xf7c1ee85c70b86 0x1d9c3ba875d07b6 0x1a8c3ce8a710d3a) (w 0x20f45ad88410a0a 0x13dc21688471072 0x212c5af88430b16 0x19aa36dc771108a)) (q (w 0x20dc19c89830b76 0x1e3c21a87ab031e 0x266a2ddc16b0d46 0x24a40b58a69157a) (w 0x13fa3b8c83f1452 0xf6c20b842d0b76 0xe943b888451222 0x212c317883301ee))) (q (q (w 0x272c26c87e70996 0x18b442089050e4a 0x1b6c26984d51516 0x1b1c0fb45bb8752) (w 0xf7447946c78d22 0x1a7422d833b067a 0x3dc3b8849915d2 0x14d40ec862f1066)) (q (w 0x20e441e83a50a5e 0x1f9c265884b1006 0x241454183b909b2 0x210c282879d0e9a) (w 0x2a2c3168841108e 0xea436d84d309aa 0x2d7446d45bb8b76 0x13dc21689050e4a)))) (q (q (q (w 0x1b6e1d485bb09ae 0xe5c3b8c401131d 0x20f62dd84d709ee 0x29a63ce87750bc5) (w 0x20f454583931559 0x104c2dd84d70db6 0x1b6e042870a8b77 0x125409084591471)) (q (w 0x13f40b580eb02c6 0x12b424d898f11fe 0x1a7c25a87c909aa 0x20fc50c89051506) (w 0x189a2ddc3a90b76 0x159c2e8428f851e 0xe5c545483d8b3e 0x3b44194abd8726))) (q (q (w 0x2d6e17082ef0f92 0x58a5aec2250ced 0x10241ce4b5f81d2 0x2d8e2658b2696c3) (w 0x1c425b2c5ab0ce9 0x118449a839d0b52 0xea431585ba96cf 0x24441cb898e8753)) (q (w 0xf2440245bb9626 0x11dc47e4b69884a 0x2db61f1898e96d7 0x91612286a50db9) (w 0x178c2f482790c1d 0x2dbe2d386748dbb 0x2dc6242847b11f9 0x2db2592cb250739))))) (q (q (q (q (w 0x2cac1ce4b73872e 0xfa42dd4b2b926a 0xc640908ae48b77 0xe742d28b3096eb) (w 0x2de602f842696ef 0x10925b5c47f16d5 0x34c25f4b7b875e 0xd6c1ab8adc897f)) (q (w 0x8e411f869896fb 0x15440dd853096ff 0x2e0e1a483149703 0x19da5c2c0f702cd) (w 0x9d412c4b8796fa 0x2e2e1ed84269713 0x2e361c7877b0c15 0x182a5c7c4031421))) (q (q (w 0x4d426447978f2e 0x3e40e04b9188ca 0x173a07cc29b0532 0x10e44e44b93880a) (w 0xe7421f8ab49393 0x2e5e518839c972b 0x1db25ccc59f16a6 0x20143b6c5d3080a)) (q (w 0x2e761ed842a9737 0xc6a5cfc5610ba1 0xecc2154ba184d2 0x2c7622c8b1c9747) (w 0x2a5a5d2c1f50af1 0x1afc54c4a97872e 0x2ea62e78844974f 0x19dc339840b0e59)))) (q (q (q (w 0x2eae1cb85b08e5b 0xf8c49c84bf0981 0x2eb634f8b84897f 0x292a5d7c4d909f9) (w 0xf2425b4a4b8bfa 0x20fc55e893f0852 0xe7c4ad83a91076 0x20ec55e893f0852)) (q (w 0x2c824adc83f0752 0x256e3e4895b00f6 0x1094075839f12f9 0x126c41f8a1907c6) (w 0x5ac0c1895a9763 0x2af449f84f709fa 0x136441f83a91076 0x21243108a9a92b7))) (q (q (w 0x13545458a191537 0xea441d8abd127e 0x2ec25d9c5d9107e 0xf8c3e4842700f6) (w 0x2af449f8a19096a 0x5ac41f83a91076 0x12dc0c685fe976b 0x17fe4228abd0722)) (q (w 0x18842ff8ab91515 0x2ecc27e8bb51092 0xea441d8abd127e 0x17fe42585d9107e) (w 0x2af449f899f1515 0x2ec43e44621907e 0x135427e816b096a 0x267e1f1842700f6)))))) (q (q (q (q (q (w 0x2405884670985 0x267c25b818b0132 0xf8c27e8a9d084e 0x17fc310839109aa) (w 0xea441d8abd127e 0x109a04cc5d9107e 0x20d41ed81f116ea 0xc74197869d0aea)) (q (w 0x210c574858b0a0a 0x29c4220875d0b76 0x1f9c42089cb0cfa 0x132c0b585d912b6) (w 0x24fc27f84f7108a 0xea441d883f157a 0x2a6a2ffc84b0132 0x2a2c2ec85ff0c5a))) (q (q (w 0x24fc04c84f709aa 0xea441d883f157a 0x1a7641f8b948bff 0xfa421283cb0ba9) (w 0x2a6e41f8abd127e 0x14bc2f1848d0c85 0x1e743a6877511da 0x175442085470a0a)) (q (w 0x17f454d8843167e 0x2a2c2ff869d1092 0x24fc04c84f709aa 0x20fc1d4883b157a) (w 0x3ac0b340999096 0x132c4c4448d82d6 0x207441b848d09fa 0xfa433e870d0882)))) (q (q (q (w 0x1f24214842500f6 0x12cc1e486211092 0x20ec55e893f0962 0x256c425883f0752) (w 0x264423826b0722 0x26431588468bff 0x140c286874e8c43 0x9ac1c886311626)) (q (w 0x20ec55e8099108e 0x143631088490752 0x3ac51d813d0215 0x18cc3e489c7094a) (w 0x11043588837031a 0x1434574867d0672 0x1f9c42586211092 0x132c27f816b12b6))) (q (q (w 0x20fc55e893f09ee 0x20ec04c88470bfe 0x2e14419413d8752 0x19f4319807b0882) (w 0x4f42ea83cb0852 0x5ac04c884704d6 0x2af449f85ff09fe 0x2661d4883b107e)) (q (w 0x4f650c84d5131d 0x2c82286c93516ed 0x1ec52b87c902d6 0x12fc54583c90852) (w 0x26426b84fd09ee 0x20ec41f8abd127e 0x19545c340998752 0x24d21d4c5d50ace))))) (q (q (q (q (w 0x17fe27f84fd0962 0x2552310c64d0ce5 0x1734339469d81d2 0x207635083088e9f) (w 0x16a42e786550ce5 0x262623b8a4692b7 0x271e2d4859f073a 0x3ac4be83a511b5)) (q (w 0x1c243d5816b010a 0x12b426a8a3d0f92 0x212441b8a19096a 0x1a0433f8683108a) (w 0x2b8a4bec49b107e 0x1eac4228835024e 0x63c1d483490fce 0xea625a87c90312))) (q (q (w 0x119a3f3c08515d5 0x1a245d4483581aa 0x19cc32a83a9106e 0x263c1ed84050cf2) (w 0x12c450c84ad04d6 0x212c26b84fd107e 0xea604c883b12fa 0x20fc13589c71671)) (q (w 0x116441649c789ae 0x271c1c88b53148e 0x20dc422818f0f56 0xea442486870d0a) (w 0x25f442584d709fa 0x1dc21d4c0991076 0x21123b8ca19095a 0x1dc442489c70d0a)))) (q (q (q (w 0x135c1d483cf04d6 0x20fc41d897d1096 0x267c50c43a98132 0x28623b8c3a9107e) (w 0x20fc3b8897d886e 0xedc4bd47718752 0x4e42ea80050ac2 0x25fc2628b7d0692)) (q (w 0xe742408477146e 0x12fc27e818f0312 0x268441f84d70886 0x1a144258837108a) (w 0x1dc4424867f0d0e 0x2aea1d4c0990752 0x212c33f88490d02 0x134c26a839d0132))) (q (q (w 0xea441f84f709ae 0x3ac1d28486897f 0x121e04288db1076 0x13ec0b5818d0f92) (w 0x28a422a84d30f56 0x1a043418845106e 0xea404c883f1096 0x1dc625f842d1076)) (q (w 0x63c3e484870f55 0x21143448837031a 0x5ac25f842d1076 0xea43b884d709f6) (w 0x1a543bd44878132 0x20c36e825300fe 0x24943b9829b0836 0x1cdc399872f0dde))))))) (q (q (q (q (q (q (w 0x20cc56e8b5b0932 0x141422c82af0512 0x291c32c862f074a 0x173442388411086) (w 0x18b451b89e10b56 0x186459587ab04d6 0x112422a844f08d2 0x196c26b84871452)) (q (w 0x20e441f86390ee2 0x10b441d83a91006 0x24945a5407f897e 0x123422c86bb0982) (w 0x6343e4842d105a 0x212c26b84fb010a 0x1a1c41b83a90cfe 0x211422a87ab1076))) (q (q (w 0x1fc42484bf0d0a 0x2e54422407f8132 0x134c26a884b0d02 0x9ae41f84f709ae) (w 0x131c4f189cd0271 0x2b1c1f4834908c6 0x18640c48b25146e 0x1a04344884b106e)) (q (w 0x110c269884509f6 0x9ac21b893f087a 0x135c501426b907e 0x1a144258845090f) (w 0x1fc13588490cfe 0x2b7a03fc0990752 0x1da04cc6090c0e 0x81418c426b880e)))) (q (q (q (w 0x123616488608753 0x19aa25fc2070635 0x7c411846dd865e 0x154c2aa8ade8e5f) (w 0x4a409586968e6f 0xb0419983728ee3 0xdcc13e86688ef7 0xafc1b947ab8666)) (q (w 0xa0c18d47c9863e 0xc8c56c48038632 0x2c404482d8d46 0x20de0038857001a) (w 0x8ca41cc53b045d 0x81c18c483b811e 0x21063ab87e8907f 0x10aa29dc53b0465))) (q (q (w 0x34c2604843812a 0x84411740d3898e 0x11fc23b84c49093 0x143c2fc86369097) (w 0x20de42b883691b7 0xe0a4bdc44509f9 0xb8c1bf497f85d2 0x9a418b499f86aa)) (q (w 0x10a42018a1a84d3 0x2b5452b49c7884e 0x286e1aa837e939b 0x2a6e1ac8355106d) (w 0x14e629c83cb1009 0x2d40f683d90045 0x2ae60f381ce8047 0xc5255dc1c7045d))))) (q (q (q (q (w 0x1da55ec31901a2 0x2b1e0a781510446 0x2b6617182e9106d 0x1892574c3af0739) (w 0x8d2590c5ed08f6 0x24d42624b4b8372 0x1c6e353871a96b7 0x2dd61ce847f0989)) (q (w 0x67a5bbc28306cd 0x11e45b04b7d819a 0x199a5b0c4c9098e 0x8145a84b878b26) (w 0x2dd651c8b749753 0x2ec60ce819b0469 0x5f6191817d06e9 0xc6418d834304dd))) (q (q (w 0x109c1e38b609767 0xfa42c34bb58856 0x179e3b985e6976f 0xa3a5dcc2510531) (w 0x10b42e3428f8cde 0x119c23c84c68cdf 0x1e0c3334bbb9566 0x2ef623c84668f07)) (q (w 0x10fc2ea83cb0851 0x136c5878b5a887f 0xca41824b0f8726 0x139c49f4bbf8492) (w 0x19e25e1c4ff1783 0x25f42ff4bc58b5a 0x2f261e583b6978f 0x9c25e5c58b0ccd)))) (q (q (q (w 0x1ac4db4bcd8506 0x14142f2406980d2 0x2f3e2b285ce80d7 0x2f462c184050b0d) (w 0x17225e9c4351561 0x81c03f4bd5886a 0x219c09387f097af 0x21c409387fa97b3)) (q (w 0x2f762d1858297b7 0x234a4aac0f712a9 0x1a042e14bdf8d12 0x2f8e1d2841c97c3) (w 0x19f25f2c89d117e 0x1b624fbc32513ee 0x1c620fbc1f70d2a 0x2f9e459800b000e))) (q (q (w 0x2c003819d045d 0x2fa600580070336 0x21ac00580071019 0x8bc02e8b1497d7) (w 0x2af40fd8b158462 0x2fb60fd831903f6 0x6725f5c00d17d5 0x2af458a4bef840a)) (q (w 0x2fa60068be897e3 0x18925f8cbf10631 0x19e45f9c675090a 0x2c006881097eb) (w 0x26c25fbc87d000e 0x2fe62e885d50816 0xc525fdc3a510fd 0x78c1174bfd8512)))))) (q (q (q (q (q (w 0x169c5f98b5497ff 0xd445ac4bf386a2 0x27f64fe86249803 0x19ca48ac9150442) (w 0x16ac55f4b5d96ba 0x7fc2d385829807 0x7ec4f58318980b 0x2ff61408bfc980f)) (q (w 0x1752311c9fd0c45 0x167c2e849fd9452 0x302e0f181ce9813 0x227a606c1e30465) (w 0x17f446449ff93fe 0x1f042fe87bc981f 0x304e1d288529823 0xdfa60ac50510b1))) (q (q (w 0x103c2d84c178686 0x306e10385869833 0x3076318850b0a89 0xd141a18bff17d1) (w 0x103620684fc983f 0x19da610c2eb0705 0xa2c60cc6751832 0x309624d84fa9847)) (q (w 0x309e117820717f1 0x8ca25dc4bb0bf1 0x71441d4c29839a 0x30b6047822c9857) (w 0x11441ce4c2f838a 0xac1194c318896 0x24d433c402b804a 0x2f760ff8bdc9867)))) (q (q (q (w 0x76c13d83fb0fc9 0x199c33285c30432 0x8423f2c6810b8a 0x6ac5ff823300be) (w 0x15242e24c3583c6 0x30e601f8116986f 0x2cfa61dc34906f9 0x30f61c98b3f9452)) (q (w 0x2c662cf8b1913c1 0x8c261fc537045d 0x19409c4c4180f6 0x310e51484f680cb) (w 0xe8c4794c458c32 0x3126229839c988f 0x1602625c1330989 0x162c52a4c4d8816))) (q (q (w 0x12944a94a558d02 0x313e1f4842692a7 0x31462228093084d 0x23de28288f70f3d) (w 0x314e43a84a50f99 0x315643084a50f95 0xe0a2b7c3d10add 0xe5c22b4c5785b2)) (q (w 0x10045564c598726 0x31761ad837c98b7 0x19ea02fc05f045d 0x317e1cb84e50b62) (w 0x89411781cb1329 0x244a630c1ab043e 0x17c11949138412 0xe4452b892880bf))))) (q (q (q (q (w 0x31960f3823298c7 0x2d7a633c56717f1 0xbb45514b5f82da 0xc641028b7c98d3) (w 0x16c03c4c6b862e 0x31be26c891e98db 0x278a638c61f0739 0x147c28849e38a3e)) (q (w 0xa3e242828e8a23 0x16ca135c05b04d5 0xb6c56c45b38a46 0x267e0c0899e95b3) (w 0x1e2a59ac6831669 0x19fc37d478b801a 0x28263408a088df7 0x8c2601c1b31805))) (q (q (w 0x19fc3bd4c7383fe 0x2fce0d88bf28ef7 0x271a5c6c51d1719 0x6540fb49c788fe) (w 0x2c3e1cd8b0e83ef 0x23ea633c1ab18cd 0x19fc52048fb8d0a 0x29161c88a449483)) (q (w 0x1ba259dc6851675 0x146c56f46e98d06 0x1cde28c873695bf 0x2623d5c6830f55) (w 0x146441240998a36 0x4f6256813c904b 0x1e1a578c68515e1 0x1a1c52c47878cfe)))) (q (q (q (w 0x404002810294b3 0x40e340876e8203 0x2afa3b7c8e1138d 0x245d44abf8366) (w 0x31d60c28b0c9753 0x27da57fc68315fd 0x8842d849f78d06 0x2fae4358bea98ef)) (q (w 0x31e600180050271 0x34a63dc3e918a1 0x14142984c7d89ae 0x32061f48bb498ff) (w 0x2ae2641c9a706f9 0x2b72016c02d0a7a 0xd5c1be453d97d2 0x321e5f48c8585a6))) (q (q (w 0x19c644c2210421 0x17c6444c8b8afe 0xb4c1be4c89845e 0x2fa2647cbe9191b) (w 0x26c2648c2d905a6 0xe942994c938722 0x325e0dc8232992b 0x326616c82d315b9)) (q (w 0x326e29085230ba1 0x327645183a51189 0x327e0e581c31329 0x9415686331799) (w 0x274404d4bcd800a 0x324e649856c9943 0x2c52651c0670d19 0x1bcc1664ca580c6)))))))) (q (q (q (q (q (q (q (w 0x152446c4ca78d4a 0x115c27b4ca9918a 0x32ae1c9839708f2 0x160c2c080670415) (w 0x32be36781be995b 0x1bea2accb470ab1 0xfa44714cb1865e 0x160c5e885b491c7)) (q (w 0x23042a488d49967 0x32de0068bb0996b 0x1c005800d0e81 0xfb43464cb9916e) (w 0x81c5f843ed8006 0x32f60ff822e9977 0x2ba208c41100f1 0xd0c5f44cbf8126))) (q (q (w 0x107c2c04cc1868a 0xb2c4794cc38ba6 0x331e26b8aec998b 0x33262d5862316c9) (w 0x332e15082210629 0x68a666c4d70cf1 0x147c6484ccf867a 0x22cc2fe88ba99a3)) (q (w 0x17f45f34cd3916e 0x2c0068741125a 0x160a496ccd3000e 0x340d04cd3840e) (w 0x335628f80070016 0x227a66bc25d0f15 0x233a66cc7bd086a 0xdf266dc8d30bfa)))) (q (q (q (w 0x85c3634cdd8686 0x1bf636086fc99bf 0x276604b89d90855 0xdf2670c5fd10c1) (w 0x13d45b44ce385d6 0x339e2a4864499cb 0x1a5a5d1c0971745 0x2aca674c1250246)) (q (w 0xd3c66b43ef87de 0x8ba559c31b0632 0x6c46114ceb83f6 0x80c4818bf29847) (w 0x2eac3124903868a 0xc6a5d5cc1917ea 0x1a946574bf38196 0x324e6498bf899db))) (q (q (w 0x1bea677c3db0991 0x1752678c67f14e6 0x4d458a4cf38886 0x1361d2804c99eb) (w 0x2aea67bc3e91009 0x12843214cf9840e 0x33ee33f8adf0e6e 0x196267ec2e912f1)) (q (w 0xa6a67fc28f09e2 0x2a404d4d0184a2 0x34161a683169a07 0x1f54005800d0f8d) (w 0x1d0a3e3c7d5000e 0x22ac006800b000e 0x341e0fd8abc8e87 0x342600680070339))))) (q (q (q (q (w 0x3400580071029 0x7141174815912e 0x6741178adc9a17 0x34361ab835b0336) (w 0xd6c1ab8c9b000d 0x326c0054d0f86fa 0xdf41ad83571a1a 0x326c0064d0d9a1e)) (q (w 0xdf41ab835b1a1a 0x19b427a86589a1b 0x159c61085d10baa 0x2c02686c37d1a1a) (w 0x1c0cd819d045e 0x148c2d5800b001a 0x2c0668682eb05ca 0x2fa2687c3490ce9))) (q (q (w 0xb9456e8d119936 0x8ba689cd0d05d6 0x2d9268ac1b903e2 0xd6c68685d10cae) (w 0x1da32bcb011a26 0x1660aa815100b2 0xc01382110461 0x2d9607587cc9603)) (q (w 0x343607b80eb0f95 0x1c02689c00b001d 0x229c005800d000e 0x229e1ab837e8e03) (w 0x17525f3c00d17cd 0x3dc4264d17888e 0x346e340879e9a33 0x2d7a68ec0f70539)))) (q (q (q (w 0x3dc4ab4d1f824e 0x348e0b88a989a43 0xdca017c39f005d 0x68a692c2b702ea) (w 0x349e28e81d504fa 0x34a6344868711a1 0x1f5a695c4eb14ad 0xae456b4d2d82ea)) (q (w 0x34c624084b69a5f 0x174a699c3a50835 0x7141194d358b3e 0x1e36199878c9a6f) (w 0x1df269cc22517e1 0xacc34c4d3b96fe 0x11642f142b38576 0x34fe04889a49a7b))) (q (q (w 0x8c25c5c07b1715 0x22c4c84d418412 0x350e3af85749323 0x34a6a2c0950461) (w 0x25c1194d4787d2 0x25c0e482329a93 0x2a761f48a9c9a97 0x23604683eb084d)) (q (w 0x16626a6c12b0d15 0x350c68d45998d4e 0x11542e946a78b16 0x207640e867c9a9f) (w 0x27346a8c44509fd 0x13ec2738c30939b 0x2b5452b8d5389fe 0x27e034809e9aab)))))) (q (q (q (q (q (w 0x29126abc24317a9 0x295c5004a45886e 0x13545b64d59831a 0x1ec5a54b6d872e) (w 0x5a26aec29f1ab7 0x19626afc3091256 0x3cc3454d619432 0x359621b8a569ac7)) (q (w 0x359e141828106f9 0x17526b4c5611811 0x13ea6b5c3d907a6 0x1a1c6974d6d94ae) (w 0x35be0fa83089a5f 0x2ae26b8cb3d1269 0x102c52b4d73804e 0x35de49f84f69aeb))) (q (q (w 0x1a42237c46f0c1d 0x49c183460f8d8a 0xa0c14386769af3 0x35f62b289fc9af7) (w 0x13ea6bfcc310a01 0x5526c0c709095a 0x12bc6184d838906 0xd826c2c4fb09fa)) (q (w 0x184433b4d879632 0x36261718aa28c23 0x30d26c5c28b0ced 0x339a6c6c1eb1812) (w 0x1bdc4f74d8f8d0a 0x14d41df855a9b23 0x103c1ce4d938a62 0x35326cac5d31342)))) (q (q (q (w 0x365e3488d4d8252 0x24a26b1c0ef1ac5 0x286427f4d999432 0x139c275893f1b37) (w 0x13fc2758a189b3b 0x1b0c2834d9f89fa 0x179423785e89b43 0x1b0c3be850708df)) (q (w 0x17926d1c6910d32 0x1d1c0d185070c02 0x1d1e22a8ad28c03 0x36526d2c18f12f5) (w 0x35d459c4d9588fe 0x35d626b84fd09f6 0x2ed26d3c93509f5 0x18e2c389d100c6))) (q (q (w 0x2e22226c44d1891 0x31261848305017e 0x36a614582890ce9 0x70c424c05f1091) (w 0x36b622989f89b57 0x191432584730c19 0xfe61fc859c8c1b 0x114e2af84530ba9)) (q (w 0x1676538875d0af1 0x13645694daf8a0a 0x36c62b4839c95a7 0x1a1c2a4877f186d) (w 0x2e2e5c585768eff 0x28626d9ca1909f5 0x114449a4db58896 0x36160c58d849b6f))))) (q (q (q (q (w 0x36e63fe85fd1001 0x96a6ddc2b90fd1 0x2145c246e38dc6 0x36fe0fd8bf89b7b) (w 0xd9a68bc5611a2d 0x370618b831b043e 0x600086b30259 0x4b61c283890931)) (q (w 0x6e4359c23300fd 0x1b8a6e2c07b1b87 0x30a2371c197017e 0x8f41bb4c29812e) (w 0xd026e4c2b51b8f 0xac434843418dfa 0x21c04480008dfb 0xc645bb831a9b97))) (q (q (w 0x25c11a4b77840e 0x373e03d8b849b9b 0x8c21ecc3d90085 0x12343e54dd18116) (w 0x282c3e7448d9382 0x2c68449c19382 0x2f9e4598be69417 0x34263df82b90f59)) (q (w 0x1cae033857f0e55 0x374e3fd833911a5 0x375628e85190c85 0x375e0058cd71a09) (w 0x344e003800d1a25 0x19e26ecc2870f15 0x1c40a74ddb8b62 0xe141c3830e9bbb)))) (q (q (q (w 0xe1e1e18b8c861f 0x14d25c6c2511519 0x98c18b4ddf874a 0x378e02586949bc3) (w 0x379644d858b1139 0x22826ddcdbb0ffd 0x32e26f3c8530572 0x1cfa6f4c8370572)) (q (w 0x37ae0058007001a 0x2c003800d0e51 0x22b444788f29bdb 0x8945fc48f39046) (w 0x88c0a74def8ba2 0x257c168436386c6 0x257e22d89b485a3 0x17422aec5a90ab9))) (q (q (w 0xd6c66449b5844a 0x37ce09381649be3 0x21b44388ce710e9 0xd6c1ab8cb89beb) (w 0x36466c886b69bef 0x37e63d781270f4d 0x37ee43882471705 0x22fa6f6c8af1bd9)) (q (w 0x282c5c14dfd874a 0x344e3da8d129bff 0x38063e88bd91475 0x2f9a6f2cde51145) (w 0x6c46f84e039482 0x32b62cf8cac9be3 0x20d21f6c9d107d9 0x138c6258317161e))))))) (q (q (q (q (q (q (w 0xd641be48358266 0x20c47018cb89c0b 0x234c52088ce9c07 0x36e447787f69c0f) (w 0x381e70388d09b73 0x1c525b7c35b16dd 0xa1c1384e098a92 0x169c3118b6e9c17)) (q (w 0x6140a8462386b6 0x231c66d806a96df 0x162c607406b919e 0x22f42fe8bca981f) (w 0x2f2e45f88c51182 0x161a706c58b14f5 0x1fd46f54e0f833a 0xf9c488898e9bd7))) (q (q (w 0x6ac4e143e7872e 0x26d64da83809387 0x349a113c2270821 0xe5461e44118326) (w 0x308e1448c22987b 0x37c2693c6891aad 0x6c43114d578cae 0x2f360138bcc8c47)) (q (w 0x265261bc685186d 0x13943b549959936 0x146628c85588ed7 0x32aa2acc1b11991) (w 0x6543634cab88ee 0x33260ca8cde8d8f 0x27322ccc51b0b31 0xe4c6be49cd82fe)))) (q (q (q (w 0x35560bf8d5499bf 0x20d2513c197144d 0x12f418c483586a6 0xdc634483709afb) (w 0x1daa631c39518c5 0x1a04472476b8c26 0x365664d8d9491cb 0x2eea1f3cb4307cd)) (q (w 0x27fc4774bbb80c2 0x22fa4ffc89d1132 0x2a9a035c8d100d6 0x26b42338479072e) (w 0x234466d8a1e88f3 0x67c18d4a1f8fb6 0x37c61108a0a954f 0x174a6ffc78b1bfd))) (q (q (w 0xb4c4534e118b56 0x190c39b8666914f 0xb0c476895d099a 0x29043ce8a7119e2) (w 0x2eea266c5fd065e 0x12943f04bbb8012 0x13dc5b88c589c27 0x135c51b89e70c4a)) (q (w 0x385e0758a5a9c2b 0x12da70cc2a10629 0x115c70dc4ff158a 0x129451f4a2d945a) (w 0x38763e3892d1972 0x387e38a8a411951 0x360e2738d8309f5 0x3872710c1730f4d))))) (q (q (q (q (w 0x200270ec2af05b2 0x5b43fd4e2382da 0x380c25287c69c4b 0xd141a18cb89c07) (w 0xd141a18be69c4f 0x13f447f898e9c53 0x38ae0b68a5a91ff 0x30c4716ca5709fd)) (q (w 0x38be6c284d309aa 0xabc1698e031971 0x29740b68e209c07 0x13ec257870894bb) (w 0x13ec4f386769c43 0x38ce2c58c369c63 0x1f6271ac4351a65 0x135c27e4e37894a))) (q (q (w 0x38ee26b89489c73 0x1e1661b878511dd 0x38f615680e31335 0x8bc03d8211061a) (w 0x1fc0e1899700be 0xb641be81ab02d6 0x1e0e3c188ee9c7f 0x2f340c285bb0135)) (q (w 0x8bc02f820706ca 0x6b403f81c30466 0x272c16c837d0356 0x39060e1896a830b) (w 0x61631a81851c7d 0x1e1271fc265033d 0x1f6a3c2c58b0bfa 0x387c65a4e43894a)))) (q (q (q (w 0x12943eb4e1f8e2a 0x1f742fe87e09c8b 0x39142a48645094a 0xdf41578a1f1c3e) (w 0x634723c6a30f02 0x266c0fd8c409c93 0x1f7c075837d1c06 0x6140b5807f1c92)) (q (w 0x12943c24e03831a 0x21dc439887110da 0x1f823c2c86f0f9a 0x392661b858b1c2e) (w 0x392e462832f1795 0x23ec7248c0f1199 0x303e6dc8e4b186e 0x391461b858b1c25))) (q (q (w 0x28ea607cc0f1c6e 0x303c709c7db17b6 0x1d9c3c0878f0d3e 0x1e163c286a3120a) (w 0x3ac607c12714cd 0x21d4725c7ff1c93 0x380c7238e4d8fbe 0x380e0c6818902d6)) (q (w 0x125c1d285bb10cd 0x17f4477878112a2 0x21c44368b65094a 0x21d43e6887710e6) (w 0x16ec4ff49519396 0x30443b3878117aa 0x272c2a488fb0d46 0x1d142dd889893ff)))))) (q (q (q (q (q (w 0x272c4ff89990f6e 0x5842dd889c93ff 0x1eec3ed8bdb01d6 0x5864e589ff117e) (w 0x1f0c3ee8cb10fc1 0x13dc26589ff894a 0x1d9c3c785c9085a 0x390c24d85490d46)) (q (w 0x5864a881611c8a 0x380a658ce4b0fbd 0x81c6594e038c6a 0x23bc3804e47868a) (w 0x1294333879511da 0x20c46f687c70b16 0xd0c1a28743125a 0x17f43c14743863a))) (q (q (w 0x21c4436858b18a6 0x1e0e437887710e6 0x1a943798e170599 0x76c608827d0476) (w 0x387c47d8dd51b72 0x241434f86a30f02 0x1e743a6854911be 0x141424787348477)) (q (w 0x12943e187dd14b6 0x1d3411d86f39c6e 0x1e56482869f0f3a 0x1e543ed8e170ff5) (w 0x24143c7869f1796 0x1d0c3c287830d46 0x21d23c1c31d06d2 0x1f7c0758e27181e)))) (q (q (q (w 0x2b723c1c7830ffe 0x1e161a183451c8e 0x231446084cd0fad 0x36e411d881b111a) (w 0x380211dc6a30f02 0x1f0c09387450b76 0x1a7c11d84a50f4a 0x8ee4a889cb120a)) (q (w 0x8ec3ed8bdb15f5 0x1e144a88cb102c2 0x18d41b489cb0f06 0x380c0c4818d031e) (w 0x5860b58291030a 0x10a0c2cc931329 0x7ec70c40439ad6 0x27cc1be8c8d17d2))) (q (q (w 0x110c3b6423b9936 0xac0f7809b1446 0x17c2b4830d055a 0x70c4cb8bf9045e) (w 0xd1466086351c82 0x326c0c7823b06f2 0x88431a8abe83df 0x32345f482a5045e)) (q (w 0x1fc64d89f306fa 0x2f242ea423b82c2 0x2f3404d8a230886 0x8bc119805f0afe) (w 0x17542898a34899b 0x34c38c45138886 0x19ac33384cb0bfa 0x32743f3478394e6))))) (q (q (q (q (w 0x1e163e087e11146 0x1ffc3ef875710e9 0x1f8425287848f2b 0x15fc3ca87830f0b) (w 0x162403f81f10412 0x1e0c65082308f07 0x61426681c90a26 0x27144e58995044a)) (q (w 0x8ec18e83790c6a 0x6340c7807f03de 0x5860b581610312 0x1d0a0f7c2db1c39) (w 0x334465c86351c8e 0xd1416d82d91932 0x58451283810706 0x133670f8e068477))) (q (q (w 0x132c53989ff18a5 0x144e266849b09f6 0x1a7c3a1c16d1c2d 0x1f7c43a87ff120a) (w 0x8ec0f783590a26 0xb6c1578381144a 0x7be31a81610706 0x315c03f8a251a21)) (q (w 0xe04630807e8477 0x5840f7823b0366 0x385c3fb41618c66 0x1ffa0f7c86d0fae) (w 0x144e3ef88751c2e 0x21223c1ce250fb5 0x14c363479583ce 0x1f9656f87e48fcf)))) (q (q (q (w 0x1ff24a8c32f1af1 0x2f4a4ffc7dd02da 0xb4c50d4a23824e 0x21dc6f988009437) (w 0x6b416c89c294e7 0x2fd46f88e189387 0x259c61d8c8d05b2 0x323a55fc1610692)) (q (w 0x2afa4f9c9f31806 0x7c41824abf8c66 0x385c3e34add863a 0x2bee1ab8deb17d6) (w 0x62462e8dab06fa 0x241434f816b031a 0x1bce3798c529793 0x2afc03f8bc902c1))) (q (q (w 0x144c70481ee9793 0x7bc3798bcb9c26 0xb6c0c48e130a26 0x1a7c3a68bc9055e) (w 0x5ac55f89050f3a 0x144e6e2898c85b7 0x2d944cd46f3891e 0xc141238e3c9793)) (q (w 0x8bc03d81f11792 0xc7457d81c3132e 0x1a845e582af06fa 0x5ac482867d0d3e) (w 0x2afc0c681890c46 0xb6e0b082db00fe 0x1d3453386f302c9 0x24143ce81270d3e)))))))))) (q (q (q (q (q (w 0x393472284a50f86 0x2342311cc5302d6 0x63416d86231c86 0xb6e3198abf0312) (w 0x1f1a311ca9f1c11 0x1c0431184a514fa 0x24dc62b8ded1972 0xb6e0b082db114e)) (q (w 0x340a311ca5b0fed 0x2f342cf8d351986 0x70c4cb8dab00be 0x8ec4f989cb05b2) (w 0x326c642863317d2 0x2afc16d807f1806 0xb6e31a816182c2 0x1bce276835d1c61))) (q (q (w 0x27ce07f80cb18d5 0x350253ec1c300bd 0xd446eb4a9f8116 0x8046eb4abf8632) (w 0x9940ce4201957e 0x183255fc319062e 0x824530460d9a76 0x2bee2ed849294c3)) (q (w 0x2f2610382650635 0x2afa5e5c4e30989 0x26e408a4bd386a6 0x29f410049b98232) (w 0x68c00a8de28403 0x304609a8740981f 0x31860cb81990bd1 0x2a9a033c06716f1)))) (q (q (q (w 0x371a553cbc9040e 0x20841ce4b79858e 0x275410f85589793 0x70c1174c6b995a) (w 0x1a8c38189de991b 0xea61d48abe93bf 0x326c55fc6711ae1 0x2fee5fd8878991f)) (q (w 0x29a2649c21504b1 0xf8c2614c998922 0x257e22e895e9943 0x2862046c4470119) (w 0x6243b04cad87c6 0x32c609f8a368ec3 0x161c5898311146d 0x5d43e84cc387d2))) (q (q (w 0x1e6e24d879a99a3 0x6c411289e7146d 0x27724f3c4d71672 0x14842ea49dd872e) (w 0x34ee2d985d29a07 0x2c61f580b1098d 0x1f526a0cbd70b05 0x11845234d6b831a)) (q (w 0x12943e84d71872e 0xce42fe86e89b73 0x371e19c8a088dd3 0x214c3d68d2710b9) (w 0x375e2c585769bab 0xfc26f1c2430f5d 0x269c4d74e038802 0xe724d7c3830702))))) (q (q (w 0x28346b84e19915e 0x148417886589c3b 0xbc60da81af0a4a 0x213a57acaf5137d) (w 0x19fc46949c19382 0x32242e94e1f8d0a 0x19fc34088d09c4b 0x5dc0b887a69c63)) (q (w 0x38f604287c09c6f 0x90c07482b70db5 0x61c43287cd0f5e 0x1b6e0b581890306) (w 0x1e3c721cafd1411 0x1fb40b687ce9c8b 0x1c8f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,127242025229758921382625287),(17,8597119575042276073612),(21,11745288327),(22,128106460790951),(23,6124994650490130194503),(32,954875282531164297),(33,1085459878837821574),(38,56831271426894235268486432914510725154),(42,128451098641342737766514699),(44,544755279439118145865691332752),(47,11745411211),(49,8670996659617236861067),(50,914332989407846546),(51,114363102224523),(52,16616688715103144019930474951534026758),(53,7505115550093248009750285254524978),(63,174),(65,12322888955985366491143),(70,132505043869835),(76,2535600817311215543840439949131810),(79,203543699298603833271004418297796624095009789440016390),(88,120960239394955),(98,66801121396443998319747208),(105,14765605011),(112,121508719665298),(124,93702598165047054264844328),(128,12215058583),(129,13577366650333038239821),(150,22951780374),(158,1121529363424813258),(175,36572035410388215885144078),(176,1117019164378587264),(190,96718788228419618215272465),(194,76171477306278366437277864),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194621209362531),(223,1324087979945549830),(224,1324114368224616454),(231,1035927981128999046),(247,86446682442475195184496672),(251,19949416044135956002979846),(252,1342130966025822218),(256,76472970648196654233239691),(261,837765199746654346),(262,1053944579064430763),(263,8633918497494601515146),(264,1053944578930204810),(275,130302598029450),(285,1085473625350701216),(290,277328793864097631546246447120),(299,11289668611578937106450),(300,282280554095039643588122443794),(301,11289920815357093109778),(307,1094477526070542490),(308,1094478076094660755),(309,111611974123661),(310,1089973376620331187),(311,1089971177462849682),(312,1089973376486105234),(327,134706416558269),(345,123617129618052973334986786),(359,614054529363309102598229131288),(360,2434136759790973803798492227059736),(365,136352395354240),(376,9187509991782166741144),(391,355821206349496334),(416,2515266397298923014271456770277404),(433,41875144472763757057525538908229812372),(440,4237577169922119083631047376055497164277121058),(451,2434178864865653283477311055216692),(455,14942313105852063088706),(468,6936818045462168944774),(470,12027736546106405347334),(492,1049431081818857606),(496,1486230763086635018),(498,8671005667916338815176),(499,1135040162776760525),(502,1058472371437559947),(503,129206710657163),(508,13429788193594314154028),(518,120960037683341),(520,1819518574713471015),(541,1026937277300465809),(543,132505044328590),(544,3547423),(550,1085492868750647441),(553,132506654941329),(559,1522279351851835410),(567,921139219441970303187357696050),(572,8929278087248261300362),(579,139104395919567),(582,1116992773347090489),(605,9003105606939358675099),(607,1058448728716075162),(614,5111781311528574055189794104475704),(624,125359158263965),(643,194620672491619),(644,194621209395299),(645,16242262243),(646,76473708765686172980248776),(647,15705358563),(648,1859767),(649,13208413754460270542863),(652,297137347494716228791800496162),(668,1049453076279804103),(669,128108608217230),(670,125356406571176),(683,7627077366491404415415201427030088),(684,9335169527061702738093),(685,13282196226605859799080),(686,9335174030110903369933),(693,1080992019110232232),(694,1117020816129196200),(695,1117024664621293736),(716,277331515939561726010775109666),(717,2515288693821595256373964144181282),(718,576519582752784426),(727,1135039063399416012),(728,1080994218401956012),(729,1135037413930541228),(730,1135039063399170220),(733,9298249016216605442255),(741,1058452027854921882),(755,1878064824006098994),(760,136355885244595),(767,1139547610224918688),(768,549957784193497929607120731413282958934050),(773,13724918087124272185396),(774,34346715893769085416363877286143451656974466687010),(775,10884029392041627942946),(776,1139547611231649980),(784,1139547610761887961),(785,86446682307337513307734038),(786,1117027414004367540),(787,1135041812513849524),(788,136355885326525),(798,111830102944381927290249266),(811,139104932995265),(823,13577744960948678787120),(830,3539072),(837,14351864145614343323654),(838,1035941727305842822),(839,14499438098204019736582),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,3449143),(846,2066283061724913541134),(847,3514655),(848,3547451),(849,3383424),(850,14499591230488700059682),(851,563012083009732650),(852,3481873),(854,3449113),(855,3514649),(856,3547417),(857,1360014),(858,3383583),(862,4722830402015078047769),(863,2351232),(864,14794739135668052885538),(865,3187043),(866,3186983),(867,30225285546889652440727562),(868,3219795),(869,106115422945453),(870,3285347),(872,3285287),(874,3285353),(875,262473513392650549699564290058),(877,460562359671255113111567810615),(878,114852675792881974466011165),(879,11806479192865622130736),(881,282270278373146871828672757766),(882,3383607),(883,34758831188952051322503190),(884,309521584070553915114117136413),(887,3547447),(889,76473708765663080014413981),(890,3383611),(891,3416379),(893,14020088512500852293692),(894,960671696029278924051612762146),(895,3350845),(896,1035926881885814886),(899,10551893426970166534161),(900,1085492869287542944),(901,38688024556625685391785998),(902,3547457),(903,3318087),(904,1139547611231781084),(905,30226576963107594317611036),(906,576527279736946744),(907,15052993570294320398402),(908,1089951383434608754),(909,12212194965348715659298),(913,2951834876848168452110),(914,3514703),(916,1080944184179867760),(917,130305953980587),(918,9335151511563212128465),(919,11745214507),(920,1089992070331449490),(922,13208413754460270772294),(923,2535600816102142132265419658395682),(925,1139543212648317130),(927,702641815480746012),(928,1116972981198831736),(929,157234122432537),(930,576504185160417297),(931,132505916383377),(934,3449191),(935,9335151512112900833489),(936,9335151511563212128460),(938,2271889873848535090615370251567138),(939,270248416054059033),(942,3416427),(943,3481963),(944,16980123805),(946,14942407690241203339330),(948,170428060852274),(949,9335147007963584700620),(950,623996742093032377856596467912),(951,1026942225639661710),(952,15089733922307694616582),(953,3416435),(954,3449203),(957,11806479223652350337056),(959,7627097171416228316220263823319101),(961,1080949682677350433),(962,623991300635202684411559485472),(963,37783396497502685851615297),(965,1026919683100868776),(966,123617277192009961460531234),(968,576529479028670524),(969,70374650331191),(970,8634125667475574325417),(971,2434178864865468816020628893401122),(972,139104597410005),(973,14764679249),(974,3440768),(975,3473536),(976,70374650331158),(977,96718788228419618752167965),(980,132505983910093),(981,114859759342597481028821024),(995,810742502202212376),(996,96718788228419618550841369),(1010,2329668603827925542803029412029136331589442111276283396130),(1011,30225912763214154443350056),(1025,102816485294234),(1026,1035942277397692616),(1028,819735405792378934),(1030,837749804301860922),(1032,864771402066083904),(1034,927840490828922958),(1036,7822338331537795268742),(1038,576493741612023834),(1040,139104395854029),(1042,2454431560583041301546289728946210),(1044,1540287703315791951),(1046,4722659249284238802973),(1048,1135006073687965820),(1050,139104462790813),(1051,819754099772031030),(1052,128108608217258),(1053,96218408689799),(1054,1139547611097555113),(1055,1058449279075868826),(1056,55011880446865041688707097),(1057,932356186829086859),(1060,1053944579131539622),(1061,14564368538),(1107,1139516820879220896),(1133,74962403881183749829214386),(1134,196819561537603),(1135,196819561537571),(1136,125359158403281),(1137,129206509445262),(1138,563012083009585200),(1139,2629919),(1140,176473763954710),(1141,576496490458251296),(1142,3449209),(1143,13872496542763753201752),(1144,1666447868389384242),(1145,594245071879327059109264850984),(1146,3481959),(1147,4722884455657577693222),(1148,3088512),(1149,544999334170386520),(1150,129207381934287),(1151,8929251073351306870944),(1152,1058448728514674830),(1153,76473708734137883092770989),(1154,3506304),(1155,576491542320398358),(1156,8855139778499468304443),(1157,114363101405199),(1158,1094477525801844870),(1159,113812742217870),(1160,9298240006267967611082),(1161,129758144094347),(1162,76473708765660331235451051),(1163,2629947),(1164,121508920787008),(1165,1139543212648366288),(1166,914316493377355804),(1167,125359090827418),(1168,38688024574640083901267982),(1169,7121285487298574753916),(1170,3481935),(1171,576517382521610257),(1172,132505648308384),(1173,2580767),(1174,76171477310752275358351477),(1175,125359158337743),(1176,1139536064547512480),(1177,1139536063943147673),(1178,139103523545288),(1179,139101174341792),(1180,139102114128026),(1181,127005875364010),(1182,139103523045530),(1183,125358554357967),(1184,954878032853188672),(1185,2629943),(1186,2810167),(1187,1292563883072208918),(1188,16980418780),(1189,3449175),(1190,2810143),(1191,396355252263272470),(1192,1414199006430904349),(1193,4722911482201734832153),(1194,252231819058216974),(1195,1292563332980850710),(1196,2810191),(1197,76473745654662473696542925),(1198,3416445),(1199,2332724717515814161207132285911046),(1200,96718677800186443045756969),(1201,14315123807345938333762),(1202,1139516821147631770),(1203,16980418748),(1204,846779546229497995),(1205,129205167055014),(1206,8154402232965622792246),(1207,136352327803005),(1208,136352327802993),(1209,2744607),(1210,1292577078822617102),(1211,1135039057694302232),(1212,12953518233),(1213,120960171901073),(1214,1121521666105155791),(1215,106114214789273),(1216,1134992872366907451),(1217,562985690770702365),(1218,8486340029205837258813),(1219,8929061886975671803965),(1220,8634067137725399154892),(1221,1085481321395232934),(1222,13208413754460270542886),(1223,133055672647882),(1224,102816082436235),(1225,113812004266123),(1226,1117025214578606248),(1227,100617059377294),(1228,1035930179346415643),(1229,70370891841550),(1230,869297544702107818),(1231,106115020071065),(1232,16175014089),(1233,3481969),(1234,1040445877024571527),(1235,1116994424628682904),(1236,9298244509315087302825),(1237,1116998273120780461),(1238,1053957775351300234),(1239,623996740321928747606865051800),(1240,1135037413930401964),(1241,102816753819802),(1242,1085495066498539680),(1243,2028404384168011861222355525255174),(1244,455612715245090992391564951686),(1245,9150639008432972570679),(1246,1630414672786972770),(1247,13651153631026661179442),(1248,9150449851754151936057),(1249,9298028310144560210076),(1250,9298028310144627318940),(1251,8412710712440176369806),(1252,1085492868750647503),(1253,16242229475),(1254,1026934525031293073),(1255,129206509420686),(1256,129207784038539),(1257,113643749955255696299327544),(1258,1139543212648317098),(1259,916185046192899905250831196258),(1260,113813010899079),(1261,129205167054990),(1262,133056813564109),(1263,626464155521392690510996897824),(1264,1139544862318485724),(1265,2040035),(1266,1139536064144818376),(1267,1139547061408702637),(1268,120960373448851),(1269,103915594293390),(1270,788221204657979531),(1271,11585073225236054728730),(1272,134706416476306),(1273,6936818041062578905222),(1274,139102986403949),(1275,562985691509047338),(1276,1085497268072218825),(1277,75263786704774878870053000),(1278,132506722271444),(1279,1089956881932107809),(1280,125358822776992),(1281,132505916866767),(1282,1139544860908855483),(1283,1288072925882269707),(1284,14020088508102268911676),(1285,1026919682631098536),(1286,15302631624),(1287,7084252354570109820987),(1288,1026942225639637192),(1289,15772303565),(1290,1103507267595632840),(1291,16175169743),(1292,136904500256972),(1293,869295345544462493),(1294,990894733768474771),(1295,7626810007715158032248881940398136),(1296,8634112159971199967296),(1297,34155069304961331951280145),(1298,12953493664),(1299,2028404386284037923462673126735878),(1300,132506453704913),(1301,14497194144),(1302,74962256181113874556321936),(1303,14765596832),(1304,139104060383445),(1305,120960843423946),(1306,129206576603334),(1307,16980541628),(1308,14094540954),(1309,157232310468633),(1310,120960037953681),(1311,576527280542253112),(1312,563016481593032760),(1313,1292566082363932698),(1314,15436734669),(1315,1053963273178300620),(1316,11806479192865420607517),(1317,309521584070535900715876286496),(1318,16617053865335653569010875946061873158),(1319,7505387856700126030729720984199195),(1320,13356005721448725102666),(1321,869298094524833945),(1322,563012083009781840),(1323,125358889861273),(1324,113647919311233919278915609),(1325,1288061931168702486),(1326,85772108693537),(1327,139103993348301),(1328,129207784300683),(1329,2744448),(1330,576504187979350030),(1331,70370891874326),(1332,576524531696156754),(1333,576504185160384529),(1334,396361849333006350),(1335,396355253806825498),(1336,3408000),(1337,86447494099214436525146126),(1338,576529479565672508),(1339,78623671582742),(1340,576517383058481174),(1341,576529479565672540),(1342,100617059377291),(1343,869297544769020057),(1344,1139536063943418009),(1345,3514711),(1346,118761215697041),(1347,1504317179809054790),(1348,2028448958170856148560897942634506),(1349,112163609231488),(1350,576493741612089370),(1351,576493191252230170),(1352,15906521293),(1353,576527276448301081),(1354,106114483224733),(1355,9335169527061703000269),(1356,157233854021658),(1357,7121294492848293650486),(1358,129206576603271),(1359,129204361502859),(1360,132505044336775),(1361,106115490054297),(1362,15906570445),(1363,71031291808897980798419078),(1364,188022394601527),(1365,188030649040966),(1366,8929278094948735500492),(1367,7302553858654636807934968194465862),(1368,2951834874649145196561),(1369,68915671624569631903293594),(1370,136905372598473),(1371,139104530301141),(1372,1049465169229701254),(1373,127005338452137),(1374,103366643761299),(1375,1139543212178514109),(1376,12952510521),(1377,1288072926284955665),(1378,14295892128),(1379,544755278406032920444406988938),(1380,869297544366366874),(1381,128106058186921),(1382,188024206442515),(1383,12953518113),(1384,136902150979737),(1385,13959930001),(1386,13758603409),(1387,576496490189815840),(1388,869296444452053046),(1389,12507189738243388162054),(1390,1414234198319259698),(1391,2535581007851665260734022372622370),(1392,4722911482202137485337),(1393,4169319985712596197393),(1394,157239759601690),(1395,145657470096019569166547312004427082432546),(1396,8523422699330979070151),(1397,396355252263264270),(1398,1139540462862344379),(1399,157231907807249),(1400,124526480584161725298573400),(1401,940892767316807880223641993324),(1402,111833755575368701075939378),(1403,14764630043),(1404,120960373629133),(1405,12618099930802298748998),(1406,12953321533),(1407,562985691509030944),(1408,8633913992245572591751),(1409,576496490458316832),(1410,114856845130852399227568188),(1411,1085492869086216396),(1412,106115422855328),(1413,8486439136441965019275),(1414,106115422748829),(1415,139102516641946),(1416,96718788498638895130804256),(1417,9298240006267967496396),(1418,96218677207186),(1419,235851150409750),(1420,1139543212648267957),(1421,188022394601497),(1422,120956816351315),(1423,544980636566429710),(1424,136355885244596),(1425,1288072926284922897),(1426,626472924366164552817562976456),(1427,14765604891),(1428,14764564507),(1429,9335174027361922941128),(1430,103375480992927936206651414),(1431,157240565096480),(1432,9335169527061367455956),(1433,103366642786331),(1434,11806479192865622065184),(1435,13355960682703672369226),(1436,9335169527061367455961),(1437,113652604392412726822567977),(1438,16175169737),(1439,1085494519091855561),(1440,8194979881215310306588647251050566),(1441,132506923581645),(1442,1630361895557636173),(1443,13318999609771288756258),(1444,129207381745803),(1445,96218677100583),(1446,1139516821147566234),(1447,1089975025887764626),(1448,8929066404872709161106),(1449,1139543212648243401),(1450,1139539913106481325),(1451,16242270413),(1452,8929070911221921120426),(1453,1139536064144801946),(1454,139104597278893),(1455,1288059731944095769),(1456,1026935627563204762),(1457,13556752411),(1458,102264782405655),(1459,76473745663681218561597640),(1460,1035947225267167434),(1461,129207180632271),(1462,16242041037),(1463,66498041368780108440174737),(1464,134705946730703),(1465,133055672606925),(1466,1026940026146586778),(1467,623992811276126011666770133146),(1468,96718788480624495413166097),(1469,1040445877025063113),(1470,98416425255046),(1471,123616834470152191827386402),(1472,13208413748962376736809),(1473,1139516821147631786),(1474,157233854021646),(1475,114852675792886373519163437),(1476,282280554205729115229634494482),(1477,109415461452963107158966287),(1478,4722884429816101527578),(1479,1026942225639629000),(1480,133604220297363),(1481,1085495067505434827),(1482,9187564041576107335884),(1483,9335115476167982416072),(1484,9335137998015148269772),(1485,623996742093032377856596500680),(1486,113812742193227),(1487,132506990731433),(1488,1094477525197996179),(1489,1040445326933483655),(1490,13355924648406880313355),(1491,70372435427354),(1492,8929066404873044705419),(1493,626472622208523650349258932396),(1494,235848935407630),(1495,13959954589),(1496,788210208669253766),(1497,73147133372170714242826386),(1498,1026934528051200142),(1499,129207784562858),(1500,11437499272096421175334),(1501,1089973924496793739),(1502,133055739748498),(1503,11585118260682304167978),(1504,1026942225102790813),(1505,8412710711890353062045),(1506,1139531665762648237),(1507,9335174022963138257056),(1508,9335137994165783757000),(1509,139102315061402),(1510,6973707030560253272199),(1511,1121528814205796553),(1512,129207784546474),(1513,76471457997153916479946886),(1514,111225898279992691517685777),(1515,15772115115),(1516,927843788289327131),(1517,1080966175620202523),(1518,1085496717980590253),(1519,1135039056150757441),(1520,13577366650333306880080),(1521,1504258905692782606),(1522,100954161410918088182415374),(1523,1089970077414260850),(1524,1026919682832433320),(1525,837768498281513018),(1526,103366643802285),(1527,842269349062525062),(1528,103366643802282),(1529,842270998262898835),(1530,9335169527061367193780),(1531,864790096045736000),(1532,1135039612953886892),(1533,1035941176878358592),(1534,102816753819818),(1535,101716571013289),(1536,76473487157030168680571050),(1537,1139547061341700269),(1538,1139539913509036205),(1539,842269349196808334),(1540,139104396075240),(1541,1035929631335964806),(1542,101716571005070),(1543,16616688715104353277841031299877453839),(1544,9150427318911669158008),(1545,927841585709244470),(1546,8486321992267675230262),(1547,869297544769216672),(1548,9335151511563211866284),(1549,1058470170803527855),(1550,1053969871657287846),(1551,68915893012529461171970218),(1552,136902151053472),(1553,1139542662825058485),(1554,14765260889),(1555,76171219011303095642980518),(1556,127007485976711),(1557,96218610016391),(1558,788223404419457159),(1559,788223404620783751),(1560,125358554357905),(1561,1139540463399272636),(1562,1053944579802652841),(1563,13577348635934797389872),(1564,65289410570967669760229521),(1565,139101174456504),(1566,16175128777),(1567,1049465722005479594),(1568,11745443855),(1569,1085492869287575764),(1570,76473745672688417816412376),(1571,17115838894688055840930399396028547106),(1572,52174511276858908223245567086349860904),(1573,120960373448861),(1574,1058470171273437386),(1575,129206576603278),(1576,113813010899089),(1577,1116994972370542650),(1578,1116992773347287094),(1579,106115154387104),(1580,1080981022584717456),(1581,73148646153820041421373643),(1582,139101174431917),(1583,76473561182725833286451372),(1584,203417369329699),(1585,132504641339545),(1586,128104850071694),(1587,1135044011470176425),(1588,136902151209113),(1589,626472622208528154501192302766),(1590,918845935957803149),(1591,125355064271002),(1592,9335156008563756302517),(1593,129204361732238),(1594,106115422724241),(1595,1080994218401956011),(1596,102265051635847),(1597,129206509232273),(1598,16980197523),(1599,13208386729564038815782),(1600,1058471270650429582),(1601,9150454358654328348824),(1602,139101174423733),(1603,76472970675218251997610152),(1604,1067481767030939814),(1605,130305752514731),(1606,100617059385513),(1607,139104395960509),(1608,8412584594056745967788),(1609,2312442299146564760276648040136722),(1610,1612345848116142118),(1611,11745214503),(1612,4722888963654916038679),(1613,1974501),(1614,1135033563760001095),(1615,74962293209725405503021223),(1616,990907380635639962),(1617,8486434613047034208390),(1618,96217670500491),(1619,2028399433919380983149711151349784),(1620,9298276032309361516649),(1621,1080981022718935184),(1622,1121521666105139403),(1623,1765440743427858438),(1624,1139544856949137563),(1625,9298240006267967209642),(1626,9150675058121249792105),(1627,564555066033151200969620537478),(1628,1116991675178483832),(1629,129205234262191),(1630,129204361732262),(1631,7674777876003038527624),(1632,8412584596256037658792),(1633,604187283391430093873675198619),(1634,164713282643592123120496281013406914592793),(1635,139104060186811),(1636,30225396254380090508771338),(1637,8744603470485026955437),(1638,16980476092),(1639,1000293334364073782189368819741),(1640,927825091357057057),(1641,1062978719843836079),(1642,124806650757288),(1643,8412557571359201657000),(1644,8929151952371149840465),(1645,9298249016208954138736),(1646,106115422945461),(1647,136905372762313),(1648,9150404784419448447030),(1649,136902151209129),(1650,1035947225200017569),(1651,113643749955257346237980728),(1652,15089733908563463725062),(1653,102816082665638),(1654,247604330274300416515931127814),(1655,14094123083),(1656,563016481593065532),(1657,16175136975),(1658,102816082641051),(1659,1058472370229600456),(1660,1058472918575866025),(1661,511805451490984386646572033744089213370402),(1662,12953395353),(1663,75264561540098963818348705),(1664,11437499272096421175318),(1665,16175112400),(1666,1139513522210095258),(1667,846779546028318867),(1668,9150404794861318774800),(1669,96218677321863),(1670,12215058455),(1671,1139544861982597307),(1672,1085466477988249768),(1673,810742502202146832),(1674,11744403495),(1675,1085494517682217105),(1676,102266795671575),(1677,28455182449),(1678,170428060852262),(1679,1288061932712206361),(1680,157783609983014),(1681,1288065231247089690),(1682,11806492703664571342873),(1683,13577312602188029632529),(1684,136355549028417),(1685,1026942225639252121),(1686,1035911484024561697),(1687,544971292731113504),(1688,1117027412326547608),(1689,1504258905759932430),(1690,139104396075216),(1691,96218609991815),(1692,1067455927769473194),(1693,9298244509317503516844),(1694,1666447868389384290),(1695,1040445877024596103),(1696,129758144512187),(1697,1914089222441812010),(1698,113811198918795),(1699,129207381909651),(1700,113811198886023),(1701,113811735830663),(1702,14351864159359312551942),(1703,16175169681),(1704,118761148645521),(1705,1026939473034977425),(1706,125354862911633),(1707,1139543762806513837),(1708,1026934528185737369),(1709,96218676256783),(1710,93698208146201735961165839),(1711,2213875024314650247182),(1712,9187577554575086420152),(1713,14351864157160289263626),(1714,1026940026079535257),(1715,12953493683),(1716,1139543212648358057),(1717,125907034710040),(1718,1026941675011047577),(1719,11585037196439035527179),(1720,1094503367077175502),(1721,1049465169229701263),(1722,9335169527060830093465),(1723,1026941675816779983),(1724,1414163272303001629),(1725,139102986346675),(1726,995407130697097386),(1727,8412706208291061235857),(1728,1121528813669023904),(1729,959370085461631116),(1730,125359090770065),(1731,5132046387855317505098096957554844),(1732,106115490029721),(1733,1139531664621772981),(1734,9335137971074227364009),(1735,13872496542763753201720),(1736,10588949045255738941466),(1737,891425031574052344718489354278),(1738,132505983983824),(1739,2028404386283927211470834052063238),(1740,9187564041575570415776),(1741,1121521665501135008),(1742,9187505490932324892829),(1743,1121521665500774557),(1744,213862125977699),(1745,4125806661722910743014263376384913609589063714),(1746,120960172171409),(1747,1139536064547455136),(1748,139104060121269),(1749,8633913996643820470441),(1750,1085497268072161425),(1751,4722884455657577725994),(1752,8892380107599735521449),(1753,1121521666306441376),(1754,1121521666105155729),(1755,1139536064883073169),(1756,927825094242934862),(1757,9150404801458388541468),(1758,1288072927828508689),(1759,76171219020335034714677419),(1760,76169411027718040785748122),(1761,1163303),(1762,319503),(1763,114852565058373786924490781),(1764,96718788228417418722279441),(1765,195614475623089175148057739279),(1766,932341341542989959),(1767,157239759790112),(1768,96218677125259),(1769,9298239962829606625341),(1770,911196412064095052748571549750),(1771,13356005721448724906026),(1772,1103507265045233832),(1773,76473413581743948660441260),(1774,66498483964537087903039633),(1775,1612345298024783910),(1776,1094478076094881946),(1777,6862837375893064073265),(1778,9298240005716868702286),(1779,9150512902143969075257),(1780,74960116241692341310070841),(1781,810742502202245148),(1782,1080962878159519856),(1783,1135039612953886909),(1784,1067478468093370536),(1785,1288061931168702478),(1786,7626800101776549144912080545464376),(1787,9335169500120178032760),(1788,837755302261776400),(1789,76473413397068869972475955),(1790,1080990361922953287),(1791,76472970675220451356410024),(1792,86445796998759657125822496),(1793,1053957225595887754),(1794,106115221528733),(1795,76171477310785256679997496),(1796,4722911480553876947000),(1797,1103514962096447634),(1798,4722929496602325114972),(1799,8670987639219748421766),(1800,139104395853997),(1801,86447051377356669375610912),(1802,626472622208523650899014746256),(1803,1288061931168702489),(1804,1080980472493310064),(1805,1117007070220255384),(1806,8966171587494268223688),(1807,138554572284025),(1808,1085492869287116953),(1809,1134992876326101017),(1810,8892384600202501546150),(1811,9150454359204419666040),(1812,8929093430319905046642),(1813,1288061930967343126),(1814,1026935077941280921),(1815,125355064238225),(1816,136355549028477),(1817,111225787635561995961163824),(1818,12322934004626023915534),(1819,85771571175457),(1820,16980246688),(1821,2072805),(1822,1134986279256711183),(1823,842273747645841542),(1824,1058448729051619497),(1825,114855074027246890924204124),(1826,124526480584163924321853532),(1827,864776900563173409),(1828,576493190044164121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a2725c1750f85 0x13fa474cd2501d2 0x6ec14e4e4d88a2 0x1a0c4414e4f8576) (w 0x387c46c4e518d02 0x392e0b88e4a9ca7 0x1eca542c4511509 0x22823d9c87902ee)) (q (w 0x220a72ac8790d0e 0x213a4b8c9711a52 0x58a694c9c1120e 0x167c59e4e57928e) (w 0x396e16086909cb3 0x227272ec92b0615 0x231a72fc8a10d0a 0x3932730c8cb0d0a))) (q (q (w 0x1a1445f4e4d831e 0x10d43df4e639186 0x5ac1c04e658d0a 0x242648488829ccf) (w 0x25bc46c86871111 0x391e7258e4692df 0x39a640081711111 0x1e2a729ce311ca5)) (q (w 0xc6418b826303f6 0x39445ef888884c7 0xdcc18e8bf097bf 0x39ae2a48dd49ca3) (w 0x1c2e04282430e15 0x1bbc0b38d5b0539 0x256c50c4d5b8882 0x39be4598cde9cdb)))) (q (q (q (w 0x2e4a738c8b31419 0x2e4e2218a190ca2 0x20145c98e711405 0x110c459862d1cde) (w 0x22cc49a84f69727 0x253e075894e9ce3 0x39bc49a8e6d1ce1 0x18b44604e6f9166)) (q (w 0x2ad45064e71874a 0x12641ed84590982 0x2144598e71083a 0x2e4c44f818f0f7a) (w 0x22140c687dd01d6 0x252c73788d70d06 0x59c35c86bb124a 0x2140c687dd01d6))) (q (q (w 0x2e4c44f818f0f7a 0x39bc46b8683110a 0x365427e4e6f82d6 0x39bc739c4ff1ce3) (w 0x126422c8a469cdf 0x1aca73ac7211296 0x39d469986b380f6 0x78c17787dd01da)) (q (w 0x16ac32c828917ce 0x19dc42f83a50b9a 0x10b444f862f0ce6 0x39d631688c113c2) (w 0x1ec73bc23100fd 0x24d430c8e749cf3 0x12b4224844f1726 0x39d673788b31452))))) (q (q (q (q (w 0x6e473dc22f00fd 0x87c2e885470a66 0x2e1273ec3a5044a 0x30845f34e7f82d6) (w 0x1d3473e8e7f144a 0x34cc39387210882 0x18bc316885f1182 0x39bc2168b93113e)) (q (w 0x39d446b8683110a 0xe042208e7e9cfb 0x217c4608d330e4e 0x227c73e862f0c5a) (w 0x2214737842d1726 0x21473a88d70d06 0x227c73784550f7a 0x340c6564b939726))) (q (q (w 0x213a737c44316d2 0x21fa73ac8630d06 0x21f273ec8c50d06 0x21e273fc8bb0d06) (w 0x2e4a740c8a30d06 0x5cc3d84e838c56 0x34cc6e285329d0b 0xe94216892511ea)) (q (w 0x3a1e4a684988a67 0x214a744c6830f81 0x255442c4e8b92aa 0x3a3e4aa87ca9d1b) (w 0x3602748c1891529 0x337c5064e93941a 0x3a5e4b981669d2b 0x14cc1d287330931)))) (q (q (q (w 0x27bc188886c8a67 0x34c5b08121162a 0x1bdc492841907b6 0x2140b386b70d76) (w 0xc7444c87b710b2 0x3a5c6994733885a 0x151c22c85329d2f 0x187414686590916)) (q (w 0x1ec11889eb1416 0x62432b89c51d2e 0x1fc399842d1886 0x343466f8e9509ee) (w 0xdf40b5818f031a 0x122e741862f0c5a 0x276c5a481c50135 0x33042b38c67184e))) (q (q (w 0x38020e2c6570d96 0x214c5ec88671b22 0x18bc03f81c50916 0x6340c4816b063a) (w 0x3a0c1be8e95031e 0x7161c18e951406 0x2862245c4b11d25 0x13d427885cf13ba)) (q (w 0x17640e286510916 0x9c0e741c59d06 0x1fc245c22f0462 0x18bc2e88df10a67) (w 0x194c17282eb0c5a 0x13da0e2cc9b038a 0x26c119461d941a 0x3a32328c1cf00be)))))) (q (q (q (q (q (w 0x194e42c886d04a2 0x1f5c43687570fed 0xbac1728be88e67 0x8bc6b982309693) (w 0x37b434088309ae7 0x380617582e51b23 0x8bc013862d039d 0xb945ac4e938462)) (q (w 0x2eca74ccc3b0692 0x79c67f8cf5143a 0x714700837d1d26 0x2d6250ece99045e) (w 0x287650e81b1068a 0x30ec1a489671691 0x9e42398c469767 0x126424a858d0b1e))) (q (q (w 0x252c2ba85e30bd2 0x1adc35c875d0ee6 0x32b46bb42798a0a 0x69434684c508c6) (w 0x319469b88a319fe 0x22ec316807b010a 0x116467785788bc7 0x59c35b82790eba)) (q (w 0x23140e885050bc6 0x1f0446988cd1062 0x5ac41788951172 0x34f426442798c5a) (w 0x15e42ba83db0cba 0x364a2f1c75d0ee6 0x33a4119875b0372 0x59c51d807b0102)))) (q (q (q (w 0x14142f186b70e96 0x1f6c3dd88bf03a2 0x1fec4478ded118e 0x18b413c86811046) (w 0x38041be83430622 0x81c10281fb1766 0x5ac31c8a1d03e2 0x34340e2818f0312)) (q (w 0x7ec5d94279831a 0x1a0446b85e39d32 0x9e60e28279119e 0x230466c80851d2d) (w 0x19763de88cf113e 0x248213cc62b04f1 0x15723a5c0850486 0x239c0b2455d8892))) (q (q (w 0x13fa0bec12702fa 0xce43fe48959b2a 0x90c3de492191ae 0x54e0648152943b) (w 0x235a559c1331565 0x2e40b14bb38cf2 0x2b205cc0e50216 0xb8c5f341418282)) (q (w 0x238405a4c4785d2 0x39342704cad822e 0x7a45f34cef89f6 0x5ac73383550282) (w 0x1e4c01787188283 0x2f9c13681e301ae 0x2dbc03680ab06aa 0x31d42418477029e))))) (q (q (q (q (w 0x217c24d84fd1862 0x286446a868505b6 0x22cc56a816b19de 0x13841eb80b2805f) (w 0x269c0a0802f09de 0x235434282db0202 0x2b540b58cef1432 0xf5c70d402f9166)) (q (w 0xbc46784550166 0x2b540b58cef1432 0x1154738402f9166 0x2d40a6838080db) (w 0x386c27e83d70283 0x2b540b58cef1432 0x1afc0b4414d9166 0x120c0a7812103d3))) (q (q (w 0x53461880a511c2 0x1f74075802f00f6 0x235403688cf0d0a 0x22cc56a8cef1432) (w 0x1ef2017cacf02d6 0x27fc3ee802f02e6 0x13f43d48a56805f 0xbc0b588b309fe)) (q (w 0x13840b787fc80db 0x28a43de84af09f6 0x22cc631806d08aa 0x3612036c02f02d6) (w 0x1ff40b787bd195a 0x44c1c0822306b2 0x311c0b588b30222 0x2832052c02f159e)))) (q (q (q (w 0x1ff40b787bd08a2 0x13fc1c088b306b2 0x2b3c62380a509f6 0x7a2052c02f02d6) (w 0x5bc3de80ad00f6 0xd6443987fd024e 0x1a141c083450446 0xbb4623810f11aa)) (q (w 0x1b4467802f02d6 0x5ac1c180a501c6 0x1c343c78370805f 0x1a0c192867d0d46) (w 0xbc0bb888480db 0x35543fe40a58f7a 0xbc44288b302e2 0x2465240a5814a))) (q (q (w 0x2940ba87dc815b 0x112017c02f110a 0x295c280404587ae 0xf3c1e48a34814b) (w 0x44e1328bf2821f 0x1ec20a6c1730f9d 0x33c4d64223886a 0xa9c1174371826a)) (q (w 0xf3e25b8aa4854f 0x1e4e2cf8e591865 0x1fa3d4c83f00fd 0x24d433b49ff9ae6) (w 0x2fce144867696df 0x31d624c894d1645 0x174a09ec5d90279 0x39fc4b78a190892))))))) (q (q (q (q (q (q (w 0x3a0c2ec89dd17be 0x25bc50c84b1141a 0x373a652cbdf1cfe 0x33cc5ef4cad82d6) (w 0x34f63178e7499df 0x280c67785651419 0x32944b78bdf1cfe 0x2194341887699df)) (q (w 0x1be434f8a989b9f 0x39fc74a84f69ccf 0x39c64b78bdf194a 0x2f7c2278e7f1419) (w 0x126407b8d3c9d27 0xe9469987211296 0x33bc740896f1cfa 0x25bc316807b085a))) (q (q (w 0x48439147219ce2 0x1304262872387b6 0x13ec0b5872108b2 0x33bc7408ca51d26) (w 0x1c8603d8e71085a 0x39c469ec44f1419 0x2cb2749ce7f17be 0x1bac37689251506)) (q (w 0x1bac6e1829e8dd7 0x10b46778e8104a2 0x2f7c74187211ce2 0x25bc3178e7501ee) (w 0x25cc54c4b2d9d26 0x13141ed8121082e 0x276c03f49738982 0x1c845968dcf1b87)))) (q (q (q (w 0x2cb674487b08e43 0xe9473e862d12dd 0x1c866778e810e42 0x32de0058007196d) (w 0x39d463ac0f718e9 0x13ec22c816b0c5e 0x32944b78a0d148e 0x113c2248cef1d02)) (q (w 0x39c422a8b2d1cfe 0x39f2390c72117be 0x25bc39083a50c5a 0x2c8a390ccef1d02) (w 0x89a4b7c08512ea 0x16e21380af00b6 0x232c46a8b371185 0x221434388d4815f))) (q (q (w 0x1c84243897092eb 0x25043448e18965b 0xc04a8ca29283 0x2212106c20d0422) (w 0x282a59bc8cf0d12 0x340a173c2ef05ce 0x2ff45ac4bdf8886 0x328e73389ee97fb)) (q (w 0x330c0ce89d90415 0x169c26380d30b0e 0x2cac30c83ed07d2 0x252421e8941164a) (w 0x104c26b84f7148a 0x2cb44f1862d0e42 0x82e67a807e833b 0x6721f6cc3500fd))))) (q (q (q (q (w 0x25c20cec721090e 0x1a1c44049418962 0x1a1c5fb49d99196 0x54c2624b2d9972) (w 0x26844a04153825e 0x2c5403f4ca5833a 0x33be09f81909987 0x19dc22184fd14ae)) (q (w 0x11dc5ad89350902 0x2f7c0ce83e3073a 0x1fa6e7c721194a 0x252450c4e67846a) (w 0xf8c6e7897109ae 0x18426e7c721033a 0x24fc4c784fd19de 0x135c25684c71292))) (q (q (w 0x1c840ce8971096a 0x2d9c23346119b9e 0x24d44f280d308ee 0x373c3908ca5033a) (w 0x2cb20cec61117be 0x6960d381a50352 0x135c55080b101a6 0x373c308819d0886)) (q (w 0x21f41ce40b18e42 0x21920cece190d12 0x1f3a308c8710d12 0x24e24f2c7db0d12) (w 0x1092550c7210242 0x2a844a7839f07c6 0x1c8450c855d13ca 0x62c0b584f70936)))) (q (q (q (w 0x12da2aec0b109fa 0x2e5a550c391072e 0x32fc03f49f993f2 0x236046822716cf) (w 0x345c0228aa113f2 0x252469f855d12e2 0x62c0c384f70e42 0x112113c0b109fa)) (q (w 0xd8463c808d035a 0x16ac058818b030e 0x2d6c24086771462 0x11dc1c9894909fa) (w 0x1164b8872109ee 0x2cb4048803900b5 0x1144f4834d034a 0x28c458586770b56))) (q (q (w 0x61c1c9848108ee 0x25c43908ce50162 0xe611384fd09ee 0xe4022c9a1096d) (w 0x13f40c584f712e2 0x29140ce40398162 0xe473684b1095a 0x1c844a484f7044e)) (q (w 0x16e22280b08073 0x16c39084d70071 0x16e5cc8a468073 0x1c22046cb9312e9) (w 0x13d427787211462 0x262438440919936 0x1c8404885230b3e 0x13d422484ef0072)))))) (q (q (q (q (q (w 0x16e23b805a8123 0x1c841cd839708fe 0x12344e040b18072 0x89e26b8aac834b) (w 0x2cb22aec0390e42 0x25d60da81af0366 0x213a4c4c4e9152d 0x15724e0c8610d0e)) (q (w 0x1c844ba89891732 0x2c42ae49f98162 0x1574274895a8abb 0x15764fc80910e42) (w 0x148432a893513c1 0x244390855d1236 0x1c822aec9f90962 0x3a0c4ba80b11792))) (q (q (w 0xf54048855d0bb2 0x230c343887e87ab 0x2441ea85ce9237 0x2442d48b068123) (w 0x3a0c4ba87210162 0x22fa048c55d0bb2 0x58a058c87f0d12 0x11640908495129a)) (q (w 0xf562028a91098e 0x67427489dd0c41 0x25c43908941095a 0x3ac1ea455d8122) (w 0x1c4420585ff02d6 0x12d44f2849b0aba 0x12b40ce84e90732 0x1c84048894112e2)))) (q (q (q (w 0x21e4344889c8123 0x1694310419d8072 0x13b40c384fa87ab 0x105c4ac84988abb) (w 0x18b44278bfb01ee 0x131c22c83db0c5e 0x10b44b88039098a 0x1c8432d891909ee)) (q (w 0x116474344178122 0x2fec07b89731532 0xe4317862d109e 0x5ac27b842d12e2) (w 0x1c8432d891909f6 0x105e20b81210122 0x28da2d2c0eb12dd 0x18422e7c61b0512))) (q (q (w 0x340403f81b91202 0x279437582b7053a 0x2c940c580a91a1a 0xe41c9839718b2) (w 0x13ec27b842d115e 0x18bc42e87210122 0x18ac59b84170d12 0x25c431680b1074a)) (q (w 0x1eec07b896e8c23 0x2c41d286111862 0x5ac317862d10ba 0x24427b84fb085a) (w 0x105c34488af12e2 0x1962058c72109ae 0x24a46d344178c32 0x16a42cf8a468c23))))) (q (q (q (q (w 0x1c4630c87988dd7 0x1e663df86870f61 0x1c8e260872316b5 0x65c129868f0e71) (w 0x2aa414f863f0956 0x6e44e08d1d01ee 0x10642a283df0c6a 0x1a6c4a589251236)) (q (w 0xe941d383a1020e 0x64435c86bb073e 0x4fc0b2830f1562 0x11a422a87990242) (w 0x142c046867708b2 0x17344f089d908c2 0x113c391847b0ce6 0x13cc514816b085a))) (q (q (w 0x1c8404889750c22 0x18d448d430f8162 0x2e144eb89c10a0a 0x1c7c220875d0ee6) (w 0x131c1ed84190e4e 0x278404689d9061e 0x5ac391847b08c2 0x1844279844f085a)) (q (w 0x2c451487210122 0x135c27b408d92ea 0x1c84048808d061f 0x1e6422a830e811b) (w 0x244390808d010a 0x30345f4408d8162 0x173433b86590512 0x2cac03f86190b56)))) (q (q (q (w 0x2524224844f1452 0x1c8403d84d709ee 0xe8604680b10122 0x1c82255c3a50b49) (w 0xf6c20e463f89ae 0x173c5ae853c8e3f 0x113c59585cd0cb2 0x310c30c84f70892)) (q (w 0x18fc4a480b10122 0x194a29ec721011a 0x34340c883531d2e 0x18bc157853d05de) (w 0x2cac33b85cd0cb2 0x11540b586190c5a 0x310c2168449089e 0x252474184f709f6))) (q (q (w 0x2c404887210c7e 0x19ca046c3a1011a 0x10b420c40b1988a 0xa243a7865885df) (w 0xe8630d84f70cee 0x24439088970161 0x2340ce80391caa 0xfb617c83ec8163)) (q (w 0x17c18883f116c1 0xfb4433807f17fe 0x173440a865903c6 0x278433b80b10b56) (w 0xe8422784490c32 0x225c72a84f71886 0x244046819d0072 0x13cc2ea40b18e42)))))))) (q (q (q (q (q (q (q (w 0x184405889350aca 0x395439088970122 0xe6046819d0072 0x35a046c12114cd) (w 0x1e72048c4b9097a 0x19ca058c5e50eea 0x17ec22c84d70dd6 0x1dd412885e50bd2)) (q (w 0x121c31788530f3a 0x484691419d8072 0x20d43f884d713ae 0x29c43ae879d0eea) (w 0x214c01c89050d3e 0x67443388790c5e 0x227c2828487113e 0x18b424388990c56))) (q (q (w 0x226c26b89e0833b 0x20521d0c487033a 0x135c33c821f107a 0x167c4ea83a10c36) (w 0x676243819d1136 0x18b40ce862b1395 0xe860ba88e8833b 0x1fa1f6c1c700fd)) (q (w 0x81c728453d8386 0x14241d1852e8b9f 0x14266f388788747 0x34ba31fc4a51635) (w 0x5d451d46538486 0x1c9e54184988e43 0x1fa39cc3511789 0x341c03f474f83f6)))) (q (q (q (w 0x179e2f38a708f33 0x265c0e1805f0135 0x20f60b78744906b 0x81c5f88c1f0705) (w 0x246e1f484c891d3 0x37724a0c97f1981 0x1384710494d89d6 0x34dc03f495998c6)) (q (w 0x25c62b085d492b7 0x25ce0fd834517e1 0x29d21dac0290769 0x15d24bac58b0d02) (w 0xa724e0ca510fce 0x89465d49d79b8a 0x10a41f18ae893b3 0x9ba4f2c43b084e))) (q (q (w 0x12cc54249f981aa 0x29d66c289351463 0x1a4a542c91517f9 0xa6414e82770176) (w 0x8e438686ef06e6 0x2a8656b867d047e 0x3732349c2770d25 0x28bc1ce4ae9839a)) (q (w 0x36940c78a3d1ae2 0x6c430d8c189617 0x17ec2c4877e8c37 0x175421085449637) (w 0x139459f44218466 0xf1c1da44e5926a 0x71c4b882330a8a 0x34e45fc43b58ac2))))) (q (q (q (q (w 0x60c4ac43c78ba2 0xa4e1498d9292b3 0x25c64d885b313b9 0x5940b380f319d1) (w 0xf1e6df83c6965b 0x2cde11880ad0135 0x333259fcdd5109d 0x218c42e8b618b3e)) (q (w 0x19e44b685d29727 0x1a1442e867f10c6 0x135c4314b9790c2 0x2c1a5e2c8610cfe) (w 0x16a442b8a030902 0x2f1433b868510ba 0x2c1e430867f10c6 0xa2c606cb21148d))) (q (q (w 0x2f1433b8b0706fa 0x217433f88630b52 0x2e5c01c88610d0a 0x2184342867f1726) (w 0x5e40428722960f 0x214c3d689e108f6 0x1154224896d073a 0x34d472c8a17085a)) (q (w 0x1d843f488570b3e 0x33f43e5885d10c6 0x25b460686729727 0x2e4c2e98a170892) (w 0x2c1c1ab835b106e 0x1a1433f885d10c6 0x20ca4b6c03910c2 0x11842858637076a)))) (q (q (q (w 0x19c452388571452 0x20dc5c9896d0b52 0x218c583835706b6 0x2184342867f10ba) (w 0x11dc0224b978072 0x33f45238b9709ee 0xd5c1ad88371726 0x1a1442e85a90072)) (q (w 0x19fc431896d0ce2 0x20ca022cb0710c2 0x110c2ea81e71912 0x20dc5c9896d008a) (w 0x2c1c1a4835706b6 0x1a1433f885d10c6 0x1fa2022c8610072 0x63c0c487ad0e0e))) (q (q (w 0x283427d470782d6 0x2c1e39a887e92db 0x12c00a81f3136d 0x1a7c53381650612) (w 0x2e4e53886f7120a 0x218434289d310b1 0x29663c08a5893a7 0x10be219842f0e2d)) (q (w 0x5ac18e8a4302c9 0x23aa521c38306fa 0x9fc4db4b978486 0x42c0ee80130432) (w 0x59c08683770172 0x1e46192879083bb 0x396a53dc5fd14f5 0xdd41b98237047a)))))) (q (q (q (q (q (w 0x27ac0f18a0a978b 0x8c41198383144a 0xe445788450702 0x135c7294c0d80f6) (w 0xcbc26b88d2983f 0x8c443881f10eae 0x1fec60f862f04f2 0xe40c687db0312)) (q (w 0xf8c425839c98b3 0xf244a788af0242 0xe7c62c84f70936 0x211444e84270852) (w 0x6343dd87db010a 0x10b4606816b031e 0x394a425c07b0072 0x22bc26b8a0d0962))) (q (q (w 0x860188020929f 0x13fa606c3ab0d15 0x253e21684fd129e 0x17e262cc3830071) (w 0x17ec33988db0af6 0x1094295864909ae 0x23b434d889d053a 0x1ae41cf83a5048e)) (q (w 0x2e1422c8aeb0d3a 0x22fc58f84a5057a 0x18cc318885d1a1a 0x16c2295c8d10fb6) (w 0x22744f3840507d2 0xe9426084f71672 0x129422c8aeb09ae 0x394c21688d1163e)))) (q (q (q (w 0x394c29587db1096 0xe40c6818f0f76 0x15ee216884b02d6 0x57c2bf8d011bf5) (w 0x217409085b1057a 0x18d426289e7080a 0x1a6c26084f71672 0x59c22c86b909ae)) (q (w 0x15ec45f80eb163e 0x212c216852b119e 0x1f6c0c787bb02d6 0x394c4688039031a) (w 0x14ae18e8d5e82bf 0x281426285f1062d 0x2f6c2bdc4d70692 0x57c4a746498242))) (q (q (w 0x130403284c482bf 0xcec19e869080cb 0x236e0b887a29097 0x8144a7c1350e51) (w 0x279e0e483a917e2 0x2c7e1a683511bd9 0x29a24f3c1c313ce 0x1ca428280d708b2)) (q (w 0xc6c25f8205118e 0x32645334ca5917e 0x32cc463850511ee 0x5c465281210622) (w 0x144446888cf19b6 0xe4441862f0c66 0xd2c1a1828d0ff6 0x6e44578cd71bda))))) (q (q (q (q (w 0x22fc4f381c90386 0x87c67a45118396 0x5c43fd49e78a22 0xaa6154831a9933) (w 0x1446288821f13ce 0x279e28881c90751 0x279c06881370e51 0xb7472940d18392)) (q (w 0x34418a4ca58072 0x253a068c51103f6 0x22bc0688cd712d2 0x7244f385110386) (w 0x3292288c22f01a3 0x37b24a7c0390692 0x25a614482d9068a 0xb6c72982a11875))) (q (q (w 0x1dd403542a18c5e 0x8bc186879d1756 0x279e0d5824712d6 0x18bc4f38ceb1bd9) (w 0x97406886330c6a 0x326212ec2a10072 0xb7c1b98a1f06a6 0x220c6f687030f02)) (q (w 0x253c4b482890d46 0xab41578633063a 0x14440fd80d10c5e 0xb7c6f642a184ba) (w 0x308c5d5494f85aa 0x1f6c2528e0712d3 0x81c0fd82a1129e 0xabc31788d10a22)))) (q (q (q (w 0x344319825d055a 0x7760ee837281a3 0x124357869f0e06 0x266c48286a314ce) (w 0x22b4411888f02ea 0x129412ec8830072 0x34415780e30543 0x37b446887db05b2)) (q (w 0x5d44cd4511929e 0x144416982a08d5f 0x34415780e311a2 0x37b2150c94f0fb6) (w 0x33ac15082d705c2 0xc6a150c0d10546 0x44e0688113162a 0x5860b083491ca5))) (q (q (w 0x44e06882a70225 0xa8e06882ab0465 0x1f6c01c86af1105 0x1ca431a80fb02c2) (w 0x38c151807b004a 0x58608980d1040a 0x9439480fb13e5 0x972151c0d1040a)) (q (w 0x1f6c25288830592 0x584151823284bb 0xdf412e42a38226 0xa8c0e4872901f6) (w 0x81446880e302c2 0x18bc08980d10542 0x44e01c8a7081a3 0x35420b0c1711305))))))) (q (q (q (q (q (q (w 0x13f42228093138e 0x5c4440425d888a 0xae443242a18ff2 0x5c43ff42a390ea) (w 0x97403f42a7910e 0x217c0178b8484bb 0xb8625f807e85af 0x1312288c3ff0b31)) (q (w 0x17bc2f683170c52 0x19c42d946298c56 0xc944ba46af844a 0x253e0f889f6911f) (w 0x26324f3c0f71a01 0x944547448f891e 0x1e9415e87be93e7 0x308e4958950943f))) (q (q (w 0x2412652c2511a3e 0x25146804cbf8d02 0x15f45c14945892e 0x17ac2fa850f1a1e) (w 0x2e640ce45eb8c62 0x34044a18b108beb 0x199c23a860a99af 0x1a8c3c783250f22)) (q (w 0x33a618f81a28c17 0xad41908d9702c9 0x23ac22080f30562 0xe433e899b15ae) (w 0x18b446a4ceb86d2 0xc7c3484cef8572 0x33d60ae8d63060e 0x299c4838d4d0df9)))) (q (q (q (w 0x19f43508a2719ea 0x31aa67ac3690072 0x22467a4d079396 0x33ac19082b5010e) (w 0x1a8c381837506ee 0x2352675c3690072 0x1a0433f88cf1d06 0x348e09387fc9a2f)) (q (w 0x2cc05a805700f1 0x18e1f4806280af 0x46a059c6d903f1 0x5fc61c403b8076) (w 0x7e60c18a2e816b 0x13f2337c2430cdd 0x210a36cc4ed0306 0x278c2c1453f8a7e))) (q (q (w 0xadc0ba869c9873 0x4641eb8a109a73 0x29c08c4a11822a 0x12cc28640a78236) (w 0x23846ca450d895e 0x1a240bb874a9a7f 0x2c628280b08e97 0x138456a81871b65)) (q (w 0x101e2038c6c9b2b 0x24c2422c0d11089 0x13a439c4bc7978e 0x31b6102822e8e73) (w 0x369e4418dd306e9 0x37ca4c9c99300fd 0x106a6d9c07b0d7e 0x24fc6cf4435886a))))) (q (q (q (q (w 0x26cc5054dbf90a6 0xf6c5284dcd83c6 0x61c2228d9e9b9f 0x37560c783829ba7) (w 0x2aec2a2857d1839 0x37765cf81c70ac2 0xeee1dd83bf0b85 0x35ea6f3c62f05b5)) (q (w 0x35f61a48b831afa 0x296a6d5cdab17d1 0x4840a74c239846 0x37b43428cb89bf7) (w 0x315c45389371c0f 0x379c3178e53031e 0x394649f8e389c33 0x11dc72988fd0ea1))) (q (q (w 0x39441cb848108fe 0x11fe0d78e531262 0xdf403d81f10a55 0x1fc0e18997045e) (w 0x6243ff812701d6 0x21d454087df08fe 0x394c16c81af0d0a 0x7c4324852a88ff)) (q (w 0x8bc0c4837d00f6 0xb640e18c57132e 0x1f6c43880eb00fe 0x11fc0d78e531502) (w 0x11fe6f3862f1cbe 0x14ae0c48a1b0de5 0x8841be82a51cf5 0x394c60f86498cf2)))) (q (q (q (w 0xf2451a80ae8de7 0x13dc5b484b707b6 0x19e430f8589127e 0x135c45b8e530cee) (w 0x32e470b86b70eba 0x2a043ef81790de6 0x22dc6fb87bf0ffe 0x14ac31a868510ea)) (q (w 0x376a057ce530c66 0x116426b88fd148a 0x384c35c894b0c7e 0x1f6c4688ded06ae) (w 0x1bce4578e531502 0x1bcc26b835b0c91 0x1fec54087db02f2 0x14ac05788af0f76))) (q (q (w 0x397c72986330c6a 0x18bc23f8e191bce 0x11fe33f8830815f 0x345c46b452b9972) (w 0x1bce2218e388c93 0x195c31a86331a0d 0x307e33f88a09437 0x2f3441a4d0785b6)) (q (w 0x31746428be9132e 0x37540e28d071146 0x2bc03f8c9b06fa 0x18d46014c859bce) (w 0xb646838be91146 0x326c64282d305ba 0x262a16ec0af00fe 0xb4c16c8be9054a)))))) (q (q (q (q (q (w 0x3174643498b9936 0x270c2cf8daa990b 0x28d24e1cc9b035a 0x33cc317856d0796) (w 0x18bc0c24c878886 0x8944e18c85190e 0x18d422181890ba6 0xb744c5837d0706)) (q (w 0x2be057807f1936 0x324416d8c3b1ca5 0xb6c34288b712e6 0xb7605780d10c5e) (w 0xd243198ccb17e9 0xb7616e807e9387 0x11fe1a1847f1c4d 0x341c4b8c971142d))) (q (q (w 0x228a5fac2dd0c5e 0x390416e8bf512e2 0x1fc1be8c3b08fe 0x18bc16d80af0d96) (w 0x20544e188a288ff 0xb74057898b1a0e 0x1fc16c82d30c5e 0x1fa057c63308fe)) (q (w 0x72403f402b8056 0x21fc058888485a7 0x2dca058c0391102 0x11ec55642dd89be) (w 0x300223fca97148e 0x36c44fe44df8362 0xe744d08c428d97 0x31dc26f85b0902b)))) (q (q (q (w 0x262e1a88be692e3 0x270e1c9861916dd 0x23fa54bc3a51555 0x1fa47fc4fb0902) (w 0x25c03f4aab811e 0x2fd62918df096df 0x38dc3f6816f0f61 0x67632b819c9803)) (q (w 0x1daa0e2c1c50071 0xe5466f476b872e 0x2c463418b10990b 0x2532643ce010071) (w 0xe6c4e1494d830e 0x103e20789dc9387 0x9721b8c00906e1 0x1a1c5bc425d8316))) (q (q (w 0x27664ec8cd293bb 0x30ca5bccc9b1a7d 0x1e0c7094c3392ce 0xf9e52f83e69923) (w 0x12aa385c6890e15 0x9e401c44ab82e6 0x1b5e0ca86d684f3 0x335a0bec17102f9)) (q (w 0x195c2fa4a5f8d06 0x143625a850c8beb 0x38322d7c9710b5d 0xe244af49718d02) (w 0x332e01c8da692bf 0x34a266bc8571b7d 0xd445424cdf8072 0x133670f84cc950b))))) (q (q (q (q (w 0x1c8a343c68713bd 0xe41ba4723926a 0x321c72949df86d2 0x341e3428e08990f) (w 0x29ea385c1770e15 0x1a0c3c84a7b8cfe 0x1e4609b8bba8d07 0x1332542c1b11509)) (q (w 0x1245c244cd8c72 0x8944d84bbb8002 0x18a631485f89a2f 0x34da63ac3a518e9) (w 0x17ac25d4d29812e 0x12ee1a48317140a 0x1b8a2f5cc2f1971 0x2e1a617c049002e))) (q (q (w 0x62427d4b87865a 0xd5c6d5807e9a6f 0x25246ab847f0cee 0x2bc209863909ae) (w 0x104c26b847f140a 0x2c8223fc639015e 0x2a1a69fc9e11632 0x8844ca4da787b6)) (q (w 0x1e1633f87849b63 0x1abc11782a506f9 0x30f459e81850442 0x13542698a0d0d96) (w 0x135c729807f1936 0x6343c242a585b6 0x2de411d8e4d02d6 0x272c057841317ba)))) (q (q (q (w 0x1e126dfc6330c6a 0x1e160b5818d031e 0x22ec5068dbf00fd 0x135c72982a50cfe) (w 0x28a444a4dbf85b6 0x36fc45b889589a6 0x376e16d84d71ca6 0x161c4a88bd710e9)) (q (w 0x107455783db0bc2 0x1d3449287590932 0x1aec1c786f71296 0x10c424f86b70d72) (w 0x3ac2558aeb02ce 0x63c3ef87bf010a 0xee46ed816b031a 0x1ffc4618a0d074a))) (q (q (w 0x22dc44988b511b2 0x192431a89cb1b7e 0x394c2db82a50c66 0xb6c05784d709b2) (w 0x12ac3cd8aea854b 0x1efc4618085074a 0x6343ef818f0863 0x18d405782a502d6)) (q (w 0x15b44da823a893f 0x127c62b82a5145e 0x8ee31a82db1ca6 0x2bc209878509f5) (w 0x10b425587e0893f 0x22ec38484fd095e 0x12ac22a87c08957 0x231424f878509fa))))))))) (q (q (q (q (q (q (q (q (w 0x394c11d867f0c6a 0xa9416d80af0826 0x1bac31989f08477 0x2bb450280af0826) (w 0x8ec2bd8135054a 0x2e0c2f88a46893f 0x381c5fa89030e72 0x281416d80af0826)) (q (w 0x127c11d82a515da 0x18543958730893f 0x2bc209861f133a 0x30ea255caed140a) (w 0x4d4255849f05b2 0xb66152823b0af6 0x21d20afce6502bd 0x2f6c34287ff024e))) (q (q (w 0x1efc34287ba893f 0x18d41d28e628957 0x57c24f84ab1562 0x6240b582db015e) (w 0x20d20afc18f05b2 0x34fc0328995000a 0x2bc209859f1436 0x8ec31a82d9054a)) (q (w 0x11fc21887de85b3 0xb6431a818d02d6 0x8ec0c4818f02be 0x57e31980af054a) (w 0x2524384844900b5 0x315c703405b9c72 0x24dc27d88a700b6 0x8ec16d80af0826)))) (q (q (q (w 0x1efa057c15f054a 0xe020afc7c10cfe 0x1294683423b93d6 0x21d433f8876854b) (w 0xd244b38dfe85b3 0x1ffc34287fa85b7 0x21c434288748863 0x2be31780ae88ff)) (q (w 0x127e40086810ff5 0x1c7a2bdca631c69 0xadc58145f1874a 0xd8e1b181508c3f) (w 0x1c7e3e682c910e9 0x2a52398cc350705 0x7fc24547598302 0x14004809a8f0b))) (q (q (w 0xa7413a86e28137 0xa8c426479b853e 0x220c15c88d08547 0xae4588483590ba) (w 0x22ee3818d24914f 0x26043f5833910ed 0x131c5de84c89207 0x267613d8cce9303)) (q (w 0x33124dacc1b00fd 0xb0e25384a90586 0x2272033c44300cd 0x3dc42c4a1b9bfa) (w 0x2abe0dc8e6694c7 0x296a0eec04903b9 0x304c5314ab181ee 0x2e0e24a84931552))))) (q (q (q (q (w 0xe443f8a7910f1 0x1eac10d8690977b 0xdd41b981db0cd6 0x2fd610a86d686eb) (w 0x304e1838305009e 0x1c4a62bc13318dd 0x11446ca4cc587fe 0x28c45c74ccf9b3e)) (q (w 0x2e3e6288d511b0a 0x34fe5188a0d09f9 0x13b42ae8a2f1429 0x3546737861c942b) (w 0x36226dfc49b1705 0x5bc6f54d8986ae 0x2f862c58be09bb7 0x379e3dc816f0ff1))) (q (q (w 0x21e2020c04100ad 0x1eb202bc7f10646 0x3dc34f88531586 0x29626f8ca67120a) (w 0x17ec47d4df7894a 0x37fe55d807e9bfb 0x1bdc6808ac113dd 0x2b0635c869b0d6e)) (q (w 0xe44438d250fbd 0x213c0bb87ac9c03 0x3836632807e9c13 0x22144678d270f79) (w 0xe4c31287509a4f 0x3dc4304e138722 0xe45f68a8a9c2f 0x2d547098739015e)))) (q (q (q (w 0x18bc1a886790b56 0x1ce631984d70362 0x1fb2545c1c5093d 0xaf416487e9015e) (w 0x2fb6668887896ab 0x160a5f9c28b17e5 0x14d261fc5d1187e 0x1f0a668c3ab037a)) (q (w 0xb9460b4b5596aa 0x299c5998906982f 0x12c431683e49c27 0xff42b943e5895a) (w 0x75429843f587ea 0x14144364e1983c2 0x305442d4e1f90de 0x390668f87fc982b))) (q (q (w 0xe72728c9891731 0x2832087cb6b021e 0xd0c6f04b6b9462 0xf660f683d89bc3) (w 0x395644181770f75 0x21f43d889590299 0x1e943da8958829b 0x5360a6817502ee)) (q (w 0x13e23dac4d91801 0x320227cc4b3087a 0x2e140b1807b0242 0x8ca72dc0f710fa) (w 0x138447e4e65993e 0xe4c640846118f2 0x11140c38ac491fb 0x39b66a5807e958b)))))) (q (q (q (q (q (w 0x341a737c0af1022 0x38cc4644e718592 0x38ce46088d511ae 0x9c273ac1750fbd) (w 0x1fa138c2ad0c66 0x5c43fa4e7d9086 0x24c03f4e7f90fa 0x391c12e8c009d03)) (q (w 0x3a1e057825d9cfe 0x1cfe40881710e7d 0x1fa744ca3112d9 0x1fc43fa816b171e) (w 0x1f9271bce4b1c6e 0x1f9616082c70c82 0x1fb405782b30fd1 0x1fcc3f58903065a))) (q (q (w 0x1802725c65b0fc6 0x339c2aa873704ee 0x165c2fe86850c8a 0x392c17c833e8c03) (w 0x1bfc30087e504f6 0x165c2ca8717071e 0x29ec3b3878f0eea 0x1fcc351879d19e2)) (q (w 0x25c434287ef0fc6 0x116c534433f8bfa 0x1cdc34c87490a0e 0x33c453d827b0b2e) (w 0x1a143f787e30fe6 0x190c0f085fd12e2 0x17f447d86850c8e 0x18063ff868511f2)))) (q (q (q (w 0xabc1b58aa30fd9 0xf043e186450b92 0xc7434284a90aa6 0xf0424e833e8783) (w 0x1a8c67887670f02 0x1ffc2fe86850c02 0x1dfc31a87f6867f 0x23ac69786630fd2)) (q (w 0x6343d387ed0486 0x1e043b3816b0316 0x1e9a1e0c6850d46 0x1fd46c284fd0cde) (w 0x1a8c3b384cb0cc6 0x295a254c3c10d0a 0x25d43fc84fb16ae 0x132c2ec87f50952))) (q (q (w 0x1ffc2fe833f0782 0x162c5ab87f88953 0x295c52082af15e6 0x17643fa84fb0936) (w 0x1a14351878f0996 0x12a43f685fd0782 0x290219fc7ff067e 0xcfc5aa87c3094a)) (q (w 0x2764659433f8ffe 0x123c38a43c1840e 0x152415d8e4f0376 0x123e342867d0dde) (w 0x12a627e8d6509f5 0x180633f8e830ffd 0x198e3dc82431101 0x19be1aa83590019))))) (q (q (q (q (w 0xe0237fca9517d5 0x7ac5f4477f9282 0x326c1c18a251612 0x23e60dc8e568fdf) (w 0x36c46b94941845e 0x182e3be860a93b3 0x15d44fb8b7f0bba 0x346c3af858b177e)) (q (w 0xc944ba867d0d42 0x182e5bf860a95e7 0x2c4454681570535 0x1bbc38682b10492) (w 0x1342584c3250cfa 0x182c39e825112a2 0xfec33e86a116fe 0x17126b2cb090d06))) (q (q (w 0x27dc57985dd070e 0x1d7c4d18bbf0aea 0x11d433e86a11a36 0x1a0c1fd832512ea) (w 0xf0c57343878b16 0x171415a83fb070e 0x346c4d186df11ca 0x25d423a867d0e1a)) (q (w 0xe1e2c58683064a 0x125a1e1ca8315f5 0xf8434a841b002a 0xf0c2f48a510182) (w 0x20ac38b83bf078a 0x2a0c39288b51126 0x1dcc68d875f120a 0x11d42db8e3114e2)))) (q (q (q (w 0x162c341832512ea 0xf0e38e887503ea 0xe345a285050a31 0x346c3af85c10786) (w 0x162c3058b7f0d06 0x68c43a85b71c62 0x22d411f882b0472 0xe346b28a54871b)) (q (w 0x2bcc305825113de 0x22d4449882b070e 0x16dc718867d0d42 0x1a0c192897508ea) (w 0x2c2443a88cb0b16 0xe1e43a85b71c62 0x59c0b180811a99 0x360c0378c5e871b))) (q (q (w 0x13f456a8c31142a 0x90c472406f89da 0x333c6cf87bd085a 0x287444243c39166) (w 0x365a1fdc189030e 0x3ac53c441b8f92 0x33e47148cba8a33 0x227a2e0c3c11396)) (q (w 0x28f450c45dd9902 0x2f1c46b460b89f6 0x22cc342868111aa 0x1c760998ac88dbf) (w 0x36241ad8cfd17cd 0x28347104a1598d2 0x36645064a1d98c6 0x1b7a573cd8109aa))))))) (q (q (q (q (q (q (w 0x1d7c5c54af3831e 0x312257dc79f1336 0x13840a74b0986d6 0x36408b80b50142) (w 0xbf437140a182fe 0xa6c024827f0026 0xb5c54c810b021a 0x224422086b10dde)) (q (w 0x2d642f80f7005e 0x2a043de86531109 0x235401788b314ea 0x29ac3de410b8c5a) (w 0x3dc085889f14ea 0x2354342802f1166 0x18d442f410b8c5a 0x42e467810b04ff))) (q (q (w 0x13b42ae849b0d0d 0x173c12189870f7a 0xbc42382c906ee 0x194e34286a30e06) (w 0xaf405ac4a50169 0x194c44280af10be 0x42c3ee86850cfa 0x42e467862d11aa)) (q (w 0x81c60d8d7d16b1 0x18346974653815e 0x22c441385490572 0xe43518781110a) (w 0x138c4e1898e9503 0x196c0178a8111aa 0x18361b5860c9387 0x18bc46a8cb5186e)))) (q (q (q (w 0x162418f89c310be 0x306c2c08873130e 0xc7442388b1104e 0x272c46088cf0cb6) (w 0x1e043b388850216 0x18324e1c0390d46 0x166a306c8b1104e 0x172416383fd87fa)) (q (w 0xc7c30683770b8a 0x166e45888270642 0x15242cd8cbb10e5 0x166e18e8571108e) (w 0xfa4557872b0cf1 0x261c17e829f09c6 0x48403d883f10e6 0x217c07b8a9905ae))) (q (q (w 0x166c46a89c30c5e 0x1d9c3c084410dde 0x2214351867d0e06 0xc7401788470072) (w 0x42c46088cf0cb6 0x299c17e829a9387 0x2abe33e86ef01d2 0x10862b081c70841)) (q (w 0x22440b38c2f02c5 0x2efe0c183c29717 0x1b3a5e3c2bd0539 0x1b2622f81c10d92) (w 0x9fa617caff1109 0xc943248b030572 0x373213fc87311ae 0x24ac6f94c4983f6))))) (q (q (q (q (w 0x7c440e492b92a2 0x49c19788470462 0x21cc46b86490ffa 0x1ff4324816b1b66) (w 0x1ec2ee4c5f90e6 0x3a409081671646 0x1c62631c8b30742 0x317a6b2c12f0262)) (q (w 0x22cc5f38cc118ba 0x262a6bec379108e 0x2afc4f0498b869a 0x196c324881c957f) (w 0x36260c684a89b07 0x13fa6ccc18918bd 0x2bf46c149c7938e 0x2bf632d82f91b32))) (q (q (w 0x360e44283251039 0x2bf632d864915fa 0x19240578ba710bd 0x87c2454ba78cb6) (w 0xe0451283650356 0x36ce057884718be 0x196c3248ba71b05 0x30ce59e8c32974f)) (q (w 0x2c042718d65098d 0x211c2cf85ab1912 0x167c464857707b6 0xbe44c38c330b12) (w 0x2e9c46b881d063a 0x1f72619c79f0ebe 0x355c6238d65955e 0x2bc1be885f055e)))) (q (q (q (w 0x207418e8c33110a 0x3222619cba711ae 0x1f746d480e911f2 0xabc6c68c4717ce) (w 0x211c459837d0f26 0xe46ab80af10be 0x1a7c68f87dc91f3 0xc245f386f919fa)) (q (w 0x355c47c831d06ae 0x1ff4057885f05f2 0xe45d388d70ec2 0x6ac3ca48f99866) (w 0x30ce0dc88488f2b 0x347a6c1ccb50b91 0x24541184da98d3e 0x2b941768c4705c6))) (q (q (w 0x241418e869f06fa 0x2e9c46b8847103a 0xdf41578aae922b 0x24543ee881d063a) (w 0x217a48ac0af10be 0x2b5a572c62f1532 0x2a043068259058e 0x2ec57288d5196a)) (q (w 0xc7c476869f02c6 0x1e7454789050642 0x23045d388b1103a 0x245444288f9119e) (w 0x1541ed8c7c84b3 0x289c034807b0e32 0x6f40dd82331a92 0x122c14e81fd0372)))))) (q (q (q (q (q (w 0xdf467182af1692 0xc741958327049e 0x1bdc34d83090616 0x347c35b86b90d76) (w 0x1ef43fe87dd01d2 0x235442f8189031a 0x1a1405786df15e6 0x224441382590072)) (q (w 0x235c42388b31162 0x230447c88cf174e 0xf7c0dd8a2680ab 0x20c571829d1192) (w 0x336419580e9180a 0x1ff43ee8be70f7a 0x31a415782e5031e 0xdf41c08ce30ec2))) (q (q (w 0xe4057831d10be 0x1a6c49289050612 0x1ae435d869f0dee 0x211c45888910d6e) (w 0x1f72034c89f119e 0xbb40c480839c82 0x7f601c837d0702 0xdf415782ed1ac9)) (q (w 0x33d212cc31d03fa 0x59411f80f3010e 0x22141908ceb14ce 0x224441381fd04b2) (w 0x227c47c88cf1162 0x217a0fec31d00aa 0x1a40fe82598c5e 0x23e446089cb00aa)))) (q (q (q (w 0x20a0fecba711ae 0x20e42f8761142a 0x7f440e8039015e 0x23e446089cb00d2) (w 0x1565d388d700aa 0xe4057869f0105 0x1541858a8f0df2 0x1ba02acba711ae)) (q (w 0x1a62db88b307f6 0x20e0fd873909bd 0x23043178ce711a9 0x17ec3ce88ed0c6a) (w 0xa6a0fec5b71832 0x217c55080e91716 0xc8c198808303fa 0x1a43ee87fd130e))) (q (q (w 0x1a6c34f87bd14ea 0x2b5c3ce89050486 0x22cc45888271386 0x1a241b485b7108e) (w 0x6e43cd4069863a 0x1ec02480810466 0x1a6c42388911336 0x168c61f41fd8f3a)) (q (w 0x81c57e887285cb 0x122a185c84703e2 0xcae2d88c770356 0x2c0a306c07b05ad) (w 0x2dfc3c6897504fa 0x173c58888728d13 0xae42e7c02f108e 0x8cc01684288dbf))))) (q (q (q (q (w 0xed239cc5d5005b 0x28945f3479b8afa 0x2a064598c80922b 0x317c6cc83fb185d) (w 0x1254364829c9543 0x181c1d3824f0aaa 0x241c38a8a830dde 0x241433e8a3f0f42)) (q (w 0x1f7444f80ed057a 0x22cc24d8a57021e 0x2f522aac6850a4e 0x182439b80990482) (w 0x257433486dd0c0e 0xcbc68d8a711346 0xee422887fd0f7a 0x132c50684d9113e))) (q (q (w 0x155427d84ff1402 0x209c0578d9910be 0x2d5c43988b31122 0x233c31688d50d0a) (w 0x9fc442424191ae 0x18b446a802f0482 0x62472487fc8483 0xbc15e8b03110a)) (q (w 0x1d2c442427f8d0a 0x1f7453a818d0f7a 0x9fe07b88b304fe 0x3dc13f808d123d) (w 0x21cc01788b3113e 0x23626b88d50d0a 0x31f438c853f00c5 0x217c0468c2907d2)))) (q (q (q (w 0x18b412086350216 0x18e46788471166 0x18c1038abb1315 0xa1c51b408d908e) (w 0x81c046831516b2 0x2360318635108e 0x240438186b50c19 0x18b446a85410dbe)) (q (w 0x22141e0864911ae 0x18c423808d0b82 0x18c103893b10be 0x32ec4234063908e) (w 0x42e0178b2e811b 0x42c40182e517cd 0x221436f87030d6a 0x262c71488d70c92))) (q (q (w 0x2aec46a885f011a 0x211c103862d0c6a 0x6e468e408d80c6 0x42c30682348217) (w 0xdcc38186e50d6a 0x217c31688d50572 0x221418e8039005e 0x61c3de410b908e)) (q (w 0x227c3fe808518de 0x22cc16b8a81024e 0xae41b987030d6a 0xe442f862d11aa) (w 0x23e40908885063a 0xbc031810b03e2 0x1ad4306808d10e6 0x235415c83730e06)))))))) (q (q (q (q (q (q (w 0xe418e802f0c5a 0x42e31a885f110a 0x15845cf8cf30f35 0xd545f3838317fe) (w 0x211c0858e910312 0x35a45f3424180c6 0x904031808d06ca 0xd5c62f8a2484ff)) (q (w 0xb960ff82e4850f 0x42c120828704fe 0x42e0468063108e 0x9062e885370b05) (w 0xdcc38186b505ad 0x72c03d885f19de 0x1924017822f0462 0x1ff443988d7065e))) (q (q (w 0x1e4c62f8381110a 0x42c031808d1166 0x225448f427f908e 0x317c13f830b0242) (w 0x18c459879311ae 0x138213fc10b011a 0x162185cb791252 0xe5c241845505ca)) (q (w 0xc2c38484fd09f6 0x42c03188471166 0x239c63142e584fe 0x18d4164885f06e6) (w 0x235c192862d11aa 0x1ef401c88850f26 0x1f7417281870312 0x21cc085827f12b2)))) (q (q (q (w 0xbc4598063011a 0x2c0c17e890680c7 0x2361b4803914ce 0xb5c07b82b913ad) (w 0x19f4377844110be 0x235431a83690072 0xa1c6be410b8c5a 0xe0c1be8cc10312)) (q (w 0x21ca13fc8471166 0x211c45981271892 0x2a5448a42878242 0x8c414387fd0312) (w 0x1bb434f82d700f6 0x9fc1578d1d1cae 0x211c01781b9038e 0x2214057885f01ee))) (q (q (w 0x1b440e042878216 0x96c00f80330dc2 0x30c24b810d0f7a 0x289431f84a5031e) (w 0xbe446a87dd04e6 0x8445a48c4717ce 0x18c293802f1166 0x252c356805f045e)) (q (w 0x217c07b829b1a3a 0x1ec16b86b90d36 0x9fc05782870466 0xce423810b110a) (w 0xe040c6862d134d 0x2bc13f8033043e 0xa1c117810b110a 0x37744674033908e))))) (q (q (q (q (w 0x266c24b8685073e 0x33f446a87dd094a 0x217c07b802f0c5a 0x1ec16b86b91296) (w 0x2bc42382870466 0xca02fc10b110a 0x221402f827f055e 0x138449040338216)) (q (w 0x2eca02fc8b3126a 0x13ec0c187fd0672 0xadc3ee84b500be 0x23544758ad7063a) (w 0xbc1b48d2f0072 0x299c09381fc80c7 0x110c523410b805e 0xa2c31285b108f6))) (q (q (w 0x178c0418a05154a 0x20e4238c3b15da 0x34c26380ad0271 0x211c042841907b6) (w 0x21cc71586bb124a 0x2352056c7fd0fba 0x233c19586850e22 0x227c49f8443086e)) (q (w 0x42c3248083015a 0x1ff43ee87bd01d2 0x6340c784f309ea 0xcc42388b30312) (w 0x233a041c42d0522 0x363424d88d51a0e 0xd245f384fb1842 0x23044598937126a)))) (q (q (q (w 0xabc51283810066 0x37ba056c8470706 0x96e38a84cd0a8e 0x1f74143c6bd113d) (w 0x96c46a8ad112fa 0xcc46088b30936 0x19241c182af0702 0x17443f78db284b7)) (q (w 0x13843578a09119e 0x1e3c12d84fb0996 0x2b446b86490d46 0x22cc0418381063a) (w 0x20e4648033108e 0x164c15c82b50f2d 0x19a43358b0308d2 0x132c02f839d0f56))) (q (q (w 0x22c441384fb1456 0x2214464802f1166 0xe4351878f0e06 0x32d46da87bc815b) (w 0x22cc4728be10486 0x13212dc42d0066 0x110c514889f08d2 0x2b424d825b119e)) (q (w 0x23044598891104e 0x221421688c90066 0x2a0c39286a30ece 0x1360418039120a) (w 0x2b627d844300b5 0x235465a81a50e29 0xe401984ad095e 0x90c03142e58936)))))) (q (q (q (q (q (w 0x30c4205830b8f7a 0x2b446782e5073a 0x13446b893509f6 0x20c44282911166) (w 0x30c4552830a809b 0x18a056c8b3073a 0x211c3de82430656 0x2b41cb82910066)) (q (w 0x221402684f5119e 0xc7459940638106 0x347c692890710e6 0x1f740748b5f056e) (w 0x1c0c0c3818b0ffa 0x2b633e84410d46 0xb965618b290831 0x18c221889f010a))) (q (q (w 0x13427980ad0f7a 0x19f448284410e4a 0x10b40418039110a 0x3dc535404d805e) (w 0xda43de8039005e 0x20e58288d680c7 0x22cc265893500be 0x1f7202fc3690072)) (q (w 0x34bc15b88d5096a 0xda401c802f15ae 0x18c402889e815b 0x15dc1ed88b31b0a) (w 0xa440198d7303e2 0x1e7c3af88c90baa 0x1e3c02f85d30b12 0x211c1b480390d46)))) (q (q (q (w 0x20141434063809a 0x15dc1ed80630fba 0x174c6b9858903e2 0x17c27b849b0baa) (w 0x1a8c3cf878f0ebe 0xcc46083690072 0x211c02688c90522 0x1204502879480bf)) (q (w 0x19247418bc90ada 0x1f743de80e90216 0x6240c6818f0ffa 0xcc4598b7909fa) (w 0x211c02f88850baa 0x24d42d9405f809a 0x35cc110805f09ee 0x211c45985d50ba6))) (q (q (w 0x17e02682910066 0x18e02688b30c39 0x1e3c6e38e431109 0x235c32487fd0d46) (w 0x132c49a84f109c2 0x17c46788c91166 0x1924085422180c6 0x286416e865c850f)) (q (w 0xa1c085868511aa 0x1f743de87fd01d2 0x22cc0c6818f0312 0x17c4678033005e) (w 0x13411084fd00c6 0x59c15b81dc850f 0x62c3ee80e916be 0x90c1fd87bd0ffa))))) (q (q (w 0x2b438186ab0882 0xe444286a30cfa 0x126c11084fd050e 0x22c4448882700c6) (w 0x17c467804d005e 0xf0c05a88d4809b 0x235c52487fd030e 0x1f7415b8b0300d2)) (w 0x2324148802f1462 0x1a8c381867d009a 0xce45df87fc80bf 0x2b627681f880c7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,1042366670682198599163999010823),(17,8597119575042276073612),(21,1237127),(22,8597119600882812838030),(23,16241279009),(25,16242237554),(28,1572993),(29,65289410679054060817121415),(32,524949448326667491403189420177),(33,1085459878837821574),(34,136351656714294),(38,1089999766106816567),(42,616567288062221778667159420954),(43,7600923335263932358715),(44,544755279439118145865691332752),(45,9335137989768072773792),(47,599233706524703813665716445239),(49,5050919200534304859366397175144509),(50,990907379225952402),(51,132505044082827),(52,626470804096855695465919217696),(53,7505115550093248009750285254524978),(54,20771641885506027784754795814830170146),(55,626470204061682447425381572753),(63,174),(65,7707939644316338946906196609302588),(70,2398342472750273396758),(72,8154375209170580439187),(76,2535600817311215543840439949131810),(77,113259563843727),(79,203543699298603833271004418297796624095009789440016390),(80,4624924227185572847120843589951631),(82,8412706203892477853849),(83,65288783350142316842197135),(86,139101711081625),(87,1581239),(88,73148646198845036336513074),(89,1819512526527094794),(92,86448526675474819022266387),(98,66801121396443998319747208),(104,1080966727188471920),(105,14765605011),(112,121508719665298),(124,93702598165047054264844328),(128,12215058583),(129,13577366650333038239821),(133,73144734966608530751275025),(135,1058471271321952460),(137,3408064),(150,22951780374),(158,1121521666105098355),(160,66800826248525624625995912),(166,1085473073849827361),(169,990895282651816076),(175,1135043455203942416),(176,68723839205405),(190,38688024570136484072529934),(194,76171477306278366437277864),(205,91819019944070),(206,1139547611097399374),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,1116998272919207993),(211,95117554827398),(212,99515601338502),(219,194621209362531),(223,1324087979945549830),(224,1324114368224616454),(226,16712081537),(231,1035927981128999046),(244,70370489188366),(247,86446682442475195184496672),(251,19949416044135956002979846),(254,4908660071190287228990664277671953),(256,76472970648196654233239691),(261,12550750363),(262,8634112168222302503083),(263,8633918497494601515146),(264,1053944578930204810),(273,7084198304778652606528),(275,9335142501063945994444),(285,869290946961080462),(288,8892393622248183120039),(290,277328793864097631546246447120),(299,11289668611578937106450),(300,136905438937142),(301,7464525962714765856194716138037313),(302,113812339654689),(305,73450656103665879947215002),(307,1094477526070542490),(308,1094478076094660755),(309,111611974123661),(310,1089973376620331187),(311,1089971177462849682),(312,56221839838157080735432850),(316,9187320821904978485377),(319,1089977225045147762),(327,134706416558269),(329,59822521210098784730594229708680224808),(336,1053947876390813729),(337,9150449853955188408377),(338,544997684231471129),(339,1116998271174115361),(340,842273747042099354),(345,123617129618052973334986786),(353,2454419176951112886146214660423705),(359,614054529363309102598229131288),(360,2434136759790973803798492227059736),(361,12282290311),(363,1288162546549669902),(364,1135043458022514746),(365,9334921798841533825192),(366,139104462954701),(368,129205167079578),(370,827030392555664193453855744014),(371,9187505471138766872729),(375,1504317179809054734),(376,9187509991782166741144),(391,16980312272),(405,72544293987537459143426223),(415,9150287690829002579996),(416,2515266397298923014271456770277404),(433,5111711971772808855189187672096916),(440,1053955575052951699),(442,528181378281784302400333540721769660563488),(451,614088988508747883508341940279),(454,963203791195364248659031146513),(455,14942313105852063088706),(464,4722659249834464329753),(465,108211921663782136115421257),(468,6936818045462168944774),(470,12027736546106405347334),(474,8892371099300566261929),(477,13577380161132188737607),(480,9298240006267967332527),(483,9298244509318241542319),(487,9150652530233615909016),(490,9335174026811630362829),(492,128102769434758),(496,1486230763086635018),(498,1121525515134116047),(499,133056679395533),(502,15503532199),(503,129206710657163),(506,1630361895557537869),(508,13429788193594314154028),(509,8928949297534743748657),(510,2515288693821595278891962281033762),(515,111611974221965),(518,120960037683341),(519,16242286797),(520,1819518574713471015),(523,9335174025162094452920),(525,29231460130434678541798080343250570125018075963398),(528,8892371099300633370793),(535,123314603015258981840576578),(536,1117024659453255708),(538,12322933991431280402446),(541,1026937277300465809),(543,132505044328590),(544,3547423),(550,1085492868750647441),(553,132506654941329),(559,1522279351851835410),(567,921139219441970303187357696050),(572,8929278087248261300362),(575,1117024661466521658),(579,139104395919567),(581,1035927981598785704),(582,1116992773347090489),(583,13208413754460270420009),(591,1135039057962737692),(596,1026941675212374169),(597,1117024658647949328),(605,9335151513209727836338),(607,1058448728716075162),(614,76171255940843675956478008),(623,9335142475223409205418),(624,125359158263965),(626,1139543212379898077),(636,990905730965176473),(643,194620672491619),(644,9150512907648506642489),(645,16242262243),(646,9335142501614775640217),(647,15705358563),(648,277331515939638287204440408098),(649,13208413754460270542863),(652,576517383058481177),(661,9298276004824792498305),(665,126456052400296),(668,1049453076279804103),(669,128108608217230),(670,12282306727),(683,7627077366491404415415201427030088),(684,9335169527061702738093),(685,13282196226605859799080),(686,139102717714577),(693,1080992019110232232),(694,1117020816129196200),(695,1117024664621293736),(701,4722875446257688649742),(716,277331515939561726010775109666),(717,281390221311954057501094462002252156981047309046882336),(718,576519582752784426),(722,2951834874649145188369),(727,73148867591322213893497014),(728,1080994218401956012),(729,1135037413930541228),(730,1135039063399170220),(733,9298249016216605442255),(741,1058452027854921882),(743,792354773825276305123429589048),(750,73148683083305095525187662),(753,76473745659151227903459503),(755,576524531696025650),(757,614072667604566413065298436216),(760,1504313882884825102),(762,76473745654670720771915854),(767,1139547610224918688),(768,8892033275996763209756),(773,9187505490381629554833),(775,10884029392041627942946),(776,1139543212178473120),(781,9335174029561348718773),(783,4722659249834464378905),(784,1139547610761887961),(785,86446682307337513307734038),(786,1117027414004367540),(787,1135041812513849524),(788,8966135548799899549850),(798,111830102944381927290249266),(799,188024609194009),(804,138554706501746),(808,69520835506150896605200518),(809,626470808561476738438791651503),(811,139104932995265),(814,599235523049731025403778433046),(817,8633940996796946661425),(823,8412584596254762442899),(830,3539072),(833,563009333223759931),(835,76472675203001665288863776),(836,556723222466168892127839933873859724591136),(837,14351864145614343323654),(838,1035941727305842822),(839,14499438098204019736582),(840,14315123789751604543522),(841,2312442301262406305528384630046738),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,3449143),(846,2066283061724913541134),(847,3514655),(848,3547451),(849,3383424),(850,14499591230488700059682),(851,563012083009732650),(852,3481873),(854,3449113),(856,3547417),(857,1359887),(858,3383583),(863,2351232),(864,14794739135668052885538),(865,3187043),(866,3186983),(867,30225285546889652440727562),(869,1085492868750606505),(870,3285347),(874,3285353),(875,32040223802813787805122570),(876,139102180843673),(877,460562359671255113111567810615),(879,6490970307176663491574986772586551),(881,282270278373146871828672757766),(882,3383607),(883,34758831188952051322503190),(884,309521584070553915114117136413),(885,9335137999114122969294),(887,3547447),(889,139104395845792),(890,3383611),(891,3416379),(893,14020088512500852293692),(894,960671696029278924051612762146),(895,58337533795941580274901050),(896,1035926881885814886),(899,86445317365402086047965238),(900,1085492869287542944),(901,4169319980766807113745),(902,3547457),(903,3318087),(905,30226576963107594317611036),(906,576527279736946744),(907,15052993570294320398402),(909,12212194965348715659298),(910,106115422896285),(911,9150422813657874776121),(912,157234525061145),(913,626466576398653727831167860750),(914,3514703),(915,235850747658262),(916,1080944184179867760),(917,130305953980587),(918,9335151511563212128465),(919,11745214507),(920,8633945523490479480992),(921,69520097519281709097910314),(922,13208413754460270772294),(923,2535600816102142132265419658395682),(924,8892267506062165663886),(925,1139543212648317130),(927,7084252366119948566561),(928,1116972981198831736),(929,157234122432537),(930,576504185160417297),(931,132505916383377),(934,3449191),(935,12550774955),(936,9335151511563212128460),(938,2271889873848535090615370251567138),(939,270248416054059033),(940,106114483200153),(942,3416427),(943,3481963),(944,16980123805),(946,14942407690241203339330),(948,170428060852274),(949,1139544312495554773),(950,623996742093032377856596467912),(951,1026942225639661710),(952,15089733922307694616582),(953,3416435),(954,3449203),(957,11806479223652350337056),(959,8412584595155720601753),(961,1080949682677350433),(962,8671005642625088069800),(963,37783396497502685851615297),(965,1026919683100868776),(966,123617277192009961460531234),(968,133053457490059),(969,1139543212648333500),(970,1053970418393014441),(972,103366643785875),(974,3440768),(975,3473536),(976,70374650331158),(977,96718788228419618752167965),(980,129205234262170),(981,114859759342597481028821024),(985,927847086018904097),(986,121508920950817),(995,810742502202212376),(996,96718788228419618550841369),(1010,284383374490720373382679385148133515967118628992000034),(1011,30225912763214154443350056),(1015,8892380088356604076192),(1025,102816485294234),(1026,1035942277397692616),(1028,819735405792378934),(1030,837749804301860922),(1032,864771402066083904),(1034,1085492869287542988),(1036,7822338331537795268742),(1038,576493741612023834),(1040,139104395854029),(1042,2454431560583041301546289728946210),(1044,1540287703315791951),(1046,4722659249284238802973),(1048,1135006073687965820),(1050,9150666030035837517881),(1051,819754099772031030),(1052,128108608217258),(1053,96218408689799),(1054,576504184959090705),(1055,1058449279075868826),(1056,55011880446865041688707097),(1057,932356186829086859),(1058,131953946189936),(1060,1053944579131539622),(1061,117270416639030957860732957),(1095,4612208498113751031867),(1107,96718677800160054364004384),(1117,15200693613227128840217),(1133,11806492703664504242205),(1134,196819561537603),(1135,196819561537571),(1136,125359158403281),(1137,129206509445262),(1140,8670996641473952604320),(1141,576496490458251296),(1142,3449209),(1143,13872496542763753201752),(1144,1666447868389384242),(1145,594245071879327059109264850984),(1146,3481959),(1147,4722884455657577693222),(1149,544999334170386520),(1150,601709891897271851209110700167),(1151,1103514964915355808),(1153,1135009371148263485),(1154,3506304),(1155,576491542320398358),(1156,8855301932278463569979),(1157,114363101405199),(1158,1094477525801844870),(1159,113812742217870),(1160,9298240006267967611082),(1161,129758144094347),(1163,2629947),(1164,121508920787008),(1165,129206710821018),(1166,914316493377355804),(1167,125359090827418),(1169,7121285487298574753916),(1170,3481935),(1171,576517382521610257),(1173,4611951758295341178894),(1174,76171477310752275358351477),(1175,125359158337743),(1176,1139536064547512480),(1177,1139536063943147673),(1178,139103523545288),(1179,139101174341792),(1180,139102114128026),(1182,139103523045530),(1183,125358554357967),(1184,52896776753356905491152918),(1185,2629943),(1186,34759864256161974921388054),(1187,1292563883072208918),(1188,16980418780),(1189,3449175),(1190,923324245609709713),(1191,770184260119650354),(1192,1414199006430904349),(1193,4722911482201734832153),(1194,252231819058216974),(1195,1292563332980850710),(1196,132506453254297),(1197,11342561415),(1198,3416445),(1199,284756435243629658348332335110),(1200,96718677800186443045756969),(1201,14315123807345938333762),(1202,1139516821147631770),(1203,16980418748),(1204,626472622208523650349258973356),(1205,129205167055014),(1206,125358822719648),(1207,2951834874649145163793),(1208,563013732679901276),(1209,106115422871725),(1210,563013732679901244),(1211,1135039057694302232),(1212,12953518233),(1213,120960171901073),(1214,1121521666105155791),(1215,106114214789273),(1216,133054464213138),(1217,562985690770702365),(1218,8486340029205837258813),(1219,8929061886975671803965),(1220,1139547061408899277),(1222,13208413754460270542886),(1223,133055672647882),(1224,102816082436235),(1225,13893066891),(1226,1117025214578606248),(1227,100617059377294),(1228,1035930179346415643),(1229,70370891841550),(1230,1000293334364073784938147889181),(1231,106115020071065),(1232,16175014089),(1233,3481969),(1234,1040445877024571527),(1236,9298244509315087302825),(1237,1116998273120780461),(1238,1053957775351300234),(1239,623996740321928747606865051800),(1240,1135037413930401964),(1241,102816753819802),(1242,129207784521915),(1243,2028404384168011861222355525255174),(1244,455612715245090992391564951686),(1245,9150639008432972570679),(1246,1630414672786972770),(1247,13651153631026661179442),(1248,492749638781132747009060418482659999973416),(1249,76473487395750086794166333),(1250,9298028310144627318940),(1251,8412710707492306550926),(1252,1085492868750647503),(1253,16242229475),(1254,1026934525031293073),(1255,129206509420686),(1256,129207784038539),(1257,931005871429744064899861381174),(1258,1139543212648317098),(1260,614091105863399064087991525544),(1261,129205167054990),(1262,11806461178465904492561),(1263,1441187618913386528),(1264,1139544862318485724),(1265,2040035),(1266,8523422699330978586766),(1267,1396179110363332663),(1268,120960373448851),(1269,103915594293390),(1270,788221204657979531),(1271,11585073225236054728730),(1272,134706416476306),(1273,4722884429266077171738),(1274,139102986403949),(1275,562985691509047338),(1276,1089987120515678387),(1277,75263786704774878870053000),(1278,132506722271444),(1279,128108541165738),(1280,125358822776992),(1281,132505916866767),(1282,1139544860908855483),(1283,1288072925882269707),(1284,14020088508102268911676),(1285,1026919682631098536),(1286,15302631624),(1287,7084252354570109820987),(1288,564567458592767445992035500180),(1289,15772303565),(1290,9335174030658108596338),(1291,16175169743),(1292,136904500256972),(1293,1080990368231456839),(1294,132506453278873),(1295,9150269686871960772624),(1296,8634112159971199967296),(1297,34155069304961331951280145),(1298,12953493664),(1299,2028404386284037923462673126735878),(1300,132506453704913),(1301,14497194144),(1302,74962256181113874556321936),(1303,14765596832),(1304,13490135185),(1305,120960843423946),(1306,129206576603334),(1307,16980541628),(1308,14094540954),(1309,157232310468633),(1310,120960037953681),(1311,576527280542253112),(1312,563016481593032760),(1313,7121271907221734899726),(1314,15436734669),(1315,1053963273178300620),(1316,11806479192865420607517),(1317,309521584070535900715876286496),(1318,16617053865335653569010875946061873158),(1319,7505387856700126030729720984199195),(1320,13356005721448725102666),(1321,869298094524833945),(1322,563012083009781840),(1323,125358889861273),(1324,124528251687765581851271193),(1325,1288061931168702486),(1326,85772108693537),(1327,309519768837001462063827255318),(1328,129207784300683),(1329,126456051843095),(1330,576504187979350030),(1331,70370891874326),(1332,576524531696156754),(1333,576504185160384529),(1334,396361849333006350),(1335,396355253806825498),(1336,3408000),(1337,86447494099214436525146126),(1338,139103522988177),(1339,78623671582742),(1340,576517383058481174),(1341,563016481593196636),(1342,100617059377291),(1343,869297544769020057),(1345,3514711),(1346,76473708765659781815255213),(1347,1504317179809054790),(1348,2028448958170856148560897942634506),(1349,1135044005765062684),(1350,576493741612089370),(1351,576493191252230170),(1352,15906521293),(1353,576527276448301081),(1354,106114483224733),(1355,1540347077950373967),(1356,157233854021658),(1357,7121294492848293650486),(1358,129206576603271),(1359,129204361502859),(1360,5111766439320226097572382767538208),(1361,106115490054297),(1362,15906570445),(1363,71031291808897980798419078),(1364,188022394601527),(1365,9731956871),(1366,8929278094948735500492),(1367,38687876996188294187581465),(1368,1288061932712230941),(1369,8412557571358597644445),(1370,136905372598473),(1371,139104530301141),(1372,1049465169229701254),(1373,127005338452137),(1374,103366643761299),(1375,9335151512113035116733),(1376,86747548518508491603918870),(1377,1288072926284955665),(1378,117111881179281),(1379,544755278406032920444406988938),(1380,869297544366366874),(1381,128106058186921),(1382,188024206442515),(1383,12953518113),(1384,136902150979737),(1385,13959930001),(1386,13758603409),(1387,576496490189815840),(1388,869296444452053046),(1389,12507189738243388162054),(1390,1414234198319259698),(1391,2535581007851665260734022372622370),(1392,4722911482202137485337),(1395,136905372762272),(1396,1040445325121503367),(1397,396355252263264270),(1399,157231907807249),(1400,124526480584161725298573400),(1402,111833755575368701075939378),(1403,14764630043),(1404,120960373629133),(1405,515045622976736181873918869526),(1407,562985691509030944),(1408,8633913992245572591751),(1409,576496490458316832),(1411,886434588447054839993682411584),(1412,427413596380040555565220539376875965071400),(1413,8966171587494737879185),(1414,106115422748829),(1415,139102516641946),(1416,11806479192865622130720),(1417,9298240006267967496396),(1418,96218677207186),(1419,235851150409750),(1420,1139543212648267957),(1421,7627097208897392872371151748735037),(1422,120956816351315),(1423,9335133469124001595504),(1424,136355885244596),(1425,1288072926284922897),(1426,626472924366164552817562976456),(1427,14765604891),(1429,9335174027361922941128),(1430,1012721392766761445256486690830),(1432,9335169527061367455956),(1434,11806479192865622065184),(1435,7600846781772016517254),(1436,9335169527061367455961),(1437,113652604392412726822567977),(1438,16175169737),(1439,911196412064140109638250856502),(1440,8194979881215310306588647251050566),(1441,132506923581645),(1442,1630361895557636173),(1443,13318999609771288756258),(1444,9187505475537685831852),(1445,96218677100583),(1446,1139516821147566234),(1447,1089975025887764626),(1448,8929066404872709161106),(1449,1139543212648243401),(1450,702645112874147868),(1451,16242270413),(1452,8929070911221921120426),(1453,1139536064144801946),(1454,139104597278893),(1455,1288059731944095769),(1456,139104396075196),(1457,13556752411),(1458,102264782405655),(1459,936862531678470280),(1460,1035947225267167434),(1461,125359157878929),(1462,16242041037),(1463,13892706439),(1464,134705946730703),(1465,133055672606925),(1466,1026940026146586778),(1467,623992811276126011666770133146),(1468,16175046873),(1469,1040445877025063113),(1470,98416425255046),(1471,123616834470152191827386402),(1472,13208413748962376736809),(1473,12618608887593540714578),(1474,157233854021646),(1475,114852675792886373519155245),(1476,282280554205729115229634494482),(1478,4722884429816101527578),(1479,8412647638952427331729),(1480,133604220297363),(1481,1427393350175690777636576004053539818221813778),(1482,9187564041576107335884),(1483,4722875425365692776465),(1484,9335137998015148269772),(1485,623996742093032377856596500680),(1486,113812742193227),(1488,1094477525197996179),(1489,1040445326933483655),(1490,13355924648406880313355),(1492,8929066404873044705419),(1493,626472622208523650349258932396),(1494,235848935407630),(1495,13959954589),(1496,788210208669253766),(1498,1026934528051200142),(1499,129207784562858),(1500,11437499272096421175334),(1501,47521239631962252008205623558358056966),(1502,8486430120988654436374),(1504,1026942225102790813),(1505,8412710711890353062045),(1506,64474048483590812123112580156039102481),(1507,11437526291493953937430),(1509,139102315061402),(1510,6973707030560253272199),(1511,1121528814205796553),(1512,129207784546474),(1513,76471457997153916479946886),(1515,15772115115),(1516,927843788289327131),(1517,1080966175620202523),(1518,1085496717980590253),(1519,16175112399),(1521,1504258905692782606),(1522,100954161410918088182415374),(1524,1026919682832433320),(1525,837768498281513018),(1526,927847086555775009),(1527,842269349062525062),(1528,103366643802282),(1529,139102986379445),(1530,32040223802816536584192010),(1531,864790096045736000),(1532,1135039612953886892),(1533,1035941176878358592),(1534,8929070911222122463402),(1535,101716571013289),(1536,105563586428961),(1537,1139547061341700269),(1538,1139539913509036205),(1539,842269349196808334),(1540,139104396075240),(1541,1035929631335964806),(1542,117571836306593731116679178),(1543,16616688715104353277841031299877453839),(1544,9150427318911669158008),(1545,6368939089060312379133258705018920),(1546,8634112154473641828406),(1547,1121502422638174368),(1548,9335151511563211866284),(1549,1058470170803527855),(1550,1053969871657287846),(1551,1117005965943611470),(1552,136902151053472),(1553,4611951758295341178902),(1554,14765260889),(1555,76171219011303095642980518),(1557,96218610016391),(1558,788223404419457159),(1560,125358554357905),(1561,1053944579131539495),(1562,1053944579802652841),(1563,13577348635934797389872),(1564,136905037275306),(1566,16175128777),(1568,11745443855),(1569,1085492869287575764),(1570,76473745672688417816412376),(1573,120960373448861),(1574,1058470171273437386),(1575,129206576603278),(1576,113813010899089),(1577,1116994972370542650),(1578,1116992773347287094),(1579,125356876234909),(1580,12349341825),(1581,73148646153820041421373643),(1582,139101174431917),(1583,9298248986524824862834),(1584,203417369329699),(1586,128104850071694),(1587,1135044011470176425),(1588,136902151209113),(1589,626472622208528154501192302766),(1590,102816082608267),(1591,125355064271002),(1592,9335156008563756302517),(1593,129204361732238),(1594,3800398617788012560401),(1595,1080994218401956011),(1596,102265051635847),(1597,129206509232273),(1599,13208386729564038815782),(1600,1058471270650429582),(1601,9150454358654328348824),(1602,16712081609),(1603,1135039059909247105),(1604,1067481767030939814),(1605,130305752514731),(1606,100617059385513),(1607,139104395960509),(1608,10552618576337484054640),(1609,2312442299146564760276648040136722),(1610,1612345848116142118),(1611,11745214503),(1612,1080949679992610849),(1613,1974501),(1614,1135033563760001095),(1615,74962293209725405503021223),(1616,990907380635639962),(1617,4243021385370123370522),(1618,4612203964823819755545),(1619,2028399433919380983149711151349784),(1620,9298276032309361516649),(1621,1080981022718935184),(1622,157240968470583),(1623,1765440743427858438),(1624,1139544856949137563),(1625,9298240006267967209642),(1626,9150675058121249792105),(1627,8412526041763293757582),(1628,1116991675178483832),(1629,129205234262191),(1630,129204361732262),(1631,28723617905),(1632,8412584596256037658792),(1633,11409776786),(1634,32946918352194336587268124),(1635,139104060186811),(1636,30225396254380090508771338),(1637,792357796324581029851909455904),(1638,16980476092),(1639,1121521662279524497),(1640,1612345298024587271),(1641,1062978719843836079),(1642,124806650757288),(1643,75263454510241022623727670),(1645,9298249016208954138736),(1646,106115422945461),(1647,74960485185570012660121622),(1648,9150404784419448447030),(1649,136902151209129),(1650,1035947225200017569),(1652,1000285777286429109445917474850),(1653,2028436574841048498591740620718112),(1654,247604330274300416515931127814),(1656,563016481593065532),(1657,16175136975),(1658,1115127105272572548936901141727482351823437830),(1659,1058472370229600456),(1660,1058472918575866025),(1661,511805451490984386646572033744089213370402),(1662,12953395353),(1663,75264561540098963818348705),(1664,11437499272096421175318),(1665,16175112400),(1666,1139513522210095258),(1667,544997684231733304),(1668,9150404794861318774800),(1669,96218677321863),(1670,12215058455),(1671,1139544861982597307),(1672,1085466477988249768),(1673,810742502202146832),(1674,11744403495),(1675,1135037413930401981),(1676,102266795671575),(1677,28455182449),(1678,170428060852262),(1679,1288061932712206361),(1680,157783609983014),(1681,1089956879381520411),(1682,11806492703664571342873),(1683,911197017781428493072353525839),(1684,113811198910599),(1685,1026942225639252121),(1686,1035911484024561697),(1687,544971292731113504),(1688,1117027412326547608),(1689,1504258905759932430),(1690,139104396075216),(1691,120960776151197),(1692,292764215704494094),(1693,9298244509317503516844),(1694,132506453778641),(1695,1026935074988433553),(1696,129758144512187),(1697,1914089222441812010),(1698,113811198918795),(1699,129207381909651),(1700,113811198886023),(1701,113811735830663),(1702,14351864159359312551942),(1703,16175169681),(1704,75264524637607466710458568),(1705,1026939473034977425),(1706,125354862911633),(1707,1139543762806513837),(1708,1026934528185737369),(1709,130872677099352133174820886),(1710,93698208146201735961165839),(1711,2213875024314650247182),(1712,9187577554575086420152),(1713,14351864157160289263626),(1715,12953493683),(1716,1139543212648358057),(1717,125907034710040),(1718,1026941675011047577),(1719,11585037196439035527179),(1720,1094503367077175502),(1721,1049465169229766826),(1722,9335169527060830093465),(1723,1026941675816779983),(1724,1414163272303001629),(1725,139102986346675),(1727,8412706208291061235857),(1728,1121528813669023904),(1729,7464540825551798430111341952499760),(1730,125359090770065),(1731,5132046387855317505098096957554844),(1732,1026941675212644505),(1733,1139531664621772981),(1734,9335137971074227364009),(1735,13872496542763753201720),(1736,9298239976027773534337),(1737,891425031574052344718489354278),(1738,1121521664963879057),(1739,2028404386283927211470834052063238),(1740,9298248990374793322610),(1741,1121521665501135008),(1742,9187505490932324892829),(1743,1121521665500774557),(1744,213862125977699),(1745,4125806661722910743014263376384913609589063714),(1746,120960172171409),(1747,1504317188130594886),(1748,1932076679426187289),(1749,70730573000523566361731244),(1750,1085497268072161425),(1751,4722884455657577725994),(1752,9150670554525582319784),(1755,1139536064883073169),(1756,927825094242934862),(1757,9150404801458388541468),(1758,1288072927828508689),(1759,12618608893642466050130),(1760,76169411027718040785748122),(1761,15772115086),(1762,319503),(1763,114852565058373786924490781),(1764,96718788228417418722279441),(1765,195614475623089175148057739279),(1766,68915671633577930871070874),(1767,13356357008817132494946),(1768,96218677125259),(1769,1121521665433641105),(1770,12953518225),(1771,13356005721448724906026),(1772,1103507265045233832),(1773,6641602578040792293393),(1774,1085494517078286505),(1775,1612345298024783910),(1776,1094480824873951386),(1777,6862837375893064073265),(1778,9298240005716868702286),(1779,1053928084376207393),(1780,74960116241692341310070841),(1781,810742502202245148),(1782,1080962878159519856),(1783,1135039612953886909),(1784,7600878292673944092698),(1785,1288061931168702478),(1786,7626800101776549144912080545464376),(1787,15201202598604196814873),(1788,837755302261776400),(1789,8117288054694178029595),(1790,1103448436743397464),(1791,15503540393),(1792,96723216019005593306497079),(1793,1053957225595887754),(1794,106115221528733),(1795,9150666023438097121409),(1796,864791193677381665),(1797,1103514962096447634),(1798,15637749902),(1799,8670987639219748421766),(1800,139104395853997),(1801,56826413180662680903745558),(1802,626472622208523650899014746256),(1803,136351656640535),(1804,1612345298024603689),(1805,1117007070220255384),(1806,8966171587494268223688),(1807,8634112156672665083962),(1809,1134992876326101017),(1810,8892384600202501546150),(1811,9150454359204419666040),(1813,1288061930967343126),(1814,1026935077941280921),(1815,125355064238225),(1817,7464550730885944641878586179854384),(1818,12322934004626023915534),(1819,702604427185627164),(1820,16980246688),(1821,2072805),(1822,1134986279256711183),(1823,842273747645841542),(1826,124526480584163924321853532),(1827,105563586494497),(1830,118760746262673),(1831,11437526317883373985814),(1832,76473708765689471985025241),(1833,138555110064257),(1834,1080969473349779489),(1835,2066283055127843782678),(1836,139104396075209),(1837,86446867004511309758128160),(1838,1292565532004139034),(1839,1117024662808698958),(1840,1117024664687747178),(1841,1117024664419311718),(1842,74962293209725405503021198),(1843,11409866894),(1844,1135012669683630113),(1845,61149356094497314178053301911675215926),(1846,13893034119),(1847,932345737978658880),(1848,4464621029226359300121),(1849,16174940320),(1850,1116976278525190177),(1851,1392782),(1852,1392655),(1853,1392806),(1854,113813011087499),(1855,125906967560225),(1856,13892722831),(1857,136905371951218),(1858,864770297587572761),(1859,113811735674913),(1860,1026939473034944657),(1861,62266394676307793390338062),(1862,69519949702081959495467022),(1863,55011732854893104223944718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b44c385af1999 0x23543ee806311ae 0x2b5c697831d056e 0x17c3de824311d6) (w 0x2324148802f0b6e 0x310a02fc04d0722 0x321431b406389ae 0x233c056c2910066)) (q (w 0x61202fc04d00be 0x175464286cb13b2 0x2d61c983911452 0x1ef43fe80e90215) (w 0x126c27f8e4d07f6 0xcc46082bd1a0e 0x77602f8885009a 0x2bea0fcc18d1c59))) (q (q (w 0x48c040889f03ee 0xcf44cd8a6b0092 0xbe450480e916be 0x366426587bd0ffa) (w 0x13fc27b8e4d0312 0x1a8c3c7802f1122 0x233c2c5867d0882 0x211c0198291016a)) (q (w 0x7e43ee88d71192 0x1341c8805f110a 0x77471941f79166 0x233c351876711aa) (w 0x211c0198291016a 0x17c44281f90fba 0x2d6459804d0722 0xe4405a8a1903ed)))) (q (q (q (w 0x34ca05ac8b3009a 0x227c3de81dd810a 0x2d4216843d08a2 0x1c9402680331182) (w 0xe4411340b5920a 0x13421e80b50726 0x1ef408587fc83ef 0x13f40c781891a1a)) (q (w 0x22140fb81f90522 0x22cc026839100be 0x18da02fc0b509ae 0xcc26b84f70962) (w 0x197205ac6490522 0x10f4019802f01d2 0x235450a87dd08a2 0x2d422788cf0d0a))) (q (q (w 0x17c3248039009a 0xe942d287dc809b 0x192434288d5142a 0xcc460802f0072) (w 0x227c22788cf085a 0x17e22887bd087a 0x233c019857b1181 0x10f444f844f010a)) (q (w 0x17e02f84510f7a 0x235c1e08aa110e5 0xcc4e5802f108e 0xd2432940b5919e) (w 0xbc5cb87bc8217 0x88612384be83ef 0x7dc518861f0fb9 0x42c01c88851386))))) (q (q (q (q (w 0xcc4e5802f108e 0x42e02680b5119e 0x1f743fe81270741 0x270c0fb8a31030e) (w 0x2d44678039110a 0x7de0858873009a 0x89e074802f14cd 0x1a1446a8a19061d)) (q (w 0x1f743fe8127044e 0x21cc0fb818d0312 0x22cc46780b50216 0x42e02f8391009a) (w 0x18e1c98b5300c5 0x1a8c19288bb0fb9 0x366462f888512b2 0x192446b88b310e6))) (q (q (w 0xe44365848a83ef 0x18c0fb82070726 0xa4401988b30216 0x2c0a031c847009a) (w 0x1e0415c86df0b36 0x221435187030ece 0x233c460802f0072 0x2354019804d015a)) (q (w 0xe4402f80631b36 0xaf4683410b9166 0x7e427f87dd0936 0x233c6cd88d50216) (w 0xe4402f8063015a 0x17e01988c11166 0xbe407481fd16bd 0x7dc3ee87fd0f7a)))) (q (q (q (w 0xbc0c68189031e 0x18da031c67d0882 0x2b631c80330522 0x1ec04281210bb9) (w 0x62c3de82d71532 0x42e148802f1166 0x12d408588b312d9 0x17c02682b70fba)) (q (w 0x110444280ad11aa 0x270a085c0390cfa 0x173c18e88d70f26 0x1a8c381810b1606) (w 0xbc4598039110a 0x1d0c3fe410b809a 0x211c2f1876110e6 0x2d220fbca150fba))) (q (q (w 0x22cc13f848b03fe 0x2d20fec8470066 0x7dc0fe8c2100c6 0x134148867d0882) (w 0x18e08580ad11aa 0x338c0f8831d0ead 0x7f411788730ffa 0x1f7442385e30ec2)) (q (w 0x1a6c14e81b9142a 0x7dc3ee86b901da 0xa440318649142a 0x42c05688d5009a) (w 0x15ac20f8c6483ef 0x186427b865908ae 0x2f442c3839d1432 0x34dc69141fd926a)))))) (q (q (q (q (q (w 0x89c1ea8a18844f 0x7c4103887300aa 0xabc49a8dd503fa 0x18c0fb86491d06) (w 0x17c05688d50216 0xbc42388b3009a 0x1f72026c0331396 0x22cc24d8a5714b2)) (q (w 0x13442f80af110a 0x18bc46a848700ab 0x110c3518a170b52 0x13442f80af0072) (w 0x8c42bf8c7680bf 0x90c3de809318a2 0x13a431788d5186e 0x1a8c3b38847110a))) (q (q (w 0xcc460805f119e 0x13442f80af0072 0x39c43ee40638b12 0x22cc50c8a5711aa) (w 0x2bc44280331182 0x2b624d804d10be 0x13dc056840516d1 0xcc02f88cf00c6)) (q (w 0x13dc05683971662 0x217c317805f119e 0x360a031c4d7009a 0x11143de82430c5e) (w 0x1a8c3b38063085a 0xe4019805f119e 0x13442f80af110a 0x18e0348b0280bf)))) (q (q (q (w 0x1a616484a50d0d 0x227c0578039124d 0x10b401988c100be 0x11543de804d10be) (w 0x1d342898d328217 0x233c482879d0e4a 0x18bc1d288d50216 0x217c0578039085a)) (q (w 0x230402f889f009a 0xbc031410b8066 0x217c05788850072 0x29d43ee4063809a) (w 0x22cc2a482c91a4e 0x2bc44280331182 0x17c44f804d10be 0x13412c405f8b6e))) (q (q (w 0x18c02f88d503ef 0x2bc01c86a30ece 0xc3a02fc04d10be 0x208450c40638216) (w 0x233c031810b1166 0x208402a41fd80be 0xe4351810b11aa 0x18c026885f015e)) (q (w 0x17e0fe805f119e 0xb243de8d850fb9 0x235471984cd0486 0x126c02f88851166) (w 0xcc46786a30ece 0x13442f80af0072 0x18e02f80b503ee 0x18c02a840f0ba5))))) (q (q (q (q (w 0x1a8c0fb88d509fa 0x13442f80af0072 0x2b2031cb7900ab 0x15403188cf09aa) (w 0x2bfc1e0887280ab 0x1ef412d82431192 0x2b4351844b0ece 0x272c0178847119e)) (q (w 0x2bc44280390066 0x17c46b804d10be 0x14643ee406380aa 0x110c224889f14ae) (w 0x22cc24d805500c6 0x2bc01c80331182 0x230202ac04d10be 0x2414392803303ba))) (q (q (w 0x13442f80af0072 0x1ef4221889f085a 0x17c041406388aa 0x2bc01c86a30f1e) (w 0x13dc265804d10be 0x2352041c05500c6 0x25643ee8df70c5e 0x18c04183390ffa)) (q (w 0x221401c88b30d46 0x235c026885f015e 0x18bc719406380be 0x211c57f88730782) (w 0x235c44289cb005e 0x233c351876700be 0x2bc01c803300c6 0x1ff2041c04d10be)))) (q (q (q (w 0x13fc26581871b8e 0x32d452a842d09ee 0x211c1e088c903ee 0x15402f88d71396) (w 0xe401986a30f1e 0x233c04182430f7a 0x217c057888500c6 0x136427d4033809a)) (q (w 0x37cc3fe83fb015b 0x2c240f8823100f6 0x8fc01988731622 0x211c45880830472) (w 0x1a7c02a8885005e 0x1c0c02f88d7197e 0x233c33e86a10d46 0x217c057803900c6))) (q (q (w 0x5cc591402f809a 0x1361ed8a4e8067 0x2f2c2718459098e 0x2eec0b140558242) (w 0x18e24d8ae080bf 0x1a2c265884b0df5 0x48c00c8459098a 0x59c31f8121024a)) (q (w 0x110454182cb02c6 0x1e84520816d0f1e 0x1fa4351867d120a 0x18c403885110aa) (w 0x25d2031c0af0936 0x6243e140838bfa 0x37bc6418bf8816b 0x13b427d410b815e))))))) (q (q (q (q (q (q (w 0x90c0bb8afe83bb 0xe40d28b0283ef 0x345418241fd8f9e 0x2bdc2f342279772) (w 0xed212cc25113e6 0x2a1417a8bab0842 0x7ac4fe425b8a16 0x12ec145861305ea)) (q (w 0x259c4b98b49015e 0xd245f8831306fa 0x16c41c883ce84ff 0x9fc60c8613198e) (w 0x259c4b98b491976 0x306213fc34906fa 0x3a32143c3490bde 0xa1c6ee8aeb074a))) (q (q (w 0x259c5a4869d18aa 0xe040b582471d1e 0x2bc1a4837d055e 0x24346a480291d16) (w 0x9fc4b28263048e 0x5ac157807b0456 0x2fc41028cbb0702 0xd241be896712e6)) (q (w 0x185425d4029815e 0x37340f1831305b6 0x8ca131c34912ce 0x25cc5f882630052) (w 0x214a014c34906fa 0x2282131c7ad010a 0xa213fc7bf010a 0xdf432d89731246)))) (q (q (q (w 0x259c27240298692 0x96c1458a050692 0x81c4b4865b1246 0xdf405785e317fa) (w 0x178c31b83490052 0x137a12dc029015e 0x2bc014825b03f6 0x28a46cf402980fe)) (q (w 0x16c308425b89ce 0x14aa02dc4d70de6 0x228a143c1b5035e 0x1a0442e42cb983e) (w 0xb5e01c80af10c6 0x2bc42e868510c1 0x18c4017430b8072 0x1f8433f87de862b))) (q (q (w 0xed62928dd88743 0xee6431867f10c1 0x5b43c186810fc1 0x2bc1dc43c3893e) (w 0x135c26243b98072 0xf563008800879f 0xfee462867f1185 0x232a205c443084d)) (q (w 0x58a213c8cd0cfe 0xa401c444b9582 0xdf40c682f48903 0x12b601c80af0702) (w 0x24f2257ce1d005d 0xd5c30d44bb8242 0x13a60938e5c89cb 0x63c2ff8db70c15))))) (q (q (q (q (w 0xd6c1ab8e0689e3 0x6cc6c844f58072 0x21da289c1b5035e 0x19ca28cc8710d02) (w 0x1494291851309ae 0xc9c12683068a6f 0x2bc17a8c58864f 0x337401c453f8072)) (q (w 0x15ee34287da8aab 0x22d22cdc5cd1ce5 0x1f7a2d2c8b90cfe 0x6cc143457b8af6) (w 0x16c6315802e850f 0x13022e0c1271581 0x19e433b857f1642 0xdf42568c3517fe))) (q (q (w 0x362c240803900fe 0x120626b803906fa 0x19d460c85ad0655 0x1fc057862d0c9e) (w 0xcae01c84810cae 0xf3c128877311e1 0x17ec09c802f0d6e 0x2c006862b1a3e)) (q (w 0x20dc6f58beb1832 0xcac62e82db0f8e 0x2bc4b384e50ec2 0x1204634865719c6) (w 0x2d24240400b8072 0xdf44b3807f0072 0x100c03a42db8072 0x161433c81450146)))) (q (q (q (w 0x169c11882291226 0x2c16d893703fe 0x192005c03900fe 0x353c5908c650136) (w 0x27842cf8c09142e 0x25245f4834906ba 0x2c1ab835b09ae 0x27a03ac03900fe)) (q (w 0x14c466885bf0b7a 0x27c2818bb6813f 0x22d44688e351cbe 0x6e403d8e57057a) (w 0x398c096822f0462 0x65c127824903e2 0xbc18383090c62 0x252c3a686a9124a))) (q (q (w 0x1ae435d8ac10dee 0x3a468f81270d6e 0xc740b5818f0956 0x10c4057804503a2) (w 0x15ec1a4847f06ba 0x25245f48cfd00ea 0x2c1ab835b09ae 0x1be204fc03900fe)) (q (w 0x2ffc0f883091b52 0x15ec04f83830976 0x11403a843108fe 0xd7418e80af19fa) (w 0x135c4a48be90692 0x2c1ab807f06b6 0x2eb437c40758072 0xc7411781f1060a)))))) (q (q (q (q (q (w 0x25245f48c2102d6 0xd5c03f835b09ae 0x94403d80390016 0x27e03a862b005e) (w 0x30e45e8866d1ac1 0x27c11580a383ce 0x25245a4835717d2 0x1fc005835b09ae)) (q (w 0x27e03a803913c6 0x203427b841f01a5 0x38d4433809707ca 0x2d940b386bb124a) (w 0x21c43d7886d19fa 0x5ac32b8349013e 0x135c4a48be91842 0x18b4005835706b6))) (q (q (w 0x278c4e8807b0072 0x8ba04fc07f00ea 0x49c52181f10146 0xd24057809f109a) (w 0x25245a4835717d2 0x1fc005835b09ae 0x1ec03a89e30072 0x131c71a891c813f)) (q (w 0x1aec56089250242 0x1fdc67e8d0d02ce 0x1fa43fd87a70fd6 0x15c41a4835d013e) (w 0x2fa4610816b0cae 0x1fc1ad84d71292 0x2bc316800b06ae 0x1d4315802f0072)))) (q (q (q (w 0x170468f409f80f6 0x5166ea80388147 0x2c8c0908c8110cd 0x21471a41e782c6) (w 0xf9420b8d768453 0x1aec492822910ce 0xd7467e873303ce 0x21c4632862d02d6)) (q (w 0x7c407b86e70f5e 0x27c11981b90462 0xbc0a28349063a 0x2fa46108b490c56) (w 0x1fc1ad84d71292 0x1d432b800b06ae 0x21043e541e78072 0x7c40f3884d19fa))) (q (q (w 0x2bc0a2809f0462 0x2fa41a4835d063a 0x252403a8b4906ae 0x1fc005835b09ae) (w 0x195c29b40758072 0x2c1ab835b17d2 0x19ca04fc03900fe 0x51603a8751081e)) (q (w 0x13dc4c78d7718b5 0x33fc0a286190c9a 0x2c1a4862b0f2a 0xbac0d7865700ea) (w 0xe403f809f1842 0x12ac63a8e5e813f 0x2c040cd41459cc6 0x1fc106822f1a8a))))) (q (q (q (q (w 0xe4005834906b6 0x13cc6b841e780ea 0x5143ca85d513fa 0x1d4005834903ce) (w 0x375422c8631013e 0xe403f838302d6 0x13d20a2c465035e 0xd5c1ad807f1a22)) (q (w 0x512124c0390016 0x1d40058349186a 0xe403f809f0492 0x2c1a48c34828b) (w 0x93e03a803900fe 0x22d451383ab0041 0x6e403d8e57057a 0x7cc1178231025a))) (q (q (w 0xc2418381f103ea 0x1adc35c86f71296 0x12ac07b812702c6 0x10c47308e630af6) (w 0x744005835d063a 0x5ac6ea80750c62 0x92467e824f0706 0x8601c807f013e)) (q (w 0x17542e884f30dd5 0xe0c010879519e6 0x2c1a48145049e 0x1fc04f824900ea) (w 0x71c31b40218072 0x2bc3ca85d11912 0x1d4005834900fe 0xe4010809f0492)))) (q (q (q (w 0x3dc093844a825b 0xd740b5812d0862 0xbc01c809f0016 0x2c1a487310042) (w 0x1fc04f824900ea 0x195c02240218072 0x14d2022c039015e 0xc9c0dc8691181a)) (q (w 0xbc11780b7182a 0x8a4429862b03ce 0x1bdc3a6892510b2 0x1adc35c86bb1576) (w 0x2bbc0f881f503e6 0x1eb409387cb0eae 0x11442e830b09e2 0x20dc3f481d119fa))) (q (q (w 0x214442a885710b6 0x1fc0578021100e 0xd5c1ae835b063a 0x8603a80390016) (w 0x6e407b894702cd 0xaf44338c89010a 0x1f3467985d102d6 0x33f43ca83830f5e)) (q (w 0x11fc43a8d8d1baa 0x844268beb013e 0xd6c1ab834900ea 0xe403f80af0016) (w 0x25bc1d283fa8017 0x1754017842d0c62 0x271415781eb1a02 0xee407b82d90312)))))))) (q (q (q (q (q (q (q (w 0x394c67e83a102e6 0x31ba010c00b0072 0x7c418480458242 0xe044d78bff063a) (w 0x33f414380af0706 0x2c16c803900fe 0x7ac67982ca80eb 0x6240af89c50042)) (q (w 0x2c7298075031e 0x1a6c35b86f70072 0x1fbc6f740218d72 0xa1c47480758702) (w 0x1fc0058e530072 0x2cdc110829e813f 0x276c10381b9004e 0x6ac0858c2719e6))) (q (q (w 0x33f407b86b90d36 0x63c1dc807f1ca6 0x2c01c8021013e 0x1ae43a68c948217) (w 0x42c2b083fb0a8e 0x131a096c00b1ca6 0xa1c2bc83db141a 0x16cc26341458016)) (q (w 0x107421683db0ba6 0x4b40a2852d12de 0x249435b875d0356 0x5ac1dc80f70d76) (w 0x15a404f818f02be 0x7c4632807b07f6 0x109c0f5837d0622 0x394c2b08d73040e)))) (q (q (q (w 0x1fc0858039015e 0x2e6a04fc00b0042 0x81c04f82cb0886 0x42c2b485611ae6) (w 0x394c01c80af0042 0x166a010c07f0016 0x33cc50b802d195a 0x394c1dc80af0886)) (q (w 0x8401c807f0016 0x5ac6de815e805b 0xe41dc83831baa 0x2c01682cb0042) (w 0x57c07b8032813f 0x27c0f585d508aa 0xe84010802d0596 0x394c01c83b919fa))) (q (q (w 0x289429f40218016 0x1ce2016c0210072 0x1ec04282cb0886 0x1fc0058e53015e) (w 0xeb4575409f8072 0x149c0e086d30e1e 0x15b40eb80350062 0x8424d89a1021a)) (q (w 0xb2c67986ad0742 0x1ae434d829d1ca6 0x63c0af809f02ce 0x2c1dc80f70072) (w 0x1092018c02d02d6 0x13dc2d9857f0a72 0xa740dc822f0062 0x27c0b386b90d36))))) (q (q (q (q (w 0xee407b818f02be 0x110c0168a1702d6 0xe403f8e5319e6 0x122a018c00b0596) (w 0xc2401781f10c62 0x236418e8127194a 0xdf42aa87ff10ea 0x6c401882af057a)) (q (w 0x1bdc1d08021015e 0x57c04f81670d6e 0x5ac1dc80f7031e 0xe403f802d0312) (w 0x89425640318016 0x285c01880358a56 0x2c0108e530596 0x8400580348063))) (q (q (w 0x2bc41c848a806b 0x42e01c802100fe 0xc14093825107a9 0x1bdc0c48e531abe) (w 0x57c04f81670d6e 0xee407b8039031e 0x4b6016816b0016 0xa7c0a2c2510629)) (q (w 0x7c4245822f0372 0xc741a182d9025a 0x1a6c010807f015e 0x57c04f81670d72) (w 0xee407b8039031e 0x58e016816b0016 0x18c422c8c7507f5 0x34042be802f0bf2)))) (q (q (q (w 0xa2c6b382d91912 0xa740dc8031045e 0xd40b1837d055e 0x27c0b386b90d36) (w 0xee407b818f02be 0x1fc005802d02d6 0x18c44c741d78072 0x6144d885b3072e)) (q (w 0x8bc39581d7040e 0xdf4157829d0372 0x394c01a81b102c6 0x1ae434d802100fe) (w 0x63c0af809f02ce 0x2c1dc80f70072 0xc4209802d02d6 0x94c00f8a4c806b))) (q (q (w 0xf7434e829d032e 0x109c01782af07be 0x3304103863106fa 0x1ae434d83a10b4a) (w 0x249420c8021132a 0x11a404f81670d76 0x25bc1c282871452 0x394c01a85d3085a)) (q (w 0xe40c7815f00fe 0xc400583b901ee 0xc52018c02d02d6 0xc741be82af1a02) (w 0x7c401882d9025a 0x27c0b386b90d36 0x394c01a8021132a 0x3dc01c818f02be)))))) (q (q (q (q (q (w 0xb40b5800b0772 0x394c01a85d10216 0x63450e40218016 0x394c01c82870042) (w 0xb60e280218016 0xf0c28c81271281 0x3dc54a8345093e 0xe0456882af190e)) (q (w 0x8401c807f0706 0xc6005802d05ae 0x1fc05782eb0915 0xd9201ac0390042) (w 0x6b40d5809f84f2 0x2bc01a837d0916 0xc40c4802100fe 0x146201ac00b0072))) (q (q (w 0x2aec2898cc1028a 0xa74157837d053e 0x1ec0b386b90d36 0x3dc0dc816b0462) (w 0x2c016803105ae 0xe403f8035045e 0x87c6438c58805b 0xba018c00b005a)) (q (w 0x155431585190146 0xb5c07480210072 0x2a2c4bb809f0016 0x2bc018818d0312) (w 0xb410f8c870042 0xc6005803900fe 0x7c412884e91c55 0xc41be4035805a)))) (q (q (q (w 0xd42d8409f8072 0x27c64381fb0a32 0x25dc0c48a8b01ee 0xb5c0188c690702) (w 0x84005803900fe 0x2e01081c5005a 0x2e3c3df40218d7e 0x5ac0b6816f0fbe)) (q (w 0x2a62016c7ff116e 0x1ec0b340218042 0xd60058a768063 0x4543ef40398462) (w 0x1a7c018816b02e6 0x31c07b829f0dda 0x2ffc18d824716fa 0x7940dc80930f7e))) (q (q (w 0x8c404b8741026a 0x8bc0e188611a8a 0xb407b80388063 0x99465c8861069e) (w 0x4d455e831b1006 0x25c0d340398062 0xc6465c89eb1a8a 0x2c5401c80311006)) (q (w 0x8dc37e40318072 0x224c6b188eb1606 0x744023882b116a 0x2c8a01cc00b02ee) (w 0x5dc01c809f92ae 0xc7418d82471142 0x1efc0dc88610632 0x99c00181cf1322))))) (q (q (q (q (w 0x27a01cc031045e 0xd1c3ff816f01ee 0x26443df8039110e 0xc4450822f0372) (w 0x91c13388610632 0x342c71340398636 0x1bbc6ae899a813f 0x218407b800b0cfa)) (q (w 0x28e133831b048e 0x5dc1a785eb0f7d 0x200c44380a3054e 0x243418c809f0632) (w 0x8ba01cc31b0072 0x1401c8b4f0392 0x3544d6409f8632 0xc404f87410147))) (q (q (w 0x276c03d8be2813f 0x1c9404f8c1b07b6 0xc446188a1120a 0x27e00580391396) (w 0x26da085c8b70401 0x23ac00e80bd03be 0x29ac47b8c7f0426 0x1efc0dc8be902ee)) (q (w 0x18146e88c6d14fa 0x17a42f2810b11b2 0x14143ce874d0eea 0x2bc4438a611196) (w 0x200c18c8ba9063a 0x224c123809f008e 0x228445b882b116a 0x272c01780311186)))) (q (q (q (w 0x7618d800b0072 0x2e1201cc00b1079 0x72c43082a71a42 0x389c1a7822f0372) (w 0x200c18c801d1972 0x1ec103831b048e 0x81c00e8abb13b6 0xc404d8b14803b)) (q (w 0x3042023c207003a 0x7402e8047011e 0x11e67e87de803b 0x1ffc713899b02da) (w 0x354564831701ee 0x2c0578861026a 0x17609a8009135a 0x2e1415782ad10c1))) (q (q (w 0x28204fc00b06e6 0xa9c73a894d14ae 0x8ac381869f013e 0xc6c3518905063a) (w 0xdc406a80c9062e 0x26c02e8887135a 0x22dc03d8009026a 0x1d0202ec00b003a)) (q (w 0x1ffa045c08f0116 0x22dc0b5816f18ae 0x1e4423c409f8f7e 0x241434f8ac30242) (w 0x27c3df801d1142 0x76005805d0116 0x29ac07b863310c1 0x22c3df809f003a))))))) (q (q (q (q (q (q (w 0x7600588a100ba 0x282a02ecba1005d 0x99415682df05aa 0x3dc07588610fbe) (w 0x8ac0fd80e3116e 0x25404b87410062 0x11c443408b803a 0x11e3df817702e6)) (q (w 0x221a04fc00b1336 0xb40bb834b0702 0x27c505899b02d6 0x24c0fd87bf0116) (w 0x1ec45b801d0062 0x20c441401d8016 0x23aa016c8891102 0x21c444189091932))) (q (q (w 0x5ac71740318016 0x22e7238c011cfe 0x1c5204fc42d1675 0x154c21985c906de) (w 0x28600586a30ece 0x21fa05ecb7700fd 0x1fa085c7b702ee 0x3ac385412d839a)) (q (w 0x57e0058904828b 0x1fa0b1c00b1335 0x86c2cc41978ca2 0x7160058a6a834f) (w 0x72e0bb81750f49 0x1fea0e6c00b0e89 0x2c1c44141d7867e 0x21c439a886c83cb)))) (q (q (q (w 0x9441588c1283cf 0x18cc01741f583b6 0x81e30b802e8403 0x1892109c5f9005d) (w 0x1764313421f8bb2 0x896486802e8443 0xba124c5d90a15 0x2c1bb424f8be6)) (q (w 0x9be2ec826e84f3 0x192a143c00b0c8d 0x2c321428b8016 0xb2e0058644854f) (w 0x119a16bc461005d 0x119401742d98bb2 0xbae2fb802e85b7 0x170a185c00b0b8d))) (q (q (w 0x2c332432b8016 0xd5e005866a867f 0x199a1adc00b0b89 0x2c33443658016) (w 0xe862ec863686ef 0x9b21d5c5ed005d 0x2c1b9426d8bb2 0xeb600585c886e7)) (q (w 0x272a1dcc5d913e1 0x2c48343c38bb2 0xf960058a9287ab 0x2cc21fdc76b005d) (w 0x2c35144038bb2 0x107e0058a3e882f 0x19f2213c00b0aad 0x2c3ce44318016))))) (q (q (q (q (w 0x112e0058a708867 0x254a230c00b0f3d 0x2c54744658016 0x11a655b802e88cf) (w 0x2ab223fc00b14cd 0x17644c744818bb2 0x12ae5c8802e893f 0x2ce2256c5d916ad)) (q (w 0x17642dd44bb8bb2 0x13a600587c889cb 0xa3a278c5d91751 0x2c47b428f8bb2) (w 0x9a6134802e89eb 0x20b2281c00b14d1 0x17642ac450b8016 0x14662ec8cda8a27))) (q (q (w 0x33fa295c5d91259 0x2c546452d8bb2 0x14de0058d248a6b 0x35d229cc00b14c9) (w 0x2c475453f8bb2 0x15562ec8b6c8aa7 0x20722abc00b1b5d 0x2c6e445598016)) (q (w 0x15a62ec8b588ac3 0x2e322b6c00b1be9 0x1764266457b8016 0x15f62ec8e14899b) (w 0x1aa2bfc5d91aad 0x2c38a406b8bb2 0xf9e2ec83e68b0b 0x103a2cdc5d918d5)))) (q (q (q (w 0x17644c4440f8bb2 0x169e00586da8b4b 0x11e2133c267005d 0x2c56b44798bb2) (w 0x16ce00588da8b5b 0x5f22ddcb0b005d 0x2c5c9417d8016 0x16fe00587a28b7b)) (q (w 0x29e22e0c00b1789 0x2c2ce45c38016 0x17162ec8b728b3b 0x7a22d7c5d90b5d) (w 0x2c3d041e98016 0x2c62ec80b08b8f 0xb721ddc00b0775 0x17645a842dd8bb2))) (q (q (w 0x173e2ec88fe8b93 0x179a286c5d90a19 0x18a401745dd8016 0x179e0058b868bc7) (w 0x260226fc5d909bd 0x2c6f845eb8bb2 0x17be0058b968bdb 0x384a2f9c00b1605)) (q (w 0x2c57045f78016 0xdd600583748bf3 0x106a2ffcde1005d 0x1764705441b8016) (w 0x18362ec89f88c03 0x3942017c8fd005d 0x2c55745d98bb2 0x184e00586888c23)))))) (q (q (q (q (q (w 0x962031c00b00c5 0x34243d8400b8016 0x18565b58d8484b3 0xc84181821513bd) (w 0xad415882950d22 0x21c2181c6a10e1a 0x6ac4d446179212 0x186e20b878e8c33)) (q (w 0x17ca30ec2b90dd1 0x16a4638461f856e 0x18960da86790cee 0x189e23085051a85) (w 0x21b2314c8991136 0x31fa315c86f09ea 0x94405846318a92 0x9441ea4633909e))) (q (q (w 0x190e2c483648c6f 0x5ec3d68a3d109d 0x7c42ce417982f2 0x191e686847e8c8b) (w 0x3432324ca33093d 0x295c3e5464b831a 0x218425d8069081e 0x3432326c4d710ae)) (q (w 0x5ec326464f896a 0x103c52b87cb0fd2 0x5ee42b84d70976 0x12ec2078a571a19) (w 0x193626b88570c9e 0x213c0148e2b1099 0x1f2c0af817b0d3e 0x215c25d840f14ae)))) (q (q (q (w 0x5ee32684d70fd2 0x5ec50c840f0c41 0x11fa0bdc85709ae 0x116426286218242) (w 0x12d43e58179092a 0x2a0c42b8a1909aa 0x193c3f4849b02be 0x217422485d682f3)) (q (w 0x5841b285b90b12 0x2172224c5470672 0x287442d864d8106 0x329a327c857095a) (w 0x634327833b067a 0x3ac52b8449109e 0x215c40388551a1a 0xa9c0f0878f0fd2))) (q (q (w 0x290467084170f02 0x5ec431817910c2 0x18c0d246518936 0x21845208ce10f96) (w 0x5ec431865102f2 0x63432740638936 0x11241c7884f133a 0x116c0318a5707e6)) (q (w 0x19442e38495077e 0x338452082a703c2 0x1e3c541817910c2 0x218c20b815f0f02) (w 0x201c42a87e902f6 0x18e24d885710a2 0x258c4af8d4d140d 0x12541df83a708b6))))) (q (q (q (q (w 0x57c541869f0b8e 0x1eb4131843482f3 0x215c50e8ad510ba 0x5ee42981830e4a) (w 0x329c37885e71b41 0x26fc281824d059a 0x5e40bd8491074a 0x362453f8853109a)) (q (w 0x2144403885506d2 0x1dd43c782af02be 0x1e0415381e10866 0x126c52085fd082e) (w 0x18c25984e1020e 0x5e642b8a5707e6 0x1a2c6a68d6f0a0d 0x165c213417b8d86))) (q (q (w 0xd940bd87530d22 0xcdc041417b864a 0x1b543608507084e 0x5ec12b86e10d9a) (w 0xefc4df85030a52 0x214440388550922 0x1a8421987750f1e 0x1e0415381e10862)) (q (w 0x290416085fd082e 0x3d607880f50936 0x216c42e888f1099 0x12b422c89591896) (w 0x33c20bdc8570926 0x116c38b87130f1a 0x5ec1df80f5092a 0x13841f98179109e)))) (q (q (q (w 0x201c42a84b314ae 0x18c09d885710a2 0xa9c0f0815f1506 0x29042fe84170f02) (w 0x33141b240f58936 0xe0a0bcc5fd0df6 0xabc07a81a50312 0x18c24d86391482)) (q (w 0x484650885281eb 0x36543d68aef0066 0x1a7c541849508b2 0x343427587cb02be) (w 0x218450c84b1096a 0x18c24d885701ea 0x58c16e82628067 0x12c442b8d951432))) (q (q (w 0x5cc031803310c6 0x12c46ca8d0d0f5a 0x3d63e5806310ae 0x213c2e7835d146d) (w 0x48423f872102d6 0x2a0c31f8459098a 0x215c686815f0d3e 0x3d443087cb09da)) (q (w 0x3d6031803310c6 0x3d425a81830a7d 0x18c42b803310c6 0x18e4a584328067) (w 0x5bc3e58d850f59 0x3d63f4885702da 0x5ac42b88e11d11 0x5b43e5816f0f5a))))))))) (q (q (q (q (q (q (q (q (w 0x1eb442b80f51a7e 0x5ac0b687cb02de 0x253452b40f58fd2 0x37c0a48d7e82f7) (w 0x52614482f281bf 0x78642b8d5501e9 0x138403880ab0149 0x25fc54d40a5807e)) (q (w 0x3d40b580ab86fe 0x5540398d6c859b 0x215c1668ad906b2 0x78470480f502d6) (w 0xb360f08e0880e7 0x47c16ec75915b1 0x3d40b5845707a6 0x215c47081e1059a))) (q (q (w 0x3d44ac80730812 0x3d442b8bc110ae 0x13ac0fc411f80e6 0x215c03982cd023e) (w 0xb741bf407381ea 0x38240b584fb0296 0x47e07a807303c2 0x382408f81110155)) (q (w 0x3d403981e102d6 0x295c06f811680e7 0x5d4427407180e2 0x2162055c0730f96) (w 0x34342e180df862a 0x214c019849b00e6 0x5ac27e4111888a 0x50405541118222)))) (q (q (q (w 0x44427088e107ae 0x2ae07a816b10ae 0x1f2c088c1730f59 0x442055c0ab00e6) (w 0x13ec27f84e108a2 0x1f2c07a816b10ae 0x354a039c0ab00e6 0x2bc40d240ab830e)) (q (w 0x218442c89d30a92 0xcc18a84170f02 0x355462a845510ba 0x215c0558187199e) (w 0x446686816281eb 0x3d60c380f5175d 0x34c208fcd0d0069 0x52e4988141945e))) (q (q (w 0x1cc42781a51621 0xd740a5867683c3 0x1a4427414b8312 0x218403988570296) (w 0x31ba0a5c4d90f96 0x7840c48d0d0c42 0x52c43184170e06 0x52e0398857109a)) (q (w 0x312c22c80630c7d 0x1f2c43084d90296 0x218c19285f28297 0x335a0f0c84d00e6) (w 0x13ec3d684e70452 0xb3642e803301ea 0x2742098383167d 0xb765e184fa813b))))) (q (q (q (q (w 0x1d9c42b809d10a6 0x1e046c782af0a92 0x1eb204ec85d082e 0x2184670809d01ea) (w 0x32fc3928033059a 0x270204ec85910ba 0xf0442d8c150b16 0x20cc4ef884d066e)) (q (w 0x7dc13c82c5057e 0x213c3e587ad0486 0x2740c48183030e 0x105c23087030ebe) (w 0xf0c039885510c6 0x27d4185409d90ba 0x105c2a98767063a 0x1eb4427842d0486))) (q (q (w 0x13b42ae8d3709ee 0xcc039885d013a 0x280c1318110813b 0xcc0c184d900e6) (w 0xcc056809d01ea 0x136401984f6813b 0x1eb413182e4815b 0x1a7c26c885300e6)) (q (w 0x10b40af80f50e4a 0x18b40a540ad815a 0xcc27d82c58306 0x2b421e84e1013a) (w 0xb1427f42cd90ae 0x2b4166809d0066 0xb72056c5b1013b 0x52c0c184a91a56)))) (q (q (q (w 0x732056c0ad10ae 0x34340e24045808a 0x1cc42b80448297 0x2b407a87ad10a6) (w 0x1140c1814a808b 0x3d43d6885300e6 0x16ac59e4045815a 0x3842056c1b3126a)) (q (w 0x16ac0d984691452 0x19540d98c4481eb 0x16ac2e880ad16ba 0x52e0b5805a815b) (w 0x73643282a30be6 0x52c5ad81211945 0x24d45ae840308f6 0x16ac59e831d0366))) (q (q (w 0x73407a80ad0a26 0xc742bf81b30522 0x3d4056851306a2 0x3d61ec811a815b) (w 0x1de43ad829308dd 0xac415a86c10d32 0x6ac0fd848a8297 0x17cc43241cd80fe)) (q (w 0x1cdc10e87548527 0x18ec1e2833f06ee 0xb3618a850e858b 0x18543f48a230f59) (w 0xb7642b8073008a 0xc542d88c031b0d 0xb962cf84d70cf2 0xb944318b8912a1)))))) (q (q (q (q (q (w 0x8f437b87030b66 0x5f435b86b5046e 0x1eb4131884f1586 0x215450e8615031a) (w 0x3434209885700e6 0x1143f4812701e2 0xb7442e42e5909a 0xb76686884d05ca)) (q (w 0x37e16e83a501bd 0xb7622d84750a05 0x1192141c28304d9 0x1dd421942e58bfa) (w 0x89e128822685e7 0x57a19fc2b906e5 0xb4443435d8e4e 0x240c507888886d3))) (q (q (w 0xe9e30d8a08871f 0x6bc0da8ca51061 0x1f9c31343c58366 0xe9c2c58a51067a) (w 0xcf6282844b0eba 0xcf41ebcc9b115d 0x6ec03f8cd31156 0xf54377824b053a)) (q (w 0x1fd41e2886b0862 0x148c28a851f09b2 0x6bc0da88310e02 0xabc31684cb0366) (w 0xbb43ea80ed0b62 0x6ee29285210cb2 0x1fd41e285f710d5 0x13ec69b816b06f2)))) (q (q (q (w 0xbb43ea80ed0376 0x14942908659055e 0x29243fa41bb8b62 0x2922176c16b0306) (w 0x2fdc41887f51cfe 0x13640d981b5035e 0xbb427d84310e1a 0xabc3178bf705e2)) (q (w 0x20c429285210cb2 0x6bc0da84310e1a 0x18bc42b81bb0366 0x13bc40241bb9c76) (w 0x14142b983db0982 0x116445788ab0b16 0x225c24a8bdf1626 0x112c2e1894b0eba))) (q (q (w 0x3b471d88310866 0x6ec24d84b50faa 0x18b4317870110ae 0xe5428f81b50b62) (w 0x6ee1cc81b3035e 0x347416581d90589 0x1f540c6837f055e 0x205c28a84a5093a)) (q (w 0x215c0dd88b71116 0x2a8c3ea42c5815e 0x2904178c5f9055e 0x215c1d08527058a) (w 0xce419d887d015e 0x33c418e84d90fea 0x1bbc26581bb116e 0x257421988ed0862))))) (q (q (q (q (w 0x20c40dd852b0896 0xb160da81b3035e 0x6ec45b82f1083d 0xcee0c6838085e3) (w 0x21f417884a50faa 0x22dc26c87f50672 0x6bc0d988310376 0xb141008857036a)) (q (w 0x13643fa42f1863a 0x1f5419d8bf70672 0x6cc0d781b5094a 0xcee18e81bb116e) (w 0x11540a680f70bed 0x341c3fa88af0ba6 0x1a0c6f4833910d6 0x6ec45b852317ee))) (q (q (w 0x6d40d781b30e02 0x22ba19ec31d10ae 0x1f5468182bd1a0e 0xcf41c0818d09e6) (w 0xc7417886610676 0x132c41881bb116e 0x6bc0d983150e02 0xb141008857036a)) (q (w 0x2b7c3a483a285e3 0x1cdc24785970566 0x326c4578d070b16 0x1c0444588170a2a) (w 0x6d40d781b3062a 0x10cc3a6820110ae 0xddc303860906ae 0x22dc225895d0996)))) (q (q (q (w 0x123c04c433b8376 0x12841eb888b102e 0xbc41ab83770676 0x10cc225874d12ba) (w 0x132c41881bb116e 0x6bc0d983150e02 0xb141008857036a 0x177458e87f48133)) (q (w 0x20644358251065e 0xc740f88ae90ad2 0xfac041858b0aee 0xe5428f84e51156) (w 0xa442db88310732 0x6bc0da844b0eba 0xe6c24f83db0366 0x7c4005886a858b))) (q (q (w 0xb14240858319a6 0x148c1cd83990a3e 0x6d42958099116e 0x6ec1d081b3035e) (w 0x35ac27d400b8522 0x1fa162c49b094a 0xb1445b400b8016 0x63457842c58376)) (q (w 0xb1468382bd0faa 0x105c0dd88b70a92 0x13ec17687d4858b 0x37a4683849b094a) (w 0x10c438682c517ee 0x22dc0d981af036a 0xc5438082910376 0x6cc0d788310016))))))) (q (q (q (q (q (q (w 0x363a005c099036a 0x268c24e84a10fca 0x118447d88ed12ba 0x14ac38084330896) (w 0x2bc100863517ee 0x205c28a800b10ae 0x20c40dd88b71116 0xf5c0da81b3035e)) (q (w 0x162c313400b9c76 0x6be216832a8133 0xa9a0d9c4d91895 0xc7411341b58936) (w 0x2c53a41bb855e 0x30040fc8a5c844f 0x18c24a42c58016 0x33c73680fe85db))) (q (q (w 0x1fc01a8bb081ff 0x33c07180ff01fa 0x72c2228ad2806b 0x273400740ff9c8e) (w 0x5dc07f80fd0e7e 0x2bc0678e6f006a 0xfac73e400f8016 0x11641ae400f801e)) (q (w 0x3e007839f01c6 0x3c067802b0209 0xe3c4818864801f 0x3f6706856e806b) (w 0xe7207fc53b00fd 0x2c49941058016 0xcbe005893085e3 0x247a19dc00b1269)))) (q (q (q (w 0x2c500433d8016 0xe3e005893e86ff 0x28621cac00b1451 0x2c52b43998016) (w 0x36005800c8737 0x2e52003c00b000d 0x2c595439d8016 0xf160058b248747)) (q (w 0x1c221ebc00b1731 0x2c27043d98016 0x4f6005813c8813 0x1dba20fc00b12f9) (w 0x2c5da44278016 0x10f6005878a886b 0x2d6a224c00b16e9 0x2c61844658016))) (q (q (w 0x11d60058c4288d3 0x2722247c00b125d 0x2c4fe44918016 0x13860058be8893f) (w 0x3302272c00b193d 0x2c6ce44eb8016 0x13ce0058d5889df 0x3552283c00b1b09)) (q (w 0x2c50545138016 0x147e0058a0c8a2b 0x1132173c00b05cd 0x2c65b444d8016) (w 0x148e0058b488a43 0x2aca292c00b0e45 0x2c4ac45298016 0x14ee00585ba8a57))))) (q (q (q (q (w 0x23a229fc00b18dd 0x2c508457f8016 0x10ee005843a8b57 0x17d22ddc00b1a79) (w 0x2c36545e78016 0x17de0058dd28beb 0x173a303c00b1b55 0x2c28645cf8016)) (q (w 0x18260058d508a1b 0x333a30dc00b18ad 0x2c4f246218016 0x19460058c808c9f) (w 0x1dfa329c00b138d 0x2c6bb46558016 0x1976005866e8caf 0x12a2330c00b1cc9))) (q (q (w 0x2c6c444a98016 0x199e0058a1c8ccb 0x2afa037c00b00dd 0x2c01746698016) (w 0x19ae0058ae6805f 0x1762087c00b021d 0x2c30545d98016 0x19b60058d808c17)) (q (w 0x12ba30ac00b0c29 0x2c40a44af8016 0x16e005805a8cdf 0x96a33ec00b1b35) (w 0x2c0fc425b8016 0x5ee005817a83f3 0x1c2052c00b0149 0x2c05540718016)))) (q (q (q (w 0x2ae0768bc68017 0x1d61c0834900e9 0x117a1a4c6190309 0xd7423580c115b6) (w 0x12404483a50b86 0xd72060c16308fe 0x4bc0a8445f81ee 0xc745b041518812)) (q (w 0x5dc2d64619867e 0x1a063a684328cff 0x117e1c4838508bd 0x2142179c2f30bd1) (w 0xf12341c45f0402 0xc8c6bc43c589b6 0x237431d849289b7 0x140c2198a830e9a))) (q (q (w 0xe241c5838502be 0xe16449888d0d06 0xe1422f863510a1 0xe1622f88510c5e) (w 0x298455381350335 0x322c616419b8392 0xee416c86731956 0x1426b83cf098e)) (q (w 0xe2e115807e8713 0x117e2b88a210b39 0x1f42249c44d0ba5 0x72c0b2463b8e42) (w 0x19fa341c07b011e 0x344438467f8486 0x1a2626c85008d0b 0x2c4c1f48c4d1539)))))) (q (q (q (q (q (w 0x131c06981388d3b 0x1a8e6bd826e8273 0x1f3a354c1ab0f09 0x34b20e5c1cb1d0a) (w 0x212403f46ab8b86 0x16741ed868c8d5b 0x1abe00285270a0a 0x217446888a710e1)) (q (w 0xa9a35dc8d31106 0x153e2a7852f077a 0xa2a35ec72b0805 0x377c40d428b8a92) (w 0x2a2235fc1930332 0xd7c0a946c3870a 0x1414322415389c6 0x15a2134c269157a))) (q (q (w 0x17ca101c34f0406 0x37ca271c8830c2e 0x303c6f946459882 0x1a7c126821503b6) (w 0x14d42ac84e30062 0x22b4411815f08fe 0x326430b87fb10e2 0x804018c3851106)) (q (w 0x4d409080b7015e 0x48401044e3825e 0x138e271885d0d93 0x1e0c0b786150f75) (w 0x4bc27186cb8ff6 0x83e068820e825f 0x11fa271c4d90d95 0x1364366c6cb17b6)))) (q (q (q (w 0xb6c09784c501ee 0xb82368c20110ba 0x1b4400286d5844a 0x178a36dc009025e) (w 0x1411286db059a 0x2409782db0da2 0x185c5ed8534859b 0xd8a368c0af10e2)) (q (w 0x2bc063817f09b2 0x3540978bcb04be 0xabc0c189b886c7 0x2df406381ab0be6) (w 0x2bc44180050012 0x70c4a782348db7 0x395404d86db1bda 0x2f2c469832506c6))) (q (q (w 0x354123812f0da2 0x2bc441825f10e2 0xf3c46941c380fe 0x1fec042892b046b) (w 0x5ac3dd889d10e2 0x4bc00289b90306 0x5fc61187fa84bf 0x1b2c611436382d6)) (q (w 0xfc0a886d18ff6 0x31c1238363022a 0xfe002800916fa 0x3dc01f822711a5) (w 0x2df4063824704be 0x21c406a80050012 0xa040d6828310ba 0xfe0e182cd04da))))) (q (q (q (q (w 0x1a7c26284d91921 0x354097815f022b 0xf3c035403f807e 0x38640de8d9680d7) (w 0x9cc03d829f02d2 0x9b411880f70ed2 0x208c035862f10ba 0x7c42828247115a)) (q (w 0x57c34f887103e6 0x112c3b9846111ea 0x155c03f84330d36 0x231c26483db117e) (w 0x1a52035c3851236 0x1da414f8411037a 0xb320a8c38501ee 0x1ae09780d500d6))) (q (q (w 0x131443884d90da1 0x8d431a885d01ee 0x4bc01f824700d6 0x2b2c2a2403f81aa) (w 0x1ae0e382330846 0x1ac0b4c269117d 0x1d6a035c8c707b6 0x1a7c47a8d93165a)) (q (w 0x14140af846119e2 0x1b2c03d81b9117e 0x8c41178abb0ff6 0x1ac18e830d068e) (w 0x1fc4b98ded03a2 0x208c2d78d0f11a6 0x21744f484cb1472 0xfc13084c904ca)))) (q (q (q (w 0x4bc48d8249118e 0x70e1c282cd01aa 0x16ac0a383cf06cd 0x2ffc03d8d390fb6) (w 0x220c42e85690462 0x6cc3fd41479bda 0x27a426582cd0c3a 0x97e0d986ca846b)) (q (w 0x5a211ac23511a5 0x19d411a88d10c5a 0x31c1238147061a 0x13241ed885d13d2) (w 0x246c2d788c704c2 0x97c1668a3904ca 0x140048b7d025e 0x35401f81c31106))) (q (q (w 0x5a631688d0828f 0x7ec26f82350916 0x217412f81470356 0xb3406a803f04ca) (w 0x51e03f81c31106 0x3540048bd71359 0x33e41e141c3825e 0x16d40e1807f0b06)) (q (w 0x98416685cb1bda 0x35400489ad1472 0x18740b441c3825e 0x234c42e84cb0ff6) (w 0xf040d983c31106 0x27a4166807f04be 0x51c0e189ad04ca 0x4bc00480d5007e)))))))) (q (q (q (q (q (q (w 0x5a609780d5079e 0x12620e1c12f05c2 0x10920fdc4f5052e 0x7ec1cf8a1b071e) (w 0x132422c84630bd2 0x1674541877307b6 0x22fc282815f0896 0x231c107885d0c5a)) (q (w 0x7c416680090386 0x70e09781690636 0x83a0fdc49b0cad 0xc2107c00904ca) (w 0x2dc26c803197b6 0x131410780af059a 0x58a11ac12f1236 0x151445f426989c6))) (q (q (w 0xa0e3328e5484db 0x1f6c0b981fb14d9 0xa5e25c843483f7 0x14140dc83d104d9) (w 0xe7c2f4829f0852 0x10cc1ae87730d36 0x231c22c80f70896 0xb3409786510492)) (q (w 0x22fc28282f284db 0x1164136885d0c6a 0xb340978651118e 0x9b623183e3020a) (w 0x18d445f872f0aad 0xb340978651118e 0x10a2179c07b07b6 0x155c45f83af071e)))) (q (q (q (w 0x21c418d830d83e2 0x9b4179885d04a2 0x118c1ed83e3020a 0x1ec32888c701aa) (w 0xa5c26382cd025e 0x131a179c12f00f6 0x9b6097829704da 0xc6c1ed830d0209)) (q (w 0x94443884c70b8a 0x231c14b80d508c6 0x9b4166812f0ca2 0x395421d8428852f) (w 0x1a7c27a8165073e 0x1abc0af81b90602 0x18d434288bf0466 0x9b414b885d015e))) (q (q (w 0x118c1668651118e 0x2342136c2f3025e 0x59402a862f0a32 0xc434f875f0ee6) (w 0x57c230844b0a06 0x15645f80af0a0a 0x351c1f484d71221 0x39541e18055118e)) (q (w 0x2bc31a80d10d0a 0xbcc22c82cd016e 0x7ea02ac26d0126 0x116413481630506) (w 0x24c3dd82f308c6 0x15442e80f704da 0x395438e86ca80ab 0x15602a807e81a3))))) (q (q (q (q (w 0x39520fdc6f70895 0xa7c00b81630bee 0x1a446a684330d36 0x208c41a82b50562) (w 0x21c44418291115a 0x7cc1288637070a 0xc14438891b118e 0x94407181fb060e)) (q (w 0x234c4418325059a 0x21c409780551796 0x3a40ba8a5e83f7 0x3643ed8269856e) (w 0xb3444181fb01ae 0x2f2c469803f10e2 0xb320fdc12f00aa 0x1f6c07488710c6e))) (q (q (w 0x15401f80d701b2 0x50c610426d825e 0x23447028ded19c6 0x1f6c13682af057a) (w 0x4bc06b80db01b2 0xfe0fd803f00aa 0x36e01f82910201 0x604529897f0cb9)) (q (w 0x18dc0fd82af01b6 0x21c4166803f01c6 0x36e0f88644807f 0x9440af84670d3e) (w 0x1b2c5ed87fb10e2 0xfe03f82cd007e 0x15401f823510b9 0xfc02a825e807f)))) (q (q (q (w 0xa3c03583b48203 0xb3448d8249028e 0x4bc02a84c913d2 0x2342035c03f12e6) (w 0xc7426581c319e2 0xb3402a89e9051e 0x1ac18b896511a6 0x17ca035c03f025e)) (q (w 0x40603588830202 0xa3c08081c31069 0x27a41668317063a 0x4bc02a891b041e) (w 0x22fa035c06b007e 0xc640f8862d0aae 0x9841478485043e 0x246c463806b028e))) (q (q (w 0x13241ed89e9059a 0x1fc0978055007e 0x1fc41f89ac807f 0x4bc004803f01aa) (w 0x26b202ac12f062e 0xfc004807f097e 0x5ec08b406b825e 0x6b4097836702fe)) (q (w 0xb82080c03d0356 0xd3c6e04117825e 0x15da0a1c1b1068a 0x91420a8593042a) (w 0x29240b18b2303b6 0x220c3fd86cb1996 0x37b413983430696 0x208c58f88d30286)))))) (q (w 0x105c3818055115a 0x231c230875f0d3e 0x83c42e80f70932 0x2a0c0358459022e) (w 0x4bc01f889d02be 0x287 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,98967590600839),(5,14496800913),(6,98967590600851),(7,14161666199),(14,1116995523670302840),(16,3691249690),(17,8597119575042276073612),(20,16980123835),(21,1237127),(22,623994323982949520452337795132),(23,71032251147682251260616818),(24,72542633564357355266506770),(25,119309226369078),(26,1135012671697158205),(28,43432655667217),(29,65289410679054060817121415),(31,131955288072304),(32,524949448326667491403189420177),(33,1085459878837821574),(34,12215099446),(35,1116985625985089569),(38,7505387883296789250697935456788507),(42,1080967277212491888),(43,7600923335263932358715),(44,544755279439118145865691332752),(45,16980517024),(46,842266599142613106),(47,47521239631962252008205623558022512646),(49,343),(50,990907379225952402),(51,132505044082827),(52,9335043359739870445593),(53,8855383014118616359024),(54,20771641885506027784754795814830170146),(55,76473413581726353521352849),(56,48362825751357527879164040),(57,12214255649),(58,8892384591956231446688),(63,174),(65,4612231017211802509372),(69,12886179873),(70,2398342472750273396758),(72,8154375209170580439187),(76,4612203994514123972650),(77,113259563843727),(78,100066095161398),(79,113652604788732243011837993),(80,36574175403863393710907425),(81,8634004066435935133834),(82,5903665252850925150345),(83,65288783350142316842197135),(85,1396182408629633049),(86,139104395567159),(87,1581239),(88,70730646814484620961644594),(89,1819512526527094794),(90,869283248969318424),(92,86448526675474819022266387),(94,76170997470230225832083610),(96,34458186244116772374708246),(98,66801121396443998319747208),(104,8855279426377102524449),(105,14765605011),(109,10552325772535132323869),(111,71031254910872693613445143),(112,121508719665298),(122,576945347090337350419834077318),(124,93702598165047054264844328),(126,1117024664621293710),(127,15638257806),(128,343044506590870154966000571670770469707888),(129,13577366650333038239821),(130,14228750536),(133,1035933477075992609),(135,129207180583116),(136,100065758937102),(137,3408064),(138,129666149536682546237210736),(139,8855495604109300621424),(143,100065759846432),(150,15503515783),(151,131951798411376),(156,990902981179441290),(158,136903761936499),(160,9150688563429486362776),(161,8855279426378713423984),(162,4169319980766807138321),(164,9150449855604658192552),(165,276899572657911084732245871725231149004965029429477410),(166,1085473073849827361),(168,6287836686233079832536956499279882),(169,1139510222064345228),(175,428),(176,68723839205405),(177,2147663886),(180,1099010262487425136),(188,63140865400600210235836932581545705500),(190,2398342468350481932302),(194,76171477306278366437277864),(203,8486430115496465662086),(205,8670987630975894544551),(206,1139547611097399374),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,1116998272919207993),(211,277331515939561726011110653986),(212,99515601338502),(215,1657439569421631592),(217,14094393501),(218,1693472765024043112),(219,194621209362531),(221,777520043395941468405949227063),(223,1324087979945549830),(224,1324114368224616454),(226,43432856961041),(229,105563317993505),(230,126456388042925),(231,1035927981128999046),(235,9150666010240803037212),(238,139102717739165),(240,9297996782740225589302),(242,886437612163876186140134916160),(243,886437612163849164542370693178),(244,1745010702),(247,86446682442475195184496672),(250,52174531574135881825911143057186021425),(251,563012080190840849),(252,114362901078169),(254,74960485185570012391538712),(256,1499250),(257,71031291804397131225342067),(259,134704470073458),(261,12550750363),(262,8634112168222302503083),(263,72544183095377992520720496),(264,1053944578930204810),(265,1099002567986659442),(272,1135041810500321395),(273,7084198304778652606528),(274,842271545871089778),(275,16979796113),(276,1504264404861575185),(285,869290946961080462),(288,8892393622248183120039),(290,277328793864097631546246447120),(292,15705333875),(295,15235440754),(299,11289668611578937106450),(300,9150449851753615007760),(301,1121528813198770333),(302,113812339654689),(305,927841588460568591),(307,842273747041992818),(308,4612203968122623287321),(309,111611974123661),(311,819754100241612915),(312,56221839838157080735432850),(316,1441187618644951072),(319,1117005966950203407),(323,1693419988130136120),(325,13872496541113814548536),(327,134705007009907),(329,7084387426824400338976),(336,1053947876390813729),(337,9150449853955188408377),(338,544997684231471129),(339,1693419988130267224),(340,842273747042099354),(345,123617129618052973334986786),(353,2454419176951112886146214660423705),(354,936860883149258785),(357,1693419988130267192),(358,131951261270128),(359,614054529363309102598229131288),(360,2434136759790973803798492227059736),(361,12282290311),(363,14295916658),(364,116562393710707),(365,14161174642),(366,63228496027733),(368,129205167079578),(370,4612231017209721708569),(371,1121498023584948377),(373,14161436786),(374,5906251798),(375,1504317179809054734),(376,139102113759385),(385,589433529093262897542433812401564720250903),(389,1657386792527724592),(391,16980312272),(394,1892466),(403,11585073224685896048666),(405,1657386792527921232),(407,139102718124192),(413,16980353224),(414,14765260954),(415,11806461178467179749408),(416,2515266397298923014271456770277404),(420,76171477306278366437384364),(427,1711436585126035516),(429,1657386792527921200),(430,5503500310),(434,1711436585663037500),(436,623996742056138868812214173756),(440,1053955575052951699),(441,1441187618913452064),(442,64475265903537215234865257122017591328),(443,1711436585662906428),(447,14497210528),(450,67),(451,614088988508747883508341940279),(452,5132043903209272286960633196372083),(453,11476983951),(454,963203791195364248659031146513),(455,14228791503),(458,16174973137),(460,16711885004),(461,14564294809),(462,1121528812595175628),(464,136354878374003),(465,1139547610761756872),(467,563012083009683516),(468,6936818045462168944774),(469,16443400306),(470,1657386792259289136),(474,134702188298408),(476,134704335569011),(477,1657386792527667271),(480,9298240006267967332527),(481,15436898419),(482,76473745650166570382098632),(483,9298244509318241542319),(487,16980263066),(490,30790016974870),(491,1139543212648243404),(492,132505916833952),(496,1486230763086635018),(498,66524144877593),(499,129207784546419),(502,15503532199),(503,129206710657163),(506,1630361895557537869),(508,13429788193594314154028),(509,1139542662825287794),(510,2515288693821595278891962281033762),(513,9335169523761758765171),(515,111611974221965),(516,14832697501),(517,132505044336782),(518,120960037683341),(519,15906480243),(523,413),(525,3568255355679117545971117879083974603999223814),(527,136903761993935),(528,8892371099300633370793),(531,121510599188622),(535,123314603015258981840576578),(536,432),(537,420),(538,113813010727054),(542,98968060395688),(543,132505044328590),(544,3547423),(548,119311106113690),(549,416),(550,132505379938449),(553,132506654941329),(559,69520318695538267999698986),(560,424),(562,139102315413658),(564,14228791441),(567,921139219441970303187357696050),(570,132505916866772),(572,8634004052691502841971),(575,2147696662),(576,8634067134976150306931),(579,139104395919567),(582,1116992773347090489),(583,14832771279),(584,132505379938511),(585,132506990575761),(591,16175136980),(596,120960171901081),(597,111063224967282),(598,15772262515),(599,1053959424619118706),(605,9335169523761758806131),(614,76171182108771461058199608),(621,1414166021082071069),(623,9334894774494520754291),(624,98967791960232),(626,9150670557824788324519),(628,11806208973589042167833),(629,869298644482121896),(631,1121517817142968477),(632,6899902034917157068915),(633,113813145264281),(634,517972787932479526),(636,990905730965176473),(641,63779392733266),(643,14765203601),(644,9150512907648506642489),(645,292766414593589277),(646,1139539912904876147),(647,15705358563),(648,277331515939638287204440408098),(649,10537345169),(650,98967590625448),(655,1810632),(656,810744151738220686),(657,1121502422503907500),(658,76472306623900164552917006),(660,842273747042107549),(661,16174522521),(662,75264192555660301204463731),(665,126456052400296),(666,32989308665882),(667,1441187618913443865),(668,43435675926542),(669,1053963272036950130),(670,12282306727),(671,10738704538),(679,113652235457531251960594505),(681,35738154827808),(682,13893214323),(683,517972787932512298),(684,32989308600346),(685,13282196226605859799080),(686,139102717714577),(688,11806208971389213605905),(693,1080992019110232232),(694,931005871798895159290219675704),(695,1117024664621293736),(701,517946946456313882),(702,626472622134714130766979268723),(703,1058452027854938272),(706,66527433523256),(716,277331515939561726010775109666),(717,626472622171607639805522198643),(718,58830449360938),(722,1139547061341495411),(723,56220991170799260305670199),(726,35737886392352),(727,72544293987523164351414387),(728,2039922),(729,1441187618846343197),(730,1135039063399170220),(733,16175046865),(734,145657469730896578290034604044681839067154),(735,11806208973589243494429),(736,7870367244415686452791706793541649),(737,56630755057686),(739,5906153494),(740,6899902032168378056819),(743,134704939663475),(748,9335169526511544508531),(750,63779392602162),(753,8338874180054748971122),(755,9335174030111171772494),(757,111061010366579),(758,927841588460388378),(759,508942496047562769),(760,1504313882884825102),(761,35738154893344),(762,132505379897513),(764,544999332492271641),(767,869297544567668850),(768,1103484175300837491),(771,8633913996644156039340),(772,9187564042675350528200),(773,1121517266447630481),(774,950359589014364275),(775,10884029392041627942946),(776,2250768520160596983833),(777,67959316865511071794822338479277752352),(778,1253521),(779,8855301948774091194429),(780,792358098593123057195991621664),(781,12550668445),(783,292766964819165209),(784,136899936362641),(785,86446682307337513307734038),(786,9335137989766931775669),(787,517973337956999210),(788,70730646877534465519370282),(789,70730646787462470421659686),(792,108203325485551235583762470),(793,579425458704555253046377447483),(795,517946396499173398),(797,10552465435253220581402),(798,111830102944381927290249266),(799,188024609194009),(801,1711498158918238268),(803,100065758937114),(804,120960843333747),(805,106115087212567),(806,594266229594006014790428229686),(807,1040448076047851662),(808,129206509060238),(809,995409880751014030),(810,869297544165064857),(811,120960776306895),(816,9150670557824788324494),(817,8633940996796946661425),(819,16174547097),(820,1139544862318485693),(821,16712081568),(822,136905372696736),(823,132505916833996),(830,136903157973152),(831,62126769504273),(832,359),(833,86444653147497551836487706),(834,1080964527627829306),(835,76472675203001665288863776),(836,118761215754397),(837,14351864145614343323654),(838,1035941727305842822),(839,14499438098204019736582),(840,14315123789751604543522),(841,2312442301262406305528384630046738),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,3449143),(846,9298240006267967496327),(847,3514655),(848,3547451),(849,9335043393282626437235),(850,14499591230488700059682),(851,563012083009732650),(852,1058472368484507821),(853,69518842834399787529543702),(854,128655344107686),(856,3547417),(857,1359887),(858,3383583),(861,6490995069910590485377454237941792),(862,626472621396740794924316057715),(863,196828017057827),(864,14794739135668052885538),(865,247613398214215838445227622410),(866,3186983),(867,30225285546889652440727562),(868,10402324512),(869,131951865233441),(870,1080966175620202518),(872,72541305124040277894774806),(874,8670811972445465002098),(875,32040223802813787805122570),(876,139102180843673),(881,282270278373146871828672757766),(882,3383607),(887,3547447),(889,139104395845792),(890,3383611),(891,3416379),(893,14020088512500852293692),(895,58337533795941580274901050),(899,86445317365402086047965238),(901,4169319980766807113745),(902,3547457),(905,30226576963107594317611036),(907,15052993570294320398402),(909,12212194965348715659298),(910,106115422896285),(911,9150422813657874776121),(914,3514703),(916,1080944184179867760),(917,130305953980587),(918,9335151511563212128465),(921,69520097519281709097910314),(922,13208413754460270772294),(924,8892267506062165663886),(925,1139543212648317130),(928,1116972981198831736),(929,157234122432537),(931,132505916383377),(934,3449191),(935,12550774955),(936,9335151511563212128460),(942,3416427),(943,3481963),(946,14942407690241203339330),(948,170428060852274),(950,623996742093032377856596467912),(952,15089733922307694616582),(953,3416435),(954,3449203),(957,11806479223652350337056),(963,37783396497502685851615297),(966,123617277192009961460531234),(972,103366643785875),(980,129205234262170),(981,114859759342597481028821024),(985,927847086018904097),(986,121508920950817),(995,810742502202212376),(1010,284383374490720373382679385148133515967118628992000034),(1011,30225912763214154443350056),(1025,102816485294234),(1028,819735405792378934),(1030,837749804301860922),(1032,864771402066083904),(1040,139104395854029),(1042,2454431560583041301546289728946210),(1044,1540287703315791951),(1050,9150666030035837517881),(1052,128108608217258),(1053,96218408689799),(1057,932356186829086859),(1058,131953946189936),(1060,1053944579131539622),(1107,96718677800160054364004384),(1135,196819561537571),(1137,129206509445262),(1142,3449209),(1143,13872496542763753201752),(1145,594245071879327059109264850984),(1146,3481959),(1149,544999334170386520),(1157,114363101405199),(1159,113812742217870),(1160,9298240006267967611082),(1163,2629947),(1164,121508920787008),(1173,4611951758295341178894),(1180,139102114128026),(1185,2629943),(1186,34759864256161974921388054),(1189,3449175),(1192,1414199006430904349),(1194,252231819058216974),(1197,11342561415),(1198,3416445),(1200,96718677800186443045756969),(1205,129205167055014),(1208,563013732679901276),(1209,106115422871725),(1210,563013732679901244),(1212,12953518233),(1213,120960171901073),(1215,106114214789273),(1217,562985690770702365),(1218,8486340029205837258813),(1222,13208413754460270542886),(1225,13893066891),(1227,100617059377294),(1228,1035930179346415643),(1231,106115020071065),(1233,3481969),(1234,1040445877024571527),(1237,1116998273120780461),(1238,1053957775351300234),(1239,623996740321928747606865051800),(1241,102816753819802),(1242,129207784521915),(1245,9150639008432972570679),(1246,1630414672786972770),(1247,13651153631026661179442),(1255,129206509420686),(1258,1139543212648317098),(1262,11806461178465904492561),(1263,1441187618913386528),(1264,1139544862318485724),(1267,1396179110363332663),(1268,120960373448851),(1270,788221204657979531),(1271,11585073225236054728730),(1275,562985691509047338),(1277,75263786704774878870053000),(1279,128108541165738),(1281,132505916866767),(1289,15772303565),(1293,1080990368231456839),(1295,9150269686871960772624),(1296,8634112159971199967296),(1298,12953493664),(1301,14497194144),(1302,74962256181113874556321936),(1303,14765596832),(1306,129206576603334),(1307,16980541628),(1309,157232310468633),(1310,120960037953681),(1312,563016481593032760),(1314,15436734669),(1315,1053963273178300620),(1317,309521584070535900715876286496),(1320,13356005721448725102666),(1322,563012083009781840),(1324,124528251687765581851271193),(1325,1288061931168702486),(1326,85772108693537),(1327,309519768837001462063827255318),(1328,129207784300683),(1329,126456051843095),(1335,396355253806825498),(1337,86447494099214436525146126),(1341,563016481593196636),(1345,3514711),(1347,1504317179809054790),(1352,15906521293),(1354,106114483224733),(1355,1540347077950373967),(1356,157233854021658),(1358,129206576603271),(1359,129204361502859),(1362,15906570445),(1364,188022394601527),(1365,9731956871),(1368,1288061932712230941),(1370,136905372598473),(1372,1049465169229701254),(1374,103366643761299),(1377,1288072926284955665),(1378,117111881179281),(1379,544755278406032920444406988938),(1380,869297544366366874),(1382,188024206442515),(1383,12953518113),(1385,13959930001),(1386,13758603409),(1390,1414234198319259698),(1391,2535581007851665260734022372622370),(1402,111833755575368701075939378),(1404,120960373629133),(1407,562985691509030944),(1408,8633913992245572591751),(1414,106115422748829),(1415,139102516641946),(1416,11806479192865622130720),(1417,9298240006267967496396),(1419,235851150409750),(1420,1139543212648267957),(1421,7627097208897392872371151748735037),(1425,1288072926284922897),(1427,14765604891),(1434,11806479192865622065184),(1440,8194979881215310306588647251050566),(1441,132506923581645),(1442,1630361895557636173),(1443,13318999609771288756258),(1445,96218677100583),(1446,1139516821147566234),(1450,702645112874147868),(1455,1288059731944095769),(1456,139104396075196),(1457,13556752411),(1458,102264782405655),(1459,936862531678470280),(1463,13892706439),(1464,134705946730703),(1469,1040445877025063113),(1471,123616834470152191827386402),(1472,13208413748962376736809),(1473,12618608887593540714578),(1474,157233854021646),(1486,113812742193227),(1489,1040445326933483655),(1490,13355924648406880313355),(1499,129207784562858),(1500,11437499272096421175334),(1502,8486430120988654436374),(1509,139102315061402),(1510,6973707030560253272199),(1511,1121528814205796553),(1513,76471457997153916479946886),(1515,15772115115),(1516,927843788289327131),(1518,1085496717980590253),(1522,100954161410918088182415374),(1525,837768498281513018),(1526,927847086555775009),(1527,842269349062525062),(1529,139102986379445),(1530,32040223802816536584192010),(1531,864790096045736000),(1533,1035941176878358592),(1535,101716571013289),(1536,105563586428961),(1537,1139547061341700269),(1538,1139539913509036205),(1539,842269349196808334),(1541,1035929631335964806),(1546,8634112154473641828406),(1547,1121502422638174368),(1550,1053969871657287846),(1552,136902151053472),(1553,4611951758295341178902),(1554,14765260889),(1557,96218610016391),(1561,1053944579131539495),(1563,13577348635934797389872),(1566,16175128777),(1575,129206576603278),(1576,113813010899089),(1577,1116994972370542650),(1578,1116992773347287094),(1584,203417369329699),(1587,1135044011470176425),(1593,129204361732238),(1595,1080994218401956011),(1596,102265051635847),(1597,129206509232273),(1599,13208386729564038815782),(1605,130305752514731),(1606,100617059385513),(1607,139104395960509),(1609,2312442299146564760276648040136722),(1611,11745214503),(1612,1080949679992610849),(1614,1135033563760001095),(1619,2028399433919380983149711151349784),(1620,9298276032309361516649),(1621,1080981022718935184),(1623,1765440743427858438),(1624,1139544856949137563),(1625,9298240006267967209642),(1628,1116991675178483832),(1630,129204361732262),(1631,28723617905),(1633,11409776786),(1636,30225396254380090508771338),(1642,124806650757288),(1647,74960485185570012660121622),(1649,136902151209129),(1650,1035947225200017569),(1652,1000285777286429109445917474850),(1653,2028436574841048498591740620718112),(1654,247604330274300416515931127814),(1656,563016481593065532),(1657,16175136975),(1658,1115127105272572548936901141727482351823437830),(1659,1058472370229600456),(1661,511805451490984386646572033744089213370402),(1662,12953395353),(1664,11437499272096421175318),(1666,1139513522210095258),(1667,544997684231733304),(1668,9150404794861318774800),(1670,12215058455),(1673,810742502202146832),(1675,1135037413930401981),(1676,102266795671575),(1677,28455182449),(1679,1288061932712206361),(1684,113811198910599),(1686,1035911484024561697),(1687,544971292731113504),(1689,1504258905759932430),(1690,139104396075216),(1691,120960776151197),(1692,292764215704494094),(1693,9298244509317503516844),(1696,129758144512187),(1699,129207381909651),(1701,113811735830663),(1702,14351864159359312551942),(1709,130872677099352133174820886),(1711,2213875024314650247182),(1713,14351864157160289263626),(1716,1139543212648358057),(1721,1049465169229766826),(1735,13872496542763753201720),(1737,891425031574052344718489354278),(1745,4125806661722910743014263376384913609589063714),(1746,120960172171409),(1747,1504317188130594886),(1750,1085497268072161425),(1752,9150670554525582319784),(1756,927825094242934862),(1757,9150404801458388541468),(1758,1288072927828508689),(1759,12618608893642466050130),(1760,76169411027718040785748122),(1761,15772115086),(1762,319503),(1763,114852565058373786924490781),(1765,195614475623089175148057739279),(1767,13356357008817132494946),(1770,12953518225),(1771,13356005721448724906026),(1773,6641602578040792293393),(1777,6862837375893064073265),(1778,9298240005716868702286),(1779,1053928084376207393),(1783,1135039612953886909),(1785,1288061931168702478),(1788,837755302261776400),(1789,8117288054694178029595),(1790,1103448436743397464),(1791,15503540393),(1792,96723216019005593306497079),(1793,1053957225595887754),(1798,15637749902),(1799,8670987639219748421766),(1803,136351656640535),(1804,1612345298024603689),(1805,1117007070220255384),(1807,8634112156672665083962),(1809,1134992876326101017),(1810,8892384600202501546150),(1819,702604427185627164),(1820,16980246688),(1822,1134986279256711183),(1823,842273747645841542),(1826,124526480584163924321853532),(1827,105563586494497),(1830,118760746262673),(1831,11437526317883373985814),(1834,1080969473349779489),(1836,139104396075209),(1837,86446867004511309758128160),(1843,11409866894),(1844,1135012669683630113),(1845,61149356094497314178053301911675215926),(1846,13893034119),(1849,16174940320),(1850,1116976278525190177),(1851,1392782),(1852,1392655),(1853,1392806),(1856,13892722831),(1859,113811735674913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc03d81c70465 0x3dc0bdc163028f 0x40429b87da82ff 0x34438e83531106) (w 0x286c0a1817f0d96 0x83c42e80f70932 0x116402a831d022e 0x1c0c03580c9019e)) (q (w 0xfc0af8a83082e 0xa3c262406b825e 0x15403580d502d2 0x231a02ac2cd025e) (w 0x116408a406b8a0a 0x2d02068c5dd02be 0x2242f081018d2a 0x128c25288f50256))) (q (q (w 0x118423f816306ba 0x208c45f8a1b0b86 0xe14075889d115a 0x2242ed8100822b) (w 0x128c25288f50256 0x11fc0b1835d01a2 0x286c08a85c308c2 0x22b441180b7117e)) (q (w 0x21c401f889d025e 0x5d407582cd00aa 0xe1405788830fb6 0x60c29f40d18c6a) (w 0xb3409780b70062 0x1c2080c0af00aa 0x4040684071814a 0x1c42068ac6814b)))) (q (q (q (w 0x3640c184d9029e 0x63444140098012 0x135c37b833d09b6 0x1b4452d88d30d6e) (w 0x1312068c7fb0d96 0x34426c8009019e 0x2602a8871025e 0x220c3dd80851a71)) (q (w 0x227429f8189030e 0x1f6c366885d04a2 0x217412880f70012 0x21c401f812f014a) (w 0xdea004c2cd00aa 0x102201fc22f15ba 0xe3a052c4a90966 0x29427f84fb09ce))) (q (q (w 0xe143b240a58306 0x3461c28694819f 0x1c5a080c3850d2d 0xe143454115870a) (w 0x4be1c2868e822f 0x2b7a0a1c3850e25 0xe143b8414f870a 0x5fe1c2882482d3)) (q (w 0x358a0c0c38519f5 0xe146a641c3870a 0x61c28000838f 0x372a0fdc3850dc5) (w 0xe14036420f870a 0x87e1c285bc80db 0x33aa11ac38519e9 0xe14217425f870a))))) (q (q (q (q (w 0xa0e1c282c284db 0x106a147c3850fc9 0xe141c64297870a 0x17e1c2805e8587) (w 0x3020bcc38502f1 0x2fbc03f40c1870a 0xbce057864a859b 0x19b2180c0af0e0d)) (q (w 0x6c4101425b84b6 0xc1e58088488407 0x26ba020c1ab0081 0x53460041ab815e) (w 0xc360938558829b 0x154c432857b109d 0xdcc1218d0886a7 0xd8e218870d0aa6))) (q (q (w 0x210c2a189ed0869 0xfac00180950d1a 0x21bc45388ca812b 0xd9e466885b1102) (w 0xb121bdccf11195 0xb1626c848f09aa 0x383a04ac09500fd 0x2540d080951a8e)) (q (w 0x87c466438581a6 0x170a1c6c82f1172 0x136469b43d181ee 0x5bc0bb88011112) (w 0x1a2473443eb8736 0xfac3e08e4d08d2 0xfae1cd816b020a 0x200444484e71a6d)))) (q (q (q (w 0x18543e0816f02ee 0xc521f5c3eb0736 0x23144a58aa90bbe 0x170c2fc83e50866) (w 0x12940758ac51146 0x2b4a1f2c62111b2 0x2bc43183e508d2 0x388c0ba87c11112)) (q (w 0x5ac1f587e102e6 0xfae3408c7e87cb 0xcf2102c20500fd 0x2c5a204c37f084e) (w 0x17e41ea815f0bbe 0xa6a076c2bd01da 0x103615c82870bbe 0x58c2e380870d85))) (q (q (w 0x126c41788b907e6 0xbb4451845d08b6 0x126c3f081750732 0x19fc3d742ed896a) (w 0x1046615807e87e7 0x21fc44182290f61 0x106e0f88e66882b 0x1ebc3428b650e15)) (q (w 0x5143f0442390ce 0x27dc45187c111a6 0xbdc5ff81f10846 0x17ca0a2c2af015e) (w 0x514341842305fa 0x25c00382df0396 0x23c15784310882 0x2c443e04145815e)))))) (q (q (q (q (q (w 0xb5433f81cb0846 0x16041ed814517ca 0x2bc11781ff0b6a 0x1c0c047807b0392) (w 0x25c0af8725082e 0x28bc5164145855e 0x15f4003813f05be 0x301426b8c7917e6)) (q (w 0x25c04781450712 0x7241e183e70c5e 0xb62003c2010c6a 0x60c34141459956) (w 0x1314032812102aa 0xc146f14155800a 0x136460080350aa6 0x16041ed8be502aa))) (q (q (w 0x32cc03b85b503e2 0x18040d88285146e 0x2f341568271048e 0x1ec00180af000e) (w 0x1a8422083c307ce 0x18d40af87250862 0x80401281c9028a 0x1e002808f012e)) (q (w 0x1c94003841510f1 0x25c04780af02be 0x17c42f540078c6a 0x3ac09087d70fa2) (w 0x10c4220816302ca 0x14ac0e5815f0e4a 0x26640b24025800a 0x1fc203bc41d074a)))) (q (q (q (w 0xf6c03b88671be6 0x946008c790bd6 0x10c40af84410e4a 0x80431a8007000a) (w 0x2bc03d808f012e 0x72411981c912d6 0xe94566820e800f 0x1de090853e804b)) (q (w 0x1a42047c3df1749 0x144c3ed40978386 0x220c64c8e5502ea 0x14d414a847e828b) (w 0x23d43ba814a82ab 0x10cc2d685050642 0x34bc57f855308c2 0x6c641188ad118e))) (q (q (w 0x20e4c04b0dad 0x12408680b90026 0x228415e87d08003 0x17540f582f48027) (w 0x1a4205cc383144a 0xfa41c2410d822e 0xba468941ff953a 0xd54689424785c6)) (q (w 0x302c119427186b2 0x13d2142c0af1baa 0xe9429c42d58372 0x27bc48b833e85b3) (w 0xba607280d085bf 0x1bbc1288dc5053d 0x1dc6af42f58862 0x8bc11981f100f6))))) (q (q (q (q (w 0x78c1a387af063a 0x200203bc2710706 0x105c72241d783ae 0x1faa0f1c16b1bce) (w 0xe1c46c422f82e2 0xbde004872884e3 0xd662bd836d0c6d 0x221a1b6c17103ad)) (q (w 0x13c403f43879cea 0xf9e0bb82588713 0x5a2059c0d10165 0x325c14f41698112) (w 0x10c40b186ef00f6 0x5c00c84f4883b 0x13c028859c8033 0x146128829e809f))) (q (q (w 0x1fa211cc0700fd 0xbd40b1442792e6 0x10be15785f285eb 0x654c80011709) (w 0x10ee5f686ab1779 0x1a6c4a5840d0929 0x13c0b2440d91da 0x116e05786a8809f)) (q (w 0x344369446780fe 0x122e00b84858382 0x7d2251c2510839 0x129668081f586d6) (w 0x4bc043812b03d1 0xa7c15d81c10d9e 0x10c437782511a02 0x14607b8050825f)))) (q (q (q (w 0x12e607b84a504bd 0x140a17ac0f705e9 0x7d458844bf8bf6 0x1bdc20b870315fe) (w 0xae404644e38896 0x13c66de87b089cf 0x37e07b80df10a5 0x277c1b9824304b1)) (q (w 0x3e630780f884b3 0x2c8a28cc32505bd 0x14e638187af0d6a 0x21da2a1c2270f5d) (w 0x15a643a82a31482 0x33a22bec0a518a5 0x3442e089dd0642 0x33c0d145ab822e))) (q (q (w 0x16f604e87e88b6b 0xe1e1c385130f7d 0xfec276846909f9 0x1706276897a87f7) (w 0x414334847b08c9 0x11962d28b611cb2 0xd941bb877b0a21 0x1adc35a895d0e06)) (q (w 0x2bfc697886286ef 0x2c646b48bea8a23 0x167c0568dad0676 0x17166b48cb88677) (w 0x7d46d1831f0be5 0x8e411f86a10ee6 0x94412f84310226 0x22d4415886111a2))))))) (q (q (q (q (q (q (w 0x218427188d88b8f 0x22411a45cb916a 0x58c11c823f010e 0x3dc52f45db84be) (w 0x103607b840c8bbf 0xe142f0cba300fd 0x17de2cf84028be3 0x135c01a8cf110ed)) (q (w 0x24aa2fcc4cb09b2 0x114c3ff88d904fe 0x114e28f84d909ae 0x147c269855f093d) (w 0x2b458c85c4893f 0x1f7c29587fe8abf 0x157c46c82691846 0x218407b825108a6))) (q (q (w 0xd42f9426990ea 0x2a6409084c488a7 0x103417286b908b2 0x114c2958c530f9a) (w 0xcec29c42e590ee 0xa8c07b82e50c32 0x9a424f8867109a 0x32c07a42e58c6a)) (q (w 0x19463c85d11356 0x131409f819106c2 0x13dc23d848908aa 0x17dc4f08b190cf2) (w 0x19602d859f0bb2 0x1fa46dd85df1001 0x8dc11e83768197 0x98c3d6816502fa)))) (q (q (q (w 0x218c27b85fd08aa 0x49c16f88070066 0x3d62db80350196 0x69409fc0f70119) (w 0x19407a852b013a 0x15c4134849f05ca 0x196c2e540658c6a 0x3d645088750b8e)) (q (w 0xd8c2f985070919 0x5f63f4885d0646 0x37ca134c2270f4d 0xb0434f86d7010e) (w 0x57c2ac8239047e 0x215442e851103c2 0x75c01a812705be 0xb7e6298686810f))) (q (q (w 0x94c10742e5844e 0x58c1ea813b0677 0x1ebc172845308fe 0xa8c07b85f90e16) (w 0x202c4338871109a 0x214c28c88a286c3 0x135c0eb8087024e 0x2740be408789b2)) (q (w 0xdde07b84e686c7 0x3d41b0808706c6 0x15c431a80650a4e 0x2dc46584065862a) (w 0xcbc32b84c70272 0x21e04a83e909ae 0x3d628f848f16f5 0x19603283e90be2))))) (q (q (q (q (w 0x135c48c80350df5 0x4ba197c4cb09b2 0x11fc0b181290112 0x149c31a884f01ee) (w 0x21e44438865101e 0xd8e18a8065025f 0x3d406985e11021 0x1941b183e9012a)) (q (w 0x53422a84fc80cb 0x141c3e640f582d6 0xf9c31b87ae86c7 0x5d41b143e780e6) (w 0x18d403980f707ce 0x1940bb808b09b2 0x144c0d2863686c7 0x1cc07b83e706c6))) (q (q (w 0x19404581770c6a 0xe6c27d4363862a 0x1cc07b825119be 0x1364432816b0c6a) (w 0x19425683630116 0x94426d4065862a 0xd8e43a88610ffe 0xc12229c0f70bb5)) (q (w 0x5542d9448983e6 0x105c38181270646 0x141e079816689cf 0x5a60b1816908fd) (w 0x5a407980ef0201 0x1ec330807e81df 0x173c3968e3881e7 0x3d2080c4d700b6)))) (q (q (q (w 0x4c47014511893e 0x13f427d853f0c92 0x49c6dd413189b2 0x11542f985ed0546) (w 0x11dc51b84f7063a 0x1694523848108f6 0x11de24f863500ca 0x37cc30a84e704c5)) (q (w 0x1a7c151848d1b76 0x127e31a815f0be6 0x219a23bc477006a 0x58c23f880b0676) (w 0xcee09d863707aa 0x14e60d2851981ee 0x18d423b809d0a56 0x1a841b0836288ef))) (q (q (w 0xd8623b86350862 0x5f43f187f308a5 0x185c1b080570646 0x135c31a8477093e) (w 0x2740c1853880af 0x19431a810100ae 0xcfc041886280af 0x14620bec03506c6)) (q (w 0x5f404e82710572 0x1a8402b86bb06ce 0x11dc20b84310e06 0x37ca02bc63500ca) (w 0x15c18a417d84c6 0x9d405d821e80af 0x136c52d8855100e 0x36ec0ed812709ce)))))) (q (q (q (q (q (w 0x1a7c01a85f30aa6 0xd8621886a102be 0x11643b4863d1551 0x337a1b1c5a5148e) (w 0x25443f6852b01ee 0xcbc12883631112 0x1e3c427888710ca 0x1a6c0af8a83082e)) (q (w 0x10c435084330eea 0x15c18a863500ca 0x4be02b812e86c7 0xe43e782270f61) (w 0xfea01cc1271a3e 0xe43f684f1030e 0x1fb201cc84f10ca 0x373a1b3c8651562))) (q (q (w 0x4843a484c7036e 0x136407b847f02d2 0x4bc01c888906ce 0x1a7c3ae83631106) (w 0x21e4427815f0226 0x15c40788651102 0xe631a80650a4e 0x255202bc68710e9)) (q (w 0x15c12889451216 0x126c1cd81a501ee 0x110c2d284870066 0x15e31a84d70072) (w 0xa8c43882e507e5 0x15c31a84d710ea 0x1c0c2228258825f 0x217420b830f0646)))) (q (q (q (w 0x5a602280330fd2 0x23424680a51b75 0x4bc0b480f709ce 0x15e31a803900ae) (w 0x4e40c883e30735 0x24c327412f812a 0x15e02b831482d3 0x1ae43e686b10001)) (q (w 0x103407b852b0f12 0x17f401a8339050e 0x21d415188771496 0x280c019849b1016) (w 0xe402b8c3d0a3e 0x250c1b940018c6a 0x6de0d280f70536 0x32c1cf812714dd))) (q (q (w 0x6dc1cd83e3084a 0x94424d8443006a 0x147c50180330002 0x18d401c8057187a) (w 0x236452c87e08197 0x3dc14d8a5f0dca 0x944065852b034a 0x280c24d80330002)) (q (w 0xe42218c3d0a3e 0x216a000c63500ae 0x15c426804506c2 0x21da065c63500ca) (w 0x21d443788710106 0x6960eb803509ce 0x69401c857d0ad1 0x15c31a80010196))))) (q (q (q (q (w 0xae4138403980ca 0xe404681a5906a 0x18d400080cb01ee 0x618a806500ae) (w 0x442782f510c9 0x1f32000c3150c6a 0x6941f386370c2a 0x5d40b5810100e6)) (q (w 0x18d403980f702ee 0xe603280010a22 0x15dc00b82ff03d1 0x134436283f70382) (w 0x11b439e80510d22 0x1d7c159869b0576 0x10cc1ea89710bba 0x346c2c58329065a))) (q (q (w 0xda4128813b0bfa 0x220404588891106 0x203c43d8865110e 0x149c08085110072) (w 0x1cc07b816b00ca 0x72a000c6350002 0xe60b580a512f6 0xc32000c0010629)) (q (w 0x116402640578646 0x2360908650809b 0xd5a065c1c70d21 0x1bd44ae830916c6) (w 0x15d20dbc7030e0a 0x22820e0c1f30b26 0x280c27b827f05de 0x1c943ff84ed0aba)))) (q (q (q (w 0xf5c1ed815f00ae 0x27542d2858103e2 0x167212cc3c30b3e 0x11bc17d857507f2) (w 0xc8434c87630efa 0x9c62198775063e 0x93410f8121079d 0x140c2f2845904aa)) (q (w 0x10cc3ba882b116a 0x7cc10d857484ff 0x300c6198d92850f 0xa1c34c807f0eb6) (w 0x9c42a9827f04fa 0x16dc41588b51c32 0x1d3446188cb0a0a 0x21d446c82590866))) (q (q (w 0xa6e0e983ea84ff 0x17cc2d6827103be 0x1d7413f81df8a0a 0x16dc12c88cb0226) (w 0x4461882b116a 0xb0a12cc8d910ea 0x61c3ef87bf01d6 0x153427e86d90d22)) (q (w 0x1624185835b085a 0xdac3ff84ed0cf2 0xc74191831f0642 0x9fe43a882b116a) (w 0x4843ff81870a7d 0x89c3ef8a3b0e86 0x9fc2a982430f7e 0x1a7c20b876710ea)))))))) (q (q (q (q (q (q (q (w 0x50433b427f82be 0x89c276855d030e 0x16fc18e87bf0ffe 0x21d413f85f30cfe) (w 0x96446884170e06 0x50600088c311b2 0x1ebc23180850a49 0xe54227880d10ce)) (q (w 0x1c216844308aa 0x1c0c30c884d1a6a 0xf0c4ea8209082e 0x1fdc29587d68413) (w 0x1564090846484b3 0x2d8418e89d503e2 0xf0c2cd820904ff 0x1f40b242098002))) (q (q (w 0x39c072829701a2 0x68c34882450586 0x1f0424d800a81cb 0x154411e85850567) (w 0x1f8416485ad01ca 0xd418f83210a56 0x20bc45c88770b6e 0x57c34f84170e06)) (q (w 0x15c0258bf48577 0x1f84295880114e6 0x154c16082c9058e 0x57c34f82bb0be6) (w 0x46a172c8b910ee 0xb9446242ef8736 0x50400085710412 0x2c3c1cd84748413)))) (q (q (q (w 0x2b0c09085a509ae 0x20841cd848685cb 0xb9443382f58886 0x57c34f82270f5e) (w 0x189c3f385728613 0x139463f85890aa2 0x21bc43488490372 0x2f6403382108617)) (q (w 0x2d7c12281c51ab6 0xc2c4268b8101ee 0x10c42db87eb0662 0x10cc3a6815f0d3e) (w 0x8643e6880b10d2 0xc2a033c71f0b5a 0xf52108c60704e6 0x2e0407b834104ee))) (q (q (w 0x19c09d8211109a 0x21a4219874d1806 0x86470f886d1016 0xc74184871f0b5a) (w 0x300c108406780fe 0x89c3d7823700fe 0x17cc2a982a30e3e 0x5044368e1f00ce)) (q (w 0x1d74219874d0412 0x170a033c0010226 0x14bc0df86410036 0x6e28283a509ea) (w 0x1f1c0a980950351 0x61c6728c8d04d6 0x1bcc6a5820d1406 0x13b4367801b0fa2))))) (q (q (q (q (w 0x1f143e187cb0d4a 0x10cc3a687d90fa6 0x1fc200dcc0304b2 0x89c3d382e505ea) (w 0x6c0dfc52b02a7 0x1fc000815f0d3e 0xc7415c82c9058e 0x6e190831f0646)) (q (w 0x1f0c07285510535 0x1fe43fb87e30fe6 0x19bc1c98624841b 0x84627285a909da) (w 0x83402286071092 0x105c38185b713ce 0x10cc34d815f0d3e 0x1a7c0df8c030b5a))) (q (q (w 0xc8400d807f02be 0x50418e8323063e 0x6e03380010412 0x49c26d8255043d) (w 0x2d543ec87d30f8a 0xb2416084310d42 0xbba0dfc5f3058e 0x139402180e30b52)) (q (w 0x6b414686910586 0xa1c3d383071092 0x54c28282270c0e 0x1fe43f187f31b76) (w 0xabc0af869f04b2 0x36c02b40439806 0x1fc0af869f0086 0xb241608553037e)))) (q (q (q (w 0x842021c5f3058e 0x300c303884906be 0x10c03f80450002 0x1d74033801b067e) (w 0x420b81130e06 0xf3a00dc2090282 0x9541c6404388b2 0x14ac400812709b6)) (q (w 0xb0416482c70fc2 0x10c435082bb0be6 0x82400d8877118a 0xff200dc1410002) (w 0xdac61b83ad043a 0x19e2a482c1058e 0x15b406dc5fb146d 0x1d9c18e806702a7))) (q (q (w 0x202c43484170f02 0x21b40a0801b10e2 0x150a0dfc5710002 0x17cc2a9871f0486) (w 0x30dc2c78cec8413 0xae416082c706d6 0x202c43484170ece 0x79c00f81530412)) (q (w 0x6fc4378e1f0c62 0x21b44388209063a 0x105c3c0801b0282 0x54e00084330e9a) (w 0x1f4c3e280670fad 0x7720dfc2c90fb6 0x1fdc0f3c50d0306 0x1f8c3f98066841b)))))) (q (q (q (q (q (w 0x6fc10681e70c2e 0x13b403441bf8ae2 0x1f0a106c7f70fae 0x392108c617054a) (w 0x208c45687db0aa2 0x19dc2fd8d8f0596 0x1c0c106821109da 0x57c34f84170f02)) (q (w 0xc8418f8323063a 0x19fc134420d8b5a 0x309434342118c2e 0x83410884ed0306) (w 0x105c3b38323037e 0x15c0e48df2837f 0x6ba0e4c15f0d3e 0x12ec27e81af8b12))) (q (q (w 0x2d54276855d030e 0x90c11c87a50392 0x1f6c3e987d70a92 0xb2416084170ece) (w 0x90c134420d858e 0x95405942698ff6 0x65410a804b002a 0x15c52d8df309b6)) (q (w 0x10c4350815f0d3e 0x12c0f382688097 0x6fc2f98553041a 0x400d81410ae2) (w 0x33c6fe40b382a6 0x13b42c4858d0cf6 0x1f5c5aa8c370346 0x1f643ed87d30f8a)))) (q (q (q (w 0x79e00f8cae837f 0x18c4106c6a50e6a 0x1fe43f187f30a0a 0x10cc3a68617130a) (w 0x402135c2c70572 0x6fc13582778306 0x1d9c16482c706d6 0xc7c191831d082e)) (q (w 0x79c29741bf8642 0x8fc31885050d4a 0x1fe43f187f30a92 0x1ba0f3c617130a) (w 0x8f4072406f830e 0x22b43ed806f0f76 0x1bc3db423d9046 0x13dc0d7867a80df))) (q (q (w 0x341c6c7849b0bf6 0x8f433f806f0a92 0x1c0c4f381e709da 0x1a7c20b87810ece) (w 0x10cc3a6869b02be 0xc8418f8323063a 0x842037c1bf0b5a 0xc8c0df806f04ee)) (q (w 0x18c4143820c80df 0x1f4c3e287d70a0a 0x22920d7c7d90fb6 0xc410f81b90c62) (w 0x1ec12a807f045a 0x136c025819503e2 0x9a409380571be6 0x10cc3a6815f0d3e))))) (q (q (q (q (w 0xb1c16084310d42 0x6bc13b85530be6 0xcfc16082c9058e 0x2cc03785f30aa6) (w 0x1c0c00d814102a6 0x1d74219874d082e 0xaca018c0010226 0xd403384cd0cfe)) (q (w 0x22e446284170ece 0x19e2b888d3105e 0x1f843e0851303ad 0x154c16482430096) (w 0x5042b880670be6 0xc446988770002 0xb1c67640678036 0x7c41788b90572))) (q (q (w 0x1be43b8321063e 0x2ce1fa858d0655 0x2dfc23983bd0229 0x1bc2d684cd1b1e) (w 0x21dc20b8781063e 0x1cd4318882f1172 0x1d3446288cd0a0a 0x33b2037c8d30866)) (q (w 0xcfc16082c70472 0x2cc03785f30aa6 0x14143188735003e 0x234c6548067119a) (w 0xc446288b9105e 0x1c0c3b3874d0eba 0x420b84330226 0x21a00dc01b0282)))) (q (q (q (w 0x8dc072401f821e 0x13a426c87470f7e 0x12c3ff852b0fbe 0x21d457f8b1103b6) (w 0x1c0c2db88b51056 0xc60af869f082e 0x21453d83f70831 0x1ebc21688670b12)) (q (w 0x2c2ea8cf30ba2 0x126c253854702fe 0x29041658035066e 0x196c38f87cd0be6) (w 0x17f40af87250f02 0x6c20b87030ef6 0x19e000886d1016 0xd9416384cf034d))) (q (q (w 0x1fac2f9855319e2 0x202c033852b006a 0x17f43c785b70cb6 0x1c0c2b880310ef6) (w 0x237a033c01b082e 0x9642e885990a8e 0xb242c4821b07fe 0x33c41b281db0096)) (q (w 0x19c1928aff1622 0x1d3401885fd0ef6 0x105c21987030f1e 0x15c42db801b0002) (w 0x76c15f80e48063 0x49c19382ce80cf 0x14ac1b087ff0522 0x1d7414380670fbe))))))) (q (q (q (q (q (q (w 0x76c34f87030d42 0x141421881130be6 0xc9457f815f082e 0x20ac46188751196) (w 0x6c32d8001116a 0x1b02033c0310b6e 0xd437083650b26 0xae4163852b04ae)) (q (w 0x202c434865b0e3e 0x16445a28a7a80df 0xb2c19b846b02fe 0x30c03785f31482) (w 0x1dd43ae877b0bca 0x140c38187810f1e 0x387c20b84330226 0x17f4405886d10de))) (q (q (w 0x153c16e811480df 0x1f143eb85050d32 0x1d3420b87810fb2 0x207c2cc40b38866) (w 0x13dc2a381b48187 0x34cc3f840e58bae 0xd840798df304b2 0x57c392869f0002)) (q (w 0x3942958443085a 0xffc10d80b30186 0x132c1b285890a36 0x1e3c0ed82c10592) (w 0x2bfc2f98cf10f02 0x17f42db865b082e 0xc4033806f064a 0x2282018c01b0002)))) (q (q (q (w 0xa5c0b1808918f6 0x20ac45a8a3b01d6 0x76c20b870310ea 0x37ea033c07f0be6) (w 0x1eac03885350996 0xb3c07d80d9049a 0x2a7c3a080670fbe 0x75c4308187000e)) (q (w 0x196c2b8804b09c6 0x7dc3df807f116a 0x76c20b878f0e06 0x2bfc11c83250be6) (w 0x14ba003c8d110ea 0x180c08a854b0776 0xe9c4ba8613168a 0x1c465858b0a0a))) (q (q (w 0x268c47a875f03b6 0x346c57f85f30d3e 0x21d44688325197e 0x1e45a882b1186) (w 0xb1c2ca85970b69 0x1e0416587870ef6 0x23ec20b85490e06 0x21a4405886d10e2)) (q (w 0x33c15340678bfa 0x22fc40d85b90346 0x1662037c21b0a36 0x11c40c040719046) (w 0x1c42a488ef11be 0x10cc3a6878100de 0xffc2f982c103b6 0x1e3c1b2821b19e2))))) (q (q (q (q (w 0x1c2fe8325082e 0x11b4479406f95fe 0x22fc28285030a9e 0xffc10d806f0b16) (w 0x1d340ed82c106ca 0x17cc67887810f1e 0x17f420b843315fe 0xc40038067064a)) (q (w 0x9fa003c01b0002 0x400388650786 0x11fc04b8ca68037 0x189c02982ff042e) (w 0x10cc3a68e190ae6 0x39c174403184f6 0xbfc10b847f0346 0x15cc313803100a6))) (q (q (w 0x9ec219874d1c32 0x19e48c86788063 0x87a037c4d7164d 0x11fc29a80bb049a) (w 0x1bc02683ce80e3 0x36c058404d8242 0x220443f862705f6 0x19c4444097863a)) (q (w 0xc7404b80678b12 0x222400d800110ca 0x1344324097800e 0x44c3ae84330eea) (w 0x15445a583ea809b 0x1c403f81f100f6 0x25c026855902ca 0x1a7c00d8a211102)))) (q (q (q (w 0x219443d880f02be 0x2224000887f110e 0x28d45fd401b800e 0x10b40038001073e) (w 0x2ce3598164812f 0x2ee0dc815f0d3e 0xfa4569822310f1 0x2ec093806f0fda)) (q (w 0xcac2168097131a 0x221c441854910ca 0x1d3420b876710fe 0x2224000801b0866) (w 0x11ec201406f800e 0x4841e784d70ce6 0x15640f88582812f 0x162404b8067063a))) (q (q (w 0x222443283c300de 0x117a033c001000e 0x2fec20d807b173a 0x1340b2807b073e) (w 0x14c40dc815f0d3e 0x2884219874d0a92 0x28840f2888110fe 0x220c219874d00ce)) (q (w 0x1c44388890036 0xbf457a401b8002 0x17f453d83650996 0x18fc3e7404d8242) (w 0x1fb4262818308b2 0x484093832f067a 0x105c3c7888710ca 0x190a033c15f1506)))))) (q (q (q (q (q (w 0x11543a385d3006a 0x196c43c8ac30f62 0x1bc2218c4e80df 0x19c0b2807b065e) (w 0x1e3c443801b0bfa 0x1c0af869f082e 0x329c04f850080cf 0x1f3c128824d0306)) (q (w 0x165c22c8283137e 0x1fb402684c50b2a 0x203c0908127065e 0x1d9c2fe886510f6) (w 0x1dd420b878f0f02 0x2042026c49b0866 0xdc2348bf701ba 0x4742808c73007a))) (q (q (w 0x1ec4530818b0232 0x1ec43c8ac300fe 0x10dc627403782ca 0x1f3c19780371626) (w 0x594071810900f6 0x126c157804d08fe 0x19c44188fb1b1e 0x17f432d887f0786)) (q (w 0x1e3c3c088870036 0x1c0af869f082e 0x11b40bc40378002 0xf609382fd19e2) (w 0x265c1188db10309 0x196c0b2807b00fe 0x1e042a78633007a 0x140c43f84330e9a)))) (q (q (q (w 0x17f401b80b11442 0x221c00d84170f1e 0x57c34f887b10ca 0xc201ec001000e) (w 0x220c1b48d8f0b16 0xdc5108881007a 0x105c08987810eba 0x21fc432887b101e)) (q (w 0x6c2fe865b0002 0xb7a003c007110e 0x13b443a852b0e3e 0x11a45178e1a8037) (w 0xc62768227030e 0x20a4113812f10cd 0x11d4034849b0f9a 0x135c02d845905ae))) (q (q (w 0x21d4003801b079e 0x40af8a8310da 0x19e458d8a368037 0x21c426b8209063a) (w 0x105c3b387810036 0x443a887710da 0x228424884288037 0x3041ae807b073e)) (q (w 0x80443080f7170a 0x57c34f88c31056 0x19fc100848c806f 0x14fc01881830f7e) (w 0x116416b803711a2 0x48446c87ff1796 0x4fc3f44031824e 0x1c10040379b76))))) (q (q (q (q (w 0xdc1bb8044807b 0x6c0188127007a 0x6e00080070242 0xc616c815d0181) (w 0xc0a026c4f90209 0x10c433f807d0386 0x89c3db406788fe 0x1f42d540698fae)) (q (w 0x3a4033806880df 0x11fc452881b10b2 0x19e0af869f02ca 0x201c03782270f59) (w 0x343454c80f110aa 0x57c34f8165002a 0x105c3818d191c2e 0x5601e801b08fe))) (q (q (w 0x11fc00a80f710c5 0x7a00ac01b007a 0x5542f9401b948a 0x3c4649401f90c2) (w 0x10fc3b6840a80df 0x146c1b240978886 0x393c349409f8a3a 0xf5434d8337017e)) (q (w 0x3dc05dc4330be6 0x202c4348007002a 0x2134000886d10ea 0x2134010803d0546) (w 0x25c0d240c3807a 0x30403d88a10ca2 0x230c43080f7170a 0x57c34f865b1056)))) (q (q (q (w 0xf406183250be6 0x25e0038001002a 0xdc04b88a70089 0x105c3818121024e) (w 0xde00a803d0186 0x156423f82c100dd 0xdc00f81550a6a 0x17cc0ed878f013e)) (q (w 0x30c1928aff082e 0x560038015007a 0x7e060820101bd 0x136426383db0061) (w 0x203c09081270fda 0xde100884e8063 0x49c26284d90fd9 0x18543d8403d8242))) (q (q (w 0x3ac3e780311586 0x219440788790182 0xc60af869f10fe 0x1f3c1f181830099) (w 0xb5c26c863f098e 0x49c01e87ed08b2 0x2a6401b404d8242 0x1a7c5418031009a)) (q (w 0x54432888702be 0x34b2003c001000e 0x127414740158a26 0x197c1b78c368063) (w 0x28201bc8ef1a0e 0x54085404d8942 0x1be0bb8386802b 0x1ebc3e6822710ed))))))))) (q (q (q (q (q (q (q (q (w 0x341c1b783ac812f 0x77427e849b085a 0x2862a4816b09da 0x30e3d985130c75) (w 0x1b40a18471006d 0x1e043b3804d0206 0x22a01bc549082e 0x512036c16b0a7e)) (q (w 0x1a402d808b0142 0x105c3b3838702d6 0x144c3f040698116 0x5dc04580690f82) (w 0x1a6000800702ea 0x1be003806f0115 0x34cc24d842d0d11 0x22a050c16b0b86))) (q (q (w 0x40038015802a 0x13401888fa819f 0x1d9c43488710ada 0x1afc20b878f0f02) (w 0x512018c4330e9a 0xc4192809f006e 0x1d3420b878f0d7e 0x22c26c80f50866)) (q (w 0x17f4000800702e2 0xc6067806f00d2 0xb04250849d029d 0x15246c788fb0f0e) (w 0x2274433881312c2 0x1c0c2fe80cf0062 0x136407a84170f02 0x1bc03480070116)))) (q (q (q (w 0x11a424d86888063 0x131422c82d7092a 0x13640b5812102ae 0xdc05087b2806f) (w 0x1302026c15702b2 0x126c22c86891b4e 0x1a626c84970932 0x1a24260849b152d)) (q (w 0x34cc16c842d07b6 0x5ac1d2806902b6 0x13640af8a830e4a 0x33c02680c300d3) (w 0x2a0c392869f0062 0xe4003808b02be 0xc6003808b09b2 0x443c806910fd))) (q (q (w 0xc600380310116 0x22c01884d90071 0x8fc13c4007800e 0x2242834031856a) (w 0x22a427188cc809b 0x64c0ea848a80d3 0x1d44548867280df 0x17942f485fb08b2)) (q (w 0x207c353882e8113 0x32a04fc1950332 0x15ec15a82b1042a 0x97c1928b1113ee) (w 0x1c0c41188ad11a6 0x57c34f804d082e 0x64c24240a184a2 0x1bc02840c383aa))))) (q (q (q (q (w 0x11fc34d80490252 0x9441ea843302c6 0x314c076406f81ee 0x2143d786150f9a) (w 0x219c43a80f702c6 0x147a037c52700de 0x98c067c4fb1c9a 0x1fa434f8df30602)) (q (w 0xcc429884d02be 0x1be057806f013a 0x33a06cc1890a7d 0x1bc18a40cf831e) (w 0x30c14f406f8c5a 0x30e1288d010252 0x194a06dc049002e 0x1f340c684a9091e))) (q (q (w 0x9440dc88750156 0x1a6c03d841d0466 0x3dc037843302c6 0xdfa06ec62d00fe) (w 0x1bc0198d0d031a 0x1fa2037c0dd015e 0x21340378a5b008a 0x2bc06e815f0d3e)) (q (w 0x25e405a406f862a 0x2d615782bd0706 0x228206ec18d0ccd 0x43c1bf40e59b72) (w 0x13f2073c16b095a 0x3a61bf851f083e 0x9441ea82af159d 0x3c6057807301ee)))) (q (q (q (w 0x111432940f380de 0x1f3207ac0931b4a 0x33c30a849b01da 0x147a076c0af00e6) (w 0x3ee067860b0962 0x40e27e8a2f08ad 0x1fac4bf899f0dfd 0x5ac0b9816f0f9a)) (q (w 0x3b407d88748213 0x3cc08487af02d6 0x1154569406f80de 0x5cc0b687af0fd6) (w 0xc52076c0dd0f9a 0x6e401f406f80de 0x1a6c1ea829f055e 0xfe21886a10866))) (q (q (w 0xd5403b81730f8d 0x2a54057807301ee 0xf6c2ab40f382d6 0x94401f807e8213) (w 0x41401783b6807f 0x2262017c8e3139e 0x1ce208cc7b71b7a 0x3462049c4470126)) (q (w 0x23423f411d815e 0x23608e816300f6 0x116c615828909c1 0xa140c78dd50702) (w 0x2c8c03d807f0f5e 0x234433811d02c6 0x236037815f0d3e 0x16040438aa51625)))))) (q (q (q (q (q (w 0x4f41d0408787d2 0xf0c05783e9010e 0x47c017408780de 0x1bc0578a4509e6) (w 0x123c0fc402f810e 0x11409c8a451a1a 0x25403780af01ee 0x1fa4067817c810f)) (q (w 0x2bc07b8033013a 0xbc0af869f011a 0x27601780af01be 0x1fc09384a30b79) (w 0x30208ec0af08fe 0x47e3f880c18fc6 0x63430a853f0232 0x11fc090815f0d3e))) (q (q (w 0x47c0f7411980de 0x484093811901b2 0x1bc0af847f0d3e 0x7c4294119823a) (w 0x47408c8859100e 0x27400fc06f015e 0x21a017c08d005e 0x21e05780df07d2)) (q (w 0x228400980e50515 0x33ca04ec89d1132 0x28d40ff851f0796 0x8c2ea40df8886) (w 0x1ebc03c8455031e 0x2145ee8a6101b2 0x11fc0b1807f0242 0x374426886701ee)))) (q (q (q (w 0xf0c5a180af01be 0x3432011c02f00de 0x8c00f80dd015e 0x232011c02f01be) (w 0x37c0118087003e 0x8e073801f805e 0x8a424d80cf0f5d 0x21b443888670b86)) (q (w 0x57c392807301ee 0xfc017c06f015e 0x8c03980f702d6 0xe82011c0af003e) (w 0x2bc00f816b0cd6 0x43a011c02300de 0x1fa01fc37f148a 0x5ac01f407981ea))) (q (q (w 0x1f6c68387d6807f 0x5ac03b8173016a 0x4ec057807301ee 0x1bc01f801e80ef) (w 0x156401b8732807f 0x13842e18bff03e2 0x27424d8289063a 0x18540678dd50702)) (q (w 0xbc03980f702d6 0x105c3c0815f1506 0x91a01bc06f015e 0x3144bf82e31bb6) (w 0x115c26c83d314ba 0x5ac27f84fb1456 0xe6c26c8a5c810b 0x125422c8a130206))))) (q (q (q (q (w 0x16c401b80850936 0x1cc07b816b08b6 0xfc0af8a830046 0x1fc03780af003e) (w 0x130464585d0806f 0x16ec0f58bff05ae 0xe0c51284e1072a 0x1bc057845b0172)) (q (w 0x7c0b5866b01ba 0x7e011803700fe 0x120c23f8121158d 0x25407a80f7086e) (w 0x136427e84fb071e 0xf4443340238312 0x136427d849b0046 0x2134037886d0312))) (q (q (w 0x163c4de4023815e 0x38641cf81a30856 0x3440fd8e1f0c56 0x9d46ea87af0102) (w 0x8cc0dc829d055e 0x58c05f812500f6 0x1bbc07b841d08fe 0x1d74219874d0862)) (q (w 0x21b440588690896 0x21bc057884d00de 0x8ec1834037803e 0x1ec0c78285007f) (w 0x3dc59181630f5e 0x8c3f5803710ce 0x57c34f884d10e2 0x8e057801f00de)))) (q (q (q (w 0x3dc23f812101b1 0x3d201bc0af008a 0x1ec2044081831e 0x3dc23f81630242) (w 0x296c1cd8d0c810b 0xdfc04287e9148a 0x2bc037815f0d3e 0x1ffc0dc80aa810b)) (q (w 0x1ec3e185b10466 0x10740b18a5b04a2 0x1bbc0af869f01ee 0x343452d40878862) (w 0x2140c680870fd2 0x8c057815f0d3e 0x3045ec4085806e 0x11fc52d84a30c46))) (q (q (w 0x1bc0af869f01ee 0x21e04280370046 0x98c1428301007d 0x214c3f48df300f6) (w 0x8c01b8085010e 0x7c037815f0d3e 0x1dc0234023815e 0x2a54241805901e6)) (q (w 0xe6427e8a5d071e 0x2914162849b0736 0xde0b5808106fe 0x37541c081bb0a75) (w 0x40a01fc6a10dde 0x2aa422c803f15f2 0x10c427d84fd0936 0x6aa01fc15f1506))))))) (q (q (q (q (q (q (w 0xf92023c61501f6 0x135c365804703c6 0xfc26584d509b2 0x5ac0398037005e) (w 0x7c03780af0046 0x8ac6b9402380fe 0x2bc7128cf30e72 0x1fc221801f00de)) (q (w 0x714009402f8046 0x3b2009c33b143e 0x1d1c257801301e2 0x96c07b8a2f07b2) (w 0x2bc022818909b2 0x7c017802301ba 0x19ac02d81aa8027 0x4c01180dd003f))) (q (q (w 0x2f645918df8806f 0xfe0af869f08fe 0x3dc426830110a5 0x1a7c01b818f007e) (w 0x4c057802f02be 0xbc0b5801e805f 0x4e01180dd0026 0x7e1bf84b101d1)) (q (w 0x1822011c49b0b85 0x1fa017c443156a 0x314403f40379072 0x166275807e808f) (w 0x1fa02dc30700fd 0x298403f406f8752 0x206290807e80ef 0x1fa042c52300fd)))) (q (q (q (w 0xf1c03f40878afe 0x276694807e811b 0x1fa055c42100fd 0xf0403f40b58caa) (w 0x7600e807e8173 0x1fa05fccbd00fd 0x66c03f407580ea 0x31641d807e8183)) (q (w 0x1fa049c09300fd 0x774045407f82d2 0x4c00340cf82d6 0x21dc2fe856c81b3) (w 0x11040098e5a81bb 0x145c2f240df8862 0x116401e40e58a3a 0x110407b8a9906ba))) (q (q (w 0x2fec00988650862 0x39e00d8013007b 0x2a641ae81210085 0xe94218844101ee) (w 0x6c021c86d10ce 0x5c0c980ca8037 0x3a65c280511532 0xac40fa85530642)) (q (w 0x1a843778441027e 0x1dd412880e50862 0x3b609f82b50866 0x6e2b880e70036) (w 0xe640e58ad51c8d 0x6c067c0cf096a 0x3642d880d90026 0x1a7448883848037))))) (q (q (q (q (w 0x61c31040e787d2 0x37c43c841501e3 0x219412889510fda 0x22244418cbf0e4a) (w 0x4c21886a10036 0x29443c40df81b2 0x22c31081cb082a 0x32fc39280df02d6)) (q (w 0x6c00988831112 0xf0c07340df81b2 0x62c3d740e78036 0x187c2a987cd0486) (w 0x3ce00985a7006a 0xce419e84cb06e9 0x940908123022e 0x3cc5c28a990092))) (q (q (w 0x1e3c0738867009a 0x105c34f8a830e06 0x21b443b8871197e 0x37c00d880b10d2) (w 0x12600587c0804b 0x20bc46984531145 0x10cc3ba80e509c6 0x15c4012825101ce)) (q (w 0x1eba00dc0df0036 0x5ac11781770c42 0x5ac2778038804b 0x37e2348c008073) (w 0x19f427d84d909a6 0x5ac00984ad0732 0x219200dc01b01b2 0x16c2012c013004a)))) (q (q (q (w 0x13ea00dc0d90036 0x29141cc867d091e 0x3ce2d880d881cf 0x3d62d084390ba5) (w 0x3ee06c802f0035 0x2d0c2cf8e590745 0xf6c5438bce8207 0x2d0c2cf873b0746)) (q (w 0x228c2718878821f 0x944219877501ca 0xadc3088536822f 0x46620b87030fc2) (w 0xf600980fb0079 0xce430a861f0f99 0x2b34591805f0f5e 0x10c422080f7009a))) (q (q (w 0x21dc405815f1506 0x21b443383a5021e 0xf41e180fb0036 0x43e06c815f0e4a) (w 0x10c435086ef0971 0x10cc3ba825101ca 0x40c2718117105e 0x1dd4087825101ca)) (q (w 0x3642b880130866 0xf400d83c301f6 0x19aa01ec0d90b62 0x36400d803d02d6) (w 0xf600980650037 0xc7c0e9819301f1 0x17cc2d68bb90642 0x1dd407284310dde)))))) (q (q (q (q (q (w 0x6a032c2510866 0x97200dc03d0c5a 0xe4c1e240398072 0x14140e0846e807b) (w 0x30c1588777046a 0x2a643b481c70256 0x1bbc22080f7170a 0x394225875d0862)) (q (w 0x30e219877504a2 0x544168812b06b1 0x1443b4819303aa 0x39421886ef01ee) (w 0x1814219877504a2 0x112c3ae85fd0382 0x14142f4845d0bca 0x3e612884330eea))) (q (q (w 0x24e422c84bf0ea1 0x387c36484d7079e 0x3322021c0430036 0x8e436340fb8666) (w 0x3ec14985530562 0x21dc04c8a5100a6 0x219443880310086 0x21a44368e1f10de)) (q (w 0x1d7420b87030026 0x2662021c01b0896 0x1f5c45f8067014a 0x3b42828065056e) (w 0x6c0098a210522 0x3b6229889a80a7 0x266415b81830fad 0x3b4282806500ce)))) (q (q (q (w 0x1dd412880e50522 0x4c51081990866 0x1ac45f40678036 0x135c044805300ce) (w 0x6c21987750202 0x130a029c04304a2 0x1fb422c84d90d92 0x29444a885e907b6)) (q (w 0x222444188811442 0x1dd421886a10026 0x6c225875d0866 0x19e029804304a2) (w 0x139c3eb80a50fed 0x3a2035c065056e 0x110408c81c10c0a 0x112c3ae84310dde))) (q (q (w 0x10cc3ba85e501ca 0x8e4074408984a2 0xd42f985530562 0x1bbc2208013014a) (w 0x1dd412880e50862 0x105c38180310866 0x105c38180310112 0x32c2bd40898a0a)) (q (w 0x70430281db0022 0x6c417b83251622 0x1794044882311a6 0x105c381806b0a0a) (w 0x944072844b0eba 0x1a404a84330eea 0x10c00d805300ce 0x9b42a58a548023))))) (q (q (q (q (w 0x180c1ee80ef022a 0x28843198a51011e 0x222444188791102 0x1d74148880f10fe) (w 0x1dd412880e50896 0x5c06140678866 0x27c0188b8500a2 0x1bbc22084170e06)) (q (w 0x18e403380690862 0x5c050889c802f 0x6c009806701b2 0x4600880530086) (w 0x1a00bc1870b81 0x10e0088013019e 0x4c43a82a301b9 0x105c3c08291004a))) (q (q (w 0x1a012c0430022 0x14e00980398072 0x11740ec81bd0219 0x17a430284f50a5e) (w 0x18cc5fd81c1011e 0x222443c88811442 0x1d34148880f10fe 0x944072844b0eba)) (q (w 0x1ee2033c4330eea 0x5ac15081770c42 0x3e4176804880d7 0x5dc0ba80f70116) (w 0x364033806b002a 0x44021802500a6 0x2a62008c0130036 0x14407b8b8501b6)))) (q (q (q (w 0x440098000802b 0x3642d880110c5a 0x460dc86ac8003 0xa640e8824b0681) (w 0x1ab402d81b9039e 0xa442f985ad0432 0x202c056865b0036 0x4009886510d2)) (q (w 0x156a012c4310dde 0x31fc0e883bf168e 0x16c0dc81cf0c56 0x17cc19a83310d5a) (w 0x202c31c80ad0b6e 0x4c432886f10d2 0x16c4219874d10da 0xa4400080d90036))) (q (q (w 0x126244814a8087 0x2b400d80111771 0x4600084310dde 0x1a8428282710091) (w 0x112c3ae874d0862 0x10cc3ba825101ca 0x18b406c4049856a 0x96021802480b7)) (q (w 0x14ac2a983350fd5 0x52c04b87cd046e 0x387c4368025056e 0x4c405886910ca) (w 0x196c00085b70036 0x10cc3ba874d0c72 0x46008802581b2 0x7cc313821d0609)))))))) (q (q (q (q (q (w 0x11bc70c87790d82 0x2c443f8a2104fa 0x10c4350880f1102 0x10cc3ba80e50e9a) (w 0xc8425285528087 0x5407481930092 0x1bbc220805101ee 0x94407284310d42)) (q (w 0xad415884330eea 0x4402180010b6e 0x36431c802504a2 0x16c4009801b0cb6) (w 0x4606c862d01b2 0x3640088013019d 0x110403e804e8023 0x94c1ea40158862))) (q (q (w 0x364c0de80d10386 0x1e340d186910eb6 0x1c0c1b98333066e 0x96219874d082e) (w 0x17c0a882371305 0x3dc5c2845d0032 0x1bbc22085e50bd2 0x5421987750862)) (q (w 0x279c70c80e88033 0x288444486050382 0x110444080b110fe 0x1d743a684310dde) (w 0x1dd412880e50896 0x12446240438866 0x319c2994049905e 0x12602489f703e2)))) (q (q (q (w 0x2c44032882f03bd 0x112c3ae84170e06 0x10cc3ba825101ca 0x14c02140498092) (w 0x44009886500ce 0x5401240438036 0x96c0c387af0ac2 0x42db8373006a)) (q (w 0x21a440584170e06 0x4443b801b10de 0x9600980070c72 0x4009802f000d) (w 0xfc14a8018806b 0x14ac01a86150f5e 0x401282b70f9a 0x387c437880b0086))) (q (q (w 0x4443b886d0036 0x36431c80488033 0x1a400085b70522 0x4400c82510086) (w 0x19ac06c40118036 0x16c4008816b0002 0x39ca000c013000e 0x18b4000401188aa)) (q (w 0x18bc06c400181b2 0x6e70c80708033 0x22044448a2114a1 0xe5c01e40259106) (w 0xc8c0258352806b 0x44268127109e 0x9d40e4403d8026 0x14d42f98215047e))))) (q (q (q (w 0x49c19180570aa6 0x1c01e85b0807f 0x1143f480130ae2 0x14c00c803d8002) (w 0x15cc2dc852e8087 0x3a0448783db073e 0x1d7412187ad008e 0x10cc225850b0e9a)) (q (w 0x1143f488590a0a 0x11c2d88006808f 0x213c426885d10b6 0x6400080430026) (w 0x1c201cc0130072 0x4c4278353047e 0x442a8807109a 0x217400381270b62))) (w 0x213c02287e90646 0xf442d884d0026 0xf601c86350002 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(3,16644571322),(4,16107331696),(5,14496800913),(6,98967590600851),(7,14161666199),(8,16174547089),(9,1581242),(10,481939038346027019),(11,139102113734801),(12,1523895),(13,3991989938206278953458141398797207277209387034),(14,136351992373368),(15,16711803040),(16,3691249690),(17,119303924473878),(18,7342856270845887814165175806279744),(20,16980123835),(21,1237127),(22,623994323982949520452337795132),(23,136905372778703),(24,11806425149669825126432),(25,119309226369078),(26,1139547611030438101),(27,15638257834),(28,131956832067770),(29,65289410679054060817121415),(30,131955288391712),(31,34156065564252601435029533),(32,64080743203937252887724177),(34,12215099446),(38,1288072927828508679),(41,13893058593),(42,131953945895024),(43,35738087669789),(44,106115557187752),(45,1892538),(46,842266599142613106),(49,343),(54,12886163489),(55,846779546565034118),(57,12214255649),(58,1085496166010282144),(59,15772434571),(60,113812406796433),(63,127007821783185),(64,98967590600846),(65,4612231017211802509372),(66,136902151184556),(67,129205569806496),(69,12886179873),(70,1135039612953886907),(72,8154375209170580439187),(73,132505044172945),(74,1695883),(76,4612203994514123972650),(77,113259563843727),(78,13892919431),(81,8634004066435935133834),(82,13892821145),(83,65288783350142316842197135),(85,1085494518957596841),(87,1581239),(89,157241303105562),(90,106115422748825),(92,1135039063265132731),(93,11419330891918065305961930899478723117234367193110),(94,76170997470230225832083610),(95,15772000422),(96,1058470169796862119),(98,11141259399),(105,14765605011),(108,2031802),(111,954878032853827617),(112,121508719665298),(115,136904634392736),(120,16711393425),(121,1523826),(122,132506923425997),(126,1117024664621293710),(127,15638257806),(130,14228750536),(132,914293953456300074),(133,1035933477075992609),(134,247603725516224686323537100806),(136,100065758937102),(137,3408064),(150,15503515783),(152,1053955573241061491),(163,15503532047),(164,9150449855604658192552),(166,132504037228577),(175,428),(176,68723839205405),(177,2147663886),(189,127004934668310),(194,76171477306278366437277864),(203,8486430115496465662086),(206,1139547611097399374),(207,98416089710726),(208,124804368777350),(212,99515601338502),(217,14094393501),(219,97023750071689101005250602),(224,13356005718149585920045),(229,105563317993505),(230,126456388042925),(235,9298276037809067155484),(240,9297996782740225589302),(244,1745010702),(254,74960485185570012391538712),(256,1499250),(257,8670811987840976789619),(258,12550758539),(259,134704470073458),(261,12550750363),(263,23878424912839258813906959),(265,1099002567986659442),(272,1135041810500321395),(274,842271545871089778),(288,8892393622248183120039),(290,277328793864097631546246447120),(292,15705333875),(295,15235440754),(307,842273747041992818),(311,819754100241612915),(316,1441187618644951072),(340,842273747042099354),(358,102815814008966),(359,614054529363309102598229131288),(361,12282290311),(362,752164366870962246),(363,14295916658),(365,14161174642),(368,129205167079578),(371,1121498023584948377),(373,14161436786),(376,139102113759385),(377,12953329687),(379,131950657454192),(394,1892466),(414,14765260954),(415,11806461178467179749408),(420,76171477306278366437384364),(436,623996742056138868812214173756),(438,76171477301731878138028065),(440,1053955575052951699),(445,74962034455346687356141628),(452,842273196212314227),(453,11476983951),(455,14228791503),(458,16174973137),(460,16711885004),(462,1121528812595175628),(464,136354878374003),(469,16443400306),(474,134702188298408),(476,134704335569011),(481,15436898419),(487,16980263066),(496,1486230763086635018),(502,15503532199),(503,129206710657163),(513,9335169523761758765171),(515,111611974221965),(519,15906480243),(520,11342585991),(523,413),(529,102815948292238),(531,12953542829),(535,101709188136992),(536,432),(538,113813010727054),(541,69520835551174243125567510),(542,98968060395688),(544,3547423),(548,119311106113690),(549,416),(550,132505379938449),(560,424),(563,129208052883629),(564,14228791441),(570,132505916866772),(572,8634004052691502841971),(575,2147696662),(576,8634067134976150306931),(583,14832771279),(585,132506990575761),(597,111063224967282),(605,9335169523761758806131),(623,9334894774494520754291),(633,113813145264281),(634,517972787932479526),(644,9150512907648506642489),(647,15705358563),(649,10537345169),(650,98967590625448),(655,1810632),(660,842273747042107549),(661,16174522521),(662,75264192555660301204463731),(665,126456052400296),(666,32989308665882),(670,12282306727),(671,10738704538),(681,35738154827808),(682,13893214323),(683,517972787932512298),(693,1080992019110232232),(695,1117024664621293736),(727,72544293987523164351414387),(728,2039922),(729,1441187618846343197),(740,6899902032168378056819),(753,8338874180054748971122),(755,9335174030111171772494),(757,111061010366579),(758,927841588460388378),(759,508942496047562769),(761,35738154893344),(762,132505379897513),(767,869297544567668850),(774,950359589014364275),(778,1253521),(781,12550668445),(787,517973337956999210),(788,70730646877534465519370282),(799,188024609194009),(803,100065758937114),(806,594266229594006014790428229686),(811,120960776306895),(817,8633940996796946661425),(821,16712081568),(847,3514655),(848,3547451),(849,9335043393282626437235),(857,1359887),(862,626472621396740794924316057715),(874,8670811972445465002098),(902,3547457),(909,12212194965348715659298),(917,130305953980587),(929,157234122432537),(935,12550774955),(942,3416427),(943,3481963),(953,3416435),(972,103366643785875),(980,129205234262170),(985,927847086018904097),(986,121508920950817),(1025,102816485294234),(1028,819735405792378934),(1050,9150666030035837517881),(1058,131953946189936),(1146,3481959),(1159,113812742217870),(1197,11342561415),(1198,3416445),(1215,106114214789273),(1225,13893066891),(1234,1040445877024571527),(1238,1053957775351300234),(1241,102816753819802),(1242,129207784521915),(1245,9150639008432972570679),(1258,1139543212648317098),(1268,120960373448851),(1277,75263786704774878870053000),(1279,128108541165738),(1310,120960037953681),(1314,15436734669),(1326,85772108693537),(1329,126456051843095),(1345,3514711),(1356,157233854021658),(1364,188022394601527),(1365,9731956871),(1372,1049465169229701254),(1374,103366643761299),(1377,1288072926284955665),(1379,544755278406032920444406988938),(1380,869297544366366874),(1414,106115422748829),(1416,11806479192865622130720),(1425,1288072926284922897),(1434,11806479192865622065184),(1446,1139516821147566234),(1459,936862531678470280),(1463,13892706439),(1464,134705946730703),(1473,12618608887593540714578),(1474,157233854021646),(1499,129207784562858),(1513,76471457997153916479946886),(1515,15772115115),(1533,1035941176878358592),(1536,105563586428961),(1546,8634112154473641828406),(1547,1121502422638174368),(1550,1053969871657287846),(1552,136902151053472),(1566,16175128777),(1578,1116992773347287094),(1584,203417369329699),(1587,1135044011470176425),(1595,1080994218401956011),(1607,139104395960509),(1614,1135033563760001095),(1633,11409776786),(1642,124806650757288),(1649,136902151209129),(1657,16175136975),(1659,1058472370229600456),(1662,12953395353),(1666,1139513522210095258),(1670,12215058455),(1675,1135037413930401981),(1693,9298244509317503516844),(1696,129758144512187),(1759,12618608893642466050130),(1760,76169411027718040785748122),(1761,15772115086),(1763,114852565058373786924490781),(1771,13356005721448724906026),(1778,9298240005716868702286),(1783,1135039612953886909),(1791,15503540393),(1792,96723216019005593306497079),(1793,1053957225595887754),(1798,15637749902),(1819,702604427185627164),(1822,1134986279256711183),(1823,842273747645841542),(1827,105563586494497),(1845,61149356094497314178053301911675215926),(1846,13893034119),(1851,1392782),(1852,1392655),(1853,1392806),(1856,13892722831),(1859,113811735674913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x401e863500e5 0x173432c40398072 0xe4c5b882af19ee 0x16240db839d1622) (w 0xfa45db858103e2 0x3d42f38863064a 0x213401c80070826 0xcc1e18013109e)) (q (w 0x4c00385b10002 0xf600980070c5a 0x16441f0824d0e35 0x7043138579060a) (w 0x10c0f885328087 0x2cd419281db18ce 0x218c0f086a10eba 0x10c422580150e06))) (q (q (w 0xcc60a8417033a 0x2154403884d109e 0x1c000885910b6 0x24c3d685b10026) (w 0x4c01c8413000e 0x18bc02d803d0002 0x391a003c05301b2 0x5ac17881cb002e)) (q (w 0x23d4282801a802b 0xfc09385b30646 0x105c3f484610e06 0x201c42a804510b2) (w 0x4009884f109a 0x217200bc0d90c5e 0x5c06c80010c5e 0x6e30a8d0c802f)))) (q (q (q (w 0x364316801701e5 0x400c8072802f 0x213a00bc0170073 0xf600080130c5e) (w 0x76c13a8ac30489 0x154c29a8441042a 0xc8c21880570be6 0x215442987e9024e)) (q (w 0x1c000884d100e 0x18bc01fc0170b6e 0x36401e80170a56 0x1fb407887b0802f) (w 0x110407587431646 0x21e443280d90862 0x4c00380170f9e 0x4022803e800f))) (q (q (w 0x601c8019000e 0x23144668c9d09e9 0x4e17c8000800f 0x200bc4bd0d45) (w 0x2dbc0d040198052 0xfa473b84ab136a 0xf0c0008bd71326 0xa600083e9136a)) (q (w 0x5e00080170b91 0x2af406a867113d1 0x10d200bc001002e 0x2a645c2812100f6) (w 0x155c04c83db10c6 0xf673c8b848073 0xc6c1c4860d1359 0x10d201fc0011006))))) (q (q (q (q (w 0x162c03d857707b6 0xe442c88c5170a 0x11843af84310882 0x22fc08485ea8073) (w 0x4cc01c800100aa 0x2021c00103e2 0xd0c000404584c2 0x1261a68000808f)) (q (w 0x2025c34b0001 0x894000404f97ae 0x14e09b800080a3 0x202ac1350001) (w 0xc4c00040578266 0x17e1a3800080b7 0x2032c3190001 0xc6c0004067862e))) (q (q (w 0x1ae3a7800080d3 0x2038c2050001 0x994000407d868a 0x23e1a880008113) (w 0x2049c34f0001 0x26cc00040978622 0x2864f48000813f 0x202ec05d0001)) (q (w 0x2d3400040ad8712 0x30e21180008163 0x2065c3ef0001 0x3414000405980b2) (w 0x3463cc8000819f 0x83a06cc20b0001 0x1bc00040db8026 0x3765e9800080df)))) (q (q (q (w 0x2072cdc10001 0x1ea400040e984ce 0x3b6170800081d7 0x2077c3710001) (w 0x2b2400040f38a52 0x21e043800081eb 0x207cc8450001 0x23400040fb9a82)) (q (w 0x4062138000811b 0x2081c2a90001 0x172400041098b5e 0x4562f18000821f) (w 0x208bc4df0001 0x17fc00041198c36 0x2d605a8000823b 0x208fc6d50001))) (q (q (w 0x2f400040b98172 0x48e60b8000817b 0x2092c8030001 0xb34000401d803a) (w 0x4a65868000824f 0x2095c1cd0001 0x1d4000412f8366 0x306060800080eb)) (q (w 0x2099ce3f0001 0x80c00041359b86 0x4e00980ba8003 0x213c42e85ef0f59) (w 0x14416d81148177 0x375c46c4051824e 0x3dc00941159196 0x234446988351532)))))) (q (q (q (q (q (w 0x208c4568883117e 0x4e218844110ba 0xe0209bcb6f1ced 0x1c423c4097812e) (w 0x137404380bc8273 0x2842ea844d0152 0x4d4087809b01aa 0x34c2028480810f)) (q (w 0x342b38c8f0ba2 0x2a603385b1019e 0x1594249840f0209 0x14633808d032e) (w 0x26b406a84630152 0x4ac2d880ad08f2 0xe9416a80c4811b 0x298c42d88531012))) (q (q (w 0x11042f6847f1532 0xf0c06040a98862 0x39ea05ec0e91cf6 0x14f415640c18206) (w 0x22407781850692 0x26443140d388f2 0x4dc0cf410390b2 0x2ea09bc05d00d2)) (q (w 0x1ec740816301ee 0x4f66f286288277 0x16c400c83c30171 0x21402c837c827f) (w 0x23c068408598ce 0x24c28a408f801a 0x131a025c0f30096 0x202068c4d70d7a)))) (q (q (q (w 0xec4214408192b6 0x1312079c38f020a 0x3ca0a0c4d305ae 0x143c0288a4516de) (w 0x50404a8029026e 0x32c1278076826f 0x47c0138e7a80ef 0x9e027813500ee)) (q (w 0x1a2028c07100a1 0x143c028807785d6 0x39da065c3a1004e 0x32c264806180c2) (w 0x14402e8069033e 0x1761d080270a1e 0x57c24d8a831705 0x131c1f8840109ee))) (q (q (w 0x32e4d6845909ae 0x13da040c11d0101 0x380208fc4c71c06 0xec62a81fd0c7e) (w 0x126c20b87030056 0x27c0af8a831706 0x136428f80e101ca 0x2a0c5c1849b023e)) (q (w 0x14033831d02be 0xc06589ad08b2 0x1ac0408137004e 0x26b417583a100ba) (w 0x4dc013805d0006 0x63405a402b8742 0x298c735884e8077 0x1d9c0098167170a))))) (q (q (q (q (w 0x4e0af869f082e 0x4c1ca8d3b08e9 0x2e0c24d81110076 0x1ec00e8aab00c6) (w 0x26b422c81410056 0x17400180cb00d6 0x1dc1d08137004e 0x9c02e8003135a)) (q (w 0x33ca001c3a1026e 0x40c42e401393fe 0x86010802b90b6 0x1eec3dc80990f6d) (w 0xf7c086403b9c7a 0x216c326886280bb 0x27428a407790c2 0x3cc16b8213040e))) (q (q (w 0x154522812716de 0xa402d806b0a1e 0xa02dc0030742 0x36202dc05b01b2) (w 0x6c23f4081809e 0x16c00dc1210bda 0x36401340038006 0x52013c04f0742)) (q (w 0x25fc52e40158032 0xe8409b405b8a2a 0x15c2798a5c8133 0x2d60b58079148a) (w 0x2d4065c0570115 0x13fa04cc0030132 0x2d60b5813101be 0x460b580110299)))) (q (q (q (w 0x14544bf841114b9 0x1f4094811d00a2 0x10206fc16b0702 0x10f44bf8a5d08d2) (w 0xcf426a80df00d2 0x1f4094811d0282 0x106287816b0702 0x2c289849b0875)) (q (w 0x42c01184fa8017 0x3dc00587b30f6a 0x2e045807302d6 0x9c04c80030082) (w 0x5ac04b40238742 0x3dc73c81e8804f 0xc013812100e6 0xc04c800b0046))) (q (q (w 0x27fc00980868007 0x4fc23380ed0162 0x282005c003009e 0x49c296822108f6) (w 0xde404e8e0d0cb2 0x6400f8059008e 0x3cc1c9856a8027 0xa0402281a90cb2)) (q (w 0x338c0338515076a 0xe640b1807b0026 0x7c1798a45005e 0x308428a401380d6) (w 0xea011c06b0246 0x63c07b81631646 0x214015813d0046 0x4c0af869f0032))))))) (q (q (q (q (q (q (w 0x2c00181f100d6 0x2ae42964013815a 0x18341bc84c51cf6 0x1a4032801f000a) (w 0x4c01f810f024a 0xc2d8800b0006 0x7c0c686468017 0x6c00581210006)) (q (w 0x5c05c400b8016 0x13c076858701f6 0xd426b86568027 0x46c0f6856a802f) (w 0x3c1dc847d0cb2 0x3cc1c984d3098a 0xb9c5228399024e 0x198c0b0401f80d6))) (q (q (w 0x2401c87f9119a 0x10d41ed8025003e 0x7c40158b8500f6 0xe6400b815f0d3e) (w 0x2941e18013148a 0xc7405d401f8c2a 0x1a7c00f8065007a 0x44c3ae861502be)) (q (w 0x2d9a00fc0030016 0x13dc203851f079a 0xe6422280f1121e 0x8e0618435148a) (w 0x198c3ec82b704f1 0x8c0c88043118e 0x7c41ed802b004a 0x59c03d8e77086a)))) (q (q (q (w 0x1a7c00581130eba 0x39c218870d02be 0x4c5228399002e 0xc00f8d0d0786) (w 0x36c6e388bc803f 0x245fd8c9d074a 0x59c23c8499016e 0x1a7c4ae80f708fe)) (q (w 0x2c089877318c2 0x135c09e802b0996 0x36fc08f803f03e2 0x57c54189ad08b2) (w 0x7c1e18013015a 0x4e01780028017 0x3b44ea89ff010d 0x4c09583c3009e))) (q (q (w 0xc0058013011a 0x4840f880208017 0x29141cc80170016 0x15466180030052) (w 0x4e005801b0016 0x4c040802f0151 0x2c090805500a6 0x2e00185b10006)) (q (w 0x114405a89fb14b9 0x147c26980b907a6 0x13fc27d848f09ae 0x4e0b581190cd6) (w 0x147c7238a3d14b9 0x4c25884b50732 0x2c1e1816b0232 0xe00185b10006))))) (q (q (q (q (w 0x2e040804f017a 0x3c1b4842f0559 0x12c097853d0c5e 0x1bc18e80af01ba) (w 0x80473680950266 0x118c201400f8006 0x13da009c4d7079e 0x10d421480910792)) (q (w 0x118c1c5838f020a 0x49c52280d7055a 0x27c04a813300d2 0xc736806f051a) (w 0xaac3598166802f 0x394001801701c6 0x291463b80af0026 0x1a4093815f0d3e))) (q (q (w 0x80473680950266 0x3e005800f0006 0x3c0b5853f1d0d 0x17d2007c0030c5e) (w 0xf3c024808f08c6 0x7e68b85d2802f 0x1a45228127002e 0x39b404a806f0266)) (q (w 0x2c00784430006 0x19cc25d83aa801f 0x135c263811f0e56 0x1ee200bc071135a) (w 0x185416787c10106 0x12dc08f4021820e 0x371c1bd40238a3e 0xe4424084cb000e)))) (q (q (q (w 0x75c13980210046 0x6e429e804b0a2a 0x76c11c8243055a 0xa442f98553055e) (w 0x1ac20b878f01f2 0x49c23180ef0266 0xc741b48071135a 0x5c00180af00de)) (q (w 0x22a003c50f00a2 0x2bc003816b0232 0x1e005800f0006 0x1c00284790401) (w 0x2c007800300e2 0x17ac0308478800f 0x1c07480690112 0x18bc001800b001e))) (q (q (w 0x3c00b40078006 0x34c10040178016 0x5c038806b0006 0x304005800f000e) (w 0x1e001862f0006 0x49c16980cb0165 0x1c09080af00aa 0x364001815f0d3e)) (q (w 0x51c5c24003800e 0x6402380770a2a 0x5ea003c31d00d6 0x11c27985151a1a) (w 0xc03580670aaa 0xae41ed81148017 0x4ec2f9875f086a 0xc741b4807708c2)))))) (q (q (q (q (q (w 0x42400980ed00ce 0x2c00480ed0aaa 0x11c02d400b83e2 0x5ac035806701ea) (w 0x2b1a007c16b00f2 0x4bc23180c900fe 0x38da009c00309b2 0xc741b4801302e2)) (q (w 0x3b420980670aaa 0x2c007801502d6 0x3f42a2400b80e2 0x4b41d98b6f0852) (w 0x9240058127001f 0xc18a80ed0006 0x4e07681390017 0x1a7c03380070005))) (q (q (w 0x1f7a003c0ed02be 0x5b43ec87e10106 0x17c28a81d719fa 0x1ac076831d008e) (w 0x6400382f700ce 0x16009800500e2 0x1c44d6846301a1 0x13402e400781da)) (q (w 0x8e445a882b022a 0xcfc28489bb0562 0x1dc01885f30aa6 0x7c418e800706d2) (w 0x10c4386815f0d3e 0x3b400584610ebe 0x4c0048005016e 0xc54002806d00ce)))) (q (q (q (w 0x3072002c0690006 0x2dbc4d281ad0ade 0x49c137812d0766 0x3072003c04f0006) (w 0x1312004c3af0ac6 0x35402780090a3e 0x1ac022851507da 0x1e0018005000e)) (q (w 0x28c027807108f2 0x13c0028071000e 0x260278138800f 0x1e00180070629) (w 0x49408781010019 0x2e00380031bfe 0x4940018dff011d 0x39ea009c007021e))) (q (q (w 0x1c00980b90a82 0x49421e40138006 0xcfc03b4015822e 0x39dc18e801d005a) (w 0x2c002801500ca 0x4c218870d000e 0x4e00380031bfe 0x3474080931801)) (q (w 0x1940928e77021e 0x5e00380130016 0x391c05384b30891 0x183406380cd0002) (w 0x43c04d814919aa 0x4d407580b9024a 0x24c1b64001802a 0xc74006801d005a))))) (q (q (q (q (w 0x1940928e77021e 0x1400a80170002 0x37fc009800b000e 0xc18a80070006) (w 0x2dbc07f85448003 0x7a002c12d0766 0x402784430aaa 0x2ac28a80cf00ce)) (q (w 0x402782490006 0x14093804500d6 0x400180ab0a2a 0x1e027824900d6) (w 0x126c01980631551 0x118c61e851f08ea 0xc4d684590012 0x13c00380710002))) (q (q (w 0x5ac03a8010800f 0x2e00a80688013 0x10f405f85a30481 0x46ff80ed024a) (w 0x37ba006c0070006 0x37fc0058065006e 0x3400380030002 0x49a000c003062a)) (q (w 0x4001800f00aa 0x400d804f0492 0x15c013808a800f 0x17b2003c001000e) (w 0x49c0968005018a 0x4090800300aa 0x1c004804f0492 0x160018315009e)))) (q (w 0x18d400280d90001 0x1862d0006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h23 h31 h43 h55 h59 h61 h79 h88 h95 h97 h107 h109 h112 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,(R u98 Z1932 98),Z2969⟩,⟨⟨(R u15 Z305 15),Z4074,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1316 82),(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨(R (R Z561 u79 79) u107 107),Z1464,(R (R u112 Z2487 112) u128 128),Z3613⟩,⟨Z815,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨Z113,Z4008,Z113,Z113⟩,(R u82 Z1109 82),Z1991,Z3012⟩,⟨⟨Z380,Z4112,Z380,Z380⟩,(R u123 Z1371 123),(R u43 Z2231 43),Z3339⟩,⟨Z618,Z1502,(R u98 (R u82 Z2583 82) 98),Z3683⟩,⟨(R u82 (R u65 Z866 65) 82),(R u43 Z1751 43),Z2782,Z3885⟩⟩,⟨⟨⟨Z186,(R Z4028 u23 23),Z186,Z186⟩,Z1201,Z2044,Z3091⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1407,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3488⟩,⟨Z705,Z1525,(R u123 Z2635 123),Z3763⟩,⟨(R Z940 u23 23),(R u34 Z1810 34),Z2878,Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1267,(R u109 Z2096 109),Z3195⟩,⟨(R Z510 u66 66),Z1429,(R u109 Z2364 109),Z3559⟩,⟨(R (R u15 Z746 15) u47 47),Z1547,Z2680,Z3813⟩,⟨(R u18 Z985 18),(R Z1874 u45 45),Z2932,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,(R u98 Z1942 98),Z2978⟩,⟨⟨(R u15 Z318 15),Z4078,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1325 82),(R u98 Z2163 98),(R u63 Z3273 63)⟩,⟨Z575,(R (R Z1471 u31 31) u61 61),Z2512,Z3617⟩,⟨(R u112 Z819 112),(R u34 (R u1 Z1668 1) 34),Z2753,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1126 u88 88),(R (R Z2009 u111 111) u119 119),Z3017⟩,⟨⟨Z388,Z4143,Z388,Z388⟩,(R u123 Z1382 123),Z2243,Z3395⟩,⟨(R u15 Z630 15),Z1507,Z2597,Z3699⟩,⟨(R u82 Z903 82),Z1765,Z2793,Z3899⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4032 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,(R u112 Z2051 112),(R Z3095 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1413,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3495⟩,⟨Z715,Z1530,Z2652,Z3774⟩,⟨Z960,(R u98 Z1827 98),(R Z2884 u55 55),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z249,Z4057,Z249,Z249⟩,Z1280,Z2117,(R Z3200 u61 61)⟩,⟨(R u15 Z518 15),Z1437,(R u112 Z2369 112),Z3575⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1606,Z2692,Z3828⟩,⟨(R u82 Z1010 82),(R u109 Z1892 109),(R (R Z2938 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z3988,Z88,Z88⟩,Z1074,(R u98 Z1950 98),Z2992⟩,⟨⟨Z333,Z4097,Z333,Z333⟩,Z1341,(R u43 Z2185 43),Z3321⟩,⟨Z607,Z1481,(R Z2538 u97 97),Z3632⟩,⟨(R Z824 u79 79),(R u98 Z1735 98),Z2761,Z3874⟩⟩,⟨⟨⟨Z146,Z4016,Z146,Z146⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2015,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R Z403 u88 88),Z4147,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1395,(R u112 Z2266 112),Z3439⟩,⟨(R u109 Z653 109),Z1512,(R (R Z2616 u55 55) u59 59),Z3719⟩,⟨(R u82 Z910 82),Z1779,Z2802,Z3903⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1248,(R u112 Z2055 112),(R u123 Z3105 123)⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1420,(R (R Z2351 u45 45) u48 48),Z3503⟩,⟨Z720,Z1535,Z2656,Z3791⟩,⟨Z970,(R u98 Z1837 98),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨Z288,Z4061,Z288,Z288⟩,Z1286,(R u34 Z2128 34),Z3223⟩,⟨(R u43 (R u15 Z525 15) 43),Z1441,(R u112 Z2474 112),Z3581⟩,⟨(R u15 Z780 15),(R Z1628 u31 31),Z2700,Z3833⟩,⟨Z1023,(R Z1901 u97 97),Z2948,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R (R Z1982 u47 47) u55 55),Z3003⟩,⟨⟨(R Z347 u79 79),Z4108,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3328⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3649⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2776,Z3881⟩⟩,⟨⟨⟨Z173,(R Z4020 u23 23),Z173,Z173⟩,Z1197,Z2040,Z3071⟩,⟨⟨(R u1 Z411 1),Z4151,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1401,(R u109 Z2307 109),Z3463⟩,⟨(R Z665 u79 79),Z1516,(R u123 Z2628 123),Z3726⟩,⟨Z917,Z1799,Z2872,Z3913⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1259,Z2064,(R Z3123 u128 128)⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,Z1425,(R u112 (R u109 Z2359 109) 112),Z3524⟩,⟨(R u15 Z726 15),Z1540,Z2671,Z3799⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),Z2912,Z3935⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4067,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u43 Z532 43),Z1447,(R u112 (R Z2483 u111 111) 112),Z3595⟩,⟨Z788,Z1644,(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨(R Z1046 u23 23),(R u34 Z1911 34),(R Z2963 u125 125),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3981 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,(R u98 Z1936 98),Z2971⟩,⟨⟨Z307,Z4075,Z307,Z307⟩,(R u82 Z1319 82),(R u98 Z2158 98),(R u63 Z3268 63)⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1468 u31 31),Z2488,Z3614⟩,⟨(R u112 Z816 112),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4009,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),Z1997,Z3013⟩,⟨⟨Z381,Z4113,Z381,Z381⟩,Z1375,(R u43 Z2232 43),Z3341⟩,⟨(R u15 Z619 15),Z1503,(R u98 (R u82 Z2586 82) 98),Z3684⟩,⟨(R u18 (R Z900 u2 2) 18),(R u43 Z1754 43),Z2783,Z3886⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4029 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1202,(R u112 Z2045 112),(R Z3092 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1410,(R (R u109 Z2324 109) u111 111),Z3489⟩,⟨Z709,Z1527,(R u123 Z2640 123),Z3765⟩,⟨Z948,(R u34 Z1811 34),(R Z2880 u55 55),Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4049,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1268,(R u109 Z2097 109),Z3197⟩,⟨Z512,Z1432,(R u109 Z2365 109),Z3560⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1548,Z2683,Z3817⟩,⟨(R u82 Z998 82),(R u109 Z1880 109),(R (R Z2933 u59 59) u61 61),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3985,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,(R u98 Z1943 98),Z2989⟩,⟨⟨Z329,Z4088,Z329,Z329⟩,(R u82 Z1329 82),Z2166,Z3317⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),Z2513,Z3618⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1669 1) 34),Z2755,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z392,Z4144,Z392,Z392⟩,(R u123 Z1387 123),(R Z2249 u48 48),Z3432⟩,⟨(R u15 Z632 15),Z1508,Z2604,Z3706⟩,⟨(R u82 Z906 82),(R u43 Z1766 43),Z2794,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4033 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1239,(R u112 Z2052 112),(R Z3096 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1414,Z2329,Z3496⟩,⟨Z716,Z1532,Z2653,Z3786⟩,⟨Z961,(R u98 Z1828 98),Z2885,Z3923⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,Z1282,(R u34 Z2119 34),(R Z3201 u61 61)⟩,⟨(R u43 (R u15 Z519 15) 43),Z1438,(R u112 Z2370 112),Z3577⟩,⟨Z777,Z1617,Z2696,Z3829⟩,⟨(R u82 Z1011 82),(R u109 Z1893 109),(R u123 Z2940 123),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3993,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z1958,Z2997⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,Z1343,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3324⟩,⟨Z611,Z1490,(R Z2539 u97 97),Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2762,Z3875⟩⟩,⟨⟨⟨Z158,(R Z4017 u23 23),Z158,Z158⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2017,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R Z404 u88 88),Z4148,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1398,(R u112 Z2267 112),Z3445⟩,⟨(R u109 Z654 109),Z1513,(R (R Z2619 u55 55) u59 59),Z3721⟩,⟨(R u82 Z912 82),Z1791,Z2804,Z3906⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1251,Z2056,(R u123 Z3106 123)⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1421,(R u112 (R u109 Z2356 109) 112),Z3505⟩,⟨Z722,Z1536,Z2664,Z3793⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨Z293,Z4062,Z293,Z293⟩,Z1288,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z529 15),Z1442,(R u112 Z2476 112),Z3582⟩,⟨(R u15 Z782 15),(R Z1629 u31 31),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨Z1032,Z1905,(R u123 Z2952 123),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),(R (R Z1983 u47 47) u55 55),Z3004⟩,⟨⟨(R Z348 u79 79),Z4109,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1364 u31 31) u59 59),Z2223,Z3333⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3665⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2778,Z3882⟩⟩,⟨⟨⟨Z176,(R Z4022 u23 23),Z176,Z176⟩,Z1198,Z2041,Z3085⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1403,(R u109 Z2309 109),Z3464⟩,⟨Z671,Z1519,(R u123 Z2629 123),Z3745⟩,⟨Z926,(R u34 Z1800 34),Z2875,Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4045,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1260,(R u43 Z2067 43),Z3177⟩,⟨Z491,Z1426,(R u109 Z2361 109),Z3525⟩,⟨(R u15 Z729 15),Z1541,Z2673,Z3800⟩,⟨(R u18 Z981 18),Z1852,Z2920,Z3936⟩⟩,⟨⟨⟨Z300,Z4071,Z300,Z300⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨Z541,Z1452,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3596⟩,⟨Z789,(R (R Z1653 u88 88) u95 95),Z2732,Z3848⟩,⟨Z1051,(R u34 Z1916 34),Z2965,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,(R u98 Z1937 98),Z2972⟩,⟨⟨(R u15 Z309 15),Z4076,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1322 82),(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1469 u31 31) u61 61),Z2499,Z3615⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z3015⟩,⟨⟨Z383,Z4141,Z383,Z383⟩,(R u123 Z1376 123),(R u43 Z2233 43),Z3343⟩,⟨(R u15 Z620 15),Z1504,(R u98 (R u82 Z2587 82) 98),Z3686⟩,⟨(R u82 Z901 82),(R u43 Z1763 43),Z2787,Z3895⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4030 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1205 u23 23),(R u112 Z2046 112),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1411,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3491⟩,⟨Z712,Z1528,(R Z2643 u119 119),Z3771⟩,⟨Z949,(R u34 Z1813 34),(R Z2881 u55 55),Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1273,(R u109 Z2109 109),(R Z3198 u61 61)⟩,⟨(R u15 Z513 15),Z1433,(R u112 Z2367 112),Z3572⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1551,Z2690,Z3823⟩,⟨(R u82 Z999 82),Z1881,(R (R Z2934 u59 59) u61 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1071,(R u98 Z1944 98),Z2990⟩,⟨⟨Z330,Z4091,Z330,Z330⟩,(R u82 Z1331 82),(R u43 Z2172 43),Z3318⟩,⟨Z590,Z1478,Z2525,Z3619⟩,⟨(R u112 Z822 112),(R u34 Z1719 34),Z2756,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1176 u88 88) u95 95),Z2011,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z400 u88 88),Z4145,(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1388 u95 95),(R u112 Z2261 112),Z3434⟩,⟨(R Z643 u45 45),Z1509,Z2610,Z3716⟩,⟨(R u82 Z907 82),Z1769,Z2799,Z3901⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1242,Z2053,(R u123 Z3100 123)⟩,⟨⟨(R u65 Z446 65),Z4161,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1415,Z2348,Z3498⟩,⟨Z717,Z1533,Z2654,Z3787⟩,⟨Z962,(R u98 Z1829 98),Z2897,Z3924⟩⟩,⟨⟨⟨Z275,Z4059,Z275,Z275⟩,Z1283,(R u34 Z2122 34),Z3221⟩,⟨(R u43 Z522 43),Z1439,(R u112 Z2371 112),Z3578⟩,⟨(R u15 Z778 15),Z1618,Z2697,Z3830⟩,⟨(R u82 Z1012 82),Z1894,(R u123 Z2941 123),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3994,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),Z1971,Z2998⟩,⟨⟨Z342,Z4101,Z342,Z342⟩,Z1344,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3325⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),Z2541,Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2767,Z3876⟩⟩,⟨⟨⟨Z159,(R Z4018 u23 23),Z159,Z159⟩,(R (R Z1181 u95 95) u119 119),Z2021,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R Z405 u88 88),Z4149,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1399,(R u112 Z2268 112),Z3460⟩,⟨(R u109 Z663 109),Z1514,(R (R Z2620 u55 55) u59 59),Z3722⟩,⟨(R u82 Z914 82),(R (R Z1794 u97 97) u107 107),Z2805,Z3911⟩⟩,⟨⟨⟨Z218,Z4042,Z218,Z218⟩,Z1254,(R u112 Z2057 112),Z3111⟩,⟨⟨(R u65 Z452 65),Z4165,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1423,(R u112 (R u109 Z2357 109) 112),Z3517⟩,⟨Z723,Z1538,Z2665,Z3794⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4063,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1290 18),(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1444,(R u112 Z2479 112),Z3589⟩,⟨(R u15 Z783 15),(R Z1630 u31 31),(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨Z1043,(R u34 Z1906 34),(R u123 Z2953 123),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R (R Z1984 u47 47) u55 55),Z3007⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,(R (R Z1366 u31 31) u59 59),(R u43 Z2226 43),Z3335⟩,⟨Z616,Z1500,(R u34 (R u18 Z2561 18) 34),Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2779,Z3883⟩⟩,⟨⟨⟨Z184,(R Z4026 u23 23),Z184,Z184⟩,Z1199,(R u112 Z2042 112),Z3087⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1404,(R u109 Z2311 109),Z3465⟩,⟨Z677,Z1520,Z2630,Z3749⟩,⟨Z937,(R u34 Z1801 34),Z2876,Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1262,(R u43 Z2080 43),Z3188⟩,⟨Z495,Z1427,(R u109 Z2362 109),Z3546⟩,⟨(R u15 Z735 15),Z1542,Z2678,Z3803⟩,⟨(R u18 Z982 18),Z1855,Z2921,Z3937⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4072,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u18 Z1303 18),(R u98 Z2152 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z546,Z1453,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3602⟩,⟨Z791,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2733,Z3849⟩,⟨Z1052,(R u34 Z1917 34),Z2966,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,(R u98 Z1938 98),Z2977⟩,⟨⟨(R u15 Z315 15),Z4077,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1323 82),(R u98 Z2161 98),(R u63 Z3271 63)⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2511,Z3616⟩,⟨(R u112 Z818 112),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),Z3016⟩,⟨⟨Z384,Z4142,Z384,Z384⟩,Z1381,Z2239,Z3366⟩,⟨(R u15 Z621 15),Z1506,Z2594,Z3688⟩,⟨(R u82 Z902 82),(R u43 Z1764 43),Z2788,Z3896⟩⟩,⟨⟨⟨Z194,(R Z4031 u23 23),Z194,Z194⟩,Z1235,Z2047,(R Z3094 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1412,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3493⟩,⟨Z713,Z1529,Z2647,Z3773⟩,⟨Z950,(R u98 Z1826 98),(R Z2883 u55 55),Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4053,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1274,(R (R Z2114 u97 97) u107 107),(R Z3199 u61 61)⟩,⟨(R u15 Z517 15),Z1436,(R u112 Z2368 112),Z3574⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1552,Z2691,Z3826⟩,⟨(R u82 Z1000 82),(R u109 Z1886 109),(R (R Z2935 u59 59) u61 61),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3987,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1072,(R u98 Z1948 98),Z2991⟩,⟨⟨Z332,Z4095,Z332,Z332⟩,(R u82 Z1332 82),(R u43 Z2179 43),Z3319⟩,⟨Z599,Z1479,(R Z2537 u97 97),Z3620⟩,⟨(R u112 Z823 112),(R u34 (R Z1729 u2 2) 34),Z2757,Z3873⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2014,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R Z402 u88 88),Z4146,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1394,(R u112 Z2262 112),Z3437⟩,⟨(R u109 Z651 109),Z1510,(R (R Z2615 u55 55) u59 59),Z3718⟩,⟨(R u82 Z909 82),Z1778,Z2800,Z3902⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4035,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1247,(R u112 Z2054 112),(R u123 Z3101 123)⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1418,Z2349,Z3500⟩,⟨Z719,Z1534,Z2655,Z3789⟩,⟨Z967,(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z3925⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,Z1285,(R u34 Z2125 34),Z3222⟩,⟨(R u15 Z524 15),Z1440,(R u112 Z2472 112),Z3579⟩,⟨(R u15 Z779 15),Z1623,Z2699,Z3832⟩,⟨(R Z1021 u88 88),(R u109 Z1898 109),(R u123 Z2942 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4002,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R (R Z1979 u47 47) u55 55),Z3001⟩,⟨⟨Z345,Z4107,Z345,Z345⟩,Z1355,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3327⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2768,Z3880⟩⟩,⟨⟨⟨Z172,(R Z4019 u23 23),Z172,Z172⟩,Z1196,(R u112 Z2039 112),(R u123 (R Z3068 u107 107) 123)⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,Z1400,(R Z2273 u107 107),Z3462⟩,⟨(R u109 Z664 109),Z1515,Z2624,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1796 u97 97) u107 107),Z2859,Z3912⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4043,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1256,Z2060,Z3112⟩,⟨⟨Z455,Z4166,Z455,Z455⟩,Z1424,(R u112 (R u109 Z2358 109) 112),Z3521⟩,⟨(R u15 Z725 15),Z1539,Z2670,Z3797⟩,⟨(R u18 Z973 18),(R u98 Z1840 98),(R (R Z2911 u88 88) u128 128),Z3934⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4064,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1446,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3591⟩,⟨(R u15 Z785 15),(R Z1631 u31 31),(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨(R Z1044 u23 23),(R u34 Z1910 34),(R u123 Z2954 123),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1107 82),Z1988,Z3010⟩,⟨⟨Z377,Z4111,Z377,Z377⟩,(R (R Z1367 u31 31) u59 59),(R u43 Z2227 43),Z3337⟩,⟨Z617,Z1501,(R u98 (R u82 Z2577 82) 98),Z3682⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2781,Z3884⟩⟩,⟨⟨⟨Z185,(R Z4027 u23 23),Z185,Z185⟩,Z1200,Z2043,Z3090⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1406,(R u109 Z2320 109),Z3467⟩,⟨Z700,Z1521,(R u123 Z2634 123),Z3756⟩,⟨(R Z938 u23 23),(R u34 Z1802 34),Z2877,Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1264,(R Z2089 u45 45),Z3194⟩,⟨Z498,Z1428,(R u109 Z2363 109),Z3553⟩,⟨(R (R u15 Z745 15) u31 31),Z1545,Z2679,Z3806⟩,⟨(R u18 Z983 18),Z1868,Z2922,Z3938⟩⟩,⟨⟨⟨Z304,Z4073,Z304,Z304⟩,(R u18 Z1305 18),(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨(R (R Z560 u79 79) u107 107),Z1455,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3604⟩,⟨Z814,(R (R Z1655 u95 95) u128 128),Z2736,Z3854⟩,⟨Z1053,(R u34 Z1922 34),Z2968,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
