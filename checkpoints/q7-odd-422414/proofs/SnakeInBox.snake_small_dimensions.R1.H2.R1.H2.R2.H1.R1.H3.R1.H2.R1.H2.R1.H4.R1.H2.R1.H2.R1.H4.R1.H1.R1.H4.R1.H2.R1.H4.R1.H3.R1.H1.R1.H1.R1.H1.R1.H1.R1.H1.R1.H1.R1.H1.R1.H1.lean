import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1884262) (lf 90119) (lf 90119)) (lf 32438747504683) (lf 132506252353681) (lf 139104933028083)) (node (lf 112711552835723) (lf 133603213598867) (lf 66526426882121) (lf 3547567)) (node (lf 14161436819) (lf 68723570810909) (lf 1585320401323098192) (lf 3244363)) (node (lf 10478164998020038557708) (lf 129206375243915) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 10134560903) (lf 113262583201856) (lf 10134560903) (lf 10134560903)) (lf 129205167055019) (lf 117661972979858) (lf 7986896999)) (node (lf 81605370723237347941498886) (lf 12416622741) (lf 136904298930389) (lf 3408159)) (node (lf 10256777027746147745798) (lf 1745101) (lf 194621209362531) (lf 3359067)) (node (lf 157231907782670) (lf 13758980237) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 138552290541646) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 16443482325) (lf 13872496543862660726840)) (node (lf 10035389090457605750792) (lf 136902151184553) (lf 1558296054108602394) (lf 3359023)) (node (lf 119307280490633) (lf 963883583378350214) (lf 128108608643239) (lf 3309923)) (node (lf 1417385) (lf 114912858300559) (lf 1657386792527921200) (lf 1245208))) (node (node (node (lf 9597722763) (lf 138553901154406) (lf 9597722763) (lf 9597722763)) (lf 35737416622121) (lf 12618104419557713690646) (lf 139104597410012)) (node (lf 1543675923) (lf 12550815898) (lf 123709890928797) (lf 3350935)) (node (lf 3959644179) (lf 13490512009) (lf 136904835915945) (lf 3285391)) (node (lf 3288670247) (lf 62128917192777) (lf 134706483716307) (lf 128653330300956)))) (node (node (node (node (lf 1204359) (lf 2031736) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 8855446076609906966672) (lf 139104664576181)) (node (lf 112711552966797) (lf 3825639475) (lf 66526963769417) (lf 3195149)) (node (lf 117108257235091) (lf 35738222010417) (lf 1585320401323098192) (lf 3408207)) (node (lf 121506572230805) (lf 1679437) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 11208351879) (lf 128655746220096) (lf 11208351879) (lf 11208351879)) (lf 1053937981860438154) (lf 6241820755) (lf 2039929)) (node (lf 113809185431687) (lf 1515577) (lf 123709622395033) (lf 3522847)) (node (lf 117657945956498) (lf 56630151028807) (lf 16242229475) (lf 3490139)) (node (lf 106113677893777) (lf 15906611405) (lf 139104396091597) (lf 1179664))) (node (node (node (lf 110512261243017) (lf 133055269191766) (lf 110512261243017) (lf 110512261243017)) (lf 26941189316623) (lf 1761367) (lf 136904835801273)) (node (lf 114908697059465) (lf 1116998273120764072) (lf 1810525) (lf 3522863)) (node (lf 119309428007049) (lf 1646665) (lf 127558852821158) (lf 3457383)) (node (lf 1368103) (lf 936862535504150670) (lf 132506990739664) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 62125695688721) (lf 14564384967) (lf 3129462)) (node (lf 5570224147) (lf 35738222026805) (lf 139103053717661) (lf 3506497)) (node (lf 483355) (lf 15638143177) (lf 132506789159081) (lf 3457393)) (node (lf 3825606697) (lf 132505178595533) (lf 134156727894226) (lf 138548935098396)))) (node (node (node (node (lf 2617319431) (lf 117660227125306) (lf 2617319431) (lf 2617319431)) (lf 10994736881380184383498) (lf 7718215763) (lf 136905641074869)) (node (lf 3154255887) (lf 4094107701) (lf 136903762043093) (lf 3522833)) (node (lf 954862087250813074) (lf 1581240) (lf 15101272273) (lf 3211601)) (node (lf 990879889489084564) (lf 7315529805) (lf 68726792478797) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 138551351017536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 5973385237) (lf 66528440164409)) (node (lf 927820697673220230) (lf 66524816023593) (lf 8265118743802991411352) (lf 3260709)) (node (lf 48932092846103) (lf 56630687883271) (lf 57731273482279) (lf 3408225)) (node (lf 123705863905425) (lf 1695823) (lf 1135039063399416012) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 1360112928808026126) (lf 65426915254295) (lf 136904768684216)) (node (lf 114909770817673) (lf 1531963) (lf 6510321693) (lf 3211577)) (node (lf 7969822186296669536392) (lf 5973352521) (lf 66528037642343) (lf 3309929)) (node (lf 96218610196615) (lf 53331750412361) (lf 132506990739664) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 14430036119) (lf 3227907)) (node (lf 10403094675) (lf 68723570860085) (lf 1135030266232471708) (lf 3195205)) (node (lf 102814874558603) (lf 1663051) (lf 1117020816129196200) (lf 3391859)) (node (lf 12416524455) (lf 132506252353743) (lf 2007157) (lf 128654538260526)))) (node (node (node (node (lf 4764852231) (lf 131953878499386) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 12470512451469814947858) (lf 1135043461982617780)) (node (lf 5301723147) (lf 7852171285) (lf 123709622509721) (lf 3375389)) (node (lf 1677910023) (lf 630857) (lf 1013430876934635680) (lf 3424599)) (node (lf 1812127759) (lf 100344827939109294114947084) (lf 13429734148749316948012) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 128656685744206) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 14832804051) (lf 66527500640313)) (node (lf 1187857) (lf 106115288703129) (lf 6241804315) (lf 3211559)) (node (lf 84122774184073) (lf 127008023060679) (lf 13208400238713586335814) (lf 3514795)) (node (lf 1008911880453062808) (lf 1504246261309063182) (lf 1135039063399170220) (lf 131951059927056))) (node (node (node (lf 5033287691) (lf 128658296356966) (lf 5033287691) (lf 5033287691)) (lf 11745411214) (lf 65426780905495) (lf 1711436585663037500)) (node (lf 936836693155233932) (lf 1414163272302936090) (lf 68725987057749) (lf 3391803)) (node (lf 1946378251) (lf 7047028745) (lf 136905372803303) (lf 3457387)) (node (lf 95668787273862) (lf 53331750412305) (lf 65428660052019) (lf 113260167282716))) (node (node (lf 9887797121270329483274) (lf 1378133375302656018) (lf 66526426882133) (lf 3326211)) (node (lf 12013723795) (lf 68723839311925) (lf 1761487) (lf 3342661)) (node (lf 102264984453258) (lf 5302214667) (lf 1630362445917470762) (lf 3252619)) (node (lf 15637881001) (lf 132505178579089) (lf 68727329415253) (lf 1572928))))) (node (node (node (node (node (lf 155655) (lf 1917034) (lf 155655) (lf 155655)) (lf 58827026571307) (lf 8855446076609906966728) (lf 136905641320661)) (node (lf 95118293082253) (lf 102266662445202) (lf 66526426882073) (lf 3383707)) (node (lf 10182981059645284720658) (lf 68723570745373) (lf 193520556802136) (lf 3342667)) (node (lf 88521223397525) (lf 129206509461643) (lf 129758144512202) (lf 3506553))) (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 133055269986450) (lf 7986896983)) (node (lf 96216999387275) (lf 16443187381) (lf 123709622493337) (lf 3440927)) (node (lf 118207768879251) (lf 14228750536) (lf 194621209395299) (lf 3391835)) (node (lf 88521223381137) (lf 14832771277) (lf 139104127639757) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 129753983303820) (lf 14832803989) (lf 136905641238745)) (node (lf 88520417992845) (lf 136902151184537) (lf 190221686292506) (lf 3408175)) (node (lf 119309428007061) (lf 1035941177416278150) (lf 128108608413863) (lf 3342691)) (node (lf 1482921) (lf 14027448463) (lf 1657386792527724592) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 131957099724906) (lf 10403029131) (lf 10403029131)) (lf 62125695688745) (lf 12618104419007622332438) (lf 16980541676)) (node (lf 1812111379) (lf 12550750362) (lf 139103322218701) (lf 3375425)) (node (lf 221203) (lf 14564335817) (lf 128108608430249) (lf 3375473)) (node (lf 3825541159) (lf 53331750363153) (lf 134706483716275) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 2064508) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 8855446076609906933904) (lf 134706483601589)) (node (lf 918828891648401546) (lf 4094074931) (lf 53332287234073) (lf 3244301)) (node (lf 99516339658901) (lf 175926223011896) (lf 15101305049) (lf 3457359)) (node (lf 121506572181645) (lf 5436448843) (lf 1941613) (lf 3391869))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 1053944578930204810) (lf 7852433491) (lf 66528440393833)) (node (lf 113811198713999) (lf 35737953542169) (lf 136904298930329) (lf 3178789)) (node (lf 117657945956486) (lf 56630687899719) (lf 16242262243) (lf 3539291)) (node (lf 123705863938193) (lf 14832738445) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 136353804124246) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417126) (lf 65426915254355) (lf 136905574121688)) (node (lf 114909770817679) (lf 1116998273120764056) (lf 6510321749) (lf 3162419)) (node (lf 6789122479188201341064) (lf 5436416071) (lf 127558852591782) (lf 3178857)) (node (lf 56628003282983) (lf 1712209) (lf 16175169768) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 35737416605713) (lf 14564384919) (lf 3162371)) (node (lf 3422773267) (lf 35738222026797) (lf 139103053652125) (lf 3522881)) (node (lf 3959644179) (lf 14564270217) (lf 136904835670185) (lf 3482023)) (node (lf 3288670217) (lf 114912858316945) (lf 134156727894194) (lf 1425454)))) (node (node (node (node (lf 4764803079) (lf 123157785346106) (lf 4764803079) (lf 4764803079)) (lf 102816082665643) (lf 7718232147) (lf 139104664330421)) (node (lf 5301739535) (lf 7852204085) (lf 119311441764505) (lf 3227925)) (node (lf 954862087519248530) (lf 12953518240) (lf 15101272225) (lf 3162451)) (node (lf 990879889489084556) (lf 5436448781) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 1122313) (lf 117661569302606) (lf 1122313) (lf 1122313)) (lf 7315234859) (lf 7852499029) (lf 66528306077785)) (node (lf 927837190414786698) (lf 66524816023577) (lf 9150593986187843240088) (lf 3309861)) (node (lf 10330573028832560988180) (lf 12027736546106405347334) (lf 65427989127239) (lf 3440993)) (node (lf 123708011454617) (lf 44535523139599) (lf 1135039063399415980) (lf 123154966773776))) (node (node (node (lf 1006739467) (lf 131956428636256) (lf 1006739467) (lf 1006739467)) (lf 96218744414351) (lf 65426781003847) (lf 2072701)) (node (lf 720655664502898824) (lf 33539064422427) (lf 8389369941) (lf 3277113)) (node (lf 7969822190145161576584) (lf 7047094345) (lf 66528037642281) (lf 3342697)) (node (lf 127005338443943) (lf 62127843434569) (lf 1990771) (lf 1277980))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 62126769446929) (lf 972895731106496662) (lf 3260675)) (node (lf 12013707411) (lf 68723570860077) (lf 1135030266232406172) (lf 3227973)) (node (lf 85772310036618) (lf 5302231115) (lf 1117024664621220008) (lf 3424627)) (node (lf 11342766217) (lf 132505178595473) (lf 68727597867123) (lf 131953073193006)))) (node (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 129205167038635) (lf 133605092925651) (lf 8121147507)) (node (lf 3154239495) (lf 12416622771) (lf 136903762043081) (lf 3391773)) (node (lf 5838675991) (lf 178126521466952) (lf 1859683) (lf 3490135)) (node (lf 19193348118) (lf 14027432139) (lf 13429788191944845393964) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 131955220676686) (lf 110510650499207) (lf 110510650499207)) (lf 7315234829) (lf 16443416787) (lf 13872496543863466164312)) (node (lf 26939175854093) (lf 136902151184565) (lf 6241738779) (lf 3244331)) (node (lf 101715631349911) (lf 118210990497927) (lf 13208400238713586335782) (lf 3539297)) (node (lf 1008911880453062800) (lf 1504246261309030414) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 131956831289446) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 12618104419557713788998) (lf 1711436585662906428)) (node (lf 936836693155233928) (lf 1414162721943142426) (lf 68725987057741) (lf 3506491)) (node (lf 3959660571) (lf 14027399367) (lf 132506789404873) (lf 3506539)) (node (lf 126455515512999) (lf 62127843434513) (lf 13651122103080490647634) (lf 117658213859356))) (node (node (lf 9887797121271134789642) (lf 1378164161628233746) (lf 53332287348809) (lf 3350935)) (node (lf 14161207443) (lf 35738221912093) (lf 15034138830) (lf 3162439)) (node (lf 1286173) (lf 7181262859) (lf 1630362445917274154) (lf 3309943)) (node (lf 15637749897) (lf 132506252353737) (lf 68727597867061) (lf 1687630))))) (node (node (node (node (node (lf 141838208024582) (lf 1966192) (lf 141838208024582) (lf 141838208024582)) (lf 32438747488267) (lf 8265082710607389065360) (lf 136905641320629)) (node (lf 112710479126669) (lf 133052988022930) (lf 66526963769429) (lf 3227913)) (node (lf 86321931657363) (lf 95509714816837451367415836) (lf 193520556802128) (lf 3490125)) (node (lf 121506840682651) (lf 113263389532298) (lf 129758144512170) (lf 3187075))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 1744981) (lf 7986798679)) (node (lf 113809185431691) (lf 16443154581) (lf 136903762026649) (lf 3473695)) (node (lf 118207768879239) (lf 1630279) (lf 133606435250403) (lf 3440987)) (node (lf 106113677893785) (lf 15906513101) (lf 139104127639725) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 128657222615126) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 16443416725) (lf 136905641238713)) (node (lf 114908697059469) (lf 136901614182553) (lf 190221686226970) (lf 3457327)) (node (lf 101715631349897) (lf 1035945575462789254) (lf 127008828350631) (lf 3359079)) (node (lf 1482925) (lf 13893197967) (lf 1657386792259289136) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 133056611369066) (lf 11476770955) (lf 11476770955)) (lf 35737416622097) (lf 14564384979) (lf 16980541660)) (node (lf 1812127763) (lf 102816283967642) (lf 123709890863261) (lf 3408193)) (node (lf 3959644171) (lf 15638077641) (lf 136905372803273) (lf 3408241)) (node (lf 2751782921) (lf 62128917192721) (lf 134706483585203) (lf 133051376877596)))) (node (node (node (node (lf 9799024774) (lf 105565599039546) (lf 9799024774) (lf 9799024774)) (lf 10994520702001000833034) (lf 1728595) (lf 139104933028053)) (node (lf 918828892453707914) (lf 3557187605) (lf 66526963769369) (lf 3244303)) (node (lf 117108525703317) (lf 175926223011888) (lf 15101305041) (lf 3490127)) (node (lf 720662262378037388) (lf 6241755211) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 6241853525) (lf 66528440393817)) (node (lf 113811198697611) (lf 66524816023605) (lf 136903761928345) (lf 3195173)) (node (lf 117657878806662) (lf 56630687948871) (lf 1892455) (lf 3318163)) (node (lf 123708011454621) (lf 15906480269) (lf 132507057627309) (lf 105562780467216))) (node (node (node (lf 900812294652502150) (lf 138552827412566) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417102) (lf 48934106587159) (lf 136905574121656)) (node (lf 114908697043081) (lf 1116994424494424216) (lf 6510321741) (lf 3277107)) (node (lf 7969714099905612644488) (lf 5973286983) (lf 127008761233574) (lf 3211625)) (node (lf 56628003266567) (lf 53331750412365) (lf 16175169744) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 62126769446957) (lf 14430134471) (lf 3187075)) (node (lf 5570453523) (lf 35738222026781) (lf 1135030266232471756) (lf 3547567)) (node (lf 3959644171) (lf 15638012041) (lf 1117024664621465800) (lf 3506545)) (node (lf 7046832169) (lf 132505178595529) (lf 134156727763122) (lf 105564793733166)))) (node (node (node (node (lf 1543626759) (lf 126456320278586) (lf 1543626759) (lf 1543626759)) (lf 96218878664843) (lf 5839151123) (lf 1117027414004367540)) (node (lf 43433863553039) (lf 4094074901) (lf 123709622509769) (lf 3211543)) (node (lf 1237015) (lf 1581216) (lf 15101206689) (lf 3277139)) (node (lf 990878240020267148) (lf 7315628109) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 9740205152083657170950) (lf 123159127523406) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094042157) (lf 7852433429) (lf 66528306077753)) (node (lf 927837190414786694) (lf 11511056563710483300376) (lf 9150593986187843141784) (lf 3326245)) (node (lf 10330573028832560988168) (lf 12027736550504451858438) (lf 65427989127207) (lf 3473761)) (node (lf 123708011454609) (lf 43435743043599) (lf 1080994218401956012) (lf 126453501706256))) (node (node (node (lf 5033271307) (lf 136354475212896) (lf 5033271307) (lf 5033271307)) (lf 11745444006) (lf 47834326425623) (lf 68727329366077)) (node (lf 7674566190327676371080) (lf 1414163272303001642) (lf 8389369933) (lf 3309881)) (node (lf 7969822190145161560200) (lf 7047159881) (lf 13282160193960348811304) (lf 3359083)) (node (lf 127004935774343) (lf 44535523123217) (lf 65428794531923) (lf 102265050841116))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 1777753) (lf 3285391)) (node (lf 14161191059) (lf 68723570860061) (lf 1843415) (lf 3260741)) (node (lf 102265051635858) (lf 7181279307) (lf 1925227) (lf 3309941)) (node (lf 15637749927) (lf 132506252353741) (lf 66528306159701) (lf 136351119769646)))) (node (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 129204227498123) (lf 133604958691475) (lf 8121147495)) (node (lf 5301723143) (lf 12148170901) (lf 119311441666201) (lf 3490077)) (node (lf 5838659603) (lf 1679561) (lf 63229100089443) (lf 3211609)) (node (lf 19193348110) (lf 14832738507) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 133054732320846) (lf 92919001325703) (lf 92919001325703)) (lf 11611234445) (lf 14832836821) (lf 13872496543863466164280)) (node (lf 44533509398543) (lf 136901614280857) (lf 5570650139) (lf 3309867)) (node (lf 101715631349909) (lf 127007486173319) (lf 13208400238713586106406) (lf 3162467)) (node (lf 1008911880453030032) (lf 1504245711217672206) (lf 62129722695729) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 12617969311018801217558) (lf 1711436585126035516)) (node (lf 936836693155217544) (lf 102816351084699) (lf 68725987057693) (lf 3522875)) (node (lf 237595) (lf 14564270279) (lf 132506789404841) (lf 3539307)) (node (lf 126455112851590) (lf 62128917192781) (lf 13651122103080490516530) (lf 123155772080156))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 66526963769431) (lf 3482023)) (node (lf 12013756563) (lf 68723839311917) (lf 1843297) (lf 3211591)) (node (lf 10478164998020038606868) (lf 12175328513094859710474) (lf 1630361895557480490) (lf 3375481)) (node (lf 1044936279962468488) (lf 123709085524113) (lf 13724918087124272185396) (lf 1753174))))) (node (node (node (node (node (lf 1138823) (lf 1982578) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 8855378520966094717072) (lf 139104664576213)) (node (lf 112711552868493) (lf 1482805) (lf 53332287332377) (lf 3260681)) (node (lf 99516071190675) (lf 1581121) (lf 193520556769360) (lf 3359055)) (node (lf 86322065875085) (lf 128656686538890) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 837765199746654346) (lf 5973385299) (lf 13798705064518622167126)) (node (lf 96216999387271) (lf 1098979476296319124) (lf 136904298930377) (lf 3490079)) (node (lf 83573018345606) (lf 47834058006599) (lf 15705358563) (lf 3473755)) (node (lf 123705863938201) (lf 14027432077) (lf 130307900154029) (lf 95667175669776))) (node (node (node (lf 110512261177481) (lf 131955757547606) (lf 110512261177481) (lf 110512261177481)) (lf 26941189349391) (lf 9003002018649834406036) (lf 136905641107641)) (node (lf 88520417992841) (lf 864792845361676440) (lf 190221015138330) (lf 3506479)) (node (lf 119309428072601) (lf 1035945575865442438) (lf 127558852821190) (lf 3424615)) (node (lf 12081004712) (lf 13893165199) (lf 132507057856721) (lf 113259898847256))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 62126769446959) (lf 119311441748167) (lf 16980476124)) (node (lf 3422740499) (lf 102816283967642) (lf 139103322218653) (lf 3473729)) (node (lf 221195) (lf 14027399305) (lf 136905372803241) (lf 3441009)) (node (lf 7046766631) (lf 101553901283135817486237712) (lf 133605898215603) (lf 136349911810076)))) (node (node (node (node (lf 1006706695) (lf 113262180548666) (lf 1006706695) (lf 1006706695)) (lf 10994736874783114616842) (lf 5839167571) (lf 139104933028021)) (node (lf 1171471) (lf 7852171315) (lf 103972048106303450790821912) (lf 3457297)) (node (lf 954848893111279762) (lf 175926222979120) (lf 15101304993) (lf 3539279)) (node (lf 8117288054694580748428) (lf 5167996941) (lf 62129722712141) (lf 3473789))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 7852466261) (lf 66528440393785)) (node (lf 113811198697607) (lf 35737953443865) (lf 9150593986187843240136) (lf 3227941)) (node (lf 1253401) (lf 47834057990151) (lf 57731273482311) (lf 3375457)) (node (lf 106113677861009) (lf 8707854109071898132620) (lf 139104127393965) (lf 113259361976336))) (node (node (node (lf 900812294652559497) (lf 126458870415456) (lf 900812294652559497) (lf 900812294652559497)) (lf 1360113478899384334) (lf 48934106488855) (lf 136905573990584)) (node (lf 114909770817677) (lf 1116998273120665752) (lf 8389402717) (lf 3326259)) (node (lf 7969822190145161576596) (lf 7047028807) (lf 1908841) (lf 3260777)) (node (lf 1324114368224616454) (lf 44535523155985) (lf 16175136976) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 35737416572945) (lf 14430134423) (lf 3195139)) (node (lf 10134659219) (lf 68723839311931) (lf 1008927826794610844) (lf 3178821)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 3539313)) (node (lf 7046897705) (lf 114912858284177) (lf 133605831098546) (lf 123156980039726)))) (node (node (node (node (lf 2617368583) (lf 128655343566906) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 7718199315) (lf 1135041812513849524)) (node (lf 3154239499) (lf 7852236853) (lf 136904298930391) (lf 3375385)) (node (lf 1677910035) (lf 12953518240) (lf 123709890961569) (lf 3359063)) (node (lf 990879889489035404) (lf 6241755149) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 126457662455886) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 14564368595) (lf 66528305946681)) (node (lf 927837190347636870) (lf 11511308765289616048152) (lf 9150593986187708924056) (lf 3162407)) (node (lf 88520954929301) (lf 127007486189767) (lf 65427854647335) (lf 3490145)) (node (lf 1008894837687255184) (lf 1504246261309063238) (lf 1135037413930401964) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 11745443982) (lf 65426781003799) (lf 1711436585663037532)) (node (lf 936828446616682632) (lf 1414163272303001626) (lf 8389369885) (lf 3359035)) (node (lf 1269787) (lf 5973286921) (lf 13282196222757367775272) (lf 3391851)) (node (lf 127005338427527) (lf 62128917192783) (lf 64329148424243) (lf 105563585773596))) (node (node (lf 9887652997286160605194) (lf 63225878454323) (lf 53332287348821) (lf 3293443)) (node (lf 10403111059) (lf 35738221977629) (lf 1843407) (lf 3293509)) (node (lf 102265051635850) (lf 7181295691) (lf 1630362445917470794) (lf 3342709)) (node (lf 12416524425) (lf 123709085556881) (lf 66528306159669) (lf 1523770)))) (node (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 133605092909203) (lf 8121147479)) (node (lf 5301985295) (lf 16443154611) (lf 136903762043033) (lf 3359007)) (node (lf 5838659591) (lf 1745097) (lf 194620672491619) (lf 3277145)) (node (lf 19193315342) (lf 15906480331) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 136353267253326) (lf 110511187370119) (lf 110511187370119)) (lf 15906218155) (lf 16443449557) (lf 13872496543863466033208)) (node (lf 10035389090457605750796) (lf 106115288604825) (lf 190221686292554) (lf 3326251)) (node (lf 119307817394325) (lf 127008023044231) (lf 128108608643271) (lf 3260771)) (node (lf 160532187676712) (lf 14027448523) (lf 1657386792527921232) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 12618104419557713788950) (lf 139104664527069)) (node (lf 1204243) (lf 12550815914) (lf 139103322218709) (lf 3277117)) (node (lf 3959660571) (lf 15638012103) (lf 136904835915977) (lf 3244397)) (node (lf 1384489) (lf 53331750395921) (lf 13651122102529593851954) (lf 126454307012636))) (node (node (lf 95117487743115) (lf 133602810945683) (lf 53332287348761) (lf 3514795)) (node (lf 14161240211) (lf 68723839311901) (lf 53332555800657) (lf 3342663)) (node (lf 10478164998020038606860) (lf 129206509478091) (lf 130307900334251) (lf 3424633)) (node (lf 1400875) (lf 132505178546321) (lf 13724936101522781667380) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbe3d982690fdd 0x1fb613482730fd9 0x1fb43d382670f59 0x1fb61eb83b68f4f) (w 0x212a43ac3630645 0x49400648778c4a 0x21ee30e853890f3 0x1b8c43ec7970d3d)) (q (w 0x1f2624687c890ff 0x1e5c37148818aa2 0x221643f830c9107 0x21b4429848d0f99) (w 0x22260b4819a910f 0x1f02375c6810dd5 0x1f24427488b891a 0x19fc37447c990be))) (q (q (w 0x2022446c6a7061e 0x1e043bf488f8aa2 0x1dfc3c087669123 0x224e29285468ecf) (w 0x1b0244ac49d0645 0x1e0439948978f2e 0x141c3bfc77f1133 0x18ea44ec63f1137)) (q (w 0x1cba44fc5510c3a 0x228e0cf88a190fa 0x229634187950cd1 0x1e52453c7970e5d) (w 0x22ae39788a98f2e 0x22be28388ad8cd2 0x1d2236bc7970dad 0x22a43be47498cfa)))) (q (q (q (w 0x187444f86691153 0x22c644186c0913f 0x1d8a459c1f50ae5 0x22de3ca88b58f2e) (w 0x22e61f583ef0645 0x1aa245dc3af0645 0x22fe0ce88bd8d02 0x166c37987790ebd)) (q (w 0x7fc171459b8636 0x934461c1571183 0x1a7c36088c5833a 0x225c3b1469f8d06) (w 0x231e133830e8d83 0x19a2464c4d10fc5 0x1a043d048cb8f3e 0x1a92354c6a90cd2))) (q (q (w 0x210a466c6c50ed6 0x217a467c61d0c3e 0x67243bc8cf10ee 0x187c40448cf82d2) (w 0x2002469c7fd11a3 0x235e40488d58c3a 0x171246cc2070499 0x1d8c18785070c72)) (q (w 0x3246dc6e30e5e 0x1e1436548dd8502 0x9ee0df827b0d56 0x1b2e1af85430ae1) (w 0x13246fc2a30c31 0x22d43a248e18046 0xd0c1f483228e8b 0x1b42c348e386b6))))) (q (q (q (q (w 0x239610b85a104ae 0xa0a473c8cd0339 0x8fc33148e98536 0x23b636b86e291d7) (w 0x1ac633a86b1037d 0x23be0d281a71049 0x1a4a478c59d0b91 0x1942349c68b0ef2)) (q (w 0x18042f648f3893e 0xc3443f819e91eb 0x19d437a831a91ef 0x1bd615c81c68ceb) (w 0x23e63c5878d0e61 0x1ba447dc7390e6d 0x1c2e3b5870a91fb 0x1b1c386c7390e19))) (q (q (w 0x2406450850491ff 0x240e3c5878d0dc9 0x24160b781710019 0x1cbc483c7970e41) (w 0x242e33f86da9213 0x1a8436cc78d0db1 0x242e4858728921b 0x1e22487c5050ffd)) (q (w 0x19ec37c4911920e 0x19a2489c6b50636 0x137c191479b8f36 0xafc37a491589c6) (w 0x22562498894922f 0x5d2362c67d0d89 0xb5a0bac1770016 0x3dc096417784ea)))) (q (q (q (w 0x246e3c087189233 0x247e230891d8d46 0x21ca38bc7970e2d 0x1b22490c84d0c3e) (w 0x85412b46c98d02 0x249625588d29247 0x1ffc3fe847d1011 0x24a63c6878a924f)) (q (w 0x193a495c67f0d4d 0x7d40e3492d893e 0x1b443c386ac925f 0x1cdc2824931837e) (w 0x13dc3fd49338cfe 0x24de377831a926b 0x24e6408861f1039 0x1ad2492c4991249))) (q (q (w 0x96a33dc1bf0cf6 0x180432746b580d2 0x1944302892e9277 0x1ab40df492f8c9e) (w 0xb8403782de8d5b 0x24fe44b872e927b 0x9524a0c8fd0619 0x8842c349438442)) (q (w 0x24c649882b6928b 0x19fe33f8737121d 0x1612487c6010bd5 0x1e5c38349478a4a) (w 0xeec4a5c72f1293 0x1c8a4a7c505129b 0x14942f749518f1a 0x21842ac886e92a7)))))) (q (q (q (q (q (w 0x255e300864a92ab 0xeec4acc70b0d49 0x74c2ae854a92b7 0x257e48f819e92bb) (w 0x1fa24b0c41310b9 0x1e524b1c2ef05da 0x2596334830d1106 0xbb440d496785fe)) (q (w 0x104c41649698fca 0x1f8417f886892d7 0x2236446819e92db 0x1ad610f86b505c5) (w 0x3c422181890225 0x25be14e81128313 0x67a4b8c15d0fb9 0x25d61278973919a))) (q (q (w 0x15c2471c8e30b9d 0x25de2e685cb06ca 0x25e631286211091 0x25ee40a815b0fbd) (w 0x1a9c3cfc7390f3d 0x25f6354819e8d4f 0x25fe1b183690b9d 0x215a4c0c67d0ed1)) (q (w 0x16e24c1c7dd09ae 0x1e5c3aa4985874a 0xbd410382d88f2f 0xb3c0e182ca930f) (w 0x7040e282cc8597 0x2626132830e859f 0x262e17180fd0509 0x1b042e0498d85be)))) (q (q (q (w 0x1dce3c087728d83 0x263e032806b01a5 0x173c2e583a50b6d 0x173a4c9c1f91323) (w 0x7c40ed45718ae2 0x265e481830a932b 0xb824ccc77d0c81 0x1b8c185499b8536)) (q (w 0xc2c47682d6933b 0x26863c2866a933f 0x268e0df80050d56 0x1dc2101c2030412) (w 0x22c418642098f1a 0x19ac0024771849a 0x1d542bd466b8cda 0x1d5649487648cdb))) (q (q (w 0x1772336c6830cd9 0x23b416c47658be6 0x207410387f4934b 0xfb61f683228feb) (w 0x196a340c6810db9 0x1b5c3c446dd85ea 0x26a626e8656934f 0x26ae03780710b11)) (q (w 0x26b6035806d0b11 0x1b9a383c8b50e0d 0x1104277467d8cfa 0x26be1108256916b) (w 0x199233ec67d0ed1 0x167433047698be2 0x1b06360824c9363 0x1da24d9c43f0c29))))) (q (q (q (q (w 0x1dac3ac49b58992 0x26e611f8256936f 0x1d5a4ddc2070af5 0x162c33347578f1a) (w 0x26fe2ad85c8937b 0x1c4e37787850e25 0x1fce3f982650f71 0x1fca4e0c24504ce)) (q (w 0x163432e47f38f4e 0x271619b85469387 0x1d1a4e3c58d0b85 0x10f419147478f02) (w 0x272625383228f03 0x20a24e5c35d0645 0xa8c30b49cd8b0e 0x18fa4e7c64b0ca2))) (q (q (w 0x17c432549d18906 0x153c32849d38a9e 0xa6c16349d58552 0x193c0fc856e93af) (w 0x26dc2bd49d98c96 0x14c629885c093b7 0x1a0e34187890cb9 0xc6c00289a10ddd)) (q (w 0x27761fd83229343 0x6fa4efc3fd0645 0x11c19149139226 0x278e1ae834093c3) (w 0x13ca4a0c9410a05 0x141a278c4f10642 0x1ce43b644f387ca 0x279622085e88edb)))) (q (q (q (w 0x279e03480290019 0x27a62b5849b0c95 0x27ae32581f90c9d 0x27b63f580910f51) (w 0x27be0cd88a10a05 0x1a824f8c11b0335 0x22a431f49f38f1a 0x186c2f988a98cd2)) (q (w 0x27de456850293eb 0x12fc4fcc9510f31 0x27f626789fb8cd2 0x27fe1b983791341) (w 0x28061b2835b0a95 0x1c82501c2ff0615 0x1402341c4bf0d06 0x28161eb83b91296))) (q (q (w 0x173a503c58d0aed 0x11442814a098ab2 0x28360d283129417 0x1c8a507c2ef1015) (w 0x1314444872393e6 0x103c4d049f382d2 0x128c1914a11882a 0x153c2e744a38952)) (q (w 0x2722509c2b30c82 0xfd44ee49c98942 0xddc0ae84c493bb 0x1d643b58726942b) (w 0x1d661bb857d097e 0x74c0068215038d 0x16b41914a1783ae 0xb7a50cc97f0b96))))))) (q (q (q (q (q (q (w 0x22842834a1b853e 0xf6450fc19d143b 0x56c0cd4a218126 0x123444d86409447) (w 0x7c026489b8aa2 0x1312512c0dd01b2 0x24242814a27899e 0x1a9c0ce4a298986)) (q (w 0x1b8438146a78cd2 0x1c0e002837d0cf2 0x170239bc76d0e6d 0x7623b6c55304e2) (w 0x28ae2a3854d03ea 0xeda516c2750bd9 0x28b2517c5071296 0x22642814a2d8be2))) (q (q (w 0x28740cd47198e32 0x28761eb85be9133 0x152248fc91f0335 0xf442834a318aba) (w 0x19a43cf871a9467 0x28d639885028f3f 0x89a51bc7990cd1 0x13744fb4a39847e)) (q (w 0x28f626789f69477 0x19a43c5878d0f31 0xc6a3ccc6570f17 0x1e2432c46f98df2) (w 0x16e40ea8a30947f 0x240c32e4a31838e 0x1412481c2ef0616 0x171c3254a418796)))) (q (q (q (w 0x291647c86569487 0x1402523c23f0b11 0x1c6a3cac795114e 0x89446e471b8e72) (w 0xa0c0058226914f 0x292e34087a09493 0x16fa526c8a10335 0x1bac50147678ece)) (q (w 0xbd416b4a4f8e76 0x294e0d9831294a3 0xf2252ac3d70b85 0x141252bc4f9068a) (w 0xa4c2ff4a599212 0x22de45b866894b7 0xc6c39e87850ddd 0x21ee2a8887a8ddf))) (q (q (w 0x1cce399891b08bd 0x15842a481f10ca1 0x297e14d81c694bb 0x195a379c6f30635) (w 0xd02530c5bf0eaa 0x151c531c549005e 0x299e19e854c94cb 0x22ce2a388b30a99)) (q (w 0x1982534c5590c95 0x1cbc2824a6b8c02 0x7fc1b8858694db 0x29c60b482da94df) (w 0x15ba539c03701a9 0x17c432d4a7583ea 0x29e60b484c494ef 0x186237bc6f70635))))) (q (q (q (q (w 0x29ee2f485ef053e 0x173253ec2370b35 0x1dd42fe4a7f87f2 0x1e563ca86689503) (w 0x24c1dc894b0a09 0x1c4e389831a9507 0x1ca2542c94d0a0d 0x292c33447298e72)) (q (w 0x1c8644187209497 0x140a441c10d088d 0x1cc1c24a4f949e 0xb5a543c5850b06) (w 0x22ac2824a4b9496 0x2a2626788ab8cd2 0x27e633489f90985 0xeda545c1f90621))) (q (q (w 0x153c31d4a8d865a 0x2a4607c800c951f 0x672549c5590b91 0xc941dd4a958126) (w 0x24c4ad819c952f 0x2a66038838492b7 0x25ba470c1f311c1 0xc1c3f9496f81e6)) (q (w 0x19de33b80048fe7 0x1233cc6790009 0x19c4002466f8cde 0x1633980048ce3) (w 0x6fa339c6ab037d 0x1acc0df46ab8d5e 0xc6e378831a837f 0x189a1ccc7050731)))) (q (q (q (w 0x1e8433446278ef6 0x19a63ce86688d5f 0x1a3a34dc78d0d35 0x1ce434e468f8ed6) (w 0xe6639c83988d3b 0x1cf2348c6ed0d21 0x1e1437d46b38f0a 0x1ade3c286b68ddb)) (q (w 0x19ba344c7870d11 0x1e1c356466f8f0e 0xc6e3c3831a8d5b 0x19c2342c7790d09) (w 0x1de435546718ef2 0x1bc63bc86f28d57 0x1a1a379c7610e7d 0x1d843a746878ec2))) (q (q (w 0x163b080048df7 0x1bda33bc72d0ced 0x1b8435f46f78e5a 0x1b3e37086ce8d7f) (w 0x1b2a33cc6e10cf1 0x187444d46cb83ea 0x1c160cc83bc8dc3 0x246c38584c708c6)) (q (w 0x28dc3cd866912a2 0x1ce61bb8a8c8e5b 0x15c2384c9510e11 0x15c62e685b70382) (w 0xc2a39ec15f14a1 0xea42e6473f85da 0x1d8603782288e9f 0x1b8a3b5c0ff05c1)))))) (q (q (q (q (q (w 0xb4c2bd4779914a 0x1dee391819c85a7 0x27923c2c5a90b99 0x10ec2f747878872) (w 0x25640ce478d8bd6 0x19e23d0c3bd0f3b 0x67c44dc11f023a 0x294617e867a93cb)) (q (w 0x57c32e89110989 0x22ca546c2f509ae 0x180c5344a9b864a 0x2a7e19e800c953b) (w 0x2852550c951146d 0x146c2bb4aa389ae 0x2a9e28d8a06954b 0x17b2554c1010841))) (q (q (w 0x7b433d4aab8c32 0x1d563aa8658955b 0xee2557c40d0bd9 0x24c1ed879d8f3a) (w 0x2ace0ae89f09563 0x2a7255ac5a90ccd 0x15740e34ab78942 0x232c495819a9573)) (q (w 0x2af6494865a9577 0x1a8255fc41713fd 0xddc3414abd957a 0xb040e346838b1a) (w 0x1de41854ac18576 0x2b1639184c29587 0x196c39e85d70985 0x1cf62c585828baf)))) (q (q (q (w 0x2b1e2c4823f0b71 0x2a1a564c32713fd 0x1d342aa4acb8b3a 0x16544894acd8d5a) (w 0x22dc2df4acf8b2e 0x2b4e2c685be95a3 0x2b5633c86ff0665 0x199256bc1570335)) (q (w 0x15645324ad98c1a 0x2b762d085ca95b7 0x175e26b815f0bad 0x2b7e0ae84d70985) (w 0x55c570c27505c1 0x64c078811095c7 0xe742c14ae5832e 0x162c5524ae7950e))) (q (q (w 0x1c4e3898418954b 0x12fa574c3d1079a 0xddc4fd4aeb86ee 0x2bb600c833493f7) (w 0x15523cac3d70f29 0x13ac191455583de 0x2bc63338aef89d2 0x220e303841b1105)) (q (w 0x28ba579c61b1195 0x24a432b4af586ee 0x17140f4863c95ef 0x163432b45538aa6) (w 0x16663af859895f3 0x1d7e19c855b0a8d 0xb8257dc09d0cf1 0x10342614afd853e))))) (q (q (q (q (w 0x2c0619c854695ff 0x1722581c5250ebd 0x172a582c35f06b6 0x6fa583c5cd06ca) (w 0x2bb41db4b0985fa 0x149453d4aed8772 0x2c3629285829617 0x17a252dca5b0c81)) (q (w 0x18ea587c6070836 0x18242f54a5b94b6 0x2c4e15881be9623 0x155631d85550c7d) (w 0x16fc2e2839514f9 0x19ec3a94a7d8aa2 0x196c47c85028ea7 0xc2c47e8502962b))) (q (q (w 0x2c6614f81c6962f 0xa0a58dc3710771 0xd7c2a44b1d853e 0x1ccc2814b1f8a9a) (w 0x2c8604c89a08e67 0x1494586839d150d 0x2c96480819a9647 0xb8a593c27d0bd5)) (q (w 0x2cae1128b2982e2 0x2cb609281230019 0x762597c2ef12c9 0xcb422d4b31805e) (w 0x18de31b865a9667 0x16e23b5c1010ed5 0x2cd62c485830436 0x173a59bc21b05c5)))) (q (q (q (w 0x156c2944b398ab6 0x2cee2ce88f1150e 0x54c0aa80ef0225 0x2cfe3b488a8967b) (w 0x66a5a0c9590771 0x19ec3bb4ac5958a 0xaa42f8864c9687 0x1bac494830b0cb6)) (q (w 0xf2c282873b0e62 0x1aec1074b459412 0x15645a24b478d56 0x15245988546968b) (w 0x2d2623a864e9663 0x2d2e18589f70552 0x2cc25a6c1010509 0x167c2c14b4f94ba))) (q (q (w 0x2d4e2b2832296a3 0x2d5624d84910645 0x2c025abc55f0a8d 0x12941914b018abe) (w 0xa7c30b4b59895a 0x2d76161831696b7 0x21d25afc441139d 0x273a43ac43d0746)) (q (w 0x199a5b0c31f0aca 0xb140e34b638b4a 0x2d9e2d1832296cb 0x2d3a5b4c2c30ca1) (w 0xbbc1854b6b8ab2 0x2dbe177830c96db 0x273a5b8c60f0cc9 0x176a5b9c31f06ca)))))))) (q (q (q (q (q (q (q (w 0x151a5bac79b0ee6 0xdc439e4b778a9e 0x2de61e58a088e7b 0x260432b89d30b7d) (w 0x274e39889290e6a 0x16745bdc5670b95 0x15bc0e1861696fb 0x2e062b581c696ff)) (q (w 0x281a478c9dd11e1 0x104455f4b838f2e 0x2afe17789408823 0x151a5c2c3cb0b9d) (w 0x104c5994b8788d2 0x1e7e311879f0c42 0x196a599c3cb0b99 0x1bbc2904997932e))) (q (q (w 0x2e2647d875a8ddf 0x17b2569c3d715a5 0x198a5c5c60504fa 0x16ac3314b8d8c02) (w 0x17a455485ea971f 0x175e17a85d69553 0xc8a5c8c59f0645 0xc641994b9386fe)) (q (w 0x39433c87030dfe 0x12fc261801d00ba 0x3218cc45f08b6 0xc8a054c0a9014a) (w 0x16943314b958c1a 0x2e662d085cc972f 0x170a56ccad90645 0x741994b9b8e6e)))) (q (q (q (w 0x199a5cec45f08b6 0x2e861918b9f8b46 0x2d4218cc4130631 0x17cc32d437f86fe) (w 0x1dfe3bf850296a3 0x19ea5d1c31f09dd 0x6725d2c26d04e2 0xa2413d4ba782ae)) (q (w 0x2eae19285389753 0x2a025d6c1a90625 0x18140e34a818dee 0x2ec61ce8780975f) (w 0x2a022fecb430bf9 0x17a25a1c297085e 0x2ed620d8bb38c06 0x2d0e32e8b430cad))) (q (q (w 0x23a21f4c3e907d9 0xc8425743ed81f2 0x15742e54bb7863a 0x27162ad89c49773) (w 0x17b25ddc28105cd 0x241c18c4bbd84fe 0x188c281872f0e2e 0x2efe36682788633)) (q (w 0x141a3bac6f70ee9 0x2f0e2df8bc18e6e 0x22ca5e2c5591661 0x19425e3c54706d2) (w 0x2d5a5e4c561058a 0x107c1414b57866e 0x2f3619085b49797 0x13cc5e7c7370b89))))) (q (q (q (q (w 0x104c22f4bd187ca 0x2f56209845a97a7 0xb625ebc8dd05c1 0x183c327490b9216) (w 0x2f6e2d1866097b3 0x1d6a5eec6090cc9 0x1dec5514bdf8e1a 0x2f8e3bd8a1497c3)) (q (w 0x2b025f2c68105b1 0xb043284be78b56 0x198432185c897d3 0x10fc30b46618b52) (w 0x13ca5f6c64d17d7 0x130a5cdc3e51736 0x14944594bef82be 0x9640eb852697e3))) (q (q (w 0x17a44034bf38442 0x2fde12c87ea97eb 0x293a55fc4cf157d 0x17b44034a4f89ba) (w 0x2fee2c6880297f3 0x20225fec2211005 0x8841734bff8566 0x300e29285889803)) (q (w 0x1faa602c1ff04ad 0x12344044c07935e 0x302e13e81c69813 0x303624682b3162d) (w 0xc2a458c8b10499 0x196a607c2ad05f2 0xa4e17c830b0526 0x304612e82610ce5)))) (q (q (q (w 0x304e0b181670ced 0x130628289090981 0x305627284e10645 0x305e17482ab0615) (w 0x306612e8261037d 0xf2260dc3d90f51 0x13445144c1d873e 0x2dde28d8b76983f)) (q (w 0x308621f84370bd1 0xb8a611c0a704b1 0x14946104c258442 0x30a62a08258984f) (w 0x10824dcc9b90b95 0x151412d4437886e 0x30b661088069857 0x71a615cc2b0b11))) (q (q (w 0x1643814c2f83a6 0x30ce13f88069863 0x15224afc11b12bd 0xe6c1c24c3583a6) (w 0x140c48484be986f 0x30ee332880a9873 0xe1261ec27d05bd 0x30fe2c48585073e)) (q (w 0x12d2620c94b0771 0x296a259c4b3063e 0xafc18b44b58eea 0x296e14082e08eeb) (w 0x3c40cb4c43900e 0xdb45124c458326 0x772623c0dd03f6 0x14945634c4983ea)))))) (q (q (q (q (q (w 0x18142f54ac7961a 0x18cc32b4c4b84fa 0x31360e982548c67 0x313e17180fd05bd) (w 0x1cbc628c4cf0a09 0x2f4e3118bd298a7 0x67262ac15f130d 0x269c4e14c5782ba)) (q (w 0x192a4c3c2f5130e 0x2dfc4ec49a796be 0x162c2e14b5f939e 0x31660e0897696ff) (w 0x101262dc6c90499 0x2c742f44c5d8736 0x8c44d14b1d8bde 0x3186176830c98bf))) (q (q (w 0x160a631c3391455 0x152a51cc5891472 0x1cdc2844c6586d2 0xea42774509938e) (w 0x31a6332866318cf 0x153c2f887550b81 0x17723aac6510c9e 0x1b241254c6b8412)) (q (w 0xa4015854c98db 0x7c421f864c98df 0x31c62a48b31169e 0x2e42639c5af0ccd) (w 0x15942e44b9192fe 0x31de2d1866298eb 0x180463b8b551551 0x2e5c0e34c779842)))) (q (q (q (w 0x31dc32789eb0536 0x162263bc6010bd6 0x256a1cfc585073e 0x11945544c7987b6) (w 0x1b0613386c098f7 0x31f604f80910f5d 0x171263fc2670ff1 0xf5c5e14c8187b6)) (q (w 0x320e04f897c9787 0x31061eb8c410a0d 0x31ee6108c7b0bd1 0x140a642c15b0fb1) (w 0x16842c24c8789ba 0x26042e088049913 0x153c3f9830f0dce 0x1e8a645c2a90ff2))) (q (q (w 0xf9445e87b113e2 0x133c51384c10e56 0xb0c40287ff1016 0x153401180d71916) (w 0x13dc1df833d04ae 0x1c4006838518de 0x103463b82e302ae 0x9042c5858906e2)) (q (w 0x2ed464489d90b0a 0x71c10d839f0646 0x193c47489eb0536 0x31ec32585eb0202) (w 0xd0451543bf8bd2 0x20123d8c385000e 0x13e454c4a2784ce 0xefc18f8aa905c6))))) (q (q (q (q (w 0x23a410d839f0b12 0x27ac327829b038e 0x17ac2f4810118f6 0x2a661eb83b8877f) (w 0x17041eb82671041 0x27c4104c7b8b7e 0x323652c84c49917 0x323e10686770d79)) (q (w 0x32462c584c90ccd 0x32384c7090771 0x9540148069189e 0x84c649c2e304ae) (w 0x95c4f38254992b 0x325e64a81c693cf 0x199c33184410c29 0x326e10981c69933))) (q (q (w 0x237e2f5878d11bd 0xb2231fc77f0c7d 0xd023bfc1f10536 0x14942a64c9d963e) (w 0x209c1968822993f 0x328e29285489943 0x1082652c1f104a9 0x16ac62c4ca78872)) (q (w 0x85c2d285849953 0x32b610982e29957 0x20ea657c29b05bd 0x1fa2658c3d907ca) (w 0x25da659c4cf09a2 0x12343df4cb58b42 0x27742e74cb78fce 0x204c26887d49973)))) (q (q (q (w 0x32f626887d29977 0x172a65fc9490771 0x1d0c2904cc18b3a 0xddc1db4cc38cf6) (w 0x331e1bb83b8998b 0x202a664c1f104b1 0x1c645e94ccb899e 0x333619688008e33)) (q (w 0x34c06d83a70119 0x33461d485b4999f 0x201a669c221187d 0x8842c44cd58bde) (w 0x2abe2f88aae99af 0x260a66cc4cf0ffd 0xb0418b49839966 0x296c07f85ec99b7))) (q (q (w 0x198c668866499bb 0x954110899099a3 0x338627a842099bf 0x31bc671c1d704b1) (w 0x339e0e88c2299cb 0x84c10f800d038e 0x33ae051800c99d3 0x33a66748257014e)) (q (w 0x100a4efc3f713bd 0x33b61d283650b8e 0x33be013802d04b1 0x13ba678c23f038d) (w 0x110457783a3122a 0x8fc33388eb19e7 0x33de10b8c8899eb 0x1934327836914e9))))))) (q (q (q (q (q (q (w 0xd5c008803499f3 0x102418e840a8023 0x102e19084048813 0xa7c50d806f05c1) (w 0x33f611f825499f7 0x8aa67fc3d70a09 0x3294680c25900d6 0x1702681c1f10382)) (q (w 0x178c2944d058aa2 0x3426022814c9a0f 0xc7c685c9dd1671 0xd5c00980349a1b) (w 0xf6406085070776 0xd62ce86668027 0xd5e3318cf30ccd 0x172a679c5d904f5))) (q (q (w 0x183c3314d0f8ab2 0x344e16083109a23 0x131268ac59d0cc5 0xffc1914d1786ee) (w 0x2b462c68ad09a33 0x19240fc83690ae5 0xda41ae88928c93 0x34762b085489a37)) (q (w 0x347e1a080090841 0xa0a690c0090505 0x348e2f485eb0202 0xc8a692c52518ed) (w 0xc8a693c59f0ab6 0x1c40bc4d298abe 0x202424187c09a57 0x34be1b285729a5b)))) (q (q (q (w 0x34c618f8321080d 0x35a699c37710d1 0x1d8c2df4d3586da 0x96403582549a6f) (w 0x18c1d6808a80d7 0x34e60c881970cce 0x34ee1f8840118f9 0x2644326843f1721)) (q (w 0x7d412c443f8ca2 0x34f62b389909723 0x71a617cc2f0a4d 0x286a69fc1f11336) (w 0xf5c3fd4d418442 0x2326a2c8051a87 0x7fc2c34d4780ce 0x352e0ad87d29a93))) (q (q (w 0x201a6a6c6110645 0x840254d4f928e 0x354e08581549aa3 0xc8a6aac09f0ff5) (w 0x224c4034d578c26 0x2d6415e8d529ab3 0xc7419084b09aa7 0x460f280109ab7)) (q (w 0x220a0f2c1a516b9 0x188c5ea48838926 0x34f60e08d3c97ab 0x2ce05980070169) (w 0x2d609480090255 0x3372094c4e91105 0x6a418a412b8502 0x2cee18e8b3a9107))))) (q (q (q (q (w 0x28266ec23f0b69 0xc42050c6710d1a 0x18642f542cf859e 0xbfc4cb468d8f1a) (w 0x357e2ce88049abb 0x298e449852514c5 0x14ea6b0cb91038d 0x150c624453b8a3a)) (q (w 0x23ec2814d63805e 0x21041ec87bc9acb 0x1e941ec87d89acf 0x1ac11f822a9ad3) (w 0xddc5464d6b84aa 0x35b6196853c951b 0x35be420832d10c1 0x279a57ac3d715e9))) (q (q (w 0x2c7c2b94d7180de 0x1b4415a4d738a92 0x1e1c55442b58d5a 0x1d4e3a985568da3) (w 0x35d63d983db1069 0x35de2c2839f0b71 0x35e642c855110cd 0x273264ecc9d0a99)) (q (w 0x131a4e6c37106ee 0xddc2be4d7b86ee 0x35fe26788309afb 0x5ca6c0c2211925) (w 0xddc5a04d8381ee 0x3e407b82e09683 0x2b7c488865a9b0b 0x36264838a149b0f)))) (q (q (q (w 0x6da6c5c3771005 0x2326c6c3f307e2 0x2ac06b4d8f875a 0x364e2d586669b23) (w 0xb7a6cac4130bb5 0x163c4d04d97847e 0x366627c87fa8b1f 0x202236fc6b10dbd)) (q (w 0x36764038d9b8be6 0x5ca6cfcd13038d 0x36861718c4f00e2 0x200a6d1cd2d0ff9) (w 0x36962c5858d128a 0x19e26d3c5510c79 0x29dc3274da98232 0x36ae053825a94ef))) (q (q (w 0x198a0c0c0790301 0xb3418e82a319ba 0x18526d6c1f90ae6 0x2f366688c99179a) (w 0x36be293833f0a95 0x19426d8c2a31799 0x2d426d9c36506c6 0x2abc32d4db58f16)) (q (w 0x1ca43c48aaf8986 0x36d26dbc8cb114a 0x2fac3284db58c36 0x2fae16085610c9a) (w 0x272a6dcc2bf14a5 0x272e2ac8b4f18e2 0x67a5a7c2c70c9d 0x84c6274c7188b2)))))) (q (q (q (q (q (w 0x36f6300864c9b77 0xc426dfc3771069 0xddc4f94be797ce 0x3706560831093e7) (w 0xc442e58645171d 0x22a5f3cbe71b82 0x370e0cb819100c6 0x20426e2c15d0fa9)) (q (w 0x1ff2408c7c30236 0x1fea6e3c7c10236 0x233a6e4c803198e 0x9326e5c24d119a) (w 0x23fc1dc493f927e 0x2446e548ff849a 0x31b663686ae9b9b 0x173a6e6c2071b99))) (q (q (w 0x27c4514dcf87e6 0x2c426e8ccff1147 0x99c1864b1184fa 0x37561d685b89ba7) (w 0x79e29a81e70aad 0x2b7a29ac56117d1 0x2444464dd78e46 0x17c45a44dd984ca)) (q (w 0x376e32d85031693 0x37761b380c90095 0xee4196837710b1 0x1e9c4154ddf8776) (w 0x2c14147a79382 0x378e0da83149bc3 0x361e17f84d71b0d 0xeea6f2c2bd16c9)))) (q (q (q (w 0x242c2624de7865a 0x37a643e86969217 0x9626f5c24101b1 0x2440ce4ded83a2) (w 0x136437b4def82d2 0x37ce159830a9be3 0x15ea528c2f914a1 0x2e943bb4df583fe)) (q (w 0x136c26c86f88eef 0x28ce2448a3289b3 0x330a6f8c4db1be1 0x299a2fdc5f30bf6) (w 0x7bc3a94a6783ae 0x93400b81ce9987 0x18cc28040178496 0x18ce6f886568497))) (q (q (w 0xc8a6f8c4850ded 0x1adc00b4df7963e 0xe542cd40178ce6 0x1ade11182568b37) (w 0xcd26fccc6f1939 0x2a6219ac6790dfe 0x96239eca1d0e7a 0x18dc4fb4dfb815e)) (q (w 0x22944ce88a50f12 0x1e443188d648c6f 0x2c5a6b2c65b132e 0x18be6b2862f0c5a) (w 0x19320b2c1650cd5 0x12ac3274b178ab2 0x34760e98d1c9acb 0x1aac2cc4dfd8a4a))))) (q (q (q (q (w 0x37fe69385cc8b33 0x1aba700c4010b99 0x9cc6404be597ca 0x17bc3c684209903) (w 0x381655b89dc9c07 0x2abe4948951155d 0x3132703c08f1809 0x1cbc67f4e099a02)) (q (w 0x2a02706c87d1c17 0x196c1c88351086a 0x140c32e850502fa 0x24340d04e0f89ba) (w 0xf946284e1185b2 0x383e1498e0e98a3 0x54709c3511341 0xe4c029843501c2))) (q (q (w 0x66c28185050cb6 0x1e240bf817d033a 0x1b5c34e892b11f6 0x56c26e82d70db6) (w 0xa6c1884e1585ea 0x199c5838aee9c2f 0xf1c2a64e198b56 0x32442824e1b84b2)) (q (w 0x1ba44c088fb0b86 0xd9c2e746e78dce 0x4140964c9186da 0x285270ec15302aa) (w 0xa46244e1f8e46 0x388e2688bee9c43 0x1942712c08f04ad 0xb142d4856716b2)))) (q (q (q (w 0x38a62b28cb89c4f 0x12ac30689df0a31 0x38b630086649c57 0x340a717c2b914a5) (w 0x1732718c1f91982 0x1aa454a4e339482 0x224c1bf89ca9c6b 0x1bac5a549cb8a4a)) (q (w 0xea41914b4b8d5e 0x59271bc5cd12fe 0x596339816182c2 0xc8a71cc4890a01) (w 0x25c33b4e3b8b52 0x16742e64e3d8136 0x14943038df69c7f 0x38de21e8e369bef))) (q (q (w 0x39062678169155d 0x18da721c5251939 0x5dc72046378c5e 0xddc53c4e4182d2) (w 0xc6c38e848e9c8b 0x173c2d68b528e3b 0xfe468c4b538b9a 0x38ca723cb531a33)) (q (w 0x23ec32e8e338b16 0x392637286e91252 0xb6416a80eb1751 0x392e04180d89753) (w 0x198a726c3c304b1 0x2c4c1874e4f8546 0x394628e85de9627 0x2122729cb0706ad))))))))) (q (q (q (q (q (q (q (q (w 0x13244fb48498c36 0x38b41b48aee9cab 0x26fa72bc93b1b7a 0x168c6fb4e5987fe) (w 0x156c1ff85ce9bef 0x2bc672c8af09cb7 0x147451b87570af9 0x27c4674e5992f2)) (q (w 0x397e2b483229cbb 0x65a4ddc3771375 0x172a730c0d50282 0x254126443f887e) (w 0x398e418884104ca 0x21c630f862310e1 0x39964688a3d1015 0x3992733c4cf10e5))) (q (q (w 0x6fa732c449124e 0x87c5944e699826 0x2c261588b089653 0x13ea735c23d0329) (w 0x23341284e6d8156 0x19dc60c48cd833e 0x39c611f82e29cdf 0x1ffa739c87f0339)) (q (w 0x159c4024e759cca 0x17c45a54e77838e 0x1e242678b4b8cb6 0x24a46ed4e79914a) (w 0x376e43e872f0d42 0x2fda3c5c78b1695 0x92604781c90492 0x338a5a5c5670b9d)))) (q (q (q (w 0x39e473a4e7b815e 0x39f619283c89cf3 0x20143f582211a79 0x1b8c18782731312) (w 0x1ac436982b7114a 0x1b4e314812f03be 0x1aba73fc4751479 0x1fac4f6826518b6)) (q (w 0x193c14f81c70426 0x7fc3d486d31cfe 0x39e417e82f905c6 0x316e73a81a305c2) (w 0x140c28383e309b1 0x9be137830e89b3 0x96c73cc9ed0d4d 0x55c16e801f0046))) (q (q (w 0xb7c1098e789d03 0x39e60ab81c71d02 0x1dcc36782790bb9 0x11ec23b87250df2) (w 0x104c1c48a290986 0x181430888070646 0xfc01e8e79050e 0x2aec08a811d02a2)) (q (w 0x133c73f864f0be2 0x5c40b78183001a 0x68c1688c5b02ae 0x2f454446cf9cea) (w 0x22f4187819d0f52 0x55c45286af0dc6 0x65411e81c6817b 0x2f605e872585c6))))) (q (q (q (q (w 0x2f262dce6b05c5 0xaa415e82c5027a 0x2f60d18e750d9e 0x28a428184571499) (w 0x112c2288ac48d9f 0x55c2678a4d8d9e 0x31445fd89d2958b 0x71c402821b07ca)) (q (w 0x133c3288bc90ab2 0xcf40ea854a9cd7 0x1940e3800d0ac2 0x39ac09f8195047a) (w 0x1ea413e828105c6 0x19627d82e10346 0xaf4162813d0e49 0x20044038ac500ca))) (q (q (w 0x112405e86250c46 0x1b7c18240659cea 0x196032880a817b 0x25ba182c4cf0cb5) (w 0x1b7e32781510c06 0x161a392c525073d 0x188c4034ac58b4e 0x11446ed819a9cd7)) (q (w 0x39e63e986cf05fe 0x104c6c38b491451 0x1f625a4c7d3100e 0x159c21f4d8785fe) (w 0x23ec3758e0e9d03 0x232c357869b1252 0x1cca707c2ff146e 0x2e2c327840d08ea)))) (q (q (q (w 0x32b43f547338c0a 0x36aa742c09f1d07 0x174c7074dab8442 0x18a40ae8b491cf2) (w 0xefa5a4c7d309ba 0x39d2707c5e50bce 0x6025a4c0651692 0x66c345829902b2)) (q (w 0x188c22886f11502 0x197432d8ac30722 0x1a6c49488fb0a0a 0x1b8c37286e910fa) (w 0x280c116847b08ee 0x71c26e82ff149e 0xaa415e82c50fa6 0x18a40dd80b91692))) (q (q (w 0x1942032c0651cea 0x202a0acc3230ad6 0x86c562406580ca 0x1ffc03287f88303) (w 0xa660ae87a480cb 0x315a1c8c2c30621 0x1f4c4f685031142 0x249c4fb48a1924e)) (q (w 0x6942248983149f 0x315a540c39111a2 0x15644024b498d52 0xf5c3dc4e759002) (w 0x300a658ccb10f5e 0x33ec0e34e7986e2 0x3a262098ade9d0f 0x1924f7c15d13dd)))))) (q (q (q (q (q (w 0x67a032c7ff1502 0x1a9439a86691416 0x3a2e132824d0d8a 0x84c3f58e8d8122) (w 0x7fc7464e8f83fe 0xbf417c86d29d1b 0x15842a546d38f16 0x13ec0eb833d1d23)) (q (w 0x1b4c312800d1002 0x71c74687eb043e 0x3a3c224827d0502 0x193c2208b5a867b) (w 0x132419e8e6b1cfe 0x1b4e13e8806867b 0x1fe4405833d0f51 0x1940dd818505c6))) (q (q (w 0x68c278433d9cca 0xcf6032833d16b7 0x13c4747c18505c1 0x3a2a19ec065067a) (w 0x71c10987eb13da 0x61417181ff0f52 0x19426481bb0ff2 0x2d6c19e82c5057a)) (q (w 0x1ffc5408e6500ca 0xcf6312880080cb 0x12c2540c4cf0a05 0x193c326843d06d2) (w 0x2d6e1f98b4a86d3 0x34d2732c21304ad 0x2ffc3e04d359b66 0x3a4e04f819e97ff)))) (q (q (q (w 0x15644e54e958236 0x2dc471682849397 0x193a74bc16f030a 0x201274cc60f057a) (w 0x141439d86eb118e 0x71c5c780d70796 0x27ac26482a9028a 0x38b449d80a500c6)) (q (w 0xa140dd81730c02 0x19474c80fd1d2e 0x1fac74687a89d37 0x6542d1808a9d1b) (w 0x8fc00581050452 0x3a767168667050a 0x3a3674e84c91d19 0x11d474c81a305c6))) (q (q (w 0x25bc07c81509d3f 0x27ac49d860d050a 0x3a8674c8043058a 0x8243f28a110bb9) (w 0x28dc0ae81670136 0x201a751cabb12fa 0x3a8c104844d0bba 0x18042f887eb146e)) (q (w 0x8fc33384ef0712 0xb8c0e388eb0c1a 0x3a7c3fc45dd84ea 0x3a6c3fc4e9f9d2e) (w 0x3a7c0dd8ea10bba 0x19474c847b0fd6 0x21f456b45dd88ea 0x231c47586e305c6))))) (q (q (q (q (w 0x29a415481c7100a 0x1144300893b1792 0x17743fc8e6b067a 0x1943f584751d32) (w 0x2b5e26889f68bbb 0x19474b8e9b8fa6 0xb8c74c8e8c9d3f 0x3a8e3008aa89d1b)) (q (w 0x2dc2752caef1d39 0x3a342568ea515de 0x71a746c1a305c6 0x2e32750ce991d42) (w 0x3442752ce2d18ce 0x199a633cb7118ce 0x3aa611f8ea79caa 0x168c7534eab9d42))) (q (q (w 0xa140058b590452 0x12947528ea918ce 0x6ec03282e31d56 0x177474f80651d1a) (w 0x7fc2648e8a98cf 0xb8c71687a913da 0x3a2e3f581a31d2e 0x1f4c268815d0d9d)) (q (w 0x319c7358e8b0d9f 0x1ffc03285dd0ff2 0x319e2b583228bbb 0x168c5ac82c502b1) (w 0x8fc3068229038e 0x24f45b886670cca 0x5420acce8f05be 0x130a745c043058a)))) (q (q (q (w 0x1324746c729089a 0x8fc33388cb1576 0x3dc0788e8b038e 0xb7c49e815702e6) (w 0x3a7e23a8e9905c2 0x1804753c9eb038d 0x3ab65c985829d57 0x180475588eb05bd)) (q (w 0x11d474c8e9f1cd6 0x71c75487fe9d3f 0x3dc16f8e991d16 0xb8449e817301e2) (w 0x14b418c88069d5f 0x199c75684c90a52 0x3aa411485750b46 0x2d6475287ff0762))) (q (q (w 0xb7c75784ad094a 0x5640dd8e9f127a 0x1ffa18cc0650bba 0x6ec74f83190d9e) (w 0x56603285dd02b2 0x1ff218cc8b70b89 0x19bc34a45dd89f2 0x5642ee41218242)) (q (w 0xab411881be82b3 0x262412686f70562 0x1b2426684cb07c6 0x27dc45789650dd6) (w 0x249c40482650d5e 0x1fac27c87a913da 0x5640d187f911a2 0x13e44938e9a8d2b))))))) (q (q (q (q (q (q (w 0x5660ac869511a2 0x27dc4658e8d1575 0x13444f74695949a 0x1c6c25c845e8d9f) (w 0x22de46589f71576 0x26820acc1590ffd 0x5643fe49ef87ba 0x3a74170415989f2)) (q (w 0x71411f898a949b 0xb7c49e82289317 0x56422484fa9d1b 0x24fe49f85049d3b) (w 0x2e3c3068e5316a5 0x56427d4e9f9ce2 0x389e7138b7a9d4b 0x231a754c3d71009))) (q (q (w 0x3abe13383d70dce 0x26d645489b513ed 0x2e12758c5690b9d 0x99c52a4b858a9e) (w 0x133c1bb84c094ab 0x1ffc3fd880b1006 0x86c2b78b530796 0x17942f082df0a9a)) (q (w 0x11cc206843b0c2e 0xdb40258023004a 0x23cc0e081c502a2 0x21e427d849f0c9e) (w 0x5c40b7818309f6 0x15ba012c1570376 0x1b7c30180451c8e 0x71416f8c4f050a)))) (q (q (q (w 0x60e32781a30382 0x2dc2398d350685 0x8f40b980090ed6 0x127c0d1818300de) (w 0x99c3aa418391e6 0x20843ec883b05fe 0x1cdc67f443b9082 0xddc3d046df94aa)) (q (w 0x28723aac863013e 0x1d5439bccff0e6e 0x90c192858b0876 0x5cc2f2807f08e6) (w 0x71416f8c4f050a 0x127c32781a302ae 0x322a21dc8f30a9e 0x26041dd85c504ce))) (q (q (w 0x33fc39787351292 0xc943fd875507ae 0x1bc0b9876b08e6 0x55c0c185590876) (w 0x23cc2a7849f0346 0x2f3c67f406f8fd6 0x34d42b7418387ae 0x178c3018a2b1c8e)) (q (w 0x193c0e081c5050a 0x35c1e58b248877 0x1a421d893c8eab 0x48c238817300fe) (w 0x127c0d1806f024a 0x178c2c4406f91e6 0xb7c6278da1050a 0x7140d1821b0ed7))))) (q (q (q (q (w 0x214404f8be28f43 0x1e8403788350fba 0x13ec4c1849f0c9e 0x1fac01281a302ae) (w 0x133c437402582b2 0x23ec3b185050b8a 0x1e9c12686c7112e 0x1ef2037c7eb1962)) (q (w 0x133c73147a1899e 0x1b2439785050f42 0x11ca43cc70f1292 0x179443c8b2d152e) (w 0xf2c20283210c2e 0x1fec03785650b9a 0x127c3f581ff18fa 0x193c3ff854f09f6))) (q (q (w 0x8fc27d849f11e6 0x56417182e10432 0x60a43cc025038a 0xbfc6ed4a9784ce) (w 0x1f8c04f8c5710de 0x11144b74bcf952e 0x20ac7068c5697c7 0x2f3e5e78c8b0fae)) (q (w 0x49409184710875 0x34406780cb02a2 0x1fac3fd8bcf0b9a 0x193c5f188f30a9e) (w 0x315a21dc1a3093e 0x1f7404f82ff157a 0x10ec42b8825106a 0x260c24f864f0be2)))) (q (q (q (w 0x39c40d187eb09f6 0x564012887905c2 0x141445f873a804b 0x10ee3f58c7d1962) (w 0x294437c842516a5 0x1ef41e583d1079a 0x2624185850504c2 0x21e6371872f061e)) (q (w 0x21e455ec87d0339 0x6741ec890090f3 0x55c21d88790f5a 0x24fa21dc7eb18fa) (w 0x21e63f58cb10f4e 0x2c1c2e683a30809 0x7fc11e819510f2 0x31f421d8e7105c6))) (q (q (w 0xe3433a443b8fd6 0x1c2c24783b90e3e 0x2884352834d085a 0xe361ec819d12b6) (w 0xe3433ac15718b5 0x1fec21d84c90f42 0x1ffc3f58c7d0c52 0xaa474e8159025e)) (q (w 0xe360dd8025027a 0xf2c4238e710b99 0x6742828cff02ae 0x1b8c374887d11f6) (w 0x1f6c26e809f1406 0x10ee4118833109a 0x24fe3f182ff10dd 0x35c62dc06902e5)))))) (q (q (q (q (q (w 0x173411f8241189e 0x231c28283cb127e 0x2af4371872f0616 0x2af604f87f902ae) (w 0x231c2828b33127d 0x34d6371872f0616 0x231a6edc15d0fc5 0x1d247eccff11fa)) (q (w 0xc4080800d0432 0xeec1b8832508e6 0xf2c06780cb0772 0x70468785cd03b6) (w 0x376c0ce40cf9ce2 0x21f44a488fd019e 0xb847388e851a6a 0x1fac21d87fb157a))) (q (q (w 0x33c67f882a9a6b 0x1a9443e870b0e5e 0x34d464587d718ae 0x260c3fd8abd05c2) (w 0x280a067c7eb0876 0x1f744b8809f1ce6 0x33c42b8825106a 0x4ec0a2838d0346)) (q (w 0x56401282a9028e 0x1412012c7eb1d3a 0x33e43e872f1836 0x1fac2a78a971ced) (w 0x33c0ce815715fa 0x33e3f587fb18fa 0x77c00986870e3d 0x1a3c385872f091e)))) (q (q (q (w 0x21f4216834d038e 0x674510895b0d4a 0x286c17183d902ae 0x2bf2009c265025e) (w 0x24ac0e3819d02ae 0x93403786c70ace 0x1e84132801303fe 0x193c63e8629019e)) (q (w 0x23cc3fd854f093e 0x13ec6f287f90fd6 0x1ffc0128e9d02b2 0x1be1a184728027) (w 0x5cc004812301fe 0x33c57e81c6819f 0x159c2b285591d0e 0x23cc327854f179e))) (q (q (w 0x260c3fd8de5093e 0x4c0d187ff09f6 0x4e3f58159004a 0x1cec17188bd174d) (w 0x32c443c850503fe 0x37240ff8e78804b 0x1b244a4824d0772 0x186c39d872f100e)) (q (w 0x994544850511ae 0x202c3d4880907b2 0x1fec3fc8ccb18fa 0xbfc31b40cf8ffe) (w 0x1fe440587d31012 0x33c0d187ff1306 0x4e3f581590026 0x2f2067c59d1719))))) (q (q (q (q (w 0x93c148823103c6 0x1b244c4830d049a 0x994282873b0dd6 0x2f20a2c7a907b2) (w 0xb440a2438d8462 0x1fac63e81458ca6 0x20a45be81c68877 0xee40ab83771d3e)) (q (w 0x1cbc45e8949033a 0x941ec85050e76 0x1fac63e843b0f5a 0x10ee52682e2804b) (w 0x168c1628c6711e5 0x3a5c6cb8e8d038e 0x1994333860d0876 0x5ec3fd80250992))) (q (q (w 0x3a9424f8e990376 0x512012c01302b2 0x31f43f587f902f6 0x357a0a2c7eb0ff6) (w 0x1c3c3b78dc914aa 0xab41c6443b8b16 0x2624186824d0562 0x10ec1c6c6eb0d92)) (q (w 0x1ea440483d904ca 0x1fe426486670ca6 0x31f40bd87fb028a 0x943f582d10376) (w 0x1b8a012c01302b2 0x943ff41458d3e 0x10ee4c58d96804b 0x169410d876b0cc5)))) (q (q (q (w 0x48c0788e8a891f 0x24f41708173038e 0x1a1e24f8e991d42 0x2a5c264843b0ccd) (w 0xaa4479893b0a9e 0x387a21dc49f1d5e 0x218c04f819d09a2 0x13ba34fc7e31bb6)) (q (w 0x16ac30685cd07f2 0x315a38fcd93171e 0x1eb6268876b9c3e 0x10ec3eb8c8b1052) (w 0x1a1c247871f0d3e 0x1ff43fd849f1d32 0xc3a343c7ff0346 0x21f446d4145828a))) (q (q (w 0x99c3e9880918ae 0x22d234fc09f07ae 0x38fc333866307f2 0x254450a88030b3a) (w 0x1f4c2688c570d42 0x1fac04f869f100a 0x12ec67f43f98ff2 0x252447d819d1532)) (q (w 0xc3437186e910fa 0x1ffa34fc09f04ce 0x68c34387fb07f2 0x5643f58013004a) (w 0x72412840139d3a 0x566132838c804b 0x332c1c6c1690d29 0x4c3ff86878fee)))))))) (q (q (q (q (q (q (q (w 0x21e60b48aba8e3f 0x34941328dcd1005 0x232c735833d0f52 0x27b43fb88cf1256) (w 0x1c7c45ac7fd0fd6 0x1fda38fc0130ffa 0x32f41c648db871a 0x29363fe87ff0fee)) (q (w 0x4c38f8abd8346 0x132c1f189128e3f 0xba417582b1099a 0xc344c485030a0e) (w 0x37bc43e86e30e5e 0x1ea4404892704ca 0x1c7c3f587f70ffe 0x1fe40098abd0026))) (q (q (w 0x244e0f189308e3f 0xc3c12782f705f6 0xbde36386e9061a 0x233a17dc2751495) (w 0x2cbc5f2892b048e 0x2af60b482ef1196 0x31725e7ca950f65 0x16742c38e3f160e)) (q (w 0x44342868a9837 0x93c282839700f6 0x1b1439780c1017e 0x21f410282010d1e) (w 0x39746e58a210d4a 0x1ea413283d902d2 0x1fdc27c8c7d1b32 0x5ec00987eb025e)))) (q (q (q (w 0x463ff871f0376 0x1b6c186824705b1 0xe4c70942018dd2 0x1414281843101c2) (w 0x23ec0be817f1112 0x1344100869d1256 0x25c64287d905da 0x38627c809b013e)) (q (w 0x974130828d19e5 0xc3416b817d01da 0x1f4c17684d11c46 0x1a844a886d90d36) (w 0x5a4465887d0dc6 0x1fac07088cf1256 0x140c1b98df081c3 0x8165198a790403))) (q (q (w 0x1334123c4cb0ded 0x1fda102ca33040a 0x68c38f801301c2 0x38fa008c7ff0022) (w 0x443fc40139ca6 0x3862ac86508023 0xa3611882911261 0x2624186839383c6)) (q (w 0x1b14371824f049a 0x99431486a510fa 0x78c63643978122 0x5140ff8291056e) (w 0x23043b8443185c6 0x47c60986d50862 0x202a342c1570c4a 0x114447d8e5709b2))))) (q (q (q (q (w 0x93421886c71cd6 0x18a417181ff0ee2 0x59c33c815704ca 0x47c60986d501ca) (w 0x4bc1cb819f033a 0x5121cbc7fd0122 0x99404883970552 0x26821cbc7eb0f52)) (q (w 0x7fc128443182c6 0x234c4938a3c89b3 0x20240ac86ae8d37 0x244469817b05a2) (w 0x1fac1cb87a90d36 0x1f4c43e8c5682b3 0x24ac62b43978dc6 0x99404887d305ee))) (q (q (w 0x18a40ac87eb025e 0x134445042f78f52 0x5660ac82f70fa6 0x71a17bcd97038d) (w 0x31b217bc2f71316 0x36234dcabb1186 0x180c19183eb010a 0x1a7629283bf16ae)) (q (w 0x231c6f583cb0dcd 0x199a373c2a919a2 0x27ba17bce2d05ee 0x11ec34a88ab02c6) (w 0xaa4463471f88ee 0x202c40386eb1cae 0x140c51e87190e76 0x1c7e04b809b0e3e)))) (q (q (q (w 0x1a6c5ba89810a61 0x162c2f884130cd2 0x38b43338665100e 0x1c7c26484cf1016) (w 0x22ba298c97d04ce 0x1be438fc47b07c2 0x19e434a84cd0996 0x47c08e80970332)) (q (w 0xc340e5828c8ee3 0x1b8c127824d118e 0x674352887d0d8a 0x99c29887710d0a) (w 0x193a0e5c629025e 0x11d40ab828d95fa 0x1ccc40387190d2a 0x133c5b8880a8a63))) (q (q (w 0x71c15e85310992 0x20141f98b5b1c96 0x25f40e5808f0a63 0xf245d88b708e33) (w 0xdc51e83451016 0x53c0a58475095a 0x392c0e382bd0216 0x39c473b434587e6)) (q (w 0x30642e68dcf050e 0x47c31486851826 0x5bc353880507e6 0x2d6c1a2808f0152) (w 0x72c38c8115100a 0xada0e5c12f0a5a 0x1b5415bc29103c6 0x25943758c13118e)))))) (q (q (q (q (q (w 0x99c3578abb0d36 0x1fac04d8629025e 0xd164be808f0a62 0x181450d857f0a55) (w 0x392c0e382bd162e 0xfcc5ad8bc51526 0x20040478771100a 0x932298c7eb0396)) (q (w 0x1b24187824f0726 0xe4e35789650dd6 0x99c40283f31411 0xd1440085310726) (w 0x18a43f5812f0396 0xccc508845c8397 0x1cbc1f083dd0e2e 0xcce26785030a12))) (q (q (w 0x24dc1ee89d30a09 0xccc23a847b08ee 0x163433586790dfe 0x1a7434a880302c6) (w 0x25c04d808f099e 0x349437343338fd6 0x202c72b8601171a 0x1fac2dd82670666)) (q (w 0x72c312833d1cd6 0x9f47464333811e 0x392c0e383458a4a 0xe4e1f98b5b178a) (w 0x13242678e2d1015 0xe4c199880488bb 0x1a5419e808f0332 0xcce0e58e6b08ba)))) (q (q (q (w 0x231c4ba82b711ed 0x1b5438883e704ce 0x12fc1c586f70636 0x141423d84770896) (w 0x2544371872f0a06 0xc6e0cf86a110fa 0x231c12782b70619 0x8a45dd42b784ce)) (q (w 0x149473880a50152 0x2d6c5e28a930726 0x1b2415b880507e6 0x304c39d86d50dd6) (w 0xccc18d811f1416 0xcf422e869502ae 0x1fac09781cb1cd6 0x72e3fe86290172))) (q (q (w 0x1f4c0ae84d10d29 0x1ff400881590396 0x72e2ce8af082b3 0x284433c811d08bd) (w 0x17c431d83530df2 0x132426684cb0cca 0x27dc45788911236 0x28f440582b78f36)) (q (w 0xc6e3f5809b012e 0x30444a08b09061d 0x58c08f866b0cee 0x303c0ce819f02ce) (w 0x140c39d86eb117a 0x59c15b4333899e 0x25f445e811f033a 0xc6c199880b0d5e))))) (q (q (q (q (w 0x234c3f589271012 0xe2c262415982b2 0x133451b88ab12a2 0x1fec0ac87fc8637) (w 0xcce10c82e282b3 0x2c4a1c5c0830325 0x240b943939832 0x231c49f43e7800e)) (q (w 0x8f40c6445d8616 0x2cac46e453185c6 0xec427d468585c2 0xbda0acc1590d37) (w 0x240bc42f796e2 0x132434a469d800e 0x1ff45ac83eb1cc2 0x37ac1d746958106))) (q (q (w 0x6241918d2b07d6 0x53c022810d020a 0x55c041869502a6 0x311234ac69d1232) (w 0x53c23a85030992 0x5e443e81050e5e 0x1a5404780a5033a 0x1a7448c81570106)) (q (w 0x29605280d88d2b 0x61c5ac817907d6 0x10c0a58153020a 0x1a7448c8695038e) (w 0x1a563bc830e830f 0x1a1e0ac86870ff9 0x2d640228d4d0c9d 0x5a43fb46d59aa6)))) (q (q (q (w 0x1bde05480d88dcf 0xaf40c680850da9 0x2940bc46ff8216 0x2bbc5ac8d08814b) (w 0x20c0828c4509d6 0xfac5778ad88e23 0x1c4404180a507de 0x29634e8919116a)) (q (w 0x19920c3cb65030d 0xaf430786d509d6 0x1b5405281868dab 0x9c09640a5916a) (w 0xfbc02280dc830f 0x1c5e041819315de 0x193c3068b810645 0x1bda38ccb590ca2))) (q (q (w 0x63a37bc719010a 0x12b45ac8aef010a 0x4140e3804302aa 0x183432746f78dee) (w 0xfbc1f5832316b2 0x1b545b286d50dee 0x1fec45a80a50e2e 0x2960ac80110d0e)) (q (w 0x71a1f5c5670ca1 0x1a6c05243ef9c4e 0x1a1e086818e814b 0x293234dc4eb18e5) (w 0x202a052c159014a 0x234c3f587f7157a 0x67404b82b68dab 0x232c55d892b023e))))))) (q (q (q (q (q (q (w 0x1fdc493880902d2 0x1b5446987fd0fd6 0xade267838c812f 0x25a36ac7f510cd) (w 0xdf204bc159014a 0x366404b40a580ba 0x24ac36488c482b3 0x195a1bec8cb0d5e)) (q (w 0x201449488fb1c66 0x17c454b86c30d8e 0x78c32781ef049e 0xbf40a282a91262) (w 0x1b0e04f812f05f2 0x10bc1e889ff0779 0x141429b81cd02c6 0x20040ce824f0cb6))) (q (q (w 0x225c4a4892911f6 0x1b943748b4510fa 0xc344a088050dc6 0xdf426786c30d3e) (w 0x71a0e6c7eb013e 0x200473a8bc90876 0x23cc49d88070c42 0x202c74c81450552)) (q (w 0xdf221dc09f093e 0x6c09046c3813e 0x93c0b381630def 0x1b8c43e8897033a) (w 0x1b0a38bc30d11ee 0x1fac24f81cd0876 0x94400d8e6e839b 0x59c0b182e303fe)))) (q (q (q (w 0x1b2417c819d02ae 0x1abc4be878b1256 0x166221dc4cf1196 0x1be45a1842715d6) (w 0x140c28283cd07a2 0x21f44a889290e5e 0x20022ccc4cf0d42 0x1cbc310850516f2)) (q (w 0x2014267887d0b32 0x173c10d8e768b33 0xeec1bb83cb1006 0x944363870d077a) (w 0x1bfc00d801d03fe 0x6740ab8c1305c6 0x294460c8599033e 0xbe43e988050f52))) (q (q (w 0x99412e826705fe 0x166604f843b04c2 0x201c73b86031c8d 0x1884479864f050e) (w 0xc2c40082a91262 0x20143d48e49168a 0x4bc267843b0b32 0x974133809f093e)) (q (w 0xee221dc26104ca 0x9422ccc8ab0976 0x4bc17181ff0dee 0x59c0b181570892) (w 0x25f449586c9033a 0x1fac04f88cb0d5e 0x25542b382f68d87 0xee42d08d328def))))) (q (q (q (q (w 0xb141e581c705ee 0x23cc2e785cb057a 0x2e3c0e342f78dee 0x197c68746f793d6) (w 0x201c310880105ee 0x201474c86f70c02 0x127c352870b1016 0xa1438883ee85ef)) (q (w 0x1f4c74c86f70c02 0xb8440588050f52 0x67462b811502ae 0x27c24f82f7033e) (w 0x99c21d86c30fd6 0x25c0ac81cd04ca 0x1bda008c7eb0022 0x20220acc8070c02))) (q (q (w 0x10bc32b40118022 0xf442e686f90b16 0x141428183cb079a 0x1a8443e89290e5e) (w 0x396c71d8af0839b 0x1b2445e88c4850b 0x14842bc880285ef 0x1acc0e582390462)) (q (w 0x1f4c49b880b017a 0x132c26787a9100a 0xf641eb83cd09a2 0x186c31885070a06) (w 0xb441be88d50c3a 0x1d740a282b1055a 0x27c17b873b1466 0x2e1431e41458fd6)))) (q (q (q (w 0xef451982008397 0x944363870d11f6 0x6c171801d03fe 0x6740cf81571826) (w 0xbe452881cd1832 0x736130809f099e 0x1df40ce81cb0b31 0x232c45286a90e1a)) (q (w 0x201c09482848397 0x72c094c8d50c36 0xfe40bd80bd052e 0x18a416881cd1016) (w 0xc24130825d013e 0x9943d48267100a 0x4404b8d99028a 0x167400941458fd6))) (q (q (w 0x72e26786368027 0x141c28183cd048d 0x1cbc4658a330c62 0x140a0e6c87d1256) (w 0x19a41de86310976 0x1b1c362870d11f6 0x7400d81ff04a2 0x67c0ab8c1305c6)) (q (w 0xab460c81cd033a 0x4a456141cd813e 0x72c40583f9039a 0x1ea434f88050c52) (w 0x4bc04f871704ca 0x11240088d99028a 0x1fda008c7eb012e 0x4a6465892b1cba)))))) (q (q (q (q (q (w 0x93a0a2ca0f0fed 0x72e1338eaf1226 0x2dac0e38add0a55 0x18844008e751792) (w 0x201437b81590c02 0x1a9436281cb1d32 0x1fdc72e82eb05d2 0x4bc24f8129028a)) (q (w 0x25c0088d99013e 0x24c2094c8090fd6 0x1b8c16b830b0512 0x984350887d0db2) (w 0x1c5c0b48e5d04ba 0x4bc094809f0fee 0x25c0088d990892 0x8141c941298fd6))) (q (q (w 0x21f44a886e30e5e 0x397417582e90d42 0x30620a2cd990fee 0xb5c18582050512) (w 0x1b644a886e30e5e 0x5a472e86a110fa 0x1fec04f87f70e2e 0x4bc27c8449028a)) (q (w 0x25c00881290fd6 0xe142c340118ffe 0x13e434d821b0b4a 0x4a62bf82de812f) (w 0x5160fc81f10a91 0x21420acc469178d 0x15fc36841cb9b7e 0x198a0e6c6630cca)))) (q (q (q (w 0x212a100cc99053e 0x38e2102c8711092 0x1044261424787a2 0xb141f5425d898a) (w 0xaf4302864e850b 0xbde2cf8a7e85d3 0xdf641c858d1075 0x21721c9c33d0ff9)) (q (w 0xfae4bc88430c46 0x21a21f7c2071af9 0x92429e43f9899e 0x17ac08088e88823) (w 0x2bbc277443b8bd2 0x198c3338b070882 0xb7c2f186628b33 0x15dc0ff858b0c63))) (q (q (w 0x15f628d852b0afa 0x2fc234fc8a7073d 0x443fc46c3863a 0x1bde1038a708023) (w 0x285237fc5a91525 0xdec263471189a2 0x244432b471782ce 0x1cce31088008e33)) (q (w 0x423b8cba705c5 0xfbc3fd478b8622 0x1fd60d2831487df 0x42421c15b0339) (w 0x27c3d64849862a 0xddc0ae8ab09097 0xee43d68d6890bb 0x210a438cc7d06ee))))) (q (q (q (q (w 0x205c41c87e1013e 0x218c6d388669087 0x369c40e48a190b2 0x203a45ac8151032) (w 0x1c2c4218871119e 0x31f43578669117a 0x21c620f84729087 0x199c2e683a30b31)) (q (w 0x4418889170b56 0x13444808c568b33 0x31f4461c7d31183 0x6bc46accb1118b) (w 0x166418a8913834a 0x21222ccc0110fd6 0xb40a649139226 0x25e65d38e709233))) (q (q (w 0x1f9a4c5c1af0629 0x2074433887318aa 0x11bc232814e9343 0x283e1c8801093df) (w 0x140c31686dd0fed 0x1b64494872f1342 0x137462b86a110fa 0x23144218d671ad2)) (q (w 0x6940d78c7d141e 0x16643f580111092 0x210e2938b1c8dbb 0xc42462c2b90621) (w 0x283e0e389a1857e 0x22f41e589790b99 0xc8a4bcc6af1156 0x10342f884471672)))) (q (q (q (w 0x162c2d68adf1352 0x1a842e689511252 0x202c4608c570796 0x260c4bc88d70fa6) (w 0xc440a3813d09e2 0x23140d28391141e 0x4442481af18fa 0x244c36e85990fd6)) (q (w 0x16663ff87eb0022 0x1eba36ec09f101d 0x1f52424c83b04d2 0x1fda489c8cf18ae) (w 0x2c1c67a49799a96 0x6bc0e38c1b1c7e 0xae415f859d062a 0x260c48088ce9353))) (q (q (w 0x17341e58a0f8fee 0x69463e89170b42 0x26a43f5898b062a 0x1ffc00885990f16) (w 0x29464c580109353 0xc540d288d50ffd 0x444d487eb14a2 0x29e40b4877a91ab)) (q (w 0x368460189769353 0x71c10d85a1131a 0xc4416182bf0572 0x1943fe4a518fea) (w 0x239e473824c80cb 0x23540088a510b31 0x29c63fa801094a3 0x253e658894f0ff5)))))))))) (q (q (q (q (q (w 0x253c41a8e350f65 0x4ec63e8473064a 0xc5446b85e7035e 0x6046018589112a) (w 0x13ec2478da11306 0x263459b81570586 0x1bd410d82df0572 0x1fac2cc878b14e2)) (q (w 0x268452888d50022 0x260c46d42b98022 0x1ffc27c87fd0fea 0x202423e89b4891f) (w 0xc4415482c311a6 0x1ff400882b909f2 0x16663ff82b909f2 0x123e15c8011091e))) (q (q (w 0x1bd60e2860919a1 0xae427c80650629 0x46008848f0b32 0x196170893d02e5) (w 0x22da15ccb8714b9 0x1f3a247c47f0236 0x20fa2ccc61f0236 0x20723c5c7c7091a)) (q (w 0x123440e48b782d2 0x1eec24687a291ab 0x140c282878b07b2 0x300c11f8b0c8f47) (w 0x1f4424688728f77 0x235646a87c2929f 0x141c28184cf1acd 0x1e8c267894e936b)))) (q (q (q (w 0x1f4423f884c94a3 0x26d652889b494e3 0x221a528c1a919b5 0x140c282878b07ae) (w 0x187c3ed478b89fa 0x187c4364a7f8fce 0xdf432e4a97908e 0x110c0884add9082)) (q (w 0x12c20c6c18d0326 0x36f449d8c210ad6 0x10ce21984b495d7 0x12d65e9891d1111) (w 0x207a48ec3d7115d 0xe8c2764af182d2 0x205430e881c95fb 0x2c4e0b487aa9613))) (q (q (w 0x1f9a5a2c321096d 0x2dae40e88731c2a 0x32fa5c0c09f1881 0x26625c3c72f07b2) (w 0xddc5c04999914a 0x66c0b486dc9703 0x15744c84b8f833e 0xf842194bb18382)) (q (w 0x27dc44f877d07ba 0x154430e88a5115e 0x2f461348bd08867 0x219a608c58d0f31) (w 0xd9c0264c1b8c3a 0x363a62ac0d301b2 0x7c6ee4c5d8482 0x31b61208dd498cf))))) (q (q (q (w 0xcca3d3c2450f4d 0x158415c433382e2 0x274630f89d08573 0x25a5f5c1c317d5) (w 0xc7c71440978666 0x32fe5f38e80990b 0x17a22bec5750af9 0xd8c5b94cf38a4a)) (q (w 0x33d61ec83b896e7 0x1e92205c31f0815 0x57c60f4d0989a2 0x3496192836e983f) (w 0x233a695c58d10a1 0x379a69ac8cb1256 0xddc5c14d4b87b6 0x160028bbe9707))) (q (q (w 0x1e825dfcc910095 0x2dac42a4c9187ca 0x3436686832296d7 0x1f543d5809118ad) (w 0x354e3c38a7a9a9b 0x9ec35c8003039d 0xa2c0f080038d5a 0x1bdc16c8251046a)) (w 0x1b140f0c20711b2 0x5a435086a50db2 0xdef 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,34458149229023189350547495),(2,2140056527769685803014),(8,15033811097),(9,16980517099),(11,747746613255447441372409577512),(18,1360178899841269774),(26,139104396075228),(50,102816283852946),(53,11745411211),(55,569517707998579937309006938246),(75,9335110965419515945117),(80,23575750664013640577925126),(82,12175328513094859710491),(84,113809252556943),(89,113261375783055),(90,14362542231),(94,37478951172067865624117276),(103,1139547611231822059),(112,1121528813870317752),(144,3172948079714691530758),(148,1067482319538315442),(149,134156727574675),(162,127008761127081),(172,9150666051479267909847),(176,213858971246598),(178,2176950012070290743302),(186,12483526811),(187,1414228693312036890),(192,1058458625931436205),(193,4169432588352093806640),(195,117657878806671),(196,121508115734677),(198,54407565547911714012545164),(223,222104838832168),(229,1053965471932219467),(230,9335151513212546629803),(240,6369424365788686804453782037151758),(242,136902150955161),(243,13282196230454150496295),(256,1139547061408858291),(257,32340684347767820887670790),(258,136355683942519),(260,3416435),(291,12987052816778924777545),(292,3288653839),(293,7708187196958688130282974519984208),(302,104576326562176978068389894),(311,1441187618644893713),(317,4206091864026900660242),(322,1121528812863299737),(326,9187451429043555442842),(329,14020966716625669070901),(332,85771570864144),(346,2361439975203838165016),(347,68725987008571),(348,1121523315976626345),(357,136352328261784),(359,136352395272344),(361,109411771653769707727052827),(372,1121529912375025817),(379,132506923409553),(381,806209208512372762),(386,1711436585662947388),(396,531486885416665136),(397,64877696229402),(409,102815948316811),(410,30830781564451929039388678),(414,15436013655),(418,73450766959770708074676396),(427,139104060317896),(436,75264635291046463315312792),(446,8855491110951476633678),(447,1085496717980852429),(453,8117346603139205382289),(454,53332488675387),(456,16711688345),(457,15436791927),(459,21543223310),(460,129661279064764051601571852),(463,129207784546474),(479,1121530463943221474),(499,10470252679),(500,132505379938511),(501,133056343752823),(502,102266997989527),(503,13356370509719402930223),(508,1135035756072149085),(516,1080987069898670224),(517,1008923428546789520),(520,108203214755541697383768079),(536,3099395317539115450374),(537,37481165033591828967596120),(539,119311374639250),(541,1099011914909302969),(543,9298280541963551178924),(558,96723363809133160428929071),(583,64877696311321),(593,123709622419609),(601,1117015867454570648),(602,517962341498183702),(608,3579082726550717153306),(620,1360181098864492558),(632,138553499295900),(633,1585329197751664657),(644,309519165923789313520106602544),(664,6899861494274374975636),(666,1121523315305357481),(669,108203214805083494590242854),(681,931042135182654066981213962281),(682,7627077364375673550625158113984584),(696,623996742093032377856596476104),(702,13356582244878560092234),(711,279807396055062014498382626822),(716,1116976278458261527),(717,37480722275694266527842348),(747,114860719424487788795879453),(750,1695830),(765,37783396502000237560561704),(766,36272091640008663774887976),(787,14905509708941195264086),(791,37783396511004687566643260),(792,9335147005764091469994),(793,122417759324490955542503496),(795,4612231007314788229180),(799,36574359997414817252704312),(804,131957033476281),(816,76473745654662473696542925),(820,3473526),(821,213856219643910),(822,1860046026913169450),(823,216055242899462),(824,218254266155014),(825,213308745809960),(826,8117409660680814100507),(827,222652312666118),(828,224851335921670),(829,224853617901608),(830,3023169),(831,235860277297232),(832,3547451),(833,37783101309053563235328060),(834,8966176068550148702342),(835,66498779112442267255906444),(836,3219725),(838,9298276039463032750258),(839,3481873),(840,3547409),(841,2269453),(842,64875548573744),(845,139101979648157),(846,12483518599),(847,73450914529229594131062918),(851,7919058958),(852,2351222),(853,218256548134952),(854,216057524879400),(855,3539062),(856,220455571390504),(857,3187043),(858,102816082608267),(859,129204361478283),(863,3350827),(864,34156139369243293977493518),(865,74962367014719950362878150),(866,3481903),(868,3547439),(869,136355079839911),(871,53332219764758),(872,1099011914909589718),(873,102816485367922),(874,9150639005139001606187),(875,3383611),(876,3416379),(878,927843781712404495),(879,34156139337732942140547119),(880,36574175471427284195803161),(883,1523739),(885,3547457),(886,3187015),(887,4206317070399232901192),(888,218258695880776),(889,3285347),(890,1139544312495554741),(891,86744633896939688244404238),(892,224306009833544),(893,3285353),(895,9335174030110903369933),(897,32039412254177976394006534),(898,12322780866295170818071),(899,3023183),(900,1562793056464879630),(901,3481935),(902,3514703),(904,1558304301452484637),(905,34457559077345613054541842),(907,190222692925451),(908,1562817797959811164),(909,3514711),(910,36271058496239748084465688),(911,531486884946960457),(912,2842945),(913,2842911),(914,1094503917571121322),(916,3514715),(918,4353823459648314359878),(921,15436013683),(923,4169450606599229636687),(924,12322906983028797079631),(926,7464753749122787689680940827271182),(927,1441187618846343197),(930,3023207),(931,3449191),(932,3481959),(935,132505983910093),(937,36271648864101102147436584),(938,359045533425057482576933109782),(939,3416427),(940,3948044635120364806186),(943,1085494518957662409),(944,1053937981860438171),(946,111830250545372059864285234),(947,1697919189174255696),(948,16980344949),(949,481935742965358606),(950,13577348635934797078569),(952,157242713522190),(953,3449203),(954,106114214789273),(955,1679904787778666545),(956,2629750),(957,23286988814),(959,1116998273120755879),(960,121510599164104),(962,139104395854029),(963,133605831188693),(965,106394622792125097779667036),(966,133605831123122),(970,4353940561485835731023),(971,3383659),(972,563014832392863836),(973,3440758),(974,360331405865205774),(975,517970587902730319),(976,1134986277444886544),(977,106394622638973023098249308),(979,1080969473349263407),(982,481938491744428046),(984,571996610354788230786503475374),(989,1094503917571096749),(996,9150621011629736509529),(1014,12322934001327489499206),(1015,8264925050529462878257),(1017,1080959577744744497),(1018,12953297049),(1032,963872585039691799),(1057,8966171588593578360978),(1060,8855364976073895190575),(1061,481938491744575517),(1070,508965587066789905),(1080,8966090515553142882451),(1082,14832836817),(1083,136354878636151),(1084,7919329302),(1085,13208413754460270772294),(1086,3383583),(1087,2629919),(1088,69518842983037269615321177),(1089,12953297041),(1090,157784281153584),(1091,9150666047626010296409),(1092,19193618454),(1093,83571004678233),(1094,292764765326065678),(1095,136347026006119),(1096,3449209),(1097,1094503917638443206),(1098,119311441690777),(1099,3383599),(1100,436897547735482390),(1101,224855966539786),(1102,36574359997414816984203320),(1103,544999334170386520),(1104,7626800101776696917017556268433464),(1105,194069104287766),(1106,3383414),(1107,8966176068551625236614),(1108,545000433883217976),(1109,64877696352336),(1110,2891894),(1111,64877696319568),(1112,1445681871819456526),(1113,9150666051479267770566),(1114,7626800101776549144906582987325496),(1115,136351925075995),(1116,116562259992721),(1117,71334740879533037279838348),(1118,3547423),(1119,29058351118),(1120,53331682893838),(1121,85768417181710),(1122,12953493657),(1123,1441214007528063023),(1124,1080949679992873053),(1125,3506294),(1126,211692274780913678),(1127,19193618446),(1128,16643973207),(1129,16644751479),(1130,9150422813660022513722),(1131,16644882551),(1132,11142315338119512449038),(1133,102261091696727),(1134,1094477525801844870),(1135,9298276039463032791218),(1136,109962371203209),(1137,8892375605099619737734),(1138,1085496714558021771),(1139,216198623455821838),(1140,102266997989522),(1141,139104596893867),(1142,2629947),(1143,725165861937872960),(1144,9335137998015416770772),(1145,1121523864993988761),(1146,1139547611231568050),(1147,292766964349321230),(1148,3121505),(1149,3514721),(1150,34155733486838174628380719),(1151,24181431311148993462222862),(1152,157786428899408),(1153,4612172457769041354808),(1154,102814874558598),(1155,3383643),(1156,2892123),(1157,3394534208924291514394),(1158,2580767),(1159,1139547611231699122),(1160,3121499),(1161,157242646298638),(1162,139103322218696),(1163,106115288629401),(1164,65288156192370657376403591),(1165,3449175),(1166,531486884946968655),(1167,4353827965996116426774),(1168,1135043459901522039),(1169,96218878427275),(1170,123709622001783),(1171,136354475982937),(1172,3416445),(1173,3514655),(1174,1121530462063755417),(1175,9187573042176412975271),(1176,4427475311459307946008),(1177,235851754471504),(1178,1843278),(1179,213310893555784),(1180,1117010367815278650),(1181,1139547611231617208),(1182,12550815883),(1183,9298239962829606625341),(1184,3579082729848245289008),(1185,129205167055014),(1186,1062978718233223343),(1187,1094504467595583658),(1188,3383631),(1189,2892111),(1190,1589814654229069838),(1191,9298275989428407902297),(1192,3416411),(1193,1094503917571162290),(1194,9298280537558256320614),(1195,1139547611231748312),(1196,2744607),(1197,360331405596770321),(1198,1085494517078286505),(1199,4353827965996116418574),(1200,1089997560506671187),(1201,1134992872366907451),(1202,64875548606512),(1203,563014828969820189),(1204,8929061886975671803965),(1205,1089976668779077696),(1206,9298212941231439749181),(1207,116560246309013),(1208,123155772080155),(1209,20334166030),(1210,216198623187353614),(1211,1117025214578606248),(1212,12483526683),(1213,1035930179346415643),(1214,7919026190),(1215,16175014089),(1216,3481969),(1217,138553498763357),(1218,1135039063399211180),(1219,309519165923766777377276010522),(1220,1441187618644942865),(1221,12953264273),(1222,133053457793194),(1223,770203506942501000),(1224,1135039612953886892),(1225,9298244509315087302825),(1226,126456253759655),(1227,4612208486566060326968),(1228,545000433077911608),(1229,102816753819802),(1230,226503757889592),(1231,2398346977999235465242),(1232,12953395353),(1233,1918659564040838266886),(1234,1445688469694529562),(1235,9298280542513307295960),(1236,50582501416974),(1237,129207784136843),(1238,129207784038539),(1239,129205167054990),(1240,1139544862318485724),(1241,1117027414004408500),(1242,106394770402106484475428961),(1243,3481963),(1244,1085495065290580110),(1245,13355929156954645553199),(1246,16980344941),(1247,1085497268072218825),(1248,1080943079768596527),(1249,14020088508102268911676),(1250,1085494518957596873),(1251,13577366650333239574576),(1252,136904298930380),(1253,75264598474127207283941550),(1254,8707727987383154073664),(1255,9298280542513307254996),(1256,13872496542762007986201),(1257,874060931337305936670510252112),(1258,136903694032953),(1259,864792845294567576),(1260,9187577558973267247304),(1261,1914089222441615402),(1262,132506252378321),(1263,123709286916241),(1264,954875282531164297),(1265,977398780709625990),(1266,1842129483595890698),(1267,96218677207186),(1268,1121530462063894697),(1269,136905573990569),(1270,11678121999),(1271,7933050312382290796692),(1272,157236001456153),(1273,481935742965604374),(1274,563016481593032760),(1275,64877696352344),(1276,64877360726042),(1277,531483586076491855),(1278,563014831117582410),(1279,3099408829990284967942),(1280,127007620407462),(1281,1441220604597829661),(1282,34155733486843123370377230),(1283,13356005721448725102666),(1284,136905372786896),(1285,12987043809579670102039),(1286,106115221397657),(1287,76170591614821958993707022),(1288,3210107309380807507974),(1289,931003754997628283227094917145),(1290,1558304301116940317),(1291,8523206506205483950226),(1292,1085495068109471917),(1293,134702725243050),(1294,13577312604388730871887),(1295,436897547735482382),(1296,436897547668373521),(1297,157234122432534),(1298,62871522074282909435568268),(1299,131945757810735),(1300,436899747296067610),(1301,1040455772025503878),(1302,133604756594739),(1303,3579064711052628934726),(1304,623993417178057513059625566343),(1305,1585333595798102089),(1306,228704928890968),(1307,3407990),(1308,8670987639222433071242),(1309,563014831117631517),(1310,68727396376664),(1311,1855551773738893372),(1312,193528073035868),(1313,9187577559523492823249),(1314,1589839395724034140),(1315,1067482319471329453),(1316,6862999541770848927915),(1317,531457745338384410),(1318,123159665131676),(1319,9150593984532132405340),(1320,1121502421430018193),(1321,123708011643033),(1322,111225344855148633803726895),(1323,69520909405732027682111622),(1324,190771777732688),(1325,133603213394067),(1326,1121523315976634537),(1327,101716839465128),(1328,37783212016548400826384464),(1329,73450914556265487358607560),(1330,8560329705974331457736),(1331,1040455772629491847),(1332,1121530463808970968),(1333,1139547611231781084),(1334,226505905635408),(1335,129758143275051),(1336,9298122867041077305433),(1337,62870046267194771252543623),(1338,1080992019110232231),(1339,114857140314817161924935740),(1340,190221686227003),(1341,9298276039463033012434),(1342,61147003124512628533347499552801423432),(1343,1117010365802012700),(1344,193522435891288),(1345,3579082725451138416657),(1346,3579064711052628901902),(1347,1062978719843991756),(1348,68727396376656),(1349,15637946537),(1350,4612172466016318087197),(1351,13873000948671133417560),(1352,98416425255046),(1353,1121528814205984976),(1354,157235464585233),(1355,1117024663345487984),(1356,12322934001327489499150),(1357,9150666051479267770439),(1358,9187573055923462799573),(1359,1040445326731919498),(1360,2842742),(1361,1558314197728223261),(1362,1630433372470599754),(1363,13356465095208189386826),(1364,1099011914909532372),(1365,76171477315273469722001586),(1366,1842029975445053484),(1367,126039482614154373628395546),(1368,508950193568432145),(1369,157236001480729),(1370,139104395952333),(1371,9187573055923462873301),(1372,1085495618804547756),(1373,7919058966),(1374,563014828969910319),(1375,4612122915974117023792),(1376,136902151184556),(1377,64875548606520),(1378,1058458625931321514),(1379,76171292834334579537576138),(1380,26297235985448174767718406),(1381,9335137998015013961932),(1382,33853797224871843798024232),(1383,37783101318056363772248104),(1384,4612217505313006092368),(1385,111225787599529900205940815),(1386,30830486416546749686562822),(1387,64877696319517),(1388,1139547609688015048),(1389,75264524642109967228846280),(1390,940910601039015841510602686524),(1391,190223900885021),(1392,12550619187),(1393,12549775387),(1394,66498742309027761852973196),(1395,1062978719844114638),(1396,282279648581410686116397965330),(1397,5132066197314019215469570044534936),(1398,827042477460455760500823244872),(1399,139103053611165),(1400,138550948364315),(1401,28723585139),(1402,4169446099150707482694),(1403,1878069771875745884),(1404,14020088509751939129436),(1405,1842015679511912458),(1406,1135030266232471761),(1407,190229672329242),(1408,1121523315976626377),(1409,8966203116541158547657),(1410,132506990485703),(1411,16175169737),(1412,1117019163908300858),(1413,76171477315286115515269330),(1414,1094504467595583690),(1415,1139544311555875029),(1416,1139544311555645621),(1417,102264245280784),(1418,4612208489316651565116),(1419,1121530463808970936),(1420,134702188298408),(1421,1504313881341321230),(1422,1094498968359354514),(1423,127008761258150),(1424,25390357139784014084825094),(1425,8966180598543021744334),(1426,436899746758737942),(1427,1099011914909311157),(1428,102816082534539),(1429,129205166907531),(1430,118207768879242),(1431,563014828969910320),(1432,1044962122310992040),(1433,16175169617),(1434,76171182131347189529133243),(1435,129205167038618),(1436,132506654998729),(1437,76473487400253687496032457),(1438,534854176828936409132123234440),(1439,9335043359743427674168),(1440,1292591922296774670),(1441,7707625170669437038695704552898632),(1442,9150593986187239162008),(1443,32038452888361113923944458),(1444,7919083534),(1445,136905372598441),(1446,133055068405939),(1447,75264635255001721095913624),(1448,14020088512500852293692),(1449,1121528812595183789),(1450,136903762043084),(1451,1121523315976560841),(1452,136903761952921),(1453,1121528812259319953),(1454,136902150979737),(1455,623997044361407791259610415304),(1456,9298280542513911234761),(1457,139103993299117),(1458,1121498024121827481),(1459,1139541013624946888),(1460,1121523865061171353),(1461,76171477229690779526430770),(1462,1441220604597854264),(1463,1441220604597854256),(1464,139104932823221),(1465,1135044011537080521),(1466,531488535422451794),(1467,127006881423459),(1468,136905372786769),(1469,136905372827817),(1470,1139547611097555113),(1471,1657454962584191024),(1472,4169446099150707482671),(1473,15237573616967099367503),(1474,16174096465),(1475,13023838208638473871374),(1476,2974049),(1477,1121529911972421813),(1478,139104933011692),(1479,1288142755608256534),(1480,128104850071694),(1481,1058462474557808840),(1482,1139547611365736648),(1483,139104597401773),(1484,132506923434157),(1485,4169450602750334599185),(1486,6937391257021560563716393039151176),(1487,139103993299149),(1488,1139539913106686152),(1489,1008927826257715356),(1490,1842034374364004401),(1491,19194404878),(1492,777460801270952862130324717608),(1493,13208765037980051890274),(1494,106115221397649),(1495,1121531013698519208),(1496,1135039612953878697),(1497,1121529913046376658),(1498,1121529913046393045),(1499,1117015867454570701),(1500,132506990731433),(1501,1094477525197996179),(1502,1099011913835520147),(1503,1085459878837821574),(1504,202866405605456),(1505,4169450606599229603919),(1506,9187564043226314031272),(1507,9150666051479267909830),(1508,1121523315305160857),(1509,8966086009753687195827),(1510,76473708765688922161709228),(1511,10552546495649674813466),(1512,4169432588351825109009),(1513,1540294300385599510),(1514,1540294300385599558),(1515,1094477524124123270),(1516,1139547609419415733),(1517,1139544861915709645),(1518,139104530170037),(1519,2974031),(1520,4612167947020172214286),(1521,134702188167317),(1522,531457745338318874),(1523,139104932995265),(1524,1121523865061171369),(1525,9298280542513239957673),(1526,76171514204269013099806900),(1527,1558296054108479517),(1528,74962367014719950362837190),(1529,8375664078813198925959),(1530,134155586912370),(1531,11141234734),(1532,134154512908402),(1533,128651249983597),(1534,102816082649194),(1535,136349642924089),(1536,1058448728716075162),(1537,1094503917571096746),(1538,11745214507),(1539,129205166784558),(1540,136345952133145),(1541,1094477525802123432),(1542,4464548965583463874585),(1543,1441220608355999797),(1544,4612217506962676211804),(1545,27179311110),(1546,123709890822301),(1547,1441187618846318617),(1548,1819489987075645487),(1549,1117021358435156071),(1550,8744693553474032943246),(1551,436897547869970461),(1552,133605831155925),(1553,96218408689799),(1554,129205167055002),(1555,1094503917571219669),(1556,1049465722005479566),(1557,71032915207958055708082318),(1558,124259378307186),(1559,8634098642579275219111),(1560,32039412254177976394047494),(1561,99517816004722),(1562,1044962122311000233),(1563,114912791191690),(1564,436899747296067658),(1565,16376365180),(1566,133603213615274),(1567,1058470171071824010),(1568,4169401058206027431950),(1569,102814673166450),(1570,990879889489027212),(1571,8597119575042276073612),(1572,128108541042822),(1573,1121529913046163637),(1574,127005338452137),(1575,12550750355),(1576,1585335795895246865),(1577,226507784724560),(1578,50780788066544879878111366),(1579,19193372686),(1580,1117025214578606253),(1581,85772310036623),(1582,130302598029450),(1583,18438037404183536125165574),(1584,1441187618846277661),(1585,8523413693780588871814),(1586,1040450824424702118),(1587,114910240563337),(1588,1139544861177446556),(1589,15385116046009188368434),(1590,138554573168781),(1591,127008760782983),(1592,1288094920208867342),(1593,139102986543277),(1594,1121528814205796553),(1595,1139547611231772898),(1596,508950193299996689),(1597,911186135677808726171221499951),(1598,113259361722383),(1599,105560699969583),(1600,13577312602188029632529),(1601,64876488024086),(1602,136905372737737),(1603,1585335794821431325),(1604,1085496717980573866),(1605,927847080649941007),(1606,436899746759131162),(1607,17531121683048928624328710),(1608,9297807593624872656977),(1609,12550791338),(1610,12550791341),(1611,102816418226344),(1612,1139547061408858292),(1613,842272098110234792),(1614,8523413693231168536710),(1615,1094503917571063974),(1616,8486466149785069477952),(1617,1094503917638443174),(1618,101716571013289),(1619,121510397894802),(1620,1139547061341700269),(1621,1139539913509036205),(1622,102816082665626),(1623,102816753819818),(1624,1080977169931051089),(1625,138548934877277),(1626,9150670557278186610856),(1627,9150287705671201398812),(1628,132506722246868),(1629,1008908581582118970),(1630,10469777501),(1631,9187564022332774514857),(1632,139104396075240),(1633,36271648864101102483046444),(1634,1504261104783188038),(1635,1504261104783187982),(1636,101716571005070),(1637,16912228445),(1638,126449676312647),(1639,51989713904173907562283144),(1640,1139544862251368620),(1641,8670987641421523443850),(1642,124258908258418),(1643,1058470170803527855),(1644,15033409629),(1645,136902151053472),(1646,1080994218401956011),(1647,76171219011303095642980518),(1648,123709286932626),(1649,127005338222727),(1650,127008761045127),(1651,96218610016391),(1652,842272098110029969),(1653,788210208870621318),(1654,1067481219825541326),(1655,11745288327),(1656,130304208887976),(1657,1099011915513651410),(1658,12322861933837510909966),(1659,1085496717980590253),(1660,9187577558973266985127),(1661,134702725243019),(1662,130303873360038),(1663,1585329197751697487),(1664,8633913992245572624550),(1665,1053944579802652841),(1666,13577348635934797389872),(1667,134705611301043),(1668,702640713217318928),(1669,1085494518890528969),(1670,1085494518890528972),(1671,136905372827879),(1672,139104932954293),(1673,16711688361),(1674,139104597450987),(1675,1558304301116940314),(1676,132505379938449),(1677,1094503917571219657),(1678,1121523315976298665),(1679,7896161342680993431751),(1680,102266662445191),(1681,1099011914909302964),(1682,8560262142083443261511),(1683,8892398125847945208020),(1684,1121524415823773900),(1685,8634085101539662078048),(1686,136349643120727),(1687,1117024664621293736),(1688,1080981022584717456),(1689,1135035757279961163),(1690,7919329294),(1691,1855545176132223056),(1692,76472675432724834878128272),(1693,1085491219280551951),(1694,1135044011470176425),(1695,842274846687944858),(1696,1103511113872875695),(1697,113257281757265),(1698,131955220553809),(1699,918845935957803149),(1700,129758144315435),(1701,100949475365900790123339790),(1702,10552375365464125554735),(1703,1062978720179241074),(1704,900812294585450633),(1705,9298276039463033086162),(1706,13824811023),(1707,1139545409590984885),(1708,1058473471284658290),(1709,1008925627905581208),(1710,4612208486566060294173),(1712,1049437680969285774),(1713,15637995687),(1714,1121530462734844057),(1715,9298086833846011830353),(1717,1067481767030939814),(1718,108203214755541698524864550),(1719,9298194954321929101383),(1720,96217670500491),(1721,9150666051479267508390),(1722,8265069165717538734161),(1723,9298240006267967209642),(1724,9150639029324163661929),(1725,1558304300445851674),(1726,1630361895557521450),(1727,1135012665723953216),(1728,15772115119),(1729,85772310077578),(1730,12550594707),(1731,7600761188634916823101),(1732,1860045476150763549),(1733,15704121419),(1734,8892272009660383592600),(1736,7674777876003038527624),(1737,139104395952301),(1738,13651122103080490647639),(1739,130304678707373),(1740,1761358),(1741,136347831410803),(1742,136355683213429),(1743,136902151143596),(1744,111612980969628),(1745,136353804386393),(1746,7453326875124634099821),(1747,113643491687329515422146616),(1748,1841985993033531402),(1749,8670811983992216232071),(1750,626472622134709651906699288728),(1751,8634121186418619629703),(1752,626472622319213125292392915116),(1753,136903225057464),(1754,563016481593065532),(1755,73448811145493793745633306),(1756,123708011520153),(1757,102816082665619),(1758,1139547611231748280),(1759,1008919573410086987),(1760,16711688364),(1761,66498447125093785481150608),(1762,102265050841115),(1763,14362542103),(1764,1504330932227276814),(1765,265738769448386574),(1767,132506722099345),(1768,4169401060405050466326),(1769,1441214007528095791),(1771,157788307865629),(1772,292764765258956817),(1773,131951865233435),(1775,100953940049923780578500622),(1776,102266662445195),(1777,15101075601),(1778,136901614207129),(1779,12322888959833724805134),(1780,2351385),(1782,96218609991815),(1785,1441218405574606873),(1786,1630397080600928330),(1787,76473598089726430331855014),(1788,8523413693231168536719),(1789,113811198886023),(1790,9187573052624927580329),(1791,8892389117549044465872),(1792,132506990682257),(1793,1094498968627724434),(1794,9187573055923462873297),(1795,11744403471),(1796,70730683680983610035609766),(1797,1855545175393927247),(1799,1121529913650340019),(1800,2213875024314650247182),(1803,12953493683),(1804,139104395567261),(1805,1040455772629491878),(1806,534854781291756142804694270086),(1808,128108541042831),(1809,1558298802887548957),(1810,11745443855),(1813,626472924550591456755938697361),(1814,139104933011676),(1815,123708011618457),(1816,9335137971074227364009),(1819,132505983983824),(1822,222654258888719),(1823,139104396075216),(1824,126042102344546816499351611),(1825,73450914551752541345202310),(1826,1558304301116940347),(1827,1121528812594897041),(1830,114912858071206),(1831,139104060121269),(1832,111829992263927382047080498),(1834,121503954509912),(1835,1139547611231355037),(1836,73147907811121400690327594),(1837,132506654941329),(1838,157235464855599),(1839,1085495617529675945),(1842,102816082665614),(1843,1135043453593067613),(1844,234211372563652614),(1845,16241320023),(1846,1008923976020402319),(1848,130304678666394),(1849,21542158350),(1850,136904834941030),(1851,1121524412400894064),(1853,127007485976711),(1854,936862535503691847),(1855,119305401188449),(1857,102815948292142),(1860,1558314198265159709),(1862,1053945129088696492),(1863,995398333932773533),(1864,1121523314097201318),(1865,157235464757270),(1866,1288077327485755417),(1868,1139547609419391129),(1869,85769826607192),(1873,9335174031210079502548),(1875,1121530462130831532),(1876,131947905556559),(1877,9335174031209408135340),(1878,8707921672962383143112),(1880,132505111437481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2680cd0104a9 0x242468b444f889e 0x14e60af84d119fe 0x1ada484c15f1a2d) (w 0x1f40dc46b78146 0x39f26afc0db01ae 0x11042f64d698796 0x37362678b149b1f)) (q (w 0x17126eac3d71989 0x68c0a54bc19782 0x106c2f64ddd820a 0x20a46bd88209bd7) (w 0x37c607487129bdf 0x39423bcc7791311 0xac41374e0d8826 0x1e163c2832284df))) (q (q (w 0xb62709c2ef0c5d 0x168462c420b8416 0x385614f866498b3 0x218270fcca11041) (w 0x2c2430e88271c26 0x15a44f0836e9c27 0x389e0de8dc293c3 0x38a607e80ff0bdd)) (q (w 0x13b21e0c3c10709 0xbbc7204e338f0e 0x25bc0a64e358db2 0x38ee17f87d49c73) (w 0x71a6f5c6071bd5 0x107c2f749239246 0x16ce2d983ae9c93 0xd0a725c2570fd5)))) (q (q (q (w 0xe943334e5186be 0x19b60ff866c9ca7 0x162257bc58d15ed 0x270c4024e619b42) (w 0x27ac4eb85ea9cc7 0x320440249d78c9e 0x2f12737c7fb0f52 0x87c12b4bc59a7a)) (q (w 0x39f62928b1c9cf3 0x5340a982a10225 0x1f4c17a880a9d03 0x1f4c4c388049d0b) (w 0x21024c3c80b1006 0x1faa743c8691a2e 0x25442614e8b930e 0x3a766b585cc9d2f))) (q (q (w 0x1ac24c3c169130d 0xa4c117871503d2 0x196c215841916de 0x163454644198616) (w 0x1f5c41488211062 0x3b420c47159056 0x3b616c8e9705ae 0x2a363fd8a950f51)) (q (w 0x3a7e3fd80930f51 0x2bf2750c1690985 0x7e40e34ea58816 0xa24073827a9d5f) (w 0x222416b81e904da 0x22f43408b6f0616 0xbbc56e87930dd6 0xa2641d882102d2))))) (q (q (q (q (w 0xbbc53c89111385 0x209442988511b7e 0x23c60287ea95bb 0x26dc4678e5d0af6) (w 0x29e43958727117a 0x214c4288dbf0b1a 0x3ace4838d16980b 0x398e48387891cc5)) (q (w 0x3ad61bb81691215 0x242e0af82f51215 0x2afc41583d70a11 0x10ac2c985fc8a13) (w 0x2db4182865d03d2 0xb4a215c2ef0526 0x10ac41589c30b1a 0x345c1bb84bf0a12))) (q (q (w 0x1e5c483873b0dd6 0x140c39889290e5e 0xa2614488408857 0x140c39789071c89) (w 0xb6407484188a13 0x5a44448ea105de 0x241c49485091052 0x1cc437588bd0d02)) (q (w 0x1066281873b0e5e 0x345a284c09511fd 0x1e5c483837705a6 0xbee17d8db685a7) (w 0x13b255fc177155d 0x14126dbc31d063e 0x2e1e1ec8095170e 0x345a0e5c1cb14f1)))) (q (q (q (w 0x3acc4334eb78e46 0x19743ff862f0f12 0x17340b4858b05f6 0xbbc2648a090ff6) (w 0x19fe33f86da8c5f 0x17b413a816905ae 0xe8c27684390882 0xbbc264862f0796)) (q (w 0x1d3e1d1874e8c5f 0x149c3c38eb989da 0x2d0a317c4f50c5e 0x17342c586570c5a) (w 0x140c1e583cd07a2 0x1cbc3c48a370a0a 0x5a468b890712a2 0x18bc41088251052))) (q (q (w 0x18b627a85d30992 0x2c8c29283a91c65 0x1a040bb85ec8c5f 0x13b43c984390882) (w 0x13242c583a90cba 0x1b9436b8abe82ef 0x23b45b646d78dc6 0x193c13a82a905ae)) (q (w 0x13b421c84410bda 0x5dc46b85cd0746 0x18bc264816905f6 0x5de17784f50c5a) (w 0x18b61ec89011529 0x29da0bbc1770ff1 0x187455048ed8552 0x29de28d8d529203)))))) (q (q (q (q (q (w 0x2afe5048a9d15f9 0x1fec31688830f51 0x5a427884c90ffe 0x5de0bb8afd89ea) (w 0x1ba6a9c4f50ffd 0x202a037c00901f2 0x398c722417782ee 0x57c17d4e339006)) (q (w 0x27ec4014e6385ea 0x16341698a6c9d77 0x20144018e3307ae 0x132427a87fb0ffe) (w 0xbbc3fc4e3382ee 0xbee0b482fa9d7b 0x121456786550aa5 0xf5c3ca8247143a))) (q (q (w 0x20ac41388250aa2 0xbec17782f11042 0x229447d87630efa 0x28da123c8d71196) (w 0x215441788d71c6a 0x132427a862f048e 0x2f3a123ce3302ee 0x6a40d287fb136a)) (q (w 0x232c47d86af117a 0x91c0b484f1062a 0x13d431788d709ea 0x345c40142479c66) (w 0x154e1aa87528aa3 0x1cec398868101d9 0x3b667f88f919fe 0x12fc28283d10e25)))) (q (q (q (w 0x1b8c374890711f6 0xa4c0f485fc8cab 0x10bc32a8b6d16de 0x16442c983770856) (w 0x2ba2217c65d0cb6 0x23ec25f8505084e 0x10bc3c48791120e 0x154a215c3770856)) (q (w 0x271c2808ad303da 0xb4c1eb872f0ec6 0x20ac41488250b1a 0xbbc17882f31042) (w 0x1a0407382d685e3 0x1cac35088890856 0x174c72281691c6a 0x3b2215c82b05e7))) (q (q (w 0x218c41481690dae 0xc945bb40ed8ba6 0x2604662857715a6 0x1e243c789490f2e) (w 0xddc4e1858d07ae 0xa24076842b085f 0x13d431782f115ba 0x174c26484490a5a)) (q (w 0xa26123862902ee 0xbc62c687191a2d 0x68c0a7818b01b1 0x4c43d783cb0f8e) (w 0x1414154808f022a 0x233c444850318a2 0x1b5c350873116da 0x208417781691c6a))))) (q (q (q (q (w 0x10ae26488351076 0x112456e82f301d9 0x5a416c40ed8c52 0x1a042c381ff05e7) (w 0x13b43c983a9073a 0x3b42f884410cb6 0x91c27a84f10856 0x91c4ec84c902ee)) (q (w 0x5dc27a8db70512 0x3902076cebd0ff2 0x91e35081778db2 0xa26325853f0bd1) (w 0x17a42f582bb1795 0x274c628442b8c9e 0x20ec1be87af1962 0x18b43d44553906a))) (q (q (w 0x164e0d481690ffe 0x3b64058afd01d9 0xddc32aca5914f1 0x106620c8adc8daf) (w 0x215438cce351469 0x34ac4294753905e 0x213c30e82fa8f1f 0xb447098a3c85f7)) (q (w 0xbee3a98ebd05f6 0x1c6641a87191041 0x7a411b8d491751 0x1a044948b6d0cba) (w 0x250439d87310dd6 0xe741d482ef0a06 0x1ffc3fc84c908ea 0x1a26344874c8ea7)))) (q (q (q (w 0x200c2c682d31385 0x140439787311252 0x1062169c80507ae 0x132422487191c6e) (w 0x142c43a84750ba6 0x18bc17d441981da 0x132425b87f50832 0x142c6db84f108ea)) (q (w 0x17a217dc0ed087a 0x28242e485270c86 0x172672288628833 0x301238cc377140d) (w 0xea420c87fb05a6 0x119443a843d09da 0x142c17d84c908ea 0x174c3a942d381da))) (q (q (w 0x10f428584ed05a6 0x3643d442d381da 0x5a44678a21011e 0x140439d88bd0b26) (w 0x1ffc3fd880507ae 0x21d41d582d31c6e 0x132428584f109da 0x202c076843d08ea)) (q (w 0xb4e60d885881db 0x241c3e989091005 0x200c29c87fe85f7 0x267220cc8050fa6) (w 0xbec5ff859385da 0x1e1217dc7d30ff2 0x2c3c277831d0746 0x3a4511474d8a4e))))))) (q (q (q (q (q (q (w 0xb623a9c7d90e26 0x381c75a47859c0e 0xbec17687ad0022 0x1fec3e987f91006) (w 0xbee27a84c90ffe 0x21e20e5caa10395 0xce43c8c473022a 0x2544750840d15de)) (q (w 0x132417d80ed146e 0x197c58287908f2b 0x172420685e915de 0x22ac4a883d71d42) (w 0x72c3ca8527146e 0x13d407684c90ff6 0x2a944df41cb85f6 0xf2c4db8aef0ebe))) (q (q (w 0xddc68b86550e4e 0x1ffc0b484c91006 0xf5c36b465589ea 0x132432a88051006) (w 0x235c27a87fb0ffe 0x72e07682fb0396 0x13ba32ac59d160d 0x2c8c29283a9161e)) (q (w 0x1e4618e8ba28daf 0x109c3a983b3119d 0x254449584c3098a 0x28dc465831b06a2) (w 0x11240b489f71156 0x235c3a9c5d30992 0x1e5627e80ed0dae 0x1cbc484c9071d41)))) (q (q (q (w 0x71c14e81510f16 0x1dfc1b6840d08de 0x224c67985eb03ea 0xce42d2865f163e) (w 0x132459185251606 0x1e5427584e90646 0x13a607681cb1aa6 0x5407483b30e05)) (q (w 0x3a8453c831b00b2 0x1ca40b48879119e 0x15d446588ab1256 0x72c6a984c911ae) (w 0x24045f740e989d2 0x72e42a87dd109e 0x13a623783ed11e9 0x14fc239843918d1))) (q (q (w 0x11ca381c4f50876 0x1c0c32542898512 0xb4449d84e90c02 0x149c5878c688e07) (w 0x1c0e27a86010e06 0x19f6463867d18f5 0x2bbc2af85270875 0x192c49d82d10e06)) (q (w 0x10ee07680e90c02 0x1e4436b80cf13b1 0x382a067c4f50c02 0x3a843fd8703920e) (w 0x11cc20687ff100a 0x33c577856506be 0x192c27a84e90876 0x132407486011276))))) (q (q (q (q (w 0x172a067c0ed05a2 0x11cc29f85451ad6 0x37ac70b828301f2 0x13d43a784ef0f0e) (w 0x1f4c42587fa81d3 0x3a43f587ff1006 0x17ba074c2d109ea 0x3a42938b1d00de)) (q (w 0x3a627a879105a2 0x3a421c874f09dd 0x3a627a80ed019e 0x10ee2ce83570b99) (w 0x13d43c880ed01d2 0x212e20c87fa81d3 0x1b5c46b87530ffd 0x13d4074884b01da))) (q (q (w 0x1cbc206890881d3 0x385c3ff87a30bda 0x71c0d481a50c12 0xc4470c83151c62) (w 0x33c07484f50992 0x17b23a9c2d101da 0x76407c8bb90cbe 0x11cc2a5802d024e)) (q (w 0x13d4008855b0672 0x3e458284729203 0x17a458e85ef0cbe 0x242657789010a4e) (w 0x14b40b4809f03c1 0x1a0451b88d71006 0x3a8439589510d92 0x1fac484840d0ff6)))) (q (q (q (w 0x3b42e984c90ea6 0x1e2a0f0c2d101d2 0x29e4483872f0fea 0x1ffc40187fb06ee) (w 0x3a427a84c903c2 0x22b43c541e1819e 0x1324484c7ff0ea7 0x26042a78a1c9283)) (q (w 0xce439a858b0a8e 0x20143c58b230a4a 0x25043ff88d70ff6 0x195427a87f50992) (w 0x7844a0c0ed15de 0x2bba074c0cf01d2 0x13a423941e18caa 0x157c29f83230872))) (q (q (w 0x2e5c5c685270752 0x27ac21582bb038e 0x3a4300893b0c96 0x33e07682d1019e) (w 0x1ffc074c4951229 0x292a215c0ed019e 0x103430e889f145a 0x72c427815f05da)) (q (w 0x215441287dd10a6 0x125623a89f68397 0x5ae0b6816b0cdd 0x2bb468b80190dfa) (w 0x1cbc4a489070fda 0xddc1eb8a050a02 0x200c3fd88050a5a 0x1e540e5416d91ae)))))) (q (q (q (q (q (w 0x132417d86d70e9e 0x10f4277847501da 0xc3a0e5c0cf0a16 0x21d471b42fb97fe) (w 0x13a40b6849489d3 0x1ffc23a83490892 0x33c28581cb15de 0x1252337c4c901da)) (q (w 0x1ffc3378d1b11ae 0x72c577850b0992 0x38da0e5c0cf01da 0x10f4277866f8746) (w 0x212c21584fd019e 0x2bba27ec42b09fa 0x33c27e80ed12fe 0x1b5c0b689f68daf))) (q (q (w 0x112427e8aef0692 0x3b406784750992 0x1e54215416d8856 0x72c0b6894102da) (w 0x180421e8c6882db 0x33c0b6849701da 0x5b424d80ed15de 0x5743e940cf819e)) (q (w 0x5b627a84f081db 0x1fda0e5cd871081 0x2854434442b819e 0x1f4a27ec8410fd2) (w 0x375c6a646d798ae 0x1f6237ec81f0faa 0x315c3ec479595be 0x1fb65fd88048fd3)))) (q (q (q (w 0x212e4318ddb17c1 0x343244fc37d0cad 0x12da4a0c4e109ca 0x26766db843d1412) (w 0xb8c4dfc27d1935 0x2a0a4e1c1851d1e 0x28161bb89d387b2 0x203c40b87ab1026)) (q (w 0x3a942e7855d1386 0x270c3fb4a238992 0x2ca45eb4a2d9762 0x5b40678a2c946b) (w 0x250400881bc945b 0x4646094a5982da 0xc3c5c7819d1832 0x140c39d86eb117a))) (q (q (w 0x18dc46a82b305f2 0x1b7440987c3103a 0x10e46c742b3901a 0x1ffa541c74f0646) (w 0x1fec749887d14da 0x32c2a08031022a 0x172c19f83cb01a2 0xccc73888dd0b9a)) (q (w 0x2ec419181c70f0e 0x1324541827d0e9e 0xacc3f58941030a 0x33c2648a590346) (w 0x5b44a08abf1b6e 0x13b2068ca2d0fd6 0x2504068843d0cde 0x274a068c80b02da))))) (q (q (q (q (w 0xace3fd87a91b16 0x26fc1704a2d8ffe 0x132451649bf85c6 0x308a52cc16d1282) (w 0x241451a4a6d83ae 0x2964541ca6d146b 0x672552c16d0856 0x20c1144acf9d6e)) (q (w 0x440c64add80fa 0xb84171827d15ba 0x200c567815714b6 0x1fec26487eb013e) (w 0x10ac4a080d114b2 0x2672068c16d154a 0x10f424f84ed0746 0x13d475c499d957e))) (q (q (w 0x34452cc5270f0e 0x2a965c387a881a3 0x149c4418a230629 0x13d43a784ed0f0e) (w 0x302c7464a23819e 0x2ec44a08011059e 0x344511842b14b2 0x25044ce40d182da)) (q (w 0x3460b680d114b2 0x1c6432b876d0bf5 0x241c4c089b70f12 0x1a0c25f82fd0e4e) (w 0x2b4a2fdc58d06ee 0x23ec3b187890496 0xf5c2c6875b0f2e 0x92c53b87188497)))) (q (q (q (w 0x17ec20684f51026 0x207c4068819103a 0x14b4264880f102e 0x28ac0168b1e8bf7) (w 0x17ec5418a2c8d07 0xddc62045fb8992 0x20123b6c803100a 0x1fe45ff894191fa)) (q (w 0x1fac00887fb0ffe 0x34427a85fb0992 0x33fa2fdc0cf02da 0x1d8a4cec75b11f6) (w 0x8344e3805b1d66 0x14843a186bf174a 0xbe44ce8a070af6 0x10bc2c683d705fa))) (q (q (w 0x203440c881306ee 0x14b44078817103e 0x326c12d4a23848a 0x11cc2a580270ac2) (w 0x2e2c51a833f03ae 0x20e41be8578945b 0x33fc43145799082 0x1cbc2bc875910a2)) (q (w 0x130c3938907136e 0xb8416f815703fe 0x28b420685e70a36 0x90a516c4f50992) (w 0x36bc2b081c70426 0x3a4252cca3503ae 0x2e2c52c4a7783a6 0x2d5423283a90756)))))))) (q (q (q (q (q (q (q (w 0x174c27a8a23145a 0x75c2a64a2d8992 0x34740e34a59867e 0x28b452c8a349507) (w 0x33c2e984c91446 0x5b42fd84f501a2 0x26764ce87189447 0x205c40f88191026)) (q (w 0x35f44014a2d901e 0x140c3978797157f 0x5c417181ff0ffe 0x2ba623a851b001a) (w 0x3543958c7d117d 0x13240ab81850986 0x193c0e282c6917f 0x2ba43fd4aed93d6))) (q (q (w 0x49c2f385e30512 0x2ba64828a5b05c2 0x7fc3d38c7d11cd 0xe8c1d580d502ae) (w 0x13b474782e105be 0xb1c32784410bc6 0x9c016854b0ac2 0xcfc5c584730042)) (q (w 0x1fac067851b145a 0x3a3257ec4c90022 0x2bf42f385e115da 0x33c28d8a2d0022) (w 0x7fc55f4aed8992 0x1e5c2a8815705c6 0x1ffc281872f120e 0x2ba457684750ff6)))) (q (q (q (w 0x288c28d8a2d0022 0x3440b685fb09ea 0x37222a8c4c9019e 0x2afe3978a2d9292) (w 0x204c3f5858d0dbd 0x205c40f880d1032 0x35d42844ae9901e 0x214442987b306ee)) (q (w 0x2bb616281548a13 0x2f5a199c333038d 0x22fc1704afd920a 0x8c239840d0bca) (w 0x31bc2a689d7005a 0x1fac2648ae9067e 0x4415c833315fa 0x2ba462583ab0746))) (q (q (w 0x5a1d1c4c909ea 0x1b7c6e982910472 0x37221d5c26711fa 0x252440283d7013e) (w 0x1fec3ff85030e5e 0x11d427a84c90fd6 0x15443c384ed0746 0x33c2fd84f51446)) (q (w 0x8321d1c0d102da 0x107c35f800d00a2 0x1e1c53d8a590e86 0x15ec28d85210462) (w 0x1634217824b140e 0x206440e881306ee 0x13244078817103e 0x146122852d0ba6))))) (q (q (q (q (w 0x75c2a58a8b0ae5 0x13d40288a35067e 0xddc55287fe80a3 0xc540d488030ff6) (w 0x13d46db80510fd6 0xe8c26480cf01a2 0x61418a405182da 0x92e68989bf041b)) (q (w 0x154c42484751735 0x21041be883b0f5e 0x1fbc284437d906a 0x2afc282450990a6) (w 0xdf2290ccb118fa 0x7fc284437d9106 0xc540c281a905c6 0x13240d485208a13))) (q (q (w 0x13241be8509062a 0x13d43fb824b0fd6 0x5b406783a300a2 0x3aec3fd405181a2) (w 0x29ec20684c911ae 0x92e02885270f0e 0x55c3c4866d05c5 0x16341bb82f10cae)) (q (w 0x20121d1c5f106fb 0x27642f8880306fa 0x17a41d1880486fb 0x202c1be84651006) (w 0x13d429387fb1b6e 0x14412580cf0fee 0x1cc2028c4c901a2 0xe744a240d195ee)))) (q (q (q (w 0x3a942e7424b8752 0x7440068c490146 0x31640e3825504ae 0x1ffc67f87fa86fb) (w 0x235c46588fb0747 0x9f4140837d100a 0x13b421c84410bda 0x88427a862f0496)) (q (w 0xdf621580510992 0x1ffc3e08c0913ed 0x1324284c01111ae 0x14427a862f06fa) (w 0x201467f87fe86fb 0x31f412645218ff6 0x154e04f824c8aa3 0xb8a2fdca270499))) (q (q (w 0xeec0ab853709b2 0x1b2445e8949033a 0x27c39d872f1002 0x1ffc4fb83d70a02) (w 0x14c226cc7fb100a 0xa044e181c713ce 0x11045c585ed13d6 0x13b45aa84390886)) (q (w 0x2d3a280c2210496 0x10e42208b8b13d6 0x2d52336ceb90a6f 0x1404008866d0cde) (w 0xdf427a87f702da 0x2762280c0cf00a2 0x36dc2768b550882 0x23f44ea81828cdb)))))) (q (q (q (q (q (w 0x1fe440287ff04ce 0x39a4473466f8ff6 0xaac08c81df0b2e 0x374436f88fd013e) (w 0x2e2c13387c1038e 0x11943ff880b100a 0x7fc3fc866f0ff6 0x6042c380110fd6)) (q (w 0x19b41d4839d0496 0x33c26487f70a02 0x13d4028862f06fa 0xaae1068b36819f) (w 0x10e42208b8b1d4d 0xaac274874f09da 0x71c7478cda8557 0x11d44ec86051a0e))) (q (q (w 0x160c0c087eb09b2 0x19b41d4839d0496 0x1324067842b0556 0x18bc6db837d02da) (w 0x2f2028c05109ea 0x27c56740cf852e 0x1f5c3b5882882db 0x24c139888c8557)) (q (w 0x110603588dc86fb 0x37aa26cc3d71155 0x29b4277821f11ba 0x1ea43f5874f04ae) (w 0x1eb44e9808f013e 0xddc3ff87d30992 0x33fc6c4872e89d3 0x1ffc40184e9100a)))) (q (q (q (w 0x14426487fb0fa6 0x1d34274c4f50856 0x2012276c4f500a2 0x13b43fd87ff09b2) (w 0x13d426484e911ae 0x1443c8843a89b3 0x23c04f8c068877 0x1ffc40283d71182)) (q (w 0x10ac3fd843b0fa6 0x18c221dc4f509b2 0x1bd40e3821319fa 0x29646d7855b0ac6) (w 0x15f2274ca3503ae 0x140c3af872f0f2e 0x23f41bb848d100a 0x20243ff88030f82))) (q (q (w 0x1fac0088bff0ff6 0x4943e044ed89d2 0x103423a848d08e6 0x1ffc40189fb13ee) (w 0x28d419d87fb1012 0x139c57784ed11ae 0x1324028842b0876 0x139c26484ed0a12)) (q (w 0x14421d842b15de 0x19544a087fe89db 0x1fac0088bff0ff6 0x139c26484ed1b02) (w 0x14421d842b15de 0xb3c66844ed8ff2 0x201463c87a889df 0x142604f83ba8a03))))) (q (q (q (q (w 0x13242adc8ab0ffd 0x173c1e588d709ea 0x32a458881c70ad2 0x136457784e90a4e) (w 0x24022b1c0510856 0x1d7c74785e712fe 0xf2c46b855a8afb 0xc4416685690b9e)) (q (w 0xc54747857d04fa 0x2bbc27a84c90ac6 0x14421584ed09b2 0x13a446b89088ab7) (w 0x1a0c23944e989ea 0x1e8a0acc33902b2 0x56446b87ff115a 0x3a3c2f285e309d2))) (q (q (w 0x156c27783150352 0x136457784f50992 0x1fd4028842b09da 0x198a0acc4ed09b2) (w 0xc5226cc5e30afe 0x7d401844e99d1e 0x17a4232846f06de 0x2cc26c8a870cbe)) (q (w 0x6140d482e30812 0x71c18a833b0082 0x13d4274827d11ba 0x2cac0f08aef09d6) (w 0x56421d80971b02 0x566028842b09da 0x1804634843d0a6d 0x27ac64b41e189ea)))) (q (q (q (w 0x78424f8e990022 0x564300842b09ea 0xf9c09341e180a2 0x31a44ec84390512) (w 0xb8c62784f50f22 0x27ac15d82c319e2 0x198c1d48b551276 0x180421581e117ce)) (q (w 0x420f0c05102b2 0x337429389d71926 0x2d54325855f0aca 0x32bc0e342898c02) (w 0xa2463b85a50afe 0x13ac2738e5713d2 0xb8a144caef0c02 0xa2415d8cf1041a))) (q (q (w 0x2e345778e5713d2 0x10ac0ac860103c2 0x1c2425f405180a2 0x186c404415986ee) (w 0x8365508aa283c3 0x2fa2144c02903b9 0x159c1608bed0ace 0x1182215cbe70386)) (q (w 0x135c485443b8e36 0x13665d78aa888c3 0x131a274cce11639 0x13be35084ed92a2) (w 0x27aa29bc88902d2 0x1dac3ea455b8c06 0x9622b1c80f102e 0x15f60ee806b0162))))))) (q (q (q (q (q (q (w 0x18be1fa85c7150d 0x95a318c41308c5 0x18ba32ac2551c42 0x104c3ca466d8a52) (w 0x2112337c8331082 0x1a0e1dc83771bbe 0x1afe0cd88891b89 0x35bc1968adf0fbd)) (q (w 0x1b7e20984490cde 0x932384c4f50ff9 0xaec4c6474d92e6 0x84c6e0474f8622) (w 0x24c0cf474f8e9e 0x1e1e1108e608ed7 0x196a3cac091033d 0x122c37c47a385fe))) (q (q (w 0xa8c1634487890e 0x233c43f8b6c8917 0x327410b852a8fdf 0x3182424ca6d04aa) (w 0x6e20adc15b1ce6 0x141243fc0d70106 0x1ba1e6c3cd099a 0xe6c201406f89f2)) (q (w 0x6c0f18c5e911b 0x93c12680e500b6 0x22f4364819f033a 0x21fc06d401b8522) (w 0x21fe2d08d0e80b7 0x1bac187801b0619 0x4cc071819a8037 0x24ac0d040e3822e)))) (q (q (q (w 0x22fe6368196915b 0x2a1247ec00b1ae1 0x128c28c490187ae 0x6a485c1b11213) (w 0xe6c1e0494184ce 0x25ce1e382588783 0xee24e1c51b0eb1 0x104c4fc47078e0e)) (q (w 0x334c594878693a7 0x1a124eac4f70f0f 0x19b42e64685920a 0x19b627b8d0f0b96) (w 0x23c4ebc09f17ed 0x281e5ac828493f3 0x193a511c413098d 0x71a542c60f1c9e))) (q (q (w 0xe741c24a8b96e2 0x2afe55a8322954b 0xb62574ccaf1319 0x1fe2119c2390466) (w 0x14744014af797fe 0x9ac33d4afd9002 0xee44ac8a9484d7 0x15962b285ce8cf7)) (q (w 0x255c52e8b7d0a55 0x13bc46749598ace 0x23c4be44ef82d2 0x243648682d89607) (w 0x1f72582c41316e9 0x2c1e41288130e7e 0x2c462c1839b150d 0x2cae532835b0a8d))))) (q (q (q (q (w 0x5245a7cc150a31 0x52604180dd008a 0x2c8c26f865f1551 0x2c8e29284f509ee) (w 0x27525bbc4d71cc5 0x2e442a449d58a4a 0x95a5becd731bf2 0x6b41894b87842e)) (q (w 0x2e5e38d8462971f 0x193c2858bdb1391 0x2e9622b819a9747 0x1c340d084550779) (w 0x2ebe0d683149753 0x28da01dc03b01b9 0x2f6e2098bcf98d6 0x134c26387170861))) (q (q (w 0xcbc193895109aa 0xddc3968a3713f6 0xed423144318826 0x1cb626383b58342) (w 0x36a5f0c3f30b99 0x19a25f4c0a7006e 0xafc50649db93b6 0x440558e64857f)) (q (w 0x15742e74bed89f6 0x3016221811297f7 0x2a7a603ccbb0ac5 0xb8c52d8a77043e) (w 0x122c3284a9f937e 0x229451f448b8c96 0x27c4584a3f8b1a 0x1082458c267118e)))) (q (q (q (w 0x17bc3c68c0981fe 0x952605c27d05c2 0x24ea144c2570512 0xf942824c1b96b2) (w 0x31261eb85069847 0x334262cc4d10989 0x3262307c1c50c1e 0x137c6854c5f9c9e)) (q (w 0x7b45664c61922a 0x31a638688ca959b 0x32bc4cd859d0ec1 0x329c2f647619c9e) (w 0x276a635c12b04fa 0x34642e749db86ee 0x10e621c8c0898f3 0x302616f82210a4d))) (q (q (w 0x37ba63dce6f0ff1 0x104c6bd496b92d6 0x201c64dc7fb1006 0x329e43d8826993b) (w 0x32be23b847b0df1 0x1ce233dc0930cf5 0x1df45094cbb98d2 0x31660af8c589427)) (q (w 0x10ee196843b1195 0x3c11a82951345 0xc3c071813303d6 0x1e62007c19f026a) (w 0x284422d40e38be6 0xf7c1f18936826b 0xa562928c3e83d7 0x19ea1efc8eb19a1)))))) (q (q (q (q (q (w 0x218c41d8cb106ee 0x3c18543e38f72 0x1ee653c87d4801f 0x20624d1ce2f038d) (w 0xbb44d24cd382d2 0x1f741688825160e 0xe0c1118588934b 0x2c1e030808c8707)) (q (w 0x542383c7070b85 0xe406e4d07807e 0x342e00d873a8073 0x34363328a1b1319) (w 0x1e0262dc0fd18b5 0x1e060a5814f06d6 0x31e0a880c7029d 0x1b821e0c06d0781))) (q (q (w 0x2a644204d1d87ae 0x221454a4d2b90ae 0x1e9c2a8488584e6 0x35264c28b108aa3) (w 0x18c24e3c267138d 0xe846a34631865a 0x35362718c729a8f 0x258621d896108bd)) (q (w 0x21344aa873910d1 0x65400881108e73 0x35c656788629adf 0x21ba6b9c2190485) (w 0x24a44c086570b82 0xc326c3c6a10d4a 0x1b8c2e0882b127e 0x3626352887d1302)))) (q (q (q (w 0x20c643782671061 0x363e6588d7510a5 0xb8a446c3651119 0x37061128db79356) (w 0x1fe003807f18a9 0x32c262ac4f900a1 0x1e726e8c3cb0b9a 0x377e4288dd786ee)) (q (w 0x160c0ff837108c1 0x133c50244618b0a 0x99c2c688288b0b 0x37be2e285bf1062) (w 0x21bc3f1809f1095 0x322c155484b9076 0x2e9456f42ab9042 0x2e96483887d02ba))) (q (q (w 0x10d42fe4df98dc6 0x1e8c149865d0476 0x1a643c4817f02fa 0x187c311815d174a) (w 0xbfc18681e909ae 0x8ee6fc87f91406 0x17f60b486f70339 0x22f44df87950fd5)) (q (w 0xf94592873b02ae 0x342a1f2c4cf18a2 0x1fac4f6850504ca 0x20145048c950796) (w 0x133c0e080b907ca 0x2c5c25282c687cb 0x7147238603153a 0x1c0405246f78382))))) (q (q (q (q (w 0x1bc425f84c30b1a 0xf8423b844b1686 0x14142818cff07ba 0x188c395873b0f26) (w 0x1f02052c4cf0c3e 0xa440df82af17da 0x1fac4638dd31c7a 0x67c0ab8163137e)) (q (w 0x29437588bd0336 0xf943d486f7100a 0x202411681c11cd6 0x1fe422483930c3e) (w 0x98400d42af8ffe 0x26fc14986730fd6 0x66437589290cd6 0x1cec398805d02ae))) (q (q (w 0x115c5058c391452 0xabc08e8451023e 0x39ac3fc87ff099e 0x282202ec22d0382) (w 0x55c28042619c0a 0x65c0c889350106 0xabe0d384e1021a 0x29ca1eec5011269)) (q (w 0x341ee808313be 0xabc0d3817102de 0x27c49a4171811e 0x6740b889bf0fd6) (w 0x20241c982610382 0x371c22c8e6b0c3e 0x25043f541718892 0x5c40ab8199137e)))) (q (q (q (w 0x98440281c1117a 0x187c40484490726 0xf6c1dd41719cd6 0xddc3dd8802855f) (w 0x11241c98e6b06e2 0xf7438284c687bb 0x5c4387872b126a 0x1faa0b8c45908ae)) (q (w 0x23c04f83e19cca 0x330a22bc93507cb 0x16344e385c106a6 0x1aec0e780010422) (w 0x78c35686ab0d72 0x374c3a6897505f2 0x1a944c08267118e 0x60cf887d0dc6))) (q (q (w 0x31bc40183dd154d 0x13dc12d82950ff6 0x84c51a8b2903ae 0x1a843ab80010fd6) (w 0x20140b88457033e 0x1f4c1c9805d04c2 0x1894224822d1012 0x39ac3fc823b0c3e)) (q (w 0x5c66258a8280bb 0x22f43868c710779 0xddc38c875d0eb6 0x13dc3fd89d51006) (w 0x78e22483931cd6 0x55c4808a9f0ff5 0x67c0ce8c7108a2 0x78c3ff80a5117a))))))))) (q (q (q (q (q (q (q (q (w 0xe4c30f88091cd6 0x39d44c841e38892 0x146c29281e3100a 0x194c3128e6b02e2) (w 0x11241c9861f1012 0x194c2ac899082e3 0x39ac292861f1012 0x1ffa0f1c4490726)) (q (w 0x29438c8211926a 0x2014133801b0eba 0x146c292880303c6 0x78e22483931cd6) (w 0x23da1dec9251791 0xef46e3800105fa 0x99c00d80a50ffe 0xe4c30f88090c4a))) (q (q (w 0x272c53140018892 0x20145e28a5d1a36 0x312c0e385610002 0x194c0b887eb03c6) (w 0xe4c30f88091cd6 0x2d6c3fd40018892 0x5c63f589ed013e 0x15840b881d319bd)) (q (w 0x78e0e9825882e3 0xef62248393011e 0x80c609811d0335 0xbe417e8017037e) (w 0x1bac36488bd061a 0x5c0528210802f 0x18947358ca31006 0x11241c9880504ce)))) (q (q (q (w 0xf2c0d580da8407 0x1dbc05289c70ffe 0x5e1338625002e 0xc8c63683a90329) (w 0x1e34756816f01ea 0x2d5c112800d0bde 0x200c2928d77114e 0x80c0ea81f3002e)) (q (w 0x27b404f809b0ff6 0x5c440283bd0fd6 0x39ac32981df0ac2 0x11241c9861f1012) (w 0xd146254017811e 0x28d45f982de8137 0x71c13e8c4b0136 0xe4c000808f002e))) (q (q (w 0x187c22488090fa6 0x1fe411d805d1cd6 0xd3c2df40018fee 0x7144c640178696) (w 0x26e72f8cb880bb 0x29666e805d0b69 0x5c61eb8a7d19fd 0x10d42ff87771599)) (q (w 0xc3c0998235052e 0x231c3f541338616 0x84630085e88407 0x1b4214bc21b1911) (w 0x186c3b242f998aa 0x1fe0e0807e861b 0x32fa1a2c5d31cb1 0x188c4e943bd8582))))) (q (q (q (q (w 0x1be080806e87bb 0x10ea071c61b01c5 0x7143b041018c4a 0xb4e16988a0886b) (w 0x278221dcb091169 0xc1c33e4451863e 0xef60e083bc88af 0x114222cc6211c19)) (q (w 0xfc431743ff87fe 0x11460d88e2a87e3 0x10c223bc6251975 0x68c0a444318c46) (w 0x10be267842e8293 0x15b2057c0af1bd9 0x15842934501863a 0x199421c85ec8b83))) (q (q (w 0xea45c645ff85c2 0x18042af83230cca 0x19f60d180d28c5f 0x1aae04288950299) (w 0x7fc4c08b7f0b0d 0x2ac447386a506e2 0x1ab613483db033a 0x18963128c691a95)) (q (w 0xec46df81690cf5 0x1f7c26e862c8d77 0x1b46430897b0f6a 0x1eca03fc06900fd) (w 0x322c27746bb8d76 0x133c53846f1901a 0x1bde22485070a0a 0xbd43f08acf0fb1)))) (q (q (q (w 0x1ffc4a88e8702ee 0x5a44c188cf0d42 0x260c382c5630e03 0x241c50a88028eb7) (w 0x1f4c3b0c5030e5e 0x189c29685268ecb 0xdec20686770bd2 0x13142618015022e)) (q (w 0x27dc3f4815d0d9e 0x1d9441c87c70fb2 0x18a427c85d30892 0x1cbc483873b117a) (w 0x26b412b40158a06 0x189e006822306f7 0x33cc292841f14b2 0x251c6938d768ecb))) (q (q (w 0x11b400688930446 0x182c3048b0b083e 0x1dde2928a59038a 0x33dc0e3855d1869) (w 0xa546f0868c8f27 0x71c10b8c951956 0x30dc2c347958a4a 0x168410b88e50b9a)) (q (w 0x23746f583228f47 0xcfc6b5806b0b52 0x74c2e58bb10672 0x130a3efc55d12ba) (w 0x5dc372477b8ef6 0x233a372c2ef16de 0x2a1a123c2ef048e 0x2c442e647e98b72)))))) (q (q (q (q (q (w 0xb8c58e48a18b3e 0x7fc14a800b1356 0xeec38786c904a2 0x2fec1e58d99013e) (w 0x328c44981c9064a 0x16843f581c70aba 0x13e4543841b0f26 0x370414147938642)) (q (w 0x1e4c56383850016 0xc8427c8b0f0f1a 0x202c66c87988f27 0x36dc61f48b591ae) (w 0x2a1c2c588b491cb 0xc8427a84f90f26 0x17a42f88bb5161e 0xbc12c47938836))) (q (q (w 0x49423988b58056 0x251e10f8c9291ef 0x1bc00888f7001a 0x3364405497589ea) (w 0x1e2c1e5857092f7 0x25d44bd87ff0a0a 0x2c7446b88a50e5e 0x13d45da832109f2)) (q (w 0x1bc58787930836 0x15c6610831f0f1a 0xbbc0b4861d1495 0x204c4278855104a) (w 0x7e4164461d90ae 0x152412c80b1018e 0x18dc4b18e3a92eb 0x2dac3fc89c79016)))) (q (q (q (w 0x12c0d189831397 0x74c3bf8151029e 0x2c7400580f912ea 0xc7c27c801114b2) (w 0x2ed43c682751842 0x106c2f4844509ea 0x20123bfc571161e 0x25243fd88031baa)) (q (w 0x6524bac78b0e5e 0x35743e989d38106 0x2ec40e387f91016 0x1f4a4f0c97b15ee) (w 0x6443fc880b1aba 0x25ec4ba89e1037a 0x38a407c8473064a 0x315427c8b1d15ee))) (q (q (w 0x13d45da878d1842 0x106c2f484450be2 0x1dfc2b88b0f0f26 0x27865788e868eff) (w 0x5e40ba8063032d 0x282e166831082eb 0x1c1627a84f90e09 0x282c538cbb112e9)) (q (w 0x13d45da84f912f6 0xc9458785710f26 0x1dfc58e80f908e6 0x29ce610841b0f1a) (w 0x172c3fd84190fed 0x96412b854319e2 0x704008898b0162 0x8ac626498b8fea))))) (q (q (q (q (w 0x29cc008898b038e 0x2400580f908e6 0x13d427c877f163a 0x1e4c20d878d1842) (w 0x1dfe27a87ff0ae2 0x23724c5c2ff0ff1 0x1dfc2b88a59128e 0x18dc3e24a738f1a)) (q (w 0x1fe23e7c7d10f9e 0x265c4174a7d981a 0x2bdc3e78a7d10e6 0x2ec454d8a708f9f) (w 0x25b2439c0111416 0x72c0ab809f159e 0xccc10c82ab05c6 0x153401684728397))) (q (q (w 0x2ec40ec42ab867e 0x25ec0e587ce92db 0x25b42a4855d038e 0x2374515832512ea) (w 0x1fac4bd88730556 0x1dfc6a98a730022 0x17a42f887930ae2 0x3084587878d176a)) (q (w 0x13d427c831f0836 0x28ac0e98c968397 0x72c53d846d0a9a 0x15c60e984408557) (w 0x2ee40e3477f992e 0x25d43c9cd930b52 0xc9419c83230d3e 0x315427c877f1456)))) (q (q (q (w 0x318a3bfc2ab0396 0x13e434f83230f0e 0x2f1c239469f8396 0x199419185e50672) (w 0x2e04402487398aa 0x202424687fb1006 0x200c57a880492db 0x1f9a4bdc48d0ff6)) (q (w 0x1fac4bd84d1146a 0x22cc19287c112da 0x49c27c8873063a 0x1e4c19149978502) (w 0x315434f89970ebe 0xaae3bf82ab0396 0x1a7e2f4864308e5 0xae40e38c951455))) (q (q (w 0x162c6c3819c8eff 0x1fc6b98c7d0f4e 0x260c10c82e302ae 0x1ad418881b90fd6) (w 0x153c2ac85430c8a 0x3254598407f8be2 0x11b42f4821100fe 0xc8c19980810efe)) (q (w 0xae458081c711ba 0x72c27a84f90556 0x13d464a801080ff 0x442b8807f038e) (w 0x13d43ff84f500fe 0x1f4c04180d680ff 0xf2c1ec87110f52 0x7fc14a8dc91006))))))) (q (q (q (q (q (q (w 0x2544362870b04a2 0x8463fd86a10d4a 0x315c0ce86750fa5 0x13e43fd83e50422) (w 0x8462a681c918aa 0x652155c23d0ee1 0x842155c2ab174e 0x72c0888c6f000e)) (q (w 0x71c3ff80230502 0x1fac19f854d03aa 0x13d403f8a590022 0x37bc04783e080ff) (w 0x153c4aa83d71a56 0xf2c1c383ae83ab 0x162c260893d0112 0xc1432b882b127e))) (q (q (w 0x1e240ea84cf15a6 0x131c39389070e16 0xb840ab854f06ee 0x218c38184c283ab) (w 0xb840ab81d507f2 0x130c488889e83ab 0x672108c841099e 0x7543b788bd07ca)) (q (w 0x191419183110422 0x3154580890f0ab2 0x55c2f585f10a5a 0x1034236854705c2) (w 0x75627c84f50bde 0xa521f0cd970ccd 0xb7a260c9ab0436 0x131c39389b71bea)))) (q (q (q (w 0x215c3c7885106ee 0x156426081d5106a 0xb840ab83e10c32 0x151c2a681f5038e) (w 0x17bc2f5840d08da 0x315427a84f900fe 0x8544f3407f8396 0x75634e81791456)) (q (w 0x203a260c06d04ad 0x133c530457182d2 0x19d66588af119a6 0x1a944c08a1d07c5) (w 0x162c33a8211033a 0x23c0518409075e 0x20451584c100ea 0x7d40e3854f000e))) (q (q (w 0x255203ac54d0a8e 0x133c38583771a56 0x6743bd86a507f2 0x15642968211013e) (w 0x56440b4081921e 0x27c1eb8169099e 0x15640408af119a6 0x1d40064159921e)) (q (w 0x17c42068a59142e 0xc8c2f581d5121e 0x71c2ac81cb1602 0x11b42a6854703ea) (w 0x315403f85ef083e 0x15c203ac4f909ea 0x1d43f5808102b2 0x151c2f585f1081a))))) (q (q (q (q (w 0x13d403f85ef08da 0x372c37e407589f2 0x16c0ca87f318fa 0x31bc01181110de2) (w 0x3400887eb0622 0xe841c081ff042e 0x1eec39283710736 0x754487840d00ea)) (q (w 0x2c0419185eb0c8a 0x7d40e385590396 0x107c236854d0a8e 0x13d462a807f0bde) (w 0x35bc3ee407589f2 0x169c23083a1042e 0x1bba040c7bb0e4a 0x26dc2df871907a6))) (q (q (w 0x131c26987271302 0x1e3c4288dbf05e2 0x215c42981690102 0x75403a88351026) (w 0x243c2ac83230712 0x13d427c85d31602 0x1fc29681cb18aa 0x17ac2f8841f081a)) (q (w 0x151c0fa81c70a9e 0x1d62f7846d0a9a 0x323a040c1691af5 0x15ec04e809f02c6) (w 0x2a6438b8081098e 0x1d8c4a489070f2e 0x2014333858b143a 0x200c3fd83771b26)))) (q (q (q (w 0x153c20684f90ffe 0x15340fa81c7045a 0x2d8c27a846d0a8e 0x7d40e380750d1a) (w 0x17bc23685470a9a 0x1b94407407598aa 0x1fc5e54159906a 0x150c32841d580ea)) (q (w 0x1a7c2a3422d88d2 0x1ffc4b687c08703 0xf4e1158c4d0fd6 0xf8e0b4890d119d) (w 0x5441e98df70ccd 0x18040e3855d03f6 0x2c7c1918c730a92 0x7e463981c688c3))) (q (q (w 0x1534191846908c2 0x13d427c8b1f0a92 0x3cc00581cb18aa 0x1d403f8b1d01f2) (w 0x2afa230c1d50bd2 0xa541e944c18ebe 0x7040e98011044e 0x71c639887287a7)) (q (w 0x180423084c107a6 0x72c62a84f509f2 0x2c7407c800b0bd2 0xf4e03a807f03aa) (w 0x118604789830e09 0x2c412980c30485 0x130649986da8187 0x206216ac67f05a9)))))) (q (q (q (q (q (w 0x204c40f8817085e 0xbc216ac2d5101e 0x205c40c87d502ba 0xb6a178c80f103e) (w 0xbc40b487ff0982 0xebc0ca83cb1306 0x30c12b81ff047a 0x13e41c384f518aa)) (q (w 0x95c0ca84608187 0xc540618cf10482 0x76462a84f5058e 0x1c544b1899e8187) (w 0x13064c182f102d2 0x13042a6c0890329 0x13d427c80c316d2 0xa52061c2a918aa))) (q (q (w 0x16b42e5455d842e 0x150c116855d0186 0x30e23484f903b2 0xb542b189630ff1) (w 0x7fc18a818f1306 0xebc12a83cb0196 0x96404780b1010e 0xe1c62a84f519fa)) (q (w 0x261c178422d89f2 0x153427a84f91306 0x8b662a822d0fd6 0x31f447389a91b89) (w 0x13402d89830f4e 0x1fac05b8311032a 0x22341d081ff0022 0x1eec14a855d06e2)))) (q (q (q (w 0x15242ac8645045a 0x71c19183810186 0xf4c53d82b91602 0x2c71480f301f2) (w 0x17a42f88b1d0012 0x1fc03a827503aa 0x72c62a84f509f2 0x1fdc6c488ce80b7)) (q (w 0x4440ca87a718fa 0x37044d589ad1abe 0x9041888c3f0016 0xdb4543858b19e2) (w 0x7042b7831d1b66 0x1d63f580110a9e 0x25c40ae81830fb1 0x1e9c63e88e7100a))) (q (q (w 0x2341d6858280ff 0x1fc623898f1a8e 0x7ec0ff854f0372 0x1fac00889830622) (w 0x1d40e38d771a92 0x72c02d83bf0c8a 0x1fe27c84f518aa 0x1cd44a489810e79)) (q (w 0x1fec061ccff0e5e 0x13e427a87ff100a 0x2146368a8683ab 0x8b60478c7d01ae) (w 0x1e8413488ff0ff5 0x133c41842959962 0xf5c14a8a5111fe 0x22f425d819c852b))))) (q (q (q (q (w 0x160c2c58a1d0ede 0x366414a82b986e2 0x1ffc116880503aa 0x71c0ff81fb00fe) (w 0x1fac03a8d771a92 0x16c0e58c5509f2 0xefc322854f09ea 0x1e742678af080eb)) (q (w 0x20143ff83d70572 0x1ffc061880480ff 0x1fe27a8d9900fe 0x30e0e382170511) (w 0x75627c878700fd 0x8b65f18e490225 0xa5617781691109 0x214c47788130f66))) (q (q (w 0xae60d1883510ae 0x21bc40c82471055 0x2e4404781d485ab 0x16c2a780750186) (w 0xeb41d0858280eb 0x23c06b8e9e8703 0xe7c10b8d490702 0xf4e27c865116aa)) (q (w 0x9622a1ccc90185 0x23cc1e9849b11c2 0xf4e04785430ca2 0x201448085331001) (w 0x1ffc75485a7915e 0x194423a81d51b32 0x1bc2f745ad89ea 0x14cc4a64675883e)))) (q (q (q (w 0x260c36885051156 0x4440bc80a7032a 0xc741c08675001a 0x36643ff8ea90fd2) (w 0x191c2a182c503aa 0x7046bb82230b5a 0x13e43c383d30186 0x13d402d81cb18aa)) (q (w 0x22c440241d5877e 0xb046cc87f907a7 0x7046bb81ff0552 0x1b2401c85508a67) (w 0xc440dc85030e76 0xb7408881951306 0x17bc5248281114e 0x14cc328847508ca))) (q (q (w 0x1fa40ff83810ffe 0x13e40e08d771a92 0x13d400881cb18aa 0x33fa01cc1d50fd6) (w 0x14ce6cc8a991296 0x20144c185439aaa 0x2434e8111032a 0x440e58c5509f2)) (q (w 0x1fa2d6c7eb09ea 0x32c423a8d990b4e 0x3406b867518fa 0xc742d680b7009a) (w 0x28e45888a8706e2 0x87411e823f0ffe 0x13d4008805b0436 0x1fe27c81c70fd6)))))))) (q (q (q (q (q (q (w 0x260c40285430ffd 0xdc40338111032a 0x30fc2c4800b1356 0x443f5803900fe) (w 0x72c62a807503aa 0x1d4a01cc4f509f2 0x1fa41c081951306 0x86c16e81110ffe)) (q (w 0x37043c38c3f0022 0x29ec46b8d23083e 0x13e401c868d0c32 0x13d402d81cb18aa) (w 0x1d61bd8c3e8073 0x370c4c188a30a09 0xf2c0188d99022a 0xdbc4ca80b3037a))) (q (q (w 0xcec32887ff07fe 0xef41918b550082 0x16c62a80090222 0x72c3f584f50022) (w 0x2a1c2d081c70ace 0x1fe27c80391142 0x2de20f82810bdd 0x1cec01886c90049)) (q (w 0xffc4da80b318fa 0xcec232846f0ffe 0x1fc1918a7b0082 0x89c0ff80b7001a) (w 0x16840e381cb187e 0x4427c88a1150e 0x9601c87eb09ea 0x31f437e896307c5)))) (q (q (q (w 0xef41ff8e270ff2 0x1864206846508da 0x71c62a8d23163a 0xc8c3f58a870b42) (w 0x44427c80391142 0x13d400881cb0016 0x106012822503fe 0x1fe34682e30505)) (q (w 0x64437e81690f39 0x383c0de82e71b32 0x173c1e5807f077a 0x119423683ff18fa) (w 0x26ac3f58c55081a 0x13d4008800b0222 0x71c0e583230ad2 0x13e44508a870b42))) (q (q (w 0x1042c483710072 0x238c2394041804a 0x49c0208a7b16aa 0x1c00583230ad2) (w 0x72c27a8011004a 0x2a1c2d081c700b6 0x9627c80391142 0x2434e818d141d)) (q (w 0x2c404581bd011e 0x34643ff822304b2 0x2d2c65281f10796 0x25fc50383bd0ca2) (w 0x348c19186190ad2 0x943c381cb09ea 0x228454385a1038e 0x214a012c4f90072))))) (q (q (q (q (w 0xdbc45d403985aa 0x1a603481788083 0x207c434837709dd 0x91c414407f9082) (w 0x8540bc418d902e 0x1cc20bcc257032a 0x5a44d285051d2e 0x102433e898305e2)) (q (w 0x8fc11e80410796 0x122c0e0828903fe 0x75632882a90382 0x200c39789070101) (w 0x260c28282f10ff6 0x75444187ff043b 0x8f402083cb0812 0x13e44dc8289047e))) (q (q (w 0x1060e08c5509ea 0x1ffc0bc8cb10439 0x35c27a8c550222 0x29d41b28289047a) (w 0x2c7420684650082 0x348c2f886190012 0x13e40038387192a 0x72c01281db005e)) (q (w 0x16c0ee80230052 0x2b4c4f041798382 0x1cbc39a89071302 0x141440287fb1006) (w 0x8764c08c7a83ab 0x136c38e42238e6a 0x89e216809300fe 0x141c11385710421)))) (q (q (q (w 0x32c40ea87a10446 0x341c0a9822d0572 0x8f406b8179025e 0x153c31484490512) (w 0xd2427a86450622 0x11940208a7506ca 0x18640048b1d081a 0xb464a8d230be2)) (q (w 0xbc27c8007070e 0x76c0ee80230052 0x72c02d80250382 0x106267807e8053) (w 0x1c720bcc7fb0126 0x1e82111c53d069a 0x204a0bcc2b302f2 0x89e41a88510d76))) (q (q (w 0x391c5a983cb02f2 0x2c7430c840d0052 0x7740048c951a46 0x72c27a84f903b6) (w 0xa60e0802500b6 0x5e60478c7d17ed 0x391c0bc80410565 0x332c0ea42b38ffe)) (q (w 0x13d427c87ff0566 0x348c30c8029004a 0x1a7a0eac54f0396 0x2c7400480f91ca2) (w 0x13e40ea840d0bde 0x72c691861900b6 0x260c57c89e083ab 0x286440242b38a9a)))))) (q (q (q (q (w 0x1cc448389290566 0x1ffc28388030e5e 0x13d427c847516aa 0x18642f8802518aa) (w 0x3cc0ea81cb1a46 0xace58e8e290bde 0x1cbc0ce84b919fd 0xeec3878949117a)) (q (w 0x13e444181791b32 0xb5640284f50ffe 0x1c1404789d70ff5 0x13e416382d51306) (w 0x2c216ac1c109ea 0x53412c84c10346 0x173c16a801116d2 0xaa4192836106b6))) (q (q (w 0xacc328806f08e6 0x3cc004800b01f2 0x10342f78b1d04ea 0x9402d84f509f2) (w 0x348c30c85f10052 0x1a2159c1d50396 0x1b41c342d59c52 0x391c0bc875a80db)) (q (w 0x23c12c8e8a86c3 0xd8438282f102d2 0x9427a84f91306 0x348c30c85f10052) (w 0x362c29943618396 0x13d44028d990ffe 0x1414522807e86f7 0x89c0bc85f10566)))) (q (w 0xa469183611106 0x162c27c84f5004a 0xf2c18886450b96 0x940bc837b16a6) (w 0x18641b0888309f2 0xdee01481cb1a46 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864759855918538810),(1,34458149229023189350547495),(2,2140056527769685803014),(7,6491079259499060065926141603659786),(8,15033811097),(9,16980517099),(10,41377170878458386737659304094605213784),(11,1657386792527667271),(13,1950094376000937998),(18,9298253517066849673396),(20,76171292771273186215305383),(26,139104396075228),(28,623995230898819314534237208590),(29,7674750846158937096327),(32,623992509561175395587460841486),(40,133605495595214),(45,1094501718212403380),(46,133053457735850),(50,102816283852946),(52,102264984453263),(53,11745411211),(54,128656686538895),(55,8486475169636828995731),(58,1058470171071865002),(63,76170960639791920218521614),(64,1558304300445851707),(75,9335110965419515945117),(77,1085491219483164841),(80,23575750664013640577925126),(82,8929305125893824938171),(84,113809252556943),(87,113811198910599),(89,113261375783055),(90,14362542231),(91,1094498968694907027),(94,37478951172067865624117276),(97,1058472368350290088),(99,65288783350142316842197135),(103,37481017220918218510893084),(104,13023964329771623342172),(112,1121528813870317752),(113,563016481593196636),(116,1139534415615697111),(118,1277979),(128,463919145969901590),(144,3172948079714691530758),(148,1067482319538315442),(149,134156727574675),(153,29233155019745348915992036982754564240786476703766),(154,6936876264897720742038662235111430),(162,127008761127081),(164,68009752032118603607384209),(172,601706566539489529458495856688),(173,292766414593564686),(176,213858971246598),(178,2176950012070290743302),(181,216057994502150),(182,481935742965506074),(184,500954132654754361014874962027194071244872),(186,8117405149934226931858),(187,15385679000909203865659),(188,113260838912015),(192,1058458625931436205),(193,4169432588352093806640),(195,117657878806671),(196,121508115734677),(198,601709588337529731969444487182),(223,222104838832168),(229,1094498968695120052),(230,9335151513212546629803),(234,5111768929407581530897960989466704),(240,16643973235),(241,127005338443918),(242,136902150955161),(243,13282196230454150496295),(245,1747449987371507729),(256,1139547061408858291),(257,1441247545854009400),(258,136355683942519),(260,3416435),(261,11585037196439035527179),(262,563014831788646429),(264,5111761502068838957851722551771162),(270,15680813439826271535208),(273,487304290244302509309838226948725045248024),(275,70730425516644616083603536),(278,606664069832274635219849674901),(281,1414190210337841178),(285,864759855918538781),(291,8965680623106939904014),(292,3288653839),(293,1058467422225785007),(302,104576326562176978068389894),(304,1121529914053157089),(309,15089729414860783288337),(311,1441218405574451217),(317,4206091864026900660242),(322,1121528812863299737),(324,126455582638248),(326,9187451429043555442842),(329,14020966716625669070901),(330,4612194968620352626705),(331,1085496717980688557),(332,85771570864144),(341,86446313512106666805592078),(343,12322933991431280402446),(345,5111768927291555387595050124468304),(346,2361439975203838165016),(347,68725987008571),(348,5111761499046524724102312936808544),(351,106114214764697),(357,136352328261784),(359,136352395272344),(361,931005871798913197877985361976),(362,1094498966748487823),(372,1121529912375025817),(376,5111761502068839273136134342541370),(377,172627352576042),(379,132506923409553),(380,134156727894237),(381,1441288230401482800),(386,1711436585662947388),(390,13651153631026661179442),(396,531486885416665136),(397,64877696229402),(409,842272097640358027),(410,30830781564451929039388678),(414,15436013655),(418,7895724436335620603946),(427,139104060317896),(432,623995230382269944774786392220),(436,75264635291046463315312792),(445,5111768927291555419123546521444444),(446,4169319980766807113745),(447,1085496717980852429),(449,1058470171138973835),(453,8117346603139205382289),(454,53332488675387),(456,16711688345),(457,15436791927),(459,21543223310),(460,129661279064764051601571852),(463,129207784546474),(465,1585390227962077276),(469,435611610307806968107820274095735599087656),(474,6937292221817864303946193541742614),(478,136905372475561),(479,1121530463943221474),(480,14027415695),(486,193520556695629),(489,8854792975489033429034),(494,63228093325338),(495,1139544862251368619),(496,1139531664554606765),(497,32989308600334),(498,102815947677711),(499,10470252679),(500,132505379938511),(501,133056343752823),(502,102266997989527),(503,13356370509719402930223),(504,8892389117548709028049),(508,1135035756072149085),(511,72845750544066088493457553),(516,1080987069898670224),(517,1008923428546789520),(520,108203214755541697383768079),(524,8855491120849161412667),(533,1121529364297031849),(535,69820078277728850502344764),(536,563013182521270351),(537,37481165033591828967596120),(538,9335137971623983227054),(539,119311374639250),(540,121510397894811),(541,931005871798895159290219675704),(543,9298280541963551178924),(544,8965959891371196465286),(551,886400735277397600363675836439),(552,76473745672679621185970321),(555,510065452324945934145810792495),(556,13651108587333000814642),(558,96723363809133160428929071),(560,623995230677458398294106669199),(571,481941790816600143),(579,1837521980254421017),(581,9187523502581048737944),(583,64877696311321),(586,119304931254364),(593,123709622419609),(601,1117015867454570648),(602,517962341498183702),(620,75264598406561666725937320),(628,8966135557047914545298),(630,229253677924378),(632,138553499295900),(633,1585329197751664657),(638,104581381609634146198454364),(640,1117024664621465805),(644,1504246261309030447),(656,1585399025263820892),(664,6899861494274374975636),(665,7932608911785488629774),(666,1121523315305357481),(667,45084943278102),(668,4169446099150103339037),(669,108203214805083494590242854),(680,91282754745906969293742122),(681,1360130521396797482),(682,7627077364375673550625158113984584),(685,1121529912375287977),(686,73450914551748141218373770),(689,70729761343769473827946510),(690,136905372598473),(700,896344759624742151614636867626),(702,8486430111648174964870),(706,563008783803605009),(711,279807396055062014498382626822),(713,1855518784564428829),(716,1116976278458261527),(717,37480722275694266527842348),(729,5111761502069355881076333819035788),(736,1121524965713928361),(740,104580938887724695827374139),(747,114860719424487788795879453),(750,1695830),(765,11142914320168420458510),(766,4206339590044959236110),(767,9335151513211137122482),(775,1139547611030438069),(782,623996741687158951346514427954),(786,4169428079254035374094),(787,1058470168991252614),(790,436899746691629073),(791,9335174031210549403860),(792,103367511526622777727115286),(793,122417759324490955542503496),(795,4612231007314788229180),(799,36574359997414817252704312),(804,131957033476281),(810,128108541108394),(816,76473745654662473696542925),(820,3473526),(821,213856219643910),(822,9187568552324171129057),(823,104581381519562153650970702),(824,218254266155014),(825,213308745809960),(827,222652312666118),(828,224851335921670),(829,360331405865205777),(832,3547451),(833,100953940049993599566864398),(834,1094503914617938054),(835,66498779112442267255906444),(836,2957581),(839,3481873),(840,3547409),(841,2269453),(842,64875548573744),(845,139101979648157),(846,12483518599),(851,7919058958),(852,2351222),(853,4361114253053664262018694674227336),(854,71028561222330333203144718),(855,3539062),(856,220455571390504),(857,3187043),(858,102816082608267),(859,129204361502859),(863,157242646298646),(864,34156139369243293977493518),(865,74962367014719950362878150),(866,3481903),(868,3547439),(869,136355079839911),(871,53332219764758),(873,102816485367922),(874,9150639005139001606187),(875,19194413070),(876,3416379),(878,927843781712404495),(879,856730677998548973067457716295),(880,36574175471427284195803161),(882,8965680623106939904048),(883,1523739),(885,3547457),(886,3187015),(889,3285347),(890,1139544312495554741),(891,12987642818567015686224),(892,224306009833544),(893,3285353),(895,9335174030110903369933),(896,623995230677458393344290283534),(898,623995230677417849952527941646),(899,34156139261164601313984526),(900,1843286),(901,3481935),(902,3514703),(904,1558304301452484637),(905,34457559077345613054541842),(906,623994323983012609882535231547),(907,190222692925451),(908,13356005721448725102671),(909,3514711),(910,36271058496239748084465688),(911,531486884946960457),(912,2842945),(913,2842911),(916,3514715),(918,7018560560292899092699414251388950),(921,15436013683),(923,4169450606599229636687),(924,55500380607805228236394189026658746447),(927,1441187618846343197),(930,3023207),(931,3449191),(932,3481959),(934,216198623455789070),(935,1121529361075757231),(937,74962256181087483458232412),(938,359045533425057482576933109782),(939,3416427),(940,3948044635120364806186),(941,623995230677458393346304344078),(944,8633513126243366199325),(946,9003105611887832391855),(947,1697919189174255696),(948,16980344949),(949,157235464552465),(950,8855491051025609646094),(953,3449203),(954,106114214789273),(955,614092315158176105130213417135),(956,531460493916102673),(957,50583038017550),(960,66800678634040638034854036),(962,11585343441213696720911),(963,1058470171071963311),(965,106394622792125097779667036),(966,133605831123122),(968,123160135016604),(970,614091710400100364491519549608),(971,3383659),(972,563014832392863836),(973,3440758),(974,360331405865205774),(975,517970587902730319),(976,1134986277444886544),(977,1085496716638412973),(979,1080969473349263407),(982,481938491744428046),(984,571996610354788230786503475374),(988,12765984654305782218780),(989,1094503917571096749),(996,9150621011629736509529),(999,623996740284882100784003252284),(1007,73451135926201571194822825),(1012,76171182131347189663367340),(1014,131957099831405),(1015,562985691509096462),(1017,1080959577744744497),(1018,12953297049),(1032,963872585039691799),(1048,9298239982621621100591),(1057,8966171588593578360978),(1060,599232802376341099175820443793),(1061,76171182126832591563522095),(1070,508965587066789905),(1080,8966090515553142882451),(1082,14832836817),(1083,136354878636151),(1084,7919329302),(1085,13208413754460270772294),(1086,3383583),(1087,1121528814138876077),(1088,69518842983037269615321177),(1089,12953297041),(1091,9150666047626010296409),(1092,19193618454),(1093,83571004678233),(1095,136347026006119),(1096,3449209),(1097,1094503917638443206),(1098,119311441690777),(1099,3383599),(1100,436897547735482390),(1101,224855966539786),(1102,36574359997414816984203320),(1104,1085496717980844237),(1106,3383414),(1107,8966176068551625236614),(1108,545000433883217976),(1109,64877696352336),(1110,235846989168654),(1111,64877696319568),(1112,4169319980766807318570),(1113,9150666051479267770566),(1114,13356097671),(1115,136351925075995),(1116,116562259992721),(1118,3547423),(1119,76171182140351087295832212),(1120,53331682893838),(1121,85768417181710),(1122,12953493657),(1123,1441214007528063023),(1124,1080949679992873053),(1125,3506294),(1126,211692274780913678),(1127,19193618446),(1128,16643973207),(1129,16644751479),(1130,9150422813660022513722),(1131,16644882551),(1132,11142315338119512449038),(1133,102261091696727),(1134,1094477525801844870),(1135,9298276039463032791218),(1136,109962371203209),(1138,1058470171071963306),(1140,102266997989522),(1141,139104596893867),(1142,114857140314784724117061689),(1144,9335137998015416770772),(1145,1121523864993988761),(1146,1139547611231568050),(1147,7969961829222877175943),(1148,3121505),(1149,3514721),(1150,11745321099),(1152,4169401058206027399182),(1153,4612172457769041354808),(1154,102814874558598),(1155,3383643),(1156,8302025739450220544153),(1157,8302025739450220486801),(1160,3121499),(1161,157242646298638),(1162,139103322218696),(1163,106115288629401),(1164,65288156192370657376403591),(1165,3449175),(1166,531486884946968655),(1167,4353827965996116426774),(1168,1135043459901522039),(1169,810744151469572235),(1170,123709622001783),(1171,136354475982937),(1172,3416445),(1173,3514655),(1174,1121530462063755417),(1175,9187573042176412975271),(1176,4427475311459307946008),(1178,1843278),(1179,213310893555784),(1180,1117010367815278650),(1181,1139547611231617208),(1182,12550815883),(1184,1950120765420855310),(1185,129205167055014),(1186,1062978718233223343),(1187,12550791307),(1188,3383631),(1191,9298275989428407902297),(1192,3416411),(1193,1094503917571162290),(1195,1139547611231748312),(1196,9335174030110903435433),(1197,360331405596770321),(1198,1085494517078286505),(1199,4353827965996116418574),(1200,846824135369320540142844895254),(1201,1134992872366907451),(1202,64875548606512),(1203,563014828969820189),(1204,8929061886975671803965),(1205,856727655831573908873527427098),(1207,116560246309013),(1209,113812809572518),(1210,614090803668729545689150488646),(1211,1117025214578606248),(1212,12483526683),(1213,72544183180912296754462745),(1214,7919026190),(1215,16175014089),(1216,3481969),(1217,138553498763357),(1218,1135039063399211180),(1220,1441187618644942865),(1221,105561505374237),(1222,133053457793194),(1223,770203506942501000),(1224,1135039612953886892),(1225,9298244509315087302825),(1228,545000433077911608),(1229,102816753819802),(1230,37783101309056862776950863),(1232,12953395353),(1233,1013416030574543001),(1235,9298280542513307295960),(1236,50582501416974),(1239,129205167054990),(1240,1139544862318485724),(1241,1117027414004408500),(1242,106394770402106484475428961),(1243,3481963),(1244,1085495065290580110),(1245,13355929156954645553199),(1246,16980344941),(1247,1094477525533655194),(1248,1080943079768596527),(1249,8375303745207303528490),(1250,1085494518957596873),(1251,76169189527145126793281601),(1252,136904298930380),(1253,5111781306086636781349894649249842),(1254,8707727987383154073664),(1255,9298280542513307254996),(1256,13872496542762007986201),(1257,8117346601489736564881),(1258,8966176092743968186543),(1260,9187577558973267247304),(1261,531484136838914090),(1262,132506252378321),(1263,123709286916241),(1264,104581381609634148211720284),(1265,977398780709625990),(1266,1842129483595890698),(1267,96218677207186),(1268,1121530462063894697),(1269,136905573990569),(1270,11678121999),(1271,7933050312382290796692),(1272,157236001456153),(1273,481935742965604374),(1274,563016481593032760),(1275,64877696352344),(1276,11140718607),(1277,531483586076491855),(1278,563014831117582410),(1279,3099408829990284967942),(1280,127007620407462),(1281,1441220604597829661),(1282,481938492617252881),(1284,136905372786896),(1286,106115221397657),(1288,3210107309380807507974),(1289,1020135437826175663019831861273),(1290,1558304301116940317),(1291,8523206506205483950226),(1292,1085495068109471917),(1293,134702725243050),(1294,13577312604388730871887),(1295,436897547735482382),(1296,436897547668373521),(1297,1558308698827866138),(1298,62871522074282909435568268),(1299,131945757810735),(1300,436899747296067610),(1301,1040455772025503878),(1302,1860115302789545998),(1303,3579064711052628934726),(1304,623993417178057513059625566343),(1305,1585333595798102089),(1306,1094477525533565062),(1307,3407990),(1308,8670987639222433071242),(1309,563014831117631517),(1310,68727396376664),(1311,4612217506962676211772),(1312,193528073035868),(1313,9187577559523492823249),(1314,1589839395724034140),(1315,1067482319471329453),(1317,531457745338384410),(1318,123159665131676),(1319,9150593984532132405340),(1321,123708011643033),(1322,111225344855148633803726895),(1323,69520909405732027682111622),(1324,1040455773166362759),(1325,133603213394067),(1326,1121523315976634537),(1327,101716839465128),(1329,73450914556265487358607560),(1330,8560329705974331457736),(1331,1040455772629491847),(1332,1121530463808970968),(1333,1139547611231781084),(1334,127005338247303),(1335,129758143275051),(1339,1121523314097250473),(1340,190221686227003),(1341,9298276039463033012434),(1343,1117010365802012700),(1344,193522435891288),(1346,1139547610761855157),(1347,1062978719843991756),(1348,68727396376656),(1349,1139547609687752872),(1350,157243988377626),(1351,13873000948671133417560),(1352,98416425255046),(1353,1121528814205984976),(1354,157235464585233),(1355,1117024663345487984),(1360,2842742),(1361,1558314197728223261),(1362,121509860958346),(1364,1099011914909532372),(1365,76171477315273469722001586),(1366,1842029975445053484),(1367,126039482614154373628395546),(1369,157236001480729),(1370,139104395952333),(1371,9187573055923462873301),(1372,1085495618804547756),(1373,7919058966),(1374,563014828969910319),(1375,1139543211641569480),(1376,136902151184556),(1377,64875548606520),(1378,1058458625931321514),(1379,76171292834334579537576138),(1380,26297235985448174767718406),(1381,9335137998015013961932),(1383,481935742965334030),(1384,4612217505313006092368),(1385,111225787599529900205940815),(1386,30830486416546749686562822),(1387,64877696319517),(1388,1139547609688015048),(1389,75264524642109967228846280),(1390,8633859946850014077069),(1391,190223900885021),(1392,12550619187),(1393,12549775387),(1394,66498742309027761852973196),(1395,1062978719844114638),(1396,133053457834154),(1397,5132066197314019215469570044534936),(1398,75263602025646816876462216),(1399,139103053611165),(1400,138550948364315),(1401,28723585139),(1403,136352327991353),(1404,14020088509751939129436),(1405,1842015679511912458),(1406,128658296430691),(1407,190229672329242),(1408,1121523315976626377),(1409,9597534230),(1410,531488535422451799),(1411,918828892453724301),(1413,76171477315286115515269330),(1414,1094504467595583690),(1416,1062978719844016334),(1417,102264245280784),(1418,4612208489316651565116),(1420,134702188298408),(1421,1504313881341321230),(1422,1094498968359354514),(1424,25390357139784014084825094),(1425,9335147005214604402909),(1427,1099011914909311157),(1428,102816082534539),(1429,8560329705974331482318),(1430,118207768879242),(1431,563014828969910320),(1432,1044962122310992040),(1433,16175169617),(1434,76171182131347189529133243),(1435,129205167038618),(1436,132506654998729),(1437,76473487400253687496032457),(1438,534854176828936409132123234440),(1439,9335043359743427674168),(1440,1292591922296774670),(1442,9150593986187239162008),(1443,32038452888361113923944458),(1444,7919083534),(1445,136905372598441),(1446,133055068405939),(1447,8302007725051442626717),(1448,14020088512500852293692),(1450,136903762043084),(1452,136903761952921),(1454,136902150979737),(1455,623997044361407791259610415304),(1456,9298280542513911234761),(1457,139103993299117),(1458,1121498024121827481),(1459,1139541013624946888),(1462,1441220604597854264),(1464,139104932823221),(1465,1135044011537080521),(1466,531488535422451794),(1467,1094443436847095837),(1468,136905372786769),(1469,136905372827817),(1470,614090803558139187331616596134),(1473,15237573616967099367503),(1474,16174096465),(1475,129204361732238),(1476,2974049),(1477,1121529911972421813),(1478,139104933011692),(1479,123708011643037),(1480,128104850071694),(1481,1058462474557808840),(1482,1139547611365736648),(1483,15827837887833084313622),(1484,132506923434157),(1485,4169450602750334599185),(1486,6937391257021560563716393039151176),(1487,139103993299149),(1488,1139539913106686152),(1489,9335174031760439386296),(1492,1062238995113066032879649374222),(1493,13208765037980051890274),(1494,106115221397649),(1495,15101075613),(1496,1135039612953878697),(1497,1121529913046376658),(1499,1117015867454570701),(1501,1094477525197996179),(1502,1099011913835520147),(1503,1085459878837821574),(1504,4169432588351825379376),(1505,4169450606599229603919),(1508,1121523315305160857),(1510,76473708765688922161709228),(1511,531488535422320690),(1512,4169432588351825109009),(1513,1540294300385599510),(1514,1540294300385599558),(1515,1094477524124123270),(1516,1139547609419415733),(1517,531488535422361650),(1518,139104530170037),(1519,2974031),(1520,132506990534801),(1522,531457745338318874),(1523,139104932995265),(1524,7674633752569162375303),(1525,9298280542513239957673),(1527,1558296054108479517),(1528,74962367014719950362837190),(1530,134155586912370),(1532,134154512908402),(1533,132506654998697),(1534,102816082649194),(1535,136349642924089),(1536,1058448728716075162),(1537,1094503917571096746),(1538,995394484165582994),(1539,70730425516644616888598542),(1540,1035952721415782575),(1541,1094498968627798197),(1543,1441220608355999797),(1544,4612217506962676211804),(1545,27179311110),(1546,123709890822301),(1547,1441187618846318617),(1548,1819489987075645487),(1549,9335174031208602861721),(1550,8744693553474032943246),(1551,436897547869970461),(1553,1585329197751697425),(1554,129205167055002),(1555,1094503917571219669),(1556,1049465722005479566),(1557,71032915207958055708082318),(1558,124259378307186),(1559,8634098642579275219111),(1560,32039412254177976394047494),(1561,99517816004722),(1563,114912791191690),(1565,16376365180),(1566,133603213615274),(1568,4169401058206027431950),(1569,102814673166450),(1570,990879889489027212),(1571,8597119575042276073612),(1572,1585329197751664719),(1573,1121529913046163637),(1574,127005338452137),(1575,12550750355),(1576,1585335795895246865),(1577,226507784724560),(1578,16309264599),(1579,19193372686),(1580,1558298802350678045),(1581,98416760938639),(1582,130302598029450),(1583,1139547061408858297),(1584,1139543212379873501),(1586,1040450824424702118),(1587,114910240563337),(1588,2744438),(1589,9003105604190109917365),(1591,127008760782983),(1594,1121528814205796553),(1595,1139547611231772898),(1596,132506722140305),(1597,13577884615423382650984),(1598,113259361722383),(1599,105560699969583),(1600,13577312602188029632529),(1601,64876488024086),(1602,136905372737737),(1603,1585335794821431325),(1604,1085496717980573866),(1605,927847080649941007),(1606,436899746759131162),(1608,9297807593624872656977),(1609,12550791338),(1610,12550791341),(1611,102816418226344),(1612,1139547061408858292),(1613,12766200854577230307354),(1614,12766236898773518966810),(1615,1094503917571063974),(1616,8486466149785069477952),(1618,101716571013289),(1619,886434588447054839993682411584),(1620,1139547061341700269),(1622,102816082665626),(1623,1837521980254511180),(1624,1080977169931051089),(1625,138548934877277),(1626,9150670557278186610856),(1627,9150287705671201398812),(1628,132506722246868),(1630,10469777501),(1632,139104396075240),(1633,36271648864101102483046444),(1634,1504261104783188038),(1635,1504261104783187982),(1637,16912228445),(1638,126449676312647),(1639,51989713904173907562283144),(1640,1139544862251368620),(1641,131953878499355),(1642,124258908258418),(1643,1058470170803527855),(1645,136902151053472),(1647,76171219011303095642980518),(1648,123709286932626),(1649,127005338222727),(1650,127008761045127),(1651,96218610016391),(1652,842272098110029969),(1653,788210208870621318),(1654,1067481219825541326),(1655,11745288327),(1656,130304208887976),(1657,1099011915513651410),(1658,12322861933837510909966),(1660,9187577558973266985127),(1661,134702725243019),(1662,130303873360038),(1663,1585329197751697487),(1664,1053944579131539622),(1665,1053944579802652841),(1666,13577348635934797389872),(1668,702640713217318928),(1670,1139543761397178538),(1671,136905372827879),(1672,139104932954293),(1673,16711688361),(1674,139104597450987),(1675,1558304301116940314),(1676,132505379938449),(1677,1094503917571219657),(1678,36574175471427284128694297),(1679,7896161342680993431751),(1680,102266662445191),(1681,1099011914909302964),(1682,8560262142083443261511),(1684,1121524415823773900),(1686,136349643120727),(1687,1117024664621293736),(1688,1080981022584717456),(1689,1135035757279961163),(1690,7919329294),(1691,1855545176132223056),(1692,76472675432724834878128272),(1693,1085491219280551951),(1694,1135044011470176425),(1695,842274846687944858),(1696,1103511113872875695),(1697,113257281757265),(1698,131955220553809),(1700,76171182131347189864710316),(1701,100949475365900790123339790),(1702,139103322087597),(1703,1062978720179241074),(1704,900812294585450633),(1705,1761376),(1706,13824811023),(1707,1139545409590984885),(1708,1058473471284658290),(1709,1008925627905581208),(1712,1049437680969285774),(1713,15637995687),(1714,1121530462734844057),(1715,9298086833846011830353),(1716,932356183070220359),(1717,1067481767030939814),(1718,108203214755541698524864550),(1720,72544182757557987654713358),(1722,8265069165717538734161),(1723,9298240006267967209642),(1724,9150639029324163661929),(1725,1558304300445851674),(1726,1630361895557521450),(1727,1135012665723953216),(1728,15772115119),(1729,85772310077578),(1730,12550594707),(1733,15704121419),(1734,8892272009660383592600),(1735,1080987069696835665),(1736,7674777876003038527624),(1737,139104395952301),(1738,13651122103080490647639),(1740,1761358),(1741,136347831410803),(1742,136355683213429),(1743,136902151143596),(1744,111612980969628),(1745,136353804386393),(1746,7453326875124634099821),(1747,113643491687329515422146616),(1748,1841985993033531402),(1749,8670811983992216232071),(1750,626472622134709651906699288728),(1751,8634121186418619629703),(1752,626472622319213125292392915116),(1753,136903225057464),(1754,563016481593065532),(1756,123708011520153),(1757,102816082665619),(1758,1139547611231748280),(1761,66498447125093785481150608),(1763,14362542103),(1764,1504330932227276814),(1766,563013731606003772),(1767,132506722099345),(1768,1062962771421569105),(1769,1441214007528095791),(1771,481929145895567374),(1772,292764765258956817),(1773,131951865233435),(1774,55616380669045303061651592),(1775,70730425021190378593927182),(1777,15101075601),(1778,136901614207129),(1779,12322888959833724805134),(1780,2351385),(1783,7464550728467797665528642026471471),(1784,34457559077345613054541847),(1785,1441218405574606873),(1789,113811198886023),(1790,9187573052624927580329),(1791,8892389117549044465872),(1792,132506990682257),(1793,1094498968627724434),(1796,70730683680983610035609766),(1799,1121529913650340019),(1800,2213875024314650247182),(1802,139102986346675),(1803,12953493683),(1805,1040455772629491878),(1806,534854781291756142804694270086),(1807,8486466157489234174016),(1809,1558298802887548957),(1810,11745443855),(1811,4543804506497560867060990052827280),(1812,133605830647955),(1814,139104933011676),(1818,15385679000909203906619),(1820,534854176644378894203255701640),(1823,139104396075216),(1825,73450914551752541345202310),(1827,1121528812594897041),(1828,1094498968694833299),(1829,11409670190),(1830,114912858071206),(1833,139102986576077),(1834,121503954509912),(1835,1139547611231355037),(1837,132506654941329),(1838,157235464855599),(1842,102816082665614),(1843,1135043453593067613),(1845,16241320023),(1846,1008923976020402319),(1848,130304678666394),(1850,136904834941030),(1851,1121524412400894064),(1852,102816082411659),(1853,127007485976711),(1854,8966176092742961545362),(1855,119305401188449),(1856,534854175943384603354314457224),(1857,102815948292142),(1858,138548934582331),(1860,1558314198265159709),(1862,1053945129088696492),(1865,157235464757270),(1866,1288077327485755417),(1868,1139547609419391129),(1869,85769826607192),(1870,8892384600202501546150),(1871,13825605647),(1872,190221686292539),(1873,9335174031210079502548),(1877,9335174031209408135340),(1879,128105521250476),(1880,132505111437481),(1886,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e841ec82b30081 0x5e41bd8d990ffe 0xd8444184f9004a 0x2c2020c4f50052) (w 0x4440bcc0090016 0x17ba159c1bd0322 0x33ac20f819501e6 0xb5462a8083014e)) (q (w 0x3a7465882b886f7 0x4f447981d50796 0x95411e8193032a 0x96416a837b0566) (w 0x9462a84f509f2 0x72c69186190052 0x392209ec04106c2 0x5d2159c11101e6))) (q (q (w 0x31540de81911c52 0x44159804106c2 0xae60e584f5027a 0x20140ea83d70421) (w 0x1034232848b0ffe 0x13e40ab8e29163a 0x1042f881c1004a 0x391c27a813d0022)) (q (w 0xae40e58d230c32 0xacc15c8083032a 0x13d41b0813d0022 0x6e2020c1cb18aa) (w 0x28b209ec1bd13a6 0x14143fd872f13f2 0x391c42587ff1a86 0x1fac0ca8983036e)))) (q (q (q (w 0xc44109823d059a 0x13d427c813d05c6 0xa40e0802518aa 0xa60e582b30082) (w 0xebc658803b0645 0x1b5a01dc3cb0b9a 0x1fec39d809f117a 0x1ffc1c3803b0a0a)) (q (w 0x1fac11e8219001a 0x260c0e089bf05c6 0x13e473880290a62 0x2dc0128c5509ea) (w 0xa60e582b30082 0xee6cc8d8b0f39 0x31f43f5821304b5 0x35543f5413d811e))) (q (q (w 0xee01d808f1cca 0x232c46b8e470f51 0x20141f2819d1256 0x13d43ff83d907ae) (w 0x55c01d84f90ff6 0x16c0e584f90052 0xa22014c041004a 0xa4008803b8426)) (q (w 0x16c27a81c10082 0x201469e8a7a8053 0x133c4fe8533081a 0x200c405809f06ee) (w 0x2642020c4f90ff6 0x133c29988051cee 0x235c405809f06ee 0x10440184f90ff6))))) (q (q (q (q (w 0x2dc0e58ce90fd6 0x16c0128029038e 0x1ea42c2880a8083 0x13e402088030ff6) (w 0x10627a87ff004a 0x200c26780d119fd 0x13e4402880b0ff6 0x71a068c4f50ffe)) (q (w 0x17c430c80d11a7a 0x9401480411a46 0x1b9c26340258396 0xa61bb8a3712a2) (w 0x95c32a8c7902f1 0x1fdc4de89ba8083 0x28dc3ab80410fd6 0x103458e800b0456))) (q (q (w 0x200c3fd88d70052 0x18040e584f918aa 0x364c02d80251a46 0x3ac2014c02518aa) (w 0x1fe2020c3231a32 0x369c40440d1918e 0x17c457b88051002 0x16c46b879b1122)) (q (w 0xa40128d230c02 0x22a4440863c83ab 0x2024108c79b1122 0x96e46b87ff100a) (w 0x37e38980df1639 0xe542cd8081081a 0xf5c50e85c5046e 0x88a15cc5d319fe)))) (q (q (q (w 0x28cc1dd885f0492 0x17141ca82b9069a 0x1c3451b8951143a 0x22943b1879b0e8e) (w 0x33fc48e842d07ae 0x88e46b88cb11f6 0xd5415cc3cd0e39 0x2474111842d0c72)) (q (w 0x235c46588fb19fe 0xb563fd87f7100a 0x1e6c4488da71001 0x88c1aa82b906c3) (w 0x10b43cd88910876 0x232c47d8cff123a 0x369c41f422391ae 0x201411182b9906e))) (q (q (w 0x75409787ff05aa 0x17c432984f90892 0x16c46b879b1122 0x13d40128d230c02) (w 0x369c42a41d58052 0x133406f4223909e 0x345c20684290652 0x217c0b48081198a)) (q (w 0xae411183d706c2 0x1c3451b89510ba6 0x235c3cd88911196 0x2244169843b100a) (w 0xc4206fc8d70f36 0x112406f82238552 0x13e427a85f10c02 0xa4691805b03aa)))))) (q (q (q (q (q (w 0x12140b84029804a 0x247447d87630912 0x235c40088cb114a 0x15d43298809100a) (w 0xa401284f90ff6 0x37e27a87ff00b6 0x37c0b8c8a11595 0x31dc27c80250052)) (q (w 0x38b2014c0250052 0x75601280df98aa 0x9415ccc550cc9 0xb564f382e685a7) (w 0xc40a680a70375 0x87c00681d1007a 0x2dc0e5822d05aa 0x1794236846f0052))) (q (q (w 0xb5627a801105a6 0x55c018808f0339 0x28d417081d1007a 0x11bc465892b05aa) (w 0xa427a801108da 0x19216ac2d30bca 0xa405b82d5057e 0x1e7216ac2d30bca)) (q (w 0x2dc03242e787ae 0x347441543298052 0x2084413882f0f8a 0xf4c3fd4355904a) (w 0x219a1b0caf706aa 0x8444a8883f1af6 0x1e1c51b87ff100a 0x2bdc46b83610fd6)))) (q (q (q (w 0xc8c1ff8e268423 0x8441bdc1c10b52 0x7fc17081570cce 0x1d9c6d3421185be) (w 0xe0644e87c91102 0x22721c3c8d71012 0x235c1c3886d110e 0xe563ff83879962)) (q (w 0x1a9a1d7cddf1069 0x7c40fb8031011e 0x55c00682110622 0xacc19482e1127a) (w 0x315427a88d705aa 0x13e4012805b0396 0x10340ea8029016e 0x17942f8846d08de))) (q (q (w 0xd6c202421185a6 0x172c2e785a91a32 0xd6c729832285a7 0x4447b844085ab) (w 0xca62f7802909ea 0xc742da822511c9 0xeba112c0070686 0x55c1c388531aea)) (q (w 0xca406b8c7d05c6 0x72c62a84f505aa 0x17a42f881d500b6 0x9412c87eb0552) (w 0x168c114802909f2 0xac1918259075a 0xb4c11288dd0676 0x13e402d81cb09ea))))) (q (q (q (q (w 0x942c580290bde 0x360c0d4839485ab 0x20fc37087c68653 0x230c4fc88371076) (w 0xf2c20488830ffe 0x8a42d1832306de 0x72c27a832905c6 0x16c01484f9004a)) (q (w 0xb2c18a858b0552 0x55c35342cb83aa 0x8a468c82e318fa 0x1fac16581710b9e) (w 0x13e40e5812519de 0x75401488d70be2 0x11cc2f4802500b6 0xa405b800d05aa))) (q (q (w 0x1ad400881268597 0xb5423982cb000e 0x7c40fc81f70cce 0x2dc0128c5509ea) (w 0xb2e01482110382 0xb562f788dd0051 0x13d40088125128e 0x16d2092c0290422)) (q (w 0xb8c6c1837b0a02 0x214a114c1c10452 0x2012194c8351162 0x7fc1aa832908ae) (w 0x162c114817111ca 0x2bdc3f5854f0cce 0x13d4188825903fa 0x75427c802518aa)))) (q (q (q (w 0xacc23882cb00b6 0x9c01680070396 0x2dc09281270042 0x1a541aa40218052) (w 0x49663e897c805b 0xb4a016caf70059 0x5c62d483230ad2 0x1f04404848d1151)) (q (w 0x8a63ff88d715ee 0x17a42f884f50622 0x844165805b03aa 0x89445a88dc8567) (w 0x70462a866702e2 0x13d4159801100b6 0x8442f7802108e6 0x72c27c80250052))) (q (q (w 0x5c64a381728043 0x21b2108c46505a9 0x22a441f8855123a 0x16a40dd814b0552) (w 0x7440188895014e 0x11d427a8211007a 0x235c2f8846908d6 0x3154012866703aa)) (q (w 0x72c2f4822d09f2 0x11940b882e3043e 0xa402d80b70042 0xb740a1819482e3) (w 0xeb42b68c9303fa 0xf40e888950b52 0x26840b88b290422 0x17bc0ea805b093a))))))) (q (q (q (q (q (q (w 0x94333802108ca 0x16d201ec02918aa 0xf425b831d12fe 0x72c27a84f90f0e) (w 0x840e081d50052 0xf662a80250cce 0x5c63f5801106c1 0x227431f8d431191)) (q (w 0x2cc0d487ff1012 0xc4415481f10062 0x7fc4538171062a 0x13e44bf85b511ca) (w 0x11a423584750382 0xa446b85e90be2 0x3154012866700b6 0xdac18e84650bde))) (q (q (w 0x72c01e8011096e 0x8601084f503aa 0xc4433285f10451 0x71a01ec011059a) (w 0x8401e81718076 0x16c012802903aa 0x19ea010cc5509ea 0x20d442987b31aea)) (q (w 0x235c27c802c804b 0x289c3fc402989ea 0xc4465a8029005b 0x325c00887eb059a) (w 0x840e384f50a4e 0x200c267816c8053 0x1ffc01ec80b0ff6 0x16e17181570fd6)))) (q (q (q (w 0x1fec40184cf1339 0x920b6c8051016 0x9641a885106ee 0xa42928c9500b5) (w 0x19940e384f509f2 0xa662a80210bc6 0xddc646867b0f41 0xe6c5cc856e80b7)) (q (w 0x19345aa849b158a 0x30da0e5c2c70c9e 0x90c2e6858700c6 0xe841c241d58b42) (w 0x18e12080630b0e 0x13c23584690061 0xc7444189d90166 0x1c41c28da1001a))) (q (q (w 0x13d400882e309f2 0x1cbc62887fe809f 0x21f4402880b0f52 0xf9c06b8c7d0556) (w 0x4442398127004e 0xdb4676831f06be 0x161c5aa864b13b2 0x754031804f0302)) (q (w 0x13e429281db0396 0x199414085e7038e 0x13d4008802905c6 0x842f18c970fd6) (w 0x314c699402798aa 0x13e0ce879d10fa 0xf5c43784cf1ae1 0x13e43fd809f009e))))) (q (q (q (q (w 0x2862027c4f50ffe 0x13c53485590922 0x325c3f580270a4e 0x71c17181570052) (w 0x315401085e30cca 0x35f45c48504804f 0x202c3fd8803099e 0xa62e687ff0796)) (q (w 0xa4027c16d0ffd 0x9c0ff821b047e 0x71c28d84f509f2 0x315401085e30cca) (w 0x9c10d82de804f 0x84c16f4029838e 0x191c23285ec8167 0x2cc01e87ea824f))) (q (q (w 0xf84170815709f2 0xa462a81c7004e 0x33fc2e440279aa6 0x25443ab872f0af2) (w 0x45435f86a110fa 0x107c2f8847305e2 0x340ff89b90c96 0x248c53685410a8a)) (q (w 0x49c0db825904ae 0xc4418a808f059a 0x9c28d84f90e0a 0x260c0108527038e) (w 0x1064603402989ea 0x3409d8870807b 0x2902059c3151246 0xf443e85cf0e5e)))) (q (q (q (w 0xc44059808f1226 0x13e42a0854503ae 0x842938983004e 0x3a141f140b389ea) (w 0x95404781ff180e 0x124c555412784b2 0x2cc3fd41cb88ca 0x13d401384f9024e)) (q (w 0xa601483910396 0x18b45028169102d 0x2bc433d40b38f52 0x133c3d083771ace) (w 0x1fec093c0b307f2 0x9c27c80291106 0x72e29280c28053 0x13d40e580290ffd))) (q (q (w 0x1d5c6be40298042 0x214472e82070d42 0x1fea0eac8351026 0xfbc3ae88bd1cba) (w 0x301c441812683b7 0x1c020fec80f0dba 0xfe404f80b31106 0x7540fe81db1072)) (q (w 0x220c3e940b38a36 0x18b455787a905ea 0x1a844058169099e 0x27c3ff87f7119e) (w 0xa43f587fb09ea 0x1182014c02709f2 0x543ff41d589ea 0x11cc23a8147059a)))))) (q (q (q (q (q (w 0xc5412c83110a8a 0x178c0e5852703aa 0xa0c07c80210bce 0x13d44c18029004e) (w 0x201467f8d98802b 0xb6c0ff85870b42 0x21f41b886d90e5e 0x260c48989a90d42)) (q (w 0x13e46aa816909ea 0x2cc27a87ff0fee 0x13d427c80150fd6 0xa413a8021038e) (w 0x161c0594015804e 0x22412b83850fd6 0x6540bc823d0482 0x3f407980151106))) (q (q (w 0x13e401482830016 0x840e38c5509ea 0x4ec2394015804e 0xc8c16681470672) (w 0x178430385270622 0x199471685a50b5e 0x315400a83150cce 0x1fea00ac021038e)) (q (w 0xdbc09c8195007a 0x344f380a30812 0x75c239808f0246 0xc8c12b85410a8a) (w 0x33f42f08607112a 0x16ac2d78cf10482 0x4427c86670cca 0x71c293802709ea)))) (q (q (q (w 0x2082014cc550042 0x1c1a059c84102b2 0x9207cc58d06ee 0x16a012c81302d2) (w 0x4e6406882902d2 0x4ee578805b10d1 0x51e4078e351041 0x16e5028b1300b5)) (q (w 0x4e402d8e35102d 0x133c2828731028e 0x16c09d884080b7 0x9209ccdd100b7) (w 0x9609c82271666 0x1ee40ab81a30715 0x4e65518d1706ee 0x4e440b8e351051))) (q (q (w 0x1cbc3988907028e 0x3209cc4cf0a0a 0x20c622819311fa 0x4e44f0413b8346) (w 0x4e6282872f120e 0x4e41e585cd1a89 0x4ec4c180250ffe 0x96293802514da)) (q (w 0x1a8441a81471081 0x124c50c8913007a 0x4ec20f812308e6 0x75c2a2854119d6) (w 0x13e462a802519fa 0x23c27a80110a4e 0x24a432e89e0807b 0x301c4b186a112a2))))) (q (q (q (q (w 0x4e64c187f91226 0x1fec40183770aed 0x161412387aa8277 0x1ffc3fd87f91006) (w 0x4fc239840d00fe 0x4e40ca8193026e 0x23c01e817913ce 0x90467e82570a8a)) (q (w 0x3154012858b19e2 0x5400880290a4e 0x13d401081c7004e 0x13d400881cb09f2) (w 0x133c31640258042 0x1fdc0b4880b0f52 0x13d401387ff1b32 0x24a431987508053))) (q (q (w 0x34cc0f6834f0aae 0x31045e189010e62 0x18a46a987fb1892 0x11d425b85f1007b) (w 0x3bc07984730bda 0xe420f852d09f2 0x11d401e407f89ea 0x17b423985f10c32)) (q (w 0x1fc0ca80fd01ee 0x16c401c831d0642 0x4e462280cb0b9e 0x162c296802518aa) (w 0x33f42a285410482 0x33c412b8ceb083e 0x149c5368027002a 0x840e384f90396)))) (q (q (q (w 0x63201ec4f50052 0xf5c3838d3306ee 0x32c2e780390ffe 0x4e401e8c450166) (w 0x33f412b854119d6 0x13d42c58cf10482 0x29b400a802718aa 0x71c27c81cb0a4e)) (q (w 0x311201ec0290042 0x30a4035800d0196 0x172c2e680830a82 0x1fe2938a6d0eb6) (w 0x21045788d3305cd 0x15dc5ef83b88167 0x1e5c38c814681df 0x2082079c72f0e62))) (q (q (w 0x3cc67f880f048e 0x1ffc059818d099e 0x13d401e807f0072 0x54013851b18aa) (w 0x8401481c70396 0x10bc401402989f2 0x3cc67f403985de 0x1fe201ec817099e)) (q (w 0x20143fd803d0072 0x15044dc87ff1016 0x13d4014808f04b2 0x149c01380150a36) (w 0x8427c81c70396 0xe612387f88053 0x202c3fd809f0fee 0xa43f587ff007b)))))))) (q (q (q (q (q (q (q (w 0x13d400a802709f2 0x31545b18526802b 0x1fdc2fe88028053 0x2ce3f5807f813e) (w 0x174c014852d0a4a 0x3892079c4f90ff6 0x20143338c4119e2 0xddc404848d1b26)) (q (w 0xa429287c11006 0x38b407984f90ff6 0x9400a8021038e 0x13d43ff8c55004e) (w 0x962bf8666802b 0x9e0108c5504aa 0x96a014c1231bb9 0x1aa448940f395ee))) (q (q (w 0x3ca09bc02901fb 0x15fc12b40f38ed2 0x3cc09b808f0cce 0x3462a84f511ae) (w 0x36f466081f319ce 0x149401381f503e2 0x360400a86b70042 0x21f439783a2804f)) (q (w 0x3ce4c18d811226 0x4de11089051775 0xe63fb80391015 0x13e407981370ffe) (w 0x1adc673800d09ea 0x1fea079c027002a 0x373209bc8d7123a 0x17c440587f71d7a)))) (q (q (q (w 0x4e623a813719f2 0xd544a78e3511a9 0x235c57b8137146e 0xa43ff8139125e) (w 0x7c40e084f509f2 0x1872014c01503e6 0x17b423a827513ee 0xc841a1861908e6)) (q (w 0x13d44c184f9063a 0x11cc1ad8402826f 0x4dc046889501ae 0x6e409188f311ae) (w 0x7c40f98029199e 0x23c5c889af04b2 0x70427a84f901e6 0x339c006841f0a4a))) (q (q (w 0x9c00a86b70042 0x15fc32a4029900a 0x2aea06bc5cd0b9e 0x11d45788473022a) (w 0x1ffc20f88af1512 0x10418f834309ea 0x3ce27c801519ce 0x3ca09bc4910ab5)) (q (w 0x1bc23980f71802 0xd0c013800d083e 0xf2c27c8ce7063e 0x10409b88d701ae) (w 0x84292802905ee 0x1ffa013c0150d6e 0x235c0138475115e 0x10406b83cb026e))))) (q (q (q (q (w 0x149427a802905ee 0x2d9a013c0150042 0x1804535813713d2 0x1fea014c01518aa) (w 0x235c3fb8d350126 0x14942bf82df0f52 0xa433286670bc6 0x9c0108c5509f2)) (q (w 0x1be0ab8c248083 0x133c123862d0fee 0x1fec3d487ff0126 0x13e402087f91016) (w 0x253a013c02709ea 0x202a020c8af1512 0x2272079c7ff1512 0x1ffc46b88091116))) (q (q (w 0x3cc4d885f115ee 0x842928c5511ae 0x4e601384f50022 0x11cc08a8dd90f51) (w 0xc8c4f5835b0bc2 0xaa468c859f16aa 0x1fe421f85cf0b96 0x9c3f580210382)) (q (w 0xa400a81370ace 0x320c6cc41378272 0x2eac239413991ae 0x1e6c23a87c90e8e) (w 0x4e408a880b147a 0x235c19187ff0836 0x146c2a785670ad2 0x9c00887eb0a4a)))) (q (q (q (w 0x167c0108e3f09ea 0x5409b83cb0b9a 0x4de09b83cb0b9e 0x133c00d873b0a41) (w 0x1fe4016880b0ffe 0x3662016c4f509f2 0xb60168139813e 0xd5440282670d29)) (q (w 0xb401488d715ee 0x1fac010852509f2 0x4dc27a80270022 0xb603f87fa804f) (w 0x149c29684f90ba6 0x4de010802700ff 0x158453b84690ca1 0x51e0478258827f))) (q (q (w 0x201424683771882 0x20243ff88030f82 0x340c09f87fb03a6 0x13d427c81370fd6) (w 0x840138527002a 0x200c1eb8dd6826f 0x1fdc0b487ff100a 0x440e987fb028e)) (q (w 0x5427a84f9026e 0x4de01080270a4e 0x51e3fd876d0ffd 0x11cc2f08665009d) (w 0x964058833f19de 0x315427a84f900d6 0x9c29381d30a36 0x1f4a0acc021002a)))))) (q (q (q (q (q (w 0x1ffc3fd88030f5a 0x29b412c808f146a 0x74c09b84f509f2 0x8400a80270a4e) (w 0x11d40478146826f 0x13e409b815904b2 0x149c00a81d309ea 0x1c3a09bc021004e)) (q (w 0xf5c1338dc90036 0x13d43ff87f909f2 0x4dc3f58027100a 0x21020a3c4f90ff6) (w 0x4e40a34159899e 0x3a3209bc1370fd6 0x51e33281398bc6 0x1bac0c6c30f0ff1))) (q (q (w 0x7040a38bb08397 0x149c09b87df18aa 0xb400a80270042 0x5409b87df0fd6) (w 0x9c01085270a5a 0x1fea013c5d309f2 0x1f7c0a3802d8166 0x174c2938bb10a5a)) (q (w 0x540e08c5509f2 0x23c4d740b38042 0x3ca09bc19f0fd6 0xc440fc85cf0796) (w 0x2cc29288d709ea 0x9c0108015077a 0x3822059c0b30026 0x3ce0e08527185e)))) (q (q (q (w 0x75601389a10029 0x32920edc311004d 0x5462a81db004a 0x27c07e40258042) (w 0x3f646b84f90ff6 0xaa40ce8381116d 0x363c63e83110d52 0x17c42c588050ffe)) (q (w 0xc5433286670352 0x75462a84f901fa 0xa446b80b309ea 0x9c3f580210a4a) (w 0x178c0944025804a 0x315401286650cce 0xf5c1dd40258042 0x1a94464883f0e16))) (q (q (w 0x6744ba87c112f6 0xddc07740298ffe 0x28d4192802881df 0x55c0478daf0a96) (w 0xb8418882591b5a 0x178c3008c2f189a 0x13d427c8665028e 0x9c00a81c118aa)) (q (w 0x9429381d50166 0x174c01640298042 0x149c296802901e6 0x5401084f9004a) (w 0x3cc03f87ea804b 0x4e2014c021002a 0x1584160864d027e 0x9c01485270382))))) (q (q (q (q (w 0x4ea014c021002a 0x241c3cb84fd0fda 0xb64c1878b0e5e 0x20144018b831015) (w 0x6a44da87fb0e5e 0x1ffc014802d062a 0x754059851b09f2 0x9427a8021004e)) (q (w 0x344c46b87528053 0x9c00a80b303aa 0x84014852509f2 0x1ffc012880b099e) (w 0xdc355401589ea 0x4462a8a35032e 0x68c00a810b09ea 0x9662a8c3a8043))) (q (q (w 0x5401286091015 0x9e1518310804b 0x5dc3fb4029802a 0x5dc4418e84805b) (w 0x55c57f407f8ca6 0x1fdc13e82e10bda 0x1cbc398890700fe 0x1f04267848d1502)) (q (w 0x2c9c3fb407f9012 0x24c40188cf0a4a 0x229446b87a90b0a 0x26d439d872f117a) (w 0x1fe3fd865300fe 0x1fc059c2bb0621 0x13e46a980250052 0x4ac0324025802a)))) (q (q (q (w 0x37c203fc27d0053 0x66418d84c3084e 0x1ca449586bf1226 0x28f445583511196) (w 0x54462802481fb 0x235c292804e804b 0x107c032404f8a36 0x52c23581548253)) (q (w 0x119423781528273 0x4e4152829d0bda 0x12740254139802a 0x1945968009029e) (w 0xa9414f81c319f6 0x9f41518028827f 0x5413e81288053 0x4a409f85ec8253))) (q (q (w 0x5413e80290272 0x1f4c17f8b148253 0x5b209fc80b0ff2 0x33bc2be8bbf0a4a) (w 0x146c09f8475029e 0xa7c15289ef0bde 0x540e184f90be2 0x4e44c180111aa6)) (q (w 0x51e01284f50376 0x15f45df876502d9 0x354c00a81c309f2 0x8c00f82588297) (w 0x1d946c7805a803f 0x51c00f857d177e 0x540e184f90272 0x6ec09480111aa6))))))) (q (q (q (q (q (q (w 0x52a011c02509ea 0x1194237814d003e 0xaf446f85ed0a36 0x8c151829b0542) (w 0x13d40dd8011002a 0x182415c4023804a 0x22aa011c0150046 0x15044c8804f1a8a)) (q (w 0x149c536800d00d6 0x202a027c983038a 0x235c144822101fa 0x70c2e984490eca) (w 0x260c0088d53002a 0x2ef202dc4f50572 0x13a07ec015083e 0x354c00a84f900b6))) (q (q (w 0xae401184f50022 0x9f44e5404f81fa 0x5402785eb04ea 0xae44c180251aa6) (w 0xaf4496404f89ea 0x2022027c015009e 0x96202dc7f9138e 0x149c23980c70a8a)) (q (w 0x19420f80b70246 0xa8c14f802300b6 0x260c09f8475054a 0x18242f880110c0a) (w 0x9427a8015009e 0x77412c405b9aa6 0x2cb40a880c7006e 0x11d402d87770d6e)))) (q (q (q (w 0xa943048983027e 0x13c2f886050546 0x540e180110046 0x8e27a80251aa6) (w 0x4fc4a7898b196d 0x12343e2404f8f9e 0x253c65b8a031012 0x2bdc45289f70dc6)) (q (w 0x103404f877a80b7 0x1d94679815d0fd6 0x16c3fd88d70fa6 0x354c27c804f0be2) (w 0x13d44c18023004a 0x280c3908aa2809f 0x202c3fc87d31006 0x2bdc27c804f0ff6))) (q (q (w 0x31545ee8023004a 0x6642614023802a 0x21f448386bf1226 0xaa418580650dc6) (w 0x17b420684650c9e 0x260c00a860501fa 0x13e27a802301be 0x140c398802d1015)) (q (w 0x9f414d864f08ea 0x543028d53009e 0x13d401180df1306 0x1f5417f881e805b) (w 0x9f4032404f92c6 0x3f406f802d009e 0x1fe400a80230c0a 0x9401e4023804a))))) (q (q (q (q (w 0x545ee827d1aa6 0x652016c4f918aa 0x13e4093807d11fa 0x31540118bdd1aa6) (w 0x1fac00a829d04fa 0x338c006403d805a 0x354c01c808f007a 0x9fc13e8c5517ba)) (q (w 0x9401687eb0eca 0x1fda016c015053e 0x28dc3fc880b1c6a 0x38d4398403991ae) (w 0x202c3fc8a810fee 0xb401c864f08ea 0x31545ee80251aa6 0x5414d827d053e))) (q (q (w 0xe60ba8190805b 0x1312016c02d1b31 0x67445587fb0766 0x21ba01ec8cb1256) (w 0x13fc1eb87d11426 0x8402084cf0796 0x24ac4528a950f42 0x399c55d81151196)) (q (w 0x55c51b8951007a 0x2f7427c802d05c2 0x354c62a80150046 0x254401e81591afe) (w 0x13e46a98025146e 0xb8462a8bdd02ae 0x200a010c02d002a 0x130c68b840d12a6)))) (q (q (q (w 0x270c401403d91ae 0x11cc1108a59081a 0x45404f84750fd6 0x1cbc0cd819d1502) (w 0xf43958907117a 0x235c405833f099e 0x2f7400680210ff6 0x24f427c8d5318aa)) (q (w 0x7fc170816f02ae 0xb4011801505be 0x27c5fe87ea8043 0x146c0ff877b0eb2) (w 0x2e2c2068c4b0ff6 0xb840ab82df1996 0x31545ee802d0042 0x8627c80151aa6))) (q (q (w 0x315400a8bdd1995 0xecc3fd40239aa6 0x22ac3fb8d3514f2 0x354c51b89510046) (w 0x1fda011c02109f2 0x4c449840419d42 0x2db4372863703d2 0x202c3fc823305de)) (q (w 0xa1c29281690276 0x35c402405b8a36 0x39743f5805b0a4e 0x33fc1e587f71112) (w 0x26dc39785030a0a 0x1c9c48388bd0d02 0x10439080410e56 0x17ac2f6840d0ff6)))))) (q (q (q (q (q (w 0x9462a8bdd005a 0x8427c80151aa6 0xf448883048083 0x1fe43fb816905de) (w 0x17c430287fb1016 0x31545ee802d0082 0x13e400a8d53004a 0x354c66580230042)) (q (w 0x5662a801517ba 0x862c18cf10b11 0x23d2011cae70a31 0x3a645b2402594be) (w 0x27ac012402d895a 0xefa012c6011276 0x106010803d8c0a 0x387c682874510f5))) (q (q (w 0x16e41788271056 0x146205bcaef157d 0x1afa063c4a71b66 0x37e6e380d78d52) (w 0x383c016839305ca 0x944ec857f0872 0x16942ce8ea31276 0x9632f84df09ce)) (q (w 0x200a016c7231565 0x20143e987a910ba 0x48e10e866881fb 0x7041b28b951a5d) (w 0x138c26f8d28824f 0x200c5508d168253 0x4e60d983148263 0x9f437a81cd05bd)))) (q (q (q (w 0x153c0198d248277 0x1c2c64080c1055e 0x9cc1ed89810d1e 0x25bc08380648067) (w 0x2c1a09fcb3d02aa 0x380406d80dd0b56 0x54c150814c828f 0x54673588a48297)) (q (w 0x36a0acc4e70fa5 0x14340ac8c57011e 0x1920acc87d0a1e 0x32543f8416d9b0a) (w 0x2b3c6b88563118e 0x187c417416f8e7e 0x20b44a88b8d146e 0x208c4e683dd098a))) (q (q (w 0x2e3453f8a3682eb 0xf7468b87e512a2 0x5d40b787db0fc2 0x5a417187d482df) (w 0x161c0b7815702ba 0x31740a3823d126a 0x13dc0308aa5011a 0x138c27384c909ea)) (q (w 0x186047850f0a1a 0x51e1718c5b05bd 0x3720b7c3ed1c71 0x1b8c287850d00c2) (w 0x143406d82a902b2 0x1c09640618a1e 0x61c0e280d5011a 0x5540a98b3d020e))))) (q (q (q (q (w 0x137c27384f500c2 0x142c287850d09c6 0x25bc0c482e080c3 0x2622046c14d0296) (w 0x39ac357414b8dc6 0x1afc2f68159917a 0x25bc08381150842 0x5540a98b3d054a)) (q (w 0x139c285850f09be 0x24d20bac4f50ffa 0x8fc10b85cd01fa 0x96412b81f1038e) (w 0x65615084e70a1a 0x14342e687a70319 0x66673588ca831b 0x1b8c0c6865f0bda))) (q (q (w 0x31f4489887d1256 0x13d43fe84e709ee 0x6340ca87ea831b 0x139c150811301ea) (w 0x1fda07ac2a909be 0xaa43e987f90e7e 0x45435f887d0dc6 0x5d40b780f5029a)) (q (w 0x184285850f09be 0x10d475740f589ce 0x27042e685cf0b56 0xe5c3f582a9061e) (w 0x13dc3f58c7d0ff2 0x34fa089c4e70a1a 0x87c09f808d1b06 0x44c12c82570426)))) (q (q (q (w 0x143c26f80f5027e 0x23627380610a16 0x2340bc81871d01 0x139c27a84f700c2) (w 0x186285850f09be 0x158c01988f11031 0x23654a80930d4a 0x1cac375873f0ff1)) (q (w 0x1f4c3fb80f597de 0xa6c15185ed081a 0x24541b689570592 0xaa428581f70992) (w 0x104c3bd413f89ce 0x203c3d5881b0126 0x20b40a8859282df 0x1f4c26480f50826))) (q (q (w 0x13dc4bc813f02de 0x13d43fe84e70992 0x11448a40f58552 0x1eaa07ac06101ea) (w 0x5741b68045011a 0x1f54407880d122a 0x137c27384c909ee 0x236030850b0a1a)) (q (w 0x1be413782ad04d5 0x1f8c436873f02b6 0x103c53c83730b9e 0x1dec4a880330dc6) (w 0x24c35086a510fa 0x13243d48349152a 0x139c0b4850b0a1a 0x24d4030804506da))))))))) (q (q (q (q (q (q (q (q (w 0x184285836d0ca2 0x23407a84f50ffa 0x1faa019c7f9122a 0x6245eb408d984a) (w 0x33c43c086511932 0x36146dd8c4f0226 0x142c28784e3038e 0xfc006804506da)) (q (w 0x18401989150092 0x44c6c083de81eb 0x313c0a782a3177e 0x3407a81071b0a) (w 0x124019850b0a1e 0x18448a803f008a 0x41e096878081eb 0x44e032896f0536))) (q (q (w 0x2c0898c05020d 0x137c271850f007e 0xcc48a84e709ea 0x255c164410780c2) (w 0x71c10c810700ba 0x13d407a800b0226 0x143c27184df09ce 0xdb402480330a16)) (q (w 0xc540308915007e 0x143c18a40338a1e 0x1860ac86be807f 0x3d627384f50ffa) (w 0x41e0ab8cad12f1 0x1fac4fd89af0fc1 0x1efc3f28e950826 0x23c0ae87db0fb2)))) (q (q (q (w 0x13dc07a897d1576 0x139c01984c909ea 0x13d46e388cb1256 0x39ac3fe40f58066) (w 0x3d607a84f50227 0x2cdc10d80630485 0x2aea031c4f70b4a 0x41e64187eb020e)) (q (w 0x3a8c4698dc7126a 0x137c01980f509ce 0x234c083413f89ea 0x157c4ab41079b8e) (w 0x4fc2938935020e 0x18c48a850b09ce 0x13d407a8033038e 0xaa449d8af680c7))) (q (q (w 0x24e44f98866820f 0x4fe3fe861f0b32 0x1bac3e2873f0f7d 0x2aec357811b1022) (w 0x4a429341518ffa 0x54409f89571d46 0x142c26f84c9126a 0x13d407a8033007e)) (q (w 0x4a6273806312f2 0x14945c6887702a1 0x13dc09485a50046 0xfc285850f0a1a) (w 0x13d407a81c70066 0x8e273806312f2 0xcc07a850b020d 0x1f2a011c023007e))))) (q (q (q (q (w 0x46c39487bf142a 0x24d409f8abb1196 0x13244bc84f50ffa 0x27aa031c4e70066) (w 0x70466841078c02 0x138c26f809b0046 0x339c14c41298046 0x22c43f5821f001a)) (q (w 0xb8c0ff87f906fa 0x4c40ab8ddb14b6 0x13246e38af711a6 0x4a432f85cd126a) (w 0x143427384f500c6 0x8c083803f0066 0xdba031c50b01ea 0x139c06b4129868e))) (q (q (w 0x13d446980331b8e 0x142c07a8023020e 0x328419381328263 0x274448f8641065a) (w 0x20243c186e90906 0x80a099c8d30ffa 0x4fe3e287cd1b02 0x5460318b2301e9)) (q (w 0x4ce0cd8de90265 0x1faa09bce95026d 0x55c6ed8c2501a2 0x194c374813f0266) (w 0x55c04640d195ee 0x344495819b1d26 0x24d46e3813102a2 0x8c08380631c7e)))) (q (q (q (w 0x143427a80f50ba6 0x139c019803f0a16 0xfe304813a8047 0x1fac61281571575) (w 0x24d401f8e6b1906 0xcc6e387fd0046 0x2cec48a403f89ea 0x143427b8d150c12)) (q (w 0x2aea01fc03f0046 0x276c40140639cd6 0x162c068c7fb011b 0x266c5ec41318402) (w 0xb8417181ff0262 0x371c735806302ae 0x142c27a84f70ffa 0xfe01f80230066))) (q (q (w 0x13d401f860918d5 0x318437a403f8046 0x8c3048aa90a4e 0x37a031c4df09ea) (w 0x9454240df90ee 0x13d40318b2301be 0x8c019850b09ce 0x31ea011c0f5007e)) (q (w 0x153c33083ad188e 0x36f428885131392 0x13dc4038a6b1276 0x2bdc35289810046) (w 0x13d43fe89f10552 0x1cfc40e402592f2 0x38b42f889d10fce 0x9418589690cca)))))) (q (q (q (q (q (w 0x1b8c35188910046 0x13d43fe89f110fa 0x188c55d402592f2 0x1ff408d80250067) (w 0xca012c97909ea 0x1fe2019c7fd0236 0x34d2012c7c1004a 0x1abc34082ed0f0a)) (q (w 0x1fac04f8d34807f 0x39ac3fb87d3007e 0x1fec4bc84f50ffa 0x2a844b5403f89ee) (w 0xfc3fc40639cd6 0x37e4958ba8807f 0x4744ff84811011 0x116c231842d023e))) (q (q (w 0x23c04f8e4a81eb 0x4ce4ef890a8263 0x24ac27a88d31195 0xfc0118e2d1226) (w 0x3f40d880d88277 0x24d42d183a5075a 0x8c333813b011e 0x4cc3d4413f804a)) (q (w 0x4ec49a8093027e 0xfc01186650c0e 0x181c04d4025804a 0x8c33386650b52) (w 0x2a3209dc025007e 0x71a09fc8cb1256 0xfc01185ab17ba 0x8c333813b004a)))) (q (q (q (w 0xfe09c82ce804b 0x4ee6dc8dc71575 0xfc0e388d312f2 0x945ee84f50c02) (w 0xfe01186650046 0x25e401284f50275 0x13d43fe803f1cd6 0x9609c80248277)) (q (w 0x1f043e9802d1939 0x25e427a87fd09ee 0x2a2a09cc025007e 0x246c22f8d2d16c6) (w 0x1f4c55984130d46 0x4e473587c1100e 0x4ec01f87fd0046 0x9601284f51b8e))) (q (q (w 0x24ac27a81990ff9 0xfe27a8dc71112 0x13d43fe816913e1 0x4e6465892b0f82) (w 0xfc09c8e2d11a5 0xfe3fb84f50046 0x71a09ccbaf0049 0x904045814d0086)) (q (w 0x6440cb800b01ee 0x26cc190810d0072 0x21409940398c2a 0x69c01181971a72) (w 0x16a09dc025007e 0x32943f587a70d2a 0xc8c2da8a010afe 0x17bc1d289df0a36))))) (q (q (q (q (w 0x50c4748ce10a32 0x234c65c813b020a 0x13dc0e081f903e2 0x9401f81a709ea) (w 0x181c333858b0272 0x16e15480230cca 0x50e43b8c690d05 0xe409c805b0591)) (q (w 0x9401f81a70cce 0x1b1a02dc0230cca 0x4540e4824f115a 0xd9c0a181530a96) (w 0x31f43d383cb06ca 0x4cc3f5851906b6 0x55c4f384a30646 0x8fc49a8193188a))) (q (q (w 0x364c34d8b630482 0xfc0d384f509ee 0x181c3338139004a 0x152a0a8c0230cca) (w 0x15440e486d5151e 0x1e6c3648891049e 0x1a741a088d30d5e 0xeb428c819308ea)) (q (w 0x16d43d3831d074a 0x9142f881a709ea 0x24220acc4f718fa 0x4e40ac85a913ba) (w 0x69c33286070cce 0x4e60128023007e 0x4e43f581d31ad5 0x338473e80230cce)))) (q (q (q (w 0xfc0d38d39020a 0x8c3328607004a 0x41467088428273 0x71c09c86071a72) (w 0x199401c805b02a2 0x9401f81a70cce 0x22c0c941398046 0x54c09680070d3a)) (q (w 0x168c25183230092 0x34e408286070272 0xe402d8151038e 0xfc0d386670cca) (w 0x12627a8023004a 0x3540c98c4500d1 0x10c09983a5075a 0x16c0a881c70092))) (q (q (w 0x199c33280390c0e 0x9401f81a70046 0x1994309813a8073 0xfc01181c50216) (w 0x2d940634049804a 0x146433383a50646 0x9401f81a70956 0xe401186650c1a)) (q (w 0x2cac341405b8092 0x232c38681270262 0x2d8c11f89350a56 0xe94735805b1b26) (w 0x13dc33386651c5a 0x14641e584f50ffa 0x8c02480390956 0x96012803f034e))))))) (q (q (q (q (q (q (w 0x31ea01ccb910fd5 0x153c334898108a2 0x27ac188865107d6 0x13dc1628bc9050a) (w 0xe201fc02309ea 0x24ac4be8e93011e 0x24d46e380399196 0x12627a856107d6)) (q (w 0x39ac0f889f912f9 0x194427a87fd126a 0xfc27a80491b8e 0x8c5b88eab038e) (w 0x8c3238664807f 0x2e8c31785268093 0x13d43008ea31b7a 0x371c38d896080b7))) (q (q (w 0x1a61f588cb0ffa 0x16c03440c78ac2 0x13d423a84ab0942 0x168c29540698092) (w 0x13dc0348a651392 0x128402d80c7094e 0x13d423a84ab0092 0xfc49a80230cce)) (q (w 0xfe0118b71038e 0x8843c38c4d0a51 0x1f5c6458b488093 0x940118d0c80b7) (w 0x1fe4133855280d3 0x1b2449a8805018f 0x1fac27a82050d5e 0x7fc01281c70092)))) (q (q (q (w 0x1a627b803f00d2 0x42e3f1809f1691 0x6cc0da8dc70249 0x12403483150fd6) (w 0x81401284f7038e 0x1f32024c4f5007e 0x31c4238e950266 0x1fac49586c90aa2)) (q (w 0x88418888cb0d5e 0xb7c151861303fe 0x199c70a85a30cca 0x9401184f70092) (w 0x24d427a803f040a 0xcb407a84c68093 0x219442c83dd0826 0x28dc4a889db108a))) (q (q (w 0x299410288cb0e36 0x7fc170857302ae 0x286c0e18e15063a 0x19945e6858b0b6a) (w 0x8c012852b0cce 0x13d401f89350092 0x32743fe404989ee 0x9427b82e102ae)) (q (w 0xfc1028a3712a2 0x2f6c432406989ea 0x20f2063c9db108a 0x263207ac83317b6) (w 0x385407a80c703fe 0x9427b806904ea 0x19942f886670b16 0x13d401f82050046))))) (q (q (q (q (w 0x1260118049006a 0x26a034c09f0dad 0x181c33380fd0b52 0x199430481c71bc6) (w 0x2ebc49a80230092 0x20140ae86ac8137 0x1fac63e87a90fa6 0x2ebc04d80351b02)) (q (w 0x9427b8de3126a 0x1b142fd40358046 0x24d404f80690d4a 0x201444786c08137) (w 0xbc34240c7813e 0x153c40088930a92 0x27c06388050d82 0x1fac04d857f126a))) (q (q (w 0x1fe42ce81ff0442 0x124333858b006a 0xd60118025007e 0x26e16f85e311c9) (w 0x199401284f7006a 0x13b201ac0490046 0xddc51b88cb01be 0x200c46987fd013e)) (q (w 0x12464987ea8093 0xb8c0ab84f5126a 0x31e012803f006a 0x7fc3fd88d30119) (w 0x8c333858b018e 0x13d401f803509ee 0xd464a8024806b 0x38b402487ea807f)))) (q (q (q (w 0x24d46a684f5014a 0x39c40ab8b631b26 0x9401a80230cce 0x2b8c5e74023807e) (w 0x211a012c41307ba 0x20ec43588630862 0x199201ac83104ce 0x174c5b0403f8546)) (q (w 0x343c1d28a088093 0x205c28e8814811b 0x31e23e88ae814b 0x367a06fc2890021) (w 0x27241b440f5987a 0x49e3008c1b1276 0x15c20984170669 0xedc68b84bf0032))) (q (q (w 0xddc4a48907198e 0x7fc2c38dc88267 0x1d8c3648949049a 0x17c460841398ede) (w 0x309c68d83228277 0x56601b891882a3 0x15ec1a2858d10c1 0x994048801a82b7)) (q (w 0x1a520b7c7b50123 0x24435741758fe6 0x334c4f887cc8123 0x1f4457889f08313) (w 0x64e1338bc0831b 0x1eba0cac0ad1cf1 0x1a0c0ccc8210ef2 0x6c6334870b18fa)))))) (q (q (q (q (q (w 0x1abc375845d00b5 0xdb40fd857280b7 0x7360278ac2836b 0x1be20eacc951345) (w 0x32546bb41db89aa 0x17140f3824e83d3 0x147c5ba41e784d2 0x19dc4ff87410bf2)) (q (w 0x71a0fbc37906ee 0x4c466341fd918a 0x134c20789fa8403 0x59660b81648407) (w 0x1be20f4c22103d1 0x27dc45784cb07a2 0x232c47d83cd090e 0x12ac5b08b4e8423))) (q (q (w 0x7040fa8d008433 0x896109805c843b 0x89e20a811d0e59 0x8a612b83c50b11) (w 0x2b0a116c1d71b55 0x277a119c62b0c6a 0x187c06342438c06 0x91e0b481a0818f)) (q (w 0x94414582630005 0x1b6436282db11b2 0x68470886a10d4a 0x5ac35c4003840e) (w 0x98c12f81cf0006 0xe103874d119a 0x5ae30d85f3147d 0x33120e7c21d0b9d)))) (q (q (q (w 0x9cc597420798d2 0xbbc4768b6c849b 0x95664f880684a3 0x96e26584cd126d) (w 0x33420bbc177100d 0x1346c8425f9b62 0x5446986a684c7 0x23c1888c951582)) (q (w 0x8c3ff426582ae 0x17c41ed889d04d7 0xc441548cd1100a 0x2574666895e84df) (w 0x34b440487a904de 0x1ff43e08ac111a6 0xac3fd8311002a 0x26fc46e8ce71bf6))) (q (q (w 0x23c129826505c2 0x3254649821f1b02 0x71c30485fe84a7 0x99669f81f105ba) (w 0x54132825304b1 0x245c1888c951926 0x13ea129c311192a 0x39342e742658046)) (q (w 0x98a137c1f903e2 0x31740db83e71b1a 0x266c01f81850f22 0x245c18a826f038e) (w 0x97c10f8c5f0622 0xc443a78ae90442 0x89413284f704a6 0x94403403f84a6))))) (q (q (q (q (w 0x13242f887fd1cd6 0x8fc4758667043f 0x1804167405d80ba 0xfc008425391d6) (w 0x1343aa403f8046 0x13243c883e718b6 0x6dc6e38b8d0482 0x7141668e2d030a)) (q (w 0x8c17181570382 0x94c16f83150622 0x8c3ff805d007e 0x31dc2bf80f4809b) (w 0x1343008b8d19a2 0x3d610f805d97ce 0x320dbc04d1b3d 0x385c0db40318062))) (q (q (w 0x110c078810e836f 0x367c15d82a6821f 0xb8418a8185021e 0x3d602680f5036e) (w 0x13407a8b711b3d 0x3d624787c0809b 0x134469826b0ffa 0x144c29a403f807e)) (q (w 0x27c123404d99b6 0x61630781c6821f 0x71a0dbc0931a95 0x54403421f995a) (w 0x132409d82f88483 0x7fc10083cb0a32 0x163438c89db0a36 0x4ee33489b70e16)))) (q (q (q (w 0x2ec081869300f1 0xa4c207823700a6 0x25940bf817d0cba 0x1b8c17f84d715be) (w 0x254445287890d32 0x24ac5598c57146e 0x57455d811d1196 0xe24011880b00a7)) (q (w 0x213203cc7f90fa6 0x1f6c4198845041a 0x8c27b801500f2 0x14c1b984c480f3) (w 0x211443484d702ba 0x2ee51b89510fc2 0x1ef410383cb1215 0x2a5426484550fa2))) (q (q (w 0x21342638abb13e2 0x8341bb815d142a 0x232c4958a3712a2 0x2ec3e98023002a) (w 0x8c00a87f900f2 0x14c1ba84c480f3 0x20cc41c84d702ba 0x254403c88410fb2)) (q (w 0x13dc3fc8015146e 0x8ec3fe40798046 0x1e401180151016 0xe3c26240798fa6) (w 0x14c34c895102fe 0x57417f88a5146e 0xe4c3fe87f909ae 0x8c40587d3002a)))))))) (q (q (q (q (w 0x2ee04f86a680a7 0x2ec4208abd101d 0x5f62928ce48207 0x14943ca827f0c4d) (w 0x5fe00a8e4303a6 0xefc58c821700e9 0x390c0e9852502fe 0xc743f44075802a)) (q (w 0x8c00a8a631972 0x1fa2100c52509ee 0x37fa123c5250d86 0x8046b1824707e2) (w 0x380c005855d09b2 0x390c0e980750f1a 0x25e408187eb02fa 0x149427b8023002a))) (q (q (w 0x302c14b8ab880eb 0x1a2081c525002a 0x27543f589350d52 0x8ec3e9407580ea) (w 0x14c3fe80751016 0x1fe400a802300f2 0x49c00882c680a7 0x199433185af192a)) (q (w 0x8c00a805d038e 0x1767368010802b 0x20c0c58aed038d 0x146460a804501ba) (w 0x11625582e90956 0x19c4ef80710d0d 0x65a033c3f7070a 0x143403e8071821a)))) (q (q (w 0x27c34140758a2a 0x1c346f7854f1656 0x2294465810b0ec6 0x14ac01183cb09ea) (w 0x13d408984f7126a 0x359430881c6824f 0x8544c78de50086 0x1d409387eb04ae)) (w 0x277c200851516ba 0xaf43088d6482fb 0x317 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,864759855918538810),(1,2312474501607698000492699035222022),(2,2140056527769685803014),(7,6491079259499060065926141603659786),(8,15033811097),(9,16980517099),(10,76473745668185914948878504),(11,1657386792527667271),(13,1950094376000937998),(15,11745173639),(16,1058470170803470504),(17,2072801),(18,6899613772102794707031),(19,16443252917),(20,1094477526204850332),(22,190771106127897),(24,59847953065576833704083592),(25,117655461904409),(26,41875590804630882614276816020347166767),(28,1049431629829365782),(29,1035930730377879720),(30,1121529913650462901),(31,139102583791803),(32,9187573052624592257192),(34,616567590109632635485386121361),(36,9298280541962477576307),(38,1121523315909337257),(39,1135009371148263485),(40,133605495595214),(41,133605763842204),(45,623994322949931871566257651759),(46,1008923974544007311),(48,1089973374874738710),(49,73148646090758643333464090),(50,102816283852946),(51,4564086917612886460450525691453585),(52,157240632401967),(53,11745411211),(54,128656686538895),(55,129205167054875),(56,8117526747124300193932),(58,68009936607636935398269067),(60,1094503367412547740),(63,1099011912292016284),(64,1558304300445851707),(70,136905372786893),(72,64875548499985),(75,9335110965419515945117),(77,9039999100033573544106),(80,23575750664013640577925126),(82,8634112156672665083962),(84,113809252556943),(87,113811198910599),(89,16711688373),(90,14362542231),(91,1139543211104600221),(93,64876488024090),(94,37478951172067865624117276),(97,1058472368350290088),(99,66526963753040),(103,37481017220918218510893084),(104,1053955570422087722),(107,102265051332630),(111,1035951071007408281),(112,1121528813870317752),(113,563016481593196636),(116,1139534415615697111),(118,1277979),(119,3984978658962830909454),(121,8634098645878145671337),(122,83570803351639),(124,37783101309046965963980814),(126,1080992563899531343),(128,463919145969901590),(129,8966203116541292896443),(131,1139547611231617193),(133,8855139781801157451823),(135,1288072928097067030),(137,16242098295),(144,3172948079714691530758),(145,8855365002466604007528),(146,927820695994753046),(147,599235523197390582125738295343),(148,4706088545755149215797724698443910),(149,134156727574675),(152,11409154063),(153,1022573233015100677174189482056),(154,6936876264897720742038662235111430),(155,86446866914381593856647190),(156,913671083216936235473612169230),(157,4929182671992932114451281350582351),(158,7600900826617550602255),(159,113259362304026),(161,74962034928279072310681614),(162,127008761127081),(163,102815746982031),(164,68009752032118603607384209),(165,1855518784363028497),(168,1094503917571219660),(172,65288156192370657376477319),(173,7342856267822834877408266093674538),(176,213858971246598),(178,792301272364126094732904570886),(181,4612231017211802509372),(182,102816283852951),(183,15975916274918449750063),(184,1035930730713440424),(186,8855220860888503820344),(187,15385147570105860194363),(188,113259563843727),(190,5050919225018742483241337256788107),(191,614091710400100364491452440710),(192,1058458625931436205),(193,4169432588352093806640),(194,9335174029561348587688),(195,117657878806671),(196,10552618576337215291479),(197,1121520016569049241),(198,10552672619532743835735),(201,34155991763778153507987503),(202,113812004266123),(204,62266763908460929727529007),(216,38884584360818232744685082967682777135),(218,136355549880457),(219,12322934004626561294353),(223,222104838832168),(229,238057152774192),(230,9297996768450131271736),(231,8892384600202501546153),(234,8301904130713463357593),(237,1837537373685710920),(240,16643973235),(241,127005338443918),(242,136902150955161),(243,500955465493016581314313510778753169629198),(244,9298240006267967332527),(245,1747449987371507729),(251,20771581043229581080891501058732474374),(254,106114416181401),(257,4612217502013128876111),(258,136355683942519),(259,531483585271160902),(260,3416435),(261,11585037196439035527179),(262,563014831788646429),(264,1837533525663408153),(268,5111783787408689496964476267896985),(270,1053970418393014441),(271,842272098110210202),(273,1581113),(274,133053457752237),(275,856757880895129283776582205459),(276,1058470171138973866),(278,8671010148973494280327),(281,544999883389018172),(288,1761394),(289,9187582064221826457745),(291,5111781311830805532668080088989868),(292,3288653839),(293,1058467422225785007),(294,4612217505310187151377),(296,940931153109909574209830920251),(298,1058472919313989746),(301,213311766110280),(302,104576326562176978068389894),(304,1121529914053157089),(309,2072672),(317,4206091864026900660242),(322,1121528812863299737),(324,126455582638248),(326,9187451429043555442842),(330,4612194968620352626705),(343,12322933991431280402446),(346,2361439975203838165016),(347,68725987008571),(351,106114214764697),(372,1121529912375025817),(377,172627352576042),(381,1441288230401482800),(390,13651153631026661179442),(396,531486885416665136),(397,64877696229402),(409,842272097640358027),(414,15436013655),(427,139104060317896),(436,75264635291046463315312792),(447,1085496717980852429),(449,1058470171138973835),(454,53332488675387),(457,15436791927),(460,129661279064764051601571852),(463,129207784546474),(469,435611610307806968107820274095735599087656),(474,6937292221817864303946193541742614),(479,1121530463943221474),(480,14027415695),(486,193520556695629),(494,63228093325338),(500,132505379938511),(501,133056343752823),(504,8892389117548709028049),(508,1135035756072149085),(516,1080987069898670224),(517,1008923428546789520),(520,108203214755541697383768079),(533,1121529364297031849),(536,563013182521270351),(537,37481165033591828967596120),(539,119311374639250),(540,121510397894811),(543,9298280541963551178924),(551,886400735277397600363675836439),(556,13651108587333000814642),(571,481941790816600143),(581,9187523502581048737944),(583,64877696311321),(586,119304931254364),(593,123709622419609),(601,1117015867454570648),(602,517962341498183702),(628,8966135557047914545298),(632,138553499295900),(633,1585329197751664657),(644,1504246261309030447),(666,1121523315305357481),(667,45084943278102),(668,4169446099150103339037),(669,108203214805083494590242854),(682,7627077364375673550625158113984584),(686,73450914551748141218373770),(690,136905372598473),(702,8486430111648174964870),(706,563008783803605009),(711,279807396055062014498382626822),(729,5111761502069355881076333819035788),(736,1121524965713928361),(747,114860719424487788795879453),(750,1695830),(786,4169428079254035374094),(791,9335174031210549403860),(792,103367511526622777727115286),(804,131957033476281),(810,128108541108394),(816,76473745654662473696542925),(820,3473526),(821,213856219643910),(822,9187568552324171129057),(823,104581381519562153650970702),(824,218254266155014),(825,213308745809960),(827,222652312666118),(828,224851335921670),(832,3547451),(833,100953940049993599566864398),(836,2957581),(840,3547409),(842,64875548573744),(845,139101979648157),(852,2351222),(855,3539062),(856,220455571390504),(857,3187043),(859,129204361502859),(863,157242646298646),(868,3547439),(869,136355079839911),(871,53332219764758),(873,102816485367922),(876,3416379),(879,856730677998548973067457716295),(883,1523739),(885,3547457),(886,3187015),(889,3285347),(891,12987642818567015686224),(892,224306009833544),(893,3285353),(895,9335174030110903369933),(900,1843286),(901,3481935),(902,3514703),(904,1558304301452484637),(906,623994323983012609882535231547),(907,190222692925451),(909,3514711),(910,36271058496239748084465688),(911,531486884946960457),(916,3514715),(921,15436013683),(923,4169450606599229636687),(924,55500380607805228236394189026658746447),(931,3449191),(932,3481959),(944,8633513126243366199325),(948,16980344949),(949,157235464552465),(953,3449203),(954,106114214789273),(957,50583038017550),(963,1058470171071963311),(966,133605831123122),(972,563014832392863836),(973,3440758),(975,517970587902730319),(977,1085496716638412973),(979,1080969473349263407),(984,571996610354788230786503475374),(989,1094503917571096749),(1012,76171182131347189663367340),(1015,562985691509096462),(1018,12953297049),(1060,599232802376341099175820443793),(1082,14832836817),(1083,136354878636151),(1084,7919329302),(1085,13208413754460270772294),(1086,3383583),(1087,1121528814138876077),(1089,12953297041),(1092,19193618454),(1098,119311441690777),(1099,3383599),(1100,436897547735482390),(1101,224855966539786),(1106,3383414),(1108,545000433883217976),(1109,64877696352336),(1111,64877696319568),(1113,9150666051479267770566),(1116,116562259992721),(1118,3547423),(1119,76171182140351087295832212),(1120,53331682893838),(1122,12953493657),(1123,1441214007528063023),(1124,1080949679992873053),(1125,3506294),(1127,19193618446),(1128,16643973207),(1129,16644751479),(1133,102261091696727),(1136,109962371203209),(1148,3121505),(1149,3514721),(1152,4169401058206027399182),(1153,4612172457769041354808),(1154,102814874558598),(1155,3383643),(1165,3449175),(1166,531486884946968655),(1168,1135043459901522039),(1170,123709622001783),(1171,136354475982937),(1172,3416445),(1173,3514655),(1174,1121530462063755417),(1178,1843278),(1179,213310893555784),(1184,1950120765420855310),(1185,129205167055014),(1186,1062978718233223343),(1188,3383631),(1192,3416411),(1196,9335174030110903435433),(1197,360331405596770321),(1198,1085494517078286505),(1202,64875548606512),(1203,563014828969820189),(1209,113812809572518),(1211,1117025214578606248),(1212,12483526683),(1214,7919026190),(1216,3481969),(1217,138553498763357),(1218,1135039063399211180),(1222,133053457793194),(1223,770203506942501000),(1225,9298244509315087302825),(1228,545000433077911608),(1229,102816753819802),(1233,1013416030574543001),(1235,9298280542513307295960),(1239,129205167054990),(1241,1117027414004408500),(1243,3481963),(1244,1085495065290580110),(1246,16980344941),(1247,1094477525533655194),(1250,1085494518957596873),(1252,136904298930380),(1255,9298280542513307254996),(1258,8966176092743968186543),(1260,9187577558973267247304),(1261,531484136838914090),(1262,132506252378321),(1263,123709286916241),(1265,977398780709625990),(1266,1842129483595890698),(1269,136905573990569),(1270,11678121999),(1272,157236001456153),(1274,563016481593032760),(1275,64877696352344),(1276,11140718607),(1279,3099408829990284967942),(1280,127007620407462),(1284,136905372786896),(1286,106115221397657),(1288,3210107309380807507974),(1291,8523206506205483950226),(1295,436897547735482382),(1296,436897547668373521),(1297,1558308698827866138),(1298,62871522074282909435568268),(1300,436899747296067610),(1301,1040455772025503878),(1303,3579064711052628934726),(1304,623993417178057513059625566343),(1306,1094477525533565062),(1307,3407990),(1308,8670987639222433071242),(1309,563014831117631517),(1310,68727396376664),(1313,9187577559523492823249),(1314,1589839395724034140),(1315,1067482319471329453),(1317,531457745338384410),(1318,123159665131676),(1319,9150593984532132405340),(1321,123708011643033),(1322,111225344855148633803726895),(1323,69520909405732027682111622),(1326,1121523315976634537),(1329,73450914556265487358607560),(1331,1040455772629491847),(1332,1121530463808970968),(1334,127005338247303),(1335,129758143275051),(1339,1121523314097250473),(1344,193522435891288),(1347,1062978719843991756),(1348,68727396376656),(1352,98416425255046),(1353,1121528814205984976),(1354,157235464585233),(1355,1117024663345487984),(1361,1558314197728223261),(1364,1099011914909532372),(1366,1842029975445053484),(1370,139104395952333),(1371,9187573055923462873301),(1373,7919058966),(1376,136902151184556),(1377,64875548606520),(1379,76171292834334579537576138),(1380,26297235985448174767718406),(1384,4612217505313006092368),(1385,111225787599529900205940815),(1386,30830486416546749686562822),(1387,64877696319517),(1388,1139547609688015048),(1389,75264524642109967228846280),(1390,8633859946850014077069),(1391,190223900885021),(1392,12550619187),(1394,66498742309027761852973196),(1397,5132066197314019215469570044534936),(1399,139103053611165),(1400,138550948364315),(1401,28723585139),(1403,136352327991353),(1404,14020088509751939129436),(1405,1842015679511912458),(1406,128658296430691),(1408,1121523315976626377),(1409,9597534230),(1410,531488535422451799),(1413,76171477315286115515269330),(1414,1094504467595583690),(1416,1062978719844016334),(1418,4612208489316651565116),(1420,134702188298408),(1421,1504313881341321230),(1422,1094498968359354514),(1424,25390357139784014084825094),(1429,8560329705974331482318),(1431,563014828969910320),(1432,1044962122310992040),(1434,76171182131347189529133243),(1436,132506654998729),(1439,9335043359743427674168),(1440,1292591922296774670),(1442,9150593986187239162008),(1443,32038452888361113923944458),(1445,136905372598441),(1446,133055068405939),(1448,14020088512500852293692),(1450,136903762043084),(1452,136903761952921),(1454,136902150979737),(1455,623997044361407791259610415304),(1457,139103993299117),(1462,1441220604597854264),(1464,139104932823221),(1465,1135044011537080521),(1466,531488535422451794),(1467,1094443436847095837),(1468,136905372786769),(1469,136905372827817),(1470,614090803558139187331616596134),(1474,16174096465),(1475,129204361732238),(1477,1121529911972421813),(1479,123708011643037),(1480,128104850071694),(1481,1058462474557808840),(1483,15827837887833084313622),(1485,4169450602750334599185),(1486,6937391257021560563716393039151176),(1487,139103993299149),(1488,1139539913106686152),(1494,106115221397649),(1497,1121529913046376658),(1499,1117015867454570701),(1508,1121523315305160857),(1511,531488535422320690),(1512,4169432588351825109009),(1513,1540294300385599510),(1514,1540294300385599558),(1516,1139547609419415733),(1518,139104530170037),(1520,132506990534801),(1522,531457745338318874),(1523,139104932995265),(1524,7674633752569162375303),(1525,9298280542513239957673),(1528,74962367014719950362837190),(1530,134155586912370),(1532,134154512908402),(1533,132506654998697),(1535,136349642924089),(1536,1058448728716075162),(1537,1094503917571096746),(1540,1035952721415782575),(1541,1094498968627798197),(1543,1441220608355999797),(1545,27179311110),(1546,123709890822301),(1547,1441187618846318617),(1548,1819489987075645487),(1550,8744693553474032943246),(1551,436897547869970461),(1553,1585329197751697425),(1554,129205167055002),(1557,71032915207958055708082318),(1558,124259378307186),(1560,32039412254177976394047494),(1561,99517816004722),(1563,114912791191690),(1569,102814673166450),(1570,990879889489027212),(1571,8597119575042276073612),(1572,1585329197751664719),(1574,127005338452137),(1579,19193372686),(1580,1558298802350678045),(1586,1040450824424702118),(1587,114910240563337),(1588,2744438),(1589,9003105604190109917365),(1591,127008760782983),(1594,1121528814205796553),(1597,13577884615423382650984),(1598,113259361722383),(1599,105560699969583),(1601,64876488024086),(1602,136905372737737),(1603,1585335794821431325),(1604,1085496717980573866),(1608,9297807593624872656977),(1610,12550791341),(1611,102816418226344),(1613,12766200854577230307354),(1619,886434588447054839993682411584),(1620,1139547061341700269),(1623,1837521980254511180),(1625,138548934877277),(1628,132506722246868),(1630,10469777501),(1632,139104396075240),(1633,36271648864101102483046444),(1634,1504261104783188038),(1635,1504261104783187982),(1639,51989713904173907562283144),(1642,124258908258418),(1643,1058470170803527855),(1645,136902151053472),(1647,76171219011303095642980518),(1648,123709286932626),(1650,127008761045127),(1651,96218610016391),(1654,1067481219825541326),(1655,11745288327),(1656,130304208887976),(1657,1099011915513651410),(1658,12322861933837510909966),(1663,1585329197751697487),(1664,1053944579131539622),(1665,1053944579802652841),(1668,702640713217318928),(1670,1139543761397178538),(1671,136905372827879),(1672,139104932954293),(1673,16711688361),(1675,1558304301116940314),(1679,7896161342680993431751),(1680,102266662445191),(1681,1099011914909302964),(1687,1117024664621293736),(1688,1080981022584717456),(1689,1135035757279961163),(1690,7919329294),(1691,1855545176132223056),(1693,1085491219280551951),(1694,1135044011470176425),(1696,1103511113872875695),(1700,76171182131347189864710316),(1701,100949475365900790123339790),(1703,1062978720179241074),(1704,900812294585450633),(1705,1761376),(1706,13824811023),(1707,1139545409590984885),(1708,1058473471284658290),(1709,1008925627905581208),(1712,1049437680969285774),(1713,15637995687),(1714,1121530462734844057),(1716,932356183070220359),(1718,108203214755541698524864550),(1724,9150639029324163661929),(1726,1630361895557521450),(1728,15772115119),(1736,7674777876003038527624),(1738,13651122103080490647639),(1740,1761358),(1741,136347831410803),(1742,136355683213429),(1744,111612980969628),(1745,136353804386393),(1746,7453326875124634099821),(1748,1841985993033531402),(1753,136903225057464),(1754,563016481593065532),(1758,1139547611231748280),(1761,66498447125093785481150608),(1763,14362542103),(1764,1504330932227276814),(1767,132506722099345),(1769,1441214007528095791),(1777,15101075601),(1779,12322888959833724805134),(1785,1441218405574606873),(1789,113811198886023),(1790,9187573052624927580329),(1791,8892389117549044465872),(1793,1094498968627724434),(1799,1121529913650340019),(1805,1040455772629491878),(1806,534854781291756142804694270086),(1809,1558298802887548957),(1812,133605830647955),(1814,139104933011676),(1823,139104396075216),(1834,121503954509912),(1835,1139547611231355037),(1837,132506654941329),(1842,102816082665614),(1845,16241320023),(1850,136904834941030),(1851,1121524412400894064),(1853,127007485976711),(1855,119305401188449),(1857,102815948292142),(1860,1558314198265159709),(1865,157235464757270),(1866,1288077327485755417),(1868,1139547609419391129),(1869,85769826607192),(1871,13825605647),(1872,190221686292539),(1873,9335174031210079502548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f409380a30fd5 0x10044ef8b5d00ea 0x8343d240758a2a 0x26e439c80930f6e) (w 0x23c69d81c70fd6 0xf2c27a866f0d06 0x1c3451b89510b76 0x28e01184f71196)) (q (w 0x5f612b823d032d 0x5e463381870299 0x5f60be81c6830f 0x1a0c3d780911041) (w 0x61c0be87eb18fa 0x232c38680a3021a 0x201c2958adb07d6 0xc7c28683cb09ea))) (q (q (w 0x13dc69882850316 0x24628a8b5d0a22 0x61c0be81b10fd5 0x193c08683930552) (w 0x2443018ab700f2 0x62c28683cb09ea 0x144427b8d31050a 0x66203cc51516ba)) (q (w 0x5bc413409189ee 0x232c357870d1bce 0x2440b7c3930ffa 0x180c32783930552) (w 0x1fac3368d0f18fa 0x1e40e387a30b42 0x14541e584f516ba 0x13dc69882850316)))) (q (q (q (w 0x2c440d840798a22 0xf2c27a84f70a52 0x202c6d280ee8123 0xa0c09e8803100a) (w 0x2aa42f6851b0a82 0x13dc01184f5126a 0x31f40b740ef99c2 0x4140968cef0fd6)) (q (w 0x14c0fd815502a6 0x8c27b8b5f0ade 0x36cc28a8b5d0796 0x144432889dd126a) (w 0x31ea082c07909ea 0x4b663e87a70272 0x153c67781398fd6 0x7c09c413d89ee))) (q (q (w 0x2d741e5813d02a6 0xe6c1d2854f0a2a 0x19444ee8db3080e 0x7e27b80790a22) (w 0x14c00f804b1c39 0x36cc27a851516ba 0x7e28881051792 0xa940a78d5102a9)) (q (w 0x4145e4801f0c2e 0x14440118d651b66 0x48a00fc0790a2a 0x13d43fe8e6b09ee) (w 0x8c4e7854f13ba 0x14545ae80790a22 0x41627b812c8097 0x1fac077817904b1))))) (q (q (q (q (w 0xe6c2928541020a 0x19142038aa9074a 0x13d427b854f06ca 0x1fda077c2610796) (w 0xccc3fc880b0fde 0x8c27b808f0162 0x311450b40b180a6 0x152c0588257020b)) (q (w 0x143418e83a70682 0x13d427b80530a2a 0x95c11e81048247 0x48c1918a010162) (w 0x71c02985150a1a 0x152c50083408163 0x13d427b80b103b2 0xeec0e5870e8163))) (q (q (w 0x9643f58c7d0f4e 0x13dc2a583250056 0x52c3fc4105926a 0x1e9c12788970f52) (w 0x7240eb87eb18fa 0x98407780b1020a 0xf2c27b804b038e 0xaa428a8b5d00f2)) (q (w 0x12e00f82c5057a 0xa24004821309d1 0x1a0c63e87eb0afa 0xe4c29388cb0e1a) (w 0x2c627b893509ea 0x2c406181750ff1 0x71c4ee84f50726 0x2d7a058c2a90796)))) (q (q (q (w 0x12c0588b7313ba 0x2d7400f82bd058a 0x1454288802300f2 0x32540be804e803f) (w 0x1a5456180350fd6 0x143401184f509ee 0x5640ee40358a2a 0x96404786828097)) (q (w 0x1a0a027c4f50186 0x13d404783c10042 0x1b7c1db40798796 0x2c4401088bf06e2) (w 0x145428683cb0046 0x2c627b8401126a 0x1a0c04f804f0fd5 0xf2c162804b0162))) (q (q (w 0x14a440389350a2a 0x2d7c4ec84450316 0x1ca4386851107fa 0xfac00f84011196) (w 0x12e27a87fd0046 0x19440aa80430add 0x2d7c4ec84450096 0x100428a85110046)) (q (w 0x201a025c01f07fa 0x146c027ce6b160a 0x13dc2f886451656 0x2c627a87fd0096) (w 0x1fac0858c7f0631 0x1c5440640ef8a9e 0x3240778b87006a 0x71c170814d0322)))))) (q (q (q (q (q (w 0x108c5a680ff01f6 0x13dc058864b088e 0x145428683cb0046 0x2f2400f8401126a) (w 0xaf415485110096 0x13d43fe8e6b0586 0x1fac672800c806b 0xb0c2958075024e)) (q (w 0xc8c01a8109021a 0xff41fb84010096 0x1adc3d840b1803e 0xff427a8021186e) (w 0x3ba07dc4f707ee 0x71c07d85411092 0x434222864b0162 0x1ff47358323006a))) (q (q (w 0x13d427b82bd0586 0x24d41fb83fd0796 0x12c5e4801f0802 0x13c3fe40358a22) (w 0x34dc085404f8a36 0x162c3fe8e6b114a 0x13c0108b1100ce 0x13dc0e38b870fd6)) (q (w 0x24d428683cb09ea 0x17c40258bc90802 0x55406486510a9e 0x35940118617088a) (w 0x145400f80350a22 0xb840c780608097 0x2a4400680f70ffa 0xdc066804b00ea)))) (q (q (q (w 0x11140a78155022a 0x143401184f50c2e 0xd46b2801f0a2a 0x18444ef40378a22) (w 0x7c01a8d65006e 0x7c1218d64806b 0x1c44ef4037806a 0xb0c0e380530106)) (q (w 0xd41748037058a 0x144428a850d003e 0x145418a82c6806b 0x14444f58035006f) (w 0x26a025c9df0c06 0x442027c4f70436 0xe9c6e1808b0016 0x143428a806195ca))) (q (q (w 0x336c4f5860300a6 0xd42888515038e 0xd4163404b8096 0xc5402580678382) (w 0x145418a404b8a2a 0x1dac0498b4080e3 0xd40e0803680eb 0x273c0fc82c6806f)) (q (w 0x12c01180350a22 0x8c0e687f88117 0xb1c4f584451b86 0x39ac045832100ce) (w 0x145428684f50ffa 0x12c15480350a22 0x337c09287ea80cf 0x1ff46e38d311cd6))))) (q (q (q (q (w 0x7040fc81f1139e 0xd428884f509ee 0xb1c03380230096 0x1422033c071006a) (w 0x22e3f588cb0e1a 0x152c192834114da 0x39ac27a84f70a52 0x1c344fc86828137)) (q (w 0x26c3f48a5d1196 0x7e40f887fd1cd6 0x24d40388037058e 0x2dcc033840107ee) (w 0x8c27a84f70096 0xde01a85110796 0x12e431843110dd 0x201c40584311005))) (q (q (w 0x8c49a84f50ffa 0x33407f803080cf 0x150429f807d018a 0x17ac2f681970322) (w 0xc628a850d00a6 0x3fc0c882e101ad 0x39ac4ef84470846 0x143420089d90062)) (q (w 0xa8414d82bb0a2a 0x13d46e380b50ffa 0xa8c3258365006a 0x962018c511006e) (w 0x35243f585411606 0x14c735806700b6 0x101c4ec83a7032e 0x1454286802309ee)))) (q (q (q (w 0xa8415d81c50552 0xd427a8dc70ffa 0xdc151864b06ca 0x1faa02dc0310a22) (w 0x108c04880090afa 0x370c1c9844700a6 0xfd45348a4313ba 0xa8c150803100b6)) (q (w 0xdc0e181c50576 0x143427a84f70552 0x1faa018c5150a22 0x14340478d3b02fa) (w 0x19b4051897d0a2a 0x18443018445100e 0xd427a8dc713ba 0x171c07084010c9e))) (q (q (w 0xc428886510ace 0xdc30183ea806f 0x193c27a80e113ba 0x1ea201bc5110062) (w 0x20144ef8001052a 0x2e3c3fe880b0ff2 0x13d401b89350046 0x1444018864f0c06)) (q (w 0x16c189805280b7 0x13d408980310a2a 0x162c588806680b7 0x153c1e584f70b7e) (w 0x1d8c28880310ca2 0x1faa033c05b114a 0x12c74a8d49192a 0x232c49580670f9a))))))) (q (q (q (q (q (q (w 0x24d401a802309ee 0x1ff4403805b006e 0x146c582406789ea 0x17c427a87fd00ce) (w 0x16c28880310c9e 0x46c0874067900e 0xc6413387c5101a 0x1fac465892b0312)) (q (w 0xed4511407d8a9e 0x203408d81690826 0x28dc4a888070f8a 0x232c495879b1236) (w 0x2c440b288168123 0x27456882590a82 0x25f40c6856f011e 0x13dc08d89f10072))) (q (q (w 0x13d43fe8db3006a 0x162c465892b0dc6 0x22943b185bf046e 0x24d402d831904e2) (w 0xc4328854f006e 0x26e01183cb0a22 0x288c02f8277168d 0x2b440b482d91496)) (q (w 0x26c3e187d105de 0x1b6403e8245100e 0x16fc11b8a3712a2 0x24413888a50ec6) (w 0x19442a789350632 0x6241e585110062 0x8c02d88cb1256 0xdc27a80670ffa)))) (q (q (q (w 0xc428a8313006a 0xc428a831280b7 0x224041840680bf 0x143427b81c715ca) (w 0xdc6d980350a2a 0xc432786030c0a 0x16c02f80530a22 0x193c121805a806f)) (q (w 0x70403085110062 0x180c02f8053006e 0xc4327805b0c0a 0x1454288850d006a) (w 0x1ea412687f68063 0x13dc469813f15e2 0x20143fc802309ea 0x372201ac03113ba))) (q (q (w 0x1c401a40379d3e 0x14941f88a62806b 0x17e373813e80b7 0x1fdc0b4822713fd) (w 0xeec1dc8327065e 0x246c27a87fd0126 0x1ca4386892b0f36 0x10941e587fb1196)) (q (w 0x13d446984f7006a 0x201a01ac7a90062 0x144421880618276 0x13d446987fd0a2a) (w 0x31a46f340678062 0xeec56483b880e3 0x277446584250e1a 0x1f61e5811d023e))))) (q (q (q (q (w 0x27fc5e780eb0341 0x10944038d9d1256 0x28444ee805b1196 0xf2c038880b1002) (w 0xc9c469807d07f6 0xdcc1bc87fd065e 0x234c465870d0772 0xee425e84630796)) (q (w 0x246c495870d0342 0x24c03e879b1196 0x1ff401888d30f52 0x13dc01183cb09ea) (w 0x1f663483ba80b7 0x8c27b87bb048d 0x71410d898c8107 0x146c57085de8123))) (q (q (w 0x13dc40380911a92 0x13d446980350046 0x11e44ff40358062 0xd4041885f0123) (w 0x55c25e816308be 0x246c3b9892b0342 0x1c41b8879b1196 0xcbc193832500b6)) (q (w 0x234c3d4809300fa 0x13d43fe83cb0062 0xd463483b8806b 0xc446987a90126) (w 0x201a01ac3cb09ea 0x11541b881f70106 0xeec1dc8325064e 0x200440588cb0e1a)))) (q (q (q (w 0x16c01a811d023e 0x234c3d4809300e2 0xf2c27a87fd0062 0x1c3401b40358046) (w 0xf2c27b80351196 0x1fec01884f511a6 0x304c113403589ee 0x276c29187410cee)) (q (w 0x26404e813103fe 0x2c445238d4880b7 0x13dc1dc814306e2 0xc41e5802309ea) (w 0x1f601a8401126a 0x24ac3cd891b00b5 0x232c386807d0e52 0x4ec42d405b926a))) (q (q (w 0xf2c011847710c2 0x100449a85150a22 0x35e44314083806a 0x2c442c5805a8137) (w 0x2cac041809b00b7 0xc427a84f70a9e 0x28e2e980350802 0x16e2e984f700b5)) (q (w 0xc6419687470821 0x50c43188590f36 0xf2c27a808300b6 0xd420089350062) (w 0x2df4045405b8146 0x15cc45981f5064a 0x13d427b805b1656 0x24d41fe80310796)))))) (q (q (q (q (q (w 0x234a02dc0350802 0x22e018808389ea 0x8fc01081311635 0x2c446a481c50382) (w 0x24d41e5802309ee 0x21a2010c0350802 0x20416c806305de 0x95c05281ff02d2)) (q (w 0x104c3f58e65062a 0x2cac03e8079013e 0x13dc0e281c11a5e 0x1ca4018851509ea) (w 0x1c3401086af0d02 0x22c02d88071196 0x8c01a8401126a 0x26c6b6885880c7))) (q (q (w 0x2061bb815a80f3 0x26c03c82490631 0xf2c27a807d0102 0x26dc3cd87470062) (w 0x1c34010804b0cd2 0x24d4403808b1196 0x12e01180350802 0x263c6678b7d15b9)) (q (w 0x1b2c1a0802b01a6 0x12c59588b3036a 0x145427a84f703fe 0xd41fe84010062) (w 0x22c465870d0042 0xc9409883ba8057 0xff401883cb1166 0x12e01a8401126a)))) (q (q (q (w 0xac025813100f9 0x16c465870d00c6 0x13d43fe808b126a 0x104c2f98b748057) (w 0x5a417782d68097 0x35f40ff813080b7 0xac49a83cb198e 0x200c0458669136e)) (q (w 0x860458c690042 0xae0b38379098d 0x1da031c163044d 0xe642e1815d046a) (w 0x13542ca84c50cba 0x19e433886f90d16 0x18c4ff83b90132 0x1ca4403852510b6))) (q (q (w 0x1e2448d892b0e1a 0x1e6c465804b0ec6 0xcb428d861f114a 0x12fa03bc32f064e) (w 0xac4ff867903b6 0x246c495872900c6 0x814209879b1196 0x1dc42f8525100e)) (q (w 0xae1968327065e 0xb641778de3105d 0xc401a881d02d2 0x1e6653882a80ef) (w 0x1f640c887b1029 0x10041778de300f1 0xbcc010851b006a 0x12c403852500fa))))) (q (q (q (q (w 0x1abc3a3868100ee 0x7fc4a2851b0f36 0x1fac5c389850b0e 0xdc41dd808f0a12) (w 0x277c212802b076e 0x2e420089350042 0x8c1e58031006a 0x1494102402b89ea)) (q (w 0x8c405407790ee 0x232c386802b00f3 0x8427a803100ee 0x200a015c4f50ffa) (w 0x19e015893500ce 0xee403185911641 0x26dc193832f0aee 0x246c495870d0e52))) (q (q (w 0x232c334820706ee 0x19c54b88630f36 0x277c212851b0e12 0xd420089350042) (w 0xac27a83cb0062 0x15dc04c858e80cf 0xc9c1978cc700c6 0x24ac3868729136e)) (q (w 0x232c33482071236 0x21bc4348d330f36 0xac0338921109a 0x844ef84250a36) (w 0xc401a8401126a 0x8601184f50796 0xae585860b19e5 0x201a018c5250079)))) (q (q (q (w 0x182c40340678c0a 0x1f6304880680ef 0x14aa040c525100d 0x1804403408b8ba6) (w 0x28e30388068137 0x201a052c41b100d 0x107c40340b1883a 0x2e63018806816b)) (q (w 0x26ca062c5d30a51 0x174c4e740c98ba6 0x34e5858806819b 0x201a06bc78d100d) (w 0x2aa440340e1961a 0x3be5f8880681d7 0x201a07bc3bf100d 0x174c4d340fb958e))) (q (q (w 0x4260958806820b 0x2faa085ca63100d 0x36f4403410d8ba6 0x4465c58806821f) (w 0x201a089cb1d100d 0x395c40341159c5a 0x49670188068247 0x201a093cc03100d)) (q (w 0x174c102412b9bfa 0x4e62e9898c825b 0x201a09dc5d307d5 0x33cc403413d9a46) (w 0x52e57588068287 0x201a0a6ce29100d 0x28d4403405180a2 0x5564df880682a7)))))))) (q (q (q (q (q (q (q (w 0x201a0accb77100d 0x174c215415b9c1e 0x596751880682bb 0x201a0b7cc0b100d) (w 0x174c686417593aa 0x5f6635880682f3 0x201a0c3c261100d 0x2ecc40341898c5e)) (q (w 0x6362ae88068317 0x201a0c7cbdd100d 0xa4403403d807a 0x1fe03f88068053) (w 0x201a083c107100d 0x54440340418082 0x6462e9821882a3 0x201a0ccc5d30449))) (q (q (w 0x5fc40341a185d2 0x6c6123880682ff 0x201a081c103100d 0x54403405380a6) (w 0x1160228806802b 0x201a027c04f100d 0xc4403402b8056 0xd601a85188063)) (q (w 0x264a0dac4d110a9 0xd3c66241cb8382 0x1cbc39b89490266 0x200c40585050b1a) (w 0x18843ff87fb100a 0x19942d48d568267 0xf5c51741cd8cce 0x76e24b84f083b3)))) (q (q (q (w 0x7de3fd84750ec1 0x77c1d58d130ff1 0x161c3f581c703fe 0x1fec0fb824b0302) (w 0x188454984f9100a 0x76c68889f70e66 0x140c39d86eb0d92 0x125c1d4839d0ffe)) (q (w 0x21d423a84c916aa 0x11d472a41818fa6 0x3a607487ff03c2 0x28ec3ff85170625) (w 0x36d415482ff0ff2 0x784074880b13ea 0x11d426481811012 0x9c06440e98fa6))) (q (q (w 0x88c4fa40278cca 0x3a423a80271016 0x12643ff40279012 0x11d44fa8a3b17fe) (w 0x3260f088090fa6 0x1ffc0c0c47515ad 0x1f4c0f0849903b7 0x77c5ff8b3e83bf)) (q (w 0x9c3fc80c91016 0x3a423a880903c2 0x29dc0cc81c6804f 0x2b7a064cb7108d2) (w 0x2c5439785d5120e 0x202c17f84dd190e 0x11d40c087330192 0x125c3ff80e90fa6))))) (q (q (q (q (w 0x33c409c4181804e 0x77e3338b711a26 0x1ccc08680b3192d 0x1fe40ef880b1476) (w 0x3a43e984750302 0x9e01384970ffe 0x199c2d184f903ed 0x1ffc5aa80e909a2)) (q (w 0x315a074c7d3092e 0x22f43f584f91aaa 0x3a44058c870e76 0x1f4c23a84970ffe) (w 0x78424a4027804e 0x354c3e984d1004e 0x11d40f08ad6804f 0x436330880481d3))) (q (q (w 0x20120c0c31d1689 0x7e63fd81f7923a 0x1f4c27a80e90ffd 0x1f4c27a81da81d3) (w 0x201429c8d9883b7 0x9c3fb8803011a 0x2d543e984f50ffe 0x7ee0ed873301d2)) (q (w 0x241c16d8a6f18b1 0x140c39d872f0d02 0x57c60f84d10bb2 0x9c3fb84750b46) (w 0x2d543e984f50ffe 0x3a60fd81db01d2 0x1a0448389290bad 0x321c39d872f0e62)))) (q (q (q (w 0x1f4c23a80e91016 0x13d43ff80270fee 0x188c23a8e9a804f 0x9ac074c0270ffa) (w 0x1c6c23a8bd282bf 0x9c3fe86231196 0x11d451d87fe83b7 0x371a0fdc80b0fa6)) (q (w 0x57c0ed81fb0956 0x76e01387fd0c46 0x17420fdc4d716a1 0x16f42c5880507ea) (w 0x153c17f89670cb2 0xc0418182b48403 0x46c251820103f6 0x7bc3c487d31b8e))) (q (q (w 0x366c452877d0c76 0x27d401387fd0c46 0x57c40581db1012 0x3a43ff8bd308ea) (w 0x11d431188cb0e36 0x2832013c0270ffa 0x9c23a89f50552 0x584105851e81d3)) (q (w 0x15520afc6b30cd6 0x57c3a586730b2e 0x5aa0afc2ef0cb2 0x1ac428f855505fa) (w 0x9e436686f30df6 0xc345ba852f02be 0x1dcc3c48455069e 0x7bc35786810f36)))))) (q (q (q (q (q (w 0x17cc452877d0c76 0x11d44fa82ad0c36 0x1ff20afc11d023e 0x57c5e9416197aa) (w 0x1ff407487f902c2 0x186c465871b0932 0x2e3c57b40e988ea 0x18a44fa82a901d2)) (q (w 0x2f4a074c02708ea 0x57e31188cb0e36 0x125c25587fd1b8e 0x1e423a80e91012) (w 0x16602c8a2281d3 0x96c3358167033a 0x47c45789f70696 0x1ca4495815f023a))) (q (q (w 0x5865ea86231196 0x1ff431188cb0e36 0x5ae07487ff08ea 0x65c054814101a9) (w 0x1fec3d48085188a 0x2ad44028c4909e6 0x27dc40583cb0992 0x2bcc47d8a3d115e)) (q (w 0x225424f880903c2 0x1ffc013847502d6 0x188c24740a981d2 0x2dc41d68ae481ab) (w 0x2d5424884eb0cce 0xc4c1548b3e8283 0x2ab434a419788ea 0x8cc31a86f905d6)))) (q (q (q (w 0x3a0edc5f50bee 0x59c44187f915ee 0x4bc08d848313e2 0x2fa40a9400f9012) (w 0x1b8c5b687f703f7 0x6ac0fd4201914a 0x8bc5f241fb8042 0xbbc02d816904f6)) (q (w 0xac40fd87f7165e 0x20240108c0f0402 0x1c6c03186af0d02 0x24ac00787c10e52) (w 0x229437186971196 0x1ff446980231016 0x6ac27b87fb09ea 0x16e44187f8801f))) (q (q (w 0x306400d400f801e 0x19dc18a87f9181e 0x2ec7498167023e 0x18c00787eb1aaa) (w 0x1b8c495871b0e52 0x6ac45288cb0d5e 0x202c3fe84f70ff6 0x13d446988090046)) (q (w 0x2f240a481c6801f 0x2ee18a848a8037 0x2ec09581531a05 0x840d58a6d0036) (w 0x3c32580670ca2 0x11c67381288177 0xe4c03088030186 0x13d432580670176))))) (q (q (q (q (w 0x13dc3fd80231016 0x146460a8565100a 0x11e010800f0356 0x29c69a81530fed) (w 0x157c06d8393011e 0x3c27a804706da 0x840d58519182a 0x29b44f18a76808f)) (q (w 0x2140808801144a 0x12ac25389c91b8e 0x840d5804708ea 0x13d43fe84f70ff6) (w 0x1b42d94047801e 0xe4c0e08bfb0216 0x320c5128c4701b2 0x27242858dc7010a))) (q (q (w 0x8c0d584ab094e 0x18627a802109ee 0x1b8c46383150ff1 0x6c3e08e9510fa) (w 0x192c32880670552 0x201427a87fd0abe 0x18428c8c15190a 0x13dc3fd80470fd6)) (q (w 0x6e00780210356 0xe4c4be80451b8d 0x13d401081ab0036 0x11c3f58d55001e) (w 0x31459a400f89ee 0x6e08280490abe 0x1fdc00d8d9b0049 0x1ca425f8ea106e2)))) (q (q (q (w 0x232c2648c1509ca 0x104c31185191006 0x1ff400780e90862 0x8427a880b0ff6) (w 0x3e0d5802309ee 0x27b200dcdc712f9 0x964be8abb00de 0x20c00dc4f50035)) (q (w 0x1fec00787a90126 0x784028404589ee 0x6dc384404791a6 0x201400787a9126a) (w 0x200439988cb0e1a 0x13dc74f801a80c3 0x6e0078733034e 0x47c4048091097d))) (q (q (w 0x12403184130f3e 0x24ac38d87290ffa 0x25f41a488cb09ea 0x3a7c26484e7182a) (w 0x6c27b80350ff6 0x20043998061001e 0x147c025401b81d2 0x69c0c887431012)) (q (w 0x1ff46e3843113ca 0x8c01084f51016 0x59c3b5801b0a5a 0x24ac00787a9152a) (w 0x1fec0078e9f1196 0x177c14780048093 0x304c3a0851f0bb6 0x3940b3801d097a))))))) (q (q (q (q (q (q (w 0xabc69a8cc70772 0x1ea474f876b152a 0x232c386892b0ff6 0x1ea41ed879b0ee6) (w 0x124402800f0ff6 0x6e27b801b0a5a 0x6e00d86230e11 0xa5440584e70229)) (q (w 0x7600787a90036 0x42c3f580031005 0xe400856114ee 0xaec0e3808915c9) (w 0xc9419780030626 0x1dac352870b055e 0x12843fe8dc70c4a 0x12ac25384971392))) (q (q (w 0x6b43d4801b006a 0x3c74f801d0ff2 0x114c4ad40038ff6 0x34d40b487fd0ef6) (w 0xf6c00184c900a2 0x201427b87fb1d3e 0x3c3d487f70036 0x25f40c383928007)) (q (w 0x28241c9401d9b8e 0x7400f805f0093 0x3c74f80030036 0x3a7a001c4f709ea) (w 0x13dc3fb88cf001e 0xc46888ca803f 0x7e00f892b0e12 0x17a025cd350fed)))) (q (q (q (w 0xc46884f7001e 0x200419280ee8007 0xf6c31282af006e 0x1fec3fe87a90b76) (w 0x842e640379d3e 0x80c1ea893680bf 0x17c2cf88031b92 0x59c3358037100a)) (q (w 0x4fc072811f0e16 0x8c405897d0cd2 0x1ff41c487fb1d3e 0x126425484a309ee) (w 0x1ea401a84ab124a 0x1be201bc01b001e 0x59c33c813508f2 0xf3c072811f1236))) (q (q (w 0xcb44be879b027e 0x2ce4400405f80e2 0x1ea4404804700be 0x3a7c3fd89dd0692) (w 0x13dc64284f50ffa 0xdc60a84e1001e 0xa4417e8cc280bf 0x18944b283190d2a)) (q (w 0xf6c13987fd0002 0x24d43fc8e9f00a2 0x6c31481e509ee 0xd243d4801f05a2) (w 0x2014273880b182a 0xee41b880fa80c3 0x1c438588011b92 0x1441ed87fd0cd2))))) (q (q (q (q (w 0x13dc02387fb1d3e 0x139402f880500c2 0x3c3d4803709ce 0x11e02280378036) (w 0x14d402fc1e91661 0x4401855f0102 0x18944be80751002 0x1441ed87fd1b8e)) (q (w 0x202c25389351d3e 0xb442738c1509ee 0x6c40287a9003e 0x2042b0804080a3) (w 0xc9440083711ab2 0x200c1578d4b0772 0xf6c35280750e16 0x371c49a876b0126))) (q (q (w 0x14401a84970ffa 0x3c3d48805008e 0x25f201ac0370036 0x13dc0108e9f0092) (w 0xdc00784f51b8e 0xd601b8045006a 0xde01a81a70089 0x3c74f84f50039)) (q (w 0x6c01b8035034e 0x4012401b89ee 0x8c40580f91006 0x1fe4139801f05a2) (w 0x1fec1ed8e9f035a 0x1ea400d880509ee 0x13d46e387fd001e 0x16da007c035034e)))) (q (q (q (w 0x373c5f08d63183a 0x6e055825907e6 0x22ac06381b50fcd 0x7e0e0803a803b) (w 0x1ff2012c35d18c9 0xd631181e116aa 0xde0748e7f0ffd 0x1f045aa80d50ff9)) (q (w 0xee07487ff16b2 0x96c37684131739 0x116335825a8083 0x1ea4023c3d91b31) (w 0x65c0d281a90966 0x27dc26488af004e 0x28f4405803b1012 0x11d401a80e90ffe))) (q (q (w 0xd4c0ed80ce8093 0x266445481ed046a 0x1f0457b82fb1be6 0x1fe40b087fd112a) (w 0x246c37188090092 0x22bc01d8a3d099a 0x11d44fb879b114a 0x3a43ff802702f6)) (q (w 0xa4405e4035806a 0x374c0c9823903de 0x1bac1eb8a55118e 0x312439a89810e76) (w 0x12600881808077 0x432028c03501d2 0x5a450f83cb07ae 0x11d427c87fb1aaa)))))) (q (q (q (q (q (w 0x3a43ff87f700a2 0x9c40584eb0fd6 0x1fe2030c16b006a 0x3664168803b0622) (w 0x2dc40286650c8e 0x1ffc3f5831d0642 0x5ac23a817b01d2 0x202c01384eb00c2)) (q (w 0xd40748049006a 0x201201bc0370077 0x1ccc0288035011a 0xec46aa4049806e) (w 0x64c5d687f880c3 0x16ec23a854f0c92 0x93c133805a80c7 0x1fac030854b0392))) (q (q (w 0x16e624873b0d92 0x16c1928d550775 0x1fac013840900c6 0xec42dd80370e66) (w 0x3124397894907ae 0x11d402480e90ffe 0x152c47080dc80b7 0x3640478901064a)) (q (w 0x1fe46aa894080c3 0x21403180610352 0x1cec1eb83b1063a 0x79a030c4751892) (w 0x165c02a807b0d12 0x2fc0608cf506b2 0x2f441348b9b012a 0x260402d80610f52)))) (q (q (q (w 0x1cd436486911292 0xf5c624873b0e5e 0x1ffc013817b08ea 0x1fac01a838901d2) (w 0x1ff424f86290076 0x1ccc02480510c46 0x188c2ee403b806e 0xec3fd4037806e)) (q (w 0x13ac0ef4037806e 0x55c61288028077 0x1fec024ca210b0a 0x1ea401d880b09f2) (w 0x241201dc7ff0352 0x39d2028cc25045a 0x22c2a3854f15a6 0x1cd44c080511006))) (q (q (w 0x28f454086210e66 0x1ccc06840518ff6 0x3242c585a303fe 0x202c275866702f2) (w 0x11d427c846900a2 0xd407487ff004e 0xec0de8051806e 0x9c23a81810962)) (q (w 0xd4190831d01d2 0x11c457403b806e 0x1ffc23a81e1176e 0x5aa023c03501d2) (w 0x68c3d48047093e 0x1ea201dc0270076 0x14440587fb0092 0x5ac24f814109f2))))) (q (q (q (q (w 0x3a43ff802708ea 0x602013c03b006e 0xec01a80e90152 0x2646cc4027804e) (w 0x7ac050403b9a6a 0xec33c866b0422 0x21e42658119022e 0xee4fb88af1a6a)) (q (w 0x26040ec89bd002d 0x200a00bcc490e6a 0x202c00b8377173e 0x5e26484cf04b6) (w 0xb5c16d8231041d 0x5c7508d170bb2 0x241c33586770d7a 0x1cec39781170d02))) (q (q (w 0x20141eb8c491132 0x1fec04e8099011a 0xec399816909f2 0x1fdc0b5849f0f82) (w 0x1ffc01a8245004e 0x5e01b847501d2 0x1bfc40283d71b31 0xf2c3978a811016)) (q (w 0x5c4678a1f10fa 0x11d40b4803b0e66 0x91401a80e90ffe 0x1f0401387f7006e) (w 0x7e200bc16b093e 0x202c0f084f9156a 0x2edc4fb84c9147a 0x1ffc23a801703c2)))) (q (q (q (w 0x1ffa00bc03501d2 0x22a013c7fb03ee 0xd60a28c4d0442 0x94201bccbd07b9) (w 0x232a01dc6eb0f12 0x14dc3fb4047972e 0x201461187fe8093 0x149a028c72f0f52)) (q (w 0x21fc56040558312 0x13c141405b8622 0x28e2030c29f1632 0xc8407783850206) (w 0x49403080eb063e 0x7d404084f70482 0x2412a81d71ab2 0x1840924063800e))) (q (q (w 0x20403180f709ea 0x9540048d5903ea 0x4940ad817e80c3 0x6c2031c0810226) (w 0x30cc01880d71bfe 0x18c005818d038e 0x8427b802302ea 0x7d40408a2b0482)) (q (w 0xc603082551ab2 0x34c52e8a0900bd 0x2c21081130046 0xd6c1af8339070a) (w 0x5440938323066e 0x1860188081073e 0x18406b815b0315 0x1c1a040638102))))))))) (q (q (q (q (q (q (q (q (w 0x49c05284f7070a 0x18418f8031073e 0x9041a0406d8102 0x353c64484f71462) (w 0x18418f8031073e 0x18c036802b0102 0x15cc02f811280df 0x353c03785b90382)) (q (w 0x204030831f073e 0xe1202fc06d00c6 0x49c02f800b09ee 0x2e0118081073e) (w 0x2e4a02fc4671a3d 0x190c0854061866e 0x17c5fa80d309ea 0x17e01180310102))) (q (q (w 0xd040278d2119a9 0x13d40e380eb1a3e 0xc4040803d14ba 0x2d4006403d80be) (w 0xf40698d1f067e 0x2040308a87063a 0x38403980230062 0x13dc543404f8016)) (q (w 0x13e040804f0642 0xbc08182591471 0xd04085800718de 0x13dc18f80310482) (w 0x1604011832101f6 0xbe040800b009e 0xf406982411a3d 0xf601780230062)))) (q (q (q (w 0xc741af8cb901f5 0x13c2c080230062 0xf2005c02f0016 0x5ca005c00b09ee) (w 0x59c0ce402f829a 0x45c6d440318132 0x13e0b18afa807b 0xc8a02fc24109f5)) (q (w 0x15ac60a40618162 0x14c25586510a32 0x1540754063858a 0x41c04d810f094a) (w 0x21ba02ac2c50482 0x141c51e89f71922 0x1ffc036c8a50e5e 0x25cc53b406f8726))) (q (q (w 0x534621407183a6 0x11d40374075801a 0x1d2037c2410ca2 0x7d410e806b1bf6) (w 0x1c42938d3d00de 0xe846c8406b80be 0x2ac45c8a5716b2 0x1944037c4ad094a)) (q (w 0x10c67380ab1722 0x1ac0088071058a 0x17c00882c500aa 0x214c12688128087) (w 0x1b441287b310ae 0x11d4037843f0622 0x43c0f981d10726 0x2e4412c89af0ca2))))) (q (q (q (q (w 0x17c12082c50382 0x15600880430256 0x9046c083930095 0x15404780430256) (w 0x69c03140438022 0x10c0108a5300a6 0x3c0294043858a 0x144c01c865080a7)) (q (w 0xc5c0268dc70726 0x10c49a80530582 0x21e43fb40398482 0x52c2e0810e809b) (w 0x12c421e8ad880ab 0x7c40838d5b004a 0x904021803900aa 0x9046168164804b))) (q (q (w 0x154012852680ab 0x3d43ff4025820e 0x54412083930ffa 0x9040838d5b004a) (w 0x2292012c0390086 0xe46ad81510726 0x202ac2410086 0x2014267858d1206)) (q (w 0x1fe440588030ffe 0xe402a81cb114a 0x344c01282410ffa 0x2a043ff40558552) (w 0x15439780639016 0x15601c802508ea 0x31d2035ca811015 0x2be4258880506c6)))) (q (q (q (w 0x16dc40185f10172 0x24a42b081510c9a 0x2a0451e87310726 0x7043ff880b099e) (w 0x1541208d5b08ea 0x15601280390086 0x2a02036c47f0f81 0x2972037c4cf148a)) (q (w 0x9440540718102 0x200c038839280eb 0x904402858d1196 0x11fc0378a8111f6) (w 0x9043fe89eb0be2 0x162c522406f8f82 0x2d2c1e58b7b0dee 0x27ac2f884cf00de))) (q (q (w 0x9402a82410ffa 0xe43ff80750086 0x58c00c8ad4804b 0x2aec023847b00ae) (w 0x104c311815f12fa 0xac03e81428087 0x1560d78b5c8057 0x5ba02bc21b0271)) (q (w 0x188429d406f8482 0x1d60e180f280e3 0x15a03dc6210c61 0x46c09b4057838a) (w 0x2160e480708107 0x1c431087490cd1 0x22c5808ad880e3 0x195c47c85048113)))))) (q (q (q (q (q (w 0x1e1c2a08942811b 0x24e57781cc8123 0xf44be804f1575 0x232c49580310422) (w 0x1a6c044403d9b32 0x13d427c805f16c6 0x67404e825c809f 0x162c267808c8113)) (q (w 0x256468783cb1016 0x29a424585f11696 0x1fda046c8051cea 0x194c5b681331b02) (w 0x360401a8184812b 0xd60f08733192a 0x6fc04e81170ced 0x1fdc60b88cf1112))) (q (q (w 0x9b404a880b006a 0x231c18787eb04e2 0xd601885bb0552 0x25204ccdb306ad) (w 0x264405865b0612 0x33b42e282670fd6 0x193c32885f10a9e 0x22f44c08929006a)) (q (w 0x1cec39a87310dd6 0x16ec00b81e10a0a 0x168c1ab409587ae 0x22c0f88a010806) (w 0x71c2b08a5d0ca2 0x202c3e98b71009e 0x25426484cf09a2 0xc1c04685bb1b32)))) (q (q (q (w 0x188439981e1002e 0x13d427c805f007a 0xce45d04095825e 0x7c4045860d0a96) (w 0xb1c2b08a5d13d6 0x5c18384c916e2 0x17c01e873303c2 0x26609784f509f2)) (q (w 0x1cec37588bd0069 0x202a01ac3d70a0a 0x366401a84cf0132 0x78400b8307011a) (w 0x17c01e86210e66 0xd609784f509f2 0x1fac12880910fed 0x1cc413386eb1252))) (q (q (w 0x14140c181330e76 0x784399880b099e 0x153c1eb85bb002e 0x3a7c04380d88123) (w 0x1f4c0dc88c1011e 0x18340e383230d36 0x157c2b0809117b2 0x25401a864f0ca2)) (q (w 0x3664183808d07ae 0x7843998621025e 0x13e402f803d002e 0x15c3fb403589ea) (w 0x2e1c3f54057919e 0x22f402b808f013e 0x33fc09980578e76 0x202c26785bb07ae))))) (q (q (q (q (w 0x32c12b8b30810f 0x21fc205823f0116 0x282418a80cd1a1e 0x188404388051cea) (w 0x366418882bb038e 0x1ccc00b81e10a6a 0x13d427c805f007a 0x199457787d2811b)) (q (w 0x2cc404f86451182 0x2bbc02740958fd6 0x32543fb85390fa6 0x22c4018b01012a) (w 0x14d418882bb038e 0x13d427c805f002e 0x36645f3880507ae 0x132402b8cfe812b))) (q (q (w 0x201404a85a50cce 0xaec0e3808d17ce 0xd43fc85350622 0x366439981e1002e) (w 0x13d427c805f007a 0x641a68044806b 0x58c25d83b70772 0x1da45e740198062)) (q (w 0x27409080e7082e 0x644058abb033a 0x366401a8a890062 0x13d422484f900be) (w 0x232c386892b115e 0x200a00cc8ab0992 0x3a6466281c716c6 0x133c38e880b069a)))) (q (q (q (w 0x141c1e684c9085a 0x21f4385872f0a0a 0x13c0e340318d4a 0x134440587d31d32) (w 0x1ccc5e484c9099e 0x13e402f81e1002e 0x2e1c401403d89ea 0x1164608711011e)) (q (w 0x22c0b480970fed 0x2bbc1a48b010112 0x71c02287d3009e 0x2f2401880111d32) (w 0x186c0f080170e66 0xf4282873112a2 0x366401a87c10032 0x112427c84f500be))) (q (q (w 0x1e8c0478dc88063 0x21c4028e751372 0x1fe2022c1e10c42 0x19441888e750122) (w 0xc402281c7057a 0xf4282872f1292 0x1ccc0f080171792 0x1f0400880190c42)) (q (w 0x13e402f8d99006a 0x133c3cc401989ea 0x3a64496880b0be2 0x282473b8733057a) (w 0x13d427c805f002e 0x20142e6858b0b9e 0xc626780e2802f 0x313472d8093038d))))))) (q (q (q (q (q (q (w 0x1c440ff87d30caa 0x202c71f880301a2 0x202446587290062 0x162c2e7801703c2) (w 0xd43e080110b9a 0x1ea427a84f900be 0xf5c40283cb07b2 0x34d200bcd990032)) (q (w 0x4c43fb8a0903c2 0x70411f813901be 0x20142e68017038a 0x13e402f80350f82) (w 0x641eb83cb09ea 0x5e27a87ff1b32 0x1b43ff40198ffa 0x10e408840318032))) (q (q (w 0x5600b80151336 0x2aec64181571d05 0xf600b8da2806b 0x1163118035038d) (w 0x232c49580030d7d 0x371c00b87fd0c46 0xa32001c0170062 0x5c019404f9336)) (q (w 0x20c53b88588067 0x11403d84310fd6 0x232c38d892b1d2a 0x188c2098047064a) (w 0x5c3fe8079126a 0xc0198157009e 0x5c6e3803d08ea 0x122001c7c10062)))) (q (q (q (w 0x21e4225880306ee 0xce00c800b0fee 0x5c01983930099 0xc00c811b126a) (w 0x378c07e40338062 0x1fec0078a090016 0x8419e880b0002 0xb4400c84f70046)) (q (w 0x71c0ab804e8043 0x8449a80351576 0xcc01c80190236 0xc0188475007a) (w 0x234424740038f82 0x2e42018c0170ffa 0x38fc66089770786 0xc43ff40338b3a))) (q (q (w 0x1fec08088008063 0x3b455d403589ee 0x64404861f001e 0x1f0401880171b8e) (w 0x6408d815e8063 0x5446d40398006 0x940c781230992 0xadc000401580ce)) (q (w 0xb1c1b481148003 0x4405809b002a 0x5c3ff86cf0fa6 0x14c01880250006) (w 0x600c811b0072 0x1ffa00ac4c90229 0x14c00c8001091e 0xf144d740018072))))) (q (q (q (q (w 0xd2c020403999ae 0x27dc457871b17aa 0x2cc018403d9196 0x132446d87fe8083) (w 0x1163fe803f022a 0x67a023c6cf0fa5 0x1fdc64a88bd13da 0x202c03182b70e76)) (q (w 0x11a024c0170ffa 0x71c02280491106 0x371c0af80250082 0xc01880010ffa) (w 0x57a000c7ff002e 0x5c6e387fd0006 0x1f4c0168aa28063 0x202c401800f0ff6))) (q (q (w 0x13dc011800b0ffa 0xd40008031002e 0x1ff400180011b8e 0x19aa000c7c1002e) (w 0x2e12d80038e2e 0x13ea016c017124d 0xf43ff4031802e 0xec400b812d006b)) (q (w 0xb429680190062 0x116027821e8083 0x5c3fe86230099 0x4455d8157008a) (w 0x2f2400b87fd0c46 0x11e000804108ea 0xc6c5118c310339 0x188c46587291256)))) (q (q (q (w 0x55c61286e68093 0x47c08e85750092 0x96c1ba84be809b 0x1c5c33c866b195e) (w 0x1ffc23d804d1006 0x11c226811d023e 0x400880310762 0x1ff431188cb0e52)) (q (w 0x2de42834047802e 0x1cbc02087ff004e 0x5c3fe8623114a 0xec401a4027808e) (w 0x1ff43118047004e 0x1fe2013c52d002e 0x3a8439589070076 0xd6209880b099e))) (q (q (w 0x12201dc2170451 0x5a425a811d023e 0x15d400b87f7124e 0x10601880190762) (w 0x34d4328808f1ac1 0x3a6400081c7058a 0x6400b813b006a 0x9c06280310076)) (q (w 0x1fdc0b580010022 0xe43ff8041002e 0x31400080110062 0x2e1429e4019804e) (w 0x26e201ac32d1bce 0xd429e808f0a9e 0x226c6574035865a 0xe601e80430636)))))) (q (q (q (q (q (w 0xb414281dd1a01 0x44013801908ea 0x2f52003c0070002 0x1cc00388af1ad2) (w 0x400880ad04ae 0x4ec465871b0ffa 0x1e0188017004e 0x5c013813b0095)) (q (w 0x1c1158257011e 0x1e00080110032 0x1c3401a80711071 0xc63cd87471196) (w 0x9640478de70ff5 0x1ff440080310392 0x172c2a788cb0e1a 0x37c11f85cd0796))) (q (q (w 0x400880070382 0x5c013813b0032 0x96404288008063 0x199c01883c307f2) (w 0x153c1e588ab0992 0x37c11f85cb0b9a 0x1e6c00387470382 0x9c09d80010022)) (q (w 0x1e3ff80170032 0x24ac0cd81570089 0xa1c00240319196 0x200c0e384590e2e) (w 0xc4226811d023e 0x40088927050a 0x1ca416880170ffa 0x11d451b82091196)))) (q (q (q (w 0x4740058802800b 0xcc422a87290ffa 0x57c4fb8bd50656 0x1ff440080050017) (w 0x1c0008011003e 0x9c09d88cb0e36 0x163ff8019002e 0x96c08e811f0005)) (q (w 0x104c3fb838d10f2 0x200c00b87fd0276 0x6409d88cb0e52 0x201438f8017004e) (w 0x1ff4013813b000a 0xc2001c7ff002e 0x192c4f5854f089e 0x1623a879b0e8e))) (q (q (w 0x2bf400285f11b29 0x8240008011124e 0x5c3fe813b146e 0x644008003000b) (w 0x1c6c400800b004e 0x64013813b1196 0xe3ff80170ffa 0x1f4a003c00f00d1)) (q (w 0x8c405800f1d12 0x1ff431188cb0e52 0xe001800b802e 0x249c0098cb31451) (w 0x5c3fe84130ffe 0x1fd402d8d8112f2 0x34d2009c0030002 0x1fdc373803900b2))))) (q (q (q (q (w 0x188c46587290ffe 0x15402840198ffa 0x307c711802d120e 0x1ff4209800109a2) (w 0x7e00187ff002e 0x1fdc00f87f50fa5 0x161a00fc0030002 0x368461583c9130a)) (q (w 0x88464a87f5028e 0xc0008017007e 0x4c00b84fb003e 0x7e3fa80008027) (w 0x752009c00b0025 0x9e00081b30eea 0xc600188c50001 0x13ec1d8852d0031))) (q (q (w 0xc40e34019802e 0xc40e98e1a8063 0x5c27d80190332 0x268a00cc0130116) (w 0xc0d987750332 0x25e464d40358002 0x7c4658729006a 0x188c009801909ee)) (q (w 0x4e00b80030ffa 0x1e49a86a9000d 0x1fac00b87fd0c46 0x4e00080130022) (w 0x5c3fe80370ffd 0x400187f512f2 0x202423e89f68033 0x260c0fe815d0ffe)))) (q (q (q (w 0xfc3fe86230fea 0x440cc80170006 0x144fb40358002 0xfc0f487ff1002) (w 0xd40008011018a 0x1ff431180130032 0xc2002c0170006 0xfc0028983057e)) (q (w 0xc00c8199002e 0xe00580010022 0x63a002c0171499 0xadc1c6880b0992) (w 0x1ff400187f70ffe 0x78c0e3400b802e 0x199c67882568027 0x202c26480130382))) (q (q (w 0x1ffc04782b7071a 0x400887f71a6a 0x2c00b87fd11a2 0x2714030800c8017) (w 0xac1c1837f14ce 0x5da009c0030102 0xc398880b05de 0x663fc802d00d6)) (q (w 0xae0f183c712b9 0xc0c784c90719 0x4f405183e8805b 0x71c0198075039e) (w 0x2022018c0031952 0x249c40288010866 0x64329802d0062 0xc02f80010022)))))))) (q (q (q (q (w 0x1fdc00580170ffa 0x54405400b8ffe 0x1ffc00182b7071a 0x2c3fb80170ffa) (w 0x2c00f80048017 0x1f40be8664800b 0x95a005c003002e 0x560e38213028e)) (q (w 0x293a00cc02b0016 0x6ea016c7fd11a2 0x2ce4257814f0036 0x3c4084807707d2) (w 0x5c0aa806502da 0xa436981c50056 0x17c00280190026 0x325c00080110006))) (q (q (w 0x1400080110056 0xb2009c00300be 0x1400b800b1306 0x4400a80048017) (w 0x17412c40158002 0x660008011002e 0x232427f84f31a11 0x229400e802d0e5e)) (q (w 0x4c00b87fd11a2 0x400881d30032 0x54a009c00b002a 0x17c00980051cf6) (w 0x4e00080110006 0x6840338109086d 0xc00280170222 0x325a00ac0010026)))) (q (w 0x4400a8003004a 0x4e00280130002 0x2fe407f819502e5 0x1b4c2938d411802) (w 0x560b8800300de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,115),(2,1835194),(3,15100461103),(5,1117015865038176353),(7,1843357),(8,15033811097),(9,127008626966625),(10,8486434621845342060700),(11,215),(15,1581213),(16,1121520014823710834),(17,2072801),(18,16711491698),(19,123708011667631),(22,1117015867252285532),(23,1017899288095703154),(31,139102583791803),(41,15101067378),(47,15034073202),(51,136905640812658),(55,124257364779122),(63,1098981125563580530),(87,113811198910599),(163,102815746982031),(169,842269348122902642),(172,563014832258244637),(184,1035930730713440424),(202,113812004266123),(873,102816485367922),(1129,16644751479),(1217,138553498763357),(1239,129205167054990),(1454,136902150979737),(1540,1035952721415782575),(1569,102814673166450),(1610,12550791341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x149c1108147135d 0x2bc621800c8033 0x3200dc003032a 0xbc00d400d815e) (w 0x17c00a81950032 0x1400080110006 0x1b4c60440158026 0x4c0b8800300de)) (q (w 0x4e0008011000a 0x17c00981950019 0x40088003000a 0x340048152801b) (w 0x4400280150006 0x2a004c7ff0002 0x14001807f00ce 0x71c012802c8017))) (q (q (w 0x40088c950016 0x2401f89830006 0x7c3ff8017000a 0xc02980058012) (w 0x5c5ae88d28013 0x600280010366 0xc3fb81590fa5 0x8c00480011016)) (q (w 0x6002800f000a 0x234a005c0270009 0x1400180170042 0x1c3f540038002) (w 0x1400480030016 0x2 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h31 h55 h61 h64 h79 h88 h91 h94 h95 h109 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4044 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1025,Z2057,Z2992⟩,⟨Z283,Z1280,Z2231,Z3339⟩,⟨(R u65 Z452 65),Z1519,(R (R Z2456 u47 47) u64 64),Z3665⟩,⟨(R Z697 u16 16),Z1888,Z2736,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4067,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1064,(R (R Z2112 u97 97) u109 109),(R u63 Z3029 63)⟩,⟨Z323,(R u82 Z1328 82),Z2261,Z3462⟩,⟨(R Z536 u27 27),(R u98 Z1739 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1938 98),Z2783,Z3886⟩⟩,⟨⟨⟨Z177,Z4113,Z177,Z177⟩,(R u82 Z1121 82),(R u98 Z2160 98),(R Z3096 u64 64)⟩,⟨(R Z378 u16 16),Z1438,(R (R u45 Z2298 45) u47 47),Z3536⟩,⟨Z606,(R Z1794 u97 97),Z2624,Z3773⟩,⟨(R u82 Z906 82),Z1988,(R (R Z2881 u55 55) u64 64),(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4157,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1187,(R Z2195 u47 47),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z408 1),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2368,Z3613⟩,⟨(R u15 Z630 15),(R u98 Z1829 98),Z2682,Z3823⟩,⟨(R u18 Z971 18),Z2028,Z2946,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4048 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z2061,Z2998⟩,⟨Z293,(R u18 Z1290 18),Z2240,Z3373⟩,⟨Z489,Z1617,(R (R Z2461 u16 16) u64 64),Z3682⟩,⟨Z704,Z1905,(R (R Z2752 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1072 u81 81),(R u34 Z2122 34),Z3071⟩,⟨Z333,Z1394,Z2267,Z3467⟩,⟨(R (R Z561 u79 79) u91 91),Z1752,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩,⟨Z817,(R u98 Z1948 98),Z2793,(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨Z187,Z4121,Z187,Z187⟩,Z1135,Z2170,Z3117⟩,⟨Z386,(R Z1442 u91 91),Z2329,Z3543⟩,⟨Z611,Z1799,(R (R Z2642 u119 119) u123 123),Z3789⟩,⟨Z917,(R Z2007 u119 119),(R (R Z2906 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1192,(R u111 Z2201 111),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨(R u1 Z421 1),Z1501,Z2374,Z3618⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1839 98),Z2692,Z3829⟩,⟨(R u18 Z981 18),Z2040,(R (R Z2959 u123 123) u125 125),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1048 u17 17),(R u45 Z2070 45),Z3007⟩,⟨(R u15 Z308 15),(R u18 Z1299 18),Z2252,Z3399⟩,⟨(R Z509 u66 66),(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),(R u111 Z2466 111),Z3690⟩,⟨(R Z720 u94 94),(R u34 Z1917 34),Z2761,Z3878⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,(R u18 Z1081 18),(R u34 Z2132 34),Z3081⟩,⟨(R Z348 u79 79),Z1412,Z2271,Z3493⟩,⟨Z575,Z1766,Z2598,Z3759⟩,⟨Z821,Z1958,(R Z2800 u114 114),Z3907⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,(R (R Z1155 u31 31) u55 55),Z2180,(R (R Z3122 u123 123) u128 128)⟩,⟨Z397,Z1447,(R u45 Z2333 45),Z3582⟩,⟨Z615,(R u34 Z1810 34),Z2652,Z3799⟩,⟨Z949,Z2016,(R (R Z2911 u88 88) u128 128),Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,(R u111 Z2214 111),Z3321⟩,⟨(R u65 Z437 65),Z1507,(R Z2378 u109 109),Z3633⟩,⟨Z652,Z1852,(R Z2697 u114 114),Z3835⟩,⟨(R u82 Z998 82),Z2045,Z2965,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4061,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,(R Z2088 u33 33),(R Z3017 u114 114)⟩,⟨(R u15 Z315 15),(R u18 Z1308 18),Z2256,Z3451⟩,⟨(R u15 Z517 15),(R u34 Z1719 34),(R Z2487 u128 128),Z3719⟩,⟨(R u15 Z735 15),Z1929,(R Z2776 u50 50),Z3882⟩⟩,⟨⟨⟨Z173,Z4109,Z173,Z173⟩,(R u18 Z1094 18),(R u98 Z2148 98),Z3091⟩,⟨Z353,Z1432,(R u45 Z2283 45),Z3500⟩,⟨Z593,Z1780,(R Z2615 u55 55),Z3763⟩,⟨(R Z826 u79 79),(R (R Z1982 u47 47) u55 55),(R Z2805 u114 114),Z3914⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4153,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2190,(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z403 u88 88),(R (R Z1471 u31 31) u61 61),Z2341,Z3591⟩,⟨(R u15 Z620 15),(R u34 Z1815 34),Z2678,Z3806⟩,⟨(R (R Z964 u81 81) u91 91),Z2020,Z2928,Z3949⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1256 u17 17) u27 27),Z2226,Z3327⟩,⟨(R u65 Z446 65),Z1513,(R u127 (R u111 Z2425 111) 127),Z3641⟩,⟨(R (R Z670 u79 79) u109 109),(R u45 Z1867 45),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u82 Z1011 82),Z2053,Z2971,(R (R Z4035 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4045 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,Z2058,Z2994⟩,⟨Z287,(R (R Z1282 u81 81) u91 91),Z2233,Z3341⟩,⟨(R Z483 u2 2),Z1520,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3670⟩,⟨Z698,Z1894,(R (R Z2747 u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4068,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,(R (R Z2116 u97 97) u109 109),(R u63 Z3030 63)⟩,⟨Z329,(R u82 Z1329 82),Z2262,Z3463⟩,⟨Z542,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨Z814,(R u98 Z1942 98),Z2787,Z3895⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,(R (R Z1126 u88 88) u94 94),(R u98 Z2161 98),Z3111⟩,⟨Z381,Z1439,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3538⟩,⟨Z607,(R Z1795 u97 97),Z2630,Z3774⟩,⟨(R u82 Z907 82),(R u111 Z1993 111),(R (R Z2883 u55 55) u64 64),Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4158,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1189,(R Z2196 u47 47),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z411 1),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2369,Z3614⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1836 98),Z2683,Z3826⟩,⟨(R u18 Z972 18),Z2029,Z2947,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4049 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z2062,Z3001⟩,⟨(R Z296 u66 66),(R u18 Z1293 18),Z2241,Z3375⟩,⟨Z497,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u111 Z2462 111),Z3684⟩,⟨Z715,(R u34 Z1906 34),Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1074 u81 81),(R u34 Z2125 34),Z3073⟩,⟨Z336,Z1406,Z2268,Z3488⟩,⟨(R (R Z563 u79 79) u91 91),Z1754,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3741⟩,⟨Z818,(R u98 Z1949 98),Z2794,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4122,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2173,(R (R Z3118 u123 123) u128 128)⟩,⟨Z388,(R Z1443 u91 91),(R u45 Z2330 45),Z3553⟩,⟨Z612,(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3793⟩,⟨Z924,Z2011,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1196,(R u111 Z2203 111),Z3317⟩,⟨(R u1 Z423 1),Z1502,Z2375,Z3619⟩,⟨(R u45 Z637 45),(R u98 Z1840 98),Z2693,Z3830⟩,⟨(R u18 Z982 18),Z2041,(R (R Z2960 u123 123) u125 125),(R (R Z4017 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1051,(R u45 Z2076 45),Z3010⟩,⟨(R u15 Z309 15),(R u18 Z1303 18),Z2253,Z3415⟩,⟨(R Z510 u66 66),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u111 Z2468 111),Z3697⟩,⟨(R Z721 u94 94),(R u34 Z1918 34),Z2762,Z3879⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,(R u18 Z1083 18),(R u34 Z2134 34),Z3085⟩,⟨(R Z350 u79 79),Z1413,Z2272,Z3495⟩,⟨(R Z588 u16 16),(R Z1769 u33 33),Z2602,Z3760⟩,⟨Z822,Z1962,(R Z2801 u114 114),Z3909⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4137,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1167,Z2184,Z3177⟩,⟨(R Z400 u88 88),Z1455,(R u45 Z2335 45),Z3585⟩,⟨Z616,(R u34 Z1811 34),Z2665,Z3800⟩,⟨Z950,Z2017,Z2912,(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1202,(R Z2220 u123 123),Z3323⟩,⟨(R u65 Z440 65),Z1509,(R Z2379 u109 109),Z3635⟩,⟨(R (R Z666 u79 79) u109 109),(R u45 Z1854 45),(R Z2699 u114 114),Z3837⟩,⟨(R u82 Z999 82),Z2047,Z2966,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1058,Z2093,(R u63 Z3019 63)⟩,⟨(R u15 Z317 15),(R u82 Z1316 82),Z2257,Z3452⟩,⟨(R u15 Z519 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2488,Z3722⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1932 98),(R Z2778 u50 50),Z3883⟩⟩,⟨⟨⟨Z174,Z4110,Z174,Z174⟩,(R u18 Z1095 18),(R u98 Z2151 98),(R Z3092 u64 64)⟩,⟨Z356,Z1433,(R u45 Z2285 45),Z3521⟩,⟨Z597,Z1781,(R Z2616 u55 55),Z3764⟩,⟨(R Z827 u79 79),(R (R Z1983 u47 47) u55 55),Z2859,Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2191 u47 47),(R (R Z3200 u61 61) u64 64)⟩,⟨(R Z404 u88 88),(R (R Z1473 u31 31) u61 61),Z2343,Z3595⟩,⟨(R u15 Z621 15),(R u98 Z1826 98),Z2679,Z3808⟩,⟨(R (R Z965 u81 81) u91 91),Z2021,(R Z2933 u61 61),Z3950⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1259 u17 17) u27 27),Z2228,Z3328⟩,⟨(R u65 Z447 65),Z1514,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3642⟩,⟨Z671,(R u45 Z1872 45),(R (R Z2724 u55 55) u61 61),Z3856⟩,⟨(R u82 Z1012 82),Z2054,Z2978,(R (R Z4038 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4046 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1037,Z2059,Z2995⟩,⟨Z288,(R (R Z1285 u81 81) u91 91),Z2235,Z3353⟩,⟨Z486,Z1525,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3677⟩,⟨Z701,(R (R Z1900 u97 97) u109 109),(R (R Z2748 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,Z2117,(R u63 Z3035 63)⟩,⟨Z330,(R u82 Z1334 82),Z2265,Z3464⟩,⟨Z547,Z1746,Z2525,Z3737⟩,⟨Z815,(R u98 Z1943 98),Z2788,Z3896⟩⟩,⟨⟨⟨Z185,Z4119,Z185,Z185⟩,Z1129,(R u98 Z2163 98),Z3112⟩,⟨Z383,Z1440,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3540⟩,⟨Z608,(R Z1796 u97 97),Z2636,Z3784⟩,⟨(R u82 Z910 82),(R u111 Z1999 111),(R (R Z2884 u55 55) u64 64),Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4159,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1190,(R u111 Z2197 111),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R (R Z1498 u94 94) u125 125),Z2370,Z3615⟩,⟨(R u15 Z632 15),(R u98 Z1837 98),Z2690,Z3827⟩,⟨(R u18 Z973 18),Z2031,Z2948,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4050,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1044 u17 17),Z2064,Z3003⟩,⟨(R Z298 u66 66),(R u18 Z1296 18),Z2242,Z3385⟩,⟨Z498,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u111 Z2463 111),Z3686⟩,⟨(R Z718 u94 94),(R u34 Z1910 34),Z2755,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u34 Z2128 34),Z3074⟩,⟨Z342,Z1407,Z2269,Z3489⟩,⟨(R (R Z564 u79 79) u91 91),Z1763,Z2594,Z3756⟩,⟨Z819,(R u98 Z1950 98),Z2795,Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4123,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2174,(R (R Z3119 u123 123) u128 128)⟩,⟨Z392,(R Z1444 u91 91),(R u45 Z2331 45),Z3559⟩,⟨Z613,(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3794⟩,⟨Z936,Z2013,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1197,(R u111 Z2207 111),Z3318⟩,⟨(R u1 Z426 1),Z1503,(R Z2376 u109 109),Z3620⟩,⟨(R u45 Z638 45),(R u98 Z1841 98),(R Z2694 u114 114),Z3831⟩,⟨(R u18 Z983 18),Z2043,(R (R Z2961 u123 123) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4059,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1052,(R u45 Z2077 45),(R Z3015 u114 114)⟩,⟨Z310,(R u18 Z1305 18),Z2254,Z3424⟩,⟨Z512,(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),(R u111 Z2470 111),Z3703⟩,⟨(R Z722 u94 94),(R u34 Z1922 34),Z2767,Z3880⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4105,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1087 18),(R u34 Z2137 34),Z3086⟩,⟨(R Z351 u79 79),(R Z1415 u27 27),Z2274,Z3496⟩,⟨(R Z590 u16 16),(R Z1770 u33 33),Z2603,Z3761⟩,⟨Z823,Z1971,(R Z2802 u114 114),Z3912⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4139,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2185,Z3195⟩,⟨Z401,(R (R Z1469 u31 31) u61 61),(R u45 Z2337 45),Z3586⟩,⟨Z617,(R u34 Z1813 34),(R Z2670 u50 50),Z3801⟩,⟨Z953,Z2018,Z2915,Z3945⟩⟩,⟨⟨Z244,Z1235,Z2223,Z3324⟩,⟨(R u65 Z441 65),Z1510,(R u127 (R u111 Z2414 111) 127),Z3637⟩,⟨(R (R Z667 u79 79) u109 109),(R u45 Z1860 45),Z2700,Z3848⟩,⟨(R u82 Z1000 82),Z2051,Z2968,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1059,Z2100,(R u63 Z3023 63)⟩,⟨(R u15 Z318 15),(R u82 Z1322 82),Z2258,Z3456⟩,⟨(R u15 Z525 15),(R u98 Z1735 98),Z2499,Z3726⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1936 98),Z2781,Z3884⟩⟩,⟨⟨⟨Z175,Z4111,Z175,Z175⟩,(R u82 Z1108 82),(R u98 Z2154 98),(R Z3093 u64 64)⟩,⟨Z363,Z1436,(R u45 Z2294 45),Z3524⟩,⟨Z603,Z1791,(R Z2619 u55 55),Z3765⟩,⟨(R Z828 u79 79),(R (R Z1984 u47 47) u55 55),Z2872,Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,(R Z2192 u47 47),(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z405 u88 88),Z1490,Z2345,Z3596⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1827 98),Z2680,Z3809⟩,⟨(R (R Z967 u81 81) u91 91),Z2025,(R Z2935 u61 61),Z3952⟩⟩,⟨⟨Z275,Z1268,Z2229,Z3335⟩,⟨(R u65 Z449 65),Z1515,Z2435,Z3644⟩,⟨(R Z694 u16 16),(R Z1875 u33 33),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨(R Z1021 u88 88),Z2055,(R Z2989 u50 50),(R (R Z4039 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4047 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,Z2060,Z2997⟩,⟨Z289,Z1288,Z2236,Z3355⟩,⟨Z488,Z1606,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3680⟩,⟨Z702,(R (R Z1904 u97 97) u109 109),(R (R Z2750 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1070 u81 81),(R u34 Z2119 34),(R Z3042 u27 27)⟩,⟨Z332,(R Z1337 u94 94),Z2266,Z3465⟩,⟨(R (R Z559 u79 79) u91 91),Z1751,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩,⟨Z816,(R u98 Z1944 98),Z2789,Z3900⟩⟩,⟨⟨⟨Z186,Z4120,Z186,Z186⟩,Z1132,Z2166,Z3113⟩,⟨Z384,(R Z1441 u91 91),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3542⟩,⟨Z610,(R Z1798 u97 97),(R (R Z2641 u119 119) u123 123),Z3787⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u111 Z2002 111),Z2897,Z3928⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1191,Z2198,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),Z2371,Z3617⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1838 98),Z2691,Z3828⟩,⟨(R u18 Z974 18),Z2034,Z2958,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4053,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1046 u17 17),(R u45 Z2065 45),Z3004⟩,⟨Z300,(R u18 Z1297 18),Z2247,Z3395⟩,⟨(R Z507 u66 66),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u111 Z2465 111),Z3688⟩,⟨Z719,(R u34 Z1912 34),Z2756,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R u34 Z2131 34),Z3075⟩,⟨Z345,Z1411,Z2270,Z3491⟩,⟨Z565,Z1764,Z2597,Z3758⟩,⟨Z820,Z1955,Z2799,Z3906⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4135,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2179,(R (R Z3120 u123 123) u128 128)⟩,⟨Z394,(R Z1445 u91 91),(R u45 Z2332 45),Z3561⟩,⟨Z614,(R u34 Z1802 34),Z2647,Z3797⟩,⟨(R (R Z941 u17 17) u27 27),Z2015,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1199,(R u111 Z2209 111),Z3319⟩,⟨(R u65 Z434 65),Z1504,(R Z2377 u109 109),Z3632⟩,⟨Z650,Z1850,(R Z2696 u114 114),Z3832⟩,⟨(R u18 Z985 18),Z2044,(R (R Z2964 u123 123) u125 125),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4060,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,(R u45 Z2083 45),(R Z3016 u114 114)⟩,⟨(R u15 Z314 15),(R u18 Z1306 18),Z2255,Z3432⟩,⟨(R u15 Z513 15),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2474,Z3716⟩,⟨(R Z723 u94 94),(R u34 Z1923 34),Z2768,Z3881⟩⟩,⟨⟨⟨Z172,Z4108,Z172,Z172⟩,(R u18 Z1089 18),(R u98 Z2145 98),Z3087⟩,⟨(R Z352 u79 79),(R Z1418 u27 27),Z2275,Z3498⟩,⟨Z592,Z1778,Z2614,Z3762⟩,⟨(R Z825 u79 79),(R (R Z1979 u47 47) u55 55),(R Z2804 u114 114),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2186,(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z402 u88 88),(R (R Z1470 u31 31) u61 61),(R u45 Z2339 45),Z3589⟩,⟨Z618,(R u34 Z1814 34),(R Z2671 u50 50),Z3803⟩,⟨Z962,Z2019,Z2922,Z3946⟩⟩,⟨⟨(R Z268 u2 2),Z1242,Z2224,Z3325⟩,⟨(R u65 Z443 65),Z1512,(R u127 (R u111 Z2416 111) 127),Z3639⟩,⟨(R (R Z668 u79 79) u109 109),(R u45 Z1866 45),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R u82 Z1010 82),Z2052,Z2969,(R (R Z4034 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,Z2106,(R u63 Z3024 63)⟩,⟨(R u15 Z320 15),(R u82 Z1323 82),Z2259,Z3460⟩,⟨(R u15 Z530 15),(R u98 Z1736 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3729⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1937 98),Z2782,Z3885⟩⟩,⟨⟨⟨Z176,Z4112,Z176,Z176⟩,(R u82 Z1109 82),(R u98 Z2157 98),(R Z3094 u64 64)⟩,⟨(R Z377 u16 16),Z1437,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3525⟩,⟨Z604,Z1792,Z2623,Z3771⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u111 Z1986 111),(R (R Z2880 u55 55) u64 64),Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,(R Z2193 u47 47),Z3220⟩,⟨Z406,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2367,Z3602⟩,⟨(R u45 Z628 45),(R u98 Z1828 98),Z2681,Z3813⟩,⟨Z970,Z2026,(R Z2938 u61 61),Z3955⟩⟩,⟨⟨Z276,Z1271,Z2230,Z3337⟩,⟨(R u65 Z450 65),Z1516,Z2446,Z3651⟩,⟨(R Z695 u16 16),Z1881,Z2733,Z3860⟩,⟨Z1023,Z2056,(R Z2990 u50 50),(R (R Z4041 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
