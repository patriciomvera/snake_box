import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2561499 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133050571571216) (lf 141838208024582) (lf 141838208024582)) (lf 58827026554891) (lf 1053955576194228362) (lf 132507057873069)) (node (node (lf 3154239495) (lf 128657893703776) (lf 3154239495) (lf 3154239495)) (lf 3288670225) (lf 132505178546321) (lf 2039929)) (node (lf 119309428072601) (lf 101717107957927) (lf 136903762026649) (lf 3178789)) (node (lf 53328528777241) (lf 103915929829532) (lf 63229100089443) (lf 3490139))) (node (node (node (lf 13355835527) (lf 102265050841116) (lf 13355835527) (lf 13355835527)) (lf 1053937981860438154) (lf 14027432077) (lf 1974385)) (node (node (lf 44533509398543) (lf 1982578) (lf 44533509398543) (lf 44533509398543)) (lf 63225610018867) (lf 133605361361107) (lf 16846315755)) (node (lf 6107127819) (lf 8120639529) (lf 121510733373595) (lf 3522863)) (node (lf 1482921) (lf 13893181639) (lf 127008828350631) (lf 3342697))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 113813078204559) (lf 1085498367919390896)) (node (lf 5570256915) (lf 133603213631667) (lf 14564368595) (lf 1056865)) (node (lf 121506840682651) (lf 33539064487963) (lf 123709890977949) (lf 3350935)) (node (lf 100616656707719) (lf 7047159881) (lf 132506789404873) (lf 3424627))) (node (node (node (lf 112710479093899) (lf 136351925076026) (lf 112710479093899) (lf 112710479093899)) (lf 131403384971431) (lf 62128917192721) (lf 1126034063570518226)) (node (lf 117108525703317) (lf 16443154611) (lf 53332287332377) (lf 3162383)) (node (lf 1288081172622163990) (lf 846779546229620890) (lf 1843297) (lf 3162443)) (node (lf 11879653543) (lf 58829174300683) (lf 1630361895557480490) (lf 3408255)))) (node (node (node (node (lf 9799024774) (lf 100065759117336) (lf 9799024774) (lf 9799024774)) (lf 10994736881380184383498) (lf 5436448843) (lf 130307833036972)) (node (node (lf 96216999387275) (lf 1835104) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 8855378520966094717072) (lf 13872528070710125199448)) (node (lf 972878684850651272) (lf 101167352135846) (lf 136903761928345) (lf 3309861)) (node (lf 6509830161) (lf 1441222253529661472) (lf 15705358563) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 3288703019) (lf 8707854109071898132620) (lf 13577380161132188991568)) (node (lf 7674566190327676371080) (lf 63225878470707) (lf 16309182611) (lf 16846250171)) (node (lf 120407060603027) (lf 101717107875993) (lf 1126020867820241050) (lf 3309875)) (node (lf 30239724216359) (lf 15503843527) (lf 1071984270166769830) (lf 3178861))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 26941189349391) (lf 1071971074416656526) (lf 64329148424243)) (node (lf 14161191059) (lf 1089971177462849682) (lf 14832836821) (lf 3219847)) (node (lf 121508719730837) (lf 1414163272303001642) (lf 123709890863261) (lf 3506497)) (node (lf 127005338427527) (lf 15638012103) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 112711552868493) (lf 126457662455886) (lf 112711552868493) (lf 112711552868493)) (lf 1071953480082833550) (lf 114912858316945) (lf 1126033512673722546)) (node (lf 1677910035) (lf 16443220149) (lf 12691900403601361141784) (lf 3277077)) (node (lf 1318945) (lf 1126002723126591642) (lf 106390194929471084095537184) (lf 3408207)) (node (lf 12416589993) (lf 120410416455883) (lf 9224444023324234498250) (lf 3539327)))) (node (node (node (node (lf 1543626759) (lf 123155503644696) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 7315529805) (lf 16175194319)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 63228026200147) (lf 136905641238745)) (node (lf 1946378259) (lf 3825655861) (lf 12765570287955625001034) (lf 3309863)) (node (lf 123705863905425) (lf 1745097) (lf 1612345848116297798) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 43435743043599) (lf 132507192074449)) (node (lf 7674638256168252833928) (lf 11289920813158069854226) (lf 5973385299) (lf 25636634718)) (node (lf 120409073868947) (lf 136901614182553) (lf 53332555817045) (lf 3506487)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 53331750412365) (lf 1666395090623021106)) (node (lf 945853788618653843) (lf 4094074931) (lf 14564352199) (lf 3293443)) (node (lf 8117414157133615939732) (lf 103916399648939) (lf 995415378645057692) (lf 3195205)) (node (lf 1035923583082487942) (lf 15638143177) (lf 1080992019110232232) (lf 3449251))) (node (node (node (lf 1171471) (lf 1687630) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 132506252353743) (lf 1675403390463148084)) (node (lf 3691175943) (lf 31339772796967) (lf 15101272265) (lf 3522841)) (node (lf 6509830173) (lf 4094124061) (lf 123709890961569) (lf 3539279)) (node (lf 15637881001) (lf 120410282221707) (lf 9224435015574619766954) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 133051108442136) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 15906480331) (lf 16040943791)) (node (node (lf 927820697673220230) (lf 136355146301546) (lf 927820697673220230) (lf 927820697673220230)) (lf 1080961229026328744) (lf 1522279351851835410) (lf 136905574121656)) (node (lf 50031738724379) (lf 66524279136281) (lf 121510733439179) (lf 3359023)) (node (lf 123156108083344) (lf 56630151028807) (lf 128108608643239) (lf 3424615))) (node (node (node (lf 1138699) (lf 126455514972206) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 12322848423038629232654) (lf 132506789224625)) (node (lf 1812127763) (lf 133602945179827) (lf 7852466261) (lf 8658034785)) (node (lf 981886983818403986) (lf 1116994424628641944) (lf 53332555702301) (lf 3506491)) (node (lf 10847144912192706764806) (lf 7047028807) (lf 13282160193960348811304) (lf 3506545))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 62127843434513) (lf 134706483585203)) (node (lf 99516071190675) (lf 7852236853) (lf 1769670) (lf 3482023)) (node (lf 2214813719) (lf 102816351084699) (lf 794719) (lf 3342661)) (node (lf 3825541159) (lf 50033081294923) (lf 59930565173291) (lf 3219847))) (node (node (node (lf 5301739535) (lf 131956025983066) (lf 5301739535) (lf 5301739535)) (lf 7583703087) (lf 123709085556881) (lf 136905641074869)) (node (lf 84628054252200188107210760) (lf 1396146674501828646) (lf 14564270233) (lf 3440927)) (node (lf 270353) (lf 11658617006051033448476) (lf 123709823844512) (lf 3211609)) (node (lf 32438747504683) (lf 129206509461643) (lf 62129722712109) (lf 123154966773776))))) (node (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 1053962173263995018) (lf 130307900154029)) (node (node (lf 5301723143) (lf 131956428636256) (lf 5301723143) (lf 5301723143)) (lf 7583703081) (lf 132506252353681) (lf 66528306077785)) (node (lf 828750302635262088) (lf 101167352135846) (lf 136904298930377) (lf 3195173)) (node (lf 2214830097) (lf 4094107697) (lf 194620672491619) (lf 3539291))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (lf 1053944578930204810) (lf 15906611405) (lf 62129722695761)) (node (node (lf 88520417992841) (lf 2031736) (lf 88520417992841) (lf 88520417992841)) (lf 63225878454323) (lf 133604958691475) (lf 16846315739)) (node (lf 6107389979) (lf 8120639513) (lf 138003407855819) (lf 3211569)) (node (lf 1482925) (lf 127007486189767) (lf 1071984270166999238) (lf 3359083))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 131405532684431) (lf 1085498367650955440)) (node (lf 82814444134824463330082835) (lf 133602945163411) (lf 14832804051) (lf 3162371)) (node (lf 121508719730843) (lf 33539064422427) (lf 121510733455517) (lf 3375425)) (node (lf 127005875314855) (lf 7047028745) (lf 132506789404841) (lf 3178869))) (node (node (node (lf 112711552835723) (lf 1523770) (lf 112711552835723) (lf 112711552835723)) (lf 792729753094504590) (lf 101553310987325458780586000) (lf 1126034063570518194)) (node (lf 954848893111279762) (lf 12685090997) (lf 66526963769417) (lf 3244303)) (node (lf 1288081172622163982) (lf 1126003273486450858) (lf 53332555800657) (lf 3293515)) (node (lf 12416524455) (lf 58829979607051) (lf 138004616011947) (lf 3441023)))) (node (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 6241755211) (lf 131957301805228)) (node (node (lf 113809185431691) (lf 128658296356966) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849709) (lf 8855446076609906933904) (lf 13872528070710125199416)) (node (lf 972878685320454280) (lf 12349530278) (lf 9150593986187708924056) (lf 3326245)) (node (lf 88521223381137) (lf 1441222253261226016) (lf 16242229475) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 128653330300956) (lf 110510650499207) (lf 110510650499207)) (lf 4094009387) (lf 1695823) (lf 13577380161132188991536)) (node (lf 7674638247921714299016) (lf 63225610002451) (lf 133605361344659) (lf 16846119099)) (node (lf 102814874558603) (lf 136901614297257) (lf 1126020867820175514) (lf 3359031)) (node (lf 56628003282983) (lf 13893165191) (lf 1071983720075411622) (lf 3244397))) (node (node (node (lf 11476770955) (lf 128655075131446) (lf 11476770955) (lf 11476770955)) (lf 26941189316623) (lf 1071971074416623758) (lf 1666395641519816786)) (node (lf 12013756563) (lf 1089973376486105234) (lf 16443449557) (lf 3227907)) (node (lf 121508719730829) (lf 1414163272303001626) (lf 1008927827197329612) (lf 3522881)) (node (lf 127005875298439) (lf 13490512009) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 128656685744206) (lf 112711552966797) (lf 112711552966797)) (lf 1071952929991475342) (lf 123709085573321) (lf 2007157)) (node (lf 1677910023) (lf 16443154581) (lf 15101272277) (lf 3211543)) (node (lf 2214830105) (lf 1548349) (lf 106390194929471084095471648) (lf 3440975)) (node (lf 11879653513) (lf 129206509478091) (lf 9224444023324234498218) (lf 83572547584016)))) (node (node (node (node (lf 2617368583) (lf 126454038577176) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 7315628109) (lf 16175194287)) (node (node (lf 113811198697611) (lf 1884262) (lf 113811198697611) (lf 113811198697611)) (lf 132503030833297) (lf 63227623530515) (lf 136905641107641)) (node (lf 1946378251) (lf 3825655849) (lf 12765570287955625000986) (lf 3162411)) (node (lf 88521156264080) (lf 1745101) (lf 1612345848116297766) (lf 3162467))) (node (node (node (lf 756688309946753158) (lf 1277980) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315365933) (lf 12322848423588720623686) (lf 132507057856721)) (node (lf 1204243) (lf 11289920815357093109778) (lf 6241820755) (lf 2056431)) (node (lf 120409073868939) (lf 833265998702641304) (lf 53332555817037) (lf 3522871)) (node (lf 56628540137479) (lf 1646665) (lf 62129454243881) (lf 3441009))) (node (node (node (lf 13624270987) (lf 1490998) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 53331750412361) (lf 138005152948451)) (node (lf 29138736029715) (lf 7852171315) (lf 14497235142) (lf 3326211)) (node (lf 8117414157133615939724) (lf 103916399648923) (lf 1008927826794610844) (lf 3227973)) (node (lf 1035927981128999046) (lf 14564270217) (lf 1117020816129196200) (lf 3506553))) (node (node (node (lf 1140973579) (lf 123159932829786) (lf 1140973579) (lf 1140973579)) (lf 3288719401) (lf 123709085573265) (lf 1675405039931916340)) (node (lf 10256632912558071889926) (lf 31339772796951) (lf 16711950553) (lf 3244315)) (node (lf 2214797329) (lf 33539064504349) (lf 123709890896033) (lf 3342673)) (node (lf 15637749897) (lf 129206375243915) (lf 9224444022773874507946) (lf 102264245534736)))) (node (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 13758980237) (lf 16040911055)) (node (node (lf 927837190414786698) (lf 1917034) (lf 927837190414786698) (lf 927837190414786698)) (lf 1080961228892078224) (lf 14698586323) (lf 136905573990584)) (node (lf 3959644179) (lf 3825639449) (lf 138003542139091) (lf 3440943)) (node (lf 368681) (lf 56630151012359) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 114912858300615) (lf 1085498367919587536)) (node (lf 3422740499) (lf 102816485367955) (lf 7852499029) (lf 1056889)) (node (lf 981886983818403978) (lf 1116994424494424216) (lf 12839352759550854397980) (lf 3522875)) (node (lf 100617059377319) (lf 5973352521) (lf 13282196222757367775272) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 126456320278586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131403519221931) (lf 62128917192781) (lf 138005018599635)) (node (lf 117108257235091) (lf 12416622771) (lf 1720518) (lf 3514795)) (node (lf 2214780943) (lf 138001260109995) (lf 6376087631) (lf 3162439)) (node (lf 3825606697) (lf 58829979623499) (lf 1630362445917470794) (lf 3416479))) (node (node (node (lf 43433863553039) (lf 136354072559706) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688721) (lf 132505178579089) (lf 136355885498580)) (node (lf 119307817394325) (lf 1396146674501828630) (lf 16711884953) (lf 3473695)) (node (lf 6509830161) (lf 103916399665309) (lf 123709823778976) (lf 3359067)) (node (lf 58827026571307) (lf 129207314768011) (lf 1639370194860736556) (lf 126453501706256))))) (node (node (node (node (node (lf 1204359) (lf 1179664) (lf 1204359) (lf 1204359)) (lf 10994520702001000833034) (lf 1053962173398212746) (lf 132507057627309)) (node (node (lf 5301985295) (lf 133055940280416) (lf 5301985295) (lf 5301985295)) (lf 7583703057) (lf 8855446076609906966728) (lf 66528306077753)) (node (lf 972865490711117960) (lf 101167352135846) (lf 123709622395033) (lf 3227941)) (node (lf 6509830173) (lf 4094042145) (lf 194621209362531) (lf 3244381))) (node (node (node (lf 891803995215036551) (lf 119857237147676) (lf 891803995215036551) (lf 891803995215036551)) (lf 1053944579064422538) (lf 14832738445) (lf 62129722695729)) (node (lf 97317584773263) (lf 63225475784723) (lf 16309248211) (lf 16846315707)) (node (lf 85232590957988797898440714) (lf 101717107974297) (lf 1126020867820241098) (lf 3162419)) (node (lf 12081004712) (lf 15503794375) (lf 1071984270166999206) (lf 3391851))) (node (node (node (lf 5033517067) (lf 119858981978166) (lf 5033517067) (lf 5033517067)) (lf 1433647) (lf 1071971074416656582) (lf 1085497268139327664)) (node (lf 10403094675) (lf 133603213598867) (lf 16443416787) (lf 3187075)) (node (lf 121506840682645) (lf 32439015923739) (lf 121510733389981) (lf 3440961)) (node (lf 100617059360903) (lf 14027399367) (lf 136904835915977) (lf 3277173))) (node (node (node (lf 95118293082253) (lf 119860592590926) (lf 95118293082253) (lf 95118293082253)) (lf 1071953480082866342) (lf 123709085573325) (lf 1126034063570387122)) (node (lf 954862087250813074) (lf 12416622741) (lf 53332287234073) (lf 3424531)) (node (lf 1288081172622131214) (lf 1126003273486450842) (lf 53332287299617) (lf 3342667)) (node (lf 11342766217) (lf 12175256455500821782538) (lf 131407411962027) (lf 3473791)))) (node (node (node (node (lf 1006706695) (lf 113259898847256) (lf 1006706695) (lf 1006706695)) (lf 96218878664843) (lf 7315497035) (lf 16175194347)) (node (node (lf 96216999387271) (lf 131956831289446) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 8855446076609772716176) (lf 13872528070710125068344)) (node (lf 7969822190145161560200) (lf 12282380454) (lf 1794139) (lf 3162407)) (node (lf 123705863938201) (lf 178126521466952) (lf 16242262243) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 44535523139599) (lf 13577380161132188794928)) (node (lf 7674638256168252850316) (lf 63225878437907) (lf 1089990970819895442) (lf 1130536563082215610)) (node (lf 120407060603019) (lf 136901614297241) (lf 1126020317460381850) (lf 3424567)) (node (lf 56628540153895) (lf 127007486173319) (lf 1908841) (lf 3342701))) (node (node (node (lf 13624254603) (lf 131953610063926) (lf 13624254603) (lf 13624254603)) (lf 25841409253391) (lf 1071970524325265550) (lf 1666395641519816754)) (node (lf 14161240211) (lf 1482805) (lf 16443482325) (lf 3260675)) (node (lf 6936696433977169445004) (lf 1414163272302936090) (lf 1008927827197329564) (lf 3547567)) (node (lf 819750800968704134) (lf 14564335817) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 918828891648401546) (lf 131955220676686) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 132505178595529) (lf 66528306159701)) (node (lf 3691192343) (lf 9002857885867424759956) (lf 16711885013) (lf 3375385)) (node (lf 2214830097) (lf 4094124085) (lf 106390194929471083827036192) (lf 3457359)) (node (lf 15637815465) (lf 113813212455051) (lf 8781713157805590528170) (lf 85771570872336)))) (node (node (node (node (lf 4764852231) (lf 128653061865496) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 14027432139) (lf 16040943847)) (node (node (lf 113811198697607) (lf 131957099724906) (lf 113811198697607) (lf 113811198697607)) (lf 132503030800529) (lf 63228026183699) (lf 136904835801273)) (node (lf 3959660571) (lf 3825655833) (lf 12765570287955624935450) (lf 3244331)) (node (lf 123156108116120) (lf 14228750536) (lf 1612345848116068390) (lf 3309923))) (node (node (node (lf 900812294115631238) (lf 100067235512366) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 12322848423588720623630) (lf 132507057856689)) (node (lf 1812111379) (lf 102816619602099) (lf 7852433491) (lf 2048238)) (node (lf 837755303000948874) (lf 1116994424628740264) (lf 53332555816989) (lf 3359035)) (node (lf 10846928735012546469894) (lf 5436416071) (lf 66527500755017) (lf 3457393))) (node (node (node (lf 11476885643) (lf 113262180548666) (lf 11476885643) (lf 11476885643)) (lf 1360112928808026126) (lf 62128917192783) (lf 138005152948435)) (node (lf 10182981059645553156114) (lf 4094107701) (lf 1769682) (lf 3350935)) (node (lf 8117414155484147122316) (lf 138001394393267) (lf 6510338139) (lf 3260741)) (node (lf 1384489) (lf 8560262142083443769480) (lf 1117024664621220008) (lf 3539321))) (node (node (node (lf 1140973575) (lf 126458467762266) (lf 1140973575) (lf 1140973575)) (lf 62125695688745) (lf 132505178595473) (lf 136905641320661)) (node (lf 48932092846103) (lf 31339772698647) (lf 15101272217) (lf 3359007)) (node (lf 270361) (lf 4094074909) (lf 123709622460577) (lf 3277139)) (node (lf 8560118009301034123400) (lf 129207314800843) (lf 1941613) (lf 113259361976336)))) (node (node (node (node (lf 13355786375) (lf 1245208) (lf 13355786375) (lf 13355786375)) (lf 837765199746654346) (lf 14832771277) (lf 16040911023)) (node (node (lf 927837190414786694) (lf 136355548954736) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 16309199059) (lf 1121530463204868280)) (node (lf 6107127827) (lf 8120639541) (lf 121510733439131) (lf 3457327)) (node (lf 160532187676712) (lf 1468216364308684806) (lf 131407143526599) (lf 3178857))) (node (node (node (lf 2885804043) (lf 136351119769646) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 131405666967755) (lf 1085498367919587504)) (node (lf 5570224147) (lf 133603213615283) (lf 6241820693) (lf 8657969249)) (node (lf 981886983751221386) (lf 1531963) (lf 123709890978005) (lf 3277117)) (node (lf 96218610196615) (lf 7047094345) (lf 13282196226605859799080) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 97318524477583) (lf 62128917192777) (lf 138005018468531)) (node (lf 99516339626131) (lf 12685058227) (lf 1777753) (lf 3547567)) (node (lf 1812127759) (lf 138001260109979) (lf 778331) (lf 3211591)) (node (lf 7046832169) (lf 58829979639883) (lf 1630362445917470762) (lf 3359103))) (node (node (node (lf 3154239499) (lf 1785946) (lf 3154239499) (lf 3154239499)) (lf 3288702993) (lf 132506252353737) (lf 134706416484532)) (node (lf 101715094446217) (lf 1396146674501730326) (lf 136904298930389) (lf 3490079)) (node (lf 794657) (lf 103916399599773) (lf 123709555343520) (lf 3391835)) (node (lf 58827831877675) (lf 1053962173398221003) (lf 1639371844329504812) (lf 128652524994576))))) (node (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 10994736874783114616842) (lf 1679437) (lf 131957302050988)) (node (node (lf 81605370723237347941498886) (lf 136354475212896) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 66527500640313)) (node (lf 972878685320454292) (lf 12349530290) (lf 136904298930329) (lf 3260709)) (node (lf 6509830169) (lf 1441222253529727008) (lf 133606435250403) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 15906480269) (lf 62129454063665)) (node (lf 114910844559497) (lf 32439284424723) (lf 14698569875) (lf 16846250203)) (node (lf 102814874558611) (lf 136901614297269) (lf 990912328639266970) (lf 3277107)) (node (lf 1368103) (lf 13490512007) (lf 1044962122311188646) (lf 3457387))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 936862535504150670) (lf 1990771)) (node (lf 12013707411) (lf 837769598330101906) (lf 14295916693) (lf 3195139)) (node (lf 121508719763613) (lf 11584825526706189451290) (lf 123709890928797) (lf 3473729)) (node (lf 127005875364007) (lf 14564270279) (lf 136904835915945) (lf 3309941))) (node (node (node (lf 112710479126669) (lf 123159127523406) (lf 112710479126669) (lf 112710479126669)) (lf 1071953480082866318) (lf 132505178595533) (lf 1099011914909499570)) (node (lf 954862087519248530) (lf 16443187381) (lf 66526963769369) (lf 3178773)) (node (lf 1288081172219478030) (lf 1126003273486385306) (lf 106390194929471084095537232) (lf 3359055)) (node (lf 15637749927) (lf 12175328519691929477130) (lf 129207851638955) (lf 3506559)))) (node (node (node (node (lf 2617319431) (lf 119856968712216) (lf 2617319431) (lf 2617319431)) (lf 129204361732267) (lf 6241787981) (lf 16175194343)) (node (node (lf 113809185431687) (lf 133056342933606) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 1728595) (lf 13872528070709319761976)) (node (lf 1269787) (lf 1515577) (lf 51133398212635) (lf 3211559)) (node (lf 123705863938193) (lf 1679561) (lf 1892455) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 133051376877596) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 44535523106831) (lf 13577380161131920359472)) (node (lf 7674638256168252850312) (lf 11289668611578937106450) (lf 1744981) (lf 1056863)) (node (lf 120409073885339) (lf 136901614280857) (lf 1810525) (lf 3473719)) (node (lf 56628540203047) (lf 15503777927) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 10403045515) (lf 133053121708086) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417126) (lf 1712209) (lf 1666395641519685682)) (node (lf 14161436819) (lf 3825639475) (lf 14832803989) (lf 3285391)) (node (lf 8117288054694580748428) (lf 1414162721943142426) (lf 1008927827197264028) (lf 3178821)) (node (lf 1035927981531660455) (lf 15638077641) (lf 1117024664621465800) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 136353267253326) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719405) (lf 114912858284177) (lf 66528306159669)) (node (lf 3691175955) (lf 1499191) (lf 14564368537) (lf 3490073)) (node (lf 270365) (lf 4094124077) (lf 123709890961617) (lf 3490127)) (node (lf 12416524425) (lf 129207314784459) (lf 9224444023324234301610) (lf 95667175669776)))) (node (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 14832738507) (lf 16040943823)) (node (node (lf 783705509597364358) (lf 133056611369066) (lf 783705509597364358) (lf 783705509597364358)) (lf 797232803100295312) (lf 1522266157712302098) (lf 136905574121688)) (node (lf 6107144219) (lf 8120639543) (lf 12765570287405265141786) (lf 3309867)) (node (lf 123156108116112) (lf 1630279) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 900812294652502150) (lf 113261375242286) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 12322848423588720590862) (lf 132507057660081)) (node (lf 3422724115) (lf 100617462112403) (lf 6241853525) (lf 8658034801)) (node (lf 981870491076804746) (lf 1116994424628740248) (lf 53332555767837) (lf 3391803)) (node (lf 10847144907794660253702) (lf 5973286983) (lf 66527500754985) (lf 3482023))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 53331750412305) (lf 134706483716307)) (node (lf 86321931657363) (lf 7852204085) (lf 14497235142) (lf 3449251)) (node (lf 8117414157133615890572) (lf 138001394393259) (lf 6510338127) (lf 3293509)) (node (lf 3288670247) (lf 1663051) (lf 1925227) (lf 3187075))) (node (node (node (lf 3154255887) (lf 128657491050586) (lf 3154255887) (lf 3154255887)) (lf 3288719377) (lf 132506252353741) (lf 136905641320629)) (node (lf 84628054252200188107210772) (lf 30239992635415) (lf 16711885001) (lf 3408159)) (node (lf 6509830169) (lf 4094009373) (lf 123709823844560) (lf 3342675)) (node (lf 1400875) (lf 120410416439435) (lf 62129722712141) (lf 119856431841296)))) (node (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430763) (lf 15906513101) (lf 16040714415)) (node (node (lf 1187857) (lf 1966192) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 14295916691) (lf 136904768684216)) (node (lf 3959644171) (lf 3825541145) (lf 138003542139083) (lf 3506479)) (node (lf 1417385) (lf 1468229558448218118) (lf 131407143526567) (lf 3211625))) (node (node (node (lf 5033287691) (lf 1425454) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 114912858300559) (lf 8892402629997261095088)) (node (lf 3422773267) (lf 102816619585683) (lf 7852433429) (lf 1056881)) (node (lf 1286173) (lf 33539064487979) (lf 123709890977997) (lf 3326269)) (node (lf 127005338443943) (lf 5436416009) (lf 136905372803303) (lf 3391859))) (node (node (node (lf 112709673787531) (lf 131953878499386) (lf 112709673787531) (lf 112709673787531)) (lf 96218744414351) (lf 53331750363153) (lf 133605898215603)) (node (lf 99516339658901) (lf 12148170901) (lf 66526963769429) (lf 3383707)) (node (lf 1288047087359016974) (lf 138001260044443) (lf 778319) (lf 3342663)) (node (lf 7046897705) (lf 50033081278475) (lf 1630362445917274154) (lf 3383707))) (node (node (node (lf 5301723147) (lf 126458870415456) (lf 5301723147) (lf 5301723147)) (lf 7583703085) (lf 123709085524113) (lf 136355885252788)) (node (lf 119309428007061) (lf 1396146124410372118) (lf 123709622493337) (lf 3522847)) (node (lf 2214830105) (lf 103916332548268) (lf 1859683) (lf 3473755)) (node (lf 58827831894059) (lf 981897982156300426) (lf 132507057873101) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fba452c4a509a5 0x13523f7c28504f2 0xf341ca48a78cb2 0x11341e284489153) (w 0x22b603b82509157 0x1bd23cbc7df0f2d 0x22c63a188af8fbe 0x16bc44348b382c2)) (q (w 0x139c40948b590fe 0x22e63ef8742916f 0x58245dc8b10711 0x11a422448bd8246) (w 0x1d2a460c091117f 0x22dc43f474b8dba 0x1b6c3a448b79122 0xd92461c6fd0716))) (q (q (w 0x1f443e748c5821e 0x1eca464c745118f 0x21623d9c7cf0fa2 0x13e41ca47cf8246) (w 0x232e3ef871889f3 0x15642b648cd8f9a 0x1a22468c17d119f 0x22bc3c548d38b5e)) (q (w 0x1b7c3ee86b091ab 0x23663ef87cc91af 0x1f7246dc7df0f15 0x1ac43c588dd8fbe) (w 0x1cd2470c56d11bf 0x1e2438447358fbe 0x238e1c6819d0eae 0x165c472c6d90f35)))) (q (q (q (w 0x23a60f1830691cf 0x1ac446ec8dd0f99 0x23b645c871891d7 0x149246cc8d90e55) (w 0xc3c18348ef87ea 0x23ce0f385d491e3 0x22a247ac4a50a49 0x23e622588f7882a)) (q (w 0x1f7447dc7df0f61 0x11a4237839491fb 0x23fe1f6839488df 0x1bfa480c0cb0cd1) (w 0x1f2c3d546ff8dba 0x24162fd87051207 0xe342fd89030ea5 0x240e10b826a8bf7))) (q (q (w 0xe2a483c1af049d 0x1f9c358490984f2 0x242e37e86db0fcf 0x243638e87b70df5) (w 0x2092487c3711059 0x58a488c38706e2 0x23e422649138246 0x24560ff825091f3)) (q (w 0x245e0be81790ff1 0x15b448cc6870c5d 0x1d0c3c587b10716 0x247616280089237) (w 0x1c9248fc3a910e9 0xac438087258fae 0xc5c17c4921833a 0xf242cd85d29247))))) (q (q (q (q (w 0x249e173867e924b 0x1acc321841f0c79 0xf141e684d89253 0x1a3c3d9862a9257) (w 0x24b623383948f67 0x2312497c3c50762 0x1bec1c3816306d6 0x1c7436f86d90e86)) (q (w 0x3b40b247198e32 0xb6c16348c582ee 0x24ce39a87429263 0x169247bc4c111ed) (w 0x13ec34f4935838e 0x24e635386b4926f 0x13a6364877909d1 0x1e32364c61f0d69))) (q (q (w 0x24ee3a487798f1e 0x1edc3b6493d8ad6 0x15f249fc7e50edb 0x1e3c3b7494188fa) (w 0x250e36b872c8edf 0x2516094812d0011 0x1e2c4a3c7df0ef5 0x252e36d87389293)) (q (w 0x1e0239bc7db0e6d 0x4ac004494b9296 0x24f41c4494d824e 0x253e2358394927b) (w 0x253a4a8c3a90889 0x13d42bc494f8a7e 0x1f8e3f186b092a7 0x13bc27c49558dae)))) (q (q (q (w 0x255e36c871c89f3 0x1c09c495984a6 0x11941ca41398276 0x256e3ef872a8277) (w 0x23ec37a495d8e86 0x23ee4a186f88deb 0x1ac438e87b70fc9 0x1c824afc2530e3b)) (q (w 0x71c18647218dba 0x258e30e86b492c3 0x1a6a36dc6db0df9 0xc5c44346fd89f6) (w 0x1b3c3934965908e 0xe32367c7070566 0x1b5438549678e9e 0x1aac35a46d5833a))) (q (q (w 0x25a6465878a8e17 0x224b5c93b0711 0x129c26a496d842a 0x1aa410b85ee92df) (w 0x2416482819c92e3 0x1e2c3b3c7df0ecd 0x25d63ed877c92e7 0x227a4bbc8fb02bd)) (q (w 0xe8422549798b7e 0x21c4238889e92f7 0x25fe3b686fa92fb 0x1af44434981886e) (w 0x1aec44349838d6e 0x105c2bd49858d82 0xe342748750930f 0x1114029809689d3)))))) (q (q (q (q (q (w 0x4e402d49898896 0x20da4c5c4170a7e 0xfdc29248378abe 0x263e0e3826a931b) (w 0x1f724c8c3711065 0x264e35883891172 0x16524cac55d10f5 0x157c43749978b5e)) (q (w 0x230e46181649333 0x39a4cdc5811101 0x45c439499d85be 0x854133499f904e) (w 0x190a4d1c0931343 0x181431f49a5925e 0x127c26a463f88ce 0x174a4d4c4ef134f))) (q (q (w 0x26ae320863d079e 0x22724d6c90b02c9 0x260e4c188830d72 0x190a4d7c2bf060d) (w 0x12324d8c3cd07a2 0x112c22683cd082a 0x26d636c87b49367 0x12324dbc41f0c15)) (q (w 0x1e8a4dcc3910726 0x68419b47a38fbe 0x9dc1c543378672 0x1f063e887c08673) (w 0x112a3dec7df0f79 0x7a414b49bb8756 0x73e0f181ce937b 0xe524dfc3ab0049)))) (q (q (q (w 0x1f3434749c18936 0xb6c17183649387 0x271e3a18386938b 0x1c044e4c7d70d85) (w 0x8044e5c19d0002 0x19b434649cd83f6 0x2746273868c939f 0x9523dfc7db0f7d)) (q (w 0x23b41c449d383fe 0x1b0c00048ed84a2 0x236434746c38d8a 0x8d411146c585fa) (w 0xc5418b881a91b3 0x275e499834c93ab 0x20f643081ff1079 0x276643885571111))) (q (q (w 0x1cea4edc46d0729 0xc644e846dd8dba 0x27460d785968e77 0x277602a80570be5) (w 0x17ca4efc3f50899 0xe2a4f0c05100a6 0x16bc34749e3862e 0x1ed436c874693cb)) (q (w 0x1ed6466868e8e8f 0x279e09884a70a59 0xc64076897705f5 0x27a6098852892ef) (w 0x99a3d3c7b70f4d 0x99a3dbc2370476 0xaa41a549eb83c2 0x1e963ed87a493db))))) (q (q (q (q (w 0xd224f7c5810bc1 0x6bc17c49f18dba 0x27d6335868c93e7 0x253a3b0c7d70ec1) (w 0x11c42bb494f8a7a 0x20ec13b87fe93ef 0x27e612282791077 0x279241dc7ef1075)) (q (w 0x7dc1b449e58d5e 0xe84275839493f7 0x13624fec4db09aa 0x280627889ff8742) (w 0x130c2bb843b09b1 0x28044fe83950982 0x1a8c252852c9407 0x1e663e88798940b))) (q (q (w 0x1132474c8e903a1 0x2542503c61b0752 0x13442bb49518c36 0x282e1d083949413) (w 0x136a506c53f0729 0x13241ca4a0f8046 0x7c01184469423 0x28561d084449427)) (q (w 0x135250bc02309b1 0x68c14d4a19878e 0x164c2ec862a9437 0x7b42e94a1d849e) (w 0x136a50fc63b0c82 0x13c41ca4a21819a 0xeac26d4a2389d6 0x289e2818394944b)))) (q (q (q (w 0xcea514c29d0619 0x130c1ca4a2b833e 0x1a7c173867c945b 0x13442924a2f8d2e) (w 0x28ce29e8a0c9463 0x134a51ac3e9088d 0x1e6c50e443b8876 0x1b5c36c87b10e36)) (q (w 0x1cac396872f0dbe 0x1abc18c85af05fa 0xb6c1994319835e 0x1a6c0f885d08daf) (w 0x9ec18c46d98d2e 0x1b7e3d385de8633 0x111209dc46b0275 0x17a2235c61108e2))) (q (q (w 0x23a4186471b8d52 0x44e4874e8e57 0x18642c4472f871a 0xa9c4e5474f8c3a) (w 0xba433f429f853e 0x1e6e0668008854f 0xc3223ec47d0729 0x10742bc49c98582)) (q (w 0x10f44c34a1d8afa 0xda221ec6170806 0x28de35989878582 0x153a4b5c96b0ad1) (w 0x15b22a6c54d0726 0x1294294454f88c2 0x1ee63c787b89473 0x136251dc4a509a9))))))) (q (q (q (q (q (q (w 0x13343304a3d89f2 0x185c1fa8444947f 0x1a5c0f8869a9483 0x286650c84da9487) (w 0x14a2367c6cf0339 0x19a2522c52d082e 0x162a523c6a50582 0xadc1834a498b42)) (q (w 0x1f6e3ed86f6856f 0x1aec44184f31139 0x23743464a4b8d82 0x237c2b4468d8d62) (w 0x29364ba87e091bb 0x1cba527c6b10a22 0x13521efc3d907be 0x15c2004a5189e6))) (q (q (w 0x592529c5290a4a 0x122252ac2fb11f6 0xe442bb8579031e 0x108c3044a578726) (w 0x17841a2865094b3 0x741e5803694b7 0x297e2df864294bb 0x22f43bec7db0ef9)) (q (w 0xe523edc1230a2a 0x190a530c50509fe 0xe2c347826d0b5a 0x13f45134a638646) (w 0x11f623b847c944f 0x29961ee81170a29 0x190c31d823f14b1 0xb84174836294cf)))) (q (q (q (w 0x235646a856c94d3 0x29ae03c845702c6 0x1ad2536c11502c1 0xea426d4a6f8d4a) (w 0x27ae4f5826a94e3 0x13c2244a738c3e 0x25242b44a7580ae 0x1ee43c64a778a26)) (q (w 0x1ee616086628f1b 0x1cb617d89550e59 0x5824aac90b02c1 0x115431448d591aa) (w 0x29ee02e805a94f3 0x261e350821b130d 0x29f60e185c30b49 0x74253fc4530ad9))) (q (q (w 0x1f843584a8183c2 0x1d663ac838c8fc3 0x185c541c6a10d69 0x2a1e30b86b4950b) (w 0x159a544c6330d2d 0x247246dc7dd11b6 0x1b743f44a8b8436 0x2a3e358834f151b)) (q (w 0x2372399c74d0e65 0x842224a91830e 0x2a562388a938892 0xbfa54bc6150d69) (w 0xcac34f4a998e66 0x2a7627986d89537 0x135254fc4f30aed 0x23ac4694aa189ba))))) (q (q (q (q (w 0x23ae4a4856a91a7 0x2a8e091817d0a26 0x2a96211841f0aed 0x164247ec8fd0d61) (w 0x18545414aa78b5e 0x2aae0e185a49553 0x2ab633b82b90cc5 0x16aa3a9c7530719)) (q (w 0x23cc2d54aaf875a 0x16fc34b48f38b46 0x2ace26286969563 0xc1a55ac78b0ad5) (w 0x48c1a74ab78d26 0x1e2c0be856a9573 0x1f7635887dd0fbe 0x1f7e1f7853f0a49))) (q (q (w 0x145255dc1e70ba1 0x1d5c1c64abd8246 0x2afe1f785248eaf 0x198433482e10cfd) (w 0x2b0e11885fa9583 0x1ac2562c60d1505 0x183435a48db91b6 0x2b26280869a958f)) (q (w 0x14b23c0c78f0f01 0x2a343584acb8266 0x1dee45c877a951b 0x135245cc60d143d) (w 0x1641ff4acd89d6 0xd2a567c5eb0bd2 0x237c2b54a8d951a 0x1ac4526851291bf)))) (q (q (q (w 0x134a568c119149b 0x16fc31d4ad38752 0x24fe49f86b095ab 0xe2a56bc07902c5) (w 0x26040b14ad9862a 0x31c4ce498180f2 0x292e35f8a4a933b 0x2312468c6c111a1)) (q (w 0x187c4d148c58ab2 0x18fe308863e9347 0x22f239dc6b90e75 0x187c46048bd8aba) (w 0x153e35e854e9183 0x262a52bc54714ad 0x1b044b5498b8a92 0x29ae2af8a6a92d7))) (q (q (w 0x29da46ac55911a9 0x157c4c04a778aaa 0x246e35d891a9303 0x2368c6d10001) (w 0x1b1c00046d38da6 0x1b2e36580008d8f 0x30a000c6cd0001 0x1c040ce40c38dca)) (q (w 0x1b96381819c8d9b 0x672380c7050339 0x1c240ce47038e0e 0x1c163a8838c833b) (w 0x1ac21c6c7550719 0x1f9435847078fd2 0x30e3e880c28d63 0x1bc2377c78f0ddd)))))) (q (q (q (q (q (w 0x1f5c3c946f18e9a 0x1d363eb875a8e13 0x1c32370c7d70dc1 0x1f5c389470d8fae) (w 0x1b1e3ec86c68e27 0x1c12372c7d90dc9 0x1f2c36547058fb2 0x1c063e587008d97)) (q (w 0x23a8c7cb0ea5 0x1ebc38140018f5e 0xe363d7838c8e07 0x1b423a9c7890ec5) (w 0x1e243ab46d18f12 0x1cfe3a0873e8eab 0x2492369c7410da5 0x184454a474183ce))) (q (q (w 0x1d6e35388ee8eaf 0x262a3b1c55d0fb5 0x5ec5354789884a 0x1e3e4ba876882f7) (w 0x8fc0cf85d30c85 0x1ebe50f87938c12 0x1f823e5c371070d 0xf7452747d192ea)) (q (w 0x1f6621186408faf 0x16d62da85b711c5 0xe023edc0050e55 0x8dc11047e5846e) (w 0x1d0a3f4c36906ca 0x1b4439448ef91ae 0x262e2618a3e924b 0x28fe33184c50cd1)))) (q (q (q (w 0x1ad2527c97f02c5 0x14c2014a6b8c1e 0x1ad254ac44b088a 0x182256dc4d30b3a) (w 0x2b7631d8643047e 0x10d256fc6751561 0x63c2bd493f927e 0xe2a570c54908f2)) (q (w 0x186c35a4ae391de 0xe2c464868e95cb 0xa74247866495cf 0x1164527843495d3) (w 0xb0c1834a4f80f2 0x2bb62df8a6695d7 0x23d2577c29d11e1 0x1141f248f58d46))) (q (q (w 0x2bc620a8524808b 0x136a579c4a909b5 0x13f456f4af5875e 0x2be624a83de95ef) (w 0xe1a57dc6110d69 0x17d43204afd91de 0x2c0611c860a95ff 0x22581c5e90be6)) (q (w 0x19ac3254b05803e 0x1b943cf85b8960f 0x2c2e24d84d49613 0x2aca586c4eb0af1) (w 0xfd458146318c62 0x2c0e24784d49567 0x1d1e1c587470c5d 0x3923edc0cf0fb5))))) (q (q (q (q (w 0x3160ab8153018a 0x134a587c02109b5 0x2c4e1cb8b11891e 0x541cf4b158a22) (w 0x236e22a88da962f 0xe1a58cc6d50f59 0xe9426c4b1b830e 0x2c7e2e085a2963b)) (q (w 0x1ad2590c3a50c1e 0xe942d14b238d52 0x12663ba8498964b 0x1dd61e483c50c75) (w 0x2c9e1d781cb0b55 0x2c5e21a8b170865 0x17a2594c3af09b1 0xb5c3384b2b8b0e))) (q (q (w 0x127433042d78d1e 0xb5c3444b2d8996 0x103c205843285af 0x1d443c2853a965f) (w 0x17fc1f785e88f0b 0x2cce25380089663 0x18a431784131585 0xe5c26c4ac38b5e)) (q (w 0x176a59bc591166b 0x1e8259cc4130816 0x1a8c5354b3b8daa 0x2cfe49d8568967b) (w 0x16925a0c99d0211 0x29ba5a1c5ab0792 0x249c1834a37946e 0x2cac20b8ace968b)))) (q (q (q (w 0xb741644b2b8b0e 0x13625a3c36906ce 0xe9c1ca4b49874e 0x86c09583669697) (w 0x2d3e3a1838a969b 0x2c345a8c47d0af5 0x183c2e08adc961b 0x123c3274b53871e)) (q (w 0x1164142862e96ab 0x2d66160830496af 0x150e2a285430729 0x2c022a2c6a7152d) (w 0x2c062f485f30846 0x1c063808715040d 0x193a5adc6a7158d 0x8c0e64b5d855a))) (q (q (w 0xb2a5afc5a50b46 0x2d86186830b05b6 0x2bb25b1ca170619 0xc3c1c54aed8c1e) (w 0x2cc63538b3096cb 0xe525b3c5c90729 0x8725b4c4f709da 0x17a42f9860300aa)) (q (w 0x2db62e285a296d7 0xe52592c5c51649 0x28ba280c5090a02 0x16fc5588509899a) (w 0x132420e88a896df 0xe442e48a2e9153 0x2dce51684d496e3 0x1f725bac5ff0c75)))))))) (q (q (q (q (q (q (q (w 0x166c18547dd88aa 0x2dde196869f09b2 0xb225bcc1290a51 0x2dee1b183670196) (w 0x28ba5bec6150b15 0x8125bfc391079e 0x192a5c0c6cd0e26 0x168a5c1c7e30f82)) (q (w 0xafc1864b858b5a 0x2e262d68594970f 0x171c54d4b8b8d2e 0x2e3e017810a971b) (w 0x2e4620a8417153d 0x2e4e2e881a10cf9 0xc2a248c49115f1 0x252428a45998b32))) (q (q (w 0x166634a859895f3 0x198a5bac47d16e9 0xf345a94ab7956e 0x2e5e0768160972b) (w 0x2e6621184190a49 0xd925cdc41d0729 0xaf43324b9d8582 0x23f43174b9f8cee)) (q (w 0x2e86160830691fb 0x2e8e2c386151649 0x168a5d2c5ff0729 0x1d6a5d3c61b0752) (w 0xfac1ca4ba98982 0x2eb611c821c9757 0x1a6a5d7c5810b21 0x1b9439146798cf2)))) (q (q (q (w 0xeac26c4bb1850e 0x189e313838a9767 0x2ed62e585bf03a1 0x192c32882d30ce5) (w 0x2ee61e78696976f 0x13625ddc2e906c9 0x1442244bbd8752 0x185c1fc85f3177f)) (q (w 0x2ea62648ba89783 0x1d7206dc0db01a1 0xa0c36a4bc38e0a 0x6b42c94bc584fe) (w 0xb3c4904bc78b6e 0x2f261cb85909243 0x28425e5c01f0399 0x12a426a4bcd882e))) (q (q (w 0x127433a8660979f 0xb0447489c897a3 0x12ac098852c91d3 0x22fe1f588be97a7) (w 0x25445eac4190c75 0x2f5e23386110b7e 0x276a5ecc3eb0889 0x172456e49db88ce)) (q (w 0x2f6e308839508da 0x190a50ac46d1429 0x10643c94bdd83d2 0x2f565ea8adc8f27) (w 0x2b723c9c793143d 0x1a8c3508a950792 0x2f7e236838f0c22 0xaba516c4171459))))) (q (q (q (q (w 0x1d543e34be18e4e 0x18a43c6856c97c7 0x16442d68adc8f1b 0x112c224839707d2) (w 0x136c220852697cb 0x119c23689c097cf 0x2fa610185e09383 0x2de25f5c1cb155d)) (q (w 0x16a25bcc6a30956 0x12b25f6c1cb075a 0x3345384bef8982 0x168c1e888f297e3) (w 0x171c198869e97e7 0x186c1d18b6c97eb 0x2db620f83948747 0x1d0c2b686270d1d))) (q (q (w 0x1f8c46b8779118e 0x288c2be46278fce 0x252e4a5834c97ef 0x2fe625283a109a5) (w 0xd3252ac0ed14a9 0x108c31d4bfb8dba 0x132c33e4bfd872a 0x3006174869897ff)) (q (w 0x1a2a601c1190a25 0x1c4c1044c0592ca 0x8541b34c078d9a 0x302e27a84d89813) (w 0x129c26d84410a59 0x303e1918850981b 0x23e2608c21706d1 0x28941d584d90982)))) (q (q (q (w 0x305627388509827 0x305e08d811f0da5 0x306613782730d99 0x306e2a485470729) (w 0xc6c1c34c1d8aee 0xb741b44c1f86da 0xa441334c2186ce 0x1aa410b83669847)) (q (w 0x48c57c8566984b 0x2be631b82668acf 0x1132613c28b04cd 0x74c1354c298126) (w 0x8c1354c2b94e6 0x29263238a48985b 0x9aa506c4c91419 0x27a246cc26911b2))) (q (q (w 0x33429249e98d56 0x2dd45134c2f8a56 0x6fc2d24c3189fa 0x30d62ff8a229867) (w 0x144261bc4150805 0xffa288c5691292 0xffe2f985eb0832 0xb5a61cc9730869)) (q (w 0xb141b242d797c6 0x30ee093815097c7 0x30ea61ec6c10fcd 0x16bc5734c3b81ba) (w 0x79c0e94ae784f2 0x31060458008987f 0x310e15e86770cc5 0xd8a622c1bf04c9)))))) (q (q (q (q (q (w 0x58a623c3670196 0x2042624c1170aba 0x312e18a896509f6 0x31361d5808f088d) (w 0x313e1d5808f0895 0x19a2628c1a704a5 0x1e642c94c538d46 0x22a4027852698ab)) (q (w 0x315e1fb8445089a 0x1b62284c5090d2d 0x225c9ca2f1726 0x1a7262cc093012a) (w 0x1c846284c5b8cd6 0x16b40d386c498a3 0x2222362c5a30b56 0x1aac5654c5d8ab2))) (q (q (w 0x184429186b49597 0x111450a892c8a47 0x13243538528925b 0xe2262fc3950802) (w 0xb741c049d793ae 0x2fbc26c4c618476 0x31961d58a2518c7 0x14b429584c31735)) (q (w 0x319e19683069737 0x112a480c4a91201 0x23dc26c4c37986e 0xf1c1d848f78896) (w 0x31ae26d84d518d3 0x12943344c6d894e 0x1984170866898df 0x8ac4e54c71894a)))) (q (q (q (w 0x31c4163866898e7 0x8545a34c75894a 0x14b45228c5e98ef 0x31e60e3830a98bf) (w 0x73263dc99110c5 0x31f62d185ab03ce 0x60e1b881830711 0x1362625cc4b108d)) (q (w 0x31fe1d58a250982 0x17a2640c4230c15 0x16aa5d6c5f3175a 0x174434c4c838752) (w 0x11241e28b9a990b 0xe941ca4c87889a 0x322e1d48c7c9913 0x194263ac6a318e9))) (q (q (w 0xb2c1834c8d891e 0x2d840e881a103c6 0x324663184da991f 0x272a649c279049d) (w 0x1fca0d5c1b10356 0xf5c2234c9584f6 0x326630b8b22992f 0x11241d0841d0919)) (q (w 0x1efc3274c9b889a 0x327e390824e993b 0x2b62650c2a905f1 0x23dc5384ad984f2) (w 0x23e247bc3a9140e 0x1122651c4c109a2 0xea42d44ca587da 0x32a61e484d8994f))))) (q (q (q (q (w 0x18345d64cab87a2 0x13540108c68995b 0x9043054c6989b6 0x323c00f8b60995f) (w 0x32ce26e8b349963 0x32d600f80210b55 0x136c26a83a518bd 0x317e06784d4874b)) (q (w 0x1caa65bc4c909a9 0x94c41f4cb98586 0x32f60d7887e9977 0x11b456e83c90895) (w 0x16fc2d2446d8c22 0x15f42a3813a997f 0x2e964d88ba49983 0x692514c1a71451))) (q (q (w 0x133434d4cc38486 0x18ee2e4863a998b 0x331e2f584190be5 0x332604280770fe9) (w 0x19c27984fb0329 0x1c466480ab015e 0x33362798c5c9997 0x1ec431784551111)) (q (w 0x292c13c82511196 0x16b42798ccf90e2 0x17440f981ed1996 0x20fc59683d1072a) (w 0x1c7638e82549997 0x1ad430b8ccb113d 0x68416381f7042e 0x198406783d10ba2)))) (q (q (q (w 0x11543c64ccb8cc6 0x2144d6478d8d7a 0x227c3c6888899a3 0x53c1c0478d90e2) (w 0x257e0d7895e99a7 0x109c66981690f19 0x211a66ac5f50846 0x10d422a8cbd997a)) (q (w 0x1d0c465876704a6 0x227c35f82790712 0x1c41b5883f10e2 0x115461c856c99af) (w 0x335c0124c398d7a 0xfcc669800902d2 0x17c41eb84170836 0x13444ec80e519aa))) (q (q (w 0x13741b384f309f6 0x7cc0cf8abb0b5a 0x33c2e881a1058e 0x331c30b86190cc6) (w 0x198459683d1072a 0xf5c61c888899a7 0x227c3c685f50be2 0x276426e807110e2)) (q (w 0x245a681949873 0x13ec2688c39004a 0x684163835309e6 0x185c3318661019e) (w 0x55c09b4195998e 0x17c420b841b07e6 0x331c30b878d0bea 0x13cc27d84a501ca))))))) (q (q (q (q (q (q (w 0x2aec2d684dd032a 0xb1c669835303e6 0x174433180cf0342 0x2cb41e883951996) (w 0x19c05841958cc2 0x5a4027809b026e 0x2c405789168163 0x198c33080cf09e6)) (q (w 0x7cc0ca84a502d2 0x17440f68cd30c2e 0xe546658cc70c32 0x33343308b2d07a2) (w 0xfbc29f852a8163 0x7ce4f9883e832b 0x20721a9c4a50cc1 0x1af422a856d02ee))) (q (q (w 0x1f8a3c6c89f07e7 0x22243c6886d0d7a 0x7cc39889430ef2 0x61c1c5478d89ba) (w 0xfcc3c8874b04f2 0x20d442388090d7a 0x20d61878843109a 0x1e443a5818715b1)) (q (w 0x223440986bd07e6 0x1e34434887f1072 0x1ad45428619106a 0xc3c66684f309f6) (w 0x198c14e80b10d32 0x45441140b189ba 0x45441643f390aa 0x3b4461483990be)))) (q (q (q (w 0x292c13c81871187 0x1c443f888d1026 0x73c41a80250f1a 0x13ec26e829d061e) (w 0x1e320e7c4f313b2 0x21344468817062a 0x2aec0128071199e 0xa40e786990b5a)) (q (w 0x310c5458213034a 0x1ad430c8663053a 0x276433084d109f6 0x10542f881f70916) (w 0x2a142798485083e 0xa655480b1079a 0xb1c49881a11909 0x73c014883e839f))) (q (q (w 0x2c41e686b50c32 0x198c33080cf1552 0x18042f54029958e 0x1afc44f40b18c1a) (w 0x15f40a08550839f 0x32ac36c42c78aee 0x24c410980b10c2a 0x290c34d82db034a)) (q (w 0x1a5c3318661019e 0x10d2014c6b50052 0x1af453c448b88aa 0x17ac65783668f1b) (w 0x27c43834835998e 0x276636887169263 0x18740e94205840a 0x2c124f8c26704c6))))) (q (q (q (q (w 0x27ce1338265009e 0xd9c1b086a50591 0xd9c62389f29497 0x147426184ac94f3) (w 0x2d3610581a4960b 0x30e6309828b13e5 0x249a642c1c50619 0x992657c663147e)) (q (w 0x107c3044ccb8c26 0xcd2667c63d0c86 0x334e0f182db0602 0xd9a66ac2e306c5) (w 0x2c8a66bc20b0f6e 0xb6c66a4cd98c32 0x7a40f1826299ab 0x115c230886c99b7))) (q (q (w 0x337e29a883299bb 0x3386359874f0cc5 0x338e43d84e7101d 0x190a672ccab0ba5) (w 0x1a4c3304ce788fa 0xf74219466189aa 0x33ae1ee843499d3 0x27c2676c4a918d5)) (q (w 0x29142004cdb99b6 0x1aa41ff4cef8a5a 0x127c1ca43ff8c32 0x33ce19581a499e3) (w 0x16a267ac9c50349 0x1a945f14cf78c2a 0x337e66f887c97c7 0x33e633785b51125)))) (q (q (q (w 0x1622648c6a51921 0x154267dc60d0c1e 0x212267ec579143a 0x10940364cff8b02) (w 0xffe10b83fe9a03 0x17ca481c6191205 0xe442a84d03842e 0x337c4444d05871e)) (q (w 0x32d40e482689a0f 0x23604682629a13 0x1aa4352858d0b49 0x11e423f83949a17) (w 0x343614581a488f3 0x18646134d0f851e 0x17b4350858a9a23 0xf4455d4d138bde))) (q (q (w 0x1a7a68ac6990d36 0x19f426583911576 0x4b42954d179a2a 0xe4c2434d1987f6) (w 0x346e22a856a890f 0x347613480510445 0x2d4a68fc5af0c55 0x18f25a9c39108fa)) (q (w 0x24fa690c5bf0c1e 0x4d249fc55b07ba 0x183c2e94d2380ae 0x2a42322c6410c8a) (w 0x11f42bb4a918d82 0x349e30986b49a4b 0xe52694c3dd0a29 0x141d844818902)))))) (q (q (q (q (q (w 0x1752695c4ad09b2 0x1a540f88d2d87a2 0x34c60ff85dc9a5f 0xe52699c5c70b49) (w 0x4f22e0c5ff0b82 0xfd42244d3580ae 0x11cc04884489a6f 0x34ee30886429a73)) (q (w 0x2b8a69ec6c11111 0x34fe0c386c1062a 0x239e2c088e70d61 0x19646a0c0cf0595) (w 0xf7444d4d4385c2 0x351e6a184d49a8b 0x263a6a4c2e10609 0x144132498f8c3a))) (q (q (w 0x3536016810a9a97 0x25026a5cd4b04d1 0x2e926a7c38f14c2 0x1a7c66786990996) (w 0xa63508028974b 0x35460f681e704d1 0x22aa236c38f08d9 0x333a201c38f0806)) (q (w 0x5ac5cb4d538b96 0x355629f8a22972f 0x355e3ac807d0da5 0x24f61b881851279) (w 0x2cc2582c0cd1609 0x18644b84b318c1a 0x2b563078ad492e3 0x34e20cac6a70329)))) (q (q (q (w 0x1a8c6374d398c3e 0x1f7e35387de98df 0x2af25e9c6a317a5 0x185c5ec4abd8aba) (w 0x30ee1bd8c3a97b3 0x3112621c6a51885 0x83c6884c458c3a 0x342e3598d0a9a23)) (q (w 0x2992641c61b1905 0x157c56b4a658ab6 0x244e2ae891295af 0x346a61ec5591879) (w 0x1b0458d4d1b8d7a 0x2ace3538ab29637 0x30aa618c60d1861 0x186c6454c2b8c3e))) (q (q (w 0x354e0cf8d529917 0x236a469c6b711a5 0x157c52748db8d7a 0x2cae3508b2a949f) (w 0x33e25bac60d16e9 0x29c41d24cf98cda 0x298e35d8a62874b 0x2725f2c61117c9)) (q (w 0x285204dc09b0006 0x1a8c638409d8c22 0x31c627b89fe942b 0x3242245c5570915) (w 0x155c68d4c918d56 0x2ace30b8ab29a37 0x31da47bc61b11ed 0x1afc56c4c77800e))))) (q (q (q (q (w 0x236e2ab88da95b3 0x2caa3ebc55b0fad 0x1afc5734b2b8c2a 0x2b0e35b8ac295cf) (w 0x1b8e36586e3010d 0x356644481711065 0x356e51f867f0cc5 0x4d26aec1c516c1)) (q (w 0x164a09ac003000a 0xfd46434d5f8b02 0x8c2cd8c3e9ac3 0x21c422b88049ac7) (w 0x1fb422b88229acb 0x352c11c82229acf 0xe3c3044d6984ca 0x35b61d884d89ad7))) (q (q (w 0x27ca6b5cd6b0ba5 0x2d0c2ea4d6f80aa 0x16bc4514b438b4a 0x1a8c35a4d719126) (w 0x130c24485769ae7 0x6d26bac3910726 0x2cec2dd4d778e1e 0x35e62df86989677)) (q (w 0x35ee3fc845910cd 0xc1a6bec0930011 0x182a6bfc69905c2 0x1782305c5eb198e) (w 0x13c04c4d8187ba 0x36163068b229b07 0x32ba6c3c6a506c5 0x43c4fd4d898582)))) (q (q (q (w 0x362e2a48a2293f7 0x19f26c6c2b50349 0x8ac5c04d8f898a 0x1cf6381873c9b23) (w 0x1ad2071c0e305d9 0xfa45114d938c32 0x365e2668b929b2b 0x29e26ccc5af0d15)) (q (w 0x29e635482170c32 0x44e08981110da5 0x308a6cdc0eb0da5 0xdf46c64c238c26) (w 0xd826cec36906ce 0x17c26cfc37b056a 0x361a5bec5ef16fa 0x36341834d878582))) (q (q (w 0x2f143ac4da18382 0x2a5e3548a969b47 0x28426d2c6a90bd5 0x284626a84db078e) (w 0x367a6d3c01f0615 0x18642f94d9f8256 0x36ae15a83809b53 0x36b6305823f0bd5)) (q (w 0x333a6bbc6e51aed 0xf5c2964d6b9ad6 0xc2c0e18d8c9b5f 0x4c44f94db1860e) (w 0x36d65ff869e9b67 0xaa417d4db78d32 0x33ce1938cf29b73 0x2eee3528bbb0f71))))))))) (q (q (q (q (q (q (q (q (w 0x36ee3f3876f0871 0x242e03c890b1225 0x36f643481af1085 0x244c6dfc1151049) (w 0x160443a4dc182c6 0x219c1ee88729b87 0x36fe0918dbe9b8b 0x2d7e2df860f16bd)) (q (w 0x1b26e3c6b911bd 0x37260ab81510092 0x204a6e5c6b911c1 0x210a6e6c1af01da) (w 0x244a675c84b19d6 0x1dc486c251121a 0x327e64f87069b9f 0x374642881af1121))) (q (q (w 0x14a26e9c60f0b49 0x37562528a451422 0x375e1e283cd1149 0x31ca6eac6a31ba9) (w 0x3766129824f007a 0x249a6edc2131b0d 0x7dc1274ddd8996 0x378613c83889bbf)) (q (w 0x378e18a8175070d 0x19ea6f2c08510cd 0x11c66144cb8996 0x6bc4454cc380a2) (w 0x379e12989151096 0x37a635f86bb1139 0x2b405481eb0531 0x2b8e18b8ae28533)))) (q (q (q (w 0x28aa6f5c2c10cc9 0x252c28a4a2b8346 0x34de30b8d369297 0x37b6091807702c5) (w 0x248a6e7c1ff1b9d 0xc8c58d4def8e66 0x37c61fd85f29637 0x2aba53fc4e314fd)) (q (w 0x4c0dc4aaf8392 0x6da6f9c24f04a2 0x35445a141b7802e 0x1c346f94df58b4a) (w 0x104c2fd4df38d9a 0x268604489a08bf7 0x99a6fbc7a70bb9 0xfd45494df98126))) (q (q (w 0x22c1fb84489bf7 0x37fe00f89c89bfb 0x1a6a700c11f0d85 0x6fc6994e038a0e) (w 0x348411c8cce9a67 0x381e24186409c0b 0x2bf25fdcbfb0e0d 0x17ba2acc55902fa)) (q (w 0x15f257ec5ff07d6 0x151c23c4e0988e6 0x2984705c57d0af2 0x1c41344e0d95c2) (w 0x38460d382629c1f 0x2982709c0f10d85 0x116c6d14a6188ca 0x1df63be8a649b47))))) (q (q (q (q (w 0x15da61fc01f187d 0x12d43394e158276 0x385e38686cc8ce7 0x339a5aac66b16a9) (w 0x13f42bc4e198b92 0x13fc23c44fd96a2 0x366270dc5790af6 0xee42de4d998d6e)) (q (w 0xe5270ec5930b2e 0x26c632089b10846 0x1b34700c11b1c01 0x384e0778e129c3f) (w 0x2502498c1ff1261 0x15245134e21944e 0x1942711c57b0afa 0x160c339c64d0ce6))) (q (q (w 0x1b3436a87090f92 0x160c337864c9c4b 0x1b422c1c795033a 0x93a3cac08100fa) (w 0x13244d841f983f2 0x389e23886429363 0x17cc4f08055190d 0x8d411f85ee9c53)) (q (w 0x190c3028b669c57 0x11ec2404e2d8c82 0xd22717ce2d0903 0xb8468b4e3183fe) (w 0x16043284e339a2a 0x352c1118cca9c6b 0x2aae0f88aaa9c6f 0x1a2c34784b90ce1)))) (q (q (q (w 0x2c6658c85fc8ce3 0x17f271cc40d0bf9 0x1e8470e4e3b8f5a 0x38fe04289129c7b) (w 0xc2a2e6c5cd0729 0x289c2bc4e418376 0x3916042890c9c87 0x18f270dc1911c35)) (q (w 0xc5c40f4ba5974a 0x249649282b29c8f 0xda24f1c27713c5 0x22723f2c3650fca) (w 0x1bcc0924aff95fe 0x9a441f41258d96 0x1c40d3824b0de7 0x2fc4924e4984da))) (q (q (w 0x392e140838a924b 0x1cf41bc4e4d8626 0x393e0498a728e7b 0x1b32728c6030bdd) (w 0x20c0924e538622 0x8ec690412580fe 0x84c7284e558482 0x395e04a826a9ca3)) (q (w 0x33743fa84550ffd 0x171e2e385a899bb 0x219272cc26d1325 0xa241334e5b88ae) (w 0x202272fc20b1cbb 0x5924eac9d5181e 0x6ec1344c0f810a 0x9e44c94e61851a)))))) (q (q (q (q (q (w 0x1c6e5d5871a9cc7 0x12c420480811aad 0x144c28a8c49092a 0x23744ba83bb0dfe) (w 0x14d43f088df0e0e 0x225c41583bb822e 0x9dc03d88ec8963 0x200c18b87f0912f)) (q (w 0xce647783389aaf 0x14de29c85370eb1 0x255229ccc510615 0x14e43834c518246) (w 0x39960e1830a8a73 0xc74190836f0339 0xc3c1854e678eaa 0x94c1c581a71cd3))) (q (q (w 0x39b62df869e9cd7 0x1452737c6db1891 0x1f8446f89750812 0x1409b4e718a66) (w 0x4c40044e738006 0x1409e4e758266 0xdac1214e778006 0x39ee033814e9cf3)) (q (w 0x373a73ec5c90d3d 0x20f444c4e7f84ee 0xcc42e58936907b 0x2e3e1948b8e9d03) (w 0x3ca741c3af19ed 0xae418340f38dd6 0x2b8a742c3250dd7 0x398a743c6bb04f2)))) (q (q (q (w 0xaa45464e638d7e 0x6140c487ec9d13 0xcd60f483348313 0x124628a84910a25) (w 0x3a2e19786770d35 0x692746c32f0349 0x20c2747c37d06f6 0xc5c4374e479c8e)) (q (w 0xcc40d24e919086 0x1eac2fe4e93865e 0x18f41208cce9d2b 0xe5c5c2878c8c7b) (w 0x3a5e3c78abc970b 0x5743698e710eb1 0x3a6603e808102b6 0x2c4255cc1ff1571))) (q (q (w 0xf8c28b4b1189ba 0x8d40d243e38242 0x3a760d78d5e9d37 0x293a74fc11502c5) (w 0x1fd2750c3dd022e 0x7fc44a4ea39bda 0x244c4314ea590be 0x2d065a083069d4f)) (q (w 0x217a754c08510a9 0x5b44134c95992a 0x3ab61fd80089d57 0x3abe0bb8171100d) (w 0x228a758c45511c1 0x15b2759c81d09ce 0x31222b6ceb31aca 0x3ad64198871010a))))) (q (q (q (q (w 0x3ade40681811045 0x60640b81811059 0x5340a984cf01c9 0x3ae630d8d72899f) (w 0x3aee66883f312a9 0x31aa75ec4bb05ad 0x3afe18584db0046 0x21f2596cb2d1581)) (q (w 0x168426d4ec19d4e 0x218c091887c8b43 0x3b1603b88049d87 0x149a5f9cbf309b1) (w 0x3a8c4324ec7825a 0xea45f94ea390aa 0x218c0ff889a97e7 0x2d840118c8e9d93))) (q (q (w 0x135426c8ecb8fb6 0x270e46b89c29d9b 0x214754812310c9 0x270a767c16502c2) (w 0x170c6674ed18b5e 0x191420c8a949da7 0x3b561d4861112a2 0x1f3422d845d1d79)) (q (w 0x235c6e588dd11a6 0x45c42b4ebd8b5e 0x131c4ce4ed79042 0x3b6618384d5020e) (w 0x23f276dc02303a1 0x1dc29c48fd8b5e 0x3b766b288e08a73 0x3b7e00481cb0615)))) (q (q (q (w 0x23740c088db1d6d 0x3ade32f85a68303 0x37aa1a9c6a306a5 0x183c53e4deb8d4a) (w 0x1ee635287b894fb 0x2e7a49ac61d1269 0x156c6744b9f8d4a 0x2d5e35f8b5699d3)) (q (w 0x2bf245fc617117d 0x1aa47284afd8c2e 0x395e30f8e569ca3 0x35fa1f1c55d07c5) (w 0xad45dd4d7f864e 0x242635f89089777 0x347a2abc55714fd 0x1a946c44a7f8d6e))) (q (q (w 0x35d62608d749a3f 0x38326c4c3911c31 0x5b47504e0d8316 0x20d635488349c33) (w 0x156249ec6c11279 0x157c66845598d82 0x36ee2ad8dba99a3 0xeea5f2cd3717c9)) (q (w 0x185c4ef43bb8aaa 0x155e35c85568aab 0x2dfa4efc55b1a51 0x15746f64b7f879a) (w 0x278e35d89e29a53 0x38ba571c6bb15c5 0x156c2484ded8526 0x156e2ad890a8923))))))) (q (q (q (q (q (q (w 0x10d21ddc1710775 0xe44243490b88ae 0x38be2308804890f 0x86587802118c5) (w 0x3afa587c2390349 0x348a631c3071a82 0x19a429485250586 0x3a863558ae49a83)) (q (w 0x7fc752827b0ff9 0x3b8e6b889c29dc3 0x5ce3fb8173101d 0x20b2772c16b1065) (w 0x13fc5a84ee782d6 0x90430544ff8af2 0x3ba615f80088c17 0x3bae0e3861d1685))) (q (q (w 0x26aa5f0c00117c1 0x3aac3fc49ab9ad6 0x1a9c2f541898312 0x3b8c44f4d6b8c32) (w 0x3b8e30c8a829d57 0x333c4d581e71c6d 0x3b9c40b4e378c26 0x3bb6772881c9dcf)) (q (w 0xe720b5c16b104d 0x160444d4eef8ebe 0x344c12c84489de3 0x2ba46014ef38c32) (w 0x2ba639a89470696 0x300e3ef8a2309a9 0x186449c4ef5894a 0x2fce30d8bf29def)))) (q (q (q (w 0x199a77cc1150695 0x3adc1864ddd9bba 0x13745814eb79a5e 0x218c74f88329df7) (w 0x35044c58ac09d3f 0x29c26a0c4a50d46 0x18c2144efd8952 0x347668e826480c7)) (q (w 0x206440a8581166d 0x28a42cb4b3789ba 0x136424783970ca2 0x38bc470459789aa) (w 0x165e2c085969453 0x2b9a717c1bb1a95 0x7940e84eff8646 0x3c06359852a83cb))) (q (q (w 0x29a2781c3231039 0x347c6ad8b5904c2 0x1a94160874f19c2 0x16245dd8d5a84c3) (w 0x2d6616086a5130e 0x1caa5ddc61f10e1 0x8fc4db4f05857e 0x24c1338d130892)) (q (w 0x26de30c821907f2 0x29fc33685f911c5 0x224c450889b11a6 0x116c22e88711932) (w 0x3ac43d88321063a 0x9e446b8eab1b96 0x3c1e44f817d107e 0x36344c9836b06c1))))) (q (q (q (q (w 0x29d47278e5f04da 0x224438861f1346 0x372c5148eb1089e 0xc3c7554a29842a) (w 0x3c1c5148009135e 0x238a514c89f02fa 0x1a1c190862b0466 0x246c48482d508b6)) (q (w 0x137c13c88e39cc6 0x1ec43a1883f09c6 0x35c43174f0791ae 0x20fc783856504f2) (w 0x28a444f88d70f62 0x22842cb889a8acb 0x137466c8f079126 0x1f8c3cc87e10f7e))) (q (q (w 0x23a22b2ca290aca 0x9862b28a6f04c2 0x235c3d8874311c5 0x159613c84e309be) (w 0x264a471c4dd1d99 0x1d640ce8bc506de 0x224c46984bb0eaa 0xc8418e845b08ba)) (q (w 0x1d567558dcb11ba 0x234e1fa86a7185d 0x984431817d0ea9 0xfd45808c2e8eab) (w 0x1d5444f4a298d4e 0xc340678b608eab 0x3c264cb88929d9b 0x13641cb87e30f32)))) (q (q (q (w 0x137426a8ecd034e 0x98644f82610eaa 0x1d5441f817d0ac9 0x21c422a8ce88acb) (w 0xc3432e86b50c3e 0x1dbc3cc8997034e 0x226c43e87e70fc6 0xe5c2b28ee31126)) (q (w 0x137426a84a509b2 0x98644f82610eaa 0x20a443a83bb111d 0x159677483648777) (w 0x1d5642d8c5110e9 0x1122447c647191d 0x3c2e04583f90c2e 0x40e06b818b0205))) (q (q (w 0x2eb61fa86171759 0x2a0654081e50155 0x11326f8c2191be1 0x49c0044f0d8c3e) (w 0x270c1b785b49e1f 0x1d0c1918b1b183e 0x399c1c54b1b91ae 0x1d0c050845f1326)) (q (w 0xc405440a191ae 0x27fc1ca445f8316 0x399e4d489ff89f2 0x228a788cf050011) (w 0xb340d2426184c2 0xb0c2558c529e27 0x237477d851298a7 0xcea77dc7e70f02)))))) (q (q (q (q (q (w 0x3440dd82e501fe 0x12a45758bcf061a 0x1e3c67440ff8586 0x15645778a8c8f1f) (w 0xe442608d6c95df 0x2c46d54f15895a 0x1aa410d836906ce 0x45c2cb882e8163)) (q (w 0x337c46e8efb09ba 0xeec25887990f82 0x20aa1ddc83f0fc6 0x45c414882f0b2e) (w 0x337c46e8efb09ba 0x2c43f187990f82 0x2efa058c2610b16 0xe843c944b180b2))) (q (q (w 0x2efe308844b0892 0x9dc19c830f0a71 0x20140458bbe8a73 0x1d440fd8e94977f) (w 0xf742ab85db0bc2 0x18842c08bbf10e2 0x1f843d287e70ef2 0x14e444d88a11126)) (q (w 0x372c2988533089e 0x165a5dfc83f11ba 0x13743f187c10f32 0x130c0aa45979136) (w 0x363425684c706fa 0x62c39584d5171e 0x200440c8b8f80ba 0x2e3c3fd4801800e)))) (q (q (q (w 0x14e44008597116e 0x20fc5df84dd09ce 0x2c400382610ac2 0x165e0448c228a73) (w 0x20064d18e4f1a19 0x8542cb8d9f1dba 0xe4440083b0971f 0x137426a84d9095a)) (q (w 0x367c0038261171e 0x36140588539042a 0x2c643e8b5904c2 0x8bc1c345399e22) (w 0x14cc4508cf90716 0x23744e1868d0e86 0x9b44d2468d91ae 0x127c400c8ef0716))) (q (q (w 0x1a3426e84d509b2 0x6ec67289af061e 0x14e43098009170e 0x29ba29cc0b104c2) (w 0x98429c8f110c26 0x1132058c87d0162 0x143c5fd45398c22 0x34c42f08b190466)) (q (w 0x224c18e83210b02 0x3b24450868d1136 0x14cc3f087a510c6 0x1c64748ef91ba) (w 0x31aa5c7c0b1134b 0x239c4144bbf9e2a 0xb7c0aa882b105e 0xdac18783070596))))) (q (q (q (q (w 0xe5c13689930716 0x11242258267009a 0x2d8404984b1034e 0x14bc29a844f177e) (w 0x184c00388dd1b96 0x16d2417c8d70e86 0x113c1668dc70a66 0x99c10684b1034a)) (q (w 0x15641c5826d045e 0x1f8c3cc85950d0e 0x24c26f88d70e86 0x367e1908e4a8d0f) (w 0xdb437086d5010e 0x444b3875906de 0x48c4898e7115de 0x6ec343885b0eaa))) (q (q (w 0x2d841cb842b034e 0x137c27184d9177e 0x1b6c3a1882f09ba 0xe400387e711ae) (w 0x9840588613048a 0x14cc0504087971e 0x218c4028ec10a62 0x1f9c46e8dcb0db6)) (q (w 0x112457c85ec8143 0x86430983f90126 0x2e3c04385ed977e 0x21e00382610b16) (w 0xa74343cab91135 0x1c1c36e88630e56 0x3a62370c0b1107e 0x1a1c7608c510176)))) (q (q (q (w 0x1c1c36e87e70db6 0x2b40c5881c8d0f 0x224148805d1636 0x14c42998d07089e) (w 0x224c46e8dcb0142 0xc84338405d8ac2 0xdb43e285b50daa 0x2bbc1c6875906de)) (q (w 0x1f8c09188c71ce2 0x17426f84e31126 0x984370864710c6 0x21c202ec0870162) (w 0x28478585b59c7e 0x372c22787e70db6 0x197c5e085b48ce3 0x127449786a10e56))) (q (q (w 0x19c426e8aa109b2 0x20fc13087e70db6 0x2c4043805d10c6 0x19c61478e2e8b6b) (w 0x21c02e8ee30b69 0x1f6c6ee8bce80bb 0x21e0048aeb0586 0xc2c0f281030141)) (q (w 0x2c6c40e85611a0e 0x2374298853310c6 0x24346830f1126 0x40e058805d11c6) (w 0x1740818cb90011 0xe3c20c8a1e8207 0x18fa0f2ca95088a 0x399c0d28ce50522)))))))) (q (q (q (q (q (q (q (w 0xadc6318e410142 0x2c6c346881d061e 0x237429885331126 0xc8434745b590c6) (w 0x18fe3378cf90daa 0x40c13085b50011 0x20022dac0b100ba 0x3b341838741061e)) (q (w 0x2a8426c849f019e 0x2c400485b509ba 0x984081861300ba 0x2c407f80088163) (w 0x99202ec05d0206 0x2c6309828f0376 0x159202ec05d10f9 0x38d444d40ff9812))) (q (q (w 0xda414e88931142 0x14a4295848f00b2 0x23743f1852f0f82 0x40e02e86ab1e22) (w 0x8540298e5904cd 0x14a429584a70012 0x3fc1b588dd0a5e 0x1aac13081030c26)) (q (w 0x40e1308d8500ba 0x1f8c3cc87c11e0d 0x361408184dd0acb 0x2ccc4d2810384c2) (w 0x17446e852f0a52 0x13643418bc88b6b 0x228444d85811706 0x1374296848f1126)))) (q (q (q (w 0x226a370c7e30f32 0x224c4508ec913de 0x1e94370874187ae 0x3ab429646e18fc2) (w 0x35923aac4dd12de 0x237c227881d08be 0x14bc2a98c87072a 0x17cc29589e10096)) (q (w 0x18342738561195a 0x126c00483fb1662 0x13744b786e10eaa 0x40c41f858b0b6a) (w 0x323a22fc26100ba 0x14bc29385b58fb6 0x1f843d2874111ba 0x20fc02e845f0d4e))) (q (q (w 0x25bc647445f8206 0x40c02e845f09ba 0x1b86067830688bf 0x7f41c383211631) (w 0x17842ed866f067e 0x123c1eb8b830ca2 0x14bc20785290a56 0x16043a187c10f4a)) (q (w 0x1f8c3f088dd11c2 0x2284431889b11ae 0x2cca3a0c6211126 0x14bc294852b07f6) (w 0x11221fdc74111ba 0x24c59947419382 0x18fa3a0c6130e82 0xa443ac8e37044e))))) (q (q (q (q (w 0x1d044388d6508a6 0x149c2478b830976 0x1f34449889b0b02 0x89e207852f11ae) (w 0x8b4344863f1c75 0x2f542ed85e10b5a 0x113c207822707ae 0x23842c087cd0f4a)) (q (w 0x226c46b87e111ba 0xfec35388931142 0x40c22f86130c42 0x37c2081c26100ba) (w 0x242b282278d4e 0x184c08184dd12de 0x1742c5845f04c2 0x16043418b828207))) (q (q (w 0x22dc40c8815166e 0x139c3f187990ac2 0xf1c1e5810887f7 0x12ee5ac800888bf) (w 0x17408186a31471 0x18fe26e8a3a8acb 0x14bc02e810311ba 0xeec43e405d8aca)) (q (w 0x40e02e8f110256 0x2a821ddc8ef10f9 0x40c41f83bb0b6a 0x2372081c2610c42) (w 0x17409583bb99be 0x2409383ba8acb 0xeee550805d0aca 0x4ac66f8efb10f9)))) (q (q (q (w 0x43c1dd80cd0012 0x1ab469343bb80ba 0x40e13081030776 0x218c4c88ec917f5) (w 0x3b742278a748777 0x184c2cb856591c2 0x15409683bb107e 0x1c474f4683821e)) (q (w 0x2fec13681f704ce 0x218c36d89911326 0xeec41f86130fce 0x43c34180090252) (w 0x2d9476c46839cea 0x165c4f9819704da 0xfec1dd883f0c26 0x235c3a18aa1091e))) (q (q (w 0x1542b084dd021e 0x2426e896f025a 0x39d434184dd12de 0x40e02e82610206) (w 0x1aa44ee8cd91e21 0x162c08182610c1a 0x17b44d2819780ba 0x162c0818261000e)) (q (w 0x32c478868c87f7 0x21f402e83fb0012 0x17b43cd8aa08bdb 0x3a7a1fdc05d07f6) (w 0x67439182870f2a 0x8a416783210dca 0x264c5468387013e 0x1d6c4c88d6517f6)))))) (q (q (q (q (q (w 0x218c3a186db0a5e 0x235c3f388dd11c2 0x2405980cd0252 0x162c35389dd021e) (w 0x13744b78008850f 0xfec35389dd050e 0x1884081860d032e 0x40e2c5805d04c2)) (q (w 0x37220cbce5b0fed 0x29a46ad42878332 0x1ee4066800900aa 0x17416086a5148e) (w 0xc221fdc5890206 0x2a04054815701fa 0x20741b5829d0316 0x2c6c1a68a8f0142))) (q (q (w 0x224c764852f0a62 0x113c024804f10c6 0x2446e83bb0dba 0x43c38388e11ce2) (w 0x1741fd887d107e 0x21f434388628143 0x138c26f83fb107e 0x1c04340a18142)) (q (w 0x21e2c481030142 0x15940d28e851d65 0x15433885971872 0x21c309805d0012) (w 0xc1a043c2610206 0x3345e780a19bba 0x40c02e80870196 0x4b46a040878b12)))) (q (q (q (w 0x24042528a470012 0x40c2c480870d46 0x2b14130405d80ba 0x1760be810300ba) (w 0x152a043c5811b01 0x17445140a99316 0x184423a8dfc81fb 0x35cc3558b608207)) (q (w 0x2ca21ddc6b5000a 0xeea1fdcc5d09e6 0x2e4a2b2c1c50c3e 0x2e6c52045ed9a4a) (w 0x14fc2f6468387ea 0x136424d83a7072a 0x13cc1fd84d51476 0x157c43243fb98ba))) (q (q (w 0x13641d585ed8aba 0xfee62e83fb09e6 0x19fa343cd1f1741 0x28ec50a835309d6) (w 0x31721a9c3fb18ba 0x187c46c467f9446 0x2d2a344c1c5012a 0x288c26a84d90936)) (q (w 0x157c438468d98ba 0x1d062af88688e47 0x19423aac1791009 0x1ecc12888a10bb2) (w 0x1f5439085af0d5e 0x1e6e4f287cd0f7a 0x226c3cd827b1009 0x20fc451889f1126))))) (q (q (q (q (w 0x369c186830f053a 0x31342238a1300e2 0xfec33f846507d2 0x123c62e858906a6) (w 0xeac26c84dd144a 0x157c43643538aca 0xd4e1a987228acb 0x317451285230ead)) (q (w 0x157e2af880c8a47 0xd4e1a985230e45 0xeee0e286130775 0x169c3078d2f0615) (w 0xebc252858d0b56 0xd4c0e58af51652 0x12943ef868c86a7 0x1ed4129452398ba))) (q (q (w 0x157c26e89f90646 0x302c26c85af1992 0x15944cc8837034e 0x2d847658ae10e82) (w 0xfbc09a8b6b0c2e 0x1abc34681950fbe 0x1a9c1fd800518ba 0x157e1a985230b16)) (q (w 0x317430b813b1525 0x180e3018b7c8b4f 0x1d5e1838da106b2 0x1eca301c2130c05) (w 0x2df42fa8aa509ba 0xc341858359061e 0x93a3cdcc5d0d5e 0x13740fb868f119a)))) (q (q (q (w 0x69426c830f19aa 0x69c0e080230eae 0x16bc30182790f36 0x1d042b28999106e) (w 0xe4c0ca83ef0b4e 0x3174357855f0d1a 0xd4c29186a707f6 0x2d8410b8cc6832b)) (q (w 0x6540e286190d1a 0x148c2c586a7000a 0xd4c3538ac706a6 0xc246d882ca832b) (w 0x175469781a1033e 0x2df4715821c8abf 0x11f46c283bb0c8a 0xfbc2af85c30b82))) (q (q (w 0x185424d84f10d1a 0x2bd459483af19ee 0x1a9c29181950396 0x140018c5d06a6) (w 0x12745a5419587f6 0x317451184d509b2 0xeee2ae887486a7 0x2b9a291c55d10f9)) (q (w 0x23c2ae887902e6 0xc3c19d81ef137e 0x2654186830b0572 0x137460583fb032a) (w 0x317441f83ab09b2 0x21e477f880e82e7 0x328c21e81690aba 0x20fc0b9801f1426))))))) (q (q (q (q (q (q (w 0xeec1fd89950006 0xd4c2328a25032a 0x136426e8c5d1816 0x25465141738756) (w 0x289426c81730c3e 0x1451284ad0756 0x5ce0ca85ed18fe 0x820f7c00518c9)) (q (w 0x7bc2f64021800a 0x79630881e48777 0xd4c23b85ed0756 0x31740b9819507f6) (w 0x5cc56281950776 0xc220b9c1950776 0x186c32f85a91a5e 0x3adc76f43539906))) (q (q (w 0x12b41d781cb0006 0x65462e8b2909d6 0xeee0b98af5000a 0x183c2d5865b14d5) (w 0xebc27584ad0776 0x5cc0e58af51652 0x5ce62e8005032a 0x26320cac21506d1)) (q (w 0x31744fe80090a7e 0x12943518c5302e6 0xeee252817318d6 0x31741dd8c030b11) (w 0x14c22543bb894a 0x10f633a8a9c87f7 0x323a1ddc3bb0a45 0x5cc004455d8d92)))) (q (q (q (w 0x280467889fc8abf 0x10ee21d85248acb 0x19fa2b2c3e90ac9 0x31ac2b28c2f0a7e) (w 0x31742af84a712de 0x15722afc52302e6 0xeec0b9852b0266 0x15762af83f7000e)) (q (w 0x14f42afca010729 0x31742ae85658a7e 0x169e1f885248abb 0x1c8a2d4cb0b1725) (w 0x23c22aec5230aba 0x1f3400489e50196 0x2a9c2938797009e 0x1124222839709a2))) (q (q (w 0x2284511858107d2 0x1acc0b98c5d1136 0x13ac09d84dd0d4e 0x13c450688a318ba) (w 0xeec449889f18ba 0x99c41f45c18aba 0x4ec2e08b0a8bab 0x17b62e08c5d0aee)) (q (w 0x14f428d8a0b09a5 0x17042f68c5d0a7e 0x4ea2e0c7230aba 0x146c26a45ed9616) (w 0x33342d48b7f0aee 0x15741dd8c5d0b82 0x9b4133883a8777 0xeee1dd85228abb))))) (q (q (q (q (w 0x11aa244cb7f0911 0xeea2d4cc5d1462 0x97471b45c195f6 0x24065872b061a) (w 0x13443028be7009e 0x14fc2358449143e 0x13cc27887af0f26 0x184462e847102e6)) (q (w 0x170435386ab0776 0x147c04e839488d7 0x11ac4fb853f0a7a 0xeee2e083bb18ba) (w 0x148a235c1550325 0x94a1ddc7230776 0x2bcc004451f84f2 0x28ac37045c18b1a))) (q (q (w 0x29400484db052e 0x320c53e81c71daa 0x2f642e088f3161a 0x13c45118bcd07d2) (w 0x14c5de84f309ea 0x186c4a883a90896 0x5ce1dd817318ba 0x1c8a14bc4a713d1)) (q (w 0x169c529417382e6 0x317423887228b4f 0x126c09d45c182e6 0x2fcc2798ad30c07) (w 0x5cc62e86a70b1a 0x148c39183bb0b82 0x236402a85268b83 0x1c8c57283ba8c8b)))) (q (q (q (w 0x127456945c18b82 0x11941dd813b1446 0x170462e81730e46 0xeee5558e6482e7) (w 0x25da2e0caf114a5 0x214c451881d0552 0x149c08788a110c6 0x15ec0b486ab02e6)) (q (w 0x1acc224807118ba 0x365422284d10e46 0x13d427986b30e46 0x4ec62e465b98ba) (w 0x1c8c32d8c5d09d6 0x1c8c2f685768cb7 0x16a22f6cc5d0cb6 0x31722d4cc5d1b2a))) (q (q (w 0x9ec4ac465b9b2a 0x31340af88030df6 0x206c0048dd101da 0x57e0b98851113a) (w 0x3b462683191009 0x214c449881d0012 0x20fc0af889f1136 0x1c4027857b02d2)) (q (w 0x43c22284470c3e 0x30bc292852b09a2 0x2fcc27a81730cb6 0x16a462e8a9f0b1a) (w 0x1d6a0afc7230bda 0x1c8c0af8a4109a2 0x10ea0afcc5d0aee 0x57c2f684650cfe)))))) (q (q (q (q (q (w 0x57c301872318ba 0x288a0afc72318ba 0x30d450f417387d6 0x27dc278817312a2) (w 0x57c29141738c2e 0x1c8c6ca857682bf 0x1a8c252852518ba 0x365421d431982be)) (q (w 0x129429283190b82 0xc660af86a318ba 0xc640af8ef518b9 0x157c391415f8a46) (w 0x31740af853f0a7a 0xc6629f8a1082bf 0x10ee5118bf90729 0x2c020afc15f0a45))) (q (q (w 0x1a844c58ac1145a 0x148e6cb86d888cb 0x248a2afc1af1245 0x128452945a98542) (w 0x2232250c6a30726 0x222afc84d0abe 0x28cc2bb45c1979e 0x196e2538cee8bdb)) (q (w 0x190c1ea81eb0065 0xf5628c85768067 0x198a33fcc891149 0x1a3634d8a430dae) (w 0x210c3f88b571099 0x1b5e0f08d528d5f 0x1b865af85bf1ba6 0x2942391c4f30af9)))) (q (q (q (w 0x8546154741893a 0x1e5e20a84008eaf 0x28ca3cdc4c309a9 0x1d0423e47b39bae) (w 0xa632c80288f6b 0x39a3dec3151039 0x1f56082810b05ca 0x15723edc41f0bd1)) (q (w 0x242444f455d8d66 0x200613c889e8fbf 0x277a40cc15f11ad 0x215c42a885d0f1e) (w 0x20be35b889e9037 0x226c43889df10f9 0xff620b83fc906f 0xa6a452c7d113bd))) (q (q (w 0x21443848cd847a 0x287c594800891c7 0x12a42618551154a 0x15cc3598d0509aa) (w 0x21f47648e4491df 0x64a478c86310e2 0x20fc14582911d1a 0x190434d826d11e2)) (q (w 0x154426a8aa50caa 0x299c47787410b96 0x5a435286a10d66 0x1afc3e846558ae6) (w 0x57c44f8dbf106e 0x2e5c40548ef8d42 0x1fcc3c181910dfe 0x217c08b8e1914ca))))) (q (q (q (q (w 0x215c42a885d1042 0x14bc32a88ef1082 0x19560af86a50d42 0x36fc41b86bb0fa1) (w 0x57c350852f1146 0x1a845768d6c8fa3 0x23bc3e8886291df 0xc35285731a0a)) (q (w 0x64440e45738caa 0x1d8c40280ed0cab 0x20cc44f83dd1c32 0x214c44d887110fa) (w 0x218c0b486a10a5e 0x2d8a2b9c6a50ae6 0x2f3c26a80090cba 0x19744b083b08ec7))) (q (q (w 0x3ad426a84d9107e 0x36fc41b87830dfe 0x14bc3b1800310fa 0x15cc0b48d050d42) (w 0x1fb22b9c6a510c6 0x20da32ec17902de 0x21c443e8dbf0f1e 0x113c350852f1136)) (q (w 0x130c26983970afa 0x206a3b1c57319fa 0x1d8c42b8821022e 0x113c26184d3072e) (w 0x14bc2b9857d19fa 0x20122b9c6a50d42 0x1d8e0b4818f149e 0x10d43c7c0791009)))) (q (q (q (w 0x1d8c2be844f08f2 0x48c28a877f0eda 0x21c443e889f07ba 0x123c3eb47639136) (w 0x299c6558c1a8eff 0x1d8c3e8c54708fa 0x151c35086b30a5e 0x1a94431815f0ae6)) (q (w 0x251c58a8ce88ae7 0x1d8e0af83dd0ece 0xf7403c8e971215 0x226c438887d100a) (w 0x15cc350852f1112 0x5f443347ed82be 0x152c14887d89037 0x15ac261883f089e))) (q (q (w 0x1bfc3c584d51c7e 0x5f455e8783128e 0x226c438887d07ba 0x14bc3f68d3d1112) (w 0x57c2b986a10d66 0x57c3b18ab48fdb 0x21f444f845502fa 0x34f4444889b10e2)) (q (w 0x1fb42b986a10a5e 0xe222b9c6a510c6 0x20cc45183710d76 0x48c4ef87830e96) (w 0x306c43e889b04da 0x15bc27984f11362 0x21c435988890a5e 0x277a2b7c6a10ae6)))))))))) (q (q (q (q (q (q (w 0xc8c6df83870ef6 0x207460d86bf1322 0x13cc297889f1146 0x226c43e84f109ea) (w 0x21c444486a10ae6 0x306c772456f8ade 0x222427884f5103a 0x252a278c5730ade)) (q (w 0x15be0af83dd0246 0x20723b1c16f1049 0xc7c451877b89f6 0xd0c2ef8b190642) (w 0x251c3d1838b106e 0x1e2c1b7836d0e96 0x13742b4896b0f22 0xf740be815f1136))) (q (q (w 0x9b4438889b10fa 0x1acc29786211362 0x152c20e84070d42 0x1b042b984c90ac2) (w 0x11542b3478389e2 0x226c43e889f07ba 0x14bc360878310e2 0x13c42b984dd0d42)) (q (w 0x13c6352886302be 0x159e26a848f15a1 0x161c211898b0aa1 0x184c41f45739656) (w 0x15ba3f6c6b50f07 0x226c4c887ed03fe 0x13c4438887d0a5e 0x24322b7c4f1158e)))) (q (q (q (w 0x21f4764880504ee 0x20fc0b4818f1992 0x1f4423e86130afa 0x22ca3e8c547067a) (w 0x20860af8de301da 0x15bc2788ac70fa1 0x1f4627886b48adf 0x20961c783910a95)) (q (w 0x1f42459c6771561 0x1dfc26a47d18c1a 0x23c644d887111df 0x15bc69e887d0a5e) (w 0x349a2b7c4f1158e 0x6bc38e490b89e2 0x108c054471d82be 0x1f62054cb2b0b0e))) (q (q (w 0x229444047d9883a 0x22e2452c15f10ce 0x2a6a486c41d0846 0xa143fe492f8b96) (w 0x25ae076881e92b3 0x2af24bbcb1d1835 0x23ae0af817d11d6 0x21f429785671065)) (q (w 0x57c2b7889f0d7e 0x63c2ad88048acf 0x156a4cac6bf02d2 0x15f423c880502f2) (w 0x21c42b38547132a 0x15bc44f86bf10fa 0x11542478aa28ab7 0x14bc2ad888909aa))))) (q (q (q (q (w 0x227c35f887110fa 0x22222adc15f0ade 0x57c46f45678fba 0x1f762788a6a8adf) (w 0x2656432845510f1 0x237446d8177102d 0x231c4fa499982be 0xe1c3a1874515d2)) (q (w 0x264435d832302fe 0x36fc419887d0a5e 0x362c451881d02be 0x137427884f309ea) (w 0x1dfc560417f8ab6 0x227a3a2c89b0b12 0x22244388a6b11b6 0x34f443e88710e8a))) (q (q (w 0x236c45c889e8eff 0x13c4297877f0152 0x2224454887109ba 0x13242a58423104a) (w 0x20723bfc17f0ab6 0x14bc3bf84fb1522 0x156c0bf888909ba 0x6442be417f82be)) (q (w 0xe9c51e455b88fe 0x22e618e86cc8eff 0xe2a4d2c1230695 0x57c4c949bf93aa) (w 0x201e4b588069327 0x2d124b5c6bb1145 0x228a4e0c7b90582 0x57c44f88531d0e)))) (q (q (q (w 0x3ad24f4c16913cb 0x21c4419889b0efa 0x20fa4f7c1690efb 0x13c429789630efa) (w 0x1f5c415477d9dda 0x25d428981171046 0x27d6247815f0fc2 0x25ac3be85891582)) (q (w 0x13523bec52f09e2 0x1df427a896b13ea 0x20ca3bec52f0a9a 0x130c56649f582de) (w 0x1df62a6877d13fb 0x28364868a2316e5 0x23a2509c17f10c5 0x293250ac9c9142e))) (q (q (w 0x27042f28a37021e 0x25ac29789e914de 0x108c20b8971107e 0x13540af848f0aa2) (w 0x27f45098a0d0ae2 0x15343be84f10ae6 0x15344fe8cfd1a0a 0x28dc739872a8ae3)) (q (w 0x29bc16089c10bca 0x25c441f8a0d13ca 0x154421184171426 0x1df4278857313fa) (w 0x15c23becd050a9a 0x15343be8eed09ea 0x299444d457190fa 0x21f23bec8711066)))))) (q (q (q (w 0x14bc693883f13de 0x13cc3a08cfd09e2 0x23c24f4c5710a9a 0x35b24f7c89f0d7e) (w 0x13cc4f74a0d9ce6 0x15342b8852f10fa 0x13c456389e993d2 0x1fec0d787f093df)) (q (w 0x86c09b87e49457 0x17c40bf84f110c6 0x1b6433b86590cae 0x28b42a8842313de) (w 0x15cc52889fd0952 0x15342b884f313d2 0x2d322a6c4f11a0a 0x67c7694571857a))) (q (q (w 0x15c41b245738c1e 0x24743f4457186ce 0x27be0e589c893d3 0x361c5ce80551e1d) (w 0x28c60be885893fb 0x21c251cc7d71101 0x14bc4b587458e8a 0x13c43ee85891316)) (w 0x148f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(16,133055537864839),(20,75264598447100660375011507),(25,40047821160975727666214591715507044486),(34,12175256455500821782571),(46,614087779472288341232139903070),(49,71334740861516989502693515),(67,109412029908202684592807978),(70,6494042137350181625991),(77,113261375783055),(78,132505044336841),(80,74962366951659658565574834),(84,619043470557241895489472512206),(88,1085468127255675049),(97,127242468005662085500534803),(98,544757697290793403921059741836),(109,7859258829188887683219),(113,4949432886693967323635782427803794),(121,14462490561363849658374),(126,74961887142613322904117342),(127,75564800543959785588080774),(129,1085487920612253835),(137,224852074258438),(146,27203745788116975902408719),(154,102265051635847),(156,119859250954395),(157,123709286916303),(175,95),(181,1008892084880678937),(185,74962293205220159091507407),(189,4722803380417313587217),(191,1094496220117319739),(192,4868288383326301830103629191413848),(193,11806492700365230940177),(196,123155772473377),(202,9224214307853374275723),(203,8043708236831950323793),(206,222104838832168),(213,31131758528153741401669642),(219,10847144907794660253719),(231,1966209),(242,614091105900292572028834799814),(247,133055538389127),(249,11437765008663691845682),(252,11142099159290017587238),(258,17531121683048928624328710),(275,8781708649257690849419),(304,614090803521052000414520320094),(323,4543804506497413293108400376414352),(331,120960977428627),(332,594274089419844137426158207116),(335,17833685210871661313736710),(339,136355885252797),(347,101167352160403),(355,68010121106633110146613403),(363,7626502960197297506168624367894600),(396,123709890978002),(410,1116994424628740273),(411,136351858475160),(412,4722789852024097996817),(425,4929219814729685815597292544516262),(454,220457719136328),(465,1121523315976560841),(466,9224412488779315757194),(477,1071983720075288745),(490,8302021240249109840075),(495,27506161805062804009533446),(497,1558304301049856011),(505,927843788289327131),(509,8781587041621317828747),(510,1053963823470985419),(511,71032730812578761746538634),(513,71939720325195463675461770),(541,8966131050149752463564),(542,75264598469620858474897608),(559,905332938857717908),(562,614091710584599346372012646600),(565,544750442739634438176733528204),(566,1085496166949920910),(567,116562259992721),(572,123709286916241),(574,132506252378321),(576,132505379938449),(579,1008923428546789520),(580,75264561576121164908560528),(581,12322934001327489499150),(584,856689267197407851383156326406),(588,1801502528748806162),(592,8966171583096624423118),(600,1071971074416402571),(605,614091710215434752724690944134),(613,136355885498585),(615,465519862336850895076083253388),(628,4427619444241717592088),(632,1130537111965614286),(636,14564294809),(638,1121528813467697312),(639,1085491220019675289),(640,136903761952921),(644,1121529363693281496),(648,2596388618048186549767876863672352),(655,1360149213027287054),(657,75264561576132710787383496),(667,1837521980522823709),(668,1085481323207377038),(673,121510733349021),(674,15772475611),(678,1094496220117319836),(679,106389641527148872540094481),(682,1058466322848465038),(683,12987052816778052313120),(684,6510051384),(685,1013428676904296593),(686,9261346482380917030961),(687,767595368392434643754484645935),(690,123709890977999),(691,8264717867902898503759),(694,7140022261010161706786314215211040),(695,576514084792041504),(696,75566829690313692289499290),(697,1085496168560328873),(705,8195009592078595304595239553302568),(715,1085463728873414795),(716,9187528014429362528439),(720,127008828440743),(723,75566497793053148128592011),(724,11437526324480443850790),(730,73148498539320759702372486),(736,133605159420038),(739,9187550532425552830630),(742,1085495617529675945),(746,1071953479747092526),(758,1013430327178821832),(765,4021867640762111950892),(769,1013430326843285711),(773,619042563973584676605262274730),(787,316949224232501754411876810784),(792,75264524678133266622603473),(797,9187564047075276095689),(798,8892402628897749311664),(799,16309248089),(802,323987697690282520023048404599917402964110),(810,123705863839768),(813,75566497788542397917061258),(814,10470162465),(816,9224493566767822160057),(824,8892402600856377434251),(825,112443752355270242096021554),(828,1121515068766748853),(831,8966158071747785162956),(833,75566534682031098179403930),(835,1117026313418793143),(836,70729798237272470224715911),(838,619045284278066755054710735000),(855,111230030769542853118722102),(856,28455207006),(865,213856219643910),(866,39549218670828435062730467063766638614),(867,216055242899462),(868,16778911919),(869,218254266155014),(870,213308745809960),(871,34456525915544702910005266),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,9187564047075141558439),(876,9187577558973267247304),(877,3514655),(878,3547451),(879,1914089222441615402),(880,616566986126455306714852278446),(881,23575750664013640577925126),(882,216057524879400),(885,133603012305077),(887,3514649),(888,3547417),(889,1071953479478657070),(890,3023135),(894,136905573728409),(895,3547423),(896,32038452888361113923944458),(897,220455571390504),(898,216059672625224),(899,28992077918),(900,3187043),(901,15973703867),(902,3186983),(905,3186987),(908,6146189136449948512980054327951374),(909,589330793994185918694691504315),(910,4722830383870988599310),(912,3547439),(913,136904298856608),(914,3186995),(917,1035928531555958918),(918,4722789852024635015190),(919,3099395317538511470598),(921,3547447),(922,3383611),(923,3416379),(925,13872496542762679066649),(926,2250764014361208225820),(927,3350845),(928,136905506955477),(930,41543405507569916382108529245459021915),(931,38689795660247137419395104),(933,3547457),(934,3187015),(935,16040878255),(936,218258695880776),(937,3318091),(938,1179681),(939,569514986882342018429739950214),(940,224306009833544),(941,1058466873409683663),(944,3187019),(945,119857237147681),(947,3383631),(950,3481935),(951,3514703),(954,1085498367919333575),(956,3514721),(957,16711884824),(958,12766200854579981811803),(959,112163676168327),(960,3514715),(961,16175194158),(962,3431499767861029175324),(964,68010231737543660301041803),(966,13577312604388730871887),(967,9664323599),(969,614091106047884545614090428616),(970,222654258888719),(971,1053957225595887754),(972,3449191),(973,14832828629),(977,3383659),(978,3416427),(979,3481963),(983,614091106047884545614090436808),(985,1094498419342008529),(986,1121529914053107921),(987,1071960626908471438),(988,1099011914909311159),(990,10201014327),(991,3416435),(992,3449203),(997,11806492700365767835677),(999,1008908577555570715),(1000,8966203116540487483598),(1002,65289816399338940839116936),(1003,4722848418613416312911),(1004,1085498366912733360),(1005,75566645434563580439142602),(1006,8966203114341464228046),(1007,1441283825912373280),(1008,27918336094),(1009,28186771550),(1010,9224214308953087246490),(1011,28723642462),(1012,75566497644411818020651146),(1014,16779190318),(1015,95667176218673),(1024,16106528815),(1027,819740904289173527),(1036,3383424),(1037,123159127375905),(1040,4722636729086004903961),(1042,123160135155913),(1047,16107184249),(1050,72544330885527006025695386),(1051,12766200861180407021594),(1052,1080966175620202523),(1053,131953073455153),(1054,9150639005139001606187),(1095,69520097640890996618215539),(1099,38688541083473598684069905),(1106,579423645832091459789945266202),(1107,134706483626163),(1108,14832836817),(1109,1071970524325290126),(1110,1360113478899417105),(1111,3383583),(1112,2629919),(1113,9187573055923462799541),(1114,9150621011627119288416),(1115,9150621011629736509529),(1116,1747463179698798632),(1117,1292603465826435104),(1118,1288079525166710806),(1119,1058459725644046478),(1120,932357836364963985),(1121,316941061880101354785183309838),(1122,1288082823433101326),(1123,3449209),(1124,3088705),(1125,3383599),(1126,1080961228623446157),(1127,12987084341976047943712),(1128,193520556769360),(1129,1058466873409659027),(1130,38689205292379183065022486),(1131,27717009502),(1132,71939720181062681064751242),(1133,508960090381549647),(1134,4722803383716721393696),(1135,4722803383716721328160),(1136,4722803383716452892704),(1137,13824811023),(1138,3481959),(1139,38689869460746878073749542),(1140,8966153550553756844166),(1141,38689205310399632110075963),(1142,38687840053155602192662542),(1143,7969569959424876568655),(1144,8634049117273870532699),(1145,74962256325246109491986630),(1146,133605428519114),(1147,15503843470),(1148,8781627576767011668110),(1149,2547999),(1150,38690090848697360352673840),(1151,954876934080757899),(1152,1126033512673271955),(1153,1058448728514674830),(1154,4021867631414115401768),(1155,11142297321521979711530),(1156,1441214006924009504),(1157,8966203108843704664239),(1158,74962293205222907937661128),(1159,1080949679992578107),(1160,792347517355773034457127649312),(1161,1288079525166710798),(1162,11142315338119512449038),(1163,15033565217),(1164,911162559004888571988586995760),(1165,1020099166546597750554042433568),(1166,1094477525801844870),(1167,981898531575742554),(1168,34456489031063754745643026),(1169,1396182408629731366),(1170,34456525915544701768908806),(1171,136355885252793),(1172,1130536013192077488),(1173,1712329),(1174,8892402616801443791046),(1175,1121528812863414441),(1176,38689574254271261716135983),(1177,2629947),(1178,1044962122311065775),(1179,136904768422041),(1180,15973834971),(1181,2892097),(1182,29319919527915765025341469),(1183,4722848418062922276878),(1184,1085491219751575712),(1185,3449143),(1186,120407060603014),(1187,3383643),(1188,2892123),(1189,232760536037143348928926007322),(1190,102814874558598),(1191,1013431426891784399),(1192,127007553347786),(1193,123709823385753),(1194,576512431497625622),(1195,3481903),(1196,1053921485226065969),(1197,3383607),(1198,2629943),(1199,38689426680315922522431502),(1200,127005875388591),(1201,16779108527),(1202,1117015865104793657),(1203,213310893555784),(1204,2892079),(1205,2031745),(1206,842269349062525062),(1207,14698610835),(1208,1062978718233223343),(1209,2892111),(1210,3416411),(1211,1040455223813537949),(1212,136904835915888),(1213,1071971074416648334),(1214,123709084794958),(1215,2744607),(1216,2951834874649145196561),(1217,136355549806721),(1218,16644833409),(1219,8966176068551893532811),(1220,71938761044959085263454342),(1221,1126033512673812693),(1222,9224362949183415115915),(1223,1040432130981970062),(1224,10469482555),(1225,70372771102752),(1226,8855419053355559501905),(1227,13208413754460270542886),(1228,72541157563590242978168911),(1229,8634085096041432768608),(1230,116560246309013),(1231,1008926173768187931),(1232,8781492448984833335435),(1233,932347939015483531),(1234,1414180314800414770),(1235,14497259667),(1236,14295441555),(1237,614091106047884545611942690984),(1238,576512431497592846),(1239,102816686727315),(1240,8892402621749917253808),(1241,594283158208368342341235376270),(1242,3481969),(1243,8855495627750747005067),(1244,1080987070167130256),(1245,1071971074416164999),(1246,833263249520951440),(1247,96723215973969597569564704),(1248,9150679559528431182007),(1249,4722911475605470642232),(1250,1126002723596443802),(1251,1855553419247812640),(1252,133603213631654),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,113643749955256794804297784),(1256,13208332681418425950255),(1257,11142315338119445266446),(1258,136351656902713),(1259,38687840102695747849551898),(1260,164378196393990),(1261,132505379938511),(1262,9224444022773874122891),(1263,12765628834750780792858),(1264,9224444022773874024587),(1265,11806461172968749006865),(1266,1117024661197414432),(1267,1126020316923388051),(1268,619043470520150221466161463430),(1269,1071952929991499918),(1270,11585073225236054728730),(1271,1094501715594895495),(1272,55012618834602977764950150),(1273,8781442908838840983698),(1274,1277985),(1275,1085491220020134095),(1276,131951059410991),(1277,1126002723125551131),(1278,75566829690313692826280070),(1279,116562125750425),(1280,15101190345),(1281,123708951331019),(1282,133605361270938),(1283,127007486197902),(1284,1013430876599091399),(1285,116562125750471),(1286,69521278381148097542848667),(1287,14094229639),(1288,14832779468),(1289,1094496220117319866),(1290,8966153566496943956142),(1291,14496882823),(1292,1720521),(1293,1080963428250878096),(1294,123709555318944),(1295,74962293218737005958660296),(1296,13288824979),(1297,15101272268),(1298,14094557319),(1299,136904298930380),(1300,72544330885527008173482131),(1301,8486322008206566809616),(1302,121510196502728),(1303,1121529363693240532),(1304,123157785034785),(1305,123709890977992),(1306,8080610766820489085070),(1307,1094477526070542490),(1308,579423642954255266904088920143),(1309,16309248216),(1310,13691830425),(1311,1126033512673747122),(1312,1058466322915647686),(1313,136905573990569),(1314,1126020317460406426),(1315,614091710621474812423803879515),(1316,124807925784691),(1317,56826413423925238221193362),(1318,4722789871818260496410),(1320,16711950546),(1322,28411823044005510519136270),(1323,8855450584058294812829),(1324,130307833176236),(1325,7505387856700126030729720984199195),(1326,109412682498185),(1327,9187564047074940551344),(1328,1013429227197423769),(1329,7626978365444732941555844298047513),(1331,8892402628897749573840),(1333,16779190503),(1334,10551960980964577091606),(1335,16309403835),(1336,15503868111),(1337,932341341543014542),(1338,1071971074416271499),(1339,316941969902793790644325449754),(1340,1058449279075877039),(1341,61057026490673648194666635),(1342,1085494518957400233),(1343,13577348635934797389872),(1345,16309403883),(1346,16309379279),(1347,16779141327),(1348,9187577559523492823249),(1349,8966176068551625236614),(1350,4722789854223926706202),(1351,4722789853673566847002),(1352,436900847076179993),(1353,1071971074416656519),(1355,15772475579),(1356,1950088878576943126),(1358,9187577558973267321032),(1359,136904298954960),(1360,1720409),(1362,130307229155533),(1363,13208413754460270772294),(1364,16309379303),(1366,9224493566767821938869),(1367,8781690634858376061063),(1368,1121530463808970968),(1369,8855495625552529318092),(1371,75567051298961999604932786),(1372,11585037213481465954351),(1373,1080992019110232231),(1374,1558296054712582203),(1375,9224430503728185491661),(1376,9224489063168194805970),(1377,7464226349789387355817909219360840),(1378,16309428459),(1379,16779190507),(1380,1121530461929537689),(1381,986403780672577675),(1383,619041959436878880848242917580),(1386,1121528814205984976),(1387,1288072926284955665),(1388,11806425144171730042905),(1389,1126026915671113938),(1390,8892402628897749467340),(1391,9187573055923462799573),(1392,123708816728209),(1393,544987235649716256),(1397,133603012305043),(1402,15503868039),(1403,9187573055923462873301),(1405,16779190479),(1406,9224457533571481575594),(1407,74962182403131582148640877),(1408,75566719235055623102767306),(1409,1769555),(1410,133055739748507),(1411,1666466560019808338),(1412,33853797224871843798024232),(1414,132506252443808),(1415,130304208887976),(1416,13288284243),(1417,14496194631),(1419,827042477460491789297842208840),(1420,4132561606655254822952),(1422,15503917257),(1423,8892402627248079315142),(1424,132506655146185),(1425,15973834939),(1426,1121527164602958025),(1427,1071983720075288711),(1428,15503917191),(1430,9224489063168194846930),(1431,12322848430735546228806),(1432,1085496717980950733),(1434,1769543),(1436,1630361895557636173),(1437,36271648864101102147436584),(1438,133606837903579),(1439,97021019827457707991564320),(1440,65289816507440175504367752),(1441,74962256325246109491724454),(1443,75566792792319196128297106),(1444,14497161351),(1447,1855553418979311648),(1448,1085491220020101280),(1449,1085496168560730313),(1450,1666466566462398514),(1453,16175161563),(1454,13651113095329265180691),(1456,1089973376687325330),(1459,1121528814004502732),(1460,16711885004),(1462,130306356682952),(1463,9187568552323835470040),(1464,1121529364297220297),(1466,8892389116998885998797),(1467,1121523315305275545),(1468,1094495670428213395),(1469,75566792796825545340256426),(1470,9224462037722743783594),(1471,136905439715529),(1472,17531343052985563827470346),(1474,7464516063426319077055730043969607),(1475,102816619479187),(1476,1612416766616059942),(1477,108208048433055081739894822),(1478,1121523315305275561),(1480,136904298832075),(1481,75264561576132710451806408),(1482,1085496168560664777),(1484,1126030213669077197),(1485,9224358440085692678298),(1486,9224466514930870706330),(1487,1121529911972421813),(1488,133603213639863),(1489,1121529913650503881),(1490,75264524673638461141811372),(1491,127558852821199),(1492,1058466323519676623),(1493,1058462474557808840),(1494,619041052373507220360624717962),(1495,13208386729564038815814),(1496,33851841631294956146851856),(1497,14497210503),(1498,9187564044322335940742),(1499,112443752355270242096283730),(1500,1121530462131069129),(1501,16040452174),(1502,15503917263),(1503,8929260079450311245958),(1505,179775788908616),(1506,224857711607857),(1507,13208413748962376736809),(1509,819750800968704143),(1510,121510599155912),(1511,16309223571),(1512,1126036812349587669),(1513,1094495119531794579),(1514,8892402628897749467339),(1515,1121528813870244045),(1517,9187564044874642219212),(1518,8892402627796627038377),(1519,1130537113307701449),(1520,17531416866987303042629638),(1521,1094478076094660755),(1522,886437913989574825051809439842),(1523,8117553796213210562703),(1524,13355924648406880313355),(1525,8781690634858376126599),(1526,8781695141206782566535),(1527,1089990971155439762),(1528,127007485812883),(1529,1117024664487215311),(1530,1121523315305160857),(1531,123709018439840),(1533,4722789854223926640666),(1534,72846562326917117336223944),(1535,134706416525492),(1536,1121523863249158325),(1538,7626800096939074717809861051875424),(1539,32038674276311596202786826),(1541,15101116569),(1542,9224358438982959390863),(1543,10551960991960700026902),(1544,9224430485583491883162),(1545,130855776403591),(1546,9150404769024406110233),(1547,224854087524358),(1548,213308745850927),(1549,123709890822301),(1550,1013428677374443677),(1551,11806492700365566509081),(1552,1126002723327918234),(1553,1085463728873414798),(1554,1058449279075868826),(1555,8892402596458196713614),(1556,8781582535272575656075),(1557,69520872399639044158505094),(1558,8781546491630270398599),(1560,9187564045425740357849),(1561,8781695141208057569449),(1563,589330188904001239532652576906),(1565,8117409665079062012051),(1566,3506273),(1567,1049465169229701263),(1568,932325396946477190),(1569,1121529913046163637),(1570,1040428282691272873),(1571,1126003273486385299),(1572,1288079523354746894),(1573,1008925625757204537),(1574,936862535503716487),(1575,1071971074416189575),(1576,4722789871266356789270),(1577,1094498968963309715),(1578,1896072624640639014),(1579,71939166918371302432096395),(1580,113811198722191),(1581,1121523865061097589),(1583,14496981139),(1584,103915862761628),(1587,136901480038553),(1588,126457931743375),(1589,126457931743366),(1590,1035948324644085894),(1591,133605831172274),(1592,16711803081),(1593,18438037404183536125165574),(1594,8966135553747634798738),(1595,75566792792319196463841419),(1596,127005942538415),(1597,12483526717),(1598,71939609680754869359984774),(1599,14295883911),(1600,131957301944492),(1601,127008761307302),(1602,100617260753031),(1603,75566645362495540570570894),(1605,8523413689381267292294),(1606,1666447868322136114),(1608,138001998373010),(1609,1360149213027319846),(1610,8855274904080005603375),(1611,936862535235256395),(1612,15772278971),(1613,594283158208386356740013293710),(1614,1878064824006098994),(1615,4722789847626051567654),(1616,11437499272096421175334),(1617,1071976022487457934),(1618,8781587041621451587723),(1619,1071984270166843558),(1620,15638134985),(1621,1908937),(1623,9224489063168194584754),(1624,73148498426729119146459279),(1625,729159),(1626,1071983720074961031),(1627,14832804050),(1629,1360182748199043086),(1630,8486511180284925698087),(1631,9187564047074940698790),(1632,8302030247448095752349),(1633,71333560143779537324466315),(1634,1121517817747382456),(1635,9224444022773874532522),(1636,113259361722383),(1637,1085464278964977830),(1639,8892402628897749205164),(1640,576504186167099414),(1641,136351858450599),(1642,1126002723596443818),(1643,75566645218362758362513550),(1644,15772115119),(1645,55919534564749182701256838),(1646,1080977169931051089),(1648,1099011915781652655),(1649,9150566928848098377817),(1651,8892402627797768110256),(1652,12322906976431257542726),(1653,6774904225824438227951665614864398),(1654,1094501167113855110),(1655,75566497788544600430035082),(1657,136901614297260),(1658,9224214311701463761050),(1661,16175194339),(1662,8302016736649549185180),(1663,8486321992267675230262),(1664,995390085313699978),(1665,75566645434563579969233071),(1667,123159933321309),(1668,8781690634856295686279),(1669,1130531065322496166),(1670,1085466478122492072),(1671,132503232192687),(1672,1085496714558021774),(1673,8781713157805858963626),(1674,9187577558973266985127),(1675,75264561576132708304060583),(1676,9224430503728185057419),(1677,12987016787981905813536),(1678,71939720181063231424790694),(1679,9150679559526753444023),(1680,1121528814205984944),(1681,914332989407846546),(1682,1085491220020134100),(1683,16779190447),(1684,10551947470166701637649),(1685,599232500292505204447992463560),(1686,1117024664621359272),(1687,131957033476281),(1688,13355929156955920621615),(1689,9187550532427431927977),(1690,981896331680506002),(1691,1058466322915647630),(1692,1013423729169260689),(1693,1085495067505451184),(1694,1835137),(1695,436900844592824345),(1697,134704335896755),(1698,128648968003659),(1699,134704671441075),(1700,1103483076057931942),(1701,1071953480082833547),(1702,7969822195093433688199),(1703,1085491218744606873),(1704,1071984816164249742),(1705,9187564047075141615785),(1706,123709890978009),(1707,1116992772810154000),(1708,15033663521),(1709,9224489063168194543794),(1710,8929061901823173083271),(1711,13208386729564038815782),(1712,75566645434559732013809806),(1713,128106460790951),(1715,7600761199081552486428),(1716,71939831077705953421156518),(1717,8707921672962852642986),(1719,8781442908837834277003),(1720,136354877808745),(1721,16309403867),(1722,8855450582408893153424),(1723,16322417233370934451429382),(1724,1121530463808970936),(1725,8265069165717538734161),(1726,932341339932188806),(1727,136904768413877),(1728,13355924648408021327914),(1729,927826745054322822),(1730,16175161531),(1731,1094478076094898346),(1732,9187564047074537840816),(1733,123709890961565),(1734,842273747646120104),(1735,134706416476340),(1736,18438258805648117498970122),(1737,16779141295),(1738,1013430327245922507),(1740,13872496542763753201720),(1741,1841985993033531402),(1742,75564763632450092364177562),(1743,11806492734449621663761),(1744,6899911046515666509959),(1745,34155733450810477590773809),(1746,8781713157805590405290),(1748,9224430507025579237546),(1750,75566719235055623102406826),(1751,1126020317459988555),(1752,1040434330609311916),(1753,71939166783244619765596315),(1754,9187582063672540201140),(1755,1121529363692978356),(1756,11437499272096421175318),(1757,4722776353871411855374),(1758,8486430115490425069607),(1759,119857236893723),(1760,86446239585475346231984142),(1761,8486484121854260568154),(1762,8265123242997524987979),(1763,4464548966684787605536),(1765,4464548966684519170080),(1766,8486186851289478258711),(1767,32342123247851515010088977),(1768,9150620988537844391975),(1770,16309248154),(1772,6125438744705404038538038238920710),(1773,8966176069101918019757),(1775,1360181098931675174),(1776,11806492730052850343968),(1777,1441222253529718809),(1778,1008919572671488015),(1779,747786514375139103323181146126),(1780,16644964481),(1781,1099011913835569335),(1782,9187564047073665196177),(1783,1950125162796302374),(1785,6125540256393235927987932551790632),(1786,614090803816416128956676489358),(1787,1914089222441812010),(1788,8781582520977380950155),(1789,8781708645408662216839),(1791,1094477526070321287),(1792,213858971246598),(1793,1121530462734844057),(1794,616566986126455307264943587499),(1795,8892402629996791070865),(1796,1013428677307007121),(1797,1013428674152865937),(1798,123705595469969),(1799,1071953480082833423),(1800,792729753094307879),(1801,213858702778378),(1802,1013430876934668495),(1803,162181455118376),(1805,123709823328401),(1806,891425031574052344718489354278),(1807,2176950012070290743302),(1808,9187564039926302974112),(1809,1121520016233332893),(1810,7504788693721075031186426613301288),(1811,8892402627797768069296),(1812,619041959399944856455148552331),(1813,9224444022772263690413),(1814,75264524673627467636146349),(1816,11585037196439035723823),(1817,75264561576132708304052391),(1820,1639371844329496620),(1822,1010267275345448851108805279782),(1823,10551947481162623344672),(1824,101167352111273),(1825,1121520017038999712),(1827,1116992773615460380),(1828,130845172359183),(1830,11806492698165737947153),(1832,8781708637711678005421),(1833,1747427995192492072),(1834,1121528813870096557),(1835,932341341542989959),(1838,8781438404139701903502),(1839,8781492448434943303822),(1840,8781474434036165386382),(1841,508958438966288416),(1844,12282282041),(1845,792372905794109098559562579982),(1846,1121528813870317752),(1847,1932094270068727822),(1848,38689205319406831163146266),(1849,119857237680263),(1851,119859250946183),(1852,8707655931444491026493),(1853,66498483964537087903039633),(1854,1121528812863561912),(1855,3948013091778682159121),(1856,136905372278937),(1857,1058473471284396167),(1858,133602945179801),(1859,4464621024276342235168),(1860,38689869402176441069002778),(1861,1121529912375025817),(1863,103916399558813),(1864,1117005969499996217),(1865,136901614207129),(1869,98967926169768),(1870,108203104088588605979025455),(1872,127008291545275),(1873,5801308950768048714567620959264800),(1874,8855491099955487432747),(1875,1288131754116513806),(1876,927843781712404495),(1877,614090803520804295285907587128),(1879,85772108308513),(1880,38689795628729638756933664),(1884,133606166716623),(1885,510087516992149416944947429398),(1886,2596448045215476163393457832525856),(1887,1035943376842064055),(1888,1288149352677900302),(1889,14631256091),(1890,9664061455),(1891,8117553796212875042955),(1892,128655343083563),(1894,1089987120784138406),(1895,708167596529302794111547605014),(1896,38690090848697360352739384),(1899,981886983817609243),(1901,1035937327380496551),(1904,594281947880267333963476230187),(1905,16309379247),(1907,1080949682677350433),(1908,842273747645841542),(1909,74962256293718160435437736),(1910,10470228001),(1911,1837511533753065478),(1912,128650578813027),(1913,584378731421040985658298343599),(1915,15772377263),(1916,1414163272303001629),(1918,133606166618259),(1920,1076481271919100058),(1921,10201538617),(1922,8486344547653704114310),(1924,13208904651218371526694),(1925,1058460275534078091),(1926,932356186829086862),(1928,8486344547653704040582),(1929,11544100917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561499,get4 s2561499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c0a388a706c9 0x11f42e48941058e 0xb1e2a484f31836 0x7ca2a4c2c1156d) (w 0x19a44a18c4b053a 0x28e424787e309aa 0x57c2c4887f108e 0x237426e88f09473)) (q (w 0x34f44388a3902be 0x291c50982c70a5e 0x1f742c4898b0a9a 0x28e2527c90b09e2) (w 0x14bc527881b02fa 0x284c1638d3d1216 0x16244c5854d148e 0x2852163c4f10fba))) (q (q (w 0x284c16382c1156e 0x1f742c48a471216 0x25da163c87d09e2 0x167426c47dd9b16) (w 0x23722cec4f10d6a 0x167426e888902fa 0x15343ee896b0a5e 0x3324476459d82be)) (q (w 0x23b622a88949037 0x22240be88df0fae 0x123c0af896b10e2 0x1f742ce898b1582) (w 0xb1c2a684f10a5e 0x1f5e27989768b3b 0xbe198802f0219 0x43630e81bf0b8d)))) (q (q (q (w 0x18741d781c90b55 0x1f7630e8d328b8f 0x2b6a46fc4f112c5 0x2cfc56c490b89e2) (w 0x21b4421880d030e 0x20520c3c15f10ce 0x3604425889515b2 0x1e443c5874b0f46)) (q (w 0x7dc0b488890ad2 0x240958367099e 0x57c26e857f1a7a 0x4ac0938be28257) (w 0x10dc1ee88ec8257 0x61a476c15f0872 0x14bc4fe883f0256 0x13745cf87d71a7a))) (q (q (w 0x2bd45b4842509f6 0x167446f88631216 0x5fc16384f10a9a 0x242e4a683648257) (w 0x1e2c444817d0ad1 0x34f40878513128e 0x2ca426e836502be 0x4ac247865f1216)) (q (w 0x15342ce87d710c6 0x4ae297817f09e2 0x14414c89f91035 0x152c1b4841d03ee) (w 0x12a4261865f0012 0x218c69e84f109aa 0x22240be883f02fe 0x33cc0e183049037))))) (q (q (q (q (w 0x360444d490b8582 0x1e2c3d1836903ee 0x23b23d1c15f0ad2 0x16c26d8071072e) (w 0x1d9c3d1891d06a2 0x1e8e0af85690f16 0x14441ee8de11129 0x1e443a587a3091e)) (q (w 0xdac2bf817d0ad2 0x13ec0c3888902be 0x34f41fe881b09ba 0x51c0a5814306d6) (w 0xdec0d2890b107e 0x1f5c431812b06fa 0x5fc16384f10a9a 0x52e46f859d0a5e))) (q (q (w 0xebc3f4865f09b5 0x4ac0a1814b0006 0x13c42a6817f10c6 0x27bc4fe412b91be) (w 0x135432c868c8297 0x8440d28bf5075f 0x25341b28367123a 0x52c59488631886)) (q (w 0xa64402414b90c6 0x14460fb8051112e 0x16c1d7802f0135 0x245c288402f86d2) (w 0x69401780510532 0x20fc6218d3d13d2 0x692017c37d06d6 0xdf4621802f171a)))) (q (q (q (w 0x50c0a481471652 0x109420e88710296 0x27a2017c7d710c6 0x214461409b929a) (w 0x220c625881104f2 0x303a0a4c15f108e 0x57c426881701da 0x5a44cc81488297)) (q (w 0x26c4a68007099e 0x137441f81871886 0x26e69e84fb13fa 0x52640881750291) (w 0x20fc0c3c1871332 0x34f4297809b13de 0x13ec26e84250fae 0x1bfc6f0814a8137))) (q (q (w 0x5f42b487910e96 0x137469e883f0292 0x15240af887109f6 0x218c017809b06d6) (w 0x237c095898b0a96 0x13c4297859d0fae 0xb1c1fe854d02fe 0x14bc3a2402f90fa)) (q (w 0x1624278898b1bd2 0xbe43e82c7005e 0x13cc29788ef1135 0xb1c0e7802f10e2) (w 0x227c46d8888805f 0x21c40e788f109ba 0xbe29782c7005e 0x57c0e78567113d)))))) (q (q (q (q (q (w 0xbe017887c8137 0x130c65b412b9dc6 0x108c20b89708293 0xa660be8d1a8297) (w 0x2c72163c7d1005d 0x18542c384651b16 0x27e47068816875f 0x21417e895f01da)) (q (w 0x22344268317035e 0x16bc35743fd82be 0x3a1c4df88491c1a 0x9e446b87b10e86) (w 0x5e43fd442582be 0x15f4227847911fa 0xff413c842502d2 0x37a43f1894310e2))) (q (q (w 0x21428f43fd82be 0xff4437889d1ba2 0x57c6f486b112ae 0xda40a1836287fb) (w 0x21414e825503ee 0x2234426855f035e 0x362c2a383fc884b 0x4ac16383af107e)) (q (w 0x12ea1d7c54d005e 0x306c5e78b49129a 0x15341d78aa91b16 0x152a1d7ca13005e) (w 0x2a44128149121a 0xff6278802f075e 0x250c3968dcd05f1 0x2a42232c15f0fc6)))) (q (q (q (w 0x11944238809182a 0x356a232c15f13aa 0xd941b4837b0bca 0x123c2f28ac08977) (w 0x43c0a1851306c6 0x14460af852f0976 0x37440ac8e870849 0x250c39682f91b7a)) (q (w 0x57c35889570fc6 0x35340a2810882b3 0x6940168159061e 0x144c2f882131516) (w 0x14bc26a848f0cbe 0xaf414e87e112ea 0x5f4313414582be 0x7cc6e8887f111a))) (q (q (w 0x57c26e883f05f2 0xc5c46d889c82b3 0x13740ac8c4b1d22 0x11943f18943028a) (w 0x57c297883f053a 0x213414c8846828b 0x51428841599086 0x5643f089750d6a)) (q (w 0x5244c287e70ef2 0x108c20b815f0a5e 0x284c2a681490a96 0xff4278802f0152) (w 0x6920a2c12b075e 0x272428581c11d0a 0x17bc10d8f11142a 0x50c6c341599ca2))))) (q (q (q (q (w 0x105c0ac84bb0bca 0x5242a589c10846 0xbc05488250a9a 0x37aa0acc2c109e2) (w 0x5120f9c4c3099a 0x284c09583af02b2 0x63c30089bc828b 0x250431d8d890d3e)) (q (w 0x566306847d0b92 0xd942f2802909a9 0x13cc0a3814106ce 0x27ec28940298d6a) (w 0x1f84390897504a2 0x123c32c815f0e0e 0x27e4664869709a6 0x388c23c83cf078a))) (q (q (w 0x306c2a3852f0052 0x5640e7883f09e6 0x4ac2a384f31836 0x153401781451426) (w 0x5e456b402989e2 0x50c4c380088257 0x2f3c5a48a1313fa 0x13c42798c1b0052)) (q (w 0xa60a2802f0a9a 0x1f642f7826d1bbd 0x50620b84230c1a 0x50442f8a311a35) (w 0x14bc6c9883f035e 0x1e2c42d885910aa 0x210438388d70e42 0x2a40a4854b02fe)))) (q (q (q (w 0xa469e84f1005e 0x9e464f414182be 0x26c0af886d1b7a 0x1b6432b85f103ee) (w 0x213204dcd3d09aa 0x61a0a3c88d035e 0x14bc04d84dd09f6 0x1b6204dc83f1a7a)) (q (w 0x26a0acc4d50cae 0x105c21181450fa2 0x5242a581410296 0xa441284f10152) (w 0x133436c409b805e 0x506412854b16d2 0x5f412889691a35 0x5642f88ea903ee))) (q (q (w 0x20fc13c88550a5e 0x236a0acc85f1dc6 0x217c297815909ba 0x504211841710aa) (w 0x5140bf8859058e 0x13c401780a9104a 0x50c51b41418052 0x28542a485e51b0e)) (q (w 0x152c0a5854d1646 0xa4054809b03e6 0x504278802f028a 0x1f8a017c87d0053) (w 0x57c571409b82be 0x5060af8a4c8153 0x50e5ce80551b0d 0xbc26a81491a55))))))) (q (q (q (q (q (q (w 0x52e0af8160828b 0x15a20acc15f02c9 0x57c0b1416182be 0x5960af816682c7) (w 0x15aa0b3c15f0a29 0x57c28b417f82be 0x7ce0af891a830f 0x10da14cc15f0869)) (q (w 0x57c21942c782be 0xf3e0af8438875f 0x26b21fec15f0e31 0x57c46e441782be) (w 0x10ce0af854e884b 0x1cb221ac15f14d9 0x57c383443782be 0x11960af87e08873))) (q (q (w 0x1ac225dc15f0fcd 0x57c58b44cd82be 0x142e0af8a8e89e3 0x2cba288c15f12a9) (w 0x57c470451382be 0x145e0af88e68a2b 0x24f228fc15f1a7d 0x57c675454782be)) (q (w 0x152e0af8dc08a93 0x252a2a6c15f1519 0x57c6e5454f82be 0x159e0af8dc68abf) (w 0x327a2b4c15f1261 0x57c4af456b82be 0x17c60af8e708b3b 0x3a1a31dc15f17f5)))) (q (q (q (w 0x57c52a468d82be 0x1ac60af8e628d5f 0x3af2383c15f1d11 0x57c755471982be) (w 0x1d160af8ed08e5b 0x15b23d1c15f1d45 0x57c4e1456d82be 0x1f5e0af8eba8fa3)) (q (w 0x6023f0c15f1d9d 0x57c02e418182be 0xce60af833880bb 0x3ac2130c15f04c1) (w 0x57c31347e382be 0x1f9e0af88fc8c4f 0x303a3f4c15f18a1 0x57c07e480982be))) (q (q (w 0x35e42df8db481fb 0x206e73784ba82bf 0x175244bca330289 0x2a7a03dc07100f6) (w 0x38ac32048c388fa 0x1d0446148d78c02 0x2bec01447419142 0x230e450874110fa)) (q (w 0x112436d80711d4d 0x153c1a683d70e72 0x218c76489910232 0x4fc46186a10d4a) (w 0x228401486110a5e 0x15f40b4887d0e82 0xe84019454f89e6 0x306c0c7818d0b92))))) (q (q (q (q (w 0x280a019c61109e6 0x228401487399722 0x1702461c74110fa 0x20fc46184490126) (w 0x2ecc01988330a9e 0xa4279857d0c22 0x1ed43a0887d1142 0x229c63740299142)) (q (w 0x1a5c35186b519f6 0xa451985030b92 0x74a014c7411142 0x264134401f803e) (w 0x149a019c1d31a96 0x1ab435a454f8936 0x332c61f82668b83 0x51430887d88e83))) (q (q (w 0x25420a2cd250aa2 0x2da45de455187d2 0x11a64a88469114f 0xb1a121c20b0485) (w 0xb9c6c748c3966a 0x1d6246dcab11cda 0xcca46ec4e109ca 0x1b5c685433385ce)) (q (w 0x1b5e2df860f0d52 0xc3c46fcc79107d 0x239e6f0838711c3 0x58a477c3f7140d) (w 0x60e08a81831162 0x20fa478c08b0895 0x26c42be48fd92c6 0x214163490b961a)))) (q (q (q (w 0x18e30280629237 0x24c6228853302fd 0x1961be80650485 0x58a121ccab0ba1) (w 0x3a4369493d822a 0x252e3098c269283 0x39024aac12f1b39 0x35246bc495f83d2)) (q (w 0x1e2c4674969864e 0x3043974971915e 0x76412740c18966 0x12f405a872e92ef) (w 0x5c0ec8c72816b 0x94c12880b90082 0x1bfc390815902c6 0x129c53844bd85aa))) (q (q (w 0x261e3078a5e930b 0x261a4c8c97302fd 0x348211fcad5047e 0x77c59d49998c02) (w 0x26f64bb8df2935b 0xe224e0c7270561 0x12f63a5838b097a 0x270e3a587211cd5)) (q (w 0x1a7c1e48abb0615 0x27a627d832d09b2 0x5944fdc6ff0871 0x284e27a810682cb) (w 0x35ba50ac41f16f9 0x85c4f54a31800e 0xf4c01b49eb8c32 0x28e60ff850a87a7)))))) (q (q (q (q (q (w 0x11544678973058d 0xf341e38a4092e7 0x22b613d88ac948f 0x3c32526ce571af9) (w 0x7147744a4f986e 0x3042529c30b060e 0x18742d54a558d52 0x35ac300883494bf)) (q (w 0x29a62c0889894cb 0x25aa536c8e5175d 0x58a540cd3d09e6 0x692545c7710dfe) (w 0x18c42bb4a8d9a22 0x183c26a88971a4a 0x25b435646318c22 0x9a4693807b142e))) (q (q (w 0x18c40388cc9107e 0x2014014864716e2 0x126c23888710906 0x131434b8639093e) (w 0x2a044b58d3d08fa 0x6ac102407b839e 0x8b405f82d30736 0x16442c98a5b0082)) (q (w 0x36042ed864b0ca2 0x1e943df8799030e 0x16043b4876b12ea 0x1ec14c464b87ba) (w 0x113c2eb83dd0c96 0x21f4247889310e2 0x131434b85ad0936 0x11f4238802914a2)))) (q (q (q (w 0x2a044b58d3d039e 0x21c4241878e80f7 0x192e69e81cf08e2 0x7dc1a782ad07bd) (w 0xe6c0c383d71a26 0x260439b89750732 0x192c48981230dee 0x226c56786a910c6)) (q (w 0x131443e8a8900f6 0x162c528848f0936 0x191c5b886311126 0x113c4b58a810052) (w 0x21c4241880508ee 0x73c23e84af08e2 0x135203dc1691a7a 0xa4323807b11b6))) (q (q (w 0x34f40e7896b1502 0x1ec0a48b0c80f7 0x1ee0e78d3d08fa 0x34f403d879b0aed) (w 0xcbc0c943999502 0xa2c04b43df814a 0xf7e05283df034a 0x19f417581090325)) (q (w 0xd41ef80a50d36 0xe545c88449014a 0x30745198399028a 0x2dbc44b8bb30afa) (w 0x15dc28485cb0c62 0xa43238b7100f6 0x73c4b58a811a7a 0x1c25684d4814b))))) (q (q (q (q (w 0x15dc5198399014a 0x191c5408b7100f6 0x34f40e7896b0052 0x1ee154885e8053) (w 0x29d4258809300b5 0x1ea42fe40a587ee 0xa644bf8ad6828b 0xe665458298839f)) (q (w 0x58a1efc819169d 0x1674420447780ee 0x213a257cde710b6 0x16542c881af0b02) (w 0x192e01483de8c63 0xa442c87cb104d 0x1dae40c89c68cfb 0x267c410479b8052))) (q (q (w 0x208601488471022 0x5fa413c029070d 0x26d4266484f8a5e 0xf7c4da891892d7) (w 0x83c72e4919899a 0x260664e846492ff 0x26d623a86110c81 0x14b24e3c6a51739)) (q (w 0x1b7c2664a1787ea 0x353c60d84fe8dbf 0x170c307864289ff 0x2a061718c0094b7) (w 0xcce34b83330d3d 0x992544c7a70999 0xb2200fc267003e 0x11840bf4a8b819e)))) (q (q (q (w 0x156e282855a951f 0x233a367c2d10d9d 0x7745844a9188aa 0x13fe0c684fe952b) (w 0x1b7a178c2f11c39 0x3c408946df87ba 0x61a089c16302b2 0x28cc2bc4a9b87ba)) (q (w 0x9547708c949547 0xa44884aab84a6 0x440fe89ca9223 0x14440b1834d007a) (w 0x119439b84bb0db6 0x73e03c81ce956b 0x2ade3a187cd14c5 0x22e2560c0291325))) (q (q (w 0xe241c3827d0502 0x112c1e38bcc9173 0x348c29443c78892 0x13cc44b4acd8a4a) (w 0x5bc3e54acf953e 0x2b4630c8da48f97 0x1192569c40d1631 0x2a242f04adb8052)) (q (w 0x2b8e18b88609513 0x1d8e42b87631221 0x217a488c4f51c11 0x10e2572c8790246) (w 0xaa42854a999532 0xf361e6848c95cf 0x672574c48f030d 0x387c0b14aed86da)))))))) (q (q (q (q (q (q (q (w 0x3c4188831306de 0x105c1ef89930dfe 0x1b32577c0290872 0x574709834b06da) (w 0x10dc7008e5295e3 0x1b7414f8af10a22 0x36a214fc0290872 0xa7a10cc3f90432)) (q (w 0xc4c578c07f0106 0xe241c58aef06de 0x2bbe01488190e86 0x76c17c833f070d) (w 0x38a2579c02903ae 0x3b43f44af987ea 0x121652b84849613 0xffa3bfc38f0efd))) (q (q (w 0x2440448c450b16 0x295e4f58217051a 0x28e08480a3020d 0x21c2083c085079d) (w 0x1532585c8890916 0x26c258ac307053a 0x315404d49b19152 0x2c46868cca962f)) (q (w 0x18646814b1b856a 0x5f40ba88109657 0x266e4cd887e965f 0x306c570818f1c85) (w 0x285620a8a149667 0x32fa20bc029082d 0xa425d4b358c1e 0x2cfe29a856e966f)))) (q (q (q (w 0x33425a2c4c50959 0x35ec4414b498052 0x277441a4b4b99ba 0xcac2e58db6906b) (w 0x2d3e13c83de969b 0x2d341858db11c65 0xad416081a50656 0x2b4610b8ad0969b)) (q (w 0x20ca5abc455113d 0x244a5acc863127a 0x78c67a4b5f93f6 0x1bae19386ea96c7) (w 0x2d960d281bb1a39 0x105622684150895 0x1bdc4ba816710f9 0x2aea5b5cdbf0a96))) (q (q (w 0x8c4e44b6f8b36 0x28dc11b8b6296e7 0xc1c18689c70d4a 0x32644384b7d8582) (w 0xc34537859f0b12 0x1a4c26c4b838582 0x1a943318b730d0e 0x21c2343c2c1060e)) (q (w 0x29bc34388e90c36 0x1a1e5378bbb1706 0x339a015c02b0155 0x184c32145cd8b9a) (w 0xcac18548e98b96 0x24b25c1c1c116e7 0x16842c4492d8c22 0x26225c6cc6f094a))))) (q (q (q (q (w 0x9e475248f191e2 0x2dd61c98b749313 0x89a338c6130ce1 0x1a940a142278c32) (w 0x285e3538a168287 0x3c12595c6a91655 0x187c6144b8f800a 0x2e5e0028c6c9723)) (q (w 0x34625cec6bf1bc1 0x18447134b9f8d4e 0x2a3e35e8a8e975f 0x30ca548c6bd1521) (w 0x1ae402e4bbb8c3a 0x169e4c685a680bb 0x15c235cc6a513f9 0x183446b45718d4a))) (q (q (w 0x29630f80a491af 0x24424aac6ab12a9 0x1aec6cf49118322 0x1c6e30b871a8d77) (w 0x28a221ec3910879 0x1a9c341498d8c2e 0x5ce23881728d07 0x2432475c6c111d5)) (q (w 0x184c3a0490d871e 0x27f630f8a4e8e83 0x2be20c1c16f0305 0xc4784a298c2e) (w 0x1d1e35f874691e3 0x239a3f3c6b70fcd 0xe4424246bf8d7e 0x189e3608626890b)))) (q (q (q (w 0x29921a9c35314e1 0x20bc39646c18c32 0xe2601483888e5b 0x99a417c1c316e5) (w 0x172473c2170c32 0x1adc3a2405d8d02 0x1d163538bac8d6f 0x25ca0afc1a302bd)) (q (w 0x1af43f149738d7a 0x1b8630786e08d7b 0xd4a242c3930909 0x85c36043538752) (w 0x1cb6340872c8d83 0x58a3f1c4f51475 0x22ee03b82771176 0x652527c4fb1475))) (q (q (w 0x9b470741958266 0x2be62378c4e94cb 0x2db64558b6d0891 0x2dba32bc65709a5) (w 0x1a8c4b14b6f8792 0x2eb66a18d1496e7 0x21fc442899b162d 0x2c5e30f8df8910b)) (q (w 0x5ae757816b1021 0x211252fc1c714bd 0x21f2407c80f01da 0x3b0c41b477d8efa) (w 0x4e402481569783 0xc8c4304139827a 0x7842b9413d9016 0x7b46224157839a)))))) (q (q (q (q (q (w 0x48c54d41cd9776 0x7b62cd869e83c3 0x58a54dc20f003d 0x19a22a5c54b1dae) (w 0x262162c4a9058a 0x21125ddc005000e 0x27ec0b145498a92 0x2f266a2887c93f7)) (q (w 0x2c2e438889f1616 0x35625ecc2cf1249 0x30125fac16902a6 0x260c4418887116a) (w 0x2b8e57188409307 0x2fe642683171139 0x21b24b8c97102c5 0xcbc37e4bfb810a))) (q (q (w 0x4e609c8150865f 0x54640e8ab7113d 0x9aa600c6a50d91 0x11544384a4d949a) (w 0x2c3c2f94c038c5e 0x62c52e45e98bd2 0x228252ec0ad0156 0x2ff2602c34f0552)) (q (w 0xf3a264c4c91152 0x289c34f4bfd80e2 0x303e22a885e9813 0x264a474c28f11d1) (w 0x8a43804c119076 0xd2c1a48041182b 0x276c1fd809c984f 0x6921fdc6110742)))) (q (q (q (w 0x2cca614c289051a 0x2f3223fce2308fe 0x34e47048e1b0ab6 0x11e42418484985f) (w 0x2b845fb8a2308e6 0x2b866338192890b 0x199a2f6c4f30bd9 0x2f3c1618aeb0d26)) (q (w 0x12a477e85890142 0xa62050cbcf0586 0xb940824aeb87ba 0x5bc1c5410b8216) (w 0x30ce6df8ed697ef 0x39b2411c3711045 0x7fc31d4c358a0e 0x32c063814e986f))) (q (q (w 0x5bc4164c398596 0x2dd65ba8a2282df 0x46608c83710c75 0x65a61fc00519d9) (w 0x109428a8d670a6a 0x2dc63238b70832f 0xc4c60c81f90d99 0x10442ed41f98622)) (q (w 0x7642c944098812 0x1a9c6b041d983be 0x107c4c341df8c2e 0x2d4448b4c519a42) (w 0x13bc26a4c5582d2 0x9040d24c5d893a 0x160442d424185c6 0x33fc4254c6390ba))))) (q (q (q (q (w 0x31b60ff890698cb 0x291e5d48a470729 0x16f25d4c3bf0169 0x1c5c10445bd8f42) (w 0x31ce2ad8a328e2f 0x5d40bc84ff0fd5 0x2fb630d8bec9913 0x2faa4b5c96b0c5d)) (q (w 0x1dc25e4beb8c36 0x13040824c8f84ee 0xc340f88d8c820b 0x20ec1ef4c958616) (w 0x323e6478438993b 0x30e264fc5bf17d9 0x1084184821d0346 0x34bc27d8199142a))) (q (q (w 0x126c59484f3072a 0x25409a85430eb6 0x1a9c7508a41011e 0x3ae42c685550d06) (w 0x2fac1d681cb0006 0x4d65f68c9f0b8a 0x72c594835303dd 0x357209acc9f026a)) (q (w 0x13cc5d94353800a 0x341c5b58862875b 0x1bac73b80e5029e 0x106c5978bef0d0e) (w 0x1c40cc83d707d2 0x2da427d84f7145a 0x31fc6098c4f1526 0x142158bb3144a)))) (q (q (q (w 0x2eca0a7c611075a 0x53e0a7846716d2 0x1c840d38ec504a5 0x20ec01484390616) (w 0x327220dc14f048a 0x914014841b061e 0x28d41ca441b829e 0x137427b8515089e)) (q (w 0x2ecc1d58c7f03de 0x155620d808f0052 0xe2c1c3826d1cf1 0xdac7188862870f) (w 0x341c44d8e7702aa 0x1d2439a877902c2 0x106414e83870e86 0x1a46268663145a))) (q (q (w 0x2be45b4846f0d66 0x2a142c48225034a 0x13dc34984a501ca 0x289463f868709ba) (w 0xc9c19585551766 0xc215830f065a 0xeb409a8029000a 0xc1a112c41b048a)) (q (w 0x4d4512830b175a 0x38cc1834387829e 0x53c09a8ba10616 0x112a09ac225070e) (w 0xeac4d98025014e 0x2540e282691766 0x29e0a783ad0c3e 0x29c41f81351111))))))) (q (q (q (q (q (q (w 0x13ec5d940a7875a 0x29e1d680a7165e 0x41209ac9db03c9 0xc3444105898e) (w 0x79630b8dfa829f 0x185c1fc84b10bdd 0xc0498756844b 0xeb676d84d8870f)) (q (w 0x714105828b1995 0x17c258805a8837 0x17e0458a7507da 0x286a2aac55b1545) (w 0x24642af46838342 0x50c63d455f84f2 0x2cb426a468986d6 0x32d40e48df48d27))) (q (q (w 0x16940f88b428e93 0x17ae30585ea83e3 0x182e2bd8a610af1 0x1d5e2278a9f1695) (w 0xe541e286571641 0xe545d1860f15ba 0x31445b48adf1562 0x2f2c60943c58b7e)) (q (w 0xe5232bcc831916 0x1a8457e4415882a 0x26ce24e84d49233 0x235c3208ef30439) (w 0x1a8448c83eb0bfe 0x1a7a10ec4670c22 0x26ca2e5c5cb17ba 0xea420a48d789da)))) (q (q (q (w 0x24660668c6a882b 0x320c1d4825f13f9 0x52c03a8e00942b 0x63c242407582b2) (w 0x5e414283de890b 0x307c70f4a1b8052 0x17ac6d68a78946b 0x17ae35482170c32)) (q (w 0x13f429f8e211465 0x1a9c51487449483 0x14c422987588e8b 0x24c446e84250a2a) (w 0xf7a530c4bb0ef2 0xce218fc273063e 0x2f40c343398052 0x12ec3c0811d0a22))) (q (q (w 0x14bc4c88298830f 0xf7e296852907ae 0xf5c3c5884f0a49 0x43c0b18399115e) (w 0x104448243df87be 0x14441a082fa8823 0x12ee21c873301da 0x1442427c257199d)) (q (w 0x1aa45bd49058052 0xf1e1e3857c9323 0x142a31dc0290c75 0xb6c4b0450b8052) (w 0x6160c28b3e94f3 0x2a16786805913f9 0x2372551c1f704c5 0x16fc70249419282))))) (q (q (q (q (w 0x2ca60e38b8695bb 0x2cb60e281c700b9 0x2cbe1348d630895 0xfd41d580950899) (w 0x2cbc3214b3f8c32 0x2dae01484cc965f 0x2eb66748ba38eda 0x10da5e5c4f31a59)) (q (w 0xa4288876b0682 0x1dae3098b2e8a23 0x1d02597c4f50aed 0x1e44614bdd8c6a) (w 0x30e62a0857897db 0x1942626c61b194d 0x1b0c3a882a50926 0x17f458c87a90f56))) (q (q (w 0x5411881dd0c4a 0x9542b583b9007e 0x239421c87211abe 0x103423287bf099a) (w 0x2282118c5811512 0x26cc69242a59506 0xfee1c883fa88cb 0xba249c0291031)) (q (w 0x107424444cd8f66 0x189605f86508913 0x1d46298853312cd 0x1eae5b489b30729) (w 0x22823d9cc6f1141 0x1e44214819958a 0x1e443747f18fe2 0x1a9445040799006)))) (q (q (q (w 0x2a0e076881c8d4b 0x112a3cec79d1c39 0x2b160388cc90c22 0x202a2e0c6470b81) (w 0x11c42244c6f81da 0x19a44504c7f8c22 0xe441e481348cd3 0x91432b41358ba6)) (q (w 0xdcc151834a8793 0xdce55488a08547 0x22822e9cd5b1141 0x24fc43d46638cc6) (w 0x69249fc0291132 0x308430c89eb19ae 0x2bfa554c2170d52 0x24fc36f844f08b2))) (q (q (w 0x1166014889910f6 0x228249fc4ff1505 0x340461d4aff987e 0x49c1bd80dd029a) (w 0x30ee0b4865d0346 0x40608084cb05d9 0x217c487816f1325 0xbc70d44cb8052)) (q (w 0x155627a8e090aaa 0x22ce11f88b30349 0x3bb432e81690aa9 0x2144fd45559ab2) (w 0x27ee43889938052 0x309a4b5c02912d5 0x309e0ed82a90622 0x3b1a044c08914f5)))))) (q (q (q (q (q (w 0x2a6253dc3f70a86 0xa457382a9049a 0x129625288a09533 0x2282165c6470595) (w 0xae445046a38d46 0xaf615e88a08573 0x228233bc6771141 0x199c45046658cca)) (q (w 0x1a8635088a08ccf 0x19ea2c3c5871141 0x2474450467b8c8e 0x1636323858c923b) (w 0x228232fc65f1141 0xa41c546538ca6 0xb2632382c88717 0x233a256c6470959))) (q (q (w 0xa40b048cf8052 0x1a3e014868e82c3 0x2282345c0290d15 0x128c450449d893a) (w 0x12ae25588a08947 0x2282254c4a91141 0xa431646598cb2 0x18a601486288c5b)) (q (w 0x5fa315c0290c55 0x191c356417f8052 0xb0616088a08d5b 0x228233ac6751141) (w 0xa431742c38586 0xff601483fc8c5f 0x162a502ca051141 0xa44e7458b8c8e)))) (q (q (q (w 0x28be3238a2e939f 0x2282212c0290849 0xa40bd4a6f94de 0x10de014843682f7) (w 0x23524e4c9c91141 0xa453b48d58052 0x2b7e56f88a094ef 0x10e257bcaf71141)) (q (w 0xa404d44398052 0x262e4c588a08137 0x228251fca3f1141 0x191c5bf4bd197a2) (w 0x2f3e5e788a096ff 0x22825d0cba11141 0xa460f4bd397a6 0x2f7e5ef88a0983f))) (q (q (w 0x22825bccb791141 0x191c5b04c3f98ea 0x1456014851496c3 0x22825c9c6471725) (w 0x191c63b4c439886 0xb5e01482d698eb 0x1b1263bc6471961 0x191c28446c58052)) (q (w 0x198633088a08a13 0x145a582c6471609 0x191c68b45178052 0x2f8e5f188a0993b) (w 0x228264fccaf1141 0x347c4504ca799c2 0x32b66b988a09957 0x15ba51dca3b1141))))) (q (q (q (q (w 0x1ee4450456f8052 0x32be6c388a08f73 0x378a2a6c0290a99 0x376c4504cb18052) (w 0x32e66ea88a0996f 0x2ffa65fc0291b75 0xa42b44bff8c8e 0x2ab655688a08ad3)) (q (w 0x15aa666c6471c65 0x3a14450456b8052 0x1676014859c99a3 0x39322f8c0290be1) (w 0xa43834cd78052 0x1c6601487188e0f 0x15b266ecee31141 0xa43e8456d8052))) (q (q (w 0x1f5e01487d68fa3 0x22820c0c0290301 0xa4130443d887a 0x314e62988a084c3) (w 0x16d221dc43b1141 0xa43f445b58c8e 0x8632380208fd3 0x7ba66fc6471d99)) (q (w 0x191c5df41ef8c8e 0x3f601480fc977f 0x2282480c9011141 0x27bc450402f805e) (w 0x1c76014871c93df 0x22824dfc029137d 0x23d445044a18942 0x50e0a188a091eb)))) (q (q (q (w 0x228235cc6b91141 0x19fc45045718ae2 0x50601481408cff 0x236a291c6470a45) (w 0x191c0af48db8c8e 0x24c6014893082bf 0x228225ec0290979 0x191c3184a37946e)) (q (w 0x2dee3238b7a8c63 0x12ba4e1c0291385 0x191c69544af8052 0x33963238d8e99c3) (w 0x295a3e5c0290f95 0xa40c14a578c8e 0x2b9e0148ae68307 0x2c2255ac0291569))) (q (q (w 0xa445c4b098052 0x206e014881a9173 0x2282544c0291511 0xa436f49c7938e) (w 0x59601481648dbf 0x2282343c6871141 0x191c6db4b7396e6 0x2c560148b1499cf)) (q (w 0x2d1a5becb7d1141 0x191c5f74b478c8e 0xa4323888497df 0x2e365c688a0910b) (w 0x2602527ca4f1141 0xa445d49818052 0x33ae6ff88a09177 0x22825a2c6471689))))))))) (q (q (q (q (q (q (q (q (w 0x3bf445046eb8dd6 0x25c6014897099db 0x65a600cc011141 0xa45fb41978052) (w 0x30460148c1097ef 0x28e208cc0290231 0x191c6024a398052 0x2d7e0148b5e980b)) (q (w 0x228231fc63f1141 0xb1445040a18142 0x300e0148c02858b 0xc7a344c6891141) (w 0xa4647431f8052 0x30de0148c36991f 0x229259ecb3d1141 0xa45a748a58052))) (q (q (w 0x26463238990969f 0x29822afc0290abd 0x1ed44504a618052 0xd4e32383528f6b) (w 0x22823f1c7e31141 0x317445049b39366 0x28d60148a3498bb 0x2282545c6471515)) (q (w 0x1a4c45043c5878a 0x87610e88a08d27 0x12ea46bc8d71141 0xa41ef44bb8052) (w 0x61e014818687bf 0x6124ebc02913ad 0x3ae445041858052 0xa6014823099e3)))) (q (q (q (w 0x2282118c4651141 0x191c2444465899a 0x13363d588a08913 0x2282080c6470201) (w 0x155445046479166 0x1eae74588a08aab 0x386a3f7c7ef1975 0x8a41c448a198e6)) (q (w 0xbcc366836f068e 0x1b743a583130622 0x22ce487885e868f 0x1bf463384fb1a8d) (w 0x35d4256490f865a 0x2f8c4b6836698e7 0x15bc4444be38d4a 0x33ce4ba8ada9977))) (q (q (w 0x1e6a67ac4a519dd 0x127c5174cf7862a 0x33ee49b881c99f3 0x37da67fc61d1be9) (w 0x1772680cb6b0b02 0x2dac3d386df1b86 0x34162c088929a07 0x17d45b587a70bba)) (q (w 0x338426a4d0d83ee 0x178c686889a99c3 0x1c0e38b609a1b 0x34462f18239043e) (w 0x552689c5e31135 0x95c56e4d1781ba 0x169256ec6b3166a 0x10e2427c6b3109e))))) (q (q (q (q (w 0x214c45182a91bde 0x18d46a581a710c6 0x181c6888add109e 0x87c686858d0d66) (w 0x169210fc5e30472 0x34463598d690c6a 0x332268cc3171941 0x2fd42124d1d94ba)) (q (w 0x1e043be4bf589ba 0x13523becd07166e 0x2fd66838dc517ea 0x2fd4597833701c5) (w 0x200a071c67b095a 0x13743e8886f08b2 0x27542b68dc50aee 0x37c52e8d1d02d2))) (q (q (w 0x1acc071815302aa 0x177c59b87790d56 0x2c3c41f8b6b0f4e 0x16942d685c30c6a) (w 0x1acc370815718fa 0x34342c681f70bea 0x15400380031a26 0xd6c1ab80510096)) (q (w 0x107c1c98a59042a 0x178c10f86070c12 0x69c2b540e38472 0x2ac13686351a16) (w 0x12c0fb8193107e 0xf4c5a8821500a2 0x29f452c841f0aee 0x181c686858d01c6)))) (q (q (q (w 0x87c30483930006 0x4020abc5e30472 0x55c1928c3501f6 0xd6c1ab857716a2) (w 0x182420f839314b2 0x16340718a7d161e 0x178c10f86071a1a 0x1aac3be40fb8472)) (q (w 0x3ee2f1821f01f6 0x2ac12a859b1589 0x10e41368721199e 0x20fc0d386b30ad6) (w 0x37c1728037060a 0x29f458780fb02aa 0x181c1c7841f01c6 0xd6c10a8a590c12))) (q (q (w 0x12c028821f06ae 0x8e40fb800300aa 0xde68685e30b1a 0x3244518aa10d1d) (w 0xd6c19b89d505da 0x4045a8404b86ae 0x12c06c877d0aee 0x107c355809b118e)) (q (w 0x258456e83930cf6 0x2468b85ad06b6 0x2c3c35986351a12 0x1634110884f0b86) (w 0x182421386071a1a 0x88c1af835714b2 0xde11c85e3006e 0x17d444d86df10e1)))))) (q (q (q (q (q (w 0x1a8c43e85e303ee 0x29b45b54037806e 0x12e1cb8877123e 0x20aa055cc491051) (w 0x2ac2c885811036 0x10e45b586ff11ca 0x2c3c68b8c3b0157 0xe5c2138a5911d2)) (q (w 0xd7c004809100e2 0x16b4549804b06ae 0x8842248259199e 0x12c411186ab0d4a) (w 0x106449686b308ce 0xdc11c86090726 0x13743e840df8bc6 0x32406b84d513aa))) (q (q (w 0x228c62a80ab02aa 0x2964186804b01be 0xe4c4968397084e 0x2412f809100e2) (w 0x1a94355835f1526 0x16b4111835b06ae 0x10642248259199e 0x182423384b10442)) (q (w 0x8e435985e3006e 0x1aac352858d142a 0x119c25882230442 0x8e42f186b30c12) (w 0x145c4144037806e 0x145c42d404b9056 0xdc30340ab90ba 0x357a01bc5e30472)))) (q (q (q (w 0x337c26a40df8b5e 0x216c74e884081c7 0x11746d140fb90ba 0x216435e88548203) (w 0xaa451c415790be 0x3340658664843f 0x88e11d837e8443 0x382a11cc5070f55)) (q (w 0xfbc47a4305831e 0xf4e660857886ff 0xcca1f7c541005d 0x306a20cc5cb0b92) (w 0x63430583d30a0a 0x11660c6895287a7 0x2c7a282c92b19c1 0xaa421b456d8eea))) (q (q (w 0x181e1068b168bc7 0x19ca304c3710e0d 0x1b543e287a105e2 0xbc618883130e06) (w 0x67c309820b003d 0x18d618b879a8c17 0xc5c34588c9104d 0xbec0db82f88dbf)) (q (w 0x1c0e54c8164836f 0x94a3bac4f509a9 0x384c36681a904ea 0x240465c41a982b6) (w 0x209213ac6a3187e 0x132630684c91862 0x319468080450bb5 0x3892022c84b1092))))) (q (q (q (q (w 0xb9c0d247c586de 0xa3c1458e6d1562 0x20a618b8826904b 0x19ea427c61d155d) (w 0xc3c58a48778726 0x406080856e918f 0x232623082850c59 0x30e248fc4f51505)) (q (w 0x310448b4953831e 0xfec47f892c942b 0x22c237844691ff 0x2976130888894b3) (w 0x5a448b813b0af9 0x29b65a7885e8afb 0x22b241dc83b0711 0x20fa54cc89f1d92))) (q (q (w 0xf5422349fd93fa 0x20fa1eac49b0276 0x9ec6364aaf9856 0x1fe443f88591106) (w 0x15bc39088471102 0x1624333427b8872 0x91c45646678d42 0x1a944b148ad828e)) (q (w 0x196144806492c7 0x103c07b8ba901f1 0xc9c6d0830a958b 0x199c3324b0f8346) (w 0x199e26e8bbc8ccb 0x301a58acbd7114d 0x13cc5de4b1f8456 0x2ea60178a9e965f)))) (q (q (q (w 0x23da5ebc3711df1 0x22a44a84bf580e2 0x29940ac48a9977a 0x29963a586ff0716) (w 0xea45de84eb11f1 0x2e0c0d244eb8c36 0x4840b148f9961e 0x3a46cd4b0f80fe)) (q (w 0x1a94354858c9707 0x30d623c8a9e980f 0x21c261cc4810c81 0x3b44824c3b96ae) (w 0x7044e44c3f9022 0xdec1be894d034a 0xa2404641c1995e 0x21a409587fa811b))) (q (q (w 0x164458986509883 0x58c458838a8b23 0xfd43ed81e49163 0x14a20f2c6171566) (w 0x36a0a4c49b0292 0x11d462740db893e 0x67c54d47db8c22 0x14d41c28100833f)) (q (w 0x40613f82830e7a 0xe165de83d1174d 0x1d0c5ce8bf90f35 0x3a445a743d18926) (w 0x21425e4a9b90da 0x2a44294ab38872 0x264c0208e129627 0x31562c482749893))))))) (q (q (q (q (q (q (w 0x19f2463c8c70f35 0x384c3a8467d8646 0x1b6c2298b0f18fb 0x114e59b8515084a) (w 0x158c3a883b71759 0x33061478d3a8ac7 0x23ee17d88fb0295 0x134c0458a230799)) (q (w 0x2fca1e6c44d088a 0x246a269cbbd09f6 0x84c4c84a239746 0x295c5dd4d0986fa) (w 0x1aa441a4a5793d6 0x92449e421b8436 0x2cdc265863b0db6 0x5bc459882d10be))) (q (q (w 0x132e122872a82df 0x291c3ad841d1a6d 0x1ecc51d8aff0b12 0x1ffa065c0cd0196) (w 0x5c40b688831142 0x20fa0b6c82d1dce 0x146464341719dee 0x160444a45198a36)) (q (w 0x2286647883e906b 0x28da459c52f0849 0x300441f41c18382 0x28a63538a28948f) (w 0x25fa162c6a50589 0x183c2b6497f8c32 0x67e30c819e8adb 0x2932600c1a31a11)))) (q (q (q (w 0x18743a44a4d8c3e 0x5ae0b588208e93 0x29c220ac61b0829 0x942410cbbd17de) (w 0x58c1a1c3890686 0x10e436d874b0e42 0xfdc5024d09966e 0xe441c7843a9a1b)) (q (w 0x2b341c783910aa6 0x34342528007025a 0x10ee351842b0d0e 0x1cd43a18b9d113d) (w 0x19a414e88630696 0x2942c48611107e 0x2e6420e822514ea 0x2b342aa8049021e))) (q (q (w 0x129463d86a3000e 0x3434096842b0d0e 0x262c54385888093 0x2b3421d8049072a) (w 0x34342528007025a 0x281c351842b0d0e 0x1261fb8d0d009e 0x2ef447f84c118ad)) (q (w 0x1972052c6110752 0x1cd648b843b9912 0x124003809318ed 0x19f440840a5814a) (w 0x2da427788cf110e 0x1de43a584d509ba 0x62424d8b370872 0x276c233849b14f6))))) (q (q (q (q (w 0x40c63f8449089e 0x2941fb809d0c22 0x2b02052c6110e16 0x19f630f8a3104da) (w 0x43c05286b102dd 0x19f663d867d107e 0x356432e89111dd9 0x60c3ff467d8cfa)) (q (w 0x27e4358885f105a 0x1c40458093107e 0x60e63d89f5014a 0x20bc106829b1a95) (w 0x1ffe4c781c719fe 0x18ea408c95f0535 0x12c055863b822a 0x8344088d4b034e))) (q (q (w 0x2c5a025c39703ee 0x12c02d8a73119a 0xfdc30f8b910ffe 0x304402481df0b1a) (w 0x60c63d89f5014a 0x60c477404b8cfa 0x1c001888e8fff 0x1ffc44748118092)) (q (w 0x1ffe02480070006 0xfdc24d8a110a4d 0x187c46088ab072a 0x19f40c1804b0ffe) (w 0x2e4c52e404b87ee 0x71c268849b1c2a 0x22ac53d854319be 0xc049861f1722)))) (q (q (q (w 0x12c052804907ee 0xe3c1d083cc8307 0x2aaa1e6c3f714f6 0xb2a33ec0710116) (w 0x664183815305ba 0x16345d384d31a5e 0x11c2608b9f0276 0x22a44a883cd0116)) (q (w 0x204430d8a07177a 0x1c025812d0306 0x11e052804907ee 0x1fe2025c9171821) (w 0x8445a682611142 0x245c025836b06ce 0x148c52e404b8006 0x12c52c83a109a2))) (q (q (w 0x29445480030e56 0x14ac56585650936 0x11c09983f70d56 0x187c64340498092) (w 0x1aac09980490126 0x3bb2023c3f7008e 0x5a46ac865d185e 0xc02a8c2a8093)) (q (w 0x11c04983f7140e 0x149c2978cba8097 0x40c4ed89170936 0x187c0258449089e) (w 0x2b02052c09307ee 0x22ac2a1804918f6 0x24c136861f07ee 0x228a024c047070e)))))) (q (q (q (q (q (w 0x15f4444889f03e6 0x126c268846f1726 0x29424980490a4e 0x112422788ab1722) (w 0xfdc0258a07140a 0x126136861f0126 0x28cc052c54f0275 0x24c30f84491156)) (q (w 0xa146ab418387ee 0x10e43a58ac1104e 0x214c68c88a28423 0x327421c87330156) (w 0x358c0f181a1199e 0x1246a581a703a6 0x77c615820d0306 0xe5c001804b140a))) (q (q (w 0x281c1c3861f1722 0x126023809307ee 0x12e106823d00b5 0x16e1fb853d0a9d) (w 0x112435985650a55 0x16e1fb805b0276 0x16c48b88a11009 0x35642b7405b8092)) (q (w 0x28cc224844f1112 0x149c53d86b30a5e 0x3562055c3f70a5a 0x126c23741838a86) (w 0xb2e29586b30892 0x2ac02d83f70306 0x16c1fb82ca8307 0x31ec1e842cb8156)))) (q (q (q (w 0x186c52c84d10a46 0xb2c28c84c30a86 0x20fc02383f70306 0x2ac024805b0206) (w 0x28cc78084488307 0xb2e02d83f708e6 0x224c6e885af0c61 0x7dc44f889b1926)) (q (w 0x10e43908007168e 0x148c1cb809b0f32 0x2e6c503844709a2 0xb2c0c186ab0a56) (w 0x20fc02383f70156 0x1240ef805b0206 0xe441d08a588157 0x281402d83f70156))) (q (q (w 0xc50a405b87ee 0x1972055c05b000e 0x180c2bd41838a82 0x5a405581830a4e) (w 0x2ae02d808b07ee 0x23c2052c3f70149 0x14ac35980a51412 0x159402483f70a4e)) (q (w 0x19f42128cbc814b 0x110c26c8b4709ba 0x1c8402880070c22 0x2d1c13d41838872) (w 0x1c4968445089e 0x60c24d80510116 0x14bc454858b1452 0x2941fb8a050a56))))) (q (q (q (q (w 0x12441f805b0156 0x28ac3f741df808e 0x10e439088a1113e 0x16c0458071107e) (w 0x9ee02380490156 0x1c84257826d0fb1 0xe5413d8b470872 0x28a40c181df0742)) (q (w 0x14ac29788a90b16 0x12441f8047000e 0x2ac02d805100e2 0x126c1fb8a05014a) (w 0x2962ef888a80a3 0x1d9402283e5035e 0x11612380170da6 0x1144e985951115))) (q (q (w 0x3ec20b81630172 0x26c3cc8b370db6 0x1c842578adb0f4a 0x22b451540458872) (w 0x1120c1c08b0cfa 0xe542fa85ad080e 0x2743208643072e 0x9b40c189db125a)) (q (w 0x322c21c8721095e 0x1acc35386ab0b1a 0x1434215849b00a2 0x20fc02380390006) (w 0x2ac02d80710092 0x1352001c3f7140a 0x12bc13681831362 0x1acc45484390e42)))) (q (q (q (w 0x2b2c50b852d0a4e 0x20fc02383f70006 0xe02d80710092 0x107c47a84a51421) (w 0x28a42f78d370b16 0x1541fb86a70c2e 0x1fea022c003009e 0x11dc3fe8a2b0a2e)) (q (w 0xe5c13a8b370db6 0x40c29c8c7f0312 0x4b4087804707ee 0x16240018133009e) (w 0x146024883f008a 0xc099804518a9 0x11c4294055808e 0x16c4777851680b7))) (q (q (w 0x216c07d81af0da6 0x20aa04ec21f10be 0x3bc04e885d0c12 0x1e640b1801100b6) (w 0x2cdc04d89050db6 0x43c01c842b00aa 0x144024883f025a 0x11c0018133008a)) (q (w 0x2ae15582fe80b7 0x217404081af013a 0x1ccc381816510b6 0x3ee04d87990872) (w 0x20ac13882a30351 0x56c04e84af10ba 0x1e6407d80ef01e2 0x10e404d87210dba)))))))) (q (q (q (q (q (q (q (w 0x16c429816d00aa 0xe4215804500a2 0x43c024883f008e 0x281c0018133025a) (w 0xe1fb8003009e 0x11600188d30011 0x14a2023cab51135 0x1cba024c6a3094a)) (q (w 0x14617d89cf0556 0x287202ac17d1111 0x2e8c585405b89ea 0x3ee65982c6813b) (w 0x5a40ba805b1039 0xc14444405b80aa 0x207427c89f502fa 0x16e3aa805b02ea))) (q (q (w 0x40e04a861f1825 0x36042ed822d0409 0x197c57a412d87ba 0x37b4402415b8b12) (w 0x5b60e3896882cb 0x5f66af88e516d5 0x60e2668b691cf9 0x119c2ff82250439)) (q (w 0x16244f786b88313 0x174c0d28213046e 0x2e8419683250652 0x5d42aa881d0382) (w 0x29ba0d4c2c10d4a 0x77e43189c90b3e 0x1a9466a85e514dd 0x1a1a10ec8631956)))) (q (q (q (w 0x239c41f822d810a 0x1d0c457816300e2 0xdac11d8237904e 0xc3c10e81a5196e) (w 0x2df408789c903c6 0x77c2c441e390c6 0x77e0f188631956 0xdac11d810f046d)) (q (w 0x78e1098cb7146e 0xc1c10ec30f0f35 0x9c61b582c1046f 0x69c11683fd04a9) (w 0x7dc5d0830f1392 0x1a9441f8271195e 0x2f24574422d8582 0x7145c68c6b10fa))) (q (q (w 0x1d0c4a389c912c2 0x28dc1b5810f104e 0x69410581e306c6 0xc3c0ef83270656) (w 0x1a9419e842b1742 0x6a4343822d0582 0x25f41e3857a8353 0x2d7c43e41df8856)) (q (w 0x218c438878f03c7 0x214c0bc809f0352 0xc8c0c188a2813f 0x13fc1b98189103a) (w 0x22c463d889b061e 0x9dc03b88bb1b9e 0x5e404f86c9107e 0x6a4761887d10c6))))) (q (q (q (q (w 0x2d7c431409f90a6 0x5d40d4818390fa 0x2482116c911103a 0x4642a681db0452) (w 0x31ec560879b030e 0x77c1eb818f1066 0xbbc116807118fe 0x3b0c43e862110c6)) (q (w 0x20740ba86110352 0x337441f41199222 0x31fc39c879282eb 0x21c44be807117be) (w 0x3b0c0bc812b02c6 0x18840d482ef013e 0x27e59b86db0c26 0x13cc0b481511145))) (q (q (w 0x2c3426e857509ea 0x4ae310802f0462 0x4aa04fccdd013d 0x27c40284930232) (w 0x5a4586409f8c26 0x33cc55e81e30a5e 0x218c4388bc9010a 0x206404f883f10fa)) (q (w 0x39fc402412b8352 0x218c09581190e6a 0x206444d887d0352 0xd4a04fc09f107e) (w 0x46630c82a519b2 0x2fa2095c83902dd 0xbcc482415187c2 0xf4380416f8a9a)))) (q (q (q (w 0x15345738b5f06de 0x5e618883130552 0xefc00685330169 0x3e407b8161119e) (w 0xec39886ef0ef2 0x5dc35782fb11f6 0x48456240b581da 0x23140b088cf001a)) (q (w 0x1b6c3bc80f90296 0x3607681770dde 0x484299864914ed 0x1c94361838d0566) (w 0x12fc06a86e70dd2 0x3dc1e1800f016e 0x3e169817701f2 0x14cc1de80511249))) (q (q (w 0x58446781210026 0x22bc3c8814b118a 0xb4c00786ed0de2 0x1cc439d868f05fa) (w 0x3b405a800d0fa6 0xf7a006c4e702ee 0xa4680400f88aa 0x14603d884c8053)) (q (w 0x26b203dc30f0c95 0xe2c54882d50782 0x2d63a1878b0712 0x2de6288b691561) (w 0x3562df815f1749 0x3de6288b691cd9 0x3de07b82e7016d 0x20a207cca7918f1)))))) (q (q (q (q (q (w 0x31f20afc9ed1266 0x1b6c3bc8b0f0aae 0xa64205856e82ef 0x77e59b876f08a2) (w 0x296a116c58d1641 0x14cc4a04271852a 0xf645e1427781d6 0x1d9c1638299073e)) (q (w 0x3ac13b817f0f16 0x138437f8b0f02b2 0x1e3213bc45509ca 0xa0c13f85bb0bf6) (w 0x18b411980b484f7 0x1d0c13d83890c5e 0x143c3cf8163115e 0x2bac498817f0e0a))) (q (q (w 0x1dc43c887bb0532 0x115427284e104ee 0x33a42fd862c84ef 0xde213dc7710f76) (w 0xe2c18d80f5117a 0x9ec3a586ff0712 0x18bc37a814a81eb 0x2e0c36985bb023a)) (q (w 0x1e7c1cf80f50336 0x2374382874d0e7e 0x138429a85330ea2 0x20c03f845509ca) (w 0x252424840f584ee 0x30c37c419b82fe 0x2e0c0a540c381a6 0xb4441340d3961e)))) (q (q (q (w 0xf3a13dc2af0636 0xb1a14ac0830736 0x1d42151c8ed132a 0xa6400a83b70d86) (w 0x2c3c08e850f075e 0x3ce36380f2855f 0x2c3c48988bd0106 0x114c26f89668567)) (q (w 0x2cdc36d8b0f1c26 0xdbc0eb8bb08597 0x20a4054892306da 0xb7625e843885a7) (w 0x285a0c0cd070301 0x1d72179c4a70252 0x69c17f431b8d8e 0xde62a1837e864b))) (q (q (w 0xdfe26c8bef09b5 0x9a413581e91d35 0xe366df870684d3 0x33a43b4897503c1) (w 0x98e131883e875f 0x12741dec6750cc9 0xf06048883e877f 0x13541ca80cd1cf5)) (q (w 0x214a06bc0d71352 0x2dbc5b043c38e0e 0xf1e26c832d0d3e 0x1af21e6c291107d) (w 0x9e416e40fb81f6 0x136465184da879f 0x506581814087a3 0x1e2c3f489310595))))) (q (q (q (q (w 0xb2c48243d98926 0x1b6c3b78533055e 0x115459b84e30ace 0x225402d886b0d7a) (w 0xfde0418c1687cb 0x145a1fec11d1209 0x2a22009c013002a 0x2ac220fc0410086)) (q (w 0x25da173ce6d05ce 0xa2c41f444383b6 0x82e105883e888b 0x20fa20dc41b107d) (w 0x43441f444793d6 0x11461b78388821b 0x20fa248c26d0715 0x24ec35f44af8e92))) (q (q (w 0x1306554883e897f 0x20fa273c41f02c5 0x23a441f45199296 0x14e6595883e8a6b) (w 0x21ca2a7c6d10e21 0xe0c61345558f9e 0x3baa2bdcdb90acf 0xa2c30543bb8776)) (q (w 0x21a435e888c8517 0x167e22e85148afb 0x6da2d8c26918f1 0x262412945bb9c2e) (w 0x172460d45df84aa 0x71c07c85b08bcb 0x15bc216816681f3 0x58c03880f882cf)))) (q (q (q (w 0x38a216cb370db6 0x3b0c21640e389ba 0x155c16545b18c1e 0x1de449888611082) (w 0x384c2b142cb966e 0xaa416945fb88a6 0x228c0bb885285a7 0x1b6c0b1890502ce)) (q (w 0x3b0c4448167966e 0x16c62d88adb12ea 0x32fa301c4dd17d9 0x2140c146098032) (w 0x1b7c0dc4183907e 0x1c3c2dc866d06da 0x1b1c3d087591832 0x9cc00b86d30d86))) (q (q (w 0xf9c00c81068b73 0xd142c187530da2 0xb2c42c434584aa 0x16c2d881828597) (w 0x24fc429418390fa 0xab419180f28b07 0x31ec4d2838d0f36 0x20c03f87e90b06)) (q (w 0x228c56d873716be 0x264c038883f01f2 0x183c431812316be 0x12620c1c05b0306) (w 0xe360c384b30002 0x226c1ee81e113be 0x12660918b5f0106 0x25d436d8b0f10c6))))))) (q (q (q (q (q (q (w 0x60c1b98adb166e 0x63c485418380b6 0x60c43e44b38906 0x160e5dd8b608307) (w 0x218c2d8cbf516bd 0x2bb20c1c18310e2 0x1b4445c86bb06de 0x1e54394460b8d86)) (q (w 0x2a144c742b18562 0x33b40a780090126 0x60c43e462d8752 0x1874216418380b6) (w 0x1dbc41f82af0c63 0x2cdc2af856f0db6 0x216442f84550d7a 0xabe42b885510c2))) (q (q (w 0x20fa324c1230859 0x48c4c9442d885a 0x264c318883e8cbb 0x20fc0e380e28cbf) (w 0x21cc22a86bd0abe 0x38e432887b10f2 0x1922332c12313f5 0x38c332883f0c3a)) (q (w 0x402071c183055e 0xb2c3cd84370542 0x216442f84df0152 0x2154430884115c6) (w 0x384c366415782ae 0xdb401e8283055f 0x2bbc5af87e906de 0x2274154854d0a16)))) (q (q (q (w 0x114a165c12310a2 0x4e21ecc3d909c6 0x2c7406b84ad098e 0x59a09cc18b09aa) (w 0x21c40918b370f02 0x59e0c180e302ae 0x1fc229c283053d 0xdbc0788b5f0152)) (q (w 0x220c154815f11f6 0x219c4238965110e 0x60c0ab812302ce 0xdac09c415781c6) (w 0x1e6c3b187f70a5e 0xa142b784dd19c6 0x115435e83170e96 0x21cc42284390152))) (q (q (w 0x55c432887b10f2 0x197a071c18301c6 0x121466441398246 0x1afc4118631107e) (w 0x48c21c8b5f0e96 0x60c431813910da 0x60c44f40e381c6 0x214c22980a88273)) (q (w 0x1fc04183c306de 0x48c165813916be 0x21c40c180e310c6 0x11840f940e390fa) (w 0x2fd420b4157850a 0x20fc04880f882bf 0x186c0af815d079e 0x218424981570fe6))))) (q (q (q (q (w 0x57c5fa816282bf 0x217c42c8b370db6 0x323c4708a1a82bf 0x263a0b3c85f0fe6) (w 0xeec048858d0bce 0x4f2165c61b1a72 0xb2c41f8b4f1222 0x60c0af885f02ce)) (q (w 0x1c44b8413d81c6 0x59e333862682bf 0x21f409e85b101c5 0x60c2d8885e827b) (w 0x189c42c42cb81c6 0x16c41e1c86115c6 0x4f40718bbd09ba 0x199c1e144538596))) (q (q (w 0x211418b81668787 0x114c43d887910e6 0x59e09e80e30306 0x1fcc229c09109d5) (w 0x1a34263c83f1436 0xb2c451884115c6 0xb2e071813d02ce 0x2d7c275c07109d5)) (q (w 0xb2e0b380e30596 0x1fda2f3ca1b10f1 0x1a3441f85e708a6 0x21ec43c8845062e) (w 0x38c09e81670596 0x1fa2071c05b0306 0x2d4317413d87b2 0x187407c40b588aa)))) (q (q (q (w 0x218a165c07102cf 0x21f4438865f0246 0x6dc078854e87b3 0xa0c0c386cf086e) (w 0x20a434683dd04fe 0x2104571885d0152 0x2c3c399874b10c2 0x2c3c24c84390dfe)) (q (w 0x2cdc3c084390dfe 0xdcc1ec887d10e2 0x4e6071858f0272 0x188c2c2822b0bb9) (w 0xb5c35f87090daa 0x1f343d289670eb2 0x116c22e85310e96 0x124c56d831d0642))) (q (q (w 0x189c28a84250872 0x218442c866710ba 0x2fd468442d78b1e 0xb5c316883f04f2) (w 0x38c0c1889f06e6 0x13ac68440e38272 0x48c318883f04f2 0x60c071889f10c6)) (q (w 0x7fc4de40e38272 0x38e071887c85af 0xf0a229c09111ed 0x2b8c42f868d098e) (w 0x4e40c188611082 0x16c409c43c381c6 0x114c3fb43c38786 0xc5c3468a1b107e)))))) (q (q (q (q (w 0xf0c43d8879108a 0x16c0c1813901c6 0x71c2c1816681c7 0x46c2dc83448273) (w 0x105c59b876f023e 0x9bc13984390e42 0x21c42ab81df1326 0x1d2c1a184930f16)) (q (w 0x238c44484390e42 0x60e4ec820682cf 0x2cdc28a876f0c05 0x1efc0b3420788ae) (w 0x2d20b3c99315b6 0x19b45ae40b58f62 0x1b0c3ac8905017a 0x1efc36686d51c02))) (q (q (w 0x1174040807d06de 0x2b6c18e832108b6 0x2d3c2af83cf0d62 0xf0e22a855e868b) (w 0x114e30a893901c5 0xdbc1b682830b75 0x9fc1418af088af 0x2d222dcaef082e)) (q (w 0x57a05ac74308a2 0xaac092415f889e 0x21c40428b5888a3 0x1b6c1878c79107e) (w 0x117663d8b370f36 0x391c08a89ed10a5 0x31ec21c879b0dba 0x131e22e849990c6)))) (q (q (q (w 0x2222116c4530459 0x1e2c438889f1a36 0x131c2a1822d0926 0x15602a852f01c6) (w 0x1664c7805911b1 0x100414883931871 0x344402c80530132 0x43c66f85290a4e)) (q (w 0x183c5938631165a 0x153c0dc40538b1a 0x46c48a81d7002e 0x2145a489d3023e) (w 0xbbc2c781670cbe 0x5e43884390e42 0x149c1eb8bfd00b1 0x43c1cb8cdf10ce))) (q (w 0x18c452f81c700a6 0x14344518017107e 0x1542c6860f0c42 0x114c59b876f01c6) (w 0x1790c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,14698537099),(6,299610809315756342266617364505),(7,619036216079455509444397629454),(9,517972787932028935),(11,5030634338628280970365066516783136),(15,71939572589096243238879400),(16,119856365101171),(20,34760565381062160053256230),(21,62871559003791606865297543),(23,121510666289266),(25,4827783000353563953551885137477766),(27,16846266539),(34,1058466873409659014),(35,579374074449802197961141338130),(36,120960977158258),(37,61057284826165919385501835),(40,8855274924974552252467),(44,4827792911430439417477007263711374),(45,33),(46,1035928528602734689),(47,8781587041621451612299),(49,72845898136035275971076235),(50,8707705472140105195665),(58,14352854951277199802385),(60,1117005966950203407),(61,12415533088),(67,109412029908202684592807978),(68,61057211016662830317445259),(70,6457139642003507781767),(77,420),(78,8855491120853323202574),(79,8892366595151988449394),(80,1053956124540297330),(81,7969822186296535294095),(82,109416420787237731149889578),(83,136903090692231),(84,66524144861216),(85,11437499269896189689875),(88,1085468127255675049),(90,8356649896469834682729152777682976),(91,1121530463808970928),(96,28110587807869520008265734),(97,710602367484690443780088840211),(98,544757697290793403921059741836),(101,8486488647446805201010),(105,123623217003076993924939801),(106,75264524673637911385997427),(107,544758906659244802677180358801),(109,959364587500806291),(111,108203325485551235583762470),(113,136354945777850),(121,1992356458997280227334),(122,163354313536536892450099339183269479710745),(123,1121528813870031024),(124,1071983717189542030),(125,100949475338875344068542478),(126,1117019163707097185),(127,75564800543959785588080774),(128,279803768687307354207523602481),(129,13892968583),(130,959382729845317768),(131,1504245711217672239),(133,972877036053012616),(134,1121523314097201198),(137,15090724712026558668814),(140,129204898619527),(146,27203745788116975902408719),(149,1080966175620202543),(150,60149737269758787654810196241998233606),(154,614091105900306089425457766568),(156,69823066979073350924632179),(157,123709286916303),(158,36573585121563832947761184),(160,118753430560794),(161,846779546564911218),(162,1747458235386396716),(163,8855473083357954695207),(164,137453652058266),(165,157232310468630),(167,8634008573885799587975),(168,13355924648407215857675),(171,15200662114420499152913),(172,157232310435854),(173,1053967119388041330),(175,7711383090889526345754),(176,1585320401323098144),(177,157232310468622),(178,9187564047073665196048),(181,67707889498576275437781052),(182,9187564043223428407471),(183,2213875032562933694490),(184,15772377134),(185,9150670557277851451599),(186,15771516974),(187,8701453330775956303823364344250391),(188,2332739575213509968141142381035546),(189,436897547668373521),(190,517972787999858726),(191,1585320401323032608),(192,594278926746589194618074308696),(193,32038231518424478720802822),(194,53332421509149),(195,50032745381907),(196,619042866094327575228334948466),(202,9224358427989453955211),(203,65894057930196371574030368),(205,19109620060948193127764428518724943878),(206,222104838832168),(207,8671005642625155195053),(212,12550856818),(213,31131758528153741401669642),(219,767611684168065468537604784168),(224,842273747042017394),(230,1040455770481967273),(231,2951834876848168452113),(236,1612345298024603689),(239,436892599731879950),(240,12765628834200420999227),(241,119850727112718),(242,75566719221539875948454023),(246,9187518998981891260583),(247,119860660068467),(248,74962256325246109491863718),(249,124523824041332732282142752),(252,117276946601783268303298598),(258,17531121683048928624328710),(259,53331615809553),(261,102815948431406),(264,9150404794864540024864),(268,9224430507025914781835),(269,8855509141299683352715),(270,12415631392),(271,4243233054552609906714),(272,1126034057664290930),(273,103916332548273),(274,9224435015573411848331),(275,1058470171944280203),(280,1085491220020134002),(283,100617259810848),(284,1121520014421336178),(287,1121528813870252205),(288,130304812982440),(289,131957033582760),(304,9150666050926625734753),(305,792727004046802990),(308,8781483443984602022030),(312,1085494517749325969),(314,1017933924792713330),(315,19940712101628038555366527995339808782),(317,792374110107909430037184716818),(323,4543804506497413293108400376414352),(325,8892366574258851537069),(330,1504258905692782599),(331,120960977428627),(332,1504246261309063182),(335,146093548989188213653976989702),(337,6774919089568719059797132448415758),(338,15973834866),(339,136355885252797),(343,2029376059480614297610),(344,34456378341592113434738703),(345,708129208448485055769109266450),(347,101167352160403),(348,100617462112370),(350,102816485367922),(352,102816619585650),(353,100617327632498),(354,124257364500594),(355,1504246261309030414),(356,819754100241612915),(357,127005875363855),(361,53175407677990017190696068302084767760),(363,50180527311265766704083018114509692972),(366,26391433445390),(371,1121528813870317749),(376,61484056204830836598152633370943086636),(377,1058466322848129171),(386,123709554925713),(396,123709890978002),(397,179771359182854),(399,25841274978329),(402,1396207697397170198),(407,136905573703833),(409,9187523502580377649304),(410,1116994424628740273),(411,136351858475160),(412,30789479956497),(417,792372901218956279758641651726),(418,36574249303439573898354720),(419,1072173342002614473207792746519),(425,837770147750010995),(441,15772475506),(444,8670956115675248304242),(447,119860056178803),(450,127008761307337),(451,8486434621845811880075),(452,175925887369248),(453,175925618933792),(454,282278439840054003673600180230),(460,2951834876848168452110),(465,1121523315976560841),(466,9224412488779315757194),(470,1035946673229332647),(471,32342123351451900773449787),(477,74962256325246109491847343),(478,9187514493733734596722),(479,1121522765348094066),(480,113809185431598),(481,4464621025927220289568),(482,1121528813869990002),(483,616566683083127464639046238323),(484,71939609680759817162260527),(486,132503030603822),(487,62125561348110),(488,130855776862350),(489,123708950945945),(490,68010158000120707742744718),(492,8523377660034761023520),(495,619036216079383442504510865422),(497,1558304301049856011),(498,594281948618033539962173612087),(503,1013431426018943090),(505,927843788289327131),(507,1842015682263474191),(509,132505044328587),(510,50029926727699),(511,71032730812578761746538634),(513,71939720325195463675461770),(516,1630361895557537869),(520,4021867634162894471208),(522,1040448076048302222),(523,2147663886),(524,616566986126374229275498168472),(525,8892172917275247042606),(527,58830448975883),(530,53332488683552),(534,8781690611208070365210),(537,12987016787981636993041),(538,1288061931168702486),(539,30790016974870),(540,432),(541,132506251821089),(542,9187559539076864057458),(545,1360118426701742121),(546,132503030833198),(547,1058448728111824942),(552,2332699957505438474630911179841551),(553,136355214319802),(555,51509877001508909023715161316379729966),(556,123709823361177),(557,4169319977468205203478),(558,8523323605843914752032),(559,905332938857717908),(562,1013431426220671090),(564,1121523314701451409),(565,544750442739634438176733528204),(566,1085496166949920910),(567,116562259992721),(571,1288055334098911249),(572,123709286916241),(574,132506252378321),(575,1121520013012082833),(576,132505379938449),(578,15100780689),(579,1008923428546789520),(580,75264487703576477149823091),(581,12322934001327489499150),(584,175933739171872),(585,413),(588,9150422830156656566304),(590,14295916658),(592,8634067138824910782578),(593,117112149532786),(594,14698569842),(596,14161174642),(597,120410684416114),(598,981901281160478835),(599,9150666051479267237934),(600,1071971074416402571),(601,8892402623946188628113),(605,2250768520160596983833),(606,1950085030084870158),(607,13024441748165763760160),(608,1058448727105191982),(612,75264524660127664743071961),(613,1035928531555631151),(614,136902889504882),(615,465519862336850895076083253388),(617,1080990919330226329),(627,10552019549200209526795),(628,4427619444241717592088),(632,100957333674368742474727496),(636,14564294809),(638,1121528813467697312),(639,132506251927705),(640,136903761952921),(642,69521278381151396682121331),(644,1121523865396904051),(645,32438948806682),(648,265743168031686678),(649,1504253408134668358),(650,53332220182560),(651,517972787932479526),(652,1085462629361762350),(655,53330005327897),(657,75264487744115471537471603),(666,1121528812326428718),(667,1837521980522823709),(668,1058470170803527726),(673,121510733349021),(674,15772475611),(675,3579082725449796026397),(676,827014676446789737160865398798),(677,10552519497145680920590),(678,32989308665882),(680,1040451924406165709),(682,1008926175781453851),(683,12987052816778052313120),(684,6510051384),(685,123708548259985),(686,9261346482380917030961),(687,4464621025927287398432),(689,117269752542751101043810383),(690,123709890977999),(691,777461105199508220569635397678),(692,481918149437308975),(693,26391433527334),(694,1085497268072366281),(695,53332488618016),(696,6936818041063652671602),(697,1085496168560328873),(701,6369444173131509738296707431907350),(702,72544035606949261717733408),(707,129208120270962),(709,15436898419),(710,15705333875),(712,916183835901548323717679693874),(715,1085463728873414795),(716,9187528014429362528439),(718,463901001410535438),(719,508960090112991264),(720,127008828440743),(723,9224426000128558121099),(724,11437526324480443850790),(730,69521019991610430659281011),(732,90553455227922992405824350100167018017512343820451850),(733,6287799533827022899667315317899304),(734,15053083657681976754216),(736,1071985368805884019),(739,127008761045127),(741,9187564047073933918377),(742,72846562295386971605172393),(745,9224489053819258683506),(746,1071953479747092526),(751,91282754872004453815599118),(753,517946396499173398),(754,9187564044325758935197),(756,75566645434563579969175720),(757,1080993118353318063),(758,1121520016971923656),(760,436899196801646618),(765,2170458016069233068411839047720970),(771,932341891634405515),(772,3357663246469174509575),(773,792318197325546644250522894342),(786,13651108582383788711955),(787,4464621025927824343072),(788,1657386792527921232),(789,1657386792527921200),(790,579425761895353477014723354738),(791,1657386792259289136),(792,1040432130980839450),(794,66524480462880),(797,32989308600349),(798,8892402628897749311664),(799,14697775193),(802,323987697690282520023048404599917402964110),(803,75264524642104469267742834),(805,3758489632),(809,138005152817266),(810,123705863839768),(811,71939609680759817162309800),(812,134704335839346),(813,75566497788542397917061258),(814,409871000759820320),(815,1040432124538388506),(816,9224493557420899377266),(817,1126034062429274226),(818,927791554977194016),(820,1126024165750882418),(824,1085468127255666827),(825,112443752355270242096021554),(826,136905641074802),(827,136905640812658),(828,1121515068766748853),(829,136355885252723),(831,8523382169133691535474),(833,131953543487632),(835,102816619053134),(836,824244503044833341),(837,1693419988130267192),(838,544997681010171936),(839,1693419987324829752),(841,1126036261452791922),(848,16846250098),(849,16846119026),(850,16845856882),(854,1130532163961700467),(856,62126433886240),(859,544997684231733304),(861,1441218403963764753),(862,508960090113040416),(863,11806956639300933353504),(864,71032730817071915208122522),(865,213856219643910),(866,4827785482278861670450123736801302),(867,216055242899462),(868,16778911919),(869,218254266155014),(870,213308745809960),(871,34456636623030742931537938),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,9261387053816064991401),(876,9187577558973267247304),(877,3514655),(878,3547451),(880,75264524655623515695136942),(881,23575750664013640577925126),(882,216057524879400),(885,136901480063090),(889,1071953479478657070),(894,136905573728409),(895,3547423),(899,517946946456313882),(901,15973703867),(902,3186983),(905,3186987),(907,14905446625006609326090),(908,36574212409954727564607520),(909,71335294344907842708373691),(910,463901001343385614),(912,3547439),(913,136904298856608),(918,1080990362527006776),(919,3099395317538511470598),(921,3547447),(923,3416379),(926,2250764014361208225820),(928,72846377850447738093035690),(930,8670987648569691291822),(931,4169432579003828797472),(933,3547457),(934,3187015),(935,16040878255),(936,1747449987975569480),(939,9187559533578030284881),(940,224306009833544),(941,1058466873409683663),(944,3187019),(947,3383631),(949,72845455409661261185933454),(950,3481935),(951,3514703),(954,15101214873),(956,3514721),(957,16711884824),(958,1053965472738427036),(959,13490135175),(960,3514715),(961,16175194158),(962,3431499767861029175324),(964,68010231737543660301041803),(967,9664323599),(969,614091106047884545614090428616),(970,222654258888719),(971,1053957225595887754),(972,3449191),(973,4026990624),(974,960749673774033640112840310822),(977,708167596529302821601418797088),(978,3416427),(979,3481963),(981,1121515066619011186),(983,614091106047884545614090436808),(985,124259512238194),(986,1121528813467607154),(987,1071960626908471438),(988,1099002566443196530),(990,10201014327),(991,3416435),(992,3449203),(994,61479228978963046655519744161149763624),(997,175925820325917),(1000,66527433523256),(1002,65289816399338940839116936),(1003,7600896313664087523350),(1004,1085498366912733360),(1005,132505043869831),(1006,1121523315976298665),(1007,1441283825912373280),(1008,86446239810705904330080278),(1009,123709756219506),(1010,9224214308953087246490),(1011,544997684231667760),(1012,50031738748950),(1014,16779190318),(1016,927841588460568591),(1024,16106528815),(1027,819740904289173527),(1028,1288072927291637782),(1031,981884784526180375),(1036,16175161458),(1037,50029926785038),(1040,1040451374582743155),(1041,927827290380279867),(1042,9187564043225642967215),(1043,175925887434784),(1044,1441218405239021600),(1047,136904701305001),(1050,8855491060922825105507),(1051,12766200861180407021594),(1052,1080966175620202523),(1053,11806997166751857737760),(1054,9150639005139001606187),(1063,1040455772629491847),(1083,136355885195379),(1090,70730646958599258543751206),(1095,69520097640890996618215539),(1099,8486515705333084176584),(1104,11677204497),(1106,70730425516595134570651674),(1107,136904701501644),(1108,127008425763018),(1109,1071970524325290126),(1111,3383583),(1113,121502545149984),(1114,9150621011627119288416),(1115,9150621011629736509529),(1119,1058459725644046478),(1121,1504321028166901774),(1122,1288082823433101326),(1123,824191721117319194),(1124,1657386792527863825),(1125,3383599),(1128,193520556769360),(1130,3579064711049474424854),(1131,16711852146),(1133,9187564043225643245683),(1134,1837521980254421017),(1135,127005942538286),(1137,13824811023),(1138,3481959),(1140,1121528812326477993),(1141,3579082731498519478331),(1142,827016490425324027076103684110),(1144,8781587041620982087819),(1145,74962256325246109491986630),(1146,120960977551474),(1147,15503843470),(1148,1121499123834781831),(1150,16779108398),(1151,1085484072321990795),(1152,1126024162059640946),(1153,1058448728514674830),(1154,2147696662),(1155,11142297321521979711530),(1156,1441214006924009504),(1157,8892402623948336267424),(1158,9150670557278187004109),(1159,136901681406105),(1160,123708950913169),(1161,1288079525166710798),(1163,15033565217),(1164,1035941174395953286),(1165,1504246261309030447),(1166,842271545871089778),(1167,123709621198871),(1169,1396182408629731366),(1171,136355885252793),(1172,1130536013192077488),(1173,1712329),(1175,1121528812863414441),(1178,1044962122311065775),(1179,136904768422041),(1182,1288061931168702478),(1184,29319734988387194905903110),(1185,3449143),(1186,120407060603014),(1190,102814874558598),(1191,1013431426891784399),(1193,1013430327178403985),(1194,8080516178031825715357),(1195,3481903),(1196,1053921485226065969),(1197,3383607),(1198,2629943),(1200,127005875388591),(1201,127006143799410),(1202,1117015865104793657),(1203,213310893555784),(1205,62129386946608),(1206,842269349062525062),(1207,14698610835),(1208,3579064711049474424846),(1209,34155733468823776454246414),(1212,136904835915888),(1213,1071971074416648334),(1215,1058442131310518414),(1216,63779392602162),(1217,931005871798895180185370263648),(1218,127008291545235),(1219,1121528813870252208),(1222,8855495625552529318035),(1223,1040432130981970062),(1224,71031328720404376762794099),(1225,43433863675930),(1226,8855419053355559501905),(1227,13208413754460270542886),(1228,9187564045425672847533),(1229,8634112177563386011744),(1230,116560246309013),(1231,1008926173768187931),(1232,8781492448984833335435),(1233,932347939015483531),(1235,14497259667),(1236,14295441555),(1237,614091106047884545611942690984),(1239,102816686727315),(1241,14497259634),(1242,1085497266461343889),(1243,8855495627750747005067),(1244,1080987070167130256),(1245,1071971074416164999),(1247,11807033199947459985440),(1248,14757908699015465558034),(1249,15975704552955713945614),(1250,1126002723596443802),(1251,846779546565034098),(1252,102816619479154),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1256,13208332681418425950255),(1257,11142315338119445266446),(1258,136351656902713),(1259,2213875027614258954266),(1261,132505379938511),(1262,9224444022773874122891),(1264,9224444022773874024587),(1265,11806461172968749006865),(1266,1117024661197414432),(1267,1126020316923388051),(1268,1121528264047124633),(1272,55012618834602977764950150),(1273,8781442908838840983698),(1274,1277985),(1275,1085491220020134095),(1276,131951059410991),(1277,113252852039706),(1278,70730204160225928132247598),(1279,116562125750425),(1280,15101190345),(1281,123708951331019),(1285,116562125750471),(1286,69521278381148097542848667),(1287,14094229639),(1289,1013411081966788756),(1291,1058466323049865370),(1292,1720521),(1293,7583760401),(1295,74962293218737005958660296),(1296,13288824979),(1297,43985767284783),(1298,14094557319),(1299,136904298930380),(1302,121510196502728),(1303,1121523865061326963),(1305,123709890977992),(1306,792299458421976331781299970054),(1307,842273747041992818),(1308,481917599077490714),(1309,14698610802),(1310,13691830425),(1311,1126024165952209010),(1312,1121528813467689120),(1313,136905573990569),(1314,1126020317460406426),(1315,113812003766318),(1316,124807925784691),(1317,56826413423925238221193362),(1318,932341341542989970),(1319,136903895752818),(1320,16711950546),(1321,842274297670393994),(1322,1058448728716075162),(1323,581897712522198554209873453171),(1327,1040455772025577647),(1328,15052980063343929983001),(1329,7626978365444732941555844298047513),(1330,130875001411683891921813526),(1331,8892402628897749573840),(1332,9150638968851158327395),(1333,16779190503),(1334,8855274856800871374880),(1335,15973441650),(1336,15503868111),(1337,932341341543014542),(1342,1085494518957400233),(1343,13577348635934797389872),(1344,136904768463029),(1345,10200997911),(1346,70730204160225930347110542),(1347,16779141327),(1348,58830449360938),(1349,950359589014364275),(1350,8892389088408227872910),(1351,12987016787981905428497),(1352,12987016787981637378080),(1353,1071971074416656519),(1354,33853797224871843798065196),(1355,15772475579),(1356,11142914413086481178641),(1357,74962256181103973447884832),(1358,9187577558973267321032),(1359,136904298954960),(1360,1720409),(1361,792729752825872427),(1362,130307229155533),(1363,13208413754460270772294),(1366,9224493557419087405170),(1367,69520872399636293500321838),(1369,43433930907680),(1371,1020135438933372122259253362713),(1372,11585037213481465954351),(1373,1080992019110232231),(1375,9224430503728185491661),(1376,4026925088),(1377,7464226349789387355817909219360840),(1379,16779190507),(1380,1121530461929537689),(1382,75565981279710535220428946),(1383,9187514500330670375112),(1384,1062978719843836079),(1385,4132561606105499009064),(1386,1121528814205984976),(1387,1288072926284955665),(1388,11806425144171730042905),(1389,416),(1390,621521164245916521515055440043),(1391,9187564043225643262066),(1392,9187302805306506182800),(1393,1116994974383554617),(1394,1080983769819512859),(1395,517946396431958042),(1399,355816809846669344),(1401,792375319070627035314632597536),(1402,15503868039),(1403,9187564043226247241842),(1404,1071973273439445127),(1405,16779190479),(1406,9224457533571481575594),(1407,126457662824562),(1408,75566719235055623102767306),(1410,121510196109427),(1411,1666466560019808338),(1412,409860005374984217),(1414,132506252443808),(1415,1288079526508888075),(1416,13288284243),(1417,100063678693408),(1418,136905372786895),(1420,4132561606655254822952),(1421,72844680538322124993282214),(1422,15503917257),(1423,32038784983802034270830602),(1425,15973834939),(1426,1121527164602958025),(1428,1040434330542137491),(1430,824254950284402785),(1431,136904701649103),(1432,1085496717980950733),(1433,1121520015696437393),(1434,1121528813870399654),(1435,428),(1436,1630361895557636173),(1437,36271648864101102147436584),(1438,132506655088754),(1439,1058466322848276615),(1440,65289816507440175504367752),(1441,74962256325246109491724454),(1442,1103501769634365555),(1443,75564763627946491797192819),(1444,43433863675926),(1445,1080987069696835665),(1447,62126165450784),(1448,1085491220020101280),(1449,1085496168560730313),(1450,1666466566462398514),(1451,131947905556559),(1452,1288131758478589966),(1453,16175161563),(1455,50031738748942),(1456,837770147146121331),(1457,9224214311701463752858),(1458,589330187723301519778324537516),(1459,1121528814004502732),(1460,16711885004),(1461,424),(1462,8781717648759559110798),(1464,1121528812863561843),(1465,127008291283058),(1466,1085496718383653081),(1467,1121523315305275545),(1468,990912325082046578),(1469,75564800543959236167942259),(1470,102816619380850),(1471,136903225057395),(1472,17531343052985563827470346),(1473,224851805790218),(1474,7464516063426319077055730043969607),(1475,102816619479187),(1476,1612416766616059942),(1477,108208048433055081739894822),(1478,1053962721274683506),(1479,1035930730914758803),(1480,932356186829086859),(1481,75264487744112722489966707),(1482,1085496168560664777),(1483,126458535723155),(1484,1126030213669077197),(1486,1441214007192444960),(1488,102816686727282),(1491,127558852821199),(1492,9187491978484242825330),(1493,1058462474557808840),(1494,481935193277063238),(1495,1085495068646301872),(1496,33851841631294956146851856),(1497,14497210503),(1498,9187564044322335940742),(1499,112443752355270242096283730),(1500,1121530462131069129),(1501,113259563843727),(1502,15503917263),(1503,8486484171884657164403),(1504,12766200861180407791708),(1506,224857711607857),(1507,13208413748962376736809),(1508,128657490829387),(1509,1080992018774827176),(1510,121510599155912),(1511,14496718962),(1512,1126036811208630386),(1513,986399381619105906),(1514,8892402628897749467339),(1515,172627285393437),(1516,34456525938062699905761286),(1517,9187564044874642219212),(1518,72846525437937515333279914),(1520,17531416866987303042629638),(1521,6936818041062712983666),(1522,886437913989574825051809439842),(1523,8117553796213210562703),(1525,1040455772629557383),(1526,1504321028166901777),(1527,981904029939548275),(1528,127007485812883),(1529,1117024664487215311),(1530,15503843343),(1531,175925618933789),(1532,1117024661197946937),(1533,1080977167783157775),(1535,134704738500723),(1536,8670811987840976789619),(1537,13577731441902855397424),(1538,11585073224686030372890),(1539,16846184635),(1540,1121523865665241272),(1541,15101116569),(1542,9224358438982959390863),(1543,8855274878243026100282),(1545,130855776403591),(1546,32038452901873012317683722),(1547,224854087524358),(1548,213308745850927),(1549,123709890822301),(1550,1013428677374443677),(1551,1441184319908610073),(1552,1126002723327918234),(1553,1085463728873414798),(1554,1058449279075868826),(1556,98967926202513),(1557,69520872399639044158505094),(1558,8781546491630270398599),(1560,9187564045425740357849),(1561,119859250954267),(1562,1121520017039065233),(1563,481918149437284378),(1564,8892402629995918655633),(1565,131955220553809),(1566,3506273),(1567,8264825944945488822298),(1568,10552573551335520911386),(1569,1121520564580032626),(1570,1040428282691272873),(1571,1126003273486385299),(1572,117570950790810154263904279),(1573,1008925625757204537),(1574,127558852665510),(1575,1071971074416189575),(1576,1121528813870227632),(1577,1017933924591100018),(1580,113811198722191),(1581,1121523865061097589),(1582,14295441522),(1583,14496981139),(1584,103915862761628),(1585,8634112156672665083962),(1586,8634112154473641828406),(1587,136901480038553),(1588,126457931743375),(1589,126457931743366),(1590,91277847448039477437923375),(1591,837753097467387927),(1592,16711803081),(1593,594279228978066643760893263987),(1594,75564763627949240576204915),(1597,12483526717),(1599,1085491219147604110),(1600,131957301944492),(1601,127008761307302),(1602,100617260753031),(1603,75566645362495540570570894),(1606,1666447868322136114),(1607,3154378769),(1608,138001998373010),(1609,1360149213027319846),(1610,1049441529796853926),(1611,936862535235256395),(1612,15772278971),(1613,594283158208386356740013293710),(1615,9224489053819594227826),(1616,11437499272096421175334),(1617,1071976022487457934),(1618,8781587041621451587723),(1619,1099009712664731762),(1620,15638134985),(1622,15973703794),(1623,846779546565165170),(1624,175925887426585),(1625,729159),(1626,1071983720074961031),(1628,14698102898),(1631,409871001766641678),(1632,8892375593004656091305),(1633,71333560143779537324466315),(1634,1121517817747382456),(1635,9224444022773874532522),(1636,113259361722383),(1637,1085464278964977830),(1638,75264487744095128089059443),(1639,8892402628897749205164),(1640,100617461899378),(1641,136351858450599),(1643,1441182120080048145),(1645,55919534564749182701256838),(1646,15772016754),(1647,950361788238839923),(1648,69521278381151396480745587),(1650,134704335847539),(1651,1121523862913581171),(1653,842273745229897842),(1654,127007485747314),(1655,75566497788544600430035082),(1656,127008291545202),(1658,75566497788542397916987506),(1659,32989040082969),(1660,9187523502582323634291),(1661,136904768421912),(1662,8302016736649549185180),(1663,74962256293718159898493070),(1664,517973337956999210),(1665,69521277926230652866912298),(1666,126451555590243),(1667,123159933321309),(1668,265738769448304654),(1669,1130531065322496166),(1671,132503232192687),(1674,9187577558973266985127),(1675,66497856869814173953056908),(1677,12987016787981905813536),(1682,1085491220020134100),(1683,16779190447),(1684,10551947470166701637649),(1687,131957033476281),(1688,13355929156955920621615),(1690,981896331680506002),(1691,1058466322915647630),(1697,134704335896755),(1701,1071953480082833547),(1702,7969822195093433688199),(1704,1071984816164249742),(1705,9187564047075141615785),(1706,123709890978009),(1720,136354877808745),(1723,16322417233370934451429382),(1724,1121530463808970936),(1727,136904768413877),(1729,927826745054322822),(1730,16175161531),(1732,9187564047074537840816),(1734,842273747646120104),(1736,18438258805648117498970122),(1737,16779141295),(1738,1013430327245922507),(1740,13872496542763753201720),(1742,75564763632450092364177562),(1748,9224430507025579237546),(1751,1126020317459988555),(1753,71939166783244619765596315),(1762,8265123242997524987979),(1772,6125438744705404038538038238920710),(1778,1008919572671488015),(1782,9187564047073665196177),(1792,213858971246598),(1793,1121530462734844057),(1795,8892402629996791070865),(1798,123705595469969),(1800,792729753094307879),(1801,213858702778378),(1802,1013430876934668495),(1805,123709823328401),(1807,2176950012070290743302),(1809,1121520016233332893),(1814,75264524673627467636146349),(1820,1639371844329496620),(1822,1010267275345448851108805279782),(1823,10551947481162623344672),(1824,101167352111273),(1828,130845172359183),(1832,8781708637711678005421),(1834,1121528813870096557),(1839,8781492448434943303822),(1840,8781474434036165386382),(1844,12282282041),(1846,1121528813870317752),(1849,119857237680263),(1855,3948013091778682159121),(1856,136905372278937),(1857,1058473471284396167),(1863,103916399558813),(1864,1117005969499996217),(1865,136901614207129),(1870,108203104088588605979025455),(1874,8855491099955487432747),(1876,927843781712404495),(1887,1035943376842064055),(1888,1288149352677900302),(1889,14631256091),(1892,128655343083563),(1908,842273747645841542),(1910,10470228001),(1912,128650578813027),(1913,584378731421040985658298343599),(1921,10201538617),(1924,13208904651218371526694),(1925,1058460275534078091),(1926,932356186829086862),(1929,11544100917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214441882a917ad 0x20a4429405390c2 0x59e169885280ab 0x77c08f811b0b71) (w 0x2145a489d31326 0x1d0c2ab820702ce 0x26c4a184930f16 0x222458984390e42)) (q (w 0x21c444d88a310c6 0x114c00b86210b1e 0x6e630e83ba802f 0x9e405a88cb04a1) (w 0x221c44e883d010a 0x8b641f886f10c2 0x215442c83c310bd 0x22542dc89d284a3))) (q (q (w 0x77c08f811b04f2 0x197c5a485571a12 0x10e4390858f010a 0x21b2169c4930f16) (w 0xf3a169c2d3068a 0xb4c44183459bca 0x6e441f822d04a2 0x5c229858d0b1e)) (q (w 0x38044c981b6845b 0x3c40eb86cd0e1a 0x1444650836f06da 0x2fe402880a91052) (w 0x124c3a1886d109a 0x144a028c09b1286 0x1e120dbc413170a 0x18740db8499027e)))) (q (q (q (w 0x115425b855f107e 0x14342ab8d1b0d7a 0x1ec43c5858d01c6 0x14459b876f0926) (w 0x115a0dbc58f08a6 0x2a6c2ac838b0552 0x1d0c0db8e911086 0x14404d89430926)) (q (w 0x115c41441b78b1e 0x1a3405482a904a3 0x1440db884712ca 0x1d0c4a188a310c6) (w 0x5c11684930136 0x20fa00bc05b0b1e 0x261400440518c3a 0xc2c68beb036f))) (q (q (w 0x6da116c45301c6 0x2e9c2e18657109e 0xd22169c0030c36 0x8b4169434983fa) (w 0xb4e229858d01c6 0x2fac0dbc003036d 0x2fcc16980168777 0x5e00b84530b1a)) (q (w 0xea427c8c6f0d89 0xb4e2a8861b177a 0x4541b8816f0f95 0x220b7c4930e86) (w 0xf0e3518b790b4e 0x197c200c10f1971 0x20fa22bc01701c6 0xfcc4118631186e))))) (q (q (q (q (w 0x218c229845710d6 0xfcc4a28cb887e7 0x5c07184a515ea 0x2145ab83de87e7) (w 0x126613c89d688af 0x20fa263c80910e1 0x16c1f944eb96e6 0x137454a87d087e7)) (q (w 0x1de451d88710aae 0x156461e822f06da 0x144e42983171626 0x144a293c0f102b1) (w 0x38c43186210b1e 0x22241f988a3002e 0xc5c31f86268a9f 0x163c43188530a26))) (q (q (w 0xfcc451801701c6 0x1b442bf81508a27 0x1e941b6819d04ea 0x9fc14180f101de) (w 0x2bbc22d8adb0f36 0x219c42389651106 0x153c289888110b2 0xfcc00b845301c6)) (q (w 0x38c00b8cf100b6 0x105c1fb8904802f 0x5c2a0845c82a3 0x126c23e43f381c6) (w 0x13d41fbc57709aa 0x13742ba8a6288bb 0x20743078b0d07ee 0x124c3e6874308ba)))) (q (q (q (w 0x38c00b88a307e6 0xfde04283ce87e7 0x117642f8ea9079d 0x5643eb89531991) (w 0x3062289cb370db6 0x153e0b183431c02 0x131e59b86db098d 0x238c0b188010685)) (q (w 0xfcc0dc883f08ba 0x10e43a186db0e42 0x114c2c68493166e 0x14fc6aa867e8373) (w 0x249c18443438a7a 0x2b341618221171a 0xd0c25080490786 0x114c35184a515ea))) (q (q (w 0x16c07181b9002e 0x6e4678822d0373 0x114442a41b981c6 0x178c21b8417120a) (w 0x154029422d827e 0x1164541405398f6 0x214c4518317045a 0x1d0c36e80530a82)) (q (w 0x38c28684930872 0x2a0a029c1b9002e 0xc5c288822d8fc6 0x14c43188531146) (w 0x14e0dc801701c6 0xb4a1e1cd9511e9 0x11c42c6886115c6 0x28cc4fb885309ba)))))) (q (q (q (q (q (w 0x14c071845316a6 0x209a169c1b9002e 0x275454182fb12ba 0xb4c1548c7b09ea) (w 0x2d4c51989f710a6 0x5c02980e308a6 0x2adc40e43f38372 0x2a0c17d895b1146)) (q (w 0xaa41f984ff13aa 0x27dc26e885305a6 0x38c2388b531466 0x14c30d801708a6) (w 0xc5c45141b98372 0x16340dc8bf285a7 0xf0a0dcc45300a6 0x38c0dc8bbd0686))) (q (q (w 0x5e02d8053002e 0x20fa029c8a510e5 0xd4c02e40e386a6 0xbee1b8863a8373) (w 0x2b9c0388aa3107d 0xaa40918b5f1572 0x1721a1c4390dba 0x1ec18543c39826)) (q (w 0xe5c4cb81a71c92 0x1c404d879907a2 0x46c60f80f287e7 0x2b0a228c54f023e) (w 0x1af468d855709be 0x6e43a2445988aa 0x2ecc02e44a18b16 0xb5e16b888a8a9f)))) (q (q (q (w 0x2a418b868d04a1 0x1d0c44688490552 0x94604d89430926 0x17842abc26d1545) (w 0x10bc218883f0c5e 0x124c3d88867068a 0x214228442f80e2 0x6e441f84c71326)) (q (w 0xbbc3908b370db6 0x1d0c21c805d0016 0x114645188710926 0x2ec43668e0115ad) (w 0xdbc0d981d7035e 0xaa4414892306da 0x228c589889310a6 0x1884431845110e2))) (q (q (w 0x2cdc36d84930e86 0x222400b809b1286 0xf457982ae88a3 0x20a4602836d06de) (w 0x1c41e18b1310a6 0x21f47618ec10fd2 0x2cdc36d84930e86 0x10e436e809b1286)) (q (w 0xdb40788e1e898f 0x15ec60286bb04fa 0x7dc42981671052 0x128412285f31626) (w 0x131c353874507ea 0x175c2c588a310c6 0x26c4a184930e86 0x222400b84390dba))))) (q (q (q (q (w 0x59e228860d0c42 0x1d140018b3f0011 0x21c430b84c7131a 0x124c3c587b108b2) (w 0x162c44988a3113e 0x59c00b88630bae 0x9bc2fe41679112 0x2147008d090f52)) (q (w 0x11d454944519326 0xf5c22888710c22 0x34c45448805081a 0x6e441f8ec9191e) (w 0x1604310805d0016 0x2b6c3d288931136 0xd0c3bb84968373 0x69c07784b50daa))) (q (q (w 0x1944326836d06de 0x32845e3826d086e 0x2c4c15483171052 0x1e643e081b910a6) (w 0x160404d874b0e66 0x224c451889b0872 0x6e600b816710c6 0x921a1c4dd09b1)) (q (w 0x21c440e808f004e 0xd0c34786bd0646 0x966b888a300ba 0xc5c3288b110c4d) (w 0xe5c01288530552 0x37c5538805034e 0x226c44f858102ae 0x124c3e688931146)))) (q (q (q (w 0x6e404d87c10f32 0x22240b3801710c6 0x177471c8a88804b 0x1eb43e48673067e) (w 0x1f041b6836f0daa 0x75c0be408f8136 0x1e6c325808f03ba 0xfc36841678b02)) (q (w 0x24140b18a890022 0x19cc1568341067e 0xdbc36a819d0f92 0x1f0459b86db06da) (w 0x1cc0b1403f8136 0x3ac0748a350da2 0x6743668bb100ea 0x201426e830480eb))) (q (q (w 0x16dc14087d10373 0x323c25988048503 0x192c136828100ea 0xdbc27f881d0646) (w 0x218c3108c7b06da 0x2cdc36d84930e86 0x92401e8c1480eb 0x13fc4198b5905f6)) (q (w 0xc741918321103a 0x1b6c03a879b1582 0x18344498863166e 0x9445180170bae) (w 0x34c456985e08503 0x207441f8ec9063e 0xdbc03a84ff0c26 0x218c3108c7b06da))))))) (q (q (q (q (q (q (w 0x1d656d87a51136 0x4545eb82ad008d 0xc8440e84ff1066 0x1d43cd831d0646) (w 0x226c2c084390dba 0x5c14088631126 0x1042023c8a3004a 0xe0c53f862f0466)) (q (w 0x1d62d7831d0642 0xf400882ad0305 0x24f45eb82490452 0x2cdc36d82fb086a) (w 0x6e2140c4390dba 0x31ec03a872d1436 0x227c44984930f62 0x383441940758bae))) (q (q (w 0xa14140881d100a 0x1d43cd8ac10646 0x5c45180250bae 0x1d6023889f10c6) (w 0x6d44c98a9908c5 0x1c3c70085f7076a 0x1b3453f862f0ee6 0xc841c186d50dca)) (q (w 0x1c8424987b1062e 0x6c44d889f0872 0x6d6431836f06da 0x6e620485f70c51) (w 0x2f1425c83b70eb1 0x6d4325872d1b32 0x218c24987cd06da 0x226c2c08aa701be)))) (q (q (q (w 0x227c04d87991126 0xc8413f8d76836b 0x2b0441486b1063a 0x6c0dc81b50f36) (w 0x226c2c080df154e 0x224c44f8d7100ea 0x1d0c3d887990f4a 0x5c249809b15b6)) (q (w 0x11c45180250ac2 0x11e4ed844a804b 0x1d601284011d85 0x153a0dacb2d0615) (w 0xe520dcc71909ba 0x9a2140c46f12f6 0x714642830b0572 0x9fc14f42b98c32))) (q (q (w 0xc76577807f0506 0x286c0398e13068d 0x182a18fc9050872 0x155c285432180e6) (w 0x3214187829d0c96 0x6d602e81b5165a 0x20fa19fc61f07e5 0x18441e141038206)) (q (w 0x22240da883f13f6 0x21f45af8071013e 0x2f241c681e0836b 0x1fc66e889b1782) (w 0x444fd8871107e 0x2cdc3c0887d16be 0x244440e41e1920a 0x22245a788050646))))) (q (q (q (q (w 0xcfc0dc883f1142 0x224c43e8b5f03c2 0x218c45181b5113e 0x6d600b802500ea) (w 0xc744448b0d113d 0x2d7c438802f027a 0xc41ca413d90fa 0x11bc05680af00ce)) (q (w 0x201462e818b027a 0x9b44198321103a 0x2c4c0b780ef01da 0x443a181b510a6) (w 0x2d7c249890500e2 0x1d401288a310fa 0xc3c35b403190c6 0x129451d8ebf09ba))) (q (q (w 0x12945128008815b 0x2be2c48c530006 0xc2209ec14f107d 0x2414e8023193e) (w 0x162444d8c531472 0x184423a8d370896 0x11dc43888050006 0x1a8c693883f010a)) (q (w 0x224a0a7c16300e2 0x22056c89f015a 0x129465c8a250196 0x1c40a780ad0006) (w 0x228c59b86db02c6 0x1d4012801710c6 0x137435b40ad8062 0x16241bc84f88197)))) (q (q (q (w 0x129413a8a3b1432 0x5bc0768833103a 0x2b4482886310a6 0xc403a8025002e) (w 0xc631f8a90804b 0x58a03ac45d02e9 0x1e4c63f40ad8db6 0x53e238846d0c22)) (q (w 0x10dc20b80bf0249 0x4961d08baa817f 0x282a0dac2911369 0x3b0403883d118ba) (w 0x786364883e8373 0xc262fb840f0c51 0x1d62012c05b0049 0x3b0c0bd43098612))) (q (q (w 0x13744448871100a 0x16fc2438a2f02f7 0x2ffc17582868643 0x1a7c6bc84c90a02) (w 0x2b04187836b18f6 0x2b5413685ff0c96 0x16fc190823f130e 0x2da41734287804a)) (q (w 0x2b5413885ff034a 0x236c26a42e7847e 0xb9c012848109da 0x1702143c025050e) (w 0x191a143c2870c1e 0x5ec173c60f0b96 0x2fb44024321804a 0x1d0c45787670f46)))))) (q (q (q (q (q (w 0x9b4412838b107e 0x113c736830f078a 0x5ec01282870642 0x19dc03d869882f7) (w 0x261c138826d034a 0x9414385bf047e 0x13b456f427182f6 0xa1c0bd82710902)) (q (w 0x2eb43fa417b804a 0x18bc14289590fee 0xc72138c4930f62 0x14ea143cb5f0022) (w 0x30a0efc78703be 0x34c5e28495055a 0x1d443ac89410d86 0x20c0cd80f50a66))) (q (q (w 0x139413b84e100fe 0x34e141838a8187 0x207207ac2cb12e1 0x3d426e80c316ee) (w 0x30e091858f0d02 0x9e471f88af0169 0x163c34080c3107e 0x21c4431889f10fa)) (q (w 0x2412061c8891876 0x21f44298ec3050e 0x30c44f887110c6 0x2152061c17b004a) (w 0xc4c06940f5981e 0x66e041852681a7 0x13642478397075d 0x226c40e84fb09aa)))) (q (q (q (w 0x21c43f4837301da 0x21f461d886310a6 0xf64012817b0186 0xc9c15b417b9112) (w 0x1ab45468bbf04ef 0x184c69383531cc2 0x264c038878f107e 0x218c091887116be)) (q (w 0x27042854287804a 0x61c1b681f70002 0xa445e488c704ce 0x1e3c41f861319ba) (w 0x27ec008807100fe 0xbbc43887e916be 0x5ec14388630246 0xecc1d8426790fa))) (q (q (w 0x444a084d909d2 0x17c458784dd0a62 0x14542b787e916be 0x227c59b84550db6) (w 0x20fc091868106a6 0x5ec43888630cba 0x5ee43e8267004a 0x1d466e8665107d)) (q (w 0xaca03ac17b04ce 0x1af40c386db1282 0x1fc0418b370fd2 0x115447583990a66) (w 0xbbc0918bc9113e 0x99c03a887110c6 0x25fc73081a480eb 0x222403a887c82f7))))) (q (q (q (q (w 0x99e01b864080eb 0xbe413681f71c21 0xaa40bc8aef180a 0x27ec4298871107e) (w 0x250c5af812300e2 0x21f421c86dd0136 0x206403a85d710c6 0x214c18e889e8247)) (q (w 0x21c43f48b5f0022 0xc74461417990c6 0x116c07884dd0ede 0x211443c8515166e) (w 0x218c0bc899510ca 0x17ea091c0750246 0x214c4388bc1161e 0x1fa436d87811136))) (q (q (w 0x5e643e8863166e 0x1d644480750246 0x1352091c1cb1d05 0x314405b8b6919ca) (w 0x2dc13684bc816f 0x8fc227891b0ee2 0x20fc4178d7f034a 0x16342d18397126a)) (q (w 0x20fc042860f0b7e 0x16fc5ad858d126a 0x8fe438802500ea 0x150c68d8c7b097d) (w 0x12f43dd42878a5e 0xace04282790c5e 0x16b44bc845511fa 0xf7a15bc6a7004a)))) (q (q (q (w 0x71c07c8cdf00e2 0x259a07cc6a70c2a 0x102c1f384b70ec2 0xa64468817f076e) (w 0x1dc43c880391236 0x3c25384bd0012 0x3e441f808504f2 0xadc0918b57113e)) (q (w 0x1a9c2eb823f0a1a 0x2a844b940f980ea 0x263c02c86448247 0x25e4143812300e2) (w 0x71c52f839719be 0x942e2858d0c3a 0x5fe4bc80248247 0x20fc0bf84550565))) (q (q (w 0x3e403a85ad0246 0x246c6598a908247 0x9e425e87710f22 0x20fc042889f08aa) (w 0x3e4091858d126a 0x227a07cc871047e 0x13dc33f4123850e 0x1620bfc38f0722)) (q (w 0x21441f861d038e 0x23d444f800f00e2 0x12943518b3d0246 0x3e4012817f06e6) (w 0x5f202cc87100ea 0x8340d38ccf0b5a 0x2442e85971a96 0xd4c30982910d4e)))))))) (q (q (q (q (q (q (q (w 0x2dc41ca40f99a4e 0x1a9c598814916d2 0x2e0c71e41238b16 0x243c5b0880b034e) (w 0x48c42e8c63083e 0x2d2425e810f04e6 0x3e441f8ea91326 0x1a045cb82070fe6)) (q (w 0x26c3cc84390c42 0x109207cc02510b6 0x48e297851b1542 0x5fe24d84ed09a9) (w 0x226a106c4f716e1 0x6946bf85ad02fa 0x137428a844f00c6 0x13640d381bb07e2))) (q (q (w 0x1a9c1a98b610012 0x48c1d888931a4e 0xe545cb8d2706a6 0x1d402c820d02fe) (w 0x28d40794063804a 0x9cc137888f0016 0x34243a1811f0236 0x21424989931692)) (q (w 0xbbc5cb8063107e 0x18e03a805901f2 0x20c06086250da5 0x23745c18159120a) (w 0x139442e8c631672 0x244058039044e 0x162c5cb8353078e 0x3d428a84dd0ade)))) (q (q (q (w 0x26c3e08b370db6 0x117456d883f0f4a 0xcac7204039804a 0x2f1459d83088183) (w 0x89c60f84e51116 0xd4c1e380091026 0x12dc141827f107e 0x2d41fb8d1b09ba)) (q (w 0x162c340888d0afa 0x1ec43c58743172e 0x115407d40f98926 0x3ee59b876f113e) (w 0x124c3c58d1b113d 0x25040a888dc8247 0x226c2c08b39103a 0x227c35e84dd078e))) (q (q (w 0x89c00441238246 0x3ec041807f0246 0x1e945cb858b06a6 0x18c01c80f915b6) (w 0x3e6012807500b2 0x9bc40b80eb1469 0x2d24684827904e6 0x20fc4f480851326)) (q (w 0x94249874301f2 0x1d402c80630072 0x18640bd403990e2 0x227c31f86bc80c7) (w 0x1d401c86a31a4e 0xa74764834e81d7 0x1a8c40c85890cd2 0x1bdc39b8457094a))))) (q (q (q (q (w 0x129465c810f02c6 0x20fc43180850d46 0x1d401c805901d6 0x241201cc88910e2) (w 0x3dc05b4059817e 0x81c4028291017f 0x163437040eb90e2 0x3ae01280eb16b6)) (q (w 0x36445c082291581 0x176c0be83e1035a 0x17d42d682cd1a02 0x30e46f68643034a) (w 0x914309829111d2 0x31243ce40f78902 0x1c745598b4904e6 0x3dc41f8ea9035e))) (q (q (w 0x2cc43f9885d18c6 0x21544208395040e 0x1e64310868110b6 0x3de0bf858b0136) (w 0x16040b381fd05e1 0x1f043cc88931a02 0x30e42fa889b0136 0x2cc442988050522)) (q (w 0x162c3108681072a 0x1c7444940f98c26 0x214429889b03fe 0x3dc10380f9107e) (w 0x8340bf83951662 0x2b6c3d288710b16 0xe403a802501d6 0xc7460b816281d7)))) (q (q (q (w 0x3de59b86db0336 0x47c040836f053d 0x34c10f83cf0d62 0x2c1a07cc4930e86) (w 0x3ee26a86d9091e 0x51c08fc1f91941 0x2acc4c982791c02 0x10e4390809b1286)) (q (w 0x48e59b86db0336 0xc7407b84b703bd 0x124c3c586bd1a36 0x2cdc36d819b02de) (w 0x51e01c885281ef 0x143443180f7113d 0x1d4075814701ef 0x3dc42940eb90e2))) (q (q (w 0x43c46a40f790e2 0x2da44058a4501da 0x3d451d84dd09f6 0x3d642984a50d46) (w 0x66c44f831d001d 0x12943518b370db6 0x214c59e80f510e2 0x94075803900ea)) (q (w 0x33242818b32801f 0x2afa075c5130fae 0x113c28a40f58d4e 0x203c489880a828f) (w 0x2ef447b84fb00e2 0x13b420a415181da 0x19d4564417b977a 0x105c36d815083bf)))))) (q (q (q (q (q (w 0x16345f94151966e 0x3c346168c2a83f3 0x16cc4e541fd8c3e 0x19342c880bd05b2) (w 0x1f043cc834b0ca2 0x87e21c86dd0136 0x1b343bd8bc71145 0x193470982d9043e)) (q (w 0x2b9c2c0822b0406 0x1f043cc87070552 0x241407680f10136 0x105c00a89968407) (w 0x26c3cc80f10366 0xf41158182802b 0x443838ae701de 0x3d427c880c8307))) (q (q (w 0x1374212852f0eb6 0x24140768a3b094a 0xa0207ac4011326 0x87e62e8617117e) (w 0x1daa113c4e30b3d 0x58a048c4750122 0x1b6c05d82d10562 0x2cdc51c8c37120a)) (q (w 0xa0e0c18162847f 0xe72143c3b90739 0xa4607880ef0636 0x20415582a11399) (w 0x26c4a1841705fe 0xac65ec82fc8557 0xbfa159cd93107d 0xec0d780810562)))) (q (q (q (w 0x8a436887168077 0x57438e859d0082 0x122a020c0ef01e2 0x10e03f81630086) (w 0x1ccc0a5803b02b1 0x1ed45d4403b8dfe 0x207c08a899280ff 0x137445942b19086)) (q (w 0xfa420e88f4856f 0x1d3427842cb8aa2 0x31c40bd42d18ac6 0x123c6d78a8885ff) (w 0xc2604d87c10ca2 0x299a18ecda9107d 0x13cc2f685770b92 0x20ca190c61108e2))) (q (q (w 0x6ec41f432b87a6 0xcfe30c883e8377 0x20fa107c20f107d 0x71441f4217842e) (w 0x25604a883e838b 0x20fa0e4c1c9107d 0x91404b41bd837a 0x996132883e812f)) (q (w 0x20fa147c28f107d 0x85441f426b84d6 0x71e0e3883e842b 0x20fa12fc25f107d) (w 0x24c41f425d84ba 0x96612c883e8127 0x20fa0dfc1bf107d 0x187c41f428d851a))))) (q (q (q (q (w 0xa26144883e8683 0x20fa12dc25b107d 0x268c41f425784ae 0x74612281d08687) (w 0x20fa1a3c74f107d 0x29cc41f434b8f6e 0xd4e63a883e869f 0x20fa1bccc45107d)) (q (w 0x27c441f438d9a1e 0xe8666d883e8733 0x20fa1d7c9f3107d 0xffc41f43b39996) (w 0xf0e481883e876f 0x20fa1e3cca7107d 0x316441f43d1990a 0xf7e1228bb487b3))) (q (q (w 0x20fa1f0cc23107d 0x24d441f43e79aa2 0xfce6d9883e87e3 0x20fa1ffce5f107d) (w 0x9145c744019de6 0x102e12285b48813 0x20fa207c2450e89 0x2c441f44119722)) (q (w 0x10564db883e8163 0x20fa07fc0ff107d 0x914370441d8ce2 0x11462b8883e886b) (w 0x20fa22bc7dd107d 0x2a3441f44638b8e 0x11de3a0883e88db 0x20fa019c033107d)))) (q (q (q (w 0x309441f448794a6 0x125e52a883e8917 0x20fa250c6c1107d 0x2b4441f44b392c2) (w 0x86610c883e896b 0x20fa00fc01f107d 0x258c41f4195832a 0x12fe5b2883e8973)) (q (w 0x23c2263cb1b107d 0x268441f44c9848a 0x138e526883e89c3 0xeb20e6c1cd107d) (w 0xe1c41f43ad848a 0x13962f5883e870f 0x20fa274cbdd107d 0x2a1441f44f19652))) (q (q (w 0x226044883e89ef 0x20fa281cb3f107d 0x33fc41f450b92da 0x916122883a8a27) (w 0x20fa28ac825107d 0x30a441f451b909e 0xa2e145883e8a4f 0x20fa298c607107d)) (q (w 0x2b7441f453397c6 0x196032883e8a77 0x20fa2a1ca65107d 0x67c41f408d811a) (w 0x153e660883e833f 0x20fa2a8ca57107d 0x12c41f416d82da 0x9a6134883e8097))))))) (q (q (q (q (q (q (w 0x20fa08cc119107d 0x4e441f40918122 0x18e031883e8273 0x20fa060c0c1107d) (w 0x18b441f41fd83fa 0x6d60da883e8aaf 0x1bca15cc2b9107d 0xdac560455f84da)) (q (w 0x15be62e89fe8ac3 0x9aa2b8c6a10fd9 0x2d5426a4575834e 0xf458f457b8d36) (w 0x160e42d859d120e 0x160a2c2c4fb0af5 0x9e435880d30622 0x124c3a1885f14da))) (q (q (w 0x15ea2c1c4390e42 0x165e187857b89e6 0x16544c085ad18b5 0x136426a8397091e) (w 0xa0a2cfc09b0f32 0xdb407886cd1c02 0x15643258511045e 0x2412141c4390dfe)) (q (w 0x1b3417a81b31c02 0x2b0427d836f0b3e 0xc541888567103a 0x227c0698283061e) (w 0x1d0c36e88891126 0x942eb84930872 0x1120d9c8630552 0x1a9c1fa81e51602)))) (q (q (q (w 0x1f4040829e83cb 0x34c1b78ec10507 0x1bfc2498743173a 0x162c207889f0872) (w 0x167a14fc5d70b06 0x20740d782f589f6 0x2d3c56c830f1126 0x144615484930e86)) (q (w 0x175c0d98583113e 0x11fa0d9c05b004a 0x2dfc291418f831e 0x11fe27987230af2) (w 0x3b0476181831209 0x2e4a0c1c4390dfe 0x148e5288a9d098a 0x162c2eb81e50305))) (q (q (w 0x20122b3c863067e 0x20cc48f8285060a 0x21c40b7845b15de 0x6cc4318567113e) (w 0xc1667b881c8367 0x21b20d9c05b0365 0xbbc14f85110246 0x175c01281b30b06)) (q (w 0x140c004412380b6 0x5bc419800305e6 0x201410f881c8367 0x21f4038831f1612) (w 0x48c44f8ec11d86 0x6cc10fc4390dfe 0xc4438429f90c6 0x124c3c58889113e))))) (q (q (q (q (w 0xc6091829f00ea 0x218c07a821f00e9 0xc609180311112 0x3d648f802f0af1) (w 0x105a10fc12302e9 0x912075c22d01d6 0x3d40c8818d18f6 0x1d0c07587e11506)) (q (w 0x2a1c21c86ff0926 0x1a840128031043e 0x150a018c05b0246 0x60a075c31501da) (w 0x47a07ac5d70366 0x1fa40d7807d1c26 0x103c4498ec110fa 0x1bfc390886301ea))) (q (q (w 0x3d62c584390e66 0xc3c18a82f51039 0x1ccc44981af1942 0x106208fc2a90872) (w 0x2da426689db13fe 0x3d4350818911ae 0x94018860d05de 0x48e1d58a3c81eb)) (q (w 0x119c1f584010c81 0x67a0d9c60d0bfe 0x2d9c34f419f888a 0x24210fc50103be) (w 0x16c07a4091879a 0x64c2f2833281eb 0x47e08f8862845b 0x2da45b8817f0729)))) (q (q (q (w 0x9165ad803082ff 0x1b5214fce930b09 0x307c650836f035a 0x1d0c530831519ee) (w 0x6b621c87330926 0x21f40d6829f1039 0x21c43e088891126 0x91443182a90136)) (q (w 0xc40cf80f5004a 0xc42b8805b05de 0x91628f881c835b 0x207418a84bb1961) (w 0x92179c4930e86 0xc440c81ad023e 0x120c5f687f2823f 0x13cc1068acf089e))) (q (q (w 0x3d401881ad90aa 0x9459b876f023e 0x1f0414f82f285eb 0x9417a82a90136) (w 0x67e1778031033e 0x120c14fc3391009 0x8342bd8acf061e 0xbd4154809b0f82)) (q (w 0x3d40188025033e 0xc430682a5023e 0xb4c3cd403180b6 0xdb40eb85ba81eb) (w 0x1e6c3258ca106de 0x47e15484390e66 0xbfa0cfc4530061 0x30c0a881d780e2)))))) (q (q (q (q (q (w 0x30e0cf803105de 0xc20a8c2790c55 0x175c0c142f58a8a 0x30e17a80c28307) (w 0x1ac406983110f89 0x218c154889f169e 0x218c17a81828667 0x30e02d80c28307)) (q (w 0x26c3a187c10665 0x163c2eb81830926 0xbd60cf86810062 0x120c187829f0305) (w 0x30c473685090aee 0xbd40cf80c30b7e 0xc41b9805b0062 0xbcc27d896e8063))) (q (q (w 0x9408188630012 0x3dc44440c38006 0x80a061c0c305de 0x226c44f88931d86) (w 0x16c43180c30062 0x21ac22c888a8187 0x1e2c44088951132 0x224207bc4930f62)) (q (w 0x20d4446418384a2 0x47c2cb8182833f 0x1f0415482ef0b02 0x141c26a41838136) (w 0x60c328848f05e6 0xaa404d87c11136 0x218c0618031004a 0xe0c65040c380b6)))) (q (q (q (w 0xaa42b481af18da 0x80e018889a8307 0x80c0c1c1831125 0x1c8439980c310c6) (w 0x10cc3f540c38872 0x137462588170782 0x2c945de84d302f6 0x3c444420380a2)) (q (w 0x163417782030186 0xc5401884930f16 0x218c00b858f023e 0x123c52842038186) (w 0x2074701866b1302 0x47c18a830f0552 0x163c43180170406 0x226a00bc05b0186))) (q (q (w 0x5c431889f01f2 0x376200bc05b0062 0x13ec5de40c381de 0x17c06b800881f3) (w 0x14bc2378af90316 0x5041c78393100a 0x21f476081b9063e 0xbbc13a84fb1d86)) (q (w 0x1bfc2c48017004a 0x5bc419889f0872 0xd04018886305e6 0x35c13a807481af) (w 0xc42c4801705de 0x3c07c82f280eb 0x222403a802510c6 0x226c6368892801f))))) (q (q (q (q (w 0x10e4390889f04f2 0x1d6018800f10c6 0x91405a80f910e1 0x9434088630926) (w 0x3c13c80750b1e 0x3e02d8889113e 0x63471184650af1 0x5bc419850707a6)) (q (w 0x940078863002e 0x73a007c86305e6 0x5e43888051792 0x16c00740759d86) (w 0x2d601b87ec801f 0x35e0fd826f120d 0x1604047834905e1 0x1e943cc84390dba))) (q (q (w 0x26c3e082a915b6 0x9b41e2408f8626 0x1cc27341418c96 0x224a039c4390dfe) (w 0x59c08f408f811e 0x226c0478adb0f4a 0xc4007862110c6 0x226a047c0250d02)) (q (w 0x1ccc04788630306 0x16c01884390e42 0x60e2228e2c811f 0x19dc37e418b8f06) (w 0x73e13a81788373 0x14d43c18267003d 0xe5c5c48bd4803f 0x18444ed80470892)))) (q (q (q (w 0x1eac0c581a4808f 0x317427d817913b6 0x192c1368d5304ea 0x23c018858905de) (w 0x6920bcc00f0f06 0x119c29a818b0372 0x23c00781df043e 0xbcc0bc830f039e)) (q (w 0xc42c482ef1112 0x23e4318025011e 0x5bc17984ff1065 0x23e0478863001e) (w 0x1c7406b82730505 0x226c7648893120e 0x218c01884390e42 0x242a047c05b011e))) (q (q (w 0x35e3c18483079a 0x33ea0b7c3e90891 0x218c08f830f062a 0x23c00785bf0b1e) (w 0x3a08fc05b004a 0x506012808f0282 0xe346284179823e 0x2e5433a8677072a)) (q (w 0x5e41878e6d1af2 0x23c00780250062 0x29aa08fc05b023e 0x5041878d790ca6) (w 0x3c08f84350b1a 0xc401282ef011e 0x145405f400f80b6 0x3c429403189e6))))))))) (q (q (q (q (q (q (q (q (w 0x2fe6788556811f 0xc3c107855d0c95 0x35fc6738063034a 0x78a031c3410d6a) (w 0x1744031411f80e2 0x304431811f18e2 0x942c5834103ca 0x51c4444063811e)) (q (w 0x13745b483e90892 0x29c001800912de 0x17041a0808f004a 0x2f9a031c0630682) (w 0x506253896f056e 0x22240878009023e 0x18c038809302c6 0x218c21c86ff014e))) (q (q (w 0x5d4031c025011e 0xc6298008823f 0xd0429884be828f 0x341c2a3883282f3) (w 0x66407089fe8373 0x23ac297815302aa 0xf5c69a804d07da 0x2aec6a1869c809b)) (q (w 0xcb427d830b09aa 0x66406240e198ce 0x26e4246842101c2 0x13445584491936) (w 0x21f440284610372 0x149c4318889113e 0x240bc826d0446 0x51c37583410142)))) (q (q (q (w 0x18c08f8589014e 0x22026c08f004a 0x24c08f80c58142 0x18c04780a7009a) (w 0x1664626404d804a 0x23c0e38bbd1906 0x2fa026c025009a 0x16c026406386e6)) (q (w 0x31c44d38b92809b 0x46400480bf89e6 0x23c012804d082a 0x2942070c341054a) (w 0x1ab40018009094e 0x1340f080e1027a 0x1e2208cc08f004a 0x385409d83950962))) (q (q (w 0x28421e8a010012 0x464070813d09e6 0xd040268025011e 0x24c09e80c4823f) (w 0x23c08c80e1023e 0x466597802481c3 0xe52026c04d01c2 0x3861068b690cf2)) (q (w 0x3040d9846d064e 0xe5208fc08f009a 0x54e1068b69134e 0x47c04981b98012) (w 0x13401281b3014e 0xc0dc411f811e 0x13401287ed0d5a 0x4f6047811f027a))))) (q (q (q (q (w 0xd0409e846702dd 0x1343f6811f0d5a 0x4f613b81a4823f 0x54c1c984670316) (w 0x94060811f07b2 0x5e208fc08f009a 0x13420e81a5088a 0x5e625183bc82df)) (q (w 0x5d4375816f0189 0x23c08f8025014e 0x16342228998818b 0x5b40608b35034a) (w 0x3140e3804d004a 0x23c0628063011e 0x2da420584d4809b 0x1c403b8805117e))) (q (q (w 0x29c59b86db1d82 0x162c2078025011e 0x7dc24c4063809a 0x31ec2a98b990bde) (w 0x5e450b810f0252 0x227c00482c30956 0x13400183f5008a 0x185c3508025014e)) (q (w 0x2da44d98280818b 0x34a40388805117e 0x2cdc36d8ec110fa 0x31430b804d004a) (w 0x3160318863011e 0x29c1fa88a90089 0x1160628025011e 0x11a404b80071041)))) (q (q (q (w 0x13417f88a707d6 0x314012808f014e 0xfac4534045808a 0x161c4178aad0bd2) (w 0x23c06280450d42 0xa92022c617004a 0x11408c861700c6 0x1f1c339404580b6)) (q (w 0x20403e879517c2 0x3b240d5856a818b 0xdbc16b80b300fa 0xb5443180091a12) (w 0x10e43588b4f0e42 0x1140268279001e 0x23c01280a7113e 0x2ec32841198006))) (q (q (w 0xb5406283fd092a 0x2b6c35883cf0f7e 0x217c6318a6d10ae 0x1140128681001e) (w 0xed41ce40c5809a 0x6742d9859512d6 0x1d7404d87990356 0x1f404087950d8e)) (q (w 0x3a44f48814823f 0xab408d8a39120a 0xb5a074c04d004a 0x342416a836f023e) (w 0x3c13c86b1169e 0x10e4390804d0856 0x110c01f834c8237 0x22540cf8ae502ce)))))) (q (q (q (q (q (w 0x3a408d888d1d4a 0x10e439b87a50e42 0x23c012868115b6 0x464062804d008a) (w 0x940538146818b 0x8fc44d40e98b12 0x3c07488631d86 0x314022808f009a)) (q (w 0x14bc0338154818b 0x3240b0836b012e 0x155435f88a7000e 0x20845388ae50a96) (w 0x1d0c0b1810f036e 0x1c7c46586db0ef2 0x13740d380710bbe 0xe8c5de8c8302f6))) (q (q (w 0x13401280a70b1a 0x1e0478045018a 0xbfc26484dd02bd 0x11630d83a9177a) (w 0x29c0018ced0011 0x3b0c0224067804a 0x9405380091112 0x3140038067009a)) (q (w 0x1c0628ced011e 0x1604221803e800f 0xfe21c872103fe 0x1c0128b2f0189) (w 0xfc61b400780b6 0x43c0a0403f82ce 0x11d45f2807102c6 0x318c0048c8f0fe6)))) (q (q (q (w 0x23c053885b10b2 0x2cdc36d8003000e 0x18c012809b0f32 0x119c0a94045809a) (w 0x3422033c0a70012 0x17d4038864104da 0x18442c08d0117ca 0x224c0ff809b0f32)) (q (w 0x23c022889b00ce 0x1340318025000e 0xfc44940458006 0x94340804d1d86) (w 0x1e94431803f9136 0x114003862115b6 0x1c0128b1500c6 0x2f3c1fd8008808b))) (q (q (w 0x23c0538b69099a 0x1c0c48025000e 0x31602280678d42 0x3a65ed8b691365) (w 0x226c73f805f1009 0x3a4233887d0012 0x31405788630142 0x134012808f014e)) (q (w 0x11602280070c22 0x112026cbd50891 0x1160128007162a 0x11c42798b710bd9) (w 0x2b6c3d2803e80bf 0x1c022805f0c42 0x2c544318063004a 0x23a01fc007004a))))) (q (q (q (q (w 0x940338321013e 0x2c54003803f008a 0x1e02d8007004a 0x288a01fc6110099) (w 0x23a022c6bd1966 0xf4201cc0070072 0x31a433082b902b6 0x1a8c2528ebf18d6)) (q (w 0x17e1d6830a809b 0x28ba031c00710e1 0x13cc52882430936 0xe4012808f0182) (w 0x90c67c8bbe80cf 0x38c27980c114a2 0xe40038025011e 0x90c517406780ce))) (q (q (w 0x23c0268024813f 0x30d2050c00700ce 0x1d2057c43d005e 0x1c01780af0eae) (w 0x284033803902ea 0x1c22e4067804a 0x27e46648d0900eb 0x940338039031e)) (q (w 0xfdc41140a1800e 0x28409580750d62 0x28ea033c067000e 0x63c63d407589e6) (w 0x1c09c40a18072 0x3b02062c067011e 0x31427588710f1e 0x1b6c3a186bf0142)))) (q (q (q (w 0x23c0038b370926 0x312050c067004a 0x2b9441c84eb031e 0xe40338051085a) (w 0x19e0508025011e 0x1c03388e3079d 0x12242bc4067913e 0xc2a050c4f30e46)) (q (w 0x16c03340c5838a 0xb3c56b8bb080cf 0x153437f822903b6 0x10e417d879b1582) (w 0x8c2074c11506e2 0x3a440f4115805e 0x1c00788411086 0x13fc48780670c42))) (q (q (w 0x3a6012803900ce 0x17e196892f00bd 0x1c00782b11081 0x141c02f806709fe) (w 0x19c01280e90072 0x17e2e48508801f 0x1c54f8acf07de 0x2efa074c4f300ce)) (q (w 0x135424d89a701c6 0x1c074847d0f6a 0x6b2071c4f300ce 0xe40128067000e) (w 0xf345528e068233 0x1e0c520819302fe 0x46e01284f300ce 0x46c6198c7b118d))))))) (q (q (q (q (q (q (w 0x38c5b5876d0232 0x9401c808f001e 0x3c0268114801f 0x13cc0338007011e) (w 0x2b3a007c039004a 0x126c23e8d2500be 0x1e2798067000e 0x288c2a5844f01d1)) (q (w 0x2cdc36d8063010a 0x13cc00784d9072e 0x1292007c0250072 0x94528800f000e) (w 0x24a460440078072 0x13cc46d8a50801f 0x19c01280070072 0x11f427982e6809b))) (q (q (w 0x9401c804d15ee 0x1e02d8067000e 0x2540044025867a 0xfd40fe8bd30073) (w 0x1a1c0038217070e 0x10ac1fa85390b16 0x44c29b404d800e 0xe202fcd1b0862)) (q (w 0xf5c1cb844d13ce 0x1aac2c08a89154e 0x8540fb8b6b11ca 0x228c44980070682) (w 0x214a031c89b113e 0x21c45448aa700be 0x1bfc249878b0b02 0x89c5b588e50872)))) (q (q (q (w 0x19e44f889300bf 0x37c02c82f70611 0x21c444983170b02 0x2394355850d10a6) (w 0x227c003802516d6 0x228c0338833025e 0x222402d80071136 0x78202cc1f700c6)) (q (w 0x2e02031c0070d56 0x222402f80d30086 0x21c41bb889310a6 0x2dec09782cd1066) (w 0x1aac02a836b06ce 0x10e437f84930e86 0x226c02c8b6b0eda 0x228c02d8007004a))) (q (q (w 0x1660b88063113e 0x24145db8e130f85 0x14ac292810f091e 0x14bc25b8a8907ae) (w 0x1af468d80430b02 0x1aac42988711126 0x10e437f84930f16 0x26c3e08b6b0eda)) (q (w 0x2a2c677405f800e 0x1aac610836906a6 0xad4003408f800e 0x3a615d800681c7) (w 0x1a089c2bd000d 0x1aa4003411586f6 0x46e10980068233 0x1a08fc217000d))))) (q (q (q (q (w 0xd740034129923a 0x4ce09980068257 0x1a098c131000d 0xd64003412f825e) (w 0x5061af80068273 0x1a093c127000d 0xd9c003414786c6 0x57e1b2800682b7)) (q (w 0x1a0b3c369000d 0x94104416d86c2 0x5e6355800682df 0x1a0bdc6a5000d) (w 0xb04003417f86ae 0x62e10580068313 0x1a0d5c215000d 0xafc00341ad86b6))) (q (q (w 0x6de1a880068367 0x1a0dcc355000d 0xd0c00341cf86fa 0x77e537800683b7) (w 0x1a0f1c9c9000d 0x2e8400341fd9646 0x80e64c800683ff 0x1a104cc47000d)) (q (w 0xd4c003420b9886 0x8160128204841f 0x1a109cc91000d 0xedc00342159496) (w 0x87e1e18006842f 0x1a111c9c5000d 0x3634003423f9a16 0x9166ce80068487)))) (q (q (q (w 0x3642128c7b9000d 0x32bc0034267804a 0xa064d7800684eb 0x1cf2141c3f3000d) (w 0x1c6c003429f804a 0xaa67288006854b 0x1a156c3ff000d 0x361400342b19d1e)) (q (w 0xade54b8006856b 0x1a15cc409000d 0x253400340ff81fe 0x50e0a180068577) (w 0x1a15ec451000d 0x2e1c00342bf8fca 0xb0e51b80068583 0x1a167c487000d))) (q (q (w 0x122c00342d796f6 0xbce24b800685cf 0x1a17ac70b000d 0x1b5c00342f78942) (w 0xc564aa800685f7 0x1a18fc4b5000d 0x111c0034321938e 0xa5e14b80068667)) (q (w 0x1a19cc687000d 0x12e40034195832a 0xd0e2638006867b 0x1a1a4cb63000d) (w 0x2d1c003434d96fa 0xd4e675800686a3 0x1a1aac4e1000d 0x264400342c5858a)))))) (q (q (q (q (q (w 0xd6664a800686af 0x1a1adc387000d 0x106c003435d89ca 0xd86523800686bf) (w 0x1a1b1c4f1000d 0x142c00343659842 0xa2e145800686cf 0x1a1b4c533000d)) (q (w 0x3ba4003406580ca 0xdbe47c800686db 0x1a1b8cc07000d 0x279c00341c18382) (w 0xdee260800686ef 0x1a080c0250201 0x1544003437d9802 0x86e10d80068707))) (q (q (w 0x4b2003c1a9000d 0x9413d412d804a 0x36012800c8353 0x1b3a020c0250081) (w 0x9401d427b804a 0xee0b8889a804b 0xec444805f113d 0x18c0fb80590d02)) (q (w 0xd3c0d2403b80b6 0x8a41158ac0869f 0x2f46328650870f 0x8121c7c0ef0176) (w 0x3ea1c3c03d070e 0x2461f84fb0efe 0x26c3e088471336 0x240878c0c81f7)))) (q (q (q (w 0x40c557807102c6 0xc21c86ff02f2 0xe1c02f439d8076 0x4cc34080fb1136) (w 0x1bfc0b180110262 0x43c482838f0872 0x227c04d87c1011e 0x5c402c803b073a)) (q (w 0xd04656803b80b6 0x1ecc09c8cf480b3 0x1294349405f82f2 0x1af443840fb82f2) (w 0x28ec52784dd187e 0x214c07d8cb9021e 0xec0b88589113e 0xc0a01dc05b00b2))) (q (q (w 0x69c1b5879b061e 0x4c445a888502be 0x40c1b3826106da 0x227c0bc842b0672) (w 0x22dc2be40598356 0x90c32883290b02 0xf44247830b053a 0x6ac0c5817919de)) (q (w 0x26c3e08261038a 0xca609c83d08607 0x984194830301ed 0x3de0d5858900be) (w 0xc3414e81390611 0x5e44cd8885034e 0x22d402f888103ee 0x5c42c4805901ee))))) (q (q (q (q (w 0x1660d5803b113e 0xdb4004813102cd 0x17e0bc80030206 0x56c1b5821d0615) (w 0x1c40b140f782f2 0xc0e21c86ff043b 0xc0e181849104c5 0xca673484930e86)) (q (w 0x9840e280f7021e 0x136419180ca81ef 0x105c05c841f01e6 0x6c1cb842f02c6) (w 0x266c06f8aa7034e 0x221c43f8881116a 0x1bfc47287a701ee 0x227c177843916d6))) (q (q (w 0x6c0c487b28037 0xec2c4805900be 0x6ec185401b82e2 0x17e09e836680b3) (w 0x32e060818b06de 0x2207bc03b0036 0x654098813d87a2 0xec07b817902ce)) (q (w 0xe1e666830a86df 0x56c1b5879b061e 0xc3c181439d82f2 0x4cc1b682cf038a) (w 0x124c3a1839d021e 0xec00d836f01ee 0x7141a98262859f 0xe04181c0090476)))) (q (q (q (w 0x314c13a8aad032a 0x3dc18a82cf0312 0x16240bc801b0182 0x6e02d803b02e2) (w 0x6e00d81790fd9 0x224201dc9650f35 0x3bc444940f794d2 0x11dc21f854e82e3)) (q (w 0xe340d2834f0a5a 0x23c1b28167019e 0xb3e145817906a2 0xb0616083490501) (w 0x8c26c8bef141d 0x8e00280210de6 0xd2606f89231091 0x69c1a9c0df1125))) (q (q (w 0x55c40283c10de6 0x9b4589436f8682 0x228c44f836f073b 0x2dac47284931136) (w 0xdbe2c5835d1112 0x21c44943a380b6 0x137c2098785075b 0x1af468d82271a06)) (q (w 0x124c3c5889f10e2 0xede4518b6b0f4e 0xeda080c10110f9 0x19e44d88a300ce) (w 0x7dc44483a300b6 0xe8e00d858b06ba 0xa741e085750691 0xdac0ab816d100a)))))))) (q (q (q (q (q (q (w 0x1ccc3a58055113e 0x2dac47284930872 0xd7444d83411146 0x55e444805b0b16) (w 0x69c0f9826d04c9 0xa74438834908aa 0xdac0ad816d0d66 0x1d2c2498055113e)) (q (w 0x228c47284390e66 0x162c1ae889b16d6 0xe8c444815700b6 0x7ce1d589fc82af) (w 0x61c06982d91395 0x211c01d8015161e 0x1bfc3a5887f110e 0xb141b340158872))) (q (q (w 0xd040ab81de8077 0x6dc15383c68747 0xf8c203872e876f 0xe9c43e839507ca) (w 0x137426f80ef09b2 0x1e0418b8627086e 0x228c113800b166e 0xedc0af829d10a6)) (q (w 0x1a4c247849d0d6a 0x5ec44f82c506ce 0x6c08f858902ae 0x214a1d1c05b0746) (w 0xede45183a78c6a 0xe8c0ad83bd86d6 0x222402d815702f6 0xe8e2c5835c82af)))) (q (q (q (w 0x16c1a0836f03bd 0x2114043884286df 0x277410b40879092 0xe221e1c119067e) (w 0x81411483898456 0x58c078803d071e 0xf0c4298067120a 0x26c3a586ff0f82)) (q (w 0x43c00d858b0872 0xcfc0ef836f02ae 0x21c40bb883680cf 0x241459b878110fa) (w 0x6c03388531146 0x16c1b78157021e 0x260c13f801480cf 0x25943a587cd0716))) (q (q (w 0x22046e284390926 0x5643388731106 0x164c03881a7043d 0x2dac37f88e502c6) (w 0x541e1857f0872 0x220c45a887f021e 0x55c033836f00b6 0x83c10b40158036)) (q (w 0x26a45c940678786 0x55e40e800909f6 0x10e437f88c50206 0x1b8c2878a8e82ef) (w 0x226c2c080131512 0x2abc0fb84930f16 0x5dc03889fd0756 0x162c1ae835b0856))))) (q (q (q (q (w 0x21f4090811d18e2 0x4e44f889310a6 0x214c08180ed02ad 0xd6c63880130296) (w 0x5400d84390dfe 0x61c096401386c2 0x1604021819b002b 0x224c44d88711792)) (q (w 0x162c1ae889f10fa 0x2cdc3b784390dfe 0x5d44298b6b0f4e 0x158a08ec01b0026) (w 0x66c68d81870d86 0x21c45e486bd161e 0x1e2c21c86ff1136 0x214c44f887d0926))) (q (q (w 0x16c00d8013023a 0xcfc0fe40139112 0x4c08c87ec823b 0x4642c580668243) (w 0x52e13e8ac080cf 0x1c416c881b053d 0x16b41f381d50d16 0x8bc3c18ccf1356)) (q (w 0xc5c054882904da 0x124c3e684390e96 0x55e451828b10fa 0xa2c3c18477199d) (w 0x4840ab801282eb 0x3c4a0abc8530036 0x8cc1368b191aa6 0x5de31085590c96)))) (q (q (q (w 0x5dc17882330295 0x18846808a8907b6 0x1f045b588e50d02 0x335c44d85810136) (w 0x99a0a5c4390e96 0x9b4560864b0622 0x1cc0a581f702ea 0x226c402858119ae)) (q (w 0x1d2c14587831126 0x6c43e80910872 0x214c009812102ae 0x52e0bd87ec80e7) (w 0x245c444801300e6 0x52039c0130122 0x224c44d8bc90b02 0x1bfc5878b6b0f4e))) (q (q (w 0x21c40cd81578872 0x21f40a584390dfe 0x1cc009801b10a6 0x3f2009c05b0242) (w 0x90418340738206 0xdb40a383a30162 0x46400981030432 0x3f62c5831f023e)) (q (w 0x85c1e189e106f5 0x46400d858b01fa 0x3f619f81df067e 0x1ce00980731111) (w 0xf4426e829d0b21 0x21d435e85810b5e 0x2dac472886510f6 0x98444f809b0f82)))))) (q (q (q (q (w 0x2a9c1cb837e8243 0x227c5b588e50b02 0xb420bbc261000a 0x15f41ee8d1b08aa) (w 0x1e2c113817710d2 0x124c44f8b370ede 0xf74021801482ef 0x1bfc0bb886f01ee)) (q (w 0x1e9c59b876f0872 0x984005889f16d6 0x5602d889b0242 0xf44011828f0485) (w 0x174021c35f0f06 0x4c00d80151146 0x32fa00ac07301fa 0x2c3c09680830736))) (q (q (w 0x3714433805b030e 0x21fc43988811336 0x2dac37f87a7002a 0x6c07e80730872) (w 0x241538142802b 0x10ac51f83d115fe 0x5ec19c818904a2 0x4c07e8589002a)) (q (w 0x4643f6835c802b 0x20e2c5889b00e7 0x90c07ec327060d 0x3041e082ad034a) (w 0xb5414f41218682 0x2b040c285f903b2 0xa1423088c91436 0x239424987b1100a)))) (q (q (w 0x21f4090858116d6 0x20e4498083113e 0xf040da80370ba9 0x60a090c341079a) (w 0x32920a1c39308ce 0x69419380e108ce 0x24c1a080c10a32 0xc2a0bbc36701c3)) (q (w 0x62c12f81a5064e 0x5dc00441838182 0x50c0d24177814e 0x3040bb827702a6) (w 0x5402d80830682 0x20e444801b0026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(1,14698537099),(3,1499250),(6,36573585121551188295385113),(7,75869282744861756715630768),(9,126458871070766),(10,136354878717998),(11,70730204155692637529309210),(13,126458871373870),(15,621521164245898494469209456686),(16,119856365101171),(17,8781632060570597220398),(18,130870426294833415283015702),(20,34760565381062160053256230),(21,62871559003791606865297543),(23,121510666289266),(24,9187564043226246438958),(25,4827783000353563953548035236085806),(27,16846266539),(28,932325396812218414),(29,1017907533023428654),(31,8892384613398117736590),(32,3911173644627768205335),(33,8892312528861145227310),(34,4169401053807980699680),(35,886437914542995161661605470246),(36,120960977158258),(37,61057284817148273964965934),(38,1058472370967797806),(40,16040910894),(41,70730425570698803507068954),(42,1441251944437350432),(44,101167352061998),(45,33),(46,1035928528602734689),(47,75262384554054799248637998),(49,14698537006),(50,1062944630352519214),(51,71032878386531351086915630),(57,15772434478),(58,136904298946674),(60,1117005966950203407),(61,12415533088),(63,9187564039927242539122),(65,1035951073490001966),(67,7342801794834034015669378200551466),(68,61057026490673648194641966),(70,6383339152709354840110),(71,579422134675060176569446064174),(72,1085481321864765486),(73,113809051181102),(74,113809051148334),(75,648596970684858415),(77,420),(78,8855491120853323202574),(79,75264487744112722489704563),(80,75264487721589223304855667),(81,7969822186296535294095),(82,109416420787237731149889578),(83,136903090692231),(84,66524144861216),(85,11437499269896189689875),(86,235847391854606),(87,616566683599811958333391380594),(88,1085468126920122414),(90,132507057348654),(91,9187564043223227039859),(95,75264487744117669956313203),(96,136901479964718),(97,50179594204055519082160519977472548870),(98,101167351783470),(101,136901479981102),(105,1441214006856851488),(106,75264524673637911385997427),(107,1085491215993020462),(109,959364587500806291),(111,108203325485551235583762470),(112,616566984982527457022920515630),(113,12282405043),(116,12148170899),(117,130875001371090471709048857),(121,1992356458997280227334),(122,136343468826656),(123,9150639029324633497699),(124,136904701501593),(125,136354610241650),(126,136901480063154),(127,9224218814200371265582),(128,65890626570053295817523249),(129,13892640814),(130,959382729845317768),(131,1504245711217672239),(133,972877036053012616),(134,1121523314097201198),(137,12148170866),(138,12685058205),(140,2056427),(141,15772000427),(142,1925166),(143,15771983918),(144,1130536011513864238),(145,113813144936583),(146,1058462474557808839),(147,10537361555),(148,98415552807026),(149,16845791387),(150,7342497225312352008637223834566662),(151,14698127515),(152,14698111123),(153,14698111115),(154,614091105900306089425457766568),(156,12013887643),(157,123709286916303),(158,824256598142697518),(160,16845725851),(162,1747458235386396716),(163,137451571396778),(164,137453652058266),(165,16174170158),(167,74962293200719308578742414),(168,1657386792527921199),(169,1121528812057813107),(171,4746653365563262484135353503711238),(172,157232310435854),(173,137451571331226),(175,137451571396762),(176,1585320401323098144),(177,157232310468622),(178,9187564047073665196048),(179,137450900242586),(181,67707889498576275437781052),(182,103366039781530),(183,1342130966025822218),(184,128658296430691),(185,9150670557277851451599),(186,72846414743935885512097838),(188,2056411),(189,2056306),(190,517972787999858726),(191,16845873323),(192,594278926746589194618074308696),(193,1121496924005982254),(195,50032745381907),(196,12282388594),(197,11611234350),(199,136904298438801),(202,1126020315312381998),(203,65894057930196371574030368),(205,1288072927828508679),(206,222104838832168),(207,8855491124144945102947),(212,96725355219765863794286610),(213,11476754478),(214,16845791403),(217,12282388627),(219,12685041835),(220,16845873331),(221,100616656707630),(222,92919940833326),(223,127004935774254),(224,100616723734642),(226,100616522227758),(227,127005875298350),(228,127004801294382),(230,1040455770146414638),(231,12684992669),(232,1035920284480225327),(235,136904701501455),(237,113811265773614),(239,1949810),(240,16778911790),(241,12282282098),(242,8855509141299683614927),(246,9187518998981891260583),(247,119860660068467),(248,74962256325246109491863718),(249,70730204160195141538209838),(252,9150666053128870813811),(255,12349530226),(257,1925327),(259,53331615809553),(260,137451571331219),(261,136904365744242),(262,136905372541043),(263,9224191776658681651246),(264,9150404794864540024864),(265,16845947026),(266,6936795525814429106322),(269,1080994768225058955),(270,157239759601690),(272,1126034057664290930),(273,137451370094746),(274,9224435015573411848331),(278,41377109986659805396471185349784305808),(280,1085491220020134002),(283,100617259810848),(284,1121520014421336178),(287,138004280434854),(289,100617327837352),(290,9224196289056348545178),(299,97318256042030),(300,97318255845422),(301,131403519189038),(302,97317987409966),(303,94019452526638),(304,9150666050926625734753),(305,792727004046802990),(306,1071953479747289134),(308,8781483443983997845550),(309,1071950180943773742),(312,579421832443434104786875187270),(314,103366375325810),(315,136901480063123),(317,4206132396423546994706),(320,12349530259),(321,8781636564172573728814),(323,1468231208118312966),(324,97318390079534),(325,1085493966248714286),(326,97318121644078),(327,132503030800430),(328,2878016373708214689802),(330,1504258905692782599),(331,14765744275),(332,1504246261309063182),(335,274748167525040156),(337,6774919089568719059797132448415758),(338,8707921672962383143112),(339,136355885252797),(340,1071985917689413805),(341,2332742040212813377453618920423446),(342,1071951828801929262),(343,2029376059480614297610),(344,12684951709),(345,16779141166),(346,1974507),(347,1925351),(348,126456119320623),(349,10537361542),(350,846769099258085422),(351,1125998874835779738),(352,1126000523700551827),(353,100616723710066),(354,15167807602),(355,1504246261309030414),(356,819754100241612915),(357,1040451924339040370),(359,4888640139939753251634003684778030),(361,16643465271),(363,9224218813652360577139),(366,26391433445390),(371,129205233991726),(377,129204562903086),(378,1949915),(379,8670987648567409328174),(381,1130540411842781353),(383,136904701501582),(385,467996649589460254910380392494),(386,83566910693408),(388,619036214013429185887015944234),(394,986388935117963421),(396,123709890978002),(397,179771359182854),(398,9224430507025579196462),(399,129758144512046),(400,103366375194738),(402,1396207697397170198),(404,6752274034176901251098),(405,123708950913052),(407,136905573703833),(409,129203958825006),(410,1116994424628740273),(411,136351858475160),(412,12281856078),(414,15503081518),(415,16040943662),(416,16040714286),(417,8892154900677513232430),(418,8265069148673967251488),(419,16040878126),(420,59489240927859545990974223600937484326),(421,1071960626773999662),(422,12282183794),(423,7637762789018090717230),(424,9224191785455781560435),(425,108207346902782001944551462),(426,1071953478069346350),(427,8670816491441074028659),(428,128105386967206),(429,1035941725963640878),(430,131957167767598),(432,13892468782),(433,127005875134510),(434,137451101569178),(435,94018043166766),(436,846761401334513710),(438,100617327558790),(440,2056419),(441,15772475506),(443,137453651968147),(444,1040428282355720238),(445,129202952192046),(446,1058445979601313907),(449,71032435610610043215306798),(450,127008761307337),(451,75264487744095128357593203),(452,1441178272057876512),(453,175925618933792),(454,132503232192558),(455,111834272426507672301527059),(460,55012618812083878371573806),(462,100067437387808),(464,55919534564746432043073582),(465,1080993118621163566),(466,9224412488779315757194),(467,100063678791712),(470,109416272695370633831899178),(471,8781442906089055207470),(473,1085464278629400622),(475,136351656149024),(477,1040455773435060407),(478,136352126910496),(479,1121522765348094066),(480,113809185431598),(482,1121528813869990002),(484,71939609680759817162260527),(486,132503030603822),(487,62125561348110),(488,100617260425262),(489,123708950945945),(490,68010158000120707742744718),(495,9187564044321865908271),(496,1085460978416599086),(504,1044962122311065646),(507,62127708954656),(513,71939720325195463675461770),(520,932356186828791854),(523,2147663886),(527,58830448975883),(530,53332488683552),(538,75264524655623515695136815),(539,30790016974870),(540,432),(541,132506251821089),(546,132503030833198),(555,1121523315976249390),(559,905332938857717908),(561,127008760717358),(565,544750442739634438176733528204),(571,72846377850447738092994606),(572,123709286916241),(575,9187559539076863623283),(576,132505379938449),(578,15100780689),(584,175933739171872),(585,413),(590,14295916658),(594,14698569842),(596,14161174642),(598,981901281160478835),(599,9150666051479267237934),(601,127005875388462),(606,1950085030084870158),(613,1035928531555631151),(615,465519862336850895076083253388),(625,932338592495321134),(628,72846525437937515333238830),(635,70730204160225930078437422),(636,14564294809),(638,1121528813467697312),(639,132506251927705),(642,69521278381151396682121331),(644,1121523865396904051),(649,74962256293718159294316590),(650,9187564043225642967086),(651,517972787932479526),(653,1040455772629164078),(657,75264487744117670560727155),(666,1121528812326428718),(669,621521164245916521515055407150),(676,827014676446789737160865398798),(685,123708548259985),(686,9261346482380917030961),(687,1071947980309143598),(688,12683968544),(690,123709890977999),(693,26391433527334),(694,1085497268072366281),(695,113813144936562),(697,1085496168560328873),(709,15436898419),(710,15705333875),(718,463901001410535438),(720,127008828440743),(724,11437526324480443850790),(734,15053083657681976754216),(742,72846562295386971605172393),(745,9224489053819258683506),(746,1071953479747092526),(772,3357663246469174509575),(787,4464621025927824343072),(791,1657386792259289136),(798,8892402628897749311664),(805,3758489632),(810,123705863839768),(812,134704335839346),(813,75566497788542397917061258),(817,1126034062429274226),(826,136905641074802),(829,136355885252723),(833,131953543487632),(836,824244503044833341),(838,544997681010171936),(841,1126036261452791922),(856,62126433886240),(862,508960090113040416),(865,213856219643910),(869,218254266155014),(870,213308745809960),(872,222652312666118),(873,224851335921670),(876,9187577558973267247304),(877,3514655),(889,1071953479478657070),(894,136905573728409),(895,3547423),(905,3186987),(910,463901001343385614),(912,3547439),(913,136904298856608),(918,1080990362527006776),(921,3547447),(931,4169432579003828797472),(933,3547457),(950,3481935),(951,3514703),(954,15101214873),(956,3514721),(958,1053965472738427036),(959,13490135175),(960,3514715),(961,16175194158),(967,9664323599),(971,1053957225595887754),(972,3449191),(973,4026990624),(978,3416427),(979,3481963),(981,1121515066619011186),(983,614091106047884545614090436808),(990,10201014327),(992,3449203),(1000,66527433523256),(1002,65289816399338940839116936),(1004,1085498366912733360),(1005,132505043869831),(1007,1441283825912373280),(1009,123709756219506),(1011,544997684231667760),(1014,16779190318),(1016,927841588460568591),(1024,16106528815),(1027,819740904289173527),(1031,981884784526180375),(1037,50029926785038),(1040,1040451374582743155),(1043,175925887434784),(1044,1441218405239021600),(1047,136904701305001),(1051,12766200861180407021594),(1083,136355885195379),(1099,8486515705333084176584),(1106,70730425516595134570651674),(1111,3383583),(1122,1288082823433101326),(1135,127005942538286),(1137,13824811023),(1138,3481959),(1142,827016490425324027076103684110),(1145,74962256325246109491986630),(1150,16779108398),(1151,1085484072321990795),(1152,1126024162059640946),(1154,2147696662),(1155,11142297321521979711530),(1156,1441214006924009504),(1158,9150670557278187004109),(1160,123708950913169),(1163,15033565217),(1164,1035941174395953286),(1169,1396182408629731366),(1171,136355885252793),(1173,1712329),(1179,136904768422041),(1185,3449143),(1191,1013431426891784399),(1195,3481903),(1202,1117015865104793657),(1205,62129386946608),(1216,63779392602162),(1225,43433863675930),(1229,8634112177563386011744),(1230,116560246309013),(1231,1008926173768187931),(1236,14295441555),(1245,1071971074416164999),(1247,11807033199947459985440),(1249,15975704552955713945614),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1256,13208332681418425950255),(1258,136351656902713),(1262,9224444022773874122891),(1265,11806461172968749006865),(1266,1117024661197414432),(1274,1277985),(1275,1085491220020134095),(1277,113252852039706),(1279,116562125750425),(1280,15101190345),(1281,123708951331019),(1286,69521278381148097542848667),(1289,1013411081966788756),(1293,7583760401),(1295,74962293218737005958660296),(1296,13288824979),(1298,14094557319),(1299,136904298930380),(1302,121510196502728),(1303,1121523865061326963),(1305,123709890977992),(1311,1126024165952209010),(1313,136905573990569),(1316,124807925784691),(1319,136903895752818),(1320,16711950546),(1336,15503868111),(1342,1085494518957400233),(1344,136904768463029),(1345,10200997911),(1348,58830449360938),(1349,950359589014364275),(1358,9187577558973267321032),(1359,136904298954960),(1360,1720409),(1362,130307229155533),(1363,13208413754460270772294),(1367,69520872399636293500321838),(1376,4026925088),(1379,16779190507),(1383,9187514500330670375112),(1389,416),(1392,9187302805306506182800),(1405,16779190479),(1406,9224457533571481575594),(1410,121510196109427),(1415,1288079526508888075),(1418,136905372786895),(1422,15503917257),(1431,136904701649103),(1434,1121528813870399654),(1435,428),(1440,65289816507440175504367752),(1441,74962256325246109491724454),(1442,1103501769634365555),(1444,43433863675926),(1445,1080987069696835665),(1447,62126165450784),(1448,1085491220020101280),(1460,16711885004),(1461,424),(1462,8781717648759559110798),(1464,1121528812863561843),(1466,1085496718383653081),(1471,136903225057395),(1477,108208048433055081739894822),(1481,75264487744112722489966707),(1486,1441214007192444960),(1491,127558852821199),(1494,481935193277063238),(1495,1085495068646301872),(1497,14497210503),(1500,1121530462131069129),(1501,113259563843727),(1502,15503917263),(1503,8486484171884657164403),(1507,13208413748962376736809),(1508,128657490829387),(1509,1080992018774827176),(1510,121510599155912),(1511,14496718962),(1512,1126036811208630386),(1528,127007485812883),(1529,1117024664487215311),(1530,15503843343),(1531,175925618933789),(1532,1117024661197946937),(1533,1080977167783157775),(1537,13577731441902855397424),(1541,15101116569),(1548,213308745850927),(1549,123709890822301),(1550,1013428677374443677),(1568,10552573551335520911386),(1573,1008925625757204537),(1575,1071971074416189575),(1582,14295441522),(1583,14496981139),(1584,103915862761628),(1587,136901480038553),(1592,16711803081),(1593,594279228978066643760893263987),(1600,131957301944492),(1601,127008761307302),(1603,75566645362495540570570894),(1606,1666447868322136114),(1607,3154378769),(1609,1360149213027319846),(1611,936862535235256395),(1617,1071976022487457934),(1620,15638134985),(1626,1071983720074961031),(1628,14698102898),(1633,71333560143779537324466315),(1634,1121517817747382456),(1635,9224444022773874532522),(1636,113259361722383),(1639,8892402628897749205164),(1640,100617461899378),(1641,136351858450599),(1648,69521278381151396480745587),(1650,134704335847539),(1651,1121523862913581171),(1655,75566497788544600430035082),(1662,8302016736649549185180),(1664,517973337956999210),(1666,126451555590243),(1667,123159933321309),(1674,9187577558973266985127),(1675,66497856869814173953056908),(1687,131957033476281),(1702,7969822195093433688199),(1724,1121530463808970936),(1727,136904768413877),(1729,927826745054322822),(1732,9187564047074537840816),(1738,1013430327245922507),(1762,8265123242997524987979),(1772,6125438744705404038538038238920710),(1795,8892402629996791070865),(1801,213858702778378),(1802,1013430876934668495),(1805,123709823328401),(1822,1010267275345448851108805279782),(1834,1121528813870096557),(1849,119857237680263),(1856,136905372278937),(1864,1117005969499996217),(1865,136901614207129),(1870,108203104088588605979025455),(1910,10470228001),(1921,10201538617),(1924,13208904651218371526694),(1925,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11545d6839b02ad 0x224c44d887d10e2 0x1cc041801b113e 0x1f6421441438b16) (w 0x69423d860500d2 0x1014004827702a6 0x81c3fb83cd06aa 0x10c3c180c110ca)) (q (w 0x160414a812c8087 0x4b6449806987ba 0x2c3c44d83dd030e 0x10e437f804310e2) (w 0x2dac3d38b370ede 0x6c0a1858b00e6 0x560418013002a 0x1dbc3d38b0f00d1))) (q (q (w 0x2cdc0c38b6b0db6 0x21cc4408dc510ce 0x20c02d801510fe 0x1c00d858b00e6) (w 0x159414b40138026 0x84200ac3670026 0x2abc44f836b0782 0x54167836505ae)) (q (w 0x14a200ac04d02f2 0xeac22583d5129e 0x2540bc8c871b2a 0x560098341002a) (w 0x5e408f865b06cd 0x320414685cc8037 0xa5c0d280990a7a 0xdec663831f05ee)))) (q (q (q (w 0x23c1a88365067e 0x4c0bc820f0036 0xc2200ac0150b16 0xdac0af829d1a0a) (w 0x5e444d88a300aa 0x7dc08f84930e86 0x5e400a800506a2 0x129418c8048802b)) (q (w 0x1e5c2bb40438026 0x10a024c1790a56 0x11dc5d74015802a 0x19c1b2835d071a) (w 0x1362c58119023e 0x19e04a83ab09ed 0x1b6c0ac881b101d 0x28b42244069966e))) (q (q (w 0x127c651813b1c2a 0x2dac472835280e7 0x69c2af80a88107 0x214c45183410106) (w 0xcac54140839136 0x20c03881591036 0x21f459b86db10a6 0x4c0268013113e)) (q (w 0x2d43204083802a 0x20c238814f04b2 0x4c00a804d0682 0x21f41d6889a8107) (w 0x2dac3d381f710e2 0x54009804d0106 0xbb406d867a8107 0x364187836b01d2))))) (q (q (q (q (w 0x26fc1c58ac1034a 0x1d0c0c5826d051e 0x1a440340b58926 0x1a659b86db02b2) (w 0xd240d3839d04c9 0x5b4359829d113e 0x226c02a836b02b6 0x2dac3a1873311ca)) (q (w 0x5402684930872 0x15604188a30026 0x228c02a839d02e9 0x54009804d0106) (w 0x47c2c4803a809b 0x47c00a8067009a 0x19e153866280ab 0x21c2041c17b036e))) (q (q (w 0x15dc1cb844f058e 0x105c54184f51816 0x9c206dcb370ede 0x10dc0ae8c410b5e) (w 0xe5c0fa844f061e 0xb42e7857700f2 0x1dfc27a8e1b1816 0x10da016cb370db6)) (q (w 0x36c01689d51506 0x214c0de811f0026 0x20c15e815f053a 0xbc44f8693093a) (w 0x162402a803b02f6 0x5600a804d023e 0x2672016c56106d1 0x13d46a68109031a)))) (q (q (q (w 0x57c0f581e9137e 0x1a4c24e8083057a 0x9b4016826d02f6 0x4c2498743002a) (w 0x1fb408f8589009a 0xe9a00ac04d02f6 0x228c0bd815b06d6 0x135a00ac04d002a)) (q (w 0x2a0c27a83ab07aa 0x50435a402d920a 0x26ea01dc341002a 0x1352026c341012a) (w 0x9c0c887d5020a 0x241454184f50f1e 0x21c459b86db02c6 0x4c41b3802790a6))) (q (q (w 0x540878013025e 0x3345a240558076 0x21e043884a812b 0x13d4242855b1419) (w 0x58c438878f01b7 0x21c5418b370db6 0x2dac3d3810f120a 0x7dc08f803b00aa)) (q (w 0x15da01dc0150026 0xd74274863716ea 0xc7418f82830a42 0x5e42c58013067e) (w 0x212c06f884c80ab 0x9ac01681a71092 0xd040b18071155e 0x2dac4728b370db6)))))) (q (q (q (q (q (w 0xb401c814e805b 0x4cc08780131146 0x5401d80550262 0xdac4148078805b) (w 0x4c01380088073 0xb40988133021e 0x135a013c015025e 0x5cc5578b050882)) (q (w 0x11c4274804d16ea 0x46418e831f0746 0x2aba016c58b0026 0x1b6c10e835b03e6) (w 0x54087802d166e 0x1352016c0270076 0x1574104805598e6 0x36c03c80390152))) (q (q (w 0x58c541807109ea 0x43c0098853120a 0x124c3a1803b002a 0x9c0168b370db6) (w 0x74c27f8e728073 0x17543f8828f1506 0x58c03883e104d6 0x1b6c0878013120a)) (q (w 0xb401c8783166e 0x9e00a803b004e 0x9c0ef402d86c2 0x162407d4039867e) (w 0x174a01dc0270072 0x302c0c6801d0216 0x5ec4828a8309ea 0xb1409b836710a6)))) (q (q (q (w 0x4c09c81ab021e 0x5401d8589004e 0x19c0a3401d8072 0x6342bc406782f6) (w 0x117c19a83a080f3 0x1e473980e70762 0x302c62e80670226 0x1c44298a8309ea)) (q (w 0x1b6c009890502c6 0x7400a810f166e 0xb14016803b005e 0x5601380390b12) (w 0x760b480d70875 0x98a00ac05b0029 0x105c03887f1064a 0x214c54184390e66))) (q (q (w 0x58c54187f0804f 0x2bc59b86db120a 0x28cc3bf801a805b 0x5e410785070092) (w 0x4c2c5835d011e 0x6c12d802a8073 0x1e3c23c81790d6a 0xe4541815900e2)) (q (w 0x214c29e8a330db6 0x62c2a0806f10e2 0x13cc024853f011e 0xd740bc820f166e) (w 0x4c00a80630b16 0x2e4a015c1790fda 0x147424d8a9f16fe 0x5400984f309aa))))) (q (q (q (q (w 0xae0bc87ed0056 0x542798c710a45 0x131454e40398026 0x13cc49584d50a0a) (w 0x2a7c65485088077 0xee279803b159e 0xac00a80130072 0x36403980d08073)) (q (w 0x9640d28367035a 0x5b417181088093 0x12b462f81a50192 0x4c02484d50986) (w 0x1245828a508093 0x1fb41168035003e 0x31c454f8723009a 0xa2c3c1802b09e6))) (q (q (w 0x4c23885350122 0xca00fc039002a 0x1a5c52186390046 0x29446708483098a) (w 0x1e0c2798b71159e 0x4c0158039003e 0x5403a801f802a 0x63418240238026)) (q (w 0xae0af82bf06d6 0x214a019cbb91539 0x135401986590056 0x5ec0178579153e) (w 0xce33a86d88057 0x5ec0f0814b0055 0x8c0ef83470416 0xae0098015003e)))) (q (q (q (w 0x24ac0c68e730761 0xbc2bc8a9f09b2 0x13cc015810f005a 0x5ec0a581e10046) (w 0x16c0098015003e 0x62c1608366802b 0x5e4001836d02ce 0x692001c0150206)) (q (w 0x73c3cd830f00b2 0x34200fc36b022a 0x97c19d807301ba 0xc341408a010376) (w 0xd9c00983d30682 0x3fc0d680150206 0x8e00a8103003e 0x76c1368f030715))) (q (q (w 0x8c451816d06da 0x40c009801f07a6 0x7e00a84390e96 0x6ec06882e50349) (w 0x100c186828100e6 0xd9c43e881b00e2 0x4c0c581ab035a 0xc08e81030682)) (q (w 0x5400f81e11066 0x5b41b58236803f 0x12c1f68a028047 0xdb40ed8093069e) (w 0x40c009802301c6 0x294200fc01f002a 0x2fc6388a9d168a 0x4c015c42b0672))))))) (q (q (q (q (q (q (w 0x16c00a801f0006 0xc3412f814e8007 0x40c0d5836d0026 0x974186401f802a) (w 0x190c2228243029e 0x18c00f80b1026a 0x4c2388341002a 0x40c0c5805e803f)) (q (w 0x2b82016c0150182 0x3843918c1d06da 0x11c408184f318e2 0x4c01687ed0242) (w 0xb600a842b0672 0xe08e8003003e 0x123c14e81710ca1 0x6ac00d8cef07a2))) (q (q (w 0x10c04d87c102f2 0xac45a0401b802a 0xc2c1d881bb0796 0x207406284f51816) (w 0xdac3cd830f0646 0x52400d88a302b6 0x5e400a801300b6 0x55a00dc11d0006)) (q (w 0x47443e805b0016 0x2cc096889a8017 0x1e9c587800b06ce 0x2cdc5b586db0ede) (w 0x474001887d10e2 0x20a005c05b0036 0x5ec0c48321147e 0x4742c480150016)))) (q (q (q (w 0xc3c0628bbe8017 0x9940e28bbe803f 0xdac136815b0d66 0x6cc00f879b0c96) (w 0x7e161805b0046 0x8e14682890485 0xd5413281c506d9 0x2c00f40238046)) (q (w 0x2e00a80030036 0x27a00dc0cb0029 0x3040bc84f30292 0x6c161803b0586) (w 0xc00a80130016 0x6940d680fc803f 0x543f680c10316 0x120c1588192806b))) (q (q (w 0x319c44b8acf09fa 0x77c00184f3041a 0x5400987830182 0x7c005803502da) (w 0xe5466285768007 0x330c3028633144e 0x36242ea800f0012 0x90c0dc81c50602)) (q (w 0x38c0d98343071a 0x3043f680350006 0x4c00f87830016 0x444824003802a) (w 0x2e59b86db02c6 0x334007caa10e59 0xf441838367061e 0x228c0018139002a))))) (q (q (q (q (w 0x4600181410fda 0x4cc098813d0029 0xe5c784401f8006 0x227c00480570822) (w 0xd60d388a30206 0x334140830f001d 0x2394001830d006a 0x3e451801516d6)) (q (w 0x7140018919177d 0x5400f800f061a 0xc01a84e2801f 0x6cc5b588e50022) (w 0xca200fc015001e 0x4cc5df4035838a 0x44087803506da 0x3c00f80030366))) (q (q (w 0x19a007c05b002a 0x3c0bd8189147e 0x4408e8589002a 0x17541878490801f) (w 0x1b6c0b18071060e 0x1e0c21c874b166e 0x3c00e8003021e 0x7600980150022)) (q (w 0x38c0d9838d075d 0x440078783003a 0x6c007c003002a 0x4c031802a8023) (w 0x4f200dc015001e 0xc01d81310266 0x6c00a8013001e 0x7618182748037)))) (q (q (q (w 0x319c057819319f9 0xe0400e819509e6 0x28fc0e0890103c2 0x6c0bd82750416) (w 0x4c001811d0b12 0x6e0088015001e 0xdb4046819308fd 0xc008812f0266)) (q (w 0x90c1c38301065a 0x4c00781890182 0x78401d801b002a 0xc00d81890256) (w 0x4600a800f0026 0x6e008802d001d 0x29441d880cd0425 0x52c18681c5041a))) (q (q (w 0x4400d87ed0256 0x540098003001e 0x3e2c68bf30007 0x46001833d05e6) (w 0xc009c46306cd 0xa00ac2f30b1a 0x760bf801b91fa 0x21c200fc8291145)) (q (w 0xc28980710546 0xb34080402b82f2 0xe5c01581bf034a 0x137426f8b1d11e6) (w 0x163400180510c4e 0xc5c0bc8b370ede 0x228c44f802b8152 0x57c4448853076e)))))) (q (q (q (q (q (w 0xbcc008818b003a 0xdac00f8852803b 0x67458786d0803f 0x21c41ba819b10fa) (w 0x8bc40284851066 0x1b6c18b80a91436 0x10e43a580d3166e 0x5e442980f51146)) (q (w 0x7444f83bd02be 0x16c00a80b30022 0x27d2008c003067a 0x73442980f50562) (w 0x59c0b6837106d6 0x6a008c0030022 0x29c200ac011035a 0x4641b2801d9516))) (q (q (w 0x8ec2d08264805b 0x2a2c1738051034a 0x541ae811906ca 0xde201ac0030022) (w 0xb404c8035051a 0xdec1078351000a 0x5400880030232 0x56a007c00f000b)) (q (w 0xac451401f803e 0xe2c4b28bf910a6 0xae21c874b1582 0x228c5a589230a91) (w 0x9b41cc835500e2 0x1ccc59b876f0056 0x2d0c0d384af0872 0xae2c6800300a2)))) (q (q (q (w 0xbe44ea81911425 0x1dd4013402d90a6 0xac016868318e6 0x2416481a305be) (w 0x12bc21c8733053a 0x1445a18cd3034e 0x2592013c58d0006 0x275474884f50d7a)) (q (w 0x1374429889f05f2 0xa7401380cf09aa 0x2d0c0d384390e66 0x7c2c6800300a2) (w 0x1d2c00a808f0022 0x16002800f0872 0xb24135828d1775 0x140d081bf06f2))) (q (q (w 0x440018051001e 0xc19e805b002a 0xddc5e68296800b 0x146c1b38bbd070a) (w 0x3e001811f0b1a 0xea4641825f09ed 0x47c2c68011823e 0x42007c003001e)) (q (w 0x47c2c6800f02f2 0xa3c2b9400f8006 0xbb443b806c8023 0x13fc60d83371a2e) (w 0x120200ac0dd090a 0x207440286411352 0x22240068207016a 0xd9c028887110fa))))) (q (q (q (q (w 0x47c2c6800308c6 0x15b400a813f062e 0x6940d5817f006e 0x118c1b3818b0022) (w 0x142c6801b02f2 0x228c08f800f0006 0x5e43be800d90a6 0x5608f800f0036)) (q (w 0x113c00b811710f9 0x2d43208e071066 0x118c1b3803700a2 0x163400d8179001a) (w 0x47c0078003000a 0x3a4009400d802a 0xc0068011034a 0x47c2c6818b000a))) (q (q (w 0xef40b6400d80b6 0x69c1d94011801a 0x2a4399826d05f2 0x214c45183170872) (w 0x140068011053a 0x16001833d00b6 0x3600281410035 0x4621c80eb10a5)) (q (w 0xde41468d830665 0x20cc1698bf68027 0x175413682bb10a6 0x1440b1807108c6) (w 0x34002810f0006 0x1d2c59b86db0b1a 0xcf402d811d0872 0x7c446f40058006)))) (q (q (q (w 0x23f2006c1c700a2 0xc002800d06e2 0x560e381e2801b 0x163453e82430619) (w 0x340e3811f0316 0x12ca00bc003000a 0x340e380170686 0x1400a8003000a)) (q (w 0x32417640058006 0x3a426c84db0d22 0x163422b81a50b46 0x1ad40bf818b023e) (w 0x360018051000a 0x1a7c17584d101a1 0x3a4006859b0d32 0x47c2c68457034a))) (q (q (w 0x360c58003000a 0x562d18d2f09b1 0x542cd84d1145d 0x3417280d1093e) (w 0x115c0d2805101d2 0x62c001811f0b1a 0x23b4406400d800a 0x1dbc42988c5101e)) (q (w 0x2cdc44484170db6 0x5e0c78015823e 0xbac0518069000a 0x163422b81a50d36) (w 0x1ad40bc818b023e 0x1c40018051000a 0x13ec5e580148037 0x3a4c00b8068802b)))))))) (q (q (q (q (q (q (q (w 0x1c404c80150036 0x16942d586f3072e 0x1ad40bc800f001a 0x115c1b381ab00a2) (w 0xc002811f0b1a 0x96417f400d8316 0x3e0018005001a 0x22243d88c03113d)) (q (w 0x195200ac26d0926 0x113c39186830022 0x9b424987b10c5e 0x16b40078015113e) (w 0x14400682570b4a 0x47c2c68457034a 0x360c58003000a 0x47c2c684630005))) (q (q (w 0x3c02d800c801f 0x340a088fc801b 0x2a2c1d2400d8006 0x5e41b28167041e) (w 0xa007c00d0006 0x5b2008c00f1042 0x4340d281cf003a 0x3400180050752)) (q (w 0x13742128888802b 0x145978bbd1a0e 0x5600780150006 0x3e4683842502d5) (w 0x13740018005165e 0x45417182e90d36 0x54074816d06d6 0x3c00680050022)))) (q (q (q (w 0xd441c181a48023 0x85200ac11906fa 0x1940cc40178562 0x1ac0a681550846) (w 0x135427d8b6909e6 0x2a2c06381cf000a 0x5c0d281cf02da 0xc00a858d039a)) (q (w 0x56008800f001a 0x6941a580710139 0x14a00bc00300a2 0x13740b0801b933e) (w 0x5c0b68a8b09aa 0x16340e680151a0e 0x2cdc3bc800d0006 0x560078011023a))) (q (q (w 0x209c26c830f03d9 0xdac0d2823b04ca 0xc2c681cd00a2 0x1427984390e96) (w 0x5b45458a50802f 0x340028015002e 0x22414d4015823a 0x5542cd8bcd04ca)) (q (w 0x1445b480610426 0x1a6c34c85c50012 0xb8416d8003000a 0x4540b680e905be) (w 0x541b281a30342 0x6046254017801a 0x209c26e86fd09e6 0xdac17182e90d36))))) (q (q (q (q (w 0x6a00ec4390e96 0x13742798d07084a 0x5b417082db0d36 0x5c1b28119003a) (w 0x140078011002a 0x5e447e400f801a 0x2fc441040118006 0x5600780030022)) (q (w 0x9941d78a491441 0xd5c00981a50476 0x54001805106ba 0x21c2009c00d001e) (w 0x58c03882ad0f1e 0x7340d28b370db6 0xc02880130b1a 0x340078015021e))) (q (q (w 0x1e0468388368027 0x2541974017966e 0x3b400b8a51103a 0xadc429810f120a) (w 0x5400880130576 0x3e0018005001e 0x32d41b882b30b19 0x4602881c904d6)) (q (w 0x34008805b001d 0x36001833d0006 0xbec0d28445016d 0x3e00187ed0296) (w 0x4617082db1af1 0x245c68381971149 0xaec58a803110fa 0x1374008816d021e)))) (q (q (q (w 0x2a046678515079a 0x14ec0e4800f0346 0x1fb42c68179047e 0x340a585bf056e) (w 0x36001800500a2 0xbcc173824518c1 0x1540cc400f8232 0x6e4271823d099e)) (q (w 0xd8c18683590046 0xbd435a8695065a 0x994007858d07e2 0x9a40c182c30182) (w 0x140e3830b064e 0x46006800300a2 0x64c3a380a11695 0xd8c186802309c6))) (q (q (w 0xfc42d680111dda 0x304161800f0b1a 0x994136832d061e 0xc2c19382690306) (w 0xc02881c7000a 0x22007c00d113e 0x70418a81270042 0x3c02781830182)) (q (w 0xc2c193805104d2 0xc00681c7000a 0xd8c17a81368023 0x9a4007804f0022) (w 0x71c002830b064e 0x3e0018051001a 0x99400784450349 0xc2c19382690306)))))) (q (q (q (q (q (w 0x1400681c70182 0x313a001c00300a2 0x2794001400588e6 0x3e30b81e4801b) (w 0x4620b804102c5 0x93410a80b31bb1 0x241c449401383ee 0x565b5895704f2)) (q (w 0xc441e780810026 0x1ac45a780d306d6 0x255c249874304f2 0x5ba009c85316d6) (w 0xc4417c40178e26 0x4c44f401b8542 0x2732009c05b0006 0x441c780f104e6))) (q (q (w 0x2cdc36d84170b3a 0x26c4a1801b0f82 0x1c9c0d4864c803b 0x273400080f30cde) (w 0x184423a844a8003 0x10343618144803f 0x9546808a890362 0x4a010cb6b12ae)) (q (w 0x384c60c4023856a 0x4400d82fd00fa 0x1b6c45183170152 0x6bc04d8943166e) (w 0x2cdc36d8010804f 0x306470982fc8023 0x250c748801b0152 0xae03e80850136)))) (q (q (q (w 0x8040fd82af0555 0x160428b8bc70052 0x16a45b588e51136 0xa604d8943035e) (w 0x77410086d31c79 0x167438e838f01e2 0x164c04d87c1082e 0xb65b588e5035e)) (q (w 0x1c4042801f10dd 0x27440168803072e 0xa407b8899191e 0x7e5b588e50c42) (w 0x18f2014c0031126 0xc60b681670d66 0x4c011802910a5 0x27441438592806b))) (q (q (w 0xe5c5c54037835e 0x2da426a84d919ca 0x201201cc003035e 0x1604016403b88ea) (w 0xe4c01c40118022 0x6bc5b588e5008e 0x214438800300e2 0xc34086210022)) (q (w 0xd40118893005b 0x1b4c2de40138026 0x94c00c83b903ba 0x214a00cc51702fa) (w 0xd92009c05b0026 0x5444f40238232 0xc009802303ee 0x5e00b86cc802b))))) (q (q (q (q (w 0xa4200ac01510a5 0xa4415540238772 0xee410085b307ee 0x145c5b588e51d3a) (w 0x1f400b4035835e 0x324c00e822b006a 0x1d0c35889090626 0x6bc5b589570926)) (q (w 0x224c166889f002f 0x113c64b8a88803b 0x2a9c3f3824d072e 0x1c45b588e501be) (w 0x5400e8852806b 0x15aa00ac0130006 0xad400a401d835e 0x10607780aa8073))) (q (q (w 0xdc2c0838902dd 0x1b2c36987150ebe 0x6bc0208081010a 0x742ce8037807a) (w 0x2dac47284930e86 0xc449809b1286 0x9cc13789ca807b 0x104008808100fa)) (q (w 0x26c4a18621059a 0x1a0401e8011835e 0xe400a80130052 0x16c42980031126) (w 0xfac5b682a48027 0x33426a8b6909da 0x3c63881ef0012 0x9c08c861713ba)))) (q (q (q (w 0x1b6c0b180710bae 0x3e001810f166e 0x2e7413c80d31bb1 0x6bc0078bfb0036) (w 0x2c0b180ef1126 0x4c087858b120a 0x124c3a18b370db6 0x26c4a18b6b12ae)) (q (w 0x2e4298003056a 0x67c4e880230b25 0x3e0d78b6b11ca 0xb400880370039) (w 0x124c3a1801f0d02 0x58c4a18b6b11ca 0x43c59b86db1126 0x4c001800b0136))) (q (q (w 0x3c00d80168023 0x1f444981af0022 0x43c4c9890502c6 0x250c59b86db0026) (w 0x214c001800b0136 0xac12580a88017 0xbf2007c08510de 0xadc00540118496)) (q (w 0xc1e7889e8027 0x5e001801591c6 0x2c3c1da831b073d 0x2f2443e81070532) (w 0x1dbc2c782f50037 0x3c407780030c1e 0x21c459b86db082e 0x2c00b8435001e))))))) (q (q (q (q (q (q (w 0x3e00980030b1a 0x320c5d381e70791 0xc009858d0c36 0x2e429800b001e) (w 0x10e2007c4550089 0x692009c0851386 0x59c11181c30236 0x5e08c8307061a)) (q (w 0xc13c801310e1 0x1c7a00ec00b113e 0x5b4129810f015a 0x9b414982351992) (w 0x339c72a8301016e 0x20bc0d38d7f034a 0xad42c685bf166a 0x7e001801d0016))) (q (q (w 0x107c01082470031 0x10e439080b90b02 0x1a04137889b0033 0x21400989931692) (w 0x21c415a86211126 0x740058003003e 0x21f4304801a8027 0x1b6c2c780851792)) (q (w 0x264c05c8b370ede 0xad430782f51692 0x7200fc01d0006 0x2f44c04023856a) (w 0x7c43840278176 0x12f41378018803f 0x264c5a488991122 0x2014c439010a)))) (q (q (q (w 0x8412385170736 0x16041378273083e 0xa4449889b097a 0x2145a489930172) (w 0x10e43a5862105de 0x21c4001809b0f82 0x7c00e800b0046 0xae400440018026)) (q (w 0x2b1c15b858b0436 0x29c00181190c2e 0x2252009c00b0002 0x9bc13c888d0032) (w 0x1a0420b81631386 0x7659b86db0872 0xa7c08880271209 0x19ac0ea822b1bb2))) (q (q (w 0x69c68a81d11926 0x9e418782d50616 0x10e43908b4f0d62 0x10e440089c2803f) (w 0xc2010c1d70006 0x9b40fb80d50602 0x58c4e18255021e 0x2cd40d385bf0e42)) (q (w 0xec01f40238b1a 0x16fc011807100ee 0x4c001861b0042 0x459b86db0872) (w 0x7c44f40218016 0xc053801d0102 0x226c00c8892803b 0x105c0b189c304de))))) (q (q (q (q (w 0x2cdc36d86810006 0x29200cc6210872 0x92432085950bea 0xc3c325826d0496) (w 0xf7c1cb83d70616 0xfc22584490b5a 0x6403880770076 0x1e94010801d0c22)) (q (w 0xc04d8adb0f32 0x4c0058001014e 0x15fc14e8c8c8027 0x43c5f9801714e2) (w 0x26c36d87c102c6 0x40058013166e 0x40fc800117ea 0x9e401a40178026))) (q (q (w 0x2204443899b079e 0x204a00cc87f1106 0x22443fd83231222 0x226c2c08034803b) (w 0x2d3c13c801d1146 0x98400c8c8f079e 0x5c44f82030006 0x6600580010026)) (q (w 0x1a140a885d91135 0x93c328864f01ee 0xc2c18381a7053a 0x1c845a78279061e) (w 0x26c3e087b10872 0x227c2498a25091e 0xc00b82030032 0x5e009800b0002)))) (q (q (q (w 0x1f4418782811041 0x16b44518bbd09ba 0xadc2c683bb174e 0x6600080130016) (w 0xbd200ec2030001 0x174444401f8c22 0x39423540219146 0x2407181b90116)) (q (w 0x2d4427a810f0996 0x108c2138aa502c6 0x1ebc50f80710726 0x11c40a78a010d6a) (w 0xae400f81ef0042 0x1b6c00b86110006 0x40098019166e 0x602d801d0016))) (q (q (w 0xd32005c7bd0fbd 0x2140008163021e 0x4e00083390006 0x214a00bcb490005) (w 0x9421c40199506 0x5e00c8016803b 0x78a00cc00103fd 0x9d40fb8255034e)) (q (w 0x64187882706d6 0x1bec45789570e86 0x419c80850026 0x5c43840138006) (w 0x4003401780b6 0x403f4007802e 0x1124092844a802f 0x2bec00540198c2e)))))) (q (q (q (q (q (w 0x124c3a1800102f6 0xce44298003000e 0x16c00380010856 0x400e8002800f) (w 0x761c880328017 0x7e0008a4f000d 0x227c001800f10e1 0x3e001889f068a)) (q (w 0xb7422780710031 0x227c001827912d6 0x69419889370b5a 0xfac3d586170552) (w 0x427d801d13fe 0x3e15b8007001e 0x32010cf0b0011 0x319c003400f801e))) (q (q (w 0x3a011c0010312 0x4a41df400f8026 0x17bc09189ff07f2 0x5ec08d860115fa) (w 0x96000860d000e 0x9e0d7827b1245 0xb72007c2b5001d 0x227c13c80af1992)) (q (w 0x25a014c0030002 0x2ecc2118191044a 0x38544ff8cfd0032 0x7401483d30276) (w 0xadc000817b0006 0x69200cc0070a0e 0x647408017004a 0x1c15b80010472)))) (q (q (q (w 0x1f8a00bc00f003e 0x6600780070002 0x13d4017823113c9 0x6400380010006) (w 0x2f3a00cc017001e 0x14010401d8002 0x13d400e861708e6 0x1a344014005800e)) (q (w 0x7403b82dc803b 0xc44f8279000a 0x27dc486856e800b 0xdcc00384f5000a) (w 0x3c00b80190002 0x1602d801310a6 0xc00380f90029 0x24dc136807a801f))) (q (q (w 0x16fc0008007078a 0x30c005400f801e 0x255c0408893035e 0x2dac16e83130622) (w 0xc13c8b4f0d62 0x41a005c00f113e 0x13641cb88711792 0x2dac3b6800709f6)) (q (w 0x323c0b240138006 0x4c3088003034a 0x2f440038e810416 0x2c2c4800102f6) (w 0x214c00f800f000a 0x2a2006c00d0017 0x105c4378e910022 0x3e04d89431692))))) (q (q (q (w 0x465c810f13f5 0xb2c27c40138006 0x1c0008013177a 0x3bc3b6801a8027) (w 0x238c4388b6b01e2 0xc59b86db001e 0x14009858f0016 0x228c4f18804801f)) (q (w 0x243ed84930e86 0x13bc47f8a710952 0xc0078bbd0752 0x34000800b000e) (w 0x4420b400d90a6 0x40138002801f 0x3c07788931286 0x2a4414826f04e6))) (q (q (w 0x124c3a188a3062e 0x34001809b1286 0x22001c8530016 0xaec11088270d12) (w 0xc3c49385890396 0x174c0f1834d18ba 0x1c0bd8cd1060e 0x124c3a180010312)) (w 0x16c00280030046 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h111 h123 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s2561499 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3915,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1039,(R Z1901 u97 97),Z2783⟩,⟨⟨(R u15 Z317 15),Z4136,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1199 32),Z2056,Z3071⟩,⟨Z610,Z1369,Z2265,Z3488⟩,⟨Z790,(R (R Z1552 u96 96) u126 126),Z2499,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1072 u81 81),(R u98 Z1944 98),Z2859⟩,⟨⟨Z363,(R (R Z4166 u62 62) u126 126),Z363,Z363⟩,Z1239,Z2096,(R u127 Z3161 127)⟩,⟨(R u15 Z633 15),(R u32 Z1412 32),Z2311,Z3543⟩,⟨(R u82 Z907 82),(R u107 Z1777 107),Z2636,Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z1997,(R Z2909 u128 128)⟩,⟨(R u1 Z424 1),Z1274,(R u98 Z2145 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z701,Z1453,Z2359,Z3613⟩,⟨Z951,(R u34 Z1813 34),Z2679,Z3837⟩⟩,⟨⟨⟨Z282,Z4063,Z282,Z282⟩,Z1168,Z2031,(R Z2959 u123 123)⟩,⟨Z498,(R u82 Z1323 82),Z2236,Z3382⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1494 u95 95),Z2435,Z3661⟩,⟨(R u82 Z997 82),Z1868,(R (R Z2726 u55 55) u61 61),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3923,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1048 u17 17),(R u34 Z1906 34),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z329,(R (R Z4140 u62 62) u126 126),Z329,Z329⟩,Z1211,Z2060,(R Z3092 u59 59)⟩,⟨(R Z615 u75 75),(R (R Z1391 u75 75) u123 123),Z2269,Z3495⟩,⟨(R u32 Z797 32),(R u32 (R Z1630 u31 31) 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3756⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,(R u18 Z1077 18),Z1955,(R Z2880 u55 55)⟩,⟨Z401,Z1248,(R u107 Z2106 107),(R u127 Z3165 127)⟩,⟨Z651,Z1428,(R Z2325 u111 111),Z3560⟩,⟨Z922,(R u107 Z1789 107),(R Z2645 u123 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1132,(R Z2008 u111 111),Z2922⟩,⟨(R u65 Z441 65),(R Z1285 u81 81),(R u98 Z2154 98),Z3320⟩,⟨Z716,(R (R Z1469 u31 31) u61 61),Z2370,Z3618⟩,⟨Z962,(R u98 Z1828 98),Z2690,Z3849⟩⟩,⟨⟨⟨Z289,Z4108,Z289,Z289⟩,(R Z1180 u95 95),Z2041,(R Z2964 u123 123)⟩,⟨(R u15 Z513 15),(R u82 Z1332 82),(R Z2247 u43 43),Z3417⟩,⟨Z777,(R Z1499 u95 95),Z2458,Z3682⟩,⟨(R u82 Z1007 82),Z1880,Z2747,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3931,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,(R u34 Z1917 34),(R u127 Z2840 127)⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,Z1218,Z2070,Z3111⟩,⟨(R u15 Z619 15),(R u32 Z1395 32),(R Z2297 u61 61),Z3505⟩,⟨Z821,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u18 Z1089 18),Z1971,Z2891⟩,⟨Z405,(R Z1259 u17 17),(R u34 Z2119 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z663,Z1440,Z2330,Z3578⟩,⟨Z936,(R Z1795 u97 97),Z2653,Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),Z2013,(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z455 u75 75),(R u18 Z1293 18),(R u107 Z2198 107),Z3325⟩,⟨Z720,Z1478,(R Z2380 u126 126),Z3633⟩,⟨(R Z966 u81 81),(R u98 Z1839 98),(R Z2696 u114 114),Z3861⟩⟩,⟨⟨⟨Z300,(R (R Z4113 u62 62) u126 126),Z300,Z300⟩,Z1186,Z2045,(R (R Z2990 u50 50) u62 62)⟩,⟨(R u15 Z529 15),Z1343,(R u107 Z2254 107),Z3439⟩,⟨(R u15 Z781 15),(R u32 Z1503 32),Z2474,Z3688⟩,⟨(R u82 Z1011 82),Z1887,Z2751,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,(R u98 Z1937 98),(R u127 Z2847 127)⟩,⟨⟨(R Z348 u79 79),Z4160,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1230 u96 96),(R (R Z2088 u33 33) u43 43),(R (R Z3119 u123 123) u128 128)⟩,⟨Z628,Z1404,Z2307,Z3536⟩,⟨(R (R Z828 u79 79) u96 96),Z1752,Z2624,Z3787⟩⟩,⟨⟨⟨Z194,Z4028,Z194,Z194⟩,(R u82 Z1109 82),(R Z1984 u55 55),Z2904⟩,⟨(R u1 Z417 1),Z1265,(R u34 Z2131 34),(R u63 Z3270 63)⟩,⟨(R Z667 u79 79),(R Z1445 u96 96),Z2344,Z3595⟩,⟨(R Z941 u17 17),(R u34 Z1802 34),(R Z2670 u50 50),Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2021,Z2948⟩,⟨Z488,(R u18 Z1306 18),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3335⟩,⟨(R u15 Z725 15),Z1490,(R u63 (R u15 Z2392 15) 63),Z3641⟩,⟨(R u18 Z972 18),Z1854,Z2707,Z3868⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4129,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1191 32),Z2052,Z3007⟩,⟨Z590,(R (R Z1363 u31 31) u59 59),(R u107 Z2258 107),Z3463⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1525 u62 62),(R (R Z2484 u111 111) u128 128),Z3726⟩,⟨Z1025,Z1894,Z2757,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R Z1903 u97 97),Z2789⟩,⟨⟨(R u15 Z318 15),Z4137,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1200 32),Z2057,Z3085⟩,⟨(R Z612 u75 75),(R (R Z1388 u75 75) u95 95),Z2266,Z3489⟩,⟨(R u32 Z791 32),(R u32 Z1617 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1074 u81 81),(R u98 Z1948 98),Z2871⟩,⟨⟨Z384,(R (R Z4167 u62 62) u126 126),Z384,Z384⟩,Z1242,Z2100,(R u127 Z3162 127)⟩,⟨(R u15 Z634 15),(R u32 Z1413 32),Z2319,Z3546⟩,⟨(R u82 Z910 82),Z1778,(R Z2641 u123 123),Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,Z2003,(R Z2910 u128 128)⟩,⟨Z429,Z1277,(R u98 Z2148 98),Z3317⟩,⟨Z707,Z1455,Z2362,Z3614⟩,⟨Z952,(R u34 Z1815 34),Z2680,Z3842⟩⟩,⟨⟨⟨Z283,(R (R Z4064 u62 62) u126 126),Z283,Z283⟩,(R Z1176 u95 95),Z2033,(R Z2960 u123 123)⟩,⟨(R Z507 u66 66),(R u82 Z1325 82),Z2240,Z3385⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1495 u95 95),Z2446,Z3668⟩,⟨(R u82 Z998 82),Z1872,Z2735,Z3883⟩⟩⟩,⟨⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z1051,(R u34 Z1910 34),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z330,Z4153,Z330,Z330⟩,Z1212,Z2062,(R Z3093 u59 59)⟩,⟨(R Z616 u75 75),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2275,Z3496⟩,⟨Z814,(R u32 (R Z1631 u31 31) 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3758⟩⟩,⟨⟨⟨Z174,Z3956,Z174,Z174⟩,(R u18 Z1081 18),Z1958,(R Z2881 u55 55)⟩,⟨Z402,Z1251,Z2109,(R u127 Z3166 127)⟩,⟨Z652,Z1429,(R Z2326 u111 111),Z3572⟩,⟨Z924,(R u107 Z1790 107),(R Z2646 u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4045,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1135,(R Z2009 u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨(R u65 Z449 65),(R Z1286 u81 81),(R u98 Z2157 98),Z3321⟩,⟨Z717,(R (R Z1470 u31 31) u61 61),(R Z2376 u126 126),Z3619⟩,⟨Z963,(R u98 Z1829 98),Z2691,Z3854⟩⟩,⟨⟨⟨Z293,Z4109,Z293,Z293⟩,(R Z1181 u95 95),Z2042,Z2965⟩,⟨(R u15 Z517 15),(R u82 Z1334 82),(R u107 Z2250 107),Z3424⟩,⟨(R u15 Z778 15),Z1500,Z2459,Z3683⟩,⟨(R u82 Z1008 82),Z1881,Z2748,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,(R u34 Z1922 34),(R u127 Z2841 127)⟩,⟨⟨Z342,(R (R Z4157 u62 62) u126 126),Z342,Z342⟩,Z1224,Z2074,Z3113⟩,⟨(R u15 Z620 15),(R u32 Z1399 32),(R Z2299 u61 61),Z3517⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z3960 u62 62) u126 126),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1094 18),(R Z1979 u55 55),Z2897⟩,⟨Z406,(R Z1260 u17 17),(R u34 Z2122 34),(R u127 Z3254 127)⟩,⟨Z664,(R Z1441 u96 96),Z2331,Z3579⟩,⟨Z937,Z1799,Z2654,Z3828⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4049 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),Z2016,Z2943⟩,⟨Z462,(R u18 Z1297 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3327⟩,⟨Z721,Z1479,(R Z2381 u126 126),Z3635⟩,⟨(R Z967 u81 81),(R u98 Z1840 98),(R Z2697 u114 114),Z3863⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4124,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1187 32),Z2046,(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z536 u43 43),Z1344,(R u107 Z2255 107),Z3445⟩,⟨(R u15 Z782 15),Z1506,Z2476,Z3696⟩,⟨(R u82 Z1012 82),Z1888,Z2752,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,(R u98 Z1938 98),(R u127 Z2849 127)⟩,⟨⟨(R Z350 u79 79),(R (R Z4161 u62 62) u126 126),(R Z350 u79 79),(R Z350 u79 79)⟩,(R Z1234 u96 96),(R u107 Z2091 107),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z630 15),(R u32 Z1406 32),Z2308,Z3539⟩,⟨(R u18 Z890 18),Z1765,Z2630,Z3789⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),Z1985,(R Z2906 u128 128)⟩,⟨(R u1 Z420 1),Z1267,(R u34 Z2134 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R Z668 u79 79),(R Z1446 u96 96),(R Z2354 u62 62),Z3596⟩,⟨Z948,(R u34 Z1810 34),(R Z2671 u50 50),Z3832⟩⟩,⟨⟨⟨Z244,Z4059,Z244,Z244⟩,Z1159,Z2025,Z2955⟩,⟨Z489,(R u82 Z1316 82),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3337⟩,⟨(R u15 Z729 15),Z1491,(R u63 Z2396 63),Z3642⟩,⟨(R u18 Z981 18),Z1860,(R (R Z2721 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨Z310,Z4131,Z310,Z310⟩,Z1192,Z2053,(R (R Z3012 u114 114) u126 126)⟩,⟨Z604,(R (R Z1364 u31 31) u59 59),(R u107 Z2259 107),Z3464⟩,⟨(R u15 Z786 15),Z1532,(R (R Z2485 u111 111) u128 128),Z3733⟩,⟨Z1027,Z1898,(R (R Z2778 u50 50) u62 62),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3917 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u17 17),(R Z1904 u97 97),Z2795⟩,⟨⟨(R u15 Z320 15),Z4138,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u32 Z1202 32),Z2058,Z3086⟩,⟨(R Z613 u75 75),(R (R Z1389 u95 95) u123 123),Z2267,Z3491⟩,⟨(R u32 Z793 32),(R u32 Z1620 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3745⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3951,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1075 u81 81),(R u98 Z1949 98),Z2872⟩,⟨Z387,Z1245,(R u107 Z2102 107),(R u127 Z3163 127)⟩,⟨Z643,Z1423,(R Z2323 u111 111),Z3553⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u107 Z1780 107),(R Z2642 u123 123),Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4040,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1129,(R Z2005 u111 111),(R Z2911 u128 128)⟩,⟨(R u65 Z437 65),Z1280,(R u98 Z2151 98),Z3318⟩,⟨Z710,Z1464,Z2364,Z3616⟩,⟨Z960,(R u98 Z1826 98),Z2681,Z3847⟩⟩,⟨⟨⟨Z287,Z4104,Z287,Z287⟩,(R Z1177 u95 95),Z2039,(R Z2961 u123 123)⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),Z2241,Z3405⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1496 u95 95),Z2453,Z3670⟩,⟨(R u82 Z999 82),(R Z1874 u33 33),Z2739,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3928,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1052,(R u34 Z1911 34),(R u127 Z2834 127)⟩,⟨⟨Z332,Z4154,Z332,Z332⟩,Z1214,Z2063,(R Z3094 u59 59)⟩,⟨Z617,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2276,Z3498⟩,⟨Z816,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,(R u18 Z1083 18),Z1962,(R Z2883 u55 55)⟩,⟨Z403,Z1254,(R Z2115 u97 97),(R Z3175 u126 126)⟩,⟨Z653,Z1430,(R Z2328 u111 111),Z3575⟩,⟨Z926,Z1791,Z2647,Z3817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1141,(R Z2010 u111 111),(R (R Z2934 u59 59) u61 61)⟩,⟨(R u65 Z450 65),Z1288,(R u98 Z2160 98),Z3323⟩,⟨Z718,(R (R Z1471 u31 31) u61 61),(R Z2378 u126 126),Z3620⟩,⟨(R Z964 u81 81),(R u98 Z1836 98),Z2692,Z3858⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4110,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,Z2043,Z2968⟩,⟨(R u15 Z518 15),Z1337,(R u107 Z2252 107),Z3432⟩,⟨(R u15 Z779 15),(R u32 Z1501 32),Z2460,Z3684⟩,⟨(R u82 Z1009 82),Z1882,Z2749,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3935,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,(R u98 Z1932 98),(R u127 Z2843 127)⟩,⟨⟨Z345,Z4158,Z345,Z345⟩,Z1227,Z2083,Z3117⟩,⟨(R u15 Z621 15),(R u32 Z1400 32),(R Z2300 u61 61),Z3521⟩,⟨(R (R Z826 u79 79) u96 96),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4017,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R Z1982 u55 55),Z2898⟩,⟨(R u1 Z411 1),Z1262,(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R Z665 u79 79),(R Z1442 u96 96),Z2333,Z3589⟩,⟨(R Z938 u17 17),(R u34 Z1800 34),Z2655,Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4053,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1155 u31 31) u55 55),Z2019,Z2944⟩,⟨(R Z484 u2 2),(R u18 Z1299 18),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3328⟩,⟨Z722,Z1480,(R u63 Z2385 63),Z3637⟩,⟨Z970,Z1850,(R Z2699 u114 114),Z3864⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4127,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1189,Z2047,Z2994⟩,⟨Z575,Z1349,(R u107 Z2256 107),Z3460⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1512 32),Z2479,Z3703⟩,⟨Z1021,Z1892,Z2753,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3939 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1070 u81 81),(R u98 Z1942 98),(R u127 Z2850 127)⟩,⟨⟨(R Z351 u79 79),Z4163,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1235,(R u107 Z2093 107),(R Z3121 u123 123)⟩,⟨(R u15 Z631 15),(R u32 Z1407 32),Z2309,Z3540⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1768 u33 33) u43 43),Z2632,Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),Z1987,(R Z2907 u128 128)⟩,⟨(R u1 Z421 1),Z1268,(R u34 Z2135 34),(R u63 Z3272 63)⟩,⟨(R Z670 u79 79),Z1447,Z2356,Z3602⟩,⟨Z949,(R u34 Z1811 34),(R Z2673 u50 50),Z3833⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,Z1161,Z2028,Z2957⟩,⟨Z491,(R u82 Z1319 82),Z2223,Z3339⟩,⟨(R u15 Z735 15),Z1492,(R u63 (R u15 Z2398 15) 63),Z3644⟩,⟨(R u18 Z983 18),Z1866,(R (R Z2722 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z4132 u62 62) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1196 32),Z2054,(R (R Z3016 u114 114) u126 126)⟩,⟨Z605,(R (R Z1366 u31 31) u59 59),Z2261,Z3465⟩,⟨(R u32 (R u15 Z787 15) 32),Z1534,(R (R Z2486 u111 111) u128 128),Z3735⟩,⟨Z1032,(R Z1899 u97 97),(R (R Z2779 u50 50) u62 62),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u17 17),Z1905,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z323,Z4139,Z323,Z323⟩,Z1205,Z2059,Z3091⟩,⟨(R Z614 u75 75),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2268,Z3493⟩,⟨(R u32 Z796 32),(R u32 (R Z1629 u31 31) 32),Z2525,Z3749⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,Z1076,(R u98 Z1950 98),Z2878⟩,⟨Z398,Z1247,(R u107 Z2103 107),(R u127 Z3164 127)⟩,⟨Z650,Z1424,(R Z2324 u111 111),Z3559⟩,⟨Z917,(R u107 Z1781 107),(R Z2644 u123 123),Z3806⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4041,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,(R Z2006 u111 111),Z2912⟩,⟨(R u65 Z440 65),(R Z1282 u81 81),(R u98 Z2152 98),Z3319⟩,⟨Z713,(R Z1468 u31 31),Z2368,Z3617⟩,⟨Z961,(R u98 Z1827 98),Z2682,Z3848⟩⟩,⟨⟨⟨Z288,Z4105,Z288,Z288⟩,(R Z1179 u95 95),Z2040,(R Z2962 u123 123)⟩,⟨(R Z510 u66 66),(R u82 Z1329 82),Z2242,Z3412⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1497 u95 95),Z2456,Z3680⟩,⟨(R u82 Z1000 82),(R Z1877 u33 33),Z2745,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1053,(R u34 Z1916 34),(R u127 Z2837 127)⟩,⟨⟨Z333,Z4155,Z333,Z333⟩,Z1215,Z2064,(R Z3096 u59 59)⟩,⟨Z618,Z1394,Z2285,Z3500⟩,⟨Z818,(R u98 Z1735 98),Z2594,Z3763⟩⟩,⟨⟨⟨Z184,Z3958,Z184,Z184⟩,(R u18 Z1087 18),Z1965,(R Z2884 u55 55)⟩,⟨Z404,(R Z1256 u17 17),Z2117,(R u63 Z3235 63)⟩,⟨Z654,Z1436,Z2329,Z3577⟩,⟨Z935,(R u107 Z1792 107),Z2652,Z3823⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4047,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1151 u31 31) u55 55),Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u98 Z2161 98),Z3324⟩,⟨Z719,(R (R Z1473 u31 31) u61 61),(R Z2379 u126 126),Z3632⟩,⟨(R Z965 u81 81),(R u98 Z1837 98),(R Z2694 u114 114),Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4112,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1184 32),Z2044,Z2969⟩,⟨(R u15 Z524 15),Z1341,(R u107 Z2253 107),Z3437⟩,⟨(R u32 (R u15 Z780 15) 32),(R u32 Z1502 32),Z2472,Z3686⟩,⟨(R u82 Z1010 82),Z1886,Z2750,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,(R u98 Z1936 98),(R u127 Z2846 127)⟩,⟨⟨(R Z347 u79 79),Z4159,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1229 u96 96),(R (R Z2086 u33 33) u43 43),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z622 15),(R u32 Z1401 32),(R Z2302 u61 61),Z3524⟩,⟨(R (R Z827 u79 79) u96 96),Z1746,(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4022,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R Z1983 u55 55),Z2901⟩,⟨(R u1 Z414 1),Z1264,(R u34 Z2128 34),(R u63 Z3269 63)⟩,⟨(R Z666 u79 79),(R Z1443 u96 96),Z2342,Z3591⟩,⟨(R Z940 u17 17),(R u34 Z1801 34),Z2656,Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,Z2020,Z2946⟩,⟨Z486,(R u18 Z1303 18),(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3333⟩,⟨Z723,Z1482,(R u63 Z2390 63),Z3639⟩,⟨(R u18 Z971 18),Z1852,Z2700,Z3866⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4128,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u32 Z1190 32),Z2051,Z2995⟩,⟨Z588,Z1355,(R u107 Z2257 107),Z3462⟩,⟨(R u15 Z784 15),(R u32 Z1514 32),(R (R Z2482 u111 111) u128 128),Z3706⟩,⟨Z1023,Z1893,Z2756,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1071 u81 81),(R u98 Z1943 98),(R u127 Z2852 127)⟩,⟨⟨Z353,(R (R Z4164 u62 62) u126 126),Z353,Z353⟩,Z1236,(R u107 Z2094 107),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 Z632 15),(R u32 Z1411 32),Z2310,Z3542⟩,⟨(R u82 Z906 82),(R (R Z1770 u33 33) u43 43),Z2633,Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4033 u62 62) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),Z1988,Z2908⟩,⟨(R u1 Z423 1),Z1273,(R u34 Z2137 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z671,Z1452,Z2357,Z3604⟩,⟨Z950,(R u34 Z1812 34),Z2678,Z3835⟩⟩,⟨⟨⟨Z277,Z4061,Z277,Z277⟩,Z1167,Z2029,Z2958⟩,⟨Z497,(R u82 Z1322 82),Z2235,Z3341⟩,⟨(R (R u15 Z745 15) u31 31),Z1493,(R u63 (R u15 Z2402 15) 63),Z3651⟩,⟨(R u18 Z985 18),Z1867,(R (R Z2724 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4135,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1197 32),Z2055,(R (R Z3017 u114 114) u126 126)⟩,⟨Z607,(R (R Z1367 u31 31) u59 59),Z2262,Z3467⟩,⟨(R u32 Z789 32),(R (R Z1548 u96 96) u126 126),Z2488,Z3738⟩,⟨Z1038,(R Z1900 u97 97),Z2782,Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
