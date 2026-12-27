import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2082628 : Store4 := (node (node (node (node (node (lf 286731) (lf 7046832169) (lf 13758980237) (lf 3162371)) (node (lf 1140973579) (lf 35737416572945) (lf 66526426882121) (lf 3342697)) (node (lf 47830836371475) (lf 35737953443865) (lf 57181517430822) (lf 1335326)) (node (lf 2080587790) (lf 4362567728) (lf 63779392602162) (lf 105565599039546))) (node (node (lf 2617368583) (lf 102816082665643) (lf 1712209) (lf 3326235)) (node (lf 95667176464522) (lf 133603213615283) (lf 1810587) (lf 95667175669776)) (node (lf 84122774184073) (lf 102816351084699) (lf 136904835915945) (lf 11678277678)) (node (lf 1466531) (lf 1876173) (lf 68727597867061) (lf 126456722931776))) (node (node (lf 9740205152083657170950) (lf 3020251149) (lf 133055135768722) (lf 3244337)) (node (lf 7674566190327676371080) (lf 4094074901) (lf 16980353229) (lf 10939990040)) (node (lf 32437539397651) (lf 68723839311925) (lf 130307900137643) (lf 15704809578)) (node (lf 30239724216359) (lf 7047094345) (lf 9298262528114529304756) (lf 15704342614))) (node (node (lf 13624254603) (lf 216198623455920142) (lf 14832803989) (lf 3244363)) (node (lf 14161207443) (lf 30239925518358) (lf 1053968771944571042) (lf 10940022812)) (node (lf 51131384569883) (lf 139101174472885) (lf 16980484301) (lf 128654538260526)) (node (lf 100617059360903) (lf 7181279307) (lf 68727329366077) (lf 16643981413)))) (node (node (node (lf 1204359) (lf 15637749897) (lf 15906611405) (lf 3260675)) (node (lf 2080514063) (lf 32439284441139) (lf 53332287332377) (lf 3285391)) (node (lf 47832447049751) (lf 1531963) (lf 127558852821158) (lf 12885426206)) (node (lf 106113677893785) (lf 12953551008) (lf 134706483585203) (lf 12483076154))) (node (node (lf 9597689991) (lf 129205167038635) (lf 53331750363153) (lf 3260709)) (node (lf 216182128902242312) (lf 133602945163411) (lf 1663131) (lf 9664225296)) (node (lf 119307280490633) (lf 102816283967642) (lf 136904835670185) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 6912811079) (lf 139104933028083) (lf 138551351017536))) (node (node (lf 110511187435657) (lf 7315365933) (lf 7852433491) (lf 3326259)) (node (lf 936836693155217544) (lf 16443154611) (lf 139103053652125) (lf 105563317338136)) (node (lf 10404098780955983101962) (lf 95509714816837451367415836) (lf 129758144315562) (lf 16644333688)) (node (lf 56628540203047) (lf 3837319128084159971336) (lf 66528305946681) (lf 827488))) (node (node (lf 11476885643) (lf 25841342136334) (lf 47834326425623) (lf 3293523)) (node (lf 10182981059645553156114) (lf 12282282134) (lf 827491) (lf 105563585773596)) (node (lf 103914654638235) (lf 139100905971869) (lf 9298226494919463764140) (lf 102266795671606)) (node (lf 6715398561535624495238) (lf 15772246155) (lf 68727262249020) (lf 128658296356966)))) (node (node (node (lf 1335443) (lf 58827026571307) (lf 5436432455) (lf 3211529)) (node (lf 3154239499) (lf 63225610002451) (lf 136903762026649) (lf 3252619)) (node (lf 100615582834823) (lf 32439015923739) (lf 66527500755017) (lf 827422)) (node (lf 105563922071696) (lf 614467) (lf 134156727763122) (lf 133053390143546))) (node (node (lf 11208351879) (lf 129204361715851) (lf 1728595) (lf 3260711)) (node (lf 360314359609655304) (lf 8929043885775664726162) (lf 68725987057749) (lf 15369109520)) (node (lf 972865490711134356) (lf 35738222026781) (lf 59930565173291) (lf 704547)) (node (lf 1417385) (lf 6912794631) (lf 139104664576181) (lf 15435874371))) (node (node (lf 1138699) (lf 12684992653) (lf 7852499029) (lf 3277117)) (node (lf 3422740499) (lf 1499191) (lf 6510313552) (lf 15369175064)) (node (lf 102814874558603) (lf 106115557187741) (lf 68726792478765) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 13490512009) (lf 66527433523256) (lf 16241279072))) (node (node (lf 112710479093899) (lf 11745443982) (lf 47834259308566) (lf 3318163)) (node (lf 954862087519248530) (lf 35737953558569) (lf 1876195) (lf 10469810204)) (node (lf 6936696433977169445004) (lf 9298023808194401697948) (lf 1933520) (lf 12214599734)) (node (lf 8486322024707295297670) (lf 7315497035) (lf 139104664527037) (lf 133056611369066)))) (node (node (node (lf 1543577607) (lf 58827026554891) (lf 5369315398) (lf 3162391)) (node (lf 3154370575) (lf 102816619602099) (lf 136354006204568) (lf 85771570872336)) (node (lf 396330512580509704) (lf 32438948806682) (lf 16712016103) (lf 16241279006)) (node (lf 417827) (lf 1679561) (lf 66528306159701) (lf 12885606464))) (node (node (lf 13356032135) (lf 8633913990596238000266) (lf 12470512450370236071954) (lf 3309867)) (node (lf 114908697059465) (lf 3825639475) (lf 68725987057693) (lf 138548129792016)) (node (lf 1269787) (lf 33539064438813) (lf 59380809154602) (lf 1876003)) (node (lf 1876141) (lf 5436416071) (lf 136905641074869) (lf 786518))) (node (node (lf 2885902347) (lf 1433647) (lf 14832836821) (lf 3227973)) (node (lf 10134659219) (lf 30239992635415) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 12550627467) (lf 103916399599773) (lf 15906726093) (lf 11677728814)) (node (lf 127005338443943) (lf 15638143177) (lf 16712106200) (lf 15436914790))) (node (node (lf 112711552966797) (lf 26941189365777) (lf 48934106603545) (lf 3342691)) (node (lf 30238650343447) (lf 66524279136297) (lf 1892455) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 1581121) (lf 64329148555315) (lf 128655075131446)) (node (lf 2751782921) (lf 7315628109) (lf 139104597409980) (lf 138554706460786))))) (node (node (node (node (lf 286739) (lf 7046897705) (lf 14832771277) (lf 3187075)) (node (lf 17043571204103) (lf 11215841098488869093392) (lf 48934106505241) (lf 3178861)) (node (lf 47832446984211) (lf 66524816023593) (lf 56631426072614) (lf 11677319198)) (node (lf 2080555022) (lf 4362534960) (lf 63228495937586) (lf 12482797626))) (node (node (lf 4764852231) (lf 96218878664843) (lf 6510223437) (lf 3178789)) (node (lf 95667176464518) (lf 133602810945683) (lf 14832787611) (lf 100065222246416)) (node (lf 119307280507029) (lf 103366643826858) (lf 16712016073) (lf 12214255651)) (node (lf 1859747) (lf 125358554317000) (lf 112434528969722038816768052) (lf 128655746220096))) (node (node (lf 84122371432583) (lf 4094042157) (lf 1744981) (lf 3162419)) (node (lf 936828446616682632) (lf 7852236853) (lf 14832738461) (lf 95667712540696)) (node (lf 32437539397643) (lf 35738221912093) (lf 129207851638955) (lf 16241279011)) (node (lf 56628003282983) (lf 5436416009) (lf 9298276040562678857908) (lf 16241279062))) (node (node (lf 10403045515) (lf 26391433527334) (lf 16443416725) (lf 3342667)) (node (lf 12013756563) (lf 100617327796375) (lf 1089997568963535010) (lf 95667980976156)) (node (lf 51131384569869) (lf 106115557073053) (lf 16980484269) (lf 133052584837166)) (node (lf 127005875364007) (lf 7181262859) (lf 68727329235005) (lf 16644874360)))) (node (node (node (lf 1335431) (lf 127554691580040) (lf 14832738445) (lf 3293443)) (node (lf 3154255887) (lf 63225878454323) (lf 66526963769417) (lf 3178869)) (node (lf 47832446984199) (lf 33539064487979) (lf 127558852591782) (lf 548894)) (node (lf 106113677893777) (lf 12953551008) (lf 133605898215603) (lf 15369453626))) (node (node (lf 11208302727) (lf 129204227498123) (lf 14027432081) (lf 3309861)) (node (lf 360297316978098184) (lf 133603213598867) (lf 14161633435) (lf 9664380944)) (node (lf 119307817394313) (lf 1548349) (lf 9150634525732254580904) (lf 12885426211)) (node (lf 1384611) (lf 56630687899719) (lf 136905641320661) (lf 704579))) (node (node (lf 110512261177481) (lf 12684992683) (lf 6241853525) (lf 3211577)) (node (lf 1204243) (lf 12685058197) (lf 53332555800657) (lf 10201251864)) (node (lf 10404224881745549475850) (lf 95509714830349899516968988) (lf 129207784521898) (lf 16912449571)) (node (lf 56628003266567) (lf 14027399367) (lf 66528238960728) (lf 1876064))) (node (node (lf 13624500363) (lf 96218744414351) (lf 48384350765126) (lf 3342675)) (node (lf 86321931657363) (lf 100617260679318) (lf 860261) (lf 10469531676)) (node (lf 121506840682651) (lf 139100905906333) (lf 15906709713) (lf 105565330604086)) (node (lf 8486322024707362447522) (lf 128656552321162) (lf 68727262117948) (lf 133056342933606)))) (node (node (node (lf 89070240874630) (lf 58827831877675) (lf 5436432399) (lf 3293449)) (node (lf 25840603750407) (lf 63225878437907) (lf 136903761928345) (lf 3187075)) (node (lf 83573018345606) (lf 32989308665898) (lf 66527500754985) (lf 1875998)) (node (lf 1335331) (lf 680003) (lf 133605831098546) (lf 136351925076026))) (node (node (lf 13355835527) (lf 129205167022219) (lf 63227757764691) (lf 3309863)) (node (lf 79724190736521) (lf 8929061900174174208146) (lf 53332555767837) (lf 126453501706256)) (node (lf 972861642219094152) (lf 68723839311931) (lf 58830516477995) (lf 1335382)) (node (lf 1482921) (lf 127007083520135) (lf 134706483601589) (lf 16241279043))) (node (node (lf 1812045835) (lf 15906349229) (lf 14564368595) (lf 3350935)) (node (lf 5570224147) (lf 31339772796967) (lf 6510280784) (lf 126454038577176)) (node (lf 10537361547) (lf 139101174472891) (lf 13429720636300764741676) (lf 105564793733166)) (node (lf 88859811120682653817520134) (lf 14564335817) (lf 136905641238745) (lf 16643981408))) (node (node (lf 95118293082253) (lf 11745411214) (lf 1777753) (lf 3162467)) (node (lf 1237015) (lf 35737953558553) (lf 1908965) (lf 15369207836)) (node (lf 8117288054694580748428) (lf 9298023808194401632412) (lf 1900752) (lf 12214640694)) (node (lf 1384489) (lf 6241787981) (lf 139104664395965) (lf 136355146301546)))) (node (node (node (lf 2617319431) (lf 58827831861259) (lf 5369315342) (lf 3293463)) (node (lf 96216999387275) (lf 100617462112403) (lf 136354006106264) (lf 9663922192)) (node (lf 396347555212083220) (lf 103916399648939) (lf 15638257865) (lf 16643981342)) (node (lf 811043) (lf 1745097) (lf 66528306159669) (lf 12885688384))) (node (node (lf 7305658333200028598407) (lf 1417261) (lf 16309199059) (lf 3326251)) (node (lf 114909770817679) (lf 4094107701) (lf 12839492372788570325020) (lf 85772107743256)) (node (lf 17044376608787) (lf 68723570860077) (lf 58830449360938) (lf 1335397)) (node (lf 1876149) (lf 5973286983) (lf 139104664330421) (lf 827478))) (node (node (lf 5033385995) (lf 26941189349391) (lf 16443449557) (lf 3260741)) (node (lf 12013707411) (lf 30790016974886) (lf 106994141352965631956762658) (lf 138548666662936)) (node (lf 837755303000948874) (lf 139100906021037) (lf 15906726061) (lf 11677769774)) (node (lf 100616656707719) (lf 15638012041) (lf 16712007896) (lf 15705350250))) (node (node (lf 918828891648401546) (lf 35737416622121) (lf 53332287348809) (lf 3178857)) (node (lf 47830836387863) (lf 66524279136281) (lf 57731273482279) (lf 136349911810076)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 64329148424243) (lf 133053121708086)) (node (lf 7046766631) (lf 6241755149) (lf 139104597278908) (lf 138555109113976))))) (node (node (node (node (lf 9518817198302440800262) (lf 11342766217) (lf 15906513101) (lf 3195139)) (node (lf 1140973575) (lf 11215908654132547092496) (lf 66526426882073) (lf 3244397)) (node (lf 30238650327047) (lf 66524816023577) (lf 128108608643239) (lf 12214255646)) (node (lf 17044175241230) (lf 12953551008) (lf 134706483716307) (lf 12482953274))) (node (node (lf 2617434119) (lf 129204361732267) (lf 6510223433) (lf 3195173)) (node (lf 95667109314694) (lf 102816619585683) (lf 1728715) (lf 102264245534736)) (node (lf 119307817394327) (lf 103366643826842) (lf 16712016041) (lf 12215148598)) (node (lf 434217) (lf 1630279) (lf 112434676543674628493180980) (lf 133053792796736))) (node (node (lf 92918464454791) (lf 3288702989) (lf 5973385299) (lf 3277107)) (node (lf 936836693155233932) (lf 12685058227) (lf 16980353181) (lf 100065759117336)) (node (lf 32437673615379) (lf 68723839311917) (lf 129758144512202) (lf 16241680498)) (node (lf 56628540153895) (lf 7047159881) (lf 2039929) (lf 16643981398))) (node (node (lf 11476787339) (lf 26391433527310) (lf 9003002018649834406036) (lf 3162451)) (node (lf 14161240211) (lf 12282380454) (lf 1089999767986790562) (lf 100066027552796)) (node (lf 414364153013288980) (lf 139101174472877) (lf 15906480301) (lf 136351119769646)) (node (lf 127005338427527) (lf 12175328511995280900106) (lf 68726792364093) (lf 16912449637)))) (node (node (node (lf 1204363) (lf 1400875) (lf 15906480269) (lf 3326211)) (node (lf 25840603750411) (lf 32439284424723) (lf 53332287234073) (lf 3309941)) (node (lf 84023517438318590189256710) (lf 33539064487963) (lf 127008761233574) (lf 704542)) (node (lf 106113677861009) (lf 1581216) (lf 134156727894226) (lf 126456320278586))) (node (node (lf 13355786375) (lf 102816082649227) (lf 14027399313) (lf 3326245)) (node (lf 360314359609671692) (lf 6863008549520194945170) (lf 120960373571738) (lf 9664462864)) (node (lf 720660063086346376) (lf 35738222026805) (lf 1925227) (lf 12886237248)) (node (lf 1417379) (lf 6912925767) (lf 136905641320629) (lf 786499))) (node (node (lf 110512261243017) (lf 11611234445) (lf 7852466261) (lf 3277113)) (node (lf 1812111379) (lf 16443220149) (lf 53332488683600) (lf 10201333784)) (node (lf 102814874558611) (lf 106115557187765) (lf 1941613) (lf 16912769148)) (node (lf 56628540137479) (lf 14564270279) (lf 66528238960696) (lf 15435874400))) (node (node (lf 7453250302387237781643) (lf 96218677297294) (lf 48384350765078) (lf 3244381)) (node (lf 99516339658901) (lf 35737953558581) (lf 893029) (lf 10469687324)) (node (lf 103914386186389) (lf 7084401006900703232156) (lf 15839592656) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 1679437) (lf 68726725247036) (lf 136354877866086)))) (node (node (node (lf 1105927) (lf 32438747488267) (lf 5436399631) (lf 3326217)) (node (lf 2080497671) (lf 92487031301390908245950482) (lf 136354006204616) (lf 3219847)) (node (lf 100065692762246) (lf 32989308665882) (lf 13282128667113555558440) (lf 15435874334)) (node (lf 319523) (lf 811075) (lf 2007157) (lf 138550948364346))) (node (node (lf 11208417415) (lf 6862972516324592599178) (lf 63227757748243) (lf 3326247)) (node (lf 114908697059469) (lf 8929061901273685835922) (lf 68725987057741) (lf 133050571571216)) (node (lf 972865490711134344) (lf 33539064504349) (lf 59380809351242) (lf 786467)) (node (lf 1876137) (lf 15436677319) (lf 139104933028053) (lf 16643981379))) (node (node (lf 1812062219) (lf 15906218125) (lf 14832804051) (lf 3178821)) (node (lf 3422773267) (lf 31339772796951) (lf 1859683) (lf 128653061865496)) (node (lf 12550643867) (lf 103916399665309) (lf 13429788191944442740780) (lf 11677491246)) (node (lf 100617059377319) (lf 15638077641) (lf 136905574121688) (lf 16912449632))) (node (node (lf 112710479126669) (lf 96218677297294) (lf 53332287348821) (lf 3260771)) (node (lf 17044108140563) (lf 66524816023607) (lf 1941733) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 15839592656) (lf 15369420854)) (node (lf 3288670247) (lf 7315529805) (lf 139104127525053) (lf 138554169589866)))) (node (node (node (lf 4764803079) (lf 90068884478223274941366282) (lf 5369282574) (lf 3162395)) (node (lf 96216999387271) (lf 133602945179827) (lf 1810643) (lf 9663963152)) (node (lf 396347555212083208) (lf 103916399648923) (lf 15638257833) (lf 16912449566)) (node (lf 1368227) (lf 1876169) (lf 68727329415253) (lf 12885729344))) (node (node (lf 22541129293831) (lf 3288703019) (lf 14295916691) (lf 3178801)) (node (lf 114909770817677) (lf 3825639445) (lf 16980353237) (lf 10200793112)) (node (lf 17044376608779) (lf 68723570860061) (lf 130307900334283) (lf 15435874339)) (node (lf 1026919682631073954) (lf 7047028807) (lf 9298276040563618513076) (lf 1876054))) (node (node (lf 10403029131) (lf 26941189316623) (lf 14564368533) (lf 3293509)) (node (lf 10403111059) (lf 30790016974870) (lf 106994141370980030466244642) (lf 10469228572)) (node (lf 1286173) (lf 139100906021021) (lf 139104127639757) (lf 15369355310)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 136905574121688) (lf 16241279077))) (node (node (lf 918828892453707914) (lf 35737416622097) (lf 66526963769431) (lf 3211625)) (node (lf 47832447000599) (lf 35737953542169) (lf 57181517660230) (lf 138548935098396)) (node (lf 17044242358287) (lf 35738154893360) (lf 63779392733266) (lf 136351656640566)) (node (lf 3825606697) (lf 14027432139) (lf 139104060407996) (lf 3825606697))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 14027432077) (lf 3227907)) (node (lf 25840603766799) (lf 1466419) (lf 66526963769429) (lf 3342701)) (node (lf 47830836371463) (lf 94300641405253634983526424) (lf 127558852821190) (lf 12482723870)) (node (lf 88521223381137) (lf 1581244) (lf 134706483716275) (lf 12483035194))) (node (node (lf 4764917767) (lf 102815948431499) (lf 6510223377) (lf 3227941)) (node (lf 1187857) (lf 133603213631667) (lf 1728667) (lf 105562780467216)) (node (lf 119307817394325) (lf 103366643761306) (lf 15638012073) (lf 12482723875)) (node (lf 434221) (lf 5839069255) (lf 112434676557187076642734132) (lf 136352327729216))) (node (node (lf 92919001391241) (lf 7315267629) (lf 6241820755) (lf 3309875)) (node (lf 936836693155233928) (lf 12148170901) (lf 139103053717661) (lf 102264782405656)) (node (lf 32437673615371) (lf 68723839311901) (lf 129758144512170) (lf 16643981347)) (node (lf 30239724199943) (lf 5973286921) (lf 66528306077753) (lf 16912449622))) (node (node (lf 13624270987) (lf 26391433494542) (lf 48934106488855) (lf 3277139)) (node (lf 14161436819) (lf 12282380438) (lf 1876069) (lf 102265050841116)) (node (lf 414364153013288972) (lf 139101174472861) (lf 139104127393965) (lf 138550143057966)) (node (lf 127005875298439) (lf 15772262603) (lf 68727262249052) (lf 16913309820)))) (node (node (node (lf 1335435) (lf 32438747504683) (lf 8707854109071898132620) (lf 3350935)) (node (lf 2080497675) (lf 63225878470707) (lf 66526963769369) (lf 3342709)) (node (lf 100615582834835) (lf 33539064422427) (lf 1908841) (lf 786462)) (node (lf 88521156264080) (lf 581699) (lf 134156727894194) (lf 128655343566906))) (node (node (lf 10134610055) (lf 129205167055019) (lf 114912656949392) (lf 3162407)) (node (lf 360314359609671688) (lf 8929061901273753084066) (lf 1810525) (lf 9664503824)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 59930565173323) (lf 1335363)) (node (lf 1482915) (lf 5839052807) (lf 139104664576213) (lf 1876035))) (node (node (lf 900812294115631238) (lf 15906218155) (lf 5973385237) (lf 3326265)) (node (lf 1812127763) (lf 1098981675319574676) (lf 6510313560) (lf 10201374744)) (node (lf 10537361555) (lf 106115557187757) (lf 68726792478797) (lf 100067235512366)) (node (lf 88858040197222780681601030) (lf 15638012103) (lf 66528238829624) (lf 15704342624))) (node (node (lf 86321394720907) (lf 11745444006) (lf 48384350666774) (lf 3293533)) (node (lf 117108525703317) (lf 66524279136309) (lf 958565) (lf 10469769244)) (node (lf 121508719763613) (lf 9298023808194401697964) (lf 1933544) (lf 12214517814)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 139104664527069) (lf 138553901154406)))) (node (node (node (lf 1006706695) (lf 58827831894059) (lf 5033746447) (lf 3277077)) (node (lf 3154239495) (lf 92487031319405306755432466) (lf 119311240331416) (lf 83572547584016)) (node (lf 1253401) (lf 32989308600346) (lf 13282196222757233557544) (lf 15704342558)) (node (lf 352291) (lf 11953940565911115726914) (lf 68727597867123) (lf 12885450816))) (node (node (lf 13355901063) (lf 8633859947400709554314) (lf 12470386349580669698066) (lf 3244331)) (node (lf 88520417992841) (lf 1482805) (lf 53332555702301) (lf 136349106503696)) (node (lf 972865490711117960) (lf 68723570860085) (lf 59380809351210) (lf 1335392)) (node (lf 1482925) (lf 13423403142) (lf 139104933028021) (lf 16912449603))) (node (node (lf 5033287691) (lf 1062952877763674252) (lf 16443416787) (lf 3195205)) (node (lf 5570256915) (lf 31339772698647) (lf 63229100089443) (lf 133051108442136)) (node (lf 12550627475) (lf 139100906021045) (lf 16980484331) (lf 11677646894)) (node (lf 96218610196615) (lf 14027399305) (lf 16712106216) (lf 15435874405))) (node (node (lf 112711552868493) (lf 35737416622125) (lf 66526426882133) (lf 3309923)) (node (lf 17044108140551) (lf 31339772715033) (lf 2007269) (lf 128653330300956)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 1990771) (lf 126456051843126)) (node (lf 3825541159) (lf 5436448781) (lf 139104597410012) (lf 136355683172466)))) (node (node (node (lf 1543626759) (lf 90068884532266470469812234) (lf 4966629390) (lf 3244315)) (node (lf 79174434898054) (lf 102816485367955) (lf 1810635) (lf 10939924496)) (node (lf 88520954929301) (lf 103916399583387) (lf 136904835915977) (lf 11677319203)) (node (lf 1400995) (lf 1745101) (lf 68727329415221) (lf 15369502784))) (node (node (lf 9740205152083120300038) (lf 4094009387) (lf 16309182611) (lf 3211569)) (node (lf 720655664502898824) (lf 7852204085) (lf 14832803997) (lf 10200834072)) (node (lf 32437673631771) (lf 35738221977629) (lf 130307900334251) (lf 15436374118)) (node (lf 1368103) (lf 5973352521) (lf 9150688575524852891828) (lf 15435874390))) (node (node (lf 11476770955) (lf 25841409253391) (lf 16443482325) (lf 3342661)) (node (lf 12013723795) (lf 30790016876566) (lf 133606435250403) (lf 10469269532)) (node (lf 51129237069837) (lf 106115557138589) (lf 139104127639725) (lf 126455514972206)) (node (lf 127004935774343) (lf 1663051) (lf 2072701) (lf 16242221170))) (node (node (lf 1171471) (lf 35737416605713) (lf 53332287348761) (lf 3309929)) (node (lf 30238650327059) (lf 66524816023605) (lf 57181517660198) (lf 286750)) (node (lf 2080587798) (lf 4362567736) (lf 63779392733234) (lf 138550679928886)) (node (lf 3288670217) (lf 15906480331) (lf 1139544861982818492) (lf 3288670217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc923fec3d30745 0x137c28347ff8272 0x200e1fe87fc9003 0xba2402c22f04e9) (w 0x1512403c11103c2 0xa9c19148098b0a 0x203608782e69017 0x992407c0f305cd)) (q (w 0xaac0094811842e 0x1a4c32148138342 0x190e0d482950c46 0xdf240ac2f505b5) (w 0x19c2a448178666 0x8942ad881984e2 0x1ffe19587fe9037 0x15b240ec0f90305))) (q (q (w 0x16a42c8481f8aae 0x208e39980129043 0x4a412c31105c1 0x4a413c14f02a6) (w 0x1cb400948298e9a 0x1cde39b80128e5b 0x197a394c7290025 0x20ae31683970c1e)) (q (w 0x20b627a84f70bed 0x4a417c0dd0229 0x88c13847258e4a 0x1dbc17a87c48447) (w 0x13041d148318f32 0x1c3c23e871a9067 0x1dbc23e877c906b 0x81c0de48378ee2)))) (q (q (q (w 0x1e6c17a87d29073 0x1a54312483b8ee2 0x6f2325c1a90c96 0xe5a399c7bd0e66) (w 0x13dc2fc483d8caa 0x1d340de483f89ea 0x183c316474d8fce 0xaf432f860f8352)) (q (w 0x16a42ec42bd872e 0x21060ac83268c5b 0x20e2421c34f070d 0x17642ed84f70b5a) (w 0x1a41914839833a 0x8b439b4845864a 0x8bc13748478eb2 0x212e2d4858e9093))) (q (q (w 0x1fba426c4df0a8d 0x16a42ea484f8a32 0x214e28c87be90a3 0x1c4a42ac5610ae1) (w 0x78c28548578306 0x216e0f1827490b3 0x217619983310df9 0x1e4242fc3470701)) (q (w 0x9d2430c6f90662 0xd1c3b34863845a 0x192c18348658dc6 0x1c84009464b8fc2) (w 0x21a626b871690cf 0x135c3e7486b8e32 0x21be16380f090db 0x1632438c4c302e5))))) (q (q (q (q (w 0x9c2439c4f109ee 0x6740f64875845a 0x21de103857283db 0x15c42b783d50a55) (w 0x21ee0ea827290f3 0x1e3438a813f0de9 0xd3414c832290fb 0x13cc27b85d690ff)) (q (w 0x220e15282e69103 0xf642b94885821e 0x11f43b2488787a6 0x94c2a448898eae) (w 0x9f41c1488b8496 0x17c03280be911b 0x22462a6856e911f 0x18022b4c4f50ad1))) (q (q (w 0x1431188938d26 0x84410c88958352 0x86628785cc8423 0x1c6a44bc48f0b9d) (w 0x85c13448998b2e 0x227619585e89137 0x99244cc8990e39 0x1804002489f84fa)) (q (w 0x16542f446018c06 0xbcc17a86d88c07 0x7ae0ce81ea9143 0x228e3c982170ec9) (w 0x140a44bc2fb112d 0x13c427148a58392 0x12e42f344e38346 0x22a62a68546914f)))) (q (q (q (w 0x10ba455c5e9041a 0x22b62b7857107aa 0x22be03280670a95 0x151a458c2f50705) (w 0x16542bf48b38aae 0x22de1068274916b 0x17ea45cc33106fd 0x17da45dc5950656)) (q (w 0xbd438448bd8aae 0x20ce25e8832917f 0x17ea460c45b0b7d 0x9c2461c4af0b2a) (w 0xa3c18a48c58496 0x232622b8440918f 0x15b2465c54d0bf9 0x117c2fe48cd8a36))) (q (q (w 0x19963498664919f 0x143c27e48d18caa 0x235619e86e891a7 0xe8a46bc3ff07d5) (w 0xb141b6445588aa 0x236e28785da91b3 0x1952360c6c10025 0x19561cb80051126)) (q (w 0x224e144828d1129 0xbaa0d5c1ab0025 0xa9c19448dd854e 0x20ae41581a891bf) (w 0xdda470c45b0bed 0x1382471c5f3059a 0x12c1d144e189e2 0xf341db404b836a)))))) (q (q (q (q (q (w 0x1d3c04386a291cb 0x23a607d817e91cf 0xb9a475c2a70b25 0xccc18a48ed8536) (w 0x23c62cb85ce91df 0x23ce1ea83cb0a15 0xdfa47ac4df0b19 0x16242df48f7868e)) (q (w 0x14642b948f98592 0x23f60c4838891f7 0x174447fc50f0ae5 0xe8a481c3051203) (w 0x221c2b789058aca 0xb241668322920f 0x242e04481809213 0x602486c13f02fd))) (q (q (w 0x15742a2490f8132 0x244e153858e9223 0x24562d9855b0379 0x137c48bc3e90a95) (w 0x8cc2d982ac9233 0x137c48c858d0b26 0xc9a48dc00d0e42 0x3f4361491d8656)) (q (w 0x1d5c1d6846f0922 0x1d3c2d585d908e6 0x424237491f8ebe 0x248e1d688891243) (w 0x247c3ab87590e06 0x246e3a7891b0ebe 0x237a48fc10902fd 0x147428449258466)))) (q (q (q (w 0x6f4494c1dd124f 0x24642c6822b0b66 0x24663ae872109be 0x12b2495c42509a5) (w 0x16ac496c5d908b2 0x24c625784ce925f 0x1d644448933895a 0x1c0a497c92f126b)) (q (w 0x176424886c311d2 0x11aa49bc1390b56 0x1834329866b0872 0x1d540838101000a) (w 0x144381817f0e3e 0x22243ab83ad0272 0x1d7c22185770eb2 0x1d5c49789371232))) (q (q (w 0x24b248cc3e91236 0x4c2d5859101c6 0x133a48dc7211232 0x209c371892d8972) (w 0x1d9c3ac87211112 0x24d407185910b5e 0x246c39089190026 0x1d7c4918756904f)) (q (w 0x1c8400982a90e9e 0x164c2d587030eb2 0x2464413853d0b1a 0x143410389149233) (w 0x163448c83b70a0e 0x1d7439088270a7a 0x246609c88e8904f 0x1b0c3ab84ad0e06))))) (q (q (q (q (w 0x16ac2ec849108b2 0x248e0ed82e89237 0x6f2497c35111f9 0x76c19185b31116) (w 0xa9c46e853f0b22 0x197c1cb48dd91d6 0xb9249ac4230cbf 0xa9c46e8937806a)) (q (w 0x156c0ed81bc91bb 0x16cc23780f305d2 0x5ea49cc75d0e42 0x61c0de888b04aa) (w 0x1a84088892301de 0x1284474890b0d86 0x1c84499813902b6 0x1c0c00480070eba))) (q (q (w 0x237449c8591053a 0xeb43ae87210e9e 0xd9c47e415b8eae 0x56c490870291bb) (w 0x1d643ab83ad1112 0x56e3af88271236 0x1d3a48dc9390b19 0xeb4444891b1242)) (q (w 0x16ac3ab87590e06 0x1d7c0ad853d0b1a 0x77c493415b904e 0x6c448a491b837a) (w 0x137c2c685b31236 0x1d74390882702b6 0x1c8621084d082b7 0x204a413c56b0ba9)))) (q (q (q (w 0x108420c49158466 0x209e2d58826924f 0xb94173803503d9 0x24e62ac83a29267) (w 0x24e20adc75d02b6 0x56e0ad875d0876 0xb9a49dc43b0745 0x14842ed493d81c2)) (q (w 0x14840ee8508927f 0x16b414e858e9283 0x196632c83969287 0x25162848039076d) (w 0x14642ea49478a0e 0x252e2d485f69293 0x16542f5494d9066 0x16b414e8590929f))) (q (q (w 0x254e26a84fc92a3 0x170a32ec65d072d 0x25562c685930592 0x145a4abc42b0ae1) (w 0x256627e850303f6 0x10724adc8d30ad9 0x108421586a10112 0x1d5c38183ad12b6)) (q (w 0x256e1f3854509aa 0xe8a468c8d1072d 0x1d7c0ad875d12b6 0x257607d870292b7) (w 0x124436180fb08dd 0x42416e495f88e6 0x234e46985d492c3 0x1d5c38183ad12be))))))) (q (q (q (q (q (q (w 0x1d7c2d5858d09aa 0x12f42fb495b92b6 0x258e21084d292bf 0x259e44489658ae2) (w 0x256e4ad815b0eb2 0x15ba4b4c32b070d 0x143c2e5496b8a1e 0x16ac3b289471112)) (q (w 0x137c2c685950eb2 0xf9c1d1496d92b6 0x15143ae896d12df 0x256e0ad895b09be) (w 0x21ba49bc93705cd 0x68c270486f81b6 0xace0d082b289c3 0x7c20f4c19d03d1))) (q (q (w 0x13dc2df41f1833a 0x170627b85c08b7f 0xac2272c1a309c9 0x67c11a42b18342) (w 0x8e60cf8238846b 0x7ba11bc19f046d 0x68415a41ef833a 0x16f627b85bc856b)) (q (w 0xab2157c1a1055d 0x13dc2e142ad8342 0x14ae279852a8b87 0x23e2460c4f71181) (w 0x65c10e48f989ee 0x14562758514843b 0xf922d2c4ef0b49 0x65c10f43e58722)))) (q (q (q (w 0x145e2758516843f 0x168a2d3c4ef0b4d 0x66414b45a389de 0xa560cc8294852f) (w 0x15520e7c195039d 0x13b42a9455589da 0x10e61c984388aa7 0x74a21bc393086d)) (q (w 0x6540e841d3832a 0x136e0cd84da83a3 0x137226cc19b09b1 0x44449144dd8336) (w 0x190e0cc86429247 0x842325c7470c95 0x2c48d4211832e 0x182e30580049237))) (q (q (w 0x12306c60d0009 0x181c00246058c0a 0x1630480048c0f 0x6a2304c6230351) (w 0x189c0d446238c4a 0x189e31481a88c4b 0xe5a0d4c62b0351 0x196c1cb46298cae)) (q (w 0x18ae3498672872f 0x187230cc6930c31 0x1a4c317461d8d26 0x181634a86048c5f) (w 0x18a2311c6950c45 0x1a4430346298d2a 0x189634886248c0f 0x19d232bc6910cb1))))) (q (q (q (q (w 0x1a2431846598d12 0x1634480048c63 0xe5a313c6890c4d 0x19c430943978d12) (w 0x186e338861a8c27 0x19ba32dc6710cd1 0x19c430546698ce2 0x1976338865c8c17)) (q (w 0x188230ac6530c29 0x194c31a46218ca6 0x18ee329863a8c6b 0x193a324c6530c91) (w 0x194c306464f8ca6 0x6760ce80128c1b 0x4a0d7c1af0025 0x64c00941a38346))) (q (q (w 0x67e0cf80128327 0x4a0d0c1a10025 0x1cbc00941ad835a 0x19be39d80128ca7) (w 0x4a338c7010025 0x1d1400946738e7e 0x1a2637080128ceb 0x4a348c7490025)) (q (w 0x1a7c00946938e82 0x2e00581bc8027 0x6f2007c00f0379 0xe5426d40118022) (w 0x13661ca84d8837b 0x6f226dc39509b9 0x13a426c41bd89d2 0x136e27484da89b3)))) (q (q (q (w 0x23e226ec4f109c9 0x13d448d44e588ae 0x120423b865c8d2b 0x1b860f382ac8d3f) (w 0x1c06007800b0341 0x8da397c4090ae1 0x182c323473b80d2 0x1cfe34f81a88c8f)) (q (w 0x1d062c784570b25 0x60c08381010c19 0x1d261a2860e8e8b 0x195247cc5ab1291) (w 0x14d248dc3af074e 0x183433c496d89aa 0x18343354971837a 0x44005886692e7))) (q (q (w 0x14141724975801e 0x4240c149778bae 0x2141d8841c92f3 0x25ee1a8838a8763) (w 0x203a4bec0310339 0x1834340480f850e 0x188c33e851492ff 0x26062da85f68c47)) (q (w 0x17624c1c55b0add 0xeb427e49858b2a 0x262616685fc930f 0x17dc2fe82cd0b7d) (w 0x25d63ae89749317 0x14524c6c0950ca9 0x26462e5898f8406 0x131e26384c90745)))))) (q (q (q (q (q (w 0x23824c9c60f0d0d 0x26564c588e188b2 0xc924cbc1f50351 0xf2c2b649998592) (w 0xf542b7499b879e 0x15843b3499d8ae2 0x110c22483a30bce 0x25524cfc54d0eba)) (q (w 0x7c20f49a189be 0x15124d1c3af08de 0xafc2d249a589be 0x163a4d3c5cb0ba2) (w 0x23c20f49a98b62 0x108c32f860d07c6 0x1c0c08384d3084a 0x1d543ad85570ec2))) (q (q (w 0xb5c0e749ab8e3e 0x14042e881f9002e 0x109428883c9083a 0x1d543ad8631072e) (w 0xf264ae86c283f3 0x6a41a2875311fa 0x144419582bb0cba 0x23c42e585e90406)) (q (w 0x7e433384390b2e 0x1d9c25c84b50dc6 0x1d543ad854d1356 0x11bc06984470e3e) (w 0x106215dc3ad08d6 0x172a318c3f307de 0x17dc2ca895d92d6 0x10842ba49ab8eca)))) (q (q (q (w 0x15c00f860c935b 0x26b44d7c41d0832 0x2224237846b01a6 0x1d5438f8757075a) (w 0x172c28785110cbe 0x10e44d587670b2e 0xaec31881f90cce 0x11ac237844701a6)) (q (w 0x1d943aa875b075a 0x7e64448757095e 0x69410185a50b9d 0x19f434689a70a2a) (w 0x141a0d2c6290cba 0x146c1d2841112da 0x110c22383a308d6 0x1d543ad875d034a))) (q (q (w 0x15e429b41a58ebe 0xc0c141823d0626 0xd843a887530702 0x16542fd832b06ae) (w 0x14742e585d112ea 0x18a431f85730a1e 0x80e25787550eb6 0x11ac28d83a50a0d)) (q (w 0x80c22184470746 0x1d840d2857709ba 0x177c2b185570ac2 0x10842a6875f0eba) (w 0x80e28d8572834b 0x11ac23780d30871 0x1d8429a84110577 0x1d8c0de820302b6))))) (q (q (q (q (w 0x18fe210854d0ebe 0x18fc2cb899111e1 0x20f433e86770cca 0x1d9c25886290cba) (w 0x10942118427034a 0x1d5c3b287550eb6 0x19aa0d2c1f91112 0x11bc0698439135e)) (q (w 0x146c40041f988d6 0x694269462982b6 0x14d43b041a59112 0xaec1d284110c52) (w 0x20f433b8665037a 0x1d543ad84250cba 0x18a63b1854d0ebe 0x259a31fc4210ae1))) (q (q (w 0x234415d41a5834a 0xe8c21d895a8cfb 0x263c2e747658eba 0x19b425d48d18b96) (w 0xf9c2a2466d8cae 0x62c1c649678ab2 0x106402b83e492db 0x694267498f883a)) (q (w 0x23c30641a59112 0x5641f484ac9113 0x14341e785089323 0x17ec2c48324934f) (w 0x155c40488bc9357 0x26b604786549013 0xc9c4d8c2c50561 0xf6440f49b38652)))) (q (q (q (w 0x54419349b587a6 0xe024dcc233136f 0x10c423549bb8666 0x17262e485ea937b) (w 0xb924dfc229064d 0x146c40f49c1854e 0x4dc06c80f0903f 0x22ec1bf40d9826a)) (q (w 0x6943ac48bb8b9e 0x270e25c84d0834b 0x271626184bf0745 0x16d41f3899d0745) (w 0x1d742ab88bd0a8a 0x272623f86c2938f 0x1424283803903d1 0x133c23985d89397))) (q (q (w 0x273e29185da939b 0x69425784cf08e6 0x10d4080847093a3 0x275629183a293a7) (w 0x10cc21284231359 0x274c2358419083e 0x134a4d1c3ad1346 0x14642ed49ad88e6)) (q (w 0x12c423a84cc93af 0x276e4eb81a493b3 0x277628383cd128d 0x15b4401845b0bad) (w 0x14f60d2875d0a7a 0x200e24984910745 0x124425689190d85 0xb242e046c388a6)))))))) (q (q (q (q (q (q (q (w 0x1d3c2eb82e71233 0x5fa3a7c0f30212 0x278625689df8272 0x27844f1c43108d9) (w 0x11cc3ab86c30e9e 0x108447d46c38a32 0x277429e86c28e9f 0x1c0c4ed81a50a32)) (q (w 0x11d4047898c8a7b 0xeb44e989a3083e 0xf92361c423084a 0x60402d87450cc6) (w 0x1d6c21186c30826 0x1d5c296871f0eaa 0x263c25a84d0931b 0x23c04a86070cc2))) (q (q (w 0x1c7c3aa898d083a 0x1d5c1d689d30a5a 0x1d8c29e86618ebe 0x14f63b387030eb2) (w 0x176c4c6c473099d 0x69428c84af131f 0x116420187fc9347 0x14f44d186608ffb)) (q (w 0x1c0c3ac87630ece 0x198628f85da8a7b 0x268e2af888b0bf9 0x155c4edc5190add) (w 0x271a4f2c1a513c3 0x14f40d289e509c6 0x271c4e88832938f 0x14f63ac875d0a7a)))) (q (q (q (w 0x27724e3c33306fd 0x27960d289d18a32 0x143c27e83ad0ead 0x1d7c26b81a50bb6) (w 0xeb4361841893cf 0x236e46d84fc8d87 0x275c4f349e9875a 0x1d8c29e8761034a)) (q (w 0x27ae2db85d693cf 0x940e7860b0c65 0x248423783e303f6 0x1b0c27e850313a6) (w 0x1c7c3aa875b075a 0x27943af875709ae 0x1d643b189e708e6 0x14f43b084dd0e06))) (q (q (w 0x14f61f38910839f 0x1b0e2db83570bf5 0x244619380e30561 0xa9417549e58646) (w 0xd5414c832493cf 0x27be16685c093db 0x27c62af836b0bf9 0x27724f9c5250bb5)) (q (w 0x16b42ec49f589be 0x27e649f89ca93ef 0x80a4fdc43f0b25 0x94c2fd49fd87a6) (w 0x280628c84e093ff 0xba2501c0f902fd 0x11aa0f3c11103ce 0x26943af8a05875a))))) (q (q (q (q (w 0x56c3b2843107ce 0x26f42c6415b92b6 0x26f63af84e1075a 0xf642e9815b0a32) (w 0x1d5c0e78473034a 0x256c24983c882b7 0x11cc235846f0862 0x16b415085908793)) (q (w 0x1d7c1d683c892b7 0x1d5c0e781a513ea 0x267c23543c982b6 0x18a429a84b10822) (w 0x1084211856d0a9a 0x27f44ee84d5135a 0x1d5c23985770ebe 0x7e2208c7610ece))) (q (q (w 0x133c3ac41f993b2 0x18a4258867c8c53 0xeb40fc84250846 0x1d5c0ad83c90822) (w 0x1c7c3aa875b0ece 0x11cc3ac81cf0aee 0x7e628c85d682b7 0x6940e7815b0b52)) (q (w 0x16a41e48757137a 0x6940e7847302b6 0xeb44a9896682b7 0x1464291875f0eca) (w 0x1d5c0e781a50a1e 0x10461a0837e8793 0x18a60ad85d90349 0x219426781871391)))) (q (q (q (w 0x1dc1c380c50ea6 0x1084213807f0d42 0x14bc1958419083e 0x179c2f583a312ea) (w 0x18a42ca85ab0b5a 0x148c3af83ad09fa 0xf243b085190a4a 0x73c0d2875d0a1e)) (q (w 0x176c3ab87670eb2 0x1c0a03bc15b034a 0x103c21586a10112 0x1e420c841d07be) (w 0x1d643b384b90dc6 0xe8c2d689750aca 0x1d7c1d686290b56 0x12bc3ab85250a32))) (q (q (w 0x69429181cf00ee 0x132c33e43c98eba 0x1d7c1d683c9084a 0x15dc3aa875b0a32) (w 0x1d643b384b50962 0x73c0d280770eae 0x56c2ed81a480ef 0x1cc05f407780ee)) (q (w 0x103e2b185f88793 0x20cc1d185611295 0x18b403b452f8876 0x1de0d281cf02b6) (w 0x24ca0adc0cf0c15 0x158440141a5854e 0x18a61278234839f 0x7b2371c5b90bb1)))))) (q (q (q (q (q (w 0xe8a38fc5250a32 0x156c2b8475b8b6a 0x20cc4c083a28ebf 0x1d9606f83248ec3) (w 0x1d9e0c0813d0e89 0xb24432c2cd0649 0x26d4470849492a7 0x165c2f549818aae)) (q (w 0x144c0e284fe933f 0x272615c8642937b 0x16324ecc4210999 0x10ec2c649f58b56) (w 0x26d447083a2940f 0x14742b748e18aae 0x28261558328936b 0x262a505c47d09a5))) (q (q (w 0x183a4c5c39f0ac2 0xa1c1724a0d85fe 0x28462db85d8941f 0x284e2fb87fd0ba9) (w 0x15b250ac0e70881 0x285e2b085f70ba6 0x175c50cc45b0b81 0x1006200807a9437)) (q (w 0x287601a80e10339 0x8bc13981e509c1 0xfdc22782bc943f 0x59c0b281fd048a) (w 0x59e182877c82cb 0x152a122c22f0651 0x83413842bd89be 0x113e06a864287ef)))) (q (q (q (w 0x1832510c355001d 0x1042511c145028e 0xafc2f5441185fe 0x1822512c34106fe) (w 0x1552513c27704f6 0xbf41bf43f587ea 0x10ac42a42fd865a 0x9dc13d81a890ab)) (q (w 0xc9c16283289453 0x4400787249457 0x5541934a2d8eea 0x28b60058a2c945f) (w 0x28c622d84530b19 0xc9a519c09d04e5 0x137c5184a35845e 0x28e616285fa946f))) (q (q (w 0x126a51dc1d90a11 0x28b224cc4990736 0xaac192449b8eea 0xd740a68174945b) (w 0x28fe10381ee947b 0x2774520c3d90745 0x27ea51bc4df146e 0x163a4fdc7251026)) (q (w 0x9ba521c2a10b5a 0x38c1914a4583b2 0x6fc1334a47864e 0x292e147857e9493) (w 0x10ba526c1b110f1 0xb141bb4a4f87fa 0x294e06f81a094a3 0x164c2c682c90559))))) (q (q (q (q (w 0x295e11689b294ab 0x1e1252cc1e305d1 0x296e1958333064a 0x29760cf819d04e9) (w 0x7a252fc24f0add 0x7a6283850d040e 0xe02530c21704c5 0x18a42a24a638662)) (q (w 0x131437646298a96 0x70c44a4a658662 0x22043f14a678396 0x29ae28784fe94d3) (w 0x2252536c28f05b5 0x27ba274c39509d2 0xcc28645f38be6 0x15e42f440338062))) (q (q (w 0x6fc5074a6f8a6e 0x29c621088fe941f 0x29ce14483370625 0x244a49cc8871271) (w 0x29042eb4a758b52 0x152a520c2ad0376 0x1a6a1ffc54707fe 0x107253bc08b0132)) (q (w 0x2640c14a79875a 0x5cc1c6837694f7 0x29fe084846c94fb 0x1c32540c3470ddd) (w 0x14a42eb4a838132 0x8a427a87010746 0x29042a2854b1486 0x39c5188967094a)))) (q (q (q (w 0x151a520c58f0b1a 0x29042ec4a858ab6 0x2a1e19983129483 0x19d2544c0990e11) (w 0x2a2e3ef800f0016 0x1e2c007800b0e51 0x67c0ce826e8e53 0x3a546c00f0016)) (q (w 0x1c4c0054a8f8e26 0x2a4454786709523 0x9bc031897c951f 0x44394497d84e2) (w 0x291e523897c8e53 0xc9a546c0111519 0x2a461108a47948e 0x25f2549c713151a))) (q (q (w 0x55436e4a9582ae 0x1c4c0088a8e952f 0x17e422f85be951f 0x443964a998bfa) (w 0x2a6e3cf800b001e 0x2a760f0811105d5 0x15cc54fc4050ad1 0x109c2684aa18ade)) (q (w 0xc92552c4b91547 0xeda553c3290496 0x137c2864aa9934e 0x1e841d687989557) (w 0x27961ad89e4955b 0x17da467c8cf0b7d 0x158c52649ff93fe 0x8844628326955f))))))) (q (q (q (q (q (q (w 0x16f646785bc9563 0x6f2467c5570add 0x1941934ab38cf2 0x2ade2d485f8956b) (w 0x152a55cc4d70eed 0x13cc4a34abb845e 0x3942c84abd873a 0x79413940e5945a)) (q (w 0x75c5194abf8066 0x27404d86709583 0xbc01a82729587 0x2b1e1278a8e958b) (w 0xb94564cac514a5 0x20cc2fe4acb85d2 0x6c40db8a92959b 0x8945424acf84a6))) (q (q (w 0xa6c00884e315a3 0x6c0204ad38552 0x184c0d44ad5878e 0x2b4057824115aa) (w 0xe6c1cf842e8483 0x2424034832495ab 0x9ba56bc2c9059a 0x19411c4ad9849e)) (q (w 0x1240974adb84e6 0x28be1ae8a2e95bb 0x10256fc353070d 0x134c20e83c7003a) (w 0x22f200ec427015e 0x2672057c5571312 0x268c38b43c78ac6 0x293c2018265042e)))) (q (q (q (w 0x29dc1ad8707085e 0xd94384869b04fa 0x1c4c2b183c7159a 0x13c06c86bc9313) (w 0x9bc386803108fe 0xe7c2698473118a 0x1c0c387842f0322 0x10840d881b71312)) (q (w 0x2b341b2836b0496 0x3663898563078e 0x2626269847d0e19 0x10ac38787610e36) (w 0x1c4c21083c701b2 0xd5c2fc40d98ac6 0x148c4194ae18b6e 0x1b0c2db87130bae))) (q (q (w 0x2b9629285d695c7 0x15d2573c27d0d35 0x221c1d14ae992c6 0x2ba4575c5610e26) (w 0x149457285b508e6 0x2a3c29285db0e1e 0x15ac2fb4ae395c6 0x27cc5088a8e95d3)) (q (w 0xc041d5882a95db 0x14dc1bf84fd0426 0x1c2426984cf07e6 0x28c4195836110d6) (w 0x1c3435e84430bf6 0x15342b088030746 0x1c2c37f87130bee 0xadc28784730e22))))) (q (q (q (q (w 0x1c5c27085230e1e 0x146438a85d3117a 0x14942918a8f1066 0x2bb457187070e26) (w 0x16d457585748757 0x134c387482b8bae 0x11cc415842115c7 0xe8a1d5c3ab15da)) (q (w 0xda42fd482b885a 0x2bb610b853695d7 0x764156800d0c51 0x16b448a8a8f03ba) (w 0x2bbe26f858d0b26 0x2aa2578c5210a11 0x137c547823503b2 0xf3c1db4af380d6))) (q (q (w 0x2bcc0d882251396 0x137c00482a30552 0x16cc17482ac8547 0xf9c1d1843b0b1a) (w 0x19c41d98039006e 0x1ac26f87130546 0x2a3c28e89468547 0xa8440982290766)) (q (w 0xa8e03584df0546 0x25bc1d9843f0ce1 0x1ac15185930e82 0x19c2151c4df0e26) (w 0x25521e7c43f07d2 0xe6c1d983cf0aae 0x137c15185470e26 0x2bd600483b695e7)))) (q (q (q (w 0x2bd43388a850d29 0xfa421d858d0b66 0xffc57983a30a8e 0xa8e26f87130546) (w 0x10ec2c685b30d29 0x1a544b383a28d2b 0x26941278713076e 0x1a5626f82a30a96)) (q (w 0x1c0c13480c314ed 0x834457823100be 0xf441e582a30a96 0x137c34a89a7037e) (w 0x38c2f784ac95e7 0x10fc2c6859312aa 0xe6c1d98af30ce2 0x1c4c15189a50d2a))) (q (q (w 0x24fc54742a389be 0x26942a5824f0d2b 0x137c1e683b3079e 0x2b1a1d9c2a30b5a) (w 0x251c1ff89a50a42 0x1c4c1d983a312de 0xa8c2d685ab09be 0x142401c8aee8767)) (q (w 0x26941278a8f0a42 0x19c2563c2a309be 0x14244e580390552 0xffc1f38ac695df) (w 0x16b42d587130746 0x2bba563c4df0546 0x1a5426f81b115a2 0x164c56383cd0a3e)))))) (q (q (q (q (q (w 0xa8c26f85ad0766 0x163c14e8a408767 0x9cc25286288d2b 0x2902563c4df0b1a) (w 0xcc01c8ac7054e 0x16342c780e70ce2 0xe615184df0766 0x137c01c822b122d)) (q (w 0xa8c14e8941151e 0x2b3c54743b389be 0xf3428f893f13f2 0x24542a383ff0746) (w 0x1c4c2d585ad055a 0xe4006800709be 0xecc52083b30546 0x152a1d9c2a309be))) (q (q (w 0x164c01c8007079e 0x24fa1e6c4df0766 0x2a3c2ac83a3110e 0xf34035822b134a) (w 0xecc2c787410b5a 0x137c38982a30072 0x156428d83a28073 0x2a3c14e87410547)) (q (w 0x8c411589a503d2 0x81c389800700d6 0xe440084df0a1a 0x39c0f286708457) (w 0x290c2c6858f046a 0x79411a43b38b5a 0x163c07382a10ce2 0x16cc15143cd8b1a)))) (q (q (q (w 0x1c4c1278a8f079a 0x200426f850d040e 0xc9248ac22b0072 0x24544d282350956) (w 0x1c4c2d98955059a 0xecc1e682c90b62 0xe4286822b036e 0x7941e744ab89be)) (q (w 0x16cc2d889550956 0x1c4c0db83b3079a 0x8ac01c84df0a1a 0x19c21d9c915134a) (w 0xf3e07383cd8dc2 0x1d042e1851f12dd 0x8ac38983cf0b1e 0x177c1148915134a))) (q (q (w 0x143410383b3151e 0xf3e01c880109be 0xf3400482a903d1 0x12bc2fe43cd8a1a) (w 0x36606c85708957 0xf342c983cf0e3a 0xecc54782250452 0x1434103822b122a)) (q (w 0x8ae01c880109be 0x281a1d9c5ab140d 0x2a141518a8f0b66 0x200428682070e26) (w 0x137c11585470072 0x11f42ed871a8073 0x6dc1b9422b88e6 0xdac2ff42a386e2))))) (q (q (q (q (w 0xbcc1c14371898e 0xf3626b850286e7 0xf3e3e5847d14d1 0x1b8623e84850d99) (w 0x1b8436c847f0fa5 0x1ee424786ca922b 0x162407382b292df 0x25bc3e249a58592)) (q (w 0xb241724915922a 0x281e1ed80c293f3 0x2b1e3e7847f0da9 0x2b3e36b847f0fa1) (w 0x9ba577c365070d 0x37c1594af380ca 0x2a3a57ac2e905ca 0xb7257bc36306be))) (q (q (w 0x206257cc2ef0512 0x2bcc13948198462 0x2bee206807a95e7 0x5d40bd85fd00ba) (w 0x175c22d893880bb 0x9ca49cc5db1542 0x14945504afd840e 0x2c061d6846e95ff)) (q (w 0x2c0e23985db1229 0x13c427081d91519 0x2c1e1f38548960b 0x16e41d14b098ab2) (w 0x2c3607981349617 0xe8a587c0ed026d 0x200c5874b118b76 0x17ce22f85f29627)))) (q (q (q (w 0xe32030c0610801 0x1b844b74401831a 0x257e2d7895e8dc3 0x2aba380c0110e01) (w 0x66c274496f8372 0x2556439895489d3 0x2bfa1b8c1b906e1 0x6ec5894aff8362)) (q (w 0x241e0dc89069627 0x28a533c19514cd 0x392050c0a1000e 0x6e452640a38556) (w 0x29360068a5681cb 0x10724bdc18b12f5 0x295e1d684270116 0x163a394c78b0e51))) (q (q (w 0x1d422e1c7410b86 0x17aa3a8c707121e 0x137c4a2478b868e 0x135c27f49459002) (w 0x2c5e21386b8962b 0x8e258cc4270d31 0x2c6e1378af3049e 0x15a258ec4270d35)) (q (w 0xeb428045698732 0x2c860df8272963f 0x19e426d4b2380fe 0xacc00481ec964b) (w 0x13cc27a856e964f 0x2cae1d687ee9653 0x21e2596c2c505cd 0xba2597c1e303aa))))))))) (q (q (q (q (q (q (q (q (w 0x15a42954b31805e 0x2cce034897c8ad3 0x151c2a2806b0469 0x175c16482e6966b) (w 0x2ce60088a5c966f 0x2c00780110d21 0x143259ec7e31677 0x165c3e34aa99552)) (q (w 0x8bc5234b3f8f86 0x2d0e26285fa9683 0x9ba06cc56301b1 0x103403e4b45844a) (w 0xd3c1a68a8c968f 0x2d2e06e83249693 0x21fc5a6c73b0649 0x15ba5a7c34d036e))) (q (q (w 0x158c2fe4b518a7e 0x170c0ee84e096a7 0x1c3a5aac2a71382 0x16f42074b578972) (w 0x93c19145bd8ac6 0x3c00881a296b3 0x1c025adc4f10016 0x440ce4b5d8532)) (q (w 0x2d86313865096bf 0x18325b1c5970ef9 0xca25b2c13d0276 0x253c2ec4b6782b2) (w 0x2d741ac8326929f 0x2dae0ea8b698652 0x2db617380dd0651 0xa9c4e0803505cd)))) (q (q (q (w 0x2dc65ae82e696df 0x4ca0edc03503b6 0xc45984b738222 0xf541e985da9663) (w 0xa9c14c85c087ab 0xca403188c48b83 0x2dd60f0827480c7 0x2db2031c0630645)) (q (w 0x15a45504b6d854a 0x2dde0f182e48ad3 0xb9c17481dd16b9 0x2dee0ee8aa896f3) (w 0x14945beca1b0bb5 0x133c239894e96ff 0x2e0e457809e9703 0xd4c38e84b90e41))) (q (q (w 0x2e1638783510dba 0x1c345c3c47d099d 0x2e142b985250e36 0x1b741a9871d0972) (w 0xd3c1a68a8f06a2 0x14845be4b858e1e 0x2e2e14782dc9713 0x1b025c6c3570649)) (q (w 0x2c368800f0022 0x2c34946c18da2 0x1a4e3ed8011001e 0x67a368c1d505d1) (w 0x9ba3edc0110016 0x15842174b8f83ae 0x2b325c8c56f0ae6 0x2e4e2da83a30ac2))))) (q (q (q (q (w 0x272a14dc29b05c9 0x85c18949cb8a32 0x25d25cbc28f172b 0x22cc3498b9704de) (w 0x67c1a987290656 0x2d6c380884b1516 0x44007800b033a 0xd841b285c514d2)) (q (w 0xb9424d4693870e 0x44005819d0d26 0x1714534800f0e02 0x1a4e1c3836106ca) (w 0x14942eb85f10add 0x175a349c693070e 0x10ac1d149758b52 0x2e661a985f8972f))) (q (q (w 0x3e608480f90d95 0x3c008800b0e6d 0xc411c82709737 0x3ec3c24b9d800e) (w 0x1dba5cfc6c70e0e 0x3e607c86c501f6 0x2e6a5d0c00f0025 0x2c3394b9b8f96)) (q (w 0x1f663ec800f0022 0x2a2a5d1c1c914d9 0xa1c4994a8b8022 0x1df40e487ec974b) (w 0x2ea613e8380974f 0x107a5d5c79b0d5a 0x2ebe1d68bad8132 0x1c3a5d8c10905bd)))) (q (q (q (w 0xbcc1bf4bb38132 0x2ede0ed82e8976b 0x2ee6067828d05c1 0xc4c18a80590439) (w 0x1f542d887d09777 0x2b5c5a5819c977b 0xb941738035059a 0x16b43e840358592)) (q (w 0x2f0653d870e977f 0x1d6416482e701e6 0x1dc441d82dc9787 0x1f3426a89ca978b) (w 0xb341c34bc78afe 0x2f2e1478bbe9793 0x173c2e683c50a29 0x24e21e2c7d31076))) (q (q (w 0xf142db89db0a32 0x72430787cd0d02 0x99413481f504ee 0x6dc39a87c90f96) (w 0x1e6c3ac8595056e 0xf165e187711792 0xb7c1708bcb1075 0x15fc5df45158ee2)) (q (w 0x19e414684d9178a 0x83c0d4860f0c16 0x1f243d68215042e 0x7042ca82b70e6a) (w 0x1dc428a81c9038e 0x1f441478a86977f 0x2f162db85ad0faa 0x20ec5c588171779)))))) (q (q (q (q (q (w 0x2efc1e2825d178a 0x2f0c3b887590a2a 0xe0a28acbc90f36 0x20ec1e282df04ba) (w 0x1e6c5e187710eb2 0x1e1c484820d1792 0x2343874bbd8a2a 0xdf41a281a90c16)) (q (w 0xa440e081c704ba 0x1f243d682dd05be 0xb4c5e3437d8e6a 0x1d640d982630392) (w 0xfe42a94bbf8ee2 0x17ac2f486870aa7 0x2efc13b837b0c1e 0x1f441e2837d05e2))) (q (q (w 0x2ef42db85ad0faa 0x242410682370a5a 0x1f2428a878715ae 0x165415b81b70e6a) (w 0x1e6c5e187710eb2 0x4243dc437d9792 0x1dc41be83c58e1e 0x13ec536437d9786)) (q (w 0x2d0c37644fb8b9a 0x12e45c045158f8e 0xc525dec7b90eb3 0x2f0e3868bbf827e) (w 0x2e61eb80b9009d 0x175627b84f30ba9 0x1c325e2c1d704e5 0x12c432e4bc7810e)))) (q (q (q (w 0x1d261a087489793 0x291a5e5cb311045 0x12c432f4bcd84a6 0x122c4954bcf896a) (w 0x2f2625a8bc897a3 0x2bd25e9c29d0e65 0xf042e54bd58aee 0x2f5e07784408783)) (q (w 0x98c132802103a5 0x2f6e14f832497b3 0x2f7617c82ef0c1d 0x208a5efca8304c9) (w 0x7543994be187d2 0x18e116806297c7 0x5c25f2c14d1045 0x18bc5ec4be780de))) (q (q (w 0x2cfc5254bd98c12 0x4440984a4b8f86 0x182431781d097d3 0x2fb6118827097d7) (w 0x269c2868033076d 0xaa449e85928067 0x2fbe2d085e8927b 0x1bb243ac09b10e9)) (q (w 0x17242674bf18972 0x2f443078bcf0b93 0xdfa5f9c41106fe 0xb4c53545c98b92) (w 0x1efc543837f0ade 0x163c26a853f09be 0xdfa29fc20d0666 0x14fc3b74a6b9062))))) (q (q (q (q (w 0x180229fc7990f82 0x29ac3cc4bf5828e 0x2fdc42985d697ef 0xccc2c784e109f2) (w 0x1e1429f87990a5a 0x2fe62ac85708a7f 0x2252578c1d915e1 0x60c1238147012a)) (q (w 0xa3416a85e9062e 0x1eec3d58a871376 0x2fee17683330e62 0x1bb25fec0f30305) (w 0x93c5504bff827e 0x2fea601c9db1803 0x2fee199837f05e2 0x165410687990ede))) (q (q (w 0x14fe29f87850e1a 0x1f0c147820d150d 0x1e143cc876f0a7e 0x1e641998a6a8a7f) (w 0x1ef45848802980b 0xe8c2ad8b06980f 0x16ac29285230e66 0x301c2ec85db0b5a)) (q (w 0x1ef44e382f30d96 0x301e1dd84fc960f 0x1dbc6028b070f81 0x271c3cc4b078f32) (w 0x189431b8bba980b 0x1eec54389bb047a 0xbc417683330e62 0x1f0c1478799180a)))) (q (q (q (w 0x18de12c8b070ede 0x10a42878c0709a5 0x19045e7856f0506 0x1894307854d0a62) (w 0x26ec10985e90bd6 0x1eec3d587b917f6 0x1efc19982590e62 0xbc4176858f0b2a)) (q (w 0x1e643b784e1138e 0x276a214c70d0a5a 0x25242ca85e90a9a 0x23ec21084d308e6) (w 0x271c41887b90666 0x10a631b87990852 0x189c2ce8667086d 0x84c0a2857f0b06))) (q (q (w 0x2c1e1998a87062a 0x41417080210305 0x86c109814509d2 0x1eec5438315160e) (w 0xbb414783330e62 0x10a43e18c0505e2 0x1e643b7853f0c6e 0x5fa10dc70d0f0a)) (q (w 0x1bb2214c31505aa 0x6fc170453f954a 0xc5c03f83f68c6f 0x6241c643f78302) (w 0x2c1e03f8272954b 0x2245fdc96d0d55 0x2a9407c8183180b 0x86c3c2813f0dda))))))) (q (q (q (q (q (q (w 0x1e1438683f7180f 0x301c60281809813 0x1e1419e86ed0436 0x134a10dc70d1812) (w 0x197a602c7b9122a 0x4143004c079446 0x41404181829813 0x9fc17686090c02)) (q (w 0xccc4dd837f0502 0x200c47c83a29817 0x23e647d842b085a 0x189460586410505) (w 0xbc41768145028e 0x2a1c1bf8315047a 0x1cc43dd87ab1376 0x1e6419982590ede))) (q (q (w 0x189602489c48507 0x1e1410d82870505 0xcf45df42838e1a 0x8340df826c8c83) (w 0x60c03f831305c2 0x1bb455280f90ede 0xa1c141870d0c82 0x2252136c7850436)) (q (w 0xbdc02a8083028a 0xcdc16e818302fe 0x25b4355826d0676 0x2a9407c86cb0ede) (w 0x86c14386410dda 0x1eac3dd87310f0a 0xe1a10dc70d0506 0xdac399426d858a)))) (q (q (q (w 0x14944ba428386d2 0x302e1bf82f79062 0x14744674c0d8f32 0x17640e78ab6981f) (w 0x1ef41bf88310b52 0x267426341cf8f32 0x862608c5630bfa 0x303414142198b2a)) (q (w 0x303610d87c70656 0x6fc40a830d1215 0x16a42ab87c51636 0x1dbc3c285fb0bfa) (w 0x73c262821b0f8e 0x30343cc821b0f8e 0x73e0c386ab0e1a 0x30361ed83d70ae5))) (q (q (w 0x10ac09a8ac5013d 0x16bc57983a3092a 0x252c1038afd0412 0x15c42b7899d0bee) (w 0x2c142c74c138f7a 0x304c2f885571636 0x2672582c21b0f8e 0x1ef458284c70bea)) (q (w 0x1f1c141836b06d2 0x4522fac1cf0436 0x2c1609a813701d6 0x2c6c443804d173a) (w 0x15842ab83a30e66 0x17ec2fe85af0b62 0x1ef410d87c71822 0x17d410d87c7098a))))) (q (q (q (q (w 0x12742c841cf839e 0x304e0188a3e8beb 0x155c45e84030ae1 0x14642ec84e11006) (w 0x20c44ba85a91096 0x86c3e3837f0f7a 0x1e643c286ed0662 0xcac1bf41cf839e)) (q (w 0x173a60bc799182b 0x16542d487c5122a 0x86c3e38c171686 0x1dbc3cc86cb05e6) (w 0x305e18682dc9687 0x280a5a1c1cf1685 0x1b2c5a186ed027e 0x1c343b78785039e))) (q (q (w 0x2d0e2ae84e0839f 0x169a60cc2010b99 0x7d45f544498892 0xa3c40a8b8b004a) (w 0xb820fac32d065e 0x1efc30081cd020a 0x83411e8a450c12 0xbb40a281470626)) (q (w 0x1eac1c0837f062a 0x1f0c14787310f76 0xa0c2fd4beb83e6 0x41431b4c1b97d6) (w 0x8f439984e915b2 0xc4c2bf85b70bfa 0xbb40a281470506 0xc545f5883105e2)))) (q (q (q (w 0x1c343cc838106fe 0x16543b787c3051e 0x1f1c3cc870d1836 0x18de3c2876f0436) (w 0x7d25f5c07f04e1 0x1f1441888b109f6 0x15fc3cc87310f76 0x7d63b787c3051e)) (q (w 0x149460dc8030bb5 0x1ccc60fc561183b 0x7d42db87bd0ac6 0x17ec2ca85fd04b2) (w 0x1e1410d87c70656 0x17f20fac1cf0c6e 0xa3c5e14c21849e 0x1e64198876f0f86))) (q (q (w 0x73c0fa86ed1787 0x14845a141f58f0a 0x39c4ba88030b1a 0xda414182ad0bb2) (w 0x2fdc2d4894b0bf6 0x7d43e387bd0c6e 0x20c445c42ad8436 0x94c46c46378f32)) (q (w 0x18dc2d4894b0bf6 0x1f1c15686ed1786 0xab63c2821b03ea 0x5e42ff818715f5) (w 0x36c0db82c902ea 0xad4157800d01c6 0x61c12a8afa855f 0x38c06d817502f2)))))) (q (q (q (q (q (w 0x161c4d28a55001a 0xabe15785fb0bfa 0xab419583310dda 0x86c3e3878503ea) (w 0x73c3e141f58f32 0x1dbc3c28287051e 0x3e417982dc839f 0x1e643b781f50d96)) (q (w 0x200a0fac1cf0e1a 0x2efc37642ad8982 0x1e64532870d098a 0x1f1c3c281cf03ea) (w 0x16a42fd41cf8436 0xad609f890a83eb 0x1f1c2ffc367070d 0x15c210dc1cf0436))) (q (q (w 0x242c35546378e42 0x1e1409f838d031a 0x22e450186ca9173 0x1dbc10d86ed027e) (w 0x73e3868785039e 0x60a10dc3650e65 0x51c3008093020a 0xe042148a27028a)) (q (w 0xbb41bf442986fe 0x116c48344298852 0x276c0fc89390bb6 0x22e63df87bd10a6) (w 0x1cc43dd87ab0851 0x1e6419987570ede 0x180a46cc70d0f8e 0x180e4268a410a9a)))) (q (q (q (w 0x23660e788d90f09 0x9a4281821709b5 0x1864086801f004e 0xa241468a270c56) (w 0x72416d82df14da 0x140c1de85168c33 0x2ee418a4a6589fe 0xb4c1314afb851a)) (q (w 0x26f25a1ca87102e 0x182c304867709b6 0x10241d14bb98c02 0x180a5dfc571110e) (w 0x4fc18b460389be 0x60a5e1c1890dda 0xbe444a42d785ae 0x170c166838497ef))) (q (q (w 0x7243df84df0b1e 0xc4c1348bc3050e 0x6140828bb89787 0x2fda5dcc2890622) (w 0xb8416d810505de 0x8540e48afb1772 0x545114bb9841e 0xe945e781e90302)) (q (w 0x106c20f85ed0772 0xaf442683df0a9a 0x8345dc87bf09be 0x26440e86cb1786) (w 0x1dbc39887bb0f56 0x1f1c3dc87c50eae 0x23625dcc52d0aee 0x70416d4bc3954a))))) (q (q (q (q (w 0x2f0c3654bf785f2 0xcf43768099103a 0x73c3ab876f1772 0x2ee63c287c711b2) (w 0x724134808717f5 0x91c5764bc38f7e 0x180433c8609037a 0x9a40e381c11446)) (q (w 0x2f0c27c80991022 0x51409f81470dda 0x1cc43dd87ab062e 0x1f0410b8a730aee) (w 0xcac1c54bc38f8e 0x514146831897f7 0x207455286ca9847 0x2fea612c33d0dda))) (q (q (w 0x309404386ab0316 0x2ee45e1833d0dda 0x23640e787570ede 0xb825dcc7850f8e) (w 0x13a25e1c26902fa 0xcec5e181c70382 0x308c18c8313028e 0x22a42f44bfb94e6)) (q (w 0x3fc08284e89847 0x72427d82e105f2 0x70453644fb851e 0x136433c8bdd0c1e) (w 0x14b4611833709f6 0x83426a87310f76 0xa3c5fd820f042a 0x85c3e044fb8e1a)))) (q (q (q (w 0x292c1478bfb09f6 0x1f145dc87c3167e 0x1e140e787570ede 0x22e227dc7c70e1a) (w 0x1d5c04c82690392 0x2fd2525c76f039e 0xc440c04bb9828a 0x19dc26d8a6497eb)) (q (w 0x7f4300860b0cf6 0x2fd417082db020a 0x171439887ab04ce 0x72457d8215042e) (w 0x1dbc30187bf0132 0x85c3e0820d0aee 0x2fd6187890e8cf7 0x1e1452587c70cf6))) (q (q (w 0x182233dc1cf0eae 0x71c0e08a4b9772 0xc4c5398bc30676 0x2a943764a738632) (w 0x1b2c38688c7027e 0x2fd43868099103a 0x19ec3e1828f14e6 0x1cc43dd87ab09f6)) (q (w 0x1f1c0e787570ede 0x13ee38688d90f0a 0x224a07fc0ff1811 0x83c10a81c70382) (w 0x183459289bc8cf7 0x1c3246cc28d1126 0x1cc43dd87ab0852 0x2532214c76f0f32)))))))) (q (q (q (q (q (q (q (w 0x10a43c249bd8a46 0x160a214c1cf0eae 0x1364224c57f0892 0x1824307862b0d1e) (w 0x1692539c2f105da 0x123c44b84cf08a2 0x183c046868f0c32 0x98c00f827b1126)) (q (w 0xb7c536830b04d2 0xcb419781c9102a 0x2c9604888928c33 0x9a4131801f04f6) (w 0x1eac40a82df0616 0x2fd619787310f76 0x137c2c782190a11 0x2fee1f885548433))) (q (q (w 0x8643e0853b0a6e 0x183c34382870616 0xcb4398832f0f76 0x174415789149813) (w 0x14244d3850f098e 0xcac3de84df0432 0x1e1421483310dda 0x13ec41887c50f32)) (q (w 0xc6402d815a855f 0xabc3e082170a76 0x18ac0de8c0905ba 0x71c0e081a90c12) (w 0xcbc2bb8bf5037e 0x20c430c87bf065a 0x1ee43cc84290f8a 0x73c3ab84fb0bbe)))) (q (q (q (w 0x1eec39887850ede 0x34c21b415b8f56 0x196c2bf85830b32 0x30141fa8538855f) (w 0x434305811700b6 0x85c18c8bb9019e 0x18ac34382af09b2 0x6a4304860f0c36)) (q (w 0xb745368bf7038e 0x18640ad87c3051e 0x1dbc39887bb0f56 0x13ec2ef81cf0eae) (w 0x10a4196832f0f72 0x20c43e287990f0a 0xfd626281f482b7 0x14262c085950a29))) (q (q (w 0x85400f860b01a6 0xdec0d4826304ce 0xa3c53682e105e2 0x1eac0e483f50f86) (w 0xcac2ef87310f76 0xcc4376832d065e 0xdec5308a728a2b 0x1866147832f05b6)) (q (w 0x16c29c84c51195 0x182c06b85089197 0x136410b83191196 0x183c315868f0892) (w 0x71c0e081a90c12 0xfd43e1828f0c32 0x1cc43dd87ab0a2a 0xcb4197832b0bbe))))) (q (q (q (q (w 0x56c2e283310dda 0x1dbc3c287990852 0x56e27d81cf0eae 0x1c32214c17d0e19) (w 0xd9c224c6ed027e 0xe140c484488a13 0xbec36583858a12 0xc5c134842905be)) (q (w 0x233a28ac1c90a13 0x9c28086198a1e 0x136c30c84fe94c3 0xb7c5ee86790c33) (w 0x85410788d914c2 0x1eec3d587c10a2a 0x142228ac1c90e62 0x298444a4509842e))) (q (q (w 0xb8410a820f05de 0x1eac1898bf705b6 0x23660e487310f76 0x1f0446c828f0a29) (w 0x14560e48afb0a12 0xc5a10dc3610435 0x10fc5f04385870a 0xe8c39989a703be)) (q (w 0x213415e83ff0abe 0x225c3658385041a 0x164c2c787410b2a 0x137c3de82871352) (w 0x14543df85090f82 0xe1607f870c83bf 0x83c284c2ef0c12 0x2fdc16d82e1042a)))) (q (q (q (w 0x1eec3d581df0626 0x23cc46641df8e62 0x2bb42a685fd098e 0x232c3058677037a) (w 0xc5c3e0844906ce 0xa34169867b0432 0x1ef43dd87ab050e 0x6fc3df85770e62)) (q (w 0x137c459455f838e 0xc4c3e0820d0cf7 0x1efc0ef855f172a 0x142417041df8a2a) (w 0x1cc43dd87ab14da 0x15fa284c28f17ee 0x19dc0d484d90b36 0x21360a2870c8abf))) (q (q (w 0x14240e3855f0c16 0xc4c5fb8215041e 0x1f0c14788c7172a 0x1eec3d5851503be) (w 0x1d5c3b787850e62 0x1f140ad84fb039e 0x257c5cb41df8f72 0x155c2b8899d0a13)) (q (w 0x14563de82790d56 0x1c32466c0930e19 0x7c44948d9830a 0x1eec3d582df0122) (w 0x6340634a618e62 0x2c94466875694e7 0x1eac13482630a2a 0x1dbc3c287310f76)))))) (q (q (q (q (q (w 0x145627d81cf0eae 0x56c27d869303bd 0x24c046860a83bf 0x23360d4870d0127) (w 0x2c96121820f04c5 0x1eec3d582f91199 0x121c2d242f98e62 0x182c2e685d10d1a)) (q (w 0x7c53080910402 0x9a413182f905be 0x1eac144828d0616 0x1f142bb85df0e62) (w 0x23360e48b250f72 0x18662bb852d0c31 0x298618c842904d1 0x19e430c87c1042e))) (q (q (w 0x233416d82e117ba 0x1cc43dd87c5164a 0x13ec3c286930392 0x1d5c3b781df02b6) (w 0x8541c24619839e 0x2fdc177860914c2 0x2c94536838585c2 0x1cc43dd87ab0f8a)) (q (w 0x1f0c34988cd851e 0x1dbc3c281c90c32 0x56c27d81cf0eae 0x80428a461983be) (w 0x137c2c785950b9a 0x73c3ab8263050e 0x224c2ca8c188a2b 0x14ec2a680570bf2)))) (q (q (q (w 0x225c0864a6195da 0x19dc2ca861b0126 0x298426a81bd0b1e 0xb7c00f85150f82) (w 0xc2c134826305f2 0x1eac1438289051a 0x2c9419587310f76 0x1efc46687c30f8a)) (q (w 0x1d5c3dc81df0c32 0x13ec3c2876f039e 0x7c1c282da803f 0x1cc43dd87ab164a) (w 0x77c0e787570ede 0x25c200fc7850f8a 0x204429c8aed00ae 0x14ea02bc2430492))) (q (q (w 0x6f4124caed17f6 0x1824307862b0d0e 0xb4c10c87c100ae 0xa1c144828d0616) (w 0x177c39887bb0f56 0x7040e381bf0f7e 0x16bc2fd42198aee 0x269c29e88330746)) (q (w 0x1552144c7bd09be 0x16c30682f98d0e 0x177c576853b07e2 0x50c46586ec8617) (w 0x1834559830a870b 0x1eac16e80cf00ae 0xc2e19583850e62 0x1cc43d5884d00ad))))) (q (q (q (q (w 0x19440a0834a80af 0x145630486270c02 0xe1418582ef00ae 0x1eac18c82890f82) (w 0xde42ef87310f76 0x15e2bb87bf0656 0x83410b867b0f81 0x6fc3df821900ae)) (q (w 0x225a02bc1c1038e 0x19e4086860f0586 0xabc30584d9028e 0x994121855f0c36) (w 0x1eec3d58429019e 0x43614783190e62 0x10da10cc24317bd 0x15fc2c181410b32))) (q (q (w 0x19e432884d90696 0x157c5ee86270cb6 0x43460b8af90432 0x177c39887bb0a5a) (w 0x436147831906f2 0x173c2c08487086d 0x90c33586090586 0x33c408860d0c02)) (q (w 0x1eec3d58b8b0852 0x1bb210cc28f0e62 0x1454195833911fa 0x86417d82ef0d96) (w 0xc6408687c1070a 0x177c39887bb0f56 0x1f0c147832b06f2 0x19e42cd860e821b)))) (q (q (q (w 0xabc06984d90b02 0x157c30588d90abe 0x854107830f04be 0x1f0c147810d042e) (w 0x7c0e381c100ae 0x1cc43dd87ab0f8a 0x73c3ab876f0f0a 0x77c0ad87b909f6)) (q (w 0x56c27d86930c32 0x15e2ab8570803f 0x2efa086c0f90e19 0x135445a415b88b2) (w 0x1f042ab88b30bf2 0x70618c820d042e 0x288a0e7c9c70f09 0x77e0bf8183012a))) (q (q (w 0x2aa20e7c1cf0f8d 0x192414a420f89be 0xfdc5438bcf028a 0x26ec5f9823d17a2) (w 0x1eec3d583330b92 0xc0c3c282d10e62 0x7c2bb87c505fe 0x2fca10cc7b90e1a)) (q (w 0x97e19989bb04ee 0x1eec3d582190eae 0x1e143e387b90e62 0x8663e281cf0606) (w 0x2f3c24583c109a5 0x26ec2f482470c1e 0x1eec3d58333133e 0x1f143c287b90e62))))))) (q (q (q (q (q (q (w 0xbfc10c8b3f0f86 0x1f1c3e281cf0606 0xa2629287328433 0xe8c399843b12a1) (w 0x156c2ac85250a46 0xa563de85710ae6 0xf9c157c2250a91 0x14942b583a30e66)) (q (w 0x27dc2ec85db0b56 0x10844d683d50f7a 0x8643dc801f052a 0x20e42d5890485df) (w 0x15945e9430b8bb2 0x28c42e983a30b1e 0x15cc58d85230616 0xc2e00f87bd0ae2))) (q (q (w 0x183c51182b911dd 0xec420e83a9179e 0xe8c21586ab0112 0x176439985ab0476) (w 0x1344269847313ee 0x1cc43de87bb0f56 0xc2c1ea842103fa 0x2bfc45c84f909c2)) (q (w 0x1ee43e389bb05de 0x1c3410c81cf0f0a 0x15cc2b289d4839f 0x10ac41542ef8ae2) (w 0xecc19cc2ef0617 0x13e427089430e66 0x26b42ec434b9172 0x1aac21583a30b56)))) (q (q (q (w 0x10841ea838104fa 0x73c3ab87bd052a 0x1ee43e383330432 0x1aaa14ac785003e) (w 0x2bfc10b889f0696 0x2643de82950f82 0x86438681cf0eae 0x24ca0e7c785003e)) (q (w 0x3544e44295853a 0x10621a5c3170626 0x197c1f283a9084a 0x69c5dd43858cc6) (w 0x3dc1738307050e 0x193c0ef8a2301e6 0x12d425883850c76 0x22e41fb81471702))) (q (q (w 0x14b41bf89bb03fa 0xb4439887bb0f56 0x1e143e383330f72 0x7c3ab82190b8a) (w 0xef45e4867e81ef 0x135c1e684ff14ca 0x2bcc14d8bca834f 0x69c0df827315ea)) (q (w 0x26ec0fe88b91702 0x1eac07b87c106fe 0x1f1c19987b90f76 0x1f0c10c85c50f0a) (w 0x1c3400f8757039e 0x69e562882281ef 0x29641728af31591 0x167c45541df83c6))))) (q (q (q (q (w 0xe14143860f0626 0x604079814705ce 0x1eec3d580990306 0x1e14296801f0e62) (w 0x9dc5c084b50962 0x138c1bf89bb03fa 0xccc3dc88b909f2 0x1f0c10c87850f8e)) (q (w 0x1c343cc80f7039e 0xa6e5d28b94839f 0xccc57f88b909f2 0x96400f82190f8e) (w 0x73c07b87850f82 0x206456540f78f32 0x258c48141cf965e 0x1f1436589150433))) (q (q (w 0x155c0e743858f72 0x13820e7c01f0f7a 0xec614e89a916ee 0x7541d9caf31595) (w 0x77c4b78733077b 0x9c5dc43b18762 0x1fc30481830302 0xf3427f82710a26)) (q (w 0x14dc0df820d0426 0xadc43c854d1636 0x2bd2109c4d70366 0x1efc4b7821317c6) (w 0x1f041d887c303be 0x1ef43dd87ab039e 0x1f1400f87850e62 0x267456641cf8e1a)))) (q (q (q (w 0x73e0e780f68427 0x4fc17380f302fd 0xa0c41186ed15a6 0x14945658acd03c2) (w 0x77c4678819133a 0x7c3c287bd0aae 0xf0619583808763 0x13fc1f2c1bf1635)) (q (w 0x135c26784af0bee 0x143c2ec87c308e6 0x13844f585b71286 0x1f0400f81df0f7e) (w 0x1634443852e87ef 0x10663de85a90c5a 0x1ccc27f856312d5 0x2bd426b81bf03aa))) (q (q (w 0x13841fb84190f86 0x1f0400f81df0f7e 0x1ee40e7870d0762 0x43c41141cf81ee) (w 0x7d41ec84c68763 0x1d5a1ecc62d12ea 0x6cc43c41cf839e 0xfde07b85570f7a)) (q (w 0x1aac13e83c10f31 0x22f42d783a30856 0x6c4566836d098e 0x1ef402b8879133a) (w 0x73c07b85570f32 0x92c2de442987ee 0x22cc2a2806b046a 0x9641fb842909c6)))))) (q (w 0xfde07b8557039e 0x243a214c29d1351 0x1bb43868437827e 0x303c4ce8acd0506) (w 0x1e143de855707ee 0x1fbc0f7039e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,79792682979110599140712462),(15,12483739734),(25,127008760971407),(26,134702725259445),(28,133606435250206),(37,954875282531164297),(43,16980467920),(46,626464157735231702525732356240),(48,111611974123661),(49,842270998598623371),(59,1425454),(73,122406174417886809864421391),(80,11678122127),(81,1099011912359174291),(87,139103993299125),(92,941344690694856838),(108,16979959838),(114,136355281420461),(123,138551351525462),(124,100065758928919),(127,117570471175457090184601610),(134,100065759379479),(173,125359158403280),(178,1115162498626862568999740453831568170053509146),(179,9150404751430072582169),(201,80273610948643),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,8966153550553756844200),(211,788212957716758614),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,194621209362531),(224,626454483635062785630267629594),(231,105565599219758),(232,10847144907794660253702),(233,10847144912192706764806),(237,8412557571358731853959),(239,15503646895),(243,127005875183751),(244,8523413684433464967302),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981128999046),(248,1035927981531652230),(250,1139547611231649980),(252,16712106215),(257,15503851721),(263,1094503917570801798),(264,2170465435547780508135207559380998),(265,139104060473532),(268,544988887131889689),(269,1139516821281767510),(270,10994736874783114616842),(271,10994736881380184383498),(273,96218878427275),(277,1044888445837303838),(282,837765199746654346),(283,1053937981860438154),(284,1053944578930204810),(288,1115158413742489773173568690765328274136637454),(290,1058448728716075162),(292,901257829248209510607052177450),(303,20771641853318679109707976815784820770),(310,12953493683),(321,1139514620849135702),(324,1121524412400894038),(330,8966153548354599370920),(331,11289920815357093109778),(333,569507732847745896954561257519),(337,1135012671898730652),(342,9335174022963406774425),(343,1062978718233125037),(344,1089971177462849682),(345,1089973376486105234),(346,32437673631761),(349,12470512452569527910470),(350,1094503917571096746),(363,256735417947381774),(375,1121521665769603245),(379,76473524073036313497616441),(380,1837536825003573292),(382,35738087759897),(389,125358554357905),(412,1121521665769316497),(421,2312442300960211771139970346336296),(440,9335151509361906786461),(441,35737819283481),(446,134702322532448),(450,136349643096129),(459,14794739153262386675778),(469,139104932429854),(472,6752197464743073595478),(473,12282355878),(478,12282355881),(480,12684107824),(482,6442901527),(483,16980189357),(484,6383294111765278867592),(486,517972787932479526),(487,15368659031),(490,16711819465),(492,9335174031210213507229),(498,1067481767030939687),(506,1139547611231387805),(507,1117021913090572374),(511,129207784546474),(512,12953264273),(519,139104597016749),(520,68727597441077),(524,1139547611231699030),(532,1139544311555612853),(539,32438747389981),(540,1522279351851835410),(548,85767678812187),(551,282280554095039643588122443803),(554,1026942225236984008),(588,16644776088),(589,819754099772031030),(597,139104060145757),(611,1139536064882999453),(620,194620672491619),(621,194621209395299),(622,16242262243),(624,15705358563),(625,16242229475),(626,136355885244595),(628,29922832695026112912244742),(637,138550948839510),(644,76473524271219988554645649),(651,1621361843598065704),(661,1117020816129196200),(670,139103993348301),(671,702630267856797713),(681,1639370194860875820),(682,1639378441399271468),(692,76171477288263967927795880),(721,13724918087124272185396),(722,13724936101522781667380),(723,13724936103172250435636),(734,9335169527058145902765),(735,1117027414004367540),(736,9298262511619103187123),(737,9298276039463032750258),(740,4612231007314788229180),(746,16711983320),(761,134706416558269),(762,134156727853234),(767,16980123805),(768,14351864145614343323654),(769,616567590478671111846506766396),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(777,3318025),(778,3350793),(782,3186971),(784,3350811),(785,259998239548003133278107533346),(786,8412710679451136041097),(787,14794739135668052885538),(788,8670987639222433071242),(789,3187043),(790,139104933011672),(791,3186983),(792,6241755206),(794,3350823),(795,15838486620),(797,3350827),(799,1933393),(800,562982392370028573),(801,282280554095039643588122443794),(803,11326598117525976858630),(805,614054529363309102598229131288),(809,80273610948675),(810,2028448957264014187361744988487686),(811,14647165200672710262850),(812,3285347),(814,14942313105852063088706),(815,15052993570294320398402),(816,136904701575369),(818,3187027),(820,3318109),(822,307039356319737415769300418588),(823,80273610948709),(824,80273610948638),(825,1035908187906162790),(826,1089951383434608754),(830,2312442309423725647719788750356546),(836,702641815480746012),(840,1116972981198831736),(841,16980582593),(842,9187577560622870315189),(847,122408203798455938494070850),(864,810742502202212376),(865,1139547609687875765),(872,100617059377302),(880,10201538649),(881,136903694917813),(896,1026919683100868776),(911,1121524411998199942),(912,14026547292),(914,819735405792378934),(916,837768498281513018),(918,864771402066083904),(919,14832763085),(921,98967590600790),(923,80273610948704),(925,1053937981860438171),(927,20106601897586841678289148997976522786),(928,133605831123122),(930,123615875086320927760302090),(932,123617277192009961460531234),(934,1135006073687965820),(935,16711999569),(936,102266258800666),(940,1121465033202040861),(941,9335174032309725266120),(943,15772287149),(944,9335174027361922941128),(946,846779544618852499),(947,123615875086320927760424974),(965,563013731270271005),(1004,1035926881885814886),(1005,8412526040113959207050),(1022,125359158403281),(1023,102816283074587),(1024,1094503917638443206),(1025,1121521666105114777),(1026,1058448728514674830),(1027,100617059246215),(1028,9335147005213866090698),(1029,1094478076094898346),(1030,100617260572819),(1031,12281339927),(1032,481917598943272974),(1033,1094477525801844870),(1034,544971292731129894),(1035,562985691509096496),(1036,129758144094347),(1037,129204361732235),(1038,30238650343438),(1039,1139539913844850889),(1040,1139547611231568050),(1041,80273610948694),(1042,2176963522319282823190),(1043,9187573053723432886481),(1044,1134987379708313724),(1046,16980418780),(1047,100065961238662),(1048,1116998272918667321),(1049,139103523545288),(1050,136345415245854),(1051,136351656386614),(1052,1121529912374952103),(1053,1116998272918749241),(1054,14315123807345938333762),(1055,16980418748),(1056,103366643761291),(1057,12953542829),(1058,103366643826827),(1059,6899852479376994861102),(1060,129205167055014),(1061,1139547611231699122),(1063,1135044010932404326),(1064,1139547611231748312),(1065,136904834859094),(1066,16980222097),(1067,15368110094),(1068,1044962120432017583),(1069,1040432130981970062),(1070,1134992872366907451),(1071,68723839205405),(1072,8929061886975671803965),(1073,842269348726947979),(1074,1103484725191131290),(1075,783706608773414958),(1076,1053905541636317214),(1077,1089999759597133854),(1078,1053905541636317280),(1079,116560246309013),(1080,7563885732483294199948),(1081,16309330130),(1082,102816082436235),(1083,13960028327),(1084,1117022465396867240),(1085,100617059377294),(1086,1035930179346415643),(1087,869297544702107818),(1088,2040037),(1089,102816619348115),(1090,102816619372691),(1091,1777865),(1092,123615100178952993743429638),(1093,129206173802669),(1094,35737886384145),(1095,770203506942501000),(1096,1900653),(1097,16616688732438838669006218255830958086),(1098,2028404384168011861222355525255174),(1100,1135043453391888414),(1101,481917598876090382),(1102,103912238383212),(1103,292759817121046542),(1104,1116976274834137143),(1105,9150422825756194070571),(1106,463924642386993199),(1107,563013732344274973),(1108,129207784259693),(1110,15839363216),(1111,129207784038539),(1112,66524816007216),(1113,139103993348266),(1115,96218408665131),(1117,9335043359741414219832),(1118,139104597401820),(1119,864757652734271518),(1120,1117027414004408500),(1121,139100838338653),(1122,103915594293390),(1123,517946946456313882),(1124,134706416476306),(1127,16980467944),(1128,13282200732404309229640),(1129,9187577545770603921478),(1130,7084252354570109820987),(1131,130307833028746),(1133,1121515061384069190),(1134,139101174210713),(1135,1094477526070542490),(1136,1139539913643598028),(1137,9039899997201130422428),(1138,14564253830),(1139,6715398548333900587023),(1140,47830836396057),(1141,1094498968359362743),(1142,100617461874835),(1144,563016481593032760),(1145,127007620407462),(1146,1099011915513651410),(1147,68723839270941),(1148,9187573050425702817937),(1149,16711999696),(1150,106115489833113),(1151,1704041),(1152,114357330182200),(1153,936815248852656153),(1155,127557913182381),(1156,134702725243050),(1157,2080587793),(1158,32437673631766),(1159,3154370586),(1160,73146948904729977818603690),(1161,1099011914909311159),(1162,16644243545),(1163,129207784259723),(1164,1135041812513849523),(1165,2028456387322249135360833805762570),(1166,102815746965565),(1167,47832447049754),(1168,396364600662482975),(1169,100616656593031),(1170,8966176068551893532811),(1171,14026358854),(1172,127008761110697),(1173,6510280777),(1174,68725987016733),(1175,106115422724249),(1176,14831853656),(1177,1035928531555958952),(1178,123314123386402266510065730),(1179,12282380423),(1180,9298280539764528283820),(1181,1094500067938238664),(1182,133605830877331),(1183,136904701575337),(1184,1121523315976364201),(1185,1121529913046130869),(1186,1094503917638443208),(1187,127558852821192),(1188,136905574113496),(1189,1139547611231781084),(1190,9335174031210750705864),(1191,1121515062860415036),(1193,134702725243034),(1194,9298276039463033012434),(1195,15839371409),(1196,108807751447820059793752134),(1197,1121529911972421813),(1198,129750493200472),(1199,139104530301141),(1200,391843957598208031),(1201,14026547288),(1202,15838486616),(1203,15772434637),(1204,1581117),(1206,12953297041),(1207,139104865796269),(1209,12507189738243388162054),(1210,139104933011688),(1211,9187577554025263325362),(1212,47832447049742),(1213,106115422724241),(1214,96218677207186),(1215,13318846477486608433158),(1216,139104865837273),(1217,15772483757),(1218,16711876725),(1219,57181517660247),(1220,66526963695646),(1221,1139547061408727245),(1222,14563418204),(1223,136904767709276),(1224,1058466872805515403),(1225,13466573562360965169186),(1226,9335169527061367455961),(1227,122105197364106410166902818),(1228,1103485275349622938),(1229,15839338695),(1230,1933513),(1231,563016481593065532),(1232,623996742166823858302160109778),(1233,1139539913106604205),(1234,134704335896755),(1237,76473524199153047258488986),(1239,123615616849935886723506194),(1240,1089975025887764626),(1241,8929066404872709161106),(1242,15839584425),(1243,846779545692643467),(1244,1058449279075721355),(1245,68723839295536),(1246,9335174031210750746852),(1247,1058449279075852442),(1248,133603213631654),(1249,68725986951197),(1250,125359158263965),(1251,68723839295544),(1253,9187519004478308466856),(1254,136905573015644),(1255,16711876809),(1256,136904701657305),(1257,517961790601289747),(1259,16711999704),(1260,114905475416152),(1261,16712040679),(1262,127558852821209),(1263,10402127894),(1264,139104932946151),(1265,116004383023126),(1266,76473487157030168680571050),(1267,842273746773524627),(1268,1121515061384069207),(1269,139104932921525),(1270,842273747780214938),(1271,1135041812513849533),(1272,1139539913106366621),(1273,16711876777),(1274,1121529913046376658),(1275,136905506881717),(1276,134702456807590),(1277,73450582312183234219262006),(1278,15503925449),(1279,139104597278893),(1280,136904903041251),(1281,30238650351641),(1282,56630755123282),(1283,8597119597581794656396),(1284,1094477525197996179),(1285,66526963753040),(1286,1012671525831125987456742391842),(1287,12281339943),(1288,139104932790453),(1289,76473745668182069678473425),(1290,133055135768755),(1291,9335174018565091754189),(1292,1135041812513890484),(1293,9298280542513307263156),(1294,116009685147786),(1295,8375664078813198925959),(1296,68915745429561424762609803),(1297,123615100291544634567647238),(1298,68725651284021),(1299,117269494144196338226946082),(1300,122105197422654854925770786),(1301,102816485294234),(1302,1094478076094660755),(1303,139100771664029),(1304,133605831155925),(1305,96218408689799),(1306,1058449279075868826),(1307,8966176092744169758924),(1308,1139544860908757171),(1309,1044962122311000233),(1310,76472675500278829288685715),(1311,1049465169229701254),(1312,9187577560622870315190),(1313,1121529913046163637),(1314,127005338452137),(1315,103366643802282),(1316,91812442529806),(1317,16616688732437931716369072554770653190),(1318,8929066404873044705419),(1319,114912589840528),(1320,9298023808193931870364),(1321,98416425255046),(1322,8966135548799832473746),(1323,463924093771964433),(1324,127005875363990),(1325,6567734513308464062525),(1326,788210208669253766),(1327,15570673835),(1329,35738087718941),(1330,13282196221657587449894),(1331,2089335797133173826439968242941962),(1332,1876088),(1333,9150449851749722759228),(1334,517946396499173414),(1335,37783175100541702561488938),(1336,860241),(1337,7674714813513627451528),(1338,9335174031210079281335),(1339,9664061455),(1340,56630687957006),(1341,3154370582),(1342,5111711970865893093520534056108172),(1343,396364601467789343),(1344,702630267789516861),(1345,5771747343),(1346,129207784284330),(1347,562985691509047338),(1348,105557411618831),(1349,8929251051358054056050),(1350,1026919682832433320),(1351,98967590600734),(1352,103366643802285),(1353,6936818043812901617694),(1354,102816082641051),(1355,102814739316764),(1356,9335169527061367193780),(1357,864790096045736000),(1358,824256600088977543),(1359,1135037413930442924),(1360,138554170474668),(1361,6510313489),(1362,12953297049),(1363,102816283992218),(1364,127008760971398),(1365,1094503917571063974),(1366,126456722677824),(1367,1139547060603486381),(1368,842269349196808334),(1370,846779544618786955),(1371,1139547611231781052),(1372,8486321992267675230262),(1373,1058470170803527855),(1374,15504023778),(1375,127008761045127),(1376,96218610016391),(1377,788210208870621214),(1378,11745288327),(1379,1053925882802675799),(1382,1139540463399272636),(1383,1089954680358510679),(1384,129207784300717),(1386,14295900304),(1387,134702725243019),(1388,130303873360038),(1389,8633913992245572624550),(1390,65289410570967669760229521),(1391,16980123835),(1392,1139547610761617589),(1393,5906235422),(1394,16712106153),(1395,648554083757973534),(1396,1139544861781491921),(1397,1139544860908757149),(1398,486447590205251631),(1399,16980123821),(1400,1121523315976298665),(1401,11745411211),(1402,1089973376687440038),(1403,869298643206905886),(1405,270248416926547987),(1406,128104850071694),(1407,138555177124009),(1408,56630755123222),(1409,15570501721),(1410,65288709594695068021751942),(1411,11745411087),(1412,15772262570),(1413,9187582055974079889589),(1414,972865490711019543),(1415,7969808679346547925128),(1416,9335156008563756302517),(1417,75263159357832243644145800),(1418,517972787999858726),(1419,1134986279256858705),(1420,702640713217220636),(1421,1067481767030939814),(1422,79171347423262),(1423,57181517570086),(1424,11745214503),(1425,11744370703),(1427,599232499111751435999570624679),(1428,229),(1429,1135033558256771143),(1430,103916131229846),(1431,9150648035428604960935),(1432,12282093703),(1433,96217670500491),(1434,8707921672960638042284),(1435,1121523862846480534),(1436,564555066033151200969620537478),(1437,9150611980242568675448),(1438,1116991675178483832),(1439,1135040155125456982),(1440,129205234262191),(1441,37781330205429361757511722),(1442,129204361732262),(1443,1067447680156934282),(1444,8412584596256037658792),(1445,846779546229465235),(1446,70729097265498520043225259),(1447,70729281732942006387622062),(1448,129208187379883),(1449,139102986404013),(1450,623996742166819330510256767145),(1451,68725718106141),(1452,1067456478330634413),(1453,124806650757288),(1454,8412557571359201657000),(1455,68915413320611904489603206),(1456,11695686131284848214050),(1457,9150404784419448447030),(1458,123615100178952994481725446),(1459,102816283967627),(1460,68915671624569631903293594),(1461,564557181948496943650100715674),(1462,102816619511955),(1463,133603213631623),(1464,8412557571358731862166),(1465,7969817682696907849863),(1466,824254950485901447),(1467,127005875388591),(1468,8523422685585472848022),(1469,1040455771018829958),(1470,1135044011537268916),(1471,1135044011536842921),(1472,1121465033202303036),(1473,1058470166910853254),(1474,106115557187614),(1475,66526963794007),(1476,9298280542513239851177),(1477,517946396499173398),(1478,1139513522210095258),(1479,96218677321863),(1480,139103791808656),(1481,9335174032309725233340),(1482,481918149437308975),(1483,1026937277300408465),(1484,1139544861982597307),(1485,98967590600800),(1486,8633913992245572591751),(1487,102264782405655),(1488,564555065922452710034360025104),(1489,4243215040154167599151),(1491,9150620988537844391975),(1492,35738154819601),(1493,864770299735277615),(1494,40686628233247),(1495,463918595341410335),(1496,391843957598109727),(1497,6442835983),(1498,35738154885145),(1499,8412557571358731714695),(1500,117570471193471488694116358),(1502,1121465032463843357),(1504,6442835990),(1505,16624574905800796888358939),(1506,96218609991815),(1507,47282154250255),(1508,122408351372412926619615298),(1510,1067455927769473194),(1511,123315045737123898500644930),(1512,8120967241),(1514,837770148085809267),(1515,8929174477518729814162),(1516,16949685320931284596141119062757670946),(1517,846779546430816403),(1522,6899789433930282745942),(1523,56825417187140972093513867),(1524,7969817686545534189703),(1525,11745443855),(1526,129204361478283),(1527,563016481123041333),(1528,702630267856855126),(1529,20771641853318679109707977365339308066),(1532,15772287181),(1534,10133692430),(1535,702608824829468699),(1536,1135037413930631339),(1537,9298280538115260866731),(1538,136349643096144),(1539,16617053857906804222980013733877866502),(1541,626471109206313480172473950268),(1542,1646729),(1543,139103993389225),(1544,1139536062668185757),(1545,1049465169229701263),(1546,12684107832),(1547,2250768520160596942870),(1549,1121523865866567833),(1550,1121521665232412825),(1551,9335174027911678468249),(1552,1139531664621674667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082628,get4 s2082628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7222cc1bf0a01 0x149c026842108e6 0x1ccc26884cf1336 0x17f42d884af098e) (w 0x31a026c7bd0bf2 0x61c023820b0ad6 0x6fc0268bc70d56 0x98c376832b00fe)) (q (w 0x85c53183811022 0xd2c1bf43dd8f0a 0x174422685a48697 0x121c25d444d8b9a) (w 0x108426884d307c2 0x14e4226850f0ae6 0x134334868f0a9a 0xdec3768a290c1e))) (q (q (w 0xd2c1958331065a 0x1ccc0f983dd04ee 0x7c16887310f76 0x15dc3c282170bbe) (w 0xd2e5e386aa809b 0x1321eec7bd155d 0x1552026c01f0852 0xcb418184299326)) (q (w 0x11361c08383065e 0x13f422183a90cad 0x143c21583a30d0a 0x15c44ce86ab0aaa) (w 0x113413e82770ade 0x2bb429d854d07e2 0xf7402687c309ae 0x1ef43dd87ab070a)))) (q (q (q (w 0x85c3e285df0e62 0x13843dc87850f7e 0xc0c5ec404d8f82 0xe04197832d0706) (w 0x7c16887310f76 0x13e43c282170f8a 0xc5c0a0864287bb 0xadc1b486ed0626)) (q (w 0x85c00f82d10f76 0x82a226c5770f0a 0x142c47983b7008a 0x11628e81dd0ae6) (w 0x12ee28d842d0ae5 0x17e42fd856108a9 0xa742d8844d0b22 0x7c3de80450e66))) (q (q (w 0x16bc1d1444d8976 0x131c2fe85fb0ac2 0x1ef419583310dda 0x158c284857088ab) (w 0x1e143de8455089a 0x11243c2444d8976 0x61c07681748893 0x4e42248283098e)) (q (w 0x1ef402283170e66 0x12ec3c28217003e 0xa1c2dd82ce88ab 0x4e403a81c10746) (w 0x1e14076817502f6 0x7060c387bd098e 0xcac1418449062d 0x61c0bb42838f0a))))) (q (q (q (q (w 0x4e42248073098e 0x85c3de831708aa 0x16fa224c4bb0f0a 0x1cc1b8817b08c6) (w 0x61c0e087330ac6 0x112419886ed098e 0x13741c289290506 0x1aac25d844d0f86)) (q (w 0xf7413e827b04ee 0x1f0410b801f0f7a 0x1e641fb804d0f0a 0x18b2026c1cf01ee) (w 0x252c25784cf08e6 0x304437641c18aae 0x1ac1958331046a 0x138c45985450702))) (q (q (w 0x155c3c287bd0382 0x1aac21587608383 0x70413e8057133a 0x70612c87bd0aae) (w 0x10a2141c7bd07b1 0x14ec13183f10386 0xa0c3e184d715da 0xcbc198832d0dda)) (q (w 0x1cc43dd83810656 0xdc63c282170bbe 0x14ec30783f105f1 0x135c5ca828b15da) (w 0x1cc43dd84190f86 0x9ec3c282170bbe 0x92217cc37104ee 0xa0c34387c309ae)))) (q (q (q (w 0xcc419686ed0c1e 0x9ec13b82f90656 0x1f04270821706e2 0x1cc43dd87bf0382) (w 0x27840e0c5df0f0a 0x158c02287328493 0xe0413e89db0d56 0x11600f851913d6)) (q (w 0x1ccc2b1899b128d 0xfd426e89410a0e 0x11419583310dda 0x70428c89eb0492) (w 0x11600f87b90f0a 0x1320e0c9dd0bb5 0x3dc3cc81cf008a 0x147c24985da808b))) (q (q (w 0x60c0128bb8809b 0x9604c82690302 0xba207bc1d515e9 0x9a40c181bf01e6) (w 0x926076836e839f 0x112141c9390add 0xbd41bf42f9871a 0xe163d4877f06e3)) (q (w 0xa5a1eec2f50dc9 0x109c26943f18c8e 0xfde044897887eb 0xd5459d8afd1541) (w 0x1066138822f0442 0x10a60df828705c1 0x106421489df0649 0xf3c41b871b0212)))))) (q (q (q (q (q (w 0x64413983f508fa 0x11261108aa08833 0x6a2226c9790e35 0xe0417682f104fe) (w 0x113441b445586fe 0x106403f83f508fa 0x113613e88b08833 0x20dc38d808712f1)) (q (w 0x106403b83f508fa 0x8340df82608833 0x4e4079832705d2 0xe040c081830656) (w 0x14260f083b284c3 0x144e0a88b6b15e5 0x8b44db4515845a 0x15565fe82e88a5f))) (q (q (w 0x754116815116d1 0x157e28483b30d22 0x159613e808704c1 0x1c6c1e7855f00ee) (w 0xfd423e87a708fa 0x10660c88419110a 0x157e4bc8b231761 0x16661438c150649)) (q (w 0x42448f82dd0272 0x1a9c35182f50d36 0x142428a80128b37 0x288419245158d62) (w 0x93c0ed8b5d0026 0x15cc2aa820716d2 0x1ac426984210ae2 0x1454350815514ee)))) (q (q (q (w 0x22140c885158d36 0x1adc23e859b0aab 0x166c35b44198832 0x3c0ce82ea8b37) (w 0xbae5ae80110016 0x5e22d2c15516d1 0x16ee1ac8b69049a 0xbd42dfc92d0dc9)) (q (w 0x157c2df461988fa 0x186449686dd08fa 0x92c1bb455f88fa 0xe1230cc3250652) (w 0x5fc09c83250656 0xbd408482dd050e 0xe162af877f0e3a 0x60a2afc92d0ff5))) (q (q (w 0x10a4139861b80fe 0x4ca214c1b30c32 0x2dc3488a5301b6 0x2cf4558809d0136) (w 0x1342321c1870c32 0x247c04a8b65126a 0x1d1c3f087b512f2 0x1bec38d86478972)) (q (w 0x11ec3be87fb030e 0xe1437d855f08ea 0x24b2324c419030e 0x1ea43d386e908fa) (w 0x16fe23e85be8c9f 0x181e303861f0295 0x1b7c0e3808d01aa 0xb740c1817f0dd6))))) (q (q (q (q (w 0xbd4084892d1762 0x1b72046c47d0b7e 0x71e23e808d125a 0x1c742dfc10914f5) (w 0x71e18481c70efe 0x187e3be85bf0e35 0x193c3248077038e 0x1a22324c419030e)) (q (w 0x2214496865190ea 0x21d44144657900e 0x201c442847d0cae 0x195c43a86908caf) (w 0x30a32bc885100e 0xc9c02f806512c6 0x11c49183770d12 0xb9a32dc1b30362))) (q (q (w 0xc0c5f9466397fa 0xdec130466986fe 0x1be411d866911e2 0x26433182a716ba) (w 0x1bac03b88850cb6 0x196e37986df0de2 0x196c33dc139121d 0x11f432b80770dba)) (q (w 0xc9a32dc47d125a 0x1a1e1298685849e 0xc9c1bb83e91115 0x1d9c32f468f8466) (w 0x12dc04c8bd10d43 0x1dc415c4cf0966 0x1f943db847d0cae 0x196c38e86fd0e96)))) (q (q (q (w 0x1fec49686fa8cb7 0x9dc512864a909b 0x45c42f837f04f6 0x12e432b807705a2) (w 0x196c3fd86fb068e 0xf343f94657830e 0x195c3274897875a 0x61c324c6491157)) (q (w 0x258438744198832 0x1dc441d81550b32 0x21c13345998f36 0xb9442381bf04fa) (w 0xd645cd8923110a 0x22d6194832506aa 0x2a405683c30081 0x41c080860b00a6))) (q (q (w 0x14e30981810306 0x1dc054c807108d 0xc9c0d48053010e 0xf0e195834506f6) (w 0x1cd43e48117133e 0xa9c3e882a50f5a 0x22e618182ff116a 0x153403b8b2f0765)) (q (w 0xf0c3e585e91756 0x1eb439a87c9022e 0xa9c3e88597054a 0xbfc356870f116a) (w 0x173c3e9879b0606 0x22d415387d10b2e 0x1f4c3cd86ad0e1e 0xfe4123873e8767))))))) (q (q (q (q (q (q (w 0xf0e20885e90702 0xfec04180410161 0x184c34f805307e6 0xf0c1a2837b0352) (w 0x1f2408b83031172 0x104424087ad0e6a 0x22d415387d10b2e 0x1dc054832680a7)) (q (w 0x14c1bf888d0656 0x1f4c1d988b5054a 0x14e3cd870f0d5a 0x10643ea859902aa) (w 0x20ec47b40838322 0x2a63ea879b0dde 0x211c058c0990cc5 0x221419482e70222))) (q (q (w 0x15341e1895c8767 0x23dc2f585e90606 0xf0e15387d10b2e 0x1eb439a87c90766) (w 0x1f543cd86ef068e 0x4440ac873687f3 0xf0c44282e70903 0xd1c3d687350f92)) (q (w 0x2a41fc87d50dde 0x1f4c04181870e1e 0x126a041c4190f36 0x188433543c38a4a) (w 0x106606b84390296 0x29fa309c4270d45 0x25e448f80550832 0x52a34fc4d30c26)))) (q (q (q (w 0x6a431080038006 0x11c41c78bc90cbe 0x25e448f80550832 0x91c1e1810905da) (w 0x176c2ca85e909da 0x1a7c239847b0bb2 0x7f45c084b50962 0x4001414b8702)) (q (w 0x2f2432f81a90c42 0x11c2000c4b1096a 0x2482001c38f0726 0x134c3098979082a) (w 0xe541c9857c8833 0x91c176891f0002 0x17a40fe83c309da 0x17642ed85950702))) (q (q (w 0x2e0420c847308f6 0x1da000c37f0296 0x1fc0df825d04e6 0x66406a83f08297) (w 0xd541ac800084bb 0x57418483250656 0x124422084ac87e3 0xa7c0bc85d900c2)) (q (w 0x106607682a10592 0x2f0a220c1b706aa 0x4240bf81830296 0x1dc1c0827d0d46) (w 0xd64193820d0442 0xa1c0ae83090002 0xfc4220818707e2 0x12b2000c083030e))))) (q (q (q (q (w 0x49c2c4817900c2 0x2bf42eb85db1432 0x25e403f8a7700ee 0x20c4408701030e) (w 0xcac0c380830832 0x1dc53b818280c3 0x42403084198442 0xc9c041818707e2)) (q (w 0x2bfa030c0010656 0xc1c4468077045e 0x45c0f986270c9a 0xc1e39187730b8a) (w 0x11cc220c61309a5 0x1dc473889e89db 0x176416487010442 0x184351830709da))) (q (q (w 0xd141a08327041a 0x61c1f880010656 0xe0a000c0831102 0x2030c2f10502) (w 0x1d2422a400182aa 0x134423d8bcf1792 0x1bfc030842709a6 0xfc634d87110e16)) (q (w 0x60008705030e 0x1ae21a4cb610691 0x1c740c3845587ee 0x2d72000c0010efe) (w 0x49c17482070b76 0x22042ec85d7024a 0x248c2dd800a89db 0xc9c02f81788afb)))) (q (q (q (w 0x18862928b5c8b13 0x15f40d0858906b2 0x170450c80ef0bb6 0x2204153829909da) (w 0x3c0cf4589910a 0x49408885db040e 0xb9c172835506b2 0x5542c48329064a)) (q (w 0x404188851102 0x12e408486e48003 0x243c03b458982fe 0x193609c8a950c4f) (w 0x1b9434fc3471701 0xa0a2c4c589123e 0xeb4452473f8786 0x22d62928282914b))) (q (q (w 0x20c2c4c1390b11 0x11c09948b98002 0x4e448f877e9197 0x2e0245cc8b9119b) (w 0x236636e834716ae 0x404188b90e3a 0x239e11686889173 0x1822477c5ad1399)) (q (w 0x52c170490585da 0x24d616489cc9253 0x1c0449ccbc50d11 0x26403b8ab1045a) (w 0xcac193897900fe 0x2ac403b49519102 0x2e024aec07f0132 0x1da4a8c69f12a2)))))) (q (q (q (q (q (w 0xc9c117896b94f6 0xaac4a849718656 0x23be477861912a3 0x264e04780950c0d) (w 0x186415880cb0306 0x1b7c37581090612 0xc9416689cc9337 0x247c4cd89a7926a)) (q (w 0x2944194499b8d3e 0x266a4d4c22f064e 0x8b449c48ef91de 0x2ac41bb8701064e) (w 0x25e403f809900ee 0x11b2155c6190556 0x256c2ec843108e6 0x42444082ab0b5a))) (q (q (w 0x6fc28686f48557 0xb841d283ad09aa 0x35c14889d30b06 0x1be40bf81831326) (w 0x1bac08483090556 0x22e447784b90dbe 0x28a2155c0830002 0x1d62477c381144a)) (q (w 0x24e63728759868e 0xaae00080830556 0x176234fc69f0db9 0x1a7c04149939006) (w 0x1b724d6c2ab0002 0xaac4d689b78972 0x13a429d42ab8002 0x104c04a82f10fea)))) (q (q (q (w 0xb744b8813d0276 0xd0c0bf818309a2 0xa1c193820d067e 0x104e084832b064a) (w 0xe024b8c25313b5 0xa1c4d6c1831252 0x42420989a70c32 0x2482209c71d0dfa)) (q (w 0x183432f83a708f6 0x60c09e813b012a 0x12dc38e810902fe 0x1f943db84130966) (w 0x11ba209c6fd0e96 0x1dfa4d3c3a708f6 0x22e415584138826 0x189a155c0830002))) (q (q (w 0x1d644428689100e 0x189e46c813902b2 0x22e6442880711cd 0x118c0d0804316e5) (w 0x239e44285d90b82 0xb9c16681250bb1 0x73a4e4c619064a 0x22e403b86dd0132)) (q (w 0xcac1a38327041a 0x22144038650839f 0x6fc02c82688ca3 0x40417486071173) (w 0x60c0c080f3020e 0x1b7c32880770132 0x2e0425c89b70dd6 0x189c18481cf0322))))) (q (q (q (q (w 0x2c2488338839f 0x56441488e71246 0x189e44288810532 0xb9c08881591051) (w 0x64431381cf110a 0x25745ae4627839e 0x197c2ed87670a4a 0x1094211847308ea)) (q (w 0x1edc44084d1099e 0x194637e874b0fca 0x248c248833916b9 0x2214440882911ce) (w 0x273623d892a92bb 0x1dc04c87450cbe 0x12dc4ae805110ea 0x64438e86510966))) (q (q (w 0x1bf43a587e50f6e 0xaac0e786271392 0x60a000c0830002 0xfdc3b542ab8112) (w 0x189e0c387090d4e 0x2a240c1495d8322 0x19524eac70900ee 0x2544f0c42308ea)) (q (w 0x1344267813d0276 0x1e744d3817f0306 0x1ba425c87970e56 0x288638481090f52) (w 0x189e000876b0c4e 0x54456b85bb1535 0x176c2ec872d040e 0xb94092811f0222)))) (q (q (q (w 0x16ee442879f05ce 0x1cb4035852516d1 0x3bc2ed84ad0afa 0x13b42e08a191192) (w 0xa64442879f02aa 0x20c0c885bb054e 0x239a276c0010c4e 0x10944f0457d931a)) (q (w 0x134426781070202 0x15f4028887513aa 0x1c243cb872b0f3a 0x1ea40c386e90972) (w 0x272407989de8afb 0x61c384857d05ce 0x431384ed0afb 0xfdc38740018106))) (q (q (w 0x16ee35684ed8ee2 0x4244d646278002 0x26b63ea86ef068e 0x9743e7855114dd) (w 0xbb4106822f0352 0x23dc138860b05e2 0x1fc04a808f0276 0x1dc4d6818302fe)) (q (w 0x1cd43e483090b7e 0x1f5437783470f5a 0x61c387813b8212 0x43cd87710c4e) (w 0x1cdc42385128353 0x1c3c2b28077100e 0x221400087cb0f36 0x435681910352)))))))) (q (q (q (q (q (q (q (w 0x17a4298857e8a27 0x18e4514821f057e 0x6fc09e82690c16 0x9dc17488f70302) (w 0xe0407981070202 0x1f24184809914f6 0xa1c1a387ad0e6a 0x1cda10fc2a70fa2)) (q (w 0x87c03b880710ea 0x272210fc8850faa 0x221410f82e70902 0x1e6c0c386ef0e1e) (w 0x20c00085130903 0x184c4e140018352 0x20e0c181090dca 0x20c0d4c5bf0efd))) (q (q (w 0x17aa289c07714ee 0x11cc2ec859512d2 0x2c8c1704627899e 0x18e6143810912f2) (w 0x1b943bf84b90c4d 0x6340c485130c72 0x26dc551869a8c4f 0x62431386398e3a)) (q (w 0x11f435b4627831a 0x282a4d6caa3099e 0x282a4efc6fb1632 0x277c25c87fb162e) (w 0x6340c489df935a 0x2bf44c746278c4e 0x4e41928b4913c3 0x29a44bc891f00fe)))) (q (q (q (w 0x184c2684a518b8a 0x1a62528c18d14a2 0x1dfa530c6e507ee 0x298425c845588aa) (w 0x6340c4851314a2 0xf6c02745138c4e 0x62428986388c4f 0x6340c489df031a)) (q (w 0x18e655186b88a27 0x3a310c8430c41 0x119c20e4a5195ae 0x29be269818314c3) (w 0xa9c14c862116f9 0x672557c88114ff 0x176c2ec820714a2 0xb9442181250222))) (q (q (w 0x22044428aaf05ce 0x2a32528c0010a26 0x21c03b884310f6 0x29444ef4aaf80fe) (w 0x2946000818d0312 0x2ace000818d0b76 0x29fa564c8b516b9 0x22a43e74a7f8f96)) (q (w 0xcac18d83cd0bd2 0x1f342718387075a 0xba40df884316f2 0x1f4c2cb818301e6) (w 0xa643e58aaf14fe 0x1c3c15387d10faa 0x1f2c55786629153 0x44439b8845069a))))) (q (q (q (q (w 0x2acc454888505ce 0x63452886ad0e1e 0x21c44f40018002 0x8341108077010f) (w 0x21e1068086913f 0xc1a528c07f13c1 0x2e044bc83450682 0xd06290850a860f)) (q (w 0x21c03b8a51060d 0x227c44082a10e02 0x176422f8918810f 0x21e2578087131a) (w 0x1fc4f08a7700ed 0x2204150870112f2 0xc1e35181090832 0xb242ec84931389))) (q (q (w 0x2bf45be489f9102 0x186c440889f0e02 0x10641838a7b00ee 0x21c25786a30212) (w 0xc9c257895d0c72 0x40c8816f02d6 0xc1e2578aa2810f 0xbd416e44198002)) (q (w 0x1ea43bf87fb0212 0x21c20c859a8c73 0x266c1508950810f 0x1daa20cc1871442) (w 0x12bc0c384191272 0x106600080870942 0x128420c84130f51 0x104e0008087030e)))) (q (q (q (w 0x1a440218ac50265 0xa84163829f149a 0x10a42af84730c86 0x193c25083850df6) (w 0x42098087030e 0x1066084896b0212 0xc24046838500ed 0x10643be408d8c9e)) (q (w 0x61c2098639011a 0x1c72043c287010e 0x1a7a209c70907e2 0x42578413030e) (w 0x21c38287090e3a 0x10665c3871a8827 0x425780870826 0x5bc0b58324810f))) (q (q (w 0x176423989308827 0x6dc19288e30853 0x21c20984a10c32 0x11d4323459b8002) (w 0x1df408489a70abe 0x1da046c08d0df6 0x2343fd8385038e 0x21c209859b0c9e)) (q (w 0x22642f5408d8002 0x1c6438e87090d3e 0xcac4718591011a 0x128430c8325036e) (w 0x12bc0438413093a 0x117c2e040878002 0x40438429011b 0x10a623e83f4870b)))))) (q (q (q (q (q (w 0x201c29780130d22 0x157e13e82608a5f 0x166e23e85650d6d 0x61c04383f50aa9) (w 0x11f42cd87a68aab 0x61c29780770aaa 0xe14000808702de 0x15f2297c087054a)) (q (w 0x19440c88087039e 0x14bc04384a1095e 0x19240c845558002 0x22aa297c5550a5e) (w 0x104c0c884a11392 0x14be04380010a5e 0x14bc25783850831 0x73c32b43858002))) (q (q (w 0x1c241c284130322 0x4043852f0e3a 0x175c4408620810f 0x6240c6808d13be) (w 0x73e04385130002 0x277c41c85f30bb1 0xb9c1728325024a 0x144c2508843039e)) (q (w 0x40438189031a 0x73e15586ac810f 0x21c3878109030e 0x1c3c09d879a870b) (w 0x211a1c2c385010e 0xba4193807703c2 0x4940b7816b0aca 0x12042ec81910d5a)))) (q (q (q (w 0xe143b882a5011a 0x4043879b0e1e 0x21c2cc80a882df 0x61c0b580528153) (w 0x14c25083f880a7 0x1f540b787d30152 0x14e00080870e1e 0x12841d9813b0ee1)) (q (w 0x1c3c3cd80530826 0x16ea000c001010e 0x13b2029c6ad1152 0x1ab404480530cc6) (w 0x21c3878001031a 0x14e29285728003 0x281a043c22104e1 0x59c36240a987aa))) (q (q (w 0x3f435e413b9142 0x8a4542416781f2 0x9a413d81d282d7 0x16c02c8baf04ca) (w 0x60432f86070c6a 0x134c25884b5084a 0x2640838101099e 0x116c2e0416f94f6)) (q (w 0xe1628c81f90bb6 0x1f6a1d9c0fb14f5 0x157403d4413801e 0x34075823702f2) (w 0x7d42fe82b1049e 0x21bc06f813280f7 0x176431685b50562 0x19b220cca11008e))))) (q (q (q (q (w 0x10643804481888e 0x2e6a276c5d51422 0x99a289c35b06ae 0x155c3f9452f8392) (w 0x15f61ad8b588aab 0x16661ab80350bf1 0xc922cdc5950b9d 0x554361807b80f6)) (q (w 0x64451784c506ba 0x27fc25083268b77 0x24422eac35b049e 0xf32310c1b7049e) (w 0x18e60e48635875a 0x15842b1880309d9 0x190e27a8001030e 0x130427688731005))) (q (q (w 0x2adc4a5835b093a 0x12439080c28c8f 0xc9c2578833049a 0x6e4324c35b0bfa) (w 0x7a40f8820a8c9f 0x174c1f3800909ba 0x200c41985f7095a 0x4ac47288810e02)) (q (w 0x29432784ed0926 0x24006815701ce 0x190c57086470562 0x39e00085bb030e) (w 0x264a095cb4d0645 0x13d409585f10ac2 0x15ac06141f18afa 0x232c2ed882f005e)))) (q (q (q (w 0x16d40788803008e 0x2d1c36185fb0826 0xc9442284a102ae 0x15742be84f50646) (w 0x190c2f889928c87 0x61c27a81f10aba 0x193e07380010b76 0x19462fe84a10649)) (q (w 0x17d62d485f51295 0x2a2a32bc5250add 0x16fc24d469f8fbe 0x19441ad87218cae) (w 0x1dc073864f15c2 0xd6c4df40e78002 0x1f6e2df876a8c9f 0x39c3b883c514f5))) (q (q (w 0x17541d540e780ee 0xd6c310482f8b52 0x1922417c82f0756 0x55c05283ab0e26) (w 0x191c1588009001a 0x191e0c3882f15c2 0x8aa324c57d0755 0xd6c1d5482f8a1e)) (q (w 0x191c3248651108f 0x42dd80e70e1e 0x16ee1ad868481cf 0x2d4a323c35b0426) (w 0x307c32b468586b6 0x2266250868490e7 0xab4508489f8c8e 0xbd435142ad8d86))))))) (q (q (q (q (q (q (w 0x150411b48a18d6e 0x13942dd84ad00d6 0x5542fd83250bfa 0x22a651784c506ba) (w 0x133a455c61f00ed 0x17ea461c5cf1186 0x166e23e84a10b36 0x13962fd84e50959)) (q (w 0x124465c42d0185 0x17c03284e51066 0x238e193823700d6 0x166e09582f50b36) (w 0x1c14472c1390301 0x166c382809911c6 0x1a822cdc0770256 0x134c26784230966))) (q (q (w 0x138449d858c8d43 0x1a82471c5270a3a 0x20ac372491197a2 0x1dcc391876d0e0a) (w 0x11f42cd832b06e2 0x13d42b185571156 0x2592415c8a900ee 0x1dc415861f08fa)) (q (w 0x22ac3ed87089157 0x16fc3b847db80ee 0x1f6c48cc70f1157 0x407388a90322) (w 0x150446b40e780ee 0x17f446484ad00d6 0xd740aa85fb03ea 0x4aa2a0ca2f098a)))) (q (q (q (w 0x21cc44f855716ba 0xa6443987008fb7 0x1f6e44087da91af 0x494174820705d5) (w 0xd5c2f885d90bae 0x1f6e44087db06b6 0x2d74088822714a5 0x176c02485290266)) (q (w 0x3c444088030746 0x1284260845f064e 0x19462fe85f90ca2 0x24ee57088850a82) (w 0xb924a8c3e90a91 0x2c007895d833a 0xd6c32b8b5d1327 0x22043ed8ae11276))) (q (q (w 0x4445db47db910a 0x235c422499b9102 0x2214440899b0e6e 0x6dc2b18650937f) (w 0x642328c885137e 0x39c44285410fb6 0x16ec54c47db8002 0x20fc1928701054e)) (q (w 0x6aa4e4c35b137f 0xba414c870103b6 0x5fc33849e185ce 0x1a144f080f30222) (w 0x221409c84a102b2 0x232c41949e1907e 0x1ac272805f00ca 0x11c2ab823700bf))))) (q (q (q (q (w 0xa6454c89bf0b76 0x27841938325054e 0x29ec33845bb907e 0xc74173893701e6) (w 0x2c0438a431d82b2 0x2a3c23e81dd1197 0xb9c07980b10e36 0x24424f0c2a71382)) (q (w 0x1ce43d786f3079e 0xbac59e809909ce 0x18d42aa42eb951e 0x15ca1e7c7f70fda) (w 0xf3e1e7847d12c6 0x1c6438a86350e2d 0x1fdc44b87ec89cf 0x81c1e7856e8de7))) (q (q (w 0xba40df82eb03ba 0x215a175c35706b6 0xf3e5478b5d0132 0x1c5439cc47d1601) (w 0x13745bd8a7b0e36 0x19c42ab89508f5f 0x4441e787af14f6 0xd6c18d82eb01e6)) (q (w 0xf3e442800106ae 0x2a3c11981dd09cd 0xca40df80b10ce2 0x27841e782e5126e) (w 0x16ec1ad8357063a 0x221400088a900ee 0x43ed88a90322 0x22644df431d81ce)))) (q (q (q (w 0xc9a1e7c1b70362 0x1cdc422815900be 0x1f2c5cd80471246 0xb9c08f82ce80bf) (w 0xf3c02f829906fa 0x245c3e7405f910a 0x1f3427183ad079a 0x1f2c1748b79037e)) (q (w 0x3cc53d411f8fa2 0xc6c1bec11f059f 0x2c439b82a7079f 0x17c1ad85131246) (w 0x1dc442831d0e1e 0x1f6c454819101ce 0x11f4461405f8002 0xc760d889c881cf))) (q (q (w 0x2662273c46310dd 0x104c194451386aa 0xb5c13347af8e02 0x1aac16bc27d111a) (w 0x17c3cc876f0e1a 0x18623edc07714ee 0xd1c5de48578e02 0x225e3cc86ed0f8e)) (q (w 0x244602f87db030e 0xb5a4a8c65d1451 0x1dbc38686ab14ee 0x108c32a49998f32) (w 0x272647b86ec937f 0x27863cc87c71062 0x17c4888999030e 0x1ec193491180ee)))))) (q (q (q (q (q (w 0x227c399407b86ba 0x26663de82ad10e6 0x182407f813d0301 0x264095828705ba) (w 0xcfc1bf4a0780ee 0x1cc43b78557140e 0xe0c13b87bb0f56 0x84c39981f300ee)) (q (w 0xc9a503c7bd113e 0x3fc2508051046e 0xa1c16482dd0bf6 0x84c30485570256) (w 0x9dc503827b056e 0x1eec3d5889f0706 0x1dc3b787310f7a 0x12dc259865e940f))) (q (q (w 0x1bb460a8a069443 0x281e3cc88310e1a 0x281a517c33f0c1d 0x24443ed81871332) (w 0x157c38647db80be 0x17c3cc86ab0116 0x1f1a488c0770fb6 0x1bb43cc8a518eb2)) (q (w 0x17c3dc8999030e 0x29241744a7f9222 0xd1c25c85c89493 0x9822e4c7c50f8e) (w 0x108c32e42618132 0x1344243848b1517 0x1eac19f8a29099e 0x2abe03b87310f76)))) (q (q (q (w 0x122c21182ff12a1 0x133c268837f090e 0x1dc39887bb0f56 0x81c16782e88917) (w 0x2abc24549518ae6 0x1c340c386ed04c2 0x5840c0448b80ee 0x4ca557c3810132)) (q (w 0x139c02388c1059e 0xd40958733054e 0x1dc2fe85fb0aae 0x2ace1ef841a9183) (w 0x108405e80bb00da 0x564331831b12a2 0x1ccc49188851046 0x12bc44f88c106ae))) (q (q (w 0x1c3404c85c90916 0x1f1448881870dda 0x1f6c3de87b90f32 0x17e53f805f00ee) (w 0x2f610681bf04d1 0x2ea2245c87705d1 0x25e43b446638666 0x1a8c331877e8fb7)) (q (w 0x11453b87db0b7e 0x1f6e53b89788cc7 0x29dc3ed861314dd 0x21dc3ed877090ef) (w 0x99a43bc0450fb7 0xcb403082650482 0x109c13e838109a6 0x1c1437f87110d36))))) (q (q (q (q (w 0x21dc383811714ee 0x21dc387805f00ee 0x1b9a120c05f00ee 0x2e023acc7950eb2) (w 0x230638e8877936e 0x1dfa488c85d0b7e 0x1d663ac89111272 0x24463b485bf0e0d)) (q (w 0x16fc53fc0d90755 0x2b4e09f81809597 0x1c1456bc4370dc9 0x1dc3ac89111596) (w 0x90403b8919030e 0x288248cc05f008a 0x2b5c3b44af98c1e 0xdc256bc0450b7e))) (q (q (w 0x1c6c38287070662 0x9040c38ad70dba 0x90602f80771232 0x1dac48cc10913a9) (w 0x17c02282410e12 0x60c0798a488483 0x109c53780449493 0x17c03b86a50116)) (q (w 0x197a56bc05f0e0e 0x108c3a286a108ea 0x1d44537813d084a 0x2643c487830e4e) (w 0x2882350c0770e0e 0x1d9c26984cf084a 0x61c35086e68ea3 0x2b5e02f804515ae)))) (q (q (q (w 0x24cc5c9836b0e01 0x284429185250a32 0x2c9644085db0bb2 0xe041998b1714dd) (w 0x301c0c04b2f94ee 0x12c425a8107084a 0xccc5c0818314de 0x1a7435786b91677)) (q (w 0x2cbc13e8b478d52 0x2cec37e4b2f94ee 0x4fc37586f10dbe 0x61c59dc0990302) (w 0x2922597c077165e 0xda43804b4d94ee 0x14942e985fb13fe 0x49424982e71722))) (q (q (w 0x22040c884c5164a 0x1141208ad7165e 0x26452445d380be 0x6fc44d86f6964b) (w 0x6041748057027e 0x60c53780f30842 0x174c0c3809900ee 0x17c0228077165e)) (q (w 0x1c722e9cad70482 0x2b9e5738b2f9376 0x2b9c0c3885d1181 0x2d4e1b58b5295cf) (w 0x2b5c2e98a7f15cd 0x9f452445d380ee 0x1bba573c6ad15af 0x264573818715a6))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c120807715cf 0x174c387805f0ba6 0x2d5e1fa86a48ba7 0x2d6623e80990ea1) (w 0x2d5c0c387510dcd 0x1e0c3c4847d0132 0x2d5e02287930e4e 0x230a5b0c42714dd)) (q (w 0x289a5b5c32b06f6 0x41c17f81811772 0x2dac5b9ca7b06fe 0x11f412f86b916d7) (w 0x1aa434e86af0d6e 0x29dc5a6827d04f6 0x9042e98b57008a 0x992354c05f00ee))) (q (q (w 0xe0404c8181061e 0xdec07386fa861f 0x2d36195885d0662 0x2dca5bccad30df5) (w 0x4fc37586f10dbe 0x13ac2e54b918302 0x2e445bc44ef89de 0x61c1878b4d0132)) (q (w 0x11403b8b570d52 0x1e1a354c5d300be 0x17c03b86a915ce 0x10a434d42418482) (w 0x1142e982410e36 0x298c36e442980be 0x9043838429030e 0x28341bf442980be)))) (q (q (q (w 0x134c26784251442 0x1c44198847d0d53 0x1b7438d86ff0e16 0x9f413d869b030e) (w 0x1dc383842904ee 0x9042e9805f008a 0x176a120c2410e1e 0xb9449b81250e3e)) (q (w 0x2d84353412585ce 0x2b4c37444298f36 0x1dc5448429030e 0x17c1208781008a) (w 0x293a02fc2410e12 0x155c2a48057133a 0xbfc196837e8483 0x1c6c1b887048853))) (q (q (w 0xba405e832686e3 0x2f60c080f30272 0x1de426785570955 0x15f420944ab906e) (w 0x1884380457d8646 0x7d42fe883f0afa 0x174e28985d88afb 0x5c42ec840b1005)) (q (w 0x3b41aa851302ea 0x67c02180be8817 0x1cc1938a2d044e 0x251450c451386b2) (w 0x14640fc85db0926 0x283611383268c43 0x5445f24ae786b6 0x2d5e0398176969b))))) (q (q (q (q (w 0x4d4096845d10dd 0x10c088893708bb 0x3c5ae8b8c96c3 0x2cc41e4800a96f3) (w 0x2e464f680431246 0x2e4e153888f0651 0x12fc4e283d505dd 0xd64193824d02ee)) (q (w 0x22040aa840b0016 0x1c944bc8822974b 0x2ede44088b49757 0x17c5d28bbb8362) (w 0xc9c1268170977b 0x2eec008424d86b2 0x2eac075840b049a 0x1dc44081550132))) (q (q (w 0x2efe1ac8a0c9757 0x102c5df8bbb001d 0x17c4408bbd1756 0x25e43514bab82aa) (w 0x2f0e23e83f5177b 0x2645e185bf0ef9 0x1dbc22687c49787 0x1dc5d58bc30d56)) (q (w 0x1314361807a9757 0x1ee5d581551152 0x5dc4e283d50191 0x10c005835900e6) (w 0x1c925d5c88102aa 0x9345df80eb0b7e 0x22040aa8bab0f5e 0x2f2e440840a9787)))) (q (q (q (w 0x6c44bc88810e7d 0x55404c8bcb1786 0x2efc07581ac8e7f 0x102c3998bab049a) (w 0x1cfc5dd888102aa 0x3ac51e473f80ee 0x1cfe39f84c50a82 0xc427088f30191)) (q (w 0x144c4aa83a30086 0x8a424e84c31026 0x5dc07780eb0562 0x9345df8325064e) (w 0x5540dc835900e6 0x23ce4c68b0e8a27 0x10c24a81150261 0x12bc25f88f30092))) (q (q (w 0x3b41928175053e 0x5ba479c15506aa 0x1c8c3b6877f106e 0x1dc18485bf0ee6) (w 0x255639f88a902ba 0x4d407788870929 0xa1c16e80f3025a 0x1ccc0238c15064a)) (q (w 0x144c4aa876f1062 0x1cfc454815511e6 0x4a03dc05f00f6 0x2d745df873f95ae) (w 0x29a40aa8077174a 0x2bfa479c8850b8a 0x98413e80131372 0x221404c88f31246)))))) (q (q (q (q (q (w 0x2b22479c0770162 0x171453488f306b2 0x1aaa479c0770162 0x1504479455f8abe) (w 0x4a405f48f3910a 0x9345df88e7014a 0x29a45c88b5d00e6 0x149450d424d8b8a)) (q (w 0xa9c193888f11ce 0x12b24aac0470162 0xf544e28a7d17ae 0x1bc05f80c900ce) (w 0x22142a089ed0356 0x5545c880b1054e 0x11c0d885c514d2 0x1504479824d12aa))) (q (q (w 0x27b403b88850162 0x11f428a48f382aa 0x2214524827d0d6e 0x2642af80770132) (w 0x17c03d88f300ee 0x2e445df81ac8a2b 0x22144f687e3167a 0x64c337816e8abf)) (q (w 0x6e45df8b910ca6 0x2214168815d0612 0x286e5948b5c92ab 0x157c23e80b112aa) (w 0x2e445df88288abf 0x22144f687e70e9a 0x1084537455f8abe 0x1da4aac0c90fcf)))) (q (q (q (w 0x157e45481550abe 0x64c337847d02dd 0xc2444786910ca6 0x223c4144a3d85a2) (w 0x28f60ae8327147a 0x1a444aac06f12a9 0x64c33786689593 0x26456489550ca6)) (q (w 0x3bc53e419384ee 0x10ac21689c50746 0x64c414806f0192 0x221451e832b0702) (w 0x6c40da80471246 0x5544f680770abe 0x24745f941939152 0x11c5248277111e))) (q (q (w 0x208c5df800f03e6 0x27b404c88851722 0x1cc43de87bb0f56 0x14540c987c50f8e) (w 0x55403d88f31152 0x15f203dc07700be 0x26413241938d86 0x2c0088ba08a2b)) (q (w 0x15f633d80768abf 0x1452329c27d1779 0x194c1e08327041a 0x145603b80990afa) (w 0x145435582d70edd 0x233216bc0770132 0x193228ac4a10326 0x7c218fc515063e))))) (q (q (q (q (w 0x7d42fe82b10c86 0x6cc0ab84a1119a 0xdda28ac589063e 0x6cc0d8851510e6) (w 0xb5c03d8589063e 0x16fc49c431f9102 0xc9419c87008a2b 0x1dfc0c984bd055a)) (q (w 0x1d420c9c8810b7e 0x1b943bf841908e6 0x25e43b987230eda 0x64e0c983250132) (w 0x10661ab835b0f5d 0xac22c4c9790efd 0x4b406f83c312ea 0x13b6276849110de))) (q (q (w 0xf0c32b88cf03e1 0x1064023897909da 0x64c2c4835706b6 0x17c440831f0a2a) (w 0xb5c03d80770132 0x64c4cc88968327 0xb24380419380f6 0xb5e2df807683e3)) (q (w 0x20dc13e8aaf099d 0x1dc16b86e50d46 0x71c4158964863f 0xc7c16b88370efa) (w 0x71e0c9807b00ee 0x64c0e38a0713c1 0xac22e419380f6 0x71e088893705d2)))) (q (q (q (w 0x4c16bc3471751 0x2bfc42b40138d12 0xa6444082270d1e 0x26447283270162) (w 0x4c414431f80ee 0x267452785708027 0x94c128806d0787 0x4c18f83770636)) (q (w 0x239405882990142 0x1cfa009c0770132 0x26446b888515ce 0x4c44080770162) (w 0x221403b809911ca 0x17c03d8193038e 0x3c023888e8027 0x15c2036c881044e))) (q (q (w 0xddc12980a18fce 0x22140d0806d064e 0x71c47280b10532 0x1a1c46b431f8132) (w 0x1dc05888811276 0x1174439841888bb 0x220400988e5063e 0x1ec03b809900be)) (q (w 0x2a2c47740138326 0xd1c23d847514de 0x1bec3fd884d0972 0x196c3da87e10e8e) (w 0x4c03b809913be 0x26b218fc07b0326 0x8dc03584e5095e 0xa9c1938a990aae))))))) (q (q (q (q (q (q (w 0x1dc0588299063a 0xb3e16782ea88bb 0x1dc05882a708ba 0xbac16785ba85d7) (w 0xc7c03b80b1054e 0x64c03d80130afa 0x2b9c43987328027 0x564058829914a2)) (q (w 0x1ef444281c71046 0x1a145b842cf8dda 0x55c41181111246 0xbae3de84a102b2) (w 0xb8c35484730269 0x1eec3d5856b0416 0x4da18fc1f30e62 0xc7c2fb899509ce))) (q (q (w 0x223c41983270656 0x1ccc4a88047085a 0x208c153829915ce 0x1ef444281c70162) (w 0x9f4355827705d6 0x1bb416787c504c2 0x4c37682cf0b92 0x1dc02f807b0326)) (q (w 0x12458585d88027 0x17ea03dcb131006 0x16dc1b4807b0992 0x30401781148327) (w 0x2c08a4261826a 0xe8c0248529026a 0x200c2ed85d90b6a 0xbae1b58b56859f)))) (q (q (q (w 0x200c18fc9cf0745 0x13962df877488bb 0x200c02483d504c1 0xce2130c4c3138a) (w 0x1cc130817301de 0x271405485da84c3 0x29443881731006 0x984004800d01d6)) (q (w 0x29603b84e500e6 0x2a60bb824902e5 0xdbc0ba80ef08b9 0x926054807500f6) (w 0x92426184bf08b9 0x198c272857d014a 0x4c022807700be 0xb3c2b08720814b))) (q (q (w 0x1314175882d0326 0x1d440181368493 0x3ac0088173008e 0xbac41681930492) (w 0x2943ed857d098a 0x4c022807700be 0x3bc0278136814b 0x2204401845d0736)) (q (w 0x220440189f30493 0xb3e071880c84c3 0x117412480ef17d1 0x98449188811006) (w 0x14a438089328493 0x5d2130c881009a 0x9841d180ef08be 0x200c1b785db0bb2))))) (q (q (q (q (w 0x5ca175c88100f6 0x4b21eac4bf01de 0xb8c09a445f81da 0xe8c02683db1266) (w 0x200c2ed85d90b6a 0x159c2fe43db9102 0x1d6a25fc36b0992 0x28442ed85d904c2)) (q (w 0x2bd2130c8811006 0x13962ed862d040e 0x176076836900b9 0x2bd4007800b0339) (w 0x139e440862d09ca 0x25d2276c7011325 0xb9c17482b3040e 0x6ac03881730246))) (q (q (w 0x220427384ed1246 0x81409640718992 0x3ac087801105d2 0xf6457a407180e2) (w 0x6c41b584bf07b6 0x1a92091c881036e 0x2641958ba9168e 0x1e40bb41ab80ee)) (q (w 0x1dc124867b0986 0x2cc405f41ab8356 0x54c0a781ad0086 0xf5419c43d980e6) (w 0x6ac039888107b2 0x2c015845e8357 0xf66088892305d2 0x53c22fc1a112b9)))) (q (q (q (w 0x101c2b844c982a6 0x92426180a9081a 0x22040d583d90992 0x1d426180a88493) (w 0xf64264824905d6 0x1c2054c8810356 0x64c02e40719102 0x9841ec84c900e2)) (q (w 0x17626288810246 0x11402f80a50152 0x1d6403b40718026 0x2b4c37240a5808a) (w 0x2644888acb0153 0x4c0228077014a 0xb5c37340a580e2 0x1a62091c7950d4a))) (q (q (w 0x48c42e8ba915a6 0x2bd2091c07714ee 0x176c2ec871f0b56 0x22040db83390922) (w 0x1ca449a89328327 0x64c14185250a32 0x22043ca86e70972 0x48e03b81231676)) (q (w 0x276c4a681ed15e9 0x6dc0d88563133a 0xb341b641ab9102 0x13042b085fd0bee) (w 0x48c0d5c1ab04c2 0x17c03880a5038e 0x1da2038c013008a 0x26ec0d440a58b7e)))))) (q (q (q (q (q (w 0x1df412f877e8247 0x16fc3b987230eda 0x1dc052812304f6 0x12bc0574123808a) (w 0xcac40884aa815f 0x2daa0d4c0990702 0x20dc3be81a90132 0x16fc3b987230eda)) (q (w 0x48c0228077014a 0x48e5118bce814b 0x11f4168892d02dd 0xd2416185ce82df) (w 0x1e0c3938b5906f6 0x9ec13b847d0f12 0xba445c860a8353 0x60c07981070202))) (q (q (w 0x26417f8a290302 0x5bc59281a906fe 0x1c9c3c187890f26 0x6a6187807682df) (w 0x84c2aa88a30049 0xcb41998a270ff6 0x1f843f187b50656 0x2892012c0770e8e)) (q (w 0x109432581810246 0x29ec537837f020e 0x2643a387e10f6a 0xadc2b187008247) (w 0x192c245857105ce 0x29bc1bf80f30842 0x9409187fb14f6 0x2643f182d1022e)))) (q (q (q (w 0x6a403b827b04ee 0x24a012c07702de 0x1144336409381aa 0x29bc26785cf0846) (w 0x1edc3f28bd108fa 0xcc4199837b1186 0x35604c847d0656 0x2dcc1c78391083d)) (q (w 0x13bc1438313032e 0x11f453d80f305ce 0x940d480d50132 0x11403880a502de) (w 0x60a009c0770026 0x1da012c099017a 0x1c600987b91156 0x6c439b806d06f9))) (q (q (w 0x2c41268b91054e 0x1f2c0aa85410816 0x29603b88850f72 0xa9c3288ae7079d) (w 0x1cdc0ac80b1043e 0x1ab405286ef16c2 0x1dc44287b90aca 0x4c3e9805f00e2)) (q (w 0x211449b819e80e3 0x18bc0e940a58646 0x10441348baf144e 0x181c3ea805900b6) (w 0x1cd43e4815d1152 0x2642e283090f5a 0x1cda05ec07704f6 0x71c153831b023e))))) (q (q (q (q (w 0x227c44280b1004a 0x2c9409c80bd07f2 0x41c08087710302 0x26453d80f3078a) (w 0x1c43e5807700be 0x154a012c0130f72 0xae451285e9172a 0x2ee43418609057e)) (q (w 0x9ec083837f0302 0x2c9453d833304ee 0x1eb439a87c90faa 0x10a430440718132) (w 0x9ec08381811772 0x1f4c5928a7b04ee 0x2643d687350f92 0x1740e381aa8163))) (q (q (w 0x1e1c45580710162 0x1dc00987b9004a 0x64c141401380be 0x9a2012c1e70a32) (w 0x17610b8b95141e 0xbc417681030421 0x2c628c81c080e3 0x143c29989270ae5)) (q (w 0xeb428082630a06 0x23e438b87150392 0x12a42a540bd8e26 0x140c10684d5064e) (w 0x1c540e483ad04c6 0x1c5205ec0bd0072 0x1c5c26e86390162 0x4b206ac7190e1a)))) (q (q (q (w 0x3ac06f8011008e 0xc9419382b10452 0x1b72081c1550816 0x2f406a810310be) (w 0xfc438687050e26 0x1c3438387050e3a 0x2f602f80130e06 0x1c1406ac8b10e35)) (q (w 0x1c205ec013017a 0xa1c17082db0216 0x1c6131820d0646 0x7d42fe82b10c91) (w 0x8da08fc4a102ae 0x2adc2ea8c1f001e 0x48e41f82ad0b52 0x137415880091551))) (q (q (w 0x47c19283270246 0x1c540df883f055a 0x1c3403880d50392 0x1c638b87110e16) (w 0xab408f864f0755 0x1c1441f807101aa 0x2f438380130e06 0x1b453b40718026)) (q (w 0x6fc17481110ce2 0xc9c106826304ca 0xa6442f86dd02aa 0x1b6442871d014a) (w 0x2e444358aa90e29 0x165c0df8a770afe 0x1c6426e826304ca 0xc9c14382a7041a)))))))) (q (q (q (q (q (q (w 0x1b743898155064a 0x1b438d847d125a 0x2d7205ec71d0e1a 0xa94114819f1246) (w 0x26e40aa8325064e 0x11f449686dd017a 0x1c34389871d0e36 0x227c1d5406d80da)) (q (w 0xd0c57c40bd907e 0x133c5e882ff0606 0x22a436e88c30702 0x1c3405e871b08fa) (w 0x2f6388870b0dfe 0xb9c088810f0ce1 0x35640582a70466 0x1b208fc5991531))) (q (q (w 0x17c0098703017a 0x1b600980710e0e 0x15cc2b78491104d 0x1404547850f0672) (w 0x13840e483ad1486 0x1c638988f90e2a 0x137431c89cb0e29 0x1a6c57f80710e32)) (q (w 0x1c6382871704fa 0x6dc28989b70999 0x143c2b98aa10842 0x1c6c17a847d0ba2) (w 0x9f434d871d00e2 0x1c6a038c7050e1a 0x1c453f80d90b36 0x1c3413e869b0e26)))) (q (q (q (w 0x143c4c18282817b 0x1c540e483ad0a02 0x2362091c7130072 0x1c1438981230206) (w 0x15644ab41038e3a 0x17c08187028247 0x2762081c0130e1a 0x143c2888573179e)) (q (w 0xe42e8860f0e2a 0x23c42e787190b42 0x1c2c37f827b04ee 0x1c6c23e871d0e22) (w 0x5be38d82f50073 0x2f4382870d0206 0x4c381827d0d36 0x10b4566410380be))) (q (q (w 0x2f408180570aae 0x9f438387130d36 0x17c009870300da 0x40e0e48b1e817b) (w 0x65e17a847d0ba1 0x140a073c2f501cd 0x21ac4f441a9875a 0xe1419c87150922)) (q (w 0x221405282a716ba 0x6ae389870d15fe 0x15ba0e0c37b17e5 0x1c64287880b1802) (w 0x11f40e088f10ba2 0x9ec13b81ab0e36 0x1c4438586ff0e1a 0x6ae38e827d0d36))))) (q (q (q (q (w 0x234464899111cd 0x200c44285d9014a 0x1c6c0e08038811b 0x6ac06a8123011a) (w 0x1c44389869b0e3a 0x1c3438386ff0e16 0x23613d827d04ee 0x4c20d5c1c111e1)) (q (w 0x200c22e85d908c6 0x1c0c046806c838f 0x2102046c0bd0026 0x248c0238671111e) (w 0x1c4c09582a516ba 0x3542ab811e83a7 0x1a6c53f80d903a6 0x2f4046827d0e0e))) (q (q (w 0x1b402f80130e06 0xd641aa8a8e80db 0x200c4f988c1011b 0x1a6c09187130656) (w 0x17c381807104fa 0x1c40b783c10026 0x1c3438387050782 0x1b402f80130e06)) (q (w 0x2f63fe817280e3 0x1bea06ac3550e65 0x3bc09b411f87ba 0x211c1b8416f8746) (w 0x65a0e9c32b0026 0x84623e84cd14e2 0x1b400981d30e0d 0xd6443b407180e2)))) (q (q (q (w 0xb920e9c71d0656 0x2edc1418b5d0e3e 0x1b400981d31336 0x1c6a0e9c0711102) (w 0x6ac38c421f8cb6 0x22140aa86711726 0x87c0468923008e 0x9dc13e827b0d36)) (q (w 0x1c7438d847d0782 0x1c3437f870b0e22 0x17c009870303a6 0x1aa2038c07100da) (w 0x1c6c23e838104ee 0x2a3c36e81f30756 0x1c3437f870b0e22 0xd6c1ae83570656))) (q (q (w 0x1b4009870300e2 0x11ba036c0130e0e 0x42c0118501105e 0xbc417686090c02) (w 0x14bc1318817042a 0x2bec388870b0dfe 0x522038c3330392 0xa3c463858301ae)) (q (w 0x18ac30e871909b2 0x1c5438b86090c06 0x85410b82f105da 0x2d0c40b8071041a) (w 0xccc38287110dfe 0x12bc077817a80e3 0x1a6c5c0833900e6 0x11411d807104fa)))))) (q (q (w 0x1c7419987130612 0x40c38a407182ba 0x1c4c141850f0a32 0x114038810b8e0a) (w 0x9540bb40718612 0x15bc55084af0272 0x143c1088217062e 0x205c01c81970e2e)) (w 0x114038871b05ea 0x1c7419987050612 0xe3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,864786796234940447),(14,79792682979110599140712462),(15,12483739734),(18,5111783784083663702024201165807761),(25,127008760971407),(26,134702725259445),(28,41875712486667693736015678868080156702),(34,12886425686),(37,954875282531164297),(38,136904701452441),(41,16711811241),(43,16980467920),(46,6751990249127133175822),(47,105564794527897),(48,35737819226129),(49,842270998598623371),(54,7084333434758779904058),(56,2810155263113203492255096546190959083954495518),(59,1425454),(61,616563055862924232340240801937),(65,450657327720068687115019608078),(67,102816082665614),(70,851283145185796126),(73,1002751380978961247444312219663),(80,1062902844212109326),(81,1099011912359174291),(82,846779546565230738),(84,6715317436811363737614),(87,139103992979549),(88,16711999714),(92,941344690694856838),(94,564566249851307184059699069068),(106,6973711527561804357718),(108,16979959838),(114,136355281420461),(115,76471494611385897156354103),(123,8929061901823508865193),(124,100065758928919),(127,117570471175457090184601610),(129,468430991934283823),(133,76171513934020041383469086),(134,100065759379479),(143,9150404801458388541468),(145,15772262545),(146,9187302805307378639001),(149,8633923006042299809964),(157,1116992773347090489),(165,3288653839),(173,125359158403280),(178,1115162498626862568999740453831568170053509146),(179,819738700904062999),(181,129207784399021),(183,564565947435564985299873505416),(201,616550361367023509587270705286),(203,4464580493531110973495),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,8966153550553756844200),(211,788212957716758614),(212,56631426211878),(214,95117554827398),(215,99515601338502),(222,194621209362531),(224,170161290062386619266727737068809777119266),(227,9187505481583321882774),(231,79171279904790),(232,10847144907794660253702),(237,8412557571358731853959),(239,15503646895),(243,127005875183751),(244,8523413684433464967302),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981128999046),(248,1103507265045233832),(250,1139547611231649980),(252,16712106215),(257,15503851721),(263,1094503917570801798),(265,139104060473532),(268,544988887131889689),(269,1139516821281767510),(270,10994736874783114616842),(273,96218878427275),(277,1044888445837303838),(282,837765199746654346),(284,1053944578930204810),(288,139103992889488),(290,1058448728716075162),(302,282270278373146871828672757766),(304,76473745488008943632744601),(310,12953493683),(321,1135044010866147500),(324,1121524412400894038),(330,8966153548354599370920),(331,11289920815357093109778),(333,569507732847745896954561257519),(337,1135012671898730652),(341,2080555025),(343,1062978718233125037),(345,1089973376486105234),(346,32437673631761),(349,12470512452569527910470),(350,1094503917571096746),(359,100615717068947),(375,1121521665769603245),(379,76473524073036313497616441),(380,12483559510),(382,35738087759897),(387,14831853585),(389,125358554357905),(398,76473708517959602951004314),(399,1121521666038071500),(412,1121521665769316497),(416,1121523314097201318),(421,79170608947215),(440,1116992767508578334),(441,35737819283481),(459,14794739153262386675778),(469,139104932429854),(472,6752197464743073595478),(473,47831910178841),(478,12282355881),(480,12684107824),(481,15839355024),(482,6442901527),(483,16980189357),(484,6383294111765278867592),(486,517972787932479526),(490,7859033637662647066764),(493,5132066185525405829031325292822681),(498,1067481767030939687),(506,6510280721),(507,47832447049745),(511,129207784546474),(512,12953264273),(519,139104597016749),(520,68727597441077),(521,1026919682631098536),(524,9335079425928473149594),(539,32438747389981),(540,1522279351851835410),(544,819734303528910902),(548,9298212983018318323883),(550,544971292731105297),(551,282280554095039643588122443803),(554,9297978747454954856479),(556,91816201084998),(558,1121521665769570457),(559,100615112966278),(576,307039356319732912169673048092),(581,114361491595414),(588,16644776088),(589,819754099772031030),(605,15503794321),(607,139101979648157),(611,1139536064882999453),(621,194621209395299),(622,16242262243),(624,15705358563),(625,16242229475),(626,76473745542053789032677545),(628,29922832695026112912244742),(630,8412539555310954938514),(631,8121000024),(637,138550948839510),(644,12282355847),(651,1621361843598065704),(661,1117020816129196200),(663,463901001410535438),(670,139103993348301),(671,702630267856797713),(687,8412526040113757683728),(692,76171477288263967927795880),(721,13724918087124272185396),(722,8412557571358597644445),(723,13724936103172250435636),(734,9335169527058145902765),(735,47832447180831),(736,9298262511619103187123),(737,9298276039463032750258),(745,9187451429043353919642),(746,1139544862049657005),(761,134706416558269),(762,1139547611231781042),(767,16980123805),(768,14351864145614343323654),(770,14499438098204019736582),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(777,819734303528853558),(778,3350793),(780,76169411027718040785748122),(781,9596821526),(783,1116992771199787055),(784,9298280538664949153945),(785,259998239548003133278107533346),(786,8412710679451136041097),(787,1049431081818857606),(788,8670987639222433071242),(790,139104933011672),(792,6241755206),(794,517972787932618790),(795,15838486620),(796,4243233078744013266991),(797,3350827),(799,1933393),(800,562982392370028573),(803,1139536062601076890),(810,2028448957264014187361744988487686),(811,16712040617),(812,3285347),(814,14942313105852063088706),(815,15052993570294320398402),(816,136904701575369),(818,3187027),(822,307039356319737415769300418588),(824,80273610948638),(825,1035908187906162790),(826,1089951383434608754),(830,2312442309423725647719788750356546),(834,139102986395821),(835,130304678666394),(840,1116972981198831736),(841,16980582593),(842,9187577560622870315189),(847,1089970077414260850),(848,6862972475087268560925),(852,164713282907293156715485236247628146294813),(864,810742502202212376),(865,1139547609687875765),(872,100617059377302),(880,10201538649),(881,136903694917813),(889,74962330094207448950431782),(896,1026919683100868776),(914,819735405792378934),(916,837768498281513018),(918,864771402066083904),(919,14832763085),(921,98967590600790),(923,80273610948704),(924,544992186270933014),(925,1053937981860438171),(928,133605831123122),(930,123615875086320927760302090),(932,123617277192009961460531234),(934,1135006073687965820),(935,16711999569),(943,15772287149),(944,9335174027361922941128),(946,846779544618852499),(947,123615875086320927760424974),(965,563013731270271005),(1004,1035926881885814886),(1022,125359158403281),(1023,102816283074587),(1024,1094503917638443206),(1025,1121521666105114777),(1026,1058448728514674830),(1027,100617059246215),(1028,9335147005213866090698),(1031,12281339927),(1032,481917598943272974),(1033,1094477525801844870),(1034,544971292731129894),(1035,562985691509096496),(1036,129758144094347),(1037,129204361732235),(1038,30238650343438),(1039,1139539913844850889),(1040,1139547611231568050),(1041,80273610948694),(1042,2176963522319282823190),(1044,1134987379708313724),(1046,16980418780),(1048,1116998272918667321),(1049,139103523545288),(1050,136345415245854),(1051,136351656386614),(1052,1121529912374952103),(1053,1116998272918749241),(1054,14315123807345938333762),(1055,16980418748),(1057,12953542829),(1058,103366643826827),(1060,129205167055014),(1061,1139547611231699122),(1063,1135044010932404326),(1064,1139547611231748312),(1065,136904834859094),(1066,16980222097),(1068,1044962120432017583),(1069,1040432130981970062),(1070,1134992872366907451),(1071,68723839205405),(1072,8929061886975671803965),(1073,842269348726947979),(1074,1103484725191131290),(1075,783706608773414958),(1076,1053905541636317214),(1077,1089999759597133854),(1078,1053905541636317280),(1079,116560246309013),(1082,102816082436235),(1084,1117022465396867240),(1085,100617059377294),(1086,1035930179346415643),(1087,869297544702107818),(1088,2040037),(1089,102816619348115),(1090,102816619372691),(1091,1777865),(1092,123615100178952993743429638),(1093,129206173802669),(1094,35737886384145),(1095,770203506942501000),(1096,1900653),(1097,16616688732438838669006218255830958086),(1098,2028404384168011861222355525255174),(1100,139100771688603),(1101,481917598876090382),(1102,103912238383212),(1104,9150404794861318774800),(1106,463924643527843887),(1107,563013732344274973),(1110,15839363216),(1111,129207784038539),(1112,66524816007216),(1113,139103993348266),(1114,1135044010597253289),(1115,96218408665131),(1117,9335043359741414219832),(1118,139104597401820),(1119,864757652734271518),(1120,9298280495225246285854),(1122,103915594293390),(1123,517946946456313882),(1124,134706416476306),(1125,1035876298645553174),(1127,16980467944),(1128,13282200732404309229640),(1129,9187577545770603921478),(1130,7084252354570109820987),(1133,1121515061384069190),(1134,139101174210713),(1135,1094477526070542490),(1136,1139539913643598028),(1137,73753441168082623710986409),(1140,47830836396057),(1141,1094498968359362743),(1142,100617461874835),(1144,563016481593032760),(1146,1099011915513651410),(1147,68723839270941),(1149,16711999696),(1150,106115489833113),(1151,1704041),(1152,114357330182200),(1153,936815248852656153),(1154,960671696029278924051612762146),(1155,127557913182381),(1156,134702725243050),(1157,2080587793),(1158,32437673631766),(1159,3154370586),(1161,1099011914909311159),(1162,16644243545),(1163,129207784259723),(1164,7084333398472681512991),(1165,2028456387322249135360833805762570),(1167,47832447049754),(1168,396364600662482975),(1169,100616656593031),(1170,8966176068551893532811),(1172,247725470584586255),(1173,6510280777),(1174,68725987016733),(1175,106115422724249),(1176,14831853656),(1177,1035928531555958952),(1179,12282380423),(1182,133605830877331),(1183,136904701575337),(1184,1121523315976364201),(1185,1121529913046130869),(1186,1094503917638443208),(1187,127558852821192),(1188,136905574113496),(1189,1139547611231781084),(1190,9335174031210750705864),(1191,1121515062860415036),(1193,134702725243034),(1196,108807751447820059793752134),(1197,1121529911972421813),(1199,139104530301141),(1200,391843957598208031),(1201,14026547288),(1203,15772434637),(1204,1581117),(1205,11677196310),(1206,12953297041),(1207,139104865796269),(1208,136904701354157),(1209,12507189738243388162054),(1210,139104933011688),(1211,9187577554025263325362),(1212,47832447049742),(1213,106115422724241),(1214,96218677207186),(1215,13318846477486608433158),(1216,139104865837273),(1217,15772483757),(1218,16711876725),(1219,57181517660247),(1220,66526963695646),(1221,1139547061408727245),(1222,14563418204),(1223,136904767709276),(1224,1058466872805515403),(1227,122105197364106410166902818),(1230,1933513),(1231,563016481593065532),(1232,623996742166823858302160109778),(1233,1139539913106604205),(1234,134704335896755),(1235,53332153016342),(1236,623992811276126011666770133146),(1237,76473524199153047258488986),(1239,123615616849935886723506194),(1240,1089975025887764626),(1241,8929066404872709161106),(1242,15839584425),(1243,702630267856855070),(1246,9335174031210750746852),(1247,16617317549041412627748196443207319558),(1248,133603213631654),(1249,68725986951197),(1250,125359158263965),(1251,68723839295544),(1252,702630267118428216),(1254,6510272585),(1256,136904701657305),(1257,517961790601289747),(1258,105564793733142),(1259,16711999704),(1261,16712040679),(1262,127558852821209),(1263,9298275991628773335127),(1265,116004383023126),(1266,76473487157030168680571050),(1267,842273746773524627),(1269,139104932921525),(1270,842273747780214938),(1271,1135041812513849533),(1272,1139539913106366621),(1273,16711876777),(1274,1121529913046376658),(1275,136905506881717),(1276,134702456807590),(1277,73450582312183234219262006),(1278,15503925449),(1279,139104597278893),(1280,136904903041251),(1281,30238650351641),(1282,56630755123282),(1284,1094477525197996179),(1285,66526963753040),(1286,846779545893945483),(1288,139104932790453),(1289,76473745668182069678473425),(1290,133055135768755),(1291,9335174018565091754189),(1292,1135041812513890484),(1293,842273747646120104),(1294,116009685147786),(1295,8375664078813198925959),(1296,123314123386407213708361757),(1297,123615100291544634567647238),(1298,68725651284021),(1300,122105197422654854925770786),(1301,102816485294234),(1302,1094478076094660755),(1303,1012665177679282903948303024157),(1304,133605831155925),(1305,96218408689799),(1306,1058449279075868826),(1307,8966176092744169758924),(1308,1139544860908757171),(1309,1044962122311000233),(1311,1049465169229701254),(1312,9187577560622870315190),(1313,1121529913046163637),(1314,127005338452137),(1315,103366643802282),(1317,16616688732437931716369072554770653190),(1318,8929066404873044705419),(1319,114912589840528),(1321,98416425255046),(1322,8966135548799832473746),(1323,463924093771964433),(1324,127005875363990),(1325,6567734513308464062525),(1326,788210208669253766),(1327,15570673835),(1328,400868200960679950),(1329,35738087718941),(1330,13282196221657587449894),(1331,2089335797133173826439968242941962),(1332,1876088),(1333,9150449851749722759228),(1334,517946396499173414),(1336,860241),(1337,7674714813513627451528),(1338,9335174031210079281335),(1339,9664061455),(1340,56630687957006),(1341,3154370582),(1343,16980582430),(1344,702630267789516861),(1345,5771747343),(1346,129207784284330),(1347,562985691509047338),(1348,105557411618831),(1350,1026919682832433320),(1351,98967590600734),(1352,103366643802285),(1353,6936818043812901617694),(1354,102816082641051),(1355,102814739316764),(1357,864790096045736000),(1358,824256600088977543),(1359,1135037413930442924),(1360,138554170474668),(1361,6510313489),(1362,12953297049),(1363,102816283992218),(1364,127008760971398),(1365,1094503917571063974),(1366,126456722677824),(1368,842269349196808334),(1369,13623754766),(1370,846779544618786955),(1371,1139547611231781052),(1372,8486321992267675230262),(1373,1058470170803527855),(1374,15504023778),(1375,127008761045127),(1376,96218610016391),(1377,788210208870621214),(1378,11745288327),(1379,1053925882802675799),(1382,1139540463399272636),(1383,1089954680358510679),(1384,129207784300717),(1385,32437673631758),(1386,14295900304),(1388,130303873360038),(1389,8633913992245572624550),(1390,65289410570967669760229521),(1391,16980123835),(1392,1139547610761617589),(1393,5906235422),(1394,16712106153),(1396,1139544861781491921),(1397,1139544860908757149),(1398,486447590205251631),(1399,16980123821),(1400,1121523315976298665),(1401,11745411211),(1402,1089973376687440038),(1403,869298643206905886),(1406,128104850071694),(1407,138555177124009),(1408,56630755123222),(1409,15570501721),(1410,65288709594695068021751942),(1411,11745411087),(1412,15772262570),(1414,972865490711019543),(1415,7969808679346547925128),(1416,9335156008563756302517),(1418,517972787999858726),(1419,1134986279256858705),(1420,702640713217220636),(1421,1067481767030939814),(1422,79171347423262),(1423,57181517570086),(1424,11745214503),(1425,11744370703),(1427,599232499111751435999570624679),(1428,229),(1429,1135033558256771143),(1430,103916131229846),(1431,1134942844185083934),(1433,96217670500491),(1434,8707921672960638042284),(1435,1121523862846480534),(1436,564555066033151200969620537478),(1438,1116991675178483832),(1439,1135040155125456982),(1440,129205234262191),(1442,129204361732262),(1444,8412584596256037658792),(1445,846779546229465235),(1446,842259452384034902),(1447,70729281732942006387622062),(1448,129208187379883),(1449,139102986281117),(1450,623996742166819330510256767145),(1453,124806650757288),(1455,68915413320611904489603206),(1457,9150404784419448447030),(1458,123615100178952994481725446),(1459,102816283967627),(1460,68915671624569631903293594),(1462,102816619511955),(1463,133603213631623),(1464,8412557571358731862166),(1466,824254950485901447),(1467,127005875388591),(1468,626466575550026989830371754123),(1469,1040455771018829958),(1470,1135044011537268916),(1471,1135044011536842921),(1472,1121465033202303036),(1473,1058470166910853254),(1474,106115557187614),(1475,66526963794007),(1476,9298280542513239851177),(1477,517946396499173398),(1478,1139513522210095258),(1479,96218677321863),(1482,481918149437308975),(1483,1026937277300408465),(1484,1139544861982597307),(1485,98967590600800),(1486,8633913992245572591751),(1487,102264782405655),(1489,4243215040154167599151),(1491,9150620988537844391975),(1494,40686628233247),(1495,463918595341410335),(1496,391843957598109727),(1497,6442835983),(1498,35738154885145),(1499,138555176616105),(1500,117570471193471488694116358),(1501,16913473705),(1503,842268248611438731),(1504,6442835990),(1506,96218609991815),(1507,47282154250255),(1508,122408351372412926619615298),(1510,1067455927769473194),(1511,123315045737123898500644930),(1512,8120967241),(1514,837770148085809267),(1517,846779546430816403),(1523,56825417187140972093513867),(1525,11745443855),(1526,129204361478283),(1527,563016481123041333),(1528,702630267856855126),(1532,15772287181),(1534,10133692430),(1535,702608824829468699),(1537,9298280538115260866731),(1538,136349643096144),(1541,626471109206313480172473950268),(1542,1646729),(1543,139103993389225),(1544,1139536062668185757),(1545,1049465169229701263),(1546,12684107832),(1547,2250768520160596942870),(1549,1121523865866567833),(1550,1121521665232412825),(1552,1139531664621674667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c44db8b8106e1 0x112038c71d0666 0x1c6c382830901ce 0x4c381807114fe) (w 0x2cda038c06d00be 0x2612073c6210a32 0x15342ac85e91006 0x2cbc03641499102)) (q (w 0x2bfc14d417b8026 0x64c54741ab8e2e 0x195c0e3807b0222 0x940d581490246) (w 0x23040bd827d0d36 0x1c4440871d0666 0x4c381806d0612 0x113c18b414980be))) (q (q (w 0x1c5c2d08217172a 0x70401c85cf11e2 0x11f4597827704f6 0x1c4438e871b0666) (w 0x5ee16886ff0e16 0x11400987030292 0x1c6038806d0612 0x52621088ff0b95)) (q (w 0x12bc2fd84d30b2a 0x29fc38d847d099e 0x1b418480450026 0x143c081407180e2) (w 0x94c4b8856f0e2a 0x1c1418480450216 0x15bc1298aa08217 0x205c01c850f0383)))) (q (q (q (w 0x42c38d82f5032e 0x1c7418480450e0a 0x4440c9836e8073 0x6ac09181c700f6) (w 0xe0413e869b004a 0x1c0c389803902f6 0xcac022805f0026 0x1c403683090546)) (q (w 0xe60098a7f004b 0x43c05f806f0ce1 0x11c02e82e700fe 0xa1c1b48a8f1246) (w 0x5ba03dc32b172a 0x11c2ab8981133a 0xda403d8a8f0e2e 0x36442a86a90dba))) (q (q (w 0x9dc13e827b0d36 0x1c4438586ff0782 0xdc438d847d0e26 0x4c38180390656) (w 0x1b4184804500be 0x2cd2012c02500e2 0x7e201cc5470496 0x94c2a3406d8b5a)) (q (w 0x4c012870e80e3 0x1c2448c87988027 0x12b2012c0130ed6 0x106c26683df095e) (w 0x2fe21884ac80f7 0x72c0fd897f0a2d 0xf3427e83e3084a 0xeb45d78a7913a6))))) (q (q (q (q (w 0x1cac3cc810b89ae 0x1c242e2879b0f2e 0x48e00987531512 0x6120b7ca890ea5) (w 0xba431e80f31772 0x6fc0e581c3050a 0x17440882690486 0x2bfc0d2417b842e)) (q (w 0x295c0bd878114ea 0x13843d187970e56 0x1c243cc87530f42 0x1e6c09187a502de) (w 0x4c3d187a1004a 0x64e21986548247 0xf8c1f084250396 0x29e44e983cd08d6))) (q (q (w 0x65e1d6847d175e 0x1e743848a890f32 0x6ae3a987970e56 0x10c4475817b0f01) (w 0x1e5c3958a5708d6 0x5bc23e83ad0e12 0x13843cd81ab0f4a 0x1e8c09187a7004a)) (q (w 0x1e6400987a10ea6 0x1b8c54d41238026 0x155c5db880308ba 0xf7c2a2855b0ab2) (w 0x1c240b7c79f175e 0x1e843cc80130ea6 0x5ee27180130246 0x18345b880510c51)))) (q (q (q (w 0x151432f855b0916 0x109407981070866 0x11ac1ef84210846 0x2ebc20e89d308de) (w 0x1e5c395879d0f3e 0x2a2438483ad0ea6 0x1e943d0875308fa 0x5ec3cc87a709c6)) (q (w 0x4c09180250f36 0xb942c385d682f7 0x140c27e81bf0a1e 0x1c241d6816f09aa) (w 0x9400987530f32 0x122c14a8a9a82df 0x11bc21080f30ebe 0x6ae3d083ad14f2))) (q (q (w 0x70e134820d1165 0x151401c849f0bf9 0x1e6c23e81aa8073 0x5ec0b78a890f4e) (w 0x1d4c01287a10246 0x48e00987990026 0x2a6a0b7c4dd0161 0x16ac2d681dd120e)) (q (w 0x14640fc85db0a16 0x5bc00980250246 0x48c0f3804d076e 0xf6c554416f804a) (w 0x5ee0f3853d1282 0x2a6c2ae82c50bf9 0x294c1f489a304c2 0x142c17482e50a42)))))) (q (q (q (q (q (w 0x1e7c026883303ce 0x27ac4d18a9a8357 0x7741ed850507ce 0xedc419817b0356) (w 0x5ee0f3804d0f3e 0x1e040c2831104d1 0xd407981bf0afe 0x1884073850b0b2a)) (q (w 0xedc3a9851903f2 0x2c426a81e7009a 0x1d4c54487090f4a 0x39c26f80b081cf) (w 0x17c009816f02f6 0xc9a073c0250246 0x221439681590832 0x9a410682170f02))) (q (q (w 0x2dec55481bf1512 0x1d4c3d1879f09ba 0x9409181e70026 0x18fc505879a82df) (w 0xa740ee8a9b0ac6 0x27520bdc2e705d2 0x5bc0bd81ab81e6 0x1e9c3cc8123004a)) (q (w 0x11ba0b7c01301ce 0x141c1d283d1161a 0x172c28789dd128e 0x1e643d284dd0b2e) (w 0x244c01a85c282f7 0x9a410b8781054e 0x71e3a98aa9037e 0x72e14e81ab05cd)))) (q (q (q (w 0xcdc19d83af1495 0xa1c5ca846f030a 0xba4172878101e6 0x1e740f981dd16aa) (w 0x1e8c3d487970e56 0x179431f84cc83a7 0x7ee02e8aed0a9a 0x294396824b16cd)) (q (w 0x7ec3c082a7110a 0x13540e581d31536 0x1c24544817b038e 0x48c012805f03ce) (w 0x1e9c3cc879b08fa 0x5bc3d480e70ea6 0x233a052c0130f46 0xba40df81c30a0a))) (q (q (w 0x1d4c54480a50356 0x5be00980250246 0x4e402c89bf00f5 0x10d421983af074e) (w 0x11bc0c282690862 0xb9407981bf08da 0xf4409a407b85ce 0x141c4a389dd05c6)) (q (w 0xa1c2bf84d51552 0x165c2e5850f00f6 0x1e7402f816f0f52 0x11f43d287970e56) (w 0x1e6c07387a70f32 0x4c3a98a890e12 0x17e012812303ce 0xfa42c982a90341))))) (q (q (q (q (w 0x9a410682bd094a 0x6fc00987531512 0x137c01281e71552 0x4e09180a500be) (w 0x226a012cba70de5 0x1fac3f880990392 0x17e3c887190ef6 0x4a03dca790e29)) (q (w 0x72458a40a58d26 0x184c4bc8b1c81cf 0x29dc012847d09a6 0x2b7c1c6818d003e) (w 0x9603b8013014a 0x1f443e686390f71 0x94052c7cf0ee2 0x2e8c3f4402580ee))) (q (q (w 0x7a091c78f0ef2 0xb7c383816f8212 0x7a0bdc1c914da 0x1db43be8099032e) (w 0x5ec38287730e46 0x1ddc0b78b8a82f7 0x48c0bd878d0e2a 0x2e8c3c3412380be)) (q (w 0x48c3b887d10f9a 0x5be1b285bc8247 0xa3c170810909f5 0x13ea0bdc78f0e2e) (w 0x7240bd84d7114a 0x26408584fa82f7 0x1c8c3b687790e0a 0x42e02f85c502f6)))) (q (q (q (w 0xcac19e88fd0de9 0x1fac3f7828f172a 0x65e3c687770fd2 0x1c14533809904d1) (w 0x15441f182b90526 0x165c29b853b0afe 0x1df43bf821709ae 0x1da43b9876d0ef2)) (q (w 0x42c091805f02f6 0x16fc38b405f832e 0x4aa091c7c10217 0x28644f781b70592) (w 0x5ee2ed85d70922 0x65e0e48b150245 0x135c27e83ad0edd 0x1c520cbc1970ef2))) (q (q (w 0x65c3bb87bf0b7e 0x1fac08187c2832f 0x5ec28781970ef6 0x48c3bc410380ee) (w 0x1f1c44888a68247 0x143c3e286ed167e 0x4aa0bdc92f0c72 0x17ac143832b1086)) (q (w 0x1b942cb84b90afe 0x135c0bd877d0efe 0x24bc09181970206 0x1dc009802500be) (w 0xe2400087be8247 0x165c25c85eb0656 0x48c3f687ef0dea 0x9402f892f0206))))))) (q (q (q (q (q (q (w 0x2482091c01300ee 0x1c6423e812b875a 0x1dec3fb87eb0f86 0x4c02f81030246) (w 0x1dc052802500ee 0x1de4085801e804b 0xa3c4b48b9480bf 0x1b9c350801e814b)) (q (w 0x4c02f88dd014a 0x2374054405f80ee 0x17c3b487050132 0x13ea02fc0770026) (w 0x1da054c7790216 0x25e427d40a5814a 0x4c05287070132 0x1dc02f80a900ee))) (q (q (w 0x10845398612814b 0xcc1d2802d083a 0x9a40df850d1552 0x1da438282170132) (w 0x1dc00980a9014a 0x9602f802509ba 0x1a6c38d84271311 0x9456f8012805b)) (q (w 0x2961c6801280bf 0x4355853f0f8d 0x24bc052818d0153 0x9402f81038026) (w 0x1f0c2df8718804b 0x96012877b00ee 0x943b883c51781 0x10dc37b402580ee)))) (q (q (q (w 0xb202fc78f0e2e 0x11f4269861312f2 0x42e53b801f0c3e 0x1dc349838d031a) (w 0x48e0098adf0026 0x5ee16282cd0b1d 0xe1c1ba8aa11402 0x20c22a41978312)) (q (w 0x7c041ca7700f6 0x25c412985710842 0x48c0128197070e 0x4c052818d0312) (w 0x2940c6810b00ee 0x15ca012c0770026 0xe741d084f3085e 0x6ae1a68386832f))) (q (q (w 0x9601281230205 0x1bbc3878a7715a5 0x1e1c1c68189031a 0x40e01280770026) (w 0x1ee2091c01315be 0x29409181c38002 0x13b2012c0250206 0x1a843c240118022)) (q (w 0xcac03b805d0dce 0x29dc1c3818900be 0x4c0128401071a 0x2a41c6402580ee) (w 0x17656f8401125e 0x1c3a012c0250026 0x17e0c486ef056a 0x2a620086ad071a))))) (q (q (q (q (w 0x1e1c56f81c30719 0x9601280130152 0x262c03485850959 0x20cc2178235117a) (w 0xe1c4ce85430496 0x13c4349824100ae 0x2fe201cc5570072 0x176404188030842)) (q (w 0x222a041cb2903f2 0x42a054c55b0786 0xdd4166801f0106 0xe1c0c681890152) (w 0x2940c6803900ee 0x1ab2041c013004a 0x634041878700be 0x1ee202fc013014a))) (q (q (w 0x2b7c1c6800100ba 0x4202ec01300be 0x17e1628b290152 0xb653b81830059) (w 0x49401681830e1d 0x3cc03b8a77071a 0x174200805f05ce 0x672016c013004a)) (q (w 0xb9c1728937021e 0x20e5ff878480bf 0xb6009802d070d 0x2a941ba84010071) (w 0x6cc0d88013004a 0xe60098387005a 0x1f14492899f0f85 0x208c45a84b902b2)))) (q (q (q (w 0x437687c70f72 0x248c0da81b1071a 0xd4c195892f110a 0x1740168039070e) (w 0x42000c013004a 0x2bd2009c36506c2 0x960ee852112ea 0x17c410388e315e9)) (q (w 0xd4c2b8857300ae 0x21544b181b506c2 0x2454016c38d031e 0x1b0201cc2590002) (w 0xd8401c821b0766 0xe1c12c800106ca 0xb400940398d26 0x1c6c2478713070e))) (q (q (w 0x96400080390d7a 0x62c1c540138d26 0x4e2ff8012805b 0x1c2436483b30f31) (w 0x96400080130073 0x176358855e8027 0x29636d83b30e39 0x133c054cbf10f8d)) (q (w 0x26dc1d986ba8207 0x96400080a50972 0x11fc3e340a5899e 0xecc399410b8db6) (w 0x24ca091ca8f0d82 0x49616282cd03f2 0x108426880a10151 0x18da050c0990ae2)))))) (q (q (q (q (q (w 0xd8c050871d136e 0x494008838704a6 0x2861c382591102 0x2454052c0a50205) (w 0xd7c081c2590002 0xd8c0814125870e 0x405081250246 0x125a050c38704b2)) (q (w 0x2eec0504103910e 0xba453b8bfc8247 0x15cc1c682070316 0x245426984210142) (w 0x28612c80010246 0x25b405083f50d35 0x9640008123122a 0xfe01f81188143))) (q (q (w 0x48c48a80a10149 0x1b4a050c2590002 0x28401c40a588fe 0x4e12c80010026) (w 0x6dc0b7403986f2 0x4660c582f88143 0x1ad2091c2a705cd 0x9b41734125884e)) (q (w 0x70e14c8b4e82df 0x2d7a0e3c1b316fd 0x2a820e5c00f0016 0xe1a0e9c1b10a3a) (w 0x43c47641fb970a 0x24cc5938af48423 0x2c5c25c8b18842b 0x1b1c23f8784842f)))) (q (q (q (w 0x1aec23f86ec8437 0x8d61b1838a843f 0x59a05cc0290171 0x5445df416785a2) (w 0x46608c804482a3 0x2d2a050c6930141 0x6cc5c4423781be 0x9260db831c8483)) (q (w 0x21e20e3c693038d 0x6dc2de424d9652 0x9860dc864684bf 0xbba0ccc1991125) (w 0x6e419c42658372 0xa160dc8c1084db 0x1392141cb290505 0x6cc01242958366))) (q (q (w 0x56e594815a804b 0x29e2142c36b0509 0x93c209429b884e 0x17ec4c58b10855b) (w 0x1c52158c1bb1066 0xa940d042bf875a 0x1e1423e878685af 0xbbe09f88e885d7)) (q (w 0x13a17cc5690499 0x11f43e3404f981a 0x89413842ff8faa 0x3de0d980f68607) (w 0x9ba187c363070d 0xbac3c9431195b6 0x1c5448686f4863b 0xce60ea8af2866f))))) (q (q (q (q (w 0x2de219dc09b17d9 0x2d9a1a1c32706b6 0x89c5bc4349845a 0x61c09642278686) (w 0x8c448b434381d6 0x8bc152832886a7 0xda6023834286c7 0xca21b6c09b04e1)) (q (w 0x6861b1822f0342 0x3921b7c1d504dd 0x19c13843758ab6 0xb261648a3886fb) (w 0x2e5a1c2c3930901 0x223c1ea80c50092 0x3161b6806f0136 0xc920c9c4350325))) (q (q (w 0xe261958347152e 0x15c2086c1670219 0x22434c41679636 0xe8604486b8873b) (w 0x2a3a1e0c1c904d1 0x15cc2b885250ab6 0xf3e201872e8787 0x15ba1e8c5571339)) (q (w 0x4ec1c143d59636 0xa8411087008277 0x28ca1ecc327064a 0x7641a043db83ca) (w 0x5460a8800e8683 0x291a1eec22d033d 0x2b321f8c37f0656 0x1b445b843f98aae)))) (q (q (q (w 0x102e0178b748807 0x1c12206c27100ed 0x7ba07cc0f9021a 0x304c138410d8062) (w 0x123432f441984de 0x27e42ec44298912 0x2f3c02d860c885f 0x44a21bc4d10836)) (q (w 0x1952227c007001a 0x15c222ac44701ae 0x12e43c5445d8ac6 0x46c066817e88c7) (w 0xc2c06040cd81ea 0x322090c12101de 0x2cca240c12f0ffa 0x4a40644489801a))) (q (q (w 0x21a094c07502e6 0xa940ce448b8136 0x123e17482e703c2 0x125a009c0130f35) (w 0x1b0c399449f8002 0x2c59c44ab808a 0x132618184c3801e 0xb82266ca5f04e1)) (q (w 0x3c409744d9851e 0x130425e831e89cb 0x139e57485dc863f 0xb2c0d7843d08c9) (w 0x10f623f84d28597 0xf2e4a383cb0a0d 0x11961bf87ff11d1 0x13b616682c50b21)))))))) (q (q (q (q (q (q (q (w 0xaaa038c22500e1 0x602279c6bb01f6 0x1cca27dc70d0696 0x9bc52285051306) (w 0x10c0634507845e 0x2d345ed450d813a 0x2a9402245119046 0xd6406a451382aa)) (q (w 0x14560aa801e81ab 0x2c1205ac0b50179 0x4d205ec187008e 0x11c0c380bd005e) (w 0x145e28e8572817b 0x1d603a842b0191 0x61c05a80ef0615 0x200c3e288311202))) (q (q (w 0x11c0c387bd00ea 0x11cc28a801f125e 0x3ac0b94075817a 0x61c4b180c6816b) (w 0x2f603a80470f72 0x11cc0238187026d 0x1ef418540bd817a 0x1d406380bd01de)) (q (w 0x208a03ac047030e 0x1cc0b880eb141a 0x144c00f807501aa 0x1ff406340bd830e) (w 0x5c40378510818f 0x61c289873301da 0x2f400f807501aa 0x1ccc0638b0e817b)))) (q (q (q (w 0x1ef40ba817100e6 0x144c00f807501aa 0x31e05e8043030e 0x3b439980730241) (w 0x61c03a87bd018e 0x3043fe8134818f 0x3b4399807302ee 0x31c09681870f7a)) (q (w 0x1d406a80bd0086 0x2f60c38513003e 0xbc5a687650229 0x2f400f807501aa) (w 0x5c4059812c8183 0x7c03a80d5030e 0x322060c0c1017a 0x31e3de80430616))) (q (q (w 0x1cc0638ab51045 0x3bc07580ed0e66 0x35405e85150182 0x1d600f818700ea) (w 0x139205ec46101e1 0x1b2a060c39b07a6 0xd3c52340c780ea 0xd3c39940c98442)) (q (w 0x277449f40ef869a 0x4864b88a9081e3 0x5ec19284a70b25 0x94c5a041358542) (w 0x5c656f801e826f 0x436138810d04dd 0x31a1a7ca950489 0x217c1c186ed05e6))))) (q (q (q (q (w 0x3e453d40c78ede 0x3e416f439b8e1a 0x139611783f088c3 0x17e2288c4af017d) (w 0x1dba289c3571212 0x8bc45945159162 0x145456f87988a53 0x9ac5234515803e)) (q (w 0x14ce100862284d7 0x15e432e89971029 0x153426885370846 0x16542fd85f9095e) (w 0x14cc2e885cd090e 0x1eec15b87b917a2 0xcac27c87ab0e62 0x28ea243c37f0486))) (q (q (w 0x121c399453f8a3a 0xfc410682210a7e 0x14a43e087c30ede 0x20c43cc8515003e) (w 0x84a243c5c502e2 0xcac10685370a9a 0x1efc26b837f07e2 0x5c43cc8831090e)) (q (w 0x1f043e187bd0b8a 0x15ba243c01f0a52 0x14dc2a68ae10512 0x1772144c20d0442) (w 0x15842f886cb1006 0x10641f8856f05e6 0x1ef43b78289148e 0x135c3498799003e)))) (q (q (q (w 0x1cca144c7c10f7e 0x2bc428c812113d6 0x14a424387c50512 0x1f12144c01f0f86) (w 0x20c42e643f18162 0x143c52380ef090f 0x15ca28ac5c5003e 0x8bc52285150796)) (q (w 0x2f345504515803e 0x143c24345418ade 0x291c522854101de 0x150e28a85c5003e) (w 0x17143cc883111ed 0x121e2e284868aa7 0x121c2aac0ef070d 0x8840e98aa10a1e))) (q (q (w 0xfc459f85150a86 0x2e0a1f8c289003e 0x15cc550838d0176 0x106413881b1171e) (w 0x12e44cf4515821a 0xcac1a886ed0f72 0x150e3e3801f070e 0x884550850f090d)) (q (w 0x2a822afc01f045e 0x43420c81b109ca 0x20c43cc801f0abe 0xa243e185430b8a) (w 0xb4c53244e587e2 0xbc43a4857f0d02 0x1f0426b83830702 0x150e3df87310f76)))))) (q (q (q (q (q (w 0x1fc2a584211565 0x10641388aff0ae6 0x60c3864565821a 0x13fc2bf814b05b2) (w 0x2a842a184d70a1e 0x159411782210f82 0x7c3e1876f0f32 0xfc43df82890f8e)) (q (w 0x155216cc4e50f8a 0xb6428a822f15fe 0xa2400f84e50f8a 0xea432f42d987e2) (w 0x7142a8854f0c1e 0x143c27e84ff0a6e 0x8843e08aa109ae 0x7c2b2820d045e))) (q (q (w 0x1dbc3d587310f76 0x1f142ce859f0f7e 0xfc416c87c70b2e 0xd3a0e2c7c30512) (w 0x141c144ca47058a 0x71426e822f09c6 0x303c39941c5803e 0x7c271851313ca)) (q (w 0x2b3216cc4dd0aae 0xd5c2ab87bd07a2 0x303c1a7c01f0e66 0x7c16c822909c6) (w 0xbec2e742d989ba 0x139609c84fa87e3 0x15343e28b3f0bd1 0xcac07789b50482)))) (q (q (q (w 0x1f1c271801f070e 0x554256450785b2 0x7e450c89d68a27 0x14de22686aa8a2b) (w 0x173c370854380ea 0x1dbc17a81c50eae 0xb6459f85070f32 0x1f1c3dc84630dda)) (q (w 0xb6459f85070f32 0x118c28a87c488c7 0xa0a283c2d909c6 0x118c3e2454f8a32) (w 0xb6428381b70a9e 0x1d241bf42d989c6 0x1d436582f30852 0x1eec25a84b90dda))) (q (q (w 0x118e3b787ab0e62 0x2882273c5b509cd 0xdfc03a86ed145e 0x1f14418891517a2) (w 0x9dc23187c709ce 0x1eac39887bb04f6 0x1ee43de830b0eae 0xde61bc8473095e)) (q (w 0x22c43e384e70f89 0xc2c3b78379018e 0x11cc26884af0f7a 0x71421087b909a6) (w 0x12e44bd86ec86f3 0xde43cc8adf0f8e 0x108400f87b909a2 0xc9450a84ac86f3))))) (q (q (q (q (w 0x12e4376835102aa 0x1ee456a84d1095e 0x106c1ef87c70842 0x2b7c21086ab0116) (w 0x1841b9801c88c7 0x197c3cc861504fa 0x112c1f783bb08c6 0x10743dc84d109a6)) (q (w 0xde4355808b0836 0x1dbc3d587bb003e 0x7621081c50eae 0x1f141c38b3f1139) (w 0x15cc3e385550a4a 0xdce2b880618a9a 0xea1bccb3f090d 0xbcc07986cb0086))) (q (q (w 0xa4441182db05c2 0x9dc35584e90196 0x24404b808b04f6 0xadc13184ff00fe) (w 0x7241e083b503d6 0x214c28c85230e66 0x143c1bc87c50a4a 0x7143ab87c30ede)) (q (w 0xdcc2b9803b8f32 0x7c10682330452 0xea021c01d00ae 0x7402b857307d2) (w 0xb64021854b150a 0x15e41bd82da8077 0x19741f985e70bda 0x22e12d8a290836)))) (q (q (q (w 0x246063834b0a5d 0x13fc22183a90116 0x7241d182b70a02 0x149442985230e66) (w 0x1eec28783790f8a 0x1ef43b787ab0e62 0x1f1c0e287570f86 0x15c01d85730f32)) (q (w 0xf7c1ff8a85003a 0x10c2a3854d0a96 0x10c2a3806105b2 0x7416c801f00ae) (w 0x7c00e83728077 0xac2021c01f15be 0x145c28d873306ae 0x158c07387bf10a6))) (q (q (w 0x7c2b985710a1e 0x1f0400e87c30ede 0x1860e287570076 0xde407388530f89) (w 0x1d5c3e1876f0a1e 0x10c0308573038a 0x7600e803b0f82 0xa841ec84a30b21)) (q (w 0x4bc602403b8366 0x2f40c88887084e 0x1aac26288330f72 0x2b145e2809d0052) (w 0x1ccc523822d1046 0x1ef42fd80a30076 0xf5c0c880c08053 0x10e4d584ac8077))))))) (q (q (q (q (q (q (w 0x5540ab81a70075 0x173c1f589150086 0xe8c29385730616 0x1f143de85610bde) (w 0x8bc11685af0b2a 0x1ccc10985b1148e 0x1ef441880290b62 0xa60b8801f003a)) (q (w 0x7d457284a107b1 0x743de80290b52 0x302c00e4029803e 0x1ccc19581710f32) (w 0xa600f802906ae 0x1ef42b8830b0a6d 0x1aac18585728077 0x10e1d18527089a))) (q (q (w 0x16bc3e2803b0ac2 0x743de876f0b52 0xa43ab81710f32 0x10243de804280c3) (w 0x12f43ab85f90bf6 0x2b943e240438bf6 0xdfc3cc40438086 0x1dbc021832b02e2)) (q (w 0x18417b81710f32 0xa40b8801d0e66 0x2e3439d83228087 0x6cc1508357069e) (w 0xa400f801d0086 0x1d5c01d87c48053 0x103c5488ab70b5e 0x1dbc014835b0ac6)))) (q (q (q (w 0x5c43cc801f003a 0x1e642928a6a8053 0x136c32c86448077 0xb7c27f80d1052e) (w 0x1f1a021c1c905b6 0x1bb43cc806191ee 0x4365408b81aa 0xec04582f3012f)) (q (w 0x7c014876f0f32 0x25a045c2590656 0x14943e2825905f6 0x168402140978ede) (w 0x245449640438b9a 0x10a060c18d0f72 0x15dc184876f012e 0x143c01487c7003a))) (q (q (w 0x1efc00f85250f8a 0x2fbc30440438a3a 0x60c07f82790a62 0xd2c09e826704d2) (w 0x13fc38684fb0d56 0xe340e480430182 0x147437687c50f7e 0x3bc1a881f30a4a)) (q (w 0x1eac39887bb0116 0x7c01487c70ede 0x163a021c32b0a1e 0x8bc045c31b09c2) (w 0x74077851d0832 0x25e00f804300ee 0x20c40fc808b0219 0x74296803b06fe))))) (q (q (q (q (w 0x7c02180770656 0x1ee2045c0970f32 0x20c42ec8473125a 0x432060c0290f8e) (w 0x1dc04587c1045e 0xdda063c01f0086 0x31c26f807102f6 0x1dc014801d01aa)) (q (w 0x1f0404b801f0086 0x81c13740978116 0x22c3e0822f012e 0x22e00f804300ee) (w 0x3bc06a85530dd9 0x1efc429851d0f8a 0x25e01487c7003e 0x1ccc27085250b85))) (q (q (w 0x1064110822f0636 0xa400e804300ee 0x13e404582cd003e 0x22e1c38043812e) (w 0x1863cc802900c1 0x1dbc03085430dd9 0x24c16e40618f32 0x4ec514817f0306)) (q (w 0x1cc43dd80f90822 0xa43e3876f0f56 0x1c3441887990f8a 0x1aac03a89c88127) (w 0x25e01487c7111a 0x20c43e280610125 0x1fc0c0870c80c3 0xbe409a850504e6)))) (q (q (q (w 0xf6411787330272 0x18403b8a91148e 0xa400e87bd0116 0x3fa030c043003e) (w 0x1aac38682ab07c6 0x208c3048539013a 0xec05183450bc2 0x1e643e085950b42)) (q (w 0x8bc57e820d0abe 0x1eec5238387045a 0x743b787ab0e62 0x10c00f80290f8e) (w 0xee03081f30f8a 0x72417a809708c1 0x1f1401d87570ede 0xe1c3cc851d0f7e))) (q (q (w 0x13fa01dc04300c2 0x214c0e48a4109aa 0x1dbc00e850f0076 0x994203825680c3) (w 0x1ccc1d182290ab6 0x1843de85ad0b56 0x1494021801f003a 0x5da030c03b0a46)) (q (w 0x271403c8179024e 0x1bb41d186cb02aa 0x1e64060845305e6 0xa1c16d88430bb2) (w 0x1ef43b7858f0b1a 0x290c39985230086 0x22e292801d003e 0x24413e826d0d55)))))) (q (q (q (q (q (w 0x1f1c29287330ede 0x210c3cc88530052 0x290c399808b0b56 0x1dbc0e4806109c2) (w 0x1464292801f003a 0x290a030c03b10a6 0x2a445a0873309c2 0x149428c806100ee)) (q (w 0x10c00f801d0076 0x1dbc541852e8077 0x1d449686ec8087 0x176c3dc86cb08e6) (w 0x205416d87c505e6 0x72401d80290f8e 0x10c13e86ab0ede 0x100407c4043850e))) (q (q (w 0x22e3b782e100c3 0xe1c1a889c30dd9 0x1e643dc85730842 0x7c01487c70086) (w 0x1d41cd40438076 0x9f41a5826680eb 0x1dbc0e480750d56 0x23dc4c7883080eb)) (q (w 0x1e6403a86ed0972 0x1d601d80290f8e 0xb54048ca7b0e19 0x24c03082de8127) (w 0x1863b781c90116 0xca41068bc704d1 0x1d403086ab09ca 0x1ee43b781c9003e)))) (q (q (q (w 0x139419340438086 0x15bc00f824f04a6 0xf2a030c0a70076 0x15cc0308aa109be) (w 0xa401d80430f7e 0x10ec2894061803a 0x12e429a86ed07be 0x13543e084d1095e)) (q (w 0xc2c1e587b9128a 0x108403086ab0976 0x1efc2b785730a9a 0x1f1c00e87bd0086) (w 0x10e01d801f0052 0xdda030c4490a81 0x208c1c68329029a 0x75c05d81b31026))) (q (q (w 0x10b44a2833b021a 0x15bc2ad8b410ae6 0x184117827104de 0x1d5c00e80290076) (w 0x27a03ac01f0086 0x1342045c2710912 0x162c3dc84ad095e 0x91440988af00ce)) (q (w 0x1d42b984210116 0x8bc13782710062 0x74014803b00c2 0x7600f80430eae) (w 0x7e1ac83551519 0xa623a847b0cbd 0x5c12182c11129 0xe0c066811b03fe))))) (q (q (q (q (w 0x17b200bc183023a 0x135c4ac403b8666 0x5e00b837e8087 0x78c50e84e111d5) (w 0x186116822f1382 0x135c580847311b5 0xbd43c04075875a 0x6fc1ea408b8f26)) (q (w 0x2d241c340938a1e 0x11c42228438812f 0x11442d140a388de 0xee199803b0bd2) (w 0xe8c02583d30185 0xcbc52581808097 0xe0408282ed05e2 0x1822060c1830706))) (q (q (w 0x5f407f8315065a 0xb745dc89048187 0x30e0cc80c302fe 0xcbc178808f012a) (w 0x3061c083830182 0x9c2063c18715b9 0x4441d840cd845e 0x4cc05b813081a3)) (q (w 0x3563fe815a816f 0x1c5a073c50905ad 0x1d6386871500ea 0x11fc58040ef8e32) (w 0x3cc53d86bd0e1e 0x29ec38a40ff8222 0x41407f8090820b 0xb5c073807701e6)))) (q (q (q (w 0x39e1d986da8123 0x2a07fc86d0f99 0x142a082c52502d6 0xdc17180910a32) (w 0x1834014403785ae 0x46e116826e8123 0x1c15280010225 0xde17180370236)) (q (w 0x1c3a08eca810f35 0x21ac2bf412782fe 0x7b2097c7190e2a 0x1c01b82e90a2a) (w 0x4ee153829916fe 0x21bc2ec812d092d 0xdc0c88ad50b82 0x1a1c02785230ae2))) (q (q (w 0x544421897d16fa 0x8b41b681970806 0xa941538b7f0276 0x13e00380370532) (w 0x1ee209dc03705d1 0x1b343878bc101f6 0x53600080770072 0xdbc0a8cb291691)) (q (w 0x56e1c3831b029a 0x420b5c22f0a8d 0x6ba0b8c1ab03aa 0xd340e18233046e) (w 0x29a40b8801110fe 0x186c02541778b8a 0x113c0c7839900fa 0x16ac1a88b85092e))))))))) (q (q (q (q (q (q (q (q (w 0x2df42ed85d7070e 0xe340bb81b3040e 0x417380f3126e 0x1714534884302e2) (w 0x12e349815b05ca 0x8dc39b803910cd 0x56c49b82e7108a 0x1dc53d8b8480fb)) (q (w 0xb94421817100fa 0x1f60ad82e701e6 0x6d406e836305f1 0x3741a4819c81bb) (w 0x210c49b82e705ca 0x2ddc27b84f51732 0x1f43e580390eba 0x163201cc04b02b6))) (q (q (w 0x2ca4008404b893a 0xef41b283610023 0xbbc36c407d870e 0x1adc200871b0f8a) (w 0xfd206ec4b91546 0x62c0c486b7122a 0x1fec06e86fb071a 0x1f603e80390f26)) (q (w 0x1c7206ec29d05cd 0x56e3ca86fd15a6 0x56c25c82530c6d 0x2bbc18788c500fe) (w 0x1aec0c68b1882e3 0x273407d8107086e 0x6040c181450106 0x1bac36e86df0de2)))) (q (q (q (w 0x56c1c681710dce 0x2bbc18788c500fe 0x2b4a0b8c039070e 0x1bbc387817780fe) (w 0x1e1c1c3830f118a 0x73a0b8c03902e2 0x49a0c7c70f01e6 0x63c0c586ef027e)) (q (w 0x3cc01c87870e1e 0xef45cd838d02de 0xcdc3c6412782e2 0x20c0bf418f8072) (w 0x1f439c80838e1a 0xd7c0c781270072 0x1f60b780f3070e 0x17642398b010105))) (q (q (w 0x3cc01c818f00fa 0xe1c166835f02de 0xef4008403983be 0x53401c817100fb) (w 0x9b42d581f88073 0x275c22d81028107 0x754188410383f2 0x203c18a4127951a)) (q (w 0x4ec172414d82fe 0x5be260898a8277 0x25420a819308d5 0x5c65108767011e) (w 0x16320c7c4f50559 0x6d460e41918b52 0x4de09b816a832f 0x2b3206acb2901a9))))) (q (q (q (q (w 0x13ac299416b907e 0x69e16682ca8333 0x4a20d5c39308a9 0xe4c0c94129830e) (w 0x54c0c380c48327 0x23ec0418a9e818b 0x22fc382408393b6 0x154010825c836b)) (q (w 0x247c5d88961067e 0x1da010c37f12f2 0x70e03f80990606 0x87a0e2c3a10e39) (w 0x726269810b1386 0x153a0f5c0f30245 0x10f434b41f992e2 0x1141c0827d0d5a))) (q (q (w 0x16ac00980010616 0x15c4210832b0372 0x6dc10a807704a6 0x84e01c89710362) (w 0x1f32114ca31093d 0x293c08c898709a6 0x8a426a84e10a92 0x143c12584730842)) (q (w 0x85415182530ae2 0xe44b881b1036e 0x46629182130bb2 0x1f343e880ff09fd) (w 0x4ec0df81c90427 0x25c41ac81a50002 0x7b427181050362 0x108408c813b034a)))) (q (q (q (w 0x94c0dc81b70ae2 0x41628789710362 0x4662698217099d 0x41608282530add) (w 0xd6c10a89bd12e9 0x6e40d881b7020a 0x1f32082c25312e2 0xe402284d314f2)) (q (w 0x15c4239842112e2 0x92c138807f04a6 0xc2c04f41a5820a 0x8560f085d90b56) (w 0xb9c079818300f5 0xf3c02284ad134a 0x85424480670746 0xe40d285d90b56))) (q (q (w 0x9bc4ce89710372 0x1084125827100fe 0x1ee12981050ae2 0x18c0d18a1d11d5) (w 0x1ec1538b6d05ce 0x414125826f03c2 0x18645b6897c80c7 0x92c0db80370072)) (q (w 0x6e40d8801f06b6 0x13c247407b820a 0x4141ad807b05ce 0x5cc2da81c880f7) (w 0x134423984af0bb2 0x2ec109812d09a6 0x9444b8809f04da 0x15bc28781b10172)))))) (q (q (q (q (q (w 0x9c412985710842 0x92c13781e1037e 0x36c071800d020a 0xb9c03d81b70566) (w 0x60c077407b80c6 0x151c03d80f300fe 0x414138806309c6 0x18e4b8824b04a6)) (q (w 0x1c0203dc0390e09 0x62411a40b98592 0x3be04380768177 0x27a082c2250219) (w 0x3ba096c009001a 0x972077c07f0132 0x94c38041898572 0x69642581f51296))) (q (q (w 0x1da20dac1b50e35 0x94c4a5408b8116 0xd1c3ca41f583ea 0x2baa109c85d0dce) (w 0x63c2a542158b62 0x201c22f42178a8a 0x42438a42298422 0xe400e42338eee)) (q (w 0x16b434a4045808a 0x8de2878458846b 0x11b423583ad0465 0x134c2128bce84a3) (w 0x91c3044257899e 0xdfc0fe85ed144a 0xefc0b241fd8702 0x1fc04c840c82cb)))) (q (q (q (w 0x42448586a284b7 0x1214481426382fe 0x38c06d817284cf 0x2bf403b40e38566) (w 0x9a60c18a7b00fe 0x130a13bc1dd0275 0x53213cc8c5165a 0xe43d3827d8662)) (q (w 0xa4637d8793027e 0xa443be891f0089 0xa4637d8793027e 0xa5e4ed840511f5) (w 0xa663c784d70f19 0x2151cab90ef1 0x204c12242ad821a 0xace3a280288563))) (q (q (w 0x25e40c181eb0ed5 0x826104862683d7 0x1c643e188e90dad 0x2e641680b88573) (w 0x1efc3f68a0b0f99 0x1c51f8af28583 0x43412582390506 0x9ba141c38715fe)) (q (w 0xb2e0f082c98442 0x25a052c0a50f99 0xbf452540979652 0xb6e08487c285b3) (w 0x1d8c38c83b30f85 0xc041c142e38dae 0x4171427b84f6 0x270c0b2837e85c7))))) (q (q (q (q (w 0xc5a0b2c4b9125a 0xb8c13882f7841a 0x1be438c813f067a 0x1c6218dc7910ff2) (w 0x1e4418d86f902ee 0x53c0a9867482ef 0xc8e19983168637 0x62c38c890b0d69)) (q (w 0x177c184838b02ee 0xc8c3d283170656 0x1a7c05784d082ef 0x233c02b82070842) (w 0x62e1e883f8815f 0x31a0b5c99d02d5 0x3ac07086b5110e 0x115c464890b0746))) (q (q (w 0x17ec25687190572 0x15843ef84c50636 0xb8c2b18b1b173a 0x155c3f8853907be) (w 0xc24430816b0a9a 0x5dc3fc83170656 0x31c1c387a4818f 0xc42063c3170656)) (q (w 0x1dea070c1b1040e 0x31c3c8417785b6 0x424201877a818f 0x8840bf80f30f86) (w 0xb8c3ef820d018e 0xb8c5f58180818f 0x24c40b940c7818e 0xd0c05b80b308e6)))) (q (q (q (w 0x1f44063813901e6 0x26c33a80eb030e 0x60c059c2e3013a 0xae6171827100fe) (w 0x3143fc80af0471 0x30c34582470076 0xc341c080951772 0x1f743d987430f22)) (q (w 0xe343d282e30fbe 0x1f440638055030e 0xd7457f801e8077 0x1fdc01d822f064a) (w 0xbb417882f5050e 0x4e43ef82df05c2 0x60c1718273037e 0xe343d282b90c36))) (q (q (w 0x5ca01dc0c7030e 0x8a4037888f0c4a 0x1dec43d869f01da 0xb8c3ef861b0076) (w 0xae40c380c70272 0xb1c5f382288077 0x21ec13c82e70d3e 0x5dc0c382e30fbe)) (q (w 0x4e401d80f30166 0xb8201dc6b5018e 0xbb4037c1bf04ba 0x9a401080950416) (w 0x22143bd81090306 0x1ecc56080470cea 0x1f0c1718875027a 0x4fc3c884010f4a))))))) (q (q (q (q (q (q (w 0x1bc1394021818e 0x4240c1807f012a 0x1a7c15b82290ef6 0x1e4443a87c30042) (w 0xec37c813f027a 0x31c17187b30d6a 0xaac53084d28043 0x4943e1803b8112)) (q (w 0x8601080a70fa2 0x134c0c1841508dd 0x1f0c56780fb008f 0x8601086d70fa2) (w 0x1402037c4af1175 0x29e1d68a7914e2 0x4243bd81e30fd6 0x9bc0df81830f86))) (q (q (w 0xb8c462824b00fe 0x2f3c0fe40af8042 0x1fe412b833308f6 0x2ee405d87a5050a) (w 0x3ec08387450dae 0x1f743d9874302fa 0x1f0c09f86f9028e 0xb8c0108a910f22)) (q (w 0x2ce3e880c7015e 0xeb420b81bd0a75 0x288c33c866b0146 0x96c04a87f1041a) (w 0x1d0c05981830386 0x1e443e181450f66 0x2bc17180211522 0x14745a84021818e)))) (q (q (q (w 0x1c62057c53f148a 0x146460140218042 0x5fc60b837e8167 0xe40ef87528177) (w 0x3860708572818f 0x28da092c333129d 0x8209ec4df12ce 0x22435141739556)) (q (w 0x70e04486b682ef 0x82e1c783911759 0x820f8c4f703e1 0xa2c18a42478b26) (w 0x20840104257866a 0x62e41f818a84bb 0xe1a13ccafd0bb5 0x4243e241f983f2))) (q (q (w 0x1adc3be871b0556 0x9c215cc8df10ea 0xae4409826f0062 0x78413740318652) (w 0xc9c00480311362 0x9d405b809e8573 0x11bc0df8473122a 0x1c6c1d68109079a)) (q (w 0x843f687f30f8a 0x1df406d8a530062 0x2de15c8691054a 0x1fc20f83ad0f89) (w 0x2dc55d83df019a 0x2de01884e30fda 0x89e3f18339044d 0x9c06982011129))))) (q (q (q (q (w 0xf3458a823b0702 0x6fc546871b0556 0xdb408d83390d6e 0x15fc11387fb0b3e) (w 0xd4c3f984d70b06 0x293419580390f4e 0x2dc0288a2b064e 0x1d1c3f087b5050e)) (q (w 0x138c01087ed0fc6 0x1df2013c3290062 0x60c07981091106 0xc603f871b0f8a) (w 0x2de04e809b0d21 0x8841248b6913bd 0x4e420186d10fa6 0x3cc084890b0efa))) (q (q (w 0x1adc38d87e30556 0xc63e28031016e 0x60205bca090041 0xa408381011112) (w 0x1344267817f0846 0x1e743cb872b0e12 0x7ac04a8b6481a7 0x134426784230052)) (q (w 0x1c24069813f0f02 0x34e3ce87970e56 0x5f45b289a71441 0x2ab415d411b812a) (w 0x1834063866b0052 0x5fc48f81010ed6 0x2a2404780950236 0x1e743cb872b0e12)))) (q (q (q (w 0x7ae25b84b30f32 0x3cc3c081230ed5 0x7ac0c18ad312f2 0x34c3cc87090aee) (w 0x34e3cd87990dd2 0x1fc0df88250309 0x616106827104de 0x7ae4d085b311e9)) (q (w 0x82113c4df0469 0xa840104235853a 0x9d62d680208493 0x8214ec5b10041) (w 0x164401042a18b1e 0xae626f8020854b 0x1372163c8130041 0x162c01042db8aee))) (q (q (w 0xc6e2c2802085c7 0x82191c5a90041 0x10fc01043298876 0xa9e1538020865b) (w 0x82197c5ab0041 0x20e401042a98552 0xcde2bb84e2866b 0x8219ec8eb0041)) (q (w 0x1d04010433f9002 0xd164af80208687 0x821a5c8090041 0x15dc4c5434d93ee) (w 0xd465218020869f 0x821abc5771499 0x15dc2f9435993f6 0xd8e516802086bb)))))) (q (q (q (q (q (w 0x97a1b9c5c30041 0x2dbc010425f8aee 0x9062bb824086ef 0x821bcc95b0041) (w 0x2534010437b94aa 0xe4e3168020871b 0x821cdc9430041 0x17d401042bd857a)) (q (w 0x5ee0bd80208743 0x2821d4c8f50041 0x15dc07b40a18aee 0x48e091802081ef) (w 0x5ba1d8c93d0041 0xf64010416f8aee 0x71e2bb81c6876b 0x821ddc8df0041))) (q (q (w 0x214401041918322 0x4d609a8020877f 0x82030c0610041 0x1b401043c189da) (w 0x20e041802080db 0x26ca025c04b0041 0x15dc09743cb8aee 0xf3e4fa8020825f)) (q (w 0x820fac1f50041 0x6940104215842a 0x38e2bb80e2834b 0x821e9ca370041) (w 0x83c01042b18562 0x4f609e8020841f 0x8206ec0dd0041 0x7ac01040d381a6)))) (q (q (q (w 0x86113802083d7 0x7e2113c8a10d4d 0xf2c15841f98d26 0x158458842b1845e) (w 0x6ee0dd85fd0bf6 0x1b94239892d0ee1 0x1c145e8817087ab 0x12dc3b687230ee6)) (q (w 0x1b9400e877d09a6 0x285c470417188e6 0x1ddc07c8b0087af 0x285c4e8880307b3) (w 0x1dd40b883d705b6 0x134c21084af003a 0x5c63b8898d08e6 0x5c60b883d50efd))) (q (q (w 0x20ca1eac2870549 0xa421e3c1b9078e 0x34c1b8837f05ea 0x2d4c16886850656) (w 0x158c1e385fd06ca 0x148c509857486cb 0x7d419184c10ec2 0xd962b181b906ca)) (q (w 0x15d218fc1b9063d 0x20cc291831f0ffa 0x15fa18fc1b90ac6 0xa6458a837f05a6) (w 0xa663c687810f1e 0x231c2c08139017d 0x11741fe8299051e 0x1d8428780a10b2a))))) (q (q (q (q (w 0x92c19b88b30a46 0x158c2fe832b12e2 0x27fc0dc83650d0a 0x2fe2b1856f063e) (w 0x6e63c0808b06fd 0xd9405f8c1504bd 0x47c09f871a8533 0xb44463829905ea)) (q (w 0x2fc12f836b0656 0x4fc463429986ca 0x28414c86e901b2 0x2fc12f836b0656) (w 0x28416881b906ca 0x2fc12f835b0656 0x82409940bf86ca 0x6c4110810c81b3))) (q (q (w 0x82628f83be8373 0x1dfa12fc59507a9 0x110c25883a3103e 0x134c1f984210cfa) (w 0x1db43b98b8717a2 0xae44b3801d0eea 0x4f44eb877d106e 0x108c33e413d8eea)) (q (w 0x1df441b8a0b17a2 0xa6600e876d0ee6 0xf3c19784d511a5 0x110c19482990922) (w 0x5dc20e42d181f2 0x15b4169c4210856 0x156426a84fd0a1e 0x111c502431f92ce)))) (q (q (q (w 0x1df441b8299170e 0x1dd460d4299803a 0xc7c1d182990a46 0x1ddc07c877505a2) (w 0x7a209ec771027a 0xdec0f8800915a2 0xe8c19483430752 0xcfc10389670a36)) (q (w 0xeb43bb82b902e6 0x743ba813d074a 0x4f633f88d08013 0x5ce3b8847312c5) (w 0x11cc0b988fb07b1 0x7a63ba8803003a 0x172a0b7ca1702dd 0x29c414b877d16c6))) (q (q (w 0x133c257816f0efe 0x11cc3b884d30842 0x2f245b1813c82df 0x4f63be876d0ee6) (w 0x19b422184bb0745 0x13e40b781e9027a 0x5743ba876d0ee6 0x1a8c26783f302e2)) (q (w 0x1dc423984d3084e 0x5be3b884731256 0x14ac39280f306d1 0x221c2b9850d1602) (w 0x1a8c0b780c50eee 0x5c43ba8001084e 0x5cc3b8847309a6 0x5be0f48499003a)))))))) (q (q (q (q (q (q (w 0x12640b781870c25 0x1dc423984d302e2 0xe6424f416f83d2 0x1c920b9c16f073e) (w 0x4a4286814f02a6 0x12bc21386a3030e 0x11cc2698421099e 0xe6424b817302e2)) (q (w 0x4a63b8816f073e 0xb6a0b7cafd0985 0x9cc1378033044a 0x15ca0b8c1e3151a) (w 0x14fa0b9c421109e 0xb6a0f4c0af05b6 0x89652e8aa90462 0xe8a14cc4f11579))) (q (q (w 0x31a14bc495052e 0xa640b840138026 0x8bc16d8032818f 0xa5a019c26f04e6) (w 0x5c64fe88fb15aa 0x1ea214cc47313ad 0x1fea168c21311aa 0x282c3d3431f85fe)) (q (w 0x84c3c0433f8f36 0x22dc29d421385a2 0x1e412a88ac85a3 0x95659483a280f3) (w 0x3a1a1cb291065 0x2ca4005400f9652 0xd9659488e08017 0x200a1bdcb291389)))) (q (q (q (w 0x2ca426343999652 0xe8e5948700873f 0x76a1dfcb291519 0x2ca41c641db9652) (w 0xf1e5948412871b 0xed2062cb290189 0x2ca426443b59652 0xc2e594830a87ab)) (q (w 0x130a1eccb290901 0x2ca42d243df9652 0x7e594801e87c7 0x72a093cb29024d) (w 0x2ca460d41cb9652 0xfd6594840287d7 0xf4a0d2cb290349 0x2ca40f543d39652))) (q (q (w 0xf5e59483d683d7 0xa5a0b7cb2902dd 0x2ca40b842979652 0xfe648f801c82e3) (w 0x7040a885190505 0xe43498aff070e 0x1fc4bc801c8507 0x1dc40e082f915fa)) (q (w 0xbe614180390e1e 0x1e1c377813f07f1 0xe43b88adf06ce 0xbe4125841886cf) (w 0xe438783670382 0xa3c1b942f9870e 0x9bc3208505050e 0x1f540e087870dde))))) (q (q (q (q (w 0x2fc421830f0496 0x1c3c01c8771036e 0x92e17c83870506 0x1414320828f0541) (w 0x1bbc09f82f704de 0x1e1c162835f059a 0x7040e981511736 0xe438787710faa)) (q (w 0x92c17c83870656 0x26d40ec8b1a82a3 0xd8456f8b9b03a7 0xe1c17c824b02a2) (w 0x35c4b9843882a3 0xeb45808471088a 0x60c0bf8055012a 0xcb41e0817481af))) (q (q (w 0x7ec3834175829e 0x27cc0468a928497 0x1c34014860f056e 0x1c4437f828104fe) (w 0x1b7425a84730e16 0xed2046c69b0972 0xa1c4eb812f15fe 0xcac1c485e3146a)) (q (w 0x11cc2ef808d0702 0x1c3c25c86dd02aa 0x1c3c21384d309a2 0x1c7450f8ac30d36) (w 0x92c3618a2b0e12 0xcb4338849d094e 0x9241a883790692 0x6dc1d5408d8612)))) (q (q (q (w 0x143c43484fc825f 0x2cc5508715057e 0x6dc515822f025e 0xe240b2885e825f) (w 0xc8436e86c30e3a 0x4e454a81550942 0x92c3868709025e 0x1c2c38886ff0e1e)) (q (w 0x4ea046c08d0612 0x82c385412f83b6 0x2582105c07703b7 0xbcc5da88e9061a) (w 0x1eac08480028493 0x2c8c20f40038e16 0xe541c8838f0a06 0xa862ad82ae8507))) (q (q (w 0xa842a5836f16b5 0x82c14187b0855f 0xe3c583841e8417 0xc3b681e30722) (w 0xe10581db0eaa 0xd4c0d081570339 0x2b7c3cd41a183c2 0xd545ed41db8faa)) (q (w 0xa0e18585708417 0xade3668a030e1d 0x1342162c5b904a9 0x6c408242cd8846) (w 0x2ec402a8188820b 0xc48f897905c2 0x3c615c80f08313 0x3e213cc07f04f1)))))) (q (q (q (q (q (w 0xcd417bc0f305d2 0x82c1d142f98362 0xc941938ab107ba 0x7ac14e83a88417) (w 0x1c2408480d683d7 0xc395876b0f42 0x271c16a8a86861b 0x6e40868707041a)) (q (w 0xb560d881090e3a 0x148c01483ed04a9 0xbc417685db0c1e 0x91c1e7828705ba) (w 0x1c4415f84710862 0xbb600184e108e6 0x7bc0c3802b0791 0x1acc558827310fa))) (q (q (w 0x35c155807f0272 0xb54176818302fe 0x8ec0d88001003a 0x6a439e402b8006) (w 0x22b20cac1950336 0x9b41328ad905a6 0xcbc2878501037e 0x1ddc1d685d90bb6)) (q (w 0x11cc0ca802b0e0a 0x4141868001003a 0x11cc1c9801d0002 0x1fc0b785da8057) (w 0x2a3a082c34d12f2 0x27cc24d419b93e6 0x400e819b020a 0xae239802b069a)))) (q (q (q (w 0x1efa082c66104a9 0xcbc15240a5814a 0x267419b82a904aa 0x78c0f0819d049a) (w 0x2b445a283e7094a 0x156c0d8881b0542 0x1bbc15a87868337 0x1c6a0d4c6ad0e1e)) (q (w 0x282c0d442658522 0x1a9a132c04504ca 0x247c351803904fa 0x109c352869b027e) (w 0x6a402282651632 0x12e41ce89b684cb 0x117402e427d838a 0x5da02ec9f31422))) (q (q (w 0xa1c48f80f305ce 0x190409f890d15a6 0x109c58b86a50d36 0xacc26942a19632) (w 0x1b9c36f8181028e 0x12e44db84b50de2 0xa84268827d02b6 0x56e00181a9008a)) (q (w 0x18140ff86110081 0x51c08380ad0156 0x242c15583fb019e 0x1b7c34c866d0112) (w 0x45c36e86f10dce 0x11ec268815b0bbe 0x1140d484d308ea 0x1abc04840418006))))) (q (q (w 0x41c080808f0d3a 0x4fc4868ad31216 0x2243b340918006 0x1e2435287270052) (w 0x1c22048c0030122 0x1c14307803904fe 0x1c4437f828f0516 0x31c2968074819f)) (q (w 0x1c1411e821d052a 0x6c06782e10626 0x2b40558019007a 0x50c0af81610c1a) (w 0x284400082590282 0x18ec37f87070726 0x198006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,67),(2,14794586003383372562438),(4,71031254910872691935535127),(5,98967590600839),(7,98967590600843),(8,100617394946216),(9,127006479409216),(11,16617134962784302054722305309299359754),(12,37362456987495950352457024184469931934517253251086),(14,1491030),(15,851283145655648413),(16,1121525515335147634),(18,9335174024610325127337),(19,74961887160650264221007992),(20,123314123386405015691821122),(21,616563659883116681634249449561),(22,106115489833105),(24,1116995523670302840),(25,1040434330005192819),(26,134702725259445),(27,1121499123834839191),(28,1581239),(29,436896997979709457),(31,5354774034573095824041765148688390),(32,6862891441084126855196),(33,891353100303295315547496448070),(34,1523798),(35,436897548205285398),(37,134155587002482),(38,136904701452441),(39,9298280512273448853643),(41,16711811241),(43,16980467920),(46,9335174016365463994384),(47,100617260572810),(48,6899906538517925388402),(49,136901882732717),(54,136904701288562),(55,9334597487985141751864),(56,1058470169931014317),(59,1425454),(60,95118293074061),(61,12952453150),(62,100617394970796),(65,9298280538115193053298),(67,102816082665614),(69,9150449853955188408377),(70,1121499123700588574),(72,460557219522736807413108957213),(73,1053944579130990631),(75,106115422871720),(80,139101174341747),(81,12470512452018630737938),(82,126454038577241),(83,56630687612942),(84,1134992874514653270),(87,129208119845033),(88,16711999714),(89,1135044011000389803),(90,66496823744058005826723980),(91,842266599142613106),(92,1139531664017686696),(93,2398342472750273388566),(94,995394484165582994),(95,16979959863),(96,247607957531442168561255333919),(97,1115127105272572548936901141727481802067623942),(98,788216256721461387),(100,106115422871725),(102,129205167054990),(103,1012669710929700496675698884625),(104,824242854582894678),(105,105563586183232),(106,1810649),(107,34458186280145569393664022),(108,70427898675125208245993606),(110,100617461874802),(112,1053956674497667241),(113,544749838977813500052443857011),(114,136355281420461),(115,9297843628468534108191),(119,102815947284495),(120,9187537022178641125490),(123,837770147750289523),(124,12215058455),(127,1053968764360220768),(129,16711999640),(130,1121523315305513164),(133,1134990677303369817),(134,1035927981598785704),(140,1134992877668802648),(141,16617317571326146502109417614034034703),(142,864776898751496253),(143,9150404801458388541468),(144,1121523313359052973),(145,102816619348082),(146,9187451394952520015931),(147,8633913996644156039340),(148,119309226369078),(149,463919145969704991),(150,9866182799),(151,1121499123834781831),(154,124257364779122),(155,1058470169796796589),(157,136901748514982),(158,41209759577400026866266857915778924598),(164,66528238829649),(165,3288653839),(166,824191721117311002),(168,128655813894240),(173,138550948626576),(178,20771215915279992976898767254022496282),(179,1053956674497667238),(181,16980476092),(183,1049437680969285774),(184,136904701583504),(185,1135044003617357905),(186,66497598520821549441900658),(187,819734300642762767),(189,124257498996850),(194,6456626168415813623830),(196,282276625233713352284165029894),(197,16980467900),(199,130304208887976),(200,1139547610090717298),(201,2332724718724998253256490438705158),(202,15435751459),(203,136902889250969),(204,31738066224962816346259490),(205,129204898619565),(206,91819019944070),(207,94018043199622),(208,8670987630975894544551),(209,124804368777350),(210,76473745587108476802629746),(211,66498890031615083761713286),(212,102265051545696),(213,2028471242300489109506482273075206),(214,95117554827398),(215,99515601338502),(218,1116998272918429726),(220,1035930730847658157),(221,1139531665427103925),(222,194621209362531),(224,138554170474685),(225,1116971880478400527),(226,138548129792015),(227,136902151053427),(228,1134992878205673552),(229,98967590600871),(231,79171279904790),(232,10847144907794660253702),(233,1053969318881386665),(237,102812659482688),(239,15503646895),(243,127005875183751),(244,127005338443891),(245,9150643533480057020530),(246,1035923583082487942),(247,1035927981128999046),(248,134702188298408),(250,1139547609687761010),(252,16711999681),(253,12953542686),(254,117270416639048001968898082),(257,15503851721),(260,9335174024612338540658),(261,465521978510487084133728239750),(263,1058472917166243954),(264,100617461899411),(265,1135012671697158205),(266,1139531664151781490),(267,1058470170803470504),(268,544988887131889689),(269,837753100084912186),(271,702645111263797276),(273,96218878427275),(274,571981194963987978050478325875),(275,9150449851753615007760),(276,824258249356419210),(277,1044888445837303838),(281,1035927976699158551),(282,100617462112370),(283,128104312660038),(284,1053944578930204810),(288,1135044010798555251),(290,1058448728716075162),(291,124258908258418),(292,3210026235240525324313),(293,12952485918),(294,136355281420456),(296,1035927975759634514),(298,14228750536),(299,517946396297633818),(301,11408760847),(302,1139547609016713330),(303,115456573587507),(304,139100771688602),(305,819734302857355290),(306,136351925371024),(307,936815248785547289),(308,128104446287894),(309,846779546028269711),(310,136903426154641),(314,136905640812658),(315,1121523313359118505),(316,1121515066216488975),(317,35737282355225),(321,15839428753),(322,16979959965),(324,1058448728917401770),(328,1116994972639232031),(330,9335174016363987919017),(331,127008157368520),(332,16711999577),(333,463924093771718670),(334,139104664068210),(337,8634112154473641828406),(338,134154512908402),(339,102816619585650),(340,100617327632498),(341,2080555025),(342,1035927981263224985),(343,8670879542385613070506),(344,581888342461598770553766887558),(347,83569326612506),(348,129208120270962),(349,12470512452569527910470),(350,1058472919582457970),(351,126449676247070),(352,136354877718608),(354,1121531011081502901),(355,842271545871089778),(356,102816082665638),(357,842273747377692807),(358,6510313549),(359,100615717068947),(360,6457108101408993591370),(363,842273747645841542),(364,136123914217843325402955460236213286543366),(365,15705333875),(369,124808731189362),(373,102262702284858),(375,391845605254864921),(379,11141316631),(380,9187451419145802760215),(382,35738087759897),(383,138546787590233),(385,129204361732238),(387,14831853585),(389,14228791441),(392,1053944579131539622),(397,134705409843314),(398,136351924822074),(399,138555109113945),(401,139104933027954),(404,14295916658),(406,14161174642),(407,136905641074802),(410,1121515066015146098),(411,15436898419),(412,100617059377291),(413,129204361502859),(414,1017928977057505394),(415,1116998266543276096),(416,1121523314097250473),(417,16980353224),(418,139104060350578),(420,102816284008587),(421,9335110968169905864818),(422,136903694655602),(423,1139547059932209267),(424,1121520564580032626),(425,129207784300683),(427,6899902034917157068915),(428,68311208710241123220471862),(430,134705007009907),(433,846779544618819698),(434,139103993274572),(436,6235706646178032672913),(438,96218677125259),(440,1116992767508578334),(442,136355214311597),(443,102816619225202),(444,1121511768487010418),(445,14832697501),(446,111612175663243),(450,37480390175748646505087004),(454,1139547610761724018),(457,139104932790386),(459,14794739153262386675778),(460,136903761952921),(461,1121520564311597170),(463,139103053611165),(464,1139547610761543794),(465,98968060395688),(468,1099007517198532722),(469,139104932429854),(472,124257096065138),(473,47831910178841),(477,842273747041992818),(478,12282355881),(479,98967791960232),(480,115461405974642),(481,1121525513791635486),(482,6442901527),(483,98967590625448),(485,6899902032168378056819),(486,517972787932479526),(487,1121520566325100658),(488,16980467913),(489,1058472920589369458),(490,1058444880223993998),(491,9335174026811630362832),(492,547217860042301974545221910664),(493,127005338247303),(495,810744151738220686),(497,842273747042107549),(498,1067481767030939687),(501,136904768585881),(504,544999332492271641),(506,842273747377684630),(507,47832447049745),(512,12953264273),(517,824254950485975175),(532,123314123386405014953541657),(535,1121515066753458342),(539,170157800778008366903696169689291595825158),(540,1522279351851835410),(542,53332153073689),(544,819734303528910902),(559,100615112966278),(562,56523849499723059985375257),(581,842269349196734603),(589,819754099772031030),(597,76473745560071485338746966),(605,15503794321),(607,139101979648157),(614,127555094290574),(620,517946396431925270),(624,15705358563),(631,8121000024),(633,5756068745971576832017),(648,111061009932371),(651,15503851689),(660,1139539913509134511),(670,139103993348301),(723,13724936103172250435636),(745,9187451429043353919642),(746,1139544862049657005),(768,14351864145614343323654),(770,14499438098204019736582),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(792,6241755206),(794,517972787932618790),(814,14942313105852063088706),(815,15052993570294320398402),(818,3187027),(822,307039356319737415769300418588),(824,80273610948638),(825,1035908187906162790),(840,1116972981198831736),(841,16980582593),(864,810742502202212376),(872,100617059377302),(880,10201538649),(914,819735405792378934),(916,837768498281513018),(921,98967590600790),(923,80273610948704),(924,544992186270933014),(930,123615875086320927760302090),(934,1135006073687965820),(935,16711999569),(943,15772287149),(1004,1035926881885814886),(1026,1058448728514674830),(1027,100617059246215),(1036,129758144094347),(1038,30238650343438),(1044,1134987379708313724),(1050,136345415245854),(1051,136351656386614),(1053,1116998272918749241),(1054,14315123807345938333762),(1060,129205167055014),(1063,1135044010932404326),(1068,1044962120432017583),(1069,1040432130981970062),(1073,842269348726947979),(1074,1103484725191131290),(1076,1053905541636317214),(1082,102816082436235),(1085,100617059377294),(1090,102816619372691),(1100,139100771688603),(1123,517946946456313882),(1125,1035876298645553174),(1127,16980467944),(1133,1121515061384069190),(1140,47830836396057),(1144,563016481593032760),(1152,114357330182200),(1156,134702725243050),(1159,3154370586),(1162,16644243545),(1165,2028456387322249135360833805762570),(1167,47832447049754),(1168,396364600662482975),(1172,247725470584586255),(1174,68725987016733),(1175,106115422724249),(1176,14831853656),(1183,136904701575337),(1188,136905574113496),(1193,134702725243034),(1196,108807751447820059793752134),(1200,391843957598208031),(1203,15772434637),(1205,11677196310),(1206,12953297041),(1207,139104865796269),(1211,9187577554025263325362),(1212,47832447049742),(1214,96218677207186),(1216,139104865837273),(1224,1058466872805515403),(1235,53332153016342),(1236,623992811276126011666770133146),(1239,123615616849935886723506194),(1243,702630267856855070),(1259,16711999704),(1263,9298275991628773335127),(1265,116004383023126),(1267,842273746773524627),(1270,842273747780214938),(1272,1139539913106366621),(1273,16711876777),(1278,15503925449),(1282,56630755123282),(1285,66526963753040),(1288,139104932790453),(1291,9335174018565091754189),(1293,842273747646120104),(1297,123615100291544634567647238),(1298,68725651284021),(1319,114912589840528),(1324,127005875363990),(1325,6567734513308464062525),(1326,788210208669253766),(1329,35738087718941),(1340,56630687957006),(1341,3154370582),(1343,16980582430),(1351,98967590600734),(1352,103366643802285),(1354,102816082641051),(1358,824256600088977543),(1360,138554170474668),(1362,12953297049),(1363,102816283992218),(1364,127008760971398),(1366,126456722677824),(1368,842269349196808334),(1373,1058470170803527855),(1375,127008761045127),(1376,96218610016391),(1379,1053925882802675799),(1384,129207784300717),(1385,32437673631758),(1388,130303873360038),(1391,16980123835),(1393,5906235422),(1401,11745411211),(1403,869298643206905886),(1408,56630755123222),(1409,15570501721),(1412,15772262570),(1418,517972787999858726),(1419,1134986279256858705),(1423,57181517570086),(1424,11745214503),(1429,1135033558256771143),(1435,1121523862846480534),(1438,1116991675178483832),(1453,124806650757288),(1458,123615100178952994481725446),(1462,102816619511955),(1477,517946396499173398),(1478,1139513522210095258),(1485,98967590600800),(1486,8633913992245572591751),(1487,102264782405655),(1496,391843957598109727),(1497,6442835983),(1498,35738154885145),(1501,16913473705),(1504,6442835990),(1508,122408351372412926619615298),(1511,123315045737123898500644930),(1512,8120967241),(1514,837770148085809267),(1552,1139531664621674667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x183c18a823f0631 0x6e38886ff019e 0xa0454780a10e11 0x1ea00dc01b03e6) (w 0x298c0b18709118e 0x6412b801b015a 0x6638383931422 0xa4c12b85a70b01)) (q (w 0x21430681930282 0x197434680190102 0x1bfc388869b0052 0x10425b80910e0e) (w 0x11cc23d84750726 0x6a402284d309a2 0x56c2ef82650b8a 0xd0c50b40198006))) (q (q (w 0x109c02e84930732 0x6a40ad80190842 0x13cc36e401984ca 0xaac5698b9e8037) (w 0x109c21e403d8112 0xf4020c70f0d7a 0x6e00c80450036 0x1a9434d82ef0d31)) (q (w 0x11400c801b0d2e 0xf653f871c8037 0x176198813f0299 0xc5c106825b15a5) (w 0x7203ac331027e 0x81c09d407b8466 0xc48d40818bb6 0x25e403f80cc810b)))) (q (q (q (w 0x11bc20a84d28123 0xf64024837a8143 0x126039818701c6 0x108c1d6863109a1) (w 0x1834319802903a2 0x51c04a80a10c16 0xc53d817f0306 0x12056c1f70157)) (q (w 0xc30640058006 0x33e0018744818f 0xe5a071c0030cd9 0xc32e41178006) (w 0x50e001883c8283 0x18020adc0030cbd 0xc302415f8006 0x58e00189ae82c3))) (q (q (w 0x2d920d4c0031445 0xc5e441d18006 0x7de0018bce83e7 0x10da0ffc0030851) (w 0xc061420d8006 0x5e00180168187 0xa2060c0030181 0xc16c40298006)) (q (w 0x5960018164843b 0x35a08dc0030235 0x97c16e40038006 0xcac0fe40d78b9e) (w 0x4e01c801283fb 0x2c5211ecb9d0621 0x1bf211fc50f037e 0x1c7401c87a900ea))))) (q (q (q (q (w 0x108c1c28a0484af 0x5742678a0b084a 0x1f543f282ff04ae 0xe8a0aec309008a) (w 0x43c06d82a90092 0x314414805f0452 0x201c3ea8b171776 0x11d407140db8002)) (q (w 0x1344269863108f6 0x95e07d8b0081c7 0x38c06d86db0216 0x1ea43f280750dfa) (w 0x1143ea871d0072 0x99c3fd40db8612 0x2c040b940e38842 0x42c01c87a901c6))) (q (q (w 0x134c02286db01f6 0x212cc3090216 0x2cac06d425f83be 0x13c1a440db8fde) (w 0x201c09d8885033a 0x36c3e342658002 0xedc427885881b7 0x1e5406d84f9009a)) (q (w 0x136000880704ca 0xcd424889fd052d 0x9cc170823b051e 0x304178814b0186) (w 0x1f9420087a90176 0x23c03f87950e96 0x1dfc0848183012a 0x42c05040c38f8e)))) (q (q (q (w 0x1f540c181c50186 0x1f1c38e877f0212 0x1ea417880aa8143 0x514200896105c2) (w 0x5fc08586b9051e 0x1fbc58082ab0006 0x1f543a587e50142 0x1f1c38e877f0212)) (q (w 0x1dfc084896b0f2a 0x39a050c7c70e3a 0x1c74055c0770002 0x5cc21e40c38f8e) (w 0x2c043f740db89f2 0x1b6c08580db01cf 0x36e38e87c70212 0x8bc0e2c9f30219))) (q (q (w 0x6fc1f082d084fb 0x1fc04780950326 0x60c23884d7079a 0x11cc015827d0fea) (w 0xaac35c84010256 0x1d2c3f287ef1656 0x9fe3bf8109134e 0x1d342ec81f110c9)) (q (w 0x60c09c807f010e 0x42449f871d02fe 0x1dfc061871d0f8e 0x11cc0b984d283e3) (w 0x36c13f84f903e2 0x1f1c3bf80a10186 0x4ea050c7d50e3a 0x1f1c07d80e703c6)))))) (q (q (q (q (q (w 0x30c1d980768187 0x1b6c08582590f2a 0x1c743e380a1009a 0x2ac3e3404d8faa) (w 0x1b6c071843c8143 0x2ae01c87a90f8e 0x286c07282531521 0x1fec0ae82e70f2a)) (q (w 0x13405086d10fde 0x21d422f40c38e3a 0x30c4038795021e 0x1fec2698b1702ba) (w 0x13418f80a10156 0x30e3f7871d0faa 0x43c0888af31051 0xb0c121819881b7))) (q (q (w 0x17441bf8383084a 0x2962071ca0b0b9e 0x2ac06181e301b6 0x1343ea871d0142) (w 0x1f1c3a580e28143 0x1fec3ea877f05ea 0x13e4050804d063e 0x134c2008b168157)) (q (w 0x108448040c38faa 0x1b6c17d80db89a6 0x1f5405587a90186 0x1dfc026831f0ff6) (w 0x1ce43f740ab8142 0x2843bf81090156 0x1c743ea804d0ff6 0x15ec236404d8f8e)))) (q (q (q (w 0xbec07e83f105ba 0xee41f981aa8143 0x10f426780550046 0x3f4236881d123e) (w 0x30e5ad82168157 0x39e1a381650701 0x107a0aec1bf0799 0x78c5544165875a)) (q (w 0x106c1f784d082e7 0x9dc01241998846 0x6ae0408294804b 0x30614789290181) (w 0x79400f826b0415 0x2540d4401f83b2 0x2ae055892083e3 0x16602c805b0a75))) (q (q (w 0x1c3c3b880bb0f0d 0x119c0b140bb8f36 0xd740b541638202 0x5ae48a83230ac6) (w 0x1b140b580630bf9 0x42c48a80bf0ac6 0x9a458140bf8d9a 0x6ac35e80f902d7)) (q (w 0x11cc2db80bf0d82 0x1764366810b122a 0xb5a05fc473122a 0x7c4067404f809e) (w 0x4940a681f7028e 0x1b3c01c86c90666 0x2b2067c6cb0d7e 0x247c5c582e1028a))))) (q (q (q (q (w 0x33c36280f9051e 0x1b2c35e86bf0d9e 0xd601a85d8815b 0x2b1c33f83ad0085) (w 0xa643af8141014a 0x1b8426884210846 0x27cc36084750d9e 0x2fc056821b006a)) (q (w 0x245436686cb08f6 0x88403b404388e6 0x1aec0b183e314f6 0x10c25c81f70996) (w 0x1b3c01a89f30d82 0x2b410d86bd0d7e 0x2454365847b017e 0x56a021c6cd08e6))) (q (q (w 0x87c0e481d10846 0x174c0b586c0819f 0x25403b8ab1019e 0x25e453d813900fe) (w 0x10c36280f9123e 0x245423980ad0436 0x11ec23a86bf0d9e 0x177c36586bd0d9a)) (q (w 0x19940514043817e 0x132c0a1808502c6 0x51409284b503ee 0x1b24199814d028e) (w 0x1afc36784730072 0x1b2c366847b08ea 0x245402186bd017e 0xb340ad40a38d8e)))) (q (q (q (w 0x60c04a81a903ee 0x1b1c05180f902fe 0x11ec23a86bf0d9e 0x1af405f86cb0d9a) (w 0x554073821e8147 0x2b61538aa70272 0x1b2405680810d81 0x1b3c2398039069a)) (q (w 0x245405f86cd0d7e 0x1a5a051c0a30086 0x245435e82ab04da 0x176419780a301f2) (w 0x10c239834d0d82 0x10840294043922a 0x3e40b58042815b 0x72021c6bd0146))) (q (q (w 0x982051c045006a 0x1ccc08580bf9132 0x7402280810146 0x11cc48a804308fe) (w 0x55c0ac81ac819f 0x183a027c04f154e 0xb2c0ff807704f6 0x1142688a250846)) (q (w 0xe43cc87bb0e62 0x39e11d847f003a 0x26448780f50419 0xf8c110807714f6) (w 0x5407380a90996 0x1c3406785df009e 0x1eec05180810e66 0x123400e80450e62))))))) (q (q (q (q (q (q (w 0x10c48a847308fe 0xdac610825a802b 0x1c3c50884c51736 0x77c1d680a48133) (w 0x26402681250c62 0x25403b80c702b6 0x29ec3778147028a 0x1e1c03a817f0306)) (q (w 0x1f2439a891508e6 0xe43cd84790906 0x1ee4021870f01f6 0x28e07781828133) (w 0x26401a80a59736 0x2454239870f01f6 0xd600a87b90086 0x76c17984650e1d))) (q (q (w 0x1e6a054c7710f72 0x73c37780c792da 0xadc0c1813f0182 0x3f43e487350f0e) (w 0x2a2067c70f0f72 0x1ee407e82dd050e 0x2a63b881db05e6 0x1e6c2e9811d1769)) (q (w 0x24455881511736 0x60c03b813900fe 0x33c0548bc1056e 0xd43b880fd0e1e) (w 0x1ee4021891508e6 0x3ec0b54035802a 0x543dc80350e1e 0x5404c40358086)))) (q (q (q (w 0x1ab412480c68123 0x60c09f80890dde 0x1ee438780fb056e 0x5ac04840898f0e) (w 0x1c3c07d80890ee2 0x22600a87b90086 0x10c38780fb0149 0x2241a680150f72)) (q (w 0x5ac2398915006a 0x1ee4021870f01f6 0x254c2ec4015802a 0x133a021c139006b) (w 0x23c43e3806f80de 0x1f143dc8799060a 0x11c38d40898072 0x108413340918fa6))) (q (q (w 0x266571871b0e12 0x5c026806f0e69 0x296277830511e2 0x15405280131559) (w 0x23a40c1846f0122 0x22401c809901f6 0x11c3b84089802a 0x3e404880a10e0a)) (q (w 0x22600a8089003a 0x24618282a708c9 0x3ec58081df0fd9 0x3ec4b587c5002a) (w 0x1ba04cc7c50e36 0x296c1bf40a1860a 0x13449686ed02aa 0x11415380150142))))) (q (q (q (q (w 0xe43cc83050112 0x178c1bf40a18132 0x1e82052c4cf0b9e 0x862054c70904ae) (w 0x4c05440c7802a 0x5404c80a1018e 0x25410e40138072 0x60c0bf82010486)) (q (w 0xc142e8838306fe 0x1c3c07d80910f0e 0x1f2439a8089002a 0x4c3cd87d30f72) (w 0x278c06b40138072 0x5402387048123 0x26600980f9003a 0x1f843a380ab0e35))) (q (q (w 0x2a617d80908143 0x3e400e80150142 0x26604c80130112 0x2643b880a90fa5) (w 0x74044801501f2 0x5402340138026 0x4c36686bd0d96 0x134c21080568113)) (q (w 0x26600986cd002a 0x165c050c14909a5 0x1b3436c80150153 0x85a063c0130157) (w 0xae40ee83a9094a 0x35c58f86d281af 0x8d405085950b8e 0x5417b82e7037e)))) (q (q (q (w 0x31c36686cb0db2 0x4c07980f9009a 0x22404c804d014a 0x1b2436c80150d9a) (w 0x11c35e40898026 0x1b2c366803901f2 0x22604480150026 0x15cc2b182070171)) (q (w 0x12bc17482e70ae2 0x133c07980f90842 0x1b2c00a804709a6 0x26600986cd0d7a) (w 0x4c04c80ab0db5 0x6f402c81808143 0x4041d68415010a 0x1af433380470576))) (q (q (w 0x12c40f981170cee 0x134c2678423084a 0x1b2c35f86cf002a 0x26436d80a10daa) (w 0x2ec202cc0890026 0x16436640858296 0x12bc25540138026 0x5401284cf0146)) (q (w 0x1ee4022801d0026 0xd9404081ec804b 0xf3202cc53d0a52 0x1f042698183082a) (w 0x4bc09d81bf00b2 0x740098015017e 0xcdc3df87b9008a 0x2b450d4025804a)))))) (q (q (q (q (q (w 0x5405f82e709a6 0x1ee4022801d0026 0x15c2012c02501e6 0x5541f189ed031e) (w 0x134c37684211776 0x943e387b9125a 0x4c00a801d008a 0xc04074803e804b)) (q (w 0x1d417e86170c22 0x58400b82ab074e 0x1f243cd8787000a 0x10d421980470e6a) (w 0x60c011805508da 0x9407d846f02fe 0xb6c0b94005802a 0x28c06687cd025e))) (q (q (w 0x1fc5d980771602 0x540028183008e 0x1601280fb0026 0x1e6c3b882f3002d) (w 0x11c02a87350f92 0x3ec002817f0306 0x44a002c015004a 0xcb42ea8123025e)) (q (w 0x4c191825d0742 0x5e00e8045054e 0x44c5b6806112d5 0xa9c009812f05ce) (w 0x13a011c01d008a 0x4c00b802306ee 0x48a00bc01d008a 0x74022801701e6)))) (q (q (q (w 0x8d44bb4005800a 0x5e00882750736 0x12941e983cf0209 0x40c009402387ce) (w 0x2c0402387cc804b 0x3ec00a8025007f 0xde45cd4005800a 0x13e2368431008e)) (q (w 0x4202cc52101e1 0x85a030c13b03aa 0x8e02c82b90046 0x4c00a874f09a5) (w 0x206002870f00b3 0xbdc044c237166d 0x4c00a8b0101e6 0xafc04ccb0101f2))) (q (q (w 0x1400a870d0e2a 0x21a44ac40a18102 0xf40f983c30cfe 0x133c2698421084a) (w 0x1c3c00985c5002a 0x1c3438a82bf0e22 0x28604080050142 0x4c00a893103e9)) (q (w 0xaec3328142814b 0x134c31884b1084a 0xeac00940ab899e 0x31e055871c817f) (w 0x1c443878015017e 0x31a05fc70d057e 0x1c4415f80bf014a 0x1400a870f0e1a))))) (q (q (q (q (w 0x4a002c0810142 0xb434d40818d26 0x11c4db8af70082 0x7407c8015099e) (w 0x25c067402d8072 0xb45e0877100ee 0x4c040804d0482 0xb6002803901f2)) (q (w 0x9cc18180210395 0x1fc03b81510682 0x24840c18a7b074a 0x5402c87710e1e) (w 0xe407c801d0026 0x232a010c02d000a 0x7400a802d807e 0x2aa020c03901f2))) (q (q (w 0x16601f8711057e 0x1600280210081 0x11a010c3290549 0x16c0b2404181f2) (w 0x28140c9808f0302 0x134c0838631084a 0x16e1d68b01099e 0x5435e80250da6)) (q (w 0x1b3436586bf0d9e 0x5c0204077800a 0x1af43658013002a 0x5e0db81b3000a) (w 0x5c36983ad0131 0x5e00286cb002a 0x108425783d70db5 0x134c26780ab05f2)))) (q (q (q (w 0x1b3c00980151602 0x1b0400286cb075a 0x1b6a020c005002e 0x5402080a50156) (w 0xeb403b86cd0d9e 0x1436580250da6 0x1b6c02981a48083 0x133c0558421095e)) (q (w 0x4c00a84e109a6 0x1b2c36983ad0d9e 0x5c0128041000a 0x1600286cd00ee) (w 0x1fc431888508bd 0xca009c0050306 0x5600e804503c6 0x79c52c810f0449))) (q (q (w 0x140c1807f10b6 0x3cc52c401783c6 0x5e0028001002e 0xc9408d81fd0ff5) (w 0xa7c37d815f171a 0x7940ce801f0196 0x1540f4827307be 0x2ac43a387e1012a)) (q (w 0xc741ab813900fe 0x1f843a387a70182 0x4e44bc810908fa 0x5400b8837123e) (w 0xe0a00fc0050002 0x25e441d879b010a 0x5c41b801f004b 0x20d40028001002a)))))))) (q (q (q (q (q (q (q (w 0x7e0028001002a 0x6ec0af8051034d 0x158c221849b0286 0xd3c1ed857104aa) (w 0x4f4351804d0976 0x1dcc5e881e9084e 0xfcc3be81290e46 0x4040838421095e)) (q (w 0x11c26984cf0212 0x5c27c80050002 0x9601287708067 0x5400f80170066) (w 0x6d200ac0050002 0x1c6c38780db03be 0x7c0028001002a 0xd455883de802b))) (q (q (w 0xce14c8014803f 0x1e1c1f68399003d 0xe9c06083410326 0x1f243b883a5075e) (w 0x1fc02a879b0e6a 0x11c237846d0272 0x14000817f0306 0xcc00b801d002a)) (q (w 0x42409489d6806b 0x5c00e8015006a 0x1d3c01984d2802f 0x5600b870f002a) (w 0x1402280d107e9 0x7545ea4017803a 0x27c40240338e52 0x8bc0d083f50816)))) (q (q (q (w 0xd4c00282290066 0x33409683ca8067 0xd61178abb0952 0x29741ea810f0da1) (w 0x201c04f80050452 0x16a020c353000a 0x8cc028c8370ee6 0x1560ca818312f2)) (q (w 0x5f40e1847d007d 0x10403bc26300aa 0xcdc1a98375002e 0x2060028001002a) (w 0x92019c0330069 0xcdc00280010082 0x10600a80810f72 0xbac3c4872700b5))) (q (q (w 0x5c3c680818f26 0x419b835306ea 0x37c1b44085800a 0x9144d482b1021a) (w 0x212454a809d0342 0x141178529019a 0x1e1a047c37506a6 0x8a403e4085810a)) (q (w 0x2661a9807d800a 0x1dda050c10909b1 0x6540df80a100a2 0x402a807f04e6) (w 0x5c028c015000a 0x23c04c808506a6 0x5419b804106ea 0x26401280050002))))) (q (q (q (q (w 0xcdc1a98375002e 0x1060028001002a 0xb1202acad10131 0x2161f585d90a46) (w 0x14a41cc826504f9 0x26619b8967000a 0x2863bb83f70d65 0x29635181770535)) (q (w 0x1ddc11980c112f1 0x2fe0ca87a10fae 0x65c1cc8085077d 0x2164b380050002) (w 0x14000804115a2 0x2020c015066e 0x5419b800500aa 0x6d423e80da80ab))) (q (q (w 0x10402a870f0e36 0xcdc5688085008a 0x1060028001002a 0x23a019c3090065) (w 0x2b4402080330132 0x5419b80050002 0x8a407b8b3c8067 0x3143594041800a)) (q (w 0x17421382290dea 0x1e843c682c10fb2 0x15600280010e2a 0x20602280810e0d) (w 0x3140e1829b0d6d 0x14020871b0522 0x5741744041808a 0x1ce402d80f30e2e)))) (q (q (q (w 0xeb4020847d09de 0x3dc02a8045032a 0x5401980050002 0x1acc213803a8083) (w 0x19cc02e86f5018a 0x1438a87a10f1a 0x8dc217403b808a 0x22417440558bb6)) (q (w 0x154239802d01e6 0x44108803b075a 0x3dc40380450082 0x4600a80050002) (w 0x1143f6847d0151 0x54008896f009a 0x6fc138807f014e 0x1140728ad9049e))) (q (q (w 0x140008011002a 0x1acc18381788083 0x17c075804900f2 0x3408782cf0dea) (w 0x1e843c6803b00ba 0x6dc00a88070e2a 0x10400280630002 0x143c26640418022)) (q (w 0xeb4053850100fe 0x2f540df80410093 0x140008011036e 0x24c1e64011808a) (w 0x1f3407f83ad09fa 0xcc00a80110f9e 0x460028001008a 0x5c19c8a1b0691)))))) (q (q (q (q (q (w 0x70200bc0050002 0x884137835b047e 0x1efc3e080171522 0x9a00bc0050002) (w 0x9e348822d02b2 0x1841a4819f1211 0x11f401380370bb2 0x43c088802d08e6)) (q (w 0x1400083f501e6 0x94c13280e4804f 0x9c0028a9106b6 0x5e0028001002e) (w 0x3cc08880130e1d 0x1cda009c0050002 0xfd44f382cb15e6 0x4e00280010026))) (q (q (w 0x1f3400981bf0c69 0x4400b87b90f9e 0x1e32008c033002a 0x4e00e8715017e) (w 0x7404080510e35 0x5e00a80110026 0x5c4f981ef04e5 0x14000847308fa)) (q (w 0x1c008801d002a 0x1444128402780ca 0x1a40358027099e 0x9e00a8011003a) (w 0x3c07680d90bb5 0x11cc23e801713e6 0x440068115003a 0x9c1b6801b000e)))) (q (q (q (w 0x12b2003c0050002 0x944257843106fa 0x6c0a98007099e 0x14000802706da) (w 0x1e00a8011003a 0x11cc23e81c5002d 0x7400a80050002 0xcc00382390022)) (q (w 0x1084070810c801b 0x1c11c800d09a6 0x5400880050002 0x1fc53c40078066) (w 0x4c02481bf04e6 0x93c2b88421003a 0x400381b1055a 0x1e0088015000a))) (q (q (w 0xf1438780c10305 0x1cd43e487870ee2 0x1e00880070f36 0x1fcc1d68b210799) (w 0x1400087ed0062 0x10c48f400d803a 0x7438a87770fb2 0x4e403f801e801f)) (q (w 0x236a009c17f0306 0x4c23381090546 0x2a3a00bc473003a 0x3c00b801f811a) (w 0x11cc23e800d13e6 0x3e00e80050002 0x9e084872300b5 0x13bc01381b501b5))))) (q (q (q (q (w 0x74016807b001a 0x1c00880150066 0x4243b98026801b 0x10840068053003e) (w 0x3c01684d300f6 0xcc00a80050002 0x6e40038011003a 0x1c00880050002)) (q (w 0x27cc00b400d802a 0x1c3c012812b08e6 0x1c00280010066 0x1f34008801d0ee2) (w 0x4a003c015001a 0x36084897904f2 0x12007c92108e6 0x100400c40118802))) (q (q (w 0x72c5544013800a 0x2a94002400b8016 0x1c00bc013002b 0x1c0f48097003f) (w 0x1da013c0050002 0xd404b8151038e 0xcdc01c801d0022 0x9c00f80050002)) (q (w 0x7ec00f4027800e 0xb92003c027000e 0x7e00381e3046a 0x822013c00700d9) (w 0x7d425f839f0732 0x17ea016c007000a 0x1c0bd829d0096 0xaf455f819e8063)))) (q (q (q (w 0x7ac1a984a5065a 0x1400080070572 0xc2c05c80208067 0x2a842b98343053a) (w 0x47a010c1b7000e 0xdc41bf808b00ea 0xd6109800701a6 0xc4401085050062)) (q (w 0x400f81b70976 0x9c00280190066 0xc61a282828043 0xefc01bc0070ac6) (w 0x2a020c0050002 0x10401a404396b6 0x1400c800103be 0xdc04140358042))) (q (q (w 0xd40118037800e 0x1400c80210086 0x83c1884021800e 0x1c0d881d91582) (w 0x6401080050002 0x131410a4021800a 0x20dc2204035800e 0x14623e80468097)) (q (w 0x12c08489790386 0x400f804b808a 0xccc1b84053800a 0x14c383870900ab) (w 0x1340028001003e 0x6ba01ac021006a 0x12ec1bd823d02ea 0x6dc01a8187018a))))))) (q (q (q (q (q (q (w 0x14000802101da 0xd60138033000e 0x1c3c084883b0175 0x400f80350ee2) (w 0x7e0138045000a 0x80a013c25f0009 0x12bc1bd84d10842 0x12c02a8706806b)) (q (w 0x1a9c213833e8097 0x2d2025c0450096 0xf6c01a81ad029e 0x12c0c38073018a) (w 0x14000804d0042 0x7c0218027050a 0x9c012404b8042 0x12e022804b0e1e))) (q (q (w 0x27c03380350959 0x25244be81e50636 0x5c4059812d15b2 0x2c428c84cd0ade) (w 0xb400380050002 0x10c01080070046 0x8c01b804b003e 0x12c00f8043000e)) (q (w 0xaac01b86ac8043 0x843b8870f0212 0x10c0258023004e 0x7e0228007003e) (w 0x8600280af0001 0x7c002800103a6 0x8e2ab824c803f 0xe8c06184a5048d)))) (q (q (q (w 0x8a013c00716b6 0xc3e64023803e 0x8a016c7350e1e 0x8e0028001077a) (w 0xd61ba833b00f9 0x1640c1847d0385 0x11f402c4037800e 0x11401b80070e36)) (q (w 0x3cc016804d003e 0x8c00f804501ba 0xdd40134023800e 0x401a801f0046) (w 0x41de801f000a 0x5b40984023800a 0x27c256802f02d2 0x2064527816f0696))) (q (q (w 0x15c1e888cf0316 0x1400089810aae 0x6c262821513e2 0x424004401b800e) (w 0x1c2ab80308013 0x1fb200dc01b005b 0xbe02887470006 0xd60228031800e)) (q (w 0x7c02280070012 0x11f405540378046 0xdc388871b057e 0x13400f8045000e) (w 0x7340d440378036 0x61416f866b062e 0x11c414684770872 0x241d682dd0122))))) (q (q (q (q (w 0x1f4c3b8883b0666 0x1cd43c3870f0f9a 0x6c02680370f36 0x1400080070046) (w 0xe3200dc01f008a 0xe4c24983990aba 0x2c22011c007000a 0xd3411483990462)) (q (w 0xde0028001000e 0x4368819b004d 0x8c4157404b800a 0x12c087845f07d2) (w 0x140008807006e 0xac02c40378036 0x6c011804d000a 0x11401b8009003e))) (q (q (w 0xac055404b800e 0x140258711057e 0x8c0268045000e 0x6e00f801b006e) (w 0x1c3c3e680090005 0x1c01b801b0e6a 0xea004c01f008a 0xb04210816703c2)) (q (w 0x13841d880050002 0x6e00f8009000e 0x49c12683e50091 0x37400d8037808a) (w 0xd407986d1000e 0x14000801f0012 0x1b4406e80368037 0x1cd43e6800301e6)))) (q (q (q (w 0x11400280010036 0x6e003801f0012 0xef434d80dd0081 0x2ac21380f3009a) (w 0xafc23e8ae31602 0x1c3c388871b0e2a 0x1400080070036 0xe1200dc01f008a)) (q (w 0x9440558bd10846 0xeb403a84d3099e 0x1dcc3b488370efa 0xbc08482330ed6) (w 0x6c00f8045000e 0x1bc199804c805f 0x1c6c0da837108fa 0x11401787070e12))) (q (q (w 0x94387402f8036 0x6c022802f004b 0x21ec11183de8037 0xec401d402f8136) (w 0x1c00f800909c2 0xd60028001100e 0xe8c01bc1bf0091 0x3cc36882e705d2)) (q (w 0x40ca80350006 0x13841cd8005008a 0x6c00f8009000e 0x1fc111816e806b) (w 0x109c2698a790456 0x1c54338802f0d36 0xec41cd8045006a 0x1c00f800909c2)))))) (q (q (q (q (q (w 0x14000801b100e 0xba401b8b9a805f 0x1f3400180f30da2 0xe6c01787350e1e) (w 0x1140028001000e 0x6c00f800909c2 0xd63b980aa805f 0xd449087110155)) (q (w 0x644026805908d2 0x1401582510862 0xbc2708045000e 0x2600d801f0012) (w 0x1f343b883c50005 0x24001c7350e1e 0x7c0228007005e 0xcf425383ba8013))) (q (q (w 0x6e00381a3033e 0x2a7400d810f0245 0x400382a70692 0x2c840c4401b800a) (w 0x11c03f8095106e 0x1400080070306 0x2400d801d0612 0xb241e083c6803f)) (q (w 0xcb40ab80b706c6 0x15cc1ac87250a0a 0x89c43a851707b6 0x134c0718421084e) (w 0x1dac39188370efa 0x4003801f0212 0x6c00e84f9000a 0x4d4005401f8012)))) (q (q (q (w 0x1c15c8021026e 0x132005c0050002 0x1bc2e784cf0bc6 0x7438d847d06e2) (w 0x7c017c709036a 0x7401280090036 0x200fc0090036 0x6c00e8005001a)) (q (w 0x2a541638aa6806f 0x8842458087013a 0xee0028001000e 0x66426981630051) (w 0x1dcc3518177084e 0x10a014c1090e46 0x11cc1a6893f0242 0x14000874f09a6))) (q (q (w 0x106004801f000e 0x11cc1d28341009d 0xf1401b800f0146 0x7c020870f0ee2) (w 0x740028001000e 0x72007c0090036 0x13200fc01b0e72 0x1c0558029005a)) (q (w 0xa641b8773003a 0x14000822f0511 0xeb4014801e805b 0x6c00e877d0eee) (w 0x2b0443a8358803f 0x7c27081350936 0x1c3bb80a50076 0x6c00e80050002))))) (q (q (q (q (w 0xc200fc00f0012 0x7400f8109001e 0x6c01780090036 0x6c00e80250012) (w 0xd4026401f8012 0x6c00e80070046 0x134c056849a8047 0x8c01d84e106a2)) (q (w 0x1ddc1d6802b014a 0x3c00e8007000a 0x8e00f80090036 0x8c084802b007d) (w 0x3c00e8007000a 0x8e00f80090036 0xafc01580ab0079 0x1c00280230e22))) (q (q (w 0x2400d800f003a 0x1c0078003003e 0xe004801b003a 0x4400140098026) (w 0x2456f89df001f 0xc01c801d002a 0xe2c03883be8013 0x2c00c818d0066)) (q (w 0x240a882b90042 0x140008015000e 0x2600181f90006 0x4ca005c0170005) (w 0xb8c4c880bd01aa 0x91404f811506a6 0x212454a81d7040a 0x9c066892f025a)))) (q (q (w 0xe4003802d045e 0x1400080030192 0x277a003c00b001e 0x740038151125e) (w 0x3c00280010072 0x46001800b15be 0x11cc00680a50141 0x92c00381510232)) (q (w 0x2b7c0078011125e 0x4004800b0612 0xc01c801d000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h16 h31 h39 h55 h56 h59 h61 h64 h79 h88 h92 h95 h97 h103 h109 h112 h119 h120 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082628 := ⟨⟨⟨⟨⟨(R u1 Z13 1),(R u18 Z983 18),(R u98 Z1938 98),Z3317⟩,⟨(R u39 Z304 39),Z1199,Z2231,Z3800⟩,⟨Z525,Z1411,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3962 u79 79)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4050⟩⟩,⟨⟨(R u1 Z100 1),Z1051,Z2011,Z3449⟩,⟨(R (R Z350 u79 79) u103 103),Z1268,(R u111 (R u109 Z2306 109) 111),Z3900⟩,⟨Z593,Z1490,Z2682,Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2978,Z4073⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1082 18),(R (R Z2114 u97 97) u107 107),Z3547⟩,⟨Z401,(R u18 Z1305 18),(R u109 Z2363 109),Z3921⟩,⟨Z624,Z1513,Z2736,Z4008⟩,⟨Z922,(R u34 Z1811 34),Z3016,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1150 u31 31) u151 151),(R u98 Z2161 98),Z3665⟩,⟨(R u65 Z447 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2537 u97 97),Z3942⟩,⟨Z681,Z1539,(R u120 Z2793 120),Z4029⟩,⟨Z960,(R u39 Z1855 39),Z3195,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1012 82),(R u98 Z1948 98),Z3323⟩,⟨(R u39 Z309 39),Z1236,Z2236,Z3823⟩,⟨Z531,Z1447,(R (R Z2642 u119 119) u123 123),(R Z3966 u79 79)⟩,⟨Z815,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2948,Z4057⟩⟩,⟨⟨(R u65 Z115 65),Z1058,Z2029,Z3493⟩,⟨(R (R Z374 u16 16) u136 136),Z1277,(R u111 (R u109 Z2317 109) 111),Z3904⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),Z2693,Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1752 39),Z2992,Z4078⟩⟩,⟨⟨Z185,(R u18 Z1094 18),(R u34 Z2125 34),Z3561⟩,⟨(R Z405 u88 88),(R u82 Z1323 82),Z2375,Z3925⟩,⟨(R Z640 u45 45),Z1525,(R (R Z2750 u119 119) u125 125),Z4014⟩,⟨Z935,(R Z1824 u164 164),Z3087,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2185,Z3704⟩,⟨(R Z484 u2 2),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3946⟩,⟨Z700,Z1545,Z2804,Z4034⟩,⟨Z964,(R u109 Z1898 109),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1027,(R u39 Z1959 39),Z3352⟩,⟨(R u39 Z316 39),Z1251,Z2265,Z3854⟩,⟨Z546,Z1464,Z2655,(R Z3973 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R u65 Z126 65),Z1065,Z2064,Z3503⟩,⟨(R (R Z379 u16 16) u136 136),Z1285,Z2341,Z3911⟩,⟨(R Z614 u92 92),Z1503,Z2707,(R Z3995 u107 107)⟩,⟨(R u82 Z906 82),(R u39 Z1765 39),Z2998,Z4091⟩⟩,⟨⟨Z194,(R u82 Z1119 82),(R u34 Z2134 34),Z3602⟩,⟨(R u1 Z420 1),Z1341,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3933⟩,⟨Z652,Z1529,Z2762,Z4018⟩,⟨Z940,(R u98 Z1829 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4138 u112 112)⟩⟩,⟨⟨Z282,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3756⟩,⟨(R Z510 u66 66),Z1399,(R u98 (R u82 Z2577 82) 98),Z3953⟩,⟨Z718,Z1549,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R Z4041 u112 112)⟩,⟨Z969,(R u34 Z1911 34),Z3221,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1039,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3422⟩,⟨(R u39 Z320 39),Z1262,(R (R Z2272 u107 107) u112 112),Z3896⟩,⟨(R (R Z587 u16 16) u140 140),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u120 Z2678 120),(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2968,(R Z4068 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),Z1074,(R Z2089 u45 45),Z3524⟩,⟨Z386,(R u18 Z1290 18),Z2345,Z3917⟩,⟨Z618,Z1508,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4002⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),Z3007,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R u98 Z2154 98),Z3635⟩,⟨(R u65 Z434 65),Z1355,Z2511,Z3938⟩,⟨(R u109 Z664 109),Z1534,(R u120 Z2782 120),(R Z4025 u112 112)⟩,⟨Z950,(R u98 Z1839 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4142⟩⟩,⟨⟨Z293,Z1185,Z2227,Z3774⟩,⟨Z518,Z1403,Z2594,Z3958⟩,⟨Z722,Z1606,Z2921,Z4045⟩,⟨(R u18 Z973 18),(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u18 Z985 18),(R u98 Z1942 98),Z3318⟩,⟨Z305,(R Z1205 u56 56),Z2232,Z3810⟩,⟨Z528,Z1412,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3963 u79 79)⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4051⟩⟩,⟨⟨(R u1 Z101 1),Z1052,(R u39 Z2013 39),Z3488⟩,⟨(R (R Z351 u79 79) u103 103),Z1271,(R u109 Z2309 109),Z3901⟩,⟨Z595,(R (R Z1495 u95 95) u125 125),(R u120 Z2690 120),Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2989,Z4074⟩⟩,⟨⟨Z172,(R u18 Z1087 18),Z2117,Z3553⟩,⟨(R Z402 u88 88),(R u18 Z1306 18),(R u109 Z2364 109),Z3922⟩,⟨Z626,Z1514,Z2745,Z4011⟩,⟨Z924,(R u34 Z1812 34),Z3017,(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2163 98),Z3670⟩,⟨(R u65 Z449 65),Z1381,(R Z2538 u97 97),Z3943⟩,⟨Z691,Z1540,(R u120 Z2794 120),Z4031⟩,⟨Z961,(R u39 Z1868 39),Z3196,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1021 u88 88) u92 92),(R u98 Z1949 98),Z3325⟩,⟨(R u39 Z310 39),Z1242,Z2240,Z3842⟩,⟨Z532,Z1452,(R (R Z2645 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨Z817,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2958,Z4058⟩⟩,⟨⟨(R u65 Z117 65),Z1059,(R u120 Z2053 120),Z3495⟩,⟨(R (R Z375 u16 16) u136 136),Z1280,(R u109 Z2320 109),(R Z3907 u107 107)⟩,⟨Z609,Z1500,Z2697,Z3987⟩,⟨(R u82 Z901 82),Z1754,Z2994,(R Z4081 u107 107)⟩⟩,⟨⟨Z186,(R u82 Z1107 82),(R u34 Z2128 34),Z3582⟩,⟨Z406,(R u82 Z1331 82),Z2446,(R Z3929 u107 107)⟩,⟨(R Z643 u45 45),Z1526,(R (R Z2752 u119 119) u125 125),Z4015⟩,⟨Z936,(R u98 Z1826 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1167,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3706⟩,⟨Z486,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨Z701,Z1546,(R u120 Z2897 120),Z4035⟩,⟨Z965,(R (R Z1901 u97 97) u103 103),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4155⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1032,(R u39 Z1962 39),Z3357⟩,⟨Z317,Z1254,Z2269,Z3866⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2656,(R Z3974 u79 79)⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u65 Z127 65),Z1069,Z2067,Z3505⟩,⟨Z380,Z1286,Z2342,Z3912⟩,⟨(R Z615 u92 92),Z1504,Z2719,(R Z3996 u107 107)⟩,⟨(R u82 Z907 82),Z1782,Z3001,Z4097⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1120 82),(R u98 Z2145 98),Z3613⟩,⟨(R u1 Z421 1),Z1343,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3934⟩,⟨(R u109 Z653 109),Z1530,(R Z2776 u56 56),Z4019⟩,⟨Z941,(R u98 Z1836 98),Z3111,(R Z4139 u112 112)⟩⟩,⟨⟨Z287,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2223,Z3765⟩,⟨Z512,Z1400,(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨Z719,Z1550,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z4042⟩,⟨Z970,(R u34 Z1916 34),Z3222,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1043,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3428⟩,⟨Z329,Z1264,(R (R Z2274 u107 107) u112 112),(R Z3897 u79 79)⟩,⟨(R (R Z588 u16 16) u140 140),Z1478,(R u120 Z2679 120),(R Z3979 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2969,(R Z4070 u112 112)⟩⟩,⟨⟨Z139,Z1076,(R u109 Z2096 109),Z3525⟩,⟨Z388,(R u18 Z1299 18),(R Z2354 u45 45),Z3918⟩,⟨Z619,Z1509,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4003⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),Z3010,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1132,(R u98 Z2157 98),Z3637⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2512,Z3939⟩,⟨(R Z665 u79 79),Z1535,(R u120 Z2783 120),Z4026⟩,⟨Z951,(R u98 Z1841 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4144⟩⟩,⟨⟨(R Z296 u66 66),Z1187,Z2228,Z3793⟩,⟨Z519,Z1404,Z2598,Z3959⟩,⟨Z723,Z1617,Z2922,Z4047⟩,⟨(R u18 Z974 18),(R u34 Z1923 34),(R (R Z3226 u125 125) u128 128),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z999 82),(R u98 Z1943 98),Z3319⟩,⟨(R u39 Z307 39),(R Z1208 u56 56),Z2233,Z3813⟩,⟨Z529,Z1413,Z2624,(R Z3964 u79 79)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R (R Z1653 u88 88) u92 92) u95 95),Z2946,(R Z4054 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),Z1053,(R u39 Z2016 39),Z3489⟩,⟨(R (R Z352 u79 79) u103 103),Z1273,(R u111 (R u109 Z2313 109) 111),Z3902⟩,⟨Z598,(R (R Z1496 u95 95) u125 125),(R u120 Z2691 120),Z3984⟩,⟨(R u18 Z891 18),Z1746,Z2990,Z4076⟩⟩,⟨⟨Z173,(R u18 Z1088 18),(R u34 Z2119 34),Z3559⟩,⟨(R Z403 u88 88),(R u82 Z1319 82),(R u109 Z2365 109),Z3923⟩,⟨Z630,Z1515,(R (R Z2747 u119 119) u125 125),Z4012⟩,⟨Z926,(R u34 Z1813 34),Z3071,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2166,Z3697⟩,⟨(R u65 Z450 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2539 u97 97),Z3944⟩,⟨(R (R Z694 u16 16) u142 142),Z1541,(R u120 Z2795 120),Z4032⟩,⟨Z962,(R Z1877 u45 45),Z3197,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1023,(R u98 Z1950 98),Z3327⟩,⟨Z314,Z1247,Z2241,Z3848⟩,⟨Z534,Z1453,(R (R Z2646 u119 119) u123 123),(R (R Z3970 u79 79) u107 107)⟩,⟨Z820,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4059⟩⟩,⟨⟨(R u65 Z118 65),Z1063,(R u120 Z2056 120),Z3496⟩,⟨(R (R Z377 u16 16) u136 136),Z1282,(R (R u109 Z2327 109) u125 125),(R Z3909 u112 112)⟩,⟨(R Z612 u92 92),Z1501,Z2700,Z3988⟩,⟨(R u82 Z902 82),(R u39 Z1763 39),Z2995,(R Z4085 u112 112)⟩⟩,⟨⟨Z187,(R u82 Z1108 82),(R u34 Z2131 34),Z3585⟩,⟨(R u1 Z411 1),(R u82 Z1332 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3931 u112 112)⟩,⟨Z650,Z1527,Z2753,Z4016⟩,⟨Z937,(R u98 Z1827 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4135 u112 112)⟩⟩,⟨⟨Z244,(R (R Z1176 u88 88) u95 95),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3745⟩,⟨Z497,Z1395,(R u34 (R u18 Z2560 18) 34),(R Z3950 u107 107)⟩,⟨Z703,Z1547,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4036⟩,⟨Z966,Z1905,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4156⟩⟩⟩,⟨⟨⟨Z88,Z1037,(R u39 Z1965 39),Z3359⟩,⟨(R u39 Z318 39),Z1259,(R (R Z2270 u107 107) u112 112),Z3868⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2670 u56 56),(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2965,Z4064⟩⟩,⟨⟨(R u65 Z128 65),Z1070,Z2080,Z3506⟩,⟨Z383,Z1287,Z2343,Z3915⟩,⟨(R Z616 u92 92),Z1506,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3999 u112 112)⟩,⟨(R u82 Z909 82),(R (R (R Z1793 u97 97) u103 103) u107 107),Z3003,Z4099⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),(R u98 Z2148 98),Z3632⟩,⟨(R u1 Z423 1),Z1344,Z2488,Z3935⟩,⟨(R u109 Z654 109),Z1532,(R Z2779 u56 56),Z4020⟩,⟨Z948,(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),(R Z4140 u112 112)⟩⟩,⟨⟨Z288,(R (R Z1181 u95 95) u119 119),Z2224,Z3771⟩,⟨Z513,Z1401,(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨Z720,Z1551,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4043⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z3223,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1046,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3441⟩,⟨Z332,Z1265,(R u111 (R u109 Z2303 109) 111),Z3898⟩,⟨(R (R Z590 u16 16) u140 140),Z1479,(R u120 Z2680 120),(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2971,Z4071⟩⟩,⟨⟨Z147,(R u18 Z1077 18),(R u109 Z2097 109),Z3545⟩,⟨Z394,(R u18 Z1302 18),(R u109 Z2361 109),(R Z3919 u79 79)⟩,⟨Z620,Z1510,Z2732,Z4005⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),Z3013,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),Z1135,(R u98 Z2158 98),Z3639⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2513,(R Z3940 u79 79)⟩,⟨Z671,Z1536,Z2787,Z4027⟩,⟨Z952,Z1850,(R (R Z3123 u92 92) u128 128),Z4147⟩⟩,⟨⟨(R Z298 u66 66),Z1190,Z2229,Z3794⟩,⟨Z522,Z1406,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3960⟩,⟨Z735,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4048⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),(R u98 Z1944 98),Z3321⟩,⟨Z308,Z1235,Z2235,Z3817⟩,⟨Z530,Z1418,(R (R Z2641 u119 119) u123 123),(R Z3965 u79 79)⟩,⟨Z814,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),Z2947,(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z103 1),Z1057,(R u39 Z2020 39),Z3491⟩,⟨Z353,Z1274,(R u111 (R u109 Z2315 109) 111),Z3903⟩,⟨Z604,(R (R Z1497 u95 95) u125 125),(R u120 Z2692 120),Z3985⟩,⟨(R u18 Z894 18),(R u39 Z1751 39),Z2991,Z4077⟩⟩,⟨⟨Z184,(R u18 Z1089 18),(R u34 Z2122 34),Z3560⟩,⟨(R Z404 u88 88),(R u82 Z1322 82),Z2374,Z3924⟩,⟨Z632,Z1516,(R (R Z2748 u119 119) u125 125),Z4013⟩,⟨Z934,(R u34 Z1814 34),Z3086,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2179,Z3703⟩,⟨(R u65 Z452 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2541,Z3945⟩,⟨(R (R Z695 u16 16) u142 142),Z1542,Z2799,Z4033⟩,⟨Z963,(R u109 Z1886 109),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1025,Z1955,Z3328⟩,⟨(R u39 Z315 39),Z1248,Z2242,Z3849⟩,⟨Z541,Z1455,Z2647,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z4060⟩⟩,⟨⟨(R u65 Z125 65),Z1064,(R (R Z2059 u103 103) u112 112),Z3498⟩,⟨(R (R Z378 u16 16) u136 136),Z1283,Z2329,Z3910⟩,⟨Z613,Z1502,Z2706,Z3991⟩,⟨(R u82 Z903 82),(R u39 Z1764 39),Z2997,Z4088⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1109 82),(R u34 Z2132 34),Z3587⟩,⟨(R u1 Z417 1),(R Z1337 u92 92),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3932⟩,⟨(R u109 Z651 109),Z1528,Z2761,Z4017⟩,⟨Z938,(R u98 Z1828 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4136 u112 112)⟩⟩,⟨⟨Z275,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3747⟩,⟨Z498,Z1398,(R u34 (R u18 Z2561 18) 34),(R Z3952 u112 112)⟩,⟨Z713,Z1548,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R Z4039 u107 107)⟩,⟨Z967,(R u34 Z1910 34),Z3220,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1038,(R u39 Z1971 39),Z3417⟩,⟨(R u39 Z319 39),Z1260,(R (R Z2271 u107 107) u112 112),Z3895⟩,⟨Z565,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2673 u56 56),(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2966,Z4065⟩⟩,⟨⟨(R u65 Z129 65),Z1072,(R Z2086 u45 45),Z3521⟩,⟨Z384,Z1288,Z2344,Z3916⟩,⟨(R Z617 u92 92),Z1507,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4000 u112 112)⟩,⟨(R u82 Z910 82),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3004,Z4101⟩⟩,⟨⟨(R u1 Z207 1),(R Z1126 u88 88),(R u98 Z2151 98),Z3633⟩,⟨(R u1 Z424 1),Z1349,Z2499,Z3937⟩,⟨(R u109 Z663 109),Z1533,(R u120 Z2781 120),(R Z4023 u107 107)⟩,⟨Z949,(R u98 Z1838 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4141⟩⟩,⟨⟨Z289,Z1184,Z2226,Z3773⟩,⟨Z517,Z1402,(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨Z721,Z1552,Z2912,Z4044⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R (R Z3224 u125 125) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1048,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3445⟩,⟨(R (R Z348 u79 79) u103 103),Z1267,(R u111 (R u109 Z2304 109) 111),Z3899⟩,⟨Z592,Z1481,Z2681,Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2972,Z4072⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1081 18),(R u109 Z2109 109),Z3546⟩,⟨(R Z400 u88 88),(R u18 Z1303 18),(R u109 Z2362 109),Z3920⟩,⟨Z621,Z1512,Z2733,Z4006⟩,⟨Z917,(R u34 Z1810 34),Z3015,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z226 65),Z1141,(R u98 Z2160 98),Z3641⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2525,Z3941⟩,⟨Z680,Z1538,Z2788,Z4028⟩,⟨Z953,Z1852,Z3177,Z4148⟩⟩,⟨⟨Z300,Z1196,Z2230,Z3799⟩,⟨Z524,Z1407,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3961 u79 79)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4049⟩,⟨(R u18 Z982 18),(R u98 Z1937 98),(R Z3229 u128 128),(R u18 Z982 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
