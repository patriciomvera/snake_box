import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2546780 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136355683172466) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 170428060852274) (lf 1117015867454554312) (lf 3244349)) (node (lf 10330573028833030774792) (lf 4094074909) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 1035923583082487970) (lf 15638077641) (lf 1925295) (lf 10469269532)) (node (lf 1433771) (lf 102158438002440724053245970) (lf 208914994790460) (lf 133053121708086))) (node (node (lf 1155211) (lf 66524279136281) (lf 1810525) (lf 3359055)) (node (lf 120958896808084) (lf 35738222010401) (lf 57731273482279) (lf 3375485)) (node (lf 15637815465) (lf 128656552321162) (lf 1666395641519816786) (lf 11677319203)) (node (lf 106114751783081) (lf 6241853525) (lf 3547567) (lf 123158187999296))) (node (node (lf 10035389090458612408332) (lf 864792845495992488) (lf 123709890928797) (lf 3391835)) (node (lf 352291) (lf 811075) (lf 7047274537) (lf 10939924496)) (node (lf 102815948431499) (lf 15906480269) (lf 66528306159669) (lf 1876131)) (node (lf 92487031319405306755432466) (lf 1540282755446358086) (lf 3227941) (lf 14362124374))) (node (node (lf 15944596496403) (lf 103366643826858) (lf 53332555735073) (lf 3457383)) (node (lf 1876149) (lf 6912794631) (lf 15906726091) (lf 286744)) (node (lf 12685025453) (lf 5436448785) (lf 1693419988130267224) (lf 11677769774)) (node (lf 4094107701) (lf 66526426865689) (lf 3391797) (lf 128657893703776)))) (node (node (node (lf 10872832138) (lf 12416639143) (lf 51133398212635) (lf 3408193)) (node (lf 50031738724379) (lf 106115557187757) (lf 1089999767986790562) (lf 3309941)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 7315726385) (lf 102265050841116)) (node (lf 3288719405) (lf 133605361361107) (lf 3162371) (lf 117660227125306))) (node (node (lf 13624500363) (lf 35737953443865) (lf 6241869901) (lf 3490127)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 1612345848116068390) (lf 3506557)) (node (lf 1400875) (lf 6241787981) (lf 134706483716307) (lf 12482723875)) (node (lf 797232803100295312) (lf 14832804051) (lf 3457297) (lf 128655746220096))) (node (node (lf 14027202705) (lf 1116998273120764072) (lf 1008927827197264028) (lf 3375457)) (node (lf 1400995) (lf 1745097) (lf 108807751456828358694338600) (lf 105562780467216)) (node (lf 129205167055019) (lf 183624750727242) (lf 8121131061) (lf 15704809578)) (node (lf 102816619585683) (lf 118761685926086) (lf 3162407) (lf 133055269191766))) (node (node (lf 10182981059645553156114) (lf 1548349) (lf 12986944728738600452128) (lf 3359083)) (node (lf 56628003282983) (lf 15436792007) (lf 129207851638955) (lf 12482723864)) (node (lf 15906349229) (lf 123709085556881) (lf 136905641238745) (lf 133052584837166)) (node (lf 12416622771) (lf 66526426767385) (lf 3424567) (lf 15436914790)))) (node (node (node (lf 40133852274697) (lf 35737953558581) (lf 12765570287955624935450) (lf 3522881)) (node (lf 1286173) (lf 106115557138589) (lf 893029) (lf 3408249)) (node (lf 7046832169) (lf 7181393995) (lf 202317388120112) (lf 119857237147676)) (node (lf 4362477615) (lf 133605361344659) (lf 3285391) (lf 15369453626))) (node (node (lf 112710479126669) (lf 94300641405253634983526424) (lf 6510321693) (lf 3293523)) (node (lf 35736342700049) (lf 106115490054320) (lf 15638257863) (lf 3408255)) (node (lf 58827831877675) (lf 14832738507) (lf 134156727894226) (lf 14362001443)) (node (lf 32439284441139) (lf 16443449557) (lf 3375385) (lf 14630469699))) (node (node (lf 3422773267) (lf 33539064422427) (lf 6510338135) (lf 3490145)) (node (lf 1384611) (lf 1876181) (lf 1117020815994978472) (lf 123154966773776)) (node (lf 1417261) (lf 6510223437) (lf 136905641320629) (lf 16644333688)) (node (lf 6863008549520194945170) (lf 48934106603545) (lf 3408175) (lf 15369715802))) (node (node (lf 1499283) (lf 4362575931) (lf 15101296856) (lf 3285391)) (node (lf 56628003266567) (lf 7047028807) (lf 7315742797) (lf 14630469656)) (node (lf 1360113478899417126) (lf 123159329702032) (lf 136905574121656) (lf 12214362166)) (node (lf 12416622741) (lf 136904298930391) (lf 3211577) (lf 16242221170)))) (node (node (node (lf 1138699) (lf 35737953558553) (lf 14765744338) (lf 3260741)) (node (lf 33537050976269) (lf 864795044787617948) (lf 1941733) (lf 3506553)) (node (lf 11342766217) (lf 129207314784459) (lf 64329148555347) (lf 126454307012636)) (node (lf 4362477609) (lf 1744981) (lf 3416479) (lf 136351925076026))) (node (node (lf 1433745) (lf 136902151184567) (lf 123709890977997) (lf 3473751)) (node (lf 10625612834976674545680) (lf 12953518256) (lf 1044962122311188646) (lf 3539327)) (node (lf 58827831861259) (lf 15906513101) (lf 1099011914909499570) (lf 15033172003)) (node (lf 32439284424723) (lf 1761367) (lf 3244321) (lf 16241279043))) (node (node (lf 14161191059) (lf 1414163272302936090) (lf 778327) (lf 3309923)) (node (lf 1482921) (lf 6912811079) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 7315267629) (lf 794705) (lf 2039929) (lf 11677491246)) (node (lf 1482805) (lf 66526426882121) (lf 3522863) (lf 136354072559706))) (node (node (lf 14362787986) (lf 4094124061) (lf 1859683) (lf 3457393)) (node (lf 100617059377319) (lf 14027399367) (lf 893005) (lf 15435874328)) (node (lf 97318524510375) (lf 63228026216531) (lf 7852630109) (lf 12214640694)) (node (lf 9002857885867424759956) (lf 1008925627905638600) (lf 3440955) (lf 133056342933606))))) (node (node (node (node (lf 1204363) (lf 170428060852262) (lf 1794139) (lf 3326269)) (node (lf 32437539397651) (lf 4094009373) (lf 133606435250403) (lf 3391859)) (node (lf 1035927981531652258) (lf 14027399305) (lf 1892527) (lf 10940022812)) (node (lf 1450033) (lf 102158438020455122562727954) (lf 208914994659388) (lf 136351656640566))) (node (node (lf 13624254603) (lf 35737953542169) (lf 6510321755) (lf 3408207)) (node (lf 120958896808076) (lf 35738221944865) (lf 57731273252903) (lf 3391869)) (node (lf 12416524425) (lf 1679437) (lf 1666395641519816754) (lf 11678277678)) (node (lf 106114751783057) (lf 7852466261) (lf 3383707) (lf 12885729344))) (node (node (lf 10035389090458612408328) (lf 1116998273120780468) (lf 123709890863261) (lf 3473755)) (node (lf 417827) (lf 630857) (lf 66527500754985) (lf 95667175669776)) (node (lf 129205167038635) (lf 6376005703) (lf 7852679253) (lf 15435874339)) (node (lf 102816619602099) (lf 14564384979) (lf 3260709) (lf 15369683030))) (node (node (lf 29139004497941) (lf 12617998514) (lf 53332287299617) (lf 3506535)) (node (lf 1026919682631073954) (lf 127008023060679) (lf 15772442827) (lf 1335320)) (node (lf 11879686285) (lf 6510223433) (lf 1693419988130267192) (lf 15369355310)) (node (lf 7852204085) (lf 66526963769417) (lf 3424565) (lf 133055940280416)))) (node (node (node (lf 2617319431) (lf 12282388647) (lf 52232909905947) (lf 3440961)) (node (lf 50031738707987) (lf 106115557187741) (lf 1876069) (lf 3342709)) (node (lf 2751782921) (lf 1663051) (lf 7315529777) (lf 105563585773596)) (node (lf 26941189333009) (lf 133605361377491) (lf 3187075) (lf 119859250413626))) (node (node (lf 86321394720907) (lf 66524816023593) (lf 6241869853) (lf 3539279)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 1612345298024710182) (lf 3539325)) (node (lf 32438747504683) (lf 7315628109) (lf 134706483716275) (lf 12483584058)) (node (lf 864788446912544912) (lf 16443416787) (lf 3490065) (lf 133053792796736))) (node (node (lf 936845489248239752) (lf 1531963) (lf 995415378645057692) (lf 3408225)) (node (lf 1466531) (lf 1876169) (lf 136904835915977) (lf 9664225296)) (node (lf 129205167022219) (lf 183624750727238) (lf 7852433461) (lf 16241279011)) (node (lf 133603213631667) (lf 1777753) (lf 3162411) (lf 136353804124246))) (node (node (lf 99516339626131) (lf 35738222026805) (lf 12986944728738332016672) (lf 3391851)) (node (lf 56628540153895) (lf 1646665) (lf 1062978719843958954) (lf 12885426200)) (node (lf 1433647) (lf 123709085524113) (lf 136905641107641) (lf 136351119769646)) (node (lf 12685058227) (lf 123709622509781) (lf 3473719) (lf 15704342629)))) (node (node (node (lf 9740205152083657170950) (lf 31339772813337) (lf 121510733439179) (lf 3547567)) (node (lf 33537319477275) (lf 106115557073053) (lf 958565) (lf 3424633)) (node (lf 7046897705) (lf 6107521035) (lf 202317387923504) (lf 123155772080156)) (node (lf 3288719377) (lf 981902380739747986) (lf 3293443) (lf 126456320278586))) (node (node (lf 918828891648401546) (lf 106115288719541) (lf 6241820701) (lf 3359063)) (node (lf 53328528744465) (lf 106115490054320) (lf 15638257831) (lf 3441023)) (node (lf 32438747488267) (lf 15906480331) (lf 134156727894194) (lf 14362632278)) (node (lf 63225610018867) (lf 14564368533) (lf 3490073) (lf 1876035))) (node (node (lf 5570256915) (lf 32439015923739) (lf 794719) (lf 3514795)) (node (lf 1417379) (lf 125358554317000) (lf 1925227) (lf 9664503824)) (node (lf 3288703019) (lf 663629) (lf 1117027414004498644) (lf 100067235512366)) (node (lf 8929043885775664726162) (lf 53332287348809) (lf 3440943) (lf 126458467762266))) (node (node (lf 1761427) (lf 33539064504349) (lf 15101296848) (lf 3375473)) (node (lf 56628540137479) (lf 5973352521) (lf 7315742765) (lf 15033171992)) (node (lf 166029477404714) (lf 1728595) (lf 136905573990584) (lf 117659958689846)) (node (lf 16443187381) (lf 136903762043081) (lf 3326265) (lf 16643981413)))) (node (node (node (lf 2885902347) (lf 66524816023607) (lf 14765744330) (lf 3293509)) (node (lf 121508719730829) (lf 851282596235411612) (lf 2007269) (lf 3539321)) (node (lf 15637749927) (lf 120410282221707) (lf 64329148555315) (lf 128653330300956)) (node (lf 3288670225) (lf 5973385299) (lf 3449251) (lf 12885450816))) (node (node (lf 1433739) (lf 136901614297257) (lf 123709890977949) (lf 3490135)) (node (lf 10625756967207516209168) (lf 581699) (lf 1908841) (lf 9663873040)) (node (lf 90067113590792198824411146) (lf 14027432077) (lf 133605831098546) (lf 15033720928)) (node (lf 63225878470707) (lf 12617996333166656897094) (lf 3293473) (lf 16643981379))) (node (node (lf 1466515) (lf 1414162721943142426) (lf 1843297) (lf 3342691)) (node (lf 1876137) (lf 56629748359175) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 7315365933) (lf 6510223377) (lf 66528306077785) (lf 117659421818926)) (node (lf 3825639475) (lf 66526426882073) (lf 3162419) (lf 15033213024))) (node (node (lf 48932092911641) (lf 4362575925) (lf 63229100089443) (lf 3482023)) (node (lf 127005875314855) (lf 14564270279) (lf 892973) (lf 15704342552)) (node (lf 11879702695) (lf 50033618214931) (lf 7852630077) (lf 15369420854)) (node (lf 1499191) (lf 1117015867454570708) (lf 3473723) (lf 136354877866086))))) (node (node (node (node (lf 1335435) (lf 170427993702438) (lf 51133398278219) (lf 3350935)) (node (lf 32437539397643) (lf 95507501207548606221221916) (lf 1053968771944571042) (lf 3424627)) (node (lf 1384489) (lf 15638143177) (lf 15705358510) (lf 95667980976156)) (node (lf 35737416622125) (lf 120410953392339) (lf 208914457788476) (lf 105565599039546))) (node (node (lf 1400971) (lf 66524816023605) (lf 53332555816989) (lf 3440975)) (node (lf 990895282651824268) (lf 35737953509409) (lf 1612345848116297798) (lf 3416479)) (node (lf 15637881001) (lf 6241755211) (lf 1666395641519685682) (lf 12214255651)) (node (lf 106114751766673) (lf 7852499029) (lf 3227913) (lf 15369502784))) (node (node (lf 11879456909) (lf 1116994424628740264) (lf 1008927827197329612) (lf 3490139)) (node (lf 811043) (lf 11953940565911115726914) (lf 8121032777) (lf 100065222246416)) (node (lf 129204227498123) (lf 1504253957957566534) (lf 7852679221) (lf 15436374118)) (node (lf 133602945179827) (lf 14564384967) (lf 3309861) (lf 126458199326806))) (node (node (lf 46731190542357) (lf 12617998506) (lf 12986944728738600517712) (lf 3309929)) (node (lf 1368103) (lf 14362935495) (lf 15772442795) (lf 11677319192)) (node (lf 15906250925) (lf 5436416017) (lf 1693419988130136120) (lf 126455514972206)) (node (lf 7852236853) (lf 53332287234073) (lf 3359031) (lf 136354475212896)))) (node (node (node (lf 13745036271623) (lf 101167352135846) (lf 12765570287955625001034) (lf 3473729)) (node (lf 50031738707979) (lf 103916399665309) (lf 827491) (lf 3252619)) (node (lf 7046766631) (lf 6107537483) (lf 7047094321) (lf 10469531676)) (node (lf 3288719401) (lf 120410953375891) (lf 3227907) (lf 123157785346106))) (node (node (lf 95118293049483) (lf 66524816023577) (lf 6510321749) (lf 3162451)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 15638257891) (lf 3359103)) (node (lf 25841543503883) (lf 7315496973) (lf 134706483585203) (lf 12885426211)) (node (lf 864788446912512144) (lf 14295916693) (lf 3522833) (lf 136352327729216))) (node (node (lf 1204243) (lf 33539064487979) (lf 1008927826794610844) (lf 3440993)) (node (lf 1859747) (lf 1745101) (lf 136904835915945) (lf 117657408552976)) (node (lf 6862972516324592599178) (lf 183624750678086) (lf 112434528969722038816768052) (lf 16241680498)) (node (lf 133602945163411) (lf 53332287348821) (lf 3244331) (lf 123159932829786))) (node (node (lf 116558702747794) (lf 35738222026797) (lf 123709890961617) (lf 3457387)) (node (lf 30239724199943) (lf 5436416071) (lf 1941613) (lf 548888)) (node (lf 26941189349415) (lf 114912656949392) (lf 136904835801273) (lf 102266795671606)) (node (lf 16443154611) (lf 136903762043093) (lf 3506487) (lf 15705350250)))) (node (node (node (lf 110512261177481) (lf 66524279136309) (lf 120960977617098) (lf 3178821)) (node (lf 51129505521691) (lf 864795044787683500) (lf 1876195) (lf 3449251)) (node (lf 11879653543) (lf 7181262859) (lf 202317119488048) (lf 10469810204)) (node (lf 4362477613) (lf 1089988771796639890) (lf 3326211) (lf 128655343566906))) (node (node (lf 918828892453707914) (lf 136901614297269) (lf 6241755165) (lf 3408215)) (node (lf 53330676293657) (lf 12953551032) (lf 15504007367) (lf 3473791)) (node (lf 58827831894059) (lf 13758980237) (lf 134156727763122) (lf 14630469667)) (node (lf 32439150206995) (lf 16443482325) (lf 3522841) (lf 15435874371))) (node (node (lf 5570453523) (lf 1414163272303001642) (lf 6376087639) (lf 3162467)) (node (lf 1482915) (lf 1630279) (lf 59930564976683) (lf 15369109520)) (node (lf 4094009387) (lf 6510223433) (lf 1103514964915290292) (lf 102266258800686)) (node (lf 8929061900174174208146) (lf 66526963769431) (lf 3457327) (lf 128657491050586))) (node (node (lf 14429905043) (lf 4094124085) (lf 15101264080) (lf 3408241)) (node (lf 88858040197222780681601030) (lf 7047094345) (lf 7315742797) (lf 827416)) (node (lf 166029477404710) (lf 50033618231379) (lf 1121530463204868280) (lf 119858981978166)) (node (lf 12685058197) (lf 136904298930389) (lf 3359035) (lf 16644874360)))) (node (node (node (lf 5033385995) (lf 31339772715033) (lf 120960977617098) (lf 3342661)) (node (lf 103364630315148) (lf 864795044384964764) (lf 1892455) (lf 3187075)) (node (lf 12416589993) (lf 129207314768011) (lf 64329148424243) (lf 133051376877596)) (node (lf 4362477585) (lf 6241820755) (lf 3482023) (lf 117660629778496))) (node (node (lf 11678122122) (lf 136902151184565) (lf 121510733455517) (lf 3539287)) (node (lf 1335331) (lf 614467) (lf 8121032807) (lf 85771570872336)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 2007157) (lf 1876003)) (node (lf 63225610002451) (lf 1540282755513507922) (lf 3178789) (lf 119861129461846))) (node (node (lf 1728659) (lf 103916399648939) (lf 53332555800657) (lf 3359079)) (node (lf 1482925) (lf 6912925767) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 11879686315) (lf 663569) (lf 66528306077753) (lf 119858445107246)) (node (lf 4094074931) (lf 66526963769429) (lf 3277107) (lf 15369764960))) (node (node (lf 48932092846089) (lf 4362575917) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 127005875364007) (lf 15638012103) (lf 130307430383788) (lf 16241279000)) (node (lf 1450159) (lf 63227757748243) (lf 7315628093) (lf 126456051843126)) (node (lf 31339772796967) (lf 1117012018962530504) (lf 3506491) (lf 133056611369066))))) (node (node (node (node (lf 1335443) (lf 12416639155) (lf 51133398278171) (lf 3375425)) (node (lf 50029725442059) (lf 106115557187765) (lf 1089997568963535010) (lf 3277173)) (node (lf 3288670247) (lf 14564270217) (lf 7315726417) (lf 100066027552796)) (node (lf 26941189365777) (lf 133605092925651) (lf 3129438) (lf 12482797626))) (node (node (lf 1663115) (lf 66524279119897) (lf 6241869909) (lf 3457359)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 1612345848116297766) (lf 3441021)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 1666395090623021106) (lf 12215148598)) (node (lf 106114751733905) (lf 14564368595) (lf 3375377) (lf 126456722931776))) (node (node (lf 14026940557) (lf 1116998273120780456) (lf 1008927827197329564) (lf 3318163)) (node (lf 1368227) (lf 1679561) (lf 8121032745) (lf 102264245534736)) (node (lf 102816082649227) (lf 183623811153990) (lf 8121131093) (lf 15704342563)) (node (lf 133603213615283) (lf 14430134471) (lf 3326245) (lf 128657222615126))) (node (node (lf 46732801155093) (lf 12550815914) (lf 12986944728738600517664) (lf 3342697)) (node (lf 30239724216359) (lf 15436677319) (lf 15772246187) (lf 12214255640)) (node (lf 12684992653) (lf 6510223377) (lf 1693419987324829752) (lf 128654538260526)) (node (lf 93091568025198314593337364) (lf 66526963769369) (lf 3408183) (lf 15435874405)))) (node (node (node (lf 22541666230281) (lf 1515577) (lf 12765570287955625000986) (lf 3506497)) (node (lf 10404224881745549475850) (lf 103916399599773) (lf 860261) (lf 3375481)) (node (lf 3825606697) (lf 7181279307) (lf 202317388120144) (lf 117658213859356)) (node (lf 35737416622097) (lf 133605092909203) (lf 3260675) (lf 12483076154))) (node (node (lf 112710479093899) (lf 66524279021593) (lf 6510321741) (lf 3277139)) (node (lf 53328528777233) (lf 106115557171377) (lf 128108608643271) (lf 3383707)) (node (lf 58827026571307) (lf 14027432139) (lf 133605898215603) (lf 12886237248)) (node (lf 1466419) (lf 14832836821) (lf 3178773) (lf 14362001475))) (node (node (lf 3422724115) (lf 33539064487963) (lf 6510338139) (lf 3473761)) (node (lf 10773348927599370633250) (lf 1876173) (lf 1049465172316979368) (lf 119856431841296)) (node (lf 8633859947400709554314) (lf 1712209) (lf 136905641320661) (lf 16643981347)) (node (lf 133603213598867) (lf 66526426882133) (lf 3359023) (lf 14630559834))) (node (node (lf 116560313360530) (lf 35738222026781) (lf 123709823844560) (lf 3506539)) (node (lf 56628540203047) (lf 5973286983) (lf 893035) (lf 14362001432)) (node (lf 1360113478899417126) (lf 123159329734800) (lf 136905574121688) (lf 105565330604086)) (node (lf 12685090997) (lf 123709622509769) (lf 3522871) (lf 16241279077)))) (node (node (node (lf 13423149193) (lf 35737953558569) (lf 120960977617098) (lf 3227973)) (node (lf 15944730714125) (lf 864795044787683484) (lf 1908965) (lf 3473785)) (node (lf 12416524455) (lf 99740291233316286277107722) (lf 1990771) (lf 15369207836)) (node (lf 3288702993) (lf 1089990970819895442) (lf 3350935) (lf 133053390143546))) (node (node (lf 1187979) (lf 106115288719529) (lf 123709890978005) (lf 3424599)) (node (lf 53330676293649) (lf 12953551024) (lf 15504007335) (lf 3506559)) (node (lf 58827026554891) (lf 14832771277) (lf 1099011914909499570) (lf 14631067738)) (node (lf 63225878454323) (lf 14832803989) (lf 3244315) (lf 15704342595))) (node (node (lf 1220755) (lf 1414163272303001626) (lf 778331) (lf 3260771)) (node (lf 1417385) (lf 5839069255) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 4094042157) (lf 663625) (lf 1117027413064843444) (lf 105564793733166)) (node (lf 8929061901273685835922) (lf 53332287348761) (lf 3506479) (lf 133055537627226))) (node (node (lf 1761463) (lf 4094124077) (lf 123709823844560) (lf 3441009)) (node (lf 88859811120682653817520134) (lf 7047159881) (lf 7315742765) (lf 1875992)) (node (lf 166029410254886) (lf 63227757764691) (lf 136904768684216) (lf 123157516910646)) (node (lf 16443220149) (lf 136904298930377) (lf 3391803) (lf 128658296356966)))) (node (node (node (lf 5033517067) (lf 66524279136297) (lf 14698561738) (lf 3244363)) (node (lf 120956816359564) (lf 1581121) (lf 57731273482311) (lf 3219847)) (node (lf 11879653513) (lf 119860459298954) (lf 63228563054643) (lf 136349911810076)) (node (lf 106114751783085) (lf 7852433491) (lf 3514795) (lf 119859653066816))) (node (node (lf 1187857) (lf 136902151184553) (lf 121510733389981) (lf 3359067)) (node (lf 319523) (lf 680003) (lf 7047274569) (lf 9663963152)) (node (lf 102816082665643) (lf 14832738445) (lf 8121131123) (lf 1335397)) (node (lf 92487031301390908245950482) (lf 1540282755513507910) (lf 3195173) (lf 123159664394326))) (node (node (lf 14161436819) (lf 103366643826858) (lf 53332555800609) (lf 3424615)) (node (lf 1876141) (lf 5839052807) (lf 15906726115) (lf 10469212184)) (node (lf 12684992683) (lf 6510223437) (lf 66527500640313) (lf 123156980039726)) (node (lf 7852171315) (lf 53332287332377) (lf 3326259) (lf 126458870415456))) (node (node (lf 10330573028833030774804) (lf 4362575901) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 819750800968704162) (lf 14564335817) (lf 1925351) (lf 16643981336)) (node (lf 11745452199) (lf 102157552558725185994768402) (lf 208914994790492) (lf 128655075131446)) (node (lf 1396146674501828646) (lf 1117015867454570696) (lf 3522875) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7a401c38b0791 0x1d5a402c6d10326 0x1b22403c193033a 0x201e40386c30322) (w 0x20261ac84530689 0x202e15d82c10949 0x203605f80c5094d 0x1452407c2ff05a5)) (q (w 0x1abc32e4811900e 0x205634a85d29027 0x205e3ef84bd0fc9 0x181a40cc3e70df1) (w 0x1684308481b8d5e 0x1fec40c87de8c23 0x207634a86929033 0x1a5433b481f8c16))) (q (q (w 0x208e28a88218d26 0x173a412c19d0559 0x12f43b248278d5e 0x20ae34a864c9053) (w 0x1582349c46b0d26 0x1ab42c3482d897a 0x1abc347482f8b46 0x20ce35786ac9063)) (q (w 0x11ac41ac5870c92 0x17d635785f4906f 0x198241cc3670dad 0x20f6255883b8b3a) (w 0x161c419c8330d1d 0x173a420c82d107f 0x20c42f248439036 0x211e1f386ee908b)))) (q (q (q (w 0x19ca424c32f101d 0x2136356884b8d5e 0x16aa427c5870a2a 0x209c33945ab8ca6) (w 0x214e1ed86f290a3 0xab242ac1cb04c1 0x1adc2c348578322 0xd9c059846a90b3)) (q (w 0x204625e881090b7 0x145242ec13502e5 0x73c004485f8abe 0x1a742ed48618196) (w 0x176e06781bf0b7a 0xa9a431c21b03fd 0x7cc2ab486584e2 0x152413a858090cf))) (q (q (w 0x634263851090d3 0x1976425865c90d7 0x12f42b388210a21 0x9a4131486d89de) (w 0x21c60f481d090df 0x11c423983a71091 0x22439c41b0832 0xec00448758e66)) (q (w 0x21e62d186a090ef 0x183c43dc6530ca1 0x189a43fc46910fb 0xd2c35a88818cf6) (w 0x812442c5871107 0x194c314488784a6 0x17a22ebc5d70c53 0x1a9430448898b36))))) (q (q (q (q (w 0x1abc31f488b8d46 0x17f62cf85fc911b 0x1912447c6a50bed 0x1cdc00445fd8bfa) (w 0x224644686a08e6f 0x22449c72f0011 0x1cac004473b8e76 0x225e0b0829a912b)) (q (w 0x187244cc2b50572 0x226e2e382c50b2e 0xada44ec6b30b0d 0x11643de489f82ca) (w 0x16742ea48a188ae 0x229630681751147 0x229e22984590f7d 0x22454c8270d41))) (q (q (w 0x22b616988ab8e82 0x1592457c6af0bc9 0x22bc303481f903e 0x95a459c2031163) (w 0x167c2f648b5835e 0x22de34a86368b3f 0x1a3c319c6af0c65 0x14542d0867e9173)) (q (w 0x22f62d0863c9177 0x1ad2393c7270011 0x161c2ea88bf8cf6 0x1762460c1750bab) (w 0x23160ba88c38b42 0x1f2a463c19f056d 0x23263ce87730436 0x1a8a465c6330c91)))) (q (q (q (w 0x1a7c2df48cd8d4a 0x38a2dfc0cf0be2 0x1ccc3ad82870342 0x17c60b087890f86) (w 0x170c0e085910bb9 0x1f0c39980e28b23 0x1a7e30a82c48b87 0x165e06785970b8d)) (q (w 0xa24159815d04c1 0x125424d85328b8f 0x234643e82aa919f 0x81412b888f0bcd) (w 0x235643c862091a7 0x188243bc07310ed 0x1a9432048d78d5e 0x17bc45e83be8c83))) (q (q (w 0x205640a85e8917b 0x38a46cc20302ea 0x15cc2bb81f70242 0xde43e948db82c2) (w 0x1ab246fc7f911bb 0x206e2c382ab1036 0x9bc38c48e184fe 0x9fc38248e38f26)) (q (w 0x239e25e84a891cb 0x8c232ec65d0a29 0x222dfc7f30b7e 0x11ec3f048e98e46) (w 0x125424d853091d7 0x406063810091db 0x982477c6530d6d 0x23ce14388f18386)))))) (q (q (q (q (q (w 0x23d624b849b0ae1 0x1daa47bc59d0cf1 0x1f3247cc75b07aa 0x13f247dc7130856) (w 0x19a247ec4990672 0x20842b346698d5e 0x4d412c48218a1e 0x36412148ff84f2)) (q (w 0x3741224243848e 0x63c156424781ae 0x1a1634a86849203 0xc82481c6af0d01) (w 0x241620c841f0662 0x241e2c1888b0551 0x24263ba80ef0fa5 0x1a82485c88b0b05))) (q (q (w 0x1a942f3490d8cd2 0x21e4340490f8d06 0x9e429186818b06 0x7bc14d48798376) (w 0x244e34785669223 0x208248ac0730011 0x98a410c4ef097a 0x1bba48bc1e903de)) (q (w 0x20540ff4919816a 0x99c0af814e9237 0x115c3e6491d84c6 0x248634e8588923f) (w 0x248e06780010b7a 0x159209bc12f026e 0x1a94341492587ce 0x148c48782008d07)))) (q (q (q (w 0x24a609a8176924f 0x812495c22d0de5 0x1bba487c523121e 0x210c155492d8432) (w 0x1624000484382e6 0x233433a45898b16 0x24be29f85248b17 0x21142b349318376)) (q (w 0x1a942e848458406 0x8b437749338bee 0x86410d86fe926b 0x24e614d82b2926f) (w 0x24ee3cc81350ed5 0x1dda49ec4530fc5 0x114c48f493f88a6 0x25060778176923f))) (q (q (w 0x160a2d0c5a10bfd 0x88437849438a7e 0x24961108924928b 0x121a4a3c0ef0955) (w 0x1a82243c0cd092a 0x99c3c649498bea 0x5d24a5c1af0376 0x86c156494d90a2)) (q (w 0x244e25e8912929f 0x25461b381930a29 0x148a4a9c4bd0acd 0x212c31049558a7a) (w 0x19e42ce860c9097 0x19e611086ee8b3b 0x8024abc2190de5 0x19ec33649599162))))) (q (q (q (q (w 0x256e0dd82568cdb 0x19aa4aec13509b5 0x114c39d466b8d4a 0x24d649a82a892bf) (w 0x5ca4b0c5a104a9 0x3bc0ff485190a2 0x18b634e862c92c7 0x32448e49658c2a)) (q (w 0x12a4b3c267123b 0x60c2894969860e 0x25b6277858492d7 0x15ba4b7c4590f39) (w 0x204428a87ad0976 0x18ce319867292e3 0x11ca4b9c2210f59 0xe2c20f49759092))) (q (q (w 0x25e6277851292ef 0x197a4bdc07712dd 0x10e4169465f8d2a 0x25fe21c841492fb) (w 0xb4a4c0c2790e15 0x107c3cf4983875e 0x115c3cf498588ae 0x26144b78385130f)) (q (w 0x88440388d89313 0x15d41b586eb0f5a 0x46c08c85550612 0x3fc17180d9022e) (w 0xfbc43b87570206 0x1e9420d843905a6 0x25ec3b780e50e5e 0x115c3cf838b1312)))) (q (q (q (w 0x1e82081c96f130a 0x40e081811988a6 0x14f429f856f0f59 0x20c6418862092f7) (w 0x24524c2c3310831 0x25bc3978989804e 0xec423841038206 0xfac1f782d29317)) (q (w 0x263e27784da931b 0xe9c4c8c3f705a5 0x13ac27f84869327 0x265e1d482d2932b) (w 0x15bc2bb81f30aa9 0x266e21b897c9333 0x1592462c8c50d35 0x267e29f899d87b6))) (q (q (w 0x6ae0d680d70355 0x99a0d6c80712e1 0x249c3c28971835e 0x25340d6487990f2) (w 0x11e425c87a701de 0x154c403822110f2 0xc044cc897b0f5a 0x40c3d28475069e)) (q (w 0x1ea2081c7570f56 0x25363d381ad88f6 0xdc01d80250205 0x9e434085248207) (w 0xe2c08146818376 0x10ec3858421078e 0x10e44c6843705a6 0x1dc3b787a50232))))))) (q (q (q (q (q (q (w 0x40e375872f122a 0xa418e81ad10f1 0x26643d68221083e 0x10843d287ab12f6) (w 0x6b621d870b086e 0x15dc14e80d70481 0x7b40e8855704ca 0xc74242853b0a62)) (q (w 0x1e9c0d689770052 0x40c1e482fd05c6 0x2454039876f0dd6 0x10e4169898d00ee) (w 0x1cbc3d2843b086e 0xe2c20c41038232 0x6b639789148233 0x40c1e3c0270835))) (q (q (w 0x15ba081c72f122a 0x12ec2bb472f8a7a 0x133a4bdc20f10f3 0x26862b78573024a) (w 0x261a4d1c1210aed 0x136a081c96f0206 0x2144289496f8cda 0x22a64548584930f)) (q (w 0x269609a84ef02e6 0x227e47e8169113d 0x231607788c512a5 0x222ecc8bb0bb1) (w 0x60c15c46e38dc6 0x269e22b87369177 0x115c3e849a980e6 0x1fc04c82589357)))) (q (q (q (w 0x169c2d885f70082 0x173c2e885a30b32 0x13fc3ea813502e6 0x115c0c988c50fa6) (w 0x1f5204cc221014e 0x140c28087d31042 0x88404c88218eba 0x1e2c38886cf0fb2)) (q (w 0xd3c22b87750de2 0xae40f782b68133 0x36406e81a9135b 0x168c3508584935f) (w 0x168c33985129363 0x6bc10085e509de 0x25c03f49b384ce 0x168c2d385b10082))) (q (q (w 0x1e2c09a81730b9e 0x13fc3ea89b30132 0x8840c988c50fa6 0x1b3c3ec875d014e) (w 0x115c3ba86f10e22 0x944d7806f013e 0x11b41b4833b10ee 0x140398077069e)) (q (w 0x26ac16983f10796 0x25e1f789a907d6 0x26943e984ff0fa9 0x208422b8193118a) (w 0x80a04cc45706ba 0x9e404c45a7902a 0x449086148133 0x440068615858a))))) (q (q (q (q (w 0x1fc040806500c2 0x8042f285a30b62 0x1e2c0128267035e 0x88436780a70132) (w 0x1dd437887110fb2 0x115c3d887cf0e6a 0x108422180370032 0xb4c191809708e6)) (q (w 0xf2c1f883eb07de 0x464d489ab00ee 0xcdc030c03706d9 0x11d423883c905f2) (w 0xad2008c9a90022 0x19643881d103d6 0x25e28185010909 0x2660d881b91245))) (q (q (w 0x80408684f301da 0x17a428a85130406 0x174c2d1859b0ce6 0x13ce09a81730b9e) (w 0x12f4077865d094d 0x13cc3ea84ff0fa6 0x11e404b875d0326 0x1ec43c580650a66)) (q (w 0x115c3ba87350f9e 0x166e0fb855689e7 0x91c0f9811d01c5 0x16c62cd82b7056a) (w 0x1dd42ac822109e6 0x272279c4570de2 0x1bc071802d0526 0x15dc2a8823f0896)))) (q (q (q (w 0x1f622f2c0050ade 0x25c29945e988ae 0x9140d481e90cbb 0xadc15a811d048e) (w 0x26bc0f5865c902b 0x2086145844a8cbb 0x208422b84f30d9d 0x17942f485b1102a)) (q (w 0xe5c169836b0602 0x11c41a783a9066e 0x26ac00883c308ea 0x1cc4d480050032) (w 0xea4238401180ee 0x34606880088033 0x14fc13386810e55 0x32c3a687030ea2))) (q (q (w 0x13ce00487270192 0xad42d8c11d0489 0x58415c45e5856e 0x1a062f2829b048e) (w 0x944d781d304ce 0x13cc002803b006e 0x15bc24d899889e7 0x125c18082d28e57)) (q (w 0x10ec21c84f30e56 0xf0c23a84710842 0xe2c1c2838d00ee 0x22b2279c01106e6) (w 0xf2403982f900c2 0x205621c843708ea 0x26343a08989083d 0x442798439102a)))))) (q (q (q (q (q (w 0x4600884f30832 0x1bc2279c4570ee9 0x11e4299474188ae 0x11d419b8470902b) (w 0xb34490c3fd10ef 0x444504989858e 0xadc06f89109367 0xdac02482d30572)) (q (w 0x26de22c87c2936b 0x1bbc3e582211189 0x11643ad87c50ee6 0x37401a804b0306) (w 0xb4c1fb83070d02 0x26d423a83cb136e 0x1404273803d04ce 0x10dc21d832109fe))) (q (q (w 0x16c20f84190662 0x44001805d00e2 0x212423848c59366 0x116443a49b588e6) (w 0x4446280271373 0x26f60e582669377 0xa6c4dfc2370569 0xa2413249c181c6)) (q (w 0x226e44d80ce9387 0x3a427c85490a8e 0x1a8c0ba85850b06 0x19d42d185990b9e) (w 0x166625e85150ce6 0x8e415c88db0569 0xad22d1c2c71326 0x1f122e7c2b902c2)))) (q (q (q (w 0x264e3e388db89fe 0x64c1ae89a50b32 0x54439887af0f82 0x9e439982eb1382) (w 0x26bc3e5870f0f12 0x1b3403c89bd0b46 0xec01b80250eb6 0xe5422c873310ea)) (q (w 0x21cc20f84210876 0x444db88c51366 0x261a2ccc9bb0592 0x13bc09a819306ba) (w 0x11cc17f84708b47 0x173c09081a88e67 0x261e4db8872918b 0x16644cd89b30022))) (q (q (w 0x464d98011136e 0x1b322ccc4590f8d 0x11643ad49a588b2 0x26ee18084749367) (w 0x27063de80890e1d 0x27163a982190dc9 0x271e10c80ef0df1 0x12124e4c1f70539)) (q (w 0x541694485892a 0x114c3f0401581b6 0x2736229875e9397 0x112217dc2fb05c9) (w 0x11aa223c447059a 0x194c33e444986ce 0x274618c841a939f 0x10644e9c3b50a61))))) (q (q (q (q (w 0x4942b949d58712 0x22c415649d78ade 0x164406748b18402 0x26164c2841e8b23) (w 0x15924ecc36908e5 0x14fc419c5871066 0x277641a846693b7 0x10344efc6410d61)) (q (w 0x8bc04049e18b0e 0xc4c30a49e3801e 0x9fc15449e5861a 0x207e40f82a893cf) (w 0x18fe20689b10c7d 0x26c620f84e904cd 0x11aa4f4c4ef09ad 0x18524f5c3bf1196))) (q (q (w 0x26424f6c37b06ea 0x1a4c2b3499187ea 0x12a349c4bd07ce 0x108c20849ef802e) (w 0x273e4e7865093e3 0x14ca4f9c1990a21 0xa8c2c249f58396 0xd8c28749f788d2)) (q (w 0x131c4f949f9897e 0x8042cf863a93e7 0x18dc41584668b3f 0x27ee1ac850e9057) (w 0x119a4fec14b1379 0x69c15c49ff87ce 0x280e08a81009403 0x23be2c388ef0c75)))) (q (q (q (w 0x2772502c6b10b0d 0x108c4ee4a078862 0x282e1f386e49413 0x1ac635186a50d61) (w 0x283e2bf8a0d8b0e 0xefa30ec61d0589 0x15fc35186a50c6a 0x1b92508c53d0846)) (q (w 0x22fc3304a1387b6 0x22fe25e84a50b0e 0x161250ac34f08dd 0x137c2984a179116) (w 0x286e1e483b11433 0x1b924fbc9f70a25 0x153c50c4a1d87ae 0x18ee329863a943f))) (q (q (w 0x1ac62c386b10b09 0x115c16e8a111431 0x52c4304a1189da 0x1d6c47c8a109443) (w 0xec41da84709423 0x287c508875f1432 0x1d943ae82e71436 0x96c2d086b89423)) (q (w 0x107c5084a198b0e 0x184c2f744e189c2 0x161c10086b90bdf 0x1ac250dc2211423) (w 0x2d44ee4a1f84f2 0x289613c82569447 0x289e28789cf08c9 0x19ec35ac6b50b0d)))))))) (q (q (q (q (q (q (q (w 0x194c35485849453 0x13fc2704a2b8ca2 0x28b62f7820489c3 0xf2c173c2e70791) (w 0xd2a517c35908ca 0x1d6c16e8a3186b2 0x1a943258623145e 0x14c429e857f0d46)) (q (w 0x8ec2bb46238eca 0x13b426f86228d47 0x144a311c423089e 0x20d42324a2f86b2) (w 0x1d8c4d083cb1467 0x28de1f889a0946b 0x1d7a51cc3f108dd 0xcf419c862308e6))) (q (q (w 0x188e270876305a6 0x1d7251dc1010419 0xcf41998623082a 0x13fc3b184e105a6) (w 0x13862968a348667 0x283a311c6a51409 0x13842994a358a7a 0x13b41ac8a3509be)) (q (w 0x137e22784230666 0x113c1ac8a0b144d 0x12f427684230ed6 0x1d943af84df0ed6) (w 0x1a54312834a89bf 0xd6422883bb0c6e 0xccc1b982dd143a 0xe2c3ad875f0eca)))) (q (q (q (w 0x137e19984df0eba 0x138619e833908e5 0x1b92312c84d0b0d 0x138426f484d845a) (w 0x661d3801889c3 0xccc3b184e105a6 0x284c1dd433389be 0x138625e84a489bf)) (q (w 0xcca51ac2370419 0x185c162433389fe 0x143c2c5857e8c2f 0x17de31185f6947b) (w 0x7dc131462384b2 0x113c2118a32947f 0x29061ac82e70796 0x161a391c7231229))) (q (q (w 0x194c35b845b139a 0xd641e584650ca2 0x105421089cd05ce 0x116c520875d0632) (w 0xb9a35bc76305a6 0x1adc3af891587e2 0x192450e84648d6f 0x161c22886ad0d5e)) (q (w 0x290e2108a4186b2 0x25fa522c42108e1 0x291e3ae897f8632 0xd6416e84511105) (w 0x1abc310834a9493 0x114423286490c43 0x133a525c35905ba 0x11442c3411b8236))))) (q (q (q (q (w 0x1adc3ad8a490eb6 0xf2c1df4a498eca 0x1a5431b834f08ea 0xb7444146378d66) (w 0x220e29e85828d67 0x18dc3594a4d9342 0x18de3b2858705ba 0x11c2359c34f08e5)) (q (w 0x26cc31b4a4f8796 0x1adc3ad8a490ebe 0x1ade46584648c6f 0xb6430dc61b0589) (w 0x11e42e284a50c8e 0x15240878531019e 0x159c28a853d0a8e 0x1a64331867d105a))) (q (q (w 0x119427d86510ca6 0x19461ac84bd144e 0x108c3ae83190829 0xb9c1e586510842) (w 0x1c843ac875f139a 0xb4c19187650ec2 0x198e31b876b0ec6 0x155a34cc4790a61)) (q (w 0x2926298853b03da 0x88441fc83f0acd 0x115c03b875314a3 0x291c3b2876b097a) (w 0x198c17383cb0dca 0x198e31b876305a6 0x1d6447c84230ca1 0x1dac19187610e42)))) (q (q (q (w 0x291e3ad84550eca 0xb4c52389210ebd 0x248633187630c6e 0x1d7c4d988f90ca1) (w 0xc6420a84210872 0x1d6433189210eba 0xc8c3b287610e42 0x18dc3b5876305a6)) (q (w 0x8b405482a88c6f 0x24864b282c48cc7 0x292a4b2c3ed05cd 0x26841e58a478846) (w 0x292e2a787650ec6 0x1d6a322c6530c89 0x2682525c75f1496 0x1d8c4b28a4b1322))) (q (q (w 0x259631b854f059a 0x138c4d083af0829 0x14c43b189650eba 0x291a4b2c6370a9e) (w 0x2594173875b11f2 0x291e31b83b10eca 0x1d92525c8bf0ec9 0x20c44164a539082)) (q (w 0x1d6c47c82dd1012 0x1d7420a830b05ce 0x1d944b2876b148e 0x18dc1da83b10a7a) (w 0x20c65098a529013 0xec440484710ebd 0x289a404c637076a 0x1d74211865109f2)))))) (q (q (q (q (q (w 0x138c20a8359097a 0x1d7c3b087210eb2 0x1d944b2876b07d6 0x18dc1d783cb0a62) (w 0x18e41df46519012 0x12f425286610cf6 0x14c423c876505ba 0x1dac328875b0796)) (q (w 0x22fa328c80912ca 0x1dac3b2875b05ba 0x119245fc53108f2 0xb9c45f4a2786b2) (w 0x1946328880912ca 0x26cc404c3eb05cd 0x18dc32888bf939a 0x194642687568c6f))) (q (q (w 0x1d922fbc5f704ad 0x20d4234496589c2 0x189e5148626906b 0x27362c389df081d) (w 0xebc23a49df8112 0xa2c1314a2988e6 0x292e16e8a4a948f 0x18da52ac2dd0689)) (q (w 0x6600c863789fe 0x11d252bc05d0725 0x295c52cc3370786 0x1d8c00c82d30872) (w 0xf0c2384a5b8c6e 0x6431b8a5714bb 0x18e426f4a5b94b6 0xb744b286610cf6)))) (q (q (q (w 0x296c1c5875b1366 0x18dc23c876506e6 0x198647783ba89bf 0xf2c3ad89b305ba) (w 0x137c3b589a1146e 0x18dc1b987630a52 0xcc44da44df8eca 0x18dc00c8a5692cb)) (q (w 0x26d645c83ba8033 0x137c199896509d5 0x18dc00c838705a6 0x296416943338ec6) (w 0xb4a4b2c763070e 0x294c3b54a5990ee 0x6252dc3cb07e2 0x143a4b2c63712ca))) (q (q (w 0x1d541ae82550af6 0x1d4c4ec81cb0d86 0x1a3c2ff85670442 0x1ae435786130ce6) (w 0x1b942c38a530d5a 0x1dac25e88770796 0x1d940d7852d146e 0xe1c169875d08ae)) (q (w 0xab22ffc1290ec6 0x296c23846ad8432 0x25942ff85330a7a 0x1d7422b80190666) (w 0x198200cc4df0c6e 0xb4c16e88770796 0xe2c1c4875b1366 0x18dc1b987630032))))) (q (q (q (q (w 0x8e42b940198eca 0x121606684848667 0x3fa0eac0cb03a9 0x126c2a940ff818e) (w 0x154e24d855489bf 0x74a244c0cd0911 0x3240a641d38196 0x53e064814e829b)) (q (w 0x7420ebc0cb03ad 0x126c43341d18196 0x155e24d85568aab 0x1342267c497099d) (w 0x126427e44d1892e 0x13f606588708933 0x25a2ffc29f100d 0xed42cd4097819a))) (q (q (w 0x4f6060813c8b37 0x132218bc2bd062d 0x124c2a644c9891e 0x70606181c08a9b) (w 0x3d20dfc0c3037d 0xafc1c140f5817e 0xdfe15f837e8707 0x4ea1c0c2bf0701)) (q (w 0x2fc07b413b8182 0x11fe062847e81ef 0x120223ec0c508f9 0x113c4f84481818a) (w 0x19606580648cc3 0x16fa2edc0c30bb5 0x110423845bf8e9e 0x4de06081368d5f)))) (q (q (q (w 0x2792433c45113d5 0x113c5044871857a 0x279615f89ec92cb 0x232ec0d50cb9) (w 0x165400045938b26 0x16362c680008b2b 0x33a000c58f0001 0x1704067458f8b7a)) (q (w 0x33e2e280ce8b7b 0x79a2e0c5e103cd 0x186416241e78bc6 0x161e35c8586858b) (w 0x79a2e0c6a50b81 0x19ec2d441e78d2a 0x16ce32985b28b53 0x16d22d6c6130b59))) (q (q (w 0x1a7432a45b58c26 0x172634e85c88b8b 0x16922e5c69d0b95 0x1a342c645a58d1a) (w 0x16f634685bc8b1b 0x195a2f0c68d0c2d 0x19c400045e38ce2 0xb1633882c48003)) (q (w 0x18c22ddc6470b75 0x191c2c946138c8e 0x185e323861a8b27 0x17ca2efc6050bbd) (w 0x181430145f38c0a 0x165630285948c07 0x22063c0c70011 0x33400440d581aa))))))) (q (q (q (q (q (q (w 0x2f605e8008819b 0x22064c0c90011 0x34c00440cb8196 0x181639f800881a7) (w 0x2230cc7450011 0x1c0c004461b8e9a 0x191e3a880088c63 0x22329c7490011)) (q (w 0x1407140098d82 0x1e00380e2800b 0x11f2071c2c108fd 0xb04240447d8582) (w 0x38e24680e288ff 0x11fa23ec48d08f9 0x1254244447f891a 0x25e24a80968903))) (q (q (w 0x1972244c49b0b35 0xf3c30b459b83ee 0xda4408465587b2 0x26d44164657869e) (w 0x6627f80188cbb 0x11c2338c31114a9 0x8e43a9467b874e 0x1a560448a248d1b)) (q (w 0x14ca34ec20709f9 0x6428246a580be 0x1b0600280ca8d73 0x1a9629886a50725) (w 0x244a381c42108e5 0x115c3ae473f905e 0x1d2618889e08e8b 0x259a179c2f31135)))) (q (q (q (w 0x20bc303474d8006 0x244e43785828ea3 0x106a4dac25109b5 0x284c32e49e18636) (w 0xa2c050465d85ba 0x274e1d489d293d7 0x27b629983ab0a75 0x27a433786290691)) (q (w 0x27c623a834f0622 0x1d9a504c4b50791 0x115c23c875d13e2 0xebc21b89d30eba) (w 0x1ad433689e893e3 0x1d741888479144b 0xb4c4f887670832 0x1d9a52ac0190ec6))) (q (q (w 0x27c44c54a25944a 0x1d8c1698a550a62 0xb4c4f8867b0032 0x1d7233dc0190ec6) (w 0x26cc22b83870832 0xb4c00c89f10cf6 0x9f42cb467b8ec6 0x201c47282aa9317)) (q (w 0x1614448841093e3 0x295613c842b0112 0x185616f82d70c29 0xada52dc021013d) (w 0x16741554a5f8526 0x18942874a6184e2 0x1a661b9869894c7 0x14ea532c7510559))))) (q (q (q (q (w 0x7d40374a6788f2 0x7d604f80a300ae 0x2762313c6270691 0x9a42c24a698886) (w 0x281410788cd056a 0x6bc0e587531422 0x29b6012814e94d7 0x29ac13182670512)) (q (w 0x13bc52a87550856 0x4a44de4a6f8ece 0x19a44f384db138a 0x161435586a10c22) (w 0x29bc3ab827f0152 0x29543aa842b0dca 0xc4400c876709de 0x7d200cc0190ece))) (q (q (w 0x110c23989c58676 0x19ec16680190e0a 0x1400388e88033 0x29c61b9853494df) (w 0x299e0d7837314cd 0x2052539c1311135 0x13bc3584815835e 0x25e253ac7670d63)) (q (w 0x106a53bc82f0ce6 0x643ae8439065e 0x10e42394a798cf6 0x29e433d80190eba) (w 0x72c48e89bc8033 0xe2c1978414923b 0x261253cc4391472 0x1d144d98a7b8716)))) (q (q (q (w 0x1d9200cc67b0032 0x197629f83790cba 0xebc32e82e70eb5 0xb4c21b875d0752) (w 0x22fc00c87690ec6 0x19763b182d30752 0x19ee0c18269056d 0xd1245fc2e10695)) (q (w 0x19743b54a7d85aa 0x15fc448840c8cbb 0x13fc3b384ef0622 0x15fc46a834494ff) (w 0x1d9a46ac4ef0622 0xb5446a8a8189fe 0x29fc1bc875b0792 0x160a46ac34f0842))) (q (q (w 0xebc46a4a7f941a 0x14fc21b875d0752 0xb4c00c87690ed6 0xebc23a865d0ec6) (w 0xad232ec76305a6 0x1d1432e48d5841e 0x19763b182d3086e 0xb4c1da83af1341)) (q (w 0x19f2541c65d0ec6 0xc44287840d0c8a 0x108427f876709de 0x18fa33ec379069e) (w 0xf2231fc4ef0622 0x12ec33e875b0962 0xebc541856f08ea 0x10dc3ae83b50752)))))) (q (q (q (q (q (w 0x643b4876305a6 0xb4c21b87450cba 0x1d4415444b18ec6 0x19f613c8a7e8cbb) (w 0x160c34a851d081d 0x2a1605886e49507 0x11c253eca7d0791 0x55c44d4a878962)) (q (w 0x160443484c5098e 0x19cc350850f0a26 0x216431d83bc9513 0x276a546c3cb1517) (w 0x2a32547c757045a 0xb4c1f5875b06f2 0x2a1c00c87690ec6 0x2a4616b8870951b))) (q (q (w 0x14f42904a9385be 0x2a5e30b8664952b 0x294a54cc4ff0ec9 0x1062529c53f09fe) (w 0x1d745438a9b874e 0x12c43b182d3151a 0x11c41f589b2950f 0x12c43b182d3150e)) (q (w 0x13ec27c889a8963 0xae40c185149367 0x6a2543c20f0aba 0x2a3615c82b502c2) (w 0x19cc3478a870acd 0xad2543c68f0ac2 0x2a7e2c08a9d84d2 0x143a442c2dd1109)))) (q (q (q (w 0xc2c20a4aa189de 0x18a41e0834506e6 0x2a8e44e8859116e 0x160c107853d0ae5) (w 0x2a9e29e8a3c954b 0x2a0a554c2711035 0x1452541c42b0112 0x12c2555c2ad0b3a)) (q (w 0x13bc54f4aad90ee 0x2a3c54fca530ece 0x276c466820f0dca 0x1da429f83cb140a) (w 0x2a3e556876b0032 0x2abe16a83730791 0xe02537c76314dd 0x21ec23243819242))) (q (q (w 0x2ac61ac8a329243 0x43c2b14ab38796 0x15fa55ac4c70a2a 0x282c5584ab789de) (w 0x1741cb4ab98ed6 0x120c52443978792 0x2af616f83be9577 0x2ae255fc5470afd)) (q (w 0xb5c1df4ab98846 0x9c02e88e89583 0x1602561c4190836 0x13ec562c51302ae) (w 0x11f429181db019e 0x158426286170cb2 0x1a1429f89db156a 0x2814466889d103a))))) (q (q (q (q (w 0x15820edc6b511ee 0xa12563c50f0af2 0x2a2415281e102ae 0x2a2629f89db0b02) (w 0x54c06788690275 0x38c51284d9062a 0x1d9c27785131512 0x1c843ac87611532)) (q (w 0x2814466866b105e 0x12f432c86b511ee 0x178430b85cd0c02 0x10b456384c7098a) (w 0x1d643b08431085e 0x1ad447b889d103a 0xd6442c887b08d6 0xdfa47cc76b11f2))) (q (q (w 0x156291852100aa 0x462563c2910009 0x2a242894ac98842 0x76c2f084ef0c02) (w 0xd64235882d098a 0x2b243b4853f0ac2 0x1d84218842f085a 0x1d743b587210eb2)) (q (w 0x207441788f91572 0x21ec50288cd113a 0x76e35a88f710b2 0xc96195832509ad) (w 0x76e3b58a0b03b5 0x2ac2300c5970ccd 0xb8c1e441db83b6 0x2a2618e897691f3)))) (q (q (q (w 0x76a55cc53f156d 0x106a0edc76b1416 0x14f42994a0b863a 0x2b360fb85569597) (w 0x994567c1eb03a5 0x99a569c26715a3 0x52c1324ad590c2 0x2b6630382ac95af)) (q (w 0x1c1256dc43913a1 0x14fc210843b0cfa 0x19f60ed875f0ed6 0x227445b8a130779) (w 0x1d6c33e841906e6 0x1d7a33ec76b0ed2 0x1ccc509c1db151e 0x160a547c1db0ebe))) (q (q (w 0x2334292840f049e 0x227450286850c82 0x1d741bc8a8f0842 0x1da429f875b0cfa) (w 0x25ac15b467d8ed6 0x19f633e875492d7 0x2a3e0cc822b10c9 0x1d7c56ec7330031)) (q (w 0x292c3b24adf83b6 0x196423f84ff1497 0x160c27c85470c2e 0x134c50288cd0b0a) (w 0x10ec382827914ea 0x1d643b08adf0842 0x145c3aa875b0ed6 0x1d7c33e801905d6))))))))) (q (q (q (q (q (q (q (q (w 0xc3432a4adf83b6 0x29241b983bb081a 0xb7423c847f0cb2 0x134c27f87651496) (w 0x1dac3ac87610ec6 0x6416485170eb6 0x1d740ed875f0cfa 0x190444e88b715be)) (q (w 0x26d42084ae1940a 0x1d9c53a831109de 0x2b7c3ae875515c2 0x26d6502866b0c82) (w 0x26d456fc4210e65 0x76c3af867d0032 0x26d616e83ba8cfb 0x12c416683fd1559))) (q (q (w 0x1062556c1db0ebe 0x11bc1e583bd06e6 0x294a570c89d116e 0x2ae43b386e507b6) (w 0x28144668ae10842 0x1d3602f874c94a7 0x20c427f8419072a 0xb243b4853f0eb6)) (q (w 0x19541bb83bc9063 0xa0427c80cf1366 0x160c2bf870502b6 0x2ad441884210876) (w 0x1d643b08a53069e 0x207445b875b0e42 0x23dc50288cd113a 0xbac3b4853f0d6a)))) (q (q (q (w 0x1ccc210891286ef 0x1d741bc8525035e 0x76c3af8aad06ee 0x2274342867d0eb6) (w 0x1da429f8a05119a 0x21344ed43778ed6 0x27c43ab48318796 0x1d7c56e8376909b)) (q (w 0x2394331491383b6 0x29ac13146638e0a 0x1d9c53a84ef04d2 0x294e16e83be93e3) (w 0x1d5c4f884ff0eca 0x11d41e586e50cc6 0x184433e875b0ed6 0xddc44e88b70b0e))) (q (q (w 0x1d7c489843b0842 0x2b44264a6b83b6 0x213636187050eae 0x29d4277826912d5) (w 0x25ae35a88f70ece 0x2a1c32c83270ca9 0x12f423f83450a1e 0x13fc3b28a4b05ba)) (q (w 0xdac426896b09a6 0x1d643b08a6b069e 0x1844417875b0ed6 0x23dc42c86290b0e) (w 0xddc00c85170d6a 0x1d7c489843b0842 0x198c372465583b6 0x28942e280e28cc7))))) (q (q (q (q (w 0x1d9c13e83110b1e 0x1d944d984ff0b0a 0x12f426385490a8e 0x1b9411685671066) (w 0x1c843ac87610796 0x233444e881d0ed6 0x641758517140a 0x1d9a426c1db0ebe)) (q (w 0x144c27f8a4b89de 0xdac40888070eca 0x213423a8811869e 0x1ad447b876b0eae) (w 0x21360ed875f0032 0x159c25e8a9913e1 0x27c644e881d0796 0x25ac28a84ff1051))) (q (q (w 0x83c4f88475069e 0xa2c15b82b50306 0x23dc33e876b109a 0x244c22584210d6a) (w 0xddc00c82c70592 0x19543ae81db0ebe 0x1956408801886ef 0x26cc1158199054d)) (q (w 0x16142c185490a8e 0xa240a182648cfb 0x20a627c850e9023 0x20c4238484d86a6) (w 0x1da43ab81db0ebe 0x184433149138ed6 0x10ec47285830d56 0x76c3af89130842)))) (q (q (q (w 0x1dac3b4853f0eae 0xb2417c83968cc7 0xb2417183968d57 0x29ae355847493e3) (w 0x160c47284430962 0x10845028831119a 0x1da429f86631226 0x76c3af83770ed6)) (q (w 0x2a1415646638eae 0x1b0c40386510c22 0x1d5c32a836b0cfe 0xfbc3b584750032) (w 0x1d7c1bb86630032 0x83c54f465183b6 0x14fc23883cb13b6 0x76c3af8a05119a))) (q (q (w 0x19563b4876b0ca2 0xe6c32d847d0a41 0x276c4d98597097a 0x60c1078ab50a2a) (w 0x11d415b82b5069e 0x227440e86850a7e 0xa0427d86b511ee 0x1d643b0843b0e0a)) (q (w 0xfbc17586510e42 0x76c3af83771426 0x160c1348ab90afe 0x281446686550842) (w 0x29ac3b4876b0a7e 0x1d7c1bb8a1307de 0xf84372465583b6 0x1d840458871150e)))))) (q (q (q (q (q (w 0x208415b46638e42 0x14540c186630eaa 0x23dc207840d117e 0x1ad441786410c52) (w 0x108425e8a0510b2 0x1d243b346638eba 0x1d74331876509fe 0xbe41e483730716)) (q (w 0x11c423a8421069e 0xb2416386510ed6 0x195400c83ef05d6 0x76e0ed875f06ee) (w 0xc1bbc3210835 0x832328c419072a 0x11e456546558396 0x19fe2cb868a8cc7))) (q (q (w 0x1c8620c83730781 0x13fc3b282dd1545 0xb4a418c75f06b2 0x20c221ec43f087a) (w 0x4f221fc75f1486 0x23a209ec5bd0b9a 0x106420d838d063a 0x20c61ac88348b9b)) (q (w 0x10fc3ad85cd0842 0x2cc36145cd8ebe 0x1d6c39186e5006e 0x1d7c21f85cd11cb) (w 0x2a5c264443f8eba 0x23a611c82b28b9b 0x11a2489c35908d1 0x284e21882791456)))) (q (q (q (w 0x1d721d6c3ad03e9 0x27dc3ab4a2b9586 0x23dc43d896b09de 0x281435a8859119a) (w 0x25ae21083590ece 0x23944fbc2dd0695 0x290e1e5857291cb 0x25ac5154a6b841e)) (q (w 0xb4a21fc75f087e 0x11924b5c3f307da 0x2662515c42d079a 0xcdc4074a75876a) (w 0x104c53e480f875e 0x154c2b94a7d8616 0x2a5e13882a8950b 0x173254fc6650991))) (q (q (w 0x9c41554aa38222 0x45c10480fe955b 0xc044cc40ff8972 0x11c421f41178592) (w 0x1d8c08b84749587 0x1d7456184390962 0x1612561c1db087e 0x172c09d4acb8a16)) (q (w 0x1a14290413b8b1e 0x25d420d45cb913a 0x25d64c8843907ea 0x76c561875d0ec6) (w 0x2394234443f887e 0x13fc3b288e586b2 0x20bc42c86490c52 0x2b0e3af843f0846))))) (q (q (q (q (w 0x154a56ec2350ae5 0x13343514ae183ee 0xb2416684b08d47 0x1d9416e83c095c7) (w 0xde442c863b09fe 0x1452572c43f0ed2 0x3642a94a6194c2 0x13fc51b8ae7899e)) (q (w 0x1d6c4cc839705fa 0x10fc201876315ca 0xe5e5618ae303b6 0x28f2561c30b09d5) (w 0x28941ac84ef0a32 0x10fc21187490622 0x28f625d87670ed2 0x2b962b7853d156d))) (q (q (w 0x1d9c0ed882f0d42 0x1d7c51e843f0846 0x108450a4a3d872e 0x1d2428c857e942b) (w 0x19cc350850f142a 0xc443b4882f144a 0x1d9c2778a3d087e 0x1d8c4cc84bb072e)) (q (w 0xe5e51e8ae303b6 0x1d7c21f84231566 0x28962118ab08a33 0x23be47783791369) (w 0xfc43ad83791515 0x10fc1cb83cb0a32 0xf221cbc1db0ed2 0x2b7221fc63705fa)))) (q (q (q (w 0xe2c21f45198aa2 0x18de1c8853a887f 0x12bc29884ef154d 0x12ec17e82e706b2) (w 0x26d61e484210ece 0x98a51ec4210b09 0x28943af4a8b8396 0x2ac2553c3cb144b)) (q (w 0x1d741e5875f1592 0x2a82553c397154e 0x18ec1df4ab386b2 0xf2c564c2dd10b2) (w 0x2a9c3ad84ff0eca 0x15440e3853495bb 0x10bc5608aa295c7 0x2b245588a2b0a26))) (q (q (w 0x19241ac84ef1566 0x216431d882f0ce6 0x1d6c56e87671547 0x15643ac8761154e) (w 0x2a9e1e5875f03b6 0x20bc3398ab31501 0xd12540c75f0976 0x14c1c0835505de)) (q (w 0x1d2427a86610736 0x15fc27f87670622 0x18a4322856f0a7a 0x1d8441788590d42) (w 0x76c1cb85170eb2 0x28943af8423154e 0x108c47243819502 0x18a441786490ebe))))))) (q (q (q (q (q (q (w 0xe061c0876510b2 0xe043af84231481 0x46421f89b48703 0x2a24391443f8716) (w 0x292c1cb83810eba 0x10fc2b7853d0afe 0x1d74553875f03b6 0x20bc35083970702)) (q (w 0xd2c16e8a98887f 0x18a43af83590cc3 0x10fe21f875b10b2 0x12ec21f8ab30ecd) (w 0x1c8e41786730ebe 0x1a845538ae503b5 0x10fc3b38723105e 0x1d9c50e8aa2887f))) (q (q (w 0x1d643b083590cc2 0x1d7c42c86290ab2 0x10fc21081190eb6 0xe5c1c0875d03b6) (w 0x641fb89ba8703 0x10fe0ed83970702 0x28ea391c2890565 0x284434647598396)) (q (w 0x1d54138824f0eae 0xdcc296840f04c6 0x76c00c83f70792 0x2164322875d041e) (w 0x20bc350858304d2 0x1a361c083970a7a 0x15dc34682f908e9 0x641fb843f0ade)))) (q (q (q (w 0x1a360ed8381072e 0x1a34330c6610eb5 0x18a42bf84ef0ece 0x14f441788590d42) (w 0x641fb843f0ade 0x1a360ed83970702 0xe2c08c8a7d083d 0x15fc27787670cc2)) (q (w 0x20bc42c86a10c52 0x10fc2b7853d0d1a 0xe5c1c0801907ee 0xfdc23a443f83b6) (w 0x76c1cb83810032 0xfdc522843f069e 0x76c1c083970032 0x11fc2e2858e83b7))) (q (q (w 0xe5e4dd856e8703 0x15c221fc2791505 0xf5c1de46618a7a 0x1d56180856e8d1b) (w 0x14f43b0c20f0ae9 0x10f621e841a91cb 0x26d60ca81990b2d 0x130e26180eb094d)) (q (w 0x15324ddc2390569 0x260a344c6170d12 0x19fc2a649838662 0x7941d186888cff) (w 0x28962a78530943b 0x28762c28a1d0afd 0x99a520c391083d 0xcc44cb4a45839e))))) (q (q (q (q (w 0x292e1ea846a932f 0x106253ec13909b9 0x1a3c2b04a818722 0x2a2629e85249507) (w 0x11ac2b3850d0559 0x20bc43d881d0c0e 0x145254cc859113a 0x2a8e1b38449139e)) (q (w 0x962553c3790779 0x6bc10645fd8bfa 0x2b261da82d29583 0x15da56ec43708e1) (w 0xed45704ae5847e 0x2ba62b982b515c3 0x154a575c1830565 0x2bbe2b88aed8762))) (q (q (w 0x752578c1f70ae1 0x26ca0eac20d00e2 0x31a579c5490a8e 0xf9c3734af580ba) (w 0xf6c3734af78f06 0x8b43c14af98f06 0x2bf60a4826695f7 0x21fe211887f1559)) (q (w 0x1b9a57fc0ab0dcd 0x1d444324b018152 0x2c1613c85849607 0x2c1e26284c71365) (w 0x1dca584c14b04cd 0x2c2e03986e707ae 0x2772586c59d12f1 0x78c2c14b0f87ce)))) (q (q (q (w 0xb4a588c27b0552 0x1c9a589c4430882 0x2c563bd8007000a 0x2c5e221827f0e0d) (w 0x2c661d883a70a61 0x295a4bec3af12f9 0xb241ff4a57874e 0x69452f43fb87f6)) (q (w 0x2c6e0e7826287ff 0x2c5258ec2910569 0x14ca58fc2930522 0x15fa590c1c70aa2) (w 0x1a644f44b238ab6 0xa241438b148d33 0x2c9e0018078964b 0x27c05081670065))) (q (q (w 0x2cae0c981729653 0x25b2596c4ff0efd 0x2cbe13c88ff1292 0x148a53aca750add) (w 0x2b9c4d04b318376 0x13b42894ae79332 0x2cd602d80ca9667 0x5d259bc8c302e5)) (q (w 0x4d442845d98bb2 0x864458485192f2 0x22ce45982ac9163 0x14ec29881ed03a1) (w 0x2cee27b85809673 0x229c01d807312bd 0x2cfe1c5853a967b 0xe2c29881ed0a75)))))) (q (q (q (q (q (w 0x7b40e8853a83db 0x65c06741ed8716 0x2d0e0a38ad29683 0x2d160ce8b0d1559) (w 0x1cda459c2191165 0x2d43784b4780e6 0x255e4ab87769693 0x22c25a5c0b11049)) (q (w 0x63c058893d1296 0x9c01286d112ee 0x24fc379895f006e 0x247c453807700e6) (w 0x74a458cb3d0ebe 0x2d361328267050e 0x5d407784ff0fbd 0x2d3e59e875f104e))) (q (q (w 0x121c275835d1665 0xcf424c4b5189fe 0x2d3c3398b5096a7 0x2d464538977169f) (w 0x24ce0b9893304a9 0x1d7c5a889cb026a 0x25dc49e894b167a 0x20125a8c269114e)) (q (w 0x1cc4af8037167a 0x23541004b55914e 0x4d40b985d31112 0x252c59e875f1396) (w 0x1e345aa8b51127a 0xdc3688977169a 0x1cc4af8027004a 0x1e844538077127e)))) (q (q (q (w 0x2d545a7891f1162 0x25dc49f80370da2 0x1cc4af8025004e 0x114c48f88a700ee) (w 0x22c603986e2914f 0xb4a46ac2d50955 0x64c363491f85c6 0x24fe0dd8524927b)) (q (w 0x14524a5c8f50fe9 0xf2c2b7495f8b16 0x2cf634185249397 0x7fa5a7c8c302e1) (w 0x6443564b518376 0xb0424689228d5b 0x106c19e84ea8583 0xe5420f4b558632))) (q (q (w 0x2d66038887496af 0x107c1ca83a90835 0x9540728ac096b7 0x2b0646185a102e2) (w 0x1f7a5aecb350419 0x45449c4b5f81de 0x83408080d901ae 0x6c413a82549273)) (q (w 0x4600888a696c3 0x2d8e09a847b09b1 0x16025b2c53f0fad 0xd7428a4b6789de) (w 0x2dae2ea817696d3 0x133c06c8a2103a1 0x14cc298805f060a 0x27c15c829c96db))))) (q (q (q (q (w 0x2dc607788c096df 0xd0619e834116dd 0x1b425afcb5f0eed 0xcd45b74b7386ba) (w 0x1bc1a084eb0662 0x48406b856d04ca 0x17c26780d903a2 0x2c6418282d30a66)) (q (w 0x1c4a19ac4970a62 0x2db419a434184fe 0x25f44e88990866b 0xfdc1f886a5136e) (w 0x8124e8cb19114e 0x1f0c07782dd117a 0x264245ec77b0fd2 0x140435c88bd15b6))) (q (q (w 0x27441e581af07ee 0x1ae6298838b0a66 0xeec31c88810699 0xd2245ec3cb05ba) (w 0xd640ff85eb1102 0x1dcc3ad87bf01de 0x1a3245ec20f117a 0x1f7c3be86f90b3e)) (q (w 0x140445e859f8f8a 0x83c1b981af0616 0x258e4b181da917b 0x22044b18a310eed) (w 0xeec31e86390bde 0x106a31ec3cb05ba 0x17b443d84650842 0x1dcc3df896306b2)))) (q (q (q (w 0x22f4280859f0c7a 0xdcc0d7838b0d72 0x15c44e8820f0796 0xcd62998531066a) (w 0x7a4408823f0d81 0xcd41e186a48b3f 0xcd627f8b190a62 0x9022f6c3590691)) (q (w 0x13f424b81e90b3e 0x15cc4eb856f00be 0xcd62998531066a 0x9c42cfc9610b0d) (w 0x1fc4002861a8c7b 0x1e4400288948d73 0x171423f48bd800e 0x14003889292c3))) (q (q (w 0x27b42aa49d18f4a 0xec06a45558a66 0x2c6601d889293af 0x2db63d382dd0f39) (w 0x14ca5b7c3a90725 0xc4452a4b75812e 0x1c7c1f386de96ef 0x1f641f386f096f3)) (q (w 0x2df6275850496f7 0x2d025bfc8d70691 0x196c0714b418c2e 0xc441a24b818b2e) (w 0x2e1618883489707 0x110c239833b0149 0xe401d8008814b 0x2e264818524970f)))))))) (q (q (q (q (q (q (q (w 0x1c425c5c14104c9 0x1b6a5c6c4230862 0x941324b8f8a7e 0x2e4e43b844a9723) (w 0x12d41734b9588e2 0x7a412f4b978792 0x2e6e59a82629733 0x1df2415c82b154d)) (q (w 0x3740d44b9d88f6 0x2d5424c84ea973f 0x2e6a5aac027004a 0x9c4bb4b9b9722) (w 0x2e8e05386c49743 0x27925d2c2870569 0x99a186c313061a 0xcfc0194ba78196))) (q (q (w 0x11d2019c09d0142 0x14f45384ba98796 0x2eae02e890494e3 0xb242254bad8006) (w 0x2e3447d4baf858e 0x2ec65d7873291f7 0xae25d9c36d1451 0x10845274bb5847e)) (q (w 0x2ee61a78ba8976f 0x2eee1b4836b05a5 0x15c42b983050235 0xb2408d8576977b) (w 0x154e5de85530762 0x43c0f0832905e5 0x16042bf850f02ae 0xd3c23a42f38a22)))) (q (q (q (w 0xdbc1638370977f 0xdc625e851086df 0x189a5e0c52b090d 0x149a313c4570622) (w 0xc442084bc38d0a 0x29fe29e8a7e978b 0x1342531c4ef14c5 0x4962b68125060a)) (q (w 0x181c268c82702e5 0x13422b6c135054e 0x4d426c44d1826a 0x2f262eb8174978f) (w 0xa625e5c4cb05a5 0x83214bc29701ba 0x86453242998472 0x20f435a4bcd816a))) (q (q (w 0xf6c374483d88f6 0xf6c3234bcf8f32 0x8e42bb4bd18dc6 0x2f560638b5c97a7) (w 0x1f92429c3d510a5 0x2f5e42986ff07ae 0xae2423c8470f7d 0xc045644bd9846e)) (q (w 0x2b2623a887708e2 0x2f6e16482cd06d9 0x266653a899908de 0x2f765eb88470f95) (w 0x105a5efc6730a1d 0xaca18dc4390636 0xbf41734be182f6 0xf5c37d4be38792))))) (q (q (q (q (w 0xf5c3f14be58fc2 0x7dc5f04be78dfa 0x2fa600280c697c3 0x194a5f5c17b0419) (w 0x2fb63f68005000e 0x2f725f7c23f047a 0x23ea5f8c3cb0aee 0x17325f9c4210832)) (q (w 0x173624782bb05ae 0x2fd60d281a71629 0x11d25fbc43b10e5 0x2eec0d44bf9931a) (w 0x2ff61f7897c97f7 0x1dec22c84f30ee6 0xf0c52b4bff914e 0x46e24b811a94af))) (q (q (w 0x211a5acc07716b1 0x1c4585484790a6 0x1b0600386c090a7 0x19c2553c455154d) (w 0x1144515467188ae 0x1aae17f86aa9457 0xb02585c8a703b5 0x23b452442c1818a)) (q (w 0x1a2624986889493 0x2b22477c45711dd 0x23d45de4ac9892e 0x173616e85cc977b) (w 0x2af22cdc0e10b35 0x12444d94abd88b2 0x21fe227887e9367 0x2bca583c48f160d)))) (q (q (q (w 0x11443464af38922 0x17b622985ec88a3 0x2d0a346c4531225 0x114c55849138006) (w 0x1d2622b87489563 0x22f25a1c2870aad 0x155c29948bd8f22 0x9fc483455793da)) (q (w 0xa4403580329803 0x108420c40338006 0x300e281875280d7 0x129a602c5010ea5) (w 0xd6c35e4c0788f6 0x302e16e84a89813 0x29ba606c32f063d 0x2ef2607c2370466))) (q (q (w 0x1c40644c1181fa 0x305621086b29827 0x132260bc20f1539 0x12dc29946018c02) (w 0x306e08a81d49833 0x2faa60ec2791285 0x12f44004beb838a 0x12f43ff4c1f8ff2)) (q (w 0x1c30c4c218fee 0x6840cf8c23800a 0x1fa43d38233184b 0x140038646984f) (w 0x8cc11c8c298fea 0x1efa615c11d033e 0x1612616c7cd154e 0x30c62c18c2f95e6)))))) (q (q (q (q (q (w 0x1372619c53f0f91 0xa1c1314c358622 0x30e60e58554986f 0x30ee2ab80fb0909) (w 0x2632290c3790a41 0x12f45b44c3d8886 0x31061b289b2987f 0x1952621c283019d)) (q (w 0x1fc2622c759022a 0x1ae2623c7f50a7e 0x1400386470a7e 0x1c0664c49988e) (w 0x1b02625c495000a 0x1c0634c4d8386 0x1c8e0cf8722989f 0x1f62628c35d0db5))) (q (q (w 0xaca629c71f0856 0x5e614388f302f2 0x1e0a479c1550275 0x2be43b94c558a7e) (w 0x315e23d84e095f3 0x14c262cc4bd0ac5 0xc7420f4c5b8716 0x25b42c5897898bb)) (q (w 0x9941478c4c8b17 0xa344784c5f84ce 0x31860ae82b691e3 0x25e2631c9b50c39) (w 0xf6c5534c6586ba 0xc0417f857698cf 0x31ae1ae858a98d3 0x2102636c37300d5)))) (q (q (q (w 0x28344a14c6f87b6 0x103c538858298e3 0x20bc32286a114e3 0x2bbc5e94c7390b2) (w 0x31d63508c3095df 0x2bb62b88aed0aed 0x26ca63bc23f099a 0x31e62c185850a8a)) (q (w 0x211611083db1089 0x27d263dc1bb0401 0xa44bb4a3f947e 0x31fe23a88a698fb) (w 0x241a640c3f108e9 0x14fc056827f126e 0x1b9c00886ff0dd6 0x1b7c21080771332))) (q (q (w 0x2eec35d83010876 0xb4c17c88030dfa 0x1bdc21c898d086e 0x11643778741114e) (w 0x1d0421c898d18fe 0x116437788a70dee 0x320e03886e29333 0x20bc46686070cf9)) (q (w 0x22941534c85940a 0x1400386e2990f 0x1c0644c898dee 0x8dc62585569917) (w 0x230c42e4c8d8472 0x198625d8660991f 0x1ba2648c3110f99 0x2c3e453878d161e))))) (q (q (q (q (w 0x324e00280070e75 0x325605780ab0d75 0x225c2cb850efd 0xf9c2324c97800a) (w 0x324e3ee8c929933 0x1bea611c7e91845 0x1ae264dc7ff0442 0x175c1a446b9800e)) (q (w 0x2d3c2c345d782e6 0x1e0c07787fa969f 0xbf41828802993b 0xbe417f880285fb) (w 0x200c2578be2993f 0xbf4169898313a6 0xe2c20c898512ee 0x129c29e881485fb))) (q (q (w 0x222432f856310c6 0x6441554815903a 0x32860f180ce90c7 0x24fa572c4cd15c9) (w 0x177c345493f86f2 0x6fe0ef81bf0a9a 0x15ba2efc53d1485 0x1fda521c49b092e)) (q (w 0xd2c1a482dd0622 0x329607787f69947 0x2192653c8650f51 0x13bc5e34a17942e) (w 0x299610d8a649953 0x2152655c1a3056d 0x14d2656c2890282 0x25643564caf8396)))) (q (q (q (w 0x69415b49598432 0x32ce1ae8a769963 0xe022fec5fd0821 0x185a1c0c53f0a92) (w 0x9ec4c54cb5885a 0x144427d83809317 0x183440e88f7105a 0x20a21c0c4bd0c16)) (q (w 0x26d4345482986be 0x2b2e5658834996f 0x32e6217842d0c39 0x32de0f18cb70a99) (w 0x2e0265ac42f1969 0x187265dc53f0a92 0x23241544cbd898a 0x2c8e5918464997f))) (q (q (w 0x8542cb4cc1996a 0x2f744194cc3843e 0x14442ae8580998b 0x12f407784a68abb) (w 0x1f246198b30998f 0x332625e87c49663 0x11a2665c9190f7d 0x143a666c5130afa)) (q (w 0x19b426c4ccf95e6 0x334e211846899a3 0x1c3a66accc30c39 0x9a4145896d0862) (w 0x185c65a8abe99af 0x19cc287882906c6 0x13146604abf8d42 0x2afe3508abf0a1a))))))) (q (q (q (q (q (q (w 0x107a660c28b1735 0x13a61c8853909d2 0x33662778cd10d69 0x11c466dc4411775) (w 0x2da266fc47519bb 0x2c43774ce1833a 0xe4672c6cd19c7 0x2d9e29e8b6699cf)) (q (w 0xaa43048b75119a 0x1f1c3c4879d04e2 0x2a43774ce98a02 0x33a2676c70f19d7) (w 0x1dcc496879d19ce 0x27b41c94ce98f3a 0x22bc63d49ed8a76 0x1f2413882a90c0e))) (q (q (w 0xd6c41a4cef8ee6 0x1c3c679c43119e3 0x1e744968cee99eb 0x1e7467387890ee6) (w 0x33be072820499cf 0x1042673cce919cd 0x29c2674c58509aa 0x170a538c8cd0c82)) (q (w 0x2d9c3e34cf78526 0x33a5b3c50116ea 0x2ed467b4cf9996a 0x333267dc2b7135a) (w 0x21641b388f710f6 0x333645387bf0d6a 0x20da67bc29119ed 0x33f63df88a717ba)))) (q (q (q (w 0x2d9e0088a0d16cd 0x18945b44cff99ce 0x340e01989d69a03 0x1e2467f82790e1e) (w 0x6840cf85c30346 0x8f42b94cff99ce 0xd9c6694d058aa2 0x229c67987be99a7)) (q (w 0x341e11e8b1c99e7 0x33cc1b3870f19fa 0x340c2e14cfd8f7e 0x150c1758c789a07) (w 0x28442c182d3043a 0x21cc2108439086e 0x17dc41789c10d42 0x6ec39887c30f5e))) (q (q (w 0x340c008870f04f2 0x68c36686ef19fa 0x339c0d0819f0b86 0x1e243b98cff0f92) (w 0xadc1348b669383 0x31e64e08ce716cf 0x83c67ec0111421 0x31e43e481bb0572)) (q (w 0x270467387890ee6 0x29c681870e9383 0x68c0cf86cd0dde 0x27064e08ce70342) (w 0x33f25b3cce716ce 0x83c5b387c90376 0x1e243b989c10572 0x2eec23a49c199ce))))) (q (q (q (q (w 0xd9c5a287c696cf 0x16c03c4c798a02 0x2cc37749c19382 0x58c04e4ce78d9a) (w 0x318e1af8c6299fb 0x163a67fc24f1421 0x229c6624d038b92 0x34260dd85f6998b)) (q (w 0x2192685c1911551 0x38c5e34d0d8322 0x13443034d0f89ee 0x9c464344d190ca) (w 0x236c0c8892d01de 0x24b42684d118ee6 0x1e7468887c70322 0x1e244e0875b0ee6))) (q (q (w 0x5be48d816e89a3 0x198e5e386630b01 0x129a48dc4391321 0x39c04c4d1188fe) (w 0x344e095813301da 0x6242778abf019d 0x1f043d784ff0f8e 0x1f143df88a70e62)) (q (w 0x5cc0bb80ef01ce 0xf8c2324abf96c2 0x21ec4178abe9a2b 0x230c502888f10b2) (w 0x81255fc8a70b0e 0x13fc3e28d1781de 0x161c2f782531a33 0x346e09a87c7114e)))) (q (q (q (w 0xae468ec20f0405 0x344c68fc1750306 0x1f043d785f71a43 0x161c2f788c30e62) (w 0x3bc46d4d23914e 0xadc0c188db82ea 0x230c3b98d2304d2 0x1f1c45384d10b0e)) (q (w 0x27043ad8789026a 0x1dcc55f8d1b1a47 0x1f2c3c489c10eb6 0x13fc4a087c4957f) (w 0x346e2c388c30ee6 0x346c3e384ef0cc5 0x19ac4478255035e 0x5ca331ca05119a))) (q (q (w 0x9a415b8d1b8306 0x198e2c388c30cc6 0x4d41298d190f8d 0x161c2f787730cc6) (w 0x346c67d4663914e 0x223c12c82790e1e 0x33ee2c388c3140a 0x229c3c486631a46)) (q (w 0x27043ad84d1157e 0x348e5d680788cc7 0x167a692c4230b05 0x28b42c3459f826a) (w 0x1f1c27f87c501de 0x229c3e481bb0b3e 0x1b340598ccc945b 0x8fc2e186ef034a)))))) (q (q (q (q (q (w 0xadc15a8183047a 0x2afc3318a2d04d2 0x1d6c3b987890f7e 0x2502331c4d11382) (w 0x13fc68c87c504a6 0x343a4a0c5ef1186 0x39c2ca80990cb6 0x167c0bb80ef01da)) (q (w 0x230c4a087c7026a 0x1ebc50285870cd6 0x23428b87310f82 0x16563de80110116) (w 0x1a7c0bb80ed0b11 0x1f1c27a8547026a 0x230c4a085850b06 0x1ebc5028587119a))) (q (q (w 0xbac00887310f82 0x1c3c16980850106 0x108421c843b086e 0x1f2c3e1859510e6) (w 0x223c6908258810b 0x1cc404285f7140a 0x230c2f787af0f82 0x1d6c26886630b0e)) (q (w 0x2163c487731382 0x2bca27ac20f0401 0x91c4884595831a 0x134400880849283) (w 0x944127816e810b 0x17bc008858682df 0x169c0b8824d03fe 0x1d6c27f87c501de)))) (q (q (q (w 0x60c3b987cb0cf2 0x161a127c269056e 0x1f1c0088a2d991e 0x9a415b8183049e) (w 0x1d6c2688789010a 0x17bc68f40859382 0x1ad42c388a3049f 0x26255fc0ef0022)) (q (w 0x167c33684db003a 0x5cc35a84ef0312 0x3b439887c10f5e 0x4d42ea892901ce) (w 0x2afc3e284ff0f8e 0x13fc3e3813519f6 0x11d22eacabf0f8a 0x442ea4abf9322))) (q (q (w 0x228c46d87c68bab 0x60c00886b5145a 0x17562ea8269056e 0xda4366819312f1) (w 0x11c42398991069e 0x23dc350896d0842 0x1d6c3e185fb0bea 0x11d422189908bf7)) (q (w 0x175404248db88e6 0x1e244e0875b0ee6 0x93c2c3408589a2 0x175600880ef049f) (w 0x174e2e988890409 0x1f240dd80ef0baa 0x184c1bf45d58ee6 0x19642058053073a))))) (q (q (q (q (w 0x233423e85251286 0x347c2f3890f0d06 0x6ec127892911a6 0xae2029cc330f92) (w 0x17e40c1888909ea 0x1ef2127c2551266 0x20c045870f17ee 0x11f4493437f8f86)) (q (w 0x164c2c78659042a 0x4cc095837f0b12 0x1cc43e087af049e 0x19e42b2424f8376) (w 0x250c21084710796 0x17e42fa881d0d42 0x1f24127895b06ff 0x4d41bf8254849f))) (q (q (w 0x174c029437f8376 0x93a029c7c90376 0xdfc02980ed01ce 0x30cc3b987c90baa) (w 0x1a3c62c40538f96 0x93e0778b51115e 0x11f432d84c70b2d 0x96c5988563026a)) (q (w 0x22bc44786830d1e 0x1f045a8816f0bce 0x9d413b81bb0e62 0x19e415b8183049e) (w 0x5be3e48c3304d2 0x17ac23e88a310b9 0x165c32d8201124e 0x60c127816f01ce)))) (q (q (q (w 0x9dc13a8679056e 0x1f2c619805304d2 0x1f240dd87310f82 0x2142ea40538ee6) (w 0x270426887890eb6 0x17ec12a416f9326 0x1f240dd816f026a 0x198c04280530ee6)) (q (w 0x1e244e0875b09a2 0x264c0088a7682df 0x236c1a788d901de 0xad43878183041e) (w 0x5bc1348279056e 0x1344331808500a6 0x1d6c3b987890f86 0x64415340539382))) (q (q (w 0x5be0c88170810b 0x33c23e85410a45 0x17c0e8424f8cb2 0xdfe0c182b684b7) (w 0x2da2205c2f50991 0x120425c44d18ce6 0x12ec4e544f589fe 0x174e09a82548a83)) (q (w 0x1b322eacd0b0eb5 0x1efc63c85e78072 0x1e2445385d50f12 0x33622f5c7bf1232) (w 0x17ac3ce45f988f6 0x17ee23d85268bd7 0x213a309c1911035 0x181c49a4663897a)))))))))) (q (q (q (w 0x1e743c48271105e 0x7ac0f7820c8cf3 0x22be188895c909f 0x1f2a2cec59d06e1) (w 0x9c442146798cf2 0x16762ce8aac9087 0x13bc2ce819d0bcd 0x140c28087c50f8e)) (q (w 0xe022cec7890f3a 0x5d427080e91752 0x12f4530834f0686 0x209c40984ff0f8a) (w 0x2ab409a86070f8e 0x16743ad81911086 0x1cc43e087cb0cf2 0xd0e3ce85eb0f12))) (w 0x29a446d899119b9 0x2aa40ce86cd0703 0xc442778a550e1e 0x16763e185010f8e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073931),(3,1026919682631073939),(4,80274013634576),(8,1581151),(10,954875282531164297),(12,1094498417932353582),(25,7121258458552978268304),(41,117660227911766),(42,916177787583101432530488442964),(48,114912656949387),(50,869296994879168658),(53,14698561629),(66,1441187618913452079),(75,1859759),(76,16616688732438838669006218255830958086),(82,1013422628717961364),(94,9799024675),(99,11208376458),(100,11476811914),(101,12013682826),(102,15234908298),(103,14905419600110310195234),(104,11342594186),(105,11611029642),(106,12147900554),(113,194621209362531),(122,10846928735012546469894),(123,10847144912192706764806),(127,8560329705973257543854),(128,126455515512999),(129,12885680192),(139,9187568545176003158217),(140,133605428519127),(141,128108541313191),(146,15638143161),(155,2170465435547780508135207559380998),(157,2028384577127457100133599765872650),(158,2150183021712667094620374800023562),(166,837765199746654346),(167,1053937981860438154),(183,1360122824748253222),(188,58337570707452373950128295),(213,105564995960976),(214,118210386018368),(223,36272091640008663909163026),(224,11289920815357093109778),(232,837769598330101906),(233,1089971177462849682),(234,8929061902373466046630),(235,1089973376620322962),(237,11677712430),(243,127243722429311588778786836),(246,73450582456316567458594962),(250,120960507420812),(289,136352328261814),(291,136351858475181),(295,549957784193497929607120731413282958934050),(301,950361788171845811),(331,105565801365660),(332,1121502422369714342),(352,29922832695026112912244742),(354,14794739153262386675778),(371,1035946675981140168),(377,517290344560659511102323449399971143950370),(381,14564376775),(382,1094502817858281687),(390,247615514129579596624601300998),(395,12175328519691929477130),(397,1013430326776144011),(402,1630361895557636173),(409,1121530462130938039),(410,9187577560622870315190),(416,1008892084880941117),(417,9150548936445794107424),(439,15034097808),(440,1657391190574424112),(443,1053963273782263946),(447,12953550897),(448,1121521666641600657),(449,12470512453668838203410),(459,1121530462735106249),(470,990907927035551884),(483,14765744267),(509,136354476007638),(511,106114483200145),(517,13282196222757367849000),(542,1026941125121343645),(543,940939013525358918276846411805),(547,123160135155868),(548,12986944728738331623441),(552,1540284404713799705),(574,194620672491619),(575,194621209395299),(576,16242262243),(578,15705358563),(579,16242229475),(580,136355885326525),(588,15906472108),(600,1013422079767593006),(609,13208413748962376736809),(612,13282196222757367775272),(615,128108541313192),(616,226506375036945),(623,136355885498580),(624,1612355193965133894),(628,73753441172578523401248915),(633,119858982019126),(634,1089998668676251814),(638,837771247731761298),(652,1121529912375042229),(656,13651113095330339184727),(672,136905573081177),(678,13724918087124272185396),(681,75264561531095612518727847),(682,1117026313418776754),(683,1117026313418735794),(686,114861530212022954393804848),(694,32341164021669329658839087),(707,3539038),(708,14351864145614343323654),(709,481935743032721456),(710,14647012050793696149510),(711,14315123789751604543522),(712,2312442300355490579888528234397714),(713,14942159955973048975366),(714,299616854609000257957973581858),(715,15089887040847405711394),(716,128657222615135),(717,1094480825008169104),(718,41376785440857558957125041272832614432),(719,3948026603128125538351),(720,3547451),(721,58827831894033),(722,3252489),(723,166579770155046),(724,3481873),(725,3514641),(726,3547409),(728,1116994424628740273),(729,3514649),(730,3547417),(733,3318049),(734,14647165183078376472610),(735,614054529363309102598229131288),(736,126034796609696959604080660),(737,963869287847886934),(738,3187043),(739,869297544769192109),(740,3186983),(741,522480785271013458),(742,36271648796553706417479720),(743,12953518253),(745,11585037196439035723823),(746,64683951239705960106123296),(747,3468348214512737181738),(748,468418344933253158),(749,282280554095039643588122443794),(751,136901546647641),(752,14647165200672710262850),(753,3285347),(754,1116998823077920948),(756,136354072559711),(757,1008923977161588822),(758,22415155274),(759,3547447),(760,64684652643872754857623598),(761,3350841),(762,3383611),(763,423371354281492506),(764,517972787932676138),(765,13651108587333000773682),(766,232760536037143348928926007322),(767,95667175825457),(768,2434149150677748454006948261855266),(769,3350845),(770,9799024741),(776,3547457),(777,423374103127646240),(778,2028456387322249135360833805762570),(779,14942313105852063088706),(780,126453636218982),(781,133050705985650),(782,15052993570294320398402),(784,227055460024390),(785,423371354281426970),(786,3022942),(787,7181394000),(788,3514703),(790,3187027),(792,85771705991196),(793,3023191),(795,1094498968963268755),(797,3514711),(798,423374103060561962),(799,3948026620722459328572),(800,3416411),(802,3514715),(803,136349240868984),(808,73148646153823890047664332),(809,128652659474538),(810,1094477526137757862),(811,911191878703055571515830378599),(814,423374103127719968),(815,3449191),(816,136901546647657),(817,544992186069549104),(820,3383659),(821,3416427),(822,3481963),(824,12322906983029065572432),(829,12952510513),(830,63144820470468388544544095762658066466),(831,2434178864865468816020628893401122),(832,9150454357554816778396),(833,3416435),(834,3449203),(836,297140974714950986839901093940),(838,193520556802080),(841,299612622926008835875686055961),(842,1414180314733232157),(844,13356541721272637874250),(846,102266997989522),(847,14315123807345938333762),(849,1121523315305275561),(850,9003105606939157643476),(853,1089990971021205705),(854,11806208971389616259097),(855,123709555384477),(856,58830181072956),(857,15101296721),(858,3473502),(859,12654903335411828588624),(860,8929251051358054056050),(864,1026919683100868776),(881,9799024664),(897,15101198429),(912,12618563858738187001926),(913,869297544769167533),(915,100065357152310),(917,1121529363693240532),(919,136904768684149),(921,15101296841),(923,119856566452314),(925,123155101335648),(927,544992186069614648),(928,14630510616),(930,119858445148206),(932,58830046847058),(934,1053958323832209555),(936,2629726),(938,1121530462131069129),(940,73450729886136926427529384),(944,1121530463204868153),(1025,1094495120471548102),(1026,1008901983707070513),(1027,105564794388529),(1028,8486515702034347999432),(1029,196819561537603),(1030,196819561537571),(1031,125359158403281),(1032,129205569806509),(1034,8539496118570289373311757392994342),(1035,1117019166458323040),(1036,1117019166458298457),(1037,423374103127654432),(1038,3449209),(1039,36574286084320138514333728),(1040,66801195268999683409158331),(1041,207264921813040),(1042,1441187618644819985),(1043,3383599),(1044,202317119627341),(1045,284755528955165385041084342304),(1046,1693419988130259032),(1047,3383390),(1048,53332622934048),(1049,544999332895195192),(1050,436900847076114464),(1051,436900846807679008),(1052,1035907085978312785),(1053,3481959),(1054,4243233078744483151910),(1055,544992735825428536),(1056,544999333499224152),(1057,2398342468351690096672),(1058,4464580488031405129753),(1059,123159664599129),(1060,1026940026280878283),(1061,3023183),(1062,24696913997),(1063,103916131229862),(1064,481929144553570351),(1065,80820614930486),(1066,1094478076094898346),(1067,1441187618644942880),(1068,3506270),(1069,12986944728738331566097),(1070,1360145915297792047),(1071,13577348622738778431536),(1072,133603213598858),(1073,1441187618913378336),(1074,1441187618846343216),(1075,3579064714900986708000),(1076,1711434386102509621),(1077,1657391190573965353),(1078,4464594007628595003440),(1079,12550815805),(1080,247615514018863101733507317766),(1081,125359426863323),(1082,117657543196758),(1083,15101264077),(1084,136903694680169),(1085,3514721),(1086,2892097),(1087,29319808793399880902377504),(1088,3481935),(1089,208923651702844),(1090,56631157776464),(1091,11437247068317392617499),(1092,3449143),(1093,3121473),(1094,3383643),(1095,3416379),(1096,3121499),(1097,105562915291200),(1098,102264380407866),(1099,851282596235452572),(1100,869296995013394588),(1101,2028448957264014187371642338213922),(1102,3440734),(1103,15906513089),(1104,14631485535),(1105,3481903),(1106,176474837868582),(1107,1835103),(1108,166583260119100),(1109,15369126026),(1110,954875284611547274),(1111,13355929156955450859567),(1112,14429536280),(1113,2398324453952576552985),(1114,1414228693312036890),(1115,3449175),(1116,3088727),(1117,12953518129),(1118,837768498281513018),(1119,1504258906699464711),(1120,51680268116006),(1121,3547439),(1122,8597052034243683008656),(1123,106115489980589),(1124,9150548936445525671993),(1125,2892119),(1126,3416445),(1127,16309330098),(1128,1589806406616612896),(1130,1612398074918617126),(1131,3383631),(1133,1121521666642018461),(1134,8486484121853924925523),(1135,8929260079443331440723),(1136,423374102322216989),(1137,8486340029205837258813),(1138,1121523865060548665),(1139,1612355193964904486),(1140,1121502422705299632),(1141,8634085096041432768608),(1142,16309330130),(1143,517970588104065111),(1144,842273747780321437),(1145,2028392006581302911773276692037642),(1146,16711983288),(1147,3481969),(1148,1040450275608510665),(1149,123159933321309),(1150,15906513068),(1151,11585037195888474431514),(1152,11806208971939372072977),(1153,3383667),(1154,128657559011466),(1155,4280058992004488953888),(1156,8486484158686758821927),(1157,176479401639996),(1158,3121515),(1160,851282596570955932),(1161,1089973926376104075),(1162,9187514500331140169928),(1163,12550873269),(1165,9187505493132288155865),(1166,8966171564952266326154),(1167,8523422700980582056135),(1168,15827743316089871466576),(1169,2028404384168011861222355525255174),(1170,13872496542762679066649),(1172,1360145915297783846),(1173,1008872843427455033),(1174,963817603619823671),(1175,1666398390298755122),(1176,13651135613327402033207),(1179,136343804387383),(1180,569510755605088890679926833308),(1181,9150422825756194070571),(1182,837748699420827695),(1183,111829918476942290041921591),(1184,9150436343156508639388),(1185,1711434386572542012),(1186,981851245260513335),(1187,13208332681418425950255),(1188,3121467),(1189,15369437304),(1190,8634112159971199967296),(1191,11806461178466844147744),(1192,1657381843986931729),(1193,1693419987257720888),(1194,1666466560019808306),(1195,1008906378532102201),(1196,2398324455052692160537),(1199,209463945068592),(1200,213862662881379),(1201,93698170950993854387904562),(1202,53332421574688),(1203,1053945129088696458),(1204,8006823787225169404044),(1205,1121521666105204940),(1206,208914390679612),(1207,1914089222441615402),(1208,12550750259),(1209,9150449786876590481433),(1210,1121521666642108633),(1211,133605361377482),(1212,202317320814640),(1213,136903694032953),(1214,8412728729038447386824),(1215,1058469622188753101),(1216,864776894657568827),(1217,1026942225639629000),(1218,14698561741),(1219,1013430877136011359),(1220,136354543091917),(1221,15089887047995372142626),(1222,1026944424662982860),(1223,199018785882154),(1224,1121521666642092236),(1226,1090000867967975594),(1227,1026942225236975816),(1228,14831837208),(1229,1026944424931451080),(1230,13872496542762007986201),(1231,13872496542212252172313),(1232,9187577553475574890696),(1233,1121515066820534441),(1234,117657408626704),(1235,119856566452319),(1236,119861196963935),(1237,15369715807),(1238,12953493680),(1239,106115020210320),(1240,8670992152169519997106),(1241,32946327961798488759795746),(1242,15089887047994768236578),(1243,15369683039),(1244,117657543196767),(1245,136902151209143),(1246,133603213631658),(1247,106115490046121),(1249,106115422855338),(1250,990908480281485469),(1251,8485795039221945589799),(1252,1103487474507022492),(1254,423388948615282714),(1255,3023201),(1256,864790096045736000),(1257,133605831188693),(1258,133605831172309),(1259,12148138130),(1260,123709823754385),(1261,544998783139381304),(1262,436900847076180000),(1263,3468402267056396263453),(1264,120960977576075),(1265,84629271881429189285584913),(1266,2028466291749516060052333485178886),(1267,1441187618644819997),(1268,199018786078794),(1269,990898033444233364),(1270,8966135553199758000274),(1271,7674746351356946292876),(1272,8929264583050610270409),(1273,1657391190574112809),(1274,1099011914909311159),(1275,1504258906699522128),(1276,1657384043413250121),(1277,202317388120161),(1278,1094503914618151051),(1279,106389936675054052161355801),(1280,106115221495953),(1281,126455716888743),(1282,3407966),(1283,436900846807285789),(1284,1040456322989613266),(1285,129207382007947),(1286,3121246),(1287,63778922938460),(1288,51680805052466),(1289,32644576221327636767703069),(1290,123709554401361),(1291,32644391623271515362361392),(1292,423370803921633306),(1293,544987235649732633),(1294,63140763971218915807341201539184787522),(1295,486440442977017885),(1296,1094503914618118315),(1297,3579091739248066830361),(1298,1121529913046376658),(1299,1585320401457348696),(1300,15101239504),(1301,1585320400987529296),(1302,481936841134964783),(1303,202317388062768),(1304,183624952168518),(1305,436900847076180048),(1306,869295345343209638),(1307,75264635318071910108684488),(1308,1121520017039089872),(1309,8486331036855090659496),(1310,208922041221180),(1311,8966135536155247419570),(1312,133605361270931),(1313,16711983320),(1314,133603213525139),(1315,106115422896285),(1316,1117026313418997970),(1317,106389936675054051826204704),(1318,940909693975689232971572412476),(1319,15101296729),(1320,4464580491881910558745),(1321,1540287703718494295),(1322,3984920108318981578781),(1323,14631510227),(1324,1026944424595849416),(1325,120956816359563),(1326,123709823836371),(1327,106114684657821),(1329,58830852178000),(1330,4464535439940503601184),(1331,133597307232307),(1332,123708816728209),(1333,136905572950073),(1334,128654538801323),(1335,810743601982406702),(1336,1032515441575013017177448480794),(1337,145657470096019569166547312004427082432546),(1338,9187568547375831818456),(1339,58830180974640),(1340,9187573047126564462797),(1341,133605361377485),(1342,13355924648406880313355),(1343,134696483389500),(1344,133605428519059),(1345,1855549574715605080),(1346,9187568538578664751284),(1347,15200986377992186560592),(1348,1666466560019677234),(1349,133603280773303),(1350,869295894830579856),(1351,1441218405574598697),(1352,2028466291749552949036331521163270),(1353,247615514129584100224161562642),(1354,1666466560019808338),(1355,1441187618846343200),(1356,36573585135079580034859040),(1357,120960977674453),(1358,12953518141),(1359,14905509701243808317480),(1360,202317321011280),(1361,31435650401717404901310481),(1362,14020647011079904788537),(1363,1540294300586934359),(1364,423374103060545568),(1365,3837283091039662768160),(1366,1441187618846277664),(1367,118761684885575),(1368,6510313560),(1369,202317321011297),(1370,13873608934620693921833),(1371,208914994782300),(1372,1711434386572664924),(1373,74962366992199753001500882),(1374,188022394642439),(1375,1121521666642018508),(1376,1072111691360620170398830813226),(1377,1062978719843696715),(1378,14021182884461054394413),(1379,68915893012521213693763723),(1380,134705812611288),(1381,114851531955129017784737824),(1382,136355885252797),(1383,1089975025887764626),(1384,8929066404873313271954),(1385,1089973926376063122),(1386,133603213525130),(1387,129205234262155),(1388,1855518784363036704),(1389,129207717552333),(1390,123709756735701),(1391,15101141085),(1392,134706416558269),(1393,1121529911972421813),(1394,1121523315305357481),(1395,75264561531095614666473672),(1396,9187568541327712329912),(1397,106115490054193),(1398,1121529363692978356),(1399,75264561540083570320007348),(1400,1121523863249158325),(1401,36574323072387726801436706),(1402,14161338506),(1403,1116992769656299574),(1404,1117010367546597430),(1405,9150404751430072582169),(1406,129205167079599),(1407,819708462119526429),(1408,819690869933482013),(1409,423374103060611120),(1410,1711427238203187229),(1411,36574027906474746008993826),(1412,129205167079563),(1413,15033810990),(1414,176478797561904),(1415,8264979081079198007328),(1416,14020966698481915174944),(1417,1026944424931295389),(1418,819754099772031030),(1419,68010231737541454230691894),(1420,105564861513792),(1421,133603280773267),(1422,106115221594269),(1423,7121294492848293650486),(1424,1121529913046163637),(1425,7708187195749282681807231766986832),(1426,7121294495598012334134),(1427,14362787979),(1428,8117486213077782364298),(1429,166029410254865),(1430,127005807689782),(1431,3948017595378309505050),(1433,202326044966960),(1434,1466506),(1435,238047489024042),(1436,8966135548799832473746),(1437,1711431637256339501),(1438,1878064824006098994),(1439,1094498968963571890),(1440,16617053857906804222948496783427518481),(1441,9150688559029829476539),(1442,3947963555482121273361),(1443,119861196963930),(1444,981838051121045537),(1445,1441187618644762641),(1446,8929093429220057890962),(1447,423364756406353958),(1448,11437499272096421175334),(1449,15906611372),(1450,1058470171944255627),(1451,8929210537655790026898),(1452,12282052694),(1453,1089991520709853330),(1454,101167352037514),(1455,8486511180284925698087),(1456,1414162722278776874),(1457,109412029912708484048576559),(1458,1089990964712218714),(1459,1026944424595849361),(1460,202317119225873),(1461,51680200966182),(1462,1035945574924869696),(1463,995415378779332754),(1464,463922442357047343),(1465,123154966773841),(1466,134156727500975),(1467,3984978656764545687581),(1468,1116978476005138460),(1469,1117012560865607769),(1470,8707899154963574931626),(1471,227055460024394),(1472,282281160255261575416230772770),(1473,12322906978081263190086),(1474,100953939833754847493619766),(1475,11745247248),(1476,1860050425496617010),(1477,103366643785867),(1478,119857237205085),(1479,1089950282781990928),(1480,12617998475),(1481,8302030248548211785884),(1482,1013429777423040668),(1483,1022435877099028680),(1484,846779546699473066),(1485,1540283),(1486,8486321992267675230262),(1487,815248851011436688),(1488,133605361377419),(1489,6715263390865646919705),(1490,106115422945461),(1491,102815746900106),(1492,15101198425),(1493,128657558495370),(1494,15705268371),(1495,121510666248348),(1496,123709689503900),(1497,1013427027838566544),(1498,136902151110825),(1499,15100256345),(1500,15100223569),(1501,1026944424327389329),(1502,1121530463070388391),(1503,15101263953),(1504,134705611301043),(1505,1896078671618916402),(1506,12765628835850359627802),(1507,13355929156955920621615),(1508,184171419263014),(1509,9187528014429429596364),(1510,3579091724402445123609),(1511,1116994968142667834),(1512,1116972981198463063),(1513,1121523865061171383),(1514,101167351873674),(1515,136354474958935),(1516,106115154444457),(1517,14295900304),(1518,136354475982937),(1519,226506643931216),(1520,9039773892012980691111),(1521,1049465171511795922),(1522,1053965465221275735),(1523,1089994262777110615),(1524,8412526040113757872274),(1525,8965946382771740352687),(1526,1053941280395296874),(1527,9187532497135450030186),(1528,1044958273215070297),(1529,123159396450397),(1530,7121262966551994310710),(1531,125359426855069),(1532,1026944424528707788),(1533,564568667813847565138505597096),(1534,8412728729038447386839),(1535,995414826875084854),(1536,4280058992004220321821),(1537,127005807263790),(1538,129204830519342),(1539,13208386729564038815782),(1540,702640713217220636),(1541,1612345848116207654),(1542,119860794843274),(1543,7121276478999942758446),(1544,9187577528183787217063),(1545,12282323082),(1546,15100256337),(1547,12952510521),(1548,1099011915244781735),(1549,73146875104243433854083241),(1550,14020070494802264154141),(1551,1117025763930816617),(1552,1117021365884239977),(1553,1035926881885814886),(1554,69521647212432485109850214),(1555,69520060747404500412448832),(1556,1116991675178483832),(1557,7121276479000144109688),(1558,103371422700298190545748056),(1559,7707615266241616572059408075653154),(1560,940871003257457556479508021282),(1561,1089988765688963158),(1562,1630361895557619754),(1563,106115422920882),(1564,9150679559526753444023),(1565,614091710362990689268201234599),(1566,8412728729038313152669),(1567,1657391190238429201),(1568,269896318995094613247018680337),(1569,122105197404640455812202525),(1570,73450729886136926427553966),(1571,136355684065397),(1572,9150675030637351862389),(1573,124806650757288),(1574,8412557571359201657000),(1575,8412526040113757872266),(1576,133050571571281),(1577,1117012564825276509),(1578,1116992770998689846),(1579,13208413755560050876486),(1580,1693419988130259000),(1581,1099011914909573335),(1582,129207314825355),(1583,8412557571358597644445),(1584,106115489964203),(1585,16617317549041412627748213487919570978),(1586,202317320552465),(1587,12618117945200271351833),(1588,136903225057464),(1589,481935741690445841),(1590,14697603155),(1591,4464634540025644245017),(1592,544998783139414076),(1593,73448811005867911578877978),(1594,1020099165771721894073051971618),(1595,9187568546823726858409),(1597,1396179110363332663),(1598,1094495120404078731),(1599,14497218655),(1600,136904298914000),(1601,12282052632),(1602,2454419178462860483501406810505250),(1603,2398346976349431128102),(1604,98967590600728),(1605,8412526040113959207050),(1606,73449364818067722708861100),(1607,1950117466483327023),(1608,1008926170479853643),(1609,1008905284121591904),(1610,79171347030045),(1611,68915413320611903080366096),(1612,106389936675054052161749017),(1613,1117021357562339383),(1614,9150620988537844391975),(1615,1094495120404390089),(1616,122105824769582096451960866),(1617,100953940049927629607460944),(1618,8634112112688173015079),(1619,96722699510146236577939504),(1620,1630361895557357615),(1621,106115489980561),(1622,8965986917367544127627),(1623,1099011913835569335),(1624,106115489964177),(1625,58830180712465),(1626,14942313113000029519938),(1627,2434178864865468816027776591470626),(1628,15052993577442286829634),(1629,299616854350871959857212489762),(1630,123314898185690955624579138),(1631,6490985156112635803088851235733536),(1632,12953542813),(1633,123617129618052973334986786),(1634,9150593984532333887544),(1635,13208413748962376736815),(1636,1035945570160418902),(1637,1008923970047057953),(1639,7464226350998239284861906045960226),(1640,1914089222441812010),(1641,12986944728738532950033),(1642,20106601885204116591857456178595725346),(1643,940899114509532887177159778390),(1644,58830449524778),(1645,8412728729037775806609),(1646,8412728726288996737169),(1647,1026944424595398801),(1648,202317119365137),(1649,963817603619627025),(1650,963849490866380833),(1651,963849491604750369),(1652,7708172336237054321208571025776666),(1653,963817603619627037),(1654,963856087936147489),(1655,170435509936178),(1656,436900847075721233),(1657,8265105162623284125713),(1658,64683287170434504899952657),(1659,7896075762190894997590),(1660,2028481148842970340620963707944994),(1662,846774048335831188),(1663,3468262637874016870427),(1664,57180913270801),(1665,10884029392041627942946),(1666,1121529912375124149),(1667,136902151151773),(1668,4243174508307478405146),(1669,423374103060537376),(1670,1441187618846343215),(1672,108211921663782136115421222),(1673,2028404386284037923464322595741730),(1674,106389936675054052161749065),(1675,1396172513025081391),(1677,166038134448170),(1678,170436717895718),(1681,128657559044278),(1682,1711431636585504828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546780,get4 s2546780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e1b4899108e1 0x17ac3de859d0ba9 0x16761a1879d0f12 0x1756239891b08e9) (w 0xda45dd899115b9 0x1e7233cc6cd0baa 0x2642409c7891552 0x179c239436986d2)) (q (w 0x234e0ce86788bcf 0x1e743e1859d1026 0x17522cec3430bd6 0x14043e38979069e) (w 0x6d40f345d58f86 0x4c111854b00ce 0x16942de85e10b1a 0xcb41a383170c3e))) (q (q (w 0x12fc26080f10946 0x5d402180410a26 0x182c138835d19c2 0x23dc30388d7104e) (w 0x19e4556860d0b52 0x1f1442181330256 0x1f043d787c709fe 0x1d6c20187310f86)) (q (w 0x2ab430688f70baa 0x4d442140139142 0x23dc2ea875b0026 0x234c4508aad0c1a) (w 0x1f0c1a1859d1142 0x4e2f5879d0f12 0x3392020c43b19d9 0x1e72033c7c30bce)))) (q (q (q (w 0x296c5ac41b599c6 0xff405483b30e1e 0x1ccc23880670dde 0x1e742f5805300cf) (w 0x32143e541e78026 0x2eec13882eb11b6 0x1c3c534844105a6 0x1bbc05880a90d9a)) (q (w 0x1f043d781e70842 0x17ac3c487310f86 0x22820f3c0130f3a 0x4c0f380670082) (w 0x4e029879d0bd6 0x1dd2020c53f0e39 0x108c3ec406792ca 0xc5e1ad846883cf))) (q (q (w 0xcb615d82bf0781 0xcd21a1c2dd128d 0x1b721a3c52d0a5e 0xc5e18b846707aa) (w 0x10c438f8c091495 0x2b842b94317862e 0x16761eb86ea8a97 0x169649b8afb0dcd)) (q (w 0x16a649b89730dd5 0x1fc22eac0051915 0x1fc435c45e191da 0x187e0c88a2e8bd7) (w 0x19e630f89cf0d19 0x215a35cc4230d9d 0x162a409c68d10fa 0x1d243db48438322))))) (q (q (q (q (w 0x27da15fc2bf0f62 0x17da469c0ef1792 0x3ec0ea48d9835e 0x124c2478560921f) (w 0x246e18886d89233 0x2e2a212c4250e39 0x262c65c4927851e 0x24d60038c969267)) (q (w 0x1ffa49bc27f0e3d 0x9bc35e493b9276 0x256e17a8688928f 0x14524aec19114c9) (w 0xd6453b4973960e 0x16342db808e9327 0x16361aa8d14811f 0x12aa2dbc0ef1815))) (q (q (w 0x71c13149c185ba 0x273e407809e9397 0x30a2517c28d0b85 0x18c2525cb150436) (w 0x149a530c005000e 0x226a56ec1bb06f2 0x2b863e787350f62 0x13f257dc4230fa9)) (q (w 0x2cc6298853300be 0x2e2e045808d0b25 0x15c25e4c35113c9 0xdcc20e4c0b8aa2) (w 0x31e60ae85d4883b 0x1b32642c0ef180d 0x31643cc4c8b99ea 0x1b044f64c978f26)))) (q (q (q (w 0x1b1c42886d893db 0x338e5b98850999b 0x1a325cfc0d9173d 0x2dcc4424ce58862) (w 0x32c2442c7bf0fbe 0x8cc6144cb18512 0xadc15a81a5034e 0x1c62589ec99db)) (q (w 0x1c002873693db 0x33ee1ac883699eb 0x1e6267ac7d119e9 0xf9c35d4d0f87ce) (w 0x119c234835b0dba 0x24d636a89349a2b 0x325436f80b30d79 0x32240558a60992b))) (q (q (w 0x343e68786e89a33 0x345268fc4310e3d 0x339436f4d218846 0x349e0d38bb499cb) (w 0x454090865515dd 0x1be2694c23701b2 0x64c0ba4d2b87ae 0x108c5584d2d8d9e)) (q (w 0x34c621186f09a5f 0x28cc699c6b90166 0x28ce22d8bdd06b2 0x1c5a69ac9db0bd5) (w 0x346668c8c890156 0x160a69bc84f03a9 0x1ba69cc7cb1866 0xede04e80a3076e)))))) (q (q (q (q (q (w 0xac269dc94b0d81 0x297c5f64d3d834a 0xa4467a4d3f8e36 0x12dc29d4d418526) (w 0x2f7467d4d43841a 0x351e18f84ea9a8b 0x348435c8b7b0891 0xa4c67e44499a2a)) (q (w 0x8cc3608c8c99fb 0x35261498d3c9a43 0x352415a829117d1 0x36461d8a3497d3) (w 0x32361198c8c9877 0x2b1a69acd351851 0xd6c36d4ac78526 0x1ffc49d85f89a93))) (q (q (w 0x243a2fcc8010ff6 0x13bc5b1490f81b2 0x24ee36c86db0d8e 0x2a125b1c1c3186d) (w 0x2bbc26782c9060a 0x2a1611c8a3b0386 0x1b7441c8b8f1059 0x19241ad8b7e9073)) (q (w 0x313e0028c4e96ff 0x2ac4417857917bd 0x2f7e1ac84bd1082 0x14ac25c83c505f5) (w 0x2b9426682990ae2 0x5940d44d4b81f6 0x25ce4b9851282cb 0x23a65cf81f711d1)))) (q (q (q (w 0x33c668f8cf10db9 0x752680c1931a01 0x25426a6c8f50aa6 0x19cc28a4951897a) (w 0x354608081d49a9f 0x354e363859f0db1 0x19cc1348aeb06e1 0x1fa4277882f0b3e)) (q (w 0x34ec3608bed117a 0x5ac51d81af038a 0x1e642cf87fe95d7 0x355e1b389789aab) (w 0x2bd2551c1931545 0x171c5b18d43000a 0x195407d81cb1296 0x2bd62778a0e8b8f))) (q (q (w 0x19545b184b70aad 0x32b462544b78396 0x30ec61b80c70aae 0x2d8e0e584ff0caa) (w 0x20bc32483171915 0x298638b8a60862f 0x1a3c41b83671071 0x33cc3874839905e)) (q (w 0x116c41c83d50d9a 0xa2469e4c378ab2 0x30262188c08995b 0x1bea69ec9dd106e) (w 0x33ec05986e910a2 0x2f740c184ff199a 0xae41ac845b00ee 0x33360b58a8d1a96))))) (q (q (q (q (w 0x2f725f2cbe50f8d 0x2d542224d4380ee 0x1bc1638b5d14b6 0x2f4c2a78bc107f2) (w 0xa4c58e80710ae2 0x20da5aac077056a 0x10f4519c3591466 0xfec1848b5d004e)) (q (w 0x33341b782e916aa 0x2fc451a80db023e 0x48422d811500ee 0x14140b58a8d0572) (w 0x33ea08fc16b199a 0xc2608f82e9992a 0x322c32483d719c9 0x1e221b7cc95105e))) (q (q (w 0xc221fdc6e907ae 0x47e08f807706de 0x1c3a184c16b0a09 0xc5a1b7c6df07ae) (w 0x940a64b55992a 0xae460d8a8c829b 0x2f0608f816b163a 0x24e45cf81eb0565)) (q (w 0x254435d49399a9a 0x33c440c88f707ce 0x13fc49c88390d6a 0x325408f845b02d6) (w 0x23a42b84c8b9782 0x2a8c35e4ccd95de 0x12cc0ea4aa3940e 0x2a8c1e5857311d2)))) (q (q (q (w 0x32540b58ccd0976 0xba2259c11f1782 0x2f0422d84b31a86 0x19b44a8893a8967) (w 0x17e435a881911ee 0x322c25989391072 0x5ac08f8bc1192a 0x1c45ea411f88b6)) (q (w 0x2ac241cc0370967 0x47a474c45b11f6 0x14fc420411f9072 0x191c2188c709273) (w 0x18c413c861b0c62 0x81c2aa493b912a 0x47c2aac239019a 0xa4c646495180e2))) (q (q (w 0x8cc1038021076e 0xba408f895100e2 0x47c11c845b17ba 0xdc2aa495180ee) (w 0x2f74474455580e2 0x47c2aa895091d3 0x186439f864692a3 0x186c4ed86469547)) (q (w 0xedc1498d349783 0x322e0388bc10042 0x116c03b8bdd05d2 0x8dc11c8233041e) (w 0x322a174c951023e 0xdc49d4ce59a86 0x8dc1748ce500e2 0x8e44a8845b0466))))))) (q (q (q (q (q (q (w 0x1cda08fc11f041e 0x1c430d8b591056 0x20ae0b5880685d3 0x309217ec49705f9) (w 0x11644fb493b8fd2 0x27de22b8b8292a3 0xca5c1c05b04c5 0x36463b403381ba)) (q (w 0x28fe0e18a3e984b 0x45a227c44f19a5 0x123c30041178596 0x4ee060813a8c03) (w 0x32ea479c0c111e5 0x30c6894c77818a 0x115622a8ca29977 0x2bba04cc0c30131))) (q (q (w 0x23d42a940c38472 0x2bbe24185308aa7 0x2f12229c4530b19 0xbfc08b458d88ae) (w 0x2f162498c76822f 0x5e250bc271142d 0x116452941798466 0x31de1ad834894a7)) (q (w 0xdda651c02716b5 0x24141ca83a9059a 0x1b62669cca306ef 0x1454288836709de) (w 0x9940ae8a6c99cb 0x334a158c28b0562 0xac45aa4cd380e2 0xae2678c11f02d6)))) (q (q (q (w 0x33c4462cccd118a 0x2f741744ccd82d6 0x18c2174c45b006e 0x1c401b8c830156) (w 0x334c174c8fb05d2 0x2f52669c45b0562 0xae41438d29000a 0x334c47a89bb00e2)) (q (w 0x47c0b58ccd195a 0x328c6098ba6995b 0x231418b4ba780e2 0x47c660816b192a) (w 0xba622d82e8862f 0x13fc15c8d291509 0x33045d3831705d2 0xc5e08f816b195a))) (q (q (w 0x2f543ac89fd1875 0x1d6603881cb16c6 0x15642e38c450571 0x47c0b583170eb2) (w 0xadc0b181a8862f 0xa2c03885c7876e 0xada462c233046e 0x2d52542c3b7008a)) (q (w 0xc5c11c816b118a 0x8e41744b55823e 0x2d5408f8ba7062e 0xba41038a4685d3) (w 0x2152174c317023e 0x72c646828918c2 0x1dc08f831705d2 0xba65cf8c1a823f))))) (q (q (q (q (w 0x1ba218bc45b1a89 0x1b1a5aac6c70166 0x69c5ec4b6398ee 0x306e044871a97b3) (w 0x2da261dc4ef0fc1 0x205c2b0869711ee 0x32cc3684c618fca 0x13fc3f0816b100a)) (q (w 0x5ac40286d118c2 0x3102630c7e50a7e 0x14542a48547045e 0x8be2b085670a22) (w 0x2542620c0031945 0x221263bcb691096 0x22044a8488589fe 0x4d40c986d8995b))) (q (q (w 0x13bc3128370999b 0x2f7408f8c608c4b 0x2a32630c11f0fc6 0xdc39d490f921e) (w 0x47c630807119a7 0x2ece5d982d298c3 0x36c5d38bb11312 0x5ac15a8a8d0516)) (q (w 0x6bc12f4cf198c2 0x30a41ed89da84bf 0x34d61448d139912 0xc244ca8b91063d) (w 0xadc0d4815d02ca 0x31844c48ba71a6a 0x33c41198237041e 0xd3c411431f82d6)))) (q (q (q (w 0x64c60f8a290ace 0x200436d82d307b6 0x2ec418f87f10dfa 0x2e9c678820f118a) (w 0xc7e630898902d6 0x28a469c834f12bd 0x2ec438782d30856 0x1f0c15a8cc104d2)) (q (w 0x2ec45d948238f7a 0x64c25e8823118a 0x1f0c3e586cd0f8a 0x2e9c6308989063e) (w 0xb9425c431f82d6 0xac407d81211762 0x12045d382b9151a 0x28a41fe42b189fe))) (q (q (w 0x208e1b682e588ea 0xc7c15888c51762 0x31840b58989174e 0xc7e4c488228563) (w 0x18963e286250f8d 0xac415c82e91519 0xf2c4ed42e982d6 0xc7a411c42108e2)) (q (w 0x208c638495f9762 0x208e0c182b704d2 0x33da5d9c163076d 0x1c42e382931a26) (w 0x83c0b58c6112be 0x171e1748233046e 0xf6c37d8bbf12f1 0x1ad441988f70796)))))) (q (q (q (q (q (w 0x17e441186250a7e 0x1c406945f982d6 0x5744ca8625863a 0x1e220b2c1a902ca) (w 0x189427541a9979e 0xadc488815f02d2 0xc7c399843b02ca 0x5ac63085c70bf2)) (q (w 0x8dc10784870562 0x307c41f416585d2 0x1bf43e4880107b6 0x596174820f02ca) (w 0xf4164802716ad 0x2f445e042e9863e 0x5ac03882e88b8f 0xc0410484b885d3))) (q (q (w 0x322c1e5847505f2 0x1204174831f1762 0x243c1198237041e 0xac40b284ff02d6) (w 0xde44ef416598c2 0x8263ec8c530f32 0x20ca158c83902c9 0x312461485c307b6)) (q (w 0x2f4455142e99912 0x1c42e388748bf3 0x594158820f006e 0x826104871e82cb) (w 0xac6107823705d1 0x171e14482871851 0x189614482870bd5 0x30a2411c28b04c9)))) (q (q (q (w 0x277e1ff890f8522 0x1400380c70531 0x15641438d291a76 0x31e0b0823911ea) (w 0x30e06c81210185 0xa6c0ea800717d1 0x3940c188c083ab 0x31c54681d5109e)) (q (w 0x30c4dd88f502c2 0x5940b582390572 0x2a9c16e87d28187 0x5746464165877e) (w 0x1f820eac1cb10aa 0x1fa4690485599c6 0x12f442e8bed09fe 0xf6c35a883f1146))) (q (q (w 0x30a42e18c89117a 0x2306119820f0186 0x131c26283611135 0x8bc53b85490a8e) (w 0x2f3c3638795133a 0x1e643c787870e52 0x1a3c33987890dd2 0xd3c53b422f905e)) (q (w 0xdc25abc4751547 0x12345c04bc189de 0x13bc654886b10d2 0x25cc1b0861697a3) (w 0x151c26384c5019e 0xf6c4ce883f0a92 0x1d1c3db86fb0fd6 0x28b43ff87c70db2))))) (q (q (q (q (w 0x8bc417868f0ce6 0x1d0c1ae8972845f 0x15242a387b50dae 0x19cc41f8833097a) (w 0x30fc37c4a2d905e 0x30fc3e24c618d76 0x318451683db0d9a 0x2542516c82f0ce6)) (q (w 0x1b743fd8c3f86ba 0x28b4645c7cb18c3 0x13fc516c6b51102 0x23040a881a5045e) (w 0xad410781d50306 0x26fe06189bf056e 0x1e3225bc4b71889 0x1e52622c7e10b3e))) (q (q (w 0x1edc63a4c6b98d6 0x31ac2cf882f0e8e 0xc7c17587330842 0x354c6aa81050306) (w 0x28d40d78c4517b2 0x30c15784b7022a 0x47c4df826902d6 0x213c60c8a3a946b)) (q (w 0x58445e81c503ee 0x30c4df82af096e 0x30644274a3b82d6 0x2fb40e281f71833) (w 0x161c5758ac1026a 0x28d40c182691476 0x5840b582af096e 0x31da51ac0c3137e)))) (q (q (q (w 0x1b1c3c984bd06ba 0x1eba51dc7890f32 0x1084618432d865a 0x322c575c2eb0e66) (w 0x2b04060832d063e 0x161c44086a1116e 0x13fc35a882f113a 0x22141348bd9020a)) (q (w 0x13fc5ec8a3b023e 0x26fc15784b7146a 0xcb60c1816b0186 0xcb425bc8391519) (w 0xcb64df816b055e 0x22160e582891919 0x1b1c18f8adf18d5 0x47c3c682690aaa))) (q (q (w 0x26fc19682b9110a 0x155449e4a358186 0xcb415c8885146a 0x8ba51ac0c3137e) (w 0x23040a8820f0aaa 0xae40618885046e 0x176a117c9bf065a 0x32a44348051091a)) (q (w 0x13bc2cf813504b2 0x185c21a8b048bb7 0x20fc06784c5160e 0x26741ed85490a8e) (w 0x1edc3f58d3f0df6 0x1a3c2ed87c70e8e 0x19ac447882f0d42 0x155436e45db940a)))))))) (q (q (q (q (q (q (q (w 0x64c0c681890bb6 0x26b4134851703f6 0x26fc15c8237041e 0xcb451a822f0186) (w 0x211c40b883e845f 0x1d0c579899c8aab 0x12f426286f90f6a 0x176e2898515098e)) (q (w 0x25a623a896913dd 0xd3c28a85db1991 0x23dc347855512d2 0x32b22edc6b5105e) (w 0x1fec4b486b5069e 0x28b42ed87e50f96 0x83c08f88c102ce 0xcb415c8885046e))) (q (q (w 0x30c11784ff137e 0xd3c310868e8bb7 0x12f416e89690ace 0x2f3c3c9893d02ce) (w 0x1e243c68799117a 0x1afc575831e8c43 0x1cfc3f446cb8d96 0x83c6448d2107b6)) (q (w 0x10d430b48c1846e 0x21a458289ef819e 0x14243da87430e32 0x28b624784bd098a) (w 0x152437686e11365 0x158c28783d907b6 0x2eec1cc8a2d0ace 0xa4c0b38969069e)))) (q (q (q (w 0x83c4d688c101be 0x1ad447b82b9046e 0x230641786a10d1e 0x158c1a783e9199d) (w 0x2bac25e82e50ace 0x1bbc39887af0f8a 0x1a3c35086cb1182 0x1ad4417855511ee)) (q (w 0x1b2e15c820f04d2 0x22044b4834f0695 0x1b7435a816705ba 0x1f943e58c290ff6) (w 0x6340c486210d96 0x26b408f85db0326 0xae44428237041e 0x8bc27f89bf065a))) (q (q (w 0xf6c37d40c38186 0x1c2fc422f8f8e 0x32a196c5c3000a 0x24e43ef45db8392) (w 0xf543c646218fc6 0x2f0449d46cb8f12 0x20fc4ed8c1e9183 0x1f141ed86f8937f)) (q (w 0x1b7c60e86fc945b 0x192468f868c946b 0x20b46114a3b905e 0xf6c2c086a7103a) (w 0x170c6248c8909de 0x9a4143828917da 0x2b7e1f489b28d4f 0x2f3c1ed82790dbd))))) (q (q (q (q (w 0x1c3c13c878895d7 0x10ac020478995d6 0x16045b285850b02 0x140435385c68083) (w 0x83c11982e88b8f 0x30da174c19f0342 0x28ea310c621192a 0x68c31087e5192a)) (q (w 0x25b2310c50317ba 0x26fc3f287ff1a3e 0x9a4280882f0d42 0xae4107850317ba) (w 0x24ea310c621056e 0xa446148c491082 0x18845ee82e9056a 0x28ee281819f0342))) (q (q (w 0xadc15c82930561 0x2c2c3108a3b135a 0x2e9c5d846218186 0x262406184b18962) (w 0xf6c4364a3b8c42 0x309c5f68c890b86 0x140410782331856 0x6840c1829f056a)) (q (w 0x6842e38aeb833e 0x140c25845c79476 0x188406189890b8e 0x29bc0d288c48963) (w 0x2baa2e3c11d0466 0xa2c15a85c70a06 0x1a9a258c0c30962 0x303c61485030a02)))) (q (q (q (w 0xadc15c8289046e 0x12c606184b1135a 0x67c14d807113ad 0x12c40ed82e9056a) (w 0x312463745c78186 0x33dc49d8c891852 0xba415a85c70522 0x76c281819f0342)) (q (w 0xf6c51a42e98186 0x10845068d39179e 0x9a44df83cb08e2 0x1ccc54d83fc8b8f) (w 0x25b421086a788e2 0x20bc35085010ffe 0x171c40087cb0412 0x76c31082b10526))) (q (q (w 0x9a44d680c30962 0xba415c820f056e 0x82606181db0a06 0x75615a81d5056d) (w 0x7560ea88850eb1 0x30e42ab81790ca9 0x5e60e581d5012e 0x68c0d08d3d1925)) (q (w 0x76c5f581db033e 0x756061820917ba 0x1e245318a1512d9 0x1cfc25e822f0796) (w 0xba61b286168563 0x9a44b68c150a1d 0x1a5c15b88cd11ee 0x21b42b381830d22)))))) (q (q (q (q (q (w 0xae2258c4bd09de 0x281c38c41d583aa 0x754107873f0aaa 0x347c4ee41d597ba) (w 0x7565ee81d50fca 0x324c49d84bd19c9 0x6840d1819f0522 0x171e15c82b50306)) (q (w 0x32d41968151019d 0x1d0c3da87e913ba 0x15542a484c7098a 0x8dc66285670e7e) (w 0x24642e3820f0466 0x2f74417868f0ce6 0x188467d87e48c43 0x30c0ed850103aa))) (q (q (w 0xe464a41d597ba 0x1f9410785548c43 0x13bc28881830572 0x20bc33987e1102e) (w 0x195652f832c8aab 0x1cfc348c7e9184e 0x171c1078233046e 0x2f744178673053e)) (q (w 0x33b45ec89de8b8f 0x171c37f885b0dba 0x30c0ed85550c42 0x14045ee882f0c92) (w 0x7560ea80c303b6 0x68c0cf859b0535 0x5e40ed82b9056a 0x27ba14dc2090186)))) (q (q (q (w 0x2bcc1968b0502a2 0x1ed43f487930e32 0x13142a485470e86 0x159c2b2873f098e) (w 0xa6c1078233046e 0x20bc350868f1232 0x314a196c20902f2 0x13bc58284210d4e)) (q (w 0x15563cc87ff0e3e 0xcb410782b11459 0x1a8428085550536 0x30c0bc81db105e) (w 0x2fb20bcc1d50412 0x6840cf82911182 0x82615c82b50306 0x8cc107829f0d21))) (q (q (w 0xd3c531429b846e 0x1cfc1e5822f08ea 0x824107829b097a 0x20bc33980c303b6) (w 0x6840cf890e8413 0x195214dc2b9056a 0x83c11982371856 0x5e410487f50536)) (q (w 0x75406181db0a02 0x75614988c682f3 0x30c0ed850302f1 0x64c36b40c380ee) (w 0xe942a2889a82f3 0x9e45828581064a 0xa6e09a8ac08413 0xac62a384330afd))))) (q (q (q (q (w 0xba6067836105d1 0x76a196cb790e25 0x165428743618a02 0x202c40685630a2a) (w 0x11d41a78555897a 0x2ec464f84748b2b 0x2634173459b87de 0xaca2e3c38b12fe)) (q (w 0xbca310c293033e 0xe2c20a42f39366 0x195642a878c882b 0x3072348c8f905a5) (w 0x274c52446978856 0x30a41ea8c928d4f 0x1b2c3cc47598b86 0x1e261ff8c928d97))) (q (q (w 0xb6069802d076d 0x1b8a42ac35912a1 0x1eaa436c893045a 0x2cc36448859272) (w 0x221644287a69137 0x8b437c89390df9 0x2f7406189bf110a 0x2dc5c3488588b6)) (q (w 0x2d437448c19632 0x28fc2ab48c58f0a 0x231e0e589fd090a 0x17e247cc31d0a09) (w 0x2d444945f990da 0x21b603888c71906 0x116c5ee80371465 0xd6435b83bc921f)))) (q (q (q (w 0x107c20d83730842 0x116c5ee890f11f2 0x17e235bc0c30026 0x4c35b85f980e2) (w 0x30c18b888510da 0x1adc01d85f88d6f 0x221418b886d0026 0x1cfa18bc0770186)) (q (w 0x1edc4d945f9845a 0x7844d946b78e8e 0x33461c8bd490db 0x9940948b4e910b) (w 0x98c0e480c891f3 0x226c375490f84ca 0x32c06482669137 0x34406a82489273))) (q (q (w 0x264c3ff424997aa 0x644309826915ae 0x9a4487493b8ed6 0x243e3b5893b0c26) (w 0x243c3cc8d0b0ed5 0xec18b80c30f5a 0x1dac03886468ed7 0x108c565476b862e)) (q (w 0x20bc3508aa904e2 0x7360e68636921f 0x1c431bc0370c8d 0x1eb43b580b70dba) (w 0x240218bc0c3062e 0xde42fd476b8ea2 0xefc16e87f88bf7 0xc5ad4901954e))))))) (q (q (q (q (q (q (w 0x231c44240298052 0x2dc05a86ba910b 0x24ee23d8c34918f 0x444c9c4590025) (w 0x27be22b87d293bf 0x2d9250ac4570d9d 0x30043844a3388ae 0x28ee22c8b58946b)) (q (w 0x264a51fc5050076 0x28fc0088a3b13fa 0x28d413889069477 0x28ee03b8a3a946b) (w 0xfc41f58a571491 0x12f41168aaa947f 0x29be03b88a094bf 0x1b1a54dc54f146d))) (q (q (w 0x20961548825128e 0x107c20d84370729 0xfc45214947914e 0x28d61168a349557) (w 0x251a560c4590f95 0x251e03889b9004e 0xdb251dc0771476 0xeac5734acb822e)) (q (w 0x28ee51d8a6e95cf 0x1e2a575c473114d 0x6444524b6588ae 0x272460c48a590ae) (w 0x26f41318141053a 0x13fc28181cb123a 0x1c41e389b8923b 0x64428843c79142)))) (q (q (q (w 0x185c09780ce9373 0x2de622b87109393 0x251e03b89471141 0xf1e4a38119078d) (w 0x10ec48e80771325 0x251c00888a7078e 0x2e221e3ca6f1476 0x15944bf868f06e6)) (q (w 0x247645383cb131a 0x26524a3c20f18f5 0x1fd416949938252 0x1ada51dc3f107de) (w 0x2b435d4a6f89de 0x254c27f89ee9713 0x2a44f3860b103a 0x13cc3a082210796))) (q (q (w 0x2ffa5d3c5e9078e 0x2a440f4bcf878e 0x2f66623871704fe 0x229c21d83cb12fa) (w 0xe2c476897c97d7 0x2ffe008810292fb 0x2664110897d17d6 0x229c1f584391476)) (q (w 0x115e22b87d492fb 0x25b43a34beb89de 0x151c15f8c0f960e 0x23342c2881f0a92) (w 0x159c13f84210c12 0x2a44f3860b103a 0x40c4c6844316f2 0x8841e589ab0022))))) (q (q (q (q (w 0x229c4cc897d0bd2 0x40c5d38aeb179e 0x26342218b790022 0x2f3c4be88a71356) (w 0xd74586481f95d6 0x1c6c4bec19d1696 0x31fa575c6bd0dbe 0x1cc455481f903e)) (q (w 0x2e9e1c484189157 0x2f3e4db899b08e5 0x207e40f88a1114e 0x306605480b10d79) (w 0x33406580d50aad 0x2e265c486de983b 0x309e5c78c010d79 0x11d260ec0731839))) (q (q (w 0x207c45388a107de 0x309e61386dc9853 0x1c3a52fc19d14bd 0x13a45224c2b88b2) (w 0x13fc22c87c489d3 0x20744b689530b32 0x279c304860b119a 0x2b0461580a904fe)) (q (w 0xfbc210843b1332 0x169423a87330796 0xf1c45380110206 0x25b22cccc29103e) (w 0x2c4004460b84fe 0x247e48f8802903f 0x1bba560c53d120d 0x90447a4c2988b2)))) (q (q (q (w 0x14a120c0e101b6 0x182c3ca445988b2 0x182c3e34c378e12 0xfc44504c398e1e) (w 0x31162cc88a708ea 0x11d41fb83f1179d 0x166662288a70b32 0xb9c28188430e89)) (q (w 0xb4c5bc83a904fe 0x26ac450834f1626 0xcdc453846d0842 0x210e00881030b32) (w 0x6743a08b0d1695 0x86c421836b142a 0x115c1a780110206 0x166445383c709e6))) (q (q (w 0xd3c52f48438bd2 0x1844d34a5f8b32 0x22842cc833700e6 0x15fc4458b4a961b) (w 0x1d040088beb0206 0x28542b7820f0a7a 0x2c341b5830118d2 0x229c210846d1086)) (q (w 0xdc4d348438b32 0x25f450a88a100e6 0x2ffc1e384f30442 0x115e3a084570bd2) (w 0x22824d3c471114d 0xfc423849a99352 0x22844538457161b 0x2c4c23844579086)))))) (q (q (q (q (q (w 0xe2c4cd84189087 0x115c2cc88a7193e 0x2f3e5cd87909697 0x1bf25f5c2f90791) (w 0x311636d87fd12fa 0x30044be853f0ffd 0x30645758c45184e 0x10ec5dd89990b4a)) (q (w 0xf1c4538421086e 0x25f65a584570b32 0x115c575c873114d 0xada4becbff12fa) (w 0x22aa4a0c2b91282 0xb2c167836d006e 0x45a455c59912fa 0x290c2cc899b193e))) (q (q (w 0x11c44bec8a707e2 0x115c45388ab07e2 0x22ac1e38d229157 0x2bbc173445788ae) (w 0x2ec422583a9076a 0xcdc453846d08ae 0x27ba455c8a10b32 0x285427f80b114be)) (q (w 0x22ac589836b14bf 0x26ac22b8599114e 0x2de466d8a1495df 0x28cc48380a90162) (w 0x1664453827115de 0x8845b289ab0842 0x17a45ff83c709e6 0x266c64f8458920f)))) (q (q (q (w 0x2d2e4538599078e 0x125424d8c5b136d 0x5c43a94b4b9696 0x6ac09380e51166) (w 0x7e401d81450baa 0x75c03681290192 0xf24209838d132a 0xa7c22b846d078e)) (q (w 0x266c18182f90602 0x166421b8bbb1832 0x2ccc4cc88a70876 0x18340ce882711ee) (w 0x30644128c270c0e 0x10842cc834f1776 0xf1c12185a51332 0x137c21d829f052e))) (q (q (w 0x28d2036c8a7086e 0x1fd462387170152 0x10845a589df00da 0x229c4cc89070876) (w 0x2c4560406d97fe 0x8641388a150ade 0x2c4c081836b0602 0x11b421088ab0022)) (q (w 0x13cc4d588a70b32 0x1844d44127878e 0x22845b281270d56 0x3002030c599066e) (w 0x15bc081820f0a7a 0x1664180801118d2 0x2eec4d280a7024f 0x25f44db8c2b1336))))) (q (q (q (q (w 0x1b403084370876 0x229c210846d1332 0x120c59c40618b32 0x2eec52f406d85ce) (w 0x115c2cc88a707d6 0x228400881031356 0x17a40a2c8a708e2 0x17020d5c0610e82)) (q (w 0x6aa031c0630362 0x18445388a1161a 0x105418e8c1c8357 0x6ac22c81d788ae) (w 0x6aa0fcc3c700c2 0x1ba121c06115d6 0x2f64050841900b2 0x1fd414a84710796))) (q (q (w 0x90c07080df05a2 0xf1c453829f0b4a 0x2ffc03081ab03f2 0x169448e847080b3) (w 0x14fc37b8457114e 0xf1c37381bb0dfe 0x30a437486fd17fe 0x1840d581f900b2)) (q (w 0x116458688a680b3 0x16602c8061078e 0x125c4db8a3b0add 0x156424d82cf05a2) (w 0x2bbc0814061914e 0x1d042f481450022 0x327c1c582e6828b 0x218427441ab8b32)))) (q (q (q (w 0x12240d58b2700f2 0x229c2368b9b09fe 0x7e622b8599078e 0x26dc1c48849134d) (w 0x7e40eb84190836 0x51602c8599028a 0x13fc0ebc3a905cd 0x228422b86ab05a6)) (q (w 0xcdc453846d1356 0x230c59541f98b32 0x1a6c50a87450252 0x2eec19c8501132a) (w 0xfac4c688490aca 0x115c2cc88a70796 0x269c51989ab1142 0x13cc2f4822103f2))) (q (q (w 0x7e60a283c70e82 0x99c121c14b0191 0xa5e22b83c7159e 0x99c5dd81490079) (w 0xc039805b136e 0x229c21b8b9b052e 0x229a0a4c4570b32 0x5244c3841914ba)) (q (w 0x164453814503f2 0x2e6c1348c86828b 0x1d1410c819101de 0xf1c3a084f313de) (w 0x1404008810309fe 0x49a0fcc45700b2 0x266c5dd8c2b1832 0x166421084370876))))))))) (q (q (q (q (q (q (q (q (w 0x440818061114e 0x99c29683348023 0x106420d84e709c6 0x26440d58c290022) (w 0x1841e381f915b6 0x164453814509fe 0x2b9c48a401188ae 0x22841f881171342)) (q (w 0x229c27f80610b32 0x524439410388ae 0x51403080110206 0x2e22008c8a700b2) (w 0x2a438440599832 0x4441740618dd2 0x49e2d4876e8207 0x5163bf8b2f0e0d))) (q (q (w 0x2dda0a4c96d0fa9 0x1c2c3cf87a909de 0xdcc3a441ab8022 0xa5e33d896c83f3) (w 0xc0e36c80b30df5 0x2a5a1c6c0111551 0x1dc4ab43c78ea2 0x1bec054871a8827)) (q (w 0x1bc40548710882b 0x22413c85fc88af 0x294438344598022 0x120e008871f0dbe) (w 0x287a26fc31108b1 0x13ce008871109de 0x136c2c6825112d9 0x20bc33686450d42)))) (q (q (q (w 0x4427786b510b2 0x2d243cf42518622 0x16a605a86fa8b33 0x9c40a445c18f52) (w 0x248435445e98f3e 0x17f600885e906b2 0x25e234dc01113b9 0x23646394297852e)) (q (w 0x4d426f47418022 0x1d1645a8a7089bf 0x209616382c90889 0x174c26e8a670819) (w 0x22342fa8311026a 0x11a226ec0110cd2 0x2286008835b16fe 0x231c37980b10da1))) (q (q (w 0x1b6039806c914f 0x22ae0088c990dd5 0x22ce00880ef16d5 0x181c30485f50e89) (w 0x1d1623c86a68beb 0x13f245acb7b13b9 0x14d4199857300b6 0x1ea227ec3a9076a)) (q (w 0x19043a0858d04e2 0x1ea2463c011140a 0x94438d48d984a2 0x9440ce86d8920f) (w 0x161c30885a510ca 0x9443f649158022 0x245423a891d9776 0x241c22088d900ee))))) (q (q (q (q (w 0x231e21088c70112 0x18fa348c8ed0d21 0x28342f4463f8022 0x4421088c7122b) (w 0x1ffc229867c918f 0x161424887e10e8e 0x2364138858509de 0x1844466887b057e)) (q (w 0x442c38a0510b2 0x235c16a89f69243 0x25b41b986a10792 0x24824abc3590c7e) (w 0x108446389150842 0x2243a048c78022 0x94c595491584f2 0x88401d8a1103b6))) (q (q (w 0x1b643bf86fb0ca6 0xdcc3a4840f0ffe 0x24741b682f90792 0x30c039887708ea) (w 0x281432085871186 0x245448384410022 0x1bea463c8c70842 0x1f843ff83591932)) (q (w 0x4442c887b04a2 0x27a2463c421118e 0x12f45708bc5061e 0x9dc5318a770336) (w 0xdac0a4834f0d9e 0x15242a3847505d6 0x2bd4589866b119a 0x1f4421084f3140a)))) (q (q (q (w 0x247600887d50fb2 0x2ac457a855b14c5 0x1f342adc01106b2 0x1f643ea891d1243) (w 0xb02463c421118e 0x1294254870701e6 0x13ec2a482d900ee 0x19f425e808d0116)) (q (w 0x1c643a085850b06 0x1c043868271151e 0x231c38584ff0e2a 0x161c3088421122a) (w 0x227432f8a05119a 0xbac4d942c18022 0x1fa43da87431626 0x196c23f84e0923b))) (q (q (w 0x202c33e859705b2 0x2a3c48e84bd101a 0x202e27d84910842 0x1a7c261c9610985) (w 0x1e9c58982eb15e6 0x1e94396879b0ede 0x15242a384ff1016 0x16142c1849109f2)) (q (w 0x184426985170842 0x197c50288cd0b0e 0x165a405c011113a 0xe8c30e869f0986) (w 0x2134093873f0ac6 0xbac27f87a7097a 0x1cb43cd876f1626 0x9d413b87a50f46)))))) (q (q (q (q (q (w 0x134c28b880b04e2 0x20bc3478673118e 0x44160889d0cbe 0xdac23a42c180ee) (w 0x44c5c58ca08987 0xd7467088bf054e 0x1fec26186dd033a 0x16142c184ff09f6)) (q (w 0x1c7c58982710e82 0x1d3c3dd87f30f5a 0x18a433982c10fea 0x20bc48a8611119a) (w 0x10842c38a0510b2 0x17d2160c011118e 0x114c57945f58022 0x239a405c7df0e86))) (q (q (w 0xb645c5877701e6 0x203457980cf08a6 0x103415e880b097a 0x124403b82e706e6) (w 0x202e00884fb0a92 0x2a3c3d083591155 0x1d042c285831016 0x233432085870c22)) (q (w 0x197c42c887b140a 0x2ad23a0c011113a 0x27ec1ee89b30af6 0x12f41ac8ab108a6) (w 0x1cb43cd87a70f42 0x1a3c3a0827104ea 0x2164417887b0ce6 0x2d437f47418022)))) (q (q (q (w 0x1f943d68011121e 0xb0441284ff0e82 0x2e4a160c8c70842 0x2ebc27f82e70752) (w 0x12542ab4741918e 0x12f440648ab81c2 0x41430b891d019e 0x124427d85490a8e)) (q (w 0x160c62582bd064e 0x9a4149840d0b0a 0xf242ab85e506e6 0x2eec17582f9135e) (w 0x19428088ab1626 0x1104061842100e6 0x742193c01108ea 0xb9c07088ab071e))) (q (q (w 0x197c193480d9626 0x281444e8641119a 0x231c125874109fe 0x2dc2193c0110582) (w 0x1b7428081db0326 0x1fec3c1847506d6 0x13fc3a08327101a 0xb04463824b0186)) (q (w 0x206455843278022 0x3ac10147418fbe 0x2bdc5ef480d843e 0x202c3a0880d0eee) (w 0x161c2f785850b06 0x21ec50288cd0c82 0x4444e865f10b2 0x35401b89ae8e83))))) (q (q (q (q (w 0x1d0413483b713ae 0xb9c1b9840f0186 0xcfc0088a050c82 0xb9c1c783a9088a) (w 0x209422382c10842 0xb06463832709fe 0xf7c1f282e110e1 0x103404586ff0696)) (q (w 0x1d3c1738373081e 0x2ac400887fb0fe6 0x18a416087e506b2 0x108450288590c82) (w 0x231c19384ff104a 0xb641a542c18022 0x19f41ab84ff0fa6 0x216430888cd0c52))) (q (q (w 0x1ec42108587140a 0x4413887350f9e 0x75c5dd42d98fb2 0x76c0778d2d06d6) (w 0x1f4c3e884750a02 0x13fc06187750022 0x75e00885871186 0x26cc2c181e10ac5)) (q (w 0x11fc253810715e6 0x14541ee869f0b8a 0xd645ef89fb08a6 0x197c42681d70f9a) (w 0x233443d86730d1e 0x281442c882f113a 0x1ec426985170842 0x1f4c25e87350f9e)))) (q (q (q (w 0x231c16c879f09fe 0x41e00882c10fb2 0x110c5218bcb0add 0xdc32941d78882) (w 0x1f842d4890e8583 0x2364138858509de 0x75c0088a05119a 0x241c13885830a7a)) (q (w 0x281448a88cd11b2 0x13fc00881070842 0x28dc3aa88da85b3 0x26841388882864f) (w 0x290c2108baf0e16 0x1dbc67f840e8b53 0xf2403b827106e6 0x31a417c8583041e))) (q (q (w 0x190419384750a7a 0x445218a05119a 0x245452185a91626 0x4450288cd0842) (w 0x28144668a4c8b53 0x15441db47358022 0xcfc39a82691342 0xb9c1d48445059e)) (q (w 0x2094223842100e6 0xb6608382d90b52 0x16a64b684dd0d41 0x1cd62bb850301fd) (w 0x1a4426582e30a52 0x1d0622181d71626 0x53234ec05b0d39 0x290c4d0475582be))))))) (q (q (q (q (q (q (w 0x25b4448858c9017 0x274c256856e8b1b 0x14a407f4819876a 0x75c26582e318d2) (w 0x206422582d30d22 0x2e5207fca430a06 0x13bc5f7488389fa 0x2fea448c50503aa)) (q (w 0xadc448850119fa 0x1a842c1857f04d2 0x14f411f806f0206 0x341c589832718d2) (w 0x11d407f88830882 0x290c125842110ee 0x3fe08382d900e6 0x15bc03284ad0a65))) (q (q (w 0xffc18143338666 0x21ec3f08bed0d1a 0x160c35086a909ba 0x231e13483b689bb) (w 0xcfc199853d09ba 0x13fc40c81db088a 0x92c2108ae50a06 0x442238d0700e6)) (q (w 0x224463c84ea8667 0x9a415a82b7047e 0x40c35085830afe 0x11142948997067a) (w 0x202c27e82e70a7a 0x111c4128d070666 0x290c125842101fe 0x14c207fc10705b2)))) (q (q (q (w 0x236a16cc56f095e 0x28dc2b78baf0602 0x268c5da43339486 0x92c44144af847e) (w 0xed416c83c889bb 0x1d045ca48198752 0x3fc3e881071032 0x21ec2cc868c8e83)) (q (w 0x1f3427f85e90d52 0x1aa607f84210e82 0x10845d78a7f1015 0x3fc354879f04e2) (w 0xa9a354c011020e 0x83c0ce853d1216 0xc0463486cf0ade 0x110458984751776))) (q (q (w 0x1f4408384210d52 0x1aa607f879f04e2 0x166441ac0111069 0x1aa43e683590842) (w 0x3bc1b046a981fe 0x2bd42f787d50406 0x2f4c10787750b0e 0x2c4c23a830118d2)) (q (w 0x1f4c199853d09ba 0x3fc3e884210e82 0xd8600881070d52 0x341c15b8bb319e9) (w 0x1aa45728d4100e6 0x3fc1b08447020e 0x7540ae8b7c89bb 0x12bc6a08cf5056e))))) (q (q (q (q (w 0x3fc22382e70a52 0xcc419e880b0aa2 0x209426e84fd088a 0xd8412581070d52) (w 0xb9c1d48a5881ff 0x17d42778c1a820f 0x6442d282a7142e 0x76c0d5807704e2)) (q (w 0x13fc1f884210a06 0x17a20aec01101fe 0x2a44f38609119a 0x1bc43cf8711045a) (w 0x108427f815d0fb2 0x1fb20aec0ff07e2 0x13fc1b982710c7e 0x30f43e888ed0f4a))) (q (q (w 0x57607f842102ba 0x2c0a1b0c485147d 0x1dc0ed85a50322 0x1c2a26ec0110a02) (w 0x13741b044fd922a 0xf1a1b0c3f109fa 0x1e7c388822d0152 0x10841b087d90de2)) (q (w 0x440ae80ff07e2 0x1fa42fc86f686c3 0xd8461e87f50f4a 0x3fc1f883cb02ba) (w 0x2454483415d8022 0xd8427987d486c3 0x7421b0c42109fe 0x23b4455838f0186)))) (q (q (q (w 0x120a0e8c01101c2 0x245438f8719097a 0x1cfa1e3c0110186 0x1f4c06187750442) (w 0xd841e387d90de2 0xfc40ae81d1187a 0x3fc1e5824b0842 0x2ac461d415d8022)) (q (w 0x4450288cd0b0a 0xd862d487e083a3 0x7421e3c5fd0f99 0x23641e5842104e2) (w 0xf1c21080ff02ba 0x3fc0ae83cb0842 0x104c3a882a683a3 0x9c428081db0322))) (q (q (w 0x2ac21e3c0110f42 0x120e1e584138842 0x3fc0ae81d1078e 0x8fc3c4865483a3) (w 0x9a415b82b50306 0x2ed21b0c24b06c2 0x75464983c78342 0x1004683836103b6)) (q (w 0x1f341d784210022 0x22ba1b0c825088e 0x120c1b044dd89de 0xd860e880ff02ba) (w 0x295c03980650a69 0x233412585830a7a 0x258a241c011140a 0x60c1078171049a)))))) (q (q (q (q (q (w 0x120c13482b7056a 0x3bc2c388c30bde 0x1dc00881db0eee 0xd8427f87df0a02) (w 0x74421080ff02ba 0x349c1ff8c2282bb 0xf2c55841d19a0e 0x3fe21080ff02ba)) (q (w 0x33820aec31113d1 0x27fc37d424d897a 0x1d2443d87e10ffe 0x1f321b0c01110b2) (w 0xd82241c011116a 0x2dec51144f38842 0x443cf87cd0de2 0x16a62e087e089fb))) (q (q (w 0x108427e84f30e92 0x13f611686f689e7 0x1706453889b0f41 0x7e647681f90fd9) (w 0x119a2f4c011144d 0x11e40ae44678022 0x1a841b986691492 0x1e1413f8c370c7e)) (q (w 0x19722fac7950e12 0x1ea22fcc0110b4a 0x442fc85fd8d62 0x2c5c4ae89368c13) (w 0x9a45cd465d8022 0x1dc21086090d53 0x182621080ff0bea 0x2b437180370d75)))) (q (q (q (w 0xdc60c40ad8152 0x1cc05686df0c62 0x17f600885fc815b 0x17d430486a9015a) (w 0x2e522fac42101fe 0x14f434c4609947e 0x281457a87490cd6 0xfac5cb46998622)) (q (w 0x2ebc2fa83a913a6 0xea440445f5888e 0x19742d282a88d63 0x1d06093873e8cbb) (w 0x184432e87ad0f4e 0xf2c03b80110b0e 0x112c2808019172a 0x13fc3588baf088e))) (q (q (w 0x19765d784470bea 0x1eb43d380770e81 0x445ca83cb015a 0x17d427f86b10cba) (w 0x1bc22fac447175e 0x28340a4465d8152 0x1c4413f84210e83 0x1d4600885f50f3e)) (q (w 0x140400c865d0c25 0x1c443cf827f0ea2 0x442238baf0bea 0x197600886988beb) (w 0x10843c586998f2a 0x12d4353475181fe 0xd5c54346a78792 0x151c2778c0f0d6e))))) (q (q (q (q (w 0x1a842c285830a92 0x1ffa35bc011105e 0x41415f86b70cba 0x26bc13482891896) (w 0x292406680371722 0xf2c03985030842 0x2e5452b8447172a 0xfac35346b7888e)) (q (w 0x111c35b87898752 0x121435886088d6f 0x17d43a88baf0d6e 0xd5c5314609888e) (w 0x5241418ae1098a 0x1a842a4854710d6 0x20bc57a83230ce6 0x1e2400c844b09de))) (q (q (w 0x1c445d784210a06 0x4422387d90faa 0xf2c4a284b08293 0x1ac43e9844b10ee) (w 0x1f5406187750292 0x17d45d786090fb2 0x1ba20a4c011088e 0x21dc1e5873f0442)) (q (w 0x1e643c9876d0022 0x1612258c0110186 0x151c57986171886 0x1c6426284c70a92) (w 0x20fc41987b50e86 0x1a3c48c86a10e7e 0x1be2304c011105e 0x198a35bc221198e)))) (q (q (q (w 0x69c3be86c506ba 0x197c23c8c4b0d6e 0x1ade0088183113a 0x1adc275825d0a65) (w 0xad42e78489050e 0x1084304820f0572 0x13944b8820484bb 0x9722e7c783193a)) (q (w 0x17bc51f85cf0796 0x140400c83230b0e 0x2ebc2258331067a 0x2e5400884470186) (w 0x112c07f85f50962 0x111c0a484ff0d62 0x64c6a74149975e 0x34b4367882706ba))) (q (q (w 0x12c613f886284bb 0x2a6a2e7c88b10c5 0x2e541f88a431032 0x111c0a483f1175e) (w 0x1b5c07786c48293 0x1b2418888a0888f 0x21844b345f58f52 0x1ac6462878c8c13)) (q (w 0x1e2a279c37309e5 0x27cc5e246b79982 0x19b4350815d0afe 0x9f4321888d11ee) (w 0x13bc188863f081a 0x30f4348463f8022 0x2aca3a8c4410886 0x21ec33986a11646)))))))) (q (q (q (q (q (q (w 0xd64277866f0cd2 0x1d140ae47898022 0xdcc3a8878d0f12 0x1e543c287990c7e) (w 0x1d1624e84210f22 0x2334303886f0cf9 0x1ffc3d48a05105e 0x1d243db87470fd6)) (q (w 0x12542978b1305d6 0x1e2600883730842 0x1fb43d2863f0fe9 0x1ed60c88b568c7f) (w 0x1d4624a87890ea1 0x321a3c4c01111f1 0x1e2413485fd0b4a 0xc0441584b901ca))) (q (q (w 0x76c21084751776 0xb8c3a884410a06 0x18fc0088c3d1626 0x29241b9849d0842) (w 0x2a2a2fec4410ea2 0x1d442fe89f50912 0xa3c53682668bfb 0x140c353852f04c6)) (q (w 0x18fe07f81490e8a 0x1ea2353c65d0fc1 0xebc20047518cba 0x1d142fe88250c7e) (w 0x1b8a31fc0ff0292 0x229c05a8789806e 0xe3c353875106c2 0x18fc4e98a4906e6)))) (q (q (q (w 0x3fc21087450bfa 0xb8c39a43618292 0x290c2948b130996 0x110c1f881d70d22) (w 0xa8c4bc41d78882 0x19a443d86730d1a 0x25b2171c3590cde 0x17f63f0815d121a)) (q (w 0x6441ac82e30b15 0x1e143c681db02ba 0xeda171c0110f2a 0x44518463f9636) (w 0xcfc571863e8cd3 0xb8c504849512d6 0xd840eb850308f2 0x18fe21080ff0292))) (q (q (w 0xb8c31f852f04c5 0xd840eb850308f2 0x18fe21080ff0292 0x184415389570f51) (w 0xb5410786690c56 0x14bc29583c90aea 0x29b401b82671056 0x11e42fe8073019a)) (q (w 0xb8c266801103b6 0x14ae210847901fe 0x14ac1e58ab10bf9 0xa3c1468c4b04d2) (w 0x75c23c82e30c7e 0xd8421080ff0292 0x231433c42e38a06 0x1e143c681db09de))))) (q (q (q (q (w 0x25b2295c0110f2a 0x2e6c29545cf8b9e 0x173a2fec42103ae 0x18ae3f087a1114e) (w 0x4423488d10be9 0x17d44ab85a88beb 0xdc415862b06b2 0x76c536826710c2)) (q (w 0x17f414782690022 0x16a621081d70a56 0x160a2fac9270009 0x3940ba85d1119a) (w 0x20ac266853d0972 0x295c01b80050a62 0x76c5908609078a 0x2e6c134828f0022))) (q (q (w 0x1114167852b0b52 0x75c28182e313a6 0x52407f842106c2 0x1d7400887b485c7) (w 0x1e7c3e88c3d0a06 0x156c3ec43618faa 0x1f5421083610f9a 0x1d742cc867886c3)) (q (w 0xd840eb87cd0a06 0xb8c3cf87d509de 0x1a62171c1490842 0xb8c21080ff1982) (w 0x60c55143618292 0x1f4461e82b708ea 0x1f6449080110516 0x10841b0878b0faa)))) (q (q (q (w 0xd86171814901fe 0x19cc1ff88d716c5 0x60c08e8979117a 0xd6468382b7056a) (w 0x349c49e43c58022 0x9a4149858b117a 0x140c5858d07078a 0x1e543c6831106b2)) (q (w 0x1adc0eb84211982 0x52407f82e306c2 0xd3c61e847485c7 0x23dc559850f0f1a) (w 0x13bc25e840d0c86 0x1e543cc87930622 0xd8600884210f22 0x160c3a38af30ffd))) (q (q (w 0x1d2417581050b0a 0xafc58986c1119a 0xa3c2ab81f9140a 0xdcc2108269051a) (w 0x4424289d31492 0x29241b983611736 0x3fc171848513a6 0x13cc52441f98292)) (q (w 0xb8c24289d303f2 0x52407f83611982 0x12144e98a4906e6 0x9a43a041f985c6) (w 0x1e2c5cd80110842 0x19720fcc0ff03f2 0x2b5215fc7950842 0xafc282803b0302)))))) (q (q (q (q (w 0x32215fc2e301fe 0x14f41cb4361828e 0x10841f88b1315ea 0x7e415f87d10faa) (w 0x28721cbc0110292 0x2ac453188cd097e 0x13bc3e787b1140a 0x1f34191801106b2)) (q (w 0x145c2108397088a 0x1f4c3ea855913a6 0xb8c24281f9057e 0x10844628b0e83f3) (w 0xafe07f878d0f32 0xdc44da884d0c39 0x7942a3857b097a 0x13fc33e8c970f26))) (q (q (w 0x233430386730d1e 0x1db410d8a05105e 0x1e643c3878f0e52 0x14040fc41e58022) (w 0x1e1421081e485c7 0x1dc3c88b1305d6 0xafc07f81f90292 0x24f45b8879283cb)) (q (w 0x30c26184ff0eda 0x7e40a48c3d1626 0x440ed80ff0f22 0xea41d7806c857f) (w 0xf740c48cd480db 0xd6455886630aaa 0x114c03684450646 0x21ec339868f0cbe)))) (q (q (q (w 0x1db442c882f113a 0x13fc3c68793023e 0x76c0f282bf104a 0x1e3c3c3879905c6) (w 0x7e407f84210e52 0xebc173406d8022 0x86c40a41e58752 0x9a441582a6857f)) (q (w 0x30f45cd84c30b4a 0x4441786071626 0xc4c028808e872f 0xdcc206840f040a) (w 0x239c16a82e10792 0x1e9c3d6876f01de 0x197c1cb872d0f36 0x281444e86411112))) (q (q (w 0x4461e80910842 0x13fc03680ff03b6 0x440a481f905c6 0xad44d785b080a3) (w 0xa2c261808f856e 0x1b461e8b1300a2 0xad2028c14905c6 0x7fc3d2820f0516)) (q (w 0x6bc44e8889057e 0x1fd445584bd01de 0x1443f4877b0ec6 0xb8c03681f909fe) (w 0x2212028c0110292 0x7e402884ff00ea 0x5180da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073931),(3,1026919682631073939),(4,80274013634576),(8,95),(9,117660630597718),(10,954875282531164297),(12,1094498417932353582),(20,1089991520709599371),(22,846775697603272850),(25,869294244422115472),(32,114856882069391935814860860),(40,74962366947158258498592859),(41,117660227911766),(42,916177787583101432530488442964),(44,85771571175457),(48,837755296960430113),(49,8458052024947925037261734990290969),(50,869296994879168658),(51,8043600124601765904416),(53,14698561629),(54,9150679556780054995130),(66,1441187618913452079),(71,9150454358654328357008),(75,1859759),(76,2028404386284037923462673126735878),(82,1013422628717961364),(86,118207969501217),(94,9799024675),(97,136352395354206),(99,9187347847351838892209),(100,11476811914),(101,12013682826),(102,15234908298),(103,14905419600110310195234),(104,11342594186),(105,11611029642),(106,12147900554),(113,194621209362531),(122,10846928735012546469894),(123,10847144912192706764806),(127,1094496220117393467),(128,126455515512999),(129,413),(131,69521647356570215791648968),(139,136905439715529),(140,133605428519127),(141,128108541313191),(143,869295339906777135),(146,15638143161),(147,1116998272918487097),(155,2170465435547780508135207559380998),(157,247605539200129040543652315146),(158,2150183021712667094620374800023562),(162,579410950266148948882554740762),(164,1094496220117393564),(166,102266259734699),(167,1053937981860438154),(174,199018786078811),(178,103371644061172647825440855),(183,1360122824748253222),(188,1035907085977919535),(212,1117010367815032890),(213,8634058116778422698043),(214,118210386018368),(218,963875879145185297),(223,36272091640008663909163026),(224,11289920815357093109778),(230,1094498968963309715),(232,9187514482735061278822),(233,1089971177462849682),(234,106114617548957),(235,75264598429085712781074589),(237,11677712430),(242,1035949424760234184),(243,1117012562409168989),(246,73450582456316567458594962),(250,120960507420812),(252,1094503367144325335),(260,284382826316084952122706882718765975769634922863804445),(279,1053959968669909081),(288,136904567161014),(289,129205167022226),(291,136351858475181),(292,1116998272986267786),(294,1657391190238568465),(295,549957784193497929607120731413282958934050),(296,58830046847035),(301,950361788171845811),(302,8043428991664350683174),(303,103366643761203),(331,14021182926792185053264),(332,1121502422369714342),(333,1072111691360831840131811246127),(344,1711434386102722589),(351,1042418959786412277015595376678),(352,128652659531882),(354,14794739153262386675778),(364,75264635376620353927921863),(369,1094496220117393583),(370,1117016417009008840),(371,1035946675981140168),(372,2028448958774950037906251193794577),(377,34714767381633774185717547384786136761868587696162),(381,14564376775),(382,133606300934359),(385,1053921484756230177),(388,15705358383),(390,247615514129579596624601300998),(395,1117019163706794078),(397,1013430326776144011),(399,1117016417008943248),(402,1630361895557636173),(403,616567892525645087610410557597),(406,1117015863359905820),(409,616567892525631574612639416535),(410,9187577560622870315190),(416,1008892084880941117),(417,13208332681419566800943),(419,9187573052623585460403),(432,102816082649234),(436,9187505493132019638417),(439,963856088674541596),(440,1657391190574424112),(443,8929278094399113412746),(447,12953550897),(448,1121521666641600657),(449,12470512453668838203410),(454,35738087718944),(470,990907927035551884),(475,846775696529440908),(483,136902151102633),(509,963872581348958266),(511,106114483200145),(517,13282196222757367849000),(521,14831853656),(522,1053928081825734689),(526,120960977551443),(530,8928926755895965884507),(542,1026941125121343645),(543,940939013525358918276846411805),(547,8486322008206566809616),(548,106394622693011817426042912),(551,1585320401255530513),(552,1540284404713799705),(554,12323479010000729989200),(555,981870486714064929),(556,3394610777814538207261),(563,1585320401323098144),(574,194620672491619),(575,194621209395299),(576,16242262243),(577,9150593986729410773024),(578,15705358563),(579,16242229475),(580,136355885326525),(588,15906472108),(599,136903694753961),(600,1441187618040840221),(601,12349530250),(603,869295895434608808),(609,123709555286161),(612,13282196222757367775272),(615,128108541313192),(616,226506375036945),(622,1630361895087595567),(623,3948017612971301003293),(624,1612355193965133894),(628,73753441172578524005286035),(634,1089998668676251814),(638,125902202085433),(652,1121529912375042229),(656,13651113095330339184727),(672,136905573081177),(677,9187568541327712297144),(678,13724918087124272185396),(681,9187568546273367064743),(683,1117026313418735794),(685,66527634923612),(686,114861530212022954393804848),(694,32341164021669329658839087),(707,3539038),(708,14351864145614343323654),(709,481935743032721456),(710,481935743770918938),(711,14315123789751604543522),(712,2312442300355490579888528234397714),(713,14942159955973048975366),(714,62481180615058268016418976167618871343),(715,15089887040847405711394),(717,1094498418939207836),(718,864744460742484032),(719,3948026603128125538351),(720,3547451),(721,58827831894033),(722,136351656190009),(723,166579770155046),(725,3514641),(726,3547409),(729,3514649),(730,3547417),(731,13208337187767973240879),(733,3318049),(734,14647165183078376472610),(735,614054529363309102598229131288),(736,123158188392481),(737,963869287847886934),(738,3187043),(739,601709891971126391396179304648),(740,3186983),(741,522480785271013458),(742,36271648796553706417479720),(743,3948017598677716951072),(745,11585037196439035723823),(746,1026919682631098536),(747,3468348214512737181738),(748,468418344933253158),(749,102816619585674),(751,136901546647641),(752,15369650290),(753,3285347),(754,1116998823077920948),(755,1121521666642116753),(756,193520556802136),(757,1089970077414260850),(758,22415155274),(759,3547447),(760,64684652643872754857623598),(761,3350841),(762,8412557569709195894923),(763,423371354281492506),(764,1116992767508578336),(765,111829881547431942942285874),(767,95667175825457),(768,297137347494716228791800496162),(769,3350845),(770,9799024741),(772,1094503364862263434),(773,1711426688447422493),(776,3547457),(777,423374103127646240),(778,2028456387322249135360833805762570),(779,14942313105852063088706),(780,126453636218982),(781,133050705985650),(782,15052993570294320398402),(783,1657384043010334767),(784,869295894897729693),(785,423371354281426970),(786,8929093430319905046642),(787,7181394000),(788,3514703),(790,3187027),(792,85771705991196),(793,3023191),(795,136349240926328),(797,3514711),(798,423374103060561962),(802,3514715),(803,136349240868984),(808,73148646153823890047664332),(809,128652659474538),(810,70730425426549530570391599),(811,911191878703055571515830378599),(815,3449191),(816,136901546647657),(817,544992186069549104),(821,3416427),(822,3481963),(824,12322906983029065572432),(828,3984933619667015426080),(829,12952510513),(830,63144820470468388544544095762658066466),(831,2434178864865468816020628893401122),(832,9150454357554816778396),(833,3416435),(834,3449203),(836,297140974714950986839901093940),(838,193520556802080),(841,299612622926008835875686055961),(842,1414180314733232157),(843,14020070494802197045277),(845,53332488683552),(846,12483764403),(847,14315123807345938333762),(849,1121523315305275561),(850,9003105606939157643476),(852,1531965),(853,1089990971021205705),(854,11806208971389616259097),(855,123709555384477),(856,1008911882129981473),(857,15101296721),(858,3473502),(860,981863890114289680),(864,1026919683100868776),(869,9150593984536695742522),(881,9799024664),(897,15101198429),(912,12618563858738187001926),(913,869297544769167533),(915,100065357152310),(917,1121529363693240532),(919,136904768684149),(921,15101296841),(923,119856566452314),(925,123155101335648),(927,544992186069614648),(932,58830046847058),(934,1053958323832209555),(938,103916332499115),(940,74961665921321318558793817),(944,1121530463204868153),(949,3468280650622654742545),(964,9799082008),(1025,1094495120471548102),(1026,1008901983707070513),(1027,105564794388529),(1029,1121530463070650568),(1030,1396182411850997801),(1031,125359158403281),(1032,129205569806509),(1033,3579082717203257483296),(1035,1117019166458323040),(1037,423374103127654432),(1038,3449209),(1039,5387097863740195086361),(1040,66801195268999683409158331),(1041,106115422830749),(1042,123160135155913),(1043,3383599),(1044,202317119627341),(1045,105562780344367),(1046,1693419988130259032),(1047,3383390),(1048,53332622934048),(1049,544999332895195192),(1050,53332488618016),(1051,436900846807679008),(1052,12349530257),(1053,3481959),(1054,4243233078744483151910),(1055,544992735825428536),(1056,544999333499224152),(1057,1026944424595751069),(1058,4464580488031405129753),(1059,123159664599129),(1060,1026940026280878283),(1061,3023183),(1062,24696913997),(1063,103916131229862),(1064,481929144553570351),(1065,80820614930486),(1066,183625354846295),(1067,1441187618644942880),(1068,3506270),(1069,12986944728738331566097),(1070,1360145915297792047),(1071,13577348622738778431536),(1072,133603213598858),(1074,1441187618846343216),(1075,3579064714900986708000),(1076,1711434386102509621),(1077,1657391190573965353),(1078,269896318663053224869189976098),(1080,247615514018863101733507317766),(1081,125359426863323),(1082,117657543196758),(1083,15101264077),(1084,136903694680169),(1085,3514721),(1086,2892097),(1087,29319808793399880902377504),(1088,3481935),(1091,11437247068317392617499),(1092,3449143),(1095,3416379),(1097,105562915291200),(1098,102264380407866),(1099,851282596235452572),(1100,869296995013394588),(1102,3440734),(1103,15906513089),(1105,3481903),(1106,292764765259087904),(1107,123154966519841),(1108,166583260119100),(1110,954875284611547274),(1111,13355929156955450859567),(1112,14429536280),(1113,56628540203050),(1115,3449175),(1116,3088727),(1117,12953518129),(1118,837768498281513018),(1119,1504258906699464711),(1120,864787345521254433),(1121,3547439),(1123,810734254388510781),(1124,9150548936445525671993),(1125,2892119),(1126,3416445),(1127,16309330098),(1129,31133308234819710382112815),(1130,1612398074918617126),(1131,3383631),(1133,1121521666642018461),(1134,8486484121853924925523),(1135,8929260079443331440723),(1136,423374102322216989),(1137,8486340029205837258813),(1138,1121523865060548665),(1139,1612355193964904486),(1140,9150593986737598595169),(1141,8634085096041432768608),(1143,517970588104065111),(1144,842273747780321437),(1145,247606446115881703097323814922),(1146,16711983288),(1147,3481969),(1149,123159933321309),(1150,15906513068),(1151,11585037195888474431514),(1152,103372086837062067309707351),(1153,3383667),(1154,128657559011466),(1156,8486484158686758821927),(1160,851282596570955932),(1161,1089973926376104075),(1162,1094425293093298205),(1163,12550873269),(1164,206716307021912),(1165,1053921483749416976),(1167,601708682971479263127449272524),(1169,2028404384168011861222355525255174),(1170,13872496542762679066649),(1172,1360145915297783846),(1173,1008872843427455033),(1174,963817603619823671),(1175,1666398390298755122),(1176,13651135613327402033207),(1177,2028481148842970340628111674376226),(1178,810742502202146832),(1180,12550553738),(1181,13355960682153648021546),(1182,837748699420827695),(1183,111829918476942290041921591),(1184,9150454357554816745628),(1185,1711434386572542012),(1187,1396217597028425783),(1188,3121467),(1189,15369437304),(1190,8634112159971199967296),(1191,11806461178466844147744),(1192,183625354764368),(1193,1693419987257720888),(1194,1666466560019808306),(1196,2398324455052692160537),(1197,2434178864865653283477311055216692),(1198,4464535439940503592992),(1199,9150598490337225965712),(1202,53332421574688),(1203,1053945129088696458),(1204,8301971678660090011788),(1205,1121521666105204940),(1206,208914390679612),(1207,1914089222441615402),(1209,911160442019496553499058372642),(1210,1121521666642108633),(1211,133605361377482),(1212,202317320814640),(1213,136903694032953),(1215,1058469622188753101),(1216,864776894657568827),(1217,1026942225639629000),(1218,14698561741),(1220,136354543091917),(1221,15089887047995372142626),(1222,1026944424662982860),(1223,199018785882154),(1224,1121521666642092236),(1225,1090000867967975467),(1226,1090000867967975594),(1229,1026944424931451080),(1230,13872496542762007986201),(1231,13872496542212252172313),(1238,12953493680),(1239,106115020210320),(1240,8670992152169519997106),(1241,32946327961798488759795746),(1242,15089887047994768236578),(1244,1657384043480096815),(1245,136902151209143),(1246,133603213631658),(1247,74962330076133125312413752),(1248,1612345298024849446),(1249,106115422855338),(1250,990908480281485469),(1251,8485795039221945589799),(1252,145657470096019569166547280476480911769634),(1253,133603280773301),(1254,423388948615282714),(1255,8412692693640197341324),(1256,864790096045736000),(1257,133605831188693),(1258,133605831172309),(1259,12148138130),(1260,123709823754385),(1261,544998783139381304),(1264,120960977576075),(1265,84629271881429189285584913),(1266,2028466291749516060052333485178886),(1267,1441187618644819997),(1268,199018786078794),(1269,990898033444233364),(1270,73450656238788712510881960),(1272,8929264583050610270409),(1274,1099011914909311159),(1275,1504261105521393734),(1276,1657384043413250121),(1277,202317388120161),(1278,1094503914618151051),(1280,106115221495953),(1281,126455716888743),(1282,3407966),(1283,436900846807285789),(1285,129207382007947),(1287,63778922938460),(1288,51680805052466),(1289,32644576221327636767703069),(1292,423370803921633306),(1293,544987235649732633),(1296,1094503914618118315),(1298,1121529913046376658),(1300,15101239504),(1301,1585320400987529296),(1302,1035945570160394329),(1303,64684505060910222651138134),(1308,1121520017039089872),(1310,208922041221180),(1312,133605361270931),(1313,16711983320),(1314,133603213525139),(1315,106115422896285),(1316,1117026313418997970),(1317,74960116241692341310070841),(1319,15101296729),(1321,188023401283671),(1322,3984920108318981578781),(1323,14631510227),(1325,120956816359563),(1328,810742502202245148),(1329,58830852178000),(1330,4464535439940503601184),(1332,123708816728209),(1333,136905572950073),(1334,128654538801323),(1335,8633567165039774171176),(1337,145657470096019569166547312004427082432546),(1338,9187568547375831818456),(1339,58830180974640),(1340,9187573047126564462797),(1341,133605361377485),(1342,13355924648406880313355),(1344,133605428519059),(1345,1855549574715605080),(1346,7121289988148416364689),(1347,15200986377992186560592),(1348,1666466560019677234),(1349,133603280773303),(1350,869295894830579856),(1352,2028466291749552949036331521163270),(1353,247615514129584100224161562642),(1354,1666466560019808338),(1355,1441187618846343200),(1356,36573585135079580034859040),(1357,616567590294190183953049755848),(1358,12953518141),(1359,14905509701243808317480),(1360,202317321011280),(1362,14020647011079904788537),(1363,1540294300586934359),(1365,136904567431383),(1366,1441187618846277664),(1367,118761684885575),(1368,6510313560),(1369,202317321011297),(1370,13873608934620693921833),(1371,208914994782300),(1372,1711434386572664924),(1373,74962366992199753001500882),(1374,188022394642439),(1375,1121521666642018508),(1377,1062978719843696715),(1378,14021182884461054394413),(1379,8412584596254762442891),(1380,134705812611288),(1381,1121529362149638288),(1382,136355885252797),(1383,1089975025887764626),(1384,8929066404873313271954),(1385,1089973926376063122),(1387,129205234262155),(1388,1855518784363036704),(1389,129207717552333),(1390,111829881506892948957519927),(1391,2454441459872115170893593149980697),(1394,1121523315305357481),(1396,9187568541327712329912),(1398,1121529363692978356),(1400,1121523863249158325),(1401,36574323072387726801436706),(1402,63778855829596),(1403,1116992769656299574),(1404,1117010367546597430),(1405,1053962166686457949),(1406,129205167079599),(1407,819708462119526429),(1408,819690869933482013),(1410,1711427238203187229),(1411,36574027906474746008993826),(1412,129205167079563),(1413,15033810990),(1416,14020966698481915174944),(1417,1026944424931295389),(1418,819754099772031030),(1420,105564861513792),(1422,106115221594269),(1423,7121294492848293650486),(1424,1121529913046163637),(1425,7708187195749282681807231766986832),(1426,7121294495598012334134),(1427,14362787979),(1428,8117486213077782364298),(1430,127005807689782),(1432,9003105606937009922230),(1434,1466506),(1435,238047489024042),(1437,1711431637256339501),(1438,1878064824006098994),(1439,1094498968963571890),(1440,16617053857906804222948496783427518481),(1441,9150688559029829476539),(1442,3947963555482121273361),(1443,119861196963930),(1446,8929093429220057890962),(1447,423364756406353958),(1448,11437499272096421175334),(1449,15906611372),(1450,837748702038147105),(1452,12282052694),(1453,1089991520709853330),(1454,101167352037514),(1455,8486511180284925698087),(1456,1414162722278776874),(1459,1026944424595849361),(1460,202317119225873),(1462,1035945574924869696),(1463,995415378779332754),(1464,463922442357047343),(1465,123154966773841),(1466,134156727500975),(1472,282281160255261575416230772770),(1473,12617998483),(1474,100953939833754847493619766),(1475,11745247248),(1477,122407096840672632358789126),(1478,119857237205085),(1479,1089950282781990928),(1482,1013429777423040668),(1484,846779546699473066),(1485,1540283),(1486,8486321992267675230262),(1487,99517682008208),(1488,133605361377419),(1489,6715263390865646919705),(1490,106115422945461),(1491,133605428519125),(1492,15101198425),(1493,128657558495370),(1494,15705268371),(1495,121510666248348),(1496,123709689503900),(1498,136902151110825),(1499,15100256345),(1500,15100223569),(1501,1026944424327389329),(1502,1121530463070388391),(1503,15101263953),(1504,1657391190507315248),(1505,1896078671618916402),(1506,4464639043075850993704),(1507,13355929156955920621615),(1508,16617317566374386972368886743372480518),(1510,3579091724402445123609),(1511,15369470010),(1512,517290349550164463064228655564797193322530),(1514,101167351873674),(1515,136354474958935),(1517,14295900304),(1518,136354475982937),(1520,9039773892012980691111),(1521,1049465171511795922),(1522,1053965472469172313),(1523,1089994262777110615),(1524,564558995374088326893951664273),(1525,972895731106586825),(1526,1053941280395296874),(1528,1044958273215070297),(1529,123159396450397),(1530,7121262966551994310710),(1531,125359426855069),(1532,1026944424528707788),(1533,564568667813847565138505597096),(1534,8412728729038447386839),(1537,127005807263790),(1538,129204830519342),(1539,13208386729564038815782),(1540,702640713217318993),(1541,1121529913448792245),(1542,119860794843274),(1544,9187577528183787217063),(1545,12282323082),(1546,15100256337),(1547,12952510521),(1548,702640711069343769),(1551,1117025763930816617),(1552,1117021365884239977),(1553,1035926881885814886),(1554,1121529363625943209),(1558,103371422700298190545748056),(1559,7707615266241616572059408075653154),(1560,940871003257457556479508021282),(1561,1089988765688963158),(1562,1630361895557619754),(1564,114856586903472356006215745),(1565,128657893728352),(1566,8412728729038313152669),(1567,183625354764305),(1568,133055605555339),(1571,136355684065397),(1572,9150675030637351862389),(1574,8412557571359201657000),(1575,1026919682631073959),(1576,133050571571281),(1578,1116992770998689846),(1579,13208413755560050876486),(1580,1693419988130259000),(1581,1099011914909573335),(1582,129207314825355),(1583,8412557571358597644445),(1584,12323542060399070216279),(1585,16617317549041412627748213487919570978),(1586,202317320552465),(1587,12618117945200271351833),(1588,136903225057464),(1590,14697603155),(1592,544998783139414076),(1596,1026919682966642856),(1597,1396179110363332663),(1598,1094495120404078731),(1600,136904298914000),(1602,108203104088588605979025455),(1604,98967590600728),(1607,1950117466483327023),(1608,1008926170479853643),(1610,85771571437601),(1611,113648177664765879021682744),(1613,1117021357562339383),(1614,9150620988537844391975),(1615,1094495120404390089),(1617,1089991520709394571),(1618,8634112112688173015079),(1619,96722699510146236577939504),(1620,1630361895557357615),(1621,106115489980561),(1622,233653133828176),(1623,1099011913835569335),(1624,106115422855313),(1625,58830180712465),(1626,14942313113000029519938),(1627,2434178864865468816027776591470626),(1628,15052993577442286829634),(1629,247607957310063223079140941863),(1630,123314898185690955624579138),(1631,6490985156112635803088851235733536),(1632,12953542813),(1633,123617129618052973334986786),(1637,1008923970047057953),(1638,8633724777281293246507),(1640,1914089222441812010),(1641,123155101392992),(1643,940899114509532887177159778390),(1644,58830449524778),(1646,8412728726288996737169),(1647,1026944424595398801),(1648,202317119365137),(1651,963849491604750369),(1652,7708172336237054321208571025776666),(1653,963817603619627037),(1655,170435509936178),(1657,8265105162623284125713),(1658,981883686357368922),(1659,7896075762190894997590),(1660,2028481148842970340620963707944994),(1661,53332622901280),(1664,57180913262609),(1665,10884029392041627942946),(1666,1121529912375124149),(1667,136902151151773),(1668,4243174508307478405146),(1669,423374103060537376),(1670,1441187618846343215),(1671,1116994968679555130),(1672,108211921663782136115421222),(1674,106394622359719606276030496),(1675,1396172513025081391),(1676,6641602578040792817697),(1677,166038134448170),(1678,170436717895718),(1681,128657559044278),(1682,1711431636585504828),(1683,136902151053457),(1685,1035883995898519639),(1687,6510305368),(1688,119853277749272),(1689,981863890114289697),(1691,8929075414271926919334),(1692,114857103538439095277240380),(1693,6789212565475876470904),(1699,71335294344911141041684618),(1700,1089950282312065105),(1704,599232499111769452597506064552),(1707,1657383493254381585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c14684e50aad 0x2884275428d84c6 0x1004173828d0a5e 0x111419e833103ca) (w 0x2094036814903ca 0x144036c1f909fe 0x76c0c88b7080a3 0x443b687850a02)) (q (w 0x76c49e8b70851b 0x154411f88bd03aa 0x130c46d833318d2 0x3fc3c9876d051a) (w 0x290c58981d703f2 0xa36008814907e2 0xf240a5852d04cd 0x236c26182f9007a))) (q (q (w 0x290c58981d7064e 0xa340ebc2e307e2 0x1dc0a481f900a2 0x1084358868c851b) (w 0x3fc41786490f1a 0x13aa170c011051a 0x202c1c785290486 0x229c40d424385ce)) (q (w 0x9a406680370bfe 0x441328a4509d6 0x4a40c88172864f 0x161c46181db064e) (w 0x2ac43d043278022 0x90c1e58421064e 0x2d410c88128487 0xcf41218050864f)))) (q (q (q (w 0x111417085010662 0xa3441284ff03ca 0x231c2c1424383f2 0x202c1c7853d0aa2) (w 0x28141e588cd05ce 0x3fc210878d1562 0x794222833f0292 0x144146882509fe)) (q (w 0x90c660801103f2 0xed440540518292 0x12f4261825c83cb 0x13fc3ae87d301de) (w 0x52461e8b1305c6 0x1443ba87d103f2 0x1b602887d900da 0x1e2c0fc81d70291))) (q (q (w 0x1b6028806d01fe 0x1d743cf83270de1 0x1b43e684210a02 0x3304028877503f2) (w 0x3fc028878b0292 0x1d44fe873680db 0x3940ba40758f16 0x3fc03a806c8293)) (q (w 0x2272028c05103f2 0x44532406d8022 0x3fe008895c80eb 0x20c20ebc35d0bb1) (w 0x40c32441f98022 0x97600889cc8487 0xa3634b89490d29 0xb865898c3d13e1))))) (q (q (q (q (w 0x11aa171c0110775 0x4442d43318022 0xcf600884108667 0x11a21c7c0110819) (w 0x4423243978022 0xeee00883be8753 0xef21dfc0110781 0x441a443bd8022)) (q (w 0xd2e008834a8693 0xd321a2c0110689 0x44470434d8022 0xf1600889da8783) (w 0x2842200c0110d25 0x4450d440d8022 0x10460088832881f 0x2812222c0110b0d))) (q (q (w 0x4442c44538022 0x11a600886b488cb 0x10fa235c0111431 0x4452a443f8022) (w 0x13ce00888be89cb 0x1c82294c0111425 0x440ed452b8022 0x14be008883683b7)) (q (w 0x298a298c0110c79 0x4441e45558022 0x161e00885ca8af7 0x21022ccc0111799) (w 0x445c245a98022 0x172e00885d68b63 0x31c22ebc011141d 0x442fb45d98022)))) (q (q (q (w 0x17f60088cb28bef 0x33a2315c01119b1 0x442cf463d8022 0x18fe0088a768b3f) (w 0x206a320c0111a15 0x4459146438022 0x19a60088b4e8cbb 0x234a337c01116e1)) (q (w 0x4431146918022 0x1a4e0088d148c47 0x3422309c0110c25 0x4408f46978022) (w 0x1a6600889be823f 0x2bd2353c0110e7d 0x4468046b58022 0x59600881648d6f))) (q (q (w 0x20fa224c0110891 0x4450347218022 0x30e00880c28e6b 0x1daa18bc011062d) (w 0x44480473f8022 0x1d160088cfa8e83 0x198a3a8c0111531 0x23c42fa40118022)) (q (w 0x198e31d83ba8beb 0x14da3b1c1c51a75 0x10ac22c453794ae 0x1e1413c85d288b3) (w 0x1e4a3b5c7a90e16 0x1f1a3c3c71904f2 0x1ef222ac31108aa 0x11ba3cdc7d312a2)))))) (q (q (q (q (q (w 0x56c300454b8a96 0xb823d2c5150a26 0x76a170c7f10876 0x4d42e547b18a06) (w 0xbec25c45cb8622 0x144a351c4cd0d46 0x192433983970656 0x21e4288432b86be)) (q (w 0x20041f386fc86bf 0x1ede210896c8f6b 0x1802404c27f0e39 0xdc30d48158226) (w 0xf5412183a89033 0x2cc40c86da8487 0x10643eb481b8dfa 0x2f9c55884210846))) (q (q (w 0x206c039805d0f92 0x69c2f5481b88b6 0x20961ff8b1d0572 0x20be02282af0139) (w 0x16f465d818902e5 0x228c2f781b10406 0x20c62348445081a 0x1e5a419c09b0095)) (q (w 0x17ac082828b1062 0x1e0441782b7135a 0x20643b4805700e2 0x1d2c3dc87ef0072) (w 0x16e4412820f07fe 0x24440d829f0176 0x1a846174825807e 0x414417c1030822)))) (q (q (q (w 0x9a414985eb1063 0x1d2c3dc8b1d056a 0xa444188244906f 0x8843a587b904d2) (w 0x20c640086fd0f02 0x17945cf803313ad 0x88441b8831056e 0x2c4c17580c30f02)) (q (w 0x10843f888db1002 0x1f8c37e882508e6 0x17aa418c3cb1036 0x20de0ea8d07078e) (w 0x271241ec2ff063d 0x20f441fc98d07d6 0x209440d87e3106e 0x20f63f88831101e))) (q (q (w 0x203c40d883f0fc5 0x25ca41fc7f11062 0x40c20881df0ce6 0x30c3c08221081e) (w 0x1ee440083fd0732 0xd3c1e586fd0e96 0x1da40c9883105fe 0x20fc41286db107a)) (q (w 0x26441fa89c485ff 0x20c4407881b0fc6 0x264a17fc2ff0fe2 0xd240b983fd8616) (w 0x1f22418c6db0326 0x307c57982e1133a 0x1ee42898b69098e 0x1fc458982eb0e96))))) (q (q (q (q (w 0x9a461842e19002 0xb840c1819b056e 0x200406187810442 0x1ff441881db106e) (w 0x19cc34786a1052e 0x111408186291186 0x1b6c3a587b908ca 0x1fc458982eb0842)) (q (w 0xd3c44f881b0fc6 0x209417f847108ea 0xb8637e881b0fc6 0x1ff417fc4ff1015) (w 0x40c33986a1052e 0xed4210836b069e 0x29c36d8bbb08e2 0x1fc437e82e10e3a))) (q (q (w 0x2bca412c81b0fc6 0x158c28783e9101a 0x1ee43fc8c1f0d32 0x17bc40082210e96) (w 0x40c3478673088a 0x1a8414b87fd09fe 0x30c3c081030ce6 0xd3c2388421104a)) (q (w 0x209640d87e30dfa 0xadc13484190081 0x15244d985130306 0x19cc35084c7098a) (w 0x1ee408187210822 0x1e0411082e10e96 0xe9c40086fd0186 0x20941e5880f07ea)))) (q (q (q (w 0x1fc41a78bbb0732 0x29c36d881b0fc6 0x10637e82e10e3a 0x60c30b83530a25) (w 0x9a414182b7019e 0x15242a389b30b0a 0x19cc35084c7098a 0x88408187210822)) (q (w 0x1fbc40080c30f02 0xcf2412c74b0f72 0xb7c18689e5010e 0x19141dd83bd05ae) (w 0x10e43eb84650c76 0xfc44c887c90646 0x11cc1e58421104a 0x1fbc3f8804108ea))) (q (q (w 0x1c7440d87e30e96 0x11ca020c2e10dfa 0x40c1a786a1147a 0x19f2043c63f09de) (w 0x111408186110d42 0x233422942e184e2 0x20963088444867b 0x1bf405880390db5)) (q (w 0x1da2418c0410f56 0x1043d588310322 0x1ff427f8c1e9063 0xd3c4c8863f0a2a) (w 0x29a43f8847308e2 0x2c436d881b0fc6 0x1eac37e80a90e3a 0x2e6c3cb48378082))))))) (q (q (q (q (q (q (w 0x8b4153886504d2 0x11045dd88db1002 0x40c3038673106e 0x1b6c054871d0fe2) (w 0x1043d586fd0162 0x106418881b0fc6 0x11aa40dc0ed0131 0x2094153446b826a)) (q (w 0x20de553879e9063 0x1eda41ec35d0d91 0x10ac2c5483f84d2 0x14fc45c899c8b17) (w 0x212c1a4484198ce 0x1e9a42cc9791097 0x13fc3d4485b89fe 0x9761bc825c90c7))) (q (q (w 0x59e0b081670095 0x76a09cc13913c9 0xa40a7486f82ea 0x49e2d281268053) (w 0x11ca43cc421071d 0x14040ed48839776 0x222e5f1856e910b 0xefa446c10315b1)) (q (w 0x2094154489186f2 0x2276058873e9137 0x227e291868500d9 0x1454450c1030ce5) (w 0x22d613488309157 0x217a45cc19d0a25 0x217e234888d11ee 0xefa45fc42b1229)))) (q (q (q (w 0xcf42c048c58c76 0x23460c8888c918f 0x114a22ac4550691 0xc4442c48d3967a) (w 0x2366440846890b3 0x25b217dc2fb0aed 0xadc13488e1867a 0x23e60c1863e91db)) (q (w 0x443e248ed91da 0x12ec2b787cb09fe 0xd3c23488f70a2a 0x2bcc1f486a69203) (w 0x13fc2c285830f8a 0x1bbc3e581030d42 0x170c1078105047e 0xadc4d682b904d2))) (q (q (w 0x23b43e389010306 0x1cc45dd8cb1076a 0x203c210834f0f5e 0x29c37748ed8f86) (w 0x1c401b88749203 0xa1c5cd490780a6 0x1f22486c9071217 0xf2c1d883c50a6a)) (q (w 0x1745dd88ed08e2 0x2cd401a88750096 0x48c10787c3006e 0x1efc5da89890f96) (w 0xadc145870f0156 0x170c0d382b90dde 0xec64838cb1121a 0x23b61d88ceb0f39))))) (q (q (q (q (w 0x21d45c185a51169 0x1d6c5ac89910322 0xe401b8a6919be 0xec43ce80130f86) (w 0x11a22d2c8ed0e1e 0x169466548b592de 0x1efa1d8c3b10f3a 0x30a2d2c3b119ce)) (q (w 0x2f6c0fa48ed9376 0x236c2bb846d120f 0x1c443a80210186 0x1f0c37780a70e1e) (w 0x4842d283b10d9a 0x1c3a11bc2370572 0x8dc67b846d9202 0x8de47683b10d9a))) (q (q (w 0x1f0c11e8c7904c9 0xad408e823700a6 0x8dc2f245a5856e 0xcc03c45a58b4a) (w 0x1b342d289010e1e 0x11b22d2c2370762 0x8dc02985a50516 0x1b340da83b10d9a)) (q (w 0xa3c51741b58762 0x11e02389ce846f 0xab20f7c1ef15e1 0x1ab4377428f925a) (w 0x11b611e8c0a8763 0x170a2d2c2d50971 0x14a43ac2870512 0x12b40f748ed9396)))) (q (q (q (w 0x7be0298b2111da 0x160410884330cfd 0x1a840cc89e71872 0x111408186430c22) (w 0x8dc27781510e1e 0x6d439887c10b86 0x1f1c13485590a2e 0x35e06b82890f3a)) (q (w 0x231a11bc6130f39 0x15c429e84ad89de 0x133411b8269047e 0x13fc3e380d70b86) (w 0x6d413485030eb6 0x35e0f780530ee6 0x6d40c8892d1119 0x8de3b9879d0f62))) (q (q (w 0x69c3e385fd0d99 0x8fc15984ff0306 0x1b3211bc0d7046e 0xdfc159c5fd1962) (w 0x170c06b87c700a6 0x35e27f81ef046e 0x165c28886670815 0x223413d88f7042e)) (q (w 0x64431f861308d2 0x1e7427f87c709de 0x1cc43e0875b01ae 0x156424e8773036a) (w 0x7bc11b85c302a2 0xd6431f40d78a06 0x69c48b85c282a3 0x1f1c15982b7056a)))))) (q (q (q (q (q (w 0x9a4381896c83df 0x1efc2fe86cd03de 0x18fc3ce834f02a2 0x40c35081b500ea) (w 0x220c36641ef8f8e 0x2e9c281875b0326 0xa2c387842b0f7a 0x1e7211bc4210f86)) (q (w 0x25b411b840b997e 0x111430881b504d2 0x7bc3e381030d42 0x14c3b980d70f96) (w 0x1e740c887b0846f 0x60c11b84cd856e 0x1dcc06b87cb03de 0x60c266423780a6))) (q (q (w 0x9a466b840a899b 0x7bc11b87bf099a 0x111408186110d42 0x1f2c0298773036a) (w 0x35e27f87c701ae 0x7be50088750569 0x229211bc5ef0889 0x3bc0da879d125a)) (q (w 0x14c0f7875b0ee6 0x1b340c9866e8817 0x102e3ad87730816 0xf144648a9d1a71) (w 0x1f2408186a10f96 0x30940f78a8c899b 0x236c38784b10f3a 0x11d421083cb099a)))) (q (q (q (w 0x1f0c0da805308e6 0x133622286110eb6 0xd2427683fd0f8d 0x64c289863f02e6) (w 0x220447b84451186 0xec43ce43fd88d2 0xd3c1fe86cd03de 0x1dcc0da8053099a)) (q (w 0x1f1406b84450c22 0x1bba1d8c75b0816 0xff63ad81910b32 0x1c3a205c4230d19) (w 0x7bc3668cf31982 0xec43df83fd0f3a 0x7be3b981b500a6 0x23421d8c367072d))) (q (q (w 0x8dc0ff43fd841e 0x1d6c1bf8668899b 0x7645df89728ae3 0xf8415b85e50306) (w 0x15641e283cb108e 0x7bc10787af0e62 0x11a447b87c90dde 0x1f1a2ccc7c501ae)) (q (w 0x8f42ea81430566 0x9942cc87cb047e 0x1f0c3b980ef06fe 0x50e02981ef0eb6) (w 0x6bc26642b38ae2 0x7bc107877304c2 0xacc094814300a6 0x8de11b82028287))))) (q (q (q (q (w 0xf2c42383e90b29 0x1b432f881d0d4e 0x2b7a159c46911ee 0xf140d985810742) (w 0x35c3e48c331a72 0x1a840ff82b30f8a 0x1cc422281030bde 0x83c3ad87730f5e)) (q (w 0x2ed43e5810504d2 0x50c37782af10ea 0x211a159c1ef00a6 0xf1421083cb08e2) (w 0x1f1406b87c90bb2 0x2ed43e582b301de 0x50c13482af10ea 0x83c3ad877300a6))) (q (q (w 0x23443ce414383de 0x1d6c0f7820f0286 0xd641984143836a 0x2e9c39982d283df) (w 0x14040a142b393b2 0x13360c185fc86ff 0x1f1c65582b70d9a 0x2ed22b8c14306fe)) (q (w 0x92c0a1816b0be2 0x1656029857110ea 0xdc42aa819705d1 0xacc3e286cd097a) (w 0x30cc2a487bd01ae 0xac43df84210856 0x1a8466b896d0b02 0x1f2c234810311ee)))) (q (q (q (w 0x1c3c08284ef0b2a 0x15c4134828b10ea 0x1cc43e0837f0f8e 0x14e02987c30f5e) (w 0x50a06bc19d1aad 0x67414741438072 0x1dcc0da81430d9a 0x40c30380530f3a)) (q (w 0x50e110841080a7 0x22d2147c1030d1d 0x108c41a42b18622 0xcf619e858485d3) (w 0x5d40bb8ccd1279 0xf341e9861c86ff 0x1e0c4a9877c8ae3 0x166646c86708b2b))) (q (q (w 0x17c61ab83530c39 0xadc15a811d18f1 0xcc44658aa6823b 0x10c441a466787ae) (w 0x198e33184648ce3 0x6741c6470385ba 0xcf6138833c8e1f 0xb8a398c53f0bad)) (q (w 0x3c425542e393ca 0xa0c2c740f188fe 0x10ac38d42838502 0x1e6410d87848957) (w 0x1ebe49587e48ee7 0x1f0e584814b15a1 0x1f2e35d82210db9 0x8e44dd80c70571)))))))) (q (q (q (q (q (q (q (w 0x4240858080818f 0xe942a640f781ee 0x1a84138833d0b02 0x8401a41098206) (w 0x13fc3fe410b8096 0xc3a68904908f 0x10061ac840090eb 0x1f7a44fc47b113d)) (q (w 0x9a430948a591d6 0x231e1eb86ba916b 0x22dc34d8c6d0779 0x6444bc48c980da) (w 0x224616e88909197 0x1eac41bc8370f39 0x1e8461d89b891d7 0x22845f28ab311db))) (q (q (w 0x2ac4476490183b6 0x23b647d84bb1142 0x1d7c1ac80b50ccd 0x1da43ad875d0eae) (w 0x17d448088ed0dca 0x1b0457681410976 0x120403b85050d46 0x81c10585db018e)) (q (w 0x176c01d81cb0386 0x125c1fc85748beb 0x17d4165849b05a2 0x33821fcc077040e) (w 0x1f4c36b8aa70c66 0x14122bac7a70ff2 0xbee17d84f50076 0x19cc2b989031511)))) (q (q (q (w 0x237c2ba8ce10796 0x15d63d387f90dae 0xfe417d85691591 0x81c10585db00ee) (w 0xf2c38143f98396 0x15d41fc85730ad3 0x82c03b82fb0976 0x81c2ed8037018e)) (q (w 0x1aea1fcc1af0396 0x40c60c867316d2 0xd742c545758c26 0x1b0c3b3875d0e0a) (w 0x40c26886c88b17 0x9a4403858b0aea 0x1b040a08c5f04ca 0x12041fc86a30a06))) (q (q (w 0x31c17d84bb006e 0x82c2ed807711ea 0xfe60e581c3040e 0xc44670835d1095) (w 0x1f1c3ce87bd0d9a 0x31c17d84bb07f2 0x82c10381cb006e 0x1492105c5db00ee)) (q (w 0x23dc34185150cc2 0xb741df86390c6a 0x1b0c1ae84ff0eca 0x1d7401b8379100e) (w 0x2bb217dc7690eb6 0x265427685110976 0x6440818673004e 0x149217dc2fb0296))))) (q (q (q (q (w 0x18ec34288eb0bbe 0x1e7c1bc846500da 0x31c17d87ab0f3a 0x72c0d7820b0a02) (w 0x176c03b82070386 0x7240e580771946 0xd043d041c38bb6 0x82e1ac8b728393)) (q (w 0x1f343f084df0e25 0x2d9a17dc8fb0f1a 0x13bc3d443419486 0xfe628a850f0322) (w 0x2052268c35d0695 0x14dc28c44df85ea 0xae228cc1c50aa2 0xbc428745258346))) (q (q (w 0xf5c1dd42ed85da 0x15464c885768a6f 0x6944dd87631a6d 0x8e42ac82b9034e) (w 0x23ec4b645758532 0xa64182811a8b17 0x46e0e28d0508da 0x716119884f0569)) (q (w 0x1eaa119c1c30531 0xc163d487a7113e 0x1bea2efc1c30419 0x2ac37d45f58432) (w 0x15d606385748c67 0x2a6a31aca4314e9 0x9cc03146398592 0x4f6060813c80c7)))) (q (q (q (w 0x1f0a016c0dd0059 0xb4431c42738006 0x18e10980628c73 0x2cea330c5590d31) (w 0x11543cd466784ee 0xede01083b688ab 0x1ef43678c3f0fa5 0x1a6607285de8d07)) (q (w 0x252c69d8c4f0419 0x83606182390ab2 0x7140fb8c11096d 0x8e415c8161041a) (w 0x12ca0e2c0c31376 0x2c4c061823914b6 0xfdc44c85591296 0xfd406c805b00de))) (q (q (w 0x8e415c81150532 0x30c06381c5095e 0x31e06380c2822b 0x1cea0e2c80502e9) (w 0x454585811f00e2 0x30c11c8b5c8533 0xd6427785288967 0x18843918898896f)) (q (w 0x30c11c811b041a 0xa6428184b301f2 0x154c5f08bbc8237 0x12cc14c85030236) (w 0x1c0a08dc0c30472 0x4843ef87bf17e2 0xec5858a8d023e 0x45406182390572)))))) (q (q (q (q (q (w 0xdba090c0770236 0x30fa106c52f0ce2 0x32b4234429991b2 0x5ee0bd8a0286df) (w 0xae40bd85750241 0x30a090c0c30472 0x13fc32a417b8aea 0x47c0bd84b3900a)) (q (w 0x8cc09081151616 0x5ee09085030186 0x3f4585811f0965 0x8ce08a812102f6) (w 0x6fa259c4ff0241 0x160404184330a36 0x23fc2e98ca912da 0x9e4447866b119a))) (q (q (w 0x174445d81708107 0x30ec3f081350106 0x8cc5f487130966 0x15644a581fb0f1a) (w 0x46c00180c30472 0x2c2c08f80fb01ca 0x454090817b01fa 0x302434d4083818e)) (q (w 0x1a7429a40c38a5e 0xe5c1eb8d30818f 0x153c16c40fd8662 0x1ba41168798822b) (w 0x1f8461d82b08237 0x1dcc3b6411f8f9a 0x5ee10d8a968243 0x6fe1a485ed16e5)))) (q (q (q (w 0x1c22119c2210801 0x13a211cc27104fe 0x21b469242d9839e 0x14a200c3dd07c6) (w 0x792009c0130106 0x17fc32141e5875e 0x6c0a9813c875f 0x33720a9c25704aa)) (q (w 0x12ce5348bf9131a 0x1652146c1bb0519 0x83c04184e995f2 0x15d60c986908a53) (w 0x1ea43bf894f0ffd 0x11a4440834c8ba3 0x195618883488c43 0x42a348c2dd18ad))) (q (q (w 0x188a00ac1a7002a 0x8643cf410b826a 0xd7445c46a38de2 0x1b0e0c885128d83) (w 0x8b438380830e15 0x20ac63246cd8442 0x1d143f247058d92 0x1d6e4bb80508e47)) (q (w 0x472366c6cd0dbd 0x71e1318265038e 0x21923aec23d1749 0x167c334860703fa) (w 0x1d8e13881350206 0x1e4a3b2cb310ae5 0x1dfa3b3c79508f6 0xf542974773973a))))) (q (q (q (q (w 0x1ef658984728f37 0x6b427f8b6d0c41 0x224c1c8841f0616 0xa643ce47c3806e) (w 0x1f0e3e186c910b6 0x1f0e3e18ba10359 0x11fc32d8cc30405 0x17bc234883b094e)) (q (w 0xa1c4e5447f888a 0x17dc65d86228f8f 0x212e05486f88c47 0x90a427c53f127d) (w 0x20ac4bc485b8846 0x227e11686a690db 0x237e3f088a513d1 0x1f3c3f785210f81))) (q (q (w 0x1ff2290c493091a 0x1f063fc88011782 0x1f3e36b85fb0db1 0x1e322ffc5ff1119) (w 0x18ec1de48eb8c82 0x3a60748af291db 0xe3441a850b0679 0x23fe01b86308a17)) (q (w 0x217e0c8885f0a5d 0x240621683dd1561 0x151c20883a10afd 0x181c153898b0c3a) (w 0x144426281030d42 0xbca2bfc1030ce6 0x240e112822b0abe 0x21f642b887d03dd)))) (q (q (q (w 0x32e45838ac51985 0x8541ac8ab11202 0x158426286a10ce6 0x1cc2486c1030d1e) (w 0x40c32483a90a0e 0x20c66187068a0f 0x1c2411c82770e16 0x1c7a487c7010e2a)) (q (w 0x8043834915878a 0x1c2c2cb808303ba 0x12b431f898b02ae 0x17bc342805508fa) (w 0x3164263844500da 0x18b4081868f0ac6 0x32e465a869f0cb2 0x24541ea83e308ba))) (q (q (w 0x108c216842f0d9a 0x14fc38687010e2a 0x93a22ec7130e3e 0x31642638b0703ba) (w 0x77627d853f0ac6 0x784487824b0509 0x185c30181dd1206 0x1a1427d84f90c3a)) (q (w 0x176439886730d42 0x1c0438a810300da 0x77629f86b50e1a 0xcb408185071505) (w 0x1c7c29f871308ba 0x14fc3668564849f 0x1b7a142c71f051e 0xf8436f428f87d2))))))) (q (q (q (q (q (q (w 0x40c347828f03ba 0xf120eec71f050a 0x93c38f86cd149e 0x20320eec1dd0842) (w 0x191a127c4450bde 0xd7432a428580e6 0x1b640ce87a8851f 0x153c0638572865b)) (q (w 0x2fac17340c7870e 0x192446b8344870f 0x13ee211829688bb 0x25ac16981150791) (w 0x159669587de822b 0x10a2b9c03b1129 0x21143f2400d801a 0x422301c7770de6))) (q (q (w 0x26d428d81098d16 0x13bc5b084d90a62 0x11142d084690cda 0x422366c271095a) (w 0x256c2884109936a 0x136429886cd0a36 0x11a433688f716c2 0x12b41d284450b42)) (q (w 0x13bc19e832904e2 0x146c17a8a728a37 0x18fc28882170652 0x184423488f710ca) (w 0x9c425683a5088a 0xd2a17ac4ef067a 0x1fcc3dd861d05e2 0x12b41d284650c52)))) (q (q (q (w 0x1e64277833d04e2 0xc9423d860085e3 0x19b428682f10586 0x4244da833d08d2) (w 0x1d3c0ca879909de 0x1552161c7f30332 0xbd44da82c30be2 0xe943f987bb0e9e)) (q (w 0x13bc19e8271095a 0x802161c7990ffe 0x17bc16182110362 0x2b4a161c799088a) (w 0x20c039861b004a 0x146e450897285e3 0x186a2f8c4c51681 0x1d22300c03700e6))) (q (q (w 0xd3230dc42706ea 0x185c32c80e305ba 0x314430087c90c36 0xc440ae835306ae) (w 0x119431487ef0f72 0xad2366c4690cda 0x20c56781d303d2 0x4b4000470d80b6)) (q (w 0x7040c485dd02e6 0x80c027800b0b22 0x77c263807f0102 0x1c8446185b50bde) (w 0xf6c222840f0286 0x1ee43a582f10f92 0x8843b4824b0fde 0x1bf404187811002))))) (q (q (q (q (w 0x1f5c52384248003 0x1f2422883730832 0x1b445b86fd0c02 0x2a7a005c1f90842) (w 0x19bc28a8617001e 0xf941d0832b0086 0x3e199819306ce 0x7e4007800b0db5)) (q (w 0x40c2d6887b11ee 0x1ee4222846508d2 0x1bf404187810fde 0x211c3fc400b8ab2) (w 0x11d41a78951052e 0x179c21082f10f92 0x1b3432a400f8fe2 0x1f5c3a084ff0ffa))) (q (q (w 0x3c1e589910872 0x22dc31488f7119a 0x1b4232846908a6 0x1fc42f382f10f92) (w 0x4a43128260801f 0x230c3fc817315ca 0x20c3c084450cde 0x2a32027c7690e1a)) (q (w 0x39427a8c25024a 0x230c3fc82d502ea 0x1e04222866f0cc6 0x1da436d81930106) (w 0x1b6c0c9804f0796 0x1f8c17887c9001e 0x1da438680010016 0x305c20640018082)))) (q (q (q (w 0x5d465d86230017 0x3e22288c302e6 0x9a410786230405 0x60c027c2b70572) (w 0x3e22285ef001e 0x20c3c087ef0f72 0x33a092c7970103 0x39c2068b8b0426)) (q (w 0x5d4095825301da 0x4b622288c302e6 0x83c206881b0405 0x60c0c581870572) (w 0x49404686fd025a 0x1ee43a584450bde 0x1f5c04187810fde 0x1da400087970db6))) (q (q (w 0x39c0ec8922824b 0x17ac099812b01da 0x69c0d2817302ea 0x1fbc3dc874b0306) (w 0x13a096c0830f02 0x202027c4450bde 0x1f5c3cb871d0112 0x48c41984728267)) (q (w 0x26b415c8245008e 0x4b41c08057056e 0x204045881919be 0x1fc422288c30266) (w 0x4943eb87970106 0xba2040c0010ed2 0x1f2402086011a92 0xd240468bc88117)))))) (q (q (q (q (q (w 0xc342328629001e 0x14dc22882d705be 0x1fbc3dc874b0dfa 0x119431d80830f02) (w 0x1f5c04087e30116 0x2063b480010f2e 0x341c2f582930059 0xb4338871c805b)) (q (w 0x1f244008073095e 0xf2c37e8be707ce 0xd64020845b0a5e 0x60c5fb8940805b) (w 0x50c2a485470a36 0x11cc238834f0796 0x20043f887b90e96 0x1f8c37e80830f02))) (q (q (w 0x22e0008081005a 0x160c57980e70405 0xbac38e8279160a 0x22c210899b0876) (w 0x11142f787b90e96 0x1fc43cb8453119a 0x20c3c088010442 0x20401687e30dfa)) (q (w 0x11d2045c7690002 0x10e44cd8991022e 0x168c3fe41258fe2 0x179c4c886db15b6) (w 0x1fc4045812508e2 0x20401687e30f2e 0x1da2000c7690002 0x1a640b8402d91a2)))) (q (q (q (w 0x1da413681550f2e 0x61432180010f56 0x11a445187ab0ed2 0x1cfc3d540818002) (w 0x3da045c7690002 0x172403e87c912a2 0x34021817500ee 0x16cc31488a30b1e)) (q (w 0x119423480810b56 0x8b411187811002 0x22c10782190452 0x1da40c787ef0e96) (w 0x1eac37e86db0162 0xb2006cc510002 0xb600087ab0082 0x8643c080711031))) (q (q (w 0x1eac37e800d005a 0x3628080018002 0x2016c2210405 0xd6433840438a06) (w 0x2061ed83ba80fb 0xd12045c5010ff9 0x10417440f7880a 0x12b40f1889a824b)) (q (w 0x1062096c9b51316 0xf2c2b7872b0756 0x12ec09287d70842 0x1ff42aa88350a5e) (w 0x10429787b50082 0x2022092c359001a 0x4943f187f11626 0xd3c47c87fc8267))))) (q (q (q (q (w 0xfc438187c882ab 0x1fe41e586611002 0x1f8c15c820f0086 0x1edc2384185824a) (w 0x9a408186a1030a 0x1ff409287e3056e 0x85c33f415582aa 0x226c1cc84f70436)) (q (w 0xb4c58885830b0a 0x11c443b84210266 0x1043f887ef0e96 0x1eac3fe81250fc6) (w 0x61608186a10c0e 0x67460f83690db5 0x1f8c3f8863f1542 0x61e1a78043024a))) (q (q (w 0x19cc3d587fd030a 0x1f8a0aac1550206 0xa5a0c2c12508ea 0x9a43d58cab18a2) (w 0x19cc350896d0c16 0x1084589871d0206 0x4943f180010fe2 0x4943f184730ffa)) (q (w 0x2ea4353415582aa 0x1fe409287e30442 0x62e37e88010086 0xb1c0c589910309) (w 0x1fc409287e302aa 0x155408b8c1e8317 0x1ff4021818b069e 0x1bf2006c00d02aa)))) (q (q (q (w 0x1fc44c88801113e 0x10c3fc81250fc6 0x343c080830f56 0x11cc3f141558796) (w 0x25b4045418b824a 0x40c16386a10266 0x40c5842102aa 0x343c080830f56)) (q (w 0x19cc0c3808a8267 0x20c3d580010206 0x22e099800d0f02 0x1ff43e084ef06bd) (w 0x4446820f0a02 0x19cc04587ab0082 0x1e0404180430206 0x22c0c24133801a))) (q (q (w 0x187421a860a82ab 0xe6435784bf0e3a 0x5541a78bbb0aaa 0x140436d87fd025a) (w 0x1a84099819d0332 0x20c3d5808b0206 0x10c3fc800d0f02 0x402081250fc6)) (q (w 0x1d2c3dc87ef0fe2 0x20c28187568003 0x20c01b8704801b 0x1ea400681030ce6) (w 0x20fc13240418106 0x136418581290836 0x19a2021c4ef13d2 0x11a441d8c070a12))))))))) (q (q (q (q (q (q (q (q (w 0x19dc32b84728117 0x12f437380ef057e 0x76c03b86eb0dfe 0xfc437b898d0a02) (w 0x64c0eb412580a2 0x1b9c00c86bb01de 0x494041850113b2 0x26341f785c700a2)) (q (w 0xfc437f84bd0dee 0x14fc2d440198df2 0x6437f8001024b 0x13fc1f886f90796) (w 0x109c6618cbc8033 0x2f1435a84110ac2 0x1a3c0ae82b1025e 0x40c33984ef10d6))) (q (q (w 0x17f2099c4690cda 0x266c4ec86bb0326 0x1bb437081330de2 0x1b9c19186f70dea) (w 0x1bfc37286fb0106 0x21d44f086e282ab 0x1bdc4c683ef1336 0xd5c4e441858032)) (q (w 0xac4112822b084e 0x6441e287310c7e 0xf0c657418789de 0x61c0008a8b159a) (w 0x61437881330dce 0x140c37281550dd6 0xf2c37a86ed0dc2 0xfc437f83eb07de)))) (q (q (q (w 0x1bec37b898d0646 0x2099c49d0032 0x12b429f81198232 0x1bdc4cd83f10dfe) (w 0x55600c86fb07de 0x11cc0c2c33b0145 0x55413482790dbe 0x266c09986e9131a)) (q (w 0x17620aac3ef0dee 0x168c3d8418784f2 0x1b7c25986bb0317 0x1bc418884ef09ca) (w 0x1bdc09986e902aa 0x12b2099c0190df6 0x1444ec41558a7e 0xd7429e86bb18b6))) (q (q (w 0x26341e585550b52 0x6424286fb0dee 0x1be41f886ff097a 0xf2c09240198266) (w 0x6400083f10dfe 0x27da00cc1330df2 0xec458412591b2 0x1b9c33786f88267)) (q (w 0x75e27f86fa8383 0x5cc1a486c109aa 0x40c46186290ce6 0xd740e0844508ca) (w 0x4cc372819100ee 0x22c401b86bb0dd6 0x70664f899a8267 0x226a0efc19d0d75))))) (q (q (q (q (w 0x92e3758229824e 0xafe1388aa5152d 0x1bec25e84ff0df1 0x176433d863f0a2a) (w 0x14408180010ce6 0x11d44cd8421069e 0x6437b84c308e2 0x64c00842f18266)) (q (w 0x1be428086e50647 0x14fc35a86fb09fe 0x70402843338002 0x108437b833306bf) (w 0x1aec23a834f08e2 0xbc600c86ff05e2 0x2b2c11e8cb11911 0x21dc257835f15d2))) (q (q (w 0x4cc00c86f708ea 0xbc600c847105e2 0x1bdc199c35f08e1 0x6423843698032) (w 0xcde19b8aca880b 0x1bc413c80890d2d 0x130c259899b0dbe 0xda40008405066e)) (q (w 0x20c37380190dee 0x11d417886e90266 0xa3437844058032 0x1abc36f84711336) (w 0x1b9c00c86f70592 0xbc437481330106 0x13d2146c4050dfe 0xbe617c830119de)))) (q (q (q (w 0x2eec17c887706d9 0x6ec22285ef051a 0x1ba400c86f70002 0x4cc04186e705e2) (w 0xa3600c86f70666 0x6ec1c38373125d 0x1b434286e90002 0x20c37382f106d2)) (q (w 0x6414684050dfe 0xa3600c84750266 0x176434b840711a5 0xd2a178c53f0376) (w 0x117c1c7887105be 0xbe61e98463079a 0x1194314846312a1 0x3de07b83a88667))) (q (q (w 0xd3418880f10619 0xd541a8869f0b8a 0x11a443d883b01ee 0xb741ba837908ca) (w 0x3de01c88a681e3 0x1b94232862901e1 0x1bd437686e101ee 0xdc45840f18de6)) (q (w 0x3c41b4c6ef01ef 0xccc1b440f1914e 0x3c645386f301e2 0xea2199c0f7114d) (w 0xc342f6436986a2 0x1bd437082d705be 0xc4e189834c861b 0xd442318abd05c5)))))) (q (q (q (q (q (w 0x75a171c34506aa 0xc3418982e30622 0x1b8423286290c76 0x3c437c86f30dea) (w 0x1e22078c3330dde 0xbe41de41d780e2 0x134314863b0c8a 0x3dc37786e308ca)) (q (w 0x3c401b86f50dc2 0x952078c8a70de6 0x5b60dd8b5102da 0x241427f836f0df1) (w 0xb8e02e86ef08c6 0x1be217ccbab0dc5 0xb8c17c84ff0e06 0x75c59386e30dde))) (q (q (w 0x3c437886f3114e 0x20ebc8a701ee 0x2c1c32e42e3967e 0x158c231845f07ba) (w 0x1a3c324853f078a 0x1bfa17cc1030d42 0x10f41b984cb125e 0xb5437c84f5083e)) (q (w 0x8141a580e501de 0x6ec2f786290d0a 0x1ba4222846500da 0x25dc1ad8001169a) (w 0x9401d80270dca 0x3dc35d80730dc6 0x20c37386f30dee 0x3252186c1d70dd6)))) (q (q (q (w 0x1bcc186831381ee 0x1ddc2ba86d0861b 0xcce105875f0fbe 0x180a047c083011d) (w 0x1f945af87df097a 0x1bc41ed87d886ab 0xdbe1dd83bf06f2 0xf760418b270079)) (q (w 0x10165ca8bdb08e9 0x2502203cbbb12d1 0x14ec00044258106 0x132e04c825488c7) (w 0xdcc23c851f08c5 0x14ee0f284708a3f 0x14a2c8c37311d9 0x16ae1e583f1154e))) (q (q (w 0x2fb22d6c7650001 0x9a41438501010e 0x21e0cf81a10306 0x24d428085fd17d9) (w 0x16d40f482628b6b 0x67c0d18087056a 0x2e6a043c1830342 0x19bc3f4419f855e)) (q (w 0x1e443a800709fe 0x60c1ee8bf5034e 0x1a157c08303b6 0x28a403c8821059e) (w 0xf740d3804908e6 0x15d22dac2890106 0xabc2da457586ba 0x21c48582b50512))))) (q (q (q (q (w 0x189c3ec4087833e 0x15e42c3419f8ffe 0x11a433684d70e92 0x17c13342af8622) (w 0xd740cf405f920a 0x191c280818100be 0x17e01c86dd0076 0x1c8226bca450001)) (q (w 0x13141ab8515054a 0x15722dac1030ce6 0xa9c112822b1366 0x1baa112c61d136a) (w 0x2cc37141d783ae 0x17260a887948457 0x28a2eec1ab0f09 0x175a0b0c16302c2))) (q (q (w 0xd220b1c42909f2 0x1f9c43845d79526 0x8440a945eb8e86 0x2ac2087c10f0376) (w 0x20a9c7770862 0x14cc000438b8716 0x14d629a80008a67 0x229cc5390001)) (q (w 0x145c24045ed90c2 0x74e28b81d28903 0xe521c4c3890001 0xe4400043958a2e) (w 0x14b629680008723 0x20e5c1cb0001 0x73c000454f8a9e 0x18064bb8000839f)))) (q (q (q (w 0x1caa243c517090d 0x275400046038a2e 0x189652480008c47 0x232ac9fd0001) (w 0x2aec000465794f2 0x198e4e980008cbb 0x1942334c8030001 0x145c08b46518a2e)) (q (w 0x19c628b86aa822f 0x233bc6a50001 0x2a04000467b9482 0x7b60f680008cff) (w 0x219ac3350001 0x145c5a646999642 0x1aae28b89128d4b 0x154a31ac5170c69))) (q (q (w 0x2dd400045538a2e 0x1b3628b8b8e8d5f 0x22abc5570001 0x145c62346db98b6) (w 0x1bb628b8c488dcb 0x309237ac9f50001 0x31f400046fd8a2e 0xbf617e80008e1b)) (q (w 0x265238acc9f0001 0x145c330471d8a2e 0x1cae28b8d508cc3 0x22e3c5c70001) (w 0x145c620459b8b36 0x18e631c80008e7f 0x20e6c1cd0001 0x247c000405180a2))))))) (q (q (q (q (q (q (w 0x1d2e45f80008e83 0x21a3c3470001 0x145c27a46098c12 0x1d7e4de800089eb) (w 0xdda014c5170051 0x27b400043778a2e 0x152e28b854a8ecb 0x2159c2b30001)) (q (w 0x145c139446d88da 0xc1628b830484e7 0x23b4c51715a5 0x14640004781919e) (w 0x1e2651280008a33 0x23cbc51716b5 0x71c000475b8eb6 0xb6616c8000838f))) (q (q (w 0x23d5c7c70001 0x45400047b58f86 0x148628b8520822b 0x2063c0c70001) (w 0x70400047b794f6 0x61af80008383 0x21ba19bc517066d 0x23ac3d0435f900e)) (q (w 0x1ee60ce888c8a2f 0x24123ddcc9111bd 0x86444d47c18716 0x1f1e03989388f87) (w 0x18f412c47c98076 0x966044842b04f2 0x103231ec2190dd1 0x11ec66847d78376)))) (q (q (q (w 0xf543ec47e388d2 0xac43c547ef8f9a 0x1e542bd87928fe3 0x144c26f85108ff3) (w 0x1e4c642876c89bf 0xd8c63147fd8f2a 0x200e05a80f09003 0xc163b781bb0609)) (q (w 0x11aa403c7450f19 0x14f420848098376 0x2bfc34d480d8a6a 0x1cd240cc3f10eee) (w 0x1c1c373881b8156 0x108440c48218796 0x1dba40cc7070796 0x83c134827f056a))) (q (q (w 0x20643c183c50bb2 0x206638383cb0842 0x1dfa419c3cb0e89 0xd3c39382730c4e) (w 0x21cc23980730eea 0x206441087770ef6 0x206613786128c4f 0x15842198227160d)) (q (w 0x31540c383c50b02 0xf2c3b8872504f2 0x1a8434787830e0e 0xfc4146876d0206) (w 0x2ac41942278c4e 0x1b9c38382270eee 0x10ce5d186e6844f 0x25d2313cb010edd))))) (q (q (q (q (w 0x18ec55387750ef6 0x89c02983cb08ca 0x54e38383cb02a6 0x9a413c8b9b0ed9) (w 0x208403589429043 0x2a9c3ba86a10e0e 0xdcc0a981030f06 0xf2c232863b077a)) (q (w 0xb4a0a9c22700a6 0x11c5944227938a 0xb341f583b3164e 0x10ec3998473044e) (w 0x11941bc88ec9067 0xf2c1f58053107f 0x54c3bd88330eea 0x1dec3998473044e))) (q (q (w 0x2a74093484782a6 0x1e0c1e285d9041e 0x211c210880f11b6 0x211e0a983cb0ef6) (w 0xada283c5070ac1 0x2d43b78d27163e 0x1cc01b872690c3 0x21c61f38ab090df)) (q (w 0x1dda29cc4790a71 0x2c1c2c2489f95fe 0x40c39085490d42 0x9a43ba842b0822) (w 0xae415b820f0832 0xe9c1cc87710e4a 0x11c444187830796 0x2ac3bb877b0bce)))) (q (q (q (w 0x146a1d3c7070dce 0xe9c0c18bf503b2 0x179c1cc834f0f06 0x2ac3bb888308e6) (w 0x1dec3b887250dce 0xe9e38384330e0e 0x51244fc89f0e0d 0x1db4267808909fe)) (q (w 0x68c043846d0ea6 0xb1c21081a717ea 0x211c02889890eea 0x227c1d3843910ee) (w 0x2ed420341458e0e 0x211c0288989028a 0xb3421c833f10ee 0x51644f83a70ef6))) (q (q (w 0x2242c682ff0efd 0x266c1da876d0eea 0x2ed41b58bbb164a 0x10843bd8abf1322) (w 0x9a40a2889f074e 0x30ba17fc707056e 0x2a1c20886a1098a 0x17640008af90206)) (q (w 0x1c942258a29069e 0xe9c210877b0ee2 0x9a41078145113e 0x9140828783056e) (w 0xed615c89ad05fe 0x266c21b836b0029 0xbfc1238245076a 0xe9c3bd82b9135a)))))) (q (q (q (q (q (w 0x146a00ac145113e 0x112c1cc8a29069e 0x227c1d387710e4a 0x2fd40ec8183028a) (w 0x1df2123c783002a 0x5d4582858301d2 0x2eb445186a10cba 0x21c3b684690206)) (q (w 0x60c3bd87710e4a 0x1e0c41085d90722 0xbac26183ef0e4e 0x91c4cd8437006e) (w 0x1c1c1d384210ef6 0x540d18753113e 0x21c0248abe810f 0x227c3bd8145002a))) (q (q (w 0x1c1c31387070866 0x21e3bd87bc802b 0x1ec2074c1af0a69 0x131c3be8af30d86) (w 0x1c8435384110ce6 0x1dbc09385b50206 0xd3c1e587710e4a 0x543bd83810f06)) (q (w 0x1dfc26e8752828b 0x1db429484ff0a06 0x20cc4f582b90eea 0x1a3c0a28bbb0766) (w 0xe04234866d0206 0x51600a877b0966 0x540a28733010d 0x21c0248472810f)))) (q (q (q (w 0xa9c354876c810f 0xa8c33e414590ca 0x1de43b78127028a 0x91e3c187710e4a) (w 0x2fd4025809b0bc9 0x40c30386a1048e 0x203c17583f7060e 0x1dec04384211626)) (q (w 0xbac4174087802a 0x1dc439284211626 0x4141e580150ef6 0x2cb42ca409b8f06) (w 0x1a843478673052e 0x11cc1a783cb048f 0x25e443485f085ff 0x13fc3bf84ef1542))) (q (q (w 0xbfc21484270b2a 0x1de4339868f0d42 0x1dbc1e587710e4a 0x5441987750162) (w 0xd3c3c181050ef6 0x26c08186e708e6 0xa2c1078bb50eda 0xadc15c8269163e)) (q (w 0x1b9c36280b10ede 0x1084454409b802a 0x18fc1a7847310ba 0x2bcc28842ff89de) (w 0x12f408183650ce6 0x13fc3be85a90022 0x1db43a982ff0efe 0x2c7c14581050342))))) (q (q (q (q (w 0x1c943c185e504d2 0x60c00a83cb0ee2 0x1b14058876f0136 0x89a008c6e7010e) (w 0xfdc46d83f51626 0x543bd8011010f 0x26e08b88428023 0xa6402942ff88ea)) (q (w 0x1b1421d8051060f 0x13fc3be838108e2 0x54008877b05fe 0x2adc180872e85ff) (w 0x19d42108b13119a 0xd961a7897908e2 0x60c17f85fd0efd 0x1dec00a8cdf0d8a))) (q (q (w 0x1441ee42ff8022 0x9a458f85d90342 0x10ec058876f0bca 0x11c43c186c50842) (w 0x543bd82ff19be 0x91a0d0c0110dce 0x83c0288af90206 0xadc13482b90bb2)) (q (w 0xdac36280b10ede 0x1084589843b069e 0x543bd847108ea 0x68400887830dce) (w 0xadc5da8b1e848f 0x337c36280b10ede 0x91c37380150ef6 0x25e2008c0110342)))) (q (q (q (w 0x16145e884610312 0x13fc2628af30efe 0x104433986a10cda 0x40c23483c50e42) (w 0x1a9c3be85030ea6 0x21bc5ee87710e4a 0xae410782690f06 0xa2c3b68b1f020a)) (q (w 0x1b145fa88610bca 0x1ddc05a876f0166 0x4600a86e70022 0x1b9c05a89ad0edd) (w 0x211c66f41058022 0x2c405a86c50eee 0x68637380150ef6 0x10ec3388af90789))) (q (q (w 0x1dec23884751626 0xad411e8783041e 0x6843b780150522 0xf12123c8470022) (w 0x1e0c123877707ce 0xa4415a820f047a 0x1b9c00a81a10ede 0x11404e41a18022)) (q (w 0x1b141488b1d03e2 0x2d405981050ede 0x4437380150eee 0x16f4097877e808b) (w 0x131c461817309fe 0x1a9c39084450efa 0x2ec3a98af90b72 0x1de401f81a310de)))))))) (q (q (q (q (q (q (w 0x116c0ec80910e4a 0x341c3c1829f0306 0x540088b1d041e 0x684357409d808a) (w 0x5458e81f303d2 0x2dbc29a40bb8022 0x110405d8bfb17f2 0x29404e80330142)) (q (w 0x2c740f481f303e2 0x36400a877b0522 0x1140d0801101ba 0x40c30381448067) (w 0x2c43628381024e 0x1dec0c180330ede 0xce02286e7002a 0x131411284290cf9))) (q (q (w 0x1a842a381450546 0x40c20886070ce6 0x2be43c181270e42 0x2c436284b30702) (w 0x1dc439287790ede 0x76437380150ef6 0x26b43ba80450022 0x1dec5fb80110066)) (q (w 0x14d2008c045002a 0xecc023401586e6 0xce3bd8cdf1776 0x165425e8a87024d) (w 0x40c34787830efa 0x11e381877c808b 0x2760298af909fe 0x1dd404e82510efd)))) (q (q (q (w 0xcc23984210876 0xce3bd84b30702 0x11c2818b270c11 0xe0404e805315f2) (w 0x211c019876d0966 0xc8a019c77b19be 0x14043a98473069e 0x1df43c180330d8a)) (q (w 0x2763818052808f 0x11c1e5877b187a 0x16c2023c4ff0efa 0x11c232862906ba) (w 0x20cc01986c50eea 0x13fc02240478ef6 0x19c4028404595f2 0x119431485b1008a))) (q (q (w 0x2c4c21d8775069e 0x11c23a877b08e2 0x11e3bd8087008b 0x1dfc1b281931805) (w 0x236c01986c509fe 0x1df402280470ef6 0x11c402880530532 0x1b143bd8bf7008e)) (q (w 0x211c04d40338066 0x1dec02288db0066 0x11621d80508067 0x75a023c1131265) (w 0x226c3c24087816a 0x1c7c04487d88137 0x2ee1e585ac8143 0x20fa082cb550f19))))) (q (q (q (q (w 0xdc449407b80f6 0x1cea0d0c073028b 0xa8c0b641d980e6 0x1c4405386f082db) (w 0x1ec20641e98d9e 0x7c601b81d880f7 0x2be49a80af14c1 0x1c720f9c4810971)) (q (w 0x19cc020851309da 0x1e7414c81030f4e 0x1061ae80770ebe 0x144c1a484d510c5) (w 0x230c339862902e6 0x20ac222810308ca 0xdc364835d0eae 0x1e9a112cb191126))) (q (q (w 0x1043b782250cde 0x9c01286c91056 0x2c643ab8893006e 0x7b402d82e28083) (w 0x1dec4b5862483db 0xe2c4c284850c46 0xd6422e8396844b 0x2afc312423d8022)) (q (w 0x19a416a823d0eee 0x10841858715044a 0x1064300898505a6 0x1dec242838b0c46) (w 0x25ac3a0872718ba 0xb8c0e7838b130a 0x198c312877b03da 0x3a2112c1190716)))) (q (q (q (w 0x440fc40e98a7a 0x4645fe87770842 0x138c3ad423d8ef6 0x8f433484b5090a) (w 0x1d12112c2250232 0x211c3bb83cb0022 0xec460873a847b 0x443a28776848f)) (q (w 0xa8e11083c4853f 0x1bc217fc83f0fb2 0x10843494323907e 0x1e341fd880686cb) (w 0xece46386d0874f 0x8641bc84510f41 0x79c3f243b58d46 0xfee462846483cf))) (q (q (w 0x7de15a81f71131 0x1f42203c2391301 0x8541794433907e 0x16a462c83cf07b2) (w 0x12f43d9873d0916 0x23dc22988cd103a 0x93e036824f08d2 0x3162179c34f150d)) (q (w 0xf3e1e783d91206 0x1bda220c4ef0fc5 0x12d64e8845d816a 0xaba2cac0371159) (w 0x170c611847b06f2 0x14043e485030fda 0x1f4406f80db01c2 0xabe24a849b0dea)))))) (q (q (q (q (q (w 0x1d2421086b31195 0x76c4e881030ce6 0x170c3e88379055e 0x1bd406d80e101be) (w 0xf3a157c4950936 0xf2c30187f50dda 0x23bc40e88cd11ee 0x308c036845308d2)) (q (w 0xb4415787ed09fe 0x1ecc39e84970916 0x37c2e187d113a2 0x126c37a80db01c2) (w 0x24d2157c077092a 0x2c403883cf8b2a 0x37c06d82cb01c2 0x165637b82d1059e))) (q (q (w 0x38406f84330b85 0x19dc52183cb01b6 0x10ce168849b092a 0xb4424d84950ced) (w 0x274413881548b53 0x38406d80df0b52 0xabc3c884330fea 0x181c10780848867)) (q (w 0x13fc08181db0e56 0x38406d89d10a02 0x9c421987ed01be 0xabc3c885a913a2) (w 0x1dc06d80e101be 0x10ce0aa87ec855f 0x38410788f51495 0x31ec2d6c0df01b6)))) (q (q (q (w 0x37c07080db13a2 0xabc3bd84450bde 0x16b44cf86f68b63 0x1fd4036881d13a2) (w 0x170c2d482af0482 0x16a606d80e101be 0xf3a2d8c5b10f21 0x1d403986f70162)) (q (w 0x16c43e481db0322 0x274416882cf0596 0x1dec06f80e101b6 0x16a415782410fea) (w 0xdc59a8780879f 0x16c601c81da8b53 0x1ee21e7c3cf0b51 0xf3c36a86f70162))) (q (q (w 0x36c06f89d10b5a 0x226a157c2af01c2 0x9c455587f509fa 0x37c06d89d10f22) (w 0x140421943cf81c2 0x2744321819103b6 0x126c36d8aab0fea 0x36c0708495055e)) (q (w 0x6bc469443381be 0x10ec20c826306e6 0x10cc134827f0e2e 0x36c4e883cf0dda) (w 0x1b6c55580df01c2 0xf3e24a82af0936 0x16b43c882711135 0x38406d89d103f6))))) (q (q (q (w 0x226c4e8443381be 0x1aa407080df01b6 0x27440fd85ad0866 0x10ce06d80e101be) (w 0xe56168805d0729 0x106227ec43b0831 0x125424d86f5072a 0x27440c883c08b53)) (q (w 0x1c5c07080df01b6 0x126c37a839509fa 0xf3c219877b092a 0x23843f645b9855e) (w 0x10842dc81db0a02 0x13f438b827f0b52 0x126c24a86f5072a 0x37c1e782af13a2))) (q (q (w 0x10cc3bd80db01c2 0x27441c68790872b 0x36c1ca80e101be 0xf3e01c8934872b) (w 0xe540c881db033a 0x37c07080db13a2 0x28c0118320872b 0x108404a841b0e2e)) (q (w 0x9c419e85f7059e 0x1e043c88295035e 0x274424d84950dea 0x36c3f684ef072a) (w 0x8e15780e101be 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412728729038178885746),(2,1026919682631073931),(3,1026919682631073939),(4,80274013634576),(5,106106966171698),(6,127005874454574),(7,58334360442490614280740890),(8,12214255649),(9,14362820694),(10,134152364900435),(12,123709622509592),(17,8634107674518682525810),(20,70730241085226080816947315),(22,1396182408629633049),(25,123707273224246),(32,105565666820160),(33,14021155919493440823394),(34,1013431426622922866),(35,17448145925825863802203095777854038050),(39,477898051589865914551350190106),(40,121510666362994),(41,14362787926),(42,916177787583101432530488442964),(44,85771571175457),(47,136351992635512),(48,837755296960430113),(49,126034796605192810220724249),(50,869296994879168658),(51,8043600124601765904416),(53,14698561629),(54,420),(58,544971292731113504),(61,34759975013185411417907225),(62,6509821981),(64,1540297598853234713),(65,1581239),(66,1441187618913452079),(67,1008911876157349921),(69,34760639186070445586989094),(71,1116998823077855376),(75,1859759),(76,2028404386284037923462673126735878),(77,7084387426824400338976),(78,117659958829144),(80,9150566931048664883227),(82,1013422628717961364),(86,118207969501217),(87,54408008319310177917214753),(93,75264635300034418968510553),(94,9799024675),(97,702640713217277984),(99,9187451444438664429682),(100,11476811914),(101,12013682826),(102,15234908298),(103,14905419600110310195234),(104,11342594186),(105,11611029642),(106,12147900554),(107,1657383493254520849),(113,194621209362531),(116,115456573587507),(120,1008856348672401432),(122,10846928735012546469894),(123,14429593624),(126,12987489665942444179488),(127,544971292731105312),(128,126455515512999),(129,413),(130,1008908580776525857),(131,69521647356570215791648968),(132,2434171435411844288752491644198946),(133,481918149437284378),(135,427413762655321143917864083924467887513646),(138,616563963442885808728456102002),(139,136903225057395),(140,120960977657970),(141,1116994966531817529),(142,1026926830530494635),(143,1053965472737525802),(144,9150449853955188408377),(146,58829979648070),(147,136352328237113),(150,1012667294590757331856315924512),(153,14429978648),(155,2170465435547780508135207559380998),(156,145657470238023674397888280710453490106374),(157,247605539200129040543652315146),(158,262473513392659557448776220682),(161,544999332492271641),(162,105562915348544),(164,166037463367727),(166,102266259734699),(167,1053937981860438154),(168,7181443120),(169,977381185167450166),(170,66528171876412),(174,199018786078811),(176,120958158741661),(177,7785373773),(178,12618608894186114187351),(179,936852637952909448),(182,52178486666280936286480084231508058145),(183,1360122824748253222),(188,1035907085977919535),(189,11806461178467112640544),(194,990906830745469085),(195,544998783004925981),(197,127000774139921),(207,1117021365079048272),(208,118210386075712),(212,1117010367815032890),(213,8634058116778422698043),(214,118210386018368),(218,14362001441),(223,183633475403850),(224,68917073748282960858718322),(225,136901748514995),(226,91282164305955031011942438),(227,1026926830530551922),(228,1008911880117026877),(229,102816619585650),(230,1017933924591100018),(231,102816350888050),(232,9187514482735061278822),(233,819754100241612915),(234,106114617548957),(235,123158187483160),(236,123159731847264),(237,1425454),(238,136349911769116),(239,79169199677464),(242,1121522765885251784),(243,1117015867520909405),(244,981870490338148385),(246,8338914727845095194738),(247,193520556769312),(248,123159731904608),(249,8634121188616502034547),(250,120960507420812),(251,1103488024061608092),(252,6510313504),(260,284382826316084952122706882718765975769634922863804445),(261,15033565265),(262,963856088674467872),(274,986406528108871734),(275,8412706206091836981405),(276,9150449851748313432096),(277,657601418408239121),(279,1053959968669909081),(281,4464575989929335848985),(283,3758546982),(284,102265050898493),(286,119309226369078),(288,136904567161014),(289,544988887400505424),(291,1008911881392504865),(292,1116998272986267786),(293,9150449851747977658392),(294,1657391190238568465),(295,8449153785092473806903),(296,58830046847035),(300,114860719424477891580616733),(301,950361788171845811),(302,517964540790104090),(303,103366643761203),(313,1058448728984215667),(321,14315123794699138383901),(322,136353871380600),(326,15101255704),(327,183625623232529),(331,14021182926792185053264),(332,6912925713),(333,1072111691360831840131811246127),(335,123157516845110),(337,544998782736457753),(343,125909182660800),(344,59380809293866),(345,8412728728488690983026),(351,940931153109909556066077073440),(352,128652659531882),(353,9150639005135377276983),(354,14794739153262386675778),(364,9003069574291767058546),(368,299611716047077597278930165794),(369,1017933926738837618),(370,1117016417009008840),(371,1035946675981140168),(372,53332421509152),(374,202317387866183),(376,4464630029826665177143),(377,15201058475169784070232),(378,19940590402209286353734636821616656418),(380,299616249703341565779235848225),(381,70730425570687812417355823),(382,128107803238514),(383,74961444114485487694438425),(385,1053921484756230177),(386,579425458704555253046377447483),(387,117659958829073),(388,15705358383),(390,1008926727482908696),(393,968359688301453336),(395,136354878382177),(397,1013430326776144011),(399,1117016417008943248),(401,981847946591658008),(402,1630361895557636173),(403,3579082717203190374425),(405,1855536377958367264),(406,1053947875585507377),(408,1585320401054597152),(409,69521499588936998782238807),(410,9187577556224219463794),(411,1121517817277055091),(414,59379802447931),(416,1121520016770629777),(417,13208332681419566800943),(418,183623811153990),(419,9187537010630480781426),(420,22415016010),(421,22415016006),(422,22414966854),(426,74961887327287293757808687),(431,1360192652260278310),(432,102816082649234),(434,12987624842104811560992),(436,1585320401323098189),(439,12618689958979406848070),(440,1657391190574424112),(443,8634062632472007491699),(447,11142887365097619316774),(448,1121521666641600657),(449,12470512453668838203410),(451,1035946675981140177),(452,120410819158130),(453,120410953375858),(454,35738087718944),(455,1558296054712647754),(456,120410684416114),(458,125909182447648),(459,1585320401323032608),(467,1008923976757887008),(468,1585320401323098192),(470,990907927035551884),(471,783705504362233888),(472,1585320401322639377),(473,1008885487341592592),(474,6937138747480012372036498965848089),(475,846775696529440907),(477,188022394642502),(478,188022394642514),(479,188022327492678),(480,35737349390365),(482,66528171720760),(483,136902151102633),(487,810744151738220560),(494,117660697608336),(508,13577857586123130929199),(509,5839142982),(510,101709188030496),(511,106114483200145),(512,517249304646292125588873889388710750126114),(514,1013429777422581904),(515,864793393506000955),(517,193520556793888),(518,3758546994),(519,66524144877593),(520,66528238829624),(521,14831853656),(522,1053928081825734689),(526,120960977551443),(530,1116998822943654044),(542,1026941125121343645),(543,114860719424482289627127837),(544,63229100089386),(546,432),(547,8486322008206566809616),(548,12987624840455544119328),(551,1585320401255530513),(552,1540284404713799705),(553,416),(554,12323479010009253855312),(555,981870486714064929),(556,409868251980709917),(558,125900591472673),(561,124258908258418),(562,428),(563,1585320401323098144),(564,424),(565,481917599077490714),(566,1121523863517569138),(574,194620672491619),(575,20106885893416393068388679796971061282),(576,15705333875),(577,9150593986729410773024),(578,15705358563),(579,15436898419),(580,136355885326525),(588,15906472108),(597,1053928081825964123),(598,7785504828),(599,136903694753961),(600,1441187618040840221),(601,1026944424528289937),(602,69218087533404326921510945),(603,481938490402275357),(609,123709555286161),(612,13282196222757367775272),(613,427411269541433626037819477481425268195334),(614,11879145489),(615,128108541313192),(616,22414934033),(619,102815746908274),(622,1630361895087595567),(623,7464223872398003729398358012690466),(624,1612355193965133894),(626,486438792501616669),(628,113648177664781276613640246),(633,183625354706951),(634,1044962120431878259),(637,114861530536281580291973200),(643,113643491678321765337759832),(645,436899745752375328),(651,8265006138411358478368),(652,9187496482082192269426),(653,36573105456671173302943778),(655,97863179329587),(656,1666451723256750181),(658,106115221545105),(660,113648177664781277352894518),(661,1540352033537318982),(662,134704335839346),(663,53332220182560),(664,35738087735338),(665,134155586650226),(666,134154512908402),(667,1540284404713701401),(668,1098993769745629283),(669,9187514500331207303368),(672,136905573081177),(677,75263934278735716830085235),(678,13724918087124272185396),(679,136905641074802),(680,9187523509180333392056),(681,9187514477788802637939),(682,7181500496),(683,1117016964482875506),(685,66527634923612),(686,114861530212022954393804848),(690,1035951066443358295),(692,14563467351),(694,32341164021669329658839087),(696,123314123386405015691821122),(697,102266326630458),(698,463918594066341905),(701,517972787932479526),(703,20106764184095026840987583519010390050),(707,63779392733266),(708,14351864145614343323654),(709,14020534422193027506236),(710,481935743770918938),(711,14315123789751604543522),(712,235859404849239),(713,14942159955973048975366),(714,125906362834977),(715,15089887040847405711394),(716,481941791085092944),(717,1013428127148507250),(718,864744460742484032),(719,481918149437308975),(720,3547451),(721,58827831894033),(722,1044962122310926407),(723,166579770155046),(725,103372345069028727178813531),(726,125906295726137),(728,1187886),(729,3514649),(730,544983938322931745),(731,13208337187767973240879),(733,3318049),(735,614054529363309102598229131288),(736,123158188392481),(737,963869287847886934),(738,3187043),(739,581901340111485298318801174642),(740,1053944573896114224),(741,3948013103324359688239),(742,36271648796553706417479720),(743,3948017598677716951072),(744,792356587177400500631468638240),(745,11585037196439035723823),(746,1026919682631098536),(747,6774572423133787505701354870161426),(748,66528171753532),(749,102816619585674),(750,8634058116780436717632),(751,1121499123901980838),(752,15369650290),(753,3285347),(754,1116998823077920948),(755,1121521666642116753),(756,193520556802136),(757,569483249037360864517907693574),(758,102816350814322),(759,3547447),(761,3350841),(762,1053900591283511351),(764,1116992767508578336),(765,111829881547431942942285874),(766,7181041681),(767,783705504362201120),(768,120410953302130),(769,1121523865061326963),(770,9799024741),(772,1053945128819966066),(773,1711426688447422493),(776,3547457),(777,35738154819616),(778,2028456387322249135360833805762570),(779,14942313105852063088706),(780,126453636218982),(781,58829979705429),(782,15052993570294320398402),(783,1657384043010334767),(784,606278),(788,3514703),(789,7181451306),(790,3187027),(792,85771705991196),(793,1053900593430798365),(794,1121523865396904051),(795,136349240926328),(796,9187514500331140194418),(797,3514711),(798,837705268711596087),(799,7181303856),(800,35738087710752),(801,35738154827808),(802,3514715),(803,136349240868984),(808,70730278001254219290083443),(809,128652659474538),(810,1058448729051324530),(811,9187491979034468393074),(815,3449191),(816,1035894442466934840),(819,1711431637256331309),(820,986407080079966322),(821,3416427),(822,3481963),(823,56628540211247),(824,981902930294153331),(828,3984933619667015426080),(829,120410080436338),(831,120960977100914),(832,9150454357554816778396),(833,12323460989013405597786),(834,3449203),(836,297140974714950986839901093940),(838,193520556802080),(840,13208413755560050876503),(842,1414180314733232157),(843,517946946456313882),(844,1121520564580032626),(845,53332488683552),(846,12483764403),(847,14315123807345938333762),(850,7121285485649173037171),(851,66527366414392),(852,1531965),(853,842273197621600371),(854,11806208971389616259097),(855,134152365400178),(856,1008911882129981473),(858,7785504860),(859,6979706897),(860,981863890114289680),(864,202317387800593),(865,1657384041869484079),(869,9150593984536695742522),(870,648584874647511056),(877,1099002568590942322),(881,9799024664),(882,136354810732659),(886,9150395803062139527283),(894,1121523313761656947),(897,6912933975),(898,13577668408550703497263),(902,986406527370879090),(903,35738087587857),(910,1062978718233084019),(912,66527433523256),(913,1117015860943978528),(915,100065357152310),(920,66528171884636),(921,15101296841),(922,53332219789341),(923,119856566452314),(925,123155101335648),(927,120410885677171),(928,571997215002210520882378014834),(930,6510280736),(932,58830046847058),(933,62678270173213),(934,1053958323832209555),(936,4464548963384440586272),(938,103916332499115),(940,74961665921321318558793817),(941,121510464929906),(942,136902151200949),(944,1121530463204868153),(945,3947895998188907528239),(946,68916815462319288170643570),(947,8634112156672665083962),(948,842273197286113395),(949,777497073916053748044731400239),(953,8634112154473641828406),(960,15369388146),(963,1035930179346415677),(964,1121520566325100658),(971,986405979695497331),(973,544988887064903712),(978,61146921947822517541241761887934545954),(981,106115422920818),(983,1117015859333177401),(984,1892398),(986,1058466321841143872),(987,120410953326706),(988,35737886261265),(989,896339319089573974911096807520),(990,1026944424058880157),(992,1053962723757473906),(993,292766964819165209),(995,14429937802),(996,14429937839),(997,1116971876250738704),(999,7505070978808051422927532427984912),(1003,63225878478903),(1015,9150593986729276547159),(1016,8043618145048864440362),(1020,70730646787462470421659686),(1022,7261682063565781206096727329161263),(1024,2028481146123219287888522199310370),(1025,1008859648952377377),(1026,1008901983707070513),(1027,1008908577018429472),(1028,4243233054552609906714),(1029,1121530463070650568),(1030,7748434218219788238904),(1032,129205569806509),(1033,3579082717203257483296),(1034,297137347494716231541116469282),(1035,1117019166458323040),(1036,292766414526480413),(1037,53332219764761),(1038,3449209),(1039,5387097863740195086361),(1041,106115422830749),(1042,321),(1043,3383599),(1044,202317119627341),(1045,105562780344367),(1046,1693419988130259032),(1048,35738154893360),(1049,8412728727938801254557),(1050,53332488618016),(1051,103371201321342812893675584),(1052,12349530257),(1053,3481959),(1054,105562780606528),(1055,63228026224727),(1056,4464630029828477091865),(1058,4464580488031405129753),(1060,1026940026280878283),(1061,1035883993750577181),(1062,24696913997),(1063,111830102944383027137437751),(1064,481929144553570351),(1065,80820614930486),(1066,183625354846295),(1067,1441187618644942880),(1068,58829979648048),(1069,544988887333396560),(1070,1360145915297792047),(1071,4464548958986394001440),(1073,127006478778432),(1074,1441187618846343216),(1075,3579064714900986708000),(1076,1711434386102509621),(1077,1657391190573965353),(1078,13577668408550703628335),(1080,66526963793945),(1081,125359426863323),(1082,1053962721878720659),(1083,15101264077),(1084,1558366973212639306),(1085,3514721),(1086,3579064702804748001312),(1087,29319808793399880902377504),(1088,3481935),(1089,1026944424864284817),(1090,1925166),(1091,11437247068317392617499),(1092,3449143),(1093,9187577553474769576146),(1094,35737886392352),(1095,3416379),(1096,1540294301392265303),(1097,105562915291200),(1098,102264380407866),(1099,851282596235452572),(1100,869296995013394588),(1101,35738154893344),(1102,292764765258981393),(1105,3481903),(1106,8634112177563386011744),(1109,6979977264),(1111,13355929156955450859567),(1112,14429536280),(1113,56628540203050),(1114,103908211286048),(1115,3449175),(1116,1657384041869484049),(1117,12953518129),(1118,837768498281513018),(1121,3547439),(1124,986341650614378528),(1125,1657383492113670191),(1126,3416445),(1128,35737886384160),(1129,63779392602162),(1130,1612398074918617126),(1131,3383631),(1133,1121521666642018461),(1134,8486484121853924925523),(1135,109416420787301503696896074),(1136,7181402172),(1137,8486340029205837258813),(1138,1121523865060548665),(1139,1612355193964904486),(1140,9150593986737598595169),(1142,235851150450770),(1144,842273747780321437),(1145,247606446115881703097323814922),(1146,16711983288),(1147,3481969),(1149,123159933321309),(1150,15906513068),(1151,85771706048540),(1152,8120967253),(1154,128657559011466),(1155,990906827523883148),(1156,8486484158686758821927),(1158,2454458794357690884590477941071906),(1160,851282596570955932),(1164,206716307021912),(1165,1053921483749416976),(1170,13872496542762679066649),(1172,1360145915297783846),(1175,1666398390298755122),(1176,13651135613327402033207),(1177,2028481148842970340628111674376226),(1178,810742502202146832),(1180,12550553738),(1181,13355960682153648021546),(1182,837748699420827695),(1187,1396217597028425783),(1189,15369437304),(1190,8634112159971199967296),(1192,183625354764368),(1194,1666466560019808306),(1196,2398324455052692160537),(1199,9150598490337225965712),(1202,53332421574688),(1203,1053945129088696458),(1204,8301971678660090011788),(1205,1121521666105204940),(1206,208914390679612),(1209,911160442019496553499058372642),(1212,202317320814640),(1213,136903694032953),(1215,1058469622188753101),(1217,1026942225639629000),(1218,14698561741),(1220,136354543091917),(1221,15089887047995372142626),(1222,1026944424662982860),(1223,199018785882154),(1224,1121521666642092236),(1229,1026944424931451080),(1230,13872496542762007986201),(1239,106115020210320),(1240,8670992152169519997106),(1241,32946327961798488759795746),(1242,15089887047994768236578),(1248,1612345298024849446),(1249,106115422855338),(1250,990908480281485469),(1251,8485795039221945589799),(1256,864790096045736000),(1259,12148138130),(1260,123709823754385),(1265,84629271881429189285584913),(1268,199018786078794),(1275,1504261105521393734),(1276,1657384043413250121),(1277,202317388120161),(1285,129207382007947),(1301,1585320400987529296),(1302,1035945570160394329),(1308,1121520017039089872),(1313,16711983320),(1315,106115422896285),(1321,188023401283671),(1323,14631510227),(1325,120956816359563),(1333,136905572950073),(1334,128654538801323),(1335,8633567165039774171176),(1342,13355924648406880313355),(1346,7121289988148416364689),(1347,15200986377992186560592),(1350,869295894830579856),(1352,2028466291749552949036331521163270),(1354,1666466560019808338),(1355,1441187618846343200),(1360,202317321011280),(1365,136904567431383),(1366,1441187618846277664),(1367,118761684885575),(1368,6510313560),(1369,202317321011297),(1370,13873608934620693921833),(1371,208914994782300),(1372,1711434386572664924),(1374,188022394642439),(1375,1121521666642018508),(1377,1062978719843696715),(1379,8412584596254762442891),(1387,129205234262155),(1390,111829881506892948957519927),(1394,1121523315305357481),(1401,36574323072387726801436706),(1403,1116992769656299574),(1404,1117010367546597430),(1405,1053962166686457949),(1406,129205167079599),(1410,1711427238203187229),(1411,36574027906474746008993826),(1412,129205167079563),(1417,1026944424931295389),(1418,819754099772031030),(1420,105564861513792),(1423,7121294492848293650486),(1427,14362787979),(1434,1466506),(1435,238047489024042),(1441,9150688559029829476539),(1442,3947963555482121273361),(1443,119861196963930),(1448,11437499272096421175334),(1449,15906611372),(1455,8486511180284925698087),(1456,1414162722278776874),(1460,202317119225873),(1462,1035945574924869696),(1472,282281160255261575416230772770),(1473,12617998483),(1475,11745247248),(1478,119857237205085),(1484,846779546699473066),(1485,1540283),(1487,99517682008208),(1494,15705268371),(1495,121510666248348),(1496,123709689503900),(1499,15100256345),(1500,15100223569),(1501,1026944424327389329),(1505,1896078671618916402),(1506,4464639043075850993704),(1507,13355929156955920621615),(1511,15369470010),(1512,517290349550164463064228655564797193322530),(1514,101167351873674),(1515,136354474958935),(1517,14295900304),(1518,136354475982937),(1521,1049465171511795922),(1522,1053965472469172313),(1526,1053941280395296874),(1529,123159396450397),(1530,7121262966551994310710),(1531,125359426855069),(1532,1026944424528707788),(1534,8412728729038447386839),(1538,129204830519342),(1542,119860794843274),(1545,12282323082),(1546,15100256337),(1552,1117021365884239977),(1553,1035926881885814886),(1558,103371422700298190545748056),(1562,1630361895557619754),(1565,128657893728352),(1566,8412728729038313152669),(1567,183625354764305),(1574,8412557571359201657000),(1580,1693419988130259000),(1582,129207314825355),(1584,12323542060399070216279),(1588,136903225057464),(1597,1396179110363332663),(1600,136904298914000),(1607,1950117466483327023),(1608,1008926170479853643),(1610,85771571437601),(1611,113648177664765879021682744),(1613,1117021357562339383),(1614,9150620988537844391975),(1618,8634112112688173015079),(1619,96722699510146236577939504),(1620,1630361895557357615),(1624,106115422855313),(1626,14942313113000029519938),(1627,2434178864865468816027776591470626),(1628,15052993577442286829634),(1629,247607957310063223079140941863),(1632,12953542813),(1633,123617129618052973334986786),(1641,123155101392992),(1647,1026944424595398801),(1648,202317119365137),(1658,981883686357368922),(1660,2028481148842970340620963707944994),(1665,10884029392041627942946),(1667,136902151151773),(1670,1441187618846343215),(1671,1116994968679555130),(1672,108211921663782136115421222),(1675,1396172513025081391),(1676,6641602578040792817697),(1677,166038134448170),(1678,170436717895718),(1681,128657559044278),(1683,136902151053457),(1687,6510305368),(1689,981863890114289697),(1699,71335294344911141041684618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546780 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108421d860b0e2d 0x14043f680230ca2 0x23344e882d1059e 0x38406f80db08a6) (w 0x14fc1274023855e 0x1e040d7840c8147 0x9043fa80a30ef6 0x2744011877b0b5a)) (q (w 0x36c07080df0b86 0x28e28187e88047 0x316405140238046 0x1b440e89d10b5a) (w 0x125424d86db0dda 0x36c15780df01c2 0x1dc0118aab0fea 0x9c45e740238046))) (q (q (w 0x6442d6883104d2 0x36c4e8802303b6 0x2742011c0df01c2 0x37c06d83950b2a) (w 0x1782011c02301c2 0x28e070878104b6 0x36c4e8845d0c85 0x8c3ee80df01c2)) (q (w 0x274405b83ce8483 0x1f7406f80e101b6 0x64412040b78046 0x36c25a424183b6) (w 0x8c3ee80df01c2 0x4b44fc8cb8849f 0x1ecc39e848b09de 0x27440cc80230fba)))) (q (q (q (w 0x4b606f80e101b6 0x76c09685010fd9 0x27442858641155a 0x36c3c880230fba) (w 0x19cc22e80e101be 0x1f7461181030c0e 0x37c06d89d10046 0x9c4120850301c2)) (q (w 0x37c07080db13a2 0x13bc33c412d8f22 0x1f2409642418846 0x8c34687dc84b7) (w 0xa560818649049e 0x1b0c2888363008d 0x1ecc39e848b0afa 0x184c0c880230fba))) (q (q (w 0x38406d89d111a2 0x40c339824f01be 0x11e14a825b03b6 0x20044da85710a5d) (w 0x122c44d864303c6 0x170c4e887b30e7a 0x36c217842d008e 0x8c3ee80e101be)) (q (w 0x14043f684ad016e 0x76c22e8612816f 0x37c06d89d1016e 0x2de01187dd01c2) (w 0x2da0f1c3671171 0x1d6205bc12d0d52 0x36c07083cb1486 0x1a6c023802301be))))) (q (q (q (q (w 0x117405b80230fba 0x37c07080db13a2 0x3462011c0230fba 0x37c06d80e11982) (w 0x330438b40478046 0x8c02381f90862 0x13143338cf8808f 0x1fd4372855b10d2)) (q (w 0x1a843d9873d0916 0x19cc4fd81510222 0x11c05187910206 0x2de27780230106) (w 0x17bc05b894711e9 0x28c3c8877b088a 0x2de0118083008e 0x20c3bd87d70145))) (q (q (w 0x23d410780470f22 0x24341e2412d8046 0x1dec3d9873d0916 0x28c09686e50fea) (w 0x93e0118083008e 0x8542af89b313f5 0x24043bd87b30e7a 0x40c339868f156a)) (q (w 0x20c02380a30dca 0x93c1f183590046 0x1fa2127c12d0fea 0x1a3c1278c5909fe) (w 0x4b43fa86e50206 0x11c05180b70fda 0x1dea023c0230106 0x28e01180831a3a)))) (q (q (q (w 0x76c3bd88bb0cdd 0x17bc05180230106 0x76c3bd80ef088a 0xeea05bc0230106) (w 0x170c1e580e50b4a 0x252c5558a430146 0x36c24a80e10fea 0x11c3ee849701be)) (q (w 0x6bc37687808147 0x37c06d80e1081a 0x12b401180830ef6 0x1bdc2f2822104d2) (w 0x28c2ac877b01c2 0x11142f7806d116e 0x13fc3f680230106 0x2de05b87e90147))) (q (q (w 0x2a1a096c2450a49 0xd7423a83cb0206 0xb3c16586d506da 0x1f7455587f50046) (w 0x20c25e812d008e 0x2aac3fa8023016e 0x28c61180470fba 0x8e07080db01be)) (q (w 0x22dc23a83cb0775 0x25441a782dd00da 0x37c2e180a31846 0x11a444080db01c2) (w 0x8e01180470fba 0x11e20382390f09 0xe5a051c4af1519 0x327205bc6d10d72)))))) (q (q (q (q (q (w 0x6ec5e140db8442 0x186444a847b00da 0xeac40540df8ca6 0x17452b83930592) (w 0x4b61fe8bd481c3 0x12ca11cc023158d 0x2cdc222424f8046 0x44033877684b7)) (q (w 0xb4a033c32305fe 0x8c42442958046 0xb2e0118872855f 0x2642167c0231319) (w 0x8c00342d18046 0x160118004800f 0x2eea169c02312d5 0x8c4c143238046))) (q (q (w 0xe560118c4c8727 0x17521d5c02311b5 0x8c2e343cf8046 0xff6011843c87c7) (w 0x266a203c0230e81 0x8c61e44338046 0x11760118b12887b 0x337a245c0230ec9)) (q (w 0x8c44144958046 0x41e0118106892f 0xaca24dc02317f1 0x8c08e42b38046) (w 0x71e01181c6823b 0xe02259c0230aa1 0x8c08a43818046 0x12d601187bc822b)))) (q (q (q (w 0x2afa27ec0230bcd 0x8c00045258046 0x70601181c08003 0x20ca113c023044d) (w 0x8c5fb45518046 0x8e0118bfc8ab7 0x6fc39d8bad1921 0x1194314803b0072)) (q (w 0x9a42ae41bf8fc2 0x83c15c82b50306 0x190c1d28cb68abf 0x165625688e11136) (w 0x2ab22d2c5d70695 0x43e1388a97021e 0xaee15e82bb0c41 0x29aa15ec44d0831))) (q (q (w 0x234c206883f0a7a 0x16b61918a388b53 0x141a0a2c0710289 0x4417c821f0802) (w 0x1764398808304ea 0x1bc437081d70a7e 0x1a3c35088710dd2 0xbe615d845b0206)) (q (w 0x4c200c0730c6d 0x20c00881bb00f6 0x200c05987ad0dba 0xbe43ec87990dfe) (w 0x2764167407b88b6 0x6bc29e853285f3 0x3144e087428a0f 0x15943e245b9817e))))) (q (q (q (q (w 0x30c1ad83b28b7b 0xf5c19840c3841a 0x170e15d86148663 0x4da0b6c2a502d9) (w 0xaec2c941378576 0xb1615d82c48b27 0x1a7a2e3c2bb0c2d 0xaec30e45d58576)) (q (w 0x162615d85888baf 0x26ca2f0c2bb0d11 0xaec58345e58576 0x17c615d8af28bcf) (w 0x2622fbc2bb1969 0xaec65d40998576 0x82615d82088c17 0xb8230ac2bb12e5))) (q (q (w 0xaec2b842e18576 0x13e15d804e8ae3 0x146a17ac2bb05e9 0xaec2bf451b8576) (w 0x3e15d800e8aff 0x132a30bc2bb1265 0x3a420642bb8576 0xf2c1e180e98822)) (q (w 0x18760418b1e8997 0x192310c08317e9 0x20c0a240658106 0x189604186a48c47) (w 0x1a02124c0830491 0xc1db46278106 0x1db45a286c4876f 0x1ffa31bc77f0ede)))) (q (q (q (w 0x1dfc3d4879502f6 0x63e0c7817282f7 0x19cc089826b0f49 0x40c455888d0c86) (w 0x13242e3866484d7 0x1454289811309e2 0x119428e88ec8993 0x13c61108143081a)) (q (w 0x95a18ac31514f9 0x1be200dc2550036 0x2212bc6d70166 0x16242c7422b8456) (w 0x163e69786f08a3b 0xa4614982911269 0x168463d82a104a9 0x6ec03684451112))) (q (q (w 0xa4e27782b084ab 0x784158c2f71029 0x192415582ad03de 0x128429146518c0e) (w 0x19764da85d68943 0x1454289815b0ca1 0xdc21187368cc7 0x1b72332c0730d72)) (q (w 0x19942f483e70802 0x17a608186490166 0x107c0f680270199 0x1cc1c580831982) (w 0x19d447f8c948ceb 0x17a605585e900e6 0x50a33bc07311fd 0x19e636e86cd07ce))))))) (q (q (q (q (q (q (w 0x19e420083e70545 0x17a405980830022 0x31e1f680c68547 0x1a5a1f6c1bb0409) (w 0x3462005c1bb0016 0x349c3848cb10eba 0xf3c41188bc8803 0x2ac2008d0707fe)) (q (w 0x194a200c2a31a4e 0xd640e8885109fe 0x76c01b81830cde 0x39c0ac80988bd3) (w 0x1614101817301da 0x230c2f7808d04a6 0x1114206800f0d42 0x19d439b86650206))) (q (q (w 0x17a415c820f0fae 0xe40ed8a8504d2 0x1cc01b86051a0e 0x2cc04180110133) (w 0x19da0acc2a30802 0xada0acc1590156 0x341c148893502c2 0xf2c35c8ab082c3)) (q (w 0x5860288161095e 0x41437e844707d9 0x17bc1db828b0522 0x584082c4450456) (w 0x2e1c0ed8d0708b6 0xa8c0ac8c9500e6 0x58604180110166 0x76c0b081050ce9)))) (q (q (q (w 0x32546838073170e 0x116c041801102b2 0x1ea059c2a30166 0xea203dcd331982) (w 0x8e469984af0796 0x341c11583b706b6 0xc34081864900f6 0x3dc35d807308b6)) (q (w 0xf2203dc0b30626 0xb540108a5b075a 0xf2c314834b0456 0x1441ad858f08ca) (w 0x1cc07b86bb00f6 0x116c059830d0626 0x2ce14686f280f7 0x3de3c685a30fc1))) (q (q (w 0x443ef88050cdd 0x3dc27f81db0106 0xec0ed81f10da2 0x94411807b03b2) (w 0x1b42082c07b03b2 0x41438980a703e2 0x118a082c07b0166 0x56602884710786)) (q (w 0x2c044824f0c61 0x22540668b4702b2 0x152a0acc07300ca 0xae4323804907e2) (w 0x10341078221056a 0x22540ac81ed0376 0x20c0088073019a 0x126082807b0166))))) (q (q (q (q (w 0x1220accb3504cd 0x1c22024c0370f8e 0x3a20b0c6c7014e 0xf0c1f886dd0f96) (w 0x22400584710796 0x44300875b03d2 0x29c01381050106 0x2cc024809102c2)) (q (w 0xfc4051400b80f6 0x103410787cb0147 0x29c0b0800b0376 0x2cc04180110122) (w 0x414024816b00f6 0x1c7c11084ca8017 0x11cc1f583f1044e 0x2cc3ad84710e66))) (q (q (w 0x414013800b00f6 0x1c7a048c0830022 0x103410782210146 0x440b581610376) (w 0x10f40fa40a38106 0x19c422e422b87d6 0x11d4148c43b04a7 0x244051822b08e2)) (q (w 0x12403d80b30016 0x1a9a005c021020a 0x13fc38d40918442 0x64c33785a30e32) (w 0x58404180110d7a 0x28e03d80b30092 0x419b81870db9 0xa8e23884750842)))) (q (q (q (w 0x23c2128b9f112d 0x28c05382a307e2 0x1240b0810502d6 0x12d2051c07b0166) (w 0xfbc21e82a3844e 0x1764142430d87d6 0x11419b808f04d2 0xc3423884750842)) (q (w 0x5ac082800b0146 0x10ac0ee400b8092 0x146a051c5590bb2 0xf2c0c981430a92) (w 0x10ac23887010d7a 0x1852186c421084e 0xc4e38086bd0326 0x1b6427f84470405))) (q (q (w 0x15242a38313014e 0x88418688e10b06 0x17bc08186a10ce6 0xc360418011088a) (w 0xd3c189c05108e5 0x9a40f480a3061a 0x1564082808f0516 0x2cc024800b02d6)) (q (w 0x18943ad40a380f6 0xb2c49c8025004e 0x2c05181e980e6 0x29c36e40a3820a) (w 0xfc4202430d8e3e 0x12403d80b3061a 0x28c082800b03d2 0x945cc83b68147)))))) (q (q (q (q (q (w 0x28c14582b5007a 0x2e005804902d6 0x9145f684cd0571 0x354068800909d6) (w 0xce419780cd0192 0xfbc1f882cf096a 0x75401d80730106 0x11d414880448093)) (q (w 0x772022c04908e2 0x419b830d030e 0x76c3e4804502c2 0x11d403d80b30016) (w 0x12608284710842 0x1241f8817d0849 0x76c3e48105008a 0x2c0ed80390016))) (q (q (w 0x130c28181068017 0x68c21283f109fa 0x130c0834049849e 0xbe4238407b88e2) (w 0x4162fb80ce8147 0x1f843c68c8f0889 0x3340658556820f 0x4763aa811c8197)) (q (w 0x16436480a70e15 0x111c05887a682c3 0x230c00881750cde 0x1544238417d888a) (w 0x176418641e98876 0x10dc0e08323066e 0xa3423884750842 0xc6c02c88928383)))) (q (q (q (w 0xfac1678023092e 0x1dc0f480730382 0x1dc0f480470016 0xdc36441c18016) (w 0x1c2c449828d014e 0x29e039800b015a 0x29c21d87330545 0x224a053c1c1070a)) (q (w 0x1cc005873b010e 0xdc2e041c1814e 0x29e053800b0382 0x1cc05a80f10e6d) (w 0x7c4053800b0342 0x3c600585c1006e 0xb3c238825300a1 0x9160b0828c8383))) (q (q (w 0x912129c00b0382 0x2c43c242458016 0xbc115428b8d8e 0xbc40f8892805f) (w 0x110c03984770032 0x66122849b0016 0x224c00480b10265 0x94a115c0730016)) (q (w 0x8ac01089070886 0x3c405382450032 0x1c2c0c387ac8033 0x176438f42458f0a) (w 0x10f402382450152 0xfc400584730842 0x91614684750626 0x23f442884eb17d9))))) (q (q (q (q (w 0x35406980d10322 0x224c06680c9112a 0x2c01c81db00e6 0x29c1228c0d069e) (w 0x1d8a053c01901e2 0xdc05340f18322 0x246c1a640198032 0x165c2eb40a789a2)) (q (w 0x1034134825e848b 0x6403b80111062 0x10403b80110432 0xdc4158025051a) (w 0x1f240ed80730016 0x93c05640198032 0x8ac00580731126 0x70424d40198032))) (q (q (w 0x7c405a81a0815b 0x2c00c81d70b82 0x6601b87c68017 0x8843eb80d50195) (w 0x26444a87270c8e 0x1dc39388b1007e 0x26601b8073112a 0x19ba065c219046d)) (q (w 0x70603986190322 0x1d1413582ef0695 0x18a407f819106b2 0x76c0e0849d08ca) (w 0x2f444a87270016 0x1cc01b80990342 0x640f8803900ee 0x11840ab85848033)))) (q (q (q (w 0x171c2878511019e 0x2f62a388290be2 0xd8c12185790a1d 0x87c10a8561017a) (w 0x1c8446686730d1e 0x2f61ea84530206 0x27a07fc6330e35 0x116c5f280570826)) (q (w 0x2bea02bc2c10016 0xc845588421082e 0xdcc02b802b0062 0x2f94232863b08a2) (w 0x2c0da845b0df6 0xc62a481048057 0xae07f802b0605 0xac02bc35905d1))) (q (q (w 0x2f943a2409f8faa 0x101a07fc02b08b6 0x41616981150592 0xac660807d0e35) (w 0x55e07783ec80fb 0x15dc25d85e513f5 0x31ec107821d0426 0xf7c1f284210232)) (q (w 0x17bc0f7868d0796 0x40c22286490ce6 0x20c3bf802b0e8e 0x1f43ca80ff0df6) (w 0x3fe11c83b680fb 0x259203ec07d013d 0x1f43ff83e70056 0x19fc03c409f8df6)))))))) (q (q (q (q (q (q (q (w 0x2494210853f0232 0x40c324868f08ce 0x1dfc015809f0faa 0x1f43ff83e70106) (w 0x4fc0ed407d8df6 0x4fe16e85bc813f 0x147a0d0c2710f85 0x3bc1a18205035e)) (q (w 0x84e1ff848a8383 0x3a210ac26d0555 0x1e9a10ec4650b22 0xe243c4421f8e06) (w 0x8de47d869a8457 0x8e603688b702c9 0x43a129c8550f25 0x114c44781030c0e))) (q (q (w 0x5da12fc641021f 0x1652148c0c1017e 0x1f6c3f082a384e2 0x12f405e42c18e72) (w 0x1ffc1ac8598817b 0x1dfa169c7d90ff6 0xbbe3b68707096e 0x1c943b682a30efd)) (q (w 0xbd217cc76f0ef2 0x6440ba43038212 0xc4e48c87f2861b 0x1e6409087510f19) (w 0xd6432885148637 0xcbe55789f68643 0xce624784910a21 0xe5a1a5c5970ae1)))) (q (q (q (w 0xc821a6c351085e 0x85630382150ce6 0xcc383826f0bf1 0x123c24889fa8643) (w 0xc6e687831a86a3 0x14f426c84790a65 0xe16098866709ee 0x101a1c4c0bf02dd)) (q (w 0xe5e21b84390046 0xd4c2bf82a10ab9 0x13bc0c888cb10d6 0x19cc3c787990f2a) (w 0xb0a150c1030d42 0x86c10043ad8436 0x1b4444877d0376 0x4c427b84d88787))) (q (q (w 0xf2661085148263 0x1a341efc4210231 0xf9e1ea81ee87cb 0xfbe24984910b01) (w 0x10063fd88910fb1 0x2c0da83d90b69 0x2fb40928cf487b3 0x85c0cc82ac880b)) (q (w 0x2a5c25d88e4855b 0x104e1388555095a 0xb1c16483f3080d 0x1ae035868c858f) (w 0x190a087c7eb021d 0xb2608186730cc6 0xb9c40583731529 0x314315874685cf))))) (q (q (q (q (w 0x130c21940c58182 0x4d438d43f388e2 0xe2c32b8104880f 0x109e0df81da820b) (w 0x10be291853f0fb1 0x41e42e802b020d 0xfcc27e83f70865 0x12ec16a84f487ef)) (q (w 0x5d45b484d101ca 0xdb221bc93d0d8e 0x1f8221ec4730e66 0x1f43f0402b8056) (w 0x110e07788d480fb 0x118607788871165 0x2f600580bd0369 0x6de0db82750b3d))) (q (q (w 0x9d61e583f30d8d 0x11de3c988910f15 0x12463c985750d8d 0x125e1fb81a30849) (w 0x1e4c37480910f31 0x164c00e898e8123 0x20d225acb61019e 0xb437844b78842)) (q (w 0xad2261c7d91212 0x6ec2e98269128e 0x113e22784468997 0x133622288c31251) (w 0x136630c81571129 0xdc505820b096d 0x17bc03984d8896f 0x76c25b84d9888a)))) (q (q (q (w 0x16f43a244eb8a02 0x94c1f680ef09eb 0x14040ed84eb0026 0x11142f784650c52) (w 0x140e1ea874489d7 0x20c1f68b5f1109 0x143e3c684450bde 0x3740a644eb89d6)) (q (w 0x343c403411d823a 0xd6c1748736829b 0x76a1adc66500e6 0x24241f644d989b2) (w 0x11142f780830f16 0x119443d840b0a37 0x13ae28784eb110a 0x143e001831d0f2d))) (q (q (w 0x79e346850303cd 0x11f432d8cc318f5 0x14fc178852304ee 0x11142f781bb093a) (w 0x10ba23ec06d0d0a 0x13aa217c1bb15ba 0x8cc37144eb89fe 0xec119c2850c32)) (q (w 0x17bc0a684cb03b6 0x13ac03e84450b42 0x141401d83768a3f 0x14162758bad0a3e) (w 0x76c01d80730465 0x16842f7814d0996 0xb4a0a6c07d088a 0x14140a680130a06)))))) (q (q (q (q (q (w 0x12ec2aa414d89d6 0xcbc02a42338ade 0x18b4119853d0b0e 0xc9417382eb0baa) (w 0xd6434683cb0742 0x18a43c78767100e 0x1b4342846510f6 0x1561dc84530cd6)) (q (w 0xdcc23d89551115 0x1cc01d80df0c32 0x1b434287450796 0x1540dd84cb03b6) (w 0x53422285a10bde 0x94a06fc4eb00fa 0x1322119c4650c52 0x83c15c818312a2))) (q (q (w 0x1a341d083d318f6 0x18a43a2835906a2 0x11142f7846510f6 0x4c11981030ce6) (w 0x1f40a6855901be 0x22c5e340df89d6 0x22940ed8b5f026a 0x20c3c681bf0fbe)) (q (w 0x37c229866b00fa 0x132c3d8408b89d6 0x11142d085ef01bf 0xdc21b81da829b) (w 0x18a403988950ae6 0x19cc22288c308ca 0x1f2129c3a70206 0x11142d085ef01be)))) (q (q (q (w 0x22e04584eb04a6 0xf9206fc0730ae5 0x1bca129c46510f6 0x1cc06642d38102) (w 0x18a442a40cd83da 0xc9600984f508ca 0x1f4a129c08b04a6 0x64c3378175089e)) (q (w 0x1a3447d86650132 0x230c232887b0106 0x7041fd432f888a 0x197c22285ef05ba) (w 0x15c3e9435180da 0x94c197801306a2 0x4a02bc50103b6 0x2d7c1a881c503e2))) (q (q (w 0x230c0ed80570fbe 0x13fc04184450a02 0xb7431d82d280af 0x2f743a2425388ca) (w 0x106401b8364865f 0x119443d838b019a 0x4442e6852a819b 0xf345598151069a)) (q (w 0x21ec31d852f0f36 0x1084081867308ca 0x334009868d06b2 0x1f4041846510f6) (w 0xaf2066c08b00ae 0x31c33a838b0f6e 0xaf60418078818f 0xaf2106c3590419))))) (q (q (q (q (w 0x33406382bd975a 0x1122045c0570116 0x21ec34688fb0132 0x21ec0f3801308ca) (w 0x3fc1ad40c788ca 0x14bc41a83cb095e 0x26668380990416 0x119443d8b8d0d19)) (q (w 0x3fe1ac80fc819b 0x21ec06680990026 0x22e04580c708ca 0x1b4408f8bad19a5) (w 0x6fc0ed80f7026a 0x15c03e808b0f1a 0x76c07784cc80af 0x12dc42987268117))) (q (q (w 0x2660418777053e 0x264063c2e90ee9 0x15c041877706b2 0x33657b829e8133) (w 0xadc30e823f15ed 0x54414f81830572 0x1ddc17780830eee 0x20c02b809900fa)) (q (w 0x2662d186c480af 0x3de27784311609 0x4a0dfc3730779 0x1b3a11fc33103da) (w 0x158a14fc6bd04b2 0x6ec29f8b510942 0xd961ed84f086b7 0x3a1d0c4bd1089)))) (q (q (q (w 0x123c47387990142 0x14040ed80ef0b6e 0x4c036865f05ba 0x132c65283ec8143) (w 0xe9e22285a10bde 0x1e4c3cc84bd0ff9 0x1b432f8083074e 0x1114461837e879b)) (q (w 0x2460d4809086ff 0x6a63ff80810df5 0x4641f1843b0b35 0x1adc13a882c87a7) (w 0x1e640ed84bd0a7e 0x126a06fc0df0f26 0xdcc4bf82cf070e 0x14040ed8c9d125e))) (q (q (w 0x20c06f81bb07da 0x40c34784450bde 0x16da06fc06d0d0a 0x1e4c3cc8275897a) (w 0x327420786f8859f 0xb3c0dd83ed01de 0x37c009850103b6 0x197c22285ef0106)) (q (w 0x20435d40df80da 0xe1e16e84bd16d2 0xb741c384d10db9 0x156c24b84250306) (w 0x119431d86290026 0x37c1e981030ce6 0x1b432f827487c7 0x9d42ba86dc84eb))))))) (q (q (q (q (q (q (w 0x9d42b483f284eb 0xf4c00983e303b6 0x278c2f843e381be 0xbac0c181430a26) (w 0x109437c8a2d06ba 0x156c24b86d7063e 0x11942d980df07a6 0x1fec3a181030ce6)) (q (w 0x5ca218c05707c6 0x60c207802d0c16 0x10c40ed84250df2 0x2441f187e70ff6) (w 0x156c22288c30bde 0x10c602b80df07a6 0x88428a8bb90e41 0x10de0818673097a))) (q (q (w 0x11263cc843f0fb1 0xfb410182210f31 0x32741788792891f 0x23c134848f01de) (w 0x136428d80b3006e 0x116c041850103b6 0x24c2178c4450bde 0x123e3c987fb11ba)) (q (w 0x14040ed8157059d 0x17bc1788013091e 0x1b4342865f088a 0xcec0fa862682af) (w 0x11cc4d7843d07d6 0x14428080a308e2 0x12646a342f182ae 0xd0c1ff8b2708f2)))) (q (q (q (w 0x197c04182750142 0x286009898900da 0x16bc2c4808d001d 0xb5c2f5845900d2) (w 0x1524305807f01da 0xb4040837b06ea 0xef40a1840f0442 0x1fec3e98a2d0df2)) (q (w 0xb3c2dc80a10fce 0x4c28081db023a 0x18ec2f7865f05e2 0x1194222806d0b66) (w 0x1bea016c43100ae 0x3bc26687ff086e 0x1fe1ae855480d3 0x194a046c0ef06fd))) (q (q (w 0xa1425e800900fe 0xf340ed803b0092 0x20c24281ed00e6 0xe1c2fe86dc8013) (w 0x1a40d181da8143 0x156c21281830142 0x4c04882dd0352 0x19cc232863b0012)) (q (w 0x7a43c340098206 0x6fc406406982aa 0x2eb40098a2d00ca 0x1be4110806903da) (w 0x121400487fb0fee 0x2604184650c76 0x1e543ff884f0fa9 0x1a44217879880d3))))) (q (q (q (q (w 0x1a6009806908f6 0x11d203fc07f0d8d 0x19841e5887706da 0x2ec40ee84490442) (w 0x116c0598049008a 0x11142d084650c8a 0x123a024c1030d42 0x76c024801300d2)) (q (w 0x1b4342865f079a 0x25e41e440498012 0x19cc02284250306 0x11cc1a780a30206) (w 0x116004804900a2 0x28c022808d03b5 0x116004804900a2 0x18fc26381971789))) (q (q (w 0x1b5c543814302ba 0x1143fd87d30fee 0x28c23983cb069e 0x116c059805108e2) (w 0x24229866b0206 0x1a7435740458092 0x60c15b82b90912 0x19cc01c843d0142)) (q (w 0xb740d489890092 0x18ec02280130206 0xb740d4808b08ca 0x4c04884650c76) (w 0xb5c09c4049808a 0xef421484db157a 0x94418884ef0102 0x1f4c3fb86f9145a)))) (q (q (q (w 0x16e402487e70ff6 0x2402280130122 0x1b432f84650c76 0xb4004c4530cd6) (w 0x24f4337402d80ae 0x14040ed80ef07da 0x1161fb84450bde 0x1404009835103b5)) (q (w 0x2b0a022c04507a6 0x5e4289834909da 0x121c28081db023a 0x40c33984650c52) (w 0x1141fb86d706ba 0x12628083dc808b 0x1161fb804507a6 0xfc4640833708e1))) (q (q (w 0x4c1f8807a80d3 0x1ee232863b08ee 0x1ec03484910025 0x14040ed80ef07da) (w 0x22e02284450bde 0xcfc24581a512d1 0x133c191844b08da 0x349c5d8805103ca)) (q (w 0x11c2050c38109fa 0x4a059c3f100a2 0x14040ed80b306a2 0xf72045c0450116) (w 0x10fc38c838100d2 0x168423286450a02 0x1e4c08186a1088a 0x22e04580450fa6)))))) (q (q (q (q (q (w 0x22c05980a10091 0x20c0f44045808a 0xfd4157841a8093 0x1492045c47108e6) (w 0x22c2198439022e 0x20c0f68d228117 0x114045811d890a 0xd4c14085e08117)) (q (w 0xa5c470839f06ae 0x1ec38486b50e92 0x19cc2ac878b0f2a 0x22c1c081030d42) (w 0x1ee27e8421008a 0x1f5404481a5009d 0x11b43f5871b17da 0x76c07783a7099a))) (q (q (w 0x2ec4267807b0072 0x22c02283811a4e 0x127c1ae83448073 0x1fc363831102ba) (w 0x1012027c78b0f2a 0x341c1d581d5069e 0x1a543ea407b878e 0x12fc104407f8e36)) (q (w 0x4c4252871109de 0x1ec03f847b0bf6 0x76c05f80eb05ba 0x6ec1f680130a42) (w 0x16842f78069074e 0x197c08186a1088a 0xe4027806d0d0a 0x18a4229866b0116)))) (q (q (q (w 0x1ea075c04508ca 0xa6436c407b85ba 0x4e461f829e8273 0x4c04681db00f6) (w 0xe402780eb0166 0x168423286450c52 0x19ac08186a1088a 0xe6045804508a6)) (q (w 0x341c0ea83c71845 0x96426e871903b6 0xe43c987d30fee 0x168423286450116) (w 0x19ac08186a1088a 0xb401cc04508a6 0x3e40ed402d80ae 0xf60b5803c809f))) (q (q (w 0x76a03dc16b029d 0xec0ed408b828e 0x2360c081da8077 0x402075c17f03b5) (w 0x5ac4d740f982d6 0x25e04b81da8203 0x76a0a3c16b0e99 0x2c640ed414f8d56)) (q (w 0x5e65c381da82ab 0x29b20bfc9d703b5 0x5ac4b3418182d6 0x68e0b58608832f) (w 0x76a014c16b0051 0x5ac43a41a595fa 0x7160b581c48353 0x17fa0eac16b075d))))) (q (q (q (q (w 0x5ac04741e582d6 0x7a60b58332811f 0xf7202fc05f03b5 0x5ac1af425982d6) (w 0xa161b081da84eb 0x76a14fc7c903b5 0x5ac4024247848e 0x76e1e381da82d7)) (q (w 0x1f7a0dac00b0369 0x2f74381425784ae 0xabe02b81b50016 0x282c20c805d0c31) (w 0x1fec1ea8ab10842 0x15c0da82af0fbe 0x1234230800e859f 0x17bc036865f0686))) (q (q (w 0xd6442d42f1888a 0xabc3ef87fb0fa6 0xabe02b81b5059e 0x74438c80ab0df1) (w 0x14dc37440ab8fbe 0xbc40e8c78d05ba 0x6d4167c06d116e 0xabc44280ab00ae)) (q (w 0xb3c44240ab80ae 0x2ac12b8057036a 0xde42d440ab80ae 0xabe3a5871884af) (w 0xaf20e8c1d10f25 0xaf605580570016 0x16c41058d33052d 0x1a84339842700fa)))) (q (q (q (w 0x15c05582bd0206 0x13fc055c0ab0612 0x2ae3d880aa857b 0x24e23580930b3d) (w 0x9dc1c281af0b3d 0xbfe1eb82fe859f 0x13142af80310821 0x2a1c2778189031a)) (q (w 0x1e641ac85c90486 0x1ca43c786cb0f1a 0x40c35086730016 0x6d405582bd00fa) (w 0x2c03c403180ae 0xaf402b8bad0487 0xb3c5e843338106 0xcfe0418242859f))) (q (q (w 0x41c00781890969 0x2f74189833f009a 0x230c081868f0016 0x114c33584450b42) (w 0x39c07680bf026a 0xaf403e8031099a 0x13ea018c0ab00ae 0x41e3c6878b06b2)) (q (w 0xeca109cd270425 0x82c69983a90b46 0x4d4265811f0426 0x1f40058d07020e) (w 0x40c35086730c92 0xc422285a10bde 0x15c0da80ab057a 0xd6414b40318666))))))))) (q (q (q (q (q (q (q (q (w 0xccc01882fb11f6 0x1f408186730d42 0x15a018c0ab057a 0xc604180310022) (w 0x15e016800b0121 0x18bc58284350589 0xb5c26383830bca 0x6e40d88721073e)) (q (w 0x103c11081430102 0x1c6451686f9077a 0x156c3a187e70ff6 0x100c06f83e30122) (w 0xb40da800b0062 0x119431d81030d42 0x8841b980e88123 0x1fec51686f9077a))) (q (q (w 0x55c02b888505e2 0xc4232863b0122 0x13fc01681b50016 0x1160228030805b) (w 0x1a403980371129 0x2a4443c40578062 0xb7c1e881bd08e2 0xfec1de82570b56)) (q (w 0x1ba402b805306f2 0x20c394878f0f16 0x1194322863b0062 0xb427f804480af) (w 0x260188009005b 0x12ec0f940458f62 0x29c0c98b6905aa 0x2edc1e240918db2)))) (q (q (q (w 0x24f42fe40a78e62 0x6fc02940ab8d8e 0xacc1e58023101a 0x2eb403280ab07e6) (w 0x29c232863b0f62 0x40c33986a10abe 0x1e643ca84ef0106 0x8e018802d0012)) (q (w 0x58c1f083e90b8d 0x21ac0978bc50286 0x38c32c86e9008a 0x8c3c587f102ba) (w 0x1e64277855f014e 0x1a84339878f0f2a 0x1274229866b0206 0x8e018802d0012))) (q (q (w 0xe742b180630bcd 0x1bec64d8187014e 0x1a3c229804903ba 0x6ec49780bf0206) (w 0x1ffc29f806d0d0a 0x16841f687b10996 0x1f52024c4450bde 0x1fac3ff804908fa)) (q (w 0xfb405f87b10996 0x2422285a10bde 0x1260118031005a 0x5cc107860b0819) (w 0x1b6408081931132 0x1fac22288c306fe 0x131c2f84063805a 0x1c842088b0505d6))))) (q (q (q (q (w 0xf2c64d84210866 0x1c6c03183f30566 0x40c35087470ffe 0x1ec4016855b0046) (w 0x18e02480310012 0x19609a8d1b0849 0x230c2ad87b100c6 0x8c0188009088a)) (q (w 0x14f400a83bc80c7 0x8bc207899d035e 0x18ec081868f00a6 0x241a00ac6fb08ca) (w 0x11cc056824f0676 0x1ffc64d801500a2 0xb403180490106 0x17c458240a78062))) (q (q (w 0x1314263871b0956 0xf2c3908143014e 0x326c00a805108e2 0x1d1c3ff87d50df6) (w 0xc404181030d42 0x18c0248023005a 0x2f440c4885c802b 0x13dc5c040a78fb2)) (q (w 0x2d8405388af186a 0x19cc24a83cb0626 0x230c08186a10d1e 0x114c33584450b42) (w 0xbc23840a7826a 0x96401e8051015a 0x133407380bf014e 0x18c022801500ca)))) (q (q (q (w 0x111446180230092 0x26004849d0062 0xfdc00ac0ab0f61 0x1e5401880090072) (w 0x15c0044023805a 0xa042a6402f8046 0x108438488e1156e 0x156401884fd0702)) (q (w 0x38c2f18687002a 0x114c350866b02ba 0x2cc029861b0206 0x1e54011878b005e) (w 0xe424e8083005a 0x1ec200ac0310012 0xbe034802384b2 0xbc3d8810504b1))) (q (q (w 0xc400483f70072 0x3941c08090805f 0x17bc2d083ed00fe 0x11143d886730c52) (w 0xe408181bb08ca 0x1f5400a80310012 0x3a022c02f005a 0x16c41c0871b0112)) (q (w 0xb43ea87eb002a 0x8c018802f0012 0x2401c80450166 0xa5a007c02f0062) (w 0xae44888167069e 0x230c42e8183056e 0x111400b86730d42 0x349c2108baf0206)))))) (q (q (q (q (q (w 0xe427e83810f62 0xbc00a80310012 0x2cc0114017801e 0xbc0078017029a) (w 0x240188039002a 0x11c421081868013 0x20c019870702a6 0xdcc0f58538801f)) (q (w 0x188415a81f709c2 0x109429482dd077a 0xf4c1f980530796 0x18ec234883b0066) (w 0x1b14081868f08ca 0x1db400788850d6e 0x1df43c184bd0062 0x1dd200ac0830012))) (q (q (w 0x3c00a80178e96 0xc401987070eda 0x5604180090f06 0x9e42aa8c1512d9) (w 0xcc383876d097a 0x1dfc3c1877d0062 0x20c00a81030d42 0xc1c36240158012)) (q (w 0x1dd41fb83368047 0x1a8432285a1087e 0x11c423a8465088a 0x1c1c3b681530206) (w 0x2400a80310066 0xf4c011402d8106 0x5c041877d07ee 0xcc383876d005a)))) (q (q (q (w 0x5401880830012 0x11c421088e0802b 0x5e041803302a6 0x1dd4044842b0b19) (w 0x9e400b811d0047 0x1dfc01987070eda 0xc40418009002a 0xaca00bc4ff002b)) (q (w 0x62c47086c50842 0xcc38382790efe 0x3c13c80230106 0xc401987070eda) (w 0x5c3bf8783002a 0x1ec2007c0830012 0x8e04183f70132 0x8c3ba831109c9))) (q (q (w 0x3c00b877f09de 0x1db40198707002a 0x2604180310012 0x1e4c3c68d0f0d4d) (w 0x240fd81210f32 0x4ac0c48170801f 0x12f4222847f1186 0x2f43d0401581de)) (q (w 0x2439687a30f4e 0x2d4428381fe802f 0x17bc081868f18b2 0x3bc2538479088a) (w 0x8e036865f097a 0x1bac1ed81ad0f39 0x11142f783ec805b 0x1e8c3d3801501de))))) (q (q (q (q (w 0x5600487850e5a 0x80a017c53f192d 0x86c22285ef01de 0xc644284d3002a) (w 0x86c0188d0d0f25 0x134c0818607002a 0x32741864015910a 0x7ec22288c3110a)) (q (w 0x5600a80090f5a 0x148a018c66f0f25 0x1e9a01cc493091a 0xc2022c00906a2) (w 0x243c280318322 0x15e68b87a68093 0x912031c0090d61 0x2402b4065897e))) (q (q (w 0x1240dd84450bde 0x812034c88500af 0x6ec034840d138e 0x221422285ef0092) (w 0x1141f2805280d3 0x2428b806903f6 0x190444281030c92 0x1e7a03fc8850092)) (q (w 0x1904044c35905d2 0x221428b804900fe 0x11e4221407f8012 0x14c1f881ed0cd2) (w 0x7ec00487a7008a 0x184c00a806d0cbe 0x2214004855b008e 0x14a048c06900fe)))) (q (q (q (w 0x221404880450166 0x5403481fb00fe 0x12644280490c82 0x6d4232863b03a1) (w 0xd44442407f8092 0xeea048c049036a 0x8442f285cd05ee 0x28ac28a84f9042e)) (q (w 0x6441ac861f010a 0x9c404887430fbe 0x6d42ac804500fe 0x19cc32486070092) (w 0x54232863b0206 0x114442407f910a 0x182022c049036a 0x6d424880918702))) (q (q (w 0x1fc0248045110a 0xd440da4099802a 0x2ae4258718814f 0x2b6442855b014e) (w 0x20ac0be83510df1 0x7ec44280090702 0x5402481b500fe 0x29c15787d2802b)) (q (w 0x221404c80ad002a 0x1fc0248069008a 0x140c3d0401589fe 0x2243d040458f5a) (w 0x1e1431e88d08093 0xa2c37440698012 0x8cc02a805280ff 0x1e3400a879503f6))))))) (q (q (q (q (q (q (w 0xf0c3fd400f801e 0xc2c210841c80ab 0x27a434680998a4e 0x19243d087a9129a) (w 0x19ac03686850206 0xd6c16140a788a6 0x1a3c0fd83ad00aa 0x1a1422285ef0206)) (q (w 0x1aa02ac01500da 0x149c1b981030c92 0x6ec036868508f6 0x2acc0ca82b080d7) (w 0x1f5c3a282150422 0x40c33980c500d6 0x29c02a8559021e 0x3c00a80090376))) (q (q (w 0x237c04c833c80ab 0x29c02a8c3b114a 0x19ac03686850012 0x3c0dd801508a6) (w 0x142c2d886b880ab 0x43c081867301ae 0x5400480550092 0x12408787bb001e)) (q (w 0x19ac004800f00aa 0x91a007c01508a6 0x82c22a4055975a 0x2c23286290b62) (w 0x54004800f00aa 0x15613d88f2801f 0x190c10881950275 0x27a400f80550136)))) (q (q (q (w 0x1e543c282ad0882 0x243c787930ece 0x114c33581030c0e 0x66c032401f802a) (w 0xd742fe830f0aaa 0x4c44f485450a86 0x1ea44a683050d92 0x114c335872d0f4e)) (q (w 0x19638786d680ab 0xe32035c3ad0fad 0x16c402a81a103be 0x1b434281bb0072) (w 0x7c00a800903f6 0x1a0c1ae87ce803f 0x484017405588aa 0x1b1a017c0090f32))) (q (q (w 0x13bc01786c10122 0x7ec00487950f0a 0x54081868f0ce6 0x1472007c01f001e) (w 0x12941be810d01e6 0xc5429385450af6 0x25341828b6d0262 0x7ec39687a70f52)) (q (w 0xe4229866b0cbe 0xbe03686850376 0x2c0da800f00d6 0x1ae0048015003e) (w 0x84417a81390fed 0x16c463d80c5054a 0x11142f7806b0ab2 0x1a1401781bb0072))))) (q (q (q (q (w 0x2c0da800f00da 0x3e0048015003e 0x4d412a401f80ae 0x7c018800e805f) (w 0x15e09a85308063 0x345c3fb406b8376 0x7c01881bb00d6 0x5422285ef001e)) (q (w 0x16c42e0400f8f62 0xc60608388803f 0x1ae277827d09bd 0x21b2048c069001d) (w 0xd2a04cc6c906ce 0x5441a681ef031a 0x1e8404c801900a6 0x40c339864903f6))) (q (q (w 0x1cb403686850072 0x6dc22285a10ed6 0x1ea40dd859f04ee 0x3c00a80910012) (w 0xdcc20b879e8137 0x2ae449784210812 0xe0438240a78616 0x26c05387ad015b)) (q (w 0x4d440484ef09b6 0x19cc00487a90ed6 0x11142d081030d42 0x114c335806d0d0a) (w 0x2440dd8015001e 0x6ec01c825e8137 0x26c02b806d0d0a 0xe600780910376)))) (q (q (q (w 0x33c29b85bb0171 0xc3c51581110b9a 0x6d41ac89fb02a2 0xfc27787a30e5a) (w 0x40c33986490132 0x1e8202bc4650c76 0x29c3d68057015a 0x13bc3b5827709b6)) (q (w 0x20242cf8093036e 0x1e143d481bb026a 0x40c35086730012 0x1b434284450b42) (w 0x5400784530cd6 0x18c01c40578072 0x24e1d580608123 0x2ae443583290afd))) (q (q (w 0x24404987990242 0x64446584ef069e 0x7ec004878f0f2a 0xe408186a10ce6) (w 0x111446180570062 0x329a048c00f002a 0x40c30380090bea 0xbc0488057002a)) (q (w 0x3c04880570072 0xe402b809102da 0x3c22285ef0b42 0x2418d8784801f) (w 0xe8c2a6402f8f1a 0x155201cc6b50d36 0x185c1b1852f05ee 0x9ec4c5868b0072)))))) (q (q (q (q (q (w 0x1e3401785590b2a 0x243c2878f0e52 0x6742d886c6805f 0x243c2879900ea) (w 0xe0436086c680af 0x15c2ac8595008e 0x181c33982ad005e 0x1ca400781fb0206)) (q (w 0x13bc00487850f1e 0xbe03480150f2a 0xdc442685490cb9 0x48425e8c5907b2) (w 0x1e143c787290f32 0x40c34786730012 0xc8c1b5853a80af 0xf2c1cd80570126))) (q (q (w 0x1b04363870307f6 0x1e140fd879305ba 0x1e5427780630012 0x6d400a81030ce6) (w 0xba02bc7b1005e 0xd22031c0090d62 0x63c360835d09aa 0xd3c04982a080d3)) (q (w 0x15c0c880630c7e 0x1ca43ca8785005e 0x7a017c0150012 0x64c42e40578012) (w 0x181c1d68a9680c7 0x1d601780150206 0x1e843d684bd1565 0x19cc0bd80750f4e)))) (q (q (q (w 0x540fd81030c0e 0x24e3d880918012 0x234204dc2cf0f59 0x127404d80a7875a) (w 0x19ac0bd80c50122 0x114c30386730d42 0x3c0fd80930206 0x2460048015005e)) (q (w 0x5c3d6405780ae 0xba00bc0910012 0x244015801701e2 0x26a00bc01500ae) (w 0x5c24e80f10e5a 0x19cc35084530cd6 0x5401580570206 0x244004800f005e))) (q (q (w 0x1241ac823e802f 0x121408186490dd6 0x1e8400a800f03f6 0x2463d880578012) (w 0x6d40eb83d7043d 0x1ec400487a10122 0x1e7c17583fc8123 0x1a1c01c84230bee)) (q (w 0x19642f1870b0616 0x38c07b8b6109b6 0x18ac35085a10cd6 0x1e8c081844508a6) (w 0x15c24e813509de 0x5c2ac802f001e 0x243d080150f52 0xe7c2f040398122))))) (q (q (q (q (w 0xbb42fb86b506d2 0x2e41eb84510a6e 0x22cc07186590b76 0x26407b8b61007e) (w 0x19cc35085a10c76 0x1114232862b0c92 0x4d401c81b50206 0x1ea43d084ef0122)) (q (w 0xbc00780090f46 0xe600b8559002a 0x1fdc07982db0951 0x4f415d8a6f0a12) (w 0x65408482a3085a 0x11142d080c50a16 0xfbc1c6806d0cbe 0x85c10886a104e2))) (q (q (w 0xfe0818607152e 0x196c3fb81fd1a21 0x26d4151801b0a12 0x1684062803f0212) (w 0xe34036865f088a 0x844350827107de 0x3c0818607152e 0x5c2ac8015005e)) (q (w 0x3c16087b10072 0x5c2ac8015005e 0xe34017401b8072 0x6c01c803f8322) (w 0x8440d8840c8037 0x1ce43ed8c3b0606 0x156401c802b010e 0x24007802f002e)))) (q (q (q (w 0xb200bc01b002a 0x1e9c09386a70076 0x1ec400481fb0f5a 0xeec29e80ba8037) (w 0x11c0298b6d095a 0xb6004855b03da 0xd3c1f8859900a5 0x94421083ab08e2)) (q (w 0x1e9c016879f0356 0x1ea401781fb090a 0x18ec00b801b001e 0x1ec4004801508ca) (w 0xa8a01cc075005b 0x6841f786fb0dc2 0xbc08186a104e2 0xe42ac8015005a))) (q (q (w 0x8c1674039801e 0x3c011c7ad024e 0x114c33586a10ce6 0x40c303817b018a) (w 0xbc0fd80150012 0x5401c80a70072 0x1d628384ac80af 0x1c141c080470ed6)) (q (w 0x243d48ca908f2 0x19cc0078017005e 0x19ac22285a10206 0x5401c805708a6) (w 0x15c01f803880af 0xbac21082e08073 0xfbc4c4831f087a 0x2c00b85b104e2)))))))) (q (q (q (q (q (q (w 0x6c161802f018a 0x5401c81030d42 0xfe1968ca68037 0x103427781b10211) (w 0x314303803f10ca 0x40c350827107de 0x8644bc86fa807f 0xeac1a7803f054a)) (q (w 0xbc00485b100b2 0x3c00d8559002e 0xe40818673005a 0x7ec011401b802a) (w 0x40c35086730e5a 0x2382011c4530cd6 0x11c385810b012a 0x19cc01180ad0012))) (q (q (w 0x3c00487a90206 0x6c01c8017005e 0x3434017400f802a 0x3c00d81030c0e) (w 0x8643b186fa802f 0x540178191002e 0x1bea007c00f0036 0x301200ac6d90162)) (q (w 0xcb41c64017801e 0x1b141b386368037 0x1ee2011c00f0012 0x1702016c6c70236) (w 0x64412d402f99a6 0x1f843d081350073 0x2064383403f8012 0x78403540578066)))) (q (q (q (w 0x2461eb883680d7 0x1db201fc03f0f19 0x3c004876f00ae 0x9bc203803880af) (w 0x3c03b876e8127 0x215400940958012 0x1e9c2328629012a 0x3c004876f001a)) (q (w 0x25600780cc801b 0x25604a87b1062d 0x3c011801905dd 0x40c30384128047) (w 0x8f41ac80170efe 0x254006800f0eda 0x14bc42a8564801b 0x3200bc4650c52))) (q (q (w 0xd6400b400d80ee 0x3600680130f62 0x5e00780770eed 0x2f5c379822d0acd) (w 0x1ec404ac7e5102e 0x40c34780090f42 0x26e00680170026 0xf2c1c6850d0825)) (q (w 0xb7445284a50e06 0x243d0878d0fbe 0x1b432f81030c0e 0x26c44287b10fc2) (w 0x3600680170026 0x644468897b1155 0xd6442f8783047a 0x3c004876f001a))))) (q (q (q (q (w 0x188c364401780ee 0x242ce87448137 0x2b600b80a78026 0x1b2c1eb826d0b7d) (w 0x217c455811303c2 0xd6446886130e8a 0x64400b8013001e 0xb22058c00d015a)) (q (w 0xd640c8885f0e9e 0x17cc11840b9893a 0xcc416485710982 0xcac1ac87451156) (w 0xce4468861303c2 0xc40c881030ce6 0x1194222887b1186 0x2b405885590063))) (q (q (w 0x3400780170026 0x36004800d0a2e 0x8a00bc07102a9 0xc9403b800f180a) (w 0x21fc3ba40238f62 0x1db41ac82250322 0x1dc00780090ede 0xcbc056c00d0046)) (q (w 0x29e05680a68163 0x1564053800f0061 0x8c05680130162 0x188c41585ca8047) (w 0x3c004876f0f0a 0x25403b80128063 0x3c3bb81030d1e 0x1f82053c0090f42)))) (q (q (q (w 0x1f6c3c682a3110a 0x156400487a10e72 0x36011800d014e 0x3401180090a2d) (w 0xfa053c7b1001b 0x3427f80a70046 0x1dbc190876c801b 0x8e004800d001e)) (q (w 0x20ec34888850f51 0x243d387ad08d2 0x20ec348403f8026 0x1c3c36e40a788d2) (w 0x2214032801b014e 0x4c004803f005a 0xfe2d8802300ee 0x1e643c9824d0d8d))) (q (q (w 0x1004516816480cb 0x11ba053c36f05ba 0x1a141f882e7022e 0x108415f40ad80da) (w 0x40c05686070d42 0x22143b7876d0ee6 0x3c00483f100ee 0x340a056c00d007e)) (q (w 0x190c07a815b0446 0xd7427986c1111a 0x16c437486c7033a 0x1fe43b384a50982) (w 0x1e3c3c282dd110a 0x23dc00780090e52 0x2c6234883b1102 0x242d882990d91)))))) (q (q (w 0xb3411340bb8026 0x10ec21e873308e6 0x12fc2848208817b 0x67425286d30d7a) (w 0x190c23d8199032a 0xb7405e80470036 0x221405d85b10b72 0x4c00680090162)) (q (w 0x1a84234866d1076 0x190a00dc0ad0206 0x1b5c05e819d11c6 0x2400d87a70b62) (w 0x10fc383401b801a 0x3c3b680330eea 0x11142d081030d42 0x56c4650c8a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1013431426623348850),(2,98967590600843),(3,98967590600851),(4,1581242),(5,1761313),(6,15033909280),(7,1523767),(8,12214255649),(9,14362820694),(10,1053921484755968033),(11,105565397712942),(12,123159732002961),(13,8486488664487087161376),(15,123158187589665),(17,136351925583904),(20,70730241085224981237751855),(21,128657893703713),(22,9150422809259828264992),(23,1008911879445938209),(24,6862670730613230141487),(25,123707273224246),(28,4362461226),(29,1138734),(30,9664806959),(31,9150620990736532095008),(32,105565666820160),(33,14021155919493440823394),(34,9150593972435423854624),(35,105565599793213),(36,1008926176183844896),(39,100616656707630),(40,121510666362994),(41,14362787926),(42,61483569709285438443652750380408430642),(43,1013412182953943072),(44,85771571175457),(47,136351992184878),(48,837755296960430113),(49,1360145915297783825),(50,111230326025536622551375930),(51,74961665939336812754042967),(52,111233499189733037753884689),(53,7464223872095772310528446144315426),(54,420),(58,1017876195129655347),(61,1053936882281431087),(62,128657894416490),(63,864793392700669985),(64,1540297598853234713),(65,1581239),(66,1441187618913452079),(67,1008911876157349921),(68,981890278393118752),(69,102815813951534),(70,1400878),(71,1116998823077609519),(72,6937123890990615127864070573129753),(73,8633778823776161980463),(74,113648177664786768400670785),(75,1859630),(76,111228259602847365264310319),(77,105565397712912),(78,117659958829144),(79,102815948431406),(80,75264118786714348398190706),(81,123709823836305),(82,1013422628717961364),(83,103372308198059129799860311),(85,1035913683047817249),(86,1013429775409528947),(87,54408008319310177917214753),(89,1121520016904872050),(91,106393737249296278226206736),(92,9150625445404536594464),(94,123709756252304),(97,67707741807523494688907296),(99,8043600124601229033504),(100,11476811914),(101,35737819201561),(104,11342594186),(105,11611029642),(106,12147900554),(109,614087779435048035776272326681),(112,1121522765683933395),(113,194621209362531),(117,11476983854),(124,126455112851503),(126,12987489665942444179488),(127,1585386922112114720),(129,413),(138,75264155635162102235725938),(140,120960977657970),(141,1116994966531817529),(143,1053965472737525802),(146,58829979648070),(147,136352328237113),(150,6752165932393956761632),(153,14429978648),(155,264949393471234821048244518918),(159,8486511197876642308167),(162,105565398376512),(163,1053958323831988271),(164,166037463367727),(167,842273195205484590),(172,12550750346),(176,864776900026048537),(178,12618608894186114187351),(181,1008885487811043375),(183,1360122824748253222),(188,9798270992),(191,12147900462),(192,128654404575279),(194,990906830745469085),(203,1053945129088401455),(207,1117021365079048272),(209,1053945126403850287),(210,129205167079470),(212,1053962721878499375),(214,118210386018368),(218,704545),(224,108210298300753607003660335),(225,136901748514995),(226,11142842306008380203046),(227,106115490078834),(228,1008911880117026877),(229,102816619585650),(230,1017933924591100018),(231,102816350888050),(233,819754100241612915),(234,648554084496171040),(235,123158187483160),(236,123159731847264),(237,136902151053358),(238,136349911769116),(239,79169199677464),(241,1657384043010334737),(242,648554084227735584),(243,106394622720074097120436256),(244,69521499588920502886522927),(248,123159731904608),(250,120960507420812),(252,6510313504),(261,15033565265),(262,117658213949472),(270,4464625524579582279735),(271,1035933473317773376),(274,986406528108871734),(276,9150449851748313432096),(277,1121520566727778418),(283,8265123215509063139360),(284,1035947768780882007),(288,3948040130969840508960),(289,12215009313),(291,1008911879445528609),(292,136351723962506),(293,9150449851747977658392),(297,1008872843897471063),(300,117660697362479),(301,3221610538),(302,517964540790104090),(309,2434141716387387684655361838825504),(313,1058448728984215667),(314,1360192650246217766),(321,14315123794699138383901),(322,102815814008878),(326,15101255704),(327,183625623232529),(328,20267261987),(329,7181393962),(330,14228750536),(332,6912925713),(333,1072111691360831840131811246127),(335,14429937710),(337,297140067762403910381937639456),(355,9187519000632232583282),(356,297136440615920113026936881184),(357,15101296859),(360,136904298930380),(361,12618581819260760940614),(364,9003069574291767058546),(369,1017933926738837618),(370,1117016417009008840),(377,15201058475169784070232),(380,579413973687907987383659184160),(382,128107803238514),(383,74961444114490435496763417),(388,15705358383),(395,136354878382177),(399,1117016417008943248),(401,123709286916241),(403,3579082717203190374425),(406,1053947875585507377),(408,12986944724889504055321),(410,9187577556224219463794),(416,1121520016770629777),(419,9187537010630480781426),(426,74961887327287293757808687),(434,544998782669348889),(439,12618689958979406848070),(443,8634062632472007491699),(448,136904298438801),(453,120410953375858),(455,1558296054712647754),(456,120410684416114),(457,121510599155912),(458,842273747646120104),(459,8523409193480704680050),(464,4464575984431777759257),(469,136904298856605),(472,1585320401322639377),(474,6937138747480012372036498965848089),(475,103366173892747),(479,188022327492678),(480,35737349390365),(487,98967590625448),(495,120410952581213),(499,1585333595798167584),(507,136904298946705),(508,13577857586123130929199),(509,5839142982),(517,193520556793888),(518,3758546994),(522,1053928081825734689),(531,128657893621806),(537,123709890977992),(542,123709823746192),(543,114860719424482289627127837),(546,432),(547,8486322008206566809616),(551,7139977687914897155813936638255136),(553,416),(554,12323479010009253855312),(555,981870486714064929),(558,123709890822301),(561,124258908258418),(562,428),(563,1585320401323098144),(564,424),(576,15705333875),(577,9150593986729410773024),(578,15705358563),(580,136355885326525),(581,8043744285425212391538),(588,15906472108),(598,7785504828),(600,1441187618040840221),(601,1121523865665241272),(609,767597786244236036133047689263),(616,22414934033),(619,102815746908274),(628,113648177664781276613640246),(638,136904298954897),(647,1058466323317743731),(652,9187496482082192269426),(656,1666451723256750181),(662,134704335839346),(663,53332220182560),(666,134154512908402),(672,136905573081177),(679,136905641074802),(681,9187514477788802637939),(685,15101288605),(694,32341164021669329658839087),(698,463918594066341905),(709,14020534422193027506236),(711,119853277708312),(716,481941791085092944),(722,826974172745823670129559617554),(723,166579770155046),(726,9187491979584224264337),(728,1187886),(734,1035951073959657561),(736,123158188392481),(737,247614305093047990154204168202),(738,3187043),(739,1824012830304206920),(743,3948017598677716951072),(744,792356587177400500631468638240),(748,66528171753532),(749,102816619585674),(750,8634058116780436717632),(751,1121499123901980838),(758,102816350814322),(759,3547447),(766,7181041681),(768,120410953302130),(769,1121523865061326963),(776,3547457),(777,35738154819616),(780,126453636218982),(785,12282110016),(786,869297543829405811),(788,3514703),(794,1121523865396904051),(796,9187514500331140194418),(797,3514711),(800,35738087710752),(801,35738154827808),(802,3514715),(809,128652659474538),(810,1058448729051324530),(811,9187491979034468393074),(815,3449191),(821,3416427),(822,3481963),(823,56628540211247),(829,120410080436338),(834,3449203),(838,193520556802080),(844,1121520564580032626),(854,11806208971389616259097),(859,6979706897),(898,13577668408550703497263),(902,986406527370879090),(910,1062978718233084019),(913,1117015860943978528),(915,100065357152310),(921,15101296841),(922,53332219789341),(923,119856566452314),(925,123155101335648),(927,120410885677171),(932,58830046847058),(933,62678270173213),(942,136902151200949),(944,1121530463204868153),(948,842273197286113395),(981,106115422920818),(983,1117015859333177401),(984,1892398),(986,1058466321841143872),(992,1053962723757473906),(993,292766964819165209),(1015,9150593986729276547159),(1029,1121530463070650568),(1032,129205569806509),(1033,3579082717203257483296),(1037,53332219764761),(1041,106115422830749),(1042,321),(1043,3383599),(1045,105562780344367),(1048,35738154893360),(1050,53332488618016),(1052,12349530257),(1054,105562780606528),(1056,4464630029828477091865),(1064,481929144553570351),(1067,1441187618644942880),(1068,58829979648048),(1073,127006478778432),(1074,1441187618846343216),(1075,3579064714900986708000),(1085,3514721),(1086,3579064702804748001312),(1088,3481935),(1090,1925166),(1092,3449143),(1094,35737886392352),(1095,3416379),(1096,1540294301392265303),(1097,105562915291200),(1101,35738154893344),(1102,292764765258981393),(1105,3481903),(1112,14429536280),(1113,56628540203050),(1114,103908211286048),(1115,3449175),(1121,3547439),(1124,986341650614378528),(1126,3416445),(1128,35737886384160),(1131,3383631),(1136,7181402172),(1137,8486340029205837258813),(1140,9150593986737598595169),(1144,842273747780321437),(1147,3481969),(1149,123159933321309),(1154,128657559011466),(1156,8486484158686758821927),(1181,13355960682153648021546),(1192,183625354764368),(1196,2398324455052692160537),(1199,9150598490337225965712),(1206,208914390679612),(1212,202317320814640),(1218,14698561741),(1220,136354543091917),(1240,8670992152169519997106),(1249,106115422855338),(1250,990908480281485469),(1285,129207382007947),(1302,1035945570160394329),(1308,1121520017039089872),(1315,106115422896285),(1321,188023401283671),(1323,14631510227),(1352,2028466291749552949036331521163270),(1360,202317321011280),(1371,208914994782300),(1387,129205234262155),(1394,1121523315305357481),(1404,1117010367546597430),(1405,1053962166686457949),(1412,129205167079563),(1418,819754099772031030),(1427,14362787979),(1434,1466506),(1441,9150688559029829476539),(1449,15906611372),(1455,8486511180284925698087),(1462,1035945574924869696),(1473,12617998483),(1478,119857237205085),(1485,1540283),(1494,15705268371),(1496,123709689503900),(1514,101167351873674),(1517,14295900304),(1518,136354475982937),(1521,1049465171511795922),(1522,1053965472469172313),(1529,123159396450397),(1538,129204830519342),(1545,12282323082),(1558,103371422700298190545748056),(1565,128657893728352),(1567,183625354764305),(1582,129207314825355),(1584,12323542060399070216279),(1588,136903225057464),(1600,136904298914000),(1610,85771571437601),(1619,96722699510146236577939504),(1624,106115422855313),(1632,12953542813),(1648,202317119365137),(1683,136902151053457),(1687,6510305368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546780 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c401d88910e6d 0x18ec05680770026 0x2b600d800d08ca 0x2c600780770ef9) (w 0x9ac3fb82d70249 0x1b5c0ce835d110a 0x156405880130b62 0x1d0c3c980090f4e)) (q (w 0xfc00d80ad0fa6 0x2f8c10384b28037 0xfc41c5865705c6 0x1442d6403f812e) (w 0xec12440978c72 0x221424281cd015b 0xbe2058c01b0046 0x2ee2ac800f0012))) (q (q (w 0x14f4550854114a5 0x1ea436484ad06ba 0x4c44287a70b62 0x242ad8047007e) (w 0x1afc36982a2807f 0x6742d8832d0d8e 0x156c023803f0c86 0x23dc44285590012)) (q (w 0x2ec232863b08d2 0x6c00680b1110a 0x2b603880ac807f 0x301405d40238046) (w 0x2c6011801b001e 0x15bc29e8ab70ca5 0xa5421e83010842 0x1bc13480a505a2)))) (q (q (q (w 0x2f545ed820f1136 0xe0400b803b0756 0x34442800900e2 0x2f5200bc1030d42) (w 0x226c10780710076 0x2400b85dd008e 0x6c44284850a32 0x5e01180b1007e)) (q (w 0x1cdc30c85990025 0xeac1a7865300ee 0x5a009c0710076 0x3200dc00d00ae) (w 0x128c268402380ae 0xdc124403f84ea 0xfc35b405780e2 0x1e9c0a2803f8d92))) (q (q (w 0xdc096406f8012 0x2f402340a580e2 0x220403780a503aa 0x3400484691146) (w 0x1e12037c01b002e 0x26a052c009087e 0x1e9c3d684bd0d6e 0x15c00d40b18012)) (q (w 0x5c320802c8177 0x6c00b80b10176 0x1c2c052874a8037 0x191400487850f3e) (w 0x114c466888f08ca 0x240238612805b 0xe0401680a58702 0x6c0378017001a))))) (q (q (q (q (w 0x2ee25186b680df 0xfe004803f0f4d 0x338426884a302e9 0x61205fc7930d8e) (w 0x2f6c634829508ba 0x2ec47140c18756 0x30435e84d102ea 0x23dc00680bf04de)) (q (w 0x79410780091056 0x220401f81d504d2 0x6c03784691146 0x6e3d88017802e) (w 0x1b1c3ca819d0bf9 0x8e011801a80df 0x15c364806310c5 0x6c01184691146))) (q (q (w 0x2ee0048785002e 0x2ec46886410235 0xe0436f40bb8036 0x1ea4031809a818b) (w 0x5c004878509fe 0x8c00d84691146 0x18e04986128047 0x18c36380690f29)) (q (w 0x83c05280c109fe 0x8c30988d104d2 0x1194314800d002e 0x2ec23488a311ee) (w 0xd74018400d8036 0x24364879f0f52 0x3400485c0802f 0x3c05880108037)))) (q (q (q (w 0x15c0084023801a 0x329a018c00f001a 0x15e3ff86fb045a 0x3400780ad0021) (w 0x1aec25e86b680c7 0x3184432822d0df2 0x23dc440860700ca 0x340da84690206)) (q (w 0x8c00480311056 0xa6c02b402380c6 0x11144188607041e 0xc400d40578206) (w 0x13fc05e80168037 0x3400486eb02c2 0x1bc1388056802f 0x20ac00b84ff0012))) (q (q (w 0x8c018801b015a 0x3c00680110012 0x188c05a802e8037 0x8e2e081d700e2) (w 0xbe00780110012 0x3400788390021 0x115c44888e28063 0x119431d802d010a)) (q (w 0x16c40da81030c0e 0xe041fb8031041e 0xb6006801b005e 0xc62a7856b0681) (w 0xc407082070a69 0xfdc005802d1072 0x6c017800f0022 0x15b420a402d801a)))))) (q (q (q (q (q (w 0x177410780610322 0x1ec402384ff1072 0x241fb8381005a 0x6c017800f0022) (w 0x11744e2402d801a 0xeac5ed8c6906da 0x4444280128063 0x2fa007c02f001e)) (q (w 0x20ac01f82a704e2 0xbc018820f0012 0x220445188f7005a 0x34081860708d2) (w 0xb405e800f0036 0x3e00d800d005e 0x52009c00900fd 0x1ec4415801710a2))) (q (q (w 0xeac1a7800f09fe 0x6c01780130012 0x1baa007c00d005a 0xb4007805902c2) (w 0x28b2004c00d0012 0x361b7816505ba 0x3e37888910df1 0x22009c2690451)) (q (w 0x15f40f140179046 0xcb436c86430762 0x1ea408186730c92 0xb614380088037) (w 0x22017c14b0011 0x984004403f8bda 0x15e1328008808f 0x22030c2630011)))) (q (q (q (w 0x72c004406384ce 0x1be04f800880cb 0x2203fc08b0011 0x73c004408b8512) (w 0x26e0a080088127 0x2204fc9b10011 0x291c00440a58caa 0x2c60a38008815b)) (q (w 0x2205dc8110011 0x1a6400440bd89ae 0x3063128008817f 0x22066cb9b0011) (w 0x2d0c00440cf9386 0x37e1ca800881af 0x22070c8f10011 0x330400440e99962))) (q (q (w 0x3ce0cb800881e3 0x2207ac1a30011 0x69400440f79612 0x4160d480088203) (w 0x22083cb830011 0x2b5c004410984e6 0x4362ef80088217 0x22087c1c30011)) (q (w 0x71c00441118ed2 0x45e16c80088227 0x2208dc7ab0011 0x1d7400440438086) (w 0x17e02f8008823b 0x22090c2850011 0x53c0044125853e 0x10602080088257))))) (q (q (q (q (w 0x22097c5db0011 0x13c086400982b2 0x9a402b404f8476 0x31e1ac80c68263) (w 0x4d63be893b0ee9 0x3ac1e782350219 0xdda027c04f00de 0x4940958885175a)) (q (w 0x19240f3805281d7 0x4e6092812b8206 0x4ee3ef88910f99 0x14c03688b70272) (w 0x163a09cc12501d6 0x494029801105fe 0x117c1bc8748827b 0xac029813d0fde))) (q (q (w 0x3ac09288850272 0x3ac03688b70276 0x2f72015c12500a6 0x49402988c9024a) (w 0x1b445b82d28273 0xb743f2812500a6 0x14c09c813b8fbe 0x5c0574139824a)) (q (w 0x32439d80d101a6 0x5e5d6824702fe 0x221409c803b0b62 0x14c09d81250256) (w 0x2b464a40af824a 0x16c401d801f007e 0x1f92015c0af0056 0x14c01587df04a6)))) (q (q (q (w 0x1a3c04a402b824a 0x20c3d081250f7e 0xae01583170206 0xfc1c8812100c5) (w 0x2214075803b120a 0xfec09f88c8807f 0x2214213409580a6 0x3c1eb8238815b)) (q (w 0x3f42d8820a815f 0x49402981030c92 0xde41fd403f807e 0x3463ef82dd0f9a) (w 0x5a01fc03f0159 0xfc01d85b1110a 0x14c05780d0802f 0x2b609284650c76))) (q (q (w 0x22c05f81db0915 0x22140668485003e 0xfc00b80ad024a 0x43c03140178056) (w 0x5e00b802b009e 0xcc383827f0555 0x4d43bf401f8ede 0xfe412801e8057)) (q (w 0x1bc08e81db079d 0xdac2a7880a809f 0xa6430c406f8646 0x221401d8bad02f2) (w 0x1e2045c12500a6 0x3c44af40ad824a 0x14d2057c5b1024a 0x24c02e87330912))))))) (q (q (q (q (q (q (w 0x49406680ad063e 0x2db404040bf8b62 0x9a4154824b0f5a 0x13a410081af00c2) (w 0x18442f7868f024e 0x119422281030c76 0x5c057812500a6 0x3405f40818116)) (q (w 0x119431d8243175a 0xec02f8b350202 0x2040928053002e 0x1e9c61f86c8801b) (w 0xaac3e181de80bf 0x2b406780068103 0x13e08e81db009e 0x4a413480810055))) (q (q (w 0x1114308806300c2 0x152015c4690cda 0x13c02f802b035e 0x1a1423286290b62) (w 0x34442808b00da 0x2f2006c12500a6 0x3600680ad011a 0xf2c23a834f08a9)) (q (w 0x119431480530472 0x90c02d805d08c6 0x22c0068017024a 0x1b22006c885090a) (w 0x1fc60940178bfa 0x4ba015c063001a 0x36006802b0076 0xae3d482930f3d)))) (q (q (q (w 0x1ea201dc4330831 0x1ec40064017802e 0x24242278b5e801b 0x1562c5807c809f) (w 0x111c5af83810e31 0x144203fc00d01de 0x7041df40818976 0xc74017871c8117)) (q (w 0x15c0b48b52811b 0x236505802f011a 0x2b611d80fb0219 0x2344309867300d5) (w 0x3642a9406b8206 0x2344107810d01f2 0x26c01440af801a 0x1694194838e8053))) (q (q (w 0x2f616f85c31522 0x3205fc0c90221 0xf5c43340d1807a 0x1e845b686eb06b2) (w 0x4a412d40d98772 0x18a075c26900ae 0x9fc2e740f989ce 0x3cc02d80be81f7)) (q (w 0x40601b84ff001a 0x4440e980dd00f5 0x20ac12d407b81e6 0x34400181110252) (w 0x184a068c101001a 0x14c06c819101d6 0x3408480bf00e6 0xc2400640d981a2))))) (q (q (q (q (w 0x34606880d901bb 0x36639b840b0e75 0x3ae029887b01fd 0x3fe006812d1125) (w 0x1e8404c808d0035 0x6e08186730092 0x15c030809b01bd 0x20ac00d82ab04d2)) (q (w 0x3fc2228611006e 0x1c400680d1015a 0x2bc00d404981a2 0x12403880ff006e) (w 0x1f8200dc00d01a2 0x12c436f404980d6 0x107a035c8570432 0x174082806309ce))) (q (q (w 0x3439f80bf166a 0x4a4088408d8016 0x266020819104b6 0x6d400580910f41) (w 0x13fc09b8be48123 0x6443ef8c2d04b6 0x3bc0d98091016a 0x80c20680e701da)) (q (w 0x26402681d7076a 0x18ec2f786850a42 0x2c232844500da 0x340468011036a) (w 0x6c011801b011b 0x1dc022879c8037 0xc5a022c0d10036 0x3446887af0172)))) (q (q (q (w 0x6e02280d10036 0x6e00d8023011a 0x2fa011c025017d 0x70437340458212) (w 0x25446485bd07ae 0x197c22285ef00a6 0x2f74033408d80da 0x4c083406780a6)) (q (w 0xc02d80f28027 0x22a04ac0790123 0x1cfc1bb408b85ba 0x940884099820a) (w 0x2be0398044815b 0x7e41aa40b58106 0xb45f980071a4e 0x3c404180cd00ba))) (q (q (w 0x30c0f440b9801a 0x20c02980f10172 0x2d427f800d0036 0x6c04180450176) (w 0x2e60b58978816b 0x6c04180230181 0x20d402781c48047 0x230c232887b11f6)) (q (w 0x8a027c20b088a 0x26406c402380e6 0x30e0818649006e 0x340608029017d) (w 0x3ac05c40298106 0x19cc23280c30416 0xa403e80830206 0x6c05a800d0046)))))) (q (q (q (q (q (w 0x3c40588bf28053 0x1f43e683790e92 0x41400d808300a6 0xa408280eb001a) (w 0x3405a802308ca 0x1bfa011c01b0106 0x17643f2871f1036 0x2fcc0038d2717ba)) (q (w 0xf402e8269005a 0x2ec02280f1019a 0x2c041800d0212 0x1a014c0230036) (w 0xf408e8d2701d2 0x20c1218b2700ce 0x2b403d40678016 0xa404c806680f7))) (q (q (w 0x8c00d800b001a 0x8e03b80ae8037 0xa620f8b3501f1 0x8c287804500ba) (w 0x4bc609806280cf 0x8c287806700ef 0x1c2c215879e80cf 0x7405e40ad8322)) (q (w 0xde412e838f07f6 0x8e4484800f07a2 0x5dc29080ad09fe 0x191446186850522) (w 0x111403686290c76 0x14c026825b08ca 0x3459a80630252 0x42402280670046)))) (q (q (q (w 0x7601b8076801f 0x9a4321805f0f39 0x119431480ff0216 0x8c00684ff1056) (w 0x3e0078071003a 0x4c12583650f59 0x14c019803d0702 0x340228109015e)) (q (w 0x3c00d80cd04d2 0x740ea8040801f 0x334134800f00e2 0x21043d6400f801a) (w 0x4e09386eb0f3e 0x32406a829d00ad 0x28e2011c03701a6 0xfc431a860317b6))) (q (q (w 0x1ac41e83f880bf 0x40c01f86110ce6 0x3ea033c82b088a 0x12ec03340ad8856) (w 0x3c00d800d00be 0x1c142e8405f8046 0x1844339882b10ae 0x17c09384450206)) (q (w 0x8e006800f0046 0xcc020821911a1 0x3400d81330046 0x20ac035801e8047) (w 0x8e0118078803f 0x3c01180910019 0x43202fc0ff0047 0x2234461820f0292))))) (q (q (q (q (w 0x344158017088a 0xedc09480e080cf 0x9a41e081dd02e6 0xdc415801703aa) (w 0xdc03384451186 0x34007802300be 0x1f62007c02300e2 0x16943ba86f106ca)) (q (w 0x230c34282910a42 0x1194222806d0c52 0xdac191803b0732 0x48c01a804b069e) (w 0x69c69382b91312 0x1340788109001a 0x334016800700ba 0x11403980530176))) (q (q (w 0x1cc12c80830036 0x1e041800d008a 0x20c006807300f5 0x340038095000e) (w 0x2ac3d340078106 0x341c084ff1166 0x18c094801d0022 0x3c00d8037166a)) (q (w 0xdc0144017800e 0x3c00e824300ba 0xe40094023800e 0x18c09480170046) (w 0x2cd40da800d003a 0x3cc003800f006e 0x4e0068037166a 0x2d4c24c82cd03e9)))) (q (q (q (w 0x1c740b4804100b2 0xc0178021004e 0x334009800d007a 0xc200bc007001e) (w 0x10402c8085041e 0x111430880030036 0x2c9c087804704d2 0x3401e80250016)) (q (w 0x6e003800f0026 0x39427780810971 0x20ac0208275002a 0x6c053836f05aa) (w 0xc00580990902 0x119431d8013007a 0x40c33984451186 0x3c0da8017001a))) (q (q (w 0x15d43644003800e 0x1be2003c76f0f4e 0x222400682190116 0x1bba007c65f116e) (w 0x4e10c800f051a 0x561c58c5d0359 0x2c04483df1069 0x5e3d0800306b2)) (q (w 0xc69787b50f3d 0x1e8400b805307ae 0xf5c297401b8dd6 0x3d200ec6eb0f42) (w 0xc00685c1006e 0x841ac801c8043 0x1e8400b80530036 0x25c415866e802f)))))))) (q (q (q (q (q (q (w 0x1e9c001800d002a 0x1bc23a401589fe 0x14c003821f0796 0xc00684ff002a) (w 0x2382003c0170ede 0x10ac00ac1290262 0xe043cf802b0e16 0x40c339870507ee)) (q (w 0x5c00387a9001a 0x5e0398040800f 0x5c02983db0439 0x49c3b786eb0006) (w 0x1da003c0070f5a 0x5e001806501ee 0x19cc3d481450e09 0x3400380170206))) (q (q (w 0x31740648008800f 0xc9a004c38b00e6 0x1cdc45887270846 0x42a00bc07303b2) (w 0x340058017116a 0x5e0018009000e 0x1c04386130019 0x5ba00dc06104d2)) (q (w 0x1ddc5af82190b4e 0x18c094801b0de6 0x3200dc007001a 0x25643bb401d811a) (w 0x16c121801d0de6 0x34003801b035e 0x215a00dc01709fe 0x11143268611001e)))) (q (q (q (w 0xd6400680c701fa 0x32a007c007010e 0x3c379877716be 0x6c27f800d000e) (w 0x204a007c01700a6 0x10841c9854f0ec2 0x46417e8985052a 0x341c58601058e)) (q (w 0x2da00bc00b0006 0x23dc43d801900d2 0x2bec5c6882711ae 0x204c303860d0c1e) (w 0x6e1ac800b10ae 0x760058219018d 0x7437d82410de1 0x2c00680170036))) (q (q (w 0x108408c88fa802f 0x1b4400c81c90b9e 0x209c46b88f700d2 0x1f8435686070c1a) (w 0x3400b86f30eee 0x1c00780030016 0x5e007800d0612 0x86447b89790efd)) (q (w 0xf5c198887d0c9e 0xb2200cc3590322 0x6441ac80190dc2 0x64439c80488033) (w 0x127418440198032 0x5c02980210032 0x3c00680070ab2 0x49c01088d0802f))))) (q (q (q (q (w 0x1c006800f002e 0x15c38687c0801f 0x1b400988d0802f 0x3400784ff000e) (w 0x2a403f82028033 0x11142f7800d113a 0x1aec13f80c48037 0x6c37c8575010a)) (q (w 0x181c0da845b001a 0x6403680130206 0x4e00784ff000e 0x4c0088191007d) (w 0x4e0078007001a 0x21400cc2690199 0x1c00681030c0e 0x4e009801b824e))) (q (q (w 0x90c0038825003d 0xfdc0068013020a 0x46200ec00f0ab6 0x1a00fc003072e) (w 0x4c082824311a2 0x7600e8127001a 0x3c010c0030165 0x2c9c01e4023803a)) (q (w 0x181c0358381004b 0x3c00380230206 0x25b437d4023801a 0x108400c88310432) (w 0x1a84003819109fa 0x34009800f0206 0x34011800b004a 0x1c1c05687748033)))) (q (q (q (w 0x64008877f0066 0x740068013000e 0x602003c01b001e 0x184052800f82be) (w 0x194006807700c6 0x182003c003000e 0xe82007c063001e 0x24c121401381de)) (q (w 0x282007c00d001e 0x6bc030401987ee 0x9a403a401b840a 0x6e001801b040a) (w 0xb1c1c589850229 0x14b420c401d8006 0x8ac19a844d00c6 0x8e271831909ce))) (q (q (w 0xd1c07b80c900c5 0x3c4011841f0cf6 0x8e00380830006 0x1e2012c0090165) (w 0xb2c0668489022e 0x9e00380030106 0x13c324868d03e1 0x2447d80830206)) (q (w 0x1c27f80f1001a 0x349c24540298006 0x13c015c0e9023a 0x3427f80290046) (w 0x1c00180f10106 0x1f7c00987e48047 0x232402940138de6 0x4c11b80070106)))))) (q (q (q (q (q (w 0xa40298bdd09fe 0x3c4041800d0046 0x5408f4013800e 0x33a00ac07d03f2) (w 0x2b9407a80050136 0x16001811b001a 0x2334089826900a9 0x141e584670c96)) (q (w 0xc078801d11f6 0x82c0b58858800b 0x7400287cd03e2 0xfea002c07d001a) (w 0x10d41b985c705ae 0x16042c283a517e6 0x19642e280e70506 0x10c23c80e30036))) (q (q (w 0x1f6c39c87131876 0xc24e80f1041a 0x1b444481030d42 0x1402984530cd6) (w 0x1c009807d0106 0x23ec00a4005801a 0x1c00980f1000a 0x16009800d0612)) (q (w 0xe2c1348bf312d9 0x1b4200ac07d002e 0x120c34681f1051e 0x1924078801511f6) (w 0x11a444081030d42 0x14001800700fa 0x88410e40138026 0x192439183e70de6)))) (q (q (q (w 0x20c02980030206 0x140098bdd000e 0x9400c8258800b 0xc003800d09fe) (w 0x3459380f48027 0x5600380830006 0xfc4640800108e1 0x600980150006)) (q (w 0x6bc2068221033d 0x11c41468a570a6a 0x35c0288473069e 0x11c405183eb011e) (w 0x3427f801f00a2 0x4e00080070006 0x6bc10280db0819 0x2224041803d01ee))) (q (q (w 0x2402880a300da 0x1c001828d001a 0x4c06e80130002 0x4e27f80148013) (w 0x1342d289510fcd 0x14c26180790522 0x228c440834f0106 0x3403684691112)) (q (w 0xa541cc82e50026 0x262407880271762 0x600380010012 0x160028009002a) (w 0x20c0028225018d 0x2c52004c0070006 0x4e04180e91a4e 0x1c04180090eed))))) (q (q (q (q (w 0xf5c39a4009800a 0x1b9c3bb800900a6 0x20c07880050e0e 0x64c42c4009800e) (w 0x28c23986c5069e 0x34112877500a2 0xc00484ff0efe 0x5400280070106)) (q (w 0xf2c179401589fe 0x11c42398103097a 0x843c1877d00a2 0x240018005044a) (w 0x260038083002a 0x47400982990d89 0x2402980150efa 0x4e00280070106))) (q (q (w 0x4c0418af90139 0x20c00480050efa 0x118a002c015000e 0x90c049805d013e) (w 0xac64a81e88013 0x3c40da800b001a 0x1c04180050012 0x23a2009c4ff0006)) (q (w 0x6d400683550016 0x20c002800901e2 0x4c27f8003000e 0x20c00280110002) (w 0xc0074001800e 0x400280070106 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h62 h76 h77 h79 h80 h95 h97 h103 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2546780 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4165,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),(R Z2275 u76 76),Z3601⟩,⟨(R Z590 u11 11),(R u62 Z1519 62),Z2513,Z3833⟩,⟨(R Z966 u67 67),(R u98 Z1837 98),(R u127 (R u119 Z2847 119) 127),Z3941⟩,⟨(R u119 (R u71 Z1171 71) 119),Z2088,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4047⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1404,Z2329,Z3680⟩,⟨(R (R Z720 u77 77) u80 80),Z1618,Z2598,Z3873⟩,⟨(R u82 Z1009 82),(R (R Z1901 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨Z1213,(R u34 Z2128 34),Z3339,Z4070⟩⟩,⟨⟨(R Z377 u7 7),(R Z1441 u76 76),Z2368,Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R u56 Z2654 56),Z3899⟩,⟨Z1057,(R u98 Z1950 98),Z2969,Z4004⟩,⟨Z1260,(R (R Z2196 u11 11) u59 59),Z3491,Z4116⟩⟩,⟨⟨Z460,(R (R Z1495 u95 95) u125 125),Z2450,Z3789⟩,⟨(R u82 Z914 82),(R u39 Z1765 39),(R u119 Z2729 119),(R Z3920 u76 76)⟩,⟨(R u82 Z1113 82),(R u56 Z2027 56),(R (R Z3092 u59 59) u64 64),Z4026⟩,⟨(R u18 Z1299 18),Z2239,Z3564,Z4136⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R u75 Z1375 75),Z2285,Z3615⟩,⟨Z628,Z1528,(R Z2539 u97 97),Z3848⟩,⟨(R u18 Z972 18),Z1850,(R u56 Z2872 56),Z3945⟩,⟨(R u56 Z1186 56),Z2096,Z3317,Z4054⟩⟩,⟨⟨(R u65 Z239 65),Z1411,(R u62 Z2337 62),Z3686⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨Z1023,(R u34 Z1916 34),Z2946,Z3985⟩,⟨(R Z1231 u120 120),(R u98 Z2148 98),Z3395,Z4074⟩⟩,⟨⟨(R u71 Z389 71),(R Z1446 u76 76),(R Z2379 u126 126),Z3758⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),Z2671,Z3903⟩,⟨Z1064,(R (R u39 (R Z1982 u7 7) 39) u55 55),(R u62 Z2978 62),Z4008⟩,⟨Z1273,(R (R Z2217 u111 111) u123 123),Z3498,Z4121⟩⟩,⟨⟨(R Z484 u2 2),Z1500,(R Z2459 u64 64),Z3801⟩,⟨Z924,(R (R (R Z1798 u67 67) u97 97) u103 103),Z2745,(R Z3924 u76 76)⟩,⟨(R u82 Z1120 82),Z2052,Z3111,Z4031⟩,⟨(R u82 Z1316 82),Z2243,Z3575,Z4142⟩⟩⟩,⟨⟨⟨Z159,Z1395,(R Z2300 u61 61),Z3619⟩,⟨Z671,Z1538,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u18 Z983 18),(R u39 Z1866 39),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3951⟩,⟨(R u56 Z1191 56),Z2109,Z3324,Z4058⟩⟩,⟨⟨Z288,Z1418,(R u62 Z2345 62),Z3704⟩,⟨Z794,(R (R Z1653 u80 80) u95 95),(R u119 Z2626 119),Z3882⟩,⟨Z1032,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),Z3995⟩,⟨Z1236,(R u98 Z2157 98),Z3432,Z4083⟩⟩,⟨⟨(R u1 Z423 1),Z1455,(R u63 Z2388 63),Z3762⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),(R Z2699 u120 120),Z3909⟩,⟨Z1076,(R u39 Z2013 39),Z2995,Z4014⟩,⟨Z1282,Z2227,Z3538,Z4126⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R u62 Z1504 62),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3823⟩,⟨Z936,(R u34 Z1802 34),(R u56 Z2756 56),(R Z3930 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2062 u103 103) u120 120),(R (R Z3119 u123 123) u128 128),Z4036⟩,⟨(R u82 Z1328 82),Z2255,Z3582,Z4148⟩⟩⟩,⟨⟨⟨Z194,Z1400,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3637⟩,⟨Z688,(R Z1550 u126 126),(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨(R u82 Z999 82),Z1886,Z2920,Z3955⟩,⟨(R u56 Z1200 56),Z2117,Z3331,Z4063⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1427,Z2357,Z3721⟩,⟨(R Z798 u15 15),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2644 u123 123),Z3886⟩,⟨Z1043,(R u98 Z1943 98),(R Z2963 u125 125),Z3999⟩,⟨Z1247,Z2170,Z3471,Z4097⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u39 Z2399 39) 63),Z3773⟩,⟨(R u82 Z907 82),(R u39 Z1752 39),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R u18 Z1089 18),(R u56 (R u39 Z2019 39) 56),Z3071,Z4020⟩,⟨Z1288,Z2231,Z3543,Z4131⟩⟩,⟨⟨(R (R u75 (R Z562 u67 67) 75) u76 76),(R u62 Z1510 62),Z2488,Z3829⟩,⟨Z948,(R u98 Z1826 98),(R u62 (R u56 Z2767 56) 62),(R Z3934 u76 76)⟩,⟨Z1156,Z2076,(R u62 Z3194 62),Z4042⟩,⟨Z1337,(R Z2271 u76 76),Z3593,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2276,Z3604⟩,⟨Z624,(R u62 Z1520 62),Z2525,Z3835⟩,⟨(R Z969 u67 67),(R u98 Z1838 98),(R u127 (R u119 Z2850 119) 127),Z3942⟩,⟨Z1182,Z2089,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z227 65),Z1406,(R u62 Z2332 62),Z3682⟩,⟨(R (R Z721 u77 77) u80 80),Z1620,Z2604,Z3874⟩,⟨(R u82 Z1010 82),Z1905,(R (R Z2934 u59 59) u61 61),Z3982⟩,⟨Z1216,(R u34 Z2131 34),Z3341,Z4071⟩⟩,⟨⟨(R Z378 u7 7),(R Z1443 u76 76),Z2370,Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1719 34),Z2656,Z3900⟩,⟨Z1058,(R u39 Z1963 39),(R u62 Z2971 62),Z4005⟩,⟨Z1262,(R u75 Z2200 75),Z3493,Z4117⟩⟩,⟨⟨Z471,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2453,Z3791⟩,⟨(R u82 (R Z916 u66 66) 82),Z1780,(R u119 Z2738 119),(R Z3921 u76 76)⟩,⟨(R u82 Z1114 82),(R u56 Z2028 56),(R (R Z3093 u59 59) u64 64),Z4027⟩,⟨(R u18 Z1303 18),Z2240,Z3566,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u75 Z1381 75),Z2289,Z3616⟩,⟨Z637,Z1529,Z2541,Z3849⟩,⟨(R u18 Z973 18),Z1852,(R u56 Z2875 56),Z3946⟩,⟨Z1188,Z2102,Z3318,Z4055⟩⟩,⟨⟨Z275,Z1412,(R u62 Z2339 62),Z3688⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨Z1025,(R u34 Z1922 34),Z2947,Z3986⟩,⟨(R Z1232 u120 120),(R u98 Z2151 98),Z3397,Z4076⟩⟩,⟨⟨(R Z405 u80 80),Z1447,(R Z2380 u126 126),Z3759⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2681,Z3904⟩,⟨Z1069,(R (R u39 (R Z1983 u7 7) 39) u55 55),(R u62 Z2984 62),Z4011⟩,⟨Z1274,Z2223,Z3517,Z4122⟩⟩,⟨⟨Z491,Z1501,(R Z2460 u64 64),Z3803⟩,⟨Z926,Z1799,(R Z2751 u125 125),(R Z3925 u76 76)⟩,⟨Z1129,Z2055,Z3113,Z4032⟩,⟨(R u82 Z1319 82),Z2250,Z3577,Z4143⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1397,Z2307,Z3620⟩,⟨Z674,Z1540,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u18 Z985 18),(R u39 Z1867 39),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3952⟩,⟨(R u56 Z1192 56),(R Z2112 u97 97),Z3325,Z4059⟩⟩,⟨⟨(R Z296 u66 66),Z1421,(R u62 Z2348 62),Z3716⟩,⟨Z795,(R (R Z1654 u95 95) u128 128),(R u119 Z2627 119),Z3883⟩,⟨Z1037,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),Z3996⟩,⟨Z1239,(R u98 Z2158 98),Z3437,Z4088⟩⟩,⟨⟨(R u1 Z424 1),Z1464,(R u63 (R u39 Z2390 39) 63),Z3763⟩,⟨(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3910⟩,⟨(R u18 Z1077 18),(R u56 (R u39 Z2014 39) 56),(R Z3012 u126 126),Z4017⟩,⟨Z1285,Z2228,Z3539,Z4127⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z1506,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3826⟩,⟨Z937,(R u34 Z1810 34),(R u56 Z2757 56),(R Z3931 u76 76)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2064,(R (R Z3120 u123 123) u128 128),Z4039⟩,⟨(R u82 Z1329 82),Z2257,Z3587,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1401,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3639⟩,⟨Z717,(R Z1551 u126 126),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u82 Z1000 82),Z1887,Z2921,Z3956⟩,⟨(R u56 Z1201 56),(R u34 Z2119 34),Z3333,Z4065⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z1429,Z2359,Z3722⟩,⟨(R Z801 u15 15),(R u34 (R u1 Z1663 1) 34),Z2647,(R Z3895 u76 76)⟩,⟨Z1044,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),Z4000⟩,⟨Z1248,(R Z2191 u59 59),Z3473,Z4099⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R Z1473 u31 31) u61 61),Z2435,Z3774⟩,⟨(R u82 Z909 82),Z1756,(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R u18 Z1094 18),(R u39 Z2020 39),Z3085,Z4023⟩,⟨(R u18 Z1290 18),Z2233,Z3553,Z4133⟩⟩,⟨⟨Z584,(R u62 Z1513 62),Z2499,Z3830⟩,⟨Z952,(R u98 Z1827 98),(R u62 (R u56 Z2768 56) 62),(R Z3935 u76 76)⟩,⟨(R u119 Z1162 119),Z2077,(R u62 Z3195 62),Z4043⟩,⟨Z1341,(R Z2272 u76 76),Z3594,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2281,Z3613⟩,⟨Z626,Z1521,(R Z2537 u97 97),Z3837⟩,⟨Z970,(R u98 Z1839 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3943⟩,⟨Z1184,Z2091,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4050⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1407,Z2333,Z3683⟩,⟨(R Z723 u80 80),Z1623,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨Z1222,(R u34 Z2134 34),Z3353,Z4072⟩⟩,⟨⟨(R u71 Z382 71),(R Z1444 u76 76),(R Z2376 u126 126),Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R u56 Z2664 56),Z3901⟩,⟨Z1059,(R (R u39 Z1979 39) u55 55),(R u62 Z2972 62),Z4006⟩,⟨Z1265,(R u75 Z2205 75),Z3495,Z4118⟩⟩,⟨⟨Z472,(R (R (R Z1497 u77 77) u95 95) u125 125),(R Z2456 u64 64),Z3799⟩,⟨Z917,(R (R (R Z1794 u67 67) u97 97) u103 103),(R u119 Z2739 119),(R Z3922 u76 76)⟩,⟨(R u82 Z1115 82),(R u56 Z2030 56),(R (R Z3094 u59 59) u64 64),Z4028⟩,⟨(R u18 Z1306 18),Z2241,Z3572,Z4139⟩⟩⟩,⟨⟨⟨Z146,(R (R Z1389 u95 95) u123 123),(R Z2297 u61 61),Z3617⟩,⟨Z638,Z1532,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u18 Z974 18),(R u39 Z1854 39),(R u56 Z2878 56),Z3947⟩,⟨(R u56 Z1189 56),Z2103,Z3321,Z4056⟩⟩,⟨⟨Z281,Z1413,(R u62 Z2341 62),Z3697⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),(R u119 Z2621 119),Z3880⟩,⟨Z1026,(R u34 Z1924 34),Z2948,Z3987⟩,⟨(R Z1233 u120 120),(R u98 Z2152 98),Z3399,Z4077⟩⟩,⟨⟨Z406,Z1452,(R Z2381 u126 126),Z3760⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2682,Z3907⟩,⟨Z1070,(R (R u39 (R Z1984 u7 7) 39) u55 55),Z2989,Z4012⟩,⟨Z1277,Z2224,Z3521,Z4124⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z1502,Z2472,Z3806⟩,⟨Z934,(R u34 Z1800 34),Z2753,(R Z3926 u76 76)⟩,⟨Z1130,(R (R Z2060 u103 103) u120 120),Z3117,Z4034⟩,⟨(R u82 Z1323 82),Z2252,Z3578,Z4144⟩⟩⟩,⟨⟨⟨Z186,Z1398,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z675,(R Z1548 u126 126),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R u82 Z997 82),(R u39 Z1868 39),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3953⟩,⟨(R u56 Z1197 56),(R Z2114 u97 97),Z3327,Z4060⟩⟩,⟨⟨(R Z298 u66 66),Z1424,(R u62 Z2349 62),Z3718⟩,⟨Z796,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u119 Z2632 119),Z3884⟩,⟨Z1038,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨Z1241,(R u98 Z2160 98),Z3439,Z4091⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3765⟩,⟨(R u82 Z903 82),Z1746,Z2710,Z3911⟩,⟨(R u18 Z1081 18),(R u39 Z2016 39),(R Z3016 u126 126),Z4018⟩,⟨Z1286,Z2229,Z3540,Z4128⟩⟩,⟨⟨(R u75 Z554 75),(R u62 Z1507 62),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3827⟩,⟨Z938,(R u34 Z1811 34),(R u62 Z2761 62),(R Z3932 u76 76)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2065,(R Z3121 u123 123),Z4040⟩,⟨(R u82 Z1331 82),Z2261,Z3589,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1402,(R (R Z2327 u77 77) u125 125),Z3641⟩,⟨(R (R Z718 u77 77) u80 80),(R Z1552 u126 126),Z2594,Z3866⟩,⟨(R u82 Z1007 82),Z1898,Z2922,Z3958⟩,⟨(R u56 Z1202 56),(R u34 Z2122 34),Z3335,Z4068⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z1433,Z2362,Z3724⟩,⟨Z830,(R u34 (R u1 Z1666 1) 34),(R u56 Z2652 56),Z3896⟩,⟨Z1046,(R u98 Z1948 98),Z2965,Z4002⟩,⟨Z1251,(R (R Z2193 u11 11) u59 59),Z3488,Z4114⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1478,Z2446,Z3784⟩,⟨(R u82 Z910 82),(R u39 Z1763 39),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R u82 Z1103 82),(R u56 (R u39 Z2021 39) 56),Z3086,Z4024⟩,⟨(R u18 Z1293 18),Z2235,Z3559,Z4134⟩⟩,⟨⟨Z585,(R u62 Z1515 62),Z2511,Z3831⟩,⟨Z961,(R u98 Z1828 98),(R (R Z2805 u120 120) u126 126),(R Z3937 u76 76)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2080,(R u62 Z3197 62),Z4044⟩,⟨Z1343,(R Z2273 u76 76),Z3595,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u75 Z1370 75),Z2283,Z3614⟩,⟨Z627,Z1527,(R Z2538 u97 97),Z3847⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),(R u56 Z2871 56),Z3944⟩,⟨Z1185,Z2093,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1410,(R u62 Z2335 62),Z3684⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨Z1021,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3984⟩,⟨Z1225,(R u98 Z2145 98),Z3392,Z4073⟩⟩,⟨⟨(R u71 Z383 71),(R Z1445 u76 76),(R Z2378 u126 126),Z3756⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R u56 Z2665 56),Z3902⟩,⟨Z1063,(R (R u39 (R Z1981 u7 7) 39) u55 55),(R u62 Z2977 62),Z4007⟩,⟨Z1268,(R u75 Z2211 75),Z3496,Z4119⟩⟩,⟨⟨Z475,(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2458 u64 64),Z3800⟩,⟨Z922,(R (R (R Z1795 u67 67) u97 97) u103 103),(R u119 Z2742 119),(R Z3923 u76 76)⟩,⟨(R u82 Z1119 82),(R u56 Z2031 56),(R (R Z3096 u59 59) u64 64),Z4029⟩,⟨Z1311,Z2242,Z3574,Z4141⟩⟩⟩,⟨⟨⟨Z158,Z1394,(R Z2299 u61 61),Z3618⟩,⟨(R Z639 u15 15),Z1534,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u18 Z981 18),(R u39 Z1855 39),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3950⟩,⟨Z1190,Z2106,Z3323,Z4057⟩⟩,⟨⟨Z282,Z1414,(R u62 Z2343 62),Z3703⟩,⟨Z792,Z1643,Z2623,Z3881⟩,⟨Z1027,(R u98 Z1932 98),Z2958,Z3988⟩,⟨Z1235,(R u98 Z2154 98),Z3412,Z4081⟩⟩,⟨⟨(R u1 Z414 1),Z1453,(R u63 Z2385 63),Z3761⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),(R Z2696 u120 120),Z3908⟩,⟨Z1072,Z2011,Z2994,Z4013⟩,⟨Z1280,Z2226,Z3536,Z4125⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z1503,(R (R Z2482 u111 111) u128 128),Z3808⟩,⟨Z935,(R u34 Z1801 34),(R u62 (R u56 Z2755 56) 62),(R Z3929 u76 76)⟩,⟨(R (R Z1150 u7 7) u31 31),(R (R Z2061 u103 103) u120 120),(R (R Z3118 u123 123) u128 128),Z4035⟩,⟨(R u82 Z1325 82),Z2254,Z3579,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1399,(R (R Z2324 u77 77) u111 111),Z3635⟩,⟨Z676,(R Z1549 u126 126),(R u98 (R u82 Z2583 82) 98),Z3862⟩,⟨(R u82 Z998 82),Z1877,Z2912,Z3954⟩,⟨(R u56 Z1198 56),(R Z2115 u97 97),Z3328,Z4062⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z1425,Z2356,Z3719⟩,⟨Z797,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u119 Z2633 119),Z3885⟩,⟨Z1039,(R u98 Z1942 98),(R Z2962 u123 123),Z3998⟩,⟨Z1242,(R u98 Z2161 98),Z3445,Z4093⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R Z1470 u31 31) u61 61),(R u63 (R u39 Z2396 39) 63),Z3771⟩,⟨(R u82 Z906 82),(R u39 Z1751 39),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨(R u18 Z1087 18),(R u56 (R u39 Z2017 39) 56),(R Z3017 u126 126),Z4019⟩,⟨Z1287,Z2230,Z3542,Z4130⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R u62 Z1509 62),(R (R Z2487 u80 80) u128 128),Z3828⟩,⟨Z941,(R u34 Z1813 34),(R u62 Z2762 62),(R Z3933 u76 76)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2067,(R (R Z3122 u123 123) u128 128),Z4041⟩,⟨(R u82 Z1332 82),Z2266,Z3591,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1403,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3665⟩,⟨(R (R Z719 u77 77) u80 80),Z1606,Z2597,Z3868⟩,⟨(R u82 Z1008 82),(R (R Z1900 u97 97) u103 103),Z2932,Z3959⟩,⟨Z1210,(R u34 Z2125 34),Z3337,Z4069⟩⟩,⟨⟨Z353,Z1438,Z2364,Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),(R u56 Z2653 56),Z3898⟩,⟨Z1051,(R u98 Z1949 98),(R u62 Z2966 62),Z4003⟩,⟨Z1259,(R (R Z2195 u11 11) u59 59),Z3489,Z4115⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1494 u77 77) u95 95),Z2448,Z3787⟩,⟨(R u82 Z912 82),(R u39 Z1764 39),(R u119 Z2727 119),(R Z3918 u76 76)⟩,⟨(R u82 Z1107 82),(R u56 Z2025 56),Z3091,Z4025⟩,⟨(R u18 Z1297 18),Z2236,Z3561,Z4135⟩⟩,⟨⟨(R Z588 u11 11),(R u62 Z1516 62),Z2512,Z3832⟩,⟨(R Z964 u67 67),(R u98 Z1836 98),(R u127 (R u119 Z2843 119) 127),(R Z3938 u76 76)⟩,⟨(R u71 Z1167 71),Z2086,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4045⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2274 u76 76),Z3596,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
