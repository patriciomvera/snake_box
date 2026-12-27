import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2543850 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469212184) (lf 90119) (lf 90119)) (lf 58827831877675) (lf 1053955576194228362) (lf 62129722499121)) (node (node (lf 918828891648401546) (lf 131953073193006) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446957) (lf 132506252353681) (lf 1056833)) (node (node (lf 1677910035) (lf 16241279077) (lf 1677910035) (lf 1677910035)) (lf 35737953558553) (lf 121510733439131) (lf 3506487)) (node (lf 35736342700049) (lf 12953551024) (lf 1876195) (lf 3359079))) (node (node (node (lf 2617434119) (lf 16241279000) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 15906513101) (lf 64329148555347)) (node (node (lf 11745239183) (lf 119859250413626) (lf 11745239183) (lf 11745239183)) (lf 132503030833297) (lf 133055135768722) (lf 3514795)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 123709890978005) (lf 3547567)) (node (lf 1482915) (lf 125358554317000) (lf 15503777959) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 11677319203) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 114363102445710) (lf 1099011914909499570)) (node (node (lf 82209907429036952849072136) (lf 133053792796736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92487031319405306755432466) (lf 5973368855) (lf 3522841)) (node (lf 12550627467) (lf 33539064438813) (lf 794719) (lf 3457359)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 59930565173323) (lf 3375481))) (node (node (node (lf 10403029131) (lf 15704809578) (lf 10403029131) (lf 10403029131)) (lf 96218744414351) (lf 101553901283135817486237712) (lf 1693423836420833336)) (node (node (lf 5570256915) (lf 126458467762266) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 729161) (lf 3309867)) (node (lf 990878240020267148) (lf 12685058205) (lf 15101296856) (lf 3473755)) (node (lf 7046832169) (lf 15638012041) (lf 1941613) (lf 9663873040)))) (node (node (node (node (lf 1335431) (lf 442392) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 5436448843) (lf 13577380161132188794928)) (node (node (lf 43431850270731) (lf 548918) (lf 43431850270731) (lf 43431850270731)) (lf 91882494582086001678942224) (lf 1728595) (lf 3162371)) (node (node (lf 3691175955) (lf 133056342933606) (lf 3691175955) (lf 3691175955)) (lf 4362543157) (lf 120960977617050) (lf 3440955)) (node (lf 10625756967207516209168) (lf 614467) (lf 1892455) (lf 3506535))) (node (node (node (lf 10134560903) (lf 10469425180) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 44535523139655) (lf 1666395641519816754)) (node (node (lf 13892706443) (lf 126456320278586) (lf 13892706443) (lf 13892706443)) (lf 132504104607889) (lf 5704933397) (lf 3211529)) (node (lf 50031738707987) (lf 103916399648923) (lf 14832853205) (lf 3260741)) (node (lf 1482925) (lf 6912811079) (lf 62129454243913) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 12482723875) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 62127843434573) (lf 13724904574675183108148)) (node (node (lf 792713258540826760) (lf 16241279043) (lf 792713258540826760) (lf 792713258540826760)) (lf 837768498751226002) (lf 6375923735) (lf 3178789)) (node (lf 120409073868939) (lf 106115557187765) (lf 778319) (lf 3162451)) (node (lf 127005338443943) (lf 5436416009) (lf 1630362445917470794) (lf 3506553))) (node (node (node (lf 13624270987) (lf 16241680498) (lf 13624270987) (lf 13624270987)) (lf 96768768655502) (lf 123709085573321) (lf 16443482301)) (node (node (lf 12013723795) (lf 15033213024) (lf 12013723795) (lf 12013723795)) (lf 31339772796951) (lf 6510288921) (lf 3440943)) (node (lf 10403111055) (lf 35738222010417) (lf 63229100089443) (lf 3342685)) (node (lf 11342766217) (lf 50033081278475) (lf 13429720636300764741676) (lf 9664118800)))) (node (node (node (node (lf 89070240874630) (lf 13825064984) (lf 89070240874630) (lf 89070240874630)) (lf 102816082665643) (lf 7315529805) (lf 132507057660081)) (node (node (lf 43433863536651) (lf 827446) (lf 43433863536651) (lf 43433863536651)) (lf 106114751783081) (lf 6107586579) (lf 3260675)) (node (lf 31338296188951) (lf 3825541145) (lf 53332555817045) (lf 3277117)) (node (lf 811043) (lf 696397) (lf 1612345848116068390) (lf 3441003))) (node (node (node (lf 11208351879) (lf 119857237147676) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 12322848423588720623630) (lf 16443662547)) (node (node (lf 113811198697607) (lf 113262583201856) (lf 113811198697607) (lf 113811198697607)) (lf 32439284441139) (lf 14564368595) (lf 3375377)) (node (lf 12550643867) (lf 103366643761306) (lf 123709890928797) (lf 3211591)) (node (lf 1368103) (lf 6912794631) (lf 7584161833) (lf 3424627))) (node (node (node (lf 2885787659) (lf 13825761358) (lf 2885787659) (lf 2885787659)) (lf 26941189316623) (lf 62128917192783) (lf 1103514964915290292)) (node (node (lf 936845489248239752) (lf 15369617486) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852171315) (lf 1540282755513368598) (lf 3326245)) (node (lf 51131384602653) (lf 12685107381) (lf 53332555735073) (lf 3408215)) (node (lf 8486285992611741450374) (lf 14564270279) (lf 130307900334283) (lf 3416479))) (node (node (node (lf 15944059559947) (lf 11677491246) (lf 15944059559947) (lf 15944059559947)) (lf 26941189365777) (lf 123709085573265) (lf 16376365244)) (node (node (lf 14161436819) (lf 131956428636256) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 15034163400) (lf 3211569)) (node (lf 1228942) (lf 70922862469153) (lf 133606435250403) (lf 3440993)) (node (lf 15637815465) (lf 120410416455883) (lf 15906726093) (lf 119856431841296)))) (node (node (node (node (lf 4764803079) (lf 1875992) (lf 4764803079) (lf 4764803079)) (lf 102816082649227) (lf 14832738507) (lf 132506990543024)) (node (node (lf 113809185431691) (lf 16107044918) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607919) (lf 133605361361107) (lf 3350935)) (node (lf 84628054252196339615170568) (lf 1531963) (lf 51133398229021) (lf 3440961)) (node (lf 1859747) (lf 1876169) (lf 128108608413863) (lf 3178861))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 114912858300559) (lf 134706483585203)) (node (node (lf 44533509398543) (lf 15369502784) (lf 44533509398543) (lf 44533509398543)) (lf 63225878470707) (lf 16443449557) (lf 3162391)) (node (lf 102814874558603) (lf 35738222026805) (lf 14832803997) (lf 3375437)) (node (lf 30239724199943) (lf 127007083520135) (lf 132506789159081) (lf 3277173))) (node (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (lf 1360113478899384334) (lf 62127843418129) (lf 8657903705)) (node (node (lf 1812127763) (lf 133054732320846) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 729173) (lf 3309863)) (node (lf 121506572230797) (lf 12953559221) (lf 106390194929471084095471648) (lf 3539287)) (node (lf 3825541159) (lf 15638077641) (lf 129758144512202) (lf 3441023))) (node (node (node (lf 42333143965709) (lf 11677769774) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 132505178579089) (lf 1056863)) (node (node (lf 10182981059645553156114) (lf 15704342629) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737953558581) (lf 12765570287955625001034) (lf 3359031)) (node (lf 53328528777241) (lf 11806492703664302850080) (lf 827491) (lf 3539297)) (node (lf 1400875) (lf 120410416439435) (lf 8855504637150434525356) (lf 126453501706256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 286744) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 1053962173263995018) (lf 62129454063665)) (node (node (lf 918828892453707914) (lf 133052584837166) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695672337) (lf 8265082710607389065360) (lf 8657969249)) (node (node (lf 30238247673863) (lf 16242221170) (lf 30238247673863) (lf 30238247673863)) (lf 4362543159) (lf 121510733373595) (lf 3522871)) (node (lf 53328528744465) (lf 12953518256) (lf 1908965) (lf 3408231))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 8633913991695816810658) (lf 14027432077) (lf 64329148555315)) (node (node (lf 13892722831) (lf 123157785346106) (lf 13892722831) (lf 13892722831)) (lf 106114751733905) (lf 1744981) (lf 3547567)) (node (lf 32437539397643) (lf 1414163272302936090) (lf 123709890977997) (lf 3178821)) (node (lf 1417385) (lf 1630279) (lf 1044962122311188646) (lf 3441009))) (node (node (node (lf 9740205152083120300038) (lf 11678277678) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686285) (lf 113813011087502) (lf 2007157)) (node (node (lf 97316511015053) (lf 14630469699) (lf 97316511015053) (lf 97316511015053)) (lf 102816485367955) (lf 6376071191) (lf 3391773)) (node (lf 14698111115) (lf 35738221977629) (lf 6510338127) (lf 3490127)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 59930565173291) (lf 3424633))) (node (node (node (lf 13624254603) (lf 16107044899) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 123709085573325) (lf 1693423835615526968)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 729113) (lf 3326251)) (node (lf 990895282651873428) (lf 12684992669) (lf 15101296848) (lf 3490139)) (node (lf 7046897705) (lf 1663051) (lf 62129722712141) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 12482723864) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 6241755211) (lf 13577380161131920359472)) (node (node (lf 25839664226311) (lf 13825065014) (lf 25839664226311) (lf 25839664226311)) (lf 106114751783085) (lf 6107603027) (lf 3187075)) (node (node (lf 3691175943) (lf 131957099724906) (lf 3691175943) (lf 3691175943)) (lf 3825639449) (lf 120960977551514) (lf 3473723)) (node (lf 319523) (lf 680003) (lf 57731273252903) (lf 3539303))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 44535523139599) (lf 1666395641519685682)) (node (node (lf 113811198697611) (lf 128655343566906) (lf 113811198697611) (lf 113811198697611)) (lf 7084346957107568115856) (lf 6241853525) (lf 3227913)) (node (lf 50031738707979) (lf 103916399583387) (lf 14832853197) (lf 3293509)) (node (lf 1876141) (lf 6912860231) (lf 7047274569) (lf 3539313))) (node (node (node (lf 110512261177481) (lf 12483584058) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 44535523155985) (lf 16443662549)) (node (node (lf 936828446616682632) (lf 119860592590926) (lf 936828446616682632) (lf 936828446616682632)) (lf 1089970077883973778) (lf 1540282755513466950) (lf 3195173)) (node (lf 8043618171440365453450) (lf 106115557187757) (lf 1843297) (lf 3277139)) (node (lf 127004935774343) (lf 7047028745) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 11476885643) (lf 11677384750) (lf 11476885643) (lf 11476885643)) (lf 96218677297294) (lf 132505178595529) (lf 15906611389)) (node (node (lf 14161207443) (lf 15369764960) (lf 14161207443) (lf 14161207443)) (lf 31339772698647) (lf 123159866671304) (lf 3457327)) (node (lf 10335993998) (lf 35738222010401) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 15637749927) (lf 58829174300683) (lf 13429734148748914294828) (lf 102264245534736)))) (node (node (node (node (lf 1105927) (lf 14630469656) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 7315628109) (lf 132506789224625)) (node (node (lf 43433863536647) (lf 1876022) (lf 43433863536647) (lf 43433863536647)) (lf 97318524493969) (lf 7718199315) (lf 3285391)) (node (lf 31337759301641) (lf 12886417588) (lf 53332555817037) (lf 3350935)) (node (lf 1368227) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3457387))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 12322848423588720590862) (lf 16443662515)) (node (node (lf 13892968591) (lf 119859653066816) (lf 13892968591) (lf 13892968591)) (lf 63225610018867) (lf 14832804051) (lf 3490065)) (node (lf 14698127515) (lf 846779546229620890) (lf 15101305037) (lf 3342663)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 108807456308923179341512744) (lf 3473779))) (node (node (node (lf 1812062219) (lf 14630469667) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 53331750412305) (lf 1990887)) (node (node (lf 1204243) (lf 126457662455886) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 1540282755110715414) (lf 3162407)) (node (lf 51131384569877) (lf 12685107373) (lf 53332287299617) (lf 3424599)) (node (lf 1035920284480454790) (lf 15638012103) (lf 130307900334251) (lf 3359103))) (node (node (node (lf 24740152582155) (lf 113261375242286) (lf 24740152582155) (lf 24740152582155)) (lf 62125695688749) (lf 132505178595473) (lf 15839494332)) (node (node (lf 15944596496403) (lf 133055940280416) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501730326) (lf 1794139) (lf 3162419)) (node (lf 10335993998) (lf 11806492703664571351088) (lf 1053968771944571042) (lf 3473761)) (node (lf 12416524425) (lf 129206509478091) (lf 15906726061) (lf 123154966773776)))) (node (node (node (node (lf 1543626759) (lf 15435874328) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 15906480331) (lf 132506722107568)) (node (node (lf 9731956871) (lf 16241279030) (lf 9731956871) (lf 9731956871)) (lf 132503030849681) (lf 120410819158163) (lf 3416479)) (node (lf 84628054252200188107210760) (lf 33539064487979) (lf 53332555767837) (lf 3473729)) (node (lf 10773348927599370633250) (lf 1745101) (lf 15504007367) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 128653330300956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992683) (lf 113813078204559) (lf 16309313747)) (node (node (lf 44533509398537) (lf 126456722931776) (lf 44533509398537) (lf 44533509398537)) (lf 63225610002451) (lf 14564368533) (lf 3375385)) (node (lf 120409073885339) (lf 35738222026797) (lf 14832738461) (lf 3359055)) (node (lf 56628540203047) (lf 127007486173319) (lf 1049465172316979368) (lf 3309941))) (node (node (node (lf 5033385995) (lf 15435874339) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 62128917192777) (lf 7047159865)) (node (node (lf 3422740499) (lf 123159932829786) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 6510288969) (lf 3326247)) (node (lf 121508719730843) (lf 106115557073053) (lf 106390194929471083827036192) (lf 3359067)) (node (lf 2751782921) (lf 14027399305) (lf 129758144512170) (lf 3473791))) (node (node (node (lf 86321394720907) (lf 15369355310) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 132506252353737) (lf 25636634718)) (node (node (lf 116560313360530) (lf 15705350250) (lf 116560313360530) (lf 116560313360530)) (lf 31339772813337) (lf 12765570287955625000986) (lf 3408183)) (node (lf 35736342732817) (lf 106115557171377) (lf 860261) (lf 3162467)) (node (lf 32438747504683) (lf 129206509461643) (lf 1974385) (lf 128652524994576))))) (node (node (node (node (node (lf 1138823) (lf 1335320) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 1053962173398212746) (lf 13577380161132188991568)) (node (node (lf 1171471) (lf 12482723894) (lf 1171471) (lf 1171471)) (lf 62126769446953) (lf 8855378520966094717072) (lf 8657969217)) (node (node (lf 1677910023) (lf 128658296356966) (lf 1677910023) (lf 1677910023)) (lf 3825655849) (lf 120410684874907) (lf 3359035)) (node (lf 53330676293657) (lf 106115490054320) (lf 1941733) (lf 3424615))) (node (node (node (lf 79187223900077411688054791) (lf 10940022812) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8633859947400709554314) (lf 15906611405) (lf 64329148424243)) (node (node (lf 113811198713999) (lf 12483076154) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607913) (lf 6241820755) (lf 3383707)) (node (lf 50029725442059) (lf 1414162721943142426) (lf 15101305051) (lf 3195205)) (node (lf 1482921) (lf 5302198343) (lf 1908841) (lf 3457393))) (node (node (node (lf 9740205152083657170950) (lf 442403) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906250925) (lf 1712209) (lf 7852679253)) (node (node (lf 114908697059469) (lf 15033172035) (lf 114908697059469) (lf 114908697059469)) (lf 133603213615283) (lf 5973270551) (lf 3522845)) (node (lf 14698373275) (lf 35738221912093) (lf 778331) (lf 3539279)) (node (lf 88859811120682653817520134) (lf 7047028807) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 10403045515) (lf 16107462768) (lf 10403045515) (lf 10403045515)) (lf 96768768688294) (lf 132505178595533) (lf 16443613405)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 16443220149) (lf 6510288981) (lf 3359023)) (node (lf 990895282651873420) (lf 7084401006900703232156) (lf 15101264080) (lf 3539291)) (node (lf 11879653543) (lf 50033081294923) (lf 62129722712109) (lf 10939924496)))) (node (node (node (node (lf 1335435) (lf 12885426200) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 7315497035) (lf 132507057856721)) (node (node (lf 43431850270727) (lf 14630469686) (lf 43431850270727) (lf 43431850270727)) (lf 97318524526737) (lf 63228026200147) (lf 3195139)) (node (node (lf 10256632912558071889926) (lf 133056611369066) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 4362543145) (lf 120410617757850) (lf 3506491)) (node (lf 352291) (lf 811075) (lf 1612345848116297798) (lf 3211625))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 4094009387) (lf 44535523106831) (lf 1666395090623021106)) (node (node (lf 11745222791) (lf 131953878499386) (lf 11745222791) (lf 11745222791)) (lf 8855234388183685070992) (lf 7852466261) (lf 3326217)) (node (lf 10537361555) (lf 103366643826858) (lf 14832853149) (lf 3342661)) (node (lf 1876149) (lf 5302181895) (lf 7047274537) (lf 3359091))) (node (node (node (lf 109962438189190) (lf 12885426211) (lf 109962438189190) (lf 109962438189190)) (lf 1433647) (lf 53331750412361) (lf 16443662517)) (node (node (lf 936845489248256140) (lf 123159127523406) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 1540282755513466902) (lf 3260709)) (node (lf 1286173) (lf 106115557187741) (lf 53332555800657) (lf 3342675)) (node (lf 127005338427527) (lf 99135754527527676485877768) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 13624369291) (lf 102266258800686) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 114912858284177) (lf 16376496348)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 15034163412) (lf 3506479)) (node (lf 1261718) (lf 35738221944865) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 12416589993) (lf 58829979607051) (lf 16175177963) (lf 105562780467216)))) (node (node (node (node (lf 1006706695) (lf 15033171992) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 100344827939109294114947084) (lf 132506990739664)) (node (node (lf 9961593089371192508422) (lf 15435874358) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030849705) (lf 63228026183699) (lf 3293443)) (node (lf 48932092911641) (lf 12416614568) (lf 53332555816989) (lf 3375425)) (node (lf 1400995) (lf 1679561) (lf 15638257891) (lf 3506539))) (node (node (node (lf 11208417415) (lf 10469810204) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 12322848423038629232654) (lf 134706483716307)) (node (node (lf 7600842263877932630150) (lf 123158187999296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225878454323) (lf 16443416787) (lf 3522833)) (node (lf 102814874558611) (lf 102816283967642) (lf 123709890863261) (lf 3424585)) (node (lf 56628003282983) (lf 127007486189767) (lf 132506789404873) (lf 3539315))) (node (node (node (lf 2885804043) (lf 14631067738) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 62127843434513) (lf 1982694)) (node (node (lf 1812111379) (lf 128656685744206) (lf 1812111379) (lf 1812111379)) (lf 7852236853) (lf 1777753) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 12685107357) (lf 106390194929471084095537232) (lf 3473751)) (node (lf 1384489) (lf 13490512009) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 24740957888523) (lf 119858445107246) (lf 24740957888523) (lf 24740957888523)) (lf 35737416622121) (lf 132506252353741) (lf 134156258083004)) (node (node (lf 29139004497941) (lf 15435874405) (lf 29139004497941) (lf 29139004497941)) (lf 1396146124410372118) (lf 51133398278219) (lf 3277107)) (node (lf 18143888220177) (lf 11806492703664571351072) (lf 1089997568963535010) (lf 3490145)) (node (lf 15637881001) (lf 129207314784459) (lf 16175177933) (lf 9664503824)))) (node (node (node (node (lf 2617368583) (lf 15704342552) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 96216999387271) (lf 105565599039546) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766673) (lf 133605361344659) (lf 3449251)) (node (lf 1269787) (lf 32439015923739) (lf 53332555702301) (lf 3506497)) (node (lf 1384611) (lf 1876173) (lf 15504007335) (lf 3342701))) (node (node (node (lf 13745036271623) (lf 131951865233436) (lf 13745036271623) (lf 13745036271623)) (lf 11611234445) (lf 114363102478534) (lf 16309313715)) (node (node (lf 82208726765350394861289480) (lf 128655746220096) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 63225878437907) (lf 16443482325) (lf 3424537)) (node (lf 12550627475) (lf 35738222026781) (lf 8265136760400524181660) (lf 3408207)) (node (lf 56628003266567) (lf 113263121064070) (lf 1080992018976014504) (lf 3342709))) (node (node (node (lf 5033517067) (lf 15436374118) (lf 5033517067) (lf 5033517067)) (lf 97318524510351) (lf 62127843385361) (lf 1693423836420964440)) (node (node (lf 5570224147) (lf 14630559834) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 794713) (lf 3162411)) (node (lf 121508719730829) (lf 12953559213) (lf 123709890961617) (lf 3391835)) (node (lf 7046766631) (lf 15638143177) (lf 129758144315562) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 126455514972206) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 123709085524113) (lf 1056881)) (node (node (lf 1237015) (lf 16107044965) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 12765570287955624935450) (lf 3424567)) (node (lf 53328528777233) (lf 106115490054320) (lf 893029) (lf 3309923)) (node (lf 25841543503883) (lf 129207314768011) (lf 62129722695761) (lf 131951059927056))))) (node (node (node (node (node (lf 1204359) (lf 11677319192) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 1679437) (lf 13577380161132188991536)) (node (node (lf 25839664226315) (lf 12885426230) (lf 25839664226315) (lf 25839664226315)) (lf 62126769446929) (lf 8855446076609772716176) (lf 8657838145)) (node (node (lf 3691192343) (lf 131956831289446) (lf 3691192343) (lf 3691192343)) (lf 3825655833) (lf 120960977617098) (lf 3391803)) (node (lf 53330676293649) (lf 581699) (lf 2007269) (lf 3457383))) (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (lf 8633913990596238000266) (lf 1695823) (lf 1666395641519816786)) (node (node (lf 11745222795) (lf 15369453626) (lf 11745222795) (lf 11745222795)) (lf 132503030800529) (lf 7852433491) (lf 3522823)) (node (lf 50031738724379) (lf 103916399648939) (lf 123709890977949) (lf 3227973)) (node (lf 1876137) (lf 56630151028807) (lf 7584161895) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 1335350) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 53331750412365) (lf 7852679221)) (node (node (lf 114910844559501) (lf 16107044931) (lf 114910844559501) (lf 114910844559501)) (lf 133603213598867) (lf 6376022039) (lf 3244321)) (node (lf 120409073868947) (lf 11658617006051033448476) (lf 6376087631) (lf 3211601)) (node (lf 96218610196615) (lf 7047094345) (lf 58830516477995) (lf 3473785))) (node (node (node (lf 11476787339) (lf 16241279011) (lf 11476787339) (lf 11476787339)) (lf 96768768688270) (lf 114912858316945) (lf 16443613373)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 31339772796967) (lf 6510288969) (lf 3408175)) (node (lf 990895282651824268) (lf 1581121) (lf 1859683) (lf 3244381)) (node (lf 12416524455) (lf 58829979639883) (lf 62129722466349) (lf 95667175669776)))) (node (node (node (node (lf 1335443) (lf 548888) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 6241787981) (lf 132507057856689)) (node (node (lf 43433863553039) (lf 15033172022) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 7718264915) (lf 3219847)) (node (node (lf 10134634630) (lf 133057014022256) (lf 10134634630) (lf 10134634630)) (lf 4362543129) (lf 1810525) (lf 3522875)) (node (lf 417827) (lf 630857) (lf 1612345848116297766) (lf 3391851))) (node (node (node (lf 10134610055) (lf 113260167282716) (lf 10134610055) (lf 10134610055)) (lf 3020251149) (lf 12322848423588720623686) (lf 16443662563)) (node (node (lf 13892706439) (lf 133053390143546) (lf 13892706439) (lf 13892706439)) (lf 1466419) (lf 7852499029) (lf 3211535)) (node (lf 10537361547) (lf 103366643826842) (lf 15101305045) (lf 3162439)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 7584161865) (lf 3391859))) (node (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (lf 26941189349415) (lf 62127843434569) (lf 16443416757)) (node (node (lf 936845489248256136) (lf 13825253454) (lf 936845489248256136) (lf 936845489248256136)) (lf 4094074931) (lf 1540279456575832086) (lf 3309861)) (node (lf 51129237069845) (lf 12953559227) (lf 53332555800609) (lf 3359063)) (node (lf 783718705347707014) (lf 14027399367) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 35737416622125) (lf 132506252353743) (lf 16376496316)) (node (node (lf 14161240211) (lf 128657893703776) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 14564360392) (lf 3522863)) (node (lf 1261710) (lf 35737953509409) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 11879653513) (lf 99740291179273090748661770) (lf 132507057873101) (lf 113259361976336)))) (node (node (node (node (lf 2617319431) (lf 827416) (lf 2617319431) (lf 2617319431)) (lf 129205167038635) (lf 14027432139) (lf 132506990739632)) (node (node (lf 9731956875) (lf 15704342582) (lf 9731956875) (lf 9731956875)) (lf 106114751783057) (lf 102158438020455122562727954) (lf 3326211)) (node (lf 84628054252200188107210772) (lf 12886417576) (lf 51133398294557) (lf 3408193)) (node (lf 1466531) (lf 1745097) (lf 15638257831) (lf 3539307))) (node (node (node (lf 13355901063) (lf 15369207836) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 114912858300615) (lf 134706483716275)) (node (node (lf 1187857) (lf 12885729344) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 14832836821) (lf 3227925)) (node (lf 120407060603027) (lf 1548349) (lf 15101304989) (lf 3342667)) (node (lf 56628540153895) (lf 113812943986823) (lf 132506789404841) (lf 3178869))) (node (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417102) (lf 62128917192781) (lf 7852597305)) (node (node (lf 3422724115) (lf 131955220676686) (lf 3422724115) (lf 3422724115)) (lf 12416622771) (lf 6510288981) (lf 3260711)) (node (lf 103914386186381) (lf 106115557138589) (lf 106390194929471084095537184) (lf 3490135)) (node (lf 3288670247) (lf 14564335817) (lf 129207851638955) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 123156980039726) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 123709085556881) (lf 134156258083004)) (node (node (lf 46731190542357) (lf 15436914790) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 50033349713947) (lf 3309875)) (node (lf 35736342732825) (lf 11806492703664571285536) (lf 1089999767986790562) (lf 3514795)) (node (lf 15637749897) (lf 129207314800843) (lf 16175177901) (lf 15369109520)))) (node (node (node (node (lf 4764852231) (lf 16107044888) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 14832771277) (lf 1990771)) (node (node (lf 113809185431687) (lf 113262180548666) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607917) (lf 119860996235410) (lf 3482023)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 12839352759550854397980) (lf 3522881)) (node (lf 1417379) (lf 1876181) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 133051376877596) (lf 22541666230281) (lf 22541666230281)) (lf 15906218155) (lf 114363102478478) (lf 16309182643)) (node (node (lf 82209907429036952849072140) (lf 131954281152576) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031301390908245950482) (lf 6376071251) (lf 3490073)) (node (lf 14698111123) (lf 33539064504349) (lf 6510338139) (lf 3440975)) (node (lf 56628540137479) (lf 126457260597382) (lf 1925227) (lf 3252619))) (node (node (node (lf 9597722763) (lf 15704342563) (lf 9597722763) (lf 9597722763)) (lf 97318524477583) (lf 62128917192721) (lf 1693423836420964408)) (node (node (lf 3422773267) (lf 15369715802) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 6510288921) (lf 3244331)) (node (lf 846763051944411276) (lf 12953559197) (lf 123709823844560) (lf 3440987)) (node (lf 3825606697) (lf 14564270217) (lf 129207784521898) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 128654538260526) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688721) (lf 132505178546321) (lf 1056865)) (node (node (lf 30238247673875) (lf 16108003440) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558569) (lf 12765570287405265141786) (lf 3473719)) (node (lf 53330676293661) (lf 12953551032) (lf 958565) (lf 3342691)) (node (lf 58827026571307) (lf 981897982156300426) (lf 62129722695729) (lf 133050571571216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24463f9827f10ed 0x21ba489c57d0bd1 0x1fb248ac27f050e 0x245648a87e704fa) (w 0x245e2288543085d 0x24660c581910b1d 0x10fa48dc3d70741 0x1e0248ec443079e)) (q (w 0x1f14374491f8faa 0x248e2d388ec9243 0x1c52492c4e91035 0x13a440f49278faa) (w 0x1a8c38f492991e2 0x249649288ec8e3f 0x1c64495c7c50f85 0x24be3e28770925b))) (q (q (w 0x24ce2ad89318f86 0x19ea49ac5a70cb9 0x1f0249bc6a50fa6 0xc3c33049398faa) (w 0x24f63ea87d29277 0x156c49fc67b0eda 0x250e48f87c09283 0x1fe24a2c7d50e09)) (q (w 0x1e1a4a3c90708be 0x252e2c989498d3e 0x19ec49ec93d0f81 0x197a4a7c935129b) (w 0x249c37249518f82 0x24e649c86f892a7 0x246a4aac3f70a0d 0x1f543d04957882e)))) (q (q (q (w 0xe824adc7d312b3 0xea236c46708da 0x1e6a01dc43907b6 0xe4c2f487270f7e) (w 0x17a63bb86b28873 0x952359c21b04d5 0x138c40a495d8376 0x239428a883c92bf)) (q (w 0x258e096816e92c3 0x110a4b2c7dd0cf5 0xcf441e49678746 0x25ae073816e92d3) (w 0x151446d496d82e2 0x81412b496f8a82 0x196e32d860a92e3 0x25ce0cb82c70021))) (q (q (w 0xafc36487cd0de5 0xc0c17742bf8336 0xf4c2cc85ba8de7 0x18144ac87808b33) (w 0x25d616b82c892b3 0x25de11d823f0cdd 0x22d24bcc9450e29 0x18524bdc8b30a4a)) (q (w 0xfdc41d497d8bda 0x1ada4bfc831105e 0xd7c0b246b78f7e 0x158c25889569303) (w 0x260e28585090ac2 0x15924c2c5ed0bb1 0x2cc0b7498788de 0x21ac059888a9313))))) (q (q (q (q (w 0x26363bb87749317 0x1e9c3a0498f8e3a 0x264e23d85649323 0x1bb44cac7770e85) (w 0x266634e86fc932f 0x59a3adc7d50eb5 0x1c324cdc53706be 0x1f44383499d8d42)) (q (w 0x26764ce8762933f 0x4242ac8550021 0x2164008484f909e 0x212e42580109343) (w 0x1cb24d1c12d025e 0x269636883930d32 0x14bc4d3c4690741 0x26a62b085650a66))) (q (q (w 0x19ea4d3c523134d 0x14bc1d049ab8fb2 0xe024d7c533135b 0x26c61ae8673048a) (w 0x26ce29583f10a15 0x26d643a80b31195 0x26de42a80a91195 0x1baa4dcc5251305)) (q (w 0x2a446649bb8d3e 0x15242a089bd9342 0x23340598876937f 0x270e17b82f29383) (w 0x27024e2c5411169 0x118c1d049c18a82 0x27262a2888c938f 0x424e5c54511bd)))) (q (q (q (w 0x1be24e6c13f0286 0x24e417949cf8faa 0x274e447866113a3 0xbcc4eac9cf0e29) (w 0x2766350870093af 0x276e2c285870cd9 0x14942b1850712ae 0x277e3e2875293bb)) (q (w 0x1f044f0c7d50e9d 0x211e423801093c7 0x1bac4f2c7a70fb5 0x279e12c86eb8cf6) (w 0x964377c6a30ddd 0x277c39f49e98eb2 0x84e109826693d7 0xd744f6c28b0701))) (q (q (w 0x27c629583a093df 0x1db24f9c4dd111d 0xc0c45a49f593c2 0x2cc0b949f7911e) (w 0x27ee054816e93f3 0x1b3416086930de9 0x27f639183928d27 0x27fe2c285870cdd)) (q (w 0x1a660cd86990da1 0x5ba368c0eb0a11 0xd3c1974a01814e 0x28164c783769407) (w 0x228a503c14502e5 0x4f442a4a098a82 0x992505c1450282 0x29c0b94a0d8436)))))) (q (q (q (q (q (w 0x1772508c141141f 0x267c37d4a138436 0x285e17a8321142b 0x26ba50cc13f02d9) (w 0x1f443ae4a1b88f6 0x164250fc751143b 0x23444d74a218f0a 0x2262511c46f08f6)) (q (w 0x288250dc8931436 0x19fc45a4a218d3a 0x19fc4474a258d02 0x248649086fc944f) (w 0xd74514c29f0701 0x28b61fc85069457 0x19ec1bb89270fa5 0x22a419e8838924f))) (q (q (w 0x20fc19e88ae945f 0x22cc24788c09463 0x28d62d385909467 0x4251bc8430021) (w 0x19fc476485190a2 0x7460c981d09473 0x186430b83d90b75 0x1f763bb87dc9477)) (q (w 0x28f633e867f11e1 0x28fe1eb83dd0c35 0xe02520c69f0f49 0xb84189831503da) (w 0x29161dd84409487 0xc4e18b81a50625 0xc5e0d181a90629 0x1ec2523c27b06f1)))) (q (q (q (w 0x105c2014a498f8a 0x1f543d64a4b8886 0x10642004a4d8e2a 0x5ca527c5090a1a) (w 0x294e0338a51821e 0x295644681bb11c1 0x5b252bc7d10df5 0x4b40b64a59827a)) (q (w 0x29763e0866294b7 0x204252fc9450f81 0x5140b74a6189d2 0x2996222844094c7) (w 0xcba533c619121d 0x5c2534c2d705ba 0x25e41904a6b81fa 0x24841774a6d86ea))) (q (q (w 0xae4102892184b6 0xcd411d822494df 0x5140548a71865e 0x21642a4896f119a) (w 0x29d63e6868894e7 0x29de0cd80030d92 0x228a0ffc1ff040e 0x1914330420794e6)) (q (w 0x227c05187ea94f3 0x29f6274866094f7 0x29cc16380af1379 0x5b24dec549119a) (w 0x1f443d74a7f81d2 0x198426182f09503 0x1a9434d87c10df6 0x1eb633c87ad0f5e))))) (q (q (q (q (w 0x12fc17889390cc1 0x19e43d6862b098e 0x81e15c8206897f 0x96a263c0fd02d9) (w 0x187c32a47ad840a 0x2a1618388149507 0xc0c45e4a87911e 0x95c4a983769513)) (q (w 0x1a2c344800292a7 0x1a2e1e783be8d13 0x2a2e002800b021d 0x1e0a546c13302dd) (w 0xc1c1794a8f933e 0x2a4e54581729523 0x5ca54ac0370881 0x2a4a368c13f0da2))) (q (q (w 0x24e43314a938286 0x1a2c21f493985e6 0x8e4113468b8886 0x2a6601a8170952f) (w 0x1c1c54dc7d10dcd 0x9ac54b8268953b 0x64c0ca826a952f 0xc8a54bca97153f)) (q (w 0xc0c437497992f2 0x5142844aa190d6 0x2a9623583a09547 0x96a553c2b90649) (w 0x1a8c3874aa98376 0x1c3e1838a7c8d47 0x5ca53ec0eb02d9 0xdc0b84aab81fa)))) (q (q (q (w 0x2abe0dd8592955b 0x15d60cc85810ae9 0x1bfa558c0af02e1 0x1b42ef4ab38d3e) (w 0xfdc2214ab580d6 0x18641ec8482956f 0x1a42ef4ab98c2e 0x29f42864abb80ce)) (q (w 0x2afe2a088cc957b 0x2b062a4896f07ee 0x2972561c30306f1 0x9fc3054a5d8b4e) (w 0x169c3314ac588be 0xae450188a2958f 0x17b42ed4ac9855e 0x1c6e34f871a9597))) (q (q (w 0xabc15c8a031141 0x2b3e321866c959b 0x29b633c833d14d9 0x204238dc71b0f49) (w 0xcdc3384ad1860e 0x28541774ad38c86 0x2b5e2f6866c95ab 0x5ba536c2b914d9)) (q (w 0x27c256cc06b00ce 0x2b6e28389f18a52 0x2afa56ec9cd0a19 0x15044d04abf8a92) (w 0x110c55f4adf806e 0x5c40a1813f15be 0x2b864b78ac102de 0x2bc4df813f1579))))))) (q (q (q (q (q (q (w 0x2b844b78ac1157e 0x2af625c8650937f 0x2b3a560ca9b0f5d 0x19c2570c6270bc2) (w 0x1e4a571c50f0c86 0x2b9e3858ae58f4e 0x228c1028aa70b9e 0xb943364ae991e6)) (q (w 0x9141334aeb8ce6 0x9041334aed847e 0x2bb43398aef8476 0x2bce0f2826695e3) (w 0x9ac0f2803503a5 0x1ac1354af584ce 0x2acc3c34af7952e 0x2be617286509567))) (q (q (w 0x173257dc2b90641 0x2b9c1914afd840a 0x1e3a57fc2050b9a 0x2c0e37d8b018fa2) (w 0x141a582c6430cdd 0x19b2583c5290932 0x14ac21085070c62 0x172a584cb070742)) (q (w 0x15a4102832315ce 0x178457b88ed10ee 0x19b401c83bb066e 0x12d40088a090ce2) (w 0x128408e8143028a 0x23cc28386d10a16 0x23ac4778b0913e2 0x10fc1e7854110b2)))) (q (q (q (w 0x2afc4b789bf0886 0x15a4574888e95cf 0x23b457383e30c3e 0x23bc57b8877023a) (w 0x25bc0b98145137e 0x190416c82c895d3 0x2c2e3258b098ce2 0x5142828ae911e6)) (q (w 0xedc0b985730742 0x26fc56f80390776 0x1b4400888eb07e2 0x25bc55f83f910b2) (w 0x2c2c1d04adf95ce 0xfc40b9803b0a0a 0x11041fc86d10022 0x17843c785cc8077))) (q (q (w 0x190c37d866d0d36 0x138c18389d305e6 0x6ec01d80fd102a 0x19e454b8877040a) (w 0x25bc55f83f907c6 0x15cc4478adf11de 0x2b9c42c89bf11d6 0x28242a0865311da)) (q (w 0xbcc26485908077 0x1f0435286f90f02 0x11ac47889230cbe 0x2c24321864b0742) (w 0xd40b98505150a 0xfc433c803b0362 0x25bc1fc86d10022 0x223c55f8adf0882))))) (q (q (q (q (w 0x21644df88eb0ae6 0x150432988ed15ce 0x11ac57885f88077 0x18c41d08a710cda) (w 0x51428484990c7e 0xfe41f889bf0076 0x23ac42c896f15ce 0x2afc2a08adf0882)) (q (w 0xc7c15c888e8077 0x17343c9869f0e16 0x18441338877040a 0x178412482270bf2) (w 0xf8c338866d066e 0x25bc57383f907e2 0x26fc47788eb10b2 0x282455f8adf0882))) (q (q (w 0x1e0625a84a08993 0x1a7c3858aa7111d 0x21dc10285cd0f26 0x184411382670d3f) (w 0xfe41f185e10bee 0x21644b78abf15ce 0x1e4e50489bf11de 0xa9430b85b70ca9)) (q (w 0x12fa4e9c1af06ca 0xd7444789f70572 0x23ac3c9867313a6 0x4cc08e86431412) (w 0x132432787810a12 0x1b4456f844114c6 0x23cc4b78abf10b2 0xdca3c9c5410076)))) (q (q (q (w 0x1c14352871513ee 0x2714102827d0646 0x19e4578835d10ee 0x1c1619b89bf11de) (w 0x11c4e9c2a30191 0x1c1404181af06ca 0x1b4400888eb07e2 0x25bc55f83f910b2)) (q (w 0x1a7a382ca0915ce 0x19cc2f085f915da 0x1e4c24388f10e0a 0x23ac1f183970c9e) (w 0x4cc08e8a0911de 0x298c26487810a12 0x2afc1f88adf0882 0xec2a088f3137e))) (q (q (w 0x1a7e4b78ae70da2 0xfc42fc81a90ca1 0x23ac55f896f15ce 0x2be43394705937e) (w 0x1a7c1d0846b0e0a 0xec4798a630992 0x2b9c1f88adf0882 0x1504475896f157e)) (q (w 0x194c2b986408077 0x1a7e281816e8993 0xee4b7803b15ce 0x17e2382c46b0881) (w 0x178433947818c22 0x1ec43e287908f27 0x1ec6351831e8f23 0x168a531c5b50c29)))))) (q (q (q (q (q (w 0x2a6c3c74aa78362 0x2b7e0a283349537 0x19ca573c26d0c35 0x1f343a44ae9897a) (w 0x132432186608e93 0xbbc17982af0986 0x1a9434e87c10dfa 0x81455486e50dd2)) (q (w 0x2a144de849d1412 0x23ac04286790caa 0x4412689bf11de 0x2a42a080af10b2) (w 0x6ec2c4896f157e 0x13262a4803b1382 0x223a4dec5a50b19 0x18b2264c5410992))) (q (q (w 0x143424480f1040e 0x26fc47785cf07c6 0x4fc2a489c1049a 0x2a405788590022) (w 0x223c4b7803b157e 0x1324476865311e6 0x81e3d7878f0a82 0x9344df8a7f14e5)) (q (w 0x4409f85491382 0x2afc05480af10b2 0x1e3e2a0896f0076 0x27c42d283b50b45) (w 0xcdc26186710cc6 0xc7c17881b10c86 0x282415c8a6f097e 0x1a743e086fd0f1e)))) (q (q (q (w 0x19e437286e90d4a 0x23bc2a489c1010a 0x26fc329857711e6 0x2afc42c8a8511d6) (w 0x23b4447896f0076 0x16ca261c5410992 0x1d5c33184cf078a 0x1a94350878d0f82)) (q (w 0x1b2c37c87010d1e 0x138c083819b05e2 0x12fc40a86470c42 0x9fc13d89c51592) (w 0x96c12b81b304e2 0x21433c82070986 0x23a442b85491382 0x194c47980a30fe6))) (q (q (w 0x2164008813f150a 0xec55f80a9015e 0x1324476888f12de 0x2822103c7070a82) (w 0x26fc47782050f1e 0x150401d85491382 0x130e08388148077 0x1e3c50482b905e2)) (q (w 0xec103869b0df6 0x194c44788f3150a 0xee2a084c911da 0x15842b28521134d) (w 0x1326237855e840f 0x1a3e05780b3146d 0x1a3c43980ad10a1 0x5b403289b5027e))))) (q (q (q (q (w 0xfdc286469b82e2 0x1a861a7832c8d3b 0x1a9619a819514e1 0x19c2372c3df01a1) (w 0x9ec3fe46f9869e 0x93413e86fd9102 0x1bf648a86fc8f1f 0xbca3d7c679158d)) (q (w 0x2bc22148598362 0x1e163e2878492df 0x141a4d3c5230741 0x2cc21f49bf8a46) (w 0x271620c85089383 0x185430c81f10b75 0x29be25c83a09413 0xe82538c24106c9))) (q (q (w 0x295c3ae4a7387a2 0x295e25983a08ebb 0x19824d3c521134d 0x15a445e4abf89c6) (w 0x2b842e44ac99176 0x164455982f295c3 0x2bb610e826a9567 0x271a578cae50b99)) (q (w 0x2cc221446988d2 0x2be6237843c938f 0x42584c54510a9 0xb741c04805900a) (w 0x6a41568b0b8706 0x1e843044b0d834a 0xc53a8722961f 0x10401e87238726)))) (q (q (q (w 0x45c08d80f701e6 0xb641bf404182ea 0x29da079c9750592 0x4207bc2b1056e) (w 0x7b418a419d833a 0x2c461c0837f14eb 0x5ba589c47b0741 0x107c2b04b15812e)) (q (w 0xe6c2778b178aca 0x15144654b19872a 0x39c0b84b1b8a92 0x26964d2819a963b) (w 0x158252fca5f0f5d 0x149458fc56307ae 0x2c8e25c866c9643 0x2282592c54910e5))) (q (q (w 0x15144704b278a8a 0x2cae2a288749653 0x206a596c5451025 0x15144724b2f8376) (w 0x15ce2c085729663 0x12e0d3804b0741 0x155a599c0eb021d 0x117c2ad4a05940a)) (q (w 0x1ea63bb87a8966b 0x2cde29583f50a15 0x19c259cc3f70879 0x27541bc4b3b8a4a) (w 0x1a4c0cd49d585e2 0x27164e2850c8d27 0x158a59ec59f0ae9 0x24f43304b3f88ee)))))))) (q (q (q (q (q (q (q (w 0x24fc2ab493d8cf6 0x2d0e50e87d69683 0x46a5a2c67b09f2 0xbc201fc03f0622) (w 0x123c15c84fb0eba 0xf941f487228ebb 0x141c0368400968f 0x18e43284b498a12)) (q (w 0x514197463985b6 0x173c18e862c9697 0x2d3e1528616969b 0xf5601683d50099) (w 0x122c3914b5183e6 0x169430d4b538922 0xde4331826d16ab 0x11d45894b57861e))) (q (q (w 0xb6c172832c9627 0x13a4499866296b3 0x9c02649338b4e 0x9aa013c0d1019a) (w 0x19421f4af395e6 0x1c4c39b4b5b80da 0x2d7600183ef0d2e 0x1dd25afc5f10bb1)) (q (w 0x116c30247a98f52 0x27643ab4b618b52 0x201a5b1c2f113b3 0x17b44404b65820e) (w 0x24bc2ab4b678cfa 0x1144302492f8ea6 0x2dae226855a96d3 0x2db63f38183100d)))) (q (q (q (w 0x2dbe3be856f0b19 0x1d5a5b8c35f06fd 0x19ea3eec67b0fba 0xd5441347d78fae) (w 0x143c3388b738a2a 0x1cb6396839296eb 0x1ddc3ab8b6509a1 0x6144034b7792ca)) (q (w 0x138c4034b7990de 0x19ec4f2878696f7 0x1e1e44085a70b1a 0x169c2c689430cc5) (w 0x5ca4f2c87d1102 0x25642c64b7d8152 0x28c2f6848692b3 0x10f4221839b0a96))) (q (q (w 0xc1c4034b7f877e 0x198a5c1c86b1703 0x1e9c3e38b8316f6 0x169c3d2c6050f4a) (w 0x2dfc43b8af91102 0x17841df843d088a 0x11444ac4af990fa 0x1ddc3ab4b7f8b4e)) (q (w 0x1d4c07e84d0970b 0x19ec3ec87c502e2 0x42c5a947538a8e 0x132c223844d07d2) (w 0x1d5c219843509a2 0x259404287770e86 0x21e442088710ea6 0x12f42b047438756))))) (q (q (q (q (w 0x2c11047538972 0x19c416c83270592 0x19042ef823f135e 0x159c5c089e48eaf) (w 0x21ac43d88430eae 0x151c1d58b768eaf 0x21d457c87d990e6 0x1f7a57cc86b10fa)) (q (w 0x2dde33d83250d46 0x210c56e8b7b15f1 0x2be60768a7e95bb 0x29425c3c8430022) (w 0x2e1c0058ab500d2 0x174432586410ba2 0x1c843814a5195ba 0x19ec17887df0e07))) (q (q (w 0x2e1e083830715bb 0x210c4e64b89900e 0x2e2e0c28b40939b 0x2e3621f80330879) (w 0x25625c7c93f0aa9 0x121c04f84430746 0x2e462d38b8d088a 0x2e4443983ab16fd)) (q (w 0x21ca5bfc8771102 0x1ea42aa4b91971a 0x11445c84b938c0a 0x8845ba8b93088a) (w 0x169c2b385df047e 0x1784421888116fe 0x2dd643b800510fa 0x2dd25bfc0830199)))) (q (q (q (w 0x192c59584dd0bda 0x21d443b839b14a2 0x2e46556844096eb 0xe0a5cac2f70705) (w 0xa9430d8b9783ea 0x2e6e1578b889733 0x2dd42e88b9d8c82 0x2dd6595864b10d6)) (q (w 0x1e9c3edc7db0cf5 0xeac4b788728f4f 0x192c43e87570746 0x2e323abcb7514a2) (w 0x21f43ab87d908de 0x2dd443a8a5110d6 0x2e24435475796f6 0x17443208b2b055e))) (q (q (w 0x1f5a3abc64b0eae 0x2c1c3ab47d98fa2 0x19045928b9a92df 0x1d5c4b785d107ee) (w 0x2d9c329886b0c96 0x25be05187e68eaf 0x294621e8b8d077d 0x157a5bac4510c11)) (q (w 0x17c41d04b7b89de 0x19ea3abc87b0eae 0xc3c403495b92b6 0x1cac3b587ba9713) (w 0xb4c5cdc3930c92 0x181432e866308ae 0x1a0c3d087c116c2 0x169c2c644578b4e)))))) (q (q (q (q (q (w 0x1c9e393839296c3 0xc8c383c7d90e0d 0x1d3c5b284cc8fb3 0x21c426e84570faa) (w 0x220443585e110f2 0x11143d2445790fa 0x2cac22b88770abe 0x128c24c84b10966)) (q (w 0x22042d385f10742 0x12242f0861f10f6 0x2d9c329887d0eae 0xf8c2ee44578bda) (w 0xfcc528475783f2 0x26fa3d2c3a108d2 0x1dac5b749bf87ea 0xc5a986950b52))) (q (q (w 0x13441f484910036 0x1d3c48b84330996 0x1ddc3ea87890e76 0x15042aa87750eda) (w 0x15522d4c4510756 0xe4a4fac4d113ea 0x8d421c472b8e56 0x12442458b468873)) (q (w 0x10bc26585ab0042 0x1cec3a7858d0b26 0x1db43bb87d50f12 0x19fc2aa89f50eea) (w 0xddc437473b8756 0x1d8e3bb87628e9f 0x22024fac1490a19 0x1e1c43e4b65929e)))) (q (q (q (w 0x2d965b2887c8f0f 0x121a5b3c5290cd9 0x2dbe52884430146 0x176c2ec806f07fd) (w 0x1c1e3838320973f 0x2e86331892d06e9 0x15044aa852110ed 0x14bc3364ba39656)) (q (w 0x21dc5d3c64b174b 0x143c3364ba98cfe 0x2104438873b1757 0x24fc2ac473b90f2) (w 0x2ebe22b8ba4975b 0x13ea3a0c7a70e81 0x15923d3c67b1686 0x198a5d8c563096e))) (q (q (w 0x1f543e08bb39706 0x25523e9c67b0fa6 0x159c39d47d58a42 0x21cc5cf8451176b) (w 0xc9c1104bb789e6 0x1764320806f12ee 0x2e825dcc66f0bb6 0x2e864378aa102fe)) (q (w 0x49c33d8b4309f9 0xf8c5d0834f10da 0x159c3c383a316de 0xcdc28788271772) (w 0x2edc337866d0a72 0x115c42188810b4e 0x21dc26e839b10fa 0x2ed45cf4b43975e))))) (q (q (q (q (w 0xcba5b7c4f310e6 0x2ed60988ba1869a 0x198c13685a50c2d 0x21bc550818706f2) (w 0x16945c08662976f 0xd741ac81af169e 0x1ddc38e87c9176e 0x19b428785550eea)) (q (w 0x2dbc23987e70cde 0x210c5a18a09088a 0x21ac43e845710f6 0x2ebc43b84dd0736) (w 0x210e1d587868eeb 0x2d9c43a4b4390fa 0x19b23bac4570eea 0x2c4c5044b6f935e))) (q (q (w 0x21ec22b8b6e9703 0x294420f866c975f 0x2eac2d4887307e6 0x16fc43c884110e2) (w 0x101e43e8881080e 0x107c528884310e5 0xfd42ec85070ace 0x101e43e840710ea)) (q (w 0x141c2b3873b10e9 0x105c20f88730bb2 0x101c504844508ca 0xe845d7887709ba) (w 0x115c30f887b0eea 0x2e8c3d2440790fa 0x16a643d803b164a 0x2dea39dc3ab085d)))) (q (q (q (w 0x1d4c1d08419082e 0x101c31785d910f6 0x245a3a9c4570b52 0x192c1d047758756) (w 0x1dd443983f30f4b 0x24d43e187c50e7e 0x1dd61f1864310f6 0x220450484170f49)) (q (w 0x1d4c43b84dd0eea 0x21ec203862f0bb2 0x101e2d4887d08ae 0x2ea44408b8110ed) (w 0x21ec203867d0cfe 0x5c2203c65308ae 0x5ca2d4c16d00ca 0xc041bc4753816a))) (q (q (w 0x1e963ee84ca8eeb 0x73a2b9c1990ae5 0x161c32841cf8326 0x15de0cc85768ca3) (w 0x882165c1970595 0x6541114221832a 0x89e0ca82268447 0x74a112c1950449)) (q (w 0x160c2cc41d38326 0xb260cb82c88b33 0x16f22fcc5850bf1 0x160c2dd45bd8b06) (w 0x1f0e0cb89748b77 0x1a3a37ec3670df9 0x161c55e468f8152 0x18e62c386389087))))))) (q (q (q (q (q (q (w 0x24d2106c18d0419 0x15ec2d949358cfa 0x19262bf86488b67 0x83a1f7c38907dd) (w 0x63c160420f831a 0x7060c581c08583 0x125a2f5c57d0bd5 0x63410544978716)) (q (w 0x7160c581c48417 0xeca0e1c18b0385 0x6442b643b3870e 0x15ae0c8856a8adb) (w 0x1c3a2b7c1910add 0x16143c0470f8cfe 0x25d60538aec8f03 0x2a4a54fca9f15e9))) (q (q (w 0x65c0794abd8152 0x2bb63418b3481e7 0x2d7215fc18f057d 0x6340ff4af58712) (w 0xe261c48b4683ff 0x2d4a502c6871409 0x1a0c5c94b358716 0x24ce33f8932968f)) (q (w 0xa34ac6950005 0x1a3400146978d2e 0xe34880028d1b 0x66a012c6a70049) (w 0x1b2c0cd46918d92 0x1b26366819a8d4f 0xe4a0cdc6cf0335 0x1ca41c946cb8e4a)))) (q (q (q (w 0xf3639a83cc8727 0x19ea20ac7390829 0x1f44361467b8fbe 0x1af63e286bc8d87) (w 0x1afa1e6c7c50799 0x1c8435a46bf8eee 0x1b0639086c08d6b 0x92362c7210d89)) (q (w 0x1f343bd40258e42 0x1b3e3e6872e8d9b 0x1b4a35cc7cd0d71 0x1f3436e46d38f9a) (w 0x1a363e7868c8dbb 0x1b2a353c7cf0d4d 0x1efc35546cb8f9e 0x1c863df87268d57))) (q (q (w 0xa36bc79f0dad 0x1e7c36440038f3e 0xe4e3cf83928d93 0x1caa34ac76b0d29) (w 0x1c4c35647258ed6 0x1b6e38986da8d5b 0x1a5a371c7130dc5 0x64c00846978e26)) (q (w 0x6860d080108327 0x420ccc1990021 0x65c0084195832a 0x67e0cf8010832f) (w 0x42389c85d0021 0x2194008472790d2 0x1cae41280108e53 0x42397c8610021))))) (q (q (q (q (w 0x240d740118fca 0x3600681ae8013 0x15b2007c00f035d 0xe342b541af871a) (w 0x15b61c6856e8ad7 0x15aa0d7c579035d 0x15e42b6456b8af2 0x15be2c085768adb)) (q (w 0x18e22bbc1eb0b31 0x10843c04599896a 0x1cd62a2875c8c73 0x12cc39cc4b10ac1) (w 0x1dae1d1843c8ebb 0x115c43d863116dd 0xf9c39d4777880e 0x2dba3bdc8730e77))) (q (q (w 0x21ec2d386050bc2 0x1e7e50e873c8f03 0x1dee222846f0ef5 0x1efe0068009032d) (w 0x158a3e2c7811101 0xcf41ba47cd8a1e 0x1f4650e87d68f9f 0x26923efc3e71689)) (q (w 0x43a3f2c5ab0b5a 0x20960b7816d005e 0x1a9242ec06b0449 0x1c52430c00b01de) (w 0x1c6c3044865926e 0x2d4e347844090d3 0x133237bc6950ded 0x29425aec66113c6)))) (q (q (q (w 0x1dec3e24b7b87e2 0x21d43bb887f088a 0x12f45ce47c59656 0xe8443585730966) (w 0x2e063bb8b2b10f6 0x1f142af84b11739 0x1f6c3d089910c96 0x21f42b98b81126e)) (q (w 0x2cac43d83a110d6 0x122432047c58eee 0xf9c19084ff055e 0x1cf443986a3143a) (w 0x2ec43bd846f0e8a 0xd7c4368827024e 0x192c3388337069e 0x19f44378881135e))) (q (q (w 0x21d459587c50d02 0x1ddc2b9887d10fe 0xbc23bdc87b0742 0xc1c15787ab0e06) (w 0x201c3208781020e 0x11bc44082070972 0x15cc43e887b088a 0x2ec424c886b0eee)) (q (w 0x148424c87771692 0x81e3bd887b0742 0xd641a780ed0591 0x21bc32586710c82) (w 0x148428482070d02 0x21ec1d0877b0932 0x81e58c87770ae6 0x5ba3bbc5f51411)))))) (q (q (q (q (q (w 0x13f4042877b823a 0x25944c887630862 0x100a3c0c3e70fb6 0x1eae220843d00d2) (w 0x19c43e2c2490bf1 0xcba5c9cba51703 0x24543044b9d8262 0x1c8a5d2c44508e2)) (q (w 0xe02391c3ad074a 0x21941bc4ba986b6 0x2ebe1cd84ee9757 0x59407282e301f5) (w 0x1dfa07dc16d02c2 0x1d0421841658d2e 0x1d0629a8b3e85c7 0x198a434c86906ed))) (q (q (w 0x1694496c379125a 0x2cfe30c861504da 0x340078009146d 0x2ee6183893c976f) (w 0x19ca5ddc0070295 0x105c2834bbd869e 0x81e3298206977f 0x13325e0c46f0ac5)) (q (w 0x41c5ae4bc3943e 0x2f1617b837e96bb 0xb2a4d6c87b1359 0x2f1e198832d027a) (w 0x11025e4c86506e9 0x2f2e0348005077e 0x12d43384bcd8806 0x2f464d68560979f)))) (q (q (q (w 0x2f4e13682f706f9 0x13325eaca1d09fd 0xc40c94bd7820e 0x10c402984fe97b3) (w 0x1a441c4868917b7 0x16bc4398101020a 0x2e942668281050a 0x2e1432383730c0a)) (q (w 0x1c543d08a1d132a 0x24dc3eb8965127a 0x123c420887110f2 0x2e96437830f088a) (w 0x21ac5aec30716b9 0x36c0828a7697bb 0x13342d8805d0456 0x1814191832109fe))) (q (q (w 0x267c50e8b850c12 0x24dc3eb89650f42 0xd3c413886d024e 0x2104438887906be) (w 0x123c5ee86471102 0xcdc2f08ba5066e 0x2ec422286710cda 0x135444089ad0946)) (q (w 0xe845e888070972 0x2e96103888310f6 0x2f2633883371791 0x1f5a5efc3a50711) (w 0x21b41f3812717aa 0xd7c1a7887f104e 0x21cc33686710bda 0x12e44d68bb108de))))) (q (q (q (q (w 0x220c43d83a1091e 0x6045e44bd5840e 0xc3c5d884810fce 0x12e44038bd510de) (w 0x26b443d83a117a2 0x17b45cf4ba5974a 0xdd456986609793 0x1d644f0871f0f82)) (q (w 0x1a9c3c685b297ab 0x5960b2856a97c3 0x132c2e48ae50ea9 0x123c1f383ab0ad2) (w 0xe0c13680c097c7 0x28da089c2f70226 0x2f962828b5b171a 0x2e1a5dccbb910d5))) (q (q (w 0x514436886b0572 0x2f4425888070a12 0x21ec1d08ba510ea 0x2e961038883135a) (w 0x2f461878a6d10d5 0x168c2de81f1172d 0x2f9e0b880350caa 0x5d45f38bd110dd)) (q (w 0x11c423784370fce 0x2c9410388830ac6 0x28dc436868f104e 0x51409f81330ade) (w 0x2e8c5168807023a 0x2cac59285070a12 0x81c5d285610962 0x10de4d6887b0742)))) (q (q (q (w 0x26b61d281010711 0x10c4266808514d5 0x1d843af899113be 0xe0c136860a8ebf) (w 0x1f0433182f70cae 0x2c963e0865d0f42 0xe025d1c11d098d 0x19b25d2c29f0696)) (q (w 0x1c6c3054b819702 0xb94339471b86f2 0x2f9e172865097a3 0x18525f4c26d0701) (w 0x2ee44034beb8b4a 0x19b45f386729773 0x2fb620c85d897cf 0x173c2e482310bd5))) (q (q (w 0x2ede43d8bb697df 0x2dce2878b730ce5 0x194c435874310f9 0x21d443987439106) (w 0x2fce06c869697e3 0xf9c2e684ff00b2 0xe245ed869697eb 0x144c5fa872c97b7)) (q (w 0x133427c83a5075a 0x277c50e8b010996 0x128c1f389ab0fae 0x17d42f683a110fe) (w 0x21c443c887b0bc2 0x2e2449e4bf79082 0x19cc413835f10de 0x2fdc2878515159e))))))))) (q (q (q (q (q (q (q (q (w 0x2b3e43b8873091e 0x16ca5c4c451171d 0x24f432e81e383c6 0x26ac49585690c42) (w 0x1c843c6879b17de 0xf9c3ef848d0d96 0x2f6a246c7d71602 0xeb4396886b0212)) (q (w 0x123c26584cd074a 0x2104438887908a2 0x26ac4ef85110a26 0x25944ca87d7143a) (w 0x16cc56788808b67 0x198a2d9c87310ee 0x185415485a51542 0x1f9c43f85ed0c32))) (q (q (w 0x11342238453091a 0x24ac4c68555088a 0x21c443c89ab12ca 0x2fc42d98b891102) (w 0x16ce43a887310ee 0x1e6e29c853b0741 0x2140b54acf8ce6 0x1c7c3a24b8f823a)) (q (w 0x21dc26e85b297b7 0x2fbe34c879c8b67 0x190c41383610cdd 0x2edc437865d02fe) (w 0xa9c15082a90b4a 0x114c3f386190c2a 0x26344958555088a 0x2fc64b289ab1682)))) (q (q (q (w 0x2eda591c4b71645 0x2f9a5fbc2a70542 0x2d3427f4bf99646 0x1134223848c969b) (w 0x13745c4448d8aaa 0x2ff6247862697f7 0x1df40cd856b0c8e 0x16c42d782810e4a)) (q (w 0x114430286090b4e 0x1f6c52089ab1492 0x16ca5ffc5110a26 0x3006279854b084e) (w 0x21bc601c35f0701 0x17843048bff04da 0x1f6c520861f17ce 0x143c2288c01072e))) (q (q (w 0x21045fd8515104e 0x2fca5ffc87910e2 0x123c26684ff00a6 0xf9c48b8431003e) (w 0x144439684dd17fe 0x30041e08bfb0a26 0x25944ca8b850ec6 0x2104438887908a2)) (q (w 0x245e2f68bf0803f 0x137448b848d10fd 0x21c443c8965131a 0xe02246c01f1102) (w 0x209c1af89178552 0x60c0bc886f0fce 0x15ac3144bf1830a 0x17b45fa887e97e7))))) (q (q (q (q (w 0x2fd642088710bc2 0x2fd42d9839717cd 0x132c1d683a50e5a 0x1d8c580848f099a) (w 0x21e44b287d7170a 0x13cc2a5842710e2 0x1444289850f0c3e 0x137400f8881091a)) (q (w 0xf4c1e78614803f 0x18641ec8616891b 0x2fd6154861a8b67 0x10d25f8cbf1100d) (w 0x2fee1d684d10036 0x197433182d30c91 0xe161af838497ff 0x3006441865310f9))) (q (q (w 0x21fa602c6531105 0x301e2f085ed0b9a 0x7e26e801f0e85 0x2d223a1cbf10ab5) (w 0x109c604c5ed0bea 0x5417581c09817 0x10cc2c8866303b6 0xe4c22685ab079a)) (q (w 0x1e1443888790dae 0x302c43a40159256 0x277c26584890a1e 0x10ba0edc3ab1356) (w 0x120a175c40f0816 0xe6c30a861717ee 0x19742d28be7072e 0x19cc336864305ca)))) (q (q (q (w 0x15c00d869685cb 0xb921e6c433085e 0x1d2c24b82e58c3e 0x3740ed82eb002a) (w 0x265426584d1094a 0x26ac4b289df1256 0x7c2a584270756 0x66a00ac4dd0a1e)) (q (w 0xde41668345061a 0xa9c4378bb706ee 0x210443c826d0552 0xc7c31185ca83b7) (w 0xddc18682890456 0xd441ac886d10de 0x2edc3218671066e 0x16942db865d0cc6))) (q (q (w 0x1d9c28f81db0c36 0x1b2c39087250de2 0x17ec287887110f2 0xba443541db8fce) (w 0x29e431584cd0457 0x30040ed8645094a 0x21f42fb85ed10fe 0x277c33d86a30e3e)) (q (w 0x2c044d5892b1492 0x76e22285e10fae 0x132c26880dd092d 0x114c2a881da8513) (w 0x137400f844d088e 0x124c1e641db802a 0x1c841d284cb09a2 0xbae28f87670ed2)))))) (q (q (q (q (q (w 0x124e4b2898d0e85 0x1d322d5c13302d5 0x134406e8497079a 0x76c24943cd8996) (w 0x106c20041db89ba 0x3f404285aa8927 0x109c1728c008b57 0x5426e850f0a96)) (q (w 0x560ed89ab1256 0x76e32e81e30cc1 0x2eda0f1c6cb0f1a 0xe0c1ac82e58546) (w 0x21bc3f389b106fe 0x21ba311c17f02fa 0x1824136836f070a 0x188c41382eb0826))) (q (q (w 0x2104438887905ee 0x201a1b7c4510a1e 0x21e4175838582f2 0x21aa175c84110e2) (w 0x16ac266862505e2 0x147420588270862 0x21d41b7893d05d6 0x26ac4ef867b0e06)) (q (w 0x156c3ed8a41132a 0x30142288965131a 0x7c26e80151102 0x1c843b3851e85d7) (w 0xbae175887c86df 0x1e1c26586210799 0xbac2c483ab126a 0x137400f884110e2)))) (q (q (q (w 0x26ac49589df08a2 0x544408965132a 0x3014115862a803f 0x12bc2668b65127a) (w 0x277c524801f094a 0x5626e80151356 0x10e200fc77d0ad5 0x169c302860b0826)) (q (w 0x104c20585c88457 0x22045f88b4085d7 0x5626e80151712 0xcba1e6c34f0661) (w 0x111430a44398276 0xcc416c82ca8a3f 0x2ffa310c3350b57 0x1e743de89130722))) (q (q (w 0x8d40ef82d30d32 0x24ac30589350cc6 0x2d1c3b987711482 0x25f20efc5a70aaa) (w 0xbc2169c3d707ba 0xbc21c8c703055e 0x24ac5ff4623860e 0x8ac39287a30f76)) (q (w 0x169c0ef85130a22 0x4e609c833083bf 0x128236bc71506f1 0x26fc378c50b01de) (w 0x148e1cd852307ea 0x132a3a1cb130ac5 0x3c4430474d8756 0x1d9e1d584d081e3))))) (q (q (q (q (w 0xe04197823910b9 0xe6c5f34769865a 0x2c7c2b184370842 0x1e1e16989928ee7) (w 0x134c26c83ad0711 0x4840b680fd099a 0x287427d84f9023a 0x123c4d587d713be)) (q (w 0x21d41e0884110f2 0x26bc29b8525104e 0x21dc43d87730a1e 0x2f9a090c883002a) (w 0x100428547738bea 0x128400580ef0f47 0x16d42ba48619692 0x29e62f6897d173e))) (q (q (w 0x5b443e80fd0ecd 0x287427e811d0ca6 0xf9c4d587d713be 0x264c3c384d510fe) (w 0x2c7c29288750a1e 0x5443b8121040e 0xf943cc89128ecf 0xeac2b6842f0d9a)) (q (w 0x21f4090861f1686 0x169c302860b046a 0x11143c0865310fa 0x149443a850f0aca) (w 0x21dc0908207163e 0x1f6c5208991002a 0x7023ccc7671102 0xc4418381050db6)))) (q (q (q (w 0x198c2c884d10efe 0x2d0c2d383ab0ada 0x187c2df865310fa 0x24ac3c289df0242) (w 0x2cd20e0c8811356 0x2fec27e8449024a 0x21fc1f387df0f02 0x1e6426a88070382)) (q (w 0x1f6c4ef8a1d1322 0x210443c89ab0fae 0x14dc413850f0782 0x81c58f852510ea) (w 0x220400a88770242 0x2b4c1ba40158ece 0x2140b74121927a 0x12241f18ae08383))) (q (q (w 0x246a36dc5090a16 0x18523b3c4b7083e 0x1bc428347818bde 0x1e661fa8b5e8de3) (w 0x1b7634886dd0415 0x246e37889570ac5 0x17cc4abc3630ce5 0x2d0e11c82aa95c3)) (q (w 0x10de1cb839b086d 0x2eda5a3cb1312f9 0x1a5a5afc36106c6 0x21b45a68209092a) (w 0x144c2888b730e5a 0x173c420887110f2 0x209a5a6c5c90bc2 0x2d96287851515c2))))))) (q (q (q (q (q (q (w 0x1e023a6c48f0e99 0x2d7c41347819626 0x2fde28785150ce2 0x141a5fdc2490ce1) (w 0x13aa600c4250836 0x107c1d044eb8736 0x302e2fb866e980b 0x1daa606c6cd0d21)) (q (w 0x28c0b7476b87c6 0x13ea608c11d181f 0x2e143b184cd1746 0x1f9c0998c0e9827) (w 0x201c0bc8183104e 0x10f41e88a50982b 0x30662588954982f 0x304e2478c1312c9))) (q (q (w 0xe8260dc3f10de1 0xe3c1d943f387e6 0x36434b8af50e66 0x13e427d802300b6) (w 0x8821c7c4cd0996 0x17cc3374733847e 0x12f425a8954983b 0x2f5e26f8bd6983f)) (q (w 0xeca60dc39b1835 0x308626684cb0046 0x308e1d085f117cd 0x30621c7c48f071d) (w 0x166433a4c19896e 0x2f960778be48b33 0x30961fb89550a16 0x3bc265868f12cd)))) (q (q (q (w 0xfdc4aa850b0912 0x24c6498855692cf 0x309e1ae8359176d 0x163a614c3970a79) (w 0xbc20dbc5ad036e 0x305443a4c2b8c4a 0x544398c131682 0x304e43b84dd1106)) (q (w 0x1e9260ac031039d 0x1d8c27e47a58746 0x12740a3850c985b 0x2a962328aa4985f) (w 0x17b41698b230741 0x13ae1ca84ea9863 0x30ce221806d02dd 0x2d3a61ac2d90591))) (q (q (w 0xb1c19a4c378b6e 0x176420c8a569873 0x115c318863b0cda 0x198a22bc87b080e) (w 0x13743e9463b929a 0x194c43e88810b4e 0x2fc426e8b40929b 0x253643b8c13129a)) (q (w 0x1db44f0875b071d 0x1c943dd438f8aae 0x2fc61e3858c94af 0x156c3b689e112cd) (w 0x143c612844510ee 0x259e00a8873129a 0x156c32e83c703c5 0x14220f1c76d0f82))))) (q (q (q (q (w 0x8242e74c138936 0x176c1fd82208413 0x17b45b28b730bb2 0x13fc608891496cb) (w 0x1db438f875b06ee 0x30823adc86f0ef2 0x21e44fe86cf0fba 0x1f76247801510e2)) (q (w 0x1d6c3ee845b0ab5 0x21cc338833706be 0x1444289850f002a 0x21dc4a68515104e) (w 0x2f74403475b891e 0x10f41f1875b0c86 0x21cc43a8883091e 0x1d6e4408589002a))) (q (q (w 0x1f764fe86cf1841 0x209c550cb711541 0x16bc33182f70a2a 0x14442c489e10fba) (w 0x21c400a894d0a26 0x123c3b6888110f2 0x1dc4495888310ea 0x21dc3ad84450ab6)) (q (w 0xcdc1af874e8eb7 0x123c3d2875a8e9f 0x1d3a3adc8751106 0x1ed430b871f04da) (w 0x190c5af86270b6e 0x17b456b85670ce6 0x209c287875b16ca 0x123c43b894d0a2a)))) (q (q (q (w 0x5443988751106 0x2dce05184408eb7 0x11143f38bdd8746 0x2e142ad8aed0996) (w 0x220449b89650eda 0x21cc3ad857516ca 0x123c43b894d002a 0x1f723adc8751106)) (q (w 0x1db45c2855b08b6 0x21e4440893712ca 0x1dca612c01510e2 0x16dc57347738736) (w 0x190c3388bf70e9e 0x1d644f0871f03c6 0x1dcc3d583a30996 0x209c287887110f2))) (q (q (w 0x162461285fb0a2a 0x1d6c4a685130a22 0x21dc4418875091e 0x2a820f1c01510e6) (w 0x1f741e2866305ee 0x1dc44f0892b0996 0x21e4222855b0eda 0x540f1858910e2)) (q (w 0x145441385110a26 0x220c2478877129a 0xfb434b41e390ea 0xea406d872d169a) (w 0x1334265862d0046 0x2e143b18b011502 0x21f42b489650fae 0x21e43ad887f03c6)))))) (q (q (q (q (q (w 0x1444289884110e2 0x220c2478877129a 0x78e43b84dd10ea 0x78c43b84dd12cd) (w 0x1d3e09f868e878b 0x11043adc4451281 0x21dc3a789cd0776 0x253428784890a12)) (q (w 0x1f760f1801510e6 0x24dc3b68aed12dd 0x25be00a88731102 0x186c0f2c1e5039d) (w 0x126c1d085b50b46 0x1d3c284868f015e 0x10f41f8844110f6 0x143c43b844112de))) (q (q (w 0x5443981e3129a 0x1f743d283c50ade 0x21dc26e88770eb6 0x17f430a8880878b) (w 0x17841d1858d0b4a 0x1d3c2e484450882 0x1db458087850ab6 0x15a449b87d71356)) (q (w 0x14244aa83e310fe 0x253428788770a0e 0x21f40f1801510e6 0x2f922fec883078a) (w 0x2a042ad86db088a 0x24dc3eb876d1602 0x78a347c87f0ad2 0x21dc2fe868f12ce)))) (q (q (q (w 0x21cc0f1894d0a1e 0x220c1e2887d002a 0x78c26e887683c7 0x19b421087c483c7) (w 0x11ac4be43c58ce2 0x18d45af84070b72 0x2d942f68ad70ce6 0x101e28a88270a1e)) (q (w 0x15b45c18bdd13c9 0x111422f86cd0fce 0x21f41e081df13fa 0x101c440865308ae) (w 0x210443888790b7e 0x78c30f801510e6 0x253443a85110a26 0x1ddc1d041df90ee))) (q (q (w 0x2f2c1cd8402880f 0x2eca22bca51080e 0x14405e45fd8b4e 0x301c59a804500aa) (w 0x41c085826d0b5a 0x186c5ff846109ea 0x1eec3a384cb09a2 0xe8c24683d30d5a)) (q (w 0x1eac39687250d96 0x220422b83950782 0x2c042ad84450bfa 0x17a45c2898d1256) (w 0x21f44b289ab0fae 0x21ec0ef865310d6 0x21cc420887110f2 0x144c0f1861f002a))))) (q (q (q (q (w 0x21dc4a688750a22 0x17e2022c87709ba 0x180c1bc40bd8736 0x24ac38a855b0cc6) (w 0x25944d58937131a 0x26cc5f2850683bf 0x194c0f143f187e2 0xfc621083f088af)) (q (w 0x190407683291869 0xedc5a944618a12 0xe8428583f9146e 0x118424c849d17ca) (w 0x5443983f110f6 0x21dc3ad866d0ce2 0x259c2b9894d0a1e 0x11622b804503c6))) (q (q (w 0x11602286431771 0x11020f1c7a90c15 0x137402243f1876e 0x123c266404590ee) (w 0x115e24784ca87f3 0xe0433882e105c9 0x2de41af89b106fe 0x1145b68385104e)) (q (w 0x11643b894d0a1e 0x158a172c973065d 0x21cc022843708d2 0x29721c2c87b002a) (w 0x287c2694461926e 0x267419145e989f2 0x180e08382f28bfb 0x11a4347c9af0ac5)))) (q (q (q (w 0x54439887b086e 0x26bc61146ad808a 0xe142878b448d97 0xf4421e848f07c6) (w 0x21cc21b84690d96 0x220c022887b002a 0x1b2e1e887aa870b 0x11a41c286ad072a)) (q (w 0x544398045086e 0x1eaa1c2c87510f6 0x1ab61ca83d105a6 0x10dc23483850ac9) (w 0x11443d801510e6 0x21f42d387d2870b 0xe1426a88810ca6 0x21ec21b84690aca))) (q (q (w 0x1b6e022801510e6 0x15941ca8c310d95 0x11a41c282070db6 0x21ec00a8873086e) (w 0x14942b14385808a 0x10dc23483850db7 0x54439804510f6 0x11633f8876802b)) (q (w 0x22021c2c9af0ac1 0x1d1e00a84378cfa 0x1d3e43d83dd0d1d 0x13e23adc64d0ce1) (w 0x15cc32047779786 0x123c44187a58ca6 0x21ac08387770912 0x143c332837f05ae)))))))) (q (q (q (q (q (q (q (w 0x309c5db88070ac6 0x21fc2fb82a507ce 0x1d3c4be86150c36 0x54340886f09aa) (w 0x1dde326866e8e9f 0x21cc43a874f0ac9 0x1d3e3a38015008a 0xf9c093875f09fd)) (q (w 0xd3c43f882710da 0x21bc3388c3106be 0x135425c8681091e 0x11d42228873002a) (w 0x220c43d8b130a5e 0x1e523afc47b040e 0x1d7c2b047a9932a 0x1d1c3a78b130a5e))) (q (q (w 0x54022887510f6 0x1d1e38182f2808b 0x41c39a474f8eca 0x1d9633f80148ebf) (w 0x11433e8bc11101 0x26bc3b28877002a 0x19f4440846f0d5a 0x21dc022801510f6)) (q (w 0x11443d89a90eca 0x2d22022c76510ee 0x17d42f683a10962 0x149443d820717f2) (w 0x1d9436d8876840f 0x81c21b47c5808a 0x1d9443b87c507ae 0x2f02103c045002a)))) (q (q (q (w 0x21dc44084378a4a 0x54103867f0cfa 0x14942b04207808a 0x19fc43b8207008a) (w 0xb841bf4015802a 0x81e122866e808b 0x16323b2c2e10cdd 0x28c0b847c58ada)) (q (w 0xf740f885bc8fa7 0x1f9e5a880ce8fbb 0x2022413c12709f5 0x4b44234841830a) (w 0x21c60c0880890db 0x2fa439c4e31011 0x60c404407380e6 0x21e610d833490eb))) (q (q (w 0x202243dc1791011 0xa5c134487d82ee 0x110c233840290ff 0x21b6097886c929b) (w 0x2d024aac21f0669 0x9d4348496789d2 0x14c41d0496f84de 0x9d40cd45358a6a)) (q (w 0x51428649cd84de 0x28de16c833493cb 0x344234a5d8662 0x19ca550c893001e) (w 0x114c3f44ae78a5e 0x2d3609d8330968b 0x796018825f03c9 0x46212fc0091541))))) (q (q (q (q (w 0x21d43f440f981f2 0x165e2cb82648233 0x99a04ec09d04d1 0x86c1984aa18536) (w 0x2d4e055844296a3 0x2d7e57981d304d5 0x9aa5b2c2d90ce1 0x3bc2834b6d8072)) (q (w 0x4c40b74b798a16 0x12dc25885089707 0x2ede05984409767 0x2714286821b0801) (w 0x190432a4bb9866a 0x292c5db4bc38ae6 0x2f2e58f84ee9497 0x13ba5eec2c50659))) (q (q (w 0x4f44234be58972 0x106c1ff4bf78282 0x13c2603c5df0bb6 0x2ffa276c4ed072e) (w 0x55c06444f194ae 0x224c12f4a578702 0xb7c436816284bf 0xe040f6829d04be)) (q (w 0x11c42b14bff86fe 0x5c40638a949847 0x20a4051816717fe 0x97c16f880902f2) (w 0xdfc1c081ed053a 0x303a5ffcc23111e 0x21ec4144c2590da 0xa745d4487b984a)))) (q (q (q (w 0x25942878c2c9753 0x97c341835717fe 0xf8c14e82a31132 0x11042218a5708e6) (w 0x47444680370052 0x20a4607813302e2 0x21ec04f880902f2 0x152c420803b110e)) (q (w 0x21ee163832e9083 0x2d6c0738037108d 0x28c0b781710882 0x2106420888f08e2) (w 0x10fc220841914e5 0x29ce1ab837e94af 0x32c06681ef07a9 0x2ffe052826883df))) (q (q (w 0x24b613e85a71259 0x1642612c5a103a5 0x9a4a1c6631286 0xf8606881f707c2) (w 0x74a613c037021d 0x7241324c2d83d6 0xcc4076832c9877 0x30fe1208618987b)) (q (w 0x21ac4c580a11689 0x58c1238080968b 0x11543f44c4182c2 0xed41d04c439132) (w 0x6c413549b39366 0x311e4f88508988b 0x1ebe0dd89d10f5d 0x19ba4e8c46b0879)))))) (q (q (q (q (q (w 0xbc0cb4c49866e 0xa3c51d4c4b81d2 0x1bbc12b4c4d8346 0x314620b8482989f) (w 0xde24eac30113a9 0x3a40cb49d793ae 0x142c2598c0498a7 0x188262ac3cf0a1a)) (q (w 0x19e44ea4c578432 0x6540c9826a93ab 0x275e18089d698b3 0x1fc2619c0a91865) (w 0x9f413d88e508e6 0xcf40bd837698b7 0x2e460578b9098bb 0x33c0fb83d50881))) (q (q (w 0xf5656a832083ef 0xdfa54eca9d063d 0x317e1568ad583da 0x1cce2ef87330bb1) (w 0x2752630ca9b0b99 0x315421f49d584f6 0x6ec3894c558886 0x3196491865e98c7)) (q (w 0x319e0de81b514ed 0x18aa634c27f0fd5 0x17842ee4c6b8572 0x16942c74c6d87c6) (w 0x121e20f848698df 0x952315ca810c55 0xae41774c718dde 0x1dd613e877498e7)))) (q (q (q (w 0x31d61c6857914ed 0x96a63bcb010f05 0xcdc4a94a9d953a 0x117c4874c7983f2) (w 0x4cc296850a98f7 0xcbc63c833498fb 0x1284259850a98f3 0x138c49d49f593ea)) (q (w 0x7ec1018a769277 0xc8407a80d5007a 0x45c01f811b063e 0x1c0437d86bf133e) (w 0x12cc25040d585e2 0x31fe0dd88ec81eb 0x311a1dbc3b70e09 0x311a382c3a10932))) (q (q (w 0x2f3e1cb8529179e 0x275a5aac44516a9 0x204c0c08679020e 0x2a5442a49d78a8a) (w 0x1f4c58d816f01ce 0x275c3f880a308e2 0x275e2a28b1b0076 0x2cc405181f70c35)) (q (w 0x9ec13e8c5b0fe2 0x151458d89d704da 0xdc0738b0883ef 0x2c6c0b8816f0882) (w 0x316e0578a4493af 0x1fc4074827b18f1 0x2bc05189b702da 0x19e45c18131010a))))) (q (q (q (q (w 0x7f4043895298f3 0x1cc4353868d068a 0x18941e584cf0766 0x1af433086630236) (w 0x1c5438c89e11256 0x27541bc82bb0566 0x41c181867904f6 0x2ec452b42bb89c6)) (q (w 0x11c461183458aca 0x133e01d83b38146 0xaec5938c791061 0x3f41788b2d0572) (w 0x230c42988dd0a92 0x194c47381b30372 0x9ec1bc8715139e 0x272c58d84cf0fe2))) (q (q (w 0x6ec59483030cf2 0x20c215dc54503ee 0x282c0968b2714da 0x5b405789b7023a) (w 0x2c6c2a482bb02e2 0x2ca4181865311ce 0x7de2a281f70376 0x1fc40fb81811025)) (q (w 0x15144e58b1b099e 0x7dc5b888b283ef 0x2c2215dc5451392 0x19e64e58009001e) (w 0x52c4a9c0af02dd 0x1ebc59449d590aa 0x35415c88e70ca6 0x19e41528b31060e)))) (q (q (q (w 0x2c9c4d4835909aa 0x230c42988dd0076 0x2cb40ba8241066e 0x2c6c26787f11062) (w 0x2cb4083834f1396 0x22cc1bf83830576 0x7de2a289c903ee 0xec3b386cb135d)) (q (w 0x11a42fc8b228577 0xc5c15d856308de 0x272c01d89a91632 0xae406a42bb9636) (w 0xd3c4188b2702ea 0x12ec338899b066e 0xec234855d0972 0x214c46e8b1b1396))) (q (q (w 0x2c9a33cc4d51186 0x19bc19b834f01aa 0x9640d885a30ba2 0xbc432186ff1376) (w 0x230c42988dd097e 0x3560ba81070a8a 0xae4566813d164d 0xf441ee843d01aa)) (q (w 0x26bc04289b71062 0x158c4eb8c5b0a6e 0x2ca432988e70cf2 0x204598827f0f5e) (w 0xc4c26a81071862 0x26a45968b19062e 0x272426787f10576 0x2c6c4e585490076))))))) (q (q (q (q (q (q (w 0x3560fb82f70a8a 0x5c20fbc3d3077d 0xc4e05482bb9516 0x5ba06acb1b01aa) (w 0x297c1914317825e 0x168c18383371652 0x135425d87dd02ce 0x275404085310ac2)) (q (w 0x86c10a85d7164e 0x9a44e38a4b03f2 0x272401a803704d6 0x47459682bb10aa) (w 0x2cac0b8816f01ce 0x11c42a480d5136a 0x272c2a2846908c6 0x2c6c01d846f1662))) (q (q (w 0x2d6c01b8854897f 0x5bc07384bf0882 0x15242a289b502e2 0x29da06acb1b01aa) (w 0x177a038c07100ee 0x10ca03bc5db0836 0x115430544bf8756 0x19e6375825a899f)) (q (w 0x223a375c1bb13cd 0x4c40b647af98fe 0x230e22884308fbb 0x235c48383ab0869) (w 0x26d63418b689337 0x19ea4dbc1450661 0x1a5437047b18f62 0xa5c46049c98416)))) (q (q (q (w 0x2439349cb8ffe 0x224eac903001a 0x212a4ebc2910516 0x279e453800d0012) (w 0x226252fc0ad02e1 0x29b622284550c32 0x240ca819304c9 0x1945ec4acd801a)) (q (w 0x279a584c26704ca 0x143c33949e7801e 0x2ca60a08330964f 0x1942566c00f1599) (w 0x2cae339866f097a 0x24006800f109d 0x2b44274b2d9172 0x29c05681a09663))) (q (q (w 0x2cc60538b3096d3 0x742498c9310cc1 0x7460b88ab10166 0x2f6609e8141109d) (w 0x194c63cc3ab1175 0x320616e832c98ff 0x320e0f681e704c9 0x127a642c353178d)) (q (w 0x2ba43284c878966 0x2fee5fd866c95d3 0xcc2644c5f71899 0x3202645c21115de) (w 0x79c1314c8185ae 0x117c46b4c8d83da 0x13a44004c8f88a6 0x324e589861a9923))))) (q (q (q (q (w 0x32560c1845f1265 0x325e45185151055 0x10264cc5ed0c2d 0xf9c21740418206) (w 0x32761f384309937 0x323464fc06b044d 0x29c0084c8d82de 0xcd2650c0ad0142)) (q (w 0x314c0b94ca398a6 0x5bc0338330994b 0x312c1974ca78282 0x24bc1fc4c4b82de) (w 0x32a62b48894925f 0x32406784230105 0x312e6538c4a9957 0x2cd2653c1750fd1))) (q (q (w 0x17e2656c3e907ca 0x19bc10d8caf884a 0xb846408cb18ce2 0x32d6629816c9967) (w 0x159265bc21b180d 0x31fc4604cb989aa 0x32ee10d85de98ff 0x168a65ec0350d65)) (q (w 0xdfa65fc6530ade 0x13ba660c6711486 0x29f45274cc39646 0x115445f4cc58016) (w 0xf3412e8380998f 0x32bc3384cc9869e 0x332e1708caf8cde 0xdfa666c4451971)))) (q (q (q (w 0x321a659c3491966 0x9a2643c6410a02 0x71c04e4ccf839a 0x11dc23e83a099a3) (w 0xbc01a826888ef 0x301625e8c0499a7 0x89a66ac4510ab1 0x320c66bc26900ce)) (q (w 0x33660f681e70346 0x10ba66dc5a70c0d 0x2d3266ec4cb13d6 0xd3c1be4cdf86aa) (w 0x17b45e88ad699c3 0x19bc602867297a3 0x151c1f382e2980b 0x338e589855e85c7))) (q (q (w 0x13f2672c5ed0cdd 0x11fc1d04ce787ce 0x33ae09d850899d3 0x16f2676c3610ce1) (w 0x8142e54cef87ba 0x2d762718b5c99e3 0x33ce3cd83630ced 0x61434383011755)) (q (w 0x15a44a587da99eb 0x33de271880a9297 0x33e605980a10909 0x201267dc3d90b79) (w 0x13744af4cfd89c6 0xe5c1cd848492bf 0x331e30c8cc699ff 0x340609f81430325)))))) (q (q (q (q (q (w 0x23bc681c4df1039 0x208426f88f29a0b 0x342603382649a0f 0xe6c29785f90ced) (w 0x342668482689a17 0x34360f881eb04d1 0x343e1ca84031239 0xcbc198821918a5)) (q (w 0x1b8e37187369a23 0x1e8428787930c11 0x1cde22889371712 0x1e4e152829f04bd) (w 0x344e44c84511115 0x97a031c0630105 0x260a68ac29d0546 0x11dc1564d178a4e))) (q (q (w 0x193c1d04d199626 0x18e612286389a37 0x2d9a612c0391849 0x3c3df4b678c96) (w 0xfe62a283f88f7f 0x1cea644c1ab1911 0x151c3a6473b8a8e 0x1ab61eb86ac8e9b)) (q (w 0x335263ac19118e9 0x12dc52b4cd58d06 0x27260c689c894af 0x32ca5e7c39f179d) (w 0x6ac6794cb38352 0x331609f8cc499e7 0x2dea4a7c67d129d 0x1a0c5c44b7b872a)))) (q (q (q (w 0x17a62a285e89713 0x1f92633c18b18cd 0x152466e47e58af6 0x2e2e3438b8a99bb) (w 0x2c92088c1110225 0x1a0459f41138cfa 0x2cfe3408bd4964b 0xe3a5abc68116ad)) (q (w 0x150c39b438f8a7e 0x2f562a08bd68e6f 0x230a22bc54508ad 0x150c66a48c38a86) (w 0x31360d58c4c97af 0x1dd262bc00b18ad 0x150c5c447758d0a 0x1f7e2a387de9713))) (q (q (w 0x292a53cc39514f1 0x15245f14cd58166 0x24b6342892c97c7 0x1cda115c67d0455) (w 0xcf449347378d06 0x347e11f85f89a3b 0xeac229808f0865 0xb841be45418a82)) (q (w 0x1b428184029a43 0x279e45389e69a47 0xdfa692c52516f1 0x21455547658eca) (w 0x34a628785089a4f 0x2eea695c5690b1d 0xa646214bbb800a 0x114c4174c43852e))))) (q (q (q (q (w 0x8fc1134d2d8fc6 0x1642697c2651a12 0x161430b4d318756 0x343c1df4d338b06) (w 0x34de037868a9a6b 0x2c2269cc1791059 0x29c18b4d3b80d6 0x176403782209a7b)) (q (w 0x2340604d3f8bb6 0xede05783b68183 0x23326a0c3f7152d 0x5c26a1c7f308aa) (w 0x2c454a4d458142 0x35261fb891c9a8f 0x31626a5c5a71209 0x275c0068d4d801e))) (q (q (w 0x1a2a6a7c28b0522 0x236a6a8c00507f6 0x13fa6a9c8f307f2 0xf9c2e74d5587ce) (w 0x9a42bb84409aaf 0x356e073832e9ab3 0x19ca6aec85d065d 0x2ba46054d5f8bee)) (q (w 0x3c0cc4c0b8bee 0x35862c08009001a 0x23626b1c00f0325 0x1c426b2c7ff08aa) (w 0x310c44547118d92 0x359e2b48b609887 0x142a6b4c5a70cbd 0x6a46654d6b8276)))) (q (q (w 0x35b627183f89997 0x32bc59580bd0ca1 0x2f41228b2a817b 0x34a62448d289adf) (w 0xc1c27181071271 0x35c615c82f09273 0x20426b9c5250075 0x2cc6ac4d758a92)) (q (w 0x3400788049ab3 0x35de40c80091032 0x3c00680090e5d 0x240ca4d7991f6) (w 0x244284d7b801e 0x35f6468800f001a 0x35fe46981bb1115 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11677712430),(15,222108463186019),(18,130868802688602808906743815),(19,7674746351356946292876),(29,1835103),(31,84628054184646193696653329),(32,25577393810342749760629556947743772732714110763015),(34,134703127953589),(37,954875282531164297),(49,918845935957803149),(56,16616688715103144019930474951534026758),(57,673463561658729272781293338635),(59,129207784546474),(78,792729752825897095),(94,8929305124241470292140),(96,673463562802440916150167601159),(106,1785951),(120,1053958323832209555),(121,106115355795602),(122,133055739748498),(123,16616688732438838669006218255830958086),(124,381162111102365694651421744963710412275720),(125,990908476791406732),(136,673497714993779046120530518030),(137,15200986373594140049488),(140,79171347202081),(144,792348120785512050157540540448),(156,846779545692643467),(178,262474119589653374185372729350),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(219,1612345298024587305),(224,1261583),(225,10847144907794660253702),(226,10847144912192706764806),(231,95668787273862),(232,1035941725024346262),(233,126455112851590),(237,931039717589260245355782144072),(239,316946805790553200695861248032),(241,13023977838920633810992),(242,11879637135),(247,936858133631975564),(251,128108541304966),(255,2170465435547780508135207559380998),(259,134153036505261),(260,13355924648406880313355),(261,10994520702001000833034),(262,10994736874783114616842),(263,10994736881380184383498),(265,792729753295634571),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(277,61146779980865764650456421484267634754),(303,98967590600758),(324,846853145309238580850943754310),(349,1163403),(351,282280554095039643588122443794),(352,11289920815357093109778),(356,102266662445202),(357,133052988022930),(361,132506923507913),(369,4722848418062922276878),(370,8965964399367460831366),(373,1630361895557636173),(393,1695883),(395,10537255051),(418,8412728729037709107342),(439,247616118703174372530829410332),(450,125359426830536),(452,2028466290842674116885172300431366),(455,1427404240209083502869363181046290787284041760),(456,1950157048700657686),(457,14794739153262386675778),(473,125359426756753),(475,132505044328583),(482,1099010266179010769),(486,106115422830746),(490,18136064262251954405949466),(496,1049453074198962316),(503,12175328513094859710474),(504,936862535436583047),(505,8670996651920655474888),(508,1540294300586934294),(515,8892366596800853442760),(522,124523344331401877609070604),(539,132506252435663),(540,986391685037965469),(555,1540294300586934342),(560,4722875446258695864376),(564,1026944424327389391),(566,1026937277300465809),(571,1026944424327389329),(579,8855446083207178027152),(582,132506990485703),(585,1067481768373346442),(587,12470512453668838203410),(607,12322888963682015502350),(609,123151745212439),(611,1261591),(612,1085491220020134095),(615,111225898279992691517685777),(629,15034163405),(630,1835225),(632,62476312232602078158415057810591645762),(655,132506990739537),(657,1090000317541212365),(666,1026944424931295389),(672,12322888965331215573009),(693,194620672491619),(694,194621209395299),(695,16242262243),(697,15705358563),(698,16242229475),(699,15637995687),(715,1049465718582927530),(716,1062970472500002995),(724,1228939),(725,8929066403223441719442),(729,132506990485680),(733,128108541313192),(734,131957033337000),(756,3394610782213591580694),(757,1639371844329504812),(764,1080994218401956012),(766,1562782060006162458),(769,1396146674501730329),(784,1089973925570625682),(785,1396146124410265622),(789,1878064824006098994),(796,130307833077937),(797,576517933217022008),(804,1675403390463148084),(808,134706416484532),(813,111225898279984445247660080),(828,4722789847075960176654),(829,28992077918),(836,14351864145614343323654),(837,1035941727305842822),(838,14499438098204019736582),(839,125359426765000),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,82469412519982),(846,1058466323049865370),(847,121510733373582),(848,106115422896298),(849,3547451),(850,8633918497494601515146),(851,14499591230488700059682),(853,3252489),(854,1085487371528036553),(857,1058448728514674830),(858,3547409),(859,3252501),(860,3186967),(862,3449113),(863,3514649),(864,3547417),(865,3416349),(866,3547421),(868,14794739135668052885538),(869,70730204205267426326708425),(870,3187043),(871,3187015),(872,120960977100942),(873,3186983),(875,15200693613226860347424),(877,15101288656),(878,2028384577127457100133599765872650),(881,2711851),(882,8006823787225169404044),(885,38689426680315922522431502),(887,3547439),(888,1089992070801293514),(889,1396151622304153638),(891,11326598117525976858630),(892,134155184119995),(894,1080959577744744497),(897,3547447),(898,8966144560948097646746),(899,4722789854223926706202),(903,1693417238075727897),(904,11695686131284848214050),(905,1035908187906162790),(909,316946806048744554688024018976),(911,3547457),(912,14647165200672710262850),(913,2028448958170856148560897942634506),(914,14942313105852063088706),(915,1089951383434608754),(916,1080944184179867760),(917,702641815480746012),(918,15052993570294320398402),(919,1053922586415644778),(921,8670987639222433071242),(922,284754017687061764280986845206),(923,6936484731804904448048),(924,123709823819987),(925,12322906983029065515087),(928,123708816728209),(929,1085492869623152852),(931,1950089428668301334),(932,3187027),(934,12618090917005437370447),(935,1562779860714438678),(937,62266099870727869073277062),(939,129758143275051),(941,133605428265141),(942,15101239507),(943,284754017687061764280986845209),(945,3514715),(946,129755325628597),(947,125359158403281),(948,8633945524590796488878),(949,114363101438023),(953,133057081999565),(954,96718234826095207838384153),(955,133606502006965),(957,1163291),(960,72846451646456524242059469),(962,3449191),(963,132506923573449),(967,1080943079768596527),(968,3039595),(969,1085473625149415478),(972,129207784661197),(973,125359158263965),(975,2842959),(977,70730278001249820706291850),(978,1099011915446370482),(979,4722789871818260496410),(980,2974031),(981,8634058125577939419334),(982,11142315338119445266446),(983,1035951066040360999),(984,4722789854223926706218),(991,1026919683100868776),(993,102266997989522),(994,108211921663782136115421254),(998,15101198429),(999,96718788228419618752167965),(1000,23287824478),(1001,13892763793),(1002,8670983144970466771151),(1003,27918336094),(1004,4722789854223926640666),(1005,28455207006),(1006,12550643862),(1007,4722848418613416312911),(1010,259998541189180248672323338274),(1011,7674741852705658118286),(1026,80273610948632),(1042,1261714),(1043,104575551798932480008347677),(1056,113809184702497),(1057,134706416525492),(1059,80273610948662),(1061,837749804301860922),(1063,864771402066083904),(1064,927821796849270862),(1066,981864992377716826),(1068,1396207697464320022),(1070,1053937981860438171),(1072,73148646153823889913397452),(1074,21542994014),(1076,316946806196318507277968867360),(1078,86322065752118),(1080,35737752051729),(1081,729142),(1082,53329938096145),(1084,1058448728716075162),(1085,1094478076094660755),(1086,35737752051741),(1087,869290946491195534),(1121,12322934001327489499150),(1160,8264925050529462878257),(1161,1639370194860736556),(1162,864786795631353905),(1163,132504104698001),(1164,196819561537571),(1165,73148424815413553761296596),(1166,113813011112078),(1167,3383655),(1168,16926990841658739207225358),(1169,1035951067181686880),(1170,126458870415449),(1171,4722789856972772868128),(1172,131956428636249),(1173,3449209),(1174,34155954829744963448070176),(1175,2596433184796368979650289248501782),(1176,316947712484917913868309037088),(1177,279805582297442751477300068377),(1178,1693417239149863000),(1179,27717009502),(1180,576517930599366681),(1181,1693423836420644889),(1182,576524530286788664),(1183,23690477662),(1184,4722803383716452892704),(1185,38689463614354610006196262),(1186,3383611),(1187,8855473062466563088465),(1188,3481959),(1189,38689869460746878073749542),(1190,579421832554398342737652990090),(1191,522479686094930008),(1192,1855553423006302264),(1193,13892796551),(1194,1058448728715903115),(1195,129757137445021),(1196,316946806196426614562297086022),(1197,24764219486),(1198,11142297321521979711530),(1199,1835097),(1200,8855419025868775497821),(1201,10537296014),(1202,28723642462),(1203,4722803383716720934937),(1204,8855139778499468304443),(1205,10134642830),(1206,1204366),(1207,117269494144196338226946082),(1208,11142315338119512449038),(1209,1094477525801844870),(1210,129204361674891),(1211,16375980203),(1212,1445688469694529562),(1213,995401077208334400),(1214,132506923630800),(1215,7490080713748104462364),(1216,990898031430942860),(1217,1026944424864342170),(1218,132506923581642),(1219,132506252411087),(1220,13892968602),(1221,78620316319790),(1222,3514721),(1223,2892097),(1224,3481935),(1225,132506252411081),(1226,3514703),(1227,2744623),(1228,3449143),(1229,827016490278240978391689412622),(1230,2842939),(1231,3416379),(1232,1008886590141939808),(1233,837755852756664378),(1234,2028448957264014187371642338213922),(1235,1026944424931451080),(1236,125359426830543),(1237,28186771550),(1238,16617195854583186365518827885976281094),(1239,125359426871496),(1240,14765531309),(1241,69823878784447326914666650),(1242,13577312604388730871887),(1243,120409141239978),(1244,125359426855066),(1245,3481903),(1246,1612416766616289350),(1247,1058469622188753101),(1248,114363102478511),(1249,1396217593001721878),(1250,120410617782426),(1251,113813011087535),(1252,163425616307353245215308726278),(1253,8929021365024385925136),(1254,122105197422654854925770786),(1255,3383607),(1256,1085481323207401670),(1257,7121204400513036157064),(1258,8929034874177625145458),(1259,8412584591307564245127),(1260,2810167),(1261,1876188),(1262,1013430327245963474),(1263,3449175),(1264,3383639),(1265,3088727),(1266,120410617757883),(1267,837768498281513018),(1268,1544761063621574670),(1269,2810191),(1270,106115489980589),(1271,12953444525),(1272,125359158419656),(1273,15033114678),(1274,73148092670419289255329931),(1275,123158187999289),(1276,113811198787734),(1277,13892796555),(1278,14315123807345938333762),(1279,1876156),(1280,11745312907),(1281,106115422896282),(1282,240188780772721979183956623392),(1283,120409073827982),(1284,8892393619499203035336),(1285,102814740168794),(1286,1058448728581857446),(1287,96217603424395),(1288,102816082477195),(1289,1062978718233223343),(1290,2580791),(1291,18136064257745605194104854),(1292,14698070163),(1293,1013431426219900982),(1294,3416411),(1295,2842967),(1296,1896072624640409638),(1297,1085491220087185486),(1298,15033958529),(1299,15033442358),(1300,132504104698029),(1301,16174817453),(1302,990912328639307915),(1303,8486340029205837258813),(1304,8929061886975671803965),(1305,1089990969476669504),(1306,1612350795918393382),(1307,851283146058317978),(1308,126458870636646),(1309,8892393619499202773160),(1310,16107962497),(1311,132505715417264),(1312,3481969),(1313,16443211961),(1314,1040445877024571527),(1315,96718788228417968880746513),(1316,3449203),(1317,70730204160225930346872970),(1318,3039553),(1319,8634062630277010899082),(1320,1035942277397692616),(1321,770200208474726534),(1322,1035947767102824487),(1323,8412710712440176369806),(1324,12550586515),(1325,10537320595),(1326,102816485294234),(1327,11745280135),(1328,113256207949902),(1329,1085497268072218825),(1330,113812742193233),(1331,8929287095548503801968),(1332,102816753819802),(1333,1163287),(1334,8707655880860848537617),(1335,1103507267595632840),(1336,7084401006900703273116),(1337,106115221594269),(1338,12416614577),(1339,2028404384168011861222355525255174),(1340,73148904475794366233428169),(1341,837748151007264784),(1342,14161232019),(1343,12013748371),(1344,3416435),(1345,1884275),(1346,123151745228855),(1347,15033172025),(1348,1053947873034969143),(1349,1237131),(1350,14698127502),(1351,2941243),(1352,1396146123604959254),(1353,14698004619),(1354,936862532081139847),(1355,8633913992245169733770),(1356,11208343687),(1357,2973999),(1358,18136064235225958058344462),(1359,1035924132972388494),(1360,1085463728873414798),(1361,120960977617083),(1362,1085492868750647503),(1363,1044962122311188519),(1364,11142297321521912561678),(1365,10335928343),(1366,13355827335),(1367,13208332681418425950255),(1368,13892763783),(1369,31435871654542306642804758),(1370,129207784136843),(1371,1058466322848465038),(1372,72846488503903778604712080),(1373,129207784038539),(1374,14698537099),(1375,1693423836420571161),(1376,3039535),(1377,11806492703664235741216),(1378,111225898279992692725637137),(1379,13872528066311206142008),(1380,8634112159971199967296),(1381,132506923581610),(1382,8412526042313250930856),(1383,1062974869808316573),(1384,113254932619319),(1385,14764908605),(1386,106115489996969),(1387,134156593750236),(1388,1400971),(1389,1026941125658230984),(1390,4722789852024635015190),(1391,120409074057386),(1392,129207381631133),(1393,12617424989),(1394,3481963),(1395,129757473317052),(1396,1103514965451964596),(1397,15839494325),(1398,106389641527148872540094481),(1399,103915594293390),(1400,1914089222441615402),(1401,96218677321870),(1402,262466865186225991416331452422),(1403,8633913992245169840270),(1404,1466515),(1405,11585073225236054728730),(1406,13355929156954310008879),(1407,32644945066126123295170586),(1408,3416427),(1409,2974007),(1410,15839232117),(1411,133605361361098),(1412,792729753094414482),(1413,12953493680),(1414,1080970025589129360),(1415,15200693639618629337136),(1416,12953551028),(1417,1085492869623087313),(1418,10335953035),(1419,15101264077),(1420,1843405),(1421,14631419999),(1422,10403078286),(1423,15101296841),(1424,15101288649),(1425,15839469781),(1426,72846488431781304051630112),(1427,15839232093),(1428,103366643761291),(1429,133056746193076),(1430,864790096045736000),(1431,1035858154019414040),(1432,864787345521631296),(1433,14161207430),(1434,247615513981974117185715519494),(1435,129207314784410),(1436,1058466322915647686),(1437,134155519877308),(1438,133056142303399),(1439,12655457274865648074784),(1440,4722803383716721393696),(1441,7084346957107501006992),(1442,644068078464188462),(1443,8892389116999087431892),(1444,8634067138824709456076),(1445,120409141239986),(1446,986391685037899933),(1447,1085497268139204777),(1448,1058449279075868826),(1449,932356186829086859),(1450,132502963167313),(1451,931027632500442577691488813081),(1452,134702725243050),(1453,114363102093451),(1454,4722888952108970074137),(1455,1035924132972314758),(1456,1612350795918622790),(1457,1544765462205054998),(1458,134155184021683),(1459,133606502260949),(1460,99517547561103),(1461,871548476862227118711013711904),(1462,896312544523829383),(1463,1099008066753142984),(1464,12953518237),(1465,114363102445713),(1466,111225898279994891749154864),(1467,4722789853673566847002),(1468,120960977551507),(1469,1035948324778795213),(1470,113809789468811),(1471,515044718053547159299254501514),(1472,1099010266179010764),(1473,12550643854),(1474,3514711),(1475,576512433041326105),(1476,508960090381549647),(1477,3579091739248066830361),(1478,114363102478471),(1479,10066550799),(1480,13960339591),(1481,73753330487613782870368460),(1482,12953452601),(1483,128106058088617),(1484,132505111371945),(1485,289712427268365160154757873716),(1486,103366643826845),(1487,8707921672962785788108),(1488,869297544366366874),(1489,221207),(1490,132504104689837),(1491,133606502310101),(1492,106114483200145),(1493,4722789856972504432672),(1494,4722803383716721328160),(1495,14564303048),(1496,15101239504),(1497,120411087610010),(1498,106115422896285),(1499,114363102445743),(1500,542281213413427157804422217866),(1501,981886983818403975),(1502,129757137608891),(1503,990912328639324365),(1504,132506252443855),(1505,1099006967375610034),(1506,12953550905),(1507,1089974476467503274),(1508,8892389113699881304268),(1509,123709823852756),(1510,579425459663903088503338655944),(1511,120410818969754),(1512,132506923532469),(1513,106115489013809),(1514,1540284404378034201),(1515,12987016787981905813536),(1516,864793943195304000),(1517,2744641),(1518,1094478076094881962),(1519,2028466290842674116884622544617478),(1520,2271889873848535090615370251567138),(1521,34760602292582301121052751),(1522,16443449544),(1523,133056746455252),(1524,12953550897),(1525,132506990542953),(1526,1062978719844114637),(1527,13466573562360965169186),(1528,13208332681419164295238),(1529,111838699131638170830815282),(1530,1085495067505336465),(1531,102814740168758),(1532,133056746455257),(1533,16376365229),(1534,1666395641519816795),(1535,932341891634348177),(1536,130306826453197),(1537,12953452701),(1538,1062974870412394684),(1539,8670987648019868237962),(1540,8892398117600668303566),(1541,1090003613592748205),(1542,13097638680886774136866),(1543,13892796561),(1544,13892722715),(1545,990912328840200339),(1546,95668787273871),(1547,1035947225267167434),(1548,1058466323519676623),(1549,1089992070801252557),(1550,134156190711981),(1551,1103511116020621519),(1552,846849518089057878094476066888),(1553,123709823770769),(1554,13356040359),(1555,13355901074),(1556,8265136760399987286172),(1557,93696068076206599713513494),(1558,128108541042822),(1559,1094495119531794579),(1560,1085496718115152076),(1561,13893157003),(1562,103916332540050),(1563,1085497268072095913),(1564,1094477525197996179),(1565,1040428282691272873),(1566,103366643761299),(1567,1085497266528559277),(1568,66498447057536491931697290),(1569,7600927850414941544502),(1570,96218677100583),(1571,1026941125658214554),(1572,16376496189),(1573,103366643630231),(1574,1085497268004839597),(1575,1950085030084952078),(1576,8265082710607321956496),(1577,98416425255046),(1578,8412701699742960402574),(1579,1089973925906169995),(1580,788210208669253766),(1581,127007553347719),(1582,96718788228419618215272465),(1583,72542670466864250772357264),(1584,1364650067902414890),(1585,69518621698681120282239015),(1586,931000431041951677455128068152),(1587,2089335797133173826439968242941962),(1588,6862837375892594237487),(1589,13651113095329265180727),(1590,129204025663563),(1591,1612416766616289318),(1592,1950085030084952102),(1593,11437499272096421175334),(1594,29922832695026112912244742),(1595,2974055),(1596,1035933472713662528),(1597,8929305058264664907793),(1598,14698496157),(1599,864753805920100416),(1600,102816753819818),(1601,101716571013289),(1602,1089973926241869994),(1603,73753441132047226266411154),(1604,132506587619501),(1605,842269349196808334),(1606,70729023469513376548593806),(1607,1080977166776803345),(1608,85768417255452),(1609,8892375604000980631728),(1610,34155954870293303012827153),(1611,8264979100320718872634),(1612,132506923630768),(1613,100949253964441708053258310),(1614,100949253964441708053258254),(1615,1053944578930204827),(1616,96217066496016),(1617,6899847980176555196550),(1618,806229005225246854),(1619,648548035370131481),(1620,1035891143395270710),(1621,53199082445646305766228104),(1622,247615513981987629636415406086),(1623,1099010266178748588),(1624,73753330280427306270163115),(1625,1080970025991839919),(1626,98416626581638),(1627,71032730812578761746538634),(1628,15101198425),(1629,1058470170803527855),(1630,8670811983991209574535),(1631,1053969871657287846),(1632,14765531324),(1633,15839469768),(1634,128657558978707),(1635,584370569769661852843879432209),(1636,869297544165015695),(1637,1080992566047350965),(1638,15100223569),(1639,1040428282691043463),(1640,792729753027223687),(1641,96768768532615),(1642,8634058125027579388042),(1643,70729023428980979902275750),(1644,1053944579802652841),(1645,13577380161132188983344),(1646,3246996296128092782662),(1647,120409073991837),(1648,106115422945456),(1649,8892357587952868196564),(1650,134156593750204),(1651,104576031423286146071388186),(1652,8892357580805304320145),(1653,990912328639144093),(1654,134155184021661),(1655,131957033476264),(1656,13355929156955920621615),(1657,1099008064873668765),(1658,3579091724402445123609),(1659,12482977850),(1660,8855378519866314449039),(1661,131957033410728),(1662,80273610948697),(1663,1080981022584717456),(1664,120407731691654),(1665,128649974784089),(1666,128657893703769),(1667,133055940280409),(1668,96768768655499),(1669,73753330487613782400401580),(1670,128104850071694),(1671,8634058125027780444298),(1672,6936818041062713122950),(1673,1080977166776803382),(1674,869293696008462390),(1675,1026944424796725402),(1676,564568667813847565138505597096),(1677,1103507266723184821),(1678,38689094508320405579890717),(1679,1080994218401956011),(1680,1103488024195801264),(1681,1053963822531436699),(1682,123709756620947),(1683,10334953487),(1684,120406858768467),(1685,13208386729564038815782),(1686,7600761199081552486428),(1687,8744810635517526139046),(1688,1612345848116142118),(1689,16175112368),(1690,579425459663898580501503492230),(1691,8486434613047034208390),(1692,7084252339176946802713),(1693,792729752087707787),(1694,11745337483),(1695,8707921672960638042284),(1696,542280306608377477140784988298),(1697,8265069165717538734161),(1698,11745280145),(1699,936862533691826311),(1700,1058466322848489614),(1701,1053968764226060393),(1702,564555066033151200969620537478),(1703,8412584591307564245134),(1704,1058472370161959051),(1705,103372086810108639601950742),(1706,104576031423285595711594522),(1707,13355924648408021327914),(1708,1049453076279591087),(1709,846779546229465235),(1710,70729097265498520043225259),(1711,132505916637357),(1712,124806650757288),(1713,68915413320611904489603206),(1714,8929151952371149840465),(1715,13208386732862775025734),(1716,13872528067961144795192),(1717,990912328102273181),(1718,1540294300586418198),(1719,8929305124241470292145),(1720,11437499272096421175318),(1721,14832853087),(1722,13825204248),(1723,98967590600728),(1724,1053941280395296874),(1725,8412526040113959207050),(1726,927840490828922958),(1727,1035941169227751463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543850,get4 s2543850 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543850 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31861028c6112e1 0x15a467887910c51 0x2b0412a47918572 0xf9c46d4ac18c52) (w 0x2c0c1774d81919a 0xae42b481bb19e2 0x360e1a7866e9607 0x9926c2cd331599)) (q (w 0x23626c3c1b103f2 0x6ec5594d89811e 0x221410288969567 0x2eb633f8bac9b17) (w 0x23cc410867f12cd 0x145442a49678076 0x246c6c72b1342 0x26826c7c00d001e))) (q (q (w 0x3646006800f0012 0x1fcc41981751029 0x5f40bc87e09b27 0x58c03080809b2b) (w 0x19fc4a04d9782ce 0xc411382669b33 0x32744454d9b800a 0x340084c9d912e)) (q (w 0x36464758d908023 0x3400780090e25 0x3c4ea48f791ee 0x3676183882093ab) (w 0x265e12b89970861 0x367e2f083e30b99 0x186a638cc710cf5 0x2b41354da188e6)))) (q (q (q (w 0x3696017816c9b47 0xbd26d3c27d06ed 0x123c6354da9856e 0x36ae552897c98d7) (w 0x10c41d583e71209 0x245445f4dad8866 0x6ec482478f8f1e 0x9644b88897122b)) (q (w 0x2eae1818baa9b5f 0x2a826d8c2970701 0xa741c04aa18142 0x36d61e885649b67) (w 0x1dc22fec5fd09f9 0x71c1344db78d7a 0x312e625816c9b73 0x139c5b54dbb8262))) (q (q (w 0x95c00e81c496d7 0x2845c141c584aa 0x8601081c29b7b 0x36fe18282fd0d31) (w 0x71634886d30389 0x5ba04fc09f1489 0x2b942e54dc18142 0x37161fb8b789b87)) (q (w 0x2c526e3cdbf0e59 0xfdc5c64dc9825e 0x37361a68dba9b97 0x13ba6e7c4710ac9) (w 0x14c423b4dd18962 0x33526e9c5650ac2 0x9ac5af80050072 0x1c603880be9bab))))) (q (q (q (q (w 0x43a05fc26d19a5 0x118c5bd4dd781ce 0xec4af8d9896f7 0x25b415d814a9bb3) (w 0x3b40b642bb82de 0xb6457c82c89bb7 0x2be62db8c9885b3 0x27c26eec5e1164d)) (q (w 0x1b4c3484ddf8b66 0x37865e585608da7 0x19c26f1c4bb02cd 0x15842b184770972) (w 0x379e15c87069bcb 0x37a60738a8b0295 0x251638a894515f5 0x10fa1a0c3410d21))) (q (q (w 0x19c2243c91d090e 0x326466c491d85c2 0x37b61c18deb83ea 0x31526b4c67d1ad1) (w 0x1ccc55dc1431576 0x10941d04c5587ee 0x33c26f7c619147e 0xf8430e4df1835e)) (q (w 0x2fce3218bf287c3 0x80c0dc81b301ed 0x8143d84df383f6 0xe0c07e89c28f63) (w 0x954042826d02e2 0xbdc5b849c39552 0x37d632586709553 0x158a6fbc5ed0c31)))) (q (q (q (w 0x12dc6f74df98902 0x19040778c869bdf 0x8e412285dc990f 0x11e623c8ce89bf7) (w 0x19ba674c205063d 0xa546f54dfd85ba 0x37f61708dfc9bd7 0x298a6ffc5690c59)) (q (w 0x12b4324447f88fe 0x17aa256c65f0cc6 0x11fc56745eb97de 0x17b42f88484959f) (w 0x38062dc83a097df 0xb0257ec3e715f9 0x86409c46f78dee 0x380e2db8da08273))) (q (q (w 0x6c412882690029 0x1bda128c26d010a 0x333a06fc18f01be 0x1c441a346f78162) (w 0x1c461d58aae868f 0x1ff2667c0b104d5 0x323e64787ef08a2 0x99a702c4531195)) (q (w 0xc3c4044e07851a 0xc1c4064e098606 0x9f44934e0b8606 0x35ee0068d7a9c1b) (w 0xcb21f9c3f30bb1 0x240c4ea4d5d9aba 0x357e1a98d5e93ab 0xdd413d83030fd1)))))) (q (q (q (q (q (w 0x17542494e0f86ee 0x9f45ba449380de 0x22c404787ec96eb 0x11440f18bd69c23) (w 0x147428d872c83c7 0x13e407086889c27 0x24c048842b09fa 0x15fc2bd865c81c3)) (q (w 0x385e0fc825a9c2b 0x23fa70cc5ed0ce5 0x3c0084e1b9a66 0xb6c3df40118012) (w 0x1a0413e8baa9c3b 0x380e1538e029c3f 0x34c2706c6851c19 0x13743314d318376))) (q (q (w 0x164a710c6870606 0xb141974e238756 0x389e3b381609c4b 0x97a714c3031115) (w 0x3c3954e2b8606 0x279a716c00d0012 0x1ca2717c36306c2 0x38c60068009001e)) (q (w 0x38ce15c848f0c59 0x38d6343817f1a39 0x218c47e88c71349 0x29e63268a78934b) (w 0x38de094812b0d29 0x35ea71cc5151059 0x38f60f88e3b8472 0x302a71fc1bb1a55)))) (q (q (q (w 0xd646b04e4186ba 0x39161528e4386ba 0x391e0d48359195d 0x392645682051215) (w 0x392e0d281a90559 0x22b254ec2051539 0x9fc3f74c6998d2 0x161469f4e4d91ae)) (q (w 0x207c0c288be9c9f 0x3400488549ca3 0x17b461b4e53801e 0x38c647f8e309cab) (w 0x250272bc3ab120d 0x237c7294e5988a2 0x114c27487e09ca7 0x396e2ab855914c2))) (q (q (w 0x4272ecd7b0d41 0x60c3f140118fee 0x38b26cacd951002 0x36ca72fcd7702f2) (w 0x13a44054db386ba 0xa741548e309cc3 0x298422889289cc7 0x24fc2a585570ab2)) (q (w 0x20440bc882e927f 0x207c0bc883c94c3 0x29865308b891ccb 0x20da733c1310661) (w 0x397e72f8d7702f2 0x1fbc46b8c9511a5 0x12bc2784c959022 0x253c22d840f1256))))) (q (q (q (q (w 0x36645a089ab0b4e 0x39060d48e4089e3 0x1ffa734c5ed1a7d 0x358a735c8d908a6) (w 0x32ba6b1c00d0012 0xd7460e4207840e 0xd742f98ae9183b 0x39be64b88a09cdb)) (q (w 0x133e13f895b099d 0x177a4adc5a71589 0x20dc7164ac5832a 0x39c609789fa9c5b) (w 0x2a4a110cad90441 0x29845a04a93812e 0x3341ed804c95b3 0xd6c514404d8192))) (q (q (w 0xf6e6c487fe819b 0x1e3a514c4191a45 0xa8c731478f849a 0x36261aa8e2e9a47) (w 0x332a25fc549097d 0x151c64d4ccb85ba 0x38be0d48e6c9937 0x356a3c0c39d0f01)) (q (w 0x150c5b54d5b81d2 0x2dae33e8cda8a87 0x28ea4adc67d12b5 0x14bc5c94a3b9a66) (w 0x302e0d48c0a9727 0x37ca36ec18d0db9 0x15f42f54cdb831e 0x36ae2c38daa8bd7)))) (q (q (q (w 0x3da2a2c5451b59 0x14fc49740f7831e 0x24be0d18c8c8a7f 0x150a070c54701c1) (w 0x151c67345438cfe 0x2e4e3258b928a8f 0x2dd20f1c68303c5 0x1a045d54b758d0a)) (q (w 0x32366998dee9757 0x27d2673c4530861 0xe6c3d149f580d2 0x1e8e52784a10966) (w 0x35ea6d6c0c30701 0x1efc72e4def847e 0x19c43b98d1a9be7 0x202a72ec1ad13e2))) (q (q (w 0x25c2731c7eb0306 0x8920e0c11d0382 0x256c4724e6d8472 0x27d24adc8e10fe2) (w 0x9fc3fd49f58016 0x13ba739c2051c92 0x121473ac5651762 0x19405a4e779632)) (q (w 0x14c46f185609cf3 0x2d361a68b4c8a63 0x13441fc83ab11c1 0x5c473c816c9bc7) (w 0x158442186709cf3 0x15943658e749cf7 0x39f622a84be8d97 0x9a365cb190d95))))))) (q (q (q (q (q (q (w 0x2072013c5650dca 0x124415f46e589c6 0x49c4704e7f859e 0x13744514e819072) (w 0x3a16271881a9d07 0x27b222ec45d0e49 0x244447849ed86b6 0x116622c845c9223)) (q (w 0x81a22ec6ef12e1 0x26bc3394e878ca2 0x335e66b82649d13 0x151a745c4dd1b21) (w 0x37742a34e8d824e 0x14dc1af8e7a9bbb 0xe0431c86729cf7 0x3a3e29b835f0ac6))) (q (q (w 0x24b2026c23d0099 0x60c3f6423d861e 0x2cc40c38ca09d23 0x22740c2880a9663) (w 0x26604c8d509d27 0x19d274ac4e91019 0xd546dd4e978bc2 0x4f4098872a9d33)) (q (w 0x50409e87289d37 0x3a7e18788209d3b 0x22ca748ce911019 0x14b42844e399c72) (w 0x22cc6aa88b09d43 0xeac46c4d55917a 0x21964328a469d47 0x3a960c781910c59)))) (q (q (q (w 0x24226ffc48f1bfd 0x3a8e1fc84d11d46 0x39a4565823b1815 0xe7420d8a089d4f) (w 0x3aa63d5843d072a 0x3aae1cd8465080d 0x48649b87150241 0x3ab6565823b1cd1)) (q (w 0x2d926efc66b1bbd 0x31e44584b6585b6 0x3abe034817298f3 0x1a2a702ce050fe1) (w 0x1f82758c06d00ca 0x355a759c187030a 0x17c45b74d578ad2 0x6ac72745f1872a))) (q (q (w 0x2cc62c4b6f8b02 0x353c109800c9c9f 0x9244218b3a8427 0x3ad62928bf90352) (w 0x1bc2609c13f1825 0x185275bc39b0836 0x2eba2c1c5830b0a 0xff42834baf872a)) (q (w 0x2efc5a44eb99692 0x3f417b8d70977f 0x118c5c984689d77 0x6ec3794ebd88de) (w 0x600080409d7f 0x222a020c17b0fc1 0xacc3794ec18a92 0x3b160bb88189d87))))) (q (q (q (q (w 0x3b1e1cd84991691 0x1f8a764c4e31021 0x2002765c1770302 0x60440f40418082) (w 0x39d401d4ecd8ffa 0x33c12180829d9f 0x152446c42438196 0x3b3c590803a9da3)) (q (w 0x79c1c14b2181aa 0x89c0d18c249d9f 0x8645af4ed3952e 0x25b408781709dab) (w 0x35ce6b980d49daf 0x2efc58f8dd10ac1 0x35cc06a8b210076 0x374601a85a2977f))) (q (q (w 0x2e0423484b90ac1 0x2efc231846f13b6 0x2efe590803b1ae6 0x3aba6b9c9a71d8d) (w 0x2bc0b94eaf9516 0x5961c681649d8f 0x174459d8c350c81 0x2e9c3258499160e)) (q (w 0x260c0a2813f09de 0x14944ed8b1f0ac2 0xe3601d8bbf1636 0x227c6b88a1515f5) (w 0xc1c2a48107066e 0x4740a284b91676 0x2c7c2b089830742 0x3b046ba8ed10a46)))) (q (q (q (w 0x2efc58d852513b6 0x15821c6c38d0076 0x14944ed84691832 0x2c845df838d01aa) (w 0x3b2c020403b8076 0x202c0bb882a8083 0xe3601d893681ab 0x1fba291ce0b110d)) (q (w 0x152646688b1030e 0x1f4249bc29b0fd9 0x5dc41847d18076 0x61440e4a159026) (w 0x264c29a4b07917a 0x20540c087f29637 0x6ec33c4b219d66 0x2e5c30b46798076))) (q (q (w 0x306623e8564977f 0x88261ac0e90f85 0x11444724d758476 0x1a044584eb39196) (w 0x3b2e34088b29d83 0x3b4633e8681117d 0xec2918add110d 0x3b6e1368d329db3)) (q (w 0x814093833d0bf9 0xec47788331b02 0x3b7e04b80ca9dbb 0x30a2770c5ed0b65) (w 0x5ec3f84c29872a 0x3b9613e83729dc7 0x3a465908e911169 0x242a773c67d11ad)))))) (q (q (q (q (q (w 0x19f44724ee98cfa 0x3bb633f88cc9dd7 0xa7c777c67f1b21 0x19fc4774ef1854a) (w 0xec00a82051de7 0x3bde33f88da9deb 0x1d3a77cc29f0c39 0x207c0dd8827060e)) (q (w 0xec483883d1132 0x3bee33e89068e9f 0x22fa76ecedd1169 0x38241bc496992d2) (w 0x3be62fb8ef89dfb 0x3bfe3fc81bb0fd1 0x3c0616282110f7d 0xcba172c13905c9))) (q (q (w 0x272780c3311e02 0x25cc352409d839a 0x3a4e74988a29e07 0xcb2782c2951b71) (w 0xb944b98135032a 0x8640ca41358272 0xdfc5868a748273 0x6ec44c42e58702)) (q (w 0xec4d54a75920e 0x2c3601d8baa9357 0x24fa5d5cec5106d 0x3254466493f8076) (w 0xe343b64c958076 0x1e9e01d87a69d8b 0x27fc2f68c051411 0x24c601d89309e0f)))) (q (q (q (w 0x156a265c03b0995 0xec2ab455b8076 0x13f601d84fc8aaf 0x13e227dc03b09f5) (w 0xec2ac44f98076 0x155601d85548ab3 0x134a268c03b09a1 0xec26644d38076)) (q (w 0x13fe01d84fe899b 0x10ca218c03b0861 0xec21744338076 0x10d601d8434885f) (w 0x28125a0c03b1681 0xec5764a058076 0x24ce01d893295db 0x2e1a56ec03b15b9))) (q (q (w 0xec49e4b878076 0x19ee01d867a927b 0x25923ebc03b0fad 0xec3ed49658076) (w 0x2d7601d8b5c8fb7 0xa225bbc03b16ed 0xec00a42898076 0x308601d8c20802b)) (q (w 0x25024cdc03b1335 0xec41349418076 0x252e01d894a904f 0x33d25c5c03b1715) (w 0xec68e4cf58076 0x253e01d894e9a3b 0x265a64ec03b1939 0xec38349978076))))) (q (q (q (q (w 0x17f601d85fc8e0f 0x2eb26ccc03b1b31 0xec3d84bad8076 0x249e01d89268f63) (w 0x1baa638c03b18e1 0xec12846eb8076 0x1f6601d87d884a3 0x38d272dc03b1cb5)) (q (w 0xec70f4e358076 0x383601d8e0c9c3f 0x13c26f3c03b1bcd 0xec23044f18076) (w 0x133e01d84ce88c3 0x339a6f1c03b1bc5 0xec31d4ce78076 0x2b6601d8ad88c77))) (q (q (w 0x3552432c03b10c9 0xec7514d558076 0x396601d8e589d47 0x4820efc03b03bd) (w 0x23459a403b8076 0x1cec21a844b0112 0x37a044c3ab07ce 0x106c5e6408d824a)) (q (w 0x37e237861914a2 0x2752090ca1d09f9 0x99c00a412583da 0x3c265c284d0979b) (w 0x2d8c2664f0b8f12 0x3c362c08b1296c7 0x41c0dd89e909a1 0x3c3e09385fc93d3)))) (q (q (q (w 0x74a3a3c7470eb1 0x1c42788c2670062 0x2382785c3ab1e16 0x8144cb4f13897e) (w 0x263c2ad4f1587ce 0x3c6664685649e2f 0x49278dc4e91041 0x61441041258472)) (q (w 0x7660ec82549e3b 0x291a61fc5f7187d 0x8144894f179e2e 0x7660ec81c49227) (w 0x66c17c833906e5 0x6e40fd82030d2a 0x1bbc12c82570366 0x25c39342f98e3e))) (q (q (w 0x3b142aa4f1f8136 0x3c82791c4451e43 0x2082790c67f09ba 0x3c966e487ff0306) (w 0x3c9e1af891d1621 0x3cae2878f2996e2 0x24240b380c7013d 0xe04588846105be)) (q (w 0x245c4878b7105ee 0x243c3418b8911b2 0x31e2a58d07122e 0xd5c0ab89d313a9) (w 0x3c8c065415786b6 0x31c48781590d06 0x341c7958157122e 0x3c7c393816f0052)))))))) (q (q (q (q (q (q (q (w 0x1ffc78e88c10a96 0x31e79288210306 0x5bc1af8dad02bd 0x1ffc06380e501ce) (w 0x3c7446088210306 0x20fc0bc8820818f 0xa8c4ea40c7818e 0x4b478f817082b3)) (q (w 0x1ffc41f816782da 0x31c410818302f2 0x29cc0ac8382818f 0xdec0af41599752) (w 0x57406840c38186 0x3940618c0282bb 0x30e0ac81691e3e 0x1334021848b01f1))) (q (q (w 0x2e1415b85b10b5e 0x259456e863b0d7e 0x138c48782cd0cfa 0x226c0ab89171622) (w 0x1c9c45780130052 0x2a344b68b8311ce 0x56417b80c302de 0x1aac35b816701fa)) (q (w 0xd9c0c48dc90d8e 0x2dc0a68821018e 0x30e29b85628053 0x353a07cc0c711e6) (w 0x43c6cb8cd306ae 0x11a44b681710976 0x27b43b380b308c6 0x31c47983d71cee)))) (q (q (q (w 0x240c07c85fb0052 0x18242f08b2282af 0x13bc33e838d0f42 0x9fc07c83d7088a) (w 0xa43ff81571106 0x12ec1af8d9681f3 0x33448187431632 0x31c47980f9121e)) (q (w 0xa9464640298052 0x23cc29b802881f3 0x1d5c12b4029818e 0x14dc47941578862) (w 0x23cc0148561018e 0x49c0464029818e 0x13341d68cad09fa 0x2e143b182d109a2))) (q (q (w 0x41c5c38965127a 0xf04473889b060e 0x135428789af0a4a 0x240448185650ac6) (w 0x31c47988671192 0x236014883f1042 0xfa428c85e70829 0x1b241c9849700ea)) (q (w 0xeb407187490d12 0x134426687b70f72 0x16c42d782d10c92 0xe3431d893d170a) (w 0xc1c0838b8712ca 0x14bc2b084d51136 0x23422284770946 0x219c46489011206))))) (q (q (q (q (w 0x5d43ff80c711e6 0x23644108029107e 0x23cc481867d0766 0x20fc0ba87ff018e) (w 0x187203ac8210052 0x91c013408d8cd6 0x2c2c2b280f913aa 0xaa42408df9122e)) (q (w 0x5d43ff8075121e 0x23cc4108029107e 0x5044aa4027818e 0x1d60058d3a8053) (w 0x1f62071c71f0cf5 0x1c9c01a826303f2 0x370407388af023a 0x1ffc0508d451b7a))) (q (q (w 0x20840bb883f0302 0x23041b6837104da 0x323458d40f9804e 0x9f448784811bf2) (w 0x240c13680f91106 0x6043ff80c711e6 0x23044108177107e 0xe3458740f9804e)) (q (w 0x182419b8e9682b3 0xc3c38a87a106e6 0x11dc25c8685071a 0x158c2b0890f088a) (w 0x23cc48185371bf2 0x20fc0c087ff018e 0x9c460882102ee 0x1ec76f40f981f2)))) (q (q (q (w 0x14d42ae83df01f2 0x1ffc0bb883f1ba6 0x9c46088210302 0x5a648180c711e6) (w 0x3e403d812f02c1 0x5a42b184770976 0x5dc3ff883f1ba6 0x9c46088210302)) (q (w 0x9e48180c711e6 0x3da03dc21b15e5 0x9b449340c78372 0x5a61028b7681f3) (w 0x208201dc6810075 0x41c443418999ea 0xd6e1fc88b284c7 0x293a1b8c79f0861))) (q (q (w 0x321bdc14701d6 0xe4e10c8c8b15e6 0x3a2220ac48f0f4d 0x1342231c5ed1dc2) (w 0x16dc20345e793b2 0xe541cd84750f02 0x1ade7008b468d57 0x21ba363c48f09fd)) (q (w 0x10641ff4781926e 0x1e7e053819287ff 0x1ede00680091a99 0x6ac59686871b21) (w 0x2272437c1ad034e 0x1a0446049378d02 0x1224247864112ab 0x3b444c38a2493a7)))))) (q (q (q (q (q (w 0x140558d3693db 0x207a111c223044e 0x11bc4374b0f8602 0x32045e3486f8b06) (w 0x34ee78882649a6f 0x22b21eac12707a9 0xae44564d4d865a 0x14941eb85629b2f)) (q (w 0x1a0445e4dbd93da 0x3a263408b2c9c03 0x3b443568dbd1449 0x9ac00a49ed93da) (w 0x21bc4f6868e9b7b 0x1332347ca2508de 0x3b423a3c1070e8e 0x194c4aa468f8d1e))) (q (q (w 0x27b63b1854690df 0x2b060dd82b91581 0x22ea74bc68f1d81 0x2c8c3a14edf8d02) (w 0x3c466998a250aba 0x28942ae8aeb1d11 0x3c46788828f052a 0x148c41682b907a9)) (q (w 0xd8449b8681110e 0x6c40e48e8906a2 0x123c66e83a30b46 0x187c2b78671066e) (w 0x28942ae844509aa 0xd940058c4087ab 0x21ba076c2c901da 0x12e430685f707aa)))) (q (q (q (w 0x12c45a48ecb07ce 0x3a5c347855d0e86 0x3c442c285ed1c02 0x1e7a1eaca2508ea) (w 0xc9c13382650062 0x19c45b280ed058e 0x18442fb84810c82 0x1d0c25884bb0972)) (q (w 0x289423a85850aba 0x3c442f683d50ae6 0xc45f189548063 0x2d2476583d51dbe) (w 0x3a5c70087430962 0x3c442c285e10bda 0x11d42ae84d50d1e 0x27ac6b64031944a))) (q (q (w 0x384440681070862 0x12043478681110e 0xf9c2228031002a 0x11d46188e011d2e) (w 0x30c45a48ecb144a 0x11d42ae868f073e 0x2892018ca2512aa 0x12c401843279626)) (q (w 0x28942ae89db064e 0x277c26384d08063 0xeac39d83290e7e 0x13543298edf01da) (w 0x3b2c3d28b651d2e 0x38045a486710bee 0x12e425884bb174e 0x276c01887431862))))) (q (q (q (q (w 0x11142ae84750902 0x2032018ca250d1e 0x98e34080ed84c6 0xc9e51280311761) (w 0x8de11b82310645 0x2182194ce090a45 0x143c27c439f8a4a 0x1d442f08a1d17f2)) (q (w 0xf9c3a68be3091e 0x135476f839f1d96 0x38043478ec1144a 0x69c0d58e8887ab) (w 0x14cc3b94523835a 0x1a0634088868e9b 0xfe43ac870305e6 0x3b2c0d8832904c6))) (q (q (w 0xf741e8839f0b46 0x30c41ea83a10ade 0x135434785230e9a 0xc9e5128955064e) (w 0x27a21eac2b916c5 0xc42b1479f8756 0x194c193486f944a 0x1d641c889d2864f)) (q (w 0xca413184d10bd2 0x1852131cecb0d02 0x3b7c1d582630cca 0x38041f383270ae6) (w 0x149416983dd1d96 0x148c437850f135e 0x135434780311d82 0x11dc2b14031944a)))) (q (q (q (w 0xc60188ed084c7 0xbd2193c5370ac1 0x30641c243918572 0xe164c983848bd3) (w 0x3b440188a250a46 0x148e14a87b68063 0x255a340c3a3154d 0xe3436b468f8bee)) (q (w 0x22a437588848daf 0x33d440d486f9b5e 0x255624784fa926f 0x304a4abc48f09a5) (w 0x20ca4c9c3a113e2 0xc445a88a30f9e 0x38e071837493a7 0x22d24f4c5ed1809))) (q (q (w 0x2e7a4f5cd951642 0x26aa512c5d9082e 0x1e82553c6291492 0x22c25d8c60b071a) (w 0xa1c3044be39c52 0x1b5c520865a99eb 0xa1c586465b8fb6 0xfbc371820c9b5f)) (q (w 0xfbe10a8e06841b 0x1b5a371cb8509a5 0x18ac3eb4e0184fa 0x381e01889268c57) (w 0x1862708c9910fb5 0x2f6c2184e2988e6 0x3a261f184fc97b7 0x389a578caf10fb5))))))) (q (q (q (q (q (q (w 0x16dc30d4e27818a 0xce01983bc9d2f 0x19ea1decae50fb5 0x5144dc4ec18e06) (w 0x3b463428e009d97 0xe0276fc1f91a6d 0x11442ad4f11869e 0x3c8e28a84fc9e3b)) (q (w 0x333a792c0fd1a89 0xd3c5a54f2b839a 0x3cbe05082689e5b 0x2d661a88b590cdd) (w 0x26bc29785b51925 0x7860f08be09927 0x9a42d183cf0065 0xce2db81c91d2e))) (q (q (w 0x24f24a8c38d12a1 0x7942204be1860e 0x17b442e41e58b46 0x21766fe8c8114d2) (w 0xf9c5784f3186fe 0x1404077849e95e3 0xa945cb40ef8966 0x3cce0dd8c708a03)) (q (w 0x13fa519ca331aa9 0x222c44b848f07ce 0x3cd644d8d55911a 0x3a3c1af85371c31) (w 0x286c53c87929c33 0x19cc23189af0a4a 0x226444985ed0cde 0x18643b2879288c7)))) (q (q (q (w 0x19f444c86731436 0x221253cc031144e 0x1fa40478c611e62 0x1e4c14c82a910d6) (w 0xf9c2fb85e104da 0x3cc61c08525111a 0x222c3d58db5135d 0x224c2928a1b1e62)) (q (w 0x17d444b8a270062 0x158a50dc67d1132 0x226450d83810c22 0x29e40188a270cfa) (w 0x149435685649437 0x118c339846f135e 0x22644498a1b0bda 0x118e0188a270cfa))) (q (q (w 0x286e44c8b971931 0x1e4c1ae8bbf04bd 0x19f444c846306b2 0x37b400a4a798062) (w 0x20a41f3812715fe 0x178444b88851c32 0x224c39c8b12972f 0x222c5cb888d1692)) (q (w 0x17d43358337069e 0xd7412f8a1b14f2 0x226423183590f26 0x1ce60188a270cfa) (w 0x157c2588a3f09dd 0x2e5c4468b490e72 0x286c1a783371116 0xd643c9835d04be))))) (q (q (q (q (w 0x22642fa8031144e 0x118c53c866b0cfa 0x21ac08e8afe8e73 0x37c69783e31766) (w 0x3a5c0f58a510742 0x1324237861b147e 0x17842fa866b0e72 0x97c50d889714f2)) (q (w 0xd641ae88850f26 0x22642318337069e 0x224c0188a270cfa 0x7ae646856281bf) (w 0x2f044d786ad130d 0x46221bc4371126 0x10f208cc5571082 0x39cc63444638832))) (q (q (w 0x2212264c25904b6 0xcdc0fc832b0fb2 0x2b1c44a4739823a 0x384439d48418cfa) (w 0x1c543e08b568e77 0x113c224872c9437 0x100476281188893 0x226208cc16f00d2)) (q (w 0x223c4b8843704fe 0x19ec08c88850dde 0x143c62988730d4a 0x2bc04280df0a06) (w 0x262c05187e90166 0x225c20c8401084e 0x3abc281869f02da 0x7b471d41198a06)))) (q (q (q (w 0x5ba21bc38106fe 0x33ea227c0b317ee 0x1a7e2d186131a1a 0x25943b18b2709f9) (w 0x1754018811d0e72 0x2624002888d19aa 0x110c1f18035199e 0x350239cc0b3006e)) (q (w 0x118251fc0b3028a 0x225417b80df10e6 0x52c34f889914e6 0x86c2eb829913ae) (w 0x110c51f8cd50e72 0xdc6698d47199e 0x140598893006a 0x2cc0b88989000e))) (q (q (w 0x2d7c2d0826a8e73 0x1bc7694a3f8166 0x2cc220843f147e 0x1ac6138b7c94f3) (w 0x2cc51f8ed30016 0x1b42563c739089e 0x46642384030232 0x105c08c806d13f5)) (q (w 0x2cc53c8ac70886 0x262208cc739089e 0xfec423844f963a 0x1ce40598a3f0886) (w 0x2cc58e46d18232 0x464368821d108e 0x466059816f0e72 0x3cd2368c1271e45)))))) (q (q (q (q (q (w 0x194c55a80df0fa2 0x1ac1358a9f0b3a 0x5bc0b8811d0286 0x1ce64b688470232) (w 0x221419e897906ed 0x27b24bcc11d1052 0x2bc42f08965164e 0x5141958897111a)) (q (w 0x221c0bb89790d66 0x47408c888b0062 0x334c136880902de 0x1ce401a826b03f2) (w 0x149466049799052 0xa64659814b06b2 0x224c669897913ae 0x5bc39c8007000a))) (q (q (w 0xcf4703473982e2 0x18224bcc36702f6 0x1e8464e843118da 0x37c4b2838d132a) (w 0x221c14c8c431132 0x222c136825d12f2 0x1fa404288290232 0x4fc44688850142)) (q (w 0x2b40538847027a 0x7ac1c249798e72 0x39f425f8899088a 0x22544b289951126) (w 0x2fbc5fc41eb9116 0x143c2b08563163e 0x226c2478f35104e 0x194c3e889ed911a)))) (q (q (q (w 0x22144bc80df03d6 0x46408e813d027e 0x29c42380851052 0x1ce405087e9015a) (w 0x27b450f8d6c83d7 0x25e609384f31136 0xeac4f6cf0912c9 0x22543298978947f)) (q (w 0x25e606f888b147e 0x224c4bc89b91119 0x32724bcc16d01fa 0x17844b28a6d132a) (w 0x225c662888d15e2 0xcd443c81f904ba 0x37c4398979110a 0x21441481191116))) (q (q (w 0x202462980a10fd2 0x29c42381eb02da 0x293a0f5c739015a 0x14dc0f54739893a) (w 0x158c211816092f3 0x21cc51f4a6d9882 0x29e6329889501be 0x211c072897914d9)) (q (w 0x28046e0816d015a 0x26aa4bcc1eb02de 0x29b66b689df01be 0x202407e8a791136) (w 0x4cc056888d02e2 0x464445897910da 0x29b440441eb83d6 0xa6c72c889892f3))))) (q (q (q (q (w 0x20240bc8cd309d2 0x2a340738829108e 0x2846e08a9302e2 0x223c06f81191116) (w 0x37c4a04a6d83d6 0x222c53687e908a6 0x29e60f5888f0232 0x21d60f58875111d)) (q (w 0x1fa443a84dd14f1 0x21d60f5888f14da 0x21b441485150829 0x5c40b680ad023a) (w 0x21d4446897901fa 0x21d60f5888f01be 0x37c08c8a3f1115 0x226c4f98653112a))) (q (q (w 0x5c208cc1eb10ea 0x7ac447824d168a 0x46243ac11901fa 0x2b443649799e4a) (w 0x5f40b681711052 0x21d44bc87e91282 0x37c4f9811901fa 0x132a08cc1eb111e)) (q (w 0x48477541eb966a 0x10ac26885250ea2 0x135452b88d7085a 0x159407e811d0a1e) (w 0x23fc0b8816f0ac6 0x164a090c085088a 0x1f12215c56d037a 0x32b434a83c70efa)))) (q (q (q (w 0x10b624883e707d2 0xc8c2148f090e19 0x49c64181f91e1e 0xd3c14888ad0706) (w 0x41c5888e31066e 0xc44f7881f1132 0x266c21684fa8e1b 0x26444a48a1d0002)) (q (w 0x1d643aa87510d82 0x194c48383ab09a2 0x49c2258735121e 0x32cc14b88ad0ffa) (w 0x2edc46b870d1616 0x111447e8863118e 0x226408383070062 0x7e43504001903e))) (q (q (w 0xae437788ad04ae 0x123c1fc8b630eb2 0x1e7c4838653121e 0xdfc5b982d711ae) (w 0x2c2c1ac826d055a 0x41c01881a50352 0x3a242ee442d9102 0xabc3808bc30ec6)) (q (w 0x6ec2448a1705e6 0x243c32989070e9e 0x22b411081270e6a 0x19a41a7835d0cd6) (w 0x22042168b11066e 0x226418381070002 0x23944d783d1103e 0x143c29284d5107a))))))))) (q (q (q (q (q (q (q (q (w 0x23fc2b185650186 0x23c40908031088a 0x48613686d68003 0x22721dec3bd0b9d) (w 0x87c2d5442d8606 0x2e1c40a40298052 0xdcc12886f28897 0xcc419a8337055e)) (q (w 0x10141d5806f086a 0x21da202c3e3119a 0xcd45af82af1d7e 0x23b4002806f00d2) (w 0x2ef22d5c88f0ca6 0x28a4201870d8836 0x1064386474f80da 0x1bc1e6470d8806))) (q (q (w 0x31921e6c74f0e1a 0x3aac33688f10c86 0x100c1ca84190836 0x223c47584050b56) (w 0x25944ca89f7116a 0x1f0433d87030e3e 0x23b41e68031071a 0xabc3d244058ca6)) (q (w 0x197c260864315ba 0x2824478892308c2 0x12241ca84170836 0x47403684ff0806) (w 0xe343b187c1080a 0xf3401889f712ca 0x223c1f188eb11b6 0x14221e6c65311da)))) (q (q (q (w 0x18cc318832f0cd2 0x18cc4bb89b6880b 0xf361e68b4b079a 0x197c26c84e11b8d) (w 0x178c3378643129e 0x1f6c3e08ae50b9a 0x23c451e8923071a 0x8ec11c823f1476)) (q (w 0x231411481a303f2 0x23b444788e910ae 0x197a20dc8ef0ca6 0x194c4788923160a) (w 0x21dc1028f3289b3 0x9b412284d9189a 0xe343e08a87111e 0x1366477865311da))) (q (q (w 0x21dc0dd84c305e5 0x19ec38184d91a76 0xf8c20d888f0346 0x194c47688a3150e) (w 0x17dc14f8a3a8987 0x194c0d18031147a 0x9e402980f689c3 0x28d463887d90762)) (q (w 0x8140dd86790f62 0x34ec51d887711e2 0x1e1419b82410492 0x228c20d89ab0986) (w 0x23a446282290346 0x194c476888f07c6 0xf32114c4e111de 0x112a114c22906a6))))) (q (q (q (q (w 0xd7401842798572 0xd4c451888f04f2 0x28f21e6c22911e6 0x9e420dc0311c82) (w 0xf345e388a304f3 0x8a4479888f0352 0x16ae18a837c8987 0x130c11f8ae912ed)) (q (w 0x8a61e682290352 0x90412281a91655 0x110c46643cd8c3e 0x2142c987110746) (w 0x1f6c37581bb1292 0x194c27088ed111e 0x9b411483cd11e6 0x130e30f8b2a879b))) (q (q (w 0xa7c4fb46318352 0xabc5b582ef11e2 0x6ec4ae832d0b86 0x194c26c88ed1146) (w 0x26ec381863111e6 0x9b43ed867b1482 0x223c11c82450482 0xf364778877079a)) (q (w 0xf361e684e10835 0x2c340bd8dbb1065 0x9b426c888f1146 0x1fcc14588b50062) (w 0x2cac12083cd051a 0x9160d48241048a 0x9e6447861f04f1 0x187c1e6c1a91909)))) (q (q (q (w 0x9e613c88a30837 0x9e411d823f0985 0x24e440a423f8352 0x18142e1825a84f3) (w 0x10f42218445010a 0x163c51a88cd0746 0x29044dd89491a62 0x10f643b81bb0fb6)) (q (w 0x25dc3218a8712a1 0x68c491843d1a76 0x223c27082450452 0x8fc479865311da) (w 0x17dc51d422991de 0x194c11488f1087b 0x9140d1823f11e6 0x8fe0d1843c8453))) (q (q (w 0x952122c2b916ed 0xee42d1443d84fa 0x13444ec8d7089b3 0x360c2e986a08b87) (w 0x194c317863d0ae6 0x18c618088208c0b 0x226c319c1071041 0x24341028c708e1b)) (q (w 0x15d4753474f915e 0x27c460f8ad68ea3 0x20a3aac46b154a 0x1e7e06780d100be) (w 0x293a3e2c3f71575 0x3c6005814701e2 0xdfc0f682e113a9 0x7c44be41478702)))))) (q (q (q (q (q (w 0x29a421b48759bee 0x4c41aa833116e2 0x22060fc899690ef 0x14bc23b8c5f0701) (w 0x25461aa8e66929f 0x23924bbc3551739 0x25e6222845f10ea 0xfca4cdc21f1651)) (q (w 0x176425e83ff076e 0x266c2f6867319ca 0x24ce228893287e7 0x2b9c2ba8595168d) (w 0x2aca1f9c5ed07e6 0x12406549b78b4e 0x27663b38c8c8093 0x19ea514c569154d))) (q (q (w 0x37fc4694a4f989e 0x295e46588d911aa 0x277c5a08d290999 0xeac4ab4a6d9356) (w 0x18e20e806292af 0x23c220ec03112c9 0x176a53ccc8f1a86 0x19fc4984aa78436)) (q (w 0x14fe29f88e49263 0x3bd4559c67f1145 0x2b1e14b83829577 0x113a582c10709a1) (w 0x14758444f8166 0x110c20b8440963b 0x2c9e33e8e30882f 0x26ba594c67f0fe5)))) (q (q (q (w 0x26a436d85630d5a 0x160a356c46f0b06 0x37fc4594b2b88de 0x2d1645e88bb1182) (w 0x22f445d8a291181 0x14ac60d4a298062 0x24d626e893496af 0x17e668f83cd0bf1)) (q (w 0x155a5b1c35313a9 0x13742ad4b7d89ba 0x158425c891a972f 0x2e766ad81729237) (w 0x37ba5d9caa50c35 0xd5421c4bbd8b0a 0x2f060bc881c8873 0x2e4a5f7c1411d35))) (q (q (w 0x14ac3b94b938736 0x306e3428da68ee7 0x17c260fc6831e39 0x109475b45f1873a) (w 0x28b65168eb8884b 0x1ce21bdc00b06f5 0x34cc4ec47398016 0x28262c18a0893b3)) (q (w 0x1ada602c9ff1809 0xe7435546b7834e 0x7862bd81e08d57 0x1c6a42ec1a910b9) (w 0x5041c9471b8d0a 0xce14a80328727 0x77a014c00b0051 0x3b7446d41df8d0e))))) (q (q (q (q (w 0x317e0188ed89887 0x10fa489c2311225 0xdda632c4710146 0x11821bbc3670062) (w 0x5244fa44618cfa 0x1a0e3418e588293 0x19021c9c0a70725 0x2c46dc49f5880a)) (q (w 0x31b607e84cc98d3 0xcbc37c8605190d 0x13744984605869e 0xd4c1a88d609263) (w 0x323613781e0990b 0x323e33985f71ab9 0x33062e68a9b04b5 0x1872694c1271065))) (q (q (w 0x19f40004d2f8b72 0x350633e87fc8003 0x11d42588c311691 0x351e36d89db0e86) (w 0x360e28c85170e49 0x1d6a6d3c5451e25 0x2bbc1c0475b86b2 0x9241f04aef8516)) (q (w 0xdc427e43e1848e 0x28743e6854686e3 0x3c544b884450dce 0xd3c4ff8df28f9b) (w 0x239473e88e09b6b 0x3a1c1c04db98fe2 0x371e4d8835d0a5e 0x22b26f7c67d1079)))) (q (q (q (w 0x23c3fe4df38cfa 0x38664a088a29c0f 0x18523dfcb650f7d 0x17bc51286191c7a) (w 0xd5409a407780ee 0x85610a8d3a826b 0x22fa216c42d1109 0x2f222f7c899161e)) (q (w 0x230c6a1407780ee 0x1ea421848c38862 0x24ce18389328f53 0x782512c64d19d9) (w 0xeac2654b0f8fca 0x142c07a850c99db 0x17645de85de81eb 0x50c09f884e8a17))) (q (q (w 0xdc55b8a96977b 0x5145de8143006a 0x2ef6059816f02e2 0xae427f899d0649) (w 0x60c4a0499d891e 0x11bc3f688b51a87 0x138c23088bf08e6 0x230432988bb0652)) (q (w 0x1acc0fc889d133a 0x213c01a880d04d6 0x110461983e3088a 0x2ef44598031138e) (w 0x221c0b7811d089e 0x177a4cec0b302e2 0x1ac4ba8b5f0b3e 0x267401b884f00da))))))) (q (q (q (q (q (q (w 0x2cc0b8816f089e 0x26762878ad68b3f 0x235a619c1071035 0x30cc44a4e3b9cae) (w 0x22c2619cced099a 0x132a71ec8bf08a2 0x2c7c5374e578746 0x2102537c537064e)) (q (w 0x399e17b8e5990e6 0x2b0e45e8ac3112d 0x359a739c3e70861 0x1a41ff4d678756) (w 0x39f645c89ae80d3 0x3a1e29b8837135d 0x1e7a74dc35d1621 0x298a3cfc2a30096))) (q (q (w 0xcf44584eab8bee 0x1f445194eaf905e 0x8143ec47d18062 0x3ac61528e969467) (w 0x267c57d8ad318d5 0xd7c5884ad39502 0x17b45d386b69d6f 0x204c18088b28d6f)) (q (w 0xa5614a8af89d73 0xc4459893b1025 0xdd460d85ee9277 0x2b942e44af98062) (w 0x22cc45e83e70fb6 0x115467a4c1b8062 0x242c6ff890699eb 0x359c4704ed391ca)))) (q (q (q (w 0x33ec2b24d6791c6 0x287c4134cef99de 0x381250fc48f07f2 0x2d044a08d2d0a2a) (w 0x80c04886789a5b 0x36a60848da89c0b 0x27844e78c2b0999 0x37d629c8df49db3)) (q (w 0x20325c5cb8b1a71 0x3b76400881502fe 0x2e2e5c581851c71 0x22d477ac1771065) (w 0x22a25c5cedd1716 0x225a784c8ab0ad2 0x13744a04ca99952 0x37560598dd49e27))) (q (q (w 0x10d278ac20512b9 0x21d41554f1d932a 0x30c473b4f239bee 0x21e2792cb1f0ac2) (w 0x2fb45e44f3192e6 0x13141794bc98bda 0x1dfc6df863b098b 0x1f6c4a4858f0ada)) (q (w 0x38925f6c67b0e06 0xd245ee4e258692 0x1c1c66d87d897bb 0x3cd60bb881a9e67) (w 0x350a79bc9e912f9 0x36945464d4388a6 0x276c3df4da58266 0x23745fe89008f7f))))) (q (q (q (q (w 0x1fea46ec57f0af2 0x23b25fec7f91bfe 0x1bf436b4b97972e 0x3ce65c284cc8dfb) (w 0x1a7254ac02f1529 0x3b5279dc0eb01ce 0x3662055c0050156 0x74a32dc27d0cb6)) (q (w 0xf52015c02b03d2 0x86451b41e9891e 0x22f21c9cd110726 0x74a1eac7fb050e) (w 0xa5c05082691d9e 0xf406041d3800e 0x9e613c888e8183 0x26bc4a78f1f0091))) (q (q (w 0x240c1f986711c96 0xb8410d813d0e4e 0x37340928b190106 0x34dc1c082390282) (w 0xf6c527404986fe 0x14c403e8d0a824b 0x158c3a0847714de 0xc0444d407d8a6e)) (q (w 0x14c60e68da287e7 0x1d0605680a70e4d 0x28de16580e914b1 0x28dc1a482d706fd) (w 0x293e5c3889a946f 0x1bd412b81fd0005 0x5c34982c104e6 0x45c08d82f301ae)))) (q (q (q (w 0x1b0438182d10b62 0x2e1c5f0863b0dde 0x232443384e30cf6 0xc1c44183191202) (w 0x2d0206bc8211136 0x243a0fec54b1a0e 0x208444d810701ae 0x35e013890f0cfa)) (q (w 0xb060bc8bb5107d 0x1bd628a8f2d11cd 0x7f437a8b83107d 0x214410867f0582) (w 0x26c40a386f883fb 0xe0237ac50f069e 0x1a841a780491cda 0x1260a08145146e))) (q (q (w 0x28dc0fe88f302de 0xe0a06bc0d7010a 0x11cc5b980a30fce 0x1bd44b341fd8552) (w 0x1f9e35680d68deb 0x1f9c47982c10de9 0x492160c821146e 0xe041bf826d1dbe)) (q (w 0x220c160834f122e 0x12450140d781ae 0x28dc06b867f11e6 0x19fc35688f28093) (w 0x17842878bf881af 0xe0419b8aff1e1e 0xb060a38670824b 0x3361af80cd0a6e)))))) (q (q (q (q (q (w 0x9b415483db0f99 0x8141c2812511b2 0x35c46c890307ce 0x23cc066883f024e) (w 0x33647388af0cfe 0x30dc5a38e4315cd 0x17b475385750b2a 0x220c48180cd121a)) (q (w 0x336024867f11e6 0x336066867d121d 0x1a5411b877d1be1 0x4745bb82b701ee) (w 0x6cc042808702de 0x31c478a82570372 0x226c48088c910ce 0x19ec35186ef040a))) (q (q (w 0x2f1206bc7db15ca 0x3ccc56e8125866e 0x1bbc12b825919b6 0x3ccc17946f58cf6) (w 0xe041c1833705ee 0x1c0c37a826d0f9b 0x232438686f58cf6 0x2cd2386c89b1202)) (q (w 0x13f427f84130b5e 0xf8c13f86090c16 0x11142378443121e 0xc5c3938a95006e) (w 0x22c043896d02e2 0x219c386808507b6 0x22bc3ff88e71202 0x1f6c52089650ec6)))) (q (q (q (w 0x38dc17d819a8827 0xc740dc81b315ba 0x1bbc12b825903f6 0x31c17942fb8cf6) (w 0x9c41c182f715ba 0x208417d826d04ee 0x1dec0b6808501fa 0x1c0c209811d0256)) (q (w 0x240446488670cf6 0x3343ff88e71136 0x31e4418049115e 0xc1c19b8f330c05) (w 0x1ab472588211622 0x220c44d89011192 0x22bc063883f024e 0x19ec38188e70092))) (q (q (w 0x1ab44874271819a 0x5c4042825904fe 0xbdc79982f301fa 0x23241c08383066e) (w 0x20fc093889b1202 0x1c0c37788e7115e 0x3343ff82710cf6 0x9c606388830092)) (q (w 0x3f40b68bbb1cf1 0x49c13883db0dea 0x240446480c7107e 0x33447388af1136) (w 0x29da063c8830092 0x7ec0dc81b3059a 0x95c12c89d50406 0x219c13682a3053a))))) (q (q (q (q (w 0x9c644d89011192 0x754410810301ed 0x226c48088c913aa 0x1c1c10181fb06ba) (w 0xe0458583370fb2 0x52c04280d304e2 0x3f40b6817100ca 0x20fc093867b0dde)) (q (w 0x1f3213bc8e7115e 0xaea17dc67b0e06 0x232413b86f5010a 0x20fc093889b1202) (w 0x59a13bc8e7115e 0x1a34354416781fa 0x16bc2d884910086 0xbdc31d84cd0236))) (q (q (w 0x29cc01384d51042 0xa8c48789d51ba6 0xbec04980910552 0x240446488670dea) (w 0x1afc05b889b1206 0x25940b38ba9170a 0x7cc0ae85628087 0x2c2c1c183151c4e)) (q (w 0x5b413880e50702 0x1dec0428f1f1ba6 0x9dc021811d0252 0x22bc481867b0dde) (w 0xecc46c404391ce 0x220c48180c70086 0xb02021c0cd0092 0x145441f89b106be)))) (q (q (q (w 0x9c2748b410a1e 0x23cc06688e71042 0x3c6c4a040438086 0x2fd2063c67f004e) (w 0x336154838303ea 0x2c2c06683e113a9 0x39ac48782a9122e 0x109c063844508a2)) (q (w 0xa8c33e82fa819b 0x243c4ea8485020e 0x4746a38359084a 0x260c2b08b3b0cda) (w 0x246c36d8b1f1362 0x240c48088c90a4a 0x4cc68b40e59136 0x208407288ae82bb))) (q (q (w 0x10c21380cd11e6 0x5b2066c8830092 0x59e09f80e59e76 0x2af455b80af0e4e) (w 0x240c62a85750b36 0x10c06688d90092 0x9fc33e80d684e3 0x125a06bc90d115e)) (q (w 0x2f543a5893d094e 0x6e404380031a0e 0x1d3c12b82b705ce 0x226c4648867149e) (w 0x26ac4ef88af040a 0x23cc33f87db1376 0x2ec08d4003921a 0x341c0838d99060e)))))))) (q (q (q (q (q (q (q (w 0x23cc33f89ab0d7a 0x1ab4279889b0006 0x9c401380d7121e 0x236402180491106) (w 0x391c4ea4003819a 0xcdc14e82a3028e 0x4744cf832305f6 0x5c40b787d701fa)) (q (w 0x240446480a30cfa 0x243c48682051136 0x22bc441827103fa 0x1ffc06688d90092) (w 0x220a001c8210006 0xc3c0c280311c02 0x3b12021c0031182 0x2c3a024c0030062))) (q (q (w 0xb5411984af078e 0x38c36b893d0c76 0x1242ab855b081e 0x61401888c910ce) (w 0x13a400188c1061e 0x35aa021c8210086 0x13a478b40498a5a 0x2302043c185061e)) (q (w 0x3c642b140cd87e6 0x7f602188f301af 0x33641080030199 0x243c136848103f9) (w 0x291c70086d70ffe 0x1c7c4608027019a 0xc01888830cf6 0x1342001c04311e6)))) (q (q (q (w 0x302a021c3ab09ba 0x28c2066cf23187e 0x7f619b8dc91336 0x9b4138c3010dad) (w 0x7f43938cd31136 0xc4460817101ce 0xc6d880a11b82 0x226a0fec027066e)) (q (w 0x243c143868504e2 0x23ca138c0270ffe 0x169467788d903c6 0x175434f85a31382) (w 0xd432a826b0ba6 0xc3a08727184e 0x78e1368027121e 0x113c0accd6502b1))) (q (q (w 0x143c136800303c6 0x78e487867d0bc2 0x78c0b880b302b1 0x19c433785e10cfa) (w 0xe040f68a4304da 0xc13888c106fe 0x20840fe890f066e 0x78e2ce857482b3)) (q (w 0x5644ba8a01156a 0x2ad450741598006 0x145af859d1516 0x7f6053821d12ea) (w 0x291422185d70d3d 0x1bdc1dd81cd1e56 0x4f443c42718162 0x9de001872718a6))))) (q (q (q (q (w 0x9dc160c0ad1979 0x240c1c942778006 0xb9a17dc00305cf 0xb9e13b80030582) (w 0x19455a81e30d65 0x196001827705ce 0x328a0f1c14105f5 0x9de0f1872701ce)) (q (w 0x39cc2228d6514cd 0x259457889950bc2 0xc2173c8d9121a 0x39c6e082e71992) (w 0x1941bd88e703f2 0x97404281e30e4e 0x1c9c4b582770006 0x2cc4b5427783c6))) (q (q (w 0x9dc0f187270006 0x51c14c820683c7 0x51e1a789ef0702 0xa13bc0030062) (w 0x2fc36b4147828e 0x230205fc0030602 0x226c13b80bf028e 0x9c03281e31042)) (q (w 0x2fe059800280cb 0x1a9c346828300e5 0x19542c481c30daa 0x1b0401f811b007a) (w 0x240446488670d6a 0x138c0138003049a 0x1ffc6b2867b007b 0x208407e80030142)))) (q (q (q (w 0xac4179808501a6 0x208418380fd05e2 0x3b044b58065115e 0x1ce33e8ec0807f) (w 0x9ac0fc877b0fb1 0x1454b414782b2 0x1d040d8810f0006 0x6c43a081470006)) (q (w 0xc01f807305e6 0x17ec03288af01fa 0xfe41083070cfa 0x8bc02880790419) (w 0x28740aa832309fa 0x2c12028c6c3133e 0xd445b1407389c6 0x70e6ef8ad6828f))) (q (q (w 0x1b5a0f1cee113d1 0x301430c420d9d3e 0xa641c0422f8b66 0xa0e10883cc84ef) (w 0x31ea17dc4f5085d 0xc46089cb0532 0xa3414989d48727 0x1bc525428d8006)) (q (w 0x1bc68743b38886 0x226a037c3bf0d16 0x186c48741898312 0x3c6c33181df0b4a) (w 0x19fc4d5892b004e 0x62413680c7088a 0x28d448441899d3e 0x11040d883a30b42)))))) (q (q (q (q (q (w 0x23643ff80a517fe 0x1114001845108be 0x245c12489d4877f 0x243c30c8e6b1616) (w 0xe4c46088d908a2 0x92606384450312 0x186c12480a11a19 0x23647358451121e)) (q (w 0x6241c984450006 0xefc4874249818e 0x9a422085770c36 0x26ac3c28003014a) (w 0x6241c984450cfe 0x186a1dfc249018e 0x1ffc22f890f1ab2 0x6241c98249077e))) (q (q (w 0x31e00180c7088a 0x177a0c4c1e31bed 0x168a0f1c9c7167a 0x2c5c47942498c1e) (w 0x3b5a1c9cbaf018e 0x2fe0018271017e 0xefe29b8b1f1ced 0x4740938dc1107e)) (q (w 0xf3606388f30006 0x2143ff8d650079 0xc1c0b88d4505e6 0xc410803f020e) (w 0x19f433d87031136 0x1c1c15b82b1121e 0x19f445780bf079a 0xf644d8159121e)))) (q (q (q (w 0x240c01f8d451e49 0x31c47985250006 0x1f142cd8b52807f 0x9c41fb8d250e4e) (w 0x226c01e88e7007e 0x23cc00189030726 0x271a01ec90f018e 0xfe0018cbb0b36)) (q (w 0xd3c61d80f91181 0xfec3938c3d028e 0x86c0138271007e 0xc33e803d02b2) (w 0x35945ed403f921e 0xa34042830306ea 0xd3c61d807b1182 0x86c013814706a2))) (q (q (w 0x19f401e889b02b2 0x243c01f88d90006 0x2d9459d83fe817f 0xcb45e3806d05b6) (w 0x86c1f180bf16a2 0xf406388f30006 0x30f43a040bf807e 0x21a207cc0030436)) (q (w 0xd3c14988c11aca 0x283413680f9028e 0x284c2ce85e10d66 0x19f401f80bf1976) (w 0x243c013800302b2 0x30c41c2403d807a 0x31c47989030e9a 0x276458d403d807a))))) (q (q (q (q (w 0x1c0c31982f2807f 0xd9c01881b10cf6 0x331447340bf8c62 0x28405981f905ce) (w 0x9a413280850e82 0xc401e8003017e 0x296205fc89b06ce 0x1d0411d822700ca)) (q (w 0xf413482651a12 0xc05f88c10702 0x7244f789d480cb 0x23040018b0b00ca) (w 0x367444d4065817e 0x1c0c42c85a2817f 0x19f44f6867b0746 0x2084677810709c6))) (q (q (w 0xa4444d890f017e 0xc06388f30532 0xe032803d0ade 0x19413680270419) (w 0x195400188c10062 0x9e18384608007 0xf618784e30075 0xa032c1271059)) (q (w 0x384464d40bf8ca6 0xc419486d6818f 0x38a0a3c27d01f3 0x20340acc0310652) (w 0x17b41698cc2841b 0xb9e2f08afc851b 0x1a8c6398d87063d 0x652187c2b90e06)))) (q (q (q (w 0x20121c9c12f025a 0x32b421743cd825a 0x28fc26984db0aa6 0x25945c289950756) (w 0x153c26084fa87b7 0x2b94173866e87c3 0x151c2fe8761066e 0x10ca173c20507ce)) (q (w 0x13e41c48093075a 0x136c2a984d70a9e 0x144428989fc87e7 0x134c06c83e087f7) (w 0xf861d58ced07e6 0x130425f809307b5 0x2e143b183e10aa6 0x15521f0c965132a))) (q (q (w 0x10ac65642fb85f6 0x1b34070843507ce 0x1134223855113fa 0x1d8c4c6894905f6) (w 0x122c247841d0fb6 0x4c1ed42fb8756 0x4b40b8880501fa 0x200c69e8dc10142)) (q (w 0xd9c76e8687102e 0xbea009cb21102a 0x4c403841d132a 0x1a1c40b880f1006) (w 0x201a17dc81506ce 0x200c17d801307c2 0x4e40a8687102e 0xc00986531035))))))) (q (q (q (q (q (q (w 0xfcc2664013891e 0x34c4ca8b850ec6 0x3f404d880512ca 0x205c401816d02de) (w 0x37243438dc1100e 0x153c636817085f7 0x1a1c4b287a7170a 0x4bc09688050136)) (q (w 0x3b7400982fb023a 0x4e590881506ce 0x119c20b807f03dd 0x206c1d4822a80ff) (w 0xc2a7865309a2 0x128c36384fd0b7e 0x11b41f18403103e 0x2a54221844508e6))) (q (q (w 0x206440b880f00fe 0x201401b80fd09e6 0x303c0b8811d025a 0x1e845c287631b92) (w 0x2044051838d12ca 0xd9c76e86870026 0xc7a009cb21102a 0x1fe15c8c73049e)) (q (w 0x369440280eb1d41 0x4cc0b68b211b92 0x4c40983671dba 0x4be29689808027) (w 0x36d45ee864d1961 0x3c4414c82910516 0x32cc6da41ef869e 0xd3c1c082990522)))) (q (q (q (w 0x20520f7c1ef0506 0xee40ca42838cfe 0x6a41a78b1085f7 0xb5c30286548753) (w 0xd3c1bf8b1105c2 0x23c42d382788773 0x9e651e87af11da 0xf6e40f81071131)) (q (w 0x204a1f0c67f0ab5 0x1344269848f09c6 0x20540838d5287e7 0xf6c4b0853e8827) (w 0xb5c5a5442b91e2 0x10be1a7837f1622 0x26c0b88c271ba1 0x4f461485bd032a))) (q (q (w 0xb940f689ff10ee 0x39b42e986f910ba 0xb84534806b0702 0xdfc5888dfd1902) (w 0x7bc1dc842f069e 0xbee17d89ae885f 0x168c60a8a99039d 0x10bc677813d05f6)) (q (w 0x1ac73686f90ba6 0x21741708a691bfa 0xe045888c8103da 0xd3c4ff83b906fe) (w 0x41c0f442fb83de 0x23ec1c284d50773 0x225c183867f11de 0xe142928d46885f))))) (q (q (q (q (w 0x10bc47184678d5a 0x10be33f88ef11f6 0x6ec1d585e705e5 0x13540838653120a) (w 0xc356838511aa 0x23ec44b8307085e 0x22ac40e867f11de 0xbec018442f9216)) (q (w 0x3ba2217c42f092f 0x2aea217c42f0bf6 0x194c45444c1849a 0xbcc6b681bb0006) (w 0x1d1439f870313be 0x23c18381071ce6 0x111424087eb1016 0x2284356889f0ac6))) (q (q (w 0x2d2269c8a708ce 0x5b40b78a8b005e 0x2eec6eb8e7889af 0xaa404644db89ae) (w 0xf7426d808d922e 0x134c29b89af0aba 0x37cc3568467070a 0x229c0188d8b049a)) (q (w 0x36d2217c42f040a 0x34dc16281ed0752 0xd3c350837f0702 0xea60fc8031085e) (w 0x36d2217c2a5177d 0xdfc1c08c8103da 0x28f40188ba5069e 0xea60fc83a90982)))) (q (q (q (w 0xbd2260c67d1131 0x41c14144d39a4e 0x161c70e44fb944e 0x30d46ed87c28a7f) (w 0xb5c58880308a9f 0xc22a8c03106fe 0x31dc2e645538702 0x14cc3cf45558b22)) (q (w 0x156e01884770ac6 0x1544018834f05b1 0x158c22284be85b3 0x276415484da8aa3) (w 0xc4356838505f6 0x160c29b8525049a 0xbec26d455d9446 0x158c2408e8f08ce))) (q (q (w 0x276c12680310d5a 0x193c338455d8aba 0x17d477783a106b2 0x15de4ed80310bee) (w 0x186457582411ddd 0x15bc0f2459b8ce6 0x16d41da875b0c36 0x166c2fb85771dde)) (q (w 0xa2cec0311d62 0x17843ad85cb0ad2 0xa9414f859b1dde 0x1dac660459b8062) (w 0x18642d285e10b22 0x2c043c2859b0c36 0x6ec12d86e70dd2 0x3bcc1d4859d1472)))))) (q (w 0x16462ae8eed144e 0xc461b8aeb1ddd 0xe8c2aa459b8aee 0x21421f844107c6) (w 0x178451c81bb0b22 0x186c30c8eb10b4a 0x3bb45138ef30752 0x10fe01882a50aba))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131950053163089),(1,1982578),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(9,123149664657432),(10,1425454),(15,222108463186019),(16,10847144907794660253719),(18,130868802688602808906743815),(19,508963388647727129),(20,1090000314990542987),(21,15436406921),(24,1572993),(25,8892371099300566261929),(29,990840300895666208),(30,120950641393689),(31,8892357587952934977693),(32,85771571175457),(33,1540287703919747094),(34,134703127953589),(36,120410080764061),(37,954875282531164297),(38,53199119406701092180967558),(40,4649849668905177246855952763819621033412083729),(49,111611974221965),(50,7084252335878412132379),(52,995415378242396303),(55,579425459663898580503449682054),(56,203543699298603833271004418297796624095009789440016390),(57,188021186420761),(58,96768768565387),(59,72846451628441025751138484),(61,1058448728514699406),(62,72544183280048669268877457),(63,6369444173129812637842476311650351),(67,38689205256342140715474961),(68,55497439296893703018429273100930793489),(70,8892375600151548928145),(76,1058472370161983627),(78,1040428282691068039),(79,1040445877024596103),(85,1035941726299480203),(94,8929305124241470292140),(95,1892466),(96,673463562802440916150704545799),(97,15101198493),(99,4722848418062922276934),(102,73148904475788867601285264),(106,837755296960430113),(107,132506252345520),(111,1056822),(112,64640729236572871077548868048787881999),(113,576496490458316832),(114,1058466322848104595),(118,12885426199),(119,14832787611),(120,8634062628076712738963),(121,106115355795602),(122,1089991519904153746),(123,2028404386284037923462673126735878),(124,105557478735904),(125,990908476791406732),(136,673497714993779046120530518030),(137,15200986373594140049488),(140,1433654),(144,797207507151290400),(146,12952510521),(151,986394431803572364),(154,1094477525533565062),(156,842269349062525062),(163,864753255224565792),(164,1089991518897430667),(171,6775072594738679978593589918031886),(172,105557478834208),(174,125359426855069),(178,32040297801453765893636102),(179,129207314800787),(180,4722848400468722704410),(196,1085496718114914480),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(219,1612345298024587305),(224,11142315338119512449051),(225,73753367385607179116978352),(226,411078048925814595148352666896638757109794),(231,95668787273862),(232,1035941725024346262),(233,1035934028912550033),(236,411078048925822023393198867443441444667426),(237,931039717589260245355782144072),(239,4169401058205087760416),(240,277330306866150144393750085666),(241,73148682988755893844525223),(242,70126220951338424833982641),(244,34759975017691210471366678),(245,56826525286097205055880275287808753670),(247,12953542831),(251,128108541304966),(254,15772016779),(255,2170465435547780508135207559380998),(259,1099010266178748593),(260,13355924648406880313355),(261,10994520702001000833034),(262,105557143060504),(263,10994736881380184383498),(265,68915892971990466314748043),(266,8671005639326553186472),(272,102266259734699),(273,8634112168222302503083),(274,1053937981860438154),(275,1053944578930204810),(276,128657894252640),(277,61146779980865764650456421484267634754),(279,132506990379184),(283,1414190210337841178),(286,34155954829744962843967513),(287,132506587627693),(289,62871669594184056575180936),(290,4722884429266077171738),(292,72846525428928118129041574),(296,3288653839),(303,98967590600758),(305,1026944424864284817),(312,1058472919918043271),(315,132504104698031),(316,1080990369439285295),(321,15033442328),(324,103375628089504463544025158),(326,16175161561),(330,1085496718316134569),(349,119859250954382),(351,282280554095039643588122443794),(352,1058448728514551943),(356,102266662445202),(357,133052988022930),(361,132506923507913),(364,1466497),(369,4722848418062922276878),(370,1080970026058891408),(371,604147081331551046044513329178),(373,1630361895557636173),(380,4828285576670432177931104467669742351640838158),(381,1581243),(391,1072109273214080734491128037431),(393,1695883),(395,10537255051),(403,15101264029),(404,1572921),(416,960671695881713977011655163933),(418,8412728729037709107342),(419,247606446115881701997610811420),(429,103371201222221288081719318),(439,247616118703174372530829410332),(440,27808651518889292021841934),(443,1441187618913386528),(445,8634062628076712550547),(450,132506453811416),(452,2028466290842674116885172300431366),(454,3383424),(455,1427404240209083502869363181046290787284041760),(456,11437499272096353927190),(457,94018781536390),(463,73148646176341888050249932),(468,128651517878315),(473,70730204160225930347110542),(475,132505044328583),(476,34759975017691210471366681),(478,576519582752784426),(479,1080987619452756112),(482,1099010266179010769),(486,707150362910441496),(490,8633940996796946661425),(493,16107044887),(496,1585320401054597152),(503,1058442131310518414),(504,936862535436583047),(505,1540350927046230038),(508,1540294300586934294),(509,117269494288334069109948482),(511,995415378242396298),(514,1103515514066919578),(515,8892366596800853442760),(521,103372086810108639601950775),(522,576523980396781594),(523,113813212414094),(525,102815948423283),(526,3506368),(530,133056813555917),(533,4868332967906213881782764256821280),(534,105565598990393),(535,132506990420137),(536,1504246261309063182),(537,1504246261309030414),(538,1504245711217672206),(539,1026926830530494635),(540,120409074057373),(542,11142342363015744405542),(543,596757829213504982380184191023),(548,123314603015258981840576578),(549,1008876691718070322),(551,13892968595),(555,1540294300586934342),(556,122407908650548009959440401),(558,15975362285431414972430),(560,62129319903288),(561,995409880751382726),(563,132506453811419),(564,1026944424327389391),(566,1026937277300465809),(571,1026944424327389329),(572,1085492868750647441),(575,1085497268072161425),(579,72543814313632103021019278),(582,132506990485703),(585,130305953980587),(587,1532033),(598,113652751997889413774770228),(607,1504258905759932430),(608,16107184182),(609,129754990018675),(610,11437382185103179309094),(611,1261591),(612,747788327911460538984306098190),(613,188022394601542),(614,188022394601494),(615,4722875446807444709393),(616,188022394503190),(617,11437674910282462576655),(619,113261375864976),(620,8560329705973458714759),(621,8043708259926862430352),(624,133605696577665),(629,15034163405),(630,1835225),(632,2596430713752325764773678475132960),(636,1558296054712647754),(637,15033442327),(638,1558296054712582170),(639,1558295504352788506),(640,132506789093545),(645,1058470170803470504),(655,132506990739537),(657,72846193157824270782791822),(664,127005338452103),(666,1026944424931295389),(671,134702188298408),(672,12322888965331215573009),(673,1585320400450560032),(674,100953940049925979601756174),(675,12765628834750780792858),(676,8265069192107898028065),(679,12483764403),(680,12323438472107330756622),(681,12617908353),(683,12987084341976316444704),(684,12987084341976316379168),(685,564568667813680927553038196865),(686,8892384609544524382255),(693,194620672491619),(694,194621209395299),(695,16242262243),(697,15705358563),(698,16242229475),(699,72846525397399622336708737),(705,16175112400),(715,1049465718582927530),(716,1062970472500002995),(717,596756922666768284238824669313),(718,596757829619405437638681419905),(719,1058459724771876928),(724,1228939),(725,869298094256554152),(729,132506990485680),(733,128108541313192),(737,34759864256161974921388054),(756,125359426830481),(757,33853944681719847509622818),(759,131954281152569),(760,134156191015117),(764,8929305125893824938171),(769,1396146674501730329),(784,1089973925570625682),(785,1396146124410265622),(789,576524531696025650),(796,130307833077937),(797,70375724220472),(804,1675403390463148084),(808,134706416484532),(813,38689795628721940631773216),(828,4722830383870988599310),(829,3539072),(832,1044962122310148135),(833,508960090113040416),(836,14351864145614343323654),(838,14499438098204019736582),(839,132505916514461),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,82469412519982),(846,1058466323049865370),(849,3547451),(850,8633918497494601515146),(851,14499591230488700059682),(853,1085496717913727145),(854,16175079631),(857,1058448728514674830),(858,3547409),(859,8966203116540755804329),(860,3186967),(863,3514649),(866,3547421),(867,1558308699096301594),(868,14794739135668052885538),(869,1053966022494257359),(870,3187043),(871,3187015),(872,12765583798203610259485),(873,10884029392041627942946),(875,576496490189815840),(877,15101288656),(878,247605539200129040543652315146),(881,235850747658262),(882,15704342617),(885,4722830383871055749134),(887,3547439),(888,1089992070801293514),(889,1396151622304153638),(890,32070221794348320157681831456136151054),(892,134155184119995),(894,72541969292404120854396960),(897,3547447),(898,8966144560948097646746),(899,576493741612089370),(903,1693417238075727897),(904,13208332681419029930031),(905,1035908187906162790),(909,34155991687204313848217632),(911,3547457),(912,14647165200672710262850),(913,2028448958170856148560897942634506),(914,14942313105852063088706),(916,1080944184179867760),(917,702641815480746012),(918,15052993570294320398402),(919,1053922586415644778),(921,8670987639222433071242),(922,284754017687061764280986845206),(923,6936484731804904448048),(924,8966171582545995710611),(925,4722848424660730249295),(929,1085492869623152852),(931,3246996282932342341657),(932,3187027),(934,133057082040525),(936,8929309628393672097966),(937,62266099870727869073277062),(938,8892389114799460065487),(939,129758143275051),(941,133605428306101),(942,15101239507),(943,284754017687061764280986845209),(945,3514715),(946,129755325628597),(947,125359158403281),(948,8633945524590796488878),(953,133057081991373),(954,96718234826095207838384153),(955,133606502006965),(960,8892195431967533416464),(962,3449191),(963,132506923573449),(967,1080969473349263407),(968,287236849716500806075570118703),(969,1085473625149415478),(972,129207784661197),(973,125359158263965),(975,524949448326762068645235622033),(977,73148646149313139567640714),(978,1099011915446370482),(980,1634850650502807566),(981,8634058125577939419334),(982,11142315338119445266446),(983,1035951066040360999),(984,4722848401019082522671),(987,8412526041763293757582),(991,120958292951208),(999,96718788228419618752167965),(1000,73148646144809542489735194),(1001,13892763793),(1002,8670983144970466771151),(1003,3408000),(1004,576493741612023834),(1005,3473536),(1006,12550643862),(1007,4722848418613416312911),(1010,259998541189180248672323338274),(1026,80273610948632),(1042,1261714),(1043,12765561280206010277917),(1056,13872987433472191037494),(1057,134706416525492),(1059,80273610948662),(1061,837749804301860922),(1063,864771402066083904),(1064,927821796849270862),(1066,981864992377716826),(1068,1396207697464320022),(1072,73148646153823889913397452),(1074,4722659247634904252433),(1078,86322065752118),(1079,747786514375157155654841786382),(1080,35737752051729),(1081,729142),(1082,132506923434153),(1083,125357279109277),(1084,1058448728716075162),(1085,1094478076094660755),(1086,35737752051741),(1087,869290946491195534),(1088,51684530623402246461054990),(1121,827011653689239581708784320526),(1134,203425893269605),(1147,1035926881885814886),(1160,8855446057364291846193),(1161,13429720619805338624043),(1162,8634112112688173015079),(1163,132504104698001),(1164,196819561537571),(1165,9039994592586930815195),(1166,120958897037493),(1167,3383655),(1168,16926990841658739207225358),(1169,1035951067181686880),(1170,126458870415449),(1171,576496490458251296),(1172,131956428636249),(1173,3449209),(1174,34155954829744963448070176),(1175,8633913997743332073614),(1176,522470889263398944),(1177,34155954870285056608567321),(1178,1693417239149863009),(1179,8485961694399062007856),(1180,576517930599366681),(1181,1693473319544586330),(1182,70376529526840),(1183,8855364967279077589024),(1185,38689463614354610006196262),(1186,11843327642267988451354),(1187,8855473062466563088465),(1188,3481959),(1189,4722884455657577693222),(1190,579421832554398342737652990090),(1191,4868342873544546790714602618732716),(1192,12550750365),(1193,13892796551),(1194,1558308699163549722),(1195,12618090917005437296662),(1196,316946806196426614562297086022),(1197,911196412949700897872745807919),(1198,11142297321521979711530),(1199,1835097),(1200,8855419025868775497821),(1201,10537296014),(1202,3506304),(1204,8855301932278463569979),(1206,1204366),(1207,117269494144196338226946082),(1208,11142315338119512449038),(1209,1094477525801844870),(1210,129204361674891),(1211,12550815901),(1212,71032435443937270758514705),(1213,995401077208334400),(1214,132506923630800),(1215,7490080713748104462364),(1217,1026944424864342170),(1218,132506923581642),(1219,132506252411087),(1220,13892968602),(1221,78620316319790),(1222,3514721),(1223,2892097),(1224,3481935),(1225,1026941125255561363),(1226,3514703),(1227,24181431311148993462222862),(1228,3449143),(1230,134156593750109),(1231,3416379),(1232,1008886590141939808),(1233,837755852756664378),(1234,594245071879327059109264850984),(1235,1026944424931451080),(1236,125359426830543),(1237,3440768),(1238,16617195854583186365518827885976281094),(1239,125359426871496),(1241,69823878784447326914666650),(1242,13577312604388730871887),(1243,34155954748675222285967382),(1244,125359426855066),(1245,3481903),(1246,1612416766616289350),(1247,1058469622188753101),(1249,767614105377223788393377644582),(1250,120410617782426),(1251,113813011087535),(1252,163425616307353245215308726278),(1254,122105197422654854925770786),(1255,3383607),(1256,1085481323207401670),(1257,792349332072929274772731658272),(1259,8412584591307564245127),(1260,132505983983792),(1261,1876188),(1262,1013430327245963474),(1263,3449175),(1264,3383639),(1265,3088727),(1266,120410617757883),(1267,837768498281513018),(1268,8892389114798788903100),(1269,1008911880117420065),(1271,12953444525),(1272,125359158419656),(1273,15033114678),(1274,73450582456313818746601626),(1275,123158187999289),(1276,113811198787734),(1277,13892796555),(1278,14315123807345938333762),(1279,1876156),(1280,11745312907),(1281,106115422896282),(1282,29319845722916825407553568),(1283,120409073827982),(1284,1085497268005109960),(1285,102814740168794),(1288,102816082477195),(1290,981870486714064929),(1291,18136064257745605194104854),(1292,14698070163),(1293,124528251687747438365638681),(1294,3416411),(1295,34760011924706099892297750),(1296,1896072624640409638),(1298,133605428207773),(1299,15033442358),(1300,73148646198845036336513074),(1301,16174817453),(1302,990912328639283339),(1303,8486340029205837258813),(1305,4722848401019082498074),(1306,1612350795918393382),(1308,126458870636646),(1309,1085497268004847784),(1310,16107962497),(1311,576517383058481174),(1312,3481969),(1313,16443211961),(1314,1040445877024571527),(1316,3449203),(1317,70730204160225930346872970),(1318,3039553),(1320,1035942277397692616),(1321,770200208474726534),(1322,1035947767102824487),(1323,916148777717380262761379512370),(1325,10537320595),(1326,102816485294234),(1327,11745280135),(1328,72543149938050993176117281),(1329,1085497268072218825),(1330,113812742193233),(1333,1163287),(1334,66194370797589734380273686),(1336,7084401006900703273116),(1337,106115221594269),(1338,1080990361922691111),(1340,1080987069696835665),(1341,837748151007264784),(1342,14161232019),(1343,12013748371),(1344,3416435),(1345,1884275),(1346,123151745228855),(1347,15033172025),(1348,1053947873034969143),(1349,1237131),(1350,14698127502),(1351,2941243),(1352,1396146123604959254),(1353,14698029195),(1354,114363102060679),(1355,8633913992245169733770),(1356,11208343687),(1357,2973999),(1358,32340979549720044529565710),(1359,1035924132972388494),(1360,132502896590993),(1361,120960977617083),(1362,1085492868750647503),(1363,1062978719843836079),(1364,12953296953),(1365,10335928343),(1366,13355827335),(1367,13208332681418425950255),(1368,13892763783),(1369,123157785616442),(1370,129207784136843),(1371,1058466322848465038),(1372,72846488503903778604712080),(1374,14698537099),(1375,1693423836420571161),(1376,2353044271366085089298874074783786),(1377,96722699510158334359896096),(1378,8670987639219748421766),(1379,106115221545105),(1380,8634112159971199967296),(1381,132506923581610),(1382,8412526042313250930856),(1383,72846488535441069550313617),(1384,113254932619319),(1385,126038633780181512552374298),(1386,106115489996969),(1387,134156593750236),(1388,72543149938068035941924952),(1389,1026941125658230984),(1390,576491542320398358),(1391,120409074057386),(1392,129207381631133),(1393,12617424989),(1394,3481963),(1395,129757473317052),(1396,1103514965451964596),(1397,15839494325),(1398,12987016787981636993041),(1399,106114617548942),(1400,4722852930459380867114),(1401,96218677321870),(1402,262466865186225991416331452422),(1403,8633913992245169840270),(1404,96722920871052581171224608),(1405,11585073225236054728730),(1406,109411771653779054783848495),(1408,3416427),(1409,284758853980834193189330411567),(1411,1053947873035296801),(1412,792729753094414482),(1413,12953493680),(1414,35737819283488),(1416,12953551028),(1417,1085492869623087313),(1418,10335953035),(1420,1843405),(1422,126457729998987),(1423,15101296841),(1424,123154966519841),(1425,15839469781),(1426,72846488431781304051630112),(1427,1080962878159519873),(1428,123154967044112),(1429,132506520920271),(1430,864790096045736000),(1431,1035858154019414040),(1432,7084337934513203847201),(1433,14161207430),(1434,247615513981974117185715519494),(1435,129207314784410),(1436,1058466322915647686),(1437,134155519877308),(1439,12655457274865648074784),(1440,576514084792107040),(1441,7084346957107501006992),(1442,916148777717380262760439873586),(1443,8892389116999087431892),(1444,8634067138824709456076),(1445,120409141239986),(1446,986394433816969373),(1447,1085497268139204777),(1450,132502963167313),(1451,133055605498061),(1452,129754922918058),(1453,114363102093451),(1454,576524529481211929),(1455,1035924132972314758),(1456,1612350795918622790),(1458,14765433011),(1459,133606502260949),(1460,99517547561103),(1461,1657386792527913008),(1462,896312544523829383),(1463,129207985717422),(1464,12953518237),(1465,114363102445713),(1466,111225344855148633803726895),(1468,120960977551507),(1469,1035951624051876045),(1470,1585337444088905760),(1471,515044718053547159299254501514),(1472,1099010266179010764),(1474,3514711),(1475,70372435574809),(1476,508960090381549647),(1477,8265123235304231862305),(1478,114363102478471),(1479,10066550799),(1480,13960339591),(1481,1094506666551681237),(1482,12953452601),(1483,106393958637237965888815136),(1484,132505111371945),(1485,289712427268365160154757873716),(1486,846779544618819726),(1487,8707921672962785788108),(1488,869297544366366874),(1489,221207),(1491,133606502310101),(1493,125904550895649),(1494,53332488618016),(1496,576522881690370096),(1497,8892375604000108175536),(1499,114363102445743),(1500,542281213413427157804422217866),(1501,981886983818403975),(1502,986402130733948992),(1504,1053900593430798365),(1505,1099006967375610034),(1508,8892389113700082729166),(1509,123709823852756),(1510,96768432914478),(1511,120410818969754),(1512,132506923532469),(1513,106115489013809),(1514,1540284404378034201),(1515,12987016787981905813536),(1516,864793943195304000),(1519,2028466290842674116884622544617478),(1520,576524529883865113),(1521,113262583201849),(1522,16443449544),(1523,133056746455252),(1524,12953550897),(1525,132506990542953),(1526,174243515512653368993214625968518198509602),(1527,102814740168732),(1528,13208332681419164295238),(1529,111838699712602522761609266),(1530,1085495067505336465),(1531,102814740168758),(1532,133056746455257),(1533,16376365229),(1534,916146359717779714712833245200),(1536,130306826453197),(1537,12953452701),(1538,129756399468732),(1539,8670987648019868237962),(1540,8892398117600668303566),(1541,133057081737389),(1542,13097638680886774136866),(1543,13892796561),(1544,13892722715),(1545,120960977641619),(1547,1035947225267167434),(1548,123709555286161),(1549,70730204092622452745166912),(1550,134156190752941),(1551,12987016787981637378080),(1552,103375185313602399072010312),(1553,123709823770769),(1554,13356040359),(1555,13355901074),(1556,1008927827197239452),(1557,93696068076206599713513494),(1558,128108541042822),(1559,1094495119531794579),(1560,1085496718115152076),(1561,1540357522304155727),(1563,1085497268072095913),(1564,1094477525197996179),(1566,103366643761299),(1567,132505111339181),(1568,66498447057536491931697290),(1569,38884462676264131148999612585073926191),(1570,96218677100583),(1571,1026941125658214554),(1572,16376496189),(1573,12617998490),(1574,1085497268004839597),(1575,1950085030084952078),(1576,8265082710607321956496),(1577,98416425255046),(1578,71032804635591001771557038),(1579,1089973925906169995),(1580,788210208669253766),(1581,127007553347719),(1582,96718788228419618215272465),(1583,105557411643414),(1584,32644945066125572801159182),(1585,69518621698681120282239015),(1586,123708951314577),(1587,2089335797133173826439968242941962),(1588,932341891634372743),(1589,13651113095329869160503),(1591,1612416766616289318),(1592,576487143736950822),(1593,11437499272096421175334),(1594,29922832695026112912244742),(1596,1035941176878358592),(1598,14698496157),(1599,864753805920100416),(1601,101716571013289),(1602,124807254859944),(1603,9003105606939358675099),(1604,132506587619501),(1605,842269349196808334),(1606,2271889873847502041422045460684834),(1607,72846414698903188511539374),(1608,85768417255452),(1609,8892371100401353334960),(1610,72544035688071232769081400),(1611,8264979100320718872634),(1612,132506923630768),(1614,100953939941839588544659470),(1615,1053944578930204827),(1616,96217066496016),(1618,806229005225246854),(1619,648548035370131481),(1620,1053968764360220726),(1621,53199082445646305766228104),(1622,247615513981987629636415406086),(1623,1099010266178748588),(1625,1080970025991839919),(1626,98416626581638),(1627,71032730812578761746538634),(1628,15101198425),(1629,1058470170803527855),(1631,1053969871657287846),(1634,128657558978707),(1635,584370569769661852843879432209),(1637,131957100322997),(1638,15100223569),(1639,932341341542989959),(1640,792729753027223687),(1641,96768768532615),(1642,8634058125027579388042),(1643,8633913992795529773222),(1644,1053944579802652841),(1646,3246996296128092782662),(1647,120409073991837),(1648,106115422945456),(1649,8892357587952868196564),(1650,134156593750204),(1651,12322861933837510909966),(1652,11585037196439035723823),(1653,990912328639144093),(1654,1540287703315791951),(1655,131957033541800),(1656,13355929156955920621615),(1657,1099008064873668765),(1658,111225898279994890541080593),(1659,12482977850),(1660,8855378519866314449039),(1661,131957033410728),(1662,80273610948697),(1663,1080981022584717456),(1664,120407731691654),(1665,128649974784089),(1666,128657893703769),(1668,96768768655499),(1670,128104850071694),(1673,1080977166776803382),(1674,869293696008462390),(1676,564568667813847565138505597096),(1677,1103507266723184821),(1678,4722659249284238802973),(1679,1080994218401956011),(1680,1103488024195801264),(1681,869293696008462448),(1684,8264843959346414444571),(1685,13208386729564038815782),(1686,539804122564168692977491443744),(1687,8892393607402762928297),(1688,13208337187767436369967),(1689,16175112368),(1690,579425459663898580501503492230),(1692,7084252339176946802713),(1693,1035924683063902376),(1694,11745337483),(1695,8707921672960638042284),(1696,131951060066320),(1697,4722803380417313579025),(1698,11745280145),(1700,1058466322848489614),(1701,1053968764226060393),(1702,8855283929978474725434),(1703,8412584591307564245134),(1704,1058472370161959051),(1706,104580717454789895864631322),(1707,109412029908202684592807978),(1709,103366643605651),(1710,8633923006042299809964),(1711,132505916629165),(1712,124806650757288),(1713,1026919682631073959),(1715,886435798775263854489156403279),(1716,1693417239149862968),(1718,1540294300586418198),(1719,8929305124241470292145),(1720,11437499272096421175318),(1721,601709589665870997346227699912),(1722,103916332499115),(1723,98967590600728),(1724,1053941280395296874),(1725,1026919682631098536),(1726,927840490828922958),(1727,1035941169227751463),(1728,8265123242997524987979),(1729,122407429003680743806222365),(1730,8892141388229699272872),(1732,103915124400186),(1733,1053944571010342955),(1734,67707889381477186628796509),(1735,564568365803622983227350941789),(1736,1008905284121591904),(1737,1008892088102420513),(1738,85771571437601),(1739,8855274888140710928435),(1740,53332220182560),(1741,70729023428980979902242951),(1743,1630433370859986986),(1744,1085495067438088337),(1746,14698127495),(1747,100953940049995798590119950),(1748,1396148323769171987),(1749,9039990092836063838415),(1750,869298091907473549),(1751,508942495712018449),(1752,106115489980561),(1753,12953428113),(1754,869297544500707496),(1755,2892057),(1756,827016490278295039179135508494),(1757,12617998493),(1758,93469629595694),(1759,15089887043596923011106),(1760,11745312913),(1761,1914089222441812010),(1762,1058466873409659027),(1763,73148867577806466470805677),(1765,1058466322915647623),(1766,12953542813),(1767,123709555335313),(1769,1026944424595398801),(1770,8634112174271025766570),(1772,123151812526112),(1774,104579019863388327766515738),(1775,8892357585753777610928),(1776,15101296852),(1777,103371644061172647422713878),(1778,1026944424864088209),(1779,4722884429816101527578),(1780,981886983818403991),(1781,1085469777194246313),(1782,8892199940522480361641),(1783,131951865372700),(1785,131953878638650),(1786,133604958503069),(1787,132506923434160),(1788,132506252443793),(1789,129206173704365),(1791,13651108587333000847410),(1793,1085494517682217105),(1794,38689426612764127604891659),(1795,8855085735304879267855),(1796,532537),(1797,12885368887),(1798,508942496047685664),(1799,96719378807960052785602592),(1800,2744448),(1801,123314123386407213708361757),(1802,206716776783960),(1803,1360181098864492558),(1804,67706708663723789920976928),(1805,15369371760),(1807,508942495712141344),(1808,1693410641006043191),(1809,1612345298024783910),(1810,1094480824873951386),(1811,564566249851293671611146838159),(1812,1085497266461343889),(1813,810742502201499705),(1814,810742502202245148),(1815,133056679125165),(1816,1080962878159519856),(1817,13651108582384392953911),(1818,436884901942657053),(1819,122407096840672632358789126),(1820,8043645193034236928064),(1821,1080990368231456839),(1822,8855365002463449587776),(1823,108203104088588605979025455),(1824,133057081778349),(1825,124807523311784),(1826,1085492317719601329),(1827,1099010266178789557),(1828,8855491099955487432747),(1829,1080963428250927248),(1830,8855364976073895190575),(1831,932341339932147846),(1832,1080969471202172961),(1833,981883686357368922),(1834,1085496718316282025),(1835,188029843734610),(1836,1693479911312261174),(1837,106393072833234457305251872),(1838,8929309619595565826229),(1839,6641602578040792817697),(1840,102261091672122),(1841,837748702038147105),(1842,1080949679992872993),(1843,1693479916144566326),(1844,8892389113697733558444),(1847,8265123232005697019962),(1848,13892821131),(1850,15101198536),(1851,1080987619453108368),(1853,1089994817835270301),(1854,1013431425616576576),(1855,2312442310330272334883283488047144),(1856,8486484144393913065499),(1857,123157785288762),(1858,15435874393),(1859,123709890822172),(1860,1558357077675171866),(1861,1008905284121591897),(1862,104576031414278396255363101),(1863,128657961525405),(1864,123158188392481),(1865,1008911882129981473),(1866,105559626555456),(1867,1085494517749383337),(1868,1532061),(1869,12953485485),(1870,1080966725309087856),(1872,120410617389210),(1873,103372086837123639960862742),(1874,203417369329699),(1875,8929309628393403662510),(1876,72846414743955678869184710),(1877,1085494517749588141),(1878,8892389113697934983342),(1879,7600923335263932358715),(1881,8855419053355559501905),(1882,1089994819580403885),(1883,12953485469),(1884,981890277923299383),(1885,11437814574651831443511),(1886,8966171587495073554639),(1887,11437445232199360462895),(1889,11437499275394888933414),(1891,113809789468807),(1892,13825155150),(1893,125359426855099),(1894,1080943082922844193),(1896,508942495779250208),(1897,916148173254470455440685531186),(1900,124825907931286049741266966),(1901,16175112241),(1904,132506923376816),(1905,8043428983966091452445),(1906,96718788444595699669467183),(1907,131955220815950),(1909,131956026122330),(1910,123159127793742),(1911,1008905284121591937),(1912,8892339555959487996033),(1913,128657893892202),(1914,8264843959344669401113),(1915,123159933100122),(1916,1085495067505336493),(1917,131956831428710),(1918,1441222253865205792),(1919,1035907082286850064),(1920,73450656103665879947215002),(1921,73450877460084016599351430),(1922,1085463728806281351),(1923,1085496718249230524),(1924,8634112156672665083962),(1925,31133455813275349930074134),(1926,1085492319867273425),(1927,27808651491857247890653213),(1928,12953542832),(1929,70375254392864),(1930,91277847448039477437923375),(1934,1932087675817869326),(1936,6510313552),(1939,120959232581789),(1940,14765531293),(1943,96768768655505),(1944,73450914353572713774268550),(1946,1035883993750577181),(1947,8892389116999087227068),(1948,235851150409750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543850 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae46958a8f063d 0xc325866c8aab 0x1ebc55983370aaa 0x1834670837d1472) (w 0x289c2d281f50b6e 0x1d1a2c8c031054a 0xc3d2895f0912 0xd3c3338ab31606)) (q (w 0xc45138ef305b2 0x16862f0855d0506 0x2acc3258b030005 0x1ebc2d08d5d0ce2) (w 0x68c16c824d1472 0x17845138283060e 0xe8433f85910c2e 0x10fc235846513b6))) (q (q (w 0x157477683a91de6 0x6722d0c031054a 0x264c55e8cbf0396 0x7a42e188db0746) (w 0xbec4af81071566 0x16442d086530006 0x3bcc1d4867f060e 0xc41d08283144e)) (q (w 0x10fc235846513b6 0x357221fc55d1dda 0x167451c4591869e 0xc321846b0f22) (w 0x1d6c33885e10aee 0x8a4777835915d6 0x3bb40188a271de6 0x167633f843f0aba)))) (q (q (q (w 0x257c083830703d1 0x3bba0f4ca270506 0x1686018835d06b2 0x1684647859d1565) (w 0x157416c824d087e 0xed40e785a2887f 0x2a941d08c5b0b6a 0x3bdc2948b5713fe)) (q (w 0x187c2b78a8303d2 0x168421f8eed049a 0x2f4c17941cf8aba 0x1bbc381895d03d3) (w 0x2f0c24484cd0eb2 0x6ec0838eef0c9a 0x194c51c895f09c2 0x168451382d90752))) (q (q (w 0x13862ae82830062 0xc0e787691565 0x168416c824d09c2 0x186a0e7c0310aba) (w 0x16d41da81e583ca 0x138629489f1154a 0x2f0c0fa84b31765 0x69c335866506fa)) (q (w 0x2f0a2cec031054a 0x186455284bd0966 0xa940d386530b3a 0x155455944b38062) (w 0x301467081bb066e 0x16cc2d281f51472 0x289c5a78c370c32 0x3bda2aac031054a))))) (q (q (q (q (w 0x28e4270895f0772 0xbdc5598b030506 0x1784335837d1aba 0x68c5138ef30aaa) (w 0xc01882a5034e 0x10fc0e784b30ade 0xea416c855d1dda 0x265425f41cf849a)) (q (w 0x23c141c25b0dda 0x6ec22284791652 0x10bc01843b9944e 0x2bf424c8ef6887f) (w 0x1e0c3258b010c82 0x16942dc8d31080e 0xa940d38a270c36 0x3bda203c5890062))) (q (q (w 0x122424c8cdd07ce 0xee4325864112be 0xea41d58407088a 0x69c77981cf05b2) (w 0x16242b9843f0bc2 0x12244af8cec8773 0xc41528552880f 0xd3c1dc8ab28967)) (q (w 0x28e21dcc0310966 0x17321dcc3b90ca6 0x1a0421944e18f52 0x2a4c6554433953a) (w 0x23c594838303e6 0x3a5c2228433010a 0x15a477b8a390b6e 0x264457285cb15fa)))) (q (q (q (w 0x2acc15c831f0e16 0x289c19b834f06be 0x7ce01882a50346 0x15a412d8a9b0b95) (w 0x7cc25944338376 0x17841dc80030ade 0x3bcc0e783a9087e 0x30144f8857683e7)) (q (w 0x24821dcc5a113fe 0xdf455982f70572 0x28e465f81b105f6 0xf3c2d08a270866) (w 0x13841f38ef70772 0x3bcc0e783a9088a 0xa0a1bec1f30062 0xc3298a390376))) (q (q (w 0x1114513863906fa 0x2aca141c1cf0752 0xbec0d884fb0722 0x15bc2198a390b46) (w 0x1ba432689990006 0x9b414f82571dde 0x289c141866f045e 0x3bdc1dc83cf0b42)) (q (w 0xea422284e107ce 0x7cc0188ef3039e 0xf9c77b83b907b2 0x73c1d4844509c2) (w 0x1902117c1f31de6 0x3be4777864d080e 0x277c3c28d310b4a 0x10cc12d80030dd2)))))) (q (q (q (q (q (w 0xea42b98a390376 0x289c77981cf05b2 0xa0e117803103e6 0x1c00580eb0ea5) (w 0xc9408e850d01ea 0x194c55980030572 0xf8c1f38ef705f6 0x1b9c4cf8b010b9a)) (q (w 0x186c5fa826d04ae 0x109c1d4824d0b6a 0xc45138ef3039e 0x13e21bec283045e) (w 0x15dc1c8c50f091e 0x1d8c12b826d0c32 0x17343cb87950dde 0x39042cd43b987ce))) (q (q (w 0x187c1dc8ef713e2 0xc477981cf0752 0xa0c2c1837d03e6 0x8be14180bf045e) (w 0x23c2a982a91651 0xe4433942838062 0x397477b83e70006 0x3bbc7798a630eee)) (q (w 0xdf601885a1053e 0x190c6ae8ac11565 0xdf451c85690cde 0x289c77982d9049a) (w 0x9b412b86e7143a 0x3bbc3bb80030752 0xa0c11785e1053e 0xc40f985a1039e)))) (q (q (q (w 0xae46ae8ab286fb 0x170433786430c52 0xc1be8445132e 0x3bbc3738a810eee) (w 0x934136829f04ae 0x289c77982d90752 0x1684141822f0bc2 0xdf601881cf03e6)) (q (w 0x39043378d211ddd 0xe4630f80310b42 0xc3bb8a2b1ddd 0x8bc2f0837d0722) (w 0xc40f985a10506 0x16ac01841f3839e 0x5ba1bec777045f 0x3405a83918296))) (q (q (w 0xaa414f800f0012 0x149429b82fb06fa 0x93401886730eee 0x119c729400d93fe) (w 0x279c0478c6107ce 0x135a007cd790022 0x19343ad87a501de 0x9b41548497001e)) (q (w 0x27fc01882d9049a 0x7cc00685f70bc2 0x29f2006c1cf084e 0x14bc3d2849f01de) (w 0xb64326875b1676 0x3411781f30062 0x3be09382e6801b 0x18e421380c309b5))))) (q (q (q (q (w 0x17dc12682d91aba 0x73c0f985530552 0x193c1cf422f8062 0x3574007822f1676) (w 0x17d42a9826d0552 0xc42c285e10bee 0x73c21382d9049a 0x1942007c00d03e6)) (q (w 0x7cc573866f0eca 0x36006800f0062 0x276c6fc846709b5 0x394a007c427049a) (w 0x143c292866901de 0x35e44f38e2d001e 0xd3c1af835d06b2 0x7cc0e78031001a))) (q (q (w 0x26bc5898d2e801b 0x69c0f9852f0cd6 0x3e018800d054a 0x109c1268df909b5) (w 0xd7c1a781f3039e 0x7cc233800f0062 0xa007c00d034e 0x3c2a940ef9ae6)) (q (w 0x36018800d054a 0x47409389b91dd5 0x114593400f947a 0x2c9a0f9c031039f) (w 0x8be0d681a70356 0x1c244dd89991385 0x3c173c3230e16 0x125c6f9822f0752)))) (q (q (q (w 0x28f40188e8f1bde 0x13043298efb0376 0x2b542a9437d801a 0xc018837d066e) (w 0xe7e3268e4686fb 0xe7c1dcce9b164d 0xdf40018031001a 0x7c461385a286fb)) (q (w 0x6c40dd83831df6 0x26646b882f505ee 0x47407e83250e12 0x2144b6816f02e2) (w 0xae430f856f0752 0xb640d185911be6 0xc4260837d049a 0x19f41ed43cf801a))) (q (q (w 0x9b41c182f71ae2 0x1c244dd899904ae 0xdf426083a90e16 0xb640d185911be6) (w 0xf3c0068031049a 0xf3c0078324879f 0xae411783a91bde 0xb640d185911be6)) (q (w 0x13041be8031049a 0xc40d28e7b001a 0xdf430f800d147a 0x7cc1708dc685b3) (w 0x81c51e803106fe 0x2c9a170c0310702 0xea6018835d06b2 0xea41be861f05c1))))))) (q (q (q (q (q (q (w 0xe42006c00d05b2 0xad419042d992da 0x19f440f42e1867e 0xc41ac855286fb) (w 0x15d45898a628723 0x2f443bb8ae7135e 0xbec40f8e690bda 0x6b40d4824d0cfa)) (q (w 0xf3e0188359001a 0x6b45e88787135d 0x122479c43d9801a 0xb5c17986410e02) (w 0xb5e018837f05ee 0x174460b8f0b1dcd 0x194c77d82d70ace 0x287c001864d0eee))) (q (q (w 0x135417d81071be6 0x3bac68c8def1832 0x14942978537135e 0x340d681a90a1e) (w 0x392c26083cf06b2 0xc41c8824d07b2 0x392c1ac81ad1bca 0xc41c8824d07b2)) (q (w 0x176c1f1888085af 0x32e450f43918bb2 0x14dc4a781071bde 0x19c40018eeb0a1e) (w 0xc40f986531676 0xea40d681a9049a 0x3bec24b8df3079e 0xf6416b84c10376)))) (q (q (q (w 0xb5e01883b903e7 0xc46b08db51cd1 0x6221dcc00d049a 0xee40d5829f06ba) (w 0x7cc006803105ae 0xb5e2878ad283e7 0x9342a982a305c9 0xc400681f31caa)) (q (w 0x41c4cc86228773 0xc57d82b90e12 0x37cc0d38653001e 0xcdc260837d092e) (w 0x39541dc835f1bde 0xee6018800d03e6 0x13021e7ceb70061 0x6408d43d9860e))) (q (q (w 0x15b42c785930cb2 0x231c34880f70d9a 0x252435f867d11fa 0xf6417986ff0e02) (w 0x6ec0ea800d0b7e 0x130415c82b1031e 0x1c4200cc1fb0406 0x3b9c2b386ff1292)) (q (w 0xbdc611864105e6 0xe0c297864b0962 0xc4151855b0bd2 0x6ec0f981a70346) (w 0x75626083b91df6 0x35040ba801905cd 0xabc15c800303aa 0xee477d81bb142e))))) (q (q (q (q (w 0x37cc00783370982 0x37bc0188b11069e 0x7cc0d381a5079e 0x1d4200cc4c1020e) (w 0x1aac0c486b7069e 0xdf20eac1a7054a 0x7cc1dc81d50032 0x66006824d0062)) (q (w 0xe8420c85951309 0x19cc67284bd1e6e 0x39542d085ed13fe 0x64018800d147a) (w 0x1bbc4c8815683ab 0x111413687b50f66 0x36ac776828314c6 0x19cc25e81d50b6a))) (q (q (w 0x33942f689ff0312 0xc40068e550b42 0x2aca0abc019147a 0x289c31482b9092e) (w 0x1ddc0018ce50c86 0x27fc0c4829f1dde 0x17b40188e550b42 0x55c00c8a3d001a)) (q (w 0x55c2b3839082af 0x36ac2228eed0506 0x12f40ea85b514c6 0x19cc0c48ce504da) (w 0xc472a85a113fe 0x6451e800d0bda 0x140c27e8ef682af 0x1b9c5018a1d023a)))) (q (q (q (w 0xa944ae853f1a7e 0x3394287826d053e 0x9344ff86730312 0x28e42f68031144e) (w 0xf8c56581f902ae 0x3400c8a3d130a 0x7541a78eac83ab 0x28f4006824d0062)) (q (w 0x19fc41941d58032 0x1d5c27e41f38032 0x377c77b81270646 0x125c55985810a1e) (w 0x1e2c35182a5066e 0x16942c787890ec6 0x342f68e43169e 0x159c51381bb147a))) (q (q (w 0x7cc0ab8a3903aa 0x7ce018801906be 0x31440478e170bb9 0x11e45528b291dda) (w 0x1bbc0f98ad70c96 0x3b842d2858f0f16 0x390c1528875169e 0x6ec51e800d0bda)) (q (w 0xc400c8a271472 0x7542ba85810ace 0x1ddc77841f382ae 0x16042ba81f30312) (w 0x28f42f6815703aa 0x36018800d0032 0x3400a82771479 0x32cc59340198062)))))) (q (q (q (q (q (w 0x154c14c828b0522 0x55e018800d002a 0xa445938ccb06fd 0x542a982990516) (w 0x73a0eac031001a 0x154c14c828b0522 0x73e018800d002a 0x16340c5857b1669)) (q (w 0x1e1406082f3104e 0x1cfc35a8703143a 0x12fc1d587450e7a 0x1cd400186531df6) (w 0xdc41f483e5020e 0x3b9c60380010ace 0xb64042825d0166 0x49c1bf82f703fa))) (q (q (w 0x26bc6f783c102ea 0x19c4775850f0a6e 0x152c0ea81cf1676 0x350411784c104da) (w 0x37cc00c837d052e 0x542a9829902ae 0x28f200cc031001a 0x30600c8ddf0a4a)) (q (w 0x3400a80b300d1 0x3040d38eee80d3 0x641ac835d0a4a 0x194c77d40c18062) (w 0x3b9c0018001097e 0x264452480b31c66 0x176438587090ace 0x7e40348323010a)))) (q (q (q (w 0x79c641800f04d2 0x8bc1d48def1dd6 0x3041c1835f066e 0x37c2a580190cd6) (w 0x6018800d002a 0x34cc6f58c931475 0xc41a7800d002a 0x37ca007c0190cd6)) (q (w 0x641a7800f0002 0x28f2000c0310706 0xe0c0008eef1bd6 0xd641ae800d002a) (w 0x60188019069e 0x28f2007c62f0005 0x276c566834f1bda 0x3400a835d0002))) (q (q (w 0x1a6018801906b2 0x276c566834f1bd9 0x641ac835d0002 0x306018800d002a) (w 0x9a405980a11ced 0x3041c18b1f03ce 0x44ed8acd00d2 0xd64006801506ba)) (q (w 0xea2000c0310032 0x4034c2990522 0xc400c800d002a 0x3403480148003) (w 0xe0c034c0310032 0x36141d440c18062 0xd641ae800d002a 0x30206fc0310032))))) (q (q (q (q (w 0x400c834f19b2 0x3400a806901be 0x50c50040018062 0x66000867a801b) (w 0x1a617a80318e06 0xebc3908bf1018d 0xef410589c90dbe 0x44d5878507ce)) (q (w 0x31e0a487a28183 0x3b206fcc390005 0x20320a4c1070026 0x135426641578026) (w 0x7560008ee4839f 0x2ec20f9c00112c9 0x352c48541fd8002 0x407e8adc8417))) (q (q (w 0x3bfc0478d7e845f 0xa0e70388d684ef 0x13a45f08ae31681 0xb1400142e78002) (w 0xdc63268002858b 0xa1bec6410005 0x25cc00143918ae2 0xebe30f856e8753)) (q (w 0xa1dcc6370005 0x18d400143cf8c7a 0xde6000837887b3 0xb2a1b9c00106e5) (w 0x42ab42cb8c3e 0x101e325800287cb 0x198a219c0010cc1 0x432e443f8002)))) (q (q (q (w 0x127e000865e892f 0x128224cc4990005 0x127400144a18c3e 0x12ce31f8002893b) (w 0x181a260c0010c11 0x42ac44db8002 0xb1e163800289c3 0x182a1bac00106e9)) (q (w 0x187c2ba44fb8002 0x14fe30f88428a1b 0x2b722a9c0011681 0x45c345558002) (w 0x156600089588aaf 0xa2adcba70005 0x187c5f3455d9726 0xe36000838c8adf))) (q (q (w 0x76a2b8c0011279 0x44d541db8002 0x15de00087d68aeb 0x1f7a2c1c0010fb5) (w 0x45ae458d8002 0x164e5b380028b23 0x1bc22cdc61f10c1 0x30bc001459d8c3e)) (q (w 0x16ae30f8bf88b43 0xa1c7c001071d 0x187c62b45b78e0a 0x16f60008c5c8b73) (w 0xa2e0c61f15d1 0x417145c3990e 0x174e000894a85c7 0x34722ecc87b0005)))))))) (q (q (q (q (q (q (q (w 0x187c60545dd8002 0x179e00089388bbf 0x35ba05ec61f0179 0x455f45fd8c3e) (w 0x181e00087068c0b 0x249a304c0010f61 0x4256460b8002 0x18360008c70895b)) (q (w 0x1baa307c0011c29 0x43ec46238002 0x18c60008e5a8c5f 0x379a319c0011285) (w 0x427846358002 0x133e00084ce89e3 0x390231bc61f1c5d 0x431d463d8c3e))) (q (q (w 0x18fe0008ad88c77 0x3a8a320c00110c9 0x187c753464b8c3e 0x109630f84248c9b) (w 0x3ad2327c61f0ee5 0x433c46518c3e 0x19560008efc8ca7 0xa32ccf010005)) (q (w 0x187c3a6465d9e06 0x105600084148cbf 0x1b5a330c61f0f45 0x417c46638002) (w 0x1996000886e85f3 0x912333c7a50005 0x43e742458002 0x19ee0008e0e8cf3)))) (q (q (q (w 0xa202c4050005 0x451f467d8e72 0xef600083bc8cff 0xa2340c00115e1) (w 0x439d40298c3e 0x1a1e0008b7c8d0b 0x17e2345c00114d9 0x187c5a245f98c3e)) (q (w 0x1a8630f8a568d3f 0x1882354c61f1451 0x187c48d46218c3e 0x1af60008e188d6b) (w 0xa315c0010c55 0x187c07a46c193ea 0x1b0e0008d2c81eb 0x24fa366c61f0fa1))) (q (q (w 0x4d400146d58002 0x1ade35b8002826b 0xa36bc75b0005 0x407146df944a) (w 0x1b9e0008cf481c7 0x2f820b4c00102d1 0x456146e98002 0x1bb60008e048dd7)) (q (w 0xa090c0010241 0x389400146f19bea 0x1bfe0008a328def 0x2e5a043c001010d) (w 0x437e47058002 0x33630f80cc8dfb 0x237232dc0010cb5 0x3cc400147078c3e))))) (q (q (q (q (w 0x1bd600086f48e13 0x350a385cebd0005 0x45f6470d8002 0x78e30f81e28e43) (w 0x3842393c0011e25 0x187c20947358002 0x10ae000842a8827 0xa000c0010895)) (q (w 0xe7c001444b8eee 0x31e30f80c68007 0x38a1cfc9691159 0x4e4198461f867a) (w 0x28742bb43318bb2 0x1cee0bd8b0c8e73 0x2d7a39ec30101c5 0x1cfe00280a7043a))) (q (q (w 0xbca3a0c3011015 0x273c6b847458062 0x382433147478e2a 0x1d3615c85548e97) (w 0x6a41138b65065d 0x19c42fa8d1a8e9f 0x222a2fac1ad0ce6 0x15a46e147518d02)) (q (w 0x137446d47538b06 0x1d463a888968eaf 0x22a23adc38d0e29 0x18aa2e9c8ab0ba6) (w 0x1a8c15a8ce905aa 0x169c69542d58032 0x22a471f88848c57 0x143c2a947619156)))) (q (q (q (w 0x221c15c86a88ed3 0x1dae71f88868d53 0x1dce4518e6f0aa5 0x1dae45d876b1179) (w 0x22b44518683113d 0x1dee15c81688eef 0x199c3c1c6430ae1 0x13ae29984ea8f13)) (q (w 0x22623c5c1270829 0x152c27647918d06 0x308c65388088f2b 0x1a5c39683a51116) (w 0xc8c36382bd00ba 0x146428b81510c0e 0x22143c581270a1e 0x2224422889105f6))) (q (q (w 0x6435181f30ec6 0x54443e888682a3 0xa1c4ec889882a3 0x1c5432a803d04da) (w 0x54428cc809071a 0x1e5444784570046 0x7cc5c283f91052 0x22623cbc4d5111a)) (q (w 0xcf42878e0d1bf2 0x26c5fb47a38f16 0x1e8c442817102da 0x1e5c3f48d45002a) (w 0xfe4011815101fa 0x13540f98b8508ae 0x20a43ca888f111a 0x20244d6888a8f2f)))))) (q (q (q (q (q (w 0x8c42288911846 0x9fc2d880708f47 0x262c35688990c76 0x11140888bdf1116) (w 0x4040b88563010a 0x222442288911012 0x3f41c686b109aa 0x1b1c3d187e90046)) (q (w 0x49c287851705c2 0x221c17d88850f16 0x115c01181510f2e 0x2e143b186a307f2) (w 0x135444681f30032 0x1c63ca888f1052 0x44628384b10b39 0x223c292803d1011))) (q (q (w 0x260a0a8c0710f2a 0x149408888930a0a 0xb863ca888f00e2 0x2024414817702a1) (w 0x2ac404d8e7682a3 0x211c0b88b1f08ce 0xb84284806d027e 0x1c429281111126)) (q (w 0xb8607e8795111e 0x9b412f80470191 0x33fc26083590136 0x2cec5c088990faa) (w 0x1ad423389dd088a 0x28b409f88470db6 0x221c26684890a12 0x7cc0a887a1170a)))) (q (q (q (w 0x18c2f08425071a 0x135444986510b56 0x223c03885250222 0x3ea023c2e10f2a) (w 0x3102031c3a10846 0xe6c25d8a8b1c4e 0x158c0b7816d00c6 0x18e0998527163e)) (q (w 0x91c02f80c50101 0x17e0b0816302d6 0x1b1c5ef8ab11115 0x40402f811d10da) (w 0x132c266802301fa 0x7cc2478b850ec6 0x22441cd84a30976 0x223440484d5108a))) (q (q (w 0x11c2b1889300c6 0x17e4ef85748047 0x8c5e5407187f2 0x3cba011c0470a6e) (w 0x223a062c1c90526 0x1e6c4d7882902f2 0x111479040c99126 0x2dca080c50f01f7)) (q (w 0x4045c4888b076a 0x22642748461112a 0x2dc41af891705ee 0x5e444387e91052) (w 0x32428781850306 0x2fc3e08e668223 0x22641ac838d06fe 0xf743cf808d04be))))) (q (q (q (q (w 0x36cc60c8477008e 0x5dc0ba88870fd2 0x44444785371052 0x20240648395072e) (w 0x118444a408d9126 0x153c2b3837c8193 0xeac2d383830ab2 0x2fc36b88951a2a)) (q (w 0x12c42ad82fb0bc2 0x226422280470972 0x158c2f482631116 0x221c4478c231bf2) (w 0x224c414817702f2 0x3452088c809011a 0xd7c5b88381123a 0x226405f80c882a3))) (q (q (w 0x37e426a80230652 0x221c0c2888f064e 0x444404808d02a2 0x2dc40468f268193) (w 0x2344388886811b 0x2022046c0c90fd2 0x1fa4046882902ea 0x11f43cf408d8192)) (q (w 0x211a064c9a70a42 0xca204bc0970136 0x225442085a70226 0x8c05f838d0f82) (w 0x21cc22284811132 0x13f2088c8931ba6 0x4141c48435171e 0x19fc245849101fa)))) (q (q (q (w 0x21144488c330756 0x1d8c5c289951012 0x222a0a8c89503e6 0x21cc05f815116e6) (w 0xf041e88527111a 0x4442b1850f1cea 0x4464498dd30046 0x1bc428c835f110d)) (q (w 0xc9c061802308d2 0x4443f4808d1126 0x5442a8888a82a3 0x32b421a4161912a) (w 0x2e140b88ced010a 0x7cc07e8105132a 0x14d41e083ab0cfe 0x202444988451122))) (q (q (w 0x582082c88d09aa 0x2fc44a81050e6a 0x4160a8888b0046 0x23c0b0c11910d5) (w 0x1fa40a8888b020a 0xc9c44980630222 0x44626e8552820b 0x22d20a8c54b13d6)) (q (w 0xa7c4f58111161a 0x14b4287826d0542 0x27c42fb85b30a4a 0x2fc11f41638356) (w 0x58c3398241048f 0x23c31141638bee 0x98e136828f002a 0x228a170c11d0c69))))))) (q (q (q (q (q (q (w 0x10b4071817f08ce 0x24121cdc89d1056 0xae430488bd1d7e 0x5400c87030736) (w 0x6ac2868c890c9a 0xd8c1a983370c7a 0xdca1dac1630bbe 0x1c7c00a830300fe)) (q (w 0xc3a03fc6a30e06 0x642ef83370482 0x6403f830302c6 0x1fe0b185df066e) (w 0x22f430485970029 0xcdc31e82b900fe 0x17dc1da86170476 0xe6c0b185df0482))) (q (q (w 0xd4c19b863d0356 0x1fe0b185df06c6 0x8ec187c5950bb5 0x1fc1da85f70c2e) (w 0x1fe0b185df0482 0x2e143e083f91275 0x5246b88701139e 0x30a20b1ce9312be)) (q (w 0x1fc0b1439b86c6 0x58e0d583851456 0x17dc2ef839b0add 0x310c451439b872e) (w 0x28402643b59e42 0x546268aa1013a 0x11145fd850f076a 0x27ac1508e290c32)))) (q (q (q (w 0x1fc2fb81a319e6 0x190c0d583851456 0x6ac1c2839b02c6 0xd8c2ef404d80fe) (w 0x187412085de82c7 0x12dc27583a107ba 0x2fec2fb81ab0ece 0x1360d4804d0a7e)) (q (w 0xe6e0d483530985 0x8ec64c830f047d 0xe6c02685df0482 0x257c5c5404d8bee) (w 0x98c05f88ec861f 0x24ac21984dd0fe6 0x13742b843b58aea 0x109604286228847))) (q (q (w 0x298c246844111da 0x152421183a1154a 0x101c32181ab076a 0x9b402685f70cde) (w 0x14ec14f828f002a 0x13412385f70ce6 0x91a14fca2b13d6 0xa7e026829f0542)) (q (w 0x2c4c2b284d50ae1 0x19bc3218407053e 0xa7e02685f70356 0x156c1dacb130c31) (w 0x90418785f70356 0x13414f836306ba 0x28ac705404d80fe 0x55a026c04d053f))))) (q (q (q (q (w 0x3c54476430f830a 0x2c3478a88ba8847 0x22d4173880c8917 0xd8c2fb86730a6e) (w 0x4841234363809a 0x58c02683630606 0x58e4a485828243 0x28ac09043638b1e)) (q (w 0x198c0a888b48243 0x12de741877282a3 0x22c4417861f113d 0x19e419e89448973) (w 0x20ec45e88ab024e 0x84469d44bb91c6 0x38c44e44c38346 0xe6c216833709d7))) (q (q (w 0x28ac02685f70bbe 0x13418186788a0b 0x145e28280190e3e 0x2b2c33786430d51) (w 0x91431a81f9066e 0x17dc28b88b3024e 0x1414286807f1456 0xcdc18180e28a0b)) (q (w 0x134282882d0bbe 0x274a282ca2b0242 0x6438f80e31cfa 0xc0c73e89f68a2f) (w 0x145e2878bad0a2e 0xc0c032c0651165 0x145c5fd8643093e 0x185c2d984450b4a)))) (q (q (q (w 0xcdc1208c3f15f6 0x1342fb83190bbe 0x24ac00c86a30242 0x145e515807f0aea) (w 0x143c64984e11145 0x263424f86430cda 0xdd438c871d1256 0x185c2d2842d113a)) (q (w 0x146669488da89c3 0x30fc222851709c1 0x177c1cd83370482 0x1342fb81ab0a0a) (w 0x91e123839b9456 0x30a420f80bf1411 0x19bc25e853d0736 0x91c120867300fe))) (q (q (w 0x8fa123c1210bee 0x138612381ab1926 0x1e415b808b15e9 0x13f431182630406) (w 0x122c4ae81550642 0x20b403288bb0fda 0x1a8c50e884d1166 0x15dc30586ef0d8a)) (q (w 0x484026807f0032 0x54150826d0a1e 0x1e651584e1051e 0x1e40d58eab135d) (w 0x156c0d58b13048e 0x1e61cd82470bee 0x1e433982410769 0x91c2fb855b0356)))))) (q (q (q (q (q (w 0x10b427540798736 0x24ac5f5849e8117 0x19bc0aac6430aea 0x13403c808b06a6) (w 0x6ac2fb855b1626 0x382c515839b048e 0x2c4c0aa40799456 0x6ac339866f097a)) (q (w 0x382c2fb8079066e 0xa7c0a8408b9456 0x107c30c826d0542 0x143c25e808b0a7a) (w 0x1e419b86730cde 0x1fc02681211456 0xa640c4404d8bee 0xbc401082ee80f3))) (q (q (w 0x33947228e688043 0x1374230407f9932 0x10545d185548117 0x48640582b91026) (w 0x4820a8c2711c9d 0x21dc5b8808d05ee 0x2282090c81902ae 0x5562aa80710572)) (q (w 0x228a120ce631145 0x2aa40aa8d7109be 0x23408380190e06 0x14dc296812105f6) (w 0x45403842478a1e 0xc46b88eb904c7 0x484749808d0292 0x14dc123850f0a5a)))) (q (q (q (w 0x61477a40319d32 0x48469c88b48243 0x3b4038412182ae 0x5d43f68c1909aa) (w 0x20b44068e7d12f6 0x55e01881210a96 0x13e440183891021 0x42c083857b0c8a)) (q (w 0x18ec2b887630212 0x91e24781f300e2 0x32c545806102d5 0x28c12340618486) (w 0x135473a83c100c2 0x159470483df0aca 0x11dc04680410242 0x285402081211756))) (q (q (w 0x14cc0ab8bab135e 0x143c090852f0a4a 0x2e8c03840618062 0x143c2f484d5082a) (w 0x1d7c08a8a1e8197 0x181a08ac127020e 0x279c09382b91892 0x161c2c288371b6a)) (q (w 0x23401881ad034e 0x32e06580611b66 0xbec183810702a9 0x237c40985e909aa) (w 0x1494030808d0196 0x20c40ba88128197 0x4543f541558fe2 0x143c0ba808d05f6))))) (q (q (q (q (w 0xc4292815500c2 0x41c1318554822b 0x45417d882b0572 0x32c0aa8061011a) (w 0x202a08ac0310a4a 0x45440082fb0f16 0xc428780cb02aa 0x1552065c52500c2)) (q (w 0xd641bf811585ee 0x29820abc08d02ab 0x397c3cf846d08f2 0x41c41582b902ae) (w 0x20dc04682fb1922 0x143c1cb839502f2 0x90e03080311b66 0x397c6b882a31729))) (q (q (w 0xae43ac81570e06 0x3244083882b07f2 0x90c4f8883105f6 0x36cc0468179106e) (w 0xe0a0abc0610062 0x364208ac2a3022a 0x228c15c811502aa 0x36cc04682fb020e)) (q (w 0x456065815700c2 0x3f44af87d30c7d 0xdfc48b82f70aaa 0x3ec3cf4155902a) (w 0x14ac0aa83591cbe 0xae43c588130a52 0x205440082fb1016 0x2342878db3022a)))) (q (q (q (w 0x18603080310196 0x32c0308d951b25 0x5f471640318062 0x5ec71640618022) (w 0x3082065cb2d0022 0x8c27640fb891e 0x45668687b68047 0xdac0fc8c4505dd)) (q (w 0x15d44cc8afb048a 0x55615c8577133e 0x29c0568b311341 0x5f6247858c82af) (w 0x2344458791111d 0x91e0838d708487 0x16e2131c50f0c61 0x3b441ed42718282))) (q (q (w 0xa7e2aa814901da 0x23444787690079 0x9845ce42a1910e 0x38a130c13d187a) (w 0x2cb47158d631756 0x98419b83511b12 0x73413883190326 0x32d443c41938392)) (q (w 0x32da0e4c271027a 0x7240cb819915be 0x86c35985310166 0x1caa0e4c19304e2) (w 0x2b44278ca10e76 0x4f465a833484c3 0x9b412e895104c2 0x331a130c0ad04e2))))))))) (q (q (q (q (q (q (q (q (w 0x1a0417185e1088a 0x22cc45887ed117a 0xcbc09e8cfc8633 0x2f432182db0ae2) (w 0xd4e0718337195e 0x1b1c39783e710a1 0xe2608e813d1416 0x1cbc428817d10a9)) (q (w 0xcbc3a782c30a1e 0x1ce41c442c386a2 0x16ac2af8a788713 0x1784222850f0c32) (w 0x123c34082e30b1a 0x5ec1aa883085c7 0x1fc40198353017a 0x2b41d782711ca6))) (q (q (w 0x20021cdc0b30142 0x2f40bd818106aa 0x35e4019c03306a6 0x2b41d782710ff6) (w 0x35f205ec0b30142 0x2f417187ef0066 0xc6418182c30736 0xebc130826503f2)) (q (w 0x2cc1c480a1010a 0xce13882fb015a 0x31a05ec30306e9 0x2cc1c48033198a) (w 0x395a019c271015a 0x32fc27186050c4a 0x454194880d18be 0x3f449589df1172)))) (q (q (q (w 0xcac0b98575161a 0x9ac0e4811906a2 0x31e0c9826904da 0x4564ff85230bf9) (w 0xb0c33780370491 0x2e74197866105b6 0x1b32124c3af02e6 0x92408e8145161a)) (q (w 0x1b32124c26d05f6 0xcbc5a58261823a 0x9246578b0d05b6 0x9ac13880c7022a) (w 0x724019826904da 0x31e17d81930232 0x4842d1829b19dd 0x45401b81a50082))) (q (q (w 0x4c419583890d9a 0x5bc0b8811d028a 0x9a413583af04e2 0x4640e48033018e) (w 0x33ea063c2fb0326 0xeec2d1861303e2 0x113c09c411598b6 0x9ac13480c7022a)) (q (w 0x64c0e483af0066 0xce17d80150232 0xdca063c6e303e5 0x50c42541158eb6) (w 0x1a1447d4193827e 0xe742c088d1173e 0x276a0e4c8df0b0a 0x3b6c47f41f18a4a))))) (q (q (q (q (w 0x23dc715846106e6 0x6b40d381ab017e 0x276c287817c8493 0x5f647d81f111be) (w 0x1fdc018828706ed 0xf8c17d8c65165a 0x123c3c584f9114e 0x642bb871f143a)) (q (w 0x5f44688b2b11fe 0x3a1c0d581a7035a 0x161c33783370732 0x237c4ed850f0b0a) (w 0xc4706417d83e2 0x36d45538b2d002a 0x2cac78788ff114e 0x176c5cf83e303f2))) (q (q (w 0x16040d6817d0a16 0x3a1c1ce81ab034e 0x161c33783370732 0x237c4ed850f0b0a) (w 0x11140e4417d83e2 0x135406585651b9e 0x14dc5968249017a 0x161c337833713b6)) (q (w 0x6b40d588f70b0a 0x6438f8893034e 0x32e0be80bf03e2 0x122430382af06f9) (w 0xbec4538827024e 0x5f42bb8a1d0196 0x7c419b850f11be 0x160433789db1d0e)))) (q (q (q (w 0x32e2c285870732 0x6ac0d381ad1cbd 0x161c337835f11d6 0x154a0bec0cb0b0a) (w 0x6ac0d381ad1d16 0x520e4c0cb11d6 0x5f40e441f19312 0x2dba0bec9db0a1e)) (q (w 0xe742c08b9f1312 0x56c4c441c98b0a 0x6ac0d6817d06ca 0x276c2c285870cde) (w 0x21467387f68493 0x23441f3816f1b82 0x264406588eb0492 0x237c0e488fb0b06))) (q (q (w 0x5f41b2852d02b6 0x161c33781ab035a 0x386a124c9db0b0a 0x2144b8826d04fa) (w 0x1bbc124801502de 0x14b40e488fb0032 0x5f4596836502b6 0x6ac0d381ad114e)) (q (w 0x276c2c285870cde 0x2f44c7868682b7 0xcdc71580e282fb 0x19bc1aa883702fe) (w 0x32c47585850b0e 0x69c0ad8db5165a 0x19da065c1ab035a 0x149c675415b8a1e)))))) (q (q (q (q (q (w 0xc0c26e81de82ff 0x6ae02f84cc834f 0x11a20d6c9e3087d 0x2cca0e4c0cb0eba) (w 0x6aa0e4c1c9152a 0x72424480fd12be 0x6413b8c4e8357 0x32c1d041c98c1a)) (q (w 0x92606589a883bf 0x260a135c0cb135d 0x32c4f842718196 0xb0e065846884ef) (w 0x2216dc0cb1625 0x32c61840098196 0xc660658b4685c7 0x1e6a1a8c0cb0e85))) (q (q (w 0x32c2db43538196 0xe260658ada86e7 0x275a1ccc0cb188d 0x32c4d9439b8196) (w 0xe860658476873b 0x2a921dac0cb19c5 0x32c566441f8196 0x11de0658d4e88d3)) (q (w 0x363a245c0cb1a31 0x32c567449f8196 0x13ae0658d7a89c3 0x1962109c0cb0425) (w 0x32c23c44ed8196 0x13e606587b688f3 0x17a2282c0cb13d1 0x32c1c2450b8196)))) (q (q (q (w 0x145e0658c92870b 0x10da291c0cb1d95 0x32c23644378196 0x149e065875488db) (w 0x1ad2295c0cb1ac5 0x32c03b452f8196 0xd16065834480ef 0x1c2a03ec0cb00f9)) (q (w 0x32c62a45318196 0x70e06581c28a67 0x119a077c0cb01dd 0x32c01f44678196) (w 0x6260658188807f 0x322031c0cb00c5 0x32c0ae40c98196 0x1e6065807882bb))) (q (q (w 0x2fc065c2b90001 0x54102860d0f5e 0x223c477826d0532 0xcfc1a045359146) (w 0x48c08f86090d12 0x6cc0dc877b0572 0x215c3d780bf023f 0x5444788e9118a)) (q (w 0xd060838a90867f 0x1bfa29dc88f102a 0x14ea29ec337023a 0x15d44cc88ef067e) (w 0xcfc6018832867f 0xe0c66c8468867f 0x2a14301453b9616 0x9940d885751332))))) (q (q (q (q (w 0x14d419f8815111e 0x2a143a2453f9146 0x34240338aab0362 0x223c29f822700ea) (w 0x8a429a88a3067e 0x26846628d8080cf 0x29c05680a11186 0x23bc0f98995010a)) (q (w 0x2bbc1134075919a 0x29ac17940a784ce 0x15d44cc8af70362 0x2cc03a4227911e) (w 0x7bc033822711e2 0x19c03a88f0844f 0x5bc0f782271312 0x3c4203aca87044e))) (q (q (w 0x41c40742278532 0x9b419b81888453 0x99e1818379017a 0x8a41c58387018d) (w 0x14942598508818f 0xcfe1c885328453 0xed21c3cd490711 0xb4e1cb852505a6)) (q (w 0x1862063c0c71111 0x191c0f0438988f2 0xb2a1c5c43f0866 0x297427c439796ca) (w 0x11e610d807b1916 0x85229ac4e90aa5 0x2e1420e42158346 0x3b4414f88988a7f)))) (q (q (q (w 0x144c2888b9a853f 0x9d42f54513818e 0x19e22a4c23504fa 0x1c5457c454f82ee) (w 0x2f8c7684551871a 0xd9c0a3455991ae 0x24c04886888abf 0xc6c6a64581818e)) (q (w 0x25bc2c0825b03f2 0x2c3415780db059e 0x29d42f782f305de 0x157c47e88631132) (w 0x26ec2ba89990ab2 0xd9c2a883370b06 0xb3e039880a84b7 0x2b2a1b3cbc917a1))) (q (q (w 0x169c21f421f843e 0x644711885a8b0b 0x13741f045878316 0x167626f83e08b2f) (w 0x1c8a03bc36700ed 0xe7c0714367818e 0x2fc483439f917e 0x1e222d1c8d70cfe)) (q (w 0x127409f85a30d3a 0x207c183881f09c6 0x4fc0b680fd01d2 0x20f40bb881e8b47) (w 0x168e2d188988b67 0x1a942dbc13f14fd 0x17a60758a188b73 0x1eb22f5c13f1d42))))))) (q (q (q (q (q (q (w 0x17ac41e811f09a6 0x26ec4cc88990572 0x218c00a85830aea 0x1a7448585a311fa) (w 0x31c456813f0bd2 0x2a5c0d88068823f 0x2c4fc80b301fa 0x47c09f85e90d3a)) (q (w 0x22642d188ad0572 0x47c00585b8823f 0x4fc2f4869d089e 0x4fc2db832e823f) (w 0x111413680d089a7 0x5bc042843104ae 0x93446b84d70096 0x26542948adf03f2))) (q (q (w 0x20c2c189bb03e6 0x22fc1a4834d1c62 0x8ec44c881f0e7a 0x2a8c56f89c507c6) (w 0x134c19b800b13ca 0x322025c13f023e 0x2a8c47887fd138a 0x38c441e8e6502ea)) (q (w 0x207c1a4834b069a 0x23c40bf883c8107 0x20c45f8e5102ee 0x134c09f804b103e) (w 0x12c5dc80148097 0x29f409f811f0016 0x242a025c5b7027e 0x155c40f40838ad2)))) (q (q (q (w 0x12c45688990572 0x1d1c33c404b8b46 0x12c494842a8193 0x20f440f87fd02ea) (w 0x2e140e78560823f 0x35c43af87010a1e 0x22640938307091e 0x73e53a834082ff)) (q (w 0x73c1a4c44f0029 0x226400c8703103e 0xd2e180854e839f 0x1f4c05f817f023d) (w 0x239441e83db039e 0x47e52d881f0096 0xbcc0bfc0bf14e9 0x6438188991ae2))) (q (q (w 0x207c2278015060e 0x47e08f80fd1132 0xfe426880bf1c75 0x138c47281f3170a) (w 0x47c025881f07b6 0x73e0dd8340823f 0xcbc19b873d1131 0x47c456813d103e)) (q (w 0xd3450188be869b 0x32d408f88ad027a 0x22b409e800b000e 0xbec45f434d823e) (w 0x22b440f834d02ee 0x23921a6c83d023e 0x3f440f842b9ada 0xd340f98b850fba))))) (q (q (q (q (w 0x12e025811f115a 0x3b346e0817f0029 0x22fc180873d05e6 0x12c2ec8ba1066e) (w 0x3a444c80190e06 0x4f41a687dd01fa 0x12e40f811f115a 0xdfc08fca4306f9)) (q (w 0x7fe06381fe82ff 0x1a5a180c0c70d29 0x31c115434d818e 0xdbe063836e8457) (w 0x27f2269c0c70e49 0x31c39644d7818e 0x153e06386888a53 0xe3a2d1c0c70d19))) (q (q (w 0x31c633438f818e 0x16e606387e48b6f 0x384a07bc0c701ed 0x31c07045d9818e) (w 0x17a60638e3681c3 0x1162278c0c709e1 0x31c17c4459818e 0x1126063844885f3)) (q (w 0x1bd22f5c0c71b05 0x31c06045f7818e 0x31e06383fa8183 0x226400a8a750e89) (w 0x17f66cd8cd687f7 0x5a20d1c1a30f3d 0x11145d642bd857a 0x2af46e28ac48c07)))) (q (q (q (w 0x18165bc8abd0332 0x95a30bca970029 0x38a30cc27b011e 0x189479c461d866e) (w 0x41c374855503e6 0x30ac2194625860e 0x274452844338606 0x18f62928bd08c63)) (q (w 0x207a104c3eb0411 0xce4348854f01fe 0xfae43188fd115a 0x18fe18f80590641) (w 0x60e3fc81831035 0x66405685d1090d 0x39c4040815f0b86 0x186c0fa83148103))) (q (q (w 0x1a420afc3831616 0xfdc30241f58a9e 0xa640af44879b96 0x181654c8e4e82bf) (w 0xc7a0a8c44f02a1 0x26643518d7106d6 0xc7e15c85750032 0x19461d58f1d03e5)) (q (w 0x1ca0f5c10b03d5 0x1b5a32cc81f1c76 0x365c44c46618a4a 0xd841a985f48d13) (w 0xd86287803a86a7 0x111c218840b1759 0x3a5a205c1f3132a 0xc47944447854e)))))) (q (q (q (q (q (w 0x17d656380148063 0xae431a81250aa9 0x1a361368736824b 0x18bc0fd820301ed) (w 0x1a5600c86a30642 0xbca034c7af00d1 0x3954286469781fa 0x1ebc306469d9cd2)) (q (w 0x228c22e80188d63 0x35d421b445d91de 0x1fe40c388ec886f 0x5d441646b39176) (w 0x35da35ac0410fda 0x6840cf819d02ee 0x1fac0c0889c8343 0x1b8e55080148d8b))) (q (q (w 0xdae31a836b0e99 0x14a237ac11d0489 0xa6c00a45298d32 0x1c8451085748e17) (w 0x1c865e0883a8e33 0x1404f83bb1299 0xabc3128788813f 0x225c08382f70aaa)) (q (w 0x2e145ea848916e2 0x152c40e8d0503e6 0x152e3908b07112e 0x2cc390c1ab02e1) (w 0x1fec22f8d988e47 0x152c14c82971216 0x82e105863a8e4b 0x1cae6cc8b550c75)))) (q (q (q (w 0x4fc284472d9216 0x1c0c6b888aa8e6b 0x2f5432187590df2 0x207408383070b22) (w 0x2b457b4591912e 0x1cd439781cd028a 0x342c884890a12 0x3b643b641cd817e)) (q (w 0x73428783e51262 0xc1c681854b017e 0x73644b881d020e 0x2414392808b0e59) (w 0xc1c681854b039a 0x1caa0e6c897103a 0x207444b854b060e 0x117c48582991216))) (q (q (w 0x20ec1af8db10ff6 0x152c2a98d990a2a 0x73668181cd11c6 0xdba2c8ceb71075) (w 0x1c3c1e4840f095e 0x1f0408d83e107ca 0x13a418386bb0eda 0x152c47c84f3071a)) (q (w 0x144a1e4c897103a 0x1c3c21f83cb0e9a 0x1db43e0811b07ca 0xf24471838d0d76) (w 0x225c183854b11f2 0x1644166881d09d2 0x22ac6e6883a859b 0x207444b8107059a))))) (q (q (q (q (w 0x48c1018322859b 0x1be417388ab066e 0x143c2ec899f069a 0x154c2bb83c70c86) (w 0x217c6cc86e90c76 0x73400a854b11f2 0x40c16684e9060e 0x3fe40e889701fe)) (q (w 0x1eec32482d10aa9 0x36dc08d410389a6 0x40c1e383cb07c2 0x3fc27483070c76) (w 0x23e42a58897103a 0x1ba4166851d0a36 0x154c44b881d09d2 0x40e2a5881d09d2))) (q (q (w 0x48e2a585351039 0x45c0a7815315f5 0x1c0437d86bf133e 0xd3c173414f9ae2) (w 0x40c091814f1156 0xc1c27482cd01fe 0x3fe2a58897103a 0x16602c805b0779)) (q (w 0x5202dc2110029 0x159c4de41039916 0x1ee03d80148247 0x2c920a7c3610aa5) (w 0xcec0ec4153888a 0x76623c8014839b 0x26644ef84330999 0x323424b42119256)))) (q (q (q (w 0x58e0b18710859b 0x143c28a8f291001 0xc8e194855485cf 0xf0c07d86cf018d) (w 0x154c6cc8b8508ae 0x1d2426b40fb83e6 0x41c33f42898512 0x856145821486c3)) (q (w 0x52145c4451b31 0xc0436c43c39976 0xb8619b82e08793 0x8464ef821106b5) (w 0x3b4a147c28f0985 0xf2e2bb8a810d12 0x1dda1f0c45b1b31 0x251c38244339d06))) (q (q (w 0x11e626e84f088b7 0x125e44a889109e1 0x82261c29b0711 0xd343bf44d78da6) (w 0x694155434d8ada 0x62467284e10b82 0x35820d2c5ed0bbe 0xe12270c68f15d6)) (q (w 0x279a278c65f05c6 0x1eaa289c68f0dbe 0xf1c1c5446388c6 0x236c3ab8e210b2e) (w 0x193229ac30310a6 0x134a270c5ed09c2 0x20a22b6c19b0a22 0xafa2c8c1050c3e)))))))) (q (q (q (q (q (q (w 0x1cc40642bf81a6 0x70c25a83988b83 0x193c0c48ee103be 0x12d613b8bd08733) (w 0x135a30fc3010dc1 0x197e19d8339050a 0x1a262938277090d 0x38a347ce950d05)) (q (w 0x414414833d1c12 0x15ec2be89b48d77 0x197e32f80bc8afb 0x1e341a983c103b5) (w 0x1a9c4148e2b0c86 0xcec19e85df0ce2 0x211430785fb066e 0x7920edc309061a))) (q (q (w 0x107c0ef839d0b6a 0x193c09b8ea10936 0x79619b86fe826f 0x218a1a9c1e10c75) (w 0x1b6a1cec18b087a 0x1494233852f078a 0x126e29886da878b 0x8aa2dac75b04cd)) (q (w 0x177e3d084e509ce 0x2f5c2a184e50455 0x8ae2be84510d06 0x2c341818e1f0cbd) (w 0x23d442d88950572 0x26641c68715120e 0x8d42e544e58aea 0x8fc1b242018402)))) (q (q (q (w 0xb4c31e8f0714e2 0x8fe35586b6846b 0x14dc1d08b1f1ce9 0xd9620f844085a7) (w 0xdce59b8ee106e5 0x2b5c33983d91d59 0xa1c38d457d8bda 0x1ef4256445f88be)) (q (w 0xf4c50444ad8d32 0xea1e9c5ed12fa 0xca42c8403b89aa 0x1dc091897c8b23) (w 0x172e26a84608247 0xb6c628857d0a0d 0x3b846fb838904ee 0x241a1c4c5ed0b26))) (q (q (w 0x15f626e8043183e 0x165c2878445090d 0x156c1da44878d0e 0xa6e14d8e28876b) (w 0x1a24293848d0c61 0x2eb2318c3f70bda 0x177e1c686830bbe 0x3a8424484dd19d9)) (q (w 0x17c41ec87988c7b 0xa141bc43d9937e 0x8e40c442ff85fe 0x8e67568acb1cd2) (w 0x197e2f687991571 0x12245c08c010cd9 0x1aae314862d0c86 0x202a35bc0750029))))) (q (q (q (q (w 0x179c40546cf8682 0x25c42a5845c8da7 0x2284741807088bb 0x1b86312880a8db3) (w 0x12162b18b1f0909 0x23ba2a5c54b11dd 0x6ec0f440ff81fe 0x2db45af41e99e2a)) (q (w 0x27cc24b46f98886 0x6441a646fb9132 0xd3627383e08323 0x197a1f0c35f00f1) (w 0x1e426181c3001e 0x1e62f685930532 0xdf20d6c1ad00e5 0x3b242c241c38ba2))) (q (q (w 0x130e46b88d315a2 0x139e29b86df1d6d 0x14942f6828d0769 0x22844ab889e876b) (w 0x1b3a02fc05f1152 0x9c40545858376 0x305a013c8a9115a 0x158c23183450876)) (q (w 0x1aba21dc46f130e 0x38ca04ac0950b46 0x29a0b2c10b02ca 0xe1a053c0a5052e) (w 0xfdc3e980a30356 0x2c2c0f384f888c7 0xa5c13483ef0bea 0x52a1f7c24d014a)))) (q (q (q (w 0xa744f38a730132 0xbcc17b83830546 0x39c07e88a90376 0xfbc00a8c0f0fa6) (w 0x168c36c80be8b47 0x3f423180190e06 0x2a5463145a38fa6 0x1bc417b846d05e6)) (q (w 0x52c07e835f16e2 0x49405f80990ba3 0x1c0c1f780150b46 0x3f42318c110032) (w 0xfbe60787d301ce 0x398435e844516e5 0x118e4518193006e 0x1dec37f833702fd))) (q (q (w 0x5407f857308c6 0x1f4c0d58abd014e 0x5fe607813f01e6 0x316c145ce610515) (w 0x2fc3bd88a30326 0x29c00a8c0f02fe 0xfbc07f8c11157a 0x336416e821282ff)) (q (w 0x17d405280a71b62 0xd644f340a5802a 0xe0c1bf82a3053a 0x2d6c64b8602814f) (w 0x22a404f884b1346 0x29c17b82f30376 0x6438188a31142 0x39c07e80a3014a)))))) (q (q (q (q (q (w 0x303204fc7d3181e 0x17342bc81af046e 0x2540d98057077a 0x9b44b8860d003a) (w 0xadc19b838103d2 0x5a437f818f0562 0x3f404f877b040a 0x109c0bf80a50fa6)) (q (w 0x6435187030dde 0x304405b85771602 0xe1a02bc3ef01fe 0x2561fb87230166) (w 0x1a6c2278c27138d 0x2ada04fc427002a 0x66455880af184e 0x27c126853302ce))) (q (q (w 0x27e55e84f307ee 0x2cc227860515ed 0x29942ce40a59312 0x2ac405780371016) (w 0x19a45f440a78326 0x314c05f86670cca 0x6ac04280af0a12 0x29400a816d02de)) (q (w 0x1e2205bcabd013e 0x25c4042872109ba 0xe041bf826d05ee 0x263405386ff066e) (w 0x5400c86ef03e6 0x47455e809f014a 0x108a0b3c13f01e6 0x5fe45180671222)))) (q (q (q (w 0x5b407e8e610d15 0x64e0f9898d014e 0xcdc0b68ebb06fd 0xae43bd8ce9023a) (w 0x6bc0c988a2835f 0x3fc00c86a30e06 0x2af404f80a5002a 0x3f4741868a8327)) (q (w 0x7cc4c680a702da 0x1a2c3298924814f 0x5b40b780fd010a 0x3fc053820502ce) (w 0x2fc55e80a5002a 0x2fc0bf8193013e 0x3fc05280150326 0x643778abd013e))) (q (q (w 0x2e432940a780ae 0x1b6205cc2051e2a 0x5c407e812501fa 0x59e4c480b3023a) (w 0x25e44728bd11ca5 0x4443938aed0a1e 0x7cc4c687f10eae 0x7a626e80fa8327)) (q (w 0x162438386370326 0x15d452484271506 0x244421281708327 0x23b4034823901fa) (w 0x228c15c80150a1a 0x244422c84c080d3 0x8e43be85e111e2 0x19142b3856b0bb6))))) (q (q (q (w 0x18dc7198c6b0442 0x236c3f980690b12 0x1e840c988e91146 0x59c2ba8a49071a) (w 0xb840b640698b7e 0xbd417b80fd06fe 0x7a0c9c2b918e6 0x1a200fce330bd2)) (q (w 0x3aa2034c0a700ae 0x22a431588ad0516 0x22a4557858b0746 0x15d43c28f090ec2) (w 0x1c0c3518015035e 0x109c07d42138032 0x162445088a3114a 0x6bc45182131cc2))) (q (q (w 0x1a8c0b3801501fe 0x29c03480190e06 0xb7c20b808080d3 0xf845218f290896) (w 0xe6c01b8b7106be 0x3cc62c814b19a6 0x113c10a873f02e2 0x20605f89890166)) (w 0x263434381cf05cd 0x251c00c870303e6 0x2fc1c687a112b6 0x2cf)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123151745212466),(1,1080992566382862450),(4,98967590600839),(6,14698274955),(7,16443531378),(8,810742502202146832),(9,123149664657432),(10,1425454),(12,432),(15,61479127544630898358373785826438111238),(16,767611684168065468537604784168),(17,14563565622),(18,130868802688602808906743815),(19,8855473085555367428151),(20,1058448727105167475),(21,15436406921),(24,106113409114145),(25,1040434329803448366),(29,990911219395657760),(30,120950641393689),(31,1085491220086915229),(32,85771571175457),(33,1540287703919747094),(34,134703127953589),(35,119307481538614),(36,120410080764061),(37,16107331696),(38,16174653495),(40,4649849668905177246855952763819621033412083729),(43,67707483719762741933039648),(44,58830448975883),(45,102815948431406),(47,69521278336101100447809558),(48,54408008319310177917214753),(49,123709756743837),(50,8043645193032022056987),(51,8892384608999064420448),(52,67707483719762739919773728),(55,579425459663898580503449682054),(56,63228026224662),(57,188021186420761),(58,1053965471060451424),(59,1085496717980942542),(60,596758131592583398568316231794),(61,1058448728111824942),(62,8855491121401065349265),(63,604187585622912011430943637676),(64,4766920919889837390331559044841586),(65,8855491060922825105507),(67,3579028674007124877329),(68,55497439296893703018429273100930793489),(69,62129319977016),(70,442401),(74,129207314800815),(75,80274080784438),(76,1058472370161983627),(78,1040428282691068039),(79,129207314800826),(82,1053956124741853322),(83,67707926504674756787626016),(85,1035941726299480203),(91,91281979987160025695207538),(92,747748126294438480562763456529),(94,1441187618913443872),(95,1892466),(96,9774940824157369249809953751065154881345405730826),(97,15101198493),(98,127005338443921),(99,14315123814493904920648),(100,284745856257174233466464870422),(101,1008869544892522551),(102,72846451538350338552758387),(106,837755296960430113),(107,132506252345520),(111,842266599142613106),(112,7890714018136336801458600781561871),(113,35738154893344),(114,1058466322848104595),(118,12885426199),(119,70730462468694406227099762),(120,8634062628076712738963),(121,106115355795602),(122,986399379404505203),(123,247605841542286926641138581510),(124,105557478735904),(125,284757040333823350210204123168),(127,128657894416490),(128,14832771169),(129,842268248410013742),(130,15100780598),(136,6510313504),(137,15200986373594140049488),(138,35738154893360),(140,1433654),(143,8338874180604974743666),(144,123158188490785),(145,886437914579915671960839577670),(146,7120961158848318750742),(151,986394431803572364),(154,842269348122902642),(155,596756922740550760781319397491),(156,842269349062525062),(163,864753255224565792),(164,1008911873338515479),(167,436897546729095200),(168,1058472919918043274),(169,72846487891345500476473376),(170,433321934859523318918655778842),(171,8265006132367400755233),(172,105557478834208),(173,134156257820765),(174,15101288605),(175,132505111371951),(176,442414),(177,463924642990972975),(178,503637012845616319351798053490180738924554),(179,39881261916729452951224087574087065632),(180,481917599077490714),(190,3579082717203525984288),(191,3367731067493410709242321132846257085063028783),(193,1035907085978312737),(196,132506923270320),(200,4206335084793312657414),(201,11437850583653882978342),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,5387070839943407607837),(209,64080743203950447631237265),(210,596758131850716208513431085171),(211,508960088569339936),(213,14161666199),(214,3837319122585460858905),(215,777520043543200131634556231727),(219,1612345298024587305),(224,11142315338119512449051),(225,73753219811644692762083442),(226,411078048925814595148352666896638757109794),(228,8486430094597690875946),(230,27586980878749665626088987342541916282733447168034),(231,1396172513025056793),(232,1035941725024346262),(233,1035934028912550033),(234,11806425149670160793647),(236,1058448727105191982),(237,4192868166082646548943133604822734242083971126),(239,14228750536),(240,277330306866150144393750085666),(241,71032029764229323174502515),(242,851239157404917786),(244,34760380900124920679874592),(245,465522895143708303817771215169275792908298),(247,12953542831),(248,13892796462),(249,428),(250,247603725516224686323537100806),(251,128108541304966),(254,62129386946608),(255,264949393471234821048244518918),(256,13355924648405873598509),(259,1099010266178748593),(260,13355924648407215857675),(261,8855491124144340926520),(262,105557143060504),(263,10994736881380184383498),(264,127247486159610214282092566),(266,1058472369222705325),(271,1085496717980688523),(272,102266259734699),(273,8634112168222302503083),(274,1053937981860438154),(275,132504104689839),(276,1013430324695351410),(277,911230258555607568543348547616),(279,83016886444082),(282,596758131813971356197353635996),(283,1414190210337841178),(284,1085496717980680366),(286,34155954829744962843967513),(287,1085496717913432178),(288,1008908580776525857),(289,1080987069696376886),(290,517946396431958042),(291,11437499272096421175321),(292,15101264079),(296,3288653839),(301,8855473096548940111904),(303,98967590600758),(304,70730204155719030842220608),(305,12987503236668535349280),(307,11807001703881288114208),(309,15101305032),(312,123709823869082),(315,14832853192),(316,1080990369439285295),(321,8855364976076176875535),(324,6936866365004294652354585824919622),(326,16175161561),(327,1085493966584275117),(330,1085496718316134569),(333,1085497266461335697),(335,594278925786723440255291482144),(336,1008911875553280025),(349,119859250954382),(350,4243233054552072863763),(351,363988829625352855464335212584),(352,1058448728514551943),(353,123709286916303),(354,102816485367922),(355,102816350888050),(356,102266662445202),(357,98968060182643),(358,511803955926912772305098475268947409494050),(359,1540333331840188471),(361,123709286490257),(362,4243233067197262110767),(363,126034759864846841744384026),(364,981886983818297482),(365,132506252378321),(369,132506923507916),(370,1080970026058891408),(373,1630361895557636173),(380,71946493673768975580257750110984880142),(381,1581243),(383,11806425149669825126432),(384,1823976541990764550),(391,1008911876157349921),(393,1695883),(395,10537255051),(396,1085496718383653076),(399,34759015656392788417978390),(401,105556807663638),(403,15101264029),(404,1572921),(408,6936818041062712983666),(415,71032915284523648158122098),(416,170427993604121),(418,1013431426153570446),(419,247606446115881701997610811420),(420,13892739118),(421,11806208973589176360985),(422,62128917127200),(424,132506252443860),(425,2271882441976025919956797308108834),(429,103371201222221288081719318),(432,463919145432834073),(433,57181517660198),(434,1085484072321990798),(435,247613398214215838445227622410),(437,34759015656392787813941270),(439,30226576990133590396829724),(440,16443154546),(441,8892389109848771608690),(442,1441187618913452064),(443,1441187618913386528),(444,1441187618644951072),(445,8634062628076712550547),(446,1099002567986659442),(450,16175079640),(452,596758131408057400039807762546),(453,62476048556324865623854287324098953250),(454,413),(455,19109802627395240610011181249468842016),(456,129208120270962),(457,94018781536390),(459,120958292738163),(460,8892389109848771608691),(462,11142914320168420458531),(463,72542633564357355064721440),(464,123709286916241),(468,842271545871089778),(471,15705333875),(473,70730204160225930347110542),(474,1085496717913841778),(475,132505044328583),(476,134705409581170),(478,58830449360938),(479,1080987619452756112),(481,1058470170803527726),(482,128657961738355),(484,1328580582980009990),(485,72544183289052020098359408),(486,707150362910441496),(487,15235178610),(489,1085496718249296071),(490,8633940996796946661425),(492,1058469622188712050),(493,16107044887),(498,1585320401323098144),(501,326701979066793750471126912718056376582150),(504,936862535436583047),(505,1540350927046230038),(508,1540294300586934294),(509,8855473078959908257814),(511,995415378242396298),(514,1103502317779632242),(515,16443416690),(517,436892599731879950),(521,103371422700243763445039159),(522,63228093358106),(525,102815948423283),(526,3506368),(527,132505379938511),(533,103372012996054123223916566),(534,105565598990393),(535,132506990420137),(536,1504246261309063182),(537,8855446074959296151584),(538,1504245711217672206),(539,869296994744909995),(540,120409074057373),(541,8892384612299747049679),(542,11142342363015744405542),(543,206715166064696),(547,1085494517749325969),(548,15053052125886106181711),(549,129754990026866),(551,13892968595),(555,1540294300586934342),(557,871582331692595750674073657376),(558,6125867123947898378954145863573518),(559,34155991763765507513384977),(560,62129319903288),(563,16175079643),(564,810744701695393960),(566,116562259992721),(571,869293696008708238),(572,4206366612195231146016),(575,1085497268072161425),(578,8855450586256848289936),(579,12987566294214371975200),(581,68009899714159784504950952),(582,132506990485703),(585,130305953980587),(587,69517440994450073436209184),(588,120410819158130),(589,1053966022561357938),(590,120410684416114),(591,67707889489577873350295645),(592,116562393710707),(598,7626468292737746057132113324736546),(601,14161436786),(602,1085496717511033013),(603,8265123232005696733216),(604,62266764097633004798017568),(605,38884340917427581238689006064270499872),(607,1504258905759932430),(609,13873032533797813993527),(610,11437382185103179309094),(611,1261591),(612,747788327911460538984306098190),(613,188022394601542),(614,188022394601494),(615,508963937799495697),(616,188022394503190),(617,1824012830304206920),(619,421967084667289578646179748031015021772834),(620,8560329705973458714759),(621,1657386792527921200),(624,596758131444860809597072679027),(626,72544035197121693479297056),(627,123708011421810),(629,98967590625448),(630,6936818041063652671602),(632,132506923573363),(636,810744151738220686),(637,1657386792259289136),(638,1558296054712582170),(639,1558295504352788506),(640,132506789093545),(642,1085496716839944380),(645,15101264017),(646,15436898419),(649,72845898036935740183429178),(651,1085494518890602672),(652,8265123215508995792923),(655,132506990739537),(657,15101288635),(659,1085496717511106767),(660,247613398103517349159771635746),(661,98967590600871),(663,1103505618529640563),(664,1053966021890269298),(666,34349213713360384524259939895640044880835037724704),(669,8633945523490546639020),(670,851265548905308207),(671,2810048),(672,12322888965331215573009),(673,1585320400450560032),(674,100953940049925979601756174),(675,12765628834750780792858),(676,32946032782360415232712738),(677,128657893703713),(679,1751918947952836614),(680,8855301882247194730528),(681,53332488683552),(682,30790016974870),(683,3691397145),(684,72543150100170132588716064),(685,129757473316978),(686,1080992568530608242),(687,62126769430560),(693,194620672491619),(694,16617317571327355797035062049118683170),(695,129757137764467),(696,7785349176),(697,15705358563),(698,420),(699,416),(702,871613159669957800949916631062),(704,14351922699557398528015),(705,424),(706,11437819051859354509359),(707,196828017057827),(710,481935743771099215),(712,8301899560035841130528),(713,129757070663794),(715,193520556703776),(716,1062970472500002995),(717,70730278001253119375802483),(719,1058459724771876928),(720,986399381619105906),(724,1228939),(725,129757137805427),(729,1080949679992610849),(730,1085496707175079968),(731,255045873156951779398740230154),(732,31738103172507353634668578),(733,128108541313192),(734,11806208973588706598929),(736,1540336630375120951),(737,9003029042994028437618),(741,119304595759160),(744,231990551394260555417784804397768863105726406669557807),(745,70730646787462470421659686),(748,15052993577442286829597),(750,292766414593589277),(751,279806489213195422278919774240),(755,57178295943193),(756,14942272559708702466054),(757,14942313110800872046621),(759,131954281152569),(760,134156191015117),(762,106115221299246),(763,477875080486610676357930336270),(764,8855504637148823773299),(766,8633913992795529773191),(771,32989308665882),(772,481918149437308975),(773,35738154827808),(774,26391433527334),(775,25233760344),(779,8633913987295756763182),(780,11142189240628413808657),(782,103908211359776),(783,1346594981489491974),(784,842266599142604915),(785,463901001410535438),(786,63227824627737),(791,32989308600346),(792,1085496718249386191),(793,3837386686476415598630),(794,517946946456313882),(795,129205569691763),(796,130307833077937),(797,6980042808),(798,103371237958104890026500175),(799,1414163272303001611),(800,292764765259038737),(804,1675403390463148084),(805,103371644007129452095668246),(806,8892389113697733558387),(807,132505849667699),(808,56630151036942),(809,463901001343385614),(810,175926222913568),(812,12618653936785564762167),(813,4169401053807041175584),(814,70729060313450380912541810),(816,1013430325635096690),(817,35737886392352),(819,1099006966033170546),(828,11806208973589243494429),(829,11806564761258609205280),(830,8634062628074497925234),(831,56630755057686),(832,486447589735653418),(833,508960090113040416),(834,481941791085035599),(835,193520556802080),(836,1085496717511090376),(837,8080367511959618453526),(838,6936772970977753235535),(839,7084058684393976758304),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,247606143921333798935885725702),(843,1396198901371297830),(844,15089887040847405711394),(846,596758130448736629617025425523),(847,916146359718113023418067058738),(848,916146359718113031114648567858),(849,3547451),(850,8633918497494601515146),(851,14499591230488700059682),(852,70730646814484620961644603),(853,916148173254425419994167525426),(854,16175079631),(856,8486511133002704478250),(857,8486511185785705512993),(858,864776900026048537),(859,1053965471059804206),(860,3186967),(861,1013345654246129696),(863,3514649),(864,68312389427989571186147442),(865,65894057930196371574030368),(866,7084387473003888517145),(867,1558308699096301594),(868,14794739135668052885538),(869,1053966022494257359),(870,70730204155719028157448218),(872,12765583798203610259485),(873,837726709188321318),(874,1080977166776893472),(875,120959232548978),(877,15101288656),(878,247605539200129040543652315146),(879,120958427046002),(880,837732758515564599),(881,132502560841774),(882,15704342617),(883,13577312604387052888081),(884,63777580441625),(885,11806970155047147929632),(886,3800385095994014294027),(887,3547439),(889,1396151622304153638),(890,698121168120897578),(891,869297544567668850),(892,8486434630091679285390),(893,72544035688020652079890464),(894,8855220860884946976800),(895,481918149437284378),(897,3547447),(898,12987543778957967622176),(899,203424281813093),(900,71031291772857637833588850),(901,132503030603822),(902,436897547668365329),(904,13208332681419029930031),(905,1035908187906162790),(908,2312457169540490718598010230849570),(911,3547457),(913,14161666223),(915,6510215200),(916,1080944184179867760),(917,8892123330394641072160),(921,8670987639222433071242),(927,129208052736139),(928,837705268711596087),(933,4362469408),(936,8634004027399043727402),(937,517973337956999210),(944,886435798775119739300476305455),(945,3514715),(946,129755325628597),(949,886435798775146760898240577583),(954,96718234826095207838384153),(955,72543814246066556087255072),(957,4243233054552609906714),(960,8892195431967533416464),(961,16442392632),(962,3449191),(963,132506923573449),(964,8634022080282003963960),(965,517964540789874717),(967,1080969473349263407),(969,1085473625149415478),(982,11142315338119445266446),(983,1035951066040360999),(991,120958292951208),(1001,13892763793),(1026,80273610948632),(1042,1261714),(1043,12765561280206010277917),(1059,80273610948662),(1064,927821796849270862),(1068,1396207697464320022),(1078,86322065752118),(1081,729142),(1082,132506923434153),(1084,1058448728716075162),(1087,869290946491195534),(1147,1035926881885814886),(1160,8855446057364291846193),(1161,13429720619805338624043),(1162,8634112112688173015079),(1163,132504104698001),(1164,196819561537571),(1167,3383655),(1169,1035951067181686880),(1172,131956428636249),(1173,3449209),(1174,34155954829744963448070176),(1175,8633913997743332073614),(1176,522470889263398944),(1177,34155954870285056608567321),(1178,1693417239149863009),(1179,8485961694399062007856),(1193,13892796551),(1194,1558308699163549722),(1198,11142297321521979711530),(1199,1835097),(1200,8855419025868775497821),(1201,10537296014),(1207,117269494144196338226946082),(1208,11142315338119512449038),(1210,129204361674891),(1211,12550815901),(1214,132506923630800),(1215,7490080713748104462364),(1218,132506923581642),(1219,132506252411087),(1220,13892968602),(1222,3514721),(1223,2892097),(1224,3481935),(1226,3514703),(1230,134156593750109),(1232,1008886590141939808),(1234,594245071879327059109264850984),(1243,34155954748675222285967382),(1245,3481903),(1251,113813011087535),(1254,122105197422654854925770786),(1255,3383607),(1256,1085481323207401670),(1257,792349332072929274772731658272),(1263,3449175),(1264,3383639),(1271,12953444525),(1273,15033114678),(1275,123158187999289),(1276,113811198787734),(1277,13892796555),(1280,11745312907),(1282,29319845722916825407553568),(1283,120409073827982),(1284,1085497268005109960),(1285,102814740168794),(1288,102816082477195),(1293,124528251687747438365638681),(1294,3416411),(1301,16174817453),(1303,8486340029205837258813),(1306,1612350795918393382),(1309,1085497268004847784),(1312,3481969),(1313,16443211961),(1314,1040445877024571527),(1316,3449203),(1317,70730204160225930346872970),(1318,3039553),(1321,770200208474726534),(1322,1035947767102824487),(1326,102816485294234),(1327,11745280135),(1333,1163287),(1337,106115221594269),(1340,1080987069696835665),(1341,837748151007264784),(1345,1884275),(1348,1053947873034969143),(1349,1237131),(1350,14698127502),(1353,14698029195),(1359,1035924132972388494),(1364,12953296953),(1366,13355827335),(1367,13208332681418425950255),(1368,13892763783),(1370,129207784136843),(1371,1058466322848465038),(1374,14698537099),(1380,8634112159971199967296),(1381,132506923581610),(1384,113254932619319),(1385,126038633780181512552374298),(1387,134156593750236),(1391,120409074057386),(1392,129207381631133),(1394,3481963),(1399,106114617548942),(1401,96218677321870),(1403,8633913992245169840270),(1406,109411771653779054783848495),(1408,3416427),(1412,792729753094414482),(1413,12953493680),(1414,35737819283488),(1416,12953551028),(1418,10335953035),(1420,1843405),(1422,126457729998987),(1423,15101296841),(1424,123154966519841),(1425,15839469781),(1426,72846488431781304051630112),(1430,864790096045736000),(1431,1035858154019414040),(1436,1058466322915647686),(1439,12655457274865648074784),(1441,7084346957107501006992),(1444,8634067138824709456076),(1445,120409141239986),(1446,986394433816969373),(1452,129754922918058),(1455,1035924132972314758),(1456,1612350795918622790),(1460,99517547561103),(1461,1657386792527913008),(1464,12953518237),(1465,114363102445713),(1466,111225344855148633803726895),(1468,120960977551507),(1469,1035951624051876045),(1471,515044718053547159299254501514),(1474,3514711),(1476,508960090381549647),(1478,114363102478471),(1480,13960339591),(1484,132505111371945),(1489,221207),(1494,53332488618016),(1499,114363102445743),(1501,981886983818403975),(1502,986402130733948992),(1505,1099006967375610034),(1510,96768432914478),(1511,120410818969754),(1512,132506923532469),(1516,864793943195304000),(1521,113262583201849),(1522,16443449544),(1527,102814740168732),(1529,111838699712602522761609266),(1531,102814740168758),(1534,916146359717779714712833245200),(1538,129756399468732),(1539,8670987648019868237962),(1540,8892398117600668303566),(1543,13892796561),(1545,120960977641619),(1547,1035947225267167434),(1548,123709555286161),(1549,70730204092622452745166912),(1550,134156190752941),(1552,103375185313602399072010312),(1553,123709823770769),(1554,13356040359),(1555,13355901074),(1558,128108541042822),(1561,1540357522304155727),(1573,12617998490),(1577,98416425255046),(1581,127007553347719),(1588,932341891634372743),(1591,1612416766616289318),(1593,11437499272096421175334),(1594,29922832695026112912244742),(1596,1035941176878358592),(1598,14698496157),(1599,864753805920100416),(1602,124807254859944),(1610,72544035688071232769081400),(1614,100953939941839588544659470),(1615,1053944578930204827),(1618,806229005225246854),(1620,1053968764360220726),(1622,247615513981987629636415406086),(1623,1099010266178748588),(1627,71032730812578761746538634),(1634,128657558978707),(1638,15100223569),(1639,932341341542989959),(1640,792729753027223687),(1641,96768768532615),(1642,8634058125027579388042),(1643,8633913992795529773222),(1647,120409073991837),(1650,134156593750204),(1651,12322861933837510909966),(1652,11585037196439035723823),(1654,1540287703315791951),(1656,13355929156955920621615),(1659,12482977850),(1660,8855378519866314449039),(1662,80273610948697),(1664,120407731691654),(1673,1080977166776803382),(1674,869293696008462390),(1679,1080994218401956011),(1681,869293696008462448),(1688,13208337187767436369967),(1690,579425459663898580501503492230),(1694,11745337483),(1698,11745280145),(1704,1058472370161959051),(1706,104580717454789895864631322),(1707,109412029908202684592807978),(1709,103366643605651),(1710,8633923006042299809964),(1711,132505916629165),(1712,124806650757288),(1715,886435798775263854489156403279),(1716,1693417239149862968),(1720,11437499272096421175318),(1723,98967590600728),(1726,927840490828922958),(1727,1035941169227751463),(1733,1053944571010342955),(1734,67707889381477186628796509),(1738,85771571437601),(1740,53332220182560),(1743,1630433370859986986),(1744,1085495067438088337),(1746,14698127495),(1747,100953940049995798590119950),(1748,1396148323769171987),(1750,869298091907473549),(1751,508942495712018449),(1752,106115489980561),(1756,827016490278295039179135508494),(1757,12617998493),(1758,93469629595694),(1759,15089887043596923011106),(1760,11745312913),(1770,8634112174271025766570),(1772,123151812526112),(1774,104579019863388327766515738),(1776,15101296852),(1777,103371644061172647422713878),(1780,981886983818403991),(1781,1085469777194246313),(1787,132506923434160),(1788,132506252443793),(1789,129206173704365),(1791,13651108587333000847410),(1793,1085494517682217105),(1798,508942496047685664),(1807,508942495712141344),(1808,1693410641006043191),(1817,13651108582384392953911),(1818,436884901942657053),(1820,8043645193034236928064),(1821,1080990368231456839),(1822,8855365002463449587776),(1825,124807523311784),(1828,8855491099955487432747),(1830,8855364976073895190575),(1831,932341339932147846),(1834,1085496718316282025),(1836,1693479911312261174),(1840,102261091672122),(1843,1693479916144566326),(1850,15101198536),(1851,1080987619453108368),(1855,2312442310330272334883283488047144),(1856,8486484144393913065499),(1857,123157785288762),(1858,15435874393),(1860,1558357077675171866),(1862,104576031414278396255363101),(1863,128657961525405),(1864,123158188392481),(1865,1008911882129981473),(1868,1532061),(1870,1080966725309087856),(1872,120410617389210),(1874,203417369329699),(1879,7600923335263932358715),(1881,8855419053355559501905),(1883,12953485469),(1889,11437499275394888933414),(1891,113809789468807),(1892,13825155150),(1894,1080943082922844193),(1896,508942495779250208),(1900,124825907931286049741266966),(1905,8043428983966091452445),(1922,1085463728806281351),(1923,1085496718249230524),(1924,8634112156672665083962),(1926,1085492319867273425),(1930,91277847448039477437923375),(1936,6510313552),(1939,120959232581789),(1940,14765531293),(1946,1035883993750577181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543850 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b40078e430cdd 0x11140b38b990472 0x1c620b3c0151bb2 0x248c5b5895d0462) (w 0x6437788f11222 0x23a400a838d0f42 0x2052109c8ed10ae 0x540b388ed039e)) (q (w 0x15c00c87030102 0x20603480bf014e 0x59e4c48b1d0149 0x39c1798aa90295) (w 0x5bc0b88b1d01fa 0x116a118c4c9010a 0x144a118c2310376 0x2e6424f80110172))) (q (q (w 0x1c9c28784450dae 0x7cc4c6804d0d0e 0x4600a80190dde 0x143c5cc86d711ed) (w 0x443828687088a 0x7cc4c68231009a 0x3fc00c87030dde 0x29c02b8167002a)) (q (w 0x540bf80690102 0x6437780bf02ce 0x20407f806900ae 0x375403580a48023) (w 0x5fc07f40579312 0x14f41c04069802a 0x1834042826d02de 0x81400c86ef0f5a)))) (q (q (q (w 0x113c39f8e4e80d7 0x17b42468b388103 0x11a2053c5270d12 0xa641c18b0b1bd6) (w 0x334c0b840b98c9a 0x59e05980810532 0x165c42384451721 0x2af454180b7027e)) (q (w 0x6437781f3131a 0x5b407e868a816f 0x111462d8847027e 0x263405b89f30b2e) (w 0x444478abd03e6 0x7b460e82ac816f 0x21b41c08a43181e 0x1b444148b7106be))) (q (q (w 0x464442873307c6 0x2a455a816e82ff 0x3f426f83f88463 0x8c40bf8ab11012) (w 0x223c37d888d0a1a 0x5fe0f98763170a 0xad416a84f70649 0xaf2118c0190d46)) (q (w 0xa2e0cd85b70bd2 0x173c2f283ed0462 0x21144488ca90ea6 0x6f40da85771602) (w 0x137424b429d912a 0x362c035829d1132 0x5fc07f8057002a 0x2264446888f110a))))) (q (q (q (q (w 0x224421381e882ff 0x2fc14ec589111e 0x37da0bfc88d02fe 0x143c2228bd10f26) (w 0x7cc4c686870b2e 0x8da15bc17f111e 0x8c414582010382 0x1bbc3518b0107da)) (q (w 0x15dc1de81b5037a 0x32a43a9806b0032 0x6f644a88451122 0x111436b8b9904bd) (w 0x28ac34385970a1e 0x5fc44781f3131a 0x15c00a8d8b037a 0x221444682b701fe))) (q (q (w 0x22320bfc011016e 0x4405b817f053a 0x2e2008c17f017e 0x1bd40b640b7809a) (w 0x10dc0d482208173 0x6f6730877682ff 0x3a020e0c0a110fd 0x29e46ec42218376)) (q (w 0x1df45f942318382 0x80c19b83010ce2 0x49412283210212 0x15d452480190d46) (w 0x137434541258572 0x49408e816d01fa 0x62c11880150372 0x143c21981930362)))) (q (q (q (w 0x644c687030d0e 0x2a0c2c485bf03e6 0x32c451428b8022 0x3392145c28b0197) (w 0x2dc7218d61008a 0x3d2022c04d1caa 0x2de005814307fa 0x50e54180450515)) (q (w 0x115c095812906cd 0x153428880fb15a6 0x2e142bb8eb3081e 0x62c393850f03e6) (w 0x292434381930e0e 0x642ba898d0e06 0x42c4843303e6 0x16a2094c4330572))) (q (q (w 0x44094412b9516 0x2a0c02281431506 0x50e0d780148253 0x64c00a81b10461) (w 0x643518703035e 0x4a400880ff037a 0x228c03a8142837b 0x6438186a3037a)) (q (w 0x14ea03ac12901fe 0x6f600a81438532 0x992118ce830dc1 0xa640a183810476) (w 0x6bc0c980150362 0x6438186a30462 0x1d603a812901fe 0x3c1528e4319c9)))))) (q (q (q (q (q (w 0x234c03a84788253 0x8c600888d7119e 0x13742be868307b5 0x8c40f9898d170a) (w 0x8ee03988148463 0x99647688cd0756 0x440f98b850462 0x32540d881c08463)) (q (w 0x169c4088ad10bce 0x73a145c8d711a6 0x8c214cc7590e06 0x8e2118c075017e) (w 0x1e603c83890252 0x3c672842f1c85 0x1e62f6807900ee 0x4a603a80110462))) (q (q (w 0x57c40881cf0029 0x1c0c4698727088a 0x3ca214ec0bf0032 0x6ec03542a58a5a) (w 0x2d241ca8a08856f 0x1224222850f1812 0x257c6198d990aa6 0x2fc0f98b85053a)) (q (w 0x227c6bf806a853b 0x1ac11086fe857b 0x5458884b7066e 0x143c0af86d71e52) (w 0x257c6cc8553088a 0x19c05f80ff053a 0x4403a81290462 0x4a64f9824280eb)))) (q (q (q (w 0x97a0afc0750022 0x193434e8e430eca 0x28ac2f680790232 0x46603a801102be) (w 0x2dfa0afc727111d 0xaa4549809706be 0x111422987e9122e 0x3314327815f1456)) (q (w 0x1c3204bc88b111e 0x245c40487e909d2 0xf9c368882906be 0x7cc3b18097111a) (w 0x222c44788850252 0x4403a811901fe 0x223c6898726812f 0x146c28e82888253))) (q (q (w 0x27cc41483ab0d0e 0x225444884f3054a 0x7cc4c68543170a 0x57e447888b017e) (w 0xd7c48b82631e51 0x22341f386d11052 0x7cc3b1898d02be 0x3fc445888f110a)) (q (w 0x1d408c80970252 0xc1c12340118022 0x162c31d40759026 0x4660398341012f) (w 0x4a65b885371e4d 0x3a220afc4e30c49 0x11142b18c170a1e 0x204c2d381270226))))) (q (q (q (q (w 0xe3426a881f1002 0x25a089c1f30ec6 0x44c0398341060e 0x1c0c0f98b8509aa) (w 0x44e26a80270032 0x8860408bbb1311 0x17dc0428d5105b1 0x23d440d8e81020e)) (q (w 0x88400a81131152 0x2a0c04f824909ce 0x12c40e185068227 0xb240ef8be51646) (w 0x2c7c138813f07b2 0x70e29286610ac2 0x135430781eb0cfd 0x10241f483c10aca))) (q (q (w 0x36e43288e77088a 0xb6404280a1097e 0x7ae26183ab0e7e 0x540dd8a350cb1) (w 0x130c2c383ab03d6 0x26545c287c10f0a 0x7ae0f9838d0aea 0x192427e85eb0f75)) (q (w 0xd0400b84a9195a 0x16bc08d81171866 0x1afc5c287630e06 0x7cc00c82b10c76) (w 0x41c2ab83070dd2 0x238474088d31d0a 0x20e442d88f51036 0x139c0f588a9120e)))) (q (q (q (w 0x4454181130386 0x45e1e2849a802f 0x1c0c0d789150325 0x92208dc0190d46) (w 0x5408d802709aa 0x1b2a118c11700ae 0x8c608b82310a62 0x1d82121c5471209)) (q (w 0x91e45688a90b4e 0x143c3c5858d1075 0x135467b8561064e 0x130c6b3848f1866) (w 0x7cc5c283c50796 0x15d43c2838d0f82 0x14946f042638462 0x33dc01342898aba))) (q (q (w 0xa76039881c804f 0x204c3f08089104d 0xa7403988171002 0x3a0412140898756) (w 0xd846bb424391c2 0x306423e81a309aa 0x2c7c28782430112 0x161c01381df0782)) (q (w 0x2c4458c84c306ba 0x15740018e8f0512 0x1f043c2823104c6 0x15d44ca8b850ec6) (w 0x5c044c1f3071a 0xb5c20a40178022 0x227c2d38d308347 0x722131c8ad1152))))))) (q (q (q (q (q (q (w 0xec472681910406 0x169c51a8d3106c6 0x6ec6d485750f0a 0x920e4c0190e06) (w 0x188c0c880bb0216 0x1ff43768711097e 0x36a446b8e3b0506 0x640e487030376)) (q (w 0x15d43c281f3132a 0x19fc0858190804b 0xd1205dc6ed0e22 0x6462388c230146) (w 0x7260e785a7103d 0xc1c27d8ccd0c75 0xa0e1c687a10b4e 0x52154c5a70cb1))) (q (q (w 0x11d45044297852e 0x17b41c2878705c6 0xb56083880a8593 0x207216bc89f0cfe) (w 0xb5c15b82d9839e 0x50c00a80190e06 0x143c1a842dd809a 0x139c2f082430ab6)) (q (w 0x234c482811b15fa 0x5416e88a911c2 0x15dc3b18b010286 0x119c35684d503e6) (w 0x13400882c9070a 0x119c21d4017802e 0x161403582d88237 0x50e00c87030376)))) (q (q (q (w 0x47419b86350dc1 0x9c4297867109aa 0x2fc121c5250ac2 0xb6667b86e084e3) (w 0x68c09385571001 0x1c0c16c82b900ea 0x4a40d1c0190aee 0x52138c271017e)) (q (w 0x86c00a421d843a 0x2c605880148437 0x520e3c1c70029 0x93405a40ad815a) (w 0x9a61348014816b 0xaaa112c24d0449 0x86400a42ab849a 0xa4614880148433))) (q (q (w 0x52050c0a10029 0x97400a40b38166 0xa4e149801484bb 0x52156c24d0559) (w 0x2a7c00a42df95ee 0xb8e4e3801485c3 0x52173c9750029 0x2d7c00a430195e6)) (q (w 0xc861268732860f 0x52192ccd50029 0x2c2400a435d925e 0xe1e65b801486cf) (w 0x521c4c4690029 0x27e400a439588ee 0xef6126848a8737 0x521e0ccd30029))))) (q (q (q (q (w 0x2da400a43d9976e 0xfa66a2801487c3 0x521f6c5fd0029 0x333c00a43ef99f2) (w 0xff6126864c87f3 0x8e2204ca010029 0x27bc00a4239849a 0x108e5088014882f)) (q (w 0x52212c4ed0029 0x934352442f9b62 0x10de126865c8867 0x2d0a04ec09d0029) (w 0x370400a443b849a 0x116627c8014889f 0x5222dc8790029 0x9346ae44639496))) (q (q (w 0x3c612680f088d3 0x5223acf050029 0x31a400a447795de 0x122e5de801488fb) (w 0x5224bc59f0029 0x93437e449b99a2 0x33612680cc893f 0x520e9c1d30029)) (q (w 0x1c2400a44a99baa 0x2ae0558014896f 0x52260cd3d0029 0x93417242c18582) (w 0xece1d9801485cb 0x520f1c1e30029 0x4e400a4135826a 0x5560aa80148273)))) (q (q (q (w 0x5203fc24d00fd 0xa3c00a40c5818a 0xcc61988014851f 0x52264c73f0029) (w 0x55c00a44df9c9e 0x7be0f7801482af 0x52113c2270029 0x9341fd44ed99ae)) (q (w 0x13de52f801487f7 0x520a8c1510029 0x1c8c00a4215842a 0x25604a801489f3) (w 0xcfa14ac2950029 0x9340bf433f849a 0x1a6126806882ff 0x1382109c24d0425))) (q (q (w 0xa2c00a44e1849a 0x69612681a48517 0x520e0c1c10029 0x20400a40a5814a) (w 0x93637c80148103 0x5202bc0570029 0x3400a416782ce 0xa6e14d8014801b)) (q (w 0x7da00ac2210029 0x47a016c0cf005a 0xd5c0798a731506 0x2adc22180150bae) (w 0xf0401b8dbd072a 0x13e40408171006a 0x1b4a01ac0b30692 0x22a445681bb0b4e)))))) (q (q (q (q (q (w 0x39c2e8411f806a 0x27c60787d30132 0xb941af8d948133 0x64c2df80990426) (w 0x64381811f0376 0x354208fc011006a 0x2640c141f78152 0x1c0c08f8a8311da)) (q (w 0xd600880350032 0x34040e383590711 0x113c0e0842f052e 0x3f44af867e8133) (w 0x47e25f808502e2 0x23b20e3c09914f2 0x71c04c82138306 0x10bc1af814a8133))) (q (q (w 0x84a0e3c44f03a6 0x2640e38a79023e 0xa2c00881f3132a 0x26601a84c9042a) (w 0x36a44af80bb0985 0x1c0c3c282630326 0xe3400c85750f82 0x26401a85bf0376)) (q (w 0x5e415288388177 0x2ec47681c79036 0x72469840bb8022 0x1f0438187850986) (w 0x7261c680190aea 0x20e41af868d0701 0x234c26e8b890a2a 0x724476890711c2)))) (q (q (q (w 0xd601a80990176 0x52c0f3835708b1 0x704050842f0bea 0x132410a844f03a6) (w 0x1fc2808e428133 0x59c11c800f19ca 0xd40268a8300f2 0x20e40bc881a806b)) (q (w 0x15c55e80a480f3 0x2c2c1ae831480af 0x1fe14b80a10bea 0x3c842878f291b29) (w 0x15c35b807f14f2 0xd40088417037a 0x11b46138b728177 0x303c09f837d080e))) (q (q (w 0x3cc54187d30356 0x3ce2b98c0f027e 0x1ac15b81c70f5d 0x4401a80bb01fe) (w 0x3a0c16b88a88297 0x3ce01a80f30296 0x1faa0a5c1430305 0x7cc4ca8541056e)) (q (w 0x52e0a5806882cf 0x4407980190dde 0x1742079c0350176 0x39c00c8703163a) (w 0xb62073cc0f0fa6 0x643518703035e 0x1bbc073814a82f3 0x2ec07981790032))))) (q (q (q (q (w 0x39e008803501fe 0xf9c3688eb71071 0x1ac15b8a550f5e 0x15d43c282630006) (w 0xaf40bc8577143a 0x3cc07f80bb01ce 0x50c03c414b806a 0x52c033891706be)) (q (w 0x19e01a80bb0022 0x1fe41f3808f19cd 0x19c034816711c2 0x6437780e7057a) (w 0x2ec07981f3132a 0x14aa01ac03501fe 0x2840e08b0b08ee 0x4ba033c0c5052e))) (q (q (w 0x66460340698266 0x2fc0188d9480f3 0x4008803500ce 0x4403382410572) (w 0x2d2000c035017e 0x3694034835f1b5a 0x143c5c44031951a 0xa8c69185091afa)) (q (w 0xbdc26683830912 0x5b407e8d7112be 0xcdc1ac8607023a 0x15d44ef80190e06) (w 0x140c19040678572 0x47409f81250332 0x3f40b8816d0136 0x19c1bf82f71ae2)))) (q (q (q (w 0x18dc05b85bf0b12 0xb640c981b90316 0x2fc00c87030196 0x3654000809f006a) (w 0x27c00080cb0062 0x4401a80bf016e 0x26c09680788063 0xab40b8816d0fa6)) (q (w 0x35c40f680fd0256 0x2dc41af82f70702 0x18dc02282d90346 0x64381800102fe) (w 0xc60188035017e 0x4018817901fd 0x42000c035017e 0xaea000c001011a))) (q (q (w 0x4605980a5062e 0x435682710225 0x6bc312881c8063 0x8c426a80bf0dc2) (w 0x45c35682490022 0xc400c86a30e06 0x5d440d40118002 0x2640f587f91072)) (q (w 0x2a0c0e184e70022 0x17da00bc001002e 0x206c018c085020e 0x7ac15d88f51d02) (w 0x70c2738011004e 0xb2400b80011506 0x5e00082710002 0xc201ac0010112)))))))) (q (q (q (q (q (q (q (w 0x4a440d82bb1d02 0x183c16e81bd1152 0x134233838509aa 0xe343e08011006a) (w 0x2fa008c001002e 0x400b8011078a 0x474781a28063 0x4405f8031002e)) (q (w 0x142c13f87e88023 0x1e8422284fb02c2 0x414023838d0aca 0x181c0fd82be802f) (w 0x18bc188830b108e 0x7dc31d80af066e 0x202415d82e5024e 0x92444684d50322))) (q (q (w 0x4144148891013e 0x226444a85a7002e 0x440b08001110a 0xdfc1ac8d14802f) (w 0x1f043f48e670706 0x5c445838d099e 0x226444a85a702c2 0x11c1c240178022)) (q (w 0xc60088001020a 0x156c50483bd1475 0x28ac2f6823f0f0e 0x400b803102c2) (w 0x3a3444540178022 0x143c1e28249111a 0x41441480470ac2 0x2141ae4031912e)))) (q (q (q (w 0x22341488c9d0706 0x222c144825f08aa 0x1fc02b84170fd2 0xc40018899132a) (w 0x4444281f30ec6 0x79201ac0170002 0x45c4468b11024e 0x11644b81051052)) (q (w 0x1fa468a8e670705 0xd4022888b099e 0xc41c687c10006 0x221400b81f30ec6) (w 0x225444c85a70002 0x8dc73f40038022 0x1d4467681690dfe 0x362c03581b5024e))) (q (q (w 0xe140de888d09aa 0x22444428a2b08ce 0x225c00081051052 0x6435181f3170a) (w 0xc08d80111116 0x5c0f987630062 0x4444a8001110a 0x14943c5888c8007)) (q (w 0x11c2b0850f1052 0xc4428105017e 0x5c2000c0010022 0x1c541bc826d0782) (w 0x4600084968007 0x22a44518e6108c1 0x5e000842d115a 0x1114134802b019d))))) (q (q (q (q (w 0x26341bc859704da 0x38843e587c90e3e 0x2274451845f0fd6 0x22a42d38001085a) (w 0xae0008e930166 0x10b444e8e831259 0x111427d40318002 0x1f1c1d18a410882)) (q (w 0x3a0c7108a7b0c66 0x6ec13e8031030e 0x227421685a70056 0x445188a9115a) (w 0x9cc12a402b884e 0x6438c86ef03f6 0x2032018c1bb0b4e 0x169c00881bb0bce))) (q (q (w 0x4600088bb117e 0x69c025800309bd 0x440598303071a 0xce425640358992) (w 0x38c3e082850502 0x116181838d161a 0x23a447880479246 0xac541803510ae)) (q (w 0x118447840358022 0x4c4af818511da 0xd60088303006a 0x127c1fd80a314d5) (w 0xd400883031c3e 0x19242538c2080cf 0x1b2435387b90e62 0x75442d833b0672)))) (q (q (q (w 0x137404585af0b62 0x61400940698af6 0x23b401888f080d7 0x1ac03fc85711d2) (w 0x2a0c2df803500ce 0x2032008c0110056 0x22d445f88b11266 0x69c015c0011176)) (q (w 0x257c0d640358022 0x233449183ab102a 0xc0c01a88ed00cf 0xa01ac0110056) (w 0x12c39480ad071a 0x440158303006a 0x265408f40038992 0x2a34090402b83e6))) (q (q (w 0x38f401588b0806b 0xae00088bb116a 0x1ac476806711e1 0x44001802b0606) (w 0x38f42ef88b08007 0x22dc45d88b5117e 0x4412d85bf0002 0xc445f40118006)) (q (w 0x227442688b71176 0xc008806b0002 0x228a008c5bf1506 0x2a0c2df801100fe) (w 0xf4c1ec40038006 0x20b403280508023 0x1fb42cb876f133a 0x444e88b51166)))))) (q (q (q (q (q (w 0x1464028402b8b7e 0x228c46d87f31066 0x2f4287871702fa 0xcdc56b85390056) (w 0x107c2358c05080e 0x18c414d8011088a 0xc2f685bf084e 0x1e046fb402b9506)) (q (w 0x13746cc844508a6 0xc600088b51162 0x14626e81530b2d 0x1c744f0898d04ca) (w 0xc418182670e2a 0xae00185ed0056 0xc614d8b21092d 0x1374032c1490cfd))) (q (q (w 0xc445d88b51162 0x400185ed0056 0x23344af806480cf 0xc4033806b11da) (w 0xc2f680010056 0x25f422285968057 0x26343c2858f0b4a 0x8e42b3841d0aea)) (q (w 0x22d400088bb0376 0x16d4001802b0002 0x1c4446640318006 0x182a033c8ed00cb) (w 0x101c4ce406b866e 0x25f4222841f1e42 0x445d83630b4a 0x1fc0b188b080ff)))) (q (q (q (w 0x445d88b50376 0xac11c85671506 0x4044be407f8006 0x18ec32185a515ae) (w 0x1102044c4dd0ae2 0x22e23980a307a6 0x1fc00180311642 0x2243c280668063)) (q (w 0x159c18180310aea 0x1fc001802b0472 0x5ac04286528007 0x1a54015c11d063a) (w 0x1bcc17980fd0216 0x9d400c87030376 0x1faa018c303022a 0x118414384d50a16))) (q (q (w 0x2c3438a8267115a 0x19e000889d071a 0x19a008c46f0021 0xc00088a9085a) (w 0x1184271880c80cf 0x22ec45f807f8652 0xc9c29b803a8133 0x142c2e58a2e8077)) (q (w 0xec41e82870fc6 0xc0c58680e30cf2 0x19c00180010132 0xc9a033c38d0e2a) (w 0x3c34091409f851a 0x2a0c03b8c7f0ab6 0x27c11a80111162 0x19c2f682671176))))) (q (q (q (q (w 0xe342ba87150f0a 0xb8a008c0030002 0xdc1708b230baa 0xc9c06181710586) (w 0x1182033c0810166 0x27e45d88bf0652 0x135404f83030075 0x131431d409f864e)) (q (w 0x6ec51a80190e06 0x2962ba87850b4e 0x2de45d88bf0652 0x2dc1818e1f073d) (w 0xc6204fc001013e 0x22ec2ad81bb18de 0x8e413385670a1a 0x1c543c2809f0bda))) (q (q (w 0xc000838d0aea 0x31e42e040118022 0x2ee1a28562813f 0x262062c46f0166) (w 0x2e1415440998002 0x158426a81f30c76 0x5204ac525012a 0x94425f401580ce)) (q (w 0xa0414387190fde 0x142c2b2844509f6 0x35a426a89190afe 0x1e8418184610b4e) (w 0x7cc4ca838d0f82 0x2e1432c85750f0a 0x16fc04a801503e6 0xf0408740158606)))) (q (q (q (w 0xfbc1f4829312c6 0x15c432185f1090a 0x13541eb8ae111ee 0x30c29b80670dbe) (w 0x5479a8839064e 0xc54180990606 0x16ec18c40158022 0x17b411f87870ab6)) (q (w 0x560018a83002a 0xb62033c001016d 0x172c40f40958572 0x142a05bc2490133) (w 0x2dc13180250132 0x1c0c0e785750f0a 0x6ec17780950032 0xc0c00c87030b7e))) (q (q (w 0x96001801500ce 0x14dc33884d50f05 0x75441c8337064e 0xc0c01289071e6a) (w 0x441c6871500ce 0xd42008c0150006 0x1e1c286826b0ab6 0x5400885ed0472)) (q (w 0x3b2408c40038006 0x2e1400c87031022 0x11c405d401183e6 0x35c24087f8802b) (w 0x1fe2012c26d04f6 0xbca033c81b0302 0x9b413481b105aa 0x25600c87030cc6))))))) (q (q (q (q (q (q (w 0x2662bf85790c51 0x8b410780db0c3d 0xbcc02a801b031a 0x188c4ae8c7305de) (w 0x6e13e81d50376 0x25414380a10fd5 0x2de3a080958cc6 0x552065c0011d25)) (q (w 0x39e05981f1023a 0x227a079c0a31d21 0x22ca07fc8a90e22 0x22c2080c8b503d2) (w 0x44e45a88bf0d1e 0x421680951139 0x155c4064095915a 0x135a08cc2b9022f))) (q (q (w 0xcec19c81d70316 0x1c0c071866318e6 0x15d452480990032 0x46408dc3030572) (w 0x40018589012a 0xae42ab8012812b 0x8740f182e68027 0x1b60f8815100da)) (q (w 0x32c15c8013022d 0x1e208fc0950002 0x131c27b812d0726 0x1b4181855501fa) (w 0x1b60ae84c10572 0x155407e83e90081 0x46403682b90606 0x47c04a80010006)))) (q (q (q (w 0x37a4227406d85b2 0x14203cc04107d2 0x17b4028c267131e 0x4451889d085a) (w 0xf24010409580da 0x10fc19b81dd0c7e 0x3394085810918e6 0x3b6438186a31256)) (q (w 0x1de43b687710c86 0x137428783e51262 0x13414a8b2d17a2 0xca442682b90b12) (w 0x1b40008003116a 0x162408d4021812a 0x8404a80030237 0x113c04e83928043))) (q (q (w 0x484748870b0dc6 0x1b400180010042 0x84278806c8043 0x5b427b83cc8043) (w 0x1b626080fd020e 0x22b204acee31061 0x8404ec89d1c3e 0x121c080411f8002)) (q (w 0x22dc26e81130d06 0xe343b688bf116a 0x48e00080030b12 0x40108303053d) (w 0x48e091811f0572 0x45e15c8001022d 0x2cfc2154125823e 0x1354031881f07b6))))) (q (q (q (q (w 0x322031c537064e 0xc0c031883d07b6 0x48c08f80211c3e 0x46444e4063824a) (w 0x94c17c40c98002 0x474303824506da 0x31cc04c818b02da 0x1c0c52480fd0212)) (q (w 0xae400c85750aaa 0x8418182d90233 0x3242da80c900c6 0x47e2398b7280c7) (w 0x48e08581b905e9 0x8406483030231 0xc05f82d900c6 0x9bc19c83528007))) (q (q (w 0x2c3407188631252 0x18ea010c3031da2 0x23c44948727078e 0x861818ed10042) (w 0xe6a031c27d09b5 0x404e4125827e 0x49e362880a813b 0x1aaa094c11d06d5)) (q (w 0xcf4281897f0ad2 0xe431a82e3145e 0xe6c26f811d0266 0x6c417a80fd024a) (w 0x13cc2458abd0c2e 0x292400c87030002 0x109c15c80030aea 0xdc03740398166)))) (q (q (q (w 0xecc122811d0736 0x2cc01c84a903f2 0x8ac48240378006 0x1db4477890b11aa) (w 0x7d201cc38d0f42 0x6fc06e82810672 0x35c433180e30316 0x26400c870318e6)) (q (w 0xbfc2ba8a490572 0x2692037c38d0e2a 0x6dc32385430402 0xbac0d38b0d11ae) (w 0x1e141c6876d0daa 0x18b425385771602 0x292427285690c52 0x1ba06ec2b90aea))) (q (q (w 0x27dc47888cd0412 0x13942b4862d01ba 0x2c042ba8a490072 0xdc08982b90aee) (w 0x5e00b80030002 0xd666281570069 0x5c40b780fd0251 0x28453c8da6806f)) (q (w 0x1a7c3508037010a 0x15d452481f3132a 0x32c02b80350572 0x5e0018001002e) (w 0x20c48340358486 0x20741a5883a8073 0x20e001805680df 0x143c300806b0ced)))))) (q (q (q (q (q (w 0x16402a85470862 0x129c24a86430182 0x1d8c4ca862d0c52 0x355c2ba8a4903e6) (w 0x17242f185e50bc2 0x1ae2bb8b0107ce 0x13fc21884a50891 0x1a6402c80550a8e)) (q (w 0x179403582b30dba 0x227c6ab83e70b92 0x7cc3b189950106 0x229442485771602) (w 0x22844558f091152 0x1c5445682ff006a 0x444e8003071a 0x191c1d3852880ab))) (q (q (w 0x178c2538b61036e 0x1aa460d862d0bca 0x22fc45888bd1592 0x2643c2884d1176) (w 0x1662ba8a490572 0x12ec1ea833700f9 0x454486eb01c6 0x164001838d0e2a)) (q (w 0x1a82035c0010006 0x1e142728dff1ace 0xae400185751492 0x154041805900d6) (w 0x40018017006a 0x35c40df83ea80d7 0xc0c05e86f30412 0x235c01c8201036e)))) (q (q (q (w 0x1ac483890b161a 0xe3438a800100b2 0x15d43c280190e06 0xd400185771602) (w 0xd604180550572 0x444e82b90d3d 0x39c16c40398006 0x15d452483c50072)) (q (w 0xbb42e940558006 0x17c44f83ab1bfe 0xc45488ab1142 0x36e422a8bfc80b3) (w 0xdc04280a11b4e 0x15402c82b90d42 0x26541e283cb0072 0xc2ba8a4903e6))) (q (q (w 0x91a00bc035002e 0x5c00185750f0a 0x3c542ff8cf0806b 0x22fc45e8ac90ed6) (w 0xc40e40399176 0xe3438a890b0eea 0x2c0400b80350072 0x1bbc2ba87850aee)) (q (w 0x15600080030032 0x6ec78a836918e5 0x15427282b90c12 0x1bbc00080350072) (w 0x15d43c280190e06 0x5c00185771602 0x401c889c80ab 0x15d43c280190dde))))) (q (q (q (q (w 0x5c00185771602 0x2414181801a8073 0x1bbc1c687151216 0x5c00180190e06) (w 0x2e8c18f401b8072 0x6c10280598ef6 0xe400b8055006a 0x22b405b80c8802f)) (q (w 0x6e00b80c90236 0x59201ac0a11d21 0x1b1c02e81090b8e 0x7cc3b1824506d6) (w 0x29242478ea51c66 0x131c19140398aea 0x1c0c03a8039023a 0xf1402ac2b90032))) (q (q (w 0x416c8037006a 0x32400b85890006 0x6341ce401b8036 0x17e04e801a80bb) (w 0x1624010406b822e 0x20e2508ea08043 0x20f403e878f1619 0x154419b833d1c3e)) (q (w 0x5c000806b0042 0x8602f80030036 0xcec08481b303e9 0x14c18f843d0672) (w 0x8143bd860900bf 0x264377854b08ba 0xae409185751492 0x9f400180190e06)))) (q (q (q (w 0x238c00f803880d7 0x25c200fc5751492 0x8143bd860900be 0x9f403583c5003e) (w 0x15d452480990dde 0x6438182b90246 0x392402c401f8006 0x17416c801f1216)) (q (w 0x1bbc00b85890192 0x84001801b0032 0x6e42c82de802f 0x23c22a85c50861) (w 0x9a00fc6190dce 0x112010c017017e 0x11e445a40278b4e 0xe600088b71176))) (q (q (w 0x69c42b88e9008d 0xe600b80210072 0x15c420784af0b71 0x24a434385971c42) (w 0x2c3405e82330672 0x241c45f88f10bde 0x1c54010803910c6 0x41c687c10eda)) (q (w 0x22c407e80428073 0x22d401a805702e2 0x10e00080031176 0x6438183030035) (w 0xc0f98b850086 0xd40b7817101fa 0x133200dc0390002 0x5a432482e9094e))))))))) (q (q (q (q (q (q (q (q (w 0x31d46df80530f7a 0xc1417e82730762 0x137451a8da906c6 0x169c49a8f150ca6) (w 0x22ec45a81bb014a 0xe343e0884d116e 0x2e1400c87030dde 0x8142ba878503e6)) (q (w 0x2e242f0815a8087 0x190c034833716ea 0x1374181857103aa 0x10c13e86b11c42) (w 0x1f043d08715002e 0x40f98b85071a 0x152c010801b040a 0x3c52021c0030072))) (q (q (w 0x241c45f803106da 0x152c00d804311fa 0x8400c86ef0072 0x5c05f80030002) (w 0xe608485808037 0x78424483a50995 0x33a415782b10f12 0x1a8c31d836d04de)) (q (w 0xe42aa40438032 0x22ea01cc0f70d22 0x5c45f80bf00fe 0x208c01340458002) (w 0xec1cf8a2f106a 0x1c5419480e30cf2 0x8400080bf071a 0x9e00d8017008a)))) (q (q (q (w 0xb4c1d086db00f1 0x1fec0bd883a808f 0x1fe434287ee80a7 0x20bc342883880b3) (w 0x10202cc05902f6 0x1574023805d877e 0x6c05f8057008a 0x11e0138003002e)) (q (w 0x15e05f86e50415 0x2143218207019d 0xf7c4b88571066e 0x13bc03784d503aa) (w 0xb4c1d0850b0652 0x64377838d0e2a 0x19ca02fc55d04fa 0x2a2402b40698842))) (q (q (w 0x30c034848480af 0x7c75740698a6e 0xcdc19e80690fc6 0x10200fc30303aa) (w 0x15c00f85310186 0x265400b802100be 0x1e8438a8001083a 0x6c00c86ef071a)) (q (w 0x11c0228003004e 0x8616985b2803f 0xc2ae801f1d9a 0x114013801b002e) (w 0x138c04b8072802f 0xca440680ed05e6 0x640f98703170a 0x406480bf1176))))) (q (q (q (q (w 0x11cc0168b728037 0x73c45d401f9b42 0x1caa013c0190e06 0x6c586826d1cc2) (w 0x228c000842d002e 0x9b4276402d8196 0xc3798b0d0362 0x64381801b009a)) (q (w 0x11600b82d90572 0x4e16c801b0026 0x151402984450185 0x1542c485690d42) (w 0x21405080751c66 0xdc38189951492 0xae400c81f30aea 0x4c0228467018a))) (q (q (w 0x6c001800105b2 0x18e42c94013802e 0x12a461283d906ca 0x88c5e683011b7a) (w 0x2fc02680030166 0x165c40a4037802e 0x30b41a0861b088a 0x9b427683ed0362)) (q (w 0x64586876d0e06 0x2fc0268003071a 0x11600d80170026 0x5c40b78c9f05c1) (w 0xc02280bf006a 0x4c00b8001009a 0x227c1d582ce806b 0xdc0f98b851152)))) (q (q (q (w 0x2002022c013017e 0x12e451783ab00e6 0xc0c01d80bd0cf2 0xe3438a801b0002) (w 0x2fc01b81f3170a 0x4e02280350026 0x13b40d8806d05e5 0x15c4321866d0c22)) (q (w 0x14dc061832709aa 0xc00c8703009a 0x119c03c4037802e 0xc0c01b4045802e) (w 0x6c01a8013008a 0xd1c0dd8ec28027 0xd642488a51152 0x31cc07e824f0171))) (q (q (w 0xc0c07180351ae2 0x9d413780190e06 0x53400d8013161a 0x228c741872a806b) (w 0x4dc5e78082806f 0x1162c485fb0a6a 0x14d4327840118f9 0x17a42a7804f008a)) (q (w 0x66c122811d01b2 0x62c0dc824f12de 0xae46b88c730132 0xd42c480370672) (w 0x420e898d0bf6 0x64381838d0f82 0x9bc13685751492 0xcdc0098b0d04ea)))))) (q (q (q (q (q (w 0x6c181801701c6 0x1caa01ac003075e 0xc0c01a89d309ba 0x5c1c687150002) (w 0xd600d8b0d04da 0xde4518e83029d 0xc0c022c4dd029d 0x7a027c01b008f)) (q (w 0x13c3f9801f8146 0x5c00983030c82 0x13e00d8b0d04da 0x25bc3d68da90b01) (w 0x23a447787af119a 0xc027804510ae 0x6438186ef161a 0x38c00980370672))) (q (q (w 0xd405f801b0606 0x1fac1d1811e806b 0x3c240c38aaf01fe 0x5c08c88a31152) (w 0x9bc30640378006 0x36c085869303fe 0x16b437982f305a2 0x3a0c71081bb0ae2)) (q (w 0x212445288a31152 0x1c0c1c687c10606 0x1fd4018404f8032 0x9b413d801f0d66) (w 0x24da029c303022a 0x14c1b686b11e2a 0x81400c86ef0002 0x15d43c28037009e)))) (q (q (q (w 0x152c00d80170606 0x14e0098003006a 0x183c018804311a5 0xc0c08a838d0f82) (w 0x23b2021c609031e 0x10c26e88e90062 0x6cc01c40438a96 0x23d4469801d0122)) (q (w 0x3c544b8860d10b6 0x10c1b6833b0672 0x81400c86ef0606 0x3c54517401d8a96) (w 0x14c00e403986da 0x2e143c28037009e 0x17ec000841d0aea 0xc01a854b002e))) (q (q (w 0x7600d83030026 0xb401bc119017d 0xd400d8303003a 0x1614454401d8026) (w 0x24407b402d8026 0x194c37980110126 0x1f8c10281bb003e 0xec41d8a2f106a)) (q (w 0x38c320802d0cf2 0x1c0c1c687150606 0x9d4137826d0032 0x5c001801d161a) (w 0x37e2008c01b0026 0xd63f5801f8a2e 0x19e401d801f0fc5 0x1c541368011006a))))) (q (q (q (q (w 0x4c1c68b0d0c82 0x6c1818017003a 0x64381802c8023 0x4540188024803f) (w 0x15c43218671066e 0x14dc19384d50c1e 0x961c687c10606 0x3a040dd86970055)) (q (w 0x1bc01c86090dfe 0x119c009801f004a 0x1c5400d83030022 0x6438186ef071a) (w 0xe00b8003003a 0x429b8df9024d 0xdc001401f81aa 0x74008801f0026))) (q (q (w 0xe00d8303002e 0x241446a83ab0539 0x1c2c06b4011818a 0xabc5e140138902) (w 0x15842aa8be50962 0xb6c23d803f00da 0x16404a401781ae 0x6c19480168037)) (q (w 0x111423d82db01de 0x2e1400880c501ae 0x1422008c01303e6 0xc0b040178932) (w 0x7669a84628037 0x226200fc46f0175 0xc443808d028e 0x2822012c01b0002)))) (q (q (q (w 0x2e341f185cd0bc2 0x111450d88088057 0xb61c684dd1b32 0x94016801f111d) (w 0xc60018001110e 0x95c12c82030b6d 0x9ec19c833b01a6 0x2a43f4867b108e)) (q (w 0x1bbc01880850146 0x221c1c680190e2a 0x225444888850002 0x3c1a018c01b0006) (w 0x1c54045867b066e 0x1eba01ac3b7071a 0x9ec306802d08de 0x225c01584730fd2))) (q (q (w 0x2c041db80351b16 0x444385770062 0x234012801b0006 0x1044489402b8006) (w 0x18a432b806303fa 0xc6c3bf879d0ad6 0x1bbc52481c50d32 0xce419d830d0f42)) (q (w 0x3b441c680190aea 0x732016c27d1c1a 0x383476886ef0672 0x221a018c27d0032) (w 0x21144428001005a 0x15b2016c0031122 0x7ec19c830d081e 0x3b441a6865b0222))))))) (q (q (q (q (q (q (w 0xcfc44680311c1a 0x221c2df8589005a 0x224442288850002 0x2264447801b0006) (w 0x19ea016c02b0006 0x380c19b8627149a 0x13840d285670c86 0x143c414823915ae)) (q (w 0x22341c7848f0a2a 0x162400d8427014e 0x211400088870b7e 0xc6001802b09ba) (w 0x6c01883910471 0xb4001888f0056 0x2de46cf856e805b 0x223455e88471826))) (q (q (w 0x2c0422280fb18b6 0x4442bb8d990a1e 0x13744488589084e 0xac05f80030056) (w 0xc4478d8b112e 0x35a015c02d0036 0x1774016c46f04da 0x20a419e8e0d1132)) (q (w 0x44438885020a 0x234015801b0006 0x38e420a402b8006 0xd6001808c8063) (w 0x196a01bc4ab06dd 0x1aec442403988a2 0x3b24325403b910e 0x3a146f1403f9196)))) (q (q (q (w 0xfe1f9803f0756 0xee00180010075 0x2032021c5b3117d 0x1762027c0410d6a) (w 0x13a439540538d32 0x444783291012 0x9438580250006 0x1fa4229872680ab)) (q (w 0xac001888f1116 0xc242a4405580aa 0x31f441486791c6a 0x355c20683e3111a) (w 0x225c6c58cf10b9e 0x1c5457283fd1952 0x222c44a838d0b06 0x221c4428845111e))) (q (q (w 0x143401280030002 0xb3202ac0550056 0x18a41bb89f3056a 0x19b43398643066e) (w 0x17b42b3847f04ee 0x1542c485fb0472 0x150c2ba8a490f82 0xe3438a841d131a)) (q (w 0x223c00d802b1116 0x22144228001110e 0x273202bc0250006 0x76c251837709a6) (w 0x143c18484470b36 0x1a1c0228445081e 0x1542c489f30e4e 0x26342a1864f0f82))))) (q (q (q (q (w 0x222c1c68715083a 0x221c447801b0056 0x221442288910002 0x15602b80250006) (w 0x36645d68543006d 0x1c543b6840b0b7a 0xe34047827b08a6 0x2244447888b0fd2)) (q (w 0xc0008887110a 0x6c02a84f30056 0x1b1c06c810c806f 0xeb42148a1b0d72) (w 0x115c0388445018e 0x944f987270d0e 0x2e144488001110e 0x1db42a181f30ec6))) (q (q (w 0xac445888f071a 0xdc001888d0006 0x18f2012c0350076 0x222c00081330a7e) (w 0x10d201ac0030056 0x31c24884f50b02 0x27cc1d586870996 0x1db44c88b850a86)) (q (w 0x22341c6858303e6 0xac4458891108a 0x6c01a8003111e 0x14a01ac003111e) (w 0x154c13a826f0612 0x113419e8e3501c6 0x224442289f31b32 0x223c00d802b1116)))) (q (q (q (w 0x444380351052 0x22542c88003110a 0xc4428001110e 0x401280be8003) (w 0x662000c003011a 0x9342d083c30162 0x410d80ab07ee 0x41fb83c30a1a)) (q (w 0x6e19b81588007 0x14b475084930b31 0x4ec1aa80490872 0x2d3400040258002) (w 0xd616280008057 0x201bc2170001 0xea4000403b8436 0x14e0a280008093))) (q (q (w 0x202ac1410001 0x4f400040578262 0x17e196800080b3 0x2031c3330001) (w 0xcd40004069865e 0x16e02d800080d7 0x2036c2190001 0xb1c000406f869e)) (q (w 0x1e6195800080eb 0x203eca0b0001 0x281c000407f97ee 0x23e06f80008107) (w 0x2048cc4b0001 0xe1c000409397b2 0x25e0818000812b 0x204cccdf0001)))))) (q (q (q (q (q (w 0x2fbc000409d8846 0x2966dd80008143 0x2053c4250001 0x10cc00040a99d3a) (w 0x2e621b8000816f 0x205dc45b0001 0x2d6400040c186f6 0x31629180008187)) (q (w 0x2063c4690001 0x1ec00040c9880a 0x32e078800080f7 0x2067cd5b0001) (w 0x17e400040298052 0x356642800081a7 0x206cc6210001 0x2d2c00040db92ee))) (q (q (w 0x37e360800081bb 0x2073c41b0001 0x12dc00040ef8dee 0x2ae055800081e3) (w 0x207bcd5f0001 0xbec00040fb8582 0x40e52e800081ff 0x2082ce990001)) (q (w 0x4d4000410995be 0x43609c80008217 0x2088c28f0001 0xcc00041178662) (w 0x4660f780008067 0x208dc2270001 0x87c000411f83b2 0x25c18084588003)))) (q (q (q (w 0x12424e80de812f 0xa4423e8123821a 0x1b402d80ef09d6 0x3be149849a80db) (w 0x1ac0cb80b1012d 0x25204bc08f0206 0x11c4594103956a 0xc94556801c808f)) (q (w 0x47a00ec0b30156 0x2ae26480f1015a 0x1241e0826d01f1 0x1b40d5848b01be) (w 0x15cc55e80970736 0x12654180530156 0x1b64588be30089 0x37e45e8a890089))) (q (q (w 0x12cc05681950211 0x3f42848083013a 0x257c2a9868b0a1e 0x2ac02480530cfa) (w 0x8ea041ca8300a6 0xeac447857513be 0x20c04ec8ed119a 0xac03040498092)) (q (w 0x6544d0819d033e 0x3314056815707c2 0x340f8844f02de 0x2a0c02980ab0092) (w 0xc040e883f8801b 0x2cc01d830701f6 0x37ec1ff86748057 0xd41dc8d610be6))))) (q (q (q (q (w 0x2b403d80d500be 0xd9c01581030332 0xec26480ab00b2 0x74015c00d1506) (w 0x1874034403b801a 0x8bc26882af18f2 0x5cc4af832901fa 0x1260f98b85015a)) (q (w 0xcdc34380bd1c71 0x2a0c02481170216 0x1db438a8119001a 0x12601d8161071a) (w 0x11c0368ddd0d01 0x1d8c0fc807901be 0x1962023c11d03e6 0x1b0c71c86e3034e))) (q (q (w 0xe343b684dd0d0e 0x15c02381f3170a 0xec00681610092 0xec04e81190056) (w 0xae0828120801b 0x3ec040403b8232 0xec006401d803a 0x2cc00e8170801b)) (q (w 0x1f46c68954803b 0x16402a8057023a 0xb0c1f881de8077 0x5e2908016808f) (w 0x48c5bd80b1008d 0x2af400180970ae6 0x2ea001c00d002e 0x13aa00bc00d0452)))) (q (q (q (w 0x11e02d810d01de 0x41c0768daf0fc1 0x1f041ed8e5907b6 0x2b40874049871a) (w 0x19f402fc16d02de 0x14c54180170006 0x5c200bc01d0007 0x1860cc80ad01f6)) (q (w 0x1324055809500b2 0xe00b80031506 0x3ac58f86690ccd 0x5b402f8e7700ea) (w 0x226202fc44f0122 0x31e4039406d9cb2 0xcdc039c375041a 0x1b417882af00d2))) (q (q (w 0x1c0c3e083290092 0x641c68b850e3e 0x5c08c844f03e6 0x7cc5c280728093) (w 0x1a619480190e3e 0x45c05380ad08e9 0x58400b806880e7 0x12403983370236)) (q (w 0xd8438940499506 0x2032039c80519fa 0x195445d88bf0506 0x1c7c27b83c104da) (w 0x1f04194806d0032 0x1b42618073071a 0xe343e081190652 0x16402a8017001a)))))))) (q (q (q (q (q (w 0x1cc428406d8092 0xdc42e1867080e7 0x2b423a8009006a 0x15cc034833700e6) (w 0x584088805900aa 0xc024806d0236 0x27a001ca83002e 0x17c12e811b0022)) (q (w 0x2094060803f011e 0x314c05d81f3170a 0x5b40b780fd015a 0x23400681f10812) (w 0x18404a40118006 0x11c68f844a802f 0x1041708b1900f2 0x15c0068119013e))) (q (q (w 0x13dc07e803f015a 0x7cc5c2808d00e6 0x7402a8059002e 0x5e00880530006) (w 0x46c0098041013d 0x340f98b85002e 0x14c00e8057011a 0x3582001c0030022)) (q (w 0x3656585ed0186 0xc02d8033017d 0x4407380328023 0xe00180bf0006) (w 0x462c189bb04ad 0x107c2468441010a 0xffc25e826d03be 0x19bc0c485030832)))) (q (q (q (w 0x26140fc80790ce6 0xc56585ed0002 0xe7442640018a1a 0x9404c4013831a) (w 0xc241a18374802f 0x960af880c803b 0x2d2019c19501b1 0xd60b7816d005e)) (q (w 0xfe00180b51949 0xd601480350005 0x36416581a90449 0x1260038047816e) (w 0xfe001803f016d 0x16e0ca819700c5 0xc645a80311165 0x27da02fc0570241))) (q (q (w 0xe62ac8ed10072 0x198c13789290715 0xe447885ef0a86 0x44c12d85590b12) (w 0xe343e081f3131a 0xc00c86ef0026 0x9601288868027 0x27ec02d855f0095)) (q (w 0xc0128551066e 0x1a2c1ad40398026 0x16e0f98b85116a 0xcdc47282af01b9) (w 0x16c2a88ed1053e 0x3f44af832900e2 0xc00980391d8e 0x2a470f80928027))))) (q (q (q (q (w 0x24a42a9403980fe 0xc42af88f112c2 0x4c08e805300ae 0xca009c02b0006) (w 0x294c01940298052 0xca4044403381b2 0x111c3df405b8026 0xfc222850f01ee)) (q (w 0x16c6cc8553016e 0xcc009895f0016 0x2052019ca830006 0xce019888f02be) (w 0xa9c23f84b50011 0x120c0e584d88013 0x2406682ab0c26 0x4c00183991506))) (q (q (w 0x17542eb83f5006e 0xcc00380d901ea 0x165428f87268013 0xde00980770bda) (w 0x4c00480770a1a 0x1c0028003008e 0x257c209403f8066 0x223c00481f3170a)) (q (w 0x140038047007e 0x33a004c0030066 0xcdc282401b8036 0x28c066867b08d6) (w 0x1624080801b02e6 0x1c7c5248a830e0e 0x109c00180190aea 0x4c004802901ca)))) (q (q (q (w 0x2da004c00912a6 0x3a405b401b98a6 0x24001810f0016 0x14024400b82da) (w 0x1600180090016 0xc401b8267111d 0x6438f8057023a 0x4009800500a6)) (q (w 0x104a004c0050026 0x2e144af8329008a 0x1d8c6aa86cd03e6 0x14029811d03e6) (w 0x14c01d40098012 0x11cc19b867a8017 0x42f68a45180a 0x605783b70006))) (q (q (w 0xeec23284030885 0x1540008a83148a 0x2bc02980190e3e 0xc40f987630016) (w 0x14c02b811d0026 0x60158009000a 0x1602f80f302dd 0x15d2000c0ff0001)) (w 0x142c26a80230422 0x26000816d01fa 0x5c78f0021 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835123),(1,46),(2,123159195418657),(4,981890282218987635),(5,8855301925677031571470),(6,1085496714356670632),(7,16443531378),(10,123708950847630),(11,14698528925),(12,432),(13,8633769863861075230767),(14,1441187618443493405),(15,132506252337294),(16,72543851166553762892881953),(18,12885844032),(19,8486367000222912339993),(22,132506252337201),(26,1058459172465672307),(28,8855301931730184036384),(30,120950641393689),(32,85771571175457),(33,1080969474155085857),(34,53330676482080),(37,16107331696),(38,16174653495),(39,105563586428961),(40,596758434229317155167916187680),(41,1794203),(42,1269899),(43,1286299),(44,1269907),(46,8855450578556105007137),(50,886432775574753179074023579695),(51,1035907085978050593),(53,11946770586),(55,1581245),(56,63228026224662),(59,1085496717980942542),(67,3579028674007124877329),(69,1085496718249287825),(70,442401),(72,1540250),(73,105563519238208),(79,12618608887594211606583),(80,10402971676),(82,1540253),(90,7600707155339020124207),(92,8633769856713981050927),(95,1892466),(98,1843419),(99,1053945678844493871),(100,134704872505458),(101,1053962723153567791),(105,1080994218401955955),(106,15235260584),(107,132506252345520),(109,1458333),(112,7890714018136336801458600781561871),(113,35738154893344),(127,193),(130,157),(138,35738154893360),(144,123158188490785),(167,436897546729095200),(175,7717969945),(200,15101190289),(202,94018043199622),(204,124804368777350),(208,5387070839943407607837),(231,1396172513025056793),(234,11806425149670160793647),(239,14228750536),(249,428),(259,1099010266178748593),(286,34155954829744962843967513),(287,1085496717913432178),(301,8855473096548940111904),(304,70730204155719030842220608),(307,11807001703881288114208),(316,1080990369439285295),(326,16175161561),(332,1544791300728283161),(336,1008911875553280025),(391,1008911876157349921),(393,1695883),(404,1572921),(416,170427993604121),(441,8892389109848771608690),(442,1441187618913452064),(450,16175079640),(454,413),(459,120958292738163),(464,123709286916241),(474,1085496717913841778),(487,15235178610),(493,16107044887),(498,1585320401323098144),(509,8855473044871289626646),(522,63228093358106),(526,3506368),(541,7084346955458032042031),(632,132506923573363),(645,15101264017),(675,12765628834750780792858),(682,30790016974870),(685,129757473316978),(686,1080992568530608242),(696,7785349176),(698,420),(725,129757137805427),(785,463901001410535438),(797,6980042808),(800,292764765259038737),(808,56630151036942),(810,175926222913568),(817,35737886392352),(834,481941791085035599),(854,16175079631),(897,3547447),(898,12987543778957967622176),(933,4362469408),(945,3514715),(962,3449191),(967,1080969473349263407),(983,1035951066040360999),(1042,1261714),(1081,729142),(1082,132506923434153),(1167,3383655),(1174,34155954829744963448070176),(1199,1835097),(1207,117269494144196338226946082),(1219,132506252411087),(1222,3514721),(1243,34155954748675222285967382),(1255,3383607),(1256,1085481323207401670),(1282,29319845722916825407553568),(1309,1085497268004847784),(1349,1237131),(1387,134156593750236),(1418,10335953035),(1420,1843405),(1426,72846488431781304051630112),(1431,1035858154019414040),(1539,8670987648019868237962),(1577,98416425255046),(1623,1099010266178748588),(1650,134156593750204),(1688,13208337187767436369967),(1788,132506252443793),(1850,15101198536),(1864,123158188392481),(1896,508942495779250208),(1926,1085492319867273425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2543850 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x46446815f1025 0x22009c06f0121 0x260098001018a 0x175430a4023806a) (w 0x39d41e883dd13a2 0x7e4005846f130e 0x8c1898c5300d6 0xbc04280010006)) (q (w 0x24009816d02de 0xbc54580b48017 0xc0b7800902da 0x5bc017801a8013) (w 0x2c004831302da 0x65460340098006 0x14c02c80550332 0x1c4008400b8012))) (q (q (w 0x24029850b09aa 0x404d817101fa 0x684049400b8016 0x4e02c80550142) (w 0x6e3c786630049 0x13c000800309e2 0xca4005800900ae 0x15c027801a8017)) (q (w 0x34c2d5401b8652 0x4420a850f1bf2 0x14c08e850b1632 0x46000800b0012) (w 0x8e004805304c1 0x134063850f072d 0x1fc43f483370a8e 0x190407187fb0fde)))) (q (q (q (w 0x10743b1801b0046 0x14c02c811d0652 0x4402780030016 0x2e07f800900ae) (w 0x92008c0130071 0x54027878f0e96 0xc3568011015e 0x2c000800900ae)) (q (w 0xa6404f400181fe 0x2fa004c80d1176 0x1c05c400b8002 0x3a4402b8b15104a) (w 0x1e00080030242 0x400180bf0011 0x9c0014009910e 0xa008c001017e))) (q (q (w 0x2fc13c830f04b6 0x4e00180090002 0x205444787af0681 0x143c38a8a05139e) (w 0x339456b8655066e 0xdcc064812104da 0x240008003002e 0x14c009800b12be)) (q (w 0xf940328704802b 0x1c74222891f131a 0x143c1ba88750e2a 0x2b5c090833701aa) (w 0xf3c00780db19ca 0x400180770ace 0x2c194895f0012 0x2022007c0150026))))) (q (q (q (q (w 0x3e4af800f0542 0xabc17780450f5d 0x38c3818337018e 0x405f804d0032) (w 0x11444740158006 0xca40078007002a 0xfea003c0090026 0xc007ced107b6)) (q (w 0x28ec285843a8027 0x8fc146804d001a 0x3600080030bda 0x2400080bf0026) (w 0x26da00ac329000e 0x41c41c882f0756 0x75419b80a502ee 0x41c1c683fb0e2a))) (q (q (w 0x1e1469840178006 0x207c40d85750b4e 0xca400480171022 0x5405f800d0006) (w 0x226200ac0070002 0xc439892d076a 0x405f8895011a 0xc439823c802f)) (q (w 0x2c9200dc809011a 0x17b403b855b1e1a 0x5c00d889910e6 0x5404680bf112a) (w 0x1c00480010652 0x32c0298824802b 0x4a00bc003002a 0xca40048001017e)))) (q (q (q (w 0x81c12580d08037 0x190c19b8caf0cde 0xf7c13e8571022a 0x142c01081df09aa) (w 0x157402e8b190742 0x5400380090002 0x6e00d83290006 0x12c02180571049)) (q (w 0xbbc0838b2e8043 0x13406382af0aaa 0x6600c87030006 0x1a1428780e112dd) (w 0xf9c01e801d0ca2 0x2024414888d112a 0x2114448888b112e 0x1d8c19b80a50032))) (q (q (w 0x7cc33180e30e2a 0xc00a8009071a 0x405f8329002e 0x19ac30a40178036) (w 0x37e424080190b4a 0x41426a80410c76 0x2fc1948009070a 0x54003801b0002)) (q (w 0x2032000c017011a 0x1c12003c8870022 0x11144e7898d039e 0x99c59287150e3a) (w 0x14440a40098bda 0x342f6895f0012 0x1c00583290006 0x2c1948003001e)))))) (q (q (q (w 0x21c4474009800e 0x1fa4592844508de 0x24b444c808b0bda 0x24404889510e6) (w 0x400583290006 0xca40094009800e 0x62006c0070016 0xca400680e3066e)) (q (w 0x260058009000e 0x198c0a7802d111d 0xca4004800d10e6 0x102004c0070002) (w 0x45419b80a50322 0x1c001802104fa 0x41948009000a 0x9b43118066801b))) (q (w 0x11bc06b80850146 0x234001800d003e 0x40048005000e 0xff0016) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h43 h55 h59 h60 h61 h76 h79 h80 h91 h95 h97 h107 h111 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2543850 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3918 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1032,(R Z1901 u97 97),Z2875⟩,⟨⟨(R Z296 u66 66),Z4030,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1197,Z2057,(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R u43 Z516 43),Z4147,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1400,Z2309,Z3578⟩,⟨Z794,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3937 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,(R u98 Z1943 98),Z2920⟩,⟨⟨(R u79 Z334 79),Z4055,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1224,(R (R Z2114 u97 97) u107 107),Z3337⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),Z2356,Z3620⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2640 123),Z3826⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R Z2963 u125 125)⟩,⟨⟨Z378,Z4076,Z378,Z378⟩,Z1260,(R u43 Z2174 43),Z3439⟩,⟨(R u79 Z658 79),Z1508,(R u63 (R u43 Z2388 43) 63),Z3684⟩,⟨Z938,Z1799,Z2706,Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1167,Z2034,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨(R u1 Z424 1),Z4127,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R u60 (R u43 Z2231 43) 60),Z3524⟩,⟨(R Z719 u80 80),(R u126 Z1545 126),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3738⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),Z2753,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3923 u76 76) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R u34 Z1906 34),(R Z2883 u55 55)⟩,⟨⟨Z304,(R Z4036 u91 91),Z304,Z304⟩,Z1205,Z2064,Z3317⟩,⟨⟨(R u43 Z528 43),Z4155,(R u43 Z528 43),(R u43 Z528 43)⟩,(R u60 Z1407 60),(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨(R Z801 u15 15),(R u34 (R u1 Z1666 1) 34),Z2594,Z3791⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3944 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,Z1959,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u79 Z341 79),Z4059,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1228,(R u34 Z2126 34),Z3352⟩,⟨Z637,Z1479,(R u126 Z2361 126),Z3637⟩,⟨(R u82 Z910 82),(R u43 Z1754 43),Z2653,Z3831⟩⟩,⟨⟨⟨Z174,Z3985,Z174,Z174⟩,(R u82 Z1120 82),Z2014,(R Z2990 u62 62)⟩,⟨⟨(R Z400 u80 80),Z4097,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1282 u91 91),(R u43 Z2188 43),Z3488⟩,⟨Z664,Z1527,(R u63 (R u43 Z2399 43) 63),Z3697⟩,⟨Z950,(R u34 Z1812 34),(R (R Z2721 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1180 u95 95) u119 119),Z2042,(R u126 Z3222 126)⟩,⟨⟨(R u65 Z446 65),Z4133,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1344,(R u60 Z2242 60),Z3539⟩,⟨(R u79 Z761 79),Z1617,Z2499,Z3749⟩,⟨(R u82 Z999 82),Z1867,(R Z2778 u62 62),(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3928 u76 76),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1051,(R u34 Z1917 34),Z2901⟩,⟨⟨Z316,(R Z4042 u91 91),Z316,Z316⟩,Z1213,(R u43 Z2077 43),Z3323⟩,⟨Z571,(R u60 Z1414 60),Z2330,Z3602⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1723 34),(R (R Z2619 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),(R Z1982 u55 55),(R u123 Z2941 123)⟩,⟨⟨Z345,Z4067,Z345,Z345⟩,Z1236,(R u98 Z2145 98),Z3392⟩,⟨(R u79 Z647 79),(R (R Z1497 u95 95) u125 125),Z2368,Z3644⟩,⟨Z917,(R u43 Z1766 43),(R u60 Z2665 60),Z3837⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3994,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1135,Z2019,(R Z3015 u124 124)⟩,⟨⟨(R Z405 u80 80),Z4107,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1297 18),(R (R u43 Z2195 43) u59 59),Z3496⟩,⟨Z687,(R u126 Z1533 126),Z2450,Z3718⟩,⟨Z966,(R u98 Z1827 98),Z2732,Z3875⟩⟩,⟨⟨⟨Z249,Z4020,Z249,Z249⟩,Z1185,Z2046,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4137,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3546⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1626,Z2525,Z3760⟩,⟨(R u82 Z1009 82),Z1880,(R u126 Z2787 126),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3933 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1063,(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z330,(R Z4046 u91 91),Z330,Z330⟩,Z1217,Z2096,Z3328⟩,⟨Z589,Z1447,Z2338,Z3616⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2630,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z1988,Z2948⟩,⟨⟨Z363,Z4072,Z363,Z363⟩,Z1248,(R u98 Z2157 98),Z3422⟩,⟨Z652,Z1501,(R u126 Z2374 126),Z3671⟩,⟨Z934,Z1782,Z2692,Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4000,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u31 31) u55 55),Z2027,(R u60 Z3088 60)⟩,⟨⟨(R u1 Z417 1),Z4111,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),(R u60 (R u43 Z2226 43) 60),Z3505⟩,⟨Z706,(R u126 Z1539 126),Z2459,Z3724⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨Z262,Z4026,Z262,Z262⟩,Z1189,Z2053,(R u63 Z3235 63)⟩,⟨⟨(R Z484 u2 2),Z4143,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1395,(R Z2297 u61 61),Z3572⟩,⟨Z790,(R Z1631 u31 31),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨Z1023,Z1893,Z2802,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3920 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,(R Z1903 u97 97),Z2878⟩,⟨⟨(R Z298 u66 66),Z4031,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1198,Z2059,(R u63 Z3272 63)⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,(R u60 Z1401 60),Z2311,Z3579⟩,⟨Z795,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1071,(R u98 Z1944 98),Z2921⟩,⟨⟨(R u79 Z335 79),Z4056,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1225,Z2117,Z3339⟩,⟨Z626,(R (R Z1471 u31 31) u61 61),Z2357,Z3632⟩,⟨(R u82 Z906 82),Z1746,(R Z2643 u119 119),Z3828⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3982,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z2965⟩,⟨⟨Z382,Z4083,Z382,Z382⟩,Z1267,(R u43 Z2177 43),Z3452⟩,⟨(R u79 Z659 79),Z1512,(R u63 Z2390 63),Z3686⟩,⟨Z940,(R u34 Z1800 34),Z2707,Z3860⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4009,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1176 u95 95),Z2039,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),(R u60 (R u43 Z2233 43) 60),Z3525⟩,⟨(R Z720 u80 80),(R u126 Z1546 126),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3739⟩,⟨(R u18 Z985 18),Z1852,Z2756,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3924 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,(R u34 Z1910 34),(R Z2884 u55 55)⟩,⟨⟨Z306,(R Z4038 u91 91),Z306,Z306⟩,Z1210,(R u43 Z2065 43),Z3318⟩,⟨⟨(R u43 Z532 43),Z4158,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u60 Z1410 60),(R (R Z2326 u111 111) u125 125),Z3594⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2604,Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),Z1962,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z342,Z4060,Z342,Z342⟩,Z1229,(R u34 Z2128 34),Z3353⟩,⟨Z638,Z1481,(R u126 Z2363 126),Z3639⟩,⟨(R u82 Z912 82),(R u43 Z1763 43),(R u60 Z2655 60),Z3832⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,(R u82 Z1121 82),Z2015,(R u126 Z2997 126)⟩,⟨⟨(R Z401 u80 80),Z4104,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1285 u91 91),(R (R u43 Z2191 43) u59 59),Z3489⟩,⟨Z669,Z1528,Z2435,Z3703⟩,⟨Z953,(R u34 Z1815 34),(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4017 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1181 u95 95) u119 119),Z2043,(R u126 Z3223 126)⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1349,(R (R Z2271 u76 76) u107 107),Z3540⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1618,Z2511,Z3756⟩,⟨(R u82 Z1000 82),Z1868,(R Z2779 u62 62),Z3902⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3930 u76 76),Z88,Z88⟩,Z1052,(R u34 Z1922 34),Z2904⟩,⟨⟨Z319,(R Z4043 u91 91),Z319,Z319⟩,Z1214,(R u43 Z2080 43),Z3324⟩,⟨Z573,(R (R (R Z1443 u76 76) u91 91) u124 124),Z2331,Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),(R Z1983 u55 55),(R u123 Z2942 123)⟩,⟨⟨(R u79 Z346 79),Z4069,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1239,(R u98 Z2148 98),Z3397⟩,⟨(R u79 Z648 79),(R Z1498 u125 125),(R u126 Z2369 126),Z3651⟩,⟨Z922,Z1769,Z2670,Z3839⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3997,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,Z2020,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,(R u18 Z1303 18),(R (R u43 Z2196 43) u59 59),Z3498⟩,⟨Z690,(R u126 Z1535 126),Z2453,Z3719⟩,⟨(R Z967 u91 91),(R u98 Z1828 98),Z2733,Z3880⟩⟩,⟨⟨⟨Z250,Z4022,Z250,Z250⟩,Z1186,Z2047,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z460,Z4138,Z460,Z460⟩,(R (R Z1366 u31 31) u59 59),Z2276,Z3553⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1628 u31 31),(R Z2537 u97 97),Z3761⟩,⟨(R u82 Z1010 82),Z1881,(R u126 Z2788 126),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3934 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u79 Z331 79),(R Z4047 u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1218,Z2097,Z3331⟩,⟨Z590,Z1452,Z2342,Z3617⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u123 Z2634 123),Z3813⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,(R u82 Z1107 82),Z1997,(R u123 Z2952 123)⟩,⟨⟨Z372,Z4073,Z372,Z372⟩,Z1251,(R u98 Z2158 98),Z3432⟩,⟨Z654,Z1502,(R u126 Z2375 126),Z3680⟩,⟨Z935,Z1791,(R Z2697 u124 124),Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4005,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1155 u31 31) u55 55),Z2028,(R u60 Z3091 60)⟩,⟨⟨(R u1 Z420 1),Z4124,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),(R u43 Z2228 43),Z3506⟩,⟨Z707,Z1540,Z2460,Z3733⟩,⟨(R u18 Z973 18),(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨Z275,Z4027,Z275,Z275⟩,Z1190,Z2054,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4144,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1397,(R Z2299 u61 61),Z3574⟩,⟨Z791,Z1643,(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z1025,Z1894,Z2859,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3921 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R Z1904 u97 97),(R Z2880 u55 55)⟩,⟨⟨Z300,(R Z4034 u91 91),Z300,Z300⟩,Z1200,Z2060,(R u63 Z3273 63)⟩,⟨⟨(R u43 Z521 43),Z4153,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u60 Z1403 60),Z2320,Z3589⟩,⟨Z796,(R (R Z1658 u80 80) u128 128),(R u98 (R u82 Z2586 82) 98),Z3787⟩⟩,⟨⟨⟨Z113,Z3942,Z113,Z113⟩,Z1072,(R u98 Z1948 98),Z2922⟩,⟨⟨Z336,Z4057,Z336,Z336⟩,Z1226,(R u34 Z2122 34),Z3341⟩,⟨Z627,(R (R Z1473 u31 31) u61 61),(R u126 Z2358 126),Z3633⟩,⟨(R u82 Z907 82),(R u43 Z1751 43),Z2647,Z3829⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3983 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1115 82),Z2011,(R u60 Z2968 60)⟩,⟨⟨Z383,Z4085,Z383,Z383⟩,Z1268,(R u43 Z2179 43),Z3458⟩,⟨(R u79 Z660 79),Z1514,(R u63 (R u43 Z2394 43) 63),Z3688⟩,⟨Z941,(R u34 Z1802 34),Z2710,Z3861⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4010,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1177 u95 95) u119 119),Z2040,(R u126 Z3220 126)⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1332 82),(R u60 Z2235 60),Z3536⟩,⟨(R Z721 u80 80),Z1547,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3741⟩,⟨(R u82 Z997 82),Z1854,Z2757,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3925 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,(R u34 Z1911 34),Z2897⟩,⟨⟨Z307,(R Z4040 u91 91),Z307,Z307⟩,Z1211,Z2070,Z3319⟩,⟨⟨(R Z533 u15 15),Z4159,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u60 Z1412 60),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1081 18),Z1965,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z343 79),Z4061,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1231,(R u34 Z2131 34),Z3359⟩,⟨(R u79 Z645 79),(R (R Z1495 u95 95) u125 125),(R u126 Z2365 126),Z3641⟩,⟨(R u82 Z914 82),(R u43 Z1764 43),(R u60 Z2656 60),Z3833⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3987,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1129,Z2016,(R u126 Z2998 126)⟩,⟨⟨(R Z403 u80 80),Z4105,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,(R (R u43 Z2193 43) u59 59),Z3493⟩,⟨Z671,Z1529,Z2446,Z3706⟩,⟨Z962,Z1824,(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4018,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,Z2044,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3542⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1620,Z2512,Z3758⟩,⟨(R u82 Z1007 82),Z1872,(R u126 Z2781 126),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3931 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,Z1929,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z322 u15 15),(R Z4044 u91 91),(R Z322 u15 15),(R Z322 u15 15)⟩,Z1215,Z2083,Z3325⟩,⟨Z584,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2333,Z3614⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R u123 Z2622 123),Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),(R Z1984 u55 55),Z2946⟩,⟨⟨Z349,Z4070,Z349,Z349⟩,Z1242,(R u98 Z2151 98),Z3399⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),Z2370,Z3654⟩,⟨Z924,Z1778,Z2679,Z3841⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3998,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),Z2021,(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124)⟩,⟨⟨(R u1 Z411 1),Z4109,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1306 18),Z2223,Z3500⟩,⟨Z695,(R u126 Z1536 126),Z2456,Z3721⟩,⟨Z970,(R u98 Z1829 98),Z2736,Z3881⟩⟩,⟨⟨⟨Z255,Z4024,Z255,Z255⟩,Z1187,Z2051,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z471,Z4141,Z471,Z471⟩,(R (R Z1367 u31 31) u59 59),Z2281,Z3559⟩,⟨Z788,(R Z1629 u31 31),(R Z2538 u97 97),Z3762⟩,⟨(R u82 Z1011 82),Z1886,(R u126 Z2793 126),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3935 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,(R u98 Z1938 98),(R Z2911 u128 128)⟩,⟨⟨Z332,Z4050,Z332,Z332⟩,Z1222,Z2109,Z3333⟩,⟨Z618,Z1464,Z2344,Z3618⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),(R u123 Z2635 123),Z3817⟩⟩,⟨⟨⟨Z146,Z3957,Z146,Z146⟩,(R u82 Z1108 82),(R (R Z2005 u111 111) u119 119),(R u123 Z2953 123)⟩,⟨⟨Z374,Z4074,Z374,Z374⟩,Z1254,(R u98 Z2160 98),Z3434⟩,⟨(R u79 Z656 79),Z1503,Z2377,Z3682⟩,⟨Z936,(R (R Z1794 u97 97) u107 107),(R Z2699 u124 124),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4006,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1158,Z2030,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),(R u60 (R u43 Z2229 43) 60),Z3517⟩,⟨Z717,(R u126 Z1541 126),Z2472,Z3735⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨Z287,Z4028,Z287,Z287⟩,Z1191,Z2055,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,(R u60 Z1398 60),(R Z2300 u61 61),Z3575⟩,⟨Z792,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z1026,Z1898,Z2871,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3922 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1905,(R Z2881 u55 55)⟩,⟨⟨Z303,(R Z4035 u91 91),Z303,Z303⟩,Z1202,Z2063,(R u63 Z3274 63)⟩,⟨⟨(R u43 Z522 43),Z4154,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u60 Z1404 60),(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3943,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1074,Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z340 79),Z4058,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1227,(R u34 Z2125 34),Z3349⟩,⟨Z628,Z1478,Z2359,Z3635⟩,⟨(R u82 Z909 82),Z1752,(R u60 Z2652 60),Z3830⟩⟩,⟨⟨⟨Z173,(R Z3984 u91 91),Z173,Z173⟩,(R u82 Z1119 82),Z2013,(R u60 Z2969 60)⟩,⟨⟨Z395,Z4095,Z395,Z395⟩,Z1280,(R u43 Z2183 43),Z3471⟩,⟨Z663,(R Z1525 u62 62),(R u63 Z2396 63),Z3690⟩,⟨Z949,(R u34 Z1811 34),Z2719,Z3862⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4011,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1179 u95 95) u119 119),Z2041,(R u126 Z3221 126)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1343,(R u60 Z2240 60),Z3538⟩,⟨(R Z723 u80 80),Z1606,Z2488,Z3745⟩,⟨(R u82 Z998 82),Z1866,Z2769,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3926 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R u34 Z1916 34),Z2898⟩,⟨⟨Z310,(R Z4041 u91 91),Z310,Z310⟩,Z1212,(R u43 Z2076 43),Z3320⟩,⟨⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z4162,(R (R (R Z562 u76 76) u91 91) u107 107),(R (R (R Z562 u76 76) u91 91) u107 107)⟩,(R u60 Z1413 60),Z2329,Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1082 18),(R Z1979 u55 55),(R u123 Z2940 123)⟩,⟨⟨(R u79 Z344 79),Z4062,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1235,(R u34 Z2134 34),Z3384⟩,⟨(R u79 Z646 79),(R (R Z1496 u95 95) u125 125),(R u126 Z2367 126),Z3642⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,(R u60 Z2664 60),Z3835⟩⟩,⟨⟨⟨Z194,Z3988,Z194,Z194⟩,Z1130,Z2017,(R u126 Z3010 126)⟩,⟨⟨(R Z404 u80 80),Z4106,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1293 18),(R (R u43 Z2194 43) u59 59),Z3495⟩,⟨Z678,(R u126 Z1530 126),Z2448,Z3716⟩,⟨(R Z964 u91 91),(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1184,Z2045,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3543⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1623,Z2513,Z3759⟩,⟨(R u82 Z1008 82),Z1875,Z2782,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3932 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1058,(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u79 Z328 79),(R Z4045 u91 91),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1216,Z2089,Z3327⟩,⟨Z588,(R (R (R Z1445 u76 76) u91 91) u124 124),Z2336,Z3615⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R u123 Z2629 123),Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z1985,Z2947⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,Z1247,(R u98 Z2154 98),Z3415⟩,⟨Z651,Z1500,(R u126 Z2371 126),Z3670⟩,⟨Z926,Z1779,Z2680,Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3999,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u31 31) u55 55),Z2025,(R u60 Z3086 60)⟩,⟨⟨(R u1 Z414 1),Z4110,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1316 82),(R u43 Z2224 43),Z3503⟩,⟨Z705,Z1538,Z2458,Z3722⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z2745,Z3882⟩⟩,⟨⟨⟨Z261,Z4025,Z261,Z261⟩,Z1188,Z2052,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,Z1394,Z2294,Z3560⟩,⟨Z789,(R Z1630 u31 31),(R Z2539 u97 97),Z3763⟩,⟨(R u82 Z1012 82),Z1892,(R u126 Z2794 126),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3936 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R u98 Z1942 98),Z2912⟩,⟨⟨Z333,Z4053,Z333,Z333⟩,Z1223,(R (R Z2112 u97 97) u107 107),Z3335⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),(R Z2354 u62 62),Z3619⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),Z2636,Z3823⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R u123 Z2954 123)⟩,⟨⟨Z377,Z4075,Z377,Z377⟩,Z1259,(R u43 Z2171 43),Z3437⟩,⟨(R u79 Z657 79),Z1506,(R u63 Z2385 63),Z3683⟩,⟨Z937,(R (R Z1796 u97 97) u107 107),Z2700,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4007,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1161,Z2031,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨(R u1 Z423 1),Z4126,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),(R u43 Z2230 43),Z3521⟩,⟨(R Z718 u80 80),(R u126 Z1542 126),(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),(R (R Z2752 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨Z288,Z4029,Z288,Z288⟩,Z1192,Z2056,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1399,(R Z2302 u61 61),Z3577⟩,⟨Z793,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z1027,(R Z1900 u97 97),Z2872,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
