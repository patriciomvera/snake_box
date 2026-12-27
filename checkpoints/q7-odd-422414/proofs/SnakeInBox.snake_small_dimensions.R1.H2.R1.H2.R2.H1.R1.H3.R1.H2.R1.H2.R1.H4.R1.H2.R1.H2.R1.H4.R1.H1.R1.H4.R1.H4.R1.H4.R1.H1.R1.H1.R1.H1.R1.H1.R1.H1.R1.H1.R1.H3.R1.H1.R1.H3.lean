import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051376877596) (lf 90119) (lf 90119)) (lf 7046766631) (lf 15906480331) (lf 7584194665)) (node (node (lf 918820095555379338) (lf 133053390143546) (lf 918820095555379338) (lf 918820095555379338)) (lf 1450033) (lf 1540279456911474710) (lf 1958111)) (node (node (lf 118207768879239) (lf 16241279077) (lf 118207768879239) (lf 118207768879239)) (lf 101167352037526) (lf 1810525) (lf 3391803)) (node (lf 121506840682637) (lf 1646787) (lf 2007269) (lf 3506547))) (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 58826892337163) (lf 6510223377) (lf 133605898215603)) (node (node (lf 95667109314694) (lf 14362001475) (lf 95667109314694) (lf 95667109314694)) (lf 864788446912544936) (lf 66526963769431) (lf 3293443)) (node (node (lf 10330428896601853558792) (lf 16643981424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101717107875993) (lf 123709890928797) (lf 3408207)) (node (lf 123708011454621) (lf 98531217821732469624815622) (lf 131407143526567) (lf 95667175669776))) (node (node (node (lf 22541666230281) (lf 123156980039726) (lf 22541666230281) (lf 22541666230281)) (lf 8633859947400709554314) (lf 63227757748243) (lf 139104933028021)) (node (node (lf 3422773267) (lf 16913031292) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 136904298930389) (lf 3424531)) (node (lf 1946378259) (lf 1414163272302936090) (lf 1585320401323098192) (lf 3440987)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 1117020815994978472) (lf 10200834072))) (node (node (node (lf 10403029131) (lf 128655075131446) (lf 10403029131) (lf 10403029131)) (lf 11142049619144025096206) (lf 6241820755) (lf 136905574121656)) (node (node (lf 46731190542357) (lf 136354072559706) (lf 46731190542357) (lf 46731190542357)) (lf 16443187381) (lf 1558295504352788506) (lf 3309861)) (node (lf 837755303000948874) (lf 1581121) (lf 1859683) (lf 3539303)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 1071986469458493610) (lf 133051108442136)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 15906611405) (lf 7584161841)) (node (node (lf 1140973579) (lf 13087801408) (lf 1140973579) (lf 1140973579)) (lf 35737416622097) (lf 119311441748119) (lf 1024097)) (node (node (lf 819738705199775878) (lf 16912449637) (lf 819738705199775878) (lf 819738705199775878)) (lf 31339772715033) (lf 68725718605853) (lf 3277117)) (node (lf 990878240020267148) (lf 1745097) (lf 56631493189671) (lf 3424633))) (node (node (node (lf 10134560903) (lf 16241279011) (lf 10134560903) (lf 10134560903)) (lf 58827831861259) (lf 101553901350691461164236816) (lf 1099011914909499570)) (node (node (lf 10035244958226898321416) (lf 15033983072) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1466419) (lf 66526426865689) (lf 3482023)) (node (node (lf 10330573028832560971784) (lf 138555109113976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 136902151184565) (lf 139103053717661) (lf 3539279)) (node (lf 123708011454609) (lf 127008023044231) (lf 1071984270166999206) (lf 13087408144))) (node (node (node (lf 110511187435657) (lf 11677859886) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 133605092925651) (lf 9298262528114529304756)) (node (node (lf 10403094675) (lf 15369683030) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 123709622395033) (lf 3490073)) (node (lf 50031738724379) (lf 12550815898) (lf 123710025179345) (lf 3244381)) (node (lf 1482921) (lf 14027399305) (lf 1630362445917470762) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 138550679928886) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 14832804051) (lf 2072701)) (node (node (lf 954862087519248530) (lf 126458870415456) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796967) (lf 121510733439179) (lf 3408175)) (node (lf 981886983751221386) (lf 12953518240) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 100616656707719) (lf 1053962173263995074) (lf 110016824881924623227781164) (lf 95667980976156)))) (node (node (node (node (lf 1335435) (lf 1597603) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 183623811153990) (lf 63228563054643)) (node (node (lf 3154255887) (lf 12885729344) (lf 3154255887) (lf 3154255887)) (lf 91882494649641645356941328) (lf 122609976631447) (lf 991297)) (node (node (lf 963870385950048390) (lf 133056342933606) (lf 963870385950048390) (lf 963870385950048390)) (lf 94300641436780481776877608) (lf 123709890978005) (lf 3195205)) (node (lf 19193348118) (lf 1876181) (lf 1612345298024710182) (lf 3416479))) (node (node (node (lf 11208351879) (lf 16912449571) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 114912656949392) (lf 68727329415253)) (node (node (lf 97317584773261) (lf 15705071722) (lf 97317584773261) (lf 97317584773261)) (lf 63225878454323) (lf 136903762043093) (lf 3211529)) (node (lf 119309428007063) (lf 136902151184537) (lf 9298167940976811344028) (lf 3539285)) (node (lf 319523) (lf 1035945575395639430) (lf 1071983720075411622) (lf 15369109520))) (node (node (node (lf 900812294652502150) (lf 102266795671606) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 120410953375891) (lf 8121032761)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 8929043885775664726162) (lf 9150593986187843240088) (lf 3440927)) (node (lf 6107127819) (lf 35738222026781) (lf 123709890961569) (lf 3514795)) (node (lf 1876149) (lf 8560262142083443769480) (lf 131407546245323) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 117660227125306) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218744414351) (lf 14564368533) (lf 8389500989)) (node (node (lf 1677910023) (lf 136354475212896) (lf 1677910023) (lf 1677910023)) (lf 1396146674501730326) (lf 122610245066907) (lf 3522863)) (node (lf 10478020865789331144716) (lf 614467) (lf 8929278099347788546210) (lf 3539307)) (node (lf 127005875298439) (lf 1679437) (lf 139104127393965) (lf 13087506460)))) (node (node (node (node (lf 873787397950750854) (lf 15033172003) (lf 873787397950750854) (lf 873787397950750854)) (lf 8560118009301034123400) (lf 1712209) (lf 1666395090623021106)) (node (node (lf 96216999387275) (lf 12885819456) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 999917878962077846) (lf 14167657960940944228416)) (node (node (lf 31337759285257) (lf 133056611369066) (lf 31337759285257) (lf 31337759285257)) (lf 136901614297269) (lf 139103053766869) (lf 3342661)) (node (lf 106113677893785) (lf 6912811079) (lf 131407277777095) (lf 3342721))) (node (node (node (lf 13356032135) (lf 105564793733166) (lf 13356032135) (lf 13356032135)) (lf 129205167055019) (lf 47834460741651) (lf 136905641320629)) (node (node (lf 7674638247921714299016) (lf 16241942642) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 123709622509721) (lf 3375377)) (node (lf 7969822190145161576596) (lf 9150449853405299277976) (lf 15101321431) (lf 3490135)) (node (lf 1368227) (lf 4899528713) (lf 136904835915945) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 8929188018558074372242) (lf 136905641238713)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 1794139) (lf 3178789)) (node (lf 120407060603019) (lf 68723570810909) (lf 1013431976714764448) (lf 3408231)) (node (lf 56628003282983) (lf 58829040082955) (lf 131407411962027) (lf 15369175064))) (node (node (node (lf 9887797121271134789642) (lf 15369453626) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1071953480082866342) (lf 1761367) (lf 16980541676)) (node (node (lf 5838659591) (lf 15704342629) (lf 5838659591) (lf 5838659591)) (lf 101717107859607) (lf 8191345281055680184474) (lf 3473719)) (node (lf 10478164998020038557708) (lf 1663171) (lf 958565) (lf 3457393)) (node (lf 8486322021408760414342) (lf 6241787981) (lf 16040943847) (lf 15369207836))))) (node (node (node (node (node (lf 155659) (lf 136349911810076) (lf 155659) (lf 155659)) (lf 3825606697) (lf 14832771277) (lf 7584194641)) (node (node (lf 918828891648401546) (lf 136351925076026) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189365777) (lf 1540279456911376406) (lf 1949918)) (node (node (lf 118209782161559) (lf 16242221170) (lf 118209782161559) (lf 118209782161559)) (lf 100617260679318) (lf 53332555816989) (lf 3473723)) (node (lf 720662262378037388) (lf 1679555) (lf 1892455) (lf 3539315))) (node (node (node (lf 4765048839) (lf 15704809578) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 7583965201) (lf 134156727894226)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 53332287348761) (lf 3326211)) (node (node (lf 10330573011789929414664) (lf 16912449648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614297257) (lf 139103322218701) (lf 3440975)) (node (lf 106113677861009) (lf 127008023060679) (lf 127008828350631) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 15369355310) (lf 40133852274697) (lf 40133852274697)) (lf 8633913990596238000266) (lf 63228026183699) (lf 136905641074869)) (node (node (lf 5570453523) (lf 119861129461846) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 123709622493337) (lf 3375385)) (node (lf 1946378251) (lf 1414162721943142426) (lf 123710025212121) (lf 3473755)) (node (lf 1384611) (lf 13490512009) (lf 1925227) (lf 10939990040))) (node (node (node (lf 11476770955) (lf 12214730806) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 7852433491) (lf 136905573990584)) (node (node (lf 117108525703317) (lf 138553095848026) (lf 117108525703317) (lf 117108525703317)) (lf 16443154581) (lf 122610379350227) (lf 3326245)) (node (lf 981870491076804746) (lf 106115288670369) (lf 63229100089443) (lf 3211625)) (node (lf 56628540137479) (lf 129207314784459) (lf 1062978719843958954) (lf 136349643374616)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 15906480269) (lf 7583965233)) (node (node (lf 1140973575) (lf 117660629778496) (lf 1140973575) (lf 1140973575)) (lf 62126769446959) (lf 122610110881943) (lf 1024065)) (node (node (lf 963853893275631750) (lf 16913309820) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279136281) (lf 68725718556701) (lf 3350935)) (node (lf 990879889489035404) (lf 1876169) (lf 1612345848116297798) (lf 3449251))) (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 90067113590792198824411146) (lf 123709085556881) (lf 1099011914909499570)) (node (node (lf 10035389090457605750796) (lf 1876163) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 32439284441139) (lf 66526963769369) (lf 3514795)) (node (lf 101715094462613) (lf 136901614280857) (lf 139103053652125) (lf 3244369)) (node (lf 864779649611399312) (lf 1035945575462789314) (lf 8781695141208057757862) (lf 117657408552976))) (node (node (node (lf 110512261243017) (lf 133052584837166) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 118211795902611) (lf 9298276040562678857908)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 136904298930329) (lf 3391773)) (node (lf 3959644179) (lf 12550750362) (lf 123710025179297) (lf 3293533)) (node (lf 1876137) (lf 15638143177) (lf 1630362445917274154) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 105565599039546) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 16443416787) (lf 8389566573)) (node (node (lf 954862087519273109) (lf 128657893703776) (lf 954862087519273109) (lf 954862087519273109)) (lf 30239992635415) (lf 121510733439131) (lf 3440943)) (node (lf 1286173) (lf 12953452704) (lf 133606435250403) (lf 3441003)) (node (lf 127005875314855) (lf 981896882577490058) (lf 139104127639757) (lf 100066027552796)))) (node (node (node (node (lf 1597579) (lf 14362001443) (lf 1597579) (lf 1597579)) (lf 12416524425) (lf 183623811153934) (lf 1666395641519816786)) (node (node (lf 122891) (lf 15369502784) (lf 122891) (lf 122891)) (lf 106114751783085) (lf 999917878962176198) (lf 925793)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 94300641436780481642561560) (lf 123709890977997) (lf 3227973)) (node (lf 19193348110) (lf 1026937276964864194) (lf 131407277777123) (lf 3383707))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 1728595) (lf 112434676557187076642734132)) (node (node (lf 114910844690577) (lf 917571) (lf 114910844690577) (lf 114910844690577)) (lf 63225475784723) (lf 119311441764505) (lf 3391755)) (node (lf 119307817394325) (lf 136901614182553) (lf 9298167940976811278492) (lf 3408215)) (node (lf 352291) (lf 1646665) (lf 1908841) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 105565330604086) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 133605092909203) (lf 8120901689)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 8929061900174174208146) (lf 9150562459341049888920) (lf 3473695)) (node (lf 6107389979) (lf 33539064504349) (lf 123709890896033) (lf 3162467)) (node (lf 1026919682631073954) (lf 1663051) (lf 131407546245291) (lf 119856968712216))) (node (node (node (lf 15944059559947) (lf 119859250413626) (lf 15944059559947) (lf 15944059559947)) (lf 131403384971431) (lf 16443482325) (lf 8389369917)) (node (node (lf 3691192343) (lf 138553498501216) (lf 3691192343) (lf 3691192343)) (lf 1396146124410372118) (lf 122610245001371) (lf 3244337)) (node (lf 10478164980977407000588) (lf 680003) (lf 827491) (lf 3309933)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 1135037413930598572) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 5436448785) (lf 134706483716307)) (node (node (lf 96216999387271) (lf 133053792796736) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783057) (lf 999917328870719638) (lf 3162371)) (node (node (lf 48929945329673) (lf 136355146301546) (lf 48929945329673) (lf 48929945329673)) (lf 106115288719529) (lf 139103053766861) (lf 3342663)) (node (lf 123705863938201) (lf 6912925767) (lf 131407277777063) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 13087653934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361715851) (lf 63228026200147) (lf 139104664576213)) (node (node (lf 7674638256168252850312) (lf 16643981379) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878437907) (lf 136903762043081) (lf 3457297)) (node (lf 7969822190145161576584) (lf 1531963) (lf 14967070935) (lf 3539287)) (node (lf 1400995) (lf 5973352521) (lf 136904835670185) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 123157516910646) (lf 5033517067) (lf 5033517067)) (lf 1062946280693907596) (lf 8929206032956583854226) (lf 136905641107641)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622771) (lf 1558296054712647754) (lf 3195173)) (node (lf 120409073885339) (lf 68723570745373) (lf 1013431976714698912) (lf 3424615)) (node (lf 56628540153895) (lf 7181393995) (lf 131407411765419) (lf 126454038577176))) (node (node (node (lf 95118293049483) (lf 126456320278586) (lf 95118293049483) (lf 95118293049483)) (lf 1071953480082866318) (lf 48934106587207) (lf 16980541660)) (node (node (lf 5838921751) (lf 15705350250) (lf 5838921751) (lf 5838921751)) (lf 100617327796375) (lf 999920078253867162) (lf 3506487)) (node (lf 121506840682651) (lf 1728707) (lf 1876195) (lf 3482023)) (node (lf 1384489) (lf 7315529805) (lf 16040943791) (lf 126454307012636))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 15906513101) (lf 7584194609)) (node (node (lf 918828892453707914) (lf 138550948364346) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688749) (lf 1540278906820018198) (lf 1024121)) (node (node (lf 118209782145171) (lf 16643981413) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 51133398294557) (lf 3506491)) (node (lf 990879889489084564) (lf 1745091) (lf 57731273482311) (lf 3342709))) (node (node (node (lf 79187223900077411688054791) (lf 917539) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827831894059) (lf 62127843418129) (lf 134156727894194)) (node (node (lf 44531361882121) (lf 14631329882) (lf 44531361882121) (lf 44531361882121)) (lf 864788446912544912) (lf 48934106505241) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 136355683172466) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614297241) (lf 123709890863261) (lf 3457359)) (node (lf 123705863905425) (lf 118210990497927) (lf 131407143297191) (lf 102264245534736))) (node (node (node (lf 9740205152083657170950) (lf 126455514972206) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417261) (lf 102158438020455122562727954) (lf 139104664330421)) (node (node (lf 82814444134824463330082835) (lf 123159664394326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816619585683) (lf 136903762026649) (lf 3408153)) (node (lf 3959660571) (lf 102816351084699) (lf 123710025212113) (lf 3490139)) (node (lf 1482915) (lf 14564335817) (lf 58830516477995) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 133053121708086) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 102762974726248130400632852) (lf 136904768684216)) (node (node (lf 954848893111279762) (lf 15033213024) (lf 954848893111279762) (lf 954848893111279762)) (lf 1098979476296319124) (lf 122610379350219) (lf 3244331)) (node (lf 981886983818403986) (lf 106115221553312) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 100617059377319) (lf 120410282221707) (lf 1071985919098699946) (lf 138548666662936)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 8707854109071898132620) (lf 13577312604388730732592)) (node (node (lf 3154255887) (lf 119859653066816) (lf 3154255887) (lf 3154255887)) (lf 62125695688721) (lf 119311441649815) (lf 991345)) (node (node (lf 963870386017198226) (lf 128658296356966) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524279119897) (lf 105181121531399715726983244) (lf 3547567)) (node (lf 157231907782670) (lf 1745101) (lf 1612345848116297766) (lf 3187075))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 90068884532266470469812234) (lf 123709085524113) (lf 133605831098546)) (node (node (lf 10035389090457605750792) (lf 15436636262) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225610018867) (lf 103972048137830297584173128) (lf 3547567)) (node (lf 101715631349911) (lf 106115288604825) (lf 9298167940976811344076) (lf 3162451)) (node (lf 1008894837687255184) (lf 963880284776317062) (lf 1044962122311188646) (lf 119856431841296))) (node (node (node (lf 756688309946753158) (lf 136351119769646) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315365933) (lf 133605361361107) (lf 2039929)) (node (node (lf 14161191059) (lf 14362214486) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 136903761928345) (lf 3359007)) (node (lf 6107127827) (lf 102816283967642) (lf 123710025113761) (lf 3318163)) (node (lf 1482925) (lf 14564270217) (lf 1630361895557480490) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (lf 131403519221931) (lf 14832836821) (lf 8389566525)) (node (node (lf 1237015) (lf 15033303136) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 121510733373595) (lf 3457327)) (node (lf 51129237020685) (lf 106115221553312) (lf 8634112179769926238370) (lf 3457387)) (node (lf 100617059360903) (lf 1053954476615417994) (lf 139104127639725) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 183623811121166) (lf 1666395641519816754)) (node (node (lf 122887) (lf 126456722931776) (lf 122887) (lf 122887)) (lf 97318524526737) (lf 999917878962176150) (lf 925761)) (node (node (lf 31337759301653) (lf 138553901154406) (lf 31337759301653) (lf 31337759301653)) (lf 106115288719541) (lf 139103322218715) (lf 3260741)) (node (lf 19193315342) (lf 1630279) (lf 128108608643271) (lf 3277185))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 50033618231379) (lf 139104933028083)) (node (node (lf 6493974569610265067656) (lf 1597552) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284424723) (lf 123709622509769) (lf 3457291)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 9298154428528259072156) (lf 3424599)) (node (lf 417827) (lf 5436416071) (lf 108807751488355205353373736) (lf 128652524994576))) (node (node (node (lf 5033271307) (lf 13087719478) (lf 5033271307) (lf 5033271307)) (lf 11879686285) (lf 8929206034056162730178) (lf 13872496542763149099064)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 9150593986187843141784) (lf 3490079)) (node (lf 102814874558611) (lf 33539064438813) (lf 123709622460577) (lf 3309923)) (node (lf 1368103) (lf 6107537483) (lf 130307900334251) (lf 123155503644696))) (node (node (node (lf 24740957921293) (lf 123157785346106) (lf 24740957921293) (lf 24740957921293)) (lf 131403384971407) (lf 14832803989) (lf 139104664527069)) (node (node (lf 5838675991) (lf 15435874405) (lf 5838675991) (lf 5838675991)) (lf 101717107957927) (lf 120410684874907) (lf 3408183)) (node (lf 10478164998020038606868) (lf 811075) (lf 860261) (lf 3342701)) (node (lf 8486322024707362447522) (lf 7315497035) (lf 1067481769849749676) (lf 119857237147676)))) (node (node (node (node (lf 2617319431) (lf 1876131) (lf 2617319431) (lf 2617319431)) (lf 32438747504683) (lf 5436416017) (lf 134706483716275)) (node (node (lf 79174434898054) (lf 136352327729216) (lf 79174434898054) (lf 79174434898054)) (lf 106114751766673) (lf 1777753) (lf 3187075)) (node (node (lf 48932092846101) (lf 138554169589866) (lf 48932092846101) (lf 48932092846101)) (lf 106115288719513) (lf 139103053766813) (lf 3244363)) (node (lf 106113677893777) (lf 5839052807) (lf 128108608413863) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 117659421818926) (lf 1122313) (lf 1122313)) (lf 129205167022219) (lf 63228026216531) (lf 139104664576181)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 119311441666201) (lf 3490065)) (node (lf 7969822190145161560200) (lf 32439015923739) (lf 123160269373654) (lf 3277145)) (node (lf 1466531) (lf 14027399367) (lf 1117020816129425576) (lf 138548129792016))) (node (node (node (lf 80396297311661228071944203) (lf 15369420854) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1433647) (lf 1744981) (lf 136904835801273)) (node (node (lf 15944596496403) (lf 14630649946) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 1558296054712647706) (lf 3227941)) (node (lf 120409073868947) (lf 95509714830349899919687724) (lf 1013431976446263456) (lf 3457383)) (node (lf 30239724199943) (lf 6107521035) (lf 1071986469458690250) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (lf 1071953480082833550) (lf 47834326425623) (lf 16980476124)) (node (node (lf 100615582834835) (lf 917605) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135846) (lf 999920078253801626) (lf 3522871)) (node (lf 121506572230805) (lf 1859779) (lf 1908965) (lf 3391859)) (node (lf 3825541159) (lf 14027432139) (lf 16040911023) (lf 128653330300956))))) (node (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 14027432077) (lf 7584161873)) (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (lf 26941189333009) (lf 122610110882003) (lf 1024113)) (node (node (lf 118209782145159) (lf 16644874360) (lf 118209782145159) (lf 118209782145159)) (lf 31339772813337) (lf 51133398229021) (lf 3522875)) (node (lf 990879889489084556) (lf 1679561) (lf 57731273252903) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1335408) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 62127843385361) (lf 134156727763122)) (node (node (lf 44533509398537) (lf 15033172035) (lf 44533509398537) (lf 44533509398537)) (lf 864788446912512144) (lf 66526426882073) (lf 3449251)) (node (node (lf 10330573028832560988168) (lf 138554706460786) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115288703129) (lf 139103322218653) (lf 3490127)) (node (lf 123708011454617) (lf 127007083520135) (lf 1071984270166999238) (lf 105562780467216))) (node (node (node (lf 92919001391241) (lf 128654538260526) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 120410953392339) (lf 9150688575524852891828)) (node (node (lf 10134659219) (lf 14362124374) (lf 10134659219) (lf 10134659219)) (lf 133603213631667) (lf 136904298930377) (lf 3424537)) (node (lf 6107144219) (lf 12550815914) (lf 123710025212065) (lf 3539291)) (node (lf 1417385) (lf 15638077641) (lf 1630362445917470794) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 954862087250813074) (lf 15369764960) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 122610379350171) (lf 3309867)) (node (lf 981886983818403978) (lf 12953518256) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 127005338443943) (lf 129207314768011) (lf 1941613) (lf 10940022812)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 5436432455) (lf 1990771)) (node (node (lf 139279) (lf 123158187999296) (lf 139279) (lf 139279)) (lf 62126769446929) (lf 122609976631495) (lf 991329)) (node (node (lf 963870386017198214) (lf 15435956326) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524279021593) (lf 105181121531399715324264476) (lf 3178821)) (node (lf 157231907782670) (lf 1876173) (lf 1612345848116068390) (lf 3219847))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 123159329734856) (lf 2007157)) (node (node (lf 88520417992845) (lf 15704342595) (lf 88520417992845) (lf 88520417992845)) (lf 32439150206995) (lf 123709622509781) (lf 3424519)) (node (lf 119307817394327) (lf 136902151184553) (lf 8265136760400524181660) (lf 3375445)) (node (lf 1008911880453062808) (lf 1035937878814244998) (lf 1071984270166769830) (lf 123154966773776))) (node (node (node (lf 900812294115631238) (lf 138550143057966) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 133605361377491) (lf 8121032793)) (node (node (lf 10403111059) (lf 133055269191766) (lf 10403111059) (lf 10403111059)) (lf 8929061901273753084066) (lf 8265118743802991411352) (lf 3408159)) (node (lf 3959644171) (lf 102816283967642) (lf 123709890961617) (lf 3490145)) (node (lf 1876141) (lf 15638012041) (lf 131407546245347) (lf 13087473688))) (node (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (lf 131403519221927) (lf 16443449557) (lf 8389501021)) (node (node (lf 1677910035) (lf 133055940280416) (lf 1677910035) (lf 1677910035)) (lf 1396146674501828630) (lf 122610245066955) (lf 3506479)) (node (lf 51131384569877) (lf 581699) (lf 8929260084949279064226) (lf 3506539)) (node (lf 127005875364007) (lf 1053962173196812426) (lf 130307900154029) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 14631067738) (lf 1597587) (lf 1597587)) (lf 15637749897) (lf 183623408467982) (lf 1666395641519685682)) (node (node (lf 385039) (lf 128655746220096) (lf 385039) (lf 385039)) (lf 106114751783081) (lf 972895731106496662) (lf 794689)) (node (node (lf 31337759301641) (lf 15704391786) (lf 31337759301641) (lf 31337759301641)) (lf 101717107974297) (lf 123709890977949) (lf 3293509)) (node (lf 157231907782670) (lf 5839069255) (lf 128108608643239) (lf 3309953))) (node (node (node (lf 13355901063) (lf 102266258800686) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 63227757764691) (lf 136905641320661)) (node (node (lf 7674566190327676371080) (lf 16241279043) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878470707) (lf 136904298930391) (lf 3244301)) (node (lf 7969714099905612644488) (lf 9150418326558640242840) (lf 15101321435) (lf 3473751)) (node (lf 811043) (lf 7047028807) (lf 136904835915977) (lf 9664593936))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 8043744303020015894674) (lf 136905641238745)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 3825639475) (lf 9150593986187708924056) (lf 3522847)) (node (lf 102814874558603) (lf 68723570860061) (lf 1013431976714764496) (lf 3342691)) (node (lf 30239724216359) (lf 7181279307) (lf 130307900137643) (lf 10201374744))) (node (node (node (lf 42333143965709) (lf 12483076154) (lf 42333143965709) (lf 42333143965709)) (lf 792729753094504590) (lf 16443416725) (lf 139104597410012)) (node (node (lf 47832447000599) (lf 15436914790) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 999920078253867210) (lf 3424567)) (node (lf 10478164998020038606860) (lf 1630403) (lf 893029) (lf 3285391)) (node (lf 8486285992611741450374) (lf 5167996941) (lf 1135037413527748780) (lf 123155772080156)))) (node (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 58827026571307) (lf 7584096337) (lf 134706483585203)) (node (node (lf 95667176464522) (lf 138551351017536) (lf 95667176464522) (lf 95667176464522)) (lf 106114751733905) (lf 48934106603545) (lf 3227907)) (node (node (lf 48932092846089) (lf 16241279088) (lf 48932092846089) (lf 48932092846089)) (lf 136902151184567) (lf 139103322218709) (lf 3293515)) (node (lf 123705863938193) (lf 6912794631) (lf 131407143526599) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 119858445107246) (lf 13745036271623) (lf 13745036271623)) (lf 6862972516324592599178) (lf 50033618214931) (lf 139104933028053)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 136903762043033) (lf 3391763)) (node (lf 1269787) (lf 1414163272303001626) (lf 1843297) (lf 3391835)) (node (lf 1859747) (lf 14564270279) (lf 1049465172316979368) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 126456051843126) (lf 9597722763) (lf 9597722763)) (lf 25841409253391) (lf 5973385299) (lf 136905574121688)) (node (node (lf 29139004497941) (lf 133055537627226) (lf 29139004497941) (lf 29139004497941)) (lf 16443154611) (lf 1558296054712582170) (lf 3260709)) (node (lf 120409073868939) (lf 95509714830349899516968988) (lf 1013430876934635680) (lf 3506535)) (node (lf 56628540203047) (lf 7181262859) (lf 1071986469458690218) (lf 10201464856))) (node (node (node (lf 774704907479523466) (lf 12483166266) (lf 774704907479523466) (lf 774704907479523466)) (lf 1071952929991475342) (lf 1540279456911474758) (lf 139104597410012)) (node (node (lf 100615582834823) (lf 1876080) (lf 100615582834823) (lf 100615582834823)) (lf 101167352135830) (lf 999919527894007962) (lf 3211577)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 1941733) (lf 3424627)) (node (lf 2751782921) (lf 14832738507) (lf 131407344877742) (lf 10469900316))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2102495c44f0925 0x20e2496c7af051a 0x1e9a147c28d051e 0xa3e14787a10516) (w 0x1b32497c3c50725 0x1e2c37546cd8f26 0x642498c75b0f27 0x4fc1a4493382a6)) (q (w 0x1e263c58788926b 0xe4a49bc56b0b4d 0x1aa43ae44bd897a 0x24ee11c83469273) (w 0x24ba49ec20b0b81 0x1ab436b493f87fa 0x1af63a886bc8daf 0x98a4a0c23904fd))) (q (q (w 0x4fc1a5494383be 0x251e1638346928b 0x2526376877b0da5 0x64a4a5c1010931) (w 0x894132494d82a6 0x6f41658018929f 0xef41e2849892a3 0x9ec03485e092a7)) (q (w 0x1a0c2d2849892ab 0x255e4a481928b4b 0x1aa436989350325 0x3cc0ca49598dda) (w 0x257616d82cc92b7 0x223a4afc2530cf1 0x227a4b0c1990336 0x258e446888f0a2a)))) (q (q (q (w 0x15642ad8467127d 0x259629b84fd09f6 0x189a4b3c4bf0cc9 0xc9c0e949698c6a) (w 0x228c40a801892d7 0x1d3e3a8874e92db 0x1c9a4b7c77b0e49 0x25c637787278ea2)) (q (w 0xbc4353c6a70ded 0x25d6293818a92e7 0x1c024bbc6ab0e09 0x25e636787018f22) (w 0x624bbc9770e89 0x6240bc8a5102e 0x62407c889101e 0x6240dc81b1152))) (q (q (w 0x25d2405c86f1016 0x1a9438c49758342 0xe4a4bdc6e306fe 0xdaa4bec5230a3e) (w 0x25aa4bfc67d04ae 0x12cc25e496b865a 0x12f635486ec8967 0x160433c498184ce)) (q (w 0x3c0b249838afe 0x5c0b0416582ce 0x207400c41678026 0xde41bd84f6903b) (w 0x261e35586fa930b 0x19da4c4c6d505e2 0x1cd24c5c57f0b02 0x263e368898d8f16))))) (q (q (q (q (w 0x1a9c36849918906 0x1b544c382f29327 0x1ab439d4995856e 0x21544048018932f) (w 0x1bc635686f09013 0xdaa4ccc98d0e45 0x146c1c9499b8526 0x1aae35586d4933b)) (q (w 0x74a36ac4bf0cc5 0x844330499f8416 0x1bfc3c786da9343 0x26440c749a38382) (w 0x232440a81d2934b 0x269e387837e902b 0x26a60dd81bd068d 0x25ae4d4898312d5))) (q (q (w 0x20ce485883303a5 0x26a6193832d12d6 0x1a960e086a50dc5 0x198a371c06504fd) (w 0x14e434149ab8c6a 0xd9c1278346935b 0x160431c899e935f 0x267e0dc86630cca)) (q (w 0x26c61a4806b068d 0xc0a4d9c4510929 0x126a4dac1b9037a 0x17824dbc37706f6) (w 0x18d431249b98472 0x26f62b585de9377 0x1ccc4dfc7910e7d 0x6324e1c4dd1383)))) (q (q (q (w 0x1a1444e418d9326 0x18d432f49c58d16 0x1a3434a889c938f 0x27264b786d2913b) (w 0x1a1447849cb882a 0x1a4c47849cd8d12 0x265c24149cf8d1a 0x1a3c43349978dfa)) (q (w 0x1e4c37b49d190b6 0x1f9434387de8def 0x274e25b86648f27 0xc744eac1a706d1) (w 0x27664e5819493af 0x1bb435486d30329 0x276e4c881948ddb 0x23624eec1ef04fd))) (q (q (w 0x16c24efc911087a 0xd2a4f0c37706fa 0x1b8e34082370dc6 0x201e403883b0031) (w 0x26d64db89b50031 0x32423a817d01d1 0x1fdc0a388d482fb 0x23a4347891293c7)) (q (w 0x15ec2c0862293cb 0x27a6376826693cf 0x1fea0fbc1b903ed 0x24824f5c87b028a) (w 0x273e4e788ed0d1e 0x19824f6c2bd068d 0xbfa4f7c57d0b02 0x1de24f8c0fd058a)))))) (q (q (q (q (q (w 0x73419b46a98d52 0x1e2c3bf4779838e 0x27d60ad81ac93e7 0x1bd20fac20903e9) (w 0x27e63be89f78f22 0x86c4fdc2a9068d 0x27fe16d834893fb 0x1a6a37bc6f704d1)) (q (w 0x1436c8a018f1a 0x87c1138a038382 0x281e3c8877c940b 0x1d62504c9f905dd) (w 0x12505c77d0f22 0x25ca34dc69d0d36 0x93c121469d8616 0x28363c886e892e7))) (q (q (w 0x283e44182251099 0x1642356c6ad0e0d 0x15ec2b7470783be 0x1b42f2456f837e) (w 0x1a42f24a1180d6 0x11cc2974a1380ce 0x285e317867a942b 0x191a4cec5191339)) (q (w 0x6341774a1988de 0x19ea0c6c30b01e6 0x28343be4a1b85be 0x2836275834a8efb) (w 0x9ea50ec77b0ed9 0xadc19f4a1f840e 0x288e11285ca9443 0x1bd43b4c7910ed1)))) (q (q (q (w 0x289e2358458944b 0x171c3bf878b0ed5 0x77c176476b8c26 0xde41bd84fe8eff) (w 0x1cb63c6872c9453 0x18fc33d4a2b8e1e 0x212414487b6945b 0x13fa144c25d0516)) (q (w 0x1e2c3ad4a2f889e 0x28c628983928eb7 0xe4a519c1ab0ab1 0x33c24a4a3588da) (w 0x12bc25a8392946f 0xff41de83929473 0xe4a51dc5570932 0x27dc39f4a3d898e))) (q (q (w 0x28fe0e3833893ef 0x1922520c4690725 0x290e32f866505c2 0xa92522c5111461) (w 0x225a152c2a7038e 0xb6c19a42a78ac6 0x198c10a85be948f 0x8443324a498cbe)) (q (w 0xbfc10481f69497 0x62527c303149b 0xdaa3e1c7cf0f86 0x29460e481cd0546) (w 0xdfc0028a010e1d 0x374021803f0e1f 0x2806092812701c2 0x15b2529c95d06d1))))) (q (q (q (q (w 0x280a52ac5fd0bf6 0x6252bc2ab056a 0x83419b41c38386 0x290a52cc36b06d2) (w 0xc0a52dc65f0b02 0x100c2ac4a5d858e 0xe342698a5f8aba 0x16cc3304a61870e)) (q (w 0x299618d836894c7 0x15624bdc97b0381 0xa8a533c55b078a 0x5243f94a698422) (w 0x16ec32f4a6b9186 0x15b62bd856c94db 0x29be3448697113d 0x14ca538c3bf0759))) (q (q (w 0xd22298c531071a 0x113c24a4533858e 0x12ce259894a94e7 0x19ea4a5c4730c45) (w 0x12ec32f4a758a2a 0x8543314a778b76 0x2343d14a798cbe 0x19ec4274a7b906a)) (q (w 0x26f62fc89bc94fb 0x29fe27f83ff09f5 0x18b2540c0f50321 0x1e443674a83858e) (w 0x23b425b8920950b 0x156a543c6970d22 0x49a544c1a90856 0xbba545c041061e)))) (q (q (q (w 0x10f415b84dd13ee 0xf541ee870e93ef 0x2a3e2b58622951b 0x1252548c9790681) (w 0x1b41f64a93896e 0x65254ac4fb09ee 0x191a54bc2ef1326 0x10c254cc2df0c3e)) (q (w 0xe242ab8559033e 0xcf430c4a9b871a 0xf0c028433d8b9a 0xda2016c213005a) (w 0x2a1439f40518332 0x54c26f89330e7f 0x10fc21a870e950b 0x13242618392953b))) (q (q (w 0x28f62608a3c953f 0x2a861ed814709bd 0x1db63b6877b0e85 0x2a8e1ed85cd09b6) (w 0x642552c2df068d 0x287c13f4aa7828a 0x2aa61638624943f 0xbbc4c3c9870e71)) (q (w 0x104c4e481949557 0x264e4c982ee955b 0x1a344244aaf8322 0x12044c781949563) (w 0x2ad634988489567 0x3ec4c8c9910321 0x2ae614f836c956f 0x210255dc20703ed))))))) (q (q (q (q (q (q (w 0x292451e8abd956a 0x1c6638c837e957f 0x1ce2560c0390b51 0x8f44a847398ea2) (w 0x2b160d2855c9587 0x1bf2563c3af0925 0xdc24a46fd8e1a 0x1dec39b470d8926)) (q (w 0x1b440c84ac98906 0x2afa39ac7350f16 0x15ac55fc83b1086 0x2ac442686370c46) (w 0x1c345634acb871a 0x2b361918664958f 0x155a567c4b71491 0xd40fb4ad1896e))) (q (q (w 0x1d72569c2fd05fe 0x1a1c424475d9592 0x17ac56ac84f1593 0x210c41d8acb0726) (w 0x2b5e1cd847e9597 0x155a56cc0fb0321 0xe4c56dc409080a 0x2b7e06982fe95bb)) (q (w 0x16e42d482090cc9 0x18e415f862495c3 0xe4c234867a95c7 0x1a0a572c5eb0c6a) (w 0x1c4c1bf4ae78bf2 0x2ba607d82ee8e27 0x169c2d480390759 0x169c49e85b095d7)))) (q (q (q (w 0x21345728ad4927b 0x2b2c41d88431562 0x2b9618f83009597 0x2b1a576c6350ced) (w 0x54c1a14aef896e 0x21044be8aec95e3 0x210c3438693109e 0x144c27b4af39076)) (q (w 0x82c2df4af587c6 0x137a57cc66515ef 0x2b2c5794afb82a6 0x40c26b4afd9092) (w 0xdfa57fc4930936 0x2ac442647178e2e 0x192a57ecafd1603 0x192e311862d05be))) (q (q (w 0x16d2581c68d1099 0x8062c585910402 0xda2582c6350cf1 0x1b4c0c94b078a96) (w 0x1054392c7250ef6 0x2c2e09f8b09811e 0x28ae2228a2b06fd 0x2b1a3a2c7510e89)) (q (w 0x1bc1f54b0d895e 0x1572587c5df0bba 0x19da588c55b08da 0xe6c2084b1392fa) (w 0x2c5e29b8682962b 0xbf258cc08f0325 0x2c0a58dc2ff006a 0x198a579c84915e6))))) (q (q (q (q (w 0xdf42b74b1d863e 0x15b60df856c8adf 0x7ca169c1bd05a5 0xdec22b41f38372) (w 0x191e2c0864688af 0x15c2324c5810c91 0xddc1d84571837e 0xeae1bb83aa8763)) (q (w 0xb421d6c3770759 0xdec22d42d1837a 0x8fe0dd823e88b7 0x902121c1bb0485) (w 0xde41f542418376 0x11561bd845487d7 0x7e222cc37b08b1 0xddc1d741f98372))) (q (q (w 0xb3e0de82ce875f 0x17d2166c1bd0599 0xde41f645f58afe 0xfa61bc83e887db) (w 0x24fa1f7c37907dd 0x15f42de493f86f2 0x16fe2be85be8b7b 0x17da2e0c57d0b81)) (q (w 0x15fc2f945f78afe 0x25760de895c8be7 0x7d2517c53b145d 0xdec51341f58372) (w 0x28662c08a18944f 0x29524b9c1bb12e5 0xddc5384a55837e 0x2a662c08a9894e3)))) (q (q (q (w 0x2b42543c695150d 0xdbc1d04ad18a72 0xf861b883e08743 0x16d2116c1b30459) (w 0x15e431945b58aea 0x17a62bb85e88c67 0x8aa222c3730889 0x6dc2b3422b8366)) (q (w 0x15960db85648acf 0x294a2b4c1b70ad1 0x148454d4a53837a 0x28160d98a049537) (w 0x2a72546c3711519 0x1a840024a9d86e6 0x1a8e35180048d43 0x92002c69f0009))) (q (q (w 0x1ad402e40258d5e 0x176359805c8d3f 0x312357c6bf0189 0x1b640e040c58d82) (w 0x1ad636d81c08d67 0x70235fc6dd0381 0x1b840e046c18dbe 0x1b66388837e8383)) (q (w 0x11921bfc71506fd 0x1cbc23246db8e62 0x1b763ca869888cb 0x1a6236fc7970d31) (w 0x1e4436546998f32 0x1763c8805c8d97 0x1b1a357c7910d5d 0x1e2c01246c78f16)))))) (q (q (q (q (q (w 0x3163c580c4804b 0x1a7a35dc77b0d75 0x1d44364469f8ef6 0x1b863c687528d93) (w 0x1b6235ac78f0d69 0x1e1c00246d98f1e 0x1afe3c386be800b 0x1b02388c7870e25)) (q (w 0x1ddc1bf46c18eee 0x1c4e3a6871e86ff 0x1a8238ac74d0e95 0x1d3438b46a18e9a) (w 0x1a8e38586a28e2f 0x620dcc1b90031 0x6fc00c41c5838a 0x6ee0dd8018837f))) (q (q (w 0x620dec1bd0031 0x20ac00c470b9042 0x1cbe41380188e3f 0x62398c7e70031) (w 0x208c00c474b905e 0x663cf80188e9b 0x74a005c00b03a5 0x540e940118022)) (q (w 0x74e40881d2802b 0x15922b3c3750acd 0xdd42b4456586ea 0x159e2b985668ad3) (w 0x15a22b2c5730ac9 0x22ac40e45698ae6 0x1d4e1be856c8ea3 0x29522b8c57b0ae1)))) (q (q (q (w 0x11ac54c47778af6 0x6fe1be81be8ef7 0x17d20e9c8ab03a5 0x22b43854787880a) (w 0x1c7e45c871e8e17 0x1cc2397c8b50e5d 0x22f43a547318fe2 0x1d36458874c8e97)) (q (w 0x2c5200cc7a90031 0x26fc390478b87b6 0x1e3e380833e8f1b 0x6f23c8c2f712b9) (w 0x13823cac0110016 0x1e660a9879787b6 0x18923cfc3db1509 0xd9a3d4c45701b2))) (q (q (w 0x1ac12047e78cb2 0x240698a4e9023 0x20860b18348903b 0x1a0a411c0d70691) (w 0xbfa413cafd0bfe 0x18d456a482b8912 0x1cfc0c9482f9602 0x29563558a809157)) (q (w 0x3d4542c08f0329 0x1e3e3c786ce9533 0x252a58ac14715b1 0x11ac316494b88d2) (w 0x1a144264b1f8c4a 0x2c8631d8637109e 0x213253ec68514f9 0x252c5908a7d157e))))) (q (q (q (q (w 0x20ec2b688430726 0x10245794a7d95fa 0x2bce3928416957f 0x20ec2b6882f0c45) (w 0x2704270456d95fa 0x20dc07d8153090a 0x36440e8823106a 0xe342b6843308ae)) (q (w 0x20fc1ed839b14fa 0x209c29c8537107a 0x15b657e8847108a 0x2a82413c73f09c1) (w 0x67c2af482f8a12 0x29f60698456906f 0x2ab2591c6a30ead 0xc141b44aad811e))) (q (q (w 0x540058806964b 0x1b5c0ca4b278022 0x2cae31a867a9653 0x297417f81eb0671) (w 0x1c963928412965b 0x101433e4b2f811e 0x23c21187249663 0x2cd6291867c9667)) (q (w 0x211a59bc1471501 0xc141b34b3987b6 0x2cf6200867c9677 0x126a59fc20705f9) (w 0x147c56a4b4188a6 0x2b244278b210cf6 0x2afc41d88430726 0x1a1c595884e957f)))) (q (q (q (w 0x212455f8ab1109a 0x22c1cf84149563 0x2c862218a8c957f 0x1d7a5a1c9c10901) (w 0xe6c2c584db0e8a 0x14e4577475f87b6 0xca41978b2695df 0x1cfc26e4b459086)) (q (w 0x2d264c7818e968f 0x2aba5a5c46b0cf5 0x94c2fb4aaf856e 0x3b424c4b4d8bca) (w 0x2d4607b8480969f 0x12025a9c0310371 0xe5c5464b558e72 0x2d6638b876496af))) (q (q (w 0x2d6e25380f51565 0x1cda5aec0f50901 0x158c23f85c7143a 0x2d7e21e83db0736) (w 0x26925b0c4310aad 0x2c624d2c39b011e 0xf4c27b4b63828a 0x2d9624284110866)) (q (w 0x2d9e0a3850909b9 0xd2240ec0d91039 0x27cc3a04b698552 0x2db6280867c96d7) (w 0x2c9a5b7c087082d 0x158c2e34b279086 0x14a4295839296e3 0x1dd635287748a53)))))))) (q (q (q (q (q (q (q (w 0x116a5b7c39516dd 0x2dce24c849301a6 0x169a5bac2df0691 0x17e449b4b778746) (w 0x2de62b585dc926f 0x11243114b7b8bf2 0x18f431244498c76 0x2dfe20083ec96fb)) (q (w 0x124a5c0c53b0d05 0xf9c27e4b838746 0xf4c2094b8582be 0x16c41e085a8970f) (w 0x2de41ff8b0e9713 0x187433c4b0f8ad6 0xea61d484989717 0xd2a5c6c2a905dd))) (q (q (w 0x2e4611e8b8f82ae 0x2e4e27e80d708b1 0xe3428983e315ea 0x35417f4b958a6e) (w 0x2e6622c84f6972f 0x20425cdc0d91045 0x17da5cec349049e 0x17543154b9f846a)) (q (w 0x17945cf85dc9743 0x2e8e11a834a973f 0x2e961c483bd16e5 0x2e9e1c483a316e5) (w 0x2d9a5d4c4330c2d 0x13f25d5c6cf137e 0x3c06b8bad87da 0xbf25d7ca9508b2)))) (q (q (q (w 0x31c0744bb1858e 0x104a063c13b027a 0xe9424c413d9392 0x2ece18f83669393) (w 0x16a42d3803903e5 0x12ec2588392976b 0x2dde2db8b768963 0x2ede2d383bf15d5)) (q (w 0x2ee626684c50725 0x24be2368403125d 0x19f25c9cb9309ed 0xcc43324bbb8bda) (w 0x2efe2f8867c977b 0xd410482f903e5 0x198217cc4990b5a 0x8025e0c6410632))) (q (q (w 0x19ea5e1c7170eca 0x17ac33e4bc58c82 0xd2c06a82d0978f 0x2f2e2e98bc9868e) (w 0x290a5e6c5f90add 0x2b9a521c389078e 0xb141814bcf8a6e 0x2f4e5e3839297a3)) (q (w 0x2dca5eac5b91599 0xe6c41e8bd78a72 0x10ec5904bd9872a 0x2b5e21e8ad69643) (w 0x2bf657e83c10925 0xb1c5edc235068d 0x2f7e5708bb497bb 0x6425f0c99d15d9))))) (q (q (q (q (w 0x100427b4be381e6 0x146c5764be58812 0x14ec5f284b097cf 0x100c1c94be9889e) (w 0x18e4161862697d7 0x12c45f48be697db 0x1ea63d4862297cf 0x1aca5f4c2c715a5)) (q (w 0x16fa5f7c5690dc2 0x94c11f4bf18422 0x2fd62b1858a97e7 0x2922321c6430cc5) (w 0x19e25fbc3890c7e 0x128c5a84bf98bda 0x19941928bde96a3 0x2fee516839297bf))) (q (q (w 0x14ba5fec3c70cbd 0x4fc0c94bff8712 0x300e07d81949803 0xda2602c19d06d1) (w 0xffc51a4c07863e 0x114c08284949813 0x303632b87a89817 0x65a607c0fb1265)) (q (w 0x54c26f8c118e7e 0x29061ff8a409827 0x197a60ac8ab09b9 0xf2c49e4c178b6e) (w 0x1ce43c0493d8b4e 0x306e31786169833 0x30762dc83330cc9 0x120260fc38d0be9)))) (q (q (q (w 0x10f423f4c21887a 0x30964a883489847 0x2ace07a843d1565 0x136c613c9c10909) (w 0x25de4bb83409853 0x28f425b85131725 0x30b64be8bd29857 0x19ea617c6410cc5)) (q (w 0x5244fb4c318cae 0x51c5994c3381ee 0x6a43f487a1186b 0x30de34a88390342) (w 0x156c61cc4c712f9 0x17ac33b4c3b8aba 0x28f432b8551187b 0x2f6457e883c987f))) (q (q (w 0x16dc21988450736 0x140428f897d09ba 0x30ec41f8c3f0aae 0x2bf641d8843157a) (w 0x2aca61fcbd91089 0x3cc54b4c41811e 0x311631e867a9887 0x20ba623c63d0cf1)) (q (w 0x31043d0482f9156 0x1a544244c498352 0x1f144258c491072 0x12dc2658ab1107a) (w 0x210c41d8c3b098e 0x2c0424e8ac9109e 0x197a624c83f157a 0x2f644df863515fa)))))) (q (q (q (q (q (w 0x21140c98b090d9e 0x17e4211808f028e 0xf6c0d488470f42 0x157434a8c371072) (w 0x155c29387e90a3e 0x1a0c564884f1892 0x2bf6424883f157a 0x22ae0a388ab1541)) (q (w 0x28f257ecafd1601 0x2124346884d1662 0x213c421883b125e 0x18d45fe484d9592) (w 0x28b461f492f9562 0x51c58488470bf2 0x6a43f483db0f42 0x10642ac81a1186e))) (q (q (w 0x24bc42486951072 0x20fc564884f109a 0x28b655e868315fa 0x2f642f183d31851) (w 0x10f42fc88450ade 0xbc25ecc83f1096 0x136c0ea87470dfa 0x15c42ff83db0b5a)) (q (w 0x93c07b8bd9108e 0x1f1421e836b106a 0x19d4182831f168a 0x197c3328bbd107a) (w 0x154c1de83c7174a 0x28b4280851f12fa 0x1a5441c892f1096 0x213c421883b1092)))) (q (q (q (w 0x1a0c57e884d1592 0x2136580883f157a 0x27da516cc2f164d 0x2cf45c949f781ee) (w 0x28f425b84c11562 0x1454421883b098e 0x21044268ac9109e 0x2b52421cb01156a)) (q (w 0x2ad442085570a2a 0x276255ac843109a 0x2bf607a8ac98736 0x19f2593c32f0cc9) (w 0x2f662188b3d95b6 0x14542ac81a9078e 0x17fc1ca82f897fb 0x17b44ec8571175e))) (q (q (w 0x20d433e80f3080a 0x199431f831f168a 0x24bc5fe86830cbe 0x1f1455a84191076) (w 0x6a43d0808f034e 0x156442486951072 0x210c4268ad50a2a 0x25bc5c3484d957a)) (q (w 0x21364268b00925f 0x2ad64bf8b4506d1 0x1a1c34a884f1072 0x2af42a585431092) (w 0x28b255ecb01109a 0x2eec4228b450b72 0x108c047884715fa 0x30dc3e287a107b6))))) (q (q (q (q (w 0x213c55e81a70352 0x20f434a88390d0e 0x210429b883f0a72 0x213c55a884d0d26) (w 0x1e8634a88390d0e 0x19f461b85ed1671 0x1e843328b4512fe 0x20e4343884f157a)) (q (w 0x210429b883f0d2a 0x19e23d0c84d0d26 0x19645a287c584ae 0x2b62422c36b06d2) (w 0x212c41a843d168e 0x197c3328635063e 0x149c3f48147108a 0x20fc3d085010a8e))) (q (q (w 0x210429c8537107a 0x1a54349884f1072 0x1e8655e884d0d0e 0x21223f4c08f15f9) (w 0xb8433c47a18f42 0x1e863d08b00906b 0x1fa41cc28106cd 0x11bc324405f80be)) (q (w 0x137241fc66100ff 0x18742f148458292 0xd406981b8909b 0x2ad610d8264945b) (w 0x6ea55ec4b90931 0x15ac2f24ad580d6 0x10fc21a8b5695fb 0x2ce61ed84de9603)))) (q (q (q (w 0x2d1629285210725 0x20225abc3fb0bd1 0x202642e80150022 0x20225c3c15b0695) (w 0x119c31148098016 0x8e41a54bfd88de 0x30de2b58bfc9853 0x270e611843d1385)) (q (w 0x9fa518c46d1461 0x13da4b9c27d12e6 0x276a61fc4fd01ae 0x119c53e49db81ea) (w 0x31261ed85cc94fb 0xfaa625c2c3068d 0x31362f285df0802 0x1346268838909a9))) (q (q (w 0xdb226ac85d1011 0xda2404c29f065a 0xa741b54c4f864e 0x314e165834898a3) (w 0x2d3262ac2570cf9 0x18925a6cb790ad6 0x9e25bcc2c30c72 0x3541a34c5783ce)) (q (w 0xa341324c598696 0x31760a3819298b7 0x16c262fc99d09f5 0x282c3094c6183aa) (w 0x318e16f82d09417 0xc1430989f905e1 0x27e632f86650c5e 0x3196068802f0379))))))) (q (q (q (q (q (q (w 0x2faa633c0d10379 0x2fae27f84fd08d2 0x18b431182df0599 0x31ae1df83ae98d3) (w 0x18b2636c49b092a 0x7bc1804c6f889e 0x6ec0dc827e98e3 0x16c410581f298e7)) (q (w 0x8944754c758b4e 0x8341b44c7790ea 0x2fcc2ee4c798546 0xe8c1c94bf38bca) (w 0x31f6204852e98f7 0x184a63fc67b0cf2 0xa343d24c818ac6 0x321615b86169907))) (q (q (w 0x185a643c9ef120d 0xadc1764c89940e 0xdd42b98a029917 0xf2c1e0849886eb) (w 0x94c12c8070991b 0x12540198c6a80e3 0x1dec33c4c6b8936 0x323e1a583490ba6)) (q (w 0x324601880330b61 0xd9c33c82570be9 0x325606f81289927 0x317a64bc1df11d1) (w 0x28a41c485191696 0x1b263648a008a33 0x280a5a5c3591409 0x2aa2501c07300ea)))) (q (q (q (w 0x17ac33c4c5f8c6a 0x174427786829933 0x2836506867a9937 0x174c34184e30cf5) (w 0x19844ae8679141a 0xe4c25883cb0f52 0x188c06c8c9906f6 0x28365fe86350c4a)) (q (w 0x18d4506857f0cf1 0x15f45fc8794941b 0x198c53c865f05b6 0x188c1bd80d9141a) (w 0x1792506c6350c4a 0x2c2264cc5df0802 0x327e3d28c9d8846 0xf8c34184870f51))) (q (q (w 0x32865fe86230bb6 0x328e34a8693111d 0x77c376c6ed04d1 0x2334431890f01f6) (w 0x329605c80871946 0x2441cd842113b1 0x233447687b7121e 0x27c01d80ed1946)) (q (w 0x1ea429b83ab194a 0x1774243840b1596 0xdec5fe83930d06 0x85c2be8af70c46) (w 0x27e1e585bf0422 0x2a1e5438a6f111d 0x2a1a565c68711e5 0xe6c20a4a87896e))))) (q (q (q (q (w 0x13f42898ca2994b 0xf2c1c98a870f52 0x15f4311837b17fa 0x4341d5803a950f) (w 0x248a651c4cb096e 0x1a0454388990d16 0x2b0c1b38ca1013e 0x86c11c823d068a)) (q (w 0x2ff41c9865d141a 0xb34108857d06f6 0x3641e585bf0392 0x23b204fc6250c46) (w 0x2b2a543c9230d12 0x216a543ca870d26 0x108c3d74ac3992e 0x7241a582cc992f))) (q (q (w 0xf2c31280d90b7e 0x12dc5434ca18c46 0x2834654c7a9194f 0x23b2656cbfd1957) (w 0x29be5378caf9596 0x2334658c39b13b5 0x1202659c90f0fbe 0x1a544454cb581f6)) (q (w 0x64c368898d196a 0x217c65887c6996f 0x21c6598cb710ae 0x29bc2658ca39946) (w 0x113c2758b85037a 0x10cc1bd8a0d195a 0x3640e482cd093a 0x326434086250c46)))) (q (q (q (w 0x328432e8367027e 0x2bdc10b8211013e 0xdec5fe83930b7e 0x27e1e5857d0c46) (w 0x14dc1f1851309f9 0x3dc4cb82f2842f 0x1f6446481df0736 0x328a32ec85d11ee)) (q (w 0x17bc005832f0426 0x4fc1a281bd0bc6 0x28c41f18217170a 0x7d42b6865d147a) (w 0x14dc26586830bf6 0x10cc1bd82a9098e 0x19844ae82db093a 0x113c31280d9013e))) (q (q (w 0x8d42f142178c46 0x133c19987950bde 0xb6c1c3838f07c6 0x242c34388fe932f) (w 0x25744cb83931463 0xea5c2c37b01b2 0x25bc20b8087021a 0x12741cd847f0e6e)) (q (w 0x328e04b84129943 0x107c17686f912de 0x20f446688c503be 0x32861828ca110ae) (w 0x1f6c07b8aab16a1 0x2aae46588e910be 0x6f42fd81f51942 0xf4c27783e70d06)))))) (q (q (q (q (q (w 0xc14219837b0552 0x1dfc42141f581b2 0x218c349885a8eff 0x1cec37e877f1087) (w 0x1dfe24e839b08fe 0x234c5a8c6871199 0x17ec555877f1943 0xf340fa8b9f0d02)) (q (w 0x265c5c283bf099a 0xaa4506844f042e 0xc145fe843306f6 0x36404f866112ba) (w 0x248a04fc6250c46 0x243a0fac6930d12 0x32a210bc8e90d26 0x27e5fe8a0d013e))) (q (q (w 0x1dfe43f81450ffd 0x1a4c43a81450fed 0x263c56c49978efe 0x32bc34988cd196a) (w 0xb740c48843132e 0x17bc2dc87950586 0x2d345db857f0816 0x13c4271853716f6)) (q (w 0x17e424387a909de 0x10cc1bd8a0d15ce 0x1274312862301b2 0x1014217499797fa) (w 0x15243d484ef0bba 0x2ff43118681090e 0xd141664487878a 0x16fc5f585e30392)))) (q (q (q (w 0x19844f783e3080a 0x3641bd8b85085e 0x73411f43e3878a 0x178c0358345059a) (w 0x28f449f840509fa 0x132c2a7856d0cba 0xaa4506844f07c6 0x189431180d906f6)) (q (w 0x17ec1e28bfd093a 0x265c04f84870d06 0xfaa04fcbfd1956 0x17941f1c34b00da) (w 0x8d464c8393089a 0x257453c82db0f2a 0xdec31280d90cc6 0x188c04f865f0afa))) (q (q (w 0x113607d8a96885f 0x121e3118c9b0f51 0xe24243844f07c5 0x32642f285df085e) (w 0xb6c3ca895d046a 0x197c2be8a790cc6 0x188c1bd80d9013e 0x2a5c43443e38c4a)) (q (w 0x121e3438862885f 0x1e8404b842f152e 0x283415480ed060a 0x17e45248c8d0bf6) (w 0x197c2be86250cc6 0x10be1f18681013e 0x105a277c41f0825 0x218a2a4c90f0736))))) (q (q (q (q (w 0x1134462456d889a 0x15b4466465d90b6 0x25c182865d0d26 0xd2c27585570f42) (w 0xe241e3842f0f52 0x1a042fd85f91492 0x15f43ca823507c6 0x29e432f895d05b6)) (q (w 0xdec154809f0cc6 0x27e312862301b2 0x8ae11586a10dcd 0x240c008800b0e3d) (w 0xa5c149800a87c7 0xa5c1498794885f 0x44005880a8adb 0x1e34209465d90f2))) (q (q (w 0x6ec0dc82788dcf 0x1e360e980110016 0x2d4a405c6811529 0x265e13d827900ca) (w 0x265a32ec0150cb9 0x543c64aab98b2 0x2aae555834a8f1b 0x2d4e275846908b5)) (q (w 0x2e1633c84730c8d 0x544074beb8cfa 0x326e449800b0022 0x16c2654cb890759) (w 0xe6c4454cab8ad6 0x15ac2d44cad912a 0x32ce06b86269963 0x32de106820904f1)))) (q (q (q (w 0x2e162f68b851775 0x115a65cc3950b61 0x29fc1f64cbb88d2 0x10242fa4cbd89fe) (w 0x330633d8679197f 0x94c2fa4cc392be 0x331e2f685de998b 0x1a0a664c5fb0462)) (q (w 0xb6c1a34ccb8bf6 0x333e0dc8302999b 0x280a668c7770c49 0xf6c2094cd38082) (w 0x156c203818a99ab 0x29e419a4cd78a4a 0x336e0f6830299b3 0x3376194832f0015))) (q (q (w 0x16ba66fc5fb1899 0xb441a44ce18bf2 0x297c29a4ce393fe 0x93c1a54ce58ab2) (w 0x24ee161893a99cf 0x33a61ee83d51539 0x19ec33c8239197d 0x33ae1708ccd197f)) (q (w 0x250266fc23919bd 0x33341b449418bf6 0x33be11c85e499db 0x33c61c383890a69) (w 0x314a679c32f06d9 0x33ac1b44cb39966 0x32ee2758cba99d7 0x33d624a870d0211))))))))) (q (q (q (q (q (q (q (q (w 0x33de215842d0725 0x33e6017803504f9 0xc0417e8c670d02 0x25f44ce852e99f7) (w 0x33f623985290806 0x198433183cb15ed 0x11bc1c48af899ff 0xd2257cccff0c92)) (q (w 0x340616f8aa500d6 0x1a04129825704f1 0x9f403382429a07 0x83410481c7196e) (w 0x341630e856e996f 0x341e0d18049026d 0x104623f89990821 0x19f223fc5391579))) (q (q (w 0x58255ec67919fa 0xcbc1b34cfd80da 0x342e4be867a9a13 0x162a686c9bf1671) (w 0x241d74a0b9416 0x1702687c45b16e6 0x8942e44d118796 0xf2c1df89369a27)) (q (w 0x345e4b882669a2b 0x25ea68cc5b70725 0x21268dc0430082 0x2ec05c819d00c6) (w 0x24a268ec3870786 0x27364e688f30d1e 0x1f1a68fc31f05f9 0x2112690c867094e)))) (q (q (q (w 0xf1c2e04d23887a 0x349e18f86649a4b 0x128625084a70fa9 0x12843f184a311e1) (w 0x231425587d08943 0x23c618d836c8957 0x3641694d29852e 0x163a695c2df0c3e)) (q (w 0xe342184d2d8736 0x34c62ab8d2f8712 0x128625084ab11a1 0x25b2255c3db1239) (w 0x17f44ee49b5936a 0x124c1e08ac693bb 0x34d614983669a67 0xb4a033c06704f1))) (q (q (w 0x34de18082fd01a2 0x255269cc3af092d 0x19c13e423b8476 0x184205808280cf) (w 0x20e0c2818b0cfa 0x10f46108c190c31 0x34ee19889d492ab 0x34f624983c10cc9)) (q (w 0x128269fc58704cd 0x319a6a0c49d0cca 0x350e1a4834b046e 0xda26a2c5fd0d05) (w 0x25c0cb4d478662 0x352e51c855c9a93 0x6526a6ccf70545 0x25c0c94d4f812e))))) (q (q (q (q (w 0x15c61be85709aa3 0x1e1a3bbc37d0eed 0xdec516478784ae 0x12262448a7c945b) (w 0x2bda53ec0d716a5 0x14ec4954af78afa 0x26e62fd89b89257 0x20225a9c199189d)) (q (w 0xde46044d538346 0x29061bd8a409813 0x1e526aac1991a8d 0x17f462b4795802a) (w 0x336e0838cda98af 0xdd25d2c3c51749 0x7345c241b7836e 0x8ee2fd823a86eb))) (q (q (w 0x12ca5c2c4bb1a79 0x261454a44b3801a 0x192e4f3864a952b 0x8aa5fbc39117ed) (w 0xe4428c422b8366 0x33ae0e68cea8a33 0x202a67fc9ef19fd 0x26145d7480b8bf6)) (q (w 0x30ae2608c2a975f 0x43a51dc9b71475 0xfaa086c10d0012 0x43e2ee85df00de) (w 0x1e5257ac53715e9 0xb2c659479583a6 0x2d362fc8b4c9967 0x30aa587c5f9161d)))) (q (q (q (w 0x14e451d4c2b8a6e 0x34f63bc83669477 0x58232ec8790cb9 0xda26abc0070012) (w 0x10e438b4d598652 0x15ac56083ac9ab7 0x158c2c64ac1926e 0x357e18a83669abb)) (q (w 0x9e403382530485 0x358e51e8b1c9ac3 0x43a6b2c3fd07d5 0x35a61c78d678afe) (w 0x240fb4d6b8af6 0xe6c48a4d6d85a6 0x35c601783009adf 0x18b26b9c1ef19fd))) (q (q (w 0x35cc1804d7581ae 0x16a45c485c09aef 0x319663282fc8b83 0xe241c6846916c1) (w 0x1bc127823e96c3 0x2b211fc9bd16f6 0xbfa6bcc03f0116 0x17da6bdc66105be)) (q (w 0x258a2fbc5df1932 0x31ca691c5011a46 0x74c2178011002a 0x1d2a639c293052e) (w 0x241c0058011002a 0x32a665485b08e97 0x23bc46a8c211189 0x35fe1cd89109afb)))))) (q (q (q (q (q (w 0x58a6c0c5371a89 0xf6c09e4d83819e 0x14dc27e413d831e 0x36160bd81ac831f) (w 0xd226c3c0cf0691 0x7344f688119022 0x362e28a867c9b13 0x17326c6c10305fd)) (q (w 0x94c1a3476d8eda 0x36460d483689b1f 0x2fa65f482071761 0x19413b82f5068d) (w 0x4400a81be9b27 0xd1a6cac57b0016 0xaf43ca4d978436 0x366e00a81b89b33))) (q (q (w 0x19226cec1d30022 0x108c3dc4d9f88d6 0x368e13583669b43 0xae40db4da593da) (w 0x36a614b83669b4f 0x35143a94dab865e 0xd2c03681629b5b 0x17ec5554daf98b2)) (q (w 0xe0c5cf4db18472 0x280a6d9c37d06f2 0x5dc0ba80dd01be 0x50c0a086a29b6b) (w 0x36e60ad84fc9b6f 0x16602c807302ed 0x12126ddc49f0e31 0x2f342f14dbd8e72)))) (q (q (q (w 0xa7c6cc4bcd8bc2 0xd417f4dbf853a 0xbfa6e0c2c71762 0x370e01a81e91b32) (w 0x19ea6e2c2e10c49 0x28d26e3c77b14fa 0x125424d89b7077e 0x13462a884d09b93)) (q (w 0x372e11a894706e9 0x115a6e6c4a71841 0x149c0b14dcf89d6 0x2fac60f86469ba3) (w 0x37561708dd39982 0x198a6ebc4ed1b5d 0x35c26ecc63f08da 0xf143324d718062))) (q (q (w 0x132c0854ddb878e 0x19226efc4b71bbb 0xbfa6f0c2c7057a 0x378e162834f019e) (w 0x2faa6f2c5fb0bc9 0x37a66e98de784ae 0x177e2fb82570bbd 0xbfa2fbc43d0ebd)) (q (w 0x7bc17e475f820a 0xc040f58d989bd7 0x122c0854ded85fe 0x81c6938301025e) (w 0x2ecc1b48d990422 0x20fc6934def8692 0x198403f8664907f 0x37ce19785b91be3))))) (q (q (q (q (w 0x37d619681a706d9 0x36526fbc2b705dd 0xc8c6ca4df98652 0xcd43314dfb8632) (w 0x4400a87c29bfb 0x37fe3ec800b0fb2 0x54008800b0e99 0x794180474d91f6)) (q (w 0x8bc62c4e018642 0x5400581ba9c07 0xc0407f81ac9c0b 0x38260a287f49c0f) (w 0x17da705c193129a 0x1df413145f78ac6 0x27cc368477d8c2a 0x383e31a86609c1b))) (q (q (w 0xbb2704c1531c11 0x158c0ef8d13144a 0x118c5ac4a25856e 0xedc10285b507ea) (w 0x16442e686190c2a 0x89451282630b1a 0x287449c84bd0ac6 0xbb437a8a070df2)) (q (w 0x1f42102c1df056e 0x2182176c0fb01e6 0x206a1fac851044a 0x289600880150016) (w 0x21c25acc1470fd9 0x215a708c7c901ea 0x384e17687c701ea 0x253270accd510c1)))) (q (q (q (w 0x6270bc2651292 0x239c51240198022 0xf8e00a83e2944b 0x23470cc1df13d1) (w 0x1e9443d80f31c37 0x25c42094e1d8f92 0x25c4a7497184ca 0x385e0468e169c3f)) (q (w 0x388643381df1225 0x113c53f8dc909f5 0xf2c4954a7f8a76 0xf144954e238782) (w 0x25c20b4e25877a 0xbc2714c39b1c4f 0x5145f14e2b81f6 0x38be1618b7c9c5b))) (q (q (w 0x99a663c235198d 0x16e45934e31812e 0x34046c381b8964f 0xb8417e82ff006a) (w 0x25c4f44d0185be 0x38d625e8ab49c67 0x38de29d80fb1189 0x197a642c43d1909)) (q (w 0x243271cc5810afa 0x1054209839b07b6 0xa2414788989c77 0xa3e10682a08513) (w 0xa8634a86911241 0x6a471ec29b06d5 0xd1c17a82789c7f 0xdec1c2864a9c83))))))) (q (q (q (q (q (q (w 0xb1c313464b86fa 0x391606884949c87 0x28fa723c46f09a5 0x25dc26f4a3f839a) (w 0x215c7098aae92ef 0x340e0f78d02955f 0x39260a9808d0325 0x185a70bc2251c2d)) (q (w 0x2e241c94b6996d2 0x393621986129c97 0xeb2727c0ed0241 0x32465c485b11922) (w 0x1a6a1d0c71b0741 0x132c331414f829e 0x39460a287f28e37 0x394e3168b1f08ad))) (q (q (w 0x1fcc28b81a112c9 0x228c464813f028a 0x39560d0836a8a2f 0x65a72bc1a106d1) (w 0x396e1a08e5992f2 0x145e0a985171185 0x18e472ec3290cc5 0xa4c16d88149cbf)) (q (w 0x39861b58369052e 0x2332731c2550305 0x1eaa732c88b0d2a 0x1cfc5504e67811e) (w 0x118e23186329cd3 0x33da319c53709f5 0x130e2ac855b0986 0x2332735c32713a9)))) (q (q (q (w 0x19ea736c8d10d1a 0x2f1440a4e6f85c2 0x2312738c2970526 0x39d64668e738d26) (w 0x233a73bc6ab1c59 0x2cac69d8305155e 0x39543f9814506ce 0x234c7368e711cea)) (q (w 0x3956732887116a2 0x131c72ec6411cb9 0x39c646488a312fa 0x18d431187770d05) (w 0xdac5578547119e 0x205469a8293060a 0x26fc42284331ce2 0x34ec3e88e2d0d9e))) (q (q (w 0x1fcc4618a6b1b56 0x21c473a85270a2a 0x39945a888d310ae 0x29ae72a85011cda) (w 0x16d2557c6f11c61 0xede2c68591076e 0xd0a0a5c14b029d 0x75c52b414f9cb2)) (q (w 0x16d610e822303ba 0x15725a8c1a906d5 0x149451e4e31947a 0x186272ac55b0aba) (w 0x1594231c61508c6 0x1acc35286e10f0a 0x39e62b58a0c9ce3 0x352273dcb3b05e1))))) (q (q (q (q (w 0x25c41e4d498d56 0x344c2f38b049cfb 0x267433d4e7f8ac2 0x3a0e06c82cc9d03) (w 0x17e42b5863b1c95 0x3a1604b82689c97 0x1d4a743c3310e35 0x147c3d48a3d182e)) (q (w 0x29d42f685f112fa 0xcbc40a8b051656 0x18d445188c90652 0x28f42918b2a982f) (w 0x228c4648c171356 0x39947368e751942 0x1c143558d50982f 0x354628b88571442))) (q (q (w 0x39c26a4cd490df5 0xd5450384bd129e 0x1b3c369808d051a 0x6840c887ab0fe6) (w 0xda440988c70352 0xc1416c830903be 0x384c6a48df705e6 0x145c6a88d3b0fa2)) (q (w 0xadc466864d0cd2 0x196c2ac451790ae 0x33842b885ac9a93 0x305c28b88ce9aa3) (w 0x20f44388e6d1cca 0x145e73a8ca114d6 0x2bea535c94904c9 0x95c2f04c1787b6)))) (q (q (q (w 0x33e46334ca1849e 0x7bc63882fd00ce 0x33fc16f8af899f3 0x33ee0338cfa95f3) (w 0x2fc230cc5630c31 0x2fc64d58e0f0796 0x383c59583cb0a51 0xf2c3314cff9356)) (q (w 0x3a265e086410b7e 0x2df2745c0370759 0x17ac7254b7d857e 0x3a3604887aa9c97) (w 0x21c23bac7750bd1 0x11dc3234e519ca2 0x16dc266866488ef 0x25c4a64e8f864a))) (q (q (w 0x3a4e02180ac9d23 0x34da511c3db1445 0x75469b4e9583ca 0x10b44be4e9784ce) (w 0x130e0d284c29d33 0x3a6e31f85d11725 0x1ada74eca750cfa 0x8dc5c746b7800a)) (q (w 0x3a7e1ca85ae971f 0x1eda750cd990691 0x8bc720441f883e 0x2c0088cce9c83) (w 0x333e6cc81d3002a 0x27a2751c2530695 0xdcc2424ea5811a 0x23c3da437386de)))))) (q (q (q (q (q (w 0x3a9e04b87a10472 0x3aa607d899315b1 0x27a383c39b0e0d 0x198a310c61f0c42) (w 0x108420f4eab9836 0x2b647538944883f 0x339c1b349459806 0x3a9e6d58d9899cf)) (q (w 0x1b3a756c68711d9 0x322662e843d1912 0x16ba757c20706cd 0x25c3d04eb18b72) (w 0x3ad60bd83489d67 0x378275bc4e70691 0xf2c2674eb988e6 0x3aee331866108da))) (q (q (w 0x353a75ec44d0f8d 0x447024ebf81ea 0xcac3314e0583a6 0x18d43d4432b8c82) (w 0x2cac63e8b049d83 0x54008816298fb 0x3b161038bb49d87 0x333e1908317199d)) (q (w 0xbfa680cd010cf1 0x2ad41a34ccf999e 0x19ec273834a956b 0x90462c4ec784a6) (w 0xd1a764c2d1001e 0x3adc33e48119022 0xf8e48183e29d6f 0x2672765c0910f71)))) (q (q (q (w 0x3b365e2832b099a 0x3b3e34b86931131 0x3b3c447869511d9 0x1bc2eb8b7e911f) (w 0x1a041f385e08baf 0x2dfe0dc82fc87cf 0x262a768c00b0022 0x3b4e1c783910a5e)) (q (w 0x179276ac0970829 0x325c4764ed78c3a 0x1ffc0a388dc9db3 0x1e54702834e9db7) (w 0x3b7e70283469dbb 0x3b0c76e4ee18f2a 0x3b8e4ab82649dbb 0x25c0c985031cd1))) (q (q (w 0x1ffc76d88dd122e 0x140e28188aa9dcb 0x3292455c6d718b9 0x34da68bc1df1a2e) (w 0x10642094ee783d6 0x230c07d88589dd3 0x3bb60f58bb09dd7 0x3bbe1a38d8f1c09)) (q (w 0x13164d584c518f9 0x58a778c2330695 0x62779c0070012 0x1e5200cc00b002a) (w 0x18fc3314ef585be 0x1c7e15b871e9def 0x3b4277cc52b177d 0x6f45bf4ed18f2a))))) (q (q (q (q (w 0x3bd677a867a96ff 0x333a77dca0f1235 0xafc6c64ccf858e 0xdc45794317862e) (w 0x12f455a436f86de 0x300c54b86d30552 0x2c6c0dd4ab581f6 0xbca77ec3471362)) (q (w 0x1cac21446f78dee 0x1cae6f086628853 0x1a0410a82090b51 0x11e02381349dff) (w 0x3242780c1d51951 0x1a046264c918d02 0x3c0e75b853c989b 0x1372667cbdd199d))) (q (q (w 0x34b2782c4df1642 0x543984d2d83be 0x1cba783c0110016 0x3c26008800b002a) (w 0x209447e88b312f5 0x189406c895c92f7 0x3a0c3124f0b8c46 0x32641c94e838c46)) (q (w 0x2e2e5c583469933 0xe4a6decdbd0df5 0x268c1894f0d8b76 0x268e15482f28627) (w 0xd1a787c6390cc1 0x2edc5ef49a39346 0x75465c4bdf8d02 0x10de21b870e9973)))) (q (q (q (w 0x2bc2272c4e50cf9 0x1db457d470f844a 0x1c7c387476d844a 0x2c008874d002a) (w 0x381238fc4d50cba 0x77c6ae4af1849e 0x345c29d88cc9abb 0x68c04b841f1dca)) (q (w 0xd9c6aa83690502 0x273c3498863121e 0x64a788c7a1111e 0x1bbc71b86ab13c6) (w 0xa0404b826713d2 0x216c0ef83671aaa 0x223c78888e9139e 0xcc44e74f118f42))) (q (q (w 0x3c464478f111e27 0x2ed42be8de70e3d 0x1441b58331065a 0x15c43408b530332) (w 0x2d4e0a281928e3f 0xda419883271bd1 0x15f45784de786d6 0xcb41938bb51792)) (q (w 0x664340836b06d2 0x318663082689e2b 0x317278bc8ab0e8d 0x387c4414f19812e) (w 0xdac25e83310502 0x66438f870306d2 0x3b94349868f122e 0x136444786930f42)))))))) (q (q (q (q (q (q (q (w 0x1a4c34489231e22 0x1443bf814e8e3f 0x89415b8e7501f6 0x237443f853b012e) (w 0x1e844e7833110c6 0x223c38f8693122e 0x328a38fc693123e 0x25bc50e8a230c06)) (q (w 0xf6c0a483430e06 0x5140a74ca3844a 0x328c46a8e37012e 0xcc402888ed0fee) (w 0x23bc4e782b7044a 0x1c7c475885b10ea 0x27a20a7c7a1111e 0x233407d89d91972))) (q (q (w 0x3b9420f82810a76 0x1a04198836710c6 0x379c0d189cf012e 0x3c543d0869303ea) (w 0x223c2b88f11029e 0x30d61ed8c348e3f 0x2f7c5e485b915e1 0x30d446a853b1d9a)) (q (w 0x239c198836711da 0x273c78a87f71152 0x15c46f381a30f5e 0x53c38f8caf11d6) (w 0x16fa0a7c88f1e22 0x383c2668e830392 0x133619889ab0c6a 0x1c7e43e8e490f69)))) (q (q (q (w 0x2f7e43980971c15 0x223c3a984cd139d 0x351c4e744cd829e 0xe5425e8c609947) (w 0x5140c98b090da6 0x200c50787bb0842 0x25c34786811106 0x7346604c618f42)) (q (w 0x318431a8e83195f 0x1dd2630c693122e 0xd4c1aa83d7050e 0xd0468985cd04ca) (w 0x1b4c3808769097a 0x1eec0a281930d9e 0x24144168803141e 0xf5e3d080971106))) (q (q (w 0x2ee4772851b1655 0x15ec1eb83311356 0x68c630837d0ac2 0x1a3c48b8ca30332) (w 0x1e8444784cd0d26 0x33021ebc669029e 0x18d458284c51d8e 0x133630d8496898b)) (q (w 0x273c1988d550989 0xf5e0a7888f07ae 0x223a507c7951ca5 0x89448b4c6186d2) (w 0xf5c0fa4de790fe 0x387e4a6888487af 0x38de76e853b1029 0x2892741c33106cd))))) (q (q (q (q (w 0xf7c34f4ec7989e 0xa1c0ee8a0314ae 0x9a41258353056a 0x12f41a0834304ca) (w 0x64c36786d30e02 0x1fdc3d78097028a 0x206447281990346 0x273a766c225114e)) (q (w 0xdac19682111c1e 0x3b9647588751d9a 0x3c4612b8b05139d 0xdac6278ee5144a) (w 0x2b2c47588751d9a 0x53c3d0888f11da 0x223a565c3d710b6 0x13144e74ca39946))) (q (q (w 0x14ec4628ab5060a 0x23b44968c3511aa 0x2b2c42d88eb029e 0xf5c3d781990fee) (w 0x223c65181a3012e 0x3b420a7ca870f42 0x255a1ebc1d3002a 0x1a4c48b44c5828a)) (q (w 0x7240e682a2956b 0x1dfc4ab894e9597 0xd9c140869310fe 0x1e840288097156a) (w 0x328e447814f063a 0x3b3618e81a306d1 0x37ba641cc8310fd 0x3fc633815f1de2)))) (q (q (q (w 0xc744f88efd1306 0x37bc1638de89bdf 0xc741b389f11dfa 0x4c349872e9bdf) (w 0x40c07f853d1bde 0x3002768c31d13e2 0x36643778ce70d56 0xc040ea820704ce)) (q (w 0x2b2c04b8ed105fe 0x260c1b482810346 0x53c18e87a106ce 0x328e0fa8ca3111e) (w 0x1b4c25e8839129d 0x6645b187f69da3 0x24476883691dcb 0xc7443a8ecd0f5e))) (q (q (w 0x1e840a788eb111e 0xd9c4474ecd9946 0x202414e8ec69de3 0x139c33e48098346) (w 0x81c5128ce704ae 0x23545438def0602 0x20243d78acb186a 0x3b3402887f71de2)) (q (w 0x328c45488eb11da 0x53e447814f063a 0x1ac419f83530d69 0x7fc1dc80450b6a) (w 0x99c1328247003a 0x1aec25e80ab015a 0x64c36786d30e02 0x1ffc3db877f1612)))))) (q (q (q (q (q (w 0x218c41288fd1166 0x3bc4140869310fe 0x1e8404b81990226 0x223c63081a3083e) (w 0x33842d9860c803b 0xe542f088e90bce 0xf4c10d81d503be 0x2ccc13282671612)) (q (w 0x12f4476892d192e 0x3b940a286d30d52 0x216c43a87f70f5e 0x6640d18097003a) (w 0x1e840a7868118c2 0x764478f13111e 0x11633c83ff1429 0x36543408d691db9))) (q (q (w 0x31346b48e0483ff 0x36ba123cd950d02 0x2e8c11a8ca109e6 0xda41b381a30546) (w 0x223c0a7868100a2 0x1ac64478f13003a 0x202629e8967139d 0x139c2798ed70cf5)) (q (w 0x1a041a58bc9068e 0x218c4a288cc942b 0x99437786ab0d26 0x25c2e18a150436) (w 0x14ec1b382810f42 0x328e34388d298c3 0x20240e48c61150d 0xcb46a983670422)))) (q (q (q (w 0x223c0a7801d0d62 0x285471a86d298c3 0x216c4628a87128a 0x844404853b18c2) (w 0x354c04b83670502 0x7435881c9065a 0x53c2e1888f0f42 0x99c4a48196803b)) (q (w 0x6e2358c097028a 0xbfc17e8b1b01fa 0xc047038c668373 0x2f7c3448e1e9013) (w 0x99c04b86ef0d56 0x1e3c7054945812e 0x278c47987f706ae 0x1e3e04b894510ea))) (q (q (w 0x95c65080450cf9 0xaa40ea878f0546 0x14f40818d8d0602 0x1440a787a10d02) (w 0xd9c14083690346 0x116447801d063a 0x68c04b841f0825 0x3b943d7478f8e4e)) (q (w 0x1bbc355878f10ea 0x6e440481d504ce 0x32841f383d306f2 0x114151824f04ae) (w 0xd9c0d18281012e 0x1a043d0836900a2 0x223c00e831d029e 0x8d46d78ca0808b))))) (q (q (q (q (w 0x14f46c682bd03fe 0x38cc40341b98d02 0x2c6c4d880ed03aa 0x2a1a0ffc2ff05fa) (w 0x32821f3cd991306 0x7fc1f38ba309e6 0x1441b382810372 0x53c340804513e2)) (q (w 0x116447801d063a 0xc040978bbd139d 0xda41b38211040e 0x223c00e8045063a) (w 0x11638f88da803b 0x53e0e6863d1981 0x6e61a489b102c5 0x283a0ffcebb0cf5))) (q (q (w 0x205a1f3c0151b2a 0x13ce00a80110016 0x7ac2dc8e0f1a6d 0x1e3e47f8f088e3f) (w 0x3142403ced11d7d 0x235c2794809833a 0x205e0bd867c89e7 0x3b7a46bc319185d)) (q (w 0x624a2c9831b32 0x94c5bd40198f62 0x2340ca47b195fa 0x278e14e878e9293) (w 0x20124a4c0f51291 0x2443d649f19e32 0xf6c3d88896941f 0x1cfc59c4a1587a6)))) (q (q (q (w 0x2f7e09f8b7b8326 0x60c0c3847501cd 0x354e643879498c3 0x26ea1b2c29d06c9) (w 0x16ec2674d698f2a 0x37be70789ab17fa 0x398a703c08d1565 0x1ec0c44e1f86c6)) (q (w 0x41408381be80f7 0xc7c6bd883e9c6b 0x398e2cd86829af7 0x2472763c6851245) (w 0x3b9a766c885044a 0xaf46c44ed18392 0x3b5e6df83669b13 0x293a773c57d0b4d))) (q (q (w 0x366a527c7950016 0x366e00881d30016 0x188a778c7c51981 0x3bf631a89ab0912) (w 0x125424d83bf09ad 0x2db62f68b6c8937 0x207418d8dc10375 0x2df45418e0506f6)) (q (w 0x260c2ff8bdd0bb2 0x251c163834900d6 0xc041038d989e13 0x3c4e4c1836705fe) (w 0xcfa527c31b149d 0x12345384f1582a6 0x95c151448d806e 0x3c760a388729e37))))))) (q (q (q (q (q (q (w 0x179c5e64f1f8fda 0x3c8e5658bb29e43 0x34da0fbc03903ed 0x1fd26b6cad31ada) (w 0x3c1a792caa71266 0x25c7714f078ff2 0x316e0488c5a9e4f 0x3ca63ef84a31199)) (q (w 0x2bf2144c25d0511 0x17e43d84afd8bf2 0x278e14f89e28f63 0x361a560c5f91581) (w 0x7246f94d8781a2 0x3cae19689d49be7 0x33ea67cc5fd19f1 0x147c33d4cfb8d02))) (q (q (w 0xe2e1c58a429e5b 0x2d82521c3bd1a39 0x6d42da4b6188ce 0x34762c08e4a8b6b) (w 0x1c7a725c57f1ddd 0x15dc3ba471f8646 0x1dd60da8a568aef 0xd2a41fc31f107d)) (q (w 0x27bc57c4a579bae 0x375e31d8f2c95f3 0x1c7a1c5c3c50715 0xc546d2471f8392) (w 0x3b960d38ee49b4b 0x1164234838d1759 0x94c7024bad997a 0x3cb65658d5e9ddf)))) (q (q (q (w 0x902797c25d0bfd 0xa7c4784f31849e 0x3cce18a836891e3 0x2372527ca4f1e25) (w 0x293a79ac8e10d1a 0x14543d44a4f9306 0x286469886469e6f 0x2112698c51514ea)) (q (w 0x3d45534f398e7e 0x3cf61408bb29e77 0x188a79fc96f1949 0xa343da4f4186f6) (w 0x134a7a1c2251bce 0x2984218855d1622 0x3d161f58bcc94c3 0x31727a3c1491009))) (q (q (w 0x238c4028f49811a 0x14042614f4b8f7a 0x3d3e49f8b929e9b 0x2a7c2ae4f518ab6) (w 0x724108883e9ea7 0x3d5e3238ef09eab 0x22827acc4231949 0x93c4a2437386e6)) (q (w 0x2286799894706d6 0x262a4a2c5150ab5 0x3cde2c083911e6e 0x17025a4c1471691) (w 0x2aaa7adc1ef0bfa 0x36ce2fd82391b66 0x33e27aecccb0f41 0x3d7e0f785fd13c2))))) (q (q (q (q (w 0x1f946b7808f13b5 0x1a0a7b0c8d30f7a 0x109c38b4f6384de 0x3d965b08456884f) (w 0x3d9e487828d0f65 0x2bfe1bb838515fd 0x1ef209ec1470279 0x10942134f698352)) (q (w 0x109e04787bc884b 0x6a43bf8b190f6d 0x3a560e48e949ed7 0x13da768c31b1da1) (w 0x51419f4f6d889e 0x2347714f6f86ae 0x1ef461a88e29ee3 0x3dce491891d100a))) (q (q (w 0x20125c1cb830725 0x1e927bac88516a6 0x3d2643987ed1e92 0x2b4a74ac31b1d29) (w 0xaa43874ad3967e 0x15fc3ca8624967f 0x3dde5fc86791b2a 0x1e325a4cb491b99)) (q (w 0xc6c6d44f798636 0x3df604787ba9ef7 0x22827bfc1a11ed5 0xdac1b48de90636) (w 0x145427b48a19e66 0x19f42028a389bd3 0xdac3c3867c9f03 0x1d7a7c1c5270ab6)))) (q (q (q (w 0x3c46db475f858a 0x39263558e489f0b 0x42c00b80cf1a85 0xbf413583469f0f) (w 0x3e2e1178e049f13 0xbd403382790ea2 0xdec57f4751858a 0x36647c44aff8702)) (q (w 0xaf42b64f8d852e 0x7bc17e8cf9058a 0x3e4607a87de9f1f 0x414313846f0935) (w 0x126e2298c0b0592 0x29724d9c1051365 0x642526c2c7149a 0x40c4da4f938dae))) (q (q (w 0xd2c1198ea0936b 0x1f0e4da87c29d43 0x70c0e281130671 0x11e457f87c316fe) (w 0x1f0e28e84fa838b 0x26d644b87971119 0x120a30cc43d0c31 0x19ea57fcc211afe)) (q (w 0x20746364b7f8ef6 0x35fe1ff83ea903b 0xbfa56fc0d915bd 0x7144b64f9596fe) (w 0x3e5e035894692db 0x2b1a6bac0d51ae9 0x110421b4f9988da 0x11061f88a00886f)))))) (q (q (q (q (q (w 0x3e2a7c1c1a11f05 0x3e6e13e827f041a 0x62201cc0390931 0x17ac5894f9d82b6) (w 0x18dc5674b13870e 0xb24229862c9f3f 0x440ac807a9f43 0x2f0456681ab01ce)) (q (w 0xf4203dc00f1a4e 0x32022dec5bd009a 0xddc2494c818866 0x10045c94fa386f6) (w 0xe2c2184fa5871a 0x3e9e0c481aa8717 0xf961f2815f09f9 0x2d0249ecee71279))) (q (q (w 0x2d062b881bf1c6a 0x3e8a773c5631415 0x36bc2f24fa9896e 0x4b44d58cf09f57) (w 0x262c6164fad8336 0x95404244af895e 0x24ac7d18c7a810b 0x49c06f8d1a985b)) (q (w 0x291c3124c7b824a 0x2212523c66314f2 0x18a268dc87f0d0e 0xe4a314c46908e6) (w 0x31a27d7c8ff116a 0x3ec61be837b002e 0x3b1a7d9ccdd06d1 0x2ce44714ec78d1a)))) (q (q (q (w 0x3d1c4714fb5923a 0xfa61ff83e89e8f 0x3ede019802f0931 0x33d27dccc350f79) (w 0x1a1c4904fbb8866 0x54c26e46858d0a 0x24cc7dfc73f1f7b 0x124c07684331f83)) (q (w 0x5241ab89769f87 0x2444b8497787b6 0x305e60b88dc9f8b 0x15ac204894b0a69) (w 0x15ec6b34fc7961e 0x3efe7df8e909acf 0x257400480d11a71 0x11cc3138b1d0cc6))) (q (q (w 0x279c5c14fc988d2 0x3f2e216855c9707 0x197a166c4530599 0x14842928e391a32) (w 0x1ffc6f389769a33 0x1e424bbc33b122e 0x38e45244fcd81a2 0x1a1c34588989493)) (q (w 0x376c30d82f89f9f 0x33927e8c5b70746 0x15727e4ccf11f92 0x2d1468c8b831fa2) (w 0x3f4629085250342 0x3f4e32f85950c45 0x15843568b3f0c49 0xf6c59c876d0e8e))))) (q (q (q (q (w 0x1b5c4a6476d82a6 0x189419482cc929b 0x2cfe58e86630c46 0xf1c7eac1a11ca9) (w 0x38e4567865f19e2 0x292c6794acf8a72 0x32841b54a4b865e 0x351471c8fd09faf)) (q (w 0x3f1c4bb4fd18a72 0x14046a287a11fa2 0x23b429c86851f9e 0x3ce24bbc6890d0e) (w 0x1ffc5778f7f0866 0xcec2808cf11f92 0x3f0c4a94f398a72 0x6845a2855d077a))) (q (q (w 0x23b429c89771e72 0x3f3c71c86890d0e 0x124a4bbc6850a02 0x11a42398f399fa6) (w 0x1a1c46e4fc38a72 0x2dda4bbc9771f93 0x2dde33282f90bfa 0x3f664918695113d)) (q (w 0x6a47a54fdb92ee 0x17342b0894b19ca 0x1d1c3a186d7143a 0x24747da8ecd07b6) (w 0x238c2808fc71e8e 0x3d2e19d8d450f42 0x3d2c7e8868d1251 0x3d2e7ed89771246)))) (q (q (q (w 0x3d2c7e8c1f511e5 0x2c643de4f4b92ee 0x33943a381a90dae 0x2b1c2198469108a) (w 0x140467888051e8e 0x3b1c4944f4791c6 0x23c6088fbc9d8f 0x124c076843302a6)) (q (w 0x33dc1de89530f7a 0x14840d08b450aba 0x238c48585011e8e 0x3f447a58fdb12ee) (w 0x14e47e84c1192ee 0x1a124bbc9771822 0x3ab2608c977096e 0x245a608cc110d12))) (q (q (w 0x12dc7634c17982e 0x3f424bbcc1112ee 0x2b124bbc9771822 0xa8444c4ac5885a) (w 0xe9425942a1913a 0x72c2be8bb4874b 0x34431644b38af6 0x19e244ec49518d2)) (q (w 0x3654181861d1a06 0x40c70081ef1eb6 0x304629c801d062e 0x169a634c9890321) (w 0x15ec2be89e7091e 0x1124297448f8d02 0x15f6587856b0812 0x3806446869511b9)))))))))) (q (q (q (q (q (q (w 0x27225ffc38717fd 0xbdc52349c9820e 0x1d4c61d8fad0c4a 0x25f42db83c7191a) (w 0x18d432f8e391356 0x3ce42348c7e9d5b 0xa8475686351e73 0x112463f4f4792ee)) (q (w 0x3ab431a8f470ea6 0x1e427a3c9770542 0x1d4c699862508a6 0x3d1c29485b7191a) (w 0x197c71c89ab0676 0x1e464bb82a10c6a 0x32340768fc11c01 0x197c71c850112fa))) (q (q (w 0x10cc31a8c7f0c6a 0x3f0446a4f4788d2 0x3d6e0768fc09e97 0x3d2c7ad86971119) (w 0x149c2948c8d01da 0x2b9c69984331e8e 0x197c71c85010f22 0x1a5e4bb82a10c6a)) (q (w 0x12462488fcd12d1 0x245a3c8cfd3092d 0x223a7a3c8dd0eda 0xd0a34bc6970a72) (w 0x1a344834f4b92f2 0x148c28f897d1f5e 0x25dc7e8c9cf1eb7 0x2a8e1128aa29fa7)))) (q (q (q (w 0x3f6e48d868d122d 0x1d4c66882cd0c45 0x2382166cd450d06 0x3d1c3468fdb0eda) (w 0x32bc19d82cd0f42 0x3d1e5c187528edb 0x3f761c483870c46 0x154c0d48b6f0b79)) (q (w 0xdac18e831b00e2 0x25bc64986791982 0x14047de83db0e86 0x2a8c3d04071870e) (w 0x16f63128cd10ac2 0x3bc43d08d4500e1 0xaa40de8343044a 0x3ef43a386ad0b7a))) (q (q (w 0x3f742198f3502a6 0x302c4e486831fb6 0x3f4c5ff81650eda 0x1a5c1f489770a02) (w 0x149c4e740718676 0x1c64bb807107d3 0x16044bb897d139d 0x3d1c44e407180e2)) (q (w 0x3dac34687ba8b7b 0x3b44a9855d0352 0x1b5c19d879f1632 0xf6c0a98afb0e8e) (w 0x1c45ff8fdb1e6a 0x25dc1f486970a02 0x126401a8c7480e3 0x17e42b583a31712))))) (q (q (q (q (w 0x1db60d48fca8d5b 0x244c551c68d121d 0x77c303886296df 0x25bc20a85910b16) (w 0x65c36886d30eb6 0x227407683950ac2 0x227619d84950926 0x10cc7de894d0e8d)) (q (w 0x3cd40a98b6f113a 0x14047ad86ad012e 0x25dc0388ccb0f42 0x1d147de489d939e) (w 0x19443278a00929b 0xd541a986a48ca3 0x7642b48db50eae 0x19442c7858b03c2))) (q (q (w 0x20943ff87df0f6e 0x1eea605c92111fa 0x302c63ac68d0846 0x1b1c3ad896f082a) (w 0x1b4c1ea83dd0d96 0x304c1b786cf0da2 0xe540a98097032e 0x125424980ed0206)) (q (w 0x10cc7df4c0b8c1e 0x149c7ad876d1816 0x2b9c4e78f3516de 0x170c66587a1113a) (w 0x25dc34b850100e2 0x227629c89ce80e3 0x3cc634407180e2 0x235434988dc9817)))) (q (q (q (w 0x124c24884969827 0x16dc2ca839308d2 0x2fe458287530812 0x29e459f83291b2a) (w 0x18d44d58e390cbe 0x25dc19d869700e2 0x124625a897c80e3 0x1c44e784b51eb5)) (q (w 0x3bf46bb459592ee 0xb346a2831f0ea6 0x31fa166c635195e 0x12dc4bb863508da) (w 0x14a234bc0710b2a 0x12ec4bb86971306 0xcfa038c0710b2a 0x1b3c444870106a2))) (q (q (w 0x3b417b8aa706d2 0x14e47d189b70aa2 0xe0c1c2852f0e62 0xaa400b800d0026) (w 0x3ea21a8c8a502a6 0xe14325852d0a72 0x18d41f445958706 0x18b431183510b2a)) (q (w 0x1c41be837b1f62 0x1a4444f40718676 0x27c21a8c9c51252 0x192e402891d1cd2) (w 0x1a5e29c84691619 0xe652e80391499 0x27a244fcf1716cd 0x1a14763497781e6)))))) (q (q (q (q (w 0x27c67e488e2938b 0x219c586c14717c5 0x1d1a59fc7e31006 0x2232649c4dd1f26) (w 0x3d22657c8e30d16 0x21cc44287ed1756 0x3b1e34387fe9cd3 0x192a78bcc350f4d)) (q (w 0x3e5c0b1464b9f9e 0x35143258ab09e8f 0x14c429c8cf10a02 0x6e468d464b995e) (w 0x114c25b8a490c3e 0x33c4038864b15de 0x3e7a325c531138a 0x32be25b8e391f86))) (q (q (w 0x1fb443f8c350f49 0x3b6c4174f5b90fa 0x3dae047882f922e 0x3e4e34387ff0f6e) (w 0x201448e8fb91245 0x192c0d489f11f26 0x14e46788caf19ca 0x192e29889c5096e)) (q (w 0x2212657c23d1041 0x1c4657886b0d16 0x6a46578e689f27 0x178c2fd8ab11f26) (w 0x292430f861b0bba 0x290429a8ce50812 0x2bbc34b843308a6 0x12dc71c864b1f8e)))) (q (q (q (w 0x33c42988539138a 0x8bc3ca453180e2 0x3ad41a585358586 0x391467a464b82f6) (w 0x29065c78c248d2f 0x14d61a585350691 0x7c60f8810714b9 0x14cc03581550375)) (q (w 0x2bbe0f88ab1928e 0x2dda325c64b06d5 0x186c5a285b70746 0x12dc68c8b831c72) (w 0x2d1629c85210a4a 0x3ac25bbc68710fd 0x29ba657c5fd03ce 0x6ec1a34a6f968a))) (q (q (w 0x2904672c95102aa 0x29bc1a84a41971e 0x1a4c43a43518a62 0xa247934a6f90fe) (w 0x21ac34a887e8513 0xf6c64b8fc49a33 0x391647588ed0f5e 0x3094672c15719c9)) (w 0x3ac60798d4e9cd3 0x14d40bd899b1f65 0x35146d58a41091e 0x91f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(14,123160269013145),(18,127242025229758921382625287),(22,109413823348873),(28,4929195053208780138374133886337174),(34,86446830160559465074343983),(35,55616823422429918951276689),(40,106115221397657),(44,85837127731351193309552651),(46,126033247002113479417102347),(47,774704907479539853),(51,1071953480082833547),(56,1094496220117393467),(61,23112771398892043419860047641031556920497897865355),(63,1135041812513890484),(65,76472675432724834878128272),(66,918831641232777354),(79,9187577560622870315190),(98,127242468005662085500534803),(99,534854176828936409132123234440),(134,117659959230615),(135,8781713157805590659276),(158,3948013103322346209294),(165,14351864159359312551942),(167,139104530284725),(178,119859250954395),(179,107214867234971),(190,121508115734677),(198,4464359791306752598030),(199,1013430877135913114),(219,29922832695026112912244742),(220,981887535050621074),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,5030592245946530068857430998073478),(233,107214464712872),(248,8966158069546815512711),(249,819750800968704134),(250,2064481),(251,1035937327380496551),(252,1035927981128999046),(255,76473745668175471400386712),(256,7302553858654636807934968194465862),(258,163354646046384696539016463816118745096239),(267,15436873830),(277,163425616307353245215308726278),(278,10994736881380184383498),(285,1062978716488294539),(287,73450951463264431780536494),(288,1053937981860438154),(289,1053944578930204810),(291,71032620132100024831377546),(324,864770296446795802),(327,864792845160399020),(336,2031808),(338,105564995960976),(339,8633940980853356912704),(358,344407132474563487260647442112177535140015),(359,1089973376620331187),(360,1089971177462849682),(361,1089973376486105234),(374,117657945169943),(380,4706091024657837519533771406647470),(393,2434136759790973803798492227059736),(395,1094492919233421465),(405,1139547609419391129),(414,7505387856700126030729720984199195),(424,623995230566764424704181158080),(434,869295894763405457),(439,4496506894),(441,188030850195478),(442,1139547061408850093),(447,14794739153262386675778),(453,9298280542511763652752),(464,15053002578592818323462),(466,68916963040788673559994503),(468,8523395679932774531207),(469,126458200129735),(470,117661167575174),(471,126457260597382),(472,126458200121478),(475,891425031574052344718489354278),(491,8412544060560386654376),(496,12175328519691929477130),(497,1089970077414260850),(498,8191345281055344517259),(499,73450656238788712510881960),(500,139104865722525),(501,119860459298954),(502,128656552321162),(503,128657491845258),(506,8633913996085943459883),(520,3247018815225808371782),(527,9664471121),(530,122407908650548009959440401),(531,138548129792015),(532,119687788644910898784829456),(535,8412584591307564245127),(539,19109680895795185690677187267669344262),(544,3122383375952297372136621685297776514333548554),(546,12470512453668838203410),(548,1139544311555875029),(550,391843957598208014),(554,1089990970954121427),(555,981902380739747986),(556,1089988771796639890),(557,1089990970819895442),(561,921139219441970303187357696050),(562,124523639479311455545344020),(571,1117027414004105365),(575,1013428126947156118),(579,12214837302),(580,119861331779735),(582,14564253847),(583,41377150566334293134397165336826077341),(584,76472970819354333613318338),(589,614091709994231467421266542739),(592,1117015867252736089),(597,1135035757280059467),(599,626468692572330522961732239554),(600,9187505488733838868674),(601,1071983720276607150),(606,3481903),(609,68917073752787108832157841),(610,166579971268622),(614,74055672591451736891768982),(616,9150580475388960710808),(618,819754099772031030),(626,1139540463063883979),(631,1504264404458881038),(633,981883686357368922),(641,481938492549734414),(651,117660227911766),(652,1139532766214004890),(660,9335079443521531822237),(664,76171292748756839694876828),(665,133603213631642),(666,8966144543353965183130),(676,12323460930730765926414),(690,194620672491619),(691,194621209362531),(692,194621209395299),(694,564559297937638673671957897362),(695,16242229475),(696,16242262243),(699,307042983687456028022492430370),(702,42041764574133294031844151901581492380),(714,9298253509369731408067),(722,8523395679932774670486),(730,247607957310063223079140941863),(734,330793345069258682370909842816894053597366),(735,128108541313192),(736,9150657044280012767398),(747,15906463915),(751,9298230999068712509610),(756,13429788193594314162220),(761,138554371817644),(762,130307833036972),(763,34760565385583354886971479),(780,111829881547431942942285874),(784,9187573052623585460403),(788,1094498969097773234),(793,1013430877135978650),(801,1121515068766748853),(803,1117027414004367540),(804,1135041812513849524),(805,4929190101145542865615148939542685),(808,3122269041908022847855537332296288290824396810),(814,837768498281513018),(834,2031741),(843,67103352950441142543343768),(844,15053101676479002705984),(845,14351864145614343323654),(846,15532703475857474396182),(847,128451098641342737766514699),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,3449143),(852,3481969),(853,3514655),(854,4929207435329477451757677033472174),(855,126033542186047456325828627),(856,2176931999320914501654),(857,14315123789751604543522),(858,14499591230488700059682),(859,9924645567924050935814),(861,3481873),(862,3514641),(863,14647165183078376472610),(864,14794739135668052885538),(867,3449113),(868,4783645972654636619433760449874160146444328970),(869,3416349),(870,3383583),(874,1121530462063755417),(875,3547423),(876,14499591248083033849922),(877,130568268577384601418874900),(878,14757953771299649880128),(879,14905527723889326293056),(880,3187043),(881,1004405532986228875),(883,190770636734478),(886,211692274780913678),(888,3547439),(891,16624574905800796888285198),(894,3547447),(896,3416379),(899,13208332681419566800943),(901,1035908187906162790),(902,999917878962176135),(903,11585037213481465954351),(904,14647165200672710262850),(905,3318091),(906,3318109),(907,14942313105852063088706),(908,15052993570294320398402),(909,1121530462734844057),(911,9335174024610325127337),(914,43985431379982),(915,3514703),(917,623997043402050974995499638963),(918,3187027),(919,80273610948720),(920,702641815480746012),(922,23018553366),(924,3514711),(927,2842911),(930,3514715),(933,1116991675178483832),(934,1053941280395296874),(935,3514721),(936,39548326143290259614729716814256078982),(937,15705358563),(941,3449191),(942,1616840650576674838),(943,968376736571383955),(948,3416427),(949,35063092006408789468790858),(950,8302034751047320739985),(954,2028404386284037923462673126735878),(955,16040878255),(956,1116994424628682904),(957,136355885244595),(958,287236849347309189185243791398),(959,102265051283483),(963,130307833077937),(964,3449209),(965,12322906983029065572432),(966,71939498793112749145948328),(967,98967590600816),(968,616567893005273939377871536278),(969,16912678936),(970,1026919683100868776),(971,1558304301049856026),(972,1558304301049856059),(975,481935743770910742),(976,1425454),(980,9003105606939157643476),(984,1094503917571096749),(993,9335052420824926757018),(994,139104596926637),(1011,1121531013027602608),(1012,463918595743883281),(1027,477900469699854136433271054350),(1028,106114483200145),(1029,72241435275770306198257839),(1031,864771402066083904),(1032,1053945129088696492),(1034,963869287847886934),(1035,1139540458902626459),(1037,1008886590141939808),(1038,569519521387187744467288481926),(1040,8043622687134687838346),(1041,116011027546259),(1043,1292583126337929242),(1045,8006855317920656318642),(1047,579421830598674128472371339278),(1049,1135006073687965820),(1050,139104060121269),(1051,8302025743848535466129),(1052,12953518129),(1055,76171514204269011489185972),(1057,15033876534),(1058,12765561280206010277917),(1062,74055672631994578025996458),(1095,1835200),(1102,16644825303),(1103,562999986703540238),(1104,76473708729634283465400480),(1109,238050374557710),(1131,1139547609419407541),(1144,869295344739156113),(1173,1094495120471548102),(1174,8264925050529462878257),(1175,233659844657166),(1176,2941231),(1177,157236270161942),(1178,12550815771),(1179,1094503917638443206),(1180,3481959),(1181,1094503914618134703),(1182,9150657044280013168838),(1183,1026940026280878283),(1184,1058448728514674830),(1185,11142297321521979711530),(1186,9335065933273680707744),(1187,133603213631658),(1188,1288077325338091537),(1189,133605831188693),(1190,1932094823784398907),(1191,11142315338119512449038),(1192,8965991420966902775942),(1193,999917328803635350),(1194,34760233285634986286137366),(1195,20334198798),(1196,166588562423822),(1197,157233853964302),(1198,837771247731761298),(1199,139104596893867),(1200,725165861937872960),(1201,8154325639884241059904),(1202,68917073743779359821660314),(1203,1121523864993988761),(1204,1139547611231568050),(1205,9334921798841869369497),(1206,5030592245945681478077302210347094),(1207,3481935),(1208,2951812344557387202574),(1209,71939720181062681064751242),(1210,9335065917326600863884),(1211,2029358046731238055950),(1212,2580767),(1213,33853022344527157685223464),(1214,9335079445721964413122),(1215,1139531664957218976),(1216,1914056233065955342),(1217,2072805),(1218,122060556427459),(1219,2810167),(1220,1292563883072208918),(1221,16980418780),(1222,3449175),(1223,2810143),(1224,396364600662245398),(1225,1292563883072307222),(1226,10588949044705714552854),(1227,71938244396500788295458962),(1228,2810191),(1229,106114617548960),(1230,9335079443522806939842),(1231,9187573042176412975271),(1232,1121530459983323305),(1233,11437823592292419944470),(1234,3800425643781877055505),(1235,14315123807345938333762),(1236,7121285487298574753916),(1237,1139547611231617208),(1238,15973753047),(1239,869297544769192109),(1240,12550815883),(1241,8191340775807120760979),(1242,104580717454782197068726298),(1243,122060220686486),(1244,1062978718233223343),(1245,1139547611231699122),(1246,1094504467595583658),(1247,3416411),(1248,2842967),(1249,34760011924706101771681818),(1250,2064632),(1251,1139547611231748312),(1252,8191327264457543311495),(1253,157785287868430),(1254,16913465568),(1255,2031840),(1256,136354475720758),(1257,1121523865665331384),(1258,123708011643033),(1259,123708011634841),(1260,43985162911758),(1261,396364600662237198),(1262,1040432130981970062),(1263,8929260079443331440723),(1264,130857387450534),(1265,869293696008462448),(1266,136354878718054),(1267,16309330130),(1268,216198623187353614),(1269,1035930179346415643),(1270,102816619602090),(1271,16711983288),(1272,16913219674),(1273,3449203),(1274,67707926414585169974591632),(1275,2332704912893443004169322554933273),(1276,5050894460773731803735194545209366),(1277,12550750259),(1278,12549775403),(1279,102816753819802),(1280,3122240455364105195389349438561857214248787978),(1281,16616688715103144019930474951534026758),(1282,2170465435547780508135207559380998),(1283,3416435),(1284,1670866251771428886),(1285,35063091988392191936053318),(1286,9335174031210683580598),(1287,981863889644150799),(1288,1071985919098314891),(1289,1071985919098216587),(1290,601710798702222432333000695872),(1291,16980344949),(1292,1117027414004408500),(1293,139102986346675),(1294,3481963),(1295,1071952929991499918),(1296,11585073225236054728730),(1297,13355929156955450859567),(1298,1008905284121591904),(1299,1103514963975757970),(1300,122060489121946),(1301,2312442310028077872559061452996626),(1302,116009685147786),(1303,1094495120404332698),(1304,2064613),(1305,557140121178950011139103326352),(1306,8412710712439907877058),(1307,8191327264458147061907),(1308,8412728726839155589314),(1309,564568668109027016408521334934),(1310,9187505493132019597506),(1311,1116998273120706712),(1312,8965991420966634496134),(1313,497712046973484638866670493838),(1314,8412728729038447247554),(1315,616567893005251421378190950552),(1316,1121530463070650568),(1317,1121515067424448672),(1318,73450729886136376067539078),(1319,5132019140479514595132232758034582),(1320,869294245563072656),(1321,7121280982050149761170),(1322,235851082842137),(1323,995407130629849244),(1324,9150454355355659141272),(1325,9298280542513307254996),(1326,1094477526070509718),(1327,1013431976446238880),(1328,614086269754220188250242482320),(1329,136905573728361),(1330,106115154387104),(1331,1013431976714641568),(1332,1049436031634735248),(1333,1292559484488859662),(1334,1121530462131003561),(1335,15033909306),(1336,119311374540934),(1337,8966117539351138853014),(1338,139104597319899),(1339,1121530462063894697),(1340,136905573990569),(1341,819750799357165583),(1342,133055739748507),(1343,8966144560948835467414),(1344,157236001456153),(1345,1094498968359362743),(1346,19193315345),(1347,2064608),(1348,8302034753246612430993),(1349,84629271881429188815798289),(1350,247615514018863101733507317766),(1351,1099011915513651410),(1352,1292566082363932698),(1353,9187491980683735875734),(1354,8634076146574324023500),(1355,252231819058135054),(1356,157236001447953),(1357,1013431976446304413),(1358,2028466291749516060052333485178886),(1359,8412728726838417309849),(1360,1558304301117038621),(1361,15436030054),(1362,134702725243050),(1363,157234122432534),(1364,1099011914909311159),(1365,8781523980229606236330),(1366,43985431347217),(1367,238047489024038),(1368,8965991420967171367046),(1369,4243161012903637884942),(1370,15704342625),(1371,396364600662482970),(1372,869295894494970001),(1373,1035925232752582790),(1374,9335115476167445512386),(1375,1504258905759424519),(1376,8966176093294126874824),(1377,8486511180284925698087),(1378,8302034751047320412305),(1379,69521425955105635693035714),(1380,463918595743858702),(1381,99517682008208),(1382,1121523865061089449),(1383,343046003027152240396936389762507645403329),(1384,1121520017039089872),(1385,8486331036855090684078),(1386,873792346357121158),(1387,12618090917005437370455),(1388,157236001693722),(1389,1067476821644869837),(1390,586852495695023035213202129090),(1391,116010826260627),(1392,9187550532427432263849),(1393,1121529913046130869),(1394,1121502422369616022),(1395,15772475614),(1396,1396163716999209010),(1397,71939646596776410226426050),(1398,1139547611231781084),(1399,73450766905731361239654557),(1400,1026919682966642856),(1401,40686628061198),(1402,1058469622188753101),(1403,128108541313191),(1404,76171514204267911373545639),(1405,1558296054712582203),(1406,1094503917571096746),(1407,103372086837060417840930838),(1408,247615514129579596624534192134),(1409,136351119712302),(1410,139104933011692),(1411,1013432526269063352),(1412,43985162944529),(1413,85217520435217),(1414,1288079524898250777),(1415,73450951463264434129682626),(1416,1013431976244936864),(1417,76473561160204537420161218),(1418,1288079527045947421),(1419,15973753051),(1420,19193348113),(1421,101167352135815),(1422,1121530462130938039),(1423,133605831123122),(1424,284756435538809090376894529542),(1425,13097485548602093813766),(1426,12953321529),(1427,1121523315305357481),(1428,29058318350),(1429,139104933011676),(1430,41210997066852412905024768521708699798),(1431,43985431379985),(1432,139102986576077),(1433,62127373238289),(1434,139104060448973),(1435,1288079527045734425),(1436,1558304301117038618),(1437,12953452601),(1438,9335065933273747882189),(1439,86447346507247450219020379),(1440,579424553117143850369313489030),(1441,1562797455048327190),(1442,616567590331070159102563336349),(1443,1292583676697788442),(1444,299616249482075197641676996622),(1445,170158963913317241869693041469126936248326),(1446,9298253517067185127626),(1447,999917878962077719),(1448,123708011577489),(1449,157234122432526),(1450,1932092624492707862),(1451,13429788193594314203180),(1452,837755298705260571),(1453,544983389170769934),(1454,1540279456911474713),(1455,34760602292582301121052759),(1456,1013431976244961424),(1457,157234122432529),(1458,6937411095498614461354096472932374),(1459,1558314196654506013),(1460,13651432872345567387730),(1461,3039579),(1462,139103992914013),(1463,16644882534),(1464,13355960682703672369226),(1465,73148203422957272563351750),(1466,134702725243034),(1467,12483272762),(1468,1121529913046163637),(1469,481935743770640398),(1470,1139544311555612853),(1471,1139547059932258483),(1472,15973703895),(1473,4929197529088858709148429392117954),(1474,9187478466036227449016),(1475,120409073991837),(1476,1071983720075436198),(1477,9335147005764091469994),(1478,1396214294534086678),(1479,102816082534539),(1480,129205166907531),(1481,73148203431966121018425546),(1482,8929282601297611768013),(1483,828762947153215635),(1484,599230082514666463382942072978),(1485,14161502355),(1486,8633918497494803005611),(1487,76171108344370894690926779),(1488,73753441181594520896553131),(1489,129205167038618),(1490,8929224050653896777929),(1491,73148535482366097423524041),(1492,1666447868389384242),(1493,1292601818639646749),(1494,599233709365912283561411625098),(1495,599233709365916789913845137612),(1496,1094477526137757862),(1497,136902151168176),(1498,71939646596776408078729384),(1499,71939646596776410427867330),(1500,9187505488733100589209),(1501,139103993299117),(1502,1121523865061171353),(1503,139102986543277),(1504,1139547610493149365),(1505,487304290122605574901487301315249060757570),(1506,139104932823221),(1507,139103993299149),(1508,1089973926376145066),(1509,73148830697834615089316020),(1510,1090000867967975594),(1511,129208120254683),(1512,842273746773524627),(1513,76473229087281614337671362),(1514,1121523315305275561),(1515,73148314103421714820661446),(1516,626465670147101021396379697296),(1517,129205167079597),(1518,1094503914618151085),(1519,698116772289273870),(1520,626472924476854024459007885506),(1521,157233853972505),(1522,1067475172176052429),(1523,626472924476817990714052501698),(1524,73450729886136926427553966),(1525,1139547061408858292),(1526,1121529911972421813),(1527,282282369181081190045405478946),(1528,9335174031210347692209),(1529,71939757254709658328088714),(1530,13208386729564038815814),(1531,1139547610359202005),(1532,139104597401773),(1533,76473745596115677668245698),(1534,133605831155925),(1535,1008927827197239452),(1536,19194404878),(1537,157236001693710),(1538,106115221397649),(1539,136902151168160),(1540,1026942225639629000),(1541,252231818252861465),(1542,616567590404861637347895853268),(1543,1288079527045980215),(1544,626472622245376600054529712281),(1545,15034171482),(1546,414381199000289294),(1547,12766200861174098788411),(1548,3039575),(1549,1666466560019677234),(1550,1121523315305160857),(1551,130307833110700),(1552,12618090910408166268950),(1553,12618090910408166268998),(1554,8965991420965225054342),(1555,1562796904956870678),(1556,129205167055002),(1557,616567287988934789903635005634),(1558,4929197530902468817515855537144012),(1559,1139547609419415733),(1560,1139547610560561369),(1561,2332704912893443004169322554957849),(1562,508965587872096273),(1563,1094503917571219669),(1564,76473745596118427588305090),(1565,626472923923402159352547131552),(1566,1139544861915709645),(1567,999920078253801619),(1568,4243161012903637884945),(1569,252231819058159630),(1570,139104530170037),(1571,139104530301109),(1572,1630361895557619754),(1573,133603213615274),(1574,8670987650769452613770),(1575,106115020095641),(1576,106114483224721),(1577,133603213394067),(1578,139102986313901),(1579,1040428282691272873),(1580,12550750355),(1581,1360149213027319825),(1582,157236269916174),(1583,9335174031210079281335),(1584,54407565547911714012545164),(1585,1103514961828012178),(1586,58639691477378641496760458),(1587,873796744135131270),(1588,252231818252861462),(1589,8486502191235264069775),(1590,8486502191235264069766),(1591,1094498968963571890),(1592,1040432681274695830),(1593,71939498851661743459262606),(1594,136349106446417),(1595,8634085135073625366571),(1596,7121240445254987153552),(1597,25577393810344079191474197003519500690074068238353),(1598,76473745663671872041681052),(1599,9335151502766045298844),(1600,13651540937845836177511),(1601,837748699420827695),(1602,111829918476942290041921591),(1603,15369437304),(1604,35063091929836597465554958),(1605,11437499272096421175334),(1606,1049460773398061206),(1607,76473708752175372957081754),(1608,8523413698179507732623),(1609,414381199000289302),(1610,84628054252211733247762440),(1611,1008885488952279121),(1612,589330491504476598004994293930),(1613,864790096045736000),(1614,62127104802833),(1615,6862837375893399617562),(1616,1071985917487882413),(1617,138552827322454),(1618,1504258906229702670),(1619,138555176984791),(1620,8781690634858845749382),(1621,8966189605742276296870),(1622,1035945574924869696),(1623,1121523314097250473),(1624,8966189605742343676070),(1625,134156727574675),(1626,1540279456911474743),(1627,8781704123665549222057),(1628,1071983720074371111),(1629,995413179554291858),(1630,8634076146023963771018),(1631,9335151482422194176171),(1632,139104597393580),(1633,139104597393579),(1634,130307833036971),(1635,9335124487216131694765),(1636,1139539913509036205),(1637,15772401839),(1638,102816753819818),(1639,73450914538226897512505494),(1640,9003105614084372316335),(1641,136123913954110099019494177768791812939782),(1642,1504261105521393678),(1643,8302034744997255028884),(1644,616567892008974101967443230872),(1645,968374537145409671),(1646,9187505475537685807239),(1647,8670987648018593210506),(1648,1058473471284658342),(1649,8929066406522781909138),(1650,8965991420965426520198),(1651,869297544769151130),(1652,247615514129579596624601300998),(1653,9334921798841600958624),(1654,869297544567799968),(1655,8781708649256550097071),(1656,1135028616763613340),(1657,1121502421899878560),(1658,67103352950441142543122578),(1659,8412728724089973784721),(1660,8523269561548874842287),(1661,67404772608979124358602918),(1662,914332989407846546),(1663,76473745663674069454094493),(1664,9335115457474271305909),(1665,8744797145060078903469),(1666,134705611301043),(1667,65289410719586457463455889),(1668,136902151110825),(1669,9335151504965538218178),(1670,1878059874660343834),(1671,4908912643605202259445476209877192),(1672,136355079987368),(1673,13355929156955920621615),(1674,1094503917571219657),(1675,31133049948863736691679246),(1676,12886425658),(1677,16912957498),(1678,626471715551038917278556504230),(1679,1121502422369714342),(1680,9150404799260976144438),(1681,57493593705626474551430957115814404125),(1682,136355079921832),(1683,1121523865061171383),(1684,869295345141883040),(1685,134704335896755),(1686,13208337187767973240879),(1687,14295900304),(1688,626472622208456089759858983056),(1689,70428415494743934782554306),(1690,106115221545133),(1691,8929061902373466046630),(1692,69521204589670402100478086),(1693,136904298733721),(1694,9150454355355390812312),(1695,91277773661069779199713294),(1696,8560298174177856389209),(1697,7158178969947227742342),(1698,15503966383),(1699,136902150979737),(1700,75264672189038760520261792),(1701,564568668182809485254904529056),(1702,4624946526731039330177480918401192),(1703,19193520150),(1704,1089998668676251814),(1705,6789212565475876470904),(1706,136902150955161),(1707,102265051635847),(1708,136902151151776),(1709,1002761658176755697778466242579),(1710,108203104088588605979025455),(1711,106115154485424),(1712,71939831077705953421156518),(1713,616567892451844588970341572791),(1714,119860794843274),(1715,1071985919300157644),(1716,626472924476817994559859818664),(1717,130857656164570),(1718,599232499111769452597506064552),(1719,1135033558256771143),(1720,101167351849095),(1721,9187577528183787217063),(1722,133605830647955),(1723,9187577528183787217046),(1724,10035389090458142646279),(1725,76171514204269011489185942),(1726,846824135148410040490903928854),(1727,121510666264714),(1728,127008694296751),(1729,981870491076845706),(1730,8265136729060617158800),(1731,12550594707),(1732,1053945129424298158),(1733,139104060448987),(1734,968375087236792473),(1735,130304678707373),(1736,123708011643025),(1737,463045494264190460142392926347),(1738,124806650757288),(1739,12550815787),(1740,8412557571359201657000),(1741,1026919682631073959),(1742,8412526040113757872262),(1743,1135041812513841332),(1744,1089950282312196177),(1745,869295894897713319),(1746,7121285486199667286183),(1747,2332722233172369314840953806209030),(1748,106115221545129),(1749,136902151102633),(1750,128658095980719),(1751,981896331747737756),(1752,1058452577610760367),(1753,1135036311264428207),(1754,3166841946425577600608726120151796729356886022),(1755,15089733908563463725062),(1756,8191345281055143190685),(1757,1010189298486272970121208676377),(1758,1400667318371532822),(1759,68915893003520062491336849),(1760,1094477526137757831),(1761,68915671629080378624761991),(1762,1094498966681591986),(1763,9335169527059689398427),(1764,68916963067816319242567830),(1765,9335169523209788121261),(1766,103367622207080622914215958),(1767,8154424767462272884882),(1768,76472860120873839417770122),(1769,9335169527061232910508),(1770,76473708779200820555489452),(1771,139104530211029),(1772,1139547609755197624),(1773,136903225057464),(1774,75263934283242612441890950),(1775,9187491977930661314694),(1776,9298262511619103187123),(1777,842274297670353043),(1778,1058470170803429546),(1779,1053944574902657067),(1780,9335065933273680724170),(1781,1040432681274720431),(1782,69823878640316744065187990),(1783,5132066197314019215469570044534936),(1784,9298280542513306992820),(1785,9298280542513239957673),(1786,1013416030842986649),(1787,11437499272096421175318),(1788,9187500971938058436776),(1789,1121521114201645228),(1790,616567892008974100318041473176),(1791,810742502202212376),(1792,14631305306),(1793,102816082665619),(1794,1026919682631098536),(1795,34759975017706603029930001),(1796,119857236893723),(1797,1288149350664855566),(1798,3039519),(1799,1139547611231748280),(1800,963872585039691799),(1801,117659959230487),(1802,100953939833753197487767566),(1803,3948013091778749390865),(1804,3800277003555106373646),(1805,3800277003555106373649),(1806,569508638730345755353794609199),(1807,58337496888945382551404692),(1808,9150620988537844391975),(1809,1094502817254269129),(1810,1094495120404390089),(1811,183623408468015),(1812,1504258906229653551),(1813,1396163716999208998),(1814,1288061932712206361),(1815,1139544311555645621),(1816,616563056637872157412197679264),(1817,26391433494550),(1818,1022435325195247754),(1819,564568062428469947000065065046),(1820,16711983320),(1821,100953940049925980071526414),(1822,106114617442449),(1823,123708011569297),(1824,71937986182620551457398957),(1825,1099011913835569335),(1826,579423643544551076710152790058),(1827,9150688561780017922200),(1828,1932094271880814609),(1829,1067455928105058472),(1830,1666447868389384290),(1831,10330856755609085313032),(1832,963872585308356635),(1833,8966135553199758000274),(1834,616563056637872157411526312093),(1835,123708011643037),(1836,173174826385422),(1837,2213875024314650247182),(1838,1139547609419489461),(1839,1121529912375124149),(1840,7896075756693806645334),(1841,128108608602279),(1842,14362869846),(1843,117657408552975),(1844,8965991420965426380934),(1845,123708011618457),(1846,16644751446),(1847,139102986379445),(1848,4125806661722910743014263376384913609589063714),(1849,123159664533590),(1850,15034138710),(1851,1932076679426187289),(1852,9335174031210683621558),(1853,11437850617188719050774),(1854,117659421818895),(1855,896345062188278992540824723503),(1856,9335151504965135564994),(1857,136902151110809),(1858,166029410254886),(1859,1121530462734917785),(1860,76473745605103084304244904),(1861,117661167575191),(1862,963849490866233359),(1863,1121523314298642585),(1864,157236270161967),(1865,82209907541635740163252238),(1866,8929093428670369226921),(1867,6125886919503658430242193880244238),(1868,76472970819354333076275345),(1869,344407132515148118647215148768832901570774),(1870,42041886285924494749347634911504982230),(1871,1071984270166507591),(1872,8412557571358463312011),(1873,130304678666394),(1874,216198623187353617),(1875,616563055457122896962255184044),(1876,391843957598208026),(1877,111834825765780588316999730),(1878,2821383229231624095068073228783882568337998016),(1879,106115221495975),(1880,157233854144537),(1881,1425423),(1882,995398333932773533),(1883,9335115473419337425074),(1884,9298262516566905512115),(1885,75264635291046463315312792),(1886,55011732994507992415272974),(1887,157236001628185),(1888,76473745663672971553325268),(1889,68916815309192502525001883),(1890,589329584920792334981152489639),(1891,10470006812),(1892,599233708074473546525510582444),(1893,1089950282311655439),(1894,9298212957725321977899),(1895,1572961),(1896,8929264569304701395113),(1897,1139536614840287388),(1898,183623811121199),(1899,68915893003520612515602577),(1900,123154966773841),(1901,119857237327899),(1902,68916815340722098231640220),(1903,8412557569709867106472),(1904,1026923531458674856),(1905,216198623455821838),(1906,86445317270822096967524369),(1907,35063092001903540909523014),(1908,183632468197390),(1909,981902378725490711),(1910,8966158054153451397289),(1911,1067478468093370536),(1912,139104597393585),(1913,119857237680263),(1914,9335079442970366541992),(1915,1139547609419653304),(1916,139101979648157),(1917,9150639005139001606187),(1918,76473745663672971553079447),(1919,1040455773703315625),(1920,8781690634858845487143),(1921,76473265962757012648845490),(1922,7017998479299053705291418459914246),(1923,810742502202245148),(1924,626471110940523609084204081326),(1925,9003105606937009922230),(1926,75264229480686291741327529),(1927,1121529913448792245),(1928,1139544311421345965),(1929,76471679376112044857458838),(1930,1414180314800414770),(1931,58033752512761016609144861),(1932,157236270063645),(1933,1067450430144184464),(1934,981886977240703003),(1935,981886983817609243),(1936,1090000315997306989),(1937,9187347844052901281936),(1938,1288149350664855574),(1939,26391433527322),(1940,963853890657984601),(1941,123708011520153),(1942,869295345544577168),(1943,131407344877615),(1944,1053939631262097546),(1945,106115154485408),(1946,16644784218),(1947,9335147001915733975254),(1948,2821383229397960151083505549172044635391582364),(1949,1288077326143430681),(1950,136902151168049),(1951,1914086472320417806),(1952,134156727894211),(1953,70729023284802011896602667),(1954,73148720008353628869181578),(1955,73450287164278605830381714),(1956,86446239720617425618026543),(1957,1292565532004139034),(1958,68917073752772812429467741),(1959,4908907691845118918412569979551953),(1960,40213771819023458915160359232547225760),(1961,564568668182777957857818312857),(1962,76171514204247570341306537),(1963,76473708765685622150430897),(1964,12322934004626560786446),(1965,8633913981798332457018),(1966,15772401710),(1967,1040432681274704047),(1968,76170813101849437205921880),(1969,122057670385831),(1970,68010268689593998790246544),(1971,1035907085977919535),(1972,9298172429179449999376),(1973,579421830598674128472371339281),(1974,8966117539901095993546),(1975,1414199006430904349),(1976,216198623455821841),(1977,9298212975319656300668),(1978,10552672619533012271118),(1979,9335151513212546351272),(1980,4827778044664508610275629688283308),(1981,106115154436265),(1982,136349106503695),(1983,10552551026193377534064),(1984,626466576952146197360676577474),(1985,9335106467319795687581),(1986,123615100178951894835863575),(1987,7896048732895475589254),(1988,6899911046516069245103),(1989,8412557569709665771688),(1990,564558995484840857727682338988),(1991,571997214079769719010428903599),(1992,83570400616471),(1994,76473708666593784085536918),(1995,1094477526070419595),(1996,569519521608692809984382664898),(1997,589328374371474593181169139854),(1998,8117553783565471350924),(2000,1094498968694874259),(2001,122060287959235),(2002,73148756843296081651089613),(2003,544751651665454052805908234380),(2004,1121520017173307587),(2005,71939757254718454488187036),(2006,41377150551479012773752150068397547671),(2007,116561924391024),(2008,133603750527158),(2010,104581381609640741120475162),(2011,999917878961627271),(2013,67103352950425747367018579),(2014,1558296054712647739),(2016,414381199000559638),(2022,102266997989527),(2023,1572989),(2024,1139547059999277250),(2026,616563056637872157411526582429),(2027,8781708636061806469280),(2028,16913006716),(2029,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3916476892d1c89 0xb0c630819d03ea 0x314c1a4821b00c6 0x35546728e690696) (w 0x86c7224c538f42 0x31860bd819d0696 0x33741278bdf0695 0x25c630836b06d2)) (q (w 0x7d428088e711d6 0x123c473c7a118a6 0x2d146098b451a36 0x14c40388351138a) (w 0x123e7e78fd886a3 0xdac2ff842f1481 0x38e424781a10d06 0x346c5bc8539096e))) (q (q (w 0x1d4c4e280710a62 0x5ec1b54bdf86a2 0x36ac217864a98a7 0xe3c24788e71482) (w 0x346c5bc8bdf0a5a 0x1d4c4a5853100e2 0xd464f889c506a2 0x14b61a885391995)) (q (w 0x192e20483ff1371 0x251a473c4691f31 0x11cc721494b8bb2 0x1c468d49b988d2) (w 0x178c68283469483 0x35341f58257049e 0x2e441b58e55159e 0x14b424781a11496)))) (q (q (q (w 0x148429c83511482 0x38e42988b450a4a 0x218a1a8c9c5096e 0x2a1a290c90f03be) (w 0x29e46fe435186a2 0x1496234847317da 0x220a296c3051885 0x21ac75685318d22)) (q (w 0x290643c84910a72 0x1e82567c68d10fd 0x2b3c4414b459e92 0x1db45a282cd159f) (w 0x136c3a386d71482 0x16f443e843307b6 0x148c29c88730a02 0x12444be85270a3e))) (q (q (w 0x14c443542cd90f2 0x16f60388d188a63 0x37e2520c071159d 0x28344d58a7717f2) (w 0xb342de8a410c6a 0x21e41a8897d0922 0xb360388a6f00e2 0x353a356cd150d59)) (q (w 0x25c5bd49899312 0x2f7e34b862c968b 0x15fc6a286ad0725 0x2c3c22485390a46) (w 0x1ab61a8856b0afa 0x2622630cf190ff5 0x3bcc0dd4ce581e6 0x187c1a38349046e))))) (q (q (q (q (w 0x3bc469e4d0588a6 0x3f441a84d559982 0x37f65288a589bf3 0x42430f8ef30691) (w 0x186c2d64e459aaa 0x15740f98ef1078e 0x69c1d28f2b06d6 0x2e0c24c84531c8a)) (q (w 0x28e41c483a31a8a 0x2f7a722c983070e 0x14d2682cd551a0a 0x69c795899b1d86) (w 0x1d4c71785ff1a0a 0xe1c5ff8a391c8a 0xb3434189831bf2 0x2e2a682c3510542))) (q (q (w 0x1e8a2ecc5d90b9e 0x3cd25c5c863193a 0x10cc647813f182a 0x25c34185d917be) (w 0x178a647cccb0f42 0xa8c78d82351b5e 0x323c0d38f2b06d6 0x14044be84910eda)) (q (w 0x34142ec8ccb1306 0xd4416682a10d06 0x114c30f81b88bb3 0xfa42ec89ce991f) (w 0x17721f4c89d06a2 0x112429783ff0812 0xb0c14b87948893 0x260c11c83471556)))) (q (q (q (w 0x38bc2ea88348bb3 0x37e625b8eac9a0b 0x1eba722c20d17e1 0x1fdc47588ed186a) (w 0x11b42924e6991aa 0x18d4166852598fe 0x3ab61a883e91bf2 0x18d4761c8e718fd)) (q (w 0x3c665ff835107d2 0x3c626b4cd951ad1 0x37e475684bf1e72 0x37e61a883e90c6a) (w 0x149629c86350a49 0x8bc58282571555 0xcac00e8a791dba 0x14e47698525097e))) (q (q (w 0x18d41668df90d02 0xd32292c35107d2 0x2c1408485d51de6 0x114c3108c3b1f5a) (w 0x197c69983c7191a 0x18d416684b712fa 0x1494506857b0d5a 0x3b0a1a6c35107d2)) (q (w 0x1ab431a834d17fe 0xd361a883e90a4a 0x2922310c53918f9 0x14e45ff862108da) (w 0x18d429286ad069a 0x32321a6c35107d2 0x14e44be8ef30212 0x1e4477981088a4b)))))) (q (q (q (q (q (w 0x2ffc63f8a4908d2 0x3bbc1a58c590a4a 0x197c53c83290662 0x260c20484b11356) (w 0x18d4166834d0cf2 0x60a1a6c35107d2 0x4ac09681bd02ae 0x72095cc8d074a)) (q (w 0xb2c09586811556 0x1d4c12c89bb148e 0x33fc6608ef1198a 0x260c258865f0b6e) (w 0x33346ca412b8c6a 0x4ac50685ed0baa 0x14ac2938cff14ee 0x4ae4c185290c6a))) (q (q (w 0x3bbc7788c530695 0x29dc09583291eee 0x2c144c1852919fe 0xb341f48635069a) (w 0x1c4298412b86a2 0x251c4e48ad48307 0x16044be84910a66 0x136a165cfa11552)) (q (w 0x3302166c3db0dce 0x186c5d88103147e 0xe8c5c185a10932 0x15ec3a9897d0922) (w 0x26e41a885230596 0xd360c1812b0d06 0xe8e7d08f470a65 0x25b41f4cf970a65)))) (q (q (q (w 0xd3423c81f10a4b 0x1492298c12b0306 0x11e429885ff19b6 0x60c1a68683058e) (w 0x167c63645258256 0x114c07e8fa11682 0x1494004800f0936 0x3f60958683069a)) (q (w 0x58a1a6c2c71659 0xfa4612834d020a 0x10240f88c111a02 0xd364dc85390a5e) (w 0x3f41a687530745 0x3f6095818306a2 0x90451f801d0749 0xfa466d8dc10726))) (q (q (w 0x149c55889471306 0xb1c4dc80fd0a56 0x3f609583510306 0xd44165894b1359) (w 0xd36095818301fa 0xe408383e90389 0x293201cc49b09ae 0xc5c6c683210016)) (q (w 0xe3c32580390206 0xd345ff857d0a5e 0xd445ee89b9058e 0xe6095818301fa) (w 0xac01880b50511 0x86c3d08a5d051e 0x5ec0bf81071b82 0x14cc5588947027e))))) (q (q (q (q (w 0x60c5ee80391996 0x2932015c12b01fa 0x38dc71a8a5d03d2 0x192c2f08d01047a) (w 0x15f4297840907fe 0x26e423c8ed30892 0x1a041a8812b17ba 0x341419c40398a72)) (q (w 0x370452e8ccf03d2 0x359c5588947020e 0xac34080390a56 0x4ac1a880fd0306) (w 0x167c71a84cc8057 0x273c16584910ea6 0xb1c1a386831986 0x29044c1812b07d2))) (q (q (w 0x135c24b40b586a2 0x2f4418e87530b46 0x323c3af81051f42 0xb1c63f8bff0372) (w 0x3ad445040fd9372 0xac05a853901fa 0x4ac52082c706a2 0x1a0c5738f08816b)) (q (w 0x3f616383470472 0x2ac47998107149d 0x3f401c8eb515de 0xd1c05a8bdd0472) (w 0xd440158a41058e 0xfa40df402b8256 0x390c2298c5f03e2 0x122417f40398c6a)))) (q (q (q (w 0x1d4c5ee8dfb1356 0x317c1638e430072 0x102458240398c6a 0x21e42de8b1d0962) (w 0x4ac01586350072 0x2222015c07106a2 0x296201cc8bd0d22 0x14205ac4b90aa2)) (q (w 0x2d429784d70262 0xe141c08fa3136e 0x1a3c45440b58706 0x22f401c80b50a72) (w 0x38bc54186230c6a 0xdf41bd886f0b2a 0x343a015c0710056 0xe60158ac711ce))) (q (q (w 0xc0c66d81050375 0x2240458a9c80e3 0xf6c3c584170836 0x1a4c48f40898736) (w 0x2d607a89908117 0x1e82095ca450071 0xca432141319f36 0x60e1be8f4082ff)) (q (w 0x1cec0e2c6d71d7d 0x7c61cd890c83d3 0x1212144ce1d10a1 0xe6c242428f931e) (w 0xcc01383d08597 0x232c226885e804f 0x59e0b38a28862f 0x155a018c03103f1))))))) (q (q (q (q (q (q (w 0x1d7438341f9948a 0x152c33143218736 0xcbc194878c8673 0xd461478194869b) (w 0xe8e0c8893316b1 0x232a1d2c4b70925 0x2eaa1f4c8571c32 0x20ca224cb15087a)) (q (w 0xca4229c78f0d0e 0x10f444f4489865e 0x1a1c46e87ff119a 0x133624483668937) (w 0x135e1b383291791 0x2332292c1cd1791 0x23743ff88630892 0x260c1a644498d0e))) (q (q (w 0x393427f453186ce 0x17342e483d30cd6 0x13322bec769140e 0x133626b822f0a62) (w 0x24446d0808f1591 0x14c63dc88cf123e 0x342426b83291f15 0x8bc40a459586ce)) (q (w 0xd9c68484d70652 0x16860478f588b3f 0x1ef428a8b3d1529 0x10cc21e85a10f5a) (w 0xe6c2418485093a 0x263434386810352 0x168e369896f0da2 0x3e2a2cac8f70b29)))) (q (q (q (w 0x342426b83291306 0x2a143de45bd86ce 0x1a1c2cf85950b46 0x384c2fe85310bf6) (w 0x13342de81a9034e 0x127c3ad8bc28b2b 0x276c368841b083a 0x158c1cd819513b2)) (q (w 0x1edc466890f011e 0x22cc47e89170fbe 0x17f42fd85310b2a 0x384c0d4864d099a) (w 0x2cec22644cd834e 0x1cb404484450186 0x26344b789a7090a 0x1b4c20d841d093e))) (q (q (w 0x6544ec89db0da2 0x2334487808f0736 0x218c48b87df0f6e 0x384c41288b311fa) (w 0x16843de40898c1e 0x121421986230c6a 0x1b44369898d12de 0x3d92061c39b0d0e)) (q (w 0x18d43118cb314ea 0x2452222c7770d02 0x1ef44698a850186 0x17ec0448687088a) (w 0x384c0d487770bfa 0x2bf2044c4cd034e 0x24741e98d6f0472 0x51c61a8b331612))))) (q (q (q (q (w 0x1ef446988e30846 0x2372061c923100a 0x1a1c3ff87b71ed6 0x2cac6d980c30b2b) (w 0x22434185370a8e 0x2260d481a1099a 0x14dc2a58e5f1db9 0x354c1a340c38342)) (q (w 0x1a0c3bb826d16f2 0xd8c32689ef0186 0x3b7a061c2970526 0x133614b82931aa6) (w 0x11263438449123d 0x19842638d450b7d 0x2241b182970cc6 0xd1c13686828b43))) (q (q (w 0x27bc26685a105be 0x133604483630c9a 0x168611c8daf1bc9 0x2a945e282391ee5) (w 0x38e419c8edd0892 0x133429b85470a96 0xd8c14982970186 0x2260d481a10112)) (q (w 0x112618480410241 0x2e92266c6d71509 0x8944b845a38a2a 0x33e43d0461b87b6) (w 0x31c2310c281051a 0xc8c65784c71d16 0x15c42d8464397aa 0x2e403e81ae8c97)))) (q (q (q (w 0x19ae64685be80fb 0x234356ca6b0329 0x1c007810a8e0f 0x1f603e80ba8e5b) (w 0xc0205dc0091039 0x126433283c115ee 0xcb419383e28ebb 0x1e4655c83e28ebf)) (q (w 0x137a023c04707c5 0x16d4133481d99d2 0x15640be8136913f 0x23de2028bcc826f) (w 0x24362fd8239143d 0x11c416e813301cd 0xd240318189030e 0x4ce0ab800f0696))) (q (q (w 0x1a042f684e51941 0xb7652b8bcc830f 0xd3e16280cf069d 0x11c616283451759) (w 0x2b6a272cb6b09c1 0x266456b44d389a6 0x2f9c4d5494b994a 0x2cd4087496d9dfa)) (q (w 0x16824b8c5370d02 0x168629b8cdf171e 0x12124c7c28f032d 0x1a9c4c682f31972) (w 0x25c09849b78d02 0x2f8a098c681010e 0x51475449b98e7e 0x32b250fc2b71393)))))) (q (q (q (q (q (w 0x28a634083950b4e 0x12142b08ae11959 0x1b44503898d0c26 0x29e431786810d9e) (w 0x223429c888b087a 0x20da51fc88f0a6e 0x149c54287a719ee 0x226c51f8b370fde)) (q (w 0x224c53c863f0c6a 0x3d429b888d1112 0x123c44785391116 0x15842e38896906f) (w 0x1ea45478ce90bce 0xe741cb8aed0c6a 0x120c219889b195a 0x1da44c684811842))) (q (q (w 0x203444886cf0da2 0x14dc44685391116 0x17ac4b84a3f911e 0x2edc44a8563112e) (w 0x18bc32b86130ac2 0x30843998a070cf6 0x28f4595889b087a 0x123c41b849d0a86)) (q (w 0x2224449868101ea 0x14dc44685391116 0x51c64e4837911e 0x25840d287ef0f4e) (w 0x17ac2ee83fd0abe 0x10f45058563112e 0x226c2b7897d0726 0x18bc31a85b30b76)))) (q (q (q (w 0x123c44a8cad17ee 0x307453c86651132 0x20dc3e584cb0666 0x2224449853f0d02) (w 0x14dc44685391116 0xe5476a4837911e 0x22546568ee692c3 0x291e71487a09483)) (q (w 0x138241bc8370541 0x30c42474a49887a 0x293644785430542 0x18bc2db843d1481) (w 0x19ec44b8bfb1136 0x326c2f685f11656 0x222c4448893178a 0x223c29b888d0a72))) (q (q (w 0x123c15085b3106e 0x225c05e8f169483 0x293e12b85ed04b2 0x78c4df881d09b9) (w 0x384c59b8c690d9e 0xc643e58853103b 0xc145278c9b0656 0xf3c3318147112a)) (q (w 0x19d43f783b30b6e 0x149c4be85470a8a 0x22244498a410a02 0x14e4445880d1122) (w 0x20dc4478537111a 0x123c1508899149a 0x43c1538a0a9483 0x18bc44d856f087a))))) (q (q (q (q (w 0x22546568679160a 0x1a044be85230b6e 0x14e444588891126 0x16cc4478537111a) (w 0x19f4150848f1482 0x2cda153c48f1482 0xc943c187cb0dae 0x27e431788530c26)) (q (w 0x196c61e47838cbe 0x15c43c18543147a 0x222c44488930c1e 0x28a42b08537111a) (w 0xa9c1ca85af03aa 0x1a044478539195a 0x26d424e8b428f07 0x226c31a89370cbe))) (q (q (w 0xa9c44585370f06 0x14e46568395091e 0x132c19a4783911e 0x189c32f82db05ea) (w 0x10cc21e889b0c6a 0xe5465685af0f06 0x223429c888b0d02 0xa9c41b888f0a6e)) (q (w 0x12744c84783891e 0x27e644785391116 0x26fc4da8b6d09b9 0x226c21e84850e66) (w 0x197c32086351936 0x14e4445878313f2 0x20dc4478537111a 0x1e0e3f7848f054e)))) (q (q (q (w 0x27e63e5832510a5 0x1e0c505c0f501f6 0xa8444785391116 0x12144e089b48f07) (w 0x226c2b8843d1452 0x14dc44685391116 0x2cda514c2a7111e 0x13043e580f5147e)) (q (w 0x199424e85430996 0x1fbc24787830542 0x14dc44685391116 0x326a3c1c2a7111e) (w 0x198451e86411df2 0x28fe44488930cca 0x2906293865b0cf5 0x326c5dd8a0b1451))) (q (q (w 0x290432f8bc50c6a 0x20dc29c888b147e 0x1e0c4478527054e 0x3bba153c48f0542) (w 0x19f433d834b16ea 0x21ac3f7848f0a4e 0xa9c09f8153028e 0x14dc449888d106e)) (q (w 0x139430b42a7911e 0xf6c595891f087a 0x245c15088dd119a 0x4fc15487951776) (w 0x14dc29c834b1c96 0x19ec31782a70d2a 0x149c33e898b1dde 0x340c48744e5911e)))))))) (q (q (q (q (q (q (q (w 0x32142b187a110c6 0x28744f985c71446 0x10f427087430e82 0x2cac48b891f07b6) (w 0x1e3c150887f1776 0x19f42f382a70d2a 0x3994293867b0c5e 0x54c447853909ca)) (q (w 0x223c29b88dd10fe 0x139627282a70d2a 0x158c48785b915d5 0x15c41c383db0ed6) (w 0x71c2f385f5122e 0x233448f843d116a 0x184c60c84848f07 0x2b842d78561072a))) (q (q (w 0x16be33282090d02 0x300c499813110fd 0xe6c242873b0dae 0x82407d85af121e) (w 0x16ec566866510c6 0x1e0c2f58a3d1f5e 0x2cac31f891f087a 0xa8446e88b5119a)) (q (w 0x19f433d862f09ca 0x1a5429b85390d02 0x223c293898b054e 0x19ec320892089cb) (w 0x1a44447852709ca 0x13ca272c2a70d2a 0x20744314691978a 0x209419583190fbe)))) (q (q (q (w 0x207618288cd11fa 0x2dec41bc08f0f6d 0x95c12c8917017a 0x243c40e878f0bda) (w 0x198c1d985b7079e 0x19d44be8a790cbe 0x14042a185470a8a 0x23fc29b88dd0a72)) (q (w 0x1e0c3c740bd916a 0xb2a1e7c5eb0be2 0x16bc368890f131a 0x2b3443180fb15b2) (w 0xef405c42cb8b76 0x169c04387b70786 0x1b5c2db81931632 0x13842b18747121e))) (q (q (w 0x245c2b883db0ed6 0x1e3c2f6825704b2 0xf3c7d78a3d0596 0x18fc31a891f087a) (w 0x2f433d862f0c82 0x14dc46e86810bce 0x14e446688b511fe 0x124192813a817b)) (q (w 0x1f7c43187b7034a 0x2cdc58a8b1901da 0x2eec48b40498322 0x138426e83db0a02) (w 0x694215855e8277 0x1f7c3db897d1f5e 0x23fc59b8b190092 0x177448b4049916a))))) (q (q (q (q (w 0x184c1e983db0ac2 0x9664df8a0709c2 0x2cdc02484cb0fbd 0x247c21e82590d9e) (w 0x966317863f0c6a 0x2334165c0bd0cf2 0x3b6c3ff82a111ba 0x14dc29c868109ca)) (q (w 0x248c1538695111e 0xa9e153868b0d2a 0x2d921e1c2670f41 0x1be437d896f0e72) (w 0x23c4e58a84879f 0x1ebc70b88ea89cb 0x24945b889128a8b 0x1a5444d45a79236))) (q (q (w 0x10f44b145af923e 0x10f446e468b9116 0x1a2c34a876b919a 0x1a2e767848f0cd2) (w 0x326a3c1cccd1791 0x2c5240ec78f0d2a 0x16ba413c147104e 0x223c247843d1bae)) (q (w 0x223633d848e90d7 0x226e15084c7111d 0x1a5444988890725 0x1a543f749139f5e) (w 0x1a543e547ef8ffe 0x390c66c49cb8fbe 0x16bc31a89ab17da 0x26fc26e84330d16)))) (q (q (q (w 0x123c7328a810d9e 0x272c70082a10a02 0x77c15b877c9417 0x28a628a8bae8efb) (w 0x1be031806f0819 0x12dc1538dad1d81 0x123c44782a10982 0x19ea51fc4d90b86)) (q (w 0xa8426089130a46 0x195c247888f1136 0xe0c25b85fd176e 0x226c15084c11226) (w 0x1a544874a41911e 0x10443c58cad149b 0xa8425b8e65093a 0x8aa208c3db111e))) (q (q (w 0xcf412480210182 0x164402b89550b9a 0x15242b1839b16be 0x24e44b788b3121e) (w 0x13845038737143a 0x10f42408733137e 0x2d7c44a405787b6 0x104402b86950c06)) (q (w 0x120439b896f1482 0x170c2b8825d093a 0x399451f85af087a 0x15e44782a1096e) (w 0x15a115ca4d1129 0x272c25b8e6501ea 0x15e44782a10996 0x399426580f51395)))))) (q (q (q (q (q (w 0x92644782a1096e 0x10f412481e90901 0x272c25b8e65093a 0x1e8444782a10996) (w 0x7143b841e980ae 0x3b042f385610b8e 0x39940f485af15da 0x148c26589cb096e)) (q (w 0x226c15084c11226 0xf6c26c848f111e 0x120202bc0570f42 0x13f4219813f0e6a) (w 0x3d433e840117ca 0x12dc732849d054e 0x244c29184cb1396 0x223c44d82a10982))) (q (q (w 0x15e24780571c02 0x3d720e2c5930ea5 0x2e547008ab3012e 0x245c2f58aed0b5e) (w 0x399424e82a70d2a 0x148c26589cb096e 0x226c15084c11226 0x7a602b848f111e)) (q (w 0x15c0f48bc7112d 0x226c26089130a46 0x15e247888f0542 0x67e293819f0ab1) (w 0x2cdc3e58f4d09b9 0x1cec39986d7137e 0x224c153843d1842 0x2d20f4c1471112)))) (q (q (q (w 0x2b142db89cb195a 0x15c44784790542 0x271c31a8d0b054e 0x1fbc0a381e90b5e) (w 0x15c24782a7033e 0x2224449888f0542 0x1204674841283d3 0xe741cb898d12de)) (q (w 0x65427286d10da6 0x1e9c2118249811e 0x2264406889103d2 0x30d45dd889683d3) (w 0x326c2ac819b0fde 0x8ac7478c1d12fa 0xa9c211808f1296 0x22644448893111e))) (q (q (w 0xc944d585af0656 0x214c02b80f50f96 0xa8424781e901f6 0x130c562897c864b) (w 0x3d43e583250f4e 0x15c24782a703d2 0x7a64448893111e 0x2b9c2b0858b0455)) (q (w 0x25420a8ec10c0e 0x33a423d88970b5e 0x2bec7de879f1a46 0x34644df875b12de) (w 0x282c36786d10da6 0x2b144e580f5166e 0x14044be851f0766 0x224c1508ecf0cd2))))) (q (q (q (q (w 0x226440688911112 0x51c0f4847909b2 0x15c447819f0fde 0x2232192c2a7091e) (w 0x155c19eccf70c7e 0x224c44483250542 0xa9c2478057111e 0x2eec195881c864b)) (q (w 0x6ac44b8cad183a 0x5ac0a38c35193a 0x11e444c82a1091e 0x15c2ac83250f4e) (w 0x1372208c88f054e 0x1c440a687490a1e 0x25bc20983d5151a 0x11ec1ce814d937e))) (q (q (w 0x65427286cf0da6 0x272c07a84a5093e 0x156420887ef0336 0x15c2478669054e) (w 0x2034448888f1d9e 0x226421181e9110e 0x104619287a7011e 0x327462e847b168d)) (q (w 0x140429387ef028e 0xc943d3808f0822 0x2264447848f03d2 0x1e84665889683d3) (w 0x64c30980970ac6 0x1d1c3a086d713e6 0xc960a382a709ba 0x17ec3058ee30f41)))) (q (q (q (w 0x178c08784150436 0x3c1444b83d3012a 0x26fc4b78b3909be 0x3b40c886cf0da6) (w 0x19d41928433092a 0xf040a3865f0c5e 0x16bc2b7822b072a 0xecc5d38b730fde)) (q (w 0x147c29185270056 0x123c153850112fa 0x2224449888f00ae 0x136444c880d1122) (w 0xc9615081e91cca 0xe5464e833d0f4d 0x2224449848f0926 0xa840f48e651132))) (q (q (w 0xa9c02b83250aae 0x6aa208c147111e 0x18fc64d8cf7183a 0x123c5dd888d0c82) (w 0x155c44488930542 0x223c15380570ab2 0x164e09689aa8a1f 0x32741ca8b7308fe)) (q (w 0x123c67b87a70356 0x136444c88891126 0x155c15081e91cca 0xa9c02b83250ab2) (w 0x182e0a3816b111e 0x143e26c850f1369 0x7bc2cc8067101d 0x214c24c83a90f42))))))) (q (q (q (q (q (q (w 0x64c5f180ed012e 0x143c3a386d70322 0x197c05981a51396 0x18fc6978bf70896) (w 0x51c20884330c16 0x7a4732848f02d6 0xc942ac85570542 0x2ce44782a700ae)) (q (w 0x2e9433e8adb1225 0x2cc3f78a9b1656 0x7a473283250aae 0x15c24782a709b2) (w 0x2ab2059c88f0542 0x33dc51d87a701da 0x10644448893088e 0xf4c27d80570aae))) (q (q (w 0x27e20d2c2a709fa 0x1b5c5428c0301ea 0x376c04784130e52 0xa8467b89130f4e) (w 0xf4c20c88891126 0x2cc4b1855707fa 0x223c24786691d9e 0x14640f4c057054e)) (q (w 0x13f444781a51cca 0x38043348ecf12c6 0x696153848f0166 0x123c216842b17f5) (w 0x222444983258542 0x15c153888f0aae 0xf1c56d8bfa8753 0x34bc22c89c715da)))) (q (q (q (w 0x224c15080d70752 0x223c2ab848f1112 0x29d21d4c057054e 0x13dc0f484118c7e) (w 0x399470082a10752 0x19a476780b312c6 0x69444782a7091e 0x6ac0ac880e83d3)) (q (w 0x306a1d4c103020e 0x36e468c867b056e 0x123c15384f70866 0x185c15b8d188857) (w 0x203c317891307ca 0x4b408086631bb6 0xea4429842b0356 0x1b3c1ca8a070932))) (q (q (w 0x33dc3d38b191612 0x3db421984470b5e 0x224c15084f7187e 0x155c20c8e011112) (w 0x3b3c05989630ab2 0xa9c02b848f0cd2 0x7a40d2813f111e 0x1c34067880e8203)) (q (w 0x40403684f5092a 0x2cc70081a503d2 0x3212059c057054e 0x164c24c410196d6) (w 0x4ec40e41a596e6 0xe5c1158ce9183a 0x694732839b073a 0xe544df896f0826))))) (q (q (q (q (w 0x317458486cf0da6 0x34bc3f78edb011e 0x130c0cd832b0f6e 0x209445a82a1091e) (w 0x2cc34a88ff11fa 0x15c2ac85570832 0x4ee700888f054e 0x1b4c23d849f0299)) (q (w 0x5ac54282490d9e 0x19a40d580f5011e 0x22cc4128ecf091e 0x15642ab841911fa) (w 0x380444782a700ae 0xe5c1ce813b1396 0xcf405986950f6e 0x23fc45a82a1091e))) (q (q (w 0x15c2ab80b30d2a 0x2cda0a6c88f054e 0x1fbc43580f5051e 0x155c247819f19ee) (w 0x67e44782a700ae 0x1edc0d2c0f509c9 0x23fc45a814d033e 0x155c20c80b30d2a)) (q (w 0x380444782a700ae 0x3e9a0a6c13b1396 0x2bb422d80cd01ae 0x12542188adb080e) (w 0x1564150848f12a6 0x1a540a688cd0276 0x223c2ab8d2f0166 0x1392066c057054e)))) (q (q (q (w 0x10643db80cd01da 0x223c15380570aae 0xc92066c0b30d2a 0x15c2ab88ff116a) (w 0x2dca09dc88f054e 0x34bc06683951656 0x123c0a688cd0276 0x155c05986950542)) (q (w 0x33644782a700ae 0x1cbc33d865900f5 0x33dc150848f020e 0x4b445a855711fe) (w 0x223c15380570ab2 0x4ee3208a7480f7 0x28ec1ca8b0b09f9 0x26cc03d8499029b))) (q (q (w 0x23fc67b87b70832 0x22d402b82a70aae 0x33444780b30d2a 0x4b40a6847e80f7) (w 0x156420c807b066a 0x155c47f8cf70f6e 0x1a5445a8057054e 0x223c066813b0166)) (q (w 0x2eba03dc48f0542 0x1ec5c983fd1776 0x4ec40e867b0c6a 0x155c24780cd0542) (w 0x1ee4478057054e 0x1ec09dcddb17b1 0x23fc67b848f0542 0x223c02b82a70aae)))))) (q (q (q (q (q (w 0x1ee0598695116a 0xa9c2ab83330275 0xa842478057111e 0x23fc67b8a330277) (w 0x223c02b82a70aae 0x1334394414d916a 0xf4c51d841301da 0x10ac431419f811e)) (q (w 0x1b3c24c8a07020e 0x2c2458c81c3072a 0x13f461f813f02b2 0x33420c814d033e) (w 0x155c47f8cf70f6e 0x1a5445a888f054e 0x29e431a85af0166 0xa84247805700f6))) (q (q (w 0x332c0ef87a0829b 0x8ac1cd83cf05e2 0x8244318ce101ee 0xf1c6ed8acd060a) (w 0xff47d78baf077a 0x272c0a68e651726 0x1ec53c86350276 0x23fc45a82a119ee)) (q (w 0x155c20c80b30d2a 0x33444782a700ae 0xa842478411091e 0x80203dc0cd111e) (w 0x188c3b2822b0ac2 0x1c5c1ce8635151e 0x10d467483d50b5e 0x137c48b84330d16)))) (q (q (q (w 0x26fc3ad8aa109ba 0x3b6c02486cf0da2 0xa8432680571cca 0x140447e88b3104a) (w 0x22d44be83b30a3e 0x3804059869511fe 0x1ec29387ef0a2a 0x1052024c48f111e)) (q (w 0xf5404a87110852 0x26fc4b784df1e0a 0x6ac36786d30146 0x3724076812d0322) (w 0x209476784330876 0x148c28088fd1166 0xe542d78e010766 0x147c5b983c10cca))) (q (q (w 0xac5d28c3b00ae 0xa9c47f804912fa 0x145476d82a1116a 0x1ec29380b30d2a) (w 0x43a066c48f111e 0x158c3d089170bf6 0x27cc62e8613012e 0x13743a387410dae)) (q (w 0x148c2808edb019a 0x16bc29387ef1c02 0x18bc5d3856f0456 0x2dcc1e0865f0cea) (w 0xa9c28f85150056 0x23fc45a888f12fa 0xa8402480b30d2a 0x126247807b00ae))))) (q (q (q (q (w 0x228a02bc3051709 0x343c22a407b9f46 0x185c5b584dc8167 0xd1c1a582a9027e) (w 0x43e28a802a819b 0x4b655081471371 0x14044b78ee90aad 0xf6c0c98b7b0da6)) (q (w 0x3c941d188728277 0x19046668662829b 0x147c33a87a882b3 0x15ac29c8537161e) (w 0x6ae2538b5c833f 0x9f20f4c4c70b7d 0x1992115c68118e6 0x130460642a1960e))) (q (q (w 0x28f2153c5390a6e 0xc963318543187a 0x19f409f850109b9 0x1382195cd8f0692) (w 0xd2409f832b0956 0x24745828fda8657 0xcac3a18a1d1892 0xb1c1a3821b04a6)) (q (w 0x754742432b8ac2 0x360c6248a5d108e 0xd1c293821b045e 0x14dc4d88d8f0cfa) (w 0x1d1c37882c70692 0x3122199c743143a 0x2874199891d1b2e 0xcce2b082c70e86)))) (q (q (q (w 0x1c9c0cb847d082d 0x1dc43b780970dae 0x86c1178c49109e 0xf6c1a4813f068e) (w 0x158429c88d3123a 0x7544ac8260866b 0x285452e80970516 0x22846c18917108e)) (q (w 0x86c1178b3909be 0xd1c28085470a4e 0x26c46c7867d160a 0x1a041958333066a) (w 0xb1c1a4813f0a6e 0x2c1479a42618ea6 0xb1c29b88e31b1e 0x9846ba8e528517))) (q (q (w 0x14dc16383490516 0xc7c02442618a72 0x33c17f8d8f17d6 0x6a4628428b8692) (w 0x201461a87bd0092 0x5541458923123a 0xc7c4d741558692 0x19f2145c049138a)) (q (w 0xa2c4d88d8f1ba2 0xd24130853702aa 0x151c603804882ab 0x363c145c67d17d6) (w 0x98429b815511c6 0x1245d98f3482ab 0xa2e29b828b04ae 0xa2a195cbb30091))))))))) (q (q (q (q (q (q (q (q (w 0x6844bf428b84c2 0xf6c2d343338a4e 0x1b3c3b4868d1fb6 0x4fc0c982f50b82) (w 0x95c75183671766 0x15c4340867d0bce 0xcf660388a0866b 0x2ecc58180970669)) (q (w 0xcf42a3867d04ae 0x247c04b8c88866b 0xcd442488cd0ffe 0x18bc19982a90a72) (w 0x1d4419e85470cf6 0x95c75183671de6 0xccc19e85470cfa 0x55413085370d02))) (q (q (w 0x2a8439841558516 0x98600680131162 0x19a40aac1550091 0x2f22145c1c7039a) (w 0x8e41be8aa50bb2 0x19ec3408bbb0b42 0xcf60d08f32866b 0x69c3ce8a990f7d)) (q (w 0x275429e43a98352 0x2f2412b8b04879f 0x234c194881515e2 0x2324346868711a2) (w 0xd2a1f2c20d0a2e 0xcb4028440795e2 0x3a623a80e88823 0x10a611782931555)))) (q (q (q (w 0x133a215c3291e1d 0x33046514447803a 0x2de42b58639039a 0x383c651444b8a2e) (w 0x11562dc8049065e 0x215c709899317c5 0xcc409f82a90fa2 0xd9c1a58347060a)) (q (w 0x234c31a8ef112be 0x115440a85170d0e 0x177c3f3447d8896 0x39e411a809f176a) (w 0x145c23e856b0bf2 0x1242258455102a 0x95c5828ca288fb 0x14d4701822f132e))) (q (q (w 0x115440a847d0bfa 0x145c46488a30896 0x115634688d08897 0x13c422b444b8896) (w 0xd243168b1f01ae 0xa5c024447d8586 0x124684845488ff 0x10a4024448f88fe)) (q (w 0x11f42478815099b 0x11f628b88a30d02 0xc613d803104f1 0x145c34088a30999) (w 0x133649d8516891f 0x133423f848f1029 0x11fe225847d0ea6 0x228c11c86811555))))) (q (q (q (q (w 0x145c23e847f0ea6 0x20e41f4447d8896 0x1241b481a31c26 0x11fe73e883d0b06) (w 0x1a4c02489d51189 0xa3473e83e91c26 0x160c41e847f0f56 0x384c0d38e7288ff)) (q (w 0xda45e4821b0d5a 0x3a3414683671596 0x145c225883d0f56 0x1ab223fc47f1196) (w 0x3644739448f812e 0x364168447f88fe 0x11fe23f8048899b 0x130c4be84c91589))) (q (q (w 0x112c10d878289c3 0x145c23f83e90d5a 0x20f43d5828d1d1a 0x1e0c1298bea87d3) (w 0x13d6198845489e3 0x77c27a8e131311 0x20f442b844b1196 0x1a54445847f060a)) (q (w 0xdac0d48e7289eb 0x1154197832915e2 0x1e0c4648e1307d2 0x1a54445847f09ea) (w 0x13c44d443e98a2e 0x13d41f48331064e 0x1a54445866908fe 0x2c143c143278a2e)))) (q (q (q (w 0x328a1f4c24f04ae 0xf941b44327864e 0x2314468859f0112 0x145c19386930d1a) (w 0x11fe024860f07cb 0x234c22a84450d05 0x233c23e81a90d0e 0x12423f83270a2e)) (q (w 0x2bc2222c693118a 0xdac1a3820d1b8a 0x1d4c2228e6106d2 0x232423f88cf0896) (w 0x11160248517064e 0xc9c222847d1995 0x35fa193c04907ca 0x190466043e589da))) (q (q (w 0x32cc65d4445839a 0x112e1a4867b0c4e 0x35d46e744558c7a 0x115a23ec3490c5a) (w 0x35e23484eb01ae 0x1e5a193c3271199 0x219442c8861087a 0x1e8c5b187ea88ff)) (q (w 0x320a27ac1a90342 0x143e13382691e86 0x2bc228bc68d10cd 0x14661b58369041a) (w 0x154c4be855107a1 0x164e0d488368a6b 0x25c3db8e3d1091 0x16660248593011e)))))) (q (q (q (q (q (w 0x21242b481e10b21 0x17e42fd86e1121e 0x10d46748fdb134e 0x105c26e8b3907e6) (w 0x1ccc4b78939137e 0x22cc24189c30e6e 0x31222cfc8fd104a 0x1b8434d8567044e)) (q (w 0x159c1138b228b43 0x269c1fd85c70b96 0x308421a843f0b42 0x212450e898d0902) (w 0x17f43a18741122e 0x103c48784df0bf2 0x3cd42cf839d0736 0x131c46689c50a2a))) (q (q (w 0x209445983b3096a 0x1274280859911fa 0x10fc2d089a687f7 0x26342408c21086a) (w 0x1d0448b8849143a 0x137c2fc85fd0e86 0xed41cd840f121e 0x23f441288b3073a)) (q (w 0x149c72a89c48b3f 0x16862ad88ff116a 0xfee2648f9107f5 0x271426580b50fbd) (w 0x23fc45a83fb12fa 0x131c4e245a7893a 0x23fc45a8515148a 0x132c7c8859e8b5f)))) (q (q (q (w 0x25f41c989c507e2 0x23fc45a83fb0b4e 0x3b6c46e849d0a02 0x12444e243fb8b5e) (w 0x167e47f88b5096e 0x16842cf83fb1199 0x1a042ae855b1622 0x137a1fdc8ed0832)) (q (w 0x140428a88dd1db6 0x171c1108b568b43 0x1c5c48b87731892 0x247c1fc856b153a) (w 0x15845a4843509be 0x14dc49e88dd1db6 0x263424085a10ab6 0x1b4448789bf0ed2))) (q (q (w 0xed41cd840f0d9e 0x276c0ca8395073a 0x23f441288b30ffe 0x1a144e284190b32) (w 0xfe649084a701ea 0xdac170820d0f1d 0x149c199867b06d2 0x26fc2d045a78092)) (q (w 0x6542af840f0d9e 0x3d425383f913b6 0x27142d389210b32 0x162c48743f98832) (w 0x120c0cf85690c9e 0x269c07c891f0dc2 0x3f6c6748435087a 0x2ce426e840f07e6))))) (q (q (q (q (w 0x26fc4c6875b0b42 0x15740c986cf0da2 0x237476d83b30992 0x22cc280851512fa) (w 0x23fc45a88fd104a 0x27142d389210b32 0xcb41b440f98832 0x3e4627897f0f1e)) (q (w 0x1244e283f90fbe 0x67e69d804881f3 0x14dc46e8edb0595 0x1ffc47f88b51876) (w 0x397c7eb878e8597 0x103c05a849d1496 0x247c4df84df07a6 0x2cdc24d882f0d9e))) (q (q (w 0x3b6c23c80490fbe 0x34ec3ff88dd0a12 0xb2c49180490a6e 0xfe620c859901f2) (w 0x247c1cd8b0f121d 0x102424d882f13b6 0x132c51e88dd0fbe 0x156c2ae85af093a)) (q (w 0x1ffc165892307f2 0x10642cc88ff116a 0xa9a165c0f908f2 0x171c48b8ac10ad6) (w 0x1b8426f85670cde 0x10d454e89a702a2 0x1da44c6890f0902 0xe6c207891f137e)))) (q (q (q (w 0x1b3c368839d076a 0x22cc0ca89db1566 0x11e42cc88fd104a 0x127407a853711ba) (w 0x22d451e83f1098e 0x12241b4415191fe 0x21fa153c0491012 0xaa438383470b6a)) (q (w 0x2bc454b82f11092 0xca424482810526 0xda41b58863060a 0x1b4452586a7180e) (w 0x22cc07a8a8502a2 0x248c2cc804911fa 0x22d472a82a70f6e 0xb2c20c85a711fe))) (q (q (w 0xcc41e7415181f2 0x395429b81510fbe 0x22d423c80f90596 0x3e620c804911fe) (w 0x14e42ad859f0ab9 0xa9e1b4804882a3 0xfec0a880f91199 0x313207cc8ed0832)) (q (w 0x8842f441518ad6 0x86c0a889170b8e 0x159c02980730d3e 0x243c370869b0ee6) (w 0x269c38b839d081e 0x276c4d28769123e 0x1b4c5a48435087e 0x3d45ad84a70d9e))))))) (q (q (q (q (q (q (w 0x233420e8b190836 0x14dc29c88dd1db6 0x1ffc47e88251166 0x145454688dc82a3) (w 0x12741dd84a90aae 0x271420c88fd104a 0x1f7c490868502a2 0x6840d487b7034e)) (q (w 0x23b42cc80f90092 0x155c25a84ae8443 0x3f6c05a8515119a 0xf741ef840f11ba) (w 0xb2e4e28419116a 0xa040538b3b024d 0x88416543cf8d5a 0x1cc0c986cf00ba))) (q (q (w 0x1ffc00180010286 0x1f7c490868502a2 0x6840d487b7034e 0x23b407c85990092) (w 0x7041828c948003 0x29c143828306ce 0x145427e42cb8502 0x3b8a1fcc13f1db6)) (q (w 0x18bc64042cb8596 0x3db453a84f7123e 0x245c1ed88dd0a2a 0x21242fe85fb121e) (w 0x209436389f30596 0x3d446683d311fa 0x1edc0d387df0ffe 0xfe40c986d10352)))) (q (q (q (w 0x396a165c1a107a6 0x3e3442443fb86aa 0x21fc1e78367086b 0x218c0e0824507f6) (w 0x2a2c182830b061a 0x22cc35082cb1402 0x1ffc47f88fd104a 0x1edc0d387df1242)) (q (w 0x1b3436183f30352 0x6841e983f90326 0x1e3c50d82fc8597 0x34d41b3829704de) (w 0x5cc43188490a02 0x294182830b1dc6 0x3bc0918125014e 0x1b0c36786cb01ba))) (q (q (w 0x25ea1e7c1930d9a 0x1aec0548075083a 0x20e424dc1930da6 0x48c182830d01c2) (w 0x3c401f8a011516 0x209445983cf0596 0x1f7c49087ff11fa 0xfcc0d487b7034e)) (q (w 0xfe40c986cd0d86 0x163a165c1a107a6 0x243c4248b2103c2 0xac2fc85fb123e) (w 0x13741ed840f1fb6 0x2334280851511ba 0x129c1dd864f0aae 0x26fc49c82cb093a))))) (q (q (q (q (w 0xfe40c986cf0da6 0x106447e882507a6 0x1a140a88683138a 0x1edc0d387df1242) (w 0x166402481a10352 0xb2e00088ed01f2 0xa0405480770935 0xc1418680e106ce)) (q (w 0xfc54581270246 0x1aec36886c701e2 0x21fa093c1930da6 0x9141fd8ee3086a) (w 0xd9c43181c10502 0x2094182830b061a 0x2a2c50088ff11fa 0x1b1c47e88251166))) (q (q (w 0x2a221ac1930da2 0x70450181710496 0xc3c1868115022e 0x38420e89a6822b) (w 0x23f445980a70252 0x38403a8170822f 0x172c4d385e9049a 0x22cc2fd8917083a)) (q (w 0x45c771424d91fa 0x10d408a824d1092 0x1a8434d87730836 0x155c24e83cf024e) (w 0x1da436386bb0b42 0x1b4436986cb137e 0x209445981930d9e 0x27143ff841911fa)))) (q (q (q (w 0x248434281510d06 0x6a43db81a70fbe 0x4562cc80490342 0x19ec27d877b0691) (w 0x3b6c3bf81178a2a 0xb2c08a4127827e 0x1a140a881270002 0x1edc0d387df1242)) (q (w 0x6844e285990352 0x6476804901f2 0x28640c6894710c5 0x24841a38aa50552) (w 0x13dc67e84fa822b 0x152451c88cc849b 0x23fc45a85f90bd6 0xc146d4878e8597))) (q (q (w 0x28e432a863d0be2 0x158c4668585123e 0x17f4487854915e6 0x245c6f385c71092) (w 0x18bc2f381150596 0x23fc45a867b0cfa 0x1e2436787691242 0x64c369896f0da2)) (q (w 0x16842ab849d0436 0x1b3c4df8419022b 0x69c3ef81270326 0xd4c5f742cb8342) (w 0xb4c19f821d0c1e 0xaa447e882510fe 0x140451c855685a7 0x23747798f050216)))))) (q (q (q (q (q (w 0xd2c5f4891f1a62 0x17ac0ec81e105a6 0x17ec2f188491e5a 0x17141808fdb01a2) (w 0x163c2c581d50ac2 0x23fc45a88fd104a 0x86c4e287ff0092 0x2122169c90f07a6)) (q (w 0xa040ea826f04ce 0x107420782d2861b 0xbf418080ed0ca2 0x106447e88251166) (w 0x24843ef87ff0f6e 0xd9c1f989c5024e 0xad443f42d38092 0xaa40f18221068e))) (q (q (w 0x3cc0c68c691402 0x23f441288b30616 0x64c36886c70ffe 0xb2c1f9821b024e) (w 0x1a140a886830002 0x1edc0d387df1242 0x3e44e281a10352 0x63647680490b32)) (q (w 0x145460b802b06e9 0x129c2ab88cd0a02 0xc6c500878f093a 0x22cc1698305062a) (w 0x26fc20c88fd104a 0x1b1c3ad82cb07e6 0x64c36787010da2 0x1a140a88683024e)))) (q (q (q (w 0x69c3ef89210b32 0x6a43db81a10ffe 0x63443180f911da 0x86c1a3887f121e) (w 0x88602489c50002 0x8840ea840f0b1d 0x23f441288b30ca2 0x1b443ad86c70ffe)) (q (w 0xb2c1f981270326 0x1a140a886830002 0x1edc0d387df1242 0x3e44e281a10352) (w 0x243c47680490b32 0x19f42a884988443 0x7de2fd85ed03ee 0x245c2e2840f0b21))) (q (q (w 0xc6c0ea878f03ee 0xbfc18188cd062a 0xb2c11080ed01ea 0x64c368875b0002) (w 0x1a140a88683024e 0x1f7c49089c50b32 0x6a43db81a1034e 0x218c07c88ed0092)) (q (w 0xd9a0fbc90f031a 0x2372110c2f5061a 0x31ac1ed877b14ea 0x86c48b85ff04ee) (w 0x17b44268bf8861f 0x280221ac375079f 0xc3c46680f5094e 0x1e3c21a830505ee))))) (q (q (q (q (w 0xb4c1b183150636 0x63443181f70442 0x23f441288b3121e 0x86c36984bd137e) (w 0x416583f307a6 0x1c0436886c70eb6 0x1a0c09381930d9e 0x27142cc868502a2)) (q (w 0x1ffc0d387df1242 0x1240d487b70342 0x29d20c6c0f911da 0x237428a84f70ef6) (w 0x21246f383db068e 0x6342fc85fd122e 0x54434182cb07a6 0x69c3ef89210d0a))) (q (q (w 0x6844e281a90f6e 0x23b402480f90b32 0x4520c6c0010436 0x26fc000818d00b6) (w 0x1a0c09381930d9e 0x24844e2868502a2 0x1edc0d085990832 0x3e40d387df0352)) (q (w 0x5ca000c04911da 0x1c5c08ac0e108c2 0x12044ed83f1076a 0x233424e8a3d01ea) (w 0x168436f8ad10aae 0x22d447e88b30cd2 0x1f7c1b0841911fe 0x1cc000864d034e)))) (q (q (q (w 0x26fc36581a90f6e 0x64c368898d0d9e 0x16640d087ff0286 0x49e476804901f2) (w 0x31ec02082030151 0xd641ad80e112f6 0x2094459817702e6 0x17f4424415191fa)) (q (w 0x2bd448b8549044e 0xed40a8850911ba 0x12044ed83f10866 0x233424e8a3d01ea) (w 0x23fc45a8ad10aae 0x1b3c02e86cb0832 0x1b444c686c700e6 0x64c369896f0d76))) (q (q (w 0x218a0c6c6810286 0x2a422682811766 0x542054c11b023a 0x233407a80a90836) (w 0xaa40de84eb0e1a 0xecc1a38c590696 0x23741ab8a4510fe 0x154426f817702e6)) (q (w 0x49c491818d0a02 0x1f7c47f88b50d02 0x1b2c0298001034e 0x1aec36886c7137e) (w 0x1b3c02e821b0da6 0x6a43db80730326 0x6843ff81430b32 0x14e476804901f2)))))))) (w 0x237208dcacb06cd 0x5de26f811d962e 0x50c0bb85090239 0x47602481a10ffe)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136346958823505),(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(14,123160269013145),(18,127242025229758921382625287),(19,8560262142083443318919),(21,133605495619799),(22,109413823348873),(24,71939572589096243238879400),(28,569519521608706322432867762370),(34,86446830160559465074343983),(35,40212879281571180919325734689263722610),(36,192),(40,106115221397657),(41,8818048123173425725451),(43,9187478466036227448889),(44,85837127731351193309552651),(46,126033247002113479417102347),(47,774704907479539853),(51,1071953480082833547),(55,8707854109071897878667),(56,532372856547274895651708911754),(61,122060287795286),(62,4543774792309250267780996622565512),(63,1135041812513890484),(65,76472675432724834878128272),(66,918831641232777354),(68,616562149537548460883164127393),(69,16241279073),(79,9187577560622870315190),(84,3033240300307515250524794601242322651605745676),(89,599232500440088166436014022856),(90,396364600662245401),(93,69521425950584441463292051),(94,626472924255443553222631071770),(97,616567590109565096335724896417),(98,127242468005662085500534803),(99,534854176828936409132123234440),(102,56523554482449760033398866),(107,121510397894811),(116,995394484165582994),(124,87968447201361),(126,76473524266713089318543543),(128,104878595014158172287361079),(134,117659959230615),(135,1139544311488815319),(138,85836869512945915763302412),(139,76473708689117831885185178),(141,869295895300391056),(142,856726446573510202102387392523),(147,76472748949449962601136139),(149,4665518777508067034019119249293506),(150,3948017612971032420377),(152,68916999808165584643080207),(153,990911227583766667),(155,4564091871487704361947860422541448),(157,68010268680527967609372686),(158,3948013103322346209294),(165,14351864159359312551942),(166,1288149352678916118),(167,139104530284725),(168,14263291741350291742715756249756053591464441616294339244310540),(170,42041582007685641164233282486101409916),(172,9335174016364055011498),(178,119859250954395),(179,999919526887243932),(190,121508115734677),(191,1121515068766822581),(193,16376553667),(195,9335110969819709972653),(199,1013430877135913114),(207,16711950489),(210,391857152744169489),(213,1540297598853333017),(219,29922832695026112912244742),(220,981887535050621074),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,131407344902371),(233,107214464712872),(244,9187528013879472496808),(248,1053968763756142663),(249,819750800968704134),(250,2064481),(252,564568668182827504051729006786),(255,76473745668175471400386712),(256,7302553858654636807934968194465862),(258,163354646046384696539016463816118745096239),(267,15436873830),(277,68916999835184433292689550),(278,10994736881380184383498),(285,1062978716488294539),(287,73450951463264431780536494),(288,1053937981860438154),(289,1053944578930204810),(291,71032620132100024831377546),(292,247615514166491101916758720529),(294,67103500542408130997485714),(300,344407132515138214219763225143111693082650),(304,104580717351179618725101659),(324,569508639837186475852587991087),(325,76473192180284315626037421),(327,1292580927314640918),(336,9187523507530931642552),(338,105564995960976),(339,1507488),(358,3948017612972844777486),(359,1089973376620331187),(360,1089971177462849682),(366,73148720008355276995772572),(374,117657945169943),(380,4706091024657837519533771406647470),(390,11142909878149497880590),(393,2434136759790973803798492227059736),(395,69521130654015936266649614),(400,31133455813279747976585238),(402,5132066197616582729787002551025848),(403,14362787926),(405,16711606448),(409,1139534413736288413),(410,5132031529552642338065656145428655),(412,9187577550726460014753),(414,1013416031312847005),(422,616566079062971041391935086764),(423,842273747041968275),(424,391858252255772686),(434,869295894763405457),(439,4496506894),(441,188030850195478),(442,1139547061408850093),(447,14794739153262386675778),(453,9298280542511763652752),(464,15053002578592818323462),(465,1288131758479073302),(466,9187491980683735875782),(468,86446498006562404527955996),(469,126458200129735),(470,117661167575174),(471,126457260597382),(472,126458200121478),(475,891425031574052344718489354278),(481,1360182748199043086),(487,76473524266702093262626986),(491,8412544060560386654376),(496,12175328519691929477130),(497,1089970077414260850),(498,121509659238538),(499,73450656238788712510881960),(500,76473745411448850015985837),(501,119860459298954),(502,128656552321162),(503,128657491845258),(506,8633913996085943459883),(508,76472860125368643018948635),(509,17833316235449543199735822),(515,8412557569709799964826),(520,106114214764697),(527,9664471121),(530,122407908650548009959440401),(531,138548129792015),(532,8781523983528879317165),(533,1121529913448865973),(535,8412584591307564245127),(538,76473708734142830358143146),(539,19109680895795185690677187267669344262),(544,3122383375952297372136621685297776514333548554),(546,139104932937909),(547,67708074123674889355853998),(548,84626836699533480374206481),(549,9335151513211137122482),(550,391843957598208014),(553,138550546104488),(554,9335146993666779160754),(555,981902380739747986),(556,1089988771796639890),(557,1089990970819895442),(561,921139219441970303187357696050),(562,124523639479311455545344020),(568,40213893506052533673600847528141873290),(571,1117027414004105365),(574,73450582465323218702393522),(575,856727655831627946571497652250),(579,12214837302),(580,1135044008248549548),(582,14564253847),(583,26391433527318),(584,76472970819354333613318338),(592,1117015867252736089),(597,1135035757280059467),(600,9187505488733838868674),(601,1071983720276607150),(606,3481903),(609,68917073752787108832157841),(610,166579971268622),(614,1089987120515678387),(616,9150580475388960710808),(617,5030624433294504206967720870740120),(618,819754099772031030),(619,75264561364439886183399594),(624,76472970819354881825120401),(626,43985162911761),(631,1504264404458881038),(632,626472622208284932630570762413),(633,981883686357368922),(634,86446498006573949735362614),(641,481938492549734414),(647,91282533294879697443012622),(651,136351656583222),(652,1026926829993549984),(656,1035927977369919527),(658,1089973926376087722),(660,9335079443521531822237),(662,833196170988953614),(664,8929260077247126978582),(665,133603213631642),(666,5132024102819174781977622345949320),(674,579423643544551076710890995759),(676,12323460930730765926414),(690,194620672491619),(691,194621209362531),(692,194621209395299),(694,564559297937638673671957897362),(695,16242229475),(696,16242262243),(699,307042983687456028022492430370),(702,8458314516294560059716891375845418),(713,1013416029835886607),(714,1053962170042286205),(716,15100411919),(720,104581418462598143308333130),(721,626470808192523857961066045641),(722,8523395679932774670486),(730,247607957310063223079140941863),(734,626472924439766858985140256943),(735,128108541313192),(747,15906463915),(761,138554371817644),(762,130307833036972),(763,34760565385583354886971479),(780,111829881547431942942285874),(781,32342123342433154566053902),(784,69822624248208378479124497),(788,1094498969097773234),(793,1013430877135978650),(801,75264155680200296123195561),(803,1117027414004367540),(804,1135041812513849524),(805,8929296117045101379750),(808,3122269041908022847855537332296288290824396810),(814,837768498281513018),(821,8597218688323166732438),(834,2031741),(840,76473745560085778989908058),(843,67103352950441142543343768),(844,15053101676479002705984),(845,14351864145614343323654),(846,15532703475857474396182),(847,128451098641342737766514699),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,3449143),(852,3481969),(853,3514655),(854,216198623455789070),(855,126033542186047456325828627),(856,2176931999320914501654),(857,14315123789751604543522),(858,14499591230488700059682),(859,9924645567924050935814),(861,3481873),(862,3514641),(863,14647165183078376472610),(864,14794739135668052885538),(867,3449113),(868,4783645972654636619433760449874160146444328970),(869,3416349),(870,3383583),(874,1121530462063755417),(875,3547423),(876,14499591248083033849922),(877,130568268577384601418874900),(878,14757953771299649880128),(879,14905527723889326293056),(880,3187043),(881,1004405532986228875),(883,190770636734478),(886,211692274780913678),(888,3547439),(891,16624574905800796888285198),(894,3547447),(896,3416379),(899,216198623455789073),(901,1035908187906162790),(903,11585037213481465954351),(904,14647165200672710262850),(905,3318091),(906,3318109),(907,14942313105852063088706),(908,15052993570294320398402),(909,1121530462734844057),(911,9335174024610325127337),(914,43985431379982),(915,3514703),(917,623997043402050974995499638963),(918,117657945956491),(919,80273610948720),(924,3514711),(927,2842911),(930,3514715),(933,1116991675178483832),(934,1053941280395296874),(935,3514721),(937,15705358563),(941,3449191),(942,616563660990074482533711929494),(943,8929093428119875035250),(948,3416427),(949,981902374229377107),(950,8302034751047320739985),(954,2028404386284037923462673126735878),(955,16040878255),(956,1116994424628682904),(957,136355885244595),(958,2353044271366085089298874074783786),(959,102265051283483),(961,1089973926577488042),(963,130307833077937),(965,12322906983029065572432),(966,71939498793112749145948328),(967,98967590600816),(968,599221316474133020535635976306),(969,16912678936),(970,1026919683100868776),(972,1558304301049856059),(975,481935743770910742),(976,1425454),(984,1094503917571096749),(993,9335052420824926757018),(994,139104596926637),(1012,463918595743883281),(1027,477900469699854136433271054350),(1028,106114483200145),(1029,72241435275770306198257839),(1032,1053945129088696492),(1034,963869287847886934),(1035,1139540458902626459),(1037,1008886590141939808),(1040,8043622687134687838346),(1041,116011027546259),(1043,3357699279667662872605),(1045,8006855317920656318642),(1047,579421830598674128472371339278),(1049,1135006073687965820),(1050,139104060121269),(1055,76171514204269011489185972),(1057,15033876534),(1058,12765561280206010277917),(1102,16644825303),(1103,50180385245266858240042181398203031566),(1109,238050374557710),(1131,1139547609419407541),(1139,69521425977623634031214786),(1144,869295344739156113),(1147,8929282592500579123370),(1158,1058448728514699406),(1173,1094495120471548102),(1174,8264925050529462878257),(1175,233659844657166),(1176,2941231),(1177,157236270161942),(1178,12550815771),(1179,1094503917638443206),(1183,1026940026280878283),(1184,1058448728514674830),(1185,11142297321521979711530),(1186,9335065933273680707744),(1187,133603213631658),(1188,1288077325338091537),(1190,1932094823784398907),(1191,11142315338119512449038),(1192,8965991420966902775942),(1193,999917328803635350),(1194,34760233285634986286137366),(1195,20334198798),(1197,157233853964302),(1198,837771247731761298),(1199,139104596893867),(1200,183631797157935),(1202,68917073743779359821660314),(1203,1121523864993988761),(1204,1139547611231568050),(1205,9334921798841869369497),(1206,5132066197314093011453614564507799),(1207,3481935),(1208,9335115480016877265119),(1209,71939720181062681064751242),(1210,9335065917326600863884),(1211,2029358046731238055950),(1212,2580767),(1213,33853022344527157685223464),(1214,9335079445721964413122),(1215,1139531664957218976),(1216,1914056233065955342),(1217,2072805),(1218,122060556427459),(1219,2810167),(1221,16980418780),(1222,3449175),(1223,3210102802479558344718),(1224,396364600662245398),(1225,1292563883072307222),(1226,10588949044705714552854),(1228,2810191),(1229,106114617548960),(1230,9335079443522806939842),(1231,9187573042176412975271),(1232,1121530459983323305),(1233,11437823592292419944470),(1234,3800425643781877055505),(1235,14315123807345938333762),(1236,7121285487298574753916),(1237,1139547611231617208),(1238,15973753047),(1239,869297544769192109),(1240,12550815883),(1243,8539466439748039542110470267093014),(1245,1139547611231699122),(1246,1094504467595583658),(1247,3416411),(1248,2842967),(1250,2064632),(1251,1139547611231748312),(1252,3209999211993493815325),(1254,16913465568),(1255,2031840),(1256,136354475720758),(1257,1121523865665331384),(1258,123708011643033),(1259,123708011634841),(1260,43985162911758),(1261,396364600662237198),(1262,1040432130981970062),(1263,8929260079443331440723),(1264,130857387450534),(1265,869293696008462448),(1266,136354878718054),(1267,16309330130),(1268,216198623187353614),(1269,1035930179346415643),(1270,102816619602090),(1271,16711983288),(1272,16913219674),(1273,3449203),(1274,67707926414585169974591632),(1275,2332704912893443004169322554933273),(1277,12550750259),(1278,12549775403),(1279,102816753819802),(1280,3122240455364105195389349438561857214248787978),(1281,16616688715103144019930474951534026758),(1282,2170465435547780508135207559380998),(1283,3416435),(1284,1670866251771428886),(1286,9335174031210683580598),(1287,981863889644150799),(1288,1071985919098314891),(1289,1071985919098216587),(1291,16980344949),(1293,139102986346675),(1295,4243142982560129671197),(1296,11585073225236054728730),(1297,13355929156955450859567),(1298,1008905284121591904),(1299,1103514963975757970),(1300,5132048863433349223520209932550348),(1301,2312442310028077872559061452996626),(1302,116009685147786),(1303,1094495120404332698),(1304,2064613),(1306,8412710712439907877058),(1307,8191327264458147061907),(1308,8412728726839155589314),(1309,564568668109027016408521334934),(1310,9187505493132019597506),(1313,497712046973484638866670493838),(1314,8412728729038447247554),(1315,1504297939966287946),(1316,12765664862997775466522),(1317,1121515067424448672),(1320,869294245563072656),(1321,7121280982050149761170),(1322,235851082842137),(1323,995407130629849244),(1324,9150454355355659141272),(1325,9298280542513307254996),(1326,1094477526070509718),(1327,1013431976446238880),(1328,614086269754220188250242482320),(1329,136905573728361),(1330,106115154387104),(1331,1013431976714641568),(1332,1049436031634735248),(1334,1121530462131003561),(1335,15033909306),(1336,119311374540934),(1337,8966117539351138853014),(1338,139104597319899),(1340,136905573990569),(1341,819750799357165583),(1342,133055739748507),(1343,8966144560948835467414),(1345,1094498968359362743),(1346,19193315345),(1347,2064608),(1348,8302034753246612430993),(1350,247615514018863101733507317766),(1352,1292566082363932698),(1353,9187491980683735875734),(1354,8634076146574324023500),(1355,252231819058135054),(1358,2028466291749516060052333485178886),(1359,8412728726838417309849),(1361,15436030054),(1362,134702725243050),(1363,157234122432534),(1365,8781523980229606236330),(1367,238047489024038),(1369,4243161012903637884942),(1370,15704342625),(1371,396364600662482970),(1373,1035925232752582790),(1374,9335115476167445512386),(1375,1504258905759424519),(1377,8486511180284925698087),(1379,69521425955105635693035714),(1381,99517682008208),(1382,1121523865061089449),(1383,16644522042),(1384,1121520017039089872),(1385,8486331036855090684078),(1388,157236001693722),(1389,1067476821644869837),(1390,586852495695023035213202129090),(1391,116010826260627),(1393,1121529913046130869),(1394,1121502422369616022),(1395,15772475614),(1396,1396163716999209010),(1398,1139547611231781084),(1400,1026919682966642856),(1401,40686628061198),(1403,128108541313191),(1404,76171514204267911373545639),(1405,1558296054712582203),(1406,1094503917571096746),(1407,103372086837060417840930838),(1408,247615514129579596624534192134),(1410,139104933011692),(1412,43985162944529),(1414,1288079524898250777),(1417,76473561160204537420161218),(1420,19193348113),(1421,101167352135815),(1422,1121530462130938039),(1424,284756435538809090376894529542),(1426,12953321529),(1427,1121523315305357481),(1428,29058318350),(1429,139104933011676),(1431,43985431379985),(1432,139102986576077),(1433,62127373238289),(1435,1288079527045734425),(1436,1558304301117038618),(1437,12953452601),(1439,86447346507247450219020379),(1442,481935743770812442),(1443,1292583676697788442),(1444,299616249482075197641676996622),(1445,170158963913317241869693041469126936248326),(1446,9298253517067185127626),(1447,999917878962077719),(1448,123708011577489),(1449,157234122432526),(1450,1932092624492707862),(1456,1013431976244961424),(1459,1558314196654506013),(1460,13651432872345567387730),(1461,3039579),(1463,16644882534),(1465,73148203422957272563351750),(1467,12483272762),(1468,1121529913046163637),(1469,481935743770640398),(1470,1139544311555612853),(1471,1139547059932258483),(1472,15973703895),(1474,9187478466036227449016),(1475,120409073991837),(1476,1071983720075436198),(1477,819734301716693018),(1478,1396214294534086678),(1480,129205166907531),(1481,73148203431966121018425546),(1483,828762947153215635),(1484,599230082514666463382942072978),(1485,14161502355),(1486,8633918497494803005611),(1487,76171108344370894690926779),(1488,73753441181594520896553131),(1489,129205167038618),(1490,8929224050653896777929),(1492,1666447868389384242),(1493,1292601818639646749),(1494,599233709365912283561411625098),(1495,599233709365916789913845137612),(1496,1094477526137757862),(1497,136902151168176),(1498,71939646596776408078729384),(1500,9187505488733100589209),(1501,139103993299117),(1502,1121523865061171353),(1503,139102986543277),(1504,1139547610493149365),(1506,139104932823221),(1507,139103993299149),(1508,1089973926376145066),(1509,73148830697834615089316020),(1510,1090000867967975594),(1511,129208120254683),(1513,76473229087281614337671362),(1514,1121523315305275561),(1515,73148314103421714820661446),(1517,129205167079597),(1519,601707171592830304607492554904),(1520,626472924476854024459007885506),(1521,157233853972505),(1522,1067475172176052429),(1524,73450729886136926427553966),(1525,1139547061408858292),(1528,9335174031210347692209),(1529,71939757254709658328088714),(1530,13208386729564038815814),(1531,1139547610359202005),(1532,139104597401773),(1533,76473745596115677668245698),(1534,133605831155925),(1535,1008927827197239452),(1536,19194404878),(1537,157236001693710),(1538,106115221397649),(1539,136902151168160),(1540,1026942225639629000),(1541,252231818252861465),(1543,1288079527045980215),(1545,15034171482),(1546,414381199000289294),(1551,130307833110700),(1552,12618090910408166268950),(1553,12618090910408166268998),(1555,1562796904956870678),(1556,129205167055002),(1557,616567287988934789903635005634),(1558,4929197530902468817515855537144012),(1559,1139547609419415733),(1561,2332704912893443004169322554957849),(1562,508965587872096273),(1563,1094503917571219669),(1564,76473745596118427588305090),(1565,626472923923402159352547131552),(1567,999920078253801619),(1568,4243161012903637884945),(1569,252231819058159630),(1570,139104530170037),(1571,139104530301109),(1573,133603213615274),(1576,106114483224721),(1578,139102986313901),(1579,1040428282691272873),(1580,12550750355),(1581,1360149213027319825),(1582,157236269916174),(1584,10552573523844911554607),(1585,1103514961828012178),(1586,58639691477378641496760458),(1587,873796744135131270),(1588,252231818252861462),(1591,1094498968963571890),(1593,71939498851661743459262606),(1594,136349106446417),(1595,8634085135073625366571),(1596,7121240445254987153552),(1599,9335151502766045298844),(1601,837748699420827695),(1602,111829918476942290041921591),(1603,15369437304),(1604,35063091929836597465554958),(1605,11437499272096421175334),(1606,1049460773398061206),(1608,8523413698179507732623),(1609,414381199000289302),(1611,1008885488952279121),(1612,589330491504476598004994293930),(1614,62127104802833),(1615,6862837375893399617562),(1616,1071985917487882413),(1618,1504258906229702670),(1619,138555176984791),(1620,8781690634858845749382),(1621,8966189605742276296870),(1624,8966189605742343676070),(1626,1540279456911474743),(1627,8781704123665549222057),(1630,8634076146023963771018),(1631,9335151482422194176171),(1632,139104597393580),(1633,139104597393579),(1634,130307833036971),(1635,9335124487216131694765),(1636,1139539913509036205),(1637,15772401839),(1638,102816753819818),(1640,9003105614084372316335),(1641,136123913954110099019494177768791812939782),(1642,1504261105521393678),(1643,8302034744997255028884),(1646,9187505475537685807239),(1647,8670987648018593210506),(1648,1058473471284658342),(1649,8929066406522781909138),(1650,252231818856939545),(1651,869297544769151130),(1653,9334921798841600958624),(1654,869297544567799968),(1655,8781708649256550097071),(1656,1135028616763613340),(1657,1121502421899878560),(1658,67103352950441142543122578),(1659,8412728724089973784721),(1661,67404772608979124358602918),(1667,65289410719586457463455889),(1668,136902151110825),(1670,1878059874660343834),(1672,136355079987368),(1673,13355929156955920621615),(1674,1094503917571219657),(1675,31133049948863736691679246),(1677,16912957498),(1678,626471715551038917278556504230),(1679,1121502422369714342),(1680,9150404799260976144438),(1682,136355079921832),(1683,1121523865061171383),(1684,869295345141883040),(1685,134704335896755),(1686,13208337187767973240879),(1687,14295900304),(1688,626472622208456089759858983056),(1689,70428415494743934782554306),(1690,106115221545133),(1691,8929061902373466046630),(1692,69521204589670402100478086),(1693,136904298733721),(1694,9150454355355390812312),(1695,91277773661069779199713294),(1696,8560298174177856389209),(1697,7158178969947227742342),(1698,15503966383),(1699,136902150979737),(1700,75264672189038760520261792),(1701,564568668182809485254904529056),(1702,4624946526731039330177480918401192),(1703,19193520150),(1704,1089998668676251814),(1705,6789212565475876470904),(1706,76473708774692820130119832),(1707,102265051635847),(1708,136902151151776),(1709,1002761658176755697778466242579),(1710,108203104088588605979025455),(1711,106115154485424),(1712,71939831077705953421156518),(1713,616567892451844588970341572791),(1714,119860794843274),(1716,76473745663674068514472104),(1717,130857656164570),(1718,599232499111769452597506064552),(1719,1135033558256771143),(1720,101167351849095),(1721,9187577528183787217063),(1722,133605830647955),(1723,9187577528183787217046),(1724,10035389090458142646279),(1725,76171514204269011489185942),(1726,846824135148410040490903928854),(1727,121510666264714),(1728,127008694296751),(1730,8265136729060617158800),(1731,12550594707),(1732,1053945129424298158),(1733,139104060448987),(1735,130304678707373),(1736,123708011643025),(1737,463045494264190460142392926347),(1738,124806650757288),(1740,8412557571359201657000),(1741,1026919682631073959),(1742,8412526040113757872262),(1743,1135041812513841332),(1744,1089950282312196177),(1745,869295894897713319),(1746,7121285486199667286183),(1747,2332722233172369314840953806209030),(1748,106115221545129),(1749,136902151102633),(1752,1058452577610760367),(1754,3166841946425577600608726120151796729356886022),(1755,15089733908563463725062),(1757,1010189298486272970121208676377),(1758,1400667318371532822),(1759,68915893003520062491336849),(1760,1094477526137757831),(1761,68915671629080378624761991),(1763,9335169527059689398427),(1765,9335169523209788121261),(1766,103367622207080622914215958),(1769,9335169527061232910508),(1770,76473708779200820555489452),(1771,139104530211029),(1772,1139547609755197624),(1773,136903225057464),(1774,75263934283242612441890950),(1775,9187491977930661314694),(1776,9298262511619103187123),(1777,842274297670353043),(1778,1058470170803429546),(1779,1053944574902657067),(1780,9335065933273680724170),(1781,1040432681274720431),(1782,69823878640316744065187990),(1783,5132066197314019215469570044534936),(1784,9298280542513306992820),(1785,9298280542513239957673),(1786,1013416030842986649),(1787,11437499272096421175318),(1790,74960522079070261150417040),(1791,810742502202212376),(1794,1026919682631098536),(1795,34759975017706603029930001),(1796,119857236893723),(1797,1288149350664855566),(1798,3039519),(1799,1139547611231748280),(1800,963872585039691799),(1801,117659959230487),(1802,100953939833753197487767566),(1803,3948013091778749390865),(1804,3800277003555106373646),(1805,3800277003555106373649),(1807,58337496888945382551404692),(1808,9150620988537844391975),(1809,1094502817254269129),(1810,1094495120404390089),(1811,183623408468015),(1813,1396163716999208998),(1814,1288061932712206361),(1815,1139544311555645621),(1816,616563056637872157412197679264),(1817,26391433494550),(1820,16711983320),(1821,100953940049925980071526414),(1822,106114617442449),(1823,123708011569297),(1824,71937986182620551457398957),(1826,9335174031210347634857),(1827,9150688561780017922200),(1828,1932094271880814609),(1831,10330856755609085313032),(1832,963872585308356635),(1834,616563056637872157411526312093),(1835,123708011643037),(1836,173174826385422),(1838,1139547609419489461),(1839,1121529912375124149),(1841,128108608602279),(1842,14362869846),(1843,117657408552975),(1844,8634085152669838737504),(1845,123708011618457),(1846,16644751446),(1847,139102986379445),(1848,4125806661722910743014263376384913609589063714),(1850,15034138710),(1851,1932076679426187289),(1852,9335174031210683621558),(1853,11437850617188719050774),(1855,896345062188278992540824723503),(1856,9335151504965135564994),(1857,136902151110809),(1859,1121530462734917785),(1860,76473745605103084304244904),(1864,157236270161967),(1865,82209907541635740163252238),(1866,8929093428670369226921),(1867,6125886919503658430242193880244238),(1868,76472970819354333076275345),(1869,344407132515148118647215148768832901570774),(1870,42041886285924494749347634911504982230),(1871,1071984270166507591),(1872,8412557571358463312011),(1874,216198623187353617),(1875,616563055457122896962255184044),(1876,391843957598208026),(1877,111834825765780588316999730),(1879,106115221495975),(1880,157233854144537),(1881,1425423),(1883,9335115473419337425074),(1884,9298262516566905512115),(1885,75264635291046463315312792),(1886,55011732994507992415272974),(1890,589329584920792334981152489639),(1891,10470006812),(1892,599233708074473546525510582444),(1893,1089950282311655439),(1894,9298212957725321977899),(1896,8929264569304701395113),(1898,183623811121199),(1899,68915893003520612515602577),(1900,123154966773841),(1901,119857237327899),(1903,8412557569709867106472),(1904,1026923531458674856),(1905,216198623455821838),(1906,86445317270822096967524369),(1909,981902378725490711),(1910,8966158054153451397289),(1911,1067478468093370536),(1912,139104597393585),(1913,119857237680263),(1914,9335079442970366541992),(1915,1139547609419653304),(1917,9150639005139001606187),(1918,76473745663672971553079447),(1919,1040455773703315625),(1920,8781690634858845487143),(1921,76473265962757012648845490),(1922,7017998479299053705291418459914246),(1923,810742502202245148),(1925,9003105606937009922230),(1926,75264229480686291741327529),(1928,1139544311421345965),(1929,76471679376112044857458838),(1930,1414180314800414770),(1933,1067450430144184464),(1934,981886977240703003),(1935,981886983817609243),(1936,1090000315997306989),(1937,9187347844052901281936),(1939,26391433527322),(1940,963853890657984601),(1942,869295345544577168),(1943,131407344877615),(1944,1053939631262097546),(1945,106115154485408),(1946,16644784218),(1947,9335147001915733975254),(1949,1288077326143430681),(1950,136902151168049),(1951,1914086472320417806),(1953,70729023284802011896602667),(1954,73148720008353628869181578),(1957,1292565532004139034),(1959,4908907691845118918412569979551953),(1960,40213771819023458915160359232547225760),(1961,564568668182777957857818312857),(1962,76171514204247570341306537),(1963,76473708765685622150430897),(1964,12322934004626560786446),(1965,8633913981798332457018),(1967,1040432681274704047),(1968,76170813101849437205921880),(1969,122057670385831),(1971,1035907085977919535),(1972,9298172429179449999376),(1974,8966117539901095993546),(1975,1414199006430904349),(1976,216198623455821841),(1978,10552672619533012271118),(1979,9335151513212546351272),(1980,4827778044664508610275629688283308),(1981,106115154436265),(1982,136349106503695),(1983,10552551026193377534064),(1984,626466576952146197360676577474),(1985,9335106467319795687581),(1986,123615100178951894835863575),(1987,7896048732895475589254),(1988,6899911046516069245103),(1991,571997214079769719010428903599),(1994,76473708666593784085536918),(1998,8117553783565471350924),(2001,122060287959235),(2002,73148756843296081651089613),(2004,1121520017173307587),(2005,71939757254718454488187036),(2007,116561924391024),(2008,133603750527158),(2010,104581381609640741120475162),(2011,999917878961627271),(2013,67103352950425747367018579),(2014,1558296054712647739),(2016,414381199000559638),(2022,102266997989527),(2026,616563056637872157411526582429),(2029,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1640691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233446e82590ced 0x49c5688537017a 0x14c08e89230b42 0x50c0c986cf137e) (w 0x6843ff85990832 0x4476804901f2 0xeec1da89da80a7 0x12040528114817b)) (q (w 0x1c5c070849f0246 0x233407a80bd0836 0x248c36f85a115a2 0xd8420c88fd1166) (w 0x6843ff81a90f6e 0x432681a70fbe 0x1b1c36789bf0d96 0x16640c986d1131a))) (q (q (w 0x456476804901f2 0x233424e80f50245 0x48a08ecad10aae 0x15a093c0f5093e) (w 0x1b5c36d81290866 0x393a02bc6d10d8e 0x4a65c28495060a 0x113c2758b69123d)) (q (w 0x15c22f812902ef 0x15445228127119a 0x19b429b887f023a 0x5d446e80a506ae) (w 0x142c07084df02e6 0x1edc20c88ff116a 0x1f7c0d087ff0352 0x281c4df86cb034e)))) (q (q (q (w 0x64c36886c70d9e 0x243a02bc0490b32 0x3742db86a3073e 0xc1452281230cca) (w 0x54450088dd014a 0x126428080ed09be 0x12b429c8ad1096e 0x23fc45a8825119a)) (q (w 0x1ffc0d487b70832 0x19340d387df0342 0x1b3c4df86cb00a6 0x1b4c35d86d10d8e) (w 0xdfc39e87190326 0x45402b8af3072a 0x3e447e88b30002 0x63647685990092))) (q (q (w 0x16dc29b8a450239 0xc145b3866511ba 0x48c090849d08f6 0x47607a88ff116a) (w 0x2940b9867302e1 0x152434d80dd023a 0x269c579818d073a 0x106447e88251166)) (q (w 0x6843ff81a90f6e 0x1b2c02981a70fbe 0x1b4436386cf137e 0x16640c986d312de) (w 0x408a80570092 0x2372029c8ed01f2 0x2b442808a4509be 0x22d41d980bd119a))))) (q (q (q (q (w 0x1b3c4df841911fe 0x106c02940578326 0x6a43db859900ae 0x23b407c81a70fbe) (w 0x1eda029c0010092 0x5e202bc1a90836 0x29c05286ad1696 0x142c07081270082)) (q (w 0x1a6438c89171092 0x15246db8ae70bfa 0x1b1c4b78417073a 0x1b3c36886d30d96) (w 0x22cc07a80bd032a 0x1edc1b088fd104a 0x19340d387df0352 0x1a0c02b87ff0282))) (q (q (w 0x3b6c29b85990002 0x23b407c81a100a6 0x29fc52d40a78092 0x17ec42440bd991a) (w 0x158c2c489170dda 0x36dc38c86310c26 0x296c2db890f073e 0x124c4958433123e)) (q (w 0x20944598417072a 0x25bc1d9892311fa 0x2f407681950da6 0x1b3c50388ff027e) (w 0x86c05e80ed032a 0x145452285110696 0x29c4668ad1096e 0x1dfc29b80570d06)))) (q (q (q (w 0x22d4029813f1db6 0x1ffc2cc841911fe 0x23b402480f90342 0x78400240538002) (w 0xf842fd871d1092 0x162c2c78563122e 0x362202bc8251166 0x4243248d43047a)) (q (w 0x114405e86630e5e 0x4844668305145e 0x65436886c7024e 0x38400d80f1007e) (w 0x20944598711000a 0x144427f87df11fa 0x14dc27e8a450766 0x1d62002c8ff116a))) (q (q (w 0x243c02b85630afa 0x247c52d85b30b6e 0x3d41a840579246 0xf8402b844f119a) (w 0x86c20780050e3a 0x291428884330696 0xfe427e84ff0aa2 0x50c3bf85370d06)) (q (w 0x4fc0a38edb0282 0x1edc2cc88ff116a 0x1f7c0d087ff0352 0x12447680f9034e) (w 0x14c1f983d30002 0x233407a898e800b 0x15e27f8a2f0866 0x2d44c7849f1455)))))) (q (q (q (q (q (w 0x349c5ef40a781ea 0x23346168e230ea6 0x170c02b84eb014e 0x22cc26c83e1081e) (w 0x1f7c02488ff11fa 0xe241c383f307a6 0x1d4a05ec60f0766 0x188c53685b71eee)) (q (w 0x137431a89c70866 0x14040d088dd19e2 0x218a08ac4c71cbe 0x11242db80c317d2) (w 0xc144bd866506ce 0x48443f88cd093e 0xd6427581290246 0x15c052807506ae))) (q (q (w 0x3bc207817302ea 0x145405e892301ba 0x1ffc0d487b7022a 0xf4c0d387df0342) (w 0x1b3c4df86cb07e6 0x16640c986d10d8e 0x155c28083b30092 0x243a02bc4c70832)) (q (w 0x103c2d985b717ea 0x136428a83e114b6 0x247c263838907e6 0x10ec1bf86dc817b) (w 0x237467884dd0cd2 0x22cc02b891f017a 0x19340d0836111fa 0x1b3c4df805307e6)))) (q (q (q (w 0x140c986d10eb6 0xecc02480f90b32 0x131c20c85570a02 0x243a02bc8ed0002) (w 0x19a42b48b4d0402 0x247c36e87630eaa 0x10f41bf86d90e2e 0x2d44c78917093e)) (q (w 0x233420783db01ea 0x15c29b853911ba 0x23f445983870766 0x19340d387df06c2) (w 0x14c1f983d30002 0x140c986d10eb6 0x23b402480f90b32 0x2f629b81f880af))) (q (q (w 0x8042b485c30b2a 0x1c5c36e87630eaa 0x127424f837f0db2 0x22d447e88b3016a) (w 0x1241b088ed11fe 0x2b4425b812a8187 0x30c46681158a72 0x23b447f88b50c1e)) (q (w 0x802061c90f0c9a 0x1b641f087630ac6 0x2d44c7849f087a 0x247c08a88cd01ea) (w 0x22cc20e840f0186 0x106447f88b511fa 0x1f7c0d487b70342 0xfcc000864d034e))))) (q (q (q (q (w 0x64c368875b00a6 0x12407c8599000a 0x30e487805711da 0x247c2fc856b1e01) (w 0x20bc00d803f004a 0x209426c8a9d087a 0x233407a87ff11fa 0x47405e88dc823b)) (q (w 0x127424f837f0dba 0x233407a80b5131e 0x23fc45a88fd1166 0x1b44024836111da) (w 0x37c4bd40bd8326 0x2804091807503fa 0xdfc39e84ad02a2 0x10ec078803f004a))) (q (q (w 0x248c26e891f1e0a 0x29144be88dd0056 0x2f423c8ad10a02 0x15c061841d081e) (w 0x22d447e88251166 0x6a43db841911fe 0x69c3ef81a10ffe 0x14c1f980010c9a)) (q (w 0x1b1c36789bf0d96 0x64c36986bb0da2 0x12407c8599000a 0x30b452d402591da) (w 0x165452285130b6e 0x14e456884b715ce 0x5cc0528127119a 0x1c4422e80e10a16)))) (q (q (q (w 0x22d447e88b3083a 0x6a43db841911fe 0x69c3ef81a10ffe 0x1b3c365805307e6) (w 0x140c986d10d8e 0x1c7447680f90b32 0x193438986df0cd2 0xfe02483610002)) (q (w 0x33c4094843302ed 0x14e456884b7022a 0x19b4093887f119a 0x5cc0ba80a506ae) (w 0x107438880e10a16 0x23fc45a88fd1166 0x281c36587ff0832 0x64c36886c70d9e))) (q (q (w 0x1b7c01f86690b32 0x1edc1b0871d0e26 0x69c3ef81a10352 0x14c1f980010c9a) (w 0x23b402480f9000a 0x80430880a8807f 0x1b64280876302e6 0x263c24e849f0aae)) (q (w 0x22cc07a80a7016a 0x1b2c326804911fa 0x1aec368875b0d9e 0x1cc00181930da6) (w 0x25ea001c8dd0a6e 0x3841ad8ee3050e 0x5cc491884901be 0x140428a8ccb00b2))))))) (q (q (q (q (q (q (w 0x14dc00188cd15a2 0xf7c20788dd122e 0x1064487841d07ba 0xfcc00081a70fbe) (w 0x140c986cf0d96 0x1cc029805b0b32 0x6843ff803f004a 0x12407c81a90f6e)) (q (w 0x2f3c48b400391da 0xc1ee83df11ba 0x23b4029803f004a 0x366469a80488007) (w 0x79447f834705ea 0x38146af8048800b 0x23fc002822f04d6 0x368c6f1400583ca))) (q (q (w 0xfe0028300804b 0x1242b68d930695 0x23fc45a8303057a 0xfc11b800f000a) (w 0x33ec2148f78807f 0x371c6f440538d02 0x94c1a583ed1de6 0x332c3c781a10be2)) (q (w 0xd9c18d836b17d6 0x1cbc52e89cf138a 0xb142b68053007e 0x22d447f8005057a) (w 0xc0c024800515ca 0xc6c024403f800a 0xc5402440538f1e 0x8bc1a3405380a6)))) (q (q (q (w 0x14e01f82f700a6 0x9dc02bc56d0091 0xd1c47f88b500ca 0x10bc02440598696) (w 0x164633802f04ee 0xd3c1a382bd05f6 0xbe01f88ff116a 0x7bc51687531505)) (q (w 0x29611b82391762 0x8dc029827118c9 0x15a053c03f116a 0x9f417e82c5057a) (w 0x29c02988b511fe 0x940244057805e 0x8dc02b81ed0e5e 0x271202bc02f00a6))) (q (q (w 0x9cc17e82bd1ba6 0x8e411780a500ae 0xbe029803f005e 0x319c397802505f9) (w 0x96029803f116a 0x9401a8ea705f9 0x14c01f88ff1a6a 0x162012c049005e)) (q (w 0xaf40128237001e 0x16002805305fa 0x2c32012c5d31985 0x25e47b7402f9756) (w 0x14e15b8e2d007f 0x1a0469a82931c81 0x120c4c38df680af 0x396202cc4a701ee))))) (q (q (q (q (w 0x247a052cf6f028a 0x42424c40a78d0e 0x5745cd8cbc8153 0x2ecc16840b5801e) (w 0x2f61a583491e62 0x154c67b8c7906d5 0x2a945e440c38a3e 0x15bc66f40e18cf6)) (q (w 0x8e414c809918ae 0x1a46b24099921a 0x3ec1478c02822b 0x12dc38d810a823b) (w 0x48e032834a8243 0x16fc1c483cb0e55 0x49e15e82c71be2 0x111a094c5fb19dd))) (q (q (w 0x1220a1c48b1bba 0x5ce085815193ae 0x1a4c45a41778a72 0x6f40bb81799036) (w 0x8ac0244177858a 0x275c7d4810a831b 0x6f40bb804902f2 0xd9c0244177858a)) (q (w 0xbec15e818c82f3 0xbdc4f781771ae2 0x14740ad8184831b 0x3e72042c0b7010a) (w 0x2140d780b10a3a 0x1dac30b4085853e 0x2e1c6be808b0d26 0x1b4410d8a07131a)))) (q (q (q (w 0x25c0ca86ad0d9e 0xa9460381ad0f42 0x2c6140862f093a 0x86405880850a79) (w 0x19846ed83871ae2 0x5ec0d740858796 0x9541a5867d016e 0x3b5c03e8af104ae)) (q (w 0x205c0d6407d857a 0x339c1b383691e36 0x2c03e80490163 0xf2c6f8808500fb) (w 0xbec07682c70552 0x27bc01481071ae2 0x39c17b8ddb031a 0xb140bb80ff0712))) (q (q (w 0x16ec03e4085857a 0x21433186651bc2 0x6344f780291ae2 0x3fc1c482f71bb6) (w 0x55203ec2bd02ee 0x19a4005856f198e 0x19946f085bb0b6e 0xe2403e8a3d0cc6)) (q (w 0x3415e82c7070e 0xbdc4f7868102ee 0x2165dd828a80fb 0x2de1b382110541) (w 0x25f404287950092 0xbdc4f7800d057a 0x16e42b78b9e82b7 0x339c1c6879507d6)))))) (q (q (q (q (q (w 0x68419c81631bc2 0x1a041628049180e 0x56c6f8853713de 0xbdc163817700fa) (w 0x1a1c48741af857a 0x1fa446941f7922a 0x7e621186870fca 0x1eb43d58c890f39)) (q (w 0x86641788dc8403 0x8040fc89230ffe 0x25c298862f03ee 0x6840d483390f42) (w 0x16c40248537180e 0xaa40ad81af0ae2 0x3fc17d80ed058e 0x1a040bb8037020e))) (q (q (w 0x56e03e818d05ee 0x2f46038dbf13e9 0xaf416282c706ce 0xbdc4f780ff0092) (w 0x5dc083853d031a 0x8443ca41af82b6 0x120c66383671a82 0x124368898d150e)) (q (w 0x3b415e839b1a9e 0x15bc17b80ff13de 0x85c73a82c7020e 0x1e8434081af020e) (w 0x6360bb818d02b6 0x2e8c4ce852902c5 0x255446a41af9776 0x2a1a0fcc8ef118a)))) (q (q (q (w 0x16e42b88d95035e 0x56c0c685b11aa2 0xb1c34089ef00fa 0xbec17b82bd058a) (w 0x1f60bb8037001a 0x367c22c84670cc5 0x289c2e8867682b7 0x13fa0c6c4fb09fa)) (q (w 0x376422c834b0bb6 0x13b45e6418d831a 0x19ea0d7cebb0cea 0xd140d7867d1d36) (w 0x3e9433e418d831a 0x16b42db899d17f6 0x2a1c0c68f2f0ae2 0xb1416389ef0d06))) (q (q (w 0x3fc17b800d05f6 0x5dc03e8037020e 0x15b42388276831b 0xaf416282c71282) (w 0x3417d89ef0f42 0x5dc08382f71ae2 0x636024818d00fa 0x3aaa0d7c56d06cd)) (q (w 0x2acc367849d140e 0x1ebc21e808d032a 0x23bc46287d511aa 0x3ca470387b68403) (w 0x1a4c3ef88dd119a 0xd9c6df82010116 0x63407682a90f42 0x6bc07f8107058e))))) (q (q (q (q (w 0x5dc006804913de 0x3fe16282bd05ee 0x2bc433e82110a69 0x1a0c1a580bd0ba6) (w 0x95c2e885f4817b 0x63633e84f70802 0x1ef2100c2f706cd 0x10da110c9231666)) (q (w 0x26442408227072e 0x23f446688b3122e 0x1b444c681b3123e 0x1ab411086870322) (w 0xff41f88557093a 0x291427b8a9507a6 0x2b9c2db813f012e 0x3d54005812719ce))) (q (q (w 0x6c076883f02b6 0x340d787a1020e 0xb1c0bb82c5057a 0xbdc4f78dbf0502) (w 0x6e07f807d0402 0x29d428a8a270319 0x1f416286830036 0x5dc08382c701fe)) (q (w 0x339c005401b8402 0x6c0b180bd1eaa 0x6bc1008c070342 0x3415e82c5058e) (w 0x1f40bb80370052 0x12417b80ff13de 0xa62918bbe8037 0x42a01bc3fd11ed)))) (q (q (q (w 0x12203ec4b11772 0x4c15e82c5035e 0x2f600d82f713de 0x1e8207fc46b08b5) (w 0x7407340bd817a 0x17fc29486830312 0x27bc3328bd50b76 0x1f42958132820f)) (q (w 0x18c660863f020e 0x55c750834b038e 0x27bc00980071722 0x17fc11e8bcc80c7) (w 0x102463f86571aa2 0x41e1c6851b07fe 0x195c2f58d510bfd 0x1a0c083867b0cfa))) (q (q (w 0x12341c3838d0286 0x1f6009800700fa 0x1e54083c21102f1 0x19944f782bd0be2) (w 0x95c195412785ee 0x18c03e81270bea 0x27bc05e825d057a 0xb1c16282fb0036)) (q (w 0x3c343ca412785ee 0x19f40938bbb0bd6 0x198c31f86650026 0x97415e806300fa) (w 0xbec00d89ef017a 0x49e17b82c7058a 0x2372099c23d05b9 0x23520a1c91716f6)))))))) (q (q (q (q (q (q (q (w 0x50c34988eb16f6 0xd2c09f815f012e 0x198c33a81330a02 0x49c17d89ef00fa) (w 0xbdc05e825d00c6 0xb1c00d82c5057a 0xd140838ea0824f 0x18c03e8665024e)) (q (w 0xbec15e82c5058e 0x97417b89ef0036 0x482031ca87017a 0xe2c568407d80fe) (w 0x275c1b38dbf0216 0x37841c68eb913de 0x1c031807d0cc6 0xb1c16282bd0036))) (q (q (w 0x5ca03ec04905ee 0x8f4662840515a2 0x18c03e867d000e 0x2b7203fc2c50036) (w 0x42c25b8539170a 0xd2c0af80ff02a2 0x19ec33e863f00fe 0x4c00382c5058e)) (q (w 0x18c17b89ef0036 0x554341407f80fa 0x16ec09985ff0f2a 0x198c33286750b6e) (w 0x1fc293897d098e 0xb1c031807d0cd2 0x27bc00d8013057a 0x6e05e825d05ee)))) (q (q (q (w 0x3b62031c4c11ded 0x37b457c407d883e 0xb1c3ca83230602 0x273a03fc01b057a) (w 0x36fc05840bd863e 0x73c0e380bd06ce 0x15e5438057003a 0xc6c789801b139d)) (q (w 0x15c15e89830f2a 0x1fa05ec9cd0163 0x2f4326831f190e 0x206a02bc0570162) (w 0x26c46c3872f0d26 0x15c18f82ff1636 0x2e040154057939e 0xa4c5d9407f8d02))) (q (q (w 0xf6c39240b1939e 0xb7c6bb89ce817b 0x7fa083c31505fe 0x235c320848b025e) (w 0x41c18a89cf150e 0xf5a083c31506d2 0x486326831f190e 0xc7c6438f7b07ad)) (q (w 0x41c05889cf0c9a 0xf5c1b1878c8163 0x391469b41078d02 0xd9c38f8127840e) (w 0x321c02b83d7150e 0x32820a1c31f0c9a 0x2a145d986d3125e 0x23b434087af192e))))) (q (q (q (q (w 0x231407a87a1012e 0x2c400e87d50a76 0x140433e8a8682a3 0x1b3c1e989bf15f6) (w 0x1a042a28e911942 0x1e8443a82570502 0x2ecc14e80570162 0x201c47541558286)) (q (w 0x235429d8151118a 0xa743d7808d02aa 0x50c18f87a11766 0x743ea805710ea) (w 0x24b475241518162 0x392437741558f5e 0x14740ea826711ba 0x1edc0d68d37011a))) (q (q (w 0x95c14e8b050cfa 0x2a1c43f8bb30502 0x5441538693003a 0xc7c02b80b10f42) (w 0x14ba0a1c9cf0286 0x17ac75d8dd90a76 0x3cb433c867b180a 0x273c5438641088a)) (q (w 0x50c18a80b1003a 0x1ffc04b82188163 0xc8c77641439246 0x55e211841482a3) (w 0x38120adc08f0f45 0x36620b9c20913fe 0xc0417f8d3503ca 0x23b449689e882ef)))) (q (q (q (w 0x63631a8ef08313 0x1ef201fc03f154d 0x1fca0d7cecd0e0e 0x7fe3ce87bf1292) (w 0x354a100c1a1180d 0x6a44788c511e66 0x1e3c346874a8433 0x23c47998c51047b)) (q (w 0x2eca12cc9cf0352 0xc6c757426b853a 0x1e8477d8c5a84e3 0x118c1a98f1484e7) (w 0xfa145ca070e02 0x347c18082a901da 0x2d4c0ff403f863e 0x29e053892683ff))) (q (q (w 0x7fe0ca81ff1c21 0x382a147c1451ee1 0x67408d42998dae 0x2b4a152c3151e66) (w 0xc5402b8d8915ce 0x367202bcd5f057a 0xbf40f281ed1b4a 0x27bc69a81770036)) (q (w 0x167457b4177863e 0xb1600d830083db 0x35ea163c31f1a3e 0xb2e18f8af90b36) (w 0xb4e66285250be9 0xb76341826d0b79 0xbd61c4863f1d01 0x3d42162c2c505f9)))))) (q (q (q (q (q (w 0x15644a2846f1f02 0xbee2bf8eee85ef 0x3db2058c0b10091 0x18d4311430f8a76) (w 0xcae2fc8cb08647 0x12212cc2590091 0x14dc4a2434f8912 0xbd61c882f486a3)) (q (w 0x2c4a1acc57b1e6d 0x10247d2435b871e 0xe3e19d8f4286ff 0x2b1a08bc537022d) (w 0x3e8c69943919f46 0xeee4c18abc876b 0x1221ebc38911cd 0x14e46a540898112))) (q (q (w 0x98600b826087c3 0xfea02cc30b00b1 0x3d45a443eb828a 0xe67d1803887e7) (w 0x4aa1fcc62908f9 0x2e44099412b9f46 0xfee29b8d308267 0x27121fec5750ca1)) (q (w 0xe1417a434f869e 0xd6e1c1835a85eb 0x3a221c1c38507ad 0x41405d43198632) (w 0x41629b8a288177 0x13c2095c5390255 0xe542424385839a 0x106e0d0855887af)))) (q (q (q (w 0xa4635f86f30521 0x10765a981451521 0x107e4e785151389 0x2a52217c1a11ee9) (w 0x372c01483470ef6 0x273c29b823d05f6 0x271420f867d0cf6 0x175c0388b98886f)) (q (w 0x369432289ed0c7a 0x19ec4c28f2d057a 0x37041fd40718cfa 0x1c421b831b0386) (w 0x261408b815f02ba 0x107c4e78537138a 0x45e323867a80e3 0x6841268b610392))) (q (q (w 0x14dc4e2841f00e2 0x3e5215ec9cf0352 0x14dc0d0824d0636 0x107c4e781a900e2) (w 0x2dfc17e4437938a 0x113c21b810b006a 0x107c29b824d057a 0x1c40d081a7138a)) (q (w 0xaf618d89cf0352 0x10de15e831b15bd 0x10ee27d80cf172d 0x14dc18d82bd086e) (w 0x215ec9cf083e 0x107c21d443798ea 0x10ee56f89cf0a6e 0x19f42f685f107d9))))) (q (q (q (q (w 0x30fc21d8315002a 0x273c4c58537001e 0xfb615e89c5083e 0x1a3440181451105) (w 0x1a343db443b8efe 0xe6c73644498f76 0x143c3d08d4516de 0x113c396830303aa)) (q (w 0xc5453a877b0c8e 0x2d8403881a7138a 0xc0e4e781a90a6e 0x2df456d882b06fd) (w 0x1d4c11e85f50ef6 0x9cc4ee8d3514ea 0x27144e785370d1a 0x286c18682fc84e7))) (q (q (w 0x26b422781171abe 0x1f7c49081ab119a 0x10cc4e2841f139e 0x45c139867c822f) (w 0x2d8415e81a70606 0x26340478b09049a 0x2c6436984bd0da2 0x63c0b0806b00ca)) (q (w 0x10dc2248b2f07a6 0x107c29b843b0a7e 0x6840d48071138a 0x191a0d5c3ed139e) (w 0x29d42278ccb1e5a 0x14dc5b089c511a2 0x113c1fd4273939e 0x1a3408b88cd062a)))) (q (q (q (w 0x2b9c5b7839b04e6 0x1b4c4c684bd0356 0x2c2458c808f0da2 0x9345b0843b0892) (w 0x14dc29f843707da 0x6840d389c5083e 0x1c64e781a900e2 0x3ccc08bca650479)) (q (w 0x1c420f89c512fe 0x6841d487f280e3 0x234a0d5cc5d0a72 0x24a43f2880507e6) (w 0xaf621e8fc084e7 0xc0e28385050e2d 0x209425380f50491 0x1a3422487df11fa))) (q (q (w 0x273c0d481a7061b 0x6a429f843686ff 0xdfe1bf83a9939e 0x1a3403888cd11ba) (w 0xfce03888dc87db 0x15fc481802b0ced 0x2f448b43fb8b02 0x14fc000cedb0002)) (q (w 0xfcc4e781a100e2 0x8741f540bd8d1a 0x163415781d90382 0x1d5406e85690d5e) (w 0x13742828303151a 0x2d3c24983fd0866 0x7664df83dd07aa 0x1d6c0ec8bc71471))))))) (q (q (q (q (q (q (w 0xe641cf887f0d8e 0xac36786d1072a 0x2c643928b0901fa 0x22cc47e8825123e) (w 0x3b6c3ef88b50ffe 0x332c5b787a10892 0x2f42e183a915ce 0xfb429c83f307f6)) (q (w 0x6a40d081a700e2 0x2f634689c5139e 0xaa415d81b910fd 0x2a3407780dd0d5e) (w 0xe645908f050a0a 0x332c5b78abf0176 0x14e457389bf12de 0x2c2446686cf0da6))) (q (q (w 0x20941bf8b190e4a 0x3b6c3ef87ff11fa 0x69c0388f350892 0x1a344e781a90342) (w 0x3cd205dc3a9017a 0x14fc34680bb0002 0x64e781a100e2 0x3b43d0828d13d1)) (q (w 0x161c2f3860c8177 0x99c33e80bd96de 0x8443d08535126e 0x3f61408395052e) (w 0x2bc421a87b115a5 0x273c0d48f2d0546 0x311408341d9938a 0x76466582930a8e)))) (q (q (q (w 0xa04056803d01fa 0x1aa445e890706ce 0x317436984bd0d76 0xf4c64e853f086e) (w 0x30d47ed81471666 0x1eec03888e11242 0x68400088030352 0x234201ec9c5139e)) (q (w 0x19f45b7802b0fd2 0xc6c3a585ed0f62 0x69c3f1803d062a 0x2ccc1e9853f086e) (w 0x248461a8fdb028e 0x6a43dd807111c2 0x273c0d080011006 0xc6c3a5403d938a))) (q (q (w 0xacc35740fd862a 0xc0c54681c101de 0x2c84782850502da 0x7c021804100ea) (w 0xd9c14080ad0156 0xf4492837501fa 0x30d45998c9d1fb6 0x271429f8921086e)) (q (w 0x1f8c482882d1176 0x51c0d487bb034e 0x1b4c35d86cf137e 0x273c0d0880318ba) (w 0x6038800111c2 0x6540d580f50fa5 0x23c224403d834e 0x64e781a90002))))) (q (q (q (q (w 0x3ccc07ec08f0031 0x404b87a11a52 0x404b87a11336 0x41e75980011c7a) (w 0x3b820b6c6e709bd 0x35ac00841ab9306 0x2fac4e241d9848e 0x14641b5894704ae)) (q (w 0x45c0008f33039e 0xda208bc0011e66 0x3d6446c42478002 0xace46187ad11ba) (w 0x9ca181c0011e65 0x41c471892713ae 0x273c29c80710d0a 0x76634081d884e7))) (q (q (w 0x762123c31b048d 0x9cc7998fdb06ea 0xc5612380710002 0x25fc28f8f5706d5) (w 0x273c0008273047a 0x91c18a8f330b86 0x1a343ff42738002 0x10ec59743159006)) (q (w 0x112421b8fdb07b6 0x1c429f82591e6a 0x99a18dc9cf022e 0x12f42f08afd017a) (w 0x1b4c1e9821b0d52 0x64c5998b091dc6 0x3c7205ec28d0846 0x275c186437f9c12)))) (q (q (q (w 0x248446e88cd086e 0x41c29f837f017a 0x9cc4e78539022e 0xc5434080710636) (w 0xc0c1f3437f8892 0x35ac4e7853918a2 0x4478868100e2 0x9ce139831b06fe)) (q (w 0x1e84694899b0479 0x4799800104e6 0x8341f3847684e7 0xda44c1867b0106) (w 0x14e4293833306d6 0xcf40008071138a 0x20e12c89cf04e6 0xda4106897f0479))) (q (q (w 0x3ccc4e7852706d6 0x2332139c001138a 0x96422487df0fd2 0x78454e430396de) (w 0x1bc44df826709ba 0x234465287290e42 0xc0c346882d120a 0x29841ee83d50766)) (q (w 0x19f4280802b02da 0x3f6c573837516de 0x1e8478d82810c36 0xa9c4cd836b063a) (w 0xc540a48247047a 0x10dc7998273159e 0x20c12c8f35138a 0x1c40008107022e)))))) (q (q (q (q (q (w 0xb12000c9cf0a7e 0x2fc41338d6d03aa 0x34d41b387a10502 0x71c0e68001063e) (w 0x3bf47b488f280e3 0x75416383011a6e 0x181c2c5858f0ac2 0x1ca43b08ca51eb2)) (q (w 0x1a1c34984d91156 0xc7c15381cd0736 0x108c3f440838002 0x275c0d487e50f7a) (w 0x41e343869311e6 0xacc33e8515192d 0x3c6c3778727194a 0x9ac69a807106ce))) (q (q (w 0x71c1538083020e 0x11e43498001063e 0x84468440838b06 0x127446b86650032) (w 0xc7c211879b13b6 0x45e0d4800113ae 0x370c1038f870545 0x321c16283671e26)) (q (w 0x786000831f0c9a 0xc646ff87e90031 0x49a123c5830002 0x49e0e48001063e) (w 0x3b44d5849d0905 0x418f83011a6e 0x1e84304826684b3 0x9640ea81e50b1e)))) (q (q (q (w 0x1d6c0f082470392 0x1ca439186f1131a 0x275c0d48117194a 0xa8a08bc39b08f2) (w 0xd9c341820704de 0x91e000831f058a 0x99a137c3191449 0x7540f287a1125a)) (q (w 0x1bc44c6824704b2 0x325c65287290e46 0x9bc0e480b10736 0x96600086930b06) (w 0x964139c29f06cd 0x418f811704de 0x460385830d26 0x45c0838c06822f))) (q (q (w 0x2041c0010106 0x127c0924107980e 0x37437f87170622 0x1dc50186b50382) (w 0x6bc3d0425980ea 0x16e40f581510656 0xb544198df30c86 0x2b4055804104b2)) (q (w 0x1b1c35d839d072e 0x188436886d3034a 0x1ef407a81950846 0x275c3f281070352) (w 0x20c448488c1122a 0xd8417388f3117e 0x1a4c000831f0c9a 0x54604184790d0e))))) (q (q (q (q (w 0x16e4124818f11b1 0x383c0b0849d0aa2 0x354c164872d1356 0x193468f83011a6e) (w 0x6be23c8001063e 0x99c159c1e50f41 0x2362181c1d51b36 0x104c1e9818f1c76)) (q (w 0x16e41ad87b30846 0x5840068d630aa2 0x42c31a89ab1c1e 0x34dc6a982c90e5a) (w 0x25bc1818d1f0602 0x6b40f086d3097a 0xc7c3268c87032a 0x3b42085c4790002))) (q (q (w 0x418f85b91c1e 0x6bc14682b28593 0x2ccc07a83d30216 0x27ac40f87db0846) (w 0x6b416487b311ea 0x2085c47903c2 0x91c16441218242 0x42c4eb80b111d2)) (q (w 0x48413981210d26 0x19fa085c001063e 0x3aec2678ae7183e 0xc7c0d481a30162) (w 0xc9457341af8002 0x3a042b0857103f2 0x278415482bf0b62 0x17f46f580ed091a)))) (q (q (q (w 0x6bc7968d771ae6 0x30bc18c85b7093a 0x42c0e486411782 0x418f864d190e) (w 0x49a085c4790d26 0x3ccc09081af8592 0x42c60341f986da 0x20c0b5800102a2)) (q (w 0x4fc4ab826682a3 0xc7c162834b03aa 0x3b940d642738002 0xace34987af10ea) (w 0x1aac15989d703fd 0x34dc0ea82670dde 0xa041278b0504e6 0x34d41b387a11e36))) (q (q (w 0x73423c816b04d6 0xc7c0a882a7038e 0x36ec09241518002 0xcfc15782d70d46) (w 0x37c07a814506a6 0x3e3c0ea83c281bf 0x96406f8885058a 0x2ac020807700e6)) (q (w 0x1b1c35d84bd015a 0x1b4c1ce83970e02 0x6540d286cf0da2 0x1ef407a84230c42) (w 0x24544eb81a90fca 0x22fc41889091182 0x20c153815111e6 0x1934643836105ce))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c3498001063e 0x5dc05d84988107 0xb140ea8539096e 0x2aea05dc001063e) (w 0x145433285b71de6 0x19f451e83930696 0xa40318257049e 0x234c0f08d3506ce)) (q (w 0xb143268c871146 0x7b2031c001063e 0x12dc33280bb0782 0x1a1c05181ad00c6) (w 0x2ee000831f058a 0x26bc2cd801b0eb9 0x12dc12386830cca 0xb140d480630a72))) (q (q (w 0x289200dc001063e 0x9ac14f829b00ae 0x2ec00d87af06ce 0x1a1c3498001063e) (w 0x81c2d2866a8037 0xd9c0818967097e 0xb144eb80b1118a 0x1a4c00d8001063e)) (q (w 0x18e5d980008037 0x2ee000812704dd 0x1b54420829b0359 0x4844758641129e) (w 0xc7c05d82c915ce 0x2ee14088750002 0x1e84573894f11d5 0xa0405d8d3500e2)))) (q (q (q (w 0x2d4c36984bd00c6 0x2c45438875118a 0x6c3498001063e 0x35b2038c16b0106) (w 0x34dc0908d351cc6 0x199446b89ab0422 0x418f8539096e 0x1e845828e968177)) (q (w 0xc7c0e68d3504ae 0xe8206fc2810002 0xb5418c86a50b06 0x1d406f81af102a) (w 0x2ac00f83b90082 0x1b4c35d84bd015a 0x39445a98423193a 0x231c40987d10f56))) (q (q (w 0x6c14080bb10e2 0x44eb816b0106 0x45d980710352 0x99c7b187a0803f) (w 0xbf40ea83670502 0x12f41ca84931a56 0x108c3698b1d1612 0x10bc29c84b7028a)) (q (w 0x7c46987bd110a 0xc7c00d80710352 0x20c343816b0002 0x34d4759401f820e) (w 0x18a038c001063e 0x25b41804083835e 0x39a414d8eb28207 0x2c44548ae71d02))))) (q (q (q (q (w 0x357c320864d190e 0x30bc5e083cb0632 0xc7c03880830242 0x2ec73341258002) (w 0x4846af81250352 0x109a092c0710106 0x494093c8f30352 0x4963438693020e)) (q (w 0xc646f585511435 0x25c07e87a1185e 0x418f81a90106 0x1d4c6f78e9482a3) (w 0x357c7af812102ef 0x1ebc66581a30536 0xc7c04b808f1082 0xb240bb41a58002))) (q (q (w 0x6920bbc001063e 0x49c03881510162 0x418f81f8834b 0x11e40d28c0683c3) (w 0x1a1c3498001024a 0x30bc6ef8056824b 0x370c0d58d871f12 0x1c41038f131b32)) (q (w 0xb14603812706ce 0x1a4c343801f024a 0x418f864d190e 0x164c476401f82d6) (w 0x49604887b680e3 0xd9c3d0805713c6 0x49e000831f000a 0x3a540f2810302ed)))) (q (q (q (w 0x357c7af81210ea6 0x25c3d08ccb0536 0x23c3db826b0346 0x1c429f80b1024e) (w 0x418f864d190e 0x25b42674071916a 0x2ff4180812f0796 0x7943a989ab1c1e)) (q (w 0x332c09082c91d2a 0xc7c3268c871a6a 0x25b46f741038002 0x2f840158eba824f) (w 0x17fc09385cf15da 0x26ac70786830796 0x321c1808d370c6a 0xb24000831f0c9a))) (q (q (w 0x4840d78bb2824f 0x131406f41778002 0x418f817706ce 0x5de00f887f00e2) (w 0x3a0448b850311b9 0x30bc18c83cb15ce 0x5dc0e486411782 0x193464388ed0162)) (q (w 0x1c445a8001063e 0x1d43604177803e 0x2b405582d50082 0xd9c06f82810242) (w 0x12f40418001063e 0x1f7c3db86d30d76 0x6a47bf86dd0006 0xd840bb853f13ae)))))) (q (q (q (q (q (w 0x209447e80010c9a 0x10600f80710cd2 0x1f7c0ca8f850325 0xd84476869913ae) (w 0x19a441288b30c9a 0x1e8413386ef0d56 0x1c416281d5000a 0x1041b38281003e)) (q (w 0x339a041c001063e 0x14fc02b81ab1802 0x99c37786ab0106 0x7543d08281040e) (w 0x104162800506ce 0x7c000831f00e2 0x14dc16586828083 0x4fc76d82ff0a66))) (q (q (w 0x6540c982c501da 0x23c000831f1efe 0x99a02bc1a90f6e 0x140ea87a11e7a) (w 0x16000831f058a 0x2b7c12484f911b9 0x152c6ef88cd019e 0xc7c24e84b70aa2)) (q (w 0x1edc41288fd0002 0x334a038c0ed0352 0x243c05680ab157e 0xd9c0f782bb0502) (w 0xb544cf8f23014e 0x209447e88b30242 0x9c435d89d70fbe 0xbfc01f803500e2)))) (q (q (q (w 0x1443f8f6f0552 0x248c3678701097a 0x25bc20983d3063e 0x23c0b580570da6) (w 0x7d400181a90f6e 0x400f8041150e 0xa0414983c280e3 0x7540388bb30107)) (q (w 0x12f4002887f007e 0x1edc04780570da6 0x10454389230352 0x301c00f816b0002) (w 0x3b1c40240058002 0x19046b98f2c803f 0x1fca01fc001063e 0x1fec5668117096e))) (q (q (w 0x409081eb0416 0x201401f879d011e 0x6a434380050342 0x6c05d4041820e) (w 0xa0471980f50fe6 0x10469a83670f42 0x1efc3ce8805011e 0xc7c4eb81a90342)) (q (w 0x41c0ea80050002 0x1adc03c401b8d0e 0x2ac20983f700aa 0x3c407786bd0e4e) (w 0x1e840c486ef0083 0x4841228d350106 0xd9c0478281040e 0x6643d78c970faa))))) (q (q (q (q (w 0x20643fb8c05007e 0x1a4c00d8a87114e 0x7540028001063e 0x104719401b820e) (w 0x34d404187a10dde 0xa041038121048a 0x1084047803f06ce 0x1f7c3db88ed150e)) (q (w 0x20940cc819d0342 0x41c00d87ff1166 0x14000831f03aa 0xd9c78d8b048037) (w 0x71c69a826b1a6e 0x4163831f039a 0x60c0978126807f 0x34dc09086351356))) (q (q (w 0xfc0f0831f0602 0x1ffa020c001058e 0xa9402ac7f70d26 0x2a1c05880050082) (w 0x17f432540418036 0x30bc18c82bf091a 0xc7c1808d1f0392 0x18d40c140578002)) (q (w 0x332c02b8d370206 0x2a1c01f81e10082 0x6c163831f0162 0xe6c08540418002) (w 0x18c05d84e50fe6 0x1e740f081510846 0x80401f82190ffe 0xb1c68f80050c9a)))) (q (q (q (w 0xc7c00d830101da 0x7a00dc0410002 0x104002801b0402 0x10f45a340018002) (w 0x6e0008048800b 0xfe66f8a131219 0x1063e980f310b1 0x5a40b280610315)) (q (w 0x1866c7867c80af 0x64a031c539150d 0x612038ce0b1e3e 0x1a41f7405780ae) (w 0x24007809c80d3 0x73c28c834a80f3 0x2c60a387ea8107 0xd9a05dc4ab11c5))) (q (q (w 0x1fc59540cf8412 0x25c621406380c6 0x18e031889c80ff 0x216c3ea81311885) (w 0x26a46d440df860a 0x2d1447540ed838e 0x13bc64b40f191aa 0x187440840f58826)) (q (w 0x10cc5b341038cf6 0x42e3448868820f 0x45e2ee82fb0bc9 0x31a090cdbd05e5) (w 0x2ee45de404b8096 0x39940008326818f 0x4be51e8664824f 0x27a098c4231a2d))))))) (q (q (q (q (q (q (w 0x243a0a8c63915c6 0x145c43141699a2e 0x61613a834a82ef 0x62604b8d3f0829) (w 0x66614680971a2d 0x25f20d2c73f166d 0x72c1968a9f0096 0x148c28f85270392)) (q (w 0xac5d283e08097 0x25f428a85230a72 0x352433f41af839e 0x7961e385be83c3) (w 0x1fac3d18c3510c1 0x25c14c41eb90c6 0x136c066874710de 0x1a0c2fe883b07b6))) (q (q (w 0x229429385010c5e 0x1f142a388b10a2a 0x93c2a3807b087a 0x2c1445c8515114a) (w 0x148c12b81cf0726 0x3362db8c550a3e 0x7b6451853900f5 0x7be33c8659054d)) (q (w 0x22b2066c257019a 0x22e445881ed0bee 0x1e820fcc5b3114a 0x1b5c024829318c2) (w 0xf6c2fb84db0e8e 0x140406685b30a4e 0x7ba0ffc43d18aa 0xd2c43e41ef8a8e)))) (q (q (q (w 0x112100c13f0292 0xa4c3d086d70a4a 0x12400087470352 0x7bc2ae820109ba) (w 0x93c21e81ff0ffa 0x2c1406681e50a4e 0x71c280851504ae 0x386c3d0404598aa)) (q (w 0xa4c42c8eeb0f5a 0xa040248001053a 0x11406688d908f2 0x2202022cc550a2a) (w 0x12400081490a4a 0x291a0f2c74309be 0x25bc3c58da1052a 0x140412783db03ca))) (q (q (w 0x200428a88df123e 0x244448c8c550a4e 0x3340228257160a 0x1145eb8126808b) (w 0x3340fc897d0782 0x2c1428f8501039e 0x11662a851504ae 0x1243a386d709e9)) (q (w 0x214421e814909ba 0x1d82066c7eb10b2 0x7960ef8d2d155e 0x277c43d810109b5) (w 0x33606681e511b2 0x33448881e510c9 0x4cc6b681270f42 0x25c47a2855d16e6))))) (q (q (q (q (w 0x16dc1e0856f1992 0x18bc32c897d1bb6 0x2f3433c83d306f2 0x73414085b3008a) (w 0x140412781cf038e 0x2c14291851f0a4e 0x11662a851504ae 0xf4c1ed8bcd1231)) (q (w 0x93c0008524819b 0x40612b8b050092 0x3684425809102d9 0x12414e82930f72) (w 0x33408088810292 0x93c46f8801123e 0x315428a85270a02 0x3852066c257160a))) (q (q (w 0x108c0488bb50bf2 0x321430987a30ac2 0x1d0c3a0896f13e6 0x4063d0843d108a) (w 0x1f7a099ca1f10b1 0x524080886313ee 0x282464241018266 0x1fd43f580f7056e)) (q (w 0x2447ac41e58f7e 0x321442f88630f46 0x1d0c3a0896f13e6 0x1eb20f7c43d108a) (w 0x236442c8a0f0262 0x1f3a098c1ef11ba 0x7be45288551866 0x18bc0f281010261)))) (q (q (q (w 0xc1419887a10cbe 0x149c28081c70502 0x40228c550a2a 0x4ca080c293053a) (w 0x1992098c1e5057a 0x12406680450202 0x4ce29287ec8203 0x95c582824f0a49)) (q (w 0x51c0468c1483cb 0xa7414987a50f42 0x10f40f285010092 0x149c12b8b050266) (w 0x4ce00d824f18aa 0x6c099852510e5 0x2c1412780cd0202 0x49c62a851504ae))) (q (q (w 0x15741b18048819b 0x2dcc332897d077a 0x33423c853903da 0x95c0e78b05008a) (w 0x11662a85150a3e 0x14540e6802b17d5 0x3360228c5504ae 0x6e2080c1a712fd)) (q (w 0x27fc20341339b0e 0x4fc0a381530fda 0x45c13041e5841a 0x21e4437897c822f) (w 0x7fe628844883f3 0x2c08880e91a0d 0x40ff80150032 0x13cc5bd874c8033)))))) (q (q (q (q (q (w 0x3f6a07ec1d901fa 0x5b45bd83d31942 0x3cd421b836b012e 0x28c07e899b0f42) (w 0x1a0429f819f0032 0x149c28085370a72 0x1240258e6b0a86 0x3c7a00cc97d0a8e)) (q (w 0x20c0d540fd9c12 0x8f2041c13f01fa 0x20c00c81cf1c72 0x151c29385370096) (w 0x660248e6b0a86 0x1b3c19689bf022d 0x3a40a38ad90272 0x22943f888550222))) (q (q (w 0xdf4006801706f2 0x140429b86810032 0x39ac2a185470a4e 0x14e40248001064e) (w 0xf6c21b816c801b 0xdac0228a588033 0x324a041c001039a 0x470980e98a02)) (q (w 0x137a08bc539001a 0x2adc4df839d1602 0x1f8456c84a70d9e 0x10f4480882910ca) (w 0x41938501022e 0x2cfa0b6c539001a 0x14040b68925000a 0x7941948001064e)))) (q (q (q (w 0x14e400681d106d2 0x16293854706d6 0x143138433022d 0xdac0e8852703ca) (w 0x151c1b482e105b6 0x151c1b483291e6a 0x292c52c40058a6e 0x5b600084f3022f)) (q (w 0x41ac811707cd 0x150c0068083000a 0x67e29c85370a8e 0x340028001022d) (w 0x197208bc5470a86 0x45c0d583e3057a 0x20c002816d033e 0x14e400083271c26))) (q (q (w 0x150c2a385010a6e 0x25f2002c049001a 0x18d453c400d8b6e 0xa5c65b8366822f) (w 0x95c69e416d8d02 0x1433e80010202 0x2b3c5118fda833f 0x5b60b687a11e6a)) (q (w 0x9f43d084371da9 0xf441ca83b1004e 0x5b42f58d1d0726 0x1b3c369876912de) (w 0x84c1048215029a 0x384c2a681a90a96 0x14fc6fa836b06ce 0x431d8fb10d02))))) (q (q (q (q (w 0x67c1f3867d0bce 0x262c29c85370c6a 0x7960028049188a 0x34740bb81df16dd) (w 0x384c3b48e3302da 0x25c01e81a70d9e 0x81c10687a106d2 0xf9c0f28281052e)) (q (w 0x262c33e85e7033e 0x31147d88537024e 0x429c8635000a 0x10dc652416d8092) (w 0x7965b78449011e 0x19ea100c39b1715 0x37da0b6c00502da 0x82e36886a71676))) (q (q (w 0x82c42c8dcd10cd 0x866368898d0002 0x532123c1d51aa1 0x2c9c43d42498416) (w 0x3084242849d0736 0x10f4368898d159e 0x21cc44087ed166e 0x49c0b685370f92)) (q (w 0x37d429c80011c26 0x80442f42598092 0x152c0a68b270416 0x3f40938cf30352) (w 0x46fa8e130a6e 0x3cec18a42018a72 0x14dc09382010432 0x14e40008df51c26)))) (q (q (q (w 0x152c59385308403 0x1a344928cf30352 0x46fa8e13123e 0x9243e342198a72) (w 0x384c12c82190402 0x14dc02480011bea 0x3382100c53902da 0x7947ed843712c2)) (q (w 0x49c29f82250542 0x384c0cb86d312de 0x79604b85390002 0x21fc1448e9f193d) (w 0x1a0470986ad03ca 0x14e429b80fd0002 0x8443d089d5012e 0xa5c14f8207041a))) (q (q (w 0x79602482010502 0x10f430c8b6b0f31 0x32a438582b70403 0x135432e84f30e9a) (w 0x76400880150016 0x4041f18d9b1b2a 0x144c586811cd6 0x1240008539024e)) (q (w 0x2e0f2853702da 0x238424e80450d21 0x2a9c02c89910416 0xe6c10087f50fa6) (w 0x49c29b80fd000a 0x1240008e1303ca 0x16615b800b0a72 0x23645f1873f0f31)))))))) (q (q (w 0x2a72080c7db13be 0x141c2528093012a 0x1e7c4c88af3104e 0x2404414880107b6) (w 0xe6c02c87e111be 0x49c0b6853701fa 0x14e402480011c26 0xf6c46f40598016)) (q (w 0x25bc1a18e27056e 0x65c36786d30e02 0x25cc3d08097044a 0x32a42d88007072a) (w 0x1a0402c81011922 0x384c29b80fd024e 0x2c29c80490002 0x3c16d0ae2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,7516979281),(2,139103322235101),(3,42041582007685641127263219946447396919),(5,9335065933821221503129),(6,626472924107896624987082825922),(8,1026919682631073931),(10,1026919682631073939),(12,614061784763090370921968648206),(13,183),(14,123160269013145),(15,16912711708),(18,1139544862184284331),(19,8560262142083443318919),(20,139103322087597),(21,133605495619799),(22,109413823348873),(23,4612095891077146583065),(24,71939572589096243238879400),(27,1090000316467355818),(28,69521425977625283500105928),(30,708169712776820587840280387598),(31,71939757254718454488228009),(32,981884784526180375),(34,9335174021313803460781),(35,40212879281571180919325734689263722610),(36,192),(37,626465670110090427011580559513),(40,106115221397657),(41,4612203964823819755545),(42,15033663516),(43,66498963696978244131782802),(46,126033247002113479417102347),(47,774704907479539853),(48,1139531664554606765),(49,16309280983),(51,1071953480082833547),(52,128657491845263),(55,8707854109071897878667),(56,1288149352678916110),(60,9866182799),(61,122060287795286),(62,15033565265),(63,252231819058339865),(65,76472860098342098593644696),(66,76472860129882140331925677),(68,75263934269716972233416865),(69,16241279073),(76,73148683038287243408384145),(79,9187577560622870315190),(82,4611951758295139794958),(83,16913416306),(84,549710667369959796517731713158),(88,819740900195745819),(89,599232500440088166436014022856),(90,1053964373293752467),(91,9187491981232015081641),(93,1135035763588563019),(94,5030639292504463705670196838670350),(97,5132014198392018506226466976809132),(98,127242468005662085500534803),(99,75264192587193745604616345),(102,9335065929974877135021),(103,106114684625063),(107,121510397894811),(111,310374741539218243431588768097141967814706),(112,9335142493365686681770),(116,995345550931083286),(118,7121285481800815288444),(120,70730425570638330098737178),(122,12323433926726932578318),(124,87968447201361),(126,119859250954267),(127,1103514964244193426),(129,626471110756042672391633354924),(130,626470808524578760987141374156),(131,1558361477936275485),(133,138550679707702),(134,117659959230615),(135,1139544311488815319),(138,119860794843279),(139,1139547611231617193),(141,869295895300391056),(142,391858252256043022),(144,26297162157928486757777430),(145,102815746875531),(146,79172353777679),(147,1753174),(148,1058470170803527855),(149,69521647356570215791648968),(150,3948017612971032420377),(151,75264192587205291147804856),(152,296756467056394713980866495370661489737750),(153,981887535050621079),(155,4564091871487704361947860422541448),(157,68010268680527967609372686),(158,3948013103322346209294),(161,9298212975319656038447),(165,14351864159359312551942),(166,1288149352678916118),(167,139104530284725),(168,1121529913650462901),(170,554649731186174852289863663638),(171,1504264402646474766),(172,9335174016364055011498),(173,100065222246415),(178,119859250954395),(179,999919526887243932),(180,569486271204317923105931911182),(182,9335146999716509073564),(185,68915671633577930871070874),(187,16644489270),(188,1507504),(190,121508115734677),(191,1121515068766822581),(193,16376553667),(194,1076463127024058511),(195,9335110969819709972653),(196,100956448244176647748976687),(198,1139547611231764657),(199,1013430877135913114),(204,34155954825249610090799121),(207,9335169517714645983405),(210,1562799104315334681),(213,1139513522142937256),(215,76472860120872192767795360),(219,29922832695026112912244742),(220,981887535050621074),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,131407344902371),(233,107214464712872),(236,8670974137219241312424),(240,626472924218550064532705190048),(242,9335065933821221609628),(244,9187528013879472496808),(245,8633895967399822975030),(246,123709555236950),(247,36225418405667787336550704030190862365),(248,1053968763756142663),(249,819750800968704134),(250,2064481),(251,16913317990),(252,9335065932722649645114),(255,1116998822071107600),(258,163354646046384696539016463816118745096239),(261,86747548793258855467769878),(267,15436873830),(272,1134986279256670234),(277,68916999835184433292689550),(278,10994736881380184383498),(285,1062978716488294539),(286,136351522848936),(287,73450951463264431780536494),(288,1053937981860438154),(289,1053944578930204810),(291,1089998668676251687),(294,67103500542408130997485714),(324,569508639837186475852587991087),(325,69293554643706700057063938193233428509),(327,2176931999321182937105),(328,2271877482961575959455378239143952),(339,1507488),(358,3948017612972844777486),(359,1089973376620331187),(360,1089971177462849682),(361,8929291613443661979830),(366,5132066197011640046986891084816555),(374,117657945169943),(378,139104932815061),(379,42041805156282755227713605519617310880),(380,4706091024657837519533771406647470),(381,130304208887976),(390,74959009274890289437925456),(391,1094495670428688586),(393,2434136759790973803798492227059736),(394,16644276252),(395,69521130654015936266649614),(400,31133455813279747976585238),(401,1139547611231699154),(402,5132066197616582729787002551025848),(403,14362787926),(409,1139534413736288413),(410,5132031529552642338065656145428655),(412,9187577550726460014753),(422,616566079062971041391935086764),(423,16912949420),(424,1139534415481405600),(429,1139544861915750605),(434,869295894763405457),(439,4496506894),(441,188030850195478),(449,1035949974918717653),(450,76473708765659781815255213),(453,9298280542511763652752),(455,8633724777281293246507),(456,8486502191785355919560),(465,1288131758479073302),(466,9187491980683735875782),(469,126458200129735),(470,117661167575174),(471,126457260597382),(474,8597218688323234226386),(475,891425031574052344718489354278),(477,1139540462124204226),(487,76473524266702093262626986),(491,1540340479806816278),(496,68917073721255315042222240),(497,1089970077414260850),(498,121509659238538),(499,73450656238788712510881960),(500,76473745411448850015985837),(506,8633913996085943459883),(508,8966135554849025515698),(520,106114214764697),(525,8302034753247350628509),(526,270248416054059022),(530,122407908650548009959440401),(532,8781523983528879317165),(533,1121529913448865973),(539,136349106307153),(544,3122383375952297372136621685297776514333548554),(546,139104932937909),(547,67708074123674889355853998),(548,16644177936),(549,9335151513211137122482),(550,391843957598208014),(553,138550546104488),(554,9335146993666779160754),(555,981902380739747986),(556,1089988771796639890),(561,921139219441970303187357696050),(562,124523639479311455545344020),(575,856727655831627946571497652250),(579,12214837302),(583,26391433527318),(584,76472970819354333613318338),(592,1117015867252736089),(600,9187505488733838868674),(601,1071983720276607150),(606,3481903),(609,68917073752787108832157841),(610,166579971268622),(614,1089987120515678387),(616,9150580475388960710808),(617,5030624433294504206967720870740120),(618,819754099772031030),(619,75264561364439886183399594),(624,76472970819354881825120401),(626,43985162911761),(633,981883686357368922),(647,91282533294879697443012622),(652,1026926829993549984),(656,1035927977369919527),(658,1089973926376087722),(660,9335079443521531822237),(662,833196170988953614),(664,8929260077247126978582),(666,5132024102819174781977622345949320),(690,194620672491619),(691,194621209362531),(692,194621209395299),(695,16242229475),(696,16242262243),(699,307042983687456028022492430370),(713,1013416029835886607),(721,626470808192523857961066045641),(730,247607957310063223079140941863),(734,626472924439766858985140256943),(735,128108541313192),(761,138554371817644),(762,130307833036972),(781,32342123342433154566053902),(793,1013430877135978650),(803,1117027414004367540),(804,1135041812513849524),(814,837768498281513018),(843,67103352950441142543343768),(846,15532703475857474396182),(847,128451098641342737766514699),(848,14942159955973048975366),(850,15089887040847405711394),(851,3449143),(852,3481969),(853,3514655),(854,216198623455789070),(855,126033542186047456325828627),(856,2176931999320914501654),(857,14315123789751604543522),(861,3481873),(862,3514641),(863,14647165183078376472610),(864,14794739135668052885538),(867,3449113),(868,4783645972654636619433760449874160146444328970),(869,3416349),(870,3383583),(874,1121530462063755417),(875,3547423),(880,3187043),(881,1004405532986228875),(886,211692274780913678),(891,16624574905800796888285198),(894,3547447),(896,3416379),(899,216198623455789073),(903,11585037213481465954351),(906,3318109),(907,14942313105852063088706),(915,3514703),(924,3514711),(927,2842911),(930,3514715),(934,1053941280395296874),(935,3514721),(937,15705358563),(941,3449191),(943,8929093428119875035250),(948,3416427),(950,8302034751047320739985),(954,2028404386284037923462673126735878),(955,16040878255),(956,1116994424628682904),(958,2353044271366085089298874074783786),(961,1089973926577488042),(963,130307833077937),(967,98967590600816),(968,599221316474133020535635976306),(969,16912678936),(970,1026919683100868776),(976,1425454),(993,9335052420824926757018),(1012,463918595743883281),(1028,106114483200145),(1029,72241435275770306198257839),(1032,1053945129088696492),(1040,8043622687134687838346),(1041,116011027546259),(1043,3357699279667662872605),(1049,1135006073687965820),(1050,139104060121269),(1057,15033876534),(1058,12765561280206010277917),(1103,50180385245266858240042181398203031566),(1158,1058448728514699406),(1173,1094495120471548102),(1176,2941231),(1177,157236270161942),(1178,12550815771),(1183,1026940026280878283),(1185,11142297321521979711530),(1190,1932094823784398907),(1191,11142315338119512449038),(1192,8965991420966902775942),(1193,999917328803635350),(1197,157233853964302),(1198,837771247731761298),(1199,139104596893867),(1202,68917073743779359821660314),(1204,1139547611231568050),(1205,9334921798841869369497),(1207,3481935),(1210,9335065917326600863884),(1211,2029358046731238055950),(1213,33853022344527157685223464),(1214,9335079445721964413122),(1215,1139531664957218976),(1216,1914056233065955342),(1217,2072805),(1218,122060556427459),(1221,16980418780),(1222,3449175),(1225,1292563883072307222),(1226,10588949044705714552854),(1228,2810191),(1229,106114617548960),(1230,9335079443522806939842),(1232,1121530459983323305),(1233,11437823592292419944470),(1234,3800425643781877055505),(1236,7121285487298574753916),(1237,1139547611231617208),(1238,15973753047),(1239,869297544769192109),(1243,8539466439748039542110470267093014),(1245,1139547611231699122),(1246,1094504467595583658),(1247,3416411),(1248,2842967),(1250,2064632),(1251,1139547611231748312),(1252,3209999211993493815325),(1254,16913465568),(1255,2031840),(1256,136354475720758),(1257,1121523865665331384),(1260,43985162911758),(1261,396364600662237198),(1264,130857387450534),(1266,136354878718054),(1267,16309330130),(1268,216198623187353614),(1271,16711983288),(1272,16913219674),(1277,12550750259),(1278,12549775403),(1279,102816753819802),(1280,3122240455364105195389349438561857214248787978),(1281,16616688715103144019930474951534026758),(1282,2170465435547780508135207559380998),(1283,3416435),(1286,9335174031210683580598),(1288,1071985919098314891),(1291,16980344949),(1293,139102986346675),(1295,4243142982560129671197),(1296,11585073225236054728730),(1298,1008905284121591904),(1304,2064613),(1306,8412710712439907877058),(1307,8191327264458147061907),(1308,8412728726839155589314),(1309,564568668109027016408521334934),(1310,9187505493132019597506),(1313,497712046973484638866670493838),(1314,8412728729038447247554),(1316,12765664862997775466522),(1317,1121515067424448672),(1320,869294245563072656),(1321,7121280982050149761170),(1322,235851082842137),(1323,995407130629849244),(1324,9150454355355659141272),(1325,9298280542513307254996),(1327,1013431976446238880),(1329,136905573728361),(1331,1013431976714641568),(1332,1049436031634735248),(1335,15033909306),(1336,119311374540934),(1337,8966117539351138853014),(1338,139104597319899),(1341,819750799357165583),(1342,133055739748507),(1346,19193315345),(1347,2064608),(1348,8302034753246612430993),(1353,9187491980683735875734),(1354,8634076146574324023500),(1355,252231819058135054),(1359,8412728726838417309849),(1361,15436030054),(1362,134702725243050),(1363,157234122432534),(1365,8781523980229606236330),(1369,4243161012903637884942),(1370,15704342625),(1371,396364600662482970),(1375,1504258905759424519),(1377,8486511180284925698087),(1381,99517682008208),(1383,16644522042),(1384,1121520017039089872),(1389,1067476821644869837),(1395,15772475614),(1396,1396163716999209010),(1398,1139547611231781084),(1400,1026919682966642856),(1405,1558296054712582203),(1407,103372086837060417840930838),(1410,139104933011692),(1412,43985162944529),(1414,1288079524898250777),(1420,19193348113),(1424,284756435538809090376894529542),(1426,12953321529),(1427,1121523315305357481),(1428,29058318350),(1429,139104933011676),(1431,43985431379985),(1432,139102986576077),(1433,62127373238289),(1435,1288079527045734425),(1436,1558304301117038618),(1448,123708011577489),(1449,157234122432526),(1450,1932092624492707862),(1463,16644882534),(1465,73148203422957272563351750),(1467,12483272762),(1468,1121529913046163637),(1474,9187478466036227449016),(1476,1071983720075436198),(1478,1396214294534086678),(1481,73148203431966121018425546),(1486,8633918497494803005611),(1488,73753441181594520896553131),(1489,129205167038618),(1492,1666447868389384242),(1494,599233709365912283561411625098),(1495,599233709365916789913845137612),(1498,71939646596776408078729384),(1501,139103993299117),(1506,139104932823221),(1508,1089973926376145066),(1509,73148830697834615089316020),(1510,1090000867967975594),(1513,76473229087281614337671362),(1517,129205167079597),(1521,157233853972505),(1522,1067475172176052429),(1525,1139547061408858292),(1528,9335174031210347692209),(1529,71939757254709658328088714),(1531,1139547610359202005),(1532,139104597401773),(1533,76473745596115677668245698),(1535,1008927827197239452),(1537,157236001693710),(1538,106115221397649),(1540,1026942225639629000),(1541,252231818252861465),(1543,1288079527045980215),(1545,15034171482),(1552,12618090910408166268950),(1553,12618090910408166268998),(1555,1562796904956870678),(1556,129205167055002),(1557,616567287988934789903635005634),(1559,1139547609419415733),(1562,508965587872096273),(1563,1094503917571219669),(1564,76473745596118427588305090),(1565,626472923923402159352547131552),(1567,999920078253801619),(1568,4243161012903637884945),(1569,252231819058159630),(1570,139104530170037),(1571,139104530301109),(1573,133603213615274),(1576,106114483224721),(1579,1040428282691272873),(1580,12550750355),(1581,1360149213027319825),(1585,1103514961828012178),(1588,252231818252861462),(1591,1094498968963571890),(1593,71939498851661743459262606),(1595,8634085135073625366571),(1601,837748699420827695),(1602,111829918476942290041921591),(1603,15369437304),(1604,35063091929836597465554958),(1605,11437499272096421175334),(1609,414381199000289302),(1612,589330491504476598004994293930),(1614,62127104802833),(1619,138555176984791),(1621,8966189605742276296870),(1626,1540279456911474743),(1627,8781704123665549222057),(1631,9335151482422194176171),(1632,139104597393580),(1637,15772401839),(1638,102816753819818),(1640,9003105614084372316335),(1642,1504261105521393678),(1643,8302034744997255028884),(1646,9187505475537685807239),(1648,1058473471284658342),(1649,8929066406522781909138),(1650,252231818856939545),(1653,9334921798841600958624),(1654,869297544567799968),(1658,67103352950441142543122578),(1659,8412728724089973784721),(1668,136902151110825),(1670,1878059874660343834),(1672,136355079987368),(1673,13355929156955920621615),(1674,1094503917571219657),(1675,31133049948863736691679246),(1677,16912957498),(1680,9150404799260976144438),(1682,136355079921832),(1687,14295900304),(1690,106115221545133),(1692,69521204589670402100478086),(1693,136904298733721),(1694,9150454355355390812312),(1698,15503966383),(1699,136902150979737),(1702,4624946526731039330177480918401192),(1703,19193520150),(1704,1089998668676251814),(1706,76473708774692820130119832),(1707,102265051635847),(1708,136902151151776),(1709,1002761658176755697778466242579),(1710,108203104088588605979025455),(1712,71939831077705953421156518),(1716,76473745663674068514472104),(1719,1135033558256771143),(1722,133605830647955),(1724,10035389090458142646279),(1727,121510666264714),(1728,127008694296751),(1730,8265136729060617158800),(1731,12550594707),(1733,139104060448987),(1736,123708011643025),(1738,124806650757288),(1741,1026919682631073959),(1744,1089950282312196177),(1747,2332722233172369314840953806209030),(1749,136902151102633),(1752,1058452577610760367),(1754,3166841946425577600608726120151796729356886022),(1766,103367622207080622914215958),(1769,9335169527061232910508),(1770,76473708779200820555489452),(1771,139104530211029),(1778,1058470170803429546),(1779,1053944574902657067),(1787,11437499272096421175318),(1790,74960522079070261150417040),(1791,810742502202212376),(1794,1026919682631098536),(1798,3039519),(1799,1139547611231748280),(1801,117659959230487),(1803,3948013091778749390865),(1804,3800277003555106373646),(1807,58337496888945382551404692),(1808,9150620988537844391975),(1809,1094502817254269129),(1810,1094495120404390089),(1813,1396163716999208998),(1814,1288061932712206361),(1815,1139544311555645621),(1816,616563056637872157412197679264),(1817,26391433494550),(1820,16711983320),(1823,123708011569297),(1826,9335174031210347634857),(1827,9150688561780017922200),(1834,616563056637872157411526312093),(1835,123708011643037),(1838,1139547609419489461),(1839,1121529912375124149),(1845,123708011618457),(1847,139102986379445),(1848,4125806661722910743014263376384913609589063714),(1851,1932076679426187289),(1852,9335174031210683621558),(1853,11437850617188719050774),(1855,896345062188278992540824723503),(1856,9335151504965135564994),(1857,136902151110809),(1859,1121530462734917785),(1865,82209907541635740163252238),(1868,76472970819354333076275345),(1870,42041886285924494749347634911504982230),(1874,216198623187353617),(1876,391843957598208026),(1880,157233854144537),(1883,9335115473419337425074),(1885,75264635291046463315312792),(1886,55011732994507992415272974),(1890,589329584920792334981152489639),(1892,599233708074473546525510582444),(1893,1089950282311655439),(1894,9298212957725321977899),(1898,183623811121199),(1903,8412557569709867106472),(1905,216198623455821838),(1912,139104597393585),(1913,119857237680263),(1914,9335079442970366541992),(1917,9150639005139001606187),(1919,1040455773703315625),(1921,76473265962757012648845490),(1922,7017998479299053705291418459914246),(1923,810742502202245148),(1925,9003105606937009922230),(1928,1139544311421345965),(1933,1067450430144184464),(1936,1090000315997306989),(1939,26391433527322),(1944,1053939631262097546),(1946,16644784218),(1951,1914086472320417806),(1954,73148720008353628869181578),(1957,1292565532004139034),(1959,4908907691845118918412569979551953),(1961,564568668182777957857818312857),(1965,8633913981798332457018),(1968,76170813101849437205921880),(1971,1035907085977919535),(1978,10552672619533012271118),(1982,136349106503695),(1985,9335106467319795687581),(2005,71939757254718454488187036),(2007,116561924391024),(2008,133603750527158),(2010,104581381609640741120475162),(2011,999917878961627271),(2013,67103352950425747367018579),(2014,1558296054712647739),(2016,414381199000559638),(2022,102266997989527),(2026,616563056637872157411526582429),(2029,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1640691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26344db81f10909 0x2f8c15b843d0da2 0x1c3ee891911b6 0x384c093853701fa) (w 0x2c29c80490002 0x11fa003c16d0ae2 0x1f1c42c87eb034a 0x429c8127000e)) (q (w 0x5b429b80fd0092 0x2f140ec40078016 0x26342408d211776 0x1fac59b843d0da2) (w 0x1663e3886510b2 0x24e5038a171909 0x764320868d1249 0x19f433d85ed123e))) (q (q (w 0x76204ac6cf0126 0x19ec47085ed0c82 0x237c6fb830b0cfa 0x1c02c80950fa6) (w 0x7940b68127000a 0x384c0a686d10d4e 0x12400585390002 0x2eec43e40078a6e)) (q (w 0x209c5e283db0cba 0x21446e6843d1106 0x1f2443988810fda 0x534368898d000e) (w 0x14dc0b68127000a 0x1240008e1303ca 0x366a003c00b0a72 0x21f41928bbb0c82)))) (q (q (q (w 0xc1418583db1106 0x214421e8c69104e 0x1f2443988810fda 0x3f4002898b10de) (w 0x794093816d0a6e 0x14e402480011c26 0x40600381d50016 0xadc04986f505e5)) (q (w 0x30d46c887b8834b 0x2541828919123e 0x6944008aa718d2 0x5b429b80fd000a) (w 0x470981e5024e 0x75400585390092 0x2a9a04ac101000e 0x1fd446f81a5932a))) (q (q (w 0x384c0b68537012a 0x14e402480010016 0x1e080800703aa 0x164553873f08fd) (w 0x384c08080070fd6 0x3f40b681e50016 0x1429b80490002 0x2962003c539024e)) (q (w 0x684595800b8002 0x157a02cc005188a 0x196c19481d90f0e 0xda433e867b041a) (w 0x14dc19981a106d6 0xb840054095800a 0x6841b480950cf6 0x40600380050092))))) (q (q (q (q (w 0x5432380e300ad 0x39ac196867b07ce 0x14e40288333012a 0x66c002898b0a6e) (w 0x1e02480070202 0x3b7a02bc1171ad1 0x2da04ac98b1dea 0x2f1404a8049065e)) (q (w 0x6fa05bc007000a 0x8446a880330246 0x15bc03c81e718ae 0x8e404c803f121a) (w 0x3bcc1a540338d02 0x12400080e0807f 0x248204cc007000a 0x10dc356830d051a))) (q (q (w 0x384c04b84491e6a 0xc9c3d081a70352 0x86c02480010a32 0x14fc04a80330132) (w 0x14dc00380051316 0xa8a019c539016e 0x1241b383690352 0x19ec1a382e10472)) (q (w 0x1401981c91436 0x23c09e4033800e 0xc5479a84370133 0x384c71f84491fb6) (w 0x39ac17189751022 0xb4c6e9840b1436 0x124000867b0cfa 0x1429b853f0066)))) (q (q (q (w 0xce29c80b7000e 0x8aa058c0b10325 0x25c3d08297019e 0x1e441040cf810e) (w 0x2a5c11586e30552 0x1641b383050412 0x19a471f80ed052e 0x19ec31e80951316)) (q (w 0x14dc00280070066 0x14e4000832701f6 0x1e614f8b5080b3 0x38cc71081df1545) (w 0xa0410882070b52 0x419380fb0d02 0xc1454b40e18a72 0x1e8415480e106ce))) (q (q (w 0x33c02c81031022 0x18f404a80b71316 0x1400380330cf6 0x14e4000832701f6) (w 0x10440d0800a80b3 0x19ec31e8095016e 0x33e00280070066 0x402c81eb10b1)) (q (w 0x19ec31e809500f2 0x14dc00280070066 0x51c05e4059819e 0x21643d187eb10c6) (w 0xd1c30e8faa817b 0xd9c77f8f6681c3 0x1ab4376828103be 0x434080bd01f6)))))) (q (q (q (q (q (w 0x25c070821b0baa 0x33c02c83350f42 0x1a04000832700f2 0x25433e80b70a72) (w 0x1c019867b0c7a 0xce0248537000a 0x1660028007010a 0xb4c595819f0091)) (q (w 0x1433e8bbb0052 0x1602c80070066 0xce6888d250ab9 0x10f461089c11089) (w 0xd2c161851880b3 0x18c34140798692 0x2567858662810b 0x188c23484eb0a5d))) (q (q (w 0x17e465540b78cf6 0x1e547228d08817b 0x33e31a844b1896 0x38661b8d150725) (w 0x6e2071c00509c1 0x2cc461d40ed9046 0xc5451e8523000a 0x3262080c7f10ff2)) (q (w 0x40e0ea821b1712 0x103208bc0f31265 0x335202fc06900be 0x3cc3834069811e) (w 0x280c35d80aa8247 0xc2418386d303ba 0x3cc6218d4f13d2 0x6840d388010fc2)))) (q (q (q (w 0x219448088b71052 0x23ba093c08d0002 0x3684093816d8116 0x2fc154884b051a) (w 0x310a093c91f0f72 0x66e0008865164a 0xf34027820f06d9 0x247a027c1350272)) (q (w 0xcc409ac9250d1a 0x49c0cd87e1009e 0xaa442587b9011a 0x13e06580d10012) (w 0x49e0d18c510ebd 0x68c0938365008d 0x49e1b28790808f 0x41f1832f14b1))) (q (q (w 0x5b2093c12718a2 0x13c02381270352 0x11e06882c10196 0xa8c0d4869311dd) (w 0x7241b48367123e 0x11c16882db039a 0x2b9c48840478002 0x1b4435382f303be)) (q (w 0x443280f317c6 0x2f8c1858992809f 0x351c09a40d181e6 0x49c0d3816c824f) (w 0x15645448a3c824f 0x66e6ac85188273 0x3cc0cfc28d0e0d 0x66c0d487b9037f))))) (q (q (q (q (w 0x249447783470436 0x2194481868d0116 0x49c3f080470002 0x302a023c84b123e) (w 0x21940228367060a 0x49e69d87e10002 0xf8c19785bb025d 0x28f44008149024e)) (q (w 0x1904291852712fa 0x22e448186790cfa 0x2b9c48881df1102 0x21944258047000e) (w 0x3cc75241278002 0x6a414087b90293 0x4432836906ce 0xcbc19483e283cb))) (q (q (w 0x1f8409385ed03ca 0x2b9c48881df1a76 0x21944258047000e 0x3cc35840078002) (w 0x21940d487b9051a 0x385c3dc41278002 0xda41b381a90502 0x1ee41468e1683cb)) (q (w 0xa0430d41e78352 0xdac6288ecb1b42 0xcbc19483e303ce 0x2494003891903ca) (w 0x23bc053891f0d1a 0x11c440884b0116 0xe54123400791be 0x34bc25c8f4e83cb)))) (q (q (q (w 0x14dc2ad84c30ab2 0x79e48188b9034e 0x79e0f38515014d 0x240c28a82f714e9) (w 0x23bc05385371172 0x24620f8c0070116 0x316c4a785b5009e 0x240445b8127051a)) (q (w 0x5143dc800110ca 0x14dc5a986d3097a 0x6a476581a11002 0x12f444f828e809f) (w 0x247a093cb530da6 0x79c3f081f1009e 0x2204425808b11de 0x1e0248007008e))) (q (q (w 0x11145e440479996 0x247c346892505ba 0x11c0038001014e 0x8e4552404f8092) (w 0x7c661a88de83cf 0x1dd2100c0051995 0x1492107c3df03b6 0x29a10cc22f0036)) (q (w 0x11c0b6c16d000a 0x5b46a28006808f 0x8441038ce08457 0x1a1c1dd8926840f) (w 0x91e45c8787123e 0x11ac54a809911bd 0x19ec56d82e10c8e 0x1c1b3867d0b7a))))))) (q (q (q (q (q (q (w 0x23bc20c891902da 0x355c05440078116 0xf4c1ca8c3f09fa 0x104c27288cf11be) (w 0x5b43f4808f027a 0x1b4c4b7822b1222 0x20043f08881154e 0x3cc05380070133)) (q (w 0x155440087e10f72 0x6840d381a90aa6 0x2464173808b11de 0x91c1b582470832) (w 0x25f405340078092 0x22e448185570153 0x1c04588ef02da 0x22e448180a8848f))) (q (q (w 0x14c2054c08b11de 0x3cc3468925096e 0x8ac0d381a90fc2 0x2a42ad8247123e) (w 0x5b404588ef000e 0x69c7a940078092 0x240c61d81348153 0x23bc053816d1172)) (q (w 0x2bfc46741358116 0x155c4c6849d096a 0x4b458685010da2 0x68440089190456) (w 0xe1c05487e101e6 0x22e40b6808b11de 0x12d4082412d9206 0x4b446f85150aae)))) (q (q (q (w 0xe241c3816d026a 0x22c47780a70092 0x3cc0278098825b 0x246417385530342) (w 0x10b43dc83c50832 0x1a344928d3b0fc2 0x124003812d123e 0x13e04588ef02da)) (q (w 0x149c28a81f11001 0x247c3dc804f14ce 0x1c053812d085a 0x22c477816d1232) (w 0x6c4324007808e 0x1a343f14007800e 0x11e3ef84b70037 0x13e3f1868d0fbd))) (q (q (w 0x36595800d138d 0x22e0158e251489 0x29cc6378fcd0cc9 0x14e4095802b1c46) (w 0x29e08387d28133 0x292c04181590355 0x2f2c16940838336 0x19f45958bc515b6)) (q (w 0xe5464e41078002 0x1e6c3e9814716e6 0x145428f810f0352 0x20c0d087bf020e) (w 0x11c29c87d90d06 0x20e02780490fbe 0x20c096c6870fc9 0x361c67a40838fbe))))) (q (q (q (q (w 0x124c49580a6826b 0x2c243678395137e 0x1f943cd81451632 0x106c59581a90f7e) (w 0x1f3c3ec808b0ab2 0x1f2402480470a72 0x422053c4190106 0x34c0c781599aae)) (q (w 0xf4c24c849316e6 0x5145848b2f072a 0x6a43df879b1a5e 0x11c29c85590836) (w 0x12400080a70832 0x10c2069c0830f92 0x100c29c838b0b46 0x1db44be812c82db))) (q (q (w 0x1f6405380d302da 0x12402385390f9e 0x145409640a78fbe 0x124c2198fbd0fa6) (w 0x2c243678395137e 0x108c047814516a6 0x14040d487bf0f36 0x29c2ab855d1faa)) (q (w 0x11c29c87cf0fb2 0x20c3e480490fbe 0x2545fc8752808f 0x4006863500ae) (w 0x11c00d40959cbe 0x4709401b8fbe 0x29e34987de808f 0x1a3467580890fc5)))) (q (q (q (w 0x414b87df0356 0x34e05387d50036 0x86406985bd009d 0x1434140d38002) (w 0x8666ea8cc083e3 0x8ae2fa838709a5 0x8ac6c58ef30139 0x8dc4e780050342)) (q (w 0x36c4660863b1556 0xd9c4c18429069a 0x6a44e7409d86d6 0x10a41a6836b013a) (w 0x27604283671306 0x1a0c347800510b5 0xd3462188670002 0xc9c1548ebd1306))) (q (q (w 0x41b38305010a 0x10a4043809d0692 0xd1422a81aa813b 0x5ce4c181730412) (w 0x2140b9809d04f9 0x2761b384291556 0x310c69089a50f45 0x384c75e83170136)) (q (w 0x4fc03282a912a2 0x21c13a8185068e 0xeaa032c5fd064e 0x19f401d85f5070e) (w 0xd146ba83f90386 0x276a04dce2f0356 0xc9c75e8c431a42 0x3df4346859282e7)))))) (q (q (q (q (q (w 0x1bec39c84830942 0xc9c0b9815b15d2 0xeac52180011c26 0xaa44a8803b072a) (w 0xc14086809b0692 0x19a44d4800106d6 0x84c1048cc10c6a 0x8dc1b38e2f0356)) (q (w 0x18d4104806504ee 0x19a44d48cc10356 0x38bc6d88367060a 0xee00085fd0eee) (w 0x19659580d70645 0x1943bc81a7139d 0x1ddc01d822f0696 0xee1b583670002))) (q (q (w 0xec21489a90139 0x22d201dc3670cd2 0xc8c032c8bd0d1a 0xee01d837d06f6) (w 0x6ac625863d197d 0xee01d82970526 0x26e1be83790251 0x17ec50883e50251)) (q (w 0x14f204ec67b1852 0x30a40af8ccb000a 0xfc2738ae68253 0x2742b78129037a) (w 0x5ec1a38c590136 0x19ec6608c290472 0xa5c0d58ceb0076 0xfc32089ce807f)))) (q (q (q (w 0x6204dc2970356 0x129c48d88e11efa 0x310479a4019864e 0x140400c80070892) (w 0x8ac069867d1b16 0x26c29f8005034e 0xa6c00083270076 0x190432281e719d6)) (q (w 0xfc16f8349027e 0x86200cc2970356 0xd9c2de87830472 0x6601d80010032) (w 0xec00c822f0a49 0x148467240198002 0x37c053869310c6 0x2d44ce86811712))) (q (q (w 0x1e8400b83051306 0x276201dc0190002 0xef405c807d012e 0x35441ca802d075a) (w 0xec29e86830bfe 0x241b385710142 0x6400087a11c26 0x1a4c5618154805b)) (q (w 0x148437b403b8f42 0x1e8401d812510c6 0x944119802c8077 0x257c32c867d046a) (w 0x7341298beb0662 0x240f983490552 0x1494127836719c6 0xb60e380190002))))) (q (q (q (q (w 0x354201fc0a70fa9 0x26e0f981bb06ee 0x339204ecea91085 0x29c2518ab703ca) (w 0x35441d3809a8143 0x3c40ea815d133a 0x86c04b88a90dda 0x26e3d0813f0a02)) (q (w 0x26c00080a11085 0x1a0c2ff8e130f42 0x8cc19381c71e06 0x19f44c182350032) (w 0x2fac198895f0cb2 0xd9c18281cd04a6 0xb41a2813f049e 0x1eb2016c0010a4a))) (q (q (w 0x137204dc8dd033e 0x13429a8395184e 0x4fc0b18ef3002e 0xf5a050c5150a02) (w 0x1343c085350e72 0xaa400480170c2e 0x10f4050834919c6 0x14543d08e130136)) (q (w 0xcc401681a10352 0x19f45f583670cb2 0x94c28c824f0c5e 0x149410d823312be) (w 0x260c0008327000e 0xb60e381cd0032 0x257c12786351a79 0x34347ed404d8002)))) (q (q (q (w 0x384c31a81910d9e 0x343a940a18a02 0x15440508d550646 0x115c09f80011306) (w 0x3e0c0b180131bae 0x1341a58c59000a 0xfa452c400d805a 0x734000836906d6)) (q (w 0x2cac78d8d3c8143 0x29e0e380010cfa 0x3aa447083051355 0x343e9885901a2) (w 0xd2c09f8001064e 0x154402683470552 0xb405081a9014e 0x295c1e7400d8032))) (q (q (w 0x29c28a817b001a 0xd2c1a380a10352 0x360168019009a 0x25f454f83c9026d) (w 0x3bcc00981110152 0x149c28a8c5902c6 0x69c03c897f0a32 0xb40e689830002)) (q (w 0x360068029000a 0xd9a014c331139e 0x3401680291e22 0xa746c280a68053) (w 0x284006801906ce 0xb4014804d0696 0xd2c09f809c80f3 0xaa403c8305001a)))))))) (q (q (q (q (q (q (q (w 0xb4014804d068e 0x33a006c001064e 0x330473c8a0d0baa 0x260c0008635160a) (w 0xaa401d4029801a 0xefc0bd82070692 0x19942a884cf035a 0x83423980191c26)) (q (w 0x342414f821b0422 0x2f2428c800d0356 0x19044c180290002 0x90400782d0805b) (w 0x19045e4802d1022 0xa400680190002 0x342410689a0805b 0x1e6006802d0356))) (q (q (w 0xda478d81a91d75 0x1e40e482db06ce 0x1e601686790032 0x27623a80c901c9) (w 0x6b2054c32905c9 0x84414f86670aa2 0x2a40d58d09041a 0xd1c0cd817b013a)) (q (w 0x260c01680790692 0x86c793402d801a 0x1ebc0cc88ec80f3 0x1f442088e910b6) (w 0x1e84709848e813b 0x2f24684821b0502 0xa40168bc50356 0xb600680190002)))) (q (q (q (w 0x45e487830235 0x2d60008dfc8153 0x2e635689fd152d 0x1f6a064c08d0891) (w 0x2e471081df0616 0x38aa067c0c913d2 0xd9c0ef86a7060a 0x6541408f670da2)) (q (w 0x5dc00080c9019e 0x6419387a11c26 0x268a064c001005a 0x1bb4368821b0d4e) (w 0x33e04b81df032a 0x333466085d30d05 0xda452c82e1106a 0x400280c90352))) (q (q (w 0x218a064c02d001a 0x3ac2069c7df01ee 0xe6c241873b0dae 0xb425087a113ca) (w 0x6400083270192 0x33c3ed40df808e 0x11c00c87a101be 0xb406489d0808f)) (q (w 0x3302023c001008e 0x3264088dd305be 0x33e000802d02ed 0xc141b382810d59) (w 0x384c067821b152e 0x6400087a1012e 0x3cd409d8fda819f 0x1344067834b027e))))) (q (q (q (q (w 0x8ac04b867d1b16 0x3466080c90c76 0x643d08005005a 0x140238ae70552) (w 0x3457388108193 0x32402380050032 0x33e01689ce8193 0x29c43b640c98192)) (q (w 0x5c0f9897d0b56 0x11c4c181b91de6 0x3cc42ea80b505b6 0x33344ff806b004a) (w 0x29d433d8527106a 0x834002803305c2 0xda40008a5906d6 0x33c01680190192))) (q (q (w 0x2f2401489ce804b 0xd9c00c8acb0002 0x25ac1b481a70346 0x1e8403c8025001a) (w 0x25ac1b382810032 0xa609f8025001a 0xb645a86931151 0x218c09280fb0d59)) (q (w 0x86c3d080010d26 0x3ec38340338696 0x4019885b0f5e 0xd2c10d82810f42) (w 0xda40d381a30052 0x34012896b06ce 0x3600083270032 0x21844288225051d)))) (q (q (q (w 0x963d087eb0f46 0xa66f3869318ed 0x1a4c3db40338f42 0x1e8401987070f5e) (w 0x1c5958fda808f 0x1ae00083270126 0x2cac65a86531df5 0x185412680070866)) (q (w 0x2fc1af856502d6 0x18bc35087090eae 0x29d40e086c10d4a 0x1b3c503866905b2) (w 0x23e40d986d1131a 0x6843fe4079800a 0xcfc09f814512ca 0xd8403588db00f2))) (q (q (w 0x22c43678701064e 0x23e410e877511f6 0x88c00083f5044a 0x1ae00680330f42) (w 0x75c715820304cd 0x1b4c25e86d10d4e 0x22bc28a806a80f3 0x1e84112833b0066)) (q (w 0xd7c0b7884480d7 0x1a84384843f0d5e 0xcfc16c81c10d82 0x77c03588db02a6) (w 0xd843ba82f315d2 0x88c10e81b30cd2 0x1e8411288af11f2 0x1b3c4df870108f2)))))) (q (q (q (q (q (w 0x1e2035c6d10d4e 0x1ae3d0806b012e 0xc9c4d584911655 0x39c4019806b000e) (w 0x193447d88b11d9a 0x65c3678a0703be 0x75c359814b04be 0x16d40ee81b3043a)) (q (w 0xfd411288af11f2 0x12400087a10676 0xcc3438de68067 0x2caa019c7a10676) (w 0x342228bc9021e 0xc1c019406b8002 0x27a46218033860a 0xe3c04b80f3024e))) (q (q (w 0x6a43ee87fd0f6a 0x218412e81a70342 0x21f445788f90002 0x3f6c343891d00d6) (w 0x86c55a88eb122e 0x375c67b40b58092 0xadc2da80070a1e 0x22bc47c800110c2)) (q (w 0x12410d806b10fa 0x3f6c47d80b51876 0x1a1c48e80051162 0x32655a88eb122e) (w 0x324179803305dd 0x1b4436986a7097a 0x97404b80f3032a 0x1ac43e800110c2)))) (q (q (q (w 0x245c7ed8687123a 0x12410d8ab511d6 0x3f6c05a8d470fba 0x89456740338092) (w 0x10f416640b58066 0x2dcc0488007064e 0xf1c1de87a5138e 0x25f42a7887319ee)) (q (w 0x1428085150a3e 0x32620c887910de 0x21cc66a89991841 0x2bb407b80071726) (w 0x24420283270f92 0x127425b84cb127e 0x15643d28d2f0862 0x1064064813914ce))) (q (q (w 0x21bc43c80b51876 0x894024800107ea 0x33205ac0050066 0x6ac05080c98972) (w 0xdac3c182c3041a 0x2d4006834706d2 0x2d610d80490002 0x33e05a84b71389)) (q (w 0x1b1206fcced0091 0x4fc5008b39137e 0x3dc40283f10f7a 0x395451e8c510696) (w 0x21a441987e511c6 0x242445f890b1182 0x150c280849d0002 0xcbc18284cb0a9e))))) (q (q (q (q (w 0x335c0a140e58092 0x1a1c1a5817d1f5e 0xcc11381b301ca 0x11b42a18001064e) (w 0x2d406789c5098e 0x39602482a70436 0x60c06b89e71489 0x407287830696)) (q (w 0xa9c32d84c70092 0x86c05a80cf138a 0x2d402489c51ab2 0x1edc048816881af) (w 0x1b2400f40e590c6 0x39c177818b0df6 0xfc41a38c590552 0x1f7c3db80d301e3))) (q (q (w 0x3ebc47e88b310c6 0x43e18280490002 0x1ef451e80f701e1 0x22fc46088690fca) (w 0x95408786871212 0x114c0e78c5106d6 0x132c26384c1065e 0x89c0d98305138a)) (q (w 0x35c06f849d0066 0x12400080cf064e 0x1192067c21b016a 0x10c4bd850b0872) (w 0x35e40568a050232 0x22cc47e821f0d72 0x33c1b440d78122 0x31441a740cf8092)))) (q (q (q (w 0x38e4045838b06d2 0x14e42ae8a5f0ab2 0x124000832703da 0x1a1c3db40df938a) (w 0xab450240f18f7a 0xbbc0eb81dd0572 0x121c434410f85e2 0x1bea088c0490002)) (q (w 0x3dc08cc2ef14aa 0x34ec08880df0fca 0x1244e282a7060a 0x1f7c06981188253) (w 0x4fc15481290d0e 0xd2c69d8347060a 0x271406f8111054e 0x86c0248001019e))) (q (q (w 0x2ddc76640cf816a 0xcc11280b5019e 0xdac0c68bc8816b 0xa454389cf088a) (w 0x86c0248001016a 0x2dc0e289c6816b 0x60c204817b0962 0x21431a8b051656)) (q (w 0xd2c22289831792 0x454389cf001a 0x1ac02440b78092 0x230434388b4819f) (w 0x113c01788dc8233 0xd1c5e486970866 0xca408d402f8fbe 0x14e4017411b8092))))))) (q (q (q (q (q (q (w 0x86c4fd844c805f 0x47c03b80d68253 0xa0431780ad0156 0xc1418383670cc6) (w 0xbc19380790252 0x65436986cd0d76 0x1f7c001812501e6 0x14fc02480010d0e)) (q (w 0xbe10d825d0236 0x10e40ba80770a19 0x3141ae8171087e 0x1c5438480dd0282) (w 0xba40e086c1140a 0x1241b08129060e 0x1b4410f82250366 0x1b3c36581dd03ae))) (q (q (w 0x35e04680f3032a 0x3740a08fbb0189 0xc1c1748a05017e 0x2e40ee81d701e6) (w 0x1b4406b83270a72 0x3cc046819513d2 0x22fc49187e5051a 0x124000802f1212)) (q (w 0xbe07881110a7e 0x2e647e86871211 0x70450280431ab5 0x1f7c0018307015a) (w 0x1f9205fc21f0366 0x77405f868701ae 0xa0451e89e907e2 0x4a41828367190e)))) (q (q (q (w 0x263435d83730902 0x65436886d300f2 0x444326853f011a 0xc9c24e80b90232) (w 0x384c0248001096e 0x124000802f096e 0x3cc041402f81e2 0xa3470c40bf9c26)) (q (w 0x35e0468923122a 0xcc067802f003d 0x2dc0d481a1034e 0xbe05a80490436) (w 0x33e0688c351241 0x346024800102ed 0x17d45f28f35019e 0x1a5c2a8867d014e))) (q (q (w 0xaa4168861f027e 0xd2c62c8aa50106 0x3554002800d068e 0xbc4e28449062a) (w 0x2dc0d381a10352 0x86c12e80490002 0x1c5a017c0b50066 0x1dc23084251d26)) (q (w 0x3141ae817102ea 0x281438480dd0282 0x310c18381c10d82 0x8940d9804906c2) (w 0x75c3688687043e 0x1b3c36589e903ba 0x3cc0ca86d30d76 0x110451e4077811a))))) (q (q (q (q (w 0x43c0038095093a 0x1b1c353807705d2 0x2340ca89e90da2 0x1e946418ecd01e6) (w 0x6a434387c90fda 0x379c56781a70342 0x21bc43c886d0052 0x401783f510ee)) (q (w 0x89c11281b30092 0x20a014c0b50066 0x2ad4475402f834e 0x250c4988d5c8067) (w 0x4085885a80ef 0x298c03b40838092 0x2d6079801a814f 0x1a9c57482ef064e))) (q (q (w 0x404682650dd6 0xa7407880cf8092 0xaa41b48305069e 0xa469d81110502) (w 0x42e4e28a870092 0xa3c07980bf0f91 0x6a400f80f10e0e 0x44469d810b0342)) (q (w 0x1240008a87138a 0x2b2a085c2810052 0x63416783291b22 0x1122087c0490002) (w 0x6840d48315051e 0xa3c18a411f8092 0x32c11e8e1f03fe 0x294c16d820d01aa)))) (q (q (q (w 0x43c567811f06d2 0xa412e80490002 0x25aa065c10b0502 0x41b48a590192) (w 0x1122064c049001a 0x69c0d480bf0e0e 0x12400080d10192 0x133434b40c98502)) (q (w 0x63469d84b701ab 0x3477882df0192 0xa402480010196 0x3cc2064c10b000a) (w 0x11145e48c63001e 0x63402480011de2 0x32c22282ce8197 0x406489cf031a))) (q (q (w 0x326085825d0092 0x32e07e8f4b00e1 0x416783851d91 0x1252085c2db0092) (w 0x3dc19384b100c6 0x17243b886fd05de 0x257406c83230ac2 0x179c17d80b71f9a)) (q (w 0x2c144c181830812 0xc1415486351656 0x4421803305b6 0x273c198803f065e) (w 0x3cc01d40d98092 0x2ed41d78bff033a 0x125c24a86810a76 0x257c33e865b0cb2)))))) (q (q (q (q (q (w 0x6ac0048d8705f6 0xb44266800d09ae 0xfc06c8571059e 0x273c421832f0662) (w 0xaa4014825d0002 0x1241b382db06d6 0x361c54940098192 0xb44266810b001a)) (q (w 0xb6c0248001059e 0x1ac04a403b800a 0x2c140c1855105f6 0x1ae19786351656) (w 0x2341468c430fbd 0x34422480cf819e 0x69c182802900d6 0x3664c180490352))) (q (q (w 0xea085c1450685 0xd9c16d800901b2 0xaa412e804906d6 0x33c07840098192) (w 0x1240d381a90222 0xfc03f80828077 0xc1401d89cd0662 0xa4024836b06ce)) (q (w 0x2600480c90552 0xa3464180a51245 0x1ab203fc0f10d5a 0x124000808d1c26) (w 0x29628a86328107 0x1072064c977007d 0x3cc3e440cf811a 0x124042800c81b3)))) (q (q (q (w 0xd9c0d38336821f 0x47e024800106d6 0x4a600285151309 0x15da02ec3df00b9) (w 0x1a8468985cd07b2 0xad40ef81dd0ace 0x310c13486e10416 0x12f40e086b301e6)) (q (w 0x23f445987df0ed2 0xa3436786d3104a 0xa3c5a9824b06a6 0x6a418a8449019e) (w 0x3447ed8acf1f06 0xcbc1968811139e 0xa412e81c703f6 0xc1433486810012))) (q (q (w 0x33e024836b06ce 0x3b8c64182b70195 0x28da09bc02901fa 0x341a481b901da) (w 0x181443140ed8d02 0x3b407e81371dc6 0x154408f806b000e 0x179c33e88350a2a)) (q (w 0x260c00480290002 0x1a047c180cf06ce 0x4de024836b0352 0xa3477189350049) (w 0x12400088630f46 0x96004802904ba 0x1de46c5865b01d9 0xd1c408825312be))))) (q (q (q (q (w 0x1a040248f830002 0xf6c175809a8277 0x12f406585cb04d2 0x1b3c3698c830ed2) (w 0xa407e80711dc6 0x2fec1de82f88197 0x155c56d85ff020a 0xbd432d86590ae2)) (q (w 0x19f4170811f00d6 0x260c28a8a7502ce 0x1247c1836b06ce 0x316c3da40fd8d02) (w 0x1b4c25e80cb122e 0xa409b802500e2 0x3f40d486811f06 0xd9c1b581a70276))) (q (q (w 0x97406780090092 0x914155829080e3 0x6d447e878f10fe 0x172c1ef87748197) (w 0xa1447288a710ea 0x1da406586930c0a 0x75c0ee81950d9e 0x3cc62186ed0d5a)) (q (w 0xa41b081ad0146 0x12400088430066 0x33c182836b007e 0x1c44e78331088a) (w 0x26ea051c04906ce 0x1dc415b80071cfe 0x310c0238b291906 0x974051819d01e6)))) (q (q (q (w 0xcc1b583050012 0xcc401f80011086 0x1c40248367139e 0x29f409a8494808f) (w 0x257c026867d0cb6 0xd1c1a4881104a6 0x273c1988047001a 0x124000836700e2)) (q (w 0x11e340800904ba 0x152026cb9d068d 0x1c3c0a28c130f86 0xd0c30b813f0866) (w 0x6340038a6f056e 0x401989cf1086 0x1c04778862f0d02 0xa0413286e9140e))) (q (q (w 0x24023804d0052 0x1efa038c04904ba 0xc543f58d3b12b6 0x362051c0490002) (w 0x456788511a76 0x131413240cb8092 0x65406580290502 0x99437786ab0146)) (q (w 0x11c02680290502 0x1c47c1825d0012 0x20a023c6810092 0xa8c078821113a6) (w 0x9741a783690352 0x1244e28d3b0052 0x2dda038c281150e 0x68400f8f7516a6))))))))) (q (q (q (q (q (q (q (w 0x245a051ca870092 0x1dd2065c91d0d0e 0xe7417882ef03ae 0x12400080d3019f) (w 0x1564495816c81b3 0xc9c07ec4b70aba 0x237420a839501b2 0x124000887f0006)) (q (w 0x2a1c07e89c481b3 0xc9c07b80ce81fb 0x221405d839501fa 0x36434381570fca) (w 0x124000837107b6 0x2a1c05c8111138a 0x33e07880cb03ea 0x104c2e5860301f1))) (q (q (w 0x3641ef80ce81b3 0xc1406581f50052 0xa741a380a306d2 0x1c9c0388245049e) (w 0x1bbc3b486a70d56 0xa0413286e90dd6 0x34ec34080090052 0x11c5438049138a)) (q (w 0x2fc35580a280e3 0x413486ed0dde 0x2a1c08880290092 0x19bc3388db48147) (w 0x1c1568da6817f 0x15842d686590c4a 0xd2409f80bf0b92 0xe541ef877510fe)))) (q (q (q (w 0x248c0018ed50826 0xa3436588b30fbe 0x1ab439487710d9e 0xbac0fb8b29032a) (w 0x7540eb81df03ba 0x3c400f81b50146 0x6a40d0803b048a 0xd9c1b58305069e)) (q (w 0x7d469d80cb00e2 0x271408880b9150e 0x240148049008e 0x34c07b812c8077) (w 0x11e08880490002 0x1c63c786931449 0x3c201dc0970075 0x1a4c09240a3811a))) (q (q (w 0x1c205fc08d0f5e 0x33e024829d053e 0x29a069c36b0091 0x8143be83050c5e) (w 0x17342e483710c02 0x1dc37485750ed2 0x1de32689430ac6 0x1ab2053cec50b51)) (q (w 0x14405f803f01e6 0x1243208659019e 0x3bc4028c2810052 0x134537814500aa) (w 0x301206cc25d0012 0x19fc78d80cf0652 0x97402480510a52 0x3e606780be80a3))))) (q (q (q (q (w 0xfa07ec0490652 0x308c19386d5161a 0x304c07e8663093a 0x14402a80071d02) (w 0x15c405385b90b6e 0x97401d84b3031a 0x3e2028c0490002 0x27841ca80510c82)) (q (w 0x99413181d50b62 0x1c1425e86ab0e72 0x29c06c83430e06 0x29bc15b8077042e) (w 0xa0401d80290002 0x1340c68571000e 0x136024825d0012 0x28f419381ef03f1))) (q (q (w 0x149c25b84c70202 0x11428085230a2a 0x3c6c15181e1039e 0x41828363041a) (w 0x132028c0050092 0x1a0a026c03b03e2 0x6a03bc0050076 0xd0c19387051cee)) (q (w 0x12400081451d52 0x2ffc7798d38814f 0x5ec53e8bb50266 0x3adc030865b0cb2) (w 0x1a0c129895f0ae2 0x341a3810f0692 0x186024832f0002 0x366079820b022d)))) (q (q (q (w 0x3e6024853b1826 0x1a0a06cc0d90091 0xec042800701f2 0x2160248331007e) (w 0x37dc37a87010215 0x304a07ec0f7056e 0x10cc28084e31f82 0x4064b48b2b0d06)) (q (w 0x2a5c02a819d017d 0x40400382b701fa 0x29bc042832701ee 0x1dc038803f00c2) (w 0xc1419783290662 0x4026836b06ce 0x24014825d0092 0x5147a540098076))) (q (q (w 0x2cac61c8094809b 0x1ea030c0011f62 0x1ed203bc327096e 0x25f451e876d037e) (w 0x23ec45880290a46 0x34ec3ee8005122e 0x1ee00480330092 0x67c3da81a90271)) (q (w 0x34ec3ee807b01e6 0x23ec0198917000a 0xa402480091162 0x30ec74c81388013) (w 0x2162019c0050352 0x428a85270162 0x5ac012407b8092 0x974024800114f6)))))) (q (q (q (q (q (w 0xda40068050804b 0x106c26584b706d6 0x1c01287eb0342 0x1bbc355807b1656) (w 0xa412e8a7b18b6 0xcc3d1800510c6 0x442e88551086 0x8f2004c0090092)) (q (w 0x960e881cb039e 0xec03dc1f1139d 0xa340a140098012 0x26b434180830a6e) (w 0x684078803b0052 0x12454381a70352 0x20e069803b8012 0x12414e834f06d1))) (q (q (w 0x3ec26580de810b 0x48c35687e50163 0xa404280f10146 0x245438111138a) (w 0x37e04182810076 0x48c35680b10fbd 0x1a1c04280f10146 0x4444e2802901be)) (q (w 0xa0401d8009150e 0x10f409040098106 0x229403b80f70736 0x22b409482b703be) (w 0x1a042fc8119000e 0x21bc5298bf30c5a 0xdec1be800904ba 0x21541bc80170026)))) (q (q (q (w 0xe42009c0490002 0xdec1c08539096e 0x141d2800c802f 0xdec02480130232) (w 0x2f32009c7cf06ee 0xf4c10d836b04ae 0x183c0248a490686 0x1d143808153056e)) (q (w 0xd3c17786fb0dea 0x2415b82a7060a 0xa014c0470222 0x7dc68b803b8846) (w 0x2441408257047e 0x12440480f106d6 0x1de088800904ba 0x1dd450183dd0d3d))) (q (q (w 0x77415a82ab0b6a 0xdbc36980790362 0x2440c98ce51392 0x27c405c811101e2) (w 0x1dc6288083803e 0xc141a7824502a6 0x1c19d853f0092 0x16fa014c9f10052)) (q (w 0x397c0a884c70ad6 0x1de02481c90856 0x296a014c029054d 0xe0c095808b078e) (w 0x12dc57385590aba 0x66c3c1408b8a72 0x28c4024800106d2 0x1be40ef89808163))))) (q (q (q (q (w 0x2444de82ef03ee 0xd1c07882570552 0xa040428305069e 0x2c41b583690336) (w 0xc9c02380291a36 0x40888a310116 0xa600980090092 0x19dc61d854f00ad)) (q (w 0x1dc2bd85cf17f2 0x4506863503e2 0x26a02bc0050092 0x86c70980971566) (w 0x12dc51e8327006e 0x15c0038001093a 0x30ec02480330012 0xde0098029000a))) (q (q (w 0x297c0088e051e89 0x2402b80371496 0x4c019800514a2 0xde024825d0052) (w 0x17ac51e80c30ab1 0x2412e8049006e 0x4c01480051876 0x284028836a806f)) (q (w 0x1c12e803706d2 0x4c019800900ae 0xa44c180490052 0x28c428a86768053) (w 0x30aa01bc5810afe 0xcc2ac8d2f127e 0x12402b851506a2 0x1cda028c0370a6e)))) (q (q (q (w 0x3c424180911e7e 0x4e424e84190736 0x15e02485590ab6 0x10641cd809113b1) (w 0x131c3b68e3101e2 0x11c02b8a450a26 0x1440fb808b064e 0xa429b8ae7006e)) (q (w 0x4c00480490002 0x10640cc879a8053 0x2b9c61d80330fb6 0xc9c3ef8793000a) (w 0xa43ec87c70036 0x2402480010026 0x1c16c8e708027 0x87473c82ef067e))) (q (q (w 0x281c3538145024e 0x1b443e487db0e02 0x340eb81df0d9e 0x1ab44f48c030d0e) (w 0xc9c709808d051a 0x1e6c3df87df0f26 0x1f343eb801b0f82 0x242e180010f8e)) (q (w 0x1240d081a90c9a 0x3834716401b8026 0x15e42b980298c2a 0x2b9c0044033856e) (w 0x1fc08182f2806f 0x97400485f90966 0x15e08c80490002 0xadc116805b0825))))))) (q (q (q (q (q (q (w 0x1d5c3b383b70ad2 0xb5c35f86a50dca 0x1d6c4b782f305e2 0xc14382830d4e) (w 0x1bb436886d3104a 0x77c0ca868713d2 0x28c0fb80f301ae 0x242e180b901e2)) (q (w 0x3b401580d48007 0x26b408d81070a2a 0x974000800d096e 0x4c02481a10352) (w 0x4641828880b7 0x14b45c240778092 0x1dc15b80970722 0x193400d800300b6))) (q (q (w 0x1240d480370a7e 0x1fe25b80070026 0xe1c1e0852d025d 0xadc04b80b316e6) (w 0x2fdc00b800700ee 0x260c030807f096e 0x6c01b800300b6 0x14fc32680130352)) (q (w 0x5644a940858092 0x17ac2e88393031e 0x14542288ad10cfa 0x5c5fb807f010a) (w 0x1840d08001096e 0xc004805b1306 0x4c0d4801b006e 0x5e024853f0c9a)))) (q (q (q (w 0x113203fc5151d39 0x32244524085860a 0xa8c108812f0fe2 0x17b42f5808506ce) (w 0x12433d867d0c5e 0x244c1809704ba 0x19d404286628117 0x19940228a68810b)) (q (w 0x18bc098830506ce 0x14042a880850cf2 0xc9c709807f0116 0x18400382b7002e) (w 0x68412e80011306 0x6c001805b00ee 0x25c01b853f0c9a 0x12400981a90012))) (q (q (w 0x3c8430640178d06 0x3274207818907a6 0x86c0a280091666 0x21443d1828d051e) (w 0xde024800110be 0x18d41ad8a3d0129 0x37422180c4808b 0x1860a280ef0576)) (q (w 0x1de1a982b1067d 0x217a01bc583006d 0x25bc022803715ce 0x2d4c36986a9097a) (w 0x1fac53d805b10a2 0x217442a88630222 0x2412e8001002e 0x4c02481a10352))))) (q (q (q (q (w 0xae41ce81b6802f 0x47430983dd055a 0x91421e8a491912 0x5fc31b81d9000e) (w 0x199431785b70726 0x28c408881190672 0x27c40a3854b164e 0x281c4df81a1003e)) (q (w 0x1429b803d0d9e 0x1240008539064e 0x20c5ed8d1a806f 0xd3c22682450552) (w 0xc9c00d8009060a 0x28c08880010a72 0x14dc4f881470352 0x5c00281a1003e))) (q (q (w 0xd9a022c0130092 0x17bc4d78649047e 0x2412e8049039a 0xa8c1b3405b871a) (w 0x8d402b407f8092 0x1924154861d137a 0x1fc0e685ef00b6 0x11419c8037071a)) (q (w 0x2c9c03c86d10d4e 0x28c00f8003007a 0x152c1938e130222 0x5c29c80050a6e) (w 0x4c0d481a10036 0x97402480010c9a 0x2712001c53f0012 0x2712009c003000a)))) (q (q (q (w 0x54c63440178006 0x29d40688f3501e6 0x6e0bc830505c2 0xc1409f8c0b01a1) (w 0x6c567836713fe 0x6e001804f0092 0x2d5201bc003009d 0xbc431586fb0866)) (q (w 0xc9c1b4830505b6 0xc8201ec0490002 0x3845b7803d0ac2 0x2b3c02c80070c7a) (w 0x1274193800d01ee 0x353418a876d07c2 0x147c293897d1e6a 0x428085230a2a))) (q (q (w 0x240e881cd0026 0x6a400180d1006e 0x5c00d825d1596 0x28e472340378092) (w 0x15645448a670cf6 0x7440098003006e 0x6c12e8acb0352 0xc0328049002e)) (q (w 0x240098ae6802f 0x77c5738b6e8037 0x24009801701a2 0x384c4f440178006) (w 0x77c22480cd011a 0x2dbc140829d0aa2 0x19f4573836714b2 0x4c068823d0bda)))))) (q (q (q (q (q (w 0x40018017066e 0xc4e280090092 0x72400580488027 0x2482005c0030026) (w 0x65414686d10d3a 0x1124046814901e6 0x2dbc0ef800b0352 0x6c001804901a2)) (q (w 0x2f4a001c003009e 0x12c2ad8a671a5e 0x38c0248005034e 0x1940018025138a) (w 0x6bc193400b8012 0xa8c78d8d170cfa 0xdac12e80010502 0x3440d38b6f0016))) (q (q (w 0x12421b84490122 0xc01289c501c6 0x14573853f00ca 0xc69d8009138a) (w 0xca403840038092 0xf2c2f58a348017 0x190433086790cf6 0x3382009c0490652)) (q (w 0x25c0644017877e 0x32406c8c828037 0x20240bd80971746 0x19f432d803917fe) (w 0x304c5fc80d306ce 0x2a1c573821703be 0x400188430012 0x2a01bc1130092)))) (q (q (q (w 0xd9c005c049065e 0x12400180370073 0xae0158aec806f 0x1c01b8e83007d) (w 0xc54380490056 0xdc2f68038806f 0xc54380090092 0x19941088070806f)) (q (w 0x2c2588039985e 0x242bf85ed0bd6 0xf6001802d150e 0xe60058039150d) (w 0x184c06082ad036d 0x1d45908f050c2e 0x2ac07a804300e6 0x1ebc6bc8091015a))) (q (q (w 0x1504472881911da 0x281c35e87270e9e 0x98c37486ef137e 0x14ac2f180550436) (w 0x18bc33e85011812 0x7ec108807d0cc2 0x12ec03880cf007e 0x12742588013097e)) (q (w 0xb400589ef0072 0x210c0ef8009150e 0xa0402480010006 0x39c70f4043807a) (w 0x3fc1da8b85018e 0x1b4258852f0726 0x2f346bf83ff001e 0x2fe4127867d0c7e))))) (q (q (q (q (w 0x15bc02181cd039e 0xdc01e802b000e 0xb40248ae7042e 0xc6098009150e) (w 0xf4c57d8a6e801f 0x1b3c5e680a9137e 0x25c35681950436 0x19f43208501019e)) (q (w 0x24543825d0cf2 0x124000884301e6 0xf41408003007e 0xc12e801d1826) (w 0x135a015c00f00c6 0x3e45378037846a 0x1c01583670016 0x3c00e8063007e))) (q (q (w 0x4421800904ba 0xda007c0030092 0x765fc86350002 0x29bc6458e770df5) (w 0x1c28e8055003a 0x2fe42f686350cfa 0xc14198800b007e 0x85c0ef8a8706ce)) (q (w 0x3c29d800915ce 0x12400080031086 0xed4063801a803b 0xe41278bcd09d2) (w 0x2c144ce851b0976 0x74140803d0cfa 0x2b9c10b81df1306 0x4421800f0a76)))) (q (q (w 0xc543802d0092 0x1a4c072400f8012 0xa0414e807d013a 0x3c193800304ba) (w 0x287a00dc0490002 0x6c00ec367060a 0x29bc00083271086 0x18d4003800f001a)) (q (w 0x19f428e805517f2 0x2a1c02480090bda 0x61c00e401b8006 0x147402a801b15ce) (w 0x29bc00083271086 0x17b433e800f001a 0x245fc8635000e 0x6e0018a870092))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,1843247),(2,16980386015),(3,1982578),(4,1916975),(5,136904231559340),(6,139102583791803),(7,16711868463),(8,1026919682631073931),(9,76473745627645273978716341),(10,1026919682631073939),(11,8671014676765196492966),(12,1139528366422450351),(13,136903895916591),(15,16912711708),(18,2031845),(19,8560262142083443318919),(20,287236849347349725430382043161),(22,1835203),(23,8302003213204605640728),(24,71939572589096243238879400),(25,4243206032954845536281),(28,1121519467014529196),(29,6443114513),(31,15033630744),(32,981884784526180375),(35,138548666359831),(36,192),(38,1292565532004139037),(39,16644243480),(40,76473745627643624845492384),(41,4612203964823819755545),(42,15033663516),(46,126034464487222344247509003),(47,39216972504261784159046697335961813135),(48,127243685675436677464793107),(50,2031811),(51,1071953480082833547),(52,1504261105521393681),(53,42041886288398863412389444197633392801),(55,8707854109071897878667),(56,123157383315624),(59,11585073224685896048666),(61,16980574446),(68,75263934269716972233416865),(73,1032518465439183130984138104887),(76,41377150563860529081978726993251459258),(79,9187577560622870315190),(82,1139534415481421978),(83,557118959036534512130030125085),(90,1013428123859345431),(91,1053965470657757345),(92,2064485),(93,1135035763588563019),(94,1094503917571063974),(95,123154966372367),(101,16913350762),(104,2031670),(105,1441952),(108,6493771877934648713241),(116,995345550931083286),(118,626469901239877692964444979356),(120,16912613392),(134,117659959230615),(136,2064438),(138,119860794843279),(139,1288079525166899225),(140,2064579),(143,1117016414727045288),(148,139103322202307),(158,3948013103322346209294),(166,1288149352678916118),(167,139104530284725),(178,119859250954395),(188,1507504),(198,1139547611231764657),(199,1013430877135913114),(205,1121521664494231712),(210,4243016879570331869206),(213,1139513522142937256),(219,29922832695026112912244742),(221,873792345753075846),(233,107214464712872),(244,9187528013879472496808),(245,8633895967399822975030),(250,2064481),(251,16913317990),(256,139103993340079),(261,86747548793258855467769878),(263,145657968881034064474700805100757015912454),(267,15436873830),(272,1134986279256670234),(285,1062978716488294539),(286,136351522848936),(289,1053944578930204810),(294,67103500542408130997485714),(325,69293554643706700057063938193233428509),(374,117657945169943),(378,139104932815061),(391,1094495670428688586),(393,2434136759790973803798492227059736),(394,16644276252),(403,14362787926),(422,616566079062971041391935086764),(423,16912949420),(439,4496506894),(465,1288131758479073302),(525,8302034753247350628509),(533,1121529913448865973),(539,136349106307153),(546,139104932937909),(547,67708074123674889355853998),(548,16644177936),(553,138550546104488),(556,1089988771796639890),(561,921139219441970303187357696050),(600,9187505488733838868674),(618,819754099772031030),(633,981883686357368922),(652,1026926829993549984),(734,626472924439766858985140256943),(735,128108541313192),(761,138554371817644),(762,130307833036972),(803,1117027414004367540),(814,837768498281513018),(850,15089887040847405711394),(851,3449143),(853,3514655),(875,3547423),(894,3547447),(896,3416379),(934,1053941280395296874),(937,15705358563),(954,2028404386284037923462673126735878),(955,16040878255),(956,1116994424628682904),(969,16912678936),(976,1425454),(1012,463918595743883281),(1029,72241435275770306198257839),(1057,15033876534),(1177,157236270161942),(1190,1932094823784398907),(1193,999917328803635350),(1199,139104596893867),(1204,1139547611231568050),(1207,3481935),(1214,9335079445721964413122),(1217,2072805),(1222,3449175),(1229,106114617548960),(1238,15973753047),(1247,3416411),(1250,2064632),(1255,2031840),(1261,396364600662237198),(1272,16913219674),(1281,16616688715103144019930474951534026758),(1283,3416435),(1286,9335174031210683580598),(1295,4243142982560129671197),(1296,11585073225236054728730),(1304,2064613),(1309,564568668109027016408521334934),(1310,9187505493132019597506),(1335,15033909306),(1338,139104597319899),(1346,19193315345),(1347,2064608),(1355,252231819058135054),(1362,134702725243050),(1363,157234122432534),(1375,1504258905759424519),(1383,16644522042),(1395,15772475614),(1400,1026919682966642856),(1410,139104933011692),(1414,1288079524898250777),(1429,139104933011676),(1449,157234122432526),(1463,16644882534),(1468,1121529913046163637),(1478,1396214294534086678),(1488,73753441181594520896553131),(1492,1666447868389384242),(1494,599233709365912283561411625098),(1495,599233709365916789913845137612),(1528,9335174031210347692209),(1532,139104597401773),(1537,157236001693710),(1538,106115221397649),(1543,1288079527045980215),(1545,15034171482),(1552,12618090910408166268950),(1559,1139547609419415733),(1565,626472923923402159352547131552),(1569,252231819058159630),(1571,139104530301109),(1588,252231818252861462),(1593,71939498851661743459262606),(1602,111829918476942290041921591),(1609,414381199000289302),(1614,62127104802833),(1619,138555176984791),(1627,8781704123665549222057),(1632,139104597393580),(1637,15772401839),(1640,9003105614084372316335),(1646,9187505475537685807239),(1677,16912957498),(1690,106115221545133),(1693,136904298733721),(1698,15503966383),(1712,71939831077705953421156518),(1716,76473745663674068514472104),(1719,1135033558256771143),(1728,127008694296751),(1738,124806650757288),(1749,136902151102633),(1769,9335169527061232910508),(1778,1058470170803429546),(1787,11437499272096421175318),(1791,810742502202212376),(1794,1026919682631098536),(1799,1139547611231748280),(1801,117659959230487),(1814,1288061932712206361),(1835,123708011643037),(1838,1139547609419489461),(1839,1121529912375124149),(1845,123708011618457),(1847,139102986379445),(1848,4125806661722910743014263376384913609589063714),(1852,9335174031210683621558),(1853,11437850617188719050774),(1859,1121530462734917785),(1912,139104597393585),(1923,810742502202245148),(1946,16644784218),(1965,8633913981798332457018),(1968,76170813101849437205921880),(1985,9335106467319795687581),(2010,104581381609640741120475162),(2011,999917878961627271),(2016,414381199000559638),(2029,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1640691 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10f4642894d0f01 0x1c280801b1826 0x17b431786350cfa 0xc9c004884317f2) (w 0x3c0068a6f0002 0x6e0018049150e 0x3ec21e80e90125 0x7660786cf02a6)) (q (w 0xc9a015ce7917e1 0xac0038037803a 0xc9c00e8842807b 0x3c0068a6f0002) (w 0xc6098049150e 0x1d8436b8c0e803b 0x15842d981df0b1a 0x39e45068e0f042e))) (q (q (w 0x210c609801d000e 0x29bc00083270012 0x124543800f001a 0x76001801b0016) (w 0x4004802b06cd 0x6c0058049150e 0x301402a40438006 0x29bc6018aa7017e)) (q (w 0x6c0058a87001a 0xc9c001884301f6 0x1aac0248001001e 0xc9c07d82f30df6) (w 0x29bc0218007056e 0x210c543800f001a 0x10e02480010006 0x4421821703be)))) (q (q (q (w 0x5a022c0490006 0xbd401c84470b6e 0x3c12e804906ce 0x10c0ea801b0016) (w 0x2a1c004804515ce 0xc4e7801d0006 0x10041878f348007 0x374c079808f027a)) (q (w 0x10dc22483150bea 0x1ec2fd8fdb01a2 0xbc33e867b05c2 0x6840d4853f0032) (w 0x273c1b581a70ef2 0xc3d083670002 0xc3c32340098092 0xe3420083271e6a))) (q (q (w 0x3cc04787e9027a 0xc542fa8b6f05c2 0x34402784370892 0x17ec660867d1fb6) (w 0x6840d4853f0bfa 0x273c1b581a70ef2 0xc3d083670002 0x332c65b400f8092)) (q (w 0x1e841b38005023e 0x244e780490006 0x1241b38e6f001e 0xb845d08c468013) (w 0x36c01381ba801f 0x3c08f80eb042a 0x90c086806512fa 0x9f40338279135a))))) (q (q (q (q (w 0x147c2a880010ef2 0x324c21980250aa6 0x51c63481d50a02 0xadc00381650552) (w 0x1b4435382ef159e 0x2428a8f35161a 0xd9c18281a1062a 0xdac0d3804f01e6)) (q (w 0x273c02480030f42 0x1ddc316400f81a2 0x2b3c15b8007001e 0x51c2808c930866) (w 0x1b4435382ef0552 0x2428a8f35161a 0xd9c18281a1062a 0xdac0d3804f01e6))) (q (q (w 0x34402480030f42 0x3b44d6400f939e 0xbbc154800f0032 0x3cc58686d10d4e) (w 0x34402783151e6a 0x68400485510a2a 0xd9c1b58305034e 0x273c02480030f42)) (q (w 0x9b45528ef08013 0xa5c11e807b0bf6 0xc3d080090526 0x158c014400f8092) (w 0xc543178007056e 0x3e0c7788fdb029e 0x142fe85fb16de 0x8f4735804f01a2)))) (q (q (q (w 0x2b3c4e78293052e 0xc3d08009001e 0x105a004c07b0092 0x17140db80210046) (w 0x18435287850516 0x1b4c4b7864d0066 0x6cc510835500ee 0x1b3c38083430452)) (q (w 0xbcc6fb81fd028e 0xcec0a686d10d4e 0x3e15b816b09b2 0x7f400787d70625) (w 0x37dc17983550366 0x1a9c510834300ee 0x53436786d10e02 0x1364326804906c2))) (q (q (w 0xadc19d816b028e 0x5e05a82ec801f 0x127425b8c21064d 0x39740d5865c8033) (w 0x3c368898d0032 0x19a400081470322 0x63400382931b56 0x1e840048d3b002e)) (q (w 0x106a007c0490006 0x36ac72e8f070a4e 0x12400187a10012 0x24cc32e401b800a) (w 0x3439d86d7088a 0x3c00d84b70032 0xa4c6d58001002e 0x2469d818d000e)))))) (q (q (q (q (q (w 0x3e02480030f42 0xca41b481a103d5 0xa4c6d5800109aa 0xc3d080090536) (w 0x11143a640198092 0xa4c6d58019001e 0x2402480030f42 0x36ac2228070801f)) (q (w 0x3c00187a10526 0x29ba007c0490012 0x1e8430780d90b7a 0x12400088430006) (w 0x1a9c5c689688033 0x45c7e086d10866 0x257c28080b714de 0x6400386351656))) (q (q (w 0x1c4421803f01e6 0xca41828dab0002 0xdac00483670662 0x12400187a1001e) (w 0xca44c1806a8033 0x3d6a00dc0490012 0xcc400b83a30416 0x6c2de80070352)) (q (w 0x684004800106ce 0x1e84007836b0032 0x6840f580490006 0x3c1b580190352) (w 0x38b2007c0490002 0x10443987d30416 0x12400088590fea 0x3edc01a82768033)))) (q (q (q (w 0x202c4a984510212 0x94c2ab8393175e 0xbd433e865b0be2 0x64094851514ea) (w 0xa4c00d85bd000e 0x34ec00780011336 0x1a0c7c189830012 0x1402480030f42)) (q (w 0x145451d818e8033 0x196c0b08109175a 0x546b484f30c7e 0x33740d58cc10022) (w 0x3c6d580010032 0x2422289831a76 0x12400187a11f06 0x281c5d44019800a))) (q (q (w 0x1c36780a5056e 0x13cc716862f02c2 0x330400880151ad2 0x37fc26a8f070cba) (w 0x3e0c00c8d350356 0x36ac0008983088a 0x2469d8005001e 0x4602480030f42)) (q (w 0x2c141548cd11ac1 0x1c0ea82ef0c6a 0x1b441058c690d4e 0xb45378e2d028a) (w 0xfc07983050526 0x11140388d350662 0x210c00187a11b56 0x12400080090022))))) (q (q (q (q (w 0x1e8411780b68033 0x10cc405401b8006 0x21c503827b0c2e 0xadc6fb8c430dea) (w 0x1c31785f104a6 0x1474595867b0cfa 0x6c537801900aa 0xc14198803f01e6)) (q (w 0x1c44cd82931a6a 0x210c0168c13088a 0x36ac000800f0022 0x12400480030f42) (w 0x30ec0288114801f 0x38141b180051bca 0x2c6ca81d318e6 0x246d58329069a))) (q (q (w 0xc3d085fb0092 0x1972005c00f1306 0x135427989ad006e 0x17ec6d580710356) (w 0x1e841b3802b000e 0x3c004800b0006 0x1e82008c0490002 0x6600780030402)) (q (w 0x210c007803d06cd 0x1240048c130002 0x762588c2e8037 0x74006801b14dd) (w 0x19e42f58019005a 0x12400480110c82 0x36005800f1306 0x260c0048013185d)))) (q (q (q (w 0x190453a802d001e 0x4600680090016 0x68428a84590499 0x6ac00a8005135a) (w 0x3417a801100e2 0x2c1b383690056 0x1240048dab0002 0x260c00187a10bf6)) (q (w 0xffc0404005801e 0x178433e8181015e 0x17b413d825b0476 0x144cd82930462) (w 0xc3d0800f0bf6 0xaa466840058092 0x2e00289c48013 0xa6c07881f50075))) (q (q (w 0x1402480030f42 0x1b443538e7a801b 0x8a402e400f832a 0xad41b787751406) (w 0x78c68d81450556 0xaa4178834703b6 0x1b4454b86a7036a 0x32c542808f0d9e)) (q (w 0xcbc12280310bf6 0x1e840008305069e 0x69c00b80b90006 0x2c0d0801f0222) (w 0x12406981a901e2 0xd9c00281f7150e 0x21c00740118092 0x69c00b81d504f6))))))) (q (q (q (q (q (q (w 0x442fe82790222 0x2a1c06980030f42 0x1a0a007c049000a 0x69468d40118a96) (w 0x4e0d08089003e 0xda425b8007002e 0x4332842b1a76 0xd3c0888a870016)) (q (w 0xa5c002829308a6 0xc3d08049001e 0xc00987a0802b 0x425b8e130222) (w 0x2c54384cb0092 0xa4c1a78369000a 0x1400187a1001e 0x3403440138092))) (q (q (w 0x32c49986d312de 0x2de404f89f11a36 0x384c00980071b02 0x2a1c25b86570996) (w 0x3c414b829308a6 0xc3d080050536 0x165c0248001001e 0x3600581d5002a)) (q (w 0x4e00281a50221 0x7c0098aa51a35 0x34ec1b480170342 0x3472f8663000e) (w 0xd3c0888a8703aa 0xa5c002829308a6 0xc3d08049001e 0x26b4044400d8016)))) (q (q (q (w 0x2a1c0008369002b 0x3c0028293069e 0xc3d085fd0092 0x171411040198016) (w 0x1a94738878508c6 0x14c510834306aa 0x2e4005864d028a 0xa5c149845305aa)) (q (w 0x6468d82b70b06 0xa6c3c98111000e 0xc3d08049001e 0x2a1a00dc1b1000a) (w 0x14149834f1cae 0xc3d08049001e 0xbcc0fe801a803b 0x1a9c50382b7152e))) (q (q (w 0x1b3c3808d3b0da2 0x3413f808716a6 0x7400f81110bfa 0x2a1c00380191a36) (w 0xc3d0800b000a 0x2c69d80170092 0x1240028111150e 0x15442aa805e8033)) (q (w 0x46451e834f06d2 0xe5405e85f31462 0xa6c6c0879313b6 0x3413f8087003a) (w 0x127431c8e870bfa 0x2a1c72f84b7064e 0xa4c229800b0002 0x1e84024800f052e))))) (q (q (q (q (w 0x3600280190006 0x2c21581e91cbd 0x141498453150e 0x1e84024800f052e) (w 0x3d8200cc00d0006 0xda40448d1b00a6 0x127425b84cb0f26 0x444543800b0002)) (q (w 0x7400f8293069e 0x1e84024800f0536 0x1c00680050006 0x162464e401b8032) (w 0xd54352878508c6 0x248c3808a071442 0x14c36781b103b6 0xadc55381450026))) (q (q (w 0x3c405c800b0c9a 0x7c22982d50536 0x6400381f7003a 0x3c149800d052e) (w 0x1e4c02480030f42 0x140888a87002e 0x346c5528662801b 0x2a1c0058d3b001a)) (q (w 0x141498453069e 0x12400782970036 0x2a9a006c0030f42 0x3410d82b7009a) (w 0x3c00a8d1a801f 0x2bc41368e5f000e 0x7c6d5800106ce 0x28c40cd80170342)))) (q (q (q (w 0x2c5438d3b001a 0x44402480030f42 0x2afc1074013800a 0x10646a2822103ee) (w 0x6a407880b90aae 0xc1463480a7048a 0xd5c45f86d312de 0x2a9c36787010682)) (q (w 0x5140888d3b002e 0x7c10d82310196 0x2c518819b0342 0x8bc68d8a870092) (w 0x1e840068013069e 0x88200ac0050006 0x1454385370176 0x1d4c04c83268033))) (q (q (w 0x3ed464e8d811ade 0x1c4df80f10002 0x542808923001e 0x1c041a083570032) (w 0x44400b8aa70d9e 0x8bc68d81450436 0xd3c11881a1003e 0x28c40cd81a90026)) (q (w 0x145438d3b001a 0x12400187a10016 0xca400885188027 0x145438a3102f2) (w 0x124009800d0016 0x90c2f9806e8023 0x15442aa808915ce 0x10ac2df819b0a96)))))) (q (q (q (w 0x28c47028a3d098e 0xa5c1498a870232 0x12400187a10002 0x4c006800b000a) (w 0x196c00482ee802b 0x1cec37e8179060a 0xe6c26580470906 0x7dc54381190222)) (q (w 0xc9c00a80110bfa 0xc3d080490002 0x4c24e800b000a 0x4c0058005194e) (w 0x68450f801e8013 0xca411785191a36 0xc9c0bc8305069e 0x2a1c0888a31096e))) (q (q (w 0x12400187a10002 0x4c006800b000a 0x7a008c009000e 0x2400381a1001e) (w 0xc9c26580470222 0x2c0098a87096e 0xda400280490002 0x44149834f1a36)) (q (w 0x1402480030f42 0x1c044819a800f 0x4c5438a31096e 0x1e84002800b001a) (w 0x2480010006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h94 h95 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3958,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z974 18),(R u98 Z1937 98),(R u64 Z2870 64)⟩,⟨⟨(R Z295 u66 66),Z4062,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1182,(R (R Z2193 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3591⟩,⟨Z712,(R u98 Z1730 98),(R u98 (R u82 Z2587 82) 98),Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1033,(R u39 Z2020 39),Z2958⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4081,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1230 u120 120),Z2229,Z3325⟩,⟨⟨(R Z586 u16 16),(R Z4163 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1428,Z2368,Z3682⟩,⟨Z819,Z1770,Z2633,Z3900⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z1072,Z2080,Z3004⟩,⟨⟨(R u1 Z423 1),Z4102,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,Z2261,Z3405⟩,⟨(R u15 Z619 15),(R (R Z1471 u31 31) u61 61),(R (R Z2457 u16 16) u47 47),Z3737⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R Z2699 u120 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4045,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1150 u31 31),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3495⟩,⟨(R Z665 u79 79),Z1606,Z2488,Z3792⟩,⟨Z936,Z1877,(R Z2750 u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R u98 Z1948 98),(R u64 Z2877 64)⟩,⟨⟨(R u39 Z304 39),Z4066,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1190,Z2200,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R Z559 u79 79),Z4151,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1402,Z2339,Z3602⟩,⟨(R Z722 u94 94),(R u98 Z1736 98),Z2610,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4011,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1043,Z2037,(R Z2962 u123 123)⟩,⟨⟨(R Z374 u16 16),Z4086,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1235,Z2239,Z3335⟩,⟨⟨(R Z591 u16 16),Z4167,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1433,Z2374,Z3688⟩,⟨Z823,Z1792,(R Z2642 u123 123),Z3905⟩⟩,⟨⟨⟨Z185,(R Z4030 u120 120),Z185,Z185⟩,(R u18 Z1083 18),Z2093,Z3016⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,Z2267,Z3437⟩,⟨Z628,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2466,Z3745⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4049,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3177⟩,⟨⟨(R Z510 u66 66),Z4135,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1343,Z2307,Z3538⟩,⟨(R Z670 u79 79),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2513,Z3803⟩,⟨Z951,(R Z1899 u103 103),Z2779,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3992,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2932⟩,⟨⟨(R u39 Z310 39),Z4071,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1208,Z2209,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z564 u79 79),Z4155,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1416,Z2356,Z3633⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,(R (R Z2060 u103 103) u120 120),Z2971⟩,⟨⟨Z393,Z4094,Z393,Z393⟩,Z1242,Z2252,Z3352⟩,⟨Z601,Z1439,Z2378,Z3715⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1798 u103 103),(R Z2646 u123 123),Z3911⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4034,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),Z2103,(R u64 Z3089 64)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1285,Z2272,Z3463⟩,⟨(R u15 Z633 15),Z1503,Z2474,Z3763⟩,⟨(R u82 Z914 82),Z1850,Z2729,Z3929⟩⟩,⟨⟨⟨Z244,Z4054,Z244,Z244⟩,Z1167,(R u98 Z2158 98),(R u64 Z3192 64)⟩,⟨⟨(R u15 Z517 15),Z4139,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1366 u31 31) u59 59),Z2315,Z3543⟩,⟨(R Z692 u16 16),(R u34 (R u1 Z1666 1) 34),Z2539,Z3809⟩,⟨Z963,Z1905,Z2799,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3999,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1021,Z2011,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z329,(R Z4075 u120 120),Z329,Z329⟩,Z1214,(R Z2221 u123 123),(R u64 Z3290 64)⟩,⟨⟨Z579,Z4159,Z579,Z579⟩,Z1424,Z2361,Z3641⟩,⟨Z815,(R u39 Z1752 39),Z2626,Z3892⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4019,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1064,Z2068,Z2995⟩,⟨⟨Z402,Z4098,Z402,Z402⟩,Z1251,Z2256,Z3392⟩,⟨Z614,Z1446,(R u127 Z2414 127),Z3722⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),Z2682,Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),Z2114,Z3112⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),Z2276,Z3488⟩,⟨Z653,Z1519,(R Z2484 u128 128),Z3786⟩,⟨Z924,Z1862,Z2739,Z3933⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4058,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1177 u95 95),Z2170,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z530 15),Z4143,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1375,Z2324,Z3577⟩,⟨(R Z697 u16 16),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨Z967,(R u34 Z1916 34),(R u127 Z2843 127),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3959,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z981 18),(R u98 Z1942 98),(R u64 Z2873 64)⟩,⟨⟨(R Z296 u66 66),Z4063,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1185,(R (R Z2195 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z548,Z4148,Z548,Z548⟩,(R (R Z1393 u95 95) u123 123),Z2333,Z3594⟩,⟨(R Z718 u94 94),(R u98 Z1731 98),Z2594,Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u39 Z2021 39),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,(R Z1231 u120 120),Z2230,Z3327⟩,⟨⟨(R Z587 u16 16),(R Z4164 u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1429,Z2369,Z3683⟩,⟨Z820,Z1780,Z2636,Z3901⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,Z1074,Z2083,Z3007⟩,⟨⟨(R u1 Z426 1),Z4114,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,Z2262,Z3432⟩,⟨(R u15 Z620 15),(R (R Z1473 u31 31) u61 61),Z2462,Z3738⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),Z2700,Z3921⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4046 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,(R u82 Z1334 82),Z2303,Z3496⟩,⟨(R Z666 u79 79),Z1649,Z2499,Z3794⟩,⟨Z937,Z1886,(R Z2751 u125 125),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R u64 Z2879 64)⟩,⟨⟨(R u39 Z307 39),Z4068,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1191,Z2203,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R Z560 u79 79),Z4152,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1404,Z2348,Z3613⟩,⟨(R Z723 u94 94),(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,Z2052,(R Z2963 u125 125)⟩,⟨⟨(R Z377 u16 16),Z4090,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1236,Z2242,Z3337⟩,⟨Z594,Z1436,Z2375,Z3691⟩,⟨(R Z824 u79 79),(R Z1793 u103 103),Z2643,Z3907⟩⟩,⟨⟨⟨Z187,Z4031,Z187,Z187⟩,(R u18 Z1087 18),Z2094,Z3017⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,Z2268,Z3452⟩,⟨(R u15 Z630 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2468,Z3747⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4050,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R u98 Z2151 98),(R u64 Z3188 64)⟩,⟨⟨(R Z511 u66 66),Z4136,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1355,Z2309,Z3539⟩,⟨Z671,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2525,Z3805⟩,⟨Z952,(R Z1900 u103 103),Z2787,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3995,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1010 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4072,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1210,(R Z2217 u123 123),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,Z1420,Z2357,Z3635⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),Z2621,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,Z2064,Z2991⟩,⟨⟨Z399,(R Z4095 u120 120),Z399,Z399⟩,Z1245,Z2253,Z3363⟩,⟨Z604,Z1440,Z2379,Z3718⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2647,Z3912⟩⟩,⟨⟨⟨Z194,Z4035,Z194,Z194⟩,(R u82 Z1109 82),Z2106,(R u64 Z3090 64)⟩,⟨⟨(R u65 Z447 65),Z4123,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1286,Z2273,Z3464⟩,⟨(R u15 Z634 15),Z1506,Z2476,Z3765⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2730,Z3930⟩⟩,⟨⟨⟨Z249,Z4055,Z249,Z249⟩,Z1168,(R u98 Z2160 98),(R u64 Z3193 64)⟩,⟨⟨(R u15 Z518 15),Z4140,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1367 u31 31) u59 59),Z2317,Z3547⟩,⟨(R Z693 u16 16),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨Z964,(R u34 Z1906 34),(R Z2801 u120 120),Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z1023,(R u39 Z2015 39),Z2946⟩,⟨⟨Z332,Z4076,Z332,Z332⟩,Z1216,(R Z2222 u123 123),Z3317⟩,⟨⟨Z580,Z4160,Z580,Z580⟩,Z1425,Z2363,Z3651⟩,⟨Z816,(R u39 Z1763 39),Z2627,Z3895⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,Z1065,Z2070,Z2997⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,Z1254,Z2257,Z3395⟩,⟨Z616,Z1447,(R u127 Z2420 127),Z3724⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2693,Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4041,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1126 u94 94),Z2115,Z3113⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3489⟩,⟨Z654,Z1520,(R Z2485 u128 128),Z3787⟩,⟨Z926,(R u39 Z1866 39),Z2742,Z3934⟩⟩,⟨⟨⟨Z281,Z4059,Z281,Z281⟩,(R Z1179 u95 95),Z2172,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z531 15),Z4144,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1381,(R Z2325 u125 125),Z3578⟩,⟨Z701,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨Z970,(R u34 Z1917 34),(R u127 Z2847 127),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),(R u98 Z1943 98),(R u64 Z2874 64)⟩,⟨⟨(R Z298 u66 66),Z4064,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1186,(R (R Z2196 u47 47) u59 59),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,Z1394,Z2336,Z3595⟩,⟨(R Z720 u94 94),(R u98 Z1732 98),Z2597,Z3849⟩⟩,⟨⟨⟨Z113,(R Z4009 u120 120),Z113,Z113⟩,Z1038,Z2027,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z366,Z4084,Z366,Z366⟩,(R Z1232 u120 120),Z2232,Z3328⟩,⟨⟨(R Z588 u16 16),Z4165,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1430,Z2370,Z3684⟩,⟨Z821,Z1781,Z2639,Z3902⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4028,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1076,Z2089,Z3010⟩,⟨⟨Z429,Z4115,Z429,Z429⟩,Z1273,Z2265,Z3433⟩,⟨(R u15 Z621 15),Z1490,Z2463,Z3739⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2719,Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4047,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),Z2140,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4133,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1337 u94 94),Z2304,Z3521⟩,⟨(R Z667 u79 79),(R (R Z1653 u94 94) u95 95),Z2511,Z3799⟩,⟨Z948,Z1887,(R Z2752 u125 125),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),Z1955,(R Z2882 u55 55)⟩,⟨⟨(R u15 Z308 15),Z4069,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1192,Z2205,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R Z561 u79 79),Z4153,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1410,Z2350,Z3620⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1048,Z2055,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z378 u16 16),Z4092,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1239,Z2244,Z3339⟩,⟨Z597,Z1437,Z2376,Z3697⟩,⟨(R Z825 u79 79),(R Z1794 u103 103),(R Z2644 u123 123),Z3908⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4032,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1094 18),Z2096,Z3071⟩,⟨⟨(R u65 Z441 65),(R Z4120 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1282,Z2269,Z3460⟩,⟨(R u15 Z631 15),(R (R Z1498 u94 94) u125 125),Z2470,Z3756⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4051,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1159,(R u98 Z2154 98),(R u64 Z3190 64)⟩,⟨⟨Z512,(R Z4137 u120 120),Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),Z2311,Z3540⟩,⟨Z689,(R (R Z1657 u95 95) u128 128),Z2537,Z3806⟩,⟨Z960,(R Z1901 u103 103),Z2788,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4073,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1211,(R Z2219 u123 123),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z568,Z4157,Z568,Z568⟩,Z1421,Z2358,Z3637⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1746,Z2623,Z3890⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,Z2065,Z2992⟩,⟨⟨Z400,(R Z4096 u120 120),Z400,Z400⟩,Z1247,Z2254,Z3366⟩,⟨Z612,Z1441,Z2380,Z3719⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2673,Z3913⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4037,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1114 82),Z2111,(R Z3095 u59 59)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2274,Z3465⟩,⟨Z650,Z1508,Z2479,Z3773⟩,⟨Z917,(R u39 Z1854 39),Z2733,Z3931⟩⟩,⟨⟨⟨Z261,Z4056,Z261,Z261⟩,Z1171,(R u98 Z2161 98),Z3220⟩,⟨⟨(R u15 Z519 15),Z4141,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1369,Z2320,Z3574⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨Z965,(R u34 Z1911 34),(R Z2802 u120 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4004,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,(R u39 Z2018 39),Z2947⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4077,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1222,Z2223,Z3318⟩,⟨⟨Z581,Z4161,Z581,Z581⟩,Z1426,Z2365,Z3665⟩,⟨Z817,(R u39 Z1764 39),Z2630,Z3896⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,Z1069,Z2076,Z2998⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,Z1262,Z2258,Z3397⟩,⟨Z617,Z1464,(R (R Z2430 u79 79) u103 103),Z3729⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R Z2695 u120 120),Z3917⟩⟩,⟨⟨⟨Z218,Z4043,Z218,Z218⟩,Z1129,Z2117,Z3117⟩,⟨⟨Z460,(R Z4129 u120 120),Z460,Z460⟩,(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3491⟩,⟨Z663,Z1522,(R Z2486 u128 128),Z3789⟩,⟨Z934,(R u39 Z1867 39),(R Z2747 u125 125),Z3935⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R Z1180 u95 95),Z2185,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z541,(R Z4145 u120 120),Z541,Z541⟩,(R (R Z1389 u95 95) u123 123),(R Z2326 u125 125),Z3579⟩,⟨Z704,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R u127 Z2850 127),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3982,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R u98 Z1944 98),(R u64 Z2876 64)⟩,⟨⟨Z300,Z4065,Z300,Z300⟩,Z1188,Z2197,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z558,Z4150,Z558,Z558⟩,Z1397,Z2338,Z3596⟩,⟨(R Z721 u94 94),(R u98 Z1735 98),Z2604,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4010 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,Z2030,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z372,Z4085,Z372,Z372⟩,(R Z1233 u120 120),Z2233,Z3333⟩,⟨⟨(R Z590 u16 16),Z4166,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1432,Z2371,Z3686⟩,⟨Z822,Z1782,(R Z2641 u123 123),Z3903⟩⟩,⟨⟨⟨Z184,Z4029,Z184,Z184⟩,(R u18 Z1082 18),Z2091,Z3015⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1274,Z2266,Z3434⟩,⟨(R u15 Z622 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2465,Z3741⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4134,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2306,Z3524⟩,⟨(R Z668 u79 79),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2512,Z3800⟩,⟨Z950,Z1898,Z2753,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u39 Z1959 39),Z2912⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4070,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1202,Z2207,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z563 u79 79),(R Z4154 u120 120),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1414,Z2355,Z3632⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,(R (R Z2058 u103 103) u120 120),Z2965⟩,⟨⟨Z381,Z4093,Z381,Z381⟩,Z1241,Z2250,Z3343⟩,⟨Z598,Z1438,Z2377,Z3707⟩,⟨(R Z826 u79 79),(R Z1795 u103 103),(R Z2645 u123 123),Z3909⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4033,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z2102,(R u64 Z3088 64)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1283,Z2271,Z3462⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),Z2472,Z3762⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2727,Z3927⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4052,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1162,(R u98 Z2157 98),(R u64 Z3191 64)⟩,⟨⟨(R u15 Z513 15),Z4138,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1364 u31 31) u59 59),Z2313,Z3542⟩,⟨Z690,(R u34 (R u1 Z1663 1) 34),Z2538,Z3808⟩,⟨Z961,(R Z1904 u103 103),Z2789,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1012 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4074,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1213,(R Z2220 u123 123),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z573,(R Z4158 u120 120),Z573,Z573⟩,Z1423,Z2359,Z3639⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1751 39),Z2624,Z3891⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,Z2067,Z2994⟩,⟨⟨Z401,Z4097,Z401,Z401⟩,Z1248,Z2255,Z3375⟩,⟨Z613,Z1444,(R u127 Z2411 127),Z3721⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2681,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2112,Z3111⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1290 18),Z2275,Z3467⟩,⟨Z652,Z1510,(R Z2482 u128 128),Z3774⟩,⟨Z922,(R u39 Z1855 39),Z2736,Z3932⟩⟩,⟨⟨⟨Z262,Z4057,Z262,Z262⟩,(R Z1176 u95 95),(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,Z1370,(R Z2323 u125 125),Z3575⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z966,(R u34 Z1912 34),(R Z2805 u120 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4005,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1027,(R u39 Z2019 39),Z2948⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4078,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1225,Z2227,Z3321⟩,⟨⟨Z585,(R Z4162 u120 120),Z585,Z585⟩,Z1427,Z2367,Z3668⟩,⟨Z818,(R u39 Z1765 39),Z2632,Z3899⟩⟩,⟨⟨⟨Z146,Z4024,Z146,Z146⟩,Z1070,Z2077,Z3003⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,Z1265,Z2259,Z3403⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2435,Z3735⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R Z2696 u120 120),Z3918⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1141,(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z471,Z4130,Z471,Z471⟩,(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3493⟩,⟨Z664,Z1526,(R Z2487 u128 128),Z3791⟩,⟨Z935,(R u39 Z1868 39),(R Z2748 u125 125),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4061 u120 120),(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1181 u95 95),(R (R Z2191 u47 47) u59 59),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z546,(R Z4146 u120 120),Z546,Z546⟩,(R (R Z1390 u95 95) u123 123),(R Z2328 u125 125),Z3582⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨(R u18 Z973 18),(R u98 Z1936 98),(R (R Z2855 u103 103) u120 120),(R Z3957 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
