import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576540 : Store4 := (node (node (node (node (node (lf 155659) (lf 32439284424723) (lf 132507057627309) (lf 12215148598)) (node (lf 7674638256168252850312) (lf 102816283967642) (lf 3129472) (lf 126456722931776)) (node (lf 14832345243) (lf 15906611405) (lf 3359035) (lf 14832345243)) (node (lf 58827831877675) (lf 1712289) (lf 3375485) (lf 58827831877675))) (node (node (lf 4764917767) (lf 3825639475) (lf 62129454063665) (lf 983075)) (node (lf 14161240211) (lf 175926222979120) (lf 3482023) (lf 16241279043)) (node (lf 1400995) (lf 14027432081) (lf 3293509) (lf 1400995)) (node (lf 1417261) (lf 1941733) (lf 102264245534736) (lf 1417261))) (node (node (lf 5033385995) (lf 101717107859607) (lf 134156727894194) (lf 11677925422)) (node (lf 31337759301641) (lf 11953940565911115726914) (lf 3440927) (lf 15704342629)) (node (lf 30239724199943) (lf 1728663) (lf 3318163) (lf 30239724199943)) (node (lf 11879702699) (lf 66527500755017) (lf 12482723864) (lf 11879702699))) (node (node (lf 3154255887) (lf 66524279119897) (lf 70926621024313) (lf 12482797626)) (node (lf 102814874558611) (lf 129207314768011) (lf 3359023) (lf 133056611369066)) (node (lf 3288670247) (lf 51133398229021) (lf 3375473) (lf 3288670247)) (node (lf 106114751783085) (lf 15772442795) (lf 100066027552796) (lf 106114751783085)))) (node (node (node (lf 1335431) (lf 92484965266054652776169490) (lf 1974507) (lf 12886237248)) (node (lf 5570207763) (lf 16980123835) (lf 8658034801) (lf 12885884992)) (node (lf 19193348110) (lf 5436399631) (lf 3506491) (lf 19193348110)) (node (lf 58827831861259) (lf 106994141352965631956762658) (lf 3383707) (lf 58827831861259))) (node (node (lf 10134610055) (lf 1482931) (lf 13577380161131920359472) (lf 100067235512366)) (node (lf 46731190542357) (lf 12953526433) (lf 3391755) (lf 16912449603)) (node (lf 1384611) (lf 63228026200147) (lf 3457359) (lf 1384611)) (node (lf 1417387) (lf 57731273252903) (lf 15369109520) (lf 1417387))) (node (node (lf 13624500363) (lf 101167352037526) (lf 2007157) (lf 12214362166)) (node (lf 1261038683667202056) (lf 6912794631) (lf 3178789) (lf 16241279077)) (node (lf 88858040197222780681601030) (lf 1558296054712647706) (lf 3408231) (lf 88858040197222780681601030)) (node (lf 35737416622125) (lf 108807751488355205353373736) (lf 14630469656) (lf 35737416622125))) (node (node (lf 122887) (lf 106115288719541) (lf 1693419988130267192) (lf 15369453626)) (node (lf 120409073885339) (lf 5436448843) (lf 3506479) (lf 16107110512)) (node (lf 7046897705) (lf 12839352759550854397980) (lf 3482023) (lf 7046897705)) (node (lf 132504104607919) (lf 62129722712141) (lf 13087506460) (lf 132504104607919)))) (node (node (node (lf 1597579) (lf 102816619585683) (lf 1925295) (lf 1876003)) (node (lf 3422773267) (lf 12953493661) (lf 3162371) (lf 1876035)) (node (lf 10805813393) (lf 183623408467982) (lf 3408193) (lf 10805813393)) (node (lf 102816082665643) (lf 8929278099347788546210) (lf 3506559) (lf 102816082665643))) (node (node (lf 13356032135) (lf 2007221) (lf 1666395641519816786) (lf 13087653934)) (node (lf 1677910023) (lf 614467) (lf 3391763) (lf 126458467762266)) (node (lf 1876137) (lf 16309248211) (lf 3293523) (lf 1876137)) (node (lf 1433647) (lf 1612345298024710182) (lf 133050571571216) (lf 1433647))) (node (node (lf 24740957921293) (lf 66524279136309) (lf 68727329415253) (lf 15369420854)) (node (lf 3959660571) (lf 7047028807) (lf 3326245) (lf 16912449637)) (node (lf 100616656707719) (lf 990912328639266970) (lf 3359083) (lf 100616656707719)) (node (lf 62125695688745) (lf 59930564976683) (lf 15704342552) (lf 62125695688745))) (node (node (lf 95667176464518) (lf 1531963) (lf 68727329366109) (lf 133053390143546)) (node (lf 981870491076804746) (lf 7315529805) (lf 3277107) (lf 16912449656)) (node (lf 12416589993) (lf 139103053766861) (lf 3342709) (lf 12416589993)) (node (lf 132504104607913) (lf 68727060930637) (lf 126454307012636) (lf 132504104607913)))) (node (node (node (lf 1105927) (lf 6863008549520194945170) (lf 62129722695761) (lf 16107044899)) (node (lf 10403111059) (lf 16980123805) (lf 3293443) (lf 15704342595)) (node (lf 352291) (lf 5436416017) (lf 3522881) (lf 352291)) (node (lf 6862972516324592599178) (lf 893029) (lf 85771570872336) (lf 6862972516324592599178))) (node (node (lf 11275411590) (lf 1396146674501828630) (lf 134706483716307) (lf 126455514972206)) (node (lf 12282159251) (lf 1663171) (lf 3391773) (lf 14630715482)) (node (lf 1026919682631073954) (lf 1089990970752647314) (lf 3473755) (lf 1026919682631073954)) (node (lf 1360113478899417126) (lf 1908841) (lf 286744) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 66524279136297) (lf 112434676557187076642734132) (lf 133053121708086)) (node (lf 6107127827) (lf 6107521035) (lf 3326247) (lf 133056342933606)) (node (lf 6715398561535624495238) (lf 120410617757850) (lf 3244397) (lf 6715398561535624495238)) (node (lf 62126769446957) (lf 1630362445917274154) (lf 16912449560) (lf 62126769446957))) (node (node (lf 10035389090457605750796) (lf 172627285327898) (lf 1711438235534458972) (lf 13087801408)) (node (lf 1279038238836817932) (lf 15906480331) (lf 3408183) (lf 1279038238836817932)) (node (lf 15637749897) (lf 16980353181) (lf 3449251) (lf 15637749897)) (node (lf 1466419) (lf 110016824881924623227781164) (lf 10469965852) (lf 1466419))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878470707) (lf 8855504637150434525356) (lf 12482723875)) (node (lf 7674638256168252833928) (lf 12953542837) (lf 8658067577) (lf 128655746220096)) (node (lf 8117288054694580748428) (lf 14832738445) (lf 3391803) (lf 8117288054694580748428)) (node (lf 32438747488267) (lf 14765654176) (lf 3391869) (lf 32438747488267))) (node (node (lf 4765048839) (lf 7852204085) (lf 13577380161132188991568) (lf 1335416)) (node (lf 14161436819) (lf 175930450911288) (lf 3514795) (lf 16241942642)) (node (lf 1466531) (lf 16174948497) (lf 3342661) (lf 1466531)) (node (lf 3288703019) (lf 2007269) (lf 105562780467216) (lf 3288703019))) (node (node (lf 80396297311661228071944203) (lf 100617327796375) (lf 134156727763122) (lf 138550143057966)) (node (lf 1261021641035644936) (lf 15302492354) (lf 3473695) (lf 15705350250)) (node (lf 56628540203047) (lf 1630359) (lf 3514795) (lf 56628540203047)) (node (lf 11745452175) (lf 66527500754985) (lf 12885426200) (lf 11745452175))) (node (node (lf 3154239499) (lf 66524816023593) (lf 1693423836756607080) (lf 13087752250)) (node (lf 120407060603027) (lf 1053962173263995074) (lf 3408175) (lf 15704457322)) (node (lf 3825541159) (lf 68725718605853) (lf 3408241) (lf 3825541159)) (node (lf 106114751783081) (lf 1062978719843958954) (lf 102265050841116) (lf 106114751783081)))) (node (node (node (lf 1597575) (lf 92487031301390908245950482) (lf 1974503) (lf 1597603)) (node (lf 1812127763) (lf 16980074677) (lf 8658034753) (lf 138551351017536)) (node (lf 19193315342) (lf 183623811153990) (lf 3522875) (lf 19193315342)) (node (lf 90067113590792198824411146) (lf 106994141370980030466244642) (lf 3408255) (lf 90067113590792198824411146))) (node (node (lf 11208351879) (lf 16443154611) (lf 1085497268139327664) (lf 102266258800686)) (node (lf 12080816274) (lf 12953460897) (lf 3375377) (lf 16913031292)) (node (lf 1482915) (lf 63228026183699) (lf 3490127) (lf 1482915)) (node (lf 1450157) (lf 1612345848116297798) (lf 126453501706256) (lf 1450157))) (node (node (lf 7453250302387237781643) (lf 100617260679318) (lf 68727597867123) (lf 13087719478)) (node (lf 1269787) (lf 15503777927) (lf 3195173) (lf 16242221170)) (node (lf 88859811120682653817520134) (lf 1558296054712582170) (lf 3424615) (lf 88859811120682653817520134)) (node (lf 62125695688749) (lf 128108541542568) (lf 827416) (lf 62125695688749))) (node (node (lf 385039) (lf 106115288719529) (lf 1693423836756508728) (lf 126456320278586)) (node (lf 120409073868947) (lf 6241755211) (lf 3522863) (lf 138554572243056)) (node (lf 11879653543) (lf 14832853197) (lf 3539313) (lf 11879653543)) (node (lf 106114751766673) (lf 62129722712109) (lf 119857237147676) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 133603213631667) (lf 1892527) (lf 15435874339)) (node (lf 5570256915) (lf 16980123829) (lf 3187075) (lf 1876163)) (node (lf 12953329821) (lf 1712209) (lf 3440961) (lf 12953329821)) (node (lf 102816082649227) (lf 1876069) (lf 3539327) (lf 102816082649227))) (node (node (lf 13745036271623) (lf 1499191) (lf 1666395641519816754) (lf 119858445107246)) (node (lf 3691192343) (lf 680003) (lf 3211543) (lf 128657491050586)) (node (lf 1482925) (lf 14698569875) (lf 3342675) (lf 1482925)) (node (lf 26941189349415) (lf 15504007367) (lf 9664659472) (lf 26941189349415))) (node (node (lf 112710479093899) (lf 35737953558553) (lf 68727329415221) (lf 126456051843126)) (node (lf 6107144219) (lf 1663051) (lf 3162407) (lf 16913309820)) (node (lf 127005875314855) (lf 120960977617050) (lf 3391851) (lf 127005875314855)) (node (lf 35737416622097) (lf 58830516477995) (lf 16107044888) (lf 35737416622097))) (node (node (lf 95667109314694) (lf 32439015923739) (lf 14020102025498824900700) (lf 12483231802)) (node (lf 981886983818403986) (lf 7315628109) (lf 3309875) (lf 981886983818403986)) (node (lf 15637815465) (lf 139103053766813) (lf 3252619) (lf 15637815465)) (node (lf 132503030800529) (lf 68727060930605) (lf 128653330300956) (lf 132503030800529)))) (node (node (node (lf 1543626759) (lf 8929061901273753084066) (lf 70926084186193) (lf 16107462768)) (node (lf 12013723795) (lf 864793395117523100) (lf 3326211) (lf 15705071722)) (node (lf 417827) (lf 7583965201) (lf 3547567) (lf 417827)) (node (lf 8633913991695816810658) (lf 958565) (lf 10939924496) (lf 8633913991695816810658))) (node (node (lf 1138699) (lf 1396146674501730326) (lf 134706483585203) (lf 128654538260526)) (node (lf 12282159239) (lf 1728707) (lf 3490077) (lf 138553095848026)) (node (lf 1368103) (lf 6241820755) (lf 3490139) (lf 1368103)) (node (lf 1360113478899417102) (lf 66528037642343) (lf 1335320) (lf 1360113478899417102))) (node (node (lf 1140973575) (lf 66524279136281) (lf 139104664576181) (lf 12214796342)) (node (lf 3959644171) (lf 7181262859) (lf 3162411) (lf 15436021862)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3309933) (lf 8486285992611741450374)) (node (lf 62126769446953) (lf 1630361895557480490) (lf 10469269532) (lf 62126769446953))) (node (node (lf 10035389090457605750792) (lf 1414162721943142426) (lf 16980549869) (lf 119859653066816)) (node (lf 1279072873654468628) (lf 14832771277) (lf 3424567) (lf 1279072873654468628)) (node (lf 1400875) (lf 1135028616763637916) (lf 3506553) (lf 1400875)) (node (lf 32439284441139) (lf 139104396091627) (lf 138548935098396) (lf 32439284441139))))) (node (node (node (node (lf 1138823) (lf 63225610002451) (lf 9298226494919463764140) (lf 12483584058)) (node (lf 1204243) (lf 12953542829) (lf 8658067569) (lf 131954281152576)) (node (lf 157231907782670) (lf 8707854109071898132620) (lf 3440955) (lf 157231907782670)) (node (lf 58827831894059) (lf 1859683) (lf 3416479) (lf 58827831894059))) (node (node (lf 9597689991) (lf 11363716797751741530132) (lf 13577380161132188991536) (lf 16912449571)) (node (lf 15944596496403) (lf 175930450911280) (lf 3547567) (lf 983107)) (node (lf 1859747) (lf 131955422757008) (lf 3359055) (lf 1859747)) (node (lf 7315234859) (lf 1892455) (lf 13087408144) (lf 7315234859))) (node (node (lf 11476770955) (lf 101167352135846) (lf 1099011914909499570) (lf 102266795671606)) (node (lf 1261038683667218452) (lf 1630279) (lf 3490079) (lf 16107044965)) (node (lf 56628003266567) (lf 14094483606) (lf 3162467) (lf 56628003266567)) (node (lf 792729753094504590) (lf 66528037642313) (lf 548888) (lf 792729753094504590))) (node (node (lf 122891) (lf 66524816023577) (lf 13872528070710125199416) (lf 119859250413626)) (node (lf 102814874558603) (lf 1053954476615417994) (lf 3440943) (lf 138554169589866)) (node (lf 3825606697) (lf 68725718556701) (lf 3441009) (lf 3825606697)) (node (lf 97318524493969) (lf 1941613) (lf 105563585773596) (lf 97318524493969)))) (node (node (node (lf 1204363) (lf 102816619602099) (lf 1974447) (lf 14630469667)) (node (lf 3422740499) (lf 16980074669) (lf 8657969217) (lf 14630469699)) (node (lf 157231907782670) (lf 183623811153934) (lf 3350935) (lf 157231907782670)) (node (lf 90068884478223274941366282) (lf 8634112179769926238370) (lf 3441023) (lf 90068884478223274941366282))) (node (node (lf 13355835527) (lf 1515701) (lf 1990771) (lf 105564793733166)) (node (lf 1237015) (lf 106115221553312) (lf 3457297) (lf 14630559834)) (node (lf 1417385) (lf 12470404363979179180050) (lf 3539279) (lf 1417385)) (node (lf 1417357) (lf 1612345848116297766) (lf 128652524994576) (lf 1417357))) (node (node (lf 1155085) (lf 1515577) (lf 66528306159701) (lf 119858981978166)) (node (lf 1946378259) (lf 126457193447558) (lf 3227941) (lf 983141)) (node (lf 100617059377319) (lf 1558295504352788506) (lf 3457383) (lf 100617059377319)) (node (lf 35737416622121) (lf 131957033566376) (lf 1875992) (lf 35737416622121))) (node (node (lf 96216999387271) (lf 101717040857256) (lf 13872528070710125199416) (lf 128655343566906)) (node (lf 120409073868939) (lf 7315497035) (lf 3244337) (lf 16241328242)) (node (lf 12416524455) (lf 16980353243) (lf 3391859) (lf 12416524455)) (node (lf 132504104607917) (lf 68726792478797) (lf 10469810204) (lf 132504104607917)))) (node (node (node (lf 1597587) (lf 133602945163411) (lf 131957100691630) (lf 15436374118)) (node (lf 5570453523) (lf 12953428125) (lf 3195139) (lf 15435874371)) (node (lf 12953329809) (lf 5436448785) (lf 3473729) (lf 12953329809)) (node (lf 129205167055019) (lf 827491) (lf 3309953) (lf 129205167055019))) (node (node (lf 40133852274697) (lf 31339772796951) (lf 1666395641519685682) (lf 11677769774)) (node (lf 3691175943) (lf 811075) (lf 3375385) (lf 131956025983066)) (node (lf 1876141) (lf 16309182611) (lf 3359067) (lf 1876141)) (node (lf 26941189349391) (lf 15504007335) (lf 138548129792016) (lf 26941189349391))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 68727597867093) (lf 128655075131446)) (node (lf 50031738724379) (lf 6107537483) (lf 3211559) (lf 128658296356966)) (node (lf 100617059360903) (lf 120960977551514) (lf 3457387) (lf 100617059360903)) (node (lf 62126769446959) (lf 1630362445917470794) (lf 16241279000) (lf 62126769446959))) (node (node (lf 44531361882121) (lf 172627285393450) (lf 1711438235534524524) (lf 138550948364346)) (node (lf 981886983818403978) (lf 14027432139) (lf 3522869) (lf 981886983818403978)) (node (lf 12416524425) (lf 16980353229) (lf 3375481) (lf 12416524425)) (node (lf 132504104607889) (lf 110016382146554406048989228) (lf 131951865233436) (lf 132504104607889)))) (node (node (node (lf 4764852231) (lf 8929043885775664726162) (lf 62129722499121) (lf 16241279011)) (node (lf 14161207443) (lf 1135009372759752860) (lf 3350935) (lf 16107044931)) (node (lf 811043) (lf 62127843385361) (lf 3178821) (lf 811043)) (node (lf 8633859947400709554314) (lf 1876195) (lf 95667175669776) (lf 8633859947400709554314))) (node (node (lf 2885804043) (lf 1396146124410372118) (lf 133605898215603) (lf 131953073193006)) (node (lf 100065692762246) (lf 1859779) (lf 3359007) (lf 15435874405)) (node (lf 30239724216359) (lf 7852433491) (lf 3539291) (lf 30239724216359)) (node (lf 1360113478899384334) (lf 62129454243913) (lf 11677319192) (lf 1360113478899384334))) (node (node (lf 3154255887) (lf 35737953542169) (lf 134706416615604) (lf 138550679928886)) (node (lf 6107127819) (lf 129207314784459) (lf 3244331) (lf 138553901154406)) (node (lf 8486322021408760414342) (lf 68725718605909) (lf 3342701) (lf 8486322021408760414342)) (node (lf 62126769446929) (lf 130307900137643) (lf 10940022812) (lf 62126769446929))) (node (node (lf 6493974569610265067656) (lf 12550824107) (lf 16980549853) (lf 12885729344)) (node (lf 1279072873654468620) (lf 15906513101) (lf 3506487) (lf 1279072873654468620)) (node (lf 32438747504683) (lf 1810641) (lf 3187075) (lf 32438747504683)) (node (lf 63225610018867) (lf 139104127639757) (lf 11677319203) (lf 63225610018867))))) (node (node (node (node (lf 1204359) (lf 63225878437907) (lf 9298240007367613317292) (lf 12885426211)) (node (lf 3422724115) (lf 12953542813) (lf 8658067521) (lf 133053792796736)) (node (lf 19193348118) (lf 5436432455) (lf 3473723) (lf 19193348118)) (node (lf 58827026554891) (lf 63229100089443) (lf 3359103) (lf 58827026554891))) (node (node (lf 11208302727) (lf 12416622771) (lf 13577380161132188794928) (lf 16912769148)) (node (lf 29139004497941) (lf 1441222253865271344) (lf 3383707) (lf 1597560)) (node (lf 10773348927599370633250) (lf 1728595) (lf 3408207) (lf 10773348927599370633250)) (node (lf 7315267629) (lf 57731273482311) (lf 119856431841296) (lf 7315267629))) (node (node (lf 13624369291) (lf 101167352135830) (lf 133605831098546) (lf 105565330604086)) (node (lf 1261038683667218440) (lf 6912811079) (lf 3522847) (lf 16108003440)) (node (lf 56628540137479) (lf 1558296054712647754) (lf 3342691) (lf 56628540137479)) (node (lf 1450033) (lf 66528037642281) (lf 1597464) (lf 1450033))) (node (node (lf 3154239495) (lf 66524279021593) (lf 1693423836756607032) (lf 12483076154)) (node (lf 120407060603019) (lf 1679437) (lf 3457327) (lf 133057014022256)) (node (lf 7046832169) (lf 68725718491165) (lf 3457393) (lf 7046832169)) (node (lf 106114751783057) (lf 68727060930667) (lf 10469531676) (lf 106114751783057)))) (node (node (node (lf 1335435) (lf 133602945179827) (lf 1925351) (lf 14631067738)) (node (lf 5570224147) (lf 16980074653) (lf 14167680481138641338432) (lf 14631329882)) (node (lf 106113677893777) (lf 183623811121166) (lf 3375425) (lf 106113677893777)) (node (lf 90068884532266470469812234) (lf 8929260084949279064226) (lf 3473791) (lf 90068884532266470469812234))) (node (node (lf 11208417415) (lf 16443187381) (lf 64329148424243) (lf 11677491246)) (node (lf 1677910035) (lf 581699) (lf 3522833) (lf 15369715802)) (node (lf 1482921) (lf 12470512450370236071954) (lf 3162451) (lf 1482921)) (node (lf 1941677) (lf 1612345848116068390) (lf 131951059927056) (lf 1941677))) (node (node (lf 15944059559947) (lf 31339772813337) (lf 66528306159669) (lf 12214640694)) (node (lf 1946378251) (lf 5436416071) (lf 3309861) (lf 1876088)) (node (lf 96218610196615) (lf 120960977617098) (lf 3342697) (lf 96218610196615)) (node (lf 26941189333009) (lf 1925227) (lf 15435874328) (lf 26941189333009))) (node (node (lf 95667176464522) (lf 105565532881064) (lf 2072701) (lf 131953878499386)) (node (lf 837755303000948874) (lf 6241787981) (lf 3162419) (lf 138554706460786)) (node (lf 15637749927) (lf 14832853149) (lf 3424627) (lf 15637749927)) (node (lf 106114751733905) (lf 68726792478765) (lf 15369207836) (lf 106114751733905)))) (node (node (node (lf 873787397950750854) (lf 133603213598867) (lf 1974385) (lf 15704809578)) (node (lf 82814444134824463330082835) (lf 16980123821) (lf 3260675) (lf 15436636262)) (node (lf 319523) (lf 7583965257) (lf 3506497) (lf 319523)) (node (lf 129205167022219) (lf 860261) (lf 9663873040) (lf 129205167022219))) (node (node (lf 92918464454791) (lf 1396146674501828646) (lf 1666395090623021106) (lf 15369355310)) (node (lf 10256632912558071889926) (lf 1630403) (lf 3424537) (lf 133055537627226)) (node (lf 1876149) (lf 133605361344659) (lf 3391835) (lf 1876149)) (node (lf 26941189316623) (lf 1044962122311188646) (lf 10469212184) (lf 26941189316623))) (node (node (lf 918828892453732493) (lf 31339772715033) (lf 68727597867061) (lf 131953610063926)) (node (lf 3959644179) (lf 7181393995) (lf 3309863) (lf 131956831289446)) (node (lf 127005875364007) (lf 990912328639266970) (lf 3178861) (lf 127005875364007)) (node (lf 62125695688721) (lf 1630362445917470762) (lf 983064) (lf 62125695688721))) (node (node (lf 44533509398537) (lf 172627285393434) (lf 1711438235534524508) (lf 12885450816)) (node (lf 51129237069837) (lf 14832738507) (lf 3359031) (lf 51129237069837)) (node (lf 15637881001) (lf 14832738461) (lf 3424633) (lf 15637881001)) (node (lf 8855234388183685070992) (lf 110016824868412175078228012) (lf 133051376877596) (lf 8855234388183685070992)))) (node (node (node (lf 2617434119) (lf 8929061900174174208146) (lf 70926084153393) (lf 16241680498)) (node (lf 12013756563) (lf 1581121) (lf 3449251) (lf 16107724912)) (node (lf 1368227) (lf 16174948557) (lf 3227973) (lf 1368227)) (node (lf 8633913990596238000266) (lf 1908965) (lf 100065222246416) (lf 8633913990596238000266))) (node (node (lf 2885902347) (lf 101717107957911) (lf 134156727894226) (lf 133052584837166)) (node (lf 31337759301653) (lf 696397) (lf 3408159) (lf 15436914790)) (node (lf 56628003282983) (lf 7852499029) (lf 3244381) (lf 56628003282983)) (node (lf 1360112928808026126) (lf 62129454243881) (lf 12214255640) (lf 1360112928808026126))) (node (node (lf 139279) (lf 66524816023605) (lf 138554908639412) (lf 105565599039546)) (node (lf 6107389979) (lf 120410282221707) (lf 3309867) (lf 131957099724906)) (node (lf 1384489) (lf 51133398294557) (lf 3285391) (lf 1384489)) (node (lf 91880723694654925561987088) (lf 15772442827) (lf 95667980976156) (lf 91880723694654925561987088))) (node (node (lf 7674638256168252850316) (lf 12550824091) (lf 139104597410012) (lf 15369502784)) (node (lf 10805813403) (lf 14027432077) (lf 3522871) (lf 10805813403)) (node (lf 58827026571307) (lf 1810593) (lf 3219847) (lf 58827026571307)) (node (lf 63225878454323) (lf 139104396091597) (lf 12214255651) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b21fbc39907ed 0x168a379c1d703ba 0x1bce379859d03aa 0x1bd615782b50755) (w 0x1bde08b811d0759 0x12f237cc1dd0b65 0x1bee28784bd8b12 0x41a37ec5890a1d)) (q (w 0x129428c46ff81be 0x15de2bc85768a33 0x162427047018a26 0x42c25e85748e07) (w 0x1c1e1dd84628e0b 0x1c2625385870901 0x1402385c5890b0d 0x12842a645018b12))) (q (q (w 0x15d2386c3b10a9b 0x1c3e240870b8e16 0x91a270c6fd09c1 0xbd41614711849a) (w 0x1c562c485608e27 0x1c5e24084290b0e 0x1582263c4a5098d 0x75415347038e06)) (q (w 0x1c6e2c884808e33 0x164a38ec4c50946 0x130a38fc481094a 0x91a390c4e70ad2) (w 0x37c0844723815a 0x1c9e0c281ba8e4b 0x1ca60918217002d 0x1324277c57d09dd)))) (q (q (q (w 0x8da105c1270416 0x8bc22f472b84aa 0x120c22b8474845f 0x7441e384248e5b) (w 0x1cbe390810883a3 0x862398c50f0545 0x1c4c1c14733844e 0x15cc28f473586aa)) (q (w 0xda61b482c10a7e 0x147e34582870ce9 0x147c14c828f0cbd 0x14fe2b485288a3f) (w 0x14aa39bc1f10559 0x1ce6274852b8a86 0x8ec24fc49f09f5 0x1cee2c4853489f7))) (q (q (w 0x140a39ec4a30a11 0x1d0625f873f8b0a 0x5a39ec73d0a75 0x1602307c68f0c1e) (w 0x1aac00b47438e76 0x182400b47458c4e 0x181400b46098cf2 0x127429146058cc6)) (q (w 0x1d2626882c10e8f 0x13fa3a5c58d0901 0xdd4161471f8e3e 0x1d3e25084e68e9b) (w 0xa6a3a8c515037a 0x3ca3a9c135026e 0x3ba079c0f5001a 0xd3a07ac011002a))))) (q (q (q (q (w 0x13da3aac2b90576 0x1c0423344f78b12 0x1d6627b850e8eaf 0x13f23adc1f904ed) (w 0x1d76262823b0946 0x1d7e1d083a308fd 0xdb41c1834f0e26 0x1d8624f84c08e27)) (q (w 0x1d8e21484a50ad5 0x18063258601002d 0x120427385690b1d 0x13aa3b3c1bd0ecb) (w 0xdc41614769894a 0x1db62c285828ed7 0x4e2251c4a30989 0x1b4c313864303c2))) (q (q (w 0x1dc63af87348edf 0x1dbe3b781e30c85 0x4e23b9c51d0581 0x1342313c6d30c4e) (w 0x110224ec127093a 0xaec1a244d18746 0x1cfc27c4775856e 0x14da27cc23d04ee)) (q (w 0x120c34447778b0a 0x7a43754779890e 0x1234344477b8c86 0xc7c1c1477d8912) (w 0x1a143bfc2c30e9a 0x1e0633c867f0d16 0x42a3c1c53f0985 0x139e27384a10986)))) (q (q (q (w 0x120415286fd0b0d 0x1e161dd83ae8dfb 0x1e1e1ce83a3087d 0x56a3c4c4e70379) (w 0x3442f8478b823e 0x150c2c8478d8cd6 0x1c7408544c5898a 0x1e3e25085668b23)) (q (w 0x9e22a8c5890aa1 0x4cc1364791830a 0x74c1534793825a 0x15be2bc856e8f2b) (w 0x50c35845058a0a 0x8b414e47978c9a 0x1e6e2be84908f33 0x1e7609380030992))) (q (q (w 0x119a0c3c17f030e 0x16142b6479f889a 0x1e860c281be8adb 0x1e8e37182550d05) (w 0x13860dd84e10549 0x124624984910005 0x10d2249c76d0ac5 0x96c27d45638896)) (q (w 0x138e2c284e289f7 0x9542eb47a58a06 0x4bc14e47a784a6 0x61432047a9825a) (w 0x129428547ab8ce6 0x4941ce838e894b 0x1eb62808580871f 0x14923d7c3bb08d5)))))) (q (q (q (q (q (w 0x128428a45258e2a 0x128621382a70ace 0xd4a28ac7590471 0x15a42aa471581d6) (w 0x11fa3acc5070aab 0x80c13b47b18462 0x1ed60c283d88f67 0x1d661ec875904f1)) (q (w 0x9d23dbc5850aa5 0x1c0c0dd47b9894a 0x138e27185528e07 0xd622a9c143046d) (w 0x14ba3ddc2b90576 0x119a297c51d0afa 0x74c2d747bd8892 0x1efe0d881d50c7a))) (q (q (w 0x1a223e0c3e708f1 0xcc41ac47c384b6 0x1f1e1f384268f8b 0xb0a3e4c5790a95) (w 0xdfc1a947cb86d6 0x1a041c386828f9b 0x1f462aa83d88f9f 0x1f4e283874f0375)) (q (w 0x1e2a275c76309d5 0x92c3b1c24702da 0x171c2dd80168fab 0x1f5e11682ac8b77) (w 0x4ce097813303ee 0x129e253858108f1 0xb04001879b0a39 0x29401a80330a3b)))) (q (q (q (w 0xce06280c70152 0xe3201ac2290431 0x1e72062c4130822 0x117a063c1fb0402) (w 0x5a100c47d0462 0xe1422041298252 0x1f66109824a8f37 0x9123edc2130501)) (q (w 0x56e097826902b6 0xab23a4c749024d 0xe741c647dd8356 0x1f7e09882c2871b) (w 0x1f86314805d0b3d 0x1f8e1ac82f706a5 0x1f9604f827f01dd 0x12fa3f3c213088d))) (q (q (w 0x1d0408447e98b0a 0xe0a3f6c2770fd7 0x119a3f7c1150642 0x112c385c4810e16) (w 0xd1c3bb858a8fe3 0x14723fac4810fe7 0x9e23fbc2d505b2 0x11c17247f98e82)) (q (w 0x42a3fdc353069e 0xa8a3fec2390ec2 0x10ec22e47ff890e 0x1d5c15148018456) (w 0xc0420247578916 0xf6c1398436880b 0xd1c253853484e7 0x129e1f383d4868f))))) (q (q (q (q (w 0x120229ac7e90a6d 0x163e2b485378b1e 0xd2a3f4c31f0585 0x41a401c2d701a6) (w 0x9401c480581a2 0x422012c08300fe 0x1ac262c481098a 0x16f4132846a900f)) (q (w 0x202e10984409013 0x14a2406c71f0471 0x1c74083480f8b1e 0x204e02f85909023) (w 0x190a11cc7610471 0x1224241863d07f6 0x65e0cb87da87f7 0x16143b0c58b0901))) (q (q (w 0x11d440bc583102b 0x206e14785de9033 0x160e2c185850b15 0xb022c5c81708e5) (w 0x160c23c45238a46 0x14643ff45838902 0x13fe28d84fe903b 0x159a40fc1770559)) (q (w 0x163e21185678b1e 0x1c1a410c22b08bd 0xbc3c548238e1e 0x209e1228247104b) (w 0x914123812f1049 0x20a6387846a904b 0x1fbc316482b84b6 0x11ac18d82650b3a)))) (q (q (q (w 0x16242b085750846 0xeec2de84810b0e 0xfec1f2882d8c82 0x16f21fdc3010c82) (w 0x15d4404482f84ca 0xfec31e48098c5a 0x18c431b82c30c72 0xeec1d543fb8812)) (q (w 0x20ce0b882489063 0x91a41ac26b0489 0x103c1fd4837813a 0x140e40a850287f7) (w 0x96c2de481584f2 0xdac1a748398c52 0x4442ce483b85ba 0x20f6189831b0706))) (q (q (w 0xb0241fc0df0695 0xe1421f45218a42 0x1c1c1d584491083 0x16242bc85750a96) (w 0xeec24485870b1a 0x10fc41084469087 0x122442184809043 0x210e31c863d0c82)) (q (w 0x524160874709b1 0x11ac1d6845504ce 0x15e42ba854b0e0e 0x12042c3858d0b12) (w 0x18d42fe862f1056 0xe1432083bb0912 0xb2431b846f1042 0x18e431e8843058e))))))) (q (q (q (q (q (q (w 0x18c416182e70b7a 0x1c3c23144d98c6e 0xfec3a6847f0892 0xeec24486370c62) (w 0x190c31c863d0c82 0x18aa26cc40909b2 0x152e06f80d31036 0x14a42b484c30211)) (q (w 0x163602f830f0a53 0x18b2160c52f0581 0x150c29d452f854a 0x18e4411863c8a77) (w 0x1d1e28182768e1f 0x136240dc74d08fd 0x4ec1d644d9881e 0x96c12386289087))) (q (q (w 0x16242ba846b049a 0xd042de84810b0e 0x206c3218485087a 0xeec1fd84d90872) (w 0x18c431c84090c7a 0x1fca21cc6410c6e 0x20b4387848108e2 0x18e431e8641064e)) (q (w 0x206c224870e887b 0xbdc320843d0c86 0x10241fd83e305a6 0x136416186330872) (w 0x42217bc6370c62 0x10f606983fb80be 0x18a410982750c55 0x15d4285846b04b6)))) (q (q (q (w 0x161c2c985890a36 0x19041dd85bd0902 0x5ec31e863903f2 0x1124387864088e3) (w 0x102417b84710882 0xbc12242f78872 0xcc417b4439848e 0x122432042f789b2)) (q (w 0x102431e82f708e3 0xe3e15e838e85ef 0x87a1c6c1250719 0x47c0ac421f8246) (w 0x11761d1845c82b3 0x8721c8c1250721 0xaec19c421d8246 0x66609081988673))) (q (q (w 0x67a0cdc1210335 0x4840ce419f8242 0x57608f815c833b 0x86a166c2b70599) (w 0x48c10c421b8246 0x8be1d1822e8433 0x100a22fc3a308bd 0xae417244038742)) (q (w 0xb8e15c82e285cb 0x101a1e6c39f0799 0xe7c1e544078742 0x136609187328797) (w 0x2002062c1250189 0x4640c6450b8746 0x161e2448706831b 0xf220c7c119031d))))) (q (q (q (q (w 0xe6c22c43c9872e 0x82608d820888b3 0xfe20a4c1170291 0xe641fa43f98732) (w 0xcb6159832c87eb 0x62a197c2b3065d 0x45c0a5418b8232 0xe2608e83888297)) (q (w 0x7421c5c11d0715 0x48c01a41d18912 0x82e08d820a806b 0x61a095c12b02b5) (w 0xac43fb415b8232 0x162624386fc830f 0xa24cc4990005 0x1254001449b8936))) (q (q (w 0xe24b8002892b 0x25a021c4a90085 0x132409340978962 0x12a62658126892f) (w 0x49a258c4cd024d 0x13d41124127899e 0x12062c98480844b 0x12e2247c595091d)) (q (w 0x161402144b98b0a 0x25e2c280968087 0x12b225bc579096d 0x150c25d44ad8ad2) (w 0x12be28d84ae8977 0x1512112c51b0449 0x15f426944c98afa 0x13362be84da8997)))) (q (q (q (w 0x12a224ac57f0929 0x15cc25844a98afe 0xe2af80028963 0x1262267c5410a61) (w 0x150429044998a82 0x126e286849a89a7 0x5a08fc11f002d 0x48400b4125824a)) (q (w 0x48e09180168243 0x5a26dc615002d 0x186c00b44f58c3e 0x146e2ee80168a1b) (w 0x5a290c623002d 0x166c00b45318c2e 0x260048138802f 0x4e2007c00f0271))) (q (q (w 0x182c09c40138026 0xe2615a83888273 0xe221c5c2b50715 0xe541c54389872a) (w 0x150615e838c8717 0x3121c8c39d0721 0xe8c10040c5873a 0x49615e81248403)) (q (w 0x136a09cc6930271 0x1a8c27a44db8d2e 0x143634f850c89eb 0x148228dc5e90a35) (w 0x1a6c29845218d4e 0x5e2d280168a63 0xb0a17bc40f05ed 0x149a2a1c6310c6e)))))) (q (q (q (q (q (w 0x35413b45278eee 0x18c41c6843e8a8b 0x24091455f85ee 0xd6c1c14569801e) (w 0x96c059880c8ae7 0xb5c1a645798c52 0x18ac2bfc0df0afb 0x1c6c29d85790426)) (q (w 0xe3422085bd03f2 0x18cc17b863b0c62 0x157e320855f064e 0x206a2bcc2d70fe9) (w 0x1224321863d07fe 0x190431b86310906 0x1c3a2afc5430abe 0x9941534585863e))) (q (q (w 0x71c155852e8b27 0x15d423183b90856 0xffc24087090a32 0xdd42c283830e1e) (w 0x18c41c686371042 0x190422482f70a86 0xf0c3a4452f8abe 0x205c23b45858782)) (q (w 0x1f522cdc35b0b2b 0x67204ec007013a 0x143a2d2c2810352 0x146415245dd8e12) (w 0x159e2b384268c17 0x119c12682471071 0x10ec1a087090aea 0x157c22486410a5e)))) (q (q (q (w 0x37c02f87ec8877 0x16740fc82890c56 0x18b41ba87ef088e 0x1904241848b0c86) (w 0xbdc2a18631071a 0x157e29a81088a5f 0x37c16b805f069a 0x1fbc2ce82890c56)) (q (w 0x122c321862d06ea 0x14bc19386410906 0x150c17b863b0876 0x3fc077443b8c66) (w 0xe0c223809f04fe 0x1f8c1a782df05ea 0xcc41b58631071a 0xbd62a1843b05ee))) (q (q (w 0xc421c6c05f0215 0x14ec401443b8a52 0x102c31e452f8e36 0x129c2aa85368c2b) (w 0xd3230bc63b0c7a 0x6bc201461b8a6a 0x11e43a1834a8807 0x200a30fc36301aa)) (q (w 0xc9c420462386c6 0x9da315c34d07aa 0xc6c250469381be 0x16f42ce86f304ca) (w 0x151a250c62d0222 0x19405783890936 0x42408384a700d2 0x14f429c84c70aaa))))) (q (q (q (q (w 0xb5c1b180d31006 0x1c1e407830c8a73 0x4441c1473380be 0x1fce1bb83210fdb) (w 0x20f43f987330b39 0x16f429c85df06ee 0x18f421685fd0c5e 0xbd41d2863b05ae)) (q (w 0xa9a29cc2f70a86 0x1fac13c47338bba 0xa9c380846a8fd7 0x14e420582f48e03) (w 0x1fd619384428a73 0x131c08547f783f2 0x203e118845e9003 0x17c294c5290619))) (q (q (w 0xb5c2ce854b105b 0xbdc31d83130642 0x20f62a185390c86 0x210602f831b0a51) (w 0x177c06988458c2a 0xb5c3f781130b3a 0x1472423c3750706 0x6c057833b078a)) (q (w 0xd2c1a6846d00ca 0x1cec2bb8109020e 0xa8c2878513097a 0x18c440d84490a96) (w 0x17f431786350c6e 0x150c29c864305ce 0x1544315446d84ca 0x11ec151850f0e76)))) (q (q (q (w 0x12842ef80d307ca 0xe0c16b846d07ca 0xbd4423862d04ca 0x20f42de86410c76) (w 0x14e4321854306ea 0xbd420582f70c7a 0x12860fc879a88db 0x1c4229cc3e70b05)) (q (w 0xf9c2b3454b83f2 0x160e198834e8acf 0xd3c06582d31089 0x1fbc2ce83310fc6) (w 0x185a315c36b05ea 0x190c41083850816 0x11243ab46178c6e 0xb4c17c86171036))) (q (q (w 0xcc42de834f04ca 0x18dc318862b0c5a 0x18cc1b582f505ee 0xbde320854308da) (w 0x1852236c16b0489 0xbd617b82f508e2 0xc3a17bc44b0b35 0x61a02dc05b0592)) (q (w 0xb5c1a344718656 0x17743ff434787ce 0x18562ee82a28b37 0x1cc22cac44b0b29) (w 0x1c8a30bc70904ca 0x34c262462b83f2 0x44c2ef805f0e23 0xab40e3807a8e63)))))))) (q (q (q (q (q (q (q (w 0x20623abc24d0182 0x1c741fd479b87ce 0x112c207870e9037 0x20f606883fa8e1f) (w 0xfc61f983f10e91 0x7de15681ab03ed 0x11fa1f9c24d0ffd 0x32c1aa44038806)) (q (w 0x34c1b18348908b 0x276051809c908f 0x16f221ec43d0b39 0x44c31686f30b26) (w 0x2126118845c8b27 0xd122c9c1110b25 0xb41a2484b858a 0x21361f38474805b))) (q (q (w 0x1d843b6870f0c76 0x112c1c1831f0c7a 0xbd431f854305ee 0x212423f42f78c82) (w 0xdd417e83828c77 0xbd4387c63b0a86 0xbdc321854306ea 0xb06160832e85ef)) (q (w 0x162a424c3270af1 0xf9c239484f8896 0x2146225847688e7 0xeaa1fac55907e9) (w 0x116c2204559860e 0x214e17c82e488b7 0xab242ac2350411 0xbac1ea485783ea)))) (q (q (q (w 0x6a40cc42eb85e6 0x11ce22584728333 0x2166140828d0339 0x209622f822f1049) (w 0xa0442dc2290439 0x217e04f824690bb 0x1d6a430c7e90705 0x1d6e1a984430196)) (q (w 0x218e23a83e50855 0x49a417c82f0fe1 0x20bc316486583b2 0xbd432086430c7e) (w 0x219e1938434905f 0x91c06581f906a6 0x2b4126883907f6 0x16443f8856f0946))) (q (q (w 0x18fc225874b0e36 0x20e602f86410c86 0x219a434c37f05ed 0xb4c1aa486783f2) (w 0x18cc39882f690d7 0x20bc3f7859d1072 0xbde17a88690a86 0x1c3a398c2fd0c75)) (q (w 0xbdc31b86310e9a 0x134c22788648e1f 0xf143cf870b054e 0x18b44048265078e) (w 0x1c242fe862f0c6a 0x120428c874b0aee 0x4541fd859c8bfb 0x32c25185bd0bfa))))) (q (q (q (q (w 0xffc1aa863d0e36 0x18fc17b863b05f2 0x18d6173870f0c82 0xbdc3cfc3ff0c75) (w 0x17f62fe85bc9013 0x177c2fe81150879 0x120425185190b26 0x18cc404863d0e36)) (q (w 0x18fc2a182e70c6a 0x18c43a6870f0c82 0xbde17a82f70c6e 0xc3221ec2130489) (w 0x13740c645438f06 0xffc23f418d8962 0x924113821e89bb 0x13340c542278496))) (q (q (w 0x15bc2184593892e 0xca423845fd8e96 0x11c62b7874a8653 0x41a31ac337088d) (w 0x2b41a2470f8166 0x202610988268f07 0x20be16183fd0c75 0x20e60ec81db0939)) (q (w 0x562432c2210415 0x85c140402b8056 0x21a62788208842f 0x9e2436c1f90881) (w 0x1d34417473d8e7a 0x21be0fc8244905f 0x1ff2438c0d31081 0x120c32048738166)))) (q (q (q (w 0x34c2af862290eb 0xbda43cc05f10ef 0xbd43cf487590ea 0x18f431b86310586) (w 0x1d3417b86410912 0x21d432186370c62 0x34c2af880285ef 0xb0a318c05f0abf)) (q (w 0x11541f8487587fe 0x3541a4487b88ae 0x21fe132865a90fb 0xfc2440c2d70695) (w 0xa8a1f8c3c5078e 0x73424b488384be 0x37424c48858392 0xddc161488781b2))) (q (q (w 0x222e12e82a29113 0x22360e481cd024d 0x1802447c2290501 0x243288013001e) (w 0xd54050834e9123 0xd640ca82e49127 0xf6a44ac2810fc6 0x1944448489785ae)) (q (w 0x226614a82911123 0x1c060ea83bb0e01 0x20e04181790049 0x4220bcc1d70375) (w 0x1eb43e0489b81a6 0x1dac1a947ad8f22 0x1da409d81bc913b 0x13ae27581bc913f)))))) (q (q (q (q (q (w 0x1c0e3e381850e05 0x48a450c2430501 0x8ac10c48a38136 0x11d2452c447087e) (w 0xb341a248a787de 0x111a455c3331153 0x8ac22348ad8662 0x111a115c331087e)) (q (w 0x22be198822b0432 0xb0a458c19310b9 0x1e9413a48b38fc6 0x22de27183d8916b) (w 0x4fe0a2813f0f39 0x6e245cc1d70b41 0x22d40df48bb8ed2 0x22ce3ba88b2916b))) (q (q (w 0x6e413a813b10dd 0x1e72437c769094a 0x10ca45ec04f00a2 0x139c0df48bf870e) (w 0x2306059859089cf 0x6fa461c31b0851 0x1ac2c847658eca 0x1d9a463c0b3118b)) (q (w 0xdac1aa47678286 0x154c17b42dd85ba 0x2326198843e8aa7 0x232e33780d10be9) (w 0x137a3dcc7b90901 0x13d20c5c18b0932 0x13d6365800f0012 0x23360f181e10011)))) (q (q (q (w 0x233e0f181e10ad1 0x18120cfc1a9033d 0x2346334800f0012 0x5760e2841302b9) (w 0x2342293c5270619 0x149418648d18026 0x149618d82d70f8e 0x2400780130c11)) (q (w 0x8bc22048d38cfe 0x235e16b867a91ab 0xb923dec5770f79 0x11fa172c3590fc6) (w 0x5b40e24359835e 0x31422048d982e2 0x237620988a891b7 0xe2624e85470711))) (q (q (w 0x22a22a3c2d70619 0x23640ae48df866a 0x23660aa824a82bb 0x16c2470c2f90585) (w 0x1502471c5b50896 0x194a472c4090816 0xbfc02a48e7870e 0x1fd202ac07d0102)) (q (w 0x1b40e242ff8892 0xb0a0a7c1e5029e 0xeec21241e58642 0x88404688548643) (w 0x1c1e16b87068feb 0xf2a077c04701dd 0x163a42ac42b0816 0xf322c7c48507ce))))) (q (q (q (q (w 0x6141eb43cd82ee 0xe1c386853691d3 0x23ae13582ac8e1b 0x28c10f48ed83c6) (w 0x23c63c788c291df 0xeb2479c2d70dc9 0x26c10f45498a92 0x224247ac249048a)) (q (w 0x178247bc1f103da 0x7bc44848f981a2 0xdbc39a48fb83d6 0x23fe035810a91fb) (w 0x3121c8c2bd0721 0xe8420240c5857a 0x240624382a4880b 0x15a23e3c4850f8d))) (q (q (w 0x120c42845698026 0x1f0624287c090a3 0x220a46cc0bb11b1 0x1d543fd48838906) (w 0x20863c388208ff7 0x1eb2160c2b30581 0x4640c547ad890a 0x208e24488228317)) (q (w 0xfc23f8c4830fe1 0xe6443d43f1872e 0x4fe08b813e90f7 0x1c22c2c3970b09) (w 0x15a2037c06f000a 0x122423940718272 0x15a600688b088e7 0x1c0a380c48d0e01)))) (q (q (q (w 0x19a44684703890a 0x117e22f84409163 0x89a014c0290059 0xe1c1d6402d82aa) (w 0x87c003878a844f 0x28605084468f17 0x234636e83bb0de1 0x11020a4c4d50291)) (q (w 0xc6c2d143b5876a 0x1b641dd86ec89ab 0x1b541dd86e29207 0x3c00984da920b) (w 0x241e0f181e1119a 0x2400780130a41 0x53412249098d9e 0x41416b85429217))) (q (q (w 0x150e10988d4820b 0x235622f81530a81 0x892486c213087a 0xf8a112c261014e) (w 0x101e17082dd080e 0x243e404816b0879 0x1b3c365844b0da5 0x1d1422584f49223)) (q (w 0x2400780130a42 0x4c09249119222 0x244e1ce8009001e 0x47a48ac20d00e1) (w 0x112c37349178026 0xd8c35c49198dd6 0x112c32d491b8bf2 0x29405388bc923b))))))) (q (q (q (q (q (q (w 0x1f1a053c0fd01f6 0x91a07dc7c10926 0x124e109843d005e 0xbc0a88915048d) (w 0x247e05c8246805f 0x91c12481531229 0x165624185949243 0xbfe1a482ff08ed)) (q (w 0x1c6c384853b0b02 0x54405d82489247 0x3c00985ba82a3 0x16ee2e680090b9a) (w 0x14c2492c4710869 0x1b0c009800f0012 0x24a638e8724924f 0x24ae00980090241))) (q (q (w 0x91c116816d0272 0x244c22f492d8496 0x3442f5492f84d6 0x24ce08487251263) (w 0x22de0c288b70e4d 0x9dc0c280d10be5 0x24cc25f873f04ea 0x1d660c28758926b)) (q (w 0x24c249bc3870d61 0x103417b493181be 0x24ee2a386549273 0x24f60dd87210e49) (w 0x136a00bc00f002d 0x24fe00780130012 0x4c27a49418d7e 0x1f4e3e9827889eb)))) (q (q (q (w 0x1ce60dd87390619 0x12024a1c05d1279 0x50c36d48bb9176 0xcc445949458cb6) (w 0x1f8c3dd82c2928f 0x121429b49498662 0x253603583109297 0x12824a7c0d10e1d)) (q (w 0x119439583ad0892 0x12862bb849f0f92 0x6f24a8c1d50549 0x94c151495380d6) (w 0x255e031849892ab 0x1efe3df86f30d09 0x2566246848b0dd1 0x20824adc3e711d1))) (q (q (w 0x159a4aec2bd0576 0xd2a4afc4850636 0x174084473d8e7a 0x21b24b1c0df12c3) (w 0x115c1c4486d8892 0xf1429143898896 0x964128849c92cb 0x20fe169883e84b3)) (q (w 0x20524b3c55507ad 0x12c41fa496981be 0x25ae056859087eb 0x25b61f389671295) (w 0x230a4b7c5850759 0xf441a5497183ba 0x1ddc17f43d188f2 0x1d0408642ff8eda))))) (q (q (q (q (w 0x252a4bac27912e7 0x14544aa49778f1e 0x25e629a88028a2b 0x1d1a19ec33d08b1) (w 0x71c399497b8406 0x25f616988408e67 0x1eca4bfc0d11035 0x7542c447b38e7e)) (q (w 0x12043b489529303 0x1d6616b875892a7 0xeb41d882d10791 0x20e041842a9307) (w 0x31a4c2c23108bd 0x5f40c18141027a 0x1ee60c287b8827b 0xcf6219833d086d))) (q (q (w 0x10ca4abc06712ad 0xc8c3f6447188e2 0x262638e810c930f 0x262e2078391076d) (w 0x9d24c6c7210375 0x83c413498f830a 0x9d404888649323 0x2b437f486584f2)) (q (w 0x25b61c3896c9327 0x208a315c62b04ed 0x177438c49958892 0x116e107845a8bbb) (w 0x1c66384850f12a1 0x1274176855d07f1 0x1c5a2aec8e907b6 0x1edc1ed49978776)))) (q (q (q (w 0x8b412249998ec2 0x37c403499b8452 0x1fb61b787ec933b 0x22324cfc06b0e49) (w 0x1ac49e49a192ae 0x1424251899e9347 0x26960c280df04f2 0x23d23dac2d70f69)) (q (w 0x6143e949a7829a 0x26a60e986fc8fa7 0x1e224d5c0590b21 0x9342cd49ad80ba) (w 0x1c2428787948b37 0x26be03581ba8f2b 0x21fe3d3887f0b7d 0x1e9e3d387c30b85))) (q (q (w 0x1f0e09c800f1255 0x24ae009800f01e1 0x182a4d8c05d0b65 0x1b2c27a49b383a6) (w 0x26d603085b089eb 0x26de0e9806109c1 0xf7602483dd10a5 0x168a429c11f0489)) (q (w 0x2b446249b980c2 0x26f6035830e9377 0x26fe2fa80d30d69 0x922397c72f0375) (w 0x131c44d489f913e 0x270e06f88109383 0x164424080ad113d 0x1c8e3918804913f)))))) (q (q (q (q (q (w 0x227a4e2c1f90e8d 0x54c47a49c780d6 0x272e0c288149393 0xa9c09d824d0491) (w 0xc4c18649cd837a 0x1400380f0939f 0x24009801693a3 0x274e06f8644802f)) (q (w 0x1b8a429c12310a5 0x12cc05b47ab8f56 0x46408b81be816f 0x275624687188967) (w 0xd224ebc13b1175 0x12624ecc34b0652 0x95448449db807a 0x4c28d49dd9122))) (q (q (w 0x143228dc00f0012 0x277e00780090026 0x1ab4306868d0e91 0x1a3602c807e8c1b) (w 0xd5a28fc51f0bc9 0x18b21abc2d306b6 0x1d3c39346ad80d6 0x10dc282827a93c3)) (q (w 0x1416068810884f7 0x226a4e0c9c10a79 0xb5c43849e380d6 0x19b44b185ac90e3) (w 0x2796035850492c7 0x24224f3c06b1265 0x1faa4f4c2970526 0x3443c847eb81a2)))) (q (q (q (w 0x27b633985f913d7 0x27be33781850dbd 0x19ba45ac1851169 0x1c7449948b99172) (w 0x1ece3d984be8e3b 0x43247cc8f90c89 0x344390c1bd0e42 0x3442cc49f180d6)) (q (w 0x232c0eb89f38b42 0x9ee1c3827a93eb 0x24224b1c9630d65 0x2430749f784d2) (w 0x277a307c013001e 0x1abc30749df8d8e 0x27e60e389c68c1f 0x277a00bc5a9002d))) (q (q (w 0x17ea4fdc1eb03ea 0x9ac39b49e393c6 0x27f63f884f48e6f 0x22024ffc99b11e9) (w 0x183a29ac1090a6a 0x22a2500c2950522 0xc612483450062 0x110a1efc3df069d)) (q (w 0x24ba501c331045e 0x1aea502c26900e2 0x20d2503c67501be 0x24ba46ac12f11aa) (w 0xa14489492f84d2 0x2ec0924a0988be 0x27f44844a0b8172 0x27b437149fd8c4e))))) (q (q (q (q (w 0x1bac3f886e693db 0x19d40c286e4941b 0x6fc01f8108941f 0x1c6c24084a30ed2) (w 0x4bc4e4406380c6 0xf361e683b69393 0x1f52506ca0d0dd1 0x245a508c0710012)) (q (w 0x3e00781390012 0xf3248bc3bb1051 0x1743e943cd8686 0x19bc36f88cb0b5e) (w 0x285614a89de9427 0x275a50bc7b91161 0x34c33249d7830a 0x71c4eb4a198bc6))) (q (q (w 0x275e47a88b1124e 0x1e42281c50313d9 0x209a4f6c4bf0e7e 0x1742824a1b8452) (w 0x7bc4c8829c943b 0x23d24c8c2ad0fba 0x8a43c5c8270f16 0xc8250fc7a9104e)) (q (w 0x16d42d685af07ce 0x83c50b89269443 0x285e0d8882703f2 0x1b9c36f8919117d) (w 0x1b54225884c9447 0x289636b86dd0db2 0x201a513c0950581 0x17444f4a2981a2)))) (q (q (q (w 0x28b620585d29457 0x1afa28dc5ef0a35 0x75c39748bf917e 0x5e60308178945f) (w 0x208a518c7c10d69 0x1ed42f94a338896 0x8bc46445eb8bd6 0xe601c807c8f6b)) (q (w 0x252203ec1b10f7d 0x7bc4fd47bf873e 0x241e35f89069293 0xc824b8c48d12e1) (w 0x4642c943218912 0x47608e83888b27 0xfd21c4c1a91259 0x46c09e43998732))) (q (q (w 0x31e08d80c6827b 0x4721fac12f1219 0x12142b3411d8736 0x13d448888be8acf) (w 0x22fe0fc8071124e 0x24363748a230dad 0x1052014c3390051 0x7bc475492d8362)) (q (w 0x91c477803091d7 0x91a4fdc2a911df 0x8540774a238552 0x28d62238353069e) (w 0x10fa478c1d711e1 0x75c2d64a378576 0x9e40c289ef1473 0x252a51dc4bf0e7e))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc37386e113c2 0x1f1c33649e18ce2 0x28fe06a85fa947b 0x290633283630bc5) (w 0x290e41487f111a1 0x17ec522c05d1135 0x2422523c5b50d76 0x292e1488a49852a)) (q (w 0x2422526c0df0fa5 0x2422527c2850506 0x292c2fc4a518522 0x29561b6863a94a7) (w 0xc823b8c36d0ee1 0xc6c3814a5787ce 0x8c41da899a8e07 0xe5410543b5841e))) (q (q (w 0x9e44ad872d0122 0x1cb61f387b9030a 0x11e4093836709a5 0x256e1b6838286cf) (w 0xbda52cc1e305ed 0xc4344a5b8826 0x20a4521890290d3 0x1e3440d85aa9207)) (q (w 0x297620882f69487 0x117a52fc9031419 0x7845284a618506 0x277a528c2ad03c6) (w 0xab40f181e10522 0x103446a882694c7 0x10242a082130a86 0x227c02e85ac8a87)))) (q (q (q (w 0x1c242b0842507ce 0x299651585b2884b 0x16aa533ca2b0b5d 0x28ac5104a699456) (w 0x1c242b08a6514d2 0x210c1224a21822a 0x71c4a48a669087 0x238c42685ac94cf)) (q (w 0x91a471c1d70b6a 0x16bc0fc805d12d6 0x288408a88e3121a 0x1d842b687090b02) (w 0x4540eb85b291c7 0x238e51088e30dd2 0x1e6e49389110f35 0x42c03d80c108d5))) (q (q (w 0x159426384af0aee 0x1ee18d88c30ad6 0x6401786910931 0x63c20384df10a6) (w 0x18c19c81190346 0x4ec13e8211037e 0x1dd401880cb0116 0x2b40848249048e)) (q (w 0x1c6c2c8874f0946 0xf3c1c782710a6e 0x105414289c700d6 0x11941dd86be80c7) (w 0x277c48489111422 0x128c08580ad050a 0x1ac384871b0aea 0x18c126826904d6))))) (q (q (q (q (w 0x1504530406385ee 0x1ac4c440c18426 0xeec17f8548871f 0x1904321863906c6) (w 0xe3c2ef86330c7a 0x3941c280cb01da 0x4ec056845f032e 0x247c123812b023e)) (q (w 0xa144978493087a 0x18c109895d0182 0x306069810480c7 0x241c4938a5713bd) (w 0xa0c072c1e3038e 0x41614287090ac2 0x2b4095c9ab0389 0x65e122824904fa))) (q (q (w 0x249c4ef89111099 0x4141418197029a 0x41614287090b02 0x2ec09181930255) (w 0x84410688cf015a 0xeb409d82450492 0x1b9436e88d1070e 0x1bbc36986ab0dd6)) (q (w 0xd52091c74b0f92 0xd6c48d824504fe 0xa1c52787c1029a 0x1b8c1c384a705a6) (w 0x41437686e90db6 0x1c242c080630246 0x392082c7610f6e 0xeec4a040e583c2)))) (q (q (q (w 0xa144ef891108ca 0x9a412687090aea 0x9ac527810504d6 0x84c5304105820a) (w 0x18c2088541020a 0xab447182f680c7 0x23d40b5878a820b 0x48c0978a1a8247)) (q (w 0x25dc0724105820a 0x78c0d8876f13be 0xe1c37240e583c2 0x28c42583ae8257) (w 0x23d410f813b0486 0xa542f941978452 0x8363368927100a 0x17ca10fc3090b1d))) (q (q (w 0x19b410688050522 0x5341d78591043e 0x91c12280ad0276 0x120426383bb032e) (w 0x25ba106c74b0f92 0x17f4122833b0276 0xfbc1c381f903fe 0x19bc2ca847507da)) (q (w 0x1a7448c86df121a 0x289410686e70c32 0x1d2c2c0856d0f92 0x210a106c7090ec2) (w 0xe1c3a587c9032e 0x1bac37286dd11a2 0xef43a4421f8dde 0x27fc09d83ad077e)))))) (q (q (q (q (q (w 0x114c22882eb0302 0x155423a847907ae 0xf9c1c385810a9a 0x19cc37187091296) (w 0x1a9436686e90db6 0x87c10686ed0c42 0x297a082c063020a 0x87e082820d849a)) (q (w 0xbac19f84530e91 0xefc1de847908ea 0xf9c36686a50c42 0x1c242c081a1070e) (w 0x163a121c94b0aaa 0x15541ea82430ab2 0x252c1f383870a9a 0x1ba436d86e31212))) (q (q (w 0x9ac10f86ed0de2 0x2902082c10504d2 0x11d423c84491192 0x87c08788b8843f) (w 0x71c0e582ad0e5a 0x10b41f3832103a2 0xab408a85b48397 0x283c43781c703ae)) (q (w 0x454212421f8cea 0xb0c1bb829c8487 0xc4c12183830356 0x1a6c36181c70852) (w 0x45451c8242871f 0xe3c0978a168487 0x72c12182ad0356 0xeec2a08233043e)))) (q (q (q (w 0x16042b08481094a 0x72e3b087b70e12 0x13b4269831d03bd 0x245c0b284b1024e) (w 0x163c177829d0342 0xe6c3e0833f0776 0x44c1f3847508ae 0xd0422241df853e)) (q (w 0x11240ef820f048e 0xc840e382ad08ea 0x264c35d41df87ce 0x394107822b048e) (w 0x18aa10fc6750a82 0x1294263880501a2 0x44c2fd42438902 0x19d410f82ad0486))) (q (q (w 0x1aca10fc481098e 0x83c11582471326 0xbbe336854101ca 0xab412181130be5) (w 0x87c0ef866d05de 0x1bd437b81cb05ee 0x131c2b085810f92 0xeec24087090e96)) (q (w 0x72e08280630a82 0x1ac20efc18510dd 0x83c11582471326 0x71c0ef82f7120e) (w 0x44c2f8421f898e 0x112446486b106c6 0x87c15687c108ea 0xf9c24087090b02))))) (q (q (q (q (w 0x72c36e866b0daa 0x72e08280630a82 0x1ac410fc4491191 0x90e23c836308ea) (w 0x2012177c1df05ed 0x19ac3c6831d8c56 0x264c35a438f8be2 0x394107822b048e)) (q (w 0x71c177866f0a82 0x19bc24084c70dbe 0x17d4465831c81cb 0x19bc24084a5098e) (w 0x72c07282ad0226 0x22b2072c10500c6 0x93448b41cb83f2 0xa5449f420f81ca))) (q (q (w 0x1c242c082430be2 0x1b7435f86d507ce 0x9a40828541041e 0x2052107c0e504d6) (w 0x1ad41b180d507a2 0x160436f86eb0f6a 0x90e3b087770e12 0x277c12182950be9)) (q (w 0x9a4135820f0cde 0x414031854101ca 0x11d410f891a81cb 0x71c177420f88f2) (w 0x120408982ad14a2 0x9ac524421f8ce6 0x83c10f824384d2 0x1b8c1f387090b02)))) (q (q (q (w 0x41407286f10dd2 0x28aa072c0630a82 0x4162d082f71172 0xa741148411104d) (w 0xab44ff81ab02d6 0x65c3d48826841f 0x252c2a683bb0822 0x120426384a5071e)) (q (w 0x39210fc06301ca 0x16ba107c063041e 0xbbe08a88cb07f6 0x83c10f8481098e) (w 0x4cc14e420f80c6 0x4ce20889910fba 0x1ac44f89f50211 0x87e08a8481098e))) (q (q (w 0x83c20882f70266 0x1c8a107c0e500c6 0x1d2c26387c9032e 0x19d436e85fb0902) (w 0x16d447884c2832f 0x1ac06881150212 0x65c208813305ee 0x1bac46886750bf6)) (q (w 0x4ce0728063041e 0x21ec1b34197841a 0xf1c1e2845508ae 0x1c242c088290e16) (w 0x1af42f889410342 0x68648b86130d2a 0x1cec13b87f710f9 0x20ec161420d8a02))))))) (q (q (q (q (q (q (w 0x9340d0420f8662 0x686099826b04d2 0x35449181f90a89 0x129410786b506c6) (w 0x1b1c33785f50902 0x3940cb895d0342 0x245c36e419780c6 0x4cc12681970dd6)) (q (w 0x65e09789a68267 0xab414884110245 0x18c07281330226 0x68412689028343) (w 0xc7614881228343 0x18c08982ad14c6 0x9a41358a1486cf 0x68609981a106ce))) (q (q (w 0x2b446188010ad5 0x7bc12485a106cf 0x22c403583bb02d6 0xf8a1c7c1c70cd6) (w 0xb0c1ce86af107e 0xe0c1ad836f06ee 0xc840bd831307ca 0x1e3c43787770852)) (q (w 0xeec4a584810ec2 0x12a1dfc2ad038e 0x5ec065804d05a6 0x9d413b8079061a) (w 0x130c39f84ad0a7e 0x228c18d810b097e 0x1bc0fc80ad0176 0x7bc12282490b56)))) (q (q (q (w 0xefc4a0806b02d6 0x71c14882f7071e 0x1f741488a67055a 0xe3e17b8113055a) (w 0x93448b82951281 0x9ac50a826b04d2 0x2574099838f04d2 0x18c07281a10822)) (q (w 0x9241b385b4871f 0x1ac313816b03de 0xab43ee8291038e 0xa5450243678226) (w 0x23441b383bf84d6 0xbdc1c786d30dd6 0x39409981a10822 0x68610f82f68267))) (q (q (w 0x17e420889e505ed 0x19cc24084c701ca 0xab210fc13300c6 0x90c18eca51063a) (w 0x4cc031821f0226 0x24240f78a6480c7 0xab43ee8291038e 0xbdc10f83bf0226)) (q (w 0x4cc36780630822 0x75c44f406381ca 0x2b414289210b52 0x18c08a806b118a) (w 0x288a072c2a905ee 0x1f34193843503f2 0x2b41fd80cb137e 0x1d8446284c70ada))))) (q (q (q (q (w 0x18f408a85af0902 0x104c07286e71232 0x4ce0d080e580c6 0x4244fa87f113c1) (w 0x87e0358481098e 0x16d2121c1d70e05 0x87c33a85fb12fe 0x93408a840f043f)) (q (w 0x39403182f70266 0x4ce13589c881cb 0x396031841301c9 0x84c46a82831411) (w 0xd8c17f4367881e 0x24d43c881f90d66 0x24cc25f873f01a2 0x17cc1f385ea871f))) (q (q (w 0x24cc25f87b7071e 0x3941b381a0871f 0x128c4b041a180c6 0x1e4408a85090b5e) (w 0xefe33786df1196 0x16d40eb805d0e5d 0x17ec50780d1022a 0x19b21e2c6eb0cea)) (q (w 0x168445c840f12be 0xecc1a243d185ee 0x280c117823f087e 0x1ac1c7822f8662) (w 0x68408a83d1081e 0x18c072836705ee 0xd9c17b840f077e 0xbdc1e2806301ca)))) (q (q (q (w 0x18c0728367081e 0xeda072c0630826 0x54c0b989210686 0xab40d581f70262) (w 0x5cc475879a82e7 0x39414182ad0356 0x686031840f0722 0x5ca0f7c1ef02e5)) (q (w 0x8fe14182ad1292 0x8fc0d081ef0c4d 0x18c20782830722 0x68607282ad0356) (w 0x27fc09d895305ed 0x39415681c70342 0x93414289fc8343 0x7be0d0826b04d2))) (q (q (w 0x22c4068806b0fa5 0x71c0f5851b124e 0x8fe3ba81e483d7 0x9411f82410799) (w 0x7ac3cc81ad026a 0xe4417b826b04d2 0x9340728063043e 0x103c0f782f70342)) (q (w 0xed414e41a180c6 0x16820f7c2ad0356 0x284c1c7866d12be 0x28ec499421f80d6) (w 0x87c120c8b913ea 0x21c435d421f80d6 0x1bac37285fb0b6a 0x440f2421f843e)))))) (q (q (q (q (q (w 0x8fc05d803900e6 0x1e640d68135004a 0xbdc135826903d6 0x7bc117821f004b) (w 0x684207836705ee 0x18c20980e500c6 0xe2039c2870073 0xa444eb40e58226)) (q (w 0x9a44fe41a1855a 0x6860d081eb849a 0xbdc03180e50266 0x103c01c829500e6) (w 0x9dc51e421f80c6 0x12fc261873f0f1e 0x40c18980cb021a 0x2ac1bb80530706))) (q (q (w 0x257405681f90586 0x283c49e86ba80a7 0x24f435a40ab8cea 0x2ac029866f13de) (w 0x39c1b7835280a7 0x214c03580530662 0x92410a80bb12ba 0x71c0988153106a)) (q (w 0x103c15681f70522 0x1494332405385ee 0x249a073c66d0b42 0x40e14a8a01149a) (w 0x8bc035826901ce 0x18c207805304d6 0x37c3ac40e785ee 0x16b42d3810d87ce)))) (q (q (q (w 0x8bc07388b903ae 0xbdc031840f00a6 0x16d40eb80aa81cf 0x14c117806b01ce) (w 0x285417b8063081e 0x18c029826904d6 0xb4c1b7884480a7 0x1ac45b81030fa6)) (q (w 0x22c4313892707ce 0xab414881c71292 0x43430740ab852a 0x22c44ef8627124e) (w 0xa540558269045e 0x87c207805311d6 0x18c03982f701ca 0xe603184130072))) (q (q (w 0xfec03c80f701f5 0x1f1c2b584c7095e 0x1ac2d981d70636 0x14e08981150bf2) (w 0x14c0b9826b149d 0x1904374840f0dc6 0x1cc4758a4e80e7 0x103c1c886e300a6)) (q (w 0x1eaa029c6410dd2 0x75c02e872f081e 0x4542fc85b301a2 0x14c33986e90226) (w 0xe403186f10c82 0x2b411f838280e7 0x3443d6897506b6 0x1ac12185b314a6))))) (q (q (q (q (w 0x1ba436786e30f56 0x14c33981330c82 0x18c039840f0de2 0x17412140538072) (w 0x45401281ee80e7 0x1b8c33980730b66 0x190437886e9081e 0x18c02983670072)) (q (w 0x16cc08a88eb1496 0xd9c371867300e6 0x18c3208053081e 0x104c01c86e90de2) (w 0x219c018402580c6 0x1ac2c880ad048e 0xe622587610ada 0x56a029c4570449))) (q (q (w 0x16c40588053039e 0x1b242ea85f70dc2 0x4ec0df80390d42 0x22c123824903f2) (w 0x227c2c88109015a 0x1da438d84a300d6 0x9420482f70902 0x113c10440398552)) (q (w 0x13cc19384370bfa 0x32c06784990f9a 0x1644084808b0162 0x16d4523838700ba) (w 0x1b742fd86ef0bb2 0xe431286a90dca 0x1c6c3b084a30ada 0x1024138823305ee)))) (q (q (q (w 0xe608a8287004a 0x7ac4138283117d 0x1cdc14287610ada 0xe601284090072) (w 0x17dc33889eb0dc1 0x287c12687f100a7 0x18e17b8481094a 0x28742da40798226)) (q (w 0x45403c86750bf6 0xbdc38d84a30226 0x1e601c80250812 0xe4012840900c5) (w 0x19d44f285fa80c7 0xbdc38d84a300c6 0x1cdc0d040638072 0xbdc2048025052a))) (q (q (w 0x9403c80630072 0x17f422982088073 0x1b8c1938387086e 0x126420484f30f9a) (w 0x32c06880cf0d72 0x42444d80af0162 0x174251856d0b22 0x175c2d9871b0ec2)) (q (w 0x8cc08981150bf2 0x1bc43528621004a 0x1e639b8a4e80c7 0xc72055c4090a05) (w 0x1e4055829513ee 0x190437680630e6e 0x102c01280390db6 0x29142d04039804a)))))))) (q (q (q (q (q (q (q (w 0x279c031c6650bc6 0x45403cc71b0946 0x39619888208157 0xbdc20485410156) (w 0x44c01c80250a86 0x21540d787988157 0x1e40fa8323055a 0x2ac39b80e505ee)) (q (w 0x942a184090a82 0x6144b440798072 0x22b43c3807081cb 0x249c072860f0662) (w 0x1e414a82911162 0x150417b80ab0e6e 0x9401c84090a86 0x1e606f89ec8073))) (q (q (w 0x1034012840b0071 0x9ac0cb4025804a 0x2ae14480248073 0x77c0c289f51029) (w 0xbdc4dd89fa81cb 0x94073c2930156 0x3ee09182ac81ef 0x40e4588a290a35)) (q (w 0xa4c07b80fb04d6 0xbdc01282970532 0xdb451a40f78156 0x436236882681f7) (w 0x258a07dc33101f5 0x1c6c24084a301ca 0x45407d82f7020a 0xeec03d40e58a82)))) (q (q (q (w 0x19ac2e088b90b42 0x1ee03586730cde 0xcc41b683df01f5 0x414035871c820b) (w 0xaa4072811500f6 0x3dc05582f70532 0x27e4156407b804a 0x40a03dc2f700f6)) (q (w 0x9ac072c299052e 0x9417b829300f6 0x22f407c407b8156 0xa4c4ef40bf817e) (w 0xa5c45840f7852e 0x41602f85b28207 0x249c27a813b044d 0xa5c149812391ea))) (q (q (w 0x1d2c48b87c9049a 0x9420880390776 0x1ec08a81131486 0x25fc2d941738156) (w 0x2ac0b986730bf2 0x19920b9c1150226 0x19b42f185a110e2 0x7e44988746832f)) (q (w 0x208c22484410343 0x21c43584197832e 0x73e36a85f10b56 0x17e42d988710d71) (w 0x3ec0e781970dc6 0x10442a080ab02e6 0x454089802500f6 0x48c126882882e7))))) (q (q (q (q (w 0x48e3a587c90776 0x110446482990341 0x242409188230892 0xa5c47689411162) (w 0x150405581730526 0x48e012807b0822 0x3da0b9c11305dd 0x23b44ef40f78072)) (q (w 0x3dc22d8173052e 0x1504091871b0946 0x2ac012807b0822 0x128c499806280f7) (w 0x45403581130e36 0x150408980e701f6 0xbdc03d80250812 0xb5c30740638156))) (q (q (w 0x23a41ed83e514aa 0x6144a084f5070e 0x24c2073c409124e 0x39c14c827901f6) (w 0x12043b084a50f6e 0xa5c49388b1030a 0x150403187370526 0x2ac01282f70812)) (q (w 0x18e03d840d00f6 0x1da408489f50375 0x61438d84810946 0x16b203dc2f700d6) (w 0x40c03d85f312fe 0x44c031840f0266 0x2ac01281150526 0xd3c065897c80f7)))) (q (q (q (w 0x1994198836d06a6 0x19b42f185a110e2 0x28bc2d340e78cde 0x282c1a240f79262) (w 0xd4c1a783b3008e 0x3ee198836d01f6 0x6144d280f70d69 0x3de08a806b0226)) (q (w 0xf1c0a584cb0aad 0x109c0de802307ee 0x16340be82d51186 0x48e420878f0e9e) (w 0x130c0eb831b1286 0x1b7c37185ad01be 0x3ec07b86b312c6 0xbdc03d806b01ce))) (q (q (w 0x8cc08981150156 0x18c20783a508de 0x4cc072407b804a 0x18c14482f70526) (w 0x23ac08140ab804a 0xa4c207829901ce 0x904498872e81cb 0x130a073c06b030a)) (q (w 0x24c418d89430246 0x16b435989630482 0x3ec07386df0dc6 0x3941d2846f0466) (w 0x1ec14482f700d6 0x940558063081e 0x1ac03c893281cf 0x23ac14b89270c1e)))))) (q (q (q (q (q (w 0x39414c80fb01ce 0xa4c14482f70156 0x94031840f00f6 0x18c20580630826) (w 0x1ee108891e80f3 0x236a055c2650e01 0x257410980c5130a 0x84c3b187d881cb)) (q (w 0x3de41c86fc81cf 0x138207dc9d505ed 0xd4a081c28102f6 0x15f433d412386e6) (w 0x6c4ed41738d06 0x27543744197824e 0x73e1b985f88343 0x22a20efc2150c69))) (q (q (w 0xb5c4a641eb8672 0x27604e88a883df 0x9e210ac0a3106d 0x27c050421f941e) (w 0x8961c388968143 0x251a117c4090dc5 0x152c13b423f8172 0x90628b85090546)) (q (w 0x2162014c0070051 0x2e445542438422 0xb7c0768354853b 0xb7e199871485ab) (w 0xb0a177c7310585 0x20ba18ec6cf0d4e 0x19d219cc75f041e 0xd0e336866f0f82)))) (q (q (q (w 0xd9e15687930f31 0xdde363869f0585 0xaf415d80151149 0xe463d38646871f) (w 0xed624484830dd5 0xefe37288810d75 0x1aca1e2ca3f0d75 0x121437443c79462)) (q (w 0x17c2d343cd8906 0xd221e8c9c30b22 0x35439e43df81be 0x16dc41585e087db) (w 0xb5c1f643f78bf2 0xf3429c86b4880f 0x109e2428538884b 0x101a214c9c51245))) (q (q (w 0x1d044994435830a 0x1116498806b0f22 0x1d92236c0df0851 0x109c2f944ad8286) (w 0x21b423b44af8bea 0xf1e40b83c68963 0x117a214c0d50851 0x2202270c137073a)) (q (w 0x1782276c7c10e86 0xed437845018166 0x11b63bc846c8a07 0x1ae42e486170cf5) (w 0x11b63bc835b08da 0x102c1e68429095d 0x1acc2058424895f 0x10961ad840f095e))))) (q (q (q (q (w 0x120c10cc0790431 0x1e1c36784e1066a 0xfbc2f544af826e 0x10242c282f70be6) (w 0x17d422b8455081a 0x15d412d83bb08ce 0x16dc2f083f70f6e 0x17e42f885db0bce)) (q (w 0x1e421487610e12 0x17e420386e287ef 0x120c20684090f56 0xfde13883f7079a) (w 0x183420483ef0d65 0x11541e183c10d6a 0x11dc235891708ae 0x1db42ba825b08f2))) (q (q (w 0x1e43b087090c9a 0x1ae42e486b10906 0xb0c21282e707ee 0xd6c23684af1112) (w 0x1843b343ef84e2 0x109616b84a687ef 0x143c28987bd0419 0xd6c24582650546)) (q (w 0x8361e285fb0d76 0x9c4206821f05ed 0xed43b0421f878a 0x14f43bb84a5043e) (w 0x87e1e286f1077e 0x1e448b825b0cb9 0x102436e83b50dd6 0x834345821f081e)))) (q (q (q (w 0xd6c44486f10bb2 0x2082106c3ef0da6 0x19ea10fc5411092 0x1a121dac6b90916) (w 0x191a1dfc77d12b2 0x41a1f7c391101a 0x10d436144298eba 0x86222bc6af0bde)) (q (w 0x1b3c2448441066a 0xddc09b839d0f0e 0x1b7a10cc3750e9a 0x1ad2233c6e30912) (w 0x139a236c6b90912 0x7b421544af8166 0x8641d182c28a2f 0x122436b421986ea))) (q (q (w 0x118401945258db6 0x122418d85b288c3 0x150e3a9874c8a7b 0x1b0a2a2c20d04e2) (w 0x15122a4c7871092 0x1d322a2c20d06f2 0xd6c20682f708ae 0x8342a28299041a)) (q (w 0x8342a282710432 0x115c204821888af 0x836138820d0a8a 0xaec21f847d12b9) (w 0x8361068219857a 0x1a2a22bc5010b6d 0x11f63bc86f10916 0x140640582131049))))))) (q (q (q (q (q (q (w 0x14be341852f0bc9 0x19b410fc40b043d 0xa8a2a2c47d06b6 0x1464297854b90fe) (w 0x150420685010902 0x8341ad85450816 0xe14212452f88fa 0x160419385511042)) (q (w 0x19d43378343068e 0x18521a1c47d0cda 0x14e4341434790fe 0x11f41a3868b0d0a) (w 0xbfc288434786b6 0x174c4df82650ffe 0x1ac08143858dd2 0xa9428882ff0196))) (q (q (w 0x278a081c38503aa 0xbfe2fd86e512f2 0x1a0c2f280d309d9 0xbfc23e81030d0a) (w 0x104c17a83470426 0x14bc1ad820d0686 0xd0e2bc85f28207 0x1d843bb834901a6)) (q (w 0x3960728500868f 0x15044108327068d 0xd6c23e8103068f 0x120412a881c8207) (w 0x168434681088693 0x1bf440d84c7038e 0x197c2f180d30902 0x8341bd82fb0606)))) (q (q (q (w 0x245a17dc47d06fe 0x1a2434286810722 0x11f424085190a96 0xd044e887d48607) (w 0x20941f084430fb6 0x102418182130a02 0x40c20782fb0822 0x3941a4864c8207)) (q (w 0x1aec23e840b0a82 0x19ec35c820d0cca 0x11f41ad83c70206 0xbd2072c1030d76) (w 0x102435a841113aa 0x396081867b01ca 0x1d843bb88470685 0x17e44e088468207))) (q (q (w 0xbfc03581030906 0x215440f842a85f7 0x208419382fa85ff 0xd6c20688e505ea) (w 0xc0e1e6850285f7 0xd0e2fd88030dc9 0x20841d987831189 0x1ddc1a18103064e)) (q (w 0x104c17a83030ec2 0xbec181834706b6 0x23042e4410386b6 0x193420682f500d6) (w 0x1aec35c8483004a 0x120c1e380e50206 0xd6c08186bb0d72 0x164444d84568207))))) (q (q (q (q (w 0xc0c24084c700d6 0xd0e069870e85f7 0xd1e2eb85f90cb6 0x9420882fb05e9) (w 0x40c07284090606 0x2cc382846a85f7 0xbd403585c904b6 0x1ad432684110776)) (q (w 0x9417d86b90d62 0x40c20784090606 0x121c33d402581ca 0x12142c540e58d76) (w 0x50c2cf410387ce 0x152444442fb8b56 0xd6c23e80250693 0x127c258872a86f7))) (q (q (w 0x1d843a581430eda 0x103431985010c9a 0x199435d835b0d72 0xdec07286b10cf6) (w 0x396106840b0a82 0x19d43398483043d 0xa1c106835b0cda 0x199210fc02501ca)) (q (w 0x394106821f050e 0x19a444440e5804a 0xdee100880a843f 0x174c1bfc0b311fd) (w 0xd6c1a443858cae 0xd2601280e50606 0x1aec181835b078d 0x482072c0e50692)))) (q (q (q (w 0xd6c21343498326 0xf8620880e4878f 0x87e106821f0049 0x392221c8890049) (w 0x95425044878812 0x1284143867e8943 0x1b3c1dd81430e96 0x1b1c35f86510c6e)) (q (w 0x87c072840f0886 0x121c181802507c2 0x84c270888881cb 0x9610f802501ca) (w 0x39636b81430cad 0xa9a10fc1d5135d 0x921f0c4a10a26 0x83610686690e9a))) (q (q (w 0x1b3c33f848b0a91 0x941ad874d0d5e 0x121e328874c8887 0x27740a183bb07c1) (w 0x4d435f86cf03aa 0x1d341bb81370262 0x104417b83bf06ea 0x94221840f0812)) (q (w 0xc6c03084ea86ef 0xddc33f874c87c3 0xa240128487004a 0x1d321bbc025041a) (w 0xdee012837b073a 0x941bc85430049 0x8321bbc37706f6 0x86401283770512)))))) (q (q (q (q (q (w 0x236405c8120804b 0x8b4123420d8496 0xdde15e8a368433 0x263a1bdc4010a2d) (w 0x10aa200c7270f4a 0x10160968171080a 0x1994336855f0bc5 0x3d607a87ba8887)) (q (w 0x1ce2250c7f9020d 0x296a258c2d7030a 0x22840e244e192a2 0x42a275c19301da) (w 0x140602e84ed931a 0x140e19d80930a39 0x273204ec0070139 0x8ea289c5190ed2))) (q (q (w 0x122c30a4517827a 0xd32297c2650a3b 0x84408f45438a4e 0x1516124824702aa) (w 0x13b22a4c44b0d15 0x34c28f44ed830a 0xe1c371451f81be 0x154602f85ae8a97)) (q (w 0x197a2acc1bd05ed 0x1f0a2afc6730916 0x122c3414565845a 0x122c469456b8dc6) (w 0x122c304456d9212 0x155c1fc45798a42 0x4400a85788aaf 0xc7c18e45798016)))) (q (q (q (w 0x11f423787810916 0xe4218ec381082e 0x15e4161431f90fe 0x4c409a856c8723) (w 0xdd43cf457d826e 0x196c24586468b17 0x15f42c583908b53 0x1d44150439188fa)) (q (w 0x157a150c2530286 0x11a41a345ab934a 0x11242a984f70aea 0x16a418f847d08fe) (w 0x114024830489ef 0xd3406585a50502 0x13dc0fc8447064e 0xb0c1dc84a30a76))) (q (q (w 0x5dc21e82d70a82 0xbdc2d5828f02de 0xf2c2be8579081a 0xe4418e856b074a) (w 0x2cc2eb404588fa 0x15ec27e84690476 0xc7c2d48143008a 0x11242b585ab087a)) (q (w 0x5bc0bb83b908fe 0xe9420682f70796 0xa6a022c47d0722 0x22b43df827f01fe) (w 0xc741c18045076a 0x4b42a0847d0f62 0x1161c883a50796 0x12636d848b0d01))))) (q (q (q (q (w 0x8ea022c0450816 0x6f4272849f0166 0x12418f85a90286 0x15b42e181f31372) (w 0xbdc23e87b10356 0x102c21581c7081a 0x13b207fc31d008a 0x243c124855f015a)) (q (w 0x71c205856b01fe 0x7cc4dc817102d6 0xe443d881ab0ada 0x103417b842b08fa) (w 0x157a07fc31d008a 0x43448781f90802 0x175a086c2f7038e 0x26c408685a90542))) (q (q (w 0x7cc0b880ff0916 0x6ac02482f70ada 0x10ac205840d038e 0xc7423e87b1008a) (w 0x11f443a83910ad6 0x1d3420485790afa 0xefc23e85790afa 0x1260358938808b)) (q (w 0x3fe06f861b0e49 0x14da086c0450df9 0x11438d412d8fa2 0x121440c41718946) (w 0x28c10e41f387ce 0xc7624685dc8543 0x8de0a1871f046d 0x4b21c8c2890089)))) (q (q (q (w 0x11430a412d85ae 0x167c41e85e0876b 0x1a021dfc1150226 0x6043ce44019062) (w 0x42413c803d0036 0x1cfc38d84a31022 0x1d3431d403d8ec2 0x12243d78652887b)) (q (w 0xcc410e44698cb6 0x4542a8421d8666 0x5d40d689de88fb 0xab404087d700fe) (w 0x1ac2d7863d03ce 0x11423e805900be 0x1d34181407f8626 0x2061c186c70d3e))) (q (q (w 0xdb435a89bf0695 0xa64022417586b6 0x206189808088fb 0x119c242c36d0671) (w 0x1a7c16c82db0d6a 0x42425f80430606 0x16bc2fa80cf009e 0x1fc0228113022a)) (w 0x438102 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073959),(9,1026919682631073939),(11,810742502202146832),(18,16309264602),(20,133055537864839),(21,819750800968704143),(22,73146875099735434166681735),(23,68915671629080378624761991),(24,1035943375365660822),(25,381132867843024945416319464148066944294922),(26,102266796662930),(28,8929093428670369226921),(30,21269818397994202005245981552445440018),(33,8855018181310602887179),(34,1572993),(36,1974287),(41,94909606117824643493412911),(42,435806883542358030672054009992),(45,1504258905759424519),(49,126456790704256),(55,11678122127),(56,1026919683100868776),(57,4612194984013112664081),(60,12953510016),(61,102816686727315),(62,1080969473349263407),(63,1080934836585766927),(64,1080951880157102161),(65,72846488431829688939323532),(75,126033542186047456325828627),(78,1035928531287326867),(80,133605830647955),(83,386577386038278509654456906192164514570246),(85,4464621029224815648793),(91,14462490561363849658374),(95,212523165202247434245362068000949694131956067340525574),(96,3948013103322346209294),(98,1859759),(99,2028404386284037923462673126735878),(114,8855473083357954695207),(115,73450729886136376067539078),(119,914332989407846546),(121,119859250954395),(122,120409610993820),(123,123617387931040440595677218),(125,11677868097),(127,409872651033993230),(129,563013732679901276),(130,9664659471),(134,12885434416),(142,37783396502000237560561704),(143,873790146729820294),(144,873792345753075846),(145,1139531116342124698),(146,124804368777350),(147,14905419600110310195234),(148,873791246241448070),(149,9298212923639857995875),(150,576520133112717354),(153,8929264569304701395113),(156,107214464712872),(158,247607957310063223079140941863),(159,2089335797133173826439968242941962),(164,14462490573459618586630),(165,10847144912192706764806),(167,788223404620783751),(168,101167352062087),(172,819750800968704134),(173,2170465435547780508135207559380998),(174,55919534564749182701256838),(184,2351296),(185,104580717454782197068726298),(186,104581418530152137718890570),(188,1360149213027319825),(195,247615514018863101733507317766),(197,163425616307353245215308726278),(198,2150183021712667094620374800023562),(199,10994736881380184383498),(203,16616688715104353277841031299877453839),(204,102266259726474),(205,1053944579064430763),(206,1053937981860438154),(207,128655344099466),(208,131949448929327),(229,133605831172147),(231,1139532216457429020),(232,13577348635934796931113),(239,1094498968963309715),(242,125358352908433),(245,8929260079446553149574),(247,1504261105521311791),(249,68727262290027),(251,72542670448848202592682128),(256,2007261),(260,11289668611578937106450),(261,282280554095039643588122443794),(262,58639654561377445085495434),(263,1094503917369909442),(266,116010826260627),(267,1094477525197996179),(268,100617462104214),(269,1089973376620331187),(270,986404329086156979),(271,1360149214235320362),(274,13355960682153648021546),(275,13208386729564038815782),(277,133605831172277),(279,16174219370),(283,4722830384421281349679),(284,1292563883072307222),(287,8966144560946687983763),(288,129361814882706616601763866),(289,626468388938756412872705859722),(300,123617129618052973334986786),(313,7505387856700126030729720984199195),(317,284758551601710761349782781978),(334,1035948323100582022),(336,1089987120515678387),(352,34458075586179676921987090),(358,15436669062),(362,990912328303599755),(366,129207314784410),(367,120960977428627),(369,128657491853515),(370,1053962723422060682),(373,1630361895557636173),(375,9335142497765948006594),(378,16308879406),(379,1425454),(381,8486322008206566809616),(383,8892393607402226057376),(385,16913399937),(398,62126769504303),(399,12886392889),(400,13577348635934797389872),(404,284756435538809090376894529542),(406,1522266157712302098),(407,1522279351851835410),(412,1139539913106743490),(414,921139219441970303187357696050),(417,1288079524898250777),(419,1288129559456055387),(420,7158178969948368552070),(427,986403777450582091),(428,139104597278893),(435,76169447916703687954923676),(436,247616118703174372530829410332),(443,16376553667),(445,8892375593004522021037),(447,157233854144537),(450,1288161447038025775),(452,8412539554211376054410),(453,194621209395299),(454,19193315345),(455,133603750527158),(456,16980074625),(460,277331515939561726010775109666),(474,12885434424),(479,10552406904956309168182),(482,9298140883638609731611),(483,121504424403051),(484,13282196226605859799080),(485,15638249640),(486,16107184253),(488,981863892194385942),(494,15906463915),(495,1558296054712647739),(496,38689795660229544629288977),(502,3394610777814538207261),(503,7084369449809688805398),(504,2535600816102142132265419658395682),(505,175934276608065),(506,76171292807286590339997865),(507,4722830383871055749137),(508,13429788193594314162220),(509,19193348113),(512,886434588447054839993682411584),(513,9335151511563212128460),(514,623994626214584623076549796009),(515,3948017612971300962333),(530,13356005721448725102683),(531,68727060914268),(532,252231818252861462),(538,3948017612971301003293),(540,101167352135815),(541,40686628061198),(542,1139543762471256258),(545,70730204065627242857185294),(546,981870487854866479),(555,100066027339799),(556,13724936103172250435636),(557,1139544311555612853),(558,16443654324),(559,1135040711928217778),(560,25577717216070220029365154163137664180975942377482),(563,131957099864170),(564,13872987471407019917366),(566,131956026122330),(568,576524531696156722),(569,114852565094406983399596124),(574,16979828865),(576,3539072),(578,139103993290946),(579,1139532214780215350),(583,14905550244087023403072),(584,14351864145614343323654),(585,1094477526137757831),(586,14499438098204019736582),(587,14315123789751604543522),(588,14942159955973048975366),(589,15089733908562725388294),(590,15089887040847405711394),(591,3449143),(592,32438411804694),(593,3514655),(594,3547451),(595,13356005721448725102666),(596,14499591230488700059682),(598,4722830383870988599310),(599,2029353540382831616014),(600,32342123342433154566053902),(601,166029410197518),(603,3449113),(604,3416349),(605,3514653),(606,3383583),(610,8590147598),(611,3547423),(612,3187043),(613,3186983),(614,3186987),(615,3318099),(616,133606032556210),(617,14942313105852063088706),(618,864770300876300352),(620,837771247731761298),(621,1035908187906162790),(622,1139544862318362829),(624,1441278882942427201),(625,2973999),(627,211692274780913678),(629,542274261241364605049249054859),(631,3186995),(634,1089970077414260850),(636,2176963526167573512214),(637,15532703475857474396182),(639,3547447),(640,216198623455789073),(641,16617236416925606785221221818539524102),(642,157234122432526),(645,16443400371),(646,1080944184179867760),(649,1072111387911986405949902807054),(650,38688024556629534890467350),(651,51509613241051774149857492653679403030),(652,3547457),(653,810742502202245148),(654,8120705080),(655,864759304283488283),(656,80273610948728),(657,15052993570294320398402),(658,131956831428710),(659,190770636734478),(660,43985431379982),(661,3514703),(663,8120705049),(664,1053922586415644778),(666,481935743770640398),(667,3473536),(668,576529479364337756),(669,3514715),(670,79173495169105),(671,3481935),(672,15705358563),(673,3357676760570014154766),(674,58639802162356030840946826),(675,1504261105521393678),(676,9298023770806375309376),(677,1053908291220725859),(678,3481959),(682,3481963),(683,14315231909132372639788),(684,1360182748199043086),(686,33067857343278268256500813882572209388418291269666),(689,13651153631026661179442),(690,1026922431410167976),(691,563012083009585200),(692,8929066404873044705419),(695,3449203),(697,13959954525),(699,3449209),(703,1558304301049856059),(705,133605428519114),(706,2454431560583041301546289728946210),(707,1693419988130340967),(708,8389140528),(709,139104463233229),(710,43985162944529),(711,563012083009781840),(712,8590114830),(713,247605539200129040543652315146),(714,68727597850716),(717,101713416527937),(733,98967590600728),(766,576524531696156754),(768,819735405792378934),(770,837749804301860922),(772,864771402066083904),(773,238052857880624),(775,981883686357368922),(778,8590467128),(779,70376864882713),(783,38690238400125353480118301),(785,1558314197728321565),(787,1135006073687965820),(792,481935743770664977),(797,139104463192284),(841,172629432950834),(854,105564793733135),(889,864786795631353905),(892,648584324622852145),(893,2629919),(894,8590467120),(895,157236270161942),(899,576519582283071502),(900,3383424),(901,70376865300536),(902,4722884455657577693222),(903,157233853972505),(904,70374851321870),(905,1139531116342427808),(907,576522881690370096),(908,70376328011823),(909,3506304),(912,1771099121151069306894),(915,11142315338119512449038),(916,8965991420966902775942),(919,216198623455821838),(921,97315369525304),(922,8412706209939120717978),(923,1085473625350676640),(927,3416379),(928,2580767),(930,1134987379708313724),(931,70372704010266),(933,3440768),(934,139103523545282),(935,3481903),(938,14765744323),(939,5517293305408403032455648127361038),(941,94909679945352030904270907),(943,16980418780),(944,3408000),(947,4722830383871055749134),(948,3547439),(949,1139536064883155138),(952,1139531115268407450),(953,14315123807345938333762),(955,3416411),(957,9298028305192797995054),(959,1139543212178292896),(961,14094483479),(962,13208413754460270542886),(963,16309330130),(964,216198623187353614),(965,599232499111769452597506064552),(966,1035930179346415643),(967,3481969),(970,576496490189807633),(971,8486484158686758821927),(975,1139543762806735053),(976,11142315338119445266446),(977,1053947873034969143),(980,138550948733084),(981,1053944579064004651),(985,1292596318933803034),(987,3416427),(988,576519580135342127),(989,14698438810),(992,1711436585461702748),(993,1026919682631098536),(994,133605361270938),(996,3449191),(997,125359158419650),(999,8634112159971199967296),(1001,3947868970543292301326),(1002,8486326530506415587462),(1003,106115020226720),(1004,1094477526070509718),(1005,1094477526070542490),(1007,13691797673),(1008,819750799357165583),(1009,120410617782426),(1010,98416760938634),(1011,1094498968359362743),(1012,132506453680322),(1013,32438411829262),(1014,120410483171473),(1015,120960037953681),(1016,68727597850680),(1017,13758603409),(1018,1378133375638200343),(1020,157783878352922),(1021,1053963273782313164),(1022,252231819058135054),(1023,175930249584696),(1027,8590319642),(1028,73450729886136926427529384),(1029,1099011914909311159),(1030,576491542320398358),(1031,2064629),(1032,8590147606),(1033,8590114833),(1034,70372703944730),(1037,8590147601),(1040,138554774405330),(1041,66528239034471),(1043,8486331036855090659496),(1044,70376865202232),(1046,43985431379985),(1047,1139543762404147394),(1048,13208413754460270772294),(1049,824256049930616982),(1050,869295345343209638),(1052,123616834470152191827386402),(1063,4722929499351238410332),(1064,1711436585998639196),(1065,7158165463545855164550),(1066,1085497266528452776),(1067,1085473625417711761),(1069,133053122240658),(1070,8929066404872709161106),(1071,828762947153215635),(1072,1085492869287395488),(1073,940907276197746886020449673332),(1074,6368958896100904042723409526079528),(1076,1338782651207984607975840436797446),(1077,120960977158219),(1081,252231819058159630),(1083,563008783400542222),(1084,563008783400542225),(1087,12214345785),(1088,1558304301117038618),(1089,1441220608355999797),(1090,117269494144196338226946082),(1091,14942272563556993163270),(1092,125359158214813),(1093,1441222253865246745),(1094,122105197422654854925770786),(1095,102816485294234),(1096,819754099772031030),(1097,120960977551507),(1098,66196437098682903925309578),(1099,1630361895557619754),(1100,869294794916208694),(1101,157236269916174),(1102,9335079442422691283098),(1105,873796744135131270),(1107,14020102025498824892461),(1108,126457931284614),(1110,133605831172274),(1111,8966135553747634798738),(1112,837768498281513018),(1113,1026941125657837718),(1114,3947868971642804027406),(1117,576487143736950822),(1122,8590319638),(1123,70372435550233),(1124,134156727894235),(1125,1080966175620202523),(1126,8412584591307564245127),(1129,864790096045736000),(1131,981890279064297536),(1132,100617260753031),(1133,1099011912761753775),(1134,115460466196614),(1135,1094501163355758726),(1136,130307430375618),(1138,1974499),(1139,8486321992267675230262),(1140,13355929156955920621615),(1141,869295344739156113),(1142,869295345141883040),(1143,73148498426729669506531478),(1145,1135035757280059467),(1147,8892199938323725557814),(1148,837769596718465051),(1149,7121262966551994310710),(1150,8412701692593316274330),(1151,19193520150),(1152,175930249584688),(1154,1053968764226060393),(1156,98967590600824),(1157,828762948696924329),(1158,916151800327122249307646722098),(1160,9298248983227028275317),(1161,124806650757288),(1162,8412557571359201657000),(1163,576527280341049400),(1165,981870489063325789),(1166,819723859510845494),(1167,101167352135827),(1168,69823878640316744065187990),(1170,576524531696025650),(1171,1053941280395296874),(1172,70374851567630),(1173,68916815309192502525001883),(1174,131957100691503),(1176,119857236893723),(1177,1288149350664855566),(1178,70730203930465924903460878),(1179,8486484121854260568154),(1180,1974318),(1181,100953939833753197487767566),(1184,1035926881885814886),(1186,1035927977906790439),(1187,1094500068474699926),(1189,28455182449),(1190,183623408468015),(1191,1288061932712206361),(1192,1441222257086570543),(1194,1441222253865263129),(1195,14942159963120948363279),(1197,139102919458976),(1198,16913424579),(1199,563012083009323025),(1200,157233317101585),(1202,1010195646232350740450671951938),(1203,1914089222441812010),(1206,4612203994514123972650),(1208,1657386792259166225),(1209,173174826385422),(1210,265735469504053262),(1213,576523978181894170),(1216,68727060570159),(1217,891425031574052344718489354278),(1219,132505916383377),(1220,70370489188366),(1221,1089998668676251814),(1226,134698295500903),(1227,4722911480553876881456),(1228,576519582752784426),(1229,12282405030),(1230,70374851567663),(1231,157236270161967),(1232,2028404388097315963414624241598479),(1233,409860004905345066),(1234,58829979476015),(1236,70373106638865),(1238,216198623187353617),(1241,1950129011758063633),(1242,1089950282311655439),(1243,576496489585786897),(1245,10134487087),(1246,183623811121199),(1247,1080983767806246939),(1249,70374851567638),(1250,98414881103898),(1253,576519580135317530),(1255,183632468197390),(1257,837769592356388891),(1258,7583834159),(1260,7017998479299053705291418459914246),(1263,1080962878159519856),(1268,139101174300792),(1271,8855491099955487432747),(1272,2176931999320914501654),(1273,837755302261776400),(1279,1089973376754573478),(1283,1135026965348057115),(1286,1135040163111370808),(1287,9298212957725321977899),(1292,981886983817609243),(1299,34458075586179676921987123),(1302,15503065112),(1305,563016481593237607),(1319,106115422814328),(1324,106114751733806),(1325,1892398),(1326,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576540,get4 s2576540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c4df836d06a9 0xa2413c866e809f 0x13c08484bf0e7e 0x19ba027c11305a6) (w 0xb6e4ba82d98512 0x1d6061807501f1 0x12fc25c80a5015e 0x30e08484bd096a)) (q (w 0xc0a245c0b105b5 0x20403f8045009e 0x99c13080be809f 0x2a418c8772817f) (w 0x1b1434e80770192 0x14602880f880ef 0xf643b983f90152 0x1a7420886df0632))) (q (q (w 0x1dc39740a98d8a 0xb6c05f80a90c7a 0x1264248855b062a 0x1edc25b80c30916) (w 0x42425f84c10972 0x17d436286190d3a 0x174c37483cd0606 0x11408981150b5e)) (q (w 0xa24465407780fe 0x10c02780768153 0x20408983030152 0x3bc1a94043808a) (w 0xff4161404f869e 0x195a03bc6c70d3e 0x60416480c71216 0x104436b86df0876)))) (q (q (q (w 0x57c362869d0826 0xd7c51340bf83f2 0xb2435a80a701fe 0xc5421d842d0672) (w 0x1dc36b863b0632 0x2fc31e89ef081e 0x19bc4ef827702be 0xaa41498289052e)) (q (w 0x1b1430c869d02ea 0x1cfc25c85f50d3e 0x2a408484bf0eee 0x44c08a85af0ba6) (w 0x4ec23083ae80ef 0x2fe1238245015a 0x96c05981430851 0x1b5c18380bf0cae))) (q (q (w 0x186434e89ef081e 0x1182061c2e90d8a 0x2fc1d586570166 0x1b5c36f830707a6) (w 0x30c31e84130822 0xa24337827703f2 0x1b1430c869d0552 0x17d403b82e9008a)) (q (w 0x1f2425b84bf0e7e 0x1ba405481090982 0xc0c08a85af0ba6 0x114040807f0226) (w 0x104423340778086 0x19bc0c181890c7a 0xc0c02180770512 0xb5c4164043808a))))) (q (q (q (q (w 0xa2c14689de80ef 0x8644ef407f829a 0x2a60a686c7122a 0x1bac13f859b048d) (w 0xa14342804500fe 0x7e448640bf8152 0x1464151824d048e 0x10443a584810ade)) (q (w 0x11434280bf0fb6 0x55c05482850352 0xa8a03fc24900fe 0x143c03c8685008a) (w 0xc0a054c24d0e12 0x30e02280bf8512 0x2fc03c40a98152 0x3be1da86848193))) (q (q (w 0x91203fc0a900fd 0x11440841578152 0xa0c14289de82eb 0x32c0ab814d02ea) (w 0x55e03f80ad0502 0x13aa031c0bf00c5 0x164417281c700b2 0xa3c0ba89bf0dfa)) (q (w 0x15bc21b890d064e 0xe1c03f80ad0e96 0x1b9c20886df0dae 0x104c0318685008a) (w 0x55c109827f03f2 0x10e403d850c80c7 0x18c0c9827d0152 0x1fe022876080c7)))) (q (q (q (w 0x2a637283630be5 0x2fe35a80df0cdd 0x6e20abc20106a5 0x25cc13b417583aa) (w 0xa642d0859901a2 0xf5434c41898512 0x4320dcc2b1056a 0x120c376410d853e)) (q (w 0x14fc4e783828403 0x99e20486e68433 0x19ea16dc38708e1 0xb5c29443078a3e) (w 0x2b44e28246862b 0x1cfc0fc86928673 0xc6c187434f848a 0xfe602f859e879b))) (q (q (w 0xab221cc16d0ac9 0x11c608a846183ce 0xb3e16782d10845 0x7de156816b03ed) (w 0x122e4ef84891211 0x139614984b5852e 0x13ae181811511d6 0x2424276c4830c4d)) (q (w 0x80610086ee89ef 0x293a19cc3391021 0x1342276c28309da 0x1f6c0d484391226) (w 0x92c116816d0426 0x1a1a116c213048e 0x114341868105b6 0xb6e177895a8497)))))) (q (q (q (q (q (w 0x1e7a21cc4eb0089 0x1c14e437186e2 0x13462468950853b 0x90a203c363080d) (w 0xa242764243801a 0x10160bb840489d7 0x1120c6c1190319 0x12244cb44ed89da)) (q (w 0x123624684e089fb 0xfba159c2b30a05 0x13ac02243ef808a 0x13ae244891689c3) (w 0x272281c483109d 0xdf4177409d8172 0x10f4470835485df 0x138c0df437d86da))) (q (q (w 0x1aac161443d87b2 0xdb41b584830da6 0x1b3c16144e380f2 0xdae27186a706d6) (w 0x7e4068832704f5 0x19cc3d5804f0402 0x9a4141822b104e 0xa7408985f91212)) (q (w 0x10242a086e3081a 0xc0c205836b0db6 0x544429422b80f2 0x54613587a905aa) (w 0x5441e5837b0455 0x44c35386cf0586 0xc0c205836b053a 0x1b3c18187e900f2)))) (q (q (q (w 0xc0c43080790d4e 0x1a9c367836b00f2 0x71c393877a8457 0x1e4205830284f7) (w 0x23a41c3820089c7 0x215417c83e50b06 0x44c1c087a90586 0x138c36e86ab0da6)) (q (w 0x120c33a836b0606 0x9ec43080790456 0x105c1b5874f0aaa 0x19d435586d30606) (w 0x9ee03c822b0906 0x154635586d310c1 0x424261827b1271 0x19d408985fb01a2))) (q (q (w 0x154408a85b500be 0x8ac241836b0606 0x1024372427b80f2 0x8ac241827b0aa7) (w 0x13da13dc0790606 0x5441e5828306f6 0x44c1c0829d0586 0x1aac271827b0aa2)) (q (w 0xc0c11584830da6 0xa240a8c36b00f2 0x4cc1a088ee8457 0x44c027826b025e) (w 0x13c198836b0456 0x4ce115811306d6 0x9ee099826b0429 0x9ec1a9809910bd))))) (q (q (q (q (w 0x4ce1b5826b0266 0x19ca13dc53d0085 0x232c24485f901a2 0x16cc24485ae853b) (w 0x544272807886f7 0x77c3cf41338266 0xb0a1e5c04f0ff6 0x4cc3aa875f06e2)) (q (w 0xf2c198836b02a2 0x4cc20584090a82 0xdac0a881130456 0x1d543af88608267) (w 0x7dc28582448457 0x1c4c13588ed08fe 0x10e4192848b05fa 0x256c14b82930456))) (q (q (w 0xdac0a8875500f2 0x18c437141338266 0x17e42d986b91236 0x120c35d41518de2) (w 0xd7c26942fd8d72 0x102c36e432586c2 0x1d1401d84910592 0xcac1a280bb0172)) (q (w 0xb141a68773064e 0xd841af87770632 0x14d425f882d0876 0x1b94069889b05ae) (w 0x189436885fb0b6a 0x10240a884830d52 0xbf418181150226 0x1d205cc13300f2)))) (q (q (q (w 0xd3416080af0112 0x12e43bb84b70632 0x1304416836106be 0x226c16b8535097e) (w 0x17ec2da86e501a6 0x54424186d10bb2 0x45408980b90812 0x4cc03c82fd0606)) (q (w 0x16d424185b280eb 0x2e402f80748173 0x9ea03ac11500f2 0x20d20a8c1150812) (w 0x183c21581f902de 0x199414b82ab126a 0x1fa416183ff0512 0x2394206845b05ee))) (q (q (w 0x1a3c35a86b70812 0x1d408981330d5e 0x224028812686d7 0xcc16084d304c2) (w 0x1ddc25b834d0632 0xec1b0835f0972 0x130416b80c101a6 0x19843028443097e)) (q (w 0x19b42f186030cce 0x62449a810b0b82 0x9240fc80ad0176 0x10ac0af816f106a) (w 0xa2415482ab10aa 0x1d408a81130266 0x27417b848906d6 0xb0a019c40b081a))))))) (q (q (q (q (q (q (w 0x11ec1bb40518d46 0xcc1ff80510586 0x9423f403380ea 0x1461d183a10d96) (w 0x1d402883810065 0xc5436f40338266 0xcc044c9bf0086 0x12241b581130266)) (q (w 0xd7c04381868067 0x13407e827701f2 0xe0416183fd060a 0xb2433784b90e7e) (w 0x9425f82d3058e 0xfec294858d0512 0x17d436286190dce 0x14941bd89bf0d3e))) (q (q (w 0xcc0a8840f0812 0x44c099836b00a2 0xce2448075022a 0x29404b820705b1) (w 0x27641af8187015e 0x149402d82c70652 0x130c20787770a7e 0xfec294858d097e)) (q (w 0x174c2fa86c50c32 0x4cc236837b137e 0x122403a81150226 0x13620481510066) (w 0x4ec298818509cd 0x27fc05680bb0c0a 0x66c02588ef013a 0x3cc01c82f700de)))) (q (q (q (w 0x102c097826b0512 0x15c099804d05c6 0xcc21682970b16 0xe6089811500ea) (w 0xa4c14482a90f15 0xe42058075081a 0x11b2019c033085a 0x122402680330112)) (q (w 0x1e22019c1130266 0x53405682f703ae 0x7e441a82470276 0xaa44f486730d26) (w 0x4542d980750512 0x17e444d84bf0e7e 0x1ba409986b90226 0xc6419240398066))) (q (q (w 0x34c16b8535105a 0xe420b848f045e 0x1b342fc85b30d72 0x4cc14f80330d4a) (w 0x1d423781150226 0x10341bd403380f2 0x1ac02f859d00f2 0xdea019c1150066)) (q (w 0x103421c40399272 0x1ac02f82f70072 0x12e02f80168073 0x20a01cc03900f1) (w 0xbfa026c1ad035e 0x19d2028c1ed035e 0xd2a02bc6730906 0x120c2fc405b8a4e))))) (q (q (q (q (w 0x1be17e80d5078a 0x9e40c284090151 0xc3402d852d094a 0xbf402883130072) (w 0x15c037840d05ee 0xa5414b8079050a 0x8ba028c1330066 0xbf402882d70906)) (q (w 0x154c099829700f2 0x1e417e805105ae 0x1c82028c133052e 0x266c12380ad0276) (w 0x1f5c0e382690072 0x13dc11489390066 0x1cdc276805700de 0x4cc03c80510066))) (q (q (w 0x141c1ad821880b7 0xb5c0c2827907da 0x22c420480d5124e 0xa4c307851b0512) (w 0x1cdc01c813300b6 0x16e01980511272 0x61414c84f71029 0x1cdc02d82911272)) (q (w 0x249c06f80510066 0xa4430788b10812 0xcc39b813300b6 0x14602d828700a2) (w 0x12242fa405b8192 0xa64181406f8bf2 0x19ca03ac05100f2 0x12fa041c66f0912)))) (q (q (q (w 0x1d4037889b069e 0x9ac21c808303ee 0x16c01988ed0072 0x1e4028813308da) (w 0x1e41818293096a 0x53417b403380a2 0x14608a88568073 0x3d43dd81010ea9)) (q (w 0x1724059864c80b7 0x1704132867280eb 0x24c43fc893280f3 0x24cc50c8108810f) (w 0x25e0b588328113 0x1aea052c2d701fd 0x8dc2df40a991e6 0x14bc37440c18b9e))) (q (q (w 0x22625180888193 0x3ce3af84dd0585 0x610580010319 0xda2073c49301cd) (w 0x1fcc16140f985e6 0x3fe4988a1881fb 0x1e633980790a39 0x182a080c9d30c99)) (q (w 0x49e342804500fa 0x9942f080330bc9 0x1c46f412f84b6 0x4be09785b68267) (w 0x53617482f107a9 0x5460b481630759 0xf220b1c8e70ca9 0x137c0c7416b8a9e)))))) (q (q (q (q (q (w 0x68c06e888701be 0x5be25687671312 0x1bfa0c3c3e70db9 0xb20c4c7ff0df6) (w 0xd6414d402d800e 0x17e409787f08337 0x6be19a8034835b 0x712027c331009d)) (q (w 0x93434480450e66 0x2ec12487d9033e 0x7b6019800502aa 0x2540fbc57f0d71) (w 0x8840b2820b115a 0xa94151818103f2 0x1ddc287827904ee 0x1b3425f84bd0e7e))) (q (q (w 0x1a2402282330dda 0x25637180330a82 0x14ec193833103ed 0xbdc0f682411152) (w 0xcc344804500d6 0x41c05680590dc6 0x25621680950212 0x7fc10381650079)) (q (w 0x1bb43a386fd0c2a 0x1b343528621012a 0x1b8c0198689008a 0xcc40918820812b) (w 0x34406f85f90d72 0x2562a080950196 0x18fa0f6c25d0c29 0x19642ea80b3118a)))) (q (q (q (w 0x103c36c41f78066 0x130424f823d0286 0xcc32c80b30e1e 0x1c3c12d82388417) (w 0xa2410042198166 0x1ac04341f783ee 0x80414c8444845f 0x102437042378ce2)) (q (w 0x8de0fb863f046e 0x27c211cc0b31359 0x4542d881d70166 0x1bb212ec0330cb2) (w 0x8dc37382698912 0x1adc4ce8670846f 0x8de11b81f70c7e 0x1a8c365836d05b5))) (q (q (w 0x9ac10088c684d7 0xcc32c82370baa 0x82c37042378c7e 0x75c0bc8727027a) (w 0x196436486a104ba 0x1d3c06885b10066 0x44c2fb85050986 0x14a09ec115136a)) (q (w 0x12fc39f813d04ce 0x44c4da85f70a0a 0x18fc2ea8237022a 0x2212029c1f70ce2) (w 0x17dc067849103da 0x42405780b101fa 0x1b2c03588c50c16 0x26cc2d884c70d46))))) (q (q (q (q (w 0x120430e86a10d92 0x14c34385d5008a 0x23c1a640538c7e 0x1c6c29d80d91022) (w 0x2c62088052815f 0x71206cc41300a5 0x88c30a413d82f6 0x14a0f6c83903e6)) (q (w 0xa7c1da41f7881a 0x159c14986ee8417 0x78c0f086e709ea 0x71c086868703d2) (w 0x8de18986e100a6 0x103437684eb0dcd 0xab412680d90db2 0x14e11b838100a6))) (q (q (w 0x1c2428789550ba9 0x14c06cc0450d0e 0x1bbc100853880a7 0x1a8c365835b0e9a) (w 0x8060fb86e70dc2 0x16c405982691025 0x7dc37381150baa 0x36402982010706)) (q (w 0x185c2ea40538162 0xcc02286870dda 0x18b2029c0530cb2 0x9ca058c0330826) (w 0x1c6417b40d985a6 0x170c2eb84890822 0x50c0eb83e083ef 0x1fbc2df82f50b2e)))) (q (q (q (w 0x940fb80330822 0x17342e382c3041e 0x173c2eb83bb0912 0x20bc51985d883ef) (w 0x175c2e385cd00a6 0x174a0fbc5cf03ee 0x7de20781f70812 0x118c1ae825912c9)) (q (w 0x5fc08e81030e16 0x7442ba8425025a 0x1554384856107ce 0x257a081c4890a6e) (w 0x1f2c3f7859703ae 0x17142dc81030b92 0xb9c2e385cd0b96 0x1762081c0330b7e))) (q (q (w 0x16f42e881030512 0x1bf2081c5d70ba6 0x175c2e181d50912 0x102c08185d30b7a) (w 0xb0c0fb83a50826 0x1d6a081c5cd0b8e 0x7cc516411d8662 0x47608e805283a3)) (q (w 0x175c0e884490896 0x17342e387cb0b82 0x17440818481094a 0xcc444e41d183ee) (w 0x272c52d420186fa 0x7dc08185c10ba2 0x7442ec82010196 0x28b20e8c5cd0b8e)))))))) (q (q (q (q (q (q (q (w 0x7462eb81d10912 0x174c18d81d70961 0x104c2de80610816 0x40c2e081f70ba2) (w 0x1fbc2cb81d10b92 0x17342e3874d0586 0x6140ea89a28403 0x40c2e084130b7a)) (q (w 0x7dc2e881d10b92 0x80651682010b86 0x26dc2db80fd0b2d 0x171c2e68185080e) (w 0x175c24181f70ba2 0x40c2e08a5b046f 0x8042ec81d10b92 0x16f4030887684b3))) (q (q (w 0x44c20985970b6e 0xb0c12c85c30fde 0x7dc2e885cd0b8e 0x8042ec81d10b92) (w 0x165c43c85b684b3 0x218212ec7ef0226 0x9662e685c704b2 0xd6c012859500a5)) (q (w 0x17640e885d704b2 0x1cc52d42598402 0x187c2db80fd0b2e 0x120c12c85d307ce) (w 0x172416b82010bb2 0x173408185c103a2 0x7dc2e885d70b8e 0x40e22581f280e7)))) (q (q (q (w 0x20e401287ef0b85 0x165c29183211192 0x1584111844908aa 0x20a4411831b062e) (w 0x16e41f3858f0e12 0xb0c17385cb0b8a 0x15042e885cd0b8e 0x175c1dd848903ee)) (q (w 0x6ba0e8c0730b9e 0xcc21f84410512 0x15042e785d7132a 0x7442ec81f700e6) (w 0x1fcc0cd41af8ba6 0x25c4405845b0b2e 0x208c2b0831f0892 0x6bc2e187091052))) (q (q (w 0xb0c0e885d90e9a 0x7dc2a085cd0b8e 0x175c2e983bb0912 0x170a0cdc0730b9e) (w 0xb1c144852301ee 0x112c22688310bb2 0x20a441187c90446 0x172c2e285b90e96)) (q (w 0x17342e382c305ce 0x175c2e983bb0912 0x173c0cd8053070e 0x3de0fb85d100e6) (w 0x12741f5818107ad 0x155441882c70a46 0x1f241118151089a 0x1d2c41488230a6e))))) (q (q (q (q (w 0x14c1c380f70b82 0x174c24483bb0336 0xb9c2e585c50b72 0x17442e685c70586) (w 0x175c03985cf03ee 0x66e3a6879e81ef 0x7fc2c2833b08ed 0x15bc23188a70866)) (q (w 0x1d2c2fe85750b02 0x1764241844b0e12 0x16e402983870336 0xb9c2e385cd0b8a) (w 0x24e20d7c5d70b9e 0x229c12a8865030a 0x44c2db41d18906 0x17341ad836510c2))) (q (q (w 0x120c23b42018b8e 0x9442c242598bae 0xcc12c85bf0402 0x229c0b481d10b86) (w 0x17142dc870b08c6 0x6bc21682e70b96 0x17342e382c301ee 0x16042ba8481094a)) (q (w 0x17442e084830e12 0x175c03985cf03ee 0x170c11b893882d3 0x1724012886104ba) (w 0x17640b484491192 0x3dc2e081af0a82 0xb0c0fb85d100e6 0xc7a0b4c5cd0b8e)))) (q (q (q (w 0xd0421582470556 0x93423184470772 0x1ee4385857503f2 0x72c45a41d18e12) (w 0x16fc0358143010e 0x74402280330226 0x3cc2de8449030a 0x1d341ff8861081a)) (q (w 0xb0c2e081af02d2 0x173c0fb85410ba2 0x3dc3f485d700e6 0x39a043c5cd0b8e) (w 0x21fc12687e70682 0x112402285c30e16 0x66c20680f30512 0x7dc2a082c30e9a))) (q (q (w 0x171c07b85d700e6 0x2022073c0870b9a 0x26ec01840f387ea 0x14c1c385fd064e) (w 0x16f4385824d01e6 0x176424185d10b9e 0x1c2a079c40d0bae 0x176424180f3063e)) (q (w 0xfdc2de40f38bae 0xcc2df81c703d2 0x1441dc859710c6 0x15d42c0824d08c6) (w 0x173c07987090e16 0x171c07b87e900e6 0x120c0fb80870b9a 0x1462eb80e70bb2)))))) (q (q (q (q (q (w 0x2184060825d063d 0x172401281f90b7a 0x202c4648441081a 0x144224844b00a6) (w 0x21c07385d90906 0x1744039854101ee 0x173416185d703ee 0xc7c30a40518b8e)) (q (w 0x275452d4087808a 0x39e1c384248183 0x14a079c1d709f9 0x145c10c40f7915a) (w 0x8aa0b4c0d104b6 0x127c0b441af86da 0x17cc4a780b30982 0x11401986550226))) (q (q (w 0x1a6c3bf86990d82 0x120c50785d10d86 0x1b7c0d8866d0f56 0x1b9424186e282d3) (w 0x119a0b4c1690722 0x19aa0b4c169082e 0x7460a181cb8816 0x19a43bf41f78476)) (q (w 0x5a40c280830cc6 0x1a9a100c0450512 0x13da10cc6ab0906 0x1382115c1370262) (w 0x218418082ff03e2 0x86411582c30fd2 0x8040228303050a 0x8140fe815a8457)))) (q (q (q (w 0x804115805683fb 0x14202bc169030a 0x122432d42018166 0x81602280330cae) (w 0x5a40c280c30105 0x130424f81f68187 0x1eac02e825b0216 0x11408a85c10b42)) (q (w 0x15c0b481850362 0x120c36e41f78186 0x50c144840b128a 0x7dc06180330476) (w 0x42c260849f008a 0x7e422f422b80ba 0x102c2a08945047a 0x130424f80330506))) (q (q (w 0x30c0fb805d0216 0xe1c4c14237808a 0x11401989450db6 0x105c11b80530816) (w 0x17408584c10f92 0x12742a780c304b6 0x95c0b4817f049e 0x7dc14481190456)) (q (w 0xac44a640c3808a 0xa24368417f855e 0x30c36680450906 0x120c2eb40c383ee) (w 0x30c144822b8bb2 0x2e2061c04503ee 0x7dc0618391022a 0x197202bc057008a))))) (q (q (q (q (w 0xcc32d84830512 0xcc32280c3808a 0x80402b41f7808a 0x15e0b4818503ee) (w 0x5a632e84830cb5 0x8ac05c85010166 0x191211bc0450066 0x11401983bf0512)) (q (w 0x17443981688477 0x45401980b90456 0xdd43ef424f808a 0x2582128c1e50706) (w 0xa741bd82750e82 0x15c08a82578106 0x114144829903f2 0x964128825684b3))) (q (q (w 0x54051878700e2 0xa6414b80350436 0x11401983030512 0x1c611481f900ae) (w 0x86c04d840b0265 0x28c4104257806a 0x102c2a08033006a 0x25142734259808a)) (q (w 0x2e4059825b00ba 0x454127822b0186 0x5a2061c0450066 0x1ff20b4c0450066) (w 0xab4126806b0402 0x30e02281690186 0x102c0fc805704b2 0x30c10d424f80e2)))) (q (q (q (w 0x114019840b049e 0x1c411481f900ae 0x6ac0f884f68187 0x1c411480450186) (w 0x6ae1b683528187 0x1c4019828904ad 0x1c611480450186 0x2e40a1805d095d)) (q (w 0x2e602b822b02d2 0x102c36e84830db5 0x5a602e87ea8187 0x218205cc0b90185) (w 0x4543eb40c3880a 0x13427b41f1808a 0x7c41918045022a 0x864061404d8172))) (q (q (w 0xc8c0228115055a 0x13602681310172 0x8da05cc44700a5 0x1340fa8057038e) (w 0x1ecc083404d808a 0xa2421a86628187 0x11434d868f0bd2 0x22427441f1809a)) (q (w 0x25d405985ba8113 0xcc448806b01a2 0xa4c28d88b1008a 0x15c1448299052e) (w 0x1d320fac045009a 0x4c41ad836d03e2 0x114026829903ea 0xb5c0e8843c83e3))))))) (q (q (q (q (q (q (w 0x19b4322866500d6 0x8bc02b80450066 0x11414c828900ae 0x1340f8847f07ca) (w 0x195405281f683a3 0x11401981430f2e 0x1b54222866a814b 0xc9c04481bf014a)) (q (w 0x1c402b863b088e 0x11ec035840b0a82 0x114144829903a2 0x8ea038c04d03e2) (w 0x13a4251805106fe 0x102c3c64089837e 0x14405981cb12ea 0x5a42f040a58286))) (q (q (w 0x22405281f70b3e 0x1c40d7811500d6 0x11401982890532 0x1d52026c04d00ae) (w 0x106c040407186da 0xc0a040c30d07b2 0x75c0724089809a 0xcc0df81bb05f6)) (q (w 0x2960268057008a 0x11408a816906f5 0x1cd2072c04d00ae 0x354236836d00e2) (w 0x13c4c540d58196 0xb4c162846d1126 0xd6c040830f0a8e 0x174c02180a5014e)))) (q (q (q (w 0x75c30c86c50d3a 0x155429f815f06f6 0x5b40bb85090976 0x119c3e981c7055a) (w 0x141c3a781bf0282 0x4c407280d504f2 0x1bc14982970916 0x22414480830532)) (q (w 0x1341028057008a 0x11b403882508087 0x1554021808105ae 0x35413c85070a7e) (w 0x122c037813101ca 0xa5c14984670106 0x11404482890532 0x10e035804d00ae))) (q (q (w 0x10a026c4e50089 0x1024181404f881e 0x174a040c04300af 0x102402140898912) (w 0x15e0218057009a 0xeb2044c0890bad 0x13243c4838b083e 0x5f4063849700ce)) (q (w 0x50c02183cf0306 0x1ba435286cd0406 0x1cfc3e4825b04f2 0x253c25f84c10852) (w 0x50c27c81fb0236 0x13c292815f040a 0x114144808301aa 0x15c098847d00de))))) (q (q (q (q (w 0x15e10280b30102 0x75c26084fb0dd1 0x17411c80b30216 0x50c02b811506f6) (w 0x13c02282050a4a 0x10e02184090112 0x10c52e404f9272 0x9ec16b854280af)) (q (w 0x11b4233837b00be 0xd4456840d1262 0xa2414c8033066a 0xc9c02b84130a82) (w 0x11402182f708e2 0xbdc206804c806b 0x1dc236404d8086 0xa2401984d9115a))) (q (q (w 0x15c23384130a82 0xdec02182f704f6 0x3541288335008a 0xd4154840d00de) (w 0x13409882990576 0xd6022804305ee 0x1cfc13b81f9088d 0x8040688107097e)) (q (w 0x104c2a0829900de 0x10c17b803500ae 0x10c17b840d008a 0x80406880c2806b) (w 0x11414c804f00de 0x81201ac03500a6 0x20a01ac035009e 0xbdc1448035081a)))) (q (q (q (w 0x14a01ac0450086 0x1034181404588be 0xd602182f7006a 0x1ae2021c44100a5) (w 0x13601a86e30e0e 0x13e464821d02ad 0x17e202bc0bd11b9 0xc9c1a680d301fa)) (q (w 0x1b3c026810500ae 0x1ae437182d70d4e 0xd4208871b0a76 0x16cc07e8346809b) (w 0x1c6c251804d0636 0x1a9c367804f0d72 0xd420686e9018a 0x1f6c4478281042e))) (q (q (w 0x4142c8404d800a 0x13e01a8a4f029e 0x13c344831f0a29 0xd432d85d70166) (w 0x1b437c86e8809f 0x15e0e381c5081a 0xa040fc87db009d 0x1a9c140804d0e52)) (q (w 0x55402b86fc809b 0x216c01a80330d12 0x22a2027c007009a 0x148405186a71146) (w 0x1034374404f809e 0x14dc2aa80e700af 0x1044371405d806a 0x17635c86f100ba)))))) (q (q (q (q (q (w 0xcac0c580690e21 0x225c21b83d5034a 0x1044371838705ae 0x155402e828f0bf2) (w 0x1ae43a585370ade 0xec0d882710d4a 0x13436d805303f2 0x129a01dc035009e)) (q (w 0x1bc402b87c106ae 0x155421b83270356 0x1c2429b856f0b02 0x104437183870e96) (w 0x14c36d81f90076 0xee1408035009a 0x1312026c0351035 0xb92027c0cb006a))) (q (q (w 0x4cc02940578666 0x1a0c081868480bb 0x1bf434240678d16 0xd4403406d806a) (w 0x1de01a88c480df 0x1c6a040c0350e2d 0xd42c84083806a 0x29601a88128113)) (q (w 0x1a12053c9050dbd 0xcc402940c38802 0x356216845c818f 0x11aa072c035054d) (w 0xd42314105806a 0x4ce01a84648237 0x108a0a0c33700a5 0xd423c414f806a)))) (q (q (q (w 0x55e01a847482ab 0xa8a0afc21300a5 0x1f140294169806a 0x5f63f3805282db) (w 0x20320c1c82100a5 0x1f6402941bb806a 0x746216863a8397 0x12020f8c0350e11)) (q (w 0xd43a541f5806a 0x7ee01a876083ef 0x2042102c0350a6d 0xd44454213806a) (w 0x8664578052842f 0x1c3210dc42d0ad1 0xd42fe421d806a 0x8ae46d80528453))) (q (q (w 0x2442117c8c900a5 0x25740294237885a 0x8ee01a87468473 0x1ee2127c94700a5) (w 0x116c0294251806a 0x96601a88ba84af 0x205212ec0350ecd 0xd44bd4267806a)) (q (w 0x9ae2168a0c84d3 0x1e52107c20f00a5 0x77c0294275806a 0x90601a824083bf) (w 0xdc213cc0351385 0x10b4014427b885a 0x7ae21681ea8053 0x14a142c42d05dd))))) (q (q (q (q (w 0x284029423f847e 0x9601280528143 0x14a149c0350959 0xe3c02942958b06) (w 0xa6601a83d0852f 0x262a14dc0350c15 0x1f6c029429d885a 0xa9601a85128547)) (q (w 0x1c4201ec0350079 0xd44cc42a7806a 0x4b601a812c8553 0x92a155c0350671) (w 0xd4167424b885a 0x8b611680528583 0x2492167c42d10b9 0xd449442d9806a))) (q (q (w 0xb8e01a89a885b7 0x5ba173c0351395 0x254029416f806a 0xb6216802c80a7) (w 0x2ba04ac42d0541 0xd40f640af806a 0x66e216819a806b 0x19ea0f6c6f30ab1)) (q (w 0x4ca150c681044a 0x80c0dd42e98896 0x8141c3896685df 0x4b449b83d685e3) (w 0x89a17ac2050aaa 0x94c17742fb8776 0x94e34285d30cae 0x1972177c64b090d)))) (q (q (q (w 0xd6c32d82ef0b2a 0x40c206865685df 0xa24208865d0caa 0x21fc3f842fd8cb6) (w 0x21fc28e42ff8cb6 0x196c17e83018c8e 0xb7c16a860085fb 0x1fbc3f082a70c9a)) (q (w 0x5e40bd82ce85ab 0x1bc32b87690196 0x167c17b840b03ea 0xc043f782d5000e) (w 0x178432586510586 0x5e632d82fd05de 0xbfc32b819b0cb9 0x196c17e82f70156))) (q (q (w 0xb0c02881790ca6 0x21a2055c64b0ca2 0x258421980cf019a 0x15bc32b840902c6) (w 0x7dc41182610946 0x197448e87f10106 0xb542cf80190512 0x14405586470fde)) (q (w 0x194432485ff0586 0xbbc13885e10c96 0x194c32d82fd05ee 0xa7c04340ab82f2) (w 0xd9413083f0819b 0x16543f881570236 0x178432485ff123a 0x7c42c085750cb6))))))))) (q (q (q (q (q (q (q (q (w 0x33c142865c819f 0x14443083830cae 0xefc325865105de 0x2ac32280830946) (w 0x195a055c0cd0c8e 0x3e40ab40cd8206 0x42a067c44b10a2 0x167c3f084190eae)) (q (w 0x23dc47d81e30cae 0xa4444c8157055a 0x46c2df831f0226 0x12ac2ba85810946) (w 0x1fc40f88083049a 0x3e632d80ab0896 0xa141c181130601 0x1944325865b06f2))) (q (q (w 0x2ae05580f90cba 0x7d207cc3f905b5 0x192c07e4179898e 0xc7c13a419b8ca2) (w 0x195a0f1c6290c8e 0xe0c430831301e6 0x104431481e30226 0x66c2cf864b0ca2)) (q (w 0x2222079c6530cb6 0x103c079864b0ca2 0x31c02787e281e7 0x2ac32586510586) (w 0x44c20681e2809f 0xc4c18d83830cae 0x20c295893b1112 0x167c325865101e6)))) (q (q (q (w 0x17c027864d0336 0x812027c19b0b3e 0x18412e40f38a9a 0x66e065826880c3) (w 0x1a02069c0d300dd 0x7b41e683a9053a 0x2043b4852b0772 0x105c03e81f50106)) (q (w 0x2062d1831b0c5a 0x3dc050809b049d 0x9fc3f1409b8432 0x28607b80c70586) (w 0x78e328809b0c96 0xd14165820f0a81 0x78c06386510c96 0x866056821283db))) (q (q (w 0x31c1a980cb03da 0xd141d982cc83db 0x11c0f686010132 0x78c063829506a6) (w 0x192c32887ca808f 0xb141e64047808e 0x7b605682a483c7 0x1a2212ac25502d1)) (q (w 0xdb43af426180ce 0x10ac191801684d3 0x4c409b81c703a6 0x1b1c1d0839f026a) (w 0xc4c0a7427583aa 0xa4608186c2850b 0x173207dc41101f5 0xeec082829584ca))))) (q (q (q (q (w 0x7dc2bb86cf11a6 0x4dc09881351282 0x234c13a8938820b 0xa7e09a81370262) (w 0x1b1c14f829501c9 0x1b3c0fa8519020a 0x4d409b813111a6 0xb140f786c281cb)) (q (w 0x6f409d83b7081e 0x14fc1cf839d00d6 0xbdc13a82050e9e 0x4c446980e50826) (w 0x3963578135026e 0xa42082c24d0555 0xa7c17b86c70822 0x1b3c469810d04ea))) (q (q (w 0xe8c11782690c4e 0x4c409b839d01ca 0x93410540e5826a 0xb605d802c83df) (w 0x9d6208898105ed 0x182148c2870bdd 0x89c117406183ae 0x19440a183a3073a)) (q (w 0x140a14ac0e50066 0x8bc08a86cf0ae6 0x184189841d002e 0x102416986c7061a) (w 0xe841d1839d07c6 0x5ec12e82050a7e 0x1ac20789410526 0xbdc09b81350262)))) (q (q (q (w 0x18607280330ca2 0x1844164820102dd 0xbdc03586510d22 0xcc2078941079e) (w 0x4dc098813501ca 0x108421586c682df 0xe7c1d789bd0626 0x14fc0fb87c90742)) (q (w 0x9740e38143040a 0xcc17b806b0ca2 0x184313425d81ca 0x9740b786af04d2) (w 0x4c409b840f1282 0x7f42194061826a 0x8bc1e183a7046e 0x4c41ce8137052a))) (q (q (w 0x1a441c981350746 0x7dc2b787c90ca2 0x1b3c16480e50066 0x1abc311829082df) (w 0x19a4144862702de 0x50c149825d0f42 0x4d4098806b0ca2 0x1ddc0fa8769026e)) (q (w 0x39401982f703f6 0x1520b7c0610d86 0x19a400b8115050e 0x1e8400281c703ae) (w 0x5640158027037a 0x4dc09a806b0276 0x1b0c17b81f50ed2 0x1afc20586c700c2)))))) (q (q (q (q (q (w 0x4c4072803302de 0xd6c239822e804f 0x45413483830c4e 0xc4c16b80170d5e) (w 0xb144de894d079a 0x1b3c3638027076e 0x1b0c0b786bf0816 0x8142c0853f00c2)) (q (w 0xe7c1d1839d03e2 0x4dc09a813100d6 0x22200bc0e505ee 0x39401986510402) (w 0x9b4238804a804f 0xcc09a8131026e 0x5e01380e5002e 0x2f2013c24d0489))) (q (q (w 0x3f2015c033000a 0x5c3b5404b802e 0x39600b82c280c3 0x22009c0170025) (w 0x5c4304009802e 0x4c600b88b281fb 0x79209ac0171199 0x5c48a4137802e)) (q (w 0xbe00b802e82b3 0x24820b7c0170711 0x5c12741d7802e 0x7f600b892a83cb) (w 0x83a117c0170f85 0x5c11f420f802e 0x3e00b800e846f 0x26a11fc01711f9)))) (q (q (q (w 0x5c050409b802e 0x5e00b87ca8143 0x10e02182310089 0x18bc041852b02fd) (w 0x50c07983b082ff 0x102c34a840d0c5e 0x6e20a1c2b5055e 0xeac18584190822)) (q (w 0x8143e4853f0aaa 0xad415882af03ee 0x50c34e869502fe 0x17120a1c17f0826) (w 0x192401986770a5e 0x4220a1c6a50286 0x3920bfc06501ba 0xf0408d41b98fde))) (q (q (w 0x8c61ee81d08237 0x1432082c1050415 0x1412127c0eb01da 0x6c43ea41b5836a) (w 0xbdc04f8099000e 0x141204fc1df018a 0x7fc0d18165032e 0x99c077806d0946)) (q (w 0x186404182130476 0x50c2fa866f0d8a 0x214019809f00db 0x27e07180eb0196) (w 0x195c075819b0cdd 0x26402e409f813e 0x1ac52d405d813e 0x19bc04184a30a0a))))) (q (q (q (q (w 0x17407185f501d6 0xd4c00a801680bb 0x4c204cc14100ba 0x54451809f80ba) (w 0x28e0518007001a 0x962036c8cb00d9 0x8143a787a11342 0x2b404f40c58286)) (q (w 0x225417b409f80ee 0xccc02e800d013e 0xfcc375409f8146 0x1a140368123123e) (w 0x28c02e80850066 0x2640f8850f0666 0x118417b405d813e 0x16bc126810f070a))) (q (q (w 0xe340dd82530bea 0x128c2e980b3129e 0x17432b82030106 0x17604c809f0cde) (w 0x1a12036c219048d 0x17405f8033020a 0x2b404440998cde 0xbdc140806b02de)) (q (w 0x264070821100c6 0x9340b44063801a 0x195c10080a48133 0x5402585af00c6) (w 0x18c4df821280c7 0xe0a02ec20100ba 0x1a12031c0e506ea 0x17432b80330192)))) (q (q (q (w 0x50c0ad405d8ba6 0xe0a18002813f 0x126a051c1430931 0x50c3b940a58286) (w 0x38e0a1852281c3 0x1252077c1430921 0x50c443410f8286 0x4c60a1818a8247)) (q (w 0x255a09fc143027d 0x50c01e41418286 0x56e0a18868807b 0x17d2067c143019d) (w 0x14320a1c343050e 0x34015416580ba 0x93c0f2400d82ca 0x195c0a185d28057))) (q (q (w 0x50e04184a30d6a 0x36019800d0056 0xb2c10785410141 0x34063869f068a) (w 0x1c00280f10432 0x1614380cb001a 0xd4a006c0330285 0x34015c0c7002e)) (q (w 0x174a002c69f000a 0x1600286850192 0x392006c033077d 0xcc1b340a180e2) (w 0x17940bc85048193 0x34413340f18cbe 0x59606383528287 0x225c1ea81a50261))))))) (q (q (q (q (q (q (w 0x3cc113416f85ae 0x5e6065806e81e7 0x84a0c5c0df00dd 0x1eea0cbc23b046a) (w 0x103c0ce419b82f2 0x2e20cec4130352 0x48409282bb04fa 0x5ec0358292824b)) (q (w 0x69617b819d09b6 0x1824204821f0a19 0x66c34741a98066 0x14c41c383db05ae) (w 0x8142aa874f0352 0xbdc0d2864b09b6 0x5ec090819d024a 0xb5c038868e8337))) (q (q (w 0xe1c4b682a90d56 0x104420685310a1a 0x4840bd81250336 0x67a090c19d09b6) (w 0x4840cc81210822 0x1d541b980f48243 0x236400a812081eb 0x5dc14e4125841a)) (q (w 0x85c104415382a6 0x66610b845882ef 0x66e03482c90621 0x67633d80df0cbd) (w 0x6b205bc10f016d 0x17ea087c59506c6 0x15040c1419f835a 0x6960e282f68307)))) (q (q (q (w 0xfe01f80410551 0x135a020c19105ed 0xe342d041918146 0x168c0f180808353) (w 0x20c29581270536 0xbdc03e81bd0276 0x3ba03ec1f50ed2 0x195407082d7015e)) (q (w 0x20c251817f0c9e 0x386100865a8103 0x296a0d6c06f14b5 0x304337418b8316) (w 0x1ad2060c18b0816 0x3040fa8519091a 0x6740d640c18816 0x14cc19740c18182))) (q (q (w 0x71619d818b814a 0xde414b81370705 0x6340328504826f 0x7c0c8814a831b) (w 0x95432e416182c2 0x77e12a86568323 0x35c39381610f41 0x6b4035807701b6)) (q (w 0x181c1d282330162 0x1862058c1f50ed2 0x8e208bc11702ea 0x275433740f581ea) (w 0x1474132805082c3 0x104c17b81a102eb 0x2c434141ad8816 0x2c620781ad0cbe))))) (q (q (q (q (w 0x78e323820107dd 0x2c4323865f0406 0x253c2e14203835a 0x4de0888136841b) (w 0x168c02680cb02c9 0xdb410685e5026e 0x472026c6470cbe 0x5540f9835b0892)) (q (w 0x13434583e70cbe 0x129420586850406 0x20c0fa85810946 0x3040d6868303e2) (w 0xbda026c0b1081e 0x73c1aa40b1827a 0x362060c0cb01a2 0x93427540d9864e))) (q (q (w 0x22a40f58215023b 0x4fc062402d805a 0x94406d80d703fe 0x1b3417b87ab05ce) (w 0x1ae2062c6e30c42 0xf406580df0356 0x10cc193820703fe 0x15bc31086cd0452)) (q (w 0x69c1eb40d783ee 0x103406240db8302 0x1b8c1c3810d01b6 0x1edc33984090db6) (w 0x1ae2062c04d00fe 0x9cc1ef82d30182 0x81c217833f007a 0x15c42eb833d0332)))) (q (q (q (w 0x43406b82231072 0x1bc431086cd02a2 0x20c29d81f10a1e 0xe1c0fb856f0f92) (w 0x1edc07d86e30416 0x19cc06286e900fe 0x24e2060c04d0db6 0x157206bc5a105c6)) (q (w 0x176c2f68387030a 0x50a07dc5f30be2 0xbdc0e480fb036a 0x20c2518417081a) (w 0x82c131825f021a 0xbdc0e9859681f7 0x3ec1bc8987081a 0x1e4105810d04ca))) (q (q (w 0x304026807f0f6e 0x9942ec40fb8812 0x30407d81378416 0x128c0c6814281f7) (w 0xf94142413d8106 0xde408881d10706 0x7642cb813d025e 0x173c1dd81dd03aa)) (q (w 0x7c42b085d30b96 0x434131826504be 0x3ec06083cf0416 0x522097c079009a) (w 0x75425488310046 0x173c1c382fb01b6 0x17442e985cb0b72 0x95412f826504c6)))))) (q (q (q (q (q (w 0x1e4097820b021a 0x7c428780fb0182 0x1fc3db81f70f92 0x4dc06040db809a) (w 0xfa40a740c181b6 0x5d406240db829a 0x3ee13a86e8818b 0x38c1de82c10755)) (q (w 0x7cc01a82eb08a2 0x1b8c1f38387084e 0x1e3c2a6855501f6 0x1b6c374894b0b12) (w 0x3140ba86cd0c42 0x67201ac0c1009a 0x6741b680cb06aa 0x2340ff803c8183))) (q (q (w 0x6aa01ec2130476 0x32c0ce80c101b2 0x1edc0fb856f0cbe 0xb9c49c40c180fe) (w 0x10243e786830182 0xd4345804d0cbe 0x168c08880f0818b 0x19e418d830900c6)) (q (w 0xd406286850d16 0x6dc52e40638626 0x36604184a30212 0x3442f287ed09a9) (w 0x18c3c280d9033a 0x197c190814f0626 0x1a0434486850776 0x7dc3e481f10ac2)))) (q (q (q (w 0x18e01a804d018a 0x3660ce836d03a1 0x36408484110d59 0x128c345806307ca) (w 0x2c2031c0350106 0xc8447482f1038e 0xb410080808163 0xb1c44082f70676)) (q (w 0x14ec303806b02e6 0x158403f87b701b6 0xeec1d6802303e2 0x4240fb87c90d02) (w 0x84c05680830946 0x19ec3e786830182 0xf40a881328047 0x8c1b6847f0892))) (q (q (w 0x42402c80b107ca 0x30c1d6813b0182 0x1edc03187cf0d06 0x15842ba84a30f92) (w 0x20c0fb807f0776 0x1a2c062868503e2 0x1a2432f867d0c0e 0x8e02680350d02)) (q (w 0x1a0420488230d09 0xd434480230896 0xcec067402d809a 0xf606f80d10b2a) (w 0x46c01e80490211 0x1f3c11486810aea 0x7c42c0844b005a 0x19f432f86890046))))) (q (q (q (q (w 0x13401a80830946 0x8c237802d04c2 0xb8c2d34023806a 0xb6206898705ee) (w 0xeec02589710b4d 0x15841bc802d0d6a 0x1ae4358868f03e2 0x281c07f807901be)) (q (w 0x31c0d5402d809a 0xf633a80358046 0x59201ac0cb0069 0x34401a85fb06de) (w 0x8c01680cb007a 0xd617c8402805b 0x14a01ec06f1271 0xf40d082f70822))) (q (q (w 0xf40708212807b 0x1e40168023009a 0xf60378a5c805b 0xc2016c1750059) (w 0x2024c0c7023a 0x134411081d903b6 0x1cfc28786931202 0x1bfc25084bf097a)) (q (w 0x902000c0df0312 0x267c52e40538946 0x1ba400080ad00a6 0x1b341e782330812) (w 0x19cc35c80df005a 0x65c10540018046 0x1ae406f80010cb6 0x261c06b40018ce6)))) (q (q (q (w 0x14c0b08a5c80a7 0x1722031c02501fe 0x37c03fc20b04ca 0x8c000803d00c6) (w 0x7640ed85928003 0x5841f38321025a 0x199c0128053017e 0x220c2b0866d0cd6)) (q (w 0x3fc33981f10a1e 0x62a012c66501ba 0x2204057834d06ba 0x6c29d806505ae) (w 0x84c04184a30212 0x180c332866d004a 0x8c000802d009a 0x37c03f86b88003))) (q (q (w 0x1ffa000c001020a 0xb40f8850f063e 0x223408640018002 0x7c428788830282) (w 0x14841708182804b 0x7940b680bb02ea 0x13406580c7046e 0xb4000802308de)) (q (w 0x3dc107854080a7 0x18e39f827703f2 0x41c12680ad0061 0x18c28884bf0ffe) (w 0x1e402980c701ea 0x40168023009a 0x67401e4001810e 0x23c0e2402d8002)))))))) (q (q (q (q (q (q (w 0x181c0b9888100ca 0xb6c00d8683033a 0x14ec32f867b04f2 0x4011802d0106) (w 0x8c33c820e8037 0x1792016c0010036 0x32c068835306de 0x103402486848063)) (q (w 0x84c03780ad05ee 0x197c063809b0062 0x6c01685410d02 0x13401180010d12) (w 0x1cc1bf8a5a8003 0x296a00dc0830946 0x19343228655134a 0x8e019840f0036))) (q (q (w 0x6e019801b0155 0x31c00b817906a5 0x6c20982f700b6 0x44c11f40178046) (w 0x2534030886a8037 0x743c24023858a 0x1f2405a81470112 0x1dc52e401d83ee)) (q (w 0xcc10080aa805b 0x12602d820e8063 0x12410081010079 0xb601680330062) (w 0x80410980cb0035 0x322018c033009e 0x27cc08a877103ce 0x84c04480cb00be)))) (q (q (q (w 0xc400b802d082a 0x11c41268468807b 0x195c2f0850507f2 0xc401e82010c8a) (w 0x7c42ba80830946 0x5c01684150066 0x44c1b780fc802f 0x7a40644031802e)) (q (w 0x80447c8108807b 0xf417b807700d6 0x20c2518017035e 0x27ca00bc0310066) (w 0x20c2518213071a 0x8040068644807b 0x128c00b8115007a 0x3601880330106))) (q (q (w 0x5e0198201009d 0x12c00b82990351 0x5e04184a3001a 0x3fc018c2010425) (w 0x6e201ec00d002e 0x20c29d888106b6 0xcc01e86550c9a 0x3400b80ff005a)) (q (w 0x191407c864c802f 0x340198017007a 0x17a41b78350801b 0x32c06f80d10d1e) (w 0x198c01882b90576 0x36019800d0c96 0xbda00bc19505ed 0x70c17b402d8326))))) (q (q (q (q (w 0x1260e082f6807b 0xbda026c1e105ed 0x4d417b40538436 0x17e0ae82f680b7) (w 0xbda030c22b05ed 0x49417b406391b2 0x1ce0d8809c80cb 0x90a03cc54505ed)) (q (w 0x11c417b407f8362 0xee01d82f68103 0x1f204dc34905ed 0xdc02a407d8362) (w 0x60068000806f 0x361cd83950865 0x1a0a02ac20100ed 0x1a2c342867b01ce))) (q (q (w 0x9ec050409d8d02 0x1a242a4824a8143 0x2d61c685ac8163 0x174a05fc0270639) (w 0x9c400040c184ca 0x31614480008187 0x2063c28f0001 0x25b437840c9850e)) (q (w 0x1e8c17440cf8db6 0x195437186e5014e 0x1ba2053c1f10aea 0x64403340cf819e) (w 0x25417240678206 0x4447828100a6 0x3461418000812b 0x206bc28b0001)))) (q (q (q (w 0x3b40004017802e 0x36e075800081b3 0x206fc0e90001 0xa0400040e184fe) (w 0x3a6061818e81c7 0x2075c0c30411 0x10400040ed82be 0xb601680008083)) (q (w 0x2078c2110001 0xa3400040f584fa 0x3ee0be800081f3 0x207ec1cb0001) (w 0x30c098405380a6 0x40606187f481ff 0x2082c1590001 0x75c000402f805e))) (q (q (w 0x1ee03d8000820f 0x2088c2a30001 0x1fc000407980f2 0x476116800080ff) (w 0x56a092c2cf0001 0xec000412f8186 0x4c644780008077 0x204dc09b0001)) (q (w 0x30c0b74001800a 0x30e0618176800b 0x58c32e891d0861 0x4d62a586da8267) (w 0x4d4225812b0db9 0x19e03381de8257 0x182022c0f50089 0x1ad2030c0f5101e)))))) (q (q (q (q (q (w 0x1209bc6d7044a 0x1b940548387015e 0x5fc10285550dba 0x12054c1f5098e) (w 0x1616b83870336 0x15c04d413d82fe 0x297404a4057802e 0xd5204ac05300ae)) (q (w 0x9820a0c36d0462 0x143c05380cf00ce 0x40c2da406783e2 0x2d605a85b30b5e) (w 0xe3405a8115006d 0x2606880090402 0x19c00d803d0092 0x15bc0a081331272))) (q (q (w 0x20c0fb83270946 0x5ec00b804105ca 0x14c04a8007024a 0x11fc01a83548037) (w 0xaa01ac36d1272 0xa84341401b8036 0xdc18f8168806f 0x15540f8850f018a)) (q (w 0x5ec00d8a5d040a 0x42c15380748093 0x1aca029c0830946 0x19e35886bb12da) (w 0x2a202dc0d100b5 0xa9c0348347021e 0x20c25180c9033e 0x1a652e817b00ce)))) (q (q (q (w 0x6c024809b00ba 0x256112818680eb 0x19c03a80a705ea 0x1554024817b00ba) (w 0x26c00d8a5d040a 0x19c35a405d9272 0x1a4004865680cf 0xb40208a5d0192)) (q (w 0xf402d80830946 0xbd404a81368013 0x5ec0338009014e 0x2652e82050aaa) (w 0x128c085805308ad 0x24e4004403d8106 0x2600d804900ba 0x7e41fc82010479))) (q (q (w 0x4ec08980e3007a 0x17c0d28081055a 0x4a024c1f509fe 0x13452c81250262) (w 0x32401e40138092 0x492009c01300b2 0x6c0048013000e 0x1a0409e8682800f)) (q (w 0x49404280870cf6 0x20c29584a30012 0x6c52e82050aaa 0x3140224007800e) (w 0x5c2a0800701a2 0xc9c28f81728013 0x3d404380b90cf6 0x1504041853b08de))))) (q (q (w 0x1c00d80170012 0x4e07a80428013 0x26003800900c1 0x5e062808703c5) (w 0xf6100825b0375 0x19542f086230cb9 0x14401e864d008b 0x14ec07181f90192)) (w 0x3d8106 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107061360),(1,1805962143481282566),(2,7343059255228712708565692682747914),(3,8486376072299997454382),(4,8486376072301138624558),(6,203417369485362),(7,98967590600871),(9,138553633103986),(11,16980033586),(13,8486488668889630851118),(14,544997684231462919),(17,100954640976720565942566959),(18,309521583517029985815810424847),(19,100617260679225),(20,119856365101171),(21,120409543622770),(22,11476754478),(23,828762948294205575),(24,450586),(25,1581239),(26,9335151508263670071342),(27,896339319089546939019681071146),(28,100616656707630),(29,1035921383119323182),(30,623992510003928825288293826681),(31,58830448975883),(32,11611234350),(33,138553633161330),(34,104581381609620952058650678),(35,120408737988662),(37,13020405905),(39,12215099446),(40,24),(42,450607),(43,66195846730801754559004718),(49,100617260425262),(50,6752310065730753216558),(51,623994323983120710564492034090),(54,101167352135706),(55,385050),(56,16980336835),(57,126456119320623),(59,385046),(60,7158165463546123599918),(61,12349530259),(62,8855301925681595015182),(63,9335106444225487724591),(65,428),(67,12886392897),(68,180238),(75,100617193595030),(76,21476352065),(77,873792345753042990),(78,7342856270845887814179474625159232),(79,264949393471234821048244518918),(80,139104395944051),(81,1823976541990764550),(82,1841990940500246534),(84,5111746645579884471570256844144646),(85,12214755382),(87,6107512851),(88,76170960747881609206169650),(91,16321753051493542756696070),(92,124258908258418),(95,6752310062978416779311),(96,1080930438539124793),(97,96725355269307110237872146),(98,2072769),(99,2072733),(102,72542264354737062352347190),(105,6107291677),(106,16443146355),(107,2072757),(108,14698111115),(109,14698111123),(111,14698127515),(112,1466523),(113,11946770586),(114,1671362),(115,109412398879118454434881627),(116,1342130966025822218),(117,1378131176279400466),(118,12282388594),(119,1751918947952836614),(120,12282388627),(121,517972787999858726),(122,1466539),(123,124259512238194),(124,2072749),(125,124258908299378),(126,100616455241842),(127,1697298636805591089158),(128,168229104672791),(130,100617327837352),(131,1040432681274671254),(134,532528),(136,100616723710066),(139,11142914320168420458531),(141,1693419988130259017),(142,100615649935474),(143,873790146729820294),(144,94018043199622),(145,1824007879146037254),(147,15975961337305821478959),(148,873791246241448070),(149,9298212981914108584035),(150,59380809293866),(151,16322417255883433553510406),(152,12148097178),(154,1053968764695896163),(156,107214464712872),(159,255045873156951779398740230154),(160,1139531113724854387),(165,10847144912192706764806),(169,8523287576497140080755),(171,208915598835820),(180,21475369016),(181,15053083657681976754216),(184,2351296),(185,104580717454782197068726298),(186,991297),(191,19193880587),(210,792727004046802990),(245,8486484141098331586675),(246,130872971774374953070288910),(247,1515585),(248,413),(250,432),(251,420),(253,416),(254,8043591158639566749851),(256,450583),(258,424),(261,532536),(265,213014),(268,1237018),(270,517972787932479526),(275,13208386729564038815782),(276,63779392733266),(279,98967590625448),(298,175929981149239),(299,1139534962821079154),(304,9298240005715929227328),(309,1135039055211135032),(333,29058670640),(339,6107144206),(340,58830449360938),(345,2028471242300489109506482273075206),(364,63779392602162),(366,129207314784410),(370,1053962723422060682),(376,517973337956999210),(387,981890280205058075),(400,13577348635934797389872),(406,1522266157712302098),(460,277331515939561726010775109666),(483,121504424403051),(505,175934276608065),(578,139103993290946),(593,3514655),(601,166029410197518),(611,3547423),(613,3186983),(614,3186987),(615,3318099),(631,3186995),(641,563016481593196636),(646,1080944184179867760),(652,3547457),(661,3514703),(669,3514715),(672,15705358563),(682,3481963),(683,14315231909132372639788),(689,13651153631026661179442),(695,3449203),(707,1693419988130340967),(714,68727597850716),(935,3481903),(938,14765744323),(948,3547439),(961,14094483479),(987,3416427),(996,3449191),(999,8634112159971199967296),(1010,98416760938634),(1083,563008783400542222),(1089,1441220608355999797),(1090,117269494144196338226946082),(1094,122105197422654854925770786),(1129,864790096045736000),(1131,981890279064297536),(1151,19193520150),(1174,131957100691503),(1180,1974318),(1190,183623408468015),(1229,12282405030),(1247,1080983767806246939),(1325,1892398),(1326,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xc8405781a301fd 0x741f382d7025a 0x1a04345868302fe 0x158428782550cf6) (w 0x7604184a303e2 0x116326804f0089 0x114000803d0039 0x297400b80830a76)) (q (w 0x38c0fc803b0036 0x649c80070012 0x32c01880870c8d 0x1972003c0c50002) (w 0x80432d8655019a 0x1c52e80cb0426 0x3da003c9390002 0x150406c80df0fca))) (q (q (w 0x26000800714ba 0x2e4193808702e5 0x31407080830a76 0x80402240178196) (w 0x20c29d8213002e 0x150400480010196 0x982000c00714ba 0xb62003c03302ea)) (q (w 0xc9c0fc84370256 0x15c0a082e500c6 0xac0fb856f005a 0x5d405840098002) (w 0x38c06a81f9006a 0xac004803b0262 0x2652e80010066 0x19200bc0270415)))) (q (q (q (w 0x3d406b822f0072 0x6e01680410002 0x2ec05483f300f1 0x7d428c80670032) (w 0x1ea00ec00114ba 0xdc00e809b03de 0x297401982050aaa 0x6c016817b0012)) (q (w 0x29742a080130002 0x43418340138036 0x84c02c81a5038e 0x6e01980ad0216) (w 0x7ac04b80290349 0x41400dc0390036 0x11bc07c80e301e2 0x4440fa84c70012))) (q (q (w 0xea004c0010026 0x4c0048111000e 0x1e49c800114ba 0xcc122899b04dd) (w 0x5fc05780048013 0x1a04341867b05ae 0x1554041852b0946 0x4a40044005840a)) (q (w 0x36c0008063023e 0x384004c00701b2 0x5c0024013800e 0x4c0fe80390066) (w 0x1c07080d7018e 0x1600080f914ba 0x3a009c21901f9 0x1412b80130072))))) (q (q (q (q (w 0x1c065854101f2 0x1b2002ca5d0002 0x7d428c8169049a 0x2404e80070196) (w 0x29741028555000a 0x1a004c0010066 0x10a003c00901c2 0x4002800701da)) (q (w 0x296c49c8a5d0a82 0x1616e80e48003 0x113c27880c30865 0xe04f8003016e) (w 0x51417680ef0aad 0x1d3c0df82f10552 0xbcc1594007840a 0x872004c59502ae))) (q (q (w 0xfc00481450042 0x20c25180890212 0x7c42ba811b0b02 0x59c052816a8013) (w 0x3cc0de802105a2 0x45c3034013843a 0x235c4a640178232 0x7600082c50046)) (q (w 0x2011c0770001 0x27c0df402780aa 0xae01380aa8053 0x1ac0fa81ed00ed) (w 0x12c2f2402d83aa 0x1ac33d807d054e 0xc6000802b0066 0x49c084804b137d)))) (q (q (q (w 0x128c018802d00d6 0xcc242808303ea 0x161a018c02b0002 0x1a1434586890896) (w 0xcc0f885750d02 0x4240658004806b 0x404184a300d6 0x7ac00c8122800b)) (q (w 0x43444180ad111a 0x1ba435a80890212 0xb4362806b0dd6 0x1da400b8035000a) (w 0x20c0fa84a30a32 0xac01980730062 0x92200bc40f0002 0x3c05f4019805e))) (q (q (w 0x3e408280d711a6 0x54c083400f8066 0x1a0c07c800f003a 0x1bc0658077015a) (w 0xac01980830a56 0xcc13080170002 0xac016802b002e 0x5c000892d0002)) (q (w 0x3e40f78106801f 0x1ba4060826a803b 0x1a1404480ad003a 0x24114401d8066) (w 0x1ac00e892c8013 0x5c000802b001e 0x4a00bc40b001f 0xe1c01f80070366)))))) (q (q (q (q (q (w 0x7d43b484b30116 0x132c0a58028803b 0x10ca014c1cd110a 0x3ac4a681bf07a6) (w 0xa42778021003e 0x3a40df401f910a 0x20c295801e8043 0x1da425981f70ade)) (q (w 0x158a00fc06b03ea 0x22401280930122 0x960fb856f0426 0xa6046808f05b1) (w 0x1a2c03780a1060d 0x22017c0330002 0x112c20486830f9e 0x19f43408689005e))) (q (q (w 0xac019806b0c0e 0xbe00b8001001e 0x72018c409001d 0x1b8c36d829b0392) (w 0x7d4035806f00ee 0x7ac04c8018803b 0x146403f80a101f2 0x32c03b80ad03ea)) (q (w 0xa00cc00100de 0x1c0d9821d0592 0xe1c0e481cd007e 0x1b7436886e50536) (w 0x12cc045801d0032 0x8cc035807700de 0x7d43b48519082e 0xc400081f70ade)))) (q (q (q (w 0xbc00b800f0056 0xcec1cc85028007 0x3ac2b1832d057e 0x223444284cf09de) (w 0x12cc14d81c9039a 0x1e28c88830ed2 0x221409f84cd0041 0x1da4259829b0392)) (q (w 0x6406e80068033 0x15bc04184a30212 0x7d428c888303ee 0x82a003c0250052) (w 0x114c27984330202 0x4c0a2813f0146 0x4d414d803f0392 0x15bc36686e30db6))) (q (q (w 0x1da403584b303ee 0x1dc037808b03ea 0x1b5400f829a8027 0x1bc04581f50d7a) (w 0xe1c004401980ee 0x7d43b484b3000e 0x51409740078896 0x1b040068227007e)) (q (w 0x640038397072a 0x22c009844b1106 0x1ac03b806f0966 0x1f240fa87690a32) (w 0xc20481f70ade 0x8cc0008017005e 0xe00784170056 0x42405680cb0239))))) (q (q (q (q (w 0x1ac001800111fe 0x34c32640078002 0x13c02380098bc2 0x260278008801b) (w 0x8a003c171000d 0x9c006400f8166 0x1e00380030002 0x3c004400d818a)) (q (w 0xcc0008051000a 0x11c3264005800e 0x195402785e110ee 0xcc013806b0cba) (w 0x1c0008005001a 0xe15e80018006 0x2002c00b0001 0xadc00040078576))) (q (q (w 0x2e00880008013 0x484006c0150001 0x19e2007c00b000a 0x463258033005a) (w 0x1400680bd0689 0x4e1198009000e 0x4002850d0022 0x296c008c00b001a)) (q (w 0x1d541e386aa802b 0x452e869b00e2 0x35c00d8138802f 0x3ec07386ab01f2) (w 0x5c34780130c96 0x20c0fd84a30f6e 0x14340088a5d0d36 0x3400080150d2e)))) (q (w 0x2c0038003001e 0x1e0c03b4001800a 0x2001c009000e 0x31272) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h94 h95 h107 h108 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2576540 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1247,Z2795,Z3984⟩,⟨Z404,(R (R Z1499 u95 95) u125 125),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4073⟩,⟨(R u94 Z707 94),(R u98 Z1948 98),Z3589,(R u94 Z707 94)⟩,⟨Z1032,(R u112 (R u108 Z2479 108) 112),Z3873,Z1032⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1290 18),Z2878,(R Z4013 u124 124)⟩,⟨(R u65 Z450 65),(R (R (R Z1627 u16 16) u30 30) u31 31),Z3335,Z4097⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2052 112),Z3639,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1076,(R u98 (R u82 Z2586 82) 98),Z3902,Z1076⟩⟩,⟨⟨(R u1 Z212 1),Z1375,(R (R Z2960 u123 123) u125 125),(R Z4032 u124 124)⟩,⟨Z573,(R u34 (R Z1729 u2 2) 34),Z3463,Z4143⟩,⟨Z934,(R u108 (R u107 Z2200 107) 108),Z3756,Z934⟩,⟨(R u119 Z1159 119),Z2655,(R Z3924 u76 76),(R u119 Z1159 119)⟩⟩,⟨⟨(R u39 Z310 39),Z1410,Z3089,Z4051⟩,⟨Z650,Z1898,Z3536,Z4159⟩,⟨(R u18 Z971 18),Z2338,Z3826,(R u18 Z971 18)⟩,⟨Z1210,(R u119 Z2739 119),Z3944,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1256,(R u127 (R u119 Z2834 119) 127),Z3988⟩,⟨(R u1 Z415 1),(R u94 Z1530 94),(R u63 Z3269 63),(R Z4077 u124 124)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1965 39),Z3595,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1043,Z2512,Z3881,Z1043⟩⟩,⟨⟨(R u65 Z125 65),(R u94 (R u82 Z1319 82) 94),(R Z2884 u55 55),Z4017⟩,⟨Z472,(R u94 Z1644 94),Z3363,Z4101⟩,⟨(R u82 Z901 82),Z2070,Z3684,(R u82 Z901 82)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2604,Z3911,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),Z2965,Z4036⟩,⟨(R (R Z591 u16 16) u44 44),(R u39 Z1765 39),Z3488,Z4147⟩,⟨Z938,(R (R Z2299 u47 47) u61 61),Z3786,Z938⟩,⟨Z1184,Z2673,(R Z3930 u76 76),Z1184⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1421,(R (R Z3095 u44 44) u59 59),Z4058⟩,⟨Z654,(R u34 Z1906 34),Z3542,(R Z4163 u124 124)⟩,⟨(R u18 Z985 18),(R Z2351 u48 48),Z3830,(R u18 Z985 18)⟩,⟨Z1217,Z2756,Z3948,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1273,(R u127 (R u119 Z2847 119) 127),Z4002⟩,⟨(R u1 Z423 1),(R u94 Z1538 94),Z3317,Z4088⟩,⟨(R u112 Z818 112),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3615,(R u112 Z818 112)⟩,⟨Z1051,Z2539,Z3885,Z1051⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1332 82) 94),(R (R Z2933 u59 59) u61 61),Z4021⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1666 1) 34),Z3403,Z4127⟩,⟨(R u82 Z909 82),(R u107 Z2102 107),Z3704,(R u82 Z909 82)⟩,⟨Z1129,(R (R Z2620 u55 55) u59 59),Z3915,Z1129⟩⟩,⟨⟨Z261,Z1398,Z2971,Z4043⟩,⟨(R u15 Z621 15),(R u34 Z1802 34),Z3496,Z4151⟩,⟨Z951,(R Z2324 u111 111),Z3801,Z951⟩,⟨Z1189,Z2710,(R Z3935 u76 76),Z1189⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1447,Z3194,Z4062⟩,⟨(R Z666 u79 79),(R u34 Z1917 34),Z3559,(R Z4167 u124 124)⟩,⟨(R u82 Z1007 82),Z2363,Z3849,(R u82 Z1007 82)⟩,⟨Z1226,Z2767,Z3955,Z1226⟩⟩⟩,⟨⟨⟨Z88,Z1282,Z2871,Z4009⟩,⟨(R u65 Z443 65),(R u94 Z1542 94),Z3325,Z4093⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2018 39),Z3619,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1070,(R u34 (R u18 Z2560 18) 34),Z3896,Z1070⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R Z1364 u31 31) u59 59),Z2946,Z4028⟩,⟨(R u107 Z554 107),(R u98 (R u65 Z1692 65) 98),Z3452,(R Z4131 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2115 u106 106),Z3738,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2647,(R Z3920 u76 76),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1403,Z2991,Z4047⟩,⟨(R u15 Z631 15),(R u39 Z1867 39),Z3506,Z4155⟩,⟨Z964,(R (R Z2328 u111 111) u125 125),Z3813,Z964⟩,⟨Z1197,(R (R Z2724 u55 55) u61 61),(R Z3939 u76 76),Z1197⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z3201 u30 30) u61 61),Z4066⟩,⟨(R (R Z692 u16 16) u30 30),(R u98 Z1937 98),Z3574,(R (R Z692 u16 16) u30 30)⟩,⟨(R u82 Z1012 82),(R u112 Z2371 112),Z3861,(R u82 Z1012 82)⟩,⟨Z1235,Z2779,(R Z3959 u124 124),Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1248,Z2802,Z3985⟩,⟨Z405,(R u94 Z1527 94),(R u63 Z3265 63),Z4074⟩,⟨Z719,(R u98 Z1949 98),Z3591,Z719⟩,⟨Z1037,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3874,Z1037⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1303 18),(R Z2880 u55 55),(R Z4014 u124 124)⟩,⟨(R u65 Z452 65),(R (R (R Z1629 u16 16) u30 30) u31 31),Z3337,Z4098⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2057 112),Z3641,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1077 18),(R u98 (R u82 Z2587 82) 98),Z3903,(R u18 Z1077 18)⟩⟩,⟨⟨Z218,Z1381,(R (R Z2961 u123 123) u125 125),Z4033⟩,⟨(R (R Z587 u16 16) u44 44),(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106),Z3464,Z4144⟩,⟨Z935,(R u108 (R u107 Z2205 107) 108),Z3763,Z935⟩,⟨(R u119 Z1171 119),Z2656,(R Z3925 u76 76),(R u119 Z1171 119)⟩⟩,⟨⟨(R u15 Z314 15),Z1412,(R (R Z3092 u44 44) u59 59),Z4052⟩,⟨Z651,(R Z1899 u103 103),Z3538,(R Z4160 u124 124)⟩,⟨(R u18 Z972 18),Z2339,Z3827,(R u18 Z972 18)⟩,⟨Z1213,(R Z2751 u125 125),Z3945,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1259,(R u127 (R u119 Z2837 119) 127),Z3992⟩,⟨(R u1 Z417 1),(R u94 Z1533 94),(R u63 Z3271 63),Z4078⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3596,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1044,Z2513,Z3882,Z1044⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R Z2911 u128 128),Z4018⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u94 Z1646 94),Z3392,Z4102⟩,⟨(R u82 Z903 82),Z2083,Z3686,(R u82 Z903 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2615 u55 55) u59 59),Z3912,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z244,(R (R Z1393 u95 95) u123 123),Z2966,Z4037⟩,⟨Z618,(R u107 Z1792 107),Z3489,Z4148⟩,⟨Z941,(R (R Z2300 u47 47) u61 61),Z3787,Z941⟩,⟨Z1186,(R (R Z2697 u100 100) u124 124),(R Z3932 u76 76),Z1186⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1425,(R (R Z3096 u44 44) u59 59),Z4059⟩,⟨Z663,(R u34 Z1910 34),Z3543,Z4164⟩,⟨(R u82 Z997 82),(R u112 Z2357 112),Z3832,(R u82 Z997 82)⟩,⟨Z1222,Z2757,Z3951,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1274,(R u127 (R u119 Z2850 119) 127),Z4005⟩,⟨(R u1 Z424 1),(R u94 Z1539 94),Z3318,Z4090⟩,⟨(R u112 Z819 112),Z2011,Z3616,(R u112 Z819 112)⟩,⟨Z1063,Z2541,Z3886,Z1063⟩⟩,⟨⟨Z146,Z1341,(R (R Z2934 u59 59) u61 61),Z4024⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1668 1) 34),Z3424,Z4128⟩,⟨(R u82 Z910 82),(R u107 Z2103 107),Z3706,(R u82 Z910 82)⟩,⟨Z1130,(R u119 Z2632 119),(R Z3916 u124 124),Z1130⟩⟩,⟨⟨Z282,Z1400,Z2972,Z4044⟩,⟨(R u15 Z622 15),Z1852,Z3498,Z4152⟩,⟨Z952,(R (R Z2325 u111 111) u125 125),Z3803,Z952⟩,⟨Z1190,Z2719,(R Z3936 u76 76),Z1190⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1464,(R Z3198 u61 61),(R Z4063 u124 124)⟩,⟨(R Z667 u79 79),(R u34 Z1922 34),Z3560,(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),Z2365,Z3854,(R u82 Z1009 82)⟩,⟨Z1227,Z2768,Z3956,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1283,Z2873,Z4010⟩,⟨(R u65 Z446 65),(R u94 Z1547 94),Z3327,Z4094⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2021 39),Z3620,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1071,(R u34 (R u18 Z2561 18) 34),Z3899,Z1071⟩⟩,⟨⟨Z194,(R (R Z1366 u31 31) u59 59),Z2948,Z4029⟩,⟨(R u107 Z558 107),(R u98 (R u65 Z1694 65) 98),Z3456,Z4132⟩,⟨Z917,(R u34 Z2122 34),Z3739,Z917⟩,⟨(R (R Z1153 u31 31) u55 55),Z2652,(R Z3921 u76 76),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z307 39),Z1404,Z2998,(R Z4048 u124 124)⟩,⟨(R u15 Z632 15),(R u39 Z1868 39),Z3517,(R Z4156 u124 124)⟩,⟨Z966,Z2329,Z3816,Z966⟩,⟨Z1200,(R (R Z2726 u55 55) u61 61),Z3941,Z1200⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1473 u31 31) u61 61),(R u94 Z3221 94),Z4069⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1942 98),Z3575,(R (R Z694 u16 16) u30 30)⟩,⟨Z1023,(R Z2380 u106 106),Z3863,Z1023⟩,⟨Z1236,Z2781,Z3960,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1251,Z2804,Z3986⟩,⟨Z406,(R u94 Z1528 94),(R u63 Z3266 63),Z4075⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1955,Z3593,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1038,Z2488,Z3875,Z1038⟩⟩,⟨⟨(R u65 Z115 65),(R Z1311 u30 30),(R Z2881 u55 55),Z4015⟩,⟨Z460,(R (R (R Z1630 u16 16) u30 30) u31 31),Z3339,(R Z4099 u124 124)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2060 u100 100) u103 103),Z3680,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1083 18),Z2594,Z3905,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1389 u95 95) u123 123),(R Z2962 u123 123),Z4034⟩,⟨(R (R Z588 u16 16) u44 44),Z1746,Z3465,Z4145⟩,⟨Z936,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3765,Z936⟩,⟨(R Z1176 u95 95),Z2664,(R Z3926 u76 76),(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1413,(R Z3093 u59 59),Z4055⟩,⟨Z652,(R Z1901 u103 103),Z3539,Z4161⟩,⟨(R u18 Z981 18),Z2348,Z3828,(R u18 Z981 18)⟩,⟨Z1214,Z2753,Z3946,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1262,(R u127 (R u119 Z2841 119) 127),Z3997⟩,⟨(R u1 Z420 1),(R u94 Z1535 94),(R u63 Z3273 63),Z4083⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3613,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1046,Z2537,Z3883,Z1046⟩⟩,⟨⟨(R u65 Z127 65),(R u94 (R u82 Z1325 82) 94),Z2912,Z4019⟩,⟨Z512,(R (R Z1657 u95 95) u128 128),Z3395,Z4125⟩,⟨(R u82 Z906 82),(R Z2086 u43 43),Z3688,(R u82 Z906 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2616 u55 55) u59 59),Z3913,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z247,Z1394,Z2968,Z4040⟩,⟨(R u15 Z619 15),(R (R Z1795 u100 100) u103 103),Z3491,(R Z4149 u124 124)⟩,⟨Z948,(R (R Z2302 u47 47) u61 61),Z3789,Z948⟩,⟨Z1187,(R (R Z2699 u100 100) u124 124),(R Z3933 u76 76),Z1187⟩⟩,⟨⟨Z332,(R (R Z1444 u76 76) u124 124),(R Z3097 u44 44),Z4060⟩,⟨Z664,(R u34 Z1911 34),Z3547,(R Z4165 u124 124)⟩,⟨(R u82 Z998 82),(R u112 Z2358 112),Z3835,(R u82 Z998 82)⟩,⟨Z1223,Z2761,Z3953,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1277,(R u119 (R Z2855 u103 103) 119),Z4006⟩,⟨(R u1 Z426 1),(R u94 Z1540 94),Z3319,Z4091⟩,⟨(R u112 Z823 112),(R u39 Z2015 39),Z3617,(R u112 Z823 112)⟩,⟨Z1064,(R u34 (R u18 Z2551 18) 34),Z3891,Z1064⟩⟩,⟨⟨Z159,Z1344,(R (R Z2935 u59 59) u61 61),Z4026⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1669 1) 34),Z3432,Z4129⟩,⟨(R u82 Z912 82),(R u107 Z2106 107),Z3733,(R u82 Z912 82)⟩,⟨Z1132,(R u119 Z2633 119),Z3917,Z1132⟩⟩,⟨⟨(R Z298 u66 66),Z1401,Z2977,Z4045⟩,⟨Z628,(R u39 Z1854 39),Z3500,Z4153⟩,⟨Z960,(R (R Z2326 u111 111) u125 125),Z3806,Z960⟩,⟨Z1191,(R (R Z2721 u55 55) u61 61),(R Z3937 u76 76),Z1191⟩⟩,⟨⟨Z366,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z3199 u30 30) u61 61),Z4064⟩,⟨(R Z668 u79 79),(R u98 Z1932 98),Z3570,(R Z668 u79 79)⟩,⟨(R u82 Z1010 82),(R u112 Z2369 112),Z3858,(R u82 Z1010 82)⟩,⟨Z1228,Z2776,Z3957,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1285,Z2875,Z4011⟩,⟨(R u65 Z447 65),(R u94 Z1551 94),Z3328,Z4095⟩,⟨(R u18 (R u1 Z840 1) 18),Z2030,Z3632,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1072,(R u98 (R u82 Z2577 82) 98),Z3900,Z1072⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1367 u31 31) u59 59),Z2958,Z4030⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 (R u65 Z1695 65) 98),Z3460,Z4141⟩,⟨Z922,(R u34 Z2125 34),Z3741,Z922⟩,⟨(R (R Z1154 u31 31) u55 55),Z2653,(R Z3922 u76 76),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),Z1406,(R (R Z3015 u106 106) u124 124),Z4049⟩,⟨(R u15 Z633 15),Z1886,Z3521,Z4157⟩,⟨Z967,Z2335,Z3817,Z967⟩,⟨Z1202,Z2736,Z3942,Z1202⟩⟩,⟨⟨Z400,(R u94 Z1478 94),(R u94 Z3222 94),Z4071⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1943 98),Z3578,(R (R Z695 u16 16) u30 30)⟩,⟨Z1025,(R u112 (R u108 Z2472 108) 112),Z3866,Z1025⟩,⟨Z1239,Z2787,Z3981,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1254,Z2805,Z3987⟩,⟨(R u1 Z414 1),(R u94 Z1529 94),(R u63 Z3268 63),Z4076⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1959 39),Z3594,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1039,Z2499,Z3880,Z1039⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1316 82),(R Z2883 u55 55),Z4016⟩,⟨Z471,(R (R Z1631 u16 16) u31 31),Z3341,(R Z4100 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,Z3682,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1089 18),Z2597,Z3908,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),Z4035⟩,⟨(R (R Z590 u16 16) u44 44),(R u39 Z1752 39),Z3467,Z4146⟩,⟨Z937,(R (R Z2297 u47 47) u61 61),Z3774,Z937⟩,⟨Z1182,Z2665,(R Z3927 u76 76),Z1182⟩⟩,⟨⟨(R u15 Z317 15),Z1414,(R (R Z3094 u44 44) u59 59),Z4057⟩,⟨Z653,Z1905,Z3540,Z4162⟩,⟨(R u18 Z983 18),Z2349,Z3829,(R u18 Z983 18)⟩,⟨Z1216,Z2755,Z3947,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1265,(R u127 (R u119 Z2843 119) 127),Z3998⟩,⟨(R u1 Z421 1),(R u94 Z1536 94),(R Z3290 u48 48),Z4084⟩,⟨Z817,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3614,Z817⟩,⟨Z1048,Z2538,Z3884,Z1048⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1329 82),Z2922,Z4020⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1663 1) 34),Z3399,Z4126⟩,⟨(R u82 Z907 82),(R Z2088 u43 43),Z3697,(R u82 Z907 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2619 u55 55) u59 59),Z3914,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z249,Z1397,Z2969,Z4042⟩,⟨(R u15 Z620 15),(R u34 Z1800 34),Z3495,(R Z4150 u124 124)⟩,⟨Z949,(R (R Z2323 u111 111) u125 125),Z3800,Z949⟩,⟨Z1188,Z2700,(R Z3934 u76 76),Z1188⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1446 u76 76) u124 124),Z3177,Z4061⟩,⟨(R Z665 u79 79),(R u34 Z1916 34),Z3553,Z4166⟩,⟨(R u82 Z1000 82),(R u112 Z2359 112),Z3837,(R u82 Z1000 82)⟩,⟨Z1225,Z2762,Z3954,Z1225⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1280,Z2859,Z4008⟩,⟨Z429,(R u94 Z1541 94),Z3323,Z4092⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2017 39),Z3618,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1069,(R u34 (R u18 Z2557 18) 34),(R Z3895 u76 76),Z1069⟩⟩,⟨⟨Z173,(R (R Z1363 u31 31) u59 59),(R (R Z2938 u59 59) u61 61),Z4027⟩,⟨(R Z536 u43 43),(R u98 (R u65 Z1689 65) 98),Z3434,Z4130⟩,⟨(R u82 Z914 82),Z2109,Z3735,(R u82 Z914 82)⟩,⟨Z1135,(R Z2644 u123 123),(R Z3918 u76 76),Z1135⟩⟩,⟨⟨(R Z299 u66 66),Z1402,Z2978,Z4046⟩,⟨(R u15 Z630 15),(R u39 Z1866 39),Z3505,Z4154⟩,⟨Z961,(R Z2327 u125 125),Z3810,Z961⟩,⟨Z1192,(R (R Z2722 u55 55) u61 61),(R (R Z3938 u76 76) u124 124),Z1192⟩⟩,⟨⟨Z372,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z3200 u30 30) u61 61),Z4065⟩,⟨Z680,(R u98 Z1936 98),Z3572,Z680⟩,⟨(R u82 Z1011 82),(R u112 Z2370 112),Z3860,(R u82 Z1011 82)⟩,⟨Z1231,Z2778,Z3958,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1286,Z2877,Z4012⟩,⟨(R u65 Z449 65),Z1606,Z3333,Z4096⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2051 112),Z3635,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1074,(R u98 (R u82 Z2583 82) 98),Z3901,Z1074⟩⟩,⟨⟨(R u1 Z211 1),Z1370,(R (R Z2959 u123 123) u125 125),Z4031⟩,⟨Z568,(R u34 Z1723 34),Z3462,Z4142⟩,⟨Z924,(R u34 Z2134 34),Z3745,Z924⟩,⟨(R (R Z1155 u31 31) u55 55),Z2654,(R Z3923 u76 76),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1407,(R (R Z3017 u106 106) u124 124),Z4050⟩,⟨(R u15 Z634 15),Z1887,Z3524,Z4158⟩,⟨Z970,Z2336,Z3823,Z970⟩,⟨Z1203,(R u119 Z2738 119),Z3943,Z1203⟩⟩,⟨⟨Z403,(R u94 Z1479 94),(R (R Z3224 u125 125) u128 128),Z4072⟩,⟨(R u94 Z700 94),(R u98 Z1944 98),Z3579,(R u94 Z700 94)⟩,⟨Z1027,(R u112 (R u108 Z2474 108) 112),Z3868,Z1027⟩,⟨Z1242,Z2793,Z3983,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
