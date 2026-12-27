import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2570574 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105563585773596) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 15906611405) (lf 132507191877809)) (node (node (lf 86321394720907) (lf 136355548954736) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688721) (lf 1540278906820018198) (lf 14020102025498824900668)) (node (lf 1677910023) (lf 31339772796951) (lf 1135028616763703500) (lf 3440943)) (node (lf 1812127759) (lf 1679561) (lf 1925227) (lf 3342697))) (node (node (node (lf 11208302727) (lf 119858981978166) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 131955422757064) (lf 1666395090623021106)) (node (lf 3154239499) (lf 132503030833297) (lf 1777753) (lf 8658034801)) (node (lf 118209782161559) (lf 35737953558569) (lf 1892455) (lf 3506491)) (node (lf 160532187676712) (lf 1646665) (lf 1071986469458690250) (lf 3473779))) (node (node (node (lf 110511187370119) (lf 1572928) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 120410953392339) (lf 13724918087124272185396)) (node (lf 10035389090457605750796) (lf 63225878437907) (lf 1794139) (lf 3383707)) (node (lf 1269787) (lf 1414163272303001626) (lf 1071984270166999238) (lf 3408207)) (node (lf 100617059377319) (lf 1663051) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 14564368595) (lf 2039929)) (node (lf 12013707411) (lf 1089973376486105234) (lf 999920078253801626) (lf 3490079)) (node (lf 102814874558603) (lf 33539064438813) (lf 13282196226605859799080) (lf 3490139)) (node (lf 3825541159) (lf 1679437) (lf 16040943847) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 128653330300956) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 5033746447) (lf 1085498367919587504)) (node (lf 112711552868493) (lf 62126769446929) (lf 122610110881991) (lf 139104597410012)) (node (lf 3691175955) (lf 1396146674501828646) (lf 1135028616360984732) (lf 3162419)) (node (lf 19193348110) (lf 1630279) (lf 1630362445917470762) (lf 3506539))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 1053944578930204810) (lf 1728595) (lf 133605898215603)) (node (lf 122887) (lf 132504104607889) (lf 48934106505241) (lf 3187075)) (node (lf 963853893275631750) (lf 66524279136281) (lf 1612345848116068390) (lf 3408193)) (node (lf 12081004712) (lf 5436416009) (lf 1071985919098699946) (lf 3309941))) (node (node (node (lf 110512261177481) (lf 133053792796736) (lf 110512261177481) (lf 110512261177481)) (lf 26941189349415) (lf 120410953375891) (lf 136905641320661)) (node (lf 14026940559) (lf 102816619602099) (lf 1558295504352788506) (lf 3244301)) (node (lf 6107144219) (lf 102816283967642) (lf 1071984270166769830) (lf 3539279)) (node (lf 127005875314855) (lf 6107521035) (lf 130307900154029) (lf 3473791))) (node (node (node (lf 11476770955) (lf 1966192) (lf 11476770955) (lf 11476770955)) (lf 1071953480082866318) (lf 16443449557) (lf 13872528070709319761976)) (node (lf 14161207443) (lf 7852171315) (lf 68725718605909) (lf 3227941)) (node (lf 120409073868939) (lf 68723839311925) (lf 136904835915977) (lf 3318163)) (node (lf 7046832169) (lf 5167996941) (lf 1974385) (lf 102264782405656)))) (node (node (node (node (lf 1543626759) (lf 138548935098396) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 183623408467982) (lf 1085497268139327664)) (node (lf 918828891648401546) (lf 106114751783081) (lf 122609976631447) (lf 139104597410012)) (node (lf 5838659591) (lf 100617327796375) (lf 63229100089443) (lf 3359031)) (node (lf 12953297049) (lf 5839052807) (lf 131407546245323) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 119859250413626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 63227623530515) (lf 1099011914909499570)) (node (lf 96216999387271) (lf 32439284441139) (lf 136903762043081) (lf 3285391)) (node (lf 10330573011789929414664) (lf 66524816023593) (lf 128108608643239) (lf 3522881)) (node (lf 56628540153895) (lf 15638012103) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 900812294652559497) (lf 128657222615126) (lf 900812294652559497) (lf 900812294652559497)) (lf 1360113478899417126) (lf 1089988771796639890) (lf 139104933028053)) (node (lf 7674638247921714299016) (lf 133603213615283) (lf 121510733439179) (lf 3211543)) (node (lf 3959644171) (lf 102816283967642) (lf 62129454243913) (lf 3342675)) (node (lf 127005338427527) (lf 129207314784459) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 16443416725) (lf 16712106200)) (node (lf 46732801122323) (lf 4094074901) (lf 12839352759550854397980) (lf 3162407)) (node (lf 1286173) (lf 35738222010417) (lf 136905372803241) (lf 3342691)) (node (lf 15637749927) (lf 6241755149) (lf 13577312604388730732592) (lf 1245208)))) (node (node (node (node (lf 4764917767) (lf 131953073193006) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 5436416017) (lf 63228563054643)) (node (lf 1140973575) (lf 132504104607919) (lf 999917878962176150) (lf 1949918)) (node (lf 100615582834835) (lf 12282282134) (lf 133606435250403) (lf 3522871)) (node (lf 12886179992) (lf 127008023044231) (lf 130307900137643) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 131953878499386) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 63228026183699) (lf 66528306159701)) (node (lf 95667176464518) (lf 63225475784723) (lf 136903761928345) (lf 3449251)) (node (lf 14563877015) (lf 33539064487963) (lf 131407143526599) (lf 3227973)) (node (lf 56628540137479) (lf 15638143177) (lf 13429734148749316948012) (lf 3375485))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 7852433491) (lf 1135043461982863540)) (node (lf 5570224147) (lf 133603213598867) (lf 122610245066907) (lf 3359007)) (node (lf 50031738707979) (lf 35738222026781) (lf 66528037642313) (lf 3539287)) (node (lf 1035923583082487942) (lf 128657491853515) (lf 1135039063399170220) (lf 1179664))) (node (node (node (lf 7453250302387237781643) (lf 131957099724906) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189333009) (lf 47834326425623) (lf 70926889492541)) (node (lf 954862087250813074) (lf 16443154611) (lf 121510733389981) (lf 3244331)) (node (lf 10537312397) (lf 1441222253865271344) (lf 1117024664621465768) (lf 3539303)) (node (lf 1044931881915957384) (lf 13758980237) (lf 132507192107241) (lf 136349643374616))))) (node (node (node (node (node (lf 141838208024582) (lf 119857237147676) (lf 141838208024582) (lf 141838208024582)) (lf 32438747488267) (lf 15906480269) (lf 132507057856721)) (node (node (lf 95118293049483) (lf 138554572243056) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446957) (lf 122610110882003) (lf 14020102025498824769596)) (node (lf 3691192343) (lf 31339772698647) (lf 995415378645057692) (lf 3457327)) (node (lf 157231907782670) (lf 1745097) (lf 59930565173291) (lf 3391851))) (node (node (node (lf 13355786375) (lf 1490998) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 114912656949392) (lf 134706483716307)) (node (lf 122891) (lf 106114751733905) (lf 66526426882133) (lf 8658034753)) (node (lf 118209782145171) (lf 35737953558553) (lf 57731273482279) (lf 3522875)) (node (lf 1417385) (lf 5973286983) (lf 1071986469458690218) (lf 3506547))) (node (node (node (lf 110512261111943) (lf 126456722931776) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 133605092925651) (lf 13724936101522781667380)) (node (lf 10035389090457605750792) (lf 11289668611578937106450) (lf 1558296054712647754) (lf 3211529)) (node (lf 1946378259) (lf 1414163272302936090) (lf 1071984270166999206) (lf 3440975)) (node (lf 96218610196615) (lf 6107537483) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 131403384971431) (lf 14832804051) (lf 13872528070710125199448)) (node (lf 14161191059) (lf 1482805) (lf 990912328639266970) (lf 3522847)) (node (lf 120407060603019) (lf 68723570860077) (lf 136905372803303) (lf 3539291)) (node (lf 7046766631) (lf 5436448843) (lf 16040943791) (lf 136349106503696)))) (node (node (node (node (lf 9799024774) (lf 131951865233436) (lf 9799024774) (lf 9799024774)) (lf 10994520702001000833034) (lf 183623811153990) (lf 8892402629997261095088)) (node (lf 112711552966797) (lf 106114751783085) (lf 122610110881943) (lf 16980541676)) (node (lf 5838659603) (lf 1396146674501828630) (lf 14967070935) (lf 3277107)) (node (lf 19193315342) (lf 5839069255) (lf 1630362445917274154) (lf 3539307))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 50033618231379) (lf 134156727894226)) (node (lf 3154239495) (lf 7084346957107568115856) (lf 66526426882073) (lf 3195139)) (node (lf 963870385950048390) (lf 35737953542169) (lf 1612345298024710182) (lf 3440961)) (node (lf 1368103) (lf 7047159881) (lf 1941613) (lf 3342709))) (node (node (node (lf 900803498022609030) (lf 136352327729216) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941189349391) (lf 133605092909203) (lf 136905641320629)) (node (lf 11879456909) (lf 100617462112403) (lf 122610379350227) (lf 3375377)) (node (lf 50031738724379) (lf 12550815914) (lf 1071983720075411622) (lf 3162451)) (node (lf 127004935774343) (lf 7181262859) (lf 139104396091597) (lf 3506559))) (node (node (node (lf 13624254603) (lf 1982578) (lf 13624254603) (lf 13624254603)) (lf 1071953480082833550) (lf 14564368533) (lf 136905641238745)) (node (lf 12013756563) (lf 4094107701) (lf 68725718605901) (lf 3260709)) (node (lf 837755303000948874) (lf 68723839311917) (lf 136904835915945) (lf 3514795)) (node (lf 7046897705) (lf 6241787981) (lf 62129722695729) (lf 105563317338136)))) (node (node (node (node (lf 2617368583) (lf 100067235512366) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 1712209) (lf 1990771)) (node (lf 918828892453707914) (lf 97318524493969) (lf 122609976533143) (lf 139104597410012)) (node (lf 5838921751) (lf 100617260679318) (lf 194620672491619) (lf 3424567)) (node (lf 12953297041) (lf 6912794631) (lf 131407546245291) (lf 3285391))) (node (node (node (lf 13745036271623) (lf 1523770) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 63228026216531) (lf 133605831098546)) (node (lf 783705509597364358) (lf 63225610018867) (lf 119311441666201) (lf 3293443)) (node (lf 10330573028832560988180) (lf 66524816023577) (lf 131407277777095) (lf 3547567)) (node (lf 30239724199943) (lf 13490512009) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 1138699) (lf 131955757547606) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 1089990970819895442) (lf 139104933028021)) (node (lf 1812111379) (lf 102816619585683) (lf 121510733439131) (lf 3490073)) (node (lf 6107127819) (lf 102816283967642) (lf 62129454243881) (lf 3424599)) (node (lf 127005875298439) (lf 120410282221707) (lf 1135039063399415980) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 26941189365777) (lf 1761367) (lf 136905574121688)) (node (lf 10182981059645553156114) (lf 7852236853) (lf 139103053766869) (lf 3211559)) (node (lf 10478164998020038606868) (lf 11806492703664571351088) (lf 132506789159081) (lf 3408231)) (node (lf 11879653513) (lf 14027432139) (lf 13577380161132188794928) (lf 126454038577176)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 7583965201) (lf 1666395641519816786)) (node (lf 3154255887) (lf 132503030849681) (lf 972895731106496662) (lf 8658067577)) (node (lf 118207768879251) (lf 100617260679318) (lf 15705358563) (lf 3359035)) (node (lf 12886179984) (lf 126458200129735) (lf 131407411962059) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 136351925076026) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 12470404365078758055954) (lf 66528306159669)) (node (lf 95667109314694) (lf 32439284424723) (lf 1117012018962530504) (lf 3482023)) (node (lf 119307280507017) (lf 33539064422427) (lf 131407143526567) (lf 3293509)) (node (lf 10846928735012546469894) (lf 14564270217) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 97318524510351) (lf 6241853525) (lf 1117027414004367540)) (node (lf 3422773267) (lf 837769598330101906) (lf 122610245001371) (lf 3408159)) (node (lf 85232590957988797898440714) (lf 68723839311931) (lf 66528037642281) (lf 3359067)) (node (lf 1035927981128999046) (lf 119860459298954) (lf 16175194347) (lf 126453501706256))) (node (node (node (lf 15944059559947) (lf 136355146301546) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688745) (lf 1540279456911474758) (lf 68727329366109)) (node (lf 954862087519248530) (lf 134152566751380) (lf 139103053766813) (lf 3309867)) (node (lf 14832345237) (lf 1581232) (lf 1080992019110232232) (lf 3178857)) (node (lf 1400875) (lf 14832771277) (lf 132507192107217) (lf 138548666662936))))) (node (node (node (node (node (lf 1138823) (lf 1277980) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 8707854109071898132620) (lf 132507057856689)) (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 119311441748167) (lf 14020102025498287898684)) (node (lf 5838675991) (lf 30239992635415) (lf 1135028616763703452) (lf 3506479)) (node (lf 157231907782670) (lf 1745101) (lf 58830516477995) (lf 3441003))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 837765199746654346) (lf 131955422757008) (lf 134706483716275)) (node (lf 3154239499) (lf 132504104607913) (lf 48934106603545) (lf 8657969217)) (node (lf 118209782145159) (lf 66524816023607) (lf 1612345848116297798) (lf 3350935)) (node (lf 1482921) (lf 7047028807) (lf 1071986469458493610) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 128655746220096) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907596) (lf 133605361361107) (lf 13724936103172250435636)) (node (lf 10035389090457605734408) (lf 11289920813158069854226) (lf 1558296054712647706) (lf 3293449)) (node (lf 1946378251) (lf 1414162721943142426) (lf 8781695141208057757862) (lf 3457359)) (node (lf 127005338443943) (lf 7181279307) (lf 139104127639757) (lf 3408255))) (node (node (node (lf 80396297311661228071944203) (lf 1884262) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 792729753094504590) (lf 16443416787) (lf 13872528070710125199416)) (node (lf 10403111059) (lf 3825639475) (lf 999919527894007962) (lf 3178789)) (node (lf 120409073885339) (lf 68723570860061) (lf 132506789404873) (lf 3244381)) (node (lf 3825606697) (lf 6241755211) (lf 16040911023) (lf 138548129792016)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 10994736874783114616842) (lf 183623811153934) (lf 1085498367919390896)) (node (lf 774704907479523466) (lf 97318524526737) (lf 119311441649815) (lf 16980541660)) (node (lf 47832446984211) (lf 1396146674501730326) (lf 14967062742) (lf 3309875)) (node (lf 157231907782670) (lf 6912811079) (lf 1630361895557480490) (lf 3178861))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 63227757764691) (lf 134156727894194)) (node (lf 385039) (lf 8855234388183685070992) (lf 136903762043093) (lf 3227907)) (node (lf 1253401) (lf 66524816023605) (lf 131407277777123) (lf 3473729)) (node (lf 30239724216359) (lf 14027399367) (lf 68727060930667) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 138551351017536) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189316623) (lf 133605361344659) (lf 139104664576213)) (node (lf 11879456905) (lf 133602945179827) (lf 122610379350219) (lf 3490065)) (node (lf 3959644179) (lf 12550815898) (lf 1908841) (lf 3277139)) (node (lf 100617059360903) (lf 58829979607051) (lf 139104396091565) (lf 3539327))) (node (node (node (lf 10403045515) (lf 2031736) (lf 10403045515) (lf 10403045515)) (lf 1071952929991475342) (lf 16443482325) (lf 136905574121688)) (node (lf 14161240211) (lf 3825639445) (lf 68725718605853) (lf 3309861)) (node (lf 981870491076804746) (lf 68723839311901) (lf 128108608430249) (lf 3162467)) (node (lf 11879653543) (lf 7315529805) (lf 13577380161132188991568) (lf 117657945423896)))) (node (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 7583965261) (lf 64329148555315)) (node (lf 1171471) (lf 132503030849705) (lf 999917878962176198) (lf 3129472)) (node (lf 47832446984199) (lf 12282380454) (lf 194621209362531) (lf 3473719)) (node (lf 12953264273) (lf 127008023060679) (lf 130307900334283) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 7315267629) (lf 50033618214931) (lf 2007157)) (node (lf 79174434898054) (lf 32439150206995) (lf 136903762043033) (lf 3326211)) (node (lf 10330573028832560988168) (lf 1531963) (lf 131407277777063) (lf 3178821)) (node (lf 56628540203047) (lf 14564335817) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 1812045835) (lf 138552827412566) (lf 1812045835) (lf 1812045835)) (lf 1360113478899384334) (lf 5973385299) (lf 136905641074869)) (node (lf 1812127763) (lf 133603213631667) (lf 121510733373595) (lf 3244315)) (node (lf 6107389979) (lf 35738222026805) (lf 66527500755017) (lf 3473751)) (node (lf 819750800968704134) (lf 129206375243915) (lf 1080994218401956012) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 136354877866086) (lf 13624369291) (lf 13624369291)) (lf 62125695688749) (lf 48934106587159) (lf 16712007896)) (node (lf 86321931657363) (lf 93091568025198314593337364) (lf 121510733455517) (lf 3309863)) (node (lf 10537361557) (lf 1441222253865304120) (lf 136904835670185) (lf 3424615)) (node (lf 15637815465) (lf 14832738507) (lf 13577380161131920359472) (lf 128653061865496)))) (node (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 132505178579089) (lf 1666395641519816754)) (node (lf 139279) (lf 106114751766673) (lf 999917878962077846) (lf 8658067569)) (node (lf 100615582834823) (lf 35737953558581) (lf 16242229475) (lf 3391803)) (node (lf 12886147216) (lf 117661167575174) (lf 131407411962027) (lf 3391859))) (node (node (node (lf 92918464454791) (lf 138550948364346) (lf 92918464454791) (lf 92918464454791)) (lf 15906218155) (lf 12470512451469814947858) (lf 68727329415221)) (node (lf 1187857) (lf 63225878470707) (lf 977398781112287384) (lf 3514795)) (node (lf 14563877013) (lf 32439015923739) (lf 127008828350631) (lf 3342661)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 13429788193594314162220) (lf 3416479))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 131403519221931) (lf 7852466261) (lf 1135041812513849524)) (node (lf 5570256915) (lf 1089973376620331187) (lf 999920078253867210) (lf 3440927)) (node (lf 102814874558611) (lf 33539064504349) (lf 13282160193960348811304) (lf 3391835)) (node (lf 1384489) (lf 128656552321162) (lf 16175194343) (lf 128652524994576))) (node (node (node (lf 24740957921293) (lf 138554169589866) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622097) (lf 1540279456911474710) (lf 68726792364093)) (node (lf 1237015) (lf 1499191) (lf 139103053717661) (lf 3359023)) (node (lf 14832345229) (lf 696397) (lf 1117020816129196200) (lf 3211625)) (node (lf 32438747504683) (lf 15906513101) (lf 132507192107185) (lf 100066027552796))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 5436399631) (lf 1085498367919587536)) (node (lf 112710479126669) (lf 62126769446953) (lf 119311441748119) (lf 139104664527069)) (node (lf 47832447000599) (lf 11437233557518980268054) (lf 1135028616763637916) (lf 3522863)) (node (lf 19193348118) (lf 14228750536) (lf 1630362445917470794) (lf 3457387))) (node (node (node (lf 11208351879) (lf 128655075131446) (lf 11208351879) (lf 11208351879)) (lf 1053937981860438154) (lf 131955422724240) (lf 134706483585203)) (node (lf 3154239495) (lf 132503030800529) (lf 66526426882121) (lf 3162371)) (node (lf 819738705199775878) (lf 66524279136297) (lf 1612345848116297766) (lf 3375425)) (node (lf 1482925) (lf 7047094345) (lf 1062978719843958954) (lf 3277173))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 133605361377491) (lf 139104933028083)) (node (lf 9731956877) (lf 11289920815357093109778) (lf 1558296054712582170) (lf 3457291)) (node (lf 3959660571) (lf 102816351084699) (lf 1044962122311188646) (lf 3490127)) (node (lf 100616656707719) (lf 7181393995) (lf 139104127639725) (lf 3441023))) (node (node (node (lf 10403029131) (lf 1917034) (lf 10403029131) (lf 10403029131)) (lf 1071953480082866342) (lf 14832836821) (lf 13872528070710125068344)) (node (lf 12013723795) (lf 4094074931) (lf 1810525) (lf 3195173)) (node (lf 120409073868947) (lf 35738221977629) (lf 132506789404841) (lf 3342685)) (node (lf 3288670217) (lf 7315497035) (lf 1080995317913796782) (lf 100065759117336)))) (node (node (node (node (lf 1006706695) (lf 136349911810076) (lf 1006706695) (lf 1006706695)) (lf 10994736881380184383498) (lf 183623811121166) (lf 1085498367650955440)) (node (lf 918820095555379338) (lf 132503030849709) (lf 122609976631495) (lf 16980476124)) (node (lf 3691175943) (lf 1396146124410372118) (lf 1859683) (lf 3391797)) (node (lf 10537345169) (lf 6912925767) (lf 131407546245347) (lf 3244397))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 63228026200147) (lf 134156727763122)) (node (lf 96216999387275) (lf 1466419) (lf 119311441764505) (lf 3260675)) (node (lf 48932092846103) (lf 35737953443865) (lf 128108608643271) (lf 3506497)) (node (lf 56628003282983) (lf 14564270279) (lf 62129722712109) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 1753174) (lf 900812294652502150) (lf 900812294652502150)) (lf 11142049619144025096206) (lf 981902380739747986) (lf 139104664576181)) (node (lf 14026940553) (lf 102816485367955) (lf 122610379350171) (lf 3277077)) (node (lf 6107127827) (lf 12550750362) (lf 66528037642343) (lf 3293523)) (node (lf 127005875364007) (lf 12175328519691929477130) (lf 132507057627309) (lf 95667175669776))) (node (node (node (lf 11476787339) (lf 2064508) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 14832803989) (lf 16712106216)) (node (lf 14161436819) (lf 7852204085) (lf 68725718556701) (lf 3326245)) (node (lf 981886983751221386) (lf 1581121) (lf 136905372803273) (lf 3309923)) (node (lf 11342766217) (lf 7315628109) (lf 13577380161132188991536) (lf 119856968712216)))) (node (node (node (node (lf 2617434119) (lf 1425454) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 7583965257) (lf 64329148424243)) (node (lf 1140973575) (lf 106114751783057) (lf 8191327264458147414166) (lf 1958111)) (node (lf 84023517546404981246148614) (lf 12282380438) (lf 194621209395299) (lf 3506487)) (node (lf 10470228112) (lf 118210990497927) (lf 130307900334251) (lf 3457393))) (node (node (node (lf 9740205152083120300038) (lf 128655343566906) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315365933) (lf 63227757748243) (lf 68727597867123)) (node (lf 95667176464522) (lf 63225878454323) (lf 136903762026649) (lf 3350935)) (node (lf 10268893333) (lf 33539064487979) (lf 128108608413863) (lf 3195205)) (node (lf 56628003266567) (lf 15638077641) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 5033271307) (lf 1785946) (lf 5033271307) (lf 5033271307)) (lf 1360112928808026126) (lf 6241820755) (lf 139104664330421)) (node (lf 3422740499) (lf 133602945163411) (lf 122610245066955) (lf 3391773)) (node (lf 50031738707987) (lf 35738222026797) (lf 66527500754985) (lf 3490135)) (node (lf 1035927981531660455) (lf 129207314768011) (lf 1135037413930401964) (lf 119856431841296))) (node (node (node (lf 13624500363) (lf 138553901154406) (lf 13624500363) (lf 13624500363)) (lf 35737416622121) (lf 48934106488855) (lf 2072701)) (node (lf 117108525703317) (lf 12148170901) (lf 139103053766861) (lf 3162411)) (node (lf 14832345243) (lf 1441222253865304112) (lf 1117024664621465800) (lf 3457383)) (node (lf 15637749897) (lf 15906480331) (lf 111225898279994892218925104) (lf 131951596797976)))) (node (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 129205167055019) (lf 132505178546321) (lf 1666395641519685682)) (node (lf 3154255887) (lf 132504104607917) (lf 999917328870719638) (lf 8658067521)) (node (lf 118207768879239) (lf 66524279136309) (lf 16242262243) (lf 3473723)) (node (lf 434221) (lf 126457260597382) (lf 131407411765419) (lf 3424627))) (node (node (node (lf 92919001325703) (lf 119859653066816) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 12470512453668838203410) (lf 66528305913909)) (node (lf 10035244958226898321416) (lf 63225610002451) (lf 1117012018828214424) (lf 3547567)) (node (lf 972861642219094152) (lf 1414163272303001642) (lf 131407143297191) (lf 3244363)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 139104396091627) (lf 3539325))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 131403519221927) (lf 7852499029) (lf 1135043461982617780)) (node (lf 5570453523) (lf 1089971177462849682) (lf 999920078253867162) (lf 3473695)) (node (lf 120407060603027) (lf 68723570860085) (lf 13282196222757367775272) (lf 3473755)) (node (lf 3288670247) (lf 128657491845258) (lf 16175194287) (lf 131951059927056))) (node (node (node (lf 9887797121271134789642) (lf 133057014022256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62126769446959) (lf 1540279456911376406) (lf 14020102025498824900700)) (node (lf 1677910035) (lf 31339772796967) (lf 139103053652125) (lf 3408175)) (node (lf 990878240020267148) (lf 178126521466952) (lf 1117024664621220008) (lf 3309929)) (node (lf 58827026571307) (lf 14027432077) (lf 132507192074417) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205a443c4470929 0x2052444c7d90502 0x1f5240ac2810512 0x1f3e40a87cf04fe) (w 0x94a40ac3b5070d 0x1f0c36c488b8136 0x1c02447c727111b 0x224e3ba88918f66)) (q (w 0x2256432854f10d9 0xdda44bc7c30e4d 0x5540c34899911e 0x227603780b29137) (w 0x1cc244fc0e50699 0x1af439747318d7e 0xd32397c6e106f2 0x1ecc3d848a18282))) (q (q (w 0x20ca451c72b0f63 0x14642a048a582aa 0x22a62598386914f 0x198a455c7c30df9) (w 0x1f2c34a48ad8a9e 0x1b84458c6bd115f 0x1a5245ac18b1167 0x1ebc45bc6c10f82)) (q (w 0x1c6e3e1871a9173 0x68439d87690dd9 0x22e433348bb86fe 0x22fe35d8776917b) (w 0x22e445648c18a56 0x23163d786649187 0xd2a44bc8970df9 0x22e433248c7843e)))) (q (q (q (w 0x232e0f8857e9193 0x2052466c44709b9 0x1f0c3ca48cf87e6 0x1f0634a85f50f82) (w 0x1fd2468c405070d 0x1afc37148d3831e 0x55446ac1890dc7 0x1b3246bc6950f9a)) (q (w 0x87c13646cd8ed6 0x236e0da825091b3 0x94c0a081fb069d 0x1bf446fc18911bb) (w 0xc62360c6c10db2 0x1bf608e86d9839a 0xd3a470c8ab0f29 0xb541a548e38282))) (q (q (w 0x239e13f837891cb 0x23a638187990dbd 0xc6a475c0fd062d 0x1272476c52b0356) (w 0x5540c448ef823e 0x23ce102825291e3 0x1c2247ac2d90015 0xb1437287098f6a)) (q (w 0xc9418448f78342 0x23ee1ad837291f3 0x23f61d683b50939 0x23fe017839503b1) (w 0x240613480710b49 0x240e10a828f0b86 0x241634c853f0939 0x622483c8e90311))))) (q (q (q (q (w 0x1c0c35d86df1142 0x242e081818a9213 0x2102486c23d0d15 0x16fc303490f8322) (w 0x1aec38182549223 0x24560c589138dbe 0xdfc3b287ad0e71 0x12d433a476589e2)) (q (w 0x24662ed8698922f 0x62a48dc5bf0b41 0x19b248ec377111e 0x1e643a2491f8ade) (w 0x248e19e830e9243 0x1c143a3c76b0e8d 0x1ae635c8712924b 0x249e3dd87bd0e51))) (q (q (w 0x57e0af81630015 0x1c823adc7c30eb5 0x1ef438e49298d7a 0x1d82496c6db1257) (w 0x1a7c43749299252 0x24c60af8830925f 0x24ce0ae81610015 0x1d6c3dc49319262)) (q (w 0x1f1e3e386948eb7 0x1c0a454c4af1151 0x1f0c38849358d76 0xd023e1c7270e23) (w 0x1af438b4937855e 0x24ee370830d1273 0x1b743a9c7b30ea5 0x1b7249fc47f127b)))) (q (q (q (w 0x1afc3cd49418d72 0x24e418749438bea 0x22dc39349398dc2 0x1f224a3c377128b) (w 0x252634a87030f32 0x1afc383494b84aa 0x253e3a98742929b 0xc6a4a8c21304d1)) (q (w 0x13dc1c34953839e 0x255e3de87ba92ab 0x19c235ec6bd0dc1 0x7c40d44959896a) (w 0x2104192886c92b7 0xa440d4495d9046 0x258614581a892bf 0x1bac16386b10e15))) (q (q (w 0x258e39a837e8d63 0x1ade0d086b70ddd 0x19c2377c06d04d9 0x8e41a549658c8e) (w 0x192c4ad496786f6 0xd324adc6710cea 0x1cc1a54969855e 0x2a4b6c34d12d7)) (q (w 0x25c640b896f843a 0x16924b9c21f04cd 0xa641bd4975843e 0x25e6323862c92ef) (w 0x1d724bdc5190b45 0x1a6c425497d8f7a 0x179434c497f8d3e 0x260e323866c9303)))))) (q (q (q (q (q (w 0x21b24c2c9210dbd 0x1a8443649878d36 0x262e2e5860c9313 0x263642086a310d9) (w 0x263e0e285670a91 0x62a389c8910e25 0x1c0e38186bb0dbe 0x1d0a448c93f0315)) (q (w 0x17942a449918f66 0x73c1364993839e 0xd6c1ac8810932b 0x26661b68946932f) (w 0x266e41a8359100d 0x14a24cec21d04d9 0x1cbc0c5499f8a9e 0x874377834e8e5f))) (q (q (w 0x144443346ef8d2e 0x268e17b80fa9343 0x2696402814910ad 0x183430483b70af9) (w 0x704148826a934f 0x26ae3b587ca9353 0x262443446e18dc2 0x26be164834a935b)) (q (w 0x26c608c82d3062d 0x26ce1da83b90c1d 0x215a4dac6bb0f2d 0x26de402886f09da) (w 0x26e61b282050685 0x17ba4ddc27d06f1 0x1ecc3cf49bd91c2 0x27060b28196937f)))) (q (q (q (w 0x18244e1c3fd0bad 0x6d442c49c58c1e 0x1ed435349c79042 0x68400186e51393) (w 0x27360ff82071397 0x95a4e7c7bd0f39 0x1ef43b949d1840a 0x1af40c147738f3a)) (q (w 0x21120c1c2570e0a 0xdda4e9c87b064a 0xc4a44bc253112e 0x1a9c00149d5855e) (w 0x18dc30f46a78d52 0x275e11c82288d53 0x1fe24ecc7bd0dfd 0xdea4edc323064a))) (q (q (w 0x1afc39149dd854a 0x1c8e31b86828d7f 0x1ee24efc1b50a55 0x1aec38a49e18e36) (w 0x1cc03a85a88e2b 0x1bc03885a893c7 0x279e192837893cb 0x1cb24f4c5bf0b45)) (q (w 0x11b428146bb8d76 0x1aee35d879693d7 0x25524f6c6350d19 0x27be26e895589e6) (w 0x13924dec9bd04a5 0xc2a4f8c1670892 0xbe434647c38f86 0x1e764ec879c93e7))))) (q (q (q (q (w 0x1e1a4fac09b0fb1 0x163438f89f78f32 0x1c5638a877693f3 0x162a3bbc2bd0681) (w 0x1ef43c149fb840a 0x27fe232845093fb 0x1e12500c29304d5 0x186c2c3879f0f66)) (q (w 0x280e35f833e8f3f 0x94a502c5650c0d 0x27643c148e191c2 0x27660da83088f07) (w 0x1d2a503c46d0d1d 0x9f43ef474b8f6a 0x2066123827f1032 0x212a504c5ad0d09))) (q (q (w 0x111c2724a0b8652 0x283e2d685f2941b 0x20023d9c7b30ee9 0xbc24f4a1186ca) (w 0x119c1c34a138056 0x285e1d78498942b 0x15f250cc3f509bd 0x286e303860d03ea)) (q (w 0x287623483bb070d 0xe1a389c71304a1 0x14444224a1f875e 0x153433a4a219086) (w 0x28964fb858a9447 0x1c1a513c93504a5 0x272439a47079286 0x146a4a1c37f0006)))) (q (q (q (w 0x272a4e4c5e50bc6 0x18b2514c2b10576 0xb5418d4a2b8a1e 0x28be2a6866e945b) (w 0x1a22518c2d506a5 0x1c4c1874a3388d2 0x12602483868e27 0x141a51ac3af0739)) (q (w 0x1262282c505070a 0x22a44774507888e 0x28e6236862a946f 0x28ee2ba84b10cd9) (w 0x1f4250bca17093d 0x682409c8130136 0x17844bd46b18d62 0x48c092800a92f7))) (q (q (w 0x286650c84e4947b 0x18ca51fc105030d 0xb2c18b4a4185aa 0x29163de86da9487) (w 0x291e1a0892d0311 0x1f12524c6371179 0x1a542618a4b92fa 0xf0c1e48942949b)) (q (w 0xedc1d685488787 0x294628c862a949f 0x28fc529c92d0685 0x1d41ee4a55828e) (w 0x62a52bc4df09ba 0xdd252cc30b1282 0x196a52dc69f06da 0x175a52ec2f90c4e))))))) (q (q (q (q (q (q (w 0xcf43104a5f8802 0xa94304433d8b1a 0x298e2d6858694c3 0x1d72532c5630c1d) (w 0x131c44d875d948a 0x10ac4a14a4582aa 0x1f2434a442b886a 0x183a3e4c799086b)) (q (w 0x5242634a678a9a 0x90452f4a69878e 0x1d7a52fc60f0c0e 0xd2a3c3c7870f32) (w 0x51c0c34a6b85f2 0x1a54370818894db 0x1e8a537c0ad0dc3 0x29c63b0861b0ed6))) (q (q (w 0x61a539c2d50c59 0x27445a4a759166 0x11f449e818a94ef 0x24fe49f818694f3) (w 0x150a518c2231461 0x76253dc1c90ace 0x1f1434a4a7d83da 0x1eec540c7bd14ff)) (q (w 0x29d2542c6811507 0x26ac3ab4a8782aa 0xe3c4d5c47f0d2a 0x2a2e1cf849a9513) (w 0x1f12546c1c70631 0x19fa3ddc7bb0f7a 0x1cf41bf47c59506 0x22c645887608e7b)))) (q (q (q (w 0x19b2493c9270d09 0x44c45a4a8f8c06 0x1d5e3b587569523 0x1a12549c1131355) (w 0x23d23ddc6950f76 0x1afc3e64a958446 0x1c6254bc695068a 0xc2c3e687198e66)) (q (w 0xb424c47338d2a 0x1c641874a99892a 0x2a641cf84949537 0x1e5e3e48796953b) (w 0xac0ec4a9f8bda 0x2a8e18a83171543 0xc5418b81a51541 0x2a9608981869543))) (q (q (w 0x1f2e3e5869d0d29 0x1cd2553c8b90cd1 0x1cd61bf876d0f6a 0xc5a554c54f0a49) (w 0x15ac33a4aab81d2 0x192c166862c955b 0x2ac62f08698955f 0xc2a39cc73906fd)) (q (w 0xbc1ce4ab38226 0x152a55ac5410a86 0x1c72465c5411196 0x2a061a1871d9502) (w 0x1a2255bc5630cd9 0x5541a24ab98c8e 0x2af60f8857a9577 0xb343174abf8cea))))) (q (q (q (q (w 0x5542634ac18c96 0x1cee39d837e9587 0x18aa562c3d109b9 0xbe432f4ac78a1e) (w 0x1832564c62b0c66 0x78c2b04acb883a 0x6220f1c5250a56 0x2b363a287990dbe)) (q (w 0x1d82567c09d081e 0x5a427247618ed6 0x1d163e4874495a3 0xd023e4c5db1435) (w 0x13cc344471d8e3a 0x168403b83da95a7 0x26443ba4ad58b46 0xe2407e849a8eeb))) (q (q (w 0x1a5452584c49323 0x182256bc14b1497 0xe3c2054ad98a9a 0x2b762b1860695b7) (w 0xde256fc09d0311 0xac18a4ae18646 0x3844d14ae3862e 0x28362858a0c9347)) (q (w 0x2a32456c6a11159 0x177c4814a8d823a 0x266634f89989207 0xa359c6b30005) (w 0x1aac00146b58d6a 0x1ab635680028d57 0x192001c6af0005 0x1b940d040658d8e)))) (q (q (q (w 0x1b1e37381a08d5f 0x682372c6e90341 0x1bb40d046e78dd6 0xbd638782f48343) (w 0x1a521bfc73706fd 0x1ef436b46958f9a 0xbd63de82f48daf 0x1b4a032c79900c9)) (q (w 0x1ed43b646d38ed6 0x1bae3da86f08dd3 0x1aaa376c7b50ded 0x1edc36346ab8f6e) (w 0xdfe3db837e8d8f 0x1b92356c7ad0d59 0x1eb439c46e58f5a 0xe3c980028de3))) (q (q (w 0x1b12373c7930dcd 0x1da43a746c58ed2 0x1ace3b486b28def 0x1ad2387c7690e75) (w 0x119452e46b58e4a 0x1cde34f88fa8e4b 0x1ce625384a30e1d 0x132424081810821)) (q (w 0x10d44be87531242 0x2b6a39dca7f0f8e 0x1d3e21a8921078e 0x19923b4c92b0681) (w 0x17bc340876b86e2 0x22dc4da89570f5e 0xe7a3b6c43514fe 0x40c39947938052)))))) (q (q (q (q (q (w 0x5541e384c88f33 0x1ed61ac83748f5b 0x18b23dbc3c71499 0x18323dec44f01de) (w 0x27452c47cd8802 0x15542ab88ba91f7 0x29760398226949b 0xd3256dc07302d9)) (q (w 0x22842624ae581da 0x2ba653f897d15cf 0x622575c7970be5 0x1acc3864aed8eba) (w 0x2bc60a3834095df 0x62a579c38f08f5 0x1ce40d04af5813a 0x1da63b486da95ef))) (q (q (w 0x28e257cc1491549 0x11943194a3988c6 0x44c47d4afb8c5a 0x2bf6566841091f7) (w 0x175a57fc5dd0d31 0x2c06303860f0482 0x1ad2581c75d0991 0x2c160c581110216)) (q (w 0x29a2583c649156d 0x10a45634b0989da 0x2c2e4a28378958f 0x113a586c8b114d1) (w 0x197c3174b0f81d2 0x2c4e0818a869623 0x18ba58ac6b50ea1 0xcc447b4b178852)))) (q (q (q (w 0x2b36566840c9633 0xca445e4b1b813a 0x27420d8acc963b 0x28ae1578a2a963f) (w 0xc5a590c56314bd 0x2745484b23855e 0x2bae2d68aea9523 0xc52592c3f70d1d)) (q (w 0x10a426f4b2783da 0xb541a64b298282 0x10e621c83c29657 0xdd2596c10314e9) (w 0xabc30f4b2f928a 0x2cce07e8a749663 0x16a459ac23d0bb1 0x2ce607e849c966f))) (q (q (w 0x23aa59dc0270015 0x18d430d4b3d855e 0x2d0635a8780967f 0x1d525a1c09d0dc1) (w 0x144423d858713ee 0x2d1621983c7071e 0x2b7a5a3c1411685 0x16d445d4b49828e)) (q (w 0x41445a45b58b6e 0x2d36328868c9697 0x18225a7c6510d11 0xd6c4a34b518b86) (w 0x52427684c496a7 0x2aae0778aaa96ab 0x130a5abc14112d1 0xfd42d04a7194e2))))) (q (q (q (q (w 0x13f427f838696b3 0x2d7635b879096b7 0x19fa519c4671465 0x3a42294b5f8b5a) (w 0x16e25b0c49d092a 0x15942a04b638f1e 0xd325b2c3950bba 0xe542a04b6785f2)) (q (w 0xec41d6860696d3 0x18341db860896d7 0x23be1cc88ee96db 0x1682453c5e1114d) (w 0x2dc62f08b6f8a32 0x2dce33482ef0c85 0x2dd632684430c55 0x18b25b9cb730cc5))) (q (q (w 0xf942054b778c9e 0xfdc1ee440b87d6 0x2dee18082c296f3 0x2df62e083d10b41) (w 0x161a488c5db1221 0x1e021f2c3ef07ca 0xe5424a4b7f8d6e 0x2e0e28586989703)) (q (w 0x2d7a5c2c39512a9 0x58c5064b5f8c6e 0x5a41eb84e2970f 0x2e2e4d1813e9713) (w 0x18b25c6c3c10819 0xec42a14b8f8c6a 0x189c1a64b918a96 0x2a8432f4b938d1a)))) (q (q (q (w 0x2e560b2834c9543 0x14645b783f515a9 0x2e66312868a972f 0xe1a5cdc3990939) (w 0x2dac24a4b9d872e 0xed41dc8910973f 0x2e8e157830a9743 0x176c2df8ba1173d)) (q (w 0x193c168862c973f 0x2e9e311868a974b 0x88c5d4c161069d 0x2e9e5d38ad49757) (w 0x2eb627080ed08a1 0x137c3178141126d 0x2ebe214847a926f 0x2972572c0ef15c9))) (q (q (w 0xd3a5d8c34d0472 0xeb45b04bb38432 0x10a430f4bb58706 0x1b6c4be8b54976f) (w 0x2eee07e88b49773 0x13825dec5cb0d1d 0x240768bbf87ba 0xc525e0ca5708a2)) (q (w 0x143c5c74bc385aa 0x2f164f688bc971f 0x2f1e27c84f5070d 0x16842d484011669) (w 0x1b9437c820c966b 0x150401781d48df3 0x17745904bc98a86 0x10dc08584809643)))))))) (q (q (q (q (q (q (q (w 0x2f362b783869797 0x2f3e25884ad070d 0x2ad25b4c56916d1 0xe1a55ac541075e) (w 0x19d25e8c4b9096e 0xfec40a4bd38ac6 0x15bc33a481588ce 0x2eb65d684dc97ab)) (q (w 0xe1a5ebc5c70d1d 0xd6c1ba4bd98b8a 0x127429b831897b7 0x2f7e1ad837697bb) (w 0x1a325f0c6530cdd 0x3ac16f4be38ca6 0x14725f2c34b069e 0x1bb41054be78bc2))) (q (q (w 0x26fc30d4be98d5e 0xb4c18d4beb8f8e 0x119429b849a97db 0x48433a86710632) (w 0x2fc6214849a97df 0x29d25f9c2c90699 0x15c433a4bf58282 0x2fe632981a897ef)) (q (w 0x10e2155c2390555 0xb451a4439885e 0x2ff6244854097f7 0x19c25ffc43315e5) (w 0x8641a54c018c96 0x301622686329807 0x1a2a603c9551571 0x40c0c34c098b56)))) (q (q (q (w 0x10041fb84dc9817 0x303e27b8ab8981b 0x2f3a39ac7350a29 0x3046223850b181a) (w 0x18ba609c3fb070d 0x303a60ac64b05a2 0xdd2607cbcf1822 0x191c3454c1186d2)) (q (w 0x30662e6868a982f 0x306e1c385cb1571 0x18aa60ec44512aa 0x143c2d347bd8f7a) (w 0x308616a8aa2983f 0x308e28c85e116d1 0x15ea612c005024d 0x17041c34c2783ea))) (q (q (w 0x30ae0a081889853 0x19c2616c6550ce1 0x158c0ec4c2f8ca2 0x19441c34c318ae2) (w 0x30d62e3868a9867 0x170c61bc2a10c19 0x2d365a683869873 0x2d3e4aa8b4f070d)) (q (w 0x127a61dc7250d21 0xe0c2814c3d8852 0xa0c14386b6987f 0x155c0d885269883) (w 0x310e089818a8363 0x17ba622c2e511ed 0x19bc1bd854d04de 0x1c3c3d48640988f))))) (q (q (q (q (w 0x312e1fa8a149893 0x313622581230931 0x110c627c6490c55 0x2e84519838698a3) (w 0xe1425d4c538b7e 0x44c44d44bb8702 0x315e2b38a6098ab 0x63262cc2d906a5)) (q (w 0x1c2c1614c5b8eba 0x1c3e38787a898bb 0x16323d4c2af0c59 0xee44654c5f8412) (w 0x1d5c3d14c618a82 0x319631a861e98c7 0x1752633c56b0cdd 0x10cc23e4c69870a))) (q (q (w 0x31b6219847a98d7 0x29e2637c8f50699 0xd0a53cc1050866 0x1a1c33649299252) (w 0x31ce329867098e3 0x19b2522c1031489 0x2c7a63ac689102a 0xe3c5674c778292)) (q (w 0x31ee0818a5898f3 0x1e2263ec64f0d15 0x2bb45844c7f8e8e 0x29a2641c1491903) (w 0x1a22534c14915da 0x24845c64aed8cd6 0x3216120868a971b 0x1972643c26f06f5)))) (q (q (q (w 0x322e3378c8988d2 0x232a646c14b0989 0x257433248cb8a32 0xac074800a991f) (w 0x1abc376820e81d3 0x324e10e834e9923 0x20aa64ac1fb04a5 0x87c1a94c978666)) (q (w 0x326e28c85a89933 0x16d264ec29704d5 0x2f7a2acc5590ab6 0x1aec507455b924e) (w 0x5340a886b48d77 0x30461968c10924f 0xda41ba82ef0d05 0x9c413b86ae993f))) (q (q (w 0x53c0a986b29943 0xd5419583749947 0x262e20e898a994b 0x329e13882770341) (w 0x18aa654c165069d 0x9aa655c46908c2 0x87c1a74cad8162 0x32c628c8caa995f)) (q (w 0x23da659c28f04d1 0x275c1364cb581be 0x41444849d784d6 0x32de0e285429123) (w 0xd2a587c461161d 0xfdc1ed4cb985a2 0x2dca65dc5a90b46 0xb641a6470f8e1e)))))) (q (q (q (q (q (w 0x32f6120868e96e7 0x2cda65fc1f103b5 0xe1a59bcb6f0a32 0x192c3164b6f8772) (w 0x2b1c5314cc185a2 0x330e0e28266958f 0x33161a780eb0695 0x1fc2663c1490311)) (q (w 0xc8c4ae8cc9896a 0x33364aa84de9997 0x149a667c1ab04a9 0x3942724cd18f66) (w 0x1dce3b9861a99a7 0x333a339c6350ce5 0xbe416f4ccf929a 0x1254074849c99ab))) (q (q (w 0x1c5638a852a99af 0x33660d1828f134d 0x2382383c70704a9 0x21ba470ca0f040a) (w 0x8f42eb4cdb94c6 0x33761f984228baf 0x304a66fc0e70015 0x304e27284e108c6)) (q (w 0x18cc31582f905b5 0x338e2d9868099c3 0x127c24c83af073d 0x18ca673c44919cb) (w 0xbe43194ce9888e 0x272a675c4470c56 0xb6c3194ced845e 0x2f7a677c44719d6)))) (q (q (q (w 0x1a6235dc2890d76 0x73c18c4cf18bbe 0x33d611e860899e7 0x15042a581f103a9) (w 0x33e6102886699ef 0x21a2665cccb1045 0x33e44194cfb912a 0x33fe20085d899fb)) (q (w 0xe1a680c57b0cdd 0xb8418b4d03872a 0x341618c81d9034a 0x272a683c8ad10d9) (w 0x140a0d7c1b7035e 0x1a343458d098802 0x3436288861a9a17 0x942687c2bd0c3d))) (q (q (w 0xaf41844d11929a 0x345617c868a9a27 0xdea570c27f15c1 0xec424e4d17853e) (w 0x27c12a4d198772 0x347620085a69a37 0x1a2a68fc3d109c2 0xd3c1a685930e4a)) (q (w 0x9c014854a9a43 0x349613f88969a47 0x18aa693c27d17bd 0xb42a54d298c8e) (w 0x114423184e09a57 0x18543404d2d95a2 0x80c4e546158b12 0x6d44324d2f83fa))))) (q (q (q (q (w 0x34ce317886a9a63 0x299a69ac5630a85 0xd7c19f4a678826 0x1744347435f8562) (w 0x30a64d98c289a6f 0x34e603d807d1395 0x181a69dc5110c39 0x2dbc3374d3d8ade)) (q (w 0x35062e2868a9a7f 0x34fa6a1c4cb0d19 0x19c465586471a82 0xfdc2d44d418c8e) (w 0x120c3de43f78b46 0x18ac2cf83d10d32 0x9fc4de4d459956 0x95a4dec8410d4a))) (q (q (w 0x44c0da8d478e06 0x26f4429882910e6 0xc24dec0d1012a 0xe6c4de80b70272) (w 0x16ac2018817097a 0x153434c85a10906 0x2af43158cab070e 0xee42bd81f503ee)) (q (w 0x215c5aa88048737 0x94c37f897d10de 0x22d24dec84104fe 0x21bc3f8869d0206) (w 0x34925aac4b51046 0x2014420869d06da 0xe3c2074d2590de 0x138427c8d249a93)))) (q (q (q (w 0xe1c0568b550f7a 0x17d227cccab0772 0x13e440b4b558836 0x34964a4825689f3) (w 0x21cc44181b50d3e 0x2b427c8829108e 0x35141cd8697102e 0x88c1a38a9506f6)) (q (w 0xe1c6a081fb043e 0x69416d81f51956 0x18ac07783b90af6 0x2b445a439b8c5a) (w 0x1a746a2c10309f3 0x21a4411886f0fe2 0x252e0da894a9a97 0x208a6a5cd4b102d))) (q (q (w 0x12d46a54d4d9a62 0x350468f8d4b8f7a 0xe1c1fb85e30d2e 0x352a68fccab0772) (w 0x24726a5ccab1a82 0x1a741b6827f0226 0x21bc4028841109e 0x34404a88691046)) (q (w 0xe3c4484d4f8336 0x2b863528ae09aa3 0x169c2018d4f102d 0x352c1e8844702ca) (w 0x3bc0d282db1a82 0xfdc2f1862d0c56 0x7d468f837b03ee 0xee41c3839b0af6))))))) (q (q (q (q (q (q (w 0x276440b439b9956 0x21bc34e87c69a3f 0x352e68f86b910d2 0x33da1cdc39b0cdd) (w 0x353e1128005146a 0x2a4a6a9c1471009 0x21a4437884f0d3a 0x7442a583891046)) (q (w 0xb446a782210016 0x2ad42e4856b0352 0x135c5b88b370b52 0x2ac42f084830f7a) (w 0x18b431580ef1a82 0x10826a7ccab0942 0x1ef426b85a107fa 0x32ac31586970906))) (q (q (w 0xd1c16d4d55876a 0x15ec60985a7034a 0x108433783d107fa 0x18b431583b501de) (w 0x355e6a7839b1aaa 0x352a6acc1030e5d 0x21cc3fb88470646 0xdec04a89bd1052)) (q (w 0x19bc55e81f50062 0x6a407c817f007a 0x330454a83470432 0x3bc21482af1a82) (w 0x12d434c85e30c5a 0x109c3158485090e 0x169c0fd83ff07f6 0x1ef421083fd07e6)))) (q (q (q (w 0xed46aa8cab1aae 0x340201ecd4f0736 0x205a1ffc2db034a 0x1a642f183ff007a) (w 0x353c1cd83b51aaa 0xf6316862b01de 0x120c3de8b7d1a7d 0x32ac01e89190bb6)) (q (w 0x170c2d1403d8c56 0x1a94441439b8bb6 0x121646a879a87ff 0x1a5201ec03d0ce1) (w 0x280e1ad89bd9406 0x82e10586b30df5 0x2cea4b0c29112c1 0x2cee134826700da))) (q (q (w 0x844680c34f198a 0x134c23184529a7f 0x1a2c236865a9a97 0x6a26aac68f1a9f) (w 0x47418d4d578422 0x177c66c4d5b839a 0x35762ef826699b3 0x152a6afcb910739)) (q (w 0x14642a14d618a32 0x171c6a78bd69ac7 0x35961c4854a9a9f 0x196a6b3c463089d) (w 0x177c2ea4a07940e 0x1a3434582270802 0x8544eb490d921a 0x173466c4d6984da))))) (q (q (q (q (w 0x35b62e385a29ad7 0xd3a6b7c5e3042a 0x178c34c4d718422 0x196650386589ae7) (w 0x18b2503c5c3134d 0x34642be4d759392 0x35e62ee89b29aef 0x18226bdc5e519c9)) (q (w 0x112c6724d7d8b7e 0x36061c484109aff 0xf762728a1907b9 0x32ea6c1c1cd0635) (w 0x17842a44d858bc6 0x362610b834e9b0f 0x146a6c5c5fd0d15 0x20926c6c5db0bba))) (q (q (w 0x8e41a74d8f8a22 0x364e0388a0c9b23 0x1752463c2d1118d 0x1a2c10f8d958802) (w 0x87c6c24d978d1a 0x23662f188d89b0b 0x2c5a6ccc21f0b51 0x36543464b178c6a)) (q (w 0x2a640934d958d16 0x70c6564d9b8932 0x367e05882649b3b 0xff41db86030841) (w 0x94015826a9b43 0x337c6d2c6971b47 0x140a6d3c319062a 0x11b45ad83fb12aa)))) (q (q (q (w 0xe6e10a839a9b53 0x19c46d5c3b91579 0xe0c55f4dad8cde 0x2afe6d6865d08d2) (w 0x10962128381084d 0xd32213c3850845 0x36be17c8a6b00e6 0x1a5c11e824104cd)) (q (w 0x9ac03782289b63 0x36d62a785ee9b67 0x2dea6dbc6250a39 0x1a3a5bdc2e501ae) (w 0x17745024db98b7e 0x36ee1fd8502940b 0x36a63458da90d1d 0x36f62b185dd0c11))) (q (q (w 0x15f20b5c07502d5 0x15f630686110bba 0xc626dfc6530d15 0x16fc3454dc18916) (w 0x29fc4fe85889b87 0x194c3444dc5840a 0x37261e384c69b8f 0x14926e5c41f070d)) (q (w 0x1dcc29247758eea 0x1a742d68a9e8ee7 0x37361028588953f 0x373e1dc83af114d) (w 0x19d26e8c92504a9 0x25343b14dd38ad2 0x375e03a816e9bab 0x21026ecc98710dd)))))) (q (q (q (q (q (w 0x230421a492f925e 0x12ac3f848c18a22 0x3bc1704ddb90da 0x377e21486329bbb) (w 0xc526f0cddb109d 0xef40684de385f2 0x26562f289949bcb 0xdea6f3c25f0d31)) (q (w 0x2a726f4c69904be 0xdea6f5c4950762 0x1bc1334ded8516 0xc5407382e09bdf) (w 0x379c18a4df18632 0x240611089009bcf 0x30a26f7cdef04d5 0x19d44e2866f08d2))) (q (q (w 0x31ac63186209853 0x7c41354c638866 0x15c44e24df383ea 0x12541d886749beb) (w 0xb3e167834c9bef 0x37e625086751bc1 0x37ee28d81c50351 0xd341a7821d19bd)) (q (w 0x37fe10f8a6a9bfb 0xa94700c29f0351 0xe041c284bc9c07 0x121e2438b0e9c0b) (w 0x221a587c0ed1a95 0x176c5be48878a16 0x25d62f1897496fb 0x315a56ec5dd15b9)))) (q (q (q (w 0x19345694c578bba 0x2f7e34f8bde95a7 0x283a4c7c5dd131d 0x1a6c3914a0f8d3a) (w 0x282634e8a088e47 0x35f2661c5e51985 0x4946c14d4b8bb6 0x2ed61da8bb49afb)) (q (w 0x332a608c69b1821 0x1a5c6bd4ccb86de 0x353e0d38d4e9af7 0x37da480c5e31201) (w 0x1a9435d4d838962 0x37d60d18df48d77 0x2922461c6a11185 0x12b45f74a498d36))) (q (q (w 0x327e34f8c9e97df 0x2e23b6c69b0ed9 0x2d7a05bc0b7000a 0x1a7c69340b98d42) (w 0x2cde2f08b3696bf 0x232a5cbc5e1172d 0x1a7c5a948cb8bc2 0x280e34f8a0296a7)) (q (w 0x1752470c69d11c1 0x197c3164d27847a 0x14442934df795f6 0x37bc11e82289c0f) (w 0xe3c2944e0984ce 0x38361f983da9c17 0x762707c42919c9 0x21da708c2e1000e))))) (q (q (q (q (w 0xe7c24e4e13871e 0x73c0e089a69c2b 0x9418c4e178bbe 0x386e0e78dac9c33) (w 0xb5c0d482130015 0x386c18c4e1d859a 0x150c5c8857e9c3f 0x168403b82248aff)) (q (w 0x2640614e218b46 0x157e5bf855e8133 0x1f625bfc51f0a81 0xb2c18a4e238836) (w 0x19bc17c83168597 0x379e1668de69c4b 0x389e2d183f70bb1 0x38a6438854f10f5))) (q (q (w 0x213a6afcd5f0a95 0x31ae435885718d6 0x5b2715c3c70b19 0x8546ae4e2d81ca) (w 0x38c61de804e9c5f 0xd3a719c177032d 0x122c25e4e3580da 0x297652e834c9c6f)) (q (w 0xc5a71cc1a7135e 0x19346dd4e3b8242 0x1e1c2c64dbb8c1a 0x38f62e6868e8f0f) (w 0x38fe6fb81c90a35 0x39062e686591831 0x2f0a721c23d0695 0x6a2722cc2103da)))) (q (q (q (w 0x119432e4e478592 0x220c31b887e9c93 0x393612c837a9c97 0x8bc5f44e4f935e) (w 0x394631b882a97d3 0x5b2729c29106f5 0x3956662834f00ea 0x340272bc54f0cc9)) (q (w 0x18ca72cc21f0bc6 0x111c3154e5b81da 0x397e2238a989cbb 0x39860a281430d69) (w 0x2b42731c16509c1 0xa6c1344e6587ae 0x2f9c2d34e678bbe 0xa8c7234be78b4a))) (q (q (w 0x3941a94e69853a 0x2f0c01583169cd7 0x391c18b4e6d85aa 0x39c601581c71cdf) (w 0x39ce3928b0f0d19 0x126424f83af1429 0x3554634865a9ceb 0xe642a44e779b2a)) (q (w 0x395273cc51b1392 0x119c3384e7b89aa 0x9c70c4e7d8ca2 0xedc1da86749c33) (w 0xb54164865c9cff 0x3a060e6826c8cbb 0x16a2741c2d30695 0x178c4f24e858bc6))))))))) (q (q (q (q (q (q (q (q (w 0x9046aa4e8791b2 0x3a2e1bd8e899cee 0x3a3671382410b45 0xc52747c123062d) (w 0x7247234e91839e 0x357a749c3170632 0x122c0944e958392 0x7b433a83190272)) (q (w 0xd341bd8e4703ea 0x1a6c54187229d2f 0x131458b86829507 0x22dc3b087b9162f) (w 0x104c2074e99915e 0x322e64586749d37 0x59c59d4e9d8ae2 0x3a8664486749d3f))) (q (q (w 0x16d42ac84a70cc5 0xaf418545598d36 0x158c24586748b6b 0x3a96285839c9d47) (w 0x3a9e45787470821 0x3aa603980771419 0x187c755c9cf14fd 0x3abe0e083189d5b)) (q (w 0x1832758c09d11ad 0x18143374eb39b52 0x4740cb4eb58d16 0x51c4014eb78632) (w 0x3aee0c488f11d73 0x2f2275aceb506f5 0x1e741284ebd8ac6 0x2fe475a479d8c3a)))) (q (q (q (w 0x2fe61bd829f13ba 0x3ad630e89bf0db9 0x215a75fc6470cdd 0x55475c4ec1878e) (w 0x3b0e2e681a89d73 0x27a2762c5dd1791 0x158c7624ec78bb6 0x2c0ed8dee9d93)) (q (w 0x44c08187ec9d97 0x3b360a487fe8fdb 0x1fb43f38105103d 0x6d408187f2903f) (w 0x94c47488f09d9f 0x26c0da89149da3 0x1f4c41a81031da7 0x24942064ed58fd2))) (q (q (w 0x26c7684ed784a6 0x344668886949db3 0x3b6e41581b510e9 0x3b6276ec09b11e1) (w 0x17742a14edf840a 0x286473a84de9dc3 0x221a771c50b088e 0x221a772c3b10772)) (q (w 0x37aa773c3ad076a 0x312c51c88870a5e 0x28645068ee5070e 0x3b96223850b09be) (w 0xdda774c69d0869 0x3bae42087d904fa 0xc32776c0ad0821 0x16c6764eef8226))))) (q (q (q (q (w 0x9b2778c25504a2 0x18d45154ef383da 0x1ecc33288f90a4e 0x35b2515c7b10d72) (w 0x9fc1bb4d6d8432 0x3bde19183749deb 0xc3a77cce710631 0x17c1064efb8576)) (q (w 0x1762106c33f0682 0x47c0054efd8806 0x194c4c64eff8236 0x193c4354f01925e) (w 0x22ba782c86f1e07 0x227c0054f079e02 0xc5418b802b1b5e 0x192c4354f0985f2))) (q (q (w 0x3c3605689149e17 0x26b434e865310dd 0x9bc7864f0f90d2 0x205c7838f1186f6) (w 0xc5c07e83150356 0x2b40c54f0785f2 0x3f478386bd1e27 0x3c1e40b82f9062e)) (q (w 0x208c780895d0e65 0x7ec4f488669e2b 0x187412988f30a1e 0x1b7c4d689cf126a) (w 0x9bc0c588b50db6 0x21ac15e8f1506f6 0x18d434b864f0ca6 0x27a67838823102e)))) (q (q (q (w 0x1874432850f1d79 0x21ac78682bd036a 0xdec325886904de 0x1a5c4978dd90d3a) (w 0x3c1c4118635034a 0x21bc78986db139e 0x27a640b80ad13d2 0x64478bc1030fe1)) (q (w 0x20cc0a388051e26 0x1af45378141069a 0x208c40b82f9115e 0x24d464a4f199e0e) (w 0x20cc36f8a6b192b 0x205c05689e90316 0x27a678c837b04de 0x7ec1a58d2f1065))) (q (q (w 0x24d412a8253035a 0x201442b8cc70dbe 0x1fc442781910a16 0x40c0848113021e) (w 0xbe4171809b13d2 0x9bc7838823102e 0x3c6478782a90fb2 0xaf478549e986f6)) (q (w 0x19941d5855c9a5f 0x3c3e436895d0cce 0x194c6de85631851 0x21a443287811e1e) (w 0x9c413f81b50d6e 0x94c12b826f03be 0x18d417181a70d2e 0x1a544a68841102e)))))) (q (q (q (q (q (w 0x27a478087c70f62 0x2572787cf071046 0x208c186830f1a5e 0x3c5430e8f0a9a5f) (w 0x1acc3b882bb0a26 0x8140fe81a10d6e 0x26fc31a82e30406 0x6d40d981ad0f8e)) (q (w 0x3c0434a87191a5e 0xaf45014f159046 0x194c325886f10d6 0x16d439b8f049e33) (w 0x3c3c1268f1912ba 0x1cc438c8d2f1e2a 0x3c1c41188170d2a 0x1cde4f48f011082))) (q (q (w 0x1c64186824d06f1 0x257434a8f0f0e62 0x21047838823102e 0x29ac0fd89e91e02) (w 0x1aca697c7371066 0xdac0d08f058142 0x6b40d9824d06e6 0x1cc4399830d057e)) (q (w 0x17ba78ac6950e32 0x21a42a686b70b6e 0x144c75e85430ee2 0xbfc432861d0a1e) (w 0x1a5c12881ab036a 0x208c40b82e3034a 0x10d44da8695129a 0x16e22dbc7c7137e)))) (q (q (q (w 0x1a0c340879107de 0x9c413f83710d6e 0x1ee478a83210b6e 0x21bc43588b71e1e) (w 0x160469786530c96 0x36bc53581fb044e 0xb8c0d387371066 0x3c1c41188170c6a)) (q (w 0x16de4f48f011082 0x16e62858113109d 0x20ca39bca5b1009 0x3c3c0fd834b11e2) (w 0xbe445786bd015a 0x215c4f48f01102e 0x3c1c41185b70b72 0x1e462198d0e8b6f))) (q (q (w 0x211a687c1470e39 0x37323e7c8190f9e 0x2416d48198b5a 0x3af61928b0a9a5f) (w 0x18ba783c21711c9 0x1f0c5704f0f85aa 0x39c24c47c38646 0x1a7420d8aea9e2b)) (q (w 0x24a649484c69e33 0x9aa78dc1cf1b61 0x26c0c44f1d8386 0x9ac05888f49e3f) (w 0x7ec2c54f219bde 0x3c9662087aa9e47 0x3c9e14682930351 0x3ca61778f250c81))))) (q (q (q (q (w 0x16a23d4c6350f51 0x47418c4f2b87ae 0x184c6f84f2d83a6 0x3cc60ae82ce9e5f) (w 0xd2a0dec0170379 0x5740054f33843a 0x3cde11082689e6b 0x1a9a79cc9f70b11)) (q (w 0x158c3374f3b82a2 0x1b963728b629e7b 0x2d8e6de823d1389 0x3cfe2d68f391dd1) (w 0xa547a0c28f0351 0x17041e885a49e87 0x3d1e0aa871c9e8b 0x113a7a4c28916a9))) (q (q (w 0x76a7a5c63315f6 0x25f458b4f4d83da 0x36cc6614b1792ae 0x3d46496818c9e9f) (w 0x43c3534f538686 0x1a3c5b68b5a9eab 0x1a8c75e4f578b9a 0x1c9c4468ade9eb3)) (q (w 0x32fa7adc28906ee 0x132c3174f5d804e 0x3d8644681889ebf 0x3d8e393888d1815) (w 0x3d9653a83390e65 0x1aba322c4590c89 0x2f4433a4f678dd6 0x172c7b5c5711ed3)))) (q (q (q (w 0x3dbe11e868e9edb 0x1a325dbc635176d 0x1a8472b4f718c8e 0x3dd6087818a9ee7) (w 0x15827bbc27f16a5 0x3de6293852b074a 0x18344d98401070d 0x3df6181818a9ef7)) (q (w 0x3dfe12b8181061d 0x2e3e6e68b8f0d01 0xd1279dc14d1e75 0x16b42f74f819ea2) (w 0x3e1679d86ae9f07 0x3dfc1b181b3035a 0x253454b833f06be 0xd7e34a86bf0e32))) (q (q (w 0x28a27aac1091ea9 0x7f410181b3035a 0x26f610289bc9f0f 0x191630e86450c41) (w 0x1adc37487ab0a26 0x14646a045138d5e 0x3e2e4aa868c9f13 0x942782c0a71e09)) (q (w 0x3bc16d4f8d83fa 0x1454782876e9f1f 0x3e4e326868c9f23 0x16fc7cac5db0c19) (w 0x3dee2338f7a9f2f 0x3e666c3851f0a8d 0x357a474c8e904a5 0xf1c5614f9b8a32))))))) (q (q (q (q (q (q (w 0x3e7e10a85a49f3b 0x3e8611c82410b49 0x183430785cf1799 0x2f3620e8dca8b9f) (w 0x81419f4dcb8b9e 0xa9c15081a89f47 0xcfc06d8c449f4b 0x368c66f4fa78686)) (q (w 0x73c67983151bde 0x3cfe2888f3e9b47 0x2afa7d4c2a10339 0xd027d5cdad05f2) (w 0x223438d889b167a 0x2cf60aa83770e4e 0x36a26d3cdef1b4d 0x2df45a74fad96da))) (q (q (w 0x3ec608c800a9f5f 0x259475f83b9184d 0x3dc41dc8b5a984f 0x19c27d9c9651d7e) (w 0x2f84329857b0772 0x69c3298d949f6b 0x3ee64a288e69f6f 0x190a7ddc2cd16ed)) (q (w 0x1176332866908ba 0x183a321cb5d0b79 0x251a334c565083e 0x12e433a4fbd84fe) (w 0x27f42c64fbf8ad2 0x1e047bc4fc194fe 0x3f161c685249f87 0x32d27e3c0ad11e1)))) (q (q (q (w 0x26c4794cb585ca 0x3f2e7828ca69f93 0x36d2602c2d71809 0x1dae351854f0ed6) (w 0x37c24fdc3c713f5 0x3f418c4fcd8382 0x3f460c58fcf8356 0x3f4e34a86e31f8d)) (q (w 0x2eb632885911759 0x18227eac0711f41 0x1ab43644c299852 0x158c14c8aa28d93) (w 0x1ff619287fc9faf 0x4fa163caef058d 0x11cc2864aef8042 0x3f6e0b2850c9fb3))) (q (q (w 0x93a4f3c27d13cd 0xd3c18c81fb0356 0x6240c5814101fa 0x1a547eec94d0dc6) (w 0x369a7f0c27d1fbf 0x26c7f04fe3839a 0x3f9610e8ba89fc3 0x56a4a0c9411ddd)) (q (w 0x310a0adc6ad0daa 0xd1c13446d5815a 0x62407e8095062e 0x351a7f3c141030e) (w 0x6ac07e8fe983f6 0x3fae18a831706a6 0x23ea7f6c23d069d 0x208c4ae8fdb12d2))))) (q (q (q (q (w 0x26c48a48fb88e6 0x3041d480389fb7 0x42c3598055017e 0x1b140c4818b0222) (w 0x2fe37e897080ab 0x68402a809b102e 0xea61b58371069e 0x22dc36587b90e46)) (q (w 0xb5443582d3025a 0x3fbe198832d069a 0x9bc4348e171b4d 0xddc2d585eb102e) (w 0x1c9c42086811dd6 0x22dc36583a90f72 0x21ac31b82d3025a 0xcb43ec834d05aa))) (q (q (w 0x22cc43688410662 0x18dc45c86670cc6 0x21b41a682d510d6 0xfbc11a8af68753) (w 0x30443dc868106ee 0xe406246678e4e 0x1541f583f1012e 0xdc40d086c50e72)) (q (w 0xcc47f7866706d6 0x304436584a7025a 0x21ac31b88b70e4e 0xd3a01cc34d05aa) (w 0xe44dd8817017e 0xd3416988b70e4e 0x1f6443683a91166 0x3f743d240399082)))) (q (q (q (w 0x10cc13e809b0c3e 0xabc43588170c6e 0x47418b8e6d0dfa 0x25e447818880ab) (w 0x594005805510ad 0x23ec01c816102ba 0x21bc4368841125e 0xc2a01cc19b0fb2)) (q (w 0x22343888aa516ae 0x25740898a5b0e4e 0x21bc42088051046 0x25c40568fea80ab) (w 0x26c41a98317023a 0x21a456c8662817f 0x13bc2d585590cce 0x1a0c340833104de))) (q (q (w 0x1ee452d8c1106ee 0x18dc45b87270f5e 0x2fc062c2d510d6 0x2104402836d125e) (w 0x2c5c43540bf90de 0x255c4db88570e46 0x61c00586db02d2 0x21bc18b80fd023a)) (q (w 0xdb406289b10282 0x15405f886f100a 0x21044368039031e 0x9ac40b4039925e) (w 0x9bc04a81ab049a 0x2fe06d82c680ab 0x205c10f809d0fb9 0x13e440b40c5815a)))))) (q (q (q (q (q (w 0xea6142837882bb 0x7047d5828f1c8d 0x205c18c8fe719e6 0x6240c3809b01fa) (w 0x292a1f5c2d50282 0x26c48e43f18866 0x199e28c83f689df 0x277a362c5c90b49)) (q (w 0x15c461446cb871e 0x1ce618e86ae8e47 0x205a45cc0551535 0x15d433a48fb9ae2) (w 0x22e44a3491d870e 0x3eaa45cc695116a 0x205a54dc1cf1cce 0x31943384ad994de))) (q (q (w 0x87454d826c95ef 0x8643624a9b815e 0x44c53b87d896af 0x9f42774c659046) (w 0x208c4978a9089df 0x44c27c4e178fb2 0xdb408988b89dd7 0x185245cc86f100a)) (q (w 0x68405f88670b66 0xc8418e81fb043e 0x50c52d82690d66 0x9bc04a80a90146) (w 0x29d439387b913ee 0x22dc21a8947116a 0xcd477588171172 0x44c437880506da)))) (q (q (q (w 0x24bc4118e17031e 0x25c45d441439082 0x3f8440b86fd0016 0x50c4d88841125e) (w 0x187230ac7d90336 0x83c17786810b06 0x95c35986fb194e 0x296c0c481ab028a)) (q (w 0x25344df82710632 0x42c39387b90d7a 0x1f1c4a380fd0222 0x13e445b88af0d2a) (w 0xabc1b68335015a 0x2a177c2d510d6 0xbbc40b86fd1536 0xbbe4d8886f05aa))) (q (q (w 0x5a44ab89b70d05 0x19c400586db0c6a 0x4e408e8141030e 0xbbc18b834d01fa) (w 0x20141b689b1125e 0x18544378841031e 0x62201cc1430072 0x150a0a1caa51026)) (q (w 0x1c8a177cf3d0c4a 0x3144714583854a 0xdea062cc43154a 0x36bc0d446159b22) (w 0x204e0f883188e47 0x205c6f689a90351 0x391a45cc0950136 0x26a66f688e39ca6))))) (q (q (q (q (w 0x3222177c56305dd 0x158c79e867513d2 0x205c0da886505de 0x22bc34e886912ee) (w 0x1af435c830f0356 0x21bc04e8c430dba 0xabc41181130fb2 0xbbc6ec8a9085df)) (q (w 0xbea177c8230fb2 0x27a4548c671027a 0x21a42c181a912ee 0x259c632869d130e) (w 0xe40ca82ef10de 0x391c2c1886885df 0xfac12a86150502 0xc6449a86bd0356))) (q (q (w 0x13e407e8435115e 0x26a440b82c91172 0x345c2c18e4687d7 0x21bc1f5869d10d2) (w 0x26a65a3861487d7 0x391c54dc1ed06f5 0x22d407e83191352 0xb2445c83eb1bb2)) (q (w 0x4744b6800a87d7 0xbbc1f589b1062e 0xe601c81950fb2 0x205a177c56b0a91) (w 0x5dc1a643eb815a 0x2d1e267834c9173 0x1f62632c46d0cb9 0x1a744344e17831e)))) (q (q (q (w 0x119c1dc84bc9fbb 0x9a27f3c6710cde 0x3fbe1088feb851a 0x94a6f2ce7f1bc9) (w 0x2bc1344ff1815a 0x276c64b87e69fe7 0x276c50587ea8fcf 0x282e0828f1293b7)) (q (w 0x325e14981c104d5 0x89c0bf85c50121 0xb7c11e800901ea 0x305a048cf710d1e) (w 0xe1a07acf711a12 0x15bc5ad8d09977a 0x3fd633886750ca2 0x1b427fbc1ed1791))) (q (q (w 0x1f6208bc1170d56 0x2441a646d19fc2 0x32a427d816517c6 0x133c1a740918336) (w 0xd2a7f0c23d0d1a 0x2d1c3474a5d94ba 0x191c7af8ab8968f 0x15c415386089ebf)) (q (w 0x16e427c4ff98d2e 0x11cc28688231ff7 0x27c44b4ffd902e 0x3eb42e74fff84fa) (w 0xd3c60c82390ca2 0x3fe2800c6971fda 0x133c71e4ff99eda 0x12e44aa5001a002)))))))) (q (q (q (q (q (q (q (w 0x6a4801cbe318e6 0x1a944348ff92002 0x3ff47ec80911082 0x89a048c6970072) (w 0x3fb427180770b32 0x1a341a6868f0e4a 0x3ff665484fb02ca 0x138a802c5730c1d)) (q (w 0x89a803c68d0e4a 0xd2c4b685bf1c86 0xabc13f8869168e 0x2b40898a590e5e) (w 0x3f64420882312ba 0x1a5c01c8091131a 0x16645bc4091902e 0x27fc271859980ee))) (q (q (w 0x5943468f710d1e 0x337a52ccca909f6 0x4fc723811d042e 0xe1c33a80470aea) (w 0xf5c2d2404797a2 0x3be2804c69716f3 0x38646f24ef9823a 0x2f445a6800b0cea)) (q (w 0x174412084cf02d2 0x2d364d88fed0486 0x3fe4434827f1fbd 0x2c4b682c90352) (w 0x11a6f2c9b11df2 0x13dc236834f01f6 0x1a3c3458b47099e 0x26c46f281a7169a)))) (q (q (q (w 0x29640cd8841015a 0x11cc28680911362 0x11e34b8039102e 0x6a472386531521) (w 0x1a944348ff92002 0x29640cd80471082 0x1a5c01c84730a1a 0x3552023c0911362)) (q (w 0xd340d482d51fda 0xec70c80d09523 0x196c1c184210016 0x90c2e8824111ca) (w 0x26c40d3823d1c7a 0x34232dc68f0d1a 0x13e25a3c955083e 0x379618b8b4d81fa))) (q (q (w 0x2a4426781690cb5 0x2d1a32dc1a70346 0x1bc73b9007054e 0xd3c111807700d2) (w 0x2c4b6816905aa 0x1be0d48045151a 0x16dc18b813705f5 0x26c432d806f0592)) (q (w 0x11c7fe819b0122 0x11e7ec86970072 0x1be1a782231ced 0x16a2048c0ad081d) (w 0x142c42742fb8c4a 0x2a4623889a28cb7 0x2d1e405836d1105 0x3be6405814910b9))))) (q (q (q (q (w 0x9527ecc6a70f19 0x253437189bb1efa 0x26ee34a827d0e62 0x2b442088230fb2) (w 0x2a2a7bec92f102e 0x5b4003811b01da 0x401e4d28a6e9fbf 0x4036427900b8a16)) (q (w 0x205c0238f7d031e 0x1b8c6154f7d925e 0x26ee05689ba9857 0x1f62807c90704a5) (w 0x3db476149bb9376 0x1a3c5ea8b5a9d87 0x26ec35288691d86 0x210440b84b518e6))) (q (q (w 0x11c427819b1046 0x1b0439349bb9efa 0x26ec4c6886d13ce 0x208c3ec809f04fa) (w 0x140a360c8171082 0xa84328860d083a 0x1a5c71e8c190b9a 0x142c4d286e09377)) (q (w 0x3fe44dd81a893cf 0x31cc4f386a510d2 0x210428584b5015a 0x40324ddc18f109e) (w 0x1b040c789bb131a 0x1b0602388171efa 0x2fbc07b8aef03b1 0x48418c81f1096a)))) (q (q (q (w 0x19c432e80f7922e 0x213c71d84b50336 0x14324ddc6c1008e 0x279e4d8819b14b2) (w 0x23fc29b8ff50af5 0x7c407b84530936 0x245c0cd82d50632 0x142c71d84b50242)) (q (w 0x1b044d889bb13ce 0x11e023884e81ef 0x2fbc29b84530935 0x2a4409f803b03b2) (w 0xb54338831903e2 0x38ec25a8121122e 0x3dc0c780470a16 0xc6201dc6c11362))) (q (q (w 0x2d3418c40f7999e 0x1b04368881691ff 0x1b06420803b131a 0x1b4639381411ec1) (w 0xec4c6900b102d 0xee360818f008e 0x20cc1ad811309dd 0x213c43788230fb2)) (q (w 0x3bac4114047925e 0x24441c48e9a89df 0x23cc2b1854910ce 0x6d449a892110ca) (w 0x9f448a86df0356 0x1f642dc88691886 0x20cc27786a51046 0x213c34b850d015a)))))) (q (q (q (q (q (w 0x37446a44047808e 0x11c40b46c1836a 0x13bc40b40478076 0x21ac1578f5e9377) (w 0x219c3bb83410b7e 0x3d4c36d82051256 0x2b41ac814714da 0x208c40285b910d2)) (q (w 0x26ec49788330d4a 0x205c023818f0a1a 0x13ba023c03b109e 0x11c40b884f131a) (w 0x13be7b28b2e808f 0x3da023c0471081 0x1dde45a869501fa 0x2a5a4ddc2af0e39))) (q (q (w 0x2b43bb49e7840a 0x20140a386e08eef 0x7246f84a59831e 0x9f452c87d895df) (w 0x205c41980ad0eee 0x6a252cc0470076 0x2fbe34b8ec3186e 0x1a343478f011d85)) (q (w 0x24bc27d898d125e 0x4e46188674986f 0x30c618b831515c6 0x20141ac8147148d) (w 0x205c28680ad186e 0x30c4157803b1066 0x29644c686a510d2 0x2bb2023c841008e)))) (q (q (q (w 0x6ac18c4a478b96 0x2bb619d825294b3 0x21aa52cca5904a9 0xd047c483550a26) (w 0x6d40d68f8710ca 0x21bc0fe88671046 0x48418c41fd8cc2 0x29620fec1ab03fa)) (q (w 0x21b475e88230242 0x9545af81fd131a 0x24ac4e789350e4e 0x1b7c4468edf1da2) (w 0x5547e3827d0db6 0x2b441988570fb2 0x11c285803b102e 0xf04209840c83fb))) (q (q (w 0x3b0c5fb85a517de 0x263434b84b518e6 0x22bc49786a510d2 0xd0c0fd820510ce) (w 0x1b7c35e892b1242 0x2b47e383590db6 0x20cc42b8805134a 0xec40b81fd031e)) (q (w 0xee42080470a16 0x19c2023c14f1285 0x147c77041fd96ce 0x2d7e1688a5c94b3) (w 0x3d64b284b701e9 0x5b225bce471545 0xd325b3c005000e 0xbe40d44bef9c8e))))) (q (q (q (q (w 0x14003816e9863 0x333e0aa881a986f 0x37c26e8c4ff1a6d 0x3a6e33a896503e2) (w 0x262a761c2cd1c75 0x9fc75e498b8d2e 0x2b8c0054ebd8d46 0x1a5c61c4eeb92da)) (q (w 0x19662db86589873 0x3a527a9c6a51f79 0x35927afc6970a32 0x3b042c684110a1e) (w 0x19743384f618d2e 0x171c1ed85a49ecb 0x142c34b8dd10432 0x3df62cb834a9edb))) (q (q (w 0x2f4a7decb970d1d 0x1a5c65d4ff5956a 0x131c21c84c49977 0x1a5c2e08aca9ff3) (w 0x382e0da8e0a9597 0x1a3a3fec7fd101d 0x10cc310500b89f6 0x3e3c316500d857a)) (q (w 0x56435950118c56 0x16841fa868e82b3 0x158c34b8ff4a027 0x196632c868a9feb) (w 0xd2a809c6972025 0x3ef432c4b999732 0x55e0ab81589f7b 0x56634b901315a9)))) (q (q (q (w 0xc3a809c575070d 0x192c3375015855e 0x405680a834aa02f 0x406634b8ab50ce9) (w 0x2f4a80dca9507ed 0x250a7facff5096a 0x1334347501d885a 0x408634b85a1203f)) (q (w 0x2b0a55dc2051575 0x13223c3c2050f0e 0x2a1e6c153079a 0x40840ac502385ae) (w 0x40863ad867e82b3 0x7d4812c2390351 0x40a60da8e06a04f 0x622815c2a50351))) (q (q (w 0x16e4816c6bd134a 0x2b412a89150e0a 0x6d41bd819104de 0x205c01d88651046) (w 0x40c60c88804a05f 0x142c819c039109d 0x40de0a38188a06b 0x40e640280ad198d)) (q (w 0x64481c8ffb10ad 0xec41186950dc6 0x51c7c04ffb902e 0x95c0d58f609f03) (w 0x1c7c49a892113ee 0x81426080ad1576 0x6447c088049ec3 0x3d8442b85b9015a))))))) (q (q (q (q (q (q (w 0x3d8643582bd040a 0x376434e8ff510d1 0x3d844194f8190de 0x205c01d88671046) (w 0xf1c63b4f61a05e 0x2f942b5902498ef 0x215c28590032032 0x2fe41bd886918ee)) (q (w 0x2f227fac191100a 0x19641bd82a50c0a 0x6543ec8ff5135a 0x3e04433851f0d2e) (w 0x147c8178ffb1ec2 0x395c41d46598076 0x150a7b0c8351072 0x36527c0c1f503da))) (q (q (w 0x2d7c7014ff5834e 0x36525afc37b053e 0x191c60b80f51fc2 0xab43128f8081eb) (w 0x3e0634b8a5d1b2a 0x3f8641c820510f1 0x34e451483cb00c9 0xd7415d82790366)) (q (w 0xd1412982570466 0x1b7c49589350686 0x2b40a381890db6 0x6440ca88050fb2) (w 0x27c4704065840a 0x20ca13cc7d91c46 0x219c40b803b00ca 0x26b44d440659046)))) (q (q (q (w 0x21941bd80f51f02 0x215c285884f0d82 0x21a4711888918ee 0x208c433865916be) (w 0x1f640c8880500ca 0x205c01d8195015a 0x142c641885681eb 0x3d44378039109e)) (q (w 0x1940c88805015a 0x205c01d869710ce 0x4845c58e3a80cb 0x6940d382ac81eb) (w 0x380c1648a5c8cb3 0x362474b49a9853e 0x3bac08e8cdf02d2 0xb547444b5f9362))) (q (q (w 0xdec4d88eeb16be 0x24d464388f296bf 0x2d244024b8b8dbe 0x27c5c58b498322) (w 0xdea641c1950fb2 0x205c64188331352 0x20ca4d4c8670076 0x205c433803b1906)) (q (w 0x34e61bd803a9907 0x185412084cf0d1d 0x2d7c18c81ed0352 0x215c285884f0072) (w 0x6543ec865918ee 0x320c0c888051a72 0x19443389a910d2 0x293a032c03b0d2e))))) (q (q (q (q (w 0x894502800503aa 0x255432785a50a3a 0x1a3c34581a9099a 0x1a5c1bd82a5053e) (w 0x34c20acc5bf02b2 0xdec13782551f7a 0x208c5fc85bf02b2 0x3e1c643825482b3)) (q (w 0x21bc1b283430682 0x2014419882302b2 0x7562a685f082b3 0x169443285ab1b0e) (w 0x7ec0d581b50712 0x94c12a8acf0782 0x21a44448e23163e 0x24ac4da893502b2))) (q (q (w 0x2d240a386db0dbe 0x208c41988050fb2 0x1a5c0c88195015a 0x56601d881700ca) (w 0x17c634583f513d5 0x158c2b78fdf0699 0x245c25a82f91b5e 0x64428681a912b2)) (q (w 0xa7c34b8bf9206a 0x6a24d4c37b054a 0xa7c2df868b13d2 0xec032837b054a) (w 0x196c6ec900693d3 0x6444d489e90072 0xec40b81590d2e 0x3e8426d8e548cb7)))) (q (q (q (w 0x6541568bb30432 0x19434b819106f6 0x26a632d81590076 0x6544f4cb430fb1) (w 0x152444a8b5493d7 0x2b3c36f8389136a 0x215c4d28e23198e 0x26b443488050fb2)) (q (w 0x64434b850d122e 0x2c7e1bd826f015a 0x133c26d82fb0d19 0x1a5c1a78be50696) (w 0xbec64a86de85f7 0x208c4278039018a 0x7d40f68b1f0a16 0x654056837b04de))) (q (q (w 0x56432d89a9034a 0x160401d8697102e 0x2b8c7d8403980ca 0x3adc66f40c5862e) (w 0x2b456641598632 0x16fc618868a85f7 0xd943b48eba8cb7 0x20cc4d2886f100a)) (q (w 0xa7c32d4769815a 0x3e842f8868e8cb7 0x1da432d82ad0482 0x1a5c2868e3b055e) (w 0x6540c88065102e 0x17c601d803906f6 0x3f40d58703049d 0x169418b831503f6)))))) (q (q (q (q (q (w 0x1a2c0d484cd05f2 0x205c34b85bf0d1e 0x93e1bd829f04de 0xc5407e81ab1229) (w 0xdec137865b862e 0xe440b8703815a 0x14745be47698076 0xb3479e867117a2)) (q (w 0x343a4d4c1a905f2 0x20cc437880506ca 0x1da415789a91bb2 0xdec0c8829f049e) (w 0xec0328039015a 0x1f62127c5f1102e 0x1af441987699692 0x5640d582550e0a))) (q (q (w 0x8e41209009018a 0x2b42f8824f055a 0x6441bd819504de 0xec01c8065102e) (w 0x86472a8fa082b3 0x143471d82c90352 0x136c7d0424f8d2e 0x93c7758e471766)) (q (w 0x5644d8819106f6 0xec01c80650d2e 0x388c0a38c7882b3 0x1f64427880510ca) (w 0x4847af883310d2 0xa940f683191be2 0x694032819106f6 0xe40ac8195151a)))) (q (q (q (w 0x2a6c18c40658076 0x5a4037424f8242 0x19d4819850d0016 0x7b45e183190272) (w 0x93c1bd82a503ea 0x68c54680651362 0x1a5c01c8159034a 0x193c6ca40398076)) (q (w 0x25b40b6403b834e 0x5045994065869a 0x1a5c5fe8aac80df 0x93e598831682b3) (w 0x7242b58ebf1be1 0x26a62df8c568be3 0x2c7e1bd82a9032d 0x2172598cb8b1415))) (q (q (w 0x5dc3474b339f8e 0x2ff67e8825496bf 0x31e61bd826f0eed 0x1a3a641c0fd02b9) (w 0x8f45b84c959b76 0x4145364b719936 0xb3428c8aa29937 0x3f47864d0f955e)) (q (w 0xbe418a83170356 0x34e614e81a89a63 0x372201bc0370261 0x1ef2098c1890eba) (w 0x15d425e4daf9956 0x36ee75f89651956 0xc5c09480e51655 0x29e274bc2d51cda))))) (q (q (q (q (w 0x69c7204eb78136 0x176c2df8e209c83 0x3d7e7348aa29dd7 0xc6424f802f19c9) (w 0x3e1e6558ac89f03 0x3ec641e815510c5 0xc527dec3fb0a01 0xc5a71fc1a51c7e)) (q (w 0x38946454fd185aa 0x3fee05682549fbf 0x400e41e820510f9 0x12da577c1a515dd) (w 0xb2471c44b79a2e 0x401e0d28e9c9c73 0xa7c30888fd1b51 0x36347dd81a90b9a))) (q (q (w 0x1a642ee8bf91aee 0x5dc2698b6691fb 0x14e45ba84be9aef 0x402624c849f075e) (w 0x18aa642cc851b29 0x40663238965090e 0x126424f83af097d 0x40ce3238daca05f)) (q (w 0x2a8a81ac54f154d 0x2a81cc3151536 0x16745208aab1cda 0xb541a680730bce) (w 0x35dc005503b91ca 0xa8c7af4d778d1e 0x40f60bb8bb29ebf 0xc5c18c81ed1c8d)))) (q (q (q (w 0x159c4e2503f86f6 0x410e0d182a52083 0x35da822d007096d 0x29041a6823d01da) (w 0x35de16a8f0711ca 0x1236016848d1469 0x2e3a51ac2410559 0x26f43dc89fd055e)) (q (w 0x20c25c7c8b714fe 0x290a823c7ff0292 0x24ac4dc4a438232 0x19641bd49b98db6) (w 0x412e55f8df0a093 0xc6401780ef1a09 0x48471d849d0932 0x2a8c7088df09a0b))) (q (q (w 0x21e47258d3a9c23 0x2f7448b504d90fe 0xdea5eec4b50242 0x226c401504f990a) (w 0x16b43e2505194da 0x38e429d8df6a0a7 0x2ac416a8bc30d32 0x7240fa85428a77)) (q (w 0x415e111800aa0ab 0x12da82cc0ad201d 0x416e1bd8aff054a 0x202282ec6371185) (w 0x411282fc80313f6 0x7dc718504595fe 0x3bf61218efc9c63 0x1f3a72fc50b1cbd)))))))))) (q (q (q (q (q (q (w 0x177453d47cf848e 0x36260b08d8894f7 0x34e25b8c5e116e1 0x17743344d398546) (w 0x3d263528f488cd3 0x5627f1c6971fc5 0x2fe472041598ad6 0x227e073889ea0c3)) (q (w 0x368a473c6a511cd 0x15c47eb4da38bca 0x36d63508db49faf 0x3db26d3c6971b4d) (w 0x2fe48034f6d9b12 0x39ee73d834ea00f 0x160a765c1a31d95 0x69474d458397f2))) (q (q (w 0x17c60d285f09d37 0x372a575c69d15d5 0x26bc0d44dcb8542 0x109e1c18426935f) (w 0x4136440904d10e5 0x11442318385177d 0x8f40d44bbf87ba 0x1a2c17c8aa2a0c7)) (q (w 0x419e11c8226a0cb 0x3902834cb0f1ce9 0x41ae81f81a311fa 0x377618b8ddd1f01) (w 0xdec18b85fd1a29 0x345683586991bba 0x2e3a6eec5ad10cd 0x6a25c7c3650b5a)))) (q (q (q (w 0x390471c906b93ba 0x41be57f8864a0db 0x1f64444809b17f9 0x41ce0ca9071848e) (w 0x1b8c83aca0b0fe1 0x1b8c83990778d2a 0x41ce21a8695126a 0x3f43868f050315)) (q (w 0xabc17283170586 0xbf45f5861d086e 0x1f1c4df86950dc6 0x41e4288906ea0f3) (w 0x41e6435884f066a 0x16cc21682b71499 0x37345f5861d0b62 0x10d44fb86370a22))) (q (q (w 0x20cc83787c7137e 0x22f43d7866320f2 0x18dc4278867116e 0x16c648c886f10d6) (w 0x26fc07e8475049d 0x1f6404d87c7116a 0x18dc2d88de1032a 0x21ac839886910da)) (q (w 0x2012127c84f10de 0x4140a387f1121e 0x51c59588328b63 0x29364028a750282) (w 0x26c837c1930fb1 0x41445a8a4d20e7 0x41e6127884f0fe2 0x62416a81471065))))) (q (q (q (q (w 0x22bc07e86bd062e 0x201404d907b916a 0x41e40ca890f0fb2 0x3a2a127c24f06de) (w 0x20cc8368e8b9c72 0x1fc44878805028e 0xdbc45a8189020a 0x213c05688af0d7a)) (q (w 0x237a836c24f048e 0x17bc3cd894d0dc6 0x21a46aa88950b56 0xdec82d826f0cb2) (w 0x93c12387d90136 0x237e0ca9076849f 0x213c8368ab1049e 0x22d42d88188849f))) (q (q (w 0x1f622d8c8af0d7a 0x20cc2d8809b11be 0x93e1b7884f049e 0x237e4338ab110c9) (w 0xd340398967044d 0x293282dc2d511ca 0x6540c987f1020a 0x20cc2d8809b0fb2)) (q (w 0x93c1b7824720b6 0x22443f84a4d909e 0x2b3a448c84f1bc2 0x1f647118805028e) (w 0x20cc4488195121e 0x21a481d80ad071e 0x160448c8ab111be 0xdbc123884f149a)))) (q (q (q (w 0x20ca127c24f0d32 0x26c43485b1208a 0xdbc12387d920e2 0x22bc35e8435126a) (w 0x22440ca90749123 0x213c12788af0d7a 0x24d435e90709123 0x2fe44348435115e)) (q (w 0xd32448c24f1122 0x51c419837b1cd2 0x41453a88050282 0x22440ca81930fe2) (w 0x4e474b4891909e 0x2f0c18b896712b6 0x26c2d8496785aa 0x20cc427836f0fb2))) (q (q (w 0x16c6127889112ce 0x64c3f88c9b1009 0x22bc35e85b1032a 0x224442789671066) (w 0x1e5c6da424f849e 0x21bc4db8a828b63 0x331a3cbc86d10d6 0x218c40888918136)) (q (w 0x7d464547e58fca 0x16b46da4967834a 0x2b3e20d8d48949b 0x3912470c41b11c1) (w 0xa4440b453b8a76 0x41161278e9786f6 0x416e34c85e5102d 0x41b60e085e312e5)))))) (q (q (q (q (w 0x2932838c2d30015 0x21a443388650f2a 0xdec13788b710de 0x17942bf4a4d90da) (w 0x147c5269075839e 0x41161278817208a 0x21924d7c21f135d 0x21bc435886920ba)) (q (w 0x205c6b99044a0bb 0xc62e5045849e 0x41de04e87d898bb 0x93c83cccf1102d) (w 0x178c2d15045a08a 0x205c6f38960a0fb 0x379e1bd824f208a 0x22bc35e8c9b0fe1))) (q (q (w 0x326e419884f100a 0xb542ef8e3f1545 0x21a2822c9190d32 0x2254464507f9112) (w 0x2312464c86f0c6e 0x13e446188b7025e 0x21bc3f88637112a 0x21ac434886510da)) (q (w 0x21a4464886ca103 0x420440b48c990d6 0x420429d837aa103 0x9645fa83488a77) (w 0xb2418b831501fa 0x7040d4434992c2 0x14ec1a4837aa103 0x14ee1c48b388693)))) (q (q (q (w 0x1dde43488890eed 0x29346b98195102e 0x7b470843498692 0x4bc27c4b399be2) (w 0x23242508d050fe2 0xd246f3881720ba 0x41ea097ca4d1ae6 0x35cc40b8805015a)) (q (w 0x9a2097ca4d025e 0x6947e64349842a 0x205c0c987769193 0x21b45268d73025e) (w 0x1dde63c8816825f 0x368a526c14115bd 0x1ddc83a85e520aa 0x31e60978ab10a3e))) (q (w 0x2a470c28111c1 0x49409181a91e0e 0x17947e88e3f1c72 0x3416558869905aa) (w 0x20144198b8f10cd 0x5c7c8171562 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(27,46528334626506628647457288874960748550),(28,14966702233),(29,1139544312495554741),(30,9187577560622870315190),(35,27506161791550352840015878),(36,954875282531164297),(42,130845172359183),(50,981887535050621074),(55,10403111040),(72,183623811121199),(75,21542158350),(76,10035389090457605701639),(91,11678122127),(92,114852565094406983399596124),(95,34456525915544701768908806),(98,100617260572810),(116,116009685147786),(122,65289927314005407328051336),(123,15975704609030874193934),(139,25993897478173524536410118),(151,623996742056120870911614574720),(152,481935743770640398),(161,10552357360961220960282),(171,1824007880823758854),(172,9187519004481060266153),(173,27202970889757340920266758),(174,11677990934),(175,120407060603014),(181,914332989407846546),(193,1734183115005513351182),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(222,10847144907794660253719),(234,13577853039093062697008),(241,891425031574052344718489616454),(254,1121515067021893786),(261,17531121683048928624328710),(262,777516413555760094553181634604),(295,8191318245162452254767),(316,43525941701110663402094639),(341,7084346957107501006992),(355,34456525915544701164929030),(357,100617462005907),(359,102816485163155),(375,9187550532425552830630),(378,126034796609696959604080660),(381,43985431552026),(414,7505387856700126030729720984199195),(420,8781708621766947348622),(431,38690238179429178918953002),(447,216059672625224),(461,1085496717980590253),(468,11806492703664302792721),(481,3357685765020355543046),(486,1558304301049856011),(494,8634076146023963771018),(498,1630361895557636173),(501,1425423),(504,4722884447410435317786),(507,1071985919098724522),(511,1135039056150757441),(517,183624683593798),(530,16107839632),(531,14295900304),(533,27506272503542194532073478),(538,3473536),(540,4243161010154053894150),(558,7627107077052457967525339045756980),(578,24763383822),(579,119861331779735),(582,14564253847),(603,72846267003352858871840936),(605,136354006221005),(631,4722659249284775862294),(636,8590319638),(642,138553297944732),(643,8966117539351138853014),(649,61479310120983581885907971940762877992),(669,999917878961037335),(684,62476251402708055010567876863376916520),(685,316950432973831394361021521968),(687,36271648864101102147436584),(702,74962293209714411527602344),(703,74962256325246109491724454),(705,9187564047072390119593),(716,15906463915),(728,4722911480554212614192),(730,11437499272096421175318),(731,134705141162158),(732,122610243788823),(743,75264524673627467636146349),(747,1135037413930401963),(760,9335174024610325127337),(778,106115422855322),(801,37480832969660159670714408),(802,921139219441970303187357696050),(812,1080963428250927248),(813,824256591565283342),(814,9298262511619103187123),(819,8966189605742276354218),(820,1085494517279621265),(825,136904768684149),(842,3539072),(851,213856219643910),(852,13651153631026661179442),(853,216055242899462),(854,218254266155014),(855,213308745809960),(856,34456525915544702910005266),(857,222652312666118),(858,224851335921670),(859,224853617901608),(860,3449143),(861,37783101309046965024546833),(862,3514655),(863,3547451),(864,31133049948863736691679246),(866,8781708637711677890730),(867,216057524879400),(868,147885521977350),(869,13208332681419566800943),(870,3514641),(872,21543215118),(873,3514649),(874,157236001693743),(875,3416349),(876,100617059221639),(880,8590147598),(881,3547423),(882,33853944816841031007174696),(883,220455571390504),(884,3187043),(885,3186983),(886,3186987),(887,1004405532986228875),(888,218258695880776),(891,3318099),(892,32038452888361113923944458),(894,100617059246215),(897,106115154460719),(899,316946806048744545341571121166),(900,3186995),(903,62476312257366017395436919340032163912),(904,3383607),(905,16624574910307145563291670),(906,1400676115538296870),(908,3547447),(909,3383611),(910,576493741612089370),(913,1103484724587069579),(914,136355885244595),(919,4722659247634971279374),(920,3547457),(921,576491542320398358),(922,4206317070399232901192),(923,1441237651054665784),(924,14314966166514163875880),(925,4722776358269995270214),(926,224306009833544),(930,2744448),(931,3514703),(933,3187027),(935,4722848424660730306640),(937,3449175),(939,3514711),(941,3121499),(942,2842911),(944,3514715),(946,3431499767861029175324),(948,1288135606568878139),(949,7627097171416228316220263823319101),(950,37783396497502685851615297),(953,35063091988392191936053318),(954,1508763056686776390),(955,106115154428032),(961,2973999),(963,32342381650910975959195695),(968,111829918476942290041921591),(969,126457260597391),(971,9298276038912739868732),(972,576491542320398361),(974,287236849347309189185243791398),(975,35063092006408789468790858),(980,133605830336563),(982,1558304301049856059),(984,3449209),(985,3449191),(986,11806492703664504242205),(987,576519582350270546),(989,576529479028670524),(990,9003105606939157643476),(992,576522881690370096),(993,34154552728568326877552662),(994,576529479565672540),(995,3440768),(996,74962293209729256948105416),(997,28723617905),(998,8892402621749313249456),(999,1080969473349263407),(1010,86447494243329625943932975),(1011,1116992773347090489),(1014,117657945169943),(1022,9150404801458388541468),(1033,128105386942614),(1034,14832836817),(1036,109412398870107956040917039),(1039,117659959230487),(1091,1094495120471548102),(1092,95667176218673),(1093,1360113478899417105),(1094,3383583),(1095,2629919),(1096,1288079524361379857),(1097,2941231),(1098,136354877808745),(1099,38688024574640084908064782),(1100,1292603466162077744),(1101,157236270161942),(1102,783720353071489158),(1103,12550594707),(1104,12550815771),(1105,3088705),(1106,12482994203),(1107,1094503917638443206),(1108,119311441690777),(1109,3383599),(1110,13872496542763753201752),(1111,3506304),(1112,2842752),(1113,2351232),(1114,8590114830),(1115,3383424),(1116,121508585685149),(1117,3099395317540793450536),(1118,576527280542253112),(1119,3481959),(1120,4722884455657577693222),(1121,544999334170386520),(1122,15200693644017212915768),(1123,1094503914618134703),(1124,1089973376687399081),(1125,74962367014719950362837190),(1126,8966117539901095993546),(1127,119311240405195),(1128,71334740879533037279838348),(1129,1053928634199130136),(1130,29058351118),(1131,70374851567630),(1132,1058448728514674830),(1133,11142297321521979711530),(1134,11142675620042320863246),(1135,14899036262),(1136,37783101309035418944151566),(1137,7121285486199533068460),(1138,133603213631658),(1139,1441214007528063023),(1140,1292559484488859662),(1141,12282380311),(1142,108205613165563492789141574),(1143,8523395679932774555783),(1144,157236270161934),(1145,11142315338119512449038),(1146,1094477525801844870),(1147,34456378341592113233592338),(1148,11437526296992653131814),(1149,102815948292142),(1150,5132051341428937266602425405735062),(1151,100616455061551),(1152,1062978716488294539),(1153,1085496714558021771),(1154,8523395679932774670486),(1155,20334198798),(1156,166588562423822),(1157,157233853964302),(1158,9335151511013455913098),(1159,10537345088),(1160,1139543212648366288),(1161,1292559484488826894),(1162,216198623187353614),(1163,136904768675993),(1164,16175161566),(1165,9335137999664885547210),(1166,1121515068699803817),(1167,1121530463808848073),(1168,3481935),(1169,93693927983656080322551830),(1170,2744623),(1171,224854087524358),(1172,27808651491857247890653210),(1173,3416379),(1174,2580767),(1175,16913006721),(1176,707150362641645626),(1177,102814874558598),(1178,3481903),(1179,6369280803736230665563365718851643),(1180,1292563332980850710),(1181,1292563883072208918),(1182,2810143),(1183,396364600662245398),(1184,1292580925569687590),(1185,3099395317538511470598),(1186,2629760),(1187,70373106745392),(1188,2482304),(1189,4722830383871055749134),(1190,3547439),(1191,2810191),(1192,8781442908839042203787),(1193,1040432131183337622),(1194,139103053766856),(1195,3416445),(1196,136905573982361),(1197,1121529912374952103),(1198,136352328237113),(1199,869293696008708268),(1200,106114953126063),(1201,213310893555784),(1202,139104933011672),(1203,1135044011536818345),(1204,12550619187),(1205,102816283844747),(1206,12550815883),(1207,842269349062525062),(1208,842267148361449518),(1209,8781708627814328426662),(1210,1062978718233223343),(1211,16174817455),(1212,1139547611231699122),(1213,1094504467595583658),(1214,3416411),(1215,136352327803005),(1216,15503966383),(1217,1139547611231748312),(1218,2744607),(1219,16644055165),(1220,16644055153),(1221,9335137991416534663313),(1222,16644571265),(1223,1085494517078286505),(1224,972895731105456151),(1225,1044962120432017583),(1226,1040432130981970062),(1227,1134992872366907451),(1228,68723839205405),(1229,8486340029205837258813),(1230,8781492448434473517195),(1231,13208413754460270542886),(1232,128650578813027),(1233,116560246309013),(1234,14631010331),(1235,74962293218737005958398120),(1236,9335137998015349399721),(1237,576509136654090262),(1238,16644964481),(1239,8670811988390866944168),(1240,102816619372691),(1241,1085498366644265136),(1242,3481969),(1243,138553096110173),(1244,86745039725285669549088794),(1245,806214706070511642),(1246,4722848401019082522671),(1247,3449203),(1248,986391133134454928),(1249,1135037413930442924),(1250,76171219038350535755694252),(1251,8486484158686758821927),(1252,16040878255),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,3416435),(1256,11142315338119445266446),(1257,9150639008432972570679),(1258,100616455241779),(1259,71939720181062681064751242),(1260,11437445227251558137903),(1261,1116998270905163831),(1262,16174817449),(1263,13208332681418425950255),(1264,3121467),(1265,1071985919098314891),(1266,1071985919098216587),(1267,4722848400468722704410),(1268,9664725018),(1269,106113140785178),(1270,16980344949),(1271,9335052420824927125704),(1272,8191340775256492564627),(1273,139102986346675),(1274,9664061455),(1275,3481963),(1276,1418692713071067178),(1277,13355929156955450859567),(1278,3416427),(1279,1103514963975757970),(1280,8781438401940410212494),(1281,562985691509047338),(1282,1085497268072218825),(1283,614091106047889049211570069672),(1284,14020088508102268911676),(1285,157236001628185),(1286,1094495120404332698),(1287,13577366650333239574576),(1288,7084252354570109820987),(1289,999917328870465671),(1290,121510599164104),(1291,999917328870744214),(1292,999919527894032538),(1293,74962293218737005958660296),(1294,134704738697353),(1295,119311240364231),(1296,8634112159971199967296),(1297,16711876713),(1298,1914089222441615402),(1299,1914056233065988110),(1300,17833685210871661313736710),(1301,69955552220664109067963232467118645286),(1302,1094477526070509718),(1303,16712106089),(1304,8966176068551893532811),(1305,139104060383445),(1306,8855504605810728960144),(1307,8191322754810400415879),(1308,133605831188693),(1309,1121530462063894697),(1310,118209782145162),(1311,157236001456153),(1312,1094498968359362743),(1313,100617461899411),(1314,3394610777814538313753),(1315,76473745654669620723523789),(1316,563016481593032760),(1317,576511335945879578),(1318,19194404881),(1319,1071983718934585510),(1320,1099011915513651410),(1321,1292566082363932698),(1322,3210003717241516040217),(1323,8634076146574324023500),(1324,8929309627844050870438),(1325,1441220604597829661),(1326,1053945129088696492),(1327,76171219038350535756062928),(1328,8892402629997260972201),(1329,13356005721448725102666),(1330,9187564047074940551344),(1331,1085498363892015185),(1332,481935743770664974),(1333,134702725243050),(1334,157234122432534),(1335,8590319642),(1336,35063091961364546388115530),(1337,1099011914909311159),(1338,8590147606),(1339,8590114833),(1340,4243161012903637884942),(1341,1085494518957400233),(1342,1035925232752582790),(1343,3408000),(1344,576493741612023834),(1345,563016481593065532),(1346,576529479565672508),(1347,70374851567638),(1348,576517383058546710),(1349,69521204589670402100478086),(1350,100616656593031),(1351,9187577559523492823249),(1352,134702188167317),(1353,576509136654090295),(1354,8966176068551625236614),(1355,576493191252230170),(1356,999917878962176135),(1357,12953395367),(1358,8486502191785355919560),(1359,563012083009781840),(1360,623996742240588306150480822446),(1361,1035928531555958952),(1362,157236001693722),(1363,576527279736946744),(1364,13208413754460270772294),(1365,14161469587),(1366,136904701575337),(1367,1121529913046130869),(1368,15772475614),(1369,1396163716999209010),(1370,8781695141208057913558),(1371,1121530463808970968),(1372,1139547611231781084),(1373,11585037213481465954351),(1374,1080992019110232231),(1375,76171514204273412018700455),(1376,1121529911972389045),(1377,1558296054712582203),(1378,8670969634721743126733),(1379,896342341883292443312474710090),(1380,9298276039463033012434),(1381,8892389112049741201553),(1382,43985431379982),(1383,12322934004626560786446),(1384,8191340772507713495179),(1385,1139544312226996437),(1386,8781713157805590659276),(1387,4722780864068645773341),(1388,11677990938),(1389,981878737481195666),(1390,1121528814205984976),(1391,19193348113),(1392,11806425149669825175577),(1393,12282380423),(1394,14161502355),(1395,12765989170000037634130),(1396,6899883994675963191378),(1397,563012083009585200),(1398,91276150149420264703877134),(1399,1089998115900416169),(1400,1414163272303001629),(1401,1540287703315832914),(1402,19193315345),(1403,13651712129607257440306),(1404,1288079527045947421),(1405,133605831123122),(1406,40686628061198),(1407,16175128798),(1408,76171219038350535755956428),(1409,1292583126337929242),(1410,1842129483595890698),(1411,9187573055923462799573),(1412,1558314197728321565),(1413,70373106712624),(1414,576519582350270493),(1415,133055739748507),(1416,76171477315273469722001586),(1417,576510784042360857),(1418,186368428949510),(1419,8458366497383761163934009743867930),(1420,2454453832017956928785391987032082),(1421,43985431379985),(1422,4722911482202137485337),(1423,132504104435864),(1424,76171514199766513923891408),(1425,12282150963),(1426,139102986543307),(1427,100617260769449),(1428,999920078252826651),(1429,133603213631642),(1430,70372435378201),(1431,70373106745400),(1432,58334618791483237852192782),(1433,10552618593926716547119),(1434,76171182144862937690120394),(1435,76171292834334579537576138),(1436,73148498426729119549366446),(1437,8781442908838840983698),(1438,55313079023715458633654320),(1439,1666466560019808338),(1440,198463056855046),(1441,8590147601),(1442,34760602292582301121052759),(1443,9298239962829606625341),(1444,1288135606568181777),(1445,70374582853646),(1446,10134487087),(1447,9335174027361318961352),(1448,8892402629447505019053),(1449,68723839295536),(1450,13577380161131920097297),(1451,8781708637711678005421),(1452,8781713157805590683853),(1453,139103053611165),(1454,200664362090536),(1455,139104059891867),(1456,73148203422957272563351750),(1457,5111783787106347402141972267663531),(1458,1085494518957662409),(1459,119857237680263),(1460,9187550532427432255689),(1461,1085498367919333575),(1462,1085498367919333552),(1463,128107668996300),(1464,1094503917571096749),(1465,133603213394067),(1466,1139544311555875029),(1467,1139544311555596466),(1468,8781713157805120503947),(1469,1378133375638200343),(1470,1085496717980950733),(1471,8929296117045168758982),(1472,8523395679932775022793),(1473,15973703895),(1474,9335092954321689174215),(1475,8966104026352293486731),(1476,8670960626972128403595),(1477,10589300351865197027342),(1478,233659844657166),(1479,4929197529087751719825630267678833),(1480,1071983720075436198),(1481,9335146996966924705946),(1482,120409074057373),(1483,8966180598543021744346),(1484,9335147005764091469994),(1485,8523395679932774531207),(1486,968390481809039495),(1487,76473450479736795956920521),(1488,1139543212648243401),(1489,1396214294534086678),(1490,1139544311555645621),(1491,626471110903657165626373988556),(1492,102815746990219),(1493,129205166907531),(1494,344407132515148118647215148768832901570774),(1495,1540347076943732806),(1496,8633918497494803005611),(1497,129205167038618),(1498,8929224050653896777929),(1499,1666466566462398514),(1500,1292601818639646749),(1501,10134487054),(1502,139104395952333),(1503,599233709365912283561411625098),(1504,599233709365916789913845137612),(1505,133603213631654),(1506,9335043363591919697976),(1507,121510733349021),(1508,71939646596776408078729384),(1509,1540294300318351379),(1510,132505379938449),(1511,136903762043084),(1512,136903761952921),(1513,136905372786904),(1514,136905372664009),(1515,139103993299117),(1516,1139541013624946888),(1517,11806492736650255753272),(1518,9187519002281499877529),(1519,1441220604597854256),(1520,139104932921525),(1521,139104932823221),(1522,1089973926376145066),(1523,1090000867967975594),(1524,18438258805648117498970122),(1525,576524531696156754),(1526,842273746773524627),(1527,842273747176325274),(1528,972895730300797011),(1529,102816619602074),(1530,10402922518),(1531,136905372663977),(1532,139104932995265),(1533,119311374540951),(1534,11143121550622532689934),(1535,12618090917005437370455),(1536,136905506881717),(1537,129205167079597),(1538,1094498968963309715),(1539,9335174031210750632136),(1540,16980541549),(1541,157233853972505),(1542,1067475172176052429),(1543,9335174031209609765079),(1544,1441220608355999797),(1545,8191340771957957787802),(1546,1121529911972421813),(1547,139104933011692),(1548,139104597450925),(1549,76473745663681218024734920),(1550,76473745663681217957617864),(1551,1062978718233084003),(1552,8966153550553756844200),(1553,9187573052624927908041),(1554,819738705199775883),(1555,9335174031211019157681),(1556,76171514199768713013887148),(1557,29059407886),(1558,136903694917813),(1559,139104932790485),(1560,134702188298408),(1561,1139547611365736648),(1562,139104597401773),(1563,119859250946183),(1564,8892389112049942503569),(1565,9335169523761758757043),(1566,999917328065019987),(1567,995415378108162204),(1568,1842034374364004401),(1569,157236001693710),(1570,34456489031063754745643026),(1571,111230362982079011971014764),(1572,36272091640008665385730100),(1573,121510599155912),(1574,8966117537701804040339),(1575,1121529913046376658),(1576,1121529913046393045),(1577,1139543212648243404),(1578,1288079527045980215),(1579,1085497268072095913),(1580,1094477525197996179),(1581,190767012429838),(1582,17531416866987303042629638),(1583,13355924648406880313355),(1584,74962256325246109492125894),(1585,34760233285634986286137366),(1586,9298262516566905512115),(1587,136905574113449),(1588,1080994218402029740),(1589,12618662937388286410774),(1590,12618090910408166268998),(1591,1094477524124123270),(1592,9335174027911947329752),(1593,139104932790453),(1594,9335174031760506552529),(1595,508965587872096273),(1596,623996742129952883202726486144),(1597,252231819058159630),(1598,139104530301109),(1599,2974031),(1600,4612167953617241980942),(1601,11678179456),(1602,1139544862251368625),(1603,1581105),(1604,1135041812513890484),(1605,1135044011537268916),(1606,12765561280206010277917),(1607,931005870027791523546487750760),(1608,32038674276311596202786826),(1609,102816082509963),(1610,5132056293794258397812073830940828),(1611,8781474434036165386382),(1612,1058448728716075162),(1613,963872585308897408),(1614,8781519470032237764750),(1615,14020966716625669070901),(1616,1747432393037717551),(1617,222657211752454),(1618,11806492703664504217625),(1619,1819489987075645487),(1620,120409073991837),(1621,133605831155925),(1622,8781442908838572466311),(1623,129205167055002),(1624,1094503917571219669),(1625,8892402596458196713614),(1626,34457448275268036261675048),(1627,8781695141208057569449),(1628,133603213615274),(1629,8670987650769452613770),(1630,139102986313901),(1631,1049465169229701254),(1632,1121529913046163637),(1633,1040428282691272873),(1634,12550750355),(1635,157236269916174),(1636,136903762042904),(1637,977399328853729337),(1638,9335052420824927109274),(1639,837769592356388891),(1640,1896072624640639014),(1641,8191340772507713200275),(1642,1103514961828012178),(1643,8191327264457341853834),(1644,9150670557827942441133),(1645,13356577678601401155658),(1646,114912589840528),(1647,98416425255046),(1648,8966135548799832473746),(1649,114852675792886373519163437),(1650,8486502191235264069766),(1651,69521425968616430548181126),(1652,1094498968963571890),(1653,1094498968963571893),(1654,18438037404183536125165574),(1655,73450582456316567458594962),(1656,16175055023),(1657,127005875363990),(1658,8892402627794479456427),(1659,71939609680754869359984774),(1660,128646820257835),(1661,136355549855849),(1662,128655343083563),(1663,1135039063399309484),(1664,1071959527463968938),(1665,1040449725651321031),(1666,623996742166805838954975682743),(1667,13873068499916429254744),(1668,1139543211641569480),(1669,1139544860774793372),(1670,13651113095330943262802),(1671,75264598447077018861682856),(1672,576487143736950822),(1673,11437499272096421175334),(1674,42041866003515495376106062892760490134),(1675,16174817453),(1676,1049460773398061206),(1677,1360113478899384337),(1678,8670987649669068832938),(1679,11437765008663691845682),(1680,76473708752175372957081754),(1681,1071983720074961031),(1682,576486593645559822),(1683,1080994218401956011),(1684,1139547611231699154),(1685,8781690634855624401031),(1686,4908892835657731691631724427624587),(1687,837769598330101899),(1688,1103482526166810671),(1689,134154512908402),(1690,9187564047074940698790),(1691,139102986543277),(1692,106114953126033),(1693,13651113095330943262770),(1694,9187564047075276095689),(1695,1071959527463968941),(1696,1139547611231772898),(1697,1139544861110395091),(1698,70372435550233),(1699,211692274780913678),(1700,1504258906229702670),(1701,1139543212648366256),(1702,126456051392551),(1703,1139547061408850093),(1704,463919145969459214),(1705,10469466139),(1706,1139547061408858292),(1707,842272098110234792),(1708,38688024556629534756249614),(1709,824256600088977543),(1710,1085464278964977830),(1711,8781690634858845749382),(1712,8966189605742276296870),(1713,8966189605742343676070),(1714,1071983720075149383),(1715,995415378779332754),(1716,71937949244090909535092874),(1717,9335169526511208620205),(1718,9335124487216131694765),(1719,1139539913509036205),(1720,102816082665626),(1721,15772401839),(1722,1099011915781652655),(1723,9335147000263848943789),(1724,1085494518353567920),(1725,8818512056613516525702),(1726,968374537145409671),(1727,73450730043779953600913542),(1728,183631797108750),(1729,1121518367436062921),(1730,8670987648018593210506),(1731,1058473471284658342),(1732,102815948316811),(1733,1139544862318518449),(1734,16175194339),(1735,8486321992267675230262),(1736,102816216883354),(1737,8966104026349072146571),(1738,1139544862251368620),(1739,76473561182699992212930731),(1740,8781708649256550097071),(1741,67103352950441142543122578),(1742,8781442908838773792903),(1743,6494042137350181625991),(1744,15906709713),(1745,127005875372207),(1746,1004399485672153223),(1747,1004403334030155942),(1748,139104060317896),(1749,1080992019110371495),(1750,1121530463741853863),(1751,9003105606939157668054),(1752,1067475718978773158),(1753,589330187723269991831885406374),(1754,13577348635934797389872),(1755,134705611301043),(1756,139104396075228),(1757,76473745663672971284521112),(1758,1121528814205984944),(1759,139104932954293),(1760,1004422028345139366),(1761,139104597450987),(1762,4722852930459850465327),(1763,1139547610761887925),(1764,1558304301117038618),(1765,9187564047073665196177),(1766,13355929156955920621615),(1767,1094503917571219657),(1768,139101979648157),(1769,136904701575369),(1770,2842927),(1771,981896331680506002),(1772,16913465473),(1773,136349643120727),(1774,128651249983597),(1775,133605830836307),(1776,136353804386393),(1777,134702456807590),(1778,100617260367919),(1779,76171477220698975918022784),(1780,122058744127655),(1781,8597218688323234226386),(1782,12953444525),(1783,1071953480082833547),(1784,1089973376687440038),(1785,1071984816164249742),(1786,76171514199768713148104873),(1787,9298276039463032750258),(1788,127557711364185),(1789,8634098642579275219111),(1790,842269347921715334),(1791,1103511113872875695),(1792,1085473625149415592),(1793,132504104632497),(1794,119311374590104),(1795,13208386729564038815782),(1796,71939831077705953421156518),(1797,13208337187767973240879),(1798,119860794843274),(1799,8486502191231237406803),(1800,73148498426729119549341864),(1801,1135033558256771143),(1802,69521425955105635021537414),(1803,10537345040),(1804,12282093703),(1805,9187577558970112794791),(1806,73448995856160252103032966),(1807,9187577558970112794774),(1808,71939794188743396533059756),(1809,9664602193),(1810,1121523862846480534),(1811,76171182144862937689718954),(1812,9150639029324163661929),(1813,1630361895557619754),(1814,981870491076845706),(1815,8892389086209204658342),(1816,128103306305670),(1817,121506437988496),(1818,102815746875531),(1819,8228225254555254980759),(1820,1053945129424298158),(1821,118209782366361),(1822,139104395952301),(1824,1139547061408899245),(1825,130304678707373),(1826,8966153550553756868782),(1827,842273747646120104),(1828,1135041812513841332),(1829,9298249016208954138736),(1830,106114617532583),(1831,7121285486199667286183),(1832,9150404784419448447030),(1833,12953444521),(1834,981896331747737756),(1835,113643749955257346237980728),(1836,129205167063215),(1837,1094498966211616915),(1838,1099011914909573335),(1839,1094495120471548039),(1840,224852074258438),(1841,8191345281055143190685),(1842,8670969634171383144587),(1843,1085463728873414798),(1844,7121285486199533084817),(1845,842270998262898835),(1846,133603213631623),(1847,842273747176325270),(1848,842273747176317063),(1849,9335169527059689398427),(1850,8191349782456284315798),(1851,76473708765688922161709228),(1852,70730720759141332610760839),(1853,995407130629849244),(1854,139104932831445),(1855,16711819465),(1856,8781474434036232470663),(1857,102816619511955),(1858,1058470170803429546),(1859,8670987630975357599883),(1860,76473708765688922161709233),(1861,5132063721132225743663878423109806),(1862,76171182144862937689759914),(1863,118209782366355),(1864,127005875388591),(1865,1040434330542112918),(1866,71939609680763665520074886),(1867,12953395246),(1868,601692661014597148005957599258),(1869,9335174016363987919017),(1870,9298280542513910939817),(1871,71939166783244619765596315),(1872,9298280544163245916340),(1873,9187564043226113040535),(1874,1004423126850265222),(1875,70373710807054),(1876,1094495120404078731),(1877,3039360),(1878,576524531696025650),(1879,100617059377302),(1880,70374851567633),(1881,9335137999664952443056),(1882,1292596872448065586),(1883,34759975017706603029930001),(1884,119857236893723),(1885,1288149350664855566),(1886,544997681681326127),(1887,139104933011688),(1888,14630608971),(1889,1094492919233421465),(1890,72846340961487379959759016),(1891,1139543212648317098),(1892,75264524642109965081100456),(1893,589328978649876424613101191302),(1894,837755298705260571),(1895,8486186851289478258711),(1896,3357573160184586780686),(1897,3800277003555106373649),(1898,569508638730345755353794609199),(1899,2951812344557387202574),(1900,3357573160184586780689),(1901,9150620988537844391975),(1902,1288079525166833681),(1903,3948013091778749390865),(1904,1085495069049110694),(1905,1094495120403939478),(1906,1094502817254269082),(1907,1094495120404390089),(1908,28455182449),(1909,76473450479738993033724076),(1910,183623408468015),(1911,1396163716999208998),(1912,6125438744705404038538038238920710),(1913,8781447412438468468878),(1914,11806492730053185994799),(1915,11806492703664571342873),(1916,1080983767806246939),(1917,11437247068317056942099),(1918,138554573168781),(1919,118207768879242),(1920,134703060787329),(1921,139104664068210),(1922,222654258888719),(1924,134702725259445),(1925,136905640812658),(1926,26391433494550),(1927,1099011913835569335),(1928,106106026508310),(1929,19193520150),(1930,8191327264458147258515),(1931,10200997911),(1932,563012083009323025),(1933,8744797145060078903469),(1934,8781442908838773768327),(1935,157233317101585),(1936,601710797078850408706309669009),(1937,1630397080600928330),(1938,1679904787778666545),(1939,98967926202513),(1940,297140974715081595626671513649),(1941,8781708649257690808459),(1942,127005875183751),(1943,837770148085809267),(1944,102816485187731),(1945,102816284008587),(1946,842259452384067718),(1947,8781708621766947094667),(1948,1914089222441812010),(1949,213858971246598),(1950,136905574195431),(1951,4612203994514123972650),(1952,1085466478122492072),(1953,132503232192687),(1954,8892402629446632841386),(1955,576510784109502514),(1956,1657386792259166225),(1957,8966135553199758000274),(1958,1035927981732978822),(1959,4827792911429812183138106617438374),(1960,173174826385422),(1961,62126769537071),(1962,213858702778378),(1963,9335137999660925690013),(1964,66524816007216),(1965,4722875425365692727313),(1966,1049465169229701263),(1967,69520355913327376944447633),(1968,7626800101776549144912080545464376),(1969,176475307458585),(1970,76171514087164425658622131),(1971,162181455118376),(1972,136904768585881),(1973,1121528812057993369),(1974,76473229064760865743806621),(1975,139102986281131),(1976,139104933011676),(1977,13872496542763753201720),(1978,157233853874183),(1979,563012080190840879),(1980,891425031574052344718489354278),(1981,8892402621749917253808),(1982,1067482319538315442),(1983,767614100285683728870908674075),(1984,8486502191235264340118),(1985,111225898334040836727963696),(1986,2176950012070290743302),(1987,9298276039463033053394),(1988,1139547611231772903),(1989,139104597270728),(1990,11142099159290017587238),(1991,950361788171845811),(1992,4206317070396749398031),(1993,139104530170069),(1994,1085497268340654256),(1995,1139543212648169648),(1996,1089998668676251814),(1997,73451025250240728497700998),(1998,1558304301117038651),(1999,8781713157803979694253),(2000,1071985917487882413),(2001,11585037196439035723823),(2002,132503232192657),(2003,6368958884011645846577117779017768),(2004,1085473075192242328),(2005,76171514204273412018692263),(2006,9335137999664952516784),(2007,626472924403067052012930293960),(2008,1135026965348057115),(2009,139104933011613),(2010,9335174029561080225960),(2011,1139547611030438069),(2012,576522879072927791),(2013,1139544311555612853),(2014,1135028616763703505),(2015,136904701452441),(2016,576519582752784426),(2017,1010267275345448851108805279782),(2018,1612345848116297801),(2019,157236270161967),(2020,11142315338119512449041),(2021,2398310943704054120463),(2023,12281241623),(2024,133603213631638),(2025,70374851567663),(2026,8781708622316568699019),(2027,75264524651099022461124785),(2028,200662080110598),(2029,216198623187353617),(2030,16107184253),(2031,9298280542513306984598),(2032,8855491099955487432747),(2033,1004403334030155911),(2034,102816082534539),(2035,1121530462466654360),(2036,770141377353924622),(2037,8781438404139701903502),(2038,130304678666394),(2039,8781492448434943303822),(2040,166029477404714),(2041,8781442908838840901771),(2042,1139544862251368629),(2043,589329584920792334981152489639),(2044,104576326562183575138156550),(2045,166029477404710),(2046,9335169514413695025309),(2047,4722659249833927589905),(2048,76473745654664123098030253),(2049,9298212957725321977899),(2050,8892402614602017669289),(2051,1121529364297031849),(2052,42041866005990771028660504276531085462),(2053,139104060399773),(2054,111829881506892948957519927),(2055,216198623455821838),(2056,9003105606937009897652),(2057,1121524414548639913),(2058,11437823592292419944470),(2059,136905507012789),(2060,9335174031210079535255),(2061,601710798849949524908637053062),(2062,284752506234715910802440798214),(2063,1139540463063883979),(2064,12802616916633994494044),(2065,1094475326778589318),(2066,98967926169768),(2067,128105185681579),(2068,108203104088588605979025455),(2069,1085473625149415596),(2070,235859875168270),(2071,74961592138866218084008086),(2072,12953264156),(2073,9335174031211019157671),(2074,4722911480553876947000),(2075,157234122432526),(2076,1035934029449674926),(2077,73451099055230870277775534),(2078,1058467421017710749),(2079,869297544702034070),(2080,623994626362167588360891498665),(2081,76171219038350535688724649),(2082,623996742166850879349765660855),(2083,981886983817609243),(2084,1080970025589129360),(2085,623997044361407791257596911796),(2086,7505115550093248009750285254524978),(2087,1139544862251368641),(2088,1288149350664855574),(2089,4722929496602325114972),(2091,1058448728246075526),(2092,26391433527322),(2093,15503966254),(2095,896339318646545811890508259356),(2096,1139543762806513837),(2097,130304208887976),(2098,76473265989756617965813928),(2099,1053939631262097546),(2100,73148203436467520950984854),(2101,132504104632492),(2102,8670811988390934077609),(2103,12953296912),(2104,842273747645841542),(2105,106113408557071),(2106,74962256293718160435437736),(2107,1179663),(2108,16175054894),(2110,1062978719843737770),(2111,131953073455153),(2112,824257699600760999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570574,get4 s2570574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3a578c36515e1 0x379c0978c791a0a 0x4bc4c0886f10d2 0x1f644448f18971f) (w 0x64c437886710d2 0x2e3e5c7812f1562 0x9e6419827910cd 0x28f25c0cb81070d)) (q (w 0x26045c74c799bde 0x26c470412f825e 0xc5c07e8f1291c3 0x1af44e7861d055e) (w 0x22bc53f86370a22 0x205c432886b10ce 0x2e3e097891910de 0x21b2682c91910cd))) (q (q (w 0x2e3e0978aff171e 0xabc0a58ce910ad 0xd9410289bd1502 0x20cc437880510ce) (w 0x1f4a71fc8170a36 0x1f4e41887ff1122 0x41146f389191c7d 0x215a448cb8f025e)) (q (w 0x62476e81411dc6 0x22bc45a86bd01fa 0x64c41987d90136 0x2e3c82288171122) (w 0x6fa448c12f1bce 0x1b1c47b86f30002 0x95c11982e703be 0x8144798abb0686)))) (q (q (q (w 0x1b6c36f892b126a 0x2bfc448400182aa 0x4be0978cf1025e 0x2a448c24f102d) (w 0x48c7af81971756 0x353c81f8121024a 0xdec09788911d16 0x2e3c81d8698971f)) (q (w 0x379e4ee84b6971f 0x1bc1894b8f971e 0x391c744834d1c9e 0x4bc5c782910516) (w 0xa44836406f86f6 0x2e3c0378d4f135e 0x98c18a406f825e 0x1bc34c82d511ca))) (q (q (w 0x2a8a037cb8f12ee 0xabc55d4313964e 0x2c9e6048db4935f 0x36525c7cdb304cd) (w 0xdea6a7c25f1bc6 0x25841bd4db3852e 0x393e28d8fbb1c7f 0x1a6276ecded0351)) (q (w 0x3b740d3837b1a9e 0x4bc3bb806f1192 0x35cc72787771ae6 0x29da037c12f0eee) (w 0x277447e477781fa 0x4bc1278b4d1a2a 0x205a127c81700de 0x33c41274d159e26))))) (q (q (q (q (w 0x2ac4745406f80de 0x127a127c06f025e 0x35dc29c8a3d0c46 0x1cc113890d1122) (w 0x93c16a88e5069a 0x4bc0378ab10d32 0x13e47e78256825f 0x81434a894d015a)) (q (w 0x3f1a127c8171066 0x237a000c0ad0002 0x1bc290812f049e 0x1bc57f806f1302) (w 0x4be1698e8e80df 0x37f2127c92d1f8d 0xd2a29cc12901ca 0x2246723831504b2))) (q (q (w 0x3aa41348b3b1b25 0x24360578f3691bf 0x48c3178469205d 0x353e2258c4d05ae) (w 0x35de06880810331 0x2fba6c9c46d0c5d 0xd325f7c34f042e 0x3c9422e4dfda0e2)) (q (w 0x393e096902e88bb 0x3a2e2f182211e55 0x137a747c4430c5d 0x2545dd4f0789f6) (w 0x3c962f1890c9e33 0x114c1c184611c29 0x234e46987dc9c2b 0x3392733c0af1ccd)))) (q (q (q (w 0xcc41d44e159c2a 0x36061e38d808753 0x3baa795cfd3102d 0x7041334e419c82) (w 0x336279bc5df052a 0x324c6fe4cd98b86 0xebc1d9813e9bfb 0x15cc02483be8767)) (q (w 0x23de11688f68093 0x38aa72dc0eb1cb5 0x28e42804f5f8a22 0x3f3e21b901c9f9b) (w 0x3b8a6efc2af1bbd 0x2c8c1a0501d8246 0x5940bf502f8e42 0x411610e8352a077))) (q (q (w 0x6a2747c64d1d1d 0x112c319495192a2 0x34b282ec2d720ab 0x1372696c00902d2) (w 0x48c67343d387a6 0x41b61d8839e99cf 0x17ba1e9c3d314ad 0x7ec5f3507b84fe)) (q (w 0x1dce2888772a107 0x23e2842cc870bdd 0x111452b5087836a 0x118452b5089870a) (w 0x20a48438872a117 0x42366818886a10f 0x37d2847c5631569 0x3b242b18ee103da)))))) (q (q (q (q (q (w 0x38e07180f89dc3 0x2072848c5bf15a9 0x1a6c441509393b6 0x372443150958d42) (w 0xfd41ec509790fa 0x42664588dc887b3 0x220284dce090c19 0x205a84ec69b0d3a)) (q (w 0x327604a80ad193a 0x1d7484fc1550989 0x109c7de50a19136 0x1fc47608a44a147) (w 0x29da522c82310ce 0x2b44a550a58206 0x52c1b28928a14f 0x2822855c3c72153))) (q (q (w 0x1ee42c58dc90676 0x22bc45b89f70ec2 0xcee2d6869d1dd2 0x2172856c09f1dad) (w 0x26ec74c4f9d9f3a 0x42aa857c14b1d33 0x55474c50ab840a 0x3d8e7b18ef69d33)) (q (w 0x42c61c083830a01 0x10a4458c8b1213d 0x24bc2738e98a167 0x6d46924e9986b6) (w 0x408e05890229a4b 0x2e5c28c84011f99 0x3a6674c88409f9b 0x215a3e6c3fb0f99)))) (q (q (q (w 0x2c1c7de4e999d32 0x42644334fbd9642 0x1b8c56f906ea133 0x219c6e48763216b) (w 0x205a85bc15509ce 0xaa414c87d91f92 0x42dc2824fc984de 0x10043e450b99d32)) (q (w 0x3f40c650bb87f6 0x42f61c484090936 0x42d60aa90b50d29 0x42fe1fa8fa10f99) (w 0x3a64860d0b50a09 0xa7c60081a8a187 0x43162ed87cd054a 0x1404863c46d0ce1))) (q (q (w 0x430c4c390c5a18a 0x2a2a4c3ce992172 0x215a85cc00701ce 0xcea4c3c86f130e) (w 0x1ea4341433b878e 0xd9485747a98682 0x219c19d8f9ca15f 0x139c84e8a7f12fa)) (q (w 0x210219dc857130e 0x112c16d4f9d86b6 0x2a74214909ea187 0x29fc4be90b109ce) (w 0x261c84e833b1f9a 0x219485e8aa8a193 0x10a41e08b350a1e 0x21a40aa84c5098e))))) (q (q (q (q (w 0x1b8c27390c90d2e 0x1ecc53f897d0d2a 0x427419d8fcd0f8e 0xcee42b886d130e) (w 0x19c431a8f9d0d05 0xcec2738a7f12ae 0x1a0c31a86708677 0x16b48108dc8966b)) (q (w 0x28243ad8dc89f3b 0x1a7434f88468eb7 0xcee4c3833b2043 0x42f6336852f0c55) (w 0x143c35f89af0c59 0xf1c6e487870ec6 0x5544f4476382aa 0x3f74860833a8f0f))) (q (q (w 0xa245a9433b930e 0x21bc19d8856930f 0x26be84a88848677 0x3dea6eecddd10d1) (w 0x42dc42b50958bb6 0x3b6285bce990a0a 0x1694137881703f6 0x176c84a8cf10fb2)) (q (w 0x42d434e88690326 0x100485b83f510ae 0x119c282850107f6 0x298a76cce990676) (w 0x3f1c42b50c1878e 0x94c38286bd2193 0x9bc14c8817015a 0x1a7485a5095a12a)))) (q (q (q (w 0x3a6484a885710d2 0x100485b85a503f6 0x42c428088151896 0x119c76c86970a0a) (w 0x202219dc86f0676 0x29fc4be87b7191a 0x28de1cb8a36991b 0x2b0a74cc7b710cd)) (q (w 0x18ca76cc8671d82 0x126484acce101ce 0x29fc4be8ed8a16b 0x215c4c690b789ce) (w 0x2c661928b18a197 0x43362df85db16d9 0x4334434889508b9 0xdd41bc835504de))) (q (q (w 0x140a22ec86d0cee 0x2e5c28c840116ea 0xdd41768b18a19f 0x1cc406b822d02e6) (w 0x1c7454089470dae 0xd6453f869514ea 0x5ce30984e7100a 0x2e5c34390b314a1)) (q (w 0x45a176c33b09ce 0xf2405483250666 0x2b0c478845d01b2 0x1af439887af213e) (w 0x1a5445b8a7512fa 0x2d6c1768a7f115e 0x21b4420815502e6 0x184c2738473131a))))))) (q (q (q (q (q (q (w 0x5ce42b90cb0676 0x427a176c381187d 0x2a1c3b080fd17e2 0x193c0d4445d915e) (w 0x294656b88048daf 0x2b5e19d896502e5 0x1d8e433876310ad 0x2c662738cf1102e)) (q (w 0x35d25cbc4e70ec5 0x260434c8a9d2186 0x26b40378b97102e 0x2b5c58c8ff5066a) (w 0x430c3154b978676 0x260434c851b1aea 0x2e065c0851a97e3 0x30fe1c183810c56))) (q (q (w 0x42da5cbc2ed172d 0x42ce58c8d75935a 0x143c8598dc510b5 0x2fc416d88170c5a) (w 0x2c647fa89ad00de 0x16ac5ad8c3f0896 0x2b5c19d8b970d16 0x38043e64b19866a)) (q (w 0xdea5cbc5dd18ae 0x2c643278bf19c06 0x13e261fcad70676 0x260440b8c57935a) (w 0x371624c8a9d01fa 0x10a442b89ad1919 0x30fe61f84e71b8a 0x30fa5c0cb812169)))) (q (q (q (w 0x33e440b4c3f85da 0x25f484f8856991b 0x6d464682570dfe 0x205c4328823015a) (w 0x22c267cccf116ca 0x33e4458c857135a 0x139c5c084290c46 0x2d6c27f864d066a)) (q (w 0x2e0658c833b187e 0x6a467cc29f0c21 0x2d9424a8deb075a 0x427c0aa8c5a9b8b) (w 0x2b46e2842910ae 0x277440b88fd01fa 0x1a644d68d8d19e2 0x30fc5ad8b8100de))) (q (q (w 0x139c58c86870c9e 0x33da47ec33b15ae 0xe545c8849d0056 0x294258cc5e10a32) (w 0x2a742148857135a 0x139c48c82ed219e 0xe1a5c0c33b11fa 0x16fc2ed8ba7173e)) (q (w 0x554056818c973f 0x3f442b88af0d7a 0x2e7c4d688170932 0x35cc5c084ff09fa) (w 0x427a5d3c8fd0676 0x10a44584c3f8ec2 0x13fc27e8b9f174e 0xcec47e84e71702))))) (q (q (q (q (w 0x193c5cb85029163 0x1f22326c64d0d0e 0x23f686785bf1b52 0x1a2c152829f0dad) (w 0x2e062df90cd0daf 0x55405681030319 0x19620c6c8230fe2 0x286a5cbc37b0326)) (q (w 0xbb4343864d1b52 0x139c4bb88170ec6 0xcec47e833b0d2e 0x35d442b464d85da) (w 0x331c0178c9c91fb 0x2d0c371839f0fb2 0x26b4402869508ba 0xbb434b84e702aa))) (q (q (w 0x2b5c32688fd219e 0x117642b88b10676 0x2d6c5b6826f1da1 0x32343b180ad0d0e) (w 0x1a5c4bb881709ce 0xcec4588ad708ba 0x1d8e5c08b5a8c9b 0xcec3b1864d10ad)) (q (w 0x1e1a326c45d15ae 0x2b5c22e8193135a 0xcec4b288570c9a 0xbb486790ba88bb) (w 0x1e1e3f383788c9b 0x7740d4829f0af9 0x27dc32789fb0c86 0xd841ae875f1a16)))) (q (q (q (w 0x10040a589291b92 0x20146468ec107c2 0x205443382ed0a06 0x19dc2738cf1102e) (w 0xcec0b9845d08ce 0xa6401c435d8bd2 0xbb428184bf0f9a 0x1174233835d0d2e)) (q (w 0x1d740c6435d82e6 0x63667888171db2 0x6a21b0c5cd19f1 0x63428d89dd1f76) (w 0x3f220c6c4e715fe 0x1a5c4d98ed91baa 0x20541dc8361031a 0x13fc43388a9070e))) (q (q (w 0x117423384e706ba 0x6366ba833b02e6 0xd7662984ff0c99 0x18ac387850f1f89) (w 0x18d422c87af0f66 0x10a446188b70f8e 0x2944432889507c2 0x184c27390cf0a06)) (q (w 0x21b423384a10cee 0x6341ae8869135a 0x421222cc33b08ba 0x18d43ca868b0b56) (w 0x219444a88c3116e 0x21a422c8b5b1b9e 0x634436835d135a 0xcec0b9845d0942)))))) (q (q (q (q (q (w 0x119c685417390ae 0x11740b9833b0c8e 0x5cc258833b16b6 0x40c0ae417388ba) (w 0x2214351884c831b 0x18d4563433b92fe 0x29fc82987b713fa 0xccc3f7435d878e)) (q (w 0x117684e89ae88b3 0x1f4a387c1491815 0x20c441e87ff1772 0x21e477c8c808ebb) (w 0x22160568a688fa7 0x20723e9c09d0fa5 0x22c605688431a4a 0x42c42338b21097d))) (q (q (w 0xd3c1688d5691fb 0x20cc494c1771172 0x428c52f856712ff 0x3c546cd49af8bba) (w 0x17740d1904093f7 0x26bc14d897f1437 0x29467f28c6e92ff 0x25fe282817312fd)) (q (w 0xb441cc898f0351 0xd3c1a68a510422 0x1f342eb860c958f 0x23bc47a42ab8556) (w 0x159c155835100f2 0x2dc419803914be 0xf640b990a3033a 0x14140be81770bba)))) (q (q (q (w 0x9bc4a2878680f3 0xe1c2318d928557 0xaae15587cd07b3 0x3242988b4d0061) (w 0x18343048399019e 0x28e46c48fed11ea 0x1f3450d83870352 0x210415582d11f4a)) (q (w 0x205c49781770bba 0x1e44198b2b031e 0x3ef4858817702e6 0x20ca03cc97f0a0a) (w 0x14140bb8173158e 0x94c13e87d8819f 0x21044a4834f03f6 0x2b440b892f1066))) (q (q (w 0x23f40c780cf102e 0x1e4233850107f6 0x1e6282817702e6 0x28b2067c1d11959) (w 0x3cd2155c1d3024a 0x175e4728b2b00e6 0x12d428083fb11f9 0x3a62477cfbd08ce)) (q (w 0x146c56484290676 0x1e428d8a3909ce 0x25160b9883291fb 0x33042808f430f99) (w 0x146c51c85df128a 0x347a4bfc8fd00f2 0x18cc35c8ccb055e 0x3a6421487c7153a))))) (q (q (q (q (w 0x146c42088651046 0x429c4114a5f925e 0x24bc1378ac790ca 0x139c52f86970c1a) (w 0x140420083fb2162 0x205c03c851b1472 0x121c18b4a5f92fe 0x121c5fb8c20890f)) (q (w 0x251452f82d51482 0x1e428d88fd12fe 0x64c4d7407990ae 0x1f342808a390a36) (w 0x1f360b982990bbe 0x345c52e82d10351 0x131247ec5dd2086 0x10d44be893511ba))) (q (q (w 0x9bc40b80ad14fe 0x2b242148dd906f6 0x251447e851b1472 0x141403c87cd09ce) (w 0x1fc485287d891bb 0x3fa41a748fd9046 0x1fc40bb81b50206 0x2b40c888651046)) (q (w 0x1f344778833102e 0x1e428288dd02e6 0x237447788331bce 0x1e428281730f9a) (w 0x3cd4528407990ae 0xd7443447cd9fca 0x23be2488a2c91bb 0xbbe2f281c505dd)))) (q (q (q (w 0x17941cc81d10a95 0x26be6ee886e92ff 0x42b252fc6230ce1 0x21a43ec83c71c46) (w 0x189c3384ad790ce 0x2e066c481a89643 0x1fc413f80ad1ab1 0x210441188691996)) (q (w 0x2ee60818f12974f 0x2902605c8290fee 0x23f262dc2d5090e 0x18541134c818326) (w 0x394c4944c9d869e 0x21a44448ad69253 0x5dc0c9834f03f6 0xd72494c929102e))) (q (q (w 0x20e434e883709ce 0xffc426435d907a 0x2c8454e43ffa042 0x21bc1ff88dc95af) (w 0x24a4273807910ce 0x1e4282817306ba 0x242c3f4407990ae 0xffe1378d0086bb)) (q (w 0xfd44ba48dd9eb2 0x428c307490b8802 0x70c0058cbf015e 0x6a414a8d5d04d2) (w 0x20a2494c5e319b2 0x32b6440884711ba 0x257455489910615 0x1ecc35c88651046)))))))) (q (q (q (q (q (q (q (w 0x32b4436833b0f8e 0xcec4b08d008677 0xabc16882d91252 0x119c787862f0a1e) (w 0x1404231846d1472 0x87c2f18fcd1216 0x28aa19dc94500f2 0x119c54e4929864a)) (q (w 0x18a4573499188c6 0x25f42738a9d0852 0x9bc7ac4a2b94fe 0xc94553854d0c16) (w 0x1284411886d1162 0x7ec2ed8dd91456 0x10041fa85a50b42 0x25144c8850107f6))) (q (q (w 0xcec40b85db2162 0xc221fdc0791f9a 0x1f1c35c87331d9e 0x2762305c7e71046) (w 0x182c421881d2126 0xabc305c7c70d72 0x1404231846d0c5e 0x205c1fd80392176)) (q (w 0x3f346ec90b10676 0x165c3e443fb80f2 0x5dc0c9834f2146 0xfec85d85011472) (w 0x3f3485889450a0a 0x167456443fb80f2 0x504262834b0852 0x4fa4ecc4e7069a)))) (q (q (q (w 0x6a477f803f02f6 0x169c1118219152a 0x5ee1688a9d0c52 0x5ec6658d1f10c9) (w 0xabc30587c70d72 0x25f434c89d9102e 0x26446ec882314fe 0x7ec60f852682f7)) (q (w 0x2074458854f036a 0x5ec42388431096 0x205c6ec87c70f66 0x2644280840107ea) (w 0x3f3485889450a0a 0x5ee19d83fb00f2 0x3406f83c9058d 0x50449984c5098e))) (q (q (w 0xabc3098369069a 0x21bc42087e706ea 0x22dc305897d0e4e 0x5ec01c8dd914fe) (w 0x14140b984e7102e 0x1e47e6833b128a 0x302c4448ac6801b 0x22bc35e88170326)) (q (w 0xfec6ec817b8322 0x141400680791f9a 0x11b4787400d8676 0x22e428242c788c6) (w 0x364a2800d05aa 0x2a7456b842915d1 0x6d4414433b925e 0x12d45d343c990e6))))) (q (q (q (q (w 0x205c49784e70676 0xfee52f8a9c8677 0x242c00689190675 0x3f344c88501128a) (w 0x222219dc0792162 0x13164348ac70326 0x1314458cfdd10dd 0xcec6b98919102e)) (q (w 0xcee03c8fcd0a0a 0x13162808bcf218d 0x27664118d450fe1 0x2762515c2d11141) (w 0x242c01c8817125e 0x340b98833098a 0x40aa0b9c33b00f2 0x20542418f7b182a))) (q (q (w 0x276634b903d218a 0x22c4262890b02f5 0xcec0b9894513b2 0x1e47e6800d0a0a) (w 0x5ee2ed90be82e7 0x169a19dc27f1fe1 0xfec626812520ae 0x167447243fb9fa2)) (q (w 0x42c434c83fb18b6 0xb1c28083f50802 0x1e40068fcd02e6 0x39b40979056801b) (w 0x3434b83fb8b4a 0xb1c280840107ea 0x215c0b98079128a 0x1e66e78b18801b)))) (q (q (q (w 0x2e8a0b9c93b1e25 0x39d4319871901fa 0x139c3db84290d2a 0x274144872e898b) (w 0x1cbe4fd86328a03 0x143c46e81fb1c55 0x10a421a862b13ee 0x2c3443348dd8f6e)) (q (w 0x215c4c6893b900a 0x24ec42b49d989ce 0x297e867800c9277 0x24a2553c10302e5) (w 0x219444a872b036a 0x21b4395c32511ce 0x208c4c6892990d2 0x35cc28188170c9a))) (q (q (w 0x276452f800d1322 0xa6c486499185da 0x1f244ba842707b6 0xe40cc490d8b7e) (w 0x1934281890d158f 0x1936006869705da 0x126a1ffc3ff06f1 0x6ac07e88d90f26)) (q (w 0x1c9c38888f90616 0x21b410f832507fe 0x118c7478467055e 0xbb4006890b0a06) (w 0x24a440b47118d2e 0x1934411898d0e22 0x276452f89451322 0x22ac7fd464d9082)))))) (q (q (q (q (q (w 0x1c4619283790e4e 0x1e4e4368ebd10d1 0x208c4c0881715fe 0x215c26288669217) (w 0x9f408188d2921b 0x21c40da871102e6 0x234e1928cf1102e 0x40c3eb818f0fdd)) (q (w 0x6d4388817304fa 0xc9446984c510b2 0x146c006898d09fe 0x19344368cf1102e) (w 0x276c48644c59216 0x205a388c51b131a 0x1c4451b87cd0f26 0x25145ad84ff098a))) (q (q (w 0x208c485800d0c9a 0x145c38a9086898b 0x1acc1a8876f055e 0xe24029822302c2) (w 0x12cc51b849d0016 0x42473a87f70896 0x5cc07e8103021e 0xc943958873036a)) (q (w 0x21b441185810c26 0x2e7c6b9881700f2 0x263427e84ff098a 0x34326894516b6) (w 0x36c45cc40539082 0x15b401d81a90422 0x7444bf8e790aca 0x2a9c3f840798f9a)))) (q (q (q (w 0x9bc33488fc82e7 0x1e2a1a8c7e71616 0xd443c944c58dc6 0x1e440b80391046) (w 0x3a6442b4079931a 0x26cc6d2849b0852 0x139c6b581a9052a 0xe5c28d8ba50d2e)) (q (w 0x22dc31a88c486a3 0x2574434889511ba 0x263442b886710da 0x1c5605880308e23) (w 0x1f344c683510e21 0x14c34b8b5b00f2 0x139c4a2864d001a 0x6d455343519046))) (q (q (w 0x1cae43887f50e23 0x26343db8ddf0c15 0x216438887ee8c17 0x1cae28d872b0c16) (w 0x1cac410860b104d 0xd4440b80390fce 0x2d6c27380790a36 0x34326894500a6)) (q (w 0x12cc04b878680f3 0x109413683bf012a 0xa4c0f681f503e6 0x9bc0a082d10352) (w 0xd3c1a583970b7e 0x87c3e689751a02 0x15b40d44097931a 0xe5428c88a7174a))))) (q (q (q (q (w 0x1c9c4558ff086a3 0x9bc0fd87870adb 0x1a5c2df90cd0b4a 0x182c49488228c17) (w 0x25c40b803906a2 0x1e45d58f6d07b6 0x2d6c34b898d09fe 0x34326894500a6)) (q (w 0x2e9471f40539082 0x251402986991392 0x2e945f84079801a 0x3434c851b0bce) (w 0xd464d6893a812f 0x139c03c809715fe 0x2e6203cc94500a6 0x1c1204bc59d0b1e))) (q (q (w 0x9bc0568253205a 0xfd42d381fb06f6 0x25c5ba85030802 0x1a6403c8d73102e) (w 0x1e60068053128a 0x49c1dc8a130a8d 0x1894313900913f6 0x413c0bb8b73069a)) (q (w 0x64457f83950d32 0x17f41bd459d96b6 0x1cbc313868b0c17 0x5ca326c6990a36) (w 0x5ce4328823036a 0x20541dc836120d5 0x5dc1a68b5b0c9a 0x1e42ce851b174a)))) (q (q (q (w 0x19360068053128a 0x19342f3825d06f5 0x167434c8177069e 0x2514006805300f2) (w 0x1ec467d86628b3b 0x351c7898edb0dba 0x39d4250863501fa 0x2b40fd89fb0c56)) (q (w 0x5dc1a7834d1a42 0x246404b8817135a 0x6442ce85e11ae6 0x14c34c807909fe) (w 0xd4203cc00d128a 0x25e02984e7163e 0xe44bb803b1c7d 0x1e40068053012e))) (q (q (w 0x22e41688bf0812f 0xd464a28053012e 0x25c1a889ad1901 0x14c04b819100a6) (w 0x34041688960812f 0xd4634b821f0696 0x2d9c225889f1515 0x3a3c1a68065097e)) (q (w 0x18942cb868a8b3b 0x65c69c837a8c9b 0xe4176859d05a2 0x25140298a5f06a2) (w 0xbb604b8079001a 0xd2c68082d112bd 0x7c40184351843e 0x18ac2418491077e))))))) (q (q (q (q (q (q (w 0x2dc3268ad50d0e 0x5dc0c9834f084a 0x23d40d483970086 0x2d6c27f88b905a2) (w 0x3db41a88bab0ec6 0x1e434b809705da 0x10e006894500a6 0x219c4348c770fb1)) (q (w 0x2592029c857100a 0x191c3458401179e 0x2392021c00d0086 0x1e682e8b2b15b6) (w 0x25e595807311c9 0x48c0b642ed8016 0xaac04b8c6f1fa2 0xd4428d807886a3))) (q (q (w 0x175a03cc043128a 0x251403c83519cda 0x49417640798086 0xb5471d8d4f1fa2) (w 0xfea176c043128a 0xb1c281840107ea 0xbb41a886970086 0x1e60218079128a)) (q (w 0xb54787848712c9 0x10c03c89450c8e 0x48c005400d801a 0x3a82021c31b1afa) (w 0x36f479e85630b9a 0xb1e7578e6e80f3 0xc44005802504d9 0x9474042ed85a6)))) (q (q (q (w 0xfee134881686a3 0x206a243c2cd0351 0x13b4854459d9daa 0x1cae14f85ce8c9b) (w 0x1cbe323891f1835 0x1d8e1c787750821 0x12023b7c6490ce1 0x29a43ff4775927a)) (q (w 0x76a3c9c831106e 0x19e46e648b9804e 0x1bfc49589fd067e 0x19e6288820511e6) (w 0x23166ae8f5d04d1 0x234e0c3889b1d99 0xc54738889f0251 0x345c8038e47062e))) (q (q (w 0x23f60fd900e91bb 0x2b3a485c1ab1ef1 0x1f4c42e490d813a 0x1f4e34e880b0fbe) (w 0x1f7e10f8e551d09 0x205a29dc53b081d 0x24a6137891f9b46 0x247e1378281123d)) (q (w 0x24a61bb8ef51251 0x19c249dc0fd15e9 0x24ec18c493d9bc6 0x1c1c3cd81ab0dc6) (w 0x29b249dc0ad16aa 0x152a4a2c727111a 0x5fc0cc495f8a3e 0x34404281989323))))) (q (q (q (q (w 0x276e25a819c93b3 0x15ea4fdc3f30841 0x90c0bf4a139a32 0x29a62858ce694bf) (w 0x62a553c5df1965 0x2b5e04d88e991d2 0x2f3a56dcde31e79 0x2fdc3048c290b96)) (q (w 0x250a573c1a30ae2 0x33b2574c45701ba 0x35402f801703c2 0x62c0c4825504a6) (w 0x2c3617586e3129a 0x2ada532c5dd14c9 0x9045324b198ca2 0x7ac2af4b1f95ba))) (q (q (w 0xde458683768abf 0x1af40c34b0d8e62 0x4cc069818696e7 0x2af418c40d381fe) (w 0x12d424e86750762 0xf048414b998072 0x2f9a5cfc40d04a6 0x4f407c4ba387fa)) (q (w 0x1a40bf846b05ee 0x584004834f069a 0x13c63b384f088d7 0x1a623b3c6a31789) (w 0xa044454ba78072 0x171c80f8fa09117 0x3f449f4bc58d2e 0x2fc673d8be6927f)))) (q (q (q (w 0x39aa605c0af1fdd 0x25f42644c1f85a6 0xb4c1a38bbe989b 0x99c7ea826c98b7) (w 0x178c10e83111c8e 0x31de70d826498df 0xc6418b81cd20e1 0x35244a78bfe9903)) (q (w 0x40646078964929f 0x32b60b3850c97ff 0x24ba659c0391c6d 0x221442b4cbf8d16) (w 0x201443384e712aa 0x37441fb868f102e 0xe1c28e8239051e 0x194c32886470352))) (q (q (w 0x181c69e8571197e 0x263434b860d15ba 0x21043528869125e 0x19d473f84bc910b) (w 0x15c430482950072 0x10745a74cc78d2e 0x3c043454b4f883e 0x1c444324ce7925e)) (q (w 0xc642a488231996 0x331c3f8848b0912 0x194440b80390cea 0x182463a81ed052a) (w 0x1a9443486970ae2 0x31d601c819c8e23 0x339c38881a9051e 0x26344978651179a)))))) (q (q (q (q (q (w 0x21043528869110a 0x1a9443486971f5a 0x1a2c420892f110a 0x20543464711925e) (w 0x21043528869151e 0x22164c68711125e 0x22143288e7f070d 0x1a9443485cb131a)) (q (w 0x221649787111082 0x6a2547c5710cdd 0x2f445fb8cc798e6 0x2f3c7f3868c99cf) (w 0x172c6738f010ce2 0x1c4435288690b9a 0x33b6420898d125e 0x27c2508d51109d))) (q (q (w 0x19d43ec84b110ca 0xe1c28f8543102e 0x191c0f68295054e 0x15c4547860f0ca2) (w 0x16fc34b8ced0352 0x172c67387f1110a 0x210435288690b9a 0x1c464c6892f0e22)) (q (w 0x21ea442c4330991 0x3f642de4a8f8a22 0x33b6388869899cf 0x205a67cc3f507b5) (w 0x33d45534cfb84aa 0x3b7c4334aa7851e 0x1a944204cf58fb2 0x14444354d1990d2)))) (q (q (q (w 0x219c10288650b12 0x1a3c4974d1f9066 0x34f615e88389a43 0x1fc26a2c71115fd) (w 0x8046734d4f9d6e 0x10dc5a042098412 0x11ec0f180a50026 0x1d4c3d988f304a2)) (q (w 0x347c3c58785129a 0x17a44c68661040a 0x21ac28883351a32 0x78e432838f10ce) (w 0x2d1443586471b5d 0x2634250892f10ae 0x1dc696447b909e 0x1a1c5e04077844e))) (q (q (w 0x1c4433782278c8e 0x34642ed898d125e 0x50449f83189683 0x7b403b834f17ca) (w 0xe3c2ef85db0346 0x34642ee8865109e 0x3ad40c440778e22 0xd3c05682af0282)) (q (w 0x1dc0d482390696 0x18d4323886b0a22 0x12844978dbf197e 0x219c2ee8865131a) (w 0x34642ef88170bb6 0x305c0f140779682 0x184413780771066 0x12c4427847b1682))))) (q (q (q (q (w 0xe041c183a10772 0x36344c684a1125e 0x176c43385dd10ca 0x346467685df102e) (w 0x2ac1c6894280ef 0x94412a852b040e 0x1e14217894d0f66 0xf1c2c3879f0f16)) (q (w 0x255434740ab8a22 0xafc05581e390ae 0x172c1f085db10ce 0x21940da826f125e) (w 0x34642ef88170bba 0x14ac20485868157 0x253445f89f704aa 0x2ac30e87a50f42))) (q (q (w 0x205c1898823036a 0x177443285110bbe 0x9bc68c85db10ce 0x161c1e381e28157) (w 0xabc30e87a113ee 0x172c28886110156 0x191c335838710d6 0x263449786350ca2)) (q (w 0x176c43385dd10ca 0x2ae03b8d1919da 0xe1c23d84672115 0x2ac65f85cb179e) (w 0x2634497871100ee 0x219c2ee88651b1a 0x1de68c8ced0bb6 0x2634308866b0d15)))) (q (q (q (w 0x24bc03b85ab1a32 0x6d415e879c8157 0x78c59c882283c7 0x9bc40b8833040a) (w 0xe86432886b0a22 0x1e944a689f504a5 0x34641578fa50c3a 0x12c44f7446784de)) (q (w 0xf0442b8429109e 0x1634715861b0d96 0x1c044fe89cf0f66 0x208c0da82510dfe) (w 0x205c38884670626 0x194c31a826f0bbe 0x32fc323886b0a22 0x24bc03b85ab0156))) (q (q (w 0x219c2ee8865131a 0x119e68c8ced0bb6 0xe8423381fb17c9 0x176c43386350c8e) (w 0x194c68c85dd0bbe 0x1dc2d580ab197e 0xe86497898d19da 0x253437189f517f9)) (q (w 0xabc7d2861d0f4a 0x21ac28883a10626 0x32fc31a86530c8e 0x1dc2d580ab04de) (w 0x177c4328867102e 0x24bc67685dd0bb6 0x33b203bcd19131a 0x2ae03b8d190c02))))))))) (q (q (q (q (q (q (q (q (w 0x2194435894f10ad 0x24bc6de8ab9169e 0xe862098d19131a 0x11ec233d08f10c9) (w 0x1d044fe85870a1e 0x104c42b83c7081a 0x24bc20e8c5310ce 0x213c1d085fb0b56)) (q (w 0x2ac4c68bcd095a 0x1dc68c84a1102a 0x10742308c5314ae 0x34644978711179a) (w 0x1e92055c077102a 0x18d4288861b11aa 0x1a2443384290282 0x1c445be84dd1826))) (q (q (w 0x21ac21183fd19ba 0x24bc68c84271836 0xff434743a1931a 0x205449780ab0846) (w 0x119a055c077076a 0x12842d585fb168a 0x215c43384ad109e 0x205420e8c5314ae)) (q (w 0x11a4315886b0e22 0x346403b8bcd08c2 0x2f34519892f131a 0x119e68c892f00ee) (w 0x314c2338d450a35 0x2ac4fa8467883a 0x2ae03b8d19125e 0x346403b8467125d)))) (q (q (q (w 0xa546e381a888cf 0x34644c6892f051e 0x11ec523860888f7 0x177c233842307fa) (w 0x20541da80ab102e 0x24bc4c68d1900ee 0x2ae492825680ef 0x424a1dacf590fc5)) (q (w 0x14b428d44678fce 0x14b66f5866c88f7 0x16fc52b45fb956e 0x1dc33646018b96) (w 0x24bc27b868e8d97 0x42441fa8d208e83 0x1e1649785db0b42 0x33341e081411599))) (q (q (w 0x2b483c479d89ba 0x18423cfcd190e22 0x2f541c347e398e2 0x263427b84f30fcf) (w 0x13ce49780771a32 0xe0c39789191781 0x13cc49787110702 0x1cbe68c8077131a)) (q (w 0x19442e68741070d 0x24bc5f0866d0352 0x346403b898d17ee 0x14745a783a08cdb) (w 0x19b42b1860310ca 0x3464397879d183a 0x13cc388879f131a 0xe862398413125e))))) (q (q (q (q (w 0x2b7448885cb044d 0x89e55b8b190ac6 0x33341e0814115f9 0x16fc7d7460389ba) (w 0x1de461584e08e83 0x14443b185250782 0x21ac28e874110ce 0x19b42a68603183a)) (q (w 0x89c432838f0e5e 0x346403b84730742 0x13cc388879f131a 0xf042084227925e) (w 0x50424e84e10712 0x24840c5818901fa 0xe863d287a10dc6 0x219a301c68d125d))) (q (q (w 0x14743a084291a1a 0x2f4c2b78deb10ca 0x1e7c1d08d190cea 0x21ac31a871100ee) (w 0x89c42786030c8e 0x89e4c6892f09e6 0x263468c807717ed 0x13ce71e81a88743)) (q (w 0x13cc4978f010d19 0x13ce1d08d19125e 0x180e2198b61109d 0x219a336c6cb1319) (w 0x2d6c4d281311b86 0x3464497866d0ade 0x89c42b879f131a 0x219a336c4f309ce)))) (q (q (q (w 0xe1c4d2817b0262 0x215c3cf8d1916b6 0x13cc32884e7044e 0x263433686530352) (w 0x29c20bdc3a1125e 0x3e8428783c10c06 0x176c6a5878516d6 0x89c42b80770e22)) (q (w 0x1a1c328863509ce 0xe8432981a909e6 0x24bc336864710d6 0x34644c6817b0ade) (w 0x2ed46c887e28c07 0x14445388433109e 0x1dc3888aff10ca 0xe8432981a90c6a))) (q (q (w 0x34640bd856f10d6 0x2634497866d0c8e 0x5544198141078e 0x139c30188670262) (w 0x89c42b879f09e6 0x55458188f080ef 0x89e03b88b482f7 0x20121d0cbf509bd)) (q (w 0x1dc42088330f6a 0x4144469883089e7 0x19b62df8da88c07 0x1b2e2d083f315a9) (w 0x1c462ef828f1a7d 0x369a397ceab0c39 0x7d42bc47418382 0x1d8e14485f28af3)))))) (q (q (q (q (q (w 0x3faa3c2c4ed215d 0x2584135479d842a 0x1a5c333479f8d2e 0x1f8e3ab84808ccf) (w 0x1042469c077115d 0x11e63a3818508f2 0x13a426483cd008d 0xe441c5897d09d6)) (q (w 0xf1c39d8a7f0f6e 0x394c448837a808f 0x10cc02343cd9bda 0xc645fd8674808f) (w 0x2246512843489d7 0x24962b385dd0c1d 0x3402237c46f01f5 0xe72497c2110516))) (q (q (w 0x1314860439d8052 0x24fe01c84bc898b 0x16b62d6869d1509 0x3f9a4a7c24d0619) (w 0x2636323896517a2 0x15b613f856d11cd 0x3652473c2411cb1 0x22e41334a258c6a)) (q (w 0x2b447448b984d2 0xb7a523c1fb1467 0x1a947dc4a7181de 0x2b7606b86b0950b) (w 0xdd4184830d06d2 0xa1c14187310e32 0x1ac257ecb0b0d2a 0xf444ba4b1985ce)))) (q (q (q (w 0x16ac3b549758b8a 0x29ac345476b8c6a 0x15141d6839c9673 0x159c0e2892504d6) (w 0x29ac79e439d8bbe 0x2d0617f8f788a8b 0x2d1679e8c8917a5 0x22425a7c09f1619)) (q (w 0x2f343074891878e 0x134c076844e96c3 0x273412b444f88c6 0x2f0604a8188976b) (w 0x16c00882011395 0x1af453a81890686 0x2fee53f892b115e 0x2ff620b84150e79))) (q (q (w 0x3c11982f11395 0xde4069813303ce 0x1eea007c18b026a 0x18dc3e240d386b6) (w 0x4d628c8cba8267 0x5ae26e816b09bd 0x337c0f3c06d04c9 0x3402178c11d0622)) (q (w 0x10cc64288531af6 0x187431086350852 0x21e43e38511137e 0x37b4742885d00ee) (w 0x21fc28e816900ea 0x239400582af1c8e 0x21cc0e08cc50696 0x13760e68dfd039e))))) (q (q (q (q (w 0x70426e82111cdd 0x1eee0e68dfc89bb 0x292c1c48c3d10a5 0x11723e2c8c107e2) (w 0x21e427687c51f56 0x58442e87df1016 0x6ac075800b02d2 0x1eec0a0888310e6)) (q (w 0x73c28e887f039a 0x2662075c4dd11ca 0xf34680884704de 0x84440580eb0d2e) (w 0x220c0e687bb1266 0x3ae108834b09ba 0x3ac723896b1901 0x3a0a075c7bb0382))) (q (q (w 0x3ac18c44dd9c9a 0x1f1c4df904c81d7 0x3c1ba44ed9d12 0x1b4c35e8727001f) (w 0x22bc45b8a7500b2 0x1eee4238077116a 0x29d23e2c2110695 0x1b4176480b80ee)) (q (w 0x202a176c31104da 0x504036826512c2 0x1dc276496b869e 0x337c012826512c2) (w 0xbb42f285e312d6 0xd3c15782c90622 0x3ac07e834b11ca 0x3a428d8a4085db)))) (q (q (q (w 0x87410f8bc3039e 0x10c08c853889db 0x9840128cdf0016 0x1eea130c0eb043a) (w 0x214c25588470666 0x47409284ab8fee 0xc541648cdf12c2 0x87444080fd04d6)) (q (w 0x986176826101d6 0x46426e812f0955 0x3f413081cd0016 0xbb4075821d1102) (w 0x214c023885c84c3 0x4945df888308ba 0xb2466f83471cee 0x1a5c131831505a6))) (q (q (w 0x21e4276887f04c2 0xbb410f8211043a 0x288c292404781d6 0x2a243d984a104c3) (w 0x98e1c785110f8e 0xb545e180e90c65 0x2724439826310fe 0x11c07580fd0bca)) (q (w 0x13b460f800a81d3 0x357a176c0eb1cda 0x98c43981cf1a56 0x11cc02380eb01fa) (w 0x3a4176887f0a3e 0x3ac51e885310f2 0x307c1a8800a808f 0x3a607585e3043e))))))) (q (q (q (q (q (q (w 0x11e0748077008d 0x337c00584dd0629 0x238c18a40e981d6 0x3ac6f680e90056) (w 0x1dc53f4047808e 0x3f410e896a81d3 0xc54164804701d6 0xc44799804685db)) (q (w 0x20ba023c2ed01d6 0x1ffa075c83b064a 0x1b92176c8031586 0x37746da445d87de) (w 0x376483089ac8957 0xdec4ae44dd80ee 0x14e615e8a9689db 0x2bc23ddc27f04a1))) (q (q (w 0x51c7a84803925a 0xee42bd487f95e2 0x1a0422f86409107 0x22dc3dc835b01a6) (w 0x238e1028d108c83 0x1acc1a083550341 0x42408780a31452 0x1afc3718a750312)) (q (w 0x24b61b780770d2a 0xc841ab8f850311 0x251c371810f063a 0x1dc34a88b51616) (w 0xd54357496b86de 0x26660c08f550682 0x29d43998f3b0e71 0x1a5435f8a291332)))) (q (q (q (w 0x117239cc36f00ee 0x2a439c445d846a 0xd5c19089998146 0x1c9c1bb837912d6) (w 0x25ae1b78077116e 0x24b40cf823317f5 0x1b8c0c3810912d6 0x67e1b780770d2a)) (q (w 0x794184833706e9 0x77e1b7807703be 0x240b38ae507b9 0x24b627d8e628467) (w 0x3b5a020c041027d 0xc8c6ac4a2383f6 0x9a40f688d89453 0x2f92525c21f0bc6))) (q (q (w 0x1f0a535c68d14d6 0x1dd462147c38206 0x26ec18b47758226 0x205640a8f7a9377) (w 0x39a4059ce350165 0x6a41bd8ded0472 0x2ca572c0250592 0x941bd8e69113a)) (q (w 0x3c62059cae51ca6 0x3d92059c0b300ee 0x322c2bd83830772 0x357244ec2c905aa) (w 0x2b961648f371e82 0x1cba609c5e31b31 0x1dc5a6472f8a22 0x12de80384b69837))))) (q (q (q (q (w 0xd448128c970339 0xc441648fe30f3e 0x1a5c838811d1c32 0x32c27d903a86a3) (w 0x1fc2065c2a30332 0x307e432884f1aa2 0x31aa615c9f51169 0x1b740fd87531952)) (q (w 0x205c056818b11d2 0x30f613784a1032e 0x7e461e80cb0a19 0x5dc0cc40cb8772) (w 0x4094120834f0d1e 0x39a41bd4c3d93b2 0x65a61ec2c9187a 0x18541bd8a3516be))) (q (q (w 0x30f40ce8b5f97f2 0x322c0658c3d8352 0xc4407e82d50772 0xd4400f81251c32) (w 0x4741c180f91cfe 0x32e16482d320e2 0x19d432e85751879 0x7c70c80cb0ce2)) (q (w 0x4741c18e7f06a2 0x205a065c2c920e2 0x1dc27c465d9836 0x327473489c0987b) (w 0x22c427c49c186f6 0x3f44e08c3c98d7 0x4942868351023a 0x31c61a8881720e2)))) (q (q (q (w 0x37e4640c1f50351 0x22c423f8d6d06f6 0x1dc36e88dd0ea6 0xb241c784f91e26) (w 0x49428e811d01fa 0x494432884f05aa 0xd4440b869718e2 0x26844324c71a0e2)) (q (w 0x25545ad816c9343 0x3f9a5d9cbd71766 0x318c42b4c6598ca 0x31aa631c86b109e) (w 0x6a42b188171766 0x152c7cc856b0a3e 0x1a5c1a880cb18e2 0x3f416482d305aa))) (q (q (w 0x32e838802d0622 0x392422884610ce1 0x27fc2c8868886a3 0x1392230c4df09c2) (w 0x39f4228834f0b3e 0x13545f3445188c2 0x1a32230cfe70d0e 0xd1c230868f175a)) (q (w 0x9fc507445188a2 0xb5422889c088c3 0xe82228c69905a6 0x114463283511162) (w 0xb541238c1b11ba 0x47407e82c905a6 0xd460659071024a 0x23644b08c5b04c9)))))) (q (q (q (q (q (w 0xc4440b82c905aa 0x32c83881251c32 0x2fd45df43a186a2 0x49407e82d305aa) (w 0x205c46c80770196 0x386418883510742 0x98c4334351a0e2 0x1794432886b109e)) (q (w 0x306c40b88d90d32 0x386418880fd00ee 0xb540659071024a 0x12844e78af68197) (w 0x26c0c58a790db6 0x1fc442b87d90866 0xdec734886b109e 0xd4407e82af102e))) (q (q (w 0x38fc08e812505aa 0x32e16490710196 0x202a131c3f31745 0x68c5f7814117f2) (w 0x1f8439787da86a3 0xa9c113809b0fba 0x1842113cbf900ee 0x287402585cb083a)) (q (w 0x12e0fc83bb0276 0x12c14a8227102d 0x15c45fb866f0c6a 0xb5415783510352) (w 0x1418880fd0592 0x874572404b8196 0x89e2ee8d348277 0xc4416a851f0096)))) (q (q (q (w 0xf546298bd28097 0x3b1c2df8be70a3a 0x32c16a804b0446 0x2f3c5e881288097) (w 0x2d1425b865c86a3 0x12c06583110276 0x216a025c2c905aa 0x202209dc85f1a76)) (q (w 0x4ec0a4880d1a76 0x201c0a488588277 0x3a453a89cf0276 0x52631a813b80ee) (w 0x210443489af20f5 0x5a46fe43a180ee 0x19ba20ec0cb000a 0x3212228c1f50292))) (q (q (w 0x114444e81498292 0x38fc4ca82651fca 0xc4407e82c9055e 0xb5420e80cb043a) (w 0x147220ec0b30096 0x31bc743849305de 0x32c18882d51ae6 0x32c0028129083a)) (q (w 0x1194229441d85a6 0x107620e881688a3 0x114e1648e3f102d 0x5a417885e50291) (w 0xb541578dfd0d32 0x87420e800501fa 0x32c18886ef1ae6 0x5260258453102e))))) (q (q (q (q (w 0x265413281f51139 0xb2416a8c8b0166 0x32c10e804b0622 0x32c7f281488167) (w 0x3e2059c8170166 0x1a640a4c17f0072 0x2ab42ba85e716b6 0x13fc23542f18cea)) (q (w 0x365432882f106a2 0x2fbc1a781a300d2 0x5860028bab02c2 0x3e642f3822317cd) (w 0xfd42008d0b0cd6 0x179a178c38509ee 0x1a3c33585c51f32 0x32cc34c82f10d1a))) (q (q (w 0xd442468381070a 0x2b1c34c42f1800a 0x2ab40fa85e706f6 0x91c16485d10352) (w 0x107633a804b0166 0x15a40b4837b0275 0x17541c3834f0482 0x3f4157841d1a4e)) (q (w 0x19d433886510c6a 0x91c164816105e2 0xc44065804b0166 0x6a209dc2d505a6) (w 0x4ec5eb85c52026 0x19c432886750d1e 0x91c164816105e2 0xc44065804b0166)))) (q (q (q (w 0x2fc209dc2d505a6 0x4c442e441d8446 0x4c442b445390f2 0x5a4098c0ad10ce) (w 0x1074273834f0282 0xc4417886710d0e 0x2cc12381610276 0x32c16982c90096)) (q (w 0xdec61e413b85aa 0x4ec1a38bef03ea 0xb540b082f10cea 0xc4407e82c905a6) (w 0x12c05982470196 0x2cc07e8c6a8197 0x152a025c0cb0096 0x2ce34b8d5f0926))) (q (q (w 0x17bc4238b4706ed 0x1b7c44689b50e4e 0x3c4c4c28eec8197 0x58671188688277) (w 0x3e0a178c3b713f5 0x1fd43fd846584fe 0x1194428446b8fee 0xd3a232c85510a6)) (q (w 0x1a5c11184b793c6 0xc645a281d88aeb 0x167e0a086e08b23 0x12c0028e9d0b21) (w 0x66a2c8c2c905aa 0x399c1638b811a2e 0xb5474e8591043a 0x2afa2c8c04b0592)))))))) (q (q (q (q (q (q (w 0xb2416a86ef039e 0x1a1e02583188c23 0x1f763438e931f55 0xe823f0c04b05aa) (w 0x2b413f80f70f36 0x3be405684528f37 0x114e28589b70f36 0x1194505803908d5)) (q (w 0x1b8c40b807708a6 0x22dc34a87951082 0x322c02580770a9a 0x1a52229c2c905aa) (w 0x1c1435e87e50fa6 0x205c056825511aa 0x9bc734814102d2 0x15d4229837b069e))) (q (q (w 0x6ac0ec8c8b0a62 0x68c00282c905aa 0x18443f08d89042e 0x114e02583190b22) (w 0xb540d48e9d0fb9 0x213a232c04b0592 0xfc6435885707e2 0x9047348b5f1aa9)) (q (w 0x68c16482d506f6 0x27a2235cded0072 0x18544588e690282 0x11ae2358d1706f6) (w 0x12c4d68c2b102d 0xdec81f8e6901fa 0xb240d48e5313ba 0x414427446b88d6)))) (q (q (q (w 0x1846285859189f2 0x2a3cdc21f20f9 0x2b8c18b896d113e 0x2b46a3446b88d6) (w 0x1a5c5c1800c8fa7 0x18ac26587bc8fbb 0xa443a044cb9472 0x1f863bb83168f7b)) (q (w 0x213a3f2c2cd062d 0x3062404c50b1696 0x13747ab85cd192a 0x2b3226ec6971bb2) (w 0x20ca405c867078e 0xf04326480d91ae 0x1a5c2d185a103f6 0x29dc63e88b08c9b))) (q (q (w 0x2146166831701fa 0x194c17c89890fc1 0x12ac43647e18d16 0xc5c12c8fab1c4e) (w 0x3ba44da87770632 0x14743f0886f1162 0x2144434869710ca 0x22c453b44ab84de)) (q (w 0x33cc17c80fd0d16 0xa5c3ec84ab1d22 0x1ef40d4897706f6 0x3a6c66344ab9bda) (w 0x25dc4f488b1135a 0x5546f6850d0916 0x1f86235883310ae 0xe2448f81d51325))))) (q (q (q (q (w 0x388c567840f10ca 0x213c04e897710d2 0x26d449087e10a16 0x16ac3ec8af50dbe) (w 0x7566d980fd0956 0x21b44c4826f0b61 0x21944348e1f06f6 0xc5c679897705f2)) (q (w 0x16ac3de81a903aa 0x1f620eacded0956 0xa9418c88b10eee 0x6a41bd81ed0546) (w 0x7b46138df08957 0x2fe41bd85f10b63 0x12ae23581a90956 0x29543ec81931009))) (q (q (w 0x215c285884f1116 0x1c8449a86bd1f8e 0x1fc41028fa30e3e 0x2e347d047778072) (w 0x388c57a837b0dbe 0x2b443486970fb2 0x142c4278105102e 0x1ef60ea80390fe2)) (q (w 0x1ef43f0c29d06f5 0x554127834090a3 0x1ddc433885110ae 0x75440b88691066) (w 0x19f4623424f88d6 0x37c443788b10c4a 0x139c0d5868f062a 0x26d449a8ac304aa)))) (q (q (q (w 0x1b6c36f83c112fa 0x33d47e38fa10b46 0x8e4120826f0d2e 0x205c41988690136) (w 0xa743ec846b03aa 0x219a3bbc4ab06f6 0x142c3de884f1662 0x1f6404d877710ae)) (q (w 0x12ac40b837b053a 0xe43f8846b1066 0x22247ed477783aa 0x21a440b87e10fb2) (w 0x3f418a81ab03aa 0x1ddc12782af062e 0x93e2558d170956 0x2b440488b32191))) (q (q (w 0x205c01c87f11066 0x1dde07e89ba8957 0x75412789ad0955 0x146453d44ab88d6) (w 0x345c0d447bd95de 0x2e2c43387bd1013 0x282c05688330956 0xe43f8846b102e)) (q (w 0x307c285884f03aa 0x2b428580391bc2 0x1ef60ea8817049e 0x12aa26ec4dd115d) (w 0xa7c26e4851a0d6 0x215c7e386bd10a2 0x12ac40b824f0f7a 0x12ae0ea846b1066)))))) (q (q (q (q (q (w 0x219c0568b8b1f8d 0x11ac40b883310ae 0x42ac40244dd83aa 0x20cc42b886710de) (w 0x9bc69847bd936e 0x12ac40b837b1b86 0x694687485183aa 0x3884302837a90a7)) (q (w 0x214c79e866f0a3a 0x20ca429c1a70d2e 0x215c0ea846b1e56 0x12ac2db88531bb2) (w 0x1374428846b03aa 0x205c17c870289bb 0x1fc2381c4ab03aa 0x137428588170b22))) (q (q (w 0x307a2c8c1d50072 0x376479e86710942 0xe426e850b0e06 0x20ca2c8c59103aa) (w 0x23ac4744853991a 0x65c27d885313e6 0xdec428826f0552 0x11ac40b80ad0b22)) (q (w 0x75401c84ab09ba 0x39f4285850289bb 0x1a340c985c51fce 0x194c7db90490d16) (w 0x75401c89ad1162 0x38b22c8c4dd0956 0x205a428c9531e66 0x192479e4855851a)))) (q (q (q (w 0x103a42cc5dd1b96 0xe9c2af485b8836 0x157e3258f3c874f 0x357c0028d231ad1) (w 0x12f242fc1cf0bca 0x3cf45e984691366 0x5dc73d488b8bba 0x227e1a5834f13e6)) (q (w 0x23760d481c1171d 0x23ae43488891229 0x29b248fc6471909 0x6ac47148039006) (w 0x254e4dc818891c7 0x300480b8dab0629 0xd944314985859a 0x25f41a084c705da))) (q (q (w 0x3ae475d86db1256 0x26266ec806e85db 0xc4a3bbc77714e9 0xb242358e391562) (w 0x259c44e499386f6 0x259e1bd90391c8a 0x3f7a343c6870629 0x212229acfab0a6a)) (q (w 0x1dc42288430e5e 0x21260d38be48e5f 0x66a4dcc4f71779 0x177c30747158e2a) (w 0xe0c3288f8a9377 0x27a61c78bae9383 0x41a24ddc5711375 0x71c34349fb89ee))))) (q (q (q (q (w 0x2b4484825693ff 0x287674880389213 0x1da52ac27f1fc1 0x142c46645918b22) (w 0x29e62f08d62919b 0x410a265c7dd0995 0x1c5344ac78bba 0x2b3634f8bda94d3)) (q (w 0x33a571c6a51de9 0x176c7a240cf8bca 0x2bbe2f28cb695cb 0xea251bc381146d) (w 0x239c3cd43a98d46 0x3d625a80f48d47 0x14023cdc3812175 0x177c46245018d4a))) (q (q (w 0x3be07790b8918b 0x426a024c3830091 0x1a9449448e78bbe 0xe7614a839c8d4b) (w 0x1072494c4cf13f5 0x291442b441d9756 0xdbc03b837693f7 0x62c4468727148b)) (q (w 0x87c2f1826895ef 0x160e0d185829663 0x4242350c6a12069 0x69c03c4b458bb6) (w 0x4ce34d813280f3 0x237a069c69f01a5 0x107c024469b8012 0x1a7e2ee8ee08093)))) (w 0x2e6246fc69d1f39 0x22640c44b478242 0x44cc09b04fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458333921665899053891631),(1,220453289410566),(6,133605495619799),(7,53174921293828390166853875138845392906),(27,46528334626506628647457288874960748550),(28,14966702233),(29,1139544312495554741),(30,9187577560622870315190),(32,7969898747490334834823),(33,7932924208295196278922),(35,1080966727188471920),(36,72845750544066088493457553),(37,1121499123834839191),(41,1080992568060379280),(42,130845172359183),(50,981887535050621074),(55,1117014766332076160),(59,1572993),(60,9187568552323835101357),(72,183623811121199),(75,133603213631627),(76,10035389090457605701639),(85,1508731716511252494),(89,8523413698176286384262),(91,11678122127),(92,114852565094406983399596124),(95,34456525915544701768908806),(98,100617260572810),(101,5821675550570462672565383090470960),(103,1040428282691068039),(105,563009333223759931),(113,954879131560116373),(116,3408064),(117,9150449853946866901047),(119,8486475169636828995731),(122,75263565325826098019377288),(123,15975704609030874193934),(139,25993897478173524536410118),(151,118210050842771),(152,1053962165746524186),(153,563016481593196636),(154,73450914551757489952866442),(157,40686628233238),(161,10552357360961220960282),(164,4523522099311318123015731510657164),(171,1824007880823758854),(172,9187519004481060266153),(173,27202970889757340920266758),(174,11677990934),(175,120407060603014),(176,16107307089),(181,67103500542408130997485714),(185,1035927980054347823),(189,409872651033993230),(193,1734183115005513351182),(198,95666102001689),(207,3947895998188907462682),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(222,10847144907794660253719),(234,122608500007087),(239,792375319292005981896594251817),(241,2353044271366085089298874074783786),(243,6494042137350181707915),(254,1121515067021893786),(260,2515296122368783587787465577086982),(261,17531121683048928624328710),(262,777516413555760094553181634604),(275,1121528813870399654),(281,1053964373293752467),(295,1121518915715260596),(304,13208990271837423026246),(305,1090000316467355818),(316,70729023284838300075294767),(341,8966158069546815512711),(355,842273747377684630),(357,100617462005907),(359,102816485163155),(374,5111707018198155783237668954325006),(375,1121523314097250473),(376,131957033410763),(378,126034796609696959604080660),(381,43985431552026),(393,1035928531555983534),(413,1360149214235320362),(414,7505387856700126030729720984199195),(420,8781708621766947348622),(424,9187455941986816770182),(430,10552375363259330912270),(431,38690238179429178918953002),(432,9335137996364538454189),(447,216059672625224),(461,1085496717980590253),(462,8892371099301103132841),(464,111230473644551600002105391),(467,36271648864106050285371436),(468,1441218405574451217),(473,905332936777318548),(474,9150233614644098236432),(481,3357685765020355543046),(484,8855473083357954695207),(486,106115422937263),(489,8634076146574324023435),(492,1094496219177746610),(494,8634076146023963771018),(498,1630361895557636173),(501,1425423),(504,8929206034050524610586),(507,1071985919098724522),(509,1071953479747092526),(511,792353563128780953340575490104),(517,183624683593798),(526,8929287110394931273867),(530,16107839632),(531,14295900304),(533,27506272503542194532073478),(538,3473536),(540,4243161010154053894150),(551,121510397894811),(552,1103514964244193426),(553,76171514118675878886400139),(556,8043465029807218630713),(558,33853944816850376856051752),(560,111225787599529898595065903),(562,9298280512273448853676),(563,1116998272919207993),(565,122608500039863),(567,995394484165582994),(572,129667846083137943130816526),(573,131407344902371),(578,24763383822),(579,1094475326778867880),(582,14564253847),(597,122608500007092),(603,8781708649255543324811),(605,136354006221005),(610,10588994110392292360283),(613,1099011914909606109),(622,132506118004919),(629,9187523501482006995110),(630,136351657099321),(631,4722659249284775862294),(632,15052962048396000591900),(633,1441257446358351928),(636,8590319638),(640,508942495779045393),(642,138553297944732),(643,8966117539351138853014),(649,61479310120983581885907971940762877992),(662,75264635318068610969821394),(666,5111783787408652666512981011783830),(668,4722884429266077171738),(669,100953497265085985509793806),(674,9187564043223696842922),(684,62476251402708055010567876863376916520),(685,316950432973831394361021521968),(687,1121529914053157045),(694,508942495779250218),(698,1058470172212813963),(700,1117024664621465777),(702,74962293209714411527602344),(703,74962256325246109491724454),(705,1121528814339891369),(712,14966775937),(716,15906463915),(718,569508639837186475852587991087),(719,10402922510),(726,563013732679901244),(728,5132066196407472253557359301238953),(730,11437499272096421175318),(731,134705141162158),(732,122610243788823),(743,75264524673627467636146349),(747,1094477526070435974),(760,9335174024610325127337),(765,75264635367608206870896850),(768,76473450488743995547279570),(769,1288149352678916118),(773,132507192107201),(776,1004423122017181721),(778,106115422855322),(800,7545373322991838050063339166851124),(801,37480832969660159670714408),(802,921139219441970303187357696050),(806,584378731273534541975605698589),(812,1080963428250927248),(813,824256591565283342),(814,12886327447),(819,8966176092743834116266),(820,1085494517279621265),(822,1139543212648177864),(825,136904768684149),(828,21436337017990776510984055863848067086),(835,136901748514982),(842,3539072),(845,73451025178174335816687755),(847,623997044324487282064853745838),(848,544997684231733304),(849,1058470169796796589),(850,11806956639300933394492),(851,213856219643910),(852,13651153631026661179442),(853,216055242899462),(854,218254266155014),(855,213308745809960),(856,34456525915544702910005266),(857,222652312666118),(858,224851335921670),(859,224853617901608),(860,3449143),(861,37783101309046965024546833),(862,3514655),(863,3547451),(864,31133049948863736691679246),(866,8781708637711677890730),(867,216057524879400),(868,147885521977350),(869,8781713157805590659281),(870,3514641),(872,21543215118),(873,3514649),(874,157236001693743),(875,9335147008513474568369),(876,100617059221639),(880,8590147598),(881,3547423),(882,33853944816841031007174696),(883,220455571390504),(884,3187043),(885,3186983),(886,3186987),(887,1004405532986228875),(888,218258695880776),(891,3318099),(892,32038452888361113923944458),(894,100617059246215),(897,134705141260471),(899,316946806048744545341571121166),(900,3186995),(903,1288079524898250777),(904,132503701938349),(905,16624574910307145563291670),(906,490282290453460200168900067463),(908,3547447),(909,3383611),(910,576493741612089370),(913,1103484724587069579),(914,136355885244595),(917,75264524673627467636285613),(919,73148646198845036336513074),(920,3547457),(921,576491542320398358),(922,4206317070399232901192),(923,1441237651054665784),(924,160950038792278780000107315206),(925,4722776358269995270214),(926,224306009833544),(928,1004403334030155945),(930,2744448),(931,3514703),(933,3187027),(935,4722848424660730306640),(937,3449175),(939,3514711),(941,37783101309053563839152154),(942,623987673119892091971343695919),(944,3514715),(945,111225898279994890608189457),(946,3431499767861029175324),(947,9335043359741414219832),(948,1288135606568878139),(949,7627097208897392872371151748735037),(950,37783396497502685851615297),(951,136905506881749),(953,35063092001903540909523014),(954,391858252256043022),(955,824229104579993626),(961,2973999),(962,8965694149300729634845),(963,96723215973969597569703984),(968,111829918476942290041921591),(969,70730204065627242857185294),(971,9298276038912739868732),(972,576491542320398361),(973,9150670557278187004109),(974,8781708621217057087630),(975,8228117150570334437518),(980,63144699078106218711876478354193866778),(982,1558304301049856059),(984,3449209),(985,3449191),(986,11806492703664504242205),(987,576519582350270546),(989,11142342363015744405542),(990,9298212975321669664815),(992,576522881690370096),(993,4169256924874063339545),(994,102816284008621),(995,3440768),(996,74962293209729256948105416),(997,28723617905),(998,1094477525533565062),(999,1080969473349263407),(1001,25841342136342),(1006,133605629862103),(1007,8670987648018593210524),(1008,12953428113),(1009,1932092074401251350),(1010,133602945179798),(1011,1121528812863652044),(1014,117657945169943),(1022,9150404801458388541468),(1025,562982392370012182),(1028,132504104632488),(1029,1053892345952681998),(1030,102263172063246),(1033,128105386942614),(1034,1085498366912831664),(1036,109412398870107956040917039),(1039,117659959230487),(1060,1089973926376087722),(1064,571994191506921224460878184603),(1065,128655344123947),(1066,97318390079534),(1068,9187573055923462447249),(1069,1504264402646474766),(1071,69823804974938738677637293),(1087,4611951758295139794958),(1089,1080992019110371496),(1090,12765664862997775466522),(1091,1094495120471548102),(1092,95667176218673),(1093,9187564043225508741272),(1094,3383583),(1095,2629919),(1096,576520133112717354),(1097,2941231),(1098,136354877808745),(1099,38688024574640084908064782),(1100,4722659249833927458833),(1101,157236270161942),(1102,623997044287575755326783643816),(1103,1139522318705795242),(1104,12550815771),(1105,3088705),(1106,12482994203),(1107,1094503917638443206),(1108,119311441690777),(1109,3383599),(1110,13872496542763753201752),(1111,3506304),(1112,16913399937),(1113,2351232),(1114,8590114830),(1115,3383424),(1116,71939572589096243238879400),(1117,3099395317540793450536),(1118,576527280542253112),(1119,3481959),(1120,4722884455657577693222),(1121,544999334170386520),(1122,72846377850447738093035690),(1123,1094503914618134703),(1124,1089973376687399081),(1125,74962367014719950362837190),(1126,1094495670428688586),(1127,119311240405195),(1128,71334740879533037279838348),(1129,3506368),(1130,29058351118),(1131,70374851567630),(1132,1058448728514674830),(1133,11142297321521979711530),(1134,589330187723301519778324537516),(1135,37783212016547850265255962),(1136,4612194984013112664081),(1137,6161789040199125565487),(1138,133603213631658),(1139,72846414644858892733243558),(1140,216198623455789070),(1141,72541969292359588821254158),(1142,108205613165563492789141574),(1143,73450471757835527735664806),(1144,157236270161934),(1145,11142315338119512449038),(1146,1094477525801844870),(1147,282266651374322594358569009170),(1148,11437526296992653131814),(1149,102815948292142),(1150,770141927713751054),(1151,100616455061551),(1152,1062978716488294539),(1153,1085496714558021771),(1154,8523395679932774670486),(1155,20334198798),(1156,842270990007615526),(1157,891425033308082321392344514600),(1158,1504264404861640721),(1159,10537345088),(1160,1139543212648366288),(1161,1292559484488826894),(1162,216198623187353614),(1163,136904768675993),(1164,16175161566),(1165,9335137999664885547210),(1166,1121515068699803817),(1167,9335174031211019190449),(1168,3481935),(1169,93693927983656080322551830),(1170,1085494517749383337),(1171,224854087524358),(1172,76473487310172899324944534),(1173,3416379),(1174,9335052420824390131869),(1175,1071962826737049773),(1176,707150362641645626),(1177,102814874558598),(1178,3481903),(1179,6369280803736230665563365718851643),(1180,1292563332980850710),(1181,453124744174109427749961981969),(1182,1121515066753458342),(1183,8228225255655572308142),(1184,1292580925569687590),(1185,3099395317538511470598),(1186,176475575918614),(1187,70373106745392),(1188,2482304),(1189,4722830383871055749134),(1190,3547439),(1191,93693817303194937204064271),(1192,71937727887666724293689483),(1193,37782879731927154038095886),(1194,139103053766856),(1195,3416445),(1196,136905573982361),(1197,1121529912374952103),(1198,136352328237113),(1199,8929296117045101379750),(1200,106114953126063),(1201,213310893555784),(1202,139104933011672),(1203,623997044287575758625586995374),(1204,12550619187),(1205,35738087776304),(1206,12550815883),(1207,842269349062525062),(1208,842267148361449518),(1209,8781708627814328426662),(1210,9335110967619747274927),(1211,16174817455),(1212,1139547611231699122),(1213,1094504467595583658),(1214,3416411),(1215,1040455773166362759),(1216,15503966383),(1217,1139547611231748312),(1218,9187573055373639606453),(1219,563012080190840849),(1220,1135043460438958263),(1221,9335137991416534663313),(1222,9335174031209743958220),(1223,1085494517078286505),(1224,8117432168233254944908),(1225,869297544702107822),(1226,1040432130981970062),(1227,1134992872366907451),(1228,2398342472199779450895),(1229,8486340029205837258813),(1230,8781492448434473517195),(1231,13208413754460270542886),(1232,128658296430691),(1233,116560246309013),(1234,14631010331),(1235,74962293218737005958398120),(1236,9335137998015349399721),(1237,576509136654090262),(1238,16644964481),(1239,138554573144173),(1240,102816619372691),(1241,1085498366644265136),(1242,3481969),(1243,138553096110173),(1244,139104395944141),(1245,9187564030578574876841),(1246,4722848401019082522671),(1247,3449203),(1248,139104932815061),(1249,1135037413930442924),(1250,76171219038350535755694252),(1251,8486484158686758821927),(1252,16040878255),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,3416435),(1256,11142315338119445266446),(1257,9150639008432972570679),(1258,100616455241779),(1259,71939720181062681064751242),(1260,515041091276092816812334497928),(1261,1121515618656845968),(1262,16174817449),(1263,13208332681418425950255),(1264,3121467),(1265,1071985919098314891),(1266,1071985919098216587),(1267,4722848400468722704410),(1268,1540347077950373975),(1269,106113140785178),(1270,16980344949),(1271,9335052420824927125704),(1272,8191340775256492564627),(1273,139102986346675),(1274,9664061455),(1275,3481963),(1276,1418692713071067178),(1277,8634058111280596353083),(1278,3416427),(1279,1121499123834757255),(1280,8781438401940410212494),(1281,562985691509047338),(1282,1085497268072218825),(1283,614091106047889049211570069672),(1284,14020088508102268911676),(1285,157236001628185),(1286,1094495120404332698),(1287,13577366650333239574576),(1288,7084252354570109820987),(1289,72544146395566073649102998),(1290,121510599164104),(1291,999917328870744214),(1292,999919527894032538),(1293,9298244509318174343337),(1294,1040454121751462041),(1295,119311240364231),(1296,8634112159971199967296),(1297,6309146801864008130574),(1298,1139542662824951925),(1299,1914056233065988110),(1300,4722659247085215490062),(1301,133603213615131),(1302,1094477526070509718),(1303,16712106089),(1304,8966176068551893532811),(1305,26391433527318),(1306,8855504605810728960144),(1307,999917328266371207),(1308,133605831188693),(1309,1121530462063894697),(1310,118209782145162),(1311,157236001456153),(1312,1094498968359362743),(1313,100617461899411),(1314,175926223011888),(1315,94011465785366),(1316,563016481593032760),(1317,1058448728514699406),(1318,19194404881),(1319,1071983718934585510),(1320,8965959889170965151878),(1321,1292566082363932698),(1322,72544183090809514660061227),(1323,8634076146574324023500),(1324,8929309627844050870438),(1325,1441220604597829661),(1326,1053945129088696492),(1327,8744747577974642131092),(1328,8892402629997260972201),(1329,13356005721448725102666),(1330,1121528813870252208),(1331,1085498363892015185),(1332,1035948325248360595),(1333,9335142493365686681770),(1334,157234122432534),(1335,8590319642),(1336,1089987120515678387),(1337,1099011914909311159),(1338,8590147606),(1339,8590114833),(1340,1094503917638443174),(1341,1085494518957400233),(1342,1035925232752582790),(1343,3408000),(1344,576493741612023834),(1345,563016481593065532),(1346,62126769504303),(1347,70374851567638),(1348,576517383058546710),(1349,69521204589670402100478086),(1350,100616656593031),(1351,9150638968851158327395),(1352,134702188167317),(1353,576509136654090295),(1354,8966176068551625236614),(1355,576493191252230170),(1356,999917878962176135),(1357,12953395367),(1358,8486502191785355919560),(1359,563012083009781840),(1360,623996742240588306150480822446),(1361,1035928531555958952),(1362,157236001693722),(1363,8892402627794412347534),(1364,13208413754460270772294),(1365,14161469587),(1366,136904701575337),(1367,1121529913046130869),(1368,15772475614),(1369,1396163716999209010),(1370,8781695141208057913558),(1371,1121530463808970968),(1372,1139547611231781084),(1373,11585037213481465954351),(1374,1080992019110232231),(1375,76171514204273412018700455),(1376,1121529911972389045),(1377,1558296054712582203),(1378,8670969634721743126733),(1379,9298244509318174482601),(1380,9298276039463033012434),(1381,8892389112049741201553),(1382,1441220604597854264),(1383,12322934004626560786446),(1384,8191340772507713495179),(1385,1139544312226996437),(1386,8781713157805590659276),(1387,216198623455789073),(1388,11677990938),(1389,9187564043223428407462),(1390,34456525915544702910005271),(1391,19193348113),(1392,11806425149669825175577),(1393,1441214007528095791),(1394,1085496717511073962),(1395,9187564047073866547369),(1396,28110587807869520008265734),(1397,563012083009585200),(1398,91276150149420264703877134),(1399,1044962122311000233),(1400,1414199006430904349),(1401,1540287703315832914),(1402,19193315345),(1403,292766964349321230),(1404,1288079527045947421),(1405,133605831123122),(1406,2596457948735790275277428158292006),(1407,16175128798),(1408,76171219038350535755956428),(1409,1292583126337929242),(1410,1842129483595890698),(1411,9187573055923462799573),(1412,1558314197728321565),(1413,70373106712624),(1414,15975456864322124636174),(1415,133055739748507),(1416,76171477315273469722001586),(1417,576510784042360857),(1418,186368428949510),(1419,8458366497383761163934009743867930),(1420,34456636623030742931537938),(1421,43985431379985),(1422,4722911482202137485337),(1423,1121528813870252205),(1424,1121529912375271603),(1425,12282150963),(1426,139102986543307),(1427,111230510555992018222112816),(1428,999920078252826651),(1429,133603213631642),(1430,70372435378201),(1431,70373106745400),(1432,1058448728581857422),(1433,10552618593926716547119),(1434,114857140314786375599358012),(1435,76171292834334579537576138),(1436,1139540460647653546),(1437,8781442908838840983698),(1438,55313079023715458633654320),(1439,1666466560019808338),(1440,59822521210098784730594229708680224808),(1441,8590147601),(1442,9335137998015014060236),(1443,75264487744112170787782809),(1444,1288135606568181777),(1446,10134487087),(1447,15975456864322124636177),(1448,8892402629447505019053),(1449,68723839295536),(1450,13577380161131920097297),(1451,8781708637711678005421),(1452,8781713157805590683853),(1453,139103053611165),(1454,200664362090536),(1456,8892402627796895400081),(1457,5111783787106347402141972267663531),(1458,1085494518957662409),(1459,119857237680263),(1460,9187550532427432255689),(1461,1085498367919333575),(1462,1085498367919333552),(1463,128107668996300),(1464,1094503917571096749),(1465,28789915670),(1466,1139544311555875029),(1467,1139544311555596466),(1468,8781713157805120503947),(1469,1378133375638200343),(1470,1085496717980950733),(1471,8929296117045168758982),(1472,842272097640358027),(1473,15973703895),(1474,9335092954321689174215),(1475,8966104026352293486731),(1476,8670960626972128403595),(1479,71939720181063231424790694),(1480,1071983720075436198),(1481,9335146996966924705946),(1482,120409074057373),(1483,1080970025589129373),(1485,8523395679932774531207),(1486,968390481809039495),(1487,6775072596552106299562173097435150),(1488,1139543212648243401),(1490,1139544311555645621),(1491,15973335193),(1492,102815746990219),(1496,8633918497494803005611),(1498,6125552635188981368508883293814790),(1499,1666466566462398514),(1500,157233854144537),(1501,10134487054),(1504,19194306586),(1505,133603213631654),(1506,9335110969819709972653),(1507,121510733349021),(1508,71939646596776408078729384),(1509,1540294300318351379),(1510,132505379938449),(1511,136903762043084),(1512,136903761952921),(1513,136905372786904),(1514,136905372664009),(1515,139103993299117),(1516,1139541013624946888),(1518,9187519002281499877529),(1519,1441220604597854256),(1520,139104932921525),(1521,139104932823221),(1522,1089973926376145066),(1523,1090000867967975594),(1524,18438258805648117498970122),(1525,576524531696156754),(1526,842273746773524627),(1529,102816619602074),(1531,136905372663977),(1532,139104932995265),(1533,316944991036607071517747134482),(1534,224307956056145),(1535,9335174031210079510679),(1536,136905506881717),(1537,129205167079597),(1538,1094498968963309715),(1539,9335174031210750632136),(1540,16980541549),(1541,8781492448434943303819),(1542,1067475172176052429),(1543,9335174031209609765079),(1544,1441220608355999797),(1545,1058470170803527855),(1546,1121529911972421813),(1547,139104933011692),(1550,76473745663681217957617864),(1552,8966153550553756844200),(1553,9187573052624927908041),(1554,819738705199775883),(1555,9335174031211019157681),(1556,76171514199768713013887148),(1557,79173427519510),(1558,136903694917813),(1559,139104932790485),(1560,134702188298408),(1561,1139547611365736648),(1562,139104597401773),(1563,119859250946183),(1564,8892389112049942503569),(1565,9335169523761758757043),(1566,12885286934),(1567,1932094823784398907),(1568,1842034374364004401),(1569,157236001693710),(1570,34456489031063754745643026),(1571,111230362982079011971014764),(1572,36272091640008665385730100),(1573,121510599155912),(1574,1878051077896093722),(1575,1121529913046376658),(1576,1121529913046393045),(1578,1288079527045980215),(1579,136355548356630),(1580,1094477525197996179),(1582,17531416866987303042629638),(1583,13355924648406880313355),(1584,74962256325246109492125894),(1585,73148055830925404667265046),(1587,136905574113449),(1588,1080994218402029740),(1590,12618090910408166268998),(1593,139104932790453),(1594,122608432824464),(1595,616567892894377280160583205006),(1596,71939019191277631579668631),(1597,252231819058159630),(1598,139104530301109),(1599,2974031),(1600,128105185681580),(1601,11678179456),(1602,1139544862251368625),(1603,1581105),(1604,1135041812513890484),(1607,931005870027791523546487750760),(1608,32038674276311596202786826),(1609,102816082509963),(1611,8781474434036165386382),(1612,1058448728716075162),(1613,963872585308897408),(1615,14020966716625669070901),(1616,1747432393037717551),(1617,222657211752454),(1618,11806492703664504217625),(1619,1819489987075645487),(1620,120409073991837),(1621,133605831155925),(1622,1004420377198420115),(1623,129205167055002),(1624,1094503917571219669),(1626,34457448275268036261675048),(1628,133603213615274),(1629,8670987650769452613770),(1630,139102986313901),(1632,1121529913046163637),(1633,1040428282691272873),(1634,12550750355),(1636,136903762042904),(1637,977399328853729337),(1639,837769592356388891),(1640,1896072624640639014),(1641,8191340772507713200275),(1642,1103514961828012178),(1643,8191327264457341853834),(1644,9150670557278186627245),(1645,13356577678601401155658),(1647,98416425255046),(1648,8966135548799832473746),(1649,114852675792886373519163437),(1650,8486502191235264069766),(1651,307042983687456023622700843014),(1652,1094498968963571890),(1653,1094498968963571893),(1655,73450582456316567458594962),(1656,16175055023),(1657,127005875363990),(1659,71939609680754869359984774),(1660,121510666264714),(1661,1360182748199043086),(1662,128655343083563),(1663,1135039063399309484),(1664,1071959527463968938),(1665,1040449725651321031),(1666,16175054954),(1667,13873068499916429254744),(1668,1139543211641569480),(1672,576487143736950822),(1673,11437499272096421175334),(1674,19194560534),(1675,16174817453),(1677,1360113478899384337),(1678,8670987649669068832938),(1682,4722830383870988599310),(1684,1139547611231699154),(1687,837769598330101899),(1689,134154512908402),(1691,139102986543277),(1692,106114953126033),(1694,8855274888140710928435),(1695,1071959527463968941),(1696,1139547611231772898),(1697,1139544861110395091),(1699,211692274780913678),(1700,1504258906229702670),(1701,1139543212648366256),(1702,126456051392551),(1703,45943424306368812276899857),(1705,10469466139),(1706,1139547061408858292),(1709,824256600088977543),(1710,1085464278964977830),(1711,8781690634858845749382),(1712,8966189605742276296870),(1714,1071983720075149383),(1715,995415378779332754),(1718,9335124487216131694765),(1719,1139539913509036205),(1720,102816082665626),(1721,15772401839),(1723,515041091275998237371667669128),(1724,1085494518353567920),(1726,968374537145409671),(1727,73450730043779953600913542),(1728,1504311684130103310),(1729,1121518367436062921),(1730,8670987648018593210506),(1731,1058473471284658342),(1733,1139544862318518449),(1734,16175194339),(1735,8486321992267675230262),(1736,102816216883354),(1738,1139544862251368620),(1739,76473561182699992212930731),(1742,8781442908838773792903),(1743,6494042137350181625991),(1744,15906709713),(1745,127005875372207),(1747,1004403334030155942),(1748,139104060317896),(1750,1121530463741853863),(1752,1067475718978773158),(1753,12953444497),(1754,13577348635934797389872),(1755,134705611301043),(1756,139104396075228),(1757,76473745663672971284521112),(1758,1121528814205984944),(1759,139104932954293),(1760,1004422028345139366),(1761,139104597450987),(1764,1558304301117038618),(1765,9187564047073665196177),(1766,13355929156955920621615),(1767,1094503917571219657),(1768,139101979648157),(1769,136904701575369),(1771,981896331680506002),(1772,16913465473),(1773,136349643120727),(1774,131957099831405),(1776,136353804386393),(1778,100617260367919),(1780,122058744127655),(1781,8597218688323234226386),(1782,12953444525),(1783,1071953480082833547),(1784,1089973376687440038),(1785,1071984816164249742),(1786,76171514199768713148104873),(1787,9298276039463032750258),(1788,127557711364185),(1789,8634098642579275219111),(1791,1103511113872875695),(1792,1085473625149415592),(1794,119311374590104),(1795,13208386729564038815782),(1796,71939831077705953421156518),(1797,13208337187767973240879),(1798,119860794843274),(1799,8486502191231237406803),(1800,73148498426729119549341864),(1801,1135033558256771143),(1802,599232500440088165882096926854),(1803,10537345040),(1805,9187577558970112794791),(1806,73448995856160252103032966),(1807,9187577558970112794774),(1808,71939794188743396533059756),(1809,9664602193),(1810,1121523862846480534),(1811,76171182144862937689718954),(1812,9150639029324163661929),(1813,1630361895557619754),(1814,981870491076845706),(1815,8892389086209204658342),(1816,128103306305670),(1817,121506437988496),(1820,1053945129424298158),(1821,118209782366361),(1822,139104395952301),(1823,12953485487),(1824,626472622208528154501192302766),(1825,130304678707373),(1826,8966153550553756868782),(1827,842273747646120104),(1829,9298249016208954138736),(1831,74961592138866218083991577),(1832,9150404784419448447030),(1833,12953444521),(1834,981896331747737756),(1835,113643749955257346237980728),(1836,129205167063215),(1837,133605830647955),(1838,1099011914909573335),(1839,1094495120471548039),(1840,224852074258438),(1842,8670969634171383144587),(1848,842273747176317063),(1849,9335169527059689398427),(1851,76473708765688922161709228),(1852,70730720759141332610760839),(1853,995407130629849244),(1855,16711819465),(1861,1058470171944280203),(1862,76171182144862937689759914),(1863,1139544310817661106),(1864,127005875388591),(1866,71939609680763665520074886),(1867,12953395246),(1869,9335174016363987919017),(1871,71939166783244619765596315),(1873,9187564043226113040535),(1874,1004423126850265222),(1875,70373710807054),(1876,1094495120404078731),(1878,576524531696025650),(1879,100617059377302),(1880,70374851567633),(1881,9335137999664952443056),(1884,119857236893723),(1885,1288149350664855566),(1886,544997681681326127),(1887,139104933011688),(1888,14630608971),(1889,1094492919233421465),(1890,72846340961487379959759016),(1891,1139543212648317098),(1892,75264524642109965081100456),(1893,589328978649876424613101191302),(1897,3800277003555106373649),(1902,106114953109672),(1905,1094495120403939478),(1906,1094502817254269082),(1907,1094495120404390089),(1908,28455182449),(1909,76473450479738993033724076),(1910,183623408468015),(1911,1396163716999208998),(1912,6125438744705404038538038238920710),(1913,8781447412438468468878),(1915,11806492703664571342873),(1917,11437247068317056942099),(1918,138554573168781),(1919,118207768879242),(1921,139104664068210),(1922,222654258888719),(1923,9335052420824926757018),(1924,134702725259445),(1925,136905640812658),(1926,26391433494550),(1928,106106026508310),(1929,19193520150),(1931,10200997911),(1932,10134610048),(1933,8744797145060078903469),(1934,8781442908838773768327),(1935,157233317101585),(1936,601710797078850408706309669009),(1937,1630397080600928330),(1938,1058442681200550027),(1939,98967926202513),(1940,297140974715081595626671513649),(1942,127005875183751),(1943,837770148085809267),(1944,102816485187731),(1945,102816284008587),(1948,1914089222441812010),(1949,213858971246598),(1950,136905574195431),(1951,4612203994514123972650),(1955,576510784109502514),(1956,1657386792259166225),(1957,8966135553199758000274),(1958,1035927981732978822),(1959,4827792911429812183138106617438374),(1961,62126769537071),(1962,213858702778378),(1964,66524816007216),(1965,4722875425365692727313),(1967,13355960682153648021546),(1968,7626800101776549144912080545464376),(1969,4722659249834464329753),(1971,162181455118376),(1972,136904768585881),(1973,1121528812057993369),(1975,139102986281131),(1976,139104933011676),(1977,13872496542763753201720),(1978,157233853874183),(1979,563012080190840879),(1980,891425031574052344718489354278),(1982,1067482319538315442),(1983,767614100285683728870908674075),(1984,8486502191235264340118),(1987,9298276039463033053394),(1988,1139547611231772903),(1989,139104597270728),(1990,11142099159290017587238),(1991,950361788171845811),(1992,4206317070396749398031),(1993,139104530170069),(1994,1085497268340654256),(1995,1139543212648169648),(1996,1089998668676251814),(1997,73451025250240728497700998),(1999,8781713157803979694253),(2000,1071985917487882413),(2001,11585037196439035723823),(2003,6368958884011645846577117779017768),(2004,1085473075192242328),(2005,76171514204273412018692263),(2008,1135026965348057115),(2009,139104933011613),(2010,9335174029561080225960),(2011,1139547611030438069),(2013,1139544311555612853),(2015,136904701452441),(2016,576519582752784426),(2017,1010267275345448851108805279782),(2021,2398310943704054120463),(2023,34759827421229969580310534),(2024,133603213631638),(2025,70374851567663),(2027,75264524651099022461124785),(2029,216198623187353617),(2034,102816082534539),(2035,1121530462466654360),(2039,8781492448434943303822),(2041,8781442908838840901771),(2042,1139544862251368629),(2043,589329584920792334981152489639),(2044,104576326562183575138156550),(2046,9335169514413695025309),(2047,4722659249833927589905),(2048,76473745654664123098030253),(2049,9298212957725321977899),(2050,8892402614602017669289),(2053,139104060399773),(2054,111829881506892948957519927),(2055,216198623455821838),(2056,9003105606937009897652),(2058,11437823592292419944470),(2059,136905507012789),(2061,601710798849949524908637053062),(2062,8966104026351018393747),(2063,1139540463063883979),(2065,73448995856160250357997706),(2066,98967926169768),(2067,128105185681579),(2068,108203104088588605979025455),(2071,15791237168294584082458),(2072,12953264156),(2073,9335174031211019157671),(2075,157234122432526),(2082,842270998598467723),(2083,981886983817609243),(2084,1080970025589129360),(2085,623997044361407791257596911796),(2090,1094498968694833299),(2092,26391433527322),(2093,15503966254),(2094,1094498968694874259),(2095,896339318646545811890508259356),(2096,1139543762806513837),(2097,130304208887976),(2098,76473265989756617965813928),(2099,1053939631262097546),(2101,132504104632492),(2102,128108541304966),(2103,12953296912),(2104,842273747645841542),(2105,106113408557071),(2106,74962256293718160435437736),(2107,1179663),(2108,16175054894),(2110,1062978719843737770),(2111,131953073455153),(2112,824257699600760999),(2116,8966171584196203208917),(2118,73450766923757856256327884),(2119,75264524673637914204905686),(2122,8966135548799832473751),(2123,104581381609640741120475162),(2124,1053912687723634714),(2128,414381199000559638),(2142,75264635376620353927921863),(2144,13356005721448725102683),(2148,157244792987695),(2150,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x270a5a5c4b51cbd 0x21666de8a6510b2 0x1dd61c7809d0ee9 0x18ba4e1c3810aed) (w 0x2d7e1a6868d089e 0x4112500c0951401 0x2dc0184b8b82d2 0x16400980be971b)) (q (w 0x2a947778ab306ce 0x1b8c38c83751886 0x188c24a4b998e62 0xd8e1b18ce29747) (w 0x2eae2c5878304ad 0x3eec34785cd20d5 0x13744c486991b1a 0x2ebe4bb8312975b))) (q (q (w 0x27740d4837b13e6 0x2bfc4c48bad20c2 0x2ebc1bd4bad89ba 0x1a3c34686010e4a) (w 0x18062c889ad15fe 0x12ac0ea85b70d19 0x1806300872580de 0x7545cb80391935)) (q (w 0x142c26e846b0956 0x18063008dd91312 0xb3458b86db1d75 0x52c1b28797015a) (w 0x2014437883310ae 0x75440b8b97136e 0x262426e846b0956 0x2eb44d6414b9bb2)))) (q (q (q (w 0x52e300814b0e4a 0x4a21b2c4dd19e1 0xb2c18c802d0926 0x153444a81ab0a92) (w 0x26d449a85ef04aa 0x16ac05690370dbe 0x1a5c1bd868b04de 0x21a45cb88050072)) (q (w 0x205c41984ab0b6e 0x26b4037846b03aa 0xb43088504805b 0x205c5cb80390fe2) (w 0x26b403784ab03aa 0x16ac832402d8296 0x1bfc28889fd1b9a 0x219c7dd825310d6))) (q (q (w 0xcd448c851b10a6 0x9bc0d28aff10ca 0xdec15487d9013e 0x13741b288171312) (w 0x13545a2406f805a 0x16fc3cd851d0b42 0x38e41a68c210bb6 0x69403788330592)) (q (w 0xd9457f89890296 0xb4404802d09ba 0x38aa016c02d13ba 0x205a037c4c90c32) (w 0x4a604a80ad0692 0x38440a5c1ab0d0d 0x205c1378c2704aa 0x69c0168ded06f6))))) (q (q (q (q (w 0x1a7443742c98346 0x1d1c7118d488597 0xb2c3f082c90e0a 0x16c401643498a42) (w 0x128423f4365834a 0xc646f880fd12ca 0x97c1564505805a 0x1a1c1bd869903da)) (q (w 0x3ed40d445b1805a 0x205c44482548c03 0x16c428281ab0382 0x1d243a1894d0ea6) (w 0x16441c78e231a92 0xb42908601034a 0x1846151837a8a0b 0x148401686010a0a))) (q (q (w 0x205a1a4c3490596 0x17c401645058382 0x164443285b10be3 0x16c60d486110352) (w 0x12f45588c690d25 0xb40ca85911fce 0x3e2c2878c628c33 0x123415782cd0a96)) (q (w 0x386c2f28e9101fa 0x128430c90491c3e 0x2f846398fb50ad2 0xb42d881a50ca6) (w 0x17c41b245b188e6 0xd242d882ca8c33 0xd2648382548597 0x1a1c1a781ab0282)))) (q (q (q (w 0x2d240cb45b1805a 0x1c1435e87d91066 0x16c46f881ab04aa 0x28d41378239182e) (w 0x1f846f6837b102e 0xb2c0d181a702e2 0xb2e34e886f005a 0x6a22d8c0bd032d)) (q (w 0x1f8415182971326 0x16c62d887d906f6 0x12d40f689051425 0x213c1bd8121122e) (w 0x16c401686870b22 0xb41b286008b63 0x205c14b819686cb 0x219c32988f312b2))) (q (q (w 0xd942f88ab10352 0xd961378833005a 0x205c55888f310cd 0x9bc1b28ded0592) (w 0x40dc36f893506f6 0x16444588833109e 0x5c60b882cb0b62 0x27440b8db30fb1)) (q (w 0x12f20b8c171015a 0xc6409c83b917fe 0x146c4b28ebf1956 0x6a42f888c90382) (w 0xb260168ded1ae6 0x3f9a165cbff1b75 0x163c55c8c07001a 0x1a641dc85e70596)))))) (q (q (q (q (q (w 0x37c432389651d7e 0xb2e2f8802d0632 0x33ea0b8c17110d1 0x41221b2c26f0516) (w 0x163e01686531c36 0xfa402b86c900fd 0x1b343a380c1081a 0x23ac382810101fe)) (q (w 0x8ac6f68365102e 0x27413781ed0352 0x1f6471187f106f6 0x20140c9858f0322) (w 0x21a40d581711162 0xdec51a8c1680af 0x68c6f687e11be2 0x1fe0168687034e))) (q (q (w 0x6a44b281390595 0x1a1c03f83191be2 0x2e5c402407f805a 0x22c42c8817100fe) (w 0x17944af40ff80ae 0x31cc7da82cd091a 0xb418c8315034a 0x3fc6b982c90273)) (q (w 0x15c34385911162 0x321c5aa4057805a 0x3fe56f86df136a 0x3ed40d48ded1c21) (w 0x5c60168c270c32 0xb263ec88891a35 0x7546b981390351 0x5c430c8ded039e)))) (q (q (q (w 0x3024623413986f6 0x3e2c86486df136a 0xb43298be10ad2 0x20cc434837b02e2) (w 0xb2e02b8139102e 0x2ac403f88e310cd 0x205c41982cb049e 0x15c01681710272)) (q (w 0xfc203fc37b04de 0x139c0a088e500ae 0x5a40d482410d1e 0x97c4c99025069e) (w 0x1a1c0f6846b0d32 0x127c03f837b005a 0x9043478b0f0a7e 0x12c472834f0352))) (q (q (w 0x97c4c990250696 0x1a1c0f6846b0d32 0x2c03f802d06f6 0x264c8128cc503a6) (w 0x7b4235869904be 0x1fc1bd802d0d0e 0x107426a8cf88097 0x1a3c02585e717ce)) (q (w 0x6a41a788e50482 0x1a6412f8993204a 0x1fc343846b03da 0xb22025c02d06f6) (w 0x1e1449a88050326 0x2afc61088331dd2 0x21bc43481a70346 0x6ac02b804b102e))))) (q (q (q (q (w 0x121c7d5407f805a 0x2a6c025802d1546 0x166c669407f80fe 0x301434c83170a36) (w 0x2afc00582d71556 0x12c38181a5038e 0x201209cc02d1b5a 0x24ac164819315e2)) (q (w 0x20cc7748a7f126a 0x2a8c157889d02e3 0x6ac03f88570272 0x205c4378869005a) (w 0x205c47f80570096 0x2384837407f80ae 0x2e5c1278ab110ce 0x3f4056887f100a))) (q (q (w 0x1a1c18c82af1066 0x21bc434802d062a 0x4e603f804b102e 0x21a415782d302e1) (w 0x12c02b881710de 0x74c0058de50356 0x15c40b807f0272 0x24f4441866e80ff)) (q (w 0x12c82588c905f2 0xc5403f81d51302 0x38fa09cc02d0d0e 0x7544c08139130a) (w 0x37a209cc02d00fe 0x1fe09c807f03aa 0x347209cc745159d 0x196c7548bcf1b6e)))) (q (q (q (w 0x19bc33a83d7119a 0x24ec758854d10ae 0xb46b988171112 0x21a4711807f00ae) (w 0x38920b8c7d9013a 0x69445a80fd1426 0x12c02b802d2096 0x554772885684bf)) (q (w 0x213c2a680ff0282 0x15c434809d0272 0x3b040aa8b1a81ff 0x25840f342cb90ae) (w 0x33a46728a190622 0x2f3c16584471d52 0x238440b80ff0cea 0x26140b8851b10ce))) (q (q (w 0x27409c884f04be 0x1f6441988651c46 0x15c016886910de 0x3fe03f80050096) (w 0x3fc25581d52091 0x23ac07e8fd081ff 0x205c82480ad157e 0x3fc34381ab0096)) (q (w 0x3fe07f83cd005a 0x36cc016804b12cd 0x36cc07f413981fe 0x64c401880482e3) (w 0xc5418c82af01fa 0x29f41bd41e79066 0x4e40b8886f03ce 0x1fc002804b01fe))))))) (q (q (q (q (q (q (w 0xb434381e681ff 0x9e41278ab08273 0x1a1c07f826f0cb2 0x21bc09c8869005a) (w 0x5c61bd804b102e 0x3fc0b881d51301 0x41244538c8882e3 0x103c33786750712)) (q (w 0x1c1438387470a9a 0x388c13c82c9013e 0x6ac01688890fb2 0x73c40b886f10d2) (w 0x15c02580ff02e2 0x2b4489903680af 0x64c40288330356 0x5c40e7881700ae))) (q (q (w 0xc5a02bcc8701fe 0x3c3407e86990a6a 0x73c40b846b0356 0xdec04b826f0096) (w 0x1fc01680ff02e2 0x6ac788404b80ae 0x119418b80fd0d0e 0xb40258bf91a2e)) (q (w 0x246202bc3cd102e 0x2dfa03fc04b09ba 0x17745e9855f091a 0xb418b83131fae) (w 0x12c14f82a50352 0x21944d0852681ff 0x38944358f3d0a9a 0x3fc188848705f2)))) (q (q (q (w 0x95438087b300fe 0x6ac12387d9013e 0xa940d482a904de 0xb41bd804b053e) (w 0xa7c152848680ff 0x1fc18a837b0096 0x23cc33c894881ff 0xdec56d826f10ca)) (q (w 0xabc07f8df110d6 0x27c02b8833062a 0x2fe443781390fb2 0x341403f802d0096) (w 0x137483c804b09ba 0x12e63a802d8096 0x42f202bc2cb0fb1 0x34dc3de407f8c92))) (q (q (w 0x4e635e88d281ff 0x142c4db87931d76 0xccc3fa4171805a 0x122c102896510f6) (w 0x1644817834306ea 0x417a0eac02d1082 0x7541ac868f0b56 0x1af449589fd0e4e)) (q (w 0x3ae475d86db111a 0x21043ee850b1066 0x5c640b8171005a 0x146a0eac3591009) (w 0x124413786331b46 0xd048178377055e 0x1c9c420859103aa 0x1b6c44686bd1256))))) (q (q (q (q (w 0xb44198eb91d76 0x21820eac1710a16 0x146c2d58dbd08b2 0x1ea4342826f162e) (w 0x425c1bb8375055e 0x25f44ab87270682 0x3aec36d888d1256 0x1dc3c989971d72)) (q (w 0xb44fd41e786de 0x93e3c989b71082 0x292a0f3c9b703ce 0x27cc0d4425f93ca) (w 0x97e12f8d8484f3 0xe6c0d4856715dd 0x4d46978df68593 0x41d410a86a31ade))) (q (q (w 0xb2e28c82c90352 0xa3c3068e0d0b49 0xb4e2e182151206 0x172c47a8e8f070d) (w 0xe541cc8e091bde 0x263c0e286091436 0xc4e34b8567052a 0x2b521b2c5751b09)) (q (w 0x3a3413443cd8bb2 0x181a1f8c9e507d3 0x1704365860d204e 0xd3c670441d87ee) (w 0x7ec09a800913c6 0x103c3a4894d04ae 0xe244928413015a 0x29e445381ab03da)))) (q (q (q (w 0x205c0d4856714f6 0x2b5422182c90b86 0xb2634b83850a16 0x26dc05682ed1065) (w 0x15d4165817f102e 0xf041ed81a313c6 0xb2459b85d91dfa 0x314457d82af0fba)) (q (w 0x110c315847116ea 0x1a5c1c2850b15aa 0x9a4641849a8593 0x32ec00289e5073e) (w 0x37642ec8241047a 0x2b542218b7518a2 0xb2434b83850a16 0x126a165ccab0706))) (q (q (w 0x103e002839f169a 0x11662858dd91976 0x376422c840f0449 0xa543a0440f848e) (w 0xb54207881708b3 0xb242218c5116ea 0x6a4655838315f6 0xe1456a82cb0b86)) (q (w 0x95a207c50b0d2e 0x119634a894d1a9a 0x11ae3f781031041 0x7ec232c0ad08c9) (w 0x32ea246cdd9090f 0x1234255c697096e 0x170c0d4825f102e 0x126a246c69715aa)))))) (q (q (q (q (q (w 0x123467044b7824e 0xb2407782cb081e 0x32ac1c283830a16 0x110c6288afb16ea) (w 0x21b419487988593 0x103e41182cb8fe2 0x47c24d8023027d 0x1bbc7a68d00891b)) (q (w 0x2c26ec21d0d2e 0x12360778039091a 0x103a29acdd9081d 0x37641578ce1091a) (w 0x110c315847118a2 0xe0c57d80ef16ea 0xd6c7a3448d9956 0x21bc42b88331082))) (q (q (w 0xb416a853f9bb2 0x2bec1578c51091a 0x5fa246cb750a16 0x3ec484b458f810a) (w 0x205c05681708b37 0xdbc285824e8b63 0xb2c3c29030849f 0x1766419802d1046)) (q (w 0x1764420835b0e39 0x21bc42b883302aa 0x31446ec8afb055e 0x20122eccb750a16) (w 0x1d844bf8b090f9a 0x208c16588af0072 0xabc437886710ae 0x142c1648c511bb2)))) (q (q (q (w 0x2bec2ec82d5091a 0x1a5c80d42c996ea 0xe54630849a8597 0x1a5c34683870c4e) (w 0x19ac24d448d8fba 0x302c0cd45d98c56 0xe434b892f1702 0x7d466145f18352)) (q (w 0x8742f8860195de 0x17c616c800b0072 0x1dc420832307fd 0xb2c43343ff925e) (w 0xe5420883871d82 0x205c67b80ad0712 0x2234490872707fe 0x85c4d281870dbe))) (q (q (w 0x142c34b81a91702 0x40c16c800b0592 0xb5441185f10fe2 0x345410e8600842f) (w 0xca418587170d7a 0x40c10b815910da 0x208c00585f10fe2 0x85e16c82d5055e)) (q (w 0x2102165cbb90fe1 0x954191826f06f6 0x1b7c35c8935060e 0x2b408182cb0dba) (w 0x152c0d588230fe2 0xe440b86970732 0xabc16a821712fe 0xc1e721868e842f))))) (q (q (q (q (w 0x1a5c4f182190269 0x27dc791834a87ff 0x219c1e384c90ebe 0xffc42b886f1bba) (w 0x504183865f0ac6 0x152c0f881a9069a 0x18b4214848f0a82 0x142c34b82170c66)) (q (w 0x101210bc2c90fba 0x2cec1468241084a 0x5bc67b821300ce 0x2012033cc371bae) (w 0x19341fc82150292 0x5265b886670b92 0x17b486084170e69 0x13a43af89b513ee))) (q (q (w 0x219c76088df0992 0x21a40aa81491bba 0x19c42b883310de 0xe1c458831707c2) (w 0x184c5b489790ac6 0x148416487dd0a16 0x112c2488429042e 0x6a42a6862d0c6a)) (q (w 0x123c2a5854103e2 0x29fa033c6970c66 0xe1c4be8565135a 0x5547608d370992) (w 0x150442b883310ce 0x15040f881a90d2e 0x10a424786970a96 0x19c6fb8bd70a16)))) (q (q (q (w 0x15042a581f10352 0x1f7434b8633091e 0xbb2033c2170592 0x26dc0a4c75d015a) (w 0x9046d0817f01a2 0xf04035897b0b8e 0x2dc44f189e50436 0x1b4068819c87ff)) (q (w 0x90c6d085b102fe 0xb401c87dd0482 0x17c601c85b08b93 0x9bc1a4c0ad0691) (w 0x5fc0a08073048a 0x20c40b87dd0b92 0x38c41ff81ab0be2 0x74c00582c901f2))) (q (q (w 0xe440b81c90352 0x112c16d854b039e 0xabc214848f0a82 0x142c3ee821700ce) (w 0xc4424640838d2e 0x1a5c2e685d10afe 0x1f74323868f0346 0x152c249831887ff)) (q (w 0x19d22e4c6970aff 0x150229bc4890a6e 0xc4429b85418bb2 0x15fa2e4c6970b92) (w 0x197c1ff81a90392 0x19c16486970b92 0x103a1ffc0830c56 0x294c75d457f935a)))))))) (q (q (q (q (q (q (q (w 0x4fc2bf45c99d72 0xabc0d4856703ee 0xe1c69b85430c8e 0x1a5c2a584891722) (w 0x39c07082c90fba 0x19c10b83ff19c2 0x34222f8c0830c56 0xe42bf461996ca)) (q (w 0x34dc246457f838a 0x17c430c857f0352 0xabc16487dd0c8e 0xffc67080e70c56) (w 0x123603382170106 0x5fa2a0c6970a81 0x85409a408b8116 0x22406484048aff))) (q (q (w 0x1a5c6d889d7016a 0x22628583df0fba 0x22c3ee850b01fd 0x2263ee8089102e) (w 0x2b480782ed208d 0x13c4ec89b70f9e 0x205c05d837b02fe 0xfe40fd82390072)) (q (w 0x4d42bf83c105e2 0x150c2b1808916e2 0x6a41c385410a6e 0x1234564815916d2) (w 0x2472d80e101ce 0x20c1ff8ce1000e 0x1a5c10b8067055e 0x13e16487dd0a16)))) (q (q (q (w 0x2b42ce80cb1d75 0x35dc07c817f0f9e 0x242ba89e313ca 0x418c121837b1976) (w 0xef456a85ab0482 0x68c2bd83811cfe 0xe42a688b10d2e 0x3bf456a4067902e)) (q (w 0x121c7134083810e 0x142c34b881700ce 0x22c402782c90fba 0x20e458987f680cf) (w 0x20ca043c82910ba 0x208c3f880899626 0x2ee458808b90ae 0x22c4064c50b0115))) (q (q (w 0x6a410a88b88197 0x142c1b280ca81ff 0x1a5c8138e8c826b 0x3fe34b80fe82b3) (w 0x85e548905501f5 0x1f641ad81551eb5 0x21bc434890f1066 0xbb60c788b110ae)) (q (w 0xbc609f8217842e 0xf416481351dfe 0x7dc6f7850b06ca 0x19c0ac80ff03e2) (w 0xf434b804f0cd6 0x100c1fc85a080cf 0x245c04541358d2e 0x56628583651162))))) (q (q (q (q (w 0x205c458804f090d 0x32ec2ba808a83ef 0x19c0ac803903ee 0x205a033c8b10a16) (w 0x15d41b28cbb090e 0x142c033865f2022 0x19e458804f0592 0x2a8410c89ff0351)) (q (w 0xb545398cbb0016 0x278c4c841598aea 0x1a5c1e68225026a 0xe407c802d0fba) (w 0x13c033905d02b2 0x264209ac50b0592 0x4d410d823b02de 0xe407c802d0fba))) (q (q (w 0x13c033905d02b2 0x264209ac50b0592 0x32ec2d489e300d6 0x1a5c01c80f9026a) (w 0x417416487dd0a16 0x21ba09ac067005a 0x22c436d89570cfe 0x3aec823818882b3)) (q (w 0x86e45888b283ef 0x3abc0d4821507d1 0x180c0fb80fd012a 0xd9403386970436) (w 0x5ba10dc50b026a 0x20c0bf423b93c6 0x1f7407c821b033a 0x1a5c82e823b0592)))) (q (q (q (w 0xb409a850b06ca 0xfc465d408380ce 0x48475781a9042a 0x1a5c03381350106) (w 0x27fc32f40678a16 0x20e82e8a730016 0xe5c09ac0490339 0xe42c18387179e)) (q (w 0x2b542e181a90592 0x142c0338697083a 0x112c16c86328437 0x86c6ec84648477) (w 0x7ec041823b0016 0x13c1648cbb044a 0x107456a85c30352 0x19c40b850b0d2e))) (q (q (w 0x86e4cb85c88107 0x120c24785830269 0x6a48088ce10cbe 0x10741c38ad50b86) (w 0xb24004869700ce 0x142c04182230072 0x2b410d875c844b 0x10a4241848f0092)) (q (w 0x2f3c33a421b8a16 0x86c1e6cac9072f 0x894016884102fe 0x1f740fd822300d2) (w 0x2407c89e3102e 0x20c1c385730072 0x2b542e181a90592 0x19c2858697083a)))))) (q (q (q (q (q (w 0x123c024814880d3 0x2b2415784290906 0x5fc4db83971bee 0x278c40b87dd1462) (w 0x15cc01c800901f2 0x170c0d482c9070e 0x19c285841d15aa 0x1a42d4806b0782)) (q (w 0xb6a035c0830d2e 0x6720a4cdf7069e 0x123c02481490b06 0xe400489e30906) (w 0x170c0d482c9070e 0x19c285841d15aa 0x20c035869700d2 0xb241c38573079a))) (q (q (w 0x107456a85c30352 0x12628580670d2e 0x160c4dd8bcd0339 0xb24808865f1ed6) (w 0x6a4024825f052a 0x19c20e8ad50b86 0xa543a086970a16 0x2b542e181a90092)) (q (w 0x1a5c033850b083a 0x2fdc0f68dc08093 0x1a634b8df500cf 0x2712035c1ed0631) (w 0x2b24248806b1026 0x1a60d1869700d2 0x3c4c36f89b50741 0x205c56486750a9a)))) (q (q (q (w 0x237407e848b0922 0xb434b8bc30632 0xb2402480690346 0x526157853e8107) (w 0x5fc00580810339 0x1c1435e81890282 0x5c4434827f04aa 0x210401c87dd015a)) (q (w 0x3f420b8c02d102e 0x3e40b88a410922 0x6ac0e381c10072 0xb24024806920ba) (w 0x5c64778a4080d3 0x2b2433a81f50105 0x1a4164848b0922 0x21a2034c0690632))) (q (q (w 0xefc46840839ea6 0xe40168fa8838f 0x1b40b7421b851e 0x400c33e85ee844b) (w 0x2bdc4748131136a 0x21a4789827f0dbe 0x372c40b8841015a 0x1cc112819d04da)) (q (w 0x1a5c0bf814102de 0x672039c02d0b22 0x9fc43442db810a 0x1f7416d8072872f) (w 0x5c4016850b0092 0x6a482e80f901fa 0x122c33a854d00d2 0x48416484911592))))) (q (q (q (q (w 0x84c13640738632 0x75404a83a193ae 0x4840d480730b62 0x12434b81710632) (w 0x1244319407380d2 0xb40cc41718622 0xef43138a8a83ab 0x3d471d84b5122e)) (q (w 0x5c402782c90cbe 0x3d60398039039a 0x66c0668e1d1fe5 0x18ac0058483027e) (w 0xe40e680f50c5a 0xb2434b80fb03aa 0x5c4034905d005a 0xf1c0bd40cd80e6))) (q (q (w 0x3d6431883d10fa 0xabc07dc9590a7d 0x5ee016850b0c5a 0x245c313906d0935) (w 0x5ec32f8e3b096a 0x13c1648039039a 0x5ba0bdc07302e2 0x5be134817f0426)) (q (w 0x5ba0eac0af0015 0x6740ea82db051a 0x5fa0b7c02d039a 0xb6c0b781d9186e) (w 0x1f7428586970352 0x1cc034802d009e 0xb240bd80f9019a 0x242440b40cda0ba)))) (q (q (q (w 0x2c47281cd03f6 0x5be16a81ab1702 0x5b45b38f3303b1 0x33416a8b2b02de) (w 0x142c82e806900e6 0x2c8424d4069809e 0x120c1df4073979e 0xe1c0398ac90af2)) (q (w 0x9041a58425080a 0x8447f78711047e 0x33634b87dd1a7e 0x2ea0b7c697154d) (w 0x141ef802b019a 0x1240eb802f0a16 0x76c01080270592 0x2ee0d1804f00d2))) (q (q (w 0x2ec020c2170081 0x33842418675157a 0x334808865f000e 0x142c00283df0056) (w 0x76c0108027005e 0x12403481a303ae 0x22a05dc2c9009e 0x15c419417b80ee)) (q (w 0x84e209805790ce 0x2ec1478dcb0b9e 0xf7c06690110cbe 0xac0108027005e) (w 0x1a5c0eb81db000a 0x142c024804f0592 0xe82010c1a300d2 0x124417840278d2e))))))) (q (q (q (q (q (q (w 0x197c335800919c2 0xef416480692022 0x142c02781a30af6 0x2d408f8040805f) (w 0x142c01c8027005e 0x197c33580210092 0x15ec16480692022 0x1fd2017c04f0346)) (q (w 0x10604387fb153e 0x3b2c77f844b0bb1 0x9c14680af0162 0xec40208039005e) (w 0x13c28586970af6 0x197c01081a30092 0x153416480692022 0x2b40138816805f))) (q (q (w 0x372c02b4041812a 0x142c0248697005e 0xb2403490110cbe 0x21e23588b4805f) (w 0x142c017812d0115 0x396c112402f80d2 0x3364d781588177 0x26dc066804103ed)) (q (w 0x1824209802e819b 0xe46d8828f11ce 0x1dc066804103ce 0x84024850b0d2e) (w 0x10603490110c6a 0xfaa066cded0071 0x33412780950f3e 0x12428589b70082)))) (q (q (q (w 0x84c39540418042 0x12428586970196 0x197c06680410326 0x32e16480692022) (w 0x33600380090169 0x112c0bf80e10c65 0x1f7404280b103aa 0xbb2042c50b0176)) (q (w 0x142c042819d051e 0x32c0248021004e 0x239c17640bb8082 0x2ec48b802f0826) (w 0x142c0138085033a 0x404432f80210092 0x1dc02082c900d2 0x38482a402f8196))) (q (q (w 0xe4045404181f2 0x142c0658077005e 0x163c0cc402f80d2 0xbc3ee8615033a) (w 0x9b2042c2c90082 0x25405688170422 0x1dc68b88b08177 0xdec14e81608197)) (q (w 0x1fdc596882881c3 0x56659687f081f3 0x2ec37041d59046 0x2140a080cb0d2e) (w 0x15e2042c02f0042 0x101445481c700e6 0x74014834b084a 0xa3414780b5004a))))) (q (q (q (q (w 0xf7c45c826d047e 0xe46d886ef0422 0x68c010802f010a 0x13c16487dd0d2e) (w 0x76034850b0092 0x71c09f81790119 0x7cc00283df000a 0xbe0ba8a508043)) (q (w 0x7cc09f80211346 0x120c248848f0352 0x1f746fb8ac90af2 0xe4285804f0592) (w 0x109400e80490ba6 0x8464089168043 0x26bc4484021803a 0x1ce458885710ce))) (q (q (w 0x1a5c010826703f6 0x8601c850b0092 0x1edc3d8867b0cc9 0x224421487c709da) (w 0x7ec5648dd910da 0x27141338df50a9a 0x6a44378867052a 0xb2434b802110ae)) (q (w 0x74034850b0092 0x2c44b840218072 0x6a4149826b04ce 0xe40108085848e) (w 0x8611d801d0d2e 0x3762046c2e5017d 0x1a5c03b88b10b06 0x1f6404288168197)))) (q (q (q (w 0x40c0658a7709f2 0x840d488230fe2 0x8ec00e80690d2e 0x2574665895a8043) (w 0x6ac309884115fa 0x2714434837b1046 0x21bc06581f103da 0x8419a86970352)) (q (w 0x8600e80690092 0xd6c40b8e531081 0x21a444885ad040a 0x21bc4338833135e) (w 0x142c45888570352 0x5540cf8840810b 0x208c41981dd0b06 0x1a5c42b81a910ce))) (q (q (w 0x404431a865f010a 0x124034801d0042 0x33200ec2c90a16 0xa5413488c516c2) (w 0x3a2010c0090452 0x10a4264897d12ee 0x60a010c02119c2 0x353410280ad0206)) (q (w 0x8401c88170fe2 0x208c4198155078e 0x1a5c0d4885710ce 0x38f4027850b0592) (w 0x269a010c01d0fba 0x68c2e6821b1572 0x7402787dd0d2e 0x104c5e680568093)))))) (q (q (q (q (q (w 0x401202bc6970c1a 0x1a634b8387179a 0x15c2e581a90096 0x74164869711ba) (w 0x12e01080490a16 0x1ac15381210339 0x12402581a9005a 0x1f7434640218042)) (q (w 0x20c4204049803a 0x226c41f404b805a 0x22bc4a386bd105e 0x2374137806b01fa) (w 0x164434b804b102e 0x3aba025c1a3005a 0x3da02bc0390242 0x3d82041c695015a))) (q (q (w 0x20c1b8827f1666 0x234c3e386bd0f62 0x1ac46e88171082 0x68c01685910d2e) (w 0x2160168c3c8107 0x237407bc2930339 0x20c07e8085102e 0x1a5c02486350096)) (q (w 0xb4010850b009e 0x3a6a025c0570346 0x740258d290906 0x10461b89908097) (w 0x1a5c134803903b2 0x418c016804f0592 0x6a434782410486 0x142c00e804b0fba)))) (q (q (q (w 0x15e46b88568083 0x7da041c50b0b22 0x20c41941759166 0x10418c4083812a) (w 0x21440b40418106 0x10407e81711c12 0x12c0d4868f0482 0x10600e87dd0d2e)) (q (w 0x323a025c4912129 0x26b4434886d112a 0x216075881a8107 0x20a075c155033d) (w 0x13c3e387b10c6a 0x1048088647135a 0x21b20b8c021003a 0x1f1c3d888651cae))) (q (q (w 0x3ba0bcc9ad10d2 0x126c0c88a910766 0x12843f8863319c2 0x1eb446183290852) (w 0x219443388231066 0x5e4434804b10ae 0x191c4d68a7f12fa 0x5c4436850b0c6a)) (q (w 0x1048088647009e 0x1fc2010c01d0042 0x395c041832913d6 0x21b40aa87c70f62) (w 0x2194411883310d2 0x13c28589ad10ae 0x2d12020d0110c6a 0x3f4757404b883a))))) (q (q (q (q (w 0x20cc7e98a87102e 0x171c0d4817190ae 0x142c02589ad15aa 0x171434741798d2e) (w 0x12c3ee804102f2 0x1a5c285801d0042 0x8600e87dd1ee2 0x74020c7dd1ee1)) (q (w 0x212c3e187f882f3 0x31ea0c1c82b1102 0x67e40e87eb015a 0x5b40368ef31675) (w 0xfc38a406d86a6 0x87400581c78386 0x8ec285869700da 0x189c24784910042))) (q (q (w 0xc2036c0390092 0x70c01f81411782 0x1af403687cd069a 0x123c2488077115e) (w 0x12431380210072 0x1b40c8806480db 0x189c010823b0a16 0x142c032406d8092)) (q (w 0x752032c0210476 0x4d41c341d980ee 0x5040ec41358b96 0x7cc5c641d9869a) (w 0x215a0edc29103da 0x76c1bd41e79016 0x25b400581d90326 0x8411d806d00ca)))) (q (q (q (w 0x124313848f0922 0x12440248627062e 0x2f341d684228093 0x196304860f0b96) (w 0x12aa036c6971e41 0xe7c1c085d50446 0x23d401041d9800a 0x47c26e81db8c66)) (q (w 0x124520804f0072 0x270c2ea42138042 0x21a209ac1a3026a 0x7ec42082178ada) (w 0x1a3c09a804b0956 0x9ac0fc8467102e 0x743ee869706f6 0x124c02781790a16))) (q (q (w 0x7c012802b0592 0x1245208213024e 0x210200fc0210476 0x4d6233804b9616) (w 0x9bc0bc821b80ee 0x8941528c56844b 0x290410980fd02f2 0x12440b801f0042)) (q (w 0x8943cf80f6844b 0x49c0158025003e 0x124520823b0426 0x9bc025401f8042) (w 0x76447a80291e3a 0x1dc34786970346 0x15cc032402588ce 0x12e2e58295070e))))))))) (q (q (q (q (q (q (q (q (w 0x1a3c0258e3f0049 0x142c00e87dd0d2e 0x5e40108a410c66 0x12400f849b009e) (w 0x1dc20740258592 0x17145ce8a9481ef 0x8428582c90956 0x49e3ee801d0d1e)) (q (w 0x419c109c59f069d 0xa944d681d9015a 0x1a3c09380f706f6 0x1f742858025102e) (w 0x18cc15781a3003a 0x13c0bc80211482 0x96024801f0936 0x1f1c093c7b10105))) (q (q (w 0x18d43ee868f0096 0x1dc34b804f1482 0x126c01280391c7e 0x5e4024862b003e) (w 0x7e164801d0042 0x960b68b6709b9 0x71c024c48303b5 0xd3c10e84890916)) (q (w 0x7c2418a41004a 0x84285804f0476 0x1dc12d8212804b 0x172c2bb81f9012a) (w 0xfc0e180311152 0x394c0128fe50092 0x122c0bc804f0966 0x74347801f0912)))) (q (q (q (w 0x26ca012c0210fba 0x12fc1c085d5052a 0x142c34b825f004a 0x68c0bc80210592) (w 0x1f7400e868f003e 0x26b445e8182804b 0xdec40b803908ce 0xabc25086971366)) (q (w 0x84520862b0c6a 0xe425f84830c66 0x7c0bc82c9004a 0x1c9c3c38840807f) (w 0x2dc12982a31156 0x7ec54a8031012a 0x68c4d685d50956 0x7b413788170072))) (q (q (w 0x12415280f68093 0x12fc1c083bb007e 0xabc34780250072 0x122c24486331482) (w 0xb243ee801f0906 0x5e4010850b003a 0x9618381a8803f 0x3da01fccbd0351)) (q (w 0x9415782d506f6 0x22e2012c039007e 0x84416a868f0482 0x7c01281a9060e) (w 0x13c00e802102f2 0x2c6a00ec7dd0d2e 0x7e43487d91c46 0x34fc1468fa10782))))) (q (q (q (q (w 0x6a4285869705a6 0x8600e851b0282 0xbea012cdd90269 0xe043e4802501c2) (w 0xf0403a8e0d07b6 0x1a5c13782411f42 0xfe1a781410a16 0x940cf827f01f1)) (q (w 0xdec50384671bb2 0x8401c8817007e 0xabc0d486970a36 0x74312868d05aa) (w 0x861a781410fba 0x37641a7814115b1 0x219c1e3801e804b 0x1c44146801f90ae))) (q (q (w 0x8428c80251a7e 0x1a340d4850b0d2e 0x5043ee801d0c4a 0x276c3384021869e) (w 0x1a5c69f892f051a 0x8400e86250352 0x15ec61c819c804b 0x2f3c25886c507e6)) (q (w 0xfe34b86710cde 0x14424584890061 0xe040c98671016e 0x1d41ed8e550016) (w 0xc601c834f0a16 0xc45ab8bcf0ce1 0x1a5c28c81d7007e 0x8416a82d90352)))) (q (q (q (w 0x7431280250072 0x21a426282ca8063 0x215c437882310ce 0x146c79e850b007f) (w 0x9401c88170062 0x1a3416a850f0042 0x863ee801d0c4a 0x205c01f8dbd0a69)) (q (w 0x8f4812851b0072 0x142c01082190422 0xb5415781a90a1e 0x1f7400e86250d1a) (w 0x960d48c030043 0x37643e2803902b1 0xd340a087dd060e 0x2c7c43440319046))) (q (q (w 0x79c4fe84132182 0x205c16580ad0db6 0x1f1443388570072 0xd340a0850f0062) (w 0x21bc285801d0a36 0x6a441187dd060e 0x4c2018c0250042 0x24cc4288817136e)) (q (w 0xd340a080310556 0x6a401083070a16 0x74012851b0fba 0x120c2578b108043) (w 0xc628c80fe804b 0x81436d89fd1c55 0x215c41988672192 0x206a024c50f007f)))))) (q (q (q (q (q (w 0x22bc46b86bd06ba 0x1b72027c02d0097 0x20cc6a690c919a2 0xa7c304854d10ca) (w 0x215c02788b10b86 0x142c0168697015a 0xe440b80490a32 0x6a4287850b1dba)) (q (w 0xdea024c021003a 0x1f74024868f0482 0x3c6424d40498352 0x188c45482690a7a) (w 0x1a342e890631b62 0x12403b86970d1e 0x740d4851b0072 0x6a43ee8cbd0fba))) (q (q (w 0x20cc0aa801e809f 0x7e147828d10ae 0x2f7c566831d1881 0x1e2c27487310e7a) (w 0x161c20b84150eb6 0x104c30689af10d2 0x21bc1ad8867078e 0x7ec4fc834280a3)) (q (w 0x1440f3809504d2 0x21041e3835b02aa 0x21bc411883310ce 0x146287801f10ae) (w 0x1d603b818f02e9 0x166a05bc0950a16 0x1b6c4be89570d0a 0x21040fb8833132e)))) (q (q (q (w 0x2b32070c077136e 0x3e643080f7864a 0x20344108831107e 0x3d403b88b70e4e) (w 0x4f433a849b0852 0x2cec070817f026e 0x14f404a80b7019a 0x90c6d882690a62)) (q (w 0x1a5c02885ab20c6 0x13c00f851b0fba 0x6a401080490072 0x1032027c50b003a) (w 0x21a43a280519c46 0x3e841e0907700ee 0x13c01882d3051a 0x6a428586970072))) (q (q (w 0x1672018c049003a 0x28a43f8404f80ae 0x3864118841016f 0x3d8a07acc7f0819) (w 0x12c3f740ff86b6 0x4c640b80ad031a 0x8428580310115 0x572018c04900ee)) (q (w 0x171c120851b1b46 0xc5c07e868f00ee 0x4d63ee868d0c4a 0x2b7c40b828d0fb1) (w 0x2f7c393888d2192 0x2104137815510de 0x4a442a87d6826f 0x4f60c48adf015a))))) (q (q (q (q (w 0x1bec38682c50419 0x40435386b31942 0x1a5c13781290316 0x5340a885810456) (w 0x4f45a9835b194a 0x1a5c4318831107e 0x22bc35e88b70e4e 0x4f603b86950d7e)) (q (w 0x1a5c46b81370251 0x1fc409e883300ee 0x142c09a82fd0c26 0x7c63c41298a36) (w 0xfc40b8cf3039e 0x142c34b81290a32 0x33cc01c401f8a1e 0x189407d41298242))) (q (q (w 0xc400f8e3b055e 0x142c00e81a90092 0xa3479240fb8042 0x146c5eb80fa826b) (w 0x124018801f0252 0x743ee81a90042 0x28f4811831a803f 0x7c34b81c1192e)) (q (w 0xa4c34b8d9c8043 0x99c2cb868e8063 0xa4c00e87dd0d2e 0x165c1344049803e) (w 0x5ec03a80950d1e 0x743ee850b0d2e 0x7c1498f250042 0x62409386dc80eb)))) (q (q (q (w 0x316431781410c6a 0x2cc410f88f5012a 0x7c475f8d4b00ea 0x112c01085190092) (w 0x3c9400e80310016 0x5d2024c01f0526 0x316203ac0771cb2 0x21a07dc21f1266)) (q (w 0x20c2043c07711ae 0x142c03b80870096 0x142c03a80fb031e 0x3c94018800b0042) (w 0x22a025c01f0526 0x1d62858077031e 0xe1432f81490c5d 0xeb421040878a16))) (q (q (w 0x24c45480d10936 0x66408d8917010e 0x2cc413581ef00ea 0x1a5c02580951be6) (w 0x2c22580210346 0x7c1498f250062 0x12b43b740498092 0x39464c808a8097)) (q (w 0x142c077849b0236 0xe7c005844b00ee 0x2b2c03480310706 0x8400e85190092) (w 0x1d600f82931e4a 0x11a431782d90115 0x2b2c0348075095e 0x8403b850b0092))))))) (q (q (q (q (q (q (w 0x3c94018800b0896 0x2f62010c01f0526 0x191c55c804b1476 0x20ba024c01f0fba) (w 0x1dc41f87d51d62 0x20cc0a08cae80d3 0x1f6404e88d71686 0x8403b850b10ae)) (q (w 0x14640b988168043 0x5ca03ac03908ce 0x1d400e408788ce 0x23940b840758042) (w 0x1dc34b86090b2e 0x7c45e181708127 0x7c28580750126 0x5c203ac01d00ee))) (q (q (w 0x21c28c80771c8a 0x146400f850b00ea 0x8440b8039003a 0x50447e85a480eb) (w 0x13c303834d119e 0x2b43128bcf0b82 0x9bc153866f0cea 0x7428c850b0d2e)) (q (w 0x13e00f804b0ae2 0xeb43118bbb0935 0x2b45e783870ce2 0x13c30786090b82) (w 0x205c00e80770d2e 0x12c2b880210072 0x2b9a025c075003e 0x1a5c03a804b00ce)))) (q (q (q (w 0xe5c420404b803e 0x19e05b8822809f 0x13e03b8841009e 0x8401c8817015a) (w 0x8432e404b8096 0x5c2010c04b062e 0x142c025802105aa 0x205a010c077003e)) (q (w 0x28b446e803f807e 0x143c285869700d6 0x8428d81c90346 0xfa025c01f003a) (w 0x15240fa8def1786 0x7240258493147a 0x7c287850b0d2e 0xfe00e80210a36))) (q (q (w 0x208441380011035 0x1fac589882e8003 0x12e03b881d107e 0x15ac17784890ce9) (w 0x1fbc07587f480eb 0x22442b40878fd2 0x12c4118077010e 0x8400f850b03ba)) (q (w 0xed43e8404b807e 0x274135826f0526 0x1dc02b4087812a 0x1a202bc0871066) (w 0x20fc41788d71402 0x71403a807700ae 0x142c34b804b0072 0x74010851b003e))))) (q (q (q (q (w 0x1d9c436404b807e 0x1284012884112ba 0x7e4225852f0936 0x33c022806d0016) (w 0x3bfc025803f0fba 0x146c00f81c51bde 0x9634b801d0042 0x21044348f490fb1)) (q (w 0x153403b88b70f2a 0x94022c0b51cf2 0x71434b8def04d6 0x7400f80210a36) (w 0x4fc017819a804b 0x152473c84930912 0x940fa81f30526 0x7c0e2804b0d2e))) (q (q (w 0x9600e80210a36 0x9401f826f0435 0x37bc022826a804b 0x146c0e28697004a) (w 0x9600e801f0042 0xbe4338ec11f81 0x142c1498cc303f6 0x8428d80770a1e)) (q (w 0x1d4012801d003e 0x74010851b003e 0xe40278816804b 0x205c056803f004a) (w 0xc4c1f54025804a 0x8400e851b004a 0x189452e4045803e 0x9bc070404b8d1a)))) (q (q (q (w 0x19a027c0771436 0xfc01c807704de 0x7428d80250626 0x12da02bc01f0042) (w 0x72c52e862905b2 0x1941c385491af2 0x183c30484270b96 0x13c2b3869700ae)) (q (w 0x94189803f0072 0x7c0d180210a36 0x3e4c1c34057803a 0x15c15386691316) (w 0x1f74022804f1082 0x941898039007e 0x7c010801d0a36 0x403b8130808b))) (q (q (w 0xc4c40b8039008a 0x148401f801f004a 0x142c010801d0a36 0x433433640218c26) (w 0x844ee801e804b 0x146c6fd8f4e807f 0xe2022c1a30d2e 0x13e010801f1ca6)) (q (w 0x12401f89ad0192 0x3df2024c021005a 0x124346868f0c4a 0xba024c01d0fba) (w 0xa4466181fb135a 0x142c346804b0c8e 0x7c0d1850f0fba 0x12428d803f0042)))))) (q (q (q (q (q (w 0xa44022402f803a 0x15e4d681308097 0x402b856b1d7d 0x1484017804b102e) (w 0x142c30980490a36 0x84016801f003a 0x1f62000c04f007e 0x20140c9801d95ea)) (q (w 0x22bc35e870f005f 0x215c41187f10206 0xb402780010196 0x6285801f0042) (w 0x21047ac80551169 0xc3400e88050326 0x1fc419481030e1e 0x1f1c35c88af0d7a))) (q (q (w 0x8639b8840803f 0x2b340c48a2b1065 0x208c0c7801e807f 0x22dc39380210d2e) (w 0x126437850b10ae 0x1243ec809d007d 0x21b4000884112ba 0x22bc35e88b70e4e)) (q (w 0x20ca024cdd910de 0x37243c28867118e 0x6444db8805134a 0x1d8400f80390092) (w 0x434b8823115e 0x215c4378dd910da 0x734021401f8a16 0x2b404b85d7102e)))) (q (q (q (w 0x84566803f1066 0x22dc45787270d7a 0x40168841059a 0x3b0c42087f10666) (w 0x3764437801f005a 0x1a3200fc86d0002 0x1f7400f80218c9e 0x120c338401f8002)) (q (w 0x7c000864b0c5e 0x1dc07f8840807f 0x158c6a688168087 0x22c458830f12ee) (w 0x10c44d86dd0d72 0x19bc0aa87f10206 0xb34419882312b2 0x21bc01f82af05a2))) (q (q (w 0x215c00f864b0082 0x20f2000c0010a16 0x7e4cb87ff06da 0x16a201fc35b0ab5) (w 0x2a020c5a120c6 0x2e1a021ca430dfa 0x2abc01e404987ae 0x8d4357404b8c96)) (q (w 0xdd40f28685193e 0x8b437c404f86ee 0x15e1a0833f00be 0x19604f82810d81) (w 0x19e1c785111551 0xfea034c6bd08f1 0x1b634b8095015a 0x44c35e8adf0fa1))))) (q (q (q (q (w 0x10aa03aca75115e 0x27b43c840878152 0x333c4104089939e 0x2546f988168127) (w 0x1af434b88b51e26 0x2d9c1a740b7915e 0x234c0348c4c8193 0x1a605683c701d2)) (q (w 0x35fa065c41b0ec5 0x1aba003c0070002 0xc741908ca11f1a 0x80c0528d2481a3) (w 0x3860868efa814b 0x3ae0f581e10a4d 0x3be6de83fd14c9 0xe546e78cd71721))) (q (q (w 0x3ee2f085190002 0x380207fc0010d31 0x144441a410d958e 0x363c4134127906e) (w 0x118c26985028253 0x236a098c68d0c56 0x1e042b04137840a 0x5262f08d60827b)) (q (w 0x24620acc6fb041d 0x2d645a2415d8002 0x3b220b6c5db0b7e 0x5c61138dbd03da) (w 0xe1a0b9cc2706f5 0x24420baccb11b9e 0x9f45a741798cda 0x1ebc683886482f7)))) (q (q (q (w 0x268466d4183916e 0x201a0c6c86910ce 0x213a0cdc87706da 0x1f6442b886b1a9e) (w 0x5ee0bd8694833f 0x20cc4348f7710dd 0x71e3ab847c8383 0x72e566888f1135)) (q (w 0x29047a580ed1655 0xa3c6ae40ed85aa 0x2a620ebc1cd0422 0x236c7c841d99f0e) (w 0x14520edc20511e6 0x6843748f051a4a 0x76c13a827b0d5e 0x2d920edc2051032))) (q (q (w 0x2c041c383ad1746 0xe1c61185dd0002 0x2f3c5838ab71306 0x320f0c56301de) (w 0x17743028549170a 0x12b42218a9c83cf 0x21020f5c0010706 0x1fc24a41f18326)) (q (w 0x1fe0008bcf070e 0x25841f48cb90a39 0x87c2f18b310532 0xce019809883ef) (w 0x26662087ab0c81 0x87c2f18e8d1cb1 0x80e0818ad683f3 0x176c5d3420d83f6)))))))) (q (q (q (q (w 0x29d406c84c88427 0x8664578761029e 0x87c609889f17c9 0x195c346421b805a) (w 0x89e0fd8264844b 0x297a114c56316c5 0x947cb423f88e2 0xdbc03b84ee804b)) (q (w 0x93e01688408487 0xcf212dc5e11f35 0x13ec21484e10782 0x10c4310425f9e0e) (w 0x1e3c35386f10572 0x17ac2de86430f1a 0x17400a823503d2 0x381c12b8d11074a))) (q (q (w 0x10d445f8695129a 0x3f041f38a7f139e 0x18dc2d642358a22 0x9b61b88b2684cb) (w 0x2bd213ac35b1669 0x21aa13dc09d0a76 0x1dbc1c341498292 0x8141af4281979e)) (q (w 0xac415d81da854f 0xa9c4a689f7057a 0x21aa0edc695086a 0x2ca475642a799d2) (w 0x208a155c2bd0a72 0x189c34642b1805a 0x193c6cb42b9889e 0xa4414581a91972)))) (q (q (q (w 0x35ca164c37b0532 0xb2e65781690a1a 0x2c06484cf1561 0x331410d851d0596) (w 0x3654657821f02ee 0x32614c82c90d1a 0xb442789ad00e9 0xd340a08653052e)) (q (w 0x6a4064829905f2 0x212203ac37b0522 0xb416480750422 0x32611c837a80eb) (w 0xdea10dc02d1092 0xb260d1868f146a 0xb40a189ad1165 0x9041a78c170282))) (q (q (w 0x6541bd8d170472 0x50e10d8075109e 0x345c14e8e330591 0x3241a7807506f6) (w 0x3e240b940c98286 0x3243238d950287 0x13ec0cf417397f2 0x205c33a84a1032e)) (q (w 0xdec15181f500ea 0x194c0b980c90352 0x194434421b9fce 0x205c43288230fb2) (w 0x207c519406582c2 0xdec0fd826f102e 0x5cc10d8be317ca 0x10dc075005a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16309280983),(1,220453289410566),(3,1094501167717859475),(6,133605495619799),(7,53174921293828390166853875138845392906),(14,19194314774),(15,1135009371148263485),(16,139104530170037),(18,139104396075184),(19,70730388533078430749868174),(22,1581239),(23,157243115012118),(24,1004398935513636999),(25,10035389090458142646279),(27,46528334626506628647457288874960748550),(28,14966702233),(29,1139544312495554741),(30,9187577560622870315190),(31,38690238400125902631952432),(32,8781708649256550039720),(33,824258249356419210),(34,579424553153906724231464738985),(35,1080966727188471920),(36,8966176086146227085451),(37,1121529913650462901),(39,960756330244811219745385226300),(40,1504281447962853390),(41,1080992568060379280),(42,130845172359183),(43,6368939076971017257972522568499240),(50,8855473083362116239447),(51,108203325485551235583762519),(52,7084031659498214383642),(53,100617193595030),(54,122607359049743),(55,7343088965789655503639749220188186),(57,1135039063197958186),(58,1139528366422450351),(59,1572993),(60,9187568552323835101357),(63,75264598429080214484648136),(65,113648177709826069652488308),(66,9150449853955188408377),(67,27506272503542194532114442),(68,1032518465439183130984138104887),(69,981886985563209856),(70,34456525938062699905761286),(72,183623811121199),(73,981886985562406939),(75,133603213631627),(76,21270183530899178409064774434367635505),(82,4722830386070548766731),(85,1508731716511252494),(89,8523413698176286384262),(91,1049461320066269206),(92,114852565094406983399596124),(93,1071959527262568463),(95,34456525915544701768908806),(98,100617260572810),(100,1139528366422450349),(101,13577380161132188672017),(102,9866182799),(103,1040428282691068039),(104,960732746783178471124440047654),(105,563009333223759931),(112,11437373171306787553299),(113,954879131560116373),(116,3408064),(117,1612345298024603689),(118,8966135553199758074039),(119,1121528813870227632),(122,199566729756686),(123,11806479223652350386231),(124,792356586586802898517442912311),(125,8966176092743297212554),(127,16309403863),(134,76171219020334485361557681),(139,25993897478173524536410118),(147,8634112156672665083962),(148,8634112154473641828406),(151,118210050842771),(152,76473561196232233517809819),(153,563016481593196636),(154,1058442131310518411),(155,91277847448039477437923375),(156,2351296),(157,40686628233238),(158,15053083657681976754216),(161,9335174031211019198657),(164,1058472919313989746),(165,136901748514855),(171,1824007880823758854),(172,14905446625006609326090),(173,27202970889757340920266758),(174,133606837936343),(175,120407060603014),(176,16107307089),(181,67103500542408130997485714),(182,9335137998015014084826),(183,8892375601248845799566),(184,75264524664630714949877934),(185,9335174031209274024123),(186,1094503917571219660),(188,1139543212648366280),(189,70373106638865),(193,9150620958850762547288),(198,109417084915129658790273098),(205,9298194926832661831741),(207,73148055830955095239622703),(208,222104838832168),(215,31131758528153741401669642),(216,13208413748962376736809),(222,10847144907794660253719),(224,1135039059975479343),(227,1932092624492707862),(229,4612095881731566403606),(234,100065759723546),(235,8892172917275381571719),(236,623996742166783320956839018631),(237,38690238422652146703327279),(239,792375319292005981896594251817),(240,9187573055923462791344),(241,2353044271366085089298874074783786),(243,5132051341429490740997626040557734),(245,1121529913314828501),(248,10537279552),(251,76170997641370311213834382),(252,9298240006267967332527),(254,1121515067021893786),(257,2029358046731506491409),(260,2515296122368783587787465577086982),(261,17531121683048928624328710),(262,6309034197579605418001),(265,132506923155609),(267,1080899648455303210),(268,70374851690515),(269,9335174015264946086040),(274,139102986608821),(275,792729752825872427),(276,623997044324505298112966164651),(281,1053964373293752467),(282,21270163236108662985882585866734747686),(285,1094498968694907027),(287,74055451198996002899206298),(289,292766415130648598),(295,1499200),(301,8966176092743229816966),(303,4126130632636805403974371225820104741190328347),(304,13208990271837423026246),(305,1090000316467355818),(306,4612231017211802509372),(310,7464553205552632735953291902951481),(314,940909693458729988909940875323),(316,1139531664017686696),(317,100955858475349576912601105),(320,1121529912308105416),(339,1017933926738837618),(341,4503239691821367914301845013979178),(344,1581110),(348,9335146993668389757083),(355,842273747377684630),(359,102816485163155),(361,8892402629446565486765),(375,1121523314097250473),(378,126034796609696959604080660),(413,1360149214235320362),(420,26391433494554),(424,9187455941986816770182),(432,9335137996364538454189),(433,114852675792886373519155245),(434,8670987650769452753071),(447,216059672625224),(461,1085496717980590253),(462,8892371099301103132841),(467,36271648864106050285371436),(468,1441218405574451217),(473,905332936777318548),(481,3357685765020355543046),(484,8855473083357954695207),(489,8634076146574324023435),(492,1094496219177746610),(494,8634076146023963771018),(498,1630361895557636173),(501,1425423),(507,1071985919098724522),(517,183624683593798),(538,3473536),(540,4243161010154053894150),(551,121510397894811),(552,1103514964244193426),(553,76171514118675878886400139),(556,1085490118025142441),(558,33853944816850376856051752),(560,111225787599529898595065903),(563,1116998272919207993),(567,995394484165582994),(573,131407344902371),(578,24763383822),(605,136354006221005),(613,1099011914909606109),(629,9187523501482006995110),(632,15052962048396000591900),(633,1441257446358351928),(636,8590319638),(640,508942495779045393),(642,100616656707630),(643,8966117539351138853014),(649,61479310120983581885907971940762877992),(662,75264635318068610969821394),(668,4722884429266077171738),(674,9187564043223696842922),(684,62476251402708055010567876863376916520),(687,1121529914053157045),(702,74962293209714411527602344),(716,15906463915),(726,563013732679901244),(730,11437499272096421175318),(731,134705141162158),(732,122610243788823),(765,75264635367608206870896850),(768,1040455770481967273),(773,132507192107201),(776,12953395345),(802,921139219441970303187357696050),(812,1080963428250927248),(820,1085494517279621265),(825,136904768684149),(835,136901748514982),(842,3539072),(845,73451025178174335816687755),(847,623997044324487282064853745838),(848,544997684231733304),(849,1058470169796796589),(850,11806956639300933394492),(851,213856219643910),(852,13651153631026661179442),(853,216055242899462),(854,218254266155014),(855,213308745809960),(856,34456525915544702910005266),(857,222652312666118),(858,224851335921670),(859,224853617901608),(860,3449143),(861,37783101309046965024546833),(862,3514655),(863,3547451),(867,216057524879400),(870,3514641),(872,21543215118),(873,3514649),(874,157236001693743),(875,9335147008513474568369),(876,100617059221639),(880,8590147598),(881,3547423),(882,33853944816841031007174696),(883,220455571390504),(885,3186983),(886,3186987),(887,1004405532986228875),(891,3318099),(892,32038452888361113923944458),(894,100617059246215),(900,3186995),(903,1288079524898250777),(905,16624574910307145563291670),(908,3547447),(909,3383611),(910,576493741612089370),(913,1103484724587069579),(919,73148646198845036336513074),(920,3547457),(921,576491542320398358),(924,160950038792278780000107315206),(925,4722776358269995270214),(926,224306009833544),(928,1004403334030155945),(931,3514703),(933,3187027),(935,4722848424660730306640),(937,3449175),(939,3514711),(941,37783101309053563839152154),(944,3514715),(946,3431499767861029175324),(948,1288135606568878139),(949,7627097208897392872371151748735037),(950,37783396497502685851615297),(953,35063092001903540909523014),(954,463918595878346769),(955,824229104579993626),(961,2973999),(968,111829918476942290041921591),(974,8781708621217057087630),(982,1558304301049856059),(984,3449209),(985,3449191),(986,11806492703664504242205),(987,576519582350270546),(989,11142342363015744405542),(992,576522881690370096),(995,3440768),(997,28723617905),(1001,25841342136342),(1007,8670987648018593210524),(1009,1932092074401251350),(1010,133602945179798),(1011,1121528812863652044),(1014,117657945169943),(1022,9150404801458388541468),(1028,132504104632488),(1034,1085498366912831664),(1039,117659959230487),(1060,1089973926376087722),(1065,128655344123947),(1068,623997044398305785206686482577),(1069,1504264402646474766),(1071,69823804974938738677637293),(1090,12765664862997775466522),(1091,1094495120471548102),(1092,95667176218673),(1093,9187564043225508741272),(1094,3383583),(1096,576520133112717354),(1097,2941231),(1098,136354877808745),(1099,38688024574640084908064782),(1100,4722659249833927458833),(1101,157236270161942),(1104,12550815771),(1105,3088705),(1106,12482994203),(1107,1094503917638443206),(1108,119311441690777),(1110,13872496542763753201752),(1111,3506304),(1112,16913399937),(1113,2351232),(1114,8590114830),(1115,3383424),(1117,3099395317540793450536),(1118,576527280542253112),(1119,3481959),(1120,4722884455657577693222),(1121,544999334170386520),(1124,1089973376687399081),(1125,74962367014719950362837190),(1126,1094495670428688586),(1129,3506368),(1130,29058351118),(1131,70374851567630),(1132,1058448728514674830),(1133,11142297321521979711530),(1140,216198623455789070),(1142,108205613165563492789141574),(1144,157236270161934),(1146,1094477525801844870),(1147,282266651374322594358569009170),(1148,11437526296992653131814),(1149,102815948292142),(1152,1062978716488294539),(1153,1085496714558021771),(1157,891425033308082321392344514600),(1158,1504264404861640721),(1159,10537345088),(1160,1139543212648366288),(1162,216198623187353614),(1163,136904768675993),(1164,16175161566),(1165,9335137999664885547210),(1166,1121515068699803817),(1167,9335174031211019190449),(1168,3481935),(1169,93693927983656080322551830),(1171,224854087524358),(1172,76473487310172899324944534),(1173,3416379),(1174,9335052420824390131869),(1175,1071962826737049773),(1176,707150362641645626),(1178,3481903),(1179,6369280803736230665563365718851643),(1180,1292563332980850710),(1182,1121515066753458342),(1183,8228225255655572308142),(1184,1292580925569687590),(1185,3099395317538511470598),(1186,176475575918614),(1187,70373106745392),(1189,4722830383871055749134),(1190,3547439),(1191,93693817303194937204064271),(1192,71937727887666724293689483),(1193,37782879731927154038095886),(1194,139103053766856),(1195,3416445),(1196,136905573982361),(1198,136352328237113),(1201,213310893555784),(1202,139104933011672),(1204,12550619187),(1205,35738087776304),(1207,842269349062525062),(1208,842267148361449518),(1209,8781708627814328426662),(1210,9335110967619747274927),(1211,16174817455),(1212,1139547611231699122),(1214,3416411),(1216,15503966383),(1217,1139547611231748312),(1219,563012080190840849),(1222,9335174031209743958220),(1226,1040432130981970062),(1228,2398342472199779450895),(1229,8486340029205837258813),(1230,8781492448434473517195),(1231,13208413754460270542886),(1232,128658296430691),(1234,14631010331),(1235,74962293218737005958398120),(1236,9335137998015349399721),(1237,576509136654090262),(1238,16644964481),(1239,138554573144173),(1240,102816619372691),(1242,3481969),(1243,138553096110173),(1244,139104395944141),(1246,4722848401019082522671),(1247,3449203),(1248,139104932815061),(1251,8486484158686758821927),(1252,16040878255),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,3416435),(1256,11142315338119445266446),(1257,9150639008432972570679),(1258,100616455241779),(1262,16174817449),(1263,13208332681418425950255),(1264,3121467),(1265,1071985919098314891),(1267,4722848400468722704410),(1268,1540347077950373975),(1270,16980344949),(1271,9335052420824927125704),(1272,8191340775256492564627),(1274,9664061455),(1275,3481963),(1278,3416427),(1281,562985691509047338),(1282,1085497268072218825),(1284,14020088508102268911676),(1285,157236001628185),(1286,1094495120404332698),(1287,13577366650333239574576),(1288,7084252354570109820987),(1290,121510599164104),(1291,999917328870744214),(1292,999919527894032538),(1294,1040454121751462041),(1295,119311240364231),(1296,8634112159971199967296),(1297,6309146801864008130574),(1298,1139542662824951925),(1299,1914056233065988110),(1303,16712106089),(1305,26391433527318),(1306,8855504605810728960144),(1307,999917328266371207),(1308,133605831188693),(1311,157236001456153),(1312,1094498968359362743),(1313,100617461899411),(1314,175926223011888),(1315,94011465785366),(1316,563016481593032760),(1318,19194404881),(1319,1071983718934585510),(1322,72544183090809514660061227),(1323,8634076146574324023500),(1324,8929309627844050870438),(1325,1441220604597829661),(1326,1053945129088696492),(1328,8892402629997260972201),(1329,13356005721448725102666),(1330,1121528813870252208),(1331,1085498363892015185),(1332,1035948325248360595),(1333,9335142493365686681770),(1334,157234122432534),(1335,8590319642),(1336,1089987120515678387),(1338,8590147606),(1339,8590114833),(1340,1094503917638443174),(1343,3408000),(1344,576493741612023834),(1345,563016481593065532),(1346,62126769504303),(1347,70374851567638),(1348,576517383058546710),(1350,100616656593031),(1351,9150638968851158327395),(1352,134702188167317),(1353,576509136654090295),(1355,576493191252230170),(1358,8486502191785355919560),(1362,157236001693722),(1364,13208413754460270772294),(1365,14161469587),(1366,136904701575337),(1367,1121529913046130869),(1368,15772475614),(1369,1396163716999209010),(1370,8781695141208057913558),(1372,1139547611231781084),(1373,11585037213481465954351),(1376,1121529911972389045),(1377,1558296054712582203),(1378,8670969634721743126733),(1379,9298244509318174482601),(1380,9298276039463033012434),(1382,1441220604597854264),(1384,8191340772507713495179),(1385,1139544312226996437),(1387,216198623455789073),(1390,34456525915544702910005271),(1391,19193348113),(1392,11806425149669825175577),(1393,1441214007528095791),(1394,1085496717511073962),(1396,28110587807869520008265734),(1397,563012083009585200),(1398,91276150149420264703877134),(1400,1414199006430904349),(1401,1540287703315832914),(1402,19193315345),(1404,1288079527045947421),(1405,133605831123122),(1407,16175128798),(1409,1292583126337929242),(1410,1842129483595890698),(1413,70373106712624),(1414,15975456864322124636174),(1418,186368428949510),(1420,34456636623030742931537938),(1422,4722911482202137485337),(1423,1121528813870252205),(1425,12282150963),(1426,139102986543307),(1429,133603213631642),(1431,70373106745400),(1432,1058448728581857422),(1436,1139540460647653546),(1438,55313079023715458633654320),(1439,1666466560019808338),(1440,59822521210098784730594229708680224808),(1441,8590147601),(1443,75264487744112170787782809),(1444,1288135606568181777),(1445,9187573043827760636039),(1448,8892402629447505019053),(1449,68723839295536),(1453,139103053611165),(1454,200664362090536),(1455,9335151513211137122482),(1459,119857237680263),(1461,1085498367919333575),(1462,1085498367919333552),(1463,128107668996300),(1464,1094503917571096749),(1465,28789915670),(1466,1139544311555875029),(1467,1139544311555596466),(1468,8781713157805120503947),(1469,1378133375638200343),(1470,1085496717980950733),(1473,15973703895),(1476,8670960626972128403595),(1477,986391134678147211),(1479,71939720181063231424790694),(1481,9335146996966924705946),(1482,120409074057373),(1484,8782600305488826236171156298588189),(1485,8523395679932774531207),(1487,6775072596552106299562173097435150),(1488,1139543212648243401),(1490,1139544311555645621),(1491,15973335193),(1492,102815746990219),(1493,32644945066118975328665614),(1496,8633918497494803005611),(1498,6125552635188981368508883293814790),(1499,1666466566462398514),(1500,157233854144537),(1506,9335110969819709972653),(1507,121510733349021),(1508,71939646596776408078729384),(1509,1540294300318351379),(1510,132505379938449),(1511,136903762043084),(1512,136903761952921),(1513,136905372786904),(1514,136905372664009),(1515,139103993299117),(1518,9187519002281499877529),(1519,1441220604597854256),(1521,139104932823221),(1522,1089973926376145066),(1523,1090000867967975594),(1524,18438258805648117498970122),(1525,576524531696156754),(1526,842273746773524627),(1529,102816619602074),(1531,136905372663977),(1532,139104932995265),(1533,316944991036607071517747134482),(1534,224307956056145),(1536,136905506881717),(1538,1094498968963309715),(1542,1067475172176052429),(1543,9335174031209609765079),(1544,1441220608355999797),(1545,1058470170803527855),(1546,1121529911972421813),(1547,139104933011692),(1550,76473745663681217957617864),(1554,819738705199775883),(1556,76171514199768713013887148),(1557,79173427519510),(1558,136903694917813),(1559,139104932790485),(1560,134702188298408),(1561,1139547611365736648),(1562,139104597401773),(1565,9335169523761758757043),(1567,1932094823784398907),(1568,1842034374364004401),(1569,157236001693710),(1570,34456489031063754745643026),(1571,111230362982079011971014764),(1572,36272091640008665385730100),(1573,121510599155912),(1575,1121529913046376658),(1578,1288079527045980215),(1582,17531416866987303042629638),(1583,13355924648406880313355),(1587,136905574113449),(1590,12618090910408166268998),(1593,139104932790453),(1595,616567892894377280160583205006),(1598,139104530301109),(1600,128105185681580),(1602,1139544862251368625),(1603,1581105),(1608,32038674276311596202786826),(1609,102816082509963),(1611,8781474434036165386382),(1612,1058448728716075162),(1616,1747432393037717551),(1617,222657211752454),(1618,11806492703664504217625),(1619,1819489987075645487),(1620,120409073991837),(1622,1004420377198420115),(1623,129205167055002),(1626,34457448275268036261675048),(1628,133603213615274),(1632,1121529913046163637),(1634,12550750355),(1636,136903762042904),(1637,977399328853729337),(1642,1103514961828012178),(1644,9150670557278186627245),(1647,98416425255046),(1650,8486502191235264069766),(1651,307042983687456023622700843014),(1652,1094498968963571890),(1653,1094498968963571893),(1655,73450582456316567458594962),(1656,16175055023),(1657,127005875363990),(1659,71939609680754869359984774),(1660,121510666264714),(1662,128655343083563),(1663,1135039063399309484),(1665,1040449725651321031),(1672,576487143736950822),(1673,11437499272096421175334),(1675,16174817453),(1682,4722830383870988599310),(1684,1139547611231699154),(1689,134154512908402),(1692,106114953126033),(1694,8855274888140710928435),(1695,1071959527463968941),(1696,1139547611231772898),(1697,1139544861110395091),(1699,211692274780913678),(1700,1504258906229702670),(1702,126456051392551),(1705,10469466139),(1706,1139547061408858292),(1709,824256600088977543),(1711,8781690634858845749382),(1714,1071983720075149383),(1715,995415378779332754),(1718,9335124487216131694765),(1719,1139539913509036205),(1720,102816082665626),(1721,15772401839),(1726,968374537145409671),(1728,1504311684130103310),(1729,1121518367436062921),(1730,8670987648018593210506),(1731,1058473471284658342),(1733,1139544862318518449),(1734,16175194339),(1736,102816216883354),(1738,1139544862251368620),(1743,6494042137350181625991),(1745,127005875372207),(1747,1004403334030155942),(1748,139104060317896),(1752,1067475718978773158),(1753,12953444497),(1754,13577348635934797389872),(1756,139104396075228),(1759,139104932954293),(1761,139104597450987),(1764,1558304301117038618),(1766,13355929156955920621615),(1768,139101979648157),(1769,136904701575369),(1772,16913465473),(1773,136349643120727),(1776,136353804386393),(1781,8597218688323234226386),(1782,12953444525),(1783,1071953480082833547),(1785,1071984816164249742),(1788,127557711364185),(1791,1103511113872875695),(1794,119311374590104),(1795,13208386729564038815782),(1797,13208337187767973240879),(1799,8486502191231237406803),(1801,1135033558256771143),(1802,599232500440088165882096926854),(1803,10537345040),(1807,9187577558970112794774),(1808,71939794188743396533059756),(1810,1121523862846480534),(1812,9150639029324163661929),(1813,1630361895557619754),(1814,981870491076845706),(1815,8892389086209204658342),(1817,121506437988496),(1821,118209782366361),(1824,626472622208528154501192302766),(1827,842273747646120104),(1829,9298249016208954138736),(1831,74961592138866218083991577),(1832,9150404784419448447030),(1833,12953444521),(1836,129205167063215),(1837,133605830647955),(1838,1099011914909573335),(1840,224852074258438),(1842,8670969634171383144587),(1848,842273747176317063),(1849,9335169527059689398427),(1851,76473708765688922161709228),(1853,995407130629849244),(1855,16711819465),(1861,1058470171944280203),(1866,71939609680763665520074886),(1867,12953395246),(1871,71939166783244619765596315),(1873,9187564043226113040535),(1874,1004423126850265222),(1875,70373710807054),(1876,1094495120404078731),(1878,576524531696025650),(1879,100617059377302),(1881,9335137999664952443056),(1886,544997681681326127),(1887,139104933011688),(1888,14630608971),(1890,72846340961487379959759016),(1891,1139543212648317098),(1892,75264524642109965081100456),(1897,3800277003555106373649),(1905,1094495120403939478),(1907,1094495120404390089),(1909,76473450479738993033724076),(1910,183623408468015),(1911,1396163716999208998),(1912,6125438744705404038538038238920710),(1915,11806492703664571342873),(1919,118207768879242),(1921,139104664068210),(1922,222654258888719),(1923,9335052420824926757018),(1924,134702725259445),(1925,136905640812658),(1926,26391433494550),(1931,10200997911),(1933,8744797145060078903469),(1935,157233317101585),(1938,1058442681200550027),(1939,98967926202513),(1940,297140974715081595626671513649),(1942,127005875183751),(1943,837770148085809267),(1944,102816485187731),(1948,1914089222441812010),(1949,213858971246598),(1950,136905574195431),(1951,4612203994514123972650),(1956,1657386792259166225),(1961,62126769537071),(1962,213858702778378),(1964,66524816007216),(1967,13355960682153648021546),(1971,162181455118376),(1972,136904768585881),(1973,1121528812057993369),(1975,139102986281131),(1976,139104933011676),(1977,13872496542763753201720),(1978,157233853874183),(1979,563012080190840879),(1980,891425031574052344718489354278),(1983,767614100285683728870908674075),(1984,8486502191235264340118),(1988,1139547611231772903),(1989,139104597270728),(1991,950361788171845811),(1994,1085497268340654256),(1996,1089998668676251814),(1999,8781713157803979694253),(2000,1071985917487882413),(2001,11585037196439035723823),(2003,6368958884011645846577117779017768),(2009,139104933011613),(2010,9335174029561080225960),(2011,1139547611030438069),(2015,136904701452441),(2016,576519582752784426),(2017,1010267275345448851108805279782),(2021,2398310943704054120463),(2023,34759827421229969580310534),(2029,216198623187353617),(2035,1121530462466654360),(2039,8781492448434943303822),(2042,1139544862251368629),(2043,589329584920792334981152489639),(2044,104576326562183575138156550),(2046,9335169514413695025309),(2047,4722659249833927589905),(2048,76473745654664123098030253),(2049,9298212957725321977899),(2053,139104060399773),(2054,111829881506892948957519927),(2055,216198623455821838),(2056,9003105606937009897652),(2058,11437823592292419944470),(2059,136905507012789),(2062,8966104026351018393747),(2063,1139540463063883979),(2066,98967926169768),(2068,108203104088588605979025455),(2071,15791237168294584082458),(2073,9335174031211019157671),(2075,157234122432526),(2084,1080970025589129360),(2085,623997044361407791257596911796),(2092,26391433527322),(2093,15503966254),(2099,1053939631262097546),(2101,132504104632492),(2104,842273747645841542),(2105,106113408557071),(2108,16175054894),(2110,1062978719843737770),(2111,131953073455153),(2112,824257699600760999),(2116,8966171584196203208917),(2118,73450766923757856256327884),(2119,75264524673637914204905686),(2124,1053912687723634714),(2128,414381199000559638),(2148,157244792987695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x906016904917c9 0x1b740fd86b92029 0xa8e0da818b1a8e 0xb445af42c9815a) (w 0xb440f42cb8c9e 0x1d643718bb885b7 0x205c432838f08fe 0x1d4427821b1bc2)) (q (w 0xb243f942ed85b6 0xb6c03a881705da 0x365216dc02d1046 0xbb652e8e7705f2) (w 0x291c1a784cf14d5 0xdec1378ab10a1a 0x205c0d482cb05da 0x86c16d881f0c22))) (q (q (w 0xb6e01680750192 0xb6e16d82a906f5 0x65c40b8ffd033d 0x86c6f082db00ea) (w 0x67e064906b0596 0x205c40f89ad1855 0x1d4016821b033e 0x6ac1a4419f85b6)) (q (w 0x1d41bd826f102e 0x1d45d3421b8282 0x178403242cb833e 0x4fc5b3812a85b7) (w 0x175454884bb181a 0xb6e42782db1b2a 0x18942a385a70bcd 0xb6c347868b1cf6)))) (q (q (q (w 0xb2c10d80390322 0x331415681f303ea 0x2f940b9834b0572 0xdec03a8659005a) (w 0x5ce0cf80c9032a 0x62436f89210121 0x5cc1c480ad02c2 0x1d40ca8141102e)) (q (w 0x7ec82c4091833e 0x9bc03a88170122 0x2ce2048c14106f6 0x17f40d48a5d068e) (w 0x2440b9c2a50bb6 0x1d4064837b0596 0x1f440898a328123 0x7ce08988228193))) (q (q (w 0x205c01680c915ae 0x2441a781fb04de 0x1d40cf837b032a 0x2b5c3ec4091909e) (w 0x952064c81710a6 0x1ae40d68eef03ca 0x67e36f89350dba 0x86e15f82b31399)) (q (w 0x2f3c098847b1305 0x305c7b8840102ee 0x3edc5f280ff0c8e 0x22c44d68091069e) (w 0x33f40fd8077005a 0xa9471982788263 0x37641a5834f06f6 0x345c09680bd03f6))))) (q (q (q (q (w 0x2f603b813119fa 0x6a40da854510c9 0xdec13782a5122a 0x4c40fd8d17017a) (w 0x2f604d807719fa 0xb41868aff1a99 0x27a442742ad80ee 0xabc48b84a10c66)) (q (w 0x6a4187857117ee 0x32e428d88651a9a 0x1ae40fd802d15fe 0x345c12380390ea6) (w 0x1b1a15cc0770262 0x3de4187877d05ca 0x21944d08d4d01d6 0xae4435851f0d3e))) (q (q (w 0xb43f88039055a 0x17a443381ff048e 0x2fe433087b30d72 0x2192075c0770262) (w 0x2ce428f86051792 0xa940b981a901fe 0xd3c1518d1706f6 0x2f40758dd90122)) (q (w 0xb404d818b0dba 0x33f409881fb048e 0xaa43ec409b80ee 0x188c60a40bd86f6) (w 0x3cf434f81a90a3e 0x345c6ec802d158e 0x2f403b40eb80ee 0xdea04dc09b0262)))) (q (q (q (w 0x1da05ecd1702e6 0x1dcc43541738562 0x6a421483891982 0x127431a851b10ca) (w 0x3ac2a685710932 0x245c25a89591a2e 0x1dc6ec87f10072 0xecc011804c81d7)) (q (w 0xe44548497027e 0xbdc0bb85cb032e 0x6a413c8e731672 0x2f415282a901fe) (w 0xd3c1a58d1706f6 0x3f4075807717f2 0x26c089884f0206 0x7ec433813102e6))) (q (q (w 0x40a2011ccfd048e 0x13651788db1126 0x213a04dc11302e5 0x405c2ff809b01fe) (w 0x1ae4187804d10d6 0x5cc46d81b50e02 0x6a417c8f3d10ca 0xa9413782af1bb2)) (q (w 0x1a6205ec077053e 0x40c3f880391b16 0x1dc0168823048e 0xbe40118867017a) (w 0x1dc152829f0352 0x24412380c88263 0x219c05e82a904de 0x32609880770046)))))) (q (q (q (q (q (w 0x1a2c30281e714b1 0x6d443280c904f2 0xbe409887130356 0x219c05e88230352) (w 0x9bc1578023005a 0x2f603b829f054a 0x2483340c99162 0x32147db8be519aa)) (q (w 0x4c648f8077005a 0x247c0988fb705b9 0x91c03b802d135a 0x3aca05ec0c9017a) (w 0x1da064c3810b96 0x2f605e813186f6 0x158c34f90170a3d 0x40c48a4197805a))) (q (q (w 0x3da444541e78fe2 0x43428f80ef03c2 0xb42b1869f032e 0x6d43e940ef80ee) (w 0x8c6ec80ef10ca 0x5cc3f88103048e 0x51c0758832821b 0x3c7c40280fd109e)) (q (w 0x6443ec8d471886 0x95c38286bd032a 0x6d4086812d015a 0x37640b980ef10ca) (w 0x8c123807710ce 0x3be319886a81d7 0x172c0d48225070d 0x65e347810d8b9a)))) (q (q (q (w 0x1da0f0c6131aa9 0x3d42c5422593ba 0x213c04d8d4681eb 0x9e65278ee70356) (w 0x144412b87830b11 0x255408642a3836a 0x3b1443242ad9b52 0x91c30982a30a3e)) (q (w 0x219c011802d1046 0x3522158c22500ee 0x9e443281b50156 0xac44358ee7109e) (w 0x215c156802d1046 0x8c20980f5078e 0x3ac112807710ce 0x213c21487748157))) (q (q (w 0xac44358ee70c66 0x2ac2ee8d8d10ca 0xab420f87d9076e 0x104c07a83c710ae) (w 0x208c43380bd0046 0x3ac03b8225005a 0x10a404d84808157 0xd840d4864f0c62)) (q (w 0x213c1c78e0b0a9a 0x1d4c3d9885719d2 0x2eac4358701078e 0x21940da82a304ae) (w 0x219c05e80230a36 0x1dc112802d1046 0x3b1207ac0ab01d6 0x1bfc4fe85890a1e))))) (q (q (q (q (w 0x1594307826f04a6 0xb44338023048e 0x17740558077044a 0x3594208427981ea) (w 0x2eac3c481ab0e8e 0xa8e2ee83c70b16 0xa8c42b8955032d 0x219c01186130a3e)) (q (w 0x3d413c822501d6 0x6a414f80c8832f 0x1dc57d8b77070e 0x3241ec810c8547) (w 0x2534129826f0afa 0xa8c28785890f16 0x177413c819710d6 0x2f401180ab01ea))) (q (q (w 0x1dc5fc822510ce 0x16dc34c40ab81d6 0xa7c0d485dd0d16 0x78c41940c980ee) (w 0x1444345863514ba 0x2f412380c910ca 0x9bc016882310ce 0x6a463e886b0046)) (q (w 0x2b405585ab053e 0x4c40758077044a 0x3265d8834a8157 0x215c075cf071009) (w 0x5042148abb028e 0x20cc15e83450c3e 0x26b4411891f10d6 0x18d434b802d10ce)))) (q (q (q (w 0x273c49580ab190a 0x8c13782530dfe 0x91c05e81310192 0x3d605588b100ee) (w 0x179a086c0ab1359 0x2b407a4197848e 0x89669c807681eb 0x14440f186350099)) (q (w 0x78e7fb8542809b 0x27d43f8810311d1 0x1dc32982250322 0x321413cc26f0046) (w 0x3244198147100a 0xa8e0558247017a 0x2d6c34881931469 0x2ac123807704f2))) (q (q (w 0x256438787f084f3 0x19c42508c6d109e 0x20144358f8b10ae 0x78c2b5856904f2) (w 0x91c07a891f0a3e 0x9e60558077005a 0x9e4329822513e9 0x9440d5854b0712)) (q (w 0x24d435e875704a6 0xa8c1a2871f0e42 0x20cc15e804d10ca 0x21ac13780f50046) (w 0x324055891f0a3e 0x2012011c247017a 0x8c1bd404da0e6 0x4340b9886700ee))))))) (q (q (q (q (q (q (w 0x4282011c0ab1162 0x299a044c08909ce 0x9546a48e0b04de 0x1d544a68921117e) (w 0x71a055c1b50eb2 0xf0451140bd8852 0x11fa064c5a10b46 0x1f9a07ac38f0156)) (q (w 0x171450a410d985a 0x19bc345868d0772 0xebc6c342538ca6 0x3d605680f484f3) (w 0x21945e98a1f1f31 0xa8e0b981ab036a 0x2fdc086c10d1011 0x432156c077179e))) (q (q (w 0x2d42086c0770ae2 0xac62ed8077053e 0x3f6a086c10d0ce9 0x1f640d4864b0546) (w 0x9bc15482a5020e 0x2f441588c290fe2 0x213c08684690cd6 0x5cc01185db055a)) (q (w 0x2462086c07717f2 0xe141c08247127e 0x2192151c023021a 0x1f640b98bd31da6) (w 0x26c1bd826f0552 0x26e1518077109e 0x5cc011820d04c5 0x83630389170fe2)))) (q (q (q (w 0xe40f3c0ad03cd 0x6d448c8173048e 0x5cc011856310ca 0xaa43ec809b041a) (w 0x6a4325837b04de 0x4342e080770bb6 0x345c03b409b8046 0x26c2b88a60841b)) (q (w 0x176c08685c1041a 0x19bc04dc0770046 0x8c2ed80f4821b 0x26c79e886502e6) (w 0xb2471040f58942 0x5cc01185db048e 0x3cf443286130a3a 0x83601185c10136))) (q (q (w 0x2f3c106815d10d5 0x3d601180f5109e 0x57648c8001127d 0x2bcc3ec809f0155) (w 0x213c25e8433032a 0x128443281730bb6 0x14745be885710d6 0x4342b7838502ba)) (q (w 0x8c04d8f3d048e 0x256478b40ab80ee 0x3d404d81730156 0x2f3c5e887ec8157) (w 0x19c40b980f50156 0x26e03b8d170136 0x2ae2055c50b1231 0x320433a40f5801a))))) (q (q (q (q (w 0x17145e7810d98e6 0x26c45880230b8e 0x43608688b082bb 0x187c06d82b31395) (w 0x1ec03e84391ff2 0x30c0608051006a 0x21a43ec8033013e 0x25f44e786cd0e8e)) (q (w 0x7ec12886ff0e0a 0x312c27f85a7100a 0x19bc31a868f09ce 0x1fc40ee81f502c2) (w 0x12d425881a9044a 0x22c40868bcf04a6 0x26c41181b50046 0x5741378077005a))) (q (q (w 0xe1c2288d828067 0x2f9c67c83f50012 0x30d411c868f0ca2 0x3d4435851d0066) (w 0x2ac4432813102ba 0x26c42b80231162 0xf0456188328013 0x1b6c5f3824112fa)) (q (w 0x2b4474818b03f6 0x1a3c32984e7044a 0x8c45882470d16 0xb404d88230206) (w 0x57413787f100ee 0x4123803910ae 0x2603b837b0012 0x13446f58f6903cd)))) (q (q (q (w 0x12c4086823917ce 0x1a3c60b895509ee 0x6d4098826f02ba 0x242858ab110ca) (w 0x22c403b802d1046 0x192004c0230136 0x213c04d8247053a 0xdec03b802d0012)) (q (w 0x2f141bd403380ee 0x1dc01180331562 0x1e8a019c09b1162 0x215c2198791187e) (w 0x1a3c43584e70066 0x30d42e386350c8e 0xb442780231046 0x22c400480911066))) (q (q (w 0x222019c09b00ee 0x315436d81130866 0x20cc016884f1046 0x1dc45880090122) (w 0x315201ac09b10ae 0x6d429387790dc6 0x3afc432850f0a9a 0xd44358f891a82)) (q (w 0x213c011882310ae 0x240488833005a 0xd604d80771162 0x1dc45881430045) (w 0x29b4026407b8136 0x22c404888331886 0x213c04d88230226 0x1af403b802d0012)))))) (q (q (q (q (q (w 0x213c089830f0e2e 0x20cc03d886b057a 0x208c45880090122 0x13603b802d0136) (w 0xb44118865036a 0x15a413c407b80ee 0xdec4e0810d127e 0xcc004824700ee)) (q (w 0x1ec558804d0356 0xd404d88b10046 0x2e8410984be8013 0x1a3c6e1846d048e) (w 0x376401189ad0b7e 0x127442740338012 0x1fc407e81130072 0x208c123820315ae))) (q (q (w 0xaa43ec826f005a 0x246c2978033004a 0xfd42d281fb02f2 0x1a3c6e1846d070e) (w 0x26b42df85db00ee 0xd601180091bb2 0x1e844a68921173d 0x2814209826f0f4a)) (q (w 0x6a463e8035015a 0x26a42df8025053e 0x26b46ec80770046 0x5dc716404d8012) (w 0xd34391849b0a16 0x10a441980911562 0x208c30e861b057a 0x30c431a868f005a)))) (q (q (q (w 0x6a463e886b1b86 0x1dc4d48025053e 0x16fc01a8b6b0066 0x26b401185db1bb2) (w 0x322019c04d0012 0x104c05680330a1e 0x941378035140a 0x8c6ec85bf0bb6)) (q (w 0x215a019c009135a 0x25f40a084d5098e 0x30c471086ff069a 0x9bc14f82a511b6) (w 0x1a3c0128dc309ce 0x1dc0168823048e 0x7ec01988650b7e 0x176c48d83c11d8e))) (q (q (w 0x8c0048dd9135a 0x147436b8024806b 0x37642df8033006a 0x1dc0118009135a) (w 0x205c4bb89ac8013 0x6a2011c0770012 0x205c1458e531f6e 0x1dc0118bf90012)) (q (w 0x31ca019c07706f6 0x94c6394035979e 0x394c0d480330046 0x8e004881700ee) (w 0x5f406383f5011d 0x91448085a50d1e 0xa2c10a85c704d2 0x205c01985e30046))))) (q (q (q (q (w 0x1c82011c0770012 0x21aa019c34316e6 0x25dc40b404da022 0x8c45880770012) (w 0x1a52011c8b30013 0x24e457a40778012 0x105c20a808680f7 0x21e0048b4280fb)) (q (w 0x21aa044c0090dc1 0x2445a4007800e 0x21141328846811f 0x37cc33a409b909a) (w 0x3060048a6e813f 0x612061c6971339 0x99c04a81ab1246 0x31e34b81fb04d2))) (q (q (w 0x21e2064c0090f81 0xd6c1a040f59c52 0xc7402b410d82aa 0x38ba098c1e5057a) (w 0x14640254143851e 0x2442e280348097 0x21aa0aecfb71b7e 0x184c1704173888e)) (q (w 0x5f6166886a82ef 0x21aa0c2c2d110d5 0x146443541dd8c56 0x80e47a886a83cf) (w 0x21aa106c6130a3d 0x18a443542138c4a 0x9060048378844b 0xb7a122c00906e5)))) (q (q (q (w 0x191c43542518c26 0x98e004866284a7 0x21aa133c0090cc9 0x11344354269888a) (w 0xa2e00485f284f3 0x17b214ec0090bed 0x242f7429f8012 0xa9600486808547)) (q (w 0x21aa154c0090d05 0x192443542ad85aa 0xae616c886a8563 0xdd2164c2d710d5) (w 0x242fa42cb8012 0xb46506886a859b 0x21aa16ac6130a39 0x2b2443542d79482))) (q (q (w 0xb6e004873285b3 0x2a4a16ecac110d5 0x2dd443542df8012 0xb96453886a85c3) (w 0x22da176c0090e75 0x2445e42f18012 0xbee00487c685ef 0x22ba183c00914fd)) (q (w 0x2421a43138012 0xcf600487b68637 0x21aa19fc009152d 0x2b4c43543459472) (w 0xd760048a748693 0x21aa1afc88710d5 0x24dc4354361981e 0xdd660e886a86e7)))))))) (q (q (q (q (q (q (q (w 0x21aa1bbcc0110d5 0x232c43543799726 0xe5e0048ca4870b 0x21aa1cfc009112d) (w 0x33ac43543a199de 0xf601e886a875b 0x23021d7ccc110d5 0x245f543b18012)) (q (w 0xed64bc886a8767 0x392a1dbce5d10d5 0x305c43543b98c26 0xef63098e768777) (w 0x21aa1dfcebf10d5 0x3aa443543cd982a 0xf6e004871c87b3 0x21aa1efc0091ded))) (q (q (w 0x2e9443543e99dc6 0xfce0048ea687e3 0x26f21fcc61317cd 0x2459e43fb8012) (w 0xffe004894687fb 0x21aa201caaf10d5 0x3ecc43544059ee2 0x104e0048d10881f)) (q (w 0x13e220dc0091295 0x24540441d8012 0x10860048ffe883f 0x2f92211c00914ed) (w 0x2dc443544258c26 0xee01d886a884f 0x21aa215c6132095 0x184c4644431a066)))) (q (q (q (w 0x10e6602886a886b 0x2a1a221c6131c81 0x184c70a44458012 0x112e34d886a888f) (w 0x21aa226d01d10d5 0x3443544519cb6 0x118e0048d24801b 0x21aa232d08910d5)) (q (w 0x25c435446b919a 0x11b6846886a812f 0x2c3203cc61300f1 0x184c7cc44718012) (w 0x11ee0048b0a88f3 0x21aa241cd2910d5 0x184c66a44879306 0x123600487b48913))) (q (q (w 0x2fea247c0090a71 0x2400744918012 0x124e53c886a801f 0x3f0224ac0091511) (w 0x2444844978012 0x12ae0048c468937 0x26aa257c0090e9d 0x157c43544b38012)) (q (w 0x12ee42c886a896f 0x2e6225ec4cb10d5 0x243bb44bf8012 0x131e309872e898b) (w 0x21aa265cb2b10d5 0x2475644cf9696 0x1356004889889a3 0x24a21b1c00906c5))))) (q (q (q (q (w 0x184c42444dd8c26 0x13be627886a89db 0x21aa27cc96510d5 0x2459740218042) (w 0xfe004803e8a07 0x2da065c0090195 0x244f340b78012 0x14660048b1c8a2b)) (q (w 0x21aa28ec00911ad 0x12443540018002 0x22e004808a8093 0x21aa0eac00903a9) (w 0x24027423b8476 0x29600480a4809f 0x5ea07fc0ff10d5 0x3ec435417b8012))) (q (q (w 0x147e4c6886a81f7 0x42620bac17510d5 0x1fc435452f8012 0x141e283886a80ff) (w 0x29c20c1c0090305 0x76443545318c26 0x266004809883b3 0x21aa0f5c1eb10d5)) (q (w 0x2410c40ed81da 0x96e12d886a8433 0x9d211ac0090469 0xa0443542758012) (w 0x76e00481da8503 0x21aa004c0090555 0x12c43542ab8fca 0x14d60e088408097)))) (q (q (q (w 0x20fc4178abb1089 0x14e65ee8b468a6f 0x1ba29dc8951e91 0xbc43dc406f878e) (w 0x14fe0b983dc8a7b 0x3ce22a0c63704cd 0xa922a1c31b0a22 0xbcc268454593c2)) (q (w 0x1dc35f82b71f46 0x156e2a78e068a8f 0xe9e14583a70545 0x206a2afc1a51f69) (w 0x158641b88352052 0x19122b2d0291039 0x159442245678f4e 0xaf428a45659086))) (q (q (w 0x15c61578d328adb 0x77225ec1e70979 0xf4423545738852 0x15d60f381f888d7) (w 0x21022bbc7950545 0xeea2bcc95d0a06 0x22fc18d457d8b9a 0x160e17f861c8aff)) (q (w 0x19122c5c3250595 0x1adc3d387811682 0x163e18e83210dce 0xb2a279c95d09e5) (w 0x164619282671146 0xc222cbc26f07fd 0x121a0dec30b037a 0x39c1f4430b8ad2)))))) (q (q (q (q (q (w 0x39e1d082a708a2 0x423a1d0c6350ae1 0x117c1d944518bba 0x37cc0d44487885a) (w 0x357c110820c8ae3 0x15346fc459b8016 0x210417887951e92 0xa84445459d8fb2)) (q (w 0x167e3f183128543 0x9122d0c58b1059 0x2132122c0770e62 0x28222d3c01f1422) (w 0x49436c453d8a7a 0x16c60aa8b028b53 0x226a2dbc3330a05 0x2a1441745b18b62))) (q (q (w 0x7c41745bd9072 0x18d4255401f8b4e 0x3cfc0318be90b5a 0x21b42a983af031a) (w 0x21bc4d78db50546 0xb8c432851b066a 0xc1c4fe82f10f2a 0x3dca031c86710d2)) (q (w 0x18d44d0855b0b06 0x5746ca803b10da 0x1ec43d989bf00c6 0x9bc14881a905f6) (w 0x208c1238ded06f6 0x2194433897710d2 0x40c0474063805a 0xa5c0b08aea82bb)))) (q (q (q (w 0x219c434837b04de 0x142255c97710de 0x36cc028c7d9013a 0x142c1898ec10e8e) (w 0x18c25580751302 0x18e433897710d2 0xd7435e8147005d 0x208c42781130626)) (q (w 0xbe0318833005a 0x20cc2228b8310ad 0x1fc40ca876880eb 0xc4c03a86bd0206) (w 0xbc419802d1046 0x51c0ea402f80c6 0xb40c98195100a 0x108c5a48f1680c7))) (q (q (w 0xc4c35e80630fb2 0x18e01688231066 0xb4411815d0fe1 0x21b203ac7d9013a) (w 0x12d439e81830c72 0xfa41e2838d0942 0x3984028885b04f6 0x1d1c07e810f0282)) (q (w 0xc4c21180870d7a 0x1d4487880500a6 0xdbc3ec8161013a 0x219c4bb88691046) (w 0xbc2f288650d2e 0x25a43104051805a 0x324c4d083dd0852 0xbec4df80630d2e))))) (q (q (q (q (w 0x14fa029c02f0bca 0x14c11d83e9184a 0x1a5c0ea8141134a 0xb401780631392) (w 0x14602881950326 0x1d3457c8053087d 0x64c0018805134a 0x1f6405180a90282)) (q (w 0xd7422a80dd0d7a 0x167c3e58423011e 0x44c1c7886f092a 0x18c028884f0122) (w 0x21a401785e510ca 0xbe016882312ee 0x115406e8b15087d 0x2a41c784950b3e))) (q (q (w 0x146047835d00b2 0x140c1ff845f1e51 0x1232029c5ad0a7a 0x1a1a03ac113128a) (w 0xc0c23d415d9ce2 0x28fc19c8ab28307 0x2f7a0c9c32307be 0x7561ad8acd0262)) (q (w 0x6a213dc22f1921 0x87c1f88d6d0c02 0xf7e0f385e50aea 0x21021f8c5c31f3d) (w 0x622255c86f0122 0x101229ec0a302a6 0x2f343064575801a 0x11a427e86908b07)))) (q (q (q (w 0x1fc4081835c88d3 0x169e000850c89fb 0xe1a2d6c28d1b3d 0x74416a45bf8caa) (w 0x172646c800b1826 0xc3c77780590119 0x1b8c38c8aa51886 0x124e2b584928b9f)) (q (w 0x20ca2e8c69712e5 0x1f644378869130e 0x13ac2a445d39082 0x7262b586970392) (w 0x902275c1550065 0xe122ebc2870642 0x19ac01e438595fe 0xb940a481d3070a))) (q (q (w 0x145cd839901f6 0x6a2000c1e70002 0xd3c6b8896f059e 0x14941d18262800b) (w 0x5b46dc403d8aaa 0x164205894281f7 0xf0c1f984c30992 0x5b621984a70946)) (q (w 0xb4a0e9cdd3070d 0xac469942d38d2e 0x2db416a82c9070e 0x73c0e6800b134e) (w 0xa3c16983d109ae 0x240c1f8839b0286 0x50e34b85c30346 0x20144198147010d))))))) (q (q (q (q (q (q (w 0x51c26242b18fb2 0x1b481b42d386b2 0x107c35e826f03f6 0xd640a3831307fe) (w 0x3fbc64b81a885cb 0x1a5c04a80ad102e 0xac1cc8148870b 0x5a400540018002)) (q (w 0x654158402b82ce 0x39607280068293 0x291416581e51f4d 0xe21d1c7310d7e) (w 0x1af436a43c39c3e 0x3f2c20943f18626 0x104e18d893513a2 0xb6a253c11b0931))) (q (q (w 0x141a17bc2f70742 0x178c3ce43a18a16 0x141e28589f08987 0x8a2022c1a50089) (w 0x142c29f42298bba 0x15565768a448a7f 0x135642084d50fb1 0x206c41686bb0fa1)) (q (w 0x170e4148827103a 0x211441b80f710f5 0x23a07bc87d104e 0xafc18745d98226) (w 0x40942cd817c8bcf 0x33cc6d18a1d0232 0x26540e781c91e5a 0x17b601c850b0d2e)))) (q (q (q (w 0x137a2f7c1130929 0x8ec07345f182e6 0x161c118820a8be7 0x381a105c3c71c56) (w 0x50406042318afe 0x17d623880768aff 0xb6c1898617038d 0x71e19481070a32)) (q (w 0x14660f2822d1889 0x11ec1b583310d5d 0xbc43938c1107fe 0x17f64ea83408bef) (w 0x10e4164850f11d9 0x2bcc31a85728bff 0xf2c62f4573915a 0x3c415a82f48c03))) (q (q (w 0x1b1c1aa832d0c7e 0x6ec37986ab06fe 0xad67aa86ae81e3 0xbd61ed830106b9) (w 0x150a1bfc0c1102d 0x2b42314603846a 0x181e1c783f28c0b 0x20a2306c22116f1)) (q (w 0x13fc01a46119a7a 0x1e4614403597c6 0x2cc67940798ac6 0x22841ae40b3839e) (w 0x3cbc245893c89ff 0x389403581a88917 0x29942b18b1f1d46 0x2f342568bd280d7))))) (q (q (q (q (w 0xb9c165406b80d6 0x122a309c2c30656 0x169c0e78cf30d0e 0x154187448b8a16) (w 0x1dc38c82bd12d6 0x31cc0c789b68c2b 0x142c34b89170ae2 0x2a408b45718072)) (q (w 0x185e29e88f11136 0x62424781fb00d9 0x210230cc3130d7a 0x2744b587d9052e) (w 0x13f428e826f0072 0x21b230cc1550c32 0xd44328c3104da 0x20144378cf3062e))) (q (q (w 0x2d4c23d879501fa 0xbc422282e5098a 0x208c016884102aa 0x142c2d388570c32) (w 0xa6c14688690352 0x1864411826f086a 0x142c2d388571066 0x7ec591833e806b)) (q (w 0x1474222806d01fa 0x215c30c882302aa 0x1472136c50b0b4e 0x9b401a87d9013a) (w 0xdfc28588571066 0x142c42b883302aa 0x187407d89a0806b 0x140c1b482f310de)))) (q (q (q (w 0x1c3465386130656 0x1c9c4df81011946 0xb5417882fb011e 0x21a43ec87f100d6) (w 0x91c13f827d0072 0xbf401a83350b4e 0x215c0a7802d1082 0x34fc0d4406b8a16)) (q (w 0x1a5c03588170e82 0xd4044814117e6 0x9b66b881a880d7 0x2fcc13681a3058d) (w 0x95c29181be84fb 0x18ec0fd82670c3a 0x1c34653834f0c26 0xccc0808ca30dea))) (q (q (w 0x205c01c82770fe2 0x1ebc4df80fd04fa 0xbec0478731129a 0x1ac436807705e2) (w 0x169c0448141029e 0xd419a850b10ae 0x1ae016884105fa 0x53e01685f51081)) (q (w 0x9f6436833308f5 0x53c40b874104d9 0x1ac01a814117e6 0x268424b406b8112) (w 0x9ac43381cf078e 0x1b440b81fb043e 0x1a5c0358095015a 0xd428588570b4e)))))) (q (q (q (q (q (w 0x2574114807280d7 0x1bc27383090d1e 0x219c24d85ab0a5e 0x1be411885703f6) (w 0x6a40378141059d 0x268406781c50016 0xbc43383c7092e 0x7ec108821d0356)) (q (w 0x1b41358b310fb2 0x215c34b8095013a 0x1dc38c83130ec2 0x12037c31b13ee) (w 0x152a002c1c503a2 0x174410688671b02 0x82a002c697000a 0xb541b288671342))) (q (q (w 0x43c0848141000a 0x205c037808f0312 0xc6c4fb8747066a 0x208c18986bd0a7a) (w 0xe43f8400590ae 0x1af400282471772 0x169c03588230626 0x1072002c0350a16)) (q (w 0x53c411406b8206 0xe405687f100d6 0x1be002826f102e 0x2fa43ef8f5f10cd) (w 0xc6c1ff8ba913ee 0x21940e682590016 0x4bc245868705aa 0xcd42d3832f0656)))) (q (q (q (w 0x91c002826f006a 0x14f4016884100de 0x11ec28588570046 0xb4420800504de) (w 0x2104002826f04fa 0x29343ec4089805a 0x484163828d1b22 0xd401180890fe2)) (q (w 0x14ba044c06f000a 0x332c2b889591bfe 0x21047ac847b10da 0x1f6414b828d1e4e) (w 0x215c0c48adf012a 0x1bc002826f006a 0x22441183130d7a 0xbe4812412f8a16))) (q (q (w 0xd3c1a6895903ea 0x21047ac886d122e 0x4bc0a089a50322 0x208c002826f006a) (w 0x11ea01ac50b0112 0x7414b88410646 0x1af401a87f10206 0x1bc04488230626)) (q (w 0x682002c00504de 0xf547d040359e0a 0x2265e3846a80df 0xe1a097c51b05b1) (w 0x1a114c005142e 0x332c33a411b8236 0x9ae13f85f484b3 0x7b60f681f50a91))))) (q (q (q (q (w 0xf3a0fac0050d31 0x249a136c6ad0e7e 0x541d8427d8152 0x18424b40138026) (w 0xaf418742cf80be 0xcfe784867085b3 0x210441182431065 0x1405b8df886cb)) (q (w 0xdfe4ba891c816f 0x41c21e7c0050a19 0x84440b43d588a6 0xf54015834c8423) (w 0x3c9c7b7806c8057 0x1b663984fb0352 0x102c6d1838f10c9 0x21bc5a9827504de))) (q (q (w 0x7435a873d00da 0x5440a680a9102e 0x1af43a387b9100a 0xb941ae808f083a) (w 0x1284419831305e2 0x210425284a91bc2 0x213c3f88105005a 0xe142ce406d800a)) (q (w 0xb48008869011e 0xcfc0d487f1020a 0x37841e7884f00da 0x2ea13ac4a1000a) (w 0xac40b808f039a 0xcfc0d48275083a 0x1a5c1e7810500da 0x213c3f88de10942)))) (q (q (q (w 0x7c4402402b800a 0x1af40a38615003a 0x20cc18984fd011e 0x1442781070d2e) (w 0x7f60fe81a88177 0xcfe0a082759ae2 0x2ec20e84fd102e 0x12840158823020e)) (q (w 0x1442787f11bc2 0xac08280b68057 0xae3f88005109e 0x73c01340bb8b4e) (w 0x1b603680ba804f 0x20143ec819303e1 0x27435e87270e32 0xc4c1788077028e))) (q (q (w 0x213c08284fd011e 0x1b205dc833000a 0x41405d8823016e 0x1b6002884f0fe2) (w 0xd7420e814111f5 0x1fc408281a90177 0xac0368377109e 0x2dc25080051bc2)) (q (w 0x1442787f1020a 0x1b6002884e8057 0x1af43698333001d 0x93c17887270626) (w 0x28fc047886d00b2 0x1b418986bd020a 0x71c41140b78056 0xac05b884f10da))))))))) (q (q (q (q (q (q (q (q (w 0x13ec4024107800a 0xc4c05e82f68327 0x208c4368329017b 0x213c083802b103e) (w 0x3bba05bc005016e 0x2dc3f8410780aa 0xcbc0798036816f 0xb941cb86cf0d86)) (q (w 0x1aac0078af50716 0x10b442088330006 0x5402c847d086e 0x1b4c35e87570e4e) (w 0xbc4259835d011e 0xac03681050626 0x57410680b2806f 0x125405d8caf10ca))) (q (q (w 0x23c0a080ad102e 0x2dc015803706ba 0x3a01bc06d020a 0x16442088230646) (w 0x23c36986bd0e4e 0xdc18982f106ba 0x3e015806d020a 0x3814337826916dd)) (q (w 0x6a41bb8f0b05ba 0x74a01bc0b7000a 0xf4426b817509de 0x3ce0f384270167) (w 0x2dc00282a10339 0x254013881682eb 0x1c9c446818b1416 0xd6c0ba88690d4a)))) (q (q (q (w 0x3c05b883301e6 0x9e437806d020a 0x2192079c26909dd 0xdc0e48175892a) (w 0x169c05b802b000a 0xde007806d020a 0x9c1298fe70809 0xac0028175049e)) (q (w 0x1b408285a7016e 0x13fa013c037001e 0x4140078027055a 0xc8c1b2402780da) (w 0xde08288411046 0x11f421483cd0351 0xac0cec3130eae 0x6ac2e741c7816e))) (q (q (w 0xe2400a85491046 0x5d43ab856b08fe 0x1a5c1898077011e 0x2ab2015c0b70056) (w 0x1a5c2b581e7156a 0xac0e340b7800a 0xdc19a8105001e 0x2ea007c06d004e)) (q (w 0x9c01b800f020a 0x2cc020400f80da 0x9e34b80b703ce 0x107440b8db30039) (w 0x1440f80770dc6 0x3e3f8800f005a 0x25406189b10015 0x166a00ec00f0316))))) (q (q (q (q (w 0x26547968cf30232 0x1434b818b012a 0x11ea015c1cf001e 0x1a5c4ae8841020e) (w 0x1af462180770e32 0x33ca01bc8230626 0x3c01c802b01fa 0xdc015c3130d7a)) (q (w 0x3fbc0fe40b380da 0x18540a087d91066 0x310c5528af5012a 0x1a5c42088230226) (w 0x213c18986bd0072 0x128455680050056 0x215a05bc00f0166 0x2f4413a40c3914a))) (q (q (w 0xbbc7e7883307c2 0xe241c8838b0c2a 0x50402c88411046 0xd7404784b308fa) (w 0x2cc00780390d2e 0xac42783130eae 0x213c0f980b7000a 0x4c2015c0050056)) (q (w 0x32ba059c5b506e2 0x6a205bcc1309b6 0x3a2c007804308b2 0x41e08982d8820b) (w 0x33640368105006d 0xac16a80050a1a 0x41f2036c00f0072 0x6ac0d48db1042a)))) (q (q (q (w 0xe3c08c899f1d5e 0x21b4432800b0086 0x143474586fd10d2 0x1ecc007803905aa) (w 0x213c01b800505f6 0x1b6002802b00da 0x3da4338856f0b7d 0x3c7b58bd10352)) (q (w 0xe4036839b16fa 0xb54002850d001e 0x35bc0d441058056 0x3c02184350856) (w 0x2cc4b5413185aa 0x210441988230226 0x1dc38c83071256 0x1604123884f0262))) (q (q (w 0x3c01c8e8b00da 0x41416a80050a1a 0xdfc0d440b38056 0x13345f18bd1185e) (w 0x1a8c60981f907ee 0x1b408280b3043e 0xe400286970a1a 0x1b601582d5001e)) (q (w 0x14a2059c1110d4d 0x1a5c1c78d4914ce 0x2542a6816e820b 0xa3c1c781050a52) (w 0x3f421187d8820b 0x1a5c5c783190536 0x1822098c00f0072 0x6ac098828f1b62)))))) (q (q (q (q (q (w 0xe3c29283b10a9a 0x1ecc43388651342 0x1b4015869705f6 0x3c01c8005109e) (w 0x3f408e801c8263 0x2a00ec00f0072 0xb1c5f681d70dde 0x760078039003a)) (q (w 0x740d5838f0761 0x219c43283130d7a 0x140158131109e 0x1854047401d80da) (w 0x273c80688570b72 0x20cc41189a1060e 0x1b401586971082 0x1400e811d909e))) (q (q (w 0x1af419f81868263 0x4a4130416f8626 0x213c0b784770226 0x128400282fb0f66) (w 0xdc2f784a117ee 0x4c4007803900da 0x1400e884f1046 0x3cba00ec02b10ca)) (q (w 0x153418a866f05f2 0xec4292886d0356 0x14427838f00ce 0x21b2098c2fb0f66) (w 0xe3c03383b10296 0x219443489a10262 0xbec3d9884f10ce 0x1b4002802b003a)))) (q (q (q (w 0x476002811d0263 0x310c0b78095013d 0xc4c35e86970226 0x52e16f84a1013f) (w 0xe4033838f10da 0x213c17d87b3001e 0x1b4433811d000a 0x74434802b10ca)) (q (w 0x75200ec1311046 0xc1c49582f10e4e 0x1b60ca800e8057 0xa640368e590561) (w 0x47600e800f0322 0x74098c149001d 0x5be0c8800e8293 0x1b7c4da829d10d1))) (q (q (w 0xa423c81890a9a 0x17240e885ab012a 0x5a40b0800b07f2 0xa5c662814109b6) (w 0x87c72c834f04de 0x4741e7816f0292 0x5bc0984029803a 0xa4017801c823b)) (q (w 0x522014c00f0072 0x4c6007801d0322 0xe416a80b7005d 0xa409883cf001e) (w 0x5f418a401d803a 0x12da014c01d039e 0x1d440240b7803a 0x1a3a03ac82312ba))))) (q (q (q (q (w 0x12f401d41319e36 0xee00e80211e06 0x37445ad8bd10615 0x52600e800f080a) (w 0x21bc433835b00a5 0x21040e3c86902eb 0xa54022839c83a3 0xa6c2c14045800a)) (q (w 0x1a5c49741d38d2e 0x6a41468da683ab 0xd240e941d7839e 0x3c01c801d0b9a) (w 0xa3400e84bb079e 0x2e3a0e9c00f0072 0x714149803104b6 0x7400286970346))) (q (q (w 0x2102018c00f0072 0x7c6402883305ca 0x208c089895d06c9 0x213c00780390052) (w 0x2642bb4029800a 0x26bc178854d10de 0x2dc337803b10d2 0xa4330804b1e16)) (q (w 0x7417188411066 0x133411f865e8053 0x1346b785a309b6 0x79c020821510be) (w 0xe400e80050d2e 0xee1e781a9001e 0x3c01c84fb0261 0x17644114041879e)))) (q (q (q (w 0x2cc357404b909e 0xa1457a8601029a 0x21bc5a98c1115be 0x217c02087d90a1e) (w 0x213c007803903ae 0x210443381a90456 0xc4c35e886d1066 0xc1c4fe80770e62)) (q (w 0x7c4014803b000a 0xee002884f006e 0x8940af807109c5 0x28745e382c90016) (w 0x3cb47df885f0bda 0x3c01c801d000a 0x74c3ec4041879e 0x198400e81d115ea))) (q (q (w 0x208c18986bd0226 0x9c02081491066 0x7401481a90076 0x7c4002884f079e) (w 0xa627d8688804f 0xa44378b531065 0x7b475283810baa 0x368c12d821304de)) (q (w 0x2a3422c8e95143a 0xf3c00e8697049e 0xe40e281a3000a 0x144278037001e) (w 0x170a014c02703e2 0xe24250816105be 0xbbc5568045077e 0xa424981c90ad6))))))) (q (q (q (q (q (q (w 0x7401381c50062 0x14427800f0072 0x3c0c6a18d32804f 0xa61e7801d02fa) (w 0x8542e3901f0b49 0xe434b80290352 0x2a014c3cf001e 0x3c01c82931e4a)) (q (w 0xee02888648063 0xa4757804181fa 0x13040078039003a 0x9c002884f079e) (w 0x10c2cb8f248053 0x312022c00f0072 0x2c4026c00b0592 0x1140d484c3026a))) (q (q (w 0xe41588841003e 0x7e00e8029001e 0x213c26080410555 0xf3c00e8027000a) (w 0x6a466c85d28083 0x9c00780390082 0x3c00f818f0052 0x46401885d2803f)) (q (w 0x7c7578a8d08b2 0x7e00780390052 0x3c01c82950049 0x13ec0108bd70352) (w 0x861e7801d0562 0x1f6443481f30a01 0x213c010884112ba 0x20ca010c01f000a)))) (q (q (q (w 0x14427884100ea 0x3c010818f003e 0x107c0dc89268043 0x10fc063830d0ea2) (w 0x1af438c826f0946 0x91405e859f0576 0xe3c16d831300ee 0x208c4ae835b03e6)) (q (w 0x2104419886510da 0x7400f802110de 0xf3c260800f0072 0x7e0138005109e) (w 0x7421180510fb5 0x1442783cf0982 0x2b942bd4021804e 0x12e45e882210cde))) (q (q (w 0x6941bb80431e16 0x3c1e78039003a 0x7409a804c8053 0x1d02018c00f0dfa) (w 0xa401881a90526 0x3a2a018c00f0072 0x50c00583c30426 0x3abc18b81a90592)) (q (w 0xe437e83cf003a 0x3f40104041801e 0x9c01480310082 0x7cc028401f803e) (w 0x7400f802190ca 0x1442783cf0982 0x1064078401f804e 0x35240a8810507c6))))) (q (q (q (q (w 0x2b7c1d488690c0e 0xe4123853b013a 0x444183886d001e 0x130400e886500a2) (w 0xc4c3a386bd079e 0xbc43ca80770e62 0x385c11582fb0f66 0x3f475782ab0352)) (q (w 0x21941698051100a 0x3c01c88411066 0xbf4002884f0982 0xa61e7801d004e) (w 0x14018c037109d 0x325c4a840298052 0xde34b80af1e4e 0x6a40d5810510d1))) (q (q (w 0x1ecc7578319121a 0xbec07e87d90e8e 0x2c02880370626 0x100c21c86fd10ca) (w 0x13040078039003a 0x7c28d8005109e 0x7e0148027079e 0x219441185b900a1)) (q (w 0x130400e801f0053 0x9c1e78005109e 0x2c65684ca803f 0x141568b8b1ab6) (w 0xf3c0078039003a 0xde7b381bc804f 0x1400f80270061 0x3c04f80388063)))) (q (q (q (w 0x672020c005109e 0x2ec250838905de 0x208c2dc80410296 0x3c01c801d0062) (w 0x7c013884f079e 0x13646994031800a 0x740c28dff069e 0x3c01c821f079e)) (q (w 0x7401880288083 0x9c42783cf0982 0x310a00fc005003e 0x1b400f40279282) (w 0xac41ef802e8053 0x740b7819512ee 0xc600f800f0072 0x4fa021c11d003d))) (q (q (w 0x2e242378cff102a 0x4ac745860d044a 0x70c0f78c99016a 0xa4406685d11d3e) (w 0x87c0d481f70322 0xf3c00e86970082 0x140488031005a 0x3c01c801f03aa)) (q (w 0xe401780430052 0x1dc2002c01f001e 0x2ff2007c5170d6a 0x295412a401d8d6a) (w 0x1457f401f84ae 0xc60028d728053 0x205c01cc00519e1 0x10e00289188083)))))) (q (q (q (q (q (w 0x205a022c0051561 0x1434c404d8062 0xd54143803680db 0xa1c4cc403786ae) (w 0x1c64b5808f0506 0x21a403ac0ad04d5 0xde01b858a8133 0x123204fc0051301)) (q (w 0x1c9c0a3835905ea 0x2b44a940b185e2 0x20140a38039102e 0x27e04f88168167) (w 0x2d6014886900ea 0xe8a05bc3e9109d 0x9f41ae40bb840a 0x2d442040bd811e))) (q (q (w 0x155479d8ca0818b 0x14bc42b40c78312 0x215c7608884819b 0x161c054820881e3) (w 0xf9428e8e2b0432 0x215c0618ec1019a 0x17a433b88671342 0x3a44fe82d501f6)) (q (w 0x110a07dc833018a 0x1406282d51ae6 0x41e46a980c0820b 0x31a08cc0051066) (w 0x2b42a389d1036e 0xe440b886710ca 0x46427d8a570852 0xc4c35e82f10e4e)))) (q (q (q (w 0x4144198077129a 0x1406280fb1372 0x51c12f880481f7 0x111a082c0050282) (w 0x142d48ce51556 0x2bcc1c7816c8233 0x1be208ec10b0866 0x3d6431d822d03be)) (q (w 0x4644118083091e 0x2a407e811d109e 0x1474222853d102e 0x30c43688652192) (w 0x1ebc39380fb10ae 0x1d5c3a386bd05e2 0xbec35c83130ec2 0x4664198581018a))) (q (q (w 0x47653485a90015 0xf042cf81810c0d 0x13ec78384e10852 0xe3c0a08147100a) (w 0x10542dd412b800a 0x3246da83570f1a 0x28c02a85fd0d4e 0xd740c480fd0222)) (q (w 0x2f2c4cf81ab0256 0x3a2c08e884f071e 0x160433b82d50bc6 0xbc43ca88650a9e) (w 0xc4c3ab86bd1066 0x1dc35f82fb0f66 0x16ac5fe829e8263 0x18ec31c86911882))))) (q (q (q (q (w 0x20c7ac84fb0c6a 0x205c098882309e6 0x21b4432854f00ea 0x1c9c07d88690232) (w 0x31417887af0f2a 0x1a9c21789628233 0x1eb41c683e50432 0x1d840668ec10c02)) (q (w 0x6c43388570626 0x21944348aa90ab6 0x30c433883310da 0x27f417d87b31342) (w 0x31407d811901d2 0xc9475e8036819b 0x21cc41282bd1eb2 0xbec35c82f10e4e))) (q (q (w 0x16341378226806f 0x101c2048817059a 0x254178879500ea 0x22540c481ab0263) (w 0x21a40828aa90ab6 0x219c419886d10ca 0x26fc4fe80cd1342 0xbec07486bd0f66)) (q (w 0x31407d81190626 0xa94198845c819b 0x2b345a98c110552 0x21b4437863706b6) (w 0xbc439387b91066 0x3ee2f48581019a 0x1fc41578e3b109d 0xcb419980570ab2)))) (q (q (q (w 0x1ebc35f828708b6 0x2d4c54185031046 0x1db42c882f100ee 0x18dc461854f06b6) (w 0x2194434886f0382 0x160407d883310da 0x162207dc0cd018a 0x22ea08cc2010b66)) (q (w 0xd8c0f283e508ae 0x140c5418c11007a 0x1ebc3dc87b313fa 0xd6c5a983b30e4e) (w 0x18dc17882fb01d2 0x20cc436886510de 0x33407d89a110ce 0x17435940cd818a))) (q (q (w 0xd740c484970022 0x19141608339066e 0xd5c35b81a10f56 0x26fc18986bd06aa) (w 0xadc248405d85f6 0x3ee1ae83db01ae 0x1a32066c0cd1081 0x3aa09fc68f0ed6)) (q (w 0x44c12140eb800a 0x21920a1c95d1046 0x5cc42780c50256 0x5040a380eb019a) (w 0x142075c0c31066 0x21ba0a4c6070302 0x44c05b40eb81d6 0x30483c40b781fa)))))))) (q (q (q (q (q (q (w 0xa0c39c414b800a 0x57e4b580a3050e 0x8c0c480ad0099 0x10a4727811682db) (w 0x215c1e387ad0432 0xc4c3b0847310ce 0x44051800501fa 0x1af40c4851b05c2)) (q (w 0x33417e835d0626 0x3ac419816d018a 0x1eb423a857282df 0x219c434886510ae) (w 0x1d5c3b0816d0a36 0xbc4189835d0f5e 0x334062816f109e 0x3ac419886d0296))) (q (q (w 0x21a409f886482df 0x1c9c2c587af0f2a 0x4fe006882305e2 0x213c0c2caa51045) (w 0xc4c35e813f033b 0x52c06680c502de 0x10f209fc0eb10da 0x4fc437416f962a)) (q (w 0x6242d483ea827f 0x5cc67283130d7a 0x68e002835d01fa 0x69600283d30015) (w 0x6ec5fe82870191 0x1aac4cf84a30de6 0x28c1c785730d6a 0x21a40568865112a)))) (q (q (q (w 0x5b428d886d05fa 0x1ecc3ab82f10f5e 0x1af40c4801105f6 0x68c427810b0626) (w 0x334062835d0296 0x1a820a5c13f01d6 0x11a411441a38942 0x27bc0b583d10b2a)) (q (w 0x285c072851b12aa 0x5cc07383e90742 0x33409f819d000a 0xd7418986bd01fa) (w 0x39607580c50296 0x285c28d80891151 0x1fec0b980e70742 0x44c0818811109e))) (q (q (w 0x39441e882d0162 0x3140a5835d01fa 0x1409f80eb019a 0x2f7c06b85188113) (w 0x1c9c0868343159a 0xd6c36d888d1256 0x30c0b640e582aa 0x54c0dc80be81d7)) (q (w 0x2145528eef1566 0x31441a88311036 0x13a40b74085819a 0xf1c6e482190992) (w 0x62400887610146 0x30c1ae83130d7a 0x3ac0448831106e 0x1312008c473019a))))) (q (q (q (q (w 0x224419835b0186 0x24c0aa80f8817f 0x35c30b88208127 0x24c1ae83db05ea) (w 0xd6c5668467025a 0xc4c35e84730022 0x2fc04482f10e4e 0x20ec60880848023)) (q (w 0x2140498184810b 0x1af435c8011109e 0xbc418982fb0e4e 0x13a008c089017e) (w 0x1a9c0ad84e706da 0x18406a811109c2 0x13040a480510782 0x50417887b90e4e))) (q (q (w 0x329c2fb404f800a 0x30440508f050d4e 0x9b2042c2f10e4e 0x352420883e300c2) (w 0x13d41eb812e80c3 0x1fc2049c80f0016 0x48409280930b6e 0x11341f482d10be2)) (q (w 0x24e002814102e6 0xb14501822d0341 0x44400186b30e16 0xcb45a981e50076) (w 0x130417e835b0a06 0x21b4427814d02a2 0xd6c33b81470126 0x20cc00880cd018a)))) (q (q (q (w 0x35c47b403b8112 0xf6c20f81e5065a 0x21b45a9850306ba 0x20cc01d835b05fa) (w 0xfa201dc089019a 0x1ff40a080491dfe 0x39c05882f50a36 0x24e1ad85031046)) (q (w 0x119c0498143109d 0xec419835b0a06 0x31406680890022 0xc640be90808023) (w 0x44420403b862e 0x244473f81788023 0x24e2288bd28113 0x3dd205fc09920b5))) (q (q (w 0x383c42740cd8152 0x15bc14040e78db2 0x176c7ca860f0b82 0x5440a681ae81f3) (w 0x1e09180068243 0x205c07880e70f59 0xd74060876101fa 0x30c42b88330626)) (q (w 0x13aa073c00510ce 0x205c864820501ca 0x15d4437835b0072 0x219c42b883305fa) (w 0x213c034907881e3 0x30c42b801101e2 0x32d2034c00510ce 0x24ac1fe810d050e)))))) (q (q (q (q (w 0xcc2d886db0402 0xd6c17e889b0396 0x1eb406c816e8067 0x23c429e87610152) (w 0xcc07e80e5205e 0x21bc1ad875b09d2 0x3423982fd080a 0x1f2019cec110ae)) (q (w 0x181c25782ed0146 0x21a4019884f071e 0x219c76080e700d2 0x219442b80c301d6) (w 0xce05a80111066 0x2c404e8e171009 0x215c411808b0a3a 0x6a2019c0331066))) (q (q (w 0x12dc129857d18ce 0x224106809280d3 0x9bc03c407d8ac6 0x12c4236407997be) (w 0x92044c3810706 0x967638eeb0472 0x1422084ad1539 0x24e2588bd48117)) (q (w 0x38c0b1808102fd 0x274415b81208103 0x1e0448583188147 0x1af40478b0501fa) (w 0x2d617d87b30626 0x33942148b230c41 0xbec4df808f01fa 0x15141a040c3800a)))) (w 0x137c15786350282 0x38e00280ef03ba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1058472920454586482),(1,220453289410566),(2,223),(3,1035946124077326450),(4,549711876442984031727257051178),(6,121510666362994),(7,4206335084793312657414),(8,16644571322),(9,517972787932028935),(14,4169342507558486753286),(15,747788327911460495553596801038),(16,1035927977504489559),(17,287),(18,9335137998015013798062),(19,391843957598109710),(20,1974503),(21,37783175091511413495488558),(22,1581239),(23,15705055407),(24,1925295),(25,119859653853249),(26,1918673077040220094479),(27,594280738806770214743078084667),(28,1974447),(29,824254950620184690),(30,113652235457531251960594505),(31,4612172457769041354800),(32,1974318),(33,1974507),(34,1925351),(35,1080966727188471920),(36,8670956121169920614514),(37,14362787854),(38,1925166),(39,542255520345181084968041267227),(40,513466988409577494),(41,37783359595007339110342716),(42,130845172359183),(43,6368939076971017257972522568499240),(46,2515315931222800982376299270463528),(48,55497419014481076904577284604984147974),(49,1581242),(50,8855473083362116239447),(51,108203325485551235583762519),(52,1139547611097522290),(53,3691372569),(54,238),(55,8781708637710000169099),(56,508942495980642326),(57,1135039063197958186),(58,7583834159),(59,432),(60,53174231615183741263540854752941711419),(61,247725469846388753),(62,9335174030110903418995),(63,75264155635162102235725938),(64,4462672394621428266137507580747915),(65,113648177709826069652488308),(66,37783396267782814931476486),(67,213009),(68,9187519000632232583282),(69,9187514497032605311176),(70,34456525938062699905761286),(71,180238),(72,139102583791803),(73,136905372655817),(75,102816619257970),(76,16106659887),(77,623994323982949520452337795132),(79,1892398),(81,50180689582935294568089436109341417486),(82,463903200903553035),(85,132506923524311),(88,35738087776285),(89,1085453280492740667),(90,3711978096931407598737718757146634),(91,986372988440338455),(92,114852565094406983399596124),(93,8782565641051294381941166331781164),(94,27448008726),(95,131956899299393),(96,385050),(97,69521167552025279458983950),(98,1892544),(99,6491118875392857350265696187170822),(100,62129386946608),(101,1657386792527601681),(102,19193585671),(103,1040428282691068039),(104,960732746783178471124440047654),(105,563009333223759931),(112,11437373171306787553299),(113,4584369330238999902557572564484155),(116,3408064),(118,8338910223695779127410),(121,1121520566727778418),(122,9150666053128802877545),(123,792357796619918106011788296298),(124,75264524660118318021476466),(125,4243233055102634098714),(127,15973671026),(130,7505387898412198954681877622382619),(131,11437499287489785290790),(139,25993897478173524536410118),(140,13356005718149585920045),(141,1035946122064060530),(142,8486488680434570223754),(147,8634112156672665083962),(148,8634112154473641828406),(149,9335038846246115041307),(152,7342643306771049915493461585829903),(153,563016481593196636),(154,1058442131310518411),(155,91277847448039477437923375),(156,2351296),(157,40686628233238),(158,15053083657681976754216),(167,100608535552014),(171,1824007880823758854),(172,14905446625006609326090),(173,27202970889757340920266758),(174,1121499123834781831),(175,4169256927073421877254),(176,16107307089),(181,67103500542408130997485714),(184,75264524664630714949877934),(185,120410953375858),(186,76170960252442769107722299),(187,837768498751094899),(189,4362461201),(193,292764215570391063),(198,109417084915129658790273098),(201,139103053766684),(203,1080995317913796655),(205,9298194926832661831741),(207,10588822941716588077070),(208,222104838832168),(209,977347647177023544),(210,8634067138824708964486),(215,31131758528153741401669642),(216,13208413748962376736809),(227,76171182126785309744570427),(236,623996741539576004203577925746),(237,4612194984013112729647),(240,1139547061005746291),(241,71939646596776408078753966),(243,129208120270962),(245,1121522765482598514),(250,1949911),(257,842271545871089778),(261,7342497225312351914061631659786246),(262,15705333875),(264,102815948431406),(267,1080899648455303210),(268,6107512851),(269,284758549830683712087677796358),(275,792729752825872427),(276,968390482211733654),(280,517972787999858726),(281,1053964373293752467),(282,2515303550009019421672902249234470),(285,1017931725836279922),(288,175926222979120),(295,1499200),(296,819754100241612915),(297,139104933027954),(300,9187523502030620991545),(305,1693419988130267224),(306,4612231017211802509372),(307,1693419988130267192),(316,120410684416114),(317,32038784983802034270830602),(325,1657386792527724592),(337,1657386792527921200),(338,1711436585663037500),(339,1017933926738837618),(342,102816619585650),(346,2029376059480614297610),(348,102816350888050),(357,175926223011896),(359,58830448975883),(362,15436898419),(363,1017928977057505394),(368,1139534964968824946),(376,413),(378,270248417060904986),(381,420),(387,416),(393,428),(397,424),(413,1360149214235320362),(414,58830046847058),(418,124259646742642),(424,9187455941986816770182),(430,213014),(431,986407080079966322),(432,9335174018015335997554),(441,6369280797389296321101713841291323),(442,76473745654661923538010226),(444,9335043409226081976434),(463,2398346971951317467150),(464,986407080079573106),(465,1072090530805345312993221902378),(467,7464223873909382567510261274902572),(470,1017933926738862194),(471,1121520564580032626),(472,517972787932479526),(473,63779392733266),(474,1139547610090455154),(475,1099002568590942322),(476,9298239943588489093232),(477,139104932954226),(478,76473708756678420748140659),(479,139104932921458),(484,8855473083357954695207),(489,8634076146574324023435),(492,986406527370879090),(494,8634076146023963771018),(500,986406526230118514),(504,5838921775),(505,4966629390),(507,1071985919098724522),(509,481918149437308975),(511,4362567728),(514,139104932823154),(519,139104932307058),(521,264938815628590130272194052114),(525,463901001410535438),(526,385046),(528,292766964282376209),(530,842273197957398643),(536,9335174029561080111218),(540,1017933924591100018),(549,71939166909345409331716210),(551,121510397894811),(560,111225787599529898595065903),(561,463901001343385614),(562,8634076146574324047986),(568,1950094376000937998),(573,4362534960),(577,1139547610090717298),(578,24763383822),(579,517967839459205205),(580,1103481976277581939),(587,58830449360938),(589,59380809293866),(595,8191327264458147045523),(597,117660294545472),(607,1072090531617024569684957519901),(610,100609340956698),(611,70730646814484620961644594),(613,102816619380850),(615,9187464955233519591538),(616,63779392602162),(618,864770297319251994),(622,76472712537912401219207283),(630,842273197487636595),(632,15052962048396000591900),(636,139104932790386),(638,10200997914),(641,4362567736),(642,100616656707630),(643,986406529451647123),(649,61479310120983581885907971940762877992),(650,481917599077490714),(655,9335174019114646208626),(662,75264635318068610969821394),(664,950359589014364275),(666,1135039060379123759),(667,777497074875311477968066723887),(668,75264487708083373768818841),(670,19193880587),(671,8634062633022300176498),(672,13872514559911175979064),(673,517973337956999210),(685,108203325485551235583762470),(687,1139547611030405301),(688,7261682063565781206096727329161263),(690,7261682063566002567025611843829807),(691,990463861641951598581708652594),(694,4243233054552609906714),(698,1139547609553887346),(700,136352328237116),(703,1269807),(709,1441218405574606903),(711,4126125166683064173642484422395012804478689324),(716,15906463915),(720,96723363547906793613566012),(724,118209782341767),(726,6457139642003507781767),(734,8855301948767514066991),(747,1441214007528054825),(755,11437499269896189689875),(761,8338914727844826472562),(765,75264635367608206870896850),(767,886431263569140129518645469254),(769,307043890308155370335036063782),(770,56628540203050),(773,132507192107201),(774,8781713157805120544907),(776,8855274924974552252467),(777,792374110366181863118170431506),(820,1085494517279621265),(825,136904768684149),(835,136901748514982),(850,11806956639300933394492),(851,213856219643910),(852,13651153631026661179442),(856,34456525915544702910005266),(857,222652312666118),(858,224851335921670),(860,3449143),(862,3514655),(863,3547451),(872,21543215118),(881,3547423),(882,33853944816841031007174696),(883,220455571390504),(885,3186983),(886,3186987),(891,3318099),(900,3186995),(908,3547447),(909,3383611),(920,3547457),(924,160950038792278780000107315206),(931,3514703),(933,3187027),(939,3514711),(944,3514715),(946,3431499767861029175324),(954,463918595878346769),(985,3449191),(989,11142342363015744405542),(1092,95667176218673),(1093,9187564043225508741272),(1094,3383583),(1098,136354877808745),(1108,119311441690777),(1119,3481959),(1129,3506368),(1130,29058351118),(1132,1058448728514674830),(1133,11142297321521979711530),(1140,216198623455789070),(1148,11437526296992653131814),(1158,1504264404861640721),(1163,136904768675993),(1164,16175161566),(1171,224854087524358),(1173,3416379),(1174,9335052420824390131869),(1176,707150362641645626),(1178,3481903),(1190,3547439),(1191,93693817303194937204064271),(1194,139103053766856),(1195,3416445),(1198,136352328237113),(1208,842267148361449518),(1216,15503966383),(1229,8486340029205837258813),(1231,13208413754460270542886),(1232,128658296430691),(1234,14631010331),(1239,138554573144173),(1242,3481969),(1247,3449203),(1248,139104932815061),(1251,8486484158686758821927),(1252,16040878255),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1257,9150639008432972570679),(1263,13208332681418425950255),(1265,1071985919098314891),(1270,16980344949),(1271,9335052420824927125704),(1275,3481963),(1278,3416427),(1281,562985691509047338),(1284,14020088508102268911676),(1287,13577366650333239574576),(1291,999917328870744214),(1292,999919527894032538),(1296,8634112159971199967296),(1298,1139542662824951925),(1299,1914056233065988110),(1307,999917328266371207),(1313,100617461899411),(1316,563016481593032760),(1325,1441220604597829661),(1326,1053945129088696492),(1329,13356005721448725102666),(1330,1121528813870252208),(1332,1035948325248360595),(1345,563016481593065532),(1346,62126769504303),(1351,9150638968851158327395),(1358,8486502191785355919560),(1362,157236001693722),(1364,13208413754460270772294),(1366,136904701575337),(1378,8670969634721743126733),(1382,1441220604597854264),(1384,8191340772507713495179),(1390,34456525915544702910005271),(1392,11806425149669825175577),(1393,1441214007528095791),(1396,28110587807869520008265734),(1400,1414199006430904349),(1401,1540287703315832914),(1420,34456636623030742931537938),(1426,139102986543307),(1439,1666466560019808338),(1449,68723839295536),(1454,200664362090536),(1469,1378133375638200343),(1470,1085496717980950733),(1477,986391134678147211),(1482,120409074057373),(1498,6125552635188981368508883293814790),(1499,1666466566462398514),(1507,121510733349021),(1509,1540294300318351379),(1510,132505379938449),(1511,136903762043084),(1512,136903761952921),(1519,1441220604597854256),(1524,18438258805648117498970122),(1544,1441220608355999797),(1561,1139547611365736648),(1565,9335169523761758757043),(1569,157236001693710),(1572,36272091640008665385730100),(1582,17531416866987303042629638),(1595,616567892894377280160583205006),(1603,1581105),(1616,1747432393037717551),(1617,222657211752454),(1619,1819489987075645487),(1620,120409073991837),(1634,12550750355),(1636,136903762042904),(1647,98416425255046),(1650,8486502191235264069766),(1651,307042983687456023622700843014),(1656,16175055023),(1659,71939609680754869359984774),(1663,1135039063399309484),(1665,1040449725651321031),(1673,11437499272096421175334),(1702,126456051392551),(1709,824256600088977543),(1715,995415378779332754),(1726,968374537145409671),(1730,8670987648018593210506),(1738,1139544862251368620),(1759,139104932954293),(1766,13355929156955920621615),(1773,136349643120727),(1781,8597218688323234226386),(1783,1071953480082833547),(1801,1135033558256771143),(1821,118209782366361),(1827,842273747646120104),(1832,9150404784419448447030),(1842,8670969634171383144587),(1861,1058470171944280203),(1867,12953395246),(1886,544997681681326127),(1888,14630608971),(1892,75264524642109965081100456),(1910,183623408468015),(1912,6125438744705404038538038238920710),(1919,118207768879242),(1922,222654258888719),(1923,9335052420824926757018),(1926,26391433494550),(1944,102816485187731),(1951,4612203994514123972650),(1961,62126769537071),(1962,213858702778378),(1964,66524816007216),(1967,13355960682153648021546),(1979,563012080190840879),(1983,767614100285683728870908674075),(1984,8486502191235264340118),(1989,139104597270728),(1991,950361788171845811),(2001,11585037196439035723823),(2011,1139547611030438069),(2017,1010267275345448851108805279782),(2042,1139544862251368629),(2049,9298212957725321977899),(2053,139104060399773),(2055,216198623455821838),(2104,842273747645841542),(2111,131953073455153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5cc12983610bf5 0xe241af40e5800a 0x3f409283510276 0x13941f48a190782) (w 0x14b2073c00502e6 0x140b9825306c2 0x53408089ca81d7 0xcac197835702a2)) (q (w 0x85c1cf900f11d2 0x1fc40228867040a 0x205c29c80ad04fe 0x4400288691302) (w 0x21ba077c0291066 0x1c9c2ee807d00f2 0x4407780bf05e2 0x41203cc0051066))) (q (q (w 0x9406088671342 0xb544198cf1102e 0x9600282fb137e 0x205c05680a31f45) (w 0x268407d81190072 0x7941c38b7d10ce 0xd6c5a98acd0116 0xb54012886f0126)) (q (w 0x253441982f10e4e 0x1f643280770d7e 0x33944e081930101 0x38ec07e83590332) (w 0x4140bb835d098a 0x29a417d89bf0abe 0x30c04e87d910ce 0xb5408e8e8b1342)))) (q (q (q (w 0x21a403a88170b52 0xcc07489fd00fa 0x1400880791066 0x7ec31a8c768103) (w 0x2d4c79f82a504de 0x20443789af06b6 0x219c4d080c3012a 0x205c08e85a91d16)) (q (w 0xcc03e886900ea 0x20cc17887b905aa 0x1e443280e913fa 0x15405a407d8022) (w 0x219c4d081510762 0x19842ef8919098a 0x15600285e910ca 0x31c03082b71f45))) (q (q (w 0x2b420e80c10222 0x2b340f28055102e 0x94437835b16a6 0x20cc17887270982) (w 0x1afc4a687470d7a 0xc4c3ab8bcb00ee 0x96432884f071e 0x1314292855300b9)) (q (w 0xc409588671342 0xbec3d986610cee 0x219403a8817071e 0x121c2a8876480ab) (w 0x6345048525078a 0x51c01888671342 0x154437835b098a 0x944348075102e))))) (q (q (q (q (w 0x27f403e884f071e 0x1ee417d80e90f66 0x130403c886505e2 0x9641980110066) (w 0x19a45e68bc708c9 0x108413787d914ca 0x2cc0568205073e 0xe4437881706b6)) (q (w 0x14022886700d2 0xefc2b48f8a8063 0xba4578405584a6 0x105c20a8c490eca) (w 0x37bc005405d88be 0x1a62f281cf019e 0x9bc0348461102d 0xdcc13c805d141e))) (q (q (w 0x32c27386350fb2 0x255c4da8a09054a 0x1c9c394872d0e36 0x21bc4d7835b0d4a) (w 0x219c018886900aa 0x20cc2608661008a 0x4ac0604031800a 0x15641980e5109e)) (q (w 0x81413780f910cd 0x24ac393834317be 0x135436d888d179a 0x7ac07381410312) (w 0x21bc1ad80ad000e 0x219401c881700aa 0x4401980250062 0x2ec030405d9066)))) (q (q (q (w 0x1d1c085811104e2 0x1dc0288b530182 0x174427838f0626 0x2b402a886f06b6) (w 0xbf42608039102e 0x9401888651066 0x33fa01cc0110066 0x18340b5850900de)) (q (w 0x178c00580490896 0x12600281730b52 0x337c18880af044d 0x3e043ec83a3024a) (w 0x1efc13782890506 0x18d427382a5007e 0x26bc1db82a701c6 0x21a417e80490a36))) (q (q (w 0xd6c0f5800702e6 0x1441980eb10de 0x39c3688ae2807f 0xd6c01f8817015a) (w 0x20cc00380eb10de 0x5d201fc8690062 0x734218800b026a 0x1f642ff83190076)) (q (w 0x1ecc07e8817121a 0xbec02880750e8e 0xfc427838f0626 0xc4432803910d2) (w 0x443308833004a 0x21f2012c0330982 0x280c43b40318056 0x57c49381888073)))))) (q (q (q (q (q (w 0xee18986bd019a 0x2a743388429167d 0x27b430e403f800a 0xbe01788168093) (w 0x340a028c0051589 0x1424c849d0882 0x544cf40559152 0x1ecc08781b9011e)) (q (w 0x2dc20e401585f6 0x86a02ec0c10282 0x1ae4047830f014e 0x234186406185f6) (w 0x1640da80a7061e 0x8b4359815880b3 0x604231841b00be 0x62a034c109021e))) (q (q (w 0x1b8c38c818700b2 0x1be11a89de80b3 0x1e60028449094d 0x120a037c06f1b99) (w 0x127203ec3b51f1e 0x1424f4081800a 0x23600284988117 0x2b42049c0051431)) (q (w 0x144f7409d800a 0x2be0028dea8147 0x3992059c00507b9 0x1478340b5800a) (w 0x2fe00283d28177 0x8ca061c005146d 0x140ec40cb800a 0x260028008819f)))) (q (q (q (w 0x285a071c0051259 0x178c40b4005800a 0x39e10f881681cb 0x205a074c1cd102d) (w 0x91c44440ef843a 0x3e612e881681e3 0x33da07dc9c9102d 0x361440b4101848e)) (q (w 0x42e6ad8816820b 0x205a086c8d9102d 0x91c76441119afa 0x4761238a5c8233) (w 0x205a023c047102d 0x91c0b841219716 0x49612381e28247 0x205a032c24700c9))) (q (q (w 0x91c83f412b8b5a 0x15a46198670825b 0x460318010825f 0x19d43388bb7015d) (w 0x1014075800c815f 0x38408a8ef0826b 0x9ea09dc1b5061e 0x20d420d88db00b6)) (q (w 0xd5c09d851280b7 0x2a14175805b057a 0x1c9c13f8f530bae 0x1dc38c894d05e2) (w 0x101202dc2fb137e 0x18c420413b8a3e 0xfb45ae85ba827f 0x153406482a3046e))))) (q (q (q (q (w 0x1e5433b82fd04b2 0x326175827f05e2 0x2a14064805b109d 0x19dc3308f530bae) (w 0x32609f82f10e4e 0x1a9a057c4b5015d 0x2bc42780e1022a 0x34405283230fee)) (q (w 0xf243088d13061e 0x4fc06488731072 0x1dc38c894d05fa 0xeea052c2fb137e) (w 0x29409a813b0b8a 0x296008804d0b02 0x14a4268854d0ce5 0x20404683890852))) (q (q (w 0x1dc38c830f01fa 0x21ba057c2fb0f66 0x2942c0813f0056 0x29c39c402b9066) (w 0x18c29a40a18142 0x2ba015c02b014a 0x6d4057c84f096a 0x21dc02d87fb0193)) (q (w 0x1c9c3308f7715c2 0x3f0a068c2bd05e2 0x21cc06680bd001e 0x1b8c17a815100e2) (w 0xc0417f82fb0f66 0x1afc18e80570576 0x2b345a981e500ee 0x21bc1ad82f10e4e)))) (q (q (q (w 0x4405286610b02 0x3e419813f0056 0x3c09f805d0065 0x114021802b00c6) (w 0x2f440978674801f 0x15e25a80788057 0x2c40c989a10091 0xaf417d89bf027e)) (q (w 0x13c2024c00f1066 0xec31083c508ae 0x21a44d0818d01a6 0x27f405889af10de) (w 0x26fc15e84c1060e 0x124420800f05f6 0x210401880631066 0x3c03188330092))) (q (q (w 0xc4019813e8063 0xda45f4403180c6 0x1b9c15f85668067 0x1eec1178013139a) (w 0x154c571831d003e 0x20e42de81b50a9e 0x49c2b08837105e 0x1c9c17e8063106a)) (q (w 0x1ecc03b894d05e2 0xc400782fb137e 0x4dc2f58dcc8027 0x211c4228a210aca) (w 0x32201dc2fd1086 0x21e443887f500b6 0xc4009803b057a 0xbec3d9830713fa))))))) (q (q (q (q (q (q (w 0x18c0078077129a 0x3af4570887b0cc2 0xec178872710f2 0xc1c4fe80310026) (w 0x1dc4a682fb0f66 0x344a024c063001e 0xfec0da813706e2 0x402c4e3405b857a)) (q (w 0x6840d985ab02ae 0x2a142eb87bb074e 0x21cc01b899b04fe 0xfec1aa835700b6) (w 0xec02482050ada 0xbf40318013057a 0x253417887950e4e 0xbec3d980770e32))) (q (q (w 0xc4007830713fa 0xec41740138cee 0x1ecc03b894d00c6 0x3c18389fd05f6) (w 0x102400f40378062 0x20f40da89df14c6 0x20d409388371072 0xbec3d98077129a)) (q (w 0xc4007830713fa 0x3da00fc013006e 0xbf4031887901a2 0xc400782f10e4e) (w 0xee00f8013006e 0xaf4102805b0071 0xdc009801f0076 0x1dc4a687190062)))) (q (q (q (w 0x18d40044013813e 0x213440084fb0d1a 0x8142b681470a6e 0x211c42282bd03b6) (w 0x1dc35f8063105e 0x4c03a800f0026 0x3edc03e400990d2 0x4e004800f05fa)) (q (w 0x4400980fb00d9 0xdac3ca83a68027 0x2a147a982f1063a 0x201200fcebd04fe) (w 0x21a47a98359081e 0x440048833027e 0x240e340138026 0x198400780131066))) (q (q (w 0x104a004c13f0022 0x22009c2bb05fe 0x9c446d40318082 0x2f3c445403783fe) (w 0x4942e58aad0056 0x158c2ee81230232 0x8140da806e8073 0x1ecc42288431442)) (q (w 0xee17d830713fa 0x6cc1aa824d018d 0x1c9c689850308f6 0x1c64371894d05e2) (w 0x20cc018803b00ee 0x126031800f0cee 0x16c08380af0fe9 0x1dc38c894d036a))))) (q (q (q (q (w 0x6cc4e5405b857a 0x5340a88f7f06ae 0x21c4102851507f6 0x1dc38c894d00b6) (w 0xc741918321057a 0x3c031803b0092 0xc400888330cee 0xeec2fc83be8077)) (q (w 0x44004803b00da 0xe410683be8077 0xbf4018803b0ac6 0x460088009001e) (w 0xc341b4827715b9 0x1c9c165847b0612 0xe603b871905e2 0x118c01b82770141))) (q (q (w 0x21f4801887711b6 0x3c0088077129a 0x4609f80311066 0x219c102801307f5) (w 0x2b3418e835b0062 0x3c17887270022 0x22007c13f1066 0x1012004c00f0052)) (q (w 0x24411400f9ace 0x18c012813e8013 0x384c1d840098012 0x120a008c87710fa) (w 0xcd4004400f801e 0x2407f80908027 0xdec07c806c804b 0x33142448d948063)))) (q (q (q (w 0x2401884ed0696 0x1ebc51280828063 0x166461d403b85e2 0x38c5ca84fb0176) (w 0xea024c00902ca 0x24108804d0062 0x24276803a80b7 0xc6026803100b6)) (q (w 0x21f407a89d30a81 0xbc43d7882710f6 0x21944d785428077 0x7ec017803b00b7) (w 0x18e026802e80bb 0x1be13285a10135 0x2014420836d10dd 0x1c9c037834f02ca))) (q (q (w 0x2401d805d05e2 0xc4031886910da 0xd3c0044031809a 0x16e02d88668077) (w 0x2202ec2230011 0x80c004406381ce 0x1c60b4800880df 0x2203ac1670011)) (q (w 0xd1c004407982ca 0x26e1a6800880fb 0x83a050c3530011 0x4c16140a58026) (w 0x2c61568008815f 0x2205dc2110011 0xae400440bd81de 0x3260098930818f)))))) (q (q (q (q (q (w 0x22068c2d70011 0x27400440d386f2 0x3861d78008813b 0x2dea071c1050011) (w 0x43400440e78026 0x3d6654800881df 0x2207bce470011 0x3cc400440b5816a)) (q (w 0x3ee009815a81f3 0x2204bc0970011 0x47400440ff884a 0x11e0238008820b) (w 0x22065c0cb0011 0x4c25f41078242 0x4563438008821b 0x1ac208cc4cb0011))) (q (q (w 0x8ec004411d8026 0x48e0098c5c8243 0x22076c0ed0011 0x25c400440918122) (w 0x49e8388008824b 0x22097c4ab0011 0x141c004413582ba 0x4de009820a8013)) (q (w 0x13a09dc0130c25 0x4c034404f8026 0x4fe0098b1880d3 0xca02cc01300b1) (w 0x4c01c40338026 0xe602688668027 0xd7434780fd09b9 0x24128809b0282)))) (q (q (q (w 0x10a405940099b7e 0x44c1c781410902 0xf04004884f154a 0x26842a184970b56) (w 0x1dc371882310ca 0xc402683130eae 0x16c01c80bd03f6 0x1882004c1fb009a)) (q (w 0x42406b80d90252 0x12d4061803e8073 0x2c27e8aa5109e 0x1dc37188231342) (w 0x1c40a082fb137e 0xc4004803b00ea 0xedc4274009809a 0x20c4028635021a))) (q (q (w 0xc6411884112ba 0xfe153807d0a7d 0xbc403b87af0061 0xfc02480910063) (w 0x13428d8009017a 0x21bc0278aa480fb 0xbc027c8651082 0x213c03b88230dc6)) (q (w 0x1f428d80bd007e 0x365203ec04d0012 0x3a5c0d440b384a6 0x30e28d80bb01c2) (w 0x1b8c061804f1045 0x2f401f884f00ee 0x1f428d80bb0166 0x2a01fc009009a))))) (q (q (q (q (w 0x13e0b985f3019e 0xbc43d7802f0105 0x146c1db80eb0c6a 0x1014227803a80fb) (w 0x1f404880310906 0x3d4004804d0a36 0x2c940514031807e 0x16002822912aa)) (q (w 0x2fa03ec4d30809 0x5cc027865f068a 0x13f2051c3ad076e 0x504038806f099e) (w 0x208c15380a30076 0xfc004804d0a36 0x130401040318062 0x260048031109e))) (q (q (w 0x45c04083330345 0x23c06a82cf01fa 0x213c1c481310312 0x19c55481ab0036) (w 0x225442089a10ab6 0x27dc436886510ce 0x1dc18d86e3117e 0x6e023802d05fa)) (q (w 0x213c579810b1bb5 0xc4c3ab88650016 0x34408382a70852 0x146c00d80b10872) (w 0x45200dc04d0012 0x290c0cc40218a0a 0x4d409281a901f2 0x6c010802d0176)))) (q (q (q (w 0x3a409540318012 0x2c3ec8135007f 0x41c0a08075010e 0xfc3ec40478142) (w 0x5040388087024e 0x8402380f70076 0x104004801b0062 0x6e01785788013)) (q (w 0x4a44168e510c35 0xc654788748043 0x8642eb82f31395 0x208c00d80150a7a) (w 0xbc420886510da 0x5603b86e30e62 0xbc42d787af0106 0x219c42b8ec10936))) (q (q (w 0x7ec031802f10d2 0x38a00dc03b0012 0x5201fc0e513c6 0x1ebc12080830506) (w 0xbc44ae88410e62 0x219c0178ec100ee 0x3ba00ac85710d2 0x62429380950356)) (q (w 0x1dc18d86e3117e 0x50400a803f0a1e 0x6c434889510ca 0x139c06940158012) (w 0x10a4264833d0282 0x14a00dc8570906 0x6c43780730066 0x33410c81371342)))))))) (q (q (q (q (q (q (q (w 0x27dc2eb8ec10a7a 0x210439886e30ec2 0xbc03b83130636 0x1984026851b10ce) (w 0x215c4348823002a 0xfca00ac0410012 0x14f409b80a90726 0x219c4d08ec10432)) (q (w 0x1b8c4fb886510ae 0x2402680770636 0x1c04b800a8037 0x6c05880ed0222) (w 0x54004804d0a36 0x2603e8482800f 0x1a00ac1fb0075 0x1d1c2064007813e))) (q (q (w 0x1814411401b8626 0xbe0fd800710ca 0xce411806b0fe1 0xef2017c02f01fd) (w 0x62201fc1e1047a 0x2b4020c08f00d2 0x210c46986bd0b02 0xc6c49a833a808f)) (q (w 0xacc18e8308809b 0xacc31d84c680a7 0x18401c810f139a 0x6d42ab83b10c06) (w 0x212c40e88450aca 0x26fc18d88bf1086 0x9dc4e6406185f6 0x106c0208039021e)))) (q (q (q (w 0x26fc18986bd011e 0x14e17d86b900a6 0x3d6411780310b1d 0x14c125847b07fe) (w 0xc6c45f85e90c0a 0x1872029c2fb137e 0x45c31d870b0276 0x339a001c9cd0006)) (q (w 0x150c24b81b707ce 0x18e18d893504ae 0x10618986bd0081 0x19e159831f0611) (w 0x144435981b10341 0xe4087820703fe 0x22fc04784630082 0x6d403389bf0636))) (q (q (w 0x1c05682fb0d72 0x81c35a8fc280d3 0x118c01c810f03d2 0xbec4df808f0836) (w 0xc6c45f81b50a4e 0xc443d80ad00d7 0x1a600385e900d2 0x1dfc3a58ca30875)) (q (w 0x11541d5855d0ef6 0xc14524826709a2 0xbc43d781ad0606 0x99a03ac10f0c6e) (w 0x95c4e6832703d2 0x19e03a806704aa 0x310c0c48039021e 0x1ebc18986bd011e))))) (q (q (q (q (w 0x1ae418d893505e2 0x18dc43882fb137e 0x1a443a8877015a 0x2ba2034c5e9000e) (w 0xb9c54182a507de 0xec203ac0df0246 0xb3c03a81b70032 0xc4c35e808f0312)) (q (w 0xbec4df861d0f72 0x1ebc18d88bf007a 0x2b4020403d85e2 0x144403540758b02) (w 0x19842f480ad0082 0x4f2035c0070083 0x641d281e90d6a 0x1f61d8823104aa))) (q (q (w 0xc6c49a8c8711b5 0x1c01d81fb10ca 0x11e02680468107 0x7ec023807510e5) (w 0x208c04180070076 0x41417c8ff4808f 0x5402d404d834e 0xbc0038047009a)) (q (w 0x16e513831a808f 0x179a03ac043008d 0x6b415a40838212 0x95404781ff040e) (w 0x21e18d893500b6 0x1fcc0a2818f100d 0x23c0c481031eaa 0x3c1204ac3130d7a)))) (q (q (q (w 0x1f6c04a824d0106 0x210c0bd8ca71942 0xb8c05680868107 0x9bc1bd8082810f) (w 0xbc1718871010e 0x1c03a82fb0d72 0x21e056841a8107 0x1d4023804100d1)) (q (w 0x182020c0070106 0x9bc1bd806b00a6 0x6d40208677010e 0x1c03a80470106) (w 0x7fc01c81ae8083 0x16c12a808f040e 0xbec4df831b126a 0x207413881ae80a7))) (q (q (w 0xb8c330837b00fa 0xf2030c26f0bd2 0x18441580211ca2 0x6240298039059e) (w 0xb8c41680ad011e 0xc6c49a83130d7a 0x4a441282fb137e 0x2b40294021904e)) (q (w 0x14e413882505c6 0x1acc0d780190a55 0x23c0c48039059e 0xc6c45f83130d7a) (w 0x14aa01cc2fb137e 0xe4126824b0c06 0xdec40e8271194e 0x8433b805304de)))))) (q (q (q (q (q (w 0x1044128129104e 0x11c03a831b117e 0x15fc01782e3000e 0x2b40034021800e) (w 0x14c4664808c805f 0x13401d809b007e 0x44c0c4884f0282 0x23c37180fd0206)) (q (w 0xe6014800700ee 0xe201fc18304a9 0x1144118021005e 0x1074003402f8042) (w 0x10602280208073 0x19d4040853303e9 0x296a023c7fb096a 0x3d5407d8ca1063a))) (q (q (w 0xe2477683cb078e 0x21e43fb84b50102 0x42407e803f04fe 0x16a01fc10f0206) (w 0x210401d81fb190e 0x5043988747007e 0x310c42780470312 0x3f408183130d7a)) (q (w 0x10403b894d011e 0x2b40038021005e 0x1aa4436403f800e 0x7ec2148257060a) (w 0x253402a803b0126 0x1c17d89bf00ee 0x11e08187f101fa 0x81c20684e90039)))) (q (q (q (w 0x1cc76088570172 0x1d1c023886710da 0x43c08482f10f72 0x1af40c48141011e) (w 0x19a00ec0070626 0x7443c88810772 0xbc43d7871910de 0x42403b894d0a42)) (q (w 0x310c427808f021e 0x1c18986bd0312 0xbc010803f015a 0x2ed200ec0070082) (w 0x72017c31d0606 0x7641180210052 0x53a010c04901e9 0xb4420827f015a))) (q (q (w 0xfe434801d000e 0x10619683670595 0xfa01ec03d0765 0x92403e40478052) (w 0x35428882cf00c6 0x1f2024c077129a 0x144416781150356 0x107406a866110ce)) (q (w 0x2b403b894d0182 0x13602185e910ca 0x328437581bf1769 0x11c026405384ee) (w 0x13601f801d000e 0x3bb412b85850c39 0x1c2400c8017015e 0x95a00bcca100a6))))) (q (q (q (q (w 0x1d1c00b4019814a 0x253417d89bf0626 0xfa00bc0ad00ee 0x36c35440538086) (w 0x23c053808501ba 0x15617d89bf06ba 0x16e06b80d909a1 0x122030c24f0039)) (q (w 0x21ec43a847104e2 0x1dc05680c1083a 0x27341c983b08093 0x9c413b8063035e) (w 0x201423882cf0082 0x8443388651342 0x35403b80ad0e62 0x86024841d0182))) (q (q (w 0x219442b80151ebd 0xc1c4fe802110ce 0x1c2f480c10282 0x441c98002802b) (w 0xb3c03182490762 0x11c4288827104ee 0x12400a887710fa 0x2b420e80c101aa)) (q (w 0x1dc39885e905fa 0x14c00382fb137e 0x134023803f003a 0x1b94099400380c2) (w 0x1aa421d837d08ae 0x328437b8709015e 0x11c41388277194e 0x62008c7311822)))) (q (q (q (w 0x9c465081af0dda 0x98a00ac94d08e2 0x1aa430e84750a46 0x1c240088257015e) (w 0x54650815300be 0xc4c35e818908e2 0x26fc17887af129a 0x1dc3988c1105f6)) (q (w 0x140a008c05500b6 0xda4386861d01ce 0x6dc0d786b30c7a 0x11c4167827100fa) (w 0x26fc43d88750062 0x1dc4a680ad05f6 0x5620e80c101aa 0x2b4438801708e1))) (q (q (w 0x107406080d500ee 0x44288803c802f 0x18dc60880170c6e 0x1dc39880ad002a) (w 0x11c03080030086 0x7417e8007009a 0x283a001c03f0bd2 0x46434812f025a)) (q (w 0x17840f383950201 0x46200ac003000e 0x2b400181890282 0x660118017800e) (w 0x764208099000d 0x72010c05900ed 0x9c4009401d8086 0x4e400b401388f6))))))) (q (q (q (q (q (w 0x640198006802f 0x8e190802e8033 0x860018021000d 0x2240b9809300fd) (w 0x182c347402f8006 0x2d477f403180da 0x6425a81730742 0x44c01c40338006)) (q (w 0x3bfc1d0403d909e 0xc0b980b50032 0x22a427b8050807f 0x640018173007e) (w 0x11e01088648083 0xfda024c03d1045 0x54005838700ba 0x79c000812105c2))) (q (q (w 0x23e2000c5e10006 0x47200ac1b5027e 0x67c18f827301be 0x1c4005404d80f6) (w 0x642678057005e 0x12e41ba402f8006 0xc00c848309f2 0x14e1f8884e80a3)) (q (w 0x26bc437801f10d1 0x1c0178052803f 0x2405b8038805f 0x1422004c51b0006) (w 0x1bc0d2809d07ea 0x133c0b98057054e 0xe600180f30032 0x1c9c439819b15c5)))) (q (q (q (w 0x213c08982f10042 0x24003851b0072 0x2dc0234009805e 0xbc001800900f2) (w 0x11e1ec803a8013 0xa9c01c80c900de 0x146c2608019099e 0x24028803d0006)) (q (w 0x74420802f0a36 0x100401540099046 0xc00c84050776 0xac00f88408057) (w 0x7e290801d000e 0x14c2b189170031 0x3a00fc007003e 0xc1da80c70aea))) (q (q (w 0xc7401a8022801f 0x4c084810f0642 0x21946a68021006e 0xc6c49a886f10ce) (w 0x146c001800f1082 0x2400f801d000e 0x253c04740099046 0xc00a8006801f)) (q (w 0x3c08488650d72 0x3d642c5827104ee 0x1c9c420886d064a 0x1c17d86b905e2) (w 0x5c4118009018a 0xc03880468013 0x22a007c0090122 0x2c009c11f0732))))) (q (q (q (q (w 0x640658173001e 0x24401680030002 0x3c414540018012 0x1a3c2d5831b136a) (w 0x5844348001001a 0x640ca80070052 0x600480910006 0x50413784850515)) (q (w 0x16ac2c9803b06f6 0x21a4020800d0d1e 0xc012804302c2 0x65400380ad0122) (w 0x1ba00ac0190012 0x3c1538005023e 0xc170801902e6 0xc2002c0090122))) (q (q (w 0x146c0cb8005001a 0x2440038001002a 0x60048003004a 0x1600481950031) (w 0x2c04e83c10035 0x32c00c81730026 0x58400380ad008a 0x360018029000a)) (q (w 0xdbc18d89b50021 0x240b08867000e 0xa40228005001a 0x3e032884e801b) (w 0x2401680430066 0x460038005001a 0xe2446a877913bd 0x47c049808b0282)))) (q (q (q (w 0x13c00588a90a1e 0x46c05a8865007e 0x64001882302e6 0x4400380ad0002) (w 0x3c004802d001a 0x240168007000a 0x134013400b801a 0x44c62187751e1a)) (q (w 0x1f64432886d1a9a 0x1c00280ad0006 0x4400680ab109e 0x208c004800b005a) (w 0x12a002c009005a 0xb400c81910072 0x146c00380ad0002 0x2e0048005001a))) (q (w 0x146c00580a30091 0x40028003001a 0x302000c009005a 0x640048191134a) (w 0x70002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h48 h55 h59 h61 h79 h80 h92 h94 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570574 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3946,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,(R u98 Z1948 98),Z2895⟩,⟨⟨Z275,Z4163,Z275,Z275⟩,Z1192,(R (R Z2196 u47 47) u59 59),(R Z3199 u61 61)⟩,⟨(R u15 Z517 15),Z1344,(R Z2376 u112 112),Z3539⟩,⟨(R u15 Z735 15),(R u98 Z1735 98),Z2700,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,(R (R Z2058 u103 103) u112 112),(R (R Z2938 u59 59) u61 61)⟩,⟨(R u15 Z314 15),Z1224,Z2223,(R u63 Z3269 63)⟩,⟨Z548,Z1399,Z2594,Z3595⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R Z2747 u125 125),Z3839⟩⟩,⟨⟨⟨Z176,(R (R Z4070 u48 48) u112 112),Z176,Z176⟩,(R u82 Z1115 82),Z2091,(R Z2989 u50 50)⟩,⟨(R Z377 u16 16),Z1254,Z2276,Z3341⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R Z2641 u123 123),Z3682⟩,⟨Z948,Z1852,Z2782,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R u98 Z2145 98),Z3071⟩,⟨(R u65 Z440 65),(R Z1286 u81 81),(R Z2326 u125 125),Z3465⟩,⟨Z652,Z1508,(R Z2673 u50 50),Z3739⟩,⟨(R u18 Z972 18),Z1905,(R u127 Z2843 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3956,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R u39 Z1971 39),(R Z2907 u128 128)⟩,⟨Z289,Z1202,Z2201,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z524 15),(R (R Z1363 u31 31) u59 59),(R Z2381 u112 112),Z3553⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1746,(R (R Z2722 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1074 u81 81),Z2064,Z2958⟩,⟨(R u39 (R u15 Z318 15) 39),Z1228,Z2232,Z3318⟩,⟨(R Z560 u79 79),Z1404,(R (R Z2619 u55 55) u59 59),Z3615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1812 34),(R Z2752 u125 125),Z3848⟩⟩,⟨⟨⟨Z186,Z4076,Z186,Z186⟩,Z1130,Z2103,Z2994⟩,⟨(R u80 Z388 80),Z1262,(R (R Z2302 u47 47) u61 61),Z3375⟩,⟨(R u15 Z622 15),(R (R Z1494 u94 94) u95 95),(R Z2645 u123 123),Z3688⟩,⟨Z952,(R u39 Z1867 39),Z2789,Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4137 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1179 u95 95),(R u98 Z2157 98),(R Z3096 u59 59)⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),Z2335,Z3491⟩,⟨Z664,Z1513,Z2681,Z3756⟩,⟨(R u18 Z983 18),(R u34 Z1912 34),Z2859,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z2911 u128 128)⟩,⟨(R Z296 u66 66),Z1213,Z2209,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u15 Z530 15),Z1381,Z2499,Z3572⟩,⟨(R u80 Z815 80),(R u39 Z1764 39),Z2729,Z3817⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R u18 Z1083 18),Z2074,(R Z2963 u125 125)⟩,⟨Z332,Z1236,Z2257,Z3324⟩,⟨(R Z587 u16 16),Z1412,Z2624,Z3619⟩,⟨Z926,(R u98 Z1828 98),Z2761,Z3860⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4119,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),Z3003⟩,⟨Z402,Z1268,Z2307,Z3424⟩,⟨(R u15 Z632 15),(R (R Z1498 u94 94) u125 125),Z2653,Z3706⟩,⟨Z962,Z1886,Z2799,Z3901⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,(R u98 Z2163 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z469,(R u18 Z1305 18),(R Z2351 u48 48),Z3498⟩,⟨Z671,Z1617,Z2691,Z3774⟩,⟨(R u82 Z1000 82),(R u34 Z1923 34),(R Z2882 u55 55),(R (R Z3931 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R u39 Z2018 39),Z2932⟩,⟨(R u39 Z307 39),Z1217,(R Z2219 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z541,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2525,Z3579⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1792,Z2736,Z3830⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4061,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),Z2083,Z2968⟩,⟨(R (R Z351 u79 79) u103 103),Z1245,Z2269,Z3333⟩,⟨(R u80 Z598 80),Z1453,Z2632,Z3635⟩,⟨Z937,(R u98 Z1839 98),(R Z2776 u50 50),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,(R u34 Z2125 34),(R Z3013 u114 114)⟩,⟨(R u1 Z421 1),Z1280,Z2315,Z3460⟩,⟨Z638,Z1503,Z2664,Z3724⟩,⟨(R Z966 u81 81),(R (R Z1899 u97 97) u103 103),(R Z2805 u114 114),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z244,Z4158,Z244,Z244⟩,Z1188,Z2185,Z3192⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2364,Z3521⟩,⟨(R u80 Z708 80),(R (R Z1631 u16 16) u31 31),(R Z2695 u114 114),Z3792⟩,⟨(R Z1021 u92 92),(R u98 Z1938 98),Z2886,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3951,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1037,(R u98 Z1950 98),Z2897⟩,⟨⟨Z281,Z4164,Z281,Z281⟩,Z1197,Z2197,(R Z3200 u61 61)⟩,⟨(R u15 Z518 15),Z1349,(R Z2377 u112 112),Z3540⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1736 98),Z2707,Z3803⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4041 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,(R (R Z2059 u103 103) u112 112),Z2946⟩,⟨(R u39 (R u15 Z315 15) 39),Z1225,Z2226,(R u63 Z3271 63)⟩,⟨Z554,Z1400,Z2598,Z3596⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R Z2748 u125 125),Z3840⟩⟩,⟨⟨⟨Z177,Z4073,Z177,Z177⟩,(R u82 Z1121 82),Z2093,(R Z2990 u50 50)⟩,⟨(R Z378 u16 16),(R Z1256 u17 17),(R (R Z2297 u47 47) u61 61),Z3352⟩,⟨(R u15 Z619 15),(R (R Z1471 u31 31) u61 61),(R Z2642 u123 123),Z3683⟩,⟨Z949,(R u39 Z1854 39),Z2783,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1168,(R u98 Z2148 98),(R Z3092 u59 59)⟩,⟨(R u65 Z441 65),Z1288,(R Z2327 u125 125),Z3467⟩,⟨Z653,Z1509,Z2678,Z3741⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R u127 Z2847 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3957,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1044 u17 17),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2908⟩,⟨Z293,Z1210,Z2203,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z525 15),(R (R Z1364 u31 31) u59 59),(R u127 Z2420 127),Z3559⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u39 Z1751 39),(R (R Z2724 u55 55) u61 61),Z3809⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2065,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u39 Z319 39),Z1229,Z2233,Z3319⟩,⟨(R Z564 u79 79),Z1406,(R (R Z2620 u55 55) u59 59),Z3616⟩,⟨Z917,(R u34 Z1813 34),Z2753,Z3849⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4077,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1132,Z2106,Z2995⟩,⟨(R u80 Z393 80),Z1264,Z2303,Z3392⟩,⟨Z628,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2646 u123 123),Z3697⟩,⟨Z953,(R u39 Z1868 39),Z2793,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4138 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1180 u95 95),(R u98 Z2158 98),Z3111⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),Z2337,Z3493⟩,⟨(R Z665 u79 79),Z1515,Z2682,Z3763⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2872,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4017,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,Z2011,Z2912⟩,⟨(R Z298 u66 66),Z1214,Z2214,(R (R Z3229 u94 94) u128 128)⟩,⟨(R u15 Z531 15),(R (R Z1388 u92 92) u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3575⟩,⟨(R u80 Z817 80),(R u39 Z1765 39),Z2730,Z3823⟩⟩,⟨⟨⟨Z146,(R (R Z4056 u48 48) u112 112),Z146,Z146⟩,(R u18 Z1087 18),Z2076,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z347 u79 79),Z1239,Z2258,Z3325⟩,⟨(R Z588 u16 16),Z1413,Z2626,Z3620⟩,⟨Z934,(R u98 Z1829 98),Z2762,Z3861⟩⟩,⟨⟨⟨Z194,Z4120,Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),(R Z2115 u97 97),Z3004⟩,⟨(R u1 Z411 1),Z1273,Z2309,Z3437⟩,⟨(R u15 Z633 15),(R (R Z1499 u95 95) u125 125),Z2654,Z3719⟩,⟨Z963,Z1887,(R Z2801 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1185,Z2170,(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z484 u2 2),(R u18 Z1306 18),Z2361,Z3500⟩,⟨(R Z694 u16 16),(R Z1628 u31 31),Z2692,Z3786⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),(R Z2883 u55 55),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,(R u39 Z2021 39),(R (R Z2933 u59 59) u61 61)⟩,⟨(R u15 Z308 15),Z1218,(R Z2220 u123 123),(R u63 Z3265 63)⟩,⟨Z542,(R (R Z1393 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3589⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R (R Z1793 u97 97) u103 103),Z2738,Z3832⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,(R u82 Z1108 82),(R Z2086 u33 33),Z2969⟩,⟨(R (R Z352 u79 79) u103 103),Z1247,(R Z2270 u112 112),Z3335⟩,⟨Z600,Z1455,Z2633,Z3639⟩,⟨(R Z938 u17 17),(R u98 Z1840 98),(R Z2778 u50 50),Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1158,(R u34 Z2128 34),(R Z3015 u114 114)⟩,⟨(R u1 Z423 1),(R Z1282 u81 81),Z2317,Z3462⟩,⟨Z643,Z1504,Z2665,Z3733⟩,⟨(R Z967 u81 81),(R (R Z1900 u97 97) u103 103),(R u127 Z2834 127),Z3912⟩⟩,⟨⟨⟨Z249,Z4160,Z249,Z249⟩,Z1189,(R (R Z2191 u47 47) u59 59),Z3194⟩,⟨(R Z510 u66 66),(R (R Z1337 u92 92) u94 94),Z2365,Z3524⟩,⟨(R u80 Z710 80),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z2696 u114 114),Z3793⟩,⟨Z1023,(R u98 Z1942 98),Z2888,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3952 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,Z1955,Z2898⟩,⟨⟨Z287,Z4167,Z287,Z287⟩,Z1199,Z2198,(R Z3201 u61 61)⟩,⟨(R u15 Z519 15),Z1355,(R Z2378 u112 112),Z3542⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1739 98),Z2719,Z3805⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1070 u81 81),(R (R Z2061 u103 103) u112 112),Z2947⟩,⟨(R u39 Z316 39),Z1226,Z2227,(R u63 Z3273 63)⟩,⟨Z558,Z1401,(R (R Z2615 u55 55) u59 59),Z3613⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R Z2750 u125 125),Z3841⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,(R Z1126 u94 94),Z2096,(R Z2991 u50 50)⟩,⟨(R Z379 u16 16),(R Z1259 u17 17),(R (R Z2299 u47 47) u61 61),Z3357⟩,⟨(R u15 Z620 15),(R (R Z1473 u31 31) u61 61),Z2643,Z3684⟩,⟨Z950,(R u39 Z1855 39),Z2787,Z3882⟩⟩,⟨⟨⟨Z218,(R (R Z4135 u48 48) u112 112),Z218,Z218⟩,(R Z1176 u95 95),(R u98 Z2151 98),(R Z3093 u59 59)⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R Z2328 u125 125),Z3488⟩,⟨Z654,Z1510,Z2679,Z3745⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R u127 Z2850 127),Z3917⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R Z1046 u17 17),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2909 u128 128)⟩,⟨(R Z294 u66 66),Z1211,Z2205,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z528,(R (R Z1366 u31 31) u59 59),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3560⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1752 39),(R (R Z2726 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2067,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1231,Z2252,Z3321⟩,⟨Z565,Z1407,Z2621,Z3617⟩,⟨Z922,(R u98 Z1826 98),Z2755,Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4078,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1135,Z2109,Z2997⟩,⟨(R u80 Z396 80),Z1265,Z2304,Z3397⟩,⟨(R u15 Z630 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2647,Z3703⟩,⟨Z960,Z1872,Z2794,Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4139 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1181 u95 95),(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R u18 Z1302 18),Z2339,Z3495⟩,⟨(R Z666 u79 79),Z1516,Z2683,Z3765⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R Z2880 u55 55),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R u39 Z2014 39),Z2921⟩,⟨Z300,Z1215,(R Z2217 u123 123),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z532,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3577⟩,⟨(R u80 Z820 80),Z1780,Z2732,Z3826⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,(R u18 Z1089 18),Z2077,Z2965⟩,⟨(R (R Z348 u79 79) u103 103),Z1241,Z2259,Z3327⟩,⟨(R Z590 u16 16),Z1447,Z2627,Z3632⟩,⟨Z935,(R u98 Z1836 98),Z2767,Z3866⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4123,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3007⟩,⟨(R u1 Z417 1),Z1274,Z2311,Z3445⟩,⟨(R u15 Z634 15),Z1501,Z2655,Z3721⟩,⟨(R Z964 u81 81),Z1888,(R Z2802 u114 114),Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4156,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1186,Z2174,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z486,Z1311,Z2362,Z3505⟩,⟨(R u80 Z698 80),(R (R Z1629 u16 16) u31 31),Z2693,Z3787⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R Z2884 u55 55),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4035,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1222,(R Z2221 u123 123),(R u63 Z3266 63)⟩,⟨Z546,Z1395,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3591⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R (R Z1794 u97 97) u103 103),Z2739,Z3835⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,(R u82 Z1109 82),(R Z2088 u33 33),Z2972⟩,⟨Z353,Z1248,(R Z2271 u112 112),Z3337⟩,⟨(R u80 Z604 80),Z1464,Z2636,Z3641⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),(R Z2779 u50 50),Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1159,(R u34 Z2131 34),(R Z3016 u114 114)⟩,⟨(R u1 Z424 1),(R Z1283 u81 81),(R Z2323 u125 125),Z3463⟩,⟨Z650,Z1506,(R Z2670 u50 50),Z3735⟩,⟨Z970,(R (R Z1901 u97 97) u103 103),(R u127 Z2837 127),Z3913⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,Z1190,(R (R Z2193 u47 47) u59 59),Z3197⟩,⟨Z512,Z1341,Z2374,Z3536⟩,⟨(R u80 Z712 80),(R u34 Z1723 34),(R Z2697 u114 114),Z3794⟩,⟨Z1025,(R u98 Z1943 98),Z2889,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u39 Z1965 39),(R Z2906 u128 128)⟩,⟨Z288,Z1200,Z2200,Z3220⟩,⟨Z522,(R Z1362 u31 31),(R Z2379 u112 112),Z3543⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2721 u55 55) u61 61),Z3806⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1072 u81 81),(R (R Z2062 u103 103) u112 112),Z2948⟩,⟨(R u15 Z317 15),Z1227,Z2231,Z3317⟩,⟨(R Z559 u79 79),Z1403,(R (R Z2616 u55 55) u59 59),Z3614⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R Z2751 u125 125),Z3847⟩⟩,⟨⟨⟨Z185,Z4075,Z185,Z185⟩,Z1129,Z2102,Z2992⟩,⟨(R u80 Z381 80),(R Z1260 u17 17),(R (R Z2300 u47 47) u61 61),Z3366⟩,⟨(R u15 Z621 15),Z1490,(R Z2644 u123 123),Z3686⟩,⟨Z951,(R u39 Z1866 39),Z2788,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4136 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1177 u95 95),(R u98 Z2154 98),(R Z3094 u59 59)⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),Z2329,Z3489⟩,⟨Z663,Z1512,Z2680,Z3749⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),(R Z2855 u103 103),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3959,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1048 u17 17),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2910 u128 128)⟩,⟨(R Z295 u66 66),Z1212,Z2207,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z529 15),(R (R Z1367 u31 31) u59 59),Z2488,Z3564⟩,⟨(R u80 Z814 80),(R u39 Z1763 39),Z2727,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2070,(R (R Z2961 u123 123) u125 125)⟩,⟨Z329,Z1235,Z2253,Z3323⟩,⟨Z575,Z1411,Z2623,Z3618⟩,⟨Z924,(R u98 Z1827 98),Z2757,Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4115 u48 48) u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1150 u31 31),(R Z2112 u97 97),Z2998⟩,⟨(R u80 Z397 80),Z1267,Z2306,Z3417⟩,⟨(R u15 Z631 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2652,Z3704⟩,⟨Z961,(R Z1877 u33 33),Z2795,Z3900⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4140 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u98 Z2161 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2348,Z3496⟩,⟨(R Z670 u79 79),Z1606,Z2690,Z3773⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R Z2881 u55 55),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4025 u48 48) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,(R u39 Z2017 39),Z2922⟩,⟨(R u15 Z305 15),Z1216,Z2218,(R u127 Z3260 127)⟩,⟨Z536,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3578⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1781,Z2733,Z3829⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4060,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1094 18),Z2080,Z2966⟩,⟨(R (R Z350 u79 79) u103 103),Z1242,Z2265,Z3328⟩,⟨(R u80 Z592 80),Z1452,Z2630,Z3633⟩,⟨Z936,(R u98 Z1837 98),Z2768,Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4124 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3010⟩,⟨(R u1 Z420 1),Z1277,Z2313,Z3452⟩,⟨Z637,Z1502,Z2656,Z3722⟩,⟨(R Z965 u81 81),Z1898,(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4157,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1187,Z2179,Z3177⟩,⟨Z498,(R u82 Z1322 82),Z2363,Z3517⟩,⟨(R u80 Z701 80),(R (R Z1630 u16 16) u31 31),(R Z2694 u114 114),Z3789⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z2885,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1064,Z2056,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u39 Z310 39),Z1223,(R Z2222 u123 123),(R u63 Z3268 63)⟩,⟨Z547,Z1398,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3594⟩,⟨(R u18 Z894 18),(R (R Z1795 u97 97) u103 103),Z2742,Z3837⟩⟩,⟨⟨⟨Z175,Z4069,Z175,Z175⟩,(R u82 Z1114 82),(R Z2089 u33 33),Z2981⟩,⟨(R Z374 u16 16),Z1251,(R Z2275 u112 112),Z3339⟩,⟨(R Z615 u92 92),(R (R Z1469 u31 31) u61 61),Z2639,Z3665⟩,⟨(R Z941 u17 17),Z1850,Z2781,Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1162,(R u34 Z2134 34),(R Z3017 u114 114)⟩,⟨(R u1 Z426 1),(R Z1285 u81 81),(R Z2325 u125 125),Z3464⟩,⟨Z651,Z1507,(R Z2671 u50 50),Z3738⟩,⟨(R u18 Z971 18),(R (R Z1904 u97 97) u103 103),(R u127 Z2841 127),Z3914⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4162,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1191,(R (R Z2195 u47 47) u59 59),(R Z3198 u61 61)⟩,⟨(R u15 Z513 15),Z1343,Z2375,Z3538⟩,⟨(R Z722 u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2699 u114 114),Z3799⟩,⟨Z1027,(R u98 Z1944 98),Z2892,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
