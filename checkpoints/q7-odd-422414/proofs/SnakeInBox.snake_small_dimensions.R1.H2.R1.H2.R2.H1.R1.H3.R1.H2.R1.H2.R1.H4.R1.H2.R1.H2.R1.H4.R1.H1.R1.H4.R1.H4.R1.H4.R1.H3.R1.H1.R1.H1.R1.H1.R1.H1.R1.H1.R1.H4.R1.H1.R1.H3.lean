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
private def s2570574 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138548935098396) (lf 141838208024582) (lf 141838208024582)) (lf 7315267629) (lf 183623811153934) (lf 1666395090623021106)) (node (node (lf 3154239495) (lf 138555109113976) (lf 3154239495) (lf 3154239495)) (lf 63225878470707) (lf 122610110881943) (lf 8658067577)) (node (lf 10330573028832560988168) (lf 66524279021593) (lf 1859683) (lf 3440955)) (node (lf 56628540153895) (lf 1745097) (lf 1071986469458690250) (lf 3342701))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 1360112928808026126) (lf 50033618231379) (lf 68727597867061)) (node (lf 3422773267) (lf 1089971177462849682) (lf 66526426882073) (lf 3482023)) (node (lf 32437539397643) (lf 136901614182553) (lf 128108608643239) (lf 3342661)) (node (lf 127005875298439) (lf 1646665) (lf 139104127639757) (lf 3375481))) (node (node (node (lf 900803498022609030) (lf 133053792796736) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446959) (lf 133605092909203) (lf 2039929)) (node (lf 117108525703317) (lf 31339772796951) (lf 1558296054712582170) (lf 3178789)) (node (lf 981870491076804746) (lf 102816283967642) (lf 66527500755017) (lf 3473751)) (node (lf 12416589993) (lf 1663051) (lf 16040911023) (lf 100065222246416))) (node (node (node (lf 7453250302387237781643) (lf 1884262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607919) (lf 16443449557) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 100617260679318) (lf 68725718491165) (lf 3522863)) (node (lf 12953297041) (lf 16979959965) (lf 1080992019110232232) (lf 3408231)) (node (lf 10994736881380184383498) (lf 6241755211) (lf 132507191877809) (lf 1245208)))) (node (node (node (node (lf 9799024774) (lf 131953073193006) (lf 9799024774) (lf 9799024774)) (lf 15906218155) (lf 7583965261) (lf 133605898215603)) (node (lf 79174434898054) (lf 11289920813158069854226) (lf 118211661586583) (lf 8658034753)) (node (lf 119307280507017) (lf 106115288719529) (lf 133606435250403) (lf 3350935)) (node (lf 56628540137479) (lf 5839069255) (lf 1071985919098699946) (lf 3482023))) (node (node (node (lf 13356032135) (lf 1523770) (lf 13356032135) (lf 13356032135)) (lf 131403384971431) (lf 63228026216531) (lf 13724936103172250435636)) (node (lf 10403111059) (lf 7852171315) (lf 119311441764505) (lf 3211529)) (node (lf 3959644171) (lf 9150449853405433495704) (lf 131407143526567) (lf 3408207)) (node (lf 1035927981128999046) (lf 99135754527527676485877768) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 2885804043) (lf 1753174) (lf 2885804043) (lf 2885804043)) (lf 35737416572945) (lf 1089988771796639890) (lf 70926621024345)) (node (lf 1677910023) (lf 1396146674501828646) (lf 122610245066955) (lf 3309861)) (node (lf 1286293) (lf 16980123835) (lf 13282160193960348811304) (lf 3391835)) (node (lf 15637749897) (lf 6107521035) (lf 62129722695729) (lf 1179664))) (node (node (node (lf 774704907479523466) (lf 2031736) (lf 774704907479523466) (lf 774704907479523466)) (lf 106114751733905) (lf 9003002018649834406036) (lf 14020102025498824900700)) (node (lf 118209782161559) (lf 66524279136309) (lf 139103053766861) (lf 3277107)) (node (lf 12886179984) (lf 1135012671294636188) (lf 59930565173291) (lf 3539303)) (node (lf 129205167038635) (lf 7315628109) (lf 1085498367919587536) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 105565330604086) (lf 4764852231) (lf 4764852231)) (lf 1941677) (lf 62127843385361) (lf 1099011914909499570)) (node (lf 9731956873) (lf 133602945179827) (lf 972895731106496662) (lf 3195139)) (node (lf 14564139161) (lf 136901614297257) (lf 1892455) (lf 3473729)) (node (lf 96218610196615) (lf 6912794631) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 9740205152083120300038) (lf 133053390143546) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1071953480082833550) (lf 12470404365078758055954) (lf 139104664576213)) (node (lf 14161240211) (lf 1482931) (lf 136903762026649) (lf 3490073)) (node (lf 102814874558611) (lf 172627285393450) (lf 8781695141208057757862) (lf 3539279)) (node (lf 7046766631) (lf 13490512009) (lf 1080994218401956012) (lf 3539325))) (node (node (node (lf 5033517067) (lf 133055269191766) (lf 5033517067) (lf 5033517067)) (lf 91882494649641645356941328) (lf 6241820755) (lf 13872528070710125068344)) (node (lf 3691175955) (lf 101717107957927) (lf 999920078253867162) (lf 3162411)) (node (lf 157231907782670) (lf 16980074669) (lf 132506789404841) (lf 3539291)) (node (lf 58827026571307) (lf 120410282221707) (lf 13577380161132188991536) (lf 133050571571216))) (node (node (node (lf 3154255887) (lf 136354877866086) (lf 3154255887) (lf 3154255887)) (lf 8855301943827363070096) (lf 47834326425623) (lf 139104664527069)) (node (lf 963853893275631750) (lf 66524279136297) (lf 139103053652125) (lf 3359031)) (node (lf 160532187676712) (lf 175930450911280) (lf 1630362445917274154) (lf 3342697)) (node (lf 129204361715851) (lf 14832771277) (lf 1085497268139327664) (lf 102265050841116)))) (node (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 26941189316623) (lf 114912656949392) (lf 66528306159701)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 66526426882133) (lf 3293443)) (node (lf 1946378251) (lf 136901614280857) (lf 1612345848116068390) (lf 3178821)) (node (lf 127004935774343) (lf 127008023044231) (lf 13429788193594314162220) (lf 3277173))) (node (node (node (lf 92919001391241) (lf 1572928) (lf 92919001391241) (lf 92919001391241)) (lf 26941189365777) (lf 133605092925651) (lf 136905641074869)) (node (lf 46732801122323) (lf 16443187381) (lf 1794139) (lf 3440927)) (node (lf 120409073885339) (lf 12550824107) (lf 1908841) (lf 3342675)) (node (lf 11879653543) (lf 15638143177) (lf 16175194343) (lf 3441023))) (node (node (node (lf 13624270987) (lf 128657491050586) (lf 13624270987) (lf 13624270987)) (lf 106114751783081) (lf 14564368595) (lf 136905641107641)) (node (lf 5838659591) (lf 828762948696850582) (lf 1810525) (lf 3408175)) (node (lf 19193315342) (lf 12953428125) (lf 136905372803241) (lf 3514795)) (node (lf 58827026554891) (lf 128656552321162) (lf 132507192107241) (lf 102264782405656))) (node (node (node (lf 122891) (lf 138554169589866) (lf 122891) (lf 122891)) (lf 32439150206995) (lf 1540278906820018198) (lf 139104597410012)) (node (lf 48932092846103) (lf 66524279119897) (lf 1135028616763637916) (lf 3506487)) (node (lf 12081004712) (lf 12953526449) (lf 130307900334251) (lf 3506539)) (node (lf 1053944578930204810) (lf 8707854109071898132620) (lf 63228563054643) (lf 126454307012636))))) (node (node (node (node (node (lf 1138823) (lf 119858445107246) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 183623811121166) (lf 134706483716307)) (node (lf 385039) (lf 63225610002451) (lf 119311441649815) (lf 8658067569)) (node (lf 10268893321) (lf 106115288719541) (lf 63229100089443) (lf 3473723)) (node (lf 30239724199943) (lf 1745101) (lf 1071986469458690218) (lf 3285391))) (node (node (node (lf 13355835527) (lf 105565599039546) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 63227757764691) (lf 66528305913909)) (node (lf 5570256915) (lf 1089973376486105234) (lf 66526426865689) (lf 3514795)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 131407277777095) (lf 3375433)) (node (lf 819750800968704134) (lf 5973286983) (lf 139104127639725) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 136352327729216) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 133605361344659) (lf 70926621122665)) (node (lf 954862087519248530) (lf 31339772698647) (lf 1558295504352788506) (lf 3195173)) (node (lf 981886983818403986) (lf 12953542837) (lf 66527500754985) (lf 3490135)) (node (lf 11879653513) (lf 6107537483) (lf 1080995317913796782) (lf 102264245534736))) (node (node (node (lf 86321394720907) (lf 1917034) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849681) (lf 16443482325) (lf 136904768684216)) (node (lf 118207768879251) (lf 1515577) (lf 12839352759550854397980) (lf 3178801)) (node (lf 12953264273) (lf 864793395117523100) (lf 1117020816129196200) (lf 3424615)) (node (lf 102816082665643) (lf 7315497035) (lf 132507057856721) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 136351119769646) (lf 1105927) (lf 1105927)) (lf 1450157) (lf 7583965257) (lf 134156727894226)) (node (lf 95667109314694) (lf 11289920815357093109778) (lf 122609976533143) (lf 8657969217)) (node (lf 12416393365) (lf 106115288719513) (lf 15705358563) (lf 3375425)) (node (lf 10846928735012546469894) (lf 6912811079) (lf 1941613) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 126456320278586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 50033618214931) (lf 139104933028083)) (node (lf 12013723795) (lf 7852204085) (lf 136903762043081) (lf 3277077)) (node (lf 6107127819) (lf 9150449853405299277976) (lf 127008828350631) (lf 3440975)) (node (lf 1035927981531652230) (lf 14027399367) (lf 132507057627309) (lf 3375485))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 62126769446953) (lf 1089990970819895442) (lf 70926621024313)) (node (lf 3691192343) (lf 1396146674501828630) (lf 122610245066907) (lf 3326245)) (node (lf 1286285) (lf 12550840477) (lf 13282196226605859799080) (lf 3440987)) (node (lf 8560118009301034123400) (lf 7181262859) (lf 70926084186161) (lf 126453501706256))) (node (node (node (lf 918828892453707914) (lf 2064508) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607913) (lf 1761367) (lf 1711438235534524524)) (node (lf 118209782145171) (lf 35737953558569) (lf 121510733389981) (lf 3309875)) (node (lf 12886147216) (lf 1581121) (lf 58830516477995) (lf 3178857)) (node (lf 129204227498123) (lf 14027432139) (lf 1085498367919587504) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 132505178579089) (lf 133605831098546)) (node (lf 14026940559) (lf 133603213615283) (lf 999917878962077846) (lf 3227907)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 57731273482279) (lf 3506497)) (node (lf 127005338443943) (lf 127008023060679) (lf 68727060930637) (lf 3473779))) (node (node (node (lf 84122371432583) (lf 136351925076026) (lf 84122371432583) (lf 84122371432583)) (lf 1071952929991475342) (lf 12470512451469814947858) (lf 139104664576181)) (node (lf 14161436819) (lf 12148170901) (lf 136903761928345) (lf 3375389)) (node (lf 120407060603027) (lf 172627285393434) (lf 1044962122311188646) (lf 3162451)) (node (lf 3825606697) (lf 14564335817) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 9597722763) (lf 138552827412566) (lf 9597722763) (lf 9597722763)) (lf 106114751783085) (lf 7852433491) (lf 13872528070709319761976)) (node (lf 5838659603) (lf 101717107957911) (lf 999920078253801626) (lf 3244331)) (node (lf 157231907782670) (lf 16980074653) (lf 136904835915977) (lf 3244381)) (node (lf 58827831877675) (lf 129206375243915) (lf 13577312604388730732592) (lf 136349106503696))) (node (node (node (lf 139279) (lf 138553901154406) (lf 139279) (lf 139279)) (lf 1466419) (lf 1540279456911474758) (lf 16980549869)) (node (lf 963870386017198226) (lf 66524279136281) (lf 1135028616763703500) (lf 3408183)) (node (lf 1417385) (lf 1441222253865271344) (lf 1630361895557480490) (lf 3391851)) (node (lf 129205167022219) (lf 15906513101) (lf 1990771) (lf 105563585773596)))) (node (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417126) (lf 131955422757008) (lf 66528306159669)) (node (lf 1812127763) (lf 133603213598867) (lf 48934106603545) (lf 3326211)) (node (lf 3959660571) (lf 106115288604825) (lf 1612345298024710182) (lf 3195205)) (node (lf 100617059360903) (lf 117661167575174) (lf 139104396091627) (lf 3309941))) (node (node (node (lf 110512261177481) (lf 126456722931776) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 133605361361107) (lf 1117027414004367540)) (node (lf 29139004497941) (lf 2007221) (lf 50033349713947) (lf 3473695)) (node (lf 120409073868947) (lf 12550824091) (lf 66528037642343) (lf 3359063)) (node (lf 12416524455) (lf 14564270217) (lf 16175194287) (lf 3473791))) (node (node (node (lf 11476885643) (lf 131956025983066) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 14832804051) (lf 136905574121688)) (node (lf 5838921751) (lf 101167352135846) (lf 68725718605909) (lf 3440943)) (node (lf 157231907782670) (lf 16980123821) (lf 132506789159081) (lf 3162467)) (node (lf 58827831861259) (lf 128657491845258) (lf 132507192107217) (lf 105563317338136))) (node (node (node (lf 3154239499) (lf 133057014022256) (lf 3154239499) (lf 3154239499)) (lf 63225878454323) (lf 122610110882003) (lf 3129472)) (node (lf 31337759285257) (lf 35737953443865) (lf 1135028616360984732) (lf 3522871)) (node (lf 1368103) (lf 696397) (lf 131407411962059) (lf 3539307)) (node (lf 1417261) (lf 5436399631) (lf 1666395641519816786) (lf 128653330300956))))) (node (node (node (node (node (lf 1204359) (lf 1425454) (lf 1204359) (lf 1204359)) (lf 1417387) (lf 183623408467982) (lf 134706483716275)) (node (lf 96216999387275) (lf 63225878437907) (lf 122609976631495) (lf 8658067521)) (node (lf 12416393367) (lf 101717107974297) (lf 194621209362531) (lf 3506491)) (node (lf 56628540203047) (lf 14228750536) (lf 1071986469458493610) (lf 3375473))) (node (node (node (lf 11208417415) (lf 117660227125306) (lf 11208417415) (lf 11208417415)) (lf 97318524477583) (lf 63228026200147) (lf 13724918087124272185396)) (node (lf 5570453523) (lf 1482805) (lf 66526426767385) (lf 3547567)) (node (lf 3959644179) (lf 9150449853405433594024) (lf 128108608413863) (lf 3244363)) (node (lf 1035927981531660455) (lf 7047028807) (lf 130307900154029) (lf 3449251))) (node (node (node (lf 1138699) (lf 138551351017536) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 1089990970954121427) (lf 70926621122649)) (node (lf 1237015) (lf 30239992635415) (lf 122610379350227) (lf 3227941)) (node (lf 981886983818403978) (lf 12953542829) (lf 66528037642313) (lf 3539287)) (node (lf 15637815465) (lf 7181279307) (lf 1974385) (lf 105562780467216))) (node (node (node (lf 95117487743115) (lf 1966192) (lf 95117487743115) (lf 95117487743115)) (lf 132504104607917) (lf 14832803989) (lf 1121530463204868280)) (node (lf 100615582834823) (lf 35737953558581) (lf 139103053766869) (lf 3244337)) (node (lf 10470228112) (lf 1135012671697354924) (lf 1117024664621220008) (lf 3457383)) (node (lf 96218878664843) (lf 6241787981) (lf 132507057660081) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 138550143057966) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 5436416017) (lf 134156727894194)) (node (lf 1187857) (lf 102816619602099) (lf 999917878962176198) (lf 3162371)) (node (lf 14563877013) (lf 136902151184567) (lf 16242229475) (lf 3408193)) (node (lf 10847144912192706764806) (lf 6912925767) (lf 68727060930667) (lf 3359091))) (node (node (node (lf 13745036271623) (lf 128655343566906) (lf 13745036271623) (lf 13745036271623)) (lf 1071953480082866342) (lf 63227757748243) (lf 136905641320661)) (node (lf 14161207443) (lf 11363716797751741530132) (lf 119311441666201) (lf 3211543)) (node (lf 6107389979) (lf 1531963) (lf 1071984270166999238) (lf 3457359)) (node (lf 1384489) (lf 14564270279) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 2885902347) (lf 128657222615126) (lf 2885902347) (lf 2885902347)) (lf 62125695639569) (lf 1744981) (lf 13872528070710125199448)) (node (lf 5838675991) (lf 1396146674501730326) (lf 122610245001371) (lf 3162407)) (node (lf 1810589) (lf 16980074677) (lf 136905372803303) (lf 3473755)) (node (lf 1400875) (lf 12175328519691929477130) (lf 70926084153393) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 128658296356966) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 48934106587159) (lf 1711438235534524508)) (node (lf 118209782145159) (lf 35737953558553) (lf 139103053766813) (lf 3326259)) (node (lf 105563586494608) (lf 175926222979120) (lf 1630362445917470794) (lf 3211625)) (node (lf 102816082649227) (lf 14832738507) (lf 1085498367919390896) (lf 95667980976156)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 132505178546321) (lf 2007157)) (node (lf 97316510998665) (lf 102816619585683) (lf 999917328870719638) (lf 3260675)) (node (lf 1269787) (lf 106115288703129) (lf 1612345848116297798) (lf 3522881)) (node (lf 100616656707719) (lf 118210990497927) (lf 68727060930605) (lf 3506547))) (node (node (node (lf 92919001325703) (lf 138550948364346) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 12470512453668838203410) (lf 139104933028053)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 977398781112287384) (lf 3359007)) (node (lf 102814874558603) (lf 172627285327898) (lf 1071984270166769830) (lf 3277139)) (node (lf 7046832169) (lf 15638077641) (lf 1135039063399170220) (lf 3383707))) (node (node (node (lf 10403045515) (lf 1785946) (lf 10403045515) (lf 10403045515)) (lf 97318524526737) (lf 6241853525) (lf 136905641238745)) (node (lf 47832446984211) (lf 101717107859607) (lf 990912328639266970) (lf 3309867)) (node (lf 19193348118) (lf 12953493661) (lf 136904835915945) (lf 3342685)) (node (lf 32438747488267) (lf 129207314768011) (lf 13577380161132188794928) (lf 138548129792016))) (node (node (node (lf 3154255887) (lf 131957099724906) (lf 3154255887) (lf 3154255887)) (lf 32439284441139) (lf 1540279456911474710) (lf 16980549853)) (node (lf 963870385950048390) (lf 35737953542169) (lf 995415378645057692) (lf 3424567)) (node (lf 1482921) (lf 1581241) (lf 131407546245323) (lf 3441003)) (node (lf 837765199746654346) (lf 15906611405) (lf 64329148555315) (lf 119857237147676)))) (node (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417102) (lf 131955422724240) (lf 68727329415221)) (node (lf 3422740499) (lf 837769598330101906) (lf 66526426882121) (lf 3350935)) (node (lf 6107144219) (lf 136902151184553) (lf 131407277777123) (lf 3227973)) (node (lf 127005875364007) (lf 126457260597382) (lf 132507057873101) (lf 3342709))) (node (node (node (lf 110512261243017) (lf 128655746220096) (lf 110512261243017) (lf 110512261243017)) (lf 26941189333009) (lf 133605361377491) (lf 1135041812513849524)) (node (lf 46731190542357) (lf 1499191) (lf 1558296054712647754) (lf 3490079)) (node (lf 120409073868939) (lf 12550758555) (lf 62129454243913) (lf 3408215)) (node (lf 11342766217) (lf 15638012041) (lf 16040943847) (lf 3506559))) (node (node (node (lf 13624369291) (lf 136354072559706) (lf 13624369291) (lf 13624369291)) (lf 132503030849705) (lf 16443416787) (lf 136905574121656)) (node (lf 47832446984199) (lf 101167352135830) (lf 68725718605853) (lf 3457327)) (node (lf 10537345169) (lf 16980123805) (lf 136904835670185) (lf 3309923)) (node (lf 10994520702001000833034) (lf 1679437) (lf 132507192074449) (lf 117657945423896))) (node (node (node (lf 3154239495) (lf 136355548954736) (lf 3154239495) (lf 3154239495)) (lf 63225475784723) (lf 119311441748119) (lf 1958111)) (node (lf 10330573011789929414664) (lf 66524816023593) (lf 14967070935) (lf 3359035)) (node (lf 30239724216359) (lf 178126521466952) (lf 131407411962027) (lf 3178861)) (node (lf 3288703019) (lf 5033746447) (lf 1666395641519816754) (lf 131951865233436))))) (node (node (node (node (node (lf 1204363) (lf 126455514972206) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 1712209) (lf 134706483585203)) (node (lf 96216999387271) (lf 11289668611578937106450) (lf 122609976631447) (lf 8658034801)) (node (lf 14563877015) (lf 136901614297269) (lf 194621209395299) (lf 3522875)) (node (lf 56628003266567) (lf 1630279) (lf 1062978719843958954) (lf 3457393))) (node (node (node (lf 13355901063) (lf 119859250413626) (lf 13355901063) (lf 13355901063)) (lf 96218744414351) (lf 63227623530515) (lf 13724936101522781667380)) (node (lf 12013707411) (lf 3825639475) (lf 136903762043093) (lf 3383707)) (node (lf 6107127827) (lf 9150449853405433594008) (lf 131407143526599) (lf 3359055)) (node (lf 1035923583082487942) (lf 7047159881) (lf 139104396091597) (lf 3187075))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 62125695672337) (lf 981902380739747986) (lf 70926621122617)) (node (lf 30238247673875) (lf 11437233557518980268054) (lf 121510733439179) (lf 3260709)) (node (lf 1279072873654468628) (lf 12953542813) (lf 66528037642281) (lf 3359067)) (node (lf 15637881001) (lf 7181393995) (lf 70926084186217) (lf 119856431841296))) (node (node (node (lf 112711552868493) (lf 1982578) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 16443416725) (lf 2072701)) (node (lf 118207768879239) (lf 31339772813337) (lf 121510733455517) (lf 3162419)) (node (lf 12886179992) (lf 1135009372759752860) (lf 1925227) (lf 3506535)) (node (lf 129204361732267) (lf 7315529805) (lf 132506789224625) (lf 131951596797976)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 1417357) (lf 7583965201) (lf 134156727763122)) (node (lf 44533509398543) (lf 100617462112403) (lf 999917878962176150) (lf 3187075)) (node (lf 14563877001) (lf 101717107875993) (lf 16242262243) (lf 3440961)) (node (lf 100617059377319) (lf 5839052807) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 131953878499386) (lf 40133852274697) (lf 40133852274697)) (lf 1071953480082866318) (lf 63228026183699) (lf 136905641320629)) (node (lf 12013756563) (lf 12416622771) (lf 136903762043033) (lf 3424537)) (node (lf 50031738707987) (lf 32439015923739) (lf 1071984270166999206) (lf 3490127)) (node (lf 3825541159) (lf 15638012103) (lf 1135039063399415980) (lf 3416479))) (node (node (node (lf 5033385995) (lf 131955757547606) (lf 5033385995) (lf 5033385995)) (lf 62126769446929) (lf 5973385299) (lf 13872528070710125199416)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 999920078253867210) (lf 3211559)) (node (lf 1812127759) (lf 12550774941) (lf 132506789404873) (lf 3490139)) (node (lf 32438747504683) (lf 129207314784459) (lf 13577380161132188991568) (lf 131951059927056))) (node (node (node (lf 25839664226315) (lf 131956831289446) (lf 25839664226315) (lf 25839664226315)) (lf 132504104607889) (lf 48934106488855) (lf 1711438235534458972)) (node (lf 819738705199775878) (lf 66524816023607) (lf 139103053717661) (lf 3391797)) (node (lf 434221) (lf 175930450911288) (lf 1630362445917470762) (lf 3309929)) (node (lf 129205167055019) (lf 15906480331) (lf 1085498367650955440) (lf 100066027552796)))) (node (node (node (node (lf 4765048839) (lf 1490998) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 131955422757064) (lf 68727597867123)) (node (lf 114910844559501) (lf 133603213631667) (lf 1777753) (lf 3285391)) (node (lf 1946378259) (lf 136902151184565) (lf 1612345848116297766) (lf 3547567)) (node (lf 127005875314855) (lf 127007083520135) (lf 13429734148749316948012) (lf 3539315))) (node (node (node (lf 110511187370119) (lf 119859653066816) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622125) (lf 120410953392339) (lf 139104933028021)) (node (lf 15944596496403) (lf 1515701) (lf 1117012018828214424) (lf 3408159)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 1071983720075411622) (lf 3293523)) (node (lf 7046897705) (lf 14027399305) (lf 16175194347) (lf 3408255))) (node (node (node (lf 11476787339) (lf 126458467762266) (lf 11476787339) (lf 11476787339)) (lf 132503030849709) (lf 7852499029) (lf 136905641238713)) (node (lf 3691175943) (lf 100617327796375) (lf 999919527894007962) (lf 3359023)) (node (lf 19193348110) (lf 16980123829) (lf 136905372803273) (lf 3318163)) (node (lf 58827831894059) (lf 119860459298954) (lf 13577380161131920359472) (lf 100065759117336))) (node (node (node (lf 3154239499) (lf 136355146301546) (lf 3154239499) (lf 3154239499)) (lf 63225610018867) (lf 1540279456911376406) (lf 16980484317)) (node (lf 1253401) (lf 66524816023605) (lf 1135028616763703452) (lf 3473719)) (node (lf 1482925) (lf 1581233) (lf 130307900334283) (lf 3457387)) (node (lf 1053937981860438154) (lf 14832738445) (lf 64329148424243) (lf 1277980)))) (node (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 1360113478899384334) (lf 1728595) (lf 68727597867093)) (node (lf 5570224147) (lf 1089973376620331187) (lf 48934106505241) (lf 3449251)) (node (lf 32437539397651) (lf 136902151184537) (lf 128108608643271) (lf 3293509)) (node (lf 127005338427527) (lf 126458200121478) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 756688309946753158) (lf 131954281152576) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416622097) (lf 120410953375891) (lf 1135043461982617780)) (node (lf 10182981059645553156114) (lf 31339772796967) (lf 1558296054712647706) (lf 3522847)) (node (lf 837755303000948874) (lf 102816351084699) (lf 62129454243881) (lf 3424599)) (node (lf 15637749927) (lf 8560262142083443769480) (lf 16040943791) (lf 3539327))) (node (node (node (lf 13624500363) (lf 138553095848026) (lf 13624500363) (lf 13624500363)) (lf 106114751783057) (lf 14832836821) (lf 136905573990584)) (node (lf 84023517546404981246148614) (lf 101167352037526) (lf 68725718556701) (lf 3506479)) (node (lf 12953297049) (lf 16980025501) (lf 1117024664621465768) (lf 3342691)) (node (lf 10994736874783114616842) (lf 5436448843) (lf 132507192074417) (lf 119856968712216))) (node (node (node (lf 122887) (lf 138554572243056) (lf 122887) (lf 122887)) (lf 32439284424723) (lf 122610110881991) (lf 1949918)) (node (lf 10330573028832560988180) (lf 66524816023577) (lf 14967062742) (lf 3391803)) (node (lf 56628003282983) (lf 1679561) (lf 129207851638955) (lf 3244397)) (node (lf 7315234859) (lf 183623811153990) (lf 1666395641519685682) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2012441c43d0919 0xe12442c7c90486 0x1ed435a48878766 0x554444c70b0d6b) (w 0x22363d286da9117 0x14ec434488f8ec6 0x1ed4385489190c2 0x225644483709127)) (q (w 0x1c5244bc12d02a9 0x1a8c38947158d4a 0x1e8a44cc6bd06e6 0x226e38787a38f4a) (w 0x14b244ec12d1051 0x12b41c2489f8a12 0x22863da86d6895b 0x19ea451c53b0c99))) (q (q (w 0x229e35188a58f7a 0x22ae0ac88a98d7a 0x22b635387b30cf5 0x1ed437e48af8f42) (w 0x1c7c3ab86c89163 0x1942459c37d02e2 0x1a843b248b5915e 0xb7245cc51b116f)) (q (w 0x22f617088bb8376 0x193a45fc8af1145 0x224c36b48c18f42 0x224e457864e8daf) (w 0x1592461c2e305b9 0x10f426748c5837e 0x23261f58886918f 0x1ecc465c7b50f09)))) (q (q (q (w 0xe123d9c67b0bae 0x1a9435f48cd87f2 0x4b4467c1570d7f 0x8ca468c67b0f7e) (w 0x61410d48d383de 0x3940cd82de91ab 0x2366450878491af 0x1aea46dc24106e5)) (q (w 0xb7246ec6dd0f12 0x5ec17048df818a 0x39c24948e18a36 0x2396096815691c7) (w 0x22473c1d70439 0x1e9c37348e98536 0x5c414486c10dcf 0x23b617782c891d7))) (q (q (w 0x124a477c2b90c7d 0xe72478c3ab0766 0x95c2f548f38756 0x8bc02c858491eb) (w 0x79c12b859f11ef 0x23ee46e815691f3 0xa7247ec0cb02b1 0x57c41c48ff855e)) (q (w 0x240e2cd85e89203 0x241635086dd043d 0x1c72483c1590d76 0x138c1be87530f3e) (w 0x242625786628ea7 0x19fa485c62b0c1d 0x22240ac490d8b6e 0x155c32d490f86e2))))) (q (q (q (q (w 0x244e35387aa9223 0x1eec48ac7890e59 0xb3a48bc67b0806 0x1d643974919865e) (w 0x1bd248dc6df0e5f 0x1ebc386469f8d3e 0x4dc004491d8f5a 0x1ed43a341338266)) (q (w 0x24863518704923f 0x1adc491c7af0dfd 0x2486490874e924b 0x249e414835310d5) (w 0x22494c68510d5 0x1eaa495c131026a 0x1ee433d492d923e 0x12b625484ac8f73))) (q (q (w 0x1b72497c19d0459 0x241438849318d42 0x5140038142920b 0x5163da86f08287) (w 0x1be2378c89b0ca1 0x1af416689338d46 0x1cfe3d2873e926b 0x24e623b89378d72)) (q (w 0x1ae239dc7b50e75 0x1a943c5493b8d3e 0x24cc167493d8bae 0x22a40a849338d7a) (w 0x2506456870a927f 0x1e243dd494386e2 0x87c4a2c67b0dba 0x252635286e0928f)))) (q (q (q (w 0x8ba4a5c73f0e55 0x674170494d83ca 0x25462748384929f 0x1af24a9c7af0f59) (w 0x12bc32f46a38d46 0x255e0df817892ab 0x1c2c35386fd0665 0x256617788688dfb)) (q (w 0xb724adc8171072 0x94c0bc495d8626 0xa2c34b86e892bf 0x1c641be46978d8e) (w 0x5c434e86ca92c3 0x1b2e315865e8d3b 0x197c331862f12ad 0x258e0f6800892af))) (q (q (w 0x7bc1164965900a 0x25a60f7858492cf 0xccc4b5c9230de5 0x18ac306496d859e) (w 0x25c6284858292df 0x1c9a482c90506e1 0x1ebc3a447b58f6a 0x25d62e0867e92e7)) (q (w 0x210a4bbc62b0cb5 0x1aea4bcc6870d16 0x25f6201897b922a 0x21a24bfc68110d1) (w 0x1a2443449818d0e 0x154429a49839072 0x22dc3a049858326 0x1bd644686f4930f)))))) (q (q (q (q (q (w 0x562446c97d02b1 0x1b7636e86a10d76 0x1824c4c93902b1 0x1e94395498b8286) (w 0x263e0ce8232931b 0x14624c8c1ed0465 0x22640ac49938a76 0x265628188629133)) (q (w 0x2152159c2b30185 0x17ba4cbc7f7023a 0xed42b1499991e6 0x8c24cdc5ed0bd6) (w 0x1fe24cec18f04b2 0x1ef24cfc82b0236 0x1af635e89a18eb2 0xb724c0c98110c9))) (q (q (w 0x17ba4d1c0e1052a 0x1e1a4d2c3b30772 0x137442a49a78d42 0x16124d4c7f710d6) (w 0xcd24d5c2050422 0x5d419349ad83ae 0x8fc1b943278652 0x26be3d287908653)) (q (w 0x17ac4d8c3f30b65 0x6ec0d249b38bde 0x26de21b8384936b 0xdba3c6c9130f19) (w 0x1bd411046fd8dfa 0xd0410281f68deb 0x26e63d3868c9227 0x26ee0b880010d82)))) (q (q (q (w 0x1e3a4dec1d103b2 0x75c11049bf8f5e 0x1e3c3d787609383 0x1b7c35181509387) (w 0xbbc41e41518442 0x1b5c1b849c590ee 0x9cc16c46d7843a 0x1a3c346800085b3)) (q (w 0x1a3e30b85fe8d1b 0xa04198896b059d 0x272610181f8938f 0x1bfc4e5c7af0db1) (w 0xbb417787e8939b 0x5cc0ba8366939f 0x1a96352870693a3 0x146a383c6170cd9))) (q (q (w 0x22c43d549d3830a 0x16c02e858893ab 0x27662c5858293af 0x276e02b80590b11) (w 0x1c9a4eec59b0b05 0x1a8438847279196 0x25ac16446a18f0e 0x232e2cd86788e23)) (q (w 0x133c4a8c4e512a1 0x1e3e4e5878e92d7 0x13424e5c0710f91 0x1e243bb49df8276) (w 0x278e15d867893c3 0x2796102820b045d 0x1dca4f3c2810665 0x27a637987738f5e))))) (q (q (q (q (w 0x8c24f5c45d0891 0x1e943ba49ed84b6 0x17ec2b687918f22 0x27c61dd81ca93df) (w 0x8724f9c6a50661 0x5ec29848d991b2 0x27de0c282c893eb 0x72a399c7a70e65)) (q (w 0x19ba4fcc3b1075e 0xbcc42149fb8b1a 0x27fe21e84d693fb 0x1d8a500c58d0ba9) (w 0x22ec0d34a038f4a 0x281e22f8384940b 0x123a504c0290925 0xfb42684a0b875a))) (q (q (w 0x17b40e28562941b 0xeec1c24a0f8bd2 0x117c2684a1188c2 0xeb41c24a13870a) (w 0x285e0b9832a942b 0x18f250cc45b0709 0xae632d86630572 0x20f2328c4a10ca1)) (q (w 0x198a50dc83b0a06 0x71c2b04a1d8a72 0x198a50fc65b0cbe 0x27842b84a21838a) (w 0x2896498821c9447 0xb82370c93d0dc1 0x1eac337493d940a 0x26e438c46a78d4e)))) (q (q (q (w 0xb44dcc37d0002 0x40405e80b7005e 0x16fc285402d81fe 0x9fc4dd402f8b82) (w 0xaec31f40b784ea 0x1832080c67501ff 0xa5c1704a278a02 0x28ae29c865c9453)) (q (w 0xb6a516c2970681 0x28be0ba8303034e 0x196a518c4610cf1 0xec1c24a338aba) (w 0x28d61d6839a8077 0x13de27b838309f1 0x134a27cc43d091d 0x238a51bc4e9079e))) (q (q (w 0x118c30548e3895a 0x1574255865a9473 0x196c0e3865e9477 0x282e5058494947b) (w 0x25c234bc69702e1 0x3b400449718b7a 0x283426b4a3f81d6 0x2bc19d813e941b)) (q (w 0x290e14b86129483 0x1ada522c28f05b9 0x24940ab4a478f5e 0x185c45a4a498666) (w 0x29364b987b69497 0xf0e1e183c91371 0x293e1da83ab0a69 0xcd2528c5090c15))))))) (q (q (q (q (q (q (w 0x1741ec4a53924a 0x56252ac4d1099e 0x29661658a579276 0xdba52dc21102f1) (w 0x1bc41b74a5d8d0a 0xfd42d946f18d12 0x15cc197860094bf 0x12f43538746865f)) (q (w 0x1d1e13585ea8d4f 0x17ba530c58d0ad9 0x291c3a44a638a9a 0x4b426088970e93) (w 0x10ac21089b8948f 0x10ae3dd867a8843 0x1d963b287bb8f12 0x1302532c5390bdd))) (q (q (w 0x1d32533c3c7023a 0x5523bbc7770f12 0x1af40ab4a698236 0x29ae04186bd8cf6) (w 0x1832536c5a10b01 0x22a40aa4a6f852e 0x29ce03988aa94e3 0x28b249cc93902a9)) (q (w 0x15442974a7583e6 0x1edc33d4a77832e 0x1eb453dc7af14f3 0x29c253fc66b14fb) (w 0x1b44554a81825a 0x19ec4d087429507 0x2a161c689a188ee 0xb7a543c39d0921)))) (q (q (q (w 0x1eda544c195061e 0x19a23d6c7ad0f5e 0x1c841be47b794fa 0x229e453874e8e43) (w 0x19ba545c7650a29 0x178c32d491d923a 0x2a3e06d88aa951b 0x26823a1c7590e85)) (q (w 0x1eb43374a9181b6 0x101c1ff47ad8cf6 0x1cc06d888c9527 0xcdc35287be911b) (w 0x1c5c37d4a958cf6 0x19ec16587bf0df7 0x1234013848e8e2f 0x2a6637d82ce952f))) (q (q (w 0x2a6e54b839d0919 0x173c3c3c7bb0f0d 0x2a7e01281a6953b 0x2a7a550c2db05ba) (w 0x2a7e16d82dd02ea 0x19ea551c0db02a9 0x194a3dec7bd0d06 0x1e9c38c4aa5915e)) (q (w 0x145238cc37d0eb6 0x70416f475b8a76 0x2aa618482da954f 0x198a555c0ad05b9) (w 0x2ab62aa852f0376 0x2abe31782910c19 0xdf2558c5bd0cfd 0x36c165471d8e3a))))) (q (q (q (q (w 0x14bc014839a9567 0x231429b4ab58a5a 0x29ec37f48c58a5a 0x196a53dc3350dff) (w 0xc3416f4ab78a9a 0x2aee31586789573 0x2af60e683c10b09 0xb7a19bc12d066d)) (q (w 0x6fc2b04abf8626 0x183a561c6631583 0x1302562c62f0522 0x1c7c1be4ac7825a) (w 0x184c15a863e8e3f 0xe345454ac98c16 0x2b2e20985ec9517 0x145428d81b10a95))) (q (q (w 0x1e2435d81568363 0x1cc20187898e5a 0x1d3e3ac874e959b 0x1cb2567c13d09ad) (w 0x16dc507472d8f76 0x11a606084688f77 0x19e237fc6ff0665 0x17c1eb4ad189ca)) (q (w 0x1d8a569c5830b02 0x293425f4763931a 0x2936091898d8cf6 0xffa56ac5390bd5) (w 0x15342f44ad7871a 0x2b6e039815695b3 0x2b7616e802505b5 0xaca56fc30d0cbd)))) (q (q (q (w 0x13f44ff42b3814e 0x406231810093ff 0x228a570c68b10c9 0x39454448a38d0e) (w 0x23e62dd88f89513 0x234cc6990001 0x1a44000469b8d36 0x1a4e34980008d23)) (q (w 0x5c2000c6950001 0x1b0c0b846958d82 0x1b0e36281708d83 0x5c2362c6c702e1) (w 0x1bbc15641718d92 0xdf638d837c855b 0x19ea1d4c7230751 0x1ebc156467b8f7e))) (q (q (w 0x1abe3d286ae855b 0x1b32358c7590d61 0x1e9c36846c78f4e 0x1a463d486908d93) (w 0xdf2360c7a90d81 0x1e7c349437d8f52 0x1b0e3cf86c28d27 0x2366c79f0e39)) (q (w 0x1e0c36240018f06 0x1b463ab87368d8b 0x1c7a34cc7570d31 0x1c2437646ef8eae) (w 0x1a6e384869a8ddb 0x1bba384c9870a29 0x101238dc49d0932 0x24542618479029e)))))) (q (q (q (q (q (w 0x1ee421589730e7e 0xf1c56b471d94f2 0xcca38fc42b122a 0xb4c47f47239246) (w 0x1d5e00d81a68e6f 0x1c5a3acc0230739 0xf1c26147838196 0x2cc306479f825a)) (q (w 0xfd42f647a5888e 0x15042a188b28f4f 0x14056893c8f53 0x1c05889128f5f) (w 0x17563c385d48f7f 0x1baa4c3c74902ad 0xf442694ae38d32 0x2b9e08d833295cb))) (q (q (w 0x562574c38d08e5 0x1c6c0b84aeb80e6 0x9cc39186b68e37 0x2bb64a584048e47) (w 0x283a577c11d1545 0x116c51c4a0f8b4e 0x183422e86129473 0x2bce3c4840495e3)) (q (w 0x16ca57ac5b90cfd 0x2bde2f485ef041a 0x16c257cc7490985 0x34c34d4afb8422) (w 0x130257ec15901b2 0x1374091866f125a 0x2c063168ab695ff 0xdca581c4dd14cd)))) (q (q (q (w 0x229c5334b059282 0x2c260568446960f 0x1ce2585c0cb1501 0x107c3074b0d8d36) (w 0x1002588c273161f 0x2c4e03987898f12 0x1e2258ac2f31169 0x289a58bc073081e)) (q (w 0x9cc4614a2784e6 0x2a3e0398a8e9187 0xb6a2eac58d0ba9 0x107c2684b198372) (w 0x244a58dc475022a 0x32c5384b1d852e 0x16341e386a6963f 0x2c864a08a5c8d4f))) (q (q (w 0x2c8e18b831d02f1 0x17fa4a0c94106dd 0x8242da4b2584e6 0x3142494b278b12) (w 0x2cae01080089653 0x17ea46fc27311bd 0x1bbc3b74b2d8c2a 0x2cc634d8770965f)) (q (w 0x1af2599c9bf0bf5 0x1cc35e4b35823a 0x15b44f08740966f 0xf1c1c6850308e6) (w 0x46c56d4b398852 0x16542c988b29677 0x245e1c689168b2b 0x19e259ec0cd1155))))) (q (q (q (q (w 0x2cfe31a8afb95f6 0x133a5a0c6350cf1 0x123a5a1c41f0782 0x167c2f54b45883e) (w 0x1ebe05987ae968f 0x1d2a31dc2bb0c75 0x8c24a4b49935e 0x18ee31d86789697)) (q (w 0xe125a6c3ed0b01 0x11a25a7c4ef09e2 0x1e02234c6310872 0x117c51847818d3a) (w 0x2d462c686689463 0x124c24680ad0895 0x165e3bf859696a7 0xe4c2dc854f0a59))) (q (q (w 0x2d5e1c9852c96ab 0x2d662f683b50bd5 0x160244fc5bd113d 0x2d762de8b5b8a12) (w 0x189e32982ab0c4d 0x2d7e31884390c15 0x1832313c6270c99 0x65c16f4b618c66)) (q (w 0xf941f083fe96c7 0xffe160828687cb 0x2d962ce83cf0b01 0x124a481c5b71205) (w 0xf842b64b67870e 0x13f433f43e187d2 0x2d4630b8b5096d3 0x135209bc13713fd)))) (q (q (q (w 0x44a5b5c13d07aa 0xe5c29b4b6d8566 0x2dbe30a860c872f 0x14ba1cbc1a1072d) (w 0x2a7a5b8c537075e 0x2b4a54fc63f11de 0x2dce2848b5b07da 0x2dd61a082b10541)) (q (w 0x2dde1d983b91205 0x1efa5bcc41f08e5 0x7a42da47bf8166 0x173a5bdc5890b02) (w 0x2bda2c9c4090b26 0x2df61bf85b90a9e 0x17fa5a2c0c51689 0x3144554b7f883e))) (q (q (w 0x2e0e2d3863a9703 0x2c45c2c3d909a5 0x2e1e52a8449000e 0x2dba5c4c29705b5) (w 0x139c1c24b6f8a02 0x1b4c0ef44eb89d6 0xa40d14b8b8d86 0x2e3e2d38678971b)) (q (w 0x2e362978b8d0a59 0xb8416f82af0545 0x10b406984789723 0x2e562ab83849727) (w 0x2e5e25584a70709 0x2d5a5ccc05b03e9 0xeb455a4b578aa6 0x12c41c24b9b8a5a)))))))) (q (q (q (q (q (q (q (w 0xfc44434b9d8966 0x155c15c488788be 0xadc0bc4b9f8702 0x2e8e2d083849743) (w 0xb625d2c31f0cc5 0xc1c32e42d985c6 0xf3c5364ba78c6e 0x168419e858694db)) (q (w 0x29b433e83cf146e 0x2eae2de850c9753 0x2eb63dc89af0bf5 0x12425d7c29505c1) (w 0x197c16f845d0a4a 0x2ec618980e90cc6 0x12425d9c3070cbd 0xaec31e4bb5883e))) (q (q (w 0x2ee608a8a70976f 0x15545ddc3110cc5 0x17ac0e08662977b 0x2efe2cd85b70ab2) (w 0x14b25e0c0271469 0x10a45744bc388fe 0x2ece3178bb2978b 0x2aea5e3c4430c25)) (q (w 0x99c2f84bc992a2 0xecc5be4bcb8b56 0x2f36065815496fb 0x2f3e1fa83ef099d) (w 0x14125e8c4e91575 0x2f3c5cb45058e32 0xe1238cc43d09fa 0xa4c3074bd387e2)))) (q (q (q (w 0x1c645e84bd58c5e 0x169c55d4719972e 0x10ec4a88bd1870a 0x1e963d2860a97af) (w 0x2d5a5ecc2971541 0x3ba5edc5090b7a 0x7142b04bdd8006 0x2f862ce838497bf)) (q (w 0x197a5f1c11502ad 0x18d450f4be58c72 0x15340d34be78702 0x18d41c24be98ab2) (w 0x2fb613385ec97d7 0xe1259fcb3f0709 0x5e25a0c9511682 0x2fc61ad8bef86ae))) (q (q (w 0x1a725f9c38109e9 0x145a5fac2450496 0x5625fbc5430302 0xa9c4754bf981b6) (w 0x2ff61f68a0697f7 0x10e45ffc62d0c15 0x2ddc51883849803 0xac414e4b778b36)) (q (w 0x30162a887469807 0x2862603c29b0681 0x1bbc3cd4a1987da 0x3026139860c8f37) (w 0x2312605c1db0ae5 0x2e0a606c52d0772 0xc843314b838706 0x185c3784c0f8aaa))))) (q (q (q (q (w 0x248649083349823 0x197a609c27305b5 0x32c5234c158c6e 0x19e4443865a948f) (w 0x306608e8b16982f 0x296260dc38d1599 0x1cbc3bc4c1d8196 0x4744c38b028ef3)) (q (w 0x1cf6599873c983f 0x261e08e898714cd 0x198a610c6550cf1 0x118431e4c23863a) (w 0x1972613c65d184b 0x48c25f4c298576 0x30b64ad864e9857 0x30be01280ad0011))) (q (q (w 0xd02618c2ff103d 0x14242c44c3383de 0x30de12f8230986b 0x15162a285470b29) (w 0x28022a3c91d06e1 0x4a434d46a18d42 0xbdc1b7491d824a 0x8dc11d86949873)) (q (w 0x49c09586989877 0x30fe17a836e987b 0x310611b823b02e1 0x182a621c2b10681) (w 0x8c2622c46108b2 0x14246224c47810e 0x312e12b822e9893 0x8ca626c0a511d5)))) (q (q (q (w 0x133a4e4c2311392 0x2622627c4d30162 0x64c2974989819a 0x2c2622c8b0898a3) (w 0x2bb61c68aed1789 0x16242c183ef07ad 0x189e3cd862698a7 0x2c9a3cdc1bf0351)) (q (w 0xe12593cb5b0a12 0x18bc3064b5b8772 0x64c1164c558526 0x31661a1817898af) (w 0x82c2f64c5b868a 0x317e08e815698bb 0xbb44ad84af0fc1 0x318e4a884d098c3))) (q (q (w 0x145a632c17b043d 0x2a426b4c679406 0x270e4e185fa98d3 0x3192330c6150cc1) (w 0x95c4cd4c6b9292 0x1b8410f4c6d82e6 0x28040eb88d88dc3 0x31be530886a91b3)) (q (w 0x284a638c3eb0831 0xac41b44a13941a 0xb5c1a04c738416 0x31de055800898eb) (w 0x135c269845b17a5 0x182c15a829c97a7 0x16443354c798c26 0x123c1d6839c98f7)))))) (q (q (q (q (q (w 0x31fe21f8c7d892a 0x184a640c43d0c25 0x320e21e860b056a 0x10f4641829d0c25) (w 0x321e0f68b74990b 0x1a8612786a106e1 0x8ba644c5bb0cfd 0x67416f4c8b8b76)) (q (w 0x323e10485ea991b 0x14b429b81bf0345 0x324e0eb88629923 0x20a2630cc61102d) (w 0x1c441994c959926 0xd041a182a08e23 0x32661fa85b4992f 0xe124e6c9cd0661))) (q (q (w 0xa8c16e4c9b8726 0x2e440d381750376 0x327e4518868993b 0x32860c3817f1375) (w 0x86a651c5030bf5 0xa041644ca59292 0xee41d78492994f 0x32ae03a821e9953)) (q (w 0x161a656c675176d 0xf3c2698caf87ea 0x32ce10885b49963 0x2d9a4e6c9cd0441) (w 0x8c29b4b67892e 0xe4c5094cb58042 0xdc265bc495091e 0x18ac3054cb9847e)))) (q (q (q (w 0x32f601385369977 0x2b3c224845b09a5 0x15bc2fa866a997f 0x304e0bd8c129983) (w 0x2524352821b0662 0x33160c288609987 0x318a663c60f10cd 0x14ba664c3850876)) (q (w 0x101c5324ccb8a9a 0x2f864d28be094cb 0x17f2666c50310b1 0x18ac5374ccf8a06) (w 0x334e2ab85e899a3 0x335647f8b5b0cb9 0x161c66bc3390539 0x168433c83ed0562))) (q (q (w 0x131c19c858699b3 0x19f426944c78cf2 0x132433f4cdb8b12 0xcec66d45758aea) (w 0x131c2ba83390cee 0xee43d2865d11fe 0x2cc66c8385172e 0x3114315860d0c16)) (q (w 0x15d61a88178898f 0x197c51e88ff055e 0x183430580b3098e 0xfbc2c444c78c56) (w 0x1b7411043ef8b06 0x336625781668dbb 0x175a66dc38d0805 0x25141104cdd881e))))) (q (q (q (q (w 0x15840ba8cd6928b 0x183430580b30772 0x337e04188aa99af 0x21ac3f086830196) (w 0x251a670c865102e 0x33844024947830a 0x338e662881699c3 0x32c43d284af19c1)) (q (w 0xfbc2df867d098e 0x32c662283b9070a 0x11d24c4c38d1311 0xcec6584ce181b6) (w 0x18340598175053a 0x182c1dc8cd70ac2 0x16940f485869963 0xf3c25a832102f2))) (q (q (w 0x12d266bc2af06fe 0x3cc01541118222 0x1d0448a840500da 0x212424b838d08e6) (w 0x242df89b510c2 0xf0426483d50cfe 0x2012079c0b3083e 0x1bec40b89b593ee)) (q (w 0xe344fbc4730e8a 0x16fc4308849092e 0x12cc1dd80f316f6 0x10f466b8111075a) (w 0x311420f8273098e 0x32c432e88ff05c6 0x3ce306860b0166 0x219443586830f71)))) (q (q (q (w 0x205c43089b50d3e 0x1e9423d867f0b7e 0x32c432e82e301e6 0x18343058273098e) (w 0x28d464840f3988a 0x1fda088c1f50006 0x1a0c54849b58236 0x205c432886b1092)) (q (w 0x240cf8537070e 0x5e4149811103e2 0x16245cd85a50aaa 0x1e942648b5d164e) (w 0x131c55885bd08f6 0x125c306860b0166 0x2262079c0f3188a 0x70432e41118196))) (q (q (w 0xe142ae89a50b4b 0x162462a81e902f2 0x1e945b284c919aa 0x3cc48685b708f6) (w 0x183430580b3188a 0x16dc2cf858281e7 0x2c9e06d8a589133 0x7a45bdc2110b05)) (q (w 0x197c157817911fe 0x182c05980f3147a 0x296440b4c918c1a 0x31417188050106) (w 0x287c65485bf04e6 0x23fc0f488990b7a 0x28f432f82af02f2 0x196c306860b0166))))))) (q (q (q (q (q (q (w 0x32c6648867d01e6 0xb8c40b8b271091 0x16fc65888050106 0x9cc079865f1922) (w 0x32cc2c140f38c1a 0x27cc33d4b2787de 0x77434c86d493e7 0x257e12c895e83bb)) (q (w 0x2caa648c20503f1 0x2cae117822d00aa 0xb82658c1e302f1 0x31b266ac19b01ca) (w 0x2bc44774c6d8b76 0x16ec11648ef8c1a 0x3396102834099af 0x6ec15782d10649))) (q (q (w 0x33a65b8839a99cf 0x8b2675c5090a5d 0x2d2676c1c10376 0x84433c410b8216) (w 0x8cc0f389c899df 0x33ce2d48c6c99e3 0x16fc0f385a30b05 0x33de2df867e99eb)) (q (w 0x33e60e081bb0455 0xb8267dc02f0c19 0x166c2f54cfd855e 0x34061e3840099ff) (w 0x1012681c44118f9 0x28341ec4d05870e 0x66c17043d989ae 0x34262df8c529a0f)))) (q (q (q (w 0x142a685c5bd0a69 0x2062686c5b70b72 0x1644ff4d0f8a06 0x34260f78d089a23) (w 0x1622469c5bf11a5 0x18545874d1383de 0x27c61dc89f0961f 0x3ba68ac1ef19d9)) (q (w 0x311a68bc48f152e 0x21c1154d198322 0x7c01282309a37 0xb6c63b867d1a3b) (w 0x79c44c4d1f85be 0x2b061dc8ac09a43 0x2b0a691c65d0cbe 0x348c31e84610702))) (q (q (w 0x3496341866a9587 0x106e20d837f0839 0x8b220ec3830831 0x349e33e8209041a) (w 0x34a6118805703f1 0x7040dd817319da 0x34b629d85d09a57 0xffa697c6050a19)) (q (w 0x232a1ffc2a7013a 0x16e42f54d318576 0x16dc4d54d338a9a 0x4fe02e813e9a6b) (w 0x197269bc48105bd 0x18dc33c4d39863a 0x34f61e384c09a77 0x145269fc4150709))))) (q (q (q (q (w 0x270c28a47638ec6 0x2d4c002839c9387 0x163454e4d418896 0x75c2b74a9d8d06) (w 0xee41d6889e9a87 0x351e2aa852e9a8b 0x87a65bc4fd196d 0xb44331491b9236)) (q (w 0x21aa6a4c55316e2 0x24a441c4d4b92fe 0x140c45c842a9253 0x353618686629173) (w 0x128643484a10fc1 0x181c6a7c0b30545 0x179c6454d51856a 0x2122645c3b50ac2))) (q (q (w 0xad416d4d538942 0x355e6a882dc9aab 0x2a6a4c7c5c1131d 0x145a6acc48d075e) (w 0x15c11647618ec2 0xb6c05582a280af 0x1d3c6154d5b85be 0x7c447b4d5d883e)) (q (w 0x15e02b823091ef 0x26cc32e846117c1 0x6fc1184be18cc6 0x15644d94d5f838a) (w 0x358e18b81789ac3 0x359624b86631aa5 0x142c6b3c19302f1 0x35ae13281789ad3)))) (q (q (q (w 0x35b61bf83830969 0x32b2584c47d1611 0x13f44414cad88c6 0x2d962db8b649107) (w 0x2b624b4c5bf12d1 0x16e46024ad98b72 0x2b463188ad0980b 0x2f2a6b7c68506e1)) (q (w 0x16e44c24bcb8826 0x28063418a00930b 0x27ea383c6810e0d 0x170462b49fb8d06) (w 0x33fe2db8cfe98af 0x11a2683c0ed1a0d 0x1a0461c44698952 0x31861b58c609873))) (q (q (w 0x1a8247bc5bf11ed 0x5cc6b046a18d16 0x22fe34388be9ac3 0x2ec2525c6811495) (w 0x1a0453f4bb1894e 0x11a627784689ae3 0x2d42277c6830b25 0x1c64345938d0e)) (q (w 0x2dce2de8b7296a3 0x27ca643c6851285 0x1a0c46c4d738d0a 0x2bc431f860c91b3) (w 0x2d2e00f8b4a9aeb 0x8aa6bbc19b1721 0x140c28b4c919922 0x15c10481f89af3)))))) (q (q (q (q (q (w 0xdfc2d94d7b845a 0x2bfe1e38afe9afb 0x8c26bfc38d0a31 0xf5a6c0c06d02f6) (w 0xf1c5764d8387d6 0x361e20f8c7c9b0b 0xa8e1518005034d 0x266a6c4c39d0925)) (q (w 0x362e2dd819d031e 0x158a6c6c01f05bd 0x67469145639afa 0x2caa6c7c2df1afb) (w 0x2dc42b24d9180b6 0x254457245658a5e 0x17c0fa4ae59992 0x14b2664c5830b02))) (q (q (w 0x14a43064d938a1e 0x365e20787c89b2b 0x366632e82b505b9 0x366e2c183ef0b69) (w 0x3676436853b10ed 0x15ca674cce90a6d 0x2a40a04d9f878e 0x368e0f38cd69b43)) (q (w 0xb726d2c3bd0085 0xa5c4774da781d2 0x1dde3bb857291df 0x36a66ba81970a15) (w 0x2e22208c4110b29 0x5e26d5cbd90372 0x117431e4dad851a 0x1e363c685fe9b5f)))) (q (q (q (w 0x36c643f861710f5 0x193a6d9c617103d 0x2c43094db58a76 0x36e621e860a9b6f) (w 0x1a6a6ddc43d152d 0x14326dec119022e 0xf545674dbf832e 0x370e1a78dac9b83)) (q (w 0x37162dd8263045d 0x8ca6e3cdc30681 0x2eac2c34dc9810e 0x2a41a04bab8b0a) (w 0xb726e6c2dd1b97 0x373e14b8b89004a 0x940ca8dad05b9 0x12541d68a069ba3))) (q (q (w 0x117c32f4a07891e 0x846c64dd38c6a 0xed41d986629b1b 0xa5c146863c9bab) (w 0xd0402a89e48c7b 0x37660cd82329baf 0x37326edc20b00ad 0x16fc4ed4dcd852a)) (q (w 0x8342c14ddd91a6 0x158c4d94ddf9b36 0x378607582dc8ac7 0x36b26f1c19d05b5) (w 0x379616e82df032e 0x1c1a6f3c19719d1 0x37a63408a7d94fa 0x2c3e25f8b0f0cd9))))) (q (q (q (q (w 0x2294456874f0f56 0x37b620384029bd7 0x15646f7cc271a99 0x37ce12c8c569be3) (w 0x5c26fac13b1655 0x30943314df78c42 0xc742aa8df98cba 0x37ce0f78df29bf7)) (q (w 0x16542a2849d0c99 0xa041654dfd8d02 0x197469c8d629bff 0x380618881789ac7) (w 0x13f41cd4e03860e 0x229439784049c0b 0x16c02f89fe9c0f 0x38264df8a7880bf))) (q (q (w 0x63c16f4e0b8bfe 0x1cc4684e0d861e 0x384618481789c1f 0x9ac2dd81910459) (w 0x385608d87f49c27 0x17f270bc15711ca 0x1e462818d430f22 0x1e3c10d4e198502)) (q (w 0xd6c0bc478f8bfa 0x17f44d786b89c37 0x214442585031c2e 0x1fea425c84d104a) (w 0xcc419981d70236 0x214670b86b71246 0xf1c4188aed1055 0x212c428882d104e)))) (q (q (q (w 0x20c22280b504e6 0x12bc083810d0286 0x20141c2841302ca 0x19f42dd8dd5189e) (w 0x1d1c60285f11192 0x19cc3158635092e 0x197433186150cea 0x156467f835d0692)) (q (w 0x197205acbf104d6 0x3614412410d8c56 0x20b4418882b104e 0x24c46498220904b) (w 0x4344128e170d76 0x12bc24b8cff180a 0xd242dd88050106 0x198c08781cb02f6))) (q (q (w 0x59432e86730e8e 0x2fc42ac826b06ba 0x27ac33e896a821f 0x31c433184af021e) (w 0x19cc3a385f11baa 0x59408680b50cba 0xd745f8826b0ab2 0x43e1e38854816b)) (q (w 0x17c46ea84130709 0x156413586730c6a 0x156405a865d17e2 0x4b470a40b597e2) (w 0x20c62d48178904b 0x6146a189e90591 0x2e32425c2810a06 0x114c59749e98b72))))))))) (q (q (q (q (q (q (q (q (w 0xe940da854b07c6 0x146c2b986010bfa 0x75c425821b0a2e 0x278445b89310a06) (w 0xb2437989bf0dee 0x2772379c1850502 0x2c8c05a46f78b6e 0x212e2a689e8816b)) (q (w 0x277600481a900ad 0x1f7606d80cb0fb9 0x1fc205ac35b0169 0x33440949e9823a) (w 0x2392409c7dd0fae 0x241a46ec21d11ba 0x20ac0658071030a 0x2372576c7d90f86))) (q (q (w 0x329433d4b2f80e2 0x361603888e4994b 0x134270ac5b90a5d 0x13f421e8a0d140e) (w 0xebc1dc8882940f 0xeac1d988829c3b 0x220c28f8d589c3f 0x38741c28bfd1472)) (q (w 0x13f42688a0d13fe 0x1a0c2154e1d887a 0x32e665c87c89c43 0x20c2024e239072) (w 0x389e06d82cc9c4b 0x8ca714c11b1799 0x18545134e2b8372 0x280c32788ed0a2e)))) (q (q (q (w 0xdc2513c7a30d3e 0x38be3858e2d8482 0xb3a718c2ed06dd 0x1340ef4e3384fe) (w 0xb6a71ac3310666 0x39c0044e37861a 0x15546114e3981c6 0x24a431b89829c77)) (q (w 0x38fe31988669c7b 0x241a720c62f10cd 0x20c0ac4e438106 0x1f82723c6a31c8b) (w 0x15345f04e498196 0x1dc34c4e4b9a66 0x13f406d88489c9b 0x1894376879c9c9f))) (q (q (w 0x21f2154c2a90512 0x350a376c68b0d12 0x1c14e4e518b1a 0x39561778b049ca7) (w 0x161c5d485bf1731 0xa5c30745878b02 0xbc2be81f69733 0x285e0bb8a1683ef)) (q (w 0x8c25d4c9210981 0x1c40ab4e578322 0x396e5fa879c9cb3 0x397612a825b02f1) (w 0x396e1558e5b0c49 0x1622604c6151811 0x39416f4e5f87aa 0x17cc6ad4e618342))))) (q (q (q (q (w 0x375e0f68dd69cc7 0x8ba732c43b0709 0x2aac3094e6783e2 0x27842b74e698532) (w 0x39b665a8ce89cd7 0x1972737c1290d19 0x64c6a34e718a9a 0x165e36185969a8f)) (q (w 0x39ce69982091365 0x39d62c68e6b1c41 0x161273bc25702f1 0x2c0273cc59d079e) (w 0x4b437f4e7b892e 0x39fe1278cdc9cfb 0x111e3098af1088d 0x2c3e4a98973161d))) (q (q (w 0x315a740c06d0461 0x24940ad4e839a52 0x197a742c33502b7 0x1a32743c62f062e) (w 0xb8c4a04e8981ae 0x3a363448e549d17 0xdc438586b515b5 0x2d644a84e8f849e)) (q (w 0x3a4e010879a9d23 0x55a262c4c50c1d 0x1ad45e64e958d6a 0x5ec66b4e978e16) (w 0x114c3144e99839a 0x3a765ce86629d37 0x3a7e19085a70ab2 0x1bfa5bfc61516fd)))) (q (q (q (w 0x8d45824ea18502 0x1c143518e289d47 0x3a9e06b81589d4b 0x152a754c241190d) (w 0x3aae28b851b074a 0x17b44d283f50709 0x3abe16181589d5b 0x2dbe6a18b6f0cd5)) (q (w 0x1742737c1251cdd 0x3447444eb18b1a 0x3ace28385169d13 0x7540c1817d016d) (w 0x75c4f94183839e 0x17f474d860093e7 0x3ad628484c69d37 0x39326b1c5551ac5))) (q (q (w 0x73c10d4e4d80fa 0x3ae6059829c9d6f 0x166c75dc5b70bd9 0x3ab622f8eac9d7b) (w 0x14ce685850f0a65 0x161275fc50919d1 0x8342c24ec183ce 0x16ac5ca4ec38406)) (q (w 0x34fa5cac5ed0bde 0x3b165ca8d3f8826 0x3144508c6505bd 0x31961b8890f0e16) (w 0x5e2763c1d70661 0x2fea764c26d04ce 0x3b2e19a83310142 0xb6c02b8d1d18ed)))))) (q (q (q (q (q (w 0x39d268ec19d191a 0x99c0b54e758a06 0x348c15a8ac29d9b 0x225c46f83329d9f) (w 0xdc438586b51162 0x15c68f48df825a 0x3b465b28b409a3f 0x2f7a769c0e10011)) (q (w 0x2f7e365810d0772 0x18dc2b083b90cbd 0xa445b04ed5974e 0x130276bc50916c3) (w 0x166255ec335157a 0x10542f747818f02 0x9044a14ed98a9e 0x154c25986629db7))) (q (q (w 0x1dcc2b94edd8626 0x1dc47554edf94f2 0xb6a771c69d1dc3 0x1452772c2b1056e) (w 0x71c2f54ee78716 0x3bae04188e49dd3 0x3102626c2a71899 0xa645e34eed9c9a)) (q (w 0x3bbe0c78d5a978f 0x5640bd80c505bd 0x3bce04188dc9de3 0x3bd633d86bf1dd5) (w 0x17aa77bc0591d85 0x9845504be197c2 0x1fba77cc30d0a9a 0x2b8c14547ef85de)))) (q (q (q (w 0x6e00d811295c7 0x13fa77dc46b09fd 0x1c541b84efd8272 0x3c0611f89429dff) (w 0x389a781c19b1a3d 0x3bf46e3493b9276 0x8141b44efd83c6 0x20c5fc4f058682)) (q (w 0x3c260e686dc9e0f 0xb741a0817b018a 0x107c6704f0b85b6 0x1c2c30a873b0c1e) (w 0x30441b786f110ce 0x201475182308de3 0x389c036807102f6 0x1c2c35a814517f2))) (q (q (w 0x24a440b895b06de 0x1c44834c119072 0x3140bd823f19c3 0x268c16e82db12ca) (w 0xd3c0bc830f1512 0x219a786c3410696 0x29f6786829714fa 0x8d44328d8b1a3d)) (q (w 0xdc42c585c9100a 0x1c2c41c866b1c46 0x219c30b88ad0f56 0x20e43e48f0d052e) (w 0x185c457864d10d2 0x1f24786829710ce 0x5e2457c8691072 0x3c3e1878e23869e))))) (q (q (q (q (w 0xdc41f482010e35 0x1c2c61c87ab0cd6 0x22b417e8a7d0e37 0x3c3414b88670c2e) (w 0x22bc456870b06de 0x21a4786828d1e1e 0x1e5a457c8390f92 0x10a411f85ff1dfe)) (q (w 0x9cc43388050c2e 0x39416e8dcf11ae 0xca4444815694fb 0x5e477e880500e2) (w 0x2a2453e82e3060a 0x4c409c800910aa 0x30444578115026a 0x21a441c846b1252))) (q (q (w 0x1c1a098c7c910d6 0x219c30b84290f1a 0x5a23c6c273052e 0x138438341318262) (w 0x126424e828b0e42 0x3c1437886e9054a 0x45c6de82730002 0xb2c023800f022a)) (q (w 0x254c5fc8aa31c4e 0x1c2c38686b5028a 0x205c4ad80db14ba 0x1fdc4348929065a) (w 0x3c2a145c86b1072 0x3944b284e18106 0x1bc64d1834105ba 0x1c6c4328ad50c99)))) (q (q (q (w 0x8d426f858b1bfa 0xdc4336866b05fa 0x1e843d58a5d1872 0x219c30b88ad0e16) (w 0x24a4378871b852e 0x1bc643588390fee 0x1bc4457c2e31641 0x1bc643588391252)) (q (w 0x21543838b0f10cd 0x1adc09e89531352 0x31407281550012 0x268c08a886b05ba) (w 0x21ac3fb871b0e0f 0xb8c590886a8e37 0x57414586f10e36 0x24a441c88690262))) (q (q (w 0x86411888048263 0xa2e11a806d02f6 0x2012378c0a115c5 0x7bc6b0471b99be) (w 0x2b56124837294fb 0x41c16f81bf1b85 0x2b8e189865f0cba 0x243a4c6c4291319)) (q (w 0x14241f74b2180e2 0x370e1c689d29823 0x1a5277ec55917c1 0xa2c54c4f0f85ca) (w 0x3c464f288049533 0x198a6e4c1ef1b91 0x34ca789c3850aba 0x250a78ac2110416))))))) (q (q (q (q (q (q (w 0x2a6633d88ab1532 0x3c5e0ce8dc51d9d 0xb7415d81070cbd 0x8ca782c3131e0a) (w 0x3c5e04281ed1e2e 0x205c06d8a730f91 0x2c8611f8b209e33 0x1f2440b8929151d)) (q (w 0x3c6e06d8cde951f 0x330254cc0db1531 0x5c437888630b22 0xbac17281cd03de) (w 0x45c52e822f0d32 0x8d4036807f00f2 0x29c438587ab13c2 0x22b421589431156))) (q (q (w 0xcb478d88051532 0x57406d886b0fee 0x20e44948817151e 0x4d40728008822f) (w 0x2a3e4d18f0d05ba 0x63c6128a211a3d 0x259409a8dc715c6 0x3c0440288d70012)) (q (w 0x24a45478297051a 0x4c418989a31072 0x28863e48169022e 0xaac33585690bf9) (w 0x1a6436a8c4103c2 0x55c0bd81190442 0x26bc11b82df14ba 0x1c2c3d586a31292)))) (q (q (q (w 0x250c06280d901a6 0x22b4452867b0f72 0x9cc196808319be 0x222b4c29710ce) (w 0x15a440288d71e2e 0xc4c4d1886b052e 0x254c4d4866c8ad3 0x2435b8615027a)) (q (w 0x39408a81550cbe 0xb7478280c5020e 0xc4c4d189290ad2 0x21ac41c815d0fee) (w 0x45e08b81311442 0x3bf2098c3390459 0xaec0bc456984d6 0x2a3e0df82de9443))) (q (q (w 0xd144cec99d02f1 0x2a660368071100a 0x36b40c782590261 0x15a462c4131868a) (w 0x3c64341897f10ca 0x45c0b1886b068a 0x2192571c11706ea 0xd141218dad0ad2)) (q (w 0xb7c498817b043e 0x2a6466f80c50856 0x4c60988805051a 0x21941a285691b59) (w 0x4c643581310d06 0x22e433589d910c5 0x2184286838d0672 0xb7c0bd83451bca))))) (q (q (q (q (w 0x22b43d588ab018a 0x4c46a588690c2e 0x21ac146830b1532 0x2882098c29710ce) (w 0x27665d28adf037e 0x2a641a08f0b12c9 0xb7407283430e0e 0x352c434830b1346)) (q (w 0xb6c1a2810713b2 0x2b8c185813105ba 0x45c0af81630f92 0x4c62aa8534822f) (w 0x18f2383c0831009 0x5743e449d988c6 0x2b8e34188649533 0x197422f83b90969))) (q (q (w 0x9541174cc18cbe 0x882782c1e31dfb 0x20c10e4f0b8106 0x273c61887d69e1b) (w 0x273c4fe87da8faf 0x27f60f48898939f 0x8c2618c0cd1c89 0x8c278bc25b031e)) (q (w 0x197a78ec18f154e 0x1e9278fc6370632 0x28f40bc4f218c56 0xd441a681789e47) (w 0x2e360dc8b8c9e4b 0x37e06f86910d59 0x5e2356c0710fa5 0x3c9e16e830f060a)))) (q (q (q (w 0x5a2794cf010f91 0x131455d4f2b86a6 0x9b42f544c58c56 0x337a796c67d0ab2) (w 0x11ac27f88171c9e 0x125c51e4f2f900a 0x8fc03a86d69e63 0x3cb674f8f2c9e67)) (q (w 0x3cd634588651e4a 0x3cbc7958f379072 0x17ba797c67d022e 0x1c2c1b74f398ab6) (w 0x256c0418bf90d6a 0x3cee4c18839102e 0x1612797c8051e5e 0x9046324f3d87aa))) (q (q (w 0x20c7928f2d10ca 0xc4c1a981691072 0x19f408b88051e5e 0x45c1a981691e6e) (w 0x31466f4c658cfa 0xcec79bc2dd1e5b 0x22e472f88629e7f 0x5ec430850d071a)) (q (w 0x219c33e82df1bca 0x2414b83391e5a 0x3c9479f8a8909c2 0x3cbc40289a306a2) (w 0x19f408b8c651306 0xc3c79244e19df6 0x19f408b8f2f09c2 0x319623382b289c3)))))) (q (q (q (q (q (w 0x3bee3fe811d10b5 0x87a797c68d0ef9 0x252435f83291d5e 0x1f2433d823f0e2a) (w 0x20140418839102e 0x265c53543299252 0x3cfe4248eaf89fa 0x2014270832902ba)) (q (w 0x1afc5f143299252 0x23ee47d821c97c7 0x20c201ec03d0225 0x3cac19448319d3e) (w 0x13f44cb86bc9d3f 0x212441c80831e6a 0x260c79f4f3582ba 0xca474f815d1e6a))) (q (q (w 0x69a194c4e1100a 0x12bc5d880c10036 0x242407482df037e 0x5a432f863d0626) (w 0x13844248da7095e 0x6e79583290626 0x1242060c4e11091 0x69c5d885250896)) (q (w 0x6fc63281130066 0x242414b865f05be 0x13f46d384af01d2 0x268c00d815d0182) (w 0xb7a00dc3290626 0x3cb416f403398d6 0x260c79488048653 0x3a52270c8390036)))) (q (q (q (w 0x21525d8c70b022a 0x3abc4024c6b966a 0x3a7e6d68f269d2b 0x30400d89831d29) (w 0x2c8200dc4e102ba 0x212440b87c901b6 0x3c6c40b40c19252 0x240c1c38dec89c3)) (q (w 0x239c2a6853510c6 0x614498891510c2 0x8fc48386bb02f6 0x1f24727886517f2) (w 0x20a4270868b102e 0x212433e84ff0106 0x246c66d40c18182 0x304402491b830a))) (q (q (w 0x138440240c18036 0x219c13984c489c3 0x218c4f383330b36 0x3a1435b81d71246) (w 0x2194041811b14d2 0x1a2c40b87f71c9e 0x13fc27089291052 0x212440280c102ba)) (q (w 0x3cec42440c18036 0x30641c80c1100a 0x22ac33d80c50065 0x131613986fe8067) (w 0x1af2270c0830065 0x5743fb8b218236 0x3a560cb8d5a9bdb 0x1f22757c1d714f5))))) (q (q (q (q (w 0x20c4a1823f1bda 0x37b600d88051052 0x19f44188bed02f1 0x3c6e0dc85ea97db) (w 0x5e455d85591ab6 0x13b41b0835f1062 0x260c18989290cfa 0x41c5f486629e4f)) (q (w 0xc4c16e82db15ba 0x292608d8a489e53 0x13fc0418f270fee 0x9cc00d8829100a) (w 0x260c34588651e52 0x30641c80c11bda 0x30826dfcdbf1ab5 0x2d646384c218b4e))) (q (q (w 0x19f42cd85851d7a 0x5ec17182de9bdb 0xcca793c21f06e6 0x2afa795c8170306) (w 0x2afe0bd8f2b01d2 0x395440b80e91e4d 0x87c55f898310d2 0x237449189310e16)) (q (w 0x8fc35b86bb0d6a 0x21543e4812d1dd6 0x6c40280831052 0x100246ec0c109fa) (w 0x16145f683c1080e 0x12bc78f8831177e 0x1a2c43289830cfa 0x75c43188a51252)))) (q (q (q (w 0x248c48a8335039a 0x3bac35b86bb0d46 0x20a442a89970106 0x6c40288dd02ba) (w 0x6e41c80c109fa 0x882060c54d0cc5 0x36b45504831839a 0xc002814091bb)) (q (w 0x2fb615a8178957f 0x39565ac8c710bd9 0x198a795c12d101d 0x6fc6ad4f358ab2) (w 0x3cfe3318f3b8d96 0xf5c24880030739 0xc141488da69e83 0x2d8e1878b629e87))) (q (q (w 0x3b6a37ac6f5059d 0x304c1104edb8d16 0x14246f34c138662 0x18f432f4f458cfa) (w 0x71c0dd852e8c7b 0x43c4314f478cfa 0x39b633e8e6c9e93 0x3cd2629c67d18a5)) (q (w 0x18bc32f4f358642 0x19f42ce8aca9e97 0x35fe0c28d7e9597 0x18023f7c7ef0ffd) (w 0x1d5a7a6c2810852 0x8444d94757837a 0x8146644f4f8bd6 0x23fa7a8c67d0b06)))))))) (q (q (q (q (q (q (q (w 0x3d4e305860d0166 0x3d563058eb90c19 0x3c4a7abc55d0709 0x18bc32e4f5997ce) (w 0x3d7620f84d49eb7 0xcda7afc4231371 0x1ddc563433783ae 0xa64004477783ae)) (q (w 0x3d8e49686689ec3 0x714101c20302f1 0x3d9e1a488289ecb 0x55a7b4c1851af1) (w 0xd140bc4f6b932e 0x3dbe08b88489edb 0x30627b8c11b02ad 0xaec3064c19878e))) (q (q (w 0x75c43a4f738562 0x294c0ab4f75905e 0x57c3fb80830236 0x1d446c4f7783ae) (w 0x20a27bcc7c91b2e 0x218c402801b1eee 0x3dee00d83491eef 0x212427e8c1f10a9)) (q (w 0x20c7bd886b022e 0x218c7bb815f0fee 0x307e402801b0cfa 0x2db60748b6d1b4d) (w 0x1adc49181d71825 0x2732609c6bb1262 0x2cec3fb49cd83ae 0x180c26a4b3b82be)))) (q (q (q (w 0x7d44658b8300b6 0x15fc10289510832 0x19f46f68ebd16b2 0x16e2cd8f51016a) (w 0x19f42cf8e551355 0x37b40e683349cab 0x146a7bbc82906ee 0x141c28488610722)) (q (w 0x1a741b3875f1ee6 0x8d411e8e55016e 0x9d40c18867043e 0xccc4f381d5039e) (w 0x205c2b38f77066a 0x174a0c1c7c91052 0x21842c58d0b0a72 0x5ec0c283870b0a))) (q (q (w 0x87c56683c1039a 0x22146cb8b17043a 0x269c498818310ca 0x1ae435d89231406) (w 0x1f2459d811b0d6e 0x20c40b88290fee 0x307c33e815f02c6 0x15a20c1c01b100a)) (q (w 0x13f463541cf8cfa 0x73c6a587f71092 0xd1408b834302f2 0xd240af80830cfa) (w 0xc6c18a8f6c822f 0x6c4028183022e 0x73e59b87c8822f 0x1a0c59b423d82c6))))) (q (q (q (q (w 0x219443587c9132e 0xd240b1815f022e 0x3c6213ac1830036 0x219443588490d06) (w 0x45c1a4827509fa 0x45e00d81630306 0x5e20c1ce5502f1 0xac40c182758416)) (q (w 0x3ca46a588aa8307 0x3145f888050106 0xc2c0b1818305ba 0x60e00d8c1f022e) (w 0xc5616e8add1da5 0x21ac44286830065 0x20c0c18bf110ca 0x6c08b830b02c6))) (q (q (w 0x5ec4834033900a 0x60e16e82db018a 0x21522e9cb3b0f91 0x260441487c91c1e) (w 0x24240af836719fe 0x3a416f81b9037e 0x5d41858c1f09fe 0x45c019816302e6)) (q (w 0x1a0c48b4c6b8036 0x212443588611b2e 0x3994307491790ca 0x161428686730b42) (w 0x2272ac67d0b12 0x3c2472a4e6587aa 0x65c1cf83bf1cca 0x41c081817b037e)))) (q (q (q (w 0xb7416d80c501c2 0x46c39184fd1512 0x20a43e487f71676 0x20c185805b0836) (w 0x31ac0af836702c6 0x6c60f8117100a 0x16e019817502e6 0x21846cb811b1835)) (q (w 0x21943e488490fee 0x6e46ad8f451052 0x13f40af805b04d6 0x5d41858c1f18d6) (w 0x45c01981631512 0xe045b6405b8036 0xfbc2f784ad18e2 0xd2419c8d9b0b12))) (q (q (w 0x6e40df81bd0a1a 0x369c16f8b63052e 0x58c0b9867d01d2 0x3dba081c30b02be) (w 0x16c1a481030cfa 0x6c60f81170066 0x19f45e18aac8037 0x16e59282dc8067)) (q (w 0x65c2aa810d1ab5 0x45e2cd8c048207 0x87a391c38d10dd 0x31438d4b259de2) (w 0x2f0e1838c1496db 0x2d7661a820916b9 0x2a8260ac0cd14d1 0x306e55782910a12)))))) (q (q (q (q (q (w 0x3244198c3d1bed 0x307e0ac815711ca 0x356a018c03101f9 0x1d2469e40fd9dca) (w 0x1cfc58d4c3582ae 0x1e9258dc7b914e2 0x157425a4c6b988a 0x37de08686cb188a)) (q (w 0x301c521857d1639 0x3c400387af0152 0x373c33f82dd032e 0x33222bec2971712) (w 0x28a23d7c5b70b36 0x5d46df4b1d803e 0x12540148c7c9b7f 0x31145644e5585be))) (q (q (w 0x3bc61818e109ccb 0x184a784cd0d0c25 0x36a45544f1988fa 0x2cc65b4aa982ea) (w 0xb840578b9105c2 0x75c43c4cb79722 0x5d474a4da9906a 0xc341a288dc9d2b)) (q (w 0xc240ba8df091bb 0x149c5af84b69be3 0x149e2478495075a 0x18ac3658b090c15) (w 0x12541d684b69e53 0x18ac6914f6f891e 0x2a9629d8aa49ee7 0x9ac7bbc5511365)))) (q (q (q (w 0x4b41994f7b82e6 0x3dfe6f888dc9efb 0x9e01384831469 0x1eac3b9827316dd) (w 0x120e4568a7913e6 0x28d63f8811d104d 0x3532522c0e11489 0x248c4d64b6f8a9a)) (q (w 0x1e1c66e4f818d6e 0x2b0c6ad47878486 0xa40598c9c9f07 0x369c249848f05be) (w 0xa8c6ad4f8581d2 0x36c466742a39542 0x5e2667c87b10ea 0x3a47a182df032e))) (q (q (w 0x3e2608d8a6a9f0f 0x1fd653488970fe9 0x3e1e185835b1f0d 0x2e247c5c19718b5) (w 0x3e3e30b88be9f1b 0x36927bfcaf51efd 0x13f46dd4da58392 0x29de2dc8a769b77)) (q (w 0x3b625aec5bd16b9 0x1a2c73f4ed98b72 0x3c7633e8f1c9cff 0xca781c67d1e05) (w 0xc1c6cc40338aaa 0x37ee0ba8dfa9b33 0x347246dc68b11b5 0x156477c4d1d8b82))))) (q (q (q (q (w 0x34b63438d2c9df3 0x37c268fc67d1a3d 0xc4479f4df1816a 0x40e18881029e7f) (w 0x27726f7c30d1bdd 0x2d42b449dd82e6 0x37262df8dc88ad3 0x40a79fc1751e7d)) (q (w 0x1a0c2ea410382ea 0x3b161338ec48bab 0x32fa2c3c5a10b0d 0xe0420e4cbf80b2) (w 0x21f4667886e883b 0x116c1c18b84999f 0x19425c2c3d90892 0x1f9c43e884f1b62))) (q (q (w 0x3e4610481788ca3 0x39527c9c6350969 0x38446a7c2dd1a9e 0x3e5e2c688629f2b) (w 0x137c32685450cd5 0x37a417c87a312a6 0x185c52587b914f2 0x187c18084108a8b)) (q (w 0x194c2e885d70c42 0x163424144118c9a 0x187e57a88608907 0x1f2444280711649) (w 0xc2c0b186538426 0x3e6e61887e09f33 0x1afc7cc867b0d7e 0x3e66215867b1262)))) (q (q (q (w 0x3143758e4d02b1 0x9cc15382dd050e 0xaf45d685fd085a 0x1ee44d7867b0d7e) (w 0x140c30f4f9d85c6 0x219c424832d1f3a 0x108c13d87a89f3b 0x2eb42fe858f0b22)) (q (w 0x278430b85031a86 0x187c3dc89af0856 0x1e843268f9d1052 0x212443188ad116a) (w 0x243443588670c2e 0x314236805a8b1f 0x1c43dc88ab135e 0x354c18581630f92))) (q (q (w 0x219443486170b1e 0x212443588671f32 0x1f8448087f680b7 0x2e622c7c0cd0236) (w 0x2c6c414841f0202 0x1d0c4cb811b08ea 0x187e3fb88a514e2 0x1c43d4c1610f91)) (q (w 0x334455861f1637 0x16c4248d530fc2 0xa5c08d88288c3f 0x31435182dd02ae) (w 0x1c47ccc8ab114a 0x58c48087c90fee 0x16c1b5861f0616 0x1fdc08d8f6680b7))))))) (q (q (q (q (q (q (w 0x3343f089010c3f 0x1a8c1b588ab02ae 0x16c4248083114a 0x22ac2c7815680b7) (w 0x21822c7c8a50d46 0x2b327b3c8631562 0x3dfc4144f9d8236 0x194c03888650b1e)) (q (w 0xc341b582130f92 0x2294351842b1262 0x3dfc0b18f9a9eff 0x212402d88a50d46) (w 0x24c435186529eff 0x2194186842b114a 0x194e02d8f7f016a 0x1f84066861f14e1))) (q (q (w 0x3dfc329816302c2 0x41c2be461f9092 0x2a8416e834512ae 0xc3414b8b891f1a) (w 0x1f24038858e8afb 0x15f4414884906d6 0x194e109805b0c3e 0x5843f08c150fed)) (q (w 0x2294351865302c6 0x2124109857d1052 0x37a202dc05b0c3e 0x21a4433886b1352) (w 0xd541ac81788afb 0x194e2078cda8c3f 0x1ab63e988710d5a 0x215a46cc40f11b1)))) (q (q (q (w 0x20127bfc7f90246 0x1e3442a4f8d84b2 0x26a4434886b1092 0x3c40b18089197e) (w 0xce419d822b1b1a 0xb6c16f8295068e 0x5d4402818f1ab6 0x1e36184805b1f1a)) (q (w 0x32fe0c785bf12cd 0x15927c6c2950011 0x21827cdc19d0b82 0x21ac43388651f1e) (w 0x1f842a287f69f1f 0x1516435886710ca 0x218c30b858d1a49 0x1eac435886710ca))) (q (q (w 0x3e864348f9f915a 0x1f222a2cd530a89 0x58c48b8fa380e6 0x25d4434861f0a8a) (w 0x15163c6805b100a 0x20122b1c5631335 0x1e3602d861f9912 0x16fc2c145458a8a)) (q (w 0x245e1a18d748b07 0x19fc14b8805005e 0x1a8c60a87e09f4b 0x20a442487f7114a) (w 0x163c0478a9c9f4f 0x1f243f088630822 0x3e9c0b088291092 0x1e141b5853b10d6))))) (q (q (q (q (w 0x21a46a988ad0f42 0x34b2208c86510c2 0x33dc208458f811e 0x151402d8fa5100a) (w 0x3e642c6858e8823 0x1f243fb8863153a 0x1e14430853b10d6 0x21940af8163115a)) (q (w 0x33dc1ba841110d2 0x25d42a2805b100a 0x2a82208c05b100a 0xa5c47785bb1552) (w 0x1516486850b0cfe 0x2192208c78d0821 0x2244449458f910a 0x23023c6c86b0c2e))) (q (q (w 0x337c45f88ad01f2 0x21ac3f086171122 0x219c432886110d2 0x21943c688689127) (w 0x224c402478d90ce 0xa5c28589169127 0x24fe041893e9183 0x137429d8b0f0ec1)) (q (w 0x2024405880d100e 0x4f449f87ed1006 0x29d409a8501022a 0x240bd80c51aea) (w 0x2e246f082dd145e 0x23041a28ef11b9e 0x1d862088893052e 0x8aa3f6c34312bd)))) (q (q (q (w 0xce406288039506 0x5e2403c2db05be 0xd0c4038809831e 0x134a403c3450fda) (w 0x201c3b0480b8676 0x2036171878c900f 0xe1c5944807900e 0x201c14b89169127)) (q (w 0x1d863b08cf70a16 0xc2c6d382971f41 0x1382403c4110ec2 0x2014270c865110a) (w 0xc2c4038cf702c6 0x6e415147618ec2 0x26a44fd48079ab6 0x23c1238c1e9183))) (q (q (w 0x1f843e48855035a 0x57c1ac816102f2 0x19ac29d8a9d1182 0xd544d4408f8b1a) (w 0x19ac30a8db9011e 0x10442c68d2d13f6 0x1e143d5886b10c6 0x142c33d88ad0d7e)) (q (w 0x21944308fa10ec2 0x3e466f408f90d2 0x1e3424b8f850fc2 0x1d8420888051f1e) (w 0x3e6207cc08f19ee 0x20143b0c7f70106 0x3e604780f919ee 0x79c117480d901a)))))) (q (q (q (q (q (w 0x1d740bf8eb29183 0x188439086ef0d3a 0x193c27784a50946 0x1f844488aa503f6) (w 0x22b43d0886102f2 0x5fe71089a7116e 0x13be17185670be6 0x247c1998b111855)) (q (w 0xc0c27746219162 0x201407c83090616 0x2194047880d19ee 0x5d477740f990d6) (w 0x128c2ca8d2489df 0x185c18082f9094a 0x1e3443387e11f1e 0x3e40af88ad0f56))) (q (q (w 0x138217cc86b10ca 0x2192180c80502c2 0xc0c185830902fe 0x3e42b3830105c6) (w 0xbe467b88050be6 0x23e434886b011e 0x3e60478ab11f3d 0x3a520bfc24311b1)) (q (w 0x2aa462d42f98612 0x218a180cab1052e 0x201455888290906 0x120e26e8b0e8617) (w 0x23c07c83010615 0x23c4ba886b10ca 0x20a47bc8862811f 0xc2412c8d1c81f3)))) (q (q (q (w 0xc2e02b8a3e8603 0x5fa047c08f10d1 0x314722417f80e2 0x3cb424744a385ba) (w 0x128c1718a4b092e 0x17ec2fe841f04e6 0x185c28186a3137e 0x219c43188a514f2)) (q (w 0x2434435880510c2 0x218a251c08f0822 0x128c43444a5921a 0x2152251c08f15ea) (w 0x29ec13981231902 0x1fdc43181d713e6 0x2434402850b1052 0x128c04785450822))) (q (q (w 0x454503885489c3 0x1a8c06281571b0a 0x1f2403888a51156 0x201427081611052) (w 0x23c20884a30a8a 0x128e0968f808823 0x10460478af50821 0x1042270c06d1abd)) (q (w 0x13ba047c08f1912 0xd2404744118612 0xd6c7968f948a8b 0xd5c2a2880500b6) (w 0x2c645504595811e 0xcde13983368ddf 0x20141ae83750ec1 0x8b22cac08f0b2a))))) (q (q (q (q (w 0x10445f8475d9a52 0x1d8604785950a8a 0x3144148a690fed 0xc240c782df06ba) (w 0x2d8470d88a50d46 0x165467b87610a16 0x29ca2cac08f0a8a 0x39144024761818a)) (q (w 0x21540bd8cb68f1b 0x337c4728221018a 0x19ec35189490106 0x201441481d7114a) (w 0x128e2518eea901b 0x5843fb811b0669 0x248c498821d110a 0x3140ac86b70d76))) (q (q (w 0x128c42a843d0a4e 0x203433f8f870106 0x21947b3882903ae 0x14442a2880500b6) (w 0x16544ba808f0b2a 0x378202dc59515ea 0x2494775408f852a 0x15160c780568a4f)) (q (w 0x17c1178b2b1a21 0x23660428e66901b 0x18e04c806302cd 0x28a20a5c14b0131) (w 0x183a48bc297140a 0x2cc5c8491f88c6 0x33e45c4493f85c2 0xd4402a8179031e)))) (q (q (q (w 0xa5c0f68341069a 0xd040e686d6940b 0x2a0e07b8f6e945f 0x2aa62df81f11cbd) (w 0xd0258cc4390c1d 0x1342594c1ef052a 0x1b45c04b9189da 0x32de2df88d8983f)) (q (w 0x112c1c084591b11 0x33e60428dc48897 0x20f2594cb290011 0x344641d88411172) (w 0x2b52225c44b18f9 0x283c1c24ad585fa 0x34161e38d04941f 0x1512692cef51009))) (q (q (w 0x81437b454584ba 0x8b23d7c7af1a53 0x16ec12e8d2d831e 0x31b62cf8c6c9b0b) (w 0x3a426c4c90d1079 0x2cc5554dc58cee 0xeb41d881129557 0x156c01d83be8763)) (q (w 0x23ae0fe88ea9cbf 0x367a6dbc0af1b6d 0x10b47af4e678a06 0x3a560758a069d23) (w 0x1c141b788c30665 0x70413847138e26 0x8cc0e08cb084e3 0x7b41a048c38462)))))))))) (q (q (q (q (q (q (w 0x2c663188b189963 0x257c4a6c94d02f1 0x3bbe22086129d67 0xf442674f5f8532) (w 0x31fe0758c7e9ecf 0xf461e8813d09a5 0x29527b7c3af0739 0x9042e84f679ece)) (q (w 0x3e0628189c29ef3 0x3e161c1843b14a9 0xfa7c3c45914a9 0xfe2f783bf0386) (w 0x35827c7c54d1735 0x212c2a68e150372 0x3e562cd8ad29c2b 0x21fa4e7c9cf1021))) (q (q (w 0x217a7ccc6870d02 0x34f27cfc8791a7a 0x35ec2f648a7914e 0x16343418afe9f43) (w 0x1fcc41b883d108a 0x1a0c43e4aff907e 0x30dc4024fa58d02 0x12fa61bc06d0106)) (q (w 0x225c3a48fa9825a 0x1f840878a468e93 0x2ea2523c81710c6 0x1eac4fd4fab8246) (w 0x37aa7d6c683115a 0x3ebe0918deb898a 0x38c26f5c12d1bd5 0xe042794e979d2e)))) (q (q (q (w 0x75c7994fb186fe 0x13646f54fb38f8e 0x25127dac9291bd7 0x21c7b04945830a) (w 0x197c171836e9f6f 0x1e9e1f887a69f73 0x218a7dacfb510a9 0x2b6c3d448a7914e)) (q (w 0x34f43a88fbb8d7e 0x3ef609684d910c6 0x1eea7dfcfb509ee 0x19ea7e0c3f107ea) (w 0x1e9a7ddc12d1f76 0x13cc0bc83ed1d86 0x2ecc6a684630ab2 0x13da7e1c5b715be))) (q (q (w 0x3f1e7da8fc59f76 0x9941bc8f4b02f1 0xde62db87a704d6 0x183c17182731839) (w 0xde427984630cbe 0x1cc0658749083e 0x5840af87c90fc2 0x3f0c40b84f709b2)) (q (w 0x3ed47df8fc712fe 0x140558a8686f3 0xde61bc885492ff 0x21aa543c5591775) (w 0x3024336437986f2 0x110414e4c098666 0x19b430a8fb89e97 0x3efe05587369f73))))) (q (q (q (q (w 0x3d8e2c68f631a79 0x34f27e1c3131b4d 0x20fa496c9fb125a 0xde46f586830d0a) (w 0x196c28f860a9bd7 0x1a9419b860c9f8f 0x34f43bb87510a02 0x37aa19bc12d078e)) (q (w 0xde61bc8ae31f8a 0x321a3bbcfc70919 0xde442a4deb849e 0x3e64440437990d6) (w 0x3e5e7cb88649103 0x21527ccc5b71d59 0x3ef67da84f71f7a 0x8d440281cd165d))) (q (q (w 0x3e6464487c90b0a 0x1a0c43281610b6e 0x3ef41f688551f76 0x13dc27983f107ea) (w 0x3f167da837908be 0x21527e3c3c714c1 0x3f2e3518fc99dd6 0x2014041821d0dbe)) (q (w 0x3e667cc823504c2 0x215443286831f75 0x16140e68fb51f32 0x221c5fe83f51f7a) (w 0x19f427b8fb109e6 0x21ac1bc845f1f8a 0x25e4376883e86f3 0x1bb61ca88e289e7)))) (q (q (q (w 0x1fdc08781d71f55 0x43c56348e390c6 0x2ac309497990c6 0x25cc4bc4f9998f2) (w 0x2d624bcc4d914f2 0x13d27d8c59b0b6e 0x2dcc28483f516be 0xbbc17f80de96e7)) (q (w 0xdbc04f83c900fe 0x1c547d48ac711ca 0x19ec53889730d46 0x20e40968a79114a) (w 0x1364235898310d2 0xdfc5f943c990aa 0x3145da8fa897e7 0x2ed64528a810e9e))) (q (q (w 0x124a526ca4d0fed 0x23fc4b7851f020a 0x1ddc22081670626 0xf24315865b0d96) (w 0x59a3bbc32d06f2 0x110447f8fa98626 0x1ddc2858a9b0c1a 0xf245f9862b0d96)) (q (w 0x1cda3bbc32d06f2 0x142c6ac860d0882 0x1ddc5a785531952 0x18ac32d86cb065a) (w 0xd8a39bc3790792 0x286415b85b71356 0x18ac1968bf3143e 0x21523bbc6cb1562)))))) (q (q (q (q (w 0x2d3c65480c50e92 0x2ac46ac841f0eee 0x18ac32d84d90e6e 0x242a39bc3790792) (w 0x6a3a4c4871f7e 0xc8c1058205045a 0x3d4c29082b706c6 0x28f432d8fa90cfa)) (q (w 0x1dde19686cb0c56 0xabc0bc820b0f4d 0x287c5af860d09ea 0x1b2c5f987770a16) (w 0x1dde33e862b147a 0xcde431833710a9 0xd840bc4fa9900a 0x142c30682af1f6b))) (q (q (w 0x28f43bb8b4f0aa6 0xf24315865b0d96 0x3d023bbc73706f2 0x5e44d583ed1432) (w 0x1b2c5f98b73056e 0x286633e862b147a 0x20e4432868b1769 0x2d3c2ab83af10aa)) (q (w 0x1cdc3a487771432 0xf2431586cb0cb6 0x1cde1bc832d09b2 0x1d2626c8c891f51) (w 0x33ea3bbc4d9066d 0x25d433f8a9b1e96 0x260402d8777100a 0x1cdc3a48357065a)))) (q (q (q (w 0x25e23a4cbf306f2 0xd743a447779302 0x1e9a3a4c73706f2 0x25e62dc8c051ad6) (w 0x1d2250ccc931009 0x260452647498202 0x2dcc54d841f10aa 0x1d2426c890d17e6)) (q (w 0xde439b835d06f2 0x192c324802c8e93 0x14ac6bd85ea805b 0xa7405584910a3e) (w 0x13d451c8b190562 0x147e33e82610f4e 0x19c4319897909e9 0x25e640283370c62))) (q (w 0x147e19684d90a3e 0x142c63c897f0c25 0x147e5f9832d0a3e 0x1e9c507826112f1) (w 0x147c22d84f507e2 0xde433e873709b2 0x28fc74917e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,14966702233),(19,14564253847),(22,46525596582924153230980564185069527050),(23,16040878255),(24,46528334626506628647457288874960748550),(25,9187519004481060266153),(29,954875282531164297),(30,65289410679062857111486612),(31,40047821160975727666214591715507044486),(43,1071953480082833547),(45,1117014766332076160),(47,1094495120404078731),(49,515041091275998237371667669128),(71,968376736571383955),(90,139104932995265),(91,17833685210871661313736710),(96,1121528813870317752),(111,25993897478173524536410118),(121,9187577560622870315190),(124,70729023284838300075294767),(126,1089973376754573478),(127,138555110105300),(128,16645005533),(129,9335174024610325127337),(133,63475431626800710542344339),(134,1139547611231748280),(135,14630608971),(136,38688024556629534756249614),(139,9335137998015349399721),(152,9187550532425552830630),(153,120407060603014),(155,8966104026352293486731),(159,914332989407846546),(161,119859250954395),(162,3383607),(165,7674638254518985408648),(168,1734183115005513351182),(173,173174826385422),(184,222104838832168),(191,4612194984013112664081),(193,6789226075716680278030),(216,891425031574052344718489616454),(231,9664725018),(238,17531121683048928624328710),(251,1076485117055426698),(257,98967926169768),(286,106113140785178),(312,8855301948225745158288),(314,12081045672),(325,130845172359183),(337,599232499111769452597506064552),(340,36272091640008663909163026),(342,15385107005820423782420),(345,116560246309013),(348,9298280542513307254996),(364,824250001340702771),(380,8929264569304701395113),(384,1040437629077020841),(389,71939019191277631579668631),(394,828762948696744074),(403,1116998273120780440),(404,828762947891232815),(407,7505387856700126030729720984199195),(411,73753441168074368245784623),(444,1135040711592984635),(446,216059672625224),(459,8781690634857973473415),(468,124523196739434889154707464),(472,7416487435122425118868),(481,3357685765020355543046),(484,9150580475938783887419),(488,8191345281055344517259),(492,8634076146023963771018),(496,1630361895557636173),(498,183624683593798),(503,1071985919098724522),(511,1378133375638200343),(520,8929093428670369226921),(525,16107839632),(526,14295900304),(528,27506272503542194532073478),(533,3473536),(547,8966135553199758000274),(549,599232500440088165882096926854),(564,9335146994218279608473),(577,1032515441575166157706720682010),(592,136349643120727),(593,58829979476015),(594,16175054954),(598,119311441690777),(610,98414881103898),(611,9335174031210683580598),(624,1071984816164249615),(629,121510733349021),(631,8929061902373466005673),(633,136355549544577),(635,138553297944732),(636,8966117539351138853014),(642,4206317070399232901192),(655,337600488174583059794940480871838925422651),(659,173179188764719),(665,1089998668676251814),(674,8892402600856377434251),(675,4722929492202868973616),(689,5111781311226268831380319266767016),(690,74962256325246109491724454),(692,75264524673617020665036969),(698,139100771745960),(702,1135043461781340316),(705,1062978719843737770),(707,626468692609219500911581560987),(711,131953073455153),(713,114852565094406983399596124),(714,9150621010532977008768),(715,33853944816841031007174696),(722,1121530463204548777),(745,1288135606568878139),(746,563012083009585200),(783,16175054894),(784,1022612225890252600466632581146),(787,62476312257366017395436919340032163912),(797,9335169527061367455956),(798,623997043402050974995499638963),(808,62478827583202574600462077227852234808),(809,12322934004626560786446),(816,1121523865061097589),(829,3539072),(838,213856219643910),(839,13651153631026661179442),(840,216055242899462),(841,218254266155014),(842,213308745809960),(843,34456525915544702910005266),(844,222652312666118),(845,224851335921670),(846,224853617901608),(847,3449143),(848,4612194984014522097681),(849,3514655),(850,3547451),(851,38690238422652148918214738),(854,827018908129600988872463540271),(855,3449113),(856,3514649),(858,3383583),(862,8590147598),(863,3547423),(864,216057524879400),(865,218256548134952),(866,220455571390504),(867,3186983),(868,3186987),(869,1139547611231617208),(870,218258695880776),(872,3318099),(875,4722659243236857823246),(878,211692274780913678),(880,316946806048744545341571121166),(883,3186995),(886,8191322754810601742471),(887,8486331036855090684078),(888,34456525915544701768908806),(889,2434173912501107104681488659439663),(890,16624574905800796888285198),(891,1139543212648317098),(893,3547447),(894,4722659249284775821338),(895,70372704010266),(899,1425423),(900,1544791853705740358),(904,2176968032516785356826),(905,129361814882706616601763866),(906,3547457),(907,576491542320398358),(908,9335174031209609765079),(909,11677990934),(910,4722776358269995270214),(911,4722848424660730306640),(912,224306009833544),(913,1080990361923018823),(915,3023183),(918,2744448),(919,3514703),(921,3187027),(923,73450397984372782437761083),(925,3383639),(926,1544798451580813394),(927,3449175),(929,3514711),(931,8892402629997260972201),(932,614091709920439989178283515963),(935,3514715),(937,3431499767861029175324),(939,126455515504777),(940,126457260597391),(941,13208413754460270772294),(942,71939720181063231424790694),(944,10134487057),(945,1508763056686776390),(946,2941056),(953,3416427),(955,74962256307226212886601787),(956,2974031),(960,37480832969660159670714408),(961,576491542320398361),(963,576522881690099729),(964,43985431379982),(966,19194560534),(967,287236849347309189185243791398),(968,287236849716500806075570077743),(973,1049465169229701254),(975,1558304301049856059),(977,3449209),(978,9003105606939157643476),(979,1085498366912733360),(980,12953296912),(982,70377133670492),(983,9335137998015013798062),(985,576522881690370096),(986,3383631),(987,576529479565672540),(988,3440768),(989,74962293209729256948105416),(990,28723617905),(991,1053958323832209555),(1003,1116992773347090489),(1006,117657945169943),(1014,106115422888111),(1015,9150404801458388541468),(1018,1288149350664855574),(1025,6494042137350181486614),(1027,599232499111769452597506089134),(1028,824257699600760999),(1029,8191345281055143190707),(1030,601710798259604159010306146443),(1033,117659959230487),(1042,119857236893723),(1048,1360181098864492558),(1061,75264524642109965081100456),(1064,70730203930465924903460878),(1088,1135043461646393468),(1089,1094495120471548102),(1090,95667176218673),(1091,14832836817),(1092,2629919),(1093,21542158358),(1094,391857152744415249),(1095,2941231),(1096,136354877808745),(1097,999917878961037335),(1098,157788509052976),(1099,157236270161942),(1100,1085496717980573866),(1101,3088705),(1102,12482994203),(1103,1094503917638443206),(1104,3383599),(1105,13872496542763753201752),(1106,3506304),(1107,1053912687723634714),(1108,2351232),(1109,8590114830),(1110,3383424),(1111,101713416527937),(1112,3383611),(1113,3099395317540793450536),(1114,576527280542253112),(1115,3481959),(1116,4722884455657577693222),(1117,824256599686439062),(1118,100617260703894),(1119,544999334170386520),(1120,8781708621766947348622),(1121,71937986182618902122774670),(1122,74962256325246109491986630),(1123,8966117539901095993546),(1124,119311240405195),(1125,1139544862318485724),(1126,71334740879533037279838348),(1127,29058351118),(1128,70374851567630),(1129,1058448728514674830),(1130,11142297321521979711530),(1131,828762948495417479),(1132,8781708621766947119243),(1133,1441214007528063023),(1134,75264118642582117221253288),(1135,55617339787114704177422384),(1136,108205613165563492789141574),(1137,70730203930484069596880943),(1138,157236270161934),(1139,11142315338119512449038),(1140,1094477525801844870),(1141,282266651374322594358569009170),(1142,11437526296992653131814),(1143,76171477315281164759933111),(1144,999917328803635350),(1145,126457864577158),(1146,8892402629997260824749),(1147,1062978716488294539),(1148,1085496714558021771),(1149,216198623455821838),(1150,157233853964302),(1151,837771247731761298),(1152,10537345088),(1153,1139543212648366288),(1154,4722659243236857790478),(1155,216198623187353614),(1156,1121523864993988761),(1157,1139547611231568050),(1158,16175161566),(1159,576496489652731918),(1160,1121530463808848073),(1161,8633918497494601515146),(1162,3481935),(1163,73450729886136376067539078),(1164,93693927983656080322551830),(1165,31133049948863736691679246),(1166,224854087524358),(1167,1094496219781808306),(1168,190769227186202),(1169,3416379),(1170,2580767),(1171,10537107514),(1172,16913006721),(1173,102814874558598),(1174,4612194984015327617050),(1175,8781690611216795689130),(1176,3481903),(1177,1292563332980850710),(1178,1292563883072208918),(1179,2810143),(1180,396364600662245398),(1181,1292580925569687590),(1182,8486326530506415587462),(1183,8929174493463661822102),(1184,8590467128),(1185,8590467120),(1186,4722830383870988599310),(1187,4722830383871055749134),(1188,3547439),(1189,2810191),(1190,71937727887666724293689483),(1191,1040432131183337622),(1192,139103053766856),(1193,3416445),(1194,1121530462063755417),(1195,9187573042176412975271),(1196,136343804387383),(1197,136352328237113),(1198,1121496924475826326),(1199,106114953126063),(1200,213310893555784),(1201,842269349062525062),(1202,842267148361449518),(1203,8781708627814328426662),(1204,1062978718233223343),(1205,9335052420824927125704),(1206,2176963526167573512214),(1207,1139547611231699122),(1208,1094504467595583658),(1209,3416411),(1210,15503966383),(1211,1139547611231748312),(1213,2744607),(1214,157785287868430),(1215,69521204589670402100715667),(1216,16644964481),(1217,16644571265),(1218,1085494517078286505),(1219,481935743770664974),(1220,463919145969459214),(1221,539802914745270831757384581259),(1222,4722884447410435317786),(1223,1040432130981970062),(1224,8781492448434473517195),(1225,13208413754460270542886),(1226,128650578813027),(1227,14631010331),(1228,72846562326922064265871494),(1229,74962293218737005958398120),(1230,71938207534540587382702222),(1231,1035930179346415643),(1232,576509136654090262),(1233,842274297670213779),(1234,1085498366644265136),(1235,3481969),(1236,138553096110173),(1237,130857655943341),(1238,1414189110826229786),(1239,3449203),(1240,1135037413930442924),(1241,76171219038350535755694252),(1242,10469466139),(1243,986406530055766216),(1244,3099395317538511470598),(1245,1918659564040838266886),(1246,32340684347767820887670790),(1247,3416435),(1248,11142315338119445266446),(1249,35063091988392191936053318),(1250,9150639008432972570679),(1251,4243016879570600378390),(1252,71939720181062681064751242),(1253,9664061455),(1254,3947868971642804027406),(1255,9150449851754151936057),(1256,138550948733084),(1257,13208332681418425950255),(1258,3121467),(1259,1071985919098314891),(1260,9298262516566905512115),(1261,1071985919098216587),(1262,589328978649876424613101191302),(1263,8191345281055680061587),(1264,3481963),(1265,139104060407989),(1266,130853629173902),(1267,1414193508872806426),(1268,837755298705260571),(1269,1103514963975757970),(1270,8781438401940410212494),(1271,35063092006408789468790858),(1272,8006792252681929171110),(1273,576519580135342127),(1274,8781695141208057757735),(1275,3691829382131362203385991015104562),(1276,7416487435123968778406),(1277,1711436585461702748),(1278,1085496717980688557),(1279,1094495120404332698),(1280,13577366650333239574576),(1281,3449191),(1282,9335146978823103701131),(1283,1094495120403939478),(1284,8191327264455261339783),(1285,999917328870744214),(1286,999919527894032538),(1288,134704738697353),(1289,8191340776356541169818),(1290,119311240364231),(1291,1116998273120706712),(1292,128654537875499),(1293,8634112159971199967296),(1294,136903694680169),(1295,9187577558973267247304),(1296,16443080872),(1297,1914089222441615402),(1298,1914056233065988110),(1299,69955552220664109067963232467118645286),(1300,1094477526070509718),(1301,136905573728361),(1302,1094477526070542490),(1303,463043377573878745002741719054),(1304,139104060383445),(1305,1121530462131003561),(1306,981886983817609243),(1307,9335110969269954388122),(1308,133605831188693),(1309,1121530462063894697),(1310,136905573990569),(1311,118209782145162),(1312,98416760938634),(1313,1094498968359362743),(1314,828762948898070675),(1315,70730204047610645324718139),(1316,32438948700174),(1317,563016481593032760),(1318,5755960662333325983803),(1319,1071983718934585510),(1320,1099011915513651410),(1321,157783878352922),(1322,8634076146574324023500),(1323,20871036942),(1324,252231819058135054),(1325,15906275496),(1326,175930249584696),(1327,1135037413930541228),(1328,13356005721448725102666),(1329,9187564047074940551344),(1330,1085498363892015185),(1331,1558304301117038621),(1332,157234122432534),(1333,8590319642),(1334,9335124487216131956941),(1335,1099011914909311159),(1336,8590147606),(1337,8590114833),(1338,8966176068551893532811),(1339,1085494518957400233),(1340,3408000),(1341,70372703944730),(1342,5111783787106347190441999697535145),(1343,70377133736044),(1344,70374851567638),(1345,74961592138866218083991577),(1346,576517383058546710),(1347,1121528812863414441),(1348,100616656593031),(1349,576517933821083735),(1350,9187577559523492823249),(1351,1049439880529387670),(1352,576509136654090295),(1353,183632468197446),(1354,576493191252230170),(1355,999917878962176135),(1356,10537345040),(1357,8486502191785355919560),(1358,563012083009781840),(1359,623996742240588306150480822446),(1360,8486331036855090659496),(1361,157236001693722),(1362,4722911480553876947000),(1363,824256049930616982),(1364,1058470171944280203),(1365,116010826260627),(1366,9187550532427432263849),(1367,1121529913046130869),(1368,15772475614),(1369,1396163716999209010),(1370,8781695141208057888968),(1371,1121530463808970968),(1372,1121502422369616022),(1373,1139547611231781084),(1374,7018491221147943374168108472688666),(1375,119857237680263),(1376,1080992019110371495),(1377,623997044361407791257462669479),(1378,1121529911972389045),(1379,1558296054712582203),(1380,9298276039463033012434),(1381,8892389112049741201553),(1382,43985162944529),(1383,8191340772507713495179),(1384,1139544312226996437),(1385,8781713157805590659276),(1386,11806492734451232350225),(1387,1504258906229702730),(1388,1121528814205984976),(1389,19193348113),(1390,101167352135815),(1391,1121530462130938039),(1392,16107184193),(1393,16107184253),(1394,76473524208164645364777099),(1395,172627285393437),(1396,1540287703315832914),(1397,19193315345),(1398,569508638730345755353794609199),(1399,1288079527045947421),(1400,133605831123122),(1401,40686628061198),(1402,16175128798),(1403,76171219038350535755956428),(1404,1292583126337929242),(1405,9335151511563212128460),(1406,1842129483595890698),(1407,623994323983066653078063677499),(1408,9187573055923462799573),(1409,1558314197728321565),(1410,70373106712624),(1411,576519582350270493),(1412,119861331779735),(1413,576510784042360857),(1414,186368428949510),(1415,1032515441575166157706788298778),(1416,134156726722611),(1417,43985431379985),(1418,4722911482202137485337),(1419,62127373238289),(1420,1139544310817661106),(1421,106113408557071),(1422,8965959893569615552647),(1423,70372435378201),(1424,70372703838222),(1425,136902151184556),(1426,91284451747277604525563918),(1427,9298240007917839073450),(1428,71031291808897980798419078),(1429,8781442908838840983698),(1430,1666466560019808338),(1431,3357573160184586780689),(1432,198463056855046),(1433,1878064824006230098),(1434,70374851321870),(1435,8590147601),(1436,34760602292582301121052759),(1437,1288135606568181777),(1438,70374582853646),(1439,76473745650166570851860680),(1440,9335174027361318961352),(1441,999920078252826699),(1442,999917878961135639),(1443,8892402629447505019053),(1444,3039579),(1445,999917328870269063),(1446,8781713157805590683853),(1447,139103053611165),(1448,8929066404873044705419),(1449,73148203422957272563351750),(1450,1085494518957662409),(1451,9187550532427432255689),(1452,1085498367919333552),(1453,128107668996300),(1454,1094503917571096749),(1455,1139544311555875029),(1456,1139544311555612853),(1457,1040432130579177622),(1458,1085496717980950733),(1459,999917324843294791),(1460,15973703895),(1461,8670960626972128403595),(1462,11678179456),(1463,9187564043225643098295),(1464,1071983720075436198),(1465,626471110792954175489398464668),(1466,8929066404872709161106),(1467,1139543212648243404),(1468,1540347076943732806),(1469,1071985919098462378),(1470,9298244509318174679241),(1471,1666466566462398514),(1472,10134487054),(1473,9335169527061703000269),(1474,599233709365912283561411625098),(1475,599233709365916789913845137612),(1476,1094477526137757862),(1477,32038452888361113923944458),(1478,589329584920792334981152489639),(1479,1139544862318362829),(1480,9335052420824926757018),(1481,1540294300318351379),(1482,75264524673627467636146349),(1483,136903762043084),(1484,1099011913835569335),(1485,8781695141208057913558),(1486,136903761952921),(1487,9298280542513911234761),(1488,12416549032),(1489,1139541013624946888),(1490,1121523865061171353),(1491,1139547610493149365),(1492,3394610777814538207258),(1493,1090000867967975594),(1494,576524531696156754),(1495,842273746773524627),(1496,21543215118),(1497,1121529912375042229),(1498,65289927250924771679625275),(1499,138554908754132),(1500,10402922518),(1501,1121523865061089449),(1502,1121523315305275561),(1503,9335174030111171870889),(1504,119311374540951),(1505,1139547609419407541),(1506,12618090917005437370455),(1507,1094498968963309715),(1508,9335174031210750632136),(1509,1085495067303846033),(1510,157233853972505),(1511,1067475172176052429),(1512,76473745663681218024734920),(1513,8191340771957957787802),(1514,1121529911972421813),(1515,76473745663681217957617864),(1516,73450729886136926427529384),(1517,9187573052624927908041),(1518,819738705199775883),(1519,76473745663680668939780273),(1520,623997044324505297010300420268),(1521,29059407886),(1522,1121515068766748853),(1523,9335174029561080512725),(1524,9187564044322335940742),(1525,1139547611365736648),(1526,134702188298408),(1527,139101174333608),(1528,16980123816),(1529,121510666248348),(1530,1842034374364004401),(1531,13208413748962376736809),(1532,157236001693710),(1533,34456489031063754745643026),(1534,121510599155912),(1535,1121529913046376658),(1536,1121529913046393045),(1537,102266796662930),(1538,1085497268072095913),(1539,1094477525197996179),(1540,7708093149182888026352109174087706),(1541,13355924648406880313355),(1542,74962256325246109492125894),(1543,1121523315305160857),(1544,8966189605742276354218),(1545,86747216783386328040857614),(1546,1288077326143430681),(1547,9335174031760506552529),(1548,508965587872096273),(1549,616567590478459443214514765992),(1550,252231819058159630),(1551,10134610048),(1552,76473745654669620723523789),(1553,1121523865061171369),(1554,1135041812513890484),(1555,76171514204269013099806900),(1556,136904768422069),(1557,12765561280206010277917),(1558,931005870027791523546487750760),(1559,116009685147786),(1560,157236001628185),(1561,1058448728716075162),(1562,481935743770640398),(1563,1071962825327517711),(1564,1441220608355999797),(1565,1747432393037717551),(1566,222657211752454),(1567,1441222253865246745),(1568,1819489987075645487),(1569,102816485294234),(1570,133605831155925),(1571,8781442908838572466311),(1572,1094503917571219669),(1573,8892402596458196713614),(1574,34457448275268036261675048),(1575,999920078253801619),(1576,8781695141208057569449),(1577,8670987650769452613770),(1578,1121529913046163637),(1579,1040428282691272873),(1580,106115422847144),(1581,12953542824),(1582,1085498367919390893),(1583,157236269916174),(1584,977399328853729337),(1585,9335052420824927109274),(1586,134702188167317),(1587,1896072624640639014),(1588,8191340772507713200275),(1589,9003105606939157668054),(1590,9150670557278186627245),(1591,13356577678601401155658),(1592,114912589840528),(1593,1135012671227568284),(1594,6899906535768877908119),(1595,98416425255046),(1596,8966135548799832473746),(1597,14020102025498824892461),(1598,8486502191235264069766),(1599,69521425968616432762773638),(1600,1094498968963571890),(1601,1094498968963571893),(1602,73450582456316567458594962),(1603,8389140528),(1604,16175055023),(1605,70428415436174596618125454),(1606,1040432681274695830),(1607,8892402627794479456427),(1608,70729023428980979499384970),(1609,128646820257835),(1610,128655343083563),(1611,73147133372170714242826386),(1612,1135039063399309484),(1613,1040449725651321031),(1614,599232499111764944048062873734),(1615,13873068499916429254744),(1616,31131758528153741401669642),(1617,13651113095330943262802),(1618,576487143736950822),(1619,11437499272096421175334),(1620,1049460773398061206),(1621,1360113478899384337),(1622,16443654365),(1623,8670987649669068832938),(1624,842270998598467723),(1625,138554573168844),(1626,1071983720074961031),(1627,1058442681200550027),(1628,1441231054186225711),(1629,1139547611231699154),(1630,8781690634855624401031),(1631,8670811988390934077609),(1632,9187577548526832779416),(1633,130873009199293903900368938),(1634,126447528566823),(1635,134154512908402),(1636,71939794188743396533059756),(1637,9187564047074940698790),(1638,8634058074443668545626),(1639,7505115550093248009750285254524978),(1640,9335174031210079281335),(1641,9187564047075276095689),(1642,824256600088977543),(1643,1085464278964977830),(1644,1121515618656845980),(1645,1504258906229702670),(1646,13577380161131920097297),(1647,8590319638),(1648,216198623187353617),(1649,126456051392551),(1650,102816283992218),(1651,1116998273120755879),(1652,8781690634858845749382),(1653,8966189605742343676070),(1654,1071958427885191337),(1655,139104597278893),(1656,71937949244090909535092874),(1657,9335169526511208620205),(1658,1139539913509036205),(1659,15772401839),(1660,1085463728873414795),(1662,833266548525547670),(1663,1139543212648366256),(1664,1504261105521393678),(1665,73450730043779953600913542),(1666,1504311684130103310),(1667,968374537145409671),(1668,8670987648018593210506),(1669,1058473471284658342),(1670,16175194339),(1671,8486321992267675230262),(1672,599233709660938544266187636774),(1673,8781708649256550097071),(1674,8781708627814932406441),(1675,67103352950441142543122578),(1676,8781442908838773792903),(1677,6494042137350181625991),(1678,1040432681274704047),(1679,8228076619823022727334),(1680,1085496717980590253),(1681,9187577558973266985127),(1682,95666102296635),(1683,1067475718978773158),(1684,1139543212648317101),(1685,8781704123665549222057),(1686,8781474434586324058281),(1687,134705611301043),(1688,1139543212648267957),(1689,1121528814205984944),(1690,132506923385005),(1691,8228225256203448934566),(1692,1121530463204679849),(1693,1139547610761887925),(1694,1558304301117038618),(1695,132505379938449),(1696,4908912643605202259445476209877192),(1697,13355929156955920621615),(1698,1094503917571219657),(1699,9187550532427431927977),(1700,616566079173800141666003640499),(1701,16913465473),(1702,1121523865061171383),(1703,4908912643605091443856000754811030),(1704,134704335896755),(1705,136353804386393),(1706,1103483076057931942),(1707,9039854957905986379926),(1708,8597218688323234226386),(1709,8929061902373466046630),(1710,15828256725347812728861),(1711,1071984816164249742),(1712,76171514199768713148104873),(1713,9187577554022981533865),(1714,1044952773643403353),(1715,1040430481714544807),(1716,8634098642579275219111),(1717,1085473625149415592),(1718,119311374590104),(1719,175930249584688),(1720,68727597858924),(1721,562985691509047338),(1722,9298276039463032750258),(1723,73146875099735434166681735),(1724,13208386729564038815782),(1725,71939831077705953421156518),(1726,75264635363083714307678375),(1727,13208337187767973240879),(1728,1071953480081793039),(1729,119860794843274),(1730,1085468127255675049),(1731,8486502191231237406803),(1732,1085489568872742976),(1733,74962293209700666021634215),(1734,101167351849095),(1735,75264635363083714307678358),(1736,8781442908837834277003),(1737,8929296117045168758982),(1738,9003105614086855344295),(1739,9664602193),(1740,1121523862846480534),(1741,76171182144862937689718954),(1742,9150639029324163661929),(1743,1630361895557619754),(1744,981870491076845706),(1745,8892389086209204658342),(1746,128103306305670),(1747,968375087236792473),(1748,9298212957725321977899),(1749,73450729886136926427553966),(1750,842273747646120104),(1751,1135041812513841332),(1752,9298249016208954138736),(1753,9150404784419448447030),(1754,113643749955257346237980728),(1755,133605830647955),(1756,1099011914909573335),(1757,1094495120471548039),(1758,224852074258438),(1759,8929246551057766998185),(1760,8670969634171383144587),(1761,13208332681419566800943),(1762,9335137999663945965744),(1763,6899906535768945041562),(1764,8670811983992216232071),(1765,842270998262898835),(1766,842274297670353043),(1767,1094477526137757831),(1768,6899911046515666509959),(1769,1139547609755197624),(1770,136903225057464),(1771,8781492450084345192587),(1772,8781474434036232470663),(1773,1071952930192801931),(1774,8670987630975357599883),(1775,76171182144862937689759914),(1776,968375087236792467),(1777,1040432681274720431),(1778,8523238036351483216022),(1779,71939609680763665520074886),(1780,68727597850716),(1781,68727060570129),(1782,76473450479737343095160976),(1783,76171514204269011489185972),(1784,9187568552321285021865),(1785,8671010152272834715817),(1786,71939166783244619765596315),(1787,626472924476808980763803721880),(1788,9298280542513306992820),(1789,9298280542513239957673),(1790,62476251402708055010567876863376916520),(1791,11437499272096421175318),(1792,1121498024323219628),(1793,136901614297260),(1794,1004423126850265222),(1795,70373710807054),(1796,3039360),(1797,576524531696025650),(1798,824254950418882710),(1799,70374851567633),(1800,869296445190471852),(1801,8892199934474763706503),(1802,5111783787106347402141422176354478),(1803,1288149350664855566),(1804,287236849716500806075570118703),(1805,139101174399144),(1806,1094502817254269082),(1807,1094495120404390089),(1808,28455182449),(1809,102816418168989),(1810,183623408468015),(1811,1396163716999208998),(1812,1288061932712206361),(1813,8781447412438468468878),(1814,1441222257086570543),(1815,1855553422804656175),(1816,1441222253865263129),(1817,11437247068317056942099),(1818,94911671576630320557309996),(1819,1121502422369714342),(1820,118207768879242),(1821,1121523315305357481),(1822,134703060787329),(1823,139104664068210),(1824,136905640812658),(1825,26391433494550),(1826,19193520150),(1827,28790087702),(1828,10200997911),(1829,623997044324505296460544606380),(1830,222654258888719),(1831,122610243788823),(1832,109412398870107956040917039),(1833,837769598330101899),(1834,69521425950599285541626006),(1835,8781442908838773768327),(1836,157233317101585),(1837,297140974715081595626671513649),(1838,98967926202513),(1839,4888595568657767060404891605606545),(1840,1040432681274515591),(1841,6863017558368784269427),(1842,9298276039463033053394),(1843,13355960682153648021546),(1844,1094498966614499475),(1845,1914089222441812010),(1846,8523413698179507732623),(1847,213858971246598),(1848,1121530463808970936),(1849,5111783787106347402141972267663531),(1850,4612203994514123972650),(1851,1085466478122492072),(1852,8892402629446632841386),(1853,9187573055923462774873),(1854,70374851567666),(1855,1657386792259166225),(1856,1071953480082833423),(1857,4827792911429812183138106617438374),(1858,265735469504053262),(1859,1121529912375124149),(1860,213858702778378),(1861,12416188481),(1862,66524816007216),(1863,576522879072682001),(1864,34759827421229969580310534),(1865,1049465169229701263),(1866,8966104026351018393747),(1867,576496490122526745),(1868,1085464278963937319),(1869,921139219441970303187357696050),(1870,1121523864255791257),(1871,6899906536868456636566),(1872,576523978181894170),(1873,97315369525304),(1874,1418666321905950745),(1875,157233853874183),(1876,68727060570159),(1877,891425031574052344718489354278),(1878,8892402621749917253808),(1879,576519580135317530),(1880,111225898334040836727963696),(1881,71938207521027039251513483),(1882,9335174031210683621558),(1883,11142099159290017587238),(1884,950361788171845811),(1885,1085497268340654256),(1886,1139543212648169648),(1887,73451025250240728497700998),(1888,8781713157803979694253),(1889,1071985917487882413),(1890,9187564047073665196177),(1891,1414189110826254383),(1892,132503232192657),(1893,777460801234050365134383431720),(1894,1085473075192242328),(1895,623997044361407791257462661287),(1896,626472924403067052012930293960),(1897,824242854582894726),(1898,626472924366146514227314466984),(1899,9335147005214604058805),(1900,1085494517279621265),(1901,7583834159),(1902,1121523314298642585),(1903,576519582752784426),(1904,1010267275345448851108805279782),(1905,7261399777570449922909246547361830),(1906,12282405030),(1907,1612345848116297801),(1908,8892402629994106716329),(1909,157236270161967),(1910,2398310943704054120463),(1911,1094498968694833299),(1912,106115288719532),(1913,409860004905345066),(1914,70374851567663),(1915,8781708622316568699019),(1916,75264524651099022461124785),(1917,1080983767806246939),(1918,8781438404139701903502),(1919,238052857880624),(1920,70373106638865),(1921,8228076619823022727303),(1922,8781492448434943303822),(1923,157236001693743),(1924,1094507216642916530),(1925,166029410254886),(1926,166029477404714),(1927,14314966166514163875880),(1928,130853494702126),(1929,9187451442788792991913),(1930,136905372786861),(1931,8781474434036165386382),(1932,8966135552650069295255),(1933,8892402629997260775591),(1934,8228072111824878878862),(1935,1139547609419391129),(1936,76473745663672971553325268),(1937,1121530462130831532),(1938,16980074664),(1939,6491118844266153752437046743785486),(1940,76473745663672971553079447),(1941,837769592356388891),(1942,10134487087),(1943,200662080110598),(1944,136905573605465),(1945,576496489585786897),(1946,1121528812863299737),(1947,828762948696539183),(1948,8892402614602017669289),(1949,5132066194291335560398244335222953),(1950,8781713157805120503947),(1951,9335174016363987919017),(1953,1094492919233421465),(1954,601709892007997355495731306630),(1955,1040455773703315625),(1956,15705260107),(1958,111829881506892948957519927),(1959,9298244511517399384240),(1960,8707921672963121168558),(1961,9003105606937009922230),(1962,9003105606937009897652),(1963,1121524414548639913),(1964,626472924366146531820909822121),(1965,1121529913448792245),(1966,990912328102002771),(1967,1094498968694874259),(1968,1094475326778589318),(1969,316950433269073898224441057306),(1970,128105185681579),(1971,8634076146574324023435),(1972,108203104088588605979025455),(1973,157244793782286),(1974,106115422912680),(1975,128108541304966),(1976,157234122432526),(1977,76473745663680668939780263),(1978,8855491099955487432747),(1979,623994626362167588360891498665),(1980,111225898279994892218802223),(1981,76171219038350535688724649),(1982,172629432950834),(1983,8486484144393913065499),(1984,35063092001903540909523014),(1985,5111783787408652625982233968566452),(1986,8966171584196203208917),(1987,70730351792736862870347980),(1988,70372703985693),(1989,1040437629345521831),(1990,842273747645841542),(1991,75264524673637914204905686),(1992,130304208887976),(1993,76473745672675222737191064),(1994,76473450493254742402875596),(1995,131957099831405),(1996,8966135548799832473751),(1997,74962256293718160435437736),(1998,360326457056272401),(1999,104581381609640741120475162),(2000,596759038655833440422230089894),(2001,1179663),(2002,136355549028477),(2003,963872585308897408),(2005,3394610777814538207261),(2006,68727060914268),(2007,73446966471072129072193565),(2008,1139543212648112304),(2009,539785383180780344018467250223),(2010,139100301885597),(2011,73448995856160250357997706),(2012,940931153109909575861313175617),(2013,869281048335966267),(2015,102266997989527),(2016,74962293205222907937661128),(2017,1121514516997619865),(2019,13356005721448725102683),(2020,157244792987695),(2021,235859874373679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570574,get4 s2570574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c641ab897f0539 0x2dcc7e084f508b6 0xde439b832d0a3e 0x2f343f0451f97e6) (w 0x1a8c11e812d102e 0x21544c0812d114a 0xde228fc7370a3e 0x147e39b851f06ba)) (q (w 0x28e4285830117e1 0x19f413087a709ea 0x201408083368603 0xc061bc84d90602) (w 0x215219bc6a30fe9 0x31419b87051efa 0x33fc18481bf05be 0x2c641378bf104e6))) (q (q (w 0x166c3dd84f5083a 0xde41808b731f82 0x1ddc42a430197e6 0x317c0148c36866f) (w 0x2cdc35f839d0f92 0x26043fb867b176a 0x2fcc33e84d9025a 0x147c180833716e6)) (q (w 0x21543a483790e6e 0xc061bc873706ba 0xc043158a3d17e1 0x3f02180c3790e6e) (w 0x3eaa19bcbf316e6 0x1fdc50c851f821e 0x1d2626c8c8910c6 0x12dc3d382610035)))) (q (q (q (w 0x1d2433e8bf309ea 0xd741e4830108be 0x1d263bb83790792 0x1dde5bb84f1066d) (w 0x182c31385011dcd 0x185422987a11406 0x107c45f88ad0f72 0x2934430889107ba)) (q (w 0x17cc26c8b7309ea 0x21a422f84970cce 0x1d243bb88651302 0xf241ae83790602) (w 0x25d21e4c85506f2 0x25bc307850b08f6 0x1a94402833304e6 0x34f45d4875103ae))) (q (q (w 0x218c3fb810f0246 0x2c4425f46278c56 0x18823a4c12d1efa 0x136431347778246) (w 0x215418083c906f2 0xf242558379169e 0x357438246278602 0x73415883350c1e)) (q (w 0x15642c289ab02f2 0x48c31589030b6e 0xe2c29e83a892f3 0x2fd407d87210816) (w 0x2194570837106de 0x51c05d80bd12f2 0x48c310870b0d66 0x1f843fb88611072))))) (q (q (q (q (w 0x2ee257862b092e 0x2f609189211855 0x1adc49189730e91 0x3a1207dc8051f92) (w 0x205c0e6806d0196 0x16fc68f85851abe 0x2f7c7b980fb19ee 0x5e4091831d021a)) (q (w 0xd6c05a87e10fee 0x12bc05d83570c56 0xfc41fa83ed10aa 0x13645b984f507ba) (w 0xc041e4837908be 0xf242558b4f0c4e 0x1c6a05dc3790602 0x282448b40fb8196))) (q (q (w 0x1f5c1b741479452 0xde617f87de8603 0x21e21d4cfa51101 0x2f321e4c80114ce) (w 0x156446e4621823a 0x6143e046279a9a 0x251440846b38f96 0x3dda38dc0831076)) (q (w 0x247a3a4c5b902e6 0x53427b488188b6 0x24860cf8c46923f 0x6844bcc0ed1451) (w 0x2ee05d88289413 0x65c507c4871451 0xd2c7114a4d9732 0x17040c9813094cf)))) (q (q (q (w 0xe640cf85368263 0x17046a3419f8b82 0x2c467cb886a95c3 0x1f9c5d4c0cb1c89) (w 0x23f43ec4bb5903a 0xfd41f6896891fb 0x289e1778a26979b 0x30de22d845f1535)) (q (w 0x118e22d84631731 0x311e43781851039 0x3c32571cae310d5 0x24d47224cfb8482) (w 0x1fdc58388629a8f 0x2c1e26c88551306 0x351a6aecb73123d 0x6145134e858196))) (q (q (w 0x236c43088910e1e 0x1c3e432886905de 0x201419b88171306 0x247c61b8cf709ea) (w 0x289e5f98b071aba 0x10741eb826311b1 0x1eee2cd87bb12d2 0x13d43dd801b02cd)) (q (w 0x247c33e8bf3066e 0x234c3ac8490866f 0x23b4165817b018a 0xbbc1b7870b028a) (w 0x2c6422f827310d2 0x247c5e684f508b6 0x1c3c402414597e6 0xcdc40b8983028a)))))) (q (q (q (q (q (w 0x2c1c6ae80bb144e 0x3a143f041459072 0xae043802a866f 0x3c3222dc1851d09) (w 0x2ea387c70b1142 0x51648f814506a6 0x218440b8185066d 0x2ec1a48144866f)) (q (w 0x7045ef4145923e 0x219460c87c88eb3 0x1eee42a87f710c6 0xc6448f85750175) (w 0x59c25786cb147a 0x51648f81450c56 0x22862db85590bd1 0x247c05d83490289))) (q (q (w 0x51648f80bb06a6 0x59a080c10114dd 0x36540bc8b89061e 0x247c33a834d06a2) (w 0x51405d867f052e 0x406285810091b3 0x23660a280bb11b2 0xd342ba86751499)) (q (w 0x2ec48f88d90202 0x247c05d8353028a 0x904041890e8203 0x51c062883910ca) (w 0x51e40284f3096e 0x369c279c30f02f1 0x13d45e681471e86 0x118c14b8bf316e6)))) (q (q (q (w 0x40448f890d06a2 0x2ec1a981450176 0x65448b4147923e 0x7cc0bc8a3f1452) (w 0xfb45e68585069a 0x118c5b984f507ea 0x19f448f814506a2 0x40405d814706a6)) (q (w 0x2ec48f8349123e 0x1b2c58482dc8203 0xa5c5cc83511c06 0x51408080bb0c56) (w 0x9cc37e40bb923e 0x67464682e105c6 0x36b415b82dc8203 0x33b416f414582f2))) (q (q (w 0x51e33e8145031e 0x376a1fac01f1bb1 0x33449c44638cfa 0x247e117880491b3) (w 0x2f9249cc5591845 0x309c49c4a27862e 0x2d40ba8559063a 0x1c263848472949b)) (q (w 0x203a583c29102f1 0x61437a4aed95da 0x2c261328b948deb 0x2446315891117a1) (w 0x1d8e1c687630809 0x1bc25b9c9731605 0x18b451e4b9580fe 0x24de49b84789733))))) (q (q (q (q (w 0x209c41689870fe1 0x2a8415882a2930f 0x840d44bcd91ba 0x335c749822e97bf) (w 0x55444b89e897cb 0xd146f88c5893d3 0x30660e688fa97e7 0x194a611c17b1d55)) (q (w 0x2ccc35b4c2780e6 0x224e44984029667 0xb8c11a8d1d1009 0x30de1b88e2d06de) (w 0x197a6aec0c515d5 0xb7a6aac3071aaa 0x1e2c0bd86bf1aba 0x35760418cdd0dc2))) (q (q (w 0x8aa147c28f1bc1 0x31d60f6813d18ea 0x15826cac4d913f5 0x13f463f4ca99952) (w 0x312e2dd8c4a98ff 0x2e5a09cc1391b8d 0x2a1c2f58be10b4e 0x37660b985590622)) (q (w 0x376e001800701e1 0x3a1622880a31371 0x3172531c5b914c5 0x18d455b4c5d8b52) (w 0x3b9e35181549d27 0x3c3638a89491e4d 0x10a6c8c0071b21 0x1d542714f278776)))) (q (q (q (w 0x1cee39d847489c7 0x5aa3aac08913c9 0x2147824f41810e 0x372e14a8dca9e97) (w 0x375a7bbc9730985 0x3e9633e846305a2 0xcfe14a833f1709 0x36b41168ef70465)) (q (w 0x3bde2df81ed05ae 0x2d263008b490985 0xb727d4cd7d0455 0x252c5e24fab8622) (w 0x1c64365494b99b6 0xc1416e4bc59e52 0x3ef609d84fe9e53 0xadc4f188870cbd))) (q (q (w 0x88c4c54fc18576 0xadc7728315044a 0x10a466342238562 0xb0423a4225883e) (w 0x1a9439f836d0666 0x30ac3a8874b0e2a 0x6c1118817044a 0x136411a88491982)) (q (w 0x1fdc42a81230562 0x88e15b865f092e 0xb742868581148d 0x88c4aa84810176) (w 0x374c5fe838507ee 0x215415b82b10cbe 0x25445a7882902f2 0x19e47928c5d09b2))))))) (q (q (q (q (q (q (w 0x334c56c89290bda 0x219433e85e90ab2 0x88e4c188390d16 0x1564111863704e9) (w 0x260c33e85ed0bd2 0x20e434588651252 0x198c6ea84b48447 0x17ac12e81c10036)) (q (w 0x20a2112c67d0ab2 0xd441c687f71f3a 0x260c2a6886106c2 0x101c34588651252) (w 0x20e43e488490446 0xfdc10585ea87ef 0x20e434588650cfa 0x10542098b4087ef))) (q (q (w 0x24a47e089828e97 0x116c4304bfd8446 0xb7c29a881718c2 0x8943f0848108fe) (w 0x18d4402801b0cc6 0x305c0dc825d0382 0x219433e85590bd6 0x6c0b542258d16)) (q (w 0x8940bc825708b7 0x24a431a8d3f17fa 0x1a2c43282231306 0x43c2004c2b9072) (w 0x26ac35d8863122a 0x2d643fb8c7118be 0x21540398c2b06c2 0x34fc3e483f709fa)))) (q (q (q (w 0x1a2c432867d0c6a 0x88c1128179080e 0x20e45fe89831252 0x20140368c4a87ef) (w 0x1bdc43188e3186a 0x13fc09187370a1a 0x371441487f710aa 0x3c541b084d9110e)) (q (w 0x19e4102820b06a2 0x2ff4112817907ee 0x20e434588650446 0x88e49489830cfa) (w 0xe1c1c6853510c1 0xa2c1b642258cfa 0x1bec48a82cd0806 0x11dc3a287410e2a))) (q (q (w 0x125c203867d044a 0x205c06781bb05c6 0x16a415b81790622 0x2e5c42485e30cba) (w 0x169c5468b9d0fc2 0x24a441c868b10ca 0x88c33989830446 0x16942f742259252)) (q (w 0x5e21b6c67d0ab2 0xfde5ce8f351e3e 0x236239bc2b70cbd 0xe341af8829136a) (w 0xadc7388861069a 0x1cdc24b8b971092 0x169c1fb87e11c7a 0x88c34588650b52))))) (q (q (q (q (w 0x26d641c89831252 0x1d424b89891091 0x198c3e484ab10c2 0xe14287852f100a) (w 0x6e412e81c104da 0xdb42f786350c56 0x19f44da81790ab2 0xfdc3f082250b36)) (q (w 0x1a2c43285a90b4e 0x260c49482231072 0x8965ce8f348447 0x1cda1b6c4290985) (w 0x140c43b43f78c6e 0x2a367978598936b 0xf5a5fec2230cfd 0x79c6254c2b87da))) (q (q (w 0x323c6254cd382f2 0x25f45754c8f84ae 0x1a2c41c497d80e6 0x1bcc40b4f2f90ca) (w 0x3e76430886310ce 0x2f27e0cf251251 0x2f643387f70852 0x197a7e2c5591f81)) (q (w 0x219a7e6ca3d1742 0x75c430856f0a06 0x5e27e7c82910c6 0x3f4649489e318ba) (w 0x19927e9c281105d 0x2bd27eace3d0632 0x380c7ce4fd78446 0x2e5c27888e29c07)))) (q (q (q (w 0x136442a89831252 0x10bc1428b4891c7 0x76c0e98a8c885f 0x4be097842e9693) (w 0x1ec007842d1661 0x239c10d84730362 0x1dd44a4873f1406 0x19040eb8fcf0ef6)) (q (w 0xcb479785c51306 0xe3443188670a06 0x18ac635400f90c2 0x24a442a8b3910ce) (w 0x10be4248983092e 0x19c63158671170d 0x2cc0bc831111fd 0x24a44b7860b055e))) (q (q (w 0xb8c70188e79306 0x17144c186410cba 0x201468685b70b72 0x23fe4148f2f0b76) (w 0x3cbc2db8677170d 0x27da635c2231252 0x182c5378273083e 0x23fc1718c6b12de)) (q (w 0x88c2d486710cba 0x16dc4c184971252 0x21241c685bb1a1a 0x27de79785b910c2) (w 0x16964c185a51f81 0x16943158675170d 0x16dc4c189290446 0x82c47f4c6b9e5e)))))) (q (q (q (q (q (w 0x20a4007862b1c07 0x27dc2f8823518d6 0xee42558849085e 0x24a41bf83810742) (w 0x21846868983092e 0x20142db88630b72 0x3e7978bfd0b76 0x19e467785d911fd)) (q (w 0xe86797892912a2 0x10bc5cb88e3171d 0x34344c189290742 0x16dc43185b910c2) (w 0x20a479785bb100a 0x9cc37788168743 0x169c70c87910be2 0x195432c838510ce))) (q (q (w 0xe8430a86350c56 0x21844c189291052 0x20142db88630b72 0x3c7978bfd0b76) (w 0x2041c589b88743 0x86c10f851b03b2 0x1dd421289491406 0xf1c2b689ef0ef6)) (q (w 0x2c4de45d98a06 0x20c00481ad11f6 0x244c79281150276 0x176442a895107a2) (w 0x218c111828304ee 0x8d449483dd0b6e 0x20142dc8861030a 0x15b2005cf2f0b76)))) (q (q (q (w 0x278410f851b07fa 0x1e5c3c98949116e 0x205c0c2800b0bfa 0x140c2dd88050dde) (w 0x16dc43185b910c2 0x202a005c2351e5e 0xf041e3885512a2 0x17f43c989e10ada)) (q (w 0x140c2f8800b04e6 0x19641c288670b4e 0x185431a862b0caa 0x21844c189290446) (w 0x2ff42db88630b72 0x2e1d0800f1e5e 0x169679785df0b49 0x3cbc4c18fc50be1))) (q (q (w 0x10bc22f8f868bb3 0x17642d38b97070a 0x3c1d0800b0b4a 0x34344c189290446) (w 0x16dc43185b910c2 0x2f2005cf2f17fa 0x75c47188491e42 0x13c4274882910aa)) (q (w 0x19e42ec838509b2 0x260c2f886550772 0x20142db88631a1a 0x162c5188f2f0b76) (w 0x3e4948bfd0016 0x3cbc2ef85a51c05 0x614140878e817b 0xe8440388168743))))) (q (q (q (q (w 0x8d4402882903ae 0x117e43088670a06 0x1e5c4a489cb0439 0x3cbc1398ec90bfa) (w 0x12ac4b544f1846a 0xf0442a841f1092 0x15cc6cf85fb1b86 0x1b6c3b989bf1406)) (q (w 0x205c0c2821b0db2 0x201411184f10dde 0x18dc30a82350b76 0x18ac43385030cb2) (w 0x260c494800f017a 0x16dc43185b910c2 0x2122278cf2f17fa 0xf9c0408b971236))) (q (q (w 0x9dc3c089bd07ba 0x199c2fd85fd014a 0x219c28182350b8a 0x205c40281d110c2) (w 0x13c41a88179035a 0x1854315865908be 0x16e42dd85b710c6 0x3c05e86371e5e)) (q (w 0x24a44c18bfd0016 0x25244e5821e8017 0x5e4136800b0f2e 0x218440b8351030a) (w 0x196422f8235100a 0x24a44c186370c56 0x218c00780bd0c2a 0x3cbc2dc85bb0b6e)))) (q (q (q (w 0x272c592400b97fa 0x17f43cb89490d7e 0x2c37782731d92 0x18ac32c88670a06) (w 0x8d405e86150c6e 0x21844318805001e 0x2ff42dc85b70b76 0x2e79789831252)) (q (w 0x2c79785e117f9 0x219c4a58854801f 0x34cc55d874b10c2 0x101c79789831252) (w 0x2f67c788608103 0x1dcc2b68501085e 0x21541e384010e52 0x104c5bb8863080e))) (q (q (w 0x2042ed858b1252 0x260c69f84a71092 0x3cbc24b8887001e 0x11645bb8a550016) (w 0x24a41118d3f0826 0x20600588871e5e 0x140c2fd88cf0f2d 0x218c20f81150c2a)) (q (w 0x2d942678bd30cf2 0x10641f98c710446 0x3cbc20e8bd110ce 0x15ca1f3c9831252) (w 0xf1c0eb84010ef2 0x20a43d788630a06 0x10be1098f2f1252 0x12bc217835302d9)))))))) (q (q (q (q (q (q (q (w 0xf9c42a894b1092 0x219c69988610a1a 0x107420c8bd107e6 0x125c494800f0102) (w 0x221c2038f2f1306 0x2f2007c00b0766 0x125c2c585db1672 0x215443184a71092)) (q (w 0x221c2098b7714aa 0x118430588670446 0x3cbc0058d3f08b2 0x34fc51889291306) (w 0x20679789290016 0x2ddc0408fd70a15 0x3c4e580818826 0x3e0058f2f1252))) (q (q (w 0x3cbc00580811251 0x97469d81788103 0x3cbc4c1892904ae 0x2f461085ea817b) (w 0x16ec040841907e6 0x221c1d9800f100a 0x24a44c18f2f0016 0x3e74687d28017)) (q (w 0x11ca040c7d7139d 0x147428540bd8e7a 0x10be066897c82db 0x2adc22fcd590cb5) (w 0x147600383d689e3 0xf9a2d2c00b0cb5 0x17ac2dd88051396 0x82c28688610be2)))) (q (q (q (w 0xdfc2748bcb1e2a 0x24a44c1800b12ee 0x177e33a865a8bb3 0x18d4222cd410889) (w 0x239c36545e18cf2 0x1ca64c1800b1252 0xfac1f688a11fa1 0x24a42db85811f2a)) (q (w 0xe1c4fa473d9306 0x22dc3b681b08f1f 0xe9c1e2879306fa 0x2f44f785fb0c92) (w 0x2f6281838d1386 0x318c1e081150f11 0x20c30f41b1899e 0x177a324cf2f0446))) (q (q (w 0x13a427283850aae 0x24a40058f2f1306 0x36c47888488bbf 0x88c0c28d47018a) (w 0x1f4e4c18dd505c6 0x2baa217c38d085d 0x1234062841f1666 0x1f8421788490926)) (q (w 0x140c3e988170626 0x218c2dd8861100a 0x88c7d885eb1a66 0xeac494897710ce) (w 0x1f2432d86151baa 0x3cbc2ab8407082a 0x2e1a217c00b1306 0xdfc1c08911121a))))) (q (q (q (q (w 0x260c2ef89290446 0xe123e9cf2f0016 0x5e431a85a90bb2 0x2a1c4948ba70cb6) (w 0x1766797800b1306 0x2184286874b07cd 0x2f5c2ec854d0bc6 0x260c79787d30362)) (q (w 0x24a42ef82230c92 0x18ac4f541b1880e 0x218462784cf156e 0x24542008cdb0782) (w 0x6c440b8bf90d76 0x3cbc0058223080e 0x177c49486491306 0x169c33841b188d6))) (q (q (w 0x3a4c2a68ad91206 0x2d0c20243e7956e 0x1aec39f891508f2 0x178e5fc80db0d72) (w 0x318c1e0811515e5 0x166c7684671899e 0x1da45f184d28e97 0x140c3b185150782)) (q (w 0x219c286874b10c6 0x176429c867117ae 0xe342f188170fa6 0x11ac0d883e710c2) (w 0x19244c18f2f0016 0x6c649485df0446 0x195c0bc83510545 0xe142d38b8f13c6)))) (q (q (q (w 0x15346ac843717ae 0x2c54385df0bb2 0x88c4c18f2f1912 0x10bc2f843e79252) (w 0x2e9c0bc85a90416 0x2c54383e70aae 0x212449489831e5e 0xf0420243e78362)) (q (w 0x45424984d3070e 0x24540ac8157018a 0x10be3cb87930d7e 0x2c4948cef1e45) (w 0x1766005865f056e 0x5e44308bbf1329 0x24a4111835115ea 0x178e4c18f2f0016))) (q (q (w 0x19c652c8b450bfd 0xc8420f89df1a2d 0xd442f181790bf6 0xb8c33882811052) (w 0x192421783e7102e 0x18dc30a82230016 0x21242ec862b10ce 0x260c49485df0362)) (q (w 0x107c651886287cf 0x3564430850d0e96 0x3cbc33180c10aae 0x88c0058649085e) (w 0x176431588670c2a 0x24a42ef81b11092 0x205a0d8c3e71306 0x2c543864917f2)))))) (q (q (q (q (q (w 0x3d221f3c9831e5e 0x336c20284071206 0xe341f386bb122a 0x15640d886491252) (w 0x143a1f3c9831e5e 0x25dc2dc8aad177e 0xf9c430442f8ab2 0x3cbc4c1842f1092)) (q (w 0x10121f3c9290016 0x32c1e3815912f6 0xe1c42a881710c6 0x18d41908b530fc2) (w 0xf9c5df8a3d0cc6 0x2a1c0d886490446 0x2c797855912ee 0x24a21f3c9291306))) (q (q (w 0xf9c4948fb506be 0x15cc1f08b488bb3 0x1dcc1c8812f0ada 0x1adc61a8af30a06) (w 0x1ca470b812d10ce 0x218c2858829078e 0x5dc71e8d31069a 0x19242e289290cce)) (q (w 0x21842ec81b110aa 0x4be4c18f2f0a9a 0x1d8c42485e11535 0x1cf443183c70a06) (w 0x16a455d88670a1a 0x1534430812f02f2 0x24a411185390aae 0x19244c18f2f0016)))) (q (q (q (w 0x4be0d8885507ce 0x130c2148b531091 0x21541118af3070e 0x2c097897710ce) (w 0x1adc4b989291306 0x6c42ec899702ae 0x34d443142238c92 0x18d411183c1078e)) (q (w 0x3cbc49485a90cf2 0x88e0d888551306 0x20a417182811839 0xd3433287e1102e) (w 0x5e471e8fd5174e 0x4bc4bb88670446 0x19244c1800b1252 0x16944c1412f87ce))) (q (q (w 0xf044d58fcc8447 0x218c4b985b70982 0x265c0ab8c350d6e 0x24a41118557169e) (w 0x19244c18f2f0016 0x4bc26c81b110aa 0x2e09789290cea 0x2ee4268412f9156)) (q (w 0x88e1b788388363 0x27a441343e78016 0x265c74b44c18fea 0x2c41c88170fc2) (w 0x130645484c08b4b 0x17662c083eb15a5 0x347a2efce090bf9 0x178e18885e1831e))))) (q (q (q (q (w 0x3bf226ec4dd1f5d 0x257c118463783ce 0x19f460846498cfa 0x19c63a184788ccb) (w 0x1012394c00b1149 0x11c6397815308e2 0x183a39ec67d1a91 0x2dea3a5c2bb0562)) (q (w 0x198a3b1c67d03ce 0x8b23e9c2df1782 0x10aa2f3c5e70a42 0x16e42f747f59446) (w 0x119406148078aa2 0x202e15b8c2888cb 0xe6a18bc3171eb5 0x6c25a439b8046))) (q (q (w 0x16343418a7e9143 0x90438788da91c7 0x239e7b9822c8e1f 0x23c61178bdf0459) (w 0xa823b2c7650a2d 0xf3c4b442a18166 0x148433148fb8b42 0x14c41d5839a91ff)) (q (w 0x15440c988070462 0xafc755439b8b76 0x39c461280c08a63 0x1fd61e387f49223) (w 0x17c2489cd3f0bdd 0x81444c49299a7e 0x252e4de82209133 0x12400681d31375)))) (q (q (q (w 0x1a8c5388157066a 0x12653c8923114a 0x25ae20584090e41 0x1eda4bec1c10405) (w 0x142462947b78c2e 0x133c09f84d09307 0x133e02a822a827f 0x5124e1c18f1e49)) (q (w 0x22bc16e4145831e 0x2c4e1887f0676 0x22be0a28345107e 0xb741398ecf199d) (w 0x26bc38a836f05c6 0x14342c187b90cf6 0x2c41f88af145a 0x5141a28211040a))) (q (q (w 0xea20a2c9c3033a 0xb7a457c00b061a 0x2c1b749c3828a 0x33b413a49cf907e) (w 0x16a4f4c2b7045a 0x22b438589cf061a 0x273e4f4867d05c6 0x273c0058349115d)) (q (w 0x347c1a28e10939f 0x27a44c0805a93d3 0x2ae40a2828d12be 0xf8c3c049e9828a) (w 0x27d6005894093df 0xb8c4f489f7907e 0x5160a282e11386 0x270e18482e313ed))))))) (q (q (q (q (q (q (w 0x5e24f4c0550681 0xc0c4fb49c39386 0x273a4e1c2e31386 0x51416a89c303c6) (w 0x29c24e1c2db05ab 0x63c62d89cf8016 0x3141a081151386 0xd241d449c3828a)) (q (w 0x1b463a43a98b2a 0x250c45583d9046a 0x107c1a989cf1df6 0x1ee44d78601199e) (w 0x21bc2818145018a 0x2c43d85bf10ea 0x19f42e083a9107e 0x270c14b833b04e6))) (q (q (w 0x2c487883e8753 0x8b4036823512be 0xa3416b83a90466 0xea60a280c51386) (w 0x23c79287a10ca1 0x240c782ff115a 0xc5456e82db0fce 0x2c19c887d05aa)) (q (w 0x23e1d481ed107e 0x674617850b1485 0x16560f681ef1712 0x78c04783431339) (w 0xea40a282d50b2a 0x23c11382da811f 0x23e1d482d50672 0x23c114833905b5)))) (q (q (q (w 0x1452047c2d50752 0x2a145018497143a 0x89e1c685030f72 0xa5c5c48c2f0c25) (w 0xbc437822710f6 0xb540a280c50b82 0x372c00443a9811e 0xb540a28dcf0b2a)) (q (w 0x67465e8ce88b2b 0x514062822710de 0x143c235808f05aa 0x21d41d4859510f6) (w 0xea60a28a3f109e 0x7bc6e583f50011 0xea22cac1450b7e 0x35f21d4c5950016))) (q (q (w 0xb6c0c785959442 0x23c1a2814518ee 0xce4115465185aa 0xb6c146890f92be) (w 0x5143288025003e 0x29e200fc3a905aa 0x2c0c42d43a98016 0x36bc68f87fd1ece)) (q (w 0xd244af834710fe 0x1e544df874f0752 0x377443a85030bfa 0x21ec00f886f0a1a) (w 0x185416d828d04e6 0x194616a8b89195a 0x1e565de80270261 0x4bc1a3810702c9))))) (q (q (q (q (w 0x714115806d010a 0x1e54328865f0cba 0x7c0f68145018a 0x200a328c2d5011e) (w 0x36b41a2820b0016 0x7b40a280c50ca2 0x194616a82db003e 0xb5c00f81ed13d1)) (q (w 0x1ada43dc651028a 0xd440aa887f16e6 0x216c15d87fd02f2 0x35f443a8115026a) (w 0x8bc2df834118ea 0x7b404782d5018a 0x63c0a282d7003e 0x222a3fec87b0ca2))) (q (q (w 0x8d41a08371022a 0x7c0f680c50ffa 0x2c328814505ae 0xd142ca401f907e) (w 0x23c328818f003e 0xbbc411401f85aa 0xfa42cb408f9066 0x205c4ad82ca828b)) (q (w 0x16560af87e085ab 0x1946108867714bd 0x2c3fec35b1a95 0x5cc2d4899a90f7) (w 0x26761408a949117 0x56a4e1c92515cd 0x15820adcae70236 0x115c31249cf8772)))) (q (q (q (w 0x22b43d587ad0cd6 0xec1d980988c4b 0x2dc199403b870a 0x29c40ab80d700f2) (w 0x2c33d86a50d7e 0x53c19949e986d6 0x1c5c7378f0e93ef 0x1a9405b89f714e2)) (q (w 0x27de1b5800b0cf6 0x27da0a2c2010289 0x250a50ec07900fe 0x122511c36b0016) (w 0x55406889e902de 0xdac005867b0d7e 0x2c0d9836e82df 0x1efc1ec49e986d6))) (q (q (w 0x44a3dfc0070276 0x7144814037806e 0xbb408849039d7a 0x8bc0dc88d28223) (w 0x44a52cc1ef0b7e 0x1646c140918122 0x36c49b8bf894bf 0x131626282dc926f)) (q (w 0x29fe6d28c8b0131 0x22aa54ac8871d59 0xd2403680c515c6 0xa347b682971be2) (w 0x2ae40058c1e9573 0xe041dc863c95b3 0xa3414b8df90ac2 0x361473b8cd68c7b)))))) (q (q (q (q (q (w 0x16fc6894af3851a 0x177e28185de964b 0x2372599c00b1e59 0x3c5c0b548dd9be2) (w 0x3c0c32483f50406 0x3946c682d7051a 0x2ce6169867d1f1a 0x218442489890fc1)) (q (w 0x2d0e59988049313 0x337a5a2c00b19bd 0x2fcc1a48b4995c6 0x201414b80c5168a) (w 0x7140bc4b399672 0x2d4e1a48ae2969f 0x5e24cac99510c1 0x33024fec55913fa))) (q (q (w 0x116432f49d993b2 0x6c2224cdaf0892 0xd244ec844915c6 0xa5414b8b3317e6) (w 0x39416980c5051a 0x6c659c8f8d01da 0x234c4af833f0455 0xb5c402828d052e)) (q (w 0x3e3407682d31b1a 0x2e1219fc1b11672 0x31414a82971772 0x234c0058b3901da) (w 0xb5c0d8833f100a 0x6c61698f8d1b1a 0x219c424822710c5 0x234c33f85c110c2)))) (q (q (q (w 0x3140058b33100a 0x3b41698d8d05ae 0x89e14b8b391f1a 0x212442a89971319) (w 0x2b8c1a389a910ce 0x2fcc0d882970692 0x3e3411380ed052e 0x89e0b98f248363)) (q (w 0x1f343e885df0f95 0x2c136812f00e2 0x104c2f8433f816a 0x42450880410b4e) (w 0x2012020c1cb0776 0x1854020825d067e 0x5e42ac8a870cba 0xa3414b8273044e))) (q (q (w 0x6c400182d7018a 0x7b4579404185a6 0x89e2dc8cca8213 0xb5c14b850f0082) (w 0xf4c5bb80c08083 0x1bdc2cd8bab0a1a 0x6c414b804103e6 0x2e74078404185a6)) (q (w 0x23745a1433f972e 0x6c416b81091222 0xa3416982970082 0x21945888f788083) (w 0x2cfa084c00b1072 0x19544508cc10706 0xcfc65683d08777 0x5e40e286630cba))))) (q (q (q (q (w 0x13f456c8c750416 0xc1468295052e 0x1eea1e8c2d30362 0x71412d8df906a6) (w 0x10414b820b02f2 0x7b4115828d05a6 0xf44209c2d70362 0x4c428643d195b2)) (q (w 0x33dc77b8ddd0916 0xf440d882d7052e 0xa540d8800301e2 0x243c40243d1900a) (w 0x112616b828d1572 0x263c11581c50c79 0xa3414b8df915b2 0x7b402082d705a6))) (q (q (w 0x19f450647d18362 0x37740f682330826 0xcec79287950a1a 0xb5c0d882970fa2) (w 0x16402983f88677 0x27ac65686730676 0x198c32e841b067e 0xa5414b81c504b6)) (q (w 0xf4407480410006 0x1f440d882d31e4a 0xb5c0628803100a 0x20140d881ed0016) (w 0x30d442d40538892 0x30d442a41b190ea 0x2d2219dc08310c6 0xf460208053018a)))) (q (q (q (w 0x33a4209c48b0a6d 0x90442244498cfa 0x13f4078479590fe 0x38bc41c47d18036) (w 0x21940058e450d6a 0x14c06283d10692 0x25ec71240418082 0x365c43240539c8a)) (q (w 0x4f409a89a887a3 0x200e1208eb0826b 0x23763f387e50fd6 0x214c42788031099) (w 0x19f40f98b269007 0xb7c48881a6909b 0xc442ac8df8909f 0xc34711816690a7))) (q (q (w 0xc429884f0626 0x213e14682970082 0x51c711834502d1 0x214c42781ed19f2) (w 0x213e020828d052e 0x118c7d2819d1585 0xa3414b81ed028e 0x380416f490f8082)) (q (w 0x3b3a488c041051a 0x2444168897b9bca 0x422488c041052e 0x2c3c5cf0d0f16) (w 0x6c24c6c0830482 0x26a44c68efb0106 0x6c46e41b189fa 0x2c0d888031862))))))))) (q (q (q (q (q (q (q (q (w 0x1e1441c86bf100a 0x2c29c88ad0cf6 0xa3414b8df90082 0x37e4290884d068a) (w 0xa3414b82d1034e 0x24441a781730006 0x88a0d8c84f121e 0xb8c111c8ad0e16)) (q (w 0x6c416f830d115e 0x37e20d8c041109e 0x25ec16f48038a42 0xa5c0bc831110a6) (w 0x2122427c041051a 0x13f4429ccdf019a 0x23763f0857d115f 0x19f40bc82591a59))) (q (q (w 0x2374402428d851a 0xce41a3828d0036 0xd246a58345052e 0x23760f78582851b) (w 0xd141a4884f0519 0x243e1a18808851b 0x73401d806d0db9 0x5941bf8dcd00d6)) (q (w 0xd1c25a80f11bb6 0x2eec32e84810c5a 0x5d40df81b91bf2 0x5ec56e880518b2) (w 0x243c00d82dd018a 0xc341468e37068a 0x20c36e49118692 0xd246a58b6c92f7)))) (q (q (q (w 0xb6c1a28911121e 0x3db2146c28d05ba 0xa3614683090606 0x244633e8b690175) (w 0x9640c783091a3d 0x27661488f28931b 0x362a4f5cd4b1149 0x2846324822f0412)) (q (w 0x59466d8fc31091 0x2ae603684070126 0x2ae42f687bd10c9 0x248c48a8ae704e6) (w 0x3dc435b86bb0d46 0x21ac3fb886100da 0xd6468e821113ca 0x94c33e830d06b6))) (q (q (w 0x2c8255cc28d1052 0xd643fb89e500da 0x260414688290cfa 0x2cf44244ad99572) (w 0x16543fb4add89fa 0x1a8c4558f71019a 0x16561468829114a 0x94c0bb867d1421)) (q (w 0x21243fe85949423 0x2b64508806d09fa 0x234441445959572 0x2154508806d051a) (w 0x2ae456c859510f6 0x229456f8d4a8b2b 0xd5415d8165020e 0x1f2457586a306ae))))) (q (q (q (q (w 0x3142ca898d02f2 0x236424b8ade9423 0x2124538838d1a96 0x8bc0428009051e) (w 0x1adc4918335039a 0xaec430811b14d2 0x3c0c68e87f70fc2 0x97c0b0816306ae)) (q (w 0xa34414867d1422 0x16544c681790606 0xac416e428f818a 0x26340bc8303051e) (w 0x22845dd428f8b2a 0x16d40df837f0706 0x3c4055856905b6 0xc34147801b0cfa))) (q (q (w 0xdfc4d285b481e3 0x19746f7862d096a 0x3c416f81bf1776 0x5e4147801b0cfa) (w 0x1c44e640f1861a 0x165643188290f92 0x19746f786051ea2 0xb7c139817b037e)) (q (w 0xa3414788051f56 0x1d843e448d9861a 0x15a44c6cae30ec3 0x58433e80f111b2) (w 0xc34146836702f2 0x26364c682de81e3 0x58407881950ad2 0x5e4146867d06ce)))) (q (q (q (w 0x9ac4c640f1861a 0x5e407881b904d2 0x5843b040f1861a 0x12045438ae306ce) (w 0x9a614680f102f2 0x1f240e68885165d 0x366c414886510aa 0xa3c402867d0b5e)) (q (w 0x58446c8dd9051a 0x19746f7860506ce 0x3eac16f81bf0372 0x19f407884fd04d2) (w 0x3c61868179051a 0x40c0dc87591ab5 0x30544928f7c84d3 0x1f8442487f710aa))) (q (q (w 0x2aec2bb84d51052 0x15741dd8a410c12 0x4346ed8df71982 0x356c13984810c56) (w 0xa3c00d8e3705be 0x5e405a835d1e7e 0xeee078830d051a 0x594035808b0075)) (q (w 0x12d41bf835d1bb6 0xa3c00d828d1e7e 0x172c66187968077 0x26542fe81d713e6) (w 0x218443388630f22 0xa3c402882910ca 0x3eac2bbc273051a 0xc3408180b50076)))))) (q (q (q (q (q (w 0x15dc49e403b851a 0x36fc7a8803b0902 0x3dcc30a86350ce6 0x9a41dd81951a46) (w 0x3c405a8f3f0206 0xc34146828f02f2 0x6c1ac81648077 0x56c3fb40f1851e)) (q (w 0x20c06680f102c2 0x1f8440284fd1092 0xa34414828f0036 0x4b4293833281e3) (w 0x201441480f110aa 0x3382078c28d051e 0x200a081c7c9110a 0x26b44318f5112e2))) (q (q (w 0x46c53486b71246 0x1fdc1ad82050422 0x20a4402810302c2 0x5cc5508865051a) (w 0x31416d817b051e 0xec078827305ba 0x1a8c7b840f1861a 0x9cc57387050106)) (q (w 0xd6478a87f71542 0xa34402882901e2 0xec0b9830d051e 0x2b744548fc88077) (w 0x6c3f088290106 0x31426240f1900a 0xec4c080f08207 0x29da078c28d051e)))) (q (q (q (w 0x19ea134c2f90a12 0x9a40bc83bb8ffa 0x20a40788c1310c6 0xec61886bf0106) (w 0x6c3f0828d100a 0x9a627e8849051e 0x1afc13483bb1de1 0x354c3f089891862)) (q (w 0x20c27e88490036 0x9a614788050076 0x33fa1ddc87b1149 0x75c16d8863037e) (w 0x2744199833504e6 0xeec778817902c2 0x1a8c09680f104de 0x215477586b71246))) (q (q (w 0x2014414803b04d2 0x27aa078c28d051e 0x3bac351816506ba 0x20a400d826910aa) (w 0xa3c402803b01e2 0x304c77540f1851a 0x20a442a88630106 0xc0c147828d100a)) (q (w 0xd5c078426981e2 0x13160ba8c1a8777 0x5d42628e711799 0x349441444c58606) (w 0x352c42a828f051a 0xa3c07882bb098a 0x3c2134c2690776 0x214c3f044c58576))))) (q (q (q (q (w 0x6c13484fd100a 0x125c4c44527851e 0x13146a58e7115be 0x3c413484fd0606) (w 0x9a6293828f0036 0x9a2181ca191051 0x3c4402808306ae 0xd5c5714269851e)) (q (w 0x20f2293c26901e2 0x173c3ca82410b1a 0x36822bbc00b0bae 0x16be2e0894f1bae) (w 0xc8a2e5c2551009 0x18b45808e710962 0x5cc0bb85b91d8a 0x1d6620784028963))) (q (q (w 0x39c23b0c1bb1741 0x33c23c8c3070c5e 0x17046748003196a 0x269425a4795833a) (w 0x16e473880c108c2 0xd140c78dac8ffb 0x1d72401c2df05ba 0x241a429c179031e)) (q (w 0x29a243dc865110a 0x2b0471b48d99386 0x241e1488e87062e 0x24f65508f1502f1) (w 0x29c24c6cd4b00b5 0x243c16d41038206 0xc341a288030082 0x10602082de9007)))) (q (q (q (w 0x2c724e1c30d1c6e 0x8146e549eb8042 0x28b410287609423 0x28440fb8a428ec3) (w 0x7de0038dcb015a 0xa5c16e876105c1 0xbc29489168ec3 0x7dc17087611b6e)) (q (w 0x21020fbc297000a 0x2c41e883b0bbe 0x295422e8b868a53 0x13a45c145df9706) (w 0x2e0c4db8a549083 0xac0b449b792a2 0x28462dd85ee8057 0x1f32020c04105b5))) (q (q (w 0x90411f88751252 0x24a61c68b788f9b 0x102508c5591421 0x134a50cc1950622) (w 0x10ec30747d18fa2 0x378c00d4a418c62 0x149e293800a9573 0x231a2a2c5bb0a89)) (q (w 0x16f467548c789fa 0x2b662dc8f7a9583 0x31fa522c3051489 0x1a2c7164add800a) (w 0x24862e0892095e7 0x314258ec5b71cf1 0xdfc3764b218b82 0x1a263448ad48ddb))))))) (q (q (q (q (q (q (w 0x161a46ec21111b9 0xc742b44587879e 0x189e5b786268ad3 0x2f92353c6830d4d) (w 0x2cc4bf4ad58b76 0x179e2dc85e692ff 0x3e82597c3811cbd 0x1a2c61b4b338b76)) (q (w 0xe6e12e839a8d17 0x21523e6c2350f99 0x2c1b84a47948e 0x1ad43858b3986d6) (w 0x16fc1174b3d82b2 0x5cc2b44b3f83de 0x1a1e3438aa48ad3 0x3e52552c00b1a21))) (q (q (w 0x1a043db4b498b6e 0x1a1634287ac8d03 0x20323dbc3071da9 0x1054597480d800e) (w 0x2cbe2dc8e14882b 0x1c6a5b9c6831ec5 0x22540ab471b8016 0x36ea44ac071047e)) (q (w 0x12c44d84b77895e 0x24da258cd3314c6 0x1cea49bc38d00e6 0x27b239dc70b092e) (w 0x4f465849b180da 0x2de612d816893db 0x12325bdc2351d01 0x1914384448d8c06)))) (q (q (q (w 0x11342c580bd0c86 0x177c5c389950cf2 0x21841c685c510c6 0x219c6a588411092) (w 0x17c41e08a92817b 0x4542ad81950fa2 0xcd40bc82db05ba 0x1a941ad837506ee)) (q (w 0x11363a089150e8a 0x1a9457281150669 0x2423c8745089a 0xb6c16e80c5032a) (w 0x19cc1ad837502f2 0x21841c6841f0c0e 0xf2226cc8915ea 0x11e424b8d53018a))) (q (q (w 0x5e4382874308e6 0xdd41c283310186 0x2e3c139835d06b6 0x3224181844d0c1a) (w 0x2f421d8b61178e 0x21841c6841f1052 0x352c486850b1092 0x1c1201ecaf500b6)) (q (w 0x1fdc09183351f96 0xd241ae88290606 0x26344868c89100a 0xefa05ec85504d2) (w 0x11f424485db037a 0x19fc07e855b0c76 0xf44db84371a9e 0xd2457a884114aa))))) (q (q (q (q (w 0xd5c1ad817906ea 0xf207ec5271302 0x3f45e3813f087a 0xd741a48af50a16) (w 0x260448685271302 0xeec02d403d8a4e 0x3e9a01ec03d01fb 0x3c414783550036)) (q (w 0x352c4c684fd051a 0x1adc70b403d807a 0x15f40418291161e 0x21ac41488550246) (w 0x20141aa89a90fee 0x263414680f1051e 0x2f44c043bb9a96 0xf601e83bb01fa))) (q (q (w 0x3f205ec2691911 0x22bc27b40fd9302 0xd5400d87e101fa 0x16c078828f100a) (w 0x3f6434803d1302 0x3f413483571319 0x9a41a4898c8777 0xeec70d444d81fa)) (q (w 0xeee07e8269131a 0x145a244c51f10a9 0x4843f083c5005a 0xcd459d84010a06) (w 0x1a8c39780c510ce 0x183449186af1406 0x1b6436d86df05ba 0x1d42ca822104e6)))) (q (q (q (w 0x34fc0e587c902f6 0x156c2f88407076e 0x1fdc24484e512a2 0x9ac1ae86510cea) (w 0xc0c43183bb0612 0x113448688290a16 0x2bd443080bd100a 0x3f4134805b131a)) (q (w 0xb6434803d09b2 0xf626185f91b3d 0x1b404188c11009 0x216c329885680b7) (w 0x21aa05ec8470f8e 0x4861ad80fd8d06 0x314365849708ed 0xb418682df1ab6))) (q (q (w 0xc263db81788607 0x63c4028885043d 0x1cfc1a4830302f6 0x336c398872b1292) (w 0xc240ba838d1b2e 0x3592181c02d0a22 0xd244c484971e76 0xc240ba830302c6)) (q (w 0x1444235802d061a 0x2012090c12101fa 0x5e410f8303831e 0x43417c430982f6) (w 0xbe6016830d0aaa 0xd5c0bc88610692 0x21ac1ad812101fa 0xe444dd40fd8d06)))))) (q (q (q (q (q (w 0x9ec14280450a32 0x219c00485cd03fa 0x3dcc012817b0612 0x378416e82db10c2) (w 0x5e413981ad05f2 0xd5c1ad8333066a 0x20a4571802d061a 0x1aec4918a031262)) (q (w 0x3dc408d86b70d72 0x3f45a988291092 0x48615d8ade81fb 0x63c0178bc505bd) (w 0x20143e48f170822 0xc34424808300e6 0xd6c5f7806d005a 0x1042142c68310d6))) (q (q (w 0x34740bc850b1bee 0x33dc0b1825f06ae 0x20c03988050f92 0xd6c293802d061a) (w 0x1a0c142846b10d6 0xc261a4886a850b 0x3f634180fd050a 0x41c1dc8bc50969)) (q (w 0x1b2c0868c4505be 0xbe4208818f0a16 0xc341ad8cf702f2 0x3f44324285805a) (w 0x2b8c1ae87f681fb 0x9e434940fd81fa 0x1440ef8b8b0da6 0x91c2c683350666)))) (q (q (q (w 0x269c66e85cf049a 0x1adc35d83911246 0x103c56d8b17159a 0x7dc33f40518f0e) (w 0x1f244428caa83bf 0x1fdc7c4882883ef 0xd241ae80fd100a 0xd5c1a4803b050a)) (q (w 0x5840fb4247805a 0x388426e89310fee 0x5cc5618bd91052 0x2014435886502ee) (w 0xc340bd80fd048e 0x2c1c767424d805a 0x91c016830d1542 0x20a47dd8366850b))) (q (q (w 0x2b0c01d800903be 0x9341428175032a 0x3f4123802d061a 0x142c2bd8c6883bf) (w 0x2aac5e3867f05ba 0x65456180090532 0x348c12384c502ea 0x1fda126c02d061a)) (q (w 0x248c0fb816115ce 0x20a47108a791262 0x2a84139863d050b 0x5ec0ef8855049a) (w 0x21ac432802d061a 0xca407e8247100a 0x3f4402802d061a 0x218c0bf87a883bf))))) (q (q (q (q (w 0x1fdc1aa803b1562 0x20a4062808302b6 0x38dc4e182df04e6 0x21ac432802d061a) (w 0x56e0ef8247100a 0x219413982950509 0x91c07e880510d6 0x6840048f3702f6)) (q (w 0xc3440281df02b6 0x33da0adc0fd005a 0x19720efc15b051e 0x104415a8d55139e) (w 0x25d4123830d1f06 0x270c71b815b051e 0x257c648424d805a 0x270c1868d8d03be))) (q (q (w 0xa3c4ba824d120e 0x2ac004802d02b6 0xb41868e3705be 0xb41868e6883bf) (w 0x142c0ef819b0012 0x9360ad828f12ea 0x93456182bb1a45 0x77c0ad828f12ea)) (q (w 0x33dc016830d048e 0x194a0adc15b051e 0x34bc65741df8e5a 0x231c0c1805f172e) (w 0x215432e8d4d07aa 0x22146ae8e0f0a72 0xb41868cf7100a 0x21946cb815b01fa)))) (q (q (q (w 0x36620c1c7c900e6 0x5d445580c51952 0x3f4016830d1f06 0x387442a424d848e) (w 0x14e40288115025a 0x77c424824710d6 0x14607e886500e6 0x2154087812d1625)) (q (w 0xb5c4af84ce850b 0x17c6408c7d141a 0x35345cb8285087a 0x218c0bf880500a2) (w 0x93448381830a16 0x365c03981df1092 0x21ac3e4882910c2 0x91c07e802d10ca))) (q (q (w 0x376a028c15b0006 0xaec64e8adf0902 0x3c4147801b120e 0x1c001802d00a2) (w 0x31448b405182b6 0xaec0418ac310f6 0x56c0018247100a 0x1440208d2302f6)) (q (w 0x243a02fc02d061a 0x10402f817f868a 0x146016830d00a2 0x4f435b848310a9) (w 0x31453a8e45022a 0x213c33f89170b86 0x5cc43587f71586 0x3f440281a702ea)))))))) (q (q (q (q (q (w 0x1040ad8003048e 0xb40b0828d061a 0xc34020817f00a2 0x231c4c5405f805a) (w 0xecc44388c9096a 0x29fc6a68f270132 0x5e4316822900ca 0x63c15d8f831d66)) (q (w 0x17c00182471a46 0x58c0b0815b010a 0x144016830d04be 0x8ac0f2836680cb) (w 0x2140b080651dca 0x1440ad824704be 0x23643fb406580be 0xb7c13980c502c2))) (q (q (w 0x20a4016830d1c6e 0x5cc0b0836682ff 0x1940bf81a702ea 0xc123805100be) (w 0x270c0bf405182b6 0xec558405f805a 0x17c44280f91dca 0x91c402886510d6)) (q (w 0xee01689c300a2 0x14401d828f12e9 0xaec44f8c248077 0x100c32e8d4d070e) (w 0x1b7c370872f0a72 0x365c07c81f700ea 0xb418688850f92 0x2014435886502f6)))) (q (q (q (w 0x91c028803b033a 0x1204090405f81fa 0xb746ed8ab101e2 0x1adc4918ae704e6) (w 0x20a40b180831ee2 0x56c02f81610fee 0x674402802d061a 0xaa2032c0510076)) (q (w 0x19ac08f84df0bea 0x26b47638e5113f6 0x3c6491877312a6 0x75c07886d91e15) (w 0x1fdc0328f9710c6 0xaf4414805f02c2 0x21940bd802d0c82 0xec0ce880510d6))) (q (q (w 0x17e12380fd00a2 0x17c0288f8b0075 0x16cc37785f08077 0xc341bf8dd516fa) (w 0x146016803b016a 0x8d44d98f09176d 0x14425a847d1c86 0x2fa4083865d08c2)) (q (w 0x24346e882130c4e 0x314020817b04d2 0x2d41a2884f05ba 0x17e016830d0076) (w 0x2012032c8030059 0x392a02fc06500be 0x243401d40659e2a 0x142c78c84b481e3))))) (q (q (q (q (w 0x37bc0b9874900a2 0x202c2308107127a 0x945f4865d1a9a 0xc3401d80b505ba) (w 0x20c4e64025805a 0x9cc431882900a3 0x17c0bd8213004a 0x9601d826901e2)) (q (w 0x3c601d82691219 0x2dbc3c880271b25 0xb743778ef90b72 0x9ac0bc802d061a) (w 0x145a013c03b04ca 0x39c429c8861132a 0x2c1c15a8d9910ce 0x280c078802705ae))) (q (q (w 0x1f2403a821f0db6 0x8d40bd8213061a 0x994135817904de 0x9601680250076) (w 0x9cc7638e470e09 0xc3416f80c51c6e 0x94016805f1052 0x187c01d8269094a)) (q (w 0x192012c03b04d2 0x9422d40278b72 0x18b433f8d3f005b 0xa8c108820b0bda) (w 0xee78a817302ee 0x182c622847b1141 0x2124545886080bf 0x142c2c288c9094e)))) (q (q (q (w 0x94005805f0a02 0x22c43858cb880bf 0x20a4763886280cb 0x17c33f406580ca) (w 0x82c2f68539040a 0x5cc0bb82a30422 0x155c01d865f1e2a 0x219c4ca87648077)) (q (w 0x5ec012800b10c2 0x5cc78a8bd90082 0xec5ec850d13fa 0x14e478a817302ee) (w 0x218c4f988288077 0x940058bd9100a 0x3c540b98aa104e6 0x5a202fc03b0b6e))) (q (q (w 0x1d5c0d38d8d0132 0x17c1518041069e 0x5dc012803b0bba 0x3c540b9820f0416) (w 0x34fc03288388077 0x17c413980250016 0x17ac2db866308c2 0x197440282110416)) (w 0xec6fc8bd91542 0xee0b98f1502ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1572993),(7,9150233614644098236432),(13,14966702233),(15,1080966727188471920),(18,1581239),(19,9298280541963484070064),(21,490282290453460200168900067463),(22,122607828844688),(23,16040878255),(24,46528334626506628647457288874960748550),(25,9187519004481060266153),(27,65289410679054060817121415),(29,76171514199739022911586477),(30,7343088965789655503639749220188186),(31,40047821160975727666214591715507044486),(32,1121499123901980838),(36,38689574096640875436392466),(40,481917599077490726),(41,40686628233238),(43,1071953480082833547),(45,1071985915743019023),(49,515041091275998237371667669128),(64,1116998272919207993),(71,9150449853946866901047),(72,65288783350142316842197135),(90,139104932995265),(91,17833685210871661313736710),(93,133605495619799),(94,827016490278295077665666449422),(96,1121528813870317752),(111,25993897478173524536410118),(121,9187577560622870315190),(125,95666102001689),(127,138555110105300),(128,571983612963129092403693576218),(129,828762945340530714),(132,111230473644551600002105391),(133,63475431626800710542344339),(134,1139547611231748280),(135,14630608971),(136,4722659247085215490062),(139,9335137998015349399721),(151,12885082126),(152,1121523314097250473),(153,120407060603014),(154,1135009920837574749),(155,8966104026352293486731),(156,8080516178031825715357),(159,67103500542408130997485714),(161,119859250954395),(162,33853944816850376856051752),(163,67404514350054094482522262),(165,7674638254518985408648),(168,1734183115005513351182),(182,131407344902371),(183,3947895998188907462682),(184,222104838832168),(207,1040455773166362759),(216,76171514118675878886400139),(231,9664725018),(238,17531121683048928624328710),(239,4722875446258225520654),(257,98967926169768),(273,12885950520),(274,1121528812057993369),(275,1121528813870399654),(286,106113140785178),(312,8855301948225745158288),(314,12081045672),(322,981843548008046609),(325,130845172359183),(336,1089987120515678387),(337,599232499111769452597506064552),(342,15385107005820423782420),(345,116560246309013),(348,9298280542513307254996),(362,11438098323972840374294),(364,824250001340702771),(384,11807033199947460640833),(385,100616656707630),(388,12953542780),(389,71939019191277631579668631),(394,828762948696744074),(395,1121529913448865973),(403,1116998273120780440),(407,7505387856700126030729720984199195),(411,1035927980054347823),(413,1053962165746524186),(415,9187455941986816770182),(438,12765664862997775466522),(444,8043465029807218630713),(446,216059672625224),(459,8781690634857973473415),(461,8892371099301103132841),(464,2353044271366085089298874074783786),(468,3408064),(472,7416487435122425118868),(481,3357685765020355543046),(484,104581381609606656260014171),(488,16107307089),(492,8634076146023963771018),(496,1630361895557636173),(498,183624683593798),(499,21476409400),(503,1071985919098724522),(506,8781474434036232544391),(507,139104932790453),(511,1378133375638200343),(521,71939609680768615469858967),(522,72845750544066088493457553),(525,16107839632),(526,14295900304),(528,27506272503542194532073478),(533,3473536),(535,9335174030110903435433),(546,599232500440088166436014022856),(547,8966135553199758000274),(548,8523413698176286384262),(549,599232500440088165882096926854),(559,75264635318068610969821394),(561,1004398935782244491),(562,995394484165582994),(564,9335146994218279608473),(568,129667846083137943130816526),(582,74055672591455035493900486),(592,136349643120727),(593,58829979476015),(598,119311441690777),(600,41875732788927864769848743848475754641),(608,981886983818182678),(611,9335174031210683580598),(624,1071984816164249615),(625,15052962048396000591900),(629,121510733349021),(631,8929061902373466005673),(632,75264635367608206870896850),(633,833266548458487961),(636,8966117539351138853014),(642,4206317070399232901192),(654,119860459298963),(659,14966775937),(660,73148646198845036336513074),(664,59822521210098784730594229708680224808),(665,1089998668676251814),(674,1085468127255666827),(675,4722929492202868973616),(689,5111781311226268831380319266767016),(690,74962256325246109491724454),(692,1121528814339891369),(698,139100771745960),(699,7464550728467797665528642026471471),(705,1062978719843737770),(707,76473229078273864857125019),(711,131953073455153),(713,114852565094406983399596124),(715,33853944816841031007174696),(722,981890284098125976),(727,4685776416824698670783515229126811),(741,97318390079534),(745,1288135606568878139),(746,563012083009585200),(748,8781713157805590659281),(752,8228076619823022727337),(753,9187482952041386860713),(755,72846377854976078946623658),(783,16175054894),(784,1288079524898250777),(786,112434824153659314663161908),(795,8781708621217057087630),(804,8228117150570334437518),(808,15906717917),(816,1121523865061097589),(818,8966176092743834116266),(824,1932092074401251350),(829,3539072),(832,563016481593196636),(834,68726725247041),(835,544997684231733304),(836,1441218405574451217),(837,1441278886633414721),(838,213856219643910),(839,13651153631026661179442),(840,216055242899462),(841,218254266155014),(842,213308745809960),(843,34456525915544702910005266),(844,222652312666118),(845,224851335921670),(846,224853617901608),(847,3449143),(848,4612194984014522097681),(849,3514655),(850,3547451),(851,4612194984015327617106),(854,827018908129600988872463540271),(856,3514649),(857,8486322008206566809616),(858,3383583),(862,8590147598),(863,3547423),(864,216057524879400),(865,218256548134952),(866,220455571390504),(867,3186983),(868,3186987),(869,1139547611231617208),(870,218258695880776),(872,3318099),(875,4722659243236857823246),(878,211692274780913678),(883,3186995),(886,999917328266371207),(888,34456525915544701768908806),(889,2434173912501107104681488659439663),(890,31131869222130632009891854),(891,1139543212648317098),(893,3547447),(894,4722659249284775821338),(895,70372704010266),(899,1425423),(903,508942495779250218),(904,2176968032516785356826),(905,129361814882706616601763866),(906,3547457),(907,576491542320398358),(908,9335174031209609765079),(909,8486367065094702358570),(910,4722776358269995270214),(911,4722848424660730306640),(912,224306009833544),(913,1080990361923018823),(915,3023183),(916,3506368),(918,2744448),(919,3514703),(921,3187027),(923,136905573990581),(925,1445774783236685846),(926,616563963369134864528970277043),(927,3449175),(929,3514711),(931,8892402629997260972201),(932,9298244509318174343337),(933,16309174453),(935,3514715),(937,3431499767861029175324),(938,8781438404137957015686),(940,1504264402646474766),(941,13208413754460270772294),(942,71939720181063231424790694),(944,1094477526070411414),(945,1058470172212715693),(953,3416427),(955,124830593980743725642899485),(956,2974031),(960,37480832969660159670714408),(961,576491542320398361),(964,43985431379982),(965,2810220604970916169242509564654204608055730190),(966,19194560534),(967,8781695141208056717351),(970,69823804974938738677637293),(973,1049465169229701254),(975,1558304301049856059),(977,3449209),(978,9003105606939157643476),(979,1085498366912733360),(982,70377133670492),(983,9335137998015013798062),(985,576522881690370096),(986,3383631),(988,3440768),(989,1080992568060379280),(990,28723617905),(991,8634076146022420430995),(998,584378429263391017159820189743),(1001,75264192524140601371189414),(1003,1116992773347090489),(1006,117657945169943),(1014,106115422888111),(1015,9150404801458388541468),(1018,576520133112717354),(1022,75264524642103368145567896),(1027,1085494517749383337),(1028,824257699600760999),(1030,73451025178174335816687755),(1033,117659959230487),(1042,119857236893723),(1048,1360181098864492558),(1061,75264524642109965081100456),(1062,76171182131347190804078731),(1064,70730203930465924903460878),(1065,589330187723301519778324537516),(1088,133605495578802),(1089,1094495120471548102),(1090,95667176218673),(1091,14832836817),(1092,2629919),(1093,76473708761184222754242733),(1094,391857152744415249),(1095,2941231),(1096,136354877808745),(1097,100953497265085985509793806),(1098,576496489585655825),(1099,157236270161942),(1100,132506923581613),(1101,3088705),(1102,12482994203),(1103,1094503917638443206),(1104,8228225255655572308142),(1105,13872496542763753201752),(1106,3506304),(1107,1053912687723634714),(1108,2351232),(1109,8590114830),(1110,3383424),(1113,3099395317540793450536),(1114,576527280542253112),(1115,3481959),(1116,4722884455657577693222),(1117,824256599686439062),(1118,100617260703894),(1119,544999334170386520),(1121,71937986182618902122774670),(1122,74962256325246109491986630),(1123,1094495670428688586),(1124,119311240405195),(1125,1139544862318485724),(1126,71334740879533037279838348),(1127,29058351118),(1128,70374851567630),(1129,1058448728514674830),(1130,11142297321521979711530),(1131,828762948495417479),(1133,1441214007528063023),(1134,1058470169796796589),(1135,55617339787114704177422384),(1136,108205613165563492789141574),(1137,68727262290027),(1138,157236270161934),(1139,42041886288400677170076260665316991146),(1140,1094477525801844870),(1141,282266651374322594358569009170),(1142,11437526296992653131814),(1143,76171477315281164759933111),(1144,71939572589096243238879400),(1145,126457864577158),(1146,8892402629997260824749),(1147,1062978716488294539),(1148,1085496714558021771),(1149,9335110967619747274927),(1150,10552375363259330912270),(1151,9187519005030346064039),(1152,10537345088),(1153,1139543212648169641),(1154,4722659243236857790478),(1156,1121523864993988761),(1157,1139547611231568050),(1158,16175161566),(1160,133605629862103),(1161,8892402627796895400081),(1162,3481935),(1163,73450729886136376067539078),(1164,93693927983656080322551830),(1165,31133049948863736691679246),(1166,224854087524358),(1167,1071953479747092526),(1168,1040428282691068039),(1169,3416379),(1170,2580767),(1171,10537107514),(1172,1540347077950373975),(1173,102814874558598),(1174,4612194984015327617050),(1175,8781690611216795689130),(1176,3481903),(1177,1292563332980850710),(1178,1292563883072208918),(1179,463918595878346769),(1180,1121528812863496361),(1181,1292580925569687590),(1183,8929174493463661822102),(1184,8590467128),(1185,8590467120),(1186,4722830383870988599310),(1187,4722830383871055749134),(1188,3547439),(1189,6125552635188981368508883293814790),(1190,71937727887666724293689483),(1191,1040432131183337622),(1192,139103053766856),(1193,3416445),(1194,1121530462063755417),(1195,9187573042176412975271),(1196,136343804387383),(1197,136352328237113),(1198,1121496924475826326),(1199,106114953126063),(1200,213310893555784),(1201,842269349062525062),(1202,842267148361449518),(1203,8781708627814328426662),(1204,1062978718233223343),(1205,224307956056145),(1206,2176963526167573512214),(1207,1139547611231699122),(1208,1094504467595583658),(1209,3416411),(1210,15503966383),(1211,1139547611231748312),(1212,8966085996559346221191),(1213,25841342136342),(1214,101716906614955),(1215,8486475169636828995731),(1216,16644964481),(1217,73450914551757489952866442),(1218,1085494517078286505),(1219,70730204065627242857185294),(1223,1040432130981970062),(1224,8781492448434473517195),(1225,13208413754460270542886),(1226,128658296430691),(1227,14631010331),(1228,72846562326922064265871494),(1229,74962293218737005958398120),(1230,4722884429266077171738),(1231,1035930179346415643),(1232,576509136654090262),(1233,842274297670213779),(1234,1085498366644265136),(1235,3481969),(1236,138553096110173),(1237,130857655943341),(1239,3449203),(1240,8781438401940410212367),(1241,76171219038350535755694252),(1242,9150638968851158327395),(1244,3099395317538511470598),(1245,1918659564040838266886),(1246,32340684347767820887670790),(1247,3416435),(1248,11142315338119445266446),(1250,9150639008432972570679),(1251,4243016879570600378390),(1252,71939720181062681064751242),(1253,9664061455),(1254,3947868971642804027406),(1256,138550948733084),(1257,13208332681418425950255),(1258,3121467),(1259,1071985919098314891),(1260,1094475326912929942),(1261,1071985919098216587),(1262,589328978649876424613101191302),(1263,8191345281055680061587),(1264,3481963),(1265,139104060407989),(1266,130853629173902),(1267,1414193508872806426),(1268,175926222921769),(1269,1094477526070321287),(1270,986391134678147211),(1271,37480832969659609914900520),(1272,8006792252681929171110),(1273,576519580135342127),(1274,12885434424),(1275,160950038792278780000107315206),(1276,7416487435123968778406),(1277,1711436585461702748),(1279,1094495120404332698),(1280,13577366650333239574576),(1281,3449191),(1282,9335146978823103701131),(1283,1094495120403939478),(1284,8966158069546815512711),(1285,999917328870744214),(1286,999919527894032538),(1287,73450471757835527735664806),(1288,9187564030578574876841),(1289,8191340776356541169818),(1290,119311240364231),(1291,1116998273120706712),(1292,1121499123834757255),(1293,8634112159971199967296),(1294,2398342472199779450895),(1295,9187577558973267247304),(1296,16443080872),(1297,532528),(1298,1914056233065988110),(1299,1121515068766822581),(1300,1094477526070509718),(1301,136905573728361),(1302,1094477526070542490),(1303,463043377573878745002741719054),(1304,139104060383445),(1305,1121530462131003561),(1306,981886983817609243),(1307,9335110969269954388122),(1308,133605831188693),(1309,1121530462063894697),(1310,136905573990569),(1311,118209782145162),(1312,1139544311086096562),(1313,1094498968359362743),(1314,100617461899411),(1315,8634058111280596353083),(1316,32438948700174),(1317,563016481593032760),(1318,1121529364297031849),(1319,1071983718934585510),(1320,1099011915513651410),(1321,157783878352922),(1322,8634076146574324023500),(1323,20871036942),(1324,1058448728514699406),(1325,15906275496),(1326,175930249584696),(1327,119860794843279),(1328,13356005721448725102666),(1329,1121528813870252208),(1330,1085498363892015185),(1331,12550733981),(1332,157234122432534),(1333,8590319642),(1334,9335124487216131956941),(1335,1099011914909311159),(1336,8590147606),(1337,8590114833),(1338,8966176068551893532811),(1339,1085494518957400233),(1340,3408000),(1341,70372703944730),(1342,5111783787106347190441999697535145),(1344,70374851567638),(1345,74961592138866218083991577),(1346,576517383058546710),(1347,1121528812863414441),(1348,100616656593031),(1350,307042983687456023622700843014),(1351,1049439880529387670),(1352,576509136654090295),(1354,1085498366912831664),(1355,999917878962176135),(1356,10537345040),(1357,8486502191785355919560),(1358,563012083009781840),(1359,623996742240588306150480822446),(1361,157236001693722),(1362,73148646198845033249505318),(1363,824256049930616982),(1364,1058470171944280203),(1365,116010826260627),(1366,9187550532427432263849),(1367,1121529913046130869),(1368,15772475614),(1369,1396163716999209010),(1370,8781695141208057888968),(1371,1121530463808970968),(1372,8523400165938068603033),(1373,1139547611231781084),(1374,7018491221147943374168108472688666),(1375,119857237680263),(1376,1094503917638443174),(1378,1121529911972389045),(1379,1558296054712582203),(1380,9298276039463033012434),(1381,8892389112049741201553),(1383,8191340772507713495179),(1384,1139544312226996437),(1385,8781713157805590659276),(1386,72846377850447738093035690),(1387,1504258906229702730),(1388,9298244509318174482601),(1389,19193348113),(1390,1035948325248360595),(1392,1121523315976298665),(1393,16913399937),(1396,1540287703315832914),(1397,19193315345),(1398,569508639837186475852587991087),(1399,1288079527045947421),(1400,133605831123122),(1401,175929444278319),(1402,16175128798),(1403,76171219038350535755956428),(1404,1292583126337929242),(1405,9335151511563212128460),(1406,1842129483595890698),(1407,623994323983066653078063677499),(1408,9187573055923462799573),(1409,1558314197728321565),(1410,70373106712624),(1412,75264524673627467636285613),(1413,576510784042360857),(1414,186368428949510),(1415,1032515441575166157706788298778),(1416,138554573144173),(1417,43985431379985),(1418,4722911482202137485337),(1420,1139544310817661106),(1421,106113408557071),(1422,1085496717511073962),(1423,70372435378201),(1424,1044962122311000233),(1425,136902151184556),(1426,1058470170803527855),(1427,9298240007917839073450),(1428,71031291808897980798419078),(1429,8781442908838840983698),(1430,1666466560019808338),(1431,623997044324487282064853745838),(1432,198463056855046),(1433,72846414644858892733243558),(1434,70374851321870),(1435,8590147601),(1436,21475369008),(1437,1288135606568181777),(1438,35737349308430),(1439,1058448728581857422),(1440,9335174027361318961352),(1441,12886327447),(1442,12885286934),(1443,8892402629447505019053),(1444,9335137998015014060236),(1445,999917328870269063),(1446,8781713157805590683853),(1447,128105185681580),(1448,8929066404873044705419),(1449,131954348875905),(1450,1085494518957662409),(1451,9187550532427432255689),(1452,1085498367919333552),(1453,128107668996300),(1454,1094503917571096749),(1455,1139544311555875029),(1457,1040432130579177622),(1458,1085496717980950733),(1459,999917324843294791),(1460,15973703895),(1461,8670960626972128403595),(1462,11678179456),(1464,1071983720075436198),(1465,37783212016547850265255962),(1466,8929066404872709161106),(1467,9187573043827760636039),(1468,864788446979629212),(1469,1071952929722081295),(1471,1666466566462398514),(1472,10134487054),(1473,9335169527061703000269),(1476,1094477526137757862),(1477,32038452888361113923944458),(1478,589329584920792334981152489639),(1479,1139544862318362829),(1480,9335052420824926757018),(1481,1540294300318351379),(1482,34456525915544701768949770),(1483,136903762043084),(1484,1121529912375287977),(1485,8781695141208057913558),(1486,136903761952921),(1487,9298280542513911234761),(1488,12416549032),(1489,1139541013624946888),(1490,1121523865061171353),(1492,157233854144537),(1494,576524531696156754),(1495,842273746773524627),(1496,21543215118),(1497,1121529912375042229),(1498,10552618574138192035887),(1505,1139547609419407541),(1507,1094498968963309715),(1508,9335174031210750632136),(1511,1067475172176052429),(1514,1121529911972421813),(1517,9187573052624927908041),(1518,819738705199775883),(1520,623997044324505297010300420268),(1523,9335174029561080512725),(1525,1139547611365736648),(1526,134702188298408),(1528,16980123816),(1530,1842034374364004401),(1531,13208413748962376736809),(1532,157236001693710),(1533,34456489031063754745643026),(1535,1121529913046376658),(1536,1121529913046393045),(1537,102266796662930),(1538,1085497268072095913),(1539,1094477525197996179),(1540,7708093149182888026352109174087706),(1541,13355924648406880313355),(1542,74962256325246109492125894),(1543,1121523315305160857),(1547,9335174031760506552529),(1548,770141927713751054),(1553,891425033308082321392344514600),(1555,1504264404861640721),(1557,121510666264714),(1558,931005870027791523546487750760),(1560,157236001628185),(1561,1058448728716075162),(1564,1441220608355999797),(1565,1747432393037717551),(1566,222657211752454),(1567,1441222253865246745),(1568,1819489987075645487),(1569,102816485294234),(1570,133605831155925),(1571,8855473083357954695207),(1572,1094503917571219669),(1573,1085463729074946190),(1574,34457448275268036261675048),(1577,8670987650769452613770),(1578,1121529913046163637),(1579,1040428282691272873),(1581,12953542824),(1582,1139543212849496237),(1583,157236269916174),(1584,977399328853729337),(1585,9335052420824927109274),(1586,134702188167317),(1587,1896072624640639014),(1590,9150670557278186627245),(1591,13356577678601401155658),(1592,114912589840528),(1593,1135012671227568284),(1595,98416425255046),(1596,8966135548799832473746),(1597,14020102025498824892461),(1598,8486502191235264069766),(1600,1094498968963571890),(1601,1094498968963571893),(1602,73450582456316567458594962),(1603,8389140528),(1604,16175055023),(1606,1040432681274695830),(1607,8892402627794412347534),(1609,128646820257835),(1610,128655343083563),(1611,73147133372170714242826386),(1612,1135039063399309484),(1613,1040449725651321031),(1615,13873068499916429254744),(1616,31131758528153741401669642),(1618,576487143736950822),(1619,11437499272096421175334),(1622,16443654365),(1625,138554573168844),(1627,1058442681200550027),(1629,1139547611231699154),(1631,8670811988390934077609),(1632,9187577548526832779416),(1634,126447528566823),(1635,134154512908402),(1636,71939794188743396533059756),(1638,8634058074443668545626),(1640,9335174031210079281335),(1641,8892389088408227872910),(1642,824256600088977543),(1643,1085464278964977830),(1644,1121515618656845980),(1645,1504258906229702670),(1646,13577380161131920097297),(1647,8590319638),(1648,216198623187353617),(1649,126456051392551),(1650,102816283992218),(1651,1116998273120755879),(1652,8781690634858845749382),(1654,1071958427885191337),(1655,139104597278893),(1657,9335169526511208620205),(1658,1139539913509036205),(1659,15772401839),(1661,1360149214235320362),(1662,833266548525547670),(1663,1139543212648366256),(1664,1504261105521393678),(1665,73450730043779953600913542),(1666,1504311684130103310),(1667,968374537145409671),(1668,8670987648018593210506),(1669,1058473471284658342),(1670,16175194339),(1671,8486321992267675230262),(1674,8781708627814932406441),(1676,8781442908838773792903),(1677,6494042137350181625991),(1678,1040432681274704047),(1679,8228076619823022727334),(1680,1085496717980590253),(1683,1067475718978773158),(1684,1139543212648317101),(1685,8781704123665549222057),(1688,1139543212648267957),(1689,1121528814205984944),(1691,8228225256203448934566),(1692,1121530463204679849),(1694,1558304301117038618),(1695,132505379938449),(1697,13355929156955920621615),(1698,1094503917571219657),(1701,16913465473),(1704,134704335896755),(1705,136353804386393),(1707,9039854957905986379926),(1708,8597218688323234226386),(1711,1071984816164249742),(1712,76171514199768713148104873),(1713,9187577554022981533865),(1714,1044952773643403353),(1715,1040430481714544807),(1716,8634098642579275219111),(1717,1085473625149415592),(1718,119311374590104),(1719,175930249584688),(1720,68727597858924),(1721,562985691509047338),(1722,9298276039463032750258),(1723,73146875099735434166681735),(1724,13208386729564038815782),(1725,71939831077705953421156518),(1727,13208337187767973240879),(1728,1071953480081793039),(1729,119860794843274),(1730,1085468127255675049),(1731,8486502191231237406803),(1732,1085489568872742976),(1735,75264635363083714307678358),(1736,1071953480082743435),(1738,1711489362825191531),(1739,9664602193),(1741,76171182144862937689718954),(1742,9150639029324163661929),(1743,1630361895557619754),(1744,981870491076845706),(1745,8892389086209204658342),(1746,128103306305670),(1747,968375087236792473),(1748,9298212957725321977899),(1749,73450729886136926427553966),(1750,842273747646120104),(1751,1135041812513841332),(1752,9298249016208954138736),(1753,9150404784419448447030),(1754,113643749955257346237980728),(1755,133605830647955),(1756,1099011914909573335),(1758,224852074258438),(1760,8670969634171383144587),(1761,13208332681419566800943),(1762,9335137999663945965744),(1763,6899906535768945041562),(1764,8670811983992216232071),(1766,842274297670353043),(1768,6899911046515666509959),(1769,1139547609755197624),(1771,8781492450084345192587),(1772,75264524673629115225866409),(1775,76171182144862937689759914),(1779,71939609680763665520074886),(1780,68727597850716),(1781,68727060570129),(1782,76473450479737343095160976),(1785,8671010152272834715817),(1786,71939166783244619765596315),(1789,9298280542513239957673),(1790,62476251402708055010567876863376916520),(1791,11437499272096421175318),(1794,1004423126850265222),(1795,70373710807054),(1797,576524531696025650),(1798,824254950418882710),(1799,70374851567633),(1801,8892199934474763706503),(1803,1288149350664855566),(1805,139101174399144),(1806,1094502817254269082),(1807,1094495120404390089),(1809,102816418168989),(1810,183623408468015),(1811,1396163716999208998),(1812,1288061932712206361),(1813,8781447412438468468878),(1816,1441222253865263129),(1817,11437247068317056942099),(1818,94911671576630320557309996),(1820,118207768879242),(1821,1121523315305357481),(1823,139104664068210),(1824,136905640812658),(1825,26391433494550),(1826,19193520150),(1828,10200997911),(1830,222654258888719),(1831,122610243788823),(1833,837769598330101899),(1834,69521425950599285541626006),(1835,8781442908838773768327),(1836,157233317101585),(1837,297140974715081595626671513649),(1838,98967926202513),(1840,1040432681274515591),(1841,6863017558368784269427),(1842,9298276039463033053394),(1843,13355960682153648021546),(1845,1914089222441812010),(1846,8523413698179507732623),(1847,213858971246598),(1848,1121530463808970936),(1849,5111783787106347402141972267663531),(1850,4612203994514123972650),(1853,9187573055923462774873),(1854,70374851567666),(1855,1657386792259166225),(1857,4827792911429812183138106617438374),(1858,28110587807869520008265734),(1859,1121529912375124149),(1860,213858702778378),(1861,12416188481),(1862,66524816007216),(1863,576522879072682001),(1864,34759827421229969580310534),(1866,8966104026351018393747),(1868,1085464278963937319),(1869,921139219441970303187357696050),(1870,1121523864255791257),(1871,6899906536868456636566),(1872,576523978181894170),(1873,97315369525304),(1874,1418666321905950745),(1875,157233853874183),(1876,68727060570159),(1877,891425031574052344718489354278),(1879,576519580135317530),(1882,9335174031210683621558),(1883,11142099159290017587238),(1884,950361788171845811),(1885,1085497268340654256),(1886,1139543212648169648),(1887,73451025250240728497700998),(1888,8781713157803979694253),(1889,1071985917487882413),(1890,9187564047073665196177),(1891,1414189110826254383),(1893,777460801234050365134383431720),(1894,1085473075192242328),(1897,824242854582894726),(1899,9335147005214604058805),(1900,1085494517279621265),(1901,7583834159),(1902,1121523314298642585),(1903,576519582752784426),(1904,1010267275345448851108805279782),(1905,7261399777570449922909246547361830),(1907,28789915670),(1908,8892402629994106716329),(1910,2398310943704054120463),(1911,1094498968694833299),(1913,409860004905345066),(1914,70374851567663),(1919,238052857880624),(1920,70373106638865),(1922,8781492448434943303822),(1923,157236001693743),(1925,166029410254886),(1926,1072111387911986405949902807054),(1928,130853494702126),(1929,9187451442788792991913),(1930,136905372786861),(1931,8781474434036165386382),(1933,8892402629997260775591),(1934,8228072111824878878862),(1935,1139547609419391129),(1938,16980074664),(1941,837769592356388891),(1942,10134487087),(1944,136905573605465),(1945,576496489585786897),(1946,1121528812863299737),(1948,8892402614602017669289),(1950,8781713157805120503947),(1951,9335174016363987919017),(1952,864787345924284551),(1953,1094492919233421465),(1954,601709892007997355495731306630),(1955,1040455773703315625),(1957,8781492448434943303819),(1958,111829881506892948957519927),(1959,9298244511517399384240),(1960,8707921672963121168558),(1961,9003105606937009922230),(1962,9003105606937009897652),(1963,1121524414548639913),(1964,626472924366146531820909822121),(1966,990912328102002771),(1967,1094498968694874259),(1968,1094475326778589318),(1970,128105185681579),(1971,8634076146574324023435),(1972,108203104088588605979025455),(1973,157244793782286),(1975,128108541304966),(1976,157234122432526),(1977,76473745663680668939780263),(1978,8855491099955487432747),(1979,1878051077896093722),(1982,172629432950834),(1983,8486484144393913065499),(1984,35063092001903540909523014),(1985,5111783787408652625982233968566452),(1986,8966171584196203208917),(1990,842273747645841542),(1992,130304208887976),(1993,76473745672675222737191064),(1995,131957099831405),(1996,8966135548799832473751),(1997,74962256293718160435437736),(1999,104581381609640741120475162),(2001,1179663),(2004,5050924178590775604089392517693582),(2006,68727060914268),(2008,1139543212648112304),(2009,539785383180780344018467250223),(2010,139100301885597),(2011,73448995856160250357997706),(2012,940931153109909575861313175617),(2014,1004420377198420115),(2015,102266997989527),(2017,1121514516997619865),(2019,13356005721448725102683),(2020,157244792987695),(2025,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254468680bb0f49 0x2aec5188557152a 0xa8c31586cb021a 0x5cc0bb803b06a2) (w 0xee1088f150416 0x22943978cdb10c1 0x142c305847b1092 0x9400588c90b0a)) (q (w 0x195420382051e2a 0x16ec2f68c890bd6 0x3d8202fc2110416 0x116420e860f010a) (w 0x195403685ed00be 0x84410585bb0bd6 0x19614287c880bf 0x312c66b819b00bd))) (q (q (w 0x17e105803b040a 0x184a078cd3f0111 0x3c207cc49105ae 0x3f60cd865f0c5a) (w 0x322407c84871aad 0x9409740f98cbe 0x13546a882dd018a 0x1e9c07c8c8909fe)) (q (w 0x23e402c83850a16 0x18b447980fd1b22 0x2d6478a805f0cbe 0x312c0368cd70336) (w 0xec2dd85ed040a 0x2202fc20b0422 0x17c14b8dcd1bae 0x81466b819b0b76)))) (q (q (q (w 0xcd201dc03b0416 0x55c35b89231926 0x21647d9883680bf 0x4b402f40f98016) (w 0x183a02fc08301f2 0x2bcc7ba40f99f7e 0x1ad4491870b066a 0x20a44128e170d6e)) (q (w 0x41e351872881fb 0x13f44d489871c2e 0xbfc3f2411f804a 0x75c17186cb10ee) (w 0x1c4c19a836f0902 0x1c2c01288390a4e 0x1adc35a86a31246 0x13f441488251c2e))) (q (q (w 0x217208fc805023e 0x142c2c58d3306f2 0x30243378235161e 0x3e7c1b8836f04e6) (w 0x25cc4a9870b0666 0x385c35b86b51246 0xdac0058987104a 0x20e40128a468243)) (q (w 0x484097c9871352 0x276c52c41219352 0x1544590415b9a12 0x35d20bfcd2102f2) (w 0x237467a89831ca6 0x5fc0bc8f9b03ce 0x15e467641838a12 0x360c2c241f78bd6))))) (q (q (q (q (w 0x79c47c82570bda 0x2c641c2420f8b3e 0x35ec02b85a711d2 0x17ac3a483930732) (w 0x154412e89850326 0x213468442298cfa 0x17b47b285e8848f 0x9361f7859d0bb2)) (q (w 0x1b24371830104a1 0x11463c832d03c2 0x7340fe8983000e 0x1c544a48221043e) (w 0x23404184030e62 0xe1c40384070832 0x2b0444f817b0372 0x5e40d6855114ee))) (q (q (w 0x5fc2cf801b100a 0x30046a583810b8a 0x2b4c2b3843916be 0x32cc33e838309fa) (w 0xe0c27e8ad316be 0x2db424840458cfa 0xc4ed839d045e 0x16d4106820918a6)) (q (w 0x10e45af8c011a96 0x19f41c184fd15a6 0x5fe6228381008a 0xc1ce8f2d0921) (w 0x13f46a58c530413 0x83410481f4841b 0x1242104c2131a96 0x24169820d8046)))) (q (q (q (w 0x63c2a282311a3e 0xa5c104880504ba 0x25fc21c8c0116be 0x31141c08af1008a) (w 0x2b4c0bf859f02f2 0x82627e867d0706 0x19ec4a48ce30441 0x1f7c065881484d3)) (q (w 0x9a60418268850b 0x3bc248428d839a 0xce46298003073a 0x82463c815b0036) (w 0x25fc0bf859f02f2 0x13f433e8ad3008a 0x2bc462283830702 0xbcc3c140458872))) (q (q (w 0x205c0bfc7e110d2 0xa446181128413 0x39c248801d0046 0x1bec1a382d4803b) (w 0x217a014cd4b0cf6 0xa44d4866d0792 0x741ce8491018a 0x1eac139867d0036)) (q (w 0x13f4452874f115a 0x9cc63c82091a96 0x119c30a8c011a96 0x2d7c02284390c16) (w 0x31141c08af112fe 0x215473e88288053 0xa5c14acd4b051f 0x2bc41398c010052)))))) (q (q (q (q (q (w 0x47a014cb5f09fa 0x4ba08fc8050106 0xa3a097c36b09fa 0x30046a58af104e6) (w 0x2192147cb5f09fa 0x388c11482a391c6 0x6c3a78b030fee 0x215440b817f114a)) (q (w 0x352c139886b10c6 0x10e430586151802 0xa5c01484fd008a 0xa65af8af1051e) (w 0x181c1c98c0d0921 0x244433e8afb070a 0x182c32a8490808b 0x388c7a5816882ff))) (q (q (w 0x5e400d867d068a 0x2c840e28c56851f 0x6c0f6828f0553 0x20e2147c29b0012) (w 0x1c2c1a2800b1c62 0x388c4cb81550d6a 0x1f8406584fd02f2 0xb5614b8817051e)) (q (w 0x1a8c3c681ed0551 0x21a417982cb0df2 0x1f8406582d50066 0x9cc40b8009051e) (w 0x1f82147c29b052e 0xd1441c42a99752 0x1ae434f82c705da 0x205c3f080cb0552)))) (q (q (q (w 0x14dc0bd819902f2 0x6c402867d0732 0x9cc14b828f033e 0x275c0f489828333) (w 0xd3c4d4419f8cfa 0x21ac432886316e6 0x18fc2a6819f10aa 0x5e4672811506a2)) (q (w 0x18542968537037e 0x664309860d090a 0x66601484fd0cfa 0x14120cfc2050cc9) (w 0x27842e78fc70816 0x130c26d874d134e 0x3e5c431810f16e6 0x21ac432812d033e))) (q (q (w 0x2b8c1ee88551052 0x2d5c4b7854d070a 0x144401484fd0be6 0x183430a841f0332) (w 0x14b40df81790a72 0x19f430984850a6e 0x101c69f8064833f 0x19f41bf88c518ba)) (q (w 0x153c4c08a78851f 0xa3c261838512e6 0x20a4431812d021e 0x5e433e852d10aa) (w 0x19f429b852d037e 0xa3e27e841f090a 0xa3c0c185a31ea1 0x6fc0bc819f1aea))))) (q (q (q (q (w 0x184c242852d0a6e 0x66401484fd0cfa 0x7ac10889708307 0x47e00d811e833f) (w 0x216c43a84a3105d 0x34fc02f87c2851f 0x90411f828f0bda 0x82c1088083120a)) (q (w 0x67c41c817b0a4e 0x5e40d080090052 0x14dc0ce8805032e 0x1214220829d004a) (w 0x19f427e81990306 0x159416b804480bf 0x19f42d485ad0b46 0x24bc08f419f82e6))) (q (q (w 0xd84102820b12e2 0x67e33e862b033e 0x14dc32b848b05bd 0x198a0d0c67d0a5e) (w 0x14b211fc47f0a4a 0xb4411f828f82fe 0x182c33e81a105ae 0x65c20982de8343)) (q (w 0x18fc0cf81791e8e 0x664014867d0342 0x67e02f860b0306 0x385a0d0c9810411) (w 0x682104c82514a6 0x5e42a881c90226 0xaa6297862b04e6 0x201404188511051)))) (q (q (q (w 0x934102820b045a 0xaa40b983610aca 0x2dc41c2862b04e6 0x5e41ad83248553) (w 0x14dc23f82a9038e 0xa427e867d0a5e 0x67c63c80ab014e 0x182c31581830332)) (q (w 0x386c67342a980be 0x3c44f242c79e8e 0x3c60bc81a318ba 0x169c07885511e35) (w 0x682078cb55070a 0x385a0d0c1930036 0x2443eb836f1112 0x1b404488391052))) (q (q (w 0x11fc163835b13ca 0x1141bf8361118a 0x6840bc81a319ea 0x18ac15480f11302) (w 0x9cc01484fd0cfa 0x29c00380050c16 0x17c0cf8c790156 0xa3a022c1830332)) (q (w 0x26a409740918cfa 0x19f44f2835900da 0x4745b940a789fa 0x20d4416882f0fe2) (w 0x29c19140f1904e 0x1bf457f40a78346 0x2b8c4d480f1104a 0x4740ae8754823b))))))) (q (q (q (q (q (q (w 0x13f433e80a7174a 0x260a053c2e30346 0x16ac47a411d83ce 0x149411f811d014e) (w 0x11fc27e867d0346 0x19c04983f8814f 0x19f469389c90112 0x19e27e83db1222)) (q (w 0x3c457f808301f9 0x20c09740f19352 0x3c627e89a901e2 0x1afc3c285771769) (w 0x20c20187310f6a 0x5ac105814b080e 0x22c02180f106b2 0x10e033801b100a))) (q (q (w 0x153402182051305 0xe1c053852f0a72 0x2d5c0bc83850122 0x2ac0228ac90066) (w 0x67c63c8005000e 0x9cc02f860b0c2a 0x13f433e81990306 0x84456940338052)) (q (w 0x19f40b9856106fe 0x10c1468d9a8087 0xcc27e867d100a 0x2c2c3f3404395c6) (w 0x11640e885b105e 0x1f8402fcb0b1051 0x13f4033c855102e 0x23c2048cae30117)))) (q (q (q (w 0x242053c17903ce 0x377a078c4fd048e 0x29a07ec67d1eca 0x3bbc06140a78cfa) (w 0x4b4747411d98ca 0x219448088290f92 0x52e0ae8ae310aa 0x6660898183823a)) (q (w 0x3cc01480f11c72 0x72402b84fd048e 0x10c07e80a7037e 0x19f401986550cae) (w 0x25f46ef404381e6 0x24240b540f18cfa 0x80c4af825b01e2 0x19a078c67d1bbe))) (q (q (w 0x13f41238ae31212 0x3f4190806681fb 0x13f412380f1014e 0xa32078cae30066) (w 0x3f64028ae30066 0x3f4629884d00cd 0x13f402180f10036 0xa34402404395c6)) (q (w 0x3d54426824718a6 0xa427e80430c7e 0x5e2021cae30066 0x2a7c0f480f19432) (w 0xa5c5378c530012 0x941b240fd909a 0x10c7af80fd033f 0x81427e80290066))))) (q (q (q (q (w 0x21aa07ec67d164e 0x2b8c35b89530cd2 0x385c51a81568343 0x91c3b183648347) (w 0x10c01280fd09fa 0x2450c863e8087 0x5aa07ecf5f14de 0x2e5c1ca81c9882a)) (q (w 0xa400d8569070a 0x934569859f02f2 0x7a627e80430cfa 0x8fe220829b0c25) (w 0x240f48d4b04d1 0x7d40e680fd047e 0x5e4019802918a6 0x19f41268ad30b3e))) (q (q (w 0x3f6021880509fa 0x11ec24285690391 0x5e47aa8c790c7e 0x9341c28ad30b3e) (w 0xa4003867d0086 0x13f407e81f30036 0x167c07e81f3033e 0x13f433e824d15a6)) (q (w 0x29d41b241c98086 0x2b4c2cf89d7004a 0x19f402184fd049a 0x265c3c441e981fa) (w 0x35d4193829d068e 0x5aa0f9c08309fa 0xedc0e581f30ad2 0x105401f84070bca)))) (q (q (q (w 0x1c402847b090a 0xa41c2855b0036 0x934569859f02f2 0x16241e0804309fa) (w 0x7a40d5867d0392 0xfe07e80030066 0x198c24881c11331 0x3bc01f8ac9172e)) (q (w 0x1c1c2855b03d2 0xa400d80fd0006 0x2b4c2cf81790066 0x13f4021867d049a) (w 0x284469f816a807f 0x3d5431f82250ad2 0xfc0ad825d0052 0x934569859f02f2))) (q (q (w 0x3be33e84fd0086 0x347c004830f1e81 0x8c401285451ebe 0xfc12e80ef031e) (w 0x934569859f02f2 0xfe33e804309fa 0xc4454381b91a6d 0x3be33e8d610087)) (q (w 0x2a3a07ec1b9154d 0x121c07e89b3038e 0x5cc33e80ef1592 0x1aec4d3810881df) (w 0x2b2433185391c8a 0x3142408487100a 0x19f45c482df10a6 0xfc0778173004a)))))) (q (q (q (q (q (w 0x9cc14a40ef8052 0x23bc0adcd750213 0x121c48b41ab8622 0x6540c7819f1486) (w 0x290a0cfc1730066 0x71407741c9941e 0x184c56482d30cc6 0x67c0148481090e)) (q (w 0x3bc0d582de81df 0x19aa077c4fd033e 0x1c346d489531f2e 0x67e4328af30e1e) (w 0x20e20d5cedb10c9 0x149c012803f033e 0x8c40118008833f 0x12440cf880500ae))) (q (q (w 0x182c56486150cb2 0x7247af80290cfa 0x22011c2df05c6 0x19f402b82311e82) (w 0x9043c5419f804a 0x20e4012808310ca 0xc4c29c819f100a 0x3d7c293803f0cb6)) (q (w 0x354423d82df004a 0x67e17081c90046 0x6420d83bf1199 0x2404381f9040e) (w 0x8c41168d7b07b6 0xcac2af801b00ae 0x8c23d8485033e 0xa448884fd0cfa)))) (q (q (q (w 0x3d7c012803f0066 0x6616f81c901de 0xcac4cd8d7b0035 0x940b540238cfa) (w 0xc4c762816a833f 0x19f400c81790046 0x9401f80330052 0x6616f81c901de)) (q (w 0x95c00d80251d99 0x3bc13a80188047 0x72612088648033 0x18c41c806d167a) (w 0xed4402802d18ee 0x82c1028561045a 0x94019867d0076 0x36940778179018a))) (q (q (w 0x120430982d30cc6 0x3a401484871592 0x8ca00cc01901da 0x184a01dc9c903ca) (w 0xa52031c2d7090e 0x9cc0e5c2d112aa 0x79600c84fd0c1a 0x24243038f6f0921)) (q (w 0x18fc1898fc3095e 0xa400d819b03ca 0x79600c80630066 0x5ac4f280850011) (w 0x24120f4c0250336 0x3b1404188650482 0x7a44028839033e 0x94293867d02f2))))) (q (q (q (q (w 0x79400c817b01de 0x13f40ad8f5f0052 0x2afc6eb81a682b7 0x1d840bc8e230282) (w 0x64031815b052e 0x13f433e8f5f01de 0x19f44f240198066 0x56e33e8c8e81df)) (q (w 0x6a401080ef0349 0x3be0b980330032 0x19a01bc183006d 0x19441441838016) (w 0x67e203806590c6 0x66201dc67d0075 0x19540038c79090e 0x647aa863f0cae))) (q (q (w 0x5cc2b083bd0052 0xda0ccc4fd0066 0xec0cc808901ce 0x3bc01f84fd0036) (w 0x3d5431f86570caa 0x5cc2b080290032 0x2a743f240378066 0x5fa022c0450fd6)) (q (w 0x21c4ee8e390882 0xdc01d8255010a 0x15841d780450036 0xfc01984fd0cfa) (w 0x3d5431f80ef02e6 0xde29c80290032 0x20c022c03b1009 0x3b14032417f80da)))) (q (q (q (w 0x13f401f867d006e 0xa400c8f550c7e 0x66614288aa806f 0x13f401b80f700cd) (w 0x2c440d040378032 0x6840bf81a28343 0x101c01b41a19352 0x349c12b8b330bd6)) (q (w 0x6840bf81210036 0xfc27e867d0016 0x647aa861501de 0x486102822c806f) (w 0x5fe33e801b04a6 0x4bc03686490e0d 0x13f44d4803702fe 0x2c2201bc0ef007e))) (q (q (w 0x13f433e8091033e 0x5fc01b8161007e 0xa400c8f550c7e 0x1c044409181de) (w 0x954090412f800a 0x95c0a5419f8cfa 0x3bc27e819f02d6 0x19f409080370122)) (q (w 0x6c033403781de 0x13f4048800b006e 0xd3c0b340378032 0x8ca048c037068a) (w 0x1b4041880503c6 0x52e58f87e081df 0x82c478419f902e 0xdc048801b03c6)))))))) (q (q (q (q (q (q (q (w 0x64019867d02e6 0x44c0a482b2806f 0x121c0bc81c10386 0xa46ba8ac908f6) (w 0x2e941384091806e 0x2445a784af1212 0x2c443fa4091806e 0x526571885510c6)) (q (w 0x19f4048822d039a 0x24600d84fd007e 0x8b46b083391ae9 0x19f4048817904ba) (w 0x24600d8037007e 0x8c4116808712c9 0x686109817904b6 0xdc33e801b0122))) (q (q (w 0xa9c3784091847e 0x2b8c2b48d4a834b 0x20120d3c67d0016 0x29cc66f87c90342) (w 0x205c3f080cb034e 0x6433e809102f2 0x255a048c23f006e 0x20e44a0895b18c2)) (q (w 0x25cc58187f7068e 0x218c0d381bb14f2 0x13f442a817910d6 0xdc00c803f0122) (w 0x21ac15188628123 0x4b40b788388343 0x205c41481ad0ad2 0x19f442a817910c6)))) (q (q (q (w 0x3d5430a863f0342 0xfc00c80370122 0x4ba00cc02909fa 0x9741178ad51226) (w 0x2b52003c00703f2 0x19cc19a85eb039a 0x107c26187510d4a 0x1e12e800718f2)) (q (w 0x75c04180cb02a1 0x6c40287e119c6 0x20a409683c7000e 0x5e442a8863102e) (w 0x3d5427e80290cfa 0x222a003c0330032 0x3d5431580070416 0x1e00c80330cfa))) (q (q (w 0x16a40118abb1335 0xcc488867d02e6 0x34fc03240238032 0xde33e85ed080e) (w 0x19f41c28d3f1e71 0x169c0bc802d007f 0xa433e8853006e 0x1c01184fd0032)) (q (w 0x9b4074816a805b 0xb40bc802501fa 0x20e2003c0070046 0x20da011c0250356) (w 0x250c3518823112e 0x8d407e80c5114a 0x19f4011880510a6 0x8e0b980250a4e))))) (q (q (q (q (w 0xb600d80e91c19 0x8e00384fd0045 0x2aea01bc47b1e7d 0x1a8c389406594b6) (w 0x20a441c81a3104a 0x8bc116806d00c6 0xd841058205023e 0x9429384fd0cfa)) (q (w 0x246468885480c7 0x5e208fc8a90345 0x8e00c802300c6 0x30b2031c4871f31) (w 0x260443288691122 0x23e047880e82a3 0x207441f82ef10f9 0x5be096816e8343))) (q (q (w 0x1ee43d1861502a1 0x3d5431589810066 0x68e00380190046 0x1e8c4308db510d1) (w 0x6a64c088650f72 0x57c63283b112fd 0x1f843098c790922 0x22fc179841f092e)) (q (w 0x218c40b88290f3e 0x2194031885510c2 0x29e44b981a905c6 0x13f430a862b1302) (w 0x18ac01981a310d2 0x6400380231eaa 0xbcc11e87e0800f 0x1ee43d18db502a2)))) (q (q (q (w 0x20a44328869025a 0x260442a8861102e 0x3d5430a803309fa 0x18e1268b488047) (w 0x201403680c51e39 0x20a477a88d11502 0x168c0bc81a390aa 0x13f4031898115a6)) (q (w 0x83478e41a98cfa 0x341c07684b70c0e 0xf4c0bc8009005a 0x19e42c08f51040a) (w 0x6a41bf83ef0b42 0xa448880231ebe 0x13f400c800700c6 0xdc03240238cfa))) (q (q (w 0x1c0118cbb098e 0x28f2003c0191222 0x18ac65d806508f6 0x1692011c0191222) (w 0x13f42d2402d8036 0x44c01c8168806f 0x30c01b801b19da 0x29bc1a483530672)) (q (w 0x64014867d0c1a 0xe62438007047e 0x50402a8e2b1655 0xd401540558682) (w 0x1540f680090322 0x1c11f84fd0cfa 0xe43038485090e 0x1c00c83530036)))))) (q (q (q (q (q (w 0xae00380190692 0x13f400c83490b49 0x640158353000e 0x22ec514402b800e) (w 0x121c01c86070056 0x33b400d402b800e 0x19f41a48339064e 0x290c30980230032)) (q (w 0x2de2011c0070056 0x19f402b83530692 0x23a400340358036 0x2140b440398c26) (w 0xd4c1a48169845e 0xe40f680350372 0x6433e801b01ce 0x169201ac0070056))) (q (q (w 0xd240d4c4fd06a6 0x290c01a81c38032 0x70a01ac0070056 0x70e01580071486) (w 0xe720f2c7a302a1 0xd4c08e83b1003a 0xd424881c30036 0x19f4015860b0046)) (q (w 0x1c00c80330052 0x5a40c88038803b 0xd4c1a48b79045a 0x11ec309867d0672) (w 0x6c00c8007003a 0x641a98349006e 0x7423d80071486 0x1e00c80070aea)))) (q (q (q (w 0x21943e48d971625 0x6642a8863078e 0x840048f4b0f75 0xdc00d89e5045a) (w 0xce414b829b0cfa 0xd3c79284fd18e6 0xb200ec179068a 0x742f685eb0bce)) (q (w 0xce414b867d0a16 0x3c9427e821118e6 0x1c0bc8345069e 0x1424053802c803b) (w 0xd141a78c73003a 0x5e427e82971e4a 0x3364248401d800e 0xe0c307839d0c7e))) (q (q (w 0xf5c6d0844106fe 0x26ac55f805d0012 0x19f42848345069e 0x74672835109fa) (w 0x18fa010c00702f2 0x14ac307849108c2 0x5046d0822d0882 0x78c6eb834f0416)) (q (w 0xd4400384fd0cfa 0x6c0a5402399ca 0x4541a88d4b0046 0x24b2011c81719ca) (w 0x3c54432834f1352 0x142c67281150046 0x21ac27e8855000e 0x740bc886306a2))))) (q (q (q (q (w 0x26a419d40238042 0x282449585af100a 0x13f467281150046 0x142c0bc801d06a2) (w 0x23fa00ec0070042 0x86257817f063e 0x29a011c06d023d 0x352c53c40298a12)) (q (w 0x291c563802112e6 0x218c08783591352 0xa428588551052 0x94003817904a6) (w 0x367a010c01d09fa 0x3f240eb86b70ee6 0xae42a882910c6 0x23f4407402d8a02))) (q (q (w 0xce45288d10d46 0x319c35c4035804a 0x21844148ce31f92 0x167c13285eb0a72) (w 0x20c42a803515c6 0x142427e80250cfa 0x8400d8805005a 0x1c0bc850109fa)) (q (w 0x4142484021803a 0x5e41ad8020805b 0xd61088aba8043 0x2c1b0802313c9) (w 0x13f400d80210cfa 0x62011c179003a 0x95442a8829025a 0xbbc52e401984ae)))) (q (q (q (w 0x205441b803790ba 0xe47e388628073 0x1c2c3b9886b10ca 0xe600588ad0752) (w 0x242432d86030059 0x17ac01c8007095e 0x84411685210a56 0x142c0118019040a)) (q (w 0x5e428084fd0cfa 0x6c010801d000e 0xb66cb84008047 0x3e8c00588650e5a) (w 0x83c12a8ec30782 0x19f400d80230052 0x84003817909fa 0xa60488aec8047))) (q (q (w 0x20e401cc1110fc1 0x1de4200405d902e 0x1f7a082c56d014f 0x201404180fb0066) (w 0x13f4011806681f7 0x8e010800b003a 0x2c27e83610981 0x33bc30282dd018a)) (q (w 0x4464888035142e 0x2b6c40282550f91 0x35bc38586b51f92 0x20e411a812d10d6) (w 0x16c2e587c6823b 0x47e0ab8adb0106 0x1b5437582891c69 0x32434686991876))))))) (q (q (q (q (q (q (w 0x19f411a805b02b2 0x494094856703f6 0x20dc08f8c87187e 0x1c2c33e885f104e) (w 0x1a9445286a3115a 0x16a08fc00b0cf6 0x2c33e88d1023a 0x1f8408f805b9052)) (q (w 0x13f408882bd0be6 0x6418541118a16 0x4b44028101033a 0x215441488390056) (w 0x13f433e81110a12 0x482080c00b0a02 0x19f4284819d0032 0xb7200cc01b09fa))) (q (q (w 0x72a088c0e91d16 0x8b408882730c0a 0x142c0f3867d0016 0x8c080801b0032) (w 0x13f400381790042 0x47442a4111803a 0x13f40bc80210222 0x47602d88368223)) (q (w 0x474088805b104d 0x40427e80190a16 0x8c0bc801d0042 0x95465b405b800e) (w 0x23dc08580088223 0x50c16e8d070416 0xd842d186050c06 0x64285805b19de)))) (q (q (q (w 0x8c080801b01d2 0x13f40bc801d0042 0xb8200cc0071222 0x63c78b8a3f1f6e) (w 0x346200ec0190cfa 0xe72010c25b0cfa 0x27c425b402393f2 0x57419380230922)) (q (w 0x18c45c0825b0042 0x1b455d867906c6 0x8b411881ef0af2 0x2c0b989110cfa) (w 0x24220801d0a12 0x96c65b80070042 0x5741b140238032 0x740b984fd0306))) (q (q (w 0x16e00c825b196e 0x18540ab81e50d71 0x1b4603860f022a 0x16c59f81ef11d2) (w 0x6ec0df810d19fe 0x110400e85090046 0x32dc00380210012 0x301a011c01904b6)) (q (w 0x66202dc1ef1256 0x209a080c00b11a2 0x13f400581010066 0x5cc1b4805b02ba) (w 0x32dc0108009003a 0xce011801904b6 0x13f4005815d00cd 0x18fc084860e80b7))))) (q (q (q (q (w 0x105a080c4fd0706 0x12b404c84910756 0x38c484810100d6 0x6ec0de805b02ce) (w 0x1b46af8b3f0462 0x740b9867d0066 0x32dc01080090882 0x8e011801904b6)) (q (w 0x3aec2f7857915a9 0x129c5cc40338cfa 0x2a4619806680b7 0x13f44bf849101c6) (w 0xe7400484410016 0x2b2c01f80210702 0x7400385090046 0x1ae00c825b196e))) (q (q (w 0x1184307829b00cd 0x2b2c01f806b0952 0x7400584fd0046 0x32dc01080090882) (w 0x2e8a00ec01904b6 0x18ac55d805b1476 0x208a011c0191222 0x2c41b87c51c1e)) (q (w 0x21941278942807f 0x7400588390f92 0x347c2bc8ee8803b 0x97433e818f1b0a) (w 0x2c4ad894080d7 0x31452b82ce8133 0x2a613986090922 0x1ac080c0991071)))) (q (q (q (w 0x1ae0038019003a 0x156401181f717c1 0x9740b980070cfa 0x7600e806b0032) (w 0x20428483371009 0x20419b406b8036 0x7403580068213 0xd9430288ca80d7)) (q (w 0x6fc0e38b8905b6 0x6544bc410b82e6 0xd942bc8a2d1256 0x42c67f85eb06d2) (w 0x5cc00389110cfa 0x68a035c06b0032 0x704284800b1b56 0x6427e806b0212))) (q (q (w 0x201400d80070a12 0x30642c2406b803a 0x17a451788c9022a 0x18145cb859d0052) (w 0x9b432e86630106 0x13f433e82350382 0x16c2ac80070a12 0x2e0424840298032)) (q (w 0xe1451e83ab0c06 0x17ac2ce8083172e 0x19f441c80290bde 0x6c40280070016) (w 0x6402d8559003a 0x10c6ec402980d6 0x6433e806b0052 0x10e0e488388053)))))) (q (q (q (q (q (w 0x20e40218039102d 0x201404180398016 0xa6014801d0036 0x6445e801d1685) (w 0xa5c0d1401d8052 0x6427e8029003a 0xac402401d8016 0x3f451488530053)) (q (w 0x5cc28084fd0cfa 0x1c00e850b032e 0x2e24014402b8032 0x14d40e281c700ae) (w 0x65c015848b147e 0x6428084fd0cfa 0xa6003801d0a16 0x205440d84a3101d))) (q (q (w 0x1f6c58588228057 0x10e0058811106e 0x1554098847f0cc5 0x1f7c0b787e480b7) (w 0x17c42a406b8fb2 0x10c40b800b00d6 0x7400c84fd035a 0x3c3e040438052)) (q (w 0x1cc118823504b6 0x2c048400f80da 0xfa007c00f1052 0x20dc41188d11362) (w 0x64c02d800b001e 0x19f4021801b1a56 0x74285801909fa 0x402007c029000e)))) (q (q (q (w 0x1de4202403f8052 0x2154431810f1b3e 0x33b446181cd00da 0xfc098805b070e) (w 0x140427e867d0326 0x1c00e850b0032 0xe4402400f801e 0x20c014800f0036)) (q (w 0x1c1a007c00f100a 0x1c285800f0452 0x17201cc019003a 0x6a40058749046a) (w 0x3c11480290036 0x1c00c801d0a16 0x2c07d40398072 0x201400d80390056))) (q (q (w 0xa400c800f0452 0x13f400e80070a16 0x218c0878104801f 0x101c402858b0106) (w 0x142c6028229100e 0x64135850109fa 0x19a00ec00f000e 0x3c27e8347004a)) (q (w 0x67a014c019034e 0x9427e8029132e 0xa600c81a7001e 0xd743188d3f02c9) (w 0x244401489031196 0xa600e800f0032 0x1b401cc2091051 0x33fc6f68d5f039a))))) (q (q (q (q (w 0x58c33e84fd0692 0xa400e801b02be 0xfe007801904d6 0x167425680a9102d) (w 0x25a402a817b1332 0x4bc56a8cd71c26 0x29640f7806d14be 0x57c019803f13a2)) (q (w 0x1424014801b02c6 0x13f433e826b003a 0x3c0128019000e 0x13f44cb81ce803b) (w 0x640af81a702c6 0x35a47414029801e 0xce0b9867d0a16 0x1ee4501851b10c1))) (q (q (w 0xe141c389f902f6 0x180c31884ad0922 0x38e4034867907f2 0x24440f885790afe) (w 0x106c0af81730a02 0x8c00e898102c6 0xa41a480330a12 0x6400d82590636)) (q (w 0xec201fc00f000e 0x12b430783bf090e 0x168433983850186 0x22414e88f71632) (w 0x6fc0de8191025e 0xcc01f822d045e 0x57c20d80290692 0x6c0b1831b04b2)))) (q (q (q (w 0x9400c80070cfa 0x22c014c01d001e 0x94011801d1302 0x8e0078349001e) (w 0xca01fc349001d 0x260407d404384b2 0x15543158d3880ab 0x10c402802b00aa)) (q (w 0x13f4011850b007e 0x3c0128019000e 0x1f22003c029003a 0x1fdc0b0801d95d6) (w 0x229435186210047 0x215440b87e10196 0x940148007034e 0x1e27e8019001e))) (q (q (w 0x20e4746828b1155 0xb3400e87f702c2 0x1f8417980cb0c42 0x1ee434f88a50d46) (w 0x20e44ad836e801f 0x352c00cc8ad0e16 0x12fc20f874a8053 0xa40af89a9132e)) (q (w 0x205c452874f001e 0x352c43480070cfa 0x88a007c4fd10aa 0x20e43f082ff004a) (w 0x352c00780251e86 0x62007c869000e 0xadc243800b05ba 0x18cc158860f06ae))))))))) (q (q (q (q (q (q (q (q (w 0x2e52007c007001e 0x29c438b88ab0256 0x205c3f080cb1616 0x2ecc00582e30632) (w 0x183c23d8e870cbe 0x1c31782a50be6 0xac427e8855001e 0x3e442c44007800e)) (q (w 0x235c004400f8b02 0x206200cc305148a 0x2e745d2402981b6 0xfe1ea81368057) (w 0x10e2848aad001d 0x1563178aaf01e5 0xa202dc0db14d1 0xa623a8473071a))) (q (q (w 0xcc402681fd1715 0x9742f0405d8666 0x1d4121891a80bf 0xe34281875a80d3) (w 0x22e02c8c2a80d7 0x11c2048c62b1479 0x20c48f40a98d46 0x279a061c67d00da)) (q (w 0x108207dc6b71246 0x3cac40a40fd80fe 0x4266af8804820b 0x422085c09102f1) (w 0x19f44558e4500da 0x682084c8a50d46 0x476005836f15e6 0xea439480a91eed)))) (q (q (q (w 0x3982054c083078e 0x1c681411f8626 0x383474f4121800a 0x5062f98b9e826f) (w 0xbac61d8eb70d29 0x1ec4a2414385ca 0x354719407b83aa 0x6dc0d7851681ab)) (q (w 0x34cc1f98a628297 0x1b2c0488ba082d3 0x5be003867e8123 0x35aa0bfcb650499) (w 0x3d4c32f418395b2 0x20b4281882a832b 0x686687881a8333 0x152a0d1c1d711a9))) (q (q (w 0x1b540f041a78ee2 0x13f421e8b4a8353 0x6de003890c835f 0x2d22048c0350121) (w 0x7062db859b169a 0x89c69981b91095 0x71e29d8f688387 0x7266248d450709)) (q (w 0x21820e5c79d0c51 0x73e45687a1193e 0x2194431899518dd 0x2194754886a83ab) (w 0x7a63a1847483cb 0x7ce52e8889112d 0x1d820fac0051aed 0x290c22380b1015a))))) (q (q (q (q (w 0x1e6c02b40ad852e 0x8140fc8be10006 0x16ec1308d6111e2 0x78c12b8cd68163) (w 0x399454b41f78336 0x83607281f4840f 0xe141d5848d16a9 0x2f6c2dc800715ee)) (q (w 0x2c0455b8977070a 0x8462a68169172e 0x18b424780f90cbd 0x2a6a07cc0070872) (w 0x1c1c084a70872 0x89e06588968447 0x2cfa114c1611071 0x1c9c66e423d8fda))) (q (q (w 0x2c62a680b0848f 0x9362dd83451365 0x1afc2708c5f0fed 0x16ec0af8c5b0cf6) (w 0x316c2ac8d4b049a 0x592129c667049a 0x94e1298165868e 0x24c2f6858b0f59)) (q (w 0x316c2ac8d5f1a96 0x93412981611352 0x9362dd84b90cce 0x94e5fa879d0c49) (w 0x9a60f785bf164d 0x49c538809f0985 0x30ca093c8a50e9e 0x984126426d98ee)))) (q (q (q (w 0x9c618c8e9c849b 0x1d7213ac9251ee1 0x253a0dfc173037e 0x7341154285855e) (w 0xa3e2a68e72851b 0x20e214ac36b13e9 0x38450b429b804a 0x7e601281f90012)) (q (w 0x3afa123c2470eb1 0xf0419742a38b7a 0x2e44276841f09a6 0xf046ca84d28553) (w 0x109c30042af94c2 0x1dfc34686cd04fa 0x17242cc87810efa 0x12c0088201036a))) (q (q (w 0x35e41108ca5074a 0x10ac45b867b1292 0x3b7c1f18a79137e 0x904779404b8a06) (w 0x185c471427d83ae 0xb1e2818fc68567 0xb2e039889315d5 0x1a946538e990661)) (q (w 0xe12169c2810df6 0x219a07ccb9701f2 0x320443342d5898e 0xbe6012881685c3) (w 0x205c3e4806910c9 0x1a61e8880510c2 0x87a180c0db102d 0x1a7c0be8e270366)))))) (q (q (q (q (q (w 0xc2e35d89310d72 0xc3614182771379 0xc6e64a8b530015 0x23400581651929) (w 0xd246a5408d81ee 0xb3457a8ce282cb 0x2122191c00b004a 0x242424b86131252)) (q (w 0xb3c2ac893904e6 0x142c4308ce302f2 0x1a7c0128af50686 0xd14109801b0e7e) (w 0xc96005831b063e 0xb3c3b682a70d81 0x2654671814b1d56 0x219c2878b2f10c2))) (q (q (w 0x1f8400d8323064a 0x218c0e88213004a 0x1904501869f0b8a 0x594005831b016a) (w 0x1c40ac86b9011a 0x2a038c00b192a 0x2884738408d8692 0x352c0c2886115b2)) (q (w 0x52e005831b068a 0x5e4287860317a9 0x9456c8e71165e 0x59600583451a96) (w 0x390a191c3430015 0x6b436186e504a2 0xb3c153832302f2 0xdac1a2814b059a)))) (q (q (q (w 0x171443181d10016 0xc6c64a8071011a 0x1c600583750d3e 0x1c603886b91c89) (w 0x219a0a5c2f90015 0x107c1c38c551f02 0x1854285886102f2 0x14e42ac848f0926)) (q (w 0x12bc4aa834502ca 0x1f8418f801b1212 0xd240b2c00b1a96 0x36c42480cb018a) (w 0x218c18d814b00e2 0x1c664a800b0426 0x3da2128cc5b0015 0x28ac153c8d5111e))) (q (q (w 0xc6e06d814a85f3 0x21445038bf91091 0x1c419887050d46 0x2ac057882904e6) (w 0xd74601829f102e 0xac400580250692 0x3c5443040af8106 0xcb44e68367030a)) (q (w 0x2122191c14b1a96 0x31406580db02ca 0x94456c88610dea 0x9cc03882130016) (w 0x5e2192c14b10c6 0x6141ac886115b2 0xc9441489cd0646 0x2c04180af0296))))) (q (q (q (q (w 0x2be43182b104e6 0xc8e2858d6302f1 0xa7c059862b1976 0x2b8c1a4835b1806) (w 0xac400580251302 0x143a057c0af0167 0x942a68b2f062e 0xe1473d8476853f)) (q (w 0x5ec29a8a4f070e 0xb8c37d873f1c4e 0x204c3fe877b0eea 0x844015856f1092) (w 0x140428781690b16 0xa7c0c185eb0bde 0x942dc854d165e 0x6144bd41838016))) (q (q (w 0x218c6a5818310c2 0x1f84065821300e2 0x294c714429f8296 0xd5441487f70236) (w 0xc5e0a5800b0686 0x20a2192c3770015 0x314424811b02ca 0x1b745fc8e590fee)) (q (w 0x1a8c0b1815f0f92 0x3dc04182210dbe 0x60c4308185053e 0x2c4318d4b0296) (w 0x219a0b2c0710426 0x2fc400541838c26 0xf044ff8854853f 0x100468081151092)))) (q (q (q (w 0x248c397833519b6 0x1d411086d90dbe 0x6142038d3f0f92 0xc9e0058025102e) (w 0x4544248e1d1049 0x248c50183351afe 0x9440b86d90db6 0x17c478585390016)) (q (w 0x9ac0578af1064e 0x301443081850a16 0x20a41ae8025102e 0x59403888630692) (w 0xa0402843278016 0x2c0128817030a 0x144193886680a3 0xd244148c0510c2))) (q (q (w 0x146005816510c6 0x14405786730c19 0xc9e288850b02ca 0x1b72053c0a70ae1) (w 0x387c0bd88490636 0x21545208385149e 0x1c404180a7078e 0x169c2c58863015e)) (q (w 0x201c20385b900a2 0x9ac0b2832710c2 0x1e3c20140a78016 0x201c2038083139a) (w 0x140c43085b90aa2 0x1c0c48a89e10ade 0xd2441482810662 0x2c1358025102e))))))) (q (q (q (q (q (q (w 0x162c05388670a1e 0x594431807100a2 0x1fda028c165053e 0x17e40c140a79722) (w 0x2b8a0b2c41f0a02 0x1444c0431b80a2 0x25bc0b6810c864f 0xcc4140886702db)) (q (w 0x205c41487f704ea 0x1c40128327063e 0xc6c1ae8349015e 0x3a9419842758016) (w 0xc740b688670502 0x20a43fb87e102f2 0x2bc0388025102e 0xd5c1ad835d0692))) (q (q (w 0x5b613a800b0636 0x8743598243188d 0x1c400580250442 0x5b4193421d80a2) (w 0x185417c416d8106 0x171c37983a105c6 0xa9c36c87730ade 0x90e32088d50a06)) (q (w 0x89a13acb8d0a5d 0x1fda07dc12d01f6 0x18ac19142279636 0x1bc4dd42a792de) (w 0x8e4173800d018e 0x86c65382cf0442 0x1c42aa852f02f6 0x1be0d6828102da)))) (q (q (q (w 0x15bc11c82e713dd 0x140c12186f30ae6 0x1c43e7806f10c2 0x6b4431864100a2) (w 0x90c0378860818f 0x84c06388850f92 0x872037c86300e2 0x12bc55a40c79396)) (q (w 0x31c55685550966 0x278434f806f0fc2 0xcc438187011262 0x143c41481790502) (w 0x2bc03882a710ce 0xd5c1ad866702da 0x1be0a5800b0692 0x1a8c71481630fc1))) (q (q (w 0x219c14083310e0a 0x1c441487f7054e 0xd241ab835b015e 0x1bc0a5800b06ba) (w 0x1460288ae3064e 0x336c6bf823514c9 0x252448a88b7043e 0x1be0c287450e82)) (q (w 0x11da038c41f03d1 0x5e2057c38d00de 0x2e7c1c240c78aba 0x5b605a8e87144e) (w 0x219a10dc3ad1a15 0x20c057421d9216 0x30450a8532815f 0x52c0bd818510c2))))) (q (q (q (q (w 0x14347a88a9a8183 0xe14316845d068a 0x9942cf8b591a66 0x2e5c49c816d02f2) (w 0x2c02885b70426 0x14347a8890c8487 0x5e4316859f068a 0x15342ac816d070a)) (q (w 0x2c02882130aae 0x2c1328b4682db 0x2c8c00542e78b6e 0x5b4173866305f3) (w 0x304670416d80a2 0x33c3e481790c5e 0x1f8411a826f04d6 0x19545ce82e717c2))) (q (q (w 0x21240b6865908c2 0x52c02885b70486 0x26aa060c00b016a 0x2c2db8b0907d6) (w 0x15643a3416d8706 0x3042ce816d1442 0x30600580510b6e 0x5b606082f90cb9)) (q (w 0x52c02885b7015d 0x30417c8e7110c2 0x94466440af892e 0x143402885b70426) (w 0x5b42ac8e710be6 0x1442ce80c105f2 0x90c0db88668487 0x1440578849172e)))) (q (q (q (w 0x243400388a0815f 0x1f2403a806e836f 0x12d4214816315d2 0x21840a585b71092) (w 0x2d9442a8867092e 0x155c1c181b70a1a 0xbe4738821302da 0x1be00580510182)) (q (w 0x52c03789551c91 0x1be05780c105f2 0x1bc5cb8b9d0fb9 0xbe432f814b015e) (w 0x2264028406f8182 0x1cbc56b40af80de 0x145c07c87671092 0xfac05785010a1a))) (q (q (w 0xd1410285850782 0xb9c29c85b716b2 0x21840c28ebb080e 0x1bc2cf82651a66) (w 0x1be005814b00a2 0x2b8a057c4fd1219 0x306005806f06b6 0x21541a480fb1051)) (q (w 0x94037881715c6 0x2ec55d40fb8016 0xd6c063844482db 0x12bc78f8d5917ce) (w 0x3ec3f0831f1212 0x2ac4005816d10ce 0x31e028806f15c6 0xbe45cb86730cbd)))))) (q (q (q (q (q (w 0x14406385a30b42 0x1f82063c06f15c6 0x6c003886701f6 0x28da063c213018e) (w 0x2e5c7ac40fb8b0e 0x3ec5e4850c82db 0x5e40b6837f0b42 0x2c1ad835705f2)) (q (w 0x144558806f15c6 0x16a063c0c709fa 0xd743b487f70d7e 0x140429c81850a2e) (w 0x3ad4263810d10c2 0x94424881700a2 0x2b8c06383491052 0x1bc06082f90016))) (q (q (w 0x2fe4534822680b7 0x36c57183491052 0x31c424806f102e 0x1be4351800b004a) (w 0xa0442480db059e 0xd24414805b10ce 0x1bc40b8ae3018e 0x61402dc00b004a)) (q (w 0x2c012881710c2 0x5b62a9821a81f7 0x15540b68f930cb9 0x16c0bd8bf11c76) (w 0xbe407d8ab10036 0x1bc57180c70182 0x16e02882130016 0x352c0058117053d)))) (q (q (q (w 0x1be02d898100a2 0x84c00583490f5d 0x16c6a5898100a2 0x21540918abc8183) (w 0x23441484d91b8a 0x1d3c3b486a504d6 0x1d1c29c85170ece 0x1442cd85b717e2)) (q (w 0x9440b81851302 0x1bc43080c10a02 0x16c6a5835d0fee 0x20c42c2408d8016) (w 0x34fc3e48c7100ea 0x252404688cb0c62 0x3ec429c85170ed2 0x2fc413589030e8e))) (q (q (w 0x1446a5859b0b6e 0x205c43081851302 0x1404005802500b6 0x14603780c10a1a) (w 0x19746af806d0411 0x20a44c08585039a 0x1e9c27483ed02f2 0xd241ab835d06b6)) (q (w 0x19d402888050b7e 0x16e00583750cee 0x1be32e8dd31ead 0x2c1a4835d0071) (w 0x37144c0403980da 0x5e4037803900eb 0x16fc33a835706b6 0x2c1ba8051100a))))) (q (q (q (q (w 0x5e201cc1cd00b6 0x19d41ab835b00de 0x23602d800b06ea 0x5e44c08d5f19fd) (w 0x16fc005835706b6 0x234060c051100a 0x1d404540398072 0x8bc2c2817900de)) (q (w 0x19dc33a835706b6 0xdd402888050b7e 0xe601c805b0016 0x9440b838d1119) (w 0x24c3e484070016 0x3af45c1841880b7 0x16c424406f9f62 0x2184049806f02de))) (q (q (w 0x3044c08ebd022e 0xd6c2df803902f2 0x2c1ab8051100a 0x12bc6af8ba48073) (w 0x55c3f0884900da 0x1444028e291546 0x9440b86a30016 0x20a41ae87f70236)) (q (w 0x239a02dc00b0692 0xcd443381cd1d6a 0x46c02d870513ce 0x2c8c40b88290fee) (w 0x940bc8039016a 0xd241ab835d06b6 0x14440285bf0016 0x1c1201cc00b06ee)))) (q (q (q (w 0x26ea02dc3351dce 0x76c0e9809f0556 0x15bc30085fd002a 0x22dc4f089af0a36) (w 0x1c444b687030e02 0x5ec2c581ad13ce 0x218443185030502 0x6fc2f58d7b0326)) (q (w 0x2c1a489810b76 0x14440283250072 0x46c3ff406f853e 0xd7445b8d790c96) (w 0x1a740e540758016 0x74c22986470556 0x1e4c19886010bfa 0x140c33380750e06))) (q (q (w 0x107c26a885480eb 0x15b430083c10976 0x1d4169877b0f2e 0xa04281806f022a) (w 0x19442c581ad10c6 0x35ec0c9886102f6 0x26042dd81bf0bd6 0xc9401c800b0692)) (q (w 0x1be14f8051100a 0x19cc0378f5510cd 0x6fc2f58d7b1ad2 0xc944c085bb053e) (w 0xe4028880506b6 0x2c01283570692 0x21244aa87e080df 0x17f430a8aa31c52)))))))) (q (q (q (q (q (w 0x1c1438086a3135e 0xd743fb82f913ce 0x2b8443085030502 0x218c02888050a1e) (w 0xd6c0bc82a710ce 0xd5c03780b50166 0x1fdc08d800b0072 0x20a40a5800b06ba)) (q (w 0x56201cc00b0692 0x35d4433406f926a 0x22e306886680eb 0x2f82046c0391a95) (w 0x2b544788173063a 0x16ec0468039004a 0x2c028880504c2 0xb3417180268127))) (q (q (w 0x32c0ac86b90d3e 0x15340b4802b0fc2 0x335c0bd808d0126 0x9842dd822f00da) (w 0x52c0058051100a 0x9e01c8ae30072 0x2da015c03915c5 0x219a049c1810312)) (q (w 0x81401340b3832a 0x197c49c8a20816f 0x2c015808d05f2 0x2fe46c089c68183) (w 0xa0419887050d46 0x2c1308027039a 0x36c02888050b76 0x29f412840c78296)))) (q (q (q (w 0x30605b80c081f7 0x984013803901f5 0x14440285bb0016 0x1d2c0bc40fb811a) (w 0x2dc17c8be10ab2 0xe44d284b508b2 0x29a208bc08d0182 0x3ec414811b14a6)) (q (w 0x52c0af80db0fee 0x9c0e6802b022e 0x2b8a015c00b1092 0x2014192802b0b76) (w 0x2b8a015c03900a2 0x201401580071912 0x5e2015c03900a2 0x12bc52687e1062e))) (q (q (w 0x9c0e6802b0182 0x2e046800b016e 0x20a400580c71091 0x2b8c015886701f6) (w 0x9e454800b8072 0x2baa015c00b0cf5 0x102407e40399266 0x2c59b40518816)) (q (w 0x2de00586bc811b 0x22aa060c12110cd 0xacc41f40c78016 0x198a07dc845107a) (w 0x29aa07ec3211abe 0x19f44c841178016 0x5ec48c81528243 0x734117822d00da))))) (w 0x19f4497414b8cfa 0x5a600587b282a7 0x1720b6cd9d10e9 0x6060d9828105ca))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,16309280983),(5,129),(7,8781708649256550039720),(12,824258249356419210),(13,14966702233),(14,19194314774),(15,1080966727188471920),(16,1004398935513636999),(17,157243115012118),(18,1581239),(19,287),(20,12618608874393092939858),(21,432),(22,1504281447962853390),(23,16040878255),(24,46528334626506628647457288874960748550),(25,579424553153906724231464738985),(26,1139547611231649965),(27,96723216136084338197930039),(28,247725469846388753),(29,70730388533078430749868174),(30,7343088965789655503639749220188186),(31,8966176086146227085451),(32,1121499123901980838),(33,616567590589369617628396077236),(34,70730388533077330768281646),(36,38689574096640875436392466),(37,21270163236108662985882585866734747686),(40,34155512103393492073570314),(41,40686628233238),(42,1121529913650462901),(43,1071953480082833547),(45,32438411804694),(46,777458383382388615679209488424),(47,8892335047412259610793),(49,76473450493254742402875572),(50,9335174031209676570792),(51,981886985563209856),(52,8855473083362116239447),(53,108203325485551235583762519),(55,252231818252828686),(56,1932160244524965910),(58,9298276030114096889970),(61,4722830386070548766731),(64,1116998272919207993),(69,134155586650226),(70,213009),(71,9150449853955188408377),(72,1139547611231650008),(73,31132016818603418980769802),(76,136352328237121),(83,9335052420824926732316),(84,7084031659498214383642),(86,8966135553199758074039),(87,132506923524311),(88,41875732783973988955458268916163723439),(89,75264635300050911911919730),(90,139104932995265),(91,213006),(93,133605495619799),(94,827016490278295077665666449422),(96,1035946121862733938),(97,122607359049743),(99,180238),(106,11437373171306787553299),(111,25993897478173524536410118),(119,1071959527262568463),(120,9187320822455069933703),(121,9187577560622870315190),(124,9187573041627999568058),(125,76171182126824892633342016),(126,75264413894063489994137742),(127,138555110105300),(128,16644571318),(129,828762945340530714),(130,981886985562406939),(131,2351296),(132,1049461320066269206),(133,9335174031209408135340),(134,1139547611231748280),(135,14630608971),(136,1058442131310518411),(139,385050),(142,96723216235200369813626927),(143,1121523313090437255),(144,8228090126223186968715),(147,70374851690515),(151,9866182799),(152,1121523314097250473),(153,120407060603014),(154,1135009920837574749),(155,6899906538517992513686),(156,8080516178031825715357),(159,67103500542408130997485714),(160,9298280541962477576307),(161,960732746783178471124440047654),(162,33853944816850376856051752),(163,67404514350054094482522262),(164,1135039063197958186),(165,6288255146238597554532786523955222),(168,113648177709826069652488308),(169,8523400165387843002538),(173,8892375601248845799566),(178,97863179329587),(180,62129386946608),(182,9150666053128802877545),(183,16309403863),(184,222104838832168),(191,8892402629447102603444),(192,6368961373794592712843636861444142),(193,124258908258418),(204,8634112156672665083962),(207,100065759723546),(208,8634112154473641828406),(209,91277847448039477437923375),(210,34456525938062699905761286),(211,15053083657681976754216),(212,14905446625006609326090),(213,16106659887),(215,1094495120403849351),(216,76171514118675878886400139),(223,71939720392737911536476329),(224,9335137998015014084826),(225,75264524664630714949877934),(227,886401642377635721902182293551),(228,1094503917571219660),(231,9150620958850762547288),(234,109417084915129658790273098),(238,17531121683048928624328710),(239,4722875446258225520654),(242,138554571759663),(244,1932092624492707862),(249,4612095881731566403606),(250,8929061901823173116039),(251,8892172917275381571719),(252,5030616993865876554747850454548614),(257,98967926169768),(259,623996742166783320956839018631),(262,8929061901823173140615),(263,8892402629446565486765),(264,9187573055923462791344),(270,1139547609016713330),(273,1121529913314828501),(274,1121528812057993369),(276,10537279552),(286,1058452027854938254),(287,1094498968694907027),(291,38689795660241639324131342),(294,72846414577305448010981467),(297,2596457950549216114387789847887921),(308,9298240006267967332527),(310,71031291772857638706036870),(312,1121523864255766681),(314,71939646596776408078753966),(318,4169446095850628931631),(322,8523229028602338467990),(325,130845172359183),(326,792729752825872427),(327,623997044324505298112966164651),(330,532536),(333,1499200),(336,1089987120515678387),(337,8966176092743229816966),(340,4126130632636805403974371225820104741190328347),(342,15385107005820423782420),(343,7708211985079540732558256110395490),(345,563016481593237611),(348,9298280542513307254996),(355,109412398879118454434881627),(357,100955858475349576912601105),(362,9335174026812032729202),(364,824250001340702771),(368,1017933926738837618),(384,12214525975),(385,100616656707630),(388,12953542780),(389,10588822941716588077070),(390,284758549830683712087677796358),(394,828762948696744074),(415,9187455941986816770182),(438,12765664862997775466522),(446,216059672625224),(459,8781690634857973473415),(461,8892371099301103132841),(468,3408064),(481,3357685765020355543046),(488,16107307089),(492,8634076146023963771018),(496,1630361895557636173),(498,183624683593798),(499,21476409400),(503,1071985919098724522),(506,8781474434036232544391),(507,139104932790453),(511,1378133375638200343),(533,3473536),(535,9335174030110903435433),(548,8523413698176286384262),(549,599232500440088165882096926854),(559,75264635318068610969821394),(561,1004398935782244491),(562,995394484165582994),(564,9335146994218279608473),(592,136349643120727),(598,119311441690777),(600,41875732788927864769848743848475754641),(625,15052962048396000591900),(629,121510733349021),(631,8929061902373466005673),(632,75264635367608206870896850),(633,833266548458487961),(636,8966117539351138853014),(654,119860459298963),(660,73148646198845036336513074),(664,59822521210098784730594229708680224808),(674,1085468127255666827),(675,4722929492202868973616),(689,5111781311226268831380319266767016),(698,139100771745960),(705,1062978719843737770),(711,131953073455153),(713,114852565094406983399596124),(715,33853944816841031007174696),(745,1288135606568878139),(746,563012083009585200),(753,9187482952041386860713),(783,16175054894),(795,8781708621217057087630),(816,1121523865061097589),(824,1932092074401251350),(832,563016481593196636),(834,68726725247041),(835,544997684231733304),(836,1441218405574451217),(837,1441278886633414721),(838,213856219643910),(839,13651153631026661179442),(840,216055242899462),(841,218254266155014),(842,213308745809960),(843,34456525915544702910005266),(844,222652312666118),(845,224851335921670),(846,224853617901608),(847,3449143),(848,4612194984014522097681),(849,3514655),(850,3547451),(851,4612194984015327617106),(854,827018908129600988872463540271),(856,3514649),(858,3383583),(863,3547423),(864,216057524879400),(866,220455571390504),(867,3186983),(868,3186987),(869,1139547611231617208),(872,3318099),(875,4722659243236857823246),(883,3186995),(886,999917328266371207),(888,34456525915544701768908806),(891,1139543212648317098),(893,3547447),(895,70372704010266),(899,1425423),(905,129361814882706616601763866),(906,3547457),(907,576491542320398358),(908,9335174031209609765079),(909,8486367065094702358570),(910,4722776358269995270214),(911,4722848424660730306640),(912,224306009833544),(913,1080990361923018823),(916,3506368),(919,3514703),(921,3187027),(923,136905573990581),(925,1445774783236685846),(926,616563963369134864528970277043),(929,3514711),(935,3514715),(937,3431499767861029175324),(940,1504264402646474766),(941,13208413754460270772294),(942,71939720181063231424790694),(944,1094477526070411414),(945,1058470172212715693),(953,3416427),(955,124830593980743725642899485),(960,37480832969660159670714408),(970,69823804974938738677637293),(975,1558304301049856059),(983,9335137998015013798062),(986,3383631),(988,3440768),(989,1080992568060379280),(990,28723617905),(991,8634076146022420430995),(998,584378429263391017159820189743),(1001,75264192524140601371189414),(1015,9150404801458388541468),(1018,576520133112717354),(1022,75264524642103368145567896),(1028,824257699600760999),(1030,73451025178174335816687755),(1033,117659959230487),(1042,119857236893723),(1061,75264524642109965081100456),(1088,133605495578802),(1089,1094495120471548102),(1091,14832836817),(1093,76473708761184222754242733),(1096,136354877808745),(1098,576496489585655825),(1099,157236270161942),(1100,132506923581613),(1101,3088705),(1102,12482994203),(1105,13872496542763753201752),(1106,3506304),(1107,1053912687723634714),(1110,3383424),(1113,3099395317540793450536),(1114,576527280542253112),(1115,3481959),(1116,4722884455657577693222),(1119,544999334170386520),(1123,1094495670428688586),(1127,29058351118),(1128,70374851567630),(1129,1058448728514674830),(1130,11142297321521979711530),(1131,828762948495417479),(1133,1441214007528063023),(1134,1058470169796796589),(1135,55617339787114704177422384),(1136,108205613165563492789141574),(1137,68727262290027),(1138,157236270161934),(1140,1094477525801844870),(1141,282266651374322594358569009170),(1142,11437526296992653131814),(1144,71939572589096243238879400),(1148,1085496714558021771),(1149,9335110967619747274927),(1152,10537345088),(1156,1121523864993988761),(1158,16175161566),(1166,224854087524358),(1168,1040428282691068039),(1169,3416379),(1171,10537107514),(1174,4612194984015327617050),(1176,3481903),(1179,463918595878346769),(1181,1292580925569687590),(1183,8929174493463661822102),(1186,4722830383870988599310),(1187,4722830383871055749134),(1188,3547439),(1189,6125552635188981368508883293814790),(1190,71937727887666724293689483),(1191,1040432131183337622),(1192,139103053766856),(1193,3416445),(1194,1121530462063755417),(1196,136343804387383),(1197,136352328237113),(1198,1121496924475826326),(1200,213310893555784),(1201,842269349062525062),(1202,842267148361449518),(1203,8781708627814328426662),(1205,224307956056145),(1207,1139547611231699122),(1208,1094504467595583658),(1210,15503966383),(1214,101716906614955),(1223,1040432130981970062),(1225,13208413754460270542886),(1226,128658296430691),(1227,14631010331),(1229,74962293218737005958398120),(1230,4722884429266077171738),(1231,1035930179346415643),(1232,576509136654090262),(1233,842274297670213779),(1235,3481969),(1236,138553096110173),(1237,130857655943341),(1239,3449203),(1242,9150638968851158327395),(1244,3099395317538511470598),(1246,32340684347767820887670790),(1247,3416435),(1248,11142315338119445266446),(1250,9150639008432972570679),(1257,13208332681418425950255),(1258,3121467),(1259,1071985919098314891),(1260,1094475326912929942),(1263,8191345281055680061587),(1264,3481963),(1265,139104060407989),(1266,130853629173902),(1267,1414193508872806426),(1268,175926222921769),(1269,1094477526070321287),(1270,986391134678147211),(1273,576519580135342127),(1275,160950038792278780000107315206),(1277,1711436585461702748),(1279,1094495120404332698),(1280,13577366650333239574576),(1281,3449191),(1282,9335146978823103701131),(1283,1094495120403939478),(1285,999917328870744214),(1286,999919527894032538),(1289,8191340776356541169818),(1293,8634112159971199967296),(1294,2398342472199779450895),(1295,9187577558973267247304),(1297,532528),(1298,1914056233065988110),(1302,1094477526070542490),(1305,1121530462131003561),(1308,133605831188693),(1310,136905573990569),(1312,1139544311086096562),(1313,1094498968359362743),(1314,100617461899411),(1316,32438948700174),(1317,563016481593032760),(1320,1099011915513651410),(1322,8634076146574324023500),(1324,1058448728514699406),(1326,175930249584696),(1329,1121528813870252208),(1330,1085498363892015185),(1331,12550733981),(1334,9335124487216131956941),(1335,1099011914909311159),(1336,8590147606),(1337,8590114833),(1340,3408000),(1341,70372703944730),(1344,70374851567638),(1345,74961592138866218083991577),(1346,576517383058546710),(1348,100616656593031),(1350,307042983687456023622700843014),(1352,576509136654090295),(1354,1085498366912831664),(1356,10537345040),(1357,8486502191785355919560),(1361,157236001693722),(1362,73148646198845033249505318),(1364,1058470171944280203),(1365,116010826260627),(1366,9187550532427432263849),(1367,1121529913046130869),(1368,15772475614),(1369,1396163716999209010),(1372,8523400165938068603033),(1373,1139547611231781084),(1376,1094503917638443174),(1378,1121529911972389045),(1380,9298276039463033012434),(1383,8191340772507713495179),(1384,1139544312226996437),(1386,72846377850447738093035690),(1388,9298244509318174482601),(1389,19193348113),(1390,1035948325248360595),(1392,1121523315976298665),(1396,1540287703315832914),(1397,19193315345),(1399,1288079527045947421),(1400,133605831123122),(1401,175929444278319),(1402,16175128798),(1404,1292583126337929242),(1405,9335151511563212128460),(1406,1842129483595890698),(1410,70373106712624),(1414,186368428949510),(1416,138554573144173),(1418,4722911482202137485337),(1422,1085496717511073962),(1425,136902151184556),(1426,1058470170803527855),(1428,71031291808897980798419078),(1430,1666466560019808338),(1432,198463056855046),(1434,70374851321870),(1436,21475369008),(1437,1288135606568181777),(1439,1058448728581857422),(1440,9335174027361318961352),(1442,12885286934),(1448,8929066404873044705419),(1452,1085498367919333552),(1453,128107668996300),(1454,1094503917571096749),(1455,1139544311555875029),(1457,1040432130579177622),(1458,1085496717980950733),(1459,999917324843294791),(1460,15973703895),(1461,8670960626972128403595),(1466,8929066404872709161106),(1467,9187573043827760636039),(1469,1071952929722081295),(1471,1666466566462398514),(1477,32038452888361113923944458),(1479,1139544862318362829),(1480,9335052420824926757018),(1481,1540294300318351379),(1483,136903762043084),(1485,8781695141208057913558),(1486,136903761952921),(1490,1121523865061171353),(1492,157233854144537),(1494,576524531696156754),(1495,842273746773524627),(1496,21543215118),(1497,1121529912375042229),(1505,1139547609419407541),(1507,1094498968963309715),(1511,1067475172176052429),(1514,1121529911972421813),(1518,819738705199775883),(1523,9335174029561080512725),(1525,1139547611365736648),(1526,134702188298408),(1528,16980123816),(1531,13208413748962376736809),(1532,157236001693710),(1533,34456489031063754745643026),(1535,1121529913046376658),(1538,1085497268072095913),(1541,13355924648406880313355),(1543,1121523315305160857),(1547,9335174031760506552529),(1553,891425033308082321392344514600),(1555,1504264404861640721),(1560,157236001628185),(1561,1058448728716075162),(1564,1441220608355999797),(1565,1747432393037717551),(1566,222657211752454),(1567,1441222253865246745),(1568,1819489987075645487),(1569,102816485294234),(1571,8855473083357954695207),(1573,1085463729074946190),(1574,34457448275268036261675048),(1578,1121529913046163637),(1581,12953542824),(1582,1139543212849496237),(1583,157236269916174),(1585,9335052420824927109274),(1590,9150670557278186627245),(1595,98416425255046),(1597,14020102025498824892461),(1598,8486502191235264069766),(1601,1094498968963571893),(1602,73450582456316567458594962),(1603,8389140528),(1604,16175055023),(1606,1040432681274695830),(1611,73147133372170714242826386),(1612,1135039063399309484),(1613,1040449725651321031),(1616,31131758528153741401669642),(1618,576487143736950822),(1619,11437499272096421175334),(1622,16443654365),(1627,1058442681200550027),(1629,1139547611231699154),(1631,8670811988390934077609),(1632,9187577548526832779416),(1634,126447528566823),(1635,134154512908402),(1638,8634058074443668545626),(1640,9335174031210079281335),(1641,8892389088408227872910),(1642,824256600088977543),(1643,1085464278964977830),(1645,1504258906229702670),(1647,8590319638),(1649,126456051392551),(1650,102816283992218),(1652,8781690634858845749382),(1654,1071958427885191337),(1655,139104597278893),(1657,9335169526511208620205),(1658,1139539913509036205),(1659,15772401839),(1661,1360149214235320362),(1662,833266548525547670),(1666,1504311684130103310),(1667,968374537145409671),(1668,8670987648018593210506),(1674,8781708627814932406441),(1677,6494042137350181625991),(1678,1040432681274704047),(1679,8228076619823022727334),(1680,1085496717980590253),(1683,1067475718978773158),(1684,1139543212648317101),(1688,1139543212648267957),(1689,1121528814205984944),(1694,1558304301117038618),(1695,132505379938449),(1697,13355929156955920621615),(1705,136353804386393),(1708,8597218688323234226386),(1711,1071984816164249742),(1712,76171514199768713148104873),(1714,1044952773643403353),(1715,1040430481714544807),(1718,119311374590104),(1719,175930249584688),(1720,68727597858924),(1721,562985691509047338),(1724,13208386729564038815782),(1725,71939831077705953421156518),(1731,8486502191231237406803),(1732,1085489568872742976),(1735,75264635363083714307678358),(1743,1630361895557619754),(1745,8892389086209204658342),(1747,968375087236792473),(1748,9298212957725321977899),(1750,842273747646120104),(1751,1135041812513841332),(1752,9298249016208954138736),(1753,9150404784419448447030),(1755,133605830647955),(1756,1099011914909573335),(1758,224852074258438),(1760,8670969634171383144587),(1761,13208332681419566800943),(1763,6899906535768945041562),(1764,8670811983992216232071),(1768,6899911046515666509959),(1779,71939609680763665520074886),(1780,68727597850716),(1781,68727060570129),(1785,8671010152272834715817),(1786,71939166783244619765596315),(1789,9298280542513239957673),(1790,62476251402708055010567876863376916520),(1791,11437499272096421175318),(1794,1004423126850265222),(1795,70373710807054),(1797,576524531696025650),(1798,824254950418882710),(1810,183623408468015),(1811,1396163716999208998),(1816,1441222253865263129),(1820,118207768879242),(1823,139104664068210),(1824,136905640812658),(1825,26391433494550),(1826,19193520150),(1828,10200997911),(1830,222654258888719),(1831,122610243788823),(1834,69521425950599285541626006),(1835,8781442908838773768327),(1837,297140974715081595626671513649),(1838,98967926202513),(1840,1040432681274515591),(1841,6863017558368784269427),(1843,13355960682153648021546),(1845,1914089222441812010),(1846,8523413698179507732623),(1847,213858971246598),(1848,1121530463808970936),(1850,4612203994514123972650),(1855,1657386792259166225),(1858,28110587807869520008265734),(1860,213858702778378),(1862,66524816007216),(1864,34759827421229969580310534),(1866,8966104026351018393747),(1869,921139219441970303187357696050),(1872,576523978181894170),(1873,97315369525304),(1875,157233853874183),(1877,891425031574052344718489354278),(1879,576519580135317530),(1884,950361788171845811),(1885,1085497268340654256),(1886,1139543212648169648),(1888,8781713157803979694253),(1889,1071985917487882413),(1891,1414189110826254383),(1893,777460801234050365134383431720),(1897,824242854582894726),(1899,9335147005214604058805),(1900,1085494517279621265),(1901,7583834159),(1902,1121523314298642585),(1903,576519582752784426),(1904,1010267275345448851108805279782),(1905,7261399777570449922909246547361830),(1910,2398310943704054120463),(1919,238052857880624),(1920,70373106638865),(1922,8781492448434943303822),(1923,157236001693743),(1926,1072111387911986405949902807054),(1928,130853494702126),(1929,9187451442788792991913),(1930,136905372786861),(1931,8781474434036165386382),(1944,136905573605465),(1945,576496489585786897),(1946,1121528812863299737),(1950,8781713157805120503947),(1954,601709892007997355495731306630),(1955,1040455773703315625),(1958,111829881506892948957519927),(1959,9298244511517399384240),(1966,990912328102002771),(1971,8634076146574324023435),(1972,108203104088588605979025455),(1973,157244793782286),(1976,157234122432526),(1977,76473745663680668939780263),(1982,172629432950834),(1983,8486484144393913065499),(1985,5111783787408652625982233968566452),(1986,8966171584196203208917),(1990,842273747645841542),(2004,5050924178590775604089392517693582),(2006,68727060914268),(2008,1139543212648112304),(2010,139100301885597),(2012,940931153109909575861313175617),(2014,1004420377198420115),(2020,157244792987695),(2025,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a0cac2571b45 0x25c4433405f861e 0x1562848054836f 0x219a0e5c43d10cd) (w 0xa4c43341db8522 0x86e30588668413 0x219a113c61110cd 0x23a443342438a12)) (q (w 0x9962f9850e84a3 0x219a135c60510cd 0x2c1b9426f8c12 0xa4e31588668523) (w 0x193214fc63110cd 0x2c32742a78016 0xb4e21d88668557 0x1742173c44310cd))) (q (q (w 0x2c33542f98016 0xc6e005866c862f 0x219a14bc29710cd 0xa6443343238c5a) (w 0xc96005836e8533 0x219a193c00b0bad 0x17cc286432993fe 0xae62f982b88657)) (q (w 0x219a197ca4310cd 0x2c38b43379592 0xd3e55d88668677 0x2a421a9cac510cd) (w 0x2d7c43343638016 0xd9e005871c86cb 0x22d21b7c00b1159 0x11a443343718016)))) (q (q (q (w 0xdd600587b886e7 0x22921bcc00b14f1 0x2c21543818016 0xe4e51c88668707) (w 0x219a1cacaf110cd 0x2c538439995a2 0xe864418866873b 0x219a1d5c71910cd)) (q (w 0x2c61f43ad9766 0xec600586d6875f 0x219a1d9cc8510cd 0x334443343b59906) (w 0x3ce0798866876f 0x325a1dccc5510cd 0x17cc5a843bb8be6 0xf262f98cac877b))) (q (q (w 0x2eb21ebc00b1171 0x25bc43343db8016 0xfe66dc886687e7 0x219a201c5f31b61) (w 0x17cc6fd440794de 0x43608688668813 0x1bfa205cbd510cd 0x2c718440f8016)) (q (w 0x104e50388668823 0x27ca20ac00b1c0d 0x2c46f44178016 0x106e55788668833) (w 0x219a20ec6cb10cd 0x2c65244219dae 0x10ae0058946884f 0x29ea21cc00b19bd))))) (q (q (q (q (w 0x2c799443b8016 0x11060058a72887b 0x219a221cf4510cd 0x2c750444596ba) (w 0x11362f98f82888f 0x219a22cca5110cd 0x17cc277445b9ee6 0x11862f98aa488bb)) (q (w 0x1c4a233cbc710cd 0x2c54044698016 0x11ce2f9893e88e3 0x219a225c5f30895) (w 0x20344334477940a 0x11fe74a886688f7 0x219a240cdb710cd 0x2c4a240bb8176))) (q (q (w 0x12167c288668907 0x219a243c8c710cd 0x2c77f44898eee 0x123651688668917) (w 0x3c32248c00b1609 0x32ec43344a38016 0x12a62f98dae894b 0x12225ac00b1339)) (q (w 0x2b0443340498016 0x12ee0058a84896f 0x3b7a25fc00b1669 0x2c3fa44c18016) (w 0x131e005871e898b 0x219a267c00b1341 0x2c08144b18962 0x13762f985288207)))) (q (q (q (w 0x2dd226fc76110cd 0x2ddc43344e18be6 0x13be0058e0a89cb 0x77a27bca4110cd) (w 0x2c44a41df8016 0x14264f588668a0b 0x219a286c00b18f5 0xd4433450f97fe)) (q (w 0x42e0858866806b 0x219a021c04310cd 0x2c2a3406580ca 0x42600581088a3f) (w 0x2342292c00b1629 0x1c43345278016 0xfe01f8866800f 0x67a033c00b00cd))) (q (q (w 0x8fc433419f8016 0x1ee005807a847f 0x3a8a0b7c16f10cd 0x2c78045298016) (w 0x14b60058eae8a57 0x229a0e4c1c910cd 0x17cc0fa45338016 0x8362f9820c83eb)) (q (w 0x219a048c09110cd 0x2c0e744f989f2 0xa862f982a0839f 0x219a108c21110cd) (w 0x2c1294207840e 0x88e111886684a7 0x219a056c0ad10cd 0x2c09341af835e)))))) (q (q (q (q (q (w 0x91e0058246824f 0x12a151c2a310cd 0x2204433404b8016 0x2e0058fb88a8f) (w 0x219a07cc0f910cd 0x154433454b93b2 0x153e0f2883880ab 0xf22a8c8911cfd)) (q (w 0xbb414a403d878e 0x15960e583d88ab7 0x39aa2b4c6170555 0xc5a2b8c3830a06) (w 0x9ec763457793aa 0x15ee01586a50af3 0x203a2bec53b1af1 0x15fe416882b1ed2))) (q (q (w 0x1606408828109b9 0x20ec41e8f691021 0x16261398cc68b0f 0x121a2c6c41f0435) (w 0x254c18b4595879e 0x1e1417c45998e1a 0x169645b838285f3 0x1c5441c89590649)) (q (w 0x16b61ad85ab8056 0x155c2d7cc170be1 0x13a41058b410b67 0x16a42d680350526) (w 0x16a42d989508b6b 0x46c22345b38416 0x16ce33a85b28b7b 0x35e414a82bf0bf9)))) (q (q (q (w 0x20ac411882d0332 0x170e1ba89af1406 0x111c2ff81151eb9 0x31741f585c30502) (w 0xd6c1ba89af0c2a 0x1bdc2ab8b410a72 0x16a478a82050656 0x16cc67785b506a2)) (q (w 0x45420f8c6287d7 0x15fc14084470bfe 0xfac33e85bb100a 0x185415e85390aae) (w 0x1bdc1ba89af1406 0x33bc78a82050656 0xfae2da85b306a2 0x160459c84170f99))) (q (q (w 0x1f0a2bfc2bd0502 0x20142bf88230a56 0x17c42f58d3f0b76 0x1bdc015871507d6) (w 0x81430a86350656 0xd446778f150416 0x16d41ad85a90b66 0x208c047829487d7)) (q (w 0xa5408d87ee8aff 0xfac1b082bd088e 0xbbc19245818b6a 0x16042de87f28b67) (w 0x15fc2da836106b6 0xfac1a8835b057a 0x1dc42988e9a87d7 0xbac362869d0f32))))) (q (q (q (q (w 0x160614a853185ca 0x280c0fd86670b8a 0x23c22dac375135e 0x16f60b985bb03c6) (w 0x19042da83510331 0x208a0ccc32b1a52 0x6661ad819906a2 0x20aa2bfc3510afd)) (q (w 0xaf42bf819906a2 0x3dfc223419986b6 0x1bdc66685308aff 0xcc41778123039a) (w 0x199c2e2832513ce 0x1c54140832b03f6 0x26bc501802b0d4a 0xd840cc857f06ea))) (q (q (w 0x48c223433187d6 0xfac1ad8331106e 0x140c3fd41238332 0xa5437b82ef0a62) (w 0x15fc09187f3040a 0x6641ba8a03135e 0x7ec33385c50656 0x48e1f5835b06c2)) (q (w 0x16aa0ccc95b07cd 0x48e1ad81231e2a 0xbbc155889b0649 0xd841f588248663) (w 0x36244e282948a63 0x201433e85b70a5a 0x15fe1ad8cf31116 0x14e443483311071)))) (q (q (q (w 0x16a42bf85b90bd6 0x20122bfc53106b6 0x16ec431852d8a5a 0xa722dacc5d1d7a) (w 0x142c2a389ab0a3a 0x221c1f880b309ea 0xa4c2d785b50bba 0x14c42bf8d33006a)) (q (w 0xfac2d48177057a 0x82c196812306c2 0xa7611a8a228167 0x2cc1f8c3511051) (w 0xf9c171841c8167 0x12242da870b110e 0x82c42a87f7104a 0x16a433c84d907e2))) (q (q (w 0xfac05986150b5a 0x2ce091835b06c2 0xb8424080ab0825 0x18542c441238766) (w 0x108c22b83da8767 0x39b40f3826487d7 0x5e433e8231045a 0x7c4132422d833a)) (q (w 0x128a1f8c00919d2 0x99c3fe441d818a 0x1206338838084cf 0x2082244c42909dd) (w 0x3ec42144a38b66 0x40e171810289eb 0x7d228ec2e30529 0x4b457c453181da))))))) (q (q (q (q (q (q (w 0x15fe17f82948a8f 0x24222a3c547112d 0x16dc0bf45598ab2 0x4a404982cc82ff) (w 0xdd419d839d0d3e 0x205c43085bd1052 0x5ec037409383f6 0xa3c6258cd700da)) (q (w 0xc7c3f080cb0126 0x9440b82e31646 0x1be05a82610b76 0x1bc7a78c5b0161) (w 0x16ec01280b51ac2 0x2da4424406f84c2 0x1b41268bf910aa 0xe046af81bf0d46))) (q (q (w 0x205c4358f4f0ac6 0x1bc01282610b76 0x111c0b788488127 0xe0408d86a31546) (w 0xd241ae88290fee 0x2b52058c025102e 0x2c47a78093040a 0x24e01282610b76)) (q (w 0x1484139828100e9 0x1fdc66b806d1492 0x8144f28f4f1052 0x5dc1ad834506b2) (w 0x9842dd8025102e 0x22a037c09300de 0x14840368a490502 0x1d62dd8cd7045e)))) (q (q (q (w 0x46c03a81cd0875 0xac41aa82bb0fee 0x2b6462d81791052 0x9842dd88171e9e) (w 0x1d60378093004a 0x5e460281931af5 0x1bc03a83570692 0x1be13085bb0126)) (q (w 0x205c0638e4f0cfd 0x39d4173822680eb 0x395c0e6833912c6 0x26a403a806d045e) (w 0x21ac4718fad0c2a 0x21941a48c5b068e 0x2184285886300de 0x31a03ac377004a))) (q (q (w 0x2b84434408b8196 0x218c1328c5b0566 0x1bc435807510ca 0xd0c6b382308127) (w 0x1c4248bf900da 0x1d4049867f068a 0x9440b83810d46 0x97c1e885d480eb)) (q (w 0x218c4328075046a 0xb203ac06f10d6 0x1d2016c7c900e6 0x46c01140758692) (w 0x36c1c0839d0d46 0x20a401288171092 0x2da442a402380ea 0x174a049c82908e2))))) (q (q (q (q (w 0x1a8c06587e102c6 0x9440b83810126 0x8e03a80231052 0x58c3fb811b033d) (w 0x392203ac02502c2 0x1d43e484411676 0x205c41483810d46 0x22c3f04075804a)) (q (w 0x1f240398025102e 0x73c30c88688117 0xe2c24b84af0e42 0x1d641658413078a) (w 0x35c08a8dbd005a 0x234351872f018a 0x1fdc3dd83810882 0xf44039808b1202))) (q (q (w 0x219440b836b0f92 0x218433e886300de 0xb601280230b82 0x19f44ca82af0611) (w 0x1dcc1b787ab00ea 0x219401185c106f2 0x1592045c86300de 0x22c11f841317ba)) (q (w 0x19f40cf8115132e 0x940118075005e 0xb6016816302c2 0x1cd4577808b0869) (w 0x58400087f7132e 0x1f2403c807f022a 0xe7422780a30d46 0x12043de8441018e)))) (q (q (q (w 0x36c1c6886b0976 0x1d401688490692 0x219401185c110c2 0x8e012881700de) (w 0x113c0518b0d0869 0x1fc1c684bb0902 0xb6063839d008e 0xa5451184571cb5)) (q (w 0x102037c8e31f5a 0x22e0bb83071ba2 0x35ba049c2c30921 0x3b02058ca5d0302) (w 0x2e3c5cb40b58b3e 0x5620b7c2930122 0x1c5435f829116f6 0x2ca409d800882ef))) (q (q (w 0x20e20cfc19b1552 0x3c20dfc86b0692 0x13ec52a408b8116 0x1e4095815681e3) (w 0x5be05d816e839f 0xe72102cd3f0bd9 0x13fa113c7e10196 0x95468d422f800e)) (q (w 0x98631c8384849b 0x29644f28c4302f1 0x12da148c5bf03de 0x19f468a42cb8aaa) (w 0xc2633e896685cf 0x1f244358deb10c9 0x1f4c29a43399072 0x155433e8311032e)))))) (q (q (q (q (q (w 0xd56096805a832f 0x1e021abc2431559 0x80610082410476 0x4761b7870b0239) (w 0xe8c153435986d6 0x34c21adc5410a2a 0x93c12341c18382 0x11c1f289b8848f)) (q (w 0xf0c20a84bd0986 0xd76214849d0932 0x13240c1876317d9 0x19f4121804301e6) (w 0x3ce33e820e8087 0xa641c28323198d 0x244cd8b590656 0xf3c264819d0336))) (q (q (w 0x34840ca825701e6 0x167c0b988f9016a 0x46c04640b58cfa 0x3ce3e487f71052) (w 0x46c081c1030529 0x7340618f70832b 0x288c21d86a3046a 0xef2107c11b0702)) (q (w 0xc8e33e8d0913ae 0x20147828f1702f1 0xdde33e806d0106 0xa42031c1c100c5) (w 0x2fe4551806d022a 0x4ec09e80088383 0xf0e0b180f28747 0x2ce419281b31d95)))) (q (q (q (w 0x363a223c7150d4a 0x3c1a22bc01b0626 0x109a24ec3810d46 0xe0c49889c11dda) (w 0x12de2818874884f 0xcea25ec0e3091d 0x13e21b8c3710766 0x16fc31b43b389fa)) (q (w 0xeee01283ba89f3 0xa3a019c1750065 0x1c221428f8b72 0x20e428287c8800f) (w 0x208435087c08887 0x141640e881b1022 0xb3a290c0db018d 0xfc40ed45418506))) (q (q (w 0x347455c80e10406 0x6740cb811f191a 0x13f433e8313131e 0x36c25d42038036) (w 0x15960e584d08ac7 0x264a11fc23f0245 0x7722c4c68716ce 0xf1c6cf856d03fe)) (q (w 0x7fe2d28d7883bb 0x7a22b6c115022d 0x149419d83810bee 0x2fea0f4c2f3019e) (w 0x55a292c1b303fa 0x167e202838d133e 0xb6619282d90665 0x119c14c850111c1))))) (q (q (q (q (w 0x2ba430a858c8b4b 0xf2c605458d9146 0x2e413c82ac8b5b 0xdf436082f70c46) (w 0x2e60c586cf0d22 0xe7213cce890d29 0x15c2156c40f0582 0x20c241437d8096)) (q (w 0x16d61c684148b5f 0x20722e0c1f11e79 0xa1464645c39fa6 0x11260ce8449050b) (w 0x171e1ce811519c9 0xa1a2e5ccfd05bd 0xa2c16745cd875e 0xac37d82811446))) (q (q (w 0x225c03f80de8b9f 0x30a2e8c1cf11ca 0x1a8c0ab84b5039a 0x97c41c45d38702) (w 0x6c0398a230f92 0x174c1138527046a 0x4b408145d3825a 0x174c40b80251072)) (q (w 0x20a427e822f10aa 0x310417a82948ba7 0x1f8406380c9187a 0x9441c82130036) (w 0x299a064c4fd10aa 0x265c06488050bc6 0x3262e980b709fa 0xbd60bc81e31b8d)))) (q (q (q (w 0x7347a38e6710c1 0x51c68f826510c6 0xbd40b9818f197e 0x15fc3f041478696) (w 0x3140a3801b05eb 0x21a41c180c713c2 0x2dc08a89970192 0x174c27e8855045e)) (q (w 0x20e205bc0251072 0x51e01280c99446 0x265426040b7816e 0x8c4431819d078e) (w 0x30c40281cd03de 0x19f405b806d0106 0x174c27e8855045e 0x256c1478148816f))) (q (q (w 0xf426c82c913c6 0x218c262858b0a66 0xf640b8855039a 0x5e401e834b132d) (w 0xf1c26089950326 0x78c0bd802310c6 0x30c1188b3f039a 0x1d3c42a867d00da)) (q (w 0x278401586fb0702 0x64c533403d8706 0x218c68285368187 0x19f4061830904ca) (w 0x218c4ca81dc8187 0x1fdc061832b0646 0x31c25f80d701a2 0x1cbc1968805007a)))))))) (q (q (q (q (q (q (q (w 0x1a8c0e7838313c2 0xf642a88170702 0x84c5d4801b0fc1 0x205c1c086a3007a) (w 0x174c27e822f016e 0x2de0658438807b 0x1f8405b8147102d 0xf411a88050036)) (q (w 0x20e414e803c8187 0xaec4aa4147804a 0x3a34248886905c6 0x1f2412f8e5d1072) (w 0x30c01e823515b6 0x51c40b83810d46 0x265c0af80c8851f 0x13f401e8235051e))) (q (q (w 0x20e417684908193 0x1f84065801d04be 0x205c1c086a30192 0xf411a80c3028e) (w 0x30e7268170807b 0x1652064c3d31d85 0x142c19b414789d6 0x8c44be823284bf)) (q (w 0xf450583848463 0x8ae11588048467 0xd3a071c0e30181 0x71429a428f8b42) (w 0xf433f41b98372 0x1a4c39283cc838b 0xcde03f891c8647 0xd3e026804f0981)))) (q (q (q (w 0xae632d86390571 0x197a1e6c281059d 0x12fe18383d38576 0x1b46b281bb0461) (w 0x10e40638109100a 0x3c4a084c03d0cfa 0x13fa173c8fb05ce 0x6c47c644c5807a)) (q (w 0x78e0f188048363 0x339227ece410e6d 0x3ed20d8c1b10746 0xe3443043a39786) (w 0x8d417183e51a3a 0x21ac6438a5d0016 0x201434d87210746 0x1fdc094812500fe))) (q (q (w 0x10e4397870b0f56 0xdbc107839d018e 0x354c24b88290702 0x9441c849b093e) (w 0xf442487e1019a 0x2c25f85748017 0xe8e24b803d1aa6 0x2014063819b01dd)) (q (w 0x5e41d184390362 0x1314066800b097e 0x1f846a984970cfa 0x1fda005c03d1092) (w 0x46c2e7801d0452 0xe0411380c70d46 0x2124067867d1052 0x156c41c40ef807a))))) (q (q (q (q (w 0x201435181c10046 0x33c07784390702 0x21243f0800b102e 0x334084400b807a) (w 0xf4424800b02ea 0x67401d400b8fc2 0x10e40368f108077 0x5e4067c67d018e)) (q (w 0x13f442487e1019a 0x125c01e8d530016 0x8a633e83568363 0x33427e81090361) (w 0x2c3f08d53092e 0xf4a005c03d1092 0x9cc0b24109856e 0x5960c28dc3059e))) (q (q (w 0xa6a0d8c03d1091 0x205a15bc8690afe 0xadc424886903d2 0x6da0f4c03d0016) (w 0x1c0bc85a303d6 0xe12001c0030842 0x29b414f8009072e 0x90c001845908ce)) (q (w 0x13b43fb40038cfa 0xe040388370800f 0x20120dbc2f300e3 0x6dc43441eb8522) (w 0x7a40058813102e 0x6de01e82b71092 0x1f820f4c28b1c4d 0x2fc01841b7836e)))) (q (q (q (w 0xebc35586a905f6 0xc945758389041e 0x20e441480010d22 0x11c23a842d0846) (w 0x1a8c3a1870b0022 0x133c1ce80c70d62 0x6c4066838106de 0x99422440118016)) (q (w 0xddc14888610116 0x7440284bb019e 0x1a8c08a806d0106 0x441c0839d018e) (w 0x6c406681b70016 0x20e420888168023 0x4400ec36f0e16 0x19741698b5a8023))) (q (q (w 0x39041a983071ada 0x6dc01e8179075a 0x2fe39e83848063 0x13240e481830a1e) (w 0xa7e1218445079e 0x6dc01e826702d5 0x1b40ad880482d7 0x1c2c35a81591862)) (q (w 0x15340b582e314ba 0x20120b5c0cd036e 0x564618806d0076 0x2194345870b0d6a) (w 0x440db829f02d6 0xee43581b1019a 0x21820b5c2d30a1d 0xc40cb82678976)))))) (q (q (q (q (q (w 0x8bc0db800b007a 0xc600881b1019a 0xc66082d10089 0xa4c01a821d0106) (w 0xa6c23a803b083e 0x31c133874300da 0x6dc005803d0702 0x440d880cd045e)) (q (w 0xa5c2e340038062 0x33400880310006 0x102c0bc40038362 0xe043a18475083e) (w 0x90c5cd82288023 0xc601e867d0aaa 0x10a001c0030039 0x7242878183017e))) (q (q (w 0x90c00783cf0992 0x2fc2007c67d0062 0xb3c0bd85350aaa 0x205c1c386fb0502) (w 0xd24267802b1052 0x21240db800b0cfa 0x3ba00ec03d004a 0x74204881718b6)) (q (w 0x9401e8813036e 0x1540bc401d8006 0x1f24011813109f2 0xe1c0368073100a) (w 0x205c1b180c70872 0x204c42481b70016 0x740018025007a 0x21240058266803b)))) (q (q (q (w 0x74012803d1026 0x22001c7e10006 0x1b417181211346 0xc33e815902ee) (w 0x323407083f08017 0x1b4171898f1cc2 0xf433e815902ee 0x124200ec19d0006)) (q (w 0x19f44ad883903d2 0x1a8c5fc802b0df6 0xc92018c8170702 0x70435a870b12b6) (w 0xee1718528806b 0x2d8c6468285045a 0xf414d801d018a 0x1a8c01580030036))) (q (q (w 0x6c4018801d8702 0x4244f281788087 0x3c140848178808b 0x1b42e787c91052) (w 0x205c06d8bf915d6 0x1a8c00d867d1072 0xf400e88490702 0xc0218497181e)) (q (w 0x11633e8044817f 0x112077c89d10a9 0x4c474883dd173a 0x11c1c3838f0712) (w 0x31c267847500da 0x10c001801b073a 0xf442483810e86 0x744248301017e))))) (q (q (q (q (w 0x6046ff401d807a 0xc2798e628087 0x234a05fc179031e 0x67c09b83f50112) (w 0x19f400c80bf03de 0x138205fcaa90006 0x2c942668291025e 0x384706410983de)) (q (w 0xc00c800919a6 0x2aa4001820d0112 0x20a405f81088243 0xf427f80030036) (w 0xcb40908030817f 0xc00d8c6d017e 0xf442484ff0656 0x224412340bf803a))) (q (q (w 0xe3403980bf10ca 0x212441c88610f92 0x5e205fc01d007a 0x2aa4001801900be) (w 0x48606d83cc80bf 0x31b40d8805f0061 0x74195803d09fe 0x9b202fc0030036)) (q (w 0x67c09b84cd1b92 0x2aa400188dd164a 0xcac001801b1052 0x205a0bbc03d09fe) (w 0x212441c8829006a 0xc00d803d02ee 0x160a01ac0bf003a 0x5ec0bc8d2703ce)))) (q (q (q (w 0xe3407089931c1a 0x21a443080090032 0x13fc554820d10ca 0x280c001801b0656) (w 0x2124018803d06ea 0x7402f8035065a 0x155c1304035807a 0x5e418c82710cbe)) (q (w 0x2d940018225173a 0xc00d80351a42 0x74195803d09fe 0x113467a817880bf) (w 0xc189801908ba 0x10c51140bf8656 0x20e4414881701b6 0xac37d83791246))) (q (q (w 0x159c1098849017e 0xc00d8aa9006a 0x17c195803d09fe 0xb9c0bc4043803a) (w 0xfbc1a68b9d17ce 0x10c0f788dd04d2 0x19f427f803500be 0xcac001801b007a)) (q (w 0xc3c22e4035803a 0x36434640438006 0x336c532851880bf 0x56a05fc67d071a) (w 0x2fc28c806d0a72 0x1f2205fc257071a 0x172c13180c50882 0x6c33e81790eba))))))) (q (q (q (q (q (q (w 0x349c2f5415b8006 0x14e40bd815b04ae 0x26541c6851507ae 0xdd4501886310c2) (w 0x212401a801d0cfa 0xc00d8043007a 0x314072800a8087 0x22005c0030036)) (q (w 0x4dc5d781f708c6 0x2e001801b0016 0x2c0bd838d07ad 0x21841c0802b0d46) (w 0x10c424883910c6 0x2e01a803d003a 0x215472785cf018d 0x26541bc89bf1e9a))) (q (q (w 0x19f441c8829102e 0x2c4248035003a 0x1b40224043807a 0x14e415c4045818e) (w 0x6840bc851507ee 0x2124022846f01b6 0x125c01e83751406 0x4de12b85bc81cb)) (q (w 0x158c24b8f3501c9 0x6c09b80350062 0x212440b80430006 0x74430803d0016) (w 0x197415a8e628017 0x5ec29c831305b6 0x1ac1eb851510d2 0xf44248003071a)))) (q (q (q (w 0x102021c3751406 0xf5c434817b0626 0x2654021838d00d6 0x2124431886110ca) (w 0x2c1ba8a030006 0x10e01a803d003a 0x2fe4022806d01f9 0x1a8c001867d01b6)) (q (w 0xd8c24b80458702 0x1ac1c6886901cb 0xdd450180030036 0xd4431803d1092) (w 0x2c432801d10c2 0x2c2005c043102e 0xde4491836f0e16 0xd60b18002803b))) (q (q (w 0x2c021c3c30005 0x3f60af80028163 0x3f40588df318b5 0x3f402141378016) (w 0x4dc011800a8087 0x2c207ec0030036 0x2c6001800b02be 0x9401a81090045)) (q (w 0x1314001801b0656 0x2e00580fd0162 0x67418281db05b5 0x39c2058c00b0006) (w 0x2c00183191c82 0x2a242a28ed281fb 0x218a084c0031c1a 0x219409bc86b00de))))) (q (q (q (q (w 0xe6a0bbc83902b7 0xce01e825d0066 0x60633e82630409 0x240fc8299129d) (w 0x15c68f81531242 0x19f40ce817904aa 0xe640c040578016 0xc00d800b0b52)) (q (w 0xc4c68e4153898a 0x2c0a984b08303 0xc00d82550302 0x84151875c82a7) (w 0x19f40b9819304b6 0xc00d800b007a 0x20a410788388043 0x2c408041818fee))) (q (q (w 0xbe2058c0030036 0xdbc29c886b04a6 0x19741af88651622 0x15472080fd0632) (w 0xa9441c80b10c82 0x1560c080030016 0x6c00582430ec5 0x205a058c1790006)) (q (w 0x1a5207ec8490a42 0x2bac2d6812500be 0x321c61c8adb0492 0xd843e4850110d6) (w 0xc00d80570f2a 0x218c0bc81fb1092 0x1a8c43488291072 0x1dcc01587150702)))) (q (q (q (w 0x154058803d06f2 0xf442480310302 0x4cc02c84d480af 0x13ac14c800904de) (w 0x3b743ca82031572 0x2c01e8313023e 0x16626280030036 0x5dc57581530f91)) (q (w 0x1a8c06d86410016 0x1641b088170702 0x1540bc8057001e 0x1314001801b0016) (w 0x3e0c0803d1092 0x21aa02ac4ed0cf1 0xdfc2d88055190e 0x9ac11a81b91c0a))) (q (q (w 0x379c55c8d1d0546 0xa6c1878a890212 0xf4262800b0cfa 0xc00d819302e6) (w 0x60401e88490062 0xd8c2824055801e 0x4341c3849707a2 0x15540988c0f0066)) (q (w 0x15416581970642 0x2c00781930042 0xf442480030036 0x166c131899a801f) (w 0x1cec59c40218cfa 0xe1404b8095077e 0x132c2d0823500c2 0x21465b81f1083e)))))) (q (q (q (q (q (w 0x331c1cf83d50b82 0x235c00480c509ee 0x29142a581db1c7e 0x2c01e867d060a) (w 0xce26280030036 0x1c2c35a87b50b3d 0xa6418a82e3064a 0x1b404380090782)) (q (w 0x168c27c81110b0a 0x157c019817903ce 0x19f407988390042 0x2124001801b0016) (w 0x3ed2010c00f007a 0x22010c02106be 0xc00d825b196e 0x15601688608067))) (q (q (w 0x847068057818a 0x12e4001801b0016 0x3c01e8849098a 0x6414e8cb68043) (w 0xc5202cc0030036 0x21c00482990a3a 0x1640bc84f90222 0xc00d80f31072)) (q (w 0x15c2a540598016 0xf442484b90006 0x15e262800b001e 0x15c0bc8c6d0671) (w 0x8400780030036 0x15e001805902ba 0x42407080330671 0x8402b8e0d1512)))) (q (q (q (w 0x2472010c0030036 0xb3439c843b0312 0x8d424c84350296 0x120413f86a30df6) (w 0xe04015849100e2 0x256c180838d0676 0x20a44308869102e 0x6c00580211072)) (q (w 0x212426284b90006 0x1f2a010c00f007a 0x12e40058441005a 0x3c01e8849098a) (w 0x197458e85608067 0x39042598b9d03e2 0x2c0ba83ad0032 0xc18984c50036))) (q (q (w 0x2414c83148033 0xc46b800b0222 0x5e412d85e280af 0xc4c00d801900ae) (w 0x9ac55440578006 0xa6405a800908ae 0x2c706895d02f2 0x6c18988d7098a)) (q (w 0x31401940598006 0x3c00c805700b2 0xc0401640198042 0x2c00c802190c2) (w 0xf442484c50972 0x103405c4019801e 0x336c09480bf07be 0x2b6c34488650b6a))))) (q (q (q (q (w 0x6c109855100e6 0x3641bc88690006 0x12e40058861005a 0xe0439786a3098a) (w 0xdbc3c2802b0e2a 0x2a640fd83751406 0x314706854b02f2 0x21840ca802d0fee)) (q (w 0xc00d88391052 0xaf401e88490972 0xce262800b001e 0xf4018c0311091) (w 0x3c5c4a640338066 0x15e33e80851cba 0x5e40bd80bf10c9 0x280c70682df184e))) (q (q (w 0xdd406287c90e5e 0x2401680570702 0x106c23388d710c2 0xc00d800b0626) (w 0x142c01e88490972 0xcc00784c50032 0x205c727802c8033 0x2c00c803390c2)) (q (w 0x131401e88490972 0x3ef426f400f801e 0x27b466a800901c2 0x6c005803d052e) (w 0xc400cc4c50006 0x6a018c03d001e 0xf44248003008a 0xe1c0988010808b)))) (q (q (q (w 0x11407280cf092e 0x2c01888171c9e 0x212426280030036 0x4601e800f0032) (w 0xaec62184cb198d 0x7bc262800b0412 0xca018c0030036 0x131425c800b0022)) (q (w 0xf400780191092 0x4649d8bf8801f 0x3a00cc035001d 0x2a5408940338086) (w 0x9bc5b584651932 0x22407a8aa90b82 0x37d40c881bd1866 0x57c12c812f0612))) (q (q (w 0x7bc0bc823d19da 0x1314005867d0062 0xd1401e8349004a 0x64001801b001e) (w 0xc00d80230066 0x1a6c3af4003801e 0x1a6c4b5400b8a0e 0x660018af4801f)) (q (w 0x322200dc00319ed 0xce40280318006 0x2ac201ac0031219 0x6c402403d8006) (w 0x116001867e8087 0x31c122824b1439 0xc4ba40579446 0x46c156832480b3))))))))) (q (q (q (q (q (q (q (q (w 0x14b202fc36f0e16 0x1863fb811b0062 0x3b6c02cc0591009 0x2122038c01910ca) (w 0x75c22340878826 0x31c19b839c8113 0x25e0388838812b 0x55c59c8e6f1875)) (q (w 0x2d629988548163 0x2e642a810f06d9 0x25c1958cf70f5d 0x61c05840bf8006) (w 0x2184041857b1382 0x1c2c018880510c6 0x25241c086a306de 0x25c05f88290056))) (q (q (w 0x46c15487f6817f 0x1622067c003022a 0x11cc555817b05c6 0xc2988c7d0896) (w 0x2ba41c6835c81c3 0x2e2a072c0d30852 0x3a3430d81fd13d2 0x38440b8151096a)) (q (w 0x1fc06280e51092 0x149c23881cf100a 0x21a44308fc910ca 0x1c2c05f885501de) (w 0x1cbc351836f0f42 0x280c1c0874f0e86 0x20a42b3809706ea 0x2b74298800881c3)))) (q (q (q (w 0x12040a785b481cb 0x2e44269841f0782 0x45408d87f709da 0xb62079c003071a) (w 0x5ec079839d018a 0x394424838d1326 0x1c2c430832b1552 0xdd4501882906de)) (q (w 0x20140cc802b0d4a 0x219407088691db6 0x25c1b7870b017e 0x1a34212896081c3) (w 0x1e7c1c583e1024e 0x1d3c05a810f0b5a 0x5c43188550702 0x2184432875b0afa))) (q (q (w 0x3bc431882910d2 0x1dcc1ba8a03132a 0x25c05f80e10752 0x15cc11a828c816b) (w 0xfec1fe8805064e 0x1b41b787851db6 0x22440ab817b01eb 0x2194067875b0afa)) (q (w 0x218c414886910c2 0x26bc3b980b5132a 0xdd41d486a31406 0x25c05f80e10702) (w 0xc5c17e8144816b 0x29746438c390636 0x1eac434886b0c2e 0x159c05a836f0e16))))) (q (q (q (q (w 0x369c42440bf8b8a 0x1746fe87e104e6 0x115417182f705fe 0x205c3d086a50496) (w 0xac6438de9052a 0x14ec6b8833106de 0x21ac0f28617117e 0x20a4434886110ca)) (q (w 0x2d404b8567017e 0x74c2c8856e817f 0xf8422888b281c3 0x30e41ad850d0366) (w 0x280c3b982951bd2 0xf6c38587a10f56 0xdbc1ba83a9190e 0x21a4430886b0c2e))) (q (q (w 0x2d405f899510c6 0x166419240b5812e 0x27413d8048817f 0x20e2024c39d081e) (w 0x16cc40b40b5816a 0x29e00180a68213 0x212404b80f310c1 0x46c05380b50396)) (q (w 0x21ac0778829022a 0x31406d8086814f 0xc08b861e810f 0xb7c0ed82308227) (w 0x3b42df819b1a0e 0x92c12289f6823f 0x10a097ca2300f2 0x4c601381570106)))) (q (q (q (w 0x49c20f8a8301bd 0x218c42a83c70f3e 0x3141c0874f08d6 0xd9400680790006) (w 0xe0435181570a16 0x25c05a82bd073a 0x4ce05388290262 0x21543cf846d0b19)) (q (w 0x142c431886510c2 0x1e843a1874f0262 0x21241b78381073a 0x44c05a80970266) (w 0x4ce053882910d2 0xdbc0a2c70b0b65 0x2a8c40b414b902e 0x21a4099814a82a7))) (q (q (w 0x52e58684328267 0x1c1a099c13310d5 0x1a8c0ab806d023e 0x3140e58c7d0702) (w 0x103a0b9c003073a 0x5cc28582e104e6 0xc7b3800882e7 0x25ac125816882eb)) (q (w 0x264c24c86cf0316 0xe342c6869b0d22 0x20c430889100f2 0x142c43482bd10ca) (w 0x1d0c1b787a10262 0x55c00683751406 0x212406983810d46 0x20a41ce811302e6)))))) (q (q (q (q (q (w 0x4cc05380b5012e 0x5a624b86868227 0x142a0b9c1091065 0x48c2438233079e) (w 0x1fa427683730396 0x36c06587ff1092 0x424062881f00be 0x1c2c05a813302e6)) (q (w 0x25c089839d06de 0x51c2564109814e 0x48c1d98a0b0a16 0x200442487eb0396) (w 0x208402f80db0196 0xe740628109106a 0x29c05a80970226 0x47a053c0030266))) (q (q (w 0x2742924109835e 0x3df419a8a5d1ade 0x1adc35a89230e16 0x3bc0984113825a) (w 0x4ac0c486f0823f 0x23c5518e271566 0x25c4158827101e 0x136c0a5408f816a)) (q (w 0xf1c69e81270986 0x55c006874f00f2 0x3bc1ce83810d46 0x47c0538827105a) (w 0x40a006c46b016a 0xda091c82901de 0x205201bc105025a 0x103c156809d0ba2)))) (q (q (q (w 0x20407b8037073a 0x1a8c235800d14ba 0x29c1b7870b0702 0x30e4047400d8246) (w 0xdc0a940819066 0x1a7c00688490102 0xe041ba870b0d46 0x36053812306de)) (q (w 0x30e47268c411445 0xc8a01bc36f0e16 0x336c20283df009e 0x139c1ea825e809f) (w 0x3b417a87ff0012 0x104c194856501d2 0xc08a81cb08fe 0x35cc0fe81708103))) (q (q (w 0x434c86e90512 0x321c0d9805501b2 0x12e415e829505ee 0x21a442481250252) (w 0x25c333811b0102 0x29c414800d016a 0xbdc04e88ea801b 0xe74207843b0366)) (q (w 0xaf44348c87052a 0x29c05a8829001a 0x76c404400d8132 0x20e202ac2dd05be) (w 0x1fc753400d801a 0x7d46c388488103 0x16742ab80f8811f 0x25e2db8ebb0bde))))) (q (q (q (q (w 0x26609481251941 0x242053c0eb0181 0xb7a05ac28f172e 0x1294188818f08fa) (w 0x1e7a032c09100ca 0x31440280b9011e 0xe041ce81170e9e 0x218c07788551052)) (q (w 0x44c1aa408f8006 0xc44028fc903ae 0x20a415e816f10d6 0x187a048c86310aa) (w 0x3404888490152 0xc43180ef10aa 0x3df41258c4c8123 0xb8c0e989230832))) (q (q (w 0x7cc02d85470d6e 0x52a02dc2bd112e 0x1d3c03f879f013e 0x44c23488e5039e) (w 0x24b426d805b018a 0x11ac15e806510d6 0x106c08788550176 0xd9c03c805080b7)) (q (w 0x21241c685b5098e 0x219413e880500b6 0x218c087808f0122 0x2154077811f0a16) (w 0x1c4006882910c2 0x1cc54c87f680a3 0x205c033852700be 0x146028882910aa)))) (q (q (q (w 0xc21b84a71535 0x196255814080b7 0x19e4e0827b0131 0x3143b88c2305bd) (w 0xe0435180c715fa 0xb72038c3751406 0x107c30082730a3a 0x26bc06380c518fa)) (q (w 0xcca039c00306ea 0x9cc30a81150aee 0xc0c1821b09a2 0xa4c1d584f080f3) (w 0xe82047c0030396 0x3b419f8053070e 0x104c50683c1018a 0x14e00181cb09ae))) (q (q (w 0x72c14983ab08bd 0x75c1d840918006 0x20c120803d10c6 0xc4328975100a) (w 0x2a600c88290133 0x45c4318995019d 0x20a464488050f5e 0xc1ba89af0656)) (q (w 0x20c0338ec68173 0x1240708031100a 0xe145b28863132a 0x321c52e805b0366) (w 0xcac05c886b00ca 0x2524414836f0e16 0x126430802b0d4a 0xdd44d780cf0205))))))) (q (q (q (q (q (q (w 0x394554899510c6 0x219476d88050656 0x1441d487730092 0x16e00680a91052) (w 0xb8c0e686151f51 0x297473a8317046a 0x16c4358b11190e 0x218c4ca807300da)) (q (w 0x201407285311552 0x14402488651db6 0xdbc3d5870b0656 0x2a443083a90ee6) (w 0xa2c0384049801a 0x218c4ca812907ae 0x19042dd890d0206 0x16e00185c510c2))) (q (q (w 0x3640588579009d 0x20140418439022e 0x297417181b300b6 0x12e405c886b190e) (w 0x1a8c414836f0e16 0x2e4c01586a50e5e 0x21241c683810e86 0x3cc081405b90c2)) (q (w 0x14f43a9406590c2 0x27ec28a83c507d6 0x6c431899503aa 0x19443581030236) (w 0x16c4328edb100a 0x1dcc0248849071a 0x1eac1ba83a91406 0x12e4054886106de)))) (q (q (q (w 0x6e414800d00a2 0x3b6469f84eb0909 0x10f411a87c914c6 0x18404181d70762) (w 0xf44318031100a 0x1bc43540498006 0x20a4024809880b7 0x212407981168093)) (q (w 0x218a030c829011e 0x35bc0eb8235012e 0x34fc491870b066a 0x55c22186b70d6a) (w 0x29c1118053022a 0x2014030886b0106 0x6c02488610062 0x196414800d00a2))) (q (q (w 0x36411b8089009d 0x321c08b872f01a6 0xe341c0802b005a 0x18443580651092) (w 0x12e401888050106 0x1244308829057a 0xc600680510036 0x4fc27d80c91931)) (q (w 0x2401f847b0b82 0xc0e581090b7e 0xb5c042828c807f 0x1f2422380ed18ee) (w 0x8d412782451caa 0x2fc28f87b105c6 0x1e430a84d9062e 0x142c58883f905c2))))) (q (q (q (q (w 0x72c43282bd007e 0x2444358223014e 0x2bca01fc0031052 0x201404180531762) (w 0x219402480a7007e 0x240888136807f 0xb7c02a819b08b6 0x1f843e483130b4a)) (q (w 0x3140668805184e 0xb476d872f1406 0x21241c6838106ea 0x21840188865007e) (w 0x34320801b0092 0x21e200dc0510972 0x24740ab402d803a 0xe043518081025e))) (q (q (w 0x287c20f8b2c8063 0x19e201fc0031536 0x185420f8afb179e 0x2012024c5fd0c02) (w 0x10dc64d40238046 0x12b4001848f0926 0x17f42298430809f 0x21c21c40538c02)) (q (w 0xc3202ac117022a 0x1a7c06382cf00fa 0x694166406186ea 0x11c0c2807d059e) (w 0x7f434c81a8808f 0x53c241842b009a 0x562032c0d101ae 0x1afc37d8155008e)))) (q (q (q (w 0x12e02589d2808f 0x19e001843f0979 0x1202025c04b1a85 0x35400580dd02ca) (w 0x6141c68dc300f6 0x280c01586fb0ace 0xc024406f86ea 0xfcc75c84a48093)) (q (w 0x1ce001849280e3 0x134a03cc0030929 0xc24740858006 0x2260018a0c810f) (w 0x2b3a047c00313bd 0xc50940978006 0x2a60018c7c8133 0xf62058c0031ab1))) (q (q (w 0xc6e040b98006 0x3060018f66817f 0x1efa064c0030dd9 0xc10340cd8006) (w 0x34e00182ae819f 0x159206cc00301e1 0x1c8c4e940038006 0x3962df880481c3)) (q (w 0x2012074c19b1009 0xbc40240eb83da 0x3b61de8804805f 0x2012077cd091009) (w 0x234c40240f199aa 0x3de683880481e7 0x201207cc2131095 0x84c066401f803e)))))) (q (q (q (q (q (w 0x40e4f68804819b 0x9d2082c2130385 0x84c03441098426 0x44623b880480d3) (w 0x163a089c24d1009 0x2fac32f411b8426 0x1d4006411f8aa6 0x197c5bf80b0801b)) (q (w 0x24405d40b18cc6 0x1d441c40b5816a 0x2c2091cedb0177 0x37434640b1895e) (w 0x1f9c058884901aa 0x50c03d82e305da 0x311c2e18ca7059e 0x2ec091886f105e))) (q (q (w 0xac37d8949057a 0x20ea03dc375135e 0x1be03a882300de 0x1bc76d80e110dd) (w 0xb5428080b51092 0xdd450182bd00f6 0x1982037c00d0086 0x107c28c84ef0a72)) (q (w 0x3140398087070e 0x280c01586fb059e 0x74435407b86ea 0x20a403785670176) (w 0x1dc03e89f6803b 0x1bc03a854e80ef 0x12bc03d401d803a 0x2c770407b9092)))) (q (q (q (w 0x15c4378081012a 0x280c35f82ad0252 0x9fc16082bf06ea 0xac35282e500ba) (w 0x1c2c52e8c870366 0x19042b3886b06de 0x2ec00e800d00de 0x154028400b9052)) (q (w 0x7403a800b0176 0x198a005c03d006a 0x19a00ecb9d023e 0x26540244055895e) (w 0x26bc05d805f000e 0x2c414828106ea 0xf1422884e2800f 0x75434280310c02))) (q (q (w 0x2c444358865132a 0x12e41bc877300be 0x2c1ba89af0502 0x1d441480071072) (w 0x20a40038839005a 0x2ea003c00b00ea 0x1e03a800700a2 0x1f52016c4b710dd)) (q (w 0x20ba018c87303be 0x1c2c03a882315e6 0x350a024c00706de 0x286c2c381a30b92) (w 0xaf441d883f107a 0x14476d887480a3 0xde43b980070092 0xac4a483751406))))) (q (q (q (q (w 0x105a028c0750016 0x105c02840578502 0x16400380490502 0x208c02b883c800f) (w 0x3b6c005800700ea 0x1c2003c865000e 0xaf4024c3f30562 0xbc0224051800e)) (q (w 0x2ea017c00d00a2 0x56a017c02f0356 0x1904005802f000e 0x109a003c0bb001a) (w 0x1a017c27f057e 0x8dc46a40458066 0x2e5c3fe405183a2 0x169c21781bb003a))) (q (q (w 0x14bc08280f90212 0x12a00ec54d0b72 0x20ec50d81d7030a 0xde43b98a03107a) (w 0x11414a804b86ea 0x1d400586671052 0x48403d87e480bb 0xac37d818500ae)) (q (w 0x105c43640578502 0xb8c176828100ae 0x2c03a804b00ba 0x11400688290cce) (w 0x2c15e850b0092 0xb8c1f34049801a 0x153400e8265021a 0xdbc38580450092)))) (q (q (q (w 0x1c00582bd00ea 0xbac771400d801a 0x14411d8076803b 0x36a443988d50906) (w 0x34015894910f2 0x2ec02288290016 0x75c0178416801b 0x2974172804510c6)) (q (w 0x2c1b7870b001a 0x1a005c0bb1052 0x1e40b800b0032 0x1c03a801b0175) (w 0x2e17b8200800f 0x1a006c32d000d 0xbe080801b8692 0x21e40b689c50ad1))) (q (q (w 0xdbc3d0881b10ee 0x21845888570808b 0x12e02180228093 0x1c2c15984a301f5) (w 0x2194434804506de 0xbe021802f0096 0xd0407682a10171 0x218a022c0071886)) (q (w 0xd0c00340498092 0x15e1a680068097 0x1a02ec251000d 0x4ec003405f827a) (w 0x1be1a0800680cf 0xa1a038c00d03c1 0xa5c0034075801a 0x1ee0f1800680ef)))))))) (q (q (q (q (q (q (w 0x1a03ec0eb000d 0xd440034095868a 0x2d619e80068163 0x1a05dc00d124d) (w 0x23c00340d5865e 0x3761db8006811f 0x1a04bc097000d 0xeec00340e18772)) (q (w 0x3b6077800681d7 0x1a077c00d07fd 0x36b400340f381e6 0x2fe05f800681f3) (w 0x1a07dc407000d 0x123400341058696 0x43609c80068213 0x1a08fc347000d))) (q (q (w 0x334003401f803e 0x40e0818006819b 0x1a020c041000d 0x1384003412189be) (w 0x49600686968247 0x1a094c135000d 0x2b4003412d8a12 0x4be6218006815b)) (q (w 0x1a088c111000d 0x3e34003413192ca 0x4d60df80068267 0x1a045c08b000d) (w 0x340ee400783d6 0x4e600685cc826f 0x11a032c00d00c9 0x10c431400d801a)))) (q (q (q (w 0x19d45cb8a32808f 0x2d404284e912a2 0x11e420f80b8810b 0x2a8c06d838d022a) (w 0x15c0bc80851092 0x21844ca84c10782 0x1d0c01586bf102e 0x73401780430702)) (q (w 0x124023807d00f6 0x1802023c1cd0086 0x34404e809f0342 0x12bc064803e80fb) (w 0x241138aa31092 0xac35f8817132a 0x17c08a8375135e 0xbc023804500ce))) (q (q (w 0x33c004402f8086 0x54201fc1cb047e 0x18541b787a10046 0x11628583f90122) (w 0xa424b80b10215 0x3842528743083e 0x212400d81010702 0xbc021850b008a)) (q (w 0x18fc1c980c0808b 0xed41fc81cb007e 0x2240a680d8808f 0x89a001c1cb0006) (w 0x45402f805d09ca 0xb84023816b0006 0xbc021850b102e 0x12e40104003808a))))) (q (q (q (q (w 0xe01780031092 0x37c03982ff02d1 0x31c04d834f018a 0x21241c380f502ae) (w 0x1ac3ad817b002e 0x224441c89950afa 0x2784434886110c6 0xac1c186bf116e)) (q (w 0x5e00f8025057a 0x212457480f10941 0xe043a188610012 0x35408182e1083e) (w 0x142c00b807708ce 0x10200bc0430006 0x59a010c3110606 0x4c40bc8105148a))) (q (q (w 0x84012807b0116 0x44a017c003002e 0x1f24045804581d2 0x454033808d0012) (w 0x21aa033c06f0206 0x1f22035c0b101a6 0x17c0468133008a 0x19c07c806b022a)) (q (w 0xdbc1c187ab13c2 0x10c00f8863132a 0xc00b802f0042 0x3a4096822a808b) (w 0x40c1b480090416 0x1dc06e84670836 0x84017810d008a 0x94021850b002e)))) (q (q (q (w 0x402001c0330006 0x36cc2fd40178046 0x21c2017c1a11042 0x47c7b54045936a) (w 0x16cc003883900da 0x1afc4348817002e 0x1e001802b0e2a 0x17e07289d701d9)) (q (w 0x145c036817b01e5 0xe0c35f88b702ae 0x5c02f85010056 0x21944488861022a) (w 0x265a003c003000e 0x129420f84c30176 0x265402d88550cce 0x73c0408127026e))) (q (q (w 0x1afc3a789e1021e 0xac1c083831072 0x10c28588630046 0x219440b80070c82) (w 0x1e019800310aa 0x4dc03f83910829 0x26540878127039e 0x2784430885510c6)) (q (w 0x10c01583830d7e 0x44407f40178006 0xe5407b80a70012 0x5c03b80ad01f6) (w 0x1c00180430a16 0x42409486a68047 0x3dc20f807b0012 0x3540bc886b014e)))))) (q (q (q (q (q (w 0x218c07083f3015a 0xc42a80430a16 0xcc00f80770042 0x1640038023002e) (w 0x21842d788168007 0xe72003c1cd0006 0x5840b18813132e 0x205c05b87e0802f)) (q (w 0x204c6a98266803f 0x2ac054884902c6 0x86091800500de 0x1ab426c8de90061) (w 0x8e0418865011e 0x1cbc0118c5f0179 0x20c3fb83810d46 0x2ac05488490042))) (q (q (w 0x48c03780050542 0x1c00d8003023e 0x23c1e48cc08043 0x5e18e8163002e) (w 0x197451e855d0131 0xa2011c08f0792 0x122421486151e62 0xe043978743017a)) (q (w 0x212400b80830046 0xa84055831d0152 0x1bc0bc800504e6 0x1c01080950246) (w 0x1c6c00140058006 0x5e1ac883e800f 0x2044010c06502ad 0xd645a280831076)))) (q (q (q (w 0xc39486a30ace 0x8601080c68047 0x1401140298106 0x20440e3883c8047) (w 0x22dc08e883b1086 0xc01180170706 0x159c0144017800a 0x20ec39486a30047)) (q (w 0xc00288110063 0x212425780728067 0x31406580db0fb6 0x14fc1c3837d00c2) (w 0xcc41e858708c2 0x1441d8811030a 0xe0c45b8667002e 0xce0018edb0006))) (q (q (w 0x207439486a30051 0x14019800310de 0x1442c040298ace 0xe0c4df8931116e) (w 0xa401688750752 0xcc40e886f107e 0x190400280030cce 0x24c467d4029802e)) (q (w 0x3b6c01840338706 0x16676d88108087 0x1ce402940438086 0x26f434d82c704ee) (w 0x18403e80d701b6 0x61473a853f03b2 0x211441e85871436 0x3b6c1c188b71076))))) (q (q (w 0x26fc3b9805900a7 0xb22021c0430752 0xa5202dc27705ca 0xb443a8051003a) (w 0x1a7c02d8023003b 0xdd43518931116e 0x311c41f87290706 0xa4021881d10de)) (q (w 0x5c32080050006 0x137200bc035000b 0x35c4de82770c36 0xf5c1be806100fa) (w 0x20f42c381850a86 0x22dc41d88431022 0x8e1ba89af0706 0x14ccc50005)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(1,46),(2,8855473083362518974579),(3,1035933479625818154),(5,307045703770550168085833588783),(6,15975393834818532139030),(7,4169342507558486753286),(8,391843957598109710),(11,8671005642625423458419),(12,1974503),(13,2072769),(14,267914992636017768424495537763701548907252229798748198),(15,12215058479),(16,10552015048350904999950),(17,5030617007164318820396362742890543),(18,1581239),(19,287),(20,15435489319),(21,432),(23,7505115550092952816780514607906870),(24,8671005648115196157999),(25,62126769430570),(26,1974507),(27,4612230989719581900815),(28,247725469846388753),(29,12416589889),(30,1925351),(31,623996741539562493402816790642),(32,136901547188390),(34,9150639029324633497699),(35,623996741834741925980799418482),(36,9298240005718479364138),(37,1581237),(39,8523382168583398432918),(40,91277847448042775972798509),(41,503678055721544838947968818355698449965103),(42,1121516718168154259),(43,2072757),(44,864791191597006895),(45,11437499275394888933414),(46,98415552807026),(48,284758549830665695489943715862),(49,9335137999664885547226),(52,8855473083360102506543),(56,1342130966025822218),(57,118761685827734),(58,1378131176279400466),(60,118211594469526),(62,111834272426507672301527059),(67,118761685926038),(68,120410617782426),(73,292764215570391063),(74,1581229),(75,120410617757835),(87,132506923524311),(89,139104395567159),(91,3691372569),(95,129207314825355),(97,1918673077040220094479),(99,180238),(102,128657558495279),(111,25993897478173524536410118),(113,1035946122064060530),(117,869288196906827891),(119,168229104672791),(126,14362787854),(131,2351296),(135,14630608971),(139,385050),(141,131951059410991),(144,100615649935474),(146,4206091864026900660242),(151,12148097178),(154,1015872),(156,96725355269307110237872146),(162,226507516026935),(164,1135039063197958186),(181,1121520566727778418),(184,222104838832168),(186,8634067138824708964486),(191,1085496717980836020),(208,8634112154473641828406),(211,15053083657681976754216),(213,16106659887),(226,1949911),(229,120410953375858),(255,517972787999858726),(264,9187564043225575850098),(316,2029376059480614297610),(330,532536),(333,1499200),(339,1693419988130267224),(341,1693419988130267192),(368,1017933926738837618),(389,10588822941716588077070),(395,208915598835820),(402,21475369016),(405,15436898419),(423,58830448975883),(429,113652235457531251960594505),(439,413),(442,420),(446,307043890308155370335036063782),(448,428),(449,424),(462,213014),(473,986407080079573106),(488,16107307089),(491,517972787932479526),(493,63779392733266),(513,9298239943588489093232),(516,9298280536463375671411),(526,130872971774374953070288910),(533,463901001410535438),(540,385046),(577,463901001343385614),(581,29058670640),(590,5838921775),(596,1135041810433212531),(598,119311441690777),(608,58830449360938),(626,9187464955233519591538),(631,63779392602162),(634,76171477301774764259303488),(661,4362461201),(672,11437499269896189689875),(684,9187564034427402395801),(694,1269807),(696,517973337956999210),(707,7261682063566002567025611843829807),(713,114852565094406983399596124),(715,33853944816841031007174696),(725,16644571191),(727,56628540203050),(832,563016481593196636),(839,13651153631026661179442),(844,222652312666118),(845,224851335921670),(847,3449143),(849,3514655),(867,3186983),(868,3186987),(872,3318099),(883,3186995),(891,1139543212648317098),(893,3547447),(906,3547457),(919,3514703),(921,3187027),(1100,132506923581613),(1115,3481959),(1127,29058351118),(1133,1441214007528063023),(1142,11437526296992653131814),(1156,1121523864993988761),(1176,3481903),(1179,463918595878346769),(1188,3547439),(1189,6125552635188981368508883293814790),(1226,128658296430691),(1227,14631010331),(1235,3481969),(1239,3449203),(1246,32340684347767820887670790),(1257,13208332681418425950255),(1264,3481963),(1280,13577366650333239574576),(1293,8634112159971199967296),(1297,532528),(1298,1914056233065988110),(1317,563016481593032760),(1326,175930249584696),(1350,307042983687456023622700843014),(1432,198463056855046),(1440,9335174027361318961352),(1490,1121523865061171353),(1531,13208413748962376736809),(1532,157236001693710),(1564,1441220608355999797),(1565,1747432393037717551),(1566,222657211752454),(1568,1819489987075645487),(1616,31131758528153741401669642),(1649,126456051392551),(1753,9150404784419448447030),(1780,68727597850716),(1810,183623408468015),(1820,118207768879242),(1825,26391433494550),(1826,19193520150),(1830,222654258888719),(1858,28110587807869520008265734),(1860,213858702778378),(1862,66524816007216),(1877,891425031574052344718489354278),(1901,7583834159),(1904,1010267275345448851108805279782),(2008,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f406b823b1379 0x1a8c063842b0042 0x1a7c02d89af0702 0x85c511402d86ea) (w 0x882016c5af005a 0x310406b89bd1c9a 0x3a340d682cd0506 0x21b40bc82ef11da)) (q (w 0xa402d802d10e2 0x1a7c1c189310166 0xc92014c00306ea 0x13041f18a230016) (w 0xdbc38586670ae2 0x10e10a848a8017 0x186c37481390bf9 0xe344de800101be))) (q (q (w 0x85c063807d002a 0xdd44d7836f0e16 0x150c28d881b03b2 0x68401580430a2e) (w 0x288c40c8383116e 0x68440f881b0016 0x8c00180291032 0x1400d8667002e)) (q (w 0x8d47d840018006 0x7345a080071446 0x5fc2db859b00c6 0x3a243b540078dee) (w 0x6b403081d91d56 0x2cc4e9817906fa 0x204441e8a1b030a 0x22dc33385c51076)))) (q (q (q (w 0x614016400b8706 0x212419085588053 0x10e405b80db0fc6 0x2cc014804382f2) (w 0x61c1f18a8c8053 0x24c411085710982 0xe44598405f8706 0x17c10a83d71d56)) (q (w 0x26c1a7823b046e 0x45c21c80831446 0xa440c81a11036 0x22dc32086670b8a) (w 0x1904003800b0706 0xcac001801b0002 0x1a8c0104001800a 0xba416440078702))) (q (q (w 0x2fdc0b8400b84ee 0x7640e885030d32 0x120c003807d01ae 0x26bc1c188b7018e) (w 0xdd434f81850016 0xa600180218106 0x6d40ec869b1dc1 0x10ac241807d01ae)) (q (w 0x145c1ba89af018e 0x1861c188b7030a 0xa402288770106 0x10c2014c0030b8a) (w 0x1dac3b78733187a 0x13bc22783a70a92 0xb0c1628a4b0556 0x185c1b787a102fa))))) (q (q (q (q (w 0x6d4155406381ae 0x87c11089bd05e2 0x35c005c0630016 0x31c5fc815700fa) (w 0xdbc3d083810d46 0x26bc34f83831262 0x20c30b886d06ea 0xc014887110e6)) (q (w 0xfa474240298b8a 0xf5a031cde9062e 0xd3c0318187002a 0xe0435180c702ae) (w 0xe0c45b835b0f56 0x20c031c36f0f42 0x68440f8db31036 0xa440c802f1042))) (q (q (w 0xc00b8375135e 0x1a00bc001000a 0xc032c5670106 0x5c44c80030086) (w 0x182021c32b000a 0x171404180070a06 0x18600180078c82 0xb8c18f82950b0d)) (q (w 0x12a432d865f0a72 0x21243f184af010e 0x31c5fc80c50196 0xe0c45b83810d46) (w 0xc04180610006 0x1400b80010086 0x6d434d81a68003 0x7fc10f8015074a)))) (q (q (q (w 0x440b400587ae 0x4ba00bc04b0003 0xcc0184043839a 0xc4032886e8063) (w 0xc000812f039a 0x12200bc817002e 0x14a018c01b0086 0xe0c1ba89af13c2)) (q (w 0xcc010887c8067 0xcc00e883e8043 0x61402b80210c82 0xe0c45b8931054a) (w 0x21bc76d883a803b 0x16200ec031003a 0x5c00e881d0096 0xe0a00bc0010006))) (q (q (w 0xd400b401d944a 0xc606885408043 0x7440ec817d04f1 0x24c400e821f018e) (w 0x5743fc40338706 0x32c74487e30232 0xe0435180c702ae 0x8640188e4c8087)) (q (w 0x310461d87cb0086 0xca018c83b0a56 0xc2019c2a50106 0xa9443680330096) (w 0x841ba869f0002 0x1c01440318006 0xc0188021002e 0x1840168022800f)))))) (q (q (q (q (q (w 0x61400386670096 0x8400b80010062 0x1f465040078006 0x87c06381d903a2) (w 0x26bc1c18931003a 0x8dc650401d86ea 0x190402580051022 0x18a011c5c5054a)) (q (w 0x8c40f802f1b66 0x55c00e807d069e 0xa944108083018e 0xe0c49883810d46) (w 0x68440c8375135e 0x20c00e40239036 0x7640d8819054a 0x1a6465080150a35))) (q (q (w 0x31c0ab807d069e 0xe0c45b83810d46 0x146a014c375135e 0xa410c821706fa) (w 0x12c40882371882 0x206c0118667003a 0x22dc00388190342 0xc00b80210706)) (q (w 0xc2b68001054a 0x1e04180028003 0x1a6441c805b1881 0x1bec110821f03b2) (w 0x252406380d701a2 0x219200bc0030056 0x5c161883911b6 0xc063836f0e16)))) (q (q (q (w 0x21d476d883c802f 0x6400d8003002e 0x76049821e802f 0x205c0008007002d) (w 0xa003c001007a 0x51443e40178872 0x861b78a230482 0x712011c03d0001)) (q (w 0x21145d280730a46 0x21fc3f58edb095e 0x30ec1728a5c8053 0xe1c71283cb1d12) (w 0x21d43f384af00e6 0x32c062801d0482 0x12c04a8178803b 0x1cbc00e88390812))) (q (q (w 0x2fe442480290e2a 0x31406583810d46 0x8c0158949018e 0x20c0018001000e) (w 0x1a3c434401d8006 0x73420f8221058a 0x33402780eb0112 0xdd44d7802b1292)) (q (w 0x32c3f080c50006 0x100426d800e8053 0x43c42a859303b2 0xa443188690292) (w 0x3441b787ab0e5e 0x55c08a80c701ae 0x3e00183810d46 0x21d443e84030015))))) (q (q (q (q (w 0x1bec43584f5001e 0x1444010836f0f42 0x35c068802b1292 0x55c5fc8849018e) (w 0x20c00183810d46 0x8c0038001003a 0xb0c4a540078006 0x64003400b85ca)) (q (w 0x10e2000c8170002 0x904041802b083a 0x400180251072 0xbdc192400790ca) (w 0x7603183da801f 0x12010c019000d 0x140c1a7805f042a 0x8e01589490136))) (q (q (w 0xd3c020817b0009 0x218c14a850305c6 0x45c21c809b0c82 0x2184041802b1292) (w 0x252a014c0350b8a 0x8ec61d86c7031a 0x84014829a805b 0xa600380010006)) (q (w 0x3894110856b0bf9 0x1b9c00a801300ea 0x882009cc3b005a 0x1cbc009401580e2) (w 0x25241ba89af0702 0x1a009c0830056 0x284347402d806a 0xe7406380370146)))) (q (q (q (w 0x13ba017c375135e 0x2018c09d013e 0x8dc01140338536 0x10e443b88710916) (w 0x8e0158083022e 0x32844de839107ad 0x3c11b823b00be 0x21844ca848b069e)) (q (w 0xac041871510c6 0x8c21c81170136 0x1c01680030b8a 0x3e01980290042) (w 0xdec22885970d01 0x1b9c03a868f0862 0x8ec6208c3b0da2 0x1c5461c848b046e))) (q (q (w 0x328436480148047 0x252424582371876 0x11b428982a6802b 0x88403a868f0bfa) (w 0x4ac02686e70046 0x55c24580151876 0x1e844a483810d46 0x30e41ba89af06de)) (q (w 0xbc018802b0e2a 0x17f40778294802b 0x328434c861d0dd6 0xd3c11b8005030e) (w 0x21dc43880450916 0x25240418375135e 0x10e408b809b0056 0x21b4009848a800b))))))) (q (q (q (q (q (w 0x10e408b809b0056 0x54281801c8027 0x185c61c80130c2e 0xac38a8083000a) (w 0x84019800f006a 0x415e80030052 0x2802000c0070b8a 0x1643281350236)) (q (w 0x55c06281150241 0x20c00080031c8a 0x3e01380078006 0x4e41c81ab0005) (w 0x4a006c00d0055 0x41c0034015806a 0x3c00f8002800f 0x2e175800a801f))) (q (q (w 0x36000800d0005 0x72c1d980bf1c71 0x76000800f095e 0x5e42480db002d) (w 0x2fc0078e390765 0x205a00fc0010396 0x2940924017802e 0xe418582e90472)) (q (w 0x8e24e88488043 0x5d404b83ed09f5 0x72c02a82e100ba 0x40b5800f09ca) (w 0x84401d8908804f 0x8c2a68001001e 0x4e00180131072 0xbac17280c30015)))) (q (q (q (w 0x14414a80d101ae 0x24c44318861001a 0x5400188390706 0x205c2d588170026) (w 0x2e00d8007800e 0x360038163001d 0xdac1c189a70009 0x1c1e888630006)) (q (w 0x1600c803d001a 0x74009c0691091 0x140038025006a 0x274a00ac003001a) (w 0x4541c388cf0ed2 0x1404073808900f2 0x7c01f8009095a 0x72c07180bf10c2))) (q (q (w 0x2c0078001102e 0x1400a80030106 0x340098007004a 0x1400380250006) (w 0x390c01080108013 0x338c06d8bf9126e 0x43e4886110d2 0x2124001800d0106)) (q (w 0x9400a8005015e 0x9440b80070012 0x9c07e4009800e 0x2c012800f02be) (w 0x1428580030106 0x5a006c0070012 0x14285800d008e 0x9400580090002))))) (w 0x265c08b4001800e 0x4007800702be 0x6 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  intro h15 h31 h39 h48 h55 h59 h61 h79 h80 h94 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2570574 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3960,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1089 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u39 Z319 39),Z4167,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1248,Z2203,(R u63 Z3265 63)⟩,⟨(R Z590 u16 16),Z1414,Z2488,Z3593⟩,⟨Z926,(R u98 Z1736 98),(R Z2747 u125 125),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1155 u31 31) u55 55),Z2065,Z2978⟩,⟨(R u1 Z423 1),(R Z1285 u81 81),Z2233,Z3335⟩,⟨Z626,Z1440,Z2624,Z3641⟩,⟨Z963,Z1799,Z2787,Z3858⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4076,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1191,Z2106,Z3071⟩,⟨Z498,Z1344,(R (R Z2300 u47 47) u61 61),Z3488⟩,⟨(R Z666 u79 79),(R (R Z1499 u95 95) u125 125),Z2655,Z3721⟩,⟨(R u82 Z1007 82),Z1852,(R u127 Z2850 127),Z3901⟩⟩,⟨⟨⟨Z244,(R (R Z4135 u48 48) u112 112),Z244,Z244⟩,Z1217,(R u98 Z2157 98),(R Z3121 u123 123)⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),Z2349,Z3543⟩,⟨(R u80 Z817 80),(R u94 Z1546 94),(R Z2696 u114 114),Z3786⟩,⟨(R Z1048 u17 17),(R u34 Z1910 34),Z2895,(R (R Z3931 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4030,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1109 82),(R u39 Z2014 39),Z2958⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1259 u17 17),Z2211,(R u63 Z3271 63)⟩,⟨Z600,Z1425,Z2525,Z3613⟩,⟨Z937,(R u39 Z1751 39),(R Z2752 u125 125),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4056 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1168,Z2076,(R Z2991 u50 50)⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2253,Z3352⟩,⟨(R u15 Z632 15),Z1445,Z2633,Z3682⟩,⟨(R Z967 u81 81),Z1824,Z2794,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4115 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1199,(R Z2114 u97 97),Z3088⟩,⟨(R u15 Z517 15),(R (R Z1363 u31 31) u59 59),Z2313,Z3495⟩,⟨(R u94 (R u80 Z709 80) 94),(R u94 Z1530 94),(R Z2670 u50 50),Z3735⟩,⟨(R u82 Z1012 82),(R u39 Z1867 39),Z2872,(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4139 u48 48) u112 112),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1225,Z2166,(R Z3198 u61 61)⟩,⟨Z548,Z1398,Z2363,Z3559⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u94 Z1552 94),Z2707,Z3792⟩,⟨Z1058,(R u34 Z1922 34),(R Z2906 u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4035,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2030,(R Z2963 u125 125)⟩,⟨(R u80 Z384 80),Z1265,(R Z2220 u123 123),Z3319⟩,⟨(R u80 Z610 80),Z1429,Z2594,Z3617⟩,⟨Z949,(R u39 Z1765 39),Z2762,Z3837⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4062,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1180 u95 95),(R Z2086 u33 33),Z2997⟩,⟨(R u65 Z450 65),(R u94 (R u82 Z1319 82) 94),Z2265,Z3437⟩,⟨Z650,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2643,Z3688⟩,⟨(R u18 Z974 18),(R u98 Z1829 98),(R Z2802 u114 114),Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4121,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1208,(R u34 Z2122 34),(R Z3094 u59 59)⟩,⟨(R u15 Z524 15),Z1369,(R Z2325 u125 125),Z3517⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u94 Z1535 94),Z2680,Z3741⟩,⟨Z1027,Z1887,(R Z2881 u55 55),Z3915⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4156,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1234,Z2185,Z3220⟩,⟨(R Z560 u79 79),Z1403,Z2375,Z3572⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z2724 u55 55) u61 61),Z3800⟩,⟨Z1065,(R u98 Z1942 98),(R Z2911 u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1135,(R (R Z2059 u103 103) u112 112),Z2968⟩,⟨Z402,Z1277,Z2226,Z3325⟩,⟨(R u15 Z620 15),Z1436,(R (R Z2619 u55 55) u59 59),Z3632⟩,⟨Z953,Z1792,(R Z2779 u50 50),Z3847⟩⟩,⟨⟨⟨Z184,(R (R Z4070 u48 48) u112 112),Z184,Z184⟩,Z1185,Z2093,Z3007⟩,⟨Z469,(R u82 Z1329 82),Z2276,Z3463⟩,⟨Z654,(R u94 Z1478 94),Z2647,Z3706⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),(R u127 Z2837 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4128,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1213,(R u98 Z2145 98),Z3113⟩,⟨(R u15 Z530 15),(R Z1388 u95 95),Z2329,Z3538⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u94 Z1540 94),Z2691,Z3763⟩,⟨Z1039,(R (R Z1901 u97 97) u103 103),Z2886,Z3924⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4161,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1241,(R (R Z2196 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z575,Z1410,(R Z2379 u112 112),Z3578⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u80 Z1649 80),Z2733,Z3808⟩,⟨(R Z1074 u81 81),Z1955,Z2932,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4024,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2946⟩,⟨(R u39 (R u15 Z320 15) 39),Z1251,Z2205,(R u63 Z3266 63)⟩,⟨(R u80 Z596 80),Z1421,Z2499,Z3594⟩,⟨Z934,(R u98 Z1739 98),(R Z2748 u125 125),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,Z2067,Z2981⟩,⟨(R u1 Z424 1),(R Z1286 u81 81),Z2239,Z3337⟩,⟨Z628,Z1441,Z2626,Z3652⟩,⟨(R Z964 u81 81),(R u34 Z1801 34),Z2788,Z3860⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4077,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,Z2109,Z3082⟩,⟨(R Z510 u66 66),Z1349,(R (R Z2302 u47 47) u61 61),Z3489⟩,⟨(R Z667 u79 79),(R u94 Z1527 94),Z2656,Z3722⟩,⟨(R u82 Z1008 82),(R u39 Z1854 39),(R Z2855 u103 103),Z3902⟩⟩,⟨⟨⟨Z275,(R (R Z4136 u48 48) u112 112),Z275,Z275⟩,Z1218,(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z542,Z1394,(R Z2351 u48 48),Z3545⟩,⟨(R u80 Z820 80),(R u94 Z1547 94),(R Z2697 u114 114),Z3787⟩,⟨Z1051,(R u34 Z1911 34),Z2897,Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u94 (R u82 Z1113 82) 94),(R u39 Z2017 39),(R (R Z2959 u123 123) u125 125)⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1260 u17 17),Z2214,(R u63 Z3273 63)⟩,⟨(R u80 Z603 80),Z1426,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3614⟩,⟨(R Z938 u17 17),(R u39 Z1752 39),Z2753,Z3832⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,(R Z1176 u95 95),Z2077,Z2992⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2257,Z3417⟩,⟨(R u15 Z633 15),Z1446,Z2636,Z3683⟩,⟨(R Z969 u81 81),(R u98 Z1826 98),Z2795,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1200,(R Z2115 u97 97),Z3089⟩,⟨(R u15 Z518 15),(R (R Z1364 u31 31) u59 59),Z2315,Z3496⟩,⟨(R u94 (R u80 Z711 80) 94),(R u94 Z1532 94),(R Z2673 u50 50),Z3737⟩,⟨Z1021,(R u39 Z1868 39),Z2874,Z3912⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4140 u48 48) u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1226,Z2170,(R (R Z3199 u30 30) u61 61)⟩,⟨Z554,Z1399,Z2364,Z3560⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1606,Z2719,Z3793⟩,⟨Z1059,(R u98 Z1932 98),(R Z2907 u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2053,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u80 Z388 80),Z1268,(R Z2221 u123 123),Z3321⟩,⟨Z615,Z1430,Z2598,Z3618⟩,⟨Z950,Z1780,Z2767,Z3839⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,(R Z1181 u95 95),(R Z2088 u33 33),Z2998⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2269,Z3451⟩,⟨Z651,(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2644 u123 123),Z3697⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),(R Z2804 u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4123,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1210,(R u34 Z2125 34),(R Z3096 u59 59)⟩,⟨(R u15 Z525 15),Z1370,(R Z2326 u125 125),Z3521⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u94 Z1536 94),Z2681,Z3745⟩,⟨Z1032,Z1888,(R Z2882 u55 55),Z3916⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4157,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1235,(R (R Z2191 u47 47) u59 59),(R u94 Z3221 94)⟩,⟨(R Z561 u79 79),Z1404,(R Z2376 u112 112),Z3574⟩,⟨(R u82 Z906 82),(R (R Z1631 u16 16) u31 31),(R (R Z2726 u55 55) u61 61),Z3803⟩,⟨Z1069,(R u98 Z1943 98),Z2912,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2061 u103 103) u112 112),Z2969⟩,⟨(R u1 Z417 1),Z1280,Z2227,Z3327⟩,⟨(R u15 Z621 15),Z1437,(R (R Z2620 u55 55) u59 59),Z3633⟩,⟨Z960,(R (R Z1794 u97 97) u103 103),Z2781,Z3848⟩⟩,⟨⟨⟨Z186,Z4073,Z186,Z186⟩,Z1187,Z2096,(R Z3015 u114 114)⟩,⟨Z471,(R u94 (R u82 Z1332 82) 94),Z2294,Z3464⟩,⟨Z663,(R u94 Z1479 94),Z2652,Z3716⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),(R u127 Z2841 127),Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4129,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z531 15),(R (R Z1389 u95 95) u123 123),Z2335,Z3539⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u94 Z1541 94),Z2692,Z3765⟩,⟨Z1043,(R (R Z1904 u97 97) u103 103),Z2888,Z3925⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4162,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1242,Z2197,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z579,Z1411,(R Z2381 u112 112),Z3579⟩,⟨Z917,(R u34 Z1723 34),Z2738,Z3809⟩,⟨Z1076,(R u39 Z1965 39),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4025 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R u82 Z1107 82) 94),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2947⟩,⟨Z329,Z1254,Z2207,(R u63 Z3268 63)⟩,⟨(R u80 Z597 80),Z1423,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3595⟩,⟨Z935,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2750 u125 125),Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1161,Z2070,(R Z2989 u50 50)⟩,⟨(R u1 Z426 1),Z1288,Z2243,Z3339⟩,⟨(R u15 Z630 15),Z1442,Z2630,Z3665⟩,⟨(R Z965 u81 81),(R u34 Z1802 34),Z2789,Z3861⟩⟩,⟨⟨⟨Z194,Z4078,Z194,Z194⟩,Z1197,(R Z2111 u97 97),Z3083⟩,⟨Z512,Z1355,Z2303,Z3491⟩,⟨(R Z668 u79 79),(R u94 Z1528 94),Z2664,Z3724⟩,⟨(R u82 Z1009 82),(R u39 Z1855 39),Z2859,Z3903⟩⟩,⟨⟨⟨Z276,(R (R Z4137 u48 48) u112 112),Z276,Z276⟩,Z1223,(R u98 Z2161 98),(R Z3123 u128 128)⟩,⟨Z546,Z1395,Z2361,Z3547⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u94 Z1548 94),(R Z2699 u114 114),Z3789⟩,⟨Z1052,(R u34 Z1916 34),Z2901,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4033,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),(R u39 Z2018 39),(R (R Z2960 u123 123) u125 125)⟩,⟨Z353,Z1262,(R Z2217 u123 123),Z3317⟩,⟨(R u80 Z604 80),Z1427,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3615⟩,⟨(R Z941 u17 17),(R u39 Z1763 39),Z2755,Z3833⟩⟩,⟨⟨⟨Z146,Z4060,Z146,Z146⟩,(R Z1177 u95 95),Z2080,Z2994⟩,⟨(R u65 Z447 65),(R Z1311 u30 30),Z2258,Z3424⟩,⟨(R u15 Z634 15),Z1447,(R Z2641 u123 123),Z3684⟩,⟨Z970,(R u98 Z1827 98),Z2799,Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4119,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1201,Z2117,(R Z3092 u59 59)⟩,⟨(R u15 Z519 15),(R (R Z1366 u31 31) u59 59),Z2317,Z3498⟩,⟨(R u94 (R u80 Z713 80) 94),(R u94 Z1533 94),Z2678,Z3738⟩,⟨Z1023,(R Z1877 u33 33),Z2877,Z3913⟩⟩,⟨⟨⟨Z300,Z4153,Z300,Z300⟩,Z1227,Z2174,(R (R Z3200 u30 30) u61 61)⟩,⟨Z558,Z1400,Z2365,Z3561⟩,⟨(R (R u80 Z829 80) u112 112),(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R Z2721 u55 55) u61 61),Z3794⟩,⟨Z1063,(R u98 Z1936 98),(R Z2909 u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,Z2056,Z2965⟩,⟨Z391,Z1273,(R Z2222 u123 123),Z3323⟩,⟨Z618,Z1432,(R (R Z2615 u55 55) u59 59),Z3619⟩,⟨Z951,Z1781,Z2768,Z3840⟩⟩,⟨⟨⟨Z175,Z4064,Z175,Z175⟩,Z1182,(R Z2089 u33 33),Z3003⟩,⟨Z455,(R u82 Z1323 82),(R Z2271 u112 112),Z3460⟩,⟨Z652,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2645 u123 123),Z3703⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),(R Z2805 u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4124 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1211,(R u34 Z2128 34),Z3111⟩,⟨Z528,Z1375,(R Z2327 u125 125),Z3524⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u94 Z1538 94),Z2682,Z3749⟩,⟨Z1037,Z1898,(R Z2883 u55 55),Z3917⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4158,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1236,(R (R Z2193 u47 47) u59 59),(R u94 Z3222 94)⟩,⟨(R Z564 u79 79),Z1406,(R Z2377 u112 112),Z3575⟩,⟨(R u82 Z907 82),(R u94 (R u80 Z1644 80) 94),Z2729,Z3805⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),Z2921,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2062 u103 103) u112 112),Z2972⟩,⟨(R u1 Z420 1),(R Z1282 u81 81),Z2231,Z3328⟩,⟨(R u15 Z622 15),Z1438,Z2621,Z3635⟩,⟨Z961,(R (R Z1795 u97 97) u103 103),Z2782,Z3849⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,Z1188,Z2102,(R Z3016 u114 114)⟩,⟨Z472,Z1341,(R (R Z2297 u47 47) u61 61),Z3465⟩,⟨Z664,(R u94 Z1481 94),Z2653,Z3718⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),(R u127 Z2843 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4131,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1215,(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z532,(R (R Z1390 u95 95) u123 123),Z2339,Z3540⟩,⟨(R u80 Z814 80),(R u94 Z1542 94),Z2693,Z3773⟩,⟨(R Z1044 u17 17),Z1905,Z2891,Z3929⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4163,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1245,Z2200,(R u127 Z3260 127)⟩,⟨(R Z587 u16 16),Z1412,(R u127 Z2420 127),Z3589⟩,⟨Z922,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2739,Z3810⟩,⟨(R u18 Z1077 18),(R u39 Z1971 39),(R (R Z2934 u59 59) u61 61),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),Z2011,Z2948⟩,⟨Z332,(R Z1256 u17 17),Z2209,(R u63 Z3269 63)⟩,⟨(R u80 Z598 80),Z1424,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3596⟩,⟨Z936,Z1746,(R Z2751 u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1167,Z2074,(R Z2990 u50 50)⟩,⟨(R u65 Z440 65),(R u18 Z1290 18),Z2252,Z3341⟩,⟨(R u15 Z631 15),Z1443,Z2632,Z3680⟩,⟨(R Z966 u81 81),(R u34 Z1813 34),Z2793,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1198,(R Z2112 u97 97),Z3084⟩,⟨Z515,(R Z1362 u31 31),Z2307,Z3493⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1529 94),Z2665,Z3733⟩,⟨(R u82 Z1011 82),(R u39 Z1866 39),Z2870,Z3908⟩⟩,⟨⟨⟨Z289,(R (R Z4138 u48 48) u112 112),Z289,Z289⟩,Z1224,(R u98 Z2163 98),Z3177⟩,⟨Z547,Z1397,Z2362,Z3553⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u94 Z1551 94),Z2700,Z3791⟩,⟨Z1053,(R u34 Z1917 34),Z2904,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 (R u82 Z1119 82) 94),(R u39 Z2021 39),(R (R Z2961 u123 123) u125 125)⟩,⟨Z363,Z1264,(R Z2219 u123 123),Z3318⟩,⟨(R u80 Z609 80),Z1428,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3616⟩,⟨Z948,(R u39 Z1764 39),Z2761,Z3835⟩⟩,⟨⟨⟨Z159,Z4061,Z159,Z159⟩,(R Z1179 u95 95),Z2083,Z2995⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2259,Z3434⟩,⟨Z637,Z1464,(R Z2642 u123 123),Z3686⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),(R Z2801 u114 114),Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4120,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1202,(R u34 Z2119 34),(R Z3093 u59 59)⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),(R Z2323 u125 125),Z3500⟩,⟨(R u15 Z735 15),(R u94 Z1534 94),Z2679,Z3739⟩,⟨Z1025,Z1886,(R Z2880 u55 55),Z3914⟩⟩,⟨⟨⟨Z303,Z4154,Z303,Z303⟩,Z1228,Z2179,(R (R Z3201 u30 30) u61 61)⟩,⟨(R Z559 u79 79),Z1401,Z2374,Z3564⟩,⟨(R u18 Z894 18),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2722 u55 55) u61 61),Z3799⟩,⟨Z1064,(R u98 Z1937 98),(R Z2910 u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4041 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1132,(R (R Z2058 u103 103) u112 112),Z2966⟩,⟨Z395,Z1274,Z2223,Z3324⟩,⟨(R u15 Z619 15),Z1433,(R (R Z2616 u55 55) u59 59),Z3620⟩,⟨Z952,Z1782,(R Z2776 u50 50),Z3841⟩⟩,⟨⟨⟨Z176,Z4069,Z176,Z176⟩,Z1184,Z2091,Z3004⟩,⟨Z460,(R u94 (R u82 Z1325 82) 94),(R Z2275 u112 112),Z3462⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),(R Z2646 u123 123),Z3704⟩,⟨(R u18 Z985 18),(R u98 Z1838 98),(R u127 Z2834 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4127,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1212,(R u34 Z2134 34),Z3112⟩,⟨(R u15 Z529 15),Z1381,(R Z2328 u125 125),Z3536⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u94 Z1539 94),Z2690,Z3756⟩,⟨Z1038,(R (R Z1900 u97 97) u103 103),(R Z2884 u55 55),Z3923⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4160,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1239,(R (R Z2195 u47 47) u59 59),(R u94 Z3223 94)⟩,⟨Z565,Z1407,(R Z2378 u112 112),Z3577⟩,⟨(R u82 Z910 82),(R u94 (R u80 Z1646 80) 94),Z2732,Z3806⟩,⟨(R Z1072 u81 81),(R u98 Z1949 98),Z2922,(R (R Z3952 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1154 u31 31) u55 55),Z2064,Z2977⟩,⟨(R u1 Z421 1),(R Z1283 u81 81),Z2232,Z3333⟩,⟨Z624,Z1439,Z2623,Z3639⟩,⟨Z962,(R (R Z1798 u97 97) u103 103),Z2783,Z3854⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4075,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1190,Z2103,(R Z3017 u114 114)⟩,⟨(R Z484 u2 2),Z1343,(R (R Z2299 u47 47) u61 61),Z3467⟩,⟨(R Z665 u79 79),Z1490,Z2654,Z3719⟩,⟨(R u82 Z1000 82),Z1850,(R u127 Z2847 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1216,(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z536,(R (R Z1392 u95 95) u123 123),Z2348,Z3542⟩,⟨(R u80 Z815 80),(R u94 Z1545 94),(R Z2695 u114 114),Z3774⟩,⟨(R Z1046 u17 17),(R u34 Z1906 34),Z2892,Z3930⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z4164,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1247,Z2201,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z588 u16 16),Z1413,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3591⟩,⟨Z924,(R u98 Z1735 98),Z2745,Z3813⟩,⟨(R u18 Z1083 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
