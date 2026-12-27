import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2576098 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981413) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1450033) (lf 66526963769431) (lf 3350935)) (node (lf 96766755192972) (lf 66524279136297) (lf 139103322218653) (lf 3383707)) (node (lf 972878684850667668) (lf 581699) (lf 68727060930605) (lf 12215148598)) (node (lf 1466531) (lf 12322848423038629232654) (lf 14020102025498287898684) (lf 12483166266))) (node (node (lf 9597689991) (lf 63225878470707) (lf 136903762043081) (lf 3490127)) (node (lf 14161207443) (lf 1116994424628740264) (lf 53332555800609) (lf 119856431841296)) (node (lf 120409073885339) (lf 1876173) (lf 1666395641519685682) (lf 835619)) (node (lf 56628540153895) (lf 50033618214931) (lf 8658034785) (lf 917571))) (node (node (lf 900812294652502150) (lf 3825639445) (lf 12765570287955624935450) (lf 3514795)) (node (lf 47832447000599) (lf 846779546229620890) (lf 893029) (lf 10201186328)) (node (lf 121506572230797) (lf 7047159881) (lf 112434528969722038816768052) (lf 14630469678)) (node (lf 15637749927) (lf 7852433491) (lf 3211535) (lf 16643981390))) (node (node (lf 95118293082253) (lf 1396146674501828630) (lf 68725987057749) (lf 3391859)) (node (lf 12282159239) (lf 139100906021021) (lf 66528037642281) (lf 10469531676)) (node (lf 2214830105) (lf 7315497035) (lf 66527500640313) (lf 12214640694)) (node (lf 7315234859) (lf 52232641372183) (lf 3162411) (lf 133055537627226)))) (node (node (node (node (lf 1597575) (lf 16241279078) (lf 1597575) (lf 1597575)) (lf 3288719377) (lf 66526426882073) (lf 3473729)) (node (lf 5570207763) (lf 3825541145) (lf 8265136760400524181660) (lf 3506559)) (node (lf 50031738724379) (lf 1630403) (lf 16980484269) (lf 1335363)) (node (lf 1417379) (lf 7583948873) (lf 139104597409980) (lf 639043))) (node (node (lf 10134610055) (lf 102816485367955) (lf 123709622493337) (lf 3473751)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 15101296856) (lf 9664593936)) (node (lf 14698111115) (lf 47834058006599) (lf 133605898215603) (lf 16241279011)) (node (lf 56628540137479) (lf 133605092925651) (lf 1056865) (lf 16643981379))) (node (node (lf 5033385995) (lf 12685058227) (lf 120410684874907) (lf 3342691)) (node (lf 10268893331) (lf 4094124077) (lf 1941733) (lf 10201374744)) (node (lf 990878240020267148) (lf 15638143177) (lf 136905641320661) (lf 835630)) (node (lf 12416524425) (lf 14564368595) (lf 3162395) (lf 14362124374))) (node (node (lf 1171471) (lf 101717107859607) (lf 123709890977997) (lf 3342709)) (node (lf 7896026202252887867526) (lf 1135011022429913244) (lf 1941731) (lf 119857237147676)) (node (lf 6509830173) (lf 14832738507) (lf 13872528070709319761976) (lf 133053121708086)) (node (lf 7315365933) (lf 12617996332616565440534) (lf 3457327) (lf 15369764960)))) (node (node (node (node (lf 1335443) (lf 16643981424) (lf 1335443) (lf 1335443)) (lf 7583703081) (lf 53332287234073) (lf 3178821)) (node (lf 3422773267) (lf 101717107974297) (lf 6510338139) (lf 10939924496)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 62129722695729) (lf 14362001443)) (node (lf 1876137) (lf 7584096333) (lf 1139544861982818492) (lf 14630469699))) (node (node (lf 13355901063) (lf 133602945163411) (lf 136904298930329) (lf 3391835)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 15101296856) (lf 85772107743256)) (node (lf 8043618171440365453450) (lf 56630687883271) (lf 1099011914909499570) (lf 16912449571)) (node (lf 92370185240710) (lf 120410953375891) (lf 3293443) (lf 14362001486))) (node (node (lf 11476787339) (lf 12416622741) (lf 120960977551514) (lf 3309929)) (node (lf 12282175639) (lf 4094074909) (lf 1612345848116068390) (lf 133051108442136)) (node (lf 10403111055) (lf 50033081294923) (lf 139104933028021) (lf 16912449582)) (node (lf 32438747504683) (lf 16443449557) (lf 3178789) (lf 133055269191766))) (node (node (lf 9961593089371192508422) (lf 101167352037526) (lf 121510733455517) (lf 3424633)) (node (lf 84628054252200188107210772) (lf 4094107681) (lf 15906463915) (lf 10469818396)) (node (lf 6509830161) (lf 14832738445) (lf 136905573990584) (lf 13087752250)) (node (lf 11879686285) (lf 118761685926038) (lf 3424567) (lf 136354475212896)))) (node (node (node (node (lf 1543626759) (lf 138555109113976) (lf 1543626759) (lf 1543626759)) (lf 11879645328) (lf 119311441764505) (lf 3342663)) (node (lf 12013707411) (lf 136901614297241) (lf 6376087631) (lf 9664225296)) (node (lf 102814874558611) (lf 1679561) (lf 64329148424243) (lf 15033172003)) (node (lf 1026919682631073954) (lf 1728595) (lf 8658067569) (lf 1876035))) (node (node (lf 84122371432583) (lf 8929061900174174208146) (lf 9150593986187708924056) (lf 3375457)) (node (lf 954862087519248530) (lf 102816351084699) (lf 1089996469384528034) (lf 100065759117336)) (node (lf 85837127663781805736280084) (lf 109964519030918) (lf 66528306159701) (lf 548910)) (node (lf 7046897705) (lf 8929188018558074372242) (lf 3482023) (lf 1876046))) (node (node (lf 13624500363) (lf 1499191) (lf 53332555817037) (lf 3285391)) (node (lf 118209782161559) (lf 103916399665309) (lf 66527500755017) (lf 10940022812)) (node (lf 1261710) (lf 14698504331) (lf 2039929) (lf 12214452278)) (node (lf 12550758539) (lf 1761367) (lf 3309861) (lf 14630559834))) (node (node (lf 79724190736521) (lf 66524279136309) (lf 139103322218709) (lf 3375485)) (node (lf 119309428007061) (lf 1441222253529727008) (lf 15235375275) (lf 138548935098396)) (node (lf 417827) (lf 6375989319) (lf 68726792364093) (lf 123157785346106)) (node (lf 1360113478899417126) (lf 1777753) (lf 3359035) (lf 917605))))) (node (node (node (node (node (lf 1138823) (lf 16644874360) (lf 1138823) (lf 1138823)) (lf 3288719405) (lf 53332287348761) (lf 3375425)) (node (lf 96766755192968) (lf 66524279136281) (lf 139103053717661) (lf 3408255)) (node (lf 972878684850667656) (lf 614467) (lf 13429734148748914294828) (lf 12482723875)) (node (lf 1859747) (lf 6510207053) (lf 139104664527069) (lf 133053390143546))) (node (node (lf 10134560903) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3359063)) (node (lf 12013756563) (lf 1116994424494424216) (lf 6510321697) (lf 123154966773776)) (node (lf 12550627475) (lf 1876181) (lf 1666395090623021106) (lf 1335398)) (node (lf 30239724199943) (lf 63227757748243) (lf 1056889) (lf 1597552))) (node (node (lf 1138699) (lf 7852204085) (lf 12765570287405265141786) (lf 3539297)) (node (lf 47832446984211) (lf 102816283967642) (lf 958565) (lf 117657945423896)) (node (lf 121508719730843) (lf 14564270279) (lf 112434676543674628493180980) (lf 15033172014)) (node (lf 12416589993) (lf 7852466261) (lf 3162391) (lf 16912449614))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 68725987057741) (lf 3424627)) (node (lf 14429642887) (lf 139100905971869) (lf 108807751488355205353373736) (lf 13087506460)) (node (lf 53328528777241) (lf 761933) (lf 13872528070710125199448) (lf 15369420854)) (node (lf 4094042157) (lf 12617996333166656897094) (lf 3309867) (lf 136354072559706)))) (node (node (node (node (lf 1204363) (lf 16643981414) (lf 1204363) (lf 1204363)) (lf 7583703087) (lf 66526963769429) (lf 3506497)) (node (lf 1812127763) (lf 8120639529) (lf 9298167940976811344028) (lf 3539327)) (node (lf 50031738707987) (lf 1663171) (lf 15906480301) (lf 1597603)) (node (lf 1482915) (lf 7584096335) (lf 139104597278908) (lf 1597518))) (node (node (lf 11208351879) (lf 133603213615283) (lf 136903762026649) (lf 3490135)) (node (lf 15944596496403) (lf 32439015923739) (lf 15101296856) (lf 133050571571216)) (node (lf 14698373275) (lf 56630151028807) (lf 134156727894226) (lf 16241680498)) (node (lf 88858040197222780681601030) (lf 118211795902611) (lf 3162371) (lf 16644595832))) (node (node (lf 9597722763) (lf 12148170901) (lf 120960977617098) (lf 3359079)) (node (lf 100615582834835) (lf 4094124061) (lf 2007269) (lf 15369175064)) (node (lf 990895282651873428) (lf 14564270217) (lf 136905641320629) (lf 917550)) (node (lf 15637881001) (lf 14832804051) (lf 3375389) (lf 15369683030))) (node (node (lf 43433863553039) (lf 828762948696850582) (lf 139103322218715) (lf 3252619)) (node (lf 31338296188951) (lf 1135011022429847708) (lf 1941707) (lf 123155772080156)) (node (lf 2214797329) (lf 15906480331) (lf 136905641107641) (lf 136351656640566)) (node (lf 11879686315) (lf 119311441748119) (lf 3522863) (lf 15033221216)))) (node (node (node (node (lf 1597587) (lf 16912449648) (lf 1597587) (lf 1597587)) (lf 7583703057) (lf 66526963769369) (lf 3293509)) (node (lf 5570256915) (lf 136901614297269) (lf 6510338135) (lf 9664053264)) (node (lf 10537361547) (lf 1646787) (lf 7584161841) (lf 14362632278)) (node (lf 1482925) (lf 7584096329) (lf 1056863) (lf 14631329882))) (node (node (lf 13356032135) (lf 133603213598867) (lf 136903761928345) (lf 3473755)) (node (lf 99516339658901) (lf 103916399648939) (lf 1859683) (lf 10200834072)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 133605831098546) (lf 16912769148)) (node (lf 3288670247) (lf 133605092909203) (lf 3326211) (lf 14630469710))) (node (node (lf 13624270987) (lf 16443187381) (lf 120410617757850) (lf 3342697)) (node (lf 14429659287) (lf 8389107765) (lf 1612345298024710182) (lf 136349643374616)) (node (lf 10335993998) (lf 50033081278475) (lf 9150688575524852891828) (lf 102266795671606)) (node (lf 32438747488267) (lf 16443482325) (lf 3195173) (lf 136353804124246))) (node (node (lf 9731956875) (lf 100617260679318) (lf 139103053766861) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 4094042145) (lf 1859787) (lf 10469900316)) (node (lf 1335331) (lf 15906480269) (lf 136904768684216) (lf 12482887738)) (node (lf 15906349229) (lf 972895731106496662) (lf 3473719) (lf 138553498501216)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 123709622509769) (lf 3244363)) (node (lf 14161191059) (lf 136901614280857) (lf 6376054863) (lf 13087408144)) (node (lf 120407060603027) (lf 1745097) (lf 63228563054643) (lf 15033720928)) (node (lf 1368103) (lf 50033618231379) (lf 8658067553) (lf 1876163))) (node (node (lf 92919001391241) (lf 3825639475) (lf 1794139) (lf 3408225)) (node (lf 954862087519273109) (lf 103366643826858) (lf 1876069) (lf 102264782405656)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 66528306159669) (lf 1597486)) (node (lf 11879653543) (lf 8929206032956583854226) (lf 3514795) (lf 835662))) (node (node (lf 86321394720907) (lf 31339772796967) (lf 68725987057755) (lf 3375473)) (node (lf 12282159251) (lf 139100906021045) (lf 66527500754985) (lf 10469359644)) (node (lf 1228942) (lf 981896882577490058) (lf 66528306077785) (lf 117659958689846)) (node (lf 837764100167843978) (lf 48934106587159) (lf 3326245) (lf 15369715802))) (node (node (lf 792713258540826760) (lf 3825655849) (lf 123709890928797) (lf 3391869)) (node (lf 119309428007049) (lf 1441222253529661472) (lf 129757540335786) (lf 376867)) (node (lf 811043) (lf 5302181903) (lf 14020102025498824900700) (lf 12483076154)) (node (lf 1360113478899417102) (lf 53332287348821) (lf 3391803) (lf 1876080))))) (node (node (node (node (node (lf 1204359) (lf 16913309820) (lf 1204359) (lf 1204359)) (lf 62125695688749) (lf 66526426882121) (lf 3408193)) (node (lf 96766755176584) (lf 3825639449) (lf 139103053652125) (lf 3441023)) (node (lf 1269787) (lf 680003) (lf 13429788191944442740780) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 7583948877) (lf 139104127525053) (lf 136351925076026))) (node (node (lf 11208302727) (lf 102816619602099) (lf 136903762043033) (lf 3408215)) (node (lf 14161240211) (lf 1531963) (lf 6510288929) (lf 15369109520)) (node (lf 14698111123) (lf 1026937276964864194) (lf 134706483716307) (lf 917539)) (node (lf 56628540203047) (lf 63228026183699) (lf 8657969249) (lf 16241279043))) (node (node (lf 2885804043) (lf 7852236853) (lf 121510733439179) (lf 3162467)) (node (lf 47832446984199) (lf 1548349) (lf 1876195) (lf 119856968712216)) (node (lf 121506572181645) (lf 15638012103) (lf 112434676557187076642734132) (lf 827438)) (node (lf 11879653513) (lf 5973385237) (lf 3424537) (lf 119861129461846))) (node (node (lf 918820095555379338) (lf 1396146124410372118) (lf 68725987057693) (lf 3277173)) (node (lf 14429905047) (lf 139100905906333) (lf 136904835670185) (lf 10469621788)) (node (lf 2214830097) (lf 893005) (lf 13872528070710125199416) (lf 12214648886)) (node (lf 3288702989) (lf 12617996333166656897046) (lf 3359023) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 16912449638) (lf 1335435) (lf 1335435)) (lf 62125695688721) (lf 53332287332377) (lf 3522881)) (node (lf 3422740499) (lf 8120639513) (lf 9298167940976811278492) (lf 83572547584016)) (node (lf 50031738707979) (lf 1728707) (lf 1135037413527748780) (lf 639011)) (node (lf 1417385) (lf 6510206993) (lf 139104060407996) (lf 14362001475))) (node (node (lf 13355835527) (lf 102816619585683) (lf 136904298930377) (lf 3539287)) (node (lf 29139004497941) (lf 1414163272303001642) (lf 1843420) (lf 136349106503696)) (node (lf 120409073868947) (lf 56630687948871) (lf 134156727894194) (lf 16643981347)) (node (lf 88859811120682653817520134) (lf 133605361361107) (lf 3187075) (lf 16912449603))) (node (node (lf 10403029131) (lf 16443154611) (lf 990912328639266970) (lf 3424615)) (node (lf 118207768879251) (lf 8389107771) (lf 1612345848116297798) (lf 10201382936)) (node (lf 990895282651873420) (lf 15638012041) (lf 139104664576213) (lf 16241279022)) (node (lf 15637749897) (lf 16443416787) (lf 3391773) (lf 14362132566))) (node (node (lf 43433863536651) (lf 101167352135846) (lf 123709890977949) (lf 3375481)) (node (lf 48930482233367) (lf 1135011022027194524) (lf 1941675) (lf 10469810204)) (node (lf 53328528744465) (lf 13758980237) (lf 136905574121688) (lf 138550679928886)) (node (lf 12684992683) (lf 118761685926086) (lf 3162419) (lf 15033303136)))) (node (node (node (node (lf 873787397950750854) (lf 136355683172466) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879678120) (lf 123709622509781) (lf 3342661)) (node (lf 10134659219) (lf 101717107875993) (lf 6510338127) (lf 100065222246416)) (node (lf 12550643867) (lf 1679555) (lf 13577380161132188991536) (lf 14630469667)) (node (lf 1876141) (lf 6510157841) (lf 25636634718) (lf 15033172035))) (node (node (lf 13745036271623) (lf 6863008549520194945170) (lf 8265118743802991411352) (lf 3490139)) (node (lf 117108525703317) (lf 103916399648923) (lf 13060754226330580041762) (lf 10939990040)) (node (lf 33537319477275) (lf 98531217785703672605851654) (lf 2007157) (lf 12214255662)) (node (lf 3825541159) (lf 133605361344659) (lf 3350935) (lf 15033172046))) (node (node (lf 11476885643) (lf 12685058197) (lf 1810525) (lf 3244397)) (node (lf 100615582834823) (lf 8389107757) (lf 1908841) (lf 138548666662936)) (node (lf 10335993998) (lf 12175202411205714526218) (lf 9298262528114529304756) (lf 12214362166)) (node (lf 10994520700901422022666) (lf 14832803989) (lf 3227941) (lf 138552827412566))) (node (node (lf 9731956871) (lf 1515577) (lf 121510733389981) (lf 3187075)) (node (lf 119307280507017) (lf 3825606689) (lf 1859755) (lf 133051376877596)) (node (lf 319523) (lf 5302214727) (lf 1121530463204868280) (lf 117660227125306)) (node (lf 15906218125) (lf 118761685827734) (lf 3506487) (lf 835685)))) (node (node (node (lf 4764852231) (lf 32439284441139) (lf 136904298930391) (lf 3408207)) (node (lf 10403111059) (lf 136901614182553) (lf 1843297) (lf 9664315408)) (node (lf 102814874558603) (lf 1876169) (lf 1666395641519816786) (lf 1876003)) (node (lf 30239724216359) (lf 63228026200147) (lf 1056893) (lf 835651))) (node (node (lf 110511187435657) (lf 4094074931) (lf 12765570287955625001034) (lf 3440993)) (node (lf 1237015) (lf 103366643826842) (lf 827491) (lf 10201096216)) (node (lf 86322065875085) (lf 7047028807) (lf 68727597867093) (lf 639022)) (node (lf 12416524455) (lf 1744981) (lf 3547567) (lf 917582))) (node (node (lf 112709673787531) (lf 31339772698647) (lf 53332555816989) (lf 3457393)) (node (lf 14429642899) (lf 103916399599773) (lf 57731273269289) (lf 100066027552796)) (node (lf 10335993998) (lf 1679437) (lf 66528306077753) (lf 119858981978166)) (node (lf 3288703019) (lf 52232775721031) (lf 3162407) (lf 14630568026))) (node (node (lf 79724123619464) (lf 3825655833) (lf 139103322218701) (lf 3416479)) (node (lf 828746454143238280) (lf 1441222253261226016) (lf 1941613) (lf 1335342)) (node (lf 1368227) (lf 6375989263) (lf 14020102025498824900668) (lf 15369453626)) (node (lf 1360113478899384334) (lf 66526426882133) (lf 3506491) (lf 16241279077))))) (node (node (node (node (node (lf 1335431) (lf 917606) (lf 1335431) (lf 1335431)) (lf 3288719401) (lf 48934106505241) (lf 3440961)) (node (lf 1204243) (lf 8120639541) (lf 9298167940976811344076) (lf 3473791)) (node (lf 50029725442067) (lf 811075) (lf 16980484301) (lf 1597475)) (node (lf 1384611) (lf 6510207049) (lf 139104597410012) (lf 138550948364346))) (node (node (lf 13355786375) (lf 133602945179827) (lf 136904298930389) (lf 3424599)) (node (lf 14161436819) (lf 33539064487979) (lf 106390194929471084095537184) (lf 9664512016)) (node (lf 12550627467) (lf 1630279) (lf 134706483585203) (lf 1335408)) (node (lf 56628003266567) (lf 120410953392339) (lf 1056881) (lf 16241942642))) (node (node (lf 2885902347) (lf 12416622771) (lf 121510733439131) (lf 3309923)) (node (lf 10256777027746147745798) (lf 4094124085) (lf 1908965) (lf 123155503644696)) (node (lf 121508719730837) (lf 13490512009) (lf 139104933028083) (lf 1876014)) (node (lf 15637815465) (lf 7852499029) (lf 3490073) (lf 123159664394326))) (node (node (lf 918828892453707914) (lf 101717107957911) (lf 123709890978005) (lf 3309941)) (node (lf 118209782145159) (lf 851282596235411612) (lf 128108407095464) (lf 117658213859356)) (node (lf 53328528777233) (lf 630797) (lf 13872528070710125068344) (lf 12214730806)) (node (lf 7315267629) (lf 12617996333166656798742) (lf 3440943) (lf 15033213024)))) (node (node (node (node (lf 1597579) (lf 16241279088) (lf 1597579) (lf 1597579)) (lf 7583703085) (lf 66526963769417) (lf 3547567)) (node (lf 5570224147) (lf 66524279021593) (lf 9298154428528259072156) (lf 85771570872336)) (node (lf 10404368996933625331722) (lf 1859779) (lf 7584194665) (lf 1335374)) (node (lf 1482921) (lf 7583948817) (lf 1139544861982818492) (lf 14362894422))) (node (node (lf 11208417415) (lf 133603213631667) (lf 123709622395033) (lf 3359067)) (node (lf 46731190542357) (lf 1414163272303001626) (lf 1843416) (lf 138548129792016)) (node (lf 120409073868939) (lf 47834057990151) (lf 134156727763122) (lf 16644333688)) (node (lf 100616656707719) (lf 133605361377491) (lf 3195139) (lf 16913031292))) (node (node (lf 10403045515) (lf 12685090997) (lf 120960977617050) (lf 3457383)) (node (lf 10268893319) (lf 68723570860061) (lf 1612345848116297766) (lf 10201464856)) (node (lf 990895282651824268) (lf 1663051) (lf 139104933028053) (lf 16643981358)) (node (lf 1400875) (lf 14832836821) (lf 3490077) (lf 14362214486))) (node (node (lf 43433863536647) (lf 101167352135830) (lf 139103053766869) (lf 3408249)) (node (lf 48932092911641) (lf 4094107697) (lf 15906660523) (lf 15369207836)) (node (lf 6509830169) (lf 15906611405) (lf 136905574121656) (lf 12482797626)) (node (lf 11611234445) (lf 972895731106496662) (lf 3359031) (lf 133055940280416)))) (node (node (node (node (lf 1105927) (lf 138554706460786) (lf 1105927) (lf 1105927)) (lf 11879678096) (lf 136903762043093) (lf 3211591)) (node (lf 10403094675) (lf 136901614297257) (lf 6376087639) (lf 102264245534736)) (node (lf 14698127515) (lf 1745091) (lf 1990771) (lf 14631067738)) (node (lf 1876149) (lf 7584096273) (lf 8658067577) (lf 15033983072))) (node (node (lf 40133852274697) (lf 8929043885775664726162) (lf 9150562459341049888920) (lf 3318163)) (node (lf 954862087250813074) (lf 103916399583387) (lf 13060808269526108487714) (lf 10200924184)) (node (lf 51129505521691) (lf 118210990497927) (lf 68727597867123) (lf 12482723886)) (node (lf 3825606697) (lf 8043744303020015894674) (lf 3449251) (lf 827470))) (node (node (lf 13624369291) (lf 16443220149) (lf 53332555817045) (lf 3342701)) (node (lf 118207768879239) (lf 8389107741) (lf 66528037642343) (lf 10469269532)) (node (lf 1261718) (lf 14698520779) (lf 9298276040562678857908) (lf 13087719478)) (node (lf 12550774955) (lf 16443416725) (lf 3260709) (lf 123159932829786))) (node (node (lf 79174434898054) (lf 3825655861) (lf 139103053766813) (lf 3219847)) (node (lf 119309428007063) (lf 1441222253529727024) (lf 1663147) (lf 136349911810076)) (node (lf 352291) (lf 5302214671) (lf 2072701) (lf 119859250413626)) (node (lf 8707709976289488486540) (lf 118211594469526) (lf 3522871) (lf 1876070)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 123709622509721) (lf 3457359)) (node (lf 12013723795) (lf 833265998702641304) (lf 6510321753) (lf 117657408552976)) (node (lf 120407060603019) (lf 1745101) (lf 1666395641519816754) (lf 1876131)) (node (lf 56628003282983) (lf 63228026216531) (lf 8658034801) (lf 1597542))) (node (node (lf 900812294115631238) (lf 4094107701) (lf 12765570287955625000986) (lf 3490145)) (node (lf 47830433718279) (lf 103366643761306) (lf 860261) (lf 13087473688)) (node (lf 121506572230805) (lf 729161) (lf 68727597867061) (lf 14362001454)) (node (lf 11342766217) (lf 5973385299) (lf 3383707) (lf 16241279054))) (node (node (lf 112710479093899) (lf 1396146674501828646) (lf 68725718605853) (lf 3482023)) (node (lf 118209782145171) (lf 139100906021037) (lf 66528037642313) (lf 102265050841116)) (node (lf 18143888220177) (lf 630859) (lf 66528305946681) (lf 123157516910646)) (node (lf 4094009387) (lf 48934106488855) (lf 3309863) (lf 14630649946))) (node (node (lf 792713258540826760) (lf 8120639543) (lf 123709890863261) (lf 3359103)) (node (lf 972861642219094152) (lf 1597507) (lf 68727060930637) (lf 12214255651)) (node (lf 1400995) (lf 52232104501263) (lf 14020102025498824769596) (lf 12483084346)) (node (lf 1360112928808026126) (lf 48934106603545) (lf 3522875) (lf 16242221170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x836351820d0e85 0x1a4a40dc4c10a09 0x1f0240ec2130416 0x207e40887f10716) (w 0x208618083070999 0x208e0ba817b099d 0x179a325c6810c95 0x135c3f845e78ce6)) (q (w 0x1a0430148258fd6 0x1fb420986ce904f 0x16f430648299022 0x20ae33986708c1b) (w 0x108c192482d8c0e 0x20c634085e4905f 0x20ce33886730c79 0x165241ac4d70ac5))) (q (q (w 0x19b22dfc5bf0cfe 0x1a0433f48378d02 0x20ee2ca86391073 0x17e241ec64b0cd9) (w 0xe5c35345f98d02 0x18dc2ec483f900e 0xc44420c1850c26 0x21162dc864e9087)) (q (w 0x19b2423c1bd04dd 0x21262ca88399072 0x209c2f2484b906a 0x20de41b85ee8bcb) (w 0x1952426c27504dd 0x141628285d50cd6 0xbf2427c1a503f1 0x117437948518416)))) (q (q (q (w 0x1a242ca48538fbe 0x215e16586f290ab 0x5206bc0d707e9 0x17b242cc1810466) (w 0x61411185d10cea 0x17b6072815c8447 0xbda42dc27f04bd 0x94c2ab485d859a)) (q (w 0x2186123823490bf 0x12b2431c5f90c05 0x10942b9486588d6 0x21a621784ae90cf) (w 0x56a435c431095d 0x34c0ab486d81a6 0x344069875a90df 0x1c4c00a487182ae))) (q (q (w 0x108c07f48738f1e 0x190431f487581a6 0x187a43bc60b0c7f 0x1904310461f8cbe) (w 0x21e62db85f08c43 0x21ee33d867d0c09 0x18e4317c6810c5d 0x17ee33e85fa90fb)) (q (w 0x5243fc59d0fe5 0x5238bc7930e2e 0x52440c7330f5e 0x5238dc71b0f2e) (w 0x44c382c7710e0a 0x1a142ca48838222 0xc9423e84ac910b 0x221e257842f0852))))) (q (q (q (q (w 0x222623e84790649 0x1f12417c419105d 0x17a2445c4990936 0x18240fe888d8b72) (w 0x132c1738588911f 0x22460ca81970992 0x224e24a849b0f8d 0x1c7e192871f0029)) (q (w 0x225609281290029 0x159a2f7c6810bdd 0x17bc3014897905a 0x17d244dc2631133) (w 0x132c2c345bb8b76 0x19cc31345f58992 0x188e3408622913b 0x5244fc5bd0c59))) (q (q (w 0x1a1a380c7570e02 0x16542f488a18cbe 0x17aa451c1fd0bd3 0x9fc3e945eb8b7a) (w 0x11cc19248a58eb6 0x22a633e867a914f 0x22ae3af827f0fe1 0x662456c1270029)) (q (w 0xc42457c7cb0e26 0x132c2c448b18c22 0x1ccc0cc48b38992 0x16d42ed4733900a) (w 0x90442045b5830a 0x3240ab45db8622 0x15c245ac1231083 0x1e3c45648b78a8e)))) (q (q (q (w 0x132c29647138e26 0xb0a45cc4c5115b 0x22ee093815900a2 0x57245ec87705f5) (w 0xec41f848bf8256 0x5f40c082729183 0x49c09187169187 0xc341fb48c58256)) (q (w 0x48c00a48c78612 0x28c00a48c9824e 0x56c0ab826f009e 0x14140c248cb81ca) (w 0x23362a3852c8a0b 0x55a467c88f05f5 0x19f431848d1824a 0x235632684d091a7))) (q (q (w 0x235246bc8890959 0x168c3f845b78b6e 0x227c1f348d58b52 0x179c2f8489f8bee) (w 0x17c61b484ac8bcf 0x236616682cb0df1 0x165417d88270cfd 0x1bc246dc2d7104f)) (q (w 0x1e0a46ec77f0596 0x134246fc6f50596 0x1cec00a48e189ae 0x230c00a48e38dfa) (w 0x4fc05c48c3918e 0x52472c09707aa 0x2e2387c78b0e1e 0x132c295424b8496)))))) (q (q (q (q (q (w 0x5f40d848e7898a 0x1a2632086888363 0x23a626384cb0add 0x23ae065822d04dd) (w 0x1d3a32ec5b90cb9 0xbf2476c73f0802 0x19cc33148ef8412 0x6340c982a08cc7)) (q (w 0x23ce1cb86a091e3 0x21ee2bf887b05f1 0x23d63ae81a50fb9 0x15a247bc11102ad) (w 0x93c15e48f98cda 0x4ac0ac48fb848e 0x218e43182ae91fb 0x23fe3da84990fad))) (q (q (w 0x1744480c6750b55 0x159a481c1850002 0x19f433049058826 0x7ec2f282fa8cc3) (w 0x66c10d826a920f 0x16b42d580009213 0x16b608b81588b57 0x1c6a485c5370a41)) (q (w 0x20dc2b4490d824a 0x9fc369483784c6 0x12543df490f84fa 0x12543ac49118fde) (w 0x4ac22749138ebe 0x124424a87b2922b 0x16f42ff48ff91fe 0x17fe29b857e8b7b)))) (q (q (q (w 0x572482c2831209 0x6942694917817a 0x60c26284b89233 0x16e62dc85f28973) (w 0x86c11082c30ef1 0x246e27e857c8be7 0x24763da84930f61 0x23e248fc3970f79)) (q (w 0x135c2b448f989ae 0x14d4162858a9243 0x249613f87aa9247 0x229a493c3970d3d) (w 0x229e225846f88de 0x247244ac89508a5 0x2840ab48939126 0x24a644c8260923b))) (q (q (w 0x113a495c447057d 0x16e4327492d825a 0x24be11082ae8b73 0x24c638d84950e1d) (w 0x97a499c5bd0559 0xc342294935834a 0x14d42b349378616 0x24ee06086c69273)) (q (w 0x24f63a582090d51 0x207449e493f8416 0x24862c98920927b 0x12a24a0c0db02ad) (w 0xc944a1c3c90796 0x251e1d78452928b 0x55a4a4c6730c99 0x211c0d8494b81ca))))) (q (q (q (q (w 0x253623484a8908f 0xfda4a7c4690649 0xc924a8c02f0066 0xcc1fa4953879e) (w 0x255e1a183f092ab 0xc924acc12502b9 0xc924adc4150836 0x94c2aa495d885a)) (q (w 0x253a4afc56d0ae6 0x19f4312496188ce 0x2596052815692c7 0x9cc4b3c0a302ad) (w 0x25ae204856692d3 0x63410b496d8a6e 0x256c25742178432 0x13442dc82628433))) (q (q (w 0x15c40e584e68b73 0x6f40d8496f8ada 0x25ce423827292e3 0x36c0ab89758146) (w 0x1afc35a801492ef 0x25e620e84ae8d6b 0x25ee3dc84990fb5 0xc4400089010c21)) (q (w 0x2ac01b80350c23 0x57c07880f3015e 0x87410f8902806b 0x1f0424c87e2806f) (w 0x3c60c380148157 0x3ce38b84990e1d 0x57e2b684cb12bd 0x1d620c3c07302b1)))) (q (q (q (w 0x1b12480c75d0932 0x14b24afc6c10932 0x8bc139497d8966 0x1ecc24b87b092ff) (w 0x126c3dc488b9116 0x126c43949818f96 0x8bc16149838e1e 0x261e21684ae930b)) (q (w 0x1e2a4c4c3d10b0d 0x11a4192878f0936 0x1a724c5c4ad08ce 0x1cfa4c6c69f0936) (w 0x1ef24c7c73d0936 0x1d024c8c7cf0936 0x1d0a4c9c73f092e 0x129a4cac73d092a))) (q (q (w 0xc7c24648bd917a 0xebc1f8448b8916 0x265e1ab8450891b 0x20bc06b499988e6) (w 0x13c01588e281af 0x238e0ab815b0146 0x15b2431c86305f5 0x15c2272c4e50842)) (q (w 0xfda0e5c56d0396 0x226417e495792ae 0xdc403f489984c2 0x114c1b4844e80ff) (w 0x267611785329337 0x168c3f6841d1021 0x20e42b3499f8b52 0x268629b88398b2a))))))) (q (q (q (q (q (q (w 0x1a0a4d1c83b094d 0x165421e89a591a6 0x269e248859b08b6 0x26a61a883530c21) (w 0x26ae2ce82d705f1 0x225e2d1889705f1 0x16524d6c12b0579 0x13e416149af8b4e)) (q (w 0xe841cd861089f3 0x10bc21483249363 0x2576213895c9367 0x21404080210081) (w 0x10fc43e84a6936b 0x26de117852c90fb 0x14ba4dcc38b0e85 0x1cc0a949bb8436))) (q (q (w 0x9842dd862a937b 0x26ee29a89ba8b77 0x1d2a4dfc59f0e95 0x7644c249c18716) (w 0x18541c383109387 0x271e22a89a2938b 0x18aa0ddc1bb0361 0x1652344c5950d12)) (q (w 0x11944d149c98d06 0x19ec33e89c89397 0x9c24e7c57b139b 0x268a14ac1af052a) (w 0x185418849d188b6 0x3ac08086b68c2b 0x159c25383e704ea 0x19f4337863b0c4a)))) (q (q (q (w 0x1d4422d857b0cf6 0x14d41e8854d07ae 0x19ec4b183e687af 0x116c1eb857b017a) (w 0xf5e29a854d0ea2 0x193a2b3c4a90e85 0x189626685951142 0x15a2337c74b09ae)) (q (w 0x1d2c26b84cd107a 0x13a4295467b8e92 0xfb4450c3d1107b 0x274e2a4883c92c7) (w 0x20f2315c6410c55 0x13f424c832d07ae 0x27560ec885887af 0x1d3c39f88ed07ad))) (q (q (w 0x27661e984a893af 0x1d0c41e89db87a2 0xce44b189d313ae 0x1d243a0873d0e76) (w 0xfe44ec883c92c7 0x275e2de868a93a7 0x1cec37e889512c5 0x18344d5489589d6)) (q (w 0x1cf24ecc64312c7 0x183c2fb49dd8716 0x1654130868b0bef 0xfb401883f08c1f) (w 0x1cf2450c8a113bf 0xf5e2a4874f07ae 0x1d241eb89db0e85 0x276e0b789a287af))))) (q (q (q (q (w 0x228439f83d71079 0x25ba1ebc741112a 0x228447685490e8e 0x1d0a44ac3f9112a) (w 0xf5e1eb889513a6 0x20f244ac2cf055d 0x13ac1eb844b07a6 0x20f61fc84a887af)) (q (w 0x25bc2d2895d0e85 0x152439d87470e96 0xc7c1eb89bf0e9e 0x277c19c83ec87af) (w 0x23b64ee874a9143 0x12a24dfc41d12dd 0x12b43a149d3883a 0xc944f0c36f11da))) (q (q (w 0xf5e1eb87470e76 0x9bc4f1c02f0361 0x63c4f149e584da 0x1d0a4f1c26d04de) (w 0x279e3a589dd93ba 0x25124f4c0751191 0x279c4f087470e76 0x14d44b743d787ae)) (q (w 0x278626b84cc928b 0x161a4f5c0a104dd 0x107445049ed8a8e 0x27be39d88ed0e86) (w 0x27b24f8c56b04dd 0x16943a887431112 0x27ce39d87470b32 0x12b24fac3f9095d)))) (q (q (q (w 0x27a40ad49f788aa 0x8c46449e982ae 0x8e4f4815900fa 0x216416184f50a65) (w 0x8c014815100e6 0x12b4349837113d2 0x8e39d86fd071e 0x23261ab84690895)) (q (w 0x70427349e98e82 0x4244d4844093f3 0x1b6c1d0839b017e 0x11fc1f183e70d6e) (w 0x12b439b83f90862 0x1ce41c48023095e 0x19f431887450df6 0x1a1433986270d06))) (q (q (w 0x189e29a857e8047 0x1d242ca832d0045 0x27dc1eb874b13e6 0x1d0c39e898f064a) (w 0x1cfc3a3873b11da 0x23b43a189e913de 0x8e3a3873b064a 0x133239bc9b90e95)) (q (w 0x184c18849b98966 0x27ee1ab844a93df 0x133429a84b30a55 0x19cc336864d106a) (w 0x167c33f86850d02 0x9342ab49fd89ae 0x9c24ffc52b0a66 0x1cd446580e512a2)))))) (q (q (q (q (q (w 0x1bf433d82750506 0x1d2c3a7859f0e76 0x1d1c2bb89ff0966 0x19cc34289ae9197) (w 0xa0c2b486718ce2 0xc9c1fb80e50e6a 0x135c2cf84991196 0x27a43a4874b0e9e)) (q (w 0x22841fc841f0d6e 0x1cec19289e70e7a 0x1652465c0230e8e 0xcb431246878d0e) (w 0x135c2cf84970e7a 0x12cc3a4874b0e9e 0x1d1c011857713fe 0x2772312c8cb0e7e))) (q (q (w 0x1d041ab844b08d2 0x1d1c39d83250c4a 0x19c42b146258e96 0x1cf4450849907f2) (w 0x279c44485870a6a 0x167c3a3873b07ae 0x1d2c011874f09ae 0x19c631287510e92)) (q (w 0x26ba453c357114d 0xcb441e874f13fa 0x23b43a188890e7a 0x1d04338873f1326) (w 0x1d243128751114e 0x8c3a3873b064a 0x190431a40238e96 0x279c4ae896e8c4b)))) (q (q (q (w 0x152418f873b0e8e 0x4bc22945498046 0x19c64eb85948c6b 0x1d22453c84b0e95) (w 0x229c3a4466f8cde 0xf444768566914f 0x279a2b3c02307a6 0x9c2465c023082a)) (q (w 0x1cd41f380bd11c6 0x1adc32f82830c52 0x133413a84290c9e 0x270426b867b0e86) (w 0x1d2439e874b065a 0xfe429584b30a5e 0x1d3c01188cb0e7e 0x1d0a2b3c5670a92))) (q (q (w 0x19ee3a5838b095e 0x22822b3c5670e7a 0x26544c788cb882a 0x159e01185670e76) (w 0xaba471c9d9094d 0x27843a546718ce2 0x11e42c348ed8e92 0x1d443a1854d8a9a)) (q (w 0x1d3c2b385970b42 0x8e1eb80230a92 0x15262ca89a5087d 0xf3c25745678212) (w 0x22242c34951895a 0x250e4a180229327 0x25961db80a112c9 0x4140ab49958e76))))) (q (q (q (q (w 0x19f4318843f134b 0x12bc1f585950d06 0x1cf424c84550732 0xc942348741132a) (w 0x264c3a885991286 0x1d1c39d83d70a4a 0x56a318c0230e96 0xfac341c157009e)) (q (w 0xa0c2ef81aa935f 0x15a42678637051e 0xc44336864d0c26 0x1a1429e86810ce6) (w 0x1654453832b0cfe 0xfe420f86b70cde 0x1ce400a80170956 0x135c3a286fd0df6))) (q (q (w 0x18c4192835d0e92 0x26541d9873d0932 0x1d442cc89430e82 0x1cec1eb85251326) (w 0x8c259874b0e8e 0x6ac4d784a88357 0x18c44a18023132a 0x18a441e83e28357)) (q (w 0xcb4476864f0cbe 0x6ac1d7873f131e 0x1cf43a483990c62 0xf8a0d5c0230966) (w 0x263c196828f8d12 0x25bc4df83f90e7e 0x1d442cc81ab0e9e 0x1cec3a385251326)))) (q (q (q (w 0x1d24011839907ae 0x25920d5c74b0e7a 0xc46011873b1286 0x6ac1eb85f109f5) (w 0x8c18883a9064a 0x4c22efc7470e76 0xfac34181570572 0xc9423f83b3095e)) (q (w 0x17c63a3873b0752 0xfe420e88a70e9d 0x17c42968535095e 0x1cf43a084990356) (w 0x6ae2ef80230622 0x12b2188c27d05f9 0xfe414741ab8356 0x263c192832d129a))) (q (q (w 0x6ac1d783ad0e7e 0x8c1cc873b0e8e 0x1d3a011c73d0e92 0x1d2c01189f30b3e) (w 0xc3c25c402387ae 0x26604c824a8357 0xeda11cc1810471 0x132c2a9424b861a)) (q (w 0xeb62658554851f 0xeea11bc181046d 0x5fc0ed43b7861a 0xd6e185835a83b7) (w 0xce21dcc30d0771 0x60411a43398612 0xeee265885e846b 0x139a1ebc4cb0aad)))))))) (q (q (q (q (q (q (q (w 0x132428644b9898e 0x14360c0886089cf 0x20d22a9c5a7133d 0x130c2a145558b3e) (w 0xd5618183548a87 0x138a0eac17703a9 0x130c2a244e3897e 0x150626185408a8b)) (q (w 0x6b2281c4c10a05 0xc0419a41ad82ea 0xcce1808332866b 0x12da25ac17b0969) (w 0x168448244b782f6 0x35606a82948aaf 0x26a2111c1790445 0x16a445e42958606))) (q (q (w 0x17c624889d08bbf 0x21f2309c3051361 0x167446d46298922 0x16c62d880008c63) (w 0x22d9c5b30001 0x17440c240018b5e 0x17462e981848b5f 0x6122e9c5d50309)) (q (w 0x17640c245d58bae 0x16563458594830b 0x17122e6c67d0b99 0x19042e345c58ce6) (w 0x173e32085ce8b8f 0x170a2ebc6750c89 0x19d42e445c38cea 0x176633a85dc8b93)))) (q (q (q (w 0x22eec6750bc1 0x19dc2e840018cee 0x174e33585d28ba3 0x16c22eac6590ba9) (w 0x18dc4f745b18c6e 0x16ce30085b28bc3 0x520bec17d0029 0x60c00a418b8316)) (q (w 0x5ce0b980148307 0x520bfc17f0029 0x62400a41818302 0x180638480148313) (w 0x5231bc7230029 0x1c9c00a46418e56 0x193636c80148c8b 0x52327c72f0029))) (q (q (w 0x1c0cc40158d22 0x360068198800f 0x662008c0110331 0xc1c25a41998e16) (w 0x12de18384b6896b 0x12da25ac4bd0969 0xc3c0c144b7897a 0x5ce38381728307)) (q (w 0x662300c2ff0c01 0x1e7c31b41998f36 0x19063d386408c6f 0x1932322c7a30c89) (w 0x1eac327464d8dc6 0x5634d80148c9f 0x17c232cc59d10b9 0x42444a45f18b36))))) (q (q (q (q (w 0x9601281b08cbf 0x9ca335c02d0671 0x1c0c0466f8056 0x11fc2564673801a) (w 0x19de16582f88ceb 0x210a33ec33f1085 0x3a233fc4d909b6 0x3a60ac81570052)) (q (w 0x9bc13680e10375 0x1405089728377 0x1a162df86028d03 0x14ca345c4690959) (w 0x562348c52d079a 0x16d236cc069020a 0xca430842d585aa 0x36c0c146fd865e))) (q (q (w 0x284125470781c2 0x1c2e053824a8e13 0x53404a8255016d 0xbf204ac1570292) (w 0x20b42b447238d0a 0xe64297472785fa 0x88a397c21b0e57 0xe3c39e48358516)) (q (w 0x217e002813090bb 0x9ba430c21b12f9 0x213243ec23101b6 0x22a42bf484d8436) (w 0xe961d28294912b 0xbe245ec60d05f1 0x22544e448db8d0a 0x197c28c843e912b)))) (q (q (q (w 0x3041f2465f8afe 0xca6194829491db 0x56a328c5e10ca1 0xb2c46d490580ea) (w 0x229e29b88a69287 0x56a4a6c0e102b5 0x13fc4214965817a 0x2f40ab497d8a02)) (q (w 0x197a4cfc105132b 0x1a0232fc45f0212 0x95c1474681814e 0x177a12bc5870b1a) (w 0x34c1f8428f82d2 0x120c24283249353 0x4140348154935f 0x26fe1cc89a89363))) (q (q (w 0x19ae1fa866b02b5 0xbe24c4c3cf1311 0x195428149d182de 0x275e06983f48a07) (w 0x158c2b482430a85 0x276619383f48487 0xbe443bc877094d 0x279e095815693bb)) (q (w 0x278a4f4c35908a1 0xa3a4f7c3d70776 0x92411b428f8596 0x27f616189f3857e) (w 0xafa500c3370649 0xbf2501c1d9023a 0x28c1374a058c06 0x8441458658940f)))))) (q (q (q (q (q (w 0x282e16688269413 0x229a506c32d07c5 0x1d343a884af07f2 0x229e3a789c10e86) (w 0xa342b484d70e91 0x1d3c1fc842f0d6e 0x8c3a588851056 0x1d2e25789c10e86)) (q (w 0x229e45389c10e86 0x25f4145821105ed 0x16042bf853f0a7a 0x284620d84ae941f) (w 0x86c509c3990a41 0x285e1978294942b 0x2f41f283e907fa 0x10f4082810702ae))) (q (q (w 0x272444e88d3087e 0x1bec3a2839f110a 0x1cfa083c33b0e9e 0x1b6c3a081071422) (w 0x1154444848108d6 0x229c3a3873b095a 0x1d2c3a689c10e86 0x9b2083c9c10e86)) (q (w 0x11c419246db845e 0xcdc1fa447188ea 0x9c4123823888eb 0xfe42b846fb84e6) (w 0x108420b83248e8b 0x10cc21583248e97 0x270616682f8914f 0xbea50cc11b089d)))) (q (q (q (w 0xa4c2b74a1b859a 0xb7c2c64a1d8aa2 0xadc27d4a1f8a12 0xd5c4cc85070b1a) (w 0xafc05182369443 0x6ac5104a238576 0x2214331851c9443 0x289e345895c944b)) (q (w 0x19ec3a0873b0e8e 0x9ca3a0c737020e 0xe741d24a29845a 0x1a241cf8a0c873b) (w 0x107439f8749074b 0x1d0433d83f90e6e 0x14b233dc1070e9a 0x7cc2c5474193e2))) (q (q (w 0x27c627e85888e93 0xdae1b7836b0895 0x1d2a506c47313d9 0x22821b5c3af06d6) (w 0x8bc15e4a2b868a 0x152c115852e945b 0x1d2c1b58a0c8a97 0x1624170848886d7)) (q (w 0x14b2506c54713da 0x8a385c52b0e16 0x41c33d8737130e 0x12dc2eb85ae820f) (w 0x197e167865e8cf7 0x23da0e3c1c70971 0x153c4b7473781ba 0x100c47648f78636))))) (q (q (q (q (w 0x261e10885b491db 0x11422bac5350ae9 0x7c19a447188e2 0x95a19ac3e507c6) (w 0x129a12bc3250a0e 0xc6c24448339066 0x83e1078986945f 0x68626d81a1099d)) (q (w 0x1502111c23b0445 0x9141e185e10cce 0xecc06f83f089b7 0x160426d857a930f) (w 0x28c61d983f089b7 0xb0a02bc05702b1 0x41c39e42338466 0x1cf64248568820f))) (q (q (w 0x2862333c5e10ccd 0xf241db4849876a 0x28ce33685629433 0x275a51ac39f07c9) (w 0x4440aa49d7905e 0x28e61cf83e2946f 0x235a47cc5bf11f1 0x222412b4a3b885a)) (q (w 0x28f62d4874284af 0x1d463a8859d020d 0x1cec51dca3b095d 0x1d3a39dca3d0e8e) (w 0x41c39d81070b46 0x16f415841078ea2 0x1d3e1e883ac8e77 0x9b413880db0471)))) (q (q (q (w 0x28f6068815a8ea3 0x28fe29f853d12f9 0x1592520c109087d 0x2840be4a439156) (w 0x38c0ae4a45805e 0x29261c68758948f 0x17762d785dd03a9 0x10fa525c38b0eb1)) (q (w 0xf142ed49bf937e 0x4e40db81e506ce 0x444380413b8276 0xd9e20f83f483cb) (w 0xf163b3838b0ebd 0x1daa2edc46511c5 0x1a1432c48e3851a 0x293e16b876c949b))) (q (q (w 0x1d9a528c2cf0b01 0x13844be4a4b9496 0x44c0f24a5389be 0x104c14689dc83cb) (w 0xa1c16982f893bb 0x80c10385ae94ab 0x11fc23d832494af 0x80c103818494b3)) (q (w 0x2976095845294b7 0x1d8c008800d0e01 0x11f452786dc94bf 0x1c52f4a4f88fe) (w 0xf441e4852a94bf 0x298e1e4824a94c3 0x253a532c4ad0ebd 0x4540ac494f879e))))))) (q (q (q (q (q (q (w 0x1c261e4870894cf 0x29a609381230e01 0x297a121c6670485 0x135c39346678ec6) (w 0xd344da47278416 0xfd24dac085039a 0x1b1a52fc15b005a 0x29ae13e88ab084a)) (q (w 0xfd230dc5d30c35 0x602522c3ed148a 0x7ea536c09f0052 0x3744684a6f8bd6) (w 0x29ce06e815694e3 0x22624acc0dd12b1 0x226c17e489984fa 0x29d650c83f49137))) (q (q (w 0x60253bc0e30e35 0x93411a4a79813e 0x24c253dc5330a56 0x56c0ac80e30252) (w 0x256644988ff12b2 0xfc453ec3430671 0xe3c3514a7f87ee 0x2a0e1d785329503)) (q (w 0xebc295824d0a65 0x2a160ef8902849b 0xebc12682350a65 0x22662c98898849b) (w 0x23fc09481251261 0x226e13e889a950f 0x2a2607180dd0e2d 0xbea545c16f0d89)))) (q (q (q (w 0x1d7a546c2cb02ca 0x4a44864a6b94d6 0x8841398912921b 0x180c2fc82af0436) (w 0xebc5468a8f9222 0xb2c35183f70412 0x1bac03a802b005a 0x45c54381510ef2)) (q (w 0x1d0c2c981050256 0x17cc44c4a919126 0x251c104816b1222 0x1cc02980510d46) (w 0x37448986c71262 0x2f407280e301a6 0x224c4ac8a9102ae 0x139a2f9c74311fe))) (q (q (w 0xb0c3b9474386de 0x2264488821b0442 0x1440b7893d128e 0x244c360807300a6) (w 0xa407280d30e1e 0x1ec45388157017a 0x23fc2f98493092a 0xbec1d78a8e9127)) (q (w 0x5a4165893d07ee 0x1b9403a802b005a 0x45c0a88a870ee6 0x1ec444981050256) (w 0x125424988ff0b26 0x37435a41518be6 0x4a40ac44938d86 0x5460a88958892b))))) (q (q (q (q (w 0x63c0de823904dd 0x12222f9c6fb0362 0x224e2c5858906de 0x200a44cc2210a41) (w 0x198429048ff91d2 0x244e2f581f89223 0xc42498c22104bd 0x17940fc43118416)) (q (w 0xc1c25e89028bcb 0xd241a283f49207 0x180c2f7825e928f 0x2a1e03581fc92b3) (w 0xfdc1f8802d14f9 0x11441b784fa94fb 0xac37d4a8f86ae 0xfe44ec4a918be6))) (q (q (w 0x38406d887293b3 0xee41e584509527 0x38453c4a958c6a 0xee254bc27104da) (w 0x6943f54a998796 0x2a7625781509537 0x56a54fc6751365 0x55a550c1fd00d2)) (q (w 0x259c1374097812e 0x12b40a8496781b6 0x2a9608981589547 0x102417e882d1241) (w 0x26da416c593051a 0xacc11a4aa78a8e 0x16241b4824909f6 0x13ea124c5070b0e)))) (q (q (q (w 0x161c2c484450566 0x11162c2892a8567 0x11142c582b508a1 0x143415984eb09da) (w 0x1d2c1a4870b0ade 0x29c124830d064a 0x29842a3852d0a56 0x283420f829e888b)) (q (w 0x23fc11a82b30e16 0x11140cb81910992 0x29c124855914c2 0x9262a3852d0a56) (w 0x19cc28482df0b11 0x15b42868247098e 0x29c12485710396 0x151c296852b061a))) (q (q (w 0x1dcc1c786968493 0x1f0c2f887b28567 0xe2c34e44458f6a 0x2a043da44eb872e) (w 0x17a62f481fe89db 0x33c22884690869 0xd2419280e30e12 0x29840ab84c7061a)) (q (w 0xae44ea84f70a56 0x12e40c78235061a 0x14b429580a70692 0x1f7c2f887ec9257) (w 0x5241764aa99026 0x228e0d288a29557 0x20743f98599104d 0x2ab62228aa90716)))))) (q (q (q (q (q (w 0x2abe1b783731555 0x1d7a556c0751559 0xdb45554a9b9536 0x2dc55784fb06d2) (w 0x2a3c15f870b084a 0x63c11a818d0492 0xc9429680a70972 0x14ac1868a610692)) (q (w 0x272c379436d898e 0x4ac3854a8f9026 0x29c0c782351557 0x12e4495836d0a5a) (w 0x2abe1a4852b14c2 0x1fcc558c2d70dd5 0x2aa45568ab38716 0x49c08a8181088a))) (q (q (w 0x10741d783eb02b6 0xdb41fc8249155e 0x14b4053818f046a 0xc341a4892b0972) (w 0x13ac27644458a56 0x1aa40b887ec89d7 0x13c0c0807509d6 0x1c2c20e83eb02b6)) (q (w 0x14ac0538a61061a 0xdb4222812b0a5a 0x14b4053818f046a 0x14ac1a4892b0972) (w 0x54420e8aaa888b 0x8d4495836d088a 0x29c1a484b9031e 0xdb6530852d0a56)))) (q (q (q (w 0x4ac4a7899712b9 0x10b420e870b1302 0x2984295830d02a2 0xd5c2348450888b) (w 0x30444f826489d7 0x1b2c3e581a5065a 0x13b63b187f70f72 0x13b44ae812b09d5)) (q (w 0x86c21684310046 0x143422283f9061a 0x14b4053836d0ade 0x13ea276c52b075e) (w 0xa74339850b03ae 0xc641908357086a 0xe2c3dc429d848e 0xc943fd83578fd2))) (q (q (w 0xc34053850d053a 0x142e1c587c6853b 0x16ec476489f8f9e 0x1d9436685bb8182) (w 0x1b02476c7cd0fd6 0x1d643d887b50b76 0x24ae49a81068b77 0xf8c31685f7078a)) (q (w 0x16ec44f83f9065a 0x13b414e843311da 0x29841cc821b075e 0x15bc286844504ea) (w 0x14b429580a706da 0x10ce08a8156853b 0xe2c409859b1109 0x1fcc2cc888489db))))) (q (q (q (q (w 0x169444245bb8fda 0x21e42dd84ed0f7a 0xf143ac44ed9256 0x18b61c588068b77) (w 0x13b444fc7bb0fd6 0xa74385841d0b76 0x15bc13a850d088a 0x29c10d824906da)) (q (w 0xa76530852d0a56 0xa7a1b6c5a71025 0x91c4b7894701a6 0x131c29681cb0ae2) (w 0xe02222c29d0ada 0x13b63de8807065a 0xb7404c80cf01fd 0xd6415f8181053e))) (q (q (w 0x91c33981d70892 0x29c286830d098e 0x24ae09582be91db 0x1c2c47684fb03e6) (w 0x25bc18d834d088a 0x91c263867303ae 0x15c40e5856d0a1a 0x14ac053830d053a)) (q (w 0x24cc2ca429d8a5a 0x1c3204445859a 0x1df2286c7ff001a 0xb0a476c011116a) (w 0x49442049338256 0x1ee41c587fa926b 0x29861cf8628932f 0xeda554c38b0ee5)))) (q (q (q (w 0x12da555c4470796 0x1a441dd4aad8bae 0xac0ad43bb8a5a 0x324091815c955f) (w 0x2ade0688156956b 0xaea55cc0a31281 0x20ac49c4abb849e 0x2af61e5824a9273)) (q (w 0x1ef23a4c7490b0d 0xe3c4084abf871a 0x91c55d4ac18f82 0xe361c6891e9577) (w 0x247e22d845d0df1 0x1de409381230e35 0x1e041cb86969587 0x2b1655782728d2f))) (q (q (w 0x1b92563c0e502b5 0xe2c3ef4ac98716 0x106c46b4acb8f66 0x19d410c48d7895e) (w 0x29ce0918a72959b 0x230a567c38b0d51 0x49c0ab4ad181ca 0x1cc03a88c295a7)) (q (w 0xe2c3604ad581ca 0x1ba423287e495af 0x14dc355491f923e 0x14415f4ad98d5e) (w 0xaf256dc12702b2 0x1622536c15914da 0x2b6c5364add8a8e 0x1a4e42e869294db))))))))) (q (q (q (q (q (q (q (q (w 0xd4e1a983510c25 0xaea309c38f0d81 0x29e40ab485d85b6 0x1cae29a872a95bf) (w 0x2a063da8a810fd9 0xe361c68acf0d39 0xe3c3dc4acf9502 0x123a570c6a50ff6)) (q (w 0x12b4571c3190636 0x20f622a883c95cb 0x27e24acc95905ed 0x2b9e2b785710692) (w 0xf4418d89f90ae5 0x19f21d6cae7075a 0x78c0db823f06c6 0x166428a857d0af6))) (q (q (w 0x78e26b8514836f 0xf407f43d18416 0x154416d85888af7 0x276e2d489da8cfb) (w 0xbaa090c121089d 0x21fa174c2e90326 0x9f439142eb8b52 0x1aea43fc16f0b52)) (q (w 0x1ae24fcc7850812 0x193a574c76b0812 0x2a5a575c6b50812 0x10243634a9782fa) (w 0x100c3f84aed8802 0x1b0a576caed0da6 0x25a2577c7c70826 0x2bbc3e9496981b6)))) (q (q (q (w 0x100c3d84aed95da 0x230c4394aef8d82 0x28ae51583ec95e3 0xd52579c38b0d9d) (w 0x26cc25743558c36 0x2bd60918af08c37 0x2bde07285ed024e 0x2be61fc857315d9)) (q (w 0x186a57dc46d0959 0x106c4a74afd88fe 0x126c480875b15ff 0x2c060a887630eae) (w 0x2c0e06480cf0e01 0x2c1618c831f0869 0x1c22583c3d91115 0x29455543eb87d6))) (q (q (w 0x2a4e0728a928e13 0x286a555c0d11605 0x443394a1b8b3a 0x17fe2cb85fe8ce7) (w 0x241251ac4971469 0x165c52a4b03819e 0x240e0bd890294ab 0x27421e8c59f07a1)) (q (w 0x2406b49d18b52 0x27fe47389fe81af 0xe9247bc32311ed 0x23a457343a58932) (w 0x2c260148a7c95cf 0x2682425c59f1095 0x167443d49a18b2e 0x25f6260897c90f7))))) (q (q (q (q (w 0x294a2d0c5a113b9 0x130451f49dd897e 0x19fe25f867e947f 0x28e2339c1990ce5) (w 0x169c1884497892e 0x16860b785a08623 0x1112505c59d1415 0x11cc51044458b3a)) (q (w 0x1c9e2d3872688e7 0x14b2510c2cb104d 0x113a1ebc69107ae 0x7a44214a3988aa) (w 0x217e001885e94a7 0x25742574b0b82ba 0x2c3e19684d0961b 0x6c2588c649096d))) (q (q (w 0x2032589c239000a 0xfd258ac7c3065a 0xa41384b178672 0x2c6e08889409633) (w 0x1ab258ec0db02fd 0x1faa58fc7c1071e 0x2062590c7bb0716 0x1f2591c80d09ae)) (q (w 0x2052592c187009a 0x162a404c80909ae 0x4432742e785ce 0x2c9e4018007001a) (w 0x231a503c0db140d 0x2ca600488731526 0x2cae3eb8a350f8d 0x102419c8330ad1)))) (q (q (q (w 0x27415e434d869a 0xeee11783ba965b 0x256a28ec39f0a39 0x14dc4024b2f88fe) (w 0x1432598c8030ffe 0x4432788810a6e 0x14365988007001a 0x2cce355838f0f7d)) (q (w 0x60a59ac38f0f85 0x1314003800d0022 0x2ce61128672966f 0x1aba59dc01102f9) (w 0x14dc4074b35966a 0x2ba43ad4b3d9026 0x2cfe26b856495d3 0x13ea5a0c3590c69))) (q (q (w 0xe4c51f41ab8356 0x2d1611782ba9687 0x8bc36d802f04dd 0x6bc59c826e968f) (w 0x83c30a402f805e 0x254a5a5c3891693 0xfc41fb88c70686 0x254e1c286148687)) (q (w 0x2c625a6c4091469 0xe6451c4b198056 0x165c4e685fe9473 0x10fc395857e939b) (w 0x16fc31286790e57 0x1d3c2b94b4f90aa 0x30441b474f8ade 0x98241bc2830812)))))) (q (q (q (q (q (w 0xa5c59b42618442 0x28444444b518526 0x11a44ad8a9c96a7 0x1afc0a886cb12be) (w 0x2d56360849b0d86 0x2d5e1ec80e30925 0x2d6606d80e10d69 0x16fc4548603141d)) (q (w 0xbda5adc5971392 0x1c0bf4b5d911e 0x1c3874b5f8022 0x2d863dc8011001a) (w 0x2d8e3dd81a50eb1 0x138a5b2c5470add 0x15ac25746518ca2 0x16e60d285b896cf))) (q (q (w 0x193438d845d0e2d 0x59c0b1868c96d3 0x2db6006801496d7 0x3400880070c6d) (w 0x244c2ca4b6f8fee 0x1dac0d2880a9227 0x266c1a1844e96e3 0x12042544343875e)) (q (w 0x266e2cc86868953 0x7f40fc80451509 0x2dce2f282f6950b 0x216c267853510c1) (w 0x20ac43c89490aca 0x2dd60eb8b4490c3 0x9925bbc20b05f5 0x2dee0458b79843e)))) (q (q (q (w 0x162a44cc39f1131 0x1f543e286e708ee 0x1d1629a874496fb 0x2dfe26584c70ad9) (w 0x2e0632c836d05ed 0x8525c1c59d1499 0x168c40842158386 0x1e3c4d94b858b4e)) (q (w 0x107c3e586e708fe 0x1c8e13f8722970f 0xc3c186831713fd 0x2e26117852e93ff) (w 0x2e2e13e89290621 0x19ee29b853f0cf5 0x27425c6c4610bc1 0xb4c16a4b8f851a))) (q (q (w 0x1454280867a85a7 0x1824415865d0aaa 0x55a16ac4d70c0e 0x19ee08a860994da) (w 0x1852536c20f0cd1 0x15f25c8c46308c2 0x118c5c64b9385a6 0x2e5628b8750971b)) (q (w 0x7e40fd801b0359 0xa0413c85b48037 0x14542ae857c835b 0x16bc2ec801a84f3) (w 0xa0628587b08037 0x25fa285c113030d 0x10c42b845d98056 0x140e2e98502972f))))) (q (q (q (q (w 0x186a39dc73b0b29 0x1a441254b998cea 0x222c2df46918a66 0x22a4469872a9737) (w 0x2e7624084ac8e57 0x15125cfc45d1481 0x14d45094ba18782 0x2e8e2a3858a9427)) (q (w 0x2cfa5d2c2210ce1 0x82c5054ba78b3e 0x7c25b84d29753 0x295c2eb85c3018e) (w 0x98c498821d043e 0x19c2063c1a504be 0x16ac3e2821f0216 0x1a403785af0b5a))) (q (q (w 0x9ec13b81d303a2 0x1e345c181f903fa 0x69416687110f92 0x16b62ce85950bd6) (w 0x1b9c2d682f5018d 0x1c443e4816902de 0x22144a485950bee 0x82c3e745ad8b3a)) (q (w 0x16b43e2ca0b0b87 0x138a2d6c7cd0f62 0xcf626784d3067a 0x17dc10f8b7b0ce1) (w 0x82c32c44e38b2a 0x1f1c2d687d496f7 0x1cfc3ad877502a2 0x191c25b81a08b5b)))) (q (q (q (w 0x642d585b10b5e 0x7e413181d303a2 0x87c41885ef0c96 0x2d743018221043a) (w 0xb342ce865912b2 0x1c442e187cd034a 0x1f4c452878d0f92 0x1dd43ad873f0faa)) (q (w 0x2eb62f286589757 0x134c26e837f0665 0x191c30c84b7099e 0x16ac2d885b30b5e) (w 0x17bc32582630032 0x744110821d043e 0x25645ae860303a6 0x16745c18659175a))) (q (q (w 0x1b0a199c1a5059a 0x1e34199827d10d6 0x170c3ea87110f92 0x16b45d5875b0f9a) (w 0x682199c7750e7e 0x87c01b85b31622 0x87e2348b0c8343 0x11fc586437f895a)) (q (w 0x27dc2ff44dd895a 0x2e3c06382f68b5b 0x221430685f71292 0x1f4c45285a90b2a) (w 0x1f1c0a887110f92 0x274406346198eb6 0x922588c5a905ee 0x15bc26a84cf0966))))))) (q (q (q (q (q (q (w 0x22144a481a50a8e 0x170c0fe4b5d8eb6 0x7440c285b10032 0x884156826503a6) (w 0x9ec13b8b5d0fa2 0x17dc4a48b1104ea 0x138c2fd860d0bd6 0x1e344e48595110a)) (q (w 0x16a40a887110f92 0x18643ad81a50f8e 0x1f34199873f0eea 0x147c5d0852289c7) (w 0x16d42eb8669096a 0xf1c2a146198b5e 0x31c209855713b6 0x7e410385b50cd2))) (q (q (w 0x252442d8931054e 0x22142f585f71056 0xb242d481a50b2a 0x1f4c45287cd058e) (w 0x15dc0a887c709c6 0x1dd43ad873f0666 0x1b0a063c7c90e22 0x15b410588a710fe)) (q (w 0x12cc26784d50f9e 0x120c24284770e16 0x1e3c3e585471746 0x155e0d287c702a2) (w 0x2df41e183c70c51 0x23c29085350a8a 0x74c15480190b62 0x16d40fc81fd0cd2)))) (q (q (q (w 0x9ec17882ef030a 0x1f44110893104ca 0x17ac2fb89490aae 0x27242ca88850cc2) (w 0x1c443e4878d034a 0x1f1c2d481510aee 0x1b9c16382c9058a 0x1862047c5590596)) (q (w 0x23c3e642a9833a 0x1d6c3ba84e3018e 0x1f3a047c3330e7e 0x7e00f84d109ae) (w 0x61425a853b0a3d 0x7440fc40c78c8e 0x68400f826289c7 0x74c0e885ef0c96))) (q (q (w 0x170c17b8b730c06 0x168c38887c90f1a 0x170c4ac401f834a 0x684110801e8343) (w 0x1b9a00fc1a50b46 0x7c0d0c2cb173a 0x23c3e988a50f9a 0x1dd43ad873f0666)) (q (w 0x1e3c3e58a3a803f 0x7c04783330a8b 0xab40488222803f 0xa043e7408f8562) (w 0x88e3e2873e8123 0x93c2c442818eea 0x32c439433384a6 0x2d941a481c68aaf))))) (q (q (q (q (w 0xd244d741c7916e 0x18a645b8b651746 0x154425c83490ae1 0x1a1442844b9943a) (w 0x15a41e185428c8f 0x82c41343c38aca 0x16d4329833c8f8b 0x194e2568090867b)) (q (w 0x170c2d181a105f5 0x67c4fa82d48343 0xdf41bc81fd13c2 0x180c418864b0f9a) (w 0x1ec439f820b1436 0x1f243e982810f9e 0x167404887750e22 0x88c3ea42818faa))) (q (q (w 0x1f2c1bf42238eea 0xa04111888b0f1e 0x2e6c30142238122 0x1cfc3e985a30342) (w 0x15143ba82230122 0x24443282230122 0x21a436141a18446 0x11a4373832502c2)) (q (w 0x12ba111c46d08ce 0x1f2c1114281970e 0x12b444582238f1e 0x281c4b8896885ab) (w 0x4cc1bcc131000a 0x34443886830502 0x684111801f04b2 0x2d6c3e742238122)))) (q (q (q (w 0xb3419d84dd0fa6 0x19d423d87d5064a 0x1b0c0b086e70902 0x1e3432984550446) (w 0x1e3c38887cb0f92 0xb540d080910eea 0x1be20d0c0910342 0x1b72111c6f50a6e)) (q (w 0xe5c409428184fe 0xb0c0f682ec85ab 0xe2c407437d857a 0x170e16b86e48a8b) (w 0xa72329c32d1231 0x148214ec5270a52 0x180c47745218e8a 0xd2421a47118b7e))) (q (q (w 0xd262b8856f079e 0x1f0a21ac45b1129 0x1b023a2c8130716 0x238c35c47b195e6) (w 0x345af4895921e 0x151c38548a58332 0x1ab413f869491c7 0xbec17c820912b3)) (q (w 0x1abc22d86a092d3 0x1bcc16b8812940f 0x10f404985aa943b 0x1bc03683770882) (w 0x2bce10d86708127 0x2c463d981090dc9 0x2d6e26184bf0ac5 0xa1c14582c90309)))))) (q (q (q (q (q (w 0xe5447788270bc2 0x66c13a8270872b 0x402477c1fd05fa 0xd7c22041018172) (w 0xd7e22c89c911a6 0x53222cc1830d21 0x214450e406180c2 0x445b64b5d85f2)) (q (w 0xb5c40c4b5f800e 0xb940304b6d8dee 0x2dce05980fc80c3 0x2e425bec2df16e9) (w 0x82c3914b83870e 0x169c3e24b878b46 0x2e6e0b486308f8b 0x2e860b481710d1d))) (q (q (w 0xe76220839d087d 0x54a587c1a5161d 0x2eae067815380ea 0x1f02140c2810ded) (w 0x2c9a5d6c75904fe 0x1bca333c66704fe 0x443264b278716 0x26f25d7c00d000e)) (q (w 0x5a45104bb18226 0x1c00886449443 0x5a43724bb3801a 0x8841cf8522976b) (w 0x28862d48a20976f 0x1c943fc87a11085 0x2eee03480809773 0x202012c1bf0049)))) (q (q (q (w 0xe2c38741bf809a 0x42c08685b0977b 0x1e0459f8784977f 0x135c5874bc18efe) (w 0xfce1fc83f29787 0x1f0c409838f0d5d 0x15441a4858a978b 0x2f1e0b786ce8aa3)) (q (w 0x201a5d9c7fb1765 0x104c3e04bc9865a 0x20a41c58bcb8d82 0x2d7e3528b5e979b) (w 0x2dac358816d0d1d 0x1b9423287c282db 0x12745e684a696d7 0x1b040b186e4979b))) (q (q (w 0x1b3c0b186f2979f 0x2f3e5e7838b17a3 0x23325e9c115057d 0x18b43dd4bd58ce6) (w 0x20ac1e382428c5b 0x135c425839306c6 0x25fa121c9a3110a 0xcc53f43c78052)) (q (w 0x203a5ebc27107ee 0x2daa5ecc8131342 0x1bc25b5c4a70716 0x17ca111c2230aaa) (w 0xfd434086fb0066 0x2f644084bdb87e2 0x1aa456c855497b3 0x2daa2aac6ad107e))))) (q (q (q (q (w 0x1c59d483b9076 0x2b9a006c00d0332 0xcc0d841998a8e 0x2794589875095b3) (w 0x18e45b58a8e8ea3 0x1bbc5d74a8f8b7e 0x1b3c20187ce95cf 0xb5616a86ae9627)) (q (w 0x56c0898b19152d 0x38454b4b3b82ae 0x12525b5c87d1676 0x1cc02b4baf80e6) (w 0x2f76070890480af 0x212a5efcbcf1345 0x2b545634be18a6e 0x2f96027813097c7))) (q (q (w 0x2c225f3c15702b6 0x4944a04be9875e 0x193c47c864497d7 0x44c0ab4bed8c6e) (w 0x2fc6548815a97df 0x2d5a1a6c1cd0699 0x3445ac4b5781a6 0x2ca60078b2896b3)) (q (w 0x2e7a57bc3d915ed 0x27c5964b9f8922 0x21462d38850965b 0x140a0f1c59f03c5) (w 0x24dc23845038982 0xde0bc803688e3 0x176a0bcc59b0869 0x23a41d644358b36)))) (q (q (q (w 0x24e24c8092875b 0x2ca22edc5a7141d 0x168c3914a0f8026 0x5e624881788e47) (w 0xe7221ac1690869 0x38458e439d8932 0x20ac1cb85548923 0x2c240168a748aab)) (q (w 0x21cc530864094eb 0x41424e88c516d2 0x66c1354a61824e 0x29f45858a7e963b) (w 0x259c58c88c29617 0x3940ab815b009e 0x2fce285871a9653 0x25462578951086d))) (q (q (w 0x2d323bac9f90ee9 0x42437c46898d12 0x2bae5758bec93f3 0x2c8e39e89a11645) (w 0x186e25684690c35 0xf9c51a832d0fb9 0x184e309868c97db 0x2fd637881090fb9)) (q (w 0x20225fbc22d0301 0x20265ec873d1646 0x1de2591c2431019 0x2042419c7851066) (w 0x3941374bd9963e 0xabc3978a4097f3 0x2282317c5f90c5e 0x1cbe1d788c912b6)))))))) (q (q (q (q (q (q (q (w 0x112a0dbc97d036d 0x2ef438d444b875e 0x27c40f14bfb8c8a 0x1f3c20087ec93e3) (w 0x2aa43bc4bfd9022 0x2ffe13a8b289553 0x1e0a2aac5551109 0x1e1c3c0877f17c2)) (q (w 0x230606f88c09803 0x1ad4601c28d0e4d 0x1ad2602c6370c8a 0x142c5474c07851a) (w 0x1b345f086d0951f 0x202414686cf0daa 0x1aea604c49d15da 0x211c4bf4c0b82de))) (q (q (w 0x49c4e14c0d845e 0x2612608cc05181f 0x1a0404e899d09ea 0x41c6068c111827) (w 0x3046604849d15da 0xb5449f8a0b0d2d 0x1dda16aca8f020e 0x2c8a34bc5f11752)) (q (w 0x2d6c34b8a8f8f5a 0xb5234bc5bf0cda 0xb5624e8aed1822 0xd8c230853f0cfd) (w 0x276c41c873d0406 0x1e04367828d1416 0x1c943d08813100e 0x271c2274b23820e)))) (q (q (q (w 0x46c41d49c7876a 0x1a5c16a8c05138e 0x304428b81071646 0x46e24e8aed1812) (w 0x2baa16ac2cd171d 0xb543674697980e 0x2d6216ac8130f02 0x20ee6068c0f02de)) (q (w 0x2f7a4e3c0730719 0x2bb44e38aa5123e 0x2ebc1c6491f893a 0x25dc34b491f923e) (w 0x302441d81a1123e 0x37c4b9411b8236 0x1a0c4614697845a 0x46e08d897701ca))) (q (q (w 0x220241dc9bd0719 0x247e320863717c2 0x155609389bd0aa9 0x23ae47589711451) (w 0x3444758555123d 0x1eb442145558236 0x32e06588ea9087 0x1f7c22a811d13d1)) (q (w 0x272c2f889a30de6 0x1bcc28586a891d7 0x204c475816902e2 0x46c06585550c8a) (w 0xb4c52d88268aab 0x23ae4d18b91171a 0x5a43798115156d 0xfc450a897292e3))))) (q (q (q (q (w 0x280c37249c781b2 0x1cc44214a039736 0x13040f48a030e63 0xe442b0828b0a2a) (w 0x2144162823f0716 0x103c205820b0f8a 0x16fc32d8603020e 0x21cc06c8af09087)) (q (w 0x129420080cb1086 0x203c4e38bfc8197 0x272433080cb167a 0x15541fc811b093a) (w 0x60c1dd8a968197 0x344606455593fe 0x247a065c11b0196 0x2c6c0ab815b009e))) (q (q (w 0x82c510822301a2 0xac40828ab68447 0x118c230867f03a2 0x2cf4166857f0ac6) (w 0x1c943d08813100e 0x300440482870446 0x19e433681070236 0x32c2ca85bd0b7e)) (q (w 0x1dbc381897c8447 0x13040f48731059a 0xa2c14385150722 0x180c42887c50ac2) (w 0x103c20585bf0cb6 0x3645ed44618416 0x88c1fc84010342 0x1dfa111c0cb0236)))) (q (q (q (w 0x2a3c5d4857907a2 0x268c32d866d16b6 0x118e28b85bf0f8a 0x208c4258b4303c5) (w 0x16fc32d84d71042 0x18da2bcc8851292 0x1bc435389770a16 0xe2c2bc87c28cff)) (q (w 0x5c433f88f90516 0x41c105846302d2 0x11c2231c0cb0446 0x191419d8359023e) (w 0x1f7c103884911d6 0x282c52a84550de6 0x1c944d189cb0be2 0x180c3fd87f90f42))) (q (q (w 0x191208fc7810b7e 0x1bcc35489770a16 0x47c238c16902e2 0x32c2318813020e) (w 0x1294230411f8446 0x1186065811f020e 0x79c1b0819f1771 0x14fc2c084d10cb2)) (q (w 0x19e44a4855b0abe 0x16fc44281790c06 0x103c2058107134e 0x116c3c082cd100e) (w 0xc9c23088130fbe 0xfc41fa8399075e 0xfe420081a101b2 0x46c0658223023e)))))) (q (q (q (q (q (w 0x8b44238a288197 0xe5c146868c8237 0x163a08fc83f0e4e 0x115416283d109fa) (w 0x268c413865b0a6a 0x82c0bcc5bf1096 0x1b341468646833f 0x88e0658107033e)) (q (w 0x2b4c24e80e515d9 0x104c57686970d6a 0x19ea111c49d0446 0x1ac435f841385c2) (w 0x32c111816902de 0xaf4116817e8447 0x2adc1114461857e 0x29822afc12708c7))) (q (q (w 0x303409181151186 0x5e431b457981a2 0x118c2af8579025a 0x88c083820b0196) (w 0x2bd406c855682f3 0x5e42008463024e 0x45432640d98446 0x88e09381798246)) (q (w 0x36606c816908c6 0x16fc162860313a1 0x1f7c54a8059057e 0x1f3c4e1880f0d12) (w 0x2f4072828d0016 0x118e06c86cf02ae 0x118e23180d11075 0x14d422884f10b0d)))) (q (q (q (w 0x168444b845510a6 0x179417d4557851a 0x155c45a86ce8abf 0xb0c5fe82c505c2) (w 0x4c116869708c2 0x32c24e84630c8a 0x48c322446381b2 0x3642318557824e)) (q (w 0x118c4b88bc688c7 0x23743e240d981b2 0x2bb408f850b033e 0x41c065849d01ca) (w 0x294a08fc0d101b2 0x208c14582870982 0x21441e883911042 0x1f14301865b1292))) (q (q (w 0x67e26b85bf110a 0x1a3208fc11f1075 0x5c40b78ab7030e 0x14e4425411f823e) (w 0x67c260840b0486 0x25241c983d11042 0x135c2df88850cb6 0x90e0838577033f)) (q (w 0x32c12189410c6d 0xb8c0084243823e 0xf44d780610296 0x1ad2008c0b10076) (w 0x90c0b78941156e 0xfc40d0403b823e 0x1eea030c3f90802 0x41c2bb819f0716))))) (q (q (q (q (w 0x2a4c46140cb8196 0x344358411f824a 0x5bc0b4815b0226 0x52e01d804f0196) (w 0x67e04e80d10d69 0x1dcc0fe8909055d 0xbc41c585eb0b7a 0x82c47c859504ea)) (q (w 0x444378424380d2 0x4140ad82430c6e 0x52c0b7819f02d2 0xec0658107094a) (w 0x24fc1ca403b81b2 0x214c22b850b0d52 0x1e8439289a306c6 0x1f7c2df86030ff2))) (q (q (w 0x100443888288197 0x6820a5c49d04b2 0x5742f680bd07ca 0x114422780530732) (w 0x52c4d180cb08aa 0x21543158781020e 0x296a0a5c03b01b2 0x4e42f082f90482)) (q (w 0x102c20782cb1442 0x44c06586f310a6 0x180c3fc87a10e4a 0x1f7c1af85bf0b96) (w 0x4a43c08107020a 0x32e06c803b0296 0x214a0a5c9410c89 0x1844d181250222)))) (q (q (q (w 0x19140a5809d014a 0x11c401d80d90196 0x29b41e1403b8076 0xbe417e824500c3) (w 0x9c428b82750aca 0x27840cd84bd0df6 0x32e26b882311c2 0x1ab206cc477089d)) (q (w 0xec4088397030e 0x52c4a0864e8297 0x8ec5a4414b8076 0xd7c3388393077e) (w 0x4245cf82f91346 0x180c165845d1442 0x67e42a86250b7e 0x1bda11dc1270295))) (q (q (w 0x1cb43f1819f0226 0x4a43c288010f52 0xec408814b0476 0x8ec091864e8477) (w 0x1bda121c14b0076 0x1ea4396819f0222 0x20443f187851002 0x90c0a5823b0c9e)) (q (w 0x8ec32781250076 0x193a0a5c14b0076 0x193a0cfc123024e 0x1bdc3568b1b0a16) (w 0xec0a5816902e2 0xc6c1e48b168077 0x9ba0a5ca7f076e 0x2c54a423b8522))))))) (q (q (q (q (q (q (w 0x24dc495846100b2 0xafc02885ec80b3 0x9161a383388487 0x15521afc0a713d5) (w 0x4a408f43919386 0x294299411f87b2 0x5bc34643938146 0x5a40bc439582e2)) (q (w 0x5a43264179824e 0xefe13a8b1c872f 0xaba02cc24300b1 0x182c2fe82f9109a) (w 0xf0e2c988628487 0xb1446c846b1745 0xb9a1e4c1510786 0xb9e2a3846b0e92))) (q (q (w 0x118e070800517e1 0x112429a891b09f5 0x11c62c985330a5a 0xf84032835d0069) (w 0x13a426981f707ba 0x1f0c10b84710966 0xb9c0e781d305d2 0xa4c1588b610d82)) (q (w 0x66c0d782750532 0x9bc2fc864b1152 0x180c30285c704e6 0xf2454682430436) (w 0xb2c34e893d02ca 0x1eec37287730e1a 0x68424d87b70f12 0xc2c9898f08c6)))) (q (q (q (w 0x45c070810502a2 0x274a032c12b17ba 0x39c20e83f1088e 0x196445815100ca) (w 0x194073841d14bd 0x3840ab406582a2 0x86c562406580ca 0x2f74070893d0786)) (q (w 0x1b943b982cb02ca 0x2f744c681a10936 0x3840ab8105022e 0x2d1a0fbc0e113ce) (w 0xe9c50042178776 0x5444ad89df07ea 0x232447382b18012 0x2b82173c151075e))) (q (q (w 0x4ac5f842e997ba 0x54417482b109d6 0x7dc07382e7000a 0x2802158c88b03ef) (w 0x256c4ef83f50752 0x56a173c00902a2 0x1eea174c2b101ce 0x29d21d3c7dd0932)) (q (w 0x141c4c943bb800a 0x12643de43c38632 0x19d434743c98fbe 0xfe4393816b02c2) (w 0x9d41b383f512be 0x8c1748b19005a 0x194055831902a2 0x39c17383c917ba))))) (q (q (q (q (w 0x7dc1d381f70562 0x56a032c1f712f6 0x39c0fb80650776 0x126c38740658562) (w 0x26e20fbc0651526 0x99c01a852d07ba 0x15b42b884d504ea 0x15fc2c0853509fe)) (q (w 0x257432588a90b8a 0x1f0430186050c0e 0x1b9441688d91436 0x1c343dd87730f86) (w 0x5ac24d87b70f12 0x11b45aa81a10426 0x270c4c6845508d6 0x4a40c384eb08a2))) (q (q (w 0x7dc007804306b2 0x164c05e80db01a2 0x25ca01ac98102a2 0x55a0fbc0650462) (w 0xd40fb89830252 0x29fa01ac0651322 0xd41d7806501ca 0xd4072888a806b)) (q (w 0xecc3418af083ef 0x7dc583888b14fe 0xee201ac03500ca 0x544229845108ce) (w 0x8c620e8b7e83ef 0xac6186830907d9 0x1f02173c82d0d81 0xa8a174c7d30936)))) (q (q (q (w 0x60454b827301a2 0xf760c580f102fa 0xf86072811f02ad 0x1f021f6c05302b1) (w 0xb9e24d87bb05ce 0x1945f584951305 0x118c02981f688c7 0x1945f589830252)) (q (w 0x7de03283e1006a 0x39453f86810295 0x19401a81f71116 0x1f9424c87c2806b) (w 0x2144105888e80cb 0xf861d8892c83ef 0x118e37284990dd1 0x106c40187ab0649))) (q (q (w 0x10741584467883a 0x3c00980f288e3 0x4ac30440f38012 0x236416b8787092b) (w 0x5943464499858a 0x15e607189048aab 0x181c4158921074d 0xa0c1fc81611356)) (q (w 0x24040a8841f12be 0x19603280ab006a 0x2ae01a8b010eb1 0xe9e16b8161112d) (w 0x161e4028b310dde 0x1ebc3268537074d 0x2400780130f4e 0x11ac1fc8587129e)))))) (q (q (q (q (q (w 0x253a1d3c15108da 0x11ac1d789ff11ce 0x107c5aa8283074e 0x54420a846908ce) (w 0x222403283c8874f 0x3cc4ad847f08c6 0x2ac1d3815112f6 0x262a032ca9d1546)) (q (w 0x222c0a880ab9302 0x126c3e1406580ca 0x5840b5868e81e7 0xf2606e8a30874f) (w 0x1b3a231c5550d61 0x222a234c6a902d6 0x15560a880651422 0x1f522c3c12913d1))) (q (q (w 0x126c37240f381e6 0x7c4033449b8dce 0x1f32033c07d0106 0x2644288892105ce) (w 0x22a441585810ad2 0x12644d586050c0e 0xba424d80f302c2 0x1154235846d16aa)) (q (w 0x12bc25683f90836 0x5442c98869112a 0x15540328313006a 0x1960b58014806b) (w 0x65c0c8829f11d1 0x10b420e80aa8107 0x2ae0a88035095e 0xd4257841d1115)))) (q (q (q (w 0xc9201ac0ab02a2 0x29ea055c7fb0f46 0x3ce187830d0026 0x5fa0a8c127030d) (w 0x94405c41f183b2 0x118a05cc0ff0206 0x58436f42e7874e 0xd42df42e98d76)) (q (w 0x167c2cb88128627 0x12664fc87e488c7 0x126e016802907e9 0x14462cb85991021) (w 0xfd42aac49b0671 0x1f22b4c0e50bda 0x5c4350434d869a 0x164e3a287f28b1f))) (q (q (w 0x27022ccc0351415 0x2ca453545a18d0a 0x58437445c584ea 0xe2c5e345c78d8a) (w 0x17e60718a788bcb 0x2d3a2fec38b0ef1 0x18ba323c03515e6 0x270443d86030a6a)) (q (w 0x19fe01a859d059e 0x1a0e18c831b090d 0x1a8a344c49b00ed 0xe561ca86c702d6) (w 0x55c0ad81130d11 0x1c6a344c39501a6 0x6942f4469782de 0xb3432345e9806a))))) (q (q (q (q (w 0xb3c08486468e63 0x12bc1c587d68e93 0x5523e9c7b30fbe 0xb5406983f50aaa) (w 0xd5216ac2a50fda 0xe1c51f43558e1a 0x23822aac7eb0e42 0xcac5df875f0352)) (q (w 0x208c51f8185070e 0xc0c1aa855509ae 0x15a44508399087a 0x14fc260810d020a) (w 0x282401a84ff0a02 0x16042bf810505aa 0x234c2ca860d0c8e 0x22144a489c91152))) (q (q (w 0x207c28882cd006a 0x6a622a84af0d06 0xb560cb84c507ad 0x183445483890bb5) (w 0x1e4422a85951392 0xb343d987150fb2 0x1f8c3ef8511006a 0x6a60d487d28657)) (q (w 0x2b8c4b782cd0c4d 0x13721aacb7f08aa 0x22a41aa851196fe 0x15fa1aac0351392) (w 0xd44e488a9128a 0xf2c2438321059a 0xd5434184551142 0x39433541a98352)))) (q (q (q (w 0x15565bf896e86ab 0x1fca0d4c59d0351 0x204c3e184af0716 0x118c40c41a98352) (w 0x189e1d98be68ad3 0xa340b081090cfd 0x191e40886cf0de6 0x41c44a820b1499)) (q (w 0xd41528b0b01ca 0x19ac1f586268cd7 0x107c323859d054a 0x5842d04627883a) (w 0x1f8c36286e9051a 0x167420f84550c4e 0x168601a81a9083a 0x1b2c14688f90ff5))) (q (q (w 0x168459788030fee 0x107c20e83f90b3a 0x1cc22d0c0350352 0x115406982eb134a) (w 0x1fc2313c3cf0872 0x189c19546478716 0xcae2d081a90d06 0x9bc0e7852909f5)) (q (w 0x1d6404780e517ae 0x9d413e828903ce 0x16f445489d10b02 0x177c321863b0c1a) (w 0x1b04166816f094e 0xd428b87b50f6e 0x79e3e28106811f 0x2e02313cb1b17c5)))))))))) (q (q (q (q (w 0x41c10585c50d0a 0xd417582cd0fda 0xfe42f285f08b8b 0x109404785c5084a) (w 0xcac22a83f905d6 0x1684243836f06d2 0x1f7a047c1a9079e 0x17162ef81070416)) (q (w 0x1b143eb816f059a 0x16841fc8455011e 0xd40d4832b084a 0x181c49c862e811f) (w 0xa340b082f90c06 0x1f9422a88d90b46 0x1b5401a84990df2 0x107420f8b2f1032))) (q (q (w 0x23c40281a907f2 0x6a404785928353 0x1b041468942811f 0x6a601a87c10dca) (w 0x1b0206bc33701ad 0x2e7c372432b93b6 0x3fa24cc7b50f66 0x6a2066c0b1019a)) (q (w 0x6a601a8b11137e 0x2254428885705f1 0x168601a85950c1a 0x2fd437b80cb0de5) (w 0xc9c1cc843f1482 0x168407283f507e2 0x1834336894910d2 0x16542df888511a6)))) (q (q (w 0x224419281071392 0xa9422a847d08f2 0xd404783c90aee 0x22413f88348197) (w 0x4e452082f90482 0x1734469860d03ba 0x1654338873b104e 0x1bac08482cb1392)) (q (w 0x115406587e70fe2 0x2265c280350a2e 0xb1c3f6882500c1 0x1f9c2bb82f905fa) (w 0x30c7f10e32 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073959),(8,5132014189020481973251133469237385),(10,657604719695413264),(13,411078048925814595148352666896638757109794),(15,117660227911766),(17,133605763907630),(18,1368201),(23,68915671629080378624761991),(26,95),(27,2028404386284037923462673126735878),(29,9150409292967616192606),(43,13624287371),(44,599229174639565999459250823302),(48,511837854100986561371758506100036611801120),(50,5387097863744825597977),(51,7526974223339490459784),(63,8154384215269987958920),(65,136904567079064),(68,2765623195802789905443896411174791044871446560),(71,76171292748756839694876731),(72,15034138710),(73,7890714018136336792444254701240335),(74,8117522241875204046988),(75,10067550355),(76,116560246309013),(85,116561924391024),(92,65289816381322892860866696),(99,67133518578307852587661242631723483170),(102,7969961800084342595720),(106,100616656593031),(107,8412683683695116361863),(108,1139531116342124698),(116,963870386151424146),(120,873791246241448070),(121,133603750527158),(128,534854176828936406932898627730),(131,770094),(141,842273745699758214),(143,986406528176316550),(144,990912328639144093),(157,25942769225122153478127861994331950864809295323162),(165,8929206034601757261958),(168,12550545547),(169,84672462856327),(175,9298280542513307254996),(182,702645114417979425),(185,80273610948643),(188,842258351462817825),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,10335953035),(196,873793445264703622),(197,873797843311214726),(204,1139547611231355047),(207,1116995522328051832),(208,14362820694),(212,3858366515679627792416150948678406666331840544),(213,133056746307754),(214,123617129618052973334986786),(216,11275657350),(219,2329668603827925542803029412029136331589442111276283396130),(221,101167352135857),(223,792718756300308619),(227,1139547611231355057),(229,136905573990569),(234,1342104577746755594),(237,102266125508746),(241,13577348635934797389872),(242,819741454247182390),(243,62128715694112),(248,873801143523885190),(251,4169216388078565064718),(262,1008885488952279089),(263,15089945614031377539106),(266,12416589996),(267,76171477315281164759916679),(268,1026944424528675010),(271,9187505493132288155842),(273,102814740168732),(280,136904567431383),(281,1094477525197996179),(282,837769598330101906),(283,1089971177462849682),(284,1089973376486105234),(285,824258249557745814),(289,1059731987519132600452870570010),(290,13355786374),(292,1139547611231699126),(293,981902380739747986),(294,73450582456316567458594962),(299,626472622208469602207538938050),(304,11437499272096421175318),(316,63145794043468081231188187460934246448),(320,1116992773615460380),(327,29319919527920163071852573),(330,2028466290842674116885172300431366),(334,1121529912039489715),(340,33798608172834084725638241804165918409936328777762),(344,14497276099),(345,102264245985338),(361,15089999657227509891106),(362,1135043461848539314),(371,85772108693537),(372,837755302798901281),(373,16913268865),(392,11806425144171730042905),(393,3383424),(404,16617195862012337906097615151594356742),(405,5608247099254779871310),(409,139104060121269),(410,6937391252185562137352696987500616),(412,13423403142),(414,487304290122605574901487157182466651111458),(417,8966144560948835467414),(420,75264635291046463315312792),(422,8596867365216134987910),(425,2028466291749516073564784185065478),(426,118761685844151),(427,15369764977),(429,119860459298954),(431,116010826260627),(435,1013428126947156118),(437,626472924476817990714052501698),(438,16912490620),(444,8043618186283839611018),(446,9298001285247925452954),(447,1121521666642108610),(454,1179745),(456,623996742166607659126800662662),(457,133605830647955),(458,123155504037921),(459,5756041752418271895585),(462,57491443542417847953778846112267059206),(466,38689869442725882091987023),(467,85771570913305),(470,9298280542510085734567),(475,1089990970819895442),(476,1089988771796639890),(477,8929206034601757237383),(479,824256598410469415),(481,9335151504965538259138),(482,123157516771382),(483,8965959893569615552647),(484,133605160050835),(488,13577348635934797389871),(491,9298276039463032750258),(494,9150458859502760444038),(496,990912328974688403),(501,119861331779735),(502,13624361099),(505,968389381894357081),(521,139101241565341),(537,12550643862),(538,4612122919274195386397),(546,563001634427650090),(549,1094495670428688586),(556,73450287285873046319087750),(560,58639839069354975732777094),(561,16912490617),(563,8302012232500166361208),(564,83572548304929),(567,9335079443522806939842),(568,136904298913987),(569,1139543761330217147),(570,972895730502123655),(581,1135030266232520860),(582,1094495120471548054),(584,873798944500670602),(585,5608490317826732245016),(586,120409543901371),(587,12618090910408166268998),(588,104580348519880931668508731),(589,118761685377159),(596,139103322177693),(602,23757373539),(603,23757471843),(604,9335173998771600531624),(621,4237315833064303522959802078134545244209348674),(622,1121521666641903773),(625,11142099159290017587238),(626,1121530462063894697),(627,138554371571884),(629,123709756645530),(630,12322929496079131557902),(636,1022428728394137754),(641,33853944681719847509622818),(642,307042076661049923723839471650),(645,10537279627),(646,76171477310752275358351477),(648,1121520016770482333),(654,13651113095330339184727),(656,111834825621627465345155122),(672,13724918087124272185396),(673,13724936101522781667380),(674,133048558166095),(676,4722789871818260496410),(677,1121529911972421813),(678,1139544312227045589),(680,626472923775778648473661251736),(681,14564384897),(682,136905573990600),(683,102814740168816),(687,38687840053155602192711712),(691,38689094629935189986861085),(692,138555109154940),(698,1121523865061097589),(700,14429593735),(701,7969898747490334834833),(707,14765744267),(711,981863890114265121),(713,16913268860),(714,28992077918),(716,68723436552224),(725,14351864145614343323654),(726,14020538874663015440444),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,1896072624640409638),(732,31435871654542306642878486),(733,15033876534),(734,3547451),(735,27717009502),(737,85770296213565),(738,539771177047953721120547897376),(739,981870490875019297),(740,3186971),(743,3514653),(744,14499591230488700059682),(745,14647165183078376472610),(746,14794739135668052885538),(747,3187043),(748,8965959893568541810823),(749,517282369375258677201055587897399556145186),(750,247605539200120032794440384522),(751,29319919527920163138961440),(752,14942313105852063088706),(755,2548015),(756,4722830383870988599310),(757,3547439),(758,118209782169742),(759,3383607),(760,563003285842886688),(761,8929061901821495361670),(762,16980418780),(763,3547447),(764,968380584526274698),(765,3416379),(766,1008908578696323130),(767,14020088512500852293692),(768,80273610948675),(772,106665245892762),(774,3547457),(775,4722789852024635015190),(776,2028448957264014187361744988487686),(777,83572548313112),(778,15052993570294320398402),(780,503638508511097501600358499547805483597858),(781,1026944424797028505),(783,3481935),(784,3514703),(785,3383639),(786,3514715),(787,118209782194321),(788,626472924476817976968210743453),(789,3514711),(790,835681),(791,68626344792006845190309010120823250970),(792,563001633689305117),(794,986403780672577675),(795,80273610948710),(799,3514721),(800,1089951383434608754),(802,80273610948720),(803,1117015860944183375),(805,3383655),(806,702641815480746012),(807,1116972981198831736),(808,2434166482744992868098160277864488),(809,108202661326189092844003375),(812,1441220604195176496),(814,3481969),(815,63145348290971402350547985950191345693),(816,3416435),(817,3449203),(819,9150404814659709632569),(823,824256598411174023),(824,4722789854223926706202),(825,1026919683100868776),(826,15101173917),(827,11806492700365767835677),(829,106665245892765),(830,1139547610761617589),(832,14161469587),(833,1135030266232520905),(835,28455207006),(836,8265114240749428408353),(837,15101288653),(840,8966135553199758000274),(841,9664602158),(843,8264798946442770391065),(858,684627416971264024),(876,221199),(877,1094477526137757862),(893,8929061901822569136274),(894,16617114724944771795730637837180223498),(896,819735405792378934),(898,837749804301860922),(899,124806851911818),(900,133055739748507),(901,9003105606939157643476),(903,80273610948686),(904,4722789852024097996817),(905,7896048721899956518998),(907,981864992377716826),(909,1008886590141939808),(911,64080595611984007657504902),(913,544987235649716256),(915,36574175471422334782791712),(917,69290938346567771454956415572857290778),(919,73450656270316661030584514),(921,1135006073687965820),(923,14429692051),(925,4722789854223926640666),(926,4722911475605470642232),(928,75264598406563314047271062),(929,138554371711148),(930,16912449633),(932,73446966471072129072193565),(933,9187505488733838868674),(935,9298280542513306992820),(936,8929061902373466046632),(954,9150548933144977547322),(984,10201341976),(994,508958438966288416),(1028,623996742129448424512479232056),(1037,1639378441399271468),(1038,9664602161),(1039,16644833400),(1040,196819561537603),(1042,1117015860474355808),(1043,576512433376854048),(1045,3449209),(1047,8412692696941886718105),(1048,3383599),(1049,337597330142298063764916385620328890957856),(1051,38690090808156164995727385),(1052,4722911482202540408888),(1054,15100256345),(1056,10336018579),(1058,3481959),(1061,4464634545523806421080),(1062,100615380738099),(1063,11142297321521979711530),(1064,1441214006924009504),(1065,981870488190722141),(1066,28723642462),(1067,85769423659067),(1068,8965991420966902775942),(1069,1396182408629731366),(1070,1139513522210095274),(1071,981886983818403975),(1072,8539496120686536751460354921783334),(1074,16980386011),(1075,1121523864993988761),(1076,15101141145),(1077,16711950489),(1078,14429659278),(1079,14429667481),(1081,963850593868234838),(1082,968384431072116872),(1083,97021019827457707991564320),(1084,3449143),(1086,133603012305043),(1087,436900844592824345),(1088,1134987379708313724),(1089,837755852756664378),(1090,28186771550),(1091,1139536065151385753),(1092,9335079445721964413122),(1094,3481903),(1096,139103590367388),(1097,76473561110659443088392348),(1098,136351656902713),(1100,111829918476942290041921591),(1101,38687655585709916623675414),(1102,3449175),(1103,1835110),(1104,972895731106513090),(1105,38689426680315922522431502),(1106,1026919682631098536),(1107,9187505488733100589209),(1108,3416445),(1109,1117015865104793657),(1110,133606032556210),(1111,963869287847886934),(1112,14315123807345938333762),(1113,16980418748),(1114,12550611091),(1115,1139547611231617208),(1116,16309330098),(1117,12550815883),(1118,1950129011422593056),(1119,120409073827982),(1120,986407080079843475),(1121,7932924192900087103622),(1122,102814740168794),(1123,14430003350),(1124,123709756686541),(1125,8302003224201265742018),(1126,1139547611231699122),(1127,38687840053155601924227086),(1128,14698070163),(1129,3416411),(1130,16644833409),(1131,1139536065151557826),(1132,138548934582331),(1133,576512433376919584),(1134,102265051201597),(1135,1089973374874959933),(1136,13208413754460270542886),(1137,76473745663672971553325268),(1138,121508115734677),(1140,16711983288),(1142,6641602578040591900730),(1143,6491118844266153752427700827717646),(1144,136351858475181),(1145,981863891188064346),(1146,981884780365078567),(1147,139104932790485),(1148,38690090848697360352739384),(1149,102816753819802),(1150,14698373262),(1151,15369437304),(1153,29922832695026112912244742),(1155,38687840053155602192662542),(1157,13651153631026661179442),(1158,1008926723457204320),(1159,136349642858551),(1160,1878064824006098994),(1161,4722789847626051567654),(1162,120960977617083),(1163,10335928343),(1164,13208332681418425950255),(1166,14161232019),(1169,139102985822269),(1170,136352528539703),(1171,963849492678582358),(1172,1445686270402904086),(1173,120409141239978),(1175,11585073225236054728730),(1176,11437499272096421175334),(1177,120409074057386),(1178,14698094739),(1179,14698438810),(1181,8264825944947636494359),(1182,1179697),(1183,9664077871),(1184,12282183827),(1187,128107534688406),(1188,3449191),(1189,14429905050),(1190,12282085511),(1192,1117016417008943256),(1193,123314603015258981706301506),(1194,972895728220422279),(1195,118211594494102),(1196,1116992772810154000),(1197,8412728726839155589314),(1198,9187505493132019597506),(1200,8412728729038447247554),(1201,1950127361886519325),(1202,1163287),(1203,12349530259),(1204,792356585258722914493660520480),(1205,113643749955257344492765209),(1206,930969599781064652067789275161),(1209,100617260548230),(1210,824243954027487366),(1211,12282126470),(1212,16711950551),(1214,2535581007851665260734022372622370),(1215,1094477526070509718),(1218,1094477526070542490),(1219,1094493471136735379),(1220,139104060383445),(1226,1261591),(1227,1876065),(1228,139102919434394),(1229,233104854622302),(1230,1094498968359362743),(1231,221207),(1232,4612231017210527285304),(1233,4722803383716721393696),(1234,1228827),(1235,563003285842837578),(1236,118761685926041),(1237,1441220603993653277),(1238,120409141239986),(1239,9335079443521531822237),(1240,10066550799),(1241,8412728726838417309849),(1242,1049435480402305164),(1243,1099011914909311159),(1245,133604756594739),(1246,84672462856331),(1248,11806492736649853075488),(1249,1094477526070411403),(1250,123314123386402266375880770),(1252,27918336094),(1253,38690238350587407785787421),(1254,4612231017210527318076),(1255,4722929496601989464156),(1257,136904298954967),(1258,8965991420966903046278),(1259,8412683683694915371161),(1260,118207567044679),(1262,2535600816102142132265419658395682),(1263,118761685926023),(1264,13208413754460270772294),(1265,101167352160434),(1266,101167352135848),(1270,1139547611231781084),(1271,9298276040561604878514),(1272,911200342474988358849300062256),(1273,73146911988722182323912850),(1274,1843289),(1275,1843293),(1277,120960977617101),(1278,8929066404872709161106),(1279,138555110088899),(1282,1855553418979311648),(1283,9298140877039728304144),(1286,5132066197314388150353245138157755),(1287,13087727702),(1288,15101255881),(1289,1666466566462398514),(1291,16617195862012337906097615703833329682),(1292,1089990971155439762),(1293,1441220604195110944),(1294,138548935000125),(1295,139102986395821),(1296,436900844861259805),(1297,8929070911221921120426),(1298,4722888963654916227154),(1299,9187505493132153921730),(1301,1049457474863251650),(1302,1094478076094898330),(1303,8265136760399987286172),(1305,15200693644017212915800),(1306,12618090910408166268950),(1307,86321730314382),(1308,120406858768467),(1309,1139547610225057986),(1310,12282175630),(1312,104575551798932480008347677),(1313,7626800096939074717809861051875424),(1314,7969961822627082592394),(1315,118207835914375),(1316,100062068129809),(1317,12214607926),(1319,8302030241399103266870),(1320,114852675792881974466011165),(1323,14315123789751940145186),(1324,8412728729037172129949),(1326,120410617757883),(1329,981904030141407378),(1330,120958493655094),(1331,12550643854),(1332,842273196279382070),(1333,8265118744350733107257),(1335,1950085030084952078),(1336,14698602643),(1337,14429937811),(1339,8265109701964690702432),(1340,873796744135131270),(1342,118211594076303),(1343,118211594076294),(1344,15033565280),(1345,1094498968963571890),(1346,3367548648892260790728930442054176270729756678),(1347,11142189231282564939793),(1348,981902926401323098),(1349,981868288160776225),(1352,8929061901821495361679),(1353,100615448510550),(1355,7158165463545855164550),(1356,1089992620221554834),(1357,1008906378531954727),(1359,8412728726837745918105),(1360,1360169554059583526),(1363,9335174031210079281335),(1364,123157785485370),(1365,84122774093878),(1366,26106282083),(1367,11208409223),(1368,1008892086827352125),(1369,9298167905235635920957),(1370,102814606057614),(1371,12282183833),(1372,12282388627),(1373,102816753819818),(1374,995415378779332754),(1375,7516987409),(1376,16643981329),(1377,1008891537675518010),(1379,14429905038),(1380,85769491062812),(1381,14630527066),(1382,1026944424528593053),(1383,1835152),(1384,968374534997622918),(1386,968374534997680271),(1387,83570467807256),(1388,13356040359),(1389,12617998475),(1390,1139547611231781052),(1391,873796744336457862),(1393,1135028616763613340),(1394,1135030815786868892),(1395,810742502202245148),(1396,9150548930945954291766),(1398,1117015867252736089),(1399,963853889651286094),(1400,6752183951195412414550),(1403,968376736503939206),(1404,8560298174177856389209),(1405,15101288605),(1406,8412728729036769173657),(1407,68917073748282960992985282),(1409,10268844167),(1410,1008925627905581208),(1412,118211594018951),(1413,8043748805518453604502),(1414,1121521666641985730),(1415,108202698242195238399959087),(1417,963853890657984601),(1418,138546787311687),(1419,972895730435014790),(1420,101167351849095),(1421,12282208403),(1423,136349106503793),(1424,15033311334),(1426,79724123611272),(1427,85768417173532),(1428,14429913271),(1429,846818694760842776950768074774),(1430,103366643605651),(1431,68917073748281861346967709),(1433,133050571571313),(1434,138548129792113),(1435,124806650757288),(1436,8412557571359201657000),(1437,7158165463546593460370),(1439,113643749955257346237980728),(1440,120410617634955),(1442,1094478076094898346),(1443,1094477526137757831),(1445,2292159898610852973741737052086306),(1446,103367622207080622914215958),(1448,1121521114201645228),(1449,9335079445721964536002),(1451,118207634554904),(1453,1693423836756484184),(1454,96723363430815397962965024),(1455,810742502202146832),(1457,100060793004071),(1458,1139547611231748280),(1459,136905641173177),(1460,67707889381477186628796509),(1461,8965991419317903925386),(1462,1135043456009175101),(1463,98967590600806),(1464,1116992771199459367),(1465,6789217056979600720008),(1466,1094478076094898349),(1467,11806492730052850343968),(1468,11437247068317056942099),(1469,11806479219253901197359),(1470,1139544308938367149),(1471,16711983320),(1473,123315045737123898500702274),(1474,2031745),(1475,4464621024276342235168),(1476,1099011913835569335),(1477,34154183771167204275593238),(1479,1441218407722090521),(1480,123315045737123898500644930),(1481,8296446401013628528566847202983970),(1482,6863017558368784269427),(1483,1121530462734844057),(1484,1026944423119003801),(1486,16980385949),(1488,85771571437601),(1489,1139547611231649980),(1490,38689869402176441069002778),(1491,13872496542763753201720),(1492,4612194976866287083552),(1493,84672664182919),(1494,136351656296505),(1495,14698029195),(1496,86321730297995),(1497,98967590600816),(1498,85768417165345),(1499,111829881506892948957519927),(1500,33853022344527157685223464),(1501,96766755176463),(1502,657601420891922529),(1503,122407096840672632358789126),(1504,113648177466575609580175416),(1505,886401642303803698614343491631),(1506,16912613500),(1507,83570400698401),(1508,61578490273863),(1509,1116976276981882958),(1510,871584746666110533030445285408),(1511,85772108308513),(1512,702645112270495777),(1513,103366643761309),(1514,626472924476817994559859818664),(1515,968389380955103382),(1516,16644178040),(1518,12282110087),(1521,118209782104209),(1522,8043618171440365453455),(1523,981886983818363026),(1524,1094495120403849351),(1525,14698340499),(1526,846816877571543629023542894614),(1527,10537320587),(1529,8264848490437457002592),(1531,7158178974346951868550),(1532,118209849516210),(1533,123155101335686),(1534,1117015867252408409),(1535,14429904953),(1537,36574175471422334178689049),(1541,837753100084658209),(1542,1094477526070378630),(1543,133603213631627),(1545,1094477526070386835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576098,get4 s2576098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d445580e51675 0x16fc306866d00c2 0x235428b83c90b2a 0x22401a808f0902) (w 0xb2c0f387de80c3 0xd404784810dd2 0x2c9a030c0610fae 0x272446981a91482)) (q (w 0x235422a88a10732 0x28ba044c035093a 0x22456540cb8632 0x226030849d0196) (w 0x131426582350a59 0x6a61aa89af032e 0x51447882150109 0xf45f188750206))) (q (q (w 0x18fc5e6838d01a6 0x127446a845510aa 0xf240d480350792 0x23c0448061054a) (w 0x226073847480c3 0x51601a85670dd5 0xe640a288911111 0x79e15284551142)) (q (w 0x23c0f384af0195 0x6941bd88e083cf 0x41c3af820b1146 0x22144a483c917c6) (w 0x1fb41c786a3006a 0x12043da87f10fd6 0x1a820f3c08f03ce 0x12bc3eb423582ca)))) (q (q (q (w 0x12620f3cb8503ce 0x21543128a41164e 0x1ba2120c035093a 0x22841cc824102d2) (w 0x1845c284550196 0x6a2120c1e7093a 0x82c17b41a98792 0x4fc07f86b486ab)) (q (w 0xfd40ab8347066e 0x5bc344850b16ae 0x9040d483c9093a 0xa94047806103ce) (w 0x4fe5bf8a3a80c3 0x92414f84e90665 0x32c2aa41a981ca 0x6a209fc547027e))) (q (q (w 0x26bc1a2894713ae 0x2dfc45b813f090a 0x1842a3856d0396 0x106c4444061811e) (w 0x1bca0d4c891027f 0x268c5da838b02d2 0x26ec33841e7806a 0x42416583991096)) (q (w 0x1bac3f681450fd6 0x79c01a8b850fe2 0x6a45c283f908aa 0x51603082a5011e) (w 0x1f7c147820b020d 0x6a40a287d70dd2 0xfe404782a508aa 0x1faa0a2c03500c2))))) (q (q (q (q (w 0x20bc363828d11f2 0xfe43f487f10fda 0x12142408b8500c2 0x90601a808f028a) (w 0x268c5e3838b0655 0xa3e01a8b8507f2 0x9041478997105d 0x514242806108aa)) (q (w 0x225417e4145811e 0x16a45e784a68483 0x424317428f806a 0x154c5a582fa8657) (w 0x4e405680af0fda 0x58431786030b96 0x1ed436386eb0212 0x10743f387950e32))) (q (q (w 0xd416284250a8e 0x2be01a832a815b 0x4e6105816f0bbd 0x41c05786b10de6) (w 0xfe4056828f0c72 0xd416284250a8e 0xb141fc85c4815b 0x109436286e902c6)) (q (w 0x12241ae80ad0fae 0x23c2a383cf1126 0x1840a2841d08aa 0x4e408340ad806a) (w 0x1b2c45980ab058a 0x2b424289af0fd2 0x51420e84250842 0x23c03083f9079e)))) (q (q (q (w 0x121a030c03508aa 0xc5418b89ff08e2 0x18450780f2811f 0x209a030c3d9054a) (w 0x16742b440ad806a 0x26dc11789ee815f 0xd444a88da8273 0x2e1c5b64145815e)) (q (w 0x51401a8a1d149e 0x1ad40a8868c828b 0xe9a147c16102ca 0x1ac43268127030e) (w 0x1d4173428f851e 0x29cc14780e302b6 0xcae2e187c2851f 0x1d4c2ca827f12c5))) (q (q (w 0xecc5f24333806a 0x3940ad8b0b02ae 0x12ba199c6df0666 0xccc174837b883e) (w 0xcce03087870916 0x1e121c6c3cb1195 0xcce05780610666 0xe9e4bf89551819)) (q (w 0x303c0ad85d907b9 0x12bc20f814501ca 0x122c247802314e6 0x122c1c6833315c6) (w 0x107c147402395c6 0x122c1998023095e 0x1a52011c48b12f2 0x12ba0a2c6a7034a)))))) (q (q (q (q (q (w 0xfac3a04333965e 0x108608a886e871b 0x1e0208cc1190305 0x122e3b984758bfa) (w 0x1b040b788770621 0xd43da87bd0eb2 0x46608e8118891f 0x476117838d1339)) (q (w 0xdb21c6c115148d 0xccc011436d8b3a 0x11d4030877d0667 0x228224cc0610ee6) (w 0x21821e7c3cb079e 0x694442855384fe 0x1d8c3a3880309ae 0x2bc19987fb0fee))) (q (q (w 0x4641c840af806a 0x2cbc52c89870112 0x2bc11782d50272 0x2be24c802308f6) (w 0xb0c16c84f507ad 0x126c1c64139857a 0x14a427d89d505ab 0x108421c88a10272)) (q (w 0xdbc1b483cf022a 0x126401183cf090e 0x2e22057c0af0d06 0x144209cc3cb07a6) (w 0xb660578023083a 0x13ec0ec82d502fd 0x22842aa83b30a4a 0x24f41ca882685ab)))) (q (q (q (w 0x55c07181830a16 0xafc11984fb058a 0x1d9a119c035022a 0x82c199c807034a) (w 0x299c03481ff03f6 0x17ac0838233039e 0xb5421280350b2a 0x14942aa423385d6)) (q (w 0x8cc01142d59142 0x12641b4836f015e 0xb6434183cf090e 0x39c0f884fa8467) (w 0x39e1d382d5130e 0x13d45a281431309 0x1a0c01180e7023a 0x4e4243836906de))) (q (q (w 0x126405782d90466 0x8c3be8b528047 0x2be030848b00c2 0x1c8a073c0351109) (w 0x102c308411d806a 0x129c037806d011a 0x7f442d826309b2 0x20c42f785530c7e)) (q (w 0xbf430186070c16 0x4e601a827f034a 0x21440a1c5530c0d 0x1eec26b875916c6) (w 0x135c0a182fc83e3 0x200c1058667034a 0x65c0c881950fee 0x11e423e88890156))))) (q (q (q (q (w 0x8c0838b851422 0x1d8c5a94143806a 0x1b2a0a1c0230286 0x14b40b082b510de) (w 0x131426586ef1166 0x2bc0a1802316a6 0x2eb40f887bc8287 0x102c5dc41f18f82)) (q (w 0xbe4253838705a2 0x8ce01a86070c7a 0xce4013849b00fd 0xfe40f342b587ea) (w 0x21e413180bd056a 0x24fc10382030466 0x9fc0d281390402 0x1e8437988070fda))) (q (q (w 0x115440887f90e4a 0x4e646a81f106ba 0x209430381a50aa5 0x9fc1c588510fd6) (w 0x7c406581390c8e 0x41c0f883c511aa 0x32c46a83cf0912 0x1ed209cc0350286)) (q (w 0x5a43f641f1976a 0x2b0c0ab42338de6 0x1b1c35180d31606 0xe2c375816102ca) (w 0x18409c81f10466 0x104c01141398286 0x152209cc0af0272 0x70c0e34143806a)))) (q (q (q (w 0x1ed42d4848e8387 0x7c659b8bd4838f 0x4e412484c51475 0x5b42ef42b58046) (w 0xd41fc893f1502 0x11540e6808502db 0x5b408341cd86e2 0x7240428035058a)) (q (w 0x11540e181cd16ca 0x12241b882c5020e 0xb7c59b81cb084a 0x32c1e7889305b6) (w 0x151c12480af056a 0x32e01a81390046 0xb040a089b5159d 0x2cdc115829b042a))) (q (q (w 0x1394124850909de 0x1d2c2b684810c52 0x22cc4d78547090a 0x120c2408a0d05c2) (w 0x2bc09c80cb090a 0x6a425740cb8046 0x28b402a8b448273 0x11d409c802282db)) (q (w 0x20ca09cc0610ee6 0x302c3c0828d09ae 0x22406b83f90d76 0x26bc3bc803b0efe) (w 0x115409c84850902 0x168c3be80cb0046 0x22601a80610f0a 0x3944bf8aaf1819))))))) (q (q (q (q (q (q (w 0x9ba044c0cb0112 0x2df45a888b707d6 0x151c553822f1712 0x8c0658089015e) (w 0x20e405e83f28047 0x24942d180350c1e 0x4c4ce87010612 0x14cc10d8009001e)) (q (w 0xc3c186852b0a6a 0x23c29585470f56 0x8c187830d0ee2 0xd41f1402380c2) (w 0x22601a84a680c3 0x10fa047c0350881 0xd421e40af806a 0x35e01a83e68197))) (q (q (w 0xf9209cc03507d1 0xd422141a9806a 0x72601a83808387 0x268a0e6c0350c61) (w 0xd42ef4215806a 0xad601a89a08537 0x20e2168c0350c1d 0xd42ca42d5806a)) (q (w 0xbae01a89c885b3 0x1a1a184c03510a9 0xd432f4339806a 0x41e01a810686bb) (w 0x13b219ac0350669 0xd42224381806a 0xe4601a8a24871b 0x212a1d3c03510fd)))) (q (q (q (w 0xd44e743c5806a 0xf4e01a89cc879f 0x266a1f1c0350ce1 0xd45d443e5806a) (w 0xfa601a872a87cf 0x228a1f9c0351225 0xd421a4439806a 0x10f601a873a886b)) (q (w 0x2e1a21fc0351441 0xd43e24441806a 0x111601a8ba48887 0x23e223ac0351011) (w 0xd45f64479806a 0x120e01a873c88f7 0x1c42242c0351395 0xd401d448f806a))) (q (q (w 0xee08281c2806b 0xeea24cc62b01ad 0x104430a43bb8052 0x1a0453f440d881a) (w 0x286c40d4411800a 0x18342f588ee894f 0x55c088864089b3 0xbda272cbb11606)) (q (w 0x16c40c28277058e 0x6740d181d103a6 0x18342f581fd03f6 0x1d40398640833b) (w 0x5060a0807c89db 0x1bd40b884e50d55 0x14460b786d102d2 0x324067850b0c81))))) (q (q (q (q (w 0x1bd435585110a53 0x5bc0b481710da2 0x33c06486408a23 0x144425687ee8a93) (w 0x12ac47280fe8acf 0x14f44ee85808ad3 0x120c16a821d0cf2 0x16562cf82d10626)) (q (w 0x16062c083130cf1 0x1e9c3ff88691111 0x176a2d0c5110fde 0xb64189860d0cf2) (w 0x1bd22dfc59d059a 0x1e9c3ff816515fa 0x170e35585110fde 0x1652272c52909c9))) (q (q (w 0x14a62df827f080a 0x19a413a820f05ed 0x14a440a8541172e 0x19e41cd857f0a6a) (w 0xb6418981430c1a 0x1e0c3b483e3043a 0x1f843e880bd01a2 0x21b40ad8105024e)) (q (w 0x1ff40398187175e 0x14443f787290f4a 0x1bd416b859d08aa 0x168440b85c309ca) (w 0x7f41df87688a53 0x18342f5819d05ee 0x1d343c1820b05b2 0x21c09180a300d2)))) (q (q (q (w 0x1524320815b02ae 0x1ca43d287fd0a52 0x1bd416b8b030b3a 0x168440b85c309ca) (w 0xbdc18986028a53 0x159c294880e8a83 0x1d34105880e8a53 0x14445ce87ee8a93)) (q (w 0x14a436881610dea 0xb1433d87828acf 0x205414682f70cb2 0x1674189860309ba) (w 0x1e9c3ff8567102e 0x14a436881610dea 0x14462a485110fde 0x14a602d81130291))) (q (q (w 0x25ca2a4c2d716ed 0xa5c13745678cde 0x16861cf81428b2b 0x41a1adc36906b5) (w 0x169c3f6436983fa 0x170e25785bf8b52 0x1e022e2c2df057d 0x10b42df45cd8442)) (q (w 0x169c05545d9970a 0xc8418a8a3a8157 0x17645c284270156 0x2ae2e1836d0b7e) (w 0x2ba1b6c3131409 0x11bc2c54427873e 0x16fe1cf813888df 0x170e00280e10df5)))))) (q (q (q (q (q (w 0x1d222ecc16b091d 0x117c1f445df88be 0x1796315813887d3 0xbaa2fec20b06d9) (w 0x2ac056460f9222 0x18be45e82d88c23 0x2c0c28588b510e5 0x2c0c0a888728c63)) (q (w 0x54636181a1116a 0x1f1c0b786310d85 0x5460b081508c63 0x2cb444a82c50a81) (w 0x2a4c4ae820b10e6 0x19d4257873f00ea 0x2e6453381870866 0x2ac3e787cb0f1e))) (q (q (w 0x4540a886e70342 0x18c40a886e70342 0x5460d081510dce 0x54434f81710f8d) (w 0x1b0c5cc86e68a83 0x1a7c2a0816b02ca 0x5463e5878f02a2 0x15062b582530541)) (q (w 0x226a0a4c0b10291 0x544318c6c312ca 0x169610585a500d2 0x2ad4581871302b1) (w 0x6942d289270c77 0x7c034873f0eb6 0x18f645388b68b4b 0x5443ea82d70885)))) (q (q (q (w 0x9f42ec46478dce 0x299c32388870d86 0x1a43e5878f0d3e 0x18ec31845d98156) (w 0x2ac10585d902a2 0x7c03485a50f8e 0x7e39f875b034a 0x1d6c055820b0871)) (q (w 0x10e200fc01f0e7e 0x7c3e644398156 0x16960538236803f 0xc4a2ecc5a70bf9) (w 0xa0c16a46318156 0x111c052824a8c77 0x2ac16c43cb8796 0x7e00f87ce888f))) (q (q (w 0x1842323c38912a5 0xc2232fc1650596 0x55a24cc32d0932 0x2aac0ab466983ca) (w 0x160616685808cd7 0x134a1e7c537079d 0x2eca0d3c4b7034e 0x1e12337c2db05be)) (q (w 0x7644f9467184fe 0x82c0fc46759176 0x1a061708bd28cff 0x10be214842f04ad) (w 0x1e4c0b084130dd1 0x16e626b85b88d0b 0x1c5c1cf85211469 0x39c330889d126e))))) (q (q (q (q (w 0x99c05e821b05d6 0x8bc11686410302 0x1682290c0ab1526 0x148408288c513ee) (w 0x2a4c0c0838b0f2e 0x2ac117822d0c82 0x1e2c11681810f46 0x110a290c22d0302)) (q (w 0xcb42df4687858a 0x148607085208b7f 0x1fb2344c0ab0611 0x11ec3d9468d9626) (w 0x2b649e80ac88f7 0x1a4a34fc0ab08d2 0x1d3a349c127030e 0x13f428a84d51476))) (q (q (w 0x23a40ac80530356 0x110c18983950cb6 0x764093820b001e 0x1a860558adb058a) (w 0x1a82355c16f15ad 0x1a4e0938693030e 0x49c34981870d3d 0x8941178adb058a)) (q (w 0x89629080d104ce 0x2292290c2d70d1d 0x15ca349c1bd11f6 0x9c234fc2990862) (w 0xc44bf46a1844a 0xac1e340318066 0x1a4c59b88ac878f 0x6f4117898503da)))) (q (q (q (w 0xc344ce41ed849e 0x28b2349c17f0306 0x8bc137827303da 0x146098c0c83db) (w 0xfa409587b28dcf 0xb7430287c30dca 0xb1459b82f716fa 0x1ef45a28abb0416)) (q (w 0x9d4055810709ea 0x8bc139826f037a 0x13ea37ac1ed020a 0x15ac1fa86910892) (w 0xadc16f81f3042e 0xc44ce81ed0dce 0x14b412984cb000e 0x8bc139826f037a))) (q (q (w 0x9cc0de800716ea 0x9bc29682530996 0x49c0be41bd845e 0x9cc0f686e7037a) (w 0x8bc37a899d061a 0x26144e18692837b 0x49c0958458842f 0x8bc07080e5042e)) (q (w 0x203a0dec1bd0dce 0x153c23742178bfa 0x100404442b78636 0x1166350826c8893) (w 0x572237c1af052e 0x1054233454f965a 0x17f62a3852a88cf 0x2dda350c59d1381)))))))) (q (q (q (q (q (q (q (w 0xc8c15b46e78b4e 0x1bd61588a44856f 0x46a1e1c3210785 0x169c2a4411b800a) (w 0x169e2cb896c8a93 0x28aa37dc2b11141 0x144bb42b18562 0x10be218842e8e23)) (q (w 0x162242c59b0909 0x2c33a4059824e 0x7860f084a68b37 0x11d20f3c0ab03cd) (w 0x168c2a9446388c6 0xbee05582fa88eb 0xf0a15bc317056d 0x167c23c4317862a))) (q (q (w 0xf3e2cb83ce8787 0x12e223cc59d0b01 0x37c20844a78526 0x10462ac846281bf) (w 0x6a2231c11702ad 0xb6c59b44b9817a 0x1ac35442db85be 0x1a8c1068a868aa7)) (q (w 0x16066058778841b 0x1e122cbc399015d 0x19ca2cec6bb051a 0x23345d189ed03e6) (w 0x1fc44128a428b47 0x1d4a339c8d50fda 0x9fc40846718ce2 0x7cc4f646758ece)))) (q (q (q (w 0x9fc35047139746 0x33641780cc8e2b 0x1b043e08bcb1805 0x1f0a391c7bb0f7a) (w 0xe9c360472988b6 0xb5c3c3472b8eb2 0x206236fc8d90dbe 0x1ca43d94731823a)) (q (w 0x1cee19680608e53 0x11462288a9908a5 0x1b3239ecbc90f79 0x1cec0d487650182) (w 0x1bac0b286a28e77 0x60c299473f9742 0xfc42278a79013a 0x112c1d789df06b2))) (q (q (w 0x1d940f1876a813b 0x2e0c044444b8ece 0x1d1e13a8bf88e83 0x303209dc33f0275) (w 0x2f4168433f968e 0x1d3e055836c8e93 0x946081825101fd 0x120437786e31111)) (q (w 0x1e0e2a381ca8eb7 0x22623d2c2cb0dc9 0x19842fd892f1246 0xd8e1b180ca8cc3) (w 0x2ac17c86e70ce9 0x1bdc1e286f08f67 0x221c3f847bb8de6 0x1eac0b081690da6))))) (q (q (q (q (w 0xa3435847c59006 0x295c27185ae8f8f 0x17a2271c27704f6 0x2de23e5c1d300da) (w 0x93c0f847cd8186 0x2e8c45b878316fe 0xea420c83f083e3 0x1ac40b486c6849f)) (q (w 0x5bc0b086ea8fa3 0x1c4c0f847d38fa2 0x120c1ef826283e3 0x133c25b8649035a) (w 0xb642fb8339108a 0x22dc4ae8348835b 0xa6a16cc5470c7a 0x1e7c10f434982d2))) (q (q (w 0x9540a6421f8fee 0x2de005805b016e 0x1f643fe851d0f91 0xdb20a6c4c3097a) (w 0x300c36343df927a 0x1fb41f387f28a3b 0x18ac0d4463d8ef2 0xa461488b728e27)) (q (w 0xb940a781f50b21 0x29405081ec83eb 0xb96117899d0d22 0x12bc25683711365) (w 0x1f2619688e086e3 0x6da3eac38f0dc9 0x6de143828b0ac2 0x1f6606d80e10c99)))) (q (q (q (w 0x2e4a3f0c50f079d 0x6e436b86ed0a1e 0x1bb42b184df1722 0x19e433685370dc2) (w 0x143e24f859f0626 0x143c24f82b50ded 0x31a24fc6eb0dee 0x2cfc27089dd047a)) (q (w 0x140429b859f0aca 0x198c27f85e1036e 0xf4c1e7865b0cf2 0x1b5c376831301ce) (w 0x19b429b859f0dc2 0x167c205840f0626 0x31e24f86eb0dee 0x31c18987e11465))) (q (q (w 0x1bdc29b859f093e 0x1bdc29b87ba818f 0x1ac2063c0c713ea 0x1bea189c7c70b4e) (w 0xf3e18d84170752 0x1d7c36388370fe1 0x56409386408817 0x103e45a84ed1606)) (q (w 0x271220bc11710dd 0xe0c206821508ae 0x81c144836c893f 0xdb62a287be8513) (w 0x1d3227fcb33101d 0x85e28880ab042e 0x237c280c443101d 0x13b43208159024e)))))) (q (q (q (q (q (w 0x20544b38bdd09ba 0x9d413e828d0ed2 0x1e9c3ff84ff042e 0xdb43f785110e9a) (w 0xdb627282178da2 0x121431785cf0275 0x1402272c4650612 0x1942276c74d0a22)) (q (w 0x6e60dc83410ac2 0x85c1b6840f11bd 0x141210bc4ff09da 0xa0c131434186ca) (w 0x103e14c826e86db 0x4d609b81350bfd 0x106c39780230959 0xf1209bc6cb0d7e))) (q (q (w 0x85c12b86d50a6e 0x4dc36986bf0d96 0x1b3420a841b07f2 0xf4a09bc6cf083a) (w 0x4dc25744ed859e 0xb1417789f089ff 0xbae05582ea8a03 0x141621e82f307e5)) (q (w 0x24c0e481a706a5 0xe0c25188b10bae 0xce43128845070e 0xcb41cd839f0d12) (w 0x1acc35b86890c42 0x1b1c2d486c90d7a 0x142c39b86b48127 0x24c36181a78af2)))) (q (q (q (w 0x14a2049c3950fa2 0x24c36640b7816e 0x18ac25281a88127 0x55c36180bd0612) (w 0x1b0a1a9c5a9034e 0x12840d3815b0972 0x16a418481430c56 0x44c08886b500ea)) (q (w 0x1f440498353020a 0x140a049c3950d8e 0x85a0d3c203040e 0x24c36042498492) (w 0x1b3c35586c68127 0xd4e54182168613 0x1fac3f684d70815 0x102e46a87f11536))) (q (q (w 0x128e36780c10ecd 0x1f8a252c93b0ebd 0x4e41cf86c50812 0x21ac35d44b981ae) (w 0xfe013803e8a1f 0x85a288ca7d02b9 0x12cc28d85298a66 0x1154330451b8732)) (q (w 0xdde1bb808e8a67 0xa1c145897d04f1 0x185410780ab05ee 0x9e60558354841f) (w 0x2d8a1aac0ab0e91 0x1ef22a2c14500d6 0xebc10b45538aa6 0x8e628b8238875f))))) (q (q (q (q (w 0x85a113c227042d 0x14b410b422b8456 0x14ae29582168a5b 0x85a297c52f042d) (w 0x216410b45318a62 0x149629282168ac3 0xbda17ec0ab05f9 0x145c11b42f78156)) (q (w 0xede28b83b6846f 0x85a044c0ab0111 0xea410b45478a8e 0xee628b83b88753) (w 0x85a1dac3b5042d 0x149c10b43b38766 0x145605585148a4f 0x15fa2b1c0ab0af9))) (q (q (w 0x8bc10b45658156 0xbe605582f8845f 0x8520afc51702bd 0x267410b42158156) (w 0x15fe4e182168afb 0x85a168c0ab05a1 0x25fc10b459f93da 0x15362a682168b53)) (q (w 0x39a16ac0ab05a9 0x2ac19c40e78156 0x173e43e82168673 0x136a1aec0ab06b9) (w 0xdac10b44db8156 0x11ce28b847286d7 0xe922ffc70b042d 0x145c12b43a58156)))) (q (q (q (w 0x1856055890684af 0x17ca126c24d042d 0x2a9c10b45f38a2e 0x1946055889a8c83) (w 0x1c22330c5171521 0x145c1d646ab8a2e 0xe460558390875b 0x85a1ebc3d7042d)) (q (w 0x145c28646b7968e 0x1b464db82168a1b 0x85a37dcb45042d 0x2b7410b46db8db6) (w 0x1c2e055896a8e13 0xf8a2a5c54b042d 0x2dd410b43e38156 0xd0e1a182168e5f))) (q (q (w 0x85a0d5c5170355 0x22dc10b47499746 0x18a631482168e9b 0xfca348c691042d) (w 0x2ac5ad43f38156 0x10f6055843c8ed3 0x2f023d3c0ab119d 0x2ac22247bb8156)) (q (w 0x104628b8410888b 0x85a3a8c5170ea1 0x66410b47bf96d6 0x120e05584828333) (w 0x123a3e8c0ab14a1 0x2ac01a448f8156 0x90e0558242806b 0xeea2afc0ab0abd))))))) (q (q (q (q (q (q (w 0x145c0a543bb8a2e 0x16628b80588297 0x85a1c9c393042d 0x2ac2f440238046) (w 0x90605582408bd3 0x85a0b6c16d042d 0x11d410b47e196fa 0x50e055814288eb)) (q (w 0x85a079c0f3042d 0x2ac2ef43c98792 0xa7410b45df842e 0x170e28b85c2853b) (w 0x85a2d0c0ab0b41 0x145c51147e5930a 0x136605584d88fd3 0x85a0cec0ab0339))) (q (q (w 0x17f410b47ef91c6 0x19de05586768bfb 0x12623fbc0ab12d1 0x145c2cd44998156) (w 0x112605584488b37 0xfa20dec1bd042d 0x85a1f4c2170156 0x7b410b46938d26)) (q (w 0x1ff628b89fc83db 0x10ba3ffc5171431 0x2ac307442f8a2e 0x20260558b5c8c1f) (w 0x85a1e3c3c7042d 0xc410b480f9172 0x114628b84508063 0x85a04ec09d042d)))) (q (q (q (w 0x2ac05645a38b46 0x18be055862e815b 0x85a31dc0ab0c75 0x2ac3a047838f06) (w 0xcfe19f82168e83 0xa223e5c0ab0f95 0xb6410b42898156 0xf7e05583de85b3)) (q (w 0x127a0a6c5170299 0x7c410b449f8156 0x1236246821683e3 0x1692127c24f042d) (w 0x2ac27245178a2e 0xf3e1e7821689cb 0x85a172c2e5042d 0x2ac0d6421797d2))) (q (q (w 0x2ae0558504835b 0x1e021b4c81d06d1 0xe1c1ce450590ae 0xe7613e862e870f) (w 0xb422d2cad10e01 0x17ac22348158442 0x20763188602902f 0x852253c18f094d)) (q (w 0x5bc049482388aa 0x209e2bc871a8127 0x2052414c57917e5 0x2056367876704fa) (w 0x142c5818aab0cd1 0x20b629a82d48cd3 0x58c10a48338a5e 0x1db444a82b4906b))))) (q (q (q (q (w 0x18941c348378ed6 0x4242d043878d12 0x1ae441a875e9073 0x1db241ac425083a) (w 0x115441a483b890a 0x208a41ac6dd07f2 0x1d8c09f875f07f2 0x4fc3af81690eae)) (q (w 0x121209fc7570ec6 0xb5c1e9483f82c6 0x20d43b5813f0eda 0x1d7a09fc6dd08aa) (w 0xad42428895083e 0x20d63b586dd07f2 0x1d8c3ab84730e95 0x1d7422e821488e7))) (q (q (w 0x1d7c0b183f908e6 0x1b7421286b9083a 0x1ae43af81631076 0x1b741fc8425083a) (w 0x4fe09f84ac82c7 0x110c32d85350a01 0x1d9c3938631078a 0x1d7c0b488350eda)) (q (w 0x58c3b58765027e 0x4fe36e83f9020e 0xc7c18c841d04ad 0x1db43ab87630b76) (w 0x22540b4862e82c7 0x256c3a5882f0ebe 0x1b7416587570ec6 0x121209fc13f0ea6)))) (q (q (q (w 0x1b741fc825782d2 0x20d21e2c13f02c6 0x107420f84ff02c2 0x4fc0b183c50ebe) (w 0x1194276413f8dba 0xf16162861082c7 0x2c0c49a8baf0e01 0x59e0b386b90d2a)) (q (w 0x1ae2239c9f71071 0x1d5c3b18161110e 0x1d5c3b1888689db 0x1d9a280ca4b0ebe) (w 0x18c430182410426 0xb14283858c8483 0x11f43b382130c22 0x1d5c3b1824112ba))) (q (q (w 0x1b74525875f09da 0x1d453442418a02 0x11cc3a9815b02ae 0x28d405e82410d2a) (w 0x7c1fc86890c56 0x4fc525875f0eba 0x292c3af88650dba 0x1d8c3ab8a268483)) (q (w 0x1a243158a350eba 0x11ce09f801f07f2 0x1d7c41f81670909 0xfe451a875d08e6) (w 0x1db4344862b0dba 0x59e09f801f0482 0x1b741fc82570ebd 0x26942d042578eda)))))) (q (q (q (q (q (w 0x1a2c3ae845f08e7 0x59c05e825712ba 0x1db436e87570ec6 0x59e09f801f0482) (w 0x19e436e82d70b59 0x1db40b3876b0c62 0x12543ae42578482 0xf4c2d08753058a)) (q (w 0x12142328163026a 0x19e436e83f90eae 0x7c120876d0c62 0x4fe0b3876b027e) (w 0x4fe09f82570ebd 0x4fc3ab8763153d 0x59e44e80e682c7 0x137441b4241946a))) (q (q (w 0x1d8c0b184ad0902 0x58e09f83f90eae 0x1d7c24081610db9 0x1d7a12bc6b902de) (w 0x1d5c3b18169110e 0x1d7a276c257090b 0x13b436e848102e2 0x2eac03a81408a03)) (q (w 0x1f402d8aaa8283 0x1cc335458d82aa 0xf40a081e50b1a 0x1a543b18757135e) (w 0x95c27686dd0a02 0x19a424286dc807b 0xf40b78a648283 0x29920a0c1410d72)))) (q (q (q (w 0x1a5401e825782e2 0x177c3a9403d8282 0xbda0a0c76d0dba 0x18c404286030402) (w 0x1d5c3b180fb06e2 0x1db416b84af04ea 0x1a5401e81610d72 0x1b740b4875f02ca)) (q (w 0x55c5348140810b 0xe4257816301ea 0x5a43af861b0eba 0x1d8c0b286950eae) (w 0xf436e81610d72 0x1c0404b80fc81eb 0x1ae403980751556 0x1b740b2869502c2))) (q (q (w 0x1f2042c0f5010a 0x1a5407a808506e2 0x5840b2875f0d72 0x1d5c3b186dd02d2) (w 0x25e55580fc810b 0x16c04b813d0b19 0x1c0207ac08500fa 0x25a07dc07300ea)) (q (w 0x3ea04bc0f500e6 0x21407a80970162 0x180c13c8766812f 0x1cd43a982cd0c62) (w 0x21401e876d0866 0x25e04b80f704ea 0x2c409e8bab0e01 0x16c04b8aab01fe))))) (q (q (q (q (w 0x1cc55540f5810a 0x1f207bc0f500fa 0x3fc05880fb01ea 0x25e042809701ee) (w 0x21407d81e51081 0x562058c0970072 0x25c01c808503ca 0x95c34a40398162)) (q (w 0x29243af40978072 0x1d5c042809715fa 0xe601c86950ec6 0xbdc3a982c50cf5) (w 0xf43b687570cb2 0x176c3b34097810a 0x1d8444a809705e6 0xf43b687550dfe))) (q (q (w 0x180c33c876b0072 0x296419d842d0c62 0x1d5c3b184ad08aa 0x1d7a01ec4af010a) (w 0xe435c803d02de 0x7244d8808e8073 0xe8405e80bf052a 0x1cec19684990736)) (q (w 0x188435c86ff0ec2 0x1d9434486250c56 0x1d7400f8ae90eb2 0x254422a846d0676) (w 0x2e6456684dd095a 0x8a01ec7570ec6 0x211419c408588da 0x25e3e286f6811f)))) (q (q (q (w 0x1afa058c75b0b21 0x111205fc6e302c2 0x81c19e40f58596 0x4c06640f7834a) (w 0x3ee20083c2819b 0x18ac5958a3511e5 0x4f60b78b2a81ff 0x32c0858a170f69)) (q (w 0x18ac3128139015e 0xe7c34487e70e32 0x100c20383ff0fae 0x115423b81510612) (w 0x59c09e40af8902 0x120423b8309015e 0x1ed41d287ea815f 0x2bc076816f0fae))) (q (q (w 0x11dc0a883090b02 0x1e5c20940af8902 0xc2405786850126 0x2ec2057c48108ee) (w 0x37453b413d86aa 0x4f439b88268283 0x4f60b7827d0442 0x160409e86270071)) (q (w 0xe540b787970826 0x2be24080af0612 0x32c35982950d81 0x31406084bf0a72) (w 0x120c16a86250186 0xcec1cf86890482 0x12bc1fc855912a2 0x1b2c0b086ee827b))))))))) (q (q (q (q (q (q (q (q (w 0x225409e809682c7 0x58c3e980bf161a 0x168209ec25902a2 0x1f6423941e5820a) (w 0x2c94033425780e6 0x1ad40f2894080cf 0x19c039825702c2 0x54409e803917ba)) (q (w 0xb9c3e984af0696 0x22242e384af12b6 0x1f4c235847d02c6 0x19e0578455017e) (w 0x2be5af816515cd 0x4f63f581690de1 0x5a635681650ded 0xd4c1c9809f0685))) (q (q (w 0x5c450341e5849a 0x95e33180e6849b 0xa5600a81710e35 0x1a22179caef0f69) (w 0x207417b433d8bca 0x494094870486a7 0xdc622f842686ab 0x2e9a1c9c46b0be9)) (q (w 0x6de1fe8405036e 0x6da1cdcbaf0e3d 0xfe40af88030a1a 0xe9441588a90cba) (w 0x2dbc07382eb0672 0x12ec19187b90ff6 0x1f6c3cc871d098e 0x65c0ca88af0e66)))) (q (q (q (w 0x131426586d10322 0xe865ff8278836f 0xc84401846702bd 0xb5c1e984c70646) (w 0x39421986ef08be 0x65c0c88733036e 0x132c36887db032a 0xe843fd415f898a)) (q (w 0xb1408384470c1a 0x57c26484cb0b12 0x9d414688fe836f 0x2adc36580670c5e) (w 0x6dc45785a1020a 0x17d42c48455058a 0x132c26286d102be 0x6540cb81910992))) (q (q (w 0x2c4402415f8fb6 0xc7416282cd0596 0x17fa058c4c90996 0x6de19184cb098a) (w 0x1fec301827504f1 0x64431881070ea2 0x1df40db80b1032e 0x20741d043fd82be)) (q (w 0x101605881070743 0x1fea203c27506a5 0xff4202c77d080a 0x82c3fd415f82be) (w 0x9d4474866687fb 0x10b60ca8191032e 0x20e041843116fd 0x2c4222899f04c1))))) (q (q (q (q (w 0x1d8c22385f7085a 0x10cc080445f82be 0x23b445d871f019e 0x242c1fc86cb0436) (w 0xc740cb82b50b4e 0xc8c19081950322 0x41a233c2a50f36 0xb14239c35307fa)) (q (w 0x10b423388051166 0x39c331882b0542 0xe7c0af80831006 0x65c0ca88af036e) (w 0x240a233c7db0322 0xab4062853b03ba 0xd4c085810d0366 0x8841308899176e))) (q (q (w 0x1df405884451262 0x1f6c45781b708ce 0x6540cb8191085a 0x198c22385bd0bee) (w 0x1d8c041880301ce 0x117c3be410b82be 0x6ce20f89a8821b 0x2d7c0c383bb0e3d)) (q (w 0xa3c0b5811514ce 0x29cc1db81b30d96 0x43408383fd023a 0x1e6c1918321063a) (w 0x1d8c0ca81970322 0x42c0af80831006 0x142c2fc880e821b 0x11ca0dbc79b0866)))) (q (q (q (w 0x10b40db877d0162 0x6de086810b02be 0x34c1b3803f0205 0xfe0c8831d083e) (w 0x5ac3a782130ff5 0x6dc352803f0d96 0x65c0c882a1085a 0xfe085815f0106)) (q (w 0x26ac16288b31009 0x111c306842d0c5e 0x6de01f86ef02be 0x107c06983c90201) (w 0x43401f81b702c6 0x64415083230216 0xfe0af8083032e 0x20e3be80b10c5d))) (q (q (w 0x200c08383fd0239 0x14454b41018462 0xa8c116892b1632 0x17b455b837d05da) (w 0x65c09584330726 0xfc3cd81950322 0x1d8c20280e50462 0x10b404141018202)) (q (w 0x19ec377408384b2 0x1ccc31782c505ae 0x96421680830726 0x65c0ca803f0f36) (w 0xff43a740838322 0xd7c1dc410b820e 0x11b4090410d8646 0x1ccc1fe81cc8243)))))) (q (q (q (q (q (w 0x65c0ca81910726 0x9d408681210dde 0x131426586d10216 0xfc08080830ec6) (w 0xff43084083820e 0x20c3be80b1020e 0x2c424a877c8107 0x1e6c2168353058a)) (q (w 0x2c608383fd007e 0x2bc5f58bdd0735 0x6540c8831d032e 0xfc3cd83230642) (w 0xfc0588afb0106 0x1e0201fc7fb06ae 0xf342aa40838bb2 0x2841f5824b0636))) (q (q (w 0x2c61db8022815f 0x29ba080c03f1599 0x42e1f984470a8a 0x221a086c03f0649) (w 0xfc417415f807e 0x64601f895a82c7 0x1a0cac03f12b9 0xfc3a54007807e)) (q (w 0x6de01f836a832f 0x275a0eec03f1475 0xfc4d7422d807e 0x92e01f8b388463) (w 0xd0a017c03f005d 0xfc314431b807e 0xc8601f84dc863b 0x2582191c03f1731)))) (q (q (q (w 0xfc5974325807e 0x86601f82188687 0x10ba006c03f0019 0xfc2d14357807e) (w 0xb6601f82d886bf 0xdfa1b3c03f0c35 0xfc46b436b807e 0x4601f801086ff)) (q (w 0x792066c03f0199 0xfc57f41e5807e 0xdb6060836c807f 0x64c149802f08b1) (w 0x64e04784d2805f 0xe4e18383011231 0x1e521cdc1df0bb9 0x7743ca43c990ca))) (q (q (w 0x278217fc2ff0716 0x1b640e143cd811e 0x1a2430f86250392 0xc0c18087910672) (w 0xf243d643eb860a 0xe4c42283e50716 0x1e8439c83eb0f3a 0x95c29143938f12)) (q (w 0xf2601189d284af 0xf321f2c5250ad9 0xf363ce83070602 0x1a41f388fd0edd) (w 0x187c17f81c90f5a 0x2bec37081610672 0x1ea439c83030602 0x1a7c35e8789079a))))) (q (q (q (q (w 0xc0404784cd09aa 0xf343d483070f3a 0xbfe3d083930eaa 0xbfc3ca838b0f11) (w 0xb1420342ff8f42 0x66408c82ec879b 0x9b435b818f031a 0x1bec3f283cd13ca)) (q (w 0x8bc17f82e509ea 0xe4c3aa87390416 0x8bc5fc41198f42 0x63608c83930eaa) (w 0xfe420e84350f29 0xb741fa87ad0dc2 0x3413487e10e5e 0x9d408c81b10066))) (q (q (w 0x1d540c68293052e 0x394139400d8726 0x1d541178119001a 0xec0f6400d8726) (w 0xcf417580bd11a6 0x1d5418283030602 0xce17f87910726 0x18cc42289e10f39)) (q (w 0xc040f681050386 0x1e8418283070606 0x343d483930eaa 0x1e3407282ff0f22) (w 0x361c987550066 0xce1c98ac70ea9 0x2f4469803b02b9 0xcc3c6833d05d6)))) (q (q (q (w 0x1e4418283030602 0xe3c34c403385fe 0x2c6c0708601030e 0x424370810502ae) (w 0x187446983050386 0x1e2401980690392 0x1e4418183010f42 0x1d54006876f05fe)) (q (w 0xc1c12b400d8726 0xce10d800d060a 0x1e7418383010325 0x39401982730336) (w 0x1ea2019c3930eaa 0xfe42ad84d50ada 0x14d44a480611042 0x1a241c880e70c56))) (q (q (w 0x3418283070602 0x36019878d0f3a 0x1a019c729038d 0x4ac523403b88de) (w 0x466071815280c3 0x374440418d8256 0x8f42da419381c6 0xb4431782890406)) (q (w 0x5bc13e83a7093e 0x23240c84199801a 0x19da04ec3af013a 0x117456541b182c2) (w 0x1c543c041c7842a 0x72640987671022 0x85631886030f65 0x95e3de8bad0bb1))))))) (q (q (q (q (q (q (w 0x21a42568a4f0219 0xe2c1de8a9b04d3 0x1d5c3b085b50c8e 0x6d45b881df023a) (w 0x22340fe81fb02ea 0x82c10a823f0672 0x342ec889504ae 0x1d7c1de8268836b)) (q (w 0xe141c583890bc2 0x1dac0f4828b030a 0x1d5c37f87610896 0x8fc10583390cba) (w 0xa02134c00d112a 0xf9c2a4878514ce 0x207c44a815f1032 0x1a41348441124a))) (q (q (w 0x18c430185d9036a 0x16aa0dac257042a 0x1b6006806f00da 0x73c15382bb0f01) (w 0x8f452b806d03fe 0x97c08e821b011a 0xccc408867504c6 0x6d43fc87250ece)) (q (w 0x2234073887904ae 0x1be10a82c50672 0x14b2017c02f0075 0x3437e403b8a6a) (w 0x1c125885c823b 0x4b40978644836b 0x856282862e825b 0x8f609280dd0635)))) (q (q (q (w 0x151c40982cd0ac9 0x49422784550a6a 0x2b7c297424b876a 0x1417588a90496) (w 0x4941da800b0026 0xed4419424b8f02 0x1f3c49a86cf0812 0x27c36782831022)) (q (w 0x4944088157126a 0x2fac3b3824b047a 0x158427c8528847b 0x114c11e8013000a) (w 0x8f60058125076a 0x2c0098a7911a1 0x1bc083424b800a 0x49412582bc84d3))) (q (q (w 0x51c45a80ba8513 0x2454054825507aa 0x1d9c1ce86ce8153 0x24cc05484910192) (w 0xa24162800b0026 0x48437940a9824a 0x1b3c5e381610fda 0x49448e80a9116a)) (q (w 0x2f440a40a98496 0x2fac49a812502ae 0x2a611e80a90f02 0x2ee21f85cb0275) (w 0x98c1a883fb0371 0xccc1c08b0f0932 0x18843de87f9100e 0x21e419c88450d12))))) (q (q (q (q (w 0x486006876701ce 0x32400289751081 0x214c25687ec824b 0x210408880a908aa) (w 0x12cc29a85308277 0x204c32982cf0aca 0x2114403815f020e 0x20e431883390cf2)) (q (w 0x4c3de81b30f9e 0x1e0405280a30fbe 0x1bcc05480050aae 0x4943b388410222) (w 0x2ec10a41258276 0x141411981e70c62 0x1bcc09d81250fda 0x4142ab81110f02))) (q (q (w 0x1fe439280051082 0x2f4404440bb801a 0x21341f1412590a6 0x1bcc28281090362) (w 0x4ee3188603054a 0x4920a3c27d0361 0x1fb20dcc7ed0d1a 0x9643e784a30242)) (q (w 0x1c2c29a852e8243 0xc844088283169a 0x27c03481070242 0x4c0ab81590142) (w 0x18c433681110d9e 0x2a43ef86890c56 0x2ec39b87cf0946 0x2c6c3b340a184b2)))) (q (q (q (w 0x36c09d40a18142 0x1f7c05080bb0d9e 0x180c0a341218152 0x1bcc05d86cf0c62) (w 0x28609087670142 0x2042090c1a506d9 0x1d9c14680db0b2a 0xb14337839d0c5e)) (q (w 0x48c05d86cf057a 0x1d9a09dc0a10f02 0x4ec50e839d1282 0x1e0409180bb0d9e) (w 0x4c0028adf0142 0x2843c081230016 0x1bcc05d86cf02c2 0x98c19981068277))) (q (q (w 0x1d9c22385f704fa 0x10cc05e80db028f 0x1b3c05087810276 0x342d840a18176) (w 0x79e00685b28277 0x211ec00d0b55 0x3426d4001801a 0x9560068a848497)) (q (w 0x2efa01bc00d006d 0x342064289801a 0x676006819c8527 0x139214bc00d0e81) (w 0x3410742cf801a 0x41c10180f6801b 0x109421587ef0966 0x1d9c13e82770d9e)))))) (q (q (q (q (q (w 0x15bc0e086db100e 0x183432582f904ea 0xd2404486430c72 0x19bc37988530396) (w 0x1c943fc82c505c2 0x1d2207bc5470ab2 0x10ec40980f71046 0x17dc13140f78be2)) (q (w 0x41c19981cb888e 0x151c037420f8ece 0x14b437981611012 0x134c10d84b30866) (w 0xc9c083833304be 0x9f40a380bd07ea 0x18c43018767100e 0x39c4a484470bee))) (q (q (w 0xebc1f6863480df 0x18610b8060828f 0x4b405481470c89 0x10cc379406180c2) (w 0x4b636781610153 0x10cc317837f1439 0x1b3c408828d0f46 0x4b620e841f025a)) (q (w 0x12ba037c03100dd 0x10845e3412d825a 0x9a20a3c7ed0466 0xf9427d4233806a) (w 0xd4412581d909fa 0xbac4d388a9069e 0x116c2ac83990ff2 0x8cc07b81f11026)))) (q (q (q (w 0x191458b833b068a 0x1ef40a387ed0fbe 0xfd41f883b30046 0x1b3a07bc061025a) (w 0x3dc24d806f10da 0x71c054406f87ea 0x1fb4030806f07f2 0x83a037c12d028e)) (q (w 0x2a633a806f017a 0x1fb40cc80d30d9d 0x1843ef87250ff2 0x41c3b3806f017a) (w 0x18401189d30f7a 0x18603780e50152 0x2af2037c49d0125 0x1640b640938162))) (q (q (w 0x2a63e386f680b3 0x26c08683371101 0x238204dc7af016a 0x7ea058c3c313b2) (w 0x220205ac20900d6 0x8bc2e786b71176 0x144533837c81ef 0xb0c0f688fb0922)) (q (w 0x14607b822f0f5e 0x48c44083c71299 0x1c4a028c051024e 0x18ec16886890a32) (w 0x1b7a07bc2830182 0x2062096c1270226 0x12b20a3c6d5051a 0x11c157416d80ce))))) (q (q (q (q (w 0x28e40444047855a 0x182c311863f0352 0x245c13240898c06 0x21e42f481a500d2) (w 0x86c15c810701ce 0x73c34985290e02 0x18dc0bf830d0306 0xfcc10586448353)) (q (w 0x41c31b81cf034a 0x1c5c4b285be8467 0x7ec0348a5d141e 0xc3438786450416) (w 0x1a2431586370616 0x8cc3ab8339111a 0x73c0bf81a9020e 0x7ec5dd869a8353))) (q (q (w 0x2234387820b016a 0x7bc0f586450672 0x73c0d4810703b6 0xb3c30840b582fe) (w 0xb2c21e41a985ae 0x24dc08281170c9a 0xc3452e8705039e 0x1d9a0edc17f0616)) (q (w 0x4c05a41eb8b9a 0x8ce13a874e83df 0x91e12982470a5d 0x1c6a125c7371051) (w 0xa945398ac3030e 0x8c25642838af2 0xb3e49b85f88573 0xb7620a83430129)))) (q (q (q (w 0x10f40e881d3006d 0xde22385bd055e 0x1bca157c5e704c5 0xb52063c6f9018e) (w 0x85c01142e18942 0xe64294421780ee 0xf5a17fc1830286 0x15a2180c1830302)) (q (w 0x5c43f94303883e 0x9340a143058d5e 0x1d7a0a1c3990b1e 0x1fac21c87ed0742) (w 0x1de435182cd0412 0x1a458483050286 0x118c0838157020a 0x1d439f842101c6))) (q (q (w 0xe421c87ea8287 0x1c29381f4849b 0x9c406a827301f2 0x85c24d8b09049a) (w 0x1cfc01580690006 0xeec08386a30412 0x7f40b88144842f 0x24fc22385eb00d2)) (q (w 0x24c0fa424d820e 0x3e400385270752 0x9cc58485c30936 0x85c126827101aa) (w 0x1cfc23184210286 0x8403a80050606 0x1e07181570056 0x15040a783730b21)))))))) (q (q (q (q (q (q (q (w 0xa44171823101fa 0x107c39f81430166 0x63c128842302c6 0x1d40718009000e) (w 0x1ffc1fb40078042 0x1c0ad409387ea 0xfc256400781c6 0x15e415c83948167)) (q (w 0x1aac0ab40d5800e 0x3e607183ef0956 0x106c00483250959 0x1d41ca802d01f2) (w 0x38c0ad83bb000e 0x27206ac0d5005b 0xe5406a848d007e 0x38c003802d0af2))) (q (q (w 0x2cc25740078012 0x55c0698afb017e 0xe407a81e4805b 0x47c1aa81830c9a) (w 0xb40828129022e 0x118a016ca71000e 0x1c38d816f16ae 0xe5201fc02d14e2)) (q (w 0xd2c03e409d975e 0xfc20b809c8167 0xe5c38d403f805a 0x1cfc069815500e6) (w 0x29c4003803f0fa6 0xe5c486403f805a 0xb401f8129022e 0x29fa016c00714e2)))) (q (q (q (w 0x4c405280d3000e 0x34c0ab87d3005a 0x1cc0ad403f8fa6 0x1cfc069803f013b) (w 0x356125803f8fa6 0x3d6069806f1511 0x10644d483ab0295 0x3e607a8007049e)) (q (w 0x3e408fc06f1515 0xfc28580d5005a 0x2040e2804081ab 0x44c05b404180fa) (w 0x19c341804080fb 0x1cc02d807d0046 0x16e00380d301ea 0x52203ec02d023d))) (q (q (w 0xb8417f40818222 0x2c5a05bc64f0cce 0xec00380b7084a 0x60c38b83190c4e) (w 0x3c40c481810316 0x2ec40318081062a 0x204016814b000e 0xee4d2800700c6)) (q (w 0x1cdc0c180b509f5 0x1f401d835b06de 0x35402d8bb1000e 0x160201dc03f005a) (w 0x432031c7050102 0xedc03ec8c712ae 0xd840d34081805a 0x11e44d3865904f2))))) (q (q (q (q (w 0x87404d845b059a 0x180c2fb825f06be 0xa840d28631088e 0x40c2bd863704ea) (w 0x3c40b183470732 0x8b403e810d0316 0x1bc0838081118e 0x1cdc38b818302e6)) (q (w 0x189c01c802d000e 0x1e4066406f9762 0x1c142c08063146e 0x16c5d8800700de) (w 0xec01f802d01aa 0x44400880cc80c7 0x121c03380810026 0x16c01d80630046))) (q (q (w 0x92c06a803f005a 0x1cdc14a4011807e 0xe540698bef000e 0x124a008c03f0022) (w 0x1a6c46381b302d6 0x1c1ec830d001e 0x44c02f82dc8077 0x107c09b8065083e)) (q (w 0x1c23f87370962 0x12bc20f82e6807f 0x16c01f821880b7 0x1be201dc0110076) (w 0x1b7c0b086f707a6 0xdfc25684550686 0x220201fc41d0026 0x58415a864d173a)))) (q (q (q (w 0xfc5f1864f112a 0x12bc1fc841d0572 0xb41bd84ff000e 0x102016c03b0022) (w 0x12bc20d819100ba 0x1cc007800706f6 0x46008803b005a 0xeda016c0a10c89)) (q (w 0x8c255403b814a 0x10cc15a8192807f 0x2141fc864f112a 0x12bc4bc828f0902) (w 0x1c568837b095a 0xb9a02dc01114e6 0x61c0ab80d30202 0x4402d800f024e))) (q (q (w 0xa0c0bc815680b7 0x1c3e9873f01a6 0x92a003c05b0022 0x1084184839502de) (w 0x1e008805b000e 0x72a008c2cf1265 0x1ec4535405b84fa 0x17613a857310ce)) (q (w 0x39a02fc5070b3d 0xab2031c1ad0b6e 0x16bc27181d104b6 0x9dc178819d00da) (w 0x1962f582f504f6 0x19e1d880dd07e1 0x146a036c2cd0739 0x69432982650436)))))) (q (q (q (q (q (w 0x1d741d2876480df 0x90423d40798eb2 0x39c060889d0103 0x5d40ff407980f2) (w 0x4d41b8408582ee 0xe2c22487c08137 0x12dc0f38648814b 0x2de14681b0816b)) (q (w 0x33625f84c10a29 0x16d406ac293052d 0x178a07ac383050a 0x29440840f98276) (w 0x19fc39240a58892 0xf9c3e1410182ea 0x78c0f48340821b 0x446143828b05de))) (q (q (w 0x1b3c36486b30d9a 0x1bb4088411f851a 0x1762098c5050dae 0xdda09ac4430222) (w 0x4de344862508ba 0x50e3f5815f0d99 0x526367828d0429 0xf0a0a7c2270475)) (q (w 0x13042b1416387f2 0x84417e41738986 0x65c0f8419384f6 0xac42b6405f80be) (w 0x6761d78547036e 0x9d4162831d0f49 0x1720d3c5d90886 0x24c4267827d09aa)))) (q (q (q (w 0x21e40ba817b0e42 0x12320bac0e71292 0x3dc35d41ad884a 0x2d60bd80b48363) (w 0x1dca0bdc38b16c5 0x59c3bf87770b7e 0x1c400085c082cf 0x4a41ac84508003)) (q (w 0x1bc19e40718016 0x1f2c3e680b5018a 0x17dc0d2832d0ca6 0x6ce0738949088e) (w 0x148a0dbc4650fa1 0xc4c37b41c5896a 0x78e3b8815e8397 0x246207bc40901ed))) (q (q (w 0x14cc2d041e58e7a 0x1e145e1877283cf 0x2d20fac7810efe 0x177c3784211818a) (w 0x86619086f0842f 0x6843ba81b10f09 0x2400781ee8363 0x546003815083df)) (q (w 0x84632987cb0421 0xad2074c00701d1 0x3ec3c0421d907a 0x9a2113c7790efe) (w 0x118c09e422d84b2 0x2f41168107034a 0x17dc42d827f05a2 0x79a09ec221088e))))) (q (q (q (q (w 0x41c0ab88f5020a 0x216c09e822d02a2 0xbac16885f7017a 0x9fc2458221088e) (w 0x41a09ec81f04b2 0x89c0a881e78882 0x96433887850f02 0x74410281f8844f)) (q (w 0x135c22380630bd6 0xf0419a4063834a 0x174433286170a86 0x1c8416482c70baa) (w 0x3ec26f84e104f2 0x1fb207dc4bf0802 0x1c643f387eb00c6 0x3ee1c580fa80c7))) (q (q (w 0x1ef410787cd0421 0x252407d88070666 0xb5431586030bee 0x18c422380e70906) (w 0x9fc12c82270d12 0x5442bb80fb8802 0x7e609e8107045a 0x5440fc80630ef1)) (q (w 0x18e083813d045a 0x25243e680b50ca5 0x2d622380e70bee 0x164a031c063103d) (w 0x9fc113862f059a 0x31409d413d80c6 0x83c0c287cd0f96 0x1c9440383330f7a)))) (q (q (q (w 0x14fc13c8203040e 0x41c07d82cd0cb2 0x100420882d50ed2 0x4f413f815104b2) (w 0x19b4301822700c6 0x3ee22385f70c62 0xb3429e853f0019 0x1fcc3398389070a)) (q (w 0x1c643f387ed0f6a 0x196c336867901f6 0x96411386310c06 0x1f34032400d80c6) (w 0x36006881e80c7 0x17a2032c4b71231 0x414155815500d2 0x314103803701f7))) (q (q (w 0x98c1a9825f017a 0x85201bc4470bee 0x345ce827f0882 0x79c0e4413b820e) (w 0x4ec12c86310c06 0x4f60b081428277 0x50e11081e30361 0x57c25781630d9d)) (q (w 0x3cc22385f70242 0x9640d2825f0286 0x17dc09d8151000e 0x34083827f088e) (w 0x162c1fc882c8243 0x1bc416284a90902 0x1e7c403813d04f2 0x18c4301827f0242))))))) (q (q (q (q (w 0x41c006813b093a 0x1e1c29b87ba8243 0xf6c485880c827b 0x24c41108261034a) (w 0x18c43368411027a 0x39c33184470bee 0x2d413c87bc827b 0x3ec05581d3054e)) (q (w 0x98c05e80c503ea 0x18c430181a504be 0x39c4a484470bee 0x484083827f027a) (w 0x2032055c13b02a2 0x2ac3bf880716f6 0x484318860304fe 0x2e7437b40ab820e))) (q (q (w 0x2d631886030cee 0x1eac05a815f121d 0x2d45ce8096816b 0x360558785001a) (w 0x99448c8221096d 0x175c11e80c5003a 0x74c0a884e30f9a 0x19fc1f3827903fa)) (q (w 0xb340838b710416 0x17dc4a4800d1032 0x111c07386030bd6 0x1cb43c282590c62) (w 0x2ac408880b1002 0x15c450982b0801b 0x67401140978ae6 0x31412a402380be)))) (q (q (q (w 0x213c13287cd02ee 0x1141cd405f834a 0x1c0c3bf8439109e 0x17c39086188157) (w 0x8fc05582210592 0x82c22181930bb2 0x17dc2f586310c06 0x17e0738663088e)) (q (w 0xb1413a82d90e91 0x147a05ac4430bb2 0x174a07dc4c3097a 0x206c055865502ea) (w 0x145426081e906ca 0x15dc12c805d09aa 0x111c2f586310cb6 0x1eda02ec23f0416))) (q (q (w 0x17c25f87f5161e 0x64c2ec805d003e 0x156412c83110886 0x252431886030aee) (w 0x109404b405d81ce 0x4ee062823c8243 0x1b3c090801f0f9a 0x138c3e5827504fa)) (q (w 0x1ef40f5893104ca 0x1fe440387810666 0x17ac12c805d0e4a 0x39c33184470bee) (w 0xbb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,23575307942155871548686342),(3,1761313),(6,16644522039),(8,66196621566119241565003914),(10,657604719695413264),(13,411078048925814595148352666896638757109794),(15,14362787926),(17,1139547609352388722),(18,1368201),(22,9262121072),(23,1121499123834781831),(24,896319142465953906),(25,5111721883150993265638458010484783),(26,136351723864161),(27,2089335803480329581371744435167270),(28,12214255649),(29,981901281160552563),(30,123707273224246),(31,1013429777423065202),(32,7379382256351304581254),(35,1414163272303001611),(40,1135009922716500082),(43,13624287371),(44,8080520683831348519046),(45,30239120105494),(46,626472923775652507543262322720),(47,30907066217930517067365838628782989344),(48,118210050277488),(49,39555389699230481628396695913810458646689918238753),(50,108211921663780484565884975),(51,120411020517523),(54,562982392705581081),(55,7261870192064704909931283600498710),(56,120410885677171),(60,8043600134497370824729),(62,968390482211733654),(63,8154384215269987958920),(64,12618554794363924963350),(65,837701420286599200),(66,166029410197518),(68,794823699591872109683300106262),(71,359),(72,15034138710),(73,8043748798918967836787),(74,8117522241875204046988),(75,111834825765797635378012210),(76,116560246309013),(77,7708172341678216737237175869120541),(78,10067517579),(80,1204336),(82,12987624773931600896032),(84,1116978479695863836),(85,50182129616673299528712787909398618152),(86,9664167968),(87,1121516168345706647),(88,886430053425704782943010357286),(89,977391629789937804),(90,5132066188548495231361296139411488),(91,1441218405171699737),(92,65289816381322892860866696),(93,10268860528),(95,107212853936161),(99,1135043456009134108),(101,1558296054712647754),(102,202317723639856),(106,8276094665860160089348510792810521),(107,1540279456911376406),(108,1139531116342124698),(111,14429905043),(115,420),(116,819739804778512417),(120,873791246241448070),(121,107214867447922),(122,479138343840596640478122039811007288967193),(123,544998782669348889),(124,1346594981489491974),(125,203417369485362),(127,71284395073523871631597069622498222102),(128,166029410254883),(131,46),(133,819734300240240682),(134,9297667962792420171808),(136,7464233779847732961749695644246050),(140,118207835938951),(141,102816619348115),(142,2028456387322359838346022978994186),(143,13577488253571431899193),(146,106393515609148617009143896),(150,138548868112445),(152,7464387294991111179967852584575004),(154,7464233779847732961749694704533536),(155,3579078221298399395855),(156,1540278906820018198),(157,117571245938708185448857610),(159,977381185167450166),(160,1008924524165546080),(162,819734300173066256),(163,1135043455740772409),(164,6862891440532827799584),(165,8043748772530420236403),(166,1666451723256750181),(167,824258247879999602),(168,704545),(169,84672462856327),(175,139103321997465),(179,8043618148895812960278),(180,1116978479159509025),(182,1139534410984349729),(185,208915598712892),(188,842258351462817825),(189,819717261098344487),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,10335953035),(196,873793445264703622),(197,873797843311214726),(198,986406528444670087),(200,1013429227600052418),(201,1441214006856851488),(202,1121520016837673154),(203,1121515618656944322),(204,2028481148238765635688335702958102),(206,9335174018015201607794),(207,1116995522328051832),(208,14362820694),(211,5132066182500545354543517896400928),(212,37782621648639761320222746),(213,129755929460851),(214,9187464955233519714418),(217,34458186280152717897162799),(218,76471457997162163891142791),(219,14020088505352818483229),(220,106393737249334766234435696),(221,101167352135857),(222,102816619053134),(223,792718756300308619),(225,1558295504352788506),(226,13652184952041921724466),(227,981838050986557469),(229,931005868699490840600908587036),(230,68722698223645),(234,1342104577746755594),(237,986382336437338246),(238,139104932864194),(240,901317066687058524539715936288),(242,108202993390106465603608623),(246,842273745968218226),(247,1597611),(248,1139547609688113266),(251,4169216388078565064718),(262,747783488887439358040958427174),(263,100063074779158),(267,5755947163629810049083),(268,1121520015293333532),(270,8301597849650891300920),(271,1121520017106231398),(273,102814740168732),(274,1121499123834839191),(277,102816485367922),(279,102816619585650),(281,12415533088),(282,981863889644036125),(283,819754100241612915),(284,837768498751094899),(286,1751918947952836614),(288,517963990832963606),(289,129361814882669232803545114),(290,13355786374),(291,115461137539186),(292,1139547610090487922),(298,411077715827796721407849408258558233034758),(299,1116992768380887072),(308,16644489248),(316,1441214007192518703),(320,1116992773615460380),(324,14942272559708702466054),(333,3579082729847909646368),(334,1121512317907263602),(340,33798608172834084725638241804165918409936328777762),(343,1364621477110136854),(345,102264245985338),(347,1139547609620979900),(360,30790016974870),(361,15089999657227509891106),(365,1139535512979595432),(370,8338910223695779127410),(371,85772108693537),(372,837755302798901281),(373,416),(377,1008923974476439630),(379,175925887434800),(380,175925887434784),(381,175925887369248),(382,175925618933792),(384,623996740358795194363834056818),(388,123155503128600),(392,11806425144171730042905),(395,139104597319885),(397,986406526230118514),(398,76473745442975696809074802),(400,136904298741917),(401,123708078530713),(404,16617195862012337906097615151594356742),(405,138548934721597),(409,100063074705447),(412,424),(414,47834259308566),(415,842274297670189170),(422,8596867365216134987910),(427,9335065930523223466099),(429,121510666264714),(430,940939013525403965817992208413),(433,1558295504352813130),(435,123709756555417),(436,1360166259886702606),(437,136904298946754),(444,8043618186283839611018),(451,2332724721747644911244232848785414),(454,68723436568618),(458,123155504037921),(462,32989040082969),(466,4243215057748501389391),(470,9298280510623979987059),(471,120410953375858),(476,963886882650996851),(479,824256598410469415),(482,12683968544),(483,842273745229897842),(484,1121520016904872050),(485,121510397894811),(487,136903627808882),(488,13577348635934797389871),(494,9150458859502760444038),(495,9664135200),(496,990912328974688403),(497,32989308665882),(499,563012079788089376),(500,1032495794575179479080858001434),(517,74961665777190732219211823),(519,1121496924475826326),(521,139101241565341),(528,118210050629785),(531,12765664863547799822362),(537,12550643862),(540,463901001410535438),(544,544997681010171936),(545,62126433886240),(546,517946946456313882),(547,432),(552,8080637785666051260531),(556,1121499123901980838),(560,58639839069354975732777094),(564,83572548304929),(568,136904298913987),(570,127243907139973097386860582),(572,68726725247035),(581,15033909306),(582,986407080079573106),(583,30789479956497),(584,873798944500670602),(587,12618090910408166268998),(588,463919145969901590),(593,819738702582046743),(594,8264961083723387428887),(595,139104932520117),(602,23757373539),(604,846825948315481241548315213846),(620,130872972157180921396854798),(625,7870322672225898957079418149060642),(627,138554371571884),(629,123709756645530),(639,123709487775768),(641,33853944681719847509622818),(642,102265051283517),(645,10537279627),(647,1121520014756102168),(648,118211594109078),(650,1657386792527921200),(651,950359589014364275),(654,4543636121564092401994488598618144),(656,702640715096104976),(661,134155586912370),(663,134154512908402),(675,139104933027954),(676,11806479219253095694365),(677,1121511768487010418),(678,1139540463198052466),(679,846779544618819726),(680,626472923775778648473661251736),(681,79172353777679),(683,102814740168816),(687,2213825487468602114080),(688,7158178972145177116786),(691,100617260548239),(698,1121523865061097589),(700,14429593735),(702,1017928977057505394),(703,842273745968128114),(707,14765744267),(713,16913268860),(715,1558361475721682970),(716,68723436552224),(717,842273196212314227),(718,1116994972370288697),(719,1139547610761887858),(720,517964540790104090),(722,968354193495605302),(724,842273746773524594),(727,14315123789751604543522),(730,15089887040847405711394),(732,299615645461810701747874029590),(734,3547451),(735,103367400792108542871592982),(737,837770147146031219),(738,1139513521673158810),(739,981870490875019297),(740,3186971),(747,3187043),(748,62126165450784),(751,563012631691485213),(757,3547439),(758,118209782169742),(759,3383607),(761,6863013036624933077107),(763,3547447),(765,3416379),(766,1139547610090717298),(772,106665245892762),(774,3547457),(775,63779392602162),(776,4026925088),(777,83572548313112),(778,2213825487468602064910),(780,503638508511097501600358499547805483597858),(786,3514715),(787,118209782194321),(789,3514711),(790,835681),(791,4026990624),(792,413),(798,9298167921727169224736),(799,3514721),(800,9335174021861613166706),(802,80273610948720),(805,3383655),(808,2029358041783033077782),(809,108202661326189092844003375),(812,1441220604195176496),(814,3481969),(815,32438814482449),(816,6863013036624933150835),(817,3449203),(826,136351656575033),(829,106665245892765),(830,1139547610761617589),(831,1360149213027319846),(832,139100771664029),(835,103911432511520),(836,428),(838,1008923974476628057),(840,8338910223695174844530),(843,8264798946442770391065),(848,1441220604195176480),(858,684627416971264024),(879,138550948626493),(883,1441214007192444960),(890,972895730300936330),(899,124806851911818),(900,1139547610761625714),(904,1499283),(909,1008886590141939808),(913,9150269661034846740512),(915,36574175471422334782791712),(917,819738701575340080),(920,9298275974030614200352),(927,123155772473377),(929,138554371711148),(930,16912449633),(931,118209782366265),(934,1139547609419415666),(935,3758489632),(936,6863017558368784285811),(954,9150548933144977547322),(961,1139547609419292786),(978,85767141957691),(979,2213825487468333629454),(991,7158165463546593362034),(996,108203325476538537428508710),(997,3800385095994014294027),(998,11437373171306787553299),(1001,123155772538913),(1002,85769490497553),(1008,1139513522344271986),(1012,6936818044912748806259),(1019,96723215973965194959642656),(1022,6899902032168378056819),(1028,11807051200045875847200),(1035,303),(1038,321),(1039,16644833400),(1042,1117015860474355808),(1045,3449209),(1048,3383599),(1054,15100256345),(1063,11142297321521979711530),(1064,1441214006924009504),(1065,981870488190722141),(1071,981886983818403975),(1074,16980386011),(1077,16711950489),(1084,3449143),(1089,837755852756664378),(1094,3481903),(1098,136351656902713),(1102,3449175),(1103,1835110),(1108,3416445),(1109,1117015865104793657),(1114,12550611091),(1117,12550815883),(1119,120409073827982),(1120,986407080079843475),(1121,7932924192900087103622),(1122,102814740168794),(1134,102265051201597),(1146,981884780365078567),(1147,139104932790485),(1157,13651153631026661179442),(1164,13208332681418425950255),(1166,14161232019),(1172,1445686270402904086),(1176,11437499272096421175334),(1177,120409074057386),(1183,9664077871),(1184,12282183827),(1188,3449191),(1189,14429905050),(1196,1116992772810154000),(1203,12349530259),(1212,16711950551),(1220,139104060383445),(1226,1261591),(1228,139102919434394),(1238,120409141239986),(1246,84672462856331),(1265,101167352160434),(1274,1843289),(1275,1843293),(1277,120960977617101),(1287,13087727702),(1295,139102986395821),(1306,12618090910408166268950),(1310,12282175630),(1317,12214607926),(1326,120410617757883),(1329,981904030141407378),(1332,842273196279382070),(1337,14429937811),(1340,873796744135131270),(1342,118211594076303),(1343,118211594076294),(1355,7158165463545855164550),(1357,1008906378531954727),(1360,1360169554059583526),(1364,123157785485370),(1366,26106282083),(1368,1008892086827352125),(1369,9298167905235635920957),(1371,12282183833),(1372,12282388627),(1374,995415378779332754),(1375,7516987409),(1376,16643981329),(1377,1008891537675518010),(1380,85769491062812),(1383,1835152),(1384,968374534997622918),(1386,968374534997680271),(1388,13356040359),(1389,12617998475),(1394,1135030815786868892),(1396,9150548930945954291766),(1398,1117015867252736089),(1400,6752183951195412414550),(1403,968376736503939206),(1404,8560298174177856389209),(1405,15101288605),(1409,10268844167),(1410,1008925627905581208),(1415,108202698242195238399959087),(1417,963853890657984601),(1418,138546787311687),(1420,101167351849095),(1421,12282208403),(1423,136349106503793),(1424,15033311334),(1428,14429913271),(1430,103366643605651),(1434,138548129792113),(1440,120410617634955),(1448,1121521114201645228),(1457,100060793004071),(1459,136905641173177),(1460,67707889381477186628796509),(1464,1116992771199459367),(1477,34154183771167204275593238),(1479,1441218407722090521),(1482,6863017558368784269427),(1486,16980385949),(1495,14698029195),(1502,657601420891922529),(1506,16912613500),(1515,968389380955103382),(1516,16644178040),(1518,12282110087),(1521,118209782104209),(1523,981886983818363026),(1525,14698340499),(1531,7158178974346951868550),(1533,123155101335686),(1534,1117015867252408409),(1537,36574175471422334178689049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2d416285070e11 0x79440340b58886 0x8c00f80b50243 0x17412480f30966) (w 0x41c073894904b2 0x23407c405d801a 0x640bb81df03aa 0x24c412f8263008a)) (q (w 0x2360d28439109e 0xb2449882c70551 0x2343bf87210442 0x186205ac20b04f2) (w 0x9e207cc2ad03a2 0x16ba046c20b011a 0x74407d82650276 0x9dc55482210f9a))) (q (q (w 0x1140bb808d04f6 0x82c0d28439109e 0x9ec13b80f88277 0x1fd411080b505e2) (w 0x156409d877f0e42 0x3e60a88577001a 0xccc3de80631261 0x1c943fc878100c7)) (q (w 0x18c4301825901f2 0x111c2de85f70bd6 0x54408380e70cc6 0x5c400040f980ba) (w 0x1c3419880450f9a 0x10e442787730f6a 0x17ac0d286531232 0x39c4a484470bee)))) (q (q (q (w 0x82c590804582a2 0x3412c82490966 0x3e412484b30242 0x39c4a4805d02a2) (w 0x1760068259020e 0x110c0c982770155 0x1dec3c080830416 0x111c2f586310c06)) (q (w 0x7c20e80968107 0x9642ec805f04ea 0x39c33180fb0ab2 0x25c3d181dc812f) (w 0x1742bb80830442 0x77204bc00d020e 0x2ae006805d0ee2 0x1f3413280190479))) (q (q (w 0x18642d781a50872 0x11c156817703a2 0x2d4178827b04ee 0x88407d81510416) (w 0x6439280628033 0x544055822101f6 0x15dc2ac8259012e 0x17dc2f586310c06)) (q (w 0x39c33184470b7a 0x772031c00d020e 0x96402e806301e6 0x13542ba405d801a) (w 0xc9c1cc84d10c1e 0x99405e83f507e2 0x39c4a484470bee 0x1b540d2801f084a))))) (q (q (q (q (w 0xc4413a880d00be 0x156412c85d907ce 0x198c07d86310c06 0x43a02fc22101ce) (w 0x22c23c81b708b6 0x81c13b85c90a06 0xe0c3e584450406 0x166435084e304ca)) (q (w 0x201c19987bd059a 0x3ec02f88130e4a 0x19e42f585f70cc6 0x111c07382210c06) (w 0x41c31e80830c62 0x18e02e800d04b2 0x18c430180191025 0x111c2de85f70bd6))) (q (q (w 0x71200cc0e70cc6 0x16bc11e86490746 0x9dc0d281a30b6a 0x2654168826504f6) (w 0x11c0bb81d1020a 0x64166838d088a 0x198c245822101f6 0x111c07385f70b7a)) (q (w 0x15640318151020e 0x143a031c05d001a 0x11c11e409784fa 0x138c13287cd018a) (w 0xccc00f82cd0d42 0x17c4bc88130e4a 0x17ac318860304b2 0x3ec22385bd0bee)))) (q (q (q (w 0x39c33180830442 0x34083806300ba 0x1e0404b808c808f 0x17ac31886030efe) (w 0x23d202fc4470bee 0xa2421884ab043e 0x6940d181850d9a 0x99413e827b04ee)) (q (w 0x744082899505a2 0xb341c6844502ee 0x17c11080fb0032 0x39c2fb8663008e) (w 0x9640318107088e 0x6602e800d0ab2 0x6cc00f80d30359 0x1b440387bd0d9e))) (q (q (w 0x96402e859307ce 0x3408380830032 0x116c2818478808f 0x80c10382770706) (w 0x1a8439287bd0fbe 0x11c3a283e70b32 0x18f431886030106 0x1b3a023c05d020e)) (q (w 0x1b7c221839d06ce 0x964079805d15f6 0x17e00c8047020e 0x1f0c0d983c9003d) (w 0x18e0838259101a 0x1b3c2ef83230de5 0x18c1f3806d0fbe 0x11c083808300be)))))) (q (q (q (q (q (w 0x96400680f300ba 0x6cc3e140478032 0x2ab4022405f901a 0xdc38682f509c6) (w 0x111c2f581a50366 0x122c02f82cd02e6 0x640238151020e 0x227c318867900ba)) (q (w 0x175c00e8064808b 0x5dc0e984e30002 0xdc17a884f0872 0x17ac0a881a50f9a) (w 0x39c4a484470bee 0xba2000c1510366 0x3cc023832110d6 0x64006804504b2))) (q (q (w 0x40b286e4803b 0x1b32000c1510366 0x1bc425581610862 0x41c57d8001043e) (w 0x9640798320806f 0x18e0068019008a 0x18c00082170fb9 0x17c1668173006e)) (q (w 0x18c433c8107003a 0x11c0a8801900ba 0x1aba000c00d008a 0x1ba2006c6f902ca) (w 0x82c28a4019846a 0xde08687bc803b 0xc3c18581ef09f5 0x11e1098610808b)))) (q (q (q (w 0x36202ec1770201 0x1baa02fc2b70772 0xb14165838b063a 0x176422181a704ea) (w 0x1e8c22087aa80c7 0x1b65ce82e680cb 0x5ac36a408382be 0x584379408d8d5e)) (q (w 0xf9c09a40978d9e 0x1de43f687e70fd6 0x17ac02e86310cb6 0x66c2e140ab888e) (w 0x17641df867e816b 0x1fac576851c81b3 0x220c17440f38fda 0x1c6c28586ea81f3))) (q (q (w 0xd940f040fb872a 0x12d428f855d003a 0x16d415386490cae 0x196c2f586630036) (w 0xb1c164828b0c06 0x1764318844701ce 0x1f4a00dc20b0886 0xb2c2214101947a)) (q (w 0x1852086c03d0dba 0x4343b3410f858a 0x292a086c0010ea6 0x1a3424c41218002) (w 0x44209dc0bd01a2 0xe6440f862d1216 0x39c331844317ae 0x196c06687470436))))) (q (q (q (q (w 0x17ac02e820b0c62 0x3942ec8275088e 0x1b7a09ec1070242 0x2b642538093022e) (w 0x28c11c818f01ca 0x1a4138826f0bda 0x176422184d904ea 0x39408384470416)) (q (w 0x2b3a049c13d0242 0x41c39180a39606 0x4f61c58121006a 0x142c57c805f01fd) (w 0x5f405e80d10226 0x2e5413781c1035e 0x129c58d82390ea2 0x1dcc3c580370f4a))) (q (q (w 0xb142ec82750d12 0xe2c0d081070886 0x17e0908093027a 0x17c050866102b5) (w 0x1362049c12101ca 0x3940348ad5127e 0x4ec5ee85f281ff 0x2844038abf0d52)) (q (w 0x17c04981a10f7a 0x44400d405f8242 0x17641f387190fce 0x6e22186310cb6) (w 0x3c40cd850b0419 0x129c3a88b95035e 0x2c6c3da87ed0f2e 0x6c3f880010ebe)))) (q (q (q (w 0x17ac13a82cb0dd6 0x18f422385d90886 0x41c02f87790fda 0xe2c391401b8002) (w 0x1b7c22a829a80bf 0x1f41fc811713f6 0x6741d7848d0636 0xf3c1ec8a0f01ca)) (q (w 0x1e2c03180368127 0x4f41c5801b0ee6 0x154c26c4037820e 0x1d9c0708bdd127e) (w 0x1d9c01a84470002 0x3c601b81070002 0x24fc013807f13f5 0x29fc53e807d0402))) (q (q (w 0x41c1d7809307ee 0x401b876701ca 0x9e078801b079e 0x90c53f86250b2d) (w 0x1bcc2f6810910be 0x116c567862715aa 0xb3407280a10fbe 0x1d9c07880231026)) (q (w 0x1e0400d87a30002 0x26f2013c027006e 0x2f743b3407d8252 0xdc55f86a90002) (w 0x1fc04e864480ff 0x68409d8abf0d52 0x1ef40508807004e 0x9e00080370ece))))))) (q (q (q (q (q (q (w 0x9c3f880ab020d 0x6c031863c806f 0x9c3f687970ef2 0x11a00dc037020e) (w 0x41a013c69d0f4a 0xf7201bc01b021a 0x11e5f58baf17ba 0x1dfc2ce87750e4d)) (q (w 0xb2c05440638f0a 0x18e03184430bb2 0x28f403181491021 0xf745f180730a16) (w 0x41c01b8bdd0e22 0xf9c5ce8bc480c7 0x9a03fc01b020e 0x1fc013c68f071e))) (q (q (w 0x41c22182b30596 0x19745ce813080ff 0x1d3c056865f1026 0x204435485990672) (w 0x24fc03f8781100e 0x18e083801b00c6 0xc8422181dd0dbd 0x1cc10081be80ff)) (q (w 0x14143228611030e 0xc845ee871100fe 0x18c01b81070036 0xb2c1908026806f) (w 0xdc056801b0566 0x2e74409402780c6 0x1e04282859900c7 0xdc49f80ad004e)))) (q (q (q (w 0x1b8a013c1070036 0x1ebc22182cb173a 0x9c3b887a307ce 0x1b3a00dc01b020e) (w 0x1cc3798a3d016e 0x34425c40278a16 0xf742f98071017a 0xe40a880070e22)) (q (w 0x142c08040378002 0x2f7438883dd00e6 0x2b3c000801b0072 0x24e0af816c80ff) (w 0x28f4027871107b9 0x171a04ecbdd156e 0x142c0e5816706ba 0x17cc1ee8b15017a))) (q (q (w 0x2743888047006e 0x20ac2fd88a90126 0x39c175862b0c4a 0xe45ee81510d12) (w 0xde03f80010036 0x14ac27d85830959 0x153405984368127 0x12bc531809309d2)) (q (w 0x1540268057008e 0xf740398a3d030e 0x9403d404797ba 0x9d410d81bb04da) (w 0x11c096827907c6 0x41407c86310c06 0x1cc0c3804d147a 0x1c01b871107ba))))) (q (q (q (q (w 0x400d803917ba 0x1da012c07f020e 0x1a40278369016a 0x6c01c8ab7147a) (w 0xa3430940378002 0xdc0468659008f 0x223430182b3163e 0x6c04183390c62)) (q (w 0x1fc0838025127e 0x3445ce8be6806f 0xe4388886500da 0x2cd202ac0010036) (w 0x18c430182b30cb2 0xc0458c827500af 0x2adc51e814f009e 0x401c871101a2))) (q (q (w 0x15c0238b1e80db 0x6c01b805500da 0x1fc0838025127e 0x191440e8026804b) (w 0x284408878117ba 0x9e000801b0072 0x180c13a865900c5 0x1914015863104e2)) (q (w 0x59402787ed0de6 0x34455b8a3d02e2 0x41c23486a9127e 0xe40508781004e) (w 0x9601280010036 0x28f44b3804f152d 0x3ea013c299156e 0x1f4c0998b1b02de)))) (q (q (q (w 0xde5ee80270612 0x34451e86610f7d 0x2c6c55b81130532 0xe401b873f072a) (w 0x20f42d040478002 0x41405e85c70482 0x2a5c039818702b6 0xc841b5815112ce)) (q (w 0x945ee8027008e 0x15600d80010072 0x171c3d285bf11b9 0x17cc13c80bd05d2) (w 0x401c8bdd0e22 0x18c430186890c56 0x15413a810702a2 0x9c023832106d6))) (q (q (w 0x401c802517ba 0xd342b740558036 0x151c572804080af 0x1cc0c3804d00ae) (w 0xc841b58967152e 0x14ba020cbdd004e 0xde2026c0af04ce 0x1340ab815b009e)) (q (w 0x1c02a804116ce 0x2f74013809706d6 0x11c19080010072 0x11a013c01b004a) (w 0xb9c00d80250642 0x94023802710d6 0xf443cf40258036 0xce432e804509fa)))))) (q (q (q (q (q (w 0x1eac01287a3020e 0x205c0fe4027804a 0x82c13880690336 0xa640688107147a) (w 0x45c236844c8083 0xe9407685be808b 0x3ac06b404782a2 0x17f43d7865901de)) (q (w 0x180c083820b008e 0xcb434486310c56 0x1e2c18781510f3e 0x5bc3cb80450f26) (w 0x10435f830d0616 0xe43b887a3004e 0x2fc012801b0002 0x943d180270082))) (q (q (w 0x6000801b0072 0xf7200dc38301a9 0x96068807d17d6 0xc245ee850b0d2d) (w 0x16fc3664027872a 0x202020c6c10d8a 0x92022c6890c56 0xa9400040259606)) (q (w 0x1361c588aa808f 0x2027c2290001 0x75c00040558456 0x18e0ec800080af) (w 0x2036c5610001 0x4ac000407b825e 0x1fe093800080fb 0x2040c1150001)))) (q (q (q (w 0xaec000408d8246 0x25e15f80008127 0x204ec2c10001 0xb0c00040a9857a) (w 0x2be11780008157 0x2059c2df0001 0x231400040b5916a 0x2fe2be8000816f)) (q (w 0x206ac57f0001 0x287c00040d78b52 0x3b6534800081d7 0x2077c8bf0001) (w 0x182400040f18c82 0x11e0238ac281f3 0x207dc67d0001 0x2d04000410194e6))) (q (q (w 0x43657b80008213 0x2088c54b0001 0x118400041138236 0x45e0cf8000822b) (w 0x208dc2230001 0x155c00041218cf6 0x49e21080008247 0x2094c4330001)) (q (w 0x22ec000412b8fd2 0x4be3408000825b 0x2098cb2d0001 0x2b6c00041338b36) (w 0x4f61f080008277 0x20a1ca5d0001 0xb6c0004149837a 0x55622c8000829f))))) (q (q (q (q (w 0x20afc2250001 0x7b400041638a9e 0x5ae3fe800082cf 0x20b6c9ad0001) (w 0xc40004173878e 0x5d619f80008063 0x20bbc2e50001 0x104c000417d8fc2)) (q (w 0x63e4998000830b 0x202cc0590001 0x2fdc000417982f2 0xbe0178000833b) (w 0x20c6c18d0001 0x6d4000419f8b8a 0x14602880008343 0x2030c0610001))) (q (q (w 0x6a437940018022 0x1c943fc87ed1026 0x68e0e38ac88023 0xee1f888f70075) (w 0x1f4a023c179008d 0x100c03c4027804e 0x109a0bcc04100f3 0x20408280b716d2)) (q (w 0x5e205bc08d00fe 0xbea0bcc0bd019e 0xf436e876d05ae 0x1120d3c81d007b) (w 0x73c04b41a993ea 0x6a400f41ad858a 0x2c435341a9817a 0x86454d40b18d5a)))) (q (q (q (w 0x7ea0d8c107034a 0x4e20d9c339111a 0x1a40d9406f80de 0x6d628984388273) (w 0x64c10580cd04a9 0x18c432d86030886 0x6aa066c4470bd6 0x1d0a0c9c35900c6)) (q (w 0x18c0c9809703e6 0x6aa0dbc58700f6 0x15c075850906b6 0x161404b40eb805e) (w 0x18c2c3807b0326 0x15e02b819e80f7 0xbe2079c0f30fe1 0x80c10380f505a6))) (q (q (w 0x6e30186390036 0x12fc260801d0ff1 0x1fb409a87f0803b 0x3d6318865b0fd6) (w 0x73c0bf813101b1 0x41c22182c50126 0xca41b140d9833a 0x5aa08ec32f023a)) (q (w 0x65c033813582fe 0x19e03e801f031a 0x5640ab802900ed 0x68c18886c6831b) (w 0x266403d80668327 0x110c050406780fa 0x144405380a9058a 0x46409a407b81ba)))))))) (q (q (q (q (q (q (q (w 0x1ee083813300f6 0x3b409183110d69 0x64a053c08d00fe 0x1fb206ec4470c1a) (w 0xfe409f80dd024a 0x18fc05380e30076 0x29e223860d0d12 0x29c58180d30295)) (q (w 0x7c033807b011a 0x1622033c185020e 0xbc2b580b30a12 0x4340778b290076) (w 0x37c0728ad50bda 0xee56780670122 0x157c033c17b1535 0x63c16281cf00f7))) (q (q (w 0x41c1058a790262 0x29e0e7810e8123 0x1e9a059c18f0152 0x82c09582c500ce) (w 0x2cc28b814309ee 0x1a4059804f0416 0x284105809102ba 0x13e0998107026a)) (q (w 0xbe2033c20b00f5 0x1d9c589827d0112 0xb1403387ed0d9e 0x13c407d82370152) (w 0x5ac22880bd039e 0x13c00281531606 0x1601d83d9020e 0x5e40dc8a9b0cfd)))) (q (q (q (w 0x4d40e781531606 0x18ac1ec810702d6 0x111c2f586890c7e 0x58c0e78138809f) (w 0x1b9c03dc2c5012e 0x183402780a10416 0x41c0998005088e 0x1ac2002c1850076)) (q (w 0x2d8c47a8079026e 0x17ac33f81b31536 0x4aa027c20b088e 0x9d402781cf0aa2) (w 0x6e437385d9058a 0x18fc30680b71606 0x1f434484470c4a 0x41c0c28005020a))) (q (q (w 0x16567803b07b2 0x572027c0d90c89 0x1e6096807302be 0x17ac06c80a1009d) (w 0x3840a9404f888e 0x1e60028079009e 0x1a2431280eb016d 0x2b2048c07f00fa)) (q (w 0x13c04bc13b058a 0x13c02b802e809f 0xec002809100f2 0x82c03d8442800b) (w 0x1d40ac402f8142 0xbc0c381348077 0x2b2017c03b020e 0xbc49f810b035a))))) (q (q (q (q (w 0x2acc195402f820e 0x204008c0110886 0x41c017804f820a 0x82c050402f800a) (w 0x1a407284d901fe 0x202202bc4470bda 0x36c58d826f04ea 0x1a426c40799572)) (q (w 0x3840a9815d127e 0x5544f183ac80f7 0x20240ae827502be 0x2fec567850b00e6) (w 0xbc223860d00f2 0x111c03d8107000a 0x2b3a017c02f020e 0x13c017407982a6))) (q (q (w 0x1ac2002c107000a 0x9f436a86cf0a92 0x73c0b5402f9012 0x564034820b0366) (w 0x5c403986a880f7 0xa403d87ed0c8a 0x1faa039c15702b2 0x9f413181a502de)) (q (w 0x17dc03980b50612 0x55c05e8039088e 0x1ee0028073820e 0x1a245818625016d) (w 0x1f4040873f0fa6 0xdc1ca409182a2 0x2440ab807b01a2 0x1342ec4005800a)))) (q (q (q (w 0x14134403784ae 0x3b42208122809b 0x16406c407b822e 0x111c22185eb058a) (w 0x1b3a059c04d020e 0xb140568b8f004a 0x191422380590c1a 0x2cc05087ed1022)) (q (w 0x26f2012c04d000a 0xe3c36386a301a2 0xd43da87f1051a 0x176422182c5022a) (w 0x1660268005020e 0xdd40e1808b0239 0xe7c51a849708ae 0x15c3e78bfd014a))) (q (q (w 0x10c31586250c7e 0x1fb432287df0d12 0x2843de87f90e4a 0x14083802500b2) (w 0x38403c4025809a 0x2ca2012c04d004a 0x28c57640438466 0x17400e80f50346)) (q (w 0x442f5865b0aee 0x82c02184470c62 0x2341ee8105020e 0x1f4040804d00fe) (w 0xe1a008c005004a 0x1c943f687df10a6 0x41400887bd0ff2 0xf7400b808100fa)))))) (q (q (q (q (q (w 0x134012807f011a 0x2440394005800a 0x2adc0134011800a 0x24400880179282) (w 0x4cc09a4005800a 0x7610483c48023 0x42012c32d00dd 0xec0c640278202)) (q (w 0x2b4400840038006 0x2bc201dc13d0b0e 0x9c07288c1036e 0xf640c8803b08d6) (w 0x2aa01dc00509d6 0x50c0ab8a7909ee 0xec0388011123a 0x2ac24881568087))) (q (q (w 0x1c4021804d833a 0x252c013403b8076 0xcf4024811c804f 0xffc1cf85a10196) (w 0x11447a804116c6 0x2140ff814d13ee 0x18ac31285eb0cc6 0x21c344844701ce)) (q (w 0x2ac0e780bd003e 0x55c0ac8a7900d2 0xec0138005020e 0x132013c1330022) (w 0x5fc055403b830e 0xec04b819d0083 0x36c03b815c8087 0x9c01d80430016)))) (q (q (q (w 0x18bc29086ae8017 0xbc01e4027891e 0x9d4013402f927e 0xe001800a8077) (w 0x2d40ab80cf0021 0xe3c33a400b956e 0xe00580028023 0x1d7436280f70fc5)) (q (w 0xb410581b28017 0x1a408380ab039e 0x564014818714f2 0xc7c04a402d82ae) (w 0x20c173874309ce 0x14c55b81ab03e6 0x1dc09980630096 0x55c0ac8029000a))) (q (q (w 0xe00180f9005a 0x5fc0c582ed0125 0x20403f81810312 0x56a014c003011a) (w 0x2f7403a85790352 0xc03e81dd0052 0xf7403d402d800a 0xc046807f020e)) (q (w 0xfe4120800a807b 0x7c001807d095e 0x56c05e8bdd0af2 0xf4005c00500ea) (w 0x58435a403d805a 0x2c046807f0236 0x2e001802d007a 0x5fc00a801d0125))))) (q (q (q (q (w 0x23403f81070302 0x77400240158006 0x1834173802e803b 0x740838005088e) (w 0xb600580030102 0x3840ad803b1631 0xb9c00a801d005a 0x41c00580030102)) (q (w 0xf7c08f8bd8802b 0x15dc318865b015a 0x2c001808105ce 0x7340a3401d802a) (w 0xb9c49f80c7004e 0x2c00a801d0102 0x21ac005c003020e 0xd5c2574015800a))) (q (q (w 0x69a00ec0050016 0xa0417782d70e62 0x111c30680270fee 0x9fc10e85a0805b) (w 0xe40b4800d0032 0x262016c02d02a2 0x40c07e826b0852 0x6404d80c6805f)) (q (w 0x9c0a88169001a 0x189433c802f04ea 0xac01686890c62 0x33c581815b0042) (w 0x41c00a801d0052 0xc03e8081020a 0x2562001c0050016 0x24fc12b874f0022)))) (q (q (q (w 0x13bc1e5809c800b 0xa7c2c480550222 0x1d343c181f1029e 0x652005c2490a8e) (w 0x9f43ac400d862e 0x17bc00d40118d82 0x1b3200ac65104c6 0x21e4083827d004a)) (q (w 0x1b0a00cc949113a 0x6613e801909fe 0x56a00dc72b0f69 0x1c1c0ba401d82e6) (w 0x4b40be80f116a2 0x59a010c003015e 0x2bc03e818f0922 0x76c00040258006))) (q (q (w 0x40418d810901c6 0x502000c07d075e 0x1a1c09d40278716 0x29a013c007004e) (w 0x57405480ab00d2 0x144414e8029820e 0x41c030820b000e 0x41c013804f0006)) (q (w 0xc0118061000e 0x41c030820b0036 0xa740c7401b8006 0x4bc244807d08a6) (w 0x13d458289890b3e 0x92400584f309d2 0x9e03381068047 0x9c015c16f0611))))))) (q (q (q (q (q (q (w 0x5b4162818f039e 0x9f4157867e804f 0x9c363875f1536 0x9e083818f039e) (w 0xe2c3638b8b0ebd 0x9c10d809f01d2 0x9e05e807d020e 0x204c074827d0029)) (q (w 0x1b3c3fc87250666 0x9c05087670fda 0x55c03e8107017a 0x224188401580fa) (w 0xbcc3de80c102de 0x543da86c10eb2 0x8c00f810700fa 0x16a00ac0030036))) (q (q (w 0xe2c363875f1536 0xe2c2524027820e 0x6643ef4027804e 0x1b3c3fc87250946) (w 0x41c01387670fda 0x1ed41798032804f 0x7c0118015004e 0x5608380030036)) (q (w 0x1fac3f8882508e9 0xc083875f1536 0x184428860700be 0x22540838003000e) (w 0xac134401b802a 0x5400d801f0816 0x6e1b58015820e 0x6c00183c90029)))) (q (q (q (w 0x151c006800a8047 0x128c107400b8006 0x974066400d8bb2 0x17425180c3018a) (w 0x17ac008801904ee 0x7c22380e7001a 0x3608380150046 0x3040b081b104c5)) (q (w 0x7e22385f702a2 0x9e416b83210d61 0x41c00f86d50d9e 0x7e3188603093a) (w 0x6405e825d1541 0x17ac00f82f50022 0x1c005844701ce 0x360838015001a))) (q (q (w 0x69a008c0030791 0x1d9c10580110016 0x41c00d800d0072 0x36134800b802a) (w 0x1bc4372832d0b71 0x4840a881610182 0x9e413182c516e2 0x111c10786030bee)) (q (w 0x41c0a880c10c62 0x135c4a48b0e8023 0x1b4c36786cd01ce 0x54444a80110d82) (w 0x36005800d020e 0x457487270ecd 0x1d943b58039020e 0xfc57440018006))))) (q (q (q (q (w 0xc0838c0307f2 0x1d9c3b586b90072 0x225400687650002 0x92000c0150016) (w 0xc000807d01aa 0x20c40e7867e8017 0x66c0d786030342 0x18446180d710a2)) (q (w 0x41c072874701be 0xc0be80af025a 0x13bc55e8590801b 0x6840a78253048e) (w 0x9bc08981af0546 0x3cc383803501ae 0x5f4010800d02ee 0x40578107025a))) (q (q (w 0xfa2006c00b0006 0xe2c37587d71562 0x9d417e86050023 0x9bc10581050102) (w 0x41c072806102ce 0xc0288149015e 0x18fc00881b8802b 0x9d440486050c16)) (q (w 0x59c13781050102 0x1440a480af020e 0x2c00680150006 0x4b438340118002) (w 0x3400a81770022 0x2c0018001015e 0x1f4c04080168017 0x2c2005c0010016)))) (q (q (q (w 0x180c035841d0c96 0xc417e81f70dea 0x82c5f1819b04ea 0x37c06b826f15e2) (w 0x41c1ec80e500c2 0x360018149015e 0x5dc383856702b5 0x2bc0968025001a)) (q (w 0x2e00580010006 0x5dc0c187070039 0x2bc09680250e22 0x400580070006) (w 0x1b40c186908003 0x48c0c386448017 0x14006c0bb1606 0x160008107006e))) (q (q (w 0x2d458181871779 0x1f400540118002 0x1c6a005c00300fe 0x5fa008c1870022) (w 0x401480ab0192 0x200ac00300da 0x91405c400d801a 0x49c21283cf07ea)) (q (w 0x2d4581800301a6 0x61c00a40178002 0x2d458180170016 0x41c006820b0002) (w 0x42002c005159e 0x3402380011606 0x400280b51606 0x1b40204005959e)))))) (q (q (q (q (w 0x564067800a801b 0x4600080b502b6 0x1400ac86b0001 0x24a417b401784d2) (w 0x55c162821b017a 0x1dc005813b025a 0x1a743e486a68033 0x1bca00dc6a9028a)) (q (w 0x3200ec1650faa 0xc581800b030e 0x2e0038001016a 0x5a400e808f0035) (w 0x9fc560400d82a2 0x4a4067801912b2 0x2d40088015001a 0x24fc0008039000e))) (q (q (w 0x41c00280170016 0xf740b98a3c800b 0x59c207807f011a 0xc00280af01a2) (w 0xe18780018002 0x2002c0090001 0x3c0004007861a 0x2e00980008013)) (q (w 0x2fea006c30b0001 0x3e00280090016 0x5443c7847100c9 0x1ba008c001001e) (w 0x6d4034815b017a 0x1e2c0088b0f065a 0x17dc344862b0c8a 0x1e7c0738949088e)))) (q (w 0x400280090016 0x2fc4fa83a48023 0x442d287570f1e 0x1e4c3cf878b001e) (w 0x2c00280090286 0x3400080070006 0x20e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h117 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576098 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4149,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1182,Z2229,Z3613⟩,⟨(R (R Z403 u80 80) u104 104),Z1403,Z2371,Z3881⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1663 1) 34),Z2768,Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),(R Z3201 u61 61),(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z115 65),Z1248,Z2257,Z3686⟩,⟨(R u65 Z447 65),(R Z1442 u96 96),Z2448,Z3908⟩,⟨Z654,(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),(R Z4005 u115 115)⟩,⟨Z926,Z2077,(R u63 Z3270 63),(R Z4095 u120 120)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1302 18),(R Z2300 u61 61),Z3763⟩,⟨Z522,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3928 u103 103)⟩,⟨Z706,(R u34 Z1813 34),Z2989,(R Z4024 u87 87)⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3384,(R Z4112 u103 103)⟩⟩,⟨⟨Z287,(R (R Z1364 u31 31) u59 59),Z2341,Z3835⟩,⟨(R u79 Z555 79),Z1536,Z2665,Z3947⟩,⟨(R u32 Z789 32),(R u34 Z1911 34),Z3091,Z4042⟩,⟨(R u18 Z1083 18),Z2188,Z3517,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4155 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1190 32),Z2233,Z3617⟩,⟨(R u1 Z415 1),(R u32 Z1411 32),Z2377,Z3885⟩,⟨Z628,(R u98 (R u65 Z1689 65) 98),(R u117 Z2788 117),Z3991⟩,⟨(R u82 Z902 82),(R u40 Z2017 40),(R (R Z3225 u125 125) u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),Z1267,Z2262,Z3721⟩,⟨Z455,Z1455,(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3914 u120 120)⟩,⟨(R u79 Z659 79),Z1751,Z2958,Z4011⟩,⟨Z937,Z2093,(R u63 (R u32 Z3274 32) 63),Z4099⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),Z2320,Z3774⟩,⟨(R u79 Z539 79),(R u32 Z1502 32),(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨(R Z719 u80 80),(R u98 Z1839 98),Z2994,(R (R Z4028 u87 87) u115 115)⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),Z3441,Z4116⟩⟩,⟨⟨Z300,Z1375,Z2357,Z3849⟩,⟨Z562,(R Z1549 u96 96),(R u119 (R u117 Z2727 117) 119),Z3951⟩,⟨(R u32 Z793 32),(R u98 Z1936 98),(R Z3096 u59 59),Z4047⟩,⟨(R u18 Z1094 18),(R Z2196 u59 59),Z3540,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4163 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1200 32),Z2241,Z3632⟩,⟨(R u1 Z423 1),Z1423,(R u63 Z2385 63),Z3899⟩,⟨(R u79 Z645 79),(R u34 (R Z1729 u2 2) 34),Z2872,Z3995⟩,⟨(R u82 Z909 82),(R u40 Z2025 40),(R Z3229 u128 128),Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2268,Z3735⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3918⟩,⟨Z669,Z1766,(R Z2963 u125 125),Z4015⟩,⟨(R (R Z966 u87 87) u115 115),Z2103,Z3325,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3799⟩,⟨(R u79 Z544 79),(R u32 Z1512 32),(R (R Z2619 u55 55) u59 59),Z3937⟩,⟨(R u79 Z761 79),Z1854,Z3004,(R Z4033 u87 87)⟩,⟨Z1025,(R u98 Z2157 98),Z3488,Z4121⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z1392 u95 95) u123 123),Z2362,Z3860⟩,⟨Z588,(R u32 Z1618 32),(R u117 Z2736 117),(R Z3955 u115 115)⟩,⟨(R u32 Z797 32),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4052⟩,⟨(R u82 Z1114 82),(R (R Z2219 u111 111) u123 123),Z3575,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1233 u87 87) u96 96) u120 120),Z2253,Z3651⟩,⟨(R u65 Z440 65),Z1430,(R u63 Z2396 63),Z3904⟩,⟨Z650,(R u98 Z1735 98),Z2922,Z3999⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,(R u63 Z3266 63),Z4088⟩⟩,⟨⟨Z172,Z1286,Z2275,Z3758⟩,⟨(R Z510 u66 66),Z1490,(R Z2538 u115 115),Z3923⟩,⟨Z694,(R (R Z1795 u103 103) u115 115),Z2968,(R Z4020 u87 87)⟩,⟨(R u18 Z985 18),Z2114,Z3335,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2331,Z3823⟩,⟨Z548,Z1532,Z2655,Z3942⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u117 Z1898 117),Z3071,(R Z4038 u103 103)⟩,⟨(R u117 Z1069 117),Z2170,Z3495,Z4125⟩⟩,⟨⟨Z380,Z1398,Z2367,Z3873⟩,⟨Z607,(R u32 (R Z1629 u31 31) 32),(R u117 Z2745 117),Z3960⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z1963 40),Z3197,Z4056⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,Z3589,(R Z4145 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4150,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1184 32),Z2230,Z3614⟩,⟨(R (R Z404 u80 80) u104 104),Z1404,Z2374,Z3882⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1666 1) 34),(R Z2776 u53 53),Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z2013 40),Z3220,Z4062⟩⟩,⟨⟨(R u65 Z116 65),Z1259,Z2258,Z3716⟩,⟨(R u65 Z449 65),(R Z1446 u96 96),(R u40 Z2450 40),Z3909⟩,⟨(R u79 Z656 79),(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),(R Z4006 u115 115)⟩,⟨Z934,Z2080,(R u63 (R u32 Z3271 32) 63),(R Z4096 u120 120)⟩⟩,⟨⟨Z194,(R u18 Z1303 18),(R Z2302 u61 61),Z3764⟩,⟨Z528,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z707,(R u98 Z1827 98),Z2990,(R Z4025 u87 87)⟩,⟨(R u82 Z1007 82),(R u34 Z2131 34),Z3422,(R Z4113 u103 103)⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),Z2343,Z3837⟩,⟨(R u79 Z556 79),Z1545,Z2673,Z3948⟩,⟨Z790,(R u40 (R u34 Z1916 34) 40),(R Z3092 u59 59),Z4043⟩,⟨(R u18 Z1087 18),(R Z2191 u59 59),Z3524,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4156 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1191 32),Z2235,Z3618⟩,⟨(R u1 Z417 1),(R u32 Z1412 32),Z2378,Z3886⟩,⟨Z637,(R u98 (R u65 Z1692 65) 98),(R u117 Z2789 117),Z3992⟩,⟨(R u82 Z903 82),(R u40 Z2019 40),(R (R Z3226 u125 125) u128 128),(R Z4080 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1268,Z2265,Z3722⟩,⟨Z460,Z1464,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3915⟩,⟨(R u79 Z660 79),Z1752,(R (R Z2959 u123 123) u125 125),Z4012⟩,⟨Z938,Z2094,Z3317,Z4100⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨Z541,(R u32 Z1503 32),(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨(R Z720 u80 80),(R u98 Z1840 98),Z2995,(R (R Z4030 u87 87) u120 120)⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3451,Z4117⟩⟩,⟨⟨Z310,(R Z1388 u95 95),Z2358,Z3854⟩,⟨Z571,(R Z1550 u96 96),(R u119 (R u117 Z2729 117) 119),Z3952⟩,⟨(R u32 Z794 32),(R u98 Z1937 98),Z3113,Z4048⟩,⟨(R u82 Z1103 82),Z2200,Z3543,(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4164 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1202 32),Z2242,Z3639⟩,⟨(R u1 Z424 1),Z1424,(R u63 Z2388 63),(R Z3900 u87 87)⟩,⟨(R u79 Z646 79),(R u98 Z1730 98),(R u40 Z2878 40),Z3996⟩,⟨(R u82 Z910 82),(R u40 Z2028 40),(R u63 Z3235 63),Z4084⟩⟩,⟨⟨(R u65 Z130 65),Z1280,Z2269,Z3738⟩,⟨Z497,Z1478,Z2488,Z3920⟩,⟨Z671,Z1768,(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨(R u18 Z971 18),Z2106,Z3327,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨(R u79 Z545 79),(R u32 Z1513 32),(R (R Z2620 u55 55) u59 59),Z3938⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1867,Z3015,Z4034⟩,⟨Z1037,(R u98 Z2160 98),Z3489,Z4122⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1393 u95 95) u123 123),Z2363,Z3861⟩,⟨Z590,(R u32 Z1620 32),(R u119 (R u117 Z2738 117) 119),(R Z3957 u120 120)⟩,⟨Z830,(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),(R Z4053 u103 103)⟩,⟨(R u82 Z1120 82),(R Z2220 u123 123),Z3577,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,Z2254,Z3665⟩,⟨(R u65 Z441 65),Z1436,(R u63 Z2399 63),Z3905⟩,⟨Z651,(R u98 Z1736 98),Z2932,Z4000⟩,⟨Z917,Z2065,(R u63 Z3267 63),Z4090⟩⟩,⟨⟨Z184,(R u18 Z1290 18),Z2276,Z3759⟩,⟨(R Z511 u66 66),(R (R Z1495 u95 95) u125 125),Z2541,Z3924⟩,⟨Z695,Z1799,Z2969,(R Z4021 u87 87)⟩,⟨(R u82 Z997 82),Z2115,Z3337,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨Z275,Z1343,Z2332,Z3826⟩,⟨(R u79 Z550 79),Z1533,Z2656,(R Z3943 u87 87)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1900 u103 103),Z3085,Z4039⟩,⟨(R Z1070 u87 87),Z2174,Z3496,Z4126⟩⟩,⟨⟨(R Z400 u80 80),(R u32 Z1399 32),Z2368,Z3874⟩,⟨Z611,(R u32 (R Z1630 u31 31) 32),(R (R u117 Z2751 117) u125 125),(R Z3981 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z1965 40),(R Z3198 u61 61),Z4057⟩,⟨(R (R Z1153 u31 31) u55 55),Z2224,Z3591,(R Z4146 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1186,Z2231,Z3615⟩,⟨(R (R Z405 u80 80) u104 104),(R u32 Z1406 32),Z2375,Z3883⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R Z2778 u53 53),Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z2014 40),Z3223,Z4063⟩⟩,⟨⟨(R u65 Z117 65),Z1262,Z2259,Z3718⟩,⟨(R u65 Z450 65),Z1447,(R u40 Z2453 40),Z3911⟩,⟨(R u79 Z657 79),(R u98 (R Z1745 u66 66) 98),Z2946,(R Z4009 u120 120)⟩,⟨Z935,Z2083,(R u63 Z3272 63),Z4097⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),Z2307,Z3765⟩,⟨Z532,Z1500,(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z715,(R u98 Z1828 98),Z2991,(R Z4026 u87 87)⟩,⟨(R u82 Z1008 82),(R u34 Z2132 34),Z3434,Z4114⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1367 u31 31) u59 59),Z2345,Z3847⟩,⟨(R u79 Z557 79),Z1546,Z2693,(R Z3949 u103 103)⟩,⟨(R u32 Z791 32),(R u40 (R u34 Z1917 34) 40),(R Z3093 u59 59),(R Z4044 u115 115)⟩,⟨(R u18 Z1088 18),(R Z2193 u59 59),Z3536,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4157 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1192,Z2236,Z3619⟩,⟨(R u1 Z420 1),(R u32 Z1413 32),Z2379,Z3895⟩,⟨Z638,(R u98 (R u65 Z1694 65) 98),(R Z2805 u120 120),(R Z3993 u103 103)⟩,⟨(R u82 Z906 82),(R u40 Z2020 40),(R (R Z3227 u125 125) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1273,Z2266,Z3724⟩,⟨Z471,(R (R Z1469 u31 31) u61 61),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3916⟩,⟨Z663,Z1763,(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨Z941,Z2096,Z3318,Z4101⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R Z2324 u111 111),Z3787⟩,⟨Z542,(R u32 Z1504 32),(R (R Z2615 u55 55) u59 59),(R Z3934 u115 115)⟩,⟨(R Z721 u80 80),(R u98 Z1841 98),Z2997,(R Z4031 u87 87)⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z3452,(R Z4118 u115 115)⟩⟩,⟨⟨Z316,(R (R Z1389 u95 95) u123 123),Z2359,Z3858⟩,⟨Z572,(R Z1552 u96 96),(R u119 (R u117 Z2730 117) 119),Z3953⟩,⟨Z795,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z4049⟩,⟨(R u82 Z1107 82),(R (R Z2217 u111 111) u123 123),Z3553,(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4165,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R Z1230 u87 87) u96 96) u120 120),Z2250,Z3641⟩,⟨(R u65 Z434 65),Z1428,(R u63 Z2390 63),Z3901⟩,⟨(R u79 Z647 79),(R u98 Z1731 98),(R Z2881 u55 55),Z3997⟩,⟨(R u82 Z912 82),(R u40 Z2029 40),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4085⟩⟩,⟨⟨Z146,Z1282,Z2271,Z3739⟩,⟨Z498,Z1479,(R Z2511 u53 53),Z3921⟩,⟨Z674,Z1769,Z2965,(R Z4017 u87 87)⟩,⟨(R u18 Z972 18),Z2109,Z3328,(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2329,Z3813⟩,⟨Z546,(R u32 Z1515 32),Z2647,Z3939⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z1875 u53 53),Z3016,Z4036⟩,⟨(R Z1048 u53 53),(R u98 Z2161 98),Z3491,Z4123⟩⟩,⟨⟨(R u79 Z331 79),Z1394,Z2364,Z3866⟩,⟨Z600,(R u32 Z1623 32),(R u119 (R u117 Z2739 117) 119),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z1959 40),(R Z3123 u128 128),Z4054⟩,⟨(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3578,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1236,Z2255,Z3682⟩,⟨(R u65 Z443 65),Z1440,Z2435,(R Z3906 u103 103)⟩,⟨Z652,(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z4002⟩,⟨Z922,Z2070,(R u63 (R u32 Z3268 32) 63),(R Z4091 u115 115)⟩⟩,⟨⟨Z185,(R u18 Z1293 18),(R Z2297 u61 61),Z3760⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z702,(R u34 Z1802 34),Z2977,(R (R Z4022 u87 87) u103 103)⟩,⟨(R u82 Z998 82),Z2117,Z3339,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨Z277,Z1349,Z2333,Z3829⟩,⟨(R u79 Z551 79),Z1534,Z2657,Z3944⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1905,Z3086,Z4040⟩,⟨(R u18 Z1077 18),Z2175,Z3498,(R Z4127 u115 115)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u32 Z1400 32),Z2369,Z3875⟩,⟨(R Z612 u80 80),(R u32 (R Z1631 u31 31) 32),Z2753,(R Z3982 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z1967 40),(R Z3199 u61 61),Z4058⟩,⟨(R (R Z1154 u31 31) u55 55),Z2226,Z3595,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4154 u115 115) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1187 32),Z2232,Z3616⟩,⟨Z406,(R u32 Z1407 32),Z2376,Z3884⟩,⟨Z625,(R u34 (R u1 Z1669 1) 34),(R u117 Z2787 117),Z3990⟩,⟨(R u82 Z901 82),(R u40 Z2016 40),(R (R Z3224 u125 125) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z118 65),Z1265,Z2261,Z3719⟩,⟨(R u65 Z452 65),Z1452,Z2458,(R Z3912 u115 115)⟩,⟨(R u79 Z658 79),Z1746,Z2948,(R Z4010 u120 120)⟩,⟨Z936,Z2091,(R u63 (R u32 Z3273 32) 63),Z4098⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),Z2309,Z3773⟩,⟨(R Z534 u15 15),(R u32 Z1501 32),(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨Z716,(R u98 Z1829 98),Z2992,(R Z4027 u87 87)⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),Z3437,Z4115⟩⟩,⟨⟨(R Z298 u66 66),Z1370,Z2356,Z3848⟩,⟨Z558,(R Z1547 u96 96),(R (R Z2696 u115 115) u120 120),Z3950⟩,⟨Z792,(R u40 (R u34 Z1918 34) 40),(R Z3094 u59 59),(R Z4046 u120 120)⟩,⟨(R u18 Z1089 18),(R Z2195 u59 59),Z3539,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4162 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1197 32),Z2240,Z3620⟩,⟨(R u1 Z421 1),Z1414,Z2380,Z3896⟩,⟨(R Z640 u15 15),(R u98 (R u65 Z1695 65) 98),(R u40 Z2871 40),(R Z3994 u103 103)⟩,⟨(R u82 Z907 82),(R u40 Z2021 40),(R Z3228 u125 125),Z4082⟩⟩,⟨⟨(R u65 Z128 65),Z1274,Z2267,Z3733⟩,⟨Z472,(R (R Z1470 u31 31) u61 61),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3917⟩,⟨Z664,Z1764,(R (R Z2961 u123 123) u125 125),Z4014⟩,⟨Z951,Z2102,Z3319,Z4102⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨(R u79 Z543 79),Z1510,(R (R Z2616 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨(R Z723 u80 80),Z1852,Z3003,(R Z4032 u87 87)⟩,⟨Z1023,(R u98 Z2154 98),Z3456,(R Z4120 u120 120)⟩⟩,⟨⟨Z319,(R (R Z1390 u95 95) u123 123),Z2361,Z3859⟩,⟨Z584,(R u32 Z1617 32),(R u117 Z2733 117),Z3954⟩,⟨(R u32 Z796 32),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨(R u82 Z1108 82),(R Z2218 u111 111),Z3572,Z4138⟩⟩⟩,⟨⟨⟨⟨Z88,Z4166,Z88,Z88⟩,(R (R (R Z1232 u87 87) u96 96) u120 120),Z2252,Z3644⟩,⟨(R u65 Z437 65),Z1429,(R u63 Z2394 63),Z3902⟩,⟨(R u79 Z648 79),(R u98 Z1732 98),Z2912,Z3998⟩,⟨(R u82 Z914 82),(R u40 Z2031 40),(R u63 Z3265 63),Z4086⟩⟩,⟨⟨Z159,Z1285,Z2273,Z3756⟩,⟨(R Z509 u66 66),Z1481,(R Z2513 u53 53),(R Z3922 u87 87)⟩,⟨Z675,Z1781,Z2966,(R Z4018 u87 87)⟩,⟨(R u18 Z981 18),Z2112,Z3333,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2330,Z3817⟩,⟨Z547,(R u32 Z1516 32),Z2652,Z3941⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u117 Z1886 117),Z3017,Z4037⟩,⟨(R u117 Z1058 117),(R u98 Z2163 98),Z3493,Z4124⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u32 Z1395 32),Z2365,Z3868⟩,⟨Z601,(R u32 (R Z1628 u31 31) 32),(R u119 (R u117 Z2742 117) 119),Z3959⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z1962 40),Z3177,Z4055⟩,⟨Z1126,(R (R Z2222 u111 111) u123 123),Z3579,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,Z2256,Z3684⟩,⟨(R u65 Z446 65),(R Z1441 u96 96),(R u40 Z2446 40),Z3907⟩,⟨Z653,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z4004⟩,⟨Z924,Z2076,(R u63 Z3269 63),(R Z4092 u115 115)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1299 18),(R Z2299 u61 61),Z3762⟩,⟨Z521,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨Z704,(R u40 (R u34 Z1810 34) 40),Z2978,(R Z4023 u87 87)⟩,⟨(R u82 Z999 82),(R u34 Z2119 34),Z3341,(R Z4111 u103 103)⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u59 59),Z2339,Z3830⟩,⟨Z554,Z1535,Z2664,Z3945⟩,⟨Z788,(R u40 (R u34 Z1906 34) 40),Z3087,Z4041⟩,⟨(R u18 Z1081 18),Z2179,Z3505,(R Z4129 u120 120)⟩⟩,⟨⟨(R Z402 u104 104),(R u32 Z1401 32),Z2370,Z3880⟩,⟨(R Z613 u80 80),Z1659,Z2767,Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),Z1976,(R Z3200 u61 61),(R Z4059 u115 115)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2227,Z3596,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
