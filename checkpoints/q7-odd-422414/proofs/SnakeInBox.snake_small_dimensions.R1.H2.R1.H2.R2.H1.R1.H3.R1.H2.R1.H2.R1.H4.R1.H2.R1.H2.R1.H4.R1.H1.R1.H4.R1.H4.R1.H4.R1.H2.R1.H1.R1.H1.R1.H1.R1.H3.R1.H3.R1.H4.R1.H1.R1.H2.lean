import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131956025983066) (lf 90119) (lf 90119)) (lf 11142112670088899641358) (lf 12765570287955624935450) (lf 3457327)) (node (lf 9731956875) (lf 11511308765289616048152) (lf 1876069) (lf 3457387)) (node (lf 119309428007063) (lf 15503794375) (lf 139104396091627) (lf 123155503644696)) (node (lf 1876149) (lf 133605361344659) (lf 16712016089) (lf 138550143057966))) (node (node (node (lf 4764803079) (lf 16107044965) (lf 4764803079) (lf 4764803079)) (lf 132503030849709) (lf 68725718605853) (lf 3506491)) (node (lf 2214731791) (lf 102816283967642) (lf 15638257831) (lf 3277173)) (node (lf 120407060603027) (lf 1663051) (lf 132506990739632) (lf 15369207836)) (node (lf 7046832169) (lf 16443482325) (lf 1056831) (lf 13087752250))) (node (node (node (lf 9740205152083657170950) (lf 138554169589866) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225878470707) (lf 139103322218709) (lf 3211601)) (node (lf 1812127763) (lf 1135009372759752860) (lf 132506789404841) (lf 3383707)) (node (lf 14832345237) (lf 761933) (lf 1099011914909499570) (lf 1335382)) (node (lf 58827026571307) (lf 53332287348821) (lf 3326211) (lf 15033172035))) (node (node (lf 10403029131) (lf 31339772796951) (lf 6510321753) (lf 3440993)) (node (lf 1237015) (lf 11953940565911115726914) (lf 129207851638955) (lf 15369109520)) (node (lf 811043) (lf 7584096329) (lf 139104933028021) (lf 16644333688)) (node (lf 1417261) (lf 123709622395033) (lf 3522841) (lf 16913031292)))) (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 96768768688294) (lf 121510733373595) (lf 3309875)) (node (lf 1187983) (lf 16711622825) (lf 958565) (lf 3285391)) (node (lf 972878684850667656) (lf 1646665) (lf 139104396091597) (lf 131951596797976)) (node (lf 56628003282983) (lf 1744981) (lf 1121530463204868280) (lf 704566))) (node (node (node (lf 79187223900077411688054791) (lf 16643981413) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16174686383) (lf 53332555702301) (lf 3178821)) (node (lf 3288604689) (lf 2072763) (lf 1044962122311188646) (lf 3408249)) (node (lf 14698111115) (lf 12175256454401242972170) (lf 1990771) (lf 133051376877596)) (node (lf 11342766217) (lf 48934106587207) (lf 8658067569) (lf 12483076154))) (node (node (node (lf 756688309946753158) (lf 136355683172466) (lf 756688309946753158) (lf 756688309946753158)) (lf 133603213598867) (lf 139103322218653) (lf 3408215)) (node (lf 10403094675) (lf 1515697) (lf 9150634525732254580904) (lf 3506559)) (node (lf 1261718) (lf 13758980237) (lf 66528306159669) (lf 15033720928)) (node (lf 58827026554891) (lf 66526963769431) (lf 3482023) (lf 1876163))) (node (node (lf 13624270987) (lf 11437260579666835947558) (lf 15101296856) (lf 3309923)) (node (lf 47832446984211) (lf 1679561) (lf 129758144315562) (lf 133050571571216)) (node (lf 1859747) (lf 1513271053890715720) (lf 2040051) (lf 11677491246)) (node (lf 11879686315) (lf 1008925627771322520) (lf 3293473) (lf 1876054)))) (node (node (node (node (lf 1204363) (lf 131956428636256) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 120960977551514) (lf 3473719)) (node (lf 11745222795) (lf 32439015923739) (lf 2007269) (lf 3457393)) (node (lf 32437539397643) (lf 860233) (lf 9298240007367613317292) (lf 10940022812)) (node (lf 56628540137479) (lf 6241853525) (lf 1711438235534524524) (lf 1876022))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 16174686377) (lf 123709890978005) (lf 3342661)) (node (lf 79724123619464) (lf 16980074653) (lf 66527500755017) (lf 3187075)) (node (lf 8043618171440365453450) (lf 129207314784459) (lf 1666395641519685682) (lf 11678277678)) (node (lf 15637815465) (lf 52232641470487) (lf 8657969249) (lf 131953878499386))) (node (node (lf 2885787659) (lf 7852171315) (lf 9298167940976811344028) (lf 3539287)) (node (lf 12013756563) (lf 614467) (lf 59930564976683) (lf 10939924496)) (node (lf 18143888220177) (lf 1654982) (lf 68727597867061) (lf 15435874339)) (node (lf 129205167038635) (lf 66526426882073) (lf 3522823) (lf 15705071722))) (node (node (lf 15944059559947) (lf 1515577) (lf 63229100089443) (lf 3424615)) (node (lf 10268893319) (lf 1876173) (lf 62129722712141) (lf 10939990040)) (node (lf 1384611) (lf 63228026216531) (lf 2039929) (lf 123156980039726)) (node (lf 11879686285) (lf 1794139) (lf 3260709) (lf 16241279062)))) (node (node (node (node (lf 1597587) (lf 15435874405) (lf 1597587) (lf 1597587)) (lf 62125695688745) (lf 53332555817045) (lf 3359035)) (node (lf 1433743) (lf 11584834533905444192282) (lf 1612345848116297766) (lf 3424627)) (node (lf 10537361555) (lf 15638143177) (lf 70926084153393) (lf 13087506460)) (node (lf 1035920284480454790) (lf 14295916693) (lf 16980549853) (lf 16241279030))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 32439284441139) (lf 139103053766869) (lf 3342663)) (node (lf 96766755176584) (lf 2072749) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 10478164982626875817996) (lf 8634058123378647646346) (lf 134706483716307) (lf 12483584058)) (node (lf 8560118009301034123400) (lf 12617996333166656897046) (lf 3219847) (lf 704579))) (node (node (lf 2885902347) (lf 1515701) (lf 6510338139) (lf 3490139)) (node (lf 29139004497941) (lf 1663171) (lf 1630361895557480490) (lf 13087408144)) (node (lf 1297089471455625232) (lf 13557612686) (lf 139104933028083) (lf 16107044899)) (node (lf 129205167022219) (lf 136904298930389) (lf 3277079) (lf 16241942642))) (node (node (lf 918828892453707914) (lf 66524279136297) (lf 133606435250403) (lf 3211625)) (node (lf 84628054252200188107210760) (lf 56630687899719) (lf 68727060930637) (lf 10201096216)) (node (lf 1482921) (lf 102158438020455122562727954) (lf 13872528070710125199416) (lf 128654538260526)) (node (lf 1433647) (lf 51133398278171) (lf 3457325) (lf 14630559834))))) (node (node (node (node (node (lf 286727) (lf 133055537627226) (lf 286727) (lf 286727)) (lf 11142112669538808283150) (lf 12765570287405265141786) (lf 3522863)) (node (lf 9731956875) (lf 12416622745) (lf 827491) (lf 3178861)) (node (lf 828746454143238280) (lf 13490512007) (lf 132507057873101) (lf 15369175064)) (node (lf 1026919682631073954) (lf 981901281160872082) (lf 16712016057) (lf 12482723894))) (node (node (node (lf 1543626759) (lf 16108003440) (lf 1543626759) (lf 1543626759)) (lf 11879702697) (lf 68725987057749) (lf 3522875)) (node (lf 3288473615) (lf 1532085) (lf 128108608413863) (lf 3309941)) (node (lf 12550627475) (lf 58829979623499) (lf 16175169712) (lf 126454307012636)) (node (lf 7046897705) (lf 14832803989) (lf 778303) (lf 12482953274))) (node (node (node (lf 92919001325703) (lf 133057014022256) (lf 92919001325703) (lf 92919001325703)) (lf 63225610002451) (lf 123709890928797) (lf 3277139)) (node (lf 5570224147) (lf 4228341815) (lf 136905372803273) (lf 3408255)) (node (lf 14832345229) (lf 893005) (lf 2007157) (lf 14630469667)) (node (lf 58827831877675) (lf 66526426882133) (lf 3350935) (lf 15033983072))) (node (node (lf 13624254603) (lf 34638441930775) (lf 6510321697) (lf 3490145)) (node (lf 30238247673875) (lf 1646787) (lf 129758144512202) (lf 126453501706256)) (node (lf 1368227) (lf 6510157841) (lf 9150688575524852891828) (lf 16912769148)) (node (lf 3288703019) (lf 136904298930329) (lf 3375389) (lf 14630469718)))) (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 96768768688270) (lf 120410684874907) (lf 3359031)) (node (lf 11745239183) (lf 16711622809) (lf 1876195) (lf 3375473)) (node (lf 972878684850651272) (lf 598087) (lf 139104396091565) (lf 133051108442136)) (node (lf 56628540153895) (lf 5973385299) (lf 2072701) (lf 14630469686))) (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 11879686289) (lf 68725987057693) (lf 3195205)) (node (lf 82208726765350394861289480) (lf 12550840477) (lf 1908841) (lf 3424633)) (node (lf 14698373275) (lf 12175328511995280900106) (lf 64329148424243) (lf 136349911810076)) (node (lf 15637749927) (lf 52232775720983) (lf 8658067553) (lf 15369453626))) (node (node (node (lf 900812294115631238) (lf 138554706460786) (lf 900812294115631238) (lf 900812294115631238)) (lf 837768498751226002) (lf 139103053717661) (lf 3424599)) (node (lf 10403111059) (lf 1507504) (lf 1925227) (lf 3539327)) (node (lf 1261710) (lf 15906611405) (lf 68727329415253) (lf 1876003)) (node (lf 90068884478223274941366282) (lf 53332287348761) (lf 3514795) (lf 15435874371))) (node (node (lf 11476885643) (lf 11437260579666835947542) (lf 1843420) (lf 3342691)) (node (lf 47832446984199) (lf 1745097) (lf 129207784521898) (lf 136349106503696)) (node (lf 368681) (lf 1513271052548505616) (lf 2040039) (lf 13087653934)) (node (lf 1417387) (lf 1117015867454554264) (lf 3178789) (lf 15435874390)))) (node (node (node (node (lf 1335435) (lf 133055940280416) (lf 1335435) (lf 1335435)) (lf 26941189365777) (lf 990912328639266970) (lf 3506487)) (node (lf 11745222791) (lf 1414164371814629418) (lf 1892455) (lf 3482023)) (node (lf 50031738724379) (lf 14564270279) (lf 1974385) (lf 95667980976156)) (node (lf 127005338443943) (lf 7852499029) (lf 1711438235534524508) (lf 15435874358))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 16174686353) (lf 123709890977997) (lf 3162439)) (node (lf 792713258540826760) (lf 1482909) (lf 66527500754985) (lf 3219847)) (node (lf 1286173) (lf 15772377291) (lf 1666395090623021106) (lf 442403)) (node (lf 12416524425) (lf 47834326425623) (lf 3162371) (lf 133053390143546))) (node (node (lf 1812062219) (lf 7852204085) (lf 9298167940976811278492) (lf 3359067)) (node (lf 14161240211) (lf 680003) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 53328528777241) (lf 13557612686) (lf 112434528969722038816768052) (lf 15436374118)) (node (lf 102816082649227) (lf 53332287332377) (lf 3326217) (lf 16107044931))) (node (node (lf 24740957921293) (lf 31339772813337) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 83573018345606) (lf 1876181) (lf 62129722712109) (lf 95667712540696)) (node (lf 1417379) (lf 50033618214931) (lf 66528306077753) (lf 11677769774)) (node (lf 15906250925) (lf 52233044189267) (lf 3309861) (lf 16643981398)))) (node (node (node (node (lf 873787397950750854) (lf 15436914790) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695688721) (lf 53332555817037) (lf 3391803)) (node (lf 1187857) (lf 12550824091) (lf 1612345848116068390) (lf 3506547)) (node (lf 10537361547) (lf 14564270217) (lf 13577380161132188991536) (lf 10469687324)) (node (lf 1035923583015338118) (lf 14832836821) (lf 16980484317) (lf 16643981366))) (node (node (node (lf 13745036271623) (lf 131957099724906) (lf 13745036271623) (lf 13745036271623)) (lf 63225610018867) (lf 121510733455517) (lf 3162443)) (node (lf 1204243) (lf 2072733) (lf 108807751488355205353373736) (lf 3441021)) (node (lf 10478164982626875768844) (lf 1679437) (lf 16309313747) (lf 1335363)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3260675) (lf 1597526))) (node (node (lf 5033385995) (lf 1482901) (lf 6510338135) (lf 3318163)) (node (lf 46731190542357) (lf 1728707) (lf 130307900334283) (lf 9664380944)) (node (lf 319523) (lf 7584096333) (lf 139104664576213) (lf 16107462768)) (node (lf 6862972516324592599178) (lf 123709622493337) (lf 3375385) (lf 16643981379))) (node (node (lf 1171471) (lf 66524279136281) (lf 8634112179769926238370) (lf 3309929)) (node (lf 84628054252200188107194376) (lf 56630687883271) (lf 68727060930605) (lf 13087473688)) (node (lf 1876137) (lf 133605361361107) (lf 13872528070710125068344) (lf 131953073193006)) (node (lf 25841409253391) (lf 52232909905947) (lf 3359023) (lf 15369715802))))) (node (node (node (node (node (lf 548871) (lf 136354072559706) (lf 548871) (lf 548871)) (lf 97318524510351) (lf 121510733439179) (lf 3162419)) (node (lf 9731956871) (lf 16711622837) (lf 860261) (lf 3309933)) (node (lf 972861642219094152) (lf 15503777927) (lf 132507057873069) (lf 126454038577176)) (node (lf 1368103) (lf 1089987672217763986) (lf 16711884985) (lf 548918))) (node (node (node (lf 4764852231) (lf 16241279077) (lf 4764852231) (lf 4764852231)) (lf 132503030849705) (lf 53332555767837) (lf 3350935)) (node (lf 26939175837705) (lf 1532077) (lf 15504007367) (lf 3252619)) (node (lf 14698111123) (lf 58829040082955) (lf 16175136944) (lf 128653330300956)) (node (lf 11879653543) (lf 16443416725) (lf 210015311609918) (lf 119859250413626))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 92487031301390908245950482) (lf 139103322218701) (lf 3293523)) (node (lf 5570256915) (lf 4228341807) (lf 136905372803241) (lf 3441023)) (node (lf 990878240020267148) (lf 14832738507) (lf 68727597867123) (lf 14631067738)) (node (lf 32438747488267) (lf 48934106603545) (lf 3416479) (lf 1876035))) (node (node (lf 10403045515) (lf 31339772698647) (lf 106390194929471084095537184) (lf 3514795)) (node (lf 30238247673863) (lf 1679555) (lf 129758144512170) (lf 128652524994576)) (node (lf 1400995) (lf 7583899665) (lf 9298262528114529304756) (lf 11677384750)) (node (lf 7315234859) (lf 136903761928345) (lf 3490077) (lf 15033172054)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 96768768655502) (lf 120960977617098) (lf 3408183)) (node (lf 11745222795) (lf 1116994424494424216) (lf 1908965) (lf 3408241)) (node (lf 1269787) (lf 7047028807) (lf 8855504637150434525356) (lf 136349643374616)) (node (lf 30239724199943) (lf 6241820755) (lf 68727329366109) (lf 15033172022))) (node (node (node (lf 10134560903) (lf 16912449637) (lf 10134560903) (lf 10134560903)) (lf 16174686381) (lf 68725718556701) (lf 3260741)) (node (lf 97316511015049) (lf 16980074677) (lf 66528037642343) (lf 3449251)) (node (lf 120409073868947) (lf 14698520779) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 12416589993) (lf 48934106488855) (lf 8658034801) (lf 126456320278586))) (node (node (node (lf 900812294652502150) (lf 138555109113976) (lf 900812294652502150) (lf 900812294652502150)) (lf 1089970077883973778) (lf 139103053652125) (lf 3473751)) (node (lf 12013723795) (lf 1597507) (lf 59930565173323) (lf 83572547584016)) (node (lf 1228942) (lf 1062970472097464460) (lf 68727329415221) (lf 1335397)) (node (lf 96218878664843) (lf 66526426882121) (lf 3547567) (lf 15436636262))) (node (node (lf 13624369291) (lf 11437260579666835849238) (lf 1843416) (lf 3359079)) (node (lf 10256777027746147745798) (lf 1876169) (lf 1941613) (lf 138548129792016)) (node (lf 434221) (lf 1728595) (lf 1990887) (lf 11677646894)) (node (lf 15906218155) (lf 1117012018828214424) (lf 3195173) (lf 15704342614)))) (node (node (node (node (lf 1597579) (lf 136354475212896) (lf 1597579) (lf 1597579)) (lf 62125695688749) (lf 120410617757850) (lf 3522871)) (node (lf 1171591) (lf 1414164371814629402) (lf 57731273252903) (lf 3359091)) (node (lf 50031738707987) (lf 15638012103) (lf 7584194665) (lf 10469425180)) (node (lf 127005338427527) (lf 14564368595) (lf 1711438235534458972) (lf 15704342582))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 8855234388183685070992) (lf 139103322218715) (lf 3211591)) (node (lf 96766755192972) (lf 2072757) (lf 66528037642313) (lf 3375485)) (node (lf 51129237069845) (lf 14698504331) (lf 16443662563) (lf 1335350)) (node (lf 15637881001) (lf 52232641372183) (lf 3187075) (lf 136351925076026))) (node (node (lf 2885804043) (lf 12416622771) (lf 9298154428528259072156) (lf 3391835)) (node (lf 14161436819) (lf 811075) (lf 1630362445917470762) (lf 9664118800)) (node (lf 53328528777233) (lf 1654926) (lf 112434676543674628493180980) (lf 15704342563)) (node (lf 129205167055019) (lf 66526963769369) (lf 3490065) (lf 16107724912))) (node (node (lf 112711552868493) (lf 66524279136309) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 1253401) (lf 1026937276964864194) (lf 68726792478797) (lf 10200989720)) (node (lf 1482915) (lf 63227757748243) (lf 70926621024345) (lf 15369355310)) (node (lf 1417357) (lf 52233044189211) (lf 3326245) (lf 16912449622)))) (node (node (node (node (lf 1105927) (lf 15704342629) (lf 1105927) (lf 1105927)) (lf 11879702701) (lf 68725987057755) (lf 3440955)) (node (lf 1140973581) (lf 12550758555) (lf 1612345298024710182) (lf 3539315)) (node (lf 12550643867) (lf 15638012041) (lf 132507057856689) (lf 119857237147676)) (node (lf 1384489) (lf 16443449557) (lf 139104597410012) (lf 16912449590))) (node (node (node (lf 22541666230281) (lf 133056611369066) (lf 22541666230281) (lf 22541666230281)) (lf 63225878454323) (lf 139103053766861) (lf 3244363)) (node (lf 1812111379) (lf 16980025501) (lf 136905372803303) (lf 3539325)) (node (lf 10537361557) (lf 630859) (lf 16309313715) (lf 1597603)) (node (lf 32438747504683) (lf 12617996332616565440534) (lf 3285391) (lf 14630469699))) (node (node (lf 5033517067) (lf 2007221) (lf 6376087639) (lf 3375457)) (node (lf 10182981059645553156114) (lf 1859779) (lf 130307900334251) (lf 119856431841296)) (node (lf 352291) (lf 6510190609) (lf 134706483601589) (lf 16241279011)) (node (lf 8633859947400709554314) (lf 136903762026649) (lf 3424537) (lf 16644595832))) (node (node (lf 25839664226315) (lf 66524279119897) (lf 8929260084949279064226) (lf 3359083)) (node (lf 119307280507029) (lf 12027664485213765386246) (lf 110016382146554406048989228) (lf 10201251864)) (node (lf 1482925) (lf 120410819158163) (lf 13872528070709319761976) (lf 133052584837166)) (node (lf 11142112670088899674150) (lf 12765570287955625001034) (lf 3408175) (lf 126458467762266))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524477583) (lf 121510733439131) (lf 3277107)) (node (lf 9731956871) (lf 12416524441) (lf 893029) (lf 3342701)) (node (lf 972878684850667668) (lf 1035937878814244998) (lf 139104127639757) (lf 128653061865496)) (node (lf 30239724216359) (lf 1089990970752647314) (lf 136905641107641) (lf 1597494))) (node (node (node (lf 4764917767) (lf 16242221170) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 68725987057741) (lf 3547567)) (node (lf 3288473609) (lf 1532061) (lf 15503777959) (lf 3375481)) (node (lf 12550627467) (lf 58829979607051) (lf 132506990739632) (lf 131951865233436)) (node (lf 12416524455) (lf 52232775721043) (lf 8658067577) (lf 123157785346106))) (node (node (node (lf 110512261177481) (lf 138554572243056) (lf 110512261177481) (lf 110512261177481)) (lf 92487031319405306755432466) (lf 123709890863261) (lf 3359063)) (node (lf 10134659219) (lf 4228309039) (lf 132506789159081) (lf 3473791)) (node (lf 10403111055) (lf 15906480331) (lf 66528306159701) (lf 15033172003)) (node (lf 58827831894059) (lf 53332287348809) (lf 3449251) (lf 1597541))) (node (node (lf 11476787339) (lf 30239992635415) (lf 15101296856) (lf 3162467)) (node (lf 47832447000599) (lf 1745091) (lf 1062978719843958954) (lf 131951059927056)) (node (lf 1466531) (lf 7584096273) (lf 9298276040562678857908) (lf 102266258800686)) (node (lf 11068532859376786292748) (lf 1117015867454554312) (lf 3522845) (lf 827478)))) (node (node (node (node (lf 1597575) (lf 128657893703776) (lf 1597575) (lf 1597575)) (lf 96218677297294) (lf 120960977617050) (lf 3424567)) (node (lf 1171595) (lf 1531963) (lf 1941733) (lf 3441009)) (node (lf 32437539397651) (lf 729161) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 56628540203047) (lf 7852433491) (lf 14020102025498824900700) (lf 827446))) (node (node (node (lf 13355786375) (lf 16913309820) (lf 13355786375) (lf 13355786375)) (lf 11879653521) (lf 68725718491165) (lf 3293509)) (node (lf 792713258540826760) (lf 16980074669) (lf 62129454243881) (lf 3539321)) (node (lf 120409073868939) (lf 15772262603) (lf 1666395641519816754) (lf 11677319203)) (node (lf 11879653513) (lf 52232641470535) (lf 8658034785) (lf 128655343566906))) (node (node (lf 1138699) (lf 1482805) (lf 8265136760400524181660) (lf 3490135)) (node (lf 14161207443) (lf 581699) (lf 59930565173291) (lf 85771570872336)) (node (lf 10335993998) (lf 13624729743) (lf 68727597867093) (lf 1876131)) (node (lf 129204361732267) (lf 48934106505241) (lf 3383707) (lf 15704342595))) (node (node (lf 13624500363) (lf 11437260579116744491030) (lf 1859683) (lf 3408231)) (node (lf 10268893331) (lf 1745101) (lf 68727060930667) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 50033618231379) (lf 16644980966) (lf 119858445107246)) (node (lf 1450157) (lf 1117015867454455960) (lf 3227941) (lf 16107044950)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 26941189333009) (lf 1810525) (lf 3211577)) (node (lf 11745222791) (lf 1414164371814563866) (lf 1612345848116297798) (lf 3391859)) (node (lf 50031738707979) (lf 13490512009) (lf 8657969257) (lf 102265050841116)) (node (lf 783718705347707014) (lf 14832804051) (lf 139104664527069) (lf 16107044918))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 123709890977949) (lf 3260743)) (node (lf 96766755192968) (lf 1417373) (lf 66528037642281) (lf 3391869)) (node (lf 10478164982626875818004) (lf 15772246155) (lf 16443662547) (lf 12482723875)) (node (lf 15637749897) (lf 12617996333166656897094) (lf 3195139) (lf 138550948364346))) (node (node (lf 5033287691) (lf 1482931) (lf 9298167940976408625308) (lf 3440987)) (node (lf 15944596496403) (lf 1630403) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 53328528744465) (lf 1622158) (lf 112434676557187076642734132) (lf 15704809578)) (node (lf 129204361715851) (lf 66526426767385) (lf 3178773) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 31339772715033) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 68726792478765) (lf 102264782405656)) (node (lf 1417385) (lf 102157552558725185994768402) (lf 13872528070710125199448) (lf 126455514972206)) (node (lf 1941677) (lf 51133398278219) (lf 3244331) (lf 123159932829786)))) (node (node (node (node (lf 2617319431) (lf 15705350250) (lf 2617319431) (lf 2617319431)) (lf 97318524526737) (lf 53332555816989) (lf 3473723)) (node (lf 1140973577) (lf 102816351084699) (lf 15638257863) (lf 3178869)) (node (lf 14698127515) (lf 1044953874296258696) (lf 16175169768) (lf 123155772080156)) (node (lf 3825606697) (lf 14564368533) (lf 1056863) (lf 12482797626))) (node (node (node (lf 40133852274697) (lf 136355146301546) (lf 40133852274697) (lf 40133852274697)) (lf 32439284424723) (lf 139103053766813) (lf 3342667)) (node (lf 3422724115) (lf 16979959965) (lf 132506789404873) (lf 3359103)) (node (lf 10537361549) (lf 7315497035) (lf 16309182643) (lf 704547)) (node (lf 25841543503883) (lf 1777753) (lf 3293443) (lf 14631329882))) (node (node (lf 9597722763) (lf 31339772796967) (lf 1843297) (lf 3408225)) (node (lf 954862087519248530) (lf 630857) (lf 130307900137643) (lf 123154966773776)) (node (lf 417827) (lf 7583932433) (lf 139104933028053) (lf 16241680498)) (node (lf 8633913990596238000266) (lf 136904298930377) (lf 3490073) (lf 16912449603))) (node (node (lf 25839664226311) (lf 66524279021593) (lf 8929278099347788546210) (lf 3391851)) (node (lf 101715094462601) (lf 12027736542807803314182) (lf 110016824881924623227781164) (lf 119856968712216)) (node (lf 1876141) (lf 133604958691475) (lf 16712114409) (lf 136351119769646)) (node (lf 11142112670088899674126) (lf 12765570287955625000986) (lf 3440943) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213e36f821b0ee1 0x17fa428c6c10cd9 0x19c1aa48538d5a 0x2034256881490ab) (w 0x216635686aa90af 0x1a3e35586ad0d1d 0x198242dc6c10bf5 0x12b42bb485d8d5a)) (q (w 0x173c35f85a490bf 0x218e36086a690c3 0x21962e386ab0af5 0x1974433c6c10d7d) (w 0x214435348698b4a 0x12b442f849710d7 0x21be360861890db 0x21c641983670dc5))) (q (q (w 0x5bc317865b0be5 0x1724339487385c2 0x1a9a43bc49d10eb 0x21e62d2886790ce) (w 0x218c305487b90be 0x21f6199840c90c7 0x21fe16c82dd09c5 0xd52440c2f706a1)) (q (w 0x19942ea488380ca 0x22160c781fc8bab 0x1c9a443c3670dd5 0x1692444c801083e) (w 0xbdc1ac488b8d92 0x534065814a911b 0x2246078814c911f 0x224e22c845b0fc5)))) (q (q (q (w 0x224c3f2845d0fed 0x22560e381fe9127 0x225e0b382490035 0x17ac302c6b10c09) (w 0x132244cc16f048a 0x1642251c3150946 0x146a44dc5a70aa2 0x146a44ec219096e)) (q (w 0x13bc256857d0d1e 0x954125468f8b4e 0x227e280851e84ab 0x60a450c43508d5) (w 0xf8423648a38506 0x1adc35c865e914b 0x22a61f1846c914f 0x6a455c0990295))) (q (q (w 0x1d92456c7bb0e82 0x199433148af8132 0x22c62e3860e8cc7 0x1b0432948b384da) (w 0x172e2e586208ca7 0x196245ac6b90c35 0x1d1400d45cb8b96 0x1f8400d47458f7e)) (q (w 0x1f0c00d48b78ec6 0x1ce400d48b98e92 0x46408d87398f42 0x22f60f782c09177) (w 0x1b142d248bf8596 0xbd4222846a8d8b 0x230623683e107b6 0x230e222844105e9))))) (q (q (q (q (w 0x1042451c2871145 0x2302462c43d065a 0x1dba463c7bf0ff6 0x1eec46048c98132) (w 0x23c3a248cb8fd2 0x233e2e48600919b 0x6a468c08f1171 0x234e3dd8741011e)) (q (w 0x3bc46ac8d108b6 0x1dc246bc14b0292 0x9c413648d98132 0x116c04c876c91b7) (w 0x11743c548d991b2 0x11743fd48dd8f12 0x1d3c00d48df8fd2 0x6a470c2f50e9f))) (q (q (w 0x239609288e38252 0x239e16c82db0819 0x9b2474c6c10c15 0x1e342bd88eb90c6) (w 0x12442ce48ed902a 0x1ab432548ef891e 0x191e360864691e3 0x1cd400d48f38d4e)) (q (w 0x1a4c36348f58f0e 0x18062d2860111ef 0x173430148f98402 0x82a47dc2010c07) (w 0x10f417a41cd839a 0x1e241e4879a887b 0x1ae435b48fd8f1a 0x185c35985ec91ff)))) (q (q (q (w 0x2640a745ed82de 0xa8c11181828c2f 0x1e8c3f487410eda 0x23c0a5490183de) (w 0x241610e81829207 0x231a483c7630f02 0x20bc48348c7886a 0x1cd415288a2920f)) (q (w 0x82a39ac7830f22 0x16f430348a38132 0x1e022f8c5f1048e 0x60a483c9070446) (w 0xb82484c7e90e82 0x1d8c0c1490b8c52 0xb1c4834763905e 0x170c2fa49078f3a))) (q (q (w 0x33c20745c382de 0x2436046814a8beb 0x48c487c0ef0291 0x241611189049223) (w 0x244e3d3845b0f45 0x4ac09381230e89 0x49c091801a922b 0x246645a860c922f)) (q (w 0x139248dc26f052a 0x4940a4491d88f2 0x248635c8654923f 0x19c424d49238c92) (w 0x249e461846a924b 0x2052492c5c71249 0x2052494c5ab0b4e 0x1e6a495c5ad0b62)))))) (q (q (q (q (q (w 0x183a496c78d0b5e 0x50406f485390a6 0xc1a0a0c25b0746 0xd1417a492f85ae) (w 0x24c6235835105b2 0x37a0a0c0c70281 0x1ff2499c0c9027a 0x12b424d493586e2)) (q (w 0x1cc43b5801a926f 0x20342d788369273 0x2440e9820a9277 0x1b2633286c8927b) (w 0x24ac40885af1089 0x24fe18c85249257 0x1dfa348c5c90d21 0x1fda4a0c76d0792))) (q (q (w 0x250e38f88170842 0x13a24a2c4bf063d 0x22e24a3c1eb03ee 0x224c0948357006e) (w 0x5340a580cb08da 0x1a9c360867c9293 0x3c407788e29297 0x1c04471c14d0296)) (q (w 0x20543e1889307a2 0x253622d80990e92 0x224a4a7c30506ad 0x25463a487c311c6) (w 0x8340d380390331 0x9c4406868f0422 0xfbc4a4468f8e92 0x25441ab868f0602)))) (q (q (q (w 0x116c04c8815129a 0x83c11081de87df 0x4ac0798035041a 0x52c47180cb0252) (w 0x2641f78811029a 0x205c3a487c31126 0xa5a110c45b101e 0x4ac3d383ef838e)) (q (w 0xa32347c5a3021a 0x204a4a4c17702fa 0x150c2a2846f0a82 0xc84205857b09b2) (w 0x17241ac86a70d02 0xf4401b81c70b9e 0x1e9c12a86190c3e 0x4ac347870101e6))) (q (q (w 0x5340a588e30196 0x1f0c44982710b3e 0x203c40b8749102a 0x95622d82210ee2) (w 0x63c2a0854311d9 0x167c2b6880d08f6 0x202c3a487c30b46 0x1adc2c9468f8f1a)) (q (w 0x15ec35488ed8b8a 0x204c4a8c545129b 0x103c1e884170d1e 0x3bc06780cd0e02) (w 0x2054138859f01c2 0x524449812508b6 0x95404a88d5024a 0x224c40b82210ee2))))) (q (q (q (q (w 0x1ab434c422188b6 0xd5a347c61d04ab 0x148440849538072 0x148a4aac4ed09de) (w 0x6d4292495789da 0x256e033814a92b3 0x257640083670db9 0x257e16b82d906a1)) (q (w 0x1ff24b0c0cd0291 0x18324b1c78b031e 0x259e34b89658d72 0x239c20a811f08ad) (w 0xb6416d82e505ce 0x25a608c814885cf 0xa340d981b5063d 0x10ec17a83eb04b2))) (q (q (w 0x1054207832d069e 0xc7e0928149019e 0x15f221dc2590581 0xa8421d496b8d4e) (w 0x264066894903ba 0x49446b831f0e82 0x1eec0478095115a 0xc7e44982210fd2)) (q (w 0x1a9a4b6c3670fdd 0x5224b7c29310de 0x224c4568125063e 0xc7e110808f012a) (w 0x143a4b8c12b0295 0x15b43f84973891e 0xdc1ab49758fd6 0x32c094801b12ef)))) (q (q (q (w 0xb9c18f814d0296 0x5c40ba828c92f3 0x1d04471497992f2 0xc7c11082e712f2) (w 0x8a429042219126 0x13bc0c787ef0eda 0x18342ca826909da 0x186c2e785c50d6a)) (q (w 0x90421582950c32 0x4ac08f89130e36 0x224c2d1859f021a 0x1fb43c4814b0fca) (w 0x9c43f587f10fea 0x8842c185690ad6 0x63c1068770863f 0xc844464979830a))) (q (q (w 0x19fc33984d3093a 0x183430885c50b92 0x168c4aa897904da 0x25e6120891a911b) (w 0x11c407382c91119 0x1e3440688130e02 0xc7c22d8817101e 0x15a42b582710516)) (q (w 0x53218fc2210b06 0xa843d1458381c2 0x9a40dd81c7046e 0x168c2fd860b0406) (w 0x223642982688c17 0x25ee12081c70406 0xa240c182a51226 0x1fb43c4818f050a))))))) (q (q (q (q (q (q (w 0x1fac3f887e90e82 0x15a42b582710b46 0x25ea4bec8d900f6 0xebc24e497b8b46) (w 0x172434b86730a66 0xebe30686110b8a 0x7724bfc5a304d2 0x8dc4c0c2a103d6)) (q (w 0x4944bd87a712fe 0x63c04780951172 0x1e34406881308e2 0x25f422d8749101e) (w 0xc7c03d88d903f2 0x8842b585691126 0x23c4c0422184e2 0xc7e3a488930256))) (q (q (w 0x23c04a89171301 0x260e3a487c312fb 0x17ac4c2c6b10b65 0x7244c3c16f000e) (w 0x260c3d341c18382 0x7e403d881312f6 0x151c2bd4989846e 0x5bc27984ba9317)) (q (w 0x152c2c944f3890a 0x5ac25784ff0846 0xb841e9898b09e6 0x72426a84d9064a) (w 0x16dc2ec800701da 0x17ac31486770d06 0x18dc2da85b90b7a 0x9c17e86330c6a)))) (q (q (q (w 0x127424282cf061a 0x183c338826d0932 0x171c35386b50cfe 0x17f42ff85cf0b8a) (w 0x116c2d1859f0bf6 0x84416540ed88e2 0x8ec076820102d7 0x1ec11085a30486)) (q (w 0x262422d87f102be 0x9044be87ae81db 0x3b43e88757107a 0x15ea076c23703f2) (w 0x150c35381c987aa 0x235c2a085cf0dfa 0x6c09283810c16 0x1d0423d808f012a))) (q (q (w 0x116c3f687f30fd2 0x224c2b4807b0b3e 0x15ec1d5826c85fb 0x173c2e386a70c1e) (w 0x15042fd85ff0a86 0x22e40e383810406 0x11ec04780950f4e 0x203c3f288151306)) (q (w 0xb9c17e87491016 0x8dc07685691126 0x124c03d85a30b3e 0x25fc3f240ed83f2) (w 0x2342192c80f08e2 0xf4e4c18249012a 0x71c3d383251026 0x17fc10181f9101e))))) (q (q (q (q (w 0x3b4134860f0b8e 0x1e8a192c5a300f6 0xbf4047801b0492 0x1d043dd8095038e) (w 0x1fba17ec45b0fda 0x86c25584f38a4a 0x22423886db0932 0x172433982110fe2)) (q (w 0xbf422d82010c22 0x171c2ff8203064a 0x168c07682690c1e 0x1fb2076c49300f6) (w 0x3b619280ed08b6 0x236217ec6b90d2d 0x259c13540ed81da 0x2362192c5a30a5e))) (q (q (w 0x9aa076c0ed031e 0x1a9c306857b0756 0x1a5434b85cf0b8a 0x15ea2a5c5a30b3e) (w 0xec41d3826b10c6 0x168c2cf854b0a62 0x90418f87a6874f 0x2641d3854b846e)) (q (w 0x204c3f288150a8a 0x205c406856d0ad6 0x2644be45b781da 0x116c3a087bb0f46) (w 0x8dc2dec2410b73 0x148a2e4c45b12ea 0x133c3f781ff0422 0x105c2c7836709da)))) (q (q (q (w 0x14bc298836d081e 0x17142fd86950d6e 0x15ec35386a90b9e 0x1b6c03d85a30b3e) (w 0x25445681250112 0x1bf2267c45b011e 0x236426783d5121e 0x23c04a88ad024a)) (q (w 0x1fcc3fa889308b6 0x25d43f687eb0ad6 0x3b42db85c908b6 0x15142b587f2899f) (w 0x17264ba87f50fd6 0x3b42db845b099e 0x133e0e3820281db 0x3b42dbc45b0f11))) (q (q (w 0x147a076c0ed0f1a 0x14a42b745d989da 0x235c13d87008c6b 0x22e4092878d0c6f) (w 0x19de449808f012a 0x168c297896704dd 0x23640fc854a8d07 0x152e2b488130f1a)) (q (w 0xed42e2866f0939 0x152c29786830d2e 0x1e34409818f08e2 0x203c33b88150ad2) (w 0x19ba33bc8d90fca 0x14cc24e86970d72 0x9ba1d8c3b1076a 0x63c1d7c3b1075e)))))) (q (q (q (q (q (w 0x151440a854b0f1a 0x1f9440785a308e2 0x18dc40a43b191b2 0x15a431bc78d076b) (w 0x204c1d886768d2f 0x23c45c81250d2e 0x18da1d8c0951126 0x4941d8880d0ad6)) (q (w 0x224c04780951172 0x37a1d8c0ed102e 0x424151839f873e 0xc6c02546378206) (w 0x1a5e01881488cef 0x22b24b3c4930add 0x23c46b897d824a 0x9ec44986fd012a))) (q (q (w 0xec422d80ed12ff 0x1fcc2b587ea9307 0x3342de86829313 0x23c04a88ad01c2) (w 0x4942dec14908b6 0x254047818f115a 0x2624238889311b2 0x260e1d8845b1306)) (q (w 0x1fcc4c6c5450fe9 0x8b4287851e931f 0xd443f7832d0a4a 0x126417b84ab06ce) (w 0x17fc2e38671093a 0x116c3f485711312 0x264e26285249323 0x1e8c12b82a50306)))) (q (q (q (w 0x86c0e387ef0b72 0x168c10082030422 0x23643a087e900f6 0xec422d80890db6) (w 0x116c04486db1322 0x11c40c788930762 0x263c2b8898911b2 0xec422d87ed1306)) (q (w 0x1fcc2b487f09307 0x3b44c1897f131f 0x116c3c483b108b6 0x16cc00340ed8762) (w 0xcd41aa43b18b6a 0x16d643286ba8b67 0x26242c9827b07aa 0x21963fa859f0b92))) (q (q (w 0x19ba4bfc11f0295 0x9044c74983916a 0x2646136826f04f6 0x173c190867d09ad) (w 0x165406786b5082a 0x265e076814a932b 0x15040c789790fe1 0x83c12e82570eda)) (q (w 0x7bc20581df0582 0xdc01a82cb06b2 0x4343a085a301c2 0x4a409288ad0256) (w 0x7ac0ef497992fe 0x25e40a649998416 0x1fa4432849308f6 0x1d0447186fd0856))))) (q (q (q (q (w 0x1e244bf871b0fea 0x1f944cb812b1226 0x3b444982e70442 0x22e44aa899490cb) (w 0x53c0c180350356 0x16cc0ef812b0546 0x83410581bb03d6 0x202c3a488930b3e)) (q (w 0x129c0cc4955901e 0x135c0dd820f0072 0x19f41aa83570642 0x13bc2ca86b50b9e) (w 0x255411182291022 0x19f640787490b3e 0x1d242d982a303bd 0x4942fa814e92ab))) (q (q (w 0x241410e89548beb 0x53c01a820d041e 0x1d242d988b91016 0x254c10749798bea) (w 0x241410e8955132b 0x105c2fa88b91016 0x1d2444985b30cfa 0x25e4095899908b6)) (q (w 0x16cc40b867d082e 0x224c432845b0e92 0x9ec1d3467d81da 0x204c40a82410a8a) (w 0x14c2482c56d0ad6 0x116c48249558a8a 0x25e64bb814e920b 0x63c30f88cf03f9)))) (q (q (q (w 0x2414120880d0526 0x265e22d85a3038e 0x20542ff827b1165 0x204c0c7856903fa) (w 0x39c4828997101a 0x1e340e3845b0b46 0x1c0410889710f4e 0x224c22d874911c6)) (q (w 0x9b4431857c9167 0x1dc445982ca90c7 0x116c40b880f0cfa 0xb9c076822110ca) (w 0x7a40ef40ed9126 0x19f635c85fc8443 0x88410648658c36 0xe5c22b48b3841e))) (q (q (w 0x24164bb88ac91c7 0x25c60b18165041d 0x71c3bf48b39166 0x90414c49978f6a) (w 0x63c10149998b46 0x17362e686229337 0x138c311c4ed0b29 0x1fd438d847d0856)) (q (w 0x167c1ac83050fd2 0x15142c9499d88b6 0x47c4ce801a933f 0x14a407682e7024a) (w 0xccc449499d9126 0x3b4035899d1343 0x18642e786b502ca 0x3840a446198296)))))))) (q (q (q (q (q (q (q (w 0x14bc23784e2933b 0xccc0ed85c903da 0x23640fc8203031e 0x116c07685a31126) (w 0x90414781bb02ca 0x1a6430d85c50bfa 0x19c03d861d0b8e 0x9ec0e446198c32)) (q (w 0x52406783848393 0x1a6620a8411072e 0x43444987bb0666 0x116c07686191332) (w 0x52230cc5290376 0x4ac34c49a3819e 0x224c3dd87a30666 0x53a34cc45b01da))) (q (q (w 0x186434c49a581c2 0x2641aa46198a52 0x116c30c8788934f 0xd5404a88d48c33) (w 0x3b419984150702 0x26ae04a83549353 0x26a40358125115a 0x186407687f10666)) (q (w 0x13aa30cc89308b6 0x209c3af833308fa 0x26be0c7849c935b 0x173c107866d0eda) (w 0xd6435a82f70072 0x105c45680950b2a 0x105420681250252 0x13a4237853b09da)))) (q (q (q (w 0x26b43fa833309d6 0x1e24249889305ce 0x116c076859f12ea 0x105c2c7466d8c32) (w 0x4942e784110d6a 0x25429788d50d2a 0x17243c483590482 0x11f42768493094a)) (q (w 0xccc27584e908de 0x1fa43a087f50d32 0x186422d80ed0b3e 0xb9e173866d0a52) (w 0x17260b4848b08f9 0x53230cc86f0d69 0xb9c449466d812a 0x1a5611b888c85cf))) (q (q (w 0x1a66035806d09d5 0x26aa446c1bb052d 0xccc1ac49ad8666 0x3b40a380371363) (w 0x224c09281291172 0xccc1aa49b385ce 0x22e44d9866c936b 0x224c17381250252)) (q (w 0xe9e2a283a69367 0x268c20a49b78482 0x25419988d51347 0x26e64d9889301da) (w 0x53c06789a90709 0xe5c4dc82e70f86 0x224c4d984150822 0x3b607688930666))))) (q (q (q (q (w 0x15f2173c4ad12d5 0x1404272496b895a 0x90415487a49353 0x26e62a1859c9367) (w 0x16724ddc91904d1 0x9ec37e49bd8a02 0x16de2db878c937f 0x14ca4e0c96d0db5)) (q (w 0x1ac4ad49c38482 0x15ac2b4847c92b7 0x10f621c843c88fb 0x22e24e2c5a31335) (w 0x271e01b88ad08b6 0x534094812506b2 0x272644989a10296 0x23544d1c1251345))) (q (q (w 0x272444989a1012a 0x14b427689b891ab 0x26e6096840e9343 0x1a024e4c9190525) (w 0x272e30f86818d26 0x9742ce49cd89b2 0x7ac0f7820a939f 0x274e0d2820a93a3)) (q (w 0x83c0d280350331 0x1ac10749d58416 0x90414a49d79166 0x135c4e5829693b3) (w 0x276e35c867e9397 0x271c0a649dd8c1a 0xd5444983350bea 0x277e11780ae938f)))) (q (q (q (w 0x52a4e3c9c706ad 0x224c1aa89c70812 0x15b423d8540938f 0x2624238898e93c3) (w 0x278c0c785bc93c7 0x1f942db8989131e 0x49446c88d50fda 0x23c3a080950036)) (q (w 0x16de44987bb138e 0x25ba2dec5cd0525 0x71c3c481c90482 0xe0406a87f10b72) (w 0x23642d1859f081e 0x49446a87ed0fca 0x23c3a080950036 0x16dc44987bb138e))) (q (q (w 0x279625f851e92df 0x182a4f3c3670fde 0x9ec0c786a70d82 0x279c3f587890392) (w 0x167c4b7843d0b36 0x1fb446c807b01da 0x22436d87e911aa 0x1d0404a801b024a)) (q (w 0x224c3dd89c7011e 0x12a22dbc7e50b6e 0x14344bd84bf030a 0xdf40fb85b905ea) (w 0x2354207859d01aa 0x23144e388d900f6 0x35644980ed024a 0x12fc02481a90951)))))) (q (q (q (q (q (w 0x10f41f5896d128a 0x1fb407680d50872 0x224c04780950036 0x271c04486db01ea) (w 0x16dc4ba856b0a86 0x1fa42b6847f0fca 0x9ec3a087bb11aa 0x1264c487eb0f12)) (q (w 0xd3c180843d0821 0x1fa407687eb0092 0x1d0404a801b024a 0x224c3dd89c7011e) (w 0x6c4d188928093 0x1eec0478741012a 0x19f433f40d5938e 0x71c4b085b881db))) (q (q (w 0x23543f687e511b2 0x1d0404a801b024a 0x224c3dd89c7011e 0x271434a89e08353) (w 0x1e241c0827b031e 0x168c4f184710fe2 0x1fb446c889300f6 0x25400d87e911aa)) (q (w 0x1eec4e3808f0e82 0x6a402485b70a86 0x17f44e2878887d7 0xfac26c867f0b8a) (w 0x12406a83210352 0x236446a87ed00f6 0x4944874049938e 0x1d0404a801b01ab)))) (q (q (q (w 0x224c3dd89c7011e 0xa82024c0490dfa 0xd9c42141a98256 0x10e6108852487d7) (w 0x16de16c82db0829 0x15ea2dcc10d0291 0x8dc1d589e10a86 0x1a9c307826904da)) (q (w 0x17ec2ff85cf0b8e 0xe0448981c7138a 0x15bc40a83b507a6 0x202c03d85a30b3e) (w 0x4940fc88d5101e 0x1f0c04a87490036 0x124c449808f08b6 0x1244e388d9031e))) (q (q (w 0x204c23883ae8757 0x63c1d585690a96 0x203c4e388d90b46 0xeae46a804908b6) (w 0x1e321d7c6b10c75 0xeae024845b0756 0x7e446a8961063d 0x1d2400d812511b2)) (q (w 0x271c04787c3012a 0xc7e024845b1126 0xc7c48982410525 0x1e342b688130b46) (w 0x12422d83ab101a 0xc7c48943d38c36 0x236446a880f038e 0x152e024845b138e))))) (q (q (q (q (w 0x235c13580e70e01 0x183418f89130482 0xed42a583d30b8a 0x15b42b5878d1026) (w 0x6c09283ab101a 0x1f0c3a4808f012a 0x271c024845b1126 0x26449c40498b46)) (q (w 0x2324092831f812a 0xeae0a6814900ca 0x22421dac3330829 0x5944c043d3812a) (w 0x167c4b5454b8542 0x171e27785948b8b 0x11b22e7c09506a5 0x1ab433845fb8626))) (q (q (w 0x183e21982f48c17 0x132230dc39b05e9 0x18ee28f85230362 0x19c61ce831b05e9) (w 0xbd233ec3df05e9 0x259432a467f8626 0x1a561cb82f48cab 0x1aba307c4310c1d)) (q (w 0x8dc150474191f6 0x22464d084d28e93 0x122449c1d7041d 0x23c1ab48d588da) (w 0x236604c835891af 0x171247dc18f0f99 0x1d062d1818f0e82 0x244e3a2845d1159)))) (q (q (q (w 0x1bc637d86f10035 0x165237dc2590595 0x214c13649458d6a 0x1c4c2862890a7) (w 0xfc01d862985c2 0x3dc07c80db01ae 0x95c12540db82a2 0x8e411f89868497)) (q (w 0x166412e856692cb 0xaa4153845492d7 0x5c60b8801a92db 0x11b24b7c0810295) (w 0x25ee17482ef07da 0x5324c0c8651331 0x7bc16549858196 0x26861ce859c9333))) (q (q (w 0x11b24d1c3950819 0x11743d249c78632 0x44c38d49e18f46 0x11743fe49e38fc6) (w 0x11743b749e78fd6 0x117437f49e98eda 0x117440049eb8dfa 0x122c23d49ed8fde)) (q (w 0x5ec02382f488f7 0x27be06780f2808f 0x114622882ef08a5 0x5ba229c33306a1) (w 0xd1420745f18be2 0x219c2bd49f1882a 0x27ce2a288678b4a 0x1b0a434c86908c9))))))) (q (q (q (q (q (q (w 0x16941fe89f59242 0x11642d5841d13ef 0xf413f80f893f3 0xffc32a826a807b) (w 0x195616183710482 0xa82287c34b0a1d 0x27ee095841509c2 0x134a4fec2310a41)) (q (w 0xc5c02649ff89de 0x1492017c1b3005e 0xdbc314404d897a 0xf6c17a462986e6) (w 0xf6433e4a0187c2 0x147c0f9850e8cfb 0x10742004a038a4a 0x274e4e9820e940b))) (q (q (w 0x12a441c06d1105 0x189431f4a078366 0x18fe003832b0b82 0x1b4a504c50709c5) (w 0x14043c04a0b86ce 0x28362d685a70ef6 0x2176325885d08c9 0x193a507c22f0595)) (q (w 0x1692364c5a50d92 0x10ac4344a118d86 0x1e0415887129427 0x21a2158c41d083e) (w 0x1ae43614a15883a 0x18c417046c38d6e 0x285e23387708c63 0x125c2d288f70ce5)))) (q (q (q (w 0x2ba47bc77b095a 0x21ac2be4a1981fe 0x1ddc3bd84ad092e 0x1dac183835090d7) (w 0x193e332864e9437 0x1b0e2d286c30b29 0x119a50ec1d9112d 0x1b2a50fc39d0742)) (q (w 0x169414c8a218b9a 0x28961df846c9447 0x149408581af0305 0x9c425586f30a0a) (w 0x15ec2bb81c90ef6 0x1adc35c86a910be 0x1dd4398841d0b1e 0xe742ae854309da))) (q (q (w 0x285c2ad8781074a 0x15a43bf87650eee 0xe961d0839d0ede 0xe841d28941142d) (w 0x25821d2c569073a 0x1dac398801b01a2 0x1a64034814a8abb 0xb2a34cc4db0aba)) (q (w 0x1ae610886b784e2 0x1a2c353851b0afa 0xb0c154876692c3 0x1b0435f87650b4a) (w 0xe9434c85408d7f 0x18521d2ca1b09b6 0x9ac36586158c4e 0x39c13d86998b4a))))) (q (q (q (q (w 0x289e23687708d83 0x23963b5873111c9 0xe9650d83330749 0x19361dd86930c99) (w 0xd5c50dc0370299 0xd9c36980871453 0x6d41654a2b8ef6 0x28be1188525145b)) (q (w 0x1b04518c3d30de5 0x2418f8a289467 0x119a1d2c3a50016 0x15b41d24a35877e) (w 0x28de30a826e874b 0xe9450685690efd 0x28e604486d2874b 0x28ee1a889ab060d))) (q (q (w 0x28ea51ec46b0ee1 0xe9417a8a3f868e 0xe962b687750ed6 0x1a8a520c12b0ecd) (w 0xb842aa862f0cb6 0x15dc2be835b04a6 0x12b42d886a706c2 0x291625684969487)) (q (w 0x291e33088f10771 0x1b4c524c08906a9 0x28fe3b58a3e9497 0x13ac19b8a2b0035) (w 0x28ae3b5873103da 0x14442c586bf1485 0x1dcc3b489411456 0x1dfc3bd8a0d0eea)))) (q (q (q (w 0xe5c4f48a170eee 0xe241bf837b072a 0x1dac3ba8a3f05ea 0x15b41d2853b0a52) (w 0x19c1ac46bf8ad2 0xc1c00d833709d6 0xff41908a3a860f 0x192e32586ad0cae)) (q (w 0x192c1dc80e71461 0x1d943b58731060e 0x285c4a0841d0eda 0xe541cb876f13d2) (w 0x1e0417a837f06f6 0x14ec35f85010a06 0xe941b6856d0ad2 0x1672183c76b0eea))) (q (q (w 0x2154274437f8ab2 0x192e19084e8874b 0x28ea32bc2c31481 0x283617a86bf865e) (w 0x285e19884330819 0x1692317c62f05c1 0xc1c31d46c78d8e 0x7a42914a2b8eea)) (q (w 0x196633286589463 0x169251fc12f0829 0x28c42744a219442 0x290643d877a9463) (w 0x1dda47bc8f70eed 0x18ec3bd4a419482 0xd9c51c83569487 0x23de3bd88f705ee)))))) (q (q (q (q (q (w 0x164a51cc2c30ecd 0xa52526c41d0d76 0x29143bd4a219442 0xcdc1d24a4f8eee) (w 0x21f42188770874b 0x27a63b689e908b6 0x21ac33982630c99 0x27d41ff4263949e)) (q (w 0xe6c236464d8b4a 0xc7c4bc467388d6 0x1bc50e829f0492 0xa7e27284e30a82) (w 0xa8448b809506ad 0x98c17b8a3b09c2 0x1d9c14f846f0a7a 0x1d943b587310586))) (q (q (w 0x1db42b4877f1282 0x98e3398771060e 0x1bc11b8a330ab9 0x11bc27284e30a82) (w 0x1dc43b2826311ee 0x1db42b4877f0ce6 0x12ac2904263860e 0x1dd431d8262853f)) (q (w 0x1dac5068569060e 0x27a450642638eea 0x283229ec76b0eea 0x98c3b58775143e) (w 0x29343c0455d8a7a 0xccc17a876f0ab6 0x217c35586ad065e 0x290c2a1876b0eea)))) (q (q (q (w 0x138c2ae87711282 0xc1c3ba82630a6a 0x14f42b4877f0eee 0x98c2d68a4284c7) (w 0xc1c3ba85690efe 0x12f428f42638ada 0x14d636483b6897b 0x11ea29ec2dd0b91)) (q (w 0x58c0cb447b82d2 0x66e0b1819a832f 0x158a1c1c2db0705 0x12442b2455d8922) (w 0x11fe0b4847e8ac7 0x76a126c1670499 0x5940ef41db82ca 0x7760b281dc83bf))) (q (q (w 0xe1a1c2c2db0709 0x58c0cc438785b6 0x128e24684a28333 0xce22b2c4910acd) (w 0x123c286433985b2 0x144624785108a1b 0xc7a264c48d0991 0x1244338431f811e)) (q (w 0x11f60b4847c8acf 0x25aa110c1650441 0xb1c32b43a18742 0x72e0ae81ca8b93) (w 0x12e232bc5ad10bd 0x12242aa44b9890a 0xcae168832a8aab 0x12ea194c2d10651))))) (q (q (q (q (w 0x12242ab44bb890a 0x154e24485528aaf 0x912123c15f048d 0x121c27f424582be) (w 0x13f624384fc89ff 0xdda1bcc2d306f1 0xb3c17f437785a6 0x11d60b0847485ff)) (q (w 0x11da239c16108e5 0x16bc0e4447782c2 0x19c604688928393 0x2272355c4591409) (w 0x16b443647318b5a 0x21b64b889d490bf 0x92a449c08f0b65 0x57c44c424b82ce))) (q (q (w 0x227616189909133 0x246a31fc2d10c7d 0x5740e048f78586 0x245e22c8a148383) (w 0x24c2314c2d30c51 0x16fc003491b85d2 0x17062e080068b7f 0xa2003c5bb000d)) (q (w 0x17ac0b740298ba2 0x17462f7816e8b77 0x79a0b7c5f302dd 0x18ac17041e78bf2) (w 0xb8631682e08bd7 0x17722d2c6cb0b49 0x1a4c0f345dd8d5a 0x177e33285de83cf)))) (q (q (q (w 0x17822f2c6650bc9 0x189c2f345e18c4e 0xa631380288bcf 0x18ca2f7c6b10ccd) (w 0x1acc2f545f38d62 0x174635285d08bd7 0xb82003c689000d 0x196c2f442e18d12)) (q (w 0x17e632d86448bd3 0x18ba2dfc65b0b7d 0x18942e946278cb6 0x170631285c08ba7) (w 0x6a0b1c1630035 0x5a400d417582ea 0x5960b2801a82d3 0x6a0b3c1670035))) (q (q (w 0x1cec00d417382e6 0x18ae3a6801a8c4b 0x6a316c7530035 0x1d6c00d462f8ebe) (w 0x1916388801a8c67 0x6a32dc7610035 0x1b4400d46658eae 0x3600681828037)) (q (w 0x60a009c0130305 0x1cf40c14017802e 0x11d616a84748307 0x11da239c2d508e5) (w 0x120c23a447785aa 0x11ce241847288eb 0x1d3a23bc48308ed 0xb7423d46678f92))))))))) (q (q (q (q (q (q (q (q (w 0x11fe245847e8d13 0x11f2251c1ab0945 0x12441d0447d85ba 0x5a616e81688743) (w 0x18aa312c2cd0c49 0x1f240c1462b8f8e 0x18b63e6862c8307 0x18ca317c7d90c5d)) (q (w 0x1c6432246338faa 0x196e3ee865a8c8b 0x6a332c7d10cc9 0xb141f7401b8db2) (w 0x1a4e2d5891687df 0x1952352c2f11235 0x1324292465588ba 0x1ab64b981f302ee))) (q (q (w 0xa52358c2c30ec9 0x111c23546b38226 0x1b4620b846a8d97 0x21ca36cc9211421) (w 0xd5a258c4b10966 0x23cc1dc4711863e 0xcb451d473b8af6 0x1dd433982f48e7b)) (q (w 0xd1451d474d8ed6 0x1d3e235874d0ed6 0x52a3a9c43308d5 0x1d6e03d8757821a) (w 0xd5c1a880690671 0x14940f989728ebf 0x1a0436347618a3e 0x1f1e3bc877b13fe)))) (q (q (q (w 0xd52479c1f70a19 0x17c0a249178642 0x19aa48dc11b0296 0x19c0ee496b8b82) (w 0x25c60a582a1054a 0x4c00b800d1271 0x25e613d886692e7 0x1b0a4c8c00b0261)) (q (w 0x1b0e3bc877b09de 0x103a36cc6d90801 0x1d3a4eac10d06da 0x13b42c7474f8ada) (w 0xffc49183b893d3 0x1cee073873a9247 0x1dd4142828912e5 0x23b64768a1093eb))) (q (q (w 0xff429684cd0b1d 0x1ac43b344cd91fe 0x281649783568d63 0xce450ac0690012) (w 0x1acc29583fe943b 0x14142914a1f8b26 0x290e0f685109467 0xee2526c4e309d6)) (q (w 0xcc0b14a4f81ce 0x1cee13d873a94a3 0x19ea529c5430a59 0x189c342467b8c4e) (w 0x25ac23944fd89fa 0x240478a048d0b 0x2816042814c92d7 0x11c432b894b13fd))))) (q (q (q (q (w 0x26ac49c46578a8a 0x1d924a5c40b1106 0x21ca4bcc54512f2 0x8d227cc4fb09f2) (w 0x267252ac2cb03de 0x23cc2ce4a57821a 0x157e2af859c91e7 0x1482526c3331499)) (q (w 0x44c50f4a598a0a 0x9742ae4a1f8842 0x1dd44b9455d8b3a 0x296e15d871292e7) (w 0x68c25c4a5d883e 0x112c22682f48347 0xb2c14389728897 0x170c343444d856a))) (q (q (w 0x1a1e1cd89a08973 0x13bc2c749a18aba 0x297e25585d88b1f 0x25ca52dc15314b5) (w 0x147a530c2870506 0x8cc2924a63862a 0x11e623c84e294cb 0x15dc2be82530aa9)) (q (w 0x1ddc2b6877c94cf 0x140426b877894d3 0xad44b94a6b89da 0xeec061837894db) (w 0x8cc22640c3876e 0x296c37981550da6 0x98c18482e0889b 0xedc061836d0c86)))) (q (q (q (w 0x30e3be87690ee6 0x1dac17a837b04c5 0x47c2074a5b8eea 0x15dc0d1857a94df) (w 0x29c615989728347 0x68e2f586790345 0xb2c15a822f12e5 0x19a423946798572)) (q (w 0x140c19884e294e7 0x29de11982ca94eb 0x229e2c988a708c9 0x29e650888ff133d) (w 0x11922c7c5450b1d 0xbac2b24a47948e 0x29ee12b824c8acb 0xc6444f4a7d8542))) (q (q (w 0x1044069838494ff 0x10cc1988a171503 0x25e43794a1785de 0x1e0423683bf07c2) (w 0x138c0e8851092f3 0x50408541d189d6 0x12fc3b041418212 0x29fc2364a8385d2)) (q (w 0x42c06380de950b 0xdb453740df8212 0x13ac1a58a4294df 0x17dc0e54a4389c6) (w 0xa2c0a041cb8ba2 0x14b42c684d28bef 0x103c208836d0642 0x16362158713023e)))))) (q (q (q (q (q (w 0x10441b683211121 0xa2c3794891881e 0x2a26281851e950f 0x2a2e1f283dd05e9) (w 0x1032546c28b0595 0x4842074a819502 0x28261988a088243 0x2a3e36282550a59)) (q (w 0x1492548c7530cf9 0x147c2828973035a 0x2a5620b84669527 0x2a5e17582ef0e99) (w 0x2a6615e82bf12e5 0x2a6e20f82bf0e25 0x220254ec4170b29 0x27e41db8a9f8642))) (q (q (w 0x2240a54aa186e2 0x290c1778a809547 0x295c1ff4aa5949a 0x2a9e32786590772) (w 0x2a86445864f1541 0x2a8a554c50305e9 0x55c38986d3023e 0xefc5504aab82a6)) (q (w 0x1cf417a4aa18eda 0x2aac37983e507ba 0xefc3ba876b10d2 0xd441898a3a955b) (w 0x2ac61ca887c955f 0x15ac5508aad0edd 0x2a863be87710f02 0xdc4553caa71115)))) (q (q (q (w 0xefc3be876d155b 0x2ad61968a809567 0xf941ee843d05ea 0xefc555886887bb) (w 0x2acc3b783dd0de6 0x2a843b887750ed6 0x18e416f82fe87bb 0x16c06085c10c7e)) (q (w 0xedc1fe83ff004e 0x239420a42df8772 0xbdc1db83e586da 0x76a31cc3511356) (w 0xebc1954aa183da 0x14f42714ab39216 0x14cc1288556956f 0xf2c52745578a5a))) (q (q (w 0x2ad61778ab4949f 0x10f621e855f05e9 0x2a1a2afc0891415 0x2aca543c8690796) (w 0x2ae61ff805b06b6 0xff2552c3331549 0x24841e383c11572 0x1dcc3bd8a11155a)) (q (w 0x25ca55cc3710ed2 0x27d4118858904ba 0x138c26185050a4a 0x25ca55dc76b1476) (w 0x76c151851f0362 0x13b4272852303d6 0xff432986b50b2a 0x11f455d8321066e))))) (q (q (q (q (w 0x132c55c83710eea 0x2aee3c0856b0eda 0x7ac0ed82ad12e5 0x138c27284c5066e) (w 0x2ae455d8501113e 0x132c3b6877508fa 0xbec07583bc9573 0xc8c193890b0762)) (q (w 0xf0429983fd0486 0x23c412a8921078e 0x11c43628a11155a 0x1dcc1b88ab90ef2) (w 0x15ac3bb872f0ed2 0x1622191c76d0eca 0x115c1558a930ac6 0x2a040ed859b149a))) (q (q (w 0xba4175831500ce 0x1dac51d835106aa 0xccc27584e303da 0x1dbc3ba847d0ad6) (w 0x1dc43be83dd0646 0xf9452985888557 0x26ac3628255150e 0x2aac2fb86f287cb)) (q (w 0xc5418b8a8107ca 0x1dac51d835105d6 0x155a18bc76d0efa 0x125c17083a90d42) (w 0xb8623285150782 0xae44b981af01bd 0x2a3414582bb056a 0xc241708aab0de6)))) (q (q (q (w 0x13b4278843d05d6 0xcb43e384d30f02 0x1dd43b583170642 0x1db42b887690ee6) (w 0x1b1412a860b08e2 0x218432e8a1113b6 0x1dec3be87790eee 0x7cc4fa858881bf)) (q (w 0x2a0429287610b2e 0xba417584c314c6 0x7ce3b58a3b06a2 0x5bc2a6823b0a5d) (w 0xe243c084f50c4e 0xbd421e818b05f2 0x12ac2618499092e 0x136427681e50a3e))) (q (q (w 0x7cc190832d09a6 0x1dcc3ba876b01be 0x11c43b6872f0ed2 0x276c36282550c16) (w 0x1df43bc87771422 0x1d94191876f0556 0x1df43b883dd0ad6 0xedc01382fe81bf)) (q (w 0x141c2ae41f38772 0xdc416f42ab85ea 0xb8642a84ea85bf 0x1a1c1f342ff866e) (w 0x2ada18bc50114fe 0x2ac2191c3210926 0xc041a843898736 0xf76069894a8753))))))) (q (q (q (q (q (q (w 0xf96199887d0822 0x1e0221ec2b914d9 0x29e43c0445793d2 0x12cc0c5849889e3) (w 0xccc1b38a4a8a0f 0x1df43bd8aad0ede 0x1dc406f89410eda 0x227c22b851e8a9b)) (q (w 0x1a9c35a85770956 0xc8c1fe445790c2 0x191c265837105be 0xccc31c42df8ca6) (w 0x197432382df0ede 0x14043be872f0ed2 0x2a64226871285bf 0x227c29181b103de))) (q (q (w 0x1e0428082df08ca 0x1dfc2a684570a8a 0x37c4a0876d0efa 0x9c433c42df8ee2) (w 0x78453086788647 0x189c25b854902de 0xc8c4c5857d0af6 0xd6c1b087810da6)) (q (w 0x2aac2c786f306ce 0x21a435386b50ede 0x1dcc3bd8861155a 0x11363bc872f0ed2) (w 0x10f222bc4f10ef9 0x113422b84f1945e 0x1db43bf877d05be 0x37e3b880df1282)))) (q (q (q (w 0x154a16fc2110a35 0x186a226c6270d46 0xbdc29a4457868a 0xd4417b80c28a6b) (w 0x222c2a7864f06b6 0x1dbc199877b1482 0xcdc1aa40c38a52 0xe0409684148a9b)) (q (w 0x155e1a3851e825b 0x55c18f80ef0de5 0xbd426187608ac7 0x165e17486be8987) (w 0x140453f868705e9 0xba417783e68bef 0x186e1a386ac87cf 0x52a31cc1190e25))) (q (q (w 0x155c3b046799106 0x28ec30d863a8aaf 0x1a1e26089fc8c37 0x148a350c2490541) (w 0x21844b046ad8a02 0x13e416f46bf89de 0x15f413882790596 0x154434586a70612)) (q (w 0x2904430836f04c6 0x1de40618aa706da 0x1dcc3bd84ad0d7e 0x1ddc3b2872f0ed2) (w 0x15a42b68a2a8187 0x30c3ba876b0c36 0x15a44a0877f0f02 0x42a16fc56d0eda))))) (q (q (q (q (w 0x9c413d86f304b6 0xc6418e89730afa 0x147c118822d0956 0xb7c3b286230a46) (w 0x1db43bf87810186 0x216432f88ff0ada 0x15a44a084650cc2 0x52230dc77101be)) (q (w 0x148c11986d30ac6 0xc7c0aa86388ac7 0x148c2b182330da6 0x55415987128ac7) (w 0x14144b980890da6 0x24e2311ca2f0ac6 0xd541818337111e 0xb7c30d862306ae))) (q (q (w 0x25043bf87810186 0x37c2b6876d0ad2 0x147435b461b8ee2 0xd5c35385630afa) (w 0x12ac18a886910c2 0xb7c174861b0ec2 0x1db42b687810186 0x15a43bf87711282)) (q (w 0xd1434a40c381be 0x14dc29d859d09c6 0x1dd43b58263060e 0xc1e43c857c85bf) (w 0x25041b386d30646 0x15b43bb877b095a 0x30c27885690efe 0x1a8a061c77101be)))) (q (q (q (w 0x2b402540df8c4e 0x30c20b83e4815b 0x15dc18881a287cb 0xd9c3bd41a38d4e) (w 0x2244d283b88a6f 0x14dc44586d30c9e 0xee229bc76f023e 0x15140d18647133a)) (q (w 0x1dcc249856b0efe 0x1db429b85130ed2 0x105c08f840f06da 0x10ac389877d0ede) (w 0x30c20e8423084e 0x16320d1c7710f02 0x11c450889db05fa 0x47c20883330ef2))) (q (q (w 0x1dbc20b842b0e26 0x14de3b880c3083a 0x14dc3bb84610345 0x1dc406187810efa) (w 0x4861c081208347 0x29bc1db82f70e21 0x4843b6888b0c9e 0x1dbc21587130346)) (q (w 0x105c3b88781083a 0x30c3b884610186 0x14de04483568347 0x138c272833703b5) (w 0x140454d82b10a77 0x30c23087708563 0x1dc452e80c28ac7 0x14da2c6c1a30ede)))))) (q (q (q (q (q (w 0xf942c6461b85ee 0x18e6092831e8c47 0x103c31c894f11c9 0x1634061841706da) (w 0x157e2af877a8cbf 0x14940d2c1a5032d 0xdf417a84bf0952 0x18e4207831f012a)) (q (w 0xcb41ab87750ed6 0x1dc41ab855f06a2 0x11fc2c680c3082e 0x1db429a86230ed6) (w 0x15ac4a0431f8cbe 0x1dea18fc771063e 0x125c25585150a3e 0x134c1ab84ed05ee))) (q (q (w 0x1b144ed860b0c72 0xc843bc84711422 0x105c206840f10fa 0xc7c3bb858d0186) (w 0xf74448437d8efa 0x11c450889db05fa 0x105c1be86230ef2 0x1ddc2c681a30186)) (q (w 0x227a18fc77d063e 0x14e454c8263098e 0x1c4c20b82b1137a 0x186c43542b1883e) (w 0x17bc36984770646 0x1dfc184890b06ce 0x1dec2b6856905be 0x1da43b984cb0562)))) (q (q (q (w 0x106c0d1831f0a52 0x1dc4061876f0832 0x14241bf863a8563 0xbbc19c42df85ea) (w 0xb7e51d82df142a 0x150c2ac8a410efd 0x1b4c191857c86fb 0x2aa191c367095a)) (q (w 0x18a4020805500a2 0x3ac10884b314d6 0x299c1b583f701ce 0x19041db83bb0a4a) (w 0x298c18a85d30d46 0x18c431385eb05ee 0xb7c17483090ebe 0x21644ed83230ef6))) (q (q (w 0x1b1450885d50c9e 0x1ddc3b6877f1116 0xac42b685690eca 0x1da43b987750ed6) (w 0x68c2c584170e5e 0x106420d831f0a52 0x158c3b880c30ede 0x23141ee840c8083)) (q (w 0x15b418f4051865a 0x34414d824a80ab 0x1c42055c40f0a82 0x104419a89390606) (w 0xdec1c083dd05ea 0x1443ba876b0156 0x1dac23d80c3082e 0x1040d1831f07ca))))) (q (q (q (q (w 0x1541be404180aa 0x1060d1831f0082 0x10602084f10345 0xc7c02085691281) (w 0x1dc406184630ee2 0x1461b883b88083 0x134a02ac371076d 0x102055c49714be)) (q (w 0xdc439d40c388d6 0x218417340d18a8a 0xa6e3bf877b0347 0x147c2828a2f14e1) (w 0x1df42b687770536 0x1dbc3b2827b01a2 0x1dfc18c83bf0f02 0x19f43b68a010de6))) (q (q (w 0x11b418984370ebe 0x10406184470e9a 0x152068c76b0eea 0x1a9417b876d0d92) (w 0x11b423583bf08aa 0x3443b78041152e 0xac62e582968537 0x1d3433e89790efd)) (q (w 0x1dac3ba80410866 0xa6e020846b0536 0xc6418984530ec1 0xa6c23642df8e9a) (w 0x39c136429b8082 0x2a5c22a846a85cf 0x1df43a782e901a2 0x1b0a068c0410536)))) (q (q (q (w 0xd44199846b082e 0xba43c0831305be 0x10414d877d0e9e 0x346020846d01a2) (w 0x1043b58775124e 0xb7e02083df0537 0x27da155c8c30555 0xdc419080c3082e)) (q (w 0xaac189876d06a2 0x3443b58775152e 0x30e3be82df0082 0xba4155c3130ebd) (w 0x30e3b780c30536 0x1dd414dc3df124d 0x29fc3af42df8ed6 0x11b2181c2e90626))) (q (q (w 0x1d92061c0410186 0x1bcc1ef877f04f6 0x12b4183874f07c2 0xefc3bd856d0eee) (w 0x30c3a783df0efe 0xc7e020846d0082 0x11b417485f70555 0x1dd4061874f063e)) (q (w 0x228402080d10ed6 0x10f2020c04101a2 0x8c421e40c3898a 0x16bc3bf80c30a4a) (w 0x16ac3c085b10ef6 0x25cc2b0858881a3 0x1494285823113ea 0x11b2061c0c30a3e)))))))) (q (q (q (q (q (q (q (w 0x173414b429b8536 0xc8e0738654863f 0x2aba068c0d10081 0xd141a5836b897a) (w 0x1dac1bdc67d08d6 0x1dec2d3877f0eea 0x3443b880410b52 0x3443b8878108da)) (q (w 0x34416f877086fb 0x34451e42df86fa 0x16b43bd83031186 0x1dd43b582df0efe) (w 0xdf406887710082 0xb7e068877108da 0x1dac2d38a910efd 0x22843c0437d8eea))) (q (q (w 0x104068877106fa 0x30c3c040d185be 0x16c42d5877f0ef6 0x3440208a270b5e) (w 0x30e1178a0a8083 0x25ca068c2a30d61 0x1dec16581ef0186 0x229a061c04101a2)) (q (w 0x1dc2068c42b02aa 0xa944fa40c38186 0xa9c35842df8d62 0xdfe2d0895086fb) (w 0x29a21eec0890299 0x15f42bd84ad0a8a 0x13e21f2c66110b2 0x1c4a1fbc5510a9e)))) (q (q (q (w 0xffa21ec42b06fa 0x16841f244b38226 0x7d405a43e58082 0x1bcc143808912e6) (w 0x11940aa81530da6 0x1c4c16f877f07ca 0x1684164825906fa 0x10421e82710082)) (q (w 0xb7c4a0437d8ef6 0x1dc4061804106fa 0xd9c36a40c38f02 0xf9608c88f486fb) (w 0xdf221ec1bb03fd 0x75415044f18112 0x12d425b84f88a6b 0xf9608d83e48a73))) (q (q (w 0xdf63c6837d0f2d 0x1e220ecc1d90541 0x156607786f50796 0x157e223844305e9) (w 0x23d212bc2570541 0x15863c880170026 0x6922b1c5450a59 0x8220d2c033040e)) (q (w 0x342b042078452 0x163608682968ac3 0x53a250c4a10411 0xd622e9c12501de) (w 0xe541c145d58122 0x274c0cc820e8c47 0x18e6235878c8c53 0x103620880d30819))))) (q (q (q (q (w 0x19f232ac1df0411 0x4740a5465f9512 0xe6c1ca840e8cc3 0x1a5604c8356872b) (w 0x11ee23d85410add 0x1ade093812311e9 0x1afe04c89950c51 0x158206fc0df14cd)) (q (w 0xa1c16545618f22 0x23d2364c22f0d87 0xd1433f46d39106 0x23f233fc35506ae) (w 0x22c10647118ad6 0xadc15985608e5f 0x127c18a8a3a8e9b 0x1dce25381988ec3))) (q (q (w 0x6623bac03701e5 0x64c10447778356 0xa9415185608ef3 0x5140fa80768ef7) (w 0x51608983ee80ef 0x1582369c0cb0da5 0x148a3e3c283050e 0x18642e348558452)) (q (w 0x23ac2e2461987de 0x904297486b831e 0x151413d832490f3 0x59e066816690fb) (w 0x83a448c1d314f9 0x236244fc16502c6 0xa5a453c2d705b2 0x71c40748c590ca)))) (q (q (q (w 0x25451448e58f4e 0x25064dd829491d7 0x21960ff88650525 0x252e2d1898103fd) (w 0x25462758aa109c5 0x1b5a30cc42b0c31 0x90429849618436 0x260627684e892f3)) (q (w 0x6ec3a4498b8642 0xd4a3a4c1fd04de 0xbf429843538642 0x269630181fc932b) (w 0x261a4ddc24104d1 0x19ba4f4c2d50906 0x7dc288466f93b6 0x21962d1886493ef))) (q (q (w 0x10fe08f843f0821 0x104221ec43d0541 0x282e51f8385072e 0x2856004801101e5) (w 0xec0de81c5130d 0xa4c14a80d9017a 0x22d407b803d01f2 0x9ac309860d0bbe)) (q (w 0x2f60c7880c807b 0x289e07780f10e89 0x2354515c6cb1401 0x53251ec7bf0092) (w 0x244a520c20100f6 0x52c1ab80370196 0x2544a74a4b829a 0x17ac320836894a7)))))) (q (q (q (q (q (w 0x10b407c803f09f2 0x12422f8a35085e 0x11743de87430ff2 0x19cc33f403f882e) (w 0x2241b4c46b08da 0x1442217c049085b 0x76c2728951065e 0x11f443e88048bd7)) (q (w 0x71c3ff85eb08de 0x201c0fc824110ca 0x9ec1e887408bd7 0x15a42b6880513ce) (w 0x8c44f685eb1006 0x1ec04a88cd002e 0x2784108845d11be 0xaec4f58a4b01ce))) (q (q (w 0x237c51e82a70566 0x117446e82cb03de 0x41c0bc86768bd7 0x245406482c10206) (w 0x289c1e981491226 0x1efc21780491182 0x32616581ef11be 0xd141a5836b12f5)) (q (w 0x11b4235867308aa 0x1241608179046a 0xdae0f788df085e 0x237c00680171225) (w 0x21f614d80488c83 0x200c2b6886b13cd 0x201413d803d0482 0x190411889ed10fa)))) (q (q (q (w 0xdac23682b5077e 0x1fe402485a313c2 0x7bc0fc87bd0e86 0x1b7438e89eb02a2) (w 0xdae46f87bf085e 0x1642435c5a310d5 0x178447f899f007e 0x15ec11d86af0d52)) (q (w 0x15b44018545074e 0x167c13d886b13ce 0xfe073815108ba 0x19f42358345155d) (w 0xefc01f88050ad6 0x1efc21786dd0092 0x27b4236845d11be 0x1904403819d0462))) (q (q (w 0x39c1b582a30552 0x17ac38e80c913d6 0x12446e82cb03de 0x24bc352403f88ba) (w 0xf4c1ed8a0107c2 0x230a064c8df0092 0x25ec23580490556 0x124460846d10fa)) (q (w 0x11ac024436b91be 0x15142da858e8bd7 0x1d044f3856d1006 0x1d822dac59f0436) (w 0xc6417a8931068a 0x1ec2da89ed1406 0x16141cd88050cfe 0x1b741388049077e))))) (q (q (q (q (w 0x105c46f87bf085e 0x11b43ff88070bd6 0x1efc46e804906d6 0x2454301843c86d7) (w 0x8dc2bd89e10d5e 0xe9e1d38545136e 0x1d044f3856d1006 0x11742d1859f0436)) (q (w 0x168c2cf83a6887b 0x39c42943a788ba 0x3240c789eb0402 0xe9c401856d13ce) (w 0xefc22e87bf0b46 0x148c49f8aa88193 0x10f44f680c90422 0x19fc402807b012a))) (q (q (w 0x11b433983bf0b0a 0x10bc36e82710092 0x117440388df0f7e 0x32646e804908d6) (w 0x168c154803d13c1 0x11743de87430ff2 0x1c744d9815101ce 0x15b4401846b0892)) (q (w 0x17dc4f6886b13ce 0x25ec1df880501ce 0x2304236887d13d6 0x10bc36e836b0192) (w 0x1efc46f804911ba 0xf601f827108ba 0x19e201fc315125d 0xf601e80c9811e)))) (q (q (q (w 0x53218ac11b0295 0xdc3a2436b942a 0x52c06583571106 0xf422e88c9029a) (w 0x1c40398986807b 0x13941a384ea80e3 0xe9e300820280e7 0x1e3221ec18f11f1)) (q (w 0x10cc20840bd817a 0x10ac23245b58662 0x1cc4fb84e48bd7 0x16f62de85a48c03) (w 0x18ba320c2270dd1 0x19e64138013001a 0x19fe111821d0019 0x1a9600b89110f55))) (q (q (w 0x4c00681650411 0x4c00681630306 0x4c00687388e83 0x60c3a047438f56) (w 0x3c4049814c8e83 0x214e1638a388ec3 0x214c39a82c50ec9 0x1cd615281eb1146)) (q (w 0x1d043b0893d0ccd 0xb0c4b986a50e86 0xa0c39a8561058e 0x19452846a5850e) (w 0x25ca39ac20b0412 0x1d863bd82a5058e 0x202a429c0170e85 0xb24352486b86ce))))))) (q (q (q (q (q (w 0x1d0600b87408d4b 0x21f60778123029d 0x228e0d681a70411 0x1ec2464c3970705) (w 0x107c39648cd86ce 0x48c45c48dd883a 0x1bca47cc7a7024e 0x1582489c71302a6)) (q (w 0x1c5a3a1c7430586 0x1eaa49ec7a7083e 0x26ce00b85610586 0x6624dbc5010a41) (w 0x82c1048093034e 0x279e12c828c93c3 0x11d24f5c0e501b5 0x52a4f6c5c30cd6))) (q (q (w 0xd9c41d4a3593ae 0xa14144800c9473 0x158416389f4947b 0x1e2a4fac289050a) (w 0x23d2525c76f058e 0x1e32528c939058e 0x201a52ec771058e 0x237646e871d0856)) (q (w 0xdfa52fc8871089 0x1dfc3be8a618842 0x1e62531c7130f02 0x1c543cd879d14c2) (w 0x248a530ca63058e 0xb1c3cc49238b46 0xdb41b885410efa 0x1e24163876c94cf)))) (q (q (q (w 0x10841df892294d3 0x43408e871308da 0x21740284a6b8f02 0x29b6238879290bb) (w 0x178c32983530801 0x248c1b980710272 0x2540a680e1006e 0x1ccc3c285a302a2)) (q (w 0x178e1e8801d0f1e 0x178c36a8085016d 0x1e6c1e8894d0aa2 0x28f40ce81b30842) (w 0xaa4152877b0f3a 0x4ac38a878b0592 0x168408686b7023a 0x1a9437a8a6904e2))) (q (q (w 0xbe41fb45e38f22 0x191c47f83bb0b2a 0x12b42be86a70d52 0x13743c989fd0f2e) (w 0x1a844b885410ada 0x1084530894d0a86 0x1e1413885a30b42 0x59c070878f0e66)) (q (w 0xa9c38a8a150f0e 0x6d40ce82a90f3a 0xc407980cf0ef6 0x27d43cd83d10296) (w 0x1bd42f18149054a 0x1e62491ca690d4a 0xe84270837f0a82 0x10541508971082e))))) (q (q (q (q (w 0xf444918a4b1372 0x1e744fa80cf0f36 0xaa415280f302ce 0x5240a58a150062) (w 0x1bd453482710bc6 0x173a2f1c7870d4a 0xeec20082f70642 0x119432e86470ca6)) (q (w 0x168c2d083cb1226 0x29a435286f301ce 0x1724525811d021a 0x178c16381271272) (w 0x25b423545cf8246 0x17243a782e90ca7 0x1d3e2f182c7152e 0x1df41b882a914d5))) (q (q (w 0x1a9437980e70e9e 0x172452582c714d2 0x173e2e78a5d0bc6 0x173c21082a90f01) (w 0x172408e8a4b0e26 0x30a2e4c5e3058e 0xbac4fe845508d6 0x150413184dd05d2)) (q (w 0x2534350854312e2 0xf4421081b514c6 0x1c4c3c08973019e 0xa8c07981670efe) (w 0xb7c15382a9054a 0x5240a58a150062 0x29a413885a30b42 0x178c16386f30ed6)))) (q (q (w 0x98e1f885c90d4a 0xe841bf85410ef9 0xf444dc89fb082e 0x1dfc3c080cf12e2) (w 0xb7c15480f302ce 0x5240a58a150062 0x1bcc2e482630ede 0x29a42f182c70ed6)) (q (w 0x29f2131c2710d4a 0x25c216fca5100ce 0x3341bfc4150666 0x52c01882df019e) (w 0x15a42b245c98292 0x25c42708a5b0a82 0x92409686a113e2 0x96c149019e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(20,130868802688602808906743815),(23,109413823348873),(30,14630510679),(31,128108541304966),(32,95663820357678),(35,7822338328240803946633),(36,1835103),(38,136905372786864),(40,103367400751576146292432918),(42,103367400751576146292432966),(56,16616688715103144019930474951534026758),(57,129207784546474),(59,66498447057536491931697290),(85,896376796195283413657660768326),(86,7379494858986439647366),(94,1035951066040360999),(97,9298240000217162956846),(100,139),(104,316950433269001833483308605457),(106,14698094739),(109,3122240455364105195389349438561857214248787978),(111,4192714342501109059612010883309064809450373186),(118,2973999),(144,1094495670428213395),(150,5111768925174902158576423760191534),(160,995414277253963912),(162,11585037213481465929757),(177,873790146729820294),(178,873792345753075846),(179,873796744135131270),(180,124804368777350),(181,1507377),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(203,95668787273862),(204,126455112851590),(205,126455515504774),(209,316949224232528776009641082936),(210,11879637135),(212,120409074057386),(224,2170465435547780508135207559380998),(228,13872496542762679066649),(229,2150183021712667094620374800023562),(230,792729753295634571),(232,76171182131347189529133243),(236,1058448728715903115),(237,837765199746654346),(238,1053937981860438154),(239,1053944578930204810),(243,15680218877804174196748),(249,846849518089057878094811643976),(259,132502896591014),(272,1053944579265749130),(290,11289920813158069854226),(291,11289920815357093109778),(293,12483715218),(294,133052988022930),(298,3449203),(299,102816485294234),(305,102816753762367),(333,1139547610225057986),(335,132506990280809),(341,1053962174136418505),(344,1562783159517790234),(367,599219502716351609232579149887),(368,129207784521867),(371,93694961032856553415557145),(382,3416435),(383,15772434571),(385,1139543211507392713),(387,38690090808160015501213752),(394,10537255051),(395,9335169526511544565977),(399,1950092727471652890),(401,2332704912893443004169322554933273),(402,287236849347511855567058911254),(404,1486237360156401674),(405,1486246156249423882),(412,1053962173263995018),(425,13288718411),(436,125359426650254),(437,10201710731),(443,12470404365078758055954),(444,12470512453668838203410),(445,9187564041576979833026),(446,131956428898358),(447,8080619763022815412378),(449,119860996235410),(450,133055135768722),(451,133055538421906),(452,129207314882773),(458,120411087610010),(463,977380085656101010),(464,16645005533),(466,15839617163),(467,38689094494803009225408526),(468,15503802569),(469,10067066926),(471,3187019),(472,14351864145614343323654),(474,129207314825370),(489,1253511),(494,1228945),(498,86322065752118),(499,136354476007629),(501,1090003058870198289),(503,1414189110826229786),(507,20771641895413477735266988153133924386),(518,120960977551507),(534,125359426650257),(535,125357345874015),(540,16175136817),(541,1135009373095297180),(542,316943783365179566349508534286),(543,139102919409821),(549,9335079443521531822237),(550,2434178864865468816033824912195636),(552,1135030266232520860),(553,15772377286),(555,8412710712439840768194),(569,194620672491619),(570,194621209362531),(571,194621209395299),(572,1094504467595583690),(573,74962403881183749829312690),(574,16711975139),(575,133056612294850),(592,1049465718582927530),(593,136355079839911),(600,20106703344301110340738612848971055138),(601,104575551798932480008347677),(604,13466573562360965169186),(605,13282196226605859799080),(606,136905372827879),(609,623997044324487280414646960322),(612,1117020816129196200),(614,4650209049288385189583074884517069763633700946),(615,91277847263391892178780174),(632,78622665482294),(633,127555160899670),(636,20771479616325677961960456857401491490),(638,2271899778577775247328590166507564),(639,13429788193594314162220),(643,13208413748962376736809),(646,1080994218401956012),(647,9298226494919463903404),(648,1135039063399170220),(666,1058448728716075162),(667,1622161),(668,20771641885508748347590385332159676450),(669,8707921672960638042284),(670,16242229475),(677,8633918497494601515146),(678,15771746443),(681,13724918087124272185396),(682,13724936101522781667380),(683,1135039612953886923),(684,680124364347875382),(686,9335169527061367455956),(687,8412728729037172129949),(688,98967590600758),(689,13651153631026661310546),(691,1103501219409182857),(705,1163287),(710,1414215499306721322),(711,940873120095347694268727517276),(715,129208052981954),(722,237503102304318),(729,14698004619),(730,1058469622188712090),(731,14698438810),(732,1228827),(733,14315123789751604543522),(734,4722789855323438333994),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,113643491664804369251631160),(739,14020102025498623565916),(740,8929210522809832521791),(741,2842939),(742,3547451),(744,14647165183078376472610),(745,120406792102030),(746,111063963394187),(748,16175136877),(750,3449113),(751,3514649),(752,3547417),(754,3514653),(755,3547421),(756,3318049),(757,871548477895258300936769241117),(758,11548112178695171801122),(759,3187043),(760,2312442300355490579888528234397714),(761,3187015),(762,120960977100942),(763,76473450479740094625972418),(764,3318099),(765,15101141191),(768,1135039063265132714),(769,3547439),(770,3186995),(773,3449191),(775,8412728729038447247554),(778,3547447),(779,11745312918),(780,2596457948433337603560623577473050),(781,1187911),(785,119861331779730),(786,80273610948675),(787,14942313105852063088706),(788,1035924132972314758),(789,80273610948709),(790,1035908187906162790),(791,1089951383434608754),(792,15052993570294320398402),(793,1080944184179867760),(794,16644882547),(795,56524071171448703609356424),(796,14764736566),(797,9150670557827942875336),(799,32039338462675541940060166),(800,1089968428347703312),(802,702641815480746012),(803,3383639),(805,129758144053323),(806,38689094629935189986885658),(807,3514711),(809,1013429777154539707),(810,70729023428980979902234762),(811,309521584070648513799190675530),(812,3514715),(813,1116972981198831736),(815,616566986015765833424005963970),(816,12550643854),(817,3514721),(818,1053922586415644778),(819,125903880405126),(822,1228935),(823,2974055),(824,129204361674891),(825,1843413),(827,977373487780929670),(828,8929034874177625145458),(829,13318999627365622546498),(830,9187505493132019597506),(831,1026919682966675591),(832,3481963),(833,287236849347511855016967454742),(834,262474119589653374185372729350),(835,132506990731433),(836,15705358563),(839,3039547),(840,3481969),(841,4612122917624927993888),(842,1622191),(843,10335936647),(844,38689094494807957900247062),(848,1094477525197996179),(850,12416393279),(853,12765709902292852490266),(854,139104396075184),(856,102266258841646),(857,11584965139944509423645),(859,102814740168758),(860,466993),(863,15436472490),(864,316949223531480426020239458329),(865,11812544665),(866,230906032537662),(867,233105055793214),(868,11342651537),(869,15101173917),(872,1843293),(873,85222285688886),(876,38689094629935189450014746),(888,684627416971264024),(893,1482928),(904,127008626122806),(919,96768768655505),(920,13577348635934796931113),(922,7158129430352400441490),(924,837749804301860922),(925,2596448045819238029366478682644505),(926,1035948324577411266),(928,8412526042313250930856),(929,6862999537922155364415),(930,981864992377716826),(932,51513710587401913503921931202173648918),(934,11275575350),(937,15101288653),(939,1163291),(941,221199),(943,128657491853510),(944,842272098043101247),(945,1135006073687965820),(953,109412682621062),(954,109411608748178),(955,128108541042822),(956,1040428282691272873),(957,12550733878),(995,101716369547318),(1063,8264925050529462878257),(1064,3383655),(1065,8412553066109837049914),(1066,16175169711),(1067,9150621011627119288416),(1068,3449209),(1069,3383599),(1070,21269980649851854681295169527417667606),(1071,36574286196931022469922886),(1072,227057741840446),(1073,2596448042192239092483072089964566),(1074,28714165156854513428414478),(1075,38690090862203211029659704),(1076,38689205319407381657403424),(1077,125909114691601),(1078,1035924132972388494),(1079,3383611),(1080,1080990364070625377),(1081,2028448957264014187371642338213922),(1082,3481959),(1083,1914086473058533414),(1084,13651113095330338922551),(1085,316949224343254281396377288766),(1086,102814606057614),(1087,15839617219),(1088,1654855),(1089,1269899),(1090,91277699689437103546294314),(1091,1116971880479072353),(1092,8855419025868775497821),(1093,235304079048766),(1094,1414224295399743514),(1095,1204366),(1096,8929066401023344656523),(1097,1794187),(1098,91277847263391892245962766),(1099,8965991420966902775942),(1100,282280554095039643588122443794),(1101,1711436585998581813),(1102,93694924125857056217571350),(1103,7158124910807975280774),(1104,16980386011),(1105,101716571013289),(1106,15101141145),(1107,1597615),(1108,16711950489),(1109,1433754),(1110,80273610948694),(1111,9597009966),(1112,3449143),(1113,8633913992245169733770),(1114,3416379),(1115,1134987379708313724),(1116,1008886590141939808),(1117,837755852756664378),(1118,1135009372759793820),(1119,1135009373028253852),(1120,1139536065151385753),(1121,9335079445721964413122),(1122,1364624775913488410),(1123,1139534415615172698),(1124,121510666330258),(1125,139103321661526),(1126,1080966171660337169),(1127,3481903),(1128,1008886590477484128),(1129,80273946493014),(1130,1769567),(1131,1622155),(1132,13557612719),(1133,11437814525719537303574),(1134,1135026963334570077),(1135,15369715807),(1136,64080595611984007657504902),(1137,9298167940976341516444),(1138,8634085135073625366571),(1139,14765744323),(1140,3383607),(1141,135),(1142,4722929496601049923646),(1143,16980418780),(1144,3449175),(1145,9335151511563212128460),(1146,80273610948662),(1147,2176963526167573512214),(1148,1008891537675518010),(1149,1035935120370294823),(1150,136354474958902),(1151,3416445),(1152,97312550895662),(1153,1261707),(1154,680123817612361814),(1155,1135006074023149631),(1156,98967590600790),(1157,14315123807345938333762),(1158,11745312907),(1159,10336018579),(1160,12550611091),(1162,102814740168794),(1163,1163339),(1164,2580791),(1165,120956816359563),(1166,1094504467595583658),(1167,14698070163),(1168,3416411),(1170,1896072624640409638),(1171,1139536065151434946),(1172,136354475286653),(1173,136355549806721),(1174,136354475286582),(1175,126457260597382),(1176,1026944424327315654),(1177,116560313409685),(1178,8486484121853924925523),(1179,13208413754460270542886),(1181,1117019166458519654),(1182,8264979100320718872634),(1183,132505715417264),(1184,18740527172059268993302554),(1185,9298167939323382202461),(1186,1855553423610314844),(1187,15772237997),(1188,136351858401432),(1189,2332712330861091518368676564910094),(1191,15503310983),(1192,8670987639222433071242),(1193,11208343687),(1194,13651153631026661179442),(1195,16174678125),(1196,132503567728809),(1197,1400971),(1198,1080983767000817754),(1199,195),(1200,6862837375892594237487),(1201,1035947767102824487),(1202,16616688732438838669006218255830958086),(1203,16644980839),(1204,10537320595),(1205,15436677259),(1207,10335953035),(1208,1053945129088696474),(1209,810743601982406702),(1210,7651246166),(1211,10134601863),(1212,13651113095329265180727),(1213,136354543018136),(1214,986373539807412310),(1215,14698127502),(1216,129206173646957),(1217,2941243),(1218,10403078286),(1219,2028404384168011861222355525255174),(1220,8053899350),(1221,129204025663563),(1222,1134973634403524694),(1223,8053997654),(1224,8043618171440365387911),(1225,136905372336297),(1226,1878064824006098994),(1227,9150422825756194070571),(1228,1507501),(1229,91277699689437103479144462),(1230,1261591),(1231,14020102025499160502364),(1232,9335169527061367455961),(1233,990912329109119178),(1234,15975159617400802197542),(1235,1654959),(1236,1139543212648317098),(1237,1654919),(1238,15772377223),(1239,13208332681418425950255),(1240,129207314727054),(1241,6862999537922155372607),(1242,15772377230),(1243,1139543212648366256),(1245,93695994050526330485137446),(1246,1139544862318485724),(1247,684613669585625143),(1248,131951059804246),(1249,13651108582383788974135),(1250,91277699838055891182370830),(1251,15638208713),(1252,1400653572932517930),(1253,32644945066127222806757402),(1254,1418692713071067178),(1255,139104060407989),(1256,11745468558),(1257,96218677321870),(1258,120960976576539),(1259,8633913992245169840270),(1260,11585073226335566356506),(1261,3416427),(1262,2974007),(1263,761188061149233288),(1264,1035929630933377194),(1265,981870486445580315),(1266,132506990731465),(1267,136351858360472),(1268,245127845437653925773738852358),(1269,25577393810342749760629556947743772732714110763015),(1270,282281160255261575416230772770),(1271,116008678514822),(1273,316950433453550339013697060920),(1275,138554573168844),(1276,4612122917624525439038),(1279,13356005721448725102666),(1280,8412728726838417309849),(1281,9298244509318241878237),(1282,10067517575),(1283,900821639964467334),(1284,1139539913509396685),(1285,73148092670419289255329931),(1286,8671005667916338757826),(1287,12349415569),(1288,228707009282110),(1289,316950432568012044583183843357),(1290,10201784459),(1291,1090000317541212365),(1292,55919313100224310939861132),(1293,13355827335),(1294,8634112174270824669384),(1295,517286693199637728055689100903967705489437),(1296,4722789855323438333978),(1297,38689094494809606832078874),(1298,1843289),(1299,981868841540862042),(1300,1163399),(1301,8412728726837745918105),(1302,15637807273),(1303,1974441),(1304,1085497268340605101),(1305,132506923172013),(1306,1053944579131490446),(1307,15975159621249294188566),(1308,1080992560543703057),(1309,126457394823362),(1311,986403780672577675),(1312,11142508994552756822054),(1313,9298240006267967611082),(1314,13208413754460270772294),(1315,2596388618048186536256528225402902),(1316,1654929),(1317,119858445107263),(1318,9298240006267967594700),(1319,103366736668787293322403865),(1320,783706608773414975),(1321,1892487),(1322,1080965077316993168),(1323,221207),(1324,1085496718383251629),(1326,123156980039743),(1327,1117024658647875681),(1330,16175136913),(1331,604183050047898367308524576831),(1332,11677646911),(1334,1035891143395270710),(1337,222108463186019),(1338,1085496717980950733),(1339,16174743697),(1340,38690238458685344117915710),(1341,16241811602),(1342,1089973925570625682),(1344,1089992070801293514),(1345,1135039612953878729),(1346,1139543212648308937),(1348,132506923630797),(1349,9187505488733100589209),(1350,16711549081),(1351,38689906390261073732845630),(1352,9187505493132153921730),(1354,15101263965),(1358,1711489363026616428),(1359,614471),(1361,1261713),(1362,9298249016216605442267),(1367,126458401472706),(1369,262473514573386303199385239562),(1370,133055672705229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9262d185a1148d 0x14fe150853f147d 0x4b4528806700d2 0x52c01882a30b92) (w 0x14fc16f412d8292 0xc4008806700d2 0xdfa16fc1490296 0xb7c47a8167019e)) (q (w 0xc4154812d058e 0x4b60a4814b0b6e 0xd9c557846d0f19 0x165c0e842df8ada) (w 0x191c02841d18a7a 0x1e6c4cf83d10d6a 0xb7c3cc81d10ad6 0x1b5411884210f2e))) (q (q (w 0x16843bd87150dea 0xa8c15489070b46 0x2abc2528a4283a3 0x30c236835108d6) (w 0x74416389730462 0x6452585a30112 0xaa407780e114d2 0x98c16582a3054a)) (q (w 0xb7e151876083a3 0x25c452882a703a1 0x294400c8167025a 0x138453341d18292) (w 0xa844b882490a86 0x168c2d0855901a2 0x292c21080e114d2 0x3bc37a8151025a)))) (q (q (q (w 0xd141cd845481a3 0x1b52124c46b08da 0x30c163871501a2 0x8c4117824914ba) (w 0x74409685a3120e 0x294400c81670296 0xb7c15182a9054e 0x30e0a482630596)) (q (w 0x3460a480310295 0x30e06889030185 0x19b401b814706ad 0x30c093812314a2) (w 0x4241cf81028187 0x1b32021c0f10086 0x24c514410986ce 0x52a0e8c0c3025b))) (q (q (w 0x49c0a542498d6e 0xa8c0c1889e84c7 0x98c1658223043a 0xb7e352887d0186) (w 0xb7c1bfc0990185 0xe7e0b3814885bf 0x1bc2270c1230295 0xdfc0e882df04c6)) (q (w 0x5220e8c37f09c2 0x3d4061809301e6 0x11ea131c14b03a2 0xa7410742df8ada) (w 0x24c131814d006a 0x3d407942638186 0x5320e8c26303a2 0x13840e880c30132))))) (q (q (q (q (w 0xba4175845483a3 0xdfe46e894284c7 0x742131c26308d5 0xb2a061c0c30132) (w 0x101c46441d18512 0x276c4ff44078a82 0xc401a820c89c3 0x15662d485908a7f)) (q (w 0x228c106806703bd 0x15960d681a702ee 0x26f22dbc4ad0a35 0x89429245c984ba) (w 0x178e30186508b9f 0x1cea323c1c709a9 0x16bc42646f387a2 0x1b1a389c929102e))) (q (q (w 0x1b6239dc47110ee 0x1bda36cc2c50226 0x1bd23a7c7b507a2 0x148a3b0c79b07a2) (w 0xf44380476b83ee 0xf2c40a476f8792 0x1bf23bfc76f0e1a 0x1fcc3c0c7e507aa)) (q (w 0xf2c383477f8efe 0xf2c4094877901e 0x19c104487d8e16 0x280423648c9841a) (w 0xd52489c2e9120f 0x1582491c2e90672 0x1e2494c231045a 0x8bc2b0406380c6)))) (q (q (q (w 0x10dc23549398456 0x3bc07888f49287 0x11fe16e847e929b 0x143a23ec48b08f9) (w 0xe43b9450f891e 0x1dbe3b787808ee7 0x267a22bc2d908ad 0x16a42e347818b4e)) (q (w 0x14622e80508b8f 0x1d0a4b6c0f11409 0x5844f447439366 0x1136244844c92e3) (w 0x18624cfc2d11565 0x5e402146198b62 0x21ee2d6887a8087 0x1cf24d9c5a713e5))) (q (q (w 0x121c27c473d85d2 0x14e6242853889f3 0x12c21fbc48707ed 0x116c52744b1890a) (w 0x15622e80549373 0x224222ec5ad0b1d 0x2c021458f8022 0x1b420483388087)) (q (w 0x214e3d588529123 0x12624dec417081d 0x244c849e988e2 0xd9c1b4878c9323) (w 0x89c11486d50f2e 0x1d943c888a7041a 0x52a1b4c2c3058a 0xd5c01c814d0da6)))))) (q (q (q (q (q (w 0xb1445782c306d2 0x7b40ef40398586 0xb1626f806f0587 0xb0e10488c90585) (w 0x14821b4c66b08ed 0x24ba26fc48d091e 0x1ac39a49239246 0x21ae43586e093e3)) (q (w 0x171a4f9c45708d5 0x29409d49f58842 0x7a40ed40a581f6 0x3ee48e847900de) (w 0x144209dc09712ed 0x227a288c4e500e6 0x19fc009891d802e 0x27ee10e82230306))) (q (q (w 0x19fc00980170c59 0x196a4fec223043a 0x20ac0068013002e 0x1fdc02887e4940b) (w 0xfdc2ca4a3d9026 0x26364c687f0947f 0x2ca523c9590519 0x128c1ab4a4b8116)) (q (w 0xa8c3a04a4f841a 0xdc42964a51854a 0x131e26385248a5b 0x20ba52dc36509f1) (w 0x298641588270a8a 0x196c45b85450cf1 0x29840068013002e 0x299e1b2862694c7)))) (q (q (q (w 0x34009801702d1 0x10844014a6b8916 0x1d843c44a6f8e52 0x2abc16b83508ec3) (w 0x29fe102835494e3 0x1c2543c4ad0af1 0x4e409b80d701b2 0x35e2a8887280e3)) (q (w 0x29e209bc36d1379 0x12b424c41398b4e 0x26f6118852490e7 0x8c4260c4c10a49) (w 0x1de6111877894f3 0xccc22982d71475 0x11a40d781409527 0x7543bc41418596))) (q (q (w 0xf4407388628ef3 0x904135486384f6 0x9644518a6a952f 0xb2c01783569147) (w 0x269a017c089016e 0x2645274a998642 0x4c00b86f0949f 0x2a6e381800d0e06)) (q (w 0x5c009800d0cc9 0x340b24aa1903e 0x1ac40204aa7802e 0x9bc1d985328d63) (w 0x21d44588255093a 0x63c149861f0c3a 0x11c41038973038e 0x59431689a91542))))) (q (q (q (q (w 0xe40c18a6b02c6 0xaa415c88530482 0x123c28f4163856a 0xad40068207891a) (w 0x81c00949738572 0x15ac2b4867902c6 0xae415a85611212 0x81c00b416392e6)) (q (w 0x58e15a82b902c6 0x58c4b9c2311325 0xe40e389ca82c7 0xe416387829327) (w 0x191c4ee82689397 0x9041638471031e 0xcfc1c7867a93bb 0x14bc18681a10976))) (q (q (w 0x126424e84d90a66 0x11c40e389dd03fa 0x18443408875119e 0x904134860d05fa) (w 0x1d020d0c2c7031e 0x71c3ca430d89be 0x107c3a244bb8f06 0x3433dc6451172)) (q (w 0x22e24eec013002e 0x2aa60098017001a 0x2aae32281550035 0x2ab60098017001a) (w 0x2abe0aa81530d99 0x6a4ddc0391375 0x202c5544ab18026 0x5c006862c9553)))) (q (q (q (w 0x19e2559c81b0026 0x26942d24679802e 0x1e6c0c78836934b 0x288601c8a20956f) (w 0xe4060823f04dd 0x25e61b889789573 0x1e5455dc18f1061 0x191a55ec201112a)) (q (w 0x1eec5004abf89de 0x2b063f4871b088e 0x10022fdc5fb0d29 0x108c31842b18562) (w 0x170a213c361084e 0x16422e1c27904ea 0x243a2b9c51b0ae6 0x263443c4ac38232))) (q (q (w 0x21c4a748798fe2 0x253e34084d4810f 0x1c6a562c3330819 0x2b1e15385c70856) (w 0x1692564c11b12dd 0xcbc274431f863e 0x1ddc2924acb8a06 0x2b36104820b0066)) (q (w 0x1aaa365c6cb120d 0x4344464a999532 0xe40a6814b10da 0x384086814e90db) (w 0x2b3e03588ac911b 0x24c04680d51159 0x82c29f8ace8127 0x13442004acf8196))))))) (q (q (q (q (q (q (w 0xadc48444d18b2a 0x8a411389c095a3 0x2b4e14389089383 0x2b5615982cb056e) (w 0x146c1eb818b07ed 0x1a342e2857904da 0x12b42cf86a90c1a 0x1bec0e88ad08af3)) (q (w 0xb2c4e8843a8d1b 0x27043f246a995aa 0x2b5e1b387e495ab 0x171a568c2b315a1) (w 0x2b5c36d4ad98da2 0x22d404c886c95af 0x2b6e2d480391422 0x4344f180930295))) (q (q (w 0x229422b89a68127 0x27043f2846b08da 0x22d42bc49c18fd2 0x223c1b581308af3) (w 0x2b7604c836b8296 0x53443680e10af1 0x263c13d8adb0132 0x8443c4873f0f72)) (q (w 0x1fbc2b687eb0a52 0x270437e80390452 0x61433845798f46 0x38407788f7115a) (w 0x22ac1e9814d021a 0x38447b46718132 0x2644eb814d030a 0xacc04988ab0ce2)))) (q (q (q (w 0x26c451a40938f46 0x223c0798775006a 0x2b4456e8099029a 0x88c10e89090126) (w 0x1e242bc87f10482 0x26410640358f46 0xb2c5688093834e 0x162c04c86a88af3)) (q (w 0x25242b589e08ce3 0x162c2bc82c103d6 0xd433886fb0596 0x15e64a187e2806b) (w 0x1fa41b388c10fc9 0x19c63f786db0f76 0x1dda354c59b0a45 0x131c17a47778066))) (q (q (w 0x21b6224846a898f 0x52a4e0c41f0965 0x27624f0c14d159e 0xc44f749d98072) (w 0x278c0a4814b081e 0x2644f049ef821a 0x28d61208a2093c3 0x2b5423585fb1185)) (q (w 0xd43fa87bb0fd2 0x6d44db8564806b 0xd601a89e08bf7 0x24224f0c5ad150d) (w 0xb844a84a878572 0x2ae451042e18666 0xe42d28615047e 0x19ac0e285c09573))))) (q (q (q (q (w 0x11cc149818d0182 0x9044dd8a9713b2 0x1cfc3dc87f110f2 0x15b43f540c18072) (w 0x24fc1a582f4959f 0x11d43234ad58a46 0xe44e4826888eb 0x9e40c382688c8f)) (q (w 0x2b6e10b86da9393 0x7140c6818712c9 0x63c5674add837a 0x2b8601c820315bf) (w 0x22d4570875b052d 0x1242d286031422 0x1d6e01c87e50b56 0x1fac070818f04dd))) (q (q (w 0xa44570c56d0292 0x1242d28615021a 0x2b8e01c87e50b56 0x1074355898b0b29) (w 0x284447f888b0cb2 0x2b6c4b246ab8b56 0x494456801d010a 0x1ee40a4814d00ca)) (q (w 0x1f8c4c5c73f0fce 0x9c413680e10d56 0x2b7410082110596 0x1cfc3f387b91442) (w 0x1242d286150c06 0x6ec01c87e50b56 0x71c3f681bd038a 0x2b960c7897495b7)))) (q (q (q (w 0x1e8c3fa8adb0f11 0x1bf256dc0350eda 0x9b4456827b01e2 0x52c07080cb0252) (w 0xe43554ae7829a 0x1ec0fd8ae70fc6 0x71c3f68ae315b6 0x169430a875b0376)) (q (w 0xd43b687890072 0x1f942d580490f46 0x1f8a0fdc7f30fea 0x4e420b841d081e) (w 0xe43f28049021a 0xbf429889d906da 0x26341208a11116a 0xe43f981fb0fe2))) (q (q (w 0x16ac02487a30f12 0x2b420fdc7f50fca 0x164a346c68d0462 0x15a40fd46ab84a2) (w 0x2b6e20e85928eb7 0x16f601c81c70b79 0x1fac0c78a370b49 0x4340a4856b01c2)) (q (w 0x16ac3f882410072 0x12451080490fca 0x1fc412087e50b56 0x1e243d181fb0eb6) (w 0x7ee3fa80350eda 0x2b843f582911335 0x180c08680390ada 0xe42d2875b8c2a)))))) (q (q (q (q (q (w 0x16542ec87ee9337 0x1fac35786bd0b8a 0xefc18c856d0eb6 0x1dc22182f508da) (w 0x3bc37e897b04f6 0x2a8c04788ad018e 0x1f8c4f1899b07ea 0x1fcc2d387bb0fd2)) (q (w 0x52c0a4803100f6 0x169c4cd40c7821a 0x227448986fc87eb 0x1fba221c7bb0fd2) (w 0x1394291846f10e6 0x271410081bb0422 0x13b42218611119e 0x1d6c33a86bd0b2a))) (q (q (w 0x25d40c785a70072 0x22c422145d98a52 0x1fb40e382030bfe 0xfd44ba818f0bb2) (w 0x105c219843105ea 0x1ec07080c708d6 0x1fa4086814b0292 0x1fcc29480390f76)) (q (w 0x80435c826c818f 0x52c0a4807b01c2 0x67400e896487eb 0x1ee408c8ad1115a) (w 0x192a2ecc73f0fce 0x10ec21086d903ee 0x53403285d90e36 0xb2c138826d01c2)))) (q (q (q (w 0x1fb40de81c50376 0xa5c56e83f5038e 0x31c5108a11116a 0x18543dc87e70e7e) (w 0x1fcc2d385a50c06 0xd43b681fb0fea 0x1abe3d180390f12 0x19ac01284770939)) (q (w 0x9b413c85c312ca 0xe403d814d01c2 0x9b4070898a8d7b 0xb2c35782710fc6) (w 0x1fac35e82010422 0x7140de8add0ada 0x18543058297038e 0x1b1451088b50c06))) (q (q (w 0x1f9c3dc8a110b4a 0x169c29480390e7e 0x1fd40fd80c70fe6 0x1e8c3c480350eda) (w 0x1d6e138826a8d5f 0x53416586bd01c2 0x1ec03e82110426 0x21d445889c503fa)) (q (w 0xa5c30f861d119e 0x242235ec18f0072 0x1bec3f78a33145e 0x2832439c2110436) (w 0x1eec3f482630ce6 0x3bc44e86fc9227 0x244c08c814901c2 0x22c404a808f115a))))) (q (q (q (q (w 0x1764098489d8bfe 0x22740a5888f0a9a 0x153448245d98f46 0x80403d814d111e) (w 0x63c3d180390bb2 0x1b6c43987890fd6 0x176601a876d03f6 0x290244ec07b0401)) (q (w 0x23dc30f80e1119e 0x6f443985d9052a 0x10bc36d86bd038a 0x1cfc3f487e70f72) (w 0x1fcc29480390f76 0x132c3d187f5018e 0x15b43f5818f0d5e 0xd43b6878903f6))) (q (q (w 0x271403d8ae6885f 0x187c30e88cf1162 0x17660c78039052e 0xc243f7821907ed) (w 0x164c21d82f51466 0x10dc21888ff0b2a 0x11ac2da860d082e 0x1ee4070814704da)) (q (w 0xe43dd873f0fd2 0x1fd43f985a70f46 0x1db43c487eb031e 0x8441658271006a) (w 0xe44a046bd83f6 0x10ec078894890e7 0x223c4bf8129115a 0x21cc4c586bd0296)))) (q (q (q (w 0x1e8c10882cb04e2 0x1db43c487eb031e 0xda428346bd806a 0xda611f89650b82) (w 0x184447b801d10ea 0x2b9c0708129115a 0x1ee40a6814b111e 0x141e01c873f0fce)) (q (w 0xbd2482c06512f9 0x16d407084310886 0x74482814908d6 0x22c4305829506d2) (w 0x8042fe85ff116a 0x6f435e850700f6 0x63c21785d9038a 0x1ee4265856d0fd6))) (q (q (w 0x1eec39f87e90fce 0x31c3f985290072 0xd43b687f503f6 0x10be35787a30f12) (w 0x53416580e111b5 0x7f4221c07b0422 0x16d60c789c50a0f 0x25d2283c5070405)) (q (w 0x187446788b10b6a 0x1fb40e382970c3e 0xe406386af085e 0x14a40fd87a30f12) (w 0x31e3fa80350eda 0x10cc217c67d08d9 0x22d42c645d988d6 0x141c03d860d0296)))))))) (q (q (q (q (q (q (q (w 0x141e0e380390406 0x31a2c6c447085d 0x163423540c78ad2 0x22c42da8a108b1b) (w 0x187c30e88b5119e 0xfd22dac0390526 0x16945108615021a 0x295c13746af8072)) (q (w 0x17fc45a88b113b2 0x90435746bd8bfa 0x1abe3fa85a70fe2 0x3141c685f906ed) (w 0x14c43c0866907f6 0x1a0c17e88ff08e6 0x5241fa80e10c1a 0x84444e4377821a))) (q (q (w 0x9c407082cb029a 0xddc1c6c87311ee 0x1fd401c86af0a0e 0xdde4c687f10482) (w 0x6f413a80c512e1 0x30443c8531038a 0x22d417e86150526 0x16f450885a51442)) (q (w 0x169c3f882410072 0x61c0c6898d0fea 0x22c43ad82ca8183 0xa4c432861d0422) (w 0x15e438d40c58072 0xc921fac10f022a 0x16ec334827508e6 0x6f41fa83b10b7e)))) (q (q (q (w 0x1ec07080c5038a 0x1ee4086814b0292 0x316120873f0fce 0xefc50089bf0af5) (w 0x105c3f18469142e 0x1ad4298878107e6 0x1874437885904aa 0x1fa43f680c513b2)) (q (w 0x169c3f882410f76 0x1ad43688780864b 0x71c149886f07e7 0xdda1fdc2410072) (w 0x1fc412080390d7a 0x61c19280c086ef 0x259c1fd8377031a 0x26343fa87890fe2))) (q (q (w 0x1cc21740c18fe6 0x1af2039c7bb0fd2 0x1ca192c2410072 0x141c3f685b50376) (w 0x285c2174073831e 0x1e8c3dd87e913c6 0x16a43f7838d0d1a 0xc9428387ed00e6)) (q (w 0xe4249818f0a7a 0x1e243f882410fea 0x1e8c3b680c70182 0x1b6a039c03503f6) (w 0x1ec04488650436 0x15c4039898886ef 0x1e8c3b680c70182 0x1fba039c03503f6))))) (q (q (q (q (w 0x1ec44640c1936e 0xae43618908818f 0x9ec37e81fb856a 0x80c10880c704da) (w 0xe41c6c29703fa 0x12b406043fb831e 0x80424d82110956 0x26da013c023004e)) (q (w 0x943f782010422 0x126424e84ab095a 0x9b42e1866b08ee 0x7140de8369004e) (w 0x1f9c3dc87ed07f6 0x3060c780390e7e 0xda601c81c70719 0x6f413a8027130d))) (q (q (w 0x2724134826f038a 0x1cfc3f387b90526 0x302013c18f0072 0xda43f680270482) (w 0x22d430186150c16 0x28442d286c51572 0x2a1a013c039031e 0x8440fd4369856a)) (q (w 0x9ec06386fd0402 0x9c56740c784de 0x31c4dd438d8b5e 0x14ba063c0390482) (w 0x19a40b784730a92 0x43c15d871a87f7 0x31c0c683fb0b7e 0xa4c4e481c5037a)))) (q (q (q (w 0x1fc412089d90b7a 0xbf43018615071a 0x9c50885a5116a 0xe439f87e70f72) (w 0xd43b687890f46 0x1fcc2d7804900e6 0xaec4f140c78fca 0x13a42cd8410821f)) (q (w 0x1fb40dd810f0666 0x27642de8293021a 0x22d42b487f10482 0x16c43c480391422) (w 0x1243d181630fde 0x1cc06380350eda 0x295c13640c78fca 0x17fc45a88b1052e))) (q (q (w 0x25d2087c0390bfa 0xda21c6c789004e 0x15e635685318462 0x23a443788510181) (w 0x1712060c24110b6 0x30435385b5944a 0x25d43f685790fde 0x3063c48241071a)) (q (w 0x43e0e3810f0a0d 0x1e2412080c115ca 0xe361cd8ad48183 0x15e43f68adf021d) (w 0x1fc406085ad0fde 0x1fba060c7890482 0x101a087c5790b6a 0x1fca069c54101a6)))))) (q (q (q (q (q (w 0x8bc33840c18182 0x9c416583690462 0x304203c27b0dfa 0xd43b687890f46) (w 0x3063f980c700e6 0x14a43c48ae50c8d 0x23a4353810e8a0f 0x1fac0c7802704d2)) (q (w 0x15e43f785ad0ada 0xe428381c70fda 0x1e8c3c484070f12 0x31c03980350eda) (w 0x278a013c0c10fe6 0xaec0fd89ef086a 0x52c03d82010422 0x21cc087c039021a))) (q (q (w 0xe41348611119e 0x2882203c76d0f12 0x141e01c869914ae 0xda40da837709e5) (w 0x4344a582110596 0x3840a6814900f6 0xa4c30e88b104d6 0xdde3f887890072)) (q (w 0x9ac1fd80e30b7d 0x5ba2bcc8b104aa 0xfd406285bf0a92 0x6f42bc861d13b2) (w 0x141c1bb81c7038a 0xe439f87e70f72 0x1bf43f887f30f12 0x63c0c681871196)))) (q (q (q (w 0x3163b68789080e 0x1e244398325021d 0xfec1fa85be821f 0xa4c0e381c5037a) (w 0x9ac30688b505fa 0x1ee4086814901c2 0xc9601c873f0fce 0xda20fdc53103f5)) (q (w 0x15e21b4c2cb12b2 0x7fc44a81c5037a 0x7ec37e83690422 0x9ac070814d00f6) (w 0x187c30e88cf1162 0x6340c38325052a 0x1f9c3dc810f031e 0x1fc43c480390e7e))) (q (q (w 0x3142d687ef0eda 0x230437e40c58fe6 0x30401380c504f6 0x1e8c3dd87e90fe6) (w 0x31c03980350f12 0x1eec3f4829a804f 0x9e01380c700e6 0x17ea01ac1c70525)) (q (w 0x11c42994073844a 0x31646486548183 0x2252063c4b909fd 0x2012087c1c7118a) (w 0x267a0fdc84d083a 0xb4c1de432580b6 0x2444e94369859e 0x25e04b820e86ef))))) (q (q (q (q (w 0x211218ec31d0095 0xfd623283670792 0x23b2203c5a91021 0x87c10544b9883a) (w 0x60c0098aa6843f 0x141e413867889ff 0x14c6376841d0db9 0x152621484250c61)) (q (w 0x15e624484850aed 0x2844490833d0801 0x5c55845b58836 0x265c41f45c5801a) (w 0xc9619e83248bf3 0x27e2195c05b0655 0xe8c082433d86e2 0x5c32241058736))) (q (q (w 0x18ca2fdc013001a 0x18c6009800d002e 0x191e12083710a65 0x1956420841d0ffd) (w 0x45608a81170b7d 0x104a140c5ed0501 0xa62209c321082e 0x17b62d085330d1e)) (q (w 0x27a2338c1f70a41 0x58c41f4679831e 0x29aa341c8411076 0x2012346c2b9056a) (w 0x1ed441f872b028a 0x16c42d588468d5f 0x1ec40e3883a8d7b 0x5e40be82348eb7)))) (q (q (q (w 0x216e4b087b090a3 0x219606189cb0d61 0x17b2437c48f0a75 0xf2444345ed88e2) (w 0x221e11886ac90f3 0x5c009800d0e89 0x22762808686911b 0x2232318c8230c61)) (q (w 0x1b842e2488d8ff6 0x1bbc0ab86ce8b8b 0x54c2fd48c5955e 0xf2c3fa48c99536) (w 0x8bc0e848cb8e1e 0x23a61e5870491b7 0x23b638481530e4d 0x232454d81530e41))) (q (q (w 0x1fcc4c685929193 0xd9c29849058fea 0x21641c980de8a63 0x12b443d83610682) (w 0x14ea06fc8690d8a 0x71c42043418a02 0x24f43d243938f6e 0x25061168a329227)) (q (w 0x17ea4a5c16509d5 0x238c20a45fb8e42 0x290c54044118822 0x1fba198c2ef0662) (w 0x1fb220ac7090796 0x46c481487790ee 0x1bdc1e587a291c7 0x256e4ad81da92c3))))))) (q (q (q (q (q (q (w 0x19c22d9c0810b65 0xe41834671845a 0x196c39c8633095a 0xd14448465b8c5a) (w 0xa5601c82949123 0xa6214bc039052d 0xe414942998072 0x1ace01c86b28527)) (q (w 0x27f244ac0391129 0x11644e049679036 0x1cf6172873c92e3 0x5022cbc2e50b2d) (w 0x16b42db4141850e 0x43e01c810e8b6f 0xac227ec48709f9 0x57c56e42b18072))) (q (q (w 0x10f6163843c92fb 0x288a063c487018d 0xe455e44878072 0x25960af8964930f) (w 0xc7a25cc5ab0971 0x116c1fa431f8072 0x116e22c885c87eb 0x1c242ec039143d)) (q (w 0x168c432407182a2 0x219601c8a968b47 0xd24c4c5ab15b5 0x137c1c640358072) (w 0x116622c84b8871b 0x1bc2198ca750661 0x13fa25cc64502a6 0x55c37b46f183da)))) (q (q (q (w 0xaec462498b8dae 0x153c13f8a5a932f 0x15dc2be851b0aa2 0x248417e84cc8afb) (w 0x1d6c10d86e4899b 0x19cc1f6499b838e 0x26fe13189b788da 0x1cb23a7c74f0f45)) (q (w 0x108438b49c18226 0xa8c50249c58f4a 0x228444649c9854a 0x26da4f1c1131397) (w 0x27b2155c46d0556 0x2afc398889b0906 0x25ec155473189de 0xda61b487b88557))) (q (q (w 0x226e39181130ff9 0x1e8e3d183c90f4d 0x27b615281d50a21 0x1daa1ebc3d709f1) (w 0xf243fa49ef845a 0x6ac06249fd902e 0x287e4278810818b 0x288e419821b0dc5)) (q (w 0x13a21afc35f14cd 0x13e42ac44e994fe 0x28141e48aa88ab3 0xf244084a339212) (w 0x1ed251bc8450fde 0x59428847a38f46 0x248e49183569483 0x227a041c0830a99))))) (q (q (q (q (w 0x4743224a43914e 0x18ca322c1270246 0x40a319c1270246 0x14ca33bc1070cee) (w 0x3020b0c15f02c2 0x7ac4d440c186e2 0xd1c31d49a98682 0x1d7c1a882e905e2)) (q (w 0x239e473894a94af 0x21ba4a5c08b06ad 0x290a437c48b02fe 0x7340094a438132) (w 0x4bc50541cd93f6 0x2a7c42f4a0b8022 0x207c53084710cae 0x23c2a64657904e))) (q (q (w 0x7a60f4895a90bf 0x282a347c68f13b1 0x44f54a0b866a 0x27ae307846a8003) (w 0x22460a5889106a9 0x234a520c1731481 0x244422b83551356 0x235402489b708d6)) (q (w 0x234e01e802711be 0x234c024895f13d5 0x15041e9839e94b7 0x29c42028409066a) (w 0x1f24248848b0ada 0x199a533c04908d6 0x9c445f80d51416 0x1aec52988590af6)))) (q (q (q (w 0x298432b845d1036 0x208c40f8a67104e 0xefc2cf8207149a 0x20ac178848b0302) (w 0x231c4178437082e 0x235417983ed08d6 0x296c46983f10092 0x1243298026886f)) (q (w 0xf421b82eb05d2 0x15ee0b48a4088bb 0x2dc0f8c1f100f1 0xe8423d459f8162) (w 0x102404a814902ce 0xd5c4498453080a 0x2354235831314e2 0x10dc17180490ada))) (q (q (w 0x69c16542e388ba 0x15bc25481a5032e 0x114c34a809508fe 0x235418c831306ae) (w 0x65e171845d086e 0xb8e3ca83ef0f05 0x1dca1f7c2070985 0x101645981df02ee)) (q (w 0x1eec22b856b1475 0x11ac1ef803d11be 0xf60cb804908da 0x22404c817b14a9) (w 0x257c44883ef0c1e 0xf421a84330b0a 0x11b41ef846b0ce6 0x2a4a1f7c049032e)))))) (q (q (q (q (q (w 0xf7c1f7803d0ad6 0xf6024819708da 0x532024c1d30c51 0x10ea0cbc88f01e6) (w 0x25ba1f7c2cb1292 0x229c4a84409824e 0x10ee16a8684886f 0x1176432891913b1)) (q (w 0x211a261c03d10c1 0x201a2b7c5ad0b4e 0x9ec38346539382 0x169c2d488448caf) (w 0xf408982b08d0b 0xf40c783a68563 0x9e40c5826c874f 0x1eee04086648d77))) (q (q (w 0x256a417cac90cc9 0x15bc426486183d6 0x231e11181d09123 0xacc46d82b71565) (w 0x20fc2d6883a91a7 0x20142d6880091ab 0x2aa42d78a0491bf 0x17e42d7880e9233)) (q (w 0xf414786b1038e 0x20dc2d688329383 0x1a1634288909417 0x2246371818f0da9) (w 0x1e5a520c8970a95 0x205a52dc833031e 0x1b12203c6bd080e 0xf432646bd807a)))) (q (q (q (w 0x179e2f380708c9b 0xeda362c50110a9 0xf423243b7807a 0x100601e840088cb) (w 0xff21ffc03d07fd 0xf41dd43fd807a 0xef601e83bc8777 0x100a1dcc03d0771)) (q (w 0xf44344403807a 0x21a601e89b290ab 0x1b0234cc03d0d31 0xf443346c1807a) (w 0x169601e85a490cf 0x222a4d9c03d1421 0xf4363488b807a 0x1bce01e86f28d8f))) (q (q (w 0x2172243c03d090d 0xf4020485d807a 0x7ce01e81f28083 0x12ca36cc03d0db1) (w 0xf439d44b3807a 0x284601e8a8e8e77 0x1ac243dc03d10f5 0xf409c46b1807a)) (q (w 0x288601e8a208273 0x16f2268c03d09a1 0xf44d245bd807a 0x10f601e843c934b) (w 0xc7a2dac03d0b69 0xf451a431f807a 0x37e01e80de946b 0x196a0d1c03d0345))))) (q (q (q (q (w 0xf42f5465b807a 0xc1e01e83068bd7 0xda2509c03d1425 0xf42664369807a) (w 0x210c0b1884a807b 0x2872266c5b10b56 0xd1e2918a3b068e 0x1f64413837b08d9)) (q (w 0xadc159850686f7 0x193c1dd4a1d92e6 0xac621082b094c3 0xdea282c5051461) (w 0x143c293437b8ad2 0x25420d6c177035a 0x60c00a8a030546 0x19c4114860f08ae))) (q (q (w 0x58c165846b12e6 0x11f4236858107be 0x66601981988a4f 0x81c293858508d9) (w 0xa2414287408a4f 0x8243bb820a9463 0x18c42d487628eef 0x29d6144828514cf)) (q (w 0x204a53fc38d08d9 0x2043174a8786ce 0x3bc3174a8f810a 0x277c2834a9781e2) (w 0xb415b82b3027e 0x1ba4547862f0296 0x238c54b870b02ae 0x277c0658aa293bf)))) (q (q (q (w 0x2a5c38581570dd2 0x286453b49df91c6 0x217c41e4a198466 0x141c15a884b0c32) (w 0x89c115822f0efa 0x1ecc50c8843016a 0x52c086812700c2 0x1c2c3748a970102)) (q (w 0x277c394815302aa 0xa1c14185068c33 0x2a3e30c814893bf 0x19408c80950c5d) (w 0x2243744aa7829a 0x534553872902aa 0x2e230cc619151e 0x11ac40941438286))) (q (q (w 0x1ad451f4a8f8c32 0x67401c84c310ce 0xadc15385070f66 0x9ec3ae87d70566) (w 0x15bc2af83090f32 0x2124224884b0a26 0x105c41387d90b1a 0x1864409870b08d6)) (q (w 0x8c41c6456f877e 0x25162618944947f 0x147c27682c70b4e 0x141c37d82290efa) (w 0x212c18c8799147e 0x2a3c20b84490abe 0x210c50e82b71092 0x204c3ec88270ade))))))))) (q (q (q (q (q (q (q (q (w 0x1864409846d0c32 0xe406187b28adf 0x2a3e14d884a943b 0x204c3ec88270859) (w 0x1ca40a886e90c32 0x802216c70b0ade 0x288418f860312fa 0x2a5c081456f8b4a)) (q (w 0xf4c1aa804b011e 0x8c44ef850704b6 0xd2c2918233045a 0x11b42358a0108ae) (w 0x204c45287d9104e 0x35a025c42d0c32 0x219c1c784b7096a 0x200c326884b060e))) (q (q (w 0x183c20b88c30676 0x229423583bf1402 0x209c0a4810d08da 0x1d743eb88250fb2) (w 0x9c40f086191026 0xa2c42485ad0d4a 0x35e0258843085a 0x204c06b810108d9)) (q (w 0x35e4cc842d0c32 0x246a080c12703b1 0xb0450080fd088e 0x243411a88510282) (w 0x17a40b740fd92de 0x26c136815904f2 0x1df411a81bd12fa 0x8e43ae87d7104a)))) (q (q (q (w 0x56626186b48283 0x9e40e581e51289 0x7e4107818504da 0xa5c14a82390282) (w 0x1d7441286150b9a 0x1e6407080f50c32 0x210c2d6804f143a 0x10b454b884b0096)) (q (w 0x5e421085a50996 0x4a439488bf1006 0x434032811b00d6 0x209c08087b301fa) (w 0x29ec50e82cb0fb2 0x204c06b89df01de 0x12c42185ad0c32 0x1962168a971096))) (q (q (w 0x130c35a8a9d08d5 0x19441e80fd89de 0x287430c88131096 0x230402588430b5a) (w 0x204c3ec88271092 0x10b4454842d0c32 0x2b2025c6191026 0x141c12d81030056)) (q (w 0x6bc499810280cb 0xf841ed806502f2 0x12c0a6814908da 0x204c06b89df0596) (w 0x230a025c42d0c32 0x444f84065914a 0x35e53f846a815b 0x114a081c1c7090d))))) (q (q (q (q (w 0x133442441418626 0x1ec2c141798b5e 0x72e0fa80b8835f 0x7320ecc2f70d29) (w 0xff20e9c1d313a6 0x1a520fac6491242 0xdc43264235860a 0x10b61b88402860b)) (q (w 0x25e20e5c1ef0395 0x3448e44cd8d1e 0x4341ff45838026 0x79414b45e99242) (w 0x1a3e43f87d08c33 0x261c3d6843d0f05 0x21fe1b883fe8d4b 0xbe623b82f9092d))) (q (q (w 0xef210fc1cf043d 0x5642c844978c9e 0x24764ca89b29237 0x11b2499c3210801) (w 0x9a4a2c46b147e 0x1e405c49958546 0x7444bd81b312de 0xa9c38d81530fca)) (q (w 0x8bc16582870dfa 0x9c15289951212 0x22b404280ae92df 0x25bc093812300f2) (w 0x1bf40a987e512f6 0xa9c14381b30e36 0x242411781d10596 0x2be01382a5132a)))) (q (q (q (w 0x55438d82a7004d 0x6ce05787e50db6 0x4cc0d98ac108d5 0x10a0d9c1b308da) (w 0xa8c1528909050e 0x1982021c1b3004e 0x1c6c013811d0d2e 0x1b6c02186fd02a2)) (q (w 0x49c4814043815e 0x54437e8911115a 0x1b6c01382a70e36 0x1192021c043015e) (w 0xa9448440af883a 0x1a0436341b38546 0x13bc2d4891a92df 0x82c0cc82089237))) (q (q (w 0xce019819a8333 0x66e30186150e91 0x1d26165822f0365 0x16a421085e70b49) (w 0x265615487f48bcf 0x1f8c1e986fd0bce 0x4ac38d88ad033a 0x223c52a810d024e)) (q (w 0x1b6c03f814b0cc2 0x1ee439f87e70e92 0x9c03d876d0a26 0x1d2401345e794d2) (w 0x1f8e2d489948e37 0x1c6c36d821b087a 0x1db43c480270bce 0x1ad42c589048bcf)))))) (q (q (q (q (q (w 0x11ac20b856b0986 0x179c3f5856d14d2 0x9c4ca80270fc6 0x1b6e04489b48bcf) (w 0x9c2f3874915ad 0x1c6e15480268bcf 0x1dba3a4c28315a5 0x16a40d183bf08da)) (q (w 0x16441c883d68fc7 0x263448288690476 0x1f8c3f5856d0fe2 0x130c30a86b504d2) (w 0x1e243dc873f0b4a 0x1fd42d4827114d2 0x7443f9819d0e36 0x1d2437e82c90366))) (q (q (w 0x8ee2f38027054a 0x105c1df84690edd 0x15b43f8813910d2 0x1fcc11d818f0fd6) (w 0xa940d981d10e92 0x29a43c480270592 0x1fd42f382710eda 0x107c200423b8e36)) (q (w 0x25e0ca809684d3 0x2b1a0cac0c3004d 0x16c415487f502b2 0x5660ca87ed004e) (w 0xaa43fa85a901f9 0x1f940ca80270fda 0x2404165415982b2 0xa3c15485111146)))) (q (q (q (w 0xa940ea81f90a26 0x566013823b02b2 0x219a0cac2291599 0x8c40d9423b84f6) (w 0xb260ac87ef004e 0x28b21c8c22d0a45 0x5643f781b30462 0x5642794027804e)) (q (w 0x1e72013c2c9004e 0x148a0acc7970d5a 0x1e5c3ce82b51252 0x6ce3cd85ad0b4e) (w 0xe543b2810d1325 0xbd41a382c30642 0x24fc26081ab1476 0x166c233895f0a4a))) (q (q (w 0x1e540d984ed0a12 0x1e0c494856102b2 0x1e7415482b50572 0x24b42d685a70f2e) (w 0x1e0a0acc79b0f22 0xd420d5c0390186 0x266c42d41b3868a 0x922161c2010406)) (q (w 0x4ec0a642498132 0x18a4253820e8277 0x1bc202420f8132 0x2641ab8355041e) (w 0x1a52037c12d0492 0x9a2124c12d041e 0x223c47a42698226 0x4b4037824903ae))))) (q (q (q (q (w 0x2984445406f8132 0xd741b1890a825b 0xd5c18984568493 0xd1e23682c986aa) (w 0xcfc063436388d6 0xe564b784d8818f 0x143a080ca7b0201 0x9b21ebc1f70b36)) (q (w 0xae438941af835e 0x2592233c569080b 0xc7c17d821900a6 0xe9c2de8937134a) (w 0x1dc440881c7031e 0x7bc0fb81990a46 0xe40f586bd0c16 0x1f040f081770f4e))) (q (q (w 0x1e342b488151012 0x203c2b6880d0fca 0xd2029c2a508ce 0x9043b881c7139a) (w 0x2034238878d0332 0x6144ce826e8433 0x185408680410412 0xe42d28a350b7a)) (q (w 0x1e3420282098482 0xa943d382190ad6 0x203c0bb81ef03d6 0x14e02988130642) (w 0x101440782090f19 0x19e2104c1eb03de 0xae443a8407053e 0x1dc42de80350c3e)))) (q (q (q (w 0x1e340cc880d0482 0x7dc0f582090ad6 0x8260f7880f02ee 0x82610482a50f4d) (w 0x24da10cc3ad126d 0x63c36388751102 0x7ac0cc877114ba 0x119c0f7805302ee)) (q (w 0x15a4406878d102a 0x14e10488130ada 0x7bc029876b1021 0x826120848680a7) (w 0xb4416a84d30f9d 0x2ce02380b2853f 0x1ecc41e81c71349 0x210c1bd8848880b))) (q (q (w 0x1e2233c5a90b4e 0x17e05b80b900be 0x1e611682310a0d 0x2de1b388871001) (w 0x1b3205cc5010d1d 0x4dc1dc44c18796 0x4de35e88f110aa 0x2042031c34900c5)) (q (w 0x7542724349882a 0x13ce11484de882b 0x1e9a22dc45b1001 0x14262fc89c10b5e) (w 0xeea288c2270595 0x179e1e5859b81ce 0x1a3e04c89851155 0x22ac036813b0e71))))))) (q (q (q (q (q (q (w 0x30c01c80990d1e 0x30c3b3413b934e 0x6ac01c82c70276 0x89c05688aa8277) (w 0x16b450240ad914e 0xad415c86fd8c62 0x1cfe45088de8e37 0x1d8a28bc5170931)) (q (w 0x1d9e50287498b4e 0x2462233c4671095 0x1dbe15c876d856a 0x228423583031185) (w 0x2722181c20708da 0x173a3a4c2a30e92 0xf2423245cf898a 0x1bc624786f08ee3))) (q (q (w 0x3544b685b30cc9 0x17ae2d585ea8fc7 0x2ba3f9c2c71109 0xaa43a440af8b56) (w 0x1fd61038a028e93 0x28ea31dc2070c75 0x2824198488192be 0x6b60da81ac8663)) (q (w 0x284a0dac1830b05 0x4408045838b56 0x600180008203 0x1a12001c5ad0af9) (w 0x16b40d1457d94ea 0xe9e16383a68347 0x20e9c08d03a5 0xb742a04001800a)))) (q (q (q (w 0x3b4101400585be 0x44c38f40ed89ae 0x22162d6870c85bf 0x228e37585ad0dcd) (w 0x22b640285a7100d 0x237e3da85a70f6d 0x44c32985a70e55 0x16b43934653915a)) (q (w 0x16b43da49018e56 0x16a439349058f62 0x73c0cc493f8e5a 0x138c37884ea839f) (w 0x29244f9846c89c7 0x29bc425496f84c6 0x3c40948174930b 0x1bca4c6c14d0296))) (q (q (w 0x1c64461499386e2 0x17a38cc4490e42 0xc7a023c22f008e 0x22d44ec405f838e) (w 0xbec0c8849c932b 0xb7416c84ea8323 0x2aa24cec1d51337 0x1eb24d3c25903ee)) (q (w 0x1e524dac7af08e2 0x71c3f949c194da 0xe240a082f49393 0xe2644b85348283) (w 0x170c18383ad04d9 0x21d424c84770cd6 0xeb62d286150d8e 0x2736510897d063d))))) (q (q (q (q (w 0x17520dbc1b70639 0x15144bc431d866e 0x47c34b897e93a7 0x2ae34080aa8d2f) (w 0x1f9a4e3c9c70991 0x120c3fc88250a5a 0xc44bb44838912 0x1f9e32783b88a5b)) (q (w 0x1fe606780cb0769 0x27c62d785ab0d05 0x12600480910091 0x15142bb85150b21) (w 0x16b426186b50d4e 0x24638f872b08c2 0x244230c1390e55 0xc1a048c4610da2))) (q (q (w 0x9e435d818b0432 0x16b42d28615095a 0x148c27481da8317 0x2b2c19785030a0a) (w 0xacc15b801683b7 0xcbe474880c8433 0x1e8a230ca250771 0x15ac0cc44e98ad6)) (q (w 0x16ec06c80a48333 0x406d80e30762 0x1c0443188148003 0x109c42a40a58f1a) (w 0x36e15289de81b3 0x29f2213c2a908cd 0x136c25445058022 0x12fc18089e506a2)))) (q (q (q (w 0x24c2180cacb05ea 0xc0454187f5093e 0x10f441a867308d6 0x11ac164807b034a) (w 0x119c3ec882708da 0x3f20d2c7990422 0x210c4258467143a 0x15ac360884881fb)) (q (w 0x26940c7883512ea 0x17aa24fc799143a 0x28742d244bf8792 0x2a5c033850489b7) (w 0x18da282c1490296 0x534015811d01b6 0x1414093862f152e 0x6fc003402b9222))) (q (q (w 0x91c10a860703fe 0x9b405f801f0be2 0x94425b80f701f2 0xc1c30185e10c2a) (w 0xf442d286c10476 0x20943eb875d0fe2 0x9ec3be828f143a 0xac38587991092)) (q (w 0x2fe43e87f0803f 0x36e50e845f10aa 0x1e643f8861b0bcd 0x287435e88f10e16) (w 0x25ba0dfc3670dd2 0x11b433e8433088a 0x209c3ec846b0b1a 0x10f42b58834842b)))))) (q (q (q (q (q (w 0x1df4374821b0f32 0x6fc40982151086 0x7e0158843003e 0x1e6400f80e70fe1) (w 0x212a00fc02b0e16 0x7c2d481bf8552 0x6fa00fc04b1086 0x198439441bf8856)) (q (w 0x5e402580db037e 0xaa44c240db80f6 0x91e3558246842b 0x1b0413985530b25) (w 0x1a7c30482470d32 0xdcc02b83b10b7e 0x23fc1ff840106de 0x1d7444589b30cb2))) (q (q (w 0x212c2338a1d0fae 0x200c00e82150552 0x49c31780e10fe2 0x534330810d0256) (w 0x36c409814b111e 0xac385828f0f32 0x204a00ec01f00f6 0x5e42d48849151e)) (q (w 0x7e3ec88270b5a 0x1e2017c233005d 0x11ac236838d0546 0x215200ec01d0fb2) (w 0x204c05f81bf143a 0x131a015c02b0096 0xac39440578462 0x204a00ec01d054e)))) (q (q (q (w 0x7600e8179084e 0x204c23387d90605 0x209c14d402b82f2 0x210c2d688490fb2) (w 0x5e440984670056 0x186433484748057 0x121c11f89650b7e 0x1ec03e814b021a)) (q (w 0x27240ff818d030e 0x20943eb875d134a 0x173430181c70f32 0x2874363868109b6) (w 0x2fe0d6846a80f3 0xaec15b80fd0a0e 0xb2c02f81130e52 0x17a06dc4cb0df6))) (q (q (w 0x8440ff807b0eae 0x1ecc0e3880301b6 0x36e50e84db0c06 0x209c07386cb0e15) (w 0x9b207ec7990fb2 0x6fe1658271139a 0x169430a856f0422 0x85407e87f0842b)) (q (w 0x28743cc88250fae 0xc54296862e81fb 0x3f403d888f029a 0x9cc0b740fd8f66) (w 0x6340c38699022a 0x7fc10081bd0522 0x8620b7c5a50c06 0x86c165884312b2))))) (q (q (q (q (w 0x18bc385816f0422 0x1f5c3ae88e3152e 0x1e6450e8827104a 0x52401880e100f6) (w 0x200c07e8757021a 0x743d9802b0dd2 0xc0c0d240fd8efa 0x8c31f416f8fb2)) (q (w 0x17419f826d0402 0x9c418f89cd047e 0x22fc35986d90b2a 0x1f5c3ae884b130a) (w 0x44c06d8799104a 0x180c40187b30e52 0x23fc2d285cd0c2a 0xb9a011ca1d1366))) (q (q (w 0x212413d87f1139a 0x8c460829b0e16 0x1f5c108816f10a2 0x1e643ec8827104a) (w 0x3f439481130efa 0x1854401801d0f66 0x8e50e802b0b4a 0x210c18189ef0581)) (q (w 0x53403d82010436 0x9c44e6826d01c2 0x20943eb86fb0596 0x1ca408987990fb2) (w 0x185430188030f66 0x8a02eca1d0b4a 0xac374805d03d2 0x8e07e877d003a)))) (q (q (q (w 0x1762d28615037d 0x11b423580890591 0x1ca2011c8270046 0x21243b8841f0576) (w 0x222c331804b02c6 0xad428340db943a 0x384086805d045e 0x22415c814d0296)) (q (w 0x36c4218a870dd2 0x1df450e88250fae 0x200c00e87b30f32 0x17601188130056) (w 0x11340d8824f0a0d 0x16542a183430b12 0x2a3414581ef1312 0x21f41e483c11092))) (q (q (w 0x1a4c47f83bf078e 0x107450e87d71366 0x200c02e884b1026 0x1fc402580230056) (w 0xae45289ea8047 0xb8429e84a508a5 0x1e202ec023003a 0x20f43d9821b003e)) (q (w 0x219c1c7837881b7 0x21f44dc86431092 0x20d44ba80070ad6 0x8fc12f818d00fa) (w 0x127c20281ff1392 0x3d43cc87d70eba 0x1af447887b3038e 0x204c0bc86c7119e)))))))) (q (q (q (q (q (q (q (w 0x3e2003ca1d107a 0x39c424827b014e 0x20d44ba856b10fa 0x5e435e85dd01ea) (w 0xa4a053ca1d1026 0xe9c03f807d12ca 0x1c10b8213014e 0x204c0bc89b3116a)) (q (w 0x1e6450e88250fae 0x1ecc41e81c707e2 0x119c1088078800f 0x11b4181846b071a) (w 0x1f6406d8843000e 0x17441e804b0f66 0x1e011877d003a 0x26cc08688b5052d))) (q (q (w 0x2874044801f0296 0xbc421883d038e 0x743d9877d00ba 0x1e00386e901ea) (w 0xf4c06a88930c5d 0x1e003870b0046 0x166a00ec27b04d9 0xfac320401f87a2)) (q (w 0x1cc16540238452 0x12e0bb80c4805f 0x20d2011c023000d 0x61417b84a7126e) (w 0x1ba4045872f06ae 0x1ba202ec00706ce 0x1e600383671296 0x1ddc0f68a310595)))) (q (q (q (w 0x209c292804d0a46 0x236c3b9407d800e 0x210c03c808b041a 0x8c00386e900fa) (w 0x1ddc37d86f080f3 0x14942e7804d0a46 0x1c03c83671086 0x174421404d8046)) (q (w 0x8341ab84a30a4a 0x1af430580070116 0x21240118a1d02f2 0x293c292405d809a) (w 0x17437483671086 0x8e0038023009a 0xd8a026c4a10a49 0x8c40988270132))) (q (q (w 0x151448d4007800e 0x12e02585248047 0x17620c841b1215 0x1a03cc56d000d) (w 0x58c384407d8ad2 0x29e2d785b10e1a 0x90410489d51239 0x16ac053870e818b)) (q (w 0x1e5c2d8878c814f 0x29e053870081b7 0x24ac37583f51029 0x20042d887f681eb) (w 0xd241e5810881fb 0x204425680a48213 0x24ac40a80bd101a 0x1c240738796814b))))) (q (q (q (q (w 0x1c040738a3c82df 0x5bc444845a82f3 0xd9c44841a59022 0x16c447241bf94b6) (w 0x1ac428481630eb6 0x7b62d889f083d3 0x8fe0f688a9101d 0x23dc123c0e7004d)) (q (w 0x63c2c687250226 0x1ffc2b587071062 0xdec12085d9047e 0x203c40f87d10f2a) (w 0xc0a11fc83b03da 0xe4c0f6880f0fa2 0x1ebc11f85f90b4e 0x2a82127c83b03f2))) (q (q (w 0x20fc4b982a50546 0x93c15488410b4e 0xa6c420424f9076 0x93c28985a911aa) (w 0x1f4440f81ed101e 0x1e9c2d58392849f 0x93c0e381f903d2 0x1e84181890483d3)) (q (w 0x1eac14d824f038e 0xaa412781c70f42 0x1f842d387dc84bf 0x6040bd876685cf) (w 0x8c40d682ca8687 0x1a1415282a30ece 0x19242f4819a835b 0x22341b880510ca2)))) (q (q (q (w 0x2acc073818f0a4e 0x25cc49484bd1536 0x84420b85a106f6 0x115c2b588808337) (w 0x66c533817b06f3 0xefc16589990a1e 0x6b41ef83e3004e 0x97c0d6858504be)) (q (w 0x1b9a0cdc46b0546 0x1e5a0d6c6ed0b52 0x11b21c6c79d0b52 0x2894028419b8336) (w 0xfd6309864f07d7 0x64417d80290ce9 0x70436b807f0076 0x9cc13b824314ee))) (q (q (w 0xfd4136826f04e2 0x1e7c3d485a101ce 0x1bda014c18f038e 0x17643d280291152) (w 0x237c1bd87a10f56 0x26d401381c70f5a 0x16a43d8837b0ad6 0x66c25d839311be)) (q (w 0xa612781c704be 0x64655485ab0ec5 0x58c4b9819b8546 0xaa438941c1854a) (w 0xaa420341c18382 0xa601481e90382 0x7063f085a90fa9 0x7a641085a91059)))))) (q (q (q (q (q (w 0x90e3cb85ad0f35 0x93e40685ab1071 0x97e38785a70e19 0x66a13bc56b049d) (w 0x7b4407419b854a 0x1e342d5879c83db 0x12741d980268727 0x17f417e84710a66)) (q (w 0x17fc458826f0c16 0xece0c785a10fe6 0xfd63ce85a70f35 0x135a202c5a90e1d) (w 0x11a20cc49b0cde 0x1eda20dc46b088a 0x1c4a213c7a70b56 0x1ae44dd443392e6))) (q (q (w 0x187446788b10fe6 0x63c12082930c3e 0x22c40d7820288b7 0x168430f861d119e) (w 0xa422d807c835f 0x66c21383930e26 0x9de38982770866 0x10ce39685ab0e3d)) (q (w 0x119e41c85a7106d 0x11d6152874914f2 0x11d44b9856b1565 0x9da23ac2a50546) (w 0x60c06b40bf817e 0x121e37d876b04ee 0x2fe24380bf0595 0x43c158807b122d)))) (q (q (q (w 0xacc44d8723090f 0x2acc41c88310f5a 0x1f342ec822d0462 0x206c01480bf0422) (w 0xa8c24fc2770ad6 0x1f3440d85d912c6 0x15ac11682311566 0x121a250c0bf04ee)) (q (w 0xacc3c187150226 0x1e742ec89630546 0x1e443c387951252 0x2fc10884a1031e) (w 0x121e13b856b0052 0x128626c8a9f0939 0x2a8411f82a30f5d 0xdec23884a0847f))) (q (q (w 0x17fc30585fd13b6 0x127a0fec5a103fa 0x206c2ec87fd08ea 0x121c11f81fd0f9a) (w 0x8b411885130ad6 0xa405f82770422 0x21042d3883e83fb 0x8b41188748847f)) (q (w 0x11aa1bdc1fd017e 0x9dc11889c70fea 0x43a23ac1fd017e 0x157c164865300f6) (w 0x2a0c236846b0c1e 0x8fc1bd88df08ea 0x8b40fe82e70686 0x2fe13b80bf0422))))) (q (q (q (q (w 0x1db2087c95f0606 0x24620fec1630a16 0x58c29189cf03de 0x1db20feca7903fa) (w 0x8fe0b18231045a 0x13b424d8a9f01d9 0x8fc29285230956 0x63c10185ff0c16)) (q (w 0xa42d081fd1276 0x2fc0b1892d03da 0xbdc20c40ed821e 0x1ec1aa83570642) (w 0x13b449d818f01da 0x14942918a790956 0x58c49681ed0052 0x3b6118810f017e))) (q (q (w 0x9044f489830525 0x43c076876e83fb 0x1dba076c0bf02c6 0x2fe05f8163021e) (w 0x2fc11883d70a45 0x4c40a540bf81da 0x1ec42d887a681db 0x1c9c2d8871e821f)) (q (w 0x21042d4883a847f 0x5bc073840484ef 0x16c4554437b871a 0x44c39f43d78c62) (w 0x8bc1eb44059256 0x7441eb44198456 0xae41eb44198832 0xeca23ac40703a2)))) (q (q (q (w 0x16c441943b38482 0x127e2b58487901a 0xa6c06d44a18766 0x128e05f87910f0e) (w 0x1c1d9856b1035 0x1eac37085690436 0x2fc014881f1046 0x1f32253c4a30552)) (q (w 0xa6c3d0845b0ad6 0x1c25182a90052 0x31a253c4a70ad2 0x136426a821304e6) (w 0x121c23883b30342 0x20843e986e70ad6 0x15c405f80290eb2 0x1282063c19d03da))) (q (q (w 0x7e406385b1109e 0x31e0f680bf0052 0x121c1d982110d85 0x15ac0f680bf0052) (w 0x187c34080c7014e 0x43c1eb82410526 0xa42b48007094e 0xad415c858b017e)) (q (w 0x1062063c4a30552 0x31c15a82b9017e 0xecc28c81fc818f 0x1e843e681a1831e) (w 0x2fc01487d50fa2 0x1eac0d0881a83db 0x7b414d881f1046 0x128c15480bf0052))))))) (q (q (q (q (w 0x31e03e856b018e 0x6040bd817f0df9 0x80c22187f28343 0x187c30e88cf1162) (w 0xa42d08405052e 0x21b448082a9120a 0x15b4505818f1256 0x1c05f80c70486)) (q (w 0xb5c460877483db 0xb2c50581b10952 0x9bc1388185031e 0xa6430e88b110ca) (w 0x52c0a6810d01c2 0xa42d0807b111e 0x904294847f0342 0x90c0f682a9120a))) (q (q (w 0x6c605f80c71256 0x9c073888502dd 0x1b0c165827110ca 0x233c45881ff0422) (w 0xa42d0861f0c3a 0xaa448281ed0486 0x6c60d880bf018e 0x24040d884050531)) (q (w 0xaa448282410052 0x2fc063824303da 0x2fc063892b10da 0x31e05f80c70e36) (w 0x7e452a817b0b19 0x1a1404d84070382 0x16320d8c0bf018e 0x1a140d8857d02fe)))) (q (q (w 0x2fc06384070382 0x31c23584068363 0x11b420341ed817e 0x84e05f80c703fb) (w 0xc9c2ef85e50001 0x20040a282b10c42 0xf7c33e860f0676 0x1c240a88213077e)) (q (w 0x216c3ac87d3108e 0xe3401482170436 0x9dc20381e90382 0x9c40d8893f0136) (w 0x7840bf86850516 0x105c05f80c70afa 0x183da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,70729023469488079525765137),(1,4193041013739506657534169685653457884810518545),(2,9150684072475383972018),(3,1982578),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,93696215411453014768295958),(15,12618117929805699014681),(17,4612231017211802509374),(19,86),(20,128651517878315),(21,1026944424797028505),(23,9335137971073623384233),(25,126455515504783),(26,1414189110826254383),(28,516155),(30,8458081755156015649691427482067026),(31,128108541304966),(32,11677450286),(33,704545),(35,64080595584950316809027729),(36,126456387985547),(37,8892384588107202551977),(38,1085494515601891498),(40,12618090910408166268950),(41,128657894252640),(42,12618090910408166268998),(43,8892357580804968693929),(46,117269494288334069109948482),(47,576519580135317530),(49,111611974221965),(50,9335079445721964363929),(55,1433654),(56,386577386038278509654456906192164514570246),(57,9335137971074227364009),(59,66498447057536491931697290),(60,1892466),(62,2039922),(65,15771771019),(67,15503335559),(72,74959156763271189135605788),(73,101716638163113),(75,127005338452103),(82,5030631862445970701456995080716335),(83,123155503915032),(85,1052357241145241328294950420550),(86,11745239179),(87,12987070831177367224352),(89,524948239031931009697326416012),(91,76473229042217572799037457),(92,1139543212648063082),(94,1035951066040360999),(95,132506855677999),(96,111829881547431942942285874),(97,1531967),(98,4462672369230480880070081273847850),(99,139103925444655),(100,139),(104,1261703),(105,9003105606939358675099),(106,14698094739),(107,132506252230832),(108,67793224242979142597443319610135265312),(109,131956428775478),(111,1427416492866838577283415079489924183959781408),(118,8043618171439761440906),(122,7140022271288687504652877993533472),(125,73450951463264431780536494),(126,1080987070502019162),(128,133056679075979),(129,4722848400468722704410),(130,995412625906122888),(132,72543814002849087069298775),(135,1080987068354535482),(138,122407096840672632358789126),(144,1094495670428213395),(150,4722762847470307754006),(155,4442229027421021012352150330933270),(156,563016481593065534),(157,63),(160,8670996655769617268930),(161,995392285209403528),(162,11585037213481465929757),(172,16644055094),(176,203417369329699),(177,16980582641),(178,873792345753075846),(179,873796744135131270),(180,124804368777350),(181,1507377),(183,1080947480969535511),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(188,6937183315135774772478308088733751),(193,107214464712872),(197,886401642303803698613202640937),(200,9298167918433735606401),(202,132506587619498),(203,10201710726),(204,1121493075983941800),(205,1135030263950409857),(208,136355549847681),(209,4464621029226359275576),(210,326708295049934479401506150612768628858912),(212,120409074057386),(213,516150),(214,1135039057157431312),(215,95207667806854883429400614),(217,14832738502),(218,8412526041763293757582),(219,128102769434758),(223,8855473062466227134503),(224,138554572824705),(228,13872496542762679066649),(229,11611021448),(230,8412526041763025109131),(231,8671005639326553186472),(232,16711549097),(233,1026923531458699403),(236,1433671),(237,1085496716571394186),(238,1053937981860438154),(239,1053944578930204810),(243,15680218877804174196748),(246,128657625456687),(248,918831641232777354),(249,103375185313602399407587400),(250,1544785255830536266),(253,9298276025712023183453),(254,138554572996737),(259,1974501),(260,4722884429266077171738),(263,109413152407686),(266,21269676336945844846341055246007189518),(268,125355601141907),(271,1058442131310518414),(272,1053944579265749130),(282,15503581319),(285,38690090862199910749888537),(287,1080987066341269532),(289,136355549028406),(290,11289920813158069854226),(291,3691192343),(292,14315123814493300736017),(293,12483715218),(294,133052988022930),(295,1135033564968001638),(298,3449203),(299,102816485294234),(303,1135043455740813336),(305,1135030815786868892),(308,12765583798203610259485),(320,297135834677144667480610062360),(329,172627285393450),(330,172627285393434),(331,172627285327898),(333,1139547610225057986),(335,199027308986435),(341,1117021365549613208),(353,6125881982250684735367682497757198),(354,130305752514731),(356,125359158403214),(367,8264843959346414444571),(368,1058470171944370350),(369,11585609222860608757786),(371,138555109695617),(380,886472062269703259057531052105),(382,3416435),(383,15772434571),(384,596758131850878351295498240166),(385,139104395993282),(386,38689869393186286123597850),(387,4722911475605067776056),(390,8892141388229699272872),(394,10537255051),(395,9335169526511544565977),(398,129205905252491),(399,70372703944730),(401,2332704912893443004169322554933273),(402,3911160149773684113435),(404,1486237360156401674),(405,1486246156249423899),(407,8486511163792654278743),(408,1090000317608321229),(412,1053962173263995018),(414,37783175050993312379519038),(416,76473450479738993033724076),(417,1135043460908548225),(419,125359426871438),(420,1080987066072694873),(425,13288718411),(431,14942371661443848749073),(433,15302664334),(436,22951780374),(437,981886983818379406),(443,96218677321867),(444,1121521666373656776),(445,9298239960631724400663),(446,131956428898358),(447,1135030266030686301),(449,119860996235410),(450,133055135768722),(451,133055538421906),(452,601709890642776143012215996550),(456,16175169709),(457,138553498542134),(458,4722848421910810181674),(463,873796744336457862),(464,16645005533),(466,15839617163),(467,4722830383870988599310),(468,15503802569),(469,10067066926),(470,95792025181537141922588882546873236413758416766681122),(471,3187019),(472,14351864145614343323654),(474,129207314825370),(475,1540279456911474758),(476,1540279456911474710),(477,1540279456911376406),(478,1540278906820018198),(489,1253511),(491,8855446060664706367617),(494,1228945),(498,86322065752118),(499,136354476007629),(501,12618586319561517883414),(503,9298276008123595718808),(505,1855606749924368499),(506,138555109154870),(507,2535600817311215543840439949131810),(509,549957784193497929607120731413282958934050),(510,1558296054712647754),(511,1558296054712647706),(512,1558296054712582170),(513,1558295504352788506),(514,76473708756620688266338331),(515,138554573062273),(516,12550545547),(518,120960977551507),(520,76170591763467142023053466),(521,986403777450582091),(522,1062978719843836079),(525,626465669778049022139936506001),(531,1135030263882981434),(534,12765664862997775466522),(535,1121521666641985730),(537,1135030261869715484),(539,8670987639223037149322),(540,16175136817),(541,32040297801453765893636102),(542,4722830383871055749134),(543,139102919409821),(549,9335079443521531822237),(550,297140974714950986839901093940),(552,1135030266232520860),(553,15772377286),(555,1026942225639629000),(556,563013731606028350),(557,4243215040154100424746),(558,4243016880121228509206),(560,1540354773457977366),(562,12987084341976316444704),(563,1135043460975304806),(569,194620672491619),(570,9187559535775308972161),(571,194621209395299),(572,1094504467595583690),(573,74962403881183749829312690),(574,2040035),(577,203425893269605),(587,1932092074401251350),(591,1121528263644029030),(600,2454431560583041301546289728946210),(601,12765561280206010277917),(604,47153715432770366409023521),(605,1053944571010342955),(607,106390084357094681826557981),(608,5608458770086332391440),(609,27717009470),(612,1117020816129196200),(614,35063091929836598069747738),(615,91277847263391892178780174),(616,7708172342585058639872490431930394),(623,16175112368),(624,15385147569556775780426),(625,1058470170803470504),(628,1040454671707873338),(632,78622665482294),(633,16175112367),(636,2535581007851665260734022372622370),(638,277331515939597768003812868140),(639,1026919682631098536),(646,1080994218401956012),(648,12349464721),(651,13208449783257289736230),(662,1237127),(664,9298140877040802078813),(666,1058448728716075162),(667,1622161),(668,2535600816102142132265419658395682),(669,8707921672960638042284),(670,16242229475),(671,96768768532615),(676,123314123386407213708361757),(677,8633918497494601515146),(678,15771746443),(682,13724936101522781667380),(683,1135039612953886923),(684,63140865388220204789723465664258441250),(686,9335169527061367455956),(687,8412728729037172129949),(688,98967590600758),(689,13651153631026661310546),(690,1053944579802652841),(691,1103501219409182857),(697,7708226811946787259666526789640240),(700,1693423836756484184),(701,76171182131329593450250374),(702,1135039059909247105),(705,4612122915973915475997),(710,1121521666641903773),(711,1089973925906169995),(715,15772467405),(719,7526974223339490459784),(721,1425471),(722,28992077886),(729,14698029195),(730,4722803382066447106074),(731,13577348635934797389872),(732,1228827),(733,14315123789751604543522),(734,576519580135342127),(735,14942159955973048975366),(736,15089733908562725388294),(737,123617129618052973334986786),(738,810742502202146832),(739,1711436585461702748),(740,1139543212648267957),(741,2842939),(742,3547451),(744,14647165183078376472610),(745,120406792102030),(746,111063963394187),(748,1121521666642108610),(751,3514649),(753,2810159),(754,3514653),(755,12618009843414642122777),(757,12987070831177165439005),(758,2616715597422667195450545198678042),(759,3187043),(761,3187015),(762,120960977100942),(763,76473450479740094625972418),(765,810742502202245148),(768,1135039063265132714),(769,3547439),(770,3186995),(773,3449191),(775,8412728729038447247554),(778,3547447),(779,11745312918),(780,1414190210337841178),(785,119861331779730),(786,80273610948675),(787,14942313105852063088706),(788,1035924132972314758),(789,80273610948709),(790,1035908187906162790),(793,1080966725309087856),(794,16644882547),(796,14764736566),(797,1117025214578606280),(802,102814740168732),(803,111829881506892948957519927),(805,129758144053323),(806,4722780864068645797914),(807,3514711),(809,76171477202652687275352091),(810,9298212975316300472413),(811,8633760840166997958711),(812,3514715),(813,41210936217145906969877612866856222776),(815,616566986015765833424005963970),(817,3514721),(818,1053922586415644778),(819,125903880405126),(822,1228935),(824,16175136941),(825,1843413),(827,55616786497414924738887814),(828,108203104088588605979025455),(829,67707889381477186628796509),(830,9187505493132019597506),(831,1026919682966675591),(832,3481963),(833,1053910490579599466),(834,138555110064257),(835,132506990731433),(836,15705358563),(838,16980402344),(839,1433747),(840,3481969),(841,4612122917624927993888),(842,1622191),(843,14698127495),(844,4722645736836559159318),(848,1094477525197996179),(850,747786514375157155654841786382),(852,139104395960496),(854,139104396075184),(855,777501306706093033125370069039),(856,12483674158),(857,1414180314733232157),(859,102814740168758),(862,28186771518),(863,15436472490),(864,38690090731581227435180057),(865,11812544665),(866,139104396075183),(867,28455206974),(868,11342651537),(869,1026944423119003801),(872,1843293),(873,85222285688886),(876,38689020838445948128845853),(877,15772377233),(889,38690090862199362336251929),(893,1482928),(904,127008626122806),(905,138555109933185),(908,1139534415615557660),(909,1139547061274083457),(920,34714767716475112885402438281566097306805923577890),(922,7158129430352400441490),(924,837749804301860922),(925,38689869460746876463071270),(926,15436832973),(928,8412526042313250930856),(929,837768498281513023),(930,981864992377716826),(932,1116995523469181057),(934,11275575350),(935,1116994972370542650),(937,15101288653),(939,1163291),(941,8855491099955487432747),(943,128657491853510),(944,136349643120694),(945,1135006073687965820),(947,9298276004824792498305),(949,16174678189),(951,1139547060200341633),(952,106390195037559124419862560),(954,109411608748178),(956,1058472918575866025),(957,12550733878),(959,136354475475033),(960,1711436585998639196),(977,1117015865373171770),(989,8633733831765856927850),(995,101716369547318),(1009,1053962719596781674),(1011,1932092624492707862),(1017,11142297321521979711530),(1018,1135039612953886941),(1020,129207314342035),(1047,8633783371911648034922),(1064,1080963428250927248),(1065,837768498281513018),(1066,4722803382616941117472),(1067,9150621011627119288416),(1068,3449209),(1069,8855274904080005603375),(1070,7708172398800220013494626989596701),(1071,1925259),(1072,12483674283),(1074,11437499272096421175318),(1075,4722911482202137542712),(1076,4612231017210124419128),(1077,125909114945649),(1078,16980385949),(1079,129207985717422),(1080,1080990364070625377),(1081,2176968032516785356826),(1082,3481959),(1083,1053965468308422745),(1084,9150233641035196211287),(1085,4464634545523806371902),(1087,12765664863547799822362),(1088,15436693704),(1089,1269899),(1091,139104396075177),(1092,8855419025868775497821),(1093,28723642430),(1094,981883686357368922),(1095,1204366),(1096,1035907082286850064),(1097,1794187),(1098,11142315338119512449038),(1099,8965991420966902775942),(1100,282280554095039643588122443794),(1101,8486484144393913065499),(1102,1139543212648358057),(1103,7158124910807975280774),(1104,16980386011),(1105,1117024658647949328),(1106,15101141145),(1107,1597615),(1108,16711950489),(1109,1433754),(1110,1135043460169998426),(1111,9597009966),(1112,3449143),(1113,8633913992245169733770),(1114,3416379),(1115,1134987379708313724),(1116,1008886590141939808),(1117,837755852756664378),(1118,1135009372759793820),(1119,1135009373028253852),(1120,1139536065151385753),(1121,9335079445721964413122),(1122,702645114417979425),(1123,16711540905),(1124,54408008319310178454085665),(1125,1134990677303369817),(1126,1080966171660337169),(1127,3481903),(1128,1008886590477484128),(1129,1121522761589727334),(1131,1622155),(1132,13557612719),(1133,16711491729),(1134,1135026963334570077),(1135,1135043458022514746),(1136,64080595611984007657504902),(1137,1286283),(1139,581900130890490747562029564038),(1141,135),(1142,8855139800492855271457),(1143,16980418780),(1144,3449175),(1145,9335151511563212128460),(1146,80273610948662),(1147,2176963526167573512214),(1148,1008891537675518010),(1149,1035935120370294823),(1150,136354474958902),(1151,3416445),(1152,1117024659453255708),(1153,1261707),(1154,1117024661466521658),(1155,1026944423790395545),(1156,98967590600790),(1158,11745312907),(1159,10336018579),(1160,12550611091),(1161,8265123232005697019962),(1162,102814740168794),(1166,4722888963653842223154),(1167,14698070163),(1168,3416411),(1169,8634112174266663387270),(1170,1896072624640409638),(1171,1139536065151434946),(1172,132503232192566),(1173,136355549806721),(1175,126457260597382),(1177,1558357077675171866),(1178,8486484121853924925523),(1180,98967925956662),(1182,8264979100320718872634),(1184,16175161517),(1185,15101288605),(1186,132506252230825),(1187,15772237997),(1188,136351858401432),(1190,84122774093878),(1191,1914089222441812010),(1192,8670987639222433071242),(1193,11208343687),(1194,13651153631026661179442),(1195,16174678125),(1196,132503567728809),(1197,102266259734699),(1198,1080983767000817754),(1199,195),(1200,837753100084912186),(1201,1035947767102824487),(1202,2028404386284037923462673126735878),(1203,1035926882221416550),(1204,10537320595),(1205,15436677259),(1206,10268844167),(1207,9298185957574343622801),(1208,12765583798204147130397),(1209,16712081577),(1211,10134601863),(1212,111829918476942290041921591),(1213,136354543018136),(1214,247607957310063223079140941863),(1215,14698127502),(1216,129206173646957),(1219,91282533492991351870316558),(1220,1711436585662947419),(1221,6862873421734660751393),(1222,8080547702128564650126),(1223,8053997654),(1224,981886983818403975),(1225,316949224343263281998092230681),(1226,1878064270491967514),(1227,1139494278272917537),(1228,1507501),(1229,15772180650),(1230,129205704024239),(1231,32040223946946570214768650),(1232,9335169527061367455961),(1233,990912329109119178),(1234,4722645732437975711782),(1235,1067476269405634656),(1236,9335137998015013798062),(1237,1654919),(1238,15772377223),(1239,13208332681418425950255),(1240,129207314727054),(1241,27918336062),(1242,8634112156672665083962),(1243,136354542977176),(1245,11437499272096421175334),(1246,16175136937),(1247,9298276029566891032728),(1248,1053968764360220726),(1249,13651108582383788974135),(1250,8043618171438351753274),(1252,91277847448039477437923375),(1253,9335065910180782080090),(1254,316942875637783676450943328282),(1255,139104060407989),(1256,11745468558),(1257,916113412467674390415538610231),(1259,8633913992245169840270),(1260,1414193508872806426),(1261,3416427),(1262,564568365803622983227350941789),(1264,13872496542763753201720),(1265,626465668597358320024316780571),(1266,132506990731465),(1267,136351858360472),(1268,13208386729564038815782),(1269,1026944424797077698),(1270,9298240006267967332527),(1271,1974445),(1274,14020088508102268903453),(1275,138554573168844),(1276,4612122917624525439038),(1277,1026919682966675598),(1278,1135030259722166361),(1279,13356005721448725102666),(1280,8412728726838417309849),(1283,900821639964467334),(1285,1117024664419311718),(1286,8671005667916338757826),(1287,12349415569),(1288,4722888963654916128830),(1290,10201784459),(1291,1090000317541212365),(1292,8892019777293851410572),(1293,13355827335),(1295,8855446057364291846193),(1296,70372704010266),(1297,8855473062466562695215),(1298,1843289),(1299,981868841540862042),(1300,1163399),(1301,8412728726837745918105),(1303,1974441),(1304,9187505471139035340972),(1305,9150593965844059193433),(1306,576523978181894170),(1307,1117024664016519257),(1308,1080992560543703057),(1309,126457394823362),(1312,601709588411321238805166506118),(1313,96217066455174),(1314,13208413754460270772294),(1315,9150670529787040497816),(1316,1654929),(1317,792729751416569992),(1318,9298240006267967594700),(1320,1026923531190263976),(1321,1892487),(1322,1080965077316993168),(1323,9150670556728431165638),(1324,1085496718383251629),(1325,1080990361922691111),(1327,1117024658647875681),(1329,76171477310752275358351477),(1330,16175136913),(1331,9298239976027773534337),(1333,124806650757288),(1336,15436816586),(1337,222108463186019),(1339,16174743697),(1340,16175128745),(1342,1089973925570625682),(1344,1089992070801293514),(1346,1139543212648308937),(1348,132506923630797),(1349,9187505488733100589209),(1350,16711549081),(1352,9187505493132153921730),(1353,129208053096648),(1354,15101263965),(1356,12765935097667786596378),(1357,810742502202212376),(1360,1053941280395296874),(1361,1261713),(1362,9298249016216605442267),(1364,1008905284121591904),(1365,47153494062834282639663137),(1366,564555065922452715531917860897),(1369,1035926881885814886),(1370,133055672705229),(1371,1117019159478525991),(1373,8634112112688173015079),(1377,10537345171),(1378,129207382007955),(1380,10537279627),(1388,1711491561848447083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec1dd85e303fd 0xdec1a8834705ee 0xefc1ef8457004e 0x101c34280290b42) (w 0x423680bf018e 0x1a141458407054a 0x2fc063857d02fe 0xde4342400183da)) (q (w 0x2fc0008a5502f6 0x11b4063809b03f2 0xa606380bf080e 0x70401482e9085d) (w 0x2954342840702f6 0x26c0fc80bf0002 0x31c203846b018e 0x5fc5334001817e))) (q (q (w 0x2922014c18102f6 0xa423583df08ae 0x40d684070d0a 0x101c23680c7017e) (w 0x3b2000c0bf018e 0x7e44a8409b911e 0xb6400a82dd0002 0xa941518182817f)) (q (w 0xaa40e040c792e6 0x283205fc0bf018e 0xa423683d907be 0x31e2b58001017e) (w 0x3b606380bf0535 0x5fc24782a90a75 0x15ac2b4853d01da 0x31e00081f9018e)))) (q (q (q (w 0x123c01484350b39 0x160432f40ed8922 0x31c0c1c20708da 0x26fa05fc0bf0002) (w 0x11bc24e82f708a6 0x119c230836d0a82 0x904003856d131e 0xacc151825d11be)) (q (w 0x9bc136823704f6 0xfd412f80010b42 0x182c47888b1017e 0xfd412f85ff048e) (w 0x1ec1b140c7817e 0x1bec10880c70402 0x1c22063c1810b42 0x2a1446141ad8b5a))) (q (q (w 0x31e15a80c68363 0xb9c2d680b90fa9 0x172205cc4cb0fba 0x60405f80b90362) (w 0x27941f641b18002 0x119c05f846d0ce6 0x78605f83f5031e 0x26da0f4c51d01ad)) (q (w 0x7b6254846d0626 0x60405c839b0601 0x11ac23680bf0002 0xfd40c78467030a) (w 0x84e05f81b1018e 0x84c26e81e903d9 0x119c00081850172 0x2fc06383f5031e))))) (q (q (q (q (w 0x31c0d881e10362 0x31c15a8684818f 0x2fc38d40c7817e 0x29ac15483408363) (w 0x1ab20f0c00103f2 0x40d881e1045a 0x25043b341b1818e 0x406381b10d0a)) (q (w 0x1a144a280c7817e 0x6c605f80010172 0x1c20d6c1ad0e19 0x9ac13d88290da2) (w 0x22c40ad818d06d2 0x39c47b85e50c9e 0x9c12086210c3a 0x15b4202800713b2))) (q (q (w 0x6742d0822f1146 0x90c0d682a9120a 0x227405f82bb1202 0x1c600080c70362) (w 0xb2c202827108b9 0x9c00380e70486 0x6b415489050ada 0x1c415d89010486)) (q (w 0x31c0d8889d017e 0x11dc28b40718002 0x211441485bb0bde 0x22c4305826d04f6) (w 0x67400084cb0b42 0x90411c815f031e 0x228a0f4c1bd0486 0x8bc4b2820100fe)))) (q (q (q (w 0xb2c3ed88290422 0x6742d0827104f6 0x1fe0de81c50486 0x127428c80250401) (w 0x16ec2f784770932 0x21143ed882912ca 0x63c00084cb0b42 0x90c120823902be)) (q (w 0x3e2012c1bd038a 0x126424e85750042 0x16ec4b285ef08ee 0x942d688210fa6) (w 0x184430988750bbe 0x7a42ff807f04da 0x67400084cb0b42 0x90411c815f031e))) (q (q (w 0x860de81c50486 0x2e420d844108d5 0x40d880c702ee 0x5ac3f94025817e) (w 0x187c0d788cf04e2 0x228c0a88021052e 0x282c0c788f7004a 0x2414202824300e2)) (q (w 0x31c15d89010552 0x90c12381b1017e 0x6c444381ad017e 0x8600080bf018e) (w 0x840d088c10d09 0x249a012c0010172 0x7e415488a510de 0x1c600080b90042)))))) (q (q (q (q (q (w 0x9a03fc2a50e91 0x188432c83ff06e2 0x194c07d800713b2 0xfd40fc82b30df6) (w 0x22b4343807f11be 0x405c80250056 0x84235841700e2 0x1c401286870ece)) (q (w 0xd0a03fc0250722 0x31e48380bf82fe 0x31a07dc2310d85 0x2e405f807f0a06) (w 0x1c401280210002 0x31c15a81e080e3 0x22942648a890ce2 0x3ec03880010172))) (q (q (w 0x844548021004a 0x9614283d68043 0x1c640385ab0fed 0x1fe3e185ab0fc1) (w 0x64205cc22d14b1 0x64205fc289050a 0x15fc05c825d137a 0x2e60b180010042)) (q (w 0x1c41b881f500a1 0x29c4159837f0642 0x149411881910282 0x123c54580a701ce) (w 0x9c0038a890a3e 0x42c483bf0ad2 0x2e405f856b00fe 0x1fe01081630726)))) (q (q (q (w 0x41c05340b98b02 0xe4c07080e704b6 0xbdc2298070814f 0x21d447b849b0226) (w 0x109c120826f0c22 0xe4c0c780010b42 0x10cc0cd84ab0042 0x1c01380a70566)) (q (w 0x13140c880b90ad2 0x2fc2b5824f00fe 0x44a0802102c6 0x96144802480e3) (w 0x1c401082b9080d 0x6f40ce828080ff 0x39c244825302ba 0x21cc266845b07ae))) (q (q (w 0x8fc08982b511ee 0x9c2b8818f0576 0x1fc2b480070482 0x36c20382a9021e) (w 0x1c424f802100e2 0x1c401080fd0042 0x40fc82e080ff 0x8403884070552)) (q (w 0x15ac2b4853d00fe 0x7e415489a880e3 0x1c4389892b0002 0x221c346407f8042) (w 0x1c449580010e26 0x9a000c07f0042 0x9a010c3bf00a2 0x2a6c00381130646))))) (q (q (q (q (w 0x17ec2b08853111a 0x2a3401288a10ad2 0xaec15c816303a2 0x9c420b82a9056a) (w 0x24c38d40258596 0x168400080410596 0x24aa012c6a9004a 0x1c6012846b0d5a)) (q (w 0x9447781d10e81 0x168400080410572 0x10b2012c071056a 0x9c08989d90b96) (w 0x138c44680070642 0x214c1eb88a10ad2 0x1c6c34685fb0ac2 0x10401282290446))) (q (q (w 0xaec15c85a10002 0x272a012c2a9056a 0x15ac01389670182 0x15a400380251542) (w 0x8a411183d70e36 0xae42d080010082 0x278c4ec4071856a 0x904038869d0b9a)) (q (w 0x17ec38d8569000e 0x8a411183d70576 0xae42d080010082 0x44c2f64071856a) (w 0x223455981bb06e2 0x3b42b58199004e 0x2a8415d85fb02c6 0xad415c8741004a)))) (q (q (q (w 0x40208569000e 0x15a400382410b42 0x1c40e8407f80e2 0x1c4165407f80fe) (w 0x104186871a8127 0xad415c85a10002 0xaa42b28092814f 0x1c403f80a7004a)) (q (w 0x1fe2d080010082 0x1c4495804b0edd 0x942d080010082 0x11d2012c07f0552) (w 0xad403f802502c6 0x58c0ac402580e2 0x12c0e882428097 0x10401285610446))) (q (q (w 0xad415c85a10002 0x44638040804b 0xad415c88530b42 0x2412025c2a9004a) (w 0x214c111804b005e 0xae415a82a9004a 0x962d080010082 0x8a438982e701ad)) (q (w 0x402080250d0a 0x12e546802f8b42 0x12c11488a9080d 0x942d080010082) (w 0x264020404b805e 0x2642038c5a10002 0x1c40a5819713d6 0xacc151846d07be))))))) (q (q (q (q (q (q (w 0x101c0e0802914ce 0x1041148223043a 0xbc01285a10002 0x7440cc404b8096) (w 0xbc2d080010082 0x940fe404b8096 0xb2c0f58a3080e3 0x8a426f804b005e)) (q (w 0x1fe2d080010082 0x1c2049c569005d 0xa8c1b5407180fe 0x1c420383e30566) (w 0x15f2053c025005e 0x9403f82cb03d6 0x4a4486407f8096 0x24c0538a170442))) (q (q (w 0x12c11184ff040a 0xa40e0867d043a 0x8a40178071080e 0x1684000804100fe) (w 0xa427f82a3004a 0x1fc1148223043a 0x402080250096 0xbcc22a40018b42)) (q (w 0x964b7846b05e2 0xa62e3841313fd 0x2632017c6a1000d 0x1504003404b8ba6) (w 0x1fe44b800680e3 0x1192049c5290499 0x156c00340a78002 0x2fe00085768173)))) (q (q (q (w 0xe1a063c5290709 0xe0400340db8a52 0x3f6000859481db 0x1642087c0010a35) (w 0x42c941598002 0x5ae294853c82bf 0x1a620c8c00110a9 0x436041978002)) (q (w 0x66e294855c8333 0x219a0d0c0010985 0x42d241ad8002 0x6c600086bc835f) (w 0x222a0e0c0011365 0x436341e18002 0x7ae00086f283d3 0x1a0f6c00110b9))) (q (q (w 0x14a454041f588f2 0x8162948a1683fb 0x2a92109c5291341 0x48400342178a52) (w 0x8862948a7c8243 0x1a111c5290b1d 0x436c40d381a6 0x90e000873a847f)) (q (w 0x298a123c0011421 0x4510424d8a52 0x94e00084d0849f 0x269212fc0010b79) (w 0x42bc426b8002 0x9de000843c84e7 0xc7a140c0010b69 0x451a42858002))))) (q (q (q (q (w 0x37e00080de8513 0xc1a14cc0010cb5 0x14a419842b18002 0xf6000803c85cf) (w 0x1932180c001074d 0x290400343078002 0xc160008304861b 0x1a18fc0010d49)) (q (w 0x41044005800a 0xc8e00083948413 0x2ad2080c5290201 0x43b843278a52) (w 0x4de00081368663 0x2472096c0010259 0x4081433b8002 0x8ee000823a8207))) (q (q (w 0x17a1a0c0011325 0x44e6405f8002 0xd8e29484828687 0x852003c389000d) (w 0x406c42158002 0xde600083ac81b3 0x3121bdc0010ae5 0x14a40bc40c58002)) (q (w 0x600081a482f3 0x27b20d2c8b10361 0x1cd40b482290552 0x26740ea8123024e) (w 0x1de40b580068703 0xa942458a6b03a6 0x7541c08257133a 0x74e0d2826e800f)))) (q (q (q (w 0x44c2108253052d 0x2340eb862884a7 0x9040cb408d8012 0x7a4238894e83af) (w 0x1ebc12187ac84af 0x173411e80348487 0x12b44f4423d835e 0x1eb433c87828703)) (q (w 0x90408143858f5e 0x142a181ac8207 0x1e6c09c879c870f 0xe3622283e68713) (w 0x160a1c8c1130609 0x13b40ac439382a6 0x4e21cac2290a42 0xeb638a83a78856))) (q (q (w 0x6e452580330165 0x15ac2c385611272 0x1434031819b139e 0xe7417a83190ace) (w 0xae43c3879111e6 0x504479839d03fa 0x144c1b386d5064e 0x1e2c20b87870f22)) (q (w 0x132019c715083e 0x12ec4e080410452 0xc8416284d709a6 0x7f2026c4ed0f2a) (w 0x7a4340804d1346 0x58c10981ab0552 0xcc3cb8163062e 0x107c3c5841708be)))))) (q (q (q (q (q (w 0x16cc47a40338e2a 0x1b544b6804d81aa 0x54c031c1550dea 0x1c541df81910167) (w 0x1e0a0cdc0330356 0x66c3c583910552 0x9c0d587150066 0x1e0c36883908067)) (q (w 0x6ac38a878b0552 0x2284019878d004e 0x2a42019c0330f1a 0x1443c587910f0e) (w 0xefc0d581e10c9e 0x18c2c1419b804e 0x1e2c0cd878d0726 0x193c38a83bf00a2))) (q (q (w 0x9c019879d03c2 0xf7436a40638356 0xefc3c6858302aa 0xc120cdc79d0e2a) (w 0x1d4c3c584210b72 0x18c070819b0cfa 0x1e7438a87870f22 0x18e0d580270066)) (q (w 0x18c3cd81a107e5 0x66e0d580330f3a 0x6ac01983ad0f39 0x1e32019c0630f36) (w 0x28aa019c0330336 0x6c2031c7870f22 0x6e6028819b91e2 0x105c224858d0711)))) (q (q (q (w 0x6ac3c3879108d6 0x236c3a642c58066 0x1c540a9878c862f 0x1e1c3c8844b1186) (w 0xe2615d8714864f 0xad42b0439d82a6 0x54436a82b9008e 0xe743c684490e2a)) (q (w 0x1bd419382e905d6 0xad449c42e98f0e 0xc9e15c87c70596 0x1b540aa80650f19) (w 0xba43c38791064e 0x54c31c40658712 0x1bd4032871505d3 0x18e2193c2bb064e))) (q (q (w 0x1b5415d871502aa 0x8fa032c065064e 0x1e0c27687950c96 0x1d944ad80fd0b8e) (w 0x283c11387970ef6 0x10ac3e382cb14ee 0x54c37a81550daa 0x1e740d086b50f1a)) (q (w 0x9a2193c1ab00ca 0x7dc3c1834d0642 0x19641938075054a 0x55436a81ab03c2) (w 0x25b4026878b0f1a 0x54c37a81550daa 0x1d638a846b0f1a 0x1f1c0e580ff07b9))))) (q (q (q (q (w 0x8ac19340ff8596 0x1343c5871501fe 0x1bd2026c46b12da 0x13638a804d05d2) (w 0x1bd43c68a0108d1 0x13436a815102aa 0x1d438a87870f22 0x1e340598450809b)) (q (w 0x1d638a804d00ca 0x1e1c3c8802b0049 0x25ea059c07500ca 0x2cc23682c500fa) (w 0x1e4421740ff80ea 0x72e07f80750f0e 0x134032867308a9 0x11a174c0ff00ea))) (q (q (w 0x252414682e90862 0x1e1c16586fb0396 0x3fc0598075009a 0xc6c04480b0808f) (w 0x183c2d9846d03e2 0x1343c3879105d2 0x11e02380ff00ea 0x13403a8791068d)) (q (w 0xb8c0fa8a3a8167 0x43445783d30d6e 0x1734047894d0292 0xd141a582c5035e) (w 0x1e44483846d114a 0x54437a81ab0f0e 0x13403a80470daa 0x23d2023c0b30e2a)))) (q (q (q (w 0x2b0c1e983e51206 0x24e40a1404d808e 0x1e44235855f0636 0x3f203ac0470f0e) (w 0x6840d683f70d6a 0xe6c18480570f2e 0x1ccc20b855f088e 0x6ac3c387910f0a)) (q (w 0xefc02380650f3a 0x744235879b033a 0x11c165874d04e2 0x1a2c1fb810e80af) (w 0x21ec25681a106ca 0x1d340ce80790f26 0x6ac3c287330f36 0x1e7402382c5077e))) (q (q (w 0x24a43cb821100ca 0x163403a86d500ae 0x11b402387870f22 0x1d623180fc80af) (w 0x6b435a84b507ee 0x1e1439981a10562 0x1e6c3bf879d0356 0x1d340ce82cb04e2)) (q (w 0x55c36a8939062e 0x13437a80570f1a 0x1e5a032c065008e 0x1d34165806512b2) (w 0x11c0ab86d51272 0x13437a80570f1a 0x15e162846c809b 0x11e02682b3008d)))))))) (q (q (q (q (q (q (q (w 0x11b44db83130a6d 0x1e443c386cb0b1a 0x91408b824e809b 0x3742eb86050762) (w 0x3e407b85510076 0x11c3c28733035a 0xdea01dc1a10bb6 0x24a43cb80030a2a)) (q (w 0x9c416582b30422 0x4cc3c287330076 0x68435a86a70d16 0x6e41dc836f06e6) (w 0xf92001c1e10c9e 0xc07081490cda 0x1d8401386f50f36 0x21b43ce40038276))) (q (q (w 0x1b5415387830006 0x250c3c54003809a 0x163423680630006 0x7a2001c7870f22) (w 0x1ec13b403b90ea 0x18e4e4880c809b 0x1fda032c3710675 0x44c402408f85be)) (q (w 0x281c08240b38e56 0x4a06ec3a3020e 0x68a07fc283050e 0x8d452141058792) (w 0x45e4c587a6821f 0x524120810d049d 0x1c040a8871e8287 0x17ea0cec8c50dbe)))) (q (q (q (w 0x1b5a0d5c5c502aa 0x6aa0e5c71702aa 0xdc40f941f18572 0x7ae2a281ea83e7) (w 0x6c20fac0e710c9 0x49c111424584aa 0xa1e26086de8447 0x193c33180a702f1)) (q (w 0x43e347810e851b 0x125c0f042238446 0xb7e2d18040858b 0x4a439c42238446) (w 0x97445f4129824a 0x171c47f81c084bb 0xb8c279882285c7 0x63c0208415103e))) (q (q (w 0x1eac0d7861504da 0x2acc247848b03ae 0x5fc0bd81810ec6 0x1f4138856b082e) (w 0x1624145870301ce 0x1382174c491091a 0x208c40f81c108e2 0x15ac55982070666)) (q (w 0x5ec0c0807d0ec6 0xba40fe832102fe 0x1d0a0fec07d05e6 0x5fc0bd81810186) (w 0xc260dc87fa85d3 0x2202189c43511dd 0x13bc23884d30642 0x29344118317903e))))) (q (q (q (q (w 0x1d8c0e089db040e 0x1c0c07383090626 0xba423683bf07c6 0x15ac55980270f22) (w 0xbb4245818100fa 0xc6e178817f02f6 0x1d8c18d81391055 0x105c0c0817f02f6)) (q (w 0x123c176863a864f 0x19ac17c433b8636 0x62c27d85c309f2 0x208c0d184ef0a72) (w 0x1f143a584810676 0x5ec0bf80791566 0x6c430587910302 0x57c2a7855101fa))) (q (q (w 0x20ac0e088ff082e 0x5fc3b18a250636 0x1fa4193818102f6 0x85c011881e85f3) (w 0x60428987630916 0x207a10bc17f02f6 0x1eac43780c5038e 0x9d42ac40c58082)) (q (w 0x21ec4f083c3079a 0x23fc42c87c50e96 0x6c4305818b0382 0xba417c846a8317) (w 0xe4415487aa85f3 0x5fc0bd81811212 0x23bc20b82ed0e32 0xbe418982e90ff6)))) (q (q (q (w 0x93c11b80708637 0x1eac259811306da 0xc6c0e089210552 0xc4c20b87fb05d2) (w 0x122c17c88ef0e32 0x199a17cc49105da 0x6ac06a85b312da 0x5fc0bd81811192)) (q (w 0xbe415d844f1016 0xc4e17882f311de 0x60403e8a330321 0xbe4405817f02f6) (w 0x97c45580408637 0xa4c0dd84e5103e 0x6bc14485cd021a 0x1e44120848f0916))) (q (q (w 0x23bc20b83130636 0x1fea189c2a90f56 0x138c1908a4d067a 0xbe440582f10916) (w 0x5ec0c083130ec6 0xbb4411831702fe 0x276c4848ab30ec6 0x5ec0c083130382)) (q (w 0x15ac103831782fe 0x78c1bd431b80fa 0x23fc34885c309ae 0x7a408280d913b6) (w 0x2a4c40f84ef0382 0x220434983210ff6 0xbb455989091466 0x1d8c3e2874b0902)))))) (q (q (q (q (q (w 0x6040bf817b0626 0x81c411831b1056 0x1fea06cc2f91016 0x1e45198693042e) (w 0x202c103882301b2 0x5ec189876305f2 0xc6c415818102fe 0xe5406240d98f22)) (q (w 0x1c8429c82a71046 0x105c21584230ff6 0x2fc3c0898902b2 0x6b442c88ff04ea) (w 0x1e4451981b10382 0x1d2c2468079049a 0x1d8c17c880b0f8a 0x6040bf817b0626))) (q (q (w 0xbe443540c59056 0x1a5c56488e082b3 0xbcc17882ed1586 0x81c41181590f92) (w 0x9e427c80fc82b3 0xd8447f85510a9e 0x10740e0818b0562 0x1d8c40587c50e96)) (q (w 0x1e4417c8a330626 0x24241038823095a 0x5ec0bf80c51566 0x4120c5c82b0302) (w 0x202c0ac870304f6 0x81c411879105f2 0x5fc0628ab31212 0x1fec415818102f6)))) (q (q (q (w 0x16cc47040c58316 0x23240d580d512da 0x6040c587fb018a 0xbc40bf817b05da) (w 0xbe440587c905e6 0x29dc18b40c581b2 0x36417c880b0356 0x5ec0c0807d0ad6)) (q (w 0x366062828b02fe 0xdb411480291045 0x30429980410ff6 0x139440f84711392) (w 0xa24149810d0376 0x36415387ab0482 0x123c2458a8d0422 0x24242b58ab30ec6))) (q (q (w 0x6bc2e686030f22 0x23fc4ed81b104aa 0xc4c062807d0382 0xa60bf817b0302) (w 0x39c1e581fd0611 0x1e44014870307d2 0xc4c062807d1212 0x5fc0bd82ed0302)) (q (w 0xba417c880b05e6 0x3160cd83b88053 0x213206cc13b0589 0xe5c03b410593fa) (w 0x183c311407785de 0x3cc452846d08d6 0x14b401480cf05b6 0xbac03c896a82b3))))) (q (q (q (q (w 0x3620bdc0db0706 0x3ca06cc36d01c2 0xe0a0bfc0cf0a5a 0x3120c0c2ef065a) (w 0x5c40ba807d1466 0xccc19b80db02e6 0xdb416d80e10276 0x9c0788159019e)) (q (w 0x5ec19c40c582fe 0x5ee06280cf0302 0x1ce444a82111519 0x1040a581a900f6) (w 0x28cc0b2813b1486 0x22e420580e1026e 0x5c40ba817302b2 0x59c33281af0c06))) (q (q (w 0x5ec19a80c505b6 0x5fc01380cf01e2 0x9044aa40c58276 0x5fe17b82c482f7) (w 0x38417b83bd004d 0xbdc06c418186da 0x3160628351004e 0x2ab4063839900ed)) (q (w 0x22e40628089028e 0x5d40b8817302b2 0x1de01480cf05b6 0x43408e867b060d) (w 0x31e0d482a10e8a 0x67c16282fb12c9 0x9dc01381e3038a 0x9bc1ab807b0602)))) (q (q (q (w 0x193c458818104da 0x31c39c81e10362 0x11c1b680e1031e 0x18940ac8167018a) (w 0x10431582db02ca 0x31609d80cf1486 0x314316807700f1 0x36c03c4077819e)) (q (w 0x102c0bf8358818f 0x4ec03b814b018e 0x18b4013836d01c2 0x32429680cf018a) (w 0x31601482f480ef 0x2832063c0291181 0xa450040d98052 0x5e014801681b7))) (q (q (w 0x32009c0290025 0xa42fb400d8052 0x566014829a828f 0x1d020bfc0290cfd) (w 0xa44fd41818052 0x66e0148a508317 0x16320cfc02913b9 0xa436541ab8052)) (q (w 0x73601481cc83c7 0x6d20fec0290c1d 0xa416441b58052 0x85e0148346840f) (w 0xaa10cc0290431 0xa42ec402b8052 0x5060148140849b 0x40a014c02901fd))))))) (q (q (q (q (q (q (w 0x7fc03d80790eae 0x6bc1358603017a 0x8441148041038e 0x1e9c3c68039101e) (w 0x9ae120825e81ff 0x1043c680bd00f2 0x23c14b42758072 0x72099c133038e)) (q (w 0x12c554401d81ce 0x205400e87010d86 0x4cc013807d00a6 0x1e3401c880f0f86) (w 0x14e086805e8097 0x133c03d826b0095 0x22c4020880f04ea 0x6bc2e686030362))) (q (q (w 0x2aa2025c78d0072 0xadc37d82cb12b2 0x148a025c04b0e3e 0x1e9c0258565134e) (w 0x12e07f82cb01fe 0x3fe10589d103bd 0x9c4165821106f5 0xb4c16a85628267)) (q (w 0x6c412a807903bf 0x1514123420b858e 0x66a123c2d305aa 0x29e410587690452) (w 0x1f6a0cdc2a90fbe 0xc8a0cdc19b0ad6 0xb5416886b1038e 0xa7a105c79f0072)))) (q (q (q (w 0x132c0e089db12ae 0x1e7c10582290072 0xb544e1419b8336 0x1e4105c24505a6) (w 0xe34109426b8072 0x77c3ef8501028e 0xefc1db864905fa 0x1f6c16982cd059e)) (q (w 0xaa43cf41478f72 0xff43de421384d6 0x1f0423484170056 0x193c32c83b70792) (w 0x77c0f5869b0df2 0x1ee40a382130fbe 0xb44167856b0fb6 0x66c3e782d3059a))) (q (q (w 0x14b4312414780f2 0x23404c868f029a 0xec24e419b828e 0x66c3b481df831e) (w 0x51c3e582d5059e 0xb5416781de8337 0x30c3cf41df8f96 0x66e0cd80c38072)) (q (w 0x6c40f4860b0155 0x1f3c16a813b059e 0xb440a387cb0336 0x1f2c52287da8157) (w 0xb54167807900fa 0xb3c4d7403b8076 0xb1c01d414785aa 0x1f2a0cdc0ab0fa6))))) (q (q (q (q (w 0x1f6c30581470ad6 0xb1c0cd82470362 0x51e3b482a90fbe 0x1e7c3b482c70415) (w 0x1e40ef4147828e 0x51e3b482c7028e 0x4ec055803b0fa5 0x14cc13383688077)) (q (w 0x23c43058255093a 0xb4c16a82cf0362 0xee3e5803b0276 0x78201cc0390415) (w 0x4bc3de419b8186 0x25c08686250806 0xb4c16881d50a6a 0xabc1568012825f))) (q (q (w 0x27fc31287df06ee 0x7a40dd8681012e 0xb4409787cf0646 0x30c05587d305aa) (w 0x51c0cd86590076 0x8dc12285328027 0x30c16982d50026 0x4c01c879e8027)) (q (w 0x49420187bc8027 0xda40708617021a 0x193c0a382d305a2 0x1e4009819b0cb2) (w 0x89410640138076 0x4e00987848073 0x64201cc1930071 0x5dc0e7403b87aa)))) (q (q (q (w 0x6442988846812f 0x30e08480ab8d26 0x4262a1836d00e1 0x1faa097c13b0349) (w 0x4ec0f04147865e 0x64e09d81ae82ef 0x6820cdc13b13f1 0xed41c341a58276)) (q (w 0x1c241e880ed024a 0x4ec42287ef01aa 0x354066870904f6 0x1f409288450292) (w 0x28dc0c840ed8f2e 0x65e09d8196839f 0x4400c8167123d 0x247a0eac54b0016))) (q (q (w 0x97c41d41df819e 0x10409281df076a 0x3b43cb82410276 0x6140e941eb8f62) (w 0x185c04c80e11166 0x4940ef83b50022 0x3b43d8824103d6 0x4ec0e040ed8276)) (q (w 0x3b607687968383 0x1a3c076801103a9 0x3b609281df076a 0x105c444846b1021) (w 0x74e487811901da 0x756190898101f9 0x8fc0dd875b0d6a 0x43440082850342)))))) (q (q (q (q (q (w 0x10409d87b101da 0x1a3c06388470276 0x1c9c00586330032 0x77e0e9890f0232) (w 0x1c9c0aa83dd0dcd 0x4ec0c841eb9022 0x204403e81ce8417 0x7ac3f783050276)) (q (w 0x3b408680ef1002 0x77c0e9890f0232 0x4ec18241cf8276 0x1fbc1a4800083a7) (w 0x1c24373815101da 0xffa000c727039e 0x193c32c8021152a 0x1e5c08989d90c42))) (q (q (w 0x1f4422402186e2 0x296c137801d0482 0x1020a8c13b01ce 0x73c38481510d1e) (w 0x4ec0d786150fde 0x8400041518f2e 0x5bc0a883dd00f2 0x3b440087ef0e4e)) (q (w 0x296a000c969039e 0x1e5c432826d00f2 0x8609d81af0c2a 0x6ac40881570185) (w 0x8413d82bb108a 0x2a8c373868f0082 0x3b440087090032 0x38406587970fde)))) (q (q (q (w 0x8609d81cf0002 0x1a3c03d82150081 0x8439381130136 0x38414788210022) (w 0x3b440080010f2e 0x642000c13b0026 0xd24153888911da 0x1ec40e780ed1022)) (q (w 0x72010c13b0002 0x102061c13b031e 0x11ec00388330602 0x150c038807d00f2) (w 0x2c01781bb02be 0x52c03d87970032 0xaa44238149019e 0x4ec00087b10246))) (q (q (w 0x78435a864f07d6 0x211c3f784210342 0x20040a482a901c2 0x43d8812301da) (w 0xe7c09d87270042 0x48c00880190016 0x1ec415380010f62 0x4ec10040018002)) (q (w 0x4609d81fe800f 0x9b2010c13b0405 0x4ec137402f8276 0x33e09d88688083) (w 0x662076c13b0d25 0x4ec0d641518276 0x64609d81b082df 0x16fa0ccc13b03d1))))) (q (q (q (q (w 0x4c2e041a18026 0x6be0098626835b 0x14e20d8c0130899 0x4c1fb41cf8026) (w 0x78600984b083bf 0x4e20f4c01309f9 0x4c4b241398276 0x7fe009897c83d7)) (q (w 0x1522100c13b08b1 0x4ec14042038026 0x45600981148427 0x37e009813b01bd) (w 0xac20d1c13b0345 0x4c1af42258276 0x91e09d8582848b 0xb0a12fc13b060d))) (q (q (w 0x4c12442678276 0x9ae09d83228493 0x4b209bc13b026d 0x4ec11d412d8276) (w 0x9b600983428477 0x852048c13b0121 0xde210ac0130276 0x4c02e426f8276)) (q (w 0x17609d80a48027 0xe9a011c13b0045 0x4ec1c940a58276 0x75e09d81d684eb) (w 0xe420dcc13b0371 0x4ec17142818276 0x95e09d82568517 0x90a14dc13b099d)))) (q (q (q (w 0x4ec11e42438276 0x7609d801c847b 0x2aa01dc13b0075 0x4ec03240ab8276) (w 0x4ee29686d280cb 0x239a0bcc1790fc9 0x224c0b48893158a 0xe940ed429f881a)) (q (w 0x14ac3f341db8a06 0x39c11d819702ee 0x16414a42ad84f6 0x186407e40598526) (w 0x1b8c0ab8704855f 0xb0e37d81808563 0xb1616586fb148d 0xa7e4d68333053d))) (q (q (w 0x290a162c2290589 0x29ac27142c792a6 0xb364af81648593 0xb7a0a1c0e10285) (w 0x185402042cf8a22 0x99c0c78a2285a3 0xb5613d81a285a7 0xb6e1f788511179)) (q (w 0xa140de81c503d5 0x7ae0c985cd052a 0x15c409c84210121 0x2f41688192852b) (w 0x1cb4048872685a3 0x4f609e86768123 0xb8e03d827705bd 0x9be13789250321))))))))) (q (q (q (q (q (q (q (q (w 0x2fc1b081df00e9 0x89447f86a704f2 0x1d61e481c1034a 0x2fe0a480ef105d) (w 0x2fc08d81190cc9 0xc43dd40bf92da 0x9e608c8aa283bf 0x77e0a481df0295)) (q (w 0x214058802d0299 0x9e40ef811b0cca 0xb409f81de805b 0x3ec51c402d84f2) (w 0x1c1c15982b71542 0xb601686e502ae 0xae40148a0f1541 0xd844cf4029856a))) (q (q (w 0x8fc100838f06b6 0x20ec05682df04be 0x1f8c3ff841f103a 0x1c1c0148841009e) (w 0x1c940aa86e502a6 0x49c3d78a19005a 0x52c0a6810d00c2 0x1c1c0aa86e50102)) (q (w 0xa6016872502a6 0x18633280ef07b9 0x54c383896d0052 0xb439281550dca) (w 0x244420486648053 0x13c4cf402d92da 0x84c1c58061103a 0x5dc32c826912e2)))) (q (q (q (w 0x1ebc089896d061e 0x1c943f187ff005a 0x1c9420f820b017e 0xa43f187ff017e) (w 0xad415c8aa0805b 0x224c332404f81f6 0xf4c027865501aa 0xa410583671076)) (q (w 0x2a82030c02d0dca 0x20607d86fb0ed6 0x13b407881b70a3d 0x10ac07e81070216) (w 0xa0c159872504b6 0xb4040822d1542 0x1ad4027884101f6 0x1841df8a39034a))) (q (q (w 0x21da016c02d0dca 0x4b2027c02d08be 0x1fb4073804f03b2 0x13e3ca802d0e0e) (w 0x9d426282190e49 0x20ec34181630aae 0x254372866506ce 0xd441ab853700d2)) (q (w 0x5dc32785e705ee 0x1fb42b887070f2a 0x18622f802d10ee 0xa415d80ed1081) (w 0x1c1c030883f07aa 0x3ca040c725005a 0x72420b85450242 0x69432e86a7014e))))) (q (q (q (q (w 0x1a5c0a482bb1082 0xa404087ff023e 0x18441f83d50f2a 0x206392802d0e0e) (w 0x1ebc08881c5052d 0x210445a81ad0552 0x91c0e083110406 0x20743aa82250416)) (q (w 0x9ec02782df0052 0x204030883f07aa 0x1c1c3ca80e301ca 0x9440cb404f805a) (w 0xc440d786a30aaa 0x13c1ea827b044a 0xb43838061107e 0x10a4212881d0f2a))) (q (q (w 0xf5411d80810856 0xb43838061107e 0x20fc1ea820b0f2a 0xa4016870700c2) (w 0x18401d883e810b 0xee014802d0e0e 0x22d407b813513b1 0x2194309860d0bbe)) (q (w 0x2b415487ae815b 0x21401d842b1082 0x9ec1ea8081009e 0xb43838061107e) (w 0x4a014c0290f2a 0x15418581f30be6 0xb60bb820b0c9e 0x25a01dc37f0415)))) (q (q (q (w 0x454109404f843a 0x191c2398669035e 0x1eda02ac1c105fa 0x1863d287a301da) (w 0x860ae815b0041 0x1e4c3c780df0f35 0x21625680748103 0x214a04bc2731051)) (q (w 0x1d7a056c2bf057a 0x1e8c05740b18366 0x2ec44c40bf8f4e 0xa7c1d481fc8177) (w 0x396148804081c7 0x1ebc3d880230f6d 0x13dc26a40238f6a 0x289411240f78386))) (q (q (w 0x42e0ea8400820f 0x20fa088c3e103f9 0x1514402411b8cae 0xaaa08fc52f100e) (w 0x1e8c0dc412783c6 0x504236412d8f4a 0x4cc0674135840a 0x1edc34586b509de)) (q (w 0x1ebc45083bf034a 0x1ed43d8813508da 0xab437b41358f42 0x5762e387b682af) (w 0x202014c029101d 0xc02040c79711fa 0x10a0cbc18f01ca 0x85a042c7b7010a)))))) (q (q (q (q (q (w 0x11ac162821105c6 0x6b64af81ab01ae 0x506236873d0281 0x63c37b801d0f69) (w 0x1404542863a835f 0x26dc18c87f48367 0x11b412688a108d6 0xb543da402b8056)) (q (w 0x6de3d687b10dee 0x2c410b834f14e1 0x191a0e1c46d08d6 0x124c01380eb0876) (w 0x22c11380fe81d7 0x7560868aa281ff 0xb3c37d81a70369 0x22c113820d043e))) (q (q (w 0x71410441a783f2 0x3ac074802683b3 0xacc041813081d7 0xb2c117822b10a6) (w 0x1eb40c7802f04e2 0x2a8c1ee80cb01c2 0x9a0efc1a705be 0x4b603c856b025a)) (q (w 0x1b6c0c9861503be 0x1bfa0f9c3dd01c2 0x20144b18a27003a 0x80e296862c83fb) (w 0x29dc1178a6b0c01 0xbc13882cb0566 0x256c15d8203031e 0x1e40418131056e)))) (q (q (q (w 0x69c16f81f30512 0x1b6c0ea81930c2a 0x2a8c1ee80cb01c2 0x18603087a6834f) (w 0x17c09480370a6d 0x224c07f82df0052 0x69c0ea8aa307ba 0x159412c81cc83e7)) (q (w 0xb7c167808b01fe 0xad449e815c8117 0x8ac3d888530566 0x3fe1658233045e) (w 0x1eb404388830e71 0x3fc138802f031e 0x1ad40c986150f4a 0x3840458029034a))) (q (q (w 0x17c1ee8aa30196 0xa40ea81f30116 0x28c1804087834e 0xcc4013408b9392) (w 0x290a0aec1770cc6 0x1a3c46c877501e2 0x5220d3c2df0756 0x26c20e6c1250ff2)) (q (w 0xf4c33680950eea 0x7e417081cd02d2 0x224c1f88333034e 0x1a3c16389d6834f) (w 0x4a20eac8ab0132 0x166400241f391d6 0x254207816700fa 0x69c0a4814b00ee))))) (q (q (q (q (w 0x17c0f940059126 0x224c0d381d505be 0x287c0314203821a 0x9a025c7a70096) (w 0x1ce406a8961026e 0x5240a580e1012a 0xd2031c89303e6 0x18c3d340358482)) (q (w 0xa40c985cd006a 0x224c0d381d505be 0x4dc03e87a280c7 0x9c0f9814901c2) (w 0xcbc06a862c83e7 0x1ec04a81370602 0x224c0a4814b01c2 0xa40f981c70406))) (q (q (w 0x9c44981d505be 0x12c03181a700f2 0x75416f806300f2 0x180c44981a70052) (w 0x22a031c0870326 0xaec098408b838e 0x384096808d03e7 0x1e9454c87b6825b)) (q (w 0x1b410785d48407 0x260ea800900d6 0xa243d38203025a 0x264347810d029a) (w 0x1b60bb86591156 0x1b5c0b589a91199 0x9c3d1802c825b 0x1e9409684930ad6)))) (q (q (q (w 0x65c44d412d8f52 0x52c15d80e100f6 0x2574216810d0292 0x9c17f89510642) (w 0x5dc32c816b1352 0x65e16f81930c2a 0x2dc40085c91119 0x1b740ae8367082e)) (q (w 0x4c07a40b7900a 0xf1c1e489a90bde 0x191c016846f08e6 0x9c1b182b9016e) (w 0x4b40cb84930ad6 0x64412a81770cc6 0x532009c4cb00da 0x26a40708a1f009a))) (q (q (w 0xb7c0b5880d05a2 0x2042026c7a70482 0x11cc4d48669048a 0x191c4bc854708de) (w 0x124c2b58027102a 0x1e9c3fb86df009a 0x64412a80131012 0x802009c4cb00da)) (q (w 0xdc40cd404d8a8a 0x217c4a88321004e 0x2de0b587a50f6e 0x52433680fb0279) (w 0x72413880e10dfe 0x15144dd80410e3a 0x201c4b1895d014a 0x10207ac241100a))))))) (q (q (q (q (q (q (w 0x2ada020c2410286 0x69435380f5009a 0x1854020818f1072 0xacc55940f58326) (w 0x25cc39182b7025b 0x3d44b181bf03da 0x2dc020818f1072 0x173430a81770cb2)) (q (w 0xb7c0d286b50326 0x1862b58060816f 0x1bfc1e98ac30e89 0x23740e480f591c6) (w 0x2014403815d0a8a 0xb209ec1a50d4e 0x10744168027020a 0xf0402a41058926))) (q (q (w 0x5741878829004e 0x124c09e81050416 0x1040ad818d0ad6 0x64c30a80b700c2) (w 0x4c265806d05be 0x29ca009c08700c6 0x9c1448647022a 0x1fdc020818f031a)) (q (w 0x132c00987a70e8e 0x64412a81930c2a 0x4e031806d05be 0x1ed41c08a570f61) (w 0x58c46640558f5a 0x26bc24a82f700aa 0x182c4da83850f5a 0xb7c01a86d70322)))) (q (q (q (w 0x9a02ac1930b9a 0x1e943d387a9005a 0x1e9c02a84e90926 0x1b416f8029006a) (w 0xd4202ac1930b9a 0x26bc25582f70aae 0x2de4da83850f5a 0x1541b387b100c2)) (q (w 0xa401a87a70dae 0x173403682df0026 0x21c0c8860b0326 0x25dc44f401380c6) (w 0x264347808d029a 0x2222030c07900ab 0xcc404b80df0576 0x1a9c0bb86630792))) (q (q (w 0x21c452f858b034a 0x1a344d4406d80f2 0x1f403680df945e 0x794137406d804e) (w 0x215c082c5b70fe6 0x64c3018811143e 0x202416f81a50d16 0x4f640a880d0e8e)) (q (w 0x4f415c80fb1551 0x20540618701056a 0xb7c036880d017a 0x21c0c9861500c2) (w 0x1f403c84cb00c6 0x28da030c013004e 0x1b64ae80ab10f2 0x2ae3d280bf0f6d))))) (q (q (q (q (w 0xcc406180f511b9 0x22da05fc7fd100a 0x1c3c4718ac307a6 0xcc406180ed11ba) (w 0x18540bb86630792 0x5b40f440f58326 0xd740af80fd0362 0x1bac10583c1078e)) (q (w 0x69435a81fb109a 0x3d4076883881f7 0x144c05f80fb0792 0x198c02a82df00da) (w 0x132c0c9861502ee 0x238c56188b880db 0x8e40f040fb87a6 0x1acc19f826f06de))) (q (q (w 0x100412f82af01fa 0x3ec1bf871f011e 0xb7c05e80c30e02 0x205c406881500aa) (w 0x1b440487470fee 0x1f401380610156 0x198c32c84cb00f2 0x64c2e6861502ee)) (q (w 0x18c04381a50d6a 0x2445540558026 0x1ec169831e8013 0x1b606581f280c3) (w 0x52c0a681439106 0x21c20aec26700f6 0x2b20aec15d031e 0x28bc0cf85c50116)))) (q (q (q (w 0x2b615c8331056a 0x2b43da808b0dd5 0x64c30181770cc6 0xad4559408b85be) (w 0x57415c808b145e 0xb7c01481930c06 0x18c04380270012 0xb7c03e804b00aa)) (q (w 0x64c30180790012 0x1540148013010e 0x1afc03581d48117 0x28c37540ad9156) (w 0x180c07a89c90602 0x2ba051c1c70326 0x28c41c88370792 0x198c01380ab017e))) (q (q (w 0xa40c9861502ee 0xa2051c0ad05be 0x28a025c2df0096 0x180c056804b00fa) (w 0x14c0a540a38326 0x180c14d807b00a7 0x1e405140ab8326 0x21c031801300aa)) (q (w 0x2740f340138116 0x1a3c0468a4280ab 0x1bec039818080c7 0x1ce4d482290596) (w 0x8d4035820f0639 0x532035c8ab021e 0x26403182290a7e 0xa5c0dd810a810f)))))) (q (q (q (q (q (w 0x22e3fe87ad1136 0x8a44e880390585 0x2a8c1be40398132 0x26ac47a408d824a) (w 0x202046c893011a 0xc8413589c100fa 0x12ec014878d011a 0x69c44981d505be)) (q (w 0x17d447a40818b16 0x82c20b84f114a6 0x224c3c680810e22 0xc8404640818f2e) (w 0x12ec0e089db09ae 0x13bc44981d505be 0xa43cb80810f3a 0x23ac47a4081834e))) (q (q (w 0x58c31a8005024a 0x16c02f40059126 0x174427a863d0652 0x8f412b80f709b2) (w 0x276c399878f1382 0x23d202dc7930382 0x105c38a86970242 0x1e243cd8331097e)) (q (w 0x143ce805b00fa 0x12ec1f887930312 0x224c0ea82df0156 0x69c0bb86630f06) (w 0x5240708136800b 0x294c47a812500b7 0x142b5802711fa 0x224c0d380290102)))) (q (q (q (w 0x2a8a002c0130f1a 0x2061be83dd0276 0x1e3c01387110059 0x1582016c4930f1a) (w 0x23615b82b312e6 0x7b402687150f36 0x26a432c85cd0f3a 0x5ac0bb81930d6a)) (q (w 0x1363c58783034a 0x1e742e489290d59 0x198c19880ed082e 0x1f40bb879b11fa) (w 0x1e34043804d0f12 0x1582026c0810f16 0x27615c82b5145e 0x94c38a808d11f9))) (q (q (w 0x1ad404e879d01da 0x64c0d286590b9a 0xa4040878d02ee 0x143c1878b009a) (w 0xb43c5404d8026 0x1e40098005009a 0x63c0204005809a 0x1ca009c62d0e72)) (q (w 0x258c020402d8572 0x1360c986150f4a 0xb644e868d0059 0x1ce1208647023d) (w 0x2aa040c6c501bd 0x234c391408d831e 0x257c002409d828a 0x1e447d80aa8147))))) (q (q (q (q (w 0x266a057c8a705be 0x640078015059a 0x1bfc13d81f4817f 0xa7c1bf40df900a) (w 0x5dc33180a7082e 0x3b624a8224814f 0x10da07aca250345 0x3de16e801505b2)) (q (w 0x11ac53884171265 0x196437786ff0226 0x9ec076410f82ee 0xefc087801f003a) (w 0x64c30a81770c9e 0x26410a82de803f 0xbdc46b809b00f6 0x1c3405980e70776))) (q (q (w 0x193c3538097003e 0x9c0bb81a5036e 0x2644455401f877e 0x153404d40ed80c6) (w 0x226c073821500f6 0x7c3d688190e0a 0x21b406380ed05be 0x9c0d380f708da)) (q (w 0x4a087c0a3003f 0x31c1e980150032 0xd455d8040823f 0x4860c985cd0c2a) (w 0x47c0908a25036d 0x2b416f81930c2a 0x1e8405787d0823f 0x2bc06382aa815f)))) (q (q (q (w 0xe1208fc8a1023e 0x1ec43d687b5095a 0x4860c8860b0242 0x47a09bc74f036d) (w 0x562087c0a3021e 0x30401340f781ee 0x1f343df87d10482 0x1f445081590f42)) (q (w 0x43c07b819104aa 0xa543da410f8146 0x63c02087b10f6e 0x14fc159817e8277) (w 0x51603180ed0cda 0x10409b81e30275 0x1340c98615031e 0x20dc4e988388277))) (q (q (w 0x9c026813b0f5a 0x5140c8825505be 0x11ac04482168277 0x216c256810482bb) (w 0x1ea439b87b10f6a 0x69434581930c06 0x3bc2bd4105831e 0x36446b83db01ba)) (q (w 0x78c2358263125e 0x1c2206cc15d07a6 0x1fca06ec0c3095a 0x86c07381eb01ca) (w 0x2114375870d095e 0x126417d848501ba 0x180c0c78105135e 0x64430581930c2a)))))))) (q (q (q (q (q (q (w 0x7fc04f801081bb 0x39c1e8801d01f2 0x206441b827b02a2 0x1b8c51181370e0a) (w 0x364300846f01ba 0x185409d802702ba 0x5dc0c985df0c06 0x132c0a282df10c2)) (q (w 0x27e08781a70146 0x396256827b020d 0x1ed442681ed1009 0x24d40bd883881f3) (w 0x139a082c7ad106e 0xb6417282cd13ee 0xb7400780150032 0x27e087809f020f))) (q (q (w 0x1c1a088c11108d5 0x2ac41f883b01ca 0x14c41840e5831e 0x84418f80e500f6) (w 0xb7c088813707de 0x180c004894308da 0x220c04d40538326 0x94030809b8296)) (q (w 0xb7c0c9860303c6 0x9416d4061815a 0x1cc402a889482bf 0x288c37184ef038e) (w 0x1d4441b88311072 0xce452480e51066 0x57c471813712f6 0x2b416f812100c2)))) (q (q (q (w 0x64c301819900a6 0x276c0d286b50d16 0x274c3ff40538382 0x1563d7883f1082) (w 0x1f44277813301e9 0x1f543ee87cd0fc2 0x69434586b500a6 0x18608780a3013e)) (q (w 0x216c13b807b0135 0x5740d5818f0082 0x1c8a04dc1930c2a 0x26c3d6883903da) (w 0x69432c85cd0d6a 0xb7c02681770326 0x6ac0a0807d01da 0xd4c4ff409b820e))) (q (q (w 0x1ebc4da82f700f6 0x90c13387b10f6e 0x1854301807d0082 0xb7c0e089db0326) (w 0x94c391409f815a 0x258c3d688311072 0x9416f809f031e 0x5dc32c81ab015a)) (q (w 0x69435a81930b9a 0xb7a012c24d0136 0x1f44046809f914e 0x26c01287a10f9a) (w 0x186051810f00c2 0x39641f80c30e0d 0x257c03083030145 0x36c0d6845481eb))))) (q (q (q (q (w 0x11b4339846b0b2e 0x36c096845481b7 0x19cc23585970462 0x36e0d380d713de) (w 0x3d607a80610146 0x392083c02b0385 0x18540c781af0156 0x3d408340e58326)) (q (w 0x1f4207ac0610146 0x65416f808d09d6 0xb643d087cd059a 0xb7400780150032) (w 0x41a007c06101ea 0x55c3da40158306 0x16407580508033 0x8400c824101be))) (q (q (w 0x180c30a85cd04aa 0x5dc0c981910c9e 0xefc035807b05be 0x31c23682bb06d6) (w 0x9c03c81a70996 0x1bdc0f1829480c3 0x1ed43d285450682 0x201a075c7b10f6e)) (q (w 0x24407c82810272 0x24623581e3082e 0x37c07ac1150511 0x63423986690122) (w 0x3ac020807302b6 0x18542e686b504aa 0x64c0d281910cb2 0x1ac16f802702ee)))) (q (q (q (w 0x132c24981a700c2 0x1d3c00c406180f2 0x7e40ee40df804e 0x26604c82de81d7) (w 0xb7a07cc9d705bd 0x1a5416f410f91b2 0x4e60c582de825b 0x152a0abc53f05bd)) (q (w 0x7e4186416383f2 0x5ee0da82de82db 0xb7a0bfc8ab05bd 0x12416f406f80de) (w 0x13e02782de8093 0x218201cc03905bd 0x7e4025418183f2 0x4f60fc813c8097))) (q (q (w 0xb7a004c00905bd 0x18c16f418983aa 0x2b605682de80c7 0xb7a043c08705bd) (w 0x3b416f406b80d6 0x5160a282de81db 0xb7a0afc1f902bd 0x284003418b918e)) (q (w 0xacc07641958152 0x55c01b81391362 0x4e604c8063029a 0x18541b381df0dad) (w 0x55e3d381a70326 0x65e56188e30e71 0x10020abc1570f61 0x7f415d83210cf6)))))) (q (q (q (q (w 0x20c1aa810d01de 0xf4c0448aa307ba 0xad436181f08347 0x5340778aaa8357) (w 0x84413b807b0a9a 0xf4c0d182bb0356 0x70449081930c2a 0x20c03641a38086)) (q (w 0x1b60d38aa307ba 0x1b409e81a3132d 0x63c02081a70996 0x4e40c9861502ae) (w 0x320d1c0a30086 0x266416582b3045e 0xbc2bd813104e2 0xf7404180e10196))) (q (q (w 0x15ea006c1a71546 0x1c8a041cac311c6 0x32e37182bb02aa 0x28c0d1880d00da) (w 0x1040c7810480db 0x1b0c4a382c8820b 0x100410883210df6 0x52403d810d04ee)) (q (w 0x15ec1bf80ef029a 0x20e4af83d30106 0x20c300846f01b9 0x63c006813d12ba) (w 0x60442f895f0996 0x1b408281c11242 0x64c30a819104aa 0x10c09c81a702ae)))) (w 0xd8146 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107331696),(1,15100780598),(2,123158322954272),(3,1360113478899384334),(4,15704997934),(6,614090803705731159816017862711),(7,126456319893536),(8,1360113478899417102),(9,6288116485770526789270304882876463),(10,1121528813803282626),(11,98967590600851),(12,614074480144488857355791319095),(13,657604719695413264),(14,11437526309087280939033),(15,626472622134714153859743694903),(16,166029410197518),(17,76171477301774763856650298),(18,623997044287575776218242826295),(19,86),(20,15705309290),(21,1085496168158027970),(22,1139543212648358074),(23,1396146674501730326),(25,119307481538614),(26,11585073251074577981487),(28,16175128622),(29,76170591758937147069628448),(30,1032479775976032704315389599826),(31,128108541304966),(32,1396179110363324454),(33,704545),(35,442401),(36,126456387690542),(37,6125867125762689632935624074256431),(38,69521278245990073559867439),(39,129208052719662),(40,12618090910408166268950),(41,5111781310923889784506926216200247),(42,61481906586361469032362132299064205367),(43,15100436534),(44,172627285393419),(45,8080367511959618904096),(46,614090803521236657892699594799),(47,58827831894042),(48,614090803705735663965938597943),(49,129208052400174),(50,522480784801194034),(53,15772475438),(54,626472622134714153859676586039),(55,442414),(56,1099002567986659442),(57,7505115550092362003010017387044919),(58,2535600816101957628797534073012257),(59,1728663),(60,1892466),(62,2039922),(63,7158178972145177116786),(64,139104396075194),(66,41874454695026774669101076624894607393),(67,132506923614254),(69,517286693199902678962199380812900195942492),(70,481941788937347119),(71,8265123215508995792923),(72,284381367033567794547415419706246119018983727880134715),(73,98968060182643),(75,206724829847640),(76,1171502),(77,623997044287598296967239122999),(78,6369293179204773298060131312295983),(79,1597486),(81,15033909280),(82,563016481593106461),(83,76170997614328366443986976),(85,58827831894054),(86,128658297012270),(87,1053949527671586871),(88,128657693294790),(89,9150566931048664883227),(91,59488064575352935115732955625863700527),(92,139104664330354),(93,363988829625352855464335212584),(94,1035951066040360999),(95,1925315),(96,111829881547431942942285874),(97,93696215596118192817561625),(98,116561924391106),(99,139103321997465),(100,139),(101,9335088408383011430433),(103,563016481593032760),(104,1261703),(105,9003029042994028437618),(106,14698094739),(107,132506252230832),(108,623994324020014202567114899609),(109,623994626251469106222797897783),(110,2765619106597675555295592615571689830317744175),(111,9150422813661230219319),(113,8671010169867168465090),(114,614088988508869471350687195183),(117,1053936882281431087),(118,8671005662417035427886),(122,122407982396978162510872582),(123,1139547610694820026),(124,8633913987296629211182),(125,123155839656032),(126,208915598770268),(127,940902136565804965630281736250),(128,129205166760051),(129,4243233054552609906714),(131,1085496168493621442),(132,1017911380173275219),(133,940939010611021069652740235290),(135,13557612590),(136,1013430327245815961),(138,14942272559708702466054),(139,8264979098125117898785),(141,9150638986442740015159),(143,626472622134709650260116324407),(144,614090803668837650773112709167),(147,9150639026582431744157),(148,986390583378493498),(150,1622062),(151,311),(153,114861530230044503286054969),(154,74962256266692714581352506),(155,74962256289192568494178359),(157,343045836792535509779543297352364666544183),(160,1058472371370549442),(161,1139530564975681687),(162,1058472370900516910),(163,1035951069798907993),(168,544983387359035417),(172,139104932864194),(174,1843345),(175,5111781310923557689048960888668207),(176,203417369329699),(177,8633918497493259206703),(178,873792345753075846),(179,873796744135131270),(180,124804368777350),(181,15436898419),(182,579414578187585191953046585391),(183,66528238829624),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(187,428),(188,846818694760563553773871104055),(189,810742502202130478),(191,1261614),(192,12483649583),(193,1121528814138826946),(196,128655343829038),(197,16711491630),(200,420),(201,432),(202,1360112928539549713),(203,837755852622446650),(204,424),(205,563003285842837578),(206,1008892088639684641),(207,67707889489577873350295645),(208,1823976541990764550),(210,413),(211,15772377274),(212,120409074057386),(217,9335169526511544615137),(220,517963990832963606),(224,416),(225,128658297331930),(229,6862891436133170233377),(230,15772377235),(231,309521583996843522005055995938),(232,16711549097),(233,517964540790104090),(235,517946396499173398),(236,4243016879570935824395),(237,132506923409594),(239,767593857235322290790944161847),(241,123708078530713),(256,68727262158939),(259,14832836750),(261,53332488683552),(267,15101304974),(272,842266599142604915),(273,127006143307822),(274,66527433523256),(285,544999332492271641),(291,563003285641101341),(292,1747451637511389201),(293,12483715218),(294,136904298946754),(295,3959832602),(298,3449203),(302,1135041808755523740),(303,50583642456090),(305,1135030815786868892),(310,3689614557359649382426),(315,463901001410535438),(322,3959767066),(323,8264825971336050040848),(324,63225878470682),(325,68727060914268),(326,71284395073505132211378290059744043040),(329,172627285393450),(332,5030631862444568721908888289083448),(341,1117021365549613208),(342,4464630028179209642009),(344,8486186900221437157409),(371,1058470171944525939),(385,139104395993282),(394,10537255051),(402,3911160149773684113435),(405,1486246156249423899),(433,203424281813093),(437,981886983818379406),(447,1135030266030686301),(464,16645005533),(471,3187019),(476,1540279456911474710),(477,1540279456911376406),(489,1253511),(494,1228945),(509,549957784193497929607120731413282958934050),(510,1558296054712647754),(520,76170591763467142023053466),(540,16175136817),(543,139102919409821),(553,15772377286),(569,194620672491619),(574,2040035),(604,47153715432770366409023521),(662,1237127),(667,1622161),(719,7526974223339490459784),(729,14698029195),(742,3547451),(757,12987070831177165439005),(765,810742502202245148),(768,1135039063265132714),(769,3547439),(773,3449191),(778,3547447),(790,1035908187906162790),(793,1080966725309087856),(794,16644882547),(802,102814740168732),(803,111829881506892948957519927),(807,3514711),(812,3514715),(822,1228935),(825,1843413),(828,108203104088588605979025455),(836,15705358563),(843,14698127495),(855,777501306706093033125370069039),(868,11342651537),(893,1482928),(924,837749804301860922),(945,1135006073687965820),(954,109411608748178),(959,136354475475033),(977,1117015865373171770),(1018,1135039612953886941),(1065,837768498281513018),(1071,1925259),(1080,1080990364070625377),(1082,3481959),(1087,12765664863547799822362),(1089,1269899),(1094,981883686357368922),(1096,1035907082286850064),(1097,1794187),(1104,16980386011),(1108,16711950489),(1115,1134987379708313724),(1116,1008886590141939808),(1117,837755852756664378),(1122,702645114417979425),(1125,1134990677303369817),(1127,3481903),(1128,1008886590477484128),(1137,1286283),(1141,135),(1144,3449175),(1146,80273610948662),(1148,1008891537675518010),(1159,10336018579),(1160,12550611091),(1161,8265123232005697019962),(1162,102814740168794),(1168,3416411),(1169,8634112174266663387270),(1199,195),(1206,10268844167),(1215,14698127502),(1219,91282533492991351870316558),(1226,1878064270491967514),(1243,136354542977176),(1247,9298276029566891032728),(1250,8043618171438351753274),(1267,136351858360472),(1274,14020088508102268903453),(1290,10201784459),(1293,13355827335),(1300,1163399),(1303,1974441),(1323,9150670556728431165638),(1330,16175136913),(1339,16174743697),(1340,16175128745),(1360,1053941280395296874),(1361,1261713),(1365,47153494062834282639663137),(1371,1117019159478525991),(1377,10537345171),(1388,1711491561848447083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4cc01b81190531 0x22c29b8aa307ba 0x1d420e88710a2a 0x20cc3fe88390792) (w 0x343a8880d106e 0x1ad42e6892100da 0x6940c981c10d16 0x28c0d3885f0086)) (q (w 0x1ed404287b0801b 0x5ea01bc7370f4e 0x204006406d8566 0x7dc09f82c080eb) (w 0x8cc37d80b50a46 0x42a040c0891546 0x6c56186cf0226 0x65436b86ed0dba))) (q (q (w 0x1b3200dc3d308c6 0x10c0ca86eb0186 0x60442f801b031e 0x69435a818f0102) (w 0x24840c986150c06 0x340d380870382 0x42a00dc0a300ea 0x1c0407d837f011e)) (q (w 0x20543fb88170186 0x1854490801b0f4e 0x6940c981c10d6a 0x69c04381810086) (w 0x6e03a80a3001a 0xf4c3918ac30c59 0x203437182b102aa 0x28c42f80810036)))) (q (q (q (w 0x2652006c075001a 0x70455181df021a 0x69c03e81930c2a 0x1b4076401b801a) (w 0x69c04c804f0316 0x2b0c009404f801a 0x13c08b81cb07a6 0x185400d807d10be)) (q (w 0x4e051800d0326 0x63423980f50cd1 0x6e0208647031e 0x58400d80130f4d) (w 0x13430a825506e2 0x28c02181930322 0x1f402781a70996 0x4e056800d801a))) (q (q (w 0x167c06280450ee9 0x2e41aa832d0a6e 0x25fc2d980af00e2 0x1dc55181250112) (w 0x494125863507ba 0x6e00686891546 0x2adc05e83c902dd 0x150c12e8271005e)) (q (w 0x10c00981930c2a 0x2dc09040458146 0x92c02280710206 0x43409280e100ee) (w 0x22455183dd12fe 0x6c0c8860b0d12 0x6e00680290026 0x4c051808d006d))))) (q (q (q (q (w 0x1ce201bc00d0052 0x39404680d507a6 0xf4c31640459126 0x224c02282b101aa) (w 0x64c301804b0086 0xa400980a30036 0x50c1ee401b801a 0xaec0e540459546)) (q (w 0x12c065808d009b 0x6c0c98603008a 0x28c00680290026 0xdc02f87ac808b) (w 0x11400680290026 0x295c296803e806f 0xf74086803714ca 0x6e00d800d1546))) (q (q (w 0x63c04681950dad 0x261a01bc1930c06 0x1eb437180a90142 0x64c301801b006e) (w 0x3401480130146 0xf4c0a986f68037 0xde3d381290e2e 0x25fc01b803500f9)) (q (w 0x64c2e680891546 0x3401480130036 0x9c407f40378146 0x63c046802f0f4a) (w 0x64c30a81a50d6a 0xdc00680290026 0x1eb404e87fc805f 0xbc07083dc807f)))) (q (q (q (w 0x64c2e68037007e 0x3401480130036 0x72c1e981968037 0x238c316402f822e) (w 0x5541e987231586 0x2ac04688910562 0x180c00d804b005e 0xa400980a30326)) (q (w 0x24035800d801a 0x4e4b687388013 0xad442986c90099 0x6e05187a701be) (w 0xdd404783c90771 0x6f407083fb0342 0x2cc14980590292 0x61c15d8289021a))) (q (q (w 0x904020815b031a 0x2424982b90036 0x64c2e686150996 0x64412a836311e2) (w 0x10c0d3800d00f2 0x984032401b8146 0x1e942a280cf00a2 0x23c43d187b50f6e)) (q (w 0x4340ec402f8322 0x38407481490342 0xacc118888c806f 0xadc0eb82710596) (w 0x1c7201fc0790c02 0x1fdc403803f014a 0xdc1448115100a 0x63423784730cd2)))))) (q (q (q (q (q (w 0xbc020807302b6 0x64430a82550036 0x60424980430326 0x69c26580a30012) (w 0x342b5800d00f2 0x1a5c03487388037 0x4a017c43f12fe 0x35401781cb0b66)) (q (w 0x244c33688ba8027 0x3840a4810d03a6 0xbe02187a50372 0x29dc42982b30395) (w 0xb2c0f7802314f2 0x4c3db80cf04e2 0x1e9c3da80df005e 0x64c2e680350f46))) (q (q (w 0x2400d8029001a 0x2600680790146 0x26004856b0019 0x243c380470009) (w 0x38a004c8a1000b 0x360028333017e 0x44408d80cf107d 0x1f44236824d077e)) (q (w 0x44406f40139082 0xd43d0846d049a 0x6240c985cd0026 0x224c004800d00f2) (w 0x182004c00f000a 0x1407b802d017e 0x3c2b58060801b 0x33a00dc95f000a)))) (q (q (q (w 0x1e943da805104ca 0x8e0bb864f0f6e 0xdc0d083750771 0x1cc0e284730cd2) (w 0x1c008818d0046 0x81c010c07b0042 0x11ac01383bf0422 0x15ac23680d70072)) (q (w 0x954006801b12be 0x64c0c8864f0c06 0x14265807902ee 0x36004800f0926) (w 0x2406381590555 0x1f4200dc005001a 0x6c04f87a1006a 0x3403c81930b9a))) (q (q (w 0x271401e401b801e 0x1ed41b881e30a8a 0x7042b5802701be 0x6c3db8005001e) (w 0x243d2800d0f5e 0x78c4e2828a8047 0x8c03c402d800a 0x3e40bf4023801e)) (q (w 0x61402a80350132 0x9542b58041004e 0x64c0c886150b9a 0x6c007800d0012) (w 0x26007802300f2 0x2640c4831506d5 0xeec1328006801b 0x12ac17b807b044a))))) (q (q (q (q (w 0x85c35783bf0422 0x1e23587f50162 0x7a004c95f0011 0x3dc05f830300c2) (w 0x73c07e400f800a 0x8941c7826d07f2 0x8ec00e83b90472 0x1c14073815104f6)) (q (w 0x20dc41c87fd1066 0x11bc04b80dd0ea2 0x4dc2368601077e 0x132c06d813b01b2) (w 0x69435a86a702ba 0x64c30a81770c9e 0x5140c08043001e 0x6e0048005034e))) (q (q (w 0x1400d80150135 0x8440104015801e 0x35c2358217077e 0x132c030803908da) (w 0x64c30181770c9e 0x69c007819104aa 0x1e424980090086 0x542b58005002a)) (q (w 0xab4383400f92be 0x1e400c8035107e 0x11b4006811f077e 0x22840ac80c70606) (w 0x1400781930b9a 0x14a00ac0090086 0x660028107004a 0x6e002813500f1)))) (q (q (q (w 0x6c01680df00f1 0x643db87af0f62 0x4a00dc00f002a 0x224c03c8189006a) (w 0x6400281930b9a 0x32009c00f002a 0x1ad402a80350122 0x17340bb8659034a)) (q (w 0x3c0c882550326 0x540048043000a 0x6403c801b0026 0x1a006c00f002a) (w 0xe423680d7024e 0x5dc327800d0056 0x140c985cd0c06 0x3c00a80190086))) (q (q (w 0x5400c856b0012 0x1e43e64007801e 0x1f44087808d006a 0x1c16b82d90f42) (w 0x1e00781930b9a 0x2ea004c03308d9 0x9f447a824f037a 0x89404a828504fe)) (q (w 0x1bd41b5811310be 0x11b4063878b077e 0x1c543c3878f034e 0x1e4c25680570006) (w 0x143c1879b0f2e 0x57a006c00700de 0x1e1c0d3814501b2 0x3400280070006))))))) (q (q (q (q (q (q (w 0x1c02b8004801b 0x98c33980c4801f 0xc3c381a703b6 0x340d98005000e) (w 0x4e056800d800a 0x22843c5811300bd 0x4c3ca80030e2a 0x1c0028783001a)) (q (w 0x4c56c879c8027 0x1ad43ca80050f2e 0x41c003800d034a 0x1c0028787001a) (w 0x34007807c801b 0xc0048078801b 0xe003800d000a 0x1604c8a2900c5))) (q (q (w 0xa003c28f0005 0xa9c00140098552 0x3e1518002801b 0xa009c07f0005) (w 0x47400140158256 0x6e09180028033 0xa00ec2a10005 0xa74001401f854a)) (q (w 0x8e48880028043 0xa012c9150005 0x1c47c402b8442 0xb63228002800f) (w 0xa017c6330005 0x5b4001403382c6 0xde0808002806b 0xa01cc0490005)))) (q (q (q (w 0x88c001403d8352 0x4b450d89228007 0x1600280990072 0x16002801502fd) (w 0x1201cc1d30049 0xe002800300f2 0x1d8c44689f50bf5 0x233c00840059542)) (q (w 0x10e413b40118332 0x66443a86790956 0x1060b2802a807f 0xac049817d01d5) (w 0xdc02040458066 0x224c0b38032806f 0x33401940418006 0x2e00580448093))) (q (q (w 0xaa025c32507f9 0x279c165402b80ce 0x12940b5404d8466 0xccc20882e708a6) (w 0xa343c6404f8012 0x1461bf8177014e 0x21fc1d7832b0335 0xd7437f824906e2)) (q (w 0x196446583cb0782 0x64412a836302ee 0xf3c1e2804a80a7 0x1fdc380837110fe) (w 0x954143836300a6 0x5dc0c880510cb2 0x243c1bf84cb004e 0x2a8c0048037009e))))) (q (q (q (q (w 0xa025c0d1001a 0x13e064804b008a 0x1bd41b3803f0001 0x82c1e58287028e) (w 0x522000c0270052 0x1dfa01fc04b0082 0x14610580418ad6 0x1443c6804102f1)) (q (w 0x193c004800d06fe 0xfc027890f02ee 0x203406087f68083 0x59c0a7807b0002) (w 0x34019837f046e 0x243c0648aa30012 0x64412a803f009e 0x9c02580030052))) (q (q (w 0x12c064800b0082 0xe401340018006 0x5400c837f021a 0x17aa005c0090002) (w 0x201c38e86ff0796 0x6940e9865d0fee 0x641bf800b07a6 0x9c000810d002a)) (q (w 0xac02240018012 0xa6006819c8017 0x3bc0068aab11a1 0xc40648aa30052) (w 0xa600081490296 0x74c38e81550db9 0x12e4003402b8086 0x1e00d80191106)))) (q (q (q (w 0xac0a9896d0dfd 0x74c01287f70e3a 0x43400a801906fe 0x402180090052) (w 0x74410880108003 0x73413189b70006 0x2400e80170376 0xdc00680cd001e)) (q (w 0x52c018807b003e 0x122008c0010292 0xc00880f3142a 0x460a4814b0062) (w 0x4401180370015 0xc0a4814b0062 0x4623e86008017 0x5cc0b88005005d))) (q (q (w 0x1ad400d80191106 0x23ac0058015034a 0x2c010800f0022 0x15ac0c181c2800b) (w 0x2c00a8001000a 0x2413189b70012 0x2c00c80150002 0x10840e98026800b)) (q (w 0xf4c012802d116e 0x220c00d8005018e 0x6000800b021a 0x403c400580fa) (w 0x3e09780c28017 0x26fc00080790281 0x203400788148023 0x16c013400f8e02)))))) (q (q (q (q (w 0x2c007803b002a 0x1400480270efe 0xd200bc00d0006 0x5240a58a150062) (w 0x26fa00cc0010006 0x4200cc019002a 0x640028009001a 0x460028009001a)) (q (w 0xf2c1234017802e 0x1e3400480270f3a 0x3400b87150dea 0x14b400340178022) (w 0x17446283dd1546 0x5c00680430006 0x132003c0050016 0x1e0038005145e))) (q (q (w 0x1400388c5001d 0x3402380430006 0xe008800b002e 0x40b280130079) (w 0x540a480f10046 0x42410040058006 0x22340cf810d04be 0x22dc45c8005003a)) (q (w 0x5940b8816902ea 0x8c064801302e6 0x4004800d07a6 0xe8406940058006) (w 0x4c0b28169003a 0x22a423583d30192 0x400180050046 0x2001c2d70003)))) (w 0x1835105b2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h91 h94 h95 h96 h103 h107 h111 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4129,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1154 u55 55),(R Z2300 u61 61),Z3540⟩,⟨(R u79 Z328 79),(R Z1420 u32 32),Z2541,Z3806⟩,⟨Z601,(R u103 Z1778 103),Z2781,Z3931⟩,⟨(R u82 Z914 82),Z2109,(R u123 Z3105 123),Z4033⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1212,Z2339,Z3595⟩,⟨(R u40 Z362 40),(R (R Z1499 u95 95) u125 125),(R u123 Z2629 123),Z3847⟩,⟨Z651,Z1852,(R (R Z2907 u119 119) u128 128),Z3954⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),(R u63 Z3236 63),Z4052⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4161,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1248,Z2367,Z3690⟩,⟨(R u1 Z417 1),(R u94 Z1551 94),Z2680,Z3881⟩,⟨(R u94 Z716 94),(R u40 (R u34 Z1916 34) 40),(R Z2963 u125 125),(R Z3996 u107 107)⟩,⟨Z1027,Z2224,Z3327,Z4085⟩⟩,⟨⟨(R u65 Z225 65),Z1344,(R u40 Z2446 40),Z3760⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),Z2745,Z3911⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2028 40),Z3004,Z4014⟩,⟨Z1076,Z2267,Z3439,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1177 u95 95) u119 119),Z2311,Z3560⟩,⟨(R u103 (R u79 Z335 79) 103),(R u96 Z1438 96),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R Z616 u80 80),Z1799,Z2793,Z3936⟩,⟨Z924,Z2117,(R Z3123 u128 128),(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨⟨Z113,Z4149,Z113,Z113⟩,(R u96 Z1217 96),Z2344,Z3632⟩,⟨(R u40 Z373 40),(R u96 (R u94 Z1530 94) 96),(R Z2643 u119 119),Z3859⟩,⟨(R u79 Z659 79),(R Z1874 u39 39),Z2912,Z3958⟩,⟨(R u82 Z999 82),Z2172,(R u63 Z3266 63),Z4057⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4165,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1280,Z2371,Z3718⟩,⟨(R u65 Z437 65),(R u96 (R u94 Z1643 94) 96),Z2697,Z3885⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1938 98),Z2969,Z4000⟩,⟨Z1039,Z2229,Z3335,Z4090⟩⟩,⟨⟨(R u65 Z233 65),(R Z1363 u59 59),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3773⟩,⟨Z528,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R Z2032 u39 39) 40),(R u127 (R u123 Z3045 123) 127),Z4020⟩,⟨(R u82 Z1103 82),(R Z2271 u107 107),Z3473,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4137,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,(R (R Z2326 u111 111) u125 125),Z3577⟩,⟨(R u103 Z342 103),Z1464,(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨Z626,(R u40 (R u34 Z1811 34) 40),Z2805,Z3942⟩,⟨Z937,(R u34 Z2128 34),(R (R Z3199 u30 30) u61 61),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1226 96),Z2356,Z3641⟩,⟨(R (R Z401 u80 80) u104 104),(R u94 Z1536 94),Z2655,Z3866⟩,⟨Z669,Z1886,(R (R Z2935 u59 59) u61 61),Z3982⟩,⟨(R u82 Z1009 82),Z2183,(R u63 Z3272 63),Z4061⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1297 18),Z2378,Z3724⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),Z2710,Z3899⟩,⟨Z788,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z2978,Z4005⟩,⟨Z1058,Z2233,Z3349,Z4094⟩⟩,⟨⟨Z249,Z1394,Z2499,Z3787⟩,⟨(R u79 Z543 79),(R u98 Z1740 98),Z2756,Z3921⟩,⟨(R u82 Z901 82),Z2076,Z3071,Z4025⟩,⟨(R u82 Z1114 82),Z2276,Z3493,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1189,Z2330,Z3589⟩,⟨(R u103 (R u79 Z346 79) 103),(R Z1473 u61 61),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u79 Z645 79),(R u98 Z1839 98),Z2877,Z3948⟩,⟨(R Z967 u91 91),(R u98 Z2152 98),(R u94 Z3222 94),(R Z4047 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1236,Z2361,Z3651⟩,⟨(R (R Z405 u80 80) u104 104),(R u96 (R u94 Z1541 94) 96),Z2670,Z3875⟩,⟨(R Z695 u30 30),Z1903,Z2946,Z3986⟩,⟨Z1021,(R Z2193 u59 59),Z3320,(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),(R u94 (R u82 Z1325 82) 94),(R u63 Z2385 63),Z3739⟩,⟨Z471,(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3905⟩,⟨(R (R Z802 u15 15) u32 32),(R (R (R u103 Z2010 103) u111 111) u119 119),Z2992,Z4009⟩,⟨Z1069,Z2261,Z3427,Z4098⟩⟩,⟨⟨(R Z298 u66 66),Z1403,Z2525,Z3794⟩,⟨Z590,Z1754,Z2767,Z3926⟩,⟨(R u82 Z907 82),Z2089,(R Z3093 u59 59),Z4029⟩,⟨Z1129,Z2283,Z3531,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4130,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1155 u55 55),(R Z2302 u61 61),Z3543⟩,⟨(R u103 Z330 103),(R u96 Z1432 96),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R Z612 u80 80),(R u103 Z1779 103),Z2782,Z3933⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2112 u107 107),(R u123 Z3106 123),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1213 96),Z2341,Z3596⟩,⟨(R u40 Z363 40),(R u96 (R u94 Z1527 94) 96),Z2630,Z3848⟩,⟨(R u79 Z656 79),Z1860,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3955⟩,⟨(R u18 Z985 18),(R u98 Z2161 98),(R u63 Z3246 63),(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z175,Z4162,Z175,Z175⟩,Z1251,Z2368,Z3703⟩,⟨(R u1 Z421 1),(R u63 Z1566 63),Z2690,Z3882⟩,⟨(R u94 Z717 94),(R u40 (R u34 Z1917 34) 40),Z2965,Z3997⟩,⟨Z1032,Z2226,Z3328,Z4086⟩⟩,⟨⟨(R u65 Z227 65),Z1347,(R u40 Z2450 40),Z3762⟩,⟨Z515,(R u98 Z1730 98),(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z2029 40),Z3015,Z4016⟩,⟨(R u18 Z1077 18),Z2268,Z3451,(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1179 u95 95) u119 119),Z2320,Z3572⟩,⟨(R u103 Z336 103),(R u96 Z1439 96),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R Z617 u80 80),(R u40 (R u34 Z1800 34) 40),Z2794,Z3937⟩,⟨Z926,(R u34 Z2119 34),Z3177,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1222 96),Z2345,Z3633⟩,⟨Z374,(R u94 Z1532 94),Z2647,Z3860⟩,⟨(R u79 Z660 79),(R Z1875 u39 39),Z2922,Z3959⟩,⟨(R u82 Z1000 82),Z2177,(R u63 Z3267 63),Z4058⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4166,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1282 u91 91),Z2374,Z3719⟩,⟨(R u65 Z443 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2700,Z3886⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1948 98),Z2971,Z4002⟩,⟨Z1046,Z2230,Z3337,Z4091⟩⟩,⟨⟨(R u65 Z237 65),(R Z1364 u59 59),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3774⟩,⟨Z532,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3916⟩,⟨(R u18 Z890 18),(R u40 (R Z2034 u39 39) 40),(R u127 (R u123 Z3049 123) 127),Z4021⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2272 u107 107),Z3488,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1185,(R Z2327 u125 125),Z3578⟩,⟨(R u79 Z343 79),(R (R Z1469 u30 30) u61 61),Z2594,Z3830⟩,⟨Z628,(R u98 Z1827 98),Z2859,Z3943⟩,⟨Z950,(R u34 Z2134 34),(R (R Z3200 u30 30) u61 61),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1228 96),Z2357,Z3642⟩,⟨(R Z402 u104 104),(R u96 (R u94 Z1538 94) 96),Z2656,Z3868⟩,⟨Z671,(R u103 Z1892 103),(R (R Z2938 u59 59) u61 61),(R Z3983 u91 91)⟩,⟨(R u82 Z1010 82),Z2185,Z3317,Z4062⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2379,Z3733⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨Z790,(R (R (R u103 Z2006 103) u104 104) u111 111),Z2989,Z4006⟩,⟨Z1063,Z2236,Z3359,Z4095⟩⟩,⟨⟨Z261,Z1397,Z2511,Z3789⟩,⟨(R (R Z562 u91 91) u107 107),(R u98 Z1742 98),Z2757,Z3922⟩,⟨(R u82 Z902 82),Z2077,Z3086,Z4026⟩,⟨(R u82 Z1115 82),Z2277,Z3495,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4142,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1192,Z2331,Z3591⟩,⟨Z353,(R u94 Z1479 94),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u79 Z646 79),(R u98 Z1840 98),(R Z2881 u55 55),(R Z3950 u107 107)⟩,⟨(R Z969 u91 91),(R u98 Z2154 98),(R u94 Z3223 94),(R Z4048 u91 91)⟩⟩,⟨⟨⟨Z146,Z4158,Z146,Z146⟩,Z1239,Z2362,Z3661⟩,⟨Z406,(R u96 (R u94 Z1542 94) 96),Z2673,Z3876⟩,⟨(R Z697 u30 30),Z1905,(R u123 Z2952 123),Z3991⟩,⟨Z1023,(R Z2195 u59 59),Z3323,(R Z4082 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),(R u94 (R u82 Z1331 82) 94),(R u63 Z2388 63),Z3756⟩,⟨Z472,(R u98 (R u65 Z1694 65) 98),Z2732,(R Z3907 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2025 40),Z2997,Z4010⟩,⟨Z1070,Z2262,Z3432,Z4099⟩⟩,⟨⟨Z300,Z1404,Z2537,Z3799⟩,⟨Z591,Z1766,Z2768,Z3927⟩,⟨(R u82 Z909 82),Z2096,(R Z3094 u59 59),Z4030⟩,⟨Z1141,Z2289,Z3536,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4131,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1158,Z2307,Z3553⟩,⟨(R u79 Z331 79),(R u96 Z1433 96),(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R Z613 u80 80),(R u103 Z1791 103),Z2783,Z3934⟩,⟨Z917,(R Z2114 u107 107),(R u123 Z3107 123),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4147,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1215,Z2342,Z3613⟩,⟨Z365,(R u96 (R u94 Z1528 94) 96),(R u123 Z2634 123),Z3854⟩,⟨(R u79 Z657 79),Z1862,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3956⟩,⟨(R u82 Z997 82),(R u98 Z2163 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4055⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,Z1259,Z2369,Z3704⟩,⟨(R u1 Z424 1),(R u63 Z1568 63),Z2691,Z3883⟩,⟨(R Z719 u80 80),(R u98 Z1936 98),Z2966,Z3998⟩,⟨Z1037,Z2227,Z3331,Z4088⟩⟩,⟨⟨(R u65 Z231 65),Z1349,Z2458,Z3763⟩,⟨Z520,(R u98 Z1731 98),(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z2030 40),Z3016,(R Z4017 u91 91)⟩,⟨(R u18 Z1083 18),Z2269,Z3456,(R Z4115 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨(R u79 Z340 79),(R Z1444 u91 91),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨Z618,(R u34 Z1802 34),Z2802,Z3938⟩,⟨Z934,(R u34 Z2122 34),Z3194,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4151,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1223 96),Z2348,Z3637⟩,⟨Z385,(R u94 Z1533 94),Z2652,Z3861⟩,⟨Z663,(R u103 Z1880 103),(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R u82 Z1007 82),Z2179,(R u63 Z3269 63),Z4059⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4167,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1285 u91 91),Z2375,Z3721⟩,⟨(R u65 Z446 65),Z1659,Z2706,Z3895⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1955 u104 104),Z2972,Z4003⟩,⟨Z1052,Z2231,Z3339,Z4092⟩⟩,⟨⟨(R u65 Z238 65),(R Z1366 u59 59),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3784⟩,⟨(R Z534 u15 15),(R u98 Z1737 98),Z2753,Z3917⟩,⟨(R u18 Z894 18),Z2064,(R u127 (R u123 Z3055 123) 127),(R Z4023 u107 107)⟩,⟨(R u82 Z1109 82),(R Z2273 u107 107),Z3489,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4139,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1186,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R u103 (R u79 Z344 79) 103),(R (R Z1470 u30 30) u61 61),Z2604,Z3833⟩,⟨Z637,(R u98 Z1828 98),(R u40 Z2871 40),(R Z3944 u91 91)⟩,⟨Z962,(R u98 Z2145 98),(R (R Z3201 u30 30) u61 61),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1231,Z2358,Z3644⟩,⟨(R (R Z403 u80 80) u104 104),(R u96 (R u94 Z1539 94) 96),Z2664,Z3873⟩,⟨Z678,(R u103 Z1893 103),(R u123 Z2940 123),(R Z3984 u91 91)⟩,⟨(R u82 Z1011 82),Z2188,Z3318,Z4063⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),Z2380,Z3735⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3901 u91 91)⟩,⟨Z792,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z2990,Z4007⟩,⟨Z1064,Z2242,Z3397,Z4096⟩⟩,⟨⟨Z289,Z1398,Z2512,Z3792⟩,⟨Z565,(R u98 (R Z1745 u66 66) 98),Z2761,(R Z3923 u91 91)⟩,⟨(R u82 Z903 82),Z2080,Z3088,Z4027⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2280,Z3496,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R u96 Z1210 96),Z2332,Z3593⟩,⟨(R u40 Z357 40),(R u94 Z1481 94),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u79 Z647 79),(R u98 Z1841 98),Z2898,Z3951⟩,⟨Z970,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128),(R Z4049 u91 91)⟩⟩,⟨⟨⟨Z158,Z4159,Z158,Z158⟩,Z1242,Z2363,Z3665⟩,⟨(R u1 Z411 1),(R u94 Z1545 94),Z2678,Z3879⟩,⟨(R u94 Z703 94),(R u40 (R u34 Z1906 34) 40),(R u123 Z2953 123),Z3992⟩,⟨Z1025,(R Z2196 u59 59),Z3324,Z4083⟩⟩,⟨⟨(R u1 Z213 1),(R u94 (R u82 Z1332 82) 94),(R u63 Z2394 63),Z3758⟩,⟨(R Z484 u2 2),(R u98 (R u65 Z1695 65) 98),Z2733,Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2026 40),Z3001,Z4011⟩,⟨Z1072,Z2265,Z3434,Z4100⟩⟩,⟨⟨Z303,Z1410,Z2538,Z3801⟩,⟨Z595,(R Z1768 u39 39),Z2776,(R Z3929 u107 107)⟩,⟨(R u82 Z910 82),Z2097,(R Z3096 u59 59),Z4031⟩,⟨(R Z1151 u55 55),(R Z2297 u61 61),Z3538,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1161,Z2309,Z3559⟩,⟨(R u103 Z333 103),(R u96 Z1437 96),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R Z614 u80 80),(R Z1796 u107 107),Z2787,Z3935⟩,⟨Z922,(R Z2116 u107 107),Z3113,(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1216 96),Z2343,Z3620⟩,⟨(R u40 Z372 40),(R u96 (R u94 Z1529 94) 96),(R u123 Z2640 123),Z3858⟩,⟨(R u79 Z658 79),Z1872,(R (R Z2911 u104 104) u128 128),Z3957⟩,⟨(R u82 Z998 82),Z2171,(R u63 Z3265 63),Z4056⟩⟩,⟨⟨⟨Z186,Z4164,Z186,Z186⟩,Z1260,Z2370,Z3716⟩,⟨(R u65 Z434 65),(R u63 Z1571 63),Z2692,Z3884⟩,⟨(R u79 Z761 79),(R u98 Z1937 98),Z2968,Z3999⟩,⟨Z1038,Z2228,Z3333,Z4089⟩⟩,⟨⟨(R u65 Z232 65),Z1355,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3765⟩,⟨Z522,(R u98 Z1732 98),(R Z2749 u119 119),Z3914⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2031 40),Z3017,Z4018⟩,⟨(R Z1100 u30 30),(R Z2270 u107 107),Z3458,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨(R u103 (R u79 Z341 79) 103),Z1447,(R u98 (R u82 Z2586 82) 98),Z3828⟩,⟨Z624,(R u40 (R u34 Z1810 34) 40),Z2804,Z3939⟩,⟨Z935,(R u34 Z2125 34),(R Z3198 u61 61),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1225 96),Z2349,Z3639⟩,⟨(R Z400 u80 80),(R u94 Z1535 94),Z2654,Z3864⟩,⟨Z664,(R u103 Z1881 103),(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R u82 Z1008 82),Z2181,(R u63 Z3270 63),Z4060⟩⟩,⟨⟨Z194,Z1288,Z2377,Z3722⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),Z2707,Z3896⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u103 Z1997 103),Z2977,Z4004⟩,⟨Z1053,Z2232,Z3341,Z4093⟩⟩,⟨⟨(R u65 Z239 65),(R Z1367 u59 59),Z2488,Z3786⟩,⟨(R u79 Z539 79),(R u98 Z1739 98),Z2755,Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),Z2065,(R u123 (R (R Z3068 u91 91) u107 107) 123),Z4024⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2274 u107 107),Z3491,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1188,Z2329,Z3582⟩,⟨(R u103 Z345 103),(R (R Z1471 u30 30) u61 61),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z638,(R u98 Z1829 98),(R u40 Z2876 40),Z3945⟩,⟨(R Z964 u91 91),(R u98 Z2148 98),Z3220,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2359,Z3647⟩,⟨(R (R Z404 u80 80) u104 104),(R u96 (R u94 Z1540 94) 96),Z2665,Z3874⟩,⟨(R Z694 u30 30),(R u103 Z1894 103),(R u123 Z2941 123),Z3985⟩,⟨(R u82 Z1012 82),(R Z2191 u59 59),Z3319,Z4064⟩⟩,⟨⟨(R u1 Z207 1),(R u94 (R u82 Z1319 82) 94),Z2381,Z3737⟩,⟨Z460,(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z795,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z2991,Z4008⟩,⟨Z1065,Z2243,Z3412,Z4097⟩⟩,⟨⟨(R Z296 u66 66),Z1402,Z2513,Z3793⟩,⟨Z588,Z1746,Z2762,Z3924⟩,⟨(R u82 Z906 82),Z2086,(R Z3092 u59 59),Z4028⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2281,Z3521,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1211,Z2333,Z3594⟩,⟨(R u40 Z360 40),Z1490,(R u123 Z2628 123),Z3842⟩,⟨(R u79 Z648 79),(R Z1850 u104 104),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3952⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),(R u63 Z3235 63),Z4051⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,Z1247,Z2365,Z3670⟩,⟨(R u1 Z414 1),(R u94 Z1546 94),Z2679,Z3880⟩,⟨(R u94 Z705 94),(R u34 Z1911 34),(R u123 Z2954 123),(R Z3995 u107 107)⟩,⟨Z1026,Z2223,Z3325,Z4084⟩⟩,⟨⟨(R u65 Z221 65),Z1343,Z2435,Z3759⟩,⟨(R Z510 u66 66),(R u34 Z1719 34),Z2736,Z3909⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2027 40),Z3003,Z4012⟩,⟨Z1074,Z2266,Z3437,Z4101⟩⟩,⟨⟨Z306,Z1414,Z2539,Z3803⟩,⟨Z599,(R Z1769 u39 39),Z2779,Z3930⟩,⟨(R u82 Z912 82),Z2100,(R u123 Z3099 123),Z4032⟩,⟨(R Z1153 u55 55),(R Z2299 u61 61),Z3539,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
